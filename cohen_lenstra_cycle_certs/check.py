"""Serial Linux replay. All build products live in a temporary directory."""

import hashlib
import os
from pathlib import Path
import re
import resource
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
DIGEST = "7b4357f8a3384518a7cc3154b98b2323c395dd44ddd7114f0cecf37820f4fd21"


def run(*args, data=b""):
    return subprocess.run(args, cwd=HERE, input=data, stdout=subprocess.PIPE,
                          check=True).stdout


def audit(module, tmp):
    source = (HERE / (module+".lean")).read_text()
    names = re.findall(r"^theorem (\w+)", source, re.M)
    report = run("lean", "-j", "1", "-o", tmp / (module+".olean"), module+".lean").decode()
    clean = re.findall(r"^'\w+\.(\w+)' does not depend on any axioms$", report, re.M)
    if not names or sorted(names) != sorted(clean) or "warning:" in report:
        raise RuntimeError(report)
    run("leanchecker", "--fresh", module)
    print(f"{module} passed fresh replay with {len(names)} axiom-free theorems", flush=True)


def peak(limit):
    kib = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    print(f"Peak child RSS so far {kib} KiB", flush=True)
    if kib >= limit*1024:
        raise MemoryError(kib)


def replay(tmp):
    os.environ.update(CUDA_VISIBLE_DEVICES="", OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1",
                      PYTHONDONTWRITEBYTECODE="1", LEAN_NUM_THREADS="1", LEAN_PATH=str(tmp),
                      ASAN_OPTIONS="detect_leaks=1:quarantine_size_mb=8")
    for module in ("Moments", "Fibres"):
        audit(module, tmp)
        peak(250)
    exe = sys.executable
    run(exe, "-I", "-B", "discover.py")
    data = run(exe, "-I", "-B", "verify.py", "--graphs")
    reference = run(exe, "-I", "-B", "verify.py")
    digest = hashlib.sha256(reference).hexdigest()
    print(f"JSON SHA-256 {digest}", flush=True)
    if digest != DIGEST:
        raise RuntimeError("Unexpected reference result")
    for options in (("-I", "-O", "-B"), ("-I", "-B", "-W", "error")):
        if reference != run(exe, *options, "verify.py"):
            raise RuntimeError(options)
    for options in (("-O3",), ("-O1", "-fsanitize=address,undefined",
                                "-fno-sanitize-recover=all", "-fno-omit-frame-pointer")):
        binary = tmp / "verify"
        run(os.environ.get("CC", "cc"), "-std=c11", "-Wall", "-Wextra", "-Werror",
            "-pedantic", *options, "verify.c", "fibres.c", "moments.c", "-lgmp", "-lm",
            "-o", binary)
        if reference != run(binary, data=data):
            raise RuntimeError(options)
    peak(350)
    print("Three Python modes and both C builds agree byte for byte.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as workspace:
        replay(Path(workspace))
