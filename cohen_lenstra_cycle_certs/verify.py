"""Write either the public graph fixtures or the canonical verification record."""

import argparse
import json
from pathlib import Path
import sys

# In isolated mode only import siblings from the resolved source directory.
sys.path.insert(0, str(Path(__file__).resolve().parent))
import fibres
import matrices


def fixtures(batch):
    records = list(batch)
    print(len(records))
    for q, g, h, *metadata in records:
        k = metadata[-1]
        print(q, len(g)-k+1, len(g), *(v for e in g+h for v in e))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--graphs", action="store_true", help="write C input")
    if parser.parse_args().graphs:
        fixtures(fibres.cases())
        fixtures(fibres.odd_cases())
        return
    data = dict(fibres=fibres.sweeps(), matrices=matrices.grid(), odd=fibres.odd(),
                rare=matrices.rare(), rounding=matrices.rounding(), sample=matrices.sample())
    print(json.dumps(data, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
