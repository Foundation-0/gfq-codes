/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import GF7Delsarte.Defs
public import GF7Delsarte.IntArith
public import GF7Delsarte.Krawtchouk
public import GF7Delsarte.Delsarte
public import GF7Delsarte.CodeBridge
public import GF7Delsarte.Certificates

@[expose] public section

/-!
# Solution Entry Point for `GF(7) [55, 10]` Delsarte LP Sharpness Wall

Re-exports every definition from `GF7Delsarte.Defs` and every target theorem
declared in `Challenge.lean` with identical signatures and literal `[]` axioms.
-/
