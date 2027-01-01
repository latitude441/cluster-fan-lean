/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base080.Basic
public import Library.Base077.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F80.Dim

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

theorem hD_named (hmulti : F77.MultiAFace) (hR1 : F77.R1Tripod) (hR2 : F77.R2Inner) (hR3 : F77.R3Bipart) :
    ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M →
        ∀ (χ : Bicolouring cs) (w : W), F71.BothEig cs w → F71.DimLe cs χ w ((F71.eDim cs w : ℤ) - 1) := by
  exact F77.hD_multiA_inproj hmulti hR1 hR2 hR3

end F80.Dim
