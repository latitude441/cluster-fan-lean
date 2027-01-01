/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base071.Basic
public import Library.Base016.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F71

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

namespace WitNotBothEig

/-- `BothEig` fails at `1 ∈ A₂`. -/
theorem wit_not_bothEig_A2 :
    ¬ BothEig (CoxeterMatrix.A 2).toCoxeterSystem (1 : (CoxeterMatrix.A 2).Group) := by
  rintro ⟨_, v, hv, h⟩
  rw [F16.Glue.geometricRepresentation_one_apply] at h
  -- `h : v = -v`, so every coefficient of `v` is `0` (over `ℝ`)
  apply hv
  ext i
  have hi : v i = -v i := by
    have h' := DFunLike.congr_fun h i
    rwa [Finsupp.coe_neg, Pi.neg_apply] at h'
  rw [Finsupp.coe_zero, Pi.zero_apply]
  linarith

end WitNotBothEig

end F71
