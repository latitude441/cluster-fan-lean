/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base041.Bridge

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F41

namespace W13Api

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- route: -/
theorem oneSubCox_halfWeight [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) :
    (∀ i, χ.colour i = false →
      (1 / 2 : ℝ) • ω i - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) ((1 / 2 : ℝ) • ω i) =
        CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot i)) ∧
      ∀ i, χ.colour i = true →
        (1 / 2 : ℝ) • ω i - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) ((1 / 2 : ℝ) • ω i) =
          simpleRoot i := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have hi' : χ.colour i ≠ true := by rw [hi]; decide
    simp only [Bridge.geometricRepresentation_mul_apply, map_smul, map_sub,
      Bridge.prod_omega_same cs χ ω hω i false hi, Bridge.prod_omega_other cs χ ω hω i true hi']
    module
  · have hi' : χ.colour i ≠ false := by rw [hi]; decide
    simp only [Bridge.geometricRepresentation_mul_apply, map_smul,
      Bridge.prod_omega_other cs χ ω hω i false hi', Bridge.prod_omega_same cs χ ω hω i true hi]
    module

/-- route: -/
theorem cw_xv_cb [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod false)
        (xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod true) v)) = -xv χ v := by
  rw [Bridge.xv_cb cs χ v, map_neg, Bridge.prod_prod_apply cs χ false]

end Exports

end W13Api

end F41
