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

namespace W2Api

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- route: -/
theorem xv_simpleRoot [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) :
    (∀ i, χ.colour i = true →
      xv χ (simpleRoot i) = (1 / 2 : ℝ) • ω i ∧ xv χ (-simpleRoot i) = -((1 / 2 : ℝ) • ω i)) ∧
      ∀ i, χ.colour i = false →
        xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot i)) = (1 / 2 : ℝ) • ω i ∧
          xv χ (simpleRoot i) = -CoxeterSystem.geometricRepresentation cs (χ.prod false) ((1 / 2 : ℝ) • ω i) ∧
          xv χ (-simpleRoot i) = CoxeterSystem.geometricRepresentation cs (χ.prod false) ((1 / 2 : ℝ) • ω i) := by
  refine ⟨fun i hi => ⟨?_, Bridge.xv_negSimple_black cs χ ω hω i hi⟩, fun i hi => ⟨?_, ?_, ?_⟩⟩
  · have hi' : χ.colour i ≠ false := by rw [hi]; decide
    rw [Bridge.xv_eq_iff]
    simp only [Bridge.geometricRepresentation_mul_apply, map_smul,
      Bridge.prod_omega_other cs χ ω hω i false hi', Bridge.prod_omega_same cs χ ω hω i true hi]
    module
  · have hi' : χ.colour i ≠ true := by rw [hi]; decide
    rw [Bridge.xv_eq_iff]
    simp only [Bridge.geometricRepresentation_mul_apply, map_smul, map_sub,
      Bridge.prod_omega_same cs χ ω hω i false hi, Bridge.prod_omega_other cs χ ω hω i true hi']
    module
  · have hi' : χ.colour i ≠ true := by rw [hi]; decide
    rw [Bridge.xv_eq_iff]
    simp only [Bridge.geometricRepresentation_mul_apply, map_smul, map_sub, map_neg,
      Bridge.prod_omega_same cs χ ω hω i false hi, Bridge.prod_omega_other cs χ ω hω i true hi',
      Bridge.prod_simpleRoot_self cs χ hi]
    module
  · rw [Bridge.xv_negSimple_white cs χ ω hω i hi, map_smul]

end Exports

end W2Api

end F41
