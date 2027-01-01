/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base028.GlueOpt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F28

namespace SGlueOpt

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- For every Coxeter system (no finiteness), every bicolouring and every
`a ∈ V` (not only on `Φ_{≥-1}`). -/
theorem sphi_eq_tau [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    Sphi χ a = tau cs χ.colour true a := by

  -- `χ.prod true = t₊` (`GlueOpt.prod_eq_tElt`, never unfolding the `noncommProd`).
  have hc := GlueOpt.colour_hc χ
  have hcond : (∃ i, χ.colour i = false ∧ a = -simpleRoot i) ↔
      (∃ i, χ.colour i ≠ true ∧ a = -simpleRoot i) := by
    simp only [ne_eq, Bool.not_eq_true]
  unfold Sphi tau
  rw [GlueOpt.prod_eq_tElt]
  by_cases h1 : ∃ i, χ.colour i = false ∧ a = -simpleRoot i
  · -- `a ∈ -Π_white`: both maps fix `a`.
    rw [ite_eq_left h1, ite_eq_left (hcond.mp h1)]
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hcond.mpr h))]
    by_cases h2 : ∃ i, χ.colour i = true ∧ (a = simpleRoot i ∨ a = -simpleRoot i)
    ·
      rw [ite_eq_left h2]
      obtain ⟨i, hi, rfl | rfl⟩ := h2
      · rw [Glue.tElt_apply_simpleRoot cs χ.colour hc hi]
      · rw [map_neg, Glue.tElt_apply_simpleRoot cs χ.colour hc hi]
    · -- otherwise both maps are `σ(t₊)`.
      rw [ite_eq_right h2]

end Exports

end SGlueOpt

end F28
