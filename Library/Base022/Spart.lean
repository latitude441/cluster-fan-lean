/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base022.Glue
public import Library.Base022.Model

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F22

namespace Spart

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

attribute [local instance] AtomOf.linearOrder

section SpartInternal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- (S form): -/
theorem one_sub_cox_colPart_white [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ) :
    colPart χ false v -
        CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (colPart χ false v) =
      v + CoxeterSystem.geometricRepresentation cs (χ.prod true) v := by
  conv_rhs => rw [← Model.colPart_add χ v]
  rw [Glue.geometricRepresentation_mul_apply, Model.prod_apply_colPart cs χ false v,
    map_neg (CoxeterSystem.geometricRepresentation cs (χ.prod true)) (colPart χ false v),
    map_add (CoxeterSystem.geometricRepresentation cs (χ.prod true)) (colPart χ false v) (colPart χ true v),
    Model.prod_apply_colPart cs χ true v]
  abel

/-- (SR form): -/
theorem one_sub_cox_colPart_black [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod false) (colPart χ true v) -
        CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
          (CoxeterSystem.geometricRepresentation cs (χ.prod false) (colPart χ true v)) =
      v + CoxeterSystem.geometricRepresentation cs (χ.prod false) v := by
  conv_rhs => rw [← Model.colPart_add χ v]
  rw [Glue.geometricRepresentation_mul_apply, Model.prod_apply_apply cs χ false (colPart χ true v),
    Model.prod_apply_colPart cs χ true v,
    map_add (CoxeterSystem.geometricRepresentation cs (χ.prod false)) (colPart χ false v) (colPart χ true v),
    Model.prod_apply_colPart cs χ false v]
  abel

/-- Auxiliary statement. -/
theorem s_form_all [Finite W] [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ) :
    xv χ v + xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod true) v) = colPart χ false v := by
  rw [← Model.xv_add cs χ]
  exact Model.xv_unique cs χ (one_sub_cox_colPart_white cs χ v)

/-- Auxiliary statement. -/
theorem sr_form_all [Finite W] [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ) :
    xv χ v + xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod false) v) =
      CoxeterSystem.geometricRepresentation cs (χ.prod false) (colPart χ true v) := by
  rw [← Model.xv_add cs χ]
  exact Model.xv_unique cs χ (one_sub_cox_colPart_black cs χ v)

end SpartInternal

section SPART

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- For finite `W` and every bicolouring `χ` (`c = c_b c_w`, `x_v = xv χ v`,
`v_X = colPart χ X v`):
(S:
(SR: `X` = black, `F = c_w` on its linear domain) `x_v + x_{c_w v} = c_w v_X` for every `v` ("s(c) = c_w c_X
(F = SR)"), and `2 x_v = c_w v_X` for every `c_w`-fixed `v` ("c_w b_X (SR)").
SBJ states this for `c` in the linear domain of `F` and for `F`-fixed roots `b`; No hypothesis on the labels: `hc` dropped). -/
theorem s_part [Finite W] [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ v : B →₀ ℝ,
        xv χ v + xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod true) v) = colPart χ false v) ∧
      (∀ v : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs (χ.prod true) v = v →
        (2 : ℝ) • xv χ v = colPart χ false v) ∧
      (∀ v : B →₀ ℝ,
        xv χ v + xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod false) v) =
          CoxeterSystem.geometricRepresentation cs (χ.prod false) (colPart χ true v)) ∧
      ∀ v : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs (χ.prod false) v = v →
        (2 : ℝ) • xv χ v = CoxeterSystem.geometricRepresentation cs (χ.prod false) (colPart χ true v) := by
  refine ⟨s_form_all cs χ, fun v hv => ?_, sr_form_all cs χ, fun v hv => ?_⟩
  · have h := s_form_all cs χ v
    rw [hv, ← two_smul ℝ] at h
    exact h
  · have h := sr_form_all cs χ v
    rw [hv, ← two_smul ℝ] at h
    exact h

end SPART

end Spart

end F22
