/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base064.Lift
public import Library.Base064.Xv

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F64.Wrong

open F1 F16 F18 F39 F59

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- no root hypothesis is needed, `X' = x'_{r'}`, `Y' = c'_w X'`:
`c'_b θ' Y' = -Y'`; `c' X' = -θ' Y'`; `r' = X' + θ' Y'`; `2 B(e X', α_t) = B(e r', α_t) = 2 B(e Y', α_t)` (so
`<X, α_t^v> = <Y, α_t^v> = -m/2`).  Route: -/
theorem wrong_root (Q : CoxFactor) (θ : Equiv.Perm Q.B) (hθ : IsColDiag Q θ) (hθ2 : θ * θ = 1)
    (t : Q.B) (htw : Q.chi.colour t = false) (hθt : θ t = t)
    {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'} (cs' : CoxeterSystem M' W')
    (χ' : Bicolouring cs') (e : B' → Q.B) (he : Function.Injective e) (hrange : ∀ k, k ≠ t ↔ ∃ k', e k' = k)
    (hM : ∀ k l, M' k l = Q.M (e k) (e l)) (hc : ∀ k, χ'.colour k = Q.chi.colour (e k))
    (θ' : Equiv.Perm B') (hθ' : ∀ k, e (θ' k) = θ (e k)) (r' : B' →₀ ℝ)
    (hfix : F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) (Finsupp.mapDomain θ' r') = r') :
    F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod true)
        (Finsupp.mapDomain θ' (F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) (F16.xv χ' r'))) =
      -F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) (F16.xv χ' r') ∧
    F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod true * χ'.prod false) (F16.xv χ' r') =
      -Finsupp.mapDomain θ' (F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) (F16.xv χ' r')) ∧
    r' = F16.xv χ' r' +
      Finsupp.mapDomain θ' (F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) (F16.xv χ' r')) ∧
    2 * F16.CoxeterMatrix.geometricForm Q.M (Finsupp.mapDomain e (F16.xv χ' r')) (F16.simpleRoot t) =
      F16.CoxeterMatrix.geometricForm Q.M (Finsupp.mapDomain e r') (F16.simpleRoot t) ∧
    2 * F16.CoxeterMatrix.geometricForm Q.M
        (Finsupp.mapDomain e (F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) (F16.xv χ' r')))
        (F16.simpleRoot t) =
      F16.CoxeterMatrix.geometricForm Q.M (Finsupp.mapDomain e r') (F16.simpleRoot t) := by
  have hθ'M : ∀ k l, M' (θ' k) (θ' l) = M' k l := fun k l => by rw [hM, hM, hθ', hθ', hθ.1]
  have hθ'c : ∀ k, χ'.colour (θ' k) = χ'.colour k := fun k => by rw [hc, hc, hθ', hθ.2]
  have hθ'2 : ∀ v : B' →₀ ℝ, Finsupp.mapDomain θ' (Finsupp.mapDomain θ' v) = v := by
    intro v
    rw [← Finsupp.mapDomain_comp]
    have hid : (θ' ∘ θ') = id := by
      funext k
      apply he
      have h2 := Equiv.ext_iff.1 hθ2 (e k)
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at h2
      simp only [Function.comp_apply, id_eq]
      rw [hθ', hθ', h2]
    rw [hid, Finsupp.mapDomain_id]
  have hcomm : ∀ v : B' →₀ ℝ, Finsupp.mapDomain θ (Finsupp.mapDomain e v) =
      Finsupp.mapDomain e (Finsupp.mapDomain θ' v) := by
    intro v
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    congr 1
    funext k
    exact (hθ' k).symm
  have hθα : Finsupp.mapDomain θ (F16.simpleRoot t) = F16.simpleRoot t := by
    unfold F16.simpleRoot
    rw [Finsupp.mapDomain_single, hθt]
  have hcwa : F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (F16.simpleRoot t) =
      -F16.simpleRoot t := by
    rw [F44.Bridge.prod_apply, Finset.sum_eq_single_of_mem t (Finset.mem_filter.2 ⟨Finset.mem_univ t, htw⟩)]
    · rw [F16.Glue.geometricForm_simpleRoot_self]
      module
    · intro i hi hit
      rw [F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi hit
        (by rw [(Finset.mem_filter.1 hi).2, htw]), mul_zero, zero_smul]
  have hdiag := (F47.diag_cpf cs' χ' θ' hθ'M hθ'c).1
  have hl0 : ∀ (b : Bool) (v : B' →₀ ℝ), Finsupp.mapDomain θ'
      (F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod b) v) =
      F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod b) (Finsupp.mapDomain θ' v) :=
    fun b v => F47.Shared.l0_cox cs' χ' θ' hθ'M hθ'c b v
  have hww : ∀ v : B' →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false)
      (F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) v) = v := fun v => by
    rw [← F16.Glue.geometricRepresentation_mul_apply, F44.Bridge.prod_mul_self,
      F16.Glue.geometricRepresentation_one_apply]
  have hX : F16.xv χ' r' = -F16.CoxeterSystem.geometricRepresentation cs'
      (χ'.prod false * χ'.prod true * χ'.prod false) (Finsupp.mapDomain θ' (F16.xv χ' r')) := by
    conv_lhs => rw [← hfix]
    rw [(F44.Bridge.x_comm cs' χ' (Finsupp.mapDomain θ' r')).2, ← hdiag r']
  have h1 : F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod true)
      (Finsupp.mapDomain θ' (F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) (F16.xv χ' r'))) =
      -F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) (F16.xv χ' r') := by
    conv_rhs => rw [hX]
    rw [map_neg, neg_neg, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply,
      hww, hl0]
  have h2 : F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod true * χ'.prod false) (F16.xv χ' r') =
      -Finsupp.mapDomain θ' (F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) (F16.xv χ' r')) := by
    rw [F16.Glue.geometricRepresentation_mul_apply]
    have h := congrArg (Finsupp.mapDomain θ') h1
    rw [hl0, hθ'2, F47.Shared.mapDomain_neg] at h
    exact h
  have h3 : r' = F16.xv χ' r' +
      Finsupp.mapDomain θ' (F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) (F16.xv χ' r')) := by
    have h := (F16.one_sub_cox_bijective cs' χ').2 r'
    rw [h2, sub_neg_eq_add] at h
    exact h.symm
  have hT := F64.Lift.transport Q t htw cs' χ' e he hrange hM hc
  have hY : F16.CoxeterMatrix.geometricForm Q.M
      (Finsupp.mapDomain e (F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) (F16.xv χ' r')))
      (F16.simpleRoot t) =
      F16.CoxeterMatrix.geometricForm Q.M (Finsupp.mapDomain e (F16.xv χ' r')) (F16.simpleRoot t) := by
    have hcw := hT.2.2.2 (F16.xv χ' r')
    have he' : Finsupp.mapDomain e (F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) (F16.xv χ' r')) =
        F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (Finsupp.mapDomain e (F16.xv χ' r')) +
          (2 * F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot t) (Finsupp.mapDomain e (F16.xv χ' r'))) •
            F16.simpleRoot t := by
      rw [hcw]
      abel
    rw [he', map_add, LinearMap.add_apply,
      F44.Orth.form_selfAdj Q.cs (F44.Bridge.prod_mul_self Q.cs Q.chi false), hcwa, map_smul, LinearMap.smul_apply,
      smul_eq_mul, F16.Glue.geometricForm_simpleRoot_self, map_neg,
      F16.Glue.geometricForm_comm (F16.simpleRoot t) (Finsupp.mapDomain e (F16.xv χ' r'))]
    ring
  have hr : Finsupp.mapDomain e r' = Finsupp.mapDomain e (F16.xv χ' r') + Finsupp.mapDomain θ
      (Finsupp.mapDomain e (F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) (F16.xv χ' r'))) := by
    conv_lhs => rw [h3]
    rw [Finsupp.mapDomain_add, hcomm]
  have hθY : F16.CoxeterMatrix.geometricForm Q.M (Finsupp.mapDomain θ
      (Finsupp.mapDomain e (F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) (F16.xv χ' r'))))
      (F16.simpleRoot t) = F16.CoxeterMatrix.geometricForm Q.M
      (Finsupp.mapDomain e (F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) (F16.xv χ' r')))
      (F16.simpleRoot t) := by
    conv_lhs => rw [← hθα]
    exact F59.BaseApi.form_mapDomain_mapDomain θ hθ.1 _ _
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · rw [hr, map_add, LinearMap.add_apply, hθY, hY]
    ring
  · rw [hr, map_add, LinearMap.add_apply, hθY, hY]
    ring

end Exports

end F64.Wrong
