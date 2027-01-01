/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsRd.Tw25main.Defs
public import Library.Base016.Opt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXTW25

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace fold_xvAux

open F16
variable {Q Q' : CoxFactor} {δ : Equiv.Perm Q.B} {orb : Q'.B → Finset Q.B}
  {Lm : (Q'.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)} {ψ : Q'.G →* Q.G}

private noncomputable abbrev form (Q : CoxFactor) := F16.CoxeterMatrix.geometricForm Q.M

private theorem form_delta (hδ : IsColDiag Q δ) (i : Q.B) (v : Q.B →₀ ℝ) :
    form Q (simpleRoot (δ i)) (F20.thetaV δ v) = form Q (simpleRoot i) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single j r =>
    have e : (Finsupp.single j r : Q.B →₀ ℝ) = r • simpleRoot j := by simp [simpleRoot]
    rw [e, map_smul, show F20.thetaV δ (simpleRoot j) = simpleRoot (δ j) from
      F20.Glue.thetaV_simpleRoot δ j, map_smul, map_smul]
    simp only [form, F16.Glue.geometricForm_simpleRoot_simpleRoot, hδ.1 i j]

private theorem prod_coord (Q : CoxFactor) (c : Bool) (v : Q.B →₀ ℝ) (i : Q.B) :
    sig Q (Q.chi.prod c) v i =
      v i - (if Q.chi.colour i = c then 2 * form Q (simpleRoot i) v else 0) := by
  classical
  have e := F20.Glue.prod_apply Q.cs (F20.Glue.ofF16 Q.chi) c v
  change sig Q (Q.chi.prod c) v = v - ∑ j ∈ Finset.univ.filter (fun j => Q.chi.colour j = c),
    (2 * form Q (simpleRoot j) v) • simpleRoot j at e
  rw [e, Finsupp.sub_apply, Finsupp.finsetSum_apply]
  simp [simpleRoot, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite]

private theorem delta_prod (hδ : IsColDiag Q δ) (c : Bool) (v : Q.B →₀ ℝ) :
    F20.thetaV δ (sig Q (Q.chi.prod c) v) = sig Q (Q.chi.prod c) (F20.thetaV δ v) := by
  ext k
  obtain ⟨i, rfl⟩ := δ.surjective k
  rw [F20.Glue.thetaV_apply, prod_coord, prod_coord, F20.Glue.thetaV_apply, form_delta hδ, hδ.2]

private theorem eval_simple (hF : IsFold Q δ Q' orb Lm ψ) {i : Q.B} {b : Q'.B} (hi : i ∈ orb b) (j : Q'.B) :
    Lm (simpleRoot j) i = if j = b then (Real.sqrt ((orb b).card : ℝ))⁻¹ else 0 := by
  classical
  have eqv : i ∈ orb j ↔ j = b := ⟨fun hj => hF.orb_inj ((hF.orb_eq j i hj).trans (hF.orb_eq b i hi).symm),
    fun e => e ▸ hi⟩
  rw [hF.lm_simple, Finsupp.smul_apply, Finsupp.finsetSum_apply]
  by_cases h : j = b
  · subst j
    simp [simpleRoot, Finsupp.single_apply, hi]
  · simp [simpleRoot, Finsupp.single_apply, eqv, h]

private theorem eval_lm (hF : IsFold Q δ Q' orb Lm ψ) {i : Q.B} {b : Q'.B} (hi : i ∈ orb b) (v : Q'.B →₀ ℝ) :
    Lm v i = v b * (Real.sqrt ((orb b).card : ℝ))⁻¹ := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg, add_mul]
  | single j r =>
    have e : (Finsupp.single j r : Q'.B →₀ ℝ) = r • simpleRoot j := by simp [simpleRoot]
    rw [e, map_smul, Finsupp.smul_apply, eval_simple hF hi, Finsupp.smul_apply]
    by_cases h : j = b <;> simp [simpleRoot, Finsupp.single_apply, h]

private theorem pullback_row (hF : IsFold Q δ Q' orb Lm ψ) (b : Q'.B) (v : Q'.B →₀ ℝ) :
    form Q (Lm (simpleRoot b)) (Lm v) =
      form Q' (simpleRoot b) v * form Q (Lm (simpleRoot b)) (Lm (simpleRoot b)) := by
  have e := F16.Glue.geometricForm_geometricRepresentation Q.cs (ψ (Q'.cs.simple b))
    (Lm (simpleRoot b)) (Lm v)
  change form Q (sig Q _ _) (sig Q _ _) = _ at e
  rw [← hF.equivar, ← hF.equivar] at e
  unfold sig at e
  rw [F16.Glue.geometricRepresentation_simple_simpleRoot, F16.Glue.geometricRepresentation_simple_apply,
    map_neg, map_sub, map_smul, map_neg, LinearMap.neg_apply, map_sub, map_smul, smul_eq_mul] at e
  change -(form Q (Lm (simpleRoot b)) (Lm v) - 2 * form Q' (simpleRoot b) v *
    form Q (Lm (simpleRoot b)) (Lm (simpleRoot b))) = _ at e
  linarith

private theorem orbit_pairing (hF : IsFold Q δ Q' orb Lm ψ) (hδ : IsColDiag Q δ)
    {i : Q.B} {b : Q'.B} (hi : i ∈ orb b) (v : Q'.B →₀ ℝ) :
    form Q (Lm (simpleRoot b)) (Lm v) =
      ((Real.sqrt ((orb b).card : ℝ))⁻¹ * (orb b).card) * form Q (simpleRoot i) (Lm v) := by
  classical
  have hv : F20.thetaV δ (Lm v) = Lm v := (HXT488Aux.thetaV_eq_mapDomain δ _).trans
    ((hF.lm_range _).mp ⟨v, rfl⟩)
  have row : ∀ j ∈ orb b, form Q (simpleRoot j) (Lm v) = form Q (simpleRoot i) (Lm v) := by
    intro j hj
    rw [hF.orb_eq b i hi] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · rfl
    · simpa only [hv] using form_delta hδ i (Lm v)
  rw [hF.lm_simple, map_smul, LinearMap.smul_apply, smul_eq_mul, map_sum, LinearMap.sum_apply,
    Finset.sum_congr rfl row]
  simp [mul_assoc]

private theorem simple_pairing (hF : IsFold Q δ Q' orb Lm ψ) {i : Q.B} {b : Q'.B} (hi : i ∈ orb b) :
    form Q (simpleRoot i) (Lm (simpleRoot b)) = (Real.sqrt ((orb b).card : ℝ))⁻¹ := by
  classical
  have row : ∀ j ∈ orb b, form Q (simpleRoot i) (simpleRoot j) = if i = j then 1 else 0 := by
    intro j hj
    split_ifs with e
    · subst j; exact F16.Glue.geometricForm_simpleRoot_self i
    · exact F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi e
        ((hF.colour b i hi).symm.trans (hF.colour b j hj))
  rw [hF.lm_simple, map_smul, smul_eq_mul, map_sum, Finset.sum_congr rfl row]
  simp [hi]

private theorem lifted_row (hF : IsFold Q δ Q' orb Lm ψ) (hδ : IsColDiag Q δ)
    {i : Q.B} {b : Q'.B} (hi : i ∈ orb b) (v : Q'.B →₀ ℝ) :
    form Q (simpleRoot i) (Lm v) = form Q' (simpleRoot b) v * (Real.sqrt ((orb b).card : ℝ))⁻¹ := by
  have e := pullback_row hF b v
  rw [orbit_pairing hF hδ hi, orbit_pairing hF hδ hi, simple_pairing hF hi] at e
  have hp : 0 < ((orb b).card : ℝ) := by exact_mod_cast (hF.orb_ne b).card_pos
  apply mul_left_cancel₀ (a := (Real.sqrt ((orb b).card : ℝ))⁻¹ * (orb b).card) (by positivity)
  linear_combination e

private theorem lm_prod (hF : IsFold Q δ Q' orb Lm ψ) (hδ : IsColDiag Q δ) (c : Bool) (v : Q'.B →₀ ℝ) :
    Lm (sig Q' (Q'.chi.prod c) v) = sig Q (Q.chi.prod c) (Lm v) := by
  ext i
  obtain ⟨b, hi⟩ := hF.orb_cover i
  rw [eval_lm hF hi, prod_coord, prod_coord, lifted_row hF hδ hi, eval_lm hF hi, hF.colour b i hi]
  split_ifs <;> ring

private theorem sig_mul (Q : CoxFactor) (g h : Q.G) (v : Q.B →₀ ℝ) :
    sig Q (g * h) v = sig Q g (sig Q h v) := by
  simp [sig, Module.End.mul_apply]

end fold_xvAux

/-- `c` commutes with `δ`, so `Lm` carries `x'_{a'}` to the
same positive multiple of `π(x_a)` as `a'` to `π a`. -/
theorem fold_xv (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ) (hδ2 : δ * δ = 1) (hδ1 : δ ≠ 1)
    (Q' : CoxFactor) (orb : Q'.B → Finset Q.B) (Lm : (Q'.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) (ψ : Q'.G →* Q.G)
    (hF : IsFold Q δ Q' orb Lm ψ) (a : Q.B →₀ ℝ) (a' : Q'.B →₀ ℝ) (t : ℝ) (h : Lm a' = t • piD δ a) :
    Lm (xv Q'.chi a') = t • piD δ (xv Q.chi a) := by
  let c := Q.chi.prod true * Q.chi.prod false
  let c' := Q'.chi.prod true * Q'.chi.prod false
  have lc (v : Q'.B →₀ ℝ) : Lm (sig Q' c' v) = sig Q c (Lm v) := by
    simp only [c', c, fold_xvAux.sig_mul, fold_xvAux.lm_prod hF hδ]
  have dc (v : Q.B →₀ ℝ) : F20.thetaV δ (sig Q c v) = sig Q c (F20.thetaV δ v) := by
    simp only [c, fold_xvAux.sig_mul, fold_xvAux.delta_prod hδ]
  have eqn := (F16.Opt.one_sub_cox_bijective Q.cs Q.chi).2 a
  have eqn' := (F16.Opt.one_sub_cox_bijective Q'.cs Q'.chi).2 a'
  change xv Q.chi a - sig Q c (xv Q.chi a) = a at eqn
  change xv Q'.chi a' - sig Q' c' (xv Q'.chi a') = a' at eqn'
  apply (F16.Opt.one_sub_cox_bijective Q.cs Q.chi).1.1
  change Lm _ - sig Q c (Lm _) = t • piD δ _ - sig Q c (t • piD δ _)
  rw [← lc, ← map_sub, eqn', h]
  change t • ((1/2 : ℝ) • (a + dV δ a)) = _
  simp only [piD, dV, ← HXT488Aux.thetaV_eq_mapDomain, map_smul, map_add, ← dc,
    ← smul_sub]
  conv_lhs => rw [← eqn, map_sub]
  abel_nf

end HXTW25
