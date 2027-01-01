/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsRd.Tw25main.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXTW25

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace fold_ontoAux

variable {Q Q' : CoxFactor} {δ : Equiv.Perm Q.B} {orb : Q'.B → Finset Q.B}
    {Lm : (Q'.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)} {ψ : Q'.G →* Q.G}

theorem mem_parts (P : CoxFactor) (x : P.B →₀ ℝ) :
    x ∈ aPos P.cs ↔ (x ∈ roots P.cs ∧ IsNonneg x) ∨ ∃ i, -simpleRoot i = x := by
  classical
  simp only [aPos, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and, roots, Set.mem_ofPred_eq, Prod.exists]

theorem coord_delta (x : Q.B →₀ ℝ) (i : Q.B) : dV δ x i = x (δ.symm i) := by
  exact Finsupp.mapDomain_equiv_apply x i

theorem proj_coord (x : Q.B →₀ ℝ) (i : Q.B) :
    piD δ x i = (1/2 : ℝ) * (x i + x (δ.symm i)) := by
  simp [piD, Finsupp.smul_apply, Finsupp.add_apply, coord_delta, mul_add]

theorem coeff_pos (hF : IsFold Q δ Q' orb Lm ψ) (b : Q'.B) : 0 < (Real.sqrt ((orb b).card : ℝ))⁻¹ := by
  have h := Finset.card_pos.mpr (hF.orb_ne b)
  positivity

theorem coord_lm (hF : IsFold Q δ Q' orb Lm ψ) {b : Q'.B} {i : Q.B} (hi : i ∈ orb b)
    (x : Q'.B →₀ ℝ) : Lm x i = (Real.sqrt ((orb b).card : ℝ))⁻¹ * x b := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [Finsupp.add_apply, hf, hg, mul_add]
  | single j r =>
    have eqs : (Finsupp.single j r : Q'.B →₀ ℝ) = r • simpleRoot j := by simp [simpleRoot]
    rw [eqs, map_smul, hF.lm_simple]
    have hij : i ∈ orb j ↔ j = b := by
      constructor
      · intro hj
        exact hF.orb_inj ((hF.orb_eq j i hj).trans (hF.orb_eq b i hi).symm)
      · rintro rfl
        exact hi
    by_cases e : j = b
    · subst j
      simp [simpleRoot, Finsupp.smul_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, hi, mul_comm]
    · have hn := mt hij.1 e
      simp [simpleRoot, Finsupp.smul_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, hn, e]

theorem proj_comm (hF : IsFold Q δ Q' orb Lm ψ) (g : Q'.G) (x : Q.B →₀ ℝ) :
    sig Q (ψ g) (piD δ x) = piD δ (sig Q (ψ g) x) := by
  have hc := (hF.psi_range (ψ g)).1 ⟨g,rfl⟩ x
  simp [piD, map_add, map_smul, hc]

theorem ray_simple (hF : IsFold Q δ Q' orb Lm ψ) {b : Q'.B} {i : Q.B} (hi : i ∈ orb b) :
    OnRay δ Lm (simpleRoot b) (simpleRoot i) := by
  classical
  rw [OnRay, hF.lm_simple, hF.orb_eq b i hi]
  have hd : dV δ (simpleRoot i) = simpleRoot (δ i) := by
    simp [dV, simpleRoot, Finsupp.mapDomain_single]
  rw [piD, hd]
  by_cases he : i = δ i
  · rw [← he]
    refine ⟨1, by norm_num, ?_⟩
    simp [← two_smul ℝ (simpleRoot i), smul_smul]
  · refine ⟨(Real.sqrt (({i, δ i} : Finset Q.B).card : ℝ))⁻¹ * 2, ?_, ?_⟩
    · rw [← hF.orb_eq b i hi]
      exact mul_pos (coeff_pos hF b) (by norm_num)
    · simp [he, smul_smul]

theorem ray_neg (hF : IsFold Q δ Q' orb Lm ψ) {b : Q'.B} {i : Q.B} (hi : i ∈ orb b) :
    OnRay δ Lm (-simpleRoot b) (-simpleRoot i) := by
  obtain ⟨t,ht,he⟩ := ray_simple hF hi
  refine ⟨t, ht, ?_⟩
  rw [map_neg, he]
  ext j
  simp [Finsupp.smul_apply, proj_coord, Finsupp.neg_apply]
  ring

end fold_ontoAux

/-- every almost positive root of `Q'` lies on
the ray of `π a` for some almost positive root `a` of `Q`. -/
theorem fold_onto (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ) (hδ2 : δ * δ = 1) (hδ1 : δ ≠ 1)
    (Q' : CoxFactor) (orb : Q'.B → Finset Q.B) (Lm : (Q'.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) (ψ : Q'.G →* Q.G)
    (hF : IsFold Q δ Q' orb Lm ψ) (a' : Q'.B →₀ ℝ) (ha' : a' ∈ aPos Q'.cs) :
    ∃ a ∈ aPos Q.cs, OnRay δ Lm a' a := by
  rcases (fold_ontoAux.mem_parts Q' a').1 ha' with ⟨⟨g,b,rfl⟩,hp⟩ | ⟨b,rfl⟩
  · obtain ⟨i,hi⟩ := hF.orb_ne b
    obtain ⟨t,ht,hs⟩ := fold_ontoAux.ray_simple hF hi
    let a := sig Q (ψ g) (simpleRoot i)
    have he : Lm (sig Q' g (simpleRoot b)) = t • piD δ a := by
      rw [hF.equivar, hs, map_smul, fold_ontoAux.proj_comm hF]
    have hr : a ∈ roots Q.cs := ⟨ψ g,i,rfl⟩
    refine ⟨a, (fold_ontoAux.mem_parts _ _).2 (Or.inl ⟨hr,?_⟩), ⟨t,ht,he⟩⟩
    rcases (F20.Glue.root_nonneg_or_nonpos Q.cs a hr).1 with hn | hn
    · exact hn
    intro j
    obtain ⟨k,hj⟩ := hF.orb_cover j
    have hcoord := DFunLike.congr_fun he j
    rw [fold_ontoAux.coord_lm hF hj, Finsupp.smul_apply, smul_eq_mul] at hcoord
    have hnon : 0 ≤ t * piD δ a j :=
      hcoord ▸ mul_nonneg (fold_ontoAux.coeff_pos hF k).le (hp k)
    have hproj := nonneg_of_mul_nonneg_right hnon ht
    rw [fold_ontoAux.proj_coord] at hproj
    linarith [hn (δ.symm j)]
  · obtain ⟨i,hi⟩ := hF.orb_ne b
    exact ⟨-simpleRoot i, (fold_ontoAux.mem_parts _ _).2 (Or.inr ⟨i,rfl⟩),
      fold_ontoAux.ray_neg hF hi⟩

end HXTW25
