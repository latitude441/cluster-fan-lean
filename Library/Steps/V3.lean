/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.E3a
public import Library.Steps.E1
public import Library.Steps.V1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace V3

open F16

/-- a set of pairwise compatible labels are linearly independent in
`V = B →₀ ℝ`; so `|S| ≤ n = |B|`; and the vectors `λ_b`, `b ∈ S`, are linearly independent, for both orders of the
pair `(J, J')` (`J` = the class `e`). -/
def UNIT_V3 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs), ∀ S ∈ gammaC χ,
      LinearIndependent ℝ (fun b : S => (b : B →₀ ℝ)) ∧
      S.card ≤ Fintype.card B ∧
      ∀ e : Bool, LinearIndependent ℝ (fun b : S => E1.lamP χ e (b : B →₀ ℝ))

end V3

namespace HXV3Aux

open F16 HXV1Aux

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable {cs : CoxeterSystem M W} (χ : Bicolouring cs)

/-- Lemma 4.1 for a set of labels given as a `Set`. -/
theorem pivot (S : Set (B →₀ ℝ)) (hS : S ⊆ (aPos cs : Set (B →₀ ℝ))) (hne : S.Nonempty) : HasPivot χ S := by
  obtain ⟨b, hb⟩ := hne
  obtain ⟨n, i, hni⟩ := (F49.rot_neg cs χ).1 b (hS hb)
  exact pivot_iter χ n S hS b hb i hni

/-- The labels of a cluster face are linearly independent (the paper's proof, with the pivot). -/
theorem labels_indep (S : Finset (B →₀ ℝ)) (hS : S ∈ gammaC χ) :
    LinearIndependent ℝ (fun b : S => (b : B →₀ ℝ)) := by
  classical
  have hsub : S ⊆ aPos cs := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hcomp : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Compat χ a b := (Finset.mem_filter.mp hS).2
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hcon
  push_neg at hcon
  set S1 : Set (B →₀ ℝ) := {v | ∃ h : v ∈ S, g ⟨v, h⟩ ≠ 0} with hS1
  have hS1sub : S1 ⊆ (aPos cs : Set (B →₀ ℝ)) := by
    rintro v ⟨h, _⟩
    exact hsub h
  have hS1ne : S1.Nonempty := by
    obtain ⟨x, hx⟩ := hcon
    exact ⟨x.1, x.2, hx⟩
  obtain ⟨a, ⟨haS, hga⟩, d, hd1, _, hd3⟩ := pivot χ S1 hS1sub hS1ne
  have happ : ∑ x : S, g x * d (x : B →₀ ℝ) = 0 := by
    have := congrArg d hg
    rw [map_sum, map_zero] at this
    rw [← this]
    apply Finset.sum_congr rfl
    intro x _
    rw [map_smul, smul_eq_mul]
  have hsingle : ∑ x : S, g x * d (x : B →₀ ℝ) = g ⟨a, haS⟩ := by
    rw [Finset.sum_eq_single (⟨a, haS⟩ : S)]
    · rw [hd1, mul_one]
    · intro x _ hx
      by_cases hgx : g x = 0
      · rw [hgx, zero_mul]
      · have hxa : (x : B →₀ ℝ) ≠ a := by
          intro h
          apply hx
          exact Subtype.ext h
        have hx1 : (x : B →₀ ℝ) ∈ S1 := ⟨x.2, by simpa using hgx⟩
        rw [hd3 _ hx1 hxa (hcomp a haS _ x.2 (Ne.symm hxa)), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hsingle] at happ
  exact hga happ

/-- `(λ_x, α_l) = ± x_l`. -/
theorem lam_simple (e : Bool) (x : B →₀ ℝ) (l : B) :
    E1.formP M (E1.lamP χ e x) (simpleRoot l) = if χ.colour l = e then x l else -x l := by
  classical
  rw [HXE1Aux.lamPair χ e x (simpleRoot l)]
  rw [Finset.sum_eq_single l]
  · by_cases h : χ.colour l = e <;> simp [h, F16.simpleRoot]
  · intro k _ hk
    have : (simpleRoot l : B →₀ ℝ) k = 0 := by
      simp [F16.simpleRoot, Finsupp.single_apply, Ne.symm hk]
    by_cases h : χ.colour k = e <;> simp [h, this]
  · intro h
    exact absurd (Finset.mem_univ l) h

theorem formP_sum_left {ι : Type} (s : Finset ι) (g : ι → ℝ) (u : ι → B →₀ ℝ) (y : B →₀ ℝ) :
    E1.formP M (∑ x ∈ s, g x • u x) y = ∑ x ∈ s, g x * E1.formP M (u x) y := by
  unfold E1.formP
  rw [map_sum, LinearMap.sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The vectors of the labels of a cluster face are linearly independent. -/
theorem lam_indep (e : Bool) (S : Finset (B →₀ ℝ)) (hS : S ∈ gammaC χ) :
    LinearIndependent ℝ (fun b : S => E1.lamP χ e (b : B →₀ ℝ)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 : ∑ x : S, g x • (x : B →₀ ℝ) = 0 := by
    ext l
    have h1 := congrArg (fun v => E1.formP M v (simpleRoot l)) hg
    rw [formP_sum_left] at h1
    have hz : E1.formP M (0 : B →₀ ℝ) (simpleRoot l) = 0 := by
      unfold E1.formP
      rw [map_zero, LinearMap.zero_apply, mul_zero]
    rw [hz] at h1
    simp only [lam_simple] at h1
    have hl : (∑ x : S, g x • (x : B →₀ ℝ)) l = ∑ x : S, g x * (x : B →₀ ℝ) l := by
      show Finsupp.lapply (R := ℝ) l (∑ x : S, g x • (x : B →₀ ℝ)) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [map_smul, Finsupp.lapply_apply, smul_eq_mul]
    rw [hl, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hc : χ.colour l = e
    · simpa [hc] using h1
    · simp only [hc, if_false, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] at h1
      exact h1
  exact (Fintype.linearIndependent_iff.mp (labels_indep χ S hS)) g h0

end HXV3Aux

theorem V3.unitProof_V3 : V3.UNIT_V3 := by
  intro B W _ M _ _ cs χ S hS
  have hli := HXV3Aux.labels_indep χ S hS
  refine ⟨hli, ?_, fun e => HXV3Aux.lam_indep χ e S hS⟩
  have := hli.fintype_card_le_finrank
  rwa [Fintype.card_coe, Module.finrank_finsupp_self] at this
