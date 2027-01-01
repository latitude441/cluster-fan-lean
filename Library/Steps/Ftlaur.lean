/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Ftcut

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FTLAUR

open F1 F16 F74 Module FANCHAR
open HXT41 (levIdx)
open LaurentPolynomial

set_option linter.unusedSectionVars false

section Defs0
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- `K` is the matrix of the coefficients `K_ba` of the roots of `a` in the lifts of `a'`. The pair of lifts is the pair of the window of `G`: if `b` is at the
lift number `0`, the lift of `a` has the number `num`; if `a` is at the lift number `0`, the lift of `b` has the number `-num`. -/
def IsDual (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (K : Matrix B B ℝ) : Prop := ∀ i, a i = ∑ j, K j i • lft χ (-num χ (a i) (a' j)) (a' j)

/-- `G(z) = (G_ab z^(E_ab))`. -/
noncomputable def Gz (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) : Matrix B B ℝ[T;T⁻¹] := Matrix.of fun i j => C (G i j) * T (Eab χ a a' i j)

/-- `K(1/z) = (K_ba z^(-E_ab))`. -/
noncomputable def Kz (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (K : Matrix B B ℝ) : Matrix B B ℝ[T;T⁻¹] := Matrix.of fun j i => C (K j i) * T (-Eab χ a a' i j)

end Defs0

/-- Let `a`, `a'` list two clusters of a finite irreducible Coxeter system. There is exactly one window matrix `G` and exactly one dual matrix `K`, and the matrices
`G(z) = (G_ab z^(E_ab))` and `K(1/z) = (K_ba z^(-E_ab))` over the Laurent polynomials are inverse to each other. -/
def UNIT_FTLAUR : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (a a' : B → B →₀ ℝ), Lists χ a → Lists χ a' →
      (∃! G : Matrix B B ℝ, IsWindow χ a a' G) ∧ (∃! K : Matrix B B ℝ, IsDual χ a a' K) ∧
      ∀ G K : Matrix B B ℝ, IsWindow χ a a' G → IsDual χ a a' K → Gz χ a a' G * Kz χ a a' K = 1 ∧ Kz χ a a' K * Gz χ a a' G = 1

end FTLAUR

namespace FTLAUR

open F1 F16 F74 Module FANCHAR
open HXT41 (levIdx)
open LaurentPolynomial

section Defs
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

end Defs

theorem graded_sum {B : Type} [Fintype B] {N : Type} [AddCommGroup N] [Module ℝ N] (c : B → ℝ) (n : B → ℤ) (f : ℤ → N) (P : Prop) [Decidable P]
    (h : ∀ k : ℤ, (∑ i, if n i = k then c i else 0) = if P ∧ k = 0 then 1 else 0) : ∑ i, c i • f (n i) = if P then f 0 else 0 := by
  have e : ∑ i, Finsupp.single (n i) (c i) = if P then Finsupp.single (0 : ℤ) (1 : ℝ) else 0 := by
    ext k
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply]
    rw [h k]
    by_cases hP : P
    · simp only [hP, true_and, ite_true, Finsupp.single_apply, eq_comm]
    · simp [hP]
  have e2 := congrArg (Finsupp.linearCombination ℝ f) e
  rw [map_sum] at e2
  simp only [Finsupp.linearCombination_single] at e2
  rw [e2]
  split_ifs
  · rw [Finsupp.linearCombination_single, one_smul]
  · rw [map_zero]

theorem unitProof_FTLAUR : UNIT_FTLAUR := by
  intro B W _ _ M _ _ cs hM χ a a' ha ha'
  obtain ⟨G0, hP, hw, -, hu⟩ := pr cs χ hM ha ha'
  obtain ⟨K, σ, hKt, hKx, hKG⟩ := fwd cs χ hM ha ha' hP hw
  have hL : (0 : ℤ) < (χ.order : ℤ) + 2 := by positivity
  have htime : ∀ i j, (levIdx χ (a' j) : ℤ) - χ.order ≤ levIdx χ (a i) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2) ∧
      (levIdx χ (a i) : ℤ) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2) ≤ levIdx χ (a' j) + 1 := fun i j => hP.time i j
  have hσ : ∀ i j, K i j ≠ 0 → σ i j = -num χ (a i) (a' j) := by
    intro i j h
    obtain ⟨u, -, hu⟩ := FANTRANS.lift_unique ((χ.order : ℤ) + 2) (levIdx χ (a' j)) (levIdx χ (a i) - 1) hL
    have h1 := hKt i j h
    have h2 := htime i j
    unfold time at h1
    exact (hu (σ i j) ⟨by linarith [h1.1], by linarith [h1.2]⟩).trans (hu (-num χ (a i) (a' j)) ⟨by linarith [h2.2], by linarith [h2.1]⟩).symm
  have hK0 : IsDual χ a a' (Matrix.of fun j i => K i j) := fun i => by
    conv_lhs => rw [hKx i]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.of_apply]
    by_cases h : K i j = 0
    · rw [h, zero_smul, zero_smul]
    · rw [hσ i j h]
  have hKu : ∀ K' : Matrix B B ℝ, IsDual χ a a' K' → K' = Matrix.of fun j i => K i j := by
    intro K' hK'
    ext j i
    have hli := FTCUT.win_lin cs χ hM ha' (levIdx χ (a i) - 1) (fun j => -num χ (a i) (a' j)) fun j => by
      have h2 := htime i j
      unfold time
      constructor <;> linarith [h2.1, h2.2]
    rw [Fintype.linearIndependent_iff] at hli
    have := hli (fun j => K' j i - K i j) (by
      simp only [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 ((hK' i).symm.trans (hK0 i))) j
    exact sub_eq_zero.1 this
  refine ⟨⟨G0, hw, hu⟩, ⟨_, hK0, hKu⟩, fun G K' hG hK' => ?_⟩
  obtain rfl := hu G hG
  rw [hKu K' hK']
  have key : Kz χ a a' (Matrix.of fun j i => K i j) * Gz χ a a' G = 1 := by
    ext1 b j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 := graded_sum (fun i => K i b * G i j) (fun i => σ i b + num χ (a i) (a' j))
      (fun k => (T ((levIdx χ (a' j) : ℤ) - levIdx χ (a' b) - k * ((χ.order : ℤ) + 2)) : ℝ[T;T⁻¹])) (b = j) (hKG b j)
    have h2 : (if b = j then (T ((levIdx χ (a' j) : ℤ) - levIdx χ (a' b) - 0 * ((χ.order : ℤ) + 2)) : ℝ[T;T⁻¹]) else 0) = if b = j then 1 else 0 := by
      split_ifs with h
      · subst h; simp
      · rfl
    rw [← h2, ← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Kz, Gz, Matrix.of_apply]
    by_cases h : K i b = 0
    · rw [h]; simp
    · rw [hσ i b h, LaurentPolynomial.smul_eq_C_mul, map_mul]
      have e : (T ((levIdx χ (a' j) : ℤ) - levIdx χ (a' b) - (-num χ (a i) (a' b) + num χ (a i) (a' j)) * ((χ.order : ℤ) + 2)) : ℝ[T;T⁻¹]) =
          T (-Eab χ a a' i b) * T (Eab χ a a' i j) := by
        rw [← T_add]; congr 1; unfold Eab time; ring
      rw [e]; ring
  exact ⟨mul_eq_one_comm.1 key, key⟩

end FTLAUR
