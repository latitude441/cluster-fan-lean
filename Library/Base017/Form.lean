/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base017.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F17

namespace Form

open Real

variable {B : Type*} {M : CoxeterMatrix B}

/-! ## 1. Gram expansion -/

/-- `B(x α_i, y α_j) = x y (-cos (π / M i j))`. -/
theorem geometricForm_smul_smul (i j : B) (x y : ℝ) :
    CoxeterMatrix.geometricForm M (x • simpleRoot i) (y • simpleRoot j) = x * y * -cos (π / M i j) := by
  simp only [simpleRoot, Finsupp.smul_single_one]
  exact Glue.geometricForm_single_single i j x y

/-- The Gram expansion of two weighted sums of simple roots. -/
theorem geometricForm_sum_smul {ι κ : Type*} (S : Finset ι) (T : Finset κ) (f : ι → B) (g : κ → B)
    (a : ι → ℝ) (b : κ → ℝ) :
    CoxeterMatrix.geometricForm M (∑ s ∈ S, a s • simpleRoot (f s)) (∑ t ∈ T, b t • simpleRoot (g t)) =
      ∑ s ∈ S, ∑ t ∈ T, a s * b t * -cos (π / M (f s) (g t)) := by
  simp only [map_sum, LinearMap.sum_apply, geometricForm_smul_smul]
  exact Finset.sum_comm

/-- An off-diagonal term of a nonnegative combination is `≤ 0`. -/
theorem geometricForm_smul_smul_nonpos {i j : B} (hij : i ≠ j) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    CoxeterMatrix.geometricForm M (x • simpleRoot i) (y • simpleRoot j) ≤ 0 := by
  rw [geometricForm_smul_smul]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hx hy) (Glue.gram_nonpos hij)

/-- **The nonnegative-combination bound.** For `v = Σ_{s ∈ S} a_s α_{f s}` with `a ≥ 0` on `S` and `f` injective on
`S` (distinct simple roots), `B(v, v)` is at most the diagonal `Σ a_s²` plus the terms of any chosen set `E` of
off-diagonal ordered pairs: every other cross term is `≤ 0`. -/
theorem geometricForm_le_of_nonneg {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → B)
    (hf : Set.InjOn f S) (a : ι → ℝ) (ha : ∀ s ∈ S, 0 ≤ a s) (E : Finset (ι × ι)) (hE : E ⊆ S.offDiag) :
    CoxeterMatrix.geometricForm M (∑ s ∈ S, a s • simpleRoot (f s)) (∑ s ∈ S, a s • simpleRoot (f s)) ≤
      ∑ s ∈ S, a s ^ 2 + ∑ e ∈ E, a e.1 * a e.2 * -cos (π / M (f e.1) (f e.2)) := by
  have hsplit : (∑ s ∈ S, ∑ t ∈ S, a s * a t * -cos (π / M (f s) (f t))) =
      (∑ e ∈ S.diag, a e.1 * a e.2 * -cos (π / M (f e.1) (f e.2))) +
        ∑ e ∈ S.offDiag, a e.1 * a e.2 * -cos (π / M (f e.1) (f e.2)) := by
    rw [← Finset.sum_union (Finset.disjoint_diag_offDiag S), Finset.diag_union_offDiag,
      Finset.sum_product]
  have hdiag : (∑ e ∈ S.diag, a e.1 * a e.2 * -cos (π / M (f e.1) (f e.2))) = ∑ s ∈ S, a s ^ 2 := by
    rw [Finset.sum_diag]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only
    rw [Glue.gram_diag]
    ring
  have hoff : (∑ e ∈ S.offDiag, a e.1 * a e.2 * -cos (π / M (f e.1) (f e.2))) ≤
      ∑ e ∈ E, a e.1 * a e.2 * -cos (π / M (f e.1) (f e.2)) := by
    refine Finset.sum_le_sum_of_subset_of_nonpos hE fun e he _ => ?_
    obtain ⟨h1, h2, h12⟩ := Finset.mem_offDiag.mp he
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (ha _ h1) (ha _ h2))
      (Glue.gram_nonpos fun h => h12 (hf h1 h2 h))
  rw [geometricForm_sum_smul, hsplit, hdiag]
  linarith

/-! ## 2. Gram entries of small labels; cos bounds -/

/-- Label `2`: the Gram entry is `0`. -/
theorem gram_of_eq_two {i j : B} (h : M i j = 2) : -cos (π / M i j) = 0 := by
  rw [h, Nat.cast_ofNat, cos_pi_div_two, neg_zero]

/-- Label `3`: the Gram entry is `-1/2`. -/
theorem gram_of_eq_three {i j : B} (h : M i j = 3) : -cos (π / M i j) = -1 / 2 := by
  rw [h, Nat.cast_ofNat, cos_pi_div_three]
  ring

/-- Label `4`: the Gram entry is `-√2/2`. -/
theorem gram_of_eq_four {i j : B} (h : M i j = 4) : -cos (π / M i j) = -(√2 / 2) := by
  rw [h, Nat.cast_ofNat, cos_pi_div_four]

/-- `cos (π / m) ≥ 0` for every label `m ≠ 1` (`π / 0 = 0` in Lean: `m = 0` reads `∞`, `cos 0 = 1`). -/
theorem cos_nonneg_of_ne_one {m : ℕ} (hm : m ≠ 1) : 0 ≤ cos (π / m) := by
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0
    rw [Nat.cast_zero, div_zero, cos_zero]
    norm_num
  · have h2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
    have hle : π / (m : ℝ) ≤ π / 2 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) h2
    have hnn : 0 ≤ π / (m : ℝ) := div_nonneg pi_pos.le (by linarith)
    exact cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hle⟩

/-- `1 ≤ 2 cos² (π / m)` for `m = 0` (`∞`) or `m ≥ 4`. -/
theorem one_le_two_mul_cos_sq {m : ℕ} (hm : m = 0 ∨ 4 ≤ m) : 1 ≤ 2 * cos (π / m) ^ 2 := by
  rcases hm with h0 | h4
  · subst h0
    rw [Nat.cast_zero, div_zero, cos_zero]
    norm_num
  · have h4' : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h4
    have hle : π / (m : ℝ) ≤ π / 4 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) h4'
    have hnn : 0 ≤ π / (m : ℝ) := div_nonneg pi_pos.le (by linarith)
    have hc : cos (π / 4) ≤ cos (π / m) :=
      cos_le_cos_of_nonneg_of_le_pi hnn (by linarith [pi_pos]) hle
    rw [cos_pi_div_four] at hc
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs : 0 ≤ √2 := Real.sqrt_nonneg 2
    nlinarith [mul_self_nonneg (cos (π / m) - √2 / 2), mul_nonneg hs (sub_nonneg.mpr hc)]

/-- `n + 1 < 2 n cos² (π / m)` for `n ≥ 4` and `m = 0` (`∞`) or `m ≥ 5`
(`cos² (π / 5) = (3 + √5)/8 > 5/8 ≥ (n + 1)/(2n)`). -/
theorem lt_two_mul_mul_cos_sq {m n : ℕ} (hm : m = 0 ∨ 5 ≤ m) (hn : 4 ≤ n) :
    (n : ℝ) + 1 < 2 * n * cos (π / m) ^ 2 := by
  have hn' : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rcases hm with h0 | h5
  · subst h0
    rw [Nat.cast_zero, div_zero, cos_zero]
    nlinarith
  · have h5' : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h5
    have hle : π / (m : ℝ) ≤ π / 5 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) h5'
    have hnn : 0 ≤ π / (m : ℝ) := div_nonneg pi_pos.le (by linarith)
    have hc : cos (π / 5) ≤ cos (π / m) :=
      cos_le_cos_of_nonneg_of_le_pi hnn (by linarith [pi_pos]) hle
    rw [cos_pi_div_five] at hc
    have h5s : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hs : 0 ≤ √5 := Real.sqrt_nonneg 5
    have hs2 : 2 < √5 := by nlinarith
    have hpos : 0 ≤ cos (π / m) + (1 + √5) / 4 := by linarith
    have hc2 : (3 + √5) / 8 ≤ cos (π / m) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) hpos]
    nlinarith [mul_le_mul_of_nonneg_left hc2 (by positivity : (0 : ℝ) ≤ 2 * n),
      mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr hs2.le)]

/-! ## 3. Colours along a simple-bond walk -/

/-- Along an injective `p : `c (p s) = c (p 0)` iff `s` is even. -/
theorem colour_eq_iff_even {n : ℕ} {p : Fin n → B} (hinj : Function.Injective p)
    (h3 : ∀ s t : Fin n, (s : ℕ) + 1 = t → M (p s) (p t) = 3) {c : B → Bool}
    (hc : ∀ i j : B, i ≠ j → c i = c j → M i j = 2) (h0 : 0 < n) (s : Fin n) :
    c (p s) = c (p ⟨0, h0⟩) ↔ Even (s : ℕ) := by
  obtain ⟨s, hs⟩ := s
  induction s with
  | zero => exact ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  | succ s ih =>
    have hs' : s < n := by omega
    have ih' : c (p ⟨s, hs'⟩) = c (p ⟨0, h0⟩) ↔ Even s := ih hs'
    have hne : c (p ⟨s + 1, hs⟩) ≠ c (p ⟨s, hs'⟩) := by
      intro heq
      have hd : p ⟨s + 1, hs⟩ ≠ p ⟨s, hs'⟩ := fun he => by
        have := congrArg Fin.val (hinj he)
        simp at this
      have h2 := hc _ _ hd heq
      rw [M.symmetric, h3 ⟨s, hs'⟩ ⟨s + 1, hs⟩ rfl] at h2
      omega
    show c (p ⟨s + 1, hs⟩) = c (p ⟨0, h0⟩) ↔ Even (s + 1)
    rw [Nat.even_add_one, ← ih']
    generalize c (p ⟨s + 1, hs⟩) = x at hne ⊢
    generalize c (p ⟨s, hs'⟩) = y at hne ⊢
    generalize c (p ⟨0, h0⟩) = z
    revert x y z
    decide

end Form

end F17
