/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base017.Form

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F17.End

open Real

variable {B : Type*} {M : CoxeterMatrix B}

/-- if `q 0, …, q (N - 1)` all differ
from `q N` and the label between `q (N - 1)` and `q N` is `3`, then
`B(Σ_{i < N} (i + 1) α_{q i}, (N + 1) α_{q N}) ≤ -(N + 1) N / 2`: the term `i = N - 1` is `N (N + 1) (-1/2)`, every
other term is `≤ 0`. -/
theorem endCross_le {q : ℕ → B} (N : ℕ) (hne : ∀ i, i < N → q i ≠ q N)
    (h3 : ∀ i, i + 1 = N → M (q i) (q N) = 3) :
    CoxeterMatrix.geometricForm M (∑ i ∈ Finset.range N, ((i : ℝ) + 1) • simpleRoot (q i))
      (((N : ℝ) + 1) • simpleRoot (q N)) ≤ -(((N : ℝ) + 1) * N / 2) := by
  simp only [map_sum, LinearMap.sum_apply, Form.geometricForm_smul_smul]
  cases N with
  | zero => simp
  | succ N =>
    rw [Finset.sum_range_succ, Form.gram_of_eq_three (h3 N rfl)]
    refine le_trans (add_le_add (Finset.sum_nonpos fun i hi => ?_) le_rfl) ?_
    · have hi' : i < N := Finset.mem_range.mp hi
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (Glue.gram_nonpos (hne i (by omega)))
    · push_cast
      linarith

/-- along `q` injective on `{0, …, N - 1}` with label
`3` between consecutive nodes, `u_N := Σ_{i < N} (i + 1) α_{q i}` has `B(u_N, u_N) ≤ N (N + 1) / 2`.  Induction on
`N`: `B(u_{N+1}, u_{N+1}) = B(u_N, u_N) + 2 B(u_N, (N + 1) α_{q N}) + (N + 1)² ≤ N (N + 1)/2 - N (N + 1) + (N + 1)²
= (N + 1) (N + 2) / 2`. -/
theorem endPartial_le {q : ℕ → B} (N : ℕ) (hinj : ∀ i j, i < N → j < N → q i = q j → i = j)
    (h3 : ∀ i, i + 1 < N → M (q i) (q (i + 1)) = 3) :
    CoxeterMatrix.geometricForm M (∑ i ∈ Finset.range N, ((i : ℝ) + 1) • simpleRoot (q i))
      (∑ i ∈ Finset.range N, ((i : ℝ) + 1) • simpleRoot (q i)) ≤ (N : ℝ) * ((N : ℝ) + 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIH := ih (fun i j hi hj h => hinj i j (by omega) (by omega) h) (fun i hi => h3 i (by omega))
    have hcross := endCross_le (M := M) (q := q) N
      (fun i hi h => by have := hinj i N (by omega) (by omega) h; omega)
      (fun i hi => by have := h3 i (by omega); rwa [hi] at this)
    have hcomm := Glue.geometricForm_comm (M := M) (((N : ℝ) + 1) • simpleRoot (q N))
      (∑ i ∈ Finset.range N, ((i : ℝ) + 1) • simpleRoot (q i))
    have hxx : CoxeterMatrix.geometricForm M (((N : ℝ) + 1) • simpleRoot (q N))
        (((N : ℝ) + 1) • simpleRoot (q N)) = ((N : ℝ) + 1) ^ 2 := by
      rw [Form.geometricForm_smul_smul, Glue.gram_diag]
      ring
    rw [Finset.sum_range_succ]
    simp only [map_add, LinearMap.add_apply]
    push_cast
    linarith

/-- Fin n → B` is injective with label `3` between consecutive nodes, and `k` is outside the path, then the label
between the last node `p e` and `k` is finite and at most `4`. -/
theorem ncLocal_end' (hPD : PosDef M) {n : ℕ} (hn : 4 ≤ n) (p : Fin n → B) (hinj : Function.Injective p)
    (h3 : ∀ s t : Fin n, (s : ℕ) + 1 = t → M (p s) (p t) = 3) {k : B} (hk : k ∉ Set.range p) (e : Fin n)
    (he : (e : ℕ) + 1 = n) : M (p e) k ≠ 0 ∧ M (p e) k ≤ 4 := by
  classical
  have hpek : p e ≠ k := fun h => hk ⟨e, h⟩
  have hm1 : M (p e) k ≠ 1 := M.off_diagonal _ _ hpek
  by_contra hcon
  -- `m := M (p e) k` is `0` (read as `∞`) or at least `5`
  have hm : M (p e) k = 0 ∨ 5 ≤ M (p e) k := by omega
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = cos (π / M (p e) k) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; exact Form.cos_nonneg_of_ne_one hm1
  have hcn : (n : ℝ) + 1 < 2 * n * c ^ 2 := by rw [hc]; exact Form.lt_two_mul_mul_cos_sq hm hn
  -- the path read on `ℕ`
  obtain ⟨q, hq⟩ : ∃ q : ℕ → B, ∀ (i : ℕ) (hi : i < n), q i = p ⟨i, hi⟩ :=
    ⟨fun i => if hi : i < n then p ⟨i, hi⟩ else k, fun i hi => by simp [hi]⟩
  have hqinj : ∀ i j, i < n → j < n → q i = q j → i = j := by
    intro i j hi hj h
    rw [hq i hi, hq j hj] at h
    exact congrArg Fin.val (hinj h)
  have hq3 : ∀ i, i + 1 < n → M (q i) (q (i + 1)) = 3 := by
    intro i hi
    rw [hq i (by omega), hq (i + 1) hi]
    exact h3 _ _ rfl
  have hqk : ∀ i, i < n → q i ≠ k := by
    intro i hi h
    rw [hq i hi] at h
    exact hk ⟨_, h⟩
  have hqe : q (n - 1) = p e := by
    rw [hq (n - 1) (by omega)]
    exact congrArg p (Fin.ext (show n - 1 = (e : ℕ) by omega))
  -- the library's test vector `v = u + n c α_k`, `u = Σ_{i < n} (i + 1) α_{q i}`
  obtain ⟨u, hu⟩ : ∃ u : B →₀ ℝ, u = ∑ i ∈ Finset.range n, ((i : ℝ) + 1) • simpleRoot (q i) :=
    ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : B →₀ ℝ, w = ((n : ℝ) * c) • simpleRoot k := ⟨_, rfl⟩
  -- (i) `B(u, u) ≤ n (n + 1) / 2`
  have huu : CoxeterMatrix.geometricForm M u u ≤ (n : ℝ) * ((n : ℝ) + 1) / 2 := by
    rw [hu]
    exact endPartial_le n hqinj hq3
  -- (ii) `B(u, n c α_k) ≤ n (n c) (-c)`: the term `i = n - 1` (the node `p e`), the others are `≤ 0`
  have huw : CoxeterMatrix.geometricForm M u w ≤ -(((n : ℝ) * c) ^ 2) := by
    rw [hu, hw]
    simp only [map_sum, LinearMap.sum_apply, Form.geometricForm_smul_smul]
    have hsub : ({n - 1} : Finset ℕ) ⊆ Finset.range n := by
      rw [Finset.singleton_subset_iff, Finset.mem_range]
      omega
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonpos hsub fun i hi _ => ?_) ?_
    · exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg n) hc0))
        (Glue.gram_nonpos (hqk i (Finset.mem_range.mp hi)))
    · rw [Finset.sum_singleton, hqe, ← hc]
      have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast (show n - 1 + 1 = n by omega)
      rw [hn1]
      apply le_of_eq
      ring
  -- (iii) `B(v, v) = B(u, u) + 2 B(u, w) + B(w, w) ≤ n (n + 1)/2 - n² c² < 0`
  obtain ⟨v, hv⟩ : ∃ v : B →₀ ℝ, v = u + w := ⟨_, rfl⟩
  have hvv : CoxeterMatrix.geometricForm M v v < 0 := by
    have hcomm := Glue.geometricForm_comm (M := M) w u
    have hww : CoxeterMatrix.geometricForm M w w = ((n : ℝ) * c) ^ 2 := by
      rw [hw, Form.geometricForm_smul_smul, Glue.gram_diag]
      ring
    have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hmul := mul_lt_mul_of_pos_left hcn hpos
    rw [hv]
    simp only [map_add, LinearMap.add_apply]
    nlinarith
  by_cases h0 : v = 0
  · rw [h0] at hvv
    simp at hvv
  · exact absurd (hPD v h0) (not_lt.mpr hvv.le)

end F17.End
