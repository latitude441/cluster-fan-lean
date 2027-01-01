/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base013.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F13.RLine

attribute [local instance high] Finset.decidableDforallFinset

open Real

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The coefficient of `α_{x k}` in `σ(s_{x m} ⋯ s_{x (n-1)}) c_X`: `+1` at even `k < m`, `-1` at even
`k ≥ m`, `0` at odd `k`. -/
noncomputable def coef {n : ℕ} (m : ℕ) (k : Fin n) : ℝ :=
  if Even (k : ℕ) then (if (k : ℕ) < m then 1 else -1) else 0

/-- The closed form `∑_{even l < m} α_l - ∑_{even l ≥ m} α_l`. -/
noncomputable def partialSum {n : ℕ} (x : Fin n → B) (m : ℕ) : B →₀ ℝ :=
  ∑ k : Fin n, coef m k • simpleRoot (x k)

theorem sum_ite_val_eq {n : ℕ} {E : Type*} [AddCommMonoid E] (a : ℕ) (ha : a < n) (v : Fin n → E) :
    ∑ k : Fin n, (if (k : ℕ) = a then v k else 0) = v ⟨a, ha⟩ := by
  rw [Finset.sum_eq_single ⟨a, ha⟩]
  · simp
  · intro b _ hb
    exact ite_eq_right (fun h => hb (Fin.ext h))
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem partialSum_eq_cX {n : ℕ} (x : Fin n → B) : partialSum x n = cX x := by
  unfold partialSum cX
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold coef
  by_cases h1 : Even (k : ℕ)
  · simp [h1, k.isLt]
  · simp [h1]

theorem partialSum_zero {n : ℕ} (x : Fin n → B) : partialSum x 0 = -cX x := by
  unfold partialSum cX
  rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold coef
  split_ifs with h1 h2
  · omega
  · simp
  · simp

/-- One step: `c(m+1) - c(m) = 2 [m even] α_{x m}`. -/
theorem partialSum_succ {n : ℕ} (x : Fin n → B) (m : ℕ) (hm : m < n) :
    partialSum x m = partialSum x (m + 1) -
      (2 * (if Even m then (1 : ℝ) else 0)) • simpleRoot (x ⟨m, hm⟩) := by
  suffices key : partialSum x (m + 1) - partialSum x m =
      (2 * (if Even m then (1 : ℝ) else 0)) • simpleRoot (x ⟨m, hm⟩) by
    rw [← key, sub_sub_cancel]
  unfold partialSum
  rw [← Finset.sum_sub_distrib]
  have h : ∀ k : Fin n, coef (m + 1) k • simpleRoot (x k) - coef m k • simpleRoot (x k) =
      if (k : ℕ) = m then (2 * (if Even m then (1 : ℝ) else 0)) • simpleRoot (x k) else 0 := by
    intro k
    rw [← sub_smul]
    unfold coef
    by_cases hkm : (k : ℕ) = m
    · rw [ite_eq_left hkm]
      subst hkm
      by_cases he : Even (k : ℕ)
      · norm_num [he]
      · simp [he]
    · rw [ite_eq_right hkm]
      split_ifs <;> first | omega | simp
  rw [Finset.sum_congr rfl (fun k _ => h k), sum_ite_val_eq m hm]

theorem sum_ite_val_eq_const {n : ℕ} {E : Type*} [AddCommMonoid E] (a : ℕ) (ha : a < n) (c : E) :
    ∑ _k : Fin n, (if (_k : ℕ) = a then c else 0) = c :=
  sum_ite_val_eq a ha (fun _ => c)

/-- The Gram matrix on a label-3 path: `1` on the diagonal, `-1/2` on consecutive nodes, `0` otherwise. -/
theorem gram {n : ℕ} {x : Fin n → B} (hx : IsLabel3Path M x) (a b : Fin n) :
    CoxeterMatrix.geometricForm M (simpleRoot (x a)) (simpleRoot (x b)) =
      if (a : ℕ) = b then 1 else if (a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a then -(1 / 2) else 0 := by
  split_ifs with h1 h2
  · rw [Fin.ext h1]
    exact Glue.geometricForm_simpleRoot_self _
  · rcases h2 with h2 | h2
    · exact Glue.geometricForm_simpleRoot_of_eq_three (hx.2.1 a b h2)
    · rw [Glue.geometricForm_comm]
      exact Glue.geometricForm_simpleRoot_of_eq_three (hx.2.1 b a h2)
  · rw [not_or] at h2
    exact Glue.geometricForm_simpleRoot_of_eq_two (hx.2.2 a b (fun h => h1 (congrArg Fin.val h)) h2.1 h2.2)

/-- `B(α_{x m}, c(m+1)) = [m even]` on a label-3 path with an odd number of nodes. -/
theorem form_partialSum {n : ℕ} (x : Fin n → B) (hx : IsLabel3Path M x) (hodd : n % 2 = 1) (m : ℕ)
    (hm : m < n) :
    CoxeterMatrix.geometricForm M (simpleRoot (x ⟨m, hm⟩)) (partialSum x (m + 1)) =
      if Even m then 1 else 0 := by
  unfold partialSum
  rw [LinearMap.BilinForm.sum_right]
  simp only [LinearMap.BilinForm.smul_right, gram hx]
  rcases Nat.even_or_odd m with he | ho
  · rw [ite_eq_left he]
    have he' : m % 2 = 0 := Nat.even_iff.mp he
    have h : ∀ k : Fin n, coef (m + 1) k *
        (if m = (k : ℕ) then (1 : ℝ) else if m + 1 = (k : ℕ) ∨ (k : ℕ) + 1 = m then -(1 / 2) else 0) =
        if (k : ℕ) = m then 1 else 0 := by
      intro k
      simp only [coef, Nat.even_iff]
      split_ifs <;> first | omega | norm_num
    rw [Finset.sum_congr rfl (fun k _ => h k), sum_ite_val_eq_const m hm]
  · have hne : ¬ Even m := Nat.not_even_iff_odd.mpr ho
    rw [ite_eq_right hne]
    have ho' : m % 2 = 1 := Nat.odd_iff.mp ho
    have h : ∀ k : Fin n, coef (m + 1) k *
        (if m = (k : ℕ) then (1 : ℝ) else if m + 1 = (k : ℕ) ∨ (k : ℕ) + 1 = m then -(1 / 2) else 0) =
        (if (k : ℕ) = m - 1 then -(1 / 2) else 0) + (if (k : ℕ) = m + 1 then 1 / 2 else 0) := by
      intro k
      simp only [coef, Nat.even_iff]
      split_ifs <;> first | omega | norm_num
    rw [Finset.sum_congr rfl (fun k _ => h k), Finset.sum_add_distrib,
      sum_ite_val_eq_const (m - 1) (by omega), sum_ite_val_eq_const (m + 1) (by omega)]
    norm_num

/-- The closed form: `σ(s_{x m} ⋯ s_{x (n-1)}) c_X = c(m)`. -/
theorem line_drop (cs : CoxeterSystem M W) {n : ℕ} (x : Fin n → B) (hx : IsLabel3Path M x)
    (hodd : n % 2 = 1) (m : ℕ) (hm : m ≤ n) :
    CoxeterSystem.geometricRepresentation cs (cs.wordProd ((List.ofFn x).drop m)) (cX x) =
      partialSum x m := by
  obtain ⟨d, hd⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  induction d generalizing m with
  | zero =>
    obtain rfl : m = n := by omega
    rw [List.drop_eq_nil_of_le (by simp), CoxeterSystem.wordProd_nil,
      Glue.geometricRepresentation_one_apply, partialSum_eq_cX]
  | succ d ih =>
    have hmn : m < n := by omega
    rw [List.drop_eq_getElem_cons (by simpa using hmn), List.getElem_ofFn, CoxeterSystem.wordProd_cons,
      Glue.geometricRepresentation_mul_apply, ih (m + 1) (by omega) (by omega),
      Glue.geometricRepresentation_simple_apply, form_partialSum x hx hodd m hmn,
      partialSum_succ x m hmn]

theorem resU_line_linear (cs : CoxeterSystem M W) {j : ℕ} (hj : 1 ≤ j) (x : Fin (2 * j - 1) → B)
    (hx : IsLabel3Path M x) :
    CoxeterSystem.geometricRepresentation cs (cs.wordProd (List.ofFn x)) (cX x) = -cX x ∧
      CoxeterSystem.geometricRepresentation cs (cs.wordProd (List.ofFn x).reverse) (cX x) =
        -cX x := by
  have hodd : (2 * j - 1) % 2 = 1 := by omega
  have h1 : CoxeterSystem.geometricRepresentation cs (cs.wordProd (List.ofFn x)) (cX x) = -cX x := by
    have h := line_drop cs x hx hodd 0 (Nat.zero_le _)
    rw [List.drop_zero, partialSum_zero] at h
    exact h
  refine ⟨h1, ?_⟩
  rw [CoxeterSystem.wordProd_reverse]
  have h2 := Glue.geometricRepresentation_inv_apply_apply cs (cs.wordProd (List.ofFn x)) (cX x)
  rw [h1, map_neg] at h2
  exact neg_eq_iff_eq_neg.mp h2

end F13.RLine
