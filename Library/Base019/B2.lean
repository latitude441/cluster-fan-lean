/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base019.Glue
public import Library.Base019.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F19

namespace B2

section PathSums

/-- `∑_{s : Fin n} [s = m] = [m < n]`. -/
theorem sum_ite_val_eq (n m : ℕ) :
    (∑ s : Fin n, if (s : ℕ) = m then (1 : ℝ) else 0) = if m < n then 1 else 0 := by
  split_ifs with hm
  · rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro b _ hb
      rw [ite_eq_right]
      intro h
      exact hb (Fin.ext h)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · apply Finset.sum_eq_zero
    intro s _
    rw [ite_eq_right]
    intro h
    exact hm (h ▸ s.isLt)

/-- The Gram row of a label-3 path at an interior node: `1 - 1/2 - 1/2 = 0`. -/
theorem sum_gram_row_mid {n : ℕ} (a : Fin n) (h1 : 1 ≤ (a : ℕ)) (h2 : (a : ℕ) + 1 < n) :
    (∑ s : Fin n, if (a : ℕ) = s then (1 : ℝ) else
        if (a : ℕ) + 1 = s ∨ (s : ℕ) + 1 = a then -(1 / 2) else 0) = 0 := by
  have hpt : ∀ s : Fin n, (if (a : ℕ) = s then (1 : ℝ) else
        if (a : ℕ) + 1 = s ∨ (s : ℕ) + 1 = a then -(1 / 2) else 0) =
      (if (s : ℕ) = a then 1 else 0) - 1 / 2 * (if (s : ℕ) = a + 1 then 1 else 0) -
        1 / 2 * (if (s : ℕ) = a - 1 then 1 else 0) := by
    intro s
    split_ifs <;> first | omega | norm_num
  rw [Finset.sum_congr rfl (fun s _ => hpt s), Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_ite_val_eq, sum_ite_val_eq, sum_ite_val_eq,
    ite_eq_left a.isLt, ite_eq_left h2, ite_eq_left (by omega : (a : ℕ) - 1 < n)]
  norm_num

/-- The Gram row of a label-3 path at its first node: `1 - 1/2 = 1/2`. -/
theorem sum_gram_row_zero {n : ℕ} (a : Fin n) (h0 : (a : ℕ) = 0) (h2 : 1 < n) :
    (∑ s : Fin n, if (a : ℕ) = s then (1 : ℝ) else
        if (a : ℕ) + 1 = s ∨ (s : ℕ) + 1 = a then -(1 / 2) else 0) = 1 / 2 := by
  have hpt : ∀ s : Fin n, (if (a : ℕ) = s then (1 : ℝ) else
        if (a : ℕ) + 1 = s ∨ (s : ℕ) + 1 = a then -(1 / 2) else 0) =
      (if (s : ℕ) = a then 1 else 0) - 1 / 2 * (if (s : ℕ) = a + 1 then 1 else 0) := by
    intro s
    split_ifs <;> first | omega | norm_num
  rw [Finset.sum_congr rfl (fun s _ => hpt s), Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_ite_val_eq, sum_ite_val_eq, ite_eq_left a.isLt, ite_eq_left (by omega : (a : ℕ) + 1 < n)]
  norm_num

end PathSums

section Coordinates

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `c*_{p a} = 1` (the path is injective). -/
theorem cStar_apply_self {n : ℕ} {p : Fin n → B} (hinj : Function.Injective p) (a : Fin n) :
    b2cStar p (p a) = 1 := by
  rw [b2cStar, Finsupp.finsetSum_apply, Finset.sum_eq_single a]
  · exact Glue.simpleRoot_apply_self _
  · intro s _ hs
    exact Glue.simpleRoot_apply_of_ne (fun h => hs (hinj h).symm)
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- `c*` is nonnegative. -/
theorem cStar_nonneg {n : ℕ} (p : Fin n → B) (i : B) : 0 ≤ b2cStar p i := by
  rw [b2cStar, Finsupp.finsetSum_apply]
  exact Finset.sum_nonneg (fun s _ => Glue.isNonneg_simpleRoot (p s) i)

/-- `c (p a) = Y ↔ a` even (`Glue.alternation`). -/
theorem colour_iff {q : ℕ} {p : Fin (2 * q + 2) → B} (hp : IsLabel3Path M p) {c : B → Bool}
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (a : Fin (2 * q + 2)) :
    c (p a) = c (p 0) ↔ Even (a : ℕ) :=
  Glue.alternation p hp c hc a a.isLt (by omega)

/-- The second node of the path has the other colour. -/
theorem colour_one_ne {q : ℕ} {p : Fin (2 * q + 2) → B} (hp : IsLabel3Path M p) {c : B → Bool}
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) :
    c (p ⟨1, by omega⟩) ≠ c (p 0) := fun h =>
  Nat.not_even_one ((colour_iff hp hc ⟨1, by omega⟩).mp h)

theorem not_mem_range_of_mem_b2N {n : ℕ} {p : Fin n → B} {k : B} (hk : k ∈ b2N M p) :
    k ∉ Set.range p :=
  hk.1

theorem mem_b2N_of {n : ℕ} {p : Fin n → B} {k : B} (hk : k ∉ Set.range p) {s : Fin n}
    (hs : Odd (s : ℕ)) (hadj : (coxeterGraph M).Adj (p s) k) : k ∈ b2N M p :=
  ⟨hk, p s, ⟨s, hs, rfl⟩, hadj⟩

open Classical in
/-- `n_k := ∑_s [s odd, k ∈ N', p s ~ k] cos (π / M (p s) k)`: -/
noncomputable def nC (M : CoxeterMatrix B) {n : ℕ} (p : Fin n → B) (k : B) : ℝ :=
  ∑ s : Fin n, if Odd (s : ℕ) ∧ k ∈ b2N M p ∧ (coxeterGraph M).Adj (p s) k then
    Real.cos (Real.pi / M (p s) k) else 0

theorem nC_of_not_mem {n : ℕ} {p : Fin n → B} {k : B} (hk : k ∉ b2N M p) : nC M p k = 0 := by
  rw [nC]
  apply Finset.sum_eq_zero
  intro s _
  rw [ite_eq_right]
  exact fun h => hk h.2.1

theorem nC_path {n : ℕ} {p : Fin n → B} (a : Fin n) : nC M p (p a) = 0 :=
  nC_of_not_mem (fun h => not_mem_range_of_mem_b2N h ⟨a, rfl⟩)

/-- `n_k α_{p 0}(k) = 0` (`p 0` is on the path, so `n_{p 0} = 0`). -/
theorem nC_mul_simpleRoot {n : ℕ} {p : Fin n → B} (a : Fin n) (k : B) :
    nC M p k * simpleRoot (p a) k = 0 := by
  by_cases hk : k = p a
  · rw [hk, nC_path, zero_mul]
  · rw [Glue.simpleRoot_apply_of_ne hk, mul_zero]

/-- `B(α_{p a}, c*) = (1/2) α_{p 0}(p a)` for an even `a` (`1/2` at `a = 0`, `0` for even `a ≥ 2`). -/
theorem form_simpleRoot_cStar_path {q : ℕ} {p : Fin (2 * q + 2) → B} (hp : IsLabel3Path M p)
    (a : Fin (2 * q + 2)) (ha : Even (a : ℕ)) :
    CoxeterMatrix.geometricForm M (simpleRoot (p a)) (b2cStar p) = 1 / 2 * simpleRoot (p 0) (p a) := by
  rw [b2cStar, map_sum, Finset.sum_congr rfl (fun s _ => Glue.gram_of_isLabel3Path hp a s)]
  by_cases ha0 : (a : ℕ) = 0
  · have h0 : a = 0 := Fin.ext (by simp [ha0])
    rw [sum_gram_row_zero a ha0 (by omega), h0, Glue.simpleRoot_apply_self]
    norm_num
  · have hlt := a.isLt
    have h2 : (a : ℕ) + 1 < 2 * q + 2 := by
      obtain ⟨r, hr⟩ := ha
      omega
    have hne : p a ≠ p 0 := fun h => ha0 (by rw [hp.1 h]; simp)
    rw [sum_gram_row_mid a (by omega) h2, Glue.simpleRoot_apply_of_ne hne]
    norm_num

/-- even path
nodes have colour `Y`. -/
theorem form_simpleRoot_cStar {q : ℕ} {p : Fin (2 * q + 2) → B} (hp : IsLabel3Path M p)
    {c : B → Bool} (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) {j : B} (hj : c j = c (p 0)) :
    CoxeterMatrix.geometricForm M (simpleRoot j) (b2cStar p) =
      1 / 2 * simpleRoot (p 0) j - nC M p j := by
  by_cases hjr : j ∈ Set.range p
  · obtain ⟨a, rfl⟩ := hjr
    rw [nC_path a, sub_zero]
    exact form_simpleRoot_cStar_path hp a ((colour_iff hp hc a).mp hj)
  · have hj0 : j ≠ p 0 := fun h => hjr ⟨0, h.symm⟩
    rw [Glue.simpleRoot_apply_of_ne hj0, mul_zero, zero_sub, nC, ← Finset.sum_neg_distrib, b2cStar,
      map_sum]
    apply Finset.sum_congr rfl
    intro s _
    have hjs : j ≠ p s := fun h => hjr ⟨s, h.symm⟩
    by_cases hcond : Odd (s : ℕ) ∧ j ∈ b2N M p ∧ (coxeterGraph M).Adj (p s) j
    · rw [ite_eq_left hcond, Glue.geometricForm_simpleRoot_simpleRoot, M.symmetric]
    · rw [ite_eq_right hcond, neg_zero]
      rcases Nat.even_or_odd (s : ℕ) with hs | hs
      · exact Glue.geometricForm_simpleRoot_of_colour_eq hc hjs
          (hj.trans ((colour_iff hp hc s).mpr hs).symm)
      · have hnadj : ¬ (coxeterGraph M).Adj (p s) j := fun hadj =>
          hcond ⟨hs, mem_b2N_of hjr hs hadj, hadj⟩
        exact Glue.geometricForm_simpleRoot_of_not_adj hjs (fun h => hnadj h.symm)

/-- `Fc*_j = c*_j` off the colour `Y` (the formula (C), `hT.1`). -/
theorem Fc_apply_of_ne [Fintype B] (cs : CoxeterSystem M W) {q : ℕ} {p : Fin (2 * q + 2) → B}
    {c : B → Bool} (hT : Defs.TProdFacts cs c) {j : B} (hj : c j ≠ c (p 0)) :
    b2Fc cs c p j = b2cStar p j := by
  rw [b2Fc, hT.1, ite_eq_right hj]

theorem Fc_apply [Fintype B] (cs : CoxeterSystem M W) {q : ℕ} {p : Fin (2 * q + 2) → B}
    (hp : IsLabel3Path M p) {c : B → Bool} (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2)
    (hT : Defs.TProdFacts cs c) (hN : Defs.NCLocalA M c p) (j : B) :
    b2Fc cs c p j = b2cStar p j - simpleRoot (p 0) j + 2 * nC M p j := by
  rw [b2Fc, hT.1]
  by_cases hj : c j = c (p 0)
  · rw [ite_eq_left hj, form_simpleRoot_cStar hp hc hj]
    ring
  · rw [ite_eq_right hj, Glue.simpleRoot_apply_of_ne (fun h => hj (by rw [h])),
      nC_of_not_mem (fun hk => hj (hN j hk).1)]
    ring

open Classical in
/-- `Fc* = c* - α_{p 0} + ∑` over the `I`-`N'` edges of `2 cos (π / m) α_k`. -/
theorem Fc_eq_formula [Fintype B] (cs : CoxeterSystem M W) {q : ℕ} {p : Fin (2 * q + 2) → B}
    (hp : IsLabel3Path M p) {c : B → Bool} (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2)
    (hT : Defs.TProdFacts cs c) (hN : Defs.NCLocalA M c p) :
    b2Fc cs c p = b2cStar p - simpleRoot (p 0) +
        (∑ s : Fin (2 * q + 2), ∑ k : B,
          if Odd (s : ℕ) ∧ k ∈ b2N M p ∧ (coxeterGraph M).Adj (p s) k then
            (2 * Real.cos (Real.pi / M (p s) k)) • simpleRoot k
          else 0) := by
  ext j
  rw [Fc_apply cs hp hc hT hN j, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.finsetSum_apply, nC,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j]
  · split_ifs <;> simp [Glue.simpleRoot_apply_self]
  · intro k _ hkj
    split_ifs <;> simp [Glue.simpleRoot_apply_of_ne (Ne.symm hkj)]
  · intro h
    exact absurd (Finset.mem_univ j) h

open Classical in

theorem nC_sq {q : ℕ} {p : Fin (2 * q + 2) → B} {c : B → Bool} (hN : Defs.NCLocalA M c p) (k : B) :
    nC M p k ^ 2 = ∑ s : Fin (2 * q + 2),
      if Odd (s : ℕ) ∧ k ∈ b2N M p ∧ (coxeterGraph M).Adj (p s) k then
        Real.cos (Real.pi / M (p s) k) ^ 2 else 0 := by
  by_cases hk : k ∈ b2N M p
  · obtain ⟨_, s0, hs0, hadj0, huniq⟩ := hN k hk
    have hP : Odd (s0 : ℕ) ∧ k ∈ b2N M p ∧ (coxeterGraph M).Adj (p s0) k := ⟨hs0, hk, hadj0⟩
    have hne : ∀ s, s ≠ s0 → ¬ (Odd (s : ℕ) ∧ k ∈ b2N M p ∧ (coxeterGraph M).Adj (p s) k) :=
      fun s hs h => hs (huniq s h.2.2)
    rw [nC, Finset.sum_eq_single s0, Finset.sum_eq_single s0, ite_eq_left hP, ite_eq_left hP]
    all_goals
      first
      | (intro s _ hs; exact ite_eq_right (hne s hs))
      | (intro h; exact absurd (Finset.mem_univ s0) h)
  · rw [nC_of_not_mem hk, Finset.sum_eq_zero]
    · ring
    · intro s _
      exact ite_eq_right (fun h => hk h.2.1)

/-- `S = 4 ∑_k n_k²` (`b2S`'s double sum over the `I`-`N'` edges, regrouped by `k`). -/
theorem b2S_eq [Fintype B] {q : ℕ} {p : Fin (2 * q + 2) → B} {c : B → Bool}
    (hN : Defs.NCLocalA M c p) : b2S M p = 4 * ∑ k, nC M p k ^ 2 := by
  rw [b2S, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [nC_sq hN k, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs <;> ring

/-- Expansion of `B` in its first argument over all of `B` (finite index set). -/
theorem form_eq_sum_univ [Fintype B] (v x : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M v x = ∑ k, v k * CoxeterMatrix.geometricForm M (simpleRoot k) x := by
  rw [Glue.form_eq_sum]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k _ hk
  rw [Finsupp.notMem_support_iff.mp hk, zero_mul]

theorem cStar_mem_roots (cs : CoxeterSystem M W) {q : ℕ} {p : Fin (2 * q + 2) → B}
    (hW : Defs.WPFacts cs p) : b2cStar p ∈ roots cs :=
  ⟨b2wP cs p, p 0, hW⟩

theorem cStar_mem_positiveRoots (cs : CoxeterSystem M W) {q : ℕ} {p : Fin (2 * q + 2) → B}
    (hW : Defs.WPFacts cs p) : b2cStar p ∈ positiveRoots cs :=
  ⟨cStar_mem_roots cs hW, fun i => cStar_nonneg p i⟩

/-- `Fc*` is a root. -/
theorem Fc_mem_roots [Fintype B] (cs : CoxeterSystem M W) {q : ℕ} {p : Fin (2 * q + 2) → B}
    (c : B → Bool) (hW : Defs.WPFacts cs p) : b2Fc cs c p ∈ roots cs :=
  Glue.geometricRepresentation_mem_roots cs _ (cStar_mem_roots cs hW)

/-- a root with the coordinate `Fc*_{p 1} = c*_{p 1} = 1 > 0`. -/
theorem Fc_mem_positiveRoots [Fintype B] (cs : CoxeterSystem M W) {q : ℕ} {p : Fin (2 * q + 2) → B}
    (hp : IsLabel3Path M p) {c : B → Bool} (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2)
    (hT : Defs.TProdFacts cs c) (hW : Defs.WPFacts cs p) : b2Fc cs c p ∈ positiveRoots cs := by
  refine Glue.mem_positiveRoots_of_pos cs (Fc_mem_roots cs c hW) (i := p ⟨1, by omega⟩) ?_
  rw [Fc_apply_of_ne cs hT (colour_one_ne hp hc), cStar_apply_self hp.1]
  norm_num

theorem form_cStar_Fc [Fintype B] (cs : CoxeterSystem M W) {q : ℕ} {p : Fin (2 * q + 2) → B}
    (hp : IsLabel3Path M p) {c : B → Bool} (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2)
    (hT : Defs.TProdFacts cs c) (hN : Defs.NCLocalA M c p) (hW : Defs.WPFacts cs p) :
    CoxeterMatrix.geometricForm M (b2cStar p) (b2Fc cs c p) = (1 - b2S M p) / 2 := by
  have h1 : ∑ k, b2cStar p k * CoxeterMatrix.geometricForm M (simpleRoot k) (b2cStar p) = 1 := by
    rw [← form_eq_sum_univ]
    exact Glue.form_self_of_mem_roots cs (cStar_mem_roots cs hW)
  have h2 : ∑ k, simpleRoot (p 0) k * CoxeterMatrix.geometricForm M (simpleRoot k) (b2cStar p) =
      1 / 2 := by
    rw [← form_eq_sum_univ, form_simpleRoot_cStar hp hc rfl, Glue.simpleRoot_apply_self, nC_path]
    norm_num
  have h3 : ∀ k, nC M p k * CoxeterMatrix.geometricForm M (simpleRoot k) (b2cStar p) =
      -(nC M p k ^ 2) := by
    intro k
    by_cases hk : c k = c (p 0)
    · rw [form_simpleRoot_cStar hp hc hk]
      have h0 := nC_mul_simpleRoot (M := M) (p := p) 0 k
      linear_combination (1 / 2 : ℝ) * h0
    · rw [nC_of_not_mem (fun h => hk (hN k h).1)]
      ring
  have hterm : ∀ k, b2Fc cs c p k * CoxeterMatrix.geometricForm M (simpleRoot k) (b2cStar p) =
      b2cStar p k * CoxeterMatrix.geometricForm M (simpleRoot k) (b2cStar p) -
        simpleRoot (p 0) k * CoxeterMatrix.geometricForm M (simpleRoot k) (b2cStar p) -
          2 * nC M p k ^ 2 := by
    intro k
    rw [Fc_apply cs hp hc hT hN k]
    linear_combination 2 * h3 k
  rw [Glue.geometricForm_comm, form_eq_sum_univ, Finset.sum_congr rfl (fun k _ => hterm k),
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, h1, h2, ← Finset.mul_sum, b2S_eq hN]
  ring

theorem b2S_lt_three [Finite W] [Fintype B] (cs : CoxeterSystem M W) {q : ℕ} {p : Fin (2 * q + 2) → B}
    (hp : IsLabel3Path M p) {c : B → Bool} (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2)
    (hT : Defs.TProdFacts cs c) (hN : Defs.NCLocalA M c p) (hW : Defs.WPFacts cs p) :
    b2S M p < 3 := by
  have hv : b2cStar p + b2Fc cs c p ≠ 0 := by
    intro h
    have h' := DFunLike.congr_fun h (p ⟨1, by omega⟩)
    rw [Finsupp.add_apply, Fc_apply_of_ne cs hT (colour_one_ne hp hc), cStar_apply_self hp.1,
      Finsupp.coe_zero, Pi.zero_apply] at h'
    norm_num at h'
  have hpos := Glue.geometricForm_pos cs _ hv
  rw [LinearMap.map_add₂, map_add, map_add, Glue.geometricForm_comm (b2Fc cs c p) (b2cStar p),
    Glue.form_self_of_mem_roots cs (cStar_mem_roots cs hW),
    Glue.form_self_of_mem_roots cs (Fc_mem_roots cs c hW), form_cStar_Fc cs hp hc hT hN hW] at hpos
  linarith

/-- in
`(1, 3)` it is `2`. -/
theorem b2S_eq_two [Fintype B] {q : ℕ} {p : Fin (2 * q + 2) → B}
    (hL : ∀ s : Fin (2 * q + 2), Odd (s : ℕ) → ∀ k ∈ b2N M p, (coxeterGraph M).Adj (p s) k →
      M (p s) k = 3 ∨ (M (p s) k = 4 ∧ (s : ℕ) = 2 * q + 1 ∧
        ∀ k' ∈ b2N M p, (coxeterGraph M).Adj (p s) k' → k' = k))
    (h1 : 1 < b2S M p) (h3 : b2S M p < 3) : b2S M p = 2 := by
  classical
  obtain ⟨N, hSN⟩ : ∃ N : ℕ, b2S M p = N := by
    refine ⟨∑ s : Fin (2 * q + 2), ∑ k : B,
      if Odd (s : ℕ) ∧ k ∈ b2N M p ∧ (coxeterGraph M).Adj (p s) k then
        (if M (p s) k = 3 then 1 else 2) else 0, ?_⟩
    rw [b2S, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hcond : Odd (s : ℕ) ∧ k ∈ b2N M p ∧ (coxeterGraph M).Adj (p s) k
    · simp only [ite_eq_left hcond]
      rcases hL s hcond.1 k hcond.2.1 hcond.2.2 with h3' | ⟨h4, _, _⟩
      · rw [ite_eq_left h3', Glue.four_cos_sq_of_eq_three h3', Nat.cast_one]
      · rw [ite_eq_right (by omega), Glue.four_cos_sq_of_eq_four h4]
        norm_num
    · simp only [ite_eq_right hcond, Nat.cast_zero]
  rw [hSN] at h1 h3 ⊢
  have a1 : 1 < N := by exact_mod_cast h1
  have a3 : N < 3 := by exact_mod_cast h3
  have hN2 : N = 2 := by omega
  rw [hN2]
  norm_num

end Coordinates

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The first conjunct is `hN` itself. -/
theorem b2_root [Finite W] [Fintype B] (cs : CoxeterSystem M W) (q : ℕ) (p : Fin (2 * q + 2) → B)
    (hp : IsLabel3Path M p) (c : B → Bool) (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2)
    (hL : ∀ s : Fin (2 * q + 2), Odd (s : ℕ) → ∀ k ∈ b2N M p, (coxeterGraph M).Adj (p s) k →
      M (p s) k = 3 ∨ (M (p s) k = 4 ∧ (s : ℕ) = 2 * q + 1 ∧
        ∀ k' ∈ b2N M p, (coxeterGraph M).Adj (p s) k' → k' = k))
    (hT : Defs.TProdFacts cs c) (hN : Defs.NCLocalA M c p) (hW : Defs.WPFacts cs p) :
    (∀ k ∈ b2N M p, c k = c (p 0) ∧
        ∃ s : Fin (2 * q + 2), Odd (s : ℕ) ∧ (coxeterGraph M).Adj (p s) k ∧
          ∀ t : Fin (2 * q + 2), (coxeterGraph M).Adj (p t) k → t = s) ∧
      b2cStar p ∈ positiveRoots cs ∧ b2Fc cs c p ∈ positiveRoots cs ∧
      CoxeterMatrix.geometricForm M (b2cStar p) (b2Fc cs c p) = (1 - b2S M p) / 2 ∧
      b2S M p < 3 ∧
      (CoxeterMatrix.geometricForm M (b2cStar p) (b2Fc cs c p) < 0 →
        b2S M p = 2 ∧
          b2cStar p + b2Fc cs c p =
            CoxeterSystem.geometricRepresentation cs (b2t cs c p * b2wP cs p) (simpleRoot (p 0)) ∧
          b2cStar p + b2Fc cs c p ∈ positiveRoots cs ∧
          CoxeterSystem.geometricRepresentation cs (tElt cs c (c (p 0))) (b2cStar p + b2Fc cs c p) =
            b2cStar p + b2Fc cs c p ∧
          ∀ i, c i ≠ c (p 0) → (b2cStar p + b2Fc cs c p) i = 2 * b2cStar p i) := by
  have hpos := cStar_mem_positiveRoots cs hW
  have hFpos := Fc_mem_positiveRoots cs hp hc hT hW
  have hB := form_cStar_Fc cs hp hc hT hN hW
  have hS3 := b2S_lt_three cs hp hc hT hN hW
  refine ⟨hN, hpos, hFpos, hB, hS3, fun hneg => ?_⟩
  have hS1 : 1 < b2S M p := by
    rw [hB] at hneg
    linarith
  have hS2 := b2S_eq_two hL hS1 hS3

  have hsum : b2cStar p + b2Fc cs c p =
      CoxeterSystem.geometricRepresentation cs (b2t cs c p * b2wP cs p) (simpleRoot (p 0)) := by
    have hFc : CoxeterSystem.geometricRepresentation cs (tElt cs c (c (p 0))) (b2cStar p) =
        b2Fc cs c p := rfl
    have hm : (2 * ((1 - 2) / 2) : ℝ) = -1 := by norm_num
    rw [Glue.geometricRepresentation_mul_apply, hW, b2t, Glue.geometricRepresentation_conj_apply,
      Glue.geometricRepresentation_mul_apply, hW, hFc, Glue.geometricForm_comm, hB, hS2, hm,
      neg_one_smul, sub_neg_eq_add]
  refine ⟨hS2, hsum, ⟨?_, fun i => ?_⟩, ?_, fun i hi => ?_⟩
  · rw [hsum]
    exact ⟨_, _, rfl⟩
  · rw [Finsupp.add_apply]
    exact add_nonneg (hpos.2 i) (hFpos.2 i)
  · rw [map_add, b2Fc, ← Glue.geometricRepresentation_mul_apply, hT.2,
      Glue.geometricRepresentation_one_apply, add_comm]
  · rw [Finsupp.add_apply, Fc_apply_of_ne cs hT hi]
    ring

end Exports

end B2

end F19
