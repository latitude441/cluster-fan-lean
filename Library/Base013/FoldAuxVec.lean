/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base013.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F13.FoldAuxVec

open Real

variable {B : Type*}

/-! ### Numbers -/

/-- `cos (π / m₀) ≥ 1/2` for `m₀ ≥ 3`. -/
theorem half_le_cos (m₀ : ℕ) (h3 : 3 ≤ m₀) : 1 / 2 ≤ Real.cos (Real.pi / (m₀ : ℝ)) := by
  have hm : (3 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast h3
  rw [← Real.cos_pi_div_three]
  apply Real.cos_le_cos_of_nonneg_of_le_pi
  · exact div_nonneg Real.pi_pos.le (by linarith)
  · linarith [Real.pi_pos]
  · exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hm

/-- `cos (π / m₀) > 3/4` for `m₀ ≥ 5` (`cos (π/5) = (1 + √5)/4`). -/
theorem three_quarters_lt_cos (m₀ : ℕ) (h5 : 5 ≤ m₀) : 3 / 4 < Real.cos (Real.pi / (m₀ : ℝ)) := by
  have hm : (5 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast h5
  have h1 : Real.cos (Real.pi / 5) ≤ Real.cos (Real.pi / (m₀ : ℝ)) := by
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · exact div_nonneg Real.pi_pos.le (by linarith)
    · linarith [Real.pi_pos]
    · exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hm
  rw [Real.cos_pi_div_five] at h1
  have h2 : (2 : ℝ) < √5 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
  linarith

/-- For a label `m ∉ {1, 2, 3}` (so `m = 0`, read as `∞`, or `m ≥ 4`), `cos (π / m) ^ 2 ≥ 1/2`. -/
theorem half_le_cos_sq (m : ℕ) (h1 : m ≠ 1) (h2 : m ≠ 2) (h3 : m ≠ 3) :
    1 / 2 ≤ Real.cos (Real.pi / (m : ℝ)) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0
    norm_num
  · have hm : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 4 ≤ m)
    have hc : Real.cos (Real.pi / 4) ≤ Real.cos (Real.pi / (m : ℝ)) := by
      apply Real.cos_le_cos_of_nonneg_of_le_pi
      · exact div_nonneg Real.pi_pos.le (by linarith)
      · linarith [Real.pi_pos]
      · exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hm
    rw [Real.cos_pi_div_four] at hc
    have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs0 : 0 ≤ √2 := Real.sqrt_nonneg 2
    nlinarith

/-! ### Chains: label-3 paths indexed by `ℕ` -/

/-- `p 0, …, p k` is a label-3 path: distinct, label `3` between consecutive nodes, `2` between non-consecutive ones. -/
def Chain (M : CoxeterMatrix B) (p : ℕ → B) (k : ℕ) : Prop :=
  (∀ i j, i ≤ k → j ≤ k → p i = p j → i = j) ∧
    (∀ i, i + 1 ≤ k → M (p i) (p (i + 1)) = 3) ∧
    ∀ i j, i ≤ k → j ≤ k → i + 1 < j → M (p i) (p j) = 2

/-- The one-node chain. -/
theorem chain_zero (M : CoxeterMatrix B) (p : ℕ → B) : Chain M p 0 := by
  refine ⟨fun i j hi hj _ => by omega, fun i hi => by omega, fun i j hi hj hij => by omega⟩

/-- Append `y` after `p k`. -/
def extend (p : ℕ → B) (k : ℕ) (y : B) : ℕ → B := fun l => if l ≤ k then p l else y

theorem extend_of_le (p : ℕ → B) (k : ℕ) (y : B) {l : ℕ} (hl : l ≤ k) : extend p k y l = p l :=
  ite_eq_left hl

theorem extend_succ (p : ℕ → B) (k : ℕ) (y : B) : extend p k y (k + 1) = y :=
  ite_eq_right (by omega)

theorem extend_mem (p : ℕ → B) (k : ℕ) (y : B) (T : Finset B) (hpT : ∀ l ≤ k, p l ∈ T) (hyT : y ∈ T) :
    ∀ l ≤ k + 1, extend p k y l ∈ T := by
  intro l hl
  rcases Nat.lt_or_ge k l with h | h
  · rw [show l = k + 1 by omega, extend_succ]
    exact hyT
  · rw [extend_of_le p k y h]
    exact hpT l h

/-- Appending a node `y` off the chain, joined to the last node by label `3` and to the others by label `2`. -/
theorem chain_extend (M : CoxeterMatrix B) (p : ℕ → B) (k : ℕ) (y : B) (hc : Chain M p k)
    (hyoff : ∀ l ≤ k, p l ≠ y) (hy3 : M (p k) y = 3) (hy2 : ∀ l < k, M (p l) y = 2) :
    Chain M (extend p k y) (k + 1) := by
  obtain ⟨hinj, h3, h2⟩ := hc
  have e1 : ∀ l ≤ k, extend p k y l = p l := fun l hl => extend_of_le p k y hl
  have e2 : extend p k y (k + 1) = y := extend_succ p k y
  refine ⟨?_, ?_, ?_⟩
  · intro i j hi hj hij
    rcases Nat.lt_or_ge k i with hi' | hi' <;> rcases Nat.lt_or_ge k j with hj' | hj'
    · omega
    · have hik : i = k + 1 := by omega
      subst hik
      rw [e2, e1 j hj'] at hij
      exact absurd hij.symm (hyoff j hj')
    · have hjk : j = k + 1 := by omega
      subst hjk
      rw [e2, e1 i hi'] at hij
      exact absurd hij (hyoff i hi')
    · rw [e1 i hi', e1 j hj'] at hij
      exact hinj i j hi' hj' hij
  · intro i hi
    rcases Nat.lt_or_ge i k with hi' | hi'
    · rw [e1 i hi'.le, e1 (i + 1) hi']
      exact h3 i hi'
    · have hik : i = k := by omega
      subst hik
      rw [e1 i le_rfl, e2]
      exact hy3
  · intro i j hi hj hij
    rcases Nat.lt_or_ge k j with hj' | hj'
    · have hjk : j = k + 1 := by omega
      subst hjk
      rw [e1 i (by omega), e2]
      exact hy2 i (by omega)
    · rw [e1 i (by omega), e1 j hj']
      exact h2 i j (by omega) hj' hij

/-- A chain inside `T` has at most `T.card` nodes. -/
theorem card_le_of_chain (p : ℕ → B) (k : ℕ) (T : Finset B)
    (hinj : ∀ i j, i ≤ k → j ≤ k → p i = p j → i = j) (hT : ∀ l ≤ k, p l ∈ T) : k + 1 ≤ T.card := by
  have h := Finset.card_le_card_of_injOn p (s := Finset.range (k + 1)) (t := T) ?_ ?_
  · simpa using h
  · intro l hl
    exact hT l (by simp only [Finset.coe_range, Set.mem_Iio] at hl; omega)
  · intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    exact hinj i j (by omega) (by omega) hij

/-! ### The form on chain sums -/

/-- `S_j = α_{p 0} + ⋯ + α_{p j}`. -/
noncomputable def pathSum (p : ℕ → B) (j : ℕ) : B →₀ ℝ :=
  ∑ l ∈ Finset.range (j + 1), simpleRoot (p l)

/-- `B(S_j, α_y) = B(α_{p j}, α_y)` when `y` has label `2` with `p 0, …, p (j-1)`. -/
theorem form_pathSum_right (M : CoxeterMatrix B) (p : ℕ → B) (j : ℕ) (y : B)
    (h2 : ∀ l < j, M (p l) y = 2) :
    CoxeterMatrix.geometricForm M (pathSum p j) (simpleRoot y) =
      CoxeterMatrix.geometricForm M (simpleRoot (p j)) (simpleRoot y) := by
  unfold pathSum
  rw [Finset.sum_range_succ, LinearMap.BilinForm.add_left, LinearMap.BilinForm.sum_left,
    Finset.sum_eq_zero (fun l hl => Glue.geometricForm_simpleRoot_of_eq_two (h2 l (Finset.mem_range.mp hl))),
    zero_add]

/-- `B(S_j, S_j) = 1` on a chain. -/
theorem form_pathSum_self (M : CoxeterMatrix B) (p : ℕ → B) (k : ℕ) (hc : Chain M p k) :
    ∀ j ≤ k, CoxeterMatrix.geometricForm M (pathSum p j) (pathSum p j) = 1 := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [pathSum, zero_add, Finset.sum_range_one]
    exact Glue.geometricForm_simpleRoot_self _
  | succ j ih =>
    intro hj
    have hrec : pathSum p (j + 1) = pathSum p j + simpleRoot (p (j + 1)) := by
      unfold pathSum
      rw [Finset.sum_range_succ]
    have hA : CoxeterMatrix.geometricForm M (pathSum p j) (simpleRoot (p (j + 1))) = -(1 / 2) := by
      rw [form_pathSum_right M p j (p (j + 1)) (fun l hl => hc.2.2 l (j + 1) (by omega) hj (by omega))]
      exact Glue.geometricForm_simpleRoot_of_eq_three (hc.2.1 j hj)
    have hB : CoxeterMatrix.geometricForm M (simpleRoot (p (j + 1))) (pathSum p j) = -(1 / 2) := by
      rw [Glue.geometricForm_comm]
      exact hA
    rw [hrec, LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right, LinearMap.BilinForm.add_right,
      ih (by omega), hA, hB, Glue.geometricForm_simpleRoot_self]
    norm_num

/-- `B(S + a x, S + a x) = B(S, S) + 2 a B(S, x) + a² B(x, x)`. -/
theorem form_add_smul (M : CoxeterMatrix B) (S x : B →₀ ℝ) (a : ℝ) :
    CoxeterMatrix.geometricForm M (S + a • x) (S + a • x) =
      CoxeterMatrix.geometricForm M S S + 2 * a * CoxeterMatrix.geometricForm M S x +
        a ^ 2 * CoxeterMatrix.geometricForm M x x := by
  simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right, LinearMap.BilinForm.smul_left,
    LinearMap.BilinForm.smul_right]
  rw [Glue.geometricForm_comm x S]
  ring

/-- `B(x + y, x + y) = B(x, x) + 2 B(x, y) + B(y, y)`. -/
theorem form_add_self (M : CoxeterMatrix B) (x y : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (x + y) (x + y) =
      CoxeterMatrix.geometricForm M x x + 2 * CoxeterMatrix.geometricForm M x y +
        CoxeterMatrix.geometricForm M y y := by
  simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right]
  rw [Glue.geometricForm_comm y x]
  ring

/-! ### Coordinates -/

theorem simpleRoot_apply_of_ne {y x : B} (h : x ≠ y) : simpleRoot y x = 0 :=
  Finsupp.single_eq_of_ne h

theorem pathSum_apply_of_ne (p : ℕ → B) (j : ℕ) (x : B) (h : ∀ l ≤ j, p l ≠ x) :
    pathSum p j x = 0 := by
  unfold pathSum
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun l hl => ?_
  exact simpleRoot_apply_of_ne (h l (by have := Finset.mem_range.mp hl; omega)).symm

theorem pathSum_apply_zero (p : ℕ → B) (j : ℕ) (h : ∀ l ≤ j, l ≠ 0 → p l ≠ p 0) :
    pathSum p j (p 0) = 1 := by
  unfold pathSum
  rw [Finsupp.finsetSum_apply, Finset.sum_range_succ']
  rw [Finset.sum_eq_zero (fun l hl => simpleRoot_apply_of_ne
    (h (l + 1) (by have := Finset.mem_range.mp hl; omega) (by omega)).symm)]
  rw [Glue.simpleRoot_apply_self, zero_add]

theorem support_subset_of_apply (v : B →₀ ℝ) (T : Finset B) (h : ∀ x, x ∉ T → v x = 0) :
    v.support ⊆ T := by
  intro x hx
  by_contra hxT
  exact (Finsupp.mem_support_iff.mp hx) (h x hxT)

theorem apply_eq_zero_of_support_subset {v : B →₀ ℝ} {T : Finset B} (hv : v.support ⊆ T) {x : B}
    (hx : x ∉ T) : v x = 0 := by
  by_contra hne
  exact hx (hv (Finsupp.mem_support_iff.mpr hne))

/-- The vectors of the proof: `S_j + a w` with `S_j` a chain sum in `T` and `w` supported on `T`. -/
theorem support_pathSum_add (p : ℕ → B) (j : ℕ) (T : Finset B) (hpT : ∀ l ≤ j, p l ∈ T) (a : ℝ)
    (w : B →₀ ℝ) (hw : w.support ⊆ T) : (pathSum p j + a • w).support ⊆ T := by
  refine support_subset_of_apply _ T fun x hx => ?_
  rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    pathSum_apply_of_ne p j x (fun l hl hlx => hx (hlx ▸ hpT l hl)),
    apply_eq_zero_of_support_subset hw hx, mul_zero, add_zero]

theorem simpleRoot_apply_of_notMem {y x : B} {T : Finset B} (hy : y ∈ T) (hx : x ∉ T) : simpleRoot y x = 0 :=
  simpleRoot_apply_of_ne fun h => hx (h ▸ hy)

theorem support_simpleRoot_subset {y : B} {T : Finset B} (hy : y ∈ T) : (simpleRoot y).support ⊆ T :=
  support_subset_of_apply _ T fun _ hx => simpleRoot_apply_of_notMem hy hx

/-! ### Connectivity -/

/-- In a connected `T`, a property that holds at `u ∈ T` and is closed under the edges inside `T` holds on `T`. -/
theorem forall_of_closed (M : CoxeterMatrix B) (T : Finset B) (hconnT : IsConnectedOn M T)
    (P : B → Prop) (u : B) (hu : u ∈ T) (hPu : P u)
    (hclosed : ∀ x ∈ T, ∀ y ∈ T, P x → ¬ P y → M x y = 2) :
    ∀ y ∈ T, P y := by
  intro y hy
  by_contra hPy
  obtain ⟨w⟩ := hconnT.preconnected ⟨u, hu⟩ ⟨y, hy⟩
  obtain ⟨d, -, hd1, hd2⟩ := w.exists_boundary_dart {z : (T : Set B) | P z.1} hPu hPy
  have hadj : (coxeterGraph M).Adj d.toProd.1.1 d.toProd.2.1 := d.adj
  have h' := (Glue.coxeterGraph_adj_iff M _ _).mp hadj
  exact h'.2 (hclosed _ d.toProd.1.2 _ d.toProd.2.2 hd1 hd2)

/-! ### The greedy step and the growth -/

/-- **The greedy step.** A chain from `u` inside `T` either covers `T`, or extends by a node `y ∈ T` off it, with label
`3` to its last node and `2` to the others: a branch, or a label `∉ {2, 3}` at the end, gives a vector `v` supported on
`T` with `v u = 1` and `B(v, v) ≤ 1/2 ≤ γ`, against `hQ`. -/
theorem step (M : CoxeterMatrix B) (u : B) (T : Finset B) (γ : ℝ) (hγ : 1 / 2 ≤ γ)
    (hu : u ∈ T) (hconnT : IsConnectedOn M T)
    (hQ : ∀ v : B →₀ ℝ, v.support ⊆ T → v u = 1 → γ < CoxeterMatrix.geometricForm M v v)
    (p : ℕ → B) (k : ℕ) (hc : Chain M p k) (hp0 : p 0 = u) (hpT : ∀ l ≤ k, p l ∈ T) :
    (∀ x ∈ T, ∃ l ≤ k, p l = x) ∨
      ∃ y ∈ T, (∀ l ≤ k, p l ≠ y) ∧ M (p k) y = 3 ∧ ∀ l < k, M (p l) y = 2 := by
  classical
  by_cases hex : ∃ y ∈ T, (∀ l ≤ k, p l ≠ y) ∧ ∃ l, l ≤ k ∧ M (p l) y ≠ 2
  · obtain ⟨y, hyT, hyoff, hyadj⟩ := hex
    -- the least index `k0` of a neighbour of `y` on the chain
    obtain ⟨k0, ⟨hk0le, hk0ne⟩, hmin⟩ :
        ∃ k0, (k0 ≤ k ∧ M (p k0) y ≠ 2) ∧ ∀ l < k0, M (p l) y = 2 := by
      refine ⟨Nat.find hyadj, Nat.find_spec hyadj, fun l hl => ?_⟩
      have h := Nat.find_min hyadj hl
      have hle := (Nat.find_spec hyadj).1
      by_contra hne
      exact h ⟨by omega, hne⟩
    have hpu : ∀ l ≤ k, l ≠ 0 → p l ≠ p 0 := fun l hl hl0 h => hl0 (hc.1 l 0 hl (Nat.zero_le _) h)
    have hyu : y ≠ u := fun h => hyoff 0 (Nat.zero_le _) (hp0.trans h.symm)
    rcases Nat.lt_or_ge k0 k with hlt | hge
    · -- a branch at `p k0`: `v = S_{k0} + (1/2) (α_y + α_z)` with `z = p (k0 + 1)`
      exfalso
      have hz2 : ∀ l < k0, M (p l) (p (k0 + 1)) = 2 :=
        fun l hl => hc.2.2 l (k0 + 1) (by omega) hlt (by omega)
      have hzT : p (k0 + 1) ∈ T := hpT (k0 + 1) hlt
      have hyz : y ≠ p (k0 + 1) := fun h => hyoff (k0 + 1) hlt h.symm
      have hzu : p (k0 + 1) ≠ u := fun h => hpu (k0 + 1) hlt (by omega) (h.trans hp0.symm)
      have hS := form_pathSum_self M p k hc k0 hlt.le
      have hSy := form_pathSum_right M p k0 y hmin
      have hSz := form_pathSum_right M p k0 (p (k0 + 1)) hz2
      have h3 : CoxeterMatrix.geometricForm M (simpleRoot (p k0)) (simpleRoot (p (k0 + 1))) = -(1 / 2) :=
        Glue.geometricForm_simpleRoot_of_eq_three (hc.2.1 k0 hlt)
      have hle : CoxeterMatrix.geometricForm M (simpleRoot (p k0)) (simpleRoot y) ≤ -(1 / 2) :=
        Glue.geometricForm_simpleRoot_le_neg_half (hyoff k0 hk0le) hk0ne
      have hyz0 : CoxeterMatrix.geometricForm M (simpleRoot y) (simpleRoot (p (k0 + 1))) ≤ 0 :=
        Glue.geometricForm_simpleRoot_nonpos hyz
      have hvv : CoxeterMatrix.geometricForm M
          (pathSum p k0 + (1 / 2 : ℝ) • (simpleRoot y + simpleRoot (p (k0 + 1))))
          (pathSum p k0 + (1 / 2 : ℝ) • (simpleRoot y + simpleRoot (p (k0 + 1)))) ≤ 1 / 2 := by
        rw [form_add_smul, form_add_self, LinearMap.BilinForm.add_right, hS, hSy, hSz, h3,
          Glue.geometricForm_simpleRoot_self, Glue.geometricForm_simpleRoot_self]
        linarith
      have hsupp :
          (pathSum p k0 + (1 / 2 : ℝ) • (simpleRoot y + simpleRoot (p (k0 + 1)))).support ⊆ T := by
        refine support_pathSum_add p k0 T (fun l hl => hpT l (by omega)) _ _ ?_
        refine support_subset_of_apply _ T fun x hx => ?_
        rw [Finsupp.add_apply, simpleRoot_apply_of_notMem hyT hx, simpleRoot_apply_of_notMem hzT hx, add_zero]
      have hvu : (pathSum p k0 + (1 / 2 : ℝ) • (simpleRoot y + simpleRoot (p (k0 + 1)))) u = 1 := by
        rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul,
          simpleRoot_apply_of_ne hyu.symm, simpleRoot_apply_of_ne hzu.symm, ← hp0,
          pathSum_apply_zero p k0 (fun l hl => hpu l (by omega))]
        norm_num
      have := hQ _ hsupp hvu
      linarith
    · -- `k0 = k`: `y` is joined to the last node only
      have hkk : k0 = k := le_antisymm hk0le hge
      have hmink : ∀ l < k, M (p l) y = 2 := fun l hl => hmin l (by omega)
      have hkne : M (p k) y ≠ 2 := by
        rw [← hkk]
        exact hk0ne
      by_cases hm3 : M (p k) y = 3
      · exact Or.inr ⟨y, hyT, hyoff, hm3, hmink⟩
      · -- a label `m ∉ {2, 3}` at the end: `v = S_k + cos (π/m) α_y`
        exfalso
        have hc2 : 1 / 2 ≤ Real.cos (Real.pi / (M (p k) y : ℝ)) ^ 2 :=
          half_le_cos_sq _ (M.off_diagonal _ _ (hyoff k le_rfl)) hkne hm3
        have hS := form_pathSum_self M p k hc k le_rfl
        have hSy := form_pathSum_right M p k y hmink
        have hky := Glue.geometricForm_simpleRoot_simpleRoot (M := M) (p k) y
        have hvv : CoxeterMatrix.geometricForm M
            (pathSum p k + Real.cos (Real.pi / (M (p k) y : ℝ)) • simpleRoot y)
            (pathSum p k + Real.cos (Real.pi / (M (p k) y : ℝ)) • simpleRoot y) ≤ 1 / 2 := by
          rw [form_add_smul, hS, hSy, hky, Glue.geometricForm_simpleRoot_self]
          nlinarith
        have hsupp : (pathSum p k + Real.cos (Real.pi / (M (p k) y : ℝ)) • simpleRoot y).support ⊆ T :=
          support_pathSum_add p k T hpT _ _ (support_simpleRoot_subset hyT)
        have hvu : (pathSum p k + Real.cos (Real.pi / (M (p k) y : ℝ)) • simpleRoot y) u = 1 := by
          rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, simpleRoot_apply_of_ne hyu.symm, ← hp0,
            pathSum_apply_zero p k hpu]
          norm_num
        have := hQ _ hsupp hvu
        linarith
  · left
    refine forall_of_closed M T hconnT (fun x => ∃ l ≤ k, p l = x) u hu ⟨0, Nat.zero_le _, hp0⟩ ?_
    intro x _ y hy hPx hPy
    obtain ⟨l, hl, hlx⟩ := hPx
    by_contra hne
    refine hex ⟨y, hy, fun l' hl' h => hPy ⟨l', hl', h⟩, l, hl, ?_⟩
    rw [hlx]
    exact hne

/-- **Greedy growth.** A chain at `u` inside `T` grows to a chain at `u` covering `T` (induction on the room left). -/
theorem exists_full (M : CoxeterMatrix B) (u : B) (T : Finset B) (γ : ℝ) (hγ : 1 / 2 ≤ γ)
    (hu : u ∈ T) (hconnT : IsConnectedOn M T)
    (hQ : ∀ v : B →₀ ℝ, v.support ⊆ T → v u = 1 → γ < CoxeterMatrix.geometricForm M v v) :
    ∀ d k (p : ℕ → B), T.card ≤ k + 1 + d → Chain M p k → p 0 = u → (∀ l ≤ k, p l ∈ T) →
      ∃ (k' : ℕ) (p' : ℕ → B), Chain M p' k' ∧ p' 0 = u ∧ (∀ l ≤ k', p' l ∈ T) ∧
        ∀ x ∈ T, ∃ l ≤ k', p' l = x := by
  intro d
  induction d with
  | zero =>
    intro k p hcard hc hp0 hpT
    rcases step M u T γ hγ hu hconnT hQ p k hc hp0 hpT with hfull | ⟨y, hyT, hyoff, hy3, hy2⟩
    · exact ⟨k, p, hc, hp0, hpT, hfull⟩
    · exfalso
      have hc' := chain_extend M p k y hc hyoff hy3 hy2
      have h := card_le_of_chain (extend p k y) (k + 1) T hc'.1 (extend_mem p k y T hpT hyT)
      omega
  | succ d ih =>
    intro k p hcard hc hp0 hpT
    rcases step M u T γ hγ hu hconnT hQ p k hc hp0 hpT with hfull | ⟨y, hyT, hyoff, hy3, hy2⟩
    · exact ⟨k, p, hc, hp0, hpT, hfull⟩
    · refine ih (k + 1) (extend p k y) (by omega) (chain_extend M p k y hc hyoff hy3 hy2) ?_
        (extend_mem p k y T hpT hyT)
      rw [extend_of_le p k y (Nat.zero_le _)]
      exact hp0

end F13.FoldAuxVec
