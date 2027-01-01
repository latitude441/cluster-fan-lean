/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.L87pogap
public import Library.Base076.OneSheet
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Logic.Relation

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

--   GradedSwap.coef,

--   SwapMatrix.IsClass,
--   SwapMatrix.Reach

/-! ## 1. The graded inverse, for any time-ordered families of vectors -/

namespace GradedSwap

open scoped BigOperators

variable {α β V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Coefficient of the vector with label `b` and index `n` after the substitution of the forward
expansions `k` in the backward expansion `g`. -/
def coef [DecidableEq β] (C : Finset α) (g : α → ℝ) (k : α → β → ℝ) (idx : α → β → ℤ)
    (b : β) (n : ℤ) : ℝ :=
  ∑ a ∈ C, if idx a b = n then k a b * g a else 0

/-- Terms of one label grouped by their index. -/
theorem sum_by_index (C : Finset α) (w : α → ℝ) (i : α → ℤ) (f : ℤ → ℝ) (S : Finset ℤ)
    (hS : ∀ a ∈ C, i a ∈ S) :
    ∑ a ∈ C, w a * f (i a) = ∑ n ∈ S, f n * ∑ a ∈ C, if i a = n then w a else 0 := by
  have h1 : ∀ n ∈ S, f n * ∑ a ∈ C, (if i a = n then w a else 0) =
      ∑ a ∈ C, if i a = n then w a * f (i a) else 0 := by
    intro n _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with h
    · rw [h, mul_comm]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_ite_eq, if_pos (hS a ha)]

/-- The graded inverse.  `x a` are vectors at times `tA a`; `v b n` are vectors at times `lb b + n L`.
Each `x a` has an expansion `k` in the vectors `v b _` with times from `tA a` to `tA a + L - 1`, and
`v b₁ 0` has the expansion `g` in the vectors `x a`.  If the form is triangular in time on the `v b n`
and each earlier `v b n` is orthogonal to the part of the expansion of `v b₁ 0` up to its own time,
then the substituted coefficients are those of `v b₁ 0` itself. -/
theorem graded_inverse [DecidableEq β] (E : LinearMap.BilinForm ℝ V) (C : Finset α) (D : Finset β)
    (L : ℤ) (hL : 0 < L) (tA : α → ℤ) (lb : β → ℤ) (x : α → V) (v : β → ℤ → V) (b₁ : β) (hb₁ : b₁ ∈ D)
    (g : α → ℝ) (k : α → β → ℝ) (idx : α → β → ℤ) (q : ℝ) (hq : q ≠ 0)
    (hx : ∀ a ∈ C, x a = ∑ b ∈ D, k a b • v b (idx a b))
    (hw : ∀ a ∈ C, ∀ b ∈ D, tA a ≤ lb b + idx a b * L ∧ lb b + idx a b * L < tA a + L)
    (hself : ∀ b ∈ D, ∀ n, E (v b n) (v b n) = q)
    (horth : ∀ b ∈ D, ∀ b' ∈ D, b ≠ b' → ∀ n n', lb b + n * L ≤ lb b' + n' * L →
      lb b' + n' * L < lb b + n * L + L → E (v b n) (v b' n') = 0)
    (m : ℤ) (hm : ∀ a ∈ C, m ≤ tA a) (hm₁ : m ≤ lb b₁)
    (hcut : ∀ b ∈ D, ∀ n, lb b + n * L < lb b₁ →
      E (v b n) (∑ a ∈ C.filter (fun a => tA a ≤ lb b + n * L), g a • x a) = 0)
    (hall : ∀ t, lb b₁ ≤ t → ∑ a ∈ C.filter (fun a => tA a ≤ t), g a • x a = v b₁ 0) :
    ∀ b ∈ D, ∀ n, coef C g k idx b n = if b = b₁ ∧ n = 0 then 1 else 0 := by
  have key : ∀ N : ℕ, ∀ b ∈ D, ∀ n, lb b + n * L < m + N →
      coef C g k idx b n = if b = b₁ ∧ n = 0 then 1 else 0 := by
    intro N
    induction N with
    | zero =>
      intro b hb n hn
      rw [Nat.cast_zero, add_zero] at hn
      rw [if_neg]
      · refine Finset.sum_eq_zero fun a ha => if_neg fun h => ?_
        have h1 := (hw a ha b hb).1
        rw [h] at h1
        have := hm a ha
        omega
      · rintro ⟨rfl, rfl⟩
        rw [zero_mul, add_zero] at hn
        omega
    | succ N ih =>
      intro b hb n hn
      rw [Nat.cast_succ] at hn
      set ρ : ℤ := lb b + n * L with hρ
      have ih' : ∀ b' ∈ D, ∀ n', lb b' + n' * L < ρ →
          coef C g k idx b' n' = if b' = b₁ ∧ n' = 0 then 1 else 0 :=
        fun b' hb' n' h => ih b' hb' n' (by omega)
      -- the pairing of `v b n` with the terms of one label
      have hlabel : ∀ b' ∈ D,
          ∑ a ∈ C.filter (fun a => tA a ≤ ρ), (k a b' * g a) * E (v b n) (v b' (idx a b')) =
            (if b' = b then q * coef C g k idx b n else 0) +
              (if b' = b₁ then (if lb b₁ < ρ then E (v b n) (v b₁ 0) else 0) else 0) := by
        intro b' hb'
        have hsplit : ∑ a ∈ C.filter (fun a => tA a ≤ ρ),
              (k a b' * g a) * E (v b n) (v b' (idx a b')) =
            ∑ a ∈ C, (if idx a b' = n ∧ b' = b then (k a b' * g a) * q else 0) +
            ∑ a ∈ C, (k a b' * g a) *
              (fun n' => if lb b' + n' * L < ρ then E (v b n) (v b' n') else 0) (idx a b') := by
          rw [Finset.sum_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a ha => ?_
          obtain ⟨h1, h2⟩ := hw a ha b' hb'
          dsimp only
          by_cases hlt : lb b' + idx a b' * L < ρ
          · have h3 : tA a ≤ ρ := by omega
            have h4 : ¬(idx a b' = n ∧ b' = b) := by
              rintro ⟨h, rfl⟩
              rw [h] at hlt
              exact lt_irrefl _ hlt
            rw [if_pos h3, if_pos hlt, if_neg h4, zero_add]
          · rw [if_neg hlt, mul_zero, add_zero]
            by_cases hbb : b' = b
            · subst hbb
              by_cases hi : idx a b' = n
              · have h3 : tA a ≤ ρ := by rw [hi] at h1; exact h1
                rw [if_pos h3, if_pos ⟨hi, rfl⟩, hi, hself b' hb' n]
              · have h9 : ¬(idx a b' = n ∧ b' = b') := fun h => hi h.1
                rw [if_neg h9, if_neg]
                intro h3
                apply hi
                have h4 : lb b' + idx a b' * L < ρ + L := by omega
                have h5 : (n : ℤ) * L ≤ idx a b' * L := by omega
                have h6 : idx a b' * L < (n + 1) * L := by rw [add_mul, one_mul]; omega
                have h7 := le_of_mul_le_mul_right h5 hL
                have h8 := lt_of_mul_lt_mul_right h6 hL.le
                omega
            · have h9 : ¬(idx a b' = n ∧ b' = b) := fun h => hbb h.2
              rw [if_neg h9]
              by_cases h3 : tA a ≤ ρ
              · rw [if_pos h3, horth b hb b' hb' (Ne.symm hbb) n _ (by omega) (by omega), mul_zero]
              · rw [if_neg h3]
        rw [hsplit]
        congr 1
        · by_cases hbb : b' = b
          · subst hbb
            simp only [and_true, if_true, coef, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            split_ifs <;> ring
          · simp [hbb]
        · classical
          rw [sum_by_index C (fun a => k a b' * g a) (fun a => idx a b')
            (fun n' => if lb b' + n' * L < ρ then E (v b n) (v b' n') else 0) (insert 0 (C.image fun a => idx a b'))
            (fun a ha => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha))]
          have hterm : ∀ n' ∈ insert (0 : ℤ) (C.image fun a => idx a b'),
              (if lb b' + n' * L < ρ then E (v b n) (v b' n') else 0) *
                (∑ a ∈ C, if idx a b' = n' then k a b' * g a else 0) =
              if n' = 0 then (if b' = b₁ then (if lb b₁ < ρ then E (v b n) (v b₁ 0) else 0) else 0)
                else 0 := by
            intro n' _
            by_cases hlt : lb b' + n' * L < ρ
            · have h := ih' b' hb' n' hlt
              unfold coef at h
              rw [if_pos hlt, h]
              by_cases h0 : n' = 0
              · subst h0
                by_cases h1 : b' = b₁
                · subst h1
                  rw [zero_mul, add_zero] at hlt
                  simp [hlt]
                · simp [h1]
              · simp [h0]
            · rw [if_neg hlt, zero_mul]
              by_cases h0 : n' = 0
              · subst h0
                by_cases h1 : b' = b₁
                · subst h1
                  rw [zero_mul, add_zero] at hlt
                  simp [hlt]
                · simp [h1]
              · simp [h0]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' , if_pos (Finset.mem_insert_self _ _)]
      -- the pairing of `v b n` with the cut
      have hpair : E (v b n) (∑ a ∈ C.filter (fun a => tA a ≤ ρ), g a • x a) =
          q * coef C g k idx b n + if lb b₁ < ρ then E (v b n) (v b₁ 0) else 0 := by
        have h1 : ∀ a ∈ C.filter (fun a => tA a ≤ ρ), E (v b n) (g a • x a) =
            ∑ b' ∈ D, (k a b' * g a) * E (v b n) (v b' (idx a b')) := by
          intro a ha
          rw [hx a (Finset.mem_filter.1 ha).1, map_smul, map_sum, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b' _ => ?_
          rw [map_smul, smul_eq_mul]
          ring
        rw [map_sum, Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl hlabel,
          Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hb, Finset.sum_ite_eq', if_pos hb₁]
      rcases lt_trichotomy ρ (lb b₁) with h | h | h
      · rw [hcut b hb n h, if_neg (by omega), add_zero] at hpair
        rw [if_neg]
        · exact (mul_eq_zero.1 hpair.symm).resolve_left hq
        · rintro ⟨rfl, rfl⟩
          rw [zero_mul, add_zero] at hρ
          omega
      · rw [hall ρ h.ge, if_neg (by omega), add_zero] at hpair
        by_cases hbb : b = b₁
        · subst hbb
          have hn0 : n = 0 := by
            have : n * L = 0 := by omega
            exact (mul_eq_zero.1 this).resolve_right hL.ne'
          subst hn0
          rw [hself b hb 0] at hpair
          rw [if_pos ⟨rfl, rfl⟩]
          have h3 : q * (coef C g k idx b 0 - 1) = 0 := by linear_combination -hpair
          exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hq)
        · rw [horth b hb b₁ hb₁ hbb n 0 (by omega) (by omega)] at hpair
          rw [if_neg (fun h => hbb h.1)]
          exact (mul_eq_zero.1 hpair.symm).resolve_left hq
      · rw [hall ρ h.le, if_pos h] at hpair
        rw [if_neg]
        · have h3 : q * coef C g k idx b n = 0 := by linear_combination -hpair
          exact (mul_eq_zero.1 h3).resolve_left hq
        · rintro ⟨rfl, rfl⟩
          rw [zero_mul, add_zero] at hρ
          omega
  intro b hb n
  exact key (lb b + n * L - m + 1).toNat b hb n (by omega)

/-- The sum over all indices of the graded inverse. -/
theorem ungraded_inverse [DecidableEq β] (C : Finset α) (g : α → ℝ) (k : α → β → ℝ)
    (idx : α → β → ℤ) (b b₁ : β)
    (h : ∀ n, coef C g k idx b n = if b = b₁ ∧ n = 0 then 1 else 0) :
    ∑ a ∈ C, k a b * g a = if b = b₁ then 1 else 0 := by
  classical
  have h1 := sum_by_index C (fun a => k a b * g a) (fun a => idx a b) (fun _ => 1)
    (insert 0 (C.image fun a => idx a b))
    (fun a ha => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha))
  simp only [mul_one, one_mul] at h1
  rw [h1]
  have h2 : ∀ n ∈ insert (0 : ℤ) (C.image fun a => idx a b),
      (∑ a ∈ C, if idx a b = n then k a b * g a else 0) =
        if n = 0 then (if b = b₁ then (1 : ℝ) else 0) else 0 := by
    intro n _
    have h3 := h n
    unfold coef at h3
    rw [h3]
    by_cases h4 : b = b₁ <;> by_cases h5 : n = 0 <;> simp [h4, h5]
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq', if_pos (Finset.mem_insert_self _ _)]

end GradedSwap

noncomputable section

set_option linter.unusedSectionVars false

namespace L87Swap

open F16 LFNBT

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B]

local notation "V" => (B →₀ ℝ)

/-! ## 2. The statements -/

/-- rows `C`, columns
`D`; the lift of the row `a` for the column `b` has its time `t_ab` in the window
`lev b - h ≤ t_ab ≤ lev b + 1`, and `b = Σ_{a ∈ C} G a b • a(t_ab)`. -/
structure IsPairMatrix {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C D : Finset V)
    (z : V → V → ℤ) (G : V → V → ℝ) : Prop where
  window : ∀ b ∈ D, ∀ a ∈ C, InWindow χ a b (z a b)
  column : ∀ b ∈ D, b = ∑ a ∈ C, G a b • lift χ a (z a b)

/--
`lev a ≤ s_ab ≤ lev a + h + 1` and `a = Σ_{b ∈ D} K a b • b(s_ab)`. -/
structure IsForward {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C D : Finset V)
    (s : V → V → ℤ) (K : V → V → ℝ) : Prop where
  window : ∀ a ∈ C, ∀ b ∈ D, (levl χ a : ℤ) ≤ time χ b (s a b) ∧
    time χ b (s a b) ≤ (levl χ a : ℤ) + (χ.order : ℤ) + 1
  row : ∀ a ∈ C, a = ∑ b ∈ D, K a b • lift χ b (s a b)

/-- The rotated cluster `RD = {R b : b ∈ D}`. -/
def rotate [DecidableEq V] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (D : Finset V) : Finset V :=
  D.image (Rphi χ)

/-! ## 3. Lifts and windows -/

variable [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)

theorem label_mem {C : Finset V} (hC : IsCluster χ C) {a : V} (ha : a ∈ C) : a ∈ aPos cs :=
  ((F16.CpfApi.mem_gammaC_iff χ C).1 hC.1).1 ha

theorem label_compat {C : Finset V} (hC : IsCluster χ C) {a b : V} (ha : a ∈ C) (hb : b ∈ C)
    (hab : a ≠ b) : Compat χ a b :=
  ((F16.CpfApi.mem_gammaC_iff χ C).1 hC.1).2 a ha b hb hab

theorem cluster_iff [DecidableEq B] (C : Finset V) :
    IsCluster χ C ↔ CutOrthogonality.IsCluster χ C := F76.OneSheet.isCluster_iff cs χ C

theorem lift_add (x : V) (m n : ℤ) : lift χ (lift χ x m) n = lift χ x (n + m) := by
  classical
  exact CutOrthogonality.L87Inputs.lift_comp χ x m n

theorem lift_neg (x : V) (n : ℤ) : lift χ (-x) n = -lift χ x n := by
  unfold lift
  rw [map_neg, smul_neg]

theorem lift_sum {ι : Type*} (S : Finset ι) (g : ι → ℝ) (x : ι → V) (n : ℤ) :
    lift χ (∑ i ∈ S, g i • x i) n = ∑ i ∈ S, g i • lift χ (x i) n := by
  unfold lift
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_comm]

theorem time_add (x : V) (m n : ℤ) :
    time χ x (m + n) = time χ x m + n * ((χ.order : ℤ) + 2) := by
  unfold time
  ring

/-- Two lifts of one label with times less than a period apart have the same index. -/
theorem index_unique (x : V) {m n : ℤ} (h1 : time χ x m < time χ x n + ((χ.order : ℤ) + 2))
    (h2 : time χ x n < time χ x m + ((χ.order : ℤ) + 2)) : m = n := by
  have hL : (0 : ℤ) < (χ.order : ℤ) + 2 := by positivity
  unfold time at h1 h2
  have h3 : m * ((χ.order : ℤ) + 2) < (n + 1) * ((χ.order : ℤ) + 2) := by rw [add_mul]; omega
  have h4 : n * ((χ.order : ℤ) + 2) < (m + 1) * ((χ.order : ℤ) + 2) := by rw [add_mul]; omega
  have h5 := lt_of_mul_lt_mul_right h3 hL.le
  have h6 := lt_of_mul_lt_mul_right h4 hL.le
  omega

/-- ROT: the lift of `R b` at time `t` is minus the lift of `b` at time `t + h`. -/
theorem rot_lift (hirr : IsIrreducible M) {b : V} (hb : b ∈ aPos cs) (k : ℤ) :
    ∃ s : ℤ, time χ b s = time χ (Rphi χ b) k + (χ.order : ℤ) ∧
      lift χ (Rphi χ b) k = -lift χ b s := by
  classical
  obtain ⟨v, hl, ht, hv⟩ := CutOrthogonality.prev_rot_lift χ
    (CutOrthogonality.L87Inputs.liftEquivariance_holds χ hirr) ⟨b, hb, 0⟩
  rw [CutOrthogonality.L87Inputs.lift_time_eq χ hirr, CutOrthogonality.L87Inputs.lift_time_eq χ hirr] at ht
  rw [CutOrthogonality.L87Inputs.lift_vec_eq, CutOrthogonality.L87Inputs.lift_vec_eq] at hv
  dsimp only at ht hv
  rw [hl] at ht hv
  refine ⟨k - v.index, ?_, ?_⟩
  · have h1 := time_add χ (Rphi χ b) v.index (k - v.index)
    have h2 := time_add χ b 0 (k - v.index)
    rw [add_sub_cancel] at h1
    rw [zero_add] at h2
    rw [h1, h2, ht]
    ring
  · have h1 := lift_add χ (Rphi χ b) v.index (k - v.index)
    have h2 := lift_add χ b 0 (k - v.index)
    rw [sub_add_cancel] at h1
    rw [add_zero] at h2
    rw [← h1, hv, lift_neg, h2]

theorem rotate_cluster [DecidableEq V] (hirr : IsIrreducible M) {D : Finset V} (hD : IsCluster χ D) :
    IsCluster χ (rotate χ D) := by
  classical
  rw [cluster_iff] at hD ⊢
  have hD' := (F16.CpfApi.mem_gammaC_iff χ D).1 hD.1
  refine ⟨(F16.CpfApi.mem_gammaC_iff χ _).2 ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
    exact LFNBTAux.rphi_mem cs χ (hD'.1 hb)
  · intro x hx y hy hxy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hy
    exact ((F72.Rot.compat_rot cs hirr χ b (hD'.1 hb)).2 b' (hD'.1 hb')).1.1
      (hD'.2 b hb b' hb' (fun h => hxy (h ▸ rfl)))
  · unfold rotate
    rw [Finset.card_image_of_injOn, hD.2]
    intro b hb b' hb' h
    exact LFNBTAux.rphi_inj cs χ (hD'.1 hb) (hD'.1 hb') h

/-! ## 4. PO in the notation of the pair matrix -/

/-- for a column `b₁` with its expansion in the lifts of a
cluster `C` and a compatible label `b` with a lift at a time `ρ` with `1 ≤ lev b₁ - ρ ≤ h`, the lift is
orthogonal for the Euler form to the part of the expansion with times at most `ρ`. -/
theorem po_pair [DecidableEq B] (hirr : IsIrreducible M) {C : Finset V} (hC : IsCluster χ C) {b₁ b : V}
    (hb₁ : b₁ ∈ aPos cs) (hb : b ∈ aPos cs) (hc : Compat χ b b₁) (z : V → ℤ) (g : V → ℝ)
    (hz : ∀ a ∈ C, InWindow χ a b₁ (z a)) (hg : b₁ = ∑ a ∈ C, g a • lift χ a (z a)) (n : ℤ)
    (h1 : 1 ≤ (levl χ b₁ : ℤ) - time χ b n) (h2 : (levl χ b₁ : ℤ) - time χ b n ≤ (χ.order : ℤ)) :
    CutOrthogonality.Euler χ (lift χ b n)
      (∑ a ∈ C.filter (fun a => time χ a (z a) ≤ time χ b n), g a • lift χ a (z a)) = 0 := by
  have hC' := (cluster_iff χ C).1 hC
  have ht0 : (⟨b₁, hb₁, 0⟩ : CutOrthogonality.Lift χ).time = (levl χ b₁ : ℤ) := by
    rw [CutOrthogonality.L87Inputs.lift_time_eq χ hirr]
    unfold time
    ring
  let K : CutOrthogonality.Cut χ := ⟨⟨b₁, hb₁, 0⟩, time χ b n, by rw [ht0]; exact h1, by rw [ht0]; exact h2⟩
  have hidx : ∀ a : C, (CutOrthogonality.rowLift χ C hC' K a).index = z a := by
    intro a
    have hw := CutOrthogonality.rowLift_in_window χ C hC' K a
    have hz' := hz a a.2
    unfold InWindow at hz'
    rw [CutOrthogonality.L87Inputs.lift_time_eq χ hirr (CutOrthogonality.rowLift χ C hC' K a)] at hw
    have hK : K.column.time = (levl χ b₁ : ℤ) := ht0
    unfold CutOrthogonality.Cut.start at hw
    rw [hK] at hw
    change (levl χ b₁ : ℤ) - _ ≤ time χ (a : V) _ ∧ time χ (a : V) _ ≤ (levl χ b₁ : ℤ) + 1 at hw
    apply index_unique χ (a : V) <;> omega
  have hvec : ∀ a : C, (CutOrthogonality.rowLift χ C hC' K a).vec = lift χ (a : V) (z a) := by
    intro a
    rw [CutOrthogonality.L87Inputs.lift_vec_eq, hidx a]
    rfl
  have htime : ∀ a : C, (CutOrthogonality.rowLift χ C hC' K a).time = time χ (a : V) (z a) := by
    intro a
    rw [CutOrthogonality.L87Inputs.lift_time_eq χ hirr, hidx a]
    rfl
  have hex : CutOrthogonality.LabelExpansion χ C hC' g K := by
    unfold CutOrthogonality.LabelExpansion
    simp only [hvec]
    rw [Finset.sum_attach C (fun a => g a • lift χ a (z a)), ← hg]
    exact LFNBTAux.lift_zero χ b₁
  have hzt : (⟨b, hb, n⟩ : CutOrthogonality.Lift χ).time = K.time :=
    CutOrthogonality.L87Inputs.lift_time_eq χ hirr _
  have h := ((CutOrthogonality.po_every_gap χ hirr K ⟨b, hb, n⟩ C hC' g hex hzt).2.2 hc).1
  have hcut : CutOrthogonality.labelCut χ C hC' g K =
      ∑ a ∈ C.filter (fun a => time χ a (z a) ≤ time χ b n), g a • lift χ a (z a) := by
    unfold CutOrthogonality.labelCut
    simp only [hvec, htime]
    rw [Finset.sum_filter, Finset.sum_filter]
    exact Finset.sum_attach C
      (fun a => if time χ a (z a) ≤ time χ b n then g a • lift χ a (z a) else 0)
  rw [hcut] at h
  exact h

/-! ## 5. The graded swap, the criterion and the twisted swap -/

/--  For lifts `b(n)` and `b₁(m)` of labels of `D` (indices `n`, `m`), the sum
over the lifts `x` of the labels of `C` of (coefficient of `b(n)` in the forward expansion of `x`) times
(coefficient of `x` in the backward expansion of `b₁(m)`) is 1 if the two lifts are the same, else 0. -/
theorem graded_swap [DecidableEq V] (hirr : IsIrreducible M) {C D : Finset V} (hC : IsCluster χ C)
    (hD : IsCluster χ D) {z : V → V → ℤ} {G : V → V → ℝ} (hG : IsPairMatrix χ C D z G)
    {s : V → V → ℤ} {K : V → V → ℝ} (hK : IsForward χ C D s K) :
    ∀ b ∈ D, ∀ b₁ ∈ D, ∀ n m : ℤ,
      ∑ a ∈ C, (if s a b + (z a b₁ + m) = n then K a b * G a b₁ else 0) =
        if b = b₁ ∧ n = m then 1 else 0 := by
  classical
  intro b hb b₁ hb₁ n m
  have hL : (0 : ℤ) < (χ.order : ℤ) + 2 := by positivity
  have hb₁' := label_mem χ hD hb₁
  have hchron := CutOrthogonality.L87Inputs.chronologicalEuler_holds χ hirr
  -- the row with time `lev b₁ + 1` has coefficient zero
  have hlast : ∀ a ∈ C, time χ a (z a b₁) = (levl χ b₁ : ℤ) + 1 → G a b₁ = 0 := by
    intro a ha h
    refine (LFNBTAux.bt B W M cs χ hirr C D hC hD b₁ hb₁ (fun a => z a b₁)
      (fun a ha => hG.window b₁ hb₁ a ha) (fun a => G a b₁) (hG.column b₁ hb₁) a ha).1 ?_
    unfold elapsed
    omega
  have key := GradedSwap.graded_inverse (CutOrthogonality.Euler χ) C D ((χ.order : ℤ) + 2) hL
    (fun a => time χ a (z a b₁)) (fun b => (levl χ b : ℤ)) (fun a => lift χ a (z a b₁))
    (fun b n => lift χ b n) b₁ hb₁ (fun a => G a b₁) K (fun a b => s a b + z a b₁) (1 / 2)
    (by norm_num)
    (fun a ha => by
      refine (congrArg (fun u => lift χ u (z a b₁)) (hK.row a ha)).trans ?_
      rw [lift_sum]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [lift_add, add_comm (z a b₁)])
    (fun a ha b' hb' => by
      have h1 := hK.window a ha b' hb'
      unfold time at h1 ⊢
      rw [add_mul]
      constructor <;> omega)
    (fun b' hb' n' => CutOrthogonality.lift_euler_self χ hirr ⟨b', label_mem χ hD hb', n'⟩)
    (fun b' hb' b'' hb'' hne n' n'' h1 h2 => by
      have h := hchron ⟨b', label_mem χ hD hb', n'⟩ ⟨b'', label_mem χ hD hb'', n''⟩ hne
      rw [CutOrthogonality.L87Inputs.lift_time_eq χ hirr,
        CutOrthogonality.L87Inputs.lift_time_eq χ hirr] at h
      unfold time CutOrthogonality.period at h
      exact (h (by dsimp only; omega) (by dsimp only; omega)).2.1 (label_compat χ hD hb' hb'' hne))
    ((levl χ b₁ : ℤ) - (χ.order : ℤ))
    (fun a ha => (hG.window b₁ hb₁ a ha).1) (by omega)
    (fun b' hb' n' h => by
      by_cases hlow : (levl χ b₁ : ℤ) - (χ.order : ℤ) ≤ time χ b' n'
      · have hne : b' ≠ b₁ := by
          rintro rfl
          have h0 : time χ b' 0 = (levl χ b' : ℤ) := by unfold time; ring
          have : n' = 0 := by
            apply index_unique χ b' <;> rw [h0] <;> unfold time at hlow ⊢ <;> omega
          subst this
          omega
        exact po_pair χ hirr hC hb₁' (label_mem χ hD hb') (label_compat χ hD hb' hb₁ hne)
          (fun a => z a b₁) (fun a => G a b₁) (fun a ha => hG.window b₁ hb₁ a ha)
          (hG.column b₁ hb₁) n' (by unfold time; omega) (by omega)
      · rw [Finset.filter_eq_empty_iff.2, Finset.sum_empty, map_zero]
        intro a ha h3
        have h4 := (hG.window b₁ hb₁ a ha).1
        unfold time at hlow h3 h4
        omega)
    (fun t ht => by
      rw [LFNBTAux.lift_zero, Finset.sum_filter]
      conv_rhs => rw [hG.column b₁ hb₁]
      refine Finset.sum_congr rfl fun a ha => ?_
      split_ifs with h
      · rfl
      · have h3 := (hG.window b₁ hb₁ a ha).2
        rw [hlast a ha (by omega), zero_smul])
  have h := key b hb (n - m)
  unfold GradedSwap.coef at h
  have e1 : ∀ a, (s a b + (z a b₁ + m) = n) = (s a b + z a b₁ = n - m) := by
    intro a
    apply propext
    constructor <;> intro h <;> omega
  simp only [e1]
  rw [h]
  simp only [sub_eq_zero]

/-- the forward expansion, transposed, is a left inverse of the pair matrix. -/
theorem criterion [DecidableEq V] (hirr : IsIrreducible M) {C D : Finset V} (hC : IsCluster χ C)
    (hD : IsCluster χ D) {z : V → V → ℤ} {G : V → V → ℝ} (hG : IsPairMatrix χ C D z G)
    {s : V → V → ℤ} {K : V → V → ℝ} (hK : IsForward χ C D s K) :
    ∀ b ∈ D, ∀ b₁ ∈ D, ∑ a ∈ C, K a b * G a b₁ = if b = b₁ then 1 else 0 := by
  intro b hb b₁ hb₁
  refine GradedSwap.ungraded_inverse C (fun a => G a b₁) K (fun a b => s a b + z a b₁) b b₁ fun n => ?_
  have h := graded_swap χ hirr hC hD hG hK b hb b₁ hb₁ n 0
  unfold GradedSwap.coef
  simpa only [add_zero] using h

/-- The pair matrix of `(RD, C)` is minus the forward expansion of `C` in the lifts of `D`. -/
theorem forward_of_rotated [DecidableEq V] (hirr : IsIrreducible M) {C D : Finset V}
    (hD : IsCluster χ D) {z' : V → V → ℤ} {G' : V → V → ℝ}
    (hG' : IsPairMatrix χ (rotate χ D) C z' G') :
    ∃ s : V → V → ℤ, (∀ a ∈ C, ∀ b ∈ D,
        time χ b (s a b) = time χ (Rphi χ b) (z' (Rphi χ b) a) + (χ.order : ℤ)) ∧
      IsForward χ C D s (fun a b => -G' (Rphi χ b) a) := by
  classical
  have hex : ∀ a b, ∃ s : ℤ, b ∈ D → time χ b s = time χ (Rphi χ b) (z' (Rphi χ b) a) + (χ.order : ℤ) ∧
      lift χ (Rphi χ b) (z' (Rphi χ b) a) = -lift χ b s := by
    intro a b
    by_cases hb : b ∈ D
    · obtain ⟨s, h⟩ := rot_lift χ hirr (label_mem χ hD hb) (z' (Rphi χ b) a)
      exact ⟨s, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose s hs using hex
  refine ⟨s, fun a _ b hb => (hs a b hb).1, ⟨fun a ha b hb => ?_, fun a ha => ?_⟩⟩
  · have h1 := hG'.window a ha (Rphi χ b) (Finset.mem_image_of_mem _ hb)
    have h2 := (hs a b hb).1
    unfold InWindow at h1
    omega
  · conv_lhs => rw [hG'.column a ha]
    unfold rotate
    rw [Finset.sum_image fun b hb b' hb' h =>
      LFNBTAux.rphi_inj cs χ (label_mem χ hD hb) (label_mem χ hD hb') h]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [(hs a b hb).2, smul_neg, neg_smul]

/-- `pair(RD, C) = -G(C, D)⁻¹`, written as the two products.  Rows and columns
of `pair(RD, C)` are `R b` (`b ∈ D`) and `a ∈ C`. -/
theorem twisted_swap [DecidableEq V] (hirr : IsIrreducible M) {C D : Finset V} (hC : IsCluster χ C)
    (hD : IsCluster χ D) {z : V → V → ℤ} {G : V → V → ℝ} (hG : IsPairMatrix χ C D z G)
    {z' : V → V → ℤ} {G' : V → V → ℝ} (hG' : IsPairMatrix χ (rotate χ D) C z' G') :
    (∀ b ∈ D, ∀ b₁ ∈ D, ∑ a ∈ C, (-G' (Rphi χ b) a) * G a b₁ = if b = b₁ then 1 else 0) ∧
    (∀ a ∈ C, ∀ a₁ ∈ C, ∑ b ∈ D, G a b * (-G' (Rphi χ b) a₁) = if a = a₁ then 1 else 0) := by
  classical
  obtain ⟨s, -, hK⟩ := forward_of_rotated χ hirr hD hG'
  have h1 := criterion χ hirr hC hD hG hK
  refine ⟨h1, ?_⟩
  let P : Matrix D C ℝ := fun b a => -G' (Rphi χ (b : V)) (a : V)
  let Q : Matrix C D ℝ := fun a b => G (a : V) (b : V)
  have hPQ : P * Q = 1 := by
    ext b b₁
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h := h1 b b.2 b₁ b₁.2
    rw [← Finset.sum_coe_sort] at h
    simpa only [Subtype.ext_iff] using h
  have hcard : Fintype.card D = Fintype.card C := by
    rw [Fintype.card_coe, Fintype.card_coe, ((cluster_iff χ C).1 hC).2, ((cluster_iff χ D).1 hD).2]
  have hQP : Q * P = 1 := (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hcard)).1 hPQ
  intro a ha a₁ ha₁
  have h := congrFun (congrFun hQP ⟨a, ha⟩) ⟨a₁, ha₁⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← Finset.sum_coe_sort]
  simpa only [Subtype.mk.injEq] using h

/-- TS(i) for roots of any lengths: -/
theorem twisted_swap_rescaled [DecidableEq V] (hirr : IsIrreducible M) {C D : Finset V}
    (hC : IsCluster χ C) (hD : IsCluster χ D) (d : V → ℝ) (hd : ∀ x ∈ aPos cs, 0 < d x)
    (hdR : ∀ b ∈ D, d (Rphi χ b) = d b) {z : V → V → ℤ} {G : V → V → ℝ}
    (hw : ∀ b ∈ D, ∀ a ∈ C, InWindow χ a b (z a b))
    (hG : ∀ b ∈ D, d b • b = ∑ a ∈ C, G a b • (d a • lift χ a (z a b)))
    {z' : V → V → ℤ} {G' : V → V → ℝ}
    (hw' : ∀ a ∈ C, ∀ r ∈ rotate χ D, InWindow χ r a (z' r a))
    (hG' : ∀ a ∈ C, d a • a = ∑ r ∈ rotate χ D, G' r a • (d r • lift χ r (z' r a))) :
    (∀ b ∈ D, ∀ b₁ ∈ D, ∑ a ∈ C, (-G' (Rphi χ b) a) * G a b₁ = if b = b₁ then 1 else 0) ∧
    (∀ a ∈ C, ∀ a₁ ∈ C, ∑ b ∈ D, G a b * (-G' (Rphi χ b) a₁) = if a = a₁ then 1 else 0) := by
  have hresc : ∀ {X Y : Finset V} {y : V → V → ℤ} {F : V → V → ℝ}, IsCluster χ Y →
      (∀ b ∈ Y, ∀ a ∈ X, InWindow χ a b (y a b)) →
      (∀ b ∈ Y, d b • b = ∑ a ∈ X, F a b • (d a • lift χ a (y a b))) →
      IsPairMatrix χ X Y y (fun a b => F a b * d a / d b) := by
    intro X Y y F hY h1 h2
    refine ⟨h1, fun b hb => ?_⟩
    have hb0 := (hd b (label_mem χ hY hb)).ne'
    have h3 := congrArg (fun v => (d b)⁻¹ • v) (h2 b hb)
    rw [smul_smul, inv_mul_cancel₀ hb0, one_smul, Finset.smul_sum] at h3
    refine h3.trans (Finset.sum_congr rfl fun a _ => ?_)
    rw [smul_smul, smul_smul]
    congr 1
    rw [div_eq_mul_inv]
    ring
  have h := twisted_swap χ hirr hC hD (hresc hD hw hG) (hresc hC hw' hG')
  have hpC := fun a (ha : a ∈ C) => (hd a (label_mem χ hC ha)).ne'
  have hpD := fun b (hb : b ∈ D) => (hd b (label_mem χ hD hb)).ne'
  constructor
  · intro b hb b₁ hb₁
    have h1 := h.1 b hb b₁ hb₁
    have h2 : ∑ a ∈ C, -(G' (Rphi χ b) a * d (Rphi χ b) / d a) * (G a b₁ * d a / d b₁) =
        (∑ a ∈ C, (-G' (Rphi χ b) a) * G a b₁) * (d b / d b₁) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha => ?_
      have := hpC a ha
      have := hpD b₁ hb₁
      rw [hdR b hb]
      field_simp
    rw [h2] at h1
    by_cases hbb : b = b₁
    · subst hbb
      rw [div_self (hpD b hb), mul_one] at h1
      exact h1
    · rw [if_neg hbb] at h1 ⊢
      exact (mul_eq_zero.1 h1).resolve_right (div_ne_zero (hpD b hb) (hpD b₁ hb₁))
  · intro a ha a₁ ha₁
    have h1 := h.2 a ha a₁ ha₁
    have h2 : ∑ b ∈ D, G a b * d a / d b * -(G' (Rphi χ b) a₁ * d (Rphi χ b) / d a₁) =
        (∑ b ∈ D, G a b * (-G' (Rphi χ b) a₁)) * (d a / d a₁) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b hb => ?_
      have := hpD b hb
      have := hpC a₁ ha₁
      rw [hdR b hb]
      field_simp
    rw [h2] at h1
    by_cases haa : a = a₁
    · subst haa
      rw [div_self (hpC a ha), mul_one] at h1
      exact h1
    · rw [if_neg haa] at h1 ⊢
      exact (mul_eq_zero.1 h1).resolve_right (div_ne_zero (hpC a ha) (hpC a₁ ha₁))

/-! ## 6. The objects exist and are unique -/

/-- Every ordered pair of clusters has a pair matrix. -/
theorem pairMatrix_exists (hirr : IsIrreducible M) {C D : Finset V} (hC : IsCluster χ C)
    (hD : IsCluster χ D) : ∃ z G, IsPairMatrix χ C D z G := by
  classical
  have hC' := (cluster_iff χ C).1 hC
  have hh : 1 ≤ (χ.order : ℤ) := by
    have : 0 < orderOf (χ.prod true * χ.prod false) := orderOf_pos _
    exact_mod_cast this
  have hcol : ∀ b, ∃ (z : V → ℤ) (g : V → ℝ), b ∈ D →
      (∀ a ∈ C, InWindow χ a b (z a)) ∧ b = ∑ a ∈ C, g a • lift χ a (z a) := by
    intro b
    by_cases hb : b ∈ D
    swap
    · exact ⟨0, 0, fun h => absurd h hb⟩
    have hb' := label_mem χ hD hb
    have ht0 : (⟨b, hb', 0⟩ : CutOrthogonality.Lift χ).time = (levl χ b : ℤ) := by
      rw [CutOrthogonality.L87Inputs.lift_time_eq χ hirr]
      unfold time
      ring
    let K : CutOrthogonality.Cut χ := ⟨⟨b, hb', 0⟩, (levl χ b : ℤ) - 1, by rw [ht0]; omega,
      by rw [ht0]; omega⟩
    obtain ⟨g, hg⟩ := CutOrthogonality.exists_label_expansion χ hirr C hC' K
    let z : V → ℤ := fun a => if h : a ∈ C then (CutOrthogonality.rowLift χ C hC' K ⟨a, h⟩).index else 0
    have hz : ∀ a : C, z a = (CutOrthogonality.rowLift χ C hC' K a).index := fun a => dif_pos a.2
    refine ⟨z, g, fun _ => ⟨fun a ha => ?_, ?_⟩⟩
    · have hw := CutOrthogonality.rowLift_in_window χ C hC' K ⟨a, ha⟩
      rw [CutOrthogonality.L87Inputs.lift_time_eq χ hirr
        (CutOrthogonality.rowLift χ C hC' K ⟨a, ha⟩), ← hz ⟨a, ha⟩] at hw
      have hK : K.column.time = (levl χ b : ℤ) := ht0
      unfold CutOrthogonality.Cut.start at hw
      rw [hK] at hw
      exact hw
    · unfold CutOrthogonality.LabelExpansion at hg
      rw [← Finset.sum_attach C (fun a => g a • lift χ a (z a))]
      have h0 : K.column.vec = b := LFNBTAux.lift_zero χ b
      rw [h0] at hg
      conv_lhs => rw [hg]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [CutOrthogonality.L87Inputs.lift_vec_eq, hz a]
      rfl
  choose z g h using hcol
  exact ⟨fun a b => z b a, fun a b => g b a, ⟨fun b hb => (h b hb).1, fun b hb => (h b hb).2⟩⟩

/-- The indices and the entries of the pair matrix are determined by the pair. -/
theorem pairMatrix_unique (hirr : IsIrreducible M) {C D : Finset V} (hC : IsCluster χ C)
    (hD : IsCluster χ D) {z z' : V → V → ℤ} {G G' : V → V → ℝ} (h : IsPairMatrix χ C D z G)
    (h' : IsPairMatrix χ C D z' G') : ∀ a ∈ C, ∀ b ∈ D, z a b = z' a b ∧ G a b = G' a b := by
  classical
  have hz : ∀ b ∈ D, ∀ a ∈ C, z a b = z' a b := by
    intro b hb a ha
    have h1 := h.window b hb a ha
    have h2 := h'.window b hb a ha
    unfold InWindow at h1 h2
    apply index_unique χ a <;> omega
  -- the pair matrix of `(RD, C)` gives a common left inverse
  have hRD := rotate_cluster χ hirr hD
  obtain ⟨y, P, hP⟩ := pairMatrix_exists χ hirr hRD hC
  have e1 := (twisted_swap χ hirr hC hD h hP).2
  have e2 := (twisted_swap χ hirr hC hD h' hP).1
  intro a ha b hb
  refine ⟨hz b hb a ha, ?_⟩
  calc G a b = ∑ b₁ ∈ D, G a b₁ * (if b₁ = b then 1 else 0) := by simp [hb]
    _ = ∑ b₁ ∈ D, ∑ a₁ ∈ C, G a b₁ * (-P (Rphi χ b₁) a₁) * G' a₁ b := by
        refine Finset.sum_congr rfl fun b₁ hb₁ => ?_
        rw [← e2 b₁ hb₁ b hb, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a₁ _ => by ring
    _ = ∑ a₁ ∈ C, (if a = a₁ then 1 else 0) * G' a₁ b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₁ ha₁ => ?_
        rw [← e1 a ha a₁ ha₁, Finset.sum_mul]
    _ = G' a b := by simp [ha]

end L87Swap

/-! ## The strongly connected classes of a matrix and of its inverse -/

namespace SwapMatrix

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `u'` can be reached from `u` along nonzero entries. -/
def Reach (M : Matrix ι ι ℝ) : ι → ι → Prop := Relation.ReflTransGen (fun u u' => M u u' ≠ 0)

/-- A zero block of a matrix is a zero block of its inverse. -/
theorem inverse_zero_block (M N : Matrix ι ι ℝ) (h : N * M = 1) (S : ι → Prop)
    (hS : ∀ u u', S u → ¬S u' → M u u' = 0) : ∀ u u', S u → ¬S u' → N u u' = 0 := by
  classical
  have hMN : M * N = 1 := mul_eq_one_comm.1 h
  letI : Invertible M := ⟨N, h, hMN⟩
  have hN : N = M⁻¹ := (Matrix.inv_eq_left_inv h).symm
  let b : ι → ℕ := fun u => if S u then 1 else 0
  have hb : M.BlockTriangular b := by
    intro u u' hlt
    by_cases h1 : S u <;> by_cases h2 : S u' <;> simp [b, h1, h2] at hlt
    exact hS u u' h1 h2
  intro u u' h1 h2
  rw [hN]
  refine Matrix.blockTriangular_inv_of_blockTriangular hb ?_
  simp [b, h1, h2]

theorem reach_of_inverse (M N : Matrix ι ι ℝ) (h : N * M = 1) {u u' : ι} (hu : N u u' ≠ 0) :
    Reach M u u' := by
  by_contra hc
  exact hu (inverse_zero_block M N h (fun v => Reach M u v)
    (fun v v' h1 h2 => by_contra fun h3 => h2 (h1.tail h3)) u u' Relation.ReflTransGen.refl hc)

theorem reach_inverse_le (M N : Matrix ι ι ℝ) (h : N * M = 1) {u u' : ι} (hu : Reach N u u') :
    Reach M u u' := by
  induction hu with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h2 ih => exact ih.trans (reach_of_inverse M N h h2)

/-- A matrix and its inverse have the same reachability. -/
theorem reach_inverse_iff (M N : Matrix ι ι ℝ) (h : N * M = 1) (u u' : ι) :
    Reach N u u' ↔ Reach M u u' :=
  ⟨reach_inverse_le M N h, reach_inverse_le N M (mul_eq_one_comm.1 h)⟩

/-- An invertible matrix has a perfect matching of nonzero entries. -/
theorem exists_matching (M N : Matrix ι ι ℝ) (h : N * M = 1) : ∃ π : Equiv.Perm ι, ∀ u, N u (π u) ≠ 0 := by
  have hdet : N.transpose.det ≠ 0 := by
    rw [Matrix.det_transpose]
    intro h0
    have h1 := congrArg Matrix.det h
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  rw [Matrix.det_apply] at hdet
  obtain ⟨π, -, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  refine ⟨π, fun u hu => hπ ?_⟩
  rw [Finset.prod_eq_zero (Finset.mem_univ u) (by simpa using hu), smul_zero]

/-- Reachability does not depend on the matching used to identify columns with rows. -/
theorem reach_matching_iff (M N : Matrix ι ι ℝ) (h : N * M = 1) (hM : ∀ u, M u u ≠ 0)
    (π : Equiv.Perm ι) (hπ : ∀ u, N u (π u) ≠ 0) (u u' : ι) :
    Reach (fun v v' => N v (π v')) u u' ↔ Reach M u u' := by
  set N' : Matrix ι ι ℝ := fun v v' => N v (π v') with hN'
  let M' : Matrix ι ι ℝ := fun v v' => M (π v) v'
  have h' : N' * M' = 1 := by
    ext v v'
    have h1 := congrFun (congrFun h v) v'
    rw [Matrix.mul_apply] at h1 ⊢
    rw [← h1]
    exact Equiv.sum_comp π (fun a => N v a * M a v')
  -- one step of the matching, in both relations
  have hstep : ∀ v, Reach N' v (π v) := fun v =>
    (reach_inverse_iff M' N' h' v (π v)).2 (Relation.ReflTransGen.single (hM (π v)))
  have hstepM : ∀ v, Reach M v (π v) := fun v => reach_of_inverse M N h (hπ v)
  have hpow : ∀ (k : ℕ) v, Reach M v ((π ^ k) v) := by
    intro k
    induction k with
    | zero => intro v; exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro v
      rw [pow_succ']
      exact (ih v).trans (hstepM _)
  have hback : ∀ v, Reach M (π v) v := by
    intro v
    have h1 := hpow (orderOf π - 1) (π v)
    have h2 : (π ^ (orderOf π - 1)) (π v) = v := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel (orderOf_pos π), pow_orderOf_eq_one]
      rfl
    rwa [h2] at h1
  constructor
  · intro hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h2 ih => exact (ih.trans (reach_of_inverse M N h h2)).trans (hback _)
  · intro hr
    rw [← reach_inverse_iff M N h] at hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail v v' _ h2 ih =>
      have h3 : N' v (π.symm v') ≠ 0 := by simpa [hN'] using h2
      have h4 := hstep (π.symm v')
      rw [Equiv.apply_symm_apply] at h4
      exact (ih.tail h3).trans h4

/-- `R` is a strongly connected class. -/
def IsClass (M : Matrix ι ι ℝ) (R : Finset ι) : Prop :=
  ∀ x ∈ R, ∀ y, y ∈ R ↔ (Reach M x y ∧ Reach M y x)

/-- On a class, the block of the inverse is the inverse of the block. -/
theorem block_inverse (M N : Matrix ι ι ℝ) (h : N * M = 1) (R : Finset ι) (hR : IsClass M R)
    {u u₁ : ι} (hu : u ∈ R) (hu₁ : u₁ ∈ R) :
    ∑ a ∈ R, N u a * M a u₁ = if u = u₁ then 1 else 0 := by
  have h1 := congrFun (congrFun h u) u₁
  rw [Matrix.mul_apply, Matrix.one_apply] at h1
  rw [← h1]
  refine Finset.sum_subset (Finset.subset_univ R) fun a _ ha => ?_
  by_contra hne
  have h2 := reach_of_inverse M N h (left_ne_zero_of_mul hne)
  have h3 : Reach M a u₁ := Relation.ReflTransGen.single (right_ne_zero_of_mul hne)
  exact ha ((hR u hu a).2 ⟨h2, h3.trans ((hR u hu u₁).1 hu₁).2⟩)

theorem block_inverse' (M N : Matrix ι ι ℝ) (h : N * M = 1) (R : Finset ι) (hR : IsClass M R)
    {u u₁ : ι} (hu : u ∈ R) (hu₁ : u₁ ∈ R) :
    ∑ a ∈ R, M u a * N a u₁ = if u = u₁ then 1 else 0 := by
  refine block_inverse N M (mul_eq_one_comm.1 h) R (fun x hx y => ?_) hu hu₁
  rw [reach_inverse_iff M N h, reach_inverse_iff M N h]
  exact hR x hx y

/-- The block has no outside row in the matrix iff it has none in the inverse. -/
theorem closed_iff (M N : Matrix ι ι ℝ) (h : N * M = 1) (R : Finset ι) :
    (∀ x, x ∉ R → ∀ y ∈ R, M x y = 0) ↔ (∀ x, x ∉ R → ∀ y ∈ R, N x y = 0) :=
  ⟨fun H x hx y hy => inverse_zero_block M N h (fun v => v ∉ R)
      (fun v v' h1 h2 => H v h1 v' (not_not.1 h2)) x y hx (not_not.2 hy),
    fun H x hx y hy => inverse_zero_block N M (mul_eq_one_comm.1 h) (fun v => v ∉ R)
      (fun v v' h1 h2 => H v h1 v' (not_not.1 h2)) x y hx (not_not.2 hy)⟩

end SwapMatrix

noncomputable section

set_option linter.unusedSectionVars false

namespace L87Swap

open F16 LFNBT SwapMatrix

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B]

local notation "V" => (B →₀ ℝ)

/-! ## 7. Blocks -/

/-- `φ` matches the
rows with the columns along nonzero entries, `R` is a strongly connected class of rows (its columns are
`φ(R)`), and `i`, `j` are row and column times with `E_ab = j_b - i_a` on the support of the block. -/
structure IsBlock {cs : CoxeterSystem M W} (χ : Bicolouring cs) {C D : Finset V} (z : V → V → ℤ)
    (G : V → V → ℝ) (φ : C ≃ D) (R : Finset C) (i : C → ℤ) (j : D → ℤ) : Prop where
  matching : ∀ x : C, G x (φ x) ≠ 0
  strong : ∀ x ∈ R, ∀ y : C, y ∈ R ↔ (Relation.ReflTransGen (fun u u' : C => G u (φ u') ≠ 0) x y ∧
    Relation.ReflTransGen (fun u u' : C => G u (φ u') ≠ 0) y x)
  times : ∀ x ∈ R, ∀ y ∈ R, G x (φ y) ≠ 0 → elapsed χ x (φ y) (z x (φ y)) = j (φ y) - i x

/-- no row outside `R` has a nonzero entry in a column of the block. -/
def IsClosed {C D : Finset V} (G : V → V → ℝ) (φ : C ≃ D) (R : Finset C) : Prop :=
  ∀ x : C, x ∉ R → ∀ y ∈ R, G x (φ y) = 0

variable [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)

/-- The rotation as a bijection from the labels of `D` to those of `RD`. -/
def rotEquiv [DecidableEq V] {D : Finset V} (hD : IsCluster χ D) : D ≃ rotate χ D :=
  Equiv.ofBijective (fun b => ⟨Rphi χ b, Finset.mem_image_of_mem _ b.2⟩) (by
    constructor
    · intro b b' h
      exact Subtype.ext (LFNBTAux.rphi_inj cs χ (label_mem χ hD b.2) (label_mem χ hD b'.2)
        (congrArg Subtype.val h))
    · rintro ⟨r, hr⟩
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hr
      exact ⟨⟨b, hb⟩, rfl⟩)

theorem rotEquiv_apply [DecidableEq V] {D : Finset V} (hD : IsCluster χ D) (b : D) :
    ((rotEquiv χ hD b : rotate χ D) : V) = Rphi χ b := rfl

/-- The product of TS(i) with the columns matched to the rows by `φ`. -/
theorem swap_product [DecidableEq V] (hirr : IsIrreducible M) {C D : Finset V} (hC : IsCluster χ C)
    (hD : IsCluster χ D) {z : V → V → ℤ} {G : V → V → ℝ} (hG : IsPairMatrix χ C D z G)
    {z' : V → V → ℤ} {G' : V → V → ℝ} (hG' : IsPairMatrix χ (rotate χ D) C z' G') (φ : C ≃ D) :
    (Matrix.of fun u u' : C => -G' (Rphi χ (φ u)) u') * (Matrix.of fun u u' : C => G u (φ u')) = 1 := by
  classical
  ext u u₁
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h := (twisted_swap χ hirr hC hD hG hG').1 (φ u) (φ u).2 (φ u₁) (φ u₁).2
  rw [← Finset.sum_coe_sort] at h
  simp only [Matrix.of_apply]
  rw [h]
  simp only [Subtype.coe_inj, EmbeddingLike.apply_eq_iff_eq]

/-- The times of the twisted swap block: if `E_ab = j_b - i_a` on the support of a block of `G`, then a
nonzero entry of `pair(RD, C)` at `(R b, a)` in the same block has elapsed time `(i_a + h + 2) - j_b`. -/
theorem swap_times [DecidableEq V] (hirr : IsIrreducible M) {C D : Finset V} (hC : IsCluster χ C)
    (hD : IsCluster χ D) {z : V → V → ℤ} {G : V → V → ℝ} (hG : IsPairMatrix χ C D z G)
    {z' : V → V → ℤ} {G' : V → V → ℝ} (hG' : IsPairMatrix χ (rotate χ D) C z' G') {φ : C ≃ D}
    {R : Finset C} {i : C → ℤ} {j : D → ℤ} (hB : IsBlock χ z G φ R i j) :
    ∀ u ∈ R, ∀ a ∈ R, G' (Rphi χ (φ u)) a ≠ 0 →
      elapsed χ (Rphi χ (φ u)) a (z' (Rphi χ (φ u)) a) = (i a + ((χ.order : ℤ) + 2)) - j (φ u) := by
  classical
  intro u hu a₀ ha₀ hne
  have hL : (0 : ℤ) < (χ.order : ℤ) + 2 := by positivity
  obtain ⟨s, hs, hK⟩ := forward_of_rotated χ hirr hD hG'
  have hNM := swap_product χ hirr hC hD hG hG' φ
  set N : Matrix C C ℝ := Matrix.of fun u u' : C => -G' (Rphi χ (φ u)) u' with hN
  set P : Matrix C C ℝ := Matrix.of fun u u' : C => G u (φ u') with hP
  have hR : IsClass P R := hB.strong
  -- the defect of the time of the entry `(u, a)`
  let d : C → ℤ := fun a => s a (φ u) * ((χ.order : ℤ) + 2) -
    (((levl χ (a : V) : ℤ) - i a) - ((levl χ (φ u : V) : ℤ) + 1 - j (φ u)))
  have hzero : d a₀ = 0 := by
    by_contra hp
    have hrow : ∀ u₁ ∈ R, ∑ a ∈ R, (if d a = d a₀ then N u a else 0) * P a u₁ = 0 := by
      intro u₁ hu₁
      -- the index that a term must have
      set q : ℤ := d a₀ - ((levl χ (φ u : V) : ℤ) + 1 - j (φ u)) +
        ((levl χ (φ u₁ : V) : ℤ) + 1 - j (φ u₁)) with hq
      have hiff : ∀ a ∈ R, P a u₁ ≠ 0 →
          (d a = d a₀ ↔ (s a (φ u) + z a (φ u₁)) * ((χ.order : ℤ) + 2) = q) := by
        intro a ha hPa
        have h1 := hB.times a ha u₁ hu₁ hPa
        unfold elapsed time at h1
        rw [add_mul]
        change s a (φ u) * ((χ.order : ℤ) + 2) - _ = _ ↔ _
        constructor <;> intro h <;> omega
      by_cases hdvd : ∃ n : ℤ, n * ((χ.order : ℤ) + 2) = q
      · obtain ⟨n, hn⟩ := hdvd
        have hgr := graded_swap χ hirr hC hD hG hK (φ u) (φ u).2 (φ u₁) (φ u₁).2 n 0
        rw [if_neg, ← Finset.sum_coe_sort] at hgr
        · refine Eq.trans ?_ hgr
          have hsub : ∑ a ∈ R, (if s a (φ u) + (z a (φ u₁) + 0) = n then
                -G' (Rphi χ (φ u)) a * G a (φ u₁) else 0) =
              ∑ a : C, (if s a (φ u) + (z a (φ u₁) + 0) = n then
                -G' (Rphi χ (φ u)) a * G a (φ u₁) else 0) := by
            refine Finset.sum_subset (Finset.subset_univ R) fun a _ ha => ?_
            rw [ite_eq_right_iff]
            intro _
            by_contra hne'
            have h2 := reach_of_inverse P N hNM (u := u) (u' := a) (left_ne_zero_of_mul hne')
            have h3 : Reach P a u₁ := Relation.ReflTransGen.single (right_ne_zero_of_mul hne')
            exact ha ((hR u hu a).2 ⟨h2, h3.trans ((hR u hu u₁).1 hu₁).2⟩)
          rw [← hsub]
          refine Finset.sum_congr rfl fun a ha => ?_
          by_cases hPa : P a u₁ = 0
          · have hPa' : G a (φ u₁) = 0 := hPa
            rw [hPa, hPa', mul_zero, mul_zero, ite_self]
          · have h4 := hiff a ha hPa
            have h5 : d a = d a₀ ↔ s a (φ u) + (z a (φ u₁) + 0) = n := by
              rw [h4, ← hn, add_zero]
              exact ⟨fun h => mul_right_cancel₀ hL.ne' h, fun h => by rw [h]⟩
            by_cases h6 : d a = d a₀
            · rw [if_pos h6, if_pos (h5.1 h6)]
              rfl
            · rw [if_neg h6, if_neg (fun h => h6 (h5.2 h)), zero_mul]
        · rintro ⟨h1, rfl⟩
          have h2 : φ u = φ u₁ := Subtype.ext h1
          rw [zero_mul, hq, ← h2] at hn
          omega
      · refine Finset.sum_eq_zero fun a ha => ?_
        by_cases hPa : P a u₁ = 0
        · rw [hPa, mul_zero]
        · rw [if_neg (fun h => hdvd ⟨_, (hiff a ha hPa).1 h⟩), zero_mul]
    have h7 : ∑ u₁ ∈ R, (∑ a ∈ R, (if d a = d a₀ then N u a else 0) * P a u₁) * N u₁ a₀ = 0 :=
      Finset.sum_eq_zero fun u₁ hu₁ => by rw [hrow u₁ hu₁, zero_mul]
    have h8 : ∑ u₁ ∈ R, (∑ a ∈ R, (if d a = d a₀ then N u a else 0) * P a u₁) * N u₁ a₀ = N u a₀ := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      have h9 : ∀ a ∈ R, ∑ u₁ ∈ R, (if d a = d a₀ then N u a else 0) * P a u₁ * N u₁ a₀ =
          if a = a₀ then N u a₀ else 0 := by
        intro a ha
        simp only [mul_assoc]
        rw [← Finset.mul_sum, block_inverse' P N hNM R hR ha ha₀]
        by_cases h10 : a = a₀
        · subst h10
          simp
        · simp [h10]
      rw [Finset.sum_congr rfl h9, Finset.sum_ite_eq', if_pos ha₀]
    rw [h8] at h7
    exact hne (neg_eq_zero.1 h7)
  have h11 := hs a₀ a₀.2 (φ u) (φ u).2
  have h12 : s a₀ (φ u) * ((χ.order : ℤ) + 2) -
    (((levl χ (a₀ : V) : ℤ) - i a₀) - ((levl χ (φ u : V) : ℤ) + 1 - j (φ u))) = 0 := hzero
  unfold elapsed
  have h13 : time χ (φ u : V) (s a₀ (φ u)) =
    (levl χ (φ u : V) : ℤ) + s a₀ (φ u) * ((χ.order : ℤ) + 2) := rfl
  rw [h13] at h11
  omega

/-- The rows of the twisted swap block: `R b` for the columns `b` of the block. -/
def swapRows [DecidableEq V] {C D : Finset V} (hD : IsCluster χ D) (φ : C ≃ D) (R : Finset C) :
    Finset (rotate χ D) := R.map (φ.trans (rotEquiv χ hD)).toEmbedding

/--  Let `B` be a non-winding block of `pair(C, D)` with rows `R`,
columns `φ(R)` and times `i`, `j`.  Then for every matching `ψ` of `pair(RD, C)` the rows `R b`, `b` a
column of `B`, form a non-winding block of `pair(RD, C)` whose columns are the rows of `B`, with row times
`i'_(R b) = j_b` and column times `j'_a = i_a + h + 2`; it is closed iff `B` is closed.  A matching `ψ`
exists. -/
theorem twisted_swap_block [DecidableEq V] (hirr : IsIrreducible M) {C D : Finset V}
    (hC : IsCluster χ C) (hD : IsCluster χ D) {z : V → V → ℤ} {G : V → V → ℝ}
    (hG : IsPairMatrix χ C D z G) {z' : V → V → ℤ} {G' : V → V → ℝ}
    (hG' : IsPairMatrix χ (rotate χ D) C z' G') {φ : C ≃ D} {R : Finset C} {i : C → ℤ} {j : D → ℤ}
    (hB : IsBlock χ z G φ R i j) :
    (∃ ψ : rotate χ D ≃ C, ∀ r : rotate χ D, G' r (ψ r) ≠ 0) ∧
    ∀ ψ : rotate χ D ≃ C, (∀ r : rotate χ D, G' r (ψ r) ≠ 0) →
      (swapRows χ hD φ R).map ψ.toEmbedding = R ∧
      IsBlock χ z' G' ψ (swapRows χ hD φ R) (fun r => j ((rotEquiv χ hD).symm r))
        (fun a => i a + ((χ.order : ℤ) + 2)) ∧
      (IsClosed G' ψ (swapRows χ hD φ R) ↔ IsClosed G φ R) := by
  classical
  have hNM := swap_product χ hirr hC hD hG hG' φ
  set N : Matrix C C ℝ := Matrix.of fun u u' : C => -G' (Rphi χ (φ u)) u' with hN
  set P : Matrix C C ℝ := Matrix.of fun u u' : C => G u (φ u') with hP
  have hR : IsClass P R := hB.strong
  let θ : C ≃ rotate χ D := φ.trans (rotEquiv χ hD)
  have hθ : ∀ u, ((θ u : rotate χ D) : V) = Rphi χ (φ u) := fun _ => rfl
  have hmem : ∀ u, θ u ∈ swapRows χ hD φ R ↔ u ∈ R := fun u => by
    unfold swapRows
    exact Finset.mem_map' _
  constructor
  · obtain ⟨π, hπ⟩ := exists_matching P N hNM
    refine ⟨θ.symm.trans π, fun r : rotate χ D => ?_⟩
    have h := hπ (θ.symm r)
    intro h0
    apply h
    change -G' (θ (θ.symm r) : rotate χ D) (π (θ.symm r)) = 0
    rw [Equiv.apply_symm_apply, neg_eq_zero]
    exact h0
  · intro ψ hψ
    let π : Equiv.Perm C := θ.trans ψ
    have hπ : ∀ u, N u (π u) ≠ 0 := fun u h => hψ (θ u) (neg_eq_zero.1 h)
    have hreach := reach_matching_iff P N hNM hB.matching π hπ
    -- the matching stays inside the class
    have hstay : ∀ u ∈ R, π u ∈ R := by
      intro u hu
      refine (hR u hu _).2 ⟨reach_of_inverse P N hNM (hπ u), ?_⟩
      have hpow : ∀ k : ℕ, Reach P (π u) ((π ^ k) (π u)) := by
        intro k
        induction k with
        | zero => exact Relation.ReflTransGen.refl
        | succ k ih =>
          rw [pow_succ']
          exact ih.trans (reach_of_inverse P N hNM (hπ _))
      have h1 := hpow (orderOf π - 1)
      have h2 : (π ^ (orderOf π - 1)) (π u) = u := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel (orderOf_pos π),
          pow_orderOf_eq_one]
        rfl
      rwa [h2] at h1
    have hcols : (swapRows χ hD φ R).map ψ.toEmbedding = R := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro a ha
        obtain ⟨r, hr, rfl⟩ := Finset.mem_map.1 ha
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hr
        exact hstay u hu
      · unfold swapRows
        rw [Finset.card_map, Finset.card_map]
    have hback : ∀ u, u ∈ R ↔ π u ∈ R := by
      intro u
      refine ⟨hstay u, fun h => ?_⟩
      rw [← hcols] at h
      obtain ⟨r, hr, h1⟩ := Finset.mem_map.1 h
      have h2 : r = θ u := ψ.injective h1
      rw [h2] at hr
      exact (hmem u).1 hr
    -- reachability in the rotated matrix
    have htr : ∀ u u', Relation.ReflTransGen
        (fun r r' : rotate χ D => G' r (ψ r') ≠ 0) (θ u) (θ u') ↔ Reach P u u' := by
      intro u u'
      rw [← hreach]
      constructor
      · intro h
        have h3 : ∀ r r' : rotate χ D, G' r (ψ r') ≠ 0 → N (θ.symm r) (π (θ.symm r')) ≠ 0 := by
          intro r r' hr h0
          apply hr
          have h2 : -G' (θ (θ.symm r) : rotate χ D) (ψ (θ (θ.symm r'))) = 0 := h0
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, neg_eq_zero] at h2
          exact h2
        have h1 : Relation.ReflTransGen (fun v v' : C => N v (π v') ≠ 0) (θ.symm (θ u))
            (θ.symm (θ u')) := Relation.ReflTransGen.lift θ.symm h3 _ _ h
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h1
        exact h1
      · intro h
        have h3 : ∀ v v' : C, N v (π v') ≠ 0 → G' (θ v) (ψ (θ v')) ≠ 0 :=
          fun v v' hv h0 => hv (neg_eq_zero.2 h0)
        exact Relation.ReflTransGen.lift (p := fun r r' : rotate χ D => G' r (ψ r') ≠ 0) θ h3 _ _ h
    refine ⟨hcols, ⟨hψ, ?_, ?_⟩, ?_⟩
    · intro r hr r'
      obtain ⟨u, rfl⟩ := θ.surjective r
      obtain ⟨u', rfl⟩ := θ.surjective r'
      rw [hmem, htr, htr]
      exact hR u ((hmem u).1 hr) u'
    · intro r hr r' hr' hne
      obtain ⟨u, rfl⟩ := θ.surjective r
      obtain ⟨u', rfl⟩ := θ.surjective r'
      have h1 := swap_times χ hirr hC hD hG hG' hB u ((hmem u).1 hr) (ψ (θ u'))
        (hstay u' ((hmem u').1 hr')) hne
      have h2 : (rotEquiv χ hD).symm (θ u) = φ u := (rotEquiv χ hD).symm_apply_apply (φ u)
      rw [h2]
      exact h1
    · have hcl := closed_iff P N hNM R
      constructor
      · intro H x hx y hy
        refine hcl.2 (fun v hv a ha => ?_) x hx y hy
        obtain ⟨u, rfl⟩ := π.surjective a
        exact neg_eq_zero.2 (H (θ v) (fun h => hv ((hmem v).1 h)) (θ u)
          ((hmem u).2 ((hback u).2 ha)))
      · intro H r hr r' hr'
        obtain ⟨u, rfl⟩ := θ.surjective r
        obtain ⟨u', rfl⟩ := θ.surjective r'
        exact neg_eq_zero.1 (hcl.1 H u (fun h => hr ((hmem u).2 h)) (π u')
          (hstay u' ((hmem u').1 hr')))

/-- The block of `pair(RD, C)` is minus the inverse of the block of `pair(C, D)`. -/
theorem swap_block_inverse [DecidableEq V] (hirr : IsIrreducible M) {C D : Finset V}
    (hC : IsCluster χ C) (hD : IsCluster χ D) {z : V → V → ℤ} {G : V → V → ℝ}
    (hG : IsPairMatrix χ C D z G) {z' : V → V → ℤ} {G' : V → V → ℝ}
    (hG' : IsPairMatrix χ (rotate χ D) C z' G') {φ : C ≃ D} {R : Finset C} {i : C → ℤ} {j : D → ℤ}
    (hB : IsBlock χ z G φ R i j) (H : C → C → ℝ)
    (hH : ∀ u ∈ R, ∀ u₁ ∈ R, ∑ a ∈ R, H u a * G a (φ u₁) = if u = u₁ then 1 else 0) :
    ∀ u ∈ R, ∀ a ∈ R, H u a = -G' (Rphi χ (φ u)) a := by
  classical
  intro u hu a ha
  have hNM := swap_product χ hirr hC hD hG hG' φ
  have h1 := fun {x y} hx hy => block_inverse' _ _ hNM R hB.strong (u := x) (u₁ := y) hx hy
  simp only [Matrix.of_apply] at h1
  calc H u a = ∑ a₁ ∈ R, H u a₁ * (if a₁ = a then 1 else 0) := by simp [ha]
    _ = ∑ a₁ ∈ R, ∑ u₁ ∈ R, H u a₁ * G a₁ (φ u₁) * -G' (Rphi χ (φ u₁)) a := by
        refine Finset.sum_congr rfl fun a₁ ha₁ => ?_
        rw [← h1 ha₁ ha, Finset.mul_sum]
        exact Finset.sum_congr rfl fun u₁ _ => by ring
    _ = ∑ u₁ ∈ R, (if u = u₁ then 1 else 0) * -G' (Rphi χ (φ u₁)) a := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u₁ hu₁ => ?_
        rw [← hH u hu u₁ hu₁, Finset.sum_mul]
    _ = -G' (Rphi χ (φ u)) a := by simp [hu]

end L87Swap
