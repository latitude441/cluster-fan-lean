/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

-- Corpus: Mathlib only.

namespace P6C41

/-- The two linear-algebra steps of (4.1) and (4.5) (the earlier paper on twisted integral duality), as one Prop. -/
def UNIT_P6C41 : Prop :=
  (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ι C : Type) [Fintype C] [DecidableEq C]
      (α : Module.Basis ι ℝ E) (l : Module.Basis C ℝ E) (r : C → E) (K : Finset C),
      (∀ b, b ∉ K → ∀ b', b' ≠ b → inner ℝ (r b) (l b') = 0) →
      (∀ b, b ∉ K → inner ℝ (r b) (l b) < 0) →
      (∀ b, b ∉ K → ∀ i, 0 ≤ α.repr (r b) i) →
      ∀ x : E, (∀ i, 0 ≤ α.repr x i) →
        (∀ k ∈ K, inner ℝ x (l k) = 0) →
        (∀ b, b ∉ K → 0 ≤ inner ℝ x (l b)) →
        x = 0) ∧
  (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : Type) [Fintype C] [DecidableEq C]
      (l : Module.Basis C ℝ E) (r : C → E) (K : Finset C) (n : C → ℝ) (v g : E),
      g = (∑ k ∈ K, n k • l k) + v →
      (∀ k ∈ K, ∀ b, b ≠ k → inner ℝ (r k) (l b) = 0) →
      (∀ k ∈ K, 0 < inner ℝ (r k) (l k)) →
      (∀ k ∈ K, ∃ m : ℝ, 0 < m ∧ 0 ≤ inner ℝ (m • r k) v) →
      ∀ k ∈ K, n k ≤ l.repr g k)

theorem step41 (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ι C : Type) [Fintype C] [DecidableEq C]
    (α : Module.Basis ι ℝ E) (l : Module.Basis C ℝ E) (r : C → E) (K : Finset C)
    (hr_orth : ∀ b, b ∉ K → ∀ b', b' ≠ b → inner ℝ (r b) (l b') = 0)
    (hr_neg : ∀ b, b ∉ K → inner ℝ (r b) (l b) < 0)
    (hr_pos : ∀ b, b ∉ K → ∀ i, 0 ≤ α.repr (r b) i)
    (x : E) (hx_nonneg : ∀ i, 0 ≤ α.repr x i)
    (hxK : ∀ k ∈ K, inner ℝ x (l k) = 0)
    (hxC : ∀ b, b ∉ K → 0 ≤ inner ℝ x (l b)) : x = 0 := by
  classical
  let S : Finset C := Finset.univ.filter (fun b => b ∉ K)
  have hmemS : ∀ b, b ∈ S ↔ b ∉ K := fun b => by simp [S]
  obtain ⟨y, hy⟩ : ∃ y : E, y = x - ∑ b ∈ S, (inner ℝ x (l b) / inner ℝ (r b) (l b)) • r b := ⟨_, rfl⟩
  have hyl : ∀ b', inner ℝ y (l b') = 0 := by
    intro b'
    have hsum : inner ℝ (∑ b ∈ S, (inner ℝ x (l b) / inner ℝ (r b) (l b)) • r b) (l b') =
        ∑ b ∈ S, (inner ℝ x (l b) / inner ℝ (r b) (l b)) * inner ℝ (r b) (l b') := by
      rw [sum_inner]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [real_inner_smul_left]
    rw [hy, inner_sub_left, hsum]
    by_cases hb' : b' ∈ K
    · rw [hxK b' hb', Finset.sum_eq_zero]
      · simp
      · intro b hb
        have hbK : b ∉ K := (hmemS b).1 hb
        have hne : b' ≠ b := fun h => hbK (h ▸ hb')
        rw [hr_orth b hbK b' hne, mul_zero]
    · have hb'S : b' ∈ S := (hmemS b').2 hb'
      rw [Finset.sum_eq_single b']
      · have hne : inner ℝ (r b') (l b') ≠ 0 := (hr_neg b' hb').ne
        first
          | (rw [div_mul_cancel₀ _ hne, sub_self]; done)
          | (field_simp; done)
          | (field_simp; ring)
      · intro b hb hbb'
        have hbK : b ∉ K := (hmemS b).1 hb
        rw [hr_orth b hbK b' (Ne.symm hbb'), mul_zero]
      · intro h
        exact absurd hb'S h
  have hyy : inner ℝ y y = 0 := by
    calc inner ℝ y y = inner ℝ y (∑ b, l.repr y b • l b) := by rw [l.sum_repr y]
      _ = ∑ b, l.repr y b * inner ℝ y (l b) := by
          rw [inner_sum]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [real_inner_smul_right]
      _ = 0 := by simp [hyl]
  have hy0 : y = 0 := inner_self_eq_zero.mp hyy
  have hx : x = ∑ b ∈ S, (inner ℝ x (l b) / inner ℝ (r b) (l b)) • r b := by
    rw [hy] at hy0
    exact sub_eq_zero.mp hy0
  have hcoord : ∀ i, α.repr x i ≤ 0 := by
    intro i
    have hcalc : α.repr x i = ∑ b ∈ S, (inner ℝ x (l b) / inner ℝ (r b) (l b)) * α.repr (r b) i := by
      conv_lhs => rw [hx]
      simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [hcalc]
    apply Finset.sum_nonpos
    intro b hb
    have hbK : b ∉ K := (hmemS b).1 hb
    have h1 : 0 ≤ inner ℝ x (l b) := hxC b hbK
    have h2 : inner ℝ (r b) (l b) < 0 := hr_neg b hbK
    have hc0 : inner ℝ x (l b) / inner ℝ (r b) (l b) ≤ 0 := div_nonpos_iff.mpr (Or.inl ⟨h1, h2.le⟩)
    have h3 : 0 ≤ α.repr (r b) i := hr_pos b hbK i
    nlinarith
  have hrepr : α.repr x = 0 := by
    ext i
    rw [Finsupp.zero_apply]
    exact le_antisymm (hcoord i) (hx_nonneg i)
  exact α.repr.map_eq_zero_iff.mp hrepr

theorem step45 (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : Type) [Fintype C] [DecidableEq C]
    (l : Module.Basis C ℝ E) (r : C → E) (K : Finset C) (n : C → ℝ) (v g : E)
    (hg : g = (∑ k ∈ K, n k • l k) + v)
    (hr_orth : ∀ k ∈ K, ∀ b, b ≠ k → inner ℝ (r k) (l b) = 0)
    (hr_pos : ∀ k ∈ K, 0 < inner ℝ (r k) (l k))
    (hU : ∀ k ∈ K, ∃ m : ℝ, 0 < m ∧ 0 ≤ inner ℝ (m • r k) v) :
    ∀ k ∈ K, n k ≤ l.repr g k := by
  intro k hk
  have hexp : inner ℝ (r k) v = l.repr v k * inner ℝ (r k) (l k) := by
    calc inner ℝ (r k) v = inner ℝ (r k) (∑ b, l.repr v b • l b) := by rw [l.sum_repr v]
      _ = ∑ b, l.repr v b * inner ℝ (r k) (l b) := by
          rw [inner_sum]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [real_inner_smul_right]
      _ = l.repr v k * inner ℝ (r k) (l k) := by
          rw [Finset.sum_eq_single k]
          · intro b _ hbk
            rw [hr_orth k hk b hbk, mul_zero]
          · intro h
            exact absurd (Finset.mem_univ k) h
  obtain ⟨m, hm0, hm⟩ := hU k hk
  rw [real_inner_smul_left] at hm
  have h1 : 0 ≤ inner ℝ (r k) v := by nlinarith
  have hp := hr_pos k hk
  have h2 : 0 ≤ l.repr v k := by
    rw [hexp] at h1
    nlinarith
  have hrep : l.repr g k = n k + l.repr v k := by
    rw [hg, map_add, Finsupp.add_apply, map_sum]
    congr 1
    simp only [map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp [hk, Finset.sum_ite_eq', Finset.sum_ite_eq]
  rw [hrep]
  linarith

theorem unitProof_P6C41 : UNIT_P6C41 := by
  refine ⟨?_, ?_⟩
  · intro E _ _ ι C _ _ α l r K h1 h2 h3 x h4 h5 h6
    exact step41 E ι C α l r K h1 h2 h3 x h4 h5 h6
  · intro E _ _ C _ _ l r K n v g h1 h2 h3 h4
    exact step45 E C l r K n v g h1 h2 h3 h4

end P6C41
