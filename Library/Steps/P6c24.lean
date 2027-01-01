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

namespace P6C24

/-- The linear-algebra core of (2.4) (the earlier paper on twisted integral duality), as one Prop. -/
def UNIT_P6C24 : Prop :=
  (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : Type) [Fintype C] [DecidableEq C]
      (l : Module.Basis C ℝ E) (k : C) (r : E),
      (∀ b, b ≠ k → inner ℝ r (l b) = 0) → inner ℝ r (l k) ≠ 0 →
      ∀ x : E, (∀ b, b ≠ k → 0 ≤ inner ℝ x (l b)) → (∀ b, b ≠ k → inner ℝ x (l b) ≤ 0) →
        ∃ m : ℝ, x = m • r) ∧
  (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : Type)
      (l : C → E) (k : C) (r : E),
      0 < inner ℝ r (l k) →
      ∀ m : ℝ, 0 < m → ¬ (∀ b, inner ℝ (m • r) (l b) ≤ 0))

theorem multiple_of_root (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : Type) [Fintype C]
    [DecidableEq C] (l : Module.Basis C ℝ E) (k : C) (r : E)
    (hr : ∀ b, b ≠ k → inner ℝ r (l b) = 0) (hrk : inner ℝ r (l k) ≠ 0) (x : E)
    (hF : ∀ b, b ≠ k → 0 ≤ inner ℝ x (l b)) (hT : ∀ b, b ≠ k → inner ℝ x (l b) ≤ 0) :
    ∃ m : ℝ, x = m • r := by
  refine ⟨inner ℝ x (l k) / inner ℝ r (l k), ?_⟩
  obtain ⟨y, hy⟩ : ∃ y : E, y = x - (inner ℝ x (l k) / inner ℝ r (l k)) • r := ⟨_, rfl⟩
  have hyl : ∀ b, inner ℝ y (l b) = 0 := by
    intro b
    rw [hy, inner_sub_left, real_inner_smul_left]
    by_cases hb : b = k
    · subst hb
      first
        | (rw [div_mul_cancel₀ _ hrk, sub_self]; done)
        | (field_simp; done)
        | (field_simp; ring)
    · rw [hr b hb, mul_zero, sub_zero]
      exact le_antisymm (hT b hb) (hF b hb)
  have hyy : inner ℝ y y = 0 := by
    calc inner ℝ y y = inner ℝ y (∑ b, l.repr y b • l b) := by rw [l.sum_repr y]
      _ = ∑ b, l.repr y b * inner ℝ y (l b) := by
          rw [inner_sum]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [real_inner_smul_right]
      _ = 0 := by simp [hyl]
  have hy0 : y = 0 := inner_self_eq_zero.mp hyy
  rw [hy] at hy0
  exact sub_eq_zero.mp hy0

theorem no_positive_multiple (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : Type)
    (l : C → E) (k : C) (r : E) (hrk : 0 < inner ℝ r (l k)) (m : ℝ) (hm : 0 < m) :
    ¬ (∀ b, inner ℝ (m • r) (l b) ≤ 0) := by
  intro h
  have h1 := h k
  rw [real_inner_smul_left] at h1
  have h2 : 0 < m * inner ℝ r (l k) := mul_pos hm hrk
  linarith

theorem unitProof_P6C24 : UNIT_P6C24 := by
  refine ⟨?_, ?_⟩
  · intro E _ _ C _ _ l k r h1 h2 x h3 h4
    exact multiple_of_root E C l k r h1 h2 x h3 h4
  · intro E _ _ C l k r h1 m hm
    exact no_positive_multiple E C l k r h1 m hm

end P6C24
