/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

-- Library: none
namespace VIII91

/-- Step (a) of the printed proof: `0 < sin ψ' < sin ψ`. -/
theorem sin_step {ψ' ψ : ℝ} (h0 : 0 < ψ') (h1 : ψ' < ψ) (h2 : ψ ≤ Real.pi / 3) :
    0 < Real.sin ψ' ∧ Real.sin ψ' < Real.sin ψ := by
  have hπ := Real.pi_pos
  exact ⟨Real.sin_pos_of_pos_of_lt_pi h0 (by linarith),
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) h1⟩

/-- Step (b) of the printed proof: `|x| ψ' < π/2`, `cos (x ψ') > 0` and `cos (x ψ') ≥ cos (x ψ) ≥ 0`. -/
theorem cos_step {ψ' ψ x : ℝ} (h0 : 0 < ψ') (h1 : ψ' < ψ) (hx : |x| * ψ ≤ Real.pi / 2) :
    |x| * ψ' < Real.pi / 2 ∧ 0 < Real.cos (x * ψ') ∧
      Real.cos (x * ψ) ≤ Real.cos (x * ψ') ∧ 0 ≤ Real.cos (x * ψ) := by
  have hπ := Real.pi_pos
  have hψ : 0 < ψ := h0.trans h1
  have e : ∀ y : ℝ, 0 < y → Real.cos (x * y) = Real.cos (|x| * y) := fun y hy => by
    rw [← Real.cos_abs (x * y), abs_mul, abs_of_pos hy]
  have a0 : 0 ≤ |x| * ψ' := mul_nonneg (abs_nonneg x) h0.le
  have a1 : 0 ≤ |x| * ψ := mul_nonneg (abs_nonneg x) hψ.le
  have lt : |x| * ψ' < Real.pi / 2 := by
    rcases (abs_nonneg x).eq_or_lt with h | h
    · rw [← h, zero_mul]; linarith
    · exact (mul_lt_mul_of_pos_left h1 h).trans_le hx
  rw [e ψ' h0, e ψ hψ]
  exact ⟨lt, Real.cos_pos_of_mem_Ioo ⟨by linarith, lt⟩,
    Real.cos_le_cos_of_nonneg_of_le_pi a0 (by linarith)
      (mul_le_mul_of_nonneg_left h1.le (abs_nonneg x)),
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, hx⟩⟩

/-- Let `0 < ψ' < ψ ≤ π/3`, and let `x` be a real number with
`|x| ψ ≤ π/2`. Then `cos (x ψ) sin ψ' < cos (x ψ') sin ψ`.

Source: a lemma of an earlier version of the text on the rank 2 case; the present papers do not contain it. It
compares two products of a cosine and a sine.

Hand proof: The sine increases on [0, pi/3], so 0 < sin(psi') < sin(psi). We have |x| psi' <= |x| psi <= pi/2, and the
first inequality is strict unless x = 0. So cos(x psi') > 0, and cos(x psi') >= cos(x psi) >= 0, because the cosine
decreases on [0, pi/2] and is even. Hence cos(x psi) sin(psi') <= cos(x psi') sin(psi') < cos(x psi') sin(psi).

Fidelity: x is any real number with |x| psi <= pi/2. The hypotheses are 0 < psi' < psi <= pi/3. -/
theorem unitProof_VIII91 :
    ∀ ψ' ψ x : ℝ, 0 < ψ' → ψ' < ψ → ψ ≤ Real.pi / 3 → |x| * ψ ≤ Real.pi / 2 →
      Real.cos (x * ψ) * Real.sin ψ' < Real.cos (x * ψ') * Real.sin ψ := by
  intro ψ' ψ x h0 h1 h2 hx
  obtain ⟨s0, s1⟩ := sin_step h0 h1 h2
  obtain ⟨-, c0, c1, -⟩ := cos_step h0 h1 hx
  exact (mul_le_mul_of_nonneg_right c1 s0.le).trans_lt (mul_lt_mul_of_pos_left s1 c0)

end VIII91
