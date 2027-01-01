/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F14.SC1

open Real

/-- **The case `m = 5`** (export). `4 cos² (π / 5) = (3 + √5) / 2` lies strictly between `2` and `3`
(`Real.cos_pi_div_five`), so it is not an integer. -/
theorem int_ne_four_cos_sq_five (n : ℤ) : (n : ℝ) ≠ 4 * cos (π / ((5 : ℕ) : ℝ)) ^ 2 := by
  intro h
  rw [Nat.cast_ofNat, Real.cos_pi_div_five] at h
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ √5 := Real.sqrt_nonneg 5
  have hs2 : (2 : ℝ) < √5 := by nlinarith
  have hs3 : √5 < 3 := by nlinarith
  have hv : 4 * ((1 + √5) / 4) ^ 2 = (3 + √5) / 2 := by
    linear_combination (1 / 4 : ℝ) * h5
  rw [hv] at h
  have h1 : (5 : ℝ) < 2 * n := by linarith
  have h2 : (2 : ℝ) * n < 6 := by linarith
  have h1' : (5 : ℤ) < 2 * n := by exact_mod_cast h1
  have h2' : 2 * n < (6 : ℤ) := by exact_mod_cast h2
  omega

/-- **The case `m ≥ 7`** (export). For `m ≥ 7`, `0 < π / m < π / 6`, so `√3 / 2 = cos (π / 6) < cos (π / m) < 1`
and `3 < 4 cos² (π / m) < 4`: it is not an integer. -/
theorem int_ne_four_cos_sq_of_seven_le {m : ℕ} (hm : 7 ≤ m) (n : ℤ) :
    (n : ℝ) ≠ 4 * cos (π / (m : ℝ)) ^ 2 := by
  intro h
  have hpi := Real.pi_pos
  have hm7 : (7 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hx0 : 0 < π / (m : ℝ) := div_pos hpi hm0
  have hx6 : π / (m : ℝ) < π / 6 := div_lt_div_of_pos_left hpi (by norm_num) (by linarith)
  have hlt : cos (π / 6) < cos (π / (m : ℝ)) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi hx0.le (by linarith) hx6
  rw [Real.cos_pi_div_six] at hlt
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have hsin : 0 < sin (π / (m : ℝ)) := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith)
  have hsc := Real.sin_sq_add_cos_sq (π / (m : ℝ))
  have hc0 : 0 < cos (π / (m : ℝ)) := lt_of_le_of_lt (by positivity) hlt
  have hlo : (3 : ℝ) < 4 * cos (π / (m : ℝ)) ^ 2 := by nlinarith
  have hhi : 4 * cos (π / (m : ℝ)) ^ 2 < 4 := by nlinarith
  have h1' : (3 : ℤ) < n := by exact_mod_cast (h ▸ hlo)
  have h2' : n < (4 : ℤ) := by exact_mod_cast (h ▸ hhi)
  omega

end F14.SC1
