/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base014.Basic
public import Library.Base014.SC1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F14.Label

open Real

/-- **Arithmetic form.** If `m ≥ 2` and `4 cos² (π / m)` is an integer `n`, then `m ∈ {2, 3, 4, 6}`. -/
theorem label_mem_of_int {m : ℕ} (hm : 2 ≤ m) {n : ℤ} (h : (n : ℝ) = 4 * cos (π / (m : ℝ)) ^ 2) :
    m ∈ ({2, 3, 4, 6} : Finset ℕ) := by
  by_contra hmem
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
  obtain ⟨h2, h3, h4, h6⟩ := hmem
  rcases (show m = 5 ∨ 7 ≤ m by omega) with rfl | h7
  · exact SC1.int_ne_four_cos_sq_five n h
  · exact SC1.int_ne_four_cos_sq_of_seven_le h7 n h

end F14.Label
