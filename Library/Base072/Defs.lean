/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base072.Prim

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F72.Defs

open F1 F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem prodOn_univ [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) :
    prodOn cs χ Finset.univ b = χ.prod b := by
  rfl

/-- `ρ_i ∈ lev χ 1` for `i` black and `ρ_i ∈ lev χ 2` for `i` white. -/
theorem rhoLev_mem_lev [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B) :
    rhoLev χ i ∈ lev χ (if χ.colour i = true then 1 else 2) := by
  by_cases hc : χ.colour i = true
  · rw [if_pos hc]
    exact (Prim.mem_lev_one χ _).mpr ⟨i, hc, by simp [rhoLev, hc]⟩
  · rw [if_neg hc]
    exact (Prim.mem_lev_two χ _).mpr ⟨i, by simpa using hc, (Prim.Rphi_neg_simpleRoot χ i).symm⟩

end F72.Defs
