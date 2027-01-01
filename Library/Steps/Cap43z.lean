/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Cap43
public import Library.Steps.Hkzall

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CAP43Z

open F1 F16 FUSS P1OF

def UNIT_CAP43Z : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
    ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ' →
      CAP43.TRC cs χ m ρ (IsCl χ m) ((m : ℤ) * (P2L2.hC χ : ℤ) + 1) ∧
      CAP43.TRC cs (P1T51B.swapC χ) m ρ' (P1HOM.Fam χ m) ((m : ℤ) * (P2L2.hC χ : ℤ) - 1)

end CAP43Z

theorem CAP43Z.unitProof_CAP43Z : CAP43Z.UNIT_CAP43Z := by
  exact CAP43.unitProof_CAP43 HKZC.unitProof_HKZALL
