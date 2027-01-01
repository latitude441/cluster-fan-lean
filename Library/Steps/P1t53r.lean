/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1blcz
public import Library.Steps.P1h12cz

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1T53R

open F1 F16

/-- The Orlik-Solomon factorisation (the named cited hypothesis): `χ(A^X, t) = ∏_{i < dim X} (t - e_i)`, `e_i` natural numbers, every flat `X`. -/
def FACT53 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W),
    F16.IsIrreducible M → ∀ μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ, P2T1.IsMobius cs μ →
    ∀ X : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs X →
      ∃ e : Fin (Module.finrank ℝ X) → ℕ, ∀ t : ℤ, P2T1.chiX cs μ X t = ∏ i : Fin (Module.finrank ℝ X), (t - (e i : ℤ))

/-- **Theorem 5.3 of the earlier paper on shellings, whole**, relative to the cited factorisation: the block count, equation (1), the factorised coefficient. -/
def THM53R : Prop :=
  FACT53 → P1BLC.THM53D ∧ P1H12.H12 ∧ FACT53

/-- Theorem 5.3 whole, relative to the Orlik-Solomon factorisation. -/
def UNIT_P1T53R : Prop := THM53R

end P1T53R

theorem P1T53R.unitProof_P1T53R : P1T53R.UNIT_P1T53R := by
  intro hFact53
  exact ⟨P1BLCZ.unitProof_P1BLCZ.1.1, P1H12CZ.unitProof_P1H12CZ, hFact53⟩
