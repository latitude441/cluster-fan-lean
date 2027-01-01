/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1t63
public import Library.Steps.L98prj

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1T63NP

open F1 F16

/-- The exponents exist: there is a Moebius function of the flats, and for each one every flat `X` has `dim X` natural numbers
`b_i^X` with `χ(A^X, t) = ∏_i (t - b_i^X)` for every integer `t`. -/
def EXPO : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W),
    F16.IsIrreducible M →
      (∃ μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ, P2T1.IsMobius cs μ) ∧
      ∀ μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ, P2T1.IsMobius cs μ →
        ∃ b : (X : Submodule ℝ (B →₀ ℝ)) → Fin (Module.finrank ℝ X) → ℕ, P1T63.IsExp cs μ b

/-- Theorems 6.2 and 6.3 of the earlier paper on shellings and the sentence on the positive part, with the existence of the exponents;
no hypothesis. -/
def UNIT_P1T63NP : Prop := EXPO ∧ P1T63.UNIT_P1T63

end P1T63NP

open private HXP1K57BAux.exists_mobius from Library.Steps.P1k57

theorem P1T63NP.unitProof_P1T63NP : P1T63NP.UNIT_P1T63NP := by
  classical
  refine ⟨?_, P1T63.unitProof_P1T63⟩
  intro B W _ _ M _ _ _ cs hir
  refine ⟨HXP1K57BAux.exists_mobius cs, fun μ hμ => ?_⟩
  have h (X : Submodule ℝ (B →₀ ℝ)) : ∃ e : Fin (Module.finrank ℝ X) → ℕ, P2T1.IsFlat cs X →
      ∀ t : ℤ, P2T1.chiX cs μ X t = ∏ i : Fin (Module.finrank ℝ X), (t - (e i : ℤ)) := by
    by_cases hX : P2T1.IsFlat cs X
    · obtain ⟨e, he⟩ := L98PRJ.fact53 B W M cs hir μ hμ X hX
      exact ⟨e, fun _ => he⟩
    · exact ⟨fun _ => 0, fun h => (hX h).elim⟩
  choose b hb using h
  exact ⟨b, fun X hX t => hb X hX t⟩
