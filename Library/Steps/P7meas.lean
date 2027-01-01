/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P7t41m
public import Library.Steps.Cap41r
public import Library.Steps.P1blcz

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7MEAS

open F1 F16 FUSS P1OF

open Classical in
/-- **Theorem 4.1 of the earlier paper on parabolic geometry and homology (The two flat measures)**, whole: for every finite irreducible Coxeter system, every bicolouring, every `m ≥ 1`, both parking complexes
(`t = mh + 1` for the full complex `cpfL`, `t = mh - 1` for the positive complex `cpfPos`), all admissible label orders and the Möbius function `μ` of the lattice of flats.
(1) `B_X = χ(X, t)` and `φ_X = (-1)^(dim X) χ(X, -t)` for every flat `X`;
(2) `φ_Y = ∑_{X ⊆ Y} B_X reg(X, Y)` for every flat `Y`;
(3) the matrix forms `B Z = P(t)` and `φ Ω Z = P(-t)`: `∑_{X ⊆ Y} B_X = t^(dim Y)` and `∑_{X ⊆ Y} (-1)^(dim X) φ_X = (-t)^(dim Y)`. -/
def UNIT_P7MEAS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W),
    F16.IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    ∀ (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ), P2T1.IsMobius cs μ →
    ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
    ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ' →
      -- (1)
      (∀ X : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs X →
        (((P1BLC.blkF cs χ m ρ (fun Y => Y = X)).ncard : ℤ) = P2T1.chiX cs μ X ((m : ℤ) * (P2L2.hC χ : ℤ) + 1) ∧
          (((cpfL cs χ m).filter fun S => P1BLC.spanPts S = X).card : ℤ) =
            (-1) ^ Module.finrank ℝ X * P2T1.chiX cs μ X (-((m : ℤ) * (P2L2.hC χ : ℤ) + 1))) ∧
        (((P1BLC.blkP cs χ m ρ' (fun Y => Y = X)).ncard : ℤ) = P2T1.chiX cs μ X ((m : ℤ) * (P2L2.hC χ : ℤ) - 1) ∧
          (((P1T51B.cpfPos cs χ m).filter fun S => P1BLC.spanPts S = X).card : ℤ) =
            (-1) ^ Module.finrank ℝ X * P2T1.chiX cs μ X (-((m : ℤ) * (P2L2.hC χ : ℤ) - 1)))) ∧
      -- (2)
      (∀ Y : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs Y →
        (((cpfL cs χ m).filter fun S => P1BLC.spanPts S = Y).card : ℤ) =
          ∑ᶠ (X : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs X ∧ X ≤ Y),
            ((P1BLC.blkF cs χ m ρ (fun Z => Z = X)).ncard : ℤ) * (P1FLM.rXY cs X Y : ℤ) ∧
        (((P1T51B.cpfPos cs χ m).filter fun S => P1BLC.spanPts S = Y).card : ℤ) =
          ∑ᶠ (X : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs X ∧ X ≤ Y),
            ((P1BLC.blkP cs χ m ρ' (fun Z => Z = X)).ncard : ℤ) * (P1FLM.rXY cs X Y : ℤ)) ∧
      -- (3)
      (∀ Y : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs Y →
        (∑ᶠ (X : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs X ∧ X ≤ Y),
            ((P1BLC.blkF cs χ m ρ (fun Z => Z = X)).ncard : ℤ)) = ((m : ℤ) * (P2L2.hC χ : ℤ) + 1) ^ Module.finrank ℝ Y ∧
        (∑ᶠ (X : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs X ∧ X ≤ Y),
            (-1) ^ Module.finrank ℝ X * (((cpfL cs χ m).filter fun S => P1BLC.spanPts S = X).card : ℤ)) =
          (-((m : ℤ) * (P2L2.hC χ : ℤ) + 1)) ^ Module.finrank ℝ Y ∧
        (∑ᶠ (X : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs X ∧ X ≤ Y),
            ((P1BLC.blkP cs χ m ρ' (fun Z => Z = X)).ncard : ℤ)) = ((m : ℤ) * (P2L2.hC χ : ℤ) - 1) ^ Module.finrank ℝ Y ∧
        (∑ᶠ (X : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs X ∧ X ≤ Y),
            (-1) ^ Module.finrank ℝ X * (((P1T51B.cpfPos cs χ m).filter fun S => P1BLC.spanPts S = X).card : ℤ)) =
          (-((m : ℤ) * (P2L2.hC χ : ℤ) - 1)) ^ Module.finrank ℝ Y)

end P7MEAS

theorem P7MEAS.unitProof_P7MEAS : P7MEAS.UNIT_P7MEAS := by
  classical
  intro B W _ _ M _ _ _ cs hM χ m hm μ hμ ρ hρ ρ' hρ'
  have h1 := P7T41M.unitProof_P7T41M B W M cs hM χ m hm μ hμ ρ hρ ρ' hρ'
  refine ⟨fun X hX => ?_, fun Y hY => ?_, fun Y hY => ?_⟩
  · have h2 := P1BLCZ.unitProof_P1BLCZ.1.1 B W M cs hM χ m hm ρ hρ ρ' hρ' μ hμ X hX
    exact ⟨⟨h2.1, by convert (h1.1 X hX).1⟩, h2.2, by convert (h1.1 X hX).2⟩
  · have h3 := CAP41R.unitProof_CAP41R B W M cs hM χ m hm ρ hρ ρ' hρ' Y hY
    exact ⟨by convert h3.1, by convert h3.2⟩
  · have h4 := h1.2 Y hY
    convert h4
