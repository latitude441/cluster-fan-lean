/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1c58l
public import Library.Steps.Hkzall

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1C58LZ

open F1 F16 FUSS P1OF

open Classical in

def UNIT_P1C58LZ : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (k : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ), IsLabOrd cs χ (k + 1) ρ →
      ∃ φ : (Σ c : P1C58L.MC cs χ k, W ⧸ P1C58L.stabX cs (PRINTBR.fixSp cs (c.1 0).1)) → Finset (Finset (FussVtx B)),
        Function.Injective φ ∧ Set.range φ = P1BLC.blkF cs χ (k + 1) ρ (fun _ => True) ∧
        ∀ (w : W) (x : Σ c : P1C58L.MC cs χ k, W ⧸ P1C58L.stabX cs (PRINTBR.fixSp cs (c.1 0).1)),
          φ ⟨x.1, w • x.2⟩ = (φ x).image (fun T => T.image (P1BLK.actVtx cs w))

end P1C58LZ

theorem P1C58LZ.unitProof_P1C58LZ : P1C58LZ.UNIT_P1C58LZ := by
  exact P1C58L.unitProof_P1C58L HKZC.unitProof_HKZALL
