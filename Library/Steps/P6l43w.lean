/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P6l43b
public import Library.Steps.P6s4cr

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P6L43W

open F1 F16 Classical

attribute [local instance] F16.CPFVtx.linearOrder

/-- Lemma 4.3 of the earlier paper on twisted integral duality whole: items (1), (2) and (3), with (2b) stated outright. -/
def UNIT_P6L43W : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → P6V.IsCryst M → 2 ≤ Fintype.card B → ∀ (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ),
      P6V.IsTopCycle χ o → (∀ C ∈ P6V.clusters χ, o C = 1 ∨ o C = -1) →
      -- (1)
      (∀ D ∈ P6V.clusters χ, ∀ z : W,
        F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2) (fun s => P6V.LKc χ o D z s.1) = 0) ∧
      -- (2a)
      (∀ (ψ : Finset (CPFVtx B) → ℤ) (s : Finset (CPFVtx B)), P6L43B.Phi χ o (P6L43B.cob ψ) s = 0) ∧
      -- (2b)
      (∀ φ : Finset (CPFVtx B) → ℤ,
        F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2) (fun s => P6L43B.Phi χ o φ s.1) = 0) ∧
      -- (3a)
      (∀ u : W, ∀ D ∈ P6V.clusters χ, ∀ z : W, ∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
        P6V.LKc χ o D (u * z) (s.image (act cs u)) = P6L43B.vsign (act cs u) s * P6V.LKc χ o D z s) ∧
      -- (3b)
      (∀ (u : W) (φ φ' : Finset (CPFVtx B) → ℤ),
        (∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1), φ' (s.image (act cs u)) = P6L43B.vsign (act cs u) s * φ s) →
        ∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
          P6L43B.Phi χ o φ' (s.image (act cs u)) = P6L43B.vsign (act cs u) s * P6L43B.Phi χ o φ s) ∧
      -- (3c)
      (∀ F : F16.Refl, ∀ C ∈ P6V.clusters χ, ∀ w : W, ∃ C' ∈ P6V.clusters χ, ∃ w' : W,
        (P6V.cfacet χ C w).image (Fx χ F) = P6V.cfacet χ C' w' ∧
          o C * P6V.osign χ C w * P6L43B.vsign (Fx χ F) (P6V.cfacet χ C w) = P6L43B.degF χ F * (o C' * P6V.osign χ C' w')) ∧
      -- (3d)
      (∀ D ∈ P6V.clusters χ, ∀ z : W, ∀ D' ∈ P6V.clusters χ, ∀ z' : W,
        (P6V.cfacet χ D z).image (Fx χ F16.Refl.SR) = P6V.cfacet χ D' z' →
        ∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
          P6L43B.vsign (Fx χ F16.Refl.S) s * P6V.LKc χ o D z s =
            P6L43B.degF χ F16.Refl.S * P6V.LKc χ o D' z' (s.image (Fx χ F16.Refl.S))) ∧
      -- (3e)
      (∀ (u : W) (φ φ' : Finset (CPFVtx B) → ℤ),
        (∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
          φ' (s.image (act cs u ∘ Fx χ F16.Refl.SR)) = P6L43B.vsign (act cs u ∘ Fx χ F16.Refl.SR) s * φ s) →
        ∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
          P6L43B.Phi χ o φ' (s.image (act cs u ∘ Fx χ F16.Refl.S)) =
            (-1) ^ Fintype.card B * (P6L43B.vsign (act cs u ∘ Fx χ F16.Refl.S) s * P6L43B.Phi χ o φ s))

end P6L43W

theorem P6L43W.unitProof_P6L43W : P6L43W.UNIT_P6L43W := by
  intro B W _ _ M _ _ cs hirr hcr hn χ o ho horient
  have linkCycles : P6V.UNIT_P6S4C := P6V.unitProof_P6S4C
  obtain ⟨_, killsCoboundaries, phiCycle, equivariance⟩ :=
    P6L43B.unitProof_P6L43B B W M cs hirr hcr hn χ o ho horient
  exact ⟨linkCycles B W M cs hirr hcr χ o ho, killsCoboundaries,
    phiCycle linkCycles, equivariance⟩
