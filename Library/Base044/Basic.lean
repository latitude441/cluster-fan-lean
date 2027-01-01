/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base018.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F44

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section L1Def

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- a level may be empty, and `R` maps `Π^(i)` onto
`Π^((i + 2) mod (h + 2))`. -/
def LevelsL1 [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Prop :=
  (∀ i, i ≤ χ.order + 1 → lev χ i ⊆ (↑(aPos cs) : Set (B →₀ ℝ))) ∧
    (∀ a ∈ aPos cs, ∃! i, i ≤ χ.order + 1 ∧ a ∈ lev χ i) ∧
    ∀ i, i ≤ χ.order + 1 → Rphi χ '' lev χ i = lev χ ((i + 2) % (χ.order + 2))

end L1Def

/-- every finite irreducible `W`, both colourings; rank one
included, where it holds: -/
def L1 : Prop :=
  ∀ Wc : CoxFactor, LevelsL1 Wc.chi

end F44
