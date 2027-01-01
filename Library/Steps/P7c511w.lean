/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P7p59out

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7C511W

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The named premise, the first sentence of printed Theorem 5.9 for the factor `Q` (cited from the earlier paper on twisted integral duality, Theorem B; a hypothesis, not an axiom): -/
def HYP59 (Q : CoxFactor) : Prop :=
  ∀ w : Q.G, SG3N.NF Q Refl.S w = SG3N.NF Q Refl.SR w

/-- for every finite irreducible factor of rank at least two, `U^+ ≅ U^-` as `ℂW`-modules. -/
def UNIT_P7C511W : Prop :=
  ∀ Q : CoxFactor, 2 ≤ Fintype.card Q.B → HYP59 Q →
    ∃ e : P7P59.Uplus Q ≃ₗ[ℂ] P7P59.Uminus Q, ∀ (w : Q.G) (x : P7P59.Uplus Q) (hx : P7P59.wAct Q w x ∈ P7P59.Uplus Q),
      P7P59.wAct Q w (e x : (faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) → ℂ) =
        (e ⟨P7P59.wAct Q w x, hx⟩ : (faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) → ℂ)

end P7C511W

theorem P7C511W.unitProof_P7C511W : P7C511W.UNIT_P7C511W := by
  intro Q hRank h59
  have part3 : P7P59COMP.PART3 := P7P59OUT.unitProof_P7P59OUT
  unfold P7P59COMP.PART3 at part3
  exact (part3 Q hRank).mp h59
