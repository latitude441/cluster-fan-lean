/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P7p59

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7P59COMP.P57C

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The boundary map over `ℂ`: -/
noncomputable def bdC {V : Type} [LinearOrder V] (Δ : Finset (Finset V)) (m n : ℤ) :
    ((faces Δ m) → ℂ) →ₗ[ℂ] ((faces Δ n) → ℂ) :=
  ((bdMatrix Δ m n).map (Int.cast : ℤ → ℂ)).mulVecLin

/-- The chain map over `ℂ` of a vertex map `φ`: -/
noncomputable def pushMapC {V : Type} [LinearOrder V] (Δ : Finset (Finset V)) (k : ℤ) (φ : V → V) :
    ((faces Δ k) → ℂ) →ₗ[ℂ] ((faces Δ k) → ℂ) :=
  ((P4THIV.pushMatrix Δ k φ).map (Int.cast : ℤ → ℂ)).mulVecLin

/-- `U = H^{R = (-1)^(n+1)}`: the top cycles `z` over `ℂ` with `R z = (-1)^(n+1) z`, `n` the rank. -/
noncomputable def Uall (Q : CoxFactor) : Submodule ℂ ((faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) → ℂ) :=
  LinearMap.ker (bdC (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (dim (cpf Q.cs Q.chi) - 1)) ⊓
    LinearMap.ker (pushMapC (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (Rx Q.chi) -
      ((-1 : ℂ) ^ (Fintype.card Q.B + 1)) • LinearMap.id)

/-- The chain map of the vertex action of `w ∈ W`. -/
noncomputable def wAct (Q : CoxFactor) (w : Q.G) :
    ((faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) → ℂ) →ₗ[ℂ] ((faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) → ℂ) :=
  pushMapC (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (act Q.cs w)

/-- `w S`: `S` first, then `w`. -/
noncomputable def wS (Q : CoxFactor) (w : Q.G) :
    ((faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) → ℂ) →ₗ[ℂ] ((faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) → ℂ) :=
  wAct Q w * pushMapC (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (Sx Q.chi)

/-- `w S` maps `U` into `U`, for every factor of rank at least 2 and every `w`. -/
def Preserve : Prop :=
  ∀ Q : CoxFactor, 2 ≤ Fintype.card Q.B → ∀ w : Q.G, ∀ x ∈ Uall Q, wS Q w x ∈ Uall Q

/-- The printed Proposition 5.7 (One vanishing trace) over `ℂ`: -/
def VANISH : Prop :=
  ∀ Q : CoxFactor, 2 ≤ Fintype.card Q.B → ∀ w : Q.G, ∀ hU : ∀ x ∈ Uall Q, wS Q w x ∈ Uall Q,
    (SG3N.NF Q Refl.S w = SG3N.NF Q Refl.SR w ↔ LinearMap.trace ℂ (Uall Q) ((wS Q w).restrict hU) = 0)

/-- **Proposition 5.7 of the earlier paper on parabolic geometry and homology, One vanishing trace, over `ℂ`.** -/
def UNIT_P7P57C : Prop := Preserve ∧ VANISH

end P7P59COMP.P57C

namespace P7P59COMP

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

def PART3 : Prop :=
  ∀ Q : CoxFactor, 2 ≤ Fintype.card Q.B →
    ((∀ w : Q.G, SG3N.NF Q Refl.S w = SG3N.NF Q Refl.SR w) ↔
      ∃ e : P7P59.Uplus Q ≃ₗ[ℂ] P7P59.Uminus Q, ∀ (w : Q.G) (x : P7P59.Uplus Q) (hx : P7P59.wAct Q w x ∈ P7P59.Uplus Q),
        P7P59.wAct Q w (e x : (faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) → ℂ) =
          (e ⟨P7P59.wAct Q w x, hx⟩ : (faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) → ℂ))

def UNIT_P7P59COMP : Prop := P57C.UNIT_P7P57C → PART3

end P7P59COMP

theorem P7P59COMP.unitProof_P7P59COMP : P7P59COMP.UNIT_P7P59COMP := by
  intro h
  exact (P7P59.unitProof_P7P59).2.2 (fun Q hQ w hU => h.2 Q hQ w hU)
