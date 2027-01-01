/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P6thmb
public import Library.Steps.P7p59
public import Library.Steps.P7c511w

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7C511

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The corollary on the two modules (the earlier paper on parabolic geometry and homology). For every finite irreducible bicoloured Coxeter system of rank at least 2, the action of `W`
on the top chains restricts to representations `ρp` on `U^+` and `ρm` on `U^-`, and the two modules over the group algebra
`ℂW` are isomorphic. -/
def UNIT_P7C511 : Prop :=
  ∀ Q : CoxFactor, 2 ≤ Fintype.card Q.B →
    ∃ (ρp : Representation ℂ Q.G (P7P59.Uplus Q)) (ρm : Representation ℂ Q.G (P7P59.Uminus Q)),
      (∀ (w : Q.G) (x : P7P59.Uplus Q),
        (ρp w x : (faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) → ℂ) = P7P59.wAct Q w x) ∧
      (∀ (w : Q.G) (x : P7P59.Uminus Q),
        (ρm w x : (faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) → ℂ) = P7P59.wAct Q w x) ∧
      Nonempty (ρp.asModule ≃ₗ[MonoidAlgebra ℂ Q.G] ρm.asModule)

end P7C511

namespace HXP7C511Aux

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open private wAct_one wAct_mul from Library.Steps.P7p59

/-- The action of `W` on a stable subspace of the top chains. -/
noncomputable def actionOn (Q : CoxFactor)
    (P : Submodule ℂ ((faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) → ℂ))
    (hP : ∀ w : Q.G, ∀ z ∈ P, P7P59.wAct Q w z ∈ P) : Representation ℂ Q.G P where
  toFun w := (P7P59.wAct Q w).restrict (hP w)
  map_one' := LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun (wAct_one Q) x.1)
  map_mul' u v := LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun (wAct_mul Q u v) x.1)

/-- A linear equivalence that commutes with two representations is an isomorphism of modules over the group algebra. -/
noncomputable def groupAlgebraEquiv {G A B : Type} [Group G] [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (ρ : Representation ℂ G A) (σ : Representation ℂ G B) (e : A ≃ₗ[ℂ] B) (h : ∀ g x, e (ρ g x) = σ g (e x)) :
    ρ.asModule ≃ₗ[MonoidAlgebra ℂ G] σ.asModule :=
  have key : ∀ (r : MonoidAlgebra ℂ G) (x : A), e (ρ.asAlgebraHom r x) = σ.asAlgebraHom r (e x) := by
    intro r x
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
    | single g a => simp only [Representation.asAlgebraHom_single, LinearMap.smul_apply, map_smul, h]
  { e.toAddEquiv with map_smul' := fun r x => key r x }

/-- The corollary for one system. -/
theorem modules_iso (Q : CoxFactor) (hn : 2 ≤ Fintype.card Q.B) :
    ∃ (ρp : Representation ℂ Q.G (P7P59.Uplus Q)) (ρm : Representation ℂ Q.G (P7P59.Uminus Q)),
      (∀ (w : Q.G) (x : P7P59.Uplus Q),
        (ρp w x : (faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) → ℂ) = P7P59.wAct Q w x) ∧
      (∀ (w : Q.G) (x : P7P59.Uminus Q),
        (ρm w x : (faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) → ℂ) = P7P59.wAct Q w x) ∧
      Nonempty (ρp.asModule ≃ₗ[MonoidAlgebra ℂ Q.G] ρm.asModule) := by
  obtain ⟨⟨hp, hm⟩, _⟩ := P7P59.unitProof_P7P59.1 Q hn
  obtain ⟨e, he⟩ := P7C511W.unitProof_P7C511W Q hn (fun w => (P6THMB.unitProof_P6THMB Q w).2.2)
  exact ⟨actionOn Q _ hp, actionOn Q _ hm, fun _ _ => rfl, fun _ _ => rfl,
    ⟨groupAlgebraEquiv _ _ e (fun w x => Subtype.ext (he w x (hp w x x.2)).symm)⟩⟩

end HXP7C511Aux

theorem P7C511.unitProof_P7C511 : P7C511.UNIT_P7C511 := HXP7C511Aux.modules_iso
