/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P7c511
public import Library.Steps.P7p59out
public import Library.Steps.P7p57c

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7MODW

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- **Proposition 5.12 of the earlier paper on parabolic geometry and homology (The two modules)**, whole. For every finite irreducible bicoloured Coxeter system of rank at least 2,
`U` the `(-1)^(n+1)`-eigenspace of `R` on the complex top cycles and `U^±` its parts where `S = ±1`: `W` acts on `U`, `U^+` and `U^-` by the chain maps of its vertex action;
`U = U^+ ⊕ U^-`, and this is a decomposition of modules over `ℂW`; `wS` keeps `U` and `tr(wS | U) = χ_{U^+}(w) - χ_{U^-}(w)` for every `w`; -/
def UNIT_P7MODW : Prop :=
  ∀ Q : CoxFactor, 2 ≤ Fintype.card Q.B →
    ∃ (r : Representation ℂ Q.G (P7P59.Uall Q)) (rp : Representation ℂ Q.G (P7P59.Uplus Q)) (rm : Representation ℂ Q.G (P7P59.Uminus Q)),
      ((∀ (w : Q.G) (x : P7P59.Uall Q), (r w x : (faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) → ℂ) = P7P59.wAct Q w x) ∧
        (∀ (w : Q.G) (x : P7P59.Uplus Q), (rp w x : (faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) → ℂ) = P7P59.wAct Q w x) ∧
        ∀ (w : Q.G) (x : P7P59.Uminus Q), (rm w x : (faces (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) → ℂ) = P7P59.wAct Q w x) ∧
      (P7P59.Uplus Q ⊔ P7P59.Uminus Q = P7P59.Uall Q ∧ P7P59.Uplus Q ⊓ P7P59.Uminus Q = ⊥) ∧
      (∃ hS : ∀ (w : Q.G), ∀ x ∈ P7P59.Uall Q, P7P59.wS Q w x ∈ P7P59.Uall Q,
        ∀ w : Q.G, LinearMap.trace ℂ (P7P59.Uall Q) ((P7P59.wS Q w).restrict (hS w)) = rp.character w - rm.character w) ∧
      ((∀ w : Q.G, SG3N.NF Q Refl.S w = SG3N.NF Q Refl.SR w) ↔ Nonempty (rp.asModule ≃ₗ[MonoidAlgebra ℂ Q.G] rm.asModule))

end P7MODW

namespace P7MODW

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem uall_stable (Q : CoxFactor) (hn : 2 ≤ Fintype.card Q.B) : ∀ w : Q.G, ∀ x ∈ P7P59.Uall Q, P7P59.wAct Q w x ∈ P7P59.Uall Q := by
  obtain ⟨⟨h1, h2⟩, h3, -⟩ := P7P59.unitProof_P7P59.1 Q hn
  intro w x hx
  rw [← h3] at hx ⊢
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  exact Submodule.add_mem_sup (h1 w y hy) (h2 w z hz)

theorem linear_of_module {G A B : Type} [Group G] [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (r : Representation ℂ G A) (s : Representation ℂ G B) (e : r.asModule ≃ₗ[MonoidAlgebra ℂ G] s.asModule) :
    ∃ e' : A ≃ₗ[ℂ] B, ∀ g x, e' (r g x) = s g (e' x) := by
  have key : ∀ (a : MonoidAlgebra ℂ G) (x : A), s.asModuleEquiv (e (r.asModuleEquiv.symm (r.asAlgebraHom a x))) = s.asAlgebraHom a (s.asModuleEquiv (e (r.asModuleEquiv.symm x))) := by
    intro a x
    have h : r.asModuleEquiv.symm (r.asAlgebraHom a x) = a • r.asModuleEquiv.symm x := by
      apply r.asModuleEquiv.injective
      rw [Representation.asModuleEquiv_map_smul, r.asModuleEquiv.apply_symm_apply, r.asModuleEquiv.apply_symm_apply]
    rw [h, map_smul, Representation.asModuleEquiv_map_smul]
  have hc : ∀ (c : ℂ) (x : A), s.asModuleEquiv (e (r.asModuleEquiv.symm (c • x))) = c • s.asModuleEquiv (e (r.asModuleEquiv.symm x)) := by
    intro c x
    have h := key (MonoidAlgebra.single 1 c) x
    rw [Representation.asAlgebraHom_single, Representation.asAlgebraHom_single, map_one, map_one] at h
    exact h
  refine ⟨{ (r.asModuleEquiv.symm.toEquiv.trans (e.toEquiv.trans s.asModuleEquiv.toEquiv)) with
    map_add' := fun x y => ?_
    map_smul' := hc }, fun g x => ?_⟩
  · change s.asModuleEquiv (e (r.asModuleEquiv.symm (x + y))) = _
    rw [map_add, map_add, map_add]
    rfl
  · have h := key (MonoidAlgebra.of ℂ G g) x
    rw [Representation.asAlgebraHom_of, Representation.asAlgebraHom_of] at h
    exact h

theorem unitProof_P7MODW : UNIT_P7MODW := by
  intro Q hn
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := P7P59.unitProof_P7P59.1 Q hn
  have h0 := uall_stable Q hn
  have hS : ∀ (w : Q.G), ∀ x ∈ P7P59.Uall Q, P7P59.wS Q w x ∈ P7P59.Uall Q := P7P57C.unitProof_P7P57C.1 Q hn
  refine ⟨HXP7C511Aux.actionOn Q _ h0, HXP7C511Aux.actionOn Q _ h1, HXP7C511Aux.actionOn Q _ h2,
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, ⟨h3, h4⟩, ⟨hS, fun w => ?_⟩, ?_⟩
  · exact P7P59.unitProof_P7P59.2.1 Q hn w (hS w) (h1 w) (h2 w)
  · refine (P7P59OUT.unitProof_P7P59OUT Q hn).trans ⟨fun ⟨e, he⟩ => ⟨HXP7C511Aux.groupAlgebraEquiv _ _ e fun w x => ?_⟩, fun ⟨e⟩ => ?_⟩
    · exact Subtype.ext (he w x (h1 w x x.2)).symm
    · obtain ⟨e', he'⟩ := linear_of_module _ _ e
      exact ⟨e', fun w x hx => (congrArg Subtype.val (he' w x)).symm⟩

end P7MODW
