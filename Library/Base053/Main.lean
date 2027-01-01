/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base053.Basic
public import Library.Base053.EqApi
public import Library.Base053.RechApi
public import Library.Base053.Ga3Api

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F53

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section CORE1

/--  No named hypothesis. -/
theorem oneAtom_of_oneAtomEq (h : OneAtomEq) : F43.OneAtom := by
  exact EqApi.oneAtom_of_oneAtomEq h

/--  No named hypothesis. -/
theorem pj_of_oneAtomEq (h : OneAtomEq) : PJ := by
  exact EqApi.pj_of_oneAtomEq h

/-- R_k commutes with Q, so Ad(y^-1)-equivariance of Psi_tau is kept"; if `Ψ` maps the vertices of `lk_{CPF(P)}(a)` bijectively onto
those of `CPF(P')` (faces iff), intertwines `T` with `T'` and is Ad(y⁻¹)-equivariant on `Stab_P(a)`, and `ρ` is a family of
simplicial automorphisms `ρ_k` of the factors `CPF(P'_k)` each commuting with the action of `P'_k` on the vertices, then
`Ψ' = ρ̂ ∘ Ψ` (`ρ̂ (k, v) = (k, ρ_k v)`) has the same four properties with `T''` in place of `T'`, for every `T''` with
`T'' ∘ ρ̂ = ρ̂ ∘ T'` on the vertices of `CPF(P')`.  No named hypothesis. -/
theorem rechoose_eq {B W : Type} [Group W] (pres pres' : ParaPres B W) (a : Finset (PVtx pres))
    (T : PVtx pres → PVtx pres) (T' T'' : PVtx pres' → PVtx pres') (Ψ : PVtx pres → PVtx pres')
    (y : ∀ k, (pres.Q k).G) (ρ : ∀ k, CPFVtx (pres'.Q k).B → CPFVtx (pres'.Q k).B)
    (hρ : ∀ k, IsSimpAut (cpf (pres'.Q k).cs (pres'.Q k).chi) (ρ k))
    (hρc : ∀ k (q : (pres'.Q k).G), ∀ v ∈ verts (cpf (pres'.Q k).cs (pres'.Q k).chi),
      ρ k (act (pres'.Q k).cs q v) = act (pres'.Q k).cs q (ρ k v))
    (hbij : Set.BijOn Ψ ↑(verts (link (cpfP pres) a)) ↑(verts (cpfP pres')))
    (hface : ∀ t ⊆ verts (link (cpfP pres) a), t ∈ link (cpfP pres) a ↔ t.image Ψ ∈ cpfP pres')
    (hT : ∀ v ∈ verts (link (cpfP pres) a), Ψ (T v) = T' (Ψ v))
    (heq : ∀ g g', a.image (pact pres g) = a → pelt pres' g' = (pelt pres y)⁻¹ * pelt pres g * pelt pres y →
      ∀ v ∈ verts (link (cpfP pres) a), Ψ (pact pres g v) = pact pres' g' (Ψ v))
    (hT'' : ∀ x ∈ verts (cpfP pres'),
      T'' (toLex (⟨(ofLex x).1, ρ (ofLex x).1 (ofLex x).2⟩ : Σ k, CPFVtx (pres'.Q k).B)) =
        toLex (⟨(ofLex (T' x)).1, ρ (ofLex (T' x)).1 (ofLex (T' x)).2⟩ : Σ k, CPFVtx (pres'.Q k).B)) :
    ∃ Ψ' : PVtx pres → PVtx pres',
      (∀ x, Ψ' x = toLex (⟨(ofLex (Ψ x)).1, ρ (ofLex (Ψ x)).1 (ofLex (Ψ x)).2⟩ : Σ k, CPFVtx (pres'.Q k).B)) ∧
      Set.BijOn Ψ' ↑(verts (link (cpfP pres) a)) ↑(verts (cpfP pres')) ∧
      (∀ t ⊆ verts (link (cpfP pres) a), t ∈ link (cpfP pres) a ↔ t.image Ψ' ∈ cpfP pres') ∧
      (∀ v ∈ verts (link (cpfP pres) a), Ψ' (T v) = T'' (Ψ' v)) ∧
      ∀ g g', a.image (pact pres g) = a → pelt pres' g' = (pelt pres y)⁻¹ * pelt pres g * pelt pres y →
        ∀ v ∈ verts (link (cpfP pres) a), Ψ' (pact pres g v) = pact pres' g' (Ψ' v) := by
  exact RechApi.rechoose_eq pres pres' a T T' T'' Ψ y ρ hρ hρc hbij hface hT heq hT''

end CORE1

section CORE2

/-- rank 1: rank >= 2: counts:  Then `(pres, T'')` is v0-admissible:  No
named hypothesis. -/
theorem a3_rechoose {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (pres : ParaPres B W)
    (hP : IsParaPres cs χ σ pres) (T T'' : PVtx pres → PVtx pres) (hT : IsSimpAut (cpfP pres) T)
    (π : Equiv.Perm (Fin pres.r)) (n : W) (g2 : ∀ j, (pres.Q j).G)
    (hA0 : ∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1)
    (hn : n ∈ Subgroup.normalizer (stabF cs σ : Set W))
    (hA1 : ∀ g g' : ∀ j, (pres.Q j).G, pelt pres g' = n * pelt pres g * n⁻¹ →
      ∀ v ∈ verts (cpfP pres), T (pact pres g v) = pact pres g' (T v))
    (hA2 : ∀ v ∈ verts (cpfP pres), T (T v) = pact pres g2 v)
    (hSQ : ∀ j, π j = j → ∀ i,
      F16.CoxeterSystem.geometricRepresentation cs (pres.iota j (g2 j))
          (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))) =
        F16.CoxeterSystem.geometricRepresentation cs (n * n)
          (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))))
    (ρ : ∀ j, CPFVtx (pres.Q j).B → CPFVtx (pres.Q j).B)
    (hρ : ∀ j, IsSimpAut (cpf (pres.Q j).cs (pres.Q j).chi) (ρ j))
    (hρc : ∀ j (q : (pres.Q j).G), ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
      ρ j (act (pres.Q j).cs q v) = act (pres.Q j).cs q (ρ j v))
    (hT'' : ∀ x ∈ verts (cpfP pres),
      T'' (toLex (⟨(ofLex x).1, ρ (ofLex x).1 (ofLex x).2⟩ : Σ j, CPFVtx (pres.Q j).B)) =
        toLex (⟨(ofLex (T x)).1, ρ (ofLex (T x)).1 (ofLex (T x)).2⟩ : Σ j, CPFVtx (pres.Q j).B))
    (hform : ∀ j, π j = j → ∃ (L : CPFVtx (pres.Q j).B → CPFVtx (pres.Q j).B) (F : Option F16.Refl)
        (u : (pres.Q j).G) (δ : Equiv.Perm (pres.Q j).B),
      (∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), T (toLex ⟨j, v⟩) = toLex ⟨j, L v⟩) ∧
      IsColDiag (pres.Q j) δ ∧ δ * δ = 1 ∧
      (∀ i, ((pres.iota j u)⁻¹ * n) * pres.iota j ((pres.Q j).cs.simple i) * ((pres.iota j u)⁻¹ * n)⁻¹ =
        pres.iota j ((pres.Q j).cs.simple (δ i))) ∧
      ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), ρ j (L v) = pieceT (pres.Q j) F u δ (ρ j v)) :
    IsV0Adm cs χ σ pres T'' := by
  exact Ga3Api.a3_rechoose cs χ σ pres hP T T'' hT π n g2 hA0 hn hA1 hA2 hSQ ρ hρ hρc hT'' hform

end CORE2

end F53
