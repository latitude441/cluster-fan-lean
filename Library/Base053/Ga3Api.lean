/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base053.Basic
public import Library.Base053.Shared

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F53

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace Ga3Api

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
  have hG := Shared.rhoHat_isSimpAut (pres := pres) hρ
  refine ⟨hP, Shared.isSimpAut_conj (cpfP pres) (Shared.rhoHat ρ) T T'' hG hT hT'', π, n, g2, ?_, ⟨hn, ?_⟩, ?_,
    hSQ, ?_⟩
  · intro v hv
    obtain ⟨x, hx, rfl⟩ := (Shared.rhoHat_bijOn hρ).surjOn hv
    have e1 : T'' (Shared.rhoHat ρ x) = Shared.rhoHat ρ (T x) := hT'' x hx
    rw [e1]
    exact hA0 x hx
  · intro g g' hgg v hv
    obtain ⟨x, hx, rfl⟩ := (Shared.rhoHat_bijOn hρ).surjOn hv
    have e1 : T'' (Shared.rhoHat ρ x) = Shared.rhoHat ρ (T x) := hT'' x hx
    have e2 : T'' (Shared.rhoHat ρ (pact pres g x)) = Shared.rhoHat ρ (T (pact pres g x)) :=
      hT'' _ (Shared.pact_mem_verts pres g hx)
    rw [← Shared.rhoHat_pact hρc g hx, e2, hA1 g g' hgg x hx, e1,
      Shared.rhoHat_pact hρc g' (hT.1.mapsTo hx)]
  · intro v hv
    obtain ⟨x, hx, rfl⟩ := (Shared.rhoHat_bijOn hρ).surjOn hv
    have e1 : T'' (Shared.rhoHat ρ x) = Shared.rhoHat ρ (T x) := hT'' x hx
    have e3 : T'' (Shared.rhoHat ρ (T x)) = Shared.rhoHat ρ (T (T x)) := hT'' _ (hT.1.mapsTo hx)
    rw [e1, e3, hA2 x hx, Shared.rhoHat_pact hρc g2 hx]
  · intro j hj
    obtain ⟨L, F, u, δ, hL, hδ, hδδ, hm, hpiece⟩ := hform j hj
    refine ⟨F, u, δ, (pres.iota j u)⁻¹ * n, hδ, hδδ, ?_, hm, ?_⟩
    · exact mul_mem (Subgroup.le_normalizer (inv_mem (Shared.iota_mem_stabF cs χ σ pres hP j u))) hn
    · intro v hv
      obtain ⟨w, hw, rfl⟩ := (hρ j).1.surjOn hv
      have hx : toLex (⟨j, w⟩ : Σ k, CPFVtx (pres.Q k).B) ∈ verts (cpfP pres) :=
        (Shared.mem_verts_cpfP pres j w).2 hw
      have e0 : T'' (toLex (⟨j, ρ j w⟩ : Σ k, CPFVtx (pres.Q k).B)) =
          Shared.rhoHat ρ (T (toLex (⟨j, w⟩ : Σ k, CPFVtx (pres.Q k).B))) := hT'' _ hx
      rw [e0, hL w hw]
      show toLex (⟨j, ρ j (L w)⟩ : Σ k, CPFVtx (pres.Q k).B) =
        toLex (⟨j, pieceT (pres.Q j) F u δ (ρ j w)⟩ : Σ k, CPFVtx (pres.Q k).B)
      rw [hpiece w hw]

end Ga3Api

end F53
