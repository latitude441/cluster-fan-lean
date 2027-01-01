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

namespace RechApi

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
  refine ⟨fun x => Shared.rhoHat ρ (Ψ x), fun x => rfl, ?_, ?_, ?_, ?_⟩
  · exact (Shared.rhoHat_bijOn hρ).comp hbij
  · intro t ht
    have himg : t.image (fun x => Shared.rhoHat ρ (Ψ x)) = (t.image Ψ).image (Shared.rhoHat ρ) :=
      (Finset.image_image (s := t) (f := Ψ) (g := Shared.rhoHat ρ)).symm
    rw [hface t ht, himg]
    refine Shared.rhoHat_face hρ (t.image Ψ) (fun x hx => ?_)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
    exact hbij.mapsTo (ht hv)
  · intro v hv
    show Shared.rhoHat ρ (Ψ (T v)) = T'' (Shared.rhoHat ρ (Ψ v))
    rw [hT v hv]
    exact (hT'' (Ψ v) (hbij.mapsTo hv)).symm
  · intro g g' hg hg' v hv
    show Shared.rhoHat ρ (Ψ (pact pres g v)) = pact pres' g' (Shared.rhoHat ρ (Ψ v))
    rw [heq g g' hg hg' v hv]
    exact Shared.rhoHat_pact hρc g' (hbij.mapsTo hv)

end RechApi

end F53
