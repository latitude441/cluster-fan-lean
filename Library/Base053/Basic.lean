/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base043.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F53

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- lk_{CPF(P)}(tau) -> CPF(P'_tau), P'_tau = y^-1
P_tau y (P_tau = Stab_P(tau)), equivariant for Ad(y^-1)", at one atom; `P_j = Set.range (pelt j.pres)`, which is `Stab_W(σ_j)` by `j.adm`'s `IsParaPres` and (ii) `Ψ (g v) = g' (Ψ v)` on the
link's vertices whenever `g ∈ Stab_{P_i}(a)` and `pelt g' = y⁻¹ (pelt g) y` (Ad(y⁻¹)). not stated. -/
def OneAtomEq : Prop :=
  ∀ (Wc : CoxFactor) (i : AIdxW Wc.cs Wc.chi) (a : Finset (PVtx i.pres)), a ∈ atoms (cpfP i.pres) i.T →
    ∃ (j : AIdxW Wc.cs Wc.chi) (Ψ : PVtx i.pres → PVtx j.pres) (y : ∀ k, (i.pres.Q k).G),
      rankP j.pres + a.card = rankP i.pres ∧
      Set.BijOn Ψ ↑(verts (link (cpfP i.pres) a)) ↑(verts (cpfP j.pres)) ∧
      (∀ t ⊆ verts (link (cpfP i.pres) a), t ∈ link (cpfP i.pres) a ↔ t.image Ψ ∈ cpfP j.pres) ∧
      (∀ v ∈ verts (link (cpfP i.pres) a), Ψ (i.T v) = j.T (Ψ v)) ∧
      (∀ w : Wc.G, w ∈ Set.range (pelt j.pres) ↔
        ∃ g, pelt i.pres g = pelt i.pres y * w * (pelt i.pres y)⁻¹ ∧ a.image (pact i.pres g) = a) ∧
      ∀ g g', a.image (pact i.pres g) = a → pelt j.pres g' = (pelt i.pres y)⁻¹ * pelt i.pres g * pelt i.pres y →
        ∀ v ∈ verts (link (cpfP i.pres) a), Ψ (pact i.pres g v) = pact j.pres g' (Ψ v)

end F53
