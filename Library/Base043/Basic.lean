/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base018.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F43

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

def OneAtom : Prop :=
  ∀ (Wc : CoxFactor) (i : AIdxW Wc.cs Wc.chi) (a : Finset (PVtx i.pres)), a ∈ atoms (cpfP i.pres) i.T →
    ∃ (j : AIdxW Wc.cs Wc.chi) (Ψ : PVtx i.pres → PVtx j.pres),
      rankP j.pres + a.card = rankP i.pres ∧
        Set.BijOn Ψ ↑(verts (link (cpfP i.pres) a)) ↑(verts (cpfP j.pres)) ∧
        (∀ t ⊆ verts (link (cpfP i.pres) a), t ∈ link (cpfP i.pres) a ↔ t.image Ψ ∈ cpfP j.pres) ∧
        ∀ v ∈ verts (link (cpfP i.pres) a), Ψ (i.T v) = j.T (Ψ v)

end F43
