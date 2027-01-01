/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base061.Basic
public import Library.Base053.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F65

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- (a)) and a vertex map `Φ :  At an atom with `|a| = rank P_i`, `P_j` has rank
0 and both sides are `{∅}`. -/
def OneAtomR : Prop :=
  ∀ (Wc : CoxFactor) (i : AIdxW Wc.cs Wc.chi) (a : Finset (PVtx i.pres)), a ∈ atoms (cpfP i.pres) i.T →
    ∃ (j : AIdxW Wc.cs Wc.chi) (Φ : PVtx j.pres → PVtx i.pres),
      rankP j.pres + a.card = rankP i.pres ∧
        Set.BijOn Φ ↑(verts (cpfP j.pres)) ↑(verts (link (cpfP i.pres) a)) ∧
        (∀ t ⊆ verts (cpfP j.pres), t ∈ cpfP j.pres ↔ t.image Φ ∈ link (cpfP i.pres) a) ∧
        ∀ u ∈ verts (cpfP j.pres), Φ (j.T u) = i.T (Φ u)

end F65
