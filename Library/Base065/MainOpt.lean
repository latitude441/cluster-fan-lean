/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base065.Main
public import Library.Base065.RankZero
public import Library.Base065.Old
public import Library.Base065.Refute

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F65

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section OPT

/-- rank 0:
nothing"; with no factor every clause but `IsParaPres` is about vertices of `CPF(P) = {∅}` or factors `j : Fin 0`:
a presentation with no factor and any vertex map is v0-admissible as soon as it presents `Stab_W(σ)`.  No named hypothesis. -/
theorem isV0Adm_of_r_eq_zero {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres)
    (h0 : pres.r = 0) (T : PVtx pres → PVtx pres) : IsV0Adm cs χ σ pres T := by
  exact RankZero.isV0Adm_of_r_eq_zero cs χ σ pres hP h0 T

/-- for every index `i` and every atom `a` with `|a| = rank P_i`, the
clauses of `OneAtomR` hold (with `j` of rank 0).  No named hypothesis. -/
theorem oneAtomR_of_card_eq : ∀ (Wc : CoxFactor) (i : AIdxW Wc.cs Wc.chi) (a : Finset (PVtx i.pres)),
    a ∈ atoms (cpfP i.pres) i.T → a.card = rankP i.pres →
    ∃ (j : AIdxW Wc.cs Wc.chi) (Φ : PVtx j.pres → PVtx i.pres),
      rankP j.pres + a.card = rankP i.pres ∧
        Set.BijOn Φ ↑(verts (cpfP j.pres)) ↑(verts (link (cpfP i.pres) a)) ∧
        (∀ t ⊆ verts (cpfP j.pres), t ∈ cpfP j.pres ↔ t.image Φ ∈ link (cpfP i.pres) a) ∧
        ∀ u ∈ verts (cpfP j.pres), Φ (j.T u) = i.T (Φ u) := by
  exact RankZero.oneAtomR_of_card_eq

/--
Named hypothesis: `hOne` (as `pj_of_oneAtomR`). -/
theorem oneAtom_of_oneAtomR_of_card_lt (hOne : OneAtomR) :
    ∀ (Wc : CoxFactor) (i : AIdxW Wc.cs Wc.chi) (a : Finset (PVtx i.pres)), a ∈ atoms (cpfP i.pres) i.T →
      a.card < rankP i.pres →
      ∃ (j : AIdxW Wc.cs Wc.chi) (Ψ : PVtx i.pres → PVtx j.pres),
        rankP j.pres + a.card = rankP i.pres ∧
          Set.BijOn Ψ ↑(verts (link (cpfP i.pres) a)) ↑(verts (cpfP j.pres)) ∧
          (∀ t ⊆ verts (link (cpfP i.pres) a), t ∈ link (cpfP i.pres) a ↔ t.image Ψ ∈ cpfP j.pres) ∧
          ∀ v ∈ verts (link (cpfP i.pres) a), Ψ (i.T v) = j.T (Ψ v) := by
  exact Old.oneAtom_of_oneAtomR_of_card_lt hOne

/--  No named hypothesis. -/
theorem oneAtom_false : ¬ F43.OneAtom := by
  exact Refute.oneAtom_false

/--  No named
hypothesis. -/
theorem oneAtomEq_false : ¬ F53.OneAtomEq := by
  exact Refute.oneAtomEq_false

/--  No named hypothesis. -/
theorem vertex_link_false : ¬ F61.vertex_link := by
  exact Refute.vertex_link_false

/--  No named hypothesis. -/
theorem pres_link_false : ¬ F61.pres_link := by
  exact Refute.pres_link_false

/--  No named hypothesis. -/
theorem link_closure_false : ¬ F61.link_closure := by
  exact Refute.link_closure_false

end OPT

end F65
