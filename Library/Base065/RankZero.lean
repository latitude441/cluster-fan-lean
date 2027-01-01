/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base065.Basic
public import Library.Base065.PVtxApi
public import Library.Base065.LinkRev
public import Library.Base018.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F65

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace RankZero

/--  Proof to port:
every clause vacuous; `Fin 0` has no element. -/
theorem isV0Adm_of_r_eq_zero {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres)
    (h0 : pres.r = 0) (T : PVtx pres → PVtx pres) : IsV0Adm cs χ σ pres T := by
  haveI : IsEmpty (PVtx pres) := PVtxApi.isEmpty_pvtx_of_r_eq_zero pres h0
  have hv : ∀ v : PVtx pres, False := fun v => isEmptyElim v
  have hj : ∀ j : Fin pres.r, False := fun j => by
    have := j.2
    omega
  refine ⟨hP, ⟨?_, ?_⟩, 1, 1, fun j => (hj j).elim, ?_, ⟨Subgroup.one_mem _, ?_⟩, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro v
      exact (hv v).elim
    · intro v
      exact (hv v).elim
    · intro v
      exact (hv v).elim
  · intro s _
    have hs : s = ∅ := Finset.eq_empty_of_forall_notMem fun v _ => hv v
    subst hs
    rw [Finset.image_empty]
  · intro v
    exact (hv v).elim
  · intro _ _ _ v
    exact (hv v).elim
  · intro v
    exact (hv v).elim
  · intro j
    exact (hj j).elim
  · intro j
    exact (hj j).elim

/--  Proof to port: -/
theorem oneAtomR_of_card_eq : ∀ (Wc : CoxFactor) (i : AIdxW Wc.cs Wc.chi) (a : Finset (PVtx i.pres)),
    a ∈ atoms (cpfP i.pres) i.T → a.card = rankP i.pres →
    ∃ (j : AIdxW Wc.cs Wc.chi) (Φ : PVtx j.pres → PVtx i.pres),
      rankP j.pres + a.card = rankP i.pres ∧
        Set.BijOn Φ ↑(verts (cpfP j.pres)) ↑(verts (link (cpfP i.pres) a)) ∧
        (∀ t ⊆ verts (cpfP j.pres), t ∈ cpfP j.pres ↔ t.image Φ ∈ link (cpfP i.pres) a) ∧
        ∀ u ∈ verts (cpfP j.pres), Φ (j.T u) = i.T (Φ u) := by
  intro Wc i a ha hcard
  obtain ⟨σ', pres', Φ, -, hσ', hP', hrk, hbij, hface, -, -⟩ := LinkRev.link_closure_rev Wc i a ha
  have h0 : rankP pres' = 0 := by omega
  have hE : IsEmpty (PVtx pres') := PVtxApi.isEmpty_pvtx_of_rankP_eq_zero pres' h0
  have hr0 : pres'.r = 0 := PVtxApi.r_eq_zero_of_isEmpty pres' hE
  refine ⟨⟨σ', hσ', pres', id, isV0Adm_of_r_eq_zero Wc.cs Wc.chi σ' pres' hP' hr0 id⟩, Φ, hrk, hbij, hface, ?_⟩
  intro u _
  exact (hE.false u).elim

end RankZero

end F65
