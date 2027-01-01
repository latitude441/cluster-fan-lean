/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base065.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F65

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace PVtxApi

/-- A presentation with no factor has no vertex. -/
theorem isEmpty_pvtx_of_r_eq_zero {B W : Type} [Group W] (pres : ParaPres B W) (h : pres.r = 0) :
    IsEmpty (PVtx pres) :=
  ⟨fun x => by
    have := (ofLex x).1.2
    omega⟩

/-- A presentation of rank `0` has no vertex (every factor has a nonempty index set). -/
theorem isEmpty_pvtx_of_rankP_eq_zero {B W : Type} [Group W] (pres : ParaPres B W) (h : rankP pres = 0) :
    IsEmpty (PVtx pres) := by
  refine ⟨fun x => ?_⟩
  have hne : Nonempty (pres.Q (ofLex x).1).B := (pres.Q (ofLex x).1).irr.1
  have hpos : 0 < Fintype.card (pres.Q (ofLex x).1).B := Fintype.card_pos
  have hle : Fintype.card (pres.Q (ofLex x).1).B ≤ rankP pres := by
    unfold rankP
    exact Finset.single_le_sum (f := fun j => Fintype.card (pres.Q j).B) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _)
  omega

/-- A presentation of positive rank has a vertex type that is inhabited. -/
theorem nonempty_pvtx_of_rankP_pos {B W : Type} [Group W] (pres : ParaPres B W) (h : 0 < rankP pres) :
    Nonempty (PVtx pres) := by
  have hr : 0 < pres.r := by
    by_contra h0
    have hz : rankP pres = 0 := by
      unfold rankP
      exact Finset.sum_eq_zero fun j _ => absurd j.2 (by omega)
    omega
  exact ⟨toLex (⟨⟨0, hr⟩, ⟨0, 0⟩⟩ : Σ j, CPFVtx (pres.Q j).B)⟩

/-- A presentation whose vertex type is empty has no factor. -/
theorem r_eq_zero_of_isEmpty {B W : Type} [Group W] (pres : ParaPres B W) (h : IsEmpty (PVtx pres)) :
    pres.r = 0 := by
  by_contra hr
  exact h.false (toLex (⟨⟨0, Nat.pos_of_ne_zero hr⟩, ⟨0, 0⟩⟩ : Σ j, CPFVtx (pres.Q j).B))

end PVtxApi

end F65
