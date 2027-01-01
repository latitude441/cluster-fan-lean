/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base001.Basic
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1LVB2

open F1

/-- the `v` with `{v}` a face of `L`. -/
abbrev Vtx {V : Type} (L : Finset (Finset V)) : Type := {v : V // {v} ∈ L}

/-- `M` is `L` read on its vertices: a set `σ` of vertices of `L` is a face of `M` if and only if it is nonempty and
its image in `V` is a face of `L`. -/
def FacesAgree {V : Type} (L : Finset (Finset V)) (M : AbstractSimplicialComplex (Vtx L)) : Prop :=
  ∀ σ : Finset (Vtx L), σ ∈ M.faces ↔ σ.Nonempty ∧ σ.map (Function.Embedding.subtype _) ∈ L

/-- the
faces of `M` are the nonempty faces of `L` (`FacesAgree`), and every nonempty face of `L` is the image of a face of `M`. -/
def B2 : Prop :=
  ∀ (V : Type) [LinearOrder V] (L : Finset (Finset V)), IsComplex L →
    ∃ M : AbstractSimplicialComplex (Vtx L), FacesAgree L M ∧
      ∀ τ ∈ L, τ.Nonempty → ∃ σ ∈ M.faces, σ.map (Function.Embedding.subtype _) = τ

def UNIT_P1LVB2 : Prop := B2

end P1LVB2

namespace HXP1LVB2Aux

end HXP1LVB2Aux

theorem P1LVB2.unitProof_P1LVB2 : P1LVB2.UNIT_P1LVB2 := by
  classical
  intro V _ L hL
  let e : P1LVB2.Vtx L ↪ V := Function.Embedding.subtype _
  let M : AbstractSimplicialComplex (P1LVB2.Vtx L) :=
    { faces := {s | s.Nonempty ∧ s.map e ∈ L}
      isRelLowerSet_faces := by
        intro s hs
        refine ⟨hs.1, ?_⟩
        intro t hts ht
        exact ⟨ht, hL.2 _ hs.2 _ (Finset.map_subset_map.mpr hts)⟩
      singleton_mem := by
        intro v
        refine ⟨Finset.singleton_nonempty v, ?_⟩
        rw [Finset.map_singleton]
        change ({v.val} : Finset V) ∈ L
        exact v.property }
  refine ⟨M, fun _ => Iff.rfl, ?_⟩
  intro t ht hne
  have vertices : ∀ x ∈ t, ({x} : Finset V) ∈ L := by
    intro x hx
    exact hL.2 t ht _ (Finset.singleton_subset_iff.mpr hx)
  let s : Finset (P1LVB2.Vtx L) := t.subtype (fun x => ({x} : Finset V) ∈ L)
  have himage : s.map e = t := Finset.subtype_map_of_mem vertices
  refine ⟨s, ?_, himage⟩
  change s.Nonempty ∧ s.map e ∈ L
  rw [← Finset.map_nonempty (f := e), himage]
  exact ⟨hne, ht⟩
