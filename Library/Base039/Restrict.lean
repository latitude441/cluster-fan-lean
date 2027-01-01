/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base039.Basic
public import Library.Base039.Shared
public import Library.Base039.AtomLink
public import Library.Base039.Disj
public import Library.Base016.OrbitApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F39

namespace Restrict

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

variable {V : Type*} [LinearOrder V]

/-- hence for every eigen datum `E` and every set of kinds `X` the
selection `K[X]` of the link is that of the orbit complex of the link (every kind is unchanged). -/
theorem link_orbitC (Y : Finset (Finset V)) (hY : IsComplex Y) (T : V → V) (σ : Finset (AtomOf V))
    (hσ : σ ∈ orbitC Y T) :
    link (orbitC Y T) σ = orbitC (link Y (σ.biUnion AtomOf.val)) T ∧
      ∀ (E : V → ℝ → Prop) (X : Set Kind),
        kindSel (link (orbitC Y T) σ) T E X = kindSel (orbitC (link Y (σ.biUnion AtomOf.val)) T) T E X := by
  have h1 : link (orbitC Y T) σ = orbitC (link Y (σ.biUnion AtomOf.val)) T := by
    obtain ⟨hσsub, -⟩ := F39.Shared.mem_orbitC.1 hσ
    -- every element of `σ` is (the vertex of) an atom of `Y`
    have hσat : ∀ b ∈ σ, b.val ∈ atoms Y T := fun b hb => F39.Shared.mem_map_emb.1 (hσsub hb)
    ext A
    rw [F39.Shared.mem_link, F39.Shared.mem_orbitC, F39.Shared.mem_orbitC, F39.Shared.mem_orbitC,
      F39.Shared.mem_link, F39.AtomLink.atoms_link Y hY T, Finset.union_biUnion]
    constructor
    · rintro ⟨⟨hAsub, hAY⟩, hdisj, ⟨-, hUY⟩⟩

      have hdisjAt : ∀ a ∈ A, Disjoint a.val (σ.biUnion AtomOf.val) := by
        intro a ha
        rw [Finset.disjoint_biUnion_right]
        intro b hb
        have hab : a ≠ b := fun h => Finset.disjoint_left.1 hdisj ha (by rw [h]; exact hb)
        have hab' : a.val ≠ b.val := fun h => hab (congrArg F16.AtomOf.mk h)
        exact F39.Disj.atoms_disjoint Y hY T a.val b.val (F39.Shared.mem_map_emb.1 (hAsub ha)) (hσat b hb) hab'
      refine ⟨?_, hAY, ?_, hUY⟩
      · intro a ha
        rw [F39.Shared.mem_map_emb, Finset.mem_filter]
        refine ⟨F39.Shared.mem_map_emb.1 (hAsub ha), hdisjAt a ha, ?_⟩
        exact hY.2 _ hUY _
          (Finset.union_subset_union (Finset.subset_biUnion_of_mem AtomOf.val ha) (Finset.Subset.refl _))
      · rw [Finset.disjoint_biUnion_left]
        exact hdisjAt
    · rintro ⟨hAsub, hAY, hAdisj, hUY⟩
      have hAsub' : A ⊆ (atoms Y T).map (AtomOf.emb V) := by
        intro a ha
        have h := hAsub ha
        rw [F39.Shared.mem_map_emb, Finset.mem_filter] at h
        exact F39.Shared.mem_map_emb.2 h.1
      refine ⟨⟨hAsub', hAY⟩, ?_, ⟨Finset.union_subset hAsub' hσsub, hUY⟩⟩
      rw [Finset.disjoint_left]
      intro a ha haσ
      obtain ⟨-, ⟨v, hv⟩, -⟩ := F39.Shared.mem_atoms.1 (F39.Shared.mem_map_emb.1 (hAsub' ha))
      exact Finset.disjoint_left.1 ((Finset.disjoint_biUnion_left _ _ _).1 hAdisj a ha) hv
        (Finset.mem_biUnion.2 ⟨a, haσ, hv⟩)
  refine ⟨h1, fun E X => ?_⟩
  rw [h1]

end Exports

end Restrict

end F39
