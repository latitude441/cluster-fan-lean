/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base043.Basic
public import Library.Base001.Sphere

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F43

namespace LinkLink

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

variable {V : Type*} [LinearOrder V]

/-- for a complex `K` and disjoint `s`,
`t`: `lk_{lk_K(s)}(t) = lk_K(s ∪ t)`. -/
theorem link_link (K : Finset (Finset V)) (hK : IsComplex K) (s t : Finset V) (hst : Disjoint s t) :
    link (link K s) t = link K (s ∪ t) := by
  have hts : Disjoint t s := hst.symm
  have e : ∀ u : Finset V, u ∪ t ∪ s = u ∪ (s ∪ t) := fun u => by
    rw [Finset.union_assoc, Finset.union_comm t s]
  ext u
  simp only [F1.Sphere.mem_link]
  constructor
  · rintro ⟨⟨huK, hus, _⟩, hut, ⟨_, _, hutsK⟩⟩
    exact ⟨huK, Finset.disjoint_union_right.2 ⟨hus, hut⟩, (e u) ▸ hutsK⟩
  · rintro ⟨huK, hust, hustK⟩
    have hus : Disjoint u s := Finset.disjoint_of_subset_right Finset.subset_union_left hust
    have hut : Disjoint u t := Finset.disjoint_of_subset_right Finset.subset_union_right hust
    refine ⟨⟨huK, hus, hK.2 _ hustK _ ?_⟩, hut, ⟨hK.2 _ hustK _ ?_,
      Finset.disjoint_union_left.2 ⟨hus, hts⟩, (e u).symm ▸ hustK⟩⟩
    · exact Finset.union_subset_union (subset_refl u) Finset.subset_union_left
    · exact Finset.union_subset_union (subset_refl u) Finset.subset_union_right

end Exports

end LinkLink

end F43
