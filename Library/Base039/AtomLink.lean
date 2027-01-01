/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base039.Basic
public import Library.Base039.Shared

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F39

namespace AtomLink

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

variable {V : Type*} [LinearOrder V]

/-- are unchanged": for a complex `Y`, every `T` and every `τ`, the atoms of `lk_Y(τ)` under `T` are the
atoms of `Y` disjoint from `τ` whose union with `τ` is a face of `Y`. -/
theorem atoms_link (Y : Finset (Finset V)) (hY : IsComplex Y) (T : V → V) (τ : Finset V) :
    atoms (link Y τ) T = (atoms Y T).filter fun α => Disjoint α τ ∧ α ∪ τ ∈ Y := by
  ext α
  rw [Finset.mem_filter, F39.Shared.mem_atoms, F39.Shared.mem_atoms, F39.Shared.mem_link]
  constructor
  · rintro ⟨⟨hαY, hdisj, hu⟩, hne, himg, hmin⟩
    refine ⟨⟨hαY, hne, himg, fun t ht hts htne htimg => ?_⟩, hdisj, hu⟩
    refine hmin t ?_ hts htne htimg
    rw [F39.Shared.mem_link]
    exact ⟨ht, Finset.disjoint_of_subset_left hts hdisj,
      hY.2 _ hu _ (Finset.union_subset_union hts (Finset.Subset.refl τ))⟩
  · rintro ⟨⟨hαY, hne, himg, hmin⟩, hdisj, hu⟩
    refine ⟨⟨hαY, hdisj, hu⟩, hne, himg, fun t ht hts htne htimg => ?_⟩
    exact hmin t (F39.Shared.link_subset Y τ ht) hts htne htimg

end Exports

end AtomLink

end F39
