/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base043.Basic
public import Library.Base016.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F43

namespace Atom

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

variable {V : Type*} [LinearOrder V]

/-- two distinct atoms of a
complex under any vertex map are disjoint. -/
theorem atoms_disjoint (Y : Finset (Finset V)) (T : V → V) (hY : IsComplex Y) {a b : Finset V}
    (ha : a ∈ atoms Y T) (hb : b ∈ atoms Y T) (hab : a ≠ b) : Disjoint a b := by
  rw [Finset.disjoint_left]
  intro v hva hvb
  exact hab (F16.OrbitApi.atom_eq_of_mem hY ha hb hva hvb)

/-- the number of vertices
of the union of a face `s` of `O_T(Y)` is the sum of the sizes of its atoms. -/
theorem card_biUnion_orbitC (Y : Finset (Finset V)) (T : V → V) (hY : IsComplex Y) (s : Finset (AtomOf V))
    (hs : s ∈ orbitC Y T) : (s.biUnion AtomOf.val).card = ∑ A ∈ s, A.val.card := by
  have hsub := (F16.OrbitApi.mem_orbitC_iff.1 hs).1
  apply Finset.card_biUnion
  intro A hA B hB hAB
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 (hsub (Finset.mem_coe.1 hA))
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 (hsub (Finset.mem_coe.1 hB))
  have hab : a ≠ b := fun h => hAB (by rw [h])
  show Disjoint a b
  exact atoms_disjoint Y T hY ha hb hab

end Exports

end Atom

end F43
