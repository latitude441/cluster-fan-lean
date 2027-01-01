/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base043.Basic
public import Library.Base043.LinkOrbit
public import Library.Base018.JoinApi
public import Library.Base018.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F43

namespace Member

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

/-- the link of a vertex `{A}`
(an atom `a = A.val`) of `K(P, T) = memberK pres T` is the orbit complex of `lk_{CPF(P)}(a)` under the same `T`. -/
theorem link_memberK_atom {B W : Type} [Group W] (pres : ParaPres B W) (T : PVtx pres → PVtx pres)
    (A : AtomOf (PVtx pres)) (hA : A ∈ verts (memberK pres T)) :
    link (memberK pres T) {A} = orbitC (link (cpfP pres) A.val) T := by
  have hA' : ({A} : Finset (AtomOf (PVtx pres))) ∈ orbitC (cpfP pres) T :=
    (F18.JoinApi.mem_verts_iff (memberK pres T) A).1 hA
  have h := LinkOrbit.link_orbitC (cpfP pres) T (F18.cpfP_isComplex pres) {A} hA'
  rw [Finset.singleton_biUnion] at h
  exact h

/-- a vertex of a member is an atom of `(CPF(P), T)`. -/
theorem atom_of_mem_verts_memberK {B W : Type} [Group W] (pres : ParaPres B W) (T : PVtx pres → PVtx pres)
    (A : AtomOf (PVtx pres)) (hA : A ∈ verts (memberK pres T)) : A.val ∈ atoms (cpfP pres) T := by
  rw [F18.verts_memberK] at hA
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hA
  exact ha

end Exports

end Member

end F43
