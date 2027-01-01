/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base043.Basic
public import Library.Base001.Sphere
public import Library.Base016.Main
public import Library.Base018.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F43

namespace Shared

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

def amap {V V' : Type*} [LinearOrder V'] (Ψ : V → V') (A : AtomOf V) : AtomOf V' :=
  ⟨A.val.image Ψ⟩

/-- the vertices of the atom `Ψ(A)`. -/
theorem amap_val {V V' : Type*} [LinearOrder V'] (Ψ : V → V') (A : AtomOf V) :
    (amap Ψ A).val = A.val.image Ψ :=
  rfl

/-- two atom vertices are equal iff their vertex sets are. -/
theorem atomOf_eq_iff {V : Type*} {A B : AtomOf V} : A = B ↔ A.val = B.val := by
  cases A
  cases B
  simp

/-- a vertex map `f` that maps `verts X` bijectively onto `verts Y` and with
`t ∈ X ↔ f(t) ∈ Y` for every set `t` of vertices of `X` is a simplicial isomorphism of the complexes `X`, `Y`. -/
theorem simpIso_of_vmap {V V' : Type*} [LinearOrder V] [LinearOrder V'] (X : Finset (Finset V))
    (Y : Finset (Finset V')) (hX : IsComplex X) (hY : IsComplex Y) (f : V → V')
    (hbij : Set.BijOn f ↑(verts X) ↑(verts Y)) (hface : ∀ t ⊆ verts X, t ∈ X ↔ t.image f ∈ Y) :
    SimpIso X Y := by
  refine F18.JoinApi.simpIso_of_bijOn X Y (F18.JoinApi.face_subset_verts X hX)
    (F18.JoinApi.face_subset_verts Y hY) f (fun v hv => hbij.mapsTo hv)
    (fun v hv v' hv' h => hbij.injOn hv hv' h) (fun w hw => ?_) hface
  obtain ⟨v, hv, hvw⟩ := hbij.surjOn hw
  exact ⟨v, hv, hvw⟩

end Exports

end Shared

end F43
