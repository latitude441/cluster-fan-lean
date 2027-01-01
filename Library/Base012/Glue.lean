/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base012.Basic
public import Library.Base002.Basic
public import Library.Base005.Basic
public import Library.Base006.Basic
public import Library.Base010.Basic
public import Library.Base011.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F12.Glue

open F1

attribute [local instance high] Finset.decidableDforallFinset

section Join

variable {V V' : Type*} [LinearOrder V] [LinearOrder V']

omit [LinearOrder V] [LinearOrder V'] in

theorem joinFace_eq_F2 (s : Finset V) (t : Finset V') : F12.joinFace s t = F2.joinFace s t := rfl

omit [LinearOrder V] [LinearOrder V'] in

theorem joinFace_eq_F5 (s : Finset V) (t : Finset V') : F12.joinFace s t = F5.joinFace s t := rfl

omit [LinearOrder V] [LinearOrder V'] in

theorem joinFace_eq_F10 (s : Finset V) (t : Finset V') : F12.joinFace s t = F10.joinFace s t := rfl

omit [LinearOrder V] [LinearOrder V'] in

theorem joinFace_eq_F11 (s : Finset V) (t : Finset V') : F12.joinFace s t = F11.joinFace s t := rfl

theorem join_eq_F2 (K : Finset (Finset V)) (L : Finset (Finset V')) : F12.join K L = F2.join K L := rfl

theorem join_eq_F5 (K : Finset (Finset V)) (L : Finset (Finset V')) : F12.join K L = F5.join K L := rfl

theorem join_eq_F10 (K : Finset (Finset V)) (L : Finset (Finset V')) : F12.join K L = F10.join K L := rfl

theorem join_eq_F11 (K : Finset (Finset V)) (L : Finset (Finset V')) : F12.join K L = F11.join K L := rfl

end Join

section LV

variable {V : Type*} [LinearOrder V]

theorem lowerVanishing_eq_F5 (Δ : Finset (Finset V)) : F12.LowerVanishing Δ = F5.LowerVanishing Δ := rfl

theorem lowerVanishing_eq_F10 (Δ : Finset (Finset V)) : F12.LowerVanishing Δ = F10.LowerVanishing Δ := rfl

theorem lowerVanishing_eq_F11 (Δ : Finset (Finset V)) : F12.LowerVanishing Δ = F11.LowerVanishing Δ := rfl

theorem homIso_eq_F5 {V' : Type*} [LinearOrder V'] (K : Finset (Finset V)) (L : Finset (Finset V')) :
    F12.HomIso K L = F5.HomIso K L := rfl

theorem homIso_eq_F11 {V' : Type*} [LinearOrder V'] (K : Finset (Finset V)) (L : Finset (Finset V')) :
    F12.HomIso K L = F11.HomIso K L := rfl

theorem lowerVanishing_iff (Δ : Finset (Finset V)) :
    F12.LowerVanishing Δ ↔ ∀ i : ℤ, i < dim Δ → Subsingleton (homology Δ i) := Iff.rfl

/-- `IsCM Δ` is `IsComplex Δ` and lower vanishing of the link of every face (the empty face included). -/
theorem isCM_iff_links (Δ : Finset (Finset V)) :
    IsCM Δ ↔ IsComplex Δ ∧ ∀ s ∈ Δ, F12.LowerVanishing (link Δ s) := Iff.rfl

/-- (L) unfolds to CM of the links of the nonempty faces. -/
theorem linksCM_iff (X : Finset (Finset V)) :
    F12.LinksCM X ↔ ∀ s ∈ X, s.Nonempty → IsCM (link X s) := Iff.rfl

end LV

section Incl

variable {V : Type*} [LinearOrder V]

theorem extZero_eq_F5 (A B : Finset (Finset V)) (n : ℤ) : F12.extZero A B n = F5.extZero A B n := rfl

theorem extZero_eq_F6 (A B : Finset (Finset V)) (n : ℤ) : F12.extZero A B n = F6.extZero A B n := rfl

theorem extZero_eq_F10 (A B : Finset (Finset V)) (n : ℤ) : F12.extZero A B n = F10.extZero A B n := rfl

theorem inclHom_eq_F5 (A B : Finset (Finset V)) (n : ℤ) : F12.inclHom A B n = F5.inclHom A B n := rfl

theorem inclHom_eq_F6 (A B : Finset (Finset V)) (n : ℤ) : F12.inclHom A B n = F6.inclHom A B n := rfl

theorem inclHom_eq_F10 (A B : Finset (Finset V)) (n : ℤ) : F12.inclHom A B n = F10.inclHom A B n := rfl

theorem capSum_eq_F5 [Fintype V] (Δ : Finset (Finset V)) (C : Finset V) (n : ℤ) :
    F12.capSum Δ C n = F5.capSum Δ C n := rfl

theorem capSum_eq_F10 [Fintype V] (Δ : Finset (Finset V)) (C : Finset V) (n : ℤ) :
    F12.capSum Δ C n = F10.capSum Δ C n := rfl

end Incl

section Iso

variable {V : Type*} [LinearOrder V]

theorem verts_eq_F11 (X : Finset (Finset V)) : F12.verts X = F11.verts X := rfl

theorem simpIso_eq_F11 {W : Type*} [LinearOrder W] (X : Finset (Finset V)) (Y : Finset (Finset W)) :
    F12.SimpIso X Y = F11.SimpIso X Y := rfl

theorem isSimpIsoMap_eq_F11 {W : Type*} [LinearOrder W] (X : Finset (Finset V)) (Y : Finset (Finset W))
    (e : F12.verts X ≃ F12.verts Y) : F12.IsSimpIsoMap X Y e = F11.IsSimpIsoMap X Y e := rfl

end Iso

section Comp

variable {V : Type*} [LinearOrder V]

theorem compVerts_eq_F10 (Δ : Finset (Finset V)) (c : V) : F12.compVerts Δ c = F10.compVerts Δ c := rfl

theorem component_eq_F10 (Δ : Finset (Finset V)) (c : V) : F12.component Δ c = F10.component Δ c := rfl

/-- `IsConnected Δ` unfolds to: the component of every vertex is `Δ`. -/
theorem isConnected_iff (Δ : Finset (Finset V)) :
    F12.IsConnected Δ ↔ ∀ c : V, ({c} : Finset V) ∈ Δ → F12.component Δ c = Δ := Iff.rfl

end Comp

end F12.Glue
