/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base011.Basic
public import Library.Base002.Basic
public import Library.Base004.Basic
public import Library.Base005.Basic
public import Library.Base010.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F11.Glue

open F1

attribute [local instance high] Finset.decidableDforallFinset

section Join

variable {V V' : Type*} [LinearOrder V] [LinearOrder V']

omit [LinearOrder V] [LinearOrder V'] in

theorem joinFace_eq_F2 (s : Finset V) (t : Finset V') : F11.joinFace s t = F2.joinFace s t := rfl

omit [LinearOrder V] [LinearOrder V'] in

theorem joinFace_eq_F5 (s : Finset V) (t : Finset V') : F11.joinFace s t = F5.joinFace s t := rfl

theorem join_eq_F2 (K : Finset (Finset V)) (L : Finset (Finset V')) : F11.join K L = F2.join K L := rfl

theorem join_eq_F4 (K : Finset (Finset V)) (L : Finset (Finset V')) : F11.join K L = F4.join K L := rfl

theorem join_eq_F5 (K : Finset (Finset V)) (L : Finset (Finset V')) : F11.join K L = F5.join K L := rfl

theorem join_eq_F10 (K : Finset (Finset V)) (L : Finset (Finset V')) : F11.join K L = F10.join K L := rfl

end Join

section LV

variable {V : Type*} [LinearOrder V]

theorem lowerVanishing_eq_F5 (Δ : Finset (Finset V)) : F11.LowerVanishing Δ = F5.LowerVanishing Δ := rfl

theorem lowerVanishing_eq_F10 (Δ : Finset (Finset V)) : F11.LowerVanishing Δ = F10.LowerVanishing Δ := rfl

theorem homIso_eq_F5 {V' : Type*} [LinearOrder V'] (K : Finset (Finset V)) (L : Finset (Finset V')) :
    F11.HomIso K L = F5.HomIso K L := rfl

theorem homIso_eq_F10 {V' : Type*} [LinearOrder V'] (K : Finset (Finset V)) (L : Finset (Finset V')) :
    F11.HomIso K L = F10.HomIso K L := rfl

theorem lowerVanishing_iff (Δ : Finset (Finset V)) :
    F11.LowerVanishing Δ ↔ ∀ i : ℤ, i < dim Δ → Subsingleton (homology Δ i) := Iff.rfl

/-- `IsCM Δ` is `IsComplex Δ` and lower vanishing of the link of every face (the empty face included). -/
theorem isCM_iff_links (Δ : Finset (Finset V)) :
    IsCM Δ ↔ IsComplex Δ ∧ ∀ s ∈ Δ, F11.LowerVanishing (link Δ s) := Iff.rfl

end LV

end F11.Glue
