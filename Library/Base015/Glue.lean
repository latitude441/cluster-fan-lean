/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base015.Basic
public import Library.Base005.Basic
public import Library.Base006.Basic
public import Library.Base007.Basic
public import Library.Base010.Basic
public import Library.Base012.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F15.Glue

open F1

attribute [local instance high] Finset.decidableDforallFinset

section F6

variable {V : Type*} [LinearOrder V]

theorem stage_eq_F6 (Δ : Finset (Finset V)) (C : Finset V) (p : ℕ) :
    F15.stage Δ C p = F6.stage Δ C p := rfl

theorem capFaces_eq_F6 (Δ : Finset (Finset V)) (C : Finset V) (p : ℕ) :
    F15.capFaces Δ C p = F6.capFaces Δ C p := rfl

theorem capLink_eq_F6 (Δ : Finset (Finset V)) (C τ : Finset V) :
    F15.capLink Δ C τ = F6.capLink Δ C τ := rfl

theorem extZero_eq_F6 (A B : Finset (Finset V)) (n : ℤ) : F15.extZero A B n = F6.extZero A B n := rfl

theorem inclHom_eq_F6 (A B : Finset (Finset V)) (n : ℤ) : F15.inclHom A B n = F6.inclHom A B n := rfl

theorem relChains_eq_F6 (B A : Finset (Finset V)) (n : ℤ) :
    F15.relChains B A n = F6.relChains B A n := rfl

theorem relBd_eq_F6 (B A : Finset (Finset V)) (m n : ℤ) : F15.relBd B A m n = F6.relBd B A m n := rfl

theorem relHomology_eq_F6 (B A : Finset (Finset V)) (n : ℤ) :
    F15.relHomology B A n = F6.relHomology B A n := rfl

theorem relProj_eq_F6 (B A : Finset (Finset V)) (n : ℤ) : F15.relProj B A n = F6.relProj B A n := rfl

/-- the codomains are the two `relHomology` constants. -/
theorem relProjHom_heq_F6 (B A : Finset (Finset V)) (n : ℤ) :
    HEq (F15.relProjHom B A n) (F6.relProjHom B A n) := HEq.rfl

theorem connChain_eq_F6 (B A : Finset (Finset V)) (m n : ℤ) :
    F15.connChain B A m n = F6.connChain B A m n := rfl

/-- the domains are the two `relHomology` constants. -/
theorem connHom_heq_F6 (B A : Finset (Finset V)) (m n : ℤ) :
    HEq (F15.connHom B A m n) (F6.connHom B A m n) := HEq.rfl

end F6

section F5F7

variable {V : Type*} [LinearOrder V]

theorem extZero_eq_F5 (A B : Finset (Finset V)) (n : ℤ) : F15.extZero A B n = F5.extZero A B n := rfl

theorem inclHom_eq_F5 (A B : Finset (Finset V)) (n : ℤ) : F15.inclHom A B n = F5.inclHom A B n := rfl

theorem lowerVanishing_eq_F5 (Δ : Finset (Finset V)) : F15.LowerVanishing Δ = F5.LowerVanishing Δ := rfl

theorem homIso_eq_F5 {V' : Type*} [LinearOrder V'] (K : Finset (Finset V)) (L : Finset (Finset V')) :
    F15.HomIso K L = F5.HomIso K L := rfl

theorem skeletonConnected_eq_F7 (Δ : Finset (Finset V)) :
    F15.SkeletonConnected Δ = F7.SkeletonConnected Δ := rfl

end F5F7

section F10F12

variable {V : Type*} [LinearOrder V]

theorem extZero_eq_F10 (A B : Finset (Finset V)) (n : ℤ) : F15.extZero A B n = F10.extZero A B n := rfl

theorem inclHom_eq_F10 (A B : Finset (Finset V)) (n : ℤ) : F15.inclHom A B n = F10.inclHom A B n := rfl

theorem lowerVanishing_eq_F10 (Δ : Finset (Finset V)) :
    F15.LowerVanishing Δ = F10.LowerVanishing Δ := rfl

theorem relBd_eq_F10 (B A : Finset (Finset V)) (m n : ℤ) : F15.relBd B A m n = F10.relBd B A m n := rfl

theorem relHomology_eq_F10 (B A : Finset (Finset V)) (n : ℤ) :
    F15.relHomology B A n = F10.relHomology B A n := rfl

theorem connHom_heq_F10 (B A : Finset (Finset V)) (m n : ℤ) :
    HEq (F15.connHom B A m n) (F10.connHom B A m n) := HEq.rfl

theorem extZero_eq_F12 (A B : Finset (Finset V)) (n : ℤ) : F15.extZero A B n = F12.extZero A B n := rfl

theorem inclHom_eq_F12 (A B : Finset (Finset V)) (n : ℤ) : F15.inclHom A B n = F12.inclHom A B n := rfl

theorem lowerVanishing_eq_F12 (Δ : Finset (Finset V)) :
    F15.LowerVanishing Δ = F12.LowerVanishing Δ := rfl

end F10F12

/-- `relHomology K A n` is, by definition, `H~_n` of the face set `K \ A` (`relBd K A = bd (K \ A)`): -/
theorem relHomology_eq_homology {V : Type*} [LinearOrder V] (K A : Finset (Finset V)) (n : ℤ) :
    F15.relHomology K A n = homology (K \ A) n := rfl

end F15.Glue
