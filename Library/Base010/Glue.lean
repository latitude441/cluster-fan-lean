/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base010.Basic
public import Library.Base002.Basic
public import Library.Base004.Basic
public import Library.Base005.Basic
public import Library.Base006.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F10.Glue

open F1

attribute [local instance high] Finset.decidableDforallFinset

section Join

variable {V V' : Type*} [LinearOrder V] [LinearOrder V']

omit [LinearOrder V] [LinearOrder V'] in

theorem joinFace_eq_F2 (s : Finset V) (t : Finset V') : F10.joinFace s t = F2.joinFace s t := rfl

theorem join_eq_F2 (K : Finset (Finset V)) (L : Finset (Finset V')) : F10.join K L = F2.join K L := rfl

theorem join_eq_F4 (K : Finset (Finset V)) (L : Finset (Finset V')) : F10.join K L = F4.join K L := rfl

theorem join_eq_F5 (K : Finset (Finset V)) (L : Finset (Finset V')) : F10.join K L = F5.join K L := rfl

end Join

section Defs

variable {V : Type*} [LinearOrder V]

theorem deletion_eq_F4 (Δ : Finset (Finset V)) (v : V) : F10.deletion Δ v = F4.deletion Δ v := rfl

theorem isDoublyCM_eq_F4 (Δ : Finset (Finset V)) : F10.IsDoublyCM Δ = F4.IsDoublyCM Δ := rfl

omit [LinearOrder V] in

theorem relabel_eq_F4 {V' : Type*} [LinearOrder V'] (e : V ≃ V') (Δ : Finset (Finset V)) :
    F10.relabel e Δ = F4.relabel e Δ := rfl

theorem lowerVanishing_eq_F5 (Δ : Finset (Finset V)) : F10.LowerVanishing Δ = F5.LowerVanishing Δ := rfl

theorem homIso_eq_F5 {V' : Type*} [LinearOrder V'] (K : Finset (Finset V)) (L : Finset (Finset V')) :
    F10.HomIso K L = F5.HomIso K L := rfl

theorem extZero_eq_F5 (A B : Finset (Finset V)) (n : ℤ) : F10.extZero A B n = F5.extZero A B n := rfl

theorem extZero_eq_F6 (A B : Finset (Finset V)) (n : ℤ) : F10.extZero A B n = F6.extZero A B n := rfl

theorem inclHom_eq_F5 (A B : Finset (Finset V)) (n : ℤ) : F10.inclHom A B n = F5.inclHom A B n := rfl

theorem inclHom_eq_F6 (A B : Finset (Finset V)) (n : ℤ) : F10.inclHom A B n = F6.inclHom A B n := rfl

theorem capSum_eq_F5 [Fintype V] (Δ : Finset (Finset V)) (C : Finset V) (n : ℤ) :
    F10.capSum Δ C n = F5.capSum Δ C n := rfl

theorem relChains_eq_F6 (B A : Finset (Finset V)) (n : ℤ) :
    F10.relChains B A n = F6.relChains B A n := rfl

theorem relBd_eq_F6 (B A : Finset (Finset V)) (m n : ℤ) : F10.relBd B A m n = F6.relBd B A m n := rfl

theorem relHomology_eq_F6 (B A : Finset (Finset V)) (n : ℤ) :
    F10.relHomology B A n = F6.relHomology B A n := rfl

theorem relProj_eq_F6 (B A : Finset (Finset V)) (n : ℤ) : F10.relProj B A n = F6.relProj B A n := rfl

/-- the codomains are the two `relHomology` constants. -/
theorem relProjHom_heq_F6 (B A : Finset (Finset V)) (n : ℤ) :
    HEq (F10.relProjHom B A n) (F6.relProjHom B A n) := HEq.rfl

theorem connChain_eq_F6 (B A : Finset (Finset V)) (m n : ℤ) :
    F10.connChain B A m n = F6.connChain B A m n := rfl

/-- the domains are the two `relHomology` constants. -/
theorem connHom_heq_F6 (B A : Finset (Finset V)) (m n : ℤ) :
    HEq (F10.connHom B A m n) (F6.connHom B A m n) := HEq.rfl

end Defs

end F10.Glue
