/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base001.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic
public import Mathlib.GroupTheory.OrderOfElement
public import Library.StepsL1l.M053

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace DNM8

open DNM1 DNM2 DNM4A DNM4B DNM5

/-- The product of signed permutations: `spAct (spMul v w) = spAct v ∘ spAct w`. -/
def spMul {n : ℕ} (v w : SPerm n) : SPerm n :=
  (w.1.trans v.1, fun j => v.2 j != w.2 (v.1.symm j))

/-- The inverse of a signed permutation: `spAct (spInv v) = (spAct v)⁻¹`. -/
def spInv {n : ℕ} (v : SPerm n) : SPerm n :=
  (v.1.symm, fun j => v.2 (v.1 j))

/-- The conjugate `v w v⁻¹`. -/
def conj {n : ℕ} (v w : SPerm n) : SPerm n :=
  spMul (spMul v w) (spInv v)

/-- `ε`: the sign change of the last coordinate `e_{n-1}`. -/
def epsL (n : ℕ) : SPerm n :=
  (Equiv.refl (Fin n), fun j => decide (j.val + 1 = n))

/-- The vertex map `v^ : (a, y) ↦ (a, v y)`. -/
def vMap {n : ℕ} (v : SPerm n) (p : Vec n × Vec n) : Vec n × Vec n :=
  (p.1, spAct v p.2)

/-- The vertex map `ε^ : (a, y) ↦ (ε a, ε y)`. -/
def eMap (n : ℕ) (p : Vec n × Vec n) : Vec n × Vec n :=
  (spAct (epsL n) p.1, spAct (epsL n) p.2)

/-- A vertex map `h` on the vertices of `K^c(F, w)` (the atoms): `A ↦ h(A)`. -/
def atomMap {n : ℕ} (h : Vec n × Vec n → Vec n × Vec n) (A : AtomC n) : AtomC n :=
  ⟨A.val.image h⟩

open Classical in
/-- `φ : K ≅ K'` with inverse `ψ`: `φ`, `ψ` are mutually inverse maps of atoms, and a set of atoms is a face of `K` iff
its image under `φ` is a face of `K'`. -/
def IsoKc {n : ℕ} (K K' : Finset (Finset (AtomC n))) (φ ψ : AtomC n → AtomC n) : Prop :=
  (∀ A, ψ (φ A) = A) ∧ (∀ A, φ (ψ A) = A) ∧ ∀ As : Finset (AtomC n), As ∈ K ↔ As.image φ ∈ K'

/-- The coordinates of the cycle of `π` through `i`: `π^k i`, `k < n`. -/
def cyc {n : ℕ} (u : SPerm n) (i : Fin n) : Finset (Fin n) :=
  (Finset.range n).image fun k => (u.1 ^ k) i

/-- The cycle through `i` is negative: an odd number of its coordinates carry a sign change. -/
def cycNeg {n : ℕ} (u : SPerm n) (i : Fin n) : Bool :=
  decide (((cyc u i).filter fun j => u.2 j = true).card % 2 = 1)

/-- The signed cycle type: the multiset of the pairs (length of the cycle through `i`, negative), one per coordinate. -/
def sctype {n : ℕ} (u : SPerm n) : Multiset (ℕ × Bool) :=
  Finset.univ.val.map fun i => ((cyc u i).card, cycNeg u i)

/-- for every `n ≥ 4` and `F ∈ {S, SR}`: (W) for `v ∈ W(D_n)`, `v^` maps faces onto
faces, and for `w ∈ W(D_n)`: `v w v⁻¹` is even, `v^ g_w = g_{v w v⁻¹} v^`, and `A ↦ v^(A)` is an isomorphism
`K^c(F, w) ≅ K^c(F, v w v⁻¹)` with inverse `A ↦ (v⁻¹)^(A)`; (E) the same for `ε^` and `ε w ε`; (T) two elements of
`W(D_n)` of the same signed cycle type have isomorphic `K^c(F, ·)`. -/
def CONJ : Prop :=
  DNM1.BIJ → DNM2.POLYS → ∀ n : ℕ, 4 ≤ n → ∀ F : Fold,
    (∀ v : SPerm n, IsEven v →
      (∀ σ : Finset (Vec n × Vec n), IsFace n σ ↔ IsFace n (σ.image (vMap v))) ∧
      ∀ w : SPerm n, IsEven w → IsEven (conj v w) ∧
        (∀ p : Vec n × Vec n, gAct n F (conj v w) (vMap v p) = vMap v (gAct n F w p)) ∧
        IsoKc (Kc n F w) (Kc n F (conj v w)) (atomMap (vMap v)) (atomMap (vMap (spInv v)))) ∧
    (∀ σ : Finset (Vec n × Vec n), IsFace n σ ↔ IsFace n (σ.image (eMap n))) ∧
    (∀ w : SPerm n, IsEven w → IsEven (conj (epsL n) w) ∧
      (∀ p : Vec n × Vec n, gAct n F (conj (epsL n) w) (eMap n p) = eMap n (gAct n F w p)) ∧
      IsoKc (Kc n F w) (Kc n F (conj (epsL n) w)) (atomMap (eMap n)) (atomMap (eMap n))) ∧
    ∀ w w' : SPerm n, IsEven w → IsEven w' → sctype w = sctype w' →
      ∃ φ ψ : AtomC n → AtomC n, IsoKc (Kc n F w) (Kc n F w') φ ψ

end DNM8
