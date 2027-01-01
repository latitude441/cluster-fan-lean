/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace LCDNE

open Finset

abbrev Vec (n : ℕ) := Fin n → ℝ

def dot {n : ℕ} (x y : Vec n) : ℝ := ∑ i, x i * y i

def Roots (n : ℕ) : Set (Vec n) :=
  {r | ∃ i j : Fin n, i ≠ j ∧ ∃ s t : ℝ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
    r = s • Pi.single i (1 : ℝ) + t • Pi.single j (1 : ℝ)}

def PosRoots (n : ℕ) : Set (Vec n) :=
  {r | ∃ i j : Fin n, i < j ∧ ∃ t : ℝ, (t = 1 ∨ t = -1) ∧ r = Pi.single i (1 : ℝ) + t • Pi.single j (1 : ℝ)}

structure SPerm (n : ℕ) where
  σ : Equiv.Perm (Fin n)
  ε : Fin n → ℤ
  hε : ∀ i, ε i = 1 ∨ ε i = -1

def act {n : ℕ} (w : SPerm n) (x : Vec n) : Vec n :=
  fun k => (w.ε (w.σ.symm k) : ℝ) * x (w.σ.symm k)

def InD {n : ℕ} (w : SPerm n) : Prop :=
  Even (univ.filter (fun i => w.ε i = -1)).card

def Zr {n : ℕ} (w : SPerm n) : Set (Vec n) :=
  {r | r ∈ Roots n ∧ ∀ x : Vec n, (act w x = x ∨ act w x = -x) → dot r x = 0}

def Smp {n : ℕ} (P : Set (Vec n)) : Set (Vec n) :=
  {a | a ∈ P ∧ a ∉ Submodule.span NNReal (P \ {a})}

def Jn {n : ℕ} (x y : Vec n) : Prop := x ≠ y ∧ dot x y ≠ 0

def IsCompS {n : ℕ} (Z C : Set (Vec n)) : Prop :=
  C ⊆ Z ∧ C.Nonempty ∧ (∀ x ∈ C, ∀ y ∈ Z, Jn x y → y ∈ C) ∧
    ∀ D ⊆ C, D.Nonempty → (∀ x ∈ D, ∀ y ∈ C, Jn x y → y ∈ D) → D = C

def OddShape {n : ℕ} (Z C : Set (Vec n)) (b : Vec n) : Prop :=
  IsCompS Z C ∧ b ∈ C ∧ {y | y ∈ C ∧ Jn b y}.ncard = 3 ∧ ∀ D, IsCompS (C \ {b}) D → Odd D.ncard

def OddAt {n : ℕ} (Z C : Set (Vec n)) (w : SPerm n) (b : Vec n) : Prop :=
  OddShape Z C b ∧ ∃ v : SPerm n, InD v ∧ (∀ x : Vec n, (∀ c ∈ C, dot c x = 0) → act v x = x) ∧
    ∀ c ∈ C, act w c = act v c

def OddComps {n : ℕ} (w : SPerm n) : Set (Set (Vec n)) :=
  {C | ∃ b : Vec n, OddAt (Smp (Zr w ∩ PosRoots n)) C w b}

open Classical in
noncomputable def cycles {n : ℕ} (w : SPerm n) : Finset (Finset (Fin n)) :=
  univ.image (fun i => univ.filter (fun j => w.σ.SameCycle i j))

open Classical in
noncomputable def qneg {n : ℕ} (w : SPerm n) : ℕ :=
  ((cycles w).filter (fun O => Even O.card ∧ ∏ j ∈ O, w.ε j = -1)).card

open Classical in
/-- E(w): the indices lying in the negative cycles of even length of w -/
noncomputable def Eset {n : ℕ} (w : SPerm n) : Finset (Fin n) :=
  ((cycles w).filter (fun O => Even O.card ∧ ∏ j ∈ O, w.ε j = -1)).biUnion id

def UNIT_DNE : Prop :=
  ∀ (n : ℕ) (w : SPerm n), 4 ≤ n → InD w →
    (OddComps w).Subsingleton ∧
    ((OddComps w).ncard = 1 ↔ 0 < qneg w ∧ Even (qneg w)) ∧
    ∀ C ∈ OddComps w,
      4 ≤ (Eset w).card ∧
      C.ncard = (Eset w).card ∧
      C = {a | a ∈ Smp (Zr w ∩ PosRoots n) ∧ ∀ i, i ∉ Eset w → a i = 0}

end LCDNE
