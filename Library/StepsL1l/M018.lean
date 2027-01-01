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
public import Library.StepsL1l.M013

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace DNM2

open DNM1

/-- `a ∈ -Π_white`. -/
def negWhite (n : ℕ) (a : Vec n) : Bool :=
  (List.range n).any fun i => decide (col n i = 1) && decide (a = -alpha n i)

/-- `S`: `S a = a` on `-Π_white`, `S a = c_black a` otherwise. -/
def Smap (n : ℕ) (a : Vec n) : Vec n := if negWhite n a then a else cCol n 0 a

/-- The sign `s_S(a)`: `+1` on `-Π_white`, `-1` otherwise. -/
def sS (n : ℕ) (a : Vec n) : ℤ := if negWhite n a then 1 else -1

/-- The sign `s_R(a)`: `-1` on `Π_white ∪ -Π_black`, `+1` otherwise. -/
def sR (n : ℕ) (a : Vec n) : ℤ := if special n a then -1 else 1

/-- The two foldings `S` and `SR := S ∘ R`. -/
inductive Fold where
  | S
  | SR
  deriving DecidableEq, Repr

/-- `F` on the roots: `S`, or `S ∘ R`. -/
def Fmap (n : ℕ) : Fold → Vec n → Vec n
  | .S => Smap n
  | .SR => fun a => Smap n (Rmap n a)

/-- The sign `s_F(a)`: `s_S(a)`, or `s_SR(a) = s_R(a) s_S(R a)`. -/
def sF (n : ℕ) : Fold → Vec n → ℤ
  | .S => sS n
  | .SR => fun a => sR n a * sS n (Rmap n a)

/-- The centre `c_F` of `Ref_F : y ↦ c_F - y`: `c_S = 3`, `c_SR = 2`. -/
def cen : Fold → ℤ
  | .S => 3
  | .SR => 2

/-- The colour rule: `Ref_S` swaps the diameter colours iff `n` is even, `Ref_SR` iff `n` is odd. -/
def swapCol (n : ℕ) : Fold → Bool
  | .S => decide (n % 2 = 0)
  | .SR => decide (n % 2 = 1)

/-- `Ref_F` on the elements: `P(v, L) ↦ P(c_F - v - L, L)`, `D(v, col) ↦ D(c_F - v, col')` (positions mod `n`). -/
def Ref (n : ℕ) (F : Fold) : PE → PE
  | .P v L => .P (Int.toNat (Int.emod (cen F - (v : ℤ) - (L : ℤ)) (n : ℤ))) L
  | .D v c => .D (Int.toNat (Int.emod (cen F - (v : ℤ)) (n : ℤ))) (if swapCol n F then 1 - c else c)

/-- `ε_F(E)`: `+1` iff `Ref_F` maps the representative side of `E` onto the representative side of `Ref_F E`,
i.e. `c_F - x - L ≡ x'` (mod `2n`); `-1` iff onto its antipode. -/
def eps (n : ℕ) (F : Fold) (E : PE) : ℤ :=
  if Int.emod (cen F - wrep n E - (plen n E : ℤ) - wrep n (Ref n F E)) (2 * (n : ℤ)) = 0 then 1 else -1

/-- `Σ_{p = x-1}^{x+L-3} u_p` (`L - 1` consecutive positions; `L = n` for a diameter). -/
def usum (n : ℕ) (E : PE) : Vec n :=
  ∑ k ∈ Finset.range (plen n E - 1), uvec n (wrep n E - 1 + (k : ℤ))

/-- `2 x_{Θ E}`: -/
def xtwo (n : ℕ) (E : PE) : Vec n :=
  match E with
  | .P _ _ => (2 : ℤ) • usum n E
  | .D _ c => usum n E + (if c = 0 then ev n (n - 1) else -ev n (n - 1))

/-- for every `n ≥ 4`, `F ∈ {S, SR}` and polygon element `E`, `Ref_F E` is an element,
`F Θ(E) = Θ(Ref_F E)` and `s_F(Θ E) = ε_F(E)`; `(1 - c) xtwo(E) = 2 Θ(E)`; and `1 - c` is injective. -/
def POLYS : Prop :=
  DNM1.BIJ → ∀ n : ℕ, 4 ≤ n →
    (∀ F : Fold, ∀ E ∈ polyElems n, Ref n F E ∈ polyElems n ∧
      Fmap n F (Theta n E) = Theta n (Ref n F E) ∧ sF n F (Theta n E) = eps n F E) ∧
    (∀ E ∈ polyElems n, xtwo n E - cox n (xtwo n E) = (2 : ℤ) • Theta n E) ∧
      ∀ v : Vec n, cox n v = v → v = 0

end DNM2
