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
public import Library.StepsL1l.M018

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace DNM4A

open DNM1 DNM2

/-- Twice the `α_i`-coefficient of `v` in the basis of simple roots: `2 (v_0 + ... + v_i)` (`i ≤ n - 3`),
`v_0 + ... + v_{n-2} - v_{n-1}` (`i = n - 2`), `v_0 + ... + v_{n-1}` (`i = n - 1`). -/
def coef2 (n i : ℕ) (v : Vec n) : ℤ :=
  if i + 3 ≤ n then 2 * ∑ j : Fin n, (if j.val ≤ i then v j else 0)
  else if i + 2 = n then
    (∑ j : Fin n, (if j.val + 2 ≤ n then v j else 0)) - ∑ j : Fin n, (if j.val + 1 = n then v j else 0)
  else ∑ j : Fin n, v j

/-- for some `k` and `i < n`, `R^k a = -α_i` and the `α_i`-coefficient of
`R^k b` is `0`. -/
def fzCompat (n : ℕ) (a b : Vec n) : Prop :=
  ∃ k : ℕ, ∃ i : ℕ, i < n ∧ (Rmap n)^[k] a = -alpha n i ∧ coef2 n i ((Rmap n)^[k] b) = 0

/-- The chords of an element, end points as integers (read mod `2n`): `(v, v + L)` and `(v + n, v + n + L)` for
`P(v, L)`; `(v, v + n)` for `D(v, col)`. -/
def chords (n : ℕ) : PE → List (ℤ × ℤ)
  | .P v L => [((v : ℤ), (v : ℤ) + (L : ℤ)), ((v : ℤ) + (n : ℤ), (v : ℤ) + (n : ℤ) + (L : ℤ))]
  | .D v _ => [((v : ℤ), (v : ℤ) + (n : ℤ))]

/-- `z` lies strictly inside the boundary arc from `a` to `b` (increasing direction, mod `2n`). -/
def inArc (n : ℕ) (a b z : ℤ) : Bool :=
  decide (0 < Int.emod (z - a) (2 * (n : ℤ))) &&
    decide (Int.emod (z - a) (2 * (n : ℤ)) < Int.emod (b - a) (2 * (n : ℤ)))

/-- `z` lies strictly outside the closed boundary arc from `a` to `b`. -/
def outArc (n : ℕ) (a b z : ℤ) : Bool :=
  decide (Int.emod (b - a) (2 * (n : ℤ)) < Int.emod (z - a) (2 * (n : ℤ)))

/-- The chords `g`, `h` cross (meet in the interior): one end point of `h` strictly inside the arc of `g`, the other
strictly outside it. -/
def cross (n : ℕ) (g h : ℤ × ℤ) : Bool :=
  (inArc n g.1 g.2 h.1 && outArc n g.1 g.2 h.2) || (inArc n g.1 g.2 h.2 && outArc n g.1 g.2 h.1)

/-- 3.16 (2): two diameters iff equal colour at different positions or the two
colours of one diameter; otherwise iff no chord of one element crosses a chord of the other. -/
def polyCompat (n : ℕ) : PE → PE → Bool
  | .D v c, .D v' c' => (decide (c = c') && decide (v ≠ v')) || (decide (v = v') && decide (c ≠ c'))
  | E, E' => (chords n E).all fun g => (chords n E').all fun h => !cross n g h

/-- Fomin-Zelevinsky 2003, Ann. Math. 158, Prop. 3.16 (2); stated, not proved:
for every `n ≥ 4` and distinct polygon elements `E`, `E'`: `Θ E ∥ Θ E'` iff `E`, `E'` are compatible in the polygon
relation. -/
def FZD : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ E ∈ polyElems n, ∀ E' ∈ polyElems n, E ≠ E' →
    (fzCompat n (Theta n E) (Theta n E') ↔ polyCompat n E E' = true)

/-- A signed permutation of `ℤ^n`: a permutation `π` of the coordinates and the signs `s`. -/
abbrev SPerm (n : ℕ) := Equiv.Perm (Fin n) × (Fin n → Bool)

/-- The action of `u = (π, s)`: `(u v)_j = ± v_{π⁻¹ j}`, `-` iff `s j` (so `e_i ↦ ± e_{π i}`). -/
def spAct {n : ℕ} (u : SPerm n) (v : Vec n) : Vec n :=
  fun j => (if u.2 j then -1 else 1) * v (u.1.symm j)

/-- `u ∈ W(D_n)`: an even number of sign changes. -/
def IsEven {n : ℕ} (u : SPerm n) : Prop :=
  (Finset.univ.filter fun j => u.2 j = true).card % 2 = 0

/-- A compatible set of polygon elements (a face of the cluster complex through `Θ`): -/
def IsCompat (n : ℕ) (f : Finset PE) : Prop :=
  ∀ E ∈ f, ∀ E' ∈ f, E ≠ E' → fzCompat n (Theta n E) (Theta n E')

/-- The face `σ(f, u) = {(Θ E, u (2 x_{Θ E})) : E ∈ f}` of the concrete `CPF(D_n)`. -/
def sigma (n : ℕ) (f : Finset PE) (u : SPerm n) : Finset (Vec n × Vec n) :=
  f.image fun E => (Theta n E, spAct u (xtwo n E))

/-- The faces of the concrete `CPF(D_n)`: the sets `σ(f, u)`, `f` a compatible set of polygon elements, `u` even. -/
def IsFace (n : ℕ) (σ : Finset (Vec n × Vec n)) : Prop :=
  ∃ f : Finset PE, f ⊆ polyElems n ∧ IsCompat n f ∧ ∃ u : SPerm n, IsEven u ∧ σ = sigma n f u

/-- The configuration `{(Θ E, y E) : E ∈ f}` of an assignment `y` of vertex vectors to the elements of `f`. -/
def cfg (n : ℕ) (f : Finset PE) (y : PE → Vec n) : Finset (Vec n × Vec n) :=
  f.image fun E => (Theta n E, y E)

/-- `E` is a chord pair (not a diameter). -/
def isChord : PE → Bool
  | .P _ _ => true
  | .D _ _ => false

/-- The far side of the representative chord (`s = false`) or of the antipodal chord (`s = true`) of an element: the
`L` boundary edges `x + s n, ..., x + s n + L - 1` (mod `2n`; edge `j` joins the vertices `j` and `j + 1`). -/
def far (n : ℕ) (E : PE) (s : Bool) : Finset ℕ :=
  (Finset.range (plen n E)).image fun k : ℕ =>
    Int.toNat (Int.emod (wrep n E + (if s then (n : ℤ) else 0) + (k : ℤ)) (2 * (n : ℤ)))

/-- The label (a signed set, as a `{-1, 0, 1}` vector) of the side `s` of a chord pair with vertex vector `y`:
`y / 2` on the representative side, `-(y / 2)` on the antipodal side. -/
def lab {n : ℕ} (y : Vec n) (s : Bool) : Vec n :=
  fun i => (if s then -1 else 1) * (y i / 2)

/-- Inclusion of signed sets: every letter of `A` is a letter of `B`. -/
def lsub {n : ℕ} (A B : Vec n) : Prop := ∀ i, A i ≠ 0 → B i = A i

/-- Disjointness of signed sets: no letter of `A` is a letter of `B`. -/
def ldisj {n : ℕ} (A B : Vec n) : Prop := ∀ i, A i ≠ 0 → B i ≠ A i

/-- for every element `E` of `f`, `y E` has entries in `{0, 2, -2}` and exactly `L - 1` nonzero entries. -/
def L1 (n : ℕ) (f : Finset PE) (y : PE → Vec n) : Prop :=
  ∀ E ∈ f, (∀ i, y E i = 0 ∨ y E i = 2 ∨ y E i = -2) ∧
    (Finset.univ.filter fun i => y E i ≠ 0).card = plen n E - 1

/-- for the chords `γ` (side `s` of `E`) and `γ'` (side `s'` of `E'`) of `f`, antipodes included: nested
far sides give nested labels, edge-disjoint far sides give disjoint labels. -/
def L2 (n : ℕ) (f : Finset PE) (y : PE → Vec n) : Prop :=
  ∀ E ∈ f, ∀ E' ∈ f, ∀ s s' : Bool,
    (far n E' s' ⊆ far n E s → lsub (lab (y E') s') (lab (y E) s)) ∧
      (Disjoint (far n E' s') (far n E s) → ldisj (lab (y E') s') (lab (y E) s))

/-- for every `n ≥ 4`, every compatible set `f` of chord pairs and every
assignment `y`, the configuration `{(Θ E, y E) : -/
def VECC : Prop :=
  DNM1.BIJ → DNM2.POLYS → FZD → ∀ n : ℕ, 4 ≤ n → ∀ f : Finset PE, f ⊆ polyElems n →
    (∀ E ∈ f, isChord E = true) → IsCompat n f → ∀ y : PE → Vec n,
      (IsFace n (cfg n f y) ↔ L1 n f y ∧ L2 n f y)

end DNM4A
