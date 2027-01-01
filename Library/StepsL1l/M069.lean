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
public import Library.StepsL1l.M009
public import Library.StepsL1l.M053

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace DNM6A

open DNM1 DNM2 DNM4A DNM4B DNM5

/-- The place of the coordinate `j` in a list of cycle lengths: `(k, t)`, the `k`-th cycle at offset `t`. -/
def cpos : List ℕ → ℕ → Option (ℕ × ℕ)
  | [], _ => none
  | m :: l, j => if j < m then some (0, j) else (cpos l (j - m)).map fun p => (p.1 + 1, p.2)

variable (lpo lno lpe : List ℕ)

/-- The cycle lengths in coordinate order: PO, then NO, then PE. -/
def cl : List ℕ := lpo ++ lno ++ lpe

/-- `w e_j = ± e_{nxt j}`: the next coordinate on the cycle of `j`. -/
def nxt (j : ℕ) : ℕ :=
  match cpos (cl lpo lno lpe) j with
  | some (k, t) => if t + 1 < (cl lpo lno lpe).getD k 0 then j + 1 else j - t
  | none => j

/-- The sign of `w` at the coordinate `j`: `true` (a minus) iff `j` is the first coordinate of an NO cycle. -/
def neg0 (j : ℕ) : Bool :=
  match cpos (cl lpo lno lpe) j with
  | some (k, t) => decide (lpo.length ≤ k ∧ k < lpo.length + lno.length ∧ t = 0)
  | none => false

/-- `w` is the standard representative of the row. -/
def IsStd (w : SPerm (L40MS.rk lpo lno lpe)) : Prop :=
  ∀ j : Fin (L40MS.rk lpo lno lpe), (w.1 j).val = nxt lpo lno lpe j.val ∧ w.2 j = neg0 lpo lno lpe j.val

/-- The sign of an orientation or a half: `0` for `none`, `+1` for `some false`, `-1` for `some true`. -/
def sgnO : Option Bool → ℤ
  | none => 0
  | some false => 1
  | some true => -1

/-- The signed set of a stable label (PO part, PE part), as a `{-1, 0, 1}` vector. -/
def stabVec (Apo : Fin lpo.length → Option Bool) (Ape : Fin lpe.length → Option Bool) :
    Vec (L40MS.rk lpo lno lpe) := fun j =>
  match cpos (cl lpo lno lpe) j.val with
  | some (k, _) =>
      if h : k < lpo.length then sgnO (Apo ⟨k, h⟩)
      else if h' : lpo.length + lno.length ≤ k ∧ k - lpo.length - lno.length < lpe.length then
        sgnO (Ape ⟨k - lpo.length - lno.length, h'.2⟩)
      else 0
  | none => 0

/-- The signed set of an antistable label (NO part, PE part): the half `σ` of a cycle has the sign `sgnO σ (-1)^t` at
its offset `t`. -/
def antiVec (Bno : Fin lno.length → Option Bool) (Bpe : Fin lpe.length → Option Bool) :
    Vec (L40MS.rk lpo lno lpe) := fun j =>
  match cpos (cl lpo lno lpe) j.val with
  | some (k, t) =>
      (if t % 2 = 0 then 1 else -1) *
        (if h : lpo.length ≤ k ∧ k - lpo.length < lno.length then sgnO (Bno ⟨k - lpo.length, h.2⟩)
        else if h' : lpo.length + lno.length ≤ k ∧ k - lpo.length - lno.length < lpe.length then
          sgnO (Bpe ⟨k - lpo.length - lno.length, h'.2⟩)
        else 0)
  | none => 0

/-- The signed set `X(I)` of the items `I` of a cap: the item `(o, h)` of a PE cycle has the sign of `o` at the offsets
`t` with `t` even iff `o = h`, and `0` elsewhere. -/
def itemVec (I : Fin lpe.length → Option (Bool × Bool)) : Vec (L40MS.rk lpo lno lpe) := fun j =>
  match cpos (cl lpo lno lpe) j.val with
  | some (k, t) =>
      if h : lpo.length + lno.length ≤ k ∧ k - lpo.length - lno.length < lpe.length then
        match I ⟨k - lpo.length - lno.length, h.2⟩ with
        | none => 0
        | some (o, hf) => if (o == hf) = decide (t % 2 = 0) then (if o then -1 else 1) else 0
      else 0
  | none => 0

/-- The generator `(E, y)` of the atom of a vertex of `Q(SR, w)`: a polygon element and a vertex vector of it. -/
def gen : L40VVQ.VVx lpo.length lno.length lpe.length (L40MS.rk lpo lno lpe + 1) →
    PE × Vec (L40MS.rk lpo lno lpe)
  | .N (.F Apo Ape) =>
      (PE.P ((L40MS.rk lpo lno lpe + 1 - L40MS.levF lpo lpe Apo Ape / 2) % L40MS.rk lpo lno lpe)
          (L40MS.levF lpo lpe Apo Ape),
        (2 : ℤ) • stabVec lpo lno lpe Apo Ape)
  | .N (.T Bno Bpe) =>
      (PE.P ((2 * L40MS.rk lpo lno lpe + 1 - (L40MS.rk lpo lno lpe + L40MS.levT lno lpe Bno Bpe) / 2) %
            L40MS.rk lpo lno lpe) (L40MS.levT lno lpe Bno Bpe),
        (2 : ℤ) • antiVec lpo lno lpe Bno Bpe)
  | .N (.D Ppo Ppe Qno Qpe) =>
      ((PE.D ((1 + L40MS.tau lpo lpe Ppo Ppe / 2) % L40MS.rk lpo lno lpe)
          (if nneg (stabVec lpo lno lpe Ppo Ppe + antiVec lpo lno lpe Qno Qpe) % 2 =
              nneg (xtwo (L40MS.rk lpo lno lpe)
                (PE.D ((1 + L40MS.tau lpo lpe Ppo Ppe / 2) % L40MS.rk lpo lno lpe) 0)) % 2 then 0 else 1)),
        stabVec lpo lno lpe Ppo Ppe + antiVec lpo lno lpe Qno Qpe)
  | .C al I =>
      (PE.P ((1 + al.val / 2) % L40MS.rk lpo lno lpe) ((L40VVQ.beta lpe al.val I - al.val) / 2),
        (2 : ℤ) • itemVec lpo lno lpe I)

/-- The atom of a vertex `x`: the `g`-orbit `{p, g p}` of its generator vertex `p = (Θ E, y)`, `g = SR ∘ w`. -/
def atomOf (w : SPerm (L40MS.rk lpo lno lpe))
    (x : L40VVQ.VVx lpo.length lno.length lpe.length (L40MS.rk lpo lno lpe + 1)) :
    Finset (Vec (L40MS.rk lpo lno lpe) × Vec (L40MS.rk lpo lno lpe)) :=
  {(Theta (L40MS.rk lpo lno lpe) (gen lpo lno lpe x).1, (gen lpo lno lpe x).2),
    gAct (L40MS.rk lpo lno lpe) Fold.SR w
      (Theta (L40MS.rk lpo lno lpe) (gen lpo lno lpe x).1, (gen lpo lno lpe x).2)}

/-- The VV rows with `e = 0`: PO and NO lengths odd, PE lengths even and positive, `a` and `b` even, `n ≥ 4`. -/
def IsVVRowE0 : Prop :=
  (∀ x ∈ lpo, x % 2 = 1) ∧ (∀ x ∈ lno, x % 2 = 1) ∧ (∀ x ∈ lpe, x % 2 = 0 ∧ 0 < x) ∧ lpo.length % 2 = 0 ∧
    lno.length % 2 = 0 ∧ 4 ≤ L40MS.rk lpo lno lpe

/-- for every VV row with `e = 0` and `n ≥ 4`, a standard
representative exists, and for every standard representative `w`: `w` is even, the atom of every vertex of
`Q(SR, w)` is an atom of `K^c(SR, w)`, the atom map is injective on the vertices, and every atom of `K^c(SR, w)` is
the atom of a vertex. -/
def ATOMS : Prop :=
  DNM1.BIJ → DNM2.POLYS → DNM4A.FZD → DNM5.TRANSDIM →
    ∀ lpo lno lpe : List ℕ, IsVVRowE0 lpo lno lpe →
      (∃ w : SPerm (L40MS.rk lpo lno lpe), IsStd lpo lno lpe w) ∧
      ∀ w : SPerm (L40MS.rk lpo lno lpe), IsStd lpo lno lpe w →
        IsEven w ∧
        (∀ x ∈ L40VVQ.qverts lpo lno lpe, atomOf lpo lno lpe w x ∈ gAtoms (L40MS.rk lpo lno lpe) Fold.SR w) ∧
        Set.InjOn (atomOf lpo lno lpe w) ↑(L40VVQ.qverts lpo lno lpe) ∧
        ∀ A ∈ gAtoms (L40MS.rk lpo lno lpe) Fold.SR w, ∃ x ∈ L40VVQ.qverts lpo lno lpe, atomOf lpo lno lpe w x = A

end DNM6A
