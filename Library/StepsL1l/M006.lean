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
public import Library.Base002.JoinLinks
public import Library.Base011.Main
public import Library.Base010.Glueing
public import Library.Base010.PureConn
public import Library.StepsL1l.M004

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace L40MSQ

/-- The vertices of `Q(S, w)` for `a` PO, `b` NO, `c` PE coordinates and `α < N` (before the validity filter): a
non-cap vertex of `N(w)`, or a cap `(α, I)`, `I` a partial map from the PE coordinates to items `(orient, half)`. -/
inductive QVx (a b c N : ℕ) where
  | N (v : L40MS.MVx a b c)
  | C (al : Fin N) (I : Fin c → Option (Bool × Bool))
  deriving DecidableEq, Fintype

/-- this one comes from an enumeration. -/
noncomputable instance (a b c N : ℕ) : LinearOrder (QVx a b c N) :=
  LinearOrder.lift' (Fintype.equivFin (QVx a b c N)) (Fintype.equivFin (QVx a b c N)).injective

/-- `orient(I) ⊆ σ` (`σ` a stable label on the PE coordinates): every cycle of `U` is in `σ` with the item's
orientation. -/
def orientIn {k : ℕ} (I : Fin k → Option (Bool × Bool)) (σ : Fin k → Option Bool) : Bool :=
  decide (∀ u, I u = none ∨ σ u = (I u).map Prod.fst)

/-- `half(I) ⊆ σ` (`σ` an antistable label on the PE coordinates): every cycle of `U` is in `σ` with the item's
half. -/
def halfIn {k : ℕ} (I : Fin k → Option (Bool × Bool)) (σ : Fin k → Option Bool) : Bool :=
  decide (∀ u, I u = none ∨ σ u = (I u).map Prod.snd)

/-- The label `σ` avoids `U` (no cycle of `U` in `σ`). -/
def avoids {k : ℕ} (I : Fin k → Option (Bool × Bool)) (σ : Fin k → Option Bool) : Bool :=
  decide (∀ u, I u = none ∨ σ u = none)

/-- `U ⊆ U'` with the same items. -/
def inclI {k : ℕ} (I I' : Fin k → Option (Bool × Bool)) : Bool := decide (∀ u, I u = none ∨ I u = I' u)

/-- `U` and `U'` disjoint. -/
def disjI {k : ℕ} (I I' : Fin k → Option (Bool × Bool)) : Bool := decide (∀ u, I u = none ∨ I' u = none)

variable (lpo lno lpe : List ℕ)

/-- `‖U‖`, the total length of the PE cycles of `U`. -/
def capU (I : Fin lpe.length → Option (Bool × Bool)) : ℕ :=
  ∑ u, if (I u).isSome then lpe.get u else 0

/-- `β = α + ‖U‖ + 2` of the cap `(α, I)`. -/
def beta (al : ℕ) (I : Fin lpe.length → Option (Bool × Bool)) : ℕ := al + capU lpe I + 2

/-- The validity of a vertex: a vertex of `N(w)`, or a cap with `α`, `β` quarter vertices and `β - α ≥ 4`. -/
def isQVx : QVx lpo.length lno.length lpe.length (L40MS.rk lpo lno lpe + 1) → Bool
  | .N v => L40MS.isVx lpo lno lpe v
  | .C al I =>
      L40MS.qv lpo lno lpe al.val && L40MS.qv lpo lno lpe (beta lpe al.val I) &&
        decide (al.val + 4 ≤ beta lpe al.val I)

/-- The rules between the cap `(α, I)` and a non-cap vertex: F-cap, T-cap (`p_T = n - L`), D-cap. -/
def capN (al : ℕ) (I : Fin lpe.length → Option (Bool × Bool)) :
    L40MS.MVx lpo.length lno.length lpe.length → Bool
  | .F Apo Ape =>
      (decide (L40MS.levF lpo lpe Apo Ape ≤ al) && avoids I Ape) ||
        (decide (beta lpe al I ≤ L40MS.levF lpo lpe Apo Ape) && orientIn I Ape)
  | .T Bno Bpe =>
      (decide (beta lpe al I ≤ L40MS.rk lpo lno lpe - L40MS.levT lno lpe Bno Bpe) && avoids I Bpe) ||
        (decide (L40MS.rk lpo lno lpe - L40MS.levT lno lpe Bno Bpe ≤ al) && halfIn I Bpe)
  | .D Ppo Ppe _ Qpe =>
      (decide (beta lpe al I ≤ L40MS.tau lpo lpe Ppo Ppe) && orientIn I Ppe) ||
        (decide (L40MS.tau lpo lpe Ppo Ppe ≤ al) && halfIn I Qpe)

/-- The cap-cap rule: intervals `[α, β]`, `[α', β']` not equal and nested with `U` nested and the same items, or
interior-disjoint with `U`, `U'` disjoint. -/
def capcap (al : ℕ) (I : Fin lpe.length → Option (Bool × Bool)) (al' : ℕ)
    (I' : Fin lpe.length → Option (Bool × Bool)) : Bool :=
  !(decide (al = al') && decide (beta lpe al I = beta lpe al' I')) &&
    ((decide (al' ≤ al) && decide (beta lpe al I ≤ beta lpe al' I') && inclI I I') ||
      (decide (al ≤ al') && decide (beta lpe al' I' ≤ beta lpe al I) && inclI I' I) ||
      ((decide (beta lpe al I ≤ al') || decide (beta lpe al' I' ≤ al)) && disjI I I'))

/-- The edges of `Q(S, w)` (symmetric). -/
def qadj : QVx lpo.length lno.length lpe.length (L40MS.rk lpo lno lpe + 1) →
    QVx lpo.length lno.length lpe.length (L40MS.rk lpo lno lpe + 1) → Bool
  | .N v, .N v' => L40MS.adj lpo lno lpe v v'
  | .C al I, .N v => capN lpo lno lpe al.val I v
  | .N v, .C al I => capN lpo lno lpe al.val I v
  | .C al I, .C al' I' => capcap lpe al.val I al'.val I'

/-- The vertices of `Q(S, w)`. -/
def qverts : Finset (QVx lpo.length lno.length lpe.length (L40MS.rk lpo lno lpe + 1)) :=
  Finset.univ.filter (fun x => isQVx lpo lno lpe x = true)

/-- `Q(S, w)`: the flag complex of the graph `qadj` on `qverts`. -/
def QMS : Finset (Finset (QVx lpo.length lno.length lpe.length (L40MS.rk lpo lno lpe + 1))) :=
  (qverts lpo lno lpe).powerset.filter (fun σ => ∀ x ∈ σ, ∀ x' ∈ σ, x ≠ x' → qadj lpo lno lpe x x' = true)

/-- **MSQ.** For every MS row, `Q(S, w)` is pure and CM over `ℤ` of dimension `(a - 1)/2 + b/2 + c`. -/
def MSQ : Prop :=
  ∀ (lpo lno lpe : List ℕ), L40MS.IsMSRow lpo lno lpe →
    F1.IsPure (QMS lpo lno lpe) ∧ F1.IsCM (QMS lpo lno lpe) ∧
      F1.dim (QMS lpo lno lpe) = (((lpo.length - 1) / 2 : ℕ) : ℤ) + ((lno.length / 2 : ℕ) : ℤ) + (lpe.length : ℤ)

end L40MSQ
