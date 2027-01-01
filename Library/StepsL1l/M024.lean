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
public import Library.Base031.PureGlue
public import Library.StepsL1l.M006

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace L40MSR

variable (lpo lno lpe : List ℕ)

/-- A quarter vertex (MSR): one of `0, 2, ..., n - 1` (`n` odd). -/
def qvR (x : ℕ) : Bool := decide (x % 2 = 0 ∧ x ≤ L40MS.rk lpo lno lpe)

/-- The M-vertex label `(n, H)`: `a = 1` with the PO cycle a fixed point, `|H| = n - 1`. -/
def isM (Bno : Fin lno.length → Option Bool) (Bpe : Fin lpe.length → Option Bool) : Bool :=
  decide (lpo = [1]) && decide (L40MS.levT lno lpe Bno Bpe = L40MS.rk lpo lno lpe)

/-- The validity of a vertex of `Q(SR, w)`: an F-cut, a T-cut or an M-vertex (as the T-cut label `(n, H)`), or a cap
with `α`, `β` quarter vertices and `β - α ≥ 4`; no D-vertex. -/
def isRVx : L40MSQ.QVx lpo.length lno.length lpe.length (L40MS.rk lpo lno lpe + 1) → Bool
  | .N (.F Apo Ape) =>
      qvR lpo lno lpe (L40MS.levF lpo lpe Apo Ape) && decide (2 ≤ L40MS.levF lpo lpe Apo Ape) &&
        decide (L40MS.levF lpo lpe Apo Ape + 1 ≤ L40MS.rk lpo lno lpe)
  | .N (.T Bno Bpe) =>
      (qvR lpo lno lpe (L40MS.rk lpo lno lpe - L40MS.levT lno lpe Bno Bpe) &&
          decide (2 ≤ L40MS.levT lno lpe Bno Bpe) && decide (L40MS.levT lno lpe Bno Bpe + 1 ≤ L40MS.rk lpo lno lpe)) ||
        isM lpo lno lpe Bno Bpe
  | .N (.D _ _ _ _) => false
  | .C al I =>
      qvR lpo lno lpe al.val && qvR lpo lno lpe (L40MSQ.beta lpe al.val I) &&
        decide (al.val + 4 ≤ L40MSQ.beta lpe al.val I)

/-- The vertices of `Q(SR, w)`. -/
def rverts : Finset (L40MSQ.QVx lpo.length lno.length lpe.length (L40MS.rk lpo lno lpe + 1)) :=
  Finset.univ.filter (fun x => isRVx lpo lno lpe x = true)

/-- `Q(SR, w)`: -/
def QMSR : Finset (Finset (L40MSQ.QVx lpo.length lno.length lpe.length (L40MS.rk lpo lno lpe + 1))) :=
  (rverts lpo lno lpe).powerset.filter
    (fun σ => ∀ x ∈ σ, ∀ x' ∈ σ, x ≠ x' → L40MSQ.qadj lpo lno lpe x x' = true)

/-- PO and NO lengths odd, PE lengths even and positive, `a` odd,
`b` even, `c ≥ 1`. -/
def IsMSRRow : Prop :=
  (∀ x ∈ lpo, x % 2 = 1) ∧ (∀ x ∈ lno, x % 2 = 1) ∧ (∀ x ∈ lpe, x % 2 = 0 ∧ 0 < x) ∧ lpo.length % 2 = 1 ∧
    lno.length % 2 = 0 ∧ 1 ≤ lpe.length

def MSRQ : Prop :=
  ∀ (lpo lno lpe : List ℕ), IsMSRRow lpo lno lpe →
    F1.IsPure (QMSR lpo lno lpe) ∧ F1.IsCM (QMSR lpo lno lpe) ∧
      F1.dim (QMSR lpo lno lpe) =
        (((lpo.length - 1) / 2 : ℕ) : ℤ) + ((lno.length / 2 : ℕ) : ℤ) + (lpe.length : ℤ) - 1

end L40MSR
