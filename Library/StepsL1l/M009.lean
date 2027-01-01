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

namespace L40VVQ

/-- The vertices of `Q(SR, w)` for `a` PO, `b` NO, `c` PE coordinates and `α < N` (before the validity filter): -/
inductive VVx (a b c N : ℕ) where
  | N (v : L40MS.MVx a b c)
  | C (al : Fin N) (I : Fin c → Option (Bool × Bool))
  deriving DecidableEq, Fintype

/-- this one comes from an enumeration. -/
noncomputable instance (a b c N : ℕ) : LinearOrder (VVx a b c N) :=
  LinearOrder.lift' (Fintype.equivFin (VVx a b c N)) (Fintype.equivFin (VVx a b c N)).injective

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

/-- A quarter vertex (VV): one of `0, 2, ..., n`. -/
def qv (x : ℕ) : Bool := decide (x % 2 = 0 ∧ x ≤ L40MS.rk lpo lno lpe)

/-- `‖U‖`, the total length of the PE cycles of `U`. -/
def capU (I : Fin lpe.length → Option (Bool × Bool)) : ℕ :=
  ∑ u, if (I u).isSome then lpe.get u else 0

/-- `β = α + ‖U‖ + 2` of the cap `(α, I)`. -/
def beta (al : ℕ) (I : Fin lpe.length → Option (Bool × Bool)) : ℕ := al + capU lpe I + 2

/-- The validity of a vertex (the VV rule table). -/
def isVx : VVx lpo.length lno.length lpe.length (L40MS.rk lpo lno lpe + 1) → Bool
  | .N (.F Apo Ape) =>
      qv lpo lno lpe (L40MS.levF lpo lpe Apo Ape) && decide (2 ≤ L40MS.levF lpo lpe Apo Ape) &&
        decide (L40MS.levF lpo lpe Apo Ape + 1 ≤ L40MS.rk lpo lno lpe)
  | .N (.T Bno Bpe) =>
      qv lpo lno lpe (L40MS.rk lpo lno lpe - L40MS.levT lno lpe Bno Bpe) &&
        decide (2 ≤ L40MS.levT lno lpe Bno Bpe) && decide (L40MS.levT lno lpe Bno Bpe + 1 ≤ L40MS.rk lpo lno lpe)
  | .N (.D Ppo Ppe Qno Qpe) =>
      decide (∀ k, (Ppo k).isSome = true) && decide (∀ k, (Qno k).isSome = true) &&
        decide (∀ u, (Ppe u).isSome ≠ (Qpe u).isSome) && qv lpo lno lpe (L40MS.tau lpo lpe Ppo Ppe)
  | .C al I =>
      qv lpo lno lpe al.val && qv lpo lno lpe (beta lpe al.val I) && decide (al.val + 4 ≤ beta lpe al.val I)

/-- The rules between cuts and D-vertices (caps left out), one direction of each kind of pair. -/
def rule : L40MS.MVx lpo.length lno.length lpe.length → L40MS.MVx lpo.length lno.length lpe.length → Bool
  | .F Apo Ape, .F Apo' Ape' =>
      !decide (L40MS.levF lpo lpe Apo Ape = L40MS.levF lpo lpe Apo' Ape') &&
        ((L40MS.incl Apo Apo' && L40MS.incl Ape Ape') || (L40MS.incl Apo' Apo && L40MS.incl Ape' Ape))
  | .T Bno Bpe, .T Bno' Bpe' =>
      !decide (L40MS.levT lno lpe Bno Bpe = L40MS.levT lno lpe Bno' Bpe') &&
        ((L40MS.incl Bno Bno' && L40MS.incl Bpe Bpe') || (L40MS.incl Bno' Bno && L40MS.incl Bpe' Bpe))
  | .F Apo Ape, .T Bno Bpe =>
      decide (L40MS.levF lpo lpe Apo Ape + L40MS.levT lno lpe Bno Bpe ≤ L40MS.rk lpo lno lpe) && L40MS.disj Ape Bpe
  | .D Ppo Ppe _ _, .F Apo Ape =>
      decide (L40MS.levF lpo lpe Apo Ape ≤ L40MS.tau lpo lpe Ppo Ppe) && L40MS.incl Apo Ppo && L40MS.incl Ape Ppe
  | .D Ppo Ppe Qno Qpe, .T Bno Bpe =>
      decide (L40MS.tau lpo lpe Ppo Ppe ≤ L40MS.rk lpo lno lpe - L40MS.levT lno lpe Bno Bpe) &&
        L40MS.incl Bno Qno && L40MS.incl Bpe Qpe
  | .D Ppo Ppe Qno Qpe, .D Ppo' Ppe' Qno' Qpe' =>
      (decide (L40MS.tau lpo lpe Ppo Ppe < L40MS.tau lpo lpe Ppo' Ppe') && L40MS.incl Ppo Ppo' &&
          L40MS.incl Ppe Ppe' && L40MS.incl Qno' Qno && L40MS.incl Qpe' Qpe) ||
        (decide (L40MS.tau lpo lpe Ppo Ppe = 0) && decide (L40MS.tau lpo lpe Ppo' Ppe' = 0) &&
          decide (∃ k, lno.get k = 1 ∧ Qno k ≠ Qno' k ∧ ∀ k', k' ≠ k → Qno k' = Qno' k') &&
            decide (Ppo = Ppo') && decide (Ppe = Ppe') && decide (Qpe = Qpe')) ||
        (decide (L40MS.tau lpo lpe Ppo Ppe = L40MS.rk lpo lno lpe) &&
          decide (L40MS.tau lpo lpe Ppo' Ppe' = L40MS.rk lpo lno lpe) &&
          decide (∃ k, lpo.get k = 1 ∧ Ppo k ≠ Ppo' k ∧ ∀ k', k' ≠ k → Ppo k' = Ppo' k') &&
            decide (Ppe = Ppe') && decide (Qno = Qno') && decide (Qpe = Qpe'))
  | _, _ => false

/-- The rules between the cap `(α, I)` and a cut or D-vertex: F-cap, T-cap (`p_T = n - L`, the corrected outside
rule with "`B` avoids `U`"), D-cap. -/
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

/-- The edges of `Q(SR, w)` (symmetric). -/
def qadj : VVx lpo.length lno.length lpe.length (L40MS.rk lpo lno lpe + 1) →
    VVx lpo.length lno.length lpe.length (L40MS.rk lpo lno lpe + 1) → Bool
  | .N v, .N v' => rule lpo lno lpe v v' || rule lpo lno lpe v' v
  | .C al I, .N v => capN lpo lno lpe al.val I v
  | .N v, .C al I => capN lpo lno lpe al.val I v
  | .C al I, .C al' I' => capcap lpe al.val I al'.val I'

/-- The vertices of `Q(SR, w)`. -/
def qverts : Finset (VVx lpo.length lno.length lpe.length (L40MS.rk lpo lno lpe + 1)) :=
  Finset.univ.filter (fun x => isVx lpo lno lpe x = true)

/-- `Q(SR, w)`: the flag complex of the graph `qadj` on `qverts`. -/
def QVV : Finset (Finset (VVx lpo.length lno.length lpe.length (L40MS.rk lpo lno lpe + 1))) :=
  (qverts lpo lno lpe).powerset.filter (fun σ => ∀ x ∈ σ, ∀ x' ∈ σ, x ≠ x' → qadj lpo lno lpe x x' = true)

/-- The VV rows with `e = 0` and `a, b ≥ 2`: PO and NO lengths odd, PE lengths even and positive, `a` and `b` even
with `a, b ≥ 2`. -/
def IsVVRow : Prop :=
  (∀ x ∈ lpo, x % 2 = 1) ∧ (∀ x ∈ lno, x % 2 = 1) ∧ (∀ x ∈ lpe, x % 2 = 0 ∧ 0 < x) ∧ lpo.length % 2 = 0 ∧
    2 ≤ lpo.length ∧ lno.length % 2 = 0 ∧ 2 ≤ lno.length

/-- **VVQ.** For every VV row with `e = 0`, `a, b ≥ 2`, `Q(SR, w)` is pure and CM over `ℤ` of dimension
`a/2 + b/2 + c`. -/
def VVQ : Prop :=
  ∀ (lpo lno lpe : List ℕ), IsVVRow lpo lno lpe →
    F1.IsPure (QVV lpo lno lpe) ∧ F1.IsCM (QVV lpo lno lpe) ∧
      F1.dim (QVV lpo lno lpe) = ((lpo.length / 2 : ℕ) : ℤ) + ((lno.length / 2 : ℕ) : ℤ) + (lpe.length : ℤ)

end L40VVQ
