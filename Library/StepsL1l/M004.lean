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
public import Library.StepsL1l.M003

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace L40MS

/-- The vertices of `N(w)` for `a` PO, `b` NO and `c` PE coordinates (before the validity filter `isVx`): an F-cut by
its stable label `A` (PO part, PE part), a T-cut by its antistable label `B` (NO part, PE part), a D-vertex by its
stable `P` (PO part, PE part) and its antistable `Q` (NO part, PE part). -/
inductive MVx (a b c : ℕ) where
  | F (Apo : Fin a → Option Bool) (Ape : Fin c → Option Bool)
  | T (Bno : Fin b → Option Bool) (Bpe : Fin c → Option Bool)
  | D (Ppo : Fin a → Option Bool) (Ppe : Fin c → Option Bool) (Qno : Fin b → Option Bool) (Qpe : Fin c → Option Bool)
  deriving DecidableEq, Fintype

/-- this one comes from an enumeration. -/
noncomputable instance (a b c : ℕ) : LinearOrder (MVx a b c) :=
  LinearOrder.lift' (Fintype.equivFin (MVx a b c)) (Fintype.equivFin (MVx a b c)).injective

/-- The number of letters of a signed set on cycles of lengths `l`. -/
def lsize (l : List ℕ) (σ : Fin l.length → Option Bool) : ℕ :=
  ∑ k, if (σ k).isSome then l.get k else 0

/-- `σ ⊆ ρ` for signed sets: every cycle of `σ` is in `ρ` with the same orientation or half. -/
def incl {k : ℕ} (σ ρ : Fin k → Option Bool) : Bool := decide (∀ u, σ u = none ∨ σ u = ρ u)

/-- No common cycle. -/
def disj {k : ℕ} (σ ρ : Fin k → Option Bool) : Bool := decide (∀ u, σ u = none ∨ ρ u = none)

variable (lpo lno lpe : List ℕ)

/-- `n`, the rank. -/
def rk : ℕ := lpo.sum + lno.sum + lpe.sum

/-- A quarter vertex (MS): one of `1, 3, ..., n`. -/
def qv (x : ℕ) : Bool := decide (x % 2 = 1 ∧ x ≤ rk lpo lno lpe)

/-- `L = |A| + 1` of an F-cut. -/
def levF (Apo : Fin lpo.length → Option Bool) (Ape : Fin lpe.length → Option Bool) : ℕ :=
  lsize lpo Apo + lsize lpe Ape + 1

/-- `L = |B| + 1` of a T-cut. -/
def levT (Bno : Fin lno.length → Option Bool) (Bpe : Fin lpe.length → Option Bool) : ℕ :=
  lsize lno Bno + lsize lpe Bpe + 1

/-- `τ = |P|` of a D-vertex. -/
def tau (Ppo : Fin lpo.length → Option Bool) (Ppe : Fin lpe.length → Option Bool) : ℕ :=
  lsize lpo Ppo + lsize lpe Ppe

/-- The validity of a vertex (the rule table). -/
def isVx : MVx lpo.length lno.length lpe.length → Bool
  | .F Apo Ape =>
      qv lpo lno lpe (levF lpo lpe Apo Ape) && decide (2 ≤ levF lpo lpe Apo Ape) &&
        decide (levF lpo lpe Apo Ape + 1 ≤ rk lpo lno lpe)
  | .T Bno Bpe =>
      qv lpo lno lpe (rk lpo lno lpe - levT lno lpe Bno Bpe) && decide (2 ≤ levT lno lpe Bno Bpe) &&
        decide (levT lno lpe Bno Bpe + 1 ≤ rk lpo lno lpe)
  | .D Ppo Ppe Qno Qpe =>
      decide (∀ k, (Ppo k).isSome = true) && decide (∀ k, (Qno k).isSome = true) &&
        decide (∀ u, (Ppe u).isSome ≠ (Qpe u).isSome) && qv lpo lno lpe (tau lpo lpe Ppo Ppe)

/-- The rules of the rule table (caps left out), one direction of each kind of pair. -/
def rule : MVx lpo.length lno.length lpe.length → MVx lpo.length lno.length lpe.length → Bool
  | .F Apo Ape, .F Apo' Ape' =>
      !decide (levF lpo lpe Apo Ape = levF lpo lpe Apo' Ape') &&
        ((incl Apo Apo' && incl Ape Ape') || (incl Apo' Apo && incl Ape' Ape))
  | .T Bno Bpe, .T Bno' Bpe' =>
      !decide (levT lno lpe Bno Bpe = levT lno lpe Bno' Bpe') &&
        ((incl Bno Bno' && incl Bpe Bpe') || (incl Bno' Bno && incl Bpe' Bpe))
  | .F Apo Ape, .T Bno Bpe =>
      decide (levF lpo lpe Apo Ape + levT lno lpe Bno Bpe ≤ rk lpo lno lpe) && disj Ape Bpe
  | .D Ppo Ppe _ _, .F Apo Ape =>
      decide (levF lpo lpe Apo Ape ≤ tau lpo lpe Ppo Ppe) && incl Apo Ppo && incl Ape Ppe
  | .D Ppo Ppe Qno Qpe, .T Bno Bpe =>
      decide (tau lpo lpe Ppo Ppe ≤ rk lpo lno lpe - levT lno lpe Bno Bpe) && incl Bno Qno && incl Bpe Qpe
  | .D Ppo Ppe Qno Qpe, .D Ppo' Ppe' Qno' Qpe' =>
      (decide (tau lpo lpe Ppo Ppe < tau lpo lpe Ppo' Ppe') && incl Ppo Ppo' && incl Ppe Ppe' && incl Qno' Qno &&
          incl Qpe' Qpe) ||
        (decide (tau lpo lpe Ppo Ppe = rk lpo lno lpe) && decide (tau lpo lpe Ppo' Ppe' = rk lpo lno lpe) &&
          decide (∃ k, lpo.get k = 1 ∧ Ppo k ≠ Ppo' k ∧ ∀ k', k' ≠ k → Ppo k' = Ppo' k') &&
            decide (Ppe = Ppe') && decide (Qno = Qno') && decide (Qpe = Qpe'))
  | _, _ => false

/-- The edges of `N(w)` (symmetric). -/
def adj (x x' : MVx lpo.length lno.length lpe.length) : Bool := rule lpo lno lpe x x' || rule lpo lno lpe x' x

/-- The vertices of `N(w)`. -/
def verts : Finset (MVx lpo.length lno.length lpe.length) :=
  Finset.univ.filter (fun x => isVx lpo lno lpe x = true)

/-- `N(w)`: the flag complex of the graph `adj` on `verts`. -/
def NMS : Finset (Finset (MVx lpo.length lno.length lpe.length)) :=
  (verts lpo lno lpe).powerset.filter (fun σ => ∀ x ∈ σ, ∀ x' ∈ σ, x ≠ x' → adj lpo lno lpe x x' = true)

/-- The MS rows: PO and NO lengths odd, PE lengths even and positive, `a` odd, `b` even with `b ≥ 2`. -/
def IsMSRow : Prop :=
  (∀ x ∈ lpo, x % 2 = 1) ∧ (∀ x ∈ lno, x % 2 = 1) ∧ (∀ x ∈ lpe, x % 2 = 0 ∧ 0 < x) ∧ lpo.length % 2 = 1 ∧
    lno.length % 2 = 0 ∧ 2 ≤ lno.length

def BASEMS : Prop :=
  ∀ (lpo lno lpe : List ℕ), IsMSRow lpo lno lpe →
    F1.IsPure (NMS lpo lno lpe) ∧ F1.IsCM (NMS lpo lno lpe) ∧
      F1.dim (NMS lpo lno lpe) = (((lpo.length - 1) / 2 : ℕ) : ℤ) + ((lno.length / 2 : ℕ) : ℤ) + (lpe.length : ℤ)

end L40MS
