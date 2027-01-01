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
public import Library.StepsL1l.M006

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace L40EEQ

variable (lpo lno lpe lne : List ℕ)

/-- `n`, the rank (the NE cycles included). -/
def rk : ℕ := lpo.sum + lno.sum + lpe.sum + lne.sum

/-- A quarter vertex (EE): one of `1, 3, ..., n - 1`. -/
def qv (x : ℕ) : Bool := decide (x % 2 = 1 ∧ x + 1 ≤ rk lpo lno lpe lne)

/-- The validity of a vertex (the EE rule table): F-cuts, T-cuts and caps; never a D-vertex. -/
def isEVx : L40MSQ.QVx lpo.length lno.length lpe.length (rk lpo lno lpe lne + 1) → Bool
  | .N (.F Apo Ape) =>
      qv lpo lno lpe lne (L40MS.levF lpo lpe Apo Ape) && decide (2 ≤ L40MS.levF lpo lpe Apo Ape) &&
        decide (L40MS.levF lpo lpe Apo Ape + 1 ≤ rk lpo lno lpe lne)
  | .N (.T Bno Bpe) =>
      qv lpo lno lpe lne (rk lpo lno lpe lne - L40MS.levT lno lpe Bno Bpe) &&
        decide (2 ≤ L40MS.levT lno lpe Bno Bpe) && decide (L40MS.levT lno lpe Bno Bpe + 1 ≤ rk lpo lno lpe lne)
  | .N (.D _ _ _ _) => false
  | .C al I =>
      qv lpo lno lpe lne al.val && qv lpo lno lpe lne (L40MSQ.beta lpe al.val I) &&
        decide (al.val + 4 ≤ L40MSQ.beta lpe al.val I)

/-- The rules between cuts, one direction of each kind of pair (F-F, T-T, F-T). -/
def nrule : L40MS.MVx lpo.length lno.length lpe.length → L40MS.MVx lpo.length lno.length lpe.length → Bool
  | .F Apo Ape, .F Apo' Ape' =>
      !decide (L40MS.levF lpo lpe Apo Ape = L40MS.levF lpo lpe Apo' Ape') &&
        ((L40MS.incl Apo Apo' && L40MS.incl Ape Ape') || (L40MS.incl Apo' Apo && L40MS.incl Ape' Ape))
  | .T Bno Bpe, .T Bno' Bpe' =>
      !decide (L40MS.levT lno lpe Bno Bpe = L40MS.levT lno lpe Bno' Bpe') &&
        ((L40MS.incl Bno Bno' && L40MS.incl Bpe Bpe') || (L40MS.incl Bno' Bno && L40MS.incl Bpe' Bpe))
  | .F Apo Ape, .T Bno Bpe =>
      decide (L40MS.levF lpo lpe Apo Ape + L40MS.levT lno lpe Bno Bpe ≤ rk lpo lno lpe lne) && L40MS.disj Ape Bpe
  | _, _ => false

/-- The edges between cuts (symmetric). -/
def nadj (x x' : L40MS.MVx lpo.length lno.length lpe.length) : Bool :=
  nrule lpo lno lpe lne x x' || nrule lpo lno lpe lne x' x

/-- The rules between the cap `(α, I)` and a cut: F-cap, T-cap (`p_T = n - L`). -/
def capE (al : ℕ) (I : Fin lpe.length → Option (Bool × Bool)) :
    L40MS.MVx lpo.length lno.length lpe.length → Bool
  | .F Apo Ape =>
      (decide (L40MS.levF lpo lpe Apo Ape ≤ al) && L40MSQ.avoids I Ape) ||
        (decide (L40MSQ.beta lpe al I ≤ L40MS.levF lpo lpe Apo Ape) && L40MSQ.orientIn I Ape)
  | .T Bno Bpe =>
      (decide (L40MSQ.beta lpe al I ≤ rk lpo lno lpe lne - L40MS.levT lno lpe Bno Bpe) && L40MSQ.avoids I Bpe) ||
        (decide (rk lpo lno lpe lne - L40MS.levT lno lpe Bno Bpe ≤ al) && L40MSQ.halfIn I Bpe)
  | .D _ _ _ _ => false

/-- The edges of `Q(S, w)` (symmetric). -/
def eadj : L40MSQ.QVx lpo.length lno.length lpe.length (rk lpo lno lpe lne + 1) →
    L40MSQ.QVx lpo.length lno.length lpe.length (rk lpo lno lpe lne + 1) → Bool
  | .N v, .N v' => nadj lpo lno lpe lne v v'
  | .C al I, .N v => capE lpo lno lpe lne al.val I v
  | .N v, .C al I => capE lpo lno lpe lne al.val I v
  | .C al I, .C al' I' => L40MSQ.capcap lpe al.val I al'.val I'

/-- The vertices of `Q(S, w)`. -/
def everts : Finset (L40MSQ.QVx lpo.length lno.length lpe.length (rk lpo lno lpe lne + 1)) :=
  Finset.univ.filter (fun x => isEVx lpo lno lpe lne x = true)

/-- `Q(S, w)`: the flag complex of the graph `eadj` on `everts`. -/
def QEE : Finset (Finset (L40MSQ.QVx lpo.length lno.length lpe.length (rk lpo lno lpe lne + 1))) :=
  (everts lpo lno lpe lne).powerset.filter
    (fun σ => ∀ x ∈ σ, ∀ x' ∈ σ, x ≠ x' → eadj lpo lno lpe lne x x' = true)

/-- The EE rows: PO and NO lengths odd, PE and NE lengths even and positive, `n` even, `b + e` even, `c ≥ 1`. -/
def IsEERow : Prop :=
  (∀ x ∈ lpo, x % 2 = 1) ∧ (∀ x ∈ lno, x % 2 = 1) ∧ (∀ x ∈ lpe, x % 2 = 0 ∧ 0 < x) ∧
    (∀ x ∈ lne, x % 2 = 0 ∧ 0 < x) ∧ rk lpo lno lpe lne % 2 = 0 ∧ (lno.length + lne.length) % 2 = 0 ∧
      1 ≤ lpe.length

/-- **EEQ.** For every EE row, `Q(S, w)` is pure and CM over `ℤ` of dimension `⌊a/2⌋ + ⌊b/2⌋ + c - 2 + [e ≥ 1]`. -/
def EEQ : Prop :=
  ∀ (lpo lno lpe lne : List ℕ), IsEERow lpo lno lpe lne →
    F1.IsPure (QEE lpo lno lpe lne) ∧ F1.IsCM (QEE lpo lno lpe lne) ∧
      F1.dim (QEE lpo lno lpe lne) = ((lpo.length / 2 : ℕ) : ℤ) + ((lno.length / 2 : ℕ) : ℤ) + (lpe.length : ℤ) - 2 +
        (if lne = [] then 0 else 1)

end L40EEQ
