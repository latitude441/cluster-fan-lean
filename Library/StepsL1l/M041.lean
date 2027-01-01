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
public import Library.StepsL1l.M034

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace DNM4B

open DNM1 DNM2 DNM4A

/-- The colour of a diameter `D(v, col)` (`0` for a chord pair; not used there). -/
def dcol : PE → ℕ
  | .P _ _ => 0
  | .D _ c => c

/-- The label (a full signed set, as a `{-1, 1}` vector) of the side `s` of a diameter with vertex vector `y`: `y` on
the representative side, `-y` on the antipodal side. -/
def labD {n : ℕ} (y : Vec n) (s : Bool) : Vec n :=
  fun i => (if s then -1 else 1) * y i

def L1D (n : ℕ) (f : Finset PE) (y : PE → Vec n) : Prop :=
  L1 n (f.filter fun E => isChord E = true) y ∧
    ∀ E ∈ f, isChord E = false → ∀ i, y E i = 1 ∨ y E i = -1

/-- The diameters of `f` have one colour: `f` holds a diameter, and any two diameters of `f` have the same colour. -/
def oneCol (f : Finset PE) : Prop :=
  (∃ E ∈ f, isChord E = false) ∧
    ∀ E ∈ f, ∀ E' ∈ f, isChord E = false → isChord E' = false → dcol E = dcol E'

/-- The sector of the edge `j`: the edges `j' < 2n` on the same side as `j` of every diameter of `f`. -/
def sector (n : ℕ) (f : Finset PE) (j : ℕ) : Finset ℕ :=
  (Finset.range (2 * n)).filter fun j' =>
    ∀ E ∈ f, isChord E = false → ∀ s : Bool, (j ∈ far n E s ↔ j' ∈ far n E s)

/-- The letter `σ e_i` lies in the label of the sector of the edge `j`: every side `s` of every diameter `E` of `f`
that contains the edge `j` has the label entry `σ` at `i`. -/
def secHas (n : ℕ) (f : Finset PE) (y : PE → Vec n) (j : ℕ) (i : Fin n) (σ : ℤ) : Prop :=
  ∀ E ∈ f, isChord E = false → ∀ s : Bool, j ∈ far n E s → labD (y E) s i = σ

/-- The label of the sector of the edge `j` as a set of letters (`(i, false)` is `+e_i`, `(i, true)` is `-e_i`): -/
def secLab (n : ℕ) (f : Finset PE) (y : PE → Vec n) (j : ℕ) : Finset (Fin n × Bool) :=
  Finset.univ.filter fun l =>
    ∀ E ∈ f, isChord E = false → ∀ s : Bool, j ∈ far n E s → labD (y E) s l.1 = (if l.2 then -1 else 1)

/-- **(S)**: if the diameters of `f` have one colour, every sector has as many label letters as edges. -/
def condS (n : ℕ) (f : Finset PE) (y : PE → Vec n) : Prop :=
  oneCol f → ∀ j < 2 * n, (secLab n f y j).card = (sector n f j).card

/-- **(C)**: if the diameters of `f` have one colour, every chord of `f` (side `s` of a chord pair `E`) whose far side
lies in the sector of the edge `j` has its label in the sector label. -/
def condC (n : ℕ) (f : Finset PE) (y : PE → Vec n) : Prop :=
  oneCol f → ∀ j < 2 * n, ∀ E ∈ f, isChord E = true → ∀ s : Bool, far n E s ⊆ sector n f j →
    ∀ i, lab (y E) s i ≠ 0 → secHas n f y j i (lab (y E) s i)

/-- **(B)**: if `f` holds both colours `D(v, 0)`, `D(v, 1)` of one diameter, then on one side `s` their labels agree
except at exactly one coordinate `k`, where they are opposite, and every chord of `f` with far side in the side `t`
of the diameter has its label in the common part (`k` removed) of the label of that side. -/
def condB (n : ℕ) (f : Finset PE) (y : PE → Vec n) : Prop :=
  ∀ v : ℕ, PE.D v 0 ∈ f → PE.D v 1 ∈ f → ∃ s : Bool, ∃ k : Fin n,
    labD (y (PE.D v 0)) s k = -labD (y (PE.D v 1)) s k ∧
      (∀ i, i ≠ k → labD (y (PE.D v 0)) s i = labD (y (PE.D v 1)) s i) ∧
      ∀ E ∈ f, isChord E = true → ∀ s' t : Bool, far n E s' ⊆ far n (PE.D v 0) t →
        ∀ i, lab (y E) s' i ≠ 0 → i ≠ k ∧ lab (y E) s' i = labD (y (PE.D v 0)) t i

/-- The number of minus signs (negative entries) of a vector. -/
def nneg {n : ℕ} (v : Vec n) : ℕ := (Finset.univ.filter fun i => v i < 0).card

/-- for every diameter of `f`, the label of its representative side has as many minus signs, mod 2, as the
frame `xtwo n E`. -/
def condL3 (n : ℕ) (f : Finset PE) (y : PE → Vec n) : Prop :=
  ∀ E ∈ f, isChord E = false → nneg (y E) % 2 = nneg (xtwo n E) % 2

/-- for every `n ≥ 4`, every compatible set `f` of polygon elements (chord pairs
and diameters) and every assignment `y`, the configuration `{(Θ E, y E) : -/
def VECD : Prop :=
  DNM1.BIJ → DNM2.POLYS → DNM4A.FZD → ∀ n : ℕ, 4 ≤ n → ∀ f : Finset PE, f ⊆ polyElems n →
    IsCompat n f → ∀ y : PE → Vec n,
      (IsFace n (cfg n f y) ↔
        L1D n f y ∧ L2 n (f.filter fun E => isChord E = true) y ∧ condS n f y ∧ condC n f y ∧
          condB n f y ∧ condL3 n f y)

end DNM4B
