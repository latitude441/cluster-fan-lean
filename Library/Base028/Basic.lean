/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Parts of this file are changed copies from the Tau Ceti project (github.com/TauCetiProject/TauCeti), under the Apache License 2.0,
Copyright (c) 2026 The Tau Ceti contributors. -/
module

public import Library.Base001.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Coxeter.Inversion
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.NoncommProd
public import Library.Base002.CoxGeomRep

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F28

section GeomRep

open Real

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

/-! ### The canonical bilinear form -/

/-- **The canonical bilinear form of a Coxeter matrix** on the free real vector space on the
index set: the symmetric form whose Gram matrix in the basis of simple roots has entries
`-cos (π / M i i')`. The diagonal entries are `-cos π = 1`, and a pair of indices with no
relation between them (`M i i' = 0`, read as `∞`) contributes `-cos 0 = -1`. -/
noncomputable def geometricForm : LinearMap.BilinForm ℝ (B →₀ ℝ) :=
  Finsupp.linearCombination ℝ fun i ↦
    Finsupp.linearCombination ℝ fun i' ↦ -cos (π / M i i')

/-! ### The simple reflections -/

/-- **The simple reflection of the geometric representation** attached to an index `i`: the
reflection `v ↦ v - 2 B(αᵢ, v) αᵢ` of the free real vector space on the index set in the
hyperplane orthogonal to the `i`-th simple root `αᵢ`, for the canonical form `B`. -/
noncomputable def geometricReflection (i : B) : Module.End ℝ (B →₀ ℝ) :=
  LinearMap.id -
    (LinearMap.toSpanSingleton ℝ (B →₀ ℝ) (Finsupp.single i 1)).comp
      ((2 : ℝ) • geometricForm M (Finsupp.single i 1))

/-- **The simple reflections of the geometric representation satisfy the Coxeter relations.** -/
theorem isLiftable_geometricReflection : M.IsLiftable (geometricReflection M) := by
  exact F2.CoxGeom.CoxeterMatrix.isLiftable_geometricReflection M

end CoxeterMatrix

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- **The standard geometric representation of a Coxeter system**: the representation of `W` on
the free real vector space on the index set in which the `i`-th simple reflection acts as the
reflection `v ↦ v - 2 B(αᵢ, v) αᵢ` in the hyperplane orthogonal to the `i`-th simple root, for
the canonical bilinear form `B = CoxeterMatrix.geometricForm M`.

The Coxeter relations hold, but for three different reasons. At `i = i'` the entry is `1` and the
relation says that a reflection is an involution. For `i ≠ i'` with `M i i'` nonzero, hence at least
two (an off-diagonal entry is never `1`), the plane spanned by the two simple roots is Euclidean and
the two reflections compose to the rotation through `2 π / M i i'`, whose `M i i'`-th power is the
identity. For `i ≠ i'` with
`M i i' = 0`, read as `∞`, that plane is instead degenerate and the composite is a shear, of
infinite order; there the relation to be checked is the vacuous `(σᵢ σᵢ')^0 = 1`. -/
noncomputable def geometricRepresentation : Representation ℝ W (B →₀ ℝ) :=
  cs.lift ⟨CoxeterMatrix.geometricReflection M, CoxeterMatrix.isLiftable_geometricReflection M⟩

end CoxeterSystem

end GeomRep

section Roots

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The simple root `α_i`: the `i`-th basis vector of `B →₀ ℝ`. -/
noncomputable def simpleRoot (i : B) : B →₀ ℝ :=
  Finsupp.single i 1

/-- The roots `Φ = {σ(w) α_i : w ∈ W, i ∈ B}` of the geometric representation `σ`. -/
def roots (cs : CoxeterSystem M W) : Set (B →₀ ℝ) :=
  {β | ∃ (w : W) (i : B), CoxeterSystem.geometricRepresentation cs w (simpleRoot i) = β}

/-- `v` is nonnegative: every coefficient of `v` in the basis of simple roots is `≥ 0`. -/
def IsNonneg (v : B →₀ ℝ) : Prop :=
  ∀ i, 0 ≤ v i

/-- The positive roots `Φ⁺`: the roots with all coefficients `≥ 0`. -/
def positiveRoots (cs : CoxeterSystem M W) : Set (B →₀ ℝ) :=
  {β | β ∈ roots cs ∧ IsNonneg β}

end Roots

section Graphs

/-- The Coxeter graph of `M`: vertices `B`, `i ~ j` iff `i ≠ j` and `M i j ≠ 2` (an entry `0`, read as
`∞`, is an edge). -/
def coxeterGraph {B : Type*} (M : CoxeterMatrix B) : SimpleGraph B :=
  SimpleGraph.fromRel fun i j => M i j ≠ 2

end Graphs

section Paths

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `x` is a simple-bond path: distinct nodes `x 0, x 1, …`, label `3` between consecutive nodes and
label `2` between non-consecutive ones. -/
def IsLabel3Path (M : CoxeterMatrix B) {n : ℕ} (x : Fin n → B) : Prop :=
  Function.Injective x ∧
    (∀ k l : Fin n, (k : ℕ) + 1 = l → M (x k) (x l) = 3) ∧
    ∀ k l : Fin n, k ≠ l → (k : ℕ) + 1 ≠ l → (l : ℕ) + 1 ≠ k → M (x k) (x l) = 2

end Paths

section NewDefs

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `t_e = ∏_{i ∈ I_e} s_i`, `I_e = {i | c i = e}`: -/
noncomputable def tElt [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool) (e : Bool) : W :=
  cs.wordProd (Finset.univ.filter (fun i => c i = e)).toList

noncomputable def aprRoots (cs : CoxeterSystem M W) : Set (B →₀ ℝ) :=
  positiveRoots cs ∪ Set.range (fun i => -simpleRoot i)

open Classical in
/--
a classical `if` on `V = B →₀ ℝ`. -/
noncomputable def tau [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool) (e : Bool) (α : B →₀ ℝ) :
    B →₀ ℝ :=
  if ∃ i, c i ≠ e ∧ α = -simpleRoot i then α
  else CoxeterSystem.geometricRepresentation cs (tElt cs c e) α

noncomputable def epsForm [Fintype B] (c : B → Bool) (u v : B →₀ ℝ) : ℝ :=
  ∑ i, (if c i then (1 : ℝ) else -1) * u i * v i

noncomputable def fzD [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool) (α β : B →₀ ℝ) : ℝ :=
  max (max (epsForm c α (tau cs c true β)) (epsForm c (tau cs c true α) β)) 0

/-- the nodes `p s` at the odd (0-based) positions `s`, i.e. -/
def b2I {n : ℕ} (p : Fin n → B) : Set B :=
  {i | ∃ s : Fin n, Odd (s : ℕ) ∧ p s = i}

def b2N (M : CoxeterMatrix B) {n : ℕ} (p : Fin n → B) : Set B :=
  {k | k ∉ Set.range p ∧ ∃ i ∈ b2I p, (coxeterGraph M).Adj i k}

noncomputable def b2cStar {n : ℕ} (p : Fin n → B) : B →₀ ℝ :=
  ∑ s, simpleRoot (p s)

open Classical in

noncomputable def b2S [Fintype B] (M : CoxeterMatrix B) {n : ℕ} (p : Fin n → B) : ℝ :=
  ∑ s : Fin n, ∑ k : B,
    if Odd (s : ℕ) ∧ k ∈ b2N M p ∧ (coxeterGraph M).Adj (p s) k then
      4 * Real.cos (Real.pi / M (p s) k) ^ 2
    else 0

noncomputable def b2Fc [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool) {q : ℕ}
    (p : Fin (2 * q + 2) → B) : B →₀ ℝ :=
  CoxeterSystem.geometricRepresentation cs (tElt cs c (c (p 0))) (b2cStar p)

end NewDefs

section Coxeter

variable {B : Type*} {W : Type*} [Group W]

variable {M : CoxeterMatrix B}

/-- A 2-colouring of the index set (`true` = black, `false` = white) whose two colour classes each consist of
pairwise commuting simple reflections. The colouring is data: no node colour is fixed. -/
structure Bicolouring (cs : CoxeterSystem M W) where
  /-- The colour of each index. -/
  colour : B → Bool
  /-- Simple reflections of the same colour commute. -/
  comm : ∀ i j, colour i = colour j → Commute (cs.simple i) (cs.simple j)

/-- The product of the simple reflections of colour `b` (in any order: they commute): `c_b = χ.prod true`,
`c_w = χ.prod false`. -/
noncomputable def Bicolouring.prod [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) : W :=
  (Finset.univ.filter (fun i => χ.colour i = b)).noncommProd cs.simple
    (fun i hi j hj _ => χ.comm i j
      ((Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2.trans
        (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2.symm))

end Coxeter

section CPF

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- JV (9): `S` fixes `-Π_w`;
`S(±β) = ∓β` for `β ∈ Π_b`; `S(α) = c_b(α)` for `α ∈ Φ⁺ \ Π_b`. On `V \ Φ_{≥-1}` the last branch applies
(`v ↦ c_b v`); nothing uses those values. -/
noncomputable def Sphi [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : B →₀ ℝ :=
  if ∃ i, χ.colour i = false ∧ a = -simpleRoot i then a
  else if ∃ i, χ.colour i = true ∧ (a = simpleRoot i ∨ a = -simpleRoot i) then -a
  else CoxeterSystem.geometricRepresentation cs (χ.prod true) a

/-- a solution `x` of `x - c x = a`, chosen by
`Classical.epsilon`. -/
noncomputable def xv [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : B →₀ ℝ :=
  Classical.epsilon fun x : B →₀ ℝ =>
    x - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x = a

end CPF

section NewF28

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- renaming the colours exchanges tau_b, tau_w"; black and white are exchanged, `colour i := !χ.colour i`. The colour classes are the same
two sets, so the commutation field is `χ`'s. -/
def Bicolouring.swap {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Bicolouring cs where
  colour := fun i => !χ.colour i
  comm := fun i j h => χ.comm i j (Bool.not_inj h)

end NewF28

end F28
