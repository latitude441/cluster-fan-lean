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
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Even
public import Library.Base002.CoxGeomRep

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F36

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

/-- The Coxeter graph of `M`: vertices `B`, `i ~ j` iff `i ≠ j` and `m_ij ≠ 2` (i.e. `m_ij ≥ 3` or
`m_ij = ∞`, encoded `0`). -/
def coxeterGraph (M : CoxeterMatrix B) : SimpleGraph B :=
  SimpleGraph.fromRel fun i j => M i j ≠ 2

/-- The simple root `α_i`: the `i`-th basis vector of `B →₀ ℝ`. -/
noncomputable def simpleRoot (i : B) : B →₀ ℝ :=
  Finsupp.single i 1

/-- The roots `Φ = {σ(w) α_i : w ∈ W, i ∈ B}` of the geometric representation `σ`. -/
def roots (cs : CoxeterSystem M W) : Set (B →₀ ℝ) :=
  {β | ∃ (w : W) (i : B), CoxeterSystem.geometricRepresentation cs w (simpleRoot i) = β}

/-- `M` is irreducible: the index set `B` is nonempty and the Coxeter graph (`i ~ j` iff `i ≠ j` and
`M i j ≠ 2`) is connected. -/
def IsIrreducible (M : CoxeterMatrix B) : Prop :=
  Nonempty B ∧ (coxeterGraph M).Connected

end Roots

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

/-- a solution `x` of `x - c x = a`, chosen by
`Classical.epsilon`. -/
noncomputable def xv [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : B →₀ ℝ :=
  Classical.epsilon fun x : B →₀ ℝ =>
    x - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x = a

end CPF

section Restrict

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The Coxeter matrix `M|_K` on the subtype `K`: the labels `M i j`, `i, j ∈ K`, unchanged. -/
def restrictMatrix (M : CoxeterMatrix B) (K : Set B) : CoxeterMatrix K where
  M := M.M.submatrix Subtype.val Subtype.val
  isSymm := M.isSymm.submatrix _
  diagonal i := M.diagonal i
  off_diagonal i i' h := M.off_diagonal i i' (Subtype.val_injective.ne h)

end Restrict

section ChebDefs

variable {B : Type*}

/-- The cosine is taken of `π / M t s` with the
same reading of `M t s = 0` as `geometricForm` (`cos 0 = 1`), so `B(α_t, α_s) = -chebN M t s` for `t ≠ s`. -/
noncomputable def chebN [DecidableEq B] (M : CoxeterMatrix B) : Matrix B B ℝ :=
  Matrix.of fun t s => if t = s then 0 else Real.cos (Real.pi / M t s)

end ChebDefs

section HoleDefs

variable {B : Type*}

/-- The tree path `[s, t]` as the geodesic node set `{v : in a tree it is the node set of the path). -/
noncomputable def pathSet [Fintype B] (M : CoxeterMatrix B) (s t : B) : Finset B :=
  Finset.univ.filter fun v =>
    (coxeterGraph M).dist s v + (coxeterGraph M).dist v t = (coxeterGraph M).dist s t

open Classical in
/-- `π(s, t)`: pi(s,t) := prod of a_e over the tree path [s,t]". `π(s, s) = 1` (empty product). -/
noncomputable def pathWeight [Fintype B] (M : CoxeterMatrix B) (s t : B) : ℝ :=
  ∏ p ∈ (pathSet M s t ×ˢ pathSet M s t).filter
      (fun p => (coxeterGraph M).Adj p.1 p.2 ∧ (coxeterGraph M).dist s p.1 + 1 = (coxeterGraph M).dist s p.2),
    2 * Real.cos (Real.pi / M p.1 p.2)

/-- the determinant of
the `X × X` matrix with entries `(1 + z²) δ_uv - 2 N_uv z`. `detPoly M ∅ = 1`. -/
noncomputable def detPoly [DecidableEq B] (M : CoxeterMatrix B) (X : Finset B) : Polynomial ℝ :=
  Matrix.det (Matrix.of fun u v : X =>
    (if u = v then 1 + Polynomial.X ^ 2 else 0) - Polynomial.C (2 * chebN M u v) * Polynomial.X)

noncomputable def holeRho [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) (s t : B) (l : ℤ) : ℝ :=
  if l < 0 then 0 else
    PowerSeries.coeff (2 * l.toNat)
      ((detPoly M (Finset.univ \ pathSet M s t) : PowerSeries ℝ) * (detPoly M Finset.univ : PowerSeries ℝ)⁻¹)

end HoleDefs

section FacetDefs

variable {V : Type*} [DecidableEq V]

/-- every facet of the finite family
`facets` meets `U` in the same number of vertices. -/
def CountU1 (facets : Finset (Finset V)) (U : Finset V) : Prop :=
  ∃ c : ℕ, ∀ φ ∈ facets, (φ ∩ U).card = c

/-- every facet meets
`D` in the same number `c_D` of vertices, and every facet meets `U` in at most `c_D + 1` vertices (the library's
`c_D ≥ c - 1`, written without natural subtraction). -/
def CountU2 (facets : Finset (Finset V)) (U D : Finset V) : Prop :=
  ∃ cD : ℕ, (∀ φ ∈ facets, (φ ∩ D).card = cD) ∧ ∀ φ ∈ facets, (φ ∩ U).card ≤ cD + 1

/-- every facet contains exactly one vertex of `U \ D`. -/
def IsTransversal (facets : Finset (Finset V)) (U D : Finset V) : Prop :=
  ∀ φ ∈ facets, (φ ∩ (U \ D)).card = 1

/-- "(I) := m(phi) <= 1 for every phi": every facet contains at most one vertex of
`U \ D`. -/
def CondI (facets : Finset (Finset V)) (U D : Finset V) : Prop :=
  ∀ φ ∈ facets, (φ ∩ (U \ D)).card ≤ 1

end FacetDefs

section BallDef

variable {B : Type*}

/-- The ball `B_l([s, t]) = {x : the nodes at Coxeter-graph distance at most `l` from some node of the path `[s, t] = pathSet M s t`. -/
noncomputable def ballSet [Fintype B] (M : CoxeterMatrix B) (s t : B) (l : ℕ) : Finset B :=
  Finset.univ.filter fun x => ∃ p ∈ pathSet M s t, (coxeterGraph M).dist p x ≤ l

end BallDef

section CrystDef

variable {B : Type*}

/-- "W is crystallographic: ... the Cartan entries
2B(alpha_s, alpha_t)/B(alpha_t, alpha_t) are then in {0, -1, -2, -3} and Z Pi is W-stable"; there are positive root lengths `ℓ` such that every Cartan entry of the rescaled simple
roots `ℓ_i α_i`, `2 B(ℓ_i α_i, ℓ_j α_j) / B(ℓ_j α_j, ℓ_j α_j) = 2 ℓ_i B(α_i, α_j) / ℓ_j`, is an integer. -/
def IsCryst (M : CoxeterMatrix B) : Prop :=
  ∃ ℓ : B → ℝ, (∀ i, 0 < ℓ i) ∧ ∀ i j, ∃ k : ℤ,
    2 * ℓ i * CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = k * ℓ j

end CrystDef

end F36
