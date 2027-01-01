/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# A complete simplicial fan from pairs of clusters: the three main theorems

Paper: W. J. Cahill, *A complete simplicial fan from pairs of clusters*. This file states its Theorems A, B and C with Mathlib as the only import; `Solution.lean` proves
each statement.

**The question.** Douvropoulos and Josuat-Vergès (*Cluster parking functions*, arXiv:2402.03052) attached to a finite irreducible reflection group `W` a simplicial
complex `CPF(W)`, the complex of *cluster parking functions*. Josuat-Vergès (arXiv:2607.04999) found a dihedral group of automorphisms of it that commute with `W`. For
the symmetric groups he conjectured (Section 8.1 there, without a number) that the faces which a group element composed with a dihedral symmetry maps to themselves,
ordered by inclusion, form a Cohen-Macaulay complex. Theorem C proves this for every finite irreducible `W`.

**The method.** Two copies of `CPF(W)` form one complete simplicial fan in the complexified reflection representation (Theorem A). Its cones do not overlap because of a
sign law for a determinant given by two clusters and an angle (Theorem B). A symmetry of the fan cuts out a smaller complete fan in its fixed space, and Theorem C follows
there.

**Conventions.**
* A finite irreducible reflection group `W` of rank `n` is a finite Coxeter system `cs` with a connected diagram on the finite set `B` of nodes. Its space `V` is `B →₀
  ℝ`, with the simple roots as basis, and `ρ` is its action by reflections (`IsAction`; exactly one exists).
* The diagram has a colouring `χ` with two colours and no edge inside a colour class (`colouring_exists`). The theorems hold for each such `χ`. The class `I_0` of the
  paper has the colour `false`, the class `I_1` the colour `true`.
* `V ⊗ ℂ` is `V × V`: the pairs (real part, imaginary part). So its real dimension is `2n`.
* `h` is the Coxeter number. A *place* of the paper is an almost positive root `b` with an integer `m`, the number of the lift; its *time* is `p(b) + m (h + 2)`, where
  `p(b)` is the position `pos`.
-/

/-! ## The data types (their names are those of the proof library) -/

namespace F16

section

variable {B : Type*} {W : Type*} [Group W]

variable {M : CoxeterMatrix B}

/-- A colouring of the nodes of the diagram with two colours, such that simple reflections of the same colour commute. The class `I_0` of the paper has the colour
`false`, and `I_1` has the colour `true`. -/
structure Bicolouring (cs : CoxeterSystem M W) where
  /-- The colour of each node. -/
  colour : B → Bool
  /-- Simple reflections of the same colour commute. -/
  comm : ∀ i j, colour i = colour j → Commute (cs.simple i) (cs.simple j)

end

/-- A pair `(b, y)` of vectors. The vertices of the complex `CPF(W)` (definition `CPF` below) are the pairs of an almost positive root `b` and a point `y` of the orbit `W
λ_b`. -/
structure CPFVtx (B : Type) where
  /-- The almost positive root `b`. -/
  root : B →₀ ℝ
  /-- The point `y` of the orbit `W λ_b`. -/
  pt : B →₀ ℝ

/-- A linear order on the pairs, by choice. It fixes the signs of the boundary maps; the homology does not depend on it. -/
@[instance_reducible]
noncomputable def CPFVtx.linearOrder (B : Type) : LinearOrder (CPFVtx B) :=
  IsWellOrder.linearOrder WellOrderingRel

/-- A finite set of vertices, seen as one vertex of another complex. -/
structure AtomOf (V : Type*) where
  /-- The set of vertices. -/
  val : Finset V

/-- A linear order on these sets, by choice. -/
@[instance_reducible]
noncomputable def AtomOf.linearOrder (V : Type*) : LinearOrder (AtomOf V) :=
  IsWellOrder.linearOrder WellOrderingRel

end F16

noncomputable section

namespace DoubledFan

open F16

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-! ## Finite simplicial complexes, given by the set of all their faces (the empty face included) -/

section Complexes

variable {V : Type*} [LinearOrder V]

/-- `K` is a simplicial complex: it has the empty face, and each subset of a face is a face. -/
def IsComplex (K : Finset (Finset V)) : Prop := ∅ ∈ K ∧ ∀ s ∈ K, ∀ t, t ⊆ s → t ∈ K

/-- The dimension: the largest number of vertices of a face, minus one. So `dim {∅} = -1`. -/
def dim (K : Finset (Finset V)) : ℤ := ((K.sup Finset.card : ℕ) : ℤ) - 1

/-- The facets: the maximal faces. -/
def facets (K : Finset (Finset V)) : Finset (Finset V) := K.filter (fun s => ∀ t ∈ K, s ⊆ t → s = t)

/-- `K` is pure: all facets have the same dimension. -/
def IsPure (K : Finset (Finset V)) : Prop := ∀ s ∈ facets K, (s.card : ℤ) - 1 = dim K

/-- The subcomplex that `K` induces on the set `A` of vertices. -/
def induced (K : Finset (Finset V)) (A : Finset V) : Finset (Finset V) := K.filter (fun s => s ⊆ A)

/-- The link of the face `s`: the faces `t` that are disjoint from `s` and for which `t ∪ s` is a face. The link of the empty face is `K`. -/
def link (K : Finset (Finset V)) (s : Finset V) : Finset (Finset V) := K.filter (fun t => Disjoint t s ∧ t ∪ s ∈ K)

/-- The vertex set. -/
def verts (K : Finset (Finset V)) : Finset V := (K.biUnion id).filter (fun v => ({v} : Finset V) ∈ K)

/-- The faces of dimension `n`. -/
def faces (K : Finset (Finset V)) (n : ℤ) : Finset (Finset V) := K.filter (fun s => (s.card : ℤ) = n + 1)

/-- The integral chains of degree `n`; in degree `-1` the empty face is the basis. -/
abbrev Chains (K : Finset (Finset V)) (n : ℤ) : Type _ := (faces K n) → ℤ

/-- The sign `(-1)^j` of the vertex number `j` (from `0`) of `s`. -/
def sign (s : Finset V) (v : V) : ℤ := (-1) ^ (s.filter (fun u => u < v)).card

/-- The matrix of the boundary map from degree `m` to degree `n` (used for `m = n + 1`). -/
def bdMatrix (K : Finset (Finset V)) (m n : ℤ) : Matrix (faces K n) (faces K m) ℤ :=
  fun t s => ∑ v ∈ (s : Finset V), if (s : Finset V).erase v = (t : Finset V) then sign s v else 0

/-- The boundary map. -/
def bd (K : Finset (Finset V)) (m n : ℤ) : Chains K m →ₗ[ℤ] Chains K n := (bdMatrix K m n).mulVecLin

/-- The reduced homology over `ℤ` in degree `n`. -/
abbrev homology (K : Finset (Finset V)) (n : ℤ) : Type _ :=
  LinearMap.ker (bd K n (n - 1)) ⧸ (LinearMap.range (bd K (n + 1) n)).comap (LinearMap.ker (bd K n (n - 1))).subtype

/-- The integral cochains. -/
abbrev Cochains (K : Finset (Finset V)) (n : ℤ) : Type _ := Module.Dual ℤ (Chains K n)

/-- The coboundary map from degree `n` to degree `m` (used for `m = n + 1`). -/
def cobd (K : Finset (Finset V)) (n m : ℤ) : Cochains K n →ₗ[ℤ] Cochains K m := (bd K m n).dualMap

/-- The reduced cohomology over `ℤ` in degree `n`. -/
abbrev cohomology (K : Finset (Finset V)) (n : ℤ) : Type _ :=
  LinearMap.ker (cobd K n (n + 1)) ⧸ (LinearMap.range (cobd K (n - 1) n)).comap (LinearMap.ker (cobd K n (n + 1))).subtype

/-- `K` is Cohen-Macaulay over `ℤ`: the link of each face, the empty face included, has no reduced homology below its dimension. -/
def IsCM (K : Finset (Finset V)) : Prop :=
  IsComplex K ∧ ∀ s ∈ K, ∀ i : ℤ, i < dim (link K s) → Subsingleton (homology (link K s) i)

/-- `e` is an isomorphism from the complex `X` to the complex `Y`, given on the vertices. -/
def IsSimpIsoMap {W : Type*} [LinearOrder W] (X : Finset (Finset V)) (Y : Finset (Finset W)) (e : verts X ≃ verts Y) : Prop :=
  (∀ s ∈ X, s ⊆ verts X) ∧ (∀ t ∈ Y, t ⊆ verts Y) ∧
    ∀ s : Finset (verts X), s.map (Function.Embedding.subtype (· ∈ verts X)) ∈ X ↔
      (s.map e.toEmbedding).map (Function.Embedding.subtype (· ∈ verts Y)) ∈ Y

/-- The complexes `X` and `Y` are isomorphic. -/
def SimpIso {W : Type*} [LinearOrder W] (X : Finset (Finset V)) (Y : Finset (Finset W)) : Prop :=
  ∃ e : verts X ≃ verts Y, IsSimpIsoMap X Y e

end Complexes

/-- The geometric realization: the functions `t ≥ 0` on the vertices that are zero outside some face and have the sum `1` on it, with the topology of pointwise
convergence. All complexes here are finite, so this is the usual topology. The realization of `{∅}` is empty. -/
def Realization {A : Type} (K : Finset (Finset A)) : Set (A → ℝ) :=
  {t | (∀ a, 0 ≤ t a) ∧ ∃ s ∈ K, (∀ a, a ∉ s → t a = 0) ∧ ∑ a ∈ s, t a = 1}

/-- The unit sphere of dimension `d`. -/
abbrev Sph (d : ℕ) : Type := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)

/-- `X` is `k`-connected: not empty for `k ≥ -1`, and each map from a sphere of dimension `j` with `0 ≤ j ≤ k` is homotopic to a constant map. There is no condition for
`k ≤ -2`. -/
def IsConn (X : Type) [TopologicalSpace X] (k : ℤ) : Prop :=
  (-1 ≤ k → Nonempty X) ∧ ∀ j : ℕ, (j : ℤ) ≤ k → ∀ f : C(Sph j, X), f.Nullhomotopic

/-- The relation that glues the point `(1, 0, …, 0)` of each of the `k` spheres to one extra point. -/
def glue (d k : ℕ) (a b : Unit ⊕ Fin k × Sph d) : Prop :=
  a = Sum.inl () ∧ ∃ (i : Fin k) (x : Sph d), (x : EuclideanSpace ℝ (Fin (d + 1))) = EuclideanSpace.single 0 1 ∧ b = Sum.inr (i, x)

/-- The wedge of `k` spheres of dimension `d`. For `k = 0` it is a point. -/
def Wedge (d k : ℕ) : Type := Quot (glue d k)

/-- The quotient topology on the wedge. -/
instance Wedge.topology (d k : ℕ) : TopologicalSpace (Wedge d k) := inferInstanceAs (TopologicalSpace (Quot (glue d k)))

/-- `X` is homotopy equivalent to a wedge of finitely many spheres of dimension `d`; the number of spheres can be `0`, and then `X` is contractible. For `d = -1` the
space `X` is empty, because the sphere of dimension `-1` is the empty space. -/
def IsWedge (X : Type) [TopologicalSpace X] (d : ℤ) : Prop :=
  if d < 0 then IsEmpty X else ∃ k : ℕ, Nonempty (ContinuousMap.HomotopyEquiv X (Wedge d.toNat k))

/-- `K` is homotopy Cohen-Macaulay: the link of each face, the empty face included, is `(k - 1)`-connected, `k` its dimension. -/
def IsHCM {V : Type} [LinearOrder V] (K : Finset (Finset V)) : Prop :=
  IsComplex K ∧ ∀ s ∈ K, IsConn ↥(Realization (link K s)) (dim (link K s) - 1)

/-- The common conclusion of Theorem C: `K` is pure, homotopy Cohen-Macaulay and Cohen-Macaulay over `ℤ`, and the link of each face, the empty face included, is homotopy
equivalent to a wedge of spheres of the dimension of the link. -/
def IsGood {V : Type} [LinearOrder V] (K : Finset (Finset V)) : Prop :=
  IsPure K ∧ IsHCM K ∧ IsCM K ∧ ∀ s ∈ K, IsWedge ↥(Realization (link K s)) (dim (link K s))

/-! ## The complex of the invariant faces of a map -/

section Orbit

variable {V : Type*} [LinearOrder V]

/-- The minimal nonempty faces `s` of `X` with `T(s) = s`. -/
def atoms (X : Finset (Finset V)) (T : V → V) : Finset (Finset V) :=
  X.filter fun s => s.Nonempty ∧ s.image T = s ∧ ∀ t ∈ X, t ⊆ s → t.Nonempty → t.image T = t → t = s

/-- The embedding of the sets of vertices into the new vertices. -/
def atomEmb (V : Type*) : Finset V ↪ AtomOf V := ⟨AtomOf.mk, fun _ _ h => AtomOf.mk.inj h⟩

/-- The complex of the invariant faces: its vertices are the minimal nonempty invariant faces of `X`, and a set of them is a face if its union is a face of `X`. -/
def orbitC (X : Finset (Finset V)) (T : V → V) : Finset (Finset (AtomOf V)) :=
  ((atoms X T).map (atomEmb V)).powerset.filter fun A => A.biUnion AtomOf.val ∈ X

/-- The union of the vertices is an isomorphism from the face poset of `K` to the poset of the faces `s` of `X` with `T(s) = s`. -/
def PosetIso (X : Finset (Finset V)) (T : V → V) (K : Finset (Finset (AtomOf V))) : Prop :=
  Set.BijOn (fun A : Finset (AtomOf V) => A.biUnion AtomOf.val) (K : Set (Finset (AtomOf V))) {s | s ∈ X ∧ s.image T = s} ∧
    ∀ A ∈ K, ∀ A' ∈ K, (A ⊆ A' ↔ A.biUnion AtomOf.val ⊆ A'.biUnion AtomOf.val)

end Orbit

/-! ## Cones and fans in a real vector space -/

section Fans

variable {U : Type} [AddCommGroup U] [Module ℝ U]

/-- The cone spanned by a set of vectors: all finite combinations with coefficients `≥ 0`. The empty set spans the cone `{0}`. -/
def hull (S : Set U) : Set U := (Submodule.span NNReal S : Set U)

/-- `F` is a face of the cone `T`: the set of the zeros in `T` of a linear function that is `≥ 0` on `T`. The cone `T` is a face of itself. -/
def IsFaceOf (F T : Set U) : Prop := ∃ l : U →ₗ[ℝ] ℝ, (∀ z ∈ T, 0 ≤ l z) ∧ F = {z ∈ T | l z = 0}

/-- A complete simplicial fan in `U`: a finite set of cones, each spanned by linearly independent vectors; each face of a cone of the set is in the set; two cones of the
set meet in a common face; the cones cover `U`. -/
def IsCompleteSimplicialFan (Sig : Set (Set U)) : Prop :=
  Sig.Finite ∧
  (∀ σ ∈ Sig, ∃ s : Finset U, LinearIndependent ℝ (fun x : s => (x : U)) ∧ σ = hull (s : Set U)) ∧
  (∀ σ ∈ Sig, ∀ F : Set U, IsFaceOf F σ → F ∈ Sig) ∧
  (∀ σ ∈ Sig, ∀ τ ∈ Sig, IsFaceOf (σ ∩ τ) σ ∧ IsFaceOf (σ ∩ τ) τ) ∧
  ∀ z : U, ∃ σ ∈ Sig, z ∈ σ

/-- The maximal cones of a set of cones. -/
def maxCones (Sig : Set (Set U)) : Set (Set U) := {σ | Maximal (· ∈ Sig) σ}

end Fans

/-! ## The reflection group on `V`

`V` is `B →₀ ℝ`, with the simple roots as basis, and `ρ` is the action of `W` on `V`. The form `form M` has `(α, α) = 1` for each root, so the
inner product of the paper is `⟨u, v⟩ = 2 (u, v)`. -/

section Group

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The simple root `α_i`. -/
def simpleRoot (i : B) : B →₀ ℝ := Finsupp.single i 1

/-- The symmetric form with `(α_i, α_j) = -cos (π / m_ij)`. -/
def form (M : CoxeterMatrix B) : LinearMap.BilinForm ℝ (B →₀ ℝ) :=
  Finsupp.linearCombination ℝ fun i => Finsupp.linearCombination ℝ fun j => -Real.cos (Real.pi / M i j)

/-- `ρ` is the action of `W` on `V` by reflections: `s_i v = v - 2 (α_i, v) α_i`. There is exactly one such `ρ` (`action_exists`; the `s_i` generate `W`). -/
def IsAction (cs : CoxeterSystem M W) (ρ : Representation ℝ W (B →₀ ℝ)) : Prop :=
  ∀ i v, ρ (cs.simple i) v = v - (2 * form M (simpleRoot i) v) • simpleRoot i

/-- The diagram: `i` and `j` are joined if `i ≠ j` and `m_ij ≠ 2`. -/
def diagram (M : CoxeterMatrix B) : SimpleGraph B := SimpleGraph.fromRel fun i j => M i j ≠ 2

/-- `W` is irreducible, of rank at least one: the diagram is connected and not empty. -/
def IsIrreducible (M : CoxeterMatrix B) : Prop := Nonempty B ∧ (diagram M).Connected

open Classical in
/-- The weight `ω_i`: the vector with `⟨ω_i, α_j⟩ = 1` for `j = i` and `0` for `j ≠ i`. For finite `W` the form is positive definite, so there is exactly one such vector,
and the choice operator `epsilon` returns it. -/
def weight (M : CoxeterMatrix B) (i : B) : B →₀ ℝ :=
  Classical.epsilon fun x : B →₀ ℝ => ∀ j : B, 2 * form M x (simpleRoot j) / form M (simpleRoot j) (simpleRoot j) = if j = i then 1 else 0

variable {cs : CoxeterSystem M W} (ρ : Representation ℝ W (B →₀ ℝ)) (χ : Bicolouring cs)

/-- `λ_b`: the image of `b` under the linear map with `α_i ↦ -ω_i` for `i ∈ I_0` and `α_j ↦ ω_j` for `j ∈ I_1`. -/
def lam (b : B →₀ ℝ) : B →₀ ℝ := b.sum fun i t => (t * if χ.colour i = true then 1 else -1) • weight M i

variable [Fintype B]

/-- `c_0` (`e = false`) and `c_1` (`e = true`): the product of the commuting simple reflections of one colour. -/
def c (e : Bool) : W :=
  (Finset.univ.filter (fun i => χ.colour i = e)).noncommProd cs.simple
    (fun i hi j hj _ => χ.comm i j
      ((Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2.trans (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2.symm))

/-- The Coxeter number: the order of `c_1 c_0`, which is also the order of `γ = c_0 c_1`. -/
def h : ℕ := orderOf (c χ true * c χ false)

/-- The product `x y x y ⋯` with `k` factors. -/
def alt {G : Type*} [Monoid G] (x y : G) : ℕ → G
  | 0 => 1
  | k + 1 => x * alt y x k

/-- All coefficients of `v` in the basis of the simple roots are `≥ 0`. -/
def IsNonneg (v : B →₀ ℝ) : Prop := ∀ i, 0 ≤ v i

open Classical in
/-- The almost positive roots: the positive roots and the negatives of the simple roots. -/
def almostPos [Finite W] (cs : CoxeterSystem M W) (ρ : Representation ℝ W (B →₀ ℝ)) : Finset (B →₀ ℝ) :=
  letI : Fintype W := Fintype.ofFinite W
  ((Finset.univ : Finset (W × B)).image (fun p => ρ p.1 (simpleRoot p.2))).filter IsNonneg ∪
    (Finset.univ : Finset B).image (fun i => -simpleRoot i)

open Classical in
/-- The position `p(b)`: `0` for `-α_i`, `i ∈ I_0`; `h + 1` for `-α_j`, `j ∈ I_1`; and the number `s` in `1, …, h` with `b = c_1 c_0 c_1 ⋯ α_i` (`s - 1` factors, `i ∈
I_s`, the index of `I` read modulo `2`) for a positive root `b`. There is exactly one such `s`. The value at a vector that is no almost positive root is not used. -/
def pos (b : B →₀ ℝ) : ℕ :=
  if ∃ i, χ.colour i = false ∧ b = -simpleRoot i then 0
  else if ∃ j, χ.colour j = true ∧ b = -simpleRoot j then h χ + 1
  else sInf {s | 1 ≤ s ∧ s ≤ h χ ∧ ∃ i : B, χ.colour i = decide (s % 2 = 1) ∧ ρ (alt (c χ true) (c χ false) (s - 1)) (simpleRoot i) = b}

/-! ## Compatible roots, clusters and the complex `CPF(W)` -/

open Classical in
/-- The rotation of the almost positive roots, as in Fomin and Zelevinsky: `α_i ↦ -α_i` for `i ∈ I_0`, `-α_j ↦ α_j` for `j ∈ I_1`, and `b ↦ c_1 c_0 b` for the other
almost positive roots. -/
def tau (b : B →₀ ℝ) : B →₀ ℝ :=
  if ∃ i, χ.colour i = false ∧ b = simpleRoot i then -b
  else if ∃ i, χ.colour i = true ∧ b = -simpleRoot i then -b
  else ρ (c χ true * c χ false) b

/-- `a` and `b` are compatible in the sense of Fomin and Zelevinsky: some power of the rotation `tau` takes `a` to `-α_i` and `b` to a root without `α_i` in its
expansion. The relation is used only for almost positive roots `a ≠ b`. -/
def Compatible (a b : B →₀ ℝ) : Prop := ∃ (k : ℕ) (i : B), (tau ρ χ)^[k] a = -simpleRoot i ∧ ((tau ρ χ)^[k] b) i = 0

open Classical in
/-- The sets of pairwise compatible almost positive roots. -/
def compatSets [Finite W] : Finset (Finset (B →₀ ℝ)) :=
  (almostPos cs ρ).powerset.filter (fun f => ∀ a ∈ f, ∀ b ∈ f, a ≠ b → Compatible ρ χ a b)

/-- A cluster: a maximal set of pairwise compatible almost positive roots. -/
def IsCluster [Finite W] (C : Finset (B →₀ ℝ)) : Prop := C ∈ compatSets ρ χ ∧ ∀ D ∈ compatSets ρ χ, C ⊆ D → C = D

/-- `a` lists the elements of a cluster, each one time, with the nodes as indices (a cluster has `n` elements). -/
def Lists [Finite W] [DecidableEq B] (a : B → B →₀ ℝ) : Prop := Function.Injective a ∧ IsCluster ρ χ (Finset.univ.image a)

open Classical in
/-- The complex `CPF(W)` of cluster parking functions of Douvropoulos and Josuat-Vergès: the faces are the sets `{(b, g λ_b) : b ∈ f}` for `g ∈ W` and the sets `f` of
pairwise compatible almost positive roots. So the facets are these sets for the clusters. -/
def CPF [Finite W] : Finset (Finset (CPFVtx B)) :=
  letI : Fintype W := Fintype.ofFinite W
  ((compatSets ρ χ) ×ˢ (Finset.univ : Finset W)).image fun p => p.1.image fun b => (⟨b, ρ p.2 (lam χ b)⟩ : CPFVtx B)

/-! ## The sign law -/

/-- The time of the lift number `m` of the root `b`: `p(b) + m (h + 2)`. -/
def time (b : B →₀ ℝ) (m : ℤ) : ℤ := (pos ρ χ b : ℤ) + m * ((h χ : ℤ) + 2)

/-- `c_0 d_x` for the lift `x` number `m` of `b`. For `m = 0` this is `b`; the shift multiplies `d_x` by `-γ`, and `c_0 γ c_0 = c_1 c_0`. The invertible map `c_0` is
applied to both sides of the relation of the paper, so the coefficients are the same. -/
def dLift (b : B →₀ ℝ) (m : ℤ) : B →₀ ℝ := ((-1 : ℝ) ^ m) • ρ ((c χ true * c χ false) ^ m) b

/-- `G` and `E` are the numbers of the paper for the clusters `a` (rows) and `b` (columns): for each lift of `b j`, with its time `T`, and the lifts of the `a i` with
times in `[T - h, T + 1]`, `d_b = ∑ G_ab d_a` and `E_ab = T + 1 - t_a`. This window has `h + 2` consecutive times, so it contains exactly one lift of each `a i`. -/
def IsGE (a b : B → B →₀ ℝ) (G : Matrix B B ℝ) (E : B → B → ℤ) : Prop :=
  ∀ (j : B) (m : ℤ) (n : B → ℤ),
    (∀ i, time ρ χ (b j) m - h χ ≤ time ρ χ (a i) (n i) ∧ time ρ χ (a i) (n i) ≤ time ρ χ (b j) m + 1) →
    dLift ρ χ (b j) m = ∑ i, G i j • dLift ρ χ (a i) (n i) ∧ ∀ i, E i j = time ρ χ (b j) m + 1 - time ρ χ (a i) (n i)

/-! ## The rays and the doubled cluster fan in `V ⊗ ℂ = V × V` (real part, imaginary part) -/

/-- Multiplication by `exp(iθ)`. -/
def rot (B : Type) (θ : ℝ) : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)) :=
  LinearMap.prod (Real.cos θ • LinearMap.fst ℝ _ _ - Real.sin θ • LinearMap.snd ℝ _ _)
    (Real.sin θ • LinearMap.fst ℝ _ _ + Real.cos θ • LinearMap.snd ℝ _ _)

/-- Complex conjugation. -/
def conj (z : (B →₀ ℝ) × (B →₀ ℝ)) : (B →₀ ℝ) × (B →₀ ℝ) := (z.1, -z.2)

/-- The action of `w ∈ W`. -/
def actC (w : W) : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)) := LinearMap.prodMap (ρ w) (ρ w)

/-- The rays `ρ_1(v) = ζ^(p(b)) y` (`ν = false`) and `ρ_2(v) = ζ^(p(b) + 1) y` (`ν = true`) of `v = (b, y)`, with `ζ = exp(πi/(h + 2))`. -/
def ray (ν : Bool) (v : CPFVtx B) : (B →₀ ℝ) × (B →₀ ℝ) :=
  rot B (Real.pi * ((pos ρ χ v.root : ℝ) + if ν = true then 1 else 0) / ((h χ : ℝ) + 2)) (v.pt, 0)

/-- `l_x` for the lift `x` number `m` of `b`: `l_x = λ_b` for `m = 0`, and the shift multiplies `l_x` by `-γ`, `γ = c_0 c_1`. -/
def lLift (b : B →₀ ℝ) (m : ℤ) : B →₀ ℝ := ((-1 : ℝ) ^ m) • ρ ((c χ false * c χ true) ^ m) (lam χ b)

/-- **Definition 1.2.** The ordered pair `(v, v')` is linked: `v = [x; g l_x]` and `v' = [x'; g l_x']` for one `g ∈ W` and places `x`, `x'` with `-1 ≤ t_x' - t_x ≤ h +
1`. Here `[x; y]`, for the lift `x` number `m` of `b`, is the vertex `(b, (-1)^m y)`. -/
def Linked (v v' : CPFVtx B) : Prop :=
  ∃ (m m' : ℤ) (g : W),
    -1 ≤ time ρ χ v'.root m' - time ρ χ v.root m ∧ time ρ χ v'.root m' - time ρ χ v.root m ≤ (h χ : ℤ) + 1 ∧
    ((-1 : ℝ) ^ m) • v.pt = ρ g (lLift ρ χ v.root m) ∧ ((-1 : ℝ) ^ m') • v'.pt = ρ g (lLift ρ χ v'.root m')

/-- **Definition 1.3.** The doubled cluster fan: the cones spanned by the `ρ_1(v)`, `v ∈ A`, and the `ρ_2(v')`, `v' ∈ A'`, for all facets `A`, `A'` of `CPF(W)` such that
all pairs `(v, v')` are linked, and all faces of these cones. -/
def Fan [Finite W] : Set (Set ((B →₀ ℝ) × (B →₀ ℝ))) :=
  {σ | ∃ A A', (A ∈ facets (CPF ρ χ) ∧ A' ∈ facets (CPF ρ χ) ∧ ∀ v ∈ A, ∀ v' ∈ A', Linked ρ χ v v') ∧
    IsFaceOf σ (hull (ray ρ χ false '' (A : Set (CPFVtx B)) ∪ ray ρ χ true '' (A' : Set (CPFVtx B))))}

/-! ## The maps `R` and `S_1`, and the fixed complexes. Here `X` is `CPF(W)`. -/

/-- The action of `w ∈ W` on the vertices: `(b, y) ↦ (b, w y)`. -/
def act (w : W) (v : CPFVtx B) : CPFVtx B := ⟨v.root, ρ w v.pt⟩

/-- `R` and `S` are the maps `R` and `S_1` of the paper: `ζ²` induces `R` on both copies; complex conjugation induces `S_1 = S` on the first copy and `S_2 = R⁻¹ S_1` on
the second copy. (Different vertices have different rays, by Theorem A, so there is only one such pair.) The other clauses are the properties that the introduction
states. -/
structure IsRS (X : Finset (Finset (CPFVtx B))) (R S : Equiv.Perm ↥(verts X)) : Prop where
  /-- multiplication by `ζ² = exp(2πi/(h + 2))` takes the ray of `v` to the ray of `R v`, in both copies -/
  zeta : ∀ (v : ↥(verts X)) (ν : Bool), rot B (2 * Real.pi / ((h χ : ℝ) + 2)) (ray ρ χ ν v.1) = ray ρ χ ν (R v).1
  /-- complex conjugation takes `ρ_1(v)` to `ρ_1(S v)` and `ρ_2(v)` to `ρ_2(R⁻¹ S v)` -/
  conjugation : ∀ v : ↥(verts X), conj (ray ρ χ false v.1) = ray ρ χ false (S v).1 ∧
    conj (ray ρ χ true v.1) = ray ρ χ true ((R⁻¹ * S) v).1
  /-- they are automorphisms of the complex -/
  aut : ∀ A : Finset ↥(verts X), ∀ F ∈ ({R, S} : Set (Equiv.Perm ↥(verts X))),
    (A.image fun v => (F v).1) ∈ X ↔ (A.image fun v => v.1) ∈ X
  /-- they commute with `W` -/
  comm : ∀ (w : W) (v v' : ↥(verts X)), v'.1 = act ρ w v.1 → (R v').1 = act ρ w (R v).1 ∧ (S v').1 = act ρ w (S v).1
  /-- the relations of a dihedral group -/
  dihedral : S * S = 1 ∧ S * R * S = R⁻¹ ∧ R ^ (h χ + 2) = 1

/-- The map `F ∘ w` on the vertices of `X` (outside the vertex set it is the identity). -/
def after (X : Finset (Finset (CPFVtx B))) (F : Equiv.Perm ↥(verts X)) (w : W) (v : CPFVtx B) : CPFVtx B :=
  open Classical in if hv : act ρ w v ∈ verts X then (F ⟨act ρ w v, hv⟩).1 else v

/-- The complex `K(F, w)` of the faces `s` with `(F ∘ w)(s) = s`. -/
def KF (X : Finset (Finset (CPFVtx B))) (F : Equiv.Perm ↥(verts X)) (w : W) : Finset (Finset (AtomOf (CPFVtx B))) :=
  orbitC X (after ρ X F w)

/-- `d = dim ker(w² - 1)`. -/
def dimSq (w : W) : ℕ := Module.finrank ℝ (LinearMap.ker (ρ (w * w) - 1))

/-- The multiplicity of `exp(-2πij/(h + 2))` as an eigenvalue of `w` on `V ⊗ ℂ` (`w` has finite order, so it is diagonalizable). -/
def mult (j : ℤ) (w : W) : ℕ :=
  Module.finrank ℂ (Module.End.eigenspace (LinearMap.baseChange ℂ (ρ w)) (Complex.exp (-(2 * Real.pi * Complex.I * j) / (h χ + 2))))

end Group

/-! ## The theorems -/

/-- The hypothesis `IsAction` of Theorems A, B and C can be satisfied: for each Coxeter system, finite or not, the action of `W` on `V` with `s_i v = v - 2 (α_i, v) α_i`
exists (the geometric representation). This is a standard fact, compared only to show that the theorems are not empty. -/
theorem action_exists (B W : Type) [Group W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W) :
    ∃ ρ : Representation ℝ W (B →₀ ℝ), IsAction cs ρ := by sorry

/-- The variable `χ` of Theorems A, B and C can be given a value: the diagram of a finite irreducible `W` has a colouring with two colours such that simple reflections of
the same colour commute. This is a standard fact (the diagram is a tree), compared only to show that the theorems are not empty. -/
theorem colouring_exists (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
    (hM : IsIrreducible M) : Nonempty (Bicolouring cs) := by sorry

/-- **Theorem A (the doubled cluster fan).** Let `W` be a finite irreducible reflection group of rank `n`. (1) The cones of `Fan` form a complete simplicial fan in `V ⊗
ℂ`, of real dimension `2n`, with exactly `|W| Cat(W)²` maximal cones, where `Cat(W)` is the number of clusters. The vectors `ρ_1(v)` and `ρ_2(v)`, for the vertices `v` of
`CPF(W)`, are not zero and span pairwise different rays, and each of these rays is a cone of the fan. (2) For each of the two copies, the rays over a set `A` of vertices
span a cone of the fan if and only if `A` is a face of `CPF(W)`. (3) The fan is invariant under `W`, under multiplication by `ζ = exp(πi/(h + 2))` and under complex
conjugation. -/
theorem theorem_A (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
    (ρ : Representation ℝ W (B →₀ ℝ)) (hρ : IsAction cs ρ) (χ : Bicolouring cs) (hM : IsIrreducible M) :
    -- (1) a complete simplicial fan with `|W| Cat(W)²` maximal cones; the rays are pairwise different, and each ray is a cone of the fan
    (IsCompleteSimplicialFan (Fan ρ χ) ∧
      (maxCones (Fan ρ χ)).ncard = Nat.card W * {C : Finset (B →₀ ℝ) | IsCluster ρ χ C}.ncard ^ 2 ∧
      (∀ (ν ν' : Bool), ∀ v ∈ verts (CPF ρ χ), ∀ v' ∈ verts (CPF ρ χ), hull {ray ρ χ ν v} = hull {ray ρ χ ν' v'} → ν = ν' ∧ v = v') ∧
      ∀ (ν : Bool), ∀ v ∈ verts (CPF ρ χ), ray ρ χ ν v ≠ 0 ∧ hull {ray ρ χ ν v} ∈ Fan ρ χ) ∧
    -- (2) the rays of one copy over a set `A` of vertices span a cone of the fan if and only if `A` is a face of `CPF(W)`
    (∀ (ν : Bool) (A : Finset (CPFVtx B)), A ⊆ verts (CPF ρ χ) →
      (hull (ray ρ χ ν '' (A : Set (CPFVtx B))) ∈ Fan ρ χ ↔ A ∈ CPF ρ χ)) ∧
    -- (3) the fan is invariant under `W`, under multiplication by `ζ` and under complex conjugation
    (∀ w : W, (fun σ => actC ρ w '' σ) '' Fan ρ χ = Fan ρ χ) ∧
    (fun σ => rot B (Real.pi / ((h χ : ℝ) + 2)) '' σ) '' Fan ρ χ = Fan ρ χ ∧
    (fun σ => conj '' σ) '' Fan ρ χ = Fan ρ χ := by sorry

/-- **Theorem B (sign law).** Let `C` and `D` be clusters, with their elements listed by `a` and `b`. The numbers `G_ab` and `E_ab` defined by `IsGE` exist and are
unique, and `det G ≠ 0`. For every real `θ` with `0 < θ < π/(h + 1)` the determinant of the matrix `sin(θ E_ab) G_ab` is not zero and has the sign of `det G`. The bound
is sharp: for every `W` there is a pair of clusters for which this determinant is zero at `θ = π/(h + 1)`. -/
theorem theorem_B (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
    (ρ : Representation ℝ W (B →₀ ℝ)) (hρ : IsAction cs ρ) (χ : Bicolouring cs) (hM : IsIrreducible M) :
    (∀ a b : B → B →₀ ℝ, Lists ρ χ a → Lists ρ χ b →
      ∃ (G : Matrix B B ℝ) (E : B → B → ℤ), IsGE ρ χ a b G E ∧ (∀ G' E', IsGE ρ χ a b G' E' → G' = G ∧ E' = E) ∧
        G.det ≠ 0 ∧
        ∀ θ : ℝ, 0 < θ → θ < Real.pi / ((h χ : ℝ) + 1) →
          (Matrix.of fun i j => Real.sin (θ * E i j) * G i j).det ≠ 0 ∧
          SignType.sign (Matrix.of fun i j => Real.sin (θ * E i j) * G i j).det = SignType.sign G.det) ∧
    ∃ (a b : B → B →₀ ℝ) (G : Matrix B B ℝ) (E : B → B → ℤ), Lists ρ χ a ∧ Lists ρ χ b ∧ IsGE ρ χ a b G E ∧
      (Matrix.of fun i j => Real.sin (Real.pi / ((h χ : ℝ) + 1) * E i j) * G i j).det = 0 := by sorry

/-- **Theorem C (fixed complexes).** The maps `R` and `S` of `IsRS` exist. Let `F` be an element of the dihedral group that they generate, and let `w ∈ W`. The faces `s`
of `CPF(W)` with `(F ∘ w)(s) = s`, ordered by inclusion, form the face poset of a simplicial complex `K(F, w)`. This complex is pure, homotopy Cohen-Macaulay and
Cohen-Macaulay over `ℤ`, and the link of each of its faces, the empty face included, is homotopy equivalent to a wedge of spheres of the dimension of the link. (1) If `F
= R^j`, then `dim K(F, w) = s - 1`, where `s ≥ 0` is the multiplicity of `exp(-2πij/(h + 2))` as an eigenvalue of `w`. (2) Let `F` be a reflection, that is, no power of
`R`, and let `d = dim ker(w² - 1)`. There is a triangulation of the sphere `S^(d-1)` whose vertex set is the disjoint union of two sets, such that the subcomplexes
induced on the two sets are isomorphic to `K(F, w)` and to `K(R⁻¹F, w)`. For all `i` the reduced integral homology of `K(F, w)` in degree `i` is isomorphic to the reduced
integral cohomology of `K(R⁻¹F, w)` in degree `d - 2 - i`, and the dimensions of the two complexes have the sum `d - 2`. For the symmetric groups the Cohen-Macaulay
property is the conjecture of Josuat-Vergès (arXiv:2607.04999, Section 8.1). -/
theorem theorem_C (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
    (ρ : Representation ℝ W (B →₀ ℝ)) (hρ : IsAction cs ρ) (χ : Bicolouring cs) (hM : IsIrreducible M) :
    ∃ R S : Equiv.Perm ↥(verts (CPF ρ χ)), IsRS ρ χ (CPF ρ χ) R S ∧
      ∀ F ∈ Subgroup.closure ({R, S} : Set (Equiv.Perm ↥(verts (CPF ρ χ)))), ∀ w : W,
        -- the invariant faces, ordered by inclusion, form the face poset of a complex, and it has the common properties
        (IsComplex (KF ρ (CPF ρ χ) F w) ∧ PosetIso (CPF ρ χ) (after ρ (CPF ρ χ) F w) (KF ρ (CPF ρ χ) F w) ∧
          IsGood (KF ρ (CPF ρ χ) F w)) ∧
        -- (1) rotations
        (∀ j : ℤ, F = R ^ j → dim (KF ρ (CPF ρ χ) F w) = (mult ρ χ j w : ℤ) - 1) ∧
        -- (2) reflections
        (F ∉ Subgroup.zpowers R →
          (∃ (V : Type) (_ : LinearOrder V) (Sig : Finset (Finset V)) (P₁ P₂ : Finset V),
            IsComplex Sig ∧ Disjoint P₁ P₂ ∧ P₁ ∪ P₂ = verts Sig ∧
            Nonempty (↥(Realization Sig) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (dimSq ρ w))) 1) ∧
            SimpIso (induced Sig P₁) (KF ρ (CPF ρ χ) F w) ∧ SimpIso (induced Sig P₂) (KF ρ (CPF ρ χ) (R⁻¹ * F) w)) ∧
          (∀ i : ℤ, Nonempty (homology (KF ρ (CPF ρ χ) F w) i ≃ₗ[ℤ]
            cohomology (KF ρ (CPF ρ χ) (R⁻¹ * F) w) ((dimSq ρ w : ℤ) - 2 - i))) ∧
          dim (KF ρ (CPF ρ χ) F w) + dim (KF ρ (CPF ρ χ) (R⁻¹ * F) w) = (dimSq ρ w : ℤ) - 2) := by sorry

end DoubledFan
