/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Viii11m
public import Library.Steps.Fusslem
public import Library.Steps.Reflx
public import Library.Steps.Rem8
public import Library.Steps.P7c55s
public import Library.Steps.Fangapb
public import Library.Steps.Fliso3
public import Library.Steps.Clfoldopp
public import Library.Steps.Fanatypea
public import Library.Steps.P1o5
public import Library.Steps.Rothom
public import Library.Steps.Clspace

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The main theorems, written from the printed text

This file states the Main Theorem and Theorems A to D of "Cluster parking functions and the doubled cluster fan" (the fan paper) and
Theorems A to C of "Convex polytopes and cluster stability spaces from doubled cluster fans" (the geometry paper), each as one
proposition. It was written from the TeX of the two papers and from the definitions of the library, before its writer (an AI system)
had read a proof or a statement of `Statements.lean` or `Separate.lean`. Each `Theorem_*` is a proposition and has no proof here.
`Solution.lean` proves each of them from the theorems of this repository.

* `Theorem_Main`, `Theorem_A`, `Theorem_B`, `Theorem_C`, `Theorem_D`: the Main Theorem and Theorems A to D of the fan paper.
* `Theorem_GeoA`, `Theorem_GeoB`, `Theorem_GeoC`: Theorems A, B and C of the geometry paper.

=== HAND PROOF
There is nothing to prove: the file has only definitions. The statements have their hand proofs in `Solution.lean` and in the files of
`MainTheorems/`. Small and degenerate cases of the definitions are computed in `MainTheorems/Examples.lean`, and
`MainTheorems/Hypotheses.lean` shows that the hypotheses can hold.

=== FIDELITY
Conventions. A finite irreducible reflection group `W` of rank `n` is a finite Coxeter system `cs` with an irreducible matrix `M`
on `n` nodes `B`. The space `V` is `B →₀ ℝ` with the simple roots as basis. The library normalises the roots by `(α, α) = 1`, the
print by `⟨α, α⟩ = 2`, so `⟨u, v⟩ = 2 (u, v)`; the weights are the printed ones (`⟨ω_i, α_j⟩ = δ_ij`). The colouring `χ` is any
colouring of the nodes: the printed class `I_0` has the colour `false` and `I_1` the colour `true`. So `c_0 = χ.prod false`,
`c_1 = χ.prod true`, and `h = χ.order`. The space `V_ℂ` is `V × V`, the pairs (real part, imaginary part).

Points at which the form differs from the print, and which a reader must accept:
1. "For each `W`" is "for each finite irreducible Coxeter system and each colouring". A colouring exists: `Colouring_exists` in
   `Solution.lean`.
2. `R` and `S` are permutations `ρ`, `σ` of the vertices with the printed formulas (`IsRS`). `IsRS` also says what the introduction says
   of them: they are automorphisms, they commute with `W`, `σ² = 1`, `σ ρ σ = ρ⁻¹`, `ρ^(h+2) = 1`, `ρ` is multiplication by `ζ²` on both
   copies, and complex conjugation is `σ` on the first copy and `ρ⁻¹ σ` on the second. That `h + 2` is the exact order of `ρ` is not stated.
3. The multiplicity of an eigenvalue of `w` is the dimension of the eigenspace. This is the same, because `w` has finite order.
4. The complex `F16.cpf` uses the points `c_0 λ_b` in the place of `λ_b`. The complex is the same, because `c_0` is in `W`.
5. In Theorem A of the fan paper the linear relation is multiplied by the linear map `c_0` (`dlift`). The coefficients do not change.
6. "Alexander dual" in the Main Theorem has no separate notion. Its printed meaning is stated: the triangulated sphere, the partition of
   the vertices and the two induced subcomplexes.
7. "The fan of the faces" and "the normal fan" are equalities of sets of cones, with all cones and not only the maximal ones.
8. Theorem B of the geometry paper is stated for the space of the colouring, and also for each exchange graph (`CLCHART.TropAtlas`) that
   has the first matrix of `W` at a vertex.
9. Theorem C of the geometry paper is stated in charts, because no Lean object "complex manifold" is used: the charts cover the space, the
   changes of charts are analytic, and the homeomorphism is analytic with invertible derivative in the charts and the coordinates of `V_ℂ`.

Reader verdict: `READERS.md` has the reports of two AI readers of two different model families, who saw the statements without their names and
without the proofs. Both found that each of the eight statements says what the paper prints. No person has compared the statements.
-/

namespace ClusterFan.Challenge

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-! ## Fans and polytopes in a real vector space -/

section Fans
variable {U : Type} [AddCommGroup U] [Module ℝ U]

/-- The cone spanned by a set of vectors: all finite combinations with coefficients `≥ 0`. -/
noncomputable def hull (S : Set U) : Set U := (Submodule.span NNReal S : Set U)

/-- `Σ` is a complete simplicial fan in `U`: a finite set of cones, each spanned by linearly independent vectors; each face of a
cone of `Σ` is in `Σ`; two cones of `Σ` meet in a common face; the cones cover `U`. -/
def IsCompleteSimplicialFan (Sig : Set (Set U)) : Prop :=
  Sig.Finite ∧
  (∀ σ ∈ Sig, ∃ s : Finset U, LinearIndependent ℝ (fun x : s => (x : U)) ∧ σ = hull (s : Set U)) ∧
  (∀ σ ∈ Sig, ∀ F : Set U, VIII11M.IsFaceOf F σ → F ∈ Sig) ∧
  (∀ σ ∈ Sig, ∀ τ ∈ Sig, VIII11M.IsFaceOf (σ ∩ τ) σ ∧ VIII11M.IsFaceOf (σ ∩ τ) τ) ∧
  ∀ z : U, ∃ σ ∈ Sig, z ∈ σ

/-- The maximal cones of a set of cones. -/
def maxCones (Sig : Set (Set U)) : Set (Set U) := {σ | Maximal (· ∈ Sig) σ}

/-- A convex polytope: the convex hull of a finite set. -/
def IsPolytope {X : Type} [AddCommGroup X] [Module ℝ X] (P : Set X) : Prop :=
  ∃ S : Set X, S.Finite ∧ P = convexHull ℝ S

/-- The fan of the faces of `P`: the cones over the proper faces `{p ∈ P : L p = 1}`, `L` a linear function with `L ≤ 1` on `P`
(for `P` with `0` in its interior these are all proper faces). The cone over the empty face is `{0}`. -/
def faceFan (P : Set U) : Set (Set U) :=
  {σ | ∃ L : U →ₗ[ℝ] ℝ, (∀ p ∈ P, L p ≤ 1) ∧ σ = hull {p | p ∈ P ∧ L p = 1}}

/-- The normal fan of a set `P` of linear functions: for each `p ∈ P` the cone of the vectors `z` at which `p` has the largest
value of all elements of `P`. (This cone depends only on the face of `P` whose relative interior contains `p`.) -/
def normalFan (P : Set (U →ₗ[ℝ] ℝ)) : Set (Set U) :=
  {σ | ∃ p ∈ P, σ = {z | ∀ q ∈ P, q z ≤ p z}}

/-- `Σ` is the fan of the faces of a convex polytope with `0` in its interior. For a convex set in a space of finite dimension, `0`
is an interior point if and only if each vector has a positive multiple in the set. -/
def IsFaceFanOfPolytope (Sig : Set (Set U)) : Prop :=
  ∃ P : Set U, IsPolytope P ∧ (∀ z : U, ∃ t : ℝ, 0 < t ∧ t • z ∈ P) ∧ Sig = faceFan P

/-- `Σ` is the normal fan of a convex polytope. -/
def IsNormalFanOfPolytope (Sig : Set (Set U)) : Prop :=
  ∃ P : Set (U →ₗ[ℝ] ℝ), IsPolytope P ∧ Sig = normalFan P

end Fans

/-! ## Simplicial complexes -/

/-- The common conclusion of the Main Theorem and of Theorem C: `K` is pure, homotopy Cohen-Macaulay and Cohen-Macaulay over `ℤ`, and
the link of each face, the empty face included, is homotopy equivalent to a wedge of spheres of the dimension of the link. -/
def IsGood {V : Type} [LinearOrder V] (K : Finset (Finset V)) : Prop :=
  IsPure K ∧ REM8.IsHCM K ∧ IsCM K ∧
  ∀ A ∈ K, ∃ k : ℕ, Nonempty (ContinuousMap.HomotopyEquiv (P7C55S.Realization (link K A))
    (P7C55S.SphereWedge (dim (link K A)) k))

/-! ## The complex `CPF(W)`, the maps `R` and `S`, and the orbit complexes -/

section CPF
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)

/-- The vertices of `CPF(W)`: pairs of an almost positive root `b` and a point of its orbit. -/
abbrev Vt : Type := ↥(verts (cpf cs χ))

/-- The map `F ∘ w` for a permutation `F` of the vertices (outside the vertex set it is the identity). -/
noncomputable def after (F : Equiv.Perm (Vt cs χ)) (w : W) (v : CPFVtx B) : CPFVtx B :=
  open Classical in if hv : act cs w v ∈ verts (cpf cs χ) then (F ⟨act cs w v, hv⟩).1 else v

/-- `K(F, w)`: the orbit complex of the map `F ∘ w`. A vertex is a minimal nonempty invariant face, that is, an orbit that is a face,
and a set of orbits is a face if its union is a face. -/
noncomputable def KF (F : Equiv.Perm (Vt cs χ)) (w : W) : Finset (Finset (AtomOf (CPFVtx B))) :=
  orbitC (cpf cs χ) (after cs χ F w)

/-- The vectors `ρ_1(v) = ζ^(p(b)) y` (`ν = false`) and `ρ_2(v) = ζ^(p(b) + 1) y` (`ν = true`) of a vertex `v = (b, y)`, where
`ζ = exp(πi/(h + 2))` and `p(b)` is the position of `b`. -/
noncomputable def rho (ν : Bool) (v : CPFVtx B) : (B →₀ ℝ) × (B →₀ ℝ) :=
  ROTCM.rotL B (Real.pi * ((P1OF.pos χ 1 (v.root, 1) : ℝ) + if ν = true then 1 else 0) / ((χ.order : ℝ) + 2)) (v.pt, 0)

/-- `ρ` and `σ` are the maps `R` and `S` of Josuat-Vergès on the vertices of `CPF(W)`. -/
structure IsRS (ρ σ : Equiv.Perm (Vt cs χ)) : Prop where
  rot : ∀ v, (ρ v).1 = Rx χ v.1
  refl : ∀ v, (σ v).1 = Sx χ v.1
  /-- they are automorphisms of the complex -/
  aut : ∀ A : Finset (Vt cs χ), ∀ F ∈ ({ρ, σ} : Set (Equiv.Perm (Vt cs χ))),
    (A.image fun v => (F v).1) ∈ cpf cs χ ↔ (A.image fun v => v.1) ∈ cpf cs χ
  /-- they commute with `W` -/
  comm : ∀ (w : W) (v v' : Vt cs χ), v'.1 = act cs w v.1 →
    (ρ v').1 = act cs w (ρ v).1 ∧ (σ v').1 = act cs w (σ v).1
  /-- they generate a dihedral group -/
  dih : σ * σ = 1 ∧ σ * ρ * σ = ρ⁻¹ ∧ ρ ^ (χ.order + 2) = 1
  /-- multiplication by `ζ²` induces `R` on both copies -/
  zeta : ∀ (v : Vt cs χ) (ν : Bool),
    ROTCM.rotL B (2 * Real.pi / ((χ.order : ℝ) + 2)) (rho cs χ ν v.1) = rho cs χ ν (ρ v).1
  /-- complex conjugation induces `S_1 = S` on the first copy and `S_2 = R⁻¹ S_1` on the second copy -/
  conj : ∀ v : Vt cs χ, FUSSRAY.cj (rho cs χ false v.1) = rho cs χ false (σ v).1 ∧
    FUSSRAY.cj (rho cs χ true v.1) = rho cs χ true ((ρ⁻¹ * σ) v).1

/-- `d = dim ker(w² - 1)`. -/
noncomputable def dimSq (w : W) : ℕ :=
  Module.finrank ℝ (LinearMap.ker (CoxeterSystem.geometricRepresentation cs (w * w) - 1))

/-- The multiplicity of `exp(-2πij/(h + 2))` as an eigenvalue of `w` on `V_ℂ`. -/
noncomputable def mult (j : ℤ) (w : W) : ℕ :=
  Module.finrank ℂ (Module.End.eigenspace (LinearMap.baseChange ℂ (CoxeterSystem.geometricRepresentation cs w))
    (Complex.exp (-(2 * Real.pi * Complex.I * j) / (χ.order + 2))))

end CPF

/-- **Main Theorem of the fan paper.** -/
def Theorem_Main : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs), IsIrreducible M →
  ∃ ρ σ : Equiv.Perm (Vt cs χ), IsRS cs χ ρ σ ∧
  ∀ F ∈ Subgroup.closure ({ρ, σ} : Set (Equiv.Perm (Vt cs χ))), ∀ w : W,
    -- the invariant faces, ordered by inclusion, form the face poset of a complex, and it has the common properties
    (IsComplex (KF cs χ F w) ∧ FANGAPB.PosetIso (cpf cs χ) {after cs χ F w} (KF cs χ F w) ∧ IsGood (KF cs χ F w)) ∧
    -- (1)
    (∀ j : ℤ, F = ρ ^ j →
      dim (KF cs χ F w) = (mult cs χ j w : ℤ) - 1 ∧
      Nonempty (ContinuousMap.HomotopyEquiv (P7C55S.Realization (KF cs χ F w))
        (P7C55S.SphereWedge ((mult cs χ j w : ℤ) - 1) ((χ.order + 1) ^ mult cs χ j w))) ∧
      Module.Free ℤ (homology (KF cs χ F w) ((mult cs χ j w : ℤ) - 1)) ∧
      Module.Finite ℤ (homology (KF cs χ F w) ((mult cs χ j w : ℤ) - 1)) ∧
      Module.finrank ℤ (homology (KF cs χ F w) ((mult cs χ j w : ℤ) - 1)) = (χ.order + 1) ^ mult cs χ j w) ∧
    -- (2)
    (F ∉ Subgroup.zpowers ρ →
      (∃ (V : Type) (_ : LinearOrder V) (Sig : Finset (Finset V)) (P₁ P₂ : Finset V),
        IsComplex Sig ∧ Disjoint P₁ P₂ ∧ P₁ ∪ P₂ = verts Sig ∧
        Nonempty (P7C55S.Realization Sig ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (dimSq cs w))) 1) ∧
        SimpIso (induced Sig P₁) (KF cs χ F w) ∧ SimpIso (induced Sig P₂) (KF cs χ (ρ⁻¹ * F) w)) ∧
      dim (KF cs χ F w) + dim (KF cs χ (ρ⁻¹ * F) w) = (dimSq cs w : ℤ) - 2)

/-! ## The sign law -/

section Sign
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)

/-- The time of the lift number `m` of the label `b`: `p(b) + m (h + 2)`. -/
noncomputable def time (b : B →₀ ℝ) (m : ℤ) : ℤ := (P1OF.pos χ 1 (b, 1) : ℤ) + m * ((χ.order : ℤ) + 2)

/-- `c_0 d_x` for the lift `x` number `m` of the label `b`. For `0 ≤ t_x ≤ h + 1` this is `b` itself, and `d_(sh x) = -γ d_x` gives the
factor `(-c_1 c_0)^m`, because `c_0 γ c_0 = c_1 c_0`. The linear map `c_0` does not change the coefficients of a linear relation. -/
noncomputable def dlift (b : B →₀ ℝ) (m : ℤ) : B →₀ ℝ :=
  ((-1 : ℝ) ^ m) • CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) b

/-- `G` and `E` are the numbers of (1.2) for the clusters listed by `a` (rows) and `b` (columns): for each lift of `b j`, at a time `T`,
and the lifts of the `a i` in `[T - h, T + 1]`, `d_b = ∑ G_ab d_a` and `E_ab = T + 1 - t_a`. -/
def IsGE (a b : B → B →₀ ℝ) (G : Matrix B B ℝ) (E : B → B → ℤ) : Prop :=
  ∀ (j : B) (m : ℤ) (n : B → ℤ),
    (∀ i, time χ (b j) m - χ.order ≤ time χ (a i) (n i) ∧ time χ (a i) (n i) ≤ time χ (b j) m + 1) →
    dlift χ (b j) m = ∑ i, G i j • dlift χ (a i) (n i) ∧ ∀ i, E i j = time χ (b j) m + 1 - time χ (a i) (n i)

end Sign

/-- **Theorem A of the fan paper (sign law).** -/
def Theorem_A : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs), IsIrreducible M →
  (∀ a b : B → B →₀ ℝ, FANCHAR.Lists χ a → FANCHAR.Lists χ b →
    ∃ (G : Matrix B B ℝ) (E : B → B → ℤ), IsGE χ a b G E ∧ (∀ G' E', IsGE χ a b G' E' → G' = G ∧ E' = E) ∧
      G.det ≠ 0 ∧
      ∀ θ : ℝ, 0 < θ → θ < Real.pi / ((χ.order : ℝ) + 1) →
        (Matrix.of fun i j => Real.sin (θ * E i j) * G i j).det ≠ 0 ∧
        SignType.sign (Matrix.of fun i j => Real.sin (θ * E i j) * G i j).det = SignType.sign G.det) ∧
  ∃ (a b : B → B →₀ ℝ) (G : Matrix B B ℝ) (E : B → B → ℤ), FANCHAR.Lists χ a ∧ FANCHAR.Lists χ b ∧ IsGE χ a b G E ∧
    (Matrix.of fun i j => Real.sin (Real.pi / ((χ.order : ℝ) + 1) * E i j) * G i j).det = 0

/-! ## The doubled cluster fan -/

section Fan
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)

/-- The vector `l_x` of the lift `x` number `m` of the label `b`: `λ_b` for `0 ≤ t_x ≤ h + 1`, and `l_(sh x) = -γ l_x`, `γ = c_0 c_1`. -/
noncomputable def llift (b : B →₀ ℝ) (m : ℤ) : B →₀ ℝ :=
  ((-1 : ℝ) ^ m) • CoxeterSystem.geometricRepresentation cs ((χ.prod false * χ.prod true) ^ m) (TWU.lamV χ b)

/-- **Definition 1.1.** The ordered pair `(v, v')` of vertices is linked: for places `x`, `x'` of the two labels with
`-1 ≤ t_x' - t_x ≤ h + 1`, `v = [x; g l_x]` and `v' = [x'; g l_x']` for one `g ∈ W`. Here `[sh^m x; (-1)^m y] = [x; y]`. -/
def Linked (v v' : CPFVtx B) : Prop :=
  ∃ (m m' : ℤ) (g : W),
    -1 ≤ time χ v'.root m' - time χ v.root m ∧ time χ v'.root m' - time χ v.root m ≤ (χ.order : ℤ) + 1 ∧
    ((-1 : ℝ) ^ m) • v.pt = CoxeterSystem.geometricRepresentation cs g (llift cs χ v.root m) ∧
    ((-1 : ℝ) ^ m') • v'.pt = CoxeterSystem.geometricRepresentation cs g (llift cs χ v'.root m')

/-- All pairs of a vertex of `A` and a vertex of `A'` are linked, for facets `A` and `A'` of `CPF(W)`. -/
def LinkedFacets (A A' : Finset (CPFVtx B)) : Prop :=
  A ∈ facets (cpf cs χ) ∧ A' ∈ facets (cpf cs χ) ∧ ∀ v ∈ A, ∀ v' ∈ A', Linked cs χ v v'

/-- The cone spanned by the vectors `ρ_1(v)`, `v ∈ A`, and `ρ_2(v')`, `v' ∈ A'`. -/
noncomputable def coneOf (A A' : Finset (CPFVtx B)) : Set ((B →₀ ℝ) × (B →₀ ℝ)) :=
  hull (rho cs χ false '' (A : Set (CPFVtx B)) ∪ rho cs χ true '' (A' : Set (CPFVtx B)))

/-- **Definition 1.2.** The doubled cluster fan: the cones of the linked pairs of facets, with all their faces. -/
def Fan : Set (Set ((B →₀ ℝ) × (B →₀ ℝ))) :=
  {σ | ∃ A A', LinkedFacets cs χ A A' ∧ VIII11M.IsFaceOf σ (coneOf cs χ A A')}

end Fan

/-- **Theorem B of the fan paper.** -/
def Theorem_B : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs), IsIrreducible M →
  -- (1)
  (IsCompleteSimplicialFan (Fan cs χ) ∧
    (maxCones (Fan cs χ)).ncard = Nat.card W * {C : Finset (B →₀ ℝ) | F74.IsCluster χ C}.ncard ^ 2 ∧
    (∀ (ν ν' : Bool) (v v' : Vt cs χ), hull {rho cs χ ν v.1} = hull {rho cs χ ν' v'.1} → ν = ν' ∧ v = v') ∧
    ∀ (ν : Bool) (v : Vt cs χ), rho cs χ ν v.1 ≠ 0 ∧ hull {rho cs χ ν v.1} ∈ Fan cs χ) ∧
  -- (2)
  (∀ (ν : Bool) (A : Finset (CPFVtx B)), A ⊆ verts (cpf cs χ) →
    (hull (rho cs χ ν '' (A : Set (CPFVtx B))) ∈ Fan cs χ ↔ A ∈ cpf cs χ)) ∧
  -- (3)
  (∀ w : W, (fun σ => FUSSRAY.wL cs w '' σ) '' Fan cs χ = Fan cs χ) ∧
  (fun σ => ROTCM.rotL B (Real.pi / ((χ.order : ℝ) + 2)) '' σ) '' Fan cs χ = Fan cs χ ∧
  (fun σ => FUSSRAY.cj '' σ) '' Fan cs χ = Fan cs χ

/-- **Theorem C of the fan paper (reflections).** Here `S_1 = σ` and `S_2 = ρ⁻¹ σ`. -/
def Theorem_C : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs), IsIrreducible M →
  ∃ ρ σ : Equiv.Perm (Vt cs χ), IsRS cs χ ρ σ ∧ ∀ w : W,
    (∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℝ U) (_ : FiniteDimensional ℝ U) (ι : Type) (_ : LinearOrder ι)
        (r : ι → U) (Φ : Finset (Finset ι)) (P₁ P₂ : Finset ι),
      Module.finrank ℝ U = dimSq cs w ∧ F74.IsCompleteFan ⊤ r Φ ∧ Disjoint P₁ P₂ ∧ P₁ ∪ P₂ = verts Φ ∧
      SimpIso (induced Φ P₁) (KF cs χ σ w) ∧ SimpIso (induced Φ P₂) (KF cs χ (ρ⁻¹ * σ) w)) ∧
    (∀ i : ℤ, Nonempty (homology (KF cs χ σ w) i ≃ₗ[ℤ] cohomology (KF cs χ (ρ⁻¹ * σ) w) ((dimSq cs w : ℤ) - 2 - i))) ∧
    IsGood (KF cs χ σ w) ∧ IsGood (KF cs χ (ρ⁻¹ * σ) w) ∧
    dim (KF cs χ σ w) + dim (KF cs χ (ρ⁻¹ * σ) w) = (dimSq cs w : ℤ) - 2

section Rot
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)

/-- The maps of the group generated by the `R^j ∘ w`, `(j, w) ∈ H`; `R` commutes with `W`. -/
def grp (ρ : Equiv.Perm (Vt cs χ)) (H : Set (ℤ × W)) : Set (CPFVtx B → CPFVtx B) :=
  {T | ∃ q ∈ Subgroup.closure {q : Multiplicative ℤ × W | (Multiplicative.toAdd q.1, q.2) ∈ H},
    T = after cs χ (ρ ^ Multiplicative.toAdd q.1) q.2}

/-- The orbit complex on `CPF(W)` of the group generated by the maps `R^j ∘ w`, `(j, w) ∈ H`. -/
noncomputable def KH (ρ : Equiv.Perm (Vt cs χ)) (H : Set (ℤ × W)) : Finset (Finset (AtomOf (CPFVtx B))) :=
  ROTCM.orbitS (cpf cs χ) (grp cs χ ρ H)

end Rot

/-- **Theorem D of the fan paper (rotations).** `FANGAPB.EH χ H` is the printed space `E`, and `s` is its dimension over `ℂ`. -/
def Theorem_D : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs), IsIrreducible M →
  ∃ ρ σ : Equiv.Perm (Vt cs χ), IsRS cs χ ρ σ ∧ ∀ (H : Set (ℤ × W)) (s : ℕ), s = Module.finrank ℂ (FANGAPB.EH χ H) →
    -- (1)
    (IsPure (KH cs χ ρ H) ∧ dim (KH cs χ ρ H) = (s : ℤ) - 1 ∧ REM8.IsHCM (KH cs χ ρ H) ∧ IsCM (KH cs χ ρ H)) ∧
    -- (2)
    (Module.Free ℤ (homology (KH cs χ ρ H) ((s : ℤ) - 1)) ∧ Module.Finite ℤ (homology (KH cs χ ρ H) ((s : ℤ) - 1)) ∧
      Module.finrank ℤ (homology (KH cs χ ρ H) ((s : ℤ) - 1)) = (χ.order + 1) ^ s ∧
      (∀ i : ℤ, i ≠ (s : ℤ) - 1 → Subsingleton (homology (KH cs χ ρ H) i)) ∧
      ∑ A ∈ KH cs χ ρ H, (-1 : ℤ) ^ (A.card + 1) = -(-(χ.order : ℤ) - 1) ^ s ∧
      Nonempty (ContinuousMap.HomotopyEquiv (P7C55S.Realization (KH cs χ ρ H))
        (P7C55S.SphereWedge ((s : ℤ) - 1) ((χ.order + 1) ^ s)))) ∧
    -- (3)
    (∀ (k : ℤ) (u : W),
      (∀ p ∈ H, ∃ p' ∈ H, ∀ v ∈ verts (cpf cs χ),
        after cs χ (ρ ^ p.1) p.2 (after cs χ (ρ ^ k) u v) = after cs χ (ρ ^ k) u (after cs χ (ρ ^ p'.1) p'.2 v)) →
      Set.BijOn (ROTHOM.imA (after cs χ (ρ ^ k) u)) (verts (KH cs χ ρ H)) (verts (KH cs χ ρ H)) ∧
      ROTHOM.TRACEZ (KH cs χ ρ H) (ROTHOM.imA (after cs χ (ρ ^ k) u)) s
        (Module.finrank ℂ ↥(FANGAPB.EH χ H ⊓ FANGAPB.Eig χ (k, u))) χ.order) ∧
    -- (4)
    ∃ p : ℤ × W, KH cs χ ρ H = KF cs χ (ρ ^ p.1) p.2 ∧ FANGAPB.EH χ H = FANGAPB.Eig χ p ∧
      ∀ τ ∈ cpf cs χ, (∀ p' ∈ H, τ.image (after cs χ (ρ ^ p'.1) p'.2) = τ) ↔ τ.image (after cs χ (ρ ^ p.1) p.2) = τ

/-! ## Convex polytopes -/

/-- The diagram `M` is, up to the names of the nodes, the diagram `N` with the nodes `0, …, n - 1`. (The text of the library
definition `FUSSCLASS.OfType`, whose module cannot be loaded beside `ClusterFan.Statements`.) -/
def OfType {B : Type} (M : CoxeterMatrix B) {n : ℕ} (N : CoxeterMatrix (Fin n)) : Prop := ∃ e : B ≃ Fin n, ∀ i j, M i j = N (e i) (e j)

/-- The cases of Theorem A (1) of the geometry paper: `n ≤ 2`, or type `A_3`, or `m = 1` and type `A_4` or `B_3`. -/
def Small {B : Type} [Fintype B] (M : CoxeterMatrix B) (m : ℕ) : Prop :=
  Fintype.card B ≤ 2 ∨ OfType M (CoxeterMatrix.A 3) ∨
    m = 1 ∧ (OfType M (CoxeterMatrix.A 4) ∨ OfType M (CoxeterMatrix.B 3))

/-- **Theorem A of the geometry paper.** `VIII11M.Fanm χ st m` is `Fan_m` of Definitions 2.9 and 2.11, written with places; `st` is the
printed permutation `i ↦ i*` of the nodes. -/
def Theorem_GeoA : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs), IsIrreducible M →
  ∃ st : B → B, FUSSLEM.IsStar χ st ∧ ∀ m : ℕ, 1 ≤ m →
    -- (1)
    (Small M m → IsFaceFanOfPolytope (VIII11M.Fanm χ st m) ∧ IsNormalFanOfPolytope (VIII11M.Fanm χ st m)) ∧
    -- (2)
    (¬ Small M m →
      (∀ f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ, ConvexOn ℝ Set.univ f →
        (∀ σ ∈ VIII11M.Fanm χ st m, ∃ L : (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ, ∀ z ∈ σ, f z = L z) →
        ∃ L : (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] ℝ, ∀ z, f z = L z) ∧
      ¬ IsFaceFanOfPolytope (VIII11M.Fanm χ st m) ∧ ¬ IsNormalFanOfPolytope (VIII11M.Fanm χ st m))

/-! ## The cluster stability space -/

section Stab
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  (χ : F16.Bicolouring cs)

/-- The cluster stability space of the colouring: the pairs `(φ, ψ) ∈ 𝒯 × 𝒯` such that for some cluster `C` and all `a ∈ C` the
number `q_C(φ)_a + i q_C(ψ)_a` lies in the half-plane `{z ≠ 0, 0 ≤ arg z < π}`. -/
def SW : Set (↥(VIII10A.TT χ) × ↥(VIII10A.TT χ)) :=
  {z | ∃ (c : B → B →₀ ℝ) (G : B → VIII10A.Lbl cs → ℝ), FANCHAR.Lists χ c ∧ VIII10A.IsG χ c G ∧
    ∀ i, ((VIII10A.qC G z.1.1 i : ℝ) : ℂ) + ((VIII10A.qC G z.2.1 i : ℝ) : ℂ) * Complex.I ∈ CLCHART.Hhalf}

/-- `P` forgets the element of `W` and keeps the coordinates in the cone: the point `∑ λ_v ρ_1(v) + ∑ μ_v' ρ_2(v')` of the cone of a
linked pair `(A, A')` goes to `(φ, ψ)`, where `ψ(b)` is the coefficient `λ_v` of the vertex `v ∈ A` over the label `b` and `φ(b)` is the
coefficient `μ_v'` of the vertex `v' ∈ A'` over `b`. Each point lies in such a cone. -/
def IsForget (P : CLCHART.VC cs → ↥(VIII10A.TT χ) × ↥(VIII10A.TT χ)) : Prop :=
  (∀ z : CLCHART.VC cs, ∃ A A', LinkedFacets cs χ A A' ∧ (CLCHART.toVC cs).symm z ∈ coneOf cs χ A A') ∧
  ∀ A A' : Finset (CPFVtx B), LinkedFacets cs χ A A' → ∀ lam mu : CPFVtx B → ℝ, (∀ v, 0 ≤ lam v) → (∀ v, 0 ≤ mu v) →
    ∀ b : VIII10A.Lbl cs,
      (P (CLCHART.toVC cs (∑ v ∈ A, lam v • rho cs χ false v + ∑ v ∈ A', mu v • rho cs χ true v))).1.1 b
        = ∑ v ∈ A' with v.root = b.1, mu v ∧
      (P (CLCHART.toVC cs (∑ v ∈ A, lam v • rho cs χ false v + ∑ v ∈ A', mu v • rho cs χ true v))).2.1 b
        = ∑ v ∈ A with v.root = b.1, lam v

/-- The set `U(C, A)` for the cluster listed by `c` and the subset of the `c i`, `i ∈ β`. -/
def chartSet {c : B → B →₀ ℝ} (hc : FANCHAR.Lists χ c) (G : B → VIII10A.Lbl cs → ℝ) (β : Finset B) :
    Set (↥(VIII10A.TT χ) × ↥(VIII10A.TT χ)) :=
  {z | (∀ i ∈ β, 0 < z.2.1 (CLHALF.lab hc i)) ∧ ∀ i ∉ β, 0 < VIII10A.qC G z.1.1 i}

/-- The chart `w_C(φ, ψ) = q_C(φ) + i q̄_C(ψ)`, with `q̄_C(ψ)_a = ∑_b K_ab ψ(b)`. -/
noncomputable def chart (G K : B → VIII10A.Lbl cs → ℝ) (z : ↥(VIII10A.TT χ) × ↥(VIII10A.TT χ)) (i : B) : ℂ :=
  ((VIII10A.qC G z.1.1 i : ℝ) : ℂ) + ((FLISO3.qbar K z.2.1 i : ℝ) : ℂ) * Complex.I

end Stab

/-- **Theorem B of the geometry paper**, for the cluster stability space of the colouring and for the space `𝒮` of Bridgeland and Ruddat
of each exchange graph that belongs to `W`. `CLFOLDOPP.Orb cs` is `V_ℂ^reg / W`. -/
def Theorem_GeoB : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs), IsIrreducible M →
  ∃ P : CLCHART.VC cs → ↥(VIII10A.TT χ) × ↥(VIII10A.TT χ), IsForget cs χ P ∧
    (∃ Ψ : CLFOLDOPP.Orb cs ≃ₜ ↥(SW cs χ), ∀ e : ↥(CLCHART.Reg cs), (Ψ (CLFOLDOPP.oc cs e)).1 = P e.1) ∧
    ∀ (A : CLCHART.TropAtlas) (s₀ : A.V) (e₀ : B ≃ A.I s₀), (∀ i j, A.v s₀ (e₀ i) (e₀ j) = CLCHART.v0 χ i j) →
      ∃ T : ↥(VIII10A.TT χ) ≃ₜ A.X,
        (∀ G, VIII10A.IsG χ CLCHART.O G → ∀ φ i, (T φ).1 s₀ (e₀ i) = VIII10A.qC G φ.1 i) ∧
        ∃ Ψ : CLFOLDOPP.Orb cs ≃ₜ ↥A.S, ∀ e : ↥(CLCHART.Reg cs),
          (Ψ (CLFOLDOPP.oc cs e)).1 = (T (P e.1).1, T (P e.1).2)

/-- **Theorem C of the geometry paper.** The charts of the cluster stability space are the maps `w_C` on the sets `U(C, A)`. The space
`V_ℂ^reg / W` has the complex structure for which the quotient map is locally biholomorphic, so a homeomorphism from it is biholomorphic
if and only if, near each regular point and in each chart, it is given by a holomorphic map with an invertible derivative. -/
def Theorem_GeoC : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs), IsIrreducible M →
  -- the charts: they cover the space, their domains are open and lie in the space, and each is a homeomorphism onto an open set
  (∀ z ∈ SW cs χ, ∃ (c : B → B →₀ ℝ) (hc : FANCHAR.Lists χ c) (G K : B → VIII10A.Lbl cs → ℝ) (β : Finset B),
    VIII10A.IsG χ c G ∧ FLISO3.IsK χ c K ∧ z ∈ chartSet cs χ hc G β) ∧
  (∀ (c : B → B →₀ ℝ) (hc : FANCHAR.Lists χ c) (G K : B → VIII10A.Lbl cs → ℝ) (β : Finset B),
    VIII10A.IsG χ c G → FLISO3.IsK χ c K →
      IsOpen (chartSet cs χ hc G β) ∧ chartSet cs χ hc G β ⊆ SW cs χ ∧
      Topology.IsOpenEmbedding (fun z : ↥(chartSet cs χ hc G β) => chart cs χ G K z.1)) ∧
  -- the changes of the charts are holomorphic
  (∀ (c c' : B → B →₀ ℝ) (hc : FANCHAR.Lists χ c) (hc' : FANCHAR.Lists χ c') (G K G' K' : B → VIII10A.Lbl cs → ℝ)
    (β β' : Finset B), VIII10A.IsG χ c G → FLISO3.IsK χ c K → VIII10A.IsG χ c' G' → FLISO3.IsK χ c' K' →
    ∀ z ∈ chartSet cs χ hc G β ∩ chartSet cs χ hc' G' β', ∃ g : (B → ℂ) → B → ℂ, AnalyticAt ℂ g (chart cs χ G K z) ∧
      ∀ᶠ z' in nhds z, chart cs χ G' K' z' = g (chart cs χ G K z')) ∧
  -- the biholomorphic map
  ∃ Ψ : CLFOLDOPP.Orb cs ≃ₜ ↥(SW cs χ),
    ∀ (e : ↥(CLCHART.Reg cs)) (c : B → B →₀ ℝ) (hc : FANCHAR.Lists χ c) (G K : B → VIII10A.Lbl cs → ℝ) (β : Finset B),
      VIII10A.IsG χ c G → FLISO3.IsK χ c K → (Ψ (CLFOLDOPP.oc cs e)).1 ∈ chartSet cs χ hc G β →
      ∃ g : (B → ℂ) → B → ℂ, AnalyticAt ℂ g (CLFOLDOPP.vc cs e.1) ∧ (fderiv ℂ g (CLFOLDOPP.vc cs e.1)).IsInvertible ∧
        ∀ᶠ e' : ↥(CLCHART.Reg cs) in nhds e, chart cs χ G K (Ψ (CLFOLDOPP.oc cs e')).1 = g (CLFOLDOPP.vc cs e'.1)

end ClusterFan.Challenge
