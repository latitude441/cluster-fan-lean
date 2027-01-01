/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base024.Glue
public import Library.Base024.Dual
public import Library.Base024.Parity
public import Library.Base024.OddComp
public import Library.Base024.Frame
public import Library.Base024.PosW
public import Library.Base024.NoSq
public import Library.Base024.JiAnti
public import Library.Base024.Cplx

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F24

attribute [local instance high] Finset.decidableDforallFinset

open F1

/-! ## 5. The theorems -/

section OddComp

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- Let `w x :
Then the pointwise fixer `W_Z` of `Z = Fix σ(w)` is `x W_{B \ T} x⁻¹`: -/
theorem fixer_eq_conj_parabolic [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (w x : W) (T : Set B)
    (hV4 : LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - 1) =
      Submodule.map (CoxeterSystem.geometricRepresentation cs x) (Submodule.span ℝ (ω '' T)))
    (u : W) :
    (∀ v ∈ LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - 1),
        CoxeterSystem.geometricRepresentation cs u v = v) ↔
      x⁻¹ * u * x ∈ parabolic cs Tᶜ := by
  exact OddComp.fixer_eq_conj_parabolic cs hω w x T hV4 u

/-- "the number of irreducible components of W_Z of odd rank
is congruent to e-(w) mod 2 and is at most e-(w)"; With `W_Z = x W_{B \ T} x⁻¹`
((a)), the irreducible components of `W_Z` are the conjugates of the `W_L`, `L` a connected component of the
Coxeter graph induced on `B \ T`, of rank `|L|`; they are counted by `oddComp M T`. -/
theorem oddComp_mod_two_and_le [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (w x : W) (T : Set B)
    (hV4 : LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - 1) =
      Submodule.map (CoxeterSystem.geometricRepresentation cs x) (Submodule.span ℝ (ω '' T))) :
    oddComp M T % 2 = eMinus cs w % 2 ∧ oddComp M T ≤ eMinus cs w := by
  exact OddComp.oddComp_mod_two_and_le cs hω w x T hV4

/-- m not in L u {j} (dual bases)"; for every
`J ⊆ B`, the vectors orthogonal to every `α_m`, `m ∈ J`, are the span of the `ω_i`, `i ∉ J`. For every Coxeter
matrix with fundamental weights (no finiteness of `W` is needed: a family of fundamental weights makes the
Gram matrix invertible). -/
theorem orthogonal_simpleRoots_eq_span [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (J : Set B) :
    {v : B →₀ ℝ | ∀ m ∈ J, CoxeterMatrix.geometricForm M (simpleRoot m) v = 0} =
      (Submodule.span ℝ (ω '' Jᶜ) : Set (B →₀ ℝ)) := by
  exact Dual.orthogonal_simpleRoots_eq_span M hω J

/-- m not in L u
{j}", "kappa <= L u {j}, so T n kappa = empty"; for
`κ ⊆ B`, `j ∈ B` and `L ⊆ B` with `κ \ {j} ⊆ L` (the library's "kappa <= L u {j}"), the orthogonal complement of
`ℝ α_j + span {α_m : m ∈ L}` is `span {ω_t : t ∈ T}`, `T = (L ∪ {j})ᶜ`, and `T ⊆ κᶜ` (the library's "T <= kappa'"). -/
theorem gapNonsimple_span [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (κ : Set B) (j : B) (L : Set B) (hκL : κ \ {j} ⊆ L) :
    LinearMap.BilinForm.orthogonal (CoxeterMatrix.geometricForm M)
        (Submodule.span ℝ {simpleRoot j} ⊔ Submodule.span ℝ (simpleRoot '' L)) =
      Submodule.span ℝ (ω '' (L ∪ {j})ᶜ) ∧ (L ∪ {j})ᶜ ⊆ κᶜ := by
  exact Dual.gapNonsimple_span M hω κ j L hκL

end OddComp

section Frame

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `θ` a permutation of `B` preserving `M` (a diagram
automorphism), `T` a `θ`-stable set of nodes, and `u₁ : Then `u₁ ∈ W_{B \ T}`. (Neither
colour-preservation nor irreducibility nor `θ² = 1` is used: -/
theorem frameCentre_a [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (θ : Equiv.Perm B) (hM : ∀ i j, M (θ i) (θ j) = M i j)
    (T : Set B) (hT : ∀ i, θ i ∈ T ↔ i ∈ T) (u₁ : W)
    (hu₁ : ∀ r ∈ T, CoxeterSystem.geometricRepresentation cs u₁ (thetaV θ (ω r)) = ω (θ r)) :
    u₁ ∈ parabolic cs Tᶜ := by
  exact Frame.frameCentre_a cs hω θ hM T hT u₁ hu₁

/-- Setting
of (a) with `θ` an involution and `t ∈ T`: `x = ω_t - ω_{θ t}` satisfies `-(σ(u₁) (θ x)) = x`. Only `θ² = 1`, the
`θ`-stability of `T` and the hypothesis on `u₁` are used; `hM`, finiteness and the fundamental-weight property
of `ω` are not, and are dropped (the strongest true form). -/
theorem frameCentre_b1 (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) (θ : Equiv.Perm B)
    (hθ : ∀ i, θ (θ i) = i) (T : Set B) (hT : ∀ i, θ i ∈ T ↔ i ∈ T) (t : B) (ht : t ∈ T) (u₁ : W)
    (hu₁ : ∀ r ∈ T, CoxeterSystem.geometricRepresentation cs u₁ (thetaV θ (ω r)) = ω (θ r)) :
    -(CoxeterSystem.geometricRepresentation cs u₁ (thetaV θ (ω t - ω (θ t)))) = ω t - ω (θ t) := by
  exact Frame.frameCentre_b1 cs ω θ hθ T hT t ht u₁ hu₁

/-- For `x = ω_t - ω_{θ t}`:
`x^⊥ = span ({α_k : k ≠ t, θ t} ∪ {β})`. The library's `θ t ≠ t` is not needed and is dropped (the strongest
true form: for `θ t = t` both sides are the whole space). -/
theorem frameCentre_b2 [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (θ : Equiv.Perm B) (t : B) (β : B →₀ ℝ)
    (hβ : β ∈ roots cs) (hθβ : thetaV θ β = β) (hβt : β t ≠ 0) :
    {v : B →₀ ℝ | CoxeterMatrix.geometricForm M v (ω t - ω (θ t)) = 0} =
      (Submodule.span ℝ (simpleRoot '' {k | k ≠ t ∧ k ≠ θ t} ∪ {β}) : Set (B →₀ ℝ)) := by
  exact Frame.frameCentre_b2 cs hω θ t β hβ hθβ hβt

/--
for `θ t ≠ t` and `y = ±(ω_t - ω_{θ t})` there are `g ∈ W`, `r ∈ B` and `c > 0` with `σ(g) y = c ω_r`. -/
theorem frameCentre_c [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (θ : Equiv.Perm B) (t : B) (htθ : θ t ≠ t)
    (hBP : ∃ β ∈ roots cs, thetaV θ β = β ∧ β t ≠ 0) :
    ∀ y ∈ ({ω t - ω (θ t), -(ω t - ω (θ t))} : Set (B →₀ ℝ)),
      ∃ (g : W) (r : B) (c : ℝ), 0 < c ∧ CoxeterSystem.geometricRepresentation cs g y = c • ω r := by
  exact Frame.frameCentre_c cs hω θ t htθ hBP

end Frame

section PosW

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- Then G is invertible and every entry of G^-1 is > 0";
for a finite Coxeter system with connected Coxeter graph, the Gram matrix is invertible and its inverse has
positive entries. -/
theorem gram_inv_pos [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hirr : IsIrreducible M) :
    IsUnit (gram M) ∧ ∀ i j, 0 < (gram M)⁻¹ i j := by
  exact PosW.gram_inv_pos cs hirr

/-- `ω_i = ∑_j (ω i j) α_j` with every `ω i j > 0`. -/
theorem fundamentalWeight_coeff_pos [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hirr : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) :
    ∀ i j, 0 < ω i j := by
  exact PosW.fundamentalWeight_coeff_pos cs hirr hω

theorem geometricForm_fundamentalWeights_pos [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hirr : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) :
    ∀ i j, 0 < CoxeterMatrix.geometricForm M (ω i) (ω j) := by
  exact PosW.geometricForm_fundamentalWeights_pos cs hirr hω

/-- G_root = L G_geom L"; the Cartan matrix of the simple roots `l_i α_i`, `A_l i j = 2 l_j / l_i · G i j`, has positive inverse
(every crystallographic Cartan matrix is one of them). -/
theorem cartan_inv_pos [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hirr : IsIrreducible M) :
    ∀ l : B → ℝ, (∀ i, 0 < l i) →
      ∀ i j, 0 < (Matrix.of fun a b => 2 * l b / l a * gram M a b)⁻¹ i j := by
  exact PosW.cartan_inv_pos cs hirr

/-- for every `g ∈ W` and all `a b`, `B(σ(g) ω_a, σ(g) ω_b) > 0`. -/
theorem chamberVertices_pos [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hirr : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) :
    ∀ g : W, ∀ a b, 0 < CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs g (ω a))
      (CoxeterSystem.geometricRepresentation cs g (ω b)) := by
  intro g a b
  rw [Glue.geometricForm_geometricRepresentation]
  exact geometricForm_fundamentalWeights_pos cs hirr hω a b

end PosW

section NoSquare

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem noSquare [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (r z : B →₀ ℝ)
    (hr : r ≠ 0) (hz : z ≠ 0) :
    ∃ α ∈ roots cs, CoxeterMatrix.geometricForm M α r ≠ 0 ∧ CoxeterMatrix.geometricForm M α z ≠ 0 := by
  exact NoSq.noSquare cs hirr r z hr hz

theorem sign_of_mem_chamber (cs : CoxeterSystem M W) (v : W) (x x' : B →₀ ℝ)
    (hxx' : (x ∈ (fun y => CoxeterSystem.geometricRepresentation cs v y) '' closedChamber M ∧
        x' ∈ (fun y => CoxeterSystem.geometricRepresentation cs v y) '' closedChamber M) ∨
      (-x ∈ (fun y => CoxeterSystem.geometricRepresentation cs v y) '' closedChamber M ∧
        -x' ∈ (fun y => CoxeterSystem.geometricRepresentation cs v y) '' closedChamber M)) :
    ∀ α ∈ roots cs, 0 ≤ CoxeterMatrix.geometricForm M α x * CoxeterMatrix.geometricForm M α x' := by
  exact NoSq.sign_of_mem_chamber cs v x x' hxx'

end NoSquare

section JIAnti

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- for every edge `{x, x'}` and every root `α`, `B(α, r x) B(α, r x') ≥ 0`. Then no face `{x, x̄}` has
`r x̄ = -r x`. (Irreducibility and (N) are not used.) -/
theorem jiAnti_no_antipodal_edge [Finite W] (cs : CoxeterSystem M W) {V : Type} [LinearOrder V]
    (X : Finset (Finset V)) (hX : IsComplex X) (r : V → B →₀ ℝ)
    (hr : ∀ x, ({x} : Finset V) ∈ X → r x ≠ 0)
    (hE : ∀ x x', ({x, x'} : Finset V) ∈ X → ∀ α ∈ roots cs,
      0 ≤ CoxeterMatrix.geometricForm M α (r x) * CoxeterMatrix.geometricForm M α (r x')) :
    ∀ x xbar : V, r xbar = -r x → ({x, xbar} : Finset V) ∉ X := by
  exact JiAnti.jiAnti_no_antipodal_edge cs X hX r hr hE

/-- every
vertex `x` has a vertex `x̄` with `r x̄ = -r x`. The library's "V(X) != empty" is not needed (`{∅}` is join-irreducible). -/
theorem jiAnti [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) {V : Type} [LinearOrder V]
    (X : Finset (Finset V)) (hX : IsComplex X) (r : V → B →₀ ℝ)
    (hr : ∀ x, ({x} : Finset V) ∈ X → r x ≠ 0)
    (hE : ∀ x x', ({x, x'} : Finset V) ∈ X → ∀ α ∈ roots cs,
      0 ≤ CoxeterMatrix.geometricForm M α (r x) * CoxeterMatrix.geometricForm M α (r x'))
    (hN : ∀ x, ({x} : Finset V) ∈ X → ∃ xbar, ({xbar} : Finset V) ∈ X ∧ r xbar = -r x) :
    JoinIrreducible X := by
  exact JiAnti.joinIrreducible_of_noSquare cs (fun r' z hr' hz => noSquare cs hirr r' z hr' hz) X hX r
    hr hE hN

end JIAnti

section LocGlob

/-- `G`, `BAD` vertex sets covering
the vertices of `O`; `Γ` a graph; (S) for every edge `{z, z'}` of `O` inside
`G`, `Φ z ∪ Φ z'` lies in one component of `Γ`; (BR-comp) (`BRComp`).
Then `⋃_{z ∈ G} Φ z` lies in one component of `Γ`. a vertex in both is treated as
a `G`-vertex. -/
theorem locGlob {V V' : Type} [LinearOrder V] (O : Finset (Finset V)) (hO : IsComplex O)
    (hconn : SkeletonConnected O) (G BAD : Finset V)
    (hcov : ∀ v, ({v} : Finset V) ∈ O → v ∈ G ∨ v ∈ BAD) (Γ : SimpleGraph V') (Φ : V → Set V')
    (hNE : ∀ z ∈ G, ({z} : Finset V) ∈ O → (Φ z).Nonempty)
    (hS : ∀ z ∈ G, ∀ z' ∈ G, ({z, z'} : Finset V) ∈ O → ∀ a ∈ Φ z, ∀ b ∈ Φ z', Γ.Reachable a b)
    (hC1 : ∀ z ∈ G, ({z} : Finset V) ∈ O → ∀ a ∈ Φ z, ∀ b ∈ Φ z, Γ.Reachable a b)
    (hBR : BRComp O G BAD Γ Φ) :
    ∀ z ∈ G, ∀ z' ∈ G, ({z} : Finset V) ∈ O → ({z'} : Finset V) ∈ O →
      ∀ a ∈ Φ z, ∀ b ∈ Φ z', Γ.Reachable a b := by
  exact Cplx.locGlob O hO hconn G BAD hcov Γ Φ hNE hS hC1 hBR

/-- With (NE) (as in `locGlob`), (BR) and (BE): (BR-comp). -/
theorem locGlob_V {V V' : Type} [LinearOrder V] (O : Finset (Finset V)) (hO : IsComplex O)
    (G BAD : Finset V) (Γ : SimpleGraph V') (Φ : V → Set V')
    (hNE : ∀ z ∈ G, ({z} : Finset V) ∈ O → (Φ z).Nonempty)
    (hBRv : ∀ w ∈ BAD, ∀ z ∈ G, ∀ z' ∈ G, ({z, w} : Finset V) ∈ O → ({z', w} : Finset V) ∈ O →
      ∀ a ∈ Φ z, ∀ b ∈ Φ z', Γ.Reachable a b)
    (hBE : ∀ w₁ ∈ BAD, ∀ w₂ ∈ BAD, w₁ ≠ w₂ → ({w₁, w₂} : Finset V) ∈ O →
      ∃ z ∈ G, ({z, w₁} : Finset V) ∈ O ∧ ({z, w₂} : Finset V) ∈ O) :
    BRComp O G BAD Γ Φ := by
  exact Cplx.locGlob_V O hO G BAD Γ Φ hNE hBRv hBE

end LocGlob

section Glue

/-- `O` a complex; no face of `O` holds two
distinct `P`-vertices); `Γ` a graph; `Φ c : Then the points `Φ u` (`u` a `U`-vertex) and `c p` (`p` a
`P`-vertex) lie in one component of `Γ` (any two are `Γ.Reachable`). The library's disjointness of `U` and `P` is
not needed and is dropped (the strongest true form; -/
theorem atomGlue {V V' : Type} [LinearOrder V] (O : Finset (Finset V)) (hO : IsComplex O)
    (U P : Finset V)
    (hind : ∀ s ∈ O, ∀ p ∈ s, ∀ p' ∈ s, p ∈ P → p' ∈ P → p = p') (Γ : SimpleGraph V') (Φ c : V → V')
    (hΦ : ∀ u ∈ U, ∀ u' ∈ U, ({u, u'} : Finset V) ∈ O → Φ u = Φ u' ∨ Γ.Adj (Φ u) (Φ u'))
    (hCL : ∀ p ∈ P, ∀ u ∈ U, ({p, u} : Finset V) ∈ O → Γ.Adj (c p) (Φ u))
    (hconn : SkeletonConnected (induced O (U ∪ P))) :
    ∀ a ∈ Φ '' {u | u ∈ U ∧ ({u} : Finset V) ∈ O} ∪ c '' {p | p ∈ P ∧ ({p} : Finset V) ∈ O},
      ∀ b ∈ Φ '' {u | u ∈ U ∧ ({u} : Finset V) ∈ O} ∪ c '' {p | p ∈ P ∧ ({p} : Finset V) ∈ O},
        Γ.Reachable a b := by
  exact Cplx.atomGlue O hO U P hind Γ Φ c hΦ hCL hconn

/-- Z) = 0, U nonempty => O[U u P] is connected"; For a `ℤ`-homology `(e - 1)`-sphere `O` and vertex sets `U`, `P`: if
`H~^{e-2}(O[(U ∪ P)ᶜ]; (No `e ≥ 2`, no disjointness
and no independence are needed; with a `U`-vertex, "connected" in the library's sense.) -/
theorem fpfree_skeletonConnected {V : Type} [LinearOrder V] [Fintype V] (O : Finset (Finset V)) (e : ℤ)
    (hO : IsHomologySphere O (e - 1)) (U P : Finset V)
    (hAD : Subsingleton (cohomology (induced O (U ∪ P)ᶜ) (e - 2))) :
    SkeletonConnected (induced O (U ∪ P)) := by
  exact Cplx.fpfree_skeletonConnected O e hO U P hAD

/-- gives H~_0(O+[U u P]) =
H~^{e+-2}(O+[BAD - P]) = 0, so O+[U u P] ... is connected: Then 2.3."; ℤ) = 0`, the conclusion of `atomGlue`
holds (as in `atomGlue` and `fpfree_skeletonConnected`, no `e ≥ 2` and no disjointness of `U` and `P`). -/
theorem fpfree_glue {V V' : Type} [LinearOrder V] [Fintype V] (O : Finset (Finset V)) (e : ℤ)
    (hO : IsHomologySphere O (e - 1)) (U P : Finset V)
    (hind : ∀ s ∈ O, ∀ p ∈ s, ∀ p' ∈ s, p ∈ P → p' ∈ P → p = p') (Γ : SimpleGraph V') (Φ c : V → V')
    (hΦ : ∀ u ∈ U, ∀ u' ∈ U, ({u, u'} : Finset V) ∈ O → Φ u = Φ u' ∨ Γ.Adj (Φ u) (Φ u'))
    (hCL : ∀ p ∈ P, ∀ u ∈ U, ({p, u} : Finset V) ∈ O → Γ.Adj (c p) (Φ u))
    (hAD : Subsingleton (cohomology (induced O (U ∪ P)ᶜ) (e - 2))) :
    ∀ a ∈ Φ '' {u | u ∈ U ∧ ({u} : Finset V) ∈ O} ∪ c '' {p | p ∈ P ∧ ({p} : Finset V) ∈ O},
      ∀ b ∈ Φ '' {u | u ∈ U ∧ ({u} : Finset V) ∈ O} ∪ c '' {p | p ∈ P ∧ ({p} : Finset V) ∈ O},
        Γ.Reachable a b := by
  exact atomGlue O hO.1 U P hind Γ Φ c hΦ hCL (fpfree_skeletonConnected O e hO U P hAD)

end Glue

end F24
