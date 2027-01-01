/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base027.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F27.Defs

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The matrix `D(z) = (1 + z²) I - 2 z N` over `ℝ[z]`, indexed by `B` (for `N = chebN M` its determinant is
`detPoly M Finset.univ`, which is indexed by the subtype of `Finset.univ`). -/
noncomputable def chebPolyMat [DecidableEq B] (N : Matrix B B ℝ) : Matrix B B (Polynomial ℝ) :=
  Matrix.of fun u v => (if u = v then 1 + Polynomial.X ^ 2 else 0) - Polynomial.C (2 * N u v) * Polynomial.X

/-- The generating-function matrix `G(z) = ∑_j U_j(N) z^j = ∑_j V_{j+1}(N) z^j` over `ℝ⟦z⟧`, entrywise
(its `(t, s)` entry is the power series of the theorem of record `pathGF`). -/
noncomputable def chebGFMat [Fintype B] [DecidableEq B] (N : Matrix B B ℝ) : Matrix B B (PowerSeries ℝ) :=
  Matrix.of fun u s => PowerSeries.mk fun j => chebV N (j + 1) u s

/-- The Chebyshev generating function `D(z) G(z) = I` over `ℝ⟦z⟧` for the matrix `N`. -/
def ChebGF [Fintype B] [DecidableEq B] (N : Matrix B B ℝ) : Prop :=
  (chebPolyMat N).map (fun p => (p : PowerSeries ℝ)) * chebGFMat N = 1

def ChebFacts [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  (∀ s : B, χ.colour s = true → ∀ k : ℕ,
      CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ k) (simpleRoot s) =
        colVec (chebV (chebN M) (2 * k + 1)) s + colVec (chebV (chebN M) (2 * k)) s) ∧
    (∀ s : B, χ.colour s = false → ∀ k : ℕ, 1 ≤ k →
      -CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ k) (simpleRoot s) =
        colVec (chebV (chebN M) (2 * k)) s + colVec (chebV (chebN M) (2 * k - 1)) s) ∧
    ∀ (j : ℕ) (t s : B), (χ.colour t = χ.colour s ↔ Even j) → chebV (chebN M) j t s = 0

/-- word for word the conclusion of the theorem of record `pathGF`. finite irreducible `W`); -/
def PathGFFacts [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) : Prop :=
  ∀ s t : B,
    (detPoly M Finset.univ : PowerSeries ℝ) * PowerSeries.mk (fun j => chebV (chebN M) (j + 1) t s) =
      PowerSeries.C (pathWeight M s t) * (PowerSeries.X : PowerSeries ℝ) ^ (coxeterGraph M).dist s t *
        (detPoly M (Finset.univ \ pathSet M s t) : PowerSeries ℝ)

/-- word for word the conclusion of the theorem of record `irred`. finite `W`); -/
def IrredFacts (cs : CoxeterSystem M W) : Prop :=
  ∀ J : Set B, ((coxeterGraph M).induce J).Connected → ∀ U : Submodule ℝ (B →₀ ℝ),
    U ≤ Submodule.span ℝ (simpleRoot '' J) →
      (∀ j ∈ J, ∀ u ∈ U, CoxeterSystem.geometricRepresentation cs (cs.simple j) u ∈ U) →
        U = ⊥ ∨ U = Submodule.span ℝ (simpleRoot '' J)

end F27.Defs
