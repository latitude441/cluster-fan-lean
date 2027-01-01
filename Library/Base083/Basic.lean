/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Main
public import Library.Base048.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Hermitian

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F83

open F1 F16

open scoped Polynomial

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Xi

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- A cluster: -/
def IsCluster [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) : Prop :=
  C ∈ gammaC χ ∧ ∀ D ∈ gammaC χ, C ⊆ D → C = D

end Xi

section Witness

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- `h = χ.order`, and `0` if there is none.  On `aPos` it is THE
level of `a` (`levIdx_spec`, `levIdx_eq`). -/
noncomputable def levIdx [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : ℕ :=
  if h : ∃ i, i ≤ χ.order + 1 ∧ a ∈ lev χ i then Nat.find h else 0

/-- the level index read in `ℤ/2(h+2)`, i.e. `ζ(a) = exp(iπ levIdx(a)/(h+2))`
(`k(R^m(-α_i)) = 2m`, `k(R^m(α_j)) = 2m+1`; `k(α_i) = h` for `i` white, `k(-α_j) = h+1` for `j` black). -/
noncomputable def kDec [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    ZMod (2 * (χ.order + 2)) :=
  (levIdx χ a : ZMod (2 * (χ.order + 2)))

end Witness

section Chain

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- the
product of the `t_a = rootRefl cs a`, `a ∈ C ∩ Π^(i)`.  Only the levels `0 .. h+1` occur (`Π^(h+2) = Π^(0)` as
sets). -/
noncomputable def chainU [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (θ : ℕ) : W :=
  ((((List.range (χ.order + 2)).reverse).filter (fun i => decide (i ≤ θ))).map (F48.levProd χ C)).prod

/--  `v_C(θ) = U_C(θ)⁻¹ c`, `c = c_b c_w = χ.prod true * χ.prod false`
(`v_C(θ)` runs down a maximal chain `1 = v_C(h+1) < ⋯ < v_C(-1) = c` of `[1, c]`). -/
noncomputable def chainV [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (θ : ℕ) : W :=
  (chainU χ C θ)⁻¹ * (χ.prod true * χ.prod false)

noncomputable def labelY [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (p : ℕ)
    (b : B →₀ ℝ) : B →₀ ℝ :=
  CoxeterSystem.geometricRepresentation cs (chainV χ C (p + 1)) (xv χ b)

end Chain

section Inputs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/--  The labels `x_a = (1 - c)⁻¹ a`,
`a ∈ C`, of every cluster `C` span `V`.  (A cluster is a reduced reflection factorisation of `c = c_b c_w` in level
order: the `x_a` of such a list are independent). -/
def ClusterSpans [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → Submodule.span ℝ (xv χ '' (C : Set (B →₀ ℝ))) = ⊤

end Inputs

section Inputs2

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- Fomin-Zelevinsky, Fomin-Reading; not in proj): every
cluster has `|B|` elements. -/
def ClusterPure [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → C.card = Fintype.card B

end Inputs2

section Window

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `a^`: `a` itself if its level is `≤ θ` ("in the window"),
else its deck lift `-c⁻¹ a` (the deck transformation `T⁻¹`). -/
noncomputable def winLift [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (θ : ℕ) (a : B →₀ ℝ) :
    B →₀ ℝ :=
  if levIdx χ a ≤ θ then a
  else -CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false)⁻¹) a

/-- `ε_b(a)`. `1` in the window, `-1` for a lifted root. -/
noncomputable def winSign [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (θ : ℕ) (a : B →₀ ℝ) : ℝ :=
  if levIdx χ a ≤ θ then 1 else -1

/-- `E(a, b)`. `κ(a)` is the level `k_a` in the window and
`k_a - (h + 2)` for a lifted root (an integer: no natural subtraction). -/
noncomputable def elapsed [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (θ : ℕ) (a : B →₀ ℝ) : ℤ :=
  (θ : ℤ) - (if levIdx χ a ≤ θ then (levIdx χ a : ℤ) else (levIdx χ a : ℤ) - ((χ.order : ℤ) + 2))

end Window

section Orient

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

def OrG (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (a a' : B → B →₀ ℝ), Function.Injective a → Function.Injective a' →
    IsCluster χ (Finset.univ.image a) → IsCluster χ (Finset.univ.image a') →
    ∀ G : Matrix B B ℝ, (∀ j, a' j = ∑ i, G i j • winLift χ (levIdx χ (a' j) + 1) (a i)) →
      SignType.sign (Matrix.det (Matrix.of fun i j =>
          Real.sin (Real.pi * (elapsed χ (levIdx χ (a' j) + 1) (a i) : ℝ) / ((χ.order : ℝ) + 2)) * G i j)) =
        SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a) *
          SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a')

/--  (GO) AT ONE `(W, χ)`: the window matrix `G` itself has determinant of sign `o(C) o(C')` (the weight
`φ = 1` of the fork's Conjecture RR). -/
def GoSign (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (a a' : B → B →₀ ℝ), Function.Injective a → Function.Injective a' →
    IsCluster χ (Finset.univ.image a) → IsCluster χ (Finset.univ.image a') →
    ∀ G : Matrix B B ℝ, (∀ j, a' j = ∑ i, G i j • winLift χ (levIdx χ (a' j) + 1) (a i)) →
      SignType.sign (Matrix.det G) =
        SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a) *
          SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a')

def GoDet (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (a a' : B → B →₀ ℝ), Function.Injective a → Function.Injective a' →
    IsCluster χ (Finset.univ.image a) → IsCluster χ (Finset.univ.image a') →
    ∀ G : Matrix B B ℝ, (∀ j, a' j = ∑ i, G i j • winLift χ (levIdx χ (a' j) + 1) (a i)) →
      Matrix.det G * (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a =
        (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a'

end Orient

section CQ

/-- The clock matrix of a function `φ : ℤ → ℝ`: the entry `(i, j)` is
`φ(E i j) * G i j` (`E` the elapsed times, `G` the window coordinates; rows `C`, columns `C'`). -/
noncomputable def wt {ι : Type*} (φ : ℤ → ℝ) (E : ι → ι → ℤ) (G : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => φ (E i j) * G i j

/--  `σ(e) = sin(π e/(h+2))`. -/
noncomputable def sineClock (h : ℕ) (e : ℤ) : ℝ :=
  Real.sin (Real.pi * (e : ℝ) / ((h : ℝ) + 2))

/-- along the cosine clock `t ↦ cos(t (E - (h+2)/2)) ∘ G`,
`0 ≤ t ≤ π/(h+2)`, the determinant never vanishes. -/
def NondegCos (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / ((h : ℝ) + 2)),
    (wt (fun e => Real.cos (t * ((e : ℝ) - ((h : ℝ) + 2) / 2))) E G).det ≠ 0

/--  AM ("absolutely monotone at the corner" after the shift `x = x_c + y`): every coefficient `≥ 0`. -/
def IsAM (f : ℝ[X]) : Prop :=
  ∀ i : ℕ, 0 ≤ f.coeff i

/-- entry `(i, j)` is `T_(2E i j - h - 2)(u) * G i j` (CQ writes `T_|2E-h-2|`; `T_(-k) = T_k`).  `Z(cos(t/2))` is the
determinant of the cosine clock `cos(t(E - (h+2)/2)) ∘ G`, `Z(1) = det G`. -/
noncomputable def cornerDet (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ) : ℝ[X] :=
  Matrix.det (Matrix.of fun i j => Polynomial.Chebyshev.T ℝ (2 * E i j - (h : ℤ) - 2) * Polynomial.C (G i j))

/-- NOT
proved. `det G ≠ 0` and every coefficient of `s0 Z(u0 + y)` is `≥ 0`,
`s0 = sign det G`, `u0 = cos(π/(2h))`. -/
def CAM (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  G.det ≠ 0 ∧
    IsAM (Polynomial.taylor (Real.cos (Real.pi / (2 * (h : ℝ))))
      (Polynomial.C ((SignType.sign G.det : SignType) : ℝ) * cornerDet h E G))

/-- whenever
`Z = T_h^r Z_r`, `s0 Z_r(u0) ≥ 0` (at a non-maximal level `Z_r(u0) = 0`; CQ states it per peeled block, and the
product of the block conditions is this one).  Implied by `CAM` (`peelSide_of_cam`). -/
def PeelSide (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (r : ℕ) (Zr : ℝ[X]), cornerDet h E G = Polynomial.Chebyshev.T ℝ (h : ℤ) ^ r * Zr →
    0 ≤ ((SignType.sign G.det : SignType) : ℝ) * Zr.eval (Real.cos (Real.pi / (2 * (h : ℝ))))

def CAMAll (Pair : (h n : ℕ) → (Fin n → Fin n → ℤ) → Matrix (Fin n) (Fin n) ℝ → Prop) : Prop :=
  ∀ (h n : ℕ) (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ), Pair h n E G → CAM h E G

/-- The condition `sign det G = sign det R`. It is used with `R = R_C⁻¹ R_C'` (the coordinates of
the roots of `C'` in the basis `C`, rows and columns in the orders of `G`). -/
def GO {n : ℕ} (G R : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  SignType.sign G.det = SignType.sign R.det

end CQ

section PairDef

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- The window data of a pair of clusters, indexed by `Fin n`: `h = χ.order` and, up to an enumeration `e : B ≃ Fin n`,
`E` and `G'` are the elapsed times and the window coordinates of two clusters `a` and `a'`. -/
def U3PairAt (cs : CoxeterSystem M W) (χ : Bicolouring cs) (h n : ℕ) (E : Fin n → Fin n → ℤ)
    (G' : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  χ.order = h ∧ ∃ (e : B ≃ Fin n) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ),
    Function.Injective a ∧ Function.Injective a' ∧
      IsCluster χ (Finset.univ.image a) ∧ IsCluster χ (Finset.univ.image a') ∧
      (∀ j, a' j = ∑ i, G i j • winLift χ (levIdx χ (a' j) + 1) (a i)) ∧
      (∀ i j, E i j = elapsed χ (levIdx χ (a' (e.symm j)) + 1) (a (e.symm i))) ∧
      ∀ i j, G' i j = G (e.symm i) (e.symm j)

end PairDef

section OpenInput

def NondegCosAllU3 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
      ∀ (h n : ℕ) (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ),
        U3PairAt cs χ h n E G → NondegCos h E G

end OpenInput

section STR

open Matrix

/-- at `s = δ = π/(h+2)` it is
the fork's sine clock `σ(e) = sin(π e/(h+2))`. -/
noncomputable def arc (s δ : ℝ) (e : ℤ) : ℝ :=
  Real.sin (s * ((e : ℝ) - 1) + δ)

/-- s > 0, δ > 0, s h + δ < π}`. -/
def InTri (h : ℕ) (s δ : ℝ) : Prop :=
  0 < s ∧ 0 < δ ∧ s * (h : ℝ) + δ < Real.pi

/--  TRI: on all of `T_h` the sine arc keeps the sign of `det G`:
`sign det(φ_(s,δ)(E) ∘ G) = sign det G`. -/
def Tri (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ s δ : ℝ, InTri h s δ → SignType.sign (wt (arc s δ) E G).det = SignType.sign G.det

/-- entry `(i, j)` is
`exp(i s (E i j - 1)) * G i j`. -/
noncomputable def phased {n : ℕ} (s : ℝ) (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => Complex.exp (((s * ((E i j : ℝ) - 1) : ℝ) : ℂ) * Complex.I) * (G i j : ℂ)

/--  (`ψ_j` complex here; `ArcAngles` asks for real ones.) -/
def EigenAngles {n : ℕ} (T0 : Matrix (Fin n) (Fin n) ℂ) (ψ : Fin n → ℂ) : Prop :=
  ((T0.map star)⁻¹ * T0).charpoly =
    ∏ j, (Polynomial.X - Polynomial.C (Complex.exp (2 * ψ j * Complex.I)))

def ArcAngles (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → s * (h : ℝ) < Real.pi →
    (phased s E G).det ≠ 0 ∧ ∃ ψ : Fin n → ℝ, EigenAngles (phased s E G) (fun j => (ψ j : ℂ)) ∧
      ∀ j, 0 ≤ ψ j ∧ ψ j ≤ s * (h : ℝ)

/-- `H` positive definite Hermitian on `ℂ^n`; stated without `ComplexOrder`.  `Hᴴ = H` and
`Re(vᴴ H v) > 0` for every `v ≠ 0`. -/
def HermPos {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  H.IsHermitian ∧ ∀ v : Fin n → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ (H *ᵥ v)).re

/--  The `H`-Gram matrix `XXᴴ H XX` of the columns of `XX` is real. -/
def LagFrame {n : ℕ} (H XX : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i j, ((XXᴴ * H * XX) i j).im = 0

noncomputable def pencilR {n : ℕ} (XX YY : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ((XX⁻¹ * YY).map star)⁻¹ * (XX⁻¹ * YY)

/-- `τ_L' τ_L`. `τ_XX v = XX conj(XX⁻¹ v)`, and
`reflPair XX YY = τ_YY τ_XX = YY conj(YY⁻¹ XX) XX⁻¹` (complex linear). -/
noncomputable def reflPair {n : ℕ} (XX YY : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  YY * (YY⁻¹ * XX).map star * XX⁻¹

/-- `exp(2iβ P)`. -/
noncomputable def rot {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) (β : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  1 + (Complex.exp (2 * (β : ℂ) * Complex.I) - 1) • Matrix.vecMulVec w (star w ᵥ* H)

/-- Rellich.  If `R` is `H`-unitary, `wᴴ H w = 1`,
`β ≥ 0` and `e^(iφ_k)` are the eigenvalues of `R` (with multiplicity), then the eigenvalues of `exp(2iβP) R` are
`e^(iφ'_k)` with `φ'_k ≥ φ_k` for every `k` and `Σ φ' = Σ φ + 2β`. -/
def MonoStep : Prop :=
  ∀ (n : ℕ) (H R : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) (β : ℝ) (φ : Fin n → ℝ),
    HermPos H → Rᴴ * H * R = H → star w ⬝ᵥ (H *ᵥ w) = 1 → 0 ≤ β →
    R.charpoly = ∏ k, (Polynomial.X - Polynomial.C (Complex.exp ((φ k : ℂ) * Complex.I))) →
    ∃ φ' : Fin n → ℝ,
      (rot H w β * R).charpoly = ∏ k, (Polynomial.X - Polynomial.C (Complex.exp ((φ' k : ℂ) * Complex.I))) ∧
      (∀ k, φ k ≤ φ' k) ∧ ∑ k, φ' k = ∑ k, φ k + 2 * β

/-- 2): invertible frames
`XX 0, .., XX N`, each Lagrangian for `H`; step `t` changes one column `q t`: `(XX t)⁻¹ XX (t+1)` is the identity except
column `q t`, whose diagonal entry is `g_t e^(i s j_t)` (`g_t` real, `≠ 0`; `j_t ≥ 0` the level rise); the total rise
is `n h`; `XX N = e^(ish) XX 0 Gr` (`Gr` real invertible: the same lines, levels `+ h`); -/
def LagPath (h : ℕ) {n : ℕ} (s : ℝ) (H T0 : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ (N M : ℕ) (XX : ℕ → Matrix (Fin n) (Fin n) ℂ) (q : ℕ → Fin n) (g : ℕ → ℝ) (j : ℕ → ℕ)
    (Gr : Matrix (Fin n) (Fin n) ℝ),
    M ≤ N ∧ (∀ t ≤ N, (XX t).det ≠ 0 ∧ LagFrame H (XX t)) ∧
    (∀ t < N, g t ≠ 0 ∧
      ((XX t)⁻¹ * XX (t + 1)) (q t) (q t) =
        (g t : ℂ) * Complex.exp (((s * (j t : ℝ) : ℝ) : ℂ) * Complex.I) ∧
      ∀ a b : Fin n, b ≠ q t → ((XX t)⁻¹ * XX (t + 1)) a b = if a = b then 1 else 0) ∧
    ∑ t ∈ Finset.range N, j t = n * h ∧
    Gr.det ≠ 0 ∧ XX N = Complex.exp (((s * (h : ℝ) : ℝ) : ℂ) * Complex.I) • (XX 0 * Gr.map (fun x : ℝ => (x : ℂ))) ∧
    (XX 0)⁻¹ * XX M = T0

def TriOfArcAngles : Prop :=
  ∀ (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ), G.det ≠ 0 → ArcAngles h E G → Tri h E G

end STR

section Classes

/-- Frobenius-König, Brualdi-Ryser. no `p × q` zero submatrix with
`p + q = k`, `p, q ≥ 1` (rows `S`, columns `T`, `|S| + |T| = k`, `A i j = 0` on `S × T` forces `S = ∅` or `T = ∅`). -/
def FullyIndec {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  ∀ S T : Finset (Fin k), S.card + T.card = k → (∀ i ∈ S, ∀ j ∈ T, A i j = 0) → S = ∅ ∨ T = ∅

/-- rows `f`, columns `g` (injective `Fin k → Fin n`) whose square block
`G.submatrix f g` is fully indecomposable and sits on the diagonal of a block upper triangular form of `G`, with a
witness `(U, V)` (the rows and columns of the earlier classes): `|U| = |V|`, `U` disjoint from the rows, `V` from the
columns, `G i j = 0` for `i ∉ U`, `j ∈ V`, and for `i ∉ U ∪ rows`, `j ∈ V ∪ columns`. -/
def IsClass {n k : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (f g : Fin k → Fin n) : Prop :=
  Function.Injective f ∧ Function.Injective g ∧ FullyIndec (G.submatrix f g) ∧
    ∃ U V : Finset (Fin n), U.card = V.card ∧ (∀ a, f a ∉ U) ∧ (∀ b, g b ∉ V) ∧
      (∀ i j, i ∉ U → j ∈ V → G i j = 0) ∧
      (∀ i j, i ∉ U → (∀ a, f a ≠ i) → (j ∈ V ∨ ∃ b, g b = j) → G i j = 0)

end Classes

section Secular

/-- the lifts extended by `α_(j+d+1) = α_j + 2π`. `α (j+1)`,
and `α 0 + 2π` for the last gap `j = d`. -/
noncomputable def gapEnd {d : ℕ} (α : Fin (d + 1) → ℝ) (j : Fin (d + 1)) : ℝ :=
  if h : (j : ℕ) + 1 < d + 1 then α ⟨(j : ℕ) + 1, h⟩ else α 0 + 2 * Real.pi

noncomputable def secF {d : ℕ} (α p : Fin (d + 1) → ℝ) (t : ℝ) : ℝ :=
  ∑ k, p k * Real.cot ((t - α k) / 2)

/--
For strictly increasing points `α` in one turn (`α_d < α_0 + 2π`), positive weights `p` and every real `y`, there is a
root `t j` of `F = y` in every gap `(α j, gapEnd α j)`. -/
def SecularInterlace : Prop :=
  ∀ (d : ℕ) (α p : Fin (d + 1) → ℝ) (y : ℝ), StrictMono α → α (Fin.last d) < α 0 + 2 * Real.pi →
    (∀ k, 0 < p k) →
    ∃ t : Fin (d + 1) → ℝ, ∀ j, α j < t j ∧ t j < gapEnd α j ∧ secF α p (t j) = y

end Secular

section Closed

def GoDetAll : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs, GoDet cs χ

def ClusterSpansAll : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs, ClusterSpans χ

def DetU3All : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
      ∀ (h n : ℕ) (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ),
        U3PairAt cs χ h n E G → G.det ≠ 0

end Closed

section TaskProps

def T65_elapsed_mem : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ :
    Bicolouring cs), ∀ (p : ℕ), p ≤ χ.order + 1 → ∀ (a : B →₀ ℝ), 0 ≤ elapsed χ (p + 1) a ∧ elapsed χ (p + 1) a ≤
    (χ.order : ℤ) + 2

def T65_window_support_sine_pos : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ χ : Bicolouring cs, (∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ
    (levIdx χ a)) → ClusterSpans χ → ClusterPure χ → (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (b : B →₀ ℝ) (p : ℕ),
    p ≤ χ.order + 1 → b ∈ lev χ p → labelY cs χ C p b = CoxeterSystem.geometricRepresentation cs (chainV χ C p) (xv χ
    b)) → (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (θ : ℕ) (v : B →₀ ℝ), ∃ g : (B →₀ ℝ) → ℝ, v = ∑ a ∈ C, g a •
    winLift χ θ a) → (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (θ : ℕ) (v : B →₀ ℝ) (g : (B →₀ ℝ) → ℝ), v = ∑ a ∈ C,
    g a • winLift χ θ a → CoxeterSystem.geometricRepresentation cs (chainV χ C θ) (xv χ v) = ∑ a ∈ C, (winSign χ θ a *
    g a) • xv χ a) → ∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (b : B →₀ ℝ) (p : ℕ), p ≤ χ.order + 1 → b ∈ lev χ p →
    ∀ (g : (B →₀ ℝ) → ℝ), b = ∑ a ∈ C, g a • winLift χ (p + 1) a → ∀ a ∈ C, g a ≠ 0 → 0 < Real.sin (Real.pi * (elapsed
    χ (p + 1) a : ℝ) / ((χ.order : ℝ) + 2))

/-- their types word for word) at every finite irreducible `(W, χ)`. -/
def T65Inputs : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ χ : Bicolouring cs, (∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ
    (levIdx χ a)) ∧ ClusterSpans χ ∧ ClusterPure χ ∧ (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (b : B →₀ ℝ) (p : ℕ),
    p ≤ χ.order + 1 → b ∈ lev χ p → labelY cs χ C p b = CoxeterSystem.geometricRepresentation cs (chainV χ C p) (xv χ
    b)) ∧ (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (θ : ℕ) (v : B →₀ ℝ), ∃ g : (B →₀ ℝ) → ℝ, v = ∑ a ∈ C, g a •
    winLift χ θ a) ∧ (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (θ : ℕ) (v : B →₀ ℝ) (g : (B →₀ ℝ) → ℝ), v = ∑ a ∈ C,
    g a • winLift χ θ a → CoxeterSystem.geometricRepresentation cs (chainV χ C θ) (xv χ v) = ∑ a ∈ C, (winSign χ θ a *
    g a) • xv χ a)

end TaskProps

section F83New

/-- every entry of the support of
`G` has elapsed time `1 ≤ E ≤ h + 1`. -/
def WindowRangeU3 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ (h n : ℕ) (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ), U3PairAt cs χ h n E G →
      ∀ i j, G i j ≠ 0 → 1 ≤ E i j ∧ E i j ≤ (h : ℤ) + 1

/--  The Route Theorem (count 0, the fork's Theorem E /
G / Cor. G'; hand only) says every W-covered class is `LagCovered`. -/
def LagCovered (h : ℕ) {k : ℕ} (ES : Fin k → Fin k → ℤ) (GS : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  ∃ (m : ℕ) (E' : Fin m → Fin m → ℤ) (G' : Matrix (Fin m) (Fin m) ℝ) (f g : Fin k → Fin m),
    IsClass G' f g ∧ (∀ a b, ES a b = E' (f a) (g b)) ∧ GS = G'.submatrix f g ∧
    ∀ s : ℝ, 0 < s → s * (h : ℝ) < Real.pi →
      ∃ H : Matrix (Fin m) (Fin m) ℂ, HermPos H ∧ LagPath h s H (phased s E' G')

/-- it is exactly the
part the Lean chain does not reach; `NondegCosAllU3` implies it (it is no stronger than the target). -/
def NondegCosOpenClasses : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ (h n : ℕ) (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ), U3PairAt cs χ h n E G →
    ∀ (k : ℕ) (f g : Fin k → Fin n), IsClass G f g → 2 ≤ k →
      ¬ LagCovered h (fun a b => E (f a) (g b)) (G.submatrix f g) →
      NondegCos h (fun a b => E (f a) (g b)) (G.submatrix f g)

def T145_arcAngles_of_lagPath : Prop :=
  ∀ (hM0 : MonoStep) (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ)
    (hP : ∀ s : ℝ, 0 < s → s * (h : ℝ) < Real.pi →
      ∃ H : Matrix (Fin n) (Fin n) ℂ, HermPos H ∧ LagPath h s H (phased s E G)),
    ArcAngles h E G

def T199_secularInterlace : Prop :=
  SecularInterlace

def T200_monoStep_of_secular : Prop :=
  ∀ (hSI : SecularInterlace), MonoStep

def T202_nondegCos_fin_one : Prop :=
  ∀ (h : ℕ) (E : Fin 1 → Fin 1 → ℤ) (G : Matrix (Fin 1) (Fin 1) ℝ)
    (hE : 1 ≤ E 0 0 ∧ E 0 0 ≤ (h : ℤ) + 1) (hG : G 0 0 ≠ 0), NondegCos h E G

def T202_nondegCos_of_tri : Prop :=
  ∀ (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : G.det ≠ 0) (hT : Tri h E G), NondegCos h E G

def T203_nondegCos_of_classes : Prop :=
  ∀ (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ)
    (hcl : ∀ (k : ℕ) (f g : Fin k → Fin n), IsClass G f g →
      NondegCos h (fun a b => E (f a) (g b)) (G.submatrix f g)),
    NondegCos h E G

def T203_det_ne_zero_of_isClass : Prop :=
  ∀ {n k : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.det ≠ 0) (f g : Fin k → Fin n)
    (hc : IsClass G f g), (G.submatrix f g).det ≠ 0

def T203_nondegCos_class_of_nondegCos : Prop :=
  ∀ (h : ℕ) {n k : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ)
    (hND : NondegCos h E G) (f g : Fin k → Fin n) (hc : IsClass G f g),
    NondegCos h (fun a b => E (f a) (g b)) (G.submatrix f g)

def T204_arcAngles_of_class : Prop :=
  ∀ (h : ℕ) {m k : ℕ} (E : Fin m → Fin m → ℤ) (G : Matrix (Fin m) (Fin m) ℝ)
    (hA : ArcAngles h E G) (f g : Fin k → Fin m) (hc : IsClass G f g),
    ArcAngles h (fun a b => E (f a) (g b)) (G.submatrix f g)

def T206_windowRange_u3 : Prop :=
  ∀ (hmem : T65_elapsed_mem) (hsin : T65_window_support_sine_pos) (hin : T65Inputs), WindowRangeU3

def T207_detU3All_of_goDet : Prop :=
  ∀ (hGD : GoDetAll) (hCS : ClusterSpansAll), DetU3All

def HX141 : Prop := TriOfArcAngles

def HX145 : Prop := T145_arcAngles_of_lagPath

/-- the secular equation has a root in every gap. -/
def HX199 : Prop := T199_secularInterlace

def HX200 : Prop := T200_monoStep_of_secular

/-- classes of size 1; -/
def HX202 : Prop := T202_nondegCos_fin_one ∧ T202_nondegCos_of_tri

def HX203 : Prop := T203_nondegCos_of_classes ∧ T203_det_ne_zero_of_isClass ∧ T203_nondegCos_class_of_nondegCos

def HX204 : Prop := T204_arcAngles_of_class

def HX206 : Prop := T206_windowRange_u3

def HX207 : Prop := T207_detU3All_of_goDet

def F83Plugs : Prop := HX141 ∧ HX145 ∧ HX199 ∧ HX200 ∧ HX202 ∧ HX203 ∧ HX204

end F83New

end F83
