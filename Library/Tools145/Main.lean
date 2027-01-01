/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Main
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT145

open Matrix

/-! ## The definitions -/
section Defs

/-- The clock matrix of a function `φ : ℤ → ℝ`: the entry `(i, j)` is
`φ(E i j) * G i j` (`E` the elapsed times, `G` the window coordinates; rows `C`, columns `C'`). -/
noncomputable def wt {ι : Type*} (φ : ℤ → ℝ) (E : ι → ι → ℤ) (G : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => φ (E i j) * G i j

/--  `σ(e) = sin(π e/(h+2))`. -/
noncomputable def sineClock (h : ℕ) (e : ℤ) : ℝ :=
  Real.sin (Real.pi * (e : ℝ) / ((h : ℝ) + 2))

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

def OrientMOfTri : Prop :=
  ∀ (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ), Tri h E G →
    SignType.sign (wt (sineClock h) E G).det = SignType.sign G.det

end Defs

section Refl

lemma conj_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    (A * B).map star = A.map star * B.map star :=
  Matrix.map_mul (f := starRingEnd ℂ)

lemma conj_one (n : ℕ) : (1 : Matrix (Fin n) (Fin n) ℂ).map star = 1 := by
  ext i j
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

lemma conj_conj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (A.map star).map star = A := by
  ext i j
  simp

lemma conj_adjoint {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Aᴴ.map star = (A.map star)ᴴ := by
  ext i j
  simp

lemma conj_inv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.det ≠ 0) :
    (A⁻¹).map star = (A.map star)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv (A := A.map star) (B := (A⁻¹).map star)
  rw [← conj_mul, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA), conj_one]

noncomputable def antiMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  A * (A⁻¹).map star

lemma reflPair_anti {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) :
    reflPair X Y = antiMat Y * (antiMat X).map star := by
  unfold reflPair antiMat
  rw [conj_mul, conj_mul, conj_conj]
  simp only [mul_assoc]

/-- `τ_ZZ τ_YY τ_YY τ_XX = τ_ZZ τ_XX` (`τ_YY² = 1`). -/
theorem reflPair_mul {n : ℕ} (XX YY ZZ : Matrix (Fin n) (Fin n) ℂ) (hY : YY.det ≠ 0) :
    reflPair YY ZZ * reflPair XX YY = reflPair XX ZZ := by
  have hmid : (ZZ⁻¹ * YY) * (YY⁻¹ * XX) = ZZ⁻¹ * XX := by
    calc
      _ = ZZ⁻¹ * (YY * YY⁻¹) * XX := by simp only [mul_assoc]
      _ = _ := by rw [Matrix.mul_nonsing_inv YY (isUnit_iff_ne_zero.mpr hY), mul_one]
  unfold reflPair
  calc
    _ = (ZZ * (ZZ⁻¹ * YY).map star) * (YY⁻¹ * YY) * (YY⁻¹ * XX).map star * XX⁻¹ := by
      simp only [mul_assoc]
    _ = ZZ * ((ZZ⁻¹ * YY).map star * (YY⁻¹ * XX).map star) * XX⁻¹ := by
      rw [Matrix.nonsing_inv_mul YY (isUnit_iff_ne_zero.mpr hY), mul_one]
      simp only [mul_assoc]
    _ = _ := by rw [← conj_mul, hmid]

lemma gram_conj {n : ℕ} (H X : Matrix (Fin n) (Fin n) ℂ) (hL : LagFrame H X) :
    (Xᴴ * H * X).map star = Xᴴ * H * X := by
  ext i j
  apply Complex.ext <;> simp [hL i j]

lemma antiMat_form {n : ℕ} (H X : Matrix (Fin n) (Fin n) ℂ)
    (hX : X.det ≠ 0) (hL : LagFrame H X) :
    (antiMat X)ᴴ * H * antiMat X = H.map star := by
  have hc : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv X (isUnit_iff_ne_zero.mpr hX)
  have hcancel : (X⁻¹)ᴴ * (Xᴴ * H * X) * X⁻¹ = H := by
    calc
      _ = (X * X⁻¹)ᴴ * H * (X * X⁻¹) := by
        rw [Matrix.conjTranspose_mul X X⁻¹]
        simp only [mul_assoc]
      _ = _ := by rw [hc]; simp
  calc
    _ = ((X⁻¹).map star)ᴴ * (Xᴴ * H * X) * (X⁻¹).map star := by
      unfold antiMat
      rw [Matrix.conjTranspose_mul X ((X⁻¹).map star)]
      simp only [mul_assoc]
    _ = ((X⁻¹).map star)ᴴ * ((Xᴴ * H * X).map star) * (X⁻¹).map star := by
      rw [gram_conj H X hL]
    _ = ((X⁻¹)ᴴ * (Xᴴ * H * X) * X⁻¹).map star := by
      simp only [conj_mul, conj_adjoint]
    _ = H.map star := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A.map star) hcancel

/-- For Lagrangian frames, `τ_YY τ_XX` is `H`-unitary. -/
theorem reflPair_unitary {n : ℕ} (H XX YY : Matrix (Fin n) (Fin n) ℂ) (hH : HermPos H) (hX : XX.det ≠ 0)
    (hY : YY.det ≠ 0) (hLX : LagFrame H XX) (hLY : LagFrame H YY) :
    (reflPair XX YY)ᴴ * H * reflPair XX YY = H := by
  rw [reflPair_anti, Matrix.conjTranspose_mul (antiMat YY) ((antiMat XX).map star)]
  calc
    _ = ((antiMat XX).map star)ᴴ * ((antiMat YY)ᴴ * H * antiMat YY) * (antiMat XX).map star := by
      simp only [mul_assoc]
    _ = ((antiMat XX).map star)ᴴ * H.map star * (antiMat XX).map star := by
      rw [antiMat_form H YY hY hLY]
    _ = ((antiMat XX)ᴴ * H * antiMat XX).map star := by
      rw [conj_mul, conj_mul, conj_adjoint]
    _ = H := by rw [antiMat_form H XX hX hLX, conj_conj]

/-- "in the frame of `L'` the matrix of
`τ_L' τ_L` is the `R` of Theorem A". -/
theorem reflPair_charpoly {n : ℕ} (XX YY : Matrix (Fin n) (Fin n) ℂ) (hX : XX.det ≠ 0) (hY : YY.det ≠ 0) :
    (reflPair XX YY).charpoly = (pencilR XX YY).charpoly := by
  have hUV : (XX⁻¹ * YY) * (YY⁻¹ * XX) = 1 := by
    calc
      _ = XX⁻¹ * (YY * YY⁻¹) * XX := by simp only [mul_assoc]
      _ = 1 := by
        rw [Matrix.mul_nonsing_inv YY (isUnit_iff_ne_zero.mpr hY), mul_one,
          Matrix.nonsing_inv_mul XX (isUnit_iff_ne_zero.mpr hX)]
  have hinv : ((XX⁻¹ * YY).map star)⁻¹ = (YY⁻¹ * XX).map star := by
    apply Matrix.inv_eq_right_inv (A := (XX⁻¹ * YY).map star) (B := (YY⁻¹ * XX).map star)
    rw [← conj_mul, hUV, conj_one]
  unfold reflPair pencilR
  rw [Matrix.charpoly_mul_comm (YY * (YY⁻¹ * XX).map star) XX⁻¹,
    ← mul_assoc, Matrix.charpoly_mul_comm (XX⁻¹ * YY) ((YY⁻¹ * XX).map star), hinv]

lemma form_mulVec {n : ℕ} (H A : Matrix (Fin n) (Fin n) ℂ) (v w : Fin n → ℂ) :
    star (A *ᵥ v) ⬝ᵥ (H *ᵥ (A *ᵥ w)) = star v ⬝ᵥ ((Aᴴ * H * A) *ᵥ w) := by
  simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, mul_assoc]

lemma normalize_form {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (hH : HermPos H)
    (v : Fin n → ℂ) (hv : v ≠ 0) :
    ∃ w : Fin n → ℂ, star w ⬝ᵥ (H *ᵥ w) = 1 ∧
      Matrix.vecMulVec w (star w ᵥ* H) =
        (star v ⬝ᵥ (H *ᵥ v))⁻¹ • Matrix.vecMulVec v (star v ᵥ* H) := by
  let b := star v ⬝ᵥ (H *ᵥ v)
  have hb : 0 < b.re := hH.2 v hv
  have him : b.im = 0 := by
    have he := congrArg Complex.im (hH.1.star_dotProduct_mulVec_comm v v)
    change -b.im = b.im at he
    linarith
  have hreal : (b.re : ℂ) = b := by apply Complex.ext <;> simp [him]
  have hb0 : b ≠ 0 := by intro hz; have := hb; rw [hz] at this; simpa using this
  let a : ℂ := (Real.sqrt b.re : ℂ)
  have ha : a ≠ 0 := by
    show ((Real.sqrt b.re : ℝ) : ℂ) ≠ 0
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hb).ne'
  have haa : a * a = b := by
    calc
      a * a = ((Real.sqrt b.re * Real.sqrt b.re : ℝ) : ℂ) := by push_cast; rfl
      _ = (b.re : ℂ) := by rw [Real.mul_self_sqrt hb.le]
      _ = b := hreal
  have hstar : star a⁻¹ = a⁻¹ := by simp [a]
  have hi : a⁻¹ * a⁻¹ = b⁻¹ := by rw [← haa, _root_.mul_inv_rev]
  let w := a⁻¹ • v
  refine ⟨w, ?_, ?_⟩
  · change star (a⁻¹ • v) ⬝ᵥ (H *ᵥ (a⁻¹ • v)) = 1
    rw [star_smul, hstar, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
    change a⁻¹ * (a⁻¹ * b) = 1
    rw [← mul_assoc, hi, inv_mul_cancel₀ hb0]
  · calc
      Matrix.vecMulVec w (star w ᵥ* H) =
          (a⁻¹ * a⁻¹) • Matrix.vecMulVec v (star v ᵥ* H) := by
        dsimp only [w]
        rw [star_smul, hstar, Matrix.smul_vecMul]
        ext i j
        simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
        ring
      _ = _ := by rw [hi]

lemma unitary_one_column {n : ℕ} (H X P : Matrix (Fin n) (Fin n) ℂ)
    (hH : HermPos H) (hX : X.det ≠ 0) (hP : Pᴴ * H * P = H)
    (q : Fin n) (μ : ℂ)
    (hfix : ∀ b : Fin n, b ≠ q → P *ᵥ X.col b = X.col b)
    (hdiag : (X⁻¹ * P * X) q q = μ) :
    ∃ w : Fin n → ℂ, star w ⬝ᵥ (H *ᵥ w) = 1 ∧
      P = 1 + (μ - 1) • Matrix.vecMulVec w (star w ᵥ* H) := by
  have hXX : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv X (isUnit_iff_ne_zero.mpr hX)
  have hiX : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X (isUnit_iff_ne_zero.mpr hX)
  obtain ⟨d, hd⟩ : ∃ d : Fin n → ℂ, d = P *ᵥ X.col q - X.col q := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : Fin n → ℂ, r = Pi.single q 1 ᵥ* X⁻¹ := ⟨_, rfl⟩
  -- `P X = X + d e_qᵀ`: `P` fixes the columns `b ≠ q` of `X`
  have hPX : P * X = X + Matrix.vecMulVec d (Pi.single q 1) := by
    ext a b
    have hc : (P * X) a b = (P *ᵥ X.col b) a := rfl
    rw [hc, Matrix.add_apply, Matrix.vecMulVec_apply]
    by_cases hb : b = q
    · subst hb
      rw [hd, Pi.single_eq_same, mul_one, Pi.sub_apply, Matrix.col_apply]
      ring
    · rw [hfix b hb, Pi.single_eq_of_ne hb, mul_zero, add_zero, Matrix.col_apply]
  -- `P = 1 + d rᵀ` with `r` the row `q` of `X⁻¹`
  have hrepr : P = 1 + Matrix.vecMulVec d r := by
    calc P = (P * X) * X⁻¹ := by rw [mul_assoc, hXX, mul_one]
      _ = 1 + Matrix.vecMulVec d r := by rw [hPX, add_mul, hXX, Matrix.vecMulVec_mul, hr]
  have hrd : r ⬝ᵥ d = μ - 1 := by
    rw [hr, hd, ← Matrix.dotProduct_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      ← Matrix.col_mul_eq_mulVec_col, ← Matrix.col_mul_eq_mulVec_col, hiX, single_one_dotProduct,
      Pi.sub_apply, Matrix.col_apply, Matrix.col_apply, hdiag, Matrix.one_apply_eq]
  -- `H`-orthogonality: `dᴴ H X e_b = 0` for `b ≠ q` (`P` is `H`-unitary and fixes `X e_b`)
  have horth : ∀ b : Fin n, b ≠ q → (star d ᵥ* H ᵥ* X) b = 0 := by
    intro b hb
    have hp := form_mulVec H P (X.col b) (X.col q)
    rw [hP, hfix b hb] at hp
    have hbd : star (X.col b) ⬝ᵥ (H *ᵥ d) = 0 := by
      rw [hd, Matrix.mulVec_sub, dotProduct_sub, hp, sub_self]
    have hdb : star d ⬝ᵥ (H *ᵥ X.col b) = 0 := by
      rw [← hH.1.star_dotProduct_mulVec_comm (X.col b) d, hbd, star_zero]
    rw [Matrix.dotProduct_mulVec] at hdb
    exact hdb
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, star d ᵥ* H ᵥ* X = κ • Pi.single q 1 := by
    refine ⟨(star d ᵥ* H ᵥ* X) q, ?_⟩
    funext b
    by_cases hb : b = q
    · subst hb
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · rw [horth b hb, Pi.smul_apply, Pi.single_eq_of_ne hb, smul_zero]
  have ht : star d ᵥ* H = κ • r := by
    calc star d ᵥ* H = (star d ᵥ* H ᵥ* X) ᵥ* X⁻¹ := by
          rw [Matrix.vecMul_vecMul, hXX, Matrix.vecMul_one]
      _ = κ • r := by rw [hκ, Matrix.smul_vecMul, hr]
  have hnorm : star d ⬝ᵥ (H *ᵥ d) = κ * (μ - 1) := by
    rw [Matrix.dotProduct_mulVec, ht, smul_dotProduct, hrd, smul_eq_mul]
  by_cases hd0 : d = 0
  · -- `d = 0`: `μ = 1` and `P = 1`
    have hμ : μ = 1 := by
      rw [hd0, dotProduct_zero] at hrd
      exact sub_eq_zero.mp hrd.symm
    have hx0 : X.col q ≠ 0 := by
      intro hz
      have h1 : (X⁻¹ * X).col q = X⁻¹ *ᵥ X.col q := Matrix.col_mul_eq_mulVec_col
      rw [hz, Matrix.mulVec_zero, hiX] at h1
      have h2 := congrFun h1 q
      simp at h2
    obtain ⟨w, hw, -⟩ := normalize_form H hH (X.col q) hx0
    refine ⟨w, hw, ?_⟩
    rw [hrepr, hd0, hμ, sub_self, zero_smul, Matrix.zero_vecMulVec]
  · -- `d ≠ 0`: `w = d / ‖d‖_H`
    obtain ⟨w, hw, hproj⟩ := normalize_form H hH d hd0
    have hb0 : star d ⬝ᵥ (H *ᵥ d) ≠ 0 := by
      intro hz
      have hp := hH.2 d hd0
      rw [hz] at hp
      simp at hp
    rw [hnorm] at hb0 hproj
    have hs : (μ - 1) * (κ * (μ - 1))⁻¹ * κ = 1 := by
      calc (μ - 1) * (κ * (μ - 1))⁻¹ * κ = (κ * (μ - 1)) * (κ * (μ - 1))⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ hb0
    refine ⟨w, hw, ?_⟩
    rw [hproj, ht, Matrix.vecMulVec_smul, smul_smul, smul_smul, hs, one_smul]
    exact hrepr

lemma exp_phase_star (b : ℝ) :
    star (Complex.exp ((b : ℂ) * Complex.I)) = (Complex.exp ((b : ℂ) * Complex.I))⁻¹ := by
  change (starRingEnd ℂ) (Complex.exp ((b : ℂ) * Complex.I)) = _
  rw [← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp

/-- two Lagrangian frames that differ in one column `q`
with `(XX⁻¹ YY)_qq = g e^(iβ)`, `g` real, give `τ_YY τ_XX = exp(2iβ P)`, `P` the `H`-orthogonal projector on a line. -/
theorem step_rotation {n : ℕ} (H XX YY : Matrix (Fin n) (Fin n) ℂ) (hH : HermPos H) (hX : XX.det ≠ 0)
    (hY : YY.det ≠ 0) (hLX : LagFrame H XX) (hLY : LagFrame H YY) (q : Fin n) (g β : ℝ) (hg : g ≠ 0)
    (hqq : (XX⁻¹ * YY) q q = (g : ℂ) * Complex.exp ((β : ℂ) * Complex.I))
    (hcol : ∀ a b : Fin n, b ≠ q → (XX⁻¹ * YY) a b = if a = b then 1 else 0) :
    ∃ w : Fin n → ℂ, star w ⬝ᵥ (H *ᵥ w) = 1 ∧ reflPair XX YY = rot H w β := by
  classical
  let U := XX⁻¹ * YY
  let A := XX⁻¹ * reflPair XX YY * XX
  have hiX : XX⁻¹ * XX = 1 := Matrix.nonsing_inv_mul XX (isUnit_iff_ne_zero.mpr hX)
  have hXX : XX * XX⁻¹ = 1 := Matrix.mul_nonsing_inv XX (isUnit_iff_ne_zero.mpr hX)
  have hiY : YY⁻¹ * YY = 1 := Matrix.nonsing_inv_mul YY (isUnit_iff_ne_zero.mpr hY)
  have hVU : (YY⁻¹ * XX) * U = 1 := by
    dsimp only [U]
    calc
      _ = YY⁻¹ * (XX * XX⁻¹) * YY := by simp only [mul_assoc]
      _ = 1 := by rw [hXX, mul_one, hiY]
  have hAU : A * U.map star = U := by
    dsimp only [A, reflPair]
    calc
      _ = (XX⁻¹ * YY) * (YY⁻¹ * XX).map star * (XX⁻¹ * XX) * U.map star := by
        simp only [mul_assoc]
      _ = U * ((YY⁻¹ * XX).map star * U.map star) := by
        rw [hiX, mul_one]
        simp only [U, mul_assoc]
      _ = U := by rw [← conj_mul, hVU, conj_one, mul_one]
  have hUc : ∀ b : Fin n, b ≠ q → U.col b = Pi.single b 1 := by
    intro b hb
    funext a
    show (XX⁻¹ * YY) a b = (Pi.single b 1 : Fin n → ℂ) a
    rw [hcol a b hb]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Pi.single_apply]
  have hBc : ∀ b : Fin n, b ≠ q → (U.map star).col b = Pi.single b 1 := by
    intro b hb
    funext a
    have he : U a b = (Pi.single b 1 : Fin n → ℂ) a := congrFun (hUc b hb) a
    show star (U a b) = (Pi.single b 1 : Fin n → ℂ) a
    rw [he]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Pi.single_apply]
  have hAc : ∀ b : Fin n, b ≠ q → A.col b = Pi.single b 1 := by
    intro b hb
    have he := congrArg (fun B : Matrix (Fin n) (Fin n) ℂ => B.col b) hAU
    rw [Matrix.col_mul_eq_mulVec_col, hBc b hb, Matrix.mulVec_single_one, hUc b hb] at he
    exact he
  have hAf : ∀ b : Fin n, b ≠ q → reflPair XX YY *ᵥ XX.col b = XX.col b := by
    intro b hb
    have hXA : XX * A = reflPair XX YY * XX := by
      dsimp only [A]
      calc
        _ = (XX * XX⁻¹) * reflPair XX YY * XX := by simp only [mul_assoc]
        _ = _ := by rw [hXX, one_mul]
    have he := congrArg (fun B : Matrix (Fin n) (Fin n) ℂ => B.col b) hXA
    rw [Matrix.col_mul_eq_mulVec_col, hAc b hb, Matrix.mulVec_single_one,
      Matrix.col_mul_eq_mulVec_col] at he
    exact he.symm
  have hrow : ∀ b : Fin n, b ≠ q → A q b = 0 := by
    intro b hb
    have he := congrFun (hAc b hb) q
    simpa [Pi.single_apply, hb, Ne.symm hb] using he
  have hentry : A q q * star (U q q) = U q q := by
    have he := congrArg (fun B : Matrix (Fin n) (Fin n) ℂ => B q q) hAU
    rw [Matrix.mul_apply] at he
    have heq : ∑ k : Fin n, A q k * (U.map star) k q = A q q * (U.map star) q q := by
      apply Finset.sum_eq_single q
      · intro b _ hb
        rw [hrow b hb, zero_mul]
      · simp
    rw [heq] at he
    exact he
  let z := Complex.exp ((β : ℂ) * Complex.I)
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hzstar : star z = z⁻¹ := exp_phase_star β
  have hgC : (g : ℂ) ≠ 0 := by exact_mod_cast hg
  have hUqq : U q q = (g : ℂ) * z := hqq
  have hdiag : A q q = Complex.exp (2 * (β : ℂ) * Complex.I) := by
    have hz2 : z * z = Complex.exp (2 * (β : ℂ) * Complex.I) := by
      dsimp only [z]
      rw [← Complex.exp_add]
      congr 1
      ring
    have hconjU : star (U q q) = (g : ℂ) * z⁻¹ := by
      rw [hUqq, star_mul, hzstar]
      simp [mul_comm]
    rw [hconjU, hUqq] at hentry
    have he : A q q = z * z := by
      apply (mul_right_cancel₀ (mul_ne_zero hgC (inv_ne_zero hz)))
      calc
        A q q * ((g : ℂ) * z⁻¹) = (g : ℂ) * z := hentry
        _ = (z * z) * ((g : ℂ) * z⁻¹) := by field_simp
    exact he.trans hz2
  obtain ⟨w, hw, hrot⟩ := unitary_one_column H XX (reflPair XX YY) hH hX
    (reflPair_unitary H XX YY hH hX hY hLX hLY) q
    (Complex.exp (2 * (β : ℂ) * Complex.I)) hAf hdiag
  exact ⟨w, hw, hrot⟩

end Refl

section ThmC

lemma charpoly_scalar {n : ℕ} (z : ℂ) :
    (z • (1 : Matrix (Fin n) (Fin n) ℂ)).charpoly =
      ∏ k : Fin n, (Polynomial.X - Polynomial.C z) := by
  have he : z • (1 : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal (fun _ : Fin n => z) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, Matrix.diagonal, hij]
  rw [he, Matrix.charpoly_diagonal]

lemma phase_ge_endpoint (a x : ℝ) (ha : a < 2 * Real.pi) (hx : 0 ≤ x)
    (he : Complex.exp ((x : ℂ) * Complex.I) = Complex.exp ((a : ℂ) * Complex.I)) : a ≤ x := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have hr := congrArg Complex.im hm
  norm_num [Complex.mul_im, Complex.mul_re] at hr
  have hm0 : 0 ≤ m := by
    by_contra hneg
    have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    have hp := mul_le_mul_of_nonneg_right hm1 (by positivity : 0 ≤ 2 * Real.pi)
    nlinarith
  have hmR : (0 : ℝ) ≤ m := by exact_mod_cast hm0
  have hp := mul_nonneg hmR (by positivity : 0 ≤ 2 * Real.pi)
  linarith

/-- a chain of `H`-unitary matrices from `R 0 = 1` to
`R N = e^(2ish)` by rank-one rotations of angles `s j_t ≥ 0` with `Σ j_t = n h`, `0 < s`, `s h < π`: the eigenvalues of
every `R M` are `e^(2iψ_k)` with `0 ≤ ψ_k ≤ s h`. -/
theorem arc_of_chain (hM0 : MonoStep) (h : ℕ) {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (hH : HermPos H) (s : ℝ)
    (hs : 0 < s) (hsh : s * (h : ℝ) < Real.pi) (R : ℕ → Matrix (Fin n) (Fin n) ℂ) (N M : ℕ) (hMN : M ≤ N)
    (j : ℕ → ℕ) (hU : ∀ t ≤ N, (R t)ᴴ * H * R t = H) (h0 : R 0 = 1)
    (hN : R N = Complex.exp (2 * ((s * (h : ℝ) : ℝ) : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ))
    (hstep : ∀ t < N, ∃ w : Fin n → ℂ, star w ⬝ᵥ (H *ᵥ w) = 1 ∧ R (t + 1) = rot H w (s * (j t : ℝ)) * R t)
    (hsum : ∑ t ∈ Finset.range N, j t = n * h) :
    ∃ ψ : Fin n → ℝ, (R M).charpoly =
        ∏ k, (Polynomial.X - Polynomial.C (Complex.exp (2 * (ψ k : ℂ) * Complex.I))) ∧
      ∀ k, 0 ≤ ψ k ∧ ψ k ≤ s * (h : ℝ) := by
  classical
  let phase : ℕ → (Fin n → ℝ) → Prop := fun t φ =>
    (R t).charpoly = ∏ k, (Polynomial.X - Polynomial.C (Complex.exp ((φ k : ℂ) * Complex.I)))
  have hreach : ∀ p q : ℕ, p ≤ q → q ≤ N → ∀ φ : Fin n → ℝ,
      phase p φ → (∑ k, φ k) = 2 * s * ∑ t ∈ Finset.range p, (j t : ℝ) →
      ∃ ψ : Fin n → ℝ, phase q ψ ∧ (∀ k, φ k ≤ ψ k) ∧
        (∑ k, ψ k) = 2 * s * ∑ t ∈ Finset.range q, (j t : ℝ) := by
    intro p q hpq
    induction q, hpq using Nat.le_induction with
    | base =>
        intro hpN φ hφ hsumφ
        exact ⟨φ, hφ, fun _ => le_refl _, hsumφ⟩
    | succ q hpq ih =>
        intro hqN φ hφ hsumφ
        obtain ⟨ψ, hψ, hmono, hsumψ⟩ := ih (by omega) φ hφ hsumφ
        obtain ⟨w, hw, hR⟩ := hstep q (by omega)
        obtain ⟨ψ', hψ', hmono', hsumψ'⟩ := hM0 n H (R q) w (s * (j q : ℝ)) ψ
          hH (hU q (by omega)) hw (mul_nonneg hs.le (Nat.cast_nonneg _)) hψ
        refine ⟨ψ', ?_, fun k => (hmono k).trans (hmono' k), ?_⟩
        · change (R (q + 1)).charpoly = _
          rw [hR]
          exact hψ'
        · rw [hsumψ', hsumψ, Finset.sum_range_succ]
          ring
  have hphase0 : phase 0 (fun _ => 0) := by
    change (R 0).charpoly = _
    rw [h0, Matrix.charpoly_one]
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, Polynomial.C_1,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  obtain ⟨φM, hφM, hMnonneg, hMsum⟩ := hreach 0 M (Nat.zero_le _) hMN (fun _ => 0) hphase0 (by simp)
  obtain ⟨φN, hφN, hMNmono, hNsum⟩ := hreach M N hMN (le_refl _) φM hφM hMsum
  have hsumR : (∑ t ∈ Finset.range N, (j t : ℝ)) = (n : ℝ) * (h : ℝ) := by exact_mod_cast hsum
  rw [hsumR] at hNsum
  let z : ℂ := Complex.exp (2 * ((s * (h : ℝ) : ℝ) : ℂ) * Complex.I)
  have hterminal : (∏ k : Fin n, (Polynomial.X - Polynomial.C (Complex.exp ((φN k : ℂ) * Complex.I)))) =
      ∏ k : Fin n, (Polynomial.X - Polynomial.C z) := by
    rw [← hφN, hN]
    exact charpoly_scalar z
  have heigen (k : Fin n) : Complex.exp ((φN k : ℂ) * Complex.I) = z := by
    let a := Complex.exp ((φN k : ℂ) * Complex.I)
    have he := congrArg (Polynomial.eval a) hterminal
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at he
    have hleft : (∏ l : Fin n, (a - Complex.exp ((φN l : ℂ) * Complex.I))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by simp [a])
    rw [hleft] at he
    obtain ⟨l, hl, hz⟩ := Finset.prod_eq_zero_iff.mp he.symm
    exact sub_eq_zero.mp hz
  have hlower (k : Fin n) : 2 * s * (h : ℝ) ≤ φN k := by
    apply phase_ge_endpoint (2 * s * (h : ℝ)) (φN k) (by linarith) ((hMnonneg k).trans (hMNmono k))
    have hec : ((2 * s * (h : ℝ) : ℝ) : ℂ) = 2 * ((s * (h : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hec]
    exact heigen k
  have hdiff : (∑ k : Fin n, (φN k - 2 * s * (h : ℝ))) = 0 := by
    rw [Finset.sum_sub_distrib, hNsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hend (k : Fin n) : φN k = 2 * s * (h : ℝ) := by
    have he := Finset.single_le_sum (fun l (_ : l ∈ (Finset.univ : Finset (Fin n))) =>
      sub_nonneg.mpr (hlower l)) (Finset.mem_univ k)
    rw [hdiff] at he
    linarith [hlower k]
  refine ⟨fun k => φM k / 2, ?_, ?_⟩
  · calc
      _ = ∏ k, (Polynomial.X - Polynomial.C (Complex.exp ((φM k : ℂ) * Complex.I))) := hφM
      _ = _ := by
        apply Finset.prod_congr rfl
        intro k hk
        have he : 2 * ((φM k / 2 : ℝ) : ℂ) * Complex.I = (φM k : ℂ) * Complex.I := by
          push_cast
          ring
        rw [he]
  · intro k
    have h0k := hMnonneg k
    have hNk := hMNmono k
    rw [hend k] at hNk
    constructor <;> linarith

lemma reflPair_self {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.det ≠ 0) : reflPair X X = 1 := by
  unfold reflPair
  rw [Matrix.nonsing_inv_mul X (isUnit_iff_ne_zero.mpr hX), conj_one, mul_one,
    Matrix.mul_nonsing_inv X (isUnit_iff_ne_zero.mpr hX)]

lemma conj_smul {n : ℕ} (a : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (a • A).map star = star a • A.map star := by
  ext i j
  exact map_mul (starRingEnd ℂ) a (A i j)

lemma reflPair_closing {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (b : ℝ) (hX : X.det ≠ 0) (hA : A.det ≠ 0)
    (hreal : A.map star = A) :
    reflPair X (Complex.exp ((b : ℂ) * Complex.I) • (X * A)) =
      Complex.exp (2 * (b : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  let z := Complex.exp ((b : ℂ) * Complex.I)
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hXX : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv X (isUnit_iff_ne_zero.mpr hX)
  have hiX : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X (isUnit_iff_ne_zero.mpr hX)
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA)
  have hbase : (X * A) * (A⁻¹ * X⁻¹) = 1 := by
    calc
      _ = X * (A * A⁻¹) * X⁻¹ := by simp only [mul_assoc]
      _ = 1 := by rw [hAA, mul_one, hXX]
  have hYi : (z • (X * A))⁻¹ = z⁻¹ • (A⁻¹ * X⁻¹) := by
    apply Matrix.inv_eq_right_inv (A := z • (X * A)) (B := z⁻¹ • (A⁻¹ * X⁻¹))
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hz, one_smul, hbase]
  have hAi : (A⁻¹).map star = A⁻¹ := by rw [conj_inv A hA, hreal]
  have hzs : star z = z⁻¹ := exp_phase_star b
  have hzi : star (z⁻¹) = z := by
    rw [star_inv₀, hzs, inv_inv]
  have hz2 : z * z = Complex.exp (2 * (b : ℂ) * Complex.I) := by
    dsimp only [z]
    rw [← Complex.exp_add]
    congr 1
    ring
  have hinner : (z⁻¹ • (A⁻¹ * X⁻¹)) * X = z⁻¹ • A⁻¹ := by
    rw [Matrix.smul_mul, mul_assoc, hiX, mul_one]
  change (z • (X * A)) * (((z • (X * A))⁻¹ * X).map star) * X⁻¹ = _
  rw [hYi, hinner, conj_smul, hAi, hzi, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.smul_mul, hz2]
  have he : (X * A * A⁻¹) * X⁻¹ = 1 := by
    calc
      _ = X * (A * A⁻¹) * X⁻¹ := by simp only [mul_assoc]
      _ = 1 := by rw [hAA, mul_one, hXX]
  rw [he]

/-- the Lagrangian angles of the pair lie in `[0, s h]`. -/
theorem arc_of_lagPath (hM0 : MonoStep) (h : ℕ) {n : ℕ} (H T0 : Matrix (Fin n) (Fin n) ℂ) (hH : HermPos H) (s : ℝ)
    (hs : 0 < s) (hsh : s * (h : ℝ) < Real.pi) (hP : LagPath h s H T0) :
    T0.det ≠ 0 ∧ ∃ ψ : Fin n → ℝ, EigenAngles T0 (fun k => (ψ k : ℂ)) ∧ ∀ k, 0 ≤ ψ k ∧ ψ k ≤ s * (h : ℝ) := by
  classical
  obtain ⟨N, M, XX, q, g, j, Gr, hMN, hXX, hsteps, hsum, hGr, hclose, hT0⟩ := hP
  have hX0 := (hXX 0 (Nat.zero_le _)).1
  have hL0 := (hXX 0 (Nat.zero_le _)).2
  have hXM := (hXX M hMN).1
  let R : ℕ → Matrix (Fin n) (Fin n) ℂ := fun t => reflPair (XX 0) (XX t)
  have hR0 : R 0 = 1 := reflPair_self (XX 0) hX0
  have hRU : ∀ t ≤ N, (R t)ᴴ * H * R t = H := fun t ht =>
    reflPair_unitary H (XX 0) (XX t) hH hX0 (hXX t ht).1 hL0 (hXX t ht).2
  have hRs : ∀ t < N, ∃ w : Fin n → ℂ, star w ⬝ᵥ (H *ᵥ w) = 1 ∧
      R (t + 1) = rot H w (s * (j t : ℝ)) * R t := by
    intro t ht
    obtain ⟨hg, hqq, hcol⟩ := hsteps t ht
    obtain ⟨w, hw, hrot⟩ := step_rotation H (XX t) (XX (t + 1)) hH
      (hXX t (by omega)).1 (hXX (t + 1) (by omega)).1
      (hXX t (by omega)).2 (hXX (t + 1) (by omega)).2 (q t) (g t) (s * (j t : ℝ)) hg hqq hcol
    refine ⟨w, hw, ?_⟩
    change reflPair (XX 0) (XX (t + 1)) = rot H w (s * (j t : ℝ)) * reflPair (XX 0) (XX t)
    rw [← reflPair_mul (XX 0) (XX t) (XX (t + 1)) (hXX t (by omega)).1, hrot]
  let A : Matrix (Fin n) (Fin n) ℂ := Gr.map (fun x : ℝ => (x : ℂ))
  have hA : A.det ≠ 0 := by
    have he : A.det = (Gr.det : ℂ) := (RingHom.map_det (algebraMap ℝ ℂ) Gr).symm
    rw [he]
    exact_mod_cast hGr
  have hreal : A.map star = A := by ext a b; simp [A]
  have hRN : R N = Complex.exp (2 * ((s * (h : ℝ) : ℝ) : ℂ) * Complex.I) •
      (1 : Matrix (Fin n) (Fin n) ℂ) := by
    change reflPair (XX 0) (XX N) = _
    rw [hclose]
    exact reflPair_closing (XX 0) A (s * (h : ℝ)) hX0 hA hreal
  obtain ⟨ψ, hψ, hb⟩ := arc_of_chain hM0 h H hH s hs hsh R N M hMN j hRU hR0 hRN hRs hsum
  have hright : ((XX 0)⁻¹ * XX M) * ((XX M)⁻¹ * XX 0) = 1 := by
    calc
      _ = (XX 0)⁻¹ * (XX M * (XX M)⁻¹) * XX 0 := by simp only [mul_assoc]
      _ = 1 := by
        rw [Matrix.mul_nonsing_inv (XX M) (isUnit_iff_ne_zero.mpr hXM), mul_one,
          Matrix.nonsing_inv_mul (XX 0) (isUnit_iff_ne_zero.mpr hX0)]
  have hdet : T0.det ≠ 0 := by
    intro hz
    have he := congrArg Matrix.det hright
    rw [Matrix.det_mul, Matrix.det_one, hT0, hz, zero_mul] at he
    exact zero_ne_one he
  refine ⟨hdet, ψ, ?_, hb⟩
  change ((T0.map star)⁻¹ * T0).charpoly = _
  rw [← hT0]
  exact (reflPair_charpoly (XX 0) (XX M) hX0 hXM).symm.trans hψ

theorem arcAngles_of_lagPath (hM0 : MonoStep) (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ)
    (hP : ∀ s : ℝ, 0 < s → s * (h : ℝ) < Real.pi →
      ∃ H : Matrix (Fin n) (Fin n) ℂ, HermPos H ∧ LagPath h s H (phased s E G)) :
    ArcAngles h E G := by
  intro s hs hsh
  obtain ⟨H, hH, hpath⟩ := hP s hs hsh
  exact arc_of_lagPath hM0 h H (phased s E G) hH s hs hsh hpath

theorem thmC_tri (hM0 : MonoStep) (hTA : TriOfArcAngles) (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ)
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.det ≠ 0)
    (hP : ∀ s : ℝ, 0 < s → s * (h : ℝ) < Real.pi →
      ∃ H : Matrix (Fin n) (Fin n) ℂ, HermPos H ∧ LagPath h s H (phased s E G)) :
    Tri h E G := by
  exact hTA h E G hG (arcAngles_of_lagPath hM0 h E G hP)

theorem thmC_M (hM0 : MonoStep) (hTA : TriOfArcAngles) (hOT : OrientMOfTri) (h : ℕ) {n : ℕ}
    (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.det ≠ 0)
    (hP : ∀ s : ℝ, 0 < s → s * (h : ℝ) < Real.pi →
      ∃ H : Matrix (Fin n) (Fin n) ℂ, HermPos H ∧ LagPath h s H (phased s E G)) :
    SignType.sign (wt (sineClock h) E G).det = SignType.sign G.det := by
  exact hOT h E G (thmC_tri hM0 hTA h E G hG hP)

end ThmC

end HXT145
