/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Mopoly
public import Library.Steps.Fandet
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.all false

namespace MOALLPAIRS
section Statement
open F1 F16 F74 FANCHAR Polynomial
open FANPLACE (Pl dd ll ip Gm)
open FANPERRON (Gam)
open MOPOLY (At MoPoly IsExps)

/-! #### matrices -/
section Matrices
variable {B : Type}

/-- the matrix `G(z) = (z^(E_ab) G_ab)` -/
noncomputable def Gz (G : Matrix B B ℝ) (E : B → B → ℤ) (z : ℝ) : Matrix B B ℝ := Matrix.of fun i j => z ^ E i j * G i j

/-- the matrix `([E_ab]_m G_ab)` over `ℝ[m]`, with `[k]_m = S_(k-1)(m)` -/
noncomputable def Gm' (G : Matrix B B ℝ) (E : B → B → ℤ) : Matrix B B ℝ[X] := Matrix.of fun i j => Chebyshev.S ℝ (E i j - 1) * C (G i j)

/-- the block of `g` with the rows at the places `x` and the columns at the places `y` -/
def gBlk (g : ℤ × B → ℤ × B → ℝ) (x y : B → ℤ × B) : Matrix B B ℝ := Matrix.of fun i j => g (x i) (y j)

/-- the places `x^- = (t - 2, i)` -/
def mn (x : B → ℤ × B) (j : B) : ℤ × B := ((x j).1 - 2, (x j).2)

variable [Fintype B] [DecidableEq B]

/-- `c + Γ^2 - 2` for a real number `c`; for `c = z^L + z^(-L)` this is the matrix `D(m)` of Theorem D at `m = z + 1/z` -/
noncomputable def Dm (M : CoxeterMatrix B) (c : ℝ) : Matrix B B ℝ := c • 1 + (Gam M * Gam M - (2 : ℝ) • 1)

/-- `[k]_Γ = S_(k-1)(Γ)`: `[0]_Γ = 0`, `[1]_Γ = 1`, `[r+1]_Γ = Γ [r]_Γ - [r-1]_Γ` for every integer `r` -/
noncomputable def brG (M : CoxeterMatrix B) (k : ℤ) : Matrix B B ℝ := aeval (Gam M) (Chebyshev.S ℝ (k - 1))

/-- `[k]_m = S_(k-1)(m)`, that is `(z^k - z^(-k)) / (z - 1/z)` at `m = z + 1/z` -/
noncomputable def br (k : ℤ) : ℝ[X] := Chebyshev.S ℝ (k - 1)

/-- `D(m) = (z^L + z^(-L)) + Γ^2 - 2` over `ℝ[m]`; `z^L + z^(-L)` is the Chebyshev polynomial `C_L(m)` -/
noncomputable def DP (M : CoxeterMatrix B) (L : ℤ) : Matrix B B ℝ[X] := Chebyshev.C ℝ L • 1 + (Gam M * Gam M - (2 : ℝ) • 1).map C

/-- `[k-1-L]_m [k-1]_Γ + [k-1]_m [k-3]_Γ` -/
noncomputable def numA (M : CoxeterMatrix B) (L k : ℤ) : Matrix B B ℝ[X] := br (k - 1 - L) • (brG M (k - 1)).map C + br (k - 1) • (brG M (k - 3)).map C

/-- `-([k-2-L]_m [k-1]_Γ + [k-2]_m [k-3]_Γ)` -/
noncomputable def numB (M : CoxeterMatrix B) (L k : ℤ) : Matrix B B ℝ[X] := -(br (k - 2 - L) • (brG M (k - 1)).map C + br (k - 2) • (brG M (k - 3)).map C)

/-- the inclusion of `ℝ[m]` in the field `ℝ(m)` -/
noncomputable abbrev ι : ℝ[X] →+* RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ)

/-- `D(m)` over `ℝ(m)` -/
noncomputable def DR (M : CoxeterMatrix B) (L : ℤ) : Matrix B B (RatFunc ℝ) := (DP M L).map ι

/-- the `2n x 2n` matrix `[b_CC, m b_CD + a_CD; -a_CC, b_CD]` of (15) -/
noncomputable def Mat15 (𝒜 ℬ : (B →₀ ℝ) → (B →₀ ℝ) → RatFunc ℝ) (a a' : B → B →₀ ℝ) : Matrix (B ⊕ B) (B ⊕ B) (RatFunc ℝ) :=
  Matrix.fromBlocks (Matrix.of fun i j => ℬ (a i) (a j)) (Matrix.of fun i j => RatFunc.X * ℬ (a i) (a' j) + 𝒜 (a i) (a' j))
    (Matrix.of fun i j => -𝒜 (a i) (a j)) (Matrix.of fun i j => ℬ (a i) (a' j))

/-- The mesh matrix: `(Mesh(z) e)(x) = z e(x) + z⁻¹ e(x^+) - ∑_j Γ_ij e((t+1, j))` for `x = (t, i)`. -/
noncomputable def msh (M : CoxeterMatrix B) (z : ℝ) (e : ℤ × B → ℝ) (x : ℤ × B) : ℝ := z * e x + z⁻¹ * e (x.1 + 2, x.2) - ∑ j, Gm M x.2 j * e (x.1 + 1, j)
end Matrices

/-! #### labels, the inverse of the mesh matrix, the operator `1 + z^L γ` -/
section Labels
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- `k` lists the labels `c^-`, `c` in the cluster that `a` lists: `x` is a lift of `k i` if and only if `x^+ = (t + 2, i)` is a lift of `a i`. -/
def IsK (χ : Bicolouring cs) (a k : B → B →₀ ℝ) : Prop := ∀ i, k i ∈ aPos cs ∧ ∀ x : ℤ × B, Pl χ x → (At χ (k i) x ↔ At χ (a i) (x.1 + 2, x.2))

/-- `e` is a function on the labels: it has one value on all lifts of a label. -/
def LabFun (χ : Bicolouring cs) (e : ℤ × B → ℝ) : Prop := ∀ b ∈ aPos cs, ∀ x y, At χ b x → At χ b y → e x = e y

/-- `x` and `y` are lifts of one label. -/
def SameLab (χ : Bicolouring cs) (x y : ℤ × B) : Prop := ∃ b ∈ aPos cs, At χ b x ∧ At χ b y

open Classical in
/-- `g` is the inverse of the mesh matrix `Mesh(z)`: a function of two labels, and for each label `y` the function `x ↦ g x y` has the image `1` at `y` and `0` at the other labels. -/
def IsGreen (χ : Bicolouring cs) (z : ℝ) (g : ℤ × B → ℤ × B → ℝ) : Prop :=
  (∀ y, Pl χ y → LabFun χ fun x => g x y) ∧ (∀ x, Pl χ x → LabFun χ fun y => g x y) ∧
    ∀ x y, Pl χ x → Pl χ y → msh M z (fun x => g x y) x = if SameLab χ x y then 1 else 0

/-- `1 + z^L γ`, `L = h + 2` -/
noncomputable def Az (χ : Bicolouring cs) (z : ℝ) : Module.End ℝ (B →₀ ℝ) := 1 + z ^ ((χ.order : ℤ) + 2) • F16.CoxeterSystem.geometricRepresentation cs (FANPLACE.gam χ)

/-- `R = (1 + z^L γ)⁻¹` -/
noncomputable def Rz (χ : Bicolouring cs) (z : ℝ) : Module.End ℝ (B →₀ ℝ) := Ring.inverse (Az χ z)

/-- `e i x = z^(E_ax) G_ax` for the label `a i` and every place `x = (t, j)`: if `d_x = ∑ c_i d_(y i)` over the lifts `y i` of the labels `a i` in the window `[t - h, t + 1]`,
then `e i x = z^(t + 1 - t_(y i)) c_i`. -/
def IsE (χ : Bicolouring cs) (a : B → B →₀ ℝ) (z : ℝ) (e : B → ℤ × B → ℝ) : Prop :=
  ∀ x, Pl χ x → ∀ y : B → ℤ × B, (∀ i, At χ (a i) (y i) ∧ x.1 - χ.order ≤ (y i).1 ∧ (y i).1 ≤ x.1 + 1) →
    ∀ c : B → ℝ, dd χ x = ∑ i, c i • dd χ (y i) → ∀ i, e i x = z ^ (x.1 + 1 - (y i).1) * c i

/-- The two matrices `a`, `b` of Theorem D, with rows and columns the labels: for lifts `x = (t, i)`, `y = (u, j)` of the labels `b1`, `b2` with `k = t - u` in `[1, L]`,
`a = (D(m)⁻¹ ([k-1-L]_m [k-1]_Γ + [k-1]_m [k-3]_Γ))_ij` and `b = -(D(m)⁻¹ ([k-2-L]_m [k-1]_Γ + [k-2]_m [k-3]_Γ))_ij`. -/
def IsAB (χ : Bicolouring cs) (𝒜 ℬ : (B →₀ ℝ) → (B →₀ ℝ) → RatFunc ℝ) : Prop :=
  ∀ b1 ∈ aPos cs, ∀ b2 ∈ aPos cs, ∀ x y : ℤ × B, At χ b1 x → At χ b2 y → 1 ≤ x.1 - y.1 → x.1 - y.1 ≤ (χ.order : ℤ) + 2 →
    𝒜 b1 b2 = ((DR M ((χ.order : ℤ) + 2))⁻¹ * (numA M ((χ.order : ℤ) + 2) (x.1 - y.1)).map ι) x.2 y.2 ∧
    ℬ b1 b2 = ((DR M ((χ.order : ℤ) + 2))⁻¹ * (numB M ((χ.order : ℤ) + 2) (x.1 - y.1)).map ι) x.2 y.2

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs)
local notation "LL" => ((χ.order : ℤ) + 2)
local notation "nn'" => Fintype.card B

/-- `Q(z^L) = det(1 + z^L γ)` -/
noncomputable def Qz (z : ℝ) : ℝ := LinearMap.det (Az χ z)

/-- `v` is an orthonormal basis of eigenvectors of `Γ`, with the eigenvalue `2 cos(π e/h)` for the exponent `e` -/
def IsEig (χ : Bicolouring cs) (e : B → ℕ) (v : B → B → ℝ) : Prop :=
  (∀ p q, ∑ i, v p i * v q i = if p = q then 1 else 0) ∧ ∀ p i, ∑ j, Gam M i j * v p j = 2 * Real.cos (Real.pi * e p / χ.order) * v p i

/-- `det(G_ab) = o(C) o(D)`, exactly `1` or `-1`. -/
def StP1 : Prop := ∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → ∀ G : Matrix B B ℝ, IsWindow χ a a' G →
  (G.det = 1 ∨ G.det = -1) ∧ G.det = ((FANDET.ori a * FANDET.ori a' : SignType) : ℝ)

def StE : Prop :=
  (∀ a : B → B →₀ ℝ, Lists χ a → ∃ k, IsK χ a k ∧ Lists χ k ∧ ∀ k', IsK χ a k' → k' = k) ∧
  ∀ a a' k : B → B →₀ ℝ, Lists χ a → Lists χ a' → IsK χ a k → ∀ G G' : Matrix B B ℝ, IsWindow χ a a' G → IsWindow χ a' k G' →
    -- (17)
    (∀ z : ℝ, z ≠ 0 → Gz G (Eab χ a a') z * Gz G' (Eab χ a' k) z = -(z ^ LL) • (1 : Matrix B B ℝ)) ∧
    -- (18) and (19)
    (∀ P Q : ℝ[X], MoPoly χ a a' P → MoPoly χ a' k Q →
      (Gm' G fun i j => LL - Eab χ a a' i j).det = C G.det * Q ∧
      ∀ j : ℕ, 0 < j → j < χ.order + 2 → Q.eval (2 * Real.cos (Real.pi * j / (χ.order + 2))) = (-(-1) ^ j) ^ nn' * P.eval (2 * Real.cos (Real.pi * j / (χ.order + 2)))) ∧
    -- the corollary
    ∀ s : Equiv.Perm B, (∀ s' : Equiv.Perm B, (∀ j, G (s' j) j ≠ 0) ↔ s' = s) →
      (∀ s' : Equiv.Perm B, (∀ i, G' (s' i) i ≠ 0) ↔ s' = s⁻¹) ∧ ∀ i, Eab χ a' k (s⁻¹ i) i = LL - Eab χ a a' i (s⁻¹ i)

/-- the functions `e_a = (z^(E_ax) G_ax)_x` solve the mesh equation with sources at `kC` only, and (4) gives the sources. -/
def StA : Prop :=
  ∀ a : B → B →₀ ℝ, Lists χ a → ∀ z : ℝ, z ≠ 0 → ∃ e : B → ℤ × B → ℝ, IsE χ a z e ∧ (∀ e', IsE χ a z e' → ∀ i x, Pl χ x → e' i x = e i x) ∧ (∀ i, LabFun χ (e i)) ∧
    (∀ a' : B → B →₀ ℝ, Lists χ a' → ∀ G : Matrix B B ℝ, IsWindow χ a a' G → ∀ i j x, At χ (a' j) x → e i x = Gz G (Eab χ a a') z i j) ∧
    (∀ i j x, At χ (a j) x → e i x = if i = j then z else 0) ∧
    ∀ x, Pl χ x → ∀ i,
      ((∀ j, ¬ At χ (a j) (x.1 + 2, x.2)) → msh M z (e i) x = 0) ∧
      ∀ j, At χ (a j) (x.1 + 2, x.2) → ∀ w : B → ℤ × B, (∀ l, At χ (a l) (w l) ∧ x.1 + 1 - χ.order ≤ (w l).1 ∧ (w l).1 ≤ x.1 + 2) →
        ∀ q : B → ℝ, dd χ (x.1 + 2, x.2) + dd χ x = ∑ l, q l • dd χ (w l) →
          q j = 0 ∧ msh M z (e i) x = (if i = j then 1 - z ^ LL else 0) - z ^ (x.1 + 2 - (w i).1) * q i

/-- the mesh matrix has exactly one inverse `g`; for every cluster `C` the blocks `g_CC` and `g_(C,kC)` are invertible; and (6), (5). -/
def StB : Prop :=
  ∀ z : ℝ, z ≠ 0 → z ^ 2 ≠ 1 → (∃ g, IsGreen χ z g ∧ ∀ g', IsGreen χ z g' → ∀ x y, Pl χ x → Pl χ y → g' x y = g x y) ∧
    ∀ g, IsGreen χ z g → ∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → ∀ G : Matrix B B ℝ, IsWindow χ a a' G →
      ∀ x y : B → ℤ × B, (∀ i, At χ (a i) (x i)) → (∀ j, At χ (a' j) (y j)) →
        -- (6)
        ((gBlk g x x).det ≠ 0 ∧ (Matrix.of fun i j => z ^ (-Eab χ a a' i j) * G i j : Matrix B B ℝ) = z⁻¹ • ((gBlk g x x)⁻¹ * gBlk g x y)) ∧
        -- (5)
        (gBlk g x (mn x)).det ≠ 0 ∧ (Gz G (Eab χ a a') z).transpose = z • (gBlk g y (mn x) * (gBlk g x (mn x))⁻¹)

def StC : Prop :=
  (∀ b1 ∈ aPos cs, ∀ b2 ∈ aPos cs, ∃ x y, At χ b1 x ∧ At χ b2 y ∧ 1 ≤ x.1 - y.1 ∧ x.1 - y.1 ≤ LL) ∧
  (∃ e v, IsExps χ e ∧ IsEig cs χ e v) ∧
  ∀ z : ℝ, z ≠ 0 → z ^ 2 ≠ 1 → IsUnit (Az χ z) ∧ (Dm M (z ^ LL + z ^ (-LL))).det ≠ 0 ∧ ∀ g, IsGreen χ z g →
    (∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω →
      -- (8)
      (∀ x y, Pl χ x → Pl χ y → 1 ≤ x.1 - y.1 → x.1 - y.1 ≤ LL → g x y = z ^ (x.1 - y.1 - 1) * ip M (Rz χ z (dd χ x)) (ll χ ω (y.1 + 2, y.2))) ∧
      -- (9)
      (∀ x y, Pl χ x → Pl χ y → 0 ≤ y.1 - x.1 → y.1 - x.1 ≤ LL - 1 → g x y = -(z ^ (LL - 1 + x.1 - y.1)) * ip M (Rz χ z (dd χ x)) (ll χ ω y)) ∧
      ∀ a : B → B →₀ ℝ, Lists χ a → ∀ i j x y, At χ (a i) x → At χ (a j) y → 0 < x.1 - y.1 → x.1 - y.1 ≤ LL - 1 → g x y = -(z ^ (LL - 1 + x.1 - y.1)) * ip M (Rz χ z (dd χ x)) (ll χ ω y)) ∧
    -- (10)
    (∀ x y, Pl χ x → Pl χ y → 1 ≤ x.1 - y.1 → x.1 - y.1 ≤ LL →
      g x y = z ^ (x.1 - y.1 - 1 - LL) * ((Dm M (z ^ LL + z ^ (-LL)))⁻¹ * brG M (x.1 - y.1 - 1)) x.2 y.2 +
        z ^ (x.1 - y.1 - 1) * ((Dm M (z ^ LL + z ^ (-LL)))⁻¹ * brG M (x.1 - y.1 - 3)) x.2 y.2) ∧
    -- (11)
    (∀ (e : B → ℕ) (v : B → B → ℝ), IsExps χ e → IsEig cs χ e v → ∀ x y, Pl χ x → Pl χ y → 1 ≤ x.1 - y.1 → x.1 - y.1 ≤ LL →
      g x y = ∑ p, v p x.2 * v p y.2 *
        (z ^ (x.1 - y.1 - 1) * (Real.sin (((x.1 - y.1 - 1 : ℤ) : ℝ) * (Real.pi * e p / χ.order)) / Real.sin (Real.pi * e p / χ.order)) +
          z ^ (x.1 - y.1 - 1 + LL) * (Real.sin (((x.1 - y.1 - 3 : ℤ) : ℝ) * (Real.pi * e p / χ.order)) / Real.sin (Real.pi * e p / χ.order))) /
        (1 + 2 * z ^ LL * Real.cos (2 * Real.pi * e p / χ.order) + z ^ (2 * LL))) ∧
    -- (12)
    Qz cs χ z ≠ 0 ∧ Qz cs χ z⁻¹ = (-1) ^ nn' * (z ^ (-LL)) ^ nn' * Qz cs χ z ∧
    ∀ a : B → B →₀ ℝ, Lists χ a → ∀ x : B → ℤ × B, (∀ i, At χ (a i) (x i)) →
      -- (13)
      (gBlk g x x).det = (-1) ^ nn' * (z ^ (LL - 1)) ^ nn' / Qz cs χ z ∧ (∀ g', IsGreen χ z⁻¹ g' → (gBlk g' x x).det = z ^ nn' / Qz cs χ z) ∧
      -- (14)
      ∀ e, IsE χ a z e → (Matrix.of fun j i => msh M z (e i) (mn x j) : Matrix B B ℝ) = z • (gBlk g x (mn x))⁻¹ ∧
        (Matrix.of fun j i => msh M z (e i) (mn x j) : Matrix B B ℝ).det = Qz cs χ z

def StD : Prop :=
  (∃ 𝒜 ℬ, IsAB χ 𝒜 ℬ ∧ ∀ 𝒜' ℬ', IsAB χ 𝒜' ℬ' → ∀ b1 ∈ aPos cs, ∀ b2 ∈ aPos cs, 𝒜' b1 b2 = 𝒜 b1 b2 ∧ ℬ' b1 b2 = ℬ b1 b2) ∧
  (DR M LL).det ≠ 0 ∧
  -- (15)
  (∀ 𝒜 ℬ, IsAB χ 𝒜 ℬ → ∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → ∀ P : ℝ[X], MoPoly χ a a' P →
    ι P = ι (C ((-1) ^ nn' * ((FANDET.ori a * FANDET.ori a' : SignType) : ℝ))) * (DR M LL).det * (Mat15 𝒜 ℬ a a').det) ∧
  -- (16)
  (∃ e, IsExps χ e) ∧ ∀ e : B → ℕ, IsExps χ e → (DP M LL).det = ∏ i, (Chebyshev.C ℝ LL + C (2 * Real.cos (2 * Real.pi * e i / χ.order)))
end Labels

/-- `W` is any finite irreducible Coxeter system (one node is allowed) with any two-colouring of its diagram, `h = χ.order`, `L = h + 2`, `n = Fintype.card B`.
It is a formula for each pair, not a list of the polynomials that occur.

Source: part (5) of the theorem on the orthogonal pairs in the fan paper (Theorem 12.3), which is the clause StE here: det([h+2-E]_m G) = det(G)
P_{D,C^-}(m) and the values at m = 2 cos(pi j/(h+2)). Parts (1) to (4) of that theorem are not here. The other clauses (StP1, StA, StB, StC, StD) are
steps towards the q-matrix identities of the same section and are not printed as numbered statements.

Hand proof: write L = h+2, G = G^{CD}, G' = G^{D C^-}, E for the exponents of G and G(z) for the matrix with entries z^{E_ij} G_ij. Clause StP1: at z
= 2 the block determinants of the identities (5), (6), (13) and (17) below give det(G)^2 = 1. The determinant theorem gives the sign, so det G is the
product of the orientation signs of C and D.

Clause StE: the forward expansion (17) gives an integer matrix K(z) with K(z) G(1/z) = 1, and the matrix of the pair (D, C^-) is -K with the
complementary exponents. Hence G(z) G'(z) = -z^L. As (z - 1/z)[E]_m = z^E - z^{-E} for m = z + 1/z, one has (z - 1/z)([E]_m G) = G(z) - G(1/z), and
therefore G(z) ([E']_m G') G(1/z) = -([L-E]_m G). Take determinants. Here det G(z) det G(1/z) = det(G)^2 and det G det G' = (-1)^n, which gives the
equation for each m = z + 1/z with z > 1. Two polynomials that agree at infinitely many points are equal. At m = 2 cos(pi j/L) one has [L-k]_m =
-(-1)^j [k]_m, and this gives the values. At z = 1 the matrix -G' is the inverse of G. If G has exactly one transversal, then after a permutation its
off-diagonal part is nilpotent, so the inverse has exactly one transversal, on the inverse permutation; the exponents are read off entry by entry from
the graded inverse.

Clause StA: for a fixed row a the function e_a(x) = z^{E_ax} G_ax is well defined on the labels and takes the values z or 0 on C. To get its mesh
equation, with sources at C^-, compare the expansions of the ray of x, of its neighbours and of its successor in windows that move by one.

Clause StB: put R = (1 + z^L gamma)^{-1}, with gamma the Coxeter element. The function g has the closed form z^{k-1} <R d_x, l_{y+}> with k = t_x -
t_y in the range 1 to L. It satisfies the mesh relation because the relation is linear in d_x, and the correction at the end of the range gives the
source term 1. It is the only solution: a function on the labels that satisfies the homogeneous equation is a linear form on the roots and is 0.
Expansion of g in the columns gives (6). Expansion of e_a in the columns of g at the sources gives (5).

Clause StC: (9) follows from R v = v - z^L gamma R v, because one of the two pairings is 0. For (10), <d_x, l_y> is the entry of [k] evaluated at
Gamma, and the rest is the operator R(z) R(1/z) gamma. (11) is the expansion in an orthonormal eigenbasis of Gamma, with the eigenvalues 2 cos(pi
e/h). (12) is det gamma = (-1)^n. In (13) the matrix <d_a, l_c> is unitriangular in the order of time, and det R = 1/Q(z^L) with Q the characteristic
polynomial. (14) is (5) with C itself in the place of D.

Clause StD: the matrices a and b satisfy (z - 1/z) a = g(z) - g(1/z) and (z - 1/z) b = z g(1/z) - z^{-1} g(z), so they do not depend on the lifts of
the labels. The block determinant with (6), (13) and Q(z^L) Q(z^{-L}) = (-1)^n det D(m) gives (15). The eigenvalues of Gamma give det D(m) as a
product over the exponents, which is (16).

Fidelity: the clause StE is the printed part (5), for every irreducible finite type (one node is allowed) and for both colourings. The cluster C^- is
given by a list k in which each root moved one step forward lies in C; the clause also says that this list exists and is unique. The matrix values are
taken at real z. All the other clauses are additional; they do not appear in the printed theorem. -/
def UNIT_MOALLPAIRS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    StP1 cs χ ∧ StE cs χ ∧ StA cs χ ∧ StB cs χ ∧ StC cs χ ∧ StD cs χ
end Statement
end MOALLPAIRS

/-! ### part A -/
namespace MOALLPAIRS
section PartA
open F1 F16 F74 FANCHAR Polynomial
open HXT41 (levIdx)
open FANPLACE (Pl dd ll ip Gm Fam)
open MOPOLY (At MoPoly Labels)

section Basic
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)
variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

/-- the deck map `(-γ)^n` on the vectors `d_x` -/
noncomputable def dk (n : ℤ) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := (ρ (χ.prod false)) ∘ₗ (FANFLIP.lf cs χ n) ∘ₗ (ρ (χ.prod false))

theorem dk_apply (n : ℤ) (v : B →₀ ℝ) : dk cs χ n v = ρ (χ.prod false) (lft χ n (ρ (χ.prod false) v)) := rfl

theorem dk_lft (n m : ℤ) (b : B →₀ ℝ) : dk cs χ n (ρ (χ.prod false) (lft χ m b)) = ρ (χ.prod false) (lft χ (n + m) b) := by
  rw [dk_apply, FANPLACE.c0c0, FANTWO.lft_add cs χ]

theorem dk_add (m n : ℤ) (v : B →₀ ℝ) : dk cs χ (m + n) v = dk cs χ m (dk cs χ n v) := by
  rw [dk_apply cs χ n, dk_lft, dk_apply]

theorem dk_zero (v : B →₀ ℝ) : dk cs χ 0 v = v := by rw [dk_apply, MOPOLY.lft0 cs χ, FANPLACE.c0c0]

theorem lft_one (v : B →₀ ℝ) : lft χ 1 v = -ρ (χ.prod true * χ.prod false) v := by
  rw [show lft χ 1 v = (-1 : ℝ) ^ (1 : ℤ) • ρ ((χ.prod true * χ.prod false) ^ (1 : ℤ)) v from rfl, zpow_one, zpow_one, neg_one_smul]

theorem dk_one (v : B →₀ ℝ) : dk cs χ 1 v = -ρ (FANPLACE.gam χ) v := by
  rw [dk_apply, lft_one, map_neg, ← FANPLACE.gam_c0, FANPLACE.c0c0]

theorem gam_dk (n : ℤ) (v : B →₀ ℝ) : ρ (FANPLACE.gam χ) (dk cs χ n v) = dk cs χ n (ρ (FANPLACE.gam χ) v) := by
  have h1 := dk_one cs χ (dk cs χ n v)
  have h2 := dk_one cs χ v
  rw [← neg_eq_iff_eq_neg] at h1 h2
  rw [← h1, ← h2, map_neg, ← dk_add, ← dk_add, add_comm]

theorem dk_inv (n : ℤ) (v : B →₀ ℝ) : dk cs χ (-n) (dk cs χ n v) = v := by rw [← dk_add, neg_add_cancel, dk_zero]

theorem dk_inj (n : ℤ) {u v : B →₀ ℝ} (h : dk cs χ n u = dk cs χ n v) : u = v := by rw [← dk_inv cs χ n u, h, dk_inv]

theorem gam_inj {u v : B →₀ ℝ} (h : ρ (FANPLACE.gam χ) u = ρ (FANPLACE.gam χ) v) : u = v := F16.Glue.geometricRepresentation_apply_injective cs _ h

theorem ip_dk (n : ℤ) (u v : B →₀ ℝ) : ip M (dk cs χ n u) (dk cs χ n v) = ip M u v := by
  rw [dk_apply, dk_apply, FANPLACE.ip_rep, MOPOLY.ip_lft, FANPLACE.ip_rep]

/-- two lifts of one label differ by a deck map -/
theorem at_two {b : B →₀ ℝ} {x y : ℤ × B} (hx : At χ b x) (hy : At χ b y) : ∃ n : ℤ, y.1 = x.1 + n * ((χ.order : ℤ) + 2) ∧ dd χ y = dk cs χ n (dd χ x) := by
  obtain ⟨-, m, h1, h2⟩ := hx
  obtain ⟨-, m', h3, h4⟩ := hy
  refine ⟨m' - m, ?_, ?_⟩
  · rw [h1, h3]; unfold time; ring
  · rw [h2, h4, dk_lft, sub_add_cancel]

theorem at_dk {b : B →₀ ℝ} {x y : ℤ × B} (hx : At χ b x) (hy : Pl χ y) {n : ℤ} (h : y.1 = x.1 + n * ((χ.order : ℤ) + 2)) (h' : dd χ y = dk cs χ n (dd χ x)) : At χ b y := by
  obtain ⟨-, m, h1, h2⟩ := hx
  exact ⟨hy, n + m, by rw [h, h1]; unfold time; ring, by rw [h', h2, dk_lft]⟩

include hM in
/-- the lift number `n` of the label of a place -/
theorem ex_dk {x : ℤ × B} (hx : Pl χ x) (n : ℤ) : ∃ y, Pl χ y ∧ y.1 = x.1 + n * ((χ.order : ℤ) + 2) ∧ dd χ y = dk cs χ n (dd χ x) := by
  obtain ⟨b, hb, -, m, h1, h2⟩ := MOPOLY.label_exists cs χ hM hx
  obtain ⟨y, h3, h4, h5⟩ := MOPOLY.at_exists cs χ hM hb (n + m)
  exact ⟨y, h3, by rw [h4, h1]; unfold time; ring, by rw [h5, h2, dk_lft]⟩

include hM hω in
theorem ll_dk {x y : ℤ × B} (hx : Pl χ x) (hy : Pl χ y) {n : ℤ} (h : dd χ y = dk cs χ n (dd χ x)) : ll χ ω y = dk cs χ n (ll χ ω x) := by
  obtain ⟨b, hb, -, m, h1, h2⟩ := MOPOLY.label_exists cs χ hM hx
  rw [h2, dk_lft] at h
  rw [MOPOLY.ll_lift cs χ hω hx h2, MOPOLY.ll_lift cs χ hω hy h, dk_lft]

include hM in
theorem dd_inj0 {x y : ℤ × B} (h : x.1 = y.1) (h' : dd χ x = dd χ y) : x = y := MOPOLY.place_ext cs χ h h'

include hM hω in
/-- the lifts of the labels of a cluster are orthogonal in the paper's sense, in each window -/
theorem comp {a : B → B →₀ ℝ} (ha : Lists χ a) {i j : B} {x y : ℤ × B} (hx : At χ (a i) x) (hy : At χ (a j) y) (h1 : x.1 ≤ y.1) (h2 : y.1 < x.1 + ((χ.order : ℤ) + 2)) (hne : x ≠ y) :
    ip M (dd χ x) (ll χ ω y) = 0 := by
  rcases h1.lt_or_eq with h | h
  · have hx' := (FANCONE.mem_lif cs χ hM ha x).1 ⟨hx.1, i, hx.2⟩
    have hy' := (FANCONE.mem_lif cs χ hM ha y).1 ⟨hy.1, j, hy.2⟩
    rw [FANPLACE.ipdl cs χ hM hω hy.1]
    exact (FANCONE.clu cs χ hM ha).van x.1 y.1 _ _ hx'.2 hy'.2 h h2
  · rw [FANPLACE.n1e cs χ hM hω hx.1 hy.1 h, if_neg hne]

include hM in
theorem mem_ap {a : B → B →₀ ℝ} (ha : Lists χ a) (i : B) : a i ∈ aPos cs := FANCHAR.mem_ap cs χ ha i

include hM in
/-- the lifts with times in `[s, s + h + 1]` -/
theorem win {a : B → B →₀ ℝ} (ha : Lists χ a) (s : ℤ) : ∃ x : B → ℤ × B, ∀ i, At χ (a i) (x i) ∧ s ≤ (x i).1 ∧ (x i).1 < s + ((χ.order : ℤ) + 2) := by
  have h : ∀ i, ∃ x : ℤ × B, At χ (a i) x ∧ s ≤ x.1 ∧ x.1 < s + ((χ.order : ℤ) + 2) := fun i => by
    obtain ⟨m, ⟨h1, h2⟩, -⟩ := FANTRANS.lift_unique ((χ.order : ℤ) + 2) (levIdx χ (a i)) s (MOPOLY.Lpos cs χ)
    obtain ⟨x, h3, h4, h5⟩ := MOPOLY.at_exists cs χ hM (FANCHAR.mem_ap cs χ ha i) m
    refine ⟨x, ⟨h3, m, h4, h5⟩, ?_, ?_⟩ <;> rw [h4] <;> unfold time <;> omega
  choose x hx using h
  exact ⟨x, hx⟩

include hM in
/-- lifts of labels of one cluster in one window are different for different labels -/
theorem win_inj {a : B → B →₀ ℝ} (ha : Lists χ a) {i j : B} (hij : i ≠ j) {x y : ℤ × B} (hx : At χ (a i) x) (hy : At χ (a j) y) : x ≠ y := by
  rintro rfl
  exact hij (ha.1 (MOPOLY.label_unique cs χ hM (FANCHAR.mem_ap cs χ ha i) (FANCHAR.mem_ap cs χ ha j) hx hy))

theorem k_iff {b c : B →₀ ℝ} {x : ℤ × B} (hx : At χ c x) (hx' : At χ b (x.1 + 2, x.2)) {y : ℤ × B} (hy : Pl χ y) : At χ c y ↔ At χ b (y.1 + 2, y.2) := by
  constructor
  · intro h
    obtain ⟨n, h1, h2⟩ := at_two cs χ hx h
    refine at_dk cs χ hx' (FANPLACE.pl_2 cs χ hy) (n := n) (by simp only; rw [h1]; ring) ?_
    rw [FANPLACE.dd_2, FANPLACE.dd_2, h2, gam_dk]
  · intro h
    obtain ⟨n, h1, h2⟩ := at_two cs χ hx' h
    refine at_dk cs χ hx hy (n := n) (by simp only at h1; linarith) ?_
    rw [FANPLACE.dd_2, FANPLACE.dd_2, ← gam_dk] at h2
    exact gam_inj cs χ h2

theorem pl_m2 {x : ℤ × B} (h : Pl χ x) : Pl χ (x.1 - 2, x.2) := MOPOLY.pl_of_par cs χ (u := x.1) (k := x.2) h (by omega)

include hM hω in
theorem k_exists {a : B → B →₀ ℝ} (ha : Lists χ a) : ∃ k, IsK χ a k ∧ Lists χ k := by
  obtain ⟨x, hx⟩ := win cs χ hM ha 0
  have hp : ∀ i, Pl χ ((x i).1 - 2, (x i).2) := fun i => pl_m2 cs χ (hx i).1.1
  obtain ⟨k, hk⟩ := MOPOLY.labels_exist cs χ hM hp
  have e : ∀ i, (((x i).1 - 2, (x i).2).1 + 2, ((x i).1 - 2, (x i).2).2) = x i := fun i => by simp
  refine ⟨k, fun i => ⟨(hk i).1, fun y hy => k_iff cs χ (hk i).2 (by rw [e]; exact (hx i).1) hy⟩, ?_⟩
  refine MOPOLY.lists_places cs χ hM hω hk (fun i j h => ?_) (fun i j => ?_) fun i j hij hle => ?_
  · by_contra hij
    have h' : ((x i).1 - 2, (x i).2) = ((x j).1 - 2, (x j).2) := h
    refine win_inj cs χ hM ha hij (hx i).1 (hx j).1 ?_
    rw [← e i, ← e j, h']
  · have h1 := (hx i).2; have h2 := (hx j).2; simp only; omega
  · have h1 := (hx i).2; have h2 := (hx j).2
    simp only at hle
    have h3 := comp cs χ hM hω ha (hx j).1 (hx i).1 (by omega) (by omega) (win_inj cs χ hM ha (Ne.symm hij) (hx j).1 (hx i).1)
    rw [← e i, ← e j, FANPLACE.dd_2, FANPLACE.ll_2, FANPLACE.ip_rep] at h3
    exact h3

include hM in
theorem k_unique {a k k' : B → B →₀ ℝ} (h : IsK χ a k) (h' : IsK χ a k') : k = k' := by
  funext i
  obtain ⟨x, h1, h2, h3⟩ := MOPOLY.at_exists cs χ hM (h i).1 0
  have hx : At χ (k i) x := ⟨h1, 0, h2, h3⟩
  exact MOPOLY.label_unique cs χ hM (h i).1 (h' i).1 hx (((h' i).2 x h1).2 (((h i).2 x h1).1 hx))

end Basic
end PartA
end MOALLPAIRS

/-! ### part B -/
namespace MOALLPAIRS
section PartB
open F1 F16 F74 FANCHAR Polynomial
open HXT41 (levIdx)
open FANPLACE (Pl dd ll ip Gm Fam)
open MOPOLY (At MoPoly Labels)

section Alg
variable {B : Type} [Fintype B] [DecidableEq B]

/-- `(z - 1/z) ([E]_m G) = G(z) - G(1/z)` at `m = z + 1/z = 2 cosh θ` -/
theorem Gz_sub (G : Matrix B B ℝ) (E : B → B → ℤ) (θ : ℝ) :
    (2 * Real.sinh θ) • (Matrix.of fun i j => (Chebyshev.S ℝ (E i j - 1)).eval (2 * Real.cosh θ) * G i j : Matrix B B ℝ) = Gz G E (Real.exp θ) - Gz G E (Real.exp θ)⁻¹ := by
  ext i j
  have := MOPOLY.sinh_S θ (E i j)
  simp only [Gz, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, smul_eq_mul, inv_zpow', ]
  linear_combination G i j * this

theorem Gz_one (G : Matrix B B ℝ) (E : B → B → ℤ) : Gz G E 1 = G := by ext i j; simp [Gz]

theorem eval_Gm (G : Matrix B B ℝ) (E : B → B → ℤ) (m : ℝ) : (Gm' G E).det.eval m = (Matrix.of fun i j => (Chebyshev.S ℝ (E i j - 1)).eval m * G i j : Matrix B B ℝ).det := by
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]; congr 1; ext i j; simp [Gm']

theorem eq_cosh {P Q : ℝ[X]} (h : ∀ θ : ℝ, 0 < θ → P.eval (2 * Real.cosh θ) = Q.eval (2 * Real.cosh θ)) : P = Q := by
  have hinf : ((fun θ : ℝ => 2 * Real.cosh θ) '' Set.Ioi 0).Infinite := (Set.Ioi_infinite (0 : ℝ)).image fun x hx y hy hxy =>
    Real.cosh_strictMonoOn.injOn (Set.mem_Ici.2 (le_of_lt hx)) (Set.mem_Ici.2 (le_of_lt hy)) (by simpa using hxy)
  refine Polynomial.eq_of_infinite_eval_eq _ _ (hinf.mono ?_)
  rintro _ ⟨θ, hθ, rfl⟩
  exact h θ hθ

/-- from the law (17): `det G(z) det G(1/z) = det(G_ab)^2` -/
theorem lau' {G G' : Matrix B B ℝ} {E E' : B → B → ℤ} {L : ℤ} (h : ∀ z : ℝ, z ≠ 0 → Gz G E z * Gz G' E' z = -(z ^ L) • (1 : Matrix B B ℝ)) {z : ℝ} (hz : z ≠ 0) :
    (Gz G E z).det * (Gz G E z⁻¹).det = G.det ^ 2 := by
  have h1 := MOPOLY.lau (G := fun i j => G i j) (K := fun i b => -G' b i) (E := E) (F := fun i b => L - E' b i) (fun z hz => by
    rw [mul_eq_one_comm]
    have h2 := h z⁻¹ (inv_ne_zero hz)
    have e1 : (Matrix.of fun i j => G i j * z ^ (-E i j) : Matrix B B ℝ) = Gz G E z⁻¹ := by ext i j; simp only [Gz, Matrix.of_apply, inv_zpow']; ring
    have e2 : (Matrix.of fun b i => -G' b i * z ^ (L - E' b i) : Matrix B B ℝ) = -(z ^ L) • Gz G' E' z⁻¹ := by
      ext i j; simp only [Gz, Matrix.of_apply, inv_zpow', Matrix.smul_apply, smul_eq_mul]; rw [sub_eq_add_neg, zpow_add₀ hz]; ring
    rw [e1, e2, mul_smul_comm, h2, smul_smul, inv_zpow', neg_mul_neg, ← zpow_add₀ hz, add_neg_cancel, zpow_zero, one_smul]) hz
  have e1 : (Matrix.of fun i j => G i j * z ^ (-E i j) : Matrix B B ℝ) = Gz G E z⁻¹ := by ext i j; simp only [Gz, Matrix.of_apply, inv_zpow']; ring
  have e2 : (Matrix.of fun i j => G i j * z ^ E i j : Matrix B B ℝ) = Gz G E z := by ext i j; simp only [Gz, Matrix.of_apply]; ring
  rw [e1, e2] at h1; exact h1

/-- (18) from (17) -/
theorem alg18 {G G' : Matrix B B ℝ} {E E' : B → B → ℤ} {L : ℤ} (h : ∀ z : ℝ, z ≠ 0 → Gz G E z * Gz G' E' z = -(z ^ L) • (1 : Matrix B B ℝ)) (hG : G.det ≠ 0) :
    G.det * G'.det = (-1) ^ Fintype.card B ∧ ∀ Q : ℝ[X], (Gm' G' E').det = C G'.det * Q → (Gm' G fun i j => L - E i j).det = C G.det * Q := by
  have h1 : G.det * G'.det = (-1) ^ Fintype.card B := by
    have := congrArg Matrix.det (h 1 one_ne_zero)
    rwa [Gz_one, Gz_one, Matrix.det_mul, one_zpow, Matrix.det_smul, Matrix.det_one, mul_one] at this
  refine ⟨h1, fun Q hQ => eq_cosh fun θ hθ => ?_⟩
  have hz : Real.exp θ ≠ 0 := (Real.exp_pos θ).ne'
  have hs : 2 * Real.sinh θ ≠ 0 := by have := Real.sinh_pos_iff.2 hθ; positivity
  have s1 := Gz_sub G' E' θ
  have s2 := Gz_sub G (fun i j => L - E i j) θ
  set z := Real.exp θ with hzd
  have hq := congrArg (Polynomial.eval (2 * Real.cosh θ)) hQ
  rw [eval_mul, eval_C, eval_Gm] at hq
  rw [eval_mul, eval_C, eval_Gm]
  set H' := (Matrix.of fun i j => (Chebyshev.S ℝ (E' i j - 1)).eval (2 * Real.cosh θ) * G' i j : Matrix B B ℝ) with hH'
  set H := (Matrix.of fun i j => (Chebyshev.S ℝ ((fun i j => L - E i j) i j - 1)).eval (2 * Real.cosh θ) * G i j : Matrix B B ℝ) with hH
  have e2 : Gz G (fun i j => L - E i j) z - Gz G (fun i j => L - E i j) z⁻¹ = z ^ L • Gz G E z⁻¹ - z ^ (-L) • Gz G E z := by
    ext i j
    simp only [Gz, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, inv_zpow', neg_sub]
    rw [sub_eq_add_neg L, sub_eq_add_neg (E i j), zpow_add₀ hz, zpow_add₀ hz]; ring
  have h2 := h z hz
  have h3 := h z⁻¹ (inv_ne_zero hz)
  rw [inv_zpow'] at h3
  -- G(z) (G'(z) - G'(1/z)) G(1/z) = -(z^L G(1/z) - z^-L G(z))
  have h3' : Gz G' E' z⁻¹ * Gz G E z⁻¹ = -(z ^ (-L)) • (1 : Matrix B B ℝ) := by
    have hzl : -(z ^ (-L)) ≠ 0 := neg_ne_zero.2 (zpow_ne_zero _ hz)
    have a1 : Gz G E z⁻¹ * ((-(z ^ (-L)))⁻¹ • Gz G' E' z⁻¹) = 1 := by rw [mul_smul_comm, h3, smul_smul, inv_mul_cancel₀ hzl, one_smul]
    have a2 := mul_eq_one_comm.1 a1
    rw [smul_mul_assoc] at a2
    rw [← a2, smul_smul, mul_inv_cancel₀ hzl, one_smul]
  have key : Gz G E z * H' * Gz G E z⁻¹ = -H := by
    refine smul_right_injective _ hs ?_
    simp only
    rw [smul_neg, s2, e2, ← smul_mul_assoc, ← mul_smul_comm, s1, mul_sub, sub_mul, h2, mul_assoc, h3', smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    module
  have hd := congrArg Matrix.det key
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_neg, hq] at hd
  have hl := lau' h hz
  have h4 : ((-1 : ℝ) ^ Fintype.card B) * (-1) ^ Fintype.card B = 1 := by rw [← mul_pow]; norm_num
  calc H.det = ((-1 : ℝ) ^ Fintype.card B * (-1) ^ Fintype.card B) * H.det := by rw [h4, one_mul]
    _ = (-1) ^ Fintype.card B * ((Gz G E z).det * (Gz G E z⁻¹).det * (G'.det * Q.eval (2 * Real.cosh θ))) := by rw [mul_assoc, ← hd]; ring
    _ = G.det * Q.eval (2 * Real.cosh θ) := by
        rw [hl, ← h1]
        have : (G.det * G'.det) * (G.det * G'.det) = 1 := by rw [h1, h4]
        linear_combination G.det * Q.eval (2 * Real.cosh θ) * this

/-- (19): `[L-k]_m = -(-1)^j [k]_m` at `m = 2 cos(πj/L)` -/
theorem alg19 {L : ℤ} (hL : 0 < L) {j : ℕ} (h0 : 0 < j) (h1 : (j : ℤ) < L) (k : ℤ) :
    (Chebyshev.S ℝ (L - k - 1)).eval (2 * Real.cos (Real.pi * j / L)) = -(-1) ^ j * (Chebyshev.S ℝ (k - 1)).eval (2 * Real.cos (Real.pi * j / L)) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hj : (0 : ℝ) < j := by exact_mod_cast h0
  have hs : Real.sin (Real.pi * j / L) ≠ 0 := by
    refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    rw [div_lt_iff₀ hL']
    have : (j : ℝ) < L := by exact_mod_cast h1
    exact mul_lt_mul_of_pos_left this Real.pi_pos
  have e1 := Chebyshev.S_two_mul_real_cos (Real.pi * j / L) (L - k - 1)
  have e2 := Chebyshev.S_two_mul_real_cos (Real.pi * j / L) (k - 1)
  refine mul_right_cancel₀ hs ?_
  rw [e1, mul_assoc, e2]
  push_cast
  rw [show ((L : ℝ) - k - 1 + 1) * (Real.pi * j / L) = j * Real.pi - (k - 1 + 1) * (Real.pi * j / L) by field_simp; ring, Real.sin_nat_mul_pi_sub]
  ring
end Alg

section Law
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)
variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

include hM in
/-- the graded inverse of the window matrix: `K(z) G(1/z) = 1` -/
theorem graded {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a a' G) :
    ∃ (K : B → B → ℝ) (σ : B → B → ℤ), (∀ i j, K i j ≠ 0 → (levIdx χ (a i) : ℤ) ≤ time χ (a' j) (σ i j) ∧ time χ (a' j) (σ i j) ≤ levIdx χ (a i) + χ.order) ∧
      (∀ i, a i = ∑ j, K i j • lft χ (σ i j) (a' j)) ∧
      ∀ z : ℝ, z ≠ 0 → (Matrix.of fun b i => K i b * z ^ (time χ (a' b) (σ i b) - levIdx χ (a i) + 1) : Matrix B B ℝ) * (Matrix.of fun i j => G i j * z ^ (-Eab χ a a' i j)) = 1 := by
  obtain ⟨G1, hPr, hG1, -, hu⟩ := pr cs χ hM ha ha'
  obtain rfl : G = G1 := hu G hG
  obtain ⟨K, σ, hw, hK, hKG⟩ := fwd cs χ hM ha ha' hPr hG
  refine ⟨K, σ, hw, hK, fun z hz => ?_⟩
  ext b j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.of_apply]
  set L : ℤ := (χ.order : ℤ) + 2 with hL
  have e1 : ∀ i, K i b * z ^ (time χ (a' b) (σ i b) - levIdx χ (a i) + 1) * (G i j * z ^ (-Eab χ a a' i j)) =
      z ^ ((levIdx χ (a' b) : ℤ) - levIdx χ (a' j)) * (K i b * G i j * z ^ ((σ i b + num χ (a i) (a' j)) * L)) := fun i => by
    have : z ^ (time χ (a' b) (σ i b) - levIdx χ (a i) + 1) * z ^ (-Eab χ a a' i j) = z ^ ((levIdx χ (a' b) : ℤ) - levIdx χ (a' j)) * z ^ ((σ i b + num χ (a i) (a' j)) * L) := by
      rw [← zpow_add₀ hz, ← zpow_add₀ hz]; congr 1; unfold Eab time; ring
    linear_combination K i b * G i j * this
  rw [Finset.sum_congr rfl fun i _ => e1 i, ← Finset.mul_sum]
  let s : Finset ℤ := insert 0 (Finset.univ.image fun i => σ i b + num χ (a i) (a' j))
  have e2 : ∑ i, K i b * G i j * z ^ ((σ i b + num χ (a i) (a' j)) * L) = ∑ n ∈ s, (∑ i, if σ i b + num χ (a i) (a' j) = n then K i b * G i j else 0) * z ^ (n * L) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (σ i b + num χ (a i) (a' j))]
    · rw [ite_eq_left rfl]
    · intro n _ hn; rw [ite_eq_right hn.symm, zero_mul]
    · intro hn; exact absurd (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))) hn
  rw [e2]
  simp only [hKG]
  by_cases hbj : b = j
  · subst hbj
    rw [ite_eq_left rfl, sub_self, zpow_zero, one_mul, Finset.sum_eq_single 0]
    · simp
    · intro n _ hn; simp [hn]
    · intro hn; exact absurd (Finset.mem_insert_self _ _) hn
  · rw [ite_eq_right hbj]
    simp [hbj]

include hM hω in
/-- the window matrix of the pair `(D, kC)` is `-K`, with the exponents `L - F` -/
theorem comp_window {a a' k : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') (hk : IsK χ a k) (hkL : Lists χ k) {K : B → B → ℝ} {σ : B → B → ℤ}
    (hw : ∀ i j, K i j ≠ 0 → (levIdx χ (a i) : ℤ) ≤ time χ (a' j) (σ i j) ∧ time χ (a' j) (σ i j) ≤ levIdx χ (a i) + χ.order)
    (hK : ∀ i, a i = ∑ j, K i j • lft χ (σ i j) (a' j)) :
    IsWindow χ a' k (Matrix.of fun j i => -K i j) ∧ ∀ j i, K i j ≠ 0 → Eab χ a' k j i = ((χ.order : ℤ) + 2) - (time χ (a' j) (σ i j) - levIdx χ (a i) + 1) := by
  obtain ⟨st, hst⟩ := FANPLACE.ex_st cs
  choose x0 hx0 tx0 dx0 using fun i => MOPOLY.at_exists cs χ hM (FANCHAR.mem_ap cs χ ha i) 0
  choose y0 hy0 ty0 dy0 using fun j i => MOPOLY.at_exists cs χ hM (FANCHAR.mem_ap cs χ ha' j) (σ i j)
  have hp : ∀ i, Pl χ ((x0 i).1 + χ.order, st (x0 i).2) := fun i => FANPLACE.pl_h cs χ hM hst (hx0 i)
  have hA : ∀ i, At χ (k i) ((x0 i).1 + χ.order, st (x0 i).2) := fun i => by
    rw [(hk i).2 _ (hp i)]
    have := (MOPOLY.at_sh cs χ hM hst (b := a i) (hx0 i)).1 ⟨hx0 i, 0, tx0 i, dx0 i⟩
    rwa [← add_assoc] at this
  have hd : ∀ i, dd χ ((x0 i).1 + χ.order, st (x0 i).2) = ∑ j, (Matrix.of fun j i => -K i j : Matrix B B ℝ) j i • dd χ (y0 j i) := fun i => by
    rw [FANPLACE.dd_h cs χ hM hst, dx0, MOPOLY.lft0 cs χ, hK i, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Matrix.of_apply, neg_smul, dy0]
  have t0 : ∀ i, (x0 i).1 = levIdx χ (a i) := fun i => by rw [tx0]; unfold time; ring
  obtain ⟨h1, h2⟩ := MOPOLY.bridge cs χ hM ha' hkL (x := y0) (y := fun i => ((x0 i).1 + χ.order, st (x0 i).2)) (fun j i => ⟨hy0 j i, _, ty0 j i, dy0 j i⟩) hA hd
    (fun j i h => by
      have := hw i j (by simpa using h)
      simp only [ty0, t0]; constructor <;> omega)
  refine ⟨h1, fun j i h => ?_⟩
  rw [h2 j i (by simpa using h)]; simp only [ty0, t0]; ring

include hM hω in

theorem law17 {a a' k : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') (hk : IsK χ a k) (hkL : Lists χ k) {G G' : Matrix B B ℝ} (hG : IsWindow χ a a' G) (hG' : IsWindow χ a' k G') :
    ∀ z : ℝ, z ≠ 0 → Gz G (Eab χ a a') z * Gz G' (Eab χ a' k) z = -(z ^ ((χ.order : ℤ) + 2)) • (1 : Matrix B B ℝ) := by
  obtain ⟨K, σ, hw, hK, hz⟩ := graded cs χ hM ha ha' hG
  obtain ⟨h1, h2⟩ := comp_window cs χ hM hω ha ha' hk hkL hw hK
  obtain ⟨G1, -, -, -, hu⟩ := pr cs χ hM ha' hkL
  obtain rfl : G' = _ := (hu G' hG').trans (hu _ h1).symm
  intro z hz0
  have h3 := mul_eq_one_comm.1 (hz z⁻¹ (inv_ne_zero hz0))
  have e1 : (Matrix.of fun i j => G i j * z⁻¹ ^ (-Eab χ a a' i j) : Matrix B B ℝ) = Gz G (Eab χ a a') z := by
    ext i j; simp only [Gz, Matrix.of_apply, inv_zpow', neg_neg]; ring
  have e2 : Gz (Matrix.of fun j i => -K i j) (Eab χ a' k) z = -(z ^ ((χ.order : ℤ) + 2)) • (Matrix.of fun b i => K i b * z⁻¹ ^ (time χ (a' b) (σ i b) - levIdx χ (a i) + 1) : Matrix B B ℝ) := by
    ext j i
    simp only [Gz, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases h : K i j = 0
    · rw [h]; ring
    · rw [h2 j i h, inv_zpow', sub_eq_add_neg, zpow_add₀ hz0]; ring
  rw [e1] at h3
  rw [e2, mul_smul_comm, h3]

include hM in
/-- the polynomial of a pair from the matrix `([E]_m G)` -/
theorem mo_iff {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a a' G) (P : ℝ[X]) :
    G.det ≠ 0 ∧ (MoPoly χ a a' P ↔ (Gm' G (Eab χ a a')).det = C G.det * P) := by
  obtain ⟨P0, -, h2, h3, h4⟩ := MOPOLY.mo_det cs χ hM ha ha' hG
  have h4' : (Gm' G (Eab χ a a')).det = C G.det * P0 := h4
  refine ⟨h3, fun h => ?_, fun h => ?_⟩
  · rw [MOPOLY.mo_unique cs χ hM ha ha' h h2]; exact h4'
  · rw [h4'] at h; rw [← mul_left_cancel₀ (C_ne_zero.2 h3) h]; exact h2

include hM hω in

theorem law18 {a a' k : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') (hk : IsK χ a k) (hkL : Lists χ k) {G : Matrix B B ℝ} (hG : IsWindow χ a a' G)
    {P Q : ℝ[X]} (hP : MoPoly χ a a' P) (hQ : MoPoly χ a' k Q) :
    (Gm' G fun i j => ((χ.order : ℤ) + 2) - Eab χ a a' i j).det = C G.det * Q ∧
      ∀ j : ℕ, 0 < j → j < χ.order + 2 → Q.eval (2 * Real.cos (Real.pi * j / (χ.order + 2))) = (-(-1) ^ j) ^ Fintype.card B * P.eval (2 * Real.cos (Real.pi * j / (χ.order + 2))) := by
  obtain ⟨G', hG', -⟩ := ((unitProof_FANCHAR B W M cs hM χ).1 a' k ha' hkL).1
  have h0 := (mo_iff cs χ hM ha ha' hG P).1
  have h1 := (alg18 (law17 cs χ hM hω ha ha' hk hkL hG hG') h0).2 Q (((mo_iff cs χ hM ha' hkL hG' Q).2).1 hQ)
  refine ⟨h1, fun j j0 j1 => ?_⟩
  have h2 := (((mo_iff cs χ hM ha ha' hG P).2).1 hP)
  refine mul_left_cancel₀ h0 ?_
  have e1 := congrArg (Polynomial.eval (2 * Real.cos (Real.pi * j / (χ.order + 2)))) h1
  have e2 := congrArg (Polynomial.eval (2 * Real.cos (Real.pi * j / (χ.order + 2)))) h2
  rw [eval_mul, eval_C, eval_Gm] at e1 e2
  rw [← e1, mul_left_comm, ← e2, ← Matrix.det_smul]
  congr 1
  ext i l
  have := alg19 (L := (χ.order : ℤ) + 2) (by positivity) j0 (by exact_mod_cast j1) (Eab χ a a' i l)
  push_cast at this
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [this]; ring
end Law
end PartB
end MOALLPAIRS

/-! ### part C -/
namespace MOALLPAIRS
section PartC
open F1 F16 F74 FANCHAR Polynomial
open HXT41 (levIdx)
open FANPLACE (Pl dd ll ip Gm Fam)
open MOPOLY (At MoPoly Labels)

section Trans
variable {B : Type} [Fintype B] [DecidableEq B]

theorem abs_pow_le (N : Matrix B B ℝ) (m : ℕ) (i j : B) : |(N ^ m) i j| ≤ ((N.map fun x => |x|) ^ m) i j := by
  induction m generalizing j with
  | zero => simp only [pow_zero, Matrix.one_apply]; split_ifs <;> simp
  | succ m ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (ih l) (abs_nonneg _)

theorem pow_nonneg' {P : Matrix B B ℝ} (hP : ∀ i j, 0 ≤ P i j) (m : ℕ) (i j : B) : 0 ≤ (P ^ m) i j := by
  induction m generalizing j with
  | zero => simp only [pow_zero, Matrix.one_apply]; split_ifs <;> simp
  | succ m ih => rw [pow_succ, Matrix.mul_apply]; exact Finset.sum_nonneg fun l _ => mul_nonneg (ih l) (hP l j)

/-- if no permutation but the identity has all entries `N (σ i) i` with `σ i ≠ i` not zero, then `|N|` is nilpotent -/
theorem nil_of {N : Matrix B B ℝ} (h0 : ∀ i, N i i = 0) (h : ∀ σ : Equiv.Perm B, σ ≠ 1 → ∃ i, σ i ≠ i ∧ N (σ i) i = 0) : (N.map fun x => |x|) ^ Fintype.card B = 0 := by
  have hc : (N.map fun x => |x|).charpoly = X ^ Fintype.card B := by
    rw [Matrix.charpoly, Matrix.det_apply, Finset.sum_eq_single 1]
    · simp [Matrix.charmatrix_apply, h0]
    · intro σ _ hσ
      obtain ⟨i, h1, h2⟩ := h σ hσ
      rw [Finset.prod_eq_zero (Finset.mem_univ i), smul_zero]
      rw [Matrix.charmatrix_apply_ne _ _ _ h1]; simp [h2]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  have := Matrix.aeval_self_charpoly (N.map fun x => |x|)
  rwa [hc, map_pow, aeval_X] at this

theorem core_trans {N K : Matrix B B ℝ} (hK : (1 - N) * K = 1) (h0 : ∀ i, N i i = 0) (h : ∀ σ : Equiv.Perm B, σ ≠ 1 → ∃ i, σ i ≠ i ∧ N (σ i) i = 0) :
    (∀ j, K j j ≠ 0) ∧ ∀ t : Equiv.Perm B, (∀ j, K (t j) j ≠ 0) → t = 1 := by
  set n := Fintype.card B with hn
  set P := N.map fun x => |x| with hPd
  have hP : P ^ n = 0 := nil_of h0 h
  have hP0 : ∀ i j, 0 ≤ P i j := fun i j => abs_nonneg _
  have hN : N ^ n = 0 := by
    ext i j
    have := abs_pow_le N n i j
    rw [← hPd, hP] at this
    exact abs_nonpos_iff.1 this
  have hKe : K = ∑ k ∈ Finset.range n, N ^ k := by
    have h1 : (1 - N) * ∑ k ∈ Finset.range n, N ^ k = 1 := by rw [mul_neg_geom_sum, hN, sub_zero]
    calc K = (∑ k ∈ Finset.range n, N ^ k) * (1 - N) * K := by rw [mul_eq_one_comm.1 h1, one_mul]
      _ = _ := by rw [mul_assoc, hK, mul_one]
  have hpos : ∀ k i j, (N ^ k) i j ≠ 0 → 0 < (P ^ k) i j := fun k i j hne => (abs_pos.2 hne).trans_le (abs_pow_le N k i j)
  constructor
  · intro j
    have hz : ∀ k, k ≠ 0 → (N ^ k) j j = 0 := by
      intro k hk
      by_contra hne
      have h1 := hpos k j j hne
      have h2 : ∀ r : ℕ, 0 < ((P ^ k) ^ r) j j := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          rw [pow_succ, Matrix.mul_apply]
          exact (mul_pos ih h1).trans_le (Finset.single_le_sum (f := fun l => ((P ^ k) ^ r) j l * (P ^ k) l j) (fun l _ => mul_nonneg (pow_nonneg' (pow_nonneg' hP0 k) r j l) (pow_nonneg' hP0 k l j)) (Finset.mem_univ j))
      have h3 := h2 n
      rw [← pow_mul, mul_comm, pow_mul, hP, zero_pow hk] at h3
      exact lt_irrefl _ h3
    have hn0 : 0 ∈ Finset.range n := Finset.mem_range.2 (Fintype.card_pos_iff.2 ⟨j⟩)
    rw [hKe, Matrix.sum_apply, Finset.sum_eq_single 0 (fun k _ hk => hz k hk) (fun hh => absurd hn0 hh)]
    simp
  · intro t ht
    by_contra hne
    obtain ⟨j0, hj0⟩ : ∃ j, t j ≠ j := by
      by_contra hc; push Not at hc; exact hne (Equiv.ext hc)
    set U := P * ∑ k ∈ Finset.range n, P ^ k with hU
    have hcm : Commute P (∑ k ∈ Finset.range n, P ^ k) := Commute.sum_right _ _ _ fun k _ => (Commute.refl P).pow_right k
    have hUn : U ^ n = 0 := by rw [hU, hcm.mul_pow, hP, zero_mul]
    have hUs : U = ∑ k ∈ Finset.range n, P ^ (k + 1) := by rw [hU, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => (pow_succ' P k).symm
    have hU0 : ∀ i j, 0 ≤ U i j := fun i j => by rw [hUs, Matrix.sum_apply]; exact Finset.sum_nonneg fun k _ => pow_nonneg' hP0 _ i j
    have hUp : ∀ i j, i ≠ j → K i j ≠ 0 → 0 < U i j := by
      intro i j hij hk
      rw [hKe, Matrix.sum_apply] at hk
      obtain ⟨k, hk1, hk2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
      have hk0 : k ≠ 0 := by rintro rfl; simp [hij] at hk2
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      rw [hUs, Matrix.sum_apply]
      refine (hpos _ i j hk2).trans_le (Finset.single_le_sum (f := fun k => (P ^ (k + 1)) i j) (fun k _ => pow_nonneg' hP0 _ i j) (Finset.mem_range.2 ?_))
      have := Finset.mem_range.1 hk1; omega
    have key : ∀ m : ℕ, 0 < (U ^ m) ((t ^ m) j0) j0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hmv : t ((t ^ m) j0) ≠ (t ^ m) j0 := by
          intro he
          have : (t ^ m) (t j0) = (t ^ m) j0 := by rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply, he]
          exact hj0 ((t ^ m).injective this)
        have h1 := hUp _ _ hmv (ht _)
        rw [pow_succ' U, Matrix.mul_apply, pow_succ' t, Equiv.Perm.mul_apply]
        exact (mul_pos h1 ih).trans_le (Finset.single_le_sum (f := fun l => U (t ((t ^ m) j0)) l * (U ^ m) l j0) (fun l _ => mul_nonneg (hU0 _ l) (pow_nonneg' hU0 m l j0)) (Finset.mem_univ _))
    have := key n
    rw [hUn] at this
    exact lt_irrefl _ this

/-- a matrix with exactly one transversal has an inverse with exactly one transversal, the inverse permutation -/
theorem trans_inv {A K : Matrix B B ℝ} (hK : A * K = 1) {s : Equiv.Perm B} (hs : ∀ s' : Equiv.Perm B, (∀ j, A (s' j) j ≠ 0) ↔ s' = s) :
    ∀ s' : Equiv.Perm B, (∀ i, K (s' i) i ≠ 0) ↔ s' = s⁻¹ := by
  have hd : ∀ j, A (s j) j ≠ 0 := (hs s).2 rfl
  let N : Matrix B B ℝ := Matrix.of fun i j => (1 : Matrix B B ℝ) i j - (A (s i) i)⁻¹ * A (s i) j
  let K' : Matrix B B ℝ := Matrix.of fun l j => K l (s j) * A (s j) j
  have h1 : (1 - N) * K' = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [N, K', Matrix.sub_apply, Matrix.of_apply, sub_sub_cancel]
    have h2 : ∑ l, A (s i) l * K l (s j) = (1 : Matrix B B ℝ) (s i) (s j) := by rw [← hK, Matrix.mul_apply]
    rw [Finset.sum_congr rfl fun l _ => show (A (s i) i)⁻¹ * A (s i) l * (K l (s j) * A (s j) j) = (A (s i) i)⁻¹ * A (s j) j * (A (s i) l * K l (s j)) by ring, ← Finset.mul_sum, h2]
    by_cases h : i = j
    · subst h; simp [hd]
    · simp [h, s.injective.ne h]
  have h0 : ∀ i, N i i = 0 := fun i => by simp only [N, Matrix.of_apply, Matrix.one_apply_eq]; rw [inv_mul_cancel₀ (hd i), sub_self]
  obtain ⟨c1, c2⟩ := core_trans h1 h0 fun σ hσ => by
    have : ¬ ∀ j, A ((s * σ) j) j ≠ 0 := fun hh => hσ (by have := (hs _).1 hh; exact mul_eq_left.1 this)
    push Not at this
    obtain ⟨i, hi⟩ := this
    have hne : σ i ≠ i := fun he => hd i (by rw [Equiv.Perm.mul_apply, he] at hi; exact hi)
    refine ⟨i, hne, ?_⟩
    simp only [N, Matrix.of_apply, Matrix.one_apply_ne hne]
    rw [Equiv.Perm.mul_apply] at hi; rw [hi, mul_zero, sub_zero]
  intro s'
  constructor
  · intro h
    have := c2 (s' * s) fun j => by
      simp only [K', Matrix.of_apply, Equiv.Perm.mul_apply]
      exact mul_ne_zero (h (s j)) (hd j)
    exact eq_inv_of_mul_eq_one_left this
  · rintro rfl i
    have := c1 (s⁻¹ i)
    simp only [K', Matrix.of_apply, show s (s⁻¹ i) = i from s.apply_symm_apply i] at this
    exact left_ne_zero_of_mul this
end Trans

section Cor
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)
variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

include hM hω in
/-- the second half of the proposition: the transversal of `(D, kC)` -/
theorem trans_kC {a a' k : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') (hk : IsK χ a k) (hkL : Lists χ k) {G G' : Matrix B B ℝ} (hG : IsWindow χ a a' G) (hG' : IsWindow χ a' k G')
    {s : Equiv.Perm B} (hs : ∀ s' : Equiv.Perm B, (∀ j, G (s' j) j ≠ 0) ↔ s' = s) :
    (∀ s' : Equiv.Perm B, (∀ i, G' (s' i) i ≠ 0) ↔ s' = s⁻¹) ∧ ∀ i, Eab χ a' k (s⁻¹ i) i = ((χ.order : ℤ) + 2) - Eab χ a a' i (s⁻¹ i) := by
  have h17 := law17 cs χ hM hω ha ha' hk hkL hG hG'
  have h1 := h17 1 one_ne_zero
  rw [Gz_one, Gz_one, one_zpow] at h1
  have h2 : G * (-G') = 1 := by rw [mul_neg, h1]; module
  have h3 := trans_inv h2 hs
  have h4 : ∀ s' : Equiv.Perm B, (∀ i, G' (s' i) i ≠ 0) ↔ s' = s⁻¹ := fun s' => by rw [← h3 s']; simp
  refine ⟨h4, fun i => ?_⟩
  -- the exponents: the graded inverse gives them entry by entry
  obtain ⟨K, σ, hw, hK, hz⟩ := graded cs χ hM ha ha' hG
  obtain ⟨c1, c2⟩ := comp_window cs χ hM hω ha ha' hk hkL hw hK
  obtain ⟨G1, -, -, -, hu⟩ := pr cs χ hM ha' hkL
  have e : G' = _ := (hu G' hG').trans (hu _ c1).symm
  have hne : K i (s⁻¹ i) ≠ 0 := by have := (h4 s⁻¹).2 rfl i; rw [e] at this; simpa using this
  rw [c2 _ _ hne]
  have r1 := hw i (s⁻¹ i) hne
  have r2 := FANTWO.numwin cs χ hM ha ha' i (s⁻¹ i) 0
  have r3 : (σ i (s⁻¹ i) + num χ (a i) (a' (s⁻¹ i))) * ((χ.order : ℤ) + 2) = (time χ (a' (s⁻¹ i)) (σ i (s⁻¹ i)) - levIdx χ (a i) + 1) - Eab χ a a' i (s⁻¹ i) := by
    unfold Eab time; ring
  unfold Eab
  unfold Eab at r3
  simp only [time] at r1 r2 r3 ⊢
  rw [zero_mul, add_zero, zero_add] at r2
  have hL := MOPOLY.Lpos cs χ
  have h0 : σ i (s⁻¹ i) + num χ (a i) (a' (s⁻¹ i)) = 0 := by
    have u1 : -1 < σ i (s⁻¹ i) + num χ (a i) (a' (s⁻¹ i)) := by
      by_contra hc
      have := mul_le_mul_of_nonneg_right (show σ i (s⁻¹ i) + num χ (a i) (a' (s⁻¹ i)) ≤ -1 by omega) hL.le
      linarith
    have u2 : σ i (s⁻¹ i) + num χ (a i) (a' (s⁻¹ i)) < 1 := by
      by_contra hc
      have := mul_le_mul_of_nonneg_right (show 1 ≤ σ i (s⁻¹ i) + num χ (a i) (a' (s⁻¹ i)) by omega) hL.le
      linarith
    omega
  rw [h0, zero_mul] at r3
  linarith
end Cor
end PartC
end MOALLPAIRS

/-! ### part D -/
namespace MOALLPAIRS
section PartD
open F1 F16 F74 FANCHAR Polynomial
open HXT41 (levIdx)
open FANPLACE (Pl dd ll ip Gm Fam)
open MOPOLY (At MoPoly Labels)

section Res
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)
variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {z : ℝ} (hz : z ≠ 0) (hz1 : z ^ 2 ≠ 1)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "LL" => ((χ.order : ℤ) + 2)

theorem Az_apply (v : B →₀ ℝ) : Az χ z v = v + z ^ LL • ρ (FANPLACE.gam χ) v := rfl

include hz1 hz in
theorem zL_ne : (z ^ LL) ^ 2 ≠ 1 := by
  intro h
  rw [show LL = ((χ.order + 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, ← pow_mul, mul_comm, pow_mul] at h
  exact hz1 ((pow_eq_one_iff_of_nonneg (sq_nonneg z) (by omega)).1 h)

include hz hz1 in
theorem Az_unit : IsUnit (Az χ z) := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  rw [Az_apply] at hv
  by_contra hne
  have h1 : v = -(z ^ LL • ρ (FANPLACE.gam χ) v) := eq_neg_of_add_eq_zero_left hv
  have h2 : ip M v v = (z ^ LL) ^ 2 * ip M v v := by
    conv_lhs => rw [h1]
    rw [FANPLACE.ip_neg, FANPLACE.ip_neg', FANPLACE.ip_smul, FANPLACE.ip_symm, FANPLACE.ip_smul, FANPLACE.ip_rep]; ring
  have h3 : 0 < ip M v v := by unfold ip; have := F16.Glue.geometricForm_pos cs v hne; linarith
  exact zL_ne cs χ hz hz1 (by nlinarith [mul_right_cancel₀ h3.ne' (show (z ^ LL) ^ 2 * ip M v v = 1 * ip M v v by linarith)])

include hz hz1 in
theorem Rz_Az (v : B →₀ ℝ) : Rz χ z (Az χ z v) = v := by
  have := Ring.inverse_mul_cancel _ (Az_unit cs χ hz hz1); exact LinearMap.congr_fun this v

include hz hz1 in
theorem Az_Rz (v : B →₀ ℝ) : Az χ z (Rz χ z v) = v := by
  have := Ring.mul_inverse_cancel _ (Az_unit cs χ hz hz1); exact LinearMap.congr_fun this v

theorem Az_dk (n : ℤ) (v : B →₀ ℝ) : Az χ z (dk cs χ n v) = dk cs χ n (Az χ z v) := by
  rw [Az_apply, Az_apply, map_add, map_smul, gam_dk]

include hz hz1 in
theorem Rz_dk (n : ℤ) (v : B →₀ ℝ) : Rz χ z (dk cs χ n v) = dk cs χ n (Rz χ z v) := by
  conv_lhs => rw [← Az_Rz cs χ hz hz1 v, ← Az_dk, Rz_Az cs χ hz hz1]

include hz hz1 in
/-- `R v = v - z^L γ R v` -/
theorem Rz_eq (v : B →₀ ℝ) : Rz χ z v = v - z ^ LL • ρ (FANPLACE.gam χ) (Rz χ z v) := by
  have := Az_Rz cs χ hz hz1 v
  rw [Az_apply] at this
  exact eq_sub_of_add_eq this

/-- the shift number that brings `t_x - t_y` into `[1, L]` -/
noncomputable def nn (x y : ℤ × B) : ℤ := -((x.1 - y.1 - 1) / LL)

theorem nn_spec (x y : ℤ × B) : 1 ≤ x.1 + nn cs χ x y * LL - y.1 ∧ x.1 + nn cs χ x y * LL - y.1 ≤ LL := by
  have h1 := Int.emod_add_mul_ediv (x.1 - y.1 - 1) LL
  have h2 := Int.emod_nonneg (x.1 - y.1 - 1) (MOPOLY.Lpos cs χ).ne'
  have h3 := Int.emod_lt_of_pos (x.1 - y.1 - 1) (MOPOLY.Lpos cs χ)
  unfold nn
  rw [neg_mul, mul_comm ((x.1 - y.1 - 1) / LL)]
  constructor <;> linarith

theorem uniq {n n' u : ℤ} (h1 : 1 ≤ u + n * LL) (h2 : u + n * LL ≤ LL) (h3 : 1 ≤ u + n' * LL) (h4 : u + n' * LL ≤ LL) : n = n' := by
  obtain ⟨m, -, hm⟩ := FANTRANS.lift_unique LL u 1 (MOPOLY.Lpos cs χ)
  exact (hm n ⟨h1, by linarith⟩).trans (hm n' ⟨h3, by linarith⟩).symm

/-- the closed form (8), read in the lift with `1 ≤ t_x - t_y ≤ L` -/
noncomputable def gr (ω : B → B →₀ ℝ) (z : ℝ) (x y : ℤ × B) : ℝ :=
  z ^ (x.1 + nn cs χ x y * LL - y.1 - 1) * ip M (Rz χ z (dk cs χ (nn cs χ x y) (dd χ x))) (ll χ ω (y.1 + 2, y.2))

theorem gr_eq {x y : ℤ × B} {n : ℤ} (h1 : 1 ≤ x.1 + n * LL - y.1) (h2 : x.1 + n * LL - y.1 ≤ LL) :
    gr cs χ ω z x y = z ^ (x.1 + n * LL - y.1 - 1) * ip M (Rz χ z (dk cs χ n (dd χ x))) (ll χ ω (y.1 + 2, y.2)) := by
  have h := nn_spec cs χ x y
  have e : nn cs χ x y = n := uniq cs χ (u := x.1 - y.1) (by linarith [h.1]) (by linarith [h.2]) (by linarith) (by linarith)
  unfold gr; rw [e]

theorem gr_lab1 (y : ℤ × B) : LabFun χ fun x => gr cs χ ω z x y := by
  intro b _ x x' hx hx'
  obtain ⟨p, h1, h2⟩ := at_two cs χ hx hx'
  have h := nn_spec cs χ x y
  have e : x'.1 + (nn cs χ x y - p) * LL = x.1 + nn cs χ x y * LL := by rw [h1]; ring
  simp only
  rw [gr_eq cs χ (x := x') (n := nn cs χ x y - p) (by rw [e]; exact h.1) (by rw [e]; exact h.2), e, h2, ← dk_add, sub_add_cancel]; rfl

include hM hω hz hz1 in
theorem gr_lab2 (x : ℤ × B) : LabFun χ fun y => gr cs χ ω z x y := by
  intro b _ y y' hy hy'
  obtain ⟨p, h1, h2⟩ := at_two cs χ hy hy'
  have h := nn_spec cs χ x y
  have e : x.1 + (nn cs χ x y + p) * LL - y'.1 = x.1 + nn cs χ x y * LL - y.1 := by rw [h1]; ring
  simp only
  rw [gr_eq cs χ (y := y') (n := nn cs χ x y + p) (by rw [e]; exact h.1) (by rw [e]; exact h.2), e]
  have e2 : ll χ ω (y'.1 + 2, y'.2) = dk cs χ p (ll χ ω (y.1 + 2, y.2)) := by
    rw [FANPLACE.ll_2, FANPLACE.ll_2, ll_dk cs χ hM hω hy.1 hy'.1 h2, gam_dk]
  rw [e2, add_comm (nn cs χ x y) p, dk_add, Rz_dk cs χ hz hz1, ip_dk]; rfl

/-- the linear form behind the closed form -/
noncomputable def ph (z : ℝ) (n : ℤ) (w : B →₀ ℝ) : (B →₀ ℝ) →ₗ[ℝ] ℝ := (MOPOLY.ipl M w) ∘ₗ (Rz χ z) ∘ₗ (dk cs χ n)

theorem ph_apply (n : ℤ) (w v : B →₀ ℝ) : ph cs χ z n w v = ip M (Rz χ z (dk cs χ n v)) w := MOPOLY.ipl_apply (M := M) _ _

include hM hω hz hz1 in
/-- the change of the closed form at the end of its range -/
theorem glue {x y : ℤ × B} (hx : Pl χ x) (hy : Pl χ y) {n : ℤ} {e : ℤ} (he : x.1 + n * LL - y.1 = LL + 1 + e) (he0 : 0 ≤ e) (he1 : e + 1 ≤ LL) :
    ∃ w, Pl χ w ∧ w.1 = y.1 + 1 + e ∧ dd χ w = dk cs χ (n - 1) (dd χ x) ∧
      gr cs χ ω z x y = z ^ (x.1 + n * LL - y.1 - 1) * ph cs χ z n (ll χ ω (y.1 + 2, y.2)) (dd χ x) + z ^ e * ip M (dd χ w) (ll χ ω (y.1 + 2, y.2)) := by
  obtain ⟨w, h1, h2, h3⟩ := ex_dk cs χ hM hx (n - 1)
  refine ⟨w, h1, by rw [h2]; linarith, h3, ?_⟩
  have e1 : x.1 + (n - 1) * LL - y.1 = e + 1 := by linarith
  rw [gr_eq cs χ (n := n - 1) (by rw [e1]; linarith) (by rw [e1]; exact he1), e1, ← h3, ph_apply, show n = 1 + (n - 1) by ring, dk_add, ← h3, dk_one]
  rw [show x.1 + (1 + (n - 1)) * LL - y.1 - 1 = LL + e by linarith, zpow_add₀ hz, show e + 1 - 1 = e by ring]
  have h4 : ip M (Rz χ z (dd χ w)) (ll χ ω (y.1 + 2, y.2)) = ip M (dd χ w) (ll χ ω (y.1 + 2, y.2)) - z ^ LL * ip M (Rz χ z (ρ (FANPLACE.gam χ) (dd χ w))) (ll χ ω (y.1 + 2, y.2)) := by
    have h5 : Rz χ z (dd χ w) + z ^ LL • Rz χ z (ρ (FANPLACE.gam χ) (dd χ w)) = dd χ w := by
      rw [← map_smul, ← map_add, ← Az_apply, Rz_Az cs χ hz hz1]
    have h6 := congrArg (fun v => ip M v (ll χ ω (y.1 + 2, y.2))) h5
    simp only [FANPLACE.ip_add, FANPLACE.ip_smul] at h6
    linarith
  rw [h4, map_neg, FANPLACE.ip_neg]; ring

include hM hω hz hz1 in
/-- the closed form is the inverse of the mesh matrix -/
theorem gr_green : IsGreen χ z (gr cs χ ω z) := by
  classical
  refine ⟨fun y _ => gr_lab1 cs χ y, fun x _ => gr_lab2 cs χ hM hω hz hz1 x, fun x y hx hy => ?_⟩
  have hL := MOPOLY.Lpos cs χ
  have hL2 := MOPOLY.ord_nonneg cs χ hM
  obtain ⟨h1, h2⟩ := nn_spec cs χ x y
  set n := nn cs χ x y with hn
  set v := ll χ ω (y.1 + 2, y.2) with hv
  set F : ℤ × B → ℝ := fun w => z ^ (w.1 + n * LL - y.1 - 1) * ph cs χ z n v (dd χ w) with hF
  have hyp := FANPLACE.pl_2 cs χ hy
  have hxp := FANPLACE.pl_2 cs χ hx
  -- the mesh relation for the linear form
  have key : z * F x + z⁻¹ * F (x.1 + 2, x.2) - ∑ j, Gm M x.2 j * F (x.1 + 1, j) = 0 := by
    have hm := MOPOLY.mesh cs χ (ph cs χ z n v) (u := x.1) (k := x.2) hx
    have p1 : z * z ^ (x.1 + n * LL - y.1 - 1) = z ^ (x.1 + n * LL - y.1) := by
      rw [← zpow_one_add₀ hz]; congr 1; ring
    have p2 : z⁻¹ * z ^ (x.1 + 2 + n * LL - y.1 - 1) = z ^ (x.1 + n * LL - y.1) := by
      rw [← zpow_neg_one, ← zpow_add₀ hz]; congr 1; ring
    have p3 : ∑ j, Gm M x.2 j * F (x.1 + 1, j) = z ^ (x.1 + n * LL - y.1) * ∑ j, Gm M x.2 j * ph cs χ z n v (dd χ (x.1 + 1, j)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hF]; rw [show x.1 + 1 + n * LL - y.1 - 1 = x.1 + n * LL - y.1 by ring]; ring
    rw [p3, ← hm]
    simp only [hF]
    linear_combination ph cs χ z n v (dd χ x) * p1 + ph cs χ z n v (dd χ (x.1 + 2, x.2)) * p2
  have hx0 : gr cs χ ω z x y = F x := by simp only [hF]; rw [ph_apply]; rfl
  have hin : ∀ w : ℤ × B, 1 ≤ w.1 + n * LL - y.1 → w.1 + n * LL - y.1 ≤ LL → gr cs χ ω z w y = F w := fun w a b => by
    simp only [hF]; rw [ph_apply]; exact gr_eq cs χ a b
  have hmid : ∀ j, Gm M x.2 j * gr cs χ ω z (x.1 + 1, j) y = Gm M x.2 j * F (x.1 + 1, j) := fun j => by
    by_cases hg : Gm M x.2 j = 0
    · rw [hg, zero_mul, zero_mul]
    · have hp : Pl χ (x.1 + 1, j) := MOPOLY.pl_adj cs χ (u := x.1) (k := x.2) hx (MOPOLY.gm_adj hg)
      congr 1
      by_cases hk : x.1 + n * LL - y.1 = LL
      · obtain ⟨w, w1, w2, -, w4⟩ := glue cs χ hM hω hz hz1 hp hy (n := n) (e := 0) (by simp only; linarith) le_rfl (by linarith)
        rw [w4, FANPLACE.n3 cs χ hM hω w1 hyp (Or.inl (by simp only; rw [w2]; ring)), mul_zero, add_zero]
      · exact hin _ (by simp only; linarith) (by simp only; omega)
  -- the value at `x^+`
  have hend : gr cs χ ω z (x.1 + 2, x.2) y = F (x.1 + 2, x.2) + if SameLab χ x y then z else 0 := by
    have hsame : SameLab χ x y → x.1 + n * LL - y.1 = LL ∧ dd χ y = dk cs χ (n - 1) (dd χ x) := by
      rintro ⟨b, -, hb, hb'⟩
      obtain ⟨p, p1, p2⟩ := at_two cs χ hb hb'
      have e1 : x.1 + (p + 1) * LL - y.1 = LL := by rw [p1]; ring
      have e2 : n = p + 1 := uniq cs χ (u := x.1 - y.1) (by linarith) (by linarith) (by linarith) (by linarith)
      rw [e2]; exact ⟨e1, by rw [add_sub_cancel_right]; exact p2⟩
    by_cases hk : x.1 + n * LL - y.1 = LL
    · obtain ⟨w, w1, w2, w3, w4⟩ := glue cs χ hM hω hz hz1 hxp hy (n := n) (e := 1) (by simp only; linarith) zero_le_one (by linarith)
      have hiff : w = (y.1 + 2, y.2) ↔ SameLab χ x y := by
        constructor
        · intro h
          have h5 : dd χ (y.1 + 2, y.2) = dk cs χ (n - 1) (dd χ (x.1 + 2, x.2)) := by rw [← h]; exact w3
          rw [FANPLACE.dd_2, FANPLACE.dd_2, ← gam_dk] at h5
          obtain ⟨b, hb, hb'⟩ := MOPOLY.label_exists cs χ hM hx
          exact ⟨b, hb, hb', at_dk cs χ hb' hy (n := n - 1) (by linarith) (gam_inj cs χ h5)⟩
        · intro h
          refine dd_inj0 cs χ hM (by rw [w2]; ring) ?_
          rw [w3, FANPLACE.dd_2, FANPLACE.dd_2, (hsame h).2, gam_dk]
      rw [w4, FANPLACE.n1e cs χ hM hω w1 hyp (by rw [w2]; ring), zpow_one]
      simp only [hiff, mul_ite, mul_one, mul_zero]; rfl
    · rw [if_neg fun h => hk (hsame h).1, add_zero]
      by_cases hk' : x.1 + n * LL - y.1 = LL - 1
      · obtain ⟨w, w1, w2, -, w4⟩ := glue cs χ hM hω hz hz1 hxp hy (n := n) (e := 0) (by simp only; linarith) le_rfl (by linarith)
        rw [w4, FANPLACE.n3 cs χ hM hω w1 hyp (Or.inl (by simp only; rw [w2]; ring)), mul_zero, add_zero]
      · exact hin _ (by simp only; linarith) (by simp only; omega)
  unfold msh
  simp only
  rw [Finset.sum_congr rfl fun j _ => hmid j, hend, hx0]
  split_ifs with h
  · rw [mul_add, inv_mul_cancel₀ hz]; linarith
  · rw [add_zero]; exact key
end Res
end PartD
end MOALLPAIRS

/-! ### part E -/
namespace MOALLPAIRS
section PartE
open F1 F16 F74 FANCHAR Polynomial
open HXT41 (levIdx)
open FANPLACE (Pl dd ll ip Gm Fam)
open MOPOLY (At MoPoly Labels sl IsAcy)

section Uni
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)
variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {z : ℝ} (hz : z ≠ 0) (hz1 : z ^ 2 ≠ 1)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "LL" => ((χ.order : ℤ) + 2)

/-- a solution of the mesh relation on the places that is zero at the times 0 and 1 is zero -/
theorem prop0 {D : ℤ × B → ℝ} (hD : ∀ x, Pl χ x → D (x.1 + 2, x.2) + D x = ∑ j, Gm M x.2 j * D (x.1 + 1, j))
    (h0 : ∀ i, Pl χ (0, i) → D (0, i) = 0) (h1 : ∀ i, Pl χ (1, i) → D (1, i) = 0) : ∀ x, Pl χ x → D x = 0 := by
  have hs : ∀ (u : ℤ) (i : B), Pl χ (u, i) → (∀ j, Pl χ (u + 1, j) → D (u + 1, j) = 0) → ∑ j, Gm M i j * D (u + 1, j) = 0 := fun u i hp h => by
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hg : Gm M i j = 0
    · rw [hg, zero_mul]
    · rw [h j (MOPOLY.pl_adj cs χ (u := u) (k := i) hp (MOPOLY.gm_adj hg)), mul_zero]
  have main : ∀ n : ℕ, (∀ i, Pl χ ((n : ℤ), i) → D ((n : ℤ), i) = 0) ∧ (∀ i, Pl χ ((n : ℤ) + 1, i) → D ((n : ℤ) + 1, i) = 0) ∧
      (∀ i, Pl χ (-(n : ℤ), i) → D (-(n : ℤ), i) = 0) ∧ ∀ i, Pl χ (-(n : ℤ) + 1, i) → D (-(n : ℤ) + 1, i) = 0 := by
    intro n
    induction n with
    | zero => simpa using ⟨h0, h1, h0, h1⟩
    | succ n ih =>
      obtain ⟨a1, a2, a3, a4⟩ := ih
      refine ⟨fun i hp => ?_, fun i hp => ?_, fun i hp => ?_, fun i hp => ?_⟩
      · push_cast at hp ⊢; exact a2 i hp
      · push_cast at hp ⊢
        have hp' : Pl χ ((n : ℤ), i) := MOPOLY.pl_of_par cs χ hp (by omega)
        have h := hD _ hp'
        simp only at h
        rw [hs _ _ hp' a2, a1 i hp', add_zero] at h
        rw [show (n : ℤ) + 1 + 1 = n + 2 by ring]; exact h
      · push_cast at hp ⊢
        have h := hD _ hp
        simp only at h
        have e1 : -((n : ℤ) + 1) + 1 = -n := by ring
        have e2 : -((n : ℤ) + 1) + 2 = -n + 1 := by ring
        rw [hs _ _ hp (by rw [e1]; exact a3), e2, a4 i (by rw [← e2]; exact FANPLACE.pl_2 cs χ hp), zero_add] at h
        exact h
      · push_cast at hp ⊢
        have e1 : -((n : ℤ) + 1) + 1 = -n := by ring
        rw [e1] at hp ⊢; exact a3 i hp
  rintro ⟨t, i⟩ hp
  rcases le_total 0 t with h | h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h; exact (main n).1 i hp
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h)
    obtain rfl : t = -(n : ℤ) := by omega
    exact (main n).2.2.1 i hp

theorem sl_time {t : ℤ} (ht : t = 0 ∨ t = 1) {i : B} (hp : Pl χ (t, i)) : sl χ 0 i = t := by
  unfold Pl at hp
  unfold sl
  simp only at hp
  rcases ht with rfl | rfl
  · rw [if_pos hp]
  · rw [if_neg]; · rfl
    rw [hp]; simp

include hM hω in
/-- a solution of the mesh relation is a linear form on the roots -/
theorem form_of {D : ℤ × B → ℝ} (hD : ∀ x, Pl χ x → D (x.1 + 2, x.2) + D x = ∑ j, Gm M x.2 j * D (x.1 + 1, j)) :
    ∃ φ : (B →₀ ℝ) →ₗ[ℝ] ℝ, ∀ x, Pl χ x → D x = φ (dd χ x) := by
  obtain ⟨st, hst⟩ := FANPLACE.ex_st cs
  obtain ⟨b, hb⟩ := MOPOLY.acy_basis cs χ hM hω (MOPOLY.sl_acy cs χ 0)
  let φ : (B →₀ ℝ) →ₗ[ℝ] ℝ := b.constr ℝ fun i => D (sl χ 0 i, i)
  have hφ : ∀ i, φ (dd χ (sl χ 0 i, i)) = D (sl χ 0 i, i) := fun i => by rw [← hb i]; exact Module.Basis.constr_basis _ _ _ _
  refine ⟨φ, fun x hx => sub_eq_zero.1 (prop0 cs χ (D := fun x => D x - φ (dd χ x)) (fun x hx => ?_) (fun i hp => ?_) (fun i hp => ?_) x hx)⟩
  · have h1 := hD x hx
    have h2 := MOPOLY.mesh cs χ φ (u := x.1) (k := x.2) hx
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← h1, ← h2]; ring
  · have := hφ i; rw [sl_time cs χ (Or.inl rfl) hp] at this; (try simp only); rw [this, sub_self]
  · have := hφ i; rw [sl_time cs χ (Or.inr rfl) hp] at this; (try simp only); rw [this, sub_self]

include hM hω hz hz1 in
/-- a function on the labels with `Mesh(z) e = 0` is zero -/
theorem msh_inj {e : ℤ × B → ℝ} (he : LabFun χ e) (h : ∀ x, Pl χ x → msh M z e x = 0) : ∀ x, Pl χ x → e x = 0 := by
  obtain ⟨φ, hφ⟩ := form_of cs χ hM hω (D := fun x => z ^ (-x.1) * e x) fun x hx => by
    have h1 := h x hx
    unfold msh at h1
    have p1 : z ^ (-(x.1 + 2)) = z ^ (-(x.1 + 1)) * z⁻¹ := by rw [← zpow_neg_one, ← zpow_add₀ hz]; congr 1; ring
    have p2 : z ^ (-x.1) = z ^ (-(x.1 + 1)) * z := by rw [← zpow_add_one₀ hz]; congr 1; ring
    simp only
    rw [p1, p2, Finset.sum_congr rfl fun j _ => show Gm M x.2 j * (z ^ (-(x.1 + 1)) * e (x.1 + 1, j)) = z ^ (-(x.1 + 1)) * (Gm M x.2 j * e (x.1 + 1, j)) by ring, ← Finset.mul_sum]
    linear_combination z ^ (-(x.1 + 1)) * h1
  have h2 : ∀ x, Pl χ x → φ (Az χ z (dd χ x)) = 0 := fun x hx => by
    obtain ⟨y, y1, y2, y3⟩ := ex_dk cs χ hM hx 1
    obtain ⟨b, hb, hbx⟩ := MOPOLY.label_exists cs χ hM hx
    have h3 := he b hb x y hbx (at_dk cs χ hbx y1 y2 y3)
    have h4 := hφ x hx
    have h5 := hφ y y1
    (try simp only at h4 h5)
    rw [y3, dk_one, map_neg, y2, ← h3, one_mul, neg_add, zpow_add₀ hz] at h5
    rw [Az_apply, map_add, map_smul, ← h4, smul_eq_mul]
    have h6 : φ (ρ (FANPLACE.gam χ) (dd χ x)) = -(z ^ (-x.1) * z ^ (-LL) * e x) := by linarith
    have h7 : z ^ LL * z ^ (-LL) = 1 := by rw [← zpow_add₀ hz, add_neg_cancel, zpow_zero]
    rw [h6]; linear_combination -(z ^ (-x.1) * e x) * h7
  obtain ⟨st, hst⟩ := FANPLACE.ex_st cs
  have hacy := MOPOLY.sl_acy cs χ 0
  obtain ⟨b, hb⟩ := MOPOLY.acy_basis cs χ hM hω hacy
  have h3 : φ ∘ₗ (Az χ z) = 0 := b.ext fun i => by rw [hb i, LinearMap.comp_apply, h2 _ (hacy.1 i), LinearMap.zero_apply]
  intro x hx
  have h4 := hφ x hx
  have h5 := LinearMap.congr_fun h3 (Rz χ z (dd χ x))
  rw [LinearMap.comp_apply, Az_Rz cs χ hz hz1, LinearMap.zero_apply] at h5
  (try simp only at h4)
  rw [h5] at h4
  exact (mul_eq_zero.1 h4).resolve_left (zpow_ne_zero _ hz)

theorem msh_sub (e e' : ℤ × B → ℝ) (x : ℤ × B) : msh M z (fun x => e x - e' x) x = msh M z e x - msh M z e' x := by
  unfold msh; simp only [mul_sub, Finset.sum_sub_distrib]; ring

theorem msh_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (e : ι → ℤ × B → ℝ) (x : ℤ × B) : msh M z (fun x => ∑ i ∈ s, c i * e i x) x = ∑ i ∈ s, c i * msh M z (e i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [msh]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ← ih]
    unfold msh
    simp only [Finset.sum_insert hi, mul_add, Finset.sum_add_distrib]
    rw [show ∑ j, Gm M x.2 j * (c i * e i (x.1 + 1, j)) = c i * ∑ j, Gm M x.2 j * e i (x.1 + 1, j) by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
    ring

include hM hω hz hz1 in
theorem msh_ext {e e' : ℤ × B → ℝ} (he : LabFun χ e) (he' : LabFun χ e') (h : ∀ x, Pl χ x → msh M z e x = msh M z e' x) : ∀ x, Pl χ x → e x = e' x := fun x hx =>
  sub_eq_zero.1 (msh_inj cs χ hM hω hz hz1 (e := fun x => e x - e' x) (fun b hb x y hx hy => by simp only; rw [he b hb x y hx hy, he' b hb x y hx hy])
    (fun x hx => by rw [msh_sub, h x hx, sub_self]) x hx)

include hM hω hz hz1 in
/-- the inverse of the mesh matrix is unique -/
theorem green_unique {g : ℤ × B → ℤ × B → ℝ} (hg : IsGreen χ z g) : ∀ x y, Pl χ x → Pl χ y → g x y = gr cs χ ω z x y := fun x y hx hy => by
  have hg' := gr_green cs χ hM hω hz hz1
  exact msh_ext cs χ hM hω hz hz1 (hg.1 y hy) (hg'.1 y hy) (fun x hx => by rw [hg.2.2 x y hx hy, hg'.2.2 x y hx hy]) x hx

include hz hz1 in
/-- (9), first range -/
theorem gr9 {x y : ℤ × B} (hy : Pl χ y) (h0 : 0 ≤ y.1 - x.1) (h1 : y.1 - x.1 ≤ LL - 1) :
    gr cs χ ω z x y = -(z ^ (LL - 1 + x.1 - y.1)) * ip M (Rz χ z (dd χ x)) (ll χ ω y) := by
  rw [gr_eq cs χ (n := 1) (by linarith) (by linarith), FANPLACE.ll_2, dk_one, map_neg, FANPLACE.ip_neg]
  have h2 : Rz χ z (ρ (FANPLACE.gam χ) (dd χ x)) = ρ (FANPLACE.gam χ) (Rz χ z (dd χ x)) := by
    have := Rz_dk cs χ hz hz1 1 (dd χ x)
    rw [dk_one, dk_one, map_neg] at this; exact neg_injective this
  rw [h2, FANPLACE.ip_rep, show x.1 + 1 * LL - y.1 - 1 = LL - 1 + x.1 - y.1 by ring]; ring

include hz hz1 in
/-- (9), for a pair with `<d_x, l_(y^+)> = 0` -/
theorem gr9' {x y : ℤ × B} (h0 : 1 ≤ x.1 - y.1) (h1 : x.1 - y.1 ≤ LL) (h : ip M (dd χ x) (ll χ ω (y.1 + 2, y.2)) = 0) :
    gr cs χ ω z x y = -(z ^ (LL - 1 + x.1 - y.1)) * ip M (Rz χ z (dd χ x)) (ll χ ω y) := by
  rw [gr_eq cs χ (n := 0) (by linarith) (by linarith), dk_zero, Rz_eq cs χ hz hz1, FANPLACE.ip_sub, FANPLACE.ip_smul, h]
  have e : z ^ (LL - 1 + x.1 - y.1) = z ^ LL * z ^ (x.1 + 0 * LL - y.1 - 1) := by rw [← zpow_add₀ hz]; congr 1; ring
  rw [← Rz_eq cs χ hz hz1, FANPLACE.ll_2, FANPLACE.ip_rep, e]; ring

include hM hω hz hz1 in
/-- (9) for two labels of one cluster in one window -/
theorem gr_cl {a : B → B →₀ ℝ} (ha : Lists χ a) {i j : B} {x y : ℤ × B} (hx : At χ (a i) x) (hy : At χ (a j) y) (h1 : x.1 < y.1 + LL) (h2 : y.1 < x.1 + LL) :
    gr cs χ ω z x y = -(z ^ (LL - 1 + x.1 - y.1)) * ip M (Rz χ z (dd χ x)) (ll χ ω y) := by
  rcases le_or_gt x.1 y.1 with h | h
  · exact gr9 cs χ hz hz1 hy.1 (by linarith) (by linarith)
  · refine gr9' cs χ hz hz1 (by linarith) (by linarith) ?_
    rw [FANPLACE.n4b cs χ hM hω hx.1 hy.1, comp cs χ hM hω ha hy hx h.le h1 (fun e => by rw [e] at h; exact lt_irrefl _ h), neg_zero]

include hM hω in
/-- the weight vectors have the same expansion as the roots -/
theorem ll_exp {y : ℤ × B} (hy : Pl χ y) {x : B → ℤ × B} (hx : ∀ i, Pl χ (x i)) {c : B → ℝ} (h : dd χ y = ∑ i, c i • dd χ (x i)) : ll χ ω y = ∑ i, c i • ll χ ω (x i) := by
  have e : ∀ {x : ℤ × B}, Pl χ x → ll χ ω x = ρ (χ.prod false) (SGINST.Xl cs χ (ρ (χ.prod false) (dd χ x))) := fun {x} hx => by
    rw [FANPLACE.ll_xv cs χ hω hx, FANPLACE.dd_rt, FANPLACE.c0c0]; rfl
  rw [e hy, h, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, map_smul, ← e (hx i)]
end Uni

section ThmB
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)
variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {z : ℝ} (hz : z ≠ 0) (hz1 : z ^ 2 ≠ 1)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "LL" => ((χ.order : ℤ) + 2)

include hM in
/-- the window expansion of the root of a lift, in places -/
theorem win_exp {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a a' G) (j : B) :
    ∃ (y : ℤ × B) (x : B → ℤ × B), At χ (a' j) y ∧ (∀ i, At χ (a i) (x i) ∧ y.1 - χ.order ≤ (x i).1 ∧ (x i).1 ≤ y.1 + 1 ∧ Eab χ a a' i j = y.1 + 1 - (x i).1) ∧ dd χ y = ∑ i, G i j • dd χ (x i) := by
  obtain ⟨y, h1, h2, h3⟩ := MOPOLY.at_exists cs χ hM (FANCHAR.mem_ap cs χ ha' j) 0
  choose x x1 x2 x3 using fun i => MOPOLY.at_exists cs χ hM (FANCHAR.mem_ap cs χ ha i) (num χ (a i) (a' j))
  refine ⟨y, x, ⟨h1, 0, h2, h3⟩, fun i => ⟨⟨x1 i, _, x2 i, x3 i⟩, ?_⟩, ?_⟩
  · have := FANTWO.numwin cs χ hM ha ha' i j 0
    rw [zero_add] at this
    rw [x2, h2]
    refine ⟨this.1, this.2, ?_⟩
    unfold Eab time; ring
  · rw [h3, MOPOLY.lft0 cs χ, hG j, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, x3]

include hM hω hz hz1 in
/-- (6) without the inverse: `g_CC G(1/z) = z⁻¹ g_CD` -/
theorem thmB {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a a' G) {x y : B → ℤ × B} (hx : ∀ i, At χ (a i) (x i)) (hy : ∀ j, At χ (a' j) (y j)) :
    (Matrix.of fun i j => gr cs χ ω z (x i) (x j) : Matrix B B ℝ) * Gz G (Eab χ a a') z⁻¹ = z⁻¹ • (Matrix.of fun i j => gr cs χ ω z (x i) (y j) : Matrix B B ℝ) := by
  have hh := MOPOLY.ord_nonneg cs χ hM
  have g1 : ∀ {b b' : B →₀ ℝ}, b ∈ aPos cs → b' ∈ aPos cs → ∀ {x x' y y'}, At χ b x → At χ b x' → At χ b' y → At χ b' y' → gr cs χ ω z x y = gr cs χ ω z x' y' :=
    fun {b b'} hb hb' {x x' y y'} h1 h2 h3 h4 => (gr_lab1 cs χ y _ hb x x' h1 h2).trans (gr_lab2 cs χ hM hω hz hz1 x' _ hb' y y' h3 h4)
  ext c j
  obtain ⟨y', x', h1, h2, h3⟩ := win_exp cs χ hM ha ha' hG j
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, g1 (FANCHAR.mem_ap cs χ ha c) (FANCHAR.mem_ap cs χ ha' j) (hx c) (h2 c).1 (hy j) h1]
  have h4 : gr cs χ ω z (x' c) y' = -(z ^ (LL - 1 + (x' c).1 - y'.1)) * ip M (Rz χ z (dd χ (x' c))) (ll χ ω y') := by
    obtain ⟨-, r1, r2, -⟩ := h2 c
    rcases le_or_gt (x' c).1 y'.1 with h | h
    · exact gr9 cs χ hz hz1 h1.1 (by linarith) (by linarith)
    · exact gr9' cs χ hz hz1 (by linarith) (by linarith) (FANPLACE.n3 cs χ hM hω (h2 c).1.1 (FANPLACE.pl_2 cs χ h1.1) (Or.inl (by simp only; omega)))
  have h5 : ∀ i, (Matrix.of fun i j => gr cs χ ω z (x i) (x j) : Matrix B B ℝ) c i * Gz G (Eab χ a a') z⁻¹ i j = -(z ^ (LL - 2 + (x' c).1 - y'.1)) * (G i j * ip M (Rz χ z (dd χ (x' c))) (ll χ ω (x' i))) := fun i => by
    obtain ⟨hi, r1, r2, r3⟩ := h2 i
    obtain ⟨hc, s1, s2, -⟩ := h2 c
    rw [Matrix.of_apply, g1 (FANCHAR.mem_ap cs χ ha c) (FANCHAR.mem_ap cs χ ha i) (hx c) hc (hx i) hi, gr_cl cs χ hM hω hz hz1 ha hc hi (by linarith) (by linarith)]
    simp only [Gz, Matrix.of_apply]
    rw [r3, inv_zpow']
    have : z ^ (LL - 1 + (x' c).1 - (x' i).1) * z ^ (-(y'.1 + 1 - (x' i).1)) = z ^ (LL - 2 + (x' c).1 - y'.1) := by rw [← zpow_add₀ hz]; congr 1; ring
    linear_combination -(ip M (Rz χ z (dd χ (x' c))) (ll χ ω (x' i)) * G i j) * this
  rw [Finset.sum_congr rfl fun i _ => h5 i, ← Finset.mul_sum, h4, ll_exp cs χ hM hω h1.1 (fun i => (h2 i).1.1) h3]
  have h6 : ip M (Rz χ z (dd χ (x' c))) (∑ i, G i j • ll χ ω (x' i)) = ∑ i, G i j * ip M (Rz χ z (dd χ (x' c))) (ll χ ω (x' i)) := by
    rw [FANPLACE.ip_symm, FANPLACE.ip_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [FANPLACE.ip_smul, FANPLACE.ip_symm]
  rw [h6]
  have : z ^ (LL - 1 + (x' c).1 - y'.1) * z⁻¹ = z ^ (LL - 2 + (x' c).1 - y'.1) := by rw [← zpow_neg_one, ← zpow_add₀ hz]; congr 1; ring
  linear_combination (∑ i, G i j * ip M (Rz χ z (dd χ (x' c))) (ll χ ω (x' i))) * this
end ThmB
end PartE
end MOALLPAIRS

/-! ### part F -/
namespace MOALLPAIRS
section PartF
open F1 F16 F74 FANCHAR Polynomial
open HXT41 (levIdx)
open FANPLACE (Pl dd ll ip Gm Fam)
open MOPOLY (At MoPoly Labels sl IsAcy)

section Dets
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)
variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {z : ℝ} (hz : z ≠ 0) (hz1 : z ^ 2 ≠ 1)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "LL" => ((χ.order : ℤ) + 2)

/-- the places `x i` are lifts of the labels `a i` in one window of `L` consecutive times -/
def InWin (a : B → B →₀ ℝ) (x : B → ℤ × B) : Prop := (∀ i, At χ (a i) (x i)) ∧ ∀ i j, (x i).1 < (x j).1 + LL

include hM in
theorem inwin_ex {a : B → B →₀ ℝ} (ha : Lists χ a) : ∃ x, InWin cs χ a x := by
  obtain ⟨x, hx⟩ := win cs χ hM ha 0
  exact ⟨x, fun i => (hx i).1, fun i j => by have := (hx i).2; have := (hx j).2; linarith⟩

include hM in
/-- the roots of the lifts in a window are a basis -/
theorem cl_basis {a : B → B →₀ ℝ} (ha : Lists χ a) {x : B → ℤ × B} (hx : InWin cs χ a x) : ∃ b : Module.Basis B ℝ (B →₀ ℝ), ∀ i, b i = dd χ (x i) := by
  have : Nonempty B := hM.1
  choose m hm hd using fun i => (hx.1 i).2
  obtain ⟨i0, -, h0⟩ := Finset.exists_min_image Finset.univ (fun i => (x i).1) ⟨Classical.arbitrary B, Finset.mem_univ _⟩
  have hli := FTCUT.win_lin cs χ hM ha (x i0).1 m fun i => by
    rw [← hm i]; exact ⟨h0 i (Finset.mem_univ i), hx.2 i i0⟩
  have hli2 : LinearIndependent ℝ fun i => dd χ (x i) := by
    have h3 := hli.map' (ρ (χ.prod false)) (LinearMap.ker_eq_bot.2 fun u v h => MOPOLY.c0_inj cs χ h)
    have e : (fun i => dd χ (x i)) = ρ (χ.prod false) ∘ fun i => lft χ (m i) (a i) := funext fun i => hd i
    rw [e]; exact h3
  let b := basisOfLinearIndependentOfCardEqFinrank hli2 (by rw [Module.finrank_finsupp_self])
  exact ⟨b, fun i => by simp [b]⟩

include hM hω in
/-- the matrix `<d_a, l_c>` of the lifts of a cluster in a window is unitriangular in the order of the times -/
theorem det_X0 {a : B → B →₀ ℝ} (ha : Lists χ a) {x : B → ℤ × B} (hx : InWin cs χ a x) : (Matrix.of fun i j => ip M (dd χ (x i)) (ll χ ω (x j)) : Matrix B B ℝ).det = 1 := by
  have h := MOPOLY.det_uni (N := (Matrix.of fun i j => ip M (dd χ (x i)) (ll χ ω (x j)) : Matrix B B ℝ) - 1) (t := fun i => (x i).1) fun i j hne => by
    by_contra hlt
    apply hne
    rw [Matrix.sub_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; rw [FANPLACE.n1e cs χ hM hω (hx.1 i).1 (hx.1 i).1 rfl, if_pos rfl, Matrix.one_apply_eq, sub_self]
    · rw [comp cs χ hM hω ha (hx.1 i) (hx.1 j) (not_lt.1 hlt) (hx.2 j i) (win_inj cs χ hM ha hij (hx.1 i) (hx.1 j)), Matrix.one_apply_ne hij, sub_zero]
  rwa [add_sub_cancel] at h

include hz hz1 in
theorem det_R : LinearMap.det (Rz χ z) * Qz cs χ z = 1 := by
  have := congrArg LinearMap.det (Ring.inverse_mul_cancel _ (Az_unit cs χ hz hz1))
  rwa [map_mul, map_one] at this

include hM hω hz hz1 in
/-- `det (<R d_a, l_c>) = 1 / Q(z^L)` -/
theorem det_X {a : B → B →₀ ℝ} (ha : Lists χ a) {x : B → ℤ × B} (hx : InWin cs χ a x) :
    (Matrix.of fun i j => ip M (Rz χ z (dd χ (x i))) (ll χ ω (x j)) : Matrix B B ℝ).det * Qz cs χ z = 1 := by
  obtain ⟨b, hb⟩ := cl_basis cs χ hM ha hx
  have e : (Matrix.of fun i j => ip M (Rz χ z (dd χ (x i))) (ll χ ω (x j)) : Matrix B B ℝ) = (LinearMap.toMatrix b b (Rz χ z)).transpose * Matrix.of fun i j => ip M (dd χ (x i)) (ll χ ω (x j)) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.of_apply]
    conv_lhs => rw [← hb i, ← b.sum_repr (Rz χ z (b i)), FANPLACE.ip_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [FANPLACE.ip_smul, Matrix.transpose_apply, LinearMap.toMatrix_apply, Matrix.of_apply, hb l]
  rw [e, Matrix.det_mul, det_X0 cs χ hM hω ha hx, mul_one, Matrix.det_transpose, LinearMap.det_toMatrix, det_R cs χ hz hz1]

/-- the determinant after a scaling of rows and columns by the times -/
theorem det_scale (hz : z ≠ 0) (c : ℝ) (t : B → ℤ) (X : Matrix B B ℝ) : (Matrix.of fun i j => c * z ^ (t i - t j) * X i j : Matrix B B ℝ).det = c ^ Fintype.card B * X.det := by
  have e : (Matrix.of fun i j => c * z ^ (t i - t j) * X i j : Matrix B B ℝ) = c • (Matrix.diagonal (fun i => z ^ t i) * X * Matrix.diagonal (fun i => z ^ (-t i))) := by
    ext i j
    rw [Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, sub_eq_add_neg, zpow_add₀ hz, smul_eq_mul]; ring
  rw [e, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, mul_right_comm, ← Finset.prod_mul_distrib,
    Finset.prod_eq_one fun i _ => by rw [← zpow_add₀ hz, add_neg_cancel, zpow_zero], one_mul]

include hM hω hz hz1 in
/-- independence of the lifts -/
theorem gr_lift {b b' : B →₀ ℝ} (hb : b ∈ aPos cs) (hb' : b' ∈ aPos cs) {x x' y y' : ℤ × B} (h1 : At χ b x) (h2 : At χ b x') (h3 : At χ b' y) (h4 : At χ b' y') : gr cs χ ω z x y = gr cs χ ω z x' y' :=
  (gr_lab1 cs χ y _ hb x x' h1 h2).trans (gr_lab2 cs χ hM hω hz hz1 x' _ hb' y y' h3 h4)

include hM hω hz hz1 in
/-- (13): `det g_CC = (-1)^n z^(n(L-1)) / Q(z^L)` -/
theorem det13 {a : B → B →₀ ℝ} (ha : Lists χ a) {x : B → ℤ × B} (hx : ∀ i, At χ (a i) (x i)) :
    (Matrix.of fun i j => gr cs χ ω z (x i) (x j) : Matrix B B ℝ).det * Qz cs χ z = (-(z ^ (LL - 1))) ^ Fintype.card B := by
  obtain ⟨x', hx'⟩ := inwin_ex cs χ hM ha
  have hm := FANCHAR.mem_ap cs χ ha
  have e : (Matrix.of fun i j => gr cs χ ω z (x i) (x j) : Matrix B B ℝ) = Matrix.of fun i j => -(z ^ (LL - 1)) * z ^ ((x' i).1 - (x' j).1) * (Matrix.of fun i j => ip M (Rz χ z (dd χ (x' i))) (ll χ ω (x' j)) : Matrix B B ℝ) i j := by
    ext i j
    rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, gr_lift cs χ hM hω hz hz1 (hm i) (hm j) (hx i) (hx'.1 i) (hx j) (hx'.1 j),
      gr_cl cs χ hM hω hz hz1 ha (hx'.1 i) (hx'.1 j) (hx'.2 i j) (hx'.2 j i), add_sub_assoc, zpow_add₀ hz]; ring
  rw [e, det_scale hz, mul_assoc, det_X cs χ hM hω hz hz1 ha hx', mul_one]

include hM hω hz hz1 in
/-- the entries of `g_(C,kC)` in one window -/
theorem gr_ck {a : B → B →₀ ℝ} (ha : Lists χ a) {x : B → ℤ × B} (hx : InWin cs χ a x) (i j : B) :
    gr cs χ ω z (x i) ((x j).1 - 2, (x j).2) = z * z ^ ((x i).1 - (x j).1) * ip M (Rz χ z (dd χ (x i))) (ll χ ω (x j)) := by
  have e0 : (((x j).1 - 2, (x j).2).1 + 2, ((x j).1 - 2, (x j).2).2) = x j := by simp
  have r1 := hx.2 i j
  have r2 := hx.2 j i
  have hRg : ∀ v, Rz χ z (ρ (FANPLACE.gam χ) v) = ρ (FANPLACE.gam χ) (Rz χ z v) := fun v => by
    have := Rz_dk cs χ hz hz1 1 v
    rw [dk_one, dk_one, map_neg] at this; exact neg_injective this
  have ez : z * z ^ ((x i).1 - (x j).1) = z ^ ((x i).1 - (x j).1 + 1) := (zpow_add_one₀ hz _ ▸ mul_comm _ _)
  rw [ez]
  rcases lt_or_ge ((x i).1 - (x j).1) (-1) with h | h
  · rw [gr_eq cs χ (n := 1) (by simp only; linarith) (by simp only; linarith), e0, dk_one, map_neg, FANPLACE.ip_neg, hRg]
    have h1 := comp cs χ hM hω ha (hx.1 i) (hx.1 j) (by linarith) r2 (fun e => by rw [e] at h; linarith)
    have h2 := congrArg (fun v => ip M v (ll χ ω (x j))) (Rz_eq cs χ hz hz1 (dd χ (x i)))
    simp only [FANPLACE.ip_sub, FANPLACE.ip_smul] at h2
    rw [h1] at h2
    have e1 : z ^ ((x i).1 + 1 * LL - ((x j).1 - 2) - 1) = z ^ ((x i).1 - (x j).1 + 1) * z ^ LL := by rw [← zpow_add₀ hz]; congr 1; ring
    simp only
    rw [e1, h2]; ring
  · rcases le_or_gt ((x i).1 - (x j).1) (LL - 2) with h' | h'
    · rw [gr_eq cs χ (n := 0) (by simp only; linarith) (by simp only; linarith), e0, dk_zero]
      congr 2; simp only; ring
    · obtain ⟨w, w1, w2, w3⟩ := ex_dk cs χ hM (hx.1 i).1 (-1)
      have h3 : (x i).1 - (x j).1 = LL - 1 := by omega
      rw [gr_eq cs χ (n := -1) (by simp only; linarith) (by simp only; linarith), e0, ← w3]
      have h4 : dd χ (x i) = -ρ (FANPLACE.gam χ) (dd χ w) := by rw [← dk_one, w3, ← dk_add]; norm_num; rw [dk_zero]
      have h5 := congrArg (fun v => ip M v (ll χ ω (x j))) (Rz_eq cs χ hz hz1 (dd χ w))
      simp only [FANPLACE.ip_sub, FANPLACE.ip_smul] at h5
      rw [FANPLACE.n3 cs χ hM hω w1 (hx.1 j).1 (Or.inl (by rw [w2]; linarith)), ← hRg, show ρ (FANPLACE.gam χ) (dd χ w) = -dd χ (x i) by rw [h4, neg_neg], map_neg, FANPLACE.ip_neg] at h5
      simp only
      rw [h5, show (x i).1 + -1 * LL - ((x j).1 - 2) - 1 = 0 by linarith, h3, zpow_zero, sub_add_cancel]; ring

include hM hω hz hz1 in
/-- `det g_(C,kC) = z^n / Q(z^L)` -/
theorem det_ck {a : B → B →₀ ℝ} (ha : Lists χ a) {x : B → ℤ × B} (hx : ∀ i, At χ (a i) (x i)) :
    (Matrix.of fun i j => gr cs χ ω z (x i) ((x j).1 - 2, (x j).2) : Matrix B B ℝ).det * Qz cs χ z = z ^ Fintype.card B := by
  obtain ⟨x', hx'⟩ := inwin_ex cs χ hM ha
  obtain ⟨k, hk, hkL⟩ := k_exists cs χ hM hω ha
  have hm := FANCHAR.mem_ap cs χ ha
  have hkx : ∀ {x : ℤ × B} {j}, At χ (a j) x → At χ (k j) (x.1 - 2, x.2) := fun {x j} h => ((hk j).2 _ (pl_m2 cs χ h.1)).2 (by simpa using h)
  have e : (Matrix.of fun i j => gr cs χ ω z (x i) ((x j).1 - 2, (x j).2) : Matrix B B ℝ) = Matrix.of fun i j => z * z ^ ((x' i).1 - (x' j).1) * (Matrix.of fun i j => ip M (Rz χ z (dd χ (x' i))) (ll χ ω (x' j)) : Matrix B B ℝ) i j := by
    ext i j
    rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, gr_lift cs χ hM hω hz hz1 (hm i) (hk j).1 (hx i) (hx'.1 i) (hkx (hx j)) (hkx (hx'.1 j)), gr_ck cs χ hM hω hz hz1 ha hx']
  rw [e, det_scale hz, mul_assoc, det_X cs χ hM hω hz hz1 ha hx', mul_one]
end Dets
end PartF
end MOALLPAIRS

/-! ### part G -/
namespace MOALLPAIRS
section PartG
open F1 F16 F74 FANCHAR Polynomial
open HXT41 (levIdx)
open FANPLACE (Pl dd ll ip Gm Fam)
open MOPOLY (At MoPoly Labels sl IsAcy)

section ThmA
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)
variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {z : ℝ} (hz : z ≠ 0) (hz1 : z ^ 2 ≠ 1)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "LL" => ((χ.order : ℤ) + 2)

theorem win_eq {b : B →₀ ℝ} {x y : ℤ × B} (hx : At χ b x) (hy : At χ b y) (h1 : x.1 < y.1 + LL) (h2 : y.1 < x.1 + LL) : x = y := by
  obtain ⟨n, e1, e2⟩ := at_two cs χ hx hy
  have hL := MOPOLY.Lpos cs χ
  have h0 : n = 0 := by
    have u1 : -1 < n := by
      by_contra hc
      have := mul_le_mul_of_nonneg_right (show n ≤ -1 by omega) hL.le
      linarith
    have u2 : n < 1 := by
      by_contra hc
      have := mul_le_mul_of_nonneg_right (show 1 ≤ n by omega) hL.le
      linarith
    omega
  subst h0
  rw [dk_zero] at e2
  exact MOPOLY.place_ext cs χ (by rw [e1]; ring) e2.symm

theorem inwin_of {a : B → B →₀ ℝ} {s : ℤ} {y : B → ℤ × B} (h : ∀ i, At χ (a i) (y i) ∧ s ≤ (y i).1 ∧ (y i).1 < s + LL) : InWin cs χ a y :=
  ⟨fun i => (h i).1, fun i j => by have := (h i).2; have := (h j).2; linarith⟩

include hM in
theorem co_ex {a : B → B →₀ ℝ} (ha : Lists χ a) {y : B → ℤ × B} (hy : InWin cs χ a y) (v : B →₀ ℝ) : ∃ c : B → ℝ, v = ∑ i, c i • dd χ (y i) := by
  obtain ⟨b, hb⟩ := cl_basis cs χ hM ha hy
  exact ⟨fun i => b.repr v i, by simp_rw [← hb]; exact (b.sum_repr v).symm⟩

include hM in
theorem co_uni {a : B → B →₀ ℝ} (ha : Lists χ a) {y : B → ℤ × B} (hy : InWin cs χ a y) {c c' : B → ℝ} (h : ∑ i, c i • dd χ (y i) = ∑ i, c' i • dd χ (y i)) : c = c' := by
  obtain ⟨b, hb⟩ := cl_basis cs χ hM ha hy
  simp_rw [← hb] at h
  have := congrArg b.repr h
  funext i
  have h1 := DFunLike.congr_fun this i
  simpa [Finsupp.single_apply] using h1

include hM in
theorem e_exists {a : B → B →₀ ℝ} (ha : Lists χ a) (z : ℝ) : ∃ e, IsE χ a z e := by
  classical
  choose Y hY using fun x : ℤ × B => win cs χ hM ha (x.1 - χ.order)
  have hW : ∀ x, InWin cs χ a (Y x) := fun x => inwin_of cs χ (hY x)
  choose c hc using fun x : ℤ × B => co_ex cs χ hM ha (hW x) (dd χ x)
  refine ⟨fun i x => z ^ (x.1 + 1 - (Y x i).1) * c x i, fun x _ y hy c' hc' i => ?_⟩
  have e : y = Y x := funext fun i => win_eq cs χ (hy i).1 (hY x i).1 (by have := (hy i).2; have := (hY x i).2; linarith) (by have := (hy i).2; have := (hY x i).2; linarith)
  subst e
  simp only
  rw [co_uni cs χ hM ha (hW x) ((hc x).symm.trans hc')]

/-- the coefficient at the last time -/
theorem co_last (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) {a : B → B →₀ ℝ} (ha : Lists χ a) {y : B → ℤ × B} (hy : InWin cs χ a y) {c : B → ℝ} {x : ℤ × B} (hx : Pl χ x) (h : dd χ x = ∑ i, c i • dd χ (y i)) {i : B} (h1 : (y i).1 = x.1 + 1)
    (h2 : ∀ l, (y l).1 ≤ x.1 + 1) : c i = 0 := by
  have h3 := congrArg (fun v => ip M v (ll χ ω (y i))) h
  simp only [FANPLACE.ip_sum, FANPLACE.ip_smul] at h3
  rw [FANPLACE.n3 cs χ hM hω hx (hy.1 i).1 (Or.inl (by rw [h1]; ring)), Finset.sum_eq_single i, FANPLACE.n1e cs χ hM hω (hy.1 i).1 (hy.1 i).1 rfl, if_pos rfl, mul_one] at h3
  · exact h3.symm
  · intro l _ hl
    rw [comp cs χ hM hω ha (hy.1 l) (hy.1 i) (by rw [h1]; exact h2 l) (hy.2 i l) (win_inj cs χ hM ha hl (hy.1 l) (hy.1 i)), mul_zero]
  · intro hn; exact absurd (Finset.mem_univ i) hn

/-- the coefficient at the first time -/
theorem co_first (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) {a : B → B →₀ ℝ} (ha : Lists χ a) {y : B → ℤ × B} (hy : InWin cs χ a y) {c : B → ℝ} {x : ℤ × B} (hx : Pl χ x) (h : dd χ x = ∑ i, c i • dd χ (y i)) {i : B} (h1 : (y i).1 = x.1 - χ.order)
    (h2 : ∀ l, x.1 - χ.order ≤ (y l).1) (h0 : ¬ At χ (a i) (x.1 + 2, x.2)) : c i = 0 := by
  obtain ⟨st, hst⟩ := FANPLACE.ex_st cs
  have h3 := congrArg (fun v => ip M v (ll χ ω ((y i).1 + 2, (y i).2))) h
  simp only [FANPLACE.ip_sum, FANPLACE.ip_smul] at h3
  rw [Finset.sum_eq_single i, FANPLACE.n4b cs χ hM hω (hy.1 i).1 (hy.1 i).1, FANPLACE.n1e cs χ hM hω (hy.1 i).1 (hy.1 i).1 rfl, if_pos rfl, FANPLACE.n4b cs χ hM hω hx (hy.1 i).1] at h3
  · have hp : Pl χ (x.1 - χ.order, st x.2) := FANPLACE.pl_hb cs χ hM hst (t := x.1) (i := x.2) hx
    have e1 : ll χ ω x = -ll χ ω (x.1 - χ.order, st x.2) := FANPLACE.ll_back cs χ hM hω hst x
    rw [e1, FANPLACE.ip_neg', FANPLACE.n1e cs χ hM hω (hy.1 i).1 hp h1, if_neg] at h3
    · linarith
    · intro e
      apply h0
      have h4 := (MOPOLY.at_sh cs χ hM hst (b := a i) hp).1 (e ▸ hy.1 i)
      have e2 : ((x.1 - (χ.order : ℤ), st x.2).1 + LL, st (x.1 - (χ.order : ℤ), st x.2).2) = (x.1 + 2, x.2) := by
        simp only; rw [FANPLACE.st_inv cs hst x.2]; congr 1; ring
      rwa [e2] at h4
  · intro l _ hl
    rw [FANPLACE.n4b cs χ hM hω (hy.1 l).1 (hy.1 i).1, comp cs χ hM hω ha (hy.1 i) (hy.1 l) (by rw [h1]; exact h2 l) (hy.2 l i) (win_inj cs χ hM ha (Ne.symm hl) (hy.1 i) (hy.1 l)), neg_zero, mul_zero]
  · intro hn; exact absurd (Finset.mem_univ i) hn

/-- the coefficients do not change when the window moves by one time and the coefficient that leaves is zero -/
theorem co_move {a : B → B →₀ ℝ} {y w : B → ℤ × B} {c : B → ℝ} (h : ∀ i, c i ≠ 0 → y i = w i) : ∑ i, c i • dd χ (y i) = ∑ i, c i • dd χ (w i) :=
  Finset.sum_congr rfl fun i _ => by
    by_cases h0 : c i = 0
    · rw [h0, zero_smul, zero_smul]
    · rw [h i h0]

include hM in
theorem e_lab {a : B → B →₀ ℝ} (ha : Lists χ a) {e : B → ℤ × B → ℝ} (he : IsE χ a z e) (i : B) : LabFun χ (e i) := by
  intro b _ x x' hx hx'
  obtain ⟨p, p1, p2⟩ := at_two cs χ hx hx'
  obtain ⟨y, hy⟩ := win cs χ hM ha (x.1 - χ.order)
  obtain ⟨y', hy'⟩ := win cs χ hM ha (x'.1 - χ.order)
  obtain ⟨c, hc⟩ := co_ex cs χ hM ha (inwin_of cs χ hy) (dd χ x)
  have hs : ∀ i, (y' i).1 = (y i).1 + p * LL ∧ dd χ (y' i) = dk cs χ p (dd χ (y i)) := fun i => by
    obtain ⟨w, w1, w2, w3⟩ := ex_dk cs χ hM (hy i).1.1 p
    have : y' i = w := win_eq cs χ (hy' i).1 (at_dk cs χ (hy i).1 w1 w2 w3) (by have := (hy i).2; have := (hy' i).2; linarith) (by have := (hy i).2; have := (hy' i).2; linarith)
    rw [this]; exact ⟨w2, w3⟩
  have hc' : dd χ x' = ∑ i, c i • dd χ (y' i) := by
    rw [p2, hc, map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, (hs i).2]
  rw [he x hx.1 y (fun i => ⟨(hy i).1, (hy i).2.1, by have := (hy i).2.2; linarith⟩) c hc i,
    he x' hx'.1 y' (fun i => ⟨(hy' i).1, (hy' i).2.1, by have := (hy' i).2.2; linarith⟩) c hc' i, p1, (hs i).1]
  congr 2; ring

include hM in
theorem e_cl {a : B → B →₀ ℝ} (ha : Lists χ a) {e : B → ℤ × B → ℝ} (he : IsE χ a z e) {i j : B} {x : ℤ × B} (hx : At χ (a j) x) : e i x = if i = j then z else 0 := by
  obtain ⟨y, hy⟩ := win cs χ hM ha (x.1 - χ.order)
  have hyj : y j = x := win_eq cs χ (hy j).1 hx (by have := (hy j).2; linarith) (by have := (hy j).2; linarith)
  rw [he x hx.1 y (fun i => ⟨(hy i).1, (hy i).2.1, by have := (hy i).2.2; linarith⟩) (fun i => if i = j then 1 else 0) (by simp [hyj]) i]
  split_ifs with h
  · subst h; rw [hyj, mul_one, show x.1 + 1 - x.1 = 1 by ring, zpow_one]
  · rw [mul_zero]

include hM hω hz in
/-- the mesh equation with its sources -/
theorem thmA {a : B → B →₀ ℝ} (ha : Lists χ a) {e : B → ℤ × B → ℝ} (he : IsE χ a z e) {x : ℤ × B} (hx : Pl χ x) (i : B) :
    ((∀ j, ¬ At χ (a j) (x.1 + 2, x.2)) → msh M z (e i) x = 0) ∧
    ∀ j, At χ (a j) (x.1 + 2, x.2) → ∀ w : B → ℤ × B, (∀ l, At χ (a l) (w l) ∧ x.1 + 1 - χ.order ≤ (w l).1 ∧ (w l).1 ≤ x.1 + 2) →
      ∀ q : B → ℝ, dd χ (x.1 + 2, x.2) + dd χ x = ∑ l, q l • dd χ (w l) →
        q j = 0 ∧ msh M z (e i) x = (if i = j then 1 - z ^ LL else 0) - z ^ (x.1 + 2 - (w i).1) * q i := by
  have hxp := FANPLACE.pl_2 cs χ hx
  obtain ⟨w, hw⟩ := win cs χ hM ha (x.1 + 1 - χ.order)
  have hwW := inwin_of cs χ hw
  obtain ⟨y, hy⟩ := win cs χ hM ha (x.1 - χ.order)
  have hyW := inwin_of cs χ hy
  obtain ⟨y', hy'⟩ := win cs χ hM ha (x.1 + 2 - χ.order)
  have hyW' := inwin_of cs χ hy'
  obtain ⟨c, hc⟩ := co_ex cs χ hM ha hyW (dd χ x)
  obtain ⟨c', hc'⟩ := co_ex cs χ hM ha hyW' (dd χ (x.1 + 2, x.2))
  -- `x^+` in the window of `w`
  have hm' : ∀ l, c' l ≠ 0 → y' l = w l := fun l hl => by
    have h1 : (y' l).1 ≠ x.1 + 3 := fun h => hl (co_last cs χ hM hω ha hyW' hxp hc' (by rw [h]; ring) fun l => by have := (hy' l).2.2; simp only; linarith)
    have h2 := (hy' l).2; have h3 := (hw l).2
    exact win_eq cs χ (hy' l).1 (hw l).1 (by omega) (by omega)
  have hc'' : dd χ (x.1 + 2, x.2) = ∑ l, c' l • dd χ (w l) := hc'.trans (co_move cs χ (a := a) hm')
  have ep : e i (x.1 + 2, x.2) = z ^ (x.1 + 3 - (w i).1) * c' i := by
    rw [he _ hxp y' (fun l => ⟨(hy' l).1, (hy' l).2.1, by have := (hy' l).2.2; simp only; linarith⟩) c' hc' i]
    by_cases h0 : c' i = 0
    · rw [h0, mul_zero, mul_zero]
    · rw [hm' i h0]; congr 2; ring
  -- the middle term
  obtain ⟨u, hu⟩ := co_ex cs χ hM ha hwW (dd χ (x.1 + 2, x.2) + dd χ x)
  have hmid : ∑ j, Gm M x.2 j * e i (x.1 + 1, j) = z ^ (x.1 + 2 - (w i).1) * u i := by
    choose r hr using fun j : B => co_ex cs χ hM ha hwW (dd χ (x.1 + 1, j))
    have h1 : ∀ j, Gm M x.2 j * e i (x.1 + 1, j) = z ^ (x.1 + 2 - (w i).1) * (Gm M x.2 j * r j i) := fun j => by
      by_cases hg : Gm M x.2 j = 0
      · rw [hg]; ring
      · have hp : Pl χ (x.1 + 1, j) := MOPOLY.pl_adj cs χ (u := x.1) (k := x.2) hx (MOPOLY.gm_adj hg)
        rw [he _ hp w (fun l => ⟨(hw l).1, (hw l).2.1, by have := (hw l).2.2; simp only; linarith⟩) (r j) (hr j) i]
        simp only
        rw [show x.1 + 1 + 1 - (w i).1 = x.1 + 2 - (w i).1 by ring]; ring
    rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.mul_sum]
    congr 1
    have h2 : ∑ l, (∑ j, Gm M x.2 j * r j l) • dd χ (w l) = ∑ l, u l • dd χ (w l) := by
      rw [← hu, FANPLACE.n5 cs χ hx]
      simp only [Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_rhs => rw [hr j, Finset.smul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [smul_smul]
    exact congrFun (co_uni cs χ hM ha hwW h2) i
  have p2 : z⁻¹ * z ^ (x.1 + 3 - (w i).1) = z ^ (x.1 + 2 - (w i).1) := by rw [← zpow_neg_one, ← zpow_add₀ hz]; congr 1; ring
  constructor
  · intro hn
    have hm : ∀ l, c l ≠ 0 → y l = w l := fun l hl => by
      have h1 : (y l).1 ≠ x.1 - χ.order := fun h => hl (co_first cs χ hM hω ha hyW hx hc h (fun l => (hy l).2.1) (hn l))
      have h2 := (hy l).2; have h3 := (hw l).2
      have h4 : x.1 - χ.order < (y l).1 := lt_of_le_of_ne h2.1 (Ne.symm h1)
      exact win_eq cs χ (hy l).1 (hw l).1 (by linarith) (by omega)
    have hc2 : dd χ x = ∑ l, c l • dd χ (w l) := hc.trans (co_move cs χ (a := a) hm)
    have e0 : e i x = z ^ (x.1 + 1 - (w i).1) * c i := by
      rw [he _ hx y (fun l => ⟨(hy l).1, (hy l).2.1, by have := (hy l).2.2; linarith⟩) c hc i]
      by_cases h0 : c i = 0
      · rw [h0, mul_zero, mul_zero]
      · rw [hm i h0]
    have h5 : (fun l => c' l + c l) = u := co_uni cs χ hM ha hwW (by rw [← hu, hc'', hc2, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun l _ => add_smul _ _ _)
    have p1 : z * z ^ (x.1 + 1 - (w i).1) = z ^ (x.1 + 2 - (w i).1) := by rw [← zpow_one_add₀ hz]; congr 1; ring
    unfold msh
    rw [hmid, ep, e0, ← h5]
    linear_combination c i * p1 + c' i * p2
  · intro j hj w' hw' q hq
    have hww : w' = w := funext fun l => win_eq cs χ (hw' l).1 (hw l).1 (by have := (hw l).2; have := (hw' l).2; linarith) (by have := (hw l).2; have := (hw' l).2; linarith)
    subst hww
    have hqu : q = u := co_uni cs χ hM ha hwW (hq.symm.trans hu)
    subst hqu
    -- the lift of `a j` in the window of `x` is at the time `t - h`, with the root `-d_x`
    have hwj : w' j = (x.1 + 2, x.2) := win_eq cs χ (hw j).1 hj (by have := (hw j).2; simp only; linarith) (by have := (hw j).2; simp only; linarith)
    obtain ⟨v, v1, v2, v3⟩ := ex_dk cs χ hM hxp (-1)
    simp only at v2
    have hvy : y j = v := win_eq cs χ (hy j).1 (at_dk cs χ hj v1 v2 v3) (by have := (hy j).2; linarith) (by have := (hy j).2; linarith)
    have hdv : dd χ v = -dd χ x := by
      rw [v3, FANPLACE.dd_2]
      have h1 := dk_one cs χ (dd χ x)
      rw [← neg_eq_iff_eq_neg] at h1
      rw [← h1, map_neg, ← dk_add]; norm_num; rw [dk_zero]
    have hce : c = fun l => if l = j then -1 else 0 := co_uni cs χ hM ha hyW (by rw [← hc]; simp [hvy, hdv])
    have e0 : e i x = if i = j then -(z ^ (LL - 1)) else 0 := by
      rw [he _ hx y (fun l => ⟨(hy l).1, (hy l).2.1, by have := (hy l).2.2; linarith⟩) c hc i, hce]
      simp only
      split_ifs with h
      · subst h; rw [hvy, v2, show x.1 + 1 - (x.1 + 2 + -1 * LL) = LL - 1 by ring]; ring
      · rw [mul_zero]
    have hq0 : q j = 0 := by
      -- the last coefficient of `d_(x^+) + d_x = ∑ Γ d_(t+1, ·)`
      have h3 := congrArg (fun v => ip M v (ll χ ω (w' j))) hu
      simp only [FANPLACE.ip_sum, FANPLACE.ip_smul] at h3
      rw [Finset.sum_eq_single j, FANPLACE.n1e cs χ hM hω (hw j).1.1 (hw j).1.1 rfl, if_pos rfl, mul_one] at h3
      · rw [← h3, hwj, FANPLACE.ip_add, FANPLACE.n4b cs χ hM hω hx hx, FANPLACE.n1e cs χ hM hω hx hx rfl, FANPLACE.n1e cs χ hM hω hxp hxp rfl, if_pos rfl, if_pos rfl]; ring
      · intro l _ hl
        rw [comp cs χ hM hω ha (hw l).1 (hw j).1 (by rw [hwj]; have := (hw l).2; simp only; linarith) (hwW.2 j l) (win_inj cs χ hM ha hl (hw l).1 (hw j).1), mul_zero]
      · intro hn; exact absurd (Finset.mem_univ j) hn
    refine ⟨hq0, ?_⟩
    unfold msh
    rw [hmid, e0, e_cl cs χ hM ha he hj]
    split_ifs with h
    · have : z * z ^ (LL - 1) = z ^ LL := by rw [← zpow_one_add₀ hz]; congr 1; ring
      rw [inv_mul_cancel₀ hz]; linear_combination -this
    · ring
end ThmA
end PartG
end MOALLPAIRS

/-! ### part H -/
namespace MOALLPAIRS
section PartH
open F1 F16 F74 FANCHAR Polynomial
open HXT41 (levIdx)
open FANPLACE (Pl dd ll ip Gm Fam)
open MOPOLY (At MoPoly Labels sl IsAcy)

section Sh
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)
variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {z : ℝ} (hz : z ≠ 0) (hz1 : z ^ 2 ≠ 1)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "LL" => ((χ.order : ℤ) + 2)

theorem gm_st {st : B → B} (hst : ∀ i, ρ (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) (i j : B) : Gm M (st i) (st j) = Gm M i j := by
  unfold Gm
  have h1 : ip M (simpleRoot (st i)) (simpleRoot (st j)) = ip M (simpleRoot i) (simpleRoot j) := by
    have := FANPLACE.ip_rep cs (F16.longest cs Set.univ) (simpleRoot i) (simpleRoot j)
    rw [hst, hst, FANPLACE.ip_neg, FANPLACE.ip_neg', neg_neg] at this; exact this
  rw [h1]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h, if_neg ((FANPLACE.st_inv cs hst).injective.ne h)]

include hM in
/-- `Mesh(z) e` is a function on the labels -/
theorem msh_lab {e : ℤ × B → ℝ} (he : LabFun χ e) : LabFun χ (msh M z e) := by
  obtain ⟨st, hst⟩ := FANPLACE.ex_st cs
  have h1 : ∀ x, Pl χ x → e (x.1 + LL, st x.2) = e x := fun x hx => by
    obtain ⟨b, hb, hbx⟩ := MOPOLY.label_exists cs χ hM hx
    exact he b hb _ _ ((MOPOLY.at_sh cs χ hM hst hx).1 hbx) hbx
  have h2 : ∀ x, Pl χ x → msh M z e (x.1 + LL, st x.2) = msh M z e x := fun x hx => by
    unfold msh
    simp only
    have e2 := h1 (x.1 + 2, x.2) (FANPLACE.pl_2 cs χ hx)
    simp only at e2
    rw [h1 x hx, show x.1 + LL + 2 = x.1 + 2 + LL by ring, e2]
    congr 1
    rw [← Equiv.sum_comp (FANPLACE.st_inv cs hst).toPerm]
    refine Finset.sum_congr rfl fun j _ => ?_
    change Gm M (st x.2) (st j) * e (x.1 + LL + 1, st j) = _
    rw [gm_st cs hst]
    by_cases hg : Gm M x.2 j = 0
    · rw [hg, zero_mul, zero_mul]
    · have := h1 (x.1 + 1, j) (MOPOLY.pl_adj cs χ (u := x.1) (k := x.2) hx (MOPOLY.gm_adj hg))
      simp only at this
      rw [show x.1 + LL + 1 = x.1 + 1 + LL by ring, this]
  have h3 : ∀ (x y : ℤ × B), Pl χ x → Pl χ y → y.1 = x.1 + 1 * LL → dd χ y = dk cs χ 1 (dd χ x) → msh M z e y = msh M z e x := fun x y hx hy t d => by
    obtain ⟨b, hb, hbx⟩ := MOPOLY.label_exists cs χ hM hx
    have a1 := (MOPOLY.at_sh cs χ hM hst hx).1 hbx
    have a2 := at_dk cs χ hbx hy t d
    have : y = (x.1 + LL, st x.2) := win_eq cs χ a2 a1 (by simp only; rw [t]; have := MOPOLY.Lpos cs χ; linarith) (by simp only; rw [t]; have := MOPOLY.Lpos cs χ; linarith)
    rw [this, h2 x hx]
  have h4 : ∀ p : ℕ, ∀ (x y : ℤ × B), Pl χ x → Pl χ y → y.1 = x.1 + (p : ℤ) * LL → dd χ y = dk cs χ p (dd χ x) → msh M z e y = msh M z e x := by
    intro p
    induction p with
    | zero => intro x y _ _ t d; rw [Nat.cast_zero, dk_zero] at d; rw [MOPOLY.place_ext cs χ (x := y) (y := x) (by rw [t]; push_cast; ring) d]
    | succ p ih =>
      intro x y hx hy t d
      obtain ⟨w, w1, w2, w3⟩ := ex_dk cs χ hM hx (p : ℤ)
      rw [h3 w y w1 hy (by rw [t, w2]; push_cast; ring) (by rw [d, w3, ← dk_add]; congr 2; push_cast; ring), ih x w hx w1 w2 w3]
  intro b _ x y hx hy
  obtain ⟨p, p1, p2⟩ := at_two cs χ hx hy
  rcases le_total 0 p with h | h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    exact (h4 n x y hx.1 hy.1 p1 p2).symm
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h)
    obtain rfl : p = -(n : ℤ) := by omega
    refine h4 n y x hy.1 hx.1 (by rw [p1]; ring) ?_
    rw [p2, ← dk_add, add_neg_cancel, dk_zero]

include hM hω hz hz1 in
/-- (5): the window matrix from the values of `g` at the sources, and `det S = Q(z^L)` -/
theorem form5 {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a a' G) {x y : B → ℤ × B} (hx : ∀ i, At χ (a i) (x i)) (hy : ∀ j, At χ (a' j) (y j))
    {e : B → ℤ × B → ℝ} (he : IsE χ a z e) :
    (Matrix.of fun i j => gr cs χ ω z (x i) ((x j).1 - 2, (x j).2) : Matrix B B ℝ) * (Matrix.of fun j i => msh M z (e i) ((x j).1 - 2, (x j).2)) = z • (1 : Matrix B B ℝ) ∧
    (Gz G (Eab χ a a') z).transpose = (Matrix.of fun i j => gr cs χ ω z (y i) ((x j).1 - 2, (x j).2) : Matrix B B ℝ) * (Matrix.of fun j i => msh M z (e i) ((x j).1 - 2, (x j).2)) := by
  classical
  have hxm : ∀ j, Pl χ ((x j).1 - 2, (x j).2) := fun j => pl_m2 cs χ (hx j).1
  have e0 : ∀ j, (((x j).1 - 2, (x j).2).1 + 2, ((x j).1 - 2, (x j).2).2) = x j := fun j => by simp
  obtain ⟨k, hk, hkL⟩ := k_exists cs χ hM hω ha
  have hkx : ∀ j, At χ (k j) ((x j).1 - 2, (x j).2) := fun j => ((hk j).2 _ (hxm j)).2 (by rw [e0]; exact hx j)
  have hgr := gr_green cs χ hM hω hz hz1
  have hel := fun i => e_lab cs χ hM ha he i
  have key : ∀ i u, Pl χ u → e i u = ∑ j, msh M z (e i) ((x j).1 - 2, (x j).2) * gr cs χ ω z u ((x j).1 - 2, (x j).2) := fun i =>
    msh_ext cs χ hM hω hz hz1 (hel i) (fun b hb u v hu hv => Finset.sum_congr rfl fun j _ => congrArg _ (hgr.1 _ (hxm j) b hb u v hu hv)) fun u hu => by
      rw [msh_sum (z := z) Finset.univ (fun j => msh M z (e i) ((x j).1 - 2, (x j).2)) (fun j u => gr cs χ ω z u ((x j).1 - 2, (x j).2)) u]
      simp only [hgr.2.2 u _ hu (hxm _), mul_ite, mul_one, mul_zero]
      have hs : ∀ j, SameLab χ u ((x j).1 - 2, (x j).2) ↔ At χ (a j) (u.1 + 2, u.2) := fun j => by
        rw [← (hk j).2 u hu]
        constructor
        · rintro ⟨b, hb, h1, h2⟩; rw [MOPOLY.label_unique cs χ hM (hk j).1 hb (hkx j) h2]; exact h1
        · intro h; exact ⟨_, (hk j).1, h, hkx j⟩
      by_cases h : ∃ j, At χ (a j) (u.1 + 2, u.2)
      · obtain ⟨j, hj⟩ := h
        rw [Finset.sum_eq_single j]
        · rw [if_pos ((hs j).2 hj)]
          exact msh_lab cs χ hM (hel i) (k j) (hk j).1 _ _ (((hk j).2 u hu).2 hj) (hkx j)
        · intro l _ hl
          rw [if_neg fun h => hl (ha.1 (MOPOLY.label_unique cs χ hM (FANCHAR.mem_ap cs χ ha l) (FANCHAR.mem_ap cs χ ha j) ((hs l).1 h) hj))]
        · intro hn; exact absurd (Finset.mem_univ j) hn
      · push Not at h
        rw [((thmA cs χ hM hω hz ha he hu i).1 h), Finset.sum_eq_zero fun j _ => by rw [if_neg fun hh => h j ((hs j).1 hh)]]
  constructor
  · ext c i
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    have := key i (x c) (hx c).1
    rw [e_cl cs χ hM ha he (hx c)] at this
    simp only [Matrix.of_apply]
    rw [Finset.sum_congr rfl fun j _ => mul_comm _ _, ← this]
    simp only [eq_comm, smul_eq_mul, mul_ite, mul_one, mul_zero]
  · ext d i
    rw [Matrix.mul_apply, Matrix.transpose_apply]
    simp only [Matrix.of_apply]
    rw [Finset.sum_congr rfl fun j _ => mul_comm _ _, ← key i (y d) (hy d).1]
    obtain ⟨y', x', h1, h2, h3⟩ := win_exp cs χ hM ha ha' hG d
    rw [hel i (a' d) (FANCHAR.mem_ap cs χ ha' d) (y d) y' (hy d) h1, he y' h1.1 x' (fun l => ⟨(h2 l).1, (h2 l).2.1, (h2 l).2.2.1⟩) (fun l => G l d) h3 i, ← (h2 i).2.2.2]
    rfl

include hM hω in
/-- the determinant of the window matrix is `1` or `-1` -/
theorem det_sq {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a a' G) : G.det ^ 2 = 1 := by
  obtain ⟨k, hk, hkL⟩ := k_exists cs χ hM hω ha
  obtain ⟨G', hG', -⟩ := ((unitProof_FANCHAR B W M cs hM χ).1 a' k ha' hkL).1
  have h17 := law17 cs χ hM hω ha ha' hk hkL hG hG'
  obtain ⟨x, hx⟩ := win cs χ hM ha 0
  obtain ⟨y, hy⟩ := win cs χ hM ha' 0
  have hz : (2 : ℝ) ≠ 0 := by norm_num
  have hz1 : (2 : ℝ) ^ 2 ≠ 1 := by norm_num
  obtain ⟨e, he⟩ := e_exists cs χ hM ha 2
  obtain ⟨f1, f2⟩ := form5 cs χ hM hω hz hz1 ha ha' hG (fun i => (hx i).1) (fun j => (hy j).1) he
  have hkx : ∀ j, At χ (k j) ((x j).1 - 2, (x j).2) := fun j => ((hk j).2 _ (pl_m2 cs χ (hx j).1.1)).2 (by simpa using (hx j).1)
  have f3 := thmB cs χ hM hω hz hz1 ha' hkL hG' (fun j => (hy j).1) hkx
  have d1 := det_ck cs χ hM hω hz hz1 ha (fun i => (hx i).1)
  have d2 := det13 cs χ hM hω hz hz1 ha' (fun i => (hy i).1)
  have f1' := congrArg Matrix.det f1
  have f2' := congrArg Matrix.det f2
  have f3' := congrArg Matrix.det f3
  have f4 := congrArg Matrix.det (h17 2⁻¹ (inv_ne_zero hz))
  have f5 := lau' h17 hz
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at f1' f4
  rw [Matrix.det_mul, Matrix.det_transpose] at f2'
  rw [Matrix.det_mul, Matrix.det_smul] at f3'
  set n := Fintype.card B
  set A := (Matrix.of fun i j => gr cs χ ω 2 (x i) ((x j).1 - 2, (x j).2) : Matrix B B ℝ).det
  set S := (Matrix.of fun j i => msh M 2 (e i) ((x j).1 - 2, (x j).2) : Matrix B B ℝ).det
  set D := (Matrix.of fun i j => gr cs χ ω 2 (y i) ((x j).1 - 2, (x j).2) : Matrix B B ℝ).det
  set C1 := (Matrix.of fun i j => gr cs χ ω 2 (y i) (y j) : Matrix B B ℝ).det
  set q := Qz cs χ 2
  set g1 := (Gz G (Eab χ a a') 2).det
  set g2 := (Gz G (Eab χ a a') 2⁻¹).det
  set g3 := (Gz G' (Eab χ a' k) 2⁻¹).det
  have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ hz
  have hA : A ≠ 0 := fun h => h2n (by rw [← d1, h, zero_mul])
  have hS : S = q := mul_left_cancel₀ hA (f1'.trans d1.symm)
  have hi : (2 : ℝ)⁻¹ ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
  have e1 : g1 = 2 ^ n * (-(2 ^ (LL - 1))) ^ n * g3 := by
    have : D = 2 ^ n * (C1 * g3) := by rw [f3']; linear_combination -D * hi
    rw [f2', this, hS, ← d2]; ring
  have e2 : (2 : ℝ) ^ n * (-(2 ^ (LL - 1))) ^ n * (-(2⁻¹ ^ LL)) ^ n = 1 := by
    have h : (2 : ℝ) * 2 ^ (LL - 1) * 2 ^ (-LL) = 1 := by rw [← zpow_one_add₀ hz, ← zpow_add₀ hz]; simp
    rw [← mul_pow, ← mul_pow, inv_zpow', show (2 : ℝ) * -(2 ^ (LL - 1)) * -(2 ^ (-LL)) = 1 by linear_combination h, one_pow]
  calc G.det ^ 2 = g1 * g2 := f5.symm
    _ = (2 : ℝ) ^ n * (-(2 ^ (LL - 1))) ^ n * (g2 * g3) := by rw [e1]; ring
    _ = 1 := by rw [f4, e2]

include hM hω in
/-- `det(G_ab) = o(C) o(D)` -/
theorem prop1 {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a a' G) :
    (G.det = 1 ∨ G.det = -1) ∧ G.det = ((FANDET.ori a * FANDET.ori a' : SignType) : ℝ) := by
  have h1 : G.det = 1 ∨ G.det = -1 := by
    have h := det_sq cs χ hM hω ha ha' hG
    rcases mul_eq_zero.1 (show (G.det - 1) * (G.det + 1) = 0 by linear_combination h) with h | h
    · left; linarith
    · right; linarith
  refine ⟨h1, ?_⟩
  have hD := FANDET.unitProof_FANDET B W M cs hM χ
  obtain ⟨G1, hG1, -⟩ := hD.2.1 a a' ha ha'
  have hP := FANDET.pair cs χ hM ha ha' hG1
  obtain ⟨G0, -, -, -, hu⟩ := pr cs χ hM ha ha'
  have h2 : G1 = G := (hu G1 fun j => hP.exp' j).trans (hu G hG).symm
  have h3 := (hD.2.2.1 a a' ha ha' G1 hG1).2.2.2.1
  rw [h2] at h3
  rw [← h3]
  rcases h1 with h | h <;> rw [h] <;> simp
end Sh
end PartH
end MOALLPAIRS

/-! ### part I -/
namespace MOALLPAIRS
section PartI
open F1 F16 F74 FANCHAR Polynomial
open HXT41 (levIdx)
open FANPLACE (Pl dd ll ip Gm Fam)
open FANPERRON (Gam)
open MOPOLY (At MoPoly Labels sl IsAcy)

section Mat
variable {B : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}

theorem brG_rec (k : ℤ) : brG M (k + 1) = Gam M * brG M k - brG M (k - 1) := by
  unfold brG
  have h := MOPOLY.S_three (k - 1)
  have h2 : Chebyshev.S ℝ (k + 1 - 1) = X * Chebyshev.S ℝ (k - 1) - Chebyshev.S ℝ (k - 1 - 1) := by rw [← h, show k + 1 - 1 = k - 1 + 1 by ring]; ring
  rw [h2, map_sub, map_mul, aeval_X]

theorem brG_zero : brG M 0 = 0 := by unfold brG; simp
theorem brG_one : brG M 1 = 1 := by unfold brG; simp
end Mat

section ThmC
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)
variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {z : ℝ} (hz : z ≠ 0) (hz1 : z ^ 2 ≠ 1)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "LL" => ((χ.order : ℤ) + 2)

/-- a solution of the mesh relation on the places that is zero at two consecutive times is zero -/
theorem prop0s {D : ℤ × B → ℝ} (hD : ∀ x, Pl χ x → D (x.1 + 2, x.2) + D x = ∑ j, Gm M x.2 j * D (x.1 + 1, j)) (s : ℤ)
    (h0 : ∀ i, Pl χ (s, i) → D (s, i) = 0) (h1 : ∀ i, Pl χ (s + 1, i) → D (s + 1, i) = 0) : ∀ x, Pl χ x → D x = 0 := by
  have hs : ∀ (u : ℤ) (i : B), Pl χ (u, i) → (∀ j, Pl χ (u + 1, j) → D (u + 1, j) = 0) → ∑ j, Gm M i j * D (u + 1, j) = 0 := fun u i hp h => by
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hg : Gm M i j = 0
    · rw [hg, zero_mul]
    · rw [h j (MOPOLY.pl_adj cs χ (u := u) (k := i) hp (MOPOLY.gm_adj hg)), mul_zero]
  have main : ∀ n : ℕ, (∀ i, Pl χ (s + (n : ℤ), i) → D (s + (n : ℤ), i) = 0) ∧ (∀ i, Pl χ (s + (n : ℤ) + 1, i) → D (s + (n : ℤ) + 1, i) = 0) ∧
      (∀ i, Pl χ (s - (n : ℤ), i) → D (s - (n : ℤ), i) = 0) ∧ ∀ i, Pl χ (s - (n : ℤ) + 1, i) → D (s - (n : ℤ) + 1, i) = 0 := by
    intro n
    induction n with
    | zero => simpa using ⟨h0, h1, h0, h1⟩
    | succ n ih =>
      obtain ⟨a1, a2, a3, a4⟩ := ih
      have r1 : s + ((n + 1 : ℕ) : ℤ) = s + n + 1 := by push_cast; ring
      have r2 : s - ((n + 1 : ℕ) : ℤ) = s - n - 1 := by push_cast; ring
      refine ⟨fun i hp => ?_, fun i hp => ?_, fun i hp => ?_, fun i hp => ?_⟩
      · rw [r1] at hp ⊢; exact a2 i hp
      · rw [r1] at hp ⊢
        have hp' : Pl χ (s + (n : ℤ), i) := MOPOLY.pl_of_par cs χ hp (by omega)
        have h := hD _ hp'
        simp only at h
        rw [hs _ _ hp' a2, a1 i hp', add_zero] at h
        rw [show s + (n : ℤ) + 1 + 1 = s + n + 2 by ring]; exact h
      · rw [r2] at hp ⊢
        have h := hD _ hp
        simp only at h
        have e1 : s - (n : ℤ) - 1 + 1 = s - n := by ring
        have e2 : s - (n : ℤ) - 1 + 2 = s - n + 1 := by ring
        rw [hs _ _ hp (by rw [e1]; exact a3), e2, a4 i (by rw [← e2]; exact FANPLACE.pl_2 cs χ hp), zero_add] at h
        exact h
      · rw [r2] at hp ⊢
        have e1 : s - (n : ℤ) - 1 + 1 = s - n := by ring
        rw [e1] at hp ⊢; exact a3 i hp
  rintro ⟨t, i⟩ hp
  rcases le_total s t with h | h
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
    obtain rfl : t = s + (n : ℤ) := by omega
    exact (main n).1 i hp
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
    obtain rfl : t = s - (n : ℤ) := by omega
    exact (main n).2.2.1 i hp

include hM hω in
/-- (10), first part: `<d_x, l_y> = ([t_x - t_y + 1]_Γ)_ij` for all places `x = (t_x, i)`, `y = (t_y, j)` -/
theorem dl_br {x y : ℤ × B} (hx : Pl χ x) (hy : Pl χ y) : ip M (dd χ x) (ll χ ω y) = brG M (x.1 - y.1 + 1) x.2 y.2 := by
  refine sub_eq_zero.1 (prop0s cs χ (D := fun x => ip M (dd χ x) (ll χ ω y) - brG M (x.1 - y.1 + 1) x.2 y.2) (fun x hx => ?_) (y.1 - 1) (fun i hp => ?_) (fun i hp => ?_) x hx)
  · have h1 := MOPOLY.mesh cs χ (MOPOLY.ipl M (ll χ ω y)) (u := x.1) (k := x.2) hx
    simp only [MOPOLY.ipl_apply] at h1
    have h2 := congrFun (congrFun (brG_rec (M := M) (x.1 - y.1 + 2)) x.2) y.2
    rw [Matrix.sub_apply, Matrix.mul_apply] at h2
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← h1, show x.1 + 2 - y.1 + 1 = x.1 - y.1 + 2 + 1 by ring, h2, show x.1 - y.1 + 2 - 1 = x.1 - y.1 + 1 by ring, show x.1 + 1 - y.1 + 1 = x.1 - y.1 + 2 by ring]
    simp only [MOPOLY.gam_eq]; ring
  · simp only
    rw [FANPLACE.n3 cs χ hM hω hp hy (Or.inl (by simp only; ring)), show y.1 - 1 - y.1 + 1 = 0 by ring, brG_zero]; simp
  · rw [sub_add_cancel] at hp ⊢
    simp only
    rw [FANPLACE.n1e cs χ hM hω hp hy rfl, show y.1 - y.1 + 1 = 1 by ring, brG_one, Matrix.one_apply]
    by_cases h : i = y.2
    · subst h; simp
    · rw [if_neg h, if_neg fun e => h (congrArg Prod.snd e), sub_self]

theorem gam_col {i k : B} (h : (Gam M * Gam M) i k ≠ 0) : χ.colour i = χ.colour k := by
  rw [Matrix.mul_apply] at h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := MOPOLY.gam_bip0 cs χ i j (left_ne_zero_of_mul hj)
  have h2 := MOPOLY.gam_bip0 cs χ j k (right_ne_zero_of_mul hj)
  revert h1 h2; cases χ.colour i <;> cases χ.colour j <;> cases χ.colour k <;> decide

theorem Dm_col {c : ℝ} {i k : B} (h : Dm M c i k ≠ 0) : χ.colour i = χ.colour k := by
  by_cases e : i = k
  · rw [e]
  · refine gam_col cs χ (M := M) fun h0 => h ?_
    unfold Dm
    rw [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_ne e, h0]; simp

/-- parity of the entries of `[k]_Γ` -/
theorem br_pl {t : ℤ} {y : ℤ × B} (hy : Pl χ y) {k : ℤ} (hk : (t - y.1 - k + 1) % 2 = 0) {i : B} (h : brG M k i y.2 ≠ 0) : Pl χ (t, i) := by
  unfold brG at h
  have h1 : χ.colour i = if Even (k - 1) then χ.colour y.2 else !χ.colour y.2 := by
    rcases le_total (-2) (k - 1) with h2 | h2
    · exact MOPOLY.S_par (MOPOLY.gam_bip0 cs χ) h2 h
    · have e : Chebyshev.S ℝ (k - 1) = -Chebyshev.S ℝ (-(k - 1) - 2) := by rw [Chebyshev.S_neg_sub_two, neg_neg]
      rw [e, map_neg, Matrix.neg_apply, neg_ne_zero] at h
      have h3 := MOPOLY.S_par (MOPOLY.gam_bip0 cs χ) (by omega) h
      have e2 : Even (-(k - 1) - 2) ↔ Even (k - 1) := by rw [Int.even_iff, Int.even_iff]; omega
      simp only [e2] at h3; exact h3
  unfold Pl at hy ⊢
  simp only
  rw [h1, hy]
  split_ifs with h2
  · rw [Int.even_iff] at h2; rw [decide_eq_decide]; omega
  · rw [Int.even_iff] at h2; rw [← decide_not, decide_eq_decide]; omega

/-- the mesh recursion with the step 2 -/
theorem rec2 (f : (B →₀ ℝ) →ₗ[ℝ] ℝ) {t : ℤ} {i : B} (hx : Pl χ (t, i)) : f (dd χ (t + 2, i)) + f (dd χ (t - 2, i)) + 2 * f (dd χ (t, i)) = ∑ k, (Gam M * Gam M) i k * f (dd χ (t, k)) := by
  have h1 := MOPOLY.mesh cs χ f hx
  have h2 := MOPOLY.mesh cs χ f (u := t - 2) (k := i) (MOPOLY.pl_of_par cs χ hx (by omega))
  rw [show t - 2 + 2 = t by ring, show t - 2 + 1 = t - 1 by ring] at h2
  have h3 : ∀ j, Gm M i j * f (dd χ (t + 1, j)) + Gm M i j * f (dd χ (t - 1, j)) = ∑ k, Gm M i j * Gm M j k * f (dd χ (t, k)) := fun j => by
    by_cases hg : Gm M i j = 0
    · simp [hg]
    · have h4 := MOPOLY.mesh cs χ f (u := t - 1) (k := j) (MOPOLY.pl_of_par cs χ (MOPOLY.pl_adj cs χ hx (MOPOLY.gm_adj hg)) (by omega))
      rw [show t - 1 + 2 = t + 1 by ring, sub_add_cancel] at h4
      rw [← mul_add, h4, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
  calc _ = ∑ j, (Gm M i j * f (dd χ (t + 1, j)) + Gm M i j * f (dd χ (t - 1, j))) := by rw [Finset.sum_add_distrib, ← h1, ← h2]; ring
    _ = ∑ j, ∑ k, Gm M i j * Gm M j k * f (dd χ (t, k)) := Finset.sum_congr rfl fun j _ => h3 j
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]; rfl

theorem rec2' (f : (B →₀ ℝ) →ₗ[ℝ] ℝ) (c : ℝ) {t : ℤ} {i : B} (hx : Pl χ (t, i)) : c * f (dd χ (t, i)) + f (dd χ (t + 2, i)) + f (dd χ (t - 2, i)) = ∑ k, Dm M c i k * f (dd χ (t, k)) := by
  have h := rec2 cs χ f hx
  have e : ∀ k, Dm M c i k * f (dd χ (t, k)) = (if i = k then (c - 2) * f (dd χ (t, i)) else 0) + (Gam M * Gam M) i k * f (dd χ (t, k)) := fun k => by
    unfold Dm
    rw [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply]
    split_ifs with h
    · subst h; simp only [smul_eq_mul, mul_one]; ring
    · simp
  rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ i), ← h]; ring

include hz1 in
theorem inv1 : (z⁻¹) ^ 2 ≠ 1 := by rw [inv_pow]; intro h; exact hz1 (inv_eq_one.1 h)

include hz in
theorem AzAz (u : B →₀ ℝ) : Az χ z⁻¹ (Az χ z u) = u + (z ^ LL + z ^ (-LL)) • ρ (FANPLACE.gam χ) u + ρ (FANPLACE.gam χ) (ρ (FANPLACE.gam χ) u) := by
  rw [Az_apply, Az_apply, map_add, map_smul, smul_add, smul_smul, inv_zpow', ← zpow_add₀ hz, neg_add_cancel, zpow_zero, one_smul, add_smul]; abel

/-- the linear form `v ↦ <R(z) R(1/z) γ v, w>` -/
noncomputable def ph2 (z : ℝ) (w : B →₀ ℝ) : (B →₀ ℝ) →ₗ[ℝ] ℝ := (MOPOLY.ipl M w) ∘ₗ (Rz χ z) ∘ₗ (Rz χ z⁻¹) ∘ₗ (ρ (FANPLACE.gam χ))

theorem ph2_apply (w v : B →₀ ℝ) : ph2 cs χ z w v = ip M (Rz χ z (Rz χ z⁻¹ (ρ (FANPLACE.gam χ) v))) w := MOPOLY.ipl_apply (M := M) _ _

include hz hz1 in
theorem ph2_D (w : B →₀ ℝ) {t : ℤ} {i : B} (hx : Pl χ (t, i)) : ∑ k, Dm M (z ^ LL + z ^ (-LL)) i k * ph2 cs χ z w (dd χ (t, k)) = ip M (dd χ (t, i)) w := by
  rw [← rec2' cs χ _ _ hx]
  have e1 : dd χ (t, i) = ρ (FANPLACE.gam χ) (dd χ (t - 2, i)) := by have := FANPLACE.dd_2 cs χ (t - 2, i); simpa using this
  have e2 : dd χ (t + 2, i) = ρ (FANPLACE.gam χ) (dd χ (t, i)) := FANPLACE.dd_2 cs χ (t, i)
  have e3 : ρ (FANPLACE.gam χ) ((z ^ LL + z ^ (-LL)) • dd χ (t, i) + dd χ (t + 2, i) + dd χ (t - 2, i)) = (z ^ LL + z ^ (-LL)) • dd χ (t + 2, i) + ρ (FANPLACE.gam χ) (dd χ (t + 2, i)) + dd χ (t, i) := by
    rw [map_add, map_add, map_smul, ← e1, ← e2]
  rw [← smul_eq_mul, ← map_smul, ← map_add, ← map_add, ph2_apply, e3]
  have h : (z ^ LL + z ^ (-LL)) • dd χ (t + 2, i) + ρ (FANPLACE.gam χ) (dd χ (t + 2, i)) + dd χ (t, i) = Az χ z⁻¹ (Az χ z (dd χ (t, i))) := by
    rw [AzAz cs χ hz, ← e2]; abel
  rw [h, Rz_Az cs χ (inv_ne_zero hz) (inv1 hz1), Rz_Az cs χ hz hz1]

include hz hz1 in
theorem ph2_R (w : B →₀ ℝ) (t : ℤ) (i : B) : ip M (Rz χ z (dd χ (t, i))) w = ph2 cs χ z w (dd χ (t - 2, i)) + z ^ (-LL) * ph2 cs χ z w (dd χ (t, i)) := by
  have e1 : dd χ (t, i) = ρ (FANPLACE.gam χ) (dd χ (t - 2, i)) := by have := FANPLACE.dd_2 cs χ (t - 2, i); simpa using this
  rw [ph2_apply, ph2_apply, ← e1, ← FANPLACE.ip_smul, ← FANPLACE.ip_add, ← map_smul, ← map_smul, ← map_add, ← map_add]
  congr 2
  conv_lhs => rw [← Rz_Az cs χ (inv_ne_zero hz) (inv1 hz1) (dd χ (t, i)), Az_apply, inv_zpow']

/-- `det γ = (-1)^n` -/
theorem det_gam (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) : LinearMap.det (ρ (FANPLACE.gam χ)) = (-1) ^ Fintype.card B := by
  have hacy := MOPOLY.sl_acy cs χ 0
  obtain ⟨b, hb⟩ := MOPOLY.acy_basis cs χ hM hω hacy
  have h : ρ (FANPLACE.gam χ) = Matrix.toLin b b (MOPOLY.Ma M (sl χ 0)) := b.ext fun j => by
    rw [Matrix.toLin_self, hb]
    have := MOPOLY.acy_exp cs χ hacy 1 j
    rw [pow_one, Nat.cast_one, mul_one] at this
    rw [← FANPLACE.dd_2]; simp only [hb]; exact this
  rw [h, LinearMap.det_toLin, MOPOLY.det_Ma]

include hz in
/-- `Q(z^L) Q(z^(-L)) = (-1)^n det D(m)` at `m = z + 1/z` -/
theorem QQ (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) : Qz cs χ z * Qz cs χ z⁻¹ = (-1) ^ Fintype.card B * (Dm M (z ^ LL + z ^ (-LL))).det := by
  have hacy := MOPOLY.sl_acy cs χ 0
  obtain ⟨b, hb⟩ := MOPOLY.acy_basis cs χ hM hω hacy
  have h : Az χ z⁻¹ ∘ₗ Az χ z = ρ (FANPLACE.gam χ) ∘ₗ Matrix.toLin b b (Dm M (z ^ LL + z ^ (-LL))).transpose := b.ext fun i => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Matrix.toLin_self, AzAz cs χ hz]
    have hp := FANPLACE.pl_2 cs χ (hacy.1 i)
    simp only at hp
    have hv : ∀ f : (B →₀ ℝ) →ₗ[ℝ] ℝ, f (b i + (z ^ LL + z ^ (-LL)) • ρ (FANPLACE.gam χ) (b i) + ρ (FANPLACE.gam χ) (ρ (FANPLACE.gam χ) (b i))) =
        f (ρ (FANPLACE.gam χ) (∑ j, (Dm M (z ^ LL + z ^ (-LL))).transpose j i • b j)) := fun f => by
      have h1 := rec2' cs χ f (z ^ LL + z ^ (-LL)) hp
      rw [show sl χ 0 i + 2 - 2 = sl χ 0 i by ring] at h1
      have h2 : ∀ j, Dm M (z ^ LL + z ^ (-LL)) i j * f (dd χ (sl χ 0 i + 2, j)) = f (ρ (FANPLACE.gam χ) ((Dm M (z ^ LL + z ^ (-LL))).transpose j i • b j)) := fun j => by
        rw [Matrix.transpose_apply, map_smul, map_smul, smul_eq_mul]
        by_cases h0 : Dm M (z ^ LL + z ^ (-LL)) i j = 0
        · rw [h0, zero_mul, zero_mul]
        · have hc := Dm_col cs χ h0
          have hs : sl χ 0 i = sl χ 0 j := by unfold sl; rw [hc]
          rw [hs, hb j, ← FANPLACE.dd_2]
      rw [map_sum, map_sum, ← Finset.sum_congr rfl fun j _ => h2 j, ← h1, hb i, ← FANPLACE.dd_2, ← FANPLACE.dd_2, map_add, map_add, map_smul, smul_eq_mul]
      ring
    have h3 := fun j => hv (b.coord j)
    exact b.ext_elem fun j => h3 j
  have h1 := congrArg LinearMap.det h
  rw [LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_toLin, Matrix.det_transpose, det_gam cs χ hM hω] at h1
  unfold Qz; rw [← h1, mul_comm]

include hM hω hz hz1 in
theorem Q_ne : Qz cs χ z ≠ 0 := by
  intro h
  have := det_R cs χ hz hz1
  rw [h, mul_zero] at this; exact zero_ne_one this

include hM hω hz hz1 in
theorem Dm_ne : (Dm M (z ^ LL + z ^ (-LL))).det ≠ 0 := by
  intro h
  have h1 := QQ cs χ hz hM hω
  rw [h, mul_zero] at h1
  exact mul_ne_zero (Q_ne cs χ hM hω hz hz1) (Q_ne cs χ hM hω (inv_ne_zero hz) (inv1 hz1)) h1

include hM hω hz hz1 in
/-- the linear form at the roots of the places of one time is a column of `D⁻¹ [k]_Γ` -/
theorem ph2_col {y : ℤ × B} (hy : Pl χ y) {t : ℤ} {i : B} (hx : Pl χ (t, i)) : ph2 cs χ z (ll χ ω (y.1 + 2, y.2)) (dd χ (t, i)) = ((Dm M (z ^ LL + z ^ (-LL)))⁻¹ * brG M (t - y.1 - 1)) i y.2 := by
  classical
  have hyp := FANPLACE.pl_2 cs χ hy
  set D := Dm M (z ^ LL + z ^ (-LL)) with hD
  set r : B → ℝ := fun k => if Pl χ (t, k) then ph2 cs χ z (ll χ ω (y.1 + 2, y.2)) (dd χ (t, k)) else 0 with hr
  have hpl : ∀ {i k}, D i k ≠ 0 → (Pl χ (t, i) ↔ Pl χ (t, k)) := fun h => by unfold Pl; simp only; rw [Dm_col cs χ h]
  have h1 : D.mulVec r = fun i => brG M (t - y.1 - 1) i y.2 := by
    funext i
    rw [Matrix.mulVec, dotProduct]
    by_cases hp : Pl χ (t, i)
    · have h2 := ph2_D cs χ hz hz1 (ll χ ω (y.1 + 2, y.2)) hp
      rw [dl_br cs χ hM hω hp hyp] at h2
      simp only at h2
      rw [show t - y.1 - 1 = t - (y.1 + 2) + 1 by ring, ← h2]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h0 : D i k = 0
      · rw [← hD, h0, zero_mul, zero_mul]
      · rw [hr]; simp only; rw [if_pos ((hpl h0).1 hp)]
    · rw [Finset.sum_eq_zero fun k _ => ?_]
      · by_contra hne; exact hp (br_pl cs χ hy (by ring_nf; norm_num) (Ne.symm hne))
      · by_cases h0 : D i k = 0
        · rw [h0, zero_mul]
        · rw [hr]; simp only; rw [if_neg fun h => hp ((hpl h0).2 h), mul_zero]
  have h2 : r = D⁻¹.mulVec (D.mulVec r) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (Dm_ne cs χ hM hω hz hz1)), Matrix.one_mulVec]
  have h3 := congrFun h2 i
  rw [h1] at h3
  rw [hr] at h3; simp only at h3; rw [if_pos hx] at h3
  rw [h3, Matrix.mul_apply]; rfl

include hM hω hz hz1 in
/-- (10): the closed form of `g` in `Γ` alone, with `D(m) = z^L + z^(-L) + Γ^2 - 2` -/
theorem thm10 {x y : ℤ × B} (hx : Pl χ x) (hy : Pl χ y) (h0 : 1 ≤ x.1 - y.1) (h1 : x.1 - y.1 ≤ LL) :
    gr cs χ ω z x y = z ^ (x.1 - y.1 - 1 - LL) * ((Dm M (z ^ LL + z ^ (-LL)))⁻¹ * brG M (x.1 - y.1 - 1)) x.2 y.2 +
      z ^ (x.1 - y.1 - 1) * ((Dm M (z ^ LL + z ^ (-LL)))⁻¹ * brG M (x.1 - y.1 - 3)) x.2 y.2 := by
  rw [gr_eq cs χ (n := 0) (by linarith) (by linarith), dk_zero]
  have hR := ph2_R cs χ hz hz1 (ll χ ω (y.1 + 2, y.2)) x.1 x.2
  rw [show ((x.1, x.2) : ℤ × B) = x from rfl] at hR
  have h3 := ph2_col cs χ hM hω hz hz1 hy (t := x.1) (i := x.2) hx
  have h4 := ph2_col cs χ hM hω hz hz1 hy (t := x.1 - 2) (i := x.2) (MOPOLY.pl_of_par cs χ (u := x.1) (k := x.2) hx (by omega))
  rw [show ((x.1, x.2) : ℤ × B) = x from rfl] at h3
  rw [hR, h3, h4, show x.1 - 2 - y.1 - 1 = x.1 - y.1 - 3 by ring, show x.1 + 0 * LL - y.1 - 1 = x.1 - y.1 - 1 by ring]
  have e : z ^ (x.1 - y.1 - 1 - LL) = z ^ (x.1 - y.1 - 1) * z ^ (-LL) := by rw [← zpow_add₀ hz]; congr 1
  rw [e]; ring

include hz in
/-- (12): `Q(z^(-L)) = (-1)^n z^(-nL) Q(z^L)` -/
theorem form12 (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) : Qz cs χ z⁻¹ = (-1) ^ Fintype.card B * (z ^ (-LL)) ^ Fintype.card B * Qz cs χ z := by
  have h : Az χ z⁻¹ = z ^ (-LL) • (ρ (FANPLACE.gam χ) ∘ₗ ρ (χ.prod false) ∘ₗ Az χ z ∘ₗ ρ (χ.prod false)) := LinearMap.ext fun v => by
    have e1 : ρ (FANPLACE.gam χ) (ρ (χ.prod false) (ρ (FANPLACE.gam χ) (ρ (χ.prod false) v))) = v := by
      have hq := HXT190.colour_prod_sq cs χ
      rw [← FANPLACE.mulA, ← FANPLACE.mulA, ← FANPLACE.mulA]
      have : FANPLACE.gam χ * (χ.prod false * (FANPLACE.gam χ * χ.prod false)) = 1 := by
        unfold FANPLACE.gam
        calc _ = χ.prod false * χ.prod true * (χ.prod false * χ.prod false) * (χ.prod true * χ.prod false) := by group
          _ = χ.prod false * (χ.prod true * χ.prod true) * χ.prod false := by rw [hq]; group
          _ = 1 := by rw [hq, mul_one, hq]
      rw [show FANPLACE.gam χ * χ.prod false * FANPLACE.gam χ * χ.prod false = 1 by rw [← this]; group, F16.Glue.geometricRepresentation_one_apply]
    rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, Az_apply, Az_apply, map_add, map_smul, map_add, map_smul, FANPLACE.c0c0, e1, smul_add, smul_smul, inv_zpow', ← zpow_add₀ hz, neg_add_cancel, zpow_zero, one_smul, add_comm]
  have h0 : LinearMap.det (ρ (χ.prod false)) * LinearMap.det (ρ (χ.prod false)) = 1 := by
    rw [← LinearMap.det_comp, show ρ (χ.prod false) ∘ₗ ρ (χ.prod false) = LinearMap.id from LinearMap.ext fun v => FANPLACE.c0c0 cs χ v, LinearMap.det_id]
  unfold Qz
  rw [h, LinearMap.det_smul, Module.finrank_finsupp_self, LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_comp, det_gam cs χ hM hω]
  linear_combination (z ^ (-LL)) ^ Fintype.card B * (-1) ^ Fintype.card B * LinearMap.det (Az χ z) * h0

include hz in
/-- `det D(m) = z^(-nL) Q(z^L)^2` -/
theorem detD (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) : (Dm M (z ^ LL + z ^ (-LL))).det = (z ^ (-LL)) ^ Fintype.card B * Qz cs χ z ^ 2 := by
  have h1 := QQ cs χ hz hM hω
  rw [form12 cs χ hz hM hω] at h1
  have h2 : ((-1 : ℝ) ^ Fintype.card B) * (-1) ^ Fintype.card B = 1 := by rw [← mul_pow]; norm_num
  linear_combination -((-1 : ℝ) ^ Fintype.card B) * h1 - ((Dm M (z ^ LL + z ^ (-LL))).det - (z ^ (-LL)) ^ Fintype.card B * Qz cs χ z ^ 2) * h2
end ThmC
end PartI
end MOALLPAIRS

/-! ### part J -/
namespace MOALLPAIRS
section PartJ
open F1 F16 F74 FANCHAR Polynomial
open HXT41 (levIdx)
open FANPLACE (Pl dd ll ip Gm Fam)
open FANPERRON (Gam)
open MOPOLY (At MoPoly Labels sl IsAcy)

section Alg
variable {B : Type} [Fintype B] [DecidableEq B]

theorem blk (z : ℝ) {g1 g2 h1 h2 H1 H2 : Matrix B B ℝ} (e1 : g1 * H2 = z⁻¹ • h1) (e2 : g2 * H1 = z • h2) :
    (Matrix.fromBlocks (z • g2 - z⁻¹ • g1) (z • (z • h2) - z⁻¹ • (z⁻¹ • h1)) (g2 - g1) (z • h2 - z⁻¹ • h1)).det = (z - z⁻¹) ^ Fintype.card B * (g2.det * g1.det) * (H1 - H2).det := by
  have f1 : Matrix.fromBlocks (z • g2 - z⁻¹ • g1) (z • (z • h2) - z⁻¹ • (z⁻¹ • h1)) (g2 - g1) (z • h2 - z⁻¹ • h1) =
      Matrix.fromBlocks 1 (z⁻¹ • 1) 0 1 * Matrix.fromBlocks ((z - z⁻¹) • 1) 0 1 (-1) * Matrix.fromBlocks g2 0 0 g1 * Matrix.fromBlocks 1 H1 1 H2 := by
    simp only [Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj, ← e1, ← e2]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Matrix.add_mul, Matrix.sub_mul] <;> module
  rw [f1, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_one₁₁, one_mul, ← neg_sub H1 H2, Matrix.det_neg, Matrix.det_neg, Matrix.det_smul, Matrix.det_one]
  have h2 : ((-1 : ℝ) ^ Fintype.card B) * (-1) ^ Fintype.card B = 1 := by rw [← mul_pow]; norm_num
  linear_combination (z - z⁻¹) ^ Fintype.card B * (g2.det * g1.det) * (H1 - H2).det * h2

theorem eval_Ch (L : ℤ) (θ : ℝ) : (Chebyshev.C ℝ L).eval (2 * Real.cosh θ) = Real.exp θ ^ L + Real.exp θ ^ (-L) := by
  rw [Chebyshev.C_two_mul_real_cosh, Real.cosh_eq, ← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.exp_mul, ← Real.exp_mul]
  push_cast
  rw [show θ * -(L : ℝ) = -(L * θ) by ring, show θ * (L : ℝ) = L * θ by ring]; ring

theorem eval_DP (M : CoxeterMatrix B) (L : ℤ) (m : ℝ) : (DP M L).map (evalRingHom m) = Dm M ((Chebyshev.C ℝ L).eval m) := by
  ext i j
  unfold DP Dm
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, coe_evalRingHom, eval_add, eval_mul, eval_C]
  congr 2
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

theorem inv_smul_adj {K : Type*} [Field K] {D : Matrix B B K} (h : D.det ≠ 0) (N : Matrix B B K) : D.adjugate * N = D.det • (D⁻¹ * N) := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mul, smul_smul, mul_inv_cancel₀ h, one_smul]

/-- the numerators over `ℝ[m]` -/
noncomputable def AP (M : CoxeterMatrix B) (L k : ℤ) : Matrix B B ℝ[X] := (DP M L).adjugate * numA M L k
noncomputable def BP (M : CoxeterMatrix B) (L k : ℤ) : Matrix B B ℝ[X] := (DP M L).adjugate * numB M L k

theorem eval_AP (M : CoxeterMatrix B) (L k : ℤ) (m : ℝ) (h : (Dm M ((Chebyshev.C ℝ L).eval m)).det ≠ 0) (i j : B) : (AP M L k i j).eval m =
    (DP M L).det.eval m * ((br (k - 1 - L)).eval m * ((Dm M ((Chebyshev.C ℝ L).eval m))⁻¹ * brG M (k - 1)) i j + (br (k - 1)).eval m * ((Dm M ((Chebyshev.C ℝ L).eval m))⁻¹ * brG M (k - 3)) i j) := by
  have h1 : (AP M L k).map (evalRingHom m) = (DP M L).det.eval m • ((br (k - 1 - L)).eval m • ((Dm M ((Chebyshev.C ℝ L).eval m))⁻¹ * brG M (k - 1)) + (br (k - 1)).eval m • ((Dm M ((Chebyshev.C ℝ L).eval m))⁻¹ * brG M (k - 3))) := by
    unfold AP
    have e1 : (DP M L).det.eval m = (Dm M ((Chebyshev.C ℝ L).eval m)).det := by
      rw [← eval_DP, ← coe_evalRingHom, RingHom.map_det]; rfl
    have e2 : (numA M L k).map (evalRingHom m) = (br (k - 1 - L)).eval m • brG M (k - 1) + (br (k - 1)).eval m • brG M (k - 3) := by
      ext i j; simp [numA]
    rw [Matrix.map_mul, e2, show (DP M L).adjugate.map (evalRingHom m) = (Dm M ((Chebyshev.C ℝ L).eval m)).adjugate by
      rw [← eval_DP]; exact RingHom.map_adjugate (evalRingHom m) (DP M L), inv_smul_adj h, e1, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
  have h2 := congrFun (congrFun h1 i) j
  simpa using h2

theorem eval_BP (M : CoxeterMatrix B) (L k : ℤ) (m : ℝ) (h : (Dm M ((Chebyshev.C ℝ L).eval m)).det ≠ 0) (i j : B) : (BP M L k i j).eval m =
    -((DP M L).det.eval m * ((br (k - 2 - L)).eval m * ((Dm M ((Chebyshev.C ℝ L).eval m))⁻¹ * brG M (k - 1)) i j + (br (k - 2)).eval m * ((Dm M ((Chebyshev.C ℝ L).eval m))⁻¹ * brG M (k - 3)) i j)) := by
  have h1 : (BP M L k).map (evalRingHom m) = -((DP M L).det.eval m • ((br (k - 2 - L)).eval m • ((Dm M ((Chebyshev.C ℝ L).eval m))⁻¹ * brG M (k - 1)) + (br (k - 2)).eval m • ((Dm M ((Chebyshev.C ℝ L).eval m))⁻¹ * brG M (k - 3)))) := by
    unfold BP
    have e1 : (DP M L).det.eval m = (Dm M ((Chebyshev.C ℝ L).eval m)).det := by
      rw [← eval_DP, ← coe_evalRingHom, RingHom.map_det]; rfl
    have e2 : (numB M L k).map (evalRingHom m) = -((br (k - 2 - L)).eval m • brG M (k - 1) + (br (k - 2)).eval m • brG M (k - 3)) := by
      ext i j; simp [numB]
    rw [Matrix.map_mul, e2, show (DP M L).adjugate.map (evalRingHom m) = (Dm M ((Chebyshev.C ℝ L).eval m)).adjugate by
      rw [← eval_DP]; exact RingHom.map_adjugate (evalRingHom m) (DP M L), Matrix.mul_neg, inv_smul_adj h, e1, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
  have h2 := congrFun (congrFun h1 i) j
  simp only [Matrix.map_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, coe_evalRingHom] at h2
  exact h2
end Alg

section ThmD
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)
variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "LL" => ((χ.order : ℤ) + 2)

theorem ez {θ : ℝ} (hθ : 0 < θ) : Real.exp θ ≠ 0 ∧ Real.exp θ ^ 2 ≠ 1 := by
  refine ⟨(Real.exp_pos θ).ne', fun h => ?_⟩
  have := Real.one_lt_exp_iff.2 hθ
  nlinarith

include hM hω in
theorem Dm_ne' {θ : ℝ} (hθ : 0 < θ) : (Dm M ((Chebyshev.C ℝ LL).eval (2 * Real.cosh θ))).det ≠ 0 := by
  rw [eval_Ch]; exact Dm_ne cs χ hM hω (ez hθ).1 (ez hθ).2

include hM hω in
theorem DP_ne : (DP M LL).det ≠ 0 := by
  intro h
  apply Dm_ne' cs χ hM hω one_pos
  rw [← eval_DP]
  have := congrArg (evalRingHom (2 * Real.cosh 1)) h
  rw [RingHom.map_det, map_zero] at this; exact this

include hM hω in
/-- the values of the numerators: `(z - 1/z) a = g(z) - g(1/z)`, `(z - 1/z) b = z g(1/z) - z⁻¹ g(z)` -/
theorem ab_val {x y : ℤ × B} (hx : Pl χ x) (hy : Pl χ y) (h0 : 1 ≤ x.1 - y.1) (h1 : x.1 - y.1 ≤ LL) {θ : ℝ} (hθ : 0 < θ) :
    (AP M LL (x.1 - y.1) x.2 y.2).eval (2 * Real.cosh θ) * (2 * Real.sinh θ) = (DP M LL).det.eval (2 * Real.cosh θ) * (gr cs χ ω (Real.exp θ) x y - gr cs χ ω (Real.exp θ)⁻¹ x y) ∧
    (BP M LL (x.1 - y.1) x.2 y.2).eval (2 * Real.cosh θ) * (2 * Real.sinh θ) = (DP M LL).det.eval (2 * Real.cosh θ) * (Real.exp θ * gr cs χ ω (Real.exp θ)⁻¹ x y - (Real.exp θ)⁻¹ * gr cs χ ω (Real.exp θ) x y) := by
  obtain ⟨hz, hz1⟩ := ez hθ
  have hD := Dm_ne' cs χ hM hω hθ
  have g1 := thm10 cs χ hM hω hz hz1 hx hy h0 h1
  have g2 := thm10 cs χ hM hω (inv_ne_zero hz) (inv1 hz1) hx hy h0 h1
  have p : ∀ n : ℤ, (Real.exp θ)⁻¹ ^ n = Real.exp θ ^ (-n) := fun n => inv_zpow' _ n
  simp only [p, neg_neg] at g2
  rw [add_comm (Real.exp θ ^ (-LL)) (Real.exp θ ^ LL), ← eval_Ch] at g2
  rw [← eval_Ch] at g1
  rw [eval_AP _ _ _ _ hD, eval_BP _ _ _ _ hD, g1, g2]
  set U := ((Dm M ((Chebyshev.C ℝ LL).eval (2 * Real.cosh θ)))⁻¹ * brG M (x.1 - y.1 - 1)) x.2 y.2
  set V := ((Dm M ((Chebyshev.C ℝ LL).eval (2 * Real.cosh θ)))⁻¹ * brG M (x.1 - y.1 - 3)) x.2 y.2
  set d := (DP M LL).det.eval (2 * Real.cosh θ)
  have s1 := MOPOLY.sinh_S θ (x.1 - y.1 - 1 - LL)
  have s2 := MOPOLY.sinh_S θ (x.1 - y.1 - 1)
  have s3 := MOPOLY.sinh_S θ (x.1 - y.1 - 2 - LL)
  have s4 := MOPOLY.sinh_S θ (x.1 - y.1 - 2)
  set z := Real.exp θ
  have q1 : ∀ n : ℤ, z * z ^ (-(n - 1)) = z ^ (-(n - 2)) := fun n => by rw [← zpow_one_add₀ hz]; congr 1; ring
  have q2 : ∀ n : ℤ, z⁻¹ * z ^ (n - 1) = z ^ (n - 2) := fun n => by rw [← zpow_neg_one, ← zpow_add₀ hz]; congr 1; ring
  constructor
  · unfold br; linear_combination d * U * s1 + d * V * s2
  · have q3 := q1 (x.1 - y.1 - LL)
    have q4 := q2 (x.1 - y.1 - LL)
    rw [show x.1 - y.1 - LL - 1 = x.1 - y.1 - 1 - LL by ring, show x.1 - y.1 - LL - 2 = x.1 - y.1 - 2 - LL by ring] at q3 q4
    unfold br
    linear_combination -(d * U * s3) - d * V * s4 - d * U * q3 - d * V * q1 (x.1 - y.1) + d * U * q4 + d * V * q2 (x.1 - y.1)

theorem w_ne {θ : ℝ} (hθ : 0 < θ) : 2 * Real.sinh θ ≠ 0 := mul_ne_zero two_ne_zero (Real.sinh_pos_iff.2 hθ).ne'

include hM hω in
/-- the entries `a_xy`, `b_xy` do not depend on the lifts -/
theorem ab_lift {b b' : B →₀ ℝ} (hb : b ∈ aPos cs) (hb' : b' ∈ aPos cs) {x y x' y' : ℤ × B} (hx : At χ b x) (hy : At χ b' y) (hx' : At χ b x') (hy' : At χ b' y')
    (h0 : 1 ≤ x.1 - y.1) (h1 : x.1 - y.1 ≤ LL) (h0' : 1 ≤ x'.1 - y'.1) (h1' : x'.1 - y'.1 ≤ LL) :
    AP M LL (x.1 - y.1) x.2 y.2 = AP M LL (x'.1 - y'.1) x'.2 y'.2 ∧ BP M LL (x.1 - y.1) x.2 y.2 = BP M LL (x'.1 - y'.1) x'.2 y'.2 := by
  have h : ∀ θ : ℝ, 0 < θ → _ := fun θ hθ => (⟨ab_val cs χ hM hω hx.1 hy.1 h0 h1 hθ, ab_val cs χ hM hω hx'.1 hy'.1 h0' h1' hθ,
    gr_lift cs χ hM hω (ez hθ).1 (ez hθ).2 hb hb' hx hx' hy hy', gr_lift cs χ hM hω (inv_ne_zero (ez hθ).1) (inv1 (ez hθ).2) hb hb' hx hx' hy hy'⟩ : _ ∧ _ ∧ _ ∧ _)
  constructor
  · refine eq_cosh fun θ hθ => mul_right_cancel₀ (w_ne hθ) ?_
    obtain ⟨u, v, e1, e2⟩ := h θ hθ
    rw [u.1, v.1, e1, e2]
  · refine eq_cosh fun θ hθ => mul_right_cancel₀ (w_ne hθ) ?_
    obtain ⟨u, v, e1, e2⟩ := h θ hθ
    rw [u.2, v.2, e1, e2]

include hM in
/-- each pair of labels has lifts with `t_x - t_y` in `[1, L]` -/
theorem lifts {b b' : B →₀ ℝ} (hb : b ∈ aPos cs) (hb' : b' ∈ aPos cs) : ∃ x y, At χ b x ∧ At χ b' y ∧ 1 ≤ x.1 - y.1 ∧ x.1 - y.1 ≤ LL := by
  obtain ⟨x, x1, x2, x3⟩ := MOPOLY.at_exists cs χ hM hb 0
  obtain ⟨y, y1, y2, y3⟩ := MOPOLY.at_exists cs χ hM hb' 0
  obtain ⟨h1, h2⟩ := nn_spec cs χ x y
  obtain ⟨w, w1, w2, w3⟩ := ex_dk cs χ hM x1 (nn cs χ x y)
  exact ⟨w, y, at_dk cs χ ⟨x1, 0, x2, x3⟩ w1 w2 w3, ⟨y1, 0, y2, y3⟩, by rw [w2]; exact h1, by rw [w2]; exact h2⟩

theorem frac {k : ℤ} (h : (DP M LL).det ≠ 0) (N : Matrix B B ℝ[X]) (i j : B) : ((DR M LL)⁻¹ * N.map ι) i j = (ι (DP M LL).det)⁻¹ * ι (((DP M LL).adjugate * N) i j) := by
  have e1 : (DR M LL).det = ι (DP M LL).det := by unfold DR; exact (RingHom.map_det ι (DP M LL)).symm
  have e2 : (DR M LL).adjugate = (DP M LL).adjugate.map ι := by unfold DR; exact (RingHom.map_adjugate ι (DP M LL)).symm
  rw [Matrix.inv_def, Ring.inverse_eq_inv', e1, e2, Matrix.smul_mul, ← Matrix.map_mul, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]

include hM hω in
/-- the matrices `a`, `b` exist, and they are unique on the labels: they depend on `W` and the colouring only -/
theorem ab_exists : ∃ 𝒜 ℬ, IsAB χ 𝒜 ℬ ∧ ∀ 𝒜' ℬ', IsAB χ 𝒜' ℬ' → ∀ b1 ∈ aPos cs, ∀ b2 ∈ aPos cs, 𝒜' b1 b2 = 𝒜 b1 b2 ∧ ℬ' b1 b2 = ℬ b1 b2 := by
  classical
  have : Nonempty B := hM.1
  have hδ := DP_ne cs χ hM hω
  choose! X Y h using fun (p : (B →₀ ℝ) × (B →₀ ℝ)) (hp : p.1 ∈ aPos cs ∧ p.2 ∈ aPos cs) => lifts cs χ hM hp.1 hp.2
  have hAB : IsAB χ (fun b1 b2 => ((DR M LL)⁻¹ * (numA M LL ((X (b1, b2)).1 - (Y (b1, b2)).1)).map ι) (X (b1, b2)).2 (Y (b1, b2)).2)
      (fun b1 b2 => ((DR M LL)⁻¹ * (numB M LL ((X (b1, b2)).1 - (Y (b1, b2)).1)).map ι) (X (b1, b2)).2 (Y (b1, b2)).2) := by
    intro b1 hb1 b2 hb2 x y hx hy h0 h1
    obtain ⟨u1, u2, u3, u4⟩ := h (b1, b2) ⟨hb1, hb2⟩
    obtain ⟨e1, e2⟩ := ab_lift cs χ hM hω hb1 hb2 u1 u2 hx hy u3 u4 h0 h1
    unfold AP at e1; unfold BP at e2
    simp only
    rw [frac cs χ (k := 0) hδ, frac cs χ (k := 0) hδ, frac cs χ (k := 0) hδ, frac cs χ (k := 0) hδ, e1, e2]
    exact ⟨rfl, rfl⟩
  refine ⟨_, _, hAB, fun 𝒜' ℬ' h' b1 hb1 b2 hb2 => ?_⟩
  obtain ⟨u1, u2, u3, u4⟩ := h (b1, b2) ⟨hb1, hb2⟩
  have v1 := hAB b1 hb1 b2 hb2 _ _ u1 u2 u3 u4
  have v2 := h' b1 hb1 b2 hb2 _ _ u1 u2 u3 u4
  exact ⟨v2.1.trans v1.1.symm, v2.2.trans v1.2.symm⟩

include hM hω in
/-- (15) over `ℝ[m]`, with the denominators cleared -/
theorem poly15 {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a a' G) {P : ℝ[X]} (hP : MoPoly χ a a' P)
    {Acc Acd Bcc Bcd : Matrix B B ℝ[X]}
    (hc : ∀ i j, ∃ x y, At χ (a i) x ∧ At χ (a j) y ∧ 1 ≤ x.1 - y.1 ∧ x.1 - y.1 ≤ LL ∧ Acc i j = AP M LL (x.1 - y.1) x.2 y.2 ∧ Bcc i j = BP M LL (x.1 - y.1) x.2 y.2)
    (hd : ∀ i j, ∃ x y, At χ (a i) x ∧ At χ (a' j) y ∧ 1 ≤ x.1 - y.1 ∧ x.1 - y.1 ≤ LL ∧ Acd i j = AP M LL (x.1 - y.1) x.2 y.2 ∧ Bcd i j = BP M LL (x.1 - y.1) x.2 y.2) :
    (DP M LL).det * (Matrix.fromBlocks Bcc ((X : ℝ[X]) • Bcd + Acd) (-Acc) Bcd).det = C ((-1) ^ Fintype.card B * G.det) * (DP M LL).det ^ (Fintype.card B + Fintype.card B) * P := by
  refine eq_cosh fun θ hθ => ?_
  obtain ⟨hz, hz1⟩ := ez hθ
  have hz' := inv_ne_zero hz
  have hz1' := inv1 hz1
  have hw := w_ne hθ
  have hm := FANCHAR.mem_ap cs χ ha
  have hm' := FANCHAR.mem_ap cs χ ha'
  obtain ⟨x, hx⟩ := win cs χ hM ha 0
  obtain ⟨y, hy⟩ := win cs χ hM ha' 0
  have b1 := thmB cs χ hM hω hz hz1 ha ha' hG (fun i => (hx i).1) (fun j => (hy j).1)
  have b2 := thmB cs χ hM hω hz' hz1' ha ha' hG (fun i => (hx i).1) (fun j => (hy j).1)
  rw [inv_inv] at b2
  have d1 := det13 cs χ hM hω hz hz1 ha (fun i => (hx i).1)
  have d2 := det13 cs χ hM hω hz' hz1' ha (fun i => (hx i).1)
  have q := QQ cs χ hz hM hω
  have hPd := ((mo_iff cs χ hM ha ha' hG P).2.1 hP)
  have hPe := congrArg (eval (2 * Real.cosh θ)) hPd
  rw [eval_Gm, eval_mul, eval_C] at hPe
  have hS := congrArg Matrix.det (Gz_sub G (Eab χ a a') θ)
  rw [Matrix.det_smul, hPe] at hS
  have hdet : (DP M LL).det.eval (2 * Real.cosh θ) = (Dm M (Real.exp θ ^ LL + Real.exp θ ^ (-LL))).det := by
    rw [← eval_Ch, ← eval_DP, ← coe_evalRingHom, RingHom.map_det]; rfl
  have hvc : ∀ i j, (Acc i j).eval (2 * Real.cosh θ) * (2 * Real.sinh θ) = (DP M LL).det.eval (2 * Real.cosh θ) * (gr cs χ ω (Real.exp θ) (x i) (x j) - gr cs χ ω (Real.exp θ)⁻¹ (x i) (x j)) ∧
      (Bcc i j).eval (2 * Real.cosh θ) * (2 * Real.sinh θ) = (DP M LL).det.eval (2 * Real.cosh θ) * (Real.exp θ * gr cs χ ω (Real.exp θ)⁻¹ (x i) (x j) - (Real.exp θ)⁻¹ * gr cs χ ω (Real.exp θ) (x i) (x j)) := fun i j => by
    obtain ⟨u, v, u1, u2, u3, u4, u5, u6⟩ := hc i j
    rw [u5, u6, gr_lift cs χ hM hω hz hz1 (hm i) (hm j) (hx i).1 u1 (hx j).1 u2, gr_lift cs χ hM hω hz' hz1' (hm i) (hm j) (hx i).1 u1 (hx j).1 u2]
    exact ab_val cs χ hM hω u1.1 u2.1 u3 u4 hθ
  have hvd : ∀ i j, (Acd i j).eval (2 * Real.cosh θ) * (2 * Real.sinh θ) = (DP M LL).det.eval (2 * Real.cosh θ) * (gr cs χ ω (Real.exp θ) (x i) (y j) - gr cs χ ω (Real.exp θ)⁻¹ (x i) (y j)) ∧
      (Bcd i j).eval (2 * Real.cosh θ) * (2 * Real.sinh θ) = (DP M LL).det.eval (2 * Real.cosh θ) * (Real.exp θ * gr cs χ ω (Real.exp θ)⁻¹ (x i) (y j) - (Real.exp θ)⁻¹ * gr cs χ ω (Real.exp θ) (x i) (y j)) := fun i j => by
    obtain ⟨u, v, u1, u2, u3, u4, u5, u6⟩ := hd i j
    rw [u5, u6, gr_lift cs χ hM hω hz hz1 (hm i) (hm' j) (hx i).1 u1 (hy j).1 u2, gr_lift cs χ hM hω hz' hz1' (hm i) (hm' j) (hx i).1 u1 (hy j).1 u2]
    exact ab_val cs χ hM hω u1.1 u2.1 u3 u4 hθ
  have e2 : (2 * Real.cosh θ) = Real.exp θ + (Real.exp θ)⁻¹ := by rw [Real.cosh_eq, Real.exp_neg]; ring
  have e3 : (2 * Real.sinh θ) = Real.exp θ - (Real.exp θ)⁻¹ := by rw [Real.sinh_eq, Real.exp_neg]; ring
  have hzi : Real.exp θ * (Real.exp θ)⁻¹ = 1 := mul_inv_cancel₀ hz
  have hbig := blk (Real.exp θ) b1 b2
  have hmat : (Matrix.fromBlocks Bcc ((X : ℝ[X]) • Bcd + Acd) (-Acc) Bcd).map (evalRingHom (2 * Real.cosh θ)) = ((DP M LL).det.eval (2 * Real.cosh θ) * (2 * Real.sinh θ)⁻¹) •
      Matrix.fromBlocks (Real.exp θ • (Matrix.of fun i j => gr cs χ ω (Real.exp θ)⁻¹ (x i) (x j) : Matrix B B ℝ) - (Real.exp θ)⁻¹ • (Matrix.of fun i j => gr cs χ ω (Real.exp θ) (x i) (x j) : Matrix B B ℝ))
        (Real.exp θ • (Real.exp θ • (Matrix.of fun i j => gr cs χ ω (Real.exp θ)⁻¹ (x i) (y j) : Matrix B B ℝ)) - (Real.exp θ)⁻¹ • ((Real.exp θ)⁻¹ • (Matrix.of fun i j => gr cs χ ω (Real.exp θ) (x i) (y j) : Matrix B B ℝ)))
        ((Matrix.of fun i j => gr cs χ ω (Real.exp θ)⁻¹ (x i) (x j) : Matrix B B ℝ) - (Matrix.of fun i j => gr cs χ ω (Real.exp θ) (x i) (x j) : Matrix B B ℝ))
        (Real.exp θ • (Matrix.of fun i j => gr cs χ ω (Real.exp θ)⁻¹ (x i) (y j) : Matrix B B ℝ) - (Real.exp θ)⁻¹ • (Matrix.of fun i j => gr cs χ ω (Real.exp θ) (x i) (y j) : Matrix B B ℝ)) := by
    rw [Matrix.fromBlocks_map, Matrix.fromBlocks_smul]
    congr 1 <;> ext i j <;> refine mul_right_cancel₀ hw ?_ <;> simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.of_apply, smul_eq_mul, coe_evalRingHom, eval_add, eval_mul, eval_neg, eval_X]
    · rw [(hvc i j).2]; field_simp
    · rw [add_mul, mul_assoc, (hvd i j).2, (hvd i j).1]
      rw [show ∀ p q r : ℝ, p * q⁻¹ * r * q = p * r * (q * q⁻¹) by intros; ring, mul_inv_cancel₀ hw]
      linear_combination (DP M LL).det.eval (2 * Real.cosh θ) * (Real.exp θ * gr cs χ ω (Real.exp θ)⁻¹ (x i) (y j) - (Real.exp θ)⁻¹ * gr cs χ ω (Real.exp θ) (x i) (y j)) * e2 + (DP M LL).det.eval (2 * Real.cosh θ) * (gr cs χ ω (Real.exp θ)⁻¹ (x i) (y j) - gr cs χ ω (Real.exp θ) (x i) (y j)) * hzi
    · rw [neg_mul, (hvc i j).1]; field_simp; ring
    · rw [(hvd i j).2]; field_simp
  have hdm : (Matrix.fromBlocks Bcc ((X : ℝ[X]) • Bcd + Acd) (-Acc) Bcd).det.eval (2 * Real.cosh θ) = ((Matrix.fromBlocks Bcc ((X : ℝ[X]) • Bcd + Acd) (-Acc) Bcd).map (evalRingHom (2 * Real.cosh θ))).det := by
    rw [← coe_evalRingHom, RingHom.map_det]; rfl
  rw [eval_mul, eval_mul, eval_mul, eval_pow, eval_C, hdm, hmat, Matrix.det_smul, hbig, ← hS, Fintype.card_sum]
  set n := Fintype.card B
  rw [← hdet] at q
  set δ := (DP M LL).det.eval (2 * Real.cosh θ)
  set g1 := (Matrix.of fun i j => gr cs χ ω (Real.exp θ) (x i) (x j) : Matrix B B ℝ).det
  set g2 := (Matrix.of fun i j => gr cs χ ω (Real.exp θ)⁻¹ (x i) (x j) : Matrix B B ℝ).det
  have hu : (-(Real.exp θ ^ (LL - 1))) ^ n * (-((Real.exp θ)⁻¹ ^ (LL - 1))) ^ n = 1 := by
    rw [← mul_pow, neg_mul_neg, ← mul_zpow, hzi, one_zpow, one_pow]
  have h2 : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  have hgg : δ * (g2 * g1) = (-1) ^ n := by
    have : g1 * g2 * ((-1) ^ n * δ) = 1 := by rw [← q, ← hu, ← d1, ← d2]; ring
    linear_combination (-1) ^ n * this - δ * g1 * g2 * h2
  have hwn : (2 * Real.sinh θ) ^ n ≠ 0 := pow_ne_zero _ hw
  rw [← e3, mul_pow, inv_pow, pow_add (2 * Real.sinh θ)]
  field_simp
  linear_combination G.det * P.eval (2 * Real.cosh θ) * δ ^ (n + n) * hgg

include hM hω in

theorem thm15 {𝒜 ℬ : (B →₀ ℝ) → (B →₀ ℝ) → RatFunc ℝ} (hAB : IsAB χ 𝒜 ℬ) {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {P : ℝ[X]} (hP : MoPoly χ a a' P) :
    ι P = ι (C ((-1) ^ Fintype.card B * ((FANDET.ori a * FANDET.ori a' : SignType) : ℝ))) * (DR M LL).det * (Mat15 𝒜 ℬ a a').det := by
  classical
  have hδ := DP_ne cs χ hM hω
  have hm := FANCHAR.mem_ap cs χ ha
  have hm' := FANCHAR.mem_ap cs χ ha'
  obtain ⟨G, hG, -⟩ := ((unitProof_FANCHAR B W M cs hM χ).1 a a' ha ha').1
  obtain ⟨hs, ho⟩ := prop1 cs χ hM hω ha ha' hG
  choose X1 Y1 h1 using fun i j => lifts cs χ hM (hm i) (hm j)
  choose X2 Y2 h2 using fun i j => lifts cs χ hM (hm i) (hm' j)
  have hp := poly15 cs χ hM hω ha ha' hG hP
    (Acc := Matrix.of fun i j => AP M LL ((X1 i j).1 - (Y1 i j).1) (X1 i j).2 (Y1 i j).2) (Bcc := Matrix.of fun i j => BP M LL ((X1 i j).1 - (Y1 i j).1) (X1 i j).2 (Y1 i j).2)
    (Acd := Matrix.of fun i j => AP M LL ((X2 i j).1 - (Y2 i j).1) (X2 i j).2 (Y2 i j).2) (Bcd := Matrix.of fun i j => BP M LL ((X2 i j).1 - (Y2 i j).1) (X2 i j).2 (Y2 i j).2)
    (fun i j => ⟨_, _, (h1 i j).1, (h1 i j).2.1, (h1 i j).2.2.1, (h1 i j).2.2.2, rfl, rfl⟩) (fun i j => ⟨_, _, (h2 i j).1, (h2 i j).2.1, (h2 i j).2.2.1, (h2 i j).2.2.2, rfl, rfl⟩)
  have hι : ι (DP M LL).det ≠ 0 := fun h => hδ ((map_eq_zero_iff ι (IsFractionRing.injective ℝ[X] (RatFunc ℝ))).1 h)
  have hM15 : Mat15 𝒜 ℬ a a' = (ι (DP M LL).det)⁻¹ • (Matrix.fromBlocks (Matrix.of fun i j => BP M LL ((X1 i j).1 - (Y1 i j).1) (X1 i j).2 (Y1 i j).2)
      ((X : ℝ[X]) • (Matrix.of fun i j => BP M LL ((X2 i j).1 - (Y2 i j).1) (X2 i j).2 (Y2 i j).2) + Matrix.of fun i j => AP M LL ((X2 i j).1 - (Y2 i j).1) (X2 i j).2 (Y2 i j).2)
      (-Matrix.of fun i j => AP M LL ((X1 i j).1 - (Y1 i j).1) (X1 i j).2 (Y1 i j).2) (Matrix.of fun i j => BP M LL ((X2 i j).1 - (Y2 i j).1) (X2 i j).2 (Y2 i j).2)).map ι := by
    unfold Mat15
    rw [Matrix.fromBlocks_map, Matrix.fromBlocks_smul]
    have k1 := fun i j => hAB _ (hm i) _ (hm j) _ _ (h1 i j).1 (h1 i j).2.1 (h1 i j).2.2.1 (h1 i j).2.2.2
    have k2 := fun i j => hAB _ (hm i) _ (hm' j) _ _ (h2 i j).1 (h2 i j).2.1 (h2 i j).2.2.1 (h2 i j).2.2.2
    congr 1 <;> ext i j <;> simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.of_apply, smul_eq_mul, map_add, map_mul, map_neg]
    · rw [(k1 i j).2, frac cs χ (k := 0) hδ]; rfl
    · rw [(k2 i j).2, (k2 i j).1, frac cs χ (k := 0) hδ, frac cs χ (k := 0) hδ, RatFunc.algebraMap_X]; unfold AP BP; ring
    · rw [(k1 i j).1, frac cs χ (k := 0) hδ]; unfold AP; ring
    · rw [(k2 i j).2, frac cs χ (k := 0) hδ]; rfl
  have hp2 := congrArg ι hp
  rw [map_mul, map_mul, map_mul, map_pow, RingHom.map_det ι (Matrix.fromBlocks _ _ _ _)] at hp2
  rw [hM15, Matrix.det_smul, Fintype.card_sum, show (DR M LL).det = ι (DP M LL).det from (RingHom.map_det ι (DP M LL)).symm, inv_pow, ← ho]
  have hsq : G.det * G.det = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have h3 : ((-1 : ℝ) ^ Fintype.card B * G.det) * ((-1) ^ Fintype.card B * G.det) = 1 := by
    have h2 : ((-1 : ℝ) ^ Fintype.card B) * (-1) ^ Fintype.card B = 1 := by rw [← mul_pow]; norm_num
    linear_combination G.det * G.det * h2 + hsq
  have h4 : ι (C ((-1) ^ Fintype.card B * G.det)) * ι (C ((-1) ^ Fintype.card B * G.det)) = 1 := by rw [← map_mul, ← map_mul, h3, map_one, map_one]
  have hpow : ι (DP M LL).det ^ (Fintype.card B + Fintype.card B) ≠ 0 := pow_ne_zero _ hι
  refine mul_left_cancel₀ hpow ?_
  rw [RingHom.mapMatrix_apply] at hp2
  calc ι (DP M LL).det ^ (Fintype.card B + Fintype.card B) * ι P = ι (C ((-1) ^ Fintype.card B * G.det)) * (ι (C ((-1) ^ Fintype.card B * G.det)) * ι (DP M LL).det ^ (Fintype.card B + Fintype.card B) * ι P) := by
        linear_combination -(ι (DP M LL).det ^ (Fintype.card B + Fintype.card B) * ι P) * h4
    _ = _ := by rw [← hp2]; field_simp

include hM in
/-- (16): `det D(m) = ∏_e (z^L + z^(-L) + 2 cos(2πe/h))` over the exponents -/
theorem form16 {e : B → ℕ} (he : MOPOLY.IsExps χ e) : (DP M LL).det = ∏ i, (Chebyshev.C ℝ LL + C (2 * Real.cos (2 * Real.pi * e i / χ.order))) := by
  have h1 : DP M LL = Chebyshev.C ℝ LL • 1 - MOPOLY.pm (Gam M) (C 2 - X * X) := by
    unfold DP MOPOLY.pm
    rw [map_sub, map_mul, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, ← neg_sub (Gam M * Gam M), map_neg, sub_neg_eq_add]; rfl
  rw [h1, MOPOLY.det_pm MOPOLY.gam_herm (MOPOLY.cp_G cs χ hM he)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [sub_eq_add_neg, ← C_neg]
  congr 2
  simp only [eval_sub, eval_mul, eval_C, eval_X]
  rw [show 2 * Real.pi * (e i : ℝ) / χ.order = 2 * (Real.pi * e i / χ.order) by ring, Real.cos_two_mul]; ring
end ThmD
end PartJ
end MOALLPAIRS

/-! ### part K -/
namespace MOALLPAIRS
section PartK
open F1 F16 F74 FANCHAR Polynomial
open HXT41 (levIdx)
open FANPLACE (Pl dd ll ip Gm Fam)
open FANPERRON (Gam)
open MOPOLY (At MoPoly Labels sl IsAcy)

section Spec
variable {B : Type} [Fintype B] [DecidableEq B] {Γ V : Matrix B B ℝ} {μ : B → ℝ}

theorem spec_aeval (h1 : V.transpose * V = 1) (h2 : Γ * V.transpose = V.transpose * Matrix.diagonal μ) (p : ℝ[X]) :
    aeval Γ p = V.transpose * Matrix.diagonal (fun i => p.eval (μ i)) * V := by
  have key : aeval Γ p * V.transpose = V.transpose * Matrix.diagonal (fun i => p.eval (μ i)) := by
    induction p using Polynomial.induction_on with
    | C a =>
      rw [aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul]
      ext i j; simp [Matrix.mul_diagonal, mul_comm]
    | add p q hp hq =>
      rw [map_add, add_mul, hp, hq, ← mul_add, Matrix.diagonal_add]; simp
    | monomial n a ih =>
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X, mul_assoc, h2, ← mul_assoc, ih, mul_assoc, Matrix.diagonal_mul_diagonal]; simp [mul_assoc]
  rw [← key, mul_assoc, h1, mul_one]

/-- two functions with the same multiset of values differ by a permutation -/
theorem perm_of_map {f g : B → ℝ} (h : Finset.univ.val.map f = Finset.univ.val.map g) : ∃ σ : Equiv.Perm B, ∀ i, f i = g (σ i) := by
  classical
  have hc : ∀ c, Fintype.card {i // f i = c} = Fintype.card {i // g i = c} := fun c => by
    have h1 := congrArg (Multiset.count c) h
    rw [Multiset.count_map, Multiset.count_map] at h1
    rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_def, Finset.card_def, Finset.filter_val, Finset.filter_val]
    simpa only [eq_comm] using h1
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hc c), fun i => (Equiv.ofFiberEquiv_map _ i).symm⟩
end Spec

section Thm11
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)
variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {z : ℝ} (hz : z ≠ 0) (hz1 : z ^ 2 ≠ 1)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "LL" => ((χ.order : ℤ) + 2)

include hM in
/-- there are exponents with an orthonormal basis of eigenvectors of `Γ` -/
theorem eig_exists : ∃ e v, MOPOLY.IsExps χ e ∧ IsEig cs χ e v := by
  classical
  obtain ⟨e, he⟩ := MOPOLY.exps_exist cs χ hM
  have hH := MOPOLY.gam_herm (M := M)
  have h1 := MOPOLY.cp_G cs χ hM he
  have h2 := hH.charpoly_eq
  have h3 : ∀ f : B → ℝ, (∏ i, (X - C (f i)) : ℝ[X]).roots = Finset.univ.val.map f := fun f => by
    have := Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map f)
    rw [Multiset.map_map] at this; exact this
  have h4 : Finset.univ.val.map hH.eigenvalues = Finset.univ.val.map fun i => 2 * Real.cos (Real.pi * e i / χ.order) := by
    rw [← h3, ← h3, ← h1, h2]; rfl
  obtain ⟨σ, hσ'⟩ := perm_of_map h4
  have hσ : hH.eigenvalues = (fun i => 2 * Real.cos (Real.pi * e i / χ.order)) ∘ σ := funext hσ'
  refine ⟨e ∘ σ, fun p i => hH.eigenvectorBasis p i, ⟨fun i => he.1 _, ?_⟩, fun p q => ?_, fun p i => ?_⟩
  · rw [he.2]; exact (Equiv.prod_comp σ fun i => (X - C (Complex.exp (2 * Real.pi * Complex.I / (χ.order : ℂ)) ^ e i))).symm
  · have := orthonormal_iff_ite.1 hH.eigenvectorBasis.orthonormal p q
    rw [← this, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  · have h5 := congrFun (hH.mulVec_eigenvectorBasis p) i
    have h6 := congrFun hσ p
    simp only [Function.comp] at h6 ⊢
    rw [← h6]; simpa [Matrix.mulVec, dotProduct] using h5

include hM hω hz hz1 in
/-- (11): the closed form of `g` in the exponents -/
theorem thm11 {e : B → ℕ} (he : ∀ i, 1 ≤ e i ∧ e i < χ.order) {v : B → B → ℝ} (hv : IsEig cs χ e v) {x y : ℤ × B} (hx : Pl χ x) (hy : Pl χ y) (h0 : 1 ≤ x.1 - y.1) (h1 : x.1 - y.1 ≤ LL) :
    gr cs χ ω z x y = ∑ p, v p x.2 * v p y.2 *
      (z ^ (x.1 - y.1 - 1) * (Real.sin (((x.1 - y.1 - 1 : ℤ) : ℝ) * (Real.pi * e p / χ.order)) / Real.sin (Real.pi * e p / χ.order)) +
        z ^ (x.1 - y.1 - 1 + LL) * (Real.sin (((x.1 - y.1 - 3 : ℤ) : ℝ) * (Real.pi * e p / χ.order)) / Real.sin (Real.pi * e p / χ.order))) /
      (1 + 2 * z ^ LL * Real.cos (2 * Real.pi * e p / χ.order) + z ^ (2 * LL)) := by
  classical
  have hh := MOPOLY.ord_pos cs χ
  have hh' : (0 : ℝ) < χ.order := by exact_mod_cast hh
  set V : Matrix B B ℝ := Matrix.of v with hVd
  set μ : B → ℝ := fun p => 2 * Real.cos (Real.pi * e p / χ.order) with hμ
  have hV1 : V * V.transpose = 1 := by ext p q; rw [Matrix.mul_apply, Matrix.one_apply]; exact hv.1 p q
  have hV2 : V.transpose * V = 1 := mul_eq_one_comm.1 hV1
  have hG : Gam M * V.transpose = V.transpose * Matrix.diagonal μ := by
    ext i p; rw [Matrix.mul_apply, Matrix.mul_diagonal, Matrix.transpose_apply, mul_comm]; exact hv.2 p i
  have hs : ∀ p, Real.sin (Real.pi * e p / χ.order) ≠ 0 := fun p => by
    have h2 : (1 : ℝ) ≤ e p := by exact_mod_cast (he p).1
    have h3 : (e p : ℝ) < χ.order := by exact_mod_cast (he p).2
    refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    rw [div_lt_iff₀ hh']; exact mul_lt_mul_of_pos_left h3 Real.pi_pos
  set c := z ^ LL + z ^ (-LL) with hc
  set d : B → ℝ := fun p => c + (μ p * μ p - 2) with hd
  have hDm : Dm M c = V.transpose * Matrix.diagonal d * V := by
    have h2 := spec_aeval hV2 hG (C c + (X * X - C 2))
    rw [map_add, map_sub, map_mul, aeval_X, aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h2
    unfold Dm; rw [h2]; congr 3; funext p; simp [hd]
  have hne := Dm_ne cs χ hM hω hz hz1
  rw [← hc] at hne
  have hdn : ∀ p, d p ≠ 0 := by
    rw [hDm, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hne
    exact fun p => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul (left_ne_zero_of_mul hne)) p (Finset.mem_univ p)
  have hinv : ∀ k : ℤ, (Dm M c)⁻¹ * brG M k = V.transpose * Matrix.diagonal (fun p => (Chebyshev.S ℝ (k - 1)).eval (μ p) / d p) * V := fun k => by
    have h2 : Dm M c * (V.transpose * Matrix.diagonal (fun p => (Chebyshev.S ℝ (k - 1)).eval (μ p) / d p) * V) = brG M k := by
      unfold brG
      rw [spec_aeval hV2 hG, hDm]
      calc _ = V.transpose * Matrix.diagonal d * (V * V.transpose) * Matrix.diagonal (fun p => (Chebyshev.S ℝ (k - 1)).eval (μ p) / d p) * V := by simp only [mul_assoc]
        _ = _ := by
          rw [hV1, mul_one, mul_assoc V.transpose, Matrix.diagonal_mul_diagonal]; congr 3; funext p; exact mul_div_cancel₀ _ (hdn p)
    rw [← h2, ← mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hne), one_mul]
  have hent : ∀ (k : ℤ) i j, ((Dm M c)⁻¹ * brG M k) i j = ∑ p, v p i * v p j * ((Real.sin ((k : ℝ) * (Real.pi * e p / χ.order)) / Real.sin (Real.pi * e p / χ.order)) / d p) := fun k i j => by
    rw [hinv, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    have h2 : (Chebyshev.S ℝ (k - 1)).eval (μ p) = Real.sin ((k : ℝ) * (Real.pi * e p / χ.order)) / Real.sin (Real.pi * e p / χ.order) := by
      rw [eq_div_iff (hs p)]
      have := Chebyshev.S_two_mul_real_cos (Real.pi * e p / χ.order) (k - 1)
      push_cast at this; rw [sub_add_cancel] at this; exact this
    rw [h2, hVd]; simp only [Matrix.of_apply]; ring
  rw [thm10 cs χ hM hω hz hz1 hx hy h0 h1, ← hc, hent, hent, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hzL : z ^ LL ≠ 0 := zpow_ne_zero _ hz
  have hden : 1 + 2 * z ^ LL * Real.cos (2 * Real.pi * e p / χ.order) + z ^ (2 * LL) = z ^ LL * d p := by
    have h2 : z ^ (2 * LL) = z ^ LL * z ^ LL := by rw [← zpow_add₀ hz]; congr 1; ring
    have h3 : z ^ LL * z ^ (-LL) = 1 := by rw [← zpow_add₀ hz, add_neg_cancel, zpow_zero]
    rw [hd, hc, hμ, h2]; simp only
    rw [show 2 * Real.pi * (e p : ℝ) / χ.order = 2 * (Real.pi * e p / χ.order) by ring, Real.cos_two_mul]
    linear_combination -h3
  have e1 : z ^ (x.1 - y.1 - 1 - LL) * z ^ LL = z ^ (x.1 - y.1 - 1) := by rw [← zpow_add₀ hz]; congr 1; ring
  have e2 : z ^ (x.1 - y.1 - 1 + LL) = z ^ (x.1 - y.1 - 1) * z ^ LL := zpow_add₀ hz _ _
  rw [hden, e2, ← e1, eq_div_iff (mul_ne_zero hzL (hdn p))]
  have hdp := hdn p
  field_simp
end Thm11
end PartK
end MOALLPAIRS

namespace MOALLPAIRS
section Final
open F1 F16 F74 FANCHAR Polynomial
open FANPLACE (Pl dd ll ip Gm)
open FANPERRON (Gam)
open MOPOLY (At MoPoly IsExps)
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)
local notation "LL" => ((χ.order : ℤ) + 2)

include hM in
theorem proof_P1 : StP1 cs χ := fun a a' ha ha' G hG => by
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  exact prop1 cs χ hM hω ha ha' hG

include hM in
theorem proof_E : StE cs χ := by
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  refine ⟨fun a ha => ?_, fun a a' k ha ha' hk G G' hG hG' => ?_⟩
  · obtain ⟨k, hk, hkL⟩ := k_exists cs χ hM hω ha
    exact ⟨k, hk, hkL, fun k' h => k_unique cs χ hM h hk⟩
  · obtain ⟨k', hk', hkL⟩ := k_exists cs χ hM hω ha
    obtain rfl := k_unique cs χ hM hk hk'
    exact ⟨law17 cs χ hM hω ha ha' hk hkL hG hG', fun P Q hP hQ => law18 cs χ hM hω ha ha' hk hkL hG hP hQ, fun s hs => trans_kC cs χ hM hω ha ha' hk hkL hG hG' hs⟩

include hM in
theorem e_win {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a a' G) {z : ℝ} {e : B → ℤ × B → ℝ} (he : IsE χ a z e) (i j : B) (x : ℤ × B) (hx : At χ (a' j) x) :
    e i x = Gz G (Eab χ a a') z i j := by
  obtain ⟨y', x', h1, h2, h3⟩ := win_exp cs χ hM ha ha' hG j
  rw [e_lab cs χ hM ha he i (a' j) (FANCHAR.mem_ap cs χ ha' j) x y' hx h1, he y' h1.1 x' (fun l => ⟨(h2 l).1, (h2 l).2.1, (h2 l).2.2.1⟩) (fun l => G l j) h3 i, ← (h2 i).2.2.2]
  rfl

include hM in
theorem proof_A : StA cs χ := fun a ha z hz => by
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨e, he⟩ := e_exists cs χ hM ha z
  refine ⟨e, he, fun e' he' i x hx => ?_, fun i => e_lab cs χ hM ha he i, fun a' ha' G hG i j x hx => e_win cs χ hM ha ha' hG he i j x hx, fun i j x hx => e_cl cs χ hM ha he hx, fun x hx i => thmA cs χ hM hω hz ha he hx i⟩
  obtain ⟨y, hy⟩ := win cs χ hM ha (x.1 - χ.order)
  obtain ⟨c, hc⟩ := co_ex cs χ hM ha (inwin_of cs χ hy) (dd χ x)
  have hy' : ∀ i, At χ (a i) (y i) ∧ x.1 - χ.order ≤ (y i).1 ∧ (y i).1 ≤ x.1 + 1 := fun i => ⟨(hy i).1, (hy i).2.1, by have := (hy i).2.2; linarith⟩
  rw [he' x hx y hy' c hc i, he x hx y hy' c hc i]

include hM in
/-- the blocks of any inverse of the mesh matrix are the blocks of the closed form -/
theorem blk_eq {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {z : ℝ} (hz : z ≠ 0) (hz1 : z ^ 2 ≠ 1) {g : ℤ × B → ℤ × B → ℝ} (hg : IsGreen χ z g) {x y : B → ℤ × B} (hx : ∀ i, Pl χ (x i)) (hy : ∀ i, Pl χ (y i)) :
    gBlk g x y = Matrix.of fun i j => gr cs χ ω z (x i) (y j) := by
  ext i j; exact green_unique cs χ hM hω hz hz1 hg _ _ (hx i) (hy j)

include hM in
theorem proof_B : StB cs χ := fun z hz hz1 => by
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  refine ⟨⟨_, gr_green cs χ hM hω hz hz1, fun g' hg' => green_unique cs χ hM hω hz hz1 hg'⟩, fun g hg a a' ha ha' G hG x y hx hy => ?_⟩
  have px := fun i => (hx i).1
  have py := fun i => (hy i).1
  have pm : ∀ i, Pl χ (mn x i) := fun i => pl_m2 cs χ (px i)
  rw [blk_eq cs χ hM hω hz hz1 hg px px, blk_eq cs χ hM hω hz hz1 hg px py, blk_eq cs χ hM hω hz hz1 hg px pm, blk_eq cs χ hM hω hz hz1 hg py pm]
  have d1 : (Matrix.of fun i j => gr cs χ ω z (x i) (x j) : Matrix B B ℝ).det ≠ 0 := fun h => by
    have := det13 cs χ hM hω hz hz1 ha hx
    rw [h, zero_mul] at this
    exact pow_ne_zero _ (neg_ne_zero.2 (zpow_ne_zero _ hz)) this.symm
  have d2 : (Matrix.of fun i j => gr cs χ ω z (x i) (mn x j) : Matrix B B ℝ).det ≠ 0 := fun h => by
    have : (Matrix.of fun i j => gr cs χ ω z (x i) (mn x j) : Matrix B B ℝ).det * Qz cs χ z = z ^ Fintype.card B := det_ck cs χ hM hω hz hz1 ha hx
    rw [h, zero_mul] at this
    exact pow_ne_zero _ hz this.symm
  refine ⟨⟨d1, ?_⟩, d2, ?_⟩
  · have h := thmB cs χ hM hω hz hz1 ha ha' hG hx hy
    have e : (Matrix.of fun i j => z ^ (-Eab χ a a' i j) * G i j : Matrix B B ℝ) = Gz G (Eab χ a a') z⁻¹ := by ext i j; simp only [Gz, Matrix.of_apply, inv_zpow']
    rw [e, ← Matrix.mul_smul, ← h, ← mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 d1), one_mul]
  · obtain ⟨e, he⟩ := e_exists cs χ hM ha z
    obtain ⟨f1, f2⟩ := form5 cs χ hM hω hz hz1 ha ha' hG hx hy he
    have f1' : (Matrix.of fun i j => gr cs χ ω z (x i) (mn x j) : Matrix B B ℝ) * (Matrix.of fun j i => msh M z (e i) (mn x j)) = z • (1 : Matrix B B ℝ) := f1
    have hS : (Matrix.of fun j i => msh M z (e i) (mn x j) : Matrix B B ℝ) = z • (Matrix.of fun i j => gr cs χ ω z (x i) (mn x j) : Matrix B B ℝ)⁻¹ := by
      rw [← mul_one (Matrix.of fun i j => gr cs χ ω z (x i) (mn x j) : Matrix B B ℝ)⁻¹, ← Matrix.mul_smul, ← f1', ← mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 d2), one_mul]
    rw [← Matrix.mul_smul, ← hS]; exact f2

include hM in
theorem proof_C : StC cs χ := by
  obtain ⟨ω0, hω0⟩ := F9.Glue.exists_isFundamentalWeights cs
  refine ⟨fun b1 h1 b2 h2 => lifts cs χ hM h1 h2, eig_exists cs χ hM, fun z hz hz1 => ⟨Az_unit cs χ hz hz1, Dm_ne cs χ hM hω0 hz hz1, fun g hg => ?_⟩⟩
  have hQ := Q_ne cs χ hM hω0 hz hz1
  refine ⟨fun ω hω => ⟨fun x y hx hy h0 h1 => ?_, fun x y hx hy h0 h1 => ?_, fun a ha i j x y hx hy h0 h1 => ?_⟩, fun x y hx hy h0 h1 => ?_, fun e v he hv x y hx hy h0 h1 => ?_, hQ, form12 cs χ hz hM hω0, fun a ha x hx => ?_⟩
  · rw [green_unique cs χ hM hω hz hz1 hg x y hx hy, gr_eq cs χ (n := 0) (by linarith) (by linarith), dk_zero, zero_mul, add_zero]
  · rw [green_unique cs χ hM hω hz hz1 hg x y hx hy, gr9 cs χ hz hz1 hy h0 h1]
  · rw [green_unique cs χ hM hω hz hz1 hg x y hx.1 hy.1, gr_cl cs χ hM hω hz hz1 ha hx hy (by linarith) (by have := MOPOLY.Lpos cs χ; linarith)]
  · rw [green_unique cs χ hM hω0 hz hz1 hg x y hx hy, thm10 cs χ hM hω0 hz hz1 hx hy h0 h1]
  · rw [green_unique cs χ hM hω0 hz hz1 hg x y hx hy, thm11 cs χ hM hω0 hz hz1 he.1 hv hx hy h0 h1]
  have px := fun i => (hx i).1
  have pm : ∀ i, Pl χ (mn x i) := fun i => pl_m2 cs χ (px i)
  refine ⟨?_, fun g' hg' => ?_, fun e he => ?_⟩
  · rw [blk_eq cs χ hM hω0 hz hz1 hg px px, eq_div_iff hQ, det13 cs χ hM hω0 hz hz1 ha hx, neg_pow]
  · have hz' := inv_ne_zero hz
    have h := det13 cs χ hM hω0 hz' (inv1 hz1) ha hx
    rw [blk_eq cs χ hM hω0 hz' (inv1 hz1) hg' px px, eq_div_iff hQ]
    rw [form12 cs χ hz hM hω0, neg_pow] at h
    have h2 : ((-1 : ℝ) ^ Fintype.card B) * (-1) ^ Fintype.card B = 1 := by rw [← mul_pow]; norm_num
    have h3 : (z ^ (-LL)) ^ Fintype.card B * (z ^ LL) ^ Fintype.card B = 1 := by rw [← mul_pow, ← zpow_add₀ hz, neg_add_cancel, zpow_zero, one_pow]
    have h4 : (z⁻¹ ^ (LL - 1)) ^ Fintype.card B * (z ^ LL) ^ Fintype.card B = z ^ Fintype.card B := by
      rw [← mul_pow, inv_zpow', ← zpow_add₀ hz, show -(LL - 1) + LL = 1 by ring, zpow_one]
    set d := (Matrix.of fun i j => gr cs χ ω0 z⁻¹ (x i) (x j) : Matrix B B ℝ).det
    set s := (-1 : ℝ) ^ Fintype.card B
    set u := (z ^ (-LL)) ^ Fintype.card B
    set v := (z ^ LL) ^ Fintype.card B
    linear_combination (s * v) * h + (z⁻¹ ^ (LL - 1)) ^ Fintype.card B * v * h2 + h4 - d * Qz cs χ z * u * v * h2 - d * Qz cs χ z * h3
  · obtain ⟨G, hG, -⟩ := ((unitProof_FANCHAR B W M cs hM χ).1 a a ha ha).1
    obtain ⟨f1, -⟩ := form5 cs χ hM hω0 hz hz1 ha ha hG hx hx he
    have f1' : (Matrix.of fun i j => gr cs χ ω0 z (x i) (mn x j) : Matrix B B ℝ) * (Matrix.of fun j i => msh M z (e i) (mn x j)) = z • (1 : Matrix B B ℝ) := f1
    have d1 : (Matrix.of fun i j => gr cs χ ω0 z (x i) (mn x j) : Matrix B B ℝ).det * Qz cs χ z = z ^ Fintype.card B := det_ck cs χ hM hω0 hz hz1 ha hx
    have d2 : (Matrix.of fun i j => gr cs χ ω0 z (x i) (mn x j) : Matrix B B ℝ).det ≠ 0 := fun h => by
      rw [h, zero_mul] at d1; exact pow_ne_zero _ hz d1.symm
    rw [blk_eq cs χ hM hω0 hz hz1 hg px pm]
    refine ⟨?_, mul_left_cancel₀ d2 ?_⟩
    · rw [← mul_one (Matrix.of fun i j => gr cs χ ω0 z (x i) (mn x j) : Matrix B B ℝ)⁻¹, ← Matrix.mul_smul, ← f1', ← mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 d2), one_mul]
    · rw [← Matrix.det_mul, f1', Matrix.det_smul, Matrix.det_one, mul_one, d1]

include hM in
theorem proof_D : StD cs χ := by
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  refine ⟨ab_exists cs χ hM hω, fun h => DP_ne cs χ hM hω ?_, fun 𝒜 ℬ h a a' ha ha' P hP => thm15 cs χ hM hω h ha ha' hP, MOPOLY.exps_exist cs χ hM, fun e he => form16 cs χ hM he⟩
  have e1 : (DR M LL).det = ι (DP M LL).det := (RingHom.map_det ι (DP M LL)).symm
  rw [e1] at h
  exact (map_eq_zero_iff ι (IsFractionRing.injective ℝ[X] (RatFunc ℝ))).1 h
end Final

theorem unitProof_MOALLPAIRS : UNIT_MOALLPAIRS := fun _ _ _ _ _ _ _ cs hM χ => ⟨proof_P1 cs χ hM, proof_E cs χ hM, proof_A cs χ hM, proof_B cs χ hM, proof_C cs χ hM, proof_D cs χ hM⟩
end MOALLPAIRS
