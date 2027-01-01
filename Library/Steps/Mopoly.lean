/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic
public import Library.Steps.Fancone
public import Library.Steps.Ftcut
public import Library.Steps.Ftrho
public import Library.Steps.Fantwo
public import Library.Steps.Ftacy
public import Library.Steps.Fanperron

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.all false

namespace MOPOLY
section Statement
open F1 F16 F74 FANCHAR Polynomial
open HXT41 (levIdx)
open FANPLACE (Pl dd ll ip Gm)
open FANPERRON (Gam)

section Defs
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- The place `x` is a lift of the label `b`: for some `m`, `x` has the time of the lift number `m` of `b` and `d_x = c_0 (-c_1 c_0)^m b`. -/
def At (χ : Bicolouring cs) (b : B →₀ ℝ) (x : ℤ × B) : Prop :=
  Pl χ x ∧ ∃ m : ℤ, x.1 = time χ b m ∧ dd χ x = F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (lft χ m b)

/-- `P` is the polynomial `det(m - Mo)` of the pair of clusters that `a` and `a'` list, `Mo = Up + Dn`. -/
def MoPoly (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (P : ℝ[X]) : Prop :=
  ∀ G : Matrix B B ℝ, IsWindow χ a a' G → ∀ U D : Module.End ℝ (cutSeq χ a a' G), IsUp χ a a' G U → IsDn χ a a' G D →
    ∀ m : ℝ, LinearMap.det (m • (1 : Module.End ℝ (cutSeq χ a a' G)) - (U + D)) = P.eval m

/-- The times `t` of an acyclic set `{(t_i, i)}`: each `(t_i, i)` is a place, and the times of two neighbours in the diagram differ by one. -/
def IsAcy (χ : Bicolouring cs) (t : B → ℤ) : Prop := (∀ i, Pl χ (t i, i)) ∧ FTACY.IsHeight M t

/-- `a` lists the labels of the places `y`. -/
def Labels (χ : Bicolouring cs) (a : B → B →₀ ℝ) (y : B → ℤ × B) : Prop := ∀ j, a j ∈ aPos cs ∧ At χ (a j) (y j)

/-- The time of the place over the node `j` in the slice `S_r`: the one of `r`, `r + 1` with the parity of the colour of `j`. -/
def sl (χ : Bicolouring cs) (r : ℤ) (j : B) : ℤ := if χ.colour j = decide (r % 2 = 1) then r else r + 1

/-- The colouring seen from the slice `S_r`: `false` on the class `I_r`, `true` on the class `I_(r+1)`. For `r = 0` it is the colouring itself. -/
def cr (χ : Bicolouring cs) (r : ℤ) (j : B) : Bool := if χ.colour j = decide (r % 2 = 1) then false else true

/-- `e` lists the exponents of `W` with multiplicity: the eigenvalues of `γ = c_0 c_1` are the numbers `exp(2πi/h)^(e_i)` with `1 ≤ e_i ≤ h - 1`. -/
def IsExps (χ : Bicolouring cs) (e : B → ℕ) : Prop :=
  (∀ i, 1 ≤ e i ∧ e i < χ.order) ∧
    (LinearMap.charpoly (F16.CoxeterSystem.geometricRepresentation cs (FANPLACE.gam χ))).map (algebraMap ℝ ℂ) = ∏ i, (X - C (Complex.exp (2 * Real.pi * Complex.I / (χ.order : ℂ)) ^ e i))

/-- `u_e = sin(Tπe/h) / sin(πe/h)` -/
noncomputable def uu (χ : Bicolouring cs) (T e : ℕ) : ℝ := Real.sin (T * Real.pi * e / χ.order) / Real.sin (Real.pi * e / χ.order)

/-- the number of the exponents equal to `h/2` -/
noncomputable def zz (χ : Bicolouring cs) (e : B → ℕ) : ℕ := (Finset.univ.filter fun i => 2 * e i = χ.order).card
end Defs

/-- `P` has a root that is not real -/
def HasNonreal (P : ℝ[X]) : Prop := ∃ z : ℂ, (P.map (algebraMap ℝ ℂ)).IsRoot z ∧ z.im ≠ 0

/-- the number of the roots of `P` in `ℂ` that are not real, counted with multiplicity -/
noncomputable def nonrealCount (P : ℝ[X]) : ℕ := ((P.map (algebraMap ℝ ℂ)).roots.filter fun z => z.im ≠ 0).card

section DefsB
variable {B : Type} [Fintype B] [DecidableEq B]

/-- the number of the nodes of the class `I_0` or `I_1` -/
def nI (c : B → Bool) (v : Bool) : ℕ := (Finset.univ.filter fun i => c i = v).card

/-- The matrix `N` of an acyclic set with the times `t`: `N_ji = Γ_ij` if `t_j = t_i + 1`, and `0` otherwise. -/
noncomputable def Na (M : CoxeterMatrix B) (t : B → ℤ) : Matrix B B ℝ := Matrix.of fun j i => if t j = t i + 1 then Gam M i j else 0

/-- `M = -(1 - N)(1 - N^T)^(-1)` -/
noncomputable def Ma (M : CoxeterMatrix B) (t : B → ℤ) : Matrix B B ℝ := -((1 - Na M t) * (1 - (Na M t).transpose)⁻¹)

/-- a real matrix as a matrix of constant polynomials -/
noncomputable def cm (A : Matrix B B ℝ) : Matrix B B ℝ[X] := A.map C

/-- `q = 1 - m N^T + (N^T)^2` -/
noncomputable def qa (M : CoxeterMatrix B) (t : B → ℤ) : Matrix B B ℝ[X] := 1 - (X : ℝ[X]) • cm (Na M t).transpose + cm (Na M t).transpose * cm (Na M t).transpose

/-- `m² - 1 - m Γ + N N^T` -/
noncomputable def Pa (M : CoxeterMatrix B) (t : B → ℤ) : Matrix B B ℝ[X] := (X ^ 2 - 1 : ℝ[X]) • (1 : Matrix B B ℝ[X]) - (X : ℝ[X]) • cm (Gam M) + cm (Na M t) * cm (Na M t).transpose

/-- The matrices `(A_k, B_k)` over `ℝ[m]`: `A_0 = 1`, `B_0 = 0`, `A_(k+1) = -(m² - 1 - mΓ + N N^T) q⁻¹ A_k + (m - Γ) q⁻¹ B_k`, `B_(k+1) = -(m - Γ) q⁻¹ A_k + (1 - N N^T) q⁻¹ B_k`. -/
noncomputable def ABa (M : CoxeterMatrix B) (t : B → ℤ) : ℕ → Matrix B B ℝ[X] × Matrix B B ℝ[X]
  | 0 => (1, 0)
  | k + 1 =>
    (-(Pa M t * (qa M t)⁻¹ * (ABa M t k).1) + ((X : ℝ[X]) • (1 : Matrix B B ℝ[X]) - cm (Gam M)) * (qa M t)⁻¹ * (ABa M t k).2,
     -(((X : ℝ[X]) • (1 : Matrix B B ℝ[X]) - cm (Gam M)) * (qa M t)⁻¹ * (ABa M t k).1) + (1 - cm (Na M t) * cm (Na M t).transpose) * (qa M t)⁻¹ * (ABa M t k).2)
end DefsB

/-- `W` is any finite irreducible Coxeter system with any two-colouring of its diagram, `h = χ.order`, `st` is the opposition `i ↦ i*`. `[k]_m` is `Chebyshev.S ℝ (k - 1)`.
(0) Each place carries exactly one label; for two clusters `C`, `D` there is exactly one polynomial `P_(C,D)(m) = det(m - Mo)`; the exponents exist; the labels of an acyclic set of places form a cluster,
the slices `S_r` are acyclic, `S_(r+h+2)` has the labels of `S_r`, and the polynomial does not depend on the order in which the two clusters are listed. see the comments. -/
def UNIT_MOPOLY : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) →
    -- (0) the objects
    ((∀ x : ℤ × B, Pl χ x → ∃! b, b ∈ aPos cs ∧ At χ b x) ∧
      (∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → ∃! P : ℝ[X], MoPoly χ a a' P) ∧
      (∃ e : B → ℕ, IsExps χ e) ∧
      (∀ t : B → ℤ, IsAcy χ t → ∀ a : B → B →₀ ℝ, Labels χ a (fun i => (t i, i)) → Lists χ a) ∧
      (∀ r : ℤ, IsAcy χ (sl χ r)) ∧ cr χ 0 = χ.colour ∧
      (∀ (r : ℤ) (a : B → B →₀ ℝ), Labels χ a (fun i => (sl χ (r + ((χ.order : ℤ) + 2)) i, i)) ↔ Labels χ (fun i => a (st i)) (fun i => (sl χ r i, i))) ∧
      ∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → ∀ (s s' : B ≃ B) (P : ℝ[X]), MoPoly χ (fun i => a (s i)) (fun i => a' (s' i)) P ↔ MoPoly χ a a' P) ∧

    (∀ e : B → ℕ, IsExps χ e → ∀ (r : ℤ) (T : ℕ), T ≤ χ.order → ∀ a a' : B → B →₀ ℝ, Labels χ a (fun i => (sl χ r i, i)) → Labels χ a' (fun i => (sl χ (r + T) i, i)) →
      (Even T → MoPoly χ a a' (∏ i, (Chebyshev.S ℝ (T : ℤ) - C (uu χ T (e i)))) ∧
        MoPoly χ a a' (Chebyshev.S ℝ (T : ℤ) ^ zz χ e * ∏ i ∈ Finset.univ.filter (fun i => 2 * e i < χ.order), (Chebyshev.S ℝ (T : ℤ) ^ 2 - C (uu χ T (e i) ^ 2)))) ∧
      (Odd T → ∃ k l : ℕ, k + l = zz χ e ∧ k + nI (cr χ r) true = l + nI (cr χ r) false ∧
        MoPoly χ a a' (Chebyshev.S ℝ ((T : ℤ) + 1) ^ k * Chebyshev.S ℝ ((T : ℤ) - 1) ^ l *
          ∏ i ∈ Finset.univ.filter (fun i => 2 * e i < χ.order), (Chebyshev.S ℝ (T : ℤ) ^ 2 - C (uu χ T (e i) ^ 2))))) ∧

    (∀ (r : ℤ) (a a' : B → B →₀ ℝ), Labels χ a (fun i => (sl χ r i, i)) →
      (Labels χ a' (fun i => (sl χ (r + χ.order) i, i)) → MoPoly χ a a' (Chebyshev.S ℝ (χ.order : ℤ) ^ Fintype.card B)) ∧
      (Labels χ a' (fun i => (sl χ (r + 1) i, i)) → MoPoly χ a a' ((X ^ 2 - 1) ^ nI (cr χ r) false)) ∧
      (Labels χ a' (fun i => (sl χ (r + (χ.order - 1 : ℕ)) i, i)) →
        MoPoly χ a a' (Chebyshev.S ℝ (χ.order : ℤ) ^ nI (cr χ r) false * Chebyshev.S ℝ ((χ.order : ℤ) - 2) ^ nI (cr χ r) true)) ∧
      (Labels χ a' (fun i => (sl χ (r + (χ.order + 1 : ℕ)) i, i)) → MoPoly χ a a' (Chebyshev.S ℝ (χ.order : ℤ) ^ nI (cr χ r) true)) ∧
      (Labels χ a' (fun i => (sl χ (r + 2) i, i)) →
        (χ.order = 3 → Fintype.card B = 2 → MoPoly χ a a' (X ^ 2 * (X ^ 2 - 2))) ∧
        (χ.order = 4 → Fintype.card B = 3 → MoPoly χ a a' ((X ^ 2 - 1) * (X ^ 4 - 2 * X ^ 2 - 1))))) ∧

    (∀ (r : ℤ) (T : ℕ), T ≤ χ.order → ∀ a a' : B → B →₀ ℝ, Labels χ a (fun i => (sl χ r i, i)) → Labels χ a' (fun i => (sl χ (r + T) i, i)) →
      ∀ P : ℝ[X], MoPoly χ a a' P → (HasNonreal P ↔ 2 ≤ T ∧ T + 2 ≤ χ.order) ∧
        ∀ e : B → ℕ, IsExps χ e → nonrealCount P = 2 * ∑ i ∈ Finset.univ.filter (fun i => 2 * e i < χ.order),
          ((derivative (Chebyshev.S ℝ (T : ℤ))).roots.toFinset.filter fun ξ => |(Chebyshev.S ℝ (T : ℤ)).eval ξ| < |uu χ T (e i)|).card) ∧

    (∀ t : B → ℤ, IsAcy χ t → ∀ a : B → B →₀ ℝ, Labels χ a (fun i => (t i, i)) →
      (∀ a' : B → B →₀ ℝ, Labels χ a' (fun i => (t i + 2, i)) → MoPoly χ a a' (Pa M t).det) ∧
      (∀ b ∈ aPos cs, ∃! p : B × ℕ, At χ b (t p.1 + 2 * (p.2 : ℤ), p.1) ∧ t p.1 + 2 * (p.2 : ℤ) ≤ t (st p.1) + χ.order) ∧
      (∀ a' : B → B →₀ ℝ, Lists χ a' → ∀ (n : B → B) (k : B → ℕ), (∀ j, At χ (a' j) (t (n j) + 2 * (k j : ℤ), n j)) → (∀ j, t (n j) + 2 * (k j : ℤ) ≤ t (st (n j)) + χ.order) →
        (Matrix.of fun i j => (Ma M t ^ k j) i (n j) : Matrix B B ℝ).det ≠ 0 ∧
        ∃ P : ℝ[X], P.Monic ∧ MoPoly χ a a' P ∧ (Matrix.of fun i j => (ABa M t (k j)).1 i (n j) : Matrix B B ℝ[X]).det = C (Matrix.of fun i j => (Ma M t ^ k j) i (n j) : Matrix B B ℝ).det * P) ∧
      (∀ (k : ℕ) (a' : B → B →₀ ℝ), Labels χ a' (fun i => (t i + 2 * (k : ℤ), i)) → (∀ j, t j + 2 * (k : ℤ) ≤ t (st j) + χ.order) →
        MoPoly χ a a' (C ((-1) ^ (Fintype.card B * k)) * (ABa M t k).1.det))) ∧

    ((∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → Lists χ (fun i => Sphi χ (a i)) ∧ Lists χ (fun i => Sphi χ (a' i)) ∧
        ∀ P : ℝ[X], MoPoly χ (fun i => Sphi χ (a' i)) (fun i => Sphi χ (a i)) P ↔ MoPoly χ a a' P) ∧
      (∀ b ∈ aPos cs, ∀ x : ℤ × B, At χ b x → At χ (Sphi χ b) (-x.1, x.2)) ∧
      (∀ t : B → ℤ, IsAcy χ t → ∀ a : B → B →₀ ℝ, Labels χ a (fun i => (t i, i)) → IsAcy χ (fun i => -t i) ∧ Labels χ (fun i => Sphi χ (a i)) fun i => (-t i, i)) ∧
      ∀ t t' : B → ℤ, IsAcy χ t → IsAcy χ t' → ∀ s : B ≃ B, (∀ i j, M (s i) (s j) = M i j) →
        ((∀ i j, (coxeterGraph M).Adj i j → (t' (s j) = t' (s i) + 1 ↔ t j = t i + 1)) ∨ (∀ i j, (coxeterGraph M).Adj i j → (t' (s j) = t' (s i) + 1 ↔ t i = t j + 1))) →
        ∀ (k : ℤ) (a ak b bk : B → B →₀ ℝ), Labels χ a (fun i => (t i, i)) → Labels χ ak (fun i => (t i + 2 * k, i)) → Labels χ b (fun i => (t' i, i)) → Labels χ bk (fun i => (t' i + 2 * k, i)) →
          ∀ P : ℝ[X], MoPoly χ a ak P ↔ MoPoly χ b bk P)
end Statement
end MOPOLY

/-! ### part A -/
namespace MOPOLY
section PartA
open Polynomial Matrix

section Ring
variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A]

theorem asc {x y z w : A} (h : x * y = z * w) (t : A) : x * (y * t) = z * (w * t) := by rw [← mul_assoc, h, mul_assoc]

/-- the matrix `H` of two slices, for both parities of `T` -/
def Hm (p q r : K) (e0 e1 a b s : A) : A := p • (e1 * a - e0 * b) + q • (e1 * s) - r • (e0 * s)

theorem even_mul {p q r : K} {s a b e0 e1 : A} (hqr : q * r = p * p - 1) (h1 : e0 + e1 = 1) (h00 : e0 * e0 = e0) (h11 : e1 * e1 = e1)
    (h01 : e0 * e1 = 0) (h10 : e1 * e0 = 0) (s0 : s * e0 = e1 * s) (s1 : s * e1 = e0 * s) (a0 : a * e0 = e0 * a) (a1 : a * e1 = e1 * a)
    (b0 : b * e0 = e0 * b) (b1 : b * e1 = e1 * b) (ba : b * a = a * b) (sa : s * a = a * s) (sb : s * b = b * s) (hab : a * b = s * s - 1) :
    Hm p q r e0 e1 a b s * (p • (e0 * a - e1 * b) + r • (e0 * s) - q • (e1 * s)) = (p * p) • (1 : A) - s * s := by
  have hrq : r * q = p * p - 1 := by rw [mul_comm, hqr]
  have k00 : ∀ t, e0 * (e0 * t) = e0 * t := fun t => by rw [← mul_assoc, h00]
  have k11 : ∀ t, e1 * (e1 * t) = e1 * t := fun t => by rw [← mul_assoc, h11]
  have k01 : ∀ t, e0 * (e1 * t) = 0 := fun t => by rw [← mul_assoc, h01, zero_mul]
  have k10 : ∀ t, e1 * (e0 * t) = 0 := fun t => by rw [← mul_assoc, h10, zero_mul]
  calc _ = (p * p) • (e0 + e1) - (e0 * (s * s) + e1 * (s * s)) := by
        unfold Hm
        simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, asc s0, asc s1, asc a0, asc a1, asc b0, asc b1,
          s0, s1, a0, a1, b0, b1, h00, h11, h01, h10, k00, k11, k01, k10, ba, sa, sb, hab, hqr, hrq, mul_one, smul_sub, smul_zero, smul_add]
        module
    _ = _ := by rw [← add_mul, h1, one_mul]

theorem even_int {p q r m : K} {s a b g e0 e1 : A} (hm : q + r = m * p) (h1 : e0 + e1 = 1) (h00 : e0 * e0 = e0) (h11 : e1 * e1 = e1)
    (h01 : e0 * e1 = 0) (h10 : e1 * e0 = 0) (s0 : s * e0 = e1 * s) (s1 : s * e1 = e0 * s) (a0 : a * e0 = e0 * a) (a1 : a * e1 = e1 * a)
    (b0 : b * e0 = e0 * b) (b1 : b * e1 = e1 * b) (g0 : g * e0 = e1 * g) (g1 : g * e1 = e0 * g) (sg : s * g = g * s) (ag : a * g = g * a) (bg : b * g = g * b)
    (hab : a = g * s - b) :
    (p • (e0 * a - e1 * b) + r • (e0 * s) - q • (e1 * s)) * ((e0 - e1) * (m • (1 : A) + g)) = ((e0 - e1) * (m • (1 : A) + g)) * Hm p q r e0 e1 a b s := by
  have k00 : ∀ t, e0 * (e0 * t) = e0 * t := fun t => by rw [← mul_assoc, h00]
  have k11 : ∀ t, e1 * (e1 * t) = e1 * t := fun t => by rw [← mul_assoc, h11]
  have k01 : ∀ t, e0 * (e1 * t) = 0 := fun t => by rw [← mul_assoc, h01, zero_mul]
  have k10 : ∀ t, e1 * (e0 * t) = 0 := fun t => by rw [← mul_assoc, h10, zero_mul]
  have hq : q = m * p - r := by linear_combination hm
  have gb : ∀ t, b * (g * t) = g * (b * t) := asc bg
  have gs : ∀ t, s * (g * t) = g * (s * t) := asc sg
  subst hq
  unfold Hm
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, asc s0, asc s1, asc b0, asc b1, asc a0, asc a1, asc g0, asc g1,
          s0, s1, b0, b1, a0, a1, g0, g1, h00, h11, h01, h10, k00, k11, k01, k10, sg, ag, bg, mul_one, smul_sub, smul_zero, smul_add]
  simp only [hab, mul_sub, mul_add, smul_sub]
  module

theorem odd_mul {p q r : K} {s a b e0 e1 : A} (hqr : q * r = p * p - 1) (h1 : e0 + e1 = 1) (h00 : e0 * e0 = e0) (h11 : e1 * e1 = e1)
    (h01 : e0 * e1 = 0) (h10 : e1 * e0 = 0) (s0 : s * e0 = e0 * s) (s1 : s * e1 = e1 * s) (a0 : a * e0 = e1 * a) (a1 : a * e1 = e0 * a)
    (b0 : b * e0 = e1 * b) (b1 : b * e1 = e0 * b) (ba : b * a = a * b) (sa : s * a = a * s) (sb : s * b = b * s) (hab : a * b = s * s - 1) :
    Hm p q r e0 e1 a b s * (p • (e1 * a - e0 * b) + r • (e1 * s) - q • (e0 * s)) = (p * p) • (1 : A) - s * s := by
  have hrq : r * q = p * p - 1 := by rw [mul_comm, hqr]
  have k00 : ∀ t, e0 * (e0 * t) = e0 * t := fun t => by rw [← mul_assoc, h00]
  have k11 : ∀ t, e1 * (e1 * t) = e1 * t := fun t => by rw [← mul_assoc, h11]
  have k01 : ∀ t, e0 * (e1 * t) = 0 := fun t => by rw [← mul_assoc, h01, zero_mul]
  have k10 : ∀ t, e1 * (e0 * t) = 0 := fun t => by rw [← mul_assoc, h10, zero_mul]
  calc _ = (p * p) • (e0 + e1) - (e0 * (s * s) + e1 * (s * s)) := by
        unfold Hm
        simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, asc s0, asc s1, asc a0, asc a1, asc b0, asc b1,
          s0, s1, a0, a1, b0, b1, h00, h11, h01, h10, k00, k11, k01, k10, ba, sa, sb, hab, hqr, hrq, mul_one, smul_sub, smul_zero, smul_add]
        module
    _ = _ := by rw [← add_mul, h1, one_mul]

theorem odd_diag {p q r : K} {s a b e0 e1 : A} (h00 : e0 * e0 = e0) (h11 : e1 * e1 = e1)
    (h01 : e0 * e1 = 0) (h10 : e1 * e0 = 0) (s0 : s * e0 = e0 * s) (s1 : s * e1 = e1 * s) (a0 : a * e0 = e1 * a) (a1 : a * e1 = e0 * a)
    (b0 : b * e0 = e1 * b) (b1 : b * e1 = e0 * b) :
    (q • e0 + r • e1) * Hm p q r e0 e1 a b s = (p • (e1 * a - e0 * b) + r • (e1 * s) - q • (e0 * s)) * (r • e0 + q • e1) := by
  have k00 : ∀ t, e0 * (e0 * t) = e0 * t := fun t => by rw [← mul_assoc, h00]
  have k11 : ∀ t, e1 * (e1 * t) = e1 * t := fun t => by rw [← mul_assoc, h11]
  have k01 : ∀ t, e0 * (e1 * t) = 0 := fun t => by rw [← mul_assoc, h01, zero_mul]
  have k10 : ∀ t, e1 * (e0 * t) = 0 := fun t => by rw [← mul_assoc, h10, zero_mul]
  unfold Hm
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc,
          s0, s1, a0, a1, b0, b1, h00, h11, h01, h10, k00, k11, k01, k10, smul_sub, smul_zero, smul_add]
  module

/-- the operation on `y² - γ` that gives the adjacency matrix -/
theorem gam_id {y : K} {g e0 e1 : A} (h1 : e0 + e1 = 1) (h00 : e0 * e0 = e0) (h11 : e1 * e1 = e1)
    (h01 : e0 * e1 = 0) (h10 : e1 * e0 = 0) (g0 : g * e0 = e1 * g) (g1 : g * e1 = e0 * g) :
    (1 + e1 * g) * ((y * y) • (1 : A) - (e1 * (g * g - 1) - e0 + e1 * g - e0 * g)) * (e0 + y • e1) = (e0 + y • e1) * ((y * y + 1) • (1 : A) + y • g) := by
  have a1 : e1 * g * e0 = e1 * g := by rw [mul_assoc, g0, ← mul_assoc, h11]
  have a2 : e1 * g * e1 = 0 := by rw [mul_assoc, g1, ← mul_assoc, h10, zero_mul]
  have a3 : e0 * g * e0 = 0 := by rw [mul_assoc, g0, ← mul_assoc, h01, zero_mul]
  have a4 : e0 * g * e1 = e0 * g := by rw [mul_assoc, g1, ← mul_assoc, h00]
  have hM : e1 * g * (e1 * (g * g - 1) - e0 + e1 * g - e0 * g) = -(e1 * g) - e1 * (g * g) := by
    rw [mul_sub, mul_add, mul_sub, ← mul_assoc (e1 * g) e1, ← mul_assoc (e1 * g) e1, ← mul_assoc (e1 * g) e0, a1, a2, zero_mul, zero_mul, zero_sub, add_zero, mul_assoc]
  have s1 : (1 + e1 * g) * ((y * y) • (1 : A) - (e1 * (g * g - 1) - e0 + e1 * g - e0 * g)) = (y * y + 1) • (1 : A) + e0 * g + (y * y) • (e1 * g) := by
    rw [add_mul, one_mul, mul_sub (e1 * g), hM, mul_smul_comm, mul_one, mul_sub e1, mul_one, add_smul, one_smul, show (1 : A) = e0 + e1 from h1.symm]
    module
  rw [s1]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, a1, a2, a3, a4, smul_zero, add_zero, zero_add]
  module
end Ring

section Mat
variable {B : Type} [Fintype B] [DecidableEq B]

/-- the diagonal projection to the nodes `i` with `c i = v` -/
noncomputable def E (c : B → Bool) (v : Bool) : Matrix B B ℝ[X] := diagonal fun i => if c i = v then 1 else 0

theorem E_sum (c : B → Bool) : E c false + E c true = 1 := by
  unfold E; rw [diagonal_add, ← diagonal_one]; congr 1; funext i; cases c i <;> simp

theorem E_mul (c : B → Bool) (v : Bool) : E c v * E c v = E c v := by
  unfold E; rw [diagonal_mul_diagonal]; congr 1; funext i; split_ifs <;> simp

theorem E_mul' (c : B → Bool) {v w : Bool} (h : v ≠ w) : E c v * E c w = 0 := by
  unfold E; rw [diagonal_mul_diagonal, ← diagonal_zero]; congr 1; funext i
  by_cases h1 : c i = v
  · rw [ite_eq_right (fun h2 => h (h1.symm.trans h2)), mul_zero]
  · rw [ite_eq_right h1, zero_mul]

theorem det_two (c : B → Bool) (q r : ℝ[X]) : (q • E c false + r • E c true).det = q ^ (Finset.univ.filter fun i => c i = false).card * r ^ (Finset.univ.filter fun i => c i = true).card := by
  have : q • E c false + r • E c true = diagonal fun i => if c i = false then q else r := by
    unfold E
    rw [← diagonal_smul, ← diagonal_smul, diagonal_add]; congr 1; funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    cases c i <;> simp
  rw [this, det_diagonal, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  congr 1; ext i; simp

/-- a polynomial in a real matrix, as a matrix with constant polynomial entries -/
noncomputable def pm (Γ : Matrix B B ℝ) (f : ℝ[X]) : Matrix B B ℝ[X] := (C.mapMatrix : Matrix B B ℝ →+* Matrix B B ℝ[X]) (aeval Γ f)

theorem pm_mul (Γ : Matrix B B ℝ) (f g : ℝ[X]) : pm Γ (f * g) = pm Γ f * pm Γ g := by unfold pm; rw [map_mul, map_mul]
theorem pm_sub (Γ : Matrix B B ℝ) (f g : ℝ[X]) : pm Γ (f - g) = pm Γ f - pm Γ g := by unfold pm; rw [map_sub, map_sub]
theorem pm_one (Γ : Matrix B B ℝ) : pm Γ 1 = 1 := by unfold pm; rw [map_one, map_one]
theorem pm_zero (Γ : Matrix B B ℝ) : pm Γ 0 = 0 := by unfold pm; rw [map_zero, map_zero]
theorem pm_neg (Γ : Matrix B B ℝ) (f : ℝ[X]) : pm Γ (-f) = -pm Γ f := by unfold pm; rw [map_neg, map_neg]
theorem pm_comm (Γ : Matrix B B ℝ) (f g : ℝ[X]) : pm Γ f * pm Γ g = pm Γ g * pm Γ f := by rw [← pm_mul, ← pm_mul, mul_comm]
theorem pm_apply (Γ : Matrix B B ℝ) (f : ℝ[X]) (i j : B) : pm Γ f i j = C ((aeval Γ f) i j) := rfl

/-- `Γ` joins only nodes of different colours -/
def Bip (c : B → Bool) (Γ : Matrix B B ℝ) : Prop := ∀ i j, Γ i j ≠ 0 → c i ≠ c j

theorem X_E {c : B → Bool} {Γ : Matrix B B ℝ} (h : Bip c Γ) (v : Bool) : pm Γ X * E c v = E c (!v) * pm Γ X := by
  ext1 i j
  unfold E
  rw [mul_diagonal, diagonal_mul, pm_apply, aeval_X]
  by_cases h0 : Γ i j = 0
  · rw [h0]; simp
  · have := h i j h0
    cases hi : c i <;> cases hj : c j <;> cases v <;> simp_all

theorem S_E {c : B → Bool} {Γ : Matrix B B ℝ} (h : Bip c Γ) (n : ℤ) (hn : -2 ≤ n) :
    (∀ v, pm Γ (Chebyshev.S ℝ n) * E c v = E c (if Even n then v else !v) * pm Γ (Chebyshev.S ℝ n)) ∧
    (∀ v, pm Γ (Chebyshev.S ℝ (n + 1)) * E c v = E c (if Even (n + 1) then v else !v) * pm Γ (Chebyshev.S ℝ (n + 1))) := by
  induction n, hn using Int.leInduction with
  | base =>
    constructor
    · intro v; rw [ite_eq_left (by decide), Chebyshev.S_neg_two, pm_neg, pm_one, neg_mul, mul_neg, one_mul, mul_one]
    · intro v; rw [show (-2 : ℤ) + 1 = -1 by norm_num, Chebyshev.S_neg_one, pm_zero, zero_mul, mul_zero]
  | succ n hn ih =>
    refine ⟨ih.2, fun v => ?_⟩
    rw [show n + 1 + 1 = n + 2 by ring, Chebyshev.S_add_two, pm_sub, pm_mul, sub_mul, mul_sub, mul_assoc, ih.2, ih.1, ← mul_assoc, X_E h, mul_assoc]
    by_cases he : Even n
    · have h1 : ¬ Even (n + 1) := by rw [Int.even_add_one]; exact not_not.2 he
      have h2 : Even (n + 2) := by rw [show n + 2 = n + 1 + 1 by ring, Int.even_add_one]; exact h1
      rw [ite_eq_left he, ite_eq_right h1, ite_eq_left h2, Bool.not_not]
    · have h1 : Even (n + 1) := by rw [Int.even_add_one]; exact he
      have h2 : ¬ Even (n + 2) := by rw [show n + 2 = n + 1 + 1 by ring, Int.even_add_one]; exact not_not.2 h1
      rw [ite_eq_right he, ite_eq_left h1, ite_eq_right h2]

theorem S_quad (n : ℤ) : Chebyshev.S ℝ (n + 1) * Chebyshev.S ℝ (n - 1) = Chebyshev.S ℝ n * Chebyshev.S ℝ n - 1 := by
  have h := Chebyshev.S_sq_add_S_sq ℝ n
  have h2 := Chebyshev.S_sub_one ℝ n
  rw [h2]; linear_combination -h

theorem S_three (n : ℤ) : Chebyshev.S ℝ (n - 1) + Chebyshev.S ℝ (n + 1) = X * Chebyshev.S ℝ n := by
  rw [Chebyshev.S_sub_one ℝ n]; ring

theorem S_monic (n : ℕ) : (Chebyshev.S ℝ n).Monic ∧ (Chebyshev.S ℝ n).natDegree = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [monic_X]
  | more n h0 h1 =>
    have e : Chebyshev.S ℝ ((n + 2 : ℕ) : ℤ) = X * Chebyshev.S ℝ ((n + 1 : ℕ) : ℤ) - Chebyshev.S ℝ (n : ℤ) := by push_cast; exact Chebyshev.S_add_two ℝ n
    have hm : (X * Chebyshev.S ℝ ((n + 1 : ℕ) : ℤ)).Monic := monic_X.mul h1.1
    have hd : (X * Chebyshev.S ℝ ((n + 1 : ℕ) : ℤ)).natDegree = n + 2 := by rw [monic_X.natDegree_mul h1.1, natDegree_X, h1.2]; ring
    have hlt : (Chebyshev.S ℝ (n : ℤ)).degree < (X * Chebyshev.S ℝ ((n + 1 : ℕ) : ℤ)).degree := by
      rw [degree_eq_natDegree hm.ne_zero, degree_eq_natDegree h0.1.ne_zero, hd, h0.2]; exact_mod_cast (by omega : n < n + 2)
    rw [e]
    exact ⟨hm.sub_of_left hlt, by rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [hd, h0.2]; omega), hd]⟩

theorem S_ne (n : ℕ) : Chebyshev.S ℝ (n : ℤ) ≠ 0 := (S_monic n).1.ne_zero

/-- the matrix `[t_b + 1 - t_a] M_ab` of the pair of slices with the difference `T` -/
noncomputable def HT (c : B → Bool) (Γ : Matrix B B ℝ) (T : ℕ) : Matrix B B ℝ[X] :=
  Hm (Chebyshev.S ℝ (T : ℤ)) (Chebyshev.S ℝ ((T : ℤ) - 1)) (Chebyshev.S ℝ ((T : ℤ) + 1)) (E c false) (E c true)
    (pm Γ (Chebyshev.S ℝ (T : ℤ))) (pm Γ (Chebyshev.S ℝ ((T : ℤ) - 2))) (pm Γ (Chebyshev.S ℝ ((T : ℤ) - 1)))

theorem det_X_add (Γ : Matrix B B ℝ) : ((X : ℝ[X]) • (1 : Matrix B B ℝ[X]) + pm Γ X).det ≠ 0 := by
  have : (X : ℝ[X]) • (1 : Matrix B B ℝ[X]) + pm Γ X = charmatrix (-Γ) := by
    ext1 i j
    rw [charmatrix, Matrix.add_apply, Matrix.sub_apply, pm_apply, aeval_X, Matrix.smul_apply, smul_eq_mul, Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.neg_apply, map_neg, sub_neg_eq_add]
    split_ifs <;> simp
  rw [this]; exact (Matrix.charpoly_monic (-Γ)).ne_zero

/-- the square of the determinant, `T` even -/
theorem det_even {c : B → Bool} {Γ : Matrix B B ℝ} (h : Bip c Γ) {T : ℕ} (hT : Even T) :
    (HT c Γ T).det ^ 2 = (Chebyshev.S ℝ (T : ℤ) • (1 : Matrix B B ℝ[X]) - pm Γ (Chebyshev.S ℝ ((T : ℤ) - 1))).det ^ 2 := by
  have hZ : Even (T : ℤ) := by exact_mod_cast hT
  have p1 := (S_E h ((T : ℤ) - 2) (by omega)).1
  have p2 := (S_E h ((T : ℤ) - 2) (by omega)).2
  have p3 := (S_E h ((T : ℤ) - 1) (by omega)).2
  rw [show (T : ℤ) - 2 + 1 = T - 1 by ring] at p2
  rw [sub_add_cancel] at p3
  simp only [ite_eq_left hZ] at p3
  simp only [ite_eq_left (show Even ((T : ℤ) - 2) from hZ.sub (by decide))] at p1
  simp only [ite_eq_right (show ¬ Even ((T : ℤ) - 1) by rw [Int.even_sub_one]; exact not_not.2 hZ)] at p2
  have q1 := S_quad (T : ℤ)
  have q2 := S_quad ((T : ℤ) - 1)
  rw [sub_add_cancel, show (T : ℤ) - 1 - 1 = T - 2 by ring] at q2
  have q3 := S_three ((T : ℤ) - 1)
  rw [sub_add_cancel, show (T : ℤ) - 1 - 1 = T - 2 by ring] at q3
  have hab : pm Γ (Chebyshev.S ℝ (T : ℤ)) * pm Γ (Chebyshev.S ℝ ((T : ℤ) - 2)) = pm Γ (Chebyshev.S ℝ ((T : ℤ) - 1)) * pm Γ (Chebyshev.S ℝ ((T : ℤ) - 1)) - 1 := by
    rw [← pm_mul, ← pm_mul, q2, pm_sub, pm_one]
  have hsum : pm Γ (Chebyshev.S ℝ (T : ℤ)) = pm Γ X * pm Γ (Chebyshev.S ℝ ((T : ℤ) - 1)) - pm Γ (Chebyshev.S ℝ ((T : ℤ) - 2)) := by
    rw [← pm_mul, ← pm_sub, ← q3]; congr 1; ring
  have n1 : (false : Bool) ≠ true := by decide
  have hmul := even_mul (K := ℝ[X]) (p := Chebyshev.S ℝ (T : ℤ)) (q := Chebyshev.S ℝ ((T : ℤ) - 1)) (r := Chebyshev.S ℝ ((T : ℤ) + 1)) (by rw [mul_comm]; exact q1)
    (E_sum c) (E_mul c _) (E_mul c _) (E_mul' c n1) (E_mul' c n1.symm) (p2 false) (p2 true) (p3 false) (p3 true) (p1 false) (p1 true) (pm_comm Γ _ _) (pm_comm Γ _ _) (pm_comm Γ _ _) hab
  have hint := even_int (K := ℝ[X]) (m := X) (p := Chebyshev.S ℝ (T : ℤ)) (q := Chebyshev.S ℝ ((T : ℤ) - 1)) (r := Chebyshev.S ℝ ((T : ℤ) + 1)) (S_three (T : ℤ))
    (E_sum c) (E_mul c _) (E_mul c _) (E_mul' c n1) (E_mul' c n1.symm) (p2 false) (p2 true) (p3 false) (p3 true) (p1 false) (p1 true) (X_E h false) (X_E h true)
    (pm_comm Γ _ _) (pm_comm Γ _ _) (pm_comm Γ _ _) hsum
  set H2 := (Chebyshev.S ℝ (T : ℤ) • (E c false * pm Γ (Chebyshev.S ℝ (T : ℤ)) - E c true * pm Γ (Chebyshev.S ℝ ((T : ℤ) - 2))) + Chebyshev.S ℝ ((T : ℤ) + 1) • (E c false * pm Γ (Chebyshev.S ℝ ((T : ℤ) - 1))) -
    Chebyshev.S ℝ ((T : ℤ) - 1) • (E c true * pm Γ (Chebyshev.S ℝ ((T : ℤ) - 1)))) with hH2
  have hJ : (E c false - E c true) * (E c false - E c true) = 1 := by
    rw [sub_mul, mul_sub, mul_sub, E_mul, E_mul, E_mul' c n1, E_mul' c n1.symm, sub_zero, zero_sub, sub_neg_eq_add, E_sum]
  have hJd : (E c false - E c true).det * (E c false - E c true).det = 1 := by rw [← det_mul, hJ, det_one]
  have hJ0 : (E c false - E c true).det ≠ 0 := fun h0 => by rw [h0, zero_mul] at hJd; exact zero_ne_one hJd
  have d1 : H2.det = (HT c Γ T).det := by
    have h3 : H2.det * ((E c false - E c true) * ((X : ℝ[X]) • (1 : Matrix B B ℝ[X]) + pm Γ X)).det = ((E c false - E c true) * ((X : ℝ[X]) • (1 : Matrix B B ℝ[X]) + pm Γ X)).det * (HT c Γ T).det := by
      rw [← Matrix.det_mul, ← Matrix.det_mul]; exact congrArg Matrix.det hint
    rw [mul_comm] at h3
    refine mul_left_cancel₀ ?_ h3
    rw [Matrix.det_mul]; exact mul_ne_zero hJ0 (det_X_add Γ)
  have d2 := congrArg Matrix.det hmul
  rw [det_mul] at d2
  change (HT c Γ T).det * H2.det = _ at d2
  rw [d1, ← pow_two] at d2
  rw [d2]
  set p := Chebyshev.S ℝ (T : ℤ)
  set s := pm Γ (Chebyshev.S ℝ ((T : ℤ) - 1))
  have f1 : (p * p) • (1 : Matrix B B ℝ[X]) - s * s = (p • 1 - s) * (p • 1 + s) := by
    rw [sub_mul, mul_add, mul_add, smul_mul_smul_comm, one_mul, mul_smul_comm, smul_mul_assoc, one_mul, mul_one]; abel
  have f2 : (E c false - E c true) * (p • 1 + s) = (p • 1 - s) * (E c false - E c true) := by
    have e0 := p2 false; have e1 := p2 true
    simp only [Bool.not_false, Bool.not_true] at e0 e1
    rw [mul_add, sub_mul (p • 1) s, mul_sub s, e0, e1, mul_smul_comm, mul_one, smul_mul_assoc, one_mul, sub_mul]; abel
  have f3 : (p • (1 : Matrix B B ℝ[X]) + s).det = (p • 1 - s).det := by
    have := congrArg Matrix.det f2
    rw [det_mul, det_mul, mul_comm] at this
    exact mul_right_cancel₀ hJ0 this
  rw [f1, det_mul, f3, pow_two]

/-- the square of the determinant, `T` odd -/
theorem det_odd {c : B → Bool} {Γ : Matrix B B ℝ} (h : Bip c Γ) {T : ℕ} (hT : Odd T) :
    Chebyshev.S ℝ ((T : ℤ) - 1) ^ (Finset.univ.filter fun i => c i = false).card * Chebyshev.S ℝ ((T : ℤ) + 1) ^ (Finset.univ.filter fun i => c i = true).card * (HT c Γ T).det ^ 2 =
      Chebyshev.S ℝ ((T : ℤ) + 1) ^ (Finset.univ.filter fun i => c i = false).card * Chebyshev.S ℝ ((T : ℤ) - 1) ^ (Finset.univ.filter fun i => c i = true).card *
        ((Chebyshev.S ℝ (T : ℤ) ^ 2) • (1 : Matrix B B ℝ[X]) - pm Γ (Chebyshev.S ℝ ((T : ℤ) - 1) ^ 2)).det := by
  have hZ : ¬ Even (T : ℤ) := by rw [Int.not_even_iff_odd]; exact_mod_cast hT
  have hT1 : 1 ≤ T := hT.pos
  have p1 := (S_E h ((T : ℤ) - 2) (by omega)).1
  have p2 := (S_E h ((T : ℤ) - 2) (by omega)).2
  have p3 := (S_E h ((T : ℤ) - 1) (by omega)).2
  rw [show (T : ℤ) - 2 + 1 = T - 1 by ring] at p2
  rw [sub_add_cancel] at p3
  simp only [ite_eq_right hZ] at p3
  have he : Even ((T : ℤ) - 1) := by rw [Int.even_sub_one]; exact hZ
  simp only [ite_eq_right (show ¬ Even ((T : ℤ) - 2) by rw [show (T : ℤ) - 2 = T - 1 - 1 by ring, Int.even_sub_one]; exact not_not.2 he)] at p1
  simp only [ite_eq_left he] at p2
  have q1 := S_quad (T : ℤ)
  have q2 := S_quad ((T : ℤ) - 1)
  rw [sub_add_cancel, show (T : ℤ) - 1 - 1 = T - 2 by ring] at q2
  have hab : pm Γ (Chebyshev.S ℝ (T : ℤ)) * pm Γ (Chebyshev.S ℝ ((T : ℤ) - 2)) = pm Γ (Chebyshev.S ℝ ((T : ℤ) - 1)) * pm Γ (Chebyshev.S ℝ ((T : ℤ) - 1)) - 1 := by
    rw [← pm_mul, ← pm_mul, q2, pm_sub, pm_one]
  have n1 : (false : Bool) ≠ true := by decide
  have hmul := odd_mul (K := ℝ[X]) (p := Chebyshev.S ℝ (T : ℤ)) (q := Chebyshev.S ℝ ((T : ℤ) - 1)) (r := Chebyshev.S ℝ ((T : ℤ) + 1)) (by rw [mul_comm]; exact q1)
    (E_sum c) (E_mul c _) (E_mul c _) (E_mul' c n1) (E_mul' c n1.symm) (p2 false) (p2 true) (p3 false) (p3 true) (p1 false) (p1 true) (pm_comm Γ _ _) (pm_comm Γ _ _) (pm_comm Γ _ _) hab
  have hdi := odd_diag (K := ℝ[X]) (p := Chebyshev.S ℝ (T : ℤ)) (q := Chebyshev.S ℝ ((T : ℤ) - 1)) (r := Chebyshev.S ℝ ((T : ℤ) + 1))
    (E_mul c false) (E_mul c true) (E_mul' c n1) (E_mul' c n1.symm) (p2 false) (p2 true) (p3 false) (p3 true) (p1 false) (p1 true)
  have d1 := congrArg Matrix.det hdi
  have d2 := congrArg Matrix.det hmul
  rw [det_mul, det_mul, det_two, det_two] at d1
  rw [det_mul] at d2
  change _ * (HT c Γ T).det = _ at d1
  change (HT c Γ T).det * _ = _ at d2
  rw [pow_two (Chebyshev.S ℝ (T : ℤ)), pow_two (Chebyshev.S ℝ ((T : ℤ) - 1)), pm_mul, ← d2, pow_two, ← mul_assoc, d1]
  ring

/-- the determinant of a polynomial in a real symmetric matrix -/
theorem det_pm {Γ : Matrix B B ℝ} (hΓ : Γ.IsHermitian) {μ : B → ℝ} (hμ : Γ.charpoly = ∏ i, (X - C (μ i))) (p f : ℝ[X]) :
    (p • (1 : Matrix B B ℝ[X]) - pm Γ f).det = ∏ i, (p - C (f.eval (μ i))) := by
  classical
  let U : Matrix B B ℝ := hΓ.eigenvectorUnitary
  have hU : U * star U = 1 := Unitary.coe_mul_star_self hΓ.eigenvectorUnitary
  have hU' : star U * U = 1 := Unitary.coe_star_mul_self hΓ.eigenvectorUnitary
  have hs : Γ = U * diagonal hΓ.eigenvalues * star U := by
    have := hΓ.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hf : ∀ f : ℝ[X], aeval Γ f = U * diagonal (fun i => f.eval (hΓ.eigenvalues i)) * star U := by
    intro f
    induction f using Polynomial.induction_on' with
    | add f g h1 h2 => rw [map_add, h1, h2, ← add_mul, ← mul_add, diagonal_add]; simp only [eval_add]
    | monomial n a =>
      rw [aeval_monomial]
      have hp : ∀ n : ℕ, Γ ^ n = U * diagonal (fun i => hΓ.eigenvalues i ^ n) * star U := by
        intro n
        induction n with
        | zero => simp [hU]
        | succ n ih =>
          rw [pow_succ, ih]; nth_rewrite 2 [hs]
          rw [show U * diagonal (fun i => hΓ.eigenvalues i ^ n) * star U * (U * diagonal hΓ.eigenvalues * star U) = U * diagonal (fun i => hΓ.eigenvalues i ^ n) * (star U * U) * diagonal hΓ.eigenvalues * star U by simp only [mul_assoc],
            hU', mul_one, mul_assoc U, diagonal_mul_diagonal]
          simp only [pow_succ]
      rw [hp, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, ← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
      congr 3; funext i; simp [eval_monomial]
  have hU2 : (C.mapMatrix U : Matrix B B ℝ[X]) * C.mapMatrix (star U) = 1 := by rw [← map_mul, hU, map_one]
  have h1 : p • (1 : Matrix B B ℝ[X]) - pm Γ f = C.mapMatrix U * diagonal (fun i => p - C (f.eval (hΓ.eigenvalues i))) * C.mapMatrix (star U) := by
    unfold pm
    rw [hf, map_mul, map_mul, show (diagonal fun i => p - C (f.eval (hΓ.eigenvalues i))) = p • (1 : Matrix B B ℝ[X]) - C.mapMatrix (diagonal fun i => f.eval (hΓ.eigenvalues i)) by
      rw [RingHom.mapMatrix_apply, diagonal_map (map_zero C), ← diagonal_one, ← diagonal_smul, diagonal_sub]; congr 1; funext i; simp,
      mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, hU2]
  have hd : (C.mapMatrix U : Matrix B B ℝ[X]).det * (C.mapMatrix (star U) : Matrix B B ℝ[X]).det = 1 := by
    rw [← det_mul, ← map_mul, hU, map_one, det_one]
  have hm : Finset.univ.val.map hΓ.eigenvalues = Finset.univ.val.map μ := by
    have a1 := hΓ.roots_charpoly_eq_eigenvalues
    rw [hμ, show ∏ i, (X - C (μ i)) = ((Finset.univ.val.map μ).map fun a => X - C a).prod by rw [Multiset.map_map]; rfl, Polynomial.roots_multiset_prod_X_sub_C] at a1
    simpa using a1.symm
  rw [h1, det_mul, det_mul, det_diagonal, mul_right_comm, hd, one_mul]
  have key : ∀ ν : B → ℝ, ∏ i, (p - C (f.eval (ν i))) = ((Finset.univ.val.map ν).map fun x => p - C (f.eval x)).prod := fun ν => by
    rw [Multiset.map_map]; rfl
  rw [key, key, hm]

theorem sq_cancel {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic) {d : ℝ} (h : (C d * P) ^ 2 = Q ^ 2) : P = Q := by
  have h1 : d ^ 2 = 1 := by
    have := congrArg leadingCoeff h
    rw [leadingCoeff_pow, leadingCoeff_mul, leadingCoeff_C, hP.leadingCoeff, leadingCoeff_pow, hQ.leadingCoeff] at this
    simpa using this
  have h2 : P ^ 2 = Q ^ 2 := by rw [← h, mul_pow, ← C_pow, h1, C_1, one_mul]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
  · exact h3
  · have := congrArg leadingCoeff h3
    rw [leadingCoeff_neg, hP.leadingCoeff, hQ.leadingCoeff] at this; norm_num at this
end Mat
end PartA
end MOPOLY

/-! ### part G -/
namespace MOPOLY
section PartG
open F1 F16 F74 FANCHAR Polynomial
open HXT41 (levIdx)
open FANPLACE (Pl dd ll ip Gm)

section Geo
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)
variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

theorem Lpos : (0 : ℤ) < (χ.order : ℤ) + 2 := by positivity

include hM in
theorem at_exists {b : B →₀ ℝ} (hb : b ∈ aPos cs) (m : ℤ) : ∃ x : ℤ × B, Pl χ x ∧ x.1 = time χ b m ∧ dd χ x = ρ (χ.prod false) (lft χ m b) := by
  have h := FANTRUNC.mem_Fr cs χ hM hb m
  obtain ⟨i, hi, h1⟩ := (SGINST.mem_Frm cs χ).1 h
  refine ⟨(time χ b m, i), hi, rfl, ?_⟩
  rw [FANPLACE.dd_rt, h1]

include hω in
theorem ll_lift {x : ℤ × B} (hx : Pl χ x) {b : B →₀ ℝ} {m : ℤ} (h : dd χ x = ρ (χ.prod false) (lft χ m b)) :
    ll χ ω x = ρ (χ.prod false) (lft χ m (xv χ b)) := by
  rw [FANPLACE.dd_rt] at h
  have h1 : SGINST.rt cs χ x.1 x.2 = lft χ m b := by
    have := congrArg (ρ (χ.prod false)) h
    rwa [FANPLACE.c0c0, FANPLACE.c0c0] at this
  rw [FANPLACE.ll_xv cs χ hω hx, h1]
  congr 1
  exact FANTRUNC.X_lft cs χ m b

theorem place_ext {x y : ℤ × B} (h : x.1 = y.1) (h' : dd χ x = dd χ y) : x = y := by
  refine FANPLACE.place_eq cs χ h ?_
  rw [FANPLACE.dd_rt, FANPLACE.dd_rt] at h'
  have := congrArg (ρ (χ.prod false)) h'
  rwa [FANPLACE.c0c0, FANPLACE.c0c0] at this

theorem lft0 (v : B →₀ ℝ) : lft χ 0 v = v := FTRHO.lft_zero cs χ v

theorem lft_inv (m : ℤ) (v : B →₀ ℝ) : lft χ (-m) (lft χ m v) = v := by
  rw [← FANTWO.lft_add cs χ, neg_add_cancel, lft0]

theorem lft_inj (m : ℤ) {u v : B →₀ ℝ} (h : lft χ m u = lft χ m v) : u = v := by
  rw [← lft_inv cs χ m u, h, lft_inv]

theorem c0_inj {u v : B →₀ ℝ} (h : ρ (χ.prod false) u = ρ (χ.prod false) v) : u = v := by
  rw [← FANPLACE.c0c0 cs χ u, h, FANPLACE.c0c0]

theorem ip_lft (m : ℤ) (u v : B →₀ ℝ) : ip M (lft χ m u) (lft χ m v) = ip M u v := by
  unfold lft
  rw [FANPLACE.ip_smul, FANPLACE.ip_symm, FANPLACE.ip_smul, FANPLACE.ip_symm, FANPLACE.ip_rep, ← mul_assoc, ← mul_zpow]
  norm_num

include hM in
theorem lev_le {b : B →₀ ℝ} (hb : b ∈ aPos cs) : (levIdx χ b : ℤ) ≤ χ.order + 1 := by
  have := (F79.Base.spec cs hM χ hb).1; exact_mod_cast this

include hM in
/-- each place is a lift of a label -/
theorem label_exists {x : ℤ × B} (hx : Pl χ x) : ∃ b, b ∈ aPos cs ∧ At χ b x := by
  obtain ⟨m, ⟨h0, h1⟩, -⟩ := FANTRANS.lift_unique ((χ.order : ℤ) + 2) x.1 0 (Lpos cs χ)
  have hf := (SGINST.deck cs χ hM).mem_Fr (FANPLACE.mem_fr cs χ hM hx) m
  obtain ⟨i, hi, he⟩ := (SGINST.mem_Frm cs χ).1 hf
  have he' : lft χ m (SGINST.rt cs χ x.1 x.2) = SGINST.rt cs χ (x.1 + m * ((χ.order : ℤ) + 2)) i := he
  have hP : Pl χ (x.1 + m * ((χ.order : ℤ) + 2), i) := hi
  have hl := FANPLACE.lev_place cs χ hM hP h0 (by simp only; omega)
  have hL := F44.OptApi.levelsL1_at cs hM χ
  have ha := hL.1 _ (by simp only; omega) hl
  have hlev := HXT41.levIdx_eq cs hM χ (by simp only; omega) hl
  refine ⟨_, ha, hx, -m, ?_, ?_⟩
  · unfold time; rw [hlev]; simp only; rw [Int.toNat_of_nonneg h0]; ring
  · simp only; rw [← he', lft_inv, FANPLACE.dd_rt]

include hM in
theorem label_unique {b b' : B →₀ ℝ} (hb : b ∈ aPos cs) (hb' : b' ∈ aPos cs) {x : ℤ × B} (h : At χ b x) (h' : At χ b' x) : b = b' := by
  obtain ⟨-, m, h1, h2⟩ := h
  obtain ⟨-, m', h1', h2'⟩ := h'
  have hm : m = m' := by
    have a1 := lev_le cs χ hM hb
    have a2 := lev_le cs χ hM hb'
    have a3 : (0 : ℤ) ≤ levIdx χ b := by positivity
    have a4 : (0 : ℤ) ≤ levIdx χ b' := by positivity
    have e : (levIdx χ b : ℤ) + m * ((χ.order : ℤ) + 2) = levIdx χ b' + m' * ((χ.order : ℤ) + 2) := h1.symm.trans h1'
    obtain ⟨u, -, hu⟩ := FANTRANS.lift_unique ((χ.order : ℤ) + 2) (levIdx χ b) (levIdx χ b + m * ((χ.order : ℤ) + 2) - (levIdx χ b' : ℤ)) (Lpos cs χ)
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · nlinarith [Lpos cs χ, mul_le_mul_of_nonneg_right (show m + 1 ≤ m' from h) (Lpos cs χ).le]
    · nlinarith [Lpos cs χ, mul_le_mul_of_nonneg_right (show m' + 1 ≤ m from h) (Lpos cs χ).le]
  subst hm
  exact lft_inj cs χ m (c0_inj cs χ (h2.symm.trans h2'))

include hM hω in
/-- two labels with orthogonal lifts, at most `h + 1` apart, are compatible -/
theorem compat_at {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) {x y : ℤ × B} (hx : At χ a x) (hy : At χ b y) (h0 : y.1 ≤ x.1) (h1 : x.1 ≤ y.1 + χ.order + 1)
    (hne : a ≠ b) (h : ip M (dd χ y) (ll χ ω x) = 0) : Compat χ a b := by
  obtain ⟨st, hst⟩ := FANPLACE.ex_st cs
  have hR := FANPLACE.unitProof_FANPLACE.2.2.2.1 B W M cs hM χ ω hω st hst (fun x => ρ (χ.prod false) (dd χ x)) (fun _ => rfl)
  obtain ⟨hPx, m, hm, hdx⟩ := hx
  obtain ⟨hPy, n, hn, hdy⟩ := hy
  obtain ⟨x0, hx0, tx0, dx0⟩ := at_exists cs χ hM ha 0
  obtain ⟨y0, hy0, ty0, dy0⟩ := at_exists cs χ hM hb 0
  rw [lft0] at dx0 dy0
  have la := lev_le cs χ hM ha
  have lb := lev_le cs χ hM hb
  have tx : x0.1 = levIdx χ a := by rw [tx0]; unfold time; ring
  have ty : y0.1 = levIdx χ b := by rw [ty0]; unfold time; ring
  have bx : ρ (χ.prod false) (dd χ x0) = a := by rw [dx0, FANPLACE.c0c0]
  have by' : ρ (χ.prod false) (dd χ y0) = b := by rw [dy0, FANPLACE.c0c0]
  have hxy : x0 ≠ y0 := fun e => hne (by rw [← bx, ← by', e])
  have lx0 : ll χ ω x0 = ρ (χ.prod false) (xv χ a) := by
    have := ll_lift cs χ hω hx0 (b := a) (m := 0) (by rw [lft0]; exact dx0)
    rwa [lft0] at this
  have ly0 : ll χ ω y0 = ρ (χ.prod false) (xv χ b) := by
    have := ll_lift cs χ hω hy0 (b := b) (m := 0) (by rw [lft0]; exact dy0)
    rwa [lft0] at this
  have key : ip M b (lft χ (m - n) (xv χ a)) = 0 := by
    rw [hdy, ll_lift cs χ hω hPx hdx, FANPLACE.ip_rep] at h
    rw [← ip_lft cs χ n, ← FANTWO.lft_add cs χ, show n + (m - n) = m by ring]; exact h
  have hk : m - n = 0 ∨ m - n = 1 := by
    unfold time at hm hn
    have a3 : (0 : ℤ) ≤ levIdx χ a := by positivity
    have a4 : (0 : ℤ) ≤ levIdx χ b := by positivity
    have hL := Lpos cs χ
    have e : (m - n) * ((χ.order : ℤ) + 2) = (x.1 - y.1) - levIdx χ a + levIdx χ b := by rw [hm, hn]; ring
    have u1 : -1 < m - n := by
      by_contra hc
      have := mul_le_mul_of_nonneg_right (show m - n ≤ -1 by omega) hL.le
      linarith
    have u2 : m - n < 2 := by
      by_contra hc
      have := mul_le_mul_of_nonneg_right (show 2 ≤ m - n by omega) hL.le
      linarith
    omega
  rcases hk with hk | hk
  · rw [hk, lft0] at key
    have hle : y0.1 ≤ x0.1 := by
      unfold time at hm hn
      rw [tx, ty]
      have : m = n := by omega
      subst this; linarith
    have := (hR.2.2 x0 y0 hx0 hy0 (by rw [ty]; positivity) hle (by rw [tx]; exact la) hxy).2 (by rw [dy0, lx0, FANPLACE.ip_rep]; exact key)
    simp only [bx, by'] at this; exact this
  · rw [hk] at key
    have hle : x0.1 ≤ y0.1 := by
      unfold time at hm hn
      rw [tx, ty]
      have : m = n + 1 := by omega
      subst this; linarith
    have e1 : ll χ ω (x0.1 + 2, x0.2) = -ρ (χ.prod false) (lft χ 1 (xv χ a)) := by
      rw [FANPLACE.ll_2, lx0, FANPLACE.gam_c0, ← map_neg]; congr 1
      unfold lft; rw [zpow_one, zpow_one, neg_one_smul, neg_neg]
    have h2 := FANPLACE.n4b cs χ hM hω hy0 hx0
    rw [e1, FANPLACE.ip_neg', dy0, FANPLACE.ip_rep, key, neg_zero] at h2
    have := (hR.2.2 y0 x0 hy0 hx0 (by rw [tx]; positivity) hle (by rw [ty]; exact lb) hxy.symm).2 (by linarith)
    simp only [bx, by'] at this
    exact (F44.Bridge.compat_symm cs hM χ hb ha hne.symm).1 this

include hM hω in
/-- a family of places in a window, pairwise orthogonal, gives a cluster -/
theorem lists_places {a : B → B →₀ ℝ} {y : B → ℤ × B} (hl : Labels χ a y) (hi : Function.Injective y) (hr : ∀ i j, (y i).1 ≤ (y j).1 + χ.order + 1)
    (ho : ∀ i j, i ≠ j → (y j).1 ≤ (y i).1 → ip M (dd χ (y j)) (ll χ ω (y i)) = 0) : Lists χ a := by
  have hinj : Function.Injective a := by
    intro i j e
    obtain ⟨-, m, h1, h2⟩ := (hl i).2
    obtain ⟨-, n, h3, h4⟩ := (hl j).2
    rw [← e] at h3 h4
    have hmn : m = n := by
      unfold time at h1 h3
      have a1 := hr i j
      have a2 := hr j i
      have hL := Lpos cs χ
      have e : (m - n) * ((χ.order : ℤ) + 2) = (y i).1 - (y j).1 := by rw [h1, h3]; ring
      have u1 : -1 < m - n := by
        by_contra hc
        have := mul_le_mul_of_nonneg_right (show m - n ≤ -1 by omega) hL.le
        linarith
      have u2 : m - n < 1 := by
        by_contra hc
        have := mul_le_mul_of_nonneg_right (show 1 ≤ m - n by omega) hL.le
        linarith
      omega
    subst hmn
    exact hi (place_ext cs χ (h1.trans h3.symm) (h2.trans h4.symm))
  refine FTRHO.lists_of cs χ hM hinj (fun i => (hl i).1) fun i j hij => ?_
  rcases le_total (y j).1 (y i).1 with h | h
  · exact compat_at cs χ hM hω (hl i).1 (hl j).1 (hl i).2 (hl j).2 h (hr i j) (hinj.ne hij) (ho i j hij h)
  · exact (F44.Bridge.compat_symm cs hM χ (hl j).1 (hl i).1 (hinj.ne hij.symm)).1
      (compat_at cs χ hM hω (hl j).1 (hl i).1 (hl j).2 (hl i).2 h (hr j i) (hinj.ne hij.symm) (ho j i hij.symm h))

include hM in
/-- an expansion of lifts of `a'` in lifts of `a` with the right support gives the window matrix -/
theorem bridge {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {x : B → B → ℤ × B} {y : B → ℤ × B} (hx : ∀ i j, At χ (a i) (x i j)) (hy : ∀ j, At χ (a' j) (y j))
    {G : Matrix B B ℝ} (hG : ∀ j, dd χ (y j) = ∑ i, G i j • dd χ (x i j)) (hw : ∀ i j, G i j ≠ 0 → (y j).1 - χ.order ≤ (x i j).1 ∧ (x i j).1 ≤ (y j).1 + 1) :
    IsWindow χ a a' G ∧ ∀ i j, G i j ≠ 0 → Eab χ a a' i j = (y j).1 + 1 - (x i j).1 := by
  obtain ⟨G0, hP, -, -, -⟩ := pr cs χ hM ha ha'
  have htime : ∀ i j, (levIdx χ (a' j) : ℤ) - χ.order ≤ levIdx χ (a i) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2) ∧
      (levIdx χ (a i) : ℤ) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2) ≤ levIdx χ (a' j) + 1 := fun i j => hP.time i j
  choose m hm hdm using fun i j => (hx i j).2
  choose n hn hdn using fun j => (hy j).2
  have hnum : ∀ i j, G i j ≠ 0 → m i j = n j + num χ (a i) (a' j) := by
    intro i j h
    obtain ⟨u, -, hu⟩ := FANTRANS.lift_unique ((χ.order : ℤ) + 2) (levIdx χ (a i)) ((levIdx χ (a' j) : ℤ) - χ.order) (Lpos cs χ)
    have e1 := hw i j h
    rw [hm, hn] at e1
    unfold time at e1
    have e2 := htime i j
    have r1 := hu (m i j - n j) ⟨by linarith [e1.1], by linarith [e1.2]⟩
    have r2 := hu _ ⟨e2.1, by linarith [e2.2]⟩
    omega
  refine ⟨fun j => ?_, fun i j h => ?_⟩
  · have h1 := hG j
    rw [hdn] at h1
    have h2 : lft χ (n j) (a' j) = lft χ (n j) (∑ i, G i j • lft χ (num χ (a i) (a' j)) (a i)) := by
      apply c0_inj cs χ
      rw [h1, FANTWO.lft_sum cs χ, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : G i j = 0
      · rw [h, zero_smul, zero_smul, map_zero]
      · rw [map_smul, hdm, hnum i j h, FANTWO.lft_add cs χ]
    exact lft_inj cs χ _ h2
  · unfold Eab
    rw [hm, hn, hnum i j h]; unfold time; ring

include hM in
theorem mo_unique {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {P Q : ℝ[X]} (hP : MoPoly χ a a' P) (hQ : MoPoly χ a a' Q) : P = Q := by
  obtain ⟨⟨G, hG, -⟩, h2⟩ := (unitProof_FANCHAR B W M cs hM χ).1 a a' ha ha'
  obtain ⟨-, ⟨-, ⟨U, hU, -⟩, ⟨D, hD, -⟩⟩, -⟩ := h2 G hG
  exact Polynomial.funext fun m => (hP G hG U D hU hD m).symm.trans (hQ G hG U D hU hD m)

include hM in
/-- the polynomial from the determinant of the window matrix -/
theorem mo_det {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a a' G) :
    ∃ P : ℝ[X], P.Monic ∧ MoPoly χ a a' P ∧ G.det ≠ 0 ∧ (FTCUT.brP χ a a' G).det = C G.det * P := by
  obtain ⟨⟨G1, hG1, hu⟩, h2⟩ := (unitProof_FANCHAR B W M cs hM χ).1 a a' ha ha'
  obtain ⟨-, ⟨hf, ⟨U, hU, hU'⟩, ⟨D, hD, hD'⟩⟩, h3⟩ := h2 G hG
  refine ⟨LinearMap.charpoly (U + D), LinearMap.charpoly_monic _, ?_, FTCUT.det_G cs χ hM ha ha' hG, ?_⟩
  · intro G' hG' U' D' hU1 hD1 m
    obtain rfl : G' = G := (hu G' hG').trans (hu G hG).symm
    rw [hU' U' hU1, hD' D' hD1, det_gen]
  · refine Polynomial.funext fun m => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, ← det_gen, ← (h3 U D hU hD).1 m, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [FTCUT.brP, brM]

include hM in
/-- the polynomial from any expansion with the right support -/
theorem mo_places {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {x : B → B → ℤ × B} {y : B → ℤ × B} (hx : ∀ i j, At χ (a i) (x i j)) (hy : ∀ j, At χ (a' j) (y j))
    {G : Matrix B B ℝ} (hG : ∀ j, dd χ (y j) = ∑ i, G i j • dd χ (x i j)) (hw : ∀ i j, G i j ≠ 0 → (y j).1 - χ.order ≤ (x i j).1 ∧ (x i j).1 ≤ (y j).1 + 1) :
    ∃ P : ℝ[X], P.Monic ∧ MoPoly χ a a' P ∧ G.det ≠ 0 ∧ (Matrix.of fun i j => Chebyshev.S ℝ ((y j).1 - (x i j).1) * C (G i j) : Matrix B B ℝ[X]).det = C G.det * P := by
  obtain ⟨hW, hE⟩ := bridge cs χ hM ha ha' hx hy hG hw
  obtain ⟨P, h1, h2, h3, h4⟩ := mo_det cs χ hM ha ha' hW
  refine ⟨P, h1, h2, h3, h4 ▸ ?_⟩
  congr 1
  ext1 i j
  unfold FTCUT.brP
  rw [Matrix.of_apply, Matrix.of_apply]
  by_cases h : G i j = 0
  · rw [h, C_0, mul_zero, mul_zero]
  · rw [hE i j h]; congr 2; ring

/-! ## acyclic sets of places -/

theorem gm_adj {i j : B} (h : Gm M i j ≠ 0) : (coxeterGraph M).Adj i j := by
  unfold Gm at h
  split_ifs at h with e
  · exact absurd rfl h
  · rw [coxeterGraph, SimpleGraph.fromRel_adj]
    refine ⟨e, Or.inl fun h2 => h ?_⟩
    unfold ip
    rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, h2]; norm_num

theorem gm_nonneg (i j : B) : 0 ≤ Gm M i j := by
  unfold Gm
  split_ifs with e
  · exact le_rfl
  · unfold ip
    rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
    have h1 : M i j ≠ 1 := M.off_diagonal i j e
    have : 0 ≤ Real.cos (Real.pi / M i j) := by
      rcases Nat.eq_zero_or_pos (M i j) with h | h
      · rw [h]; simp
      · refine Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_
        · have : 0 ≤ Real.pi / M i j := by positivity
          linarith [Real.pi_pos]
        · have : (2 : ℝ) ≤ M i j := by exact_mod_cast (show 2 ≤ M i j by omega)
          exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) this
    linarith

theorem gm_pos {i j : B} (h : (coxeterGraph M).Adj i j) : 0 < Gm M i j := by
  refine lt_of_le_of_ne (gm_nonneg i j) fun h0 => ?_
  rw [coxeterGraph, SimpleGraph.fromRel_adj] at h
  obtain ⟨e, h2⟩ := h
  have h2 : M i j ≠ 2 := by
    rcases h2 with h2 | h2
    · exact h2
    · rwa [M.symmetric j i] at h2
  unfold Gm ip at h0
  rw [ite_eq_right e, F16.Glue.geometricForm_simpleRoot_simpleRoot] at h0
  have h1 : M i j ≠ 1 := M.off_diagonal i j e
  have : 0 < Real.cos (Real.pi / M i j) := by
    rcases Nat.eq_zero_or_pos (M i j) with h | h
    · rw [h]; simp
    · refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
      · have : 0 ≤ Real.pi / M i j := by positivity
        linarith [Real.pi_pos]
      · have : (2 : ℝ) < M i j := by exact_mod_cast (show 2 < M i j by omega)
        exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) this
  linarith

theorem gm_symm (i j : B) : Gm M i j = Gm M j i := by
  unfold Gm; rw [FANPLACE.ip_symm]; simp only [eq_comm]

theorem adj_colour {i j : B} (h : (coxeterGraph M).Adj i j) : χ.colour i ≠ χ.colour j := F16.Glue.colour_ne_of_adj χ h

theorem pl_adj {u : ℤ} {k j : B} (h : Pl χ (u, k)) (ha : (coxeterGraph M).Adj k j) : Pl χ (u + 1, j) := by
  have h1 := adj_colour cs χ ha
  unfold Pl at h ⊢
  simp only at h ⊢
  have h2 : decide ((u + 1) % 2 = 1) = !decide (u % 2 = 1) := SGINST.tc_succ u
  rw [h2, ← h]
  revert h1; cases χ.colour k <;> cases χ.colour j <;> decide

theorem pl_par {u v : ℤ} {k : B} (h : Pl χ (u, k)) (h' : Pl χ (v, k)) : (u - v) % 2 = 0 := by
  unfold Pl at h h'
  simp only at h h'
  have := h.symm.trans h'
  rw [decide_eq_decide] at this
  omega

theorem pl_of_par {u v : ℤ} {k : B} (h : Pl χ (u, k)) (h' : (u - v) % 2 = 0) : Pl χ (v, k) := by
  unfold Pl at h ⊢
  simp only at h ⊢
  rw [h, decide_eq_decide]; omega

/-- the mesh relation for a linear form -/
theorem mesh (f : (B →₀ ℝ) →ₗ[ℝ] ℝ) {u : ℤ} {k : B} (h : Pl χ (u, k)) : f (dd χ (u + 2, k)) + f (dd χ (u, k)) = ∑ j, Gm M k j * f (dd χ (u + 1, j)) := by
  have := congrArg f (FANPLACE.n5 cs χ (x := (u, k)) h)
  rw [map_add, map_sum] at this
  simp only [map_smul, smul_eq_mul] at this
  exact this

/-- the form with a fixed second argument -/
noncomputable def ipl (M : CoxeterMatrix B) (v : B →₀ ℝ) : (B →₀ ℝ) →ₗ[ℝ] ℝ := (2 : ℝ) • (F16.CoxeterMatrix.geometricForm M).flip v

theorem ipl_apply (u v : B →₀ ℝ) : ipl M v u = ip M u v := by unfold ipl ip; simp

include hM hω in
/-- the places of an acyclic set are pairwise orthogonal -/
theorem acy_orth {t : B → ℤ} (ht : IsAcy χ t) (i : B) : ∀ n : ℕ, ∀ k, Pl χ (t i - n, k) → t k ≤ t i - n → (t i - n, k) ≠ (t i, i) →
    ip M (dd χ (t i - n, k)) (ll χ ω (t i, i)) = 0 := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero =>
    intro k hk _ hne
    rw [FANPLACE.n1e cs χ hM hω hk (ht.1 i) (by simp), ite_eq_right hne]
  | one =>
    intro k hk _ _
    exact FANPLACE.n3 cs χ hM hω hk (ht.1 i) (Or.inl (by simp))
  | more n h0 h1 =>
    intro k hk hle _
    have hm := mesh cs χ (ipl M (ll χ ω (t i, i))) hk
    simp only [ipl_apply] at hm
    have e2 : t i - ((n + 2 : ℕ) : ℤ) + 2 = t i - n := by push_cast; ring
    have e1 : t i - ((n + 2 : ℕ) : ℤ) + 1 = t i - ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e2, e1] at hm
    have z2 := h0 k (by rw [← e2]; exact FANPLACE.pl_2 cs χ hk) (by push_cast at hle; omega) (by
      intro e; have := congrArg Prod.snd e; simp only at this; subst this; push_cast at hle; omega)
    have z1 : ∑ j, Gm M k j * ip M (dd χ (t i - ((n + 1 : ℕ) : ℤ), j)) (ll χ ω (t i, i)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hg : Gm M k j = 0
      · rw [hg, zero_mul]
      · have hadj := gm_adj hg
        have hd := ht.2 k j hadj
        rw [h1 j (by rw [← e1]; exact pl_adj cs χ hk hadj) (by push_cast at hle ⊢; omega) (by
          intro e; have := congrArg Prod.fst e; simp only at this; push_cast at this; omega), mul_zero]
    rw [z2, z1] at hm; linarith

/-- a node with a neighbour that is closer -/
theorem closer (hc : (coxeterGraph M).Connected) {r : ℕ} {k i : B} (h : (coxeterGraph M).dist k i = r + 1) : ∃ j, (coxeterGraph M).Adj k j ∧ (coxeterGraph M).dist j i = r := by
  obtain ⟨p, hp⟩ := (hc.preconnected k i).exists_walk_length_eq_dist
  cases p with
  | nil => rw [SimpleGraph.dist_self] at h; omega
  | cons ha q =>
    rename_i j
    refine ⟨j, ha, ?_⟩
    have h1 : (coxeterGraph M).dist j i ≤ q.length := SimpleGraph.dist_le q
    have h2 : (coxeterGraph M).dist k i ≤ (coxeterGraph M).dist k j + (coxeterGraph M).dist j i := hc.dist_triangle
    have h3 : (coxeterGraph M).dist k j = 1 := SimpleGraph.dist_eq_one_iff_adj.2 ha
    rw [SimpleGraph.Walk.length_cons] at hp
    omega

theorem pl_dist (hc : (coxeterGraph M).Connected) {s : ℤ} {i : B} (hs : Pl χ (s, i)) : ∀ (r : ℕ) (k : B), (coxeterGraph M).dist k i = r → Pl χ (s + r, k) := by
  intro r
  induction r with
  | zero => intro k h; rw [hc.dist_eq_zero_iff] at h; subst h; simpa using hs
  | succ r ih =>
    intro k h
    obtain ⟨j, hj, hd⟩ := closer hc h
    have := pl_adj cs χ (ih j hd) hj.symm
    push_cast; rwa [← add_assoc]

include hM hω in
/-- the forward support of `<d_y, l_x>` -/
theorem fwd_supp {s : ℤ} {i : B} (hs : Pl χ (s, i)) : ∀ r : ℕ,
    (∀ k, Pl χ (s + r - 1, k) → r ≤ (coxeterGraph M).dist k i → ip M (dd χ (s + r - 1, k)) (ll χ ω (s, i)) = 0) ∧
    ∀ k, Pl χ (s + r, k) → (r < (coxeterGraph M).dist k i → ip M (dd χ (s + r, k)) (ll χ ω (s, i)) = 0) ∧
      ((coxeterGraph M).dist k i = r → 0 < ip M (dd χ (s + r, k)) (ll χ ω (s, i))) := by
  have hc := hM.2
  intro r
  induction r with
  | zero =>
    refine ⟨fun k hk _ => FANPLACE.n3 cs χ hM hω hk hs (Or.inl (by simp)), fun k hk => ⟨fun h => ?_, fun h => ?_⟩⟩
    · rw [FANPLACE.n1e cs χ hM hω hk hs (by simp), ite_eq_right]
      intro e; have := congrArg Prod.snd e; simp only at this; subst this; simp at h
    · rw [Nat.cast_zero, hc.dist_eq_zero_iff] at *
      subst h
      rw [FANPLACE.n1e cs χ hM hω hk hs (by simp), ite_eq_left (by simp)]; norm_num
  | succ r ih =>
    have e0 : s + ((r + 1 : ℕ) : ℤ) - 1 = s + r := by push_cast; ring
    refine ⟨fun k hk h => ?_, fun k hk => ?_⟩
    · rw [e0] at hk ⊢; exact (ih.2 k hk).1 h
    · have hk' : Pl χ (s + r - 1, k) := pl_of_par cs χ hk (by rw [show s + ((r + 1 : ℕ) : ℤ) - (s + r - 1) = 2 by push_cast; ring]; rfl)
      have hm := mesh cs χ (ipl M (ll χ ω (s, i))) hk'
      simp only [ipl_apply] at hm
      rw [show s + (r : ℤ) - 1 + 2 = s + ((r + 1 : ℕ) : ℤ) by push_cast; ring, sub_add_cancel] at hm
      have tri : ∀ j, (coxeterGraph M).Adj k j → (coxeterGraph M).dist k i ≤ (coxeterGraph M).dist j i + 1 := fun j ha => by
        have h2 : (coxeterGraph M).dist k i ≤ (coxeterGraph M).dist k j + (coxeterGraph M).dist j i := hc.dist_triangle
        have h3 : (coxeterGraph M).dist k j = 1 := SimpleGraph.dist_eq_one_iff_adj.2 ha
        omega
      constructor
      · intro h
        rw [ih.1 k hk' (by omega), add_zero] at hm
        rw [hm]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hg : Gm M k j = 0
        · rw [hg, zero_mul]
        · have ha := gm_adj hg
          have := tri j ha
          rw [(ih.2 j (by have := pl_adj cs χ hk' ha; rwa [sub_add_cancel] at this)).1 (by omega), mul_zero]
      · intro h
        rw [ih.1 k hk' (by omega), add_zero] at hm
        rw [hm]
        obtain ⟨j0, hj0, hd0⟩ := closer hc h
        have hpl : ∀ j, (coxeterGraph M).Adj k j → Pl χ (s + r, j) := fun j ha => by have := pl_adj cs χ hk' ha; rwa [sub_add_cancel] at this
        refine Finset.sum_pos' (fun j _ => ?_) ⟨j0, Finset.mem_univ _, mul_pos (gm_pos hj0) ((ih.2 j0 (hpl j0 hj0)).2 hd0)⟩
        by_cases hg : Gm M k j = 0
        · rw [hg, zero_mul]
        · have ha := gm_adj hg
          have := tri j ha
          refine mul_nonneg (gm_nonneg k j) ?_
          rcases (show r = (coxeterGraph M).dist j i ∨ r < (coxeterGraph M).dist j i by omega) with h1 | h1
          · exact ((ih.2 j (hpl j ha)).2 h1.symm).le
          · exact ((ih.2 j (hpl j ha)).1 h1).ge

include hM hω in
theorem dist_bound (k i : B) : (coxeterGraph M).dist k i + 2 ≤ χ.order := by
  by_contra hcon
  have h2 := SGINST.two_le_order cs χ hM
  have hc := hM.2
  have down : ∀ n : ℕ, ∀ k, (coxeterGraph M).dist k i = χ.order - 1 + n → ∃ j, (coxeterGraph M).dist j i = χ.order - 1 := by
    intro n
    induction n with
    | zero => intro k h; exact ⟨k, h⟩
    | succ n ih => intro k h; obtain ⟨j, -, hj⟩ := closer hc (r := χ.order - 1 + n) h; exact ih j hj
  obtain ⟨j, hj⟩ := down ((coxeterGraph M).dist k i - (χ.order - 1)) k (by omega)
  obtain ⟨s, hs⟩ : ∃ s : ℤ, Pl χ (s, i) := by
    cases hc' : χ.colour i
    · exact ⟨0, by unfold Pl; simp [hc']⟩
    · exact ⟨1, by unfold Pl; simp [hc']⟩
  have hp := pl_dist cs χ hc hs _ j hj
  have h3 := ((fwd_supp cs χ hM hω hs (χ.order - 1)).2 j hp).2 hj
  rw [FANPLACE.n3 cs χ hM hω hp hs (Or.inr (Or.inl (by simp only; omega)))] at h3
  exact lt_irrefl _ h3

theorem acy_walk {t : B → ℤ} (ht : IsAcy χ t) {k i : B} (p : (coxeterGraph M).Walk k i) : |t k - t i| ≤ p.length := by
  induction p with
  | nil => simp
  | cons ha q ih =>
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    rw [abs_le] at ih ⊢
    rcases ht.2 _ _ ha with h | h <;> constructor <;> omega

include hM hω in
/-- the times of an acyclic set lie in an interval of length `h - 2` -/
theorem acy_bound {t : B → ℤ} (ht : IsAcy χ t) (k i : B) : t k - t i + 2 ≤ χ.order := by
  obtain ⟨p, hp⟩ := (hM.2.preconnected k i).exists_walk_length_eq_dist
  have h1 := acy_walk cs χ ht p
  have h2 := dist_bound cs χ hM hω k i
  rw [abs_le] at h1
  have : (p.length : ℤ) + 2 ≤ χ.order := by rw [hp]; exact_mod_cast h2
  linarith [h1.2]

include hM hω in
/-- Lemma 1 (b): the labels of an acyclic set form a cluster -/
theorem acy_lists {t : B → ℤ} (ht : IsAcy χ t) {a : B → B →₀ ℝ} (ha : Labels χ a fun i => (t i, i)) : Lists χ a := by
  refine lists_places cs χ hM hω ha (fun i j h => congrArg Prod.snd h) (fun i j => ?_) fun i j hij h => ?_
  · have := acy_bound cs χ hM hω ht i j; simp only; omega
  · simp only at h ⊢
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
    have e : t j = t i - n := by omega
    have := acy_orth cs χ hM hω ht i n j (by rw [← e]; exact ht.1 j) (by rw [← e]) (fun h => hij (congrArg Prod.snd h).symm)
    rwa [← e] at this

include hM in
theorem labels_exist {y : B → ℤ × B} (hy : ∀ j, Pl χ (y j)) : ∃ a, Labels χ a y := by
  choose a ha using fun j => label_exists cs χ hM (hy j)
  exact ⟨a, ha⟩

theorem acy_shift {t : B → ℤ} (ht : IsAcy χ t) (k : ℤ) : IsAcy χ fun i => t i + 2 * k :=
  ⟨fun i => pl_of_par cs χ (ht.1 i) (by rw [show t i - (t i + 2 * k) = 2 * (-k) by ring]; exact Int.mul_emod_right 2 _), fun i j h => by rcases ht.2 i j h with h | h <;> simp only [h] <;> [left; right] <;> ring⟩
end Geo
end PartG
end MOPOLY

namespace MOPOLY
section PartC0
open F1 F16 F74 FANCHAR Polynomial
open HXT41 (levIdx)
open FANPLACE (Pl dd ll ip Gm)
open FANPERRON (Gam)

section Support
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)
variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
variable {st : B → B} (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i))
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

include hM hω in
theorem acy_basis {t : B → ℤ} (ht : IsAcy χ t) : ∃ b : Module.Basis B ℝ (B →₀ ℝ), ∀ i, b i = dd χ (t i, i) := by
  have : Nonempty B := hM.1
  obtain ⟨a, ha⟩ := labels_exist cs χ hM (y := fun i => (t i, i)) ht.1
  have hL := acy_lists cs χ hM hω ht ha
  choose m hm hd using fun i => (ha i).2.2
  obtain ⟨i0, -, h0⟩ := Finset.exists_min_image Finset.univ t ⟨Classical.arbitrary B, Finset.mem_univ _⟩
  have hli := FTCUT.win_lin cs χ hM hL (t i0) m fun i => by
    rw [← hm i]
    have h1 := h0 i (Finset.mem_univ i)
    have h2 := acy_bound cs χ hM hω ht i i0
    simp only
    exact ⟨h1, by omega⟩
  have hli2 : LinearIndependent ℝ fun i => dd χ (t i, i) := by
    have h3 := hli.map' (ρ (χ.prod false)) (LinearMap.ker_eq_bot.2 fun u v h => c0_inj cs χ h)
    have e : (fun i => dd χ (t i, i)) = ρ (χ.prod false) ∘ fun i => lft χ (m i) (a i) := funext fun i => hd i
    rw [e]; exact h3
  let b := basisOfLinearIndependentOfCardEqFinrank hli2 (by rw [Module.finrank_finsupp_self])
  exact ⟨b, fun i => by simp [b]⟩

include hst in
theorem st_adj {i j : B} (h : (coxeterGraph M).Adj i j) : (coxeterGraph M).Adj (st i) (st j) := by
  have hinv := FANPLACE.st_inv cs hst
  apply gm_adj
  have h1 := gm_pos h
  have hne : i ≠ j := h.ne
  have hne' : st i ≠ st j := fun e => hne (hinv.injective e)
  have e : ip M (simpleRoot (st i)) (simpleRoot (st j)) = ip M (simpleRoot i) (simpleRoot j) := by
    rw [← FANPLACE.ip_rep cs (F16.longest cs Set.univ) (simpleRoot i), hst, hst, FANPLACE.ip_neg, FANPLACE.ip_neg', neg_neg]
  unfold Gm at h1 ⊢
  rw [ite_eq_right hne] at h1
  rw [ite_eq_right hne', e]; exact h1.ne'

include hM hω hst in
theorem supp_up {t : B → ℤ} (ht : IsAcy χ t) {b : Module.Basis B ℝ (B →₀ ℝ)} (hb : ∀ i, b i = dd χ (t i, i)) (i : B) {T0 : ℤ} (hT0 : ∀ j, t j + χ.order ≤ T0) :
    ∀ n : ℕ, ∀ u j, T0 - u = n → Pl χ (u, j) → u ≤ t (st j) + χ.order → b.coord i (dd χ (u, j)) ≠ 0 → u ≤ t i + χ.order := by
  have hinv := FANPLACE.st_inv cs hst
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u j hn hp hu h0
    by_contra hcon
    push Not at hcon
    have hp' : Pl χ (t (st j) + χ.order, j) := by
      have := FANPLACE.pl_h cs χ hM hst (ht.1 (st j)); rwa [hinv j] at this
    have hpar := pl_par cs χ hp hp'
    rcases eq_or_lt_of_le hu with h | h
    · have e : dd χ (u, j) = -b (st j) := by
        have := FANPLACE.dd_h cs χ hM hst (t (st j), st j)
        simp only [hinv j] at this
        rw [h, hb, ← this]
      rw [e, map_neg, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply] at h0
      split_ifs at h0 with h1
      · rw [h1] at h; omega
      · simp at h0
    · have hm := mesh cs χ (b.coord i) hp
      have z2 : b.coord i (dd χ (u + 2, j)) = 0 := by
        by_contra hne
        have := ih (n - 2) (by have := hT0 (st j); omega) (u + 2) j (by have := hT0 (st j); omega) (FANPLACE.pl_2 cs χ hp) (by omega) hne
        omega
      have z1 : ∑ k, Gm M j k * b.coord i (dd χ (u + 1, k)) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hg : Gm M j k = 0
        · rw [hg, zero_mul]
        · have ha := gm_adj hg
          have hd := ht.2 _ _ (st_adj cs hst ha)
          rw [show b.coord i (dd χ (u + 1, k)) = 0 from ?_, mul_zero]
          by_contra hne
          have := ih (n - 1) (by have := hT0 (st j); omega) (u + 1) k (by have := hT0 (st j); omega) (pl_adj cs χ hp ha) (by omega) hne
          omega
      rw [z2, z1, zero_add] at hm
      exact h0 hm

theorem supp_low {t : B → ℤ} (ht : IsAcy χ t) {b : Module.Basis B ℝ (B →₀ ℝ)} (hb : ∀ i, b i = dd χ (t i, i)) (i : B) {T0 : ℤ} (hT0 : ∀ j, T0 ≤ t j) :
    ∀ n : ℕ, ∀ u j, u - T0 = n → Pl χ (u, j) → t j ≤ u → b.coord i (dd χ (u, j)) ≠ 0 → t i ≤ u := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u j hn hp hu h0
    by_contra hcon
    push Not at hcon
    have hpar := pl_par cs χ hp (ht.1 j)
    rcases eq_or_lt_of_le hu with h | h
    · rw [← h, ← hb, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply] at h0
      split_ifs at h0 with h1
      · rw [h1] at h; omega
      · simp at h0
    · have hp2 : Pl χ (u - 2, j) := pl_of_par cs χ hp (by omega)
      have hm := mesh cs χ (b.coord i) hp2
      rw [sub_add_cancel, show u - 2 + 1 = u - 1 by ring] at hm
      have z2 : b.coord i (dd χ (u - 2, j)) = 0 := by
        by_contra hne
        have := ih (n - 2) (by have := hT0 j; omega) (u - 2) j (by have := hT0 j; omega) hp2 (by omega) hne
        omega
      have z1 : ∑ k, Gm M j k * b.coord i (dd χ (u - 1, k)) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hg : Gm M j k = 0
        · rw [hg, zero_mul]
        · have ha := gm_adj hg
          have hd := ht.2 _ _ ha
          rw [show b.coord i (dd χ (u - 1, k)) = 0 from ?_, mul_zero]
          by_contra hne
          have := ih (n - 1) (by have := hT0 j; omega) (u - 1) k (by have := hT0 j; omega) (by have := pl_adj cs χ hp2 ha; rwa [show u - 2 + 1 = u - 1 by ring] at this) (by omega) hne
          omega
      rw [z2, z1, add_zero] at hm
      exact h0 hm

include hM hω hst in
/-- Lemma 1 (c), (d): the polynomial of an acyclic cluster and any cluster with its lifts in the region -/
theorem region {t : B → ℤ} (ht : IsAcy χ t) {a a' : B → B →₀ ℝ} (ha : Labels χ a fun i => (t i, i)) (ha' : Lists χ a') {y : B → ℤ × B} (hy : ∀ j, At χ (a' j) (y j))
    (hr : ∀ j, t (y j).2 ≤ (y j).1 ∧ (y j).1 ≤ t (st (y j).2) + χ.order) {G : Matrix B B ℝ} (hG : ∀ j, dd χ (y j) = ∑ i, G i j • dd χ (t i, i)) :
    ∃ P : ℝ[X], P.Monic ∧ MoPoly χ a a' P ∧ G.det ≠ 0 ∧ (Matrix.of fun i j => Chebyshev.S ℝ ((y j).1 - t i) * C (G i j) : Matrix B B ℝ[X]).det = C G.det * P := by
  have : Nonempty B := hM.1
  obtain ⟨b, hb⟩ := acy_basis cs χ hM hω ht
  have hco : ∀ i j, b.coord i (dd χ (y j)) = G i j := fun i j => by
    rw [hG j, map_sum, Finset.sum_eq_single i]
    · rw [map_smul, ← hb, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    · intro k _ hk; rw [map_smul, ← hb, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne (by first | exact hk | exact hk.symm), smul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  obtain ⟨i0, -, h0⟩ := Finset.exists_min_image Finset.univ t ⟨Classical.arbitrary B, Finset.mem_univ _⟩
  obtain ⟨i1, -, h1⟩ := Finset.exists_max_image Finset.univ t ⟨Classical.arbitrary B, Finset.mem_univ _⟩
  refine mo_places cs χ hM (acy_lists cs χ hM hω ht ha) ha' (x := fun i _ => (t i, i)) (fun i _ => (ha i).2) hy hG fun i j hg => ?_
  rw [← hco] at hg
  have h0' := h0 (y j).2 (Finset.mem_univ _)
  have h1' := h1 (st (y j).2) (Finset.mem_univ _)
  have e1 := supp_up cs χ hM hω hst ht hb i (T0 := t i1 + χ.order) (fun j => by have := h1 j (Finset.mem_univ _); omega) (t i1 + χ.order - (y j).1).toNat (y j).1 (y j).2
    (by have := (hr j).2; rw [Int.toNat_of_nonneg (by omega)]) (hy j).1 (hr j).2 hg
  have e2 := supp_low cs χ ht hb i (T0 := t i0) (fun j => h0 j (Finset.mem_univ _)) ((y j).1 - t i0).toNat (y j).1 (y j).2
    (by have := (hr j).1; rw [Int.toNat_of_nonneg (by omega)]) (hy j).1 (hr j).1 hg
  simp only; constructor <;> omega

include hM in
theorem ord_nonneg : (2 : ℤ) ≤ χ.order := by exact_mod_cast SGINST.two_le_order cs χ hM
end Support
end PartC0
end MOPOLY

/-! ### part S -/
namespace MOPOLY
section PartS
open F1 F16 F74 FANCHAR Polynomial
open HXT41 (levIdx)
open FANPLACE (Pl dd ll ip Gm)
open FANPERRON (Gam)

section Slices
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

theorem sl_acy (T : ℤ) : IsAcy χ (sl χ T) := by
  have hp : ∀ j, Pl χ (sl χ T j, j) := fun j => by
    unfold Pl sl
    simp only
    split_ifs with h
    · exact h
    · have h2 : decide ((T + 1) % 2 = 1) = !decide (T % 2 = 1) := SGINST.tc_succ T
      rw [h2]; revert h; cases χ.colour j <;> cases decide (T % 2 = 1) <;> decide
  refine ⟨hp, fun i j h => ?_⟩
  have h1 := adj_colour cs χ h
  unfold sl
  split_ifs with h2 h3 h3
  · exact absurd (h2.trans h3.symm) h1.symm
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exfalso; revert h1 h2 h3; cases χ.colour i <;> cases χ.colour j <;> cases decide (T % 2 = 1) <;> decide

theorem gam_eq (i j : B) : Gam M i j = Gm M i j := rfl

theorem cr_zero : cr χ 0 = χ.colour := by funext j; unfold cr; cases χ.colour j <;> simp

theorem gam_bip (r : ℤ) : Bip (cr χ r) (Gam M) := fun i j h => by
  have h1 := adj_colour cs χ (gm_adj h)
  unfold cr
  revert h1; cases χ.colour i <;> cases χ.colour j <;> cases decide (r % 2 = 1) <;> decide

theorem gam_herm : (Gam M).IsHermitian := by
  ext i j; rw [Matrix.conjTranspose_apply, star_trivial, gam_eq, gam_eq, gm_symm]

/-- the time in the slice with the difference `T`, counted from `r` -/
def slg (c : B → Bool) (T : ℤ) (j : B) : ℤ := if c j = decide (T % 2 = 1) then T else T + 1

theorem sl_add (r T : ℤ) (j : B) : sl χ (r + T) j = r + slg (cr χ r) T j := by
  have hd : decide ((r + T) % 2 = 1) = (decide (r % 2 = 1) != decide (T % 2 = 1)) := by
    rcases Int.emod_two_eq_zero_or_one r with h | h <;> rcases Int.emod_two_eq_zero_or_one T with h' | h' <;> simp [Int.add_emod, h, h']
  unfold sl slg cr
  rw [hd]
  cases χ.colour j <;> cases decide (r % 2 = 1) <;> cases decide (T % 2 = 1) <;> simp <;> ring

/-- the coefficients of `d_(r+n,j)` in the roots of the slice `S_r` -/
noncomputable def Mn (M : CoxeterMatrix B) (c : B → Bool) (n : ℤ) (i j : B) : ℝ :=
  if c i = true then (aeval (Gam M) (Chebyshev.S ℝ (n - 1))) i j else -(aeval (Gam M) (Chebyshev.S ℝ (n - 2))) i j

theorem Mn_two (c : B → Bool) (n : ℤ) (i j : B) : Mn M c (n + 2) i j = ∑ k, Gm M j k * Mn M c (n + 1) i k - Mn M c n i j := by
  have key : ∀ m : ℤ, (aeval (Gam M) (Chebyshev.S ℝ (m + 1))) i j = ∑ k, Gm M j k * (aeval (Gam M) (Chebyshev.S ℝ m)) i k - (aeval (Gam M) (Chebyshev.S ℝ (m - 1))) i j := by
    intro m
    rw [Chebyshev.S_add_one, mul_comm, map_sub, map_mul, aeval_X, Matrix.sub_apply, Matrix.mul_apply]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [gam_eq, gm_symm, mul_comm]
  unfold Mn
  split_ifs with h
  · have := key n
    rw [show n + 2 - 1 = n + 1 by ring, this]; simp only [add_sub_cancel_right]
  · have := key (n - 1)
    rw [sub_add_cancel, show n - 1 - 1 = n - 2 by ring] at this
    rw [show n + 2 - 2 = n by ring, this]
    simp only [show n + 1 - 2 = n - 1 by ring, mul_neg, Finset.sum_neg_distrib]; ring

theorem slg_zero (c : B → Bool) (i : B) : slg c 0 i = if c i = true then 1 else 0 := by
  unfold slg; cases c i <;> simp

theorem slice_exp (r : ℤ) : ∀ n : ℕ, ∀ j, Pl χ (r + (n : ℤ), j) → dd χ (r + (n : ℤ), j) = ∑ i, Mn M (cr χ r) n i j • dd χ (r + slg (cr χ r) 0 i, i) := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero =>
    intro j hj
    have hc : cr χ r j = false := by unfold Pl at hj; unfold cr; simp only [Nat.cast_zero, add_zero] at hj; rw [ite_eq_left hj]
    rw [Finset.sum_eq_single j]
    · rw [slg_zero, hc]; unfold Mn; rw [hc]
      simp [Chebyshev.S_neg_two]
    · intro i _ hij
      unfold Mn
      split_ifs
      · simp [Chebyshev.S_neg_one]
      · simp [Chebyshev.S_neg_two, Matrix.one_apply_ne hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  | one =>
    intro j hj
    have hc : cr χ r j = true := by
      unfold Pl at hj; unfold cr
      have h2 : decide ((r + 1) % 2 = 1) = !decide (r % 2 = 1) := SGINST.tc_succ r
      simp only [Nat.cast_one] at hj
      rw [h2] at hj; rw [hj]; cases decide (r % 2 = 1) <;> simp
    rw [Finset.sum_eq_single j]
    · rw [slg_zero, hc]; unfold Mn; rw [hc]
      simp
    · intro i _ hij
      unfold Mn
      split_ifs
      · simp [Matrix.one_apply_ne hij]
      · simp [Chebyshev.S_neg_one]
    · intro h; exact absurd (Finset.mem_univ j) h
  | more n h0 h1 =>
    intro j hj
    have e2 : r + ((n + 2 : ℕ) : ℤ) = r + n + 2 := by push_cast; ring
    have e1 : r + ((n + 1 : ℕ) : ℤ) = r + n + 1 := by push_cast; ring
    have hj0 : Pl χ (r + (n : ℤ), j) := pl_of_par cs χ hj (by rw [e2]; omega)
    have hm := FANPLACE.n5 cs χ (x := (r + (n : ℤ), j)) hj0
    simp only at hm
    rw [e2, eq_sub_of_add_eq hm, h0 j hj0]
    have hs : ∑ k, Gm M j k • dd χ (r + (n : ℤ) + 1, k) = ∑ i, (∑ k, Gm M j k * Mn M (cr χ r) ((n : ℤ) + 1) i k) • dd χ (r + slg (cr χ r) 0 i, i) := by
      simp only [Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hg : Gm M j k = 0
      · simp [hg]
      · have := h1 k (by rw [e1]; exact pl_adj cs χ hj0 (gm_adj hg))
        rw [e1] at this
        push_cast at this
        rw [this, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [smul_smul]
    rw [hs, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_smul, show ((n + 2 : ℕ) : ℤ) = n + 2 by push_cast; ring, Mn_two]

theorem S_par {c : B → Bool} {Γ : Matrix B B ℝ} (h : Bip c Γ) {n : ℤ} (hn : -2 ≤ n) {i j : B} (h0 : (aeval Γ (Chebyshev.S ℝ n)) i j ≠ 0) : c i = if Even n then c j else !c j := by
  have h1 := congrFun (congrFun ((S_E h n hn).1 (c j)) i) j
  unfold E at h1
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, pm_apply, ite_eq_left rfl, mul_one] at h1
  by_contra hne
  rw [ite_eq_right hne, zero_mul] at h1
  exact h0 (C_eq_zero.1 h1)

/-- the matrix of the pair of slices is `HT` -/
theorem HT_eq {c : B → Bool} (hb : Bip c (Gam M)) (T : ℕ) : (Matrix.of fun i j => Chebyshev.S ℝ (slg c T j - slg c 0 i) * C (Mn M c (slg c T j) i j) : Matrix B B ℝ[X]) = HT c (Gam M) T := by
  ext1 i j
  have par : ∀ n : ℤ, -2 ≤ n → c i ≠ (if Even n then c j else !c j) → (aeval (Gam M) (Chebyshev.S ℝ n)) i j = 0 := fun n hn hne => by
    by_contra h0; exact hne (S_par hb hn h0)
  have p0 := par (T : ℤ) (by omega)
  have p1 := par ((T : ℤ) - 1) (by omega)
  have p2 := par ((T : ℤ) - 2) (by omega)
  unfold HT Hm E Mn
  rw [Matrix.of_apply, slg_zero]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_mul, pm_apply, smul_eq_mul]
  have hd : decide ((T : ℤ) % 2 = 1) = !decide (Even (T : ℤ)) := by
    rw [← decide_not, decide_eq_decide, Int.not_even_iff]
  have e1 : Even ((T : ℤ) - 1) ↔ ¬ Even (T : ℤ) := Int.even_sub_one
  have e2 : Even ((T : ℤ) - 2) ↔ Even (T : ℤ) := by rw [show (T : ℤ) - 2 = T - 1 - 1 by ring, Int.even_sub_one, e1, not_not]
  simp only [e1, e2] at p1 p2
  unfold slg
  rw [hd]
  by_cases hT : Even (T : ℤ)
  · simp only [hT, not_true, ite_true, ite_false, decide_true, Bool.not_true] at p0 p1 p2 ⊢
    cases hi : c i <;> cases hj : c j <;> simp only [hi, hj] at p0 p1 p2 ⊢ <;>
      simp only [Bool.not_false, Bool.not_true, ne_eq, not_true, not_false_iff, Bool.false_eq_true, Bool.true_eq_false, forall_true_left, false_imp_iff, reduceCtorEq] at p0 p1 p2 ⊢ <;>
      simp [*, add_sub_cancel_right, show (T : ℤ) + 1 - 2 = T - 1 by ring]
  · simp only [hT, not_false_iff, ite_true, ite_false, decide_false, Bool.not_false] at p0 p1 p2 ⊢
    cases hi : c i <;> cases hj : c j <;> simp only [hi, hj] at p0 p1 p2 ⊢ <;>
      simp only [Bool.not_false, Bool.not_true, ne_eq, not_true, not_false_iff, Bool.false_eq_true, Bool.true_eq_false, forall_true_left, false_imp_iff, reduceCtorEq] at p0 p1 p2 ⊢ <;>
      simp [*, add_sub_cancel_right, show (T : ℤ) + 1 - 2 = T - 1 by ring]

theorem sl_two (r : ℤ) (j : B) : sl χ r j = r ∨ sl χ r j = r + 1 := by unfold sl; split_ifs <;> simp

include hM in
/-- two slices, matrix form -/
theorem slices (r : ℤ) {T : ℕ} (hT : T ≤ χ.order) {a a' : B → B →₀ ℝ} (ha : Labels χ a fun i => (sl χ r i, i)) (ha' : Labels χ a' fun i => (sl χ (r + T) i, i)) :
    Lists χ a ∧ Lists χ a' ∧ ∃ P : ℝ[X], P.Monic ∧ MoPoly χ a a' P ∧ ∃ d : ℝ, d ≠ 0 ∧ (HT (cr χ r) (Gam M) T).det = C d * P := by
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨st, hst⟩ := FANPLACE.ex_st cs
  have h0 := sl_acy cs χ r
  have h1 := sl_acy cs χ (r + T)
  have hL := acy_lists cs χ hM hω h1 ha'
  refine ⟨acy_lists cs χ hM hω h0 ha, hL, ?_⟩
  have hnn : ∀ j, ∃ n : ℕ, slg (cr χ r) T j = n := fun j => by
    unfold slg; split_ifs
    · exact ⟨T, rfl⟩
    · exact ⟨T + 1, by push_cast; ring⟩
  have hinv := FANPLACE.st_inv cs hst
  have hr : ∀ j, sl χ r j ≤ sl χ (r + T) j ∧ sl χ (r + T) j ≤ sl χ r (st j) + χ.order := by
    intro j
    have p1 := pl_par cs χ (h1.1 j) (h0.1 j)
    have hp' : Pl χ (sl χ r (st j) + χ.order, j) := by
      have := FANPLACE.pl_h cs χ hM hst (h0.1 (st j)); rwa [hinv j] at this
    have p2 := pl_par cs χ (h1.1 j) hp'
    have b1 := sl_two cs χ r j
    have b2 := sl_two cs χ r (st j)
    have b3 := sl_two cs χ (r + T) j
    have : (T : ℤ) ≤ χ.order := by exact_mod_cast hT
    omega
  have e0 : ∀ i, sl χ r i = r + slg (cr χ r) 0 i := fun i => by rw [← sl_add, add_zero]
  obtain ⟨P, m1, m2, m3, m4⟩ := region cs χ hM hω hst h0 ha hL (y := fun j => (sl χ (r + T) j, j)) (fun j => (ha' j).2) hr (G := Matrix.of fun i j => Mn M (cr χ r) (slg (cr χ r) T j) i j) (fun j => by
    obtain ⟨n, hn⟩ := hnn j
    have hp := h1.1 j
    rw [sl_add, hn] at hp
    simp only [Matrix.of_apply, hn, sl_add, e0]
    exact slice_exp cs χ r n j hp)
  refine ⟨P, m1, m2, _, m3, ?_⟩
  rw [← m4, ← HT_eq (gam_bip cs χ r) T]
  congr 1; ext1 i j
  rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, e0, sl_add]
  congr 2; ring

include hM in
/-- `det(m - Mo) = [h+1]_m ^ |I_(r+1)|` -/
theorem slice_h1 (r : ℤ) {a a' : B → B →₀ ℝ} (ha : Labels χ a fun i => (sl χ r i, i)) (ha' : Labels χ a' fun i => (sl χ (r + (χ.order + 1 : ℕ)) i, i)) :
    MoPoly χ a a' (Chebyshev.S ℝ (χ.order : ℤ) ^ (Finset.univ.filter fun i => cr χ r i = true).card) := by
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨st, hst⟩ := FANPLACE.ex_st cs
  have hinv := FANPLACE.st_inv cs hst
  have h0 := sl_acy cs χ r
  have h1 := sl_acy cs χ (r + (χ.order + 1 : ℕ))
  have e0 : ∀ i, sl χ r i = if cr χ r i = true then r + 1 else r := fun i => by unfold sl cr; split_ifs <;> simp_all
  -- the time over a node of the second slice
  have e1 : ∀ i, sl χ (r + (χ.order + 1 : ℕ)) (st i) = if cr χ r i = true then r + 1 + χ.order else r + (χ.order + 2) := fun i => by
    have hp := pl_par cs χ (h1.1 (st i)) (FANPLACE.pl_h cs χ hM hst (h0.1 i))
    have b := sl_two cs χ (r + (χ.order + 1 : ℕ)) (st i)
    rw [e0 i] at hp
    push_cast at b hp ⊢
    split_ifs at hp ⊢ <;> omega
  -- the shifted place has the same label
  have hsh : ∀ i, cr χ r i = false → At χ (a i) (r + (χ.order + 2), st i) := fun i hi => by
    obtain ⟨hp, m, hm, hd⟩ := (ha i).2
    have hr : sl χ r i = r := by rw [e0, hi]; simp
    simp only at hp hm hd
    rw [hr] at hp hm hd
    have hp1 := FANPLACE.pl_2 cs χ (FANPLACE.pl_h cs χ hM hst hp)
    have ee : ((r + (χ.order : ℤ), st i).1 + 2, (r + (χ.order : ℤ), st i).2) = (r + ((χ.order : ℤ) + 2), st i) := by simp only; rw [add_assoc]
    rw [ee] at hp1
    refine ⟨hp1, m + 1, ?_, ?_⟩
    · simp only at hm ⊢; rw [hm]; unfold time; ring
    · have e2 := FANPLACE.dd_2 cs χ (r + (χ.order : ℤ), st i)
      rw [ee] at e2
      have e3 := FANPLACE.dd_h cs χ hM hst (r, i)
      simp only at e3
      rw [e2, e3, hd, map_neg, FANPLACE.gam_c0, ← map_neg]
      congr 1
      rw [show m + 1 = 1 + m by ring, FANTWO.lft_add cs χ]
      conv_rhs => rw [show ∀ v, lft χ 1 v = (-1 : ℝ) ^ (1 : ℤ) • F16.CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ (1 : ℤ)) v from fun v => rfl]
      rw [zpow_one, zpow_one, neg_one_smul]
  have hx1 : ∀ i, cr χ r i = true → At χ (a i) (r + 1, i) := fun i hi => by
    have := (ha i).2; simp only at this; rwa [e0, hi, ite_eq_left rfl] at this
  let x : B → B → ℤ × B := fun i _ => if cr χ r i = true then (r + 1, i) else (r + (χ.order + 2), st i)
  have hx : ∀ i j, At χ (a i) (x i j) := fun i j => by
    change At χ (a i) (if cr χ r i = true then (r + 1, i) else (r + (χ.order + 2), st i))
    split_ifs with h
    · exact hx1 i h
    · exact hsh i (by simpa using h)
  obtain ⟨P, m1, m2, m3, m4⟩ := mo_places cs χ hM (acy_lists cs χ hM hω h0 ha) (acy_lists cs χ hM hω h1 ha') (x := x) (y := fun j => (sl χ (r + (χ.order + 1 : ℕ)) j, j)) hx (fun j => (ha' j).2)
    (G := Matrix.of fun i j => if i = st j then (if cr χ r i = true then -1 else 1) else 0)
    (fun j => by
      rw [Finset.sum_eq_single (st j)]
      · rw [Matrix.of_apply, ite_eq_left rfl]
        have e2 := e1 (st j)
        rw [hinv j] at e2
        change dd χ (sl χ (r + (χ.order + 1 : ℕ)) j, j) = _ • dd χ (if cr χ r (st j) = true then (r + 1, st j) else (r + (χ.order + 2), st (st j)))
        rw [e2, hinv j]
        split_ifs with h
        · have e3 := FANPLACE.dd_h cs χ hM hst (r + 1, st j)
          simp only [hinv j] at e3
          rw [e3, neg_one_smul]
        · rw [one_smul]
      · intro i _ hi; rw [Matrix.of_apply, ite_eq_right hi, zero_smul]
      · intro h; exact absurd (Finset.mem_univ _) h)
    (fun i j h => by
      rw [Matrix.of_apply] at h
      have hi : i = st j := by by_contra hne; exact h (ite_eq_right hne)
      have e2 := e1 i
      rw [hi, hinv j] at e2
      change sl χ (r + (χ.order + 1 : ℕ)) j - χ.order ≤ (if cr χ r i = true then (r + 1, i) else (r + (χ.order + 2), st i)).1 ∧ (if cr χ r i = true then (r + 1, i) else (r + (χ.order + 2), st i)).1 ≤ sl χ (r + (χ.order + 1 : ℕ)) j + 1
      rw [e2, hi]
      have := ord_nonneg cs χ hM
      split_ifs <;> simp only <;> constructor <;> omega)
  let D : Matrix B B ℝ[X] := Matrix.diagonal fun i => if cr χ r i = true then -Chebyshev.S ℝ (χ.order : ℤ) else 1
  have hD : (Matrix.of fun i j => Chebyshev.S ℝ (sl χ (r + (χ.order + 1 : ℕ)) j - (x i j).1) * C ((Matrix.of fun i j => if i = st j then (if cr χ r i = true then (-1 : ℝ) else 1) else 0) i j) : Matrix B B ℝ[X]) = D.submatrix id hinv.toPerm := by
    ext1 i j
    rw [Matrix.of_apply, Matrix.of_apply, Matrix.submatrix_apply]
    change _ = Matrix.diagonal _ i (st j)
    rw [Matrix.diagonal_apply]
    by_cases hi : i = st j
    · rw [ite_eq_left hi, ite_eq_left hi]
      have e2 := e1 i
      rw [hi, hinv j] at e2
      change Chebyshev.S ℝ (sl χ (r + (χ.order + 1 : ℕ)) j - (if cr χ r i = true then (r + 1, i) else (r + (χ.order + 2), st i)).1) * _ = _
      rw [e2, hi]
      split_ifs with h
      · simp only [add_sub_cancel_left]; rw [C_neg, C_1]; ring
      · simp only [sub_self]; rw [C_1, Chebyshev.S_zero, mul_one]
    · rw [ite_eq_right hi, ite_eq_right hi, C_0, mul_zero]
  have hdet : D.det ^ 2 = (Chebyshev.S ℝ (χ.order : ℤ) ^ (Finset.univ.filter fun i => cr χ r i = true).card) ^ 2 := by
    rw [Matrix.det_diagonal, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, neg_pow, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, one_mul]
  have hsq : ((C (Matrix.of fun i j => if i = st j then (if cr χ r i = true then (-1 : ℝ) else 1) else 0 : Matrix B B ℝ).det) * P) ^ 2 = (Chebyshev.S ℝ (χ.order : ℤ) ^ (Finset.univ.filter fun i => cr χ r i = true).card) ^ 2 := by
    rw [← m4]
    refine Eq.trans (congrArg (fun A : Matrix B B ℝ[X] => A.det ^ 2) hD) ?_
    rw [Matrix.det_permute', mul_pow, hdet]
    rcases Int.units_eq_one_or (Equiv.Perm.sign hinv.toPerm) with h | h <;> rw [h] <;> simp
  rw [← sq_cancel m1 ((S_monic χ.order).1.pow _) hsq]
  exact m2
end Slices
end PartS
end MOPOLY

/-! ### part R -/
namespace MOPOLY
section PartR
open F1 F16 F74 FANCHAR Polynomial
open HXT41 (levIdx)
open FANPLACE (Pl dd ll ip Gm)

section Lau
variable {B : Type} [Fintype B] [DecidableEq B]

theorem lau {G : B → B → ℝ} {K : B → B → ℝ} {E F : B → B → ℤ}
    (h : ∀ z : ℝ, z ≠ 0 → (Matrix.of fun b i => K i b * z ^ F i b : Matrix B B ℝ) * (Matrix.of fun i j => G i j * z ^ (-E i j)) = 1) {z : ℝ} (hz : z ≠ 0) :
    (Matrix.of fun i j => G i j * z ^ E i j : Matrix B B ℝ).det * (Matrix.of fun i j => G i j * z ^ (-E i j) : Matrix B B ℝ).det = (Matrix.of G : Matrix B B ℝ).det ^ 2 := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i j, |E i j| ≤ N ∧ |F i j| ≤ N := by
    refine ⟨∑ i, ∑ j, ((E i j).natAbs + (F i j).natAbs), fun i j => ?_⟩
    have h1 : (E i j).natAbs + (F i j).natAbs ≤ ∑ i, ∑ j, ((E i j).natAbs + (F i j).natAbs) :=
      (Finset.single_le_sum (f := fun j => (E i j).natAbs + (F i j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, ((E i j).natAbs + (F i j).natAbs)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    have h2 : |E i j| = ((E i j).natAbs : ℤ) := (Int.natCast_natAbs _).symm
    have h3 : |F i j| = ((F i j).natAbs : ℤ) := (Int.natCast_natAbs _).symm
    rw [h2, h3]
    constructor <;> exact_mod_cast (by omega)
  let A : ℝ[X] := (Matrix.of fun i j => C (G i j) * X ^ ((N : ℤ) - E i j).toNat : Matrix B B ℝ[X]).det
  let Q : ℝ[X] := (Matrix.of fun b i => C (K i b) * X ^ ((N : ℤ) + F i b).toNat : Matrix B B ℝ[X]).det
  have hA : ∀ z : ℝ, z ≠ 0 → A.eval z = (z ^ N) ^ Fintype.card B * (Matrix.of fun i j => G i j * z ^ (-E i j) : Matrix B B ℝ).det := fun z hz => by
    rw [← Matrix.det_smul, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1; ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.of_apply, Polynomial.coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X, smul_eq_mul]
    have h1 := (hN i j).1
    rw [abs_le] at h1
    rw [← zpow_natCast z, Int.toNat_of_nonneg (by omega), sub_eq_add_neg, zpow_add₀ hz, zpow_natCast]; ring
  have hQ : ∀ z : ℝ, z ≠ 0 → Q.eval z = (z ^ N) ^ Fintype.card B * (Matrix.of fun b i => K i b * z ^ F i b : Matrix B B ℝ).det := fun z hz => by
    rw [← Matrix.det_smul, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1; ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.of_apply, Polynomial.coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X, smul_eq_mul]
    have h1 := (hN j i).2
    rw [abs_le] at h1
    rw [← zpow_natCast z, Int.toNat_of_nonneg (by omega), zpow_add₀ hz, zpow_natCast]; ring
  have hAQ : A * Q = X ^ (N * Fintype.card B + N * Fintype.card B) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.Ioi_infinite (0 : ℝ)).mono fun z hz => ?_)
    have hz : z ≠ 0 := ne_of_gt hz
    have h1 := congrArg Matrix.det (h z hz)
    rw [Matrix.det_mul, Matrix.det_one] at h1
    simp only [Set.mem_setOf_eq]
    rw [eval_mul, hA z hz, hQ z hz, eval_pow, eval_X, pow_add, pow_mul]
    linear_combination ((z ^ N) ^ Fintype.card B) ^ 2 * h1
  obtain ⟨k, -, u, hu⟩ := (dvd_prime_pow prime_X _).1 (Dvd.intro _ hAQ)
  obtain ⟨r, hr, hru⟩ := Polynomial.isUnit_iff.1 u.isUnit
  have hr0 : r ≠ 0 := hr.ne_zero
  have hAe : ∀ z : ℝ, A.eval z = r⁻¹ * z ^ k := fun z => by
    have := congrArg (Polynomial.eval z) hu
    rw [← hru, eval_mul, eval_C, eval_pow, eval_X] at this
    field_simp; linarith
  have h1 := hA z hz
  have h2 := hA z⁻¹ (inv_ne_zero hz)
  have h3 := hA 1 one_ne_zero
  rw [hAe] at h1 h2 h3
  simp only [one_pow, mul_one, one_zpow, one_mul] at h3
  simp only [inv_zpow', neg_neg] at h2
  change _ = (Matrix.of G : Matrix B B ℝ).det at h3
  have hzk : z ^ k ≠ 0 := pow_ne_zero _ hz
  have hzn : (z ^ N) ^ Fintype.card B ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hz)
  rw [← h3]
  have h4 : (r⁻¹ * z⁻¹ ^ k) * (r⁻¹ * z ^ k) = r⁻¹ ^ 2 := by rw [inv_pow]; field_simp
  rw [h1, h2, inv_pow, inv_pow] at h4
  rw [← h4]; field_simp

theorem sinh_S (θ : ℝ) (n : ℤ) : (Chebyshev.S ℝ (n - 1)).eval (2 * Real.cosh θ) * (2 * Real.sinh θ) = Real.exp θ ^ n - Real.exp θ ^ (-n) := by
  have := Chebyshev.S_two_mul_real_cosh θ (n - 1)
  rw [show ((n - 1 : ℤ) : ℝ) + 1 = n by push_cast; ring, Real.sinh_eq (n * θ)] at this
  rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.exp_mul, ← Real.exp_mul]
  push_cast
  rw [show θ * -(n : ℝ) = -(n * θ) by ring, show θ * (n : ℝ) = n * θ by ring]
  linarith

/-- the determinants of an exponent matrix and of its inverse give the same monic polynomial -/
theorem rev_det {G : B → B → ℝ} {K : B → B → ℝ} {E F : B → B → ℤ}
    (h : ∀ z : ℝ, z ≠ 0 → (Matrix.of fun b i => K i b * z ^ F i b : Matrix B B ℝ) * (Matrix.of fun i j => G i j * z ^ (-E i j)) = 1)
    {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic) {c d : ℝ} (hc : c ≠ 0) (hG : (Matrix.of G : Matrix B B ℝ).det ≠ 0)
    (h1 : (Matrix.of fun i j => Chebyshev.S ℝ (E i j - 1) * C (G i j) : Matrix B B ℝ[X]).det = C c * P)
    (h2 : (Matrix.of fun b i => Chebyshev.S ℝ (F i b - 1) * C (K i b) : Matrix B B ℝ[X]).det = C d * Q) : P = Q := by
  set g := (Matrix.of G : Matrix B B ℝ).det
  have key : ∀ θ : ℝ, 0 < θ → (C (d * g ^ 2) * Q).eval (2 * Real.cosh θ) = (C c * P).eval (2 * Real.cosh θ) := by
    intro θ hθ
    have hz : Real.exp θ ≠ 0 := (Real.exp_pos θ).ne'
    set z := Real.exp θ
    have hs : 2 * Real.sinh θ ≠ 0 := by have := Real.sinh_pos_iff.2 hθ; positivity
    set GG := (Matrix.of fun i j => G i j * z ^ E i j : Matrix B B ℝ)
    set GG' := (Matrix.of fun i j => G i j * z ^ (-E i j) : Matrix B B ℝ)
    set KK := (Matrix.of fun b i => K i b * z ^ F i b : Matrix B B ℝ)
    set KK' := (Matrix.of fun b i => K i b * z ^ (-F i b) : Matrix B B ℝ)
    have e1 : KK * GG' = 1 := h z hz
    have e2 : KK' * GG = 1 := by
      have := h z⁻¹ (inv_ne_zero hz)
      simp only [inv_zpow', neg_neg] at this
      exact this
    have e3 : GG * KK' = 1 := mul_eq_one_comm.1 e2
    set H := (Matrix.of fun i j => (Chebyshev.S ℝ (E i j - 1)).eval (2 * Real.cosh θ) * G i j : Matrix B B ℝ) with hH
    set H' := (Matrix.of fun b i => (Chebyshev.S ℝ (F i b - 1)).eval (2 * Real.cosh θ) * K i b : Matrix B B ℝ) with hH'
    have e4 : (2 * Real.sinh θ) • H = GG - GG' := by
      ext i j
      have := sinh_S θ (E i j)
      change (2 * Real.sinh θ) * (_ * G i j) = G i j * z ^ E i j - G i j * z ^ (-E i j)
      linear_combination G i j * this
    have e5 : (2 * Real.sinh θ) • H' = KK - KK' := by
      ext b i
      have := sinh_S θ (F i b)
      change (2 * Real.sinh θ) * (_ * K i b) = K i b * z ^ F i b - K i b * z ^ (-F i b)
      linear_combination K i b * this
    have e6 : H' = KK * H * KK' := by
      have : (2 * Real.sinh θ) • H' = (2 * Real.sinh θ) • (KK * H * KK') := by
        rw [← smul_mul_assoc, ← mul_smul_comm, e4, e5, mul_sub, sub_mul, e1, one_mul, mul_assoc, e3, mul_one]
      exact smul_right_injective _ hs this
    have l1 := lau h hz
    have d1 := congrArg Matrix.det e1
    have d2 := congrArg Matrix.det e2
    have d3 := congrArg Matrix.det e6
    rw [Matrix.det_mul, Matrix.det_one] at d1 d2
    rw [Matrix.det_mul, Matrix.det_mul] at d3
    change GG.det * GG'.det = g ^ 2 at l1
    have v1 : H.det = (C c * P).eval (2 * Real.cosh θ) := by
      rw [← h1, ← Polynomial.coe_evalRingHom, RingHom.map_det]; congr 1; ext i j; simp [hH]
    have v2 : H'.det = (C d * Q).eval (2 * Real.cosh θ) := by
      rw [← h2, ← Polynomial.coe_evalRingHom, RingHom.map_det]; congr 1; ext i j; simp [hH']
    rw [← v1, C_mul, mul_right_comm, eval_mul, ← v2, d3, eval_C, ← l1]
    linear_combination H.det * KK'.det * GG.det * d1 + H.det * d2
  have hall : C (d * g ^ 2) * Q = C c * P := by
    have hinf : ((fun θ : ℝ => 2 * Real.cosh θ) '' Set.Ioi 0).Infinite := (Set.Ioi_infinite (0 : ℝ)).image fun x hx y hy hxy =>
      Real.cosh_strictMonoOn.injOn (Set.mem_Ici.2 (le_of_lt hx)) (Set.mem_Ici.2 (le_of_lt hy)) (by simpa using hxy)
    refine Polynomial.eq_of_infinite_eval_eq _ _ (hinf.mono ?_)
    rintro _ ⟨θ, hθ, rfl⟩
    exact key θ hθ
  have hl := congrArg leadingCoeff hall
  rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_C, hP.leadingCoeff, hQ.leadingCoeff, mul_one, mul_one] at hl
  rw [hl] at hall
  exact (mul_left_cancel₀ (C_ne_zero.2 hc) hall).symm
end Lau

section Rev
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

theorem pl_neg {x : ℤ × B} (h : Pl χ x) : Pl χ (-x.1, x.2) := by
  unfold Pl at h ⊢; rw [h]; simp only; rw [decide_eq_decide]; omega

theorem rev_nat : ∀ n : ℕ, ∀ j, Pl χ ((n : ℤ), j) → dd χ (-(n : ℤ), j) = -ρ (χ.prod false) (dd χ ((n : ℤ), j)) := by
  have hs : ∀ t j, Pl χ (t, j) → ρ (χ.prod (decide (t % 2 = 1))) (simpleRoot j) = -simpleRoot j := fun t j h => HXT190.colour_prod_simple cs χ h
  have hF1 : FANPLACE.Fs χ 1 = χ.prod false := by
    have := FANPLACE.Fs_succ cs χ 0
    rw [FANPLACE.Fs_zero, one_mul, zero_add] at this
    exact this.trans (congrArg χ.prod (by decide))
  intro n
  induction n using Nat.twoStepInduction with
  | zero =>
    intro j hj
    have h1 := hs _ j hj
    have h2 : dd χ (((0 : ℕ) : ℤ), j) = simpleRoot j := by
      unfold dd; rw [show (((0 : ℕ) : ℤ), j).1 = 0 from rfl, FANPLACE.Fs_zero, F16.Glue.geometricRepresentation_one_apply]
    rw [show -((0 : ℕ) : ℤ) = ((0 : ℕ) : ℤ) by simp, h2]
    have h3 : ρ (χ.prod false) (simpleRoot j) = -simpleRoot j := h1
    rw [h3, neg_neg]
  | one =>
    intro j hj
    have h1 := FANPLACE.dd_succ cs χ (t := -1) (i := j) (by have := pl_neg cs χ hj; simpa using this)
    rw [show (-1 : ℤ) + 1 = 0 by norm_num, FANPLACE.Fs_zero, F16.Glue.geometricRepresentation_one_apply] at h1
    have h2 : dd χ (((1 : ℕ) : ℤ), j) = ρ (χ.prod false) (simpleRoot j) := by
      unfold dd; rw [show (((1 : ℕ) : ℤ), j).1 = 1 from rfl, hF1]
    rw [h2, FANPLACE.c0c0, h1, neg_neg]; rfl
  | more n h0 h1 =>
    intro j hj
    have hj0 : Pl χ ((n : ℤ), j) := pl_of_par cs χ hj (by push_cast; omega)
    have hjm : Pl χ (-((n + 2 : ℕ) : ℤ), j) := pl_neg cs χ hj
    have m1 := FANPLACE.n5 cs χ (x := ((n : ℤ), j)) hj0
    have m2 := FANPLACE.n5 cs χ (x := (-((n + 2 : ℕ) : ℤ), j)) hjm
    simp only at m1 m2
    have e2 : ((n + 2 : ℕ) : ℤ) = n + 2 := by push_cast; ring
    rw [show -((n + 2 : ℕ) : ℤ) + 2 = -(n : ℤ) by push_cast; ring, show -((n + 2 : ℕ) : ℤ) + 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring, h0 j hj0] at m2
    have hsum : ∑ k, Gm M j k • dd χ (-((n + 1 : ℕ) : ℤ), k) = -ρ (χ.prod false) (∑ k, Gm M j k • dd χ ((n : ℤ) + 1, k)) := by
      rw [map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hg : Gm M j k = 0
      · simp [hg]
      · have h3 := h1 k (by push_cast; exact pl_adj cs χ hj0 (gm_adj hg))
        rw [h3, map_smul, smul_neg]; push_cast; rfl
    rw [hsum, ← m1, map_add] at m2
    rw [e2] at m2 ⊢
    have : dd χ (-((n : ℤ) + 2), j) = -ρ (χ.prod false) (dd χ ((n : ℤ) + 2, j)) := by
      have m3 := eq_sub_of_add_eq' m2
      rw [m3]; abel
    exact this

/-- the root at the reversed place -/
theorem rev_dd {x : ℤ × B} (h : Pl χ x) : dd χ (-x.1, x.2) = -ρ (χ.prod false) (dd χ x) := by
  obtain ⟨t, j⟩ := x
  simp only
  rcases le_total 0 t with h0 | h0
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    exact rev_nat cs χ n j h
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h0)
    have ht : t = -(n : ℤ) := by omega
    subst ht
    have := rev_nat cs χ n j (by have := pl_neg cs χ h; simpa using this)
    rw [this, map_neg, FANPLACE.c0c0, neg_neg, neg_neg]

theorem lft_c0 (m : ℤ) (v : B →₀ ℝ) : lft χ m (ρ (χ.prod false) v) = ρ (χ.prod false) (lft χ (-m) v) := by
  have s0 := F44.Bridge.prod_mul_self cs χ false
  have s1 := F44.Bridge.prod_mul_self cs χ true
  have hinv : (χ.prod true * χ.prod false)⁻¹ = χ.prod false * χ.prod true := by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_right s0, inv_eq_of_mul_eq_one_right s1]
  have hsc : SemiconjBy (χ.prod false) ((χ.prod true * χ.prod false)⁻¹) (χ.prod true * χ.prod false) := by
    unfold SemiconjBy; rw [hinv, ← mul_assoc, s0, one_mul, mul_assoc, s0, mul_one]
  have h1 := hsc.zpow_right m
  unfold SemiconjBy at h1
  rw [inv_zpow'] at h1
  unfold lft
  rw [map_smul, ← FANPLACE.mulA, ← FANPLACE.mulA, h1, zpow_neg, ← inv_zpow, inv_neg_one]

include hM in
/-- the label of the reversed place `(-t, i)` is `S b` -/
theorem rev_at {b : B →₀ ℝ} (hb : b ∈ aPos cs) {x : ℤ × B} (h : At χ b x) : At χ (Sphi χ b) (-x.1, x.2) := by
  have hL := F44.OptApi.levelsL1_at cs hM χ
  have hlev : ∀ {z : ℤ × B}, Pl χ z → 0 ≤ z.1 → z.1 ≤ χ.order + 1 → (levIdx χ (SGINST.rt cs χ z.1 z.2) : ℤ) = z.1 := fun {z} hz h0 h1 => by
    rw [HXT41.levIdx_eq cs hM χ (by omega) (FANPLACE.lev_place cs χ hM hz h0 h1), Int.toNat_of_nonneg h0]
  obtain ⟨x0, hx0, tx0, dx0⟩ := at_exists cs χ hM hb 0
  rw [lft0] at dx0
  have tx : x0.1 = levIdx χ b := by rw [tx0]; unfold time; ring
  have rx0 : SGINST.rt cs χ x0.1 x0.2 = b := by
    rw [FANPLACE.dd_rt] at dx0; exact c0_inj cs χ dx0
  have la := lev_le cs χ hM hb
  -- the reversed place of the lift number zero
  have base : ∃ m0 : ℤ, -x0.1 = time χ (Sphi χ b) m0 ∧ dd χ (-x0.1, x0.2) = ρ (χ.prod false) (lft χ m0 (Sphi χ b)) := by
    by_cases hw : ∃ i, χ.colour i = false ∧ b = -simpleRoot i
    · obtain ⟨i, hi, hbi⟩ := hw
      have hp : Pl χ ((0 : ℤ), i) := by unfold Pl; simp [hi]
      have hr : SGINST.rt cs χ 0 i = b := by
        have h1 : dd χ ((0 : ℤ), i) = simpleRoot i := by unfold dd; simp only; rw [FANPLACE.Fs_zero, F16.Glue.geometricRepresentation_one_apply]
        rw [FANPLACE.dd_rt] at h1
        have h2 : ρ (χ.prod false) (simpleRoot i) = -simpleRoot i := by
          exact HXT190.colour_prod_simple cs χ hi
        have h3 := congrArg (ρ (χ.prod false)) h1
        rw [FANPLACE.c0c0, h2] at h3
        rw [hbi]; exact h3
      have h0 : (levIdx χ b : ℤ) = 0 := by have := hlev hp le_rfl (by simp only; omega); simp only at this; rwa [hr] at this
      have hS : Sphi χ b = b := by
        rw [hbi]
        unfold Sphi; exact if_pos ⟨i, hi, rfl⟩
      refine ⟨0, ?_, ?_⟩
      · rw [hS]; unfold time; rw [tx, h0]; ring
      · rw [hS, lft0, ← dx0, tx, h0, neg_zero, ← h0, ← tx]
    · have hS : Sphi χ b = ρ (χ.prod true) b := by
        unfold Sphi
        rw [if_neg hw]
        by_cases h : ∃ i, χ.colour i = true ∧ (b = simpleRoot i ∨ b = -simpleRoot i)
        · rw [if_pos h]
          obtain ⟨i, hi, h1⟩ := h
          have h2 : ρ (χ.prod true) (simpleRoot i) = -simpleRoot i := HXT190.colour_prod_simple cs χ hi
          rcases h1 with h1 | h1
          · rw [h1, h2]
          · rw [h1, map_neg, h2]
        · rw [if_neg h]
      have ht1 : 1 ≤ x0.1 := by
        by_contra hc
        have h0 : x0.1 = 0 := by have : (0 : ℤ) ≤ levIdx χ b := by positivity
                                 omega
        apply hw
        refine ⟨x0.2, ?_, ?_⟩
        · have := hx0; unfold Pl at this; rw [h0] at this; simpa using this
        · have h1 : dd χ x0 = simpleRoot x0.2 := by unfold dd; rw [h0, FANPLACE.Fs_zero, F16.Glue.geometricRepresentation_one_apply]
          have h2 : ρ (χ.prod false) (simpleRoot x0.2) = -simpleRoot x0.2 := by
            have := HXT190.colour_prod_simple cs χ hx0
            rw [h0] at this; exact this
          rw [h1] at dx0
          have := congrArg (ρ (χ.prod false)) dx0
          rw [FANPLACE.c0c0, h2] at this; exact this.symm
      have hp' := pl_neg cs χ hx0
      have hf := (SGINST.deck cs χ hM).mem_Fr (FANPLACE.mem_fr cs χ hM hp') 1
      obtain ⟨i, hi, he⟩ := (SGINST.mem_Frm cs χ).1 hf
      have he' : lft χ 1 (SGINST.rt cs χ (-x0.1) x0.2) = SGINST.rt cs χ (-x0.1 + 1 * ((χ.order : ℤ) + 2)) i := he
      have hr' : SGINST.rt cs χ (-x0.1) x0.2 = -ρ (χ.prod false) b := by
        have h1 := rev_dd cs χ hx0
        rw [FANPLACE.dd_rt, dx0, ← map_neg] at h1
        exact c0_inj cs χ h1
      have hr2 : lft χ 1 (SGINST.rt cs χ (-x0.1) x0.2) = Sphi χ b := by
        rw [hr', hS]; unfold lft
        rw [zpow_one, zpow_one, map_neg, FANPLACE.mulA, FANPLACE.c0c0, neg_one_smul, neg_neg]
      have hPi : Pl χ (-x0.1 + 1 * ((χ.order : ℤ) + 2), i) := hi
      have hl := hlev hPi (by simp only; omega) (by simp only; omega)
      simp only at hl
      rw [← he', hr2] at hl
      refine ⟨-1, ?_, ?_⟩
      · unfold time; rw [hl]; ring
      · rw [← hr2, lft_inv, FANPLACE.dd_rt]
  obtain ⟨m0, t0, d0⟩ := base
  obtain ⟨hPx, m, hm, hdx⟩ := h
  refine ⟨pl_neg cs χ hPx, m0 - m, ?_, ?_⟩
  · simp only; rw [hm]
    unfold time at t0 ⊢
    rw [tx] at t0; linear_combination t0
  · rw [rev_dd cs χ hPx, hdx, FANPLACE.c0c0]
    rw [rev_dd cs χ hx0, dx0, FANPLACE.c0c0] at d0
    have hb' : b = -ρ (χ.prod false) (lft χ m0 (Sphi χ b)) := by rw [← d0, neg_neg]
    have hneg : ∀ v : B →₀ ℝ, lft χ m (-v) = -lft χ m v := fun v => by unfold lft; rw [map_neg, smul_neg]
    conv_lhs => rw [hb', hneg, neg_neg, lft_c0, ← FANTWO.lft_add cs χ]
    congr 2; ring

include hM in

theorem c5 {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') :
    Lists χ (fun i => Sphi χ (a i)) ∧ Lists χ (fun i => Sphi χ (a' i)) ∧ ∀ P, MoPoly χ (fun i => Sphi χ (a' i)) (fun i => Sphi χ (a i)) P ↔ MoPoly χ a a' P := by
  have hSL : ∀ {a : B → B →₀ ℝ}, Lists χ a → Lists χ (fun i => Sphi χ (a i)) := fun {a} ha => by
    have hm := mem_ap cs χ ha
    refine FTRHO.lists_of cs χ hM (fun i j e => ha.1 ?_) (fun i => F44.Bridge.sphi_mem_aPos cs χ (hm i)) fun i j hij => ?_
    · have e' : Sphi χ (a i) = Sphi χ (a j) := e
      have := congrArg (Sphi χ) e'
      rwa [F44.Bridge.sphi_sphi cs χ (hm i), F44.Bridge.sphi_sphi cs χ (hm j)] at this
    · refine (F44.Bridge.compat_sphi cs hM χ (hm i) (hm j) (ha.1.ne hij)).2 ?_
      have h1 := (F76.OneSheet.isCluster_iff cs χ _).1 ha.2
      have h2 := (F44.Bridge.mem_gammaC_iff χ _).1 h1.1
      exact h2.2 _ (Finset.mem_image_of_mem a (Finset.mem_univ i)) _ (Finset.mem_image_of_mem a (Finset.mem_univ j)) (ha.1.ne hij)
  have hA := hSL ha
  have hA' := hSL ha'
  refine ⟨hA, hA', ?_⟩
  obtain ⟨G, hPr, hG, -, -⟩ := pr cs χ hM ha ha'
  obtain ⟨K, σ, hw, hK, hKG⟩ := fwd cs χ hM ha ha' hPr hG
  obtain ⟨P, p1, p2, p3, p4⟩ := mo_det cs χ hM ha ha' hG
  have hm := mem_ap cs χ ha
  have hm' := mem_ap cs χ ha'
  choose y0 hy0 ty0 dy0 using fun i => at_exists cs χ hM (hm i) 0
  choose x0 hx0 tx0 dx0 using fun j i => at_exists cs χ hM (hm' j) (σ i j)
  obtain ⟨Q, q1, q2, q3, q4⟩ := mo_places cs χ hM hA' hA (x := fun j i => (-(x0 j i).1, (x0 j i).2)) (y := fun i => (-(y0 i).1, (y0 i).2))
    (fun j i => rev_at cs χ hM (hm' j) ⟨hx0 j i, _, tx0 j i, dx0 j i⟩) (fun i => rev_at cs χ hM (hm i) ⟨hy0 i, _, ty0 i, dy0 i⟩) (G := Matrix.of fun j i => K i j)
    (fun i => by
      rw [rev_dd cs χ (hy0 i), dy0, FANPLACE.c0c0, lft0]
      rw [Finset.sum_congr rfl fun j _ => by rw [rev_dd cs χ (hx0 j i), dx0, FANPLACE.c0c0, Matrix.of_apply, smul_neg], Finset.sum_neg_distrib, ← hK i])
    (fun j i h => by
      have := hw i j h
      simp only [tx0, ty0]
      unfold time at this ⊢
      constructor <;> linarith [this.1, this.2])
  have hPQ : P = Q := by
    refine rev_det (G := G) (K := K) (E := fun i j => Eab χ a a' i j) (F := fun i j => time χ (a' j) (σ i j) - levIdx χ (a i) + 1) (fun z hz => ?_) p1 q1 p3 p3 p4 (d := (Matrix.of fun j i => K i j : Matrix B B ℝ).det) ?_
    · ext b j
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
    · rw [← q4]
      congr 1
      ext1 j i
      rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply]
      congr 2
      simp only [tx0, ty0]
      unfold time; ring
  intro R
  constructor
  · intro h; rw [mo_unique cs χ hM hA' hA h q2, ← hPQ]; exact p2
  · intro h; rw [mo_unique cs χ hM ha ha' h p2, hPQ]; exact q2
end Rev
end PartR
end MOPOLY

namespace MOPOLY
section PartY1
open F1 F16 F74 FANCHAR Polynomial
open HXT41 (levIdx)
open FANPLACE (Pl dd ll ip Gm)
open FANPERRON (Gam)

section RealRoots

/-- the inequality of Laguerre for a product of real linear factors -/
theorem lag (s : Multiset ℝ) (x : ℝ) :
    0 ≤ ((derivative (s.map fun r => X - C r).prod).eval x) ^ 2 - ((s.map fun r => X - C r).prod).eval x * (derivative (derivative (s.map fun r => X - C r).prod)).eval x ∧
    (s ≠ 0 → ((s.map fun r => X - C r).prod).eval x ≠ 0 →
      0 < ((derivative (s.map fun r => X - C r).prod).eval x) ^ 2 - ((s.map fun r => X - C r).prod).eval x * (derivative (derivative (s.map fun r => X - C r).prod)).eval x) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    set F := (s.map fun r => X - C r).prod with hF
    have e0 : ((r ::ₘ s).map fun r => X - C r).prod = (X - C r) * F := by rw [Multiset.map_cons, Multiset.prod_cons]
    rw [e0]
    have e1 : (derivative ((X - C r) * F)).eval x = F.eval x + (x - r) * (derivative F).eval x := by simp [derivative_mul]
    have e2 : (derivative (derivative ((X - C r) * F))).eval x = 2 * (derivative F).eval x + (x - r) * (derivative (derivative F)).eval x := by simp [derivative_mul]; ring
    have e3 : ((X - C r) * F).eval x = (x - r) * F.eval x := by simp
    rw [e1, e2, e3]
    have e4 : (F.eval x + (x - r) * (derivative F).eval x) ^ 2 - (x - r) * F.eval x * (2 * (derivative F).eval x + (x - r) * (derivative (derivative F)).eval x) =
      F.eval x ^ 2 + (x - r) ^ 2 * ((derivative F).eval x ^ 2 - F.eval x * (derivative (derivative F)).eval x) := by ring
    rw [e4]
    have h1 := mul_nonneg (sq_nonneg (x - r)) ih.1
    refine ⟨by have := sq_nonneg (F.eval x); linarith, fun _ h => ?_⟩
    have : 0 < F.eval x ^ 2 := by have := right_ne_zero_of_mul h; positivity
    linarith

theorem crit_aux {T : ℕ} {α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (ha' : α ≤ Real.pi / 4) (hb' : β ≤ Real.pi / 4) (hab : 0 < α + β)
    (h1 : Real.sin ((T + 1) * (Real.pi / 2 + α)) = 0) (h2 : Real.sin ((T + 1) * (Real.pi / 2 - β)) = 0) :
    ∃ x : ℝ, x ^ 2 < 2 ∧ (derivative (Chebyshev.S ℝ (T : ℤ))).eval x = 0 := by
  have hpi := Real.pi_pos
  have hs : ∀ α, 0 ≤ α → α ≤ Real.pi / 4 → 0 ≤ Real.sin α ∧ (2 * Real.sin α) ^ 2 ≤ 2 ∧ 0 < Real.cos α := fun α ha ha' => by
    have s0 : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi ha (by linarith)
    have s1 : Real.sin α ≤ √2 / 2 := by rw [← Real.sin_pi_div_four]; exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) ha'
    have s2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    refine ⟨s0, ?_, Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩⟩
    have := pow_le_pow_left₀ s0 s1 2
    nlinarith
  obtain ⟨a0, a1, a2⟩ := hs α ha ha'
  obtain ⟨b0, b1, b2⟩ := hs β hb hb'
  have z1 : (Chebyshev.S ℝ (T : ℤ)).eval (-(2 * Real.sin α)) = 0 := by
    have := Chebyshev.S_two_mul_real_cos (Real.pi / 2 + α) (T : ℤ)
    push_cast at this
    rw [h1, add_comm (Real.pi / 2), Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, mul_neg] at this
    exact (mul_eq_zero.1 this).resolve_right a2.ne'
  have z2 : (Chebyshev.S ℝ (T : ℤ)).eval (2 * Real.sin β) = 0 := by
    have := Chebyshev.S_two_mul_real_cos (Real.pi / 2 - β) (T : ℤ)
    push_cast at this
    rw [h2, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub] at this
    exact (mul_eq_zero.1 this).resolve_right b2.ne'
  have hlt : -(2 * Real.sin α) < 2 * Real.sin β := by
    have : 0 < Real.sin α ∨ 0 < Real.sin β := by
      rcases lt_or_eq_of_le ha with h | h
      · exact Or.inl (Real.sin_pos_of_pos_of_lt_pi h (by linarith))
      · exact Or.inr (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    rcases this with h | h <;> linarith
  obtain ⟨x, hx, hd⟩ := exists_deriv_eq_zero hlt (Polynomial.continuous (Chebyshev.S ℝ (T : ℤ))).continuousOn (z1.trans z2.symm)
  refine ⟨x, ?_, by rwa [Polynomial.deriv] at hd⟩
  rcases le_total 0 x with h | h
  · have := pow_lt_pow_left₀ hx.2 h two_ne_zero; linarith
  · have h3 : -x < 2 * Real.sin α := by linarith [hx.1]
    have := pow_lt_pow_left₀ h3 (by linarith) two_ne_zero
    rw [neg_sq] at this; linarith

/-- a critical point of `[T+1]` near the middle -/
theorem crit {T : ℕ} (hT : 2 ≤ T) : ∃ x : ℝ, x ^ 2 < 2 ∧ (derivative (Chebyshev.S ℝ (T : ℤ))).eval x = 0 := by
  have hpi := Real.pi_pos
  rcases Nat.even_or_odd T with ⟨j, hj⟩ | ⟨j, hj⟩
  · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
    have hTj : (T : ℝ) = j + j := by exact_mod_cast hj
    have h0 : (0 : ℝ) < 2 * (T + 1) := by positivity
    have hle : Real.pi / (2 * (T + 1)) ≤ Real.pi / 4 := div_le_div_of_nonneg_left hpi.le (by norm_num) (by rw [hTj]; linarith)
    refine crit_aux (α := Real.pi / (2 * (T + 1))) (β := Real.pi / (2 * (T + 1))) (by positivity) (by positivity) hle hle (by positivity) ?_ ?_
    · rw [show ((T : ℝ) + 1) * (Real.pi / 2 + Real.pi / (2 * (T + 1))) = ((j + 1 : ℕ) : ℝ) * Real.pi by rw [hTj]; push_cast; field_simp; ring]; exact Real.sin_nat_mul_pi _
    · rw [show ((T : ℝ) + 1) * (Real.pi / 2 - Real.pi / (2 * (T + 1))) = (j : ℝ) * Real.pi by rw [hTj]; field_simp; ring]; exact Real.sin_nat_mul_pi _
  · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
    have hTj : (T : ℝ) = 2 * j + 1 := by exact_mod_cast hj
    have hle : Real.pi / (T + 1) ≤ Real.pi / 4 := div_le_div_of_nonneg_left hpi.le (by norm_num) (by rw [hTj]; linarith)
    refine crit_aux (α := 0) (β := Real.pi / (T + 1)) le_rfl (by positivity) (by positivity) hle (by positivity) ?_ ?_
    · rw [show ((T : ℝ) + 1) * (Real.pi / 2 + 0) = ((j + 1 : ℕ) : ℝ) * Real.pi by rw [hTj]; push_cast; ring]; exact Real.sin_nat_mul_pi _
    · rw [show ((T : ℝ) + 1) * (Real.pi / 2 - Real.pi / (T + 1)) = (j : ℝ) * Real.pi by rw [hTj]; field_simp; ring]; exact Real.sin_nat_mul_pi _

theorem S_bd {T : ℕ} {x : ℝ} (hx : x ^ 2 < 2) : (Chebyshev.S ℝ (T : ℤ)).eval x ^ 2 < 2 := by
  have h1 : -1 ≤ x / 2 := by nlinarith
  have h2 : x / 2 ≤ 1 := by nlinarith
  have h3 := Real.cos_arccos h1 h2
  have h4 := Chebyshev.S_two_mul_real_cos (Real.arccos (x / 2)) (T : ℤ)
  rw [h3, mul_div_cancel₀ x two_ne_zero] at h4
  set s := Real.sin (Real.arccos (x / 2))
  have h5 : s ^ 2 = 1 - (x / 2) ^ 2 := by have := Real.sin_sq_add_cos_sq (Real.arccos (x / 2)); rw [h3] at this; linarith
  have h6 : ((Chebyshev.S ℝ (T : ℤ)).eval x * s) ^ 2 ≤ 1 := by rw [h4]; exact Real.sin_sq_le_one _
  rw [mul_pow, h5] at h6
  have h7 := sq_nonneg ((Chebyshev.S ℝ (T : ℤ)).eval x)
  nlinarith

theorem S_ode (T : ℕ) {x : ℝ} (hd : (derivative (Chebyshev.S ℝ (T : ℤ))).eval x = 0) :
    (4 - x ^ 2) * (derivative (derivative (Chebyshev.S ℝ (T : ℤ)))).eval x = -((T : ℝ) * (T + 2)) * (Chebyshev.S ℝ (T : ℤ)).eval x := by
  have h1 := congrArg (Polynomial.eval (x / 2)) (Chebyshev.one_sub_X_sq_mul_derivative_derivative_U_eq_poly_in_U (R := ℝ) (T : ℤ))
  have c0 : ((2 : ℝ[X]) * X).eval (x / 2) = x := by simp; ring
  have c1 : derivative (Chebyshev.U ℝ (T : ℤ)) = 2 * (derivative (Chebyshev.S ℝ (T : ℤ))).comp (2 * X) := by
    rw [← Chebyshev.S_comp_two_mul_X, derivative_comp]; simp [derivative_mul]
  have c2 : derivative (derivative (Chebyshev.U ℝ (T : ℤ))) = 4 * (derivative (derivative (Chebyshev.S ℝ (T : ℤ)))).comp (2 * X) := by
    rw [c1, derivative_mul, derivative_comp]; simp [derivative_mul]; ring
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, c2, c1, ← Chebyshev.S_comp_two_mul_X] at h1
  simp only [eval_mul, eval_sub, eval_comp, c0, hd, eval_one, eval_pow, eval_X, eval_add, eval_intCast, eval_ofNat] at h1
  push_cast at h1
  linear_combination h1

theorem not_splits {T : ℕ} (hT : 2 ≤ T) {v : ℝ} (hv : 2 ≤ v) : ¬ (Chebyshev.S ℝ (T : ℤ) ^ 2 - C v).Splits := by
  intro h
  set p := Chebyshev.S ℝ (T : ℤ) with hp
  obtain ⟨x, hx, hd⟩ := crit hT
  have hb : p.eval x ^ 2 < 2 := S_bd hx
  have ho := S_ode T hd
  have hdeg : (p ^ 2).natDegree = 2 * T := by rw [(S_monic T).1.natDegree_pow, (S_monic T).2]
  have hm : (p ^ 2 - C v).Monic := by
    refine ((S_monic T).1.pow 2).sub_of_left (lt_of_le_of_lt degree_C_le ?_)
    rw [← natDegree_pos_iff_degree_pos, hdeg]; omega
  have hr : (p ^ 2 - C v).roots.card = (p ^ 2 - C v).natDegree := splits_iff_card_roots.1 h
  have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hr
  have hl := (lag (p ^ 2 - C v).roots x).2 (by
    intro h0; rw [h0, Multiset.card_zero, natDegree_sub_C, hdeg] at hr; omega) (by rw [hprod]; simp only [eval_sub, eval_pow, eval_C]; linarith)
  rw [hprod] at hl
  have e1 : (derivative (p ^ 2 - C v)).eval x = 0 := by
    rw [derivative_sub, derivative_C, sub_zero, derivative_pow]; simp [hd, hp]
  have e2 : (derivative (derivative (p ^ 2 - C v))).eval x = 2 * p.eval x * (derivative (derivative p)).eval x := by
    have : derivative (p ^ 2 - C v) = 2 * (p * derivative p) := by rw [derivative_sub, derivative_C, sub_zero, pow_two, derivative_mul]; ring
    rw [this, derivative_mul, derivative_mul]
    simp only [eval_add, eval_mul, derivative_ofNat, eval_ofNat, eval_zero]
    rw [hd]; ring
  rw [e1, e2] at hl
  simp only [eval_sub, eval_pow, eval_C] at hl
  have h4 : 0 < 4 - x ^ 2 := by linarith
  have h5 : (4 - x ^ 2) * (p.eval x * (derivative (derivative p)).eval x) ≤ 0 := by
    have : (4 - x ^ 2) * (p.eval x * (derivative (derivative p)).eval x) = -((T : ℝ) * (T + 2) * p.eval x ^ 2) := by linear_combination p.eval x * ho
    rw [this]; have : 0 ≤ (T : ℝ) * (T + 2) * p.eval x ^ 2 := by positivity
    linarith
  have h6 : p.eval x * (derivative (derivative p)).eval x ≤ 0 := by
    by_contra hc; push Not at hc; have := mul_pos h4 hc; linarith
  nlinarith

theorem nonreal_iff {P : ℝ[X]} (hP : P.Monic) : HasNonreal P ↔ ¬ P.Splits := by
  constructor
  · rintro ⟨z, hz, h0⟩ hs
    have hr := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP (splits_iff_card_roots.1 hs)
    rw [IsRoot.def, ← hr, Polynomial.eval_map, Polynomial.eval₂_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hz
    obtain ⟨r, -, h1⟩ := hz
    simp only [Function.comp, eval₂_sub, eval₂_X, eval₂_C, sub_eq_zero] at h1
    apply h0; rw [h1]; exact Complex.ofReal_im r
  · intro hs
    by_contra hc
    apply hs
    have him : ∀ z ∈ (P.map (algebraMap ℝ ℂ)).roots, ((z.re : ℝ) : ℂ) = z := fun z hz => by
      have h1 : z.im = 0 := by by_contra h1; exact hc ⟨z, isRoot_of_mem_roots hz, h1⟩
      exact Complex.ext (by simp) (by simp [h1])
    have hm : (P.map (algebraMap ℝ ℂ)).Monic := hP.map _
    have h2 := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm IsAlgClosed.card_roots_eq_natDegree
    have h3 : P = (((P.map (algebraMap ℝ ℂ)).roots.map Complex.re).map fun r => X - C r).prod := by
      apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
      rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
      conv_lhs => rw [← h2]
      congr 1
      refine Multiset.map_congr rfl fun z hz => ?_
      simp only [Function.comp, Polynomial.map_sub, map_X, map_C]
      rw [show (algebraMap ℝ ℂ) z.re = z from him z hz]
    rw [h3]
    refine Splits.multisetProd fun f hf => ?_
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hf
    exact Splits.X_sub_C r

/-- the roots of `[n+1]_m` are the `n` different numbers `2 cos(kπ/(n+1))` -/
theorem S_roots (n : ℕ) : ∃ F : Finset ℝ, F.card = n ∧ F.val = (Chebyshev.S ℝ (n : ℤ)).roots := by
  -- the numbers 2 cos(kπ/(n+1))
  have hsub : ((Finset.range n).image fun k : ℕ => 2 * Real.cos ((k + 1) * Real.pi / (n + 1))).val ≤ (Chebyshev.S ℝ (n : ℤ)).roots := by
    rw [Finset.val_le_iff_val_subset]
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_def.2 hx)
    have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hk
    rw [mem_roots (S_ne n), IsRoot.def]
    have h1 := Chebyshev.S_two_mul_real_cos ((k + 1) * Real.pi / (n + 1)) (n : ℤ)
    have hpi := Real.pi_pos
    have h2 : 0 < Real.sin ((k + 1) * Real.pi / (n + 1)) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by rw [div_lt_iff₀ (by positivity)]; nlinarith)
    have h3 : ((n : ℤ) : ℝ) + 1 = n + 1 := by push_cast; ring
    rw [h3, mul_div_cancel₀ _ (by positivity : ((n : ℝ) + 1) ≠ 0), show ((k : ℝ) + 1) * Real.pi = ((k + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring, Real.sin_nat_mul_pi] at h1
    have e5 : ((k + 1 : ℕ) : ℝ) = k + 1 := by norm_num
    rw [e5] at h1
    exact (mul_eq_zero.1 h1).resolve_right h2.ne'
  have hc : ((Finset.range n).image fun k : ℕ => 2 * Real.cos ((k + 1) * Real.pi / (n + 1))).card = n := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro x hx y hy hxy
    have hx' : (x : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 (Finset.mem_coe.1 hx)
    have hy' : (y : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 (Finset.mem_coe.1 hy)
    have hpi := Real.pi_pos
    have hn : (0 : ℝ) < n + 1 := by positivity
    have h1 : Real.cos ((x + 1) * Real.pi / (n + 1)) = Real.cos ((y + 1) * Real.pi / (n + 1)) := by simp only at hxy; linarith
    have h2 := Real.injOn_cos (Set.mem_Icc.2 ⟨by positivity, by rw [div_le_iff₀ hn]; nlinarith⟩) (Set.mem_Icc.2 ⟨by positivity, by rw [div_le_iff₀ hn]; nlinarith⟩) h1
    have h3 : ((x : ℝ) + 1) * Real.pi = (y + 1) * Real.pi := by
      have := congrArg (fun w => w * ((n : ℝ) + 1)) h2
      simp only [div_mul_cancel₀ _ hn.ne'] at this; exact this
    have h4 : (x : ℝ) + 1 = y + 1 := mul_right_cancel₀ hpi.ne' h3
    exact_mod_cast (by linarith : (x : ℝ) = y)
  refine ⟨_, hc, Multiset.eq_of_le_of_card_le hsub ?_⟩
  rw [Finset.card_val, hc]
  have := Polynomial.card_roots' (Chebyshev.S ℝ (n : ℤ)); rwa [(S_monic n).2] at this

theorem S_splits (n : ℕ) : (Chebyshev.S ℝ (n : ℤ)).Splits := by
  obtain ⟨F, h1, h2⟩ := S_roots n
  rw [splits_iff_card_roots, (S_monic n).2, ← h2, Finset.card_val, h1]

end RealRoots
end PartY1
end MOPOLY

namespace MOPOLY
section PartY3
open F1 F16 F74 FANCHAR Polynomial

section Count

theorem nrc_mul {P Q : ℝ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) : nonrealCount (P * Q) = nonrealCount P + nonrealCount Q := by
  unfold nonrealCount
  have hi := (algebraMap ℝ ℂ).injective
  rw [Polynomial.map_mul, roots_mul (mul_ne_zero ((Polynomial.map_ne_zero_iff hi).2 hP) ((Polynomial.map_ne_zero_iff hi).2 hQ)), Multiset.filter_add, Multiset.card_add]

/-- the roots that are not real and the real roots together are as many as the degree -/
theorem nrc_add {P : ℝ[X]} (hP : P ≠ 0) : nonrealCount P + P.roots.card = P.natDegree := by
  obtain ⟨q, h1, h2, h3⟩ := P.exists_prod_multiset_X_sub_C_mul
  have hq : q ≠ 0 := by rintro rfl; rw [mul_zero] at h1; exact hP h1.symm
  have hs : ((P.roots.map fun a => X - C a).prod : ℝ[X]) ≠ 0 := by intro h; rw [h, zero_mul] at h1; exact hP h1.symm
  have e1 : nonrealCount ((P.roots.map fun a => X - C a).prod) = 0 := by
    unfold nonrealCount
    have : ((P.roots.map fun a => X - C a).prod).map (algebraMap ℝ ℂ) = ((P.roots.map fun a => ((a : ℝ) : ℂ)).map fun a => X - C a).prod := by
      rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun a _ => ?_
      simp only [Function.comp, Polynomial.map_sub, map_X, map_C]; rfl
    rw [this, roots_multiset_prod_X_sub_C, Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro z hz
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hz
    simp
  have e2 : nonrealCount q = q.natDegree := by
    unfold nonrealCount
    have hc : (q.map (algebraMap ℝ ℂ)).roots.card = q.natDegree := by
      rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
    rw [Multiset.filter_eq_self.2, hc]
    intro z hz h0
    have hr := isRoot_of_mem_roots hz
    have hz' : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [h0])
    rw [IsRoot.def, ← hz', ← Complex.coe_algebraMap, Polynomial.eval_map_algebraMap, Polynomial.aeval_algebraMap_apply] at hr
    have h4 : q.eval z.re = 0 := by rw [← Polynomial.coe_aeval_eq_eval]; exact (algebraMap ℝ ℂ).injective (by rw [hr, map_zero])
    have : z.re ∈ q.roots := (mem_roots hq).2 h4
    rw [h3] at this; exact Multiset.notMem_zero _ this
  have e3 : nonrealCount P = nonrealCount ((P.roots.map fun a => X - C a).prod) + nonrealCount q := by rw [← nrc_mul hs hq, h1]
  rw [e3, e1, e2, zero_add, add_comm]; exact h2

theorem nrc_splits {P : ℝ[X]} (hP : P ≠ 0) (h : P.Splits) : nonrealCount P = 0 := by
  have := nrc_add hP
  rw [splits_iff_card_roots.1 h] at this; omega

theorem nrc_prod {ι : Type*} (s : Finset ι) (F : ι → ℝ[X]) (h : ∀ i ∈ s, F i ≠ 0) : nonrealCount (∏ i ∈ s, F i) = ∑ i ∈ s, nonrealCount (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact nrc_splits one_ne_zero Splits.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, nrc_mul (h a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.2 fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

/-- a polynomial with real and simple roots only: the count of the real roots of `p² - c²`, `c ≠ 0` -/
theorem real_count {p : ℝ[X]} {T : ℕ} (hT : 1 ≤ T) (hm : p.Monic) (hd : p.natDegree = T) {r : ℕ → ℝ} (hr : ∀ i j, i < j → j < T → r i < r j)
    (hz : ∀ x, p.eval x = 0 ↔ ∃ k, k < T ∧ x = r k) {c : ℝ} (hc : c ≠ 0) :
    (p ^ 2 - C (c ^ 2)).roots.card + 2 * ((derivative p).roots.toFinset.filter fun ξ => |p.eval ξ| < |c|).card = 2 * T := by
  have hc2 : 0 < c ^ 2 := by positivity
  set q := p ^ 2 - C (c ^ 2) with hq
  have hdp : (p ^ 2).natDegree = 2 * T := by rw [hm.natDegree_pow, hd]
  have hqm : q.Monic := (hm.pow 2).sub_of_left (lt_of_le_of_lt degree_C_le (by rw [← natDegree_pos_iff_degree_pos, hdp]; omega))
  have hq0 := hqm.ne_zero
  have hqe : ∀ x, q.eval x = p.eval x ^ 2 - c ^ 2 := fun x => by rw [hq]; simp
  have hqd : derivative q = 2 * (p * derivative p) := by rw [hq, derivative_sub, derivative_C, sub_zero, pow_two, derivative_mul]; ring
  have hqd' : ∀ x, (derivative q).eval x = 2 * (p.eval x * (derivative p).eval x) := fun x => by rw [hqd]; simp
  have hqdd : ∀ x, (derivative (derivative q)).eval x = 2 * ((derivative p).eval x ^ 2 + p.eval x * (derivative (derivative p)).eval x) := fun x => by
    rw [hqd]; simp [derivative_mul]; ring
  have hmono : ∀ i j, i ≤ j → j < T → r i ≤ r j := fun i j h h' => by
    rcases Nat.lt_or_eq_of_le h with h | h
    · exact (hr i j h h').le
    · rw [h]
  -- Rolle
  have rolle : ∀ x y, x < y → p.eval x ^ 2 = p.eval y ^ 2 → ∃ w, x < w ∧ w < y ∧ (p.eval w = 0 ∨ (derivative p).eval w = 0) := by
    intro x y hxy h
    obtain ⟨w, hw, h1⟩ := exists_deriv_eq_zero hxy (Polynomial.continuous (p ^ 2)).continuousOn (by simp only [eval_pow]; exact h)
    refine ⟨w, hw.1, hw.2, ?_⟩
    rw [Polynomial.deriv, pow_two, derivative_mul, eval_add, eval_mul, eval_mul] at h1
    have : p.eval w * (derivative p).eval w = 0 := by linarith
    exact mul_eq_zero.1 this
  -- the critical points
  have hcr : ∀ k, ∃ y, k + 1 < T → r k < y ∧ y < r (k + 1) ∧ (derivative p).eval y = 0 := by
    intro k
    by_cases hk : k + 1 < T
    · have z1 : p.eval (r k) = 0 := (hz _).2 ⟨k, by omega, rfl⟩
      have z2 : p.eval (r (k + 1)) = 0 := (hz _).2 ⟨k + 1, hk, rfl⟩
      obtain ⟨w, hw, h1⟩ := exists_deriv_eq_zero (hr k (k + 1) (by omega) hk) (Polynomial.continuous p).continuousOn (z1.trans z2.symm)
      rw [Polynomial.deriv] at h1
      exact ⟨w, fun _ => ⟨hw.1, hw.2, h1⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose ξ hξ using hcr
  have hξm : ∀ i j, i < j → j + 1 < T → ξ i < ξ j := fun i j h h' =>
    ((hξ i (by omega)).2.1.trans_le (hmono (i + 1) j h (by omega))).trans (hξ j h').1
  have hinj : Set.InjOn ξ (Finset.range (T - 1) : Finset ℕ) := by
    intro i hi j hj h
    have hi' := Finset.mem_range.1 (Finset.mem_coe.1 hi)
    have hj' := Finset.mem_range.1 (Finset.mem_coe.1 hj)
    rcases lt_trichotomy i j with h1 | h1 | h1
    · exact absurd h (hξm i j h1 (by omega)).ne
    · exact h1
    · exact absurd h (hξm j i h1 (by omega)).ne'
  have hdeg : (derivative p).degree = ((T - 1 : ℕ) : WithBot ℕ) := by rw [degree_derivative_eq p (by omega), hd]
  have hp0 : derivative p ≠ 0 := by intro h; rw [h, degree_zero] at hdeg; exact absurd hdeg (by simp)
  set Ξ := (Finset.range (T - 1)).image ξ with hΞ
  have hΞc : Ξ.card = T - 1 := by rw [hΞ, Finset.card_image_of_injOn hinj, Finset.card_range]
  have hΞr : Ξ.val = (derivative p).roots := by
    refine Multiset.eq_of_le_of_card_le ?_ ?_
    · rw [Finset.val_le_iff_val_subset]
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_def.2 hx)
      exact (mem_roots hp0).2 (hξ k (by have := Finset.mem_range.1 hk; omega)).2.2
    · rw [Finset.card_val, hΞc]
      have := Polynomial.card_roots' (derivative p)
      rwa [natDegree_eq_of_degree_eq_some hdeg] at this
  have hcrit : ∀ y, (derivative p).eval y = 0 → ∃ k, k + 1 < T ∧ y = ξ k := fun y hy => by
    have h1 : y ∈ (derivative p).roots := (mem_roots hp0).2 hy
    rw [← hΞr] at h1
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_def.2 h1)
    exact ⟨k, by have := Finset.mem_range.1 hk; omega, rfl⟩
  have hsimple : ∀ y, (derivative p).eval y = 0 → (derivative (derivative p)).eval y ≠ 0 := fun y hy h => by
    have h1 := (one_lt_rootMultiplicity_iff_isRoot hp0 (t := y)).2 ⟨hy, h⟩
    rw [← count_roots, ← hΞr] at h1
    exact absurd h1 (not_lt.2 (Multiset.nodup_iff_count_le_one.1 Ξ.nodup y))
  -- the points of one cell
  have cell0 : ∀ k, k + 1 < T → ∀ w, r k < w → w < r (k + 1) → p.eval w ≠ 0 ∧ ((derivative p).eval w = 0 → w = ξ k) := by
    intro k hk w h1 h2
    constructor
    · intro h
      obtain ⟨j, hj, rfl⟩ := (hz w).1 h
      rcases lt_or_ge k j with h3 | h3
      · exact absurd h2 (not_lt.2 (hmono (k + 1) j h3 hj))
      · exact absurd h1 (not_lt.2 (hmono j k h3 (by omega)))
    · intro h
      obtain ⟨j, hj, rfl⟩ := hcrit w h
      rcases lt_trichotomy j k with h3 | h3 | h3
      · exact absurd ((hξ j hj).2.1.trans_le (hmono (j + 1) k h3 (by omega))) (not_lt.2 h1.le)
      · rw [h3]
      · exact absurd ((hmono (k + 1) j h3 (by omega)).trans_lt (hξ j hj).1) (not_lt.2 h2.le)
  have cellR : ∀ w, r (T - 1) < w → p.eval w ≠ 0 ∧ (derivative p).eval w ≠ 0 := by
    intro w h1
    constructor
    · intro h
      obtain ⟨j, hj, rfl⟩ := (hz w).1 h
      exact absurd h1 (not_lt.2 (hmono j (T - 1) (by omega) (by omega)))
    · intro h
      obtain ⟨j, hj, rfl⟩ := hcrit w h
      exact absurd ((hξ j hj).2.1.trans_le (hmono (j + 1) (T - 1) (by omega) (by omega))) (not_lt.2 h1.le)
  have cellL : ∀ w, w < r 0 → p.eval w ≠ 0 ∧ (derivative p).eval w ≠ 0 := by
    intro w h1
    constructor
    · intro h
      obtain ⟨j, hj, rfl⟩ := (hz w).1 h
      exact absurd h1 (not_lt.2 (hmono 0 j (by omega) hj))
    · intro h
      obtain ⟨j, hj, rfl⟩ := hcrit w h
      exact absurd ((hmono 0 j (by omega) (by omega)).trans_lt (hξ j hj).1) (not_lt.2 h1.le)
  have zr : ∀ k, k < T → p.eval (r k) ^ 2 = 0 := fun k hk => by rw [(hz _).2 ⟨k, hk, rfl⟩]; norm_num
  have cont : ∀ x y : ℝ, ContinuousOn (fun x => p.eval x ^ 2) (Set.Icc x y) := fun x y => ((Polynomial.continuous p).pow 2).continuousOn
  -- the critical point is the strict maximum of `p²` in its cell
  have cmax : ∀ k, k + 1 < T → ∀ x, r k < x → x < r (k + 1) → x ≠ ξ k → p.eval x ^ 2 < p.eval (ξ k) ^ 2 := by
    intro k hk x h1 h2 hne
    obtain ⟨a1, a2, a3⟩ := hξ k hk
    by_contra hcon
    push Not at hcon
    rcases lt_or_gt_of_ne hne with h3 | h3
    · obtain ⟨y, hy, hy'⟩ := intermediate_value_Icc h1.le (cont _ _) (Set.mem_Icc.2 ⟨by simp only [zr k (by omega)]; positivity, hcon⟩)
      simp only at hy'
      have hy1 : r k < y := lt_of_le_of_ne hy.1 (by rintro rfl; rw [zr k (by omega)] at hy'; exact (cell0 k hk _ a1 a2).1 (by simpa using hy'.symm))
      obtain ⟨w, w1, w2, w3⟩ := rolle y (ξ k) (hy.2.trans_lt h3) hy'
      have := cell0 k hk w (hy1.trans w1) (w2.trans a2)
      rcases w3 with w3 | w3
      · exact this.1 w3
      · exact absurd (this.2 w3) w2.ne
    · obtain ⟨y, hy, hy'⟩ := intermediate_value_Icc' h2.le (cont _ _) (Set.mem_Icc.2 ⟨by simp only [zr (k + 1) hk]; positivity, hcon⟩)
      simp only at hy'
      have hy1 : y < r (k + 1) := lt_of_le_of_ne hy.2 (by rintro rfl; rw [zr (k + 1) hk] at hy'; exact (cell0 k hk _ a1 a2).1 (by simpa using hy'.symm))
      obtain ⟨w, w1, w2, w3⟩ := rolle (ξ k) y (h3.trans_le hy.1) hy'.symm
      have := cell0 k hk w (a1.trans w1) (w2.trans hy1)
      rcases w3 with w3 | w3
      · exact this.1 w3
      · exact absurd (this.2 w3) w1.ne'
  -- the multiplicities
  have hroot : ∀ x, x ∈ q.roots.toFinset ↔ p.eval x ^ 2 = c ^ 2 := fun x => by
    rw [Multiset.mem_toFinset, mem_roots hq0, IsRoot.def, hqe, sub_eq_zero]
  have hne0 : ∀ x, p.eval x ^ 2 = c ^ 2 → p.eval x ≠ 0 := fun x h h0 => by rw [h0] at h; exact hc2.ne ((by norm_num : (0 : ℝ) = 0 ^ 2).trans h)
  have m1 : ∀ x, p.eval x ^ 2 = c ^ 2 → (derivative p).eval x ≠ 0 → q.roots.count x = 1 := fun x h h' => by
    rw [count_roots]
    have a1 := (rootMultiplicity_pos hq0 (x := x)).2 (by rw [IsRoot.def, hqe, h, sub_self])
    have a2 : ¬ 1 < q.rootMultiplicity x := fun h2 => by
      have := ((one_lt_rootMultiplicity_iff_isRoot hq0).1 h2).2
      rw [IsRoot.def, hqd'] at this
      exact mul_ne_zero two_ne_zero (mul_ne_zero (hne0 x h) h') this
    omega
  have m2 : ∀ x, p.eval x ^ 2 = c ^ 2 → (derivative p).eval x = 0 → q.roots.count x = 2 := fun x h h' => by
    rw [count_roots]
    have a1 := (one_lt_rootMultiplicity_iff_isRoot hq0 (t := x)).2 ⟨by rw [IsRoot.def, hqe, h, sub_self], by rw [IsRoot.def, hqd', h', mul_zero, mul_zero]⟩
    have a2 : ¬ 2 < q.rootMultiplicity x := fun h2 => by
      have := (lt_rootMultiplicity_iff_isRoot_iterate_derivative hq0).1 h2 2 le_rfl
      rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, IsRoot.def, hqdd, h'] at this
      exact mul_ne_zero two_ne_zero (mul_ne_zero (hne0 x h) (hsimple x h')) (by linear_combination this)
    omega
  -- the number of the cell
  have hcell : ∀ x : ℝ, ∃ j, j ≤ T ∧ (∀ k, k < j → r k < x) ∧ (j < T → x ≤ r j) := by
    intro x
    classical
    have hex : ∃ j, T ≤ j ∨ x ≤ r j := ⟨T, Or.inl le_rfl⟩
    refine ⟨Nat.find hex, Nat.find_min' hex (Or.inl le_rfl), fun k hk => ?_, fun h => ?_⟩
    · have := Nat.find_min hex hk
      push Not at this; exact this.2
    · exact (Nat.find_spec hex).resolve_left (by omega)
  choose g g1 g2 g3 using hcell
  have guniq : ∀ x j, j ≤ T → (∀ k, k < j → r k < x) → (j < T → x ≤ r j) → g x = j := by
    intro x j h1 h2 h3
    rcases lt_trichotomy (g x) j with h | h | h
    · exact absurd (h2 _ h) (not_lt.2 (g3 x (by omega)))
    · exact h
    · exact absurd (g2 x j h) (not_lt.2 (h3 (by have := g1 x; omega)))
  -- the sums over the cells
  have hsum : q.roots.card = ∑ j ∈ Finset.range (T + 1), ∑ x ∈ q.roots.toFinset.filter (fun x => g x = j), q.roots.count x := by
    rw [Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_range.2 (Nat.lt_succ_of_le (g1 x))), Multiset.toFinset_sum_count_eq]
  -- the last cell
  have FR : ∑ x ∈ q.roots.toFinset.filter (fun x => g x = T), q.roots.count x = 1 := by
    have ht := (abs_tendsto_atTop p (by rw [← natDegree_pos_iff_degree_pos]; omega)).eventually_ge_atTop |c|
    obtain ⟨y, hy1, hy2⟩ := (ht.and (Filter.eventually_gt_atTop (r (T - 1)))).exists
    obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc hy2.le (cont _ _) (Set.mem_Icc.2 ⟨by simp only [zr (T - 1) (by omega)]; exact hc2.le, sq_le_sq.2 hy1⟩)
    simp only at hx'
    have hx1 : r (T - 1) < x := lt_of_le_of_ne hx.1 (by rintro rfl; rw [zr (T - 1) (by omega)] at hx'; exact hc2.ne hx')
    have : q.roots.toFinset.filter (fun x => g x = T) = {x} := by
      ext w
      rw [Finset.mem_filter, hroot, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        have h3 := g2 w (T - 1) (by omega)
        by_contra hne
        rcases lt_or_gt_of_ne hne with h4 | h4
        · obtain ⟨v, v1, v2, v3⟩ := rolle w x h4 (h1.trans hx'.symm)
          have := cellR v (h3.trans v1)
          rcases v3 with v3 | v3; exacts [this.1 v3, this.2 v3]
        · obtain ⟨v, v1, v2, v3⟩ := rolle x w h4 (hx'.trans h1.symm)
          have := cellR v (hx1.trans v1)
          rcases v3 with v3 | v3; exacts [this.1 v3, this.2 v3]
      · rintro rfl
        exact ⟨hx', guniq _ T le_rfl (fun k hk => (hmono k (T - 1) (by omega) (by omega)).trans_lt hx1) (fun h => absurd h (lt_irrefl _))⟩
    rw [this, Finset.sum_singleton]; exact m1 x hx' (cellR x hx1).2
  -- the first cell
  have FL : ∑ x ∈ q.roots.toFinset.filter (fun x => g x = 0), q.roots.count x = 1 := by
    have hdc : (p.comp (-X)).natDegree = T := by rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one, hd]
    have ht := (abs_tendsto_atTop (p.comp (-X)) (by rw [← natDegree_pos_iff_degree_pos]; omega)).eventually_ge_atTop |c|
    obtain ⟨y, hy1, hy2⟩ := (ht.and (Filter.eventually_gt_atTop (-r 0))).exists
    rw [eval_comp, eval_neg, eval_X] at hy1
    have hy2' : -y < r 0 := by linarith
    obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc' hy2'.le (cont _ _) (Set.mem_Icc.2 ⟨by simp only [zr 0 (by omega)]; exact hc2.le, sq_le_sq.2 hy1⟩)
    simp only at hx'
    have hx1 : x < r 0 := lt_of_le_of_ne hx.2 (by rintro rfl; rw [zr 0 (by omega)] at hx'; exact hc2.ne hx')
    have : q.roots.toFinset.filter (fun x => g x = 0) = {x} := by
      ext w
      rw [Finset.mem_filter, hroot, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        have h3 : w < r 0 := by
          refine lt_of_le_of_ne (by have := g3 w (by omega); rwa [h2] at this) ?_
          rintro rfl; rw [zr 0 (by omega)] at h1; exact hc2.ne h1
        by_contra hne
        rcases lt_or_gt_of_ne hne with h4 | h4
        · obtain ⟨v, v1, v2, v3⟩ := rolle w x h4 (h1.trans hx'.symm)
          have := cellL v (v2.trans hx1)
          rcases v3 with v3 | v3; exacts [this.1 v3, this.2 v3]
        · obtain ⟨v, v1, v2, v3⟩ := rolle x w h4 (hx'.trans h1.symm)
          have := cellL v (v2.trans h3)
          rcases v3 with v3 | v3; exacts [this.1 v3, this.2 v3]
      · rintro rfl
        exact ⟨hx', guniq _ 0 (Nat.zero_le _) (fun k hk => absurd hk (Nat.not_lt_zero _)) (fun _ => hx1.le)⟩
    rw [this, Finset.sum_singleton]; exact m1 x hx' (cellL x hx1).2
  -- the other cells
  have FM : ∀ k, k + 1 < T → ∑ x ∈ q.roots.toFinset.filter (fun x => g x = k + 1), q.roots.count x = if |p.eval (ξ k)| < |c| then 0 else 2 := by
    intro k hk
    obtain ⟨a1, a2, a3⟩ := hξ k hk
    have hmem : ∀ w, w ∈ q.roots.toFinset.filter (fun x => g x = k + 1) ↔ (p.eval w ^ 2 = c ^ 2 ∧ r k < w ∧ w < r (k + 1)) := by
      intro w
      rw [Finset.mem_filter, hroot]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, g2 w k (by omega), lt_of_le_of_ne (by have := g3 w (by omega); rwa [h2] at this) ?_⟩
        rintro rfl; rw [zr (k + 1) hk] at h1; exact hc2.ne h1
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, guniq _ (k + 1) (by omega) (fun j hj => (hmono j k (by omega) (by omega)).trans_lt h2) (fun _ => h3.le)⟩
    split_ifs with hlt
    · rw [Finset.sum_eq_zero]
      intro w hw
      obtain ⟨h1, h2, h3⟩ := (hmem w).1 hw
      exfalso
      have h4 : p.eval (ξ k) ^ 2 < c ^ 2 := sq_lt_sq.2 hlt
      by_cases h5 : w = ξ k
      · rw [h5] at h1; exact h4.ne h1
      · have := cmax k hk w h2 h3 h5; linarith
    · have hge : c ^ 2 ≤ p.eval (ξ k) ^ 2 := sq_le_sq.2 (not_lt.1 hlt)
      rcases hge.eq_or_lt with heq | hgt
      · have : q.roots.toFinset.filter (fun x => g x = k + 1) = {ξ k} := by
          ext w
          rw [hmem, Finset.mem_singleton]
          constructor
          · rintro ⟨h1, h2, h3⟩
            by_contra hne
            have := cmax k hk w h2 h3 hne; linarith
          · rintro rfl; exact ⟨heq.symm, a1, a2⟩
        rw [this, Finset.sum_singleton]; exact m2 _ heq.symm a3
      · obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc a1.le (cont _ _) (Set.mem_Icc.2 ⟨by simp only [zr k (by omega)]; exact hc2.le, hgt.le⟩)
        obtain ⟨y, hy, hy'⟩ := intermediate_value_Icc' a2.le (cont _ _) (Set.mem_Icc.2 ⟨by simp only [zr (k + 1) hk]; exact hc2.le, hgt.le⟩)
        simp only at hx' hy'
        have x1 : r k < x := lt_of_le_of_ne hx.1 (by rintro rfl; rw [zr k (by omega)] at hx'; exact hc2.ne hx')
        have x2 : x < ξ k := lt_of_le_of_ne hx.2 (by rintro rfl; exact hgt.ne hx'.symm)
        have y1 : ξ k < y := lt_of_le_of_ne hy.1 (by rintro rfl; exact hgt.ne hy'.symm)
        have y2 : y < r (k + 1) := lt_of_le_of_ne hy.2 (by rintro rfl; rw [zr (k + 1) hk] at hy'; exact hc2.ne hy')
        -- two points on the same side
        have side : ∀ u v, r k < u → u < v → v < r (k + 1) → p.eval u ^ 2 = c ^ 2 → p.eval v ^ 2 = c ^ 2 → u < ξ k ∧ ξ k < v := by
          intro u v h1 h2 h3 h4 h5
          obtain ⟨w, w1, w2, w3⟩ := rolle u v h2 (h4.trans h5.symm)
          have := cell0 k hk w (h1.trans w1) (w2.trans h3)
          rcases w3 with w3 | w3
          · exact absurd w3 this.1
          · have := this.2 w3; rw [this] at w1 w2; exact ⟨w1, w2⟩
        have hset : q.roots.toFinset.filter (fun x => g x = k + 1) = {x, y} := by
          ext w
          rw [hmem, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨h1, h2, h3⟩
            by_contra hne
            push Not at hne
            rcases lt_or_gt_of_ne hne.1 with h4 | h4
            · have := (side w x h2 h4 (x2.trans a2) h1 hx').2; linarith
            · rcases lt_or_gt_of_ne hne.2 with h5 | h5
              · have b1 := (side x w x1 h4 h3 hx' h1).2
                have b2 := (side w y h2 h5 y2 h1 hy').1; linarith
              · have := (side y w (a1.trans y1) h5 h3 hy' h1).1; linarith
          · rintro (rfl | rfl)
            · exact ⟨hx', x1, x2.trans a2⟩
            · exact ⟨hy', a1.trans y1, y2⟩
        rw [hset, Finset.sum_pair (x2.trans y1).ne, m1 x hx' (fun h => x2.ne ((cell0 k hk x x1 (x2.trans a2)).2 h)), m1 y hy' (fun h => y1.ne' ((cell0 k hk y (a1.trans y1) y2).2 h))]
  -- the total
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  have hR : (derivative p).roots.toFinset = Ξ := by rw [← hΞr]; exact Finset.val_toFinset Ξ
  have hF : ((derivative p).roots.toFinset.filter fun ξ => |p.eval ξ| < |c|).card = ∑ k ∈ Finset.range T', if |p.eval (ξ k)| < |c| then 1 else 0 := by
    rw [hR, Finset.card_filter, hΞ, Finset.sum_image hinj]; rfl
  rw [hsum, Finset.sum_range_succ, FR, Finset.sum_range_succ', FL, Finset.sum_congr rfl fun k hk => FM k (by have := Finset.mem_range.1 hk; omega), hF, Finset.mul_sum]
  have : ∑ k ∈ Finset.range T', (if |p.eval (ξ k)| < |c| then 0 else 2) + ∑ k ∈ Finset.range T', 2 * (if |p.eval (ξ k)| < |c| then 1 else 0) = 2 * T' := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => (show _ = 2 by split_ifs <;> rfl), Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  omega

/-- the number of the roots of `[T+1]² - c²` that are not real -/
theorem count_sq (T : ℕ) (c : ℝ) : nonrealCount (Chebyshev.S ℝ (T : ℤ) ^ 2 - C (c ^ 2)) = 2 * ((derivative (Chebyshev.S ℝ (T : ℤ))).roots.toFinset.filter fun ξ => |(Chebyshev.S ℝ (T : ℤ)).eval ξ| < |c|).card := by
  rcases Nat.eq_zero_or_pos T with h0 | hT
  · subst h0
    have e1 : (Chebyshev.S ℝ ((0 : ℕ) : ℤ)) ^ 2 - C (c ^ 2) = C (1 - c ^ 2) := by simp
    have e2 : nonrealCount (C (1 - c ^ 2)) = 0 := by unfold nonrealCount; rw [Polynomial.map_C, roots_C]; simp
    rw [e1, e2]; simp
  · by_cases hc : c = 0
    · subst hc
      have e1 : (Chebyshev.S ℝ (T : ℤ)) ^ 2 - C ((0 : ℝ) ^ 2) = Chebyshev.S ℝ (T : ℤ) ^ 2 := by simp
      rw [e1, nrc_splits (pow_ne_zero _ (S_ne T)) ((S_splits T).pow 2), Finset.filter_false_of_mem, Finset.card_empty]
      intro x _ h; rw [abs_zero] at h; exact absurd h (not_lt.2 (abs_nonneg _))
    · obtain ⟨F, hF, hF'⟩ := S_roots T
      let r : ℕ → ℝ := fun k => if h : k < T then F.orderEmbOfFin hF ⟨k, h⟩ else 0
      have hr : ∀ k (h : k < T), r k = F.orderEmbOfFin hF ⟨k, h⟩ := fun k h => dite_eq_left h
      have h1 := real_count hT (S_monic T).1 (S_monic T).2 (r := r) (fun i j hij hj => by
          rw [hr i (hij.trans hj), hr j hj]; exact (F.orderEmbOfFin hF).strictMono hij)
        (fun x => by
          have a1 : (Chebyshev.S ℝ (T : ℤ)).eval x = 0 ↔ x ∈ F := by rw [← Finset.mem_val, hF', mem_roots (S_ne T)]; rfl
          rw [a1, ← Finset.mem_coe, ← Finset.range_orderEmbOfFin F hF]
          constructor
          · rintro ⟨⟨k, hk⟩, rfl⟩; exact ⟨k, hk, (hr k hk).symm⟩
          · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, hk⟩, (hr k hk).symm⟩) hc
      have hm : (Chebyshev.S ℝ (T : ℤ) ^ 2 - C (c ^ 2)).Monic := ((S_monic T).1.pow 2).sub_of_left (lt_of_le_of_lt degree_C_le (by
        rw [← natDegree_pos_iff_degree_pos, (S_monic T).1.natDegree_pow, (S_monic T).2]; omega))
      have h2 := nrc_add hm.ne_zero
      rw [natDegree_sub_C, (S_monic T).1.natDegree_pow, (S_monic T).2] at h2
      omega
end Count
end PartY3
end MOPOLY

/-! ### part X -/
namespace MOPOLY
section PartX
open F1 F16 F74 FANCHAR Polynomial
open HXT41 (levIdx)
open FANPLACE (Pl dd ll ip Gm)
open FANPERRON (Gam)

section Pr
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

include hM in
/-- the eigenvalues of `Γ` are at most `2 cos(π/h)` in absolute value -/
theorem gam_bound {μ : ℝ} {f : B → ℝ} (hf : f ≠ 0) (h : (Gam M).mulVec f = μ • f) : |μ| ≤ 2 * Real.cos (Real.pi / χ.order) := by
  obtain ⟨-, -, -, ⟨r, hr, he⟩, -⟩ := FANPERRON.unitProof_FANPERRON B W M cs hM χ
  have h1 : ∀ i, |μ| * |f i| ≤ ∑ j, Gam M i j * |f j| := fun i => by
    have := congrFun h i
    rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at this
    rw [← abs_mul, ← this]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have h0 : (0 : ℝ) ≤ Gam M i j := gm_nonneg i j
    rw [abs_mul, abs_of_nonneg h0]
  have h2 : ∑ i, r i * ∑ j, Gam M i j * |f j| = 2 * Real.cos (Real.pi / χ.order) * ∑ j, r j * |f j| := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrFun he j
    rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at this
    calc ∑ i, r i * (Gam M i j * |f j|) = (∑ i, Gam M j i * r i) * |f j| := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [show Gam M i j = Gam M j i from gm_symm i j]; ring
      _ = _ := by rw [this]; ring
  have h3 : |μ| * ∑ i, r i * |f i| ≤ 2 * Real.cos (Real.pi / χ.order) * ∑ j, r j * |f j| := by
    rw [← h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_left (h1 i) (hr i).le
    linarith
  have h4 : 0 < ∑ i, r i * |f i| := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hf
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hr j).le (abs_nonneg _)) ⟨i, Finset.mem_univ i, mul_pos (hr i) (abs_pos.2 hi)⟩
  exact le_of_mul_le_mul_right h3 h4

theorem sl_zero (i : B) : sl χ 0 i = if χ.colour i = true then 1 else 0 := by
  unfold sl; cases χ.colour i <;> simp

theorem gam_bip0 : Bip χ.colour (Gam M) := by have := gam_bip cs χ 0; rwa [cr_zero] at this

theorem slice_exp0 (n : ℕ) (j : B) (h : Pl χ ((n : ℤ), j)) : dd χ ((n : ℤ), j) = ∑ i, Mn M χ.colour n i j • dd χ (sl χ 0 i, i) := by
  have h1 := slice_exp cs χ 0 n j (by rwa [zero_add])
  simp only [zero_add, cr_zero] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sl_zero, slg_zero]

theorem Mn_gam (i j : B) {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Mn M χ.colour (sl χ 0 j + 2) i j = if χ.colour i = true then (if χ.colour j = true then (Gam M * Gam M - 1) i j else Gam M i j) else -(if χ.colour j = true then Gam M i j else (1 : Matrix B B ℝ) i j) := by
  unfold Mn
  rw [sl_zero]
  by_cases hj : χ.colour j = true
  · simp only [hj, ite_true]
    rw [show (1 : ℤ) + 2 - 1 = 2 by norm_num, show (1 : ℤ) + 2 - 2 = 1 by norm_num, Chebyshev.S_one, Chebyshev.S_two, map_sub, map_pow, map_one, aeval_X, pow_two]
  · simp only [hj, Bool.false_eq_true, ite_false]
    rw [show (0 : ℤ) + 2 - 1 = 1 by norm_num, show (0 : ℤ) + 2 - 2 = 0 by norm_num, Chebyshev.S_one, Chebyshev.S_zero, map_one, aeval_X]

/-- the diagonal projections over `ℝ` -/
def Er (c : B → Bool) (v : Bool) : Matrix B B ℝ := Matrix.diagonal fun i => if c i = v then 1 else 0

include hM in
/-- the characteristic polynomial of `γ` at `y²` -/
theorem cp_gam {y : ℝ} (hy : y ≠ 0) : (LinearMap.charpoly (ρ (FANPLACE.gam χ))).eval (y * y) = (-y) ^ Fintype.card B * (Gam M).charpoly.eval (-(y + y⁻¹)) := by
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  have ht := sl_acy cs χ 0
  obtain ⟨b, hb⟩ := acy_basis cs χ hM hω ht
  set N : Matrix B B ℝ := Matrix.of fun i j => Mn M χ.colour (sl χ 0 j + 2) i j with hN
  have hmat : LinearMap.toMatrix b b (ρ (FANPLACE.gam χ)) = N := by
    ext i j
    rw [LinearMap.toMatrix_apply, hb, ← FANPLACE.dd_2]
    simp only
    obtain ⟨n, hn⟩ : ∃ n : ℕ, sl χ 0 j + 2 = n := by rw [sl_zero]; split_ifs; exacts [⟨3, by norm_num⟩, ⟨2, by norm_num⟩]
    have hp := FANPLACE.pl_2 cs χ (ht.1 j)
    simp only at hp
    rw [hN, Matrix.of_apply, hn]
    rw [hn] at hp
    rw [slice_exp0 cs χ n j hp]
    simp only [← hb]
    change b.coord i _ = _
    rw [map_sum, Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ i) h
  set g := Gam M
  set e0 : Matrix B B ℝ := Er χ.colour false with he0
  set e1 : Matrix B B ℝ := Er χ.colour true with he1
  have h1 : e0 + e1 = 1 := by
    rw [he0, he1]; unfold Er; rw [Matrix.diagonal_add, ← Matrix.diagonal_one]; congr 1; funext i; cases χ.colour i <;> simp
  have h00 : e0 * e0 = e0 := by rw [he0]; unfold Er; rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; split_ifs <;> simp
  have h11 : e1 * e1 = e1 := by rw [he1]; unfold Er; rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; split_ifs <;> simp
  have h01 : e0 * e1 = 0 := by rw [he0, he1]; unfold Er; rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]; congr 1; funext i; cases χ.colour i <;> simp
  have h10 : e1 * e0 = 0 := by rw [he0, he1]; unfold Er; rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]; congr 1; funext i; cases χ.colour i <;> simp
  have hb' := gam_bip0 cs χ
  have g0 : g * e0 = e1 * g := by
    ext i j; rw [he0, he1]; unfold Er; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : g i j = 0
    · rw [h]; simp
    · have := hb' i j h
      cases hi : χ.colour i <;> cases hj : χ.colour j <;> simp_all
  have g1 : g * e1 = e0 * g := by
    ext i j; rw [he0, he1]; unfold Er; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : g i j = 0
    · rw [h]; simp
    · have := hb' i j h
      cases hi : χ.colour i <;> cases hj : χ.colour j <;> simp_all
  have hN2 : N = e1 * (g * e0 + (g * g - 1) * e1) - e0 * (e0 + g * e1) := by
    ext i j
    rw [hN, Matrix.of_apply, Mn_gam, show Gam M = g from rfl]
    have hd : ∀ (v : Bool) (A : Matrix B B ℝ), (Er χ.colour v * A) i j = (if χ.colour i = v then 1 else 0) * A i j := fun v A => by unfold Er; rw [Matrix.diagonal_mul]
    have hd' : ∀ (v : Bool) (A : Matrix B B ℝ), (A * Er χ.colour v) i j = A i j * (if χ.colour j = v then 1 else 0) := fun v A => by unfold Er; rw [Matrix.mul_diagonal]
    have hd0 : e0 i j = (1 : Matrix B B ℝ) i j * (if χ.colour j = false then 1 else 0) := by rw [← hd', one_mul]
    have hR : (e1 * (g * e0 + (g * g - 1) * e1) - e0 * (e0 + g * e1)) i j = (if χ.colour i = true then 1 else 0) * (g i j * (if χ.colour j = false then 1 else 0) + (g * g - 1) i j * (if χ.colour j = true then 1 else 0)) -
        (if χ.colour i = false then 1 else 0) * ((1 : Matrix B B ℝ) i j * (if χ.colour j = false then 1 else 0) + g i j * (if χ.colour j = true then 1 else 0)) := by
      rw [Matrix.sub_apply, he1, he0, hd, hd, Matrix.add_apply, Matrix.add_apply, hd', hd', hd', ← he0, hd0]
    rw [hR]
    cases χ.colour i <;> cases χ.colour j <;> simp
  have hN3 : N = e1 * (g * g - 1) - e0 + e1 * g - e0 * g := by
    have k1 : e1 * (g * e0) = e1 * g := by rw [g0, ← mul_assoc, h11]
    have k2 : e1 * ((g * g - 1) * e1) = e1 * (g * g - 1) := by
      rw [sub_mul, mul_assoc g, g1, ← mul_assoc g, g0, one_mul, mul_sub, mul_sub, mul_one, mul_assoc e1 g g, ← mul_assoc e1 e1, h11]
    have k3 : e0 * (g * e1) = e0 * g := by rw [g1, ← mul_assoc, h00]
    rw [hN2, mul_add, mul_add, k1, k2, k3, h00]; abel
  have hid := gam_id (K := ℝ) (y := y) h1 h00 h11 h01 h10 g0 g1
  rw [← hN3] at hid
  have d1 : (1 + e1 * g).det = 1 := by
    have : e1 * g = (e1 * g) * e0 := by rw [mul_assoc, g0, ← mul_assoc, h11]
    rw [this, Matrix.det_one_add_mul_comm, ← mul_assoc, h01, zero_mul, add_zero, Matrix.det_one]
  have d2 : (e0 + y • e1).det ≠ 0 := by
    have : e0 + y • e1 = Matrix.diagonal fun i => if χ.colour i = false then 1 else y := by
      rw [he0, he1]; unfold Er; rw [← Matrix.diagonal_smul, Matrix.diagonal_add]; congr 1; funext i; simp only [Pi.smul_apply, smul_eq_mul]; cases χ.colour i <;> simp
    rw [this, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by split_ifs; exacts [one_ne_zero, hy]
  have d3 := congrArg Matrix.det hid
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, d1, one_mul, mul_comm] at d3
  have d4 := mul_left_cancel₀ d2 d3
  have e2 : (y * y + 1) • (1 : Matrix B B ℝ) + y • g = (-y) • (Matrix.scalar B (-(y + y⁻¹)) - g) := by
    rw [smul_sub, neg_smul y g, sub_neg_eq_add]
    congr 1
    rw [Matrix.scalar_apply, ← Matrix.diagonal_smul, ← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    congr 1; funext i; simp only [Pi.smul_apply, smul_eq_mul]; field_simp
  rw [e2, Matrix.det_smul, ← Matrix.eval_charpoly] at d4
  rw [← LinearMap.charpoly_toMatrix (ρ (FANPLACE.gam χ)) b, hmat, Matrix.eval_charpoly, ← d4]
  congr 1
  ext i j; rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.scalar_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply]; split_ifs <;> simp

theorem ex_fun {α : Type*} (s : Multiset α) (h : s.card = Fintype.card B) : ∃ f : B → α, Finset.univ.val.map f = s := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep s
  have h' : Fintype.card B = l.length := h.symm
  let e : B ≃ Fin l.length := Fintype.equivFinOfCardEq h'
  refine ⟨l.get ∘ e, ?_⟩
  rw [← Multiset.map_map]
  have : Finset.univ.val.map e = (Finset.univ : Finset (Fin l.length)).val := by rw [← Finset.map_univ_equiv e]; rfl
  rw [this, Fin.univ_val_map, List.ofFn_get]; rfl

theorem ord_pos : 0 < χ.order := by
  have : 0 < orderOf (χ.prod true * χ.prod false) := orderOf_pos _
  exact this

theorem gam_pow : FANPLACE.gam χ ^ χ.order = 1 := by
  have h1 : (χ.prod true * χ.prod false) ^ χ.order = 1 := pow_orderOf_eq_one _
  have h2 := mul_pow_mul (χ.prod false) (χ.prod true) χ.order
  rw [h1, mul_one] at h2
  exact mul_eq_right.1 h2

include hM in
/-- the exponents exist -/
theorem exps_exist : ∃ e, IsExps χ e := by
  have h2 := SGINST.two_le_order cs χ hM
  have hh := ord_pos cs χ
  have : NeZero χ.order := ⟨hh.ne'⟩
  have : Nonempty B := hM.1
  set f := ρ (FANPLACE.gam χ) with hf
  set p := (LinearMap.charpoly f).map (algebraMap ℝ ℂ) with hp
  have hm : p.Monic := (LinearMap.charpoly_monic f).map _
  have hcard : p.roots.card = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hdeg : p.natDegree = Fintype.card B := by rw [hp, (LinearMap.charpoly_monic f).natDegree_map, LinearMap.charpoly_natDegree, Module.finrank_finsupp_self]
  obtain ⟨w, hw⟩ := ex_fun (B := B) p.roots (hcard.trans hdeg)
  have hprod : p = ∏ i, (X - C (w i)) := by
    rw [← Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hcard, ← hw, Multiset.map_map]; rfl
  have hroot : ∀ i, w i ^ χ.order = 1 ∧ w i ≠ 1 := by
    intro i
    have hr : p.IsRoot (w i) := by
      rw [hprod, IsRoot.def, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    constructor
    · let b : Module.Basis B ℝ (B →₀ ℝ) := Finsupp.basisSingleOne
      let N := LinearMap.toMatrix b b f
      have e1 : p = (N.map (algebraMap ℝ ℂ)).charpoly := by rw [Matrix.charpoly_map, LinearMap.charpoly_toMatrix]
      have e2 : N.map (algebraMap ℝ ℂ) ^ χ.order = 1 := by
        have : N ^ χ.order = 1 := by
          change LinearMap.toMatrix b b f ^ χ.order = 1
          rw [LinearMap.toMatrix_pow, hf, ← map_pow, gam_pow, map_one, LinearMap.toMatrix_one]
        rw [← RingHom.mapMatrix_apply, ← map_pow, this, map_one]
      rw [e1, ← Matrix.mem_spectrum_iff_isRoot_charpoly] at hr
      have h3 := spectrum.pow_mem_pow _ χ.order hr
      rw [e2, spectrum.one_eq] at h3
      exact h3
    · intro h1
      rw [h1, hp, IsRoot.def, ← map_one (algebraMap ℝ ℂ), Polynomial.eval_map_algebraMap, Polynomial.aeval_algebraMap_apply] at hr
      have h3 : (LinearMap.charpoly f).eval 1 = 0 := by
        rw [← Polynomial.coe_aeval_eq_eval]; exact (algebraMap ℝ ℂ).injective (by rw [hr, map_zero])
      have h4 := cp_gam cs χ hM (y := 1) one_ne_zero
      rw [mul_one, h3, eq_comm, mul_eq_zero] at h4
      rcases h4 with h4 | h4
      · exact (pow_ne_zero _ (by norm_num)) h4
      · rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at h4
        obtain ⟨v, hv, he⟩ := h4
        have h5 : (Gam M).mulVec v = (-2 : ℝ) • v := by
          rw [Matrix.sub_mulVec, sub_eq_zero] at he
          rw [← he, Matrix.scalar_apply]
          funext k; rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]; norm_num
        have h6 := gam_bound cs χ hM hv h5
        have h7 : Real.cos (Real.pi / χ.order) < 1 := by
          have : (2 : ℝ) ≤ χ.order := by exact_mod_cast h2
          have hpi := Real.pi_pos
          rw [← Real.cos_zero]
          refine Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ?_ (by positivity)
          rw [div_le_iff₀ (by positivity)]; nlinarith
        rw [abs_of_nonpos (by norm_num)] at h6
        linarith
  have hprim := Complex.isPrimitiveRoot_exp χ.order hh.ne'
  choose e he1 he2 using fun i => hprim.eq_pow_of_pow_eq_one (hroot i).1
  refine ⟨e, fun i => ⟨?_, he1 i⟩, ?_⟩
  · by_contra h0
    have : e i = 0 := by omega
    have h3 := he2 i
    rw [this, pow_zero] at h3
    exact (hroot i).2 h3.symm
  · change p = _
    rw [hprod]; exact Finset.prod_congr rfl fun i _ => by rw [he2]

variable {e : B → ℕ} (he : IsExps χ e)

include he in
/-- `e ↦ h - e` permutes the exponents -/
theorem exps_symm : Finset.univ.val.map (fun i => χ.order - e i) = Finset.univ.val.map e := by
  have hh := ord_pos cs χ
  have hprim := Complex.isPrimitiveRoot_exp χ.order hh.ne'
  set ζ := Complex.exp (2 * Real.pi * Complex.I / (χ.order : ℂ)) with hζ
  have h1 := congrArg (Polynomial.map (starRingEnd ℂ)) he.2
  rw [Polynomial.map_map, show (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ from RingHom.ext fun r => Complex.conj_ofReal r, he.2, Polynomial.map_prod] at h1
  have hnorm : ‖ζ‖ = 1 := hprim.norm'_eq_one hh.ne'
  have hc : ∀ i, (starRingEnd ℂ) (ζ ^ e i) = ζ ^ (χ.order - e i) := fun i => by
    rw [← Complex.inv_eq_conj (by rw [norm_pow, hnorm, one_pow])]
    refine inv_eq_of_mul_eq_one_left ?_
    rw [← pow_add, Nat.sub_add_cancel (he.1 i).2.le, hprim.pow_eq_one]
  have h2 : ∀ g : B → ℕ, (∏ i, (X - C (ζ ^ g i))).roots = Finset.univ.val.map fun i => ζ ^ g i := fun g => by
    have : ∏ i, (X - C (ζ ^ g i)) = ((Finset.univ.val.map fun i => ζ ^ g i).map fun a => X - C a).prod := by rw [Multiset.map_map]; rfl
    rw [this, Polynomial.roots_multiset_prod_X_sub_C]
  have h3 : (Finset.univ.val.map fun i => ζ ^ e i) = Finset.univ.val.map fun i => ζ ^ (χ.order - e i) := by
    rw [← h2, ← h2 fun i => χ.order - e i]
    have h1' := congrArg Polynomial.roots h1
    refine h1'.trans ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hc]
  have hinj : Set.InjOn (fun k : ℕ => ζ ^ k) (Set.Iio χ.order) := fun i hi j hj h => hprim.pow_inj hi hj h
  have hl := hinj.leftInvOn_invFunOn
  have h4 := congrArg (Multiset.map (Function.invFunOn (fun k : ℕ => ζ ^ k) (Set.Iio χ.order))) h3
  rw [Multiset.map_map, Multiset.map_map] at h4
  rw [Multiset.map_congr rfl (fun i _ => (show (Function.invFunOn (fun k : ℕ => ζ ^ k) (Set.Iio χ.order) ∘ fun i => ζ ^ e i) i = e i from hl (he.1 i).2)),
    Multiset.map_congr rfl (fun i _ => (show (Function.invFunOn (fun k : ℕ => ζ ^ k) (Set.Iio χ.order) ∘ fun i => ζ ^ (χ.order - e i)) i = χ.order - e i from hl (Nat.sub_lt hh (he.1 i).1)))] at h4
  exact h4.symm

include he in
theorem prod_symm {R : Type*} [CommMonoid R] (F : ℕ → R) : ∏ i, F (χ.order - e i) = ∏ i, F (e i) := by
  have := congrArg (fun s => (s.map F).prod) (exps_symm cs χ he)
  simp only [Multiset.map_map] at this
  exact this

theorem ang (i : B) : Real.pi * ((χ.order - e i : ℕ) : ℝ) / χ.order = Real.pi - Real.pi * e i / χ.order ∨ χ.order < e i := by
  rcases le_or_gt (e i) χ.order with h | h
  · left
    have : (χ.order : ℝ) ≠ 0 := by exact_mod_cast (ord_pos cs χ).ne'
    rw [Nat.cast_sub h]; field_simp
  · exact Or.inr h

include he in
theorem ang' (i : B) : Real.pi * ((χ.order - e i : ℕ) : ℝ) / χ.order = Real.pi - Real.pi * e i / χ.order :=
  (ang cs χ i).resolve_right (not_lt.2 (he.1 i).2.le)

include hM he in
/-- the eigenvalues of `Γ` are the numbers `2 cos(πe/h)` -/
theorem cp_G : (Gam M).charpoly = ∏ i, (X - C (2 * Real.cos (Real.pi * e i / χ.order))) := by
  have hh := ord_pos cs χ
  have hh' : (χ.order : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  have hh2 : (χ.order : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  set A := (Gam M).charpoly with hA
  set P := ∏ i, (X - C (2 * Real.cos (Real.pi * e i / χ.order))) with hP
  have key : ∀ z : ℝ, z ≤ -2 → A.eval z ^ 2 = P.eval z ^ 2 := by
    intro z hz
    obtain ⟨y, hy0, hy⟩ : ∃ y : ℝ, 0 < y ∧ y * y + z * y + 1 = 0 := by
      have hd : 0 ≤ z ^ 2 - 4 := by nlinarith
      have hs := Real.sq_sqrt hd
      refine ⟨(-z + Real.sqrt (z ^ 2 - 4)) / 2, by have := Real.sqrt_nonneg (z ^ 2 - 4); linarith, by nlinarith⟩
    have hz' : -(y + y⁻¹) = z := by field_simp; linarith
    have h1 := cp_gam cs χ hM hy0.ne'
    rw [hz'] at h1
    set Q := LinearMap.charpoly (ρ (FANPLACE.gam χ))
    have h2 : ((Q.eval (y * y) : ℝ) : ℂ) = ∏ i, (((y * y : ℝ) : ℂ) - Complex.exp (2 * Real.pi * Complex.I / (χ.order : ℂ)) ^ e i) := by
      have := congrArg (Polynomial.eval ((y * y : ℝ) : ℂ)) he.2
      rw [Polynomial.eval_prod] at this
      simp only [eval_sub, eval_X, eval_C] at this
      rw [← this, Polynomial.eval_map_algebraMap, ← Complex.coe_algebraMap, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval]
    have hw : ∀ i, Complex.exp (2 * Real.pi * Complex.I / (χ.order : ℂ)) ^ e i = (Real.cos (2 * (Real.pi * e i / χ.order)) : ℂ) + (Real.sin (2 * (Real.pi * e i / χ.order)) : ℂ) * Complex.I := fun i => by
      rw [← Complex.exp_nat_mul, show (e i : ℂ) * (2 * Real.pi * Complex.I / (χ.order : ℂ)) = ((2 * (Real.pi * e i / χ.order) : ℝ) : ℂ) * Complex.I by push_cast; field_simp, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have h3 : ((Q.eval (y * y) ^ 2 : ℝ) : ℂ) = ((∏ i, ((-y) * (z - 2 * Real.cos (Real.pi * e i / χ.order)) * ((-y) * (z + 2 * Real.cos (Real.pi * e i / χ.order)))) : ℝ) : ℂ) := by
      have hconj : ((Q.eval (y * y) : ℝ) : ℂ) = (starRingEnd ℂ) ((Q.eval (y * y) : ℝ) : ℂ) := (Complex.conj_ofReal _).symm
      rw [Complex.ofReal_pow, pow_two]
      nth_rewrite 2 [hconj]
      rw [h2, map_prod, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hw, map_sub, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
      set θ := Real.pi * e i / χ.order
      have c1 : (Real.sin (2 * θ) : ℂ) ^ 2 + (Real.cos (2 * θ) : ℂ) ^ 2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq (2 * θ)
      have c2 : (Real.cos (2 * θ) : ℂ) = 2 * (Real.cos θ : ℂ) ^ 2 - 1 := by exact_mod_cast Real.cos_two_mul θ
      have c3 : (y : ℂ) * y + z * y + 1 = 0 := by exact_mod_cast hy
      push_cast at c1 c2 ⊢
      linear_combination (-(Complex.sin (2 * θ)) ^ 2) * Complex.I_sq + c1 - 2 * (y : ℂ) ^ 2 * c2 + ((y : ℂ) * y + 1 - z * y) * c3
    have h4 : Q.eval (y * y) ^ 2 = ∏ i, ((-y) * (z - 2 * Real.cos (Real.pi * e i / χ.order)) * ((-y) * (z + 2 * Real.cos (Real.pi * e i / χ.order)))) := by exact_mod_cast h3
    have h5 : ∏ i, (z + 2 * Real.cos (Real.pi * e i / χ.order)) = P.eval z := by
      rw [hP, eval_prod, ← prod_symm cs χ he (fun k => z + 2 * Real.cos (Real.pi * k / χ.order))]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [ang' cs χ he, Real.cos_pi_sub]; simp; ring
    have h6 : ∏ i, (z - 2 * Real.cos (Real.pi * e i / χ.order)) = P.eval z := by rw [hP, eval_prod]; simp
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, h5, h6, Finset.prod_const, Finset.card_univ, h1] at h4
    have hyn : (-y) ^ Fintype.card B ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 hy0.ne')
    have h7 : ((-y) ^ Fintype.card B) ^ 2 * A.eval z ^ 2 = ((-y) ^ Fintype.card B) ^ 2 * P.eval z ^ 2 := by linear_combination h4
    exact mul_left_cancel₀ (pow_ne_zero 2 hyn) h7
  have hsq : A ^ 2 = P ^ 2 := Polynomial.eq_of_infinite_eval_eq _ _ ((Set.Iic_infinite (-2 : ℝ)).mono fun z hz => by
    simp only [Set.mem_setOf_eq, eval_pow]; exact key z hz)
  exact sq_cancel (Matrix.charpoly_monic _) (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _) (d := 1) (by rw [C_1, one_mul]; exact hsq)

include he in
theorem sin_pos' (i : B) : 0 < Real.sin (Real.pi * e i / χ.order) := by
  have h1 : (1 : ℝ) ≤ e i := by exact_mod_cast (he.1 i).1
  have h2 : (e i : ℝ) < χ.order := by exact_mod_cast (he.1 i).2
  have h3 : (0 : ℝ) < χ.order := by linarith
  refine Real.sin_pos_of_pos_of_lt_pi (by have := Real.pi_pos; positivity) ?_
  rw [div_lt_iff₀ h3]; exact mul_lt_mul_of_pos_left h2 Real.pi_pos

include he in
theorem S_uu (T : ℕ) (i : B) : (Chebyshev.S ℝ ((T : ℤ) - 1)).eval (2 * Real.cos (Real.pi * e i / χ.order)) = uu χ T (e i) := by
  unfold uu
  rw [eq_div_iff (sin_pos' cs χ he i).ne', Chebyshev.S_two_mul_real_cos]
  congr 1; push_cast; ring

include he in
theorem uu_symm (T : ℕ) (i : B) : uu χ T (χ.order - e i) ^ 2 = uu χ T (e i) ^ 2 := by
  unfold uu
  rw [ang' cs χ he, Real.sin_pi_sub, div_pow, div_pow]
  congr 1
  have e1 : (T : ℝ) * Real.pi * ((χ.order - e i : ℕ) : ℝ) / χ.order = T * Real.pi - T * Real.pi * e i / χ.order := by
    have := ang' cs χ he i
    calc _ = T * (Real.pi * ((χ.order - e i : ℕ) : ℝ) / χ.order) := by ring
      _ = _ := by rw [this]; ring
  rw [e1, Real.sin_sub, Real.sin_nat_mul_pi, zero_mul, zero_sub, neg_sq, mul_pow, Real.cos_nat_mul_pi, show ((-1 : ℝ) ^ T) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul]; norm_num, one_mul]

theorem uu_mid {T k : ℕ} (hT : Odd T) (hk : 2 * k = χ.order) : uu χ T k ^ 2 = 1 := by
  have hh := ord_pos cs χ
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  unfold uu
  rw [← hk]
  have e1 : (T : ℝ) * Real.pi * k / ((2 * k : ℕ) : ℝ) = T * (Real.pi / 2) := by push_cast; field_simp
  have e2 : Real.pi * k / ((2 * k : ℕ) : ℝ) = Real.pi / 2 := by push_cast; field_simp
  rw [e1, e2, Real.sin_pi_div_two, div_one]
  obtain ⟨j, rfl⟩ := hT
  rw [show ((2 * j + 1 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi / 2 + j * Real.pi by push_cast; ring, Real.sin_add, Real.sin_nat_mul_pi, mul_zero, add_zero, Real.sin_pi_div_two, one_mul, Real.cos_nat_mul_pi,
    ← pow_mul, mul_comm, pow_mul]
  norm_num

theorem tri (F : ℕ → ℝ[X]) (hF : ∀ i, F (χ.order - e i) = F (e i)) (he : IsExps χ e) :
    ∏ i, F (e i) = (∏ i ∈ Finset.univ.filter (fun i => 2 * e i = χ.order), F (e i)) * (∏ i ∈ Finset.univ.filter (fun i => 2 * e i < χ.order), F (e i)) ^ 2 := by
  have h1 : ∏ i ∈ Finset.univ.filter (fun i => χ.order < 2 * e i), F (e i) = ∏ i ∈ Finset.univ.filter (fun i => 2 * e i < χ.order), F (e i) := by
    rw [Finset.prod_filter, Finset.prod_filter]
    have := prod_symm cs χ he (fun k => if χ.order < 2 * k then F k else 1)
    rw [← this]
    refine Finset.prod_congr rfl fun i _ => ?_
    have a := he.1 i
    rw [hF]
    by_cases h : 2 * e i < χ.order
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  rw [pow_two]
  nth_rewrite 2 [← h1]
  rw [Finset.prod_filter, Finset.prod_filter, Finset.prod_filter, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases lt_trichotomy (2 * e i) χ.order with h | h | h
  · rw [ite_eq_right h.ne, ite_eq_left h, ite_eq_right (by omega)]; simp
  · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]; simp
  · rw [ite_eq_right h.ne', ite_eq_right (by omega), ite_eq_left h]; simp

theorem rank_le {c : B → Bool} {Γ : Matrix B B ℝ} (h : Bip c Γ) {μ : B → ℝ} (hμ : Γ.charpoly = ∏ i, (X - C (μ i))) :
    nI c true ≤ (Finset.univ.filter fun i => μ i = 0).card + nI c false := by
  have n1 : (false : Bool) ≠ true := by decide
  set g := pm Γ X
  set e0 := E c false
  set e1 := E c true
  have h1 : e0 + e1 = 1 := E_sum c
  have h00 : e0 * e0 = e0 := E_mul c _
  have h11 : e1 * e1 = e1 := E_mul c _
  have h01 : e0 * e1 = 0 := E_mul' c n1
  have h10 : e1 * e0 = 0 := E_mul' c n1.symm
  have g0 : g * e0 = e1 * g := X_E h false
  have g1 : g * e1 = e0 * g := X_E h true
  have d1 : (1 + e1 * g).det = 1 := by
    have : e1 * g = (e1 * g) * e0 := by rw [mul_assoc, g0, ← mul_assoc, h11]
    rw [this, Matrix.det_one_add_mul_comm, ← mul_assoc, h01, zero_mul, add_zero, Matrix.det_one]
  have hid : ((X : ℝ[X]) • (1 : Matrix B B ℝ[X]) - g) * (((X : ℝ[X]) • e0 + (1 : ℝ[X]) • e1) * (1 + e1 * g)) = ((1 : ℝ[X]) • e0 + (X : ℝ[X]) • e1) * (e0 * ((X * X : ℝ[X]) • 1 - g * g) + e1 - e0 * g) := by
    have k00 : ∀ t, e0 * (e0 * t) = e0 * t := fun t => by rw [← mul_assoc, h00]
    have k11 : ∀ t, e1 * (e1 * t) = e1 * t := fun t => by rw [← mul_assoc, h11]
    have k01 : ∀ t, e0 * (e1 * t) = 0 := fun t => by rw [← mul_assoc, h01, zero_mul]
    have k10 : ∀ t, e1 * (e0 * t) = 0 := fun t => by rw [← mul_assoc, h10, zero_mul]
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, asc g0, asc g1,
          g0, g1, h00, h11, h01, h10, k00, k11, k01, k10, smul_sub, smul_zero, smul_add, mul_one, one_mul, mul_zero, sub_zero, add_zero, zero_add]
    module
  have hcp : ((X : ℝ[X]) • (1 : Matrix B B ℝ[X]) - g).det = Γ.charpoly := by
    unfold Matrix.charpoly Matrix.charmatrix
    congr 1
    ext1 i j
    rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply]
    have : g i j = C (Γ i j) := by change C ((aeval Γ X) i j) = _; rw [aeval_X]
    rw [this]; split_ifs <;> simp
  have hd := congrArg Matrix.det hid
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, d1, mul_one, det_two, det_two, one_pow, mul_one, one_pow, one_mul, hcp, hμ] at hd
  have hsplit : ∏ i, (X - C (μ i)) = X ^ (Finset.univ.filter fun i => μ i = 0).card * ∏ i ∈ Finset.univ.filter (fun i => ¬ μ i = 0), (X - C (μ i)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => μ i = 0)]
    congr 1
    rw [Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2, C_0, sub_zero], Finset.prod_const]
  have hdvd : (X : ℝ[X]) ^ nI c true ∣ X ^ ((Finset.univ.filter fun i => μ i = 0).card + nI c false) * ∏ i ∈ Finset.univ.filter (fun i => ¬ μ i = 0), (X - C (μ i)) := by
    refine Dvd.intro _ (hd.symm.trans ?_)
    rw [hsplit, pow_add]; unfold nI; ring
  have hR : ¬ (X : ℝ[X]) ∣ ∏ i ∈ Finset.univ.filter (fun i => ¬ μ i = 0), (X - C (μ i)) := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_prod, Finset.prod_eq_zero_iff]
    rintro ⟨i, hi, h0⟩
    exact (Finset.mem_filter.1 hi).2 (by simpa using h0)
  exact (pow_dvd_pow_iff X_ne_zero not_isUnit_X).1 (prime_X.pow_dvd_of_dvd_mul_right _ hR hdvd)

theorem card_I (c : B → Bool) : nI c false + nI c true = Fintype.card B := by
  unfold nI
  rw [← Finset.card_univ, ← Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i => c i = false]
  congr 2; ext i; simp

include he in
theorem card_exps : Fintype.card B = zz χ e + 2 * (Finset.univ.filter fun i => 2 * e i < χ.order).card := by
  have h1 : (Finset.univ.filter fun i => χ.order < 2 * e i).card = (Finset.univ.filter fun i => 2 * e i < χ.order).card := by
    have := congrArg (fun s => (s.filter fun k => χ.order < 2 * k).card) (exps_symm cs χ he)
    simp only [Multiset.filter_map, Multiset.card_map] at this
    refine Eq.trans this.symm ?_
    change Multiset.card _ = Multiset.card _
    congr 1
    refine Multiset.filter_congr fun i _ => ?_
    have := he.1 i
    simp only [Function.comp]; omega
  have h2 : zz χ e + (Finset.univ.filter fun i => 2 * e i < χ.order).card + (Finset.univ.filter fun i => χ.order < 2 * e i).card = Fintype.card B := by
    unfold zz
    simp only [Finset.card_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => ?_, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    rcases lt_trichotomy (2 * e i) χ.order with h | h | h
    · rw [ite_eq_right h.ne, ite_eq_left h, ite_eq_right (by omega)]; rfl
    · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
    · rw [ite_eq_right h.ne', ite_eq_right (by omega), ite_eq_left h]; rfl
  omega

include hM he in
/-- the two numbers `a`, `b` of the kernels -/
theorem exps_ab (r : ℤ) : ∃ a b : ℕ, a + b = zz χ e ∧ a + nI (cr χ r) true = b + nI (cr χ r) false := by
  have hh := ord_pos cs χ
  have hh' : (0 : ℝ) < χ.order := by exact_mod_cast hh
  have hz : (Finset.univ.filter fun i => 2 * Real.cos (Real.pi * e i / χ.order) = 0) = Finset.univ.filter fun i => 2 * e i = χ.order := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      have h0 : Real.cos (Real.pi * e i / χ.order) = 0 := by linarith
      have h1 : (1 : ℝ) ≤ e i := by exact_mod_cast (he.1 i).1
      have h2 : (e i : ℝ) < χ.order := by exact_mod_cast (he.1 i).2
      have h3 : Real.pi * e i / χ.order = Real.pi / 2 := by
        refine Real.injOn_cos ⟨by have := Real.pi_pos; positivity, ?_⟩ ⟨by have := Real.pi_pos; positivity, by have := Real.pi_pos; linarith⟩ (h0.trans Real.cos_pi_div_two.symm)
        rw [div_le_iff₀ hh']; exact (mul_lt_mul_of_pos_left h2 Real.pi_pos).le
      have h4 : (2 : ℝ) * e i = χ.order := by
        have := Real.pi_pos
        field_simp at h3; linarith
      exact_mod_cast h4
    · intro h
      have h4 : (2 : ℝ) * e i = χ.order := by exact_mod_cast h
      have h1 : (1 : ℝ) ≤ e i := by exact_mod_cast (he.1 i).1
      rw [show Real.pi * e i / χ.order = Real.pi / 2 by rw [← h4]; field_simp, Real.cos_pi_div_two, mul_zero]
  have hb := gam_bip cs χ r
  have r1 := rank_le hb (cp_G cs χ hM he)
  have r2 := rank_le (c := fun i => !cr χ r i) (fun i j h h' => hb i j h (Bool.not_inj h')) (cp_G cs χ hM he)
  have s1 : nI (fun i => !cr χ r i) true = nI (cr χ r) false := by unfold nI; refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_); beta_reduce; cases cr χ r i <;> decide
  have s2 : nI (fun i => !cr χ r i) false = nI (cr χ r) true := by unfold nI; refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_); beta_reduce; cases cr χ r i <;> decide
  rw [s1, s2] at r2
  rw [hz] at r1 r2
  have c1 := card_I (cr χ r)
  have c2 := card_exps cs χ he
  change nI (cr χ r) true ≤ zz χ e + _ at r1
  change nI (cr χ r) false ≤ zz χ e + _ at r2
  refine ⟨(zz χ e + nI (cr χ r) false - nI (cr χ r) true) / 2, (zz χ e + nI (cr χ r) true - nI (cr χ r) false) / 2, ?_, ?_⟩ <;> omega

include hM he in

theorem c1_even (r : ℤ) {T : ℕ} (hT : T ≤ χ.order) (hev : Even T) {a a' : B → B →₀ ℝ} (ha : Labels χ a fun i => (sl χ r i, i)) (ha' : Labels χ a' fun i => (sl χ (r + T) i, i)) :
    MoPoly χ a a' (∏ i, (Chebyshev.S ℝ (T : ℤ) - C (uu χ T (e i)))) := by
  obtain ⟨-, -, P, hm, hP, d, hd, h⟩ := slices cs χ hM r hT ha ha'
  have h1 := det_even (gam_bip cs χ r) hev
  rw [h, det_pm gam_herm (cp_G cs χ hM he)] at h1
  simp only [S_uu cs χ he] at h1
  by_cases hT0 : T = 0
  · subst hT0
    have : P = 1 := by
      have e1 : ∏ i, (Chebyshev.S ℝ ((0 : ℕ) : ℤ) - C (uu χ 0 (e i))) = 1 := by simp [uu]
      rw [e1] at h1
      exact sq_cancel hm monic_one h1
    rw [this] at hP
    simpa [uu] using hP
  · have hmon : (∏ i, (Chebyshev.S ℝ (T : ℤ) - C (uu χ T (e i)))).Monic := monic_prod_of_monic _ _ fun i _ => by
      refine (S_monic T).1.sub_of_left ?_
      refine lt_of_le_of_lt degree_C_le ?_
      rw [← natDegree_pos_iff_degree_pos, (S_monic T).2]; omega
    rw [← sq_cancel hm hmon h1]; exact hP

include hM he in

theorem c1_odd (r : ℤ) {T : ℕ} (hT : T ≤ χ.order) (hodd : Odd T) {a a' : B → B →₀ ℝ} (ha : Labels χ a fun i => (sl χ r i, i)) (ha' : Labels χ a' fun i => (sl χ (r + T) i, i))
    {k l : ℕ} (hk : k + l = zz χ e) (hl : k + nI (cr χ r) true = l + nI (cr χ r) false) :
    MoPoly χ a a' (Chebyshev.S ℝ ((T : ℤ) + 1) ^ k * Chebyshev.S ℝ ((T : ℤ) - 1) ^ l * ∏ i ∈ Finset.univ.filter (fun i => 2 * e i < χ.order), (Chebyshev.S ℝ (T : ℤ) ^ 2 - C (uu χ T (e i) ^ 2))) := by
  obtain ⟨-, -, P, hm, hP, d, hd, h⟩ := slices cs χ hM r hT ha ha'
  have hT1 := hodd.pos
  have h1 := det_odd (gam_bip cs χ r) hodd
  rw [h, det_pm gam_herm (cp_G cs χ hM he)] at h1
  simp only [eval_pow, S_uu cs χ he] at h1
  rw [tri cs χ (fun k => Chebyshev.S ℝ (T : ℤ) ^ 2 - C (uu χ T k ^ 2)) (fun i => by simp only [uu_symm cs χ he]) he] at h1
  have hmid : ∏ i ∈ Finset.univ.filter (fun i => 2 * e i = χ.order), (Chebyshev.S ℝ (T : ℤ) ^ 2 - C (uu χ T (e i) ^ 2)) = (Chebyshev.S ℝ ((T : ℤ) + 1) * Chebyshev.S ℝ ((T : ℤ) - 1)) ^ zz χ e := by
    rw [Finset.prod_congr rfl fun i hi => by rw [uu_mid cs χ hodd (Finset.mem_filter.1 hi).2, C_1, pow_two, ← S_quad], Finset.prod_const]; rfl
  rw [hmid] at h1
  have e1 : ((T : ℤ) - 1) = ((T - 1 : ℕ) : ℤ) := by push_cast [hT1]; ring
  have e2 : ((T : ℤ) + 1) = ((T + 1 : ℕ) : ℤ) := by push_cast; ring
  have m1 : (Chebyshev.S ℝ ((T : ℤ) - 1)).Monic := by rw [e1]; exact (S_monic _).1
  have m2 : (Chebyshev.S ℝ ((T : ℤ) + 1)).Monic := by rw [e2]; exact (S_monic _).1
  set Q := ∏ i ∈ Finset.univ.filter (fun i => 2 * e i < χ.order), (Chebyshev.S ℝ (T : ℤ) ^ 2 - C (uu χ T (e i) ^ 2)) with hQ
  have mQ : Q.Monic := monic_prod_of_monic _ _ fun i _ => by
    refine ((S_monic T).1.pow 2).sub_of_left ?_
    refine lt_of_le_of_lt degree_C_le ?_
    rw [← natDegree_pos_iff_degree_pos, (S_monic T).1.natDegree_pow, (S_monic T).2]; omega
  have hmon : (Chebyshev.S ℝ ((T : ℤ) + 1) ^ k * Chebyshev.S ℝ ((T : ℤ) - 1) ^ l * Q).Monic := ((m2.pow _).mul (m1.pow _)).mul mQ
  have h2 : (C d * P) ^ 2 = (Chebyshev.S ℝ ((T : ℤ) + 1) ^ k * Chebyshev.S ℝ ((T : ℤ) - 1) ^ l * Q) ^ 2 := by
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (nI (cr χ r) false) m1.ne_zero) (pow_ne_zero (nI (cr χ r) true) m2.ne_zero)) ?_
    refine Eq.trans h1 ?_
    have x1 : nI (cr χ r) false + zz χ e = nI (cr χ r) true + 2 * k := by omega
    have x2 : nI (cr χ r) true + zz χ e = nI (cr χ r) false + 2 * l := by omega
    change Chebyshev.S ℝ ((T : ℤ) + 1) ^ nI (cr χ r) false * Chebyshev.S ℝ ((T : ℤ) - 1) ^ nI (cr χ r) true * ((Chebyshev.S ℝ ((T : ℤ) + 1) * Chebyshev.S ℝ ((T : ℤ) - 1)) ^ zz χ e * Q ^ 2) = _
    calc _ = Chebyshev.S ℝ ((T : ℤ) + 1) ^ (nI (cr χ r) false + zz χ e) * Chebyshev.S ℝ ((T : ℤ) - 1) ^ (nI (cr χ r) true + zz χ e) * Q ^ 2 := by rw [pow_add, pow_add, mul_pow]; ring
      _ = _ := by rw [x1, x2, pow_add, pow_add, pow_mul, pow_mul]; ring
  rw [← sq_cancel hm hmon h2]; exact hP
end Pr
end PartX
end MOPOLY

/-! ### part D -/
namespace MOPOLY
section PartD
open F1 F16 F74 FANCHAR Polynomial
open HXT41 (levIdx)
open FANPLACE (Pl dd ll ip Gm)
open FANPERRON (Gam)

section Alg
variable {B : Type} [Fintype B] [DecidableEq B] {R : Type*} [CommRing R]

/-- a unipotent matrix -/
theorem det_uni {N : Matrix B B R} {t : B → ℤ} (h : ∀ i j, N i j ≠ 0 → t j < t i) : (1 + N).det = 1 := by
  have hb : Matrix.BlockTriangular (1 + N).transpose t := by
    intro i j hij
    rw [Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply_ne (by rintro rfl; exact lt_irrefl _ hij), zero_add]
    by_contra h0
    exact lt_asymm hij (h _ _ h0)
  rw [← Matrix.det_transpose, hb.det]
  refine Finset.prod_eq_one fun a _ => ?_
  have : (1 + N).transpose.toSquareBlock t a = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    rw [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.transpose_apply, Matrix.add_apply]
    have hz : N j i = 0 := by
      by_contra h0; have := h _ _ h0; rw [hi, hj] at this; exact lt_irrefl _ this
    simp only [hz, add_zero, Matrix.one_apply, Subtype.mk.injEq, eq_comm]
  rw [this, Matrix.det_one]

/-- the matrix algebra of the recursion at one number `z` -/
theorem rec_step {A : Type*} [Ring A] [Algebra ℝ A] {z w : ℝ} (hzw : z * w = 1) {G S qi a b R : A} (hR : R = -((z ^ 2) • (1 : A) - z • G + S) * qi) :
    R * (z • a - b) = z • (-((((z + w) ^ 2 - 1) • (1 : A) - (z + w) • G + S) * qi * a) + ((z + w) • (1 : A) - G) * qi * b) -
      (-(((z + w) • (1 : A) - G) * qi * a) + (1 - S) * qi * b) := by
  have h1 : z * ((z + w) ^ 2 - 1) = z ^ 3 + (z + w) := by linear_combination (2 * z + w) * hzw
  have h2 : z * (z + w) = z ^ 2 + 1 := by linear_combination hzw
  subst hR
  simp only [neg_mul, add_mul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, smul_sub, smul_add, smul_neg, smul_smul, h1, h2]
  module
end Alg

section Acy
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)
variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
variable {st : B → B} (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i))

theorem na_lt {t : B → ℤ} (i j : B) (h : Na M t i j ≠ 0) : t i = t j + 1 := by
  unfold Na at h; rw [Matrix.of_apply] at h; by_contra h0; exact h (ite_eq_right h0)

theorem na_add {t : B → ℤ} (ht : IsAcy χ t) : Na M t + (Na M t).transpose = Gam M := by
  ext i j
  unfold Na
  rw [Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply]
  by_cases h : Gam M i j = 0
  · rw [show Gam M j i = 0 by rw [← h]; exact gm_symm j i, h]; simp
  · have hs : Gam M j i = Gam M i j := gm_symm j i
    rcases ht.2 i j (gm_adj h) with h1 | h1
    · rw [ite_eq_right (by omega), ite_eq_left h1, zero_add]
    · rw [ite_eq_left h1, ite_eq_right (by omega), add_zero, hs]

theorem det_1N (t : B → ℤ) : (1 - Na M t).det = 1 := by
  rw [sub_eq_add_neg]; exact det_uni (t := t) fun i j h => by have := na_lt (M := M) (t := t) i j (fun h0 => h (by rw [Matrix.neg_apply, h0, neg_zero])); omega

theorem det_1NT (t : B → ℤ) : (1 - (Na M t).transpose).det = 1 := by
  rw [← Matrix.det_transpose, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_transpose, det_1N]

theorem det_qa (t : B → ℤ) : (qa M t).det = 1 := by
  unfold qa
  rw [sub_add, sub_eq_add_neg]
  refine det_uni (t := fun i => -t i) fun i j h => ?_
  rw [Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply] at h
  by_cases h1 : (cm (Na M t).transpose : Matrix B B ℝ[X]) i j = 0
  · rw [h1, smul_zero, zero_sub, neg_neg, Matrix.mul_apply] at h
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have k1 := na_lt (M := M) (t := t) k i fun h0 => left_ne_zero_of_mul hk (by unfold cm; rw [Matrix.map_apply, Matrix.transpose_apply, h0, C_0])
    have k2 := na_lt (M := M) (t := t) j k fun h0 => right_ne_zero_of_mul hk (by unfold cm; rw [Matrix.map_apply, Matrix.transpose_apply, h0, C_0])
    omega
  · have := na_lt (M := M) (t := t) j i fun h0 => h1 (by unfold cm; rw [Matrix.map_apply, Matrix.transpose_apply, h0, C_0])
    omega

/-- the matrix of a translate in the roots of the acyclic set -/
theorem acy_exp {t : B → ℤ} (ht : IsAcy χ t) : ∀ (k : ℕ) (j : B), dd χ (t j + 2 * k, j) = ∑ i, (Ma M t ^ k) i j • dd χ (t i, i) := by
  have hu : (1 - (Na M t).transpose).det ≠ 0 := by rw [det_1NT]; exact one_ne_zero
  have hinv : (1 - (Na M t).transpose)⁻¹ * (1 - (Na M t).transpose) = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hu)
  have hM' : Ma M t * (1 - (Na M t).transpose) = -(1 - Na M t) := by unfold Ma; rw [neg_mul, mul_assoc, hinv, mul_one]
  -- the mesh relation of the rows
  have mesh1 : ∀ (k : ℕ) (j : B), dd χ (t j + 2 * (k + 1 : ℕ), j) - ∑ l, (Na M t) j l • dd χ (t l + 2 * (k + 1 : ℕ), l) = -(dd χ (t j + 2 * k, j) - ∑ l, (Na M t) l j • dd χ (t l + 2 * k, l)) := by
    intro k j
    have hp : Pl χ (t j + 2 * (k : ℤ), j) := pl_of_par cs χ (ht.1 j) (by omega)
    have h := FANPLACE.n5 cs χ (x := (t j + 2 * (k : ℤ), j)) hp
    simp only at h
    have hs : ∑ l, Gm M j l • dd χ (t j + 2 * (k : ℤ) + 1, l) = ∑ l, (Na M t) j l • dd χ (t l + 2 * (k + 1 : ℕ), l) + ∑ l, (Na M t) l j • dd χ (t l + 2 * k, l) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases h0 : Gam M j l = 0
      · have h1 : Gam M l j = 0 := by rw [← h0]; exact gm_symm l j
        have h2 : Gm M j l = 0 := h0
        unfold Na; rw [Matrix.of_apply, Matrix.of_apply, h0, h1, h2]; simp
      · have h1 : Gam M l j = Gm M j l := gm_symm l j
        have h2 : Gam M j l = Gm M j l := rfl
        unfold Na; rw [Matrix.of_apply, Matrix.of_apply, h1, h2]
        rcases ht.2 j l (gm_adj h0) with h3 | h3
        · rw [ite_eq_right (by omega), ite_eq_left h3, zero_smul, zero_add]; congr 3; rw [h3]; ring
        · rw [ite_eq_left h3, ite_eq_right (by omega), zero_smul, add_zero]; congr 3; rw [h3]; push_cast; ring
    rw [hs] at h
    rw [show t j + 2 * ((k + 1 : ℕ) : ℤ) = t j + 2 * k + 2 by push_cast; ring] at *
    have := eq_sub_of_add_eq h
    rw [this]; abel
  -- the column form
  have col : ∀ (k : ℕ) (Z : Matrix B B ℝ), (∀ j, dd χ (t j + 2 * k, j) - ∑ l, (Na M t) j l • dd χ (t l + 2 * k, l) = ∑ i, Z i j • dd χ (t i, i)) →
      ∀ j, dd χ (t j + 2 * k, j) = ∑ i, (Z * (1 - (Na M t).transpose)⁻¹) i j • dd χ (t i, i) := by
    intro k Z hZ j
    have h1 : ∑ l, (1 - (Na M t).transpose)⁻¹ l j • (dd χ (t l + 2 * k, l) - ∑ l', (Na M t) l l' • dd χ (t l' + 2 * k, l')) = dd χ (t j + 2 * k, j) := by
      have h2 : ∀ l, dd χ (t l + 2 * (k : ℤ), l) - ∑ l', (Na M t) l l' • dd χ (t l' + 2 * k, l') = ∑ l', (1 - (Na M t).transpose) l' l • dd χ (t l' + 2 * k, l') := fun l => by
        simp only [Matrix.sub_apply, Matrix.transpose_apply, sub_smul, Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_eq_single l]
        · rw [Matrix.one_apply_eq, one_smul]
        · intro b _ hb; rw [Matrix.one_apply_ne hb, zero_smul]
        · intro h; exact absurd (Finset.mem_univ l) h
      simp only [h2, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have h3 : ∀ l', ∑ l, ((1 - (Na M t).transpose)⁻¹ l j * (1 - (Na M t).transpose) l' l) • dd χ (t l' + 2 * (k : ℤ), l') = (1 : Matrix B B ℝ) l' j • dd χ (t l' + 2 * k, l') := fun l' => by
        have h4 := congrFun (congrFun (Matrix.mul_nonsing_inv (1 - (Na M t).transpose) (isUnit_iff_ne_zero.2 hu)) l') j
        rw [Matrix.mul_apply] at h4
        rw [← Finset.sum_smul, ← h4]
        congr 1; exact Finset.sum_congr rfl fun l _ => mul_comm _ _
      rw [Finset.sum_congr rfl fun l' _ => h3 l', Finset.sum_eq_single j]
      · rw [Matrix.one_apply_eq, one_smul]
      · intro b _ hb; rw [Matrix.one_apply_ne hb, zero_smul]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [← h1]
    simp only [hZ, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_smul, Matrix.mul_apply]
    congr 1; exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  intro k
  induction k with
  | zero =>
    intro j
    rw [pow_zero, Finset.sum_eq_single j]
    · rw [Matrix.one_apply_eq, one_smul]; simp
    · intro b _ hb; rw [Matrix.one_apply_ne hb, zero_smul]
    · intro h; exact absurd (Finset.mem_univ j) h
  | succ k ih =>
    intro j
    have h1 := col (k + 1) (-(Ma M t ^ k * (1 - Na M t))) (fun j => by
      rw [mesh1 k j, ih j]
      simp only [ih, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_smul, ← sub_smul, ← neg_smul, Matrix.neg_apply, mul_sub, mul_one, Matrix.sub_apply, Matrix.mul_apply]
      congr 3; exact Finset.sum_congr rfl fun l _ => mul_comm _ _) j
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    rw [pow_succ]
    unfold Ma; rw [mul_neg, ← mul_assoc, neg_mul]

/-- the entries of `A_k` -/
theorem A_entry {t : B → ℤ} (ht : IsAcy χ t) (k : ℕ) (i j : B) : (ABa M t k).1 i j = Chebyshev.S ℝ (t j + 2 * k - t i) * C ((Ma M t ^ k) i j) := by
  set N := Na M t with hN
  have hq : qa M t * (qa M t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (by rw [det_qa]; exact isUnit_one)
  have key : ∀ θ : ℝ, 0 < θ → ((ABa M t k).1 i j).eval (2 * Real.cosh θ) = (Chebyshev.S ℝ (t j + 2 * k - t i) * C ((Ma M t ^ k) i j)).eval (2 * Real.cosh θ) := by
    intro θ hθ
    set m := 2 * Real.cosh θ with hm
    set ev : Matrix B B ℝ[X] →+* Matrix B B ℝ := (Polynomial.evalRingHom m).mapMatrix with hev
    set qi := ev (qa M t)⁻¹ with hqi
    have evs : ∀ (p : ℝ[X]) (A : Matrix B B ℝ[X]), ev (p • A) = p.eval m • ev A := fun p A => by ext i j; simp [hev]
    have evc : ∀ A : Matrix B B ℝ, ev (cm A) = A := fun A => by ext i j; simp [hev, cm]
    -- for both numbers z = exp(θ), exp(-θ)
    have main : ∀ z w : ℝ, z ≠ 0 → z * w = 1 → z + w = m → ∀ k : ℕ, z • ev (ABa M t k).1 - ev (ABa M t k).2 = z • (Matrix.of fun i j => z ^ (t j + 2 * (k : ℤ) - t i) * (Ma M t ^ k) i j : Matrix B B ℝ) := by
      intro z w hz hzw hzm
      let Y : Matrix B B ℝ := Matrix.diagonal fun i => z ^ t i
      let Y' : Matrix B B ℝ := Matrix.diagonal fun i => z ^ (-t i)
      have eY : Y = Matrix.diagonal fun i => z ^ t i := rfl
      have eY' : Y' = Matrix.diagonal fun i => z ^ (-t i) := rfl
      have hYY : Y * Y' = 1 := by
        change Matrix.diagonal _ * Matrix.diagonal _ = _
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; rw [← zpow_add₀ hz, add_neg_cancel, zpow_zero]
      have hYN : Y' * N * Y = w • N := by
        ext a b
        rw [eY, eY', Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
        by_cases h : N a b = 0
        · rw [h]; ring
        · have h1 := na_lt (M := M) (t := t) a b h
          have h2 : z ^ (-t a) * z ^ t b = w := by
            rw [← zpow_add₀ hz, h1, show -(t b + 1) + t b = -1 by ring, zpow_neg_one]; exact inv_eq_of_mul_eq_one_right hzw
          linear_combination N a b * h2
      have hYNT : Y' * N.transpose * Y = z • N.transpose := by
        ext a b
        rw [eY, eY', Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply]
        by_cases h : N b a = 0
        · rw [h]; ring
        · have h1 := na_lt (M := M) (t := t) b a h
          have h2 : z ^ (-t a) * z ^ t b = z := by
            rw [← zpow_add₀ hz, h1, show -t a + (t a + 1) = 1 by ring, zpow_one]
          linear_combination N b a * h2
      have hY'Y : Y' * Y = 1 := mul_eq_one_comm.1 hYY
      set Rz : Matrix B B ℝ := (z ^ 2) • (Y' * Ma M t * Y) with hRz
      have hpow : ∀ k : ℕ, Rz ^ k = Matrix.of fun i j => z ^ (t j + 2 * (k : ℤ) - t i) * (Ma M t ^ k) i j := by
        intro k
        have h1 : Rz ^ k = (z ^ (2 * k)) • (Y' * Ma M t ^ k * Y) := by
          induction k with
          | zero => simp [hY'Y]
          | succ k ih =>
            rw [pow_succ, ih, hRz, smul_mul_smul_comm, ← pow_add, show 2 * k + 2 = 2 * (k + 1) by ring, pow_succ (Ma M t)]
            congr 1
            calc _ = Y' * Ma M t ^ k * (Y * Y') * Ma M t * Y := by simp only [mul_assoc]
              _ = _ := by rw [hYY, mul_one, mul_assoc Y']
        rw [h1]; ext a b
        rw [eY, eY', Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, smul_eq_mul, show t b + 2 * (k : ℤ) - t a = ((2 * k : ℕ) : ℤ) + (-t a + t b) by push_cast; ring,
          zpow_add₀ hz, zpow_add₀ hz, zpow_natCast]; ring
      have hqe : ev (qa M t) = (1 - w • N.transpose) * (1 - z • N.transpose) := by
        unfold qa
        rw [map_add, map_sub, map_one, evs, map_mul, evc, eval_X, ← hzm]
        have : w * z = 1 := by rw [mul_comm]; exact hzw
        rw [← hN]
        simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_smul_comm, this, one_smul, add_smul]; abel
      have hR : Rz = -((z ^ 2) • (1 : Matrix B B ℝ) - z • Gam M + N * N.transpose) * qi := by
        have h1 : Rz * (1 - z • N.transpose) = -(z ^ 2) • (1 - w • N) := by
          have hinv : (1 - N.transpose)⁻¹ * (1 - N.transpose) = 1 := Matrix.nonsing_inv_mul _ (by rw [hN, det_1NT]; exact isUnit_one)
          have h2 : (1 - z • N.transpose) = Y' * (1 - N.transpose) * Y := by rw [mul_sub, sub_mul, mul_one, hY'Y, hYNT]
          have h3 : (1 - w • N) = Y' * (1 - N) * Y := by rw [mul_sub, sub_mul, mul_one, hY'Y, hYN]
          rw [h2, h3, hRz, smul_mul_assoc]
          have h4 : Y' * Ma M t * Y * (Y' * (1 - N.transpose) * Y) = -(Y' * (1 - N) * Y) := by
            calc _ = Y' * (Ma M t * (Y * Y') * (1 - N.transpose)) * Y := by simp only [mul_assoc]
              _ = _ := by rw [hYY, mul_one]; unfold Ma; rw [neg_mul, mul_assoc (1 - Na M t), hinv, mul_one, mul_neg, neg_mul]
          rw [h4, smul_neg, neg_smul]
        have h5 : Rz * ev (qa M t) = -((z ^ 2) • (1 : Matrix B B ℝ) - z • Gam M + N * N.transpose) := by
          have hcomm : (1 - w • N.transpose) * (1 - z • N.transpose) = (1 - z • N.transpose) * (1 - w • N.transpose) := by
            simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_smul_comm, mul_comm w z]; abel
          rw [neg_smul] at h1
          rw [hqe, hcomm, ← mul_assoc, h1, ← na_add cs χ ht, ← hN, neg_mul, smul_mul_assoc]
          congr 1
          have e1 : z ^ 2 * w = z := by linear_combination z * hzw
          have e2 : z ^ 2 * (w * w) = 1 := by linear_combination (z * w + 1) * hzw
          simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_smul_comm, neg_smul, smul_sub, smul_add, smul_smul, e1, e2, one_smul]
          abel
        have h6 : ev (qa M t) * qi = 1 := by rw [hqi, ← map_mul, hq, map_one]
        rw [← h5, mul_assoc, h6, mul_one]
      intro k
      rw [← hpow]
      induction k with
      | zero => simp [ABa]
      | succ k ih =>
        have h1 := rec_step (z := z) (w := w) hzw (G := Gam M) (S := N * N.transpose) (qi := qi) (a := ev (ABa M t k).1) (b := ev (ABa M t k).2) hR
        rw [ih] at h1
        rw [pow_succ', ← mul_smul_comm, h1, hzm]
        congr 2
        · simp only [ABa, map_add, map_neg, map_mul, Pa, map_sub, evs, evc, map_one, eval_sub, eval_pow, eval_X, eval_one, hqi]
          rfl
        · simp only [ABa, map_add, map_neg, map_mul, map_sub, evs, evc, map_one, eval_X, hqi]
          rfl
    have hz : Real.exp θ ≠ 0 := (Real.exp_pos θ).ne'
    have hsum : Real.exp θ + (Real.exp θ)⁻¹ = m := by rw [hm, Real.cosh_eq, Real.exp_neg]; ring
    have r1 := congrFun (congrFun (main (Real.exp θ) (Real.exp θ)⁻¹ hz (mul_inv_cancel₀ hz) hsum k) i) j
    have r2 := congrFun (congrFun (main (Real.exp θ)⁻¹ (Real.exp θ) (inv_ne_zero hz) (inv_mul_cancel₀ hz) (by rw [add_comm]; exact hsum) k) i) j
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, smul_eq_mul] at r1 r2
    have r3 := sinh_S θ (t j + 2 * k - t i + 1)
    rw [add_sub_cancel_right, neg_add, zpow_add₀ hz, zpow_add₀ hz, zpow_one, zpow_neg_one] at r3
    rw [inv_zpow'] at r2
    have hs : Real.exp θ - (Real.exp θ)⁻¹ = 2 * Real.sinh θ := by rw [Real.sinh_eq, Real.exp_neg]; ring
    have hs0 : 2 * Real.sinh θ ≠ 0 := by have := Real.sinh_pos_iff.2 hθ; positivity
    have r4 : ev (ABa M t k).1 i j = ((ABa M t k).1 i j).eval m := rfl
    rw [eval_mul, eval_C, ← r4]
    refine mul_right_cancel₀ hs0 ?_
    rw [mul_right_comm, r3, ← hs]
    linear_combination r1 - r2
  have hinf : ((fun θ : ℝ => 2 * Real.cosh θ) '' Set.Ioi 0).Infinite := (Set.Ioi_infinite (0 : ℝ)).image fun x hx y hy hxy =>
    Real.cosh_strictMonoOn.injOn (Set.mem_Ici.2 (le_of_lt hx)) (Set.mem_Ici.2 (le_of_lt hy)) (by simpa using hxy)
  refine Polynomial.eq_of_infinite_eval_eq _ _ (hinf.mono ?_)
  rintro _ ⟨θ, hθ, rfl⟩
  exact key θ hθ

include hM hω hst in
/-- each label has exactly one lift in the region of an acyclic set -/
theorem region_lift {t : B → ℤ} (ht : IsAcy χ t) {b : B →₀ ℝ} (hb : b ∈ aPos cs) :
    ∃! p : B × ℕ, At χ b (t p.1 + 2 * (p.2 : ℤ), p.1) ∧ t p.1 + 2 * (p.2 : ℤ) ≤ t (st p.1) + χ.order := by
  have hinv := FANPLACE.st_inv cs hst
  choose x hx tx dx using fun m => at_exists cs χ hM hb m
  have hsh : ∀ m, x (m + 1) = ((x m).1 + (χ.order + 2), st (x m).2) := by
    intro m
    have hp1 := FANPLACE.pl_2 cs χ (FANPLACE.pl_h cs χ hM hst (hx m))
    refine place_ext cs χ ?_ ?_
    · rw [tx, tx]; unfold time; ring
    · have e1 : ((x m).1 + ((χ.order : ℤ) + 2), st (x m).2) = ((x m).1 + (χ.order : ℤ) + 2, st (x m).2) := by rw [add_assoc]
      have e2 := FANPLACE.dd_2 cs χ ((x m).1 + (χ.order : ℤ), st (x m).2)
      simp only at e2
      rw [e1, e2, FANPLACE.dd_h cs χ hM hst, dx, dx, map_neg, FANPLACE.gam_c0, ← map_neg]
      congr 1
      rw [show m + 1 = 1 + m by ring, FANTWO.lft_add cs χ]
      conv_lhs => rw [show ∀ v, lft χ 1 v = (-1 : ℝ) ^ (1 : ℤ) • F16.CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ (1 : ℤ)) v from fun v => rfl]
      rw [zpow_one, zpow_one, neg_one_smul]
  have hbd := acy_bound cs χ hM hω ht
  obtain ⟨i0⟩ := hM.1
  have hL : (0 : ℤ) < (χ.order : ℤ) + 2 := by positivity
  obtain ⟨m, hm, hmin⟩ := Int.exists_least_of_bdd (P := fun m => t (x m).2 ≤ (x m).1)
    ⟨-(|t i0| + χ.order + levIdx χ b + 2), fun m hm => by
      by_contra hc
      have h1 := hbd i0 (x m).2
      have h2 := tx m
      have h3 := neg_abs_le (t i0)
      unfold time at h2
      have h4 : (0 : ℤ) ≤ levIdx χ b := by positivity
      have h5 : (0 : ℤ) ≤ |t i0| := abs_nonneg _
      have h6 : m * ((χ.order : ℤ) + 2) ≤ m * 1 := mul_le_mul_of_nonpos_left (by omega) (by omega)
      omega⟩
    ⟨|t i0| + χ.order + 2, by
      have h1 := hbd (x (|t i0| + χ.order + 2)).2 i0
      have h2 := tx (|t i0| + χ.order + 2)
      have h3 := le_abs_self (t i0)
      unfold time at h2
      have h4 : (0 : ℤ) ≤ levIdx χ b := by positivity
      have h5 : (0 : ℤ) ≤ |t i0| := abs_nonneg _
      have h6 : (|t i0| + χ.order + 2) * 1 ≤ (|t i0| + χ.order + 2) * ((χ.order : ℤ) + 2) := mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega⟩
  have hpar := pl_par cs χ (hx m) (ht.1 (x m).2)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hm)
  have hn2 : (n : ℤ) % 2 = 0 := by rw [← hn]; exact hpar
  have hk : t (x m).2 + 2 * ((n / 2 : ℕ) : ℤ) = (x m).1 := by omega
  refine ⟨((x m).2, n / 2), ⟨?_, ?_⟩, ?_⟩
  · simp only; rw [hk]; exact ⟨hx m, m, tx m, dx m⟩
  · simp only; rw [hk]
    have h1 : ¬ t (x (m - 1)).2 ≤ (x (m - 1)).1 := fun h => by have := hmin _ h; omega
    have h2 := hsh (m - 1)
    rw [sub_add_cancel] at h2
    have h3 : (x m).1 = (x (m - 1)).1 + (χ.order + 2) := by rw [h2]
    have h4 : st (x m).2 = (x (m - 1)).2 := by rw [h2]; exact hinv _
    have hp := pl_par cs χ (FANPLACE.pl_h cs χ hM hst (ht.1 (st (x m).2))) (by rw [hinv]; exact hx m)
    rw [h4] at hp ⊢
    omega
  · rintro ⟨j, k⟩ ⟨⟨hp, m', h1, h2⟩, h3⟩
    simp only at h1 h2 h3
    have hx' : x m' = (t j + 2 * (k : ℤ), j) := place_ext cs χ (by rw [tx, h1]) (by rw [dx, h2])
    have hge : m ≤ m' := hmin m' (by rw [hx']; simp only; omega)
    have hle : m' ≤ m := by
      by_contra hc
      have h4 := hsh (m' - 1)
      rw [sub_add_cancel, hx'] at h4
      have h5 : t j + 2 * (k : ℤ) = (x (m' - 1)).1 + (χ.order + 2) := congrArg Prod.fst h4
      have h6 : j = st (x (m' - 1)).2 := congrArg Prod.snd h4
      have h7 : st j = (x (m' - 1)).2 := by rw [h6]; exact hinv _
      rw [h7] at h3
      -- from m to m' - 1 the place stays after the acyclic set
      have h8 : ∀ n : ℕ, t (x (m + n)).2 ≤ (x (m + n)).1 := by
        intro n
        induction n with
        | zero => simpa using hm
        | succ n ih =>
          have := hsh (m + n)
          rw [add_assoc] at this
          push_cast; rw [this]; simp only
          have := hbd (st (x (m + n)).2) (x (m + n)).2
          omega
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m' - 1 - m by omega)
      have := h8 n
      rw [← hn, show m + (m' - 1 - m) = m' - 1 by ring] at this
      omega
    have hmm : m' = m := le_antisymm hle hge
    rw [hmm] at hx'
    have e1 : (x m).1 = t j + 2 * (k : ℤ) := by rw [hx']
    have e2 : (x m).2 = j := by rw [hx']
    rw [e2, e1] at hk
    rw [e2]; congr 1; omega

include hM hω hst in

theorem c4 {t : B → ℤ} (ht : IsAcy χ t) {a a' : B → B →₀ ℝ} (ha : Labels χ a fun i => (t i, i)) (ha' : Lists χ a') {n : B → B} {k : B → ℕ}
    (hy : ∀ j, At χ (a' j) (t (n j) + 2 * (k j : ℤ), n j)) (hr : ∀ j, t (n j) + 2 * (k j : ℤ) ≤ t (st (n j)) + χ.order) :
    (Matrix.of fun i j => (Ma M t ^ k j) i (n j) : Matrix B B ℝ).det ≠ 0 ∧
      ∃ P : ℝ[X], P.Monic ∧ MoPoly χ a a' P ∧ (Matrix.of fun i j => (ABa M t (k j)).1 i (n j) : Matrix B B ℝ[X]).det = C (Matrix.of fun i j => (Ma M t ^ k j) i (n j) : Matrix B B ℝ).det * P := by
  obtain ⟨P, h1, h2, h3, h4⟩ := region cs χ hM hω hst ht ha ha' (y := fun j => (t (n j) + 2 * (k j : ℤ), n j)) hy (fun j => ⟨by simp only; omega, hr j⟩)
    (G := Matrix.of fun i j => (Ma M t ^ k j) i (n j)) (fun j => acy_exp cs χ ht (k j) (n j))
  refine ⟨h3, P, h1, h2, h4 ▸ ?_⟩
  congr 1; ext1 i j
  rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, A_entry cs χ ht]

theorem det_Ma (t : B → ℤ) : (Ma M t).det = (-1) ^ Fintype.card B := by
  unfold Ma
  rw [Matrix.det_neg, Matrix.det_mul, det_1N, Matrix.det_nonsing_inv, det_1NT, Ring.inverse_one, mul_one, mul_one]

include hM hω hst in
/-- the translates `γ^k C` of an acyclic cluster -/
theorem c4_pow {t : B → ℤ} (ht : IsAcy χ t) {a a' : B → B →₀ ℝ} (ha : Labels χ a fun i => (t i, i)) {k : ℕ} (ha' : Labels χ a' fun i => (t i + 2 * (k : ℤ), i))
    (hr : ∀ j, t j + 2 * (k : ℤ) ≤ t (st j) + χ.order) : MoPoly χ a a' (C ((-1) ^ (Fintype.card B * k)) * (ABa M t k).1.det) := by
  have hL : Lists χ a' := acy_lists cs χ hM hω (acy_shift cs χ ht k) ha'
  obtain ⟨-, P, h1, h2, h3⟩ := c4 cs χ hM hω hst ht ha hL (n := id) (k := fun _ => k) (fun j => (ha' j).2) hr
  have e1 : (Matrix.of fun i j => (ABa M t k).1 i (id j) : Matrix B B ℝ[X]) = (ABa M t k).1 := rfl
  have e2 : (Matrix.of fun i j => (Ma M t ^ k) i (id j) : Matrix B B ℝ) = Ma M t ^ k := rfl
  rw [e1, e2, Matrix.det_pow, det_Ma, ← pow_mul] at h3
  rw [h3, ← mul_assoc, ← C_mul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, C_1, one_mul]
  exact h2

include hM hω in
/-- `k = 1`: `det(m - Mo) = det(m² - 1 - mΓ + N N^T)` for `D = γ C` -/
theorem c4_one {t : B → ℤ} (ht : IsAcy χ t) {a a' : B → B →₀ ℝ} (ha : Labels χ a fun i => (t i, i)) (ha' : Labels χ a' fun i => (t i + 2, i)) :
    MoPoly χ a a' (Pa M t).det := by
  obtain ⟨st, hst⟩ := FANPLACE.ex_st cs
  have h := c4_pow cs χ hM hω hst ht ha (k := 1) (by simpa using ha') (fun j => by have := acy_bound cs χ hM hω ht j (st j); push_cast; omega)
  have e : C ((-1) ^ (Fintype.card B * 1)) * (ABa M t 1).1.det = (Pa M t).det := by
    have : (ABa M t 1).1 = -(Pa M t * (qa M t)⁻¹) := by simp [ABa]
    rw [this, Matrix.det_neg, Matrix.det_mul, Matrix.det_nonsing_inv, det_qa, Ring.inverse_one, mul_one, mul_one, ← mul_assoc]
    rw [map_pow, map_neg, C_1, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  rwa [e] at h
end Acy
end PartD
end MOPOLY

/-! ### part O -/
namespace MOPOLY
section PartO
open F1 F16 F74 FANCHAR Polynomial
open HXT41 (levIdx)
open FANPLACE (Pl dd ll ip Gm)
open FANPERRON (Gam)

section Orient
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

theorem adj_perm {s : B ≃ B} (hs : ∀ i j, M (s i) (s j) = M i j) {i j : B} (h : (coxeterGraph M).Adj i j) : (coxeterGraph M).Adj (s i) (s j) := by
  rw [coxeterGraph, SimpleGraph.fromRel_adj] at h ⊢
  exact ⟨fun e => h.1 (s.injective e), by rw [hs, hs]; exact h.2⟩

include hM in
/-- two acyclic sets with the same orientation, up to a diagram automorphism `s`, differ by a constant in time -/
theorem acy_delta {t t' : B → ℤ} (ht : IsAcy χ t) (ht' : IsAcy χ t') {s : B ≃ B} (hs : ∀ i j, M (s i) (s j) = M i j)
    (ho : ∀ i j, (coxeterGraph M).Adj i j → (t' (s j) = t' (s i) + 1 ↔ t j = t i + 1)) : ∃ δ : ℤ, ∀ i, t' (s i) = t i + δ := by
  obtain ⟨i0⟩ := hM.1
  refine ⟨t' (s i0) - t i0, fun i => ?_⟩
  obtain ⟨p⟩ := hM.2.preconnected i i0
  have key : ∀ {i j : B}, (coxeterGraph M).Walk i j → t' (s i) - t i = t' (s j) - t j := by
    intro i j p
    induction p with
    | nil => rfl
    | cons ha q ih =>
      rw [← ih]
      rcases ht.2 _ _ ha with h | h
      · have := (ho _ _ ha).2 h; omega
      · have := (ho _ _ ha.symm).2 h; omega
  have := key p
  omega

theorem na_perm {t t' : B → ℤ} {s : B ≃ B} (hs : ∀ i j, M (s i) (s j) = M i j) {δ : ℤ} (hδ : ∀ i, t' (s i) = t i + δ) : (Na M t').submatrix s s = Na M t := by
  ext i j
  rw [Matrix.submatrix_apply]
  unfold Na
  rw [Matrix.of_apply, Matrix.of_apply, hδ, hδ]
  have h1 : Gam M (s j) (s i) = Gam M j i := by
    rw [gam_eq, gam_eq]; unfold Gm ip
    rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, F16.Glue.geometricForm_simpleRoot_simpleRoot, hs]
    simp only [s.injective.eq_iff]
  rw [h1]
  by_cases h : t i = t j + 1
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem ma_perm {t t' : B → ℤ} {s : B ≃ B} (hs : ∀ i j, M (s i) (s j) = M i j) {δ : ℤ} (hδ : ∀ i, t' (s i) = t i + δ) (k : ℕ) : (Ma M t' ^ k).submatrix s s = Ma M t ^ k := by
  have h1 : (Ma M t').submatrix s s = Ma M t := by
    unfold Ma
    rw [← na_perm hs hδ]
    rw [Matrix.submatrix_neg]
    simp only [Pi.neg_apply]
    rw [← Matrix.submatrix_mul_equiv _ _ s s s, ← Matrix.inv_submatrix_equiv, Matrix.submatrix_sub, Matrix.submatrix_sub, Matrix.transpose_submatrix]
    simp only [Pi.sub_apply, Matrix.submatrix_one_equiv]
  induction k with
  | zero => rw [pow_zero, pow_zero, Matrix.submatrix_one_equiv]
  | succ k ih => rw [pow_succ, pow_succ, ← Matrix.submatrix_mul_equiv _ _ s s s, ih, h1]

include hM in
/-- the linear map that carries the roots at the places `(u, i)` to the roots at the places `(u + δ, s i)` -/
theorem carry {t t' : B → ℤ} (ht : IsAcy χ t) (ht' : IsAcy χ t') {s : B ≃ B} (hs : ∀ i j, M (s i) (s j) = M i j) {δ : ℤ} (hδ : ∀ i, t' (s i) = t i + δ) :
    ∃ L : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ), ∀ x : ℤ × B, Pl χ x → Pl χ (x.1 + δ, s x.2) ∧ L (dd χ x) = dd χ (x.1 + δ, s x.2) := by
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  -- the map from the base moved down by 2K
  have base : ∀ K : ℤ, ∃ L : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ), ∀ (k : ℕ) (j : B), L (dd χ (t j + 2 * K + 2 * k, j)) = dd χ (t' (s j) + 2 * K + 2 * k, s j) := by
    intro K
    have h1 := acy_shift cs χ ht K
    have h2 := acy_shift cs χ ht' K
    obtain ⟨b, hb⟩ := acy_basis cs χ hM hω h1
    refine ⟨b.constr ℝ fun i => dd χ (t' (s i) + 2 * K, s i), fun k j => ?_⟩
    have e1 := acy_exp cs χ h1 k j
    have e2 := acy_exp cs χ h2 k (s j)
    try simp only at e1 e2
    rw [e1, e2, map_sum]
    refine Eq.trans ?_ (Equiv.sum_comp s fun i => (Ma M (fun i => t' i + 2 * K) ^ k) i (s j) • dd χ (t' i + 2 * K, i))
    refine Finset.sum_congr rfl fun i _ => ?_
    have e3 := hb i
    try simp only at e3
    rw [map_smul, ← e3, Module.Basis.constr_basis]
    beta_reduce
    congr 1
    have := congrFun (congrFun (ma_perm (t := fun i => t i + 2 * K) (t' := fun i => t' i + 2 * K) hs (δ := δ) (fun i => by simp only [hδ]; ring) k) i) j
    rw [Matrix.submatrix_apply] at this
    exact this.symm
  obtain ⟨L, hL⟩ := base 0
  have hall : ∀ K : ℕ, ∀ (k : ℕ) (j : B), L (dd χ (t j + 2 * (-(K : ℤ)) + 2 * k, j)) = dd χ (t' (s j) + 2 * (-(K : ℤ)) + 2 * k, s j) := by
    intro K
    obtain ⟨L', hL'⟩ := base (-(K : ℤ))
    obtain ⟨b, hb⟩ := acy_basis cs χ hM hω ht
    have : L = L' := by
      refine b.ext fun i => ?_
      have e1 := hL 0 i
      have e2 := hL' K i
      rw [show t i + 2 * (-(K : ℤ)) + 2 * K = t i by ring, show t' (s i) + 2 * (-(K : ℤ)) + 2 * K = t' (s i) by ring] at e2
      simp only [mul_zero, add_zero, Nat.cast_zero] at e1
      rw [hb, e1, e2]
    rw [this]; exact hL'
  refine ⟨L, fun x hx => ?_⟩
  obtain ⟨u, j⟩ := x
  have hp := pl_par cs χ hx (ht.1 j)
  have hpl : Pl χ (u + δ, s j) := pl_of_par cs χ (ht'.1 (s j)) (by rw [hδ]; omega)
  refine ⟨hpl, ?_⟩
  simp only
  obtain ⟨K, k, hk⟩ : ∃ K k : ℕ, u = t j + 2 * (-(K : ℤ)) + 2 * k := ⟨(u - t j).natAbs, ((u - t j) / 2 + (u - t j).natAbs).toNat, by omega⟩
  have := hall K k j
  rw [← hk] at this
  rw [this, hδ]; congr 2; rw [hk]; ring

variable {st : B → B} (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i))

include hM hst in
theorem at_sh {b : B →₀ ℝ} {x : ℤ × B} (hx : Pl χ x) : At χ b x ↔ At χ b (x.1 + (χ.order + 2), st x.2) := by
  have hp1 := FANPLACE.pl_2 cs χ (FANPLACE.pl_h cs χ hM hst (t := x.1) (i := x.2) hx)
  have ee : ((x.1 + (χ.order : ℤ), st x.2).1 + 2, (x.1 + (χ.order : ℤ), st x.2).2) = (x.1 + ((χ.order : ℤ) + 2), st x.2) := by simp only; rw [add_assoc]
  rw [ee] at hp1
  have e2 := FANPLACE.dd_2 cs χ (x.1 + (χ.order : ℤ), st x.2)
  rw [ee, FANPLACE.dd_h cs χ hM hst] at e2
  have e4 : ∀ m : ℤ, -F16.CoxeterSystem.geometricRepresentation cs (FANPLACE.gam χ) (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (lft χ m b)) =
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (lft χ (m + 1) b) := fun m => by
    rw [FANPLACE.gam_c0, ← map_neg]
    congr 1
    rw [show m + 1 = 1 + m by ring, FANTWO.lft_add cs χ]
    conv_rhs => rw [show ∀ v, lft χ 1 v = (-1 : ℝ) ^ (1 : ℤ) • F16.CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ (1 : ℤ)) v from fun v => rfl]
    rw [zpow_one, zpow_one, neg_one_smul]
  constructor
  · rintro ⟨-, m, h1, h2⟩
    refine ⟨hp1, m + 1, ?_, ?_⟩
    · simp only; rw [h1]; unfold time; ring
    · rw [e2, map_neg, h2, e4]
  · rintro ⟨-, m, h1, h2⟩
    refine ⟨hx, m - 1, ?_, ?_⟩
    · (try simp only at h1); unfold time at h1 ⊢; linear_combination h1
    · rw [e2, map_neg] at h2
      have h3 := e4 (m - 1)
      rw [sub_add_cancel, ← h2, neg_inj] at h3
      exact (F16.Glue.geometricRepresentation_apply_injective cs _ h3).symm

include hM in
/-- lifts of one label are carried to lifts of one label -/
theorem at_carry {δ : ℤ} {s : B ≃ B} {L : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)} (hL : ∀ x : ℤ × B, Pl χ x → Pl χ (x.1 + δ, s x.2) ∧ L (dd χ x) = dd χ (x.1 + δ, s x.2))
    {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (h0 : ∃ x, At χ a x ∧ At χ b (x.1 + δ, s x.2)) {y : ℤ × B} (hy : At χ a y) : At χ b (y.1 + δ, s y.2) := by
  obtain ⟨st, hst⟩ := FANPLACE.ex_st cs
  -- `s` commutes with the opposition
  have hcom : ∀ x : ℤ × B, Pl χ x → s (st x.2) = st (s x.2) := fun x hx => by
    have h1 := hL _ (FANPLACE.pl_h cs χ hM hst (t := x.1) (i := x.2) hx)
    have h2 := hL x hx
    have h3 := FANPLACE.dd_h cs χ hM hst x
    have h4 := FANPLACE.dd_h cs χ hM hst (x.1 + δ, s x.2)
    have h5 : dd χ (x.1 + χ.order + δ, s (st x.2)) = dd χ (x.1 + δ + χ.order, st (s x.2)) := by
      rw [h4, ← h2.2, ← map_neg, ← h3]; exact h1.2.symm
    exact congrArg Prod.snd (place_ext cs χ (by simp only; ring) h5)
  choose z hz tz dz using fun m => at_exists cs χ hM ha m
  have hzs : ∀ m, z (m + 1) = ((z m).1 + (χ.order + 2), st (z m).2) := by
    intro m
    have h1 : At χ a (z m) := ⟨hz m, m, tz m, dz m⟩
    obtain ⟨h2, n, h3, h4⟩ := (at_sh cs χ hM hst (hz m)).1 h1
    have hn : n = m + 1 := by
      (try simp only at h3); rw [tz] at h3; unfold time at h3
      have hLp := Lpos cs χ
      have : (n - (m + 1)) * ((χ.order : ℤ) + 2) = 0 := by linear_combination -h3
      rcases mul_eq_zero.1 this with h | h <;> omega
    refine place_ext cs χ ?_ ?_
    · simp only; rw [tz, tz]; unfold time; ring
    · rw [dz, h4, hn]
  have hiff : ∀ m, At χ b ((z m).1 + δ, s (z m).2) ↔ At χ b ((z (m + 1)).1 + δ, s (z (m + 1)).2) := fun m => by
    have h1 := at_sh cs χ hM hst (b := b) (hL _ (hz m)).1
    try simp only at h1
    rw [h1, hzs m]; simp only
    rw [hcom _ (hz m), show (z m).1 + δ + ((χ.order : ℤ) + 2) = (z m).1 + (χ.order + 2) + δ by ring]
  have hall : ∀ m n, At χ b ((z m).1 + δ, s (z m).2) → At χ b ((z n).1 + δ, s (z n).2) := by
    intro m n h
    have up : ∀ k : ℕ, At χ b ((z (m + k)).1 + δ, s (z (m + k)).2) := by
      intro k
      induction k with
      | zero => simpa using h
      | succ k ih => have := (hiff (m + k)).1 ih; rw [show m + ((k + 1 : ℕ) : ℤ) = m + k + 1 by push_cast; ring]; exact this
    have dn : ∀ k : ℕ, At χ b ((z (m - k)).1 + δ, s (z (m - k)).2) := by
      intro k
      induction k with
      | zero => simpa using h
      | succ k ih => refine (hiff (m - ((k + 1 : ℕ) : ℤ))).2 ?_; rw [show m - ((k + 1 : ℕ) : ℤ) + 1 = m - k by push_cast; ring]; exact ih
    rcases le_total m n with h1 | h1
    · have := up (n - m).toNat; rwa [Int.toNat_of_nonneg (by omega), show m + (n - m) = n by ring] at this
    · have := dn (m - n).toNat; rwa [Int.toNat_of_nonneg (by omega), show m - (m - n) = n by ring] at this
  obtain ⟨x, ⟨hx, m, h1, h2⟩, hb⟩ := h0
  obtain ⟨hy', n, h3, h4⟩ := hy
  have ex : x = z m := place_ext cs χ (by rw [h1, tz]) (by rw [h2, dz])
  have ey : y = z n := place_ext cs χ (by rw [h3, tz]) (by rw [h4, dz])
  rw [ex] at hb; rw [ey]; exact hall m n hb

include hM in
/-- the transport of the polynomial along a carrying map -/
theorem mo_carry {δ : ℤ} {s : B ≃ B} {L : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)} (hL : ∀ x : ℤ × B, Pl χ x → Pl χ (x.1 + δ, s x.2) ∧ L (dd χ x) = dd χ (x.1 + δ, s x.2))
    {a a' b b' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') (hb : Lists χ b) (hb' : Lists χ b')
    (h : ∀ i, ∃ x, At χ (a i) x ∧ At χ (b i) (x.1 + δ, s x.2)) (h' : ∀ i, ∃ x, At χ (a' i) x ∧ At χ (b' i) (x.1 + δ, s x.2)) (P : ℝ[X]) :
    MoPoly χ a a' P ↔ MoPoly χ b b' P := by
  obtain ⟨G, hP, hG, -, -⟩ := pr cs χ hM ha ha'
  have hm := mem_ap cs χ ha
  have hm' := mem_ap cs χ ha'
  choose x hx tx dx using fun i j => at_exists cs χ hM (hm i) (num χ (a i) (a' j))
  choose y hy ty dy using fun j => at_exists cs χ hM (hm' j) 0
  have hexp : ∀ j, dd χ (y j) = ∑ i, G i j • dd χ (x i j) := fun j => by
    rw [dy, lft0]; simp only [dx]
    conv_lhs => rw [hG j]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have hwin : ∀ i j, (y j).1 - χ.order ≤ (x i j).1 ∧ (x i j).1 ≤ (y j).1 + 1 := fun i j => by
    have h1 : (levIdx χ (a' j) : ℤ) - χ.order ≤ levIdx χ (a i) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2) ∧
      (levIdx χ (a i) : ℤ) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2) ≤ levIdx χ (a' j) + 1 := hP.time i j
    rw [tx, ty]; unfold time
    constructor <;> linarith [h1.1, h1.2]
  obtain ⟨Q1, q1, q2, q3, q4⟩ := mo_places cs χ hM ha ha' (x := x) (y := y) (fun i j => ⟨hx i j, _, tx i j, dx i j⟩) (fun j => ⟨hy j, _, ty j, dy j⟩) hexp fun i j _ => hwin i j
  obtain ⟨Q2, r1, r2, r3, r4⟩ := mo_places cs χ hM hb hb' (x := fun i j => ((x i j).1 + δ, s (x i j).2)) (y := fun j => ((y j).1 + δ, s (y j).2))
    (fun i j => at_carry cs χ hM hL (hm i) (h i) ⟨hx i j, _, tx i j, dx i j⟩) (fun j => at_carry cs χ hM hL (hm' j) (h' j) ⟨hy j, _, ty j, dy j⟩) (G := G)
    (fun j => by
      rw [← (hL _ (hy j)).2, hexp j, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, (hL _ (hx i j)).2])
    (fun i j _ => by have := hwin i j; simp only; constructor <;> linarith [this.1, this.2])
  have hQ : Q1 = Q2 := by
    have : (C G.det * Q1 : ℝ[X]) = C G.det * Q2 := by
      rw [← q4, ← r4]; congr 1; ext1 i j; rw [Matrix.of_apply, Matrix.of_apply]; congr 2; simp only; ring
    exact mul_left_cancel₀ (C_ne_zero.2 q3) this
  constructor
  · intro hh; rw [mo_unique cs χ hM ha ha' hh q2, hQ]; exact r2
  · intro hh; rw [mo_unique cs χ hM hb hb' hh r2, ← hQ]; exact q2

include hM in
theorem lists_perm {a : B → B →₀ ℝ} (ha : Lists χ a) (s : B ≃ B) : Lists χ fun i => a (s i) := by
  refine ⟨fun i j h => s.injective (ha.1 h), ?_⟩
  have : Finset.univ.image (fun i => a (s i)) = Finset.univ.image a := by
    ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, h⟩ => ⟨s i, h⟩, fun ⟨i, h⟩ => ⟨s.symm i, by rw [s.apply_symm_apply]; exact h⟩⟩
  rw [this]; exact ha.2

include hM in
theorem mo_reindex {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') (s : B ≃ B) (P : ℝ[X]) :
    MoPoly χ (fun i => a (s i)) (fun i => a' (s i)) P ↔ MoPoly χ a a' P := by
  obtain ⟨G, -, hG, -, -⟩ := pr cs χ hM ha ha'
  have hb := lists_perm cs χ hM ha s
  have hb' := lists_perm cs χ hM ha' s
  have hG' : IsWindow χ (fun i => a (s i)) (fun i => a' (s i)) (G.submatrix s s) := fun j => by
    have := hG (s j)
    rw [← Equiv.sum_comp s] at this
    exact this
  obtain ⟨P1, p1, p2, p3, p4⟩ := mo_det cs χ hM ha ha' hG
  obtain ⟨P2, r1, r2, r3, r4⟩ := mo_det cs χ hM hb hb' hG'
  have hE : FTCUT.brP χ (fun i => a (s i)) (fun i => a' (s i)) (G.submatrix s s) = (FTCUT.brP χ a a' G).submatrix s s := by ext1 i j; rfl
  rw [hE, Matrix.det_submatrix_equiv_self, Matrix.det_submatrix_equiv_self, p4] at r4
  have : P1 = P2 := mul_left_cancel₀ (C_ne_zero.2 p3) r4
  constructor
  · intro h; rw [mo_unique cs χ hM hb hb' h r2, ← this]; exact p2
  · intro h; rw [mo_unique cs χ hM ha ha' h p2, this]; exact r2

include hM in
/-- the reversed set of an acyclic set is acyclic, with the labels `S a` -/
theorem acy_rev {t : B → ℤ} (ht : IsAcy χ t) {a : B → B →₀ ℝ} (ha : Labels χ a fun i => (t i, i)) :
    IsAcy χ (fun i => -t i) ∧ Labels χ (fun i => Sphi χ (a i)) fun i => (-t i, i) :=
  ⟨⟨fun i => pl_neg cs χ (ht.1 i), fun i j h => by rcases ht.2 i j h with h | h <;> simp only [h] <;> [right; left] <;> ring⟩,
    fun i => ⟨F44.Bridge.sphi_mem_aPos cs χ (ha i).1, rev_at cs χ hM (ha i).1 (ha i).2⟩⟩

include hM in
theorem orient_same {t t' : B → ℤ} (ht : IsAcy χ t) (ht' : IsAcy χ t') {s : B ≃ B} (hs : ∀ i j, M (s i) (s j) = M i j)
    (ho : ∀ i j, (coxeterGraph M).Adj i j → (t' (s j) = t' (s i) + 1 ↔ t j = t i + 1)) (k : ℤ) {a ak b bk : B → B →₀ ℝ}
    (ha : Labels χ a fun i => (t i, i)) (hak : Labels χ ak fun i => (t i + 2 * k, i)) (hb : Labels χ b fun i => (t' i, i)) (hbk : Labels χ bk fun i => (t' i + 2 * k, i)) (P : ℝ[X]) :
    MoPoly χ a ak P ↔ MoPoly χ b bk P := by
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨δ, hδ⟩ := acy_delta cs χ hM ht ht' hs ho
  obtain ⟨L, hL⟩ := carry cs χ hM ht ht' hs hδ
  have l1 := acy_lists cs χ hM hω ht ha
  have l2 := acy_lists cs χ hM hω (acy_shift cs χ ht k) hak
  have l3 := acy_lists cs χ hM hω ht' hb
  have l4 := acy_lists cs χ hM hω (acy_shift cs χ ht' k) hbk
  rw [← mo_reindex cs χ hM l3 l4 s]
  refine mo_carry cs χ hM hL l1 l2 (lists_perm cs χ hM l3 s) (lists_perm cs χ hM l4 s) (fun i => ⟨_, (ha i).2, ?_⟩) (fun i => ⟨_, (hak i).2, ?_⟩) P
  · have := (hb (s i)).2; (try simp only at this); (try simp only); rwa [hδ] at this
  · have := (hbk (s i)).2; (try simp only at this); (try simp only); rw [hδ] at this; rwa [show t i + 2 * k + δ = t i + δ + 2 * k by ring]

include hM in
/-- `P_(C, γ^k C)` depends only on the orientation of the diagram, up to the reversal of all arrows and up to diagram automorphisms -/
theorem c5_orient {t t' : B → ℤ} (ht : IsAcy χ t) (ht' : IsAcy χ t') {s : B ≃ B} (hs : ∀ i j, M (s i) (s j) = M i j)
    (ho : (∀ i j, (coxeterGraph M).Adj i j → (t' (s j) = t' (s i) + 1 ↔ t j = t i + 1)) ∨ (∀ i j, (coxeterGraph M).Adj i j → (t' (s j) = t' (s i) + 1 ↔ t i = t j + 1)))
    (k : ℤ) {a ak b bk : B → B →₀ ℝ} (ha : Labels χ a fun i => (t i, i)) (hak : Labels χ ak fun i => (t i + 2 * k, i)) (hb : Labels χ b fun i => (t' i, i))
    (hbk : Labels χ bk fun i => (t' i + 2 * k, i)) (P : ℝ[X]) : MoPoly χ a ak P ↔ MoPoly χ b bk P := by
  rcases ho with ho | ho
  · exact orient_same cs χ hM ht ht' hs ho k ha hak hb hbk P
  · obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
    have hk := acy_shift cs χ ht k
    have l1 := acy_lists cs χ hM hω ht ha
    have l2 := acy_lists cs χ hM hω hk hak
    obtain ⟨r1, r2⟩ := acy_rev cs χ hM ht ha
    obtain ⟨r3, r4⟩ := acy_rev cs χ hM hk hak
    rw [← (c5 cs χ hM l1 l2).2.2 P]
    refine orient_same cs χ hM r3 ht' hs (fun i j h => ?_) k r4 ?_ hb hbk P
    · rw [ho i j h]; (try simp only); constructor <;> intro h <;> linarith
    · refine (congrArg (Labels χ _) ?_).mp r2
      funext i
      exact Prod.ext (by change -t i = -(t i + 2 * k) + 2 * k; ring) rfl
end Orient
end PartO
end MOPOLY

/-! ### part L -/
namespace MOPOLY
section PartL
open F1 F16 F74 FANCHAR Polynomial
open HXT41 (levIdx)
open FANPLACE (Pl dd ll ip Gm)
open FANPERRON (Gam)

section Listing
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

include hM in
theorem mo_perm {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') (s : B ≃ B) (P : ℝ[X]) : MoPoly χ a (fun i => a' (s i)) P ↔ MoPoly χ a a' P := by
  obtain ⟨G, -, hG, -, -⟩ := pr cs χ hM ha ha'
  have hb' := lists_perm cs χ hM ha' s
  have hG' : IsWindow χ a (fun i => a' (s i)) (G.submatrix id s) := fun j => hG (s j)
  obtain ⟨P1, p1, p2, p3, p4⟩ := mo_det cs χ hM ha ha' hG
  obtain ⟨P2, r1, r2, r3, r4⟩ := mo_det cs χ hM ha hb' hG'
  have hE : FTCUT.brP χ a (fun i => a' (s i)) (G.submatrix id s) = (FTCUT.brP χ a a' G).submatrix id s := by ext1 i j; rfl
  rw [hE, Matrix.det_permute', Matrix.det_permute', p4] at r4
  have h12 : P1 = P2 := by
    refine mul_left_cancel₀ (C_ne_zero.2 p3) ?_
    rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h | h
    · rw [h] at r4; simpa using r4
    · rw [h] at r4; simpa using r4
  constructor
  · intro h; rw [mo_unique cs χ hM ha hb' h r2, ← h12]; exact p2
  · intro h; rw [mo_unique cs χ hM ha ha' h p2, h12]; exact r2

include hM in
/-- the polynomial depends only on the two clusters, not on the order of the lists -/
theorem mo_listing {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') (s s' : B ≃ B) (P : ℝ[X]) :
    MoPoly χ (fun i => a (s i)) (fun i => a' (s' i)) P ↔ MoPoly χ a a' P := by
  have h1 := mo_reindex cs χ hM ha (lists_perm cs χ hM ha' (s.symm.trans s')) s P
  have h2 : (fun i => a' ((s.symm.trans s') (s i))) = fun i => a' (s' i) := by funext i; simp
  rw [← mo_perm cs χ hM ha ha' (s.symm.trans s') P, ← h1]
  exact iff_of_eq (congrArg (fun f => MoPoly χ (fun i => a (s i)) f P) h2.symm)

variable {st : B → B} (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i))

include hM hst in
theorem sl_shift (r : ℤ) (i : B) : sl χ (r + ((χ.order : ℤ) + 2)) i = sl χ r (st i) + ((χ.order : ℤ) + 2) := by
  have hinv := FANPLACE.st_inv cs hst
  have hp' : Pl χ (sl χ r (st i) + χ.order, i) := by
    have := FANPLACE.pl_h cs χ hM hst ((sl_acy cs χ r).1 (st i)); rwa [hinv i] at this
  have p2 := pl_par cs χ ((sl_acy cs χ (r + ((χ.order : ℤ) + 2))).1 i) hp'
  have b2 := sl_two cs χ r (st i)
  have b3 := sl_two cs χ (r + ((χ.order : ℤ) + 2)) i
  omega

include hM hst in
/-- the slices `S_(r+h+2)` and `S_r` have the same labels -/
theorem lab_shift (r : ℤ) (a : B → B →₀ ℝ) :
    Labels χ a (fun i => (sl χ (r + ((χ.order : ℤ) + 2)) i, i)) ↔ Labels χ (fun i => a (st i)) (fun i => (sl χ r i, i)) := by
  have hinv := FANPLACE.st_inv cs hst
  have key : ∀ i, At χ (a (st i)) (sl χ r i, i) ↔ At χ (a (st i)) (sl χ (r + ((χ.order : ℤ) + 2)) (st i), st i) := fun i => by
    rw [sl_shift cs χ hM hst r (st i), hinv i]
    exact at_sh cs χ hM hst ((sl_acy cs χ r).1 i)
  constructor
  · intro h i; exact ⟨(h (st i)).1, (key i).2 (h (st i)).2⟩
  · intro h i
    have h1 := (h (st i)).1
    have h2 := (key (st i)).1 (h (st i)).2
    rw [hinv i] at h2
    have h3 : a (st (st i)) ∈ aPos cs := h1
    rw [hinv i] at h3
    exact ⟨h3, h2⟩
end Listing
end PartL
end MOPOLY

namespace MOPOLY
section PartY2
open F1 F16 F74 FANCHAR Polynomial
open HXT41 (levIdx)
open FANPLACE (Pl dd ll ip Gm)
open FANPERRON (Gam)

section C2
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)
variable {e : B → ℕ} (he : IsExps χ e)

include he in
theorem tri2 (F : ℕ → ℝ[X]) :
    ∏ i, F (e i) = (∏ i ∈ Finset.univ.filter (fun i => 2 * e i = χ.order), F (e i)) * ∏ i ∈ Finset.univ.filter (fun i => 2 * e i < χ.order), (F (e i) * F (χ.order - e i)) := by
  have h1 : ∏ i ∈ Finset.univ.filter (fun i => χ.order < 2 * e i), F (e i) = ∏ i ∈ Finset.univ.filter (fun i => 2 * e i < χ.order), F (χ.order - e i) := by
    rw [Finset.prod_filter, Finset.prod_filter]
    have := prod_symm cs χ he (fun k => if χ.order < 2 * k then F k else 1)
    rw [← this]
    refine Finset.prod_congr rfl fun i _ => ?_
    have a := he.1 i
    by_cases h : 2 * e i < χ.order
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  rw [Finset.prod_mul_distrib, ← h1]
  rw [Finset.prod_filter, Finset.prod_filter, Finset.prod_filter, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases lt_trichotomy (2 * e i) χ.order with h | h | h
  · rw [ite_eq_right h.ne, ite_eq_left h, ite_eq_right (by omega)]; simp
  · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]; simp
  · rw [ite_eq_right h.ne', ite_eq_right (by omega), ite_eq_left h]; simp

include he in
theorem uu_anti {T : ℕ} (hT : Even T) (i : B) : uu χ T (χ.order - e i) = -uu χ T (e i) := by
  unfold uu
  rw [ang' cs χ he, Real.sin_pi_sub, ← neg_div]
  congr 1
  have e1 : (T : ℝ) * Real.pi * ((χ.order - e i : ℕ) : ℝ) / χ.order = T * Real.pi - T * Real.pi * e i / χ.order := by
    have := ang' cs χ he i
    calc _ = T * (Real.pi * ((χ.order - e i : ℕ) : ℝ) / χ.order) := by ring
      _ = _ := by rw [this]; ring
  obtain ⟨j, hj⟩ := hT
  have e2 : Real.cos (T * Real.pi) = 1 := by
    rw [show (T : ℝ) * Real.pi = j * (2 * Real.pi) by rw [hj]; push_cast; ring]; exact Real.cos_nat_mul_two_pi j
  rw [e1, Real.sin_sub, Real.sin_nat_mul_pi, zero_mul, zero_sub, e2, one_mul]

theorem uu_mid0 {T k : ℕ} (hT : Even T) (hk : 2 * k = χ.order) : uu χ T k = 0 := by
  have hh := ord_pos cs χ
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  unfold uu
  rw [← hk]
  obtain ⟨j, hj⟩ := hT
  have e1 : (T : ℝ) * Real.pi * k / ((2 * k : ℕ) : ℝ) = j * Real.pi := by rw [hj]; push_cast; field_simp; ring
  rw [e1, Real.sin_nat_mul_pi, zero_div]

include hM he in

theorem c1_even_half (r : ℤ) {T : ℕ} (hT : T ≤ χ.order) (hev : Even T) {a a' : B → B →₀ ℝ} (ha : Labels χ a fun i => (sl χ r i, i)) (ha' : Labels χ a' fun i => (sl χ (r + T) i, i)) :
    MoPoly χ a a' (Chebyshev.S ℝ (T : ℤ) ^ zz χ e * ∏ i ∈ Finset.univ.filter (fun i => 2 * e i < χ.order), (Chebyshev.S ℝ (T : ℤ) ^ 2 - C (uu χ T (e i) ^ 2))) := by
  have h := c1_even cs χ hM he r hT hev ha ha'
  rw [tri2 cs χ he (fun k => Chebyshev.S ℝ (T : ℤ) - C (uu χ T k))] at h
  convert h using 2
  · rw [Finset.prod_congr rfl fun i hi => by rw [uu_mid0 cs χ hev (Finset.mem_filter.1 hi).2, C_0, sub_zero], Finset.prod_const]; rfl
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [uu_anti cs χ he hev, C_neg, C_pow]; ring

include hM he in
/-- `1` is an exponent -/
theorem exp_one : ∃ i, e i = 1 := by
  obtain ⟨-, -, -, ⟨r, hr, hre⟩, -⟩ := FANPERRON.unitProof_FANPERRON B W M cs hM χ
  have hh := ord_pos cs χ
  have hh' : (0 : ℝ) < χ.order := by exact_mod_cast hh
  obtain ⟨i0⟩ := hM.1
  have h1 : (Gam M).charpoly.eval (2 * Real.cos (Real.pi / χ.order)) = 0 := by
    rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨r, fun h0 => (hr i0).ne' (congrFun h0 i0), ?_⟩
    rw [Matrix.sub_mulVec, hre, sub_eq_zero, Matrix.scalar_apply]
    funext k; rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  rw [cp_G cs χ hM he, eval_prod, Finset.prod_eq_zero_iff] at h1
  obtain ⟨i, -, hi⟩ := h1
  refine ⟨i, ?_⟩
  simp only [eval_sub, eval_X, eval_C] at hi
  have hpi := Real.pi_pos
  have a1 : (1 : ℝ) ≤ e i := by exact_mod_cast (he.1 i).1
  have a2 : (e i : ℝ) < χ.order := by exact_mod_cast (he.1 i).2
  have h2 : Real.pi / χ.order = Real.pi * e i / χ.order := by
    refine Real.injOn_cos (Set.mem_Icc.2 ⟨by positivity, ?_⟩) (Set.mem_Icc.2 ⟨by positivity, ?_⟩) (by linarith)
    · rw [div_le_iff₀ hh']; nlinarith
    · rw [div_le_iff₀ hh']; exact (mul_lt_mul_of_pos_left a2 hpi).le
  have h3 : (1 : ℝ) = e i := by
    have : Real.pi * 1 = Real.pi * e i := by
      have := congrArg (fun w => w * (χ.order : ℝ)) h2
      simp only [div_mul_cancel₀ _ hh'.ne'] at this; linarith
    exact mul_left_cancel₀ hpi.ne' this
  exact_mod_cast h3.symm

include hM in

theorem c2_h (r : ℤ) {a a' : B → B →₀ ℝ} (ha : Labels χ a fun i => (sl χ r i, i)) (ha' : Labels χ a' fun i => (sl χ (r + χ.order) i, i)) :
    MoPoly χ a a' (Chebyshev.S ℝ (χ.order : ℤ) ^ Fintype.card B) := by
  obtain ⟨e, he⟩ := exps_exist cs χ hM
  have hh : (χ.order : ℝ) ≠ 0 := by exact_mod_cast (ord_pos cs χ).ne'
  have hu : ∀ k, uu χ χ.order k = 0 := fun k => by
    unfold uu; rw [show (χ.order : ℝ) * Real.pi * k / χ.order = k * Real.pi by field_simp, Real.sin_nat_mul_pi, zero_div]
  rcases Nat.even_or_odd χ.order with hp | hp
  · have := c1_even cs χ hM he r le_rfl hp ha ha'
    simpa [hu, Finset.card_univ] using this
  · have hz : zz χ e = 0 := by
      unfold zz; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _ h; rw [← h] at hp; exact (Nat.not_odd_iff_even.2 (even_two_mul _)) hp
    have hc := card_exps cs χ he
    obtain ⟨k, l, h1, h2⟩ := exps_ab cs χ hM he r
    have := c1_odd cs χ hM he r le_rfl hp ha ha' h1 h2
    have hk : k = 0 := by omega
    have hl : l = 0 := by omega
    rw [hk, hl] at this
    simp only [hu] at this
    rw [hc, hz, zero_add, pow_mul]
    simpa using this

theorem uu_one (e : B → ℕ) (he : IsExps χ e) (i : B) : uu χ 1 (e i) = 1 := by
  have := (sin_pos' cs χ he i).ne'
  unfold uu; rw [Nat.cast_one, one_mul]; exact div_self this

include hM in

theorem c2_one (r : ℤ) {a a' : B → B →₀ ℝ} (ha : Labels χ a fun i => (sl χ r i, i)) (ha' : Labels χ a' fun i => (sl χ (r + 1) i, i)) :
    MoPoly χ a a' ((X ^ 2 - 1) ^ nI (cr χ r) false) := by
  obtain ⟨e, he⟩ := exps_exist cs χ hM
  obtain ⟨k, l, h1, h2⟩ := exps_ab cs χ hM he r
  have h := c1_odd cs χ hM he r (T := 1) (ord_pos cs χ) odd_one ha (by exact_mod_cast ha') h1 h2
  have hc := card_exps cs χ he
  have hI := card_I (cr χ r)
  simp only [uu_one cs χ e he] at h
  rw [show ((1 : ℕ) : ℤ) + 1 = 2 by norm_num, show ((1 : ℕ) : ℤ) - 1 = 0 by norm_num, Nat.cast_one, Chebyshev.S_one, Chebyshev.S_two, Chebyshev.S_zero, one_pow, mul_one, one_pow, C_1, Finset.prod_const, ← pow_add] at h
  rwa [show k + (Finset.univ.filter fun i => 2 * e i < χ.order).card = nI (cr χ r) false by omega] at h

include hM in

theorem c2_hm (r : ℤ) {a a' : B → B →₀ ℝ} (ha : Labels χ a fun i => (sl χ r i, i)) (ha' : Labels χ a' fun i => (sl χ (r + (χ.order - 1 : ℕ)) i, i)) :
    MoPoly χ a a' (Chebyshev.S ℝ (χ.order : ℤ) ^ nI (cr χ r) false * Chebyshev.S ℝ ((χ.order : ℤ) - 2) ^ nI (cr χ r) true) := by
  obtain ⟨e, he⟩ := exps_exist cs χ hM
  have h2 := SGINST.two_le_order cs χ hM
  have hh : (χ.order : ℝ) ≠ 0 := by exact_mod_cast (ord_pos cs χ).ne'
  have hu : ∀ i, uu χ (χ.order - 1) (e i) ^ 2 = 1 := fun i => by
    have hs := (sin_pos' cs χ he i).ne'
    unfold uu
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 2 hs)]
    rw [show ((χ.order - 1 : ℕ) : ℝ) * Real.pi * e i / χ.order = e i * Real.pi - Real.pi * e i / χ.order by rw [Nat.cast_sub (by omega)]; field_simp; push_cast; ring,
      Real.sin_sub, Real.sin_nat_mul_pi, zero_mul, zero_sub, neg_sq, mul_pow, Real.cos_nat_mul_pi, show ((-1 : ℝ) ^ e i) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul]; norm_num, one_mul]
  have hc := card_exps cs χ he
  have hI := card_I (cr χ r)
  obtain ⟨k, l, h3, h4⟩ := exps_ab cs χ hM he r
  have e1 : ((χ.order - 1 : ℕ) : ℤ) + 1 = χ.order := by push_cast [show 1 ≤ χ.order by omega]; ring
  have e2 : ((χ.order - 1 : ℕ) : ℤ) - 1 = χ.order - 2 := by push_cast [show 1 ≤ χ.order by omega]; ring
  have hq := S_quad ((χ.order - 1 : ℕ) : ℤ)
  rw [e1, e2] at hq
  have hF : Chebyshev.S ℝ ((χ.order - 1 : ℕ) : ℤ) ^ 2 - 1 = Chebyshev.S ℝ (χ.order : ℤ) * Chebyshev.S ℝ ((χ.order : ℤ) - 2) := by rw [hq, pow_two]
  rcases Nat.even_or_odd (χ.order - 1) with hp | hp
  · have hz : zz χ e = 0 := by
      unfold zz; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _ h; obtain ⟨j, hj⟩ := hp; omega
    have h := c1_even_half cs χ hM he r (by omega) hp ha ha'
    simp only [hu] at h
    rw [hz, pow_zero, one_mul, C_1, hF, Finset.prod_const, mul_pow] at h
    rw [show nI (cr χ r) false = (Finset.univ.filter fun i => 2 * e i < χ.order).card by omega, show nI (cr χ r) true = (Finset.univ.filter fun i => 2 * e i < χ.order).card by omega]
    exact h
  · have h := c1_odd cs χ hM he r (by omega) hp ha ha' h3 h4
    simp only [hu] at h
    rw [e1, e2, C_1, hF, Finset.prod_const, mul_pow, mul_mul_mul_comm, ← pow_add, ← pow_add] at h
    rwa [show k + (Finset.univ.filter fun i => 2 * e i < χ.order).card = nI (cr χ r) false by omega, show l + (Finset.univ.filter fun i => 2 * e i < χ.order).card = nI (cr χ r) true by omega] at h

include hM in
/-- `T = 2`, Coxeter number 3, rank 2 (type `A_2`) -/
theorem c2_A2 (r : ℤ) (h3 : χ.order = 3) (hn : Fintype.card B = 2) {a a' : B → B →₀ ℝ} (ha : Labels χ a fun i => (sl χ r i, i)) (ha' : Labels χ a' fun i => (sl χ (r + 2) i, i)) :
    MoPoly χ a a' (X ^ 2 * (X ^ 2 - 2)) := by
  obtain ⟨e, he⟩ := exps_exist cs χ hM
  have h := c1_even_half cs χ hM he r (T := 2) (by omega) even_two ha (by exact_mod_cast ha')
  have hz : zz χ e = 0 := by unfold zz; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _ h; omega
  have hc := card_exps cs χ he
  have hpi := Real.pi_pos
  have hu : ∀ i ∈ Finset.univ.filter (fun i => 2 * e i < χ.order), uu χ 2 (e i) ^ 2 = 1 := fun i hi => by
    have h1 := (Finset.mem_filter.1 hi).2
    have h2 := (he.1 i).1
    have h4 : e i = 1 := by omega
    have h5 : 0 < Real.sin (Real.pi / 3) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
    unfold uu; rw [h4, h3]
    rw [show ((2 : ℕ) : ℝ) * Real.pi * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 by push_cast; ring, show Real.pi * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = Real.pi / 3 by push_cast; ring, Real.sin_pi_sub, div_self h5.ne', one_pow]
  rw [Finset.prod_congr rfl fun i hi => by rw [hu i hi], Finset.prod_const, show (Finset.univ.filter fun i => 2 * e i < χ.order).card = 1 by omega, hz, pow_zero, one_mul, pow_one, C_1] at h
  convert h using 1
  rw [show ((2 : ℕ) : ℤ) = 2 by norm_num, Chebyshev.S_two]; ring

include hM in
/-- `T = 2`, Coxeter number 4, rank 3 (type `A_3`) -/
theorem c2_A3 (r : ℤ) (h4 : χ.order = 4) (hn : Fintype.card B = 3) {a a' : B → B →₀ ℝ} (ha : Labels χ a fun i => (sl χ r i, i)) (ha' : Labels χ a' fun i => (sl χ (r + 2) i, i)) :
    MoPoly χ a a' ((X ^ 2 - 1) * (X ^ 4 - 2 * X ^ 2 - 1)) := by
  obtain ⟨e, he⟩ := exps_exist cs χ hM
  have h := c1_even_half cs χ hM he r (T := 2) (by omega) even_two ha (by exact_mod_cast ha')
  have hc := card_exps cs χ he
  obtain ⟨i1, hi1⟩ := exp_one cs χ hM he
  have hpos : 0 < (Finset.univ.filter fun i => 2 * e i < χ.order).card := Finset.card_pos.2 ⟨i1, Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩⟩
  have hu : ∀ i ∈ Finset.univ.filter (fun i => 2 * e i < χ.order), uu χ 2 (e i) ^ 2 = 2 := fun i hi => by
    have h1 := (Finset.mem_filter.1 hi).2
    have h2 := (he.1 i).1
    have h5 : e i = 1 := by omega
    unfold uu; rw [h5, h4]
    rw [show ((2 : ℕ) : ℝ) * Real.pi * ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = Real.pi / 2 by push_cast; ring, show Real.pi * ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = Real.pi / 4 by push_cast; ring, Real.sin_pi_div_two, Real.sin_pi_div_four]
    rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [Finset.prod_congr rfl fun i hi => by rw [hu i hi], Finset.prod_const, show (Finset.univ.filter fun i => 2 * e i < χ.order).card = 1 by omega, show zz χ e = 1 by omega, pow_one, pow_one] at h
  convert h using 1
  rw [show ((2 : ℕ) : ℤ) = 2 by norm_num, Chebyshev.S_two, show (C (2 : ℝ) : ℝ[X]) = 2 from rfl]; ring

theorem u1_ge {T : ℕ} (h2 : 2 ≤ T) (hT : T + 2 ≤ χ.order) : 2 ≤ uu χ T 1 ^ 2 := by
  have hpi := Real.pi_pos
  have h4 : (4 : ℝ) ≤ χ.order := by exact_mod_cast (by omega : 4 ≤ χ.order)
  have hh : (0 : ℝ) < χ.order := by linarith
  have t1 : (2 : ℝ) ≤ T := by exact_mod_cast h2
  have t2 : (T : ℝ) + 2 ≤ χ.order := by exact_mod_cast hT
  set α := Real.pi / χ.order with hα
  have a0 : 0 < α := by positivity
  have a1 : α ≤ Real.pi / 4 := div_le_div_of_nonneg_left hpi.le (by norm_num) h4
  have a2 : χ.order * α = Real.pi := by rw [hα]; field_simp
  have e1 : (T : ℝ) * Real.pi * ((1 : ℕ) : ℝ) / χ.order = T * α := by rw [hα]; push_cast; ring
  have e2 : Real.pi * ((1 : ℕ) : ℝ) / χ.order = α := by rw [hα]; push_cast; ring
  unfold uu
  rw [e1, e2]
  have s0 : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi a0 (by linarith)
  have s1 : Real.sin (2 * α) ≤ Real.sin (T * α) := by
    rcases le_total (T * α) (Real.pi / 2) with h | h
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h (by nlinarith)
    · rw [← Real.sin_pi_sub (T * α)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by nlinarith)
  rw [Real.sin_two_mul] at s1
  have c0 : √2 / 2 ≤ Real.cos α := by rw [← Real.cos_pi_div_four]; exact Real.cos_le_cos_of_nonneg_of_le_pi a0.le (by linarith) a1
  have r2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have r0 : 0 < √2 := by positivity
  have h5 : √2 ≤ Real.sin (T * α) / Real.sin α := by rw [le_div_iff₀ s0]; nlinarith
  calc (2 : ℝ) = (√2) ^ 2 := r2.symm
    _ ≤ _ := pow_le_pow_left₀ r0.le h5 2

include hM in
/-- the polynomial of the slices `S_0`, `S_T` has a root that is not real if and only if `2 ≤ T ≤ h - 2` -/
theorem c3 (r : ℤ) {T : ℕ} (hT : T ≤ χ.order) {a a' : B → B →₀ ℝ} (ha : Labels χ a fun i => (sl χ r i, i)) (ha' : Labels χ a' fun i => (sl χ (r + T) i, i))
    {P : ℝ[X]} (hP : MoPoly χ a a' P) : HasNonreal P ↔ 2 ≤ T ∧ T + 2 ≤ χ.order := by
  obtain ⟨hLa, hLa', P', hm, hP', -⟩ := slices cs χ hM r hT ha ha'
  have hPP : P = P' := mo_unique cs χ hM hLa hLa' hP hP'
  have hmP : P.Monic := by rw [hPP]; exact hm
  have h2 := SGINST.two_le_order cs χ hM
  rw [nonreal_iff hmP]
  constructor
  · intro h
    by_contra hc
    apply h
    have hcase : T = 0 ∨ T = 1 ∨ T = χ.order - 1 ∨ T = χ.order := by omega
    rcases hcase with h0 | h0 | h0 | h0
    · subst h0
      obtain ⟨e, he⟩ := exps_exist cs χ hM
      have h1 := c1_even cs χ hM he r hT ⟨0, rfl⟩ ha ha'
      have e1 : ∏ i, (Chebyshev.S ℝ ((0 : ℕ) : ℤ) - C (uu χ 0 (e i))) = 1 := by simp [uu]
      rw [e1] at h1
      rw [mo_unique cs χ hM hLa hLa' hP h1]; exact Splits.one
    · subst h0
      rw [mo_unique cs χ hM hLa hLa' hP (c2_one cs χ hM r ha (by exact_mod_cast ha'))]
      have := (S_splits 2).pow (nI (cr χ r) false)
      rwa [show ((2 : ℕ) : ℤ) = 2 by norm_num, Chebyshev.S_two] at this
    · subst h0
      rw [mo_unique cs χ hM hLa hLa' hP (c2_hm cs χ hM r ha ha')]
      refine ((S_splits χ.order).pow _).mul (Splits.pow ?_ _)
      have := S_splits (χ.order - 2)
      rwa [Nat.cast_sub h2] at this
    · subst h0
      rw [mo_unique cs χ hM hLa hLa' hP (c2_h cs χ hM r ha ha')]
      exact (S_splits χ.order).pow _
  · rintro ⟨t1, t2⟩ hs
    obtain ⟨e, he⟩ := exps_exist cs χ hM
    obtain ⟨i1, hi1⟩ := exp_one cs χ hM he
    have hfac : ∃ Z : ℝ[X], P = Z * ∏ i ∈ Finset.univ.filter (fun i => 2 * e i < χ.order), (Chebyshev.S ℝ (T : ℤ) ^ 2 - C (uu χ T (e i) ^ 2)) := by
      rcases Nat.even_or_odd T with hp | hp
      · exact ⟨_, mo_unique cs χ hM hLa hLa' hP (c1_even_half cs χ hM he r hT hp ha ha')⟩
      · obtain ⟨k, l, h3, h4⟩ := exps_ab cs χ hM he r
        exact ⟨_, mo_unique cs χ hM hLa hLa' hP (c1_odd cs χ hM he r hT hp ha ha' h3 h4)⟩
    obtain ⟨Z, hZ⟩ := hfac
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ i1, by omega⟩ : i1 ∈ Finset.univ.filter (fun i => 2 * e i < χ.order)), hi1, mul_left_comm] at hZ
    have hne := hmP.ne_zero
    rw [hZ] at hs hne
    exact not_splits t1 (u1_ge cs χ t1 t2) ((splits_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)).1 hs).1
include hM he in
/-- the number of the roots that are not real, with multiplicity, is `2 Σ_(e < h/2) #{ξ : [T+1]'(ξ) = 0, |[T+1](ξ)| < |u_e|}` -/
theorem c3_count (r : ℤ) {T : ℕ} (hT : T ≤ χ.order) {a a' : B → B →₀ ℝ} (ha : Labels χ a fun i => (sl χ r i, i)) (ha' : Labels χ a' fun i => (sl χ (r + T) i, i))
    {P : ℝ[X]} (hP : MoPoly χ a a' P) :
    nonrealCount P = 2 * ∑ i ∈ Finset.univ.filter (fun i => 2 * e i < χ.order), ((derivative (Chebyshev.S ℝ (T : ℤ))).roots.toFinset.filter fun ξ => |(Chebyshev.S ℝ (T : ℤ)).eval ξ| < |uu χ T (e i)|).card := by
  obtain ⟨hLa, hLa', P', hm, hP', -⟩ := slices cs χ hM r hT ha ha'
  have hPP : P = P' := mo_unique cs χ hM hLa hLa' hP hP'
  have hmP : P ≠ 0 := by rw [hPP]; exact hm.ne_zero
  have hfac : ∃ Z : ℝ[X], Z.Splits ∧ P = Z * ∏ i ∈ Finset.univ.filter (fun i => 2 * e i < χ.order), (Chebyshev.S ℝ (T : ℤ) ^ 2 - C (uu χ T (e i) ^ 2)) := by
    rcases Nat.even_or_odd T with hp | hp
    · exact ⟨_, (S_splits T).pow _, mo_unique cs χ hM hLa hLa' hP (c1_even_half cs χ hM he r hT hp ha ha')⟩
    · obtain ⟨k, l, h3, h4⟩ := exps_ab cs χ hM he r
      refine ⟨_, ?_, mo_unique cs χ hM hLa hLa' hP (c1_odd cs χ hM he r hT hp ha ha' h3 h4)⟩
      have e1 : ((T : ℤ) - 1) = ((T - 1 : ℕ) : ℤ) := by have := hp.pos; omega
      have e2 : ((T : ℤ) + 1) = ((T + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e1, e2]
      exact ((S_splits (T + 1)).pow k).mul ((S_splits (T - 1)).pow l)
  obtain ⟨Z, hZ, hfac⟩ := hfac
  have hZ0 : Z ≠ 0 := by rintro rfl; rw [zero_mul] at hfac; exact hmP hfac
  have hQ0 := right_ne_zero_of_mul (hfac ▸ hmP)
  rw [hfac, nrc_mul hZ0 hQ0, nrc_splits hZ0 hZ, zero_add, nrc_prod _ _ (Finset.prod_ne_zero_iff.1 hQ0), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => count_sq T _
end C2
end PartY2
end MOPOLY

namespace MOPOLY
section Final
open F1 F16 F74 FANCHAR Polynomial
open HXT41 (levIdx)
open FANPLACE (Pl dd ll ip Gm)
open FANPERRON (Gam)

theorem unitProof_MOPOLY : UNIT_MOPOLY := by
  intro B W _ _ M _ _ cs hM χ st hst
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  refine ⟨⟨fun x hx => ?_, fun a a' ha ha' => ?_, exps_exist cs χ hM, fun t ht a ha => acy_lists cs χ hM hω ht ha, sl_acy cs χ, cr_zero cs χ, lab_shift cs χ hM hst,
    fun a a' ha ha' s s' P => mo_listing cs χ hM ha ha' s s' P⟩, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, hb, h⟩ := label_exists cs χ hM hx
    exact ⟨b, ⟨hb, h⟩, fun b' hb' => label_unique cs χ hM hb'.1 hb hb'.2 h⟩
  · obtain ⟨G, -, hG, -, -⟩ := pr cs χ hM ha ha'
    obtain ⟨P, -, hP, -⟩ := mo_det cs χ hM ha ha' hG
    exact ⟨P, hP, fun Q hQ => mo_unique cs χ hM ha ha' hQ hP⟩
  · intro e he r T hT a a' ha ha'
    refine ⟨fun hev => ⟨c1_even cs χ hM he r hT hev ha ha', c1_even_half cs χ hM he r hT hev ha ha'⟩, fun hodd => ?_⟩
    obtain ⟨k, l, h1, h2⟩ := exps_ab cs χ hM he r
    exact ⟨k, l, h1, h2, c1_odd cs χ hM he r hT hodd ha ha' h1 h2⟩
  · intro r a a' ha
    exact ⟨fun ha' => c2_h cs χ hM r ha ha', fun ha' => c2_one cs χ hM r ha ha', fun ha' => c2_hm cs χ hM r ha ha', fun ha' => slice_h1 cs χ hM r ha ha',
      fun ha' => ⟨fun h3 hn => c2_A2 cs χ hM r h3 hn ha ha', fun h4 hn => c2_A3 cs χ hM r h4 hn ha ha'⟩⟩
  · intro r T hT a a' ha ha' P hP
    exact ⟨c3 cs χ hM r hT ha ha' hP, fun e he => c3_count cs χ hM he r hT ha ha' hP⟩
  · intro t ht a ha
    exact ⟨fun a' ha' => c4_one cs χ hM hω ht ha ha', fun b hb => region_lift cs χ hM hω hst ht hb, fun a' ha' n k h1 h2 => c4 cs χ hM hω hst ht ha ha' h1 h2,
      fun k a' ha' h => c4_pow cs χ hM hω hst ht ha ha' h⟩
  · exact ⟨fun a a' ha ha' => c5 cs χ hM ha ha', fun b hb x hx => rev_at cs χ hM hb hx, fun t ht a ha => acy_rev cs χ hM ht ha,
      fun t t' ht ht' s hs ho k a ak b bk ha hak hb hbk P => c5_orient cs χ hM ht ht' hs ho k ha hak hb hbk P⟩
end Final
end MOPOLY
