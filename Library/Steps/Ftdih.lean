/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanlink
public import Library.Steps.Fanpoly
public import Library.Steps.Fancount

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FTDIH

open F1 F16 F74
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

set_option linter.unusedSectionVars false

section Defs0
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {χ : Bicolouring cs}

/-- the rays of the doubled cluster fan -/
def rays (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Set ((B →₀ ℝ) × (B →₀ ℝ)) :=
  {z | ∃ v : XiVtx B, {v} ∈ Xi cs χ ω k ∧ z = xiRay χ k v}

end Defs0

/-- Let `W` be a finite irreducible Coxeter group with two nodes (so `W = I_2(m)` with `m ≥ 3`). The doubled cluster fan in `V ⊕ iV = ℝ⁴` is the face fan of the convex hull `P` of its rays.
There is a function `f` that is linear on each cone, strictly convex across the cones and has the value 1 at each ray, and `P = {f ≤ 1}`. The rays are the extreme points of `P`, and all rays
have the same norm.

Source: geometry paper, Proposition 5.4.

Hand proof: For n = 2 each cluster has two labels at neighbouring places of the cycle of h+2 levels. So each maximal cone of the fan is spanned by
four rays: two at neighbouring levels in the first copy and two at neighbouring levels in the second copy. Give each ray the value 1, and let f be the
function that is linear on each maximal cone with these values. At a wall in one copy, the two rays that are opposite to each other satisfy a linear
relation with the rays of the wall, with positive coefficients of the two opposite rays. The wall is strictly convex if the sum of the coefficients on
the side of the opposite rays is larger than the sum on the side of the wall. The needed inequality is

sin((j-1) pi/h)/sin(pi/h) < sin(j pi/(h+2))/sin(pi/(h+2)) for 1 <= j <= h+1.

The walls in the other copy follow by the multiplication by zeta. Now use a general lemma on complete fans: if there is a strict margin at each wall,
then f is the maximum of the finitely many linear forms that are equal to f on the maximal cones. So f is strictly convex across the cones, {f <= 1}
is the convex hull of the rays, its faces give the fan, and the rays are its extreme points. The rays are the vectors zeta^k g omega_i; as omega_1 and
omega_2 have the same length for n = 2, all rays have the same length.

The formal route differs from the printed one. The printed proof uses the matrix N and the criterion of Proposition 5.3; the formal proof checks the
walls directly.

Fidelity: Same as printed, for each irreducible Coxeter system with two nodes, so for I_2(h) with h >= 3 and either colouring. Lengths are in the form
of the library, which is a multiple of the printed form. -/
def UNIT_FTDIH : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → Fintype.card B = 2 →
    ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
      FANPOLY.IsFaceFanOf cs χ ω k (convexHull ℝ (rays cs χ ω k)) ∧
      (∃ f, FANPOLY.LinearOnCones cs χ ω k f ∧ FANPOLY.StrictlyConvex cs χ ω k f ∧ (∀ z ∈ rays cs χ ω k, f z = 1) ∧ convexHull ℝ (rays cs χ ω k) = {z | f z ≤ 1}) ∧
      (convexHull ℝ (rays cs χ ω k)).extremePoints ℝ = rays cs χ ω k ∧
      ∃ r : ℝ, 0 < r ∧ ∀ z ∈ rays cs χ ω k, F16.CoxeterMatrix.geometricForm M z.1 z.1 + F16.CoxeterMatrix.geometricForm M z.2 z.2 = r

end FTDIH

namespace FTDIH

/-! ## 1. The two sine sequences -/

/-- `sn φ k = sin (k φ) / sin φ` -/
noncomputable def sn (φ : ℝ) (k : ℤ) : ℝ := Real.sin (k * φ) / Real.sin φ

theorem sn_zero (φ : ℝ) : sn φ 0 = 0 := by simp [sn]

theorem sn_one {φ : ℝ} (h : Real.sin φ ≠ 0) : sn φ 1 = 1 := by simp [sn, h]

theorem sn_neg_one {φ : ℝ} (h : Real.sin φ ≠ 0) : sn φ (-1) = -1 := by simp [sn, h, neg_div]

theorem sn_rec (φ : ℝ) (k : ℤ) : sn φ (k + 1) = 2 * Real.cos φ * sn φ k - sn φ (k - 1) := by
  unfold sn; push_cast
  rw [add_mul, sub_mul, one_mul, Real.sin_add, Real.sin_sub]; ring

theorem sn_norm {φ : ℝ} (h : Real.sin φ ≠ 0) (k : ℤ) : sn φ k ^ 2 + sn φ (k + 1) ^ 2 - 2 * Real.cos φ * sn φ k * sn φ (k + 1) = 1 := by
  unfold sn; push_cast
  rw [add_mul, one_mul, Real.sin_add]
  field_simp
  linear_combination (-(Real.sin (k * φ) ^ 2)) * Real.cos_sq_add_sin_sq φ + Real.sin φ ^ 2 * Real.sin_sq_add_cos_sq (k * φ)

/-- the comparison of the two sequences: `sin((j-1)π/m)/sin(π/m) < sin(jπ/(m+2))/sin(π/(m+2))` for `1 ≤ j ≤ m + 1` -/
theorem sn_lt {m : ℕ} (hm : 3 ≤ m) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ m + 1) : sn (Real.pi / m) ((j : ℤ) - 1) < sn (Real.pi / (m + 2)) j := by
  have hπ := Real.pi_pos
  have hm0 : (0 : ℝ) < m := by positivity
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hθ0 : 0 < Real.pi / ((m : ℝ) + 2) := by positivity
  have hθφ : Real.pi / ((m : ℝ) + 2) < Real.pi / m := div_lt_div_of_pos_left hπ hm0 (by linarith)
  have hφ2 : Real.pi / (m : ℝ) ≤ Real.pi / 2 := div_le_div_of_nonneg_left hπ.le (by norm_num) (by linarith)
  have hsθ : 0 < Real.sin (Real.pi / ((m : ℝ) + 2)) := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hsφ : Real.sin (Real.pi / ((m : ℝ) + 2)) < Real.sin (Real.pi / m) := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hφ2 hθφ
  have key : ∀ i : ℕ, 1 ≤ i → 2 * i ≤ m + 2 → sn (Real.pi / m) ((i : ℤ) - 1) < sn (Real.pi / (m + 2)) i := by
    intro i hi1 hi2
    have hi1' : (1 : ℝ) ≤ i := by exact_mod_cast hi1
    have hi2' : 2 * (i : ℝ) ≤ m + 2 := by exact_mod_cast hi2
    have e1 : ((i : ℝ) - 1) * (Real.pi / m) ≤ i * (Real.pi / (m + 2)) := by
      rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ hm0 (by linarith)]
      nlinarith
    have e2 : (i : ℝ) * (Real.pi / (m + 2)) ≤ Real.pi / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
    have e0 : 0 ≤ ((i : ℝ) - 1) * (Real.pi / m) := mul_nonneg (by linarith) (by positivity)
    have e3 : Real.sin (((i : ℝ) - 1) * (Real.pi / m)) ≤ Real.sin (i * (Real.pi / (m + 2))) := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) e2 e1
    have e4 : 0 < Real.sin (i * (Real.pi / (m + 2))) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
    unfold sn; push_cast
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right e3 (by linarith)) (div_lt_div_of_pos_left e4 hsθ hsφ)
  by_cases h : 2 * j ≤ m + 2
  · exact key j h1 h
  · have h' := key (m + 2 - j) (by omega) (by omega)
    have e1 : sn (Real.pi / m) ((((m + 2 - j : ℕ) : ℤ)) - 1) = sn (Real.pi / m) ((j : ℤ) - 1) := by
      unfold sn; push_cast [Nat.cast_sub (show j ≤ m + 2 by omega)]
      congr 1
      rw [← Real.sin_pi_sub]; congr 1; field_simp; ring
    have e2 : sn (Real.pi / (m + 2)) ((m + 2 - j : ℕ) : ℤ) = sn (Real.pi / (m + 2)) j := by
      unfold sn; push_cast [Nat.cast_sub (show j ≤ m + 2 by omega)]
      congr 1
      rw [← Real.sin_pi_sub]; congr 1; field_simp; ring
    rwa [e1, e2] at h'

theorem sn_nonneg {m : ℕ} (hm : 3 ≤ m) {j : ℕ} (h2 : j ≤ m) : 0 ≤ sn (Real.pi / m) j := by
  have hπ := Real.pi_pos
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hj : (j : ℝ) ≤ m := by exact_mod_cast h2
  unfold sn
  refine div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_) (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_)
  · push_cast; rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  · rw [div_le_iff₀ (by linarith)]; nlinarith

/-! ## 2. The wall relation in a vector space with a pair of vectors -/

section Wall
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- the point `exp(i t θ) x` of `V ⊕ iV` -/
noncomputable def pt (θ : ℝ) (t : ℤ) (x : V) : V × V := (Real.cos (t * θ) • x, Real.sin (t * θ) • x)

/-- the scalar identities of one wall; `a, b` are two successive terms of the first sequence and `p, q` of the second -/
theorem wall_scalars {a b c p q d : ℝ} (n1 : a ^ 2 + b ^ 2 - 2 * c * a * b = 1) (n2 : p ^ 2 + q ^ 2 - 2 * d * p * q = 1) :
    (-(b ^ 2 - q ^ 2) * (b - a * c) * (2 * d * p - q) - (a ^ 2 - p ^ 2) * (2 * c * (b * c - a) - (b - a * c)) * q =
      (q * (2 * c * a - b) - (2 * d * p - q) * b) - (2 * d * a * b - 2 * c * p * q) * (b * c - a) * p) ∧
    (-(b ^ 2 - q ^ 2) * a * (2 * d * p - q) - (a ^ 2 - p ^ 2) * (2 * c * b - a) * q = -(2 * d * a * b - 2 * c * p * q) * b * p) ∧
    ((b ^ 2 - q ^ 2) * (b - a * c) * p + (a ^ 2 - p ^ 2) * (2 * c * (b * c - a) - (b - a * c)) * (2 * d * q - p) =
      (p * (2 * c * b - a) - (2 * d * q - p) * a) * c + (2 * d * a * b - 2 * c * p * q) * (b * c - a) * q) ∧
    ((b ^ 2 - q ^ 2) * a * p + (a ^ 2 - p ^ 2) * (2 * c * b - a) * (2 * d * q - p) =
      (p * (2 * c * b - a) - (2 * d * q - p) * a) + (2 * d * a * b - 2 * c * p * q) * b * q) ∧
    (b ^ 2 - q ^ 2) + (a ^ 2 - p ^ 2) - (q * (2 * c * a - b) - (2 * d * p - q) * b) - (p * (2 * c * b - a) - (2 * d * q - p) * a) - (2 * d * a * b - 2 * c * p * q) =
      (2 * c - 2 * d) * (a - p) * (b - q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (a * c * q - 2 * b * d * p + b * q) * n1 + (q * (a * c - b)) * n2
  · linear_combination (a * q) * n1 - (a * q) * n2
  · linear_combination (-2 * a * c * d * q + a * c * p + b * p) * n1 - (p * (a * c - 2 * b * c ^ 2 + b)) * n2
  · linear_combination (a * (-2 * d * q + p)) * n1 - (p * (a - 2 * b * c)) * n2
  · linear_combination n1 - n2

set_option maxHeartbeats 2000000 in
/-- with the points `u_0 = x_0`, `u_1 = ζ x_1`, `w_k = ζ^(k+1) x_k` there are `D, D' > 0`
and `α, β, κ` with `D w_{j-1} + D' w_{j+1} = α u_0 + β u_1 + κ w_j` and `α + β + κ < D + D'`. -/
theorem wall {m : ℕ} (hm : 3 ≤ m) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ m) {x : ℤ → V} (hx : ∀ k, x (k + 1) = (2 * Real.cos (Real.pi / m)) • x k - x (k - 1)) :
    ∃ D D' α β κ : ℝ, 0 < D ∧ 0 < D' ∧ α + β + κ < D + D' ∧
      D • pt (Real.pi / (m + 2)) j (x (j - 1)) + D' • pt (Real.pi / (m + 2)) (j + 2) (x (j + 1)) =
        α • pt (Real.pi / (m + 2)) 0 (x 0) + β • pt (Real.pi / (m + 2)) 1 (x 1) + κ • pt (Real.pi / (m + 2)) (j + 1) (x j) := by
  have hπ := Real.pi_pos
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hθ0 : 0 < Real.pi / ((m : ℝ) + 2) := by positivity
  have hφ0 : 0 < Real.pi / (m : ℝ) := by positivity
  have hθφ : Real.pi / ((m : ℝ) + 2) < Real.pi / m := div_lt_div_of_pos_left hπ (by linarith) (by linarith)
  have hφ2 : Real.pi / (m : ℝ) < Real.pi := by rw [div_lt_iff₀ (by linarith)]; nlinarith
  have hsθ : Real.sin (Real.pi / ((m : ℝ) + 2)) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)).ne'
  have hsφ : Real.sin (Real.pi / (m : ℝ)) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hφ0 hφ2).ne'
  have hcos : Real.cos (Real.pi / (m : ℝ)) < Real.cos (Real.pi / ((m : ℝ) + 2)) := Real.cos_lt_cos_of_nonneg_of_le_pi hθ0.le hφ2.le hθφ
  have ha := sn_lt hm h1 (by omega)
  have hb := sn_lt hm (j := j + 1) (by omega) (by omega)
  have hp : 0 ≤ sn (Real.pi / m) ((j : ℤ) - 1) := by
    have := sn_nonneg hm (j := j - 1) (by omega); rwa [Nat.cast_sub h1, Nat.cast_one] at this
  have hq := sn_nonneg hm h2
  have n1 := sn_norm hsθ j
  have n2 := sn_norm hsφ ((j : ℤ) - 1)
  rw [show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by push_cast; ring, Nat.cast_succ] at hb
  rw [show (j : ℤ) - 1 + 1 = j by ring] at n2
  -- the vectors through `x_0`, `x_1`
  have hX : ∀ k : ℕ, x ((k : ℤ) - 1) = (-sn (Real.pi / m) ((k : ℤ) - 2)) • x 0 + sn (Real.pi / m) ((k : ℤ) - 1) • x 1 ∧
      x k = (-sn (Real.pi / m) ((k : ℤ) - 1)) • x 0 + sn (Real.pi / m) k • x 1 := by
    intro k
    induction k with
    | zero =>
      have e1 := hx 0
      have e2 := sn_rec (Real.pi / m) (-1)
      rw [show (-1 : ℤ) + 1 = 0 by ring, show (-1 : ℤ) - 1 = 0 - 2 by ring, sn_zero, sn_neg_one hsφ] at e2
      rw [show (0 : ℤ) + 1 = 1 by ring] at e1
      constructor
      · rw [Nat.cast_zero, show (0 : ℤ) - 1 = -1 by ring, sn_neg_one hsφ, e1, show sn (Real.pi / m) (0 - 2) = -(2 * Real.cos (Real.pi / m)) by linarith]
        rw [show (0 : ℤ) - 1 = -1 by ring]; module
      · rw [Nat.cast_zero, show (0 : ℤ) - 1 = -1 by ring, sn_neg_one hsφ, sn_zero]; module
    | succ k ih =>
      rw [Nat.cast_succ, show (k : ℤ) + 1 - 1 = k by ring, show (k : ℤ) + 1 - 2 = k - 1 by ring]
      refine ⟨ih.2, ?_⟩
      have e2 := sn_rec (Real.pi / m) ((k : ℤ) - 1)
      rw [show (k : ℤ) - 1 + 1 = k by ring, show (k : ℤ) - 1 - 1 = k - 2 by ring] at e2
      rw [hx k, ih.1, ih.2, sn_rec, e2]
      module
  obtain ⟨X0, X1⟩ := hX j
  have X2 := (hX (j + 1)).2
  rw [Nat.cast_succ, show (j : ℤ) + 1 - 1 = j by ring] at X2
  have r1 := sn_rec (Real.pi / m) j
  have r2 : sn (Real.pi / m) ((j : ℤ) - 2) = 2 * Real.cos (Real.pi / m) * sn (Real.pi / m) ((j : ℤ) - 1) - sn (Real.pi / m) j := by
    have := sn_rec (Real.pi / m) ((j : ℤ) - 1)
    rw [show (j : ℤ) - 1 + 1 = j by ring, show (j : ℤ) - 1 - 1 = j - 2 by ring] at this; linarith
  have c0 : Real.cos ((j : ℤ) * (Real.pi / (m + 2))) = sn (Real.pi / (m + 2)) (j + 1) - sn (Real.pi / (m + 2)) j * Real.cos (Real.pi / (m + 2)) := by
    unfold sn; push_cast; rw [add_mul, one_mul, Real.sin_add]; field_simp; ring
  have s0 : Real.sin ((j : ℤ) * (Real.pi / (m + 2))) = sn (Real.pi / (m + 2)) j * Real.sin (Real.pi / (m + 2)) := by unfold sn; field_simp
  have s1 : Real.sin (((j : ℤ) + 1 : ℤ) * (Real.pi / (m + 2))) = sn (Real.pi / (m + 2)) (j + 1) * Real.sin (Real.pi / (m + 2)) := by unfold sn; field_simp
  have c1 : Real.cos (((j : ℤ) + 1 : ℤ) * (Real.pi / (m + 2))) = sn (Real.pi / (m + 2)) (j + 1) * Real.cos (Real.pi / (m + 2)) - sn (Real.pi / (m + 2)) j := by
    have e := Real.sin_sq_add_cos_sq (Real.pi / ((m : ℝ) + 2))
    push_cast; rw [add_mul, one_mul, Real.cos_add]
    push_cast at c0 s0
    rw [c0, s0]; linear_combination (-sn (Real.pi / (m + 2)) j) * e
  have s2 : Real.sin (((j : ℤ) + 2 : ℤ) * (Real.pi / (m + 2))) =
      (2 * Real.cos (Real.pi / (m + 2)) * sn (Real.pi / (m + 2)) (j + 1) - sn (Real.pi / (m + 2)) j) * Real.sin (Real.pi / (m + 2)) := by
    have e := sn_rec (Real.pi / (m + 2)) ((j : ℤ) + 1)
    rw [show (j : ℤ) + 1 + 1 = j + 2 by ring, show (j : ℤ) + 1 - 1 = j by ring] at e
    rw [← e]; unfold sn; field_simp
  have c2 : Real.cos (((j : ℤ) + 2 : ℤ) * (Real.pi / (m + 2))) =
      2 * Real.cos (Real.pi / (m + 2)) * (sn (Real.pi / (m + 2)) (j + 1) * Real.cos (Real.pi / (m + 2)) - sn (Real.pi / (m + 2)) j) -
        (sn (Real.pi / (m + 2)) (j + 1) - sn (Real.pi / (m + 2)) j * Real.cos (Real.pi / (m + 2))) := by
    rw [← c1, ← c0]
    push_cast
    rw [show ((j : ℝ) + 2) * (Real.pi / (m + 2)) = (j + 1) * (Real.pi / (m + 2)) + Real.pi / (m + 2) by ring,
      show (j : ℝ) * (Real.pi / (m + 2)) = (j + 1) * (Real.pi / (m + 2)) - Real.pi / (m + 2) by ring, Real.cos_add, Real.cos_sub]; ring
  generalize sn (Real.pi / (m + 2)) (j : ℤ) = a at *
  generalize sn (Real.pi / (m + 2)) ((j : ℤ) + 1) = b at *
  generalize sn (Real.pi / m) ((j : ℤ) - 1) = p at *
  generalize sn (Real.pi / m) (j : ℤ) = q at *
  obtain ⟨E1, E2, E3, E4, E5⟩ := wall_scalars n1 n2
  set c := Real.cos (Real.pi / ((m : ℝ) + 2)) with hc
  set d := Real.cos (Real.pi / (m : ℝ)) with hd
  set z := Real.sin (Real.pi / ((m : ℝ) + 2)) with hz
  refine ⟨b ^ 2 - q ^ 2, a ^ 2 - p ^ 2, q * (2 * c * a - b) - (2 * d * p - q) * b, p * (2 * c * b - a) - (2 * d * q - p) * a, 2 * d * a * b - 2 * c * p * q, by nlinarith, by nlinarith, ?_, ?_⟩
  · have : 0 < (2 * c - 2 * d) * (a - p) * (b - q) := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    linarith
  · unfold pt
    rw [X0, X1, X2, r1, r2, c0, s0, c1, s1, c2, s2]
    simp only [Int.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, Int.cast_one, one_mul, ← hc, ← hz]
    ext1
    · simp only [Prod.fst_add, Prod.smul_fst, smul_add, smul_smul]
      have h0 : ∀ v w : V, ∀ s t s' t' : ℝ, s = s' → t = t' → s • v + t • w = s' • v + t' • w := fun v w s t s' t' h h' => by rw [h, h']
      refine Eq.trans (?_ : _ = (-(b ^ 2 - q ^ 2) * (b - a * c) * (2 * d * p - q) - (a ^ 2 - p ^ 2) * (2 * c * (b * c - a) - (b - a * c)) * q) • x 0 +
        ((b ^ 2 - q ^ 2) * (b - a * c) * p + (a ^ 2 - p ^ 2) * (2 * c * (b * c - a) - (b - a * c)) * (2 * d * q - p)) • x 1) ?_
      · module
      · rw [E1, E3]; module
    · simp only [Prod.snd_add, Prod.smul_snd, smul_add, smul_smul, smul_zero, zero_add]
      refine Eq.trans (?_ : _ = ((-(b ^ 2 - q ^ 2) * a * (2 * d * p - q) - (a ^ 2 - p ^ 2) * (2 * c * b - a) * q) * z) • x 0 +
        (((b ^ 2 - q ^ 2) * a * p + (a ^ 2 - p ^ 2) * (2 * c * b - a) * (2 * d * q - p)) * z) • x 1) ?_
      · module
      · rw [E2, E4]; module

/-- the closed form of a sequence with the recurrence of the second kind -/
theorem closed_form {φ : ℝ} (hs : Real.sin φ ≠ 0) {x : ℤ → V} (hx : ∀ k, x (k + 1) = (2 * Real.cos φ) • x k - x (k - 1)) (k : ℕ) :
    x k = (-sn φ ((k : ℤ) - 1)) • x 0 + sn φ k • x 1 ∧ x ((k : ℤ) + 1) = (-sn φ k) • x 0 + sn φ ((k : ℤ) + 1) • x 1 := by
  induction k with
  | zero => rw [Nat.cast_zero, zero_sub, zero_add, sn_neg_one hs, sn_zero, sn_one hs]; constructor <;> module
  | succ k ih =>
    rw [Nat.cast_succ, show (k : ℤ) + 1 - 1 = k by ring]
    refine ⟨ih.2, ?_⟩
    rw [hx, show (k : ℤ) + 1 - 1 = k by ring, ih.1, ih.2, sn_rec φ ((k : ℤ) + 1), show (k : ℤ) + 1 - 1 = k by ring]
    have e2 := sn_rec φ k
    rw [e2]; module

/-- after `m` steps the sequence changes its sign -/
theorem half_turn {m : ℕ} (hm : 3 ≤ m) {x : ℤ → V} (hx : ∀ k, x (k + 1) = (2 * Real.cos (Real.pi / m)) • x k - x (k - 1)) : x m = -x 0 := by
  have hπ := Real.pi_pos
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hφ2 : Real.pi / (m : ℝ) < Real.pi := by rw [div_lt_iff₀ (by linarith)]; nlinarith
  have hs : Real.sin (Real.pi / (m : ℝ)) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by positivity) hφ2).ne'
  have h := (closed_form hs hx m).1
  have e1 : sn (Real.pi / m) m = 0 := by unfold sn; push_cast; rw [mul_div_cancel₀ _ (by linarith), Real.sin_pi, zero_div]
  have e2 : sn (Real.pi / m) ((m : ℤ) - 1) = 1 := by
    unfold sn; push_cast
    rw [sub_mul, one_mul, mul_div_cancel₀ _ (by linarith), Real.sin_pi_sub, div_self hs]
  rw [h, e1, e2]; module

end Wall

/-! ## 3. From the walls to the whole space: a maximum over the facets -/

section LG
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [DecidableEq ι]

/-- Let `Φ` be a finite family of finite sets of rays, each spanning, with linear forms `L c` that are `1` on the rays of `c`. If for each `c` and `v ∈ c` some `c'` in
the family contains `c` without `v` and has `L c' v < 1`, then for each `x` a set `c` with the largest value `L c x` has `x` in its cone. -/
theorem max_cone (ρ : ι → U) (Φ : Finset (Finset ι)) (hs : ∀ c ∈ Φ, ∀ x, ∃ l : ι → ℝ, x = ∑ a ∈ c, l a • ρ a) (L : Finset ι → U →ₗ[ℝ] ℝ)
    (hL : ∀ c ∈ Φ, ∀ a ∈ c, L c (ρ a) = 1) (wall : ∀ c ∈ Φ, ∀ v ∈ c, ∃ c' ∈ Φ, c.erase v ⊆ c' ∧ L c' (ρ v) < 1) (x : U) {c : Finset ι} (hc : c ∈ Φ)
    (hmax : ∀ c' ∈ Φ, L c' x ≤ L c x) : ∃ l : ι → ℝ, (∀ a ∈ c, 0 ≤ l a) ∧ x = ∑ a ∈ c, l a • ρ a := by
  obtain ⟨l, hl⟩ := hs c hc x
  refine ⟨l, fun v hv => ?_, hl⟩
  by_contra hneg
  obtain ⟨c', hc', hsub, hlt⟩ := wall c hc v hv
  have h1 : ∀ c'' ∈ Φ, L c'' x = ∑ a ∈ c, l a * L c'' (ρ a) := fun c'' _ => by
    rw [hl, map_sum]; exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul]
  have h2 := hmax c' hc'
  have h3 : ∑ a ∈ c.erase v, l a * L c' (ρ a) = ∑ a ∈ c.erase v, l a * L c (ρ a) :=
    Finset.sum_congr rfl fun a ha => by rw [hL c' hc' a (hsub ha), hL c hc a (Finset.mem_of_mem_erase ha)]
  rw [h1 c' hc', h1 c hc, ← Finset.add_sum_erase c _ hv, ← Finset.add_sum_erase c _ hv, hL c hc v hv, h3] at h2
  nlinarith [not_le.1 hneg]

end LG

end FTDIH

namespace FTDIH

open F1 F16 F74
open HXT41 (levIdx)
open HXT190 (gT)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

set_option linter.unusedSectionVars false

/-- the two nodes: `i` is white and `j` is black, and there is no other node -/
structure Two {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (i j : B) : Prop where
  white : χ.colour i = false
  black : χ.colour j = true
  all : ∀ x, x = i ∨ x = j

section Two
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

theorem exists_two (hM : IsIrreducible M) (hB : Fintype.card B = 2) : ∃ i j : B, Two χ i j ∧ 3 ≤ χ.order ∧ M i j = χ.order := by
  obtain ⟨a, b, hab, hu⟩ := Finset.card_eq_two.1 (show (Finset.univ : Finset B).card = 2 from hB)
  have hall : ∀ x, x = a ∨ x = b := fun x => by have := Finset.mem_univ x; rw [hu] at this; simpa using this
  have hadj : (coxeterGraph M).Adj a b := by
    obtain ⟨p⟩ := hM.2.preconnected a b
    cases p with
    | nil => exact absurd rfl hab
    | cons h q => rename_i v; rcases hall v with rfl | rfl
                  · exact absurd rfl h.ne
                  · exact h
  have hne2 : M a b ≠ 2 := by
    have h : a ≠ b ∧ (M a b ≠ 2 ∨ M b a ≠ 2) := hadj
    rcases h.2 with h | h
    · exact h
    · rwa [M.symmetric]
  have hcol : χ.colour a ≠ χ.colour b := by
    intro h
    have hc := χ.comm a b h
    have h2 : (cs.simple a * cs.simple b) ^ 2 = 1 := by rw [hc.mul_pow, cs.simple_sq, cs.simple_sq, one_mul]
    have h3 := orderOf_dvd_of_pow_eq_one h2
    rw [F16.Glue.orderOf_simple_mul_simple] at h3
    have h4 : M a b ≠ 1 := M.off_diagonal a b hab
    have := Nat.le_of_dvd (by norm_num) h3
    have h5 : M a b ≠ 0 := by intro h0; rw [h0] at h3; norm_num at h3
    omega
  have key : ∀ i j : B, Two χ i j → M i j ≠ 2 → 3 ≤ χ.order ∧ M i j = χ.order := by
    intro i j h hn
    have hij : i ≠ j := fun e => by have := h.white; rw [e, h.black] at this; exact absurd this (by decide)
    have hp : ∀ (e : Bool) (x : B), χ.colour x = e → (∀ y, χ.colour y = e → y = x) → χ.prod e = cs.simple x := by
      intro e x hx hy
      have hf : (Finset.univ.filter fun y => χ.colour y = e) = {x} := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]; exact ⟨hy y, fun h => h ▸ hx⟩
      unfold Bicolouring.prod
      exact (Finset.noncommProd_congr hf (fun _ _ => rfl) _).trans (Finset.noncommProd_singleton x cs.simple)
    have p1 := hp true j h.black fun y hy => (h.all y).resolve_left fun e => by rw [e, h.white] at hy; exact absurd hy (by decide)
    have p2 := hp false i h.white fun y hy => (h.all y).resolve_right fun e => by rw [e, h.black] at hy; exact absurd hy (by decide)
    have ho : χ.order = M i j := by unfold Bicolouring.order; rw [p1, p2, F16.Glue.orderOf_simple_mul_simple, M.symmetric]
    have h1 : M i j ≠ 1 := M.off_diagonal i j hij
    have h0 : 0 < χ.order := orderOf_pos _
    omega
  cases ha : χ.colour a <;> cases hb : χ.colour b
  · exact absurd (ha.trans hb.symm) hcol
  · have h : Two χ a b := ⟨ha, hb, hall⟩
    exact ⟨a, b, h, key a b h hne2⟩
  · have h : Two χ b a := ⟨hb, ha, fun x => (hall x).symm⟩
    exact ⟨b, a, h, key b a h (by rwa [M.symmetric])⟩
  · exact absurd (ha.trans hb.symm) hcol

/-- the node of the time `t` -/
def nd (i j : B) (t : ℤ) : B := if t % 2 = 1 then j else i

/-- the weight vector of the time `t` -/
noncomputable def X (ω : B → B →₀ ℝ) (i j : B) (t : ℤ) : B →₀ ℝ := (1 / 2 : ℝ) • ϱ (gT χ t) (ω (nd i j t))

variable {χ} {i j : B} (h2 : Two χ i j) (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

include h2 in
theorem ne2 : i ≠ j := fun e => by have := h2.white; rw [e, h2.black] at this; exact absurd this (by decide)

include h2 hω in
/-- one step on both sides of a weight -/
theorem two_sides {x y : B} (hx : χ.colour x ≠ χ.colour y) (g : W) :
    ϱ g (ω x) + ϱ g (ϱ (χ.prod (χ.colour x)) (ω x)) = (2 * Real.cos (Real.pi / M x y)) • ϱ g (ω y) := by
  have hxy : x ≠ y := fun e => hx (by rw [e])
  have hu : (Finset.univ : Finset B) = {x, y} := by
    ext z; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases h2.all x with rfl | rfl <;> rcases h2.all y with rfl | rfl <;> rcases h2.all z with rfl | rfl <;> simp_all
  have h1 := F44.Orth.prod_weight_eq cs χ hω (b := χ.colour x) (i := x) rfl
  have h3 := FANREAL.expand cs hω (simpleRoot x)
  rw [hu, Finset.sum_pair hxy, F16.Glue.geometricForm_simpleRoot_self, F16.Glue.geometricForm_simpleRoot_simpleRoot, M.symmetric y x] at h3
  rw [← map_add, ← map_smul]
  congr 1
  rw [h1, h3]; module

include h2 hω in
theorem X_rec (t : ℤ) : X cs χ ω i j (t + 1) = (2 * Real.cos (Real.pi / M i j)) • X cs χ ω i j t - X cs χ ω i j (t - 1) := by
  have hsq : ∀ e : Bool, χ.prod e * χ.prod e = 1 := F44.Bridge.prod_mul_self cs χ
  have e1 := HXT190.gT_succ χ t
  have e2 := HXT190.gT_succ χ (t - 1)
  rw [sub_add_cancel] at e2
  rcases Int.emod_two_eq_zero_or_one t with ht | ht
  · have d1 : decide (t % 2 = 1) = false := by rw [ht]; decide
    have d2 : decide ((t - 1) % 2 = 1) = true := by simp; omega
    have n1 : nd i j (t + 1) = j := ite_eq_left (by omega)
    have n0 : nd i j t = i := ite_eq_right (by omega)
    have n2 : nd i j (t - 1) = j := ite_eq_left (by omega)
    rw [d1] at e1; rw [d2] at e2
    have e3 : gT χ (t - 1) = gT χ t * χ.prod true := by rw [e2, mul_assoc, hsq, mul_one]
    have k := two_sides cs h2 hω (x := j) (y := i) (by rw [h2.white, h2.black]; decide) (gT χ t)
    unfold X
    rw [n1, n0, n2, e1, e3, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, F44.Orth.prod_weight_ne cs χ hω (by rw [h2.black]; decide)]
    rw [h2.black, M.symmetric] at k
    rw [smul_comm, ← k]; module
  · have d1 : decide (t % 2 = 1) = true := by rw [ht]; decide
    have d2 : decide ((t - 1) % 2 = 1) = false := by simp; omega
    have n1 : nd i j (t + 1) = i := ite_eq_right (by omega)
    have n0 : nd i j t = j := ite_eq_left ht
    have n2 : nd i j (t - 1) = i := ite_eq_right (by omega)
    rw [d1] at e1; rw [d2] at e2
    have e3 : gT χ (t - 1) = gT χ t * χ.prod false := by rw [e2, mul_assoc, hsq, mul_one]
    have k := two_sides cs h2 hω (x := i) (y := j) (by rw [h2.white, h2.black]; decide) (gT χ t)
    unfold X
    rw [n1, n0, n2, e1, e3, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, F44.Orth.prod_weight_ne cs χ hω (by rw [h2.white]; decide)]
    rw [h2.white] at k
    rw [smul_comm, ← k]; module

theorem X_gam (t : ℤ) : ϱ (χ.prod true * χ.prod false) (X cs χ ω i j t) = X cs χ ω i j (t + 2) := by
  have hn : nd i j (t + 2) = nd i j t := by unfold nd; rw [show (t + 2) % 2 = t % 2 by omega]
  unfold X; rw [hn, map_smul, HXT190.gT_add_two, ← F16.Glue.geometricRepresentation_mul_apply]

theorem X_gam_pow (n t : ℤ) : ϱ ((χ.prod true * χ.prod false) ^ n) (X cs χ ω i j t) = X cs χ ω i j (t + 2 * n) := by
  induction n using Int.induction_on generalizing t with
  | zero => simp
  | succ n ih => rw [zpow_add_one, F16.Glue.geometricRepresentation_mul_apply, X_gam, ih]; congr 1; ring
  | pred n ih =>
    have h := X_gam cs (χ := χ) (ω := ω) (i := i) (j := j) (t - 2)
    rw [sub_add_cancel] at h
    rw [zpow_sub_one, F16.Glue.geometricRepresentation_mul_apply, ← h, F16.Glue.geometricRepresentation_inv_apply_apply, ih]; congr 1; ring

include h2 hω in
/-- the reflection that fixes the vector of the time `t` and exchanges its two neighbours -/
theorem X_refl (t : ℤ) : ∃ v : W, ϱ v (X cs χ ω i j t) = X cs χ ω i j t ∧ ϱ v (X cs χ ω i j (t - 1)) = X cs χ ω i j (t + 1) := by
  have hsq : ∀ e : Bool, χ.prod e * χ.prod e = 1 := F44.Bridge.prod_mul_self cs χ
  have e1 := HXT190.gT_succ χ t
  have e2 := HXT190.gT_succ χ (t - 1)
  rw [sub_add_cancel] at e2
  have key : ∀ (e : Bool), gT χ (t - 1) = gT χ t * χ.prod e → gT χ (t + 1) = gT χ t * χ.prod (!e) → χ.colour (nd i j t) ≠ e → χ.colour (nd i j (t + 1)) ≠ (!e) →
      nd i j (t - 1) = nd i j (t + 1) → ∃ v : W, ϱ v (X cs χ ω i j t) = X cs χ ω i j t ∧ ϱ v (X cs χ ω i j (t - 1)) = X cs χ ω i j (t + 1) := by
    intro e h1 h3 h4 h5 h6
    refine ⟨gT χ t * χ.prod e * (gT χ t)⁻¹, ?_, ?_⟩
    · unfold X
      rw [map_smul, ← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel_right, F16.Glue.geometricRepresentation_mul_apply, F44.Orth.prod_weight_ne cs χ hω h4]
    · unfold X
      rw [map_smul, h1, h3, h6, ← F16.Glue.geometricRepresentation_mul_apply]
      rw [show gT χ t * χ.prod e * (gT χ t)⁻¹ * (gT χ t * χ.prod e) = gT χ t * (χ.prod e * χ.prod e) by group, hsq, mul_one, F16.Glue.geometricRepresentation_mul_apply,
        F44.Orth.prod_weight_ne cs χ hω h5]
  rcases Int.emod_two_eq_zero_or_one t with ht | ht
  · have d1 : decide (t % 2 = 1) = false := by rw [ht]; decide
    have d2 : decide ((t - 1) % 2 = 1) = true := by simp; omega
    have n1 : nd i j (t + 1) = j := ite_eq_left (by omega)
    have n0 : nd i j t = i := ite_eq_right (by omega)
    have n2 : nd i j (t - 1) = j := ite_eq_left (by omega)
    rw [d1] at e1; rw [d2] at e2
    refine key true (by rw [e2, mul_assoc, hsq, mul_one]) e1 ?_ ?_ (n2.trans n1.symm)
    · rw [n0, h2.white]; decide
    · rw [n1, h2.black]; decide
  · have d1 : decide (t % 2 = 1) = true := by rw [ht]; decide
    have d2 : decide ((t - 1) % 2 = 1) = false := by simp; omega
    have n1 : nd i j (t + 1) = i := ite_eq_right (by omega)
    have n0 : nd i j t = j := ite_eq_left ht
    have n2 : nd i j (t - 1) = i := ite_eq_right (by omega)
    rw [d1] at e1; rw [d2] at e2
    refine key false (by rw [e2, mul_assoc, hsq, mul_one]) e1 ?_ ?_ (n2.trans n1.symm)
    · rw [n0, h2.black]; decide
    · rw [n1, h2.white]; decide

include h2 hω in
theorem X_half (h3 : 3 ≤ χ.order) (hm : M i j = χ.order) (t : ℤ) : X cs χ ω i j (t + χ.order) = -X cs χ ω i j t := by
  have h := half_turn h3 (x := fun s => X cs χ ω i j (t + s)) fun k => by
    have := X_rec cs h2 hω (t + k)
    rw [hm] at this
    rw [← add_assoc, this, add_sub_assoc]
  simpa using h

/-! ## labels -/

/-- the label of the level `p` -/
noncomputable def A (χ : Bicolouring cs) (i j : B) (p : ℕ) : B →₀ ℝ := FANPOLY.lab cs χ (p / 2) (nd i j p)

include h2 in
theorem bit_nd (p : ℕ) : 2 * (p / 2) + FANPOLY.bit χ (nd i j p) = p := by
  unfold FANPOLY.bit nd
  split_ifs with h h' h'
  · omega
  · exact absurd h2.black h'
  · exact absurd h2.white (by simp [h'])
  · omega

include h2 hM in
theorem A_lev {p : ℕ} (hp : p ≤ χ.order + 1) : A cs χ i j p ∈ lev χ p := by
  have := FANPOLY.lab_lev cs χ hM (p / 2) (nd i j p) (by rw [bit_nd cs h2]; exact hp)
  rwa [bit_nd cs h2] at this

include h2 hM in
theorem A_idx {p : ℕ} (hp : p ≤ χ.order + 1) : levIdx χ (A cs χ i j p) = p := HXT41.levIdx_eq cs hM χ hp (A_lev cs h2 hM hp)

include h2 hM in
theorem A_ap {p : ℕ} (hp : p ≤ χ.order + 1) : A cs χ i j p ∈ aPos cs := (F44.OptApi.levelsL1_at cs hM χ).1 _ hp (A_lev cs h2 hM hp)

theorem gT_even (m : ℕ) : gT χ (2 * m : ℕ) = (χ.prod true * χ.prod false) ^ m * χ.prod false := by
  have hsq : ∀ e : Bool, χ.prod e * χ.prod e = 1 := F44.Bridge.prod_mul_self cs χ
  induction m with
  | zero =>
    have e := HXT190.gT_succ χ 0
    have e1 : gT χ (0 + 1) = 1 := by norm_num [gT]
    rw [e1, show decide ((0 : ℤ) % 2 = 1) = false by decide] at e
    rw [Nat.mul_zero, Nat.cast_zero, pow_zero, one_mul]
    exact mul_right_cancel (b := χ.prod false) (by rw [← e, hsq])
  | succ m ih => rw [show ((2 * (m + 1) : ℕ) : ℤ) = (2 * m : ℕ) + 2 by push_cast; ring, HXT190.gT_add_two, ih, pow_succ', mul_assoc, mul_assoc, mul_assoc]

theorem gT_odd (m : ℕ) : gT χ (2 * m + 1 : ℕ) = (χ.prod true * χ.prod false) ^ m := by
  induction m with
  | zero => norm_num [gT]
  | succ m ih => rw [show ((2 * (m + 1) + 1 : ℕ) : ℤ) = (2 * m + 1 : ℕ) + 2 by push_cast; ring, HXT190.gT_add_two, ih, pow_succ', mul_assoc]

include h2 hM hω in
theorem lab_eq {p : ℕ} (hp : p ≤ χ.order + 1) {a : B →₀ ℝ} (ha : a ∈ lev χ p) : a = A cs χ i j p ∧ xv χ a = X cs χ ω i j p := by
  rcases Nat.even_or_odd' p with ⟨m, rfl | rfl⟩
  · obtain ⟨x, hx, e1, e2⟩ := HXT42.lev_even cs hM χ hω hp ha
    have hxi : x = i := (h2.all x).resolve_right fun e => by rw [e, h2.black] at hx; exact absurd hx (by decide)
    have hn : nd i j (2 * m : ℕ) = i := ite_eq_right (by push_cast; omega)
    subst hxi
    refine ⟨?_, by unfold X; rw [hn, gT_even, e2]⟩
    unfold A FANPOLY.lab; rw [hn, e1, h2.white, show 2 * m / 2 = m by omega]; rfl
  · obtain ⟨x, hx, e1, e2⟩ := HXT42.lev_odd cs hM χ hω hp ha
    have hxj : x = j := (h2.all x).resolve_left fun e => by rw [e, h2.white] at hx; exact absurd hx (by decide)
    have hn : nd i j (2 * m + 1 : ℕ) = j := ite_eq_left (by push_cast; omega)
    subst hxj
    refine ⟨?_, by unfold X; rw [hn, gT_odd, e2]⟩
    unfold A FANPOLY.lab; rw [hn, e1, h2.black, show (2 * m + 1) / 2 = m by omega]; rfl

include h2 hM hω in
theorem A_xv {p : ℕ} (hp : p ≤ χ.order + 1) : xv χ (A cs χ i j p) = X cs χ ω i j p := (lab_eq cs h2 hM hω hp (A_lev cs h2 hM hp)).2

end Two

end FTDIH

namespace FTDIH

open F1 F16 F74
open HXT41 (levIdx)
open HXT190 (gT)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

set_option linter.unusedSectionVars false

/-- a ridge is in at most two clusters -/
theorem ridge_two {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (g : Finset (B →₀ ℝ))
    (hg : g ∈ gammaC χ) (hc : g.card + 1 = Fintype.card B) : ∃ S1 S2 : Finset (B →₀ ℝ), ∀ f ∈ gammaC χ, g ⊆ f → f.card = Fintype.card B → f = S1 ∨ f = S2 := by
  classical
  obtain ⟨S1, S2, -, hS⟩ := Finset.card_eq_two.1 (F60.gamma_ridge2 cs χ g hg hc)
  refine ⟨S1, S2, fun f h1 h2 h3 => ?_⟩
  have h := Finset.ext_iff.1 hS f
  rw [Finset.mem_filter] at h
  simpa using h.1 ⟨h1, h2, h3⟩

section Two
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {χ : Bicolouring cs}
  {i j : B} (h2 : Two χ i j) (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

/-- two levels are next to each other on the cycle of the `h + 2` levels -/
def Nxt (n p q : ℕ) : Prop := q = p + 1 ∨ p = q + 1 ∨ (p = 0 ∧ q = n + 1) ∨ (p = n + 1 ∧ q = 0)

include h2 hM in
theorem A_inj {p q : ℕ} (hp : p ≤ χ.order + 1) (hq : q ≤ χ.order + 1) (h : A cs χ i j p = A cs χ i j q) : p = q := by
  rw [← A_idx cs h2 hM hp, h, A_idx cs h2 hM hq]

include h2 hM in
theorem compat_nxt {p q : ℕ} (hp : p ≤ χ.order + 1) (hq : q ≤ χ.order + 1) (h : Nxt χ.order p q) : Compat χ (A cs χ i j p) (A cs χ i j q) := by
  have hord := SGINST.two_le_order cs χ hM
  have hne : p ≠ q := by unfold Nxt at h; omega
  have hA : A cs χ i j p ≠ A cs χ i j q := fun e => hne (A_inj cs h2 hM hp hq e)
  have sym : Compat χ (A cs χ i j q) (A cs χ i j p) → Compat χ (A cs χ i j p) (A cs χ i j q) :=
    (F44.Bridge.compat_symm cs hM χ (A_ap cs h2 hM hq) (A_ap cs h2 hM hp) hA.symm).1
  have wrap : ∀ {p q : ℕ}, p = 0 → q = χ.order + 1 → Compat χ (A cs χ i j p) (A cs χ i j q) := by
    rintro p q rfl rfl
    have e0 : A cs χ i j 0 ∈ lev χ 0 := A_lev cs h2 hM (by omega)
    have e1 : A cs χ i j (χ.order + 1) ∈ lev χ (χ.order + 1) := A_lev cs h2 hM le_rfl
    rw [(F44.top_levels cs χ (F44.OptApi.levelsL1_at cs hM χ)).2] at e1
    obtain ⟨y, hy, e1⟩ := e1
    obtain ⟨x, hx, e0⟩ : ∃ x, χ.colour x = false ∧ A cs χ i j 0 = -simpleRoot x := by simpa [lev] using e0
    rw [e0, e1]
    exact F44.Bridge.compat_neg_neg cs hM χ fun e => by rw [e, hy] at hx; exact absurd hx (by decide)
  rcases h with h | h | h | h
  · exact sym (HXT90.compat_of_lev_adj cs hM χ (p := q) (q := p) hq (by omega) (by omega) (A_lev cs h2 hM hq) (A_lev cs h2 hM hp) hA.symm)
  · exact HXT90.compat_of_lev_adj cs hM χ (p := p) (q := q) hp (by omega) (by omega) (A_lev cs h2 hM hp) (A_lev cs h2 hM hq) hA
  · exact wrap h.1 h.2
  · exact sym (wrap h.2 h.1)

include h2 in
theorem card2 : Fintype.card B = 2 := by
  have hu : (Finset.univ : Finset B) = {i, j} := by
    ext z; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]; exact h2.all z
  rw [← Finset.card_univ, hu, Finset.card_pair (ne2 cs h2)]

include h2 hM in
theorem cluster_nxt {p q : ℕ} (hp : p ≤ χ.order + 1) (hq : q ≤ χ.order + 1) (h : Nxt χ.order p q) : IsCluster χ {A cs χ i j p, A cs χ i j q} := by
  have hne : p ≠ q := by unfold Nxt at h; omega
  have hA : A cs χ i j p ≠ A cs χ i j q := fun e => hne (A_inj cs h2 hM hp hq e)
  refine (F76.OneSheet.isCluster_iff cs χ _).2 ⟨(F44.Bridge.mem_gammaC_iff χ _).2 ⟨?_, ?_⟩, by rw [Finset.card_pair hA, card2 cs h2]⟩
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact A_ap cs h2 hM hp
    · rw [Finset.mem_singleton.1 hx]; exact A_ap cs h2 hM hq
  · have h' : Nxt χ.order q p := by unfold Nxt at h ⊢; omega
    intro x hx y hy hxy
    rcases Finset.mem_insert.1 hx with rfl | hx <;> rcases Finset.mem_insert.1 hy with rfl | hy
    · exact absurd rfl hxy
    · rw [Finset.mem_singleton.1 hy]; exact compat_nxt cs h2 hM hp hq h
    · rw [Finset.mem_singleton.1 hx]; exact compat_nxt cs h2 hM hq hp h'
    · exact absurd ((Finset.mem_singleton.1 hx).trans (Finset.mem_singleton.1 hy).symm) hxy

include h2 hM hω in
theorem ap_eq {a : B →₀ ℝ} (ha : a ∈ aPos cs) : ∃ p, p ≤ χ.order + 1 ∧ a = A cs χ i j p := by
  obtain ⟨h1, h3⟩ := HXT41.levIdx_spec cs hM χ ha
  exact ⟨_, h1, (lab_eq cs h2 hM hω h1 h3).1⟩

include h2 hM hω in
/-- the clusters are the pairs of labels at two neighbouring levels -/
theorem cluster_cases {C : Finset (B →₀ ℝ)} (hC : IsCluster χ C) :
    ∃ p q, p ≤ χ.order + 1 ∧ q ≤ χ.order + 1 ∧ Nxt χ.order p q ∧ C = {A cs χ i j p, A cs χ i j q} := by
  classical
  have hord := SGINST.two_le_order cs χ hM
  obtain ⟨hg, hcard⟩ := (F76.OneSheet.isCluster_iff cs χ C).1 hC
  rw [card2 cs h2] at hcard
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hcard
  obtain ⟨hsub, -⟩ := (F44.Bridge.mem_gammaC_iff χ _).1 hg
  obtain ⟨p, hp, rfl⟩ := ap_eq cs h2 hM hω (hsub (Finset.mem_insert_self _ _))
  obtain ⟨q, hq, rfl⟩ := ap_eq cs h2 hM hω (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  refine ⟨p, q, hp, hq, ?_, rfl⟩
  -- the ridge {A p} lies in exactly two clusters; the two neighbours of `p` give two
  have hr : ({A cs χ i j p} : Finset (B →₀ ℝ)) ∈ gammaC χ := (F44.Bridge.mem_gammaC_iff χ _).2
    ⟨fun x hx => by rw [Finset.mem_singleton.1 hx]; exact A_ap cs h2 hM hp, fun x hx y hy hxy => absurd ((Finset.mem_singleton.1 hx).trans (Finset.mem_singleton.1 hy).symm) hxy⟩
  obtain ⟨S1, S2, hSS⟩ := ridge_two cs χ _ hr (by rw [Finset.card_singleton, card2 cs h2])
  have hmem : ∀ r, r ≤ χ.order + 1 → Nxt χ.order p r → ({A cs χ i j p, A cs χ i j r} : Finset (B →₀ ℝ)) ∈ gammaC χ ∧
      ({A cs χ i j p} : Finset (B →₀ ℝ)) ⊆ {A cs χ i j p, A cs χ i j r} ∧ ({A cs χ i j p, A cs χ i j r} : Finset (B →₀ ℝ)).card = Fintype.card B := fun r hr hn => by
    have := (F76.OneSheet.isCluster_iff cs χ _).1 (cluster_nxt cs h2 hM hp hr hn)
    exact ⟨this.1, by simp, this.2⟩
  have hinj : ∀ r r', r ≤ χ.order + 1 → r' ≤ χ.order + 1 → r ≠ p → ({A cs χ i j p, A cs χ i j r} : Finset (B →₀ ℝ)) = {A cs χ i j p, A cs χ i j r'} → r = r' := by
    intro r r' hr hr' hrp e
    have : A cs χ i j r ∈ ({A cs χ i j p, A cs χ i j r'} : Finset (B →₀ ℝ)) := e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.1 this with h | h
    · exact absurd (A_inj cs h2 hM hr hp h) hrp
    · exact A_inj cs h2 hM hr hr' (Finset.mem_singleton.1 h)
  obtain ⟨u, v, hu, hv, hup, hvp, huv, hnu, hnv⟩ : ∃ u v, u ≤ χ.order + 1 ∧ v ≤ χ.order + 1 ∧ u ≠ p ∧ v ≠ p ∧ u ≠ v ∧ Nxt χ.order p u ∧ Nxt χ.order p v := by
    unfold Nxt
    rcases Nat.eq_zero_or_pos p with rfl | hp0
    · exact ⟨1, χ.order + 1, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · by_cases hpn : p = χ.order + 1
      · exact ⟨p - 1, 0, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · exact ⟨p - 1, p + 1, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have mu := hSS _ (hmem u hu hnu).1 (hmem u hu hnu).2.1 (hmem u hu hnu).2.2
  have mv := hSS _ (hmem v hv hnv).1 (hmem v hv hnv).2.1 (hmem v hv hnv).2.2
  have hq' := hSS _ hg (by simp) (by rw [hcard, card2 cs h2])
  have huv' : ({A cs χ i j p, A cs χ i j u} : Finset (B →₀ ℝ)) ≠ {A cs χ i j p, A cs χ i j v} := fun e => huv (hinj u v hu hv hup e)
  have : ({A cs χ i j p, A cs χ i j q} : Finset (B →₀ ℝ)) = {A cs χ i j p, A cs χ i j u} ∨ ({A cs χ i j p, A cs χ i j q} : Finset (B →₀ ℝ)) = {A cs χ i j p, A cs χ i j v} := by
    rcases mu with mu | mu <;> rcases mv with mv | mv <;> rcases hq' with hq' | hq'
    · exact Or.inl (hq'.trans mu.symm)
    · exact absurd (mu.trans mv.symm) huv'
    · exact Or.inl (hq'.trans mu.symm)
    · exact Or.inr (hq'.trans mv.symm)
    · exact Or.inr (hq'.trans mv.symm)
    · exact Or.inl (hq'.trans mu.symm)
    · exact absurd (mu.trans mv.symm) huv'
    · exact Or.inl (hq'.trans mu.symm)
  rcases this with e | e
  · rw [← hinj u q hu hq hup e.symm]; exact hnu
  · rw [← hinj v q hv hq hvp e.symm]; exact hnv

/-! ## lifts: the vertex over the time `T` -/

/-- the vertex of `CPF` over the time `T` on the sheet `u` -/
noncomputable def vt (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (i j : B) (u : W) (T : ℤ) : CPFVtx B :=
  ⟨A cs χ i j (T % ((χ.order : ℤ) + 2)).toNat, ((-1 : ℝ) ^ (T / ((χ.order : ℤ) + 2))) • ϱ u (X cs χ ω i j T)⟩

include h2 hω in
theorem X_lift (h3 : 3 ≤ χ.order) (hm : M i j = χ.order) (n t : ℤ) :
    X cs χ ω i j (t + n * ((χ.order : ℤ) + 2)) = ((-1 : ℝ) ^ n) • X cs χ ω i j (t + 2 * n) := by
  have h : ∀ (n : ℕ) (t : ℤ), X cs χ ω i j (t + n * ((χ.order : ℤ) + 2)) = ((-1 : ℝ) ^ (n : ℤ)) • X cs χ ω i j (t + 2 * n) := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      rw [show t + ((n + 1 : ℕ) : ℤ) * ((χ.order : ℤ) + 2) = (t + ((χ.order : ℤ) + 2)) + n * ((χ.order : ℤ) + 2) by push_cast; ring, ih,
        show t + ((χ.order : ℤ) + 2) + 2 * n = (t + 2 * ((n + 1 : ℕ) : ℤ)) + χ.order by push_cast; ring, X_half cs h2 hω h3 hm, Nat.cast_succ, zpow_add_one₀ (by norm_num)]
      module
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · exact h k t
  · have := h k (t + -(k : ℤ) * ((χ.order : ℤ) + 2) - 2 * k + 2 * k - 0)
    have e := h k (t + -(k : ℤ) * ((χ.order : ℤ) + 2))
    rw [show t + -(k : ℤ) * ((χ.order : ℤ) + 2) + k * ((χ.order : ℤ) + 2) = t by ring] at e
    have e' := h k (t + 2 * (-(k : ℤ)) - k * ((χ.order : ℤ) + 2) + 0)
    rw [show t + 2 * -(k : ℤ) - k * ((χ.order : ℤ) + 2) + 0 + k * ((χ.order : ℤ) + 2) = t + 2 * -(k : ℤ) by ring,
      show t + 2 * -(k : ℤ) - k * ((χ.order : ℤ) + 2) + 0 + 2 * k = t + -(k : ℤ) * ((χ.order : ℤ) + 2) by ring] at e'
    rw [e', smul_smul, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ (by norm_num)), one_smul]

include h2 hM hω in
/-- the point over the time `p + n (h + 2)`, `0 ≤ p ≤ h + 1` -/
theorem vt_eq (h3 : 3 ≤ χ.order) (hm : M i j = χ.order) (u : W) {p : ℕ} (hp : p ≤ χ.order + 1) (n : ℤ) :
    vt cs χ ω i j u (p + n * ((χ.order : ℤ) + 2)) = ⟨A cs χ i j p, ϱ (u * (χ.prod true * χ.prod false) ^ n) (xv χ (A cs χ i j p))⟩ := by
  have hL : (0 : ℤ) < (χ.order : ℤ) + 2 := by positivity
  have e1 : ((p : ℤ) + n * ((χ.order : ℤ) + 2)) % ((χ.order : ℤ) + 2) = p := by
    rw [Int.add_mul_emod_self_right]; exact Int.emod_eq_of_lt (by positivity) (by omega)
  have e2 : ((p : ℤ) + n * ((χ.order : ℤ) + 2)) / ((χ.order : ℤ) + 2) = n := by
    rw [Int.add_mul_ediv_right _ _ hL.ne', Int.ediv_eq_zero_of_lt (by positivity) (by omega), zero_add]
  unfold vt
  rw [e1, e2, X_lift cs h2 hω h3 hm, map_smul, smul_smul, ← mul_zpow, F16.Glue.geometricRepresentation_mul_apply, A_xv cs h2 hM hω hp, X_gam_pow]
  norm_num

include h2 hM hω in
theorem vt_ray (h3 : 3 ≤ χ.order) (hm : M i j = χ.order) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) (b : Bool) (u : W) (T : ℤ) :
    xiRay χ k ⟨b, vt cs χ ω i j u T⟩ = pt (Real.pi / ((χ.order : ℝ) + 2)) (T + if b then 1 else 0) (ϱ u (X cs χ ω i j T)) := by
  have hL : (0 : ℤ) < (χ.order : ℤ) + 2 := by positivity
  have hL' : ((χ.order : ℝ) + 2) ≠ 0 := by positivity
  obtain ⟨p, n, hp, rfl⟩ : ∃ (p : ℕ) (n : ℤ), p ≤ χ.order + 1 ∧ T = p + n * ((χ.order : ℤ) + 2) := by
    refine ⟨(T % ((χ.order : ℤ) + 2)).toNat, T / ((χ.order : ℤ) + 2), ?_, ?_⟩
    · have := Int.emod_lt_of_pos T hL; have := Int.emod_nonneg T hL.ne'; omega
    · rw [Int.toNat_of_nonneg (Int.emod_nonneg T hL.ne'), mul_comm]; exact (Int.emod_add_mul_ediv T _).symm
  have hv : (k (A cs χ i j p)).val = p := by
    rw [HXT41.eq_kDec_of_isDecoration cs hM χ hk _ (A_ap cs h2 hM hp)]
    unfold HXT41.kDec
    rw [A_idx cs h2 hM hp, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hang : ((((p : ℤ) + n * ((χ.order : ℤ) + 2) + if b then 1 else 0 : ℤ)) : ℝ) * (Real.pi / ((χ.order : ℝ) + 2)) =
      Real.pi * ((p : ℝ) + if b then 1 else 0) / ((χ.order : ℝ) + 2) + n * Real.pi := by
    cases b <;> · push_cast; field_simp; ring
  rw [vt_eq cs h2 hM hω h3 hm u hp]
  unfold xiRay xiAngle pt
  rw [hang, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi, X_lift cs h2 hω h3 hm]
  simp only [hv]
  rw [F16.Glue.geometricRepresentation_mul_apply, A_xv cs h2 hM hω hp, X_gam_pow, map_smul, smul_smul, smul_smul]
  have e : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_zpow]; norm_num
  rw [mul_right_comm, e, one_mul, mul_right_comm, e, one_mul]

end Two

end FTDIH

namespace FTDIH

open F1 F16 F74
open HXT41 (levIdx)
open HXT190 (gT)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

set_option linter.unusedSectionVars false

section Rot
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- multiplication by `exp(i a)` on `V ⊕ iV` -/
noncomputable def rot (a : ℝ) : V × V →ₗ[ℝ] V × V where
  toFun z := (Real.cos a • z.1 - Real.sin a • z.2, Real.sin a • z.1 + Real.cos a • z.2)
  map_add' z w := by ext1 <;> simp only [Prod.fst_add, Prod.snd_add] <;> module
  map_smul' r z := by ext1 <;> simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply] <;> module

theorem pt_shift (θ : ℝ) (t s : ℤ) (v : V) : pt θ (t + s) v = rot (t * θ) (pt θ s v) := by
  unfold pt rot; push_cast
  simp only [LinearMap.coe_mk, AddHom.coe_mk, add_mul, Real.cos_add, Real.sin_add]
  ext1 <;> module

theorem pt_neg (θ : ℝ) (t : ℤ) (v : V) : pt θ t (-v) = -pt θ t v := by unfold pt; ext1 <;> simp

theorem pt_half {n : ℕ} (t : ℤ) (v : V) : pt (Real.pi / ((n : ℝ) + 2)) (t + (n + 2)) v = -pt (Real.pi / ((n : ℝ) + 2)) t v := by
  have h : ((t + ((n : ℤ) + 2) : ℤ) : ℝ) * (Real.pi / ((n : ℝ) + 2)) = t * (Real.pi / ((n : ℝ) + 2)) + Real.pi := by push_cast; field_simp
  unfold pt; rw [h, Real.cos_add_pi, Real.sin_add_pi]; ext1 <;> simp

theorem pt_sum (θ : ℝ) (t : ℤ) (v : V) : pt θ (t - 1) v + pt θ (t + 1) v = (2 * Real.cos θ) • pt θ t v := by
  unfold pt; push_cast
  rw [sub_mul, add_mul, one_mul, Real.cos_sub, Real.cos_add, Real.sin_sub, Real.sin_add]
  ext1 <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] <;> module

set_option maxHeartbeats 2000000 in
/-- the points at its two neighbours -/
theorem wall_cycle {n : ℕ} (hn : 3 ≤ n) {x : ℤ → V} (hx : ∀ k, x (k + 1) = (2 * Real.cos (Real.pi / n)) • x k - x (k - 1)) {k k1 k2 : ℕ} (hk : k ≤ n + 1)
    (h1 : k1 ≤ n + 1) (h2 : k2 ≤ n + 1) (n1 : Nxt n k k1) (n2 : Nxt n k k2) (h12 : k1 ≠ k2) :
    ∃ D D' α β κ : ℝ, 0 < D ∧ 0 < D' ∧ α + β + κ < D + D' ∧
      D • pt (Real.pi / (n + 2)) (k1 + 1) (x k1) + D' • pt (Real.pi / (n + 2)) (k2 + 1) (x k2) =
        α • pt (Real.pi / (n + 2)) 0 (x 0) + β • pt (Real.pi / (n + 2)) 1 (x 1) + κ • pt (Real.pi / (n + 2)) (k + 1) (x k) := by
  have hπ := Real.pi_pos
  have hcos : Real.cos (Real.pi / ((n : ℝ) + 2)) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (div_le_self hπ.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])) (by positivity)
  have hturn : ∀ s, x (s + n) = -x s := fun s => by
    have := half_turn hn (x := fun r => x (s + r)) fun k => by simp only [← add_assoc, hx, add_sub_assoc]
    simpa using this
  -- the unordered form
  have key : ∀ k1 k2 : ℕ, ((k = 0 ∧ k1 = n + 1 ∧ k2 = 1) ∨ (k = n + 1 ∧ k1 = n ∧ k2 = 0) ∨ (1 ≤ k ∧ k ≤ n ∧ k1 + 1 = k ∧ k2 = k + 1)) → ∃ D D' α β κ : ℝ, 0 < D ∧ 0 < D' ∧ α + β + κ < D + D' ∧
      D • pt (Real.pi / (n + 2)) (k1 + 1) (x k1) + D' • pt (Real.pi / (n + 2)) (k2 + 1) (x k2) =
        α • pt (Real.pi / (n + 2)) 0 (x 0) + β • pt (Real.pi / (n + 2)) 1 (x 1) + κ • pt (Real.pi / (n + 2)) (k + 1) (x k) := by
    rintro k1 k2 (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨hk1, hk2, e1, rfl⟩)
    · refine ⟨1, 1, 0, 2 * Real.cos (Real.pi / (n + 2)), 0, one_pos, one_pos, by linarith, ?_⟩
      have e1 : x ((n + 1 : ℕ) : ℤ) = -x 1 := by rw [← hturn]; congr 1; push_cast; ring
      have e2 : pt (Real.pi / ((n : ℝ) + 2)) (((n + 1 : ℕ) : ℤ) + 1) (x ((n + 1 : ℕ) : ℤ)) = pt (Real.pi / ((n : ℝ) + 2)) (1 - 1) (x 1) := by
        rw [e1, pt_neg, show ((n + 1 : ℕ) : ℤ) + 1 = (1 - 1) + (n + 2) by push_cast; ring, pt_half, neg_neg]
      rw [e2, one_smul, one_smul, Nat.cast_one, pt_sum, zero_smul, zero_smul, zero_add, add_zero]
    · refine ⟨1, 1, 2 * Real.cos (Real.pi / (k1 + 2)), 0, 0, one_pos, one_pos, by linarith, ?_⟩
      have e1 : x (k1 : ℤ) = -x 0 := by rw [← hturn, zero_add]
      have e2 : pt (Real.pi / ((k1 : ℝ) + 2)) ((k1 : ℤ) + 1) (x (k1 : ℤ)) = pt (Real.pi / ((k1 : ℝ) + 2)) (0 - 1) (x 0) := by
        rw [e1, pt_neg, show (k1 : ℤ) + 1 = (0 - 1) + (k1 + 2) by ring, pt_half, neg_neg]
      rw [e2, one_smul, one_smul, Nat.cast_zero, pt_sum, zero_smul, zero_smul, add_zero, add_zero]
    · obtain ⟨D, D', α, β, κ, a1, a2, a3, a4⟩ := wall hn hk1 hk2 hx
      refine ⟨D, D', α, β, κ, a1, a2, a3, ?_⟩
      rw [← a4, show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring, show (k1 : ℤ) = (k : ℤ) - 1 by omega, sub_add_cancel, add_assoc]; norm_num
  have hcase : ((k = 0 ∧ k1 = n + 1 ∧ k2 = 1) ∨ (k = n + 1 ∧ k1 = n ∧ k2 = 0) ∨ (1 ≤ k ∧ k ≤ n ∧ k1 + 1 = k ∧ k2 = k + 1)) ∨
      ((k = 0 ∧ k2 = n + 1 ∧ k1 = 1) ∨ (k = n + 1 ∧ k2 = n ∧ k1 = 0) ∨ (1 ≤ k ∧ k ≤ n ∧ k2 + 1 = k ∧ k1 = k + 1)) := by
    unfold Nxt at n1 n2; omega
  rcases hcase with h | h
  · exact key k1 k2 h
  · obtain ⟨D, D', α, β, κ, a1, a2, a3, a4⟩ := key k2 k1 h
    exact ⟨D', D, α, β, κ, a2, a1, by linarith, by rw [add_comm, a4]⟩

end Rot

end FTDIH

namespace FTDIH

open F1 F16 F74
open HXT41 (levIdx)
open HXT190 (gT)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

set_option linter.unusedSectionVars false

section Two
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {χ : Bicolouring cs}
  {i j : B} (h2 : Two χ i j) (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (h3 : 3 ≤ χ.order) (hm : M i j = χ.order)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

theorem split_time (T : ℤ) (n : ℕ) : ∃ (p : ℕ) (m : ℤ), p ≤ n + 1 ∧ T = p + m * ((n : ℤ) + 2) := by
  have hL : (0 : ℤ) < (n : ℤ) + 2 := by positivity
  refine ⟨(T % ((n : ℤ) + 2)).toNat, T / ((n : ℤ) + 2), ?_, ?_⟩
  · have := Int.emod_lt_of_pos T hL; have := Int.emod_nonneg T hL.ne'; omega
  · rw [Int.toNat_of_nonneg (Int.emod_nonneg T hL.ne'), mul_comm]; exact (Int.emod_add_mul_ediv T _).symm

include h2 hω h3 hm in
theorem X_top : X cs χ ω i j ((χ.order + 1 : ℕ) : ℤ) = -X cs χ ω i j 1 := by
  rw [← X_half cs h2 hω h3 hm]; congr 1; push_cast; ring

include h2 hM hω h3 hm in
/-- the vertices over two neighbouring times are the vertices of a facet of `CPF` -/
theorem pair_facet (u : W) {T T' : ℤ} (h : T' = T + 1 ∨ T' = T + (χ.order + 1)) : ({vt cs χ ω i j u T, vt cs χ ω i j u T'} : Finset (CPFVtx B)) ∈ F1.facets (cpf cs χ) := by
  classical
  rw [F74.Act.mem_facets_cpf_iff]
  have key : ∀ (p q : ℕ) (m m' : ℤ) (u' : W), p ≤ χ.order + 1 → q ≤ χ.order + 1 → Nxt χ.order p q →
      ϱ u' (X cs χ ω i j p) = ϱ (u * (χ.prod true * χ.prod false) ^ m) (X cs χ ω i j p) → ϱ u' (X cs χ ω i j q) = ϱ (u * (χ.prod true * χ.prod false) ^ m') (X cs χ ω i j q) →
      ∃ C, IsCluster χ C ∧ ∃ v : W, ({vt cs χ ω i j u (p + m * ((χ.order : ℤ) + 2)), vt cs χ ω i j u (q + m' * ((χ.order : ℤ) + 2))} : Finset (CPFVtx B)) =
        C.image (fun a => (⟨a, ϱ v (xv χ a)⟩ : CPFVtx B)) := by
    intro p q m m' u' hp hq hn e1 e2
    refine ⟨_, cluster_nxt cs h2 hM hp hq hn, u', ?_⟩
    rw [Finset.image_insert, Finset.image_singleton, vt_eq cs h2 hM hω h3 hm u hp, vt_eq cs h2 hM hω h3 hm u hq, A_xv cs h2 hM hω hp, A_xv cs h2 hM hω hq, e1, e2]
  obtain ⟨p, m, hp, rfl⟩ := split_time T χ.order
  have gam : ∀ (r : ℤ), ϱ (u * (χ.prod true * χ.prod false) ^ (m + 1)) (X cs χ ω i j r) = ϱ (u * (χ.prod true * χ.prod false) ^ m) (X cs χ ω i j (r + 2)) := fun r => by
    rw [zpow_add_one, ← mul_assoc, F16.Glue.geometricRepresentation_mul_apply _ _ (χ.prod true * χ.prod false), X_gam]
  rcases h with rfl | rfl
  · by_cases hp' : p = χ.order + 1
    · subst hp'
      obtain ⟨v, v1, v2⟩ := X_refl cs h2 hω 1
      have := key (χ.order + 1) 0 m (m + 1) (u * (χ.prod true * χ.prod false) ^ m * v) le_rfl (by omega) (by unfold Nxt; omega)
        (by rw [F16.Glue.geometricRepresentation_mul_apply _ _ v, X_top cs h2 hω h3 hm, map_neg, v1])
        (by rw [F16.Glue.geometricRepresentation_mul_apply _ _ v, gam]; exact congrArg _ (by simpa using v2))
      rwa [show ((χ.order + 1 : ℕ) : ℤ) + m * ((χ.order : ℤ) + 2) + 1 = ((0 : ℕ) : ℤ) + (m + 1) * ((χ.order : ℤ) + 2) by push_cast; ring]
    · have := key p (p + 1) m m (u * (χ.prod true * χ.prod false) ^ m) hp (by omega) (by unfold Nxt; omega) rfl rfl
      rwa [show (p : ℤ) + m * ((χ.order : ℤ) + 2) + 1 = ((p + 1 : ℕ) : ℤ) + m * ((χ.order : ℤ) + 2) by push_cast; ring]
  · by_cases hp' : p = 0
    · subst hp'
      have := key 0 (χ.order + 1) m m (u * (χ.prod true * χ.prod false) ^ m) hp le_rfl (by unfold Nxt; omega) rfl rfl
      rwa [show ((0 : ℕ) : ℤ) + m * ((χ.order : ℤ) + 2) + (χ.order + 1) = ((χ.order + 1 : ℕ) : ℤ) + m * ((χ.order : ℤ) + 2) by push_cast; ring]
    · obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
      obtain ⟨v, v1, v2⟩ := X_refl cs h2 hω ((r + 1 : ℕ) : ℤ)
      have := key (r + 1) r m (m + 1) (u * (χ.prod true * χ.prod false) ^ m * v) hp (by omega) (by unfold Nxt; omega)
        (by rw [F16.Glue.geometricRepresentation_mul_apply _ _ v, v1])
        (by
          rw [F16.Glue.geometricRepresentation_mul_apply _ _ v, gam]; congr 1
          rw [show ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) by push_cast; ring, show ((r + 1 : ℕ) : ℤ) + 1 = (r : ℤ) + 2 by push_cast; ring] at v2; exact v2)
      rwa [show ((r + 1 : ℕ) : ℤ) + m * ((χ.order : ℤ) + 2) + (χ.order + 1) = (r : ℤ) + (m + 1) * ((χ.order : ℤ) + 2) by push_cast; ring]

include h2 hω h3 hm in
theorem lft_X (n t : ℤ) : FANLINK.lft χ n (X cs χ ω i j t) = X cs χ ω i j (t + n * ((χ.order : ℤ) + 2)) := by
  unfold FANLINK.lft; rw [X_gam_pow, X_lift cs h2 hω h3 hm]

include h2 hM hω h3 hm in
/-- the pair rule for a vertex over the time `S` in the first copy and a vertex of the level `q` in the second copy -/
theorem link_iff {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) (u : W) {S : ℤ} {q : ℕ} (hq : q ≤ χ.order + 1) (m : ℤ)
    {y : B →₀ ℝ} (hy : ∃ g : W, y = ϱ g (xv χ (A cs χ i j q))) (h1 : -1 ≤ q + m * ((χ.order : ℤ) + 2) - S) (h4 : q + m * ((χ.order : ℤ) + 2) - S ≤ χ.order + 1) :
    mixedAdj cs χ ω k (vt cs χ ω i j u S) ⟨A cs χ i j q, y⟩ ↔
      ∃ g : W, ϱ g (X cs χ ω i j S) = ϱ u (X cs χ ω i j S) ∧ ϱ g (X cs χ ω i j (q + m * ((χ.order : ℤ) + 2))) = ((-1 : ℝ) ^ m) • y := by
  obtain ⟨p, n, hp, rfl⟩ := split_time S χ.order
  have h := (FANLINK.unitProof_FANLINK B W M cs hM χ ω hω k hk _ (A_ap cs h2 hM hp) _ (A_ap cs h2 hM hq)).2
    (ϱ (u * (χ.prod true * χ.prod false) ^ n) (xv χ (A cs χ i j p))) y ⟨_, rfl⟩ hy n m
  unfold FANLINK.time at h
  rw [A_idx cs h2 hM hp, A_idx cs h2 hM hq] at h
  rw [vt_eq cs h2 hM hω h3 hm u hp, h h1 h4, A_xv cs h2 hM hω hp, A_xv cs h2 hM hω hq, lft_X cs h2 hω h3 hm, lft_X cs h2 hω h3 hm, X_lift cs h2 hω h3 hm n p, map_smul (ϱ u),
    ← X_gam_pow, F16.Glue.geometricRepresentation_mul_apply]

/-- the facet of the doubled fan with the two neighbouring times `t, t+1` in the first copy and `T, T'` in the second copy -/
noncomputable def fct (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (i j : B) (u : W) (t T T' : ℤ) : Finset (XiVtx B) :=
  {⟨false, vt cs χ ω i j u t⟩, ⟨false, vt cs χ ω i j u (t + 1)⟩, ⟨true, vt cs χ ω i j u T⟩, ⟨true, vt cs χ ω i j u T'⟩}

theorem fct_eq (u : W) (t T T' : ℤ) : fct cs χ ω i j u t T T' =
    ({vt cs χ ω i j u t, vt cs χ ω i j u (t + 1)} : Finset (CPFVtx B)).image (XiVtx.mk false) ∪ ({vt cs χ ω i j u T, vt cs χ ω i j u T'} : Finset (CPFVtx B)).image (XiVtx.mk true) := by
  unfold fct; rw [Finset.image_insert, Finset.image_singleton, Finset.image_insert, Finset.image_singleton, Finset.insert_union, Finset.singleton_union]

theorem fct_swap (u : W) (t T T' : ℤ) : fct cs χ ω i j u t T T' = fct cs χ ω i j u t T' T := by
  rw [fct_eq, fct_eq, Finset.pair_comm (vt cs χ ω i j u T)]

include h2 hM hω h3 hm in
/-- every pair of neighbouring times in the window gives a facet -/
theorem fct_mem {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) (u : W) {t T T' : ℤ} (h1 : t ≤ T) (h4 : T' ≤ t + (χ.order + 1))
    (h : T' = T + 1 ∨ T' = T + (χ.order + 1)) : fct cs χ ω i j u t T T' ∈ xiFacets cs χ ω k := by
  classical
  have link : ∀ S T : ℤ, -1 ≤ T - S → T - S ≤ χ.order + 1 → mixedAdj cs χ ω k (vt cs χ ω i j u S) (vt cs χ ω i j u T) := by
    intro S T e1 e2
    obtain ⟨q, m, hq, rfl⟩ := split_time T χ.order
    rw [vt_eq cs h2 hM hω h3 hm u hq, link_iff cs h2 hM hω h3 hm hk u hq m ⟨_, rfl⟩ e1 e2]
    refine ⟨u, rfl, ?_⟩
    rw [X_lift cs h2 hω h3 hm m q, map_smul, ← X_gam_pow, F16.Glue.geometricRepresentation_mul_apply, A_xv cs h2 hM hω hq]
  unfold xiFacets
  refine Finset.mem_image.2 ⟨({vt cs χ ω i j u t, vt cs χ ω i j u (t + 1)}, {vt cs χ ω i j u T, vt cs χ ω i j u T'}), Finset.mem_filter.2 ⟨Finset.mem_product.2
    ⟨pair_facet cs h2 hM hω h3 hm u (Or.inl rfl), pair_facet cs h2 hM hω h3 hm u h⟩, ?_⟩, (fct_eq cs u t T T').symm⟩
  intro v hv w hw
  have hT : t ≤ T' ∧ T ≤ t + (χ.order + 1) := by omega
  rcases Finset.mem_insert.1 hv with rfl | hv <;> rcases Finset.mem_insert.1 hw with rfl | hw
  · exact link _ _ (by omega) (by omega)
  · rw [Finset.mem_singleton.1 hw]; exact link _ _ (by omega) (by omega)
  · rw [Finset.mem_singleton.1 hv]; exact link _ _ (by omega) (by omega)
  · rw [Finset.mem_singleton.1 hv, Finset.mem_singleton.1 hw]; exact link _ _ (by omega) (by omega)

include h2 hω in
/-- a vector is given by its products with two neighbouring vectors -/
theorem orth_two {y : B →₀ ℝ} {s : ℤ} (h0 : F16.CoxeterMatrix.geometricForm M y (X cs χ ω i j s) = 0) (h1 : F16.CoxeterMatrix.geometricForm M y (X cs χ ω i j (s + 1)) = 0) : y = 0 := by
  have hrec := X_rec cs h2 hω
  have up : ∀ n : ℕ, F16.CoxeterMatrix.geometricForm M y (X cs χ ω i j (s + n)) = 0 ∧ F16.CoxeterMatrix.geometricForm M y (X cs χ ω i j (s + n + 1)) = 0 := by
    intro n
    induction n with
    | zero => simpa using ⟨h0, h1⟩
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      refine ⟨ih.2, ?_⟩
      rw [hrec, map_sub, map_smul, ih.2, add_sub_cancel_right, ih.1]; simp
  have dn : ∀ n : ℕ, F16.CoxeterMatrix.geometricForm M y (X cs χ ω i j (s - n)) = 0 ∧ F16.CoxeterMatrix.geometricForm M y (X cs χ ω i j (s - n + 1)) = 0 := by
    intro n
    induction n with
    | zero => simpa using ⟨h0, h1⟩
    | succ n ih =>
      have e := hrec (s - n)
      rw [Nat.cast_succ, show s - ((n : ℤ) + 1) = s - n - 1 by ring, sub_add_cancel]
      refine ⟨?_, ih.1⟩
      have e' : X cs χ ω i j (s - n - 1) = (2 * Real.cos (Real.pi / M i j)) • X cs χ ω i j (s - n) - X cs χ ω i j (s - n + 1) := by rw [e]; abel
      rw [e', map_sub, map_smul, ih.1, ih.2]; simp
  have all : ∀ t, F16.CoxeterMatrix.geometricForm M y (X cs χ ω i j t) = 0 := fun t => by
    rcases le_total s t with h | h
    · have := (up (t - s).toNat).1; rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel] at this
    · have := (dn (s - t).toNat).1; rwa [Int.toNat_of_nonneg (by omega), sub_sub_cancel] at this
  have e1 := all 1
  have e2 := all 2
  have g1 : gT χ 1 = 1 := by norm_num [gT]
  have g2 : gT χ 2 = χ.prod true := by
    have := HXT190.gT_succ χ 1
    rw [g1, one_mul, show (1 : ℤ) + 1 = 2 by norm_num, show decide ((1 : ℤ) % 2 = 1) = true by decide] at this; exact this
  have n1 : nd i j 1 = j := ite_eq_left (by norm_num)
  have n2 : nd i j 2 = i := ite_eq_right (by norm_num)
  unfold X at e1 e2
  rw [g1, n1, map_one, Module.End.one_apply, map_smul, smul_eq_mul] at e1
  rw [g2, n2, F44.Orth.prod_weight_ne cs χ hω (by rw [h2.white]; decide), map_smul, smul_eq_mul] at e2
  have hω' : ∀ i j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0 := hω
  have coord : ∀ x, F16.CoxeterMatrix.geometricForm M y (ω x) = y x := fun x => by
    rw [F72.Prim.form_expand]; simp [hω']
  rw [coord] at e1 e2
  ext x
  rcases h2.all x with rfl | rfl
  · simpa using e2
  · simpa using e1

include h2 hω in
/-- the two links of a vertex give one sheet -/
theorem one_sheet {u g g' : W} {s : ℤ} {z w : B →₀ ℝ} (a1 : ϱ g (X cs χ ω i j s) = ϱ u (X cs χ ω i j s)) (a2 : ϱ g z = w)
    (b1 : ϱ g' (X cs χ ω i j (s + 1)) = ϱ u (X cs χ ω i j (s + 1))) (b2 : ϱ g' z = w) : w = ϱ u z := by
  have h : ∀ (g : W) (r : ℤ), ϱ g (X cs χ ω i j r) = ϱ u (X cs χ ω i j r) → ϱ g z = w → F16.CoxeterMatrix.geometricForm M (ϱ u⁻¹ w - z) (X cs χ ω i j r) = 0 := by
    intro g r e1 e2
    have e3 : F16.CoxeterMatrix.geometricForm M (ϱ u⁻¹ w) (X cs χ ω i j r) = F16.CoxeterMatrix.geometricForm M z (X cs χ ω i j r) := by
      rw [← F16.Glue.geometricForm_geometricRepresentation cs u, ← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel, F16.Glue.geometricRepresentation_one_apply, ← e1, ← e2,
        F16.Glue.geometricForm_geometricRepresentation]
    rw [map_sub, LinearMap.sub_apply, e3, sub_self]
  have h0 := orth_two cs h2 hω (h g s a1 a2) (h g' (s + 1) b1 b2)
  rw [← sub_eq_zero.1 h0, ← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel, F16.Glue.geometricRepresentation_one_apply]

include h2 hM hω h3 hm in
/-- every facet of the rank two fan is one of the sets `fct` -/
theorem fct_all {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {c : Finset (XiVtx B)} (hc : c ∈ xiFacets cs χ ω k) :
    ∃ (u : W) (t T T' : ℤ), t ≤ T ∧ T' ≤ t + (χ.order + 1) ∧ (T' = T + 1 ∨ T' = T + (χ.order + 1)) ∧ c = fct cs χ ω i j u t T T' := by
  classical
  unfold xiFacets at hc
  obtain ⟨⟨s, s'⟩, hp, rfl⟩ := Finset.mem_image.1 hc
  obtain ⟨hp', hadj⟩ := Finset.mem_filter.1 hp
  obtain ⟨hs, hs'⟩ := Finset.mem_product.1 hp'
  rw [F74.Act.mem_facets_cpf_iff] at hs hs'
  dsimp only at hs hs' hadj ⊢
  -- the first copy
  obtain ⟨u, t, hst⟩ : ∃ (u : W) (t : ℤ), s = {vt cs χ ω i j u t, vt cs χ ω i j u (t + 1)} := by
    obtain ⟨C, hC, u0, hs⟩ := hs
    obtain ⟨p, q, hp, hq, hn, rfl⟩ := cluster_cases cs h2 hM hω hC
    rw [Finset.image_insert, Finset.image_singleton] at hs
    have key : ∀ p q : ℕ, p ≤ χ.order + 1 → q ≤ χ.order + 1 → (q = p + 1 ∨ (p = χ.order + 1 ∧ q = 0)) →
        ∃ (u : W) (t : ℤ), ({⟨A cs χ i j p, ϱ u0 (xv χ (A cs χ i j p))⟩, ⟨A cs χ i j q, ϱ u0 (xv χ (A cs χ i j q))⟩} : Finset (CPFVtx B)) =
          {vt cs χ ω i j u t, vt cs χ ω i j u (t + 1)} := by
      intro p q hp hq h
      rcases h with rfl | ⟨rfl, rfl⟩
      · refine ⟨u0, p, ?_⟩
        have e1 := vt_eq cs h2 hM hω h3 hm u0 hp 0
        have e2 := vt_eq cs h2 hM hω h3 hm u0 hq 0
        rw [zero_mul, add_zero, zpow_zero, mul_one] at e1 e2
        rw [e1, ← e2, Nat.cast_succ]
      · obtain ⟨v, v1, v2⟩ := X_refl cs h2 hω 1
        have v1' : ϱ v⁻¹ (X cs χ ω i j 1) = X cs χ ω i j 1 := by conv_lhs => rw [← v1, F16.Glue.geometricRepresentation_inv_apply_apply]
        have v2' : ϱ v⁻¹ (X cs χ ω i j 2) = X cs χ ω i j 0 := by
          rw [show (1 : ℤ) + 1 = 2 by norm_num, show (1 : ℤ) - 1 = 0 by norm_num] at v2
          rw [← v2, F16.Glue.geometricRepresentation_inv_apply_apply]
        refine ⟨u0 * v⁻¹, (χ.order + 1 : ℕ), ?_⟩
        have e1 := vt_eq cs h2 hM hω h3 hm (u0 * v⁻¹) hp 0
        have e2 := vt_eq cs h2 hM hω h3 hm (u0 * v⁻¹) hq 1
        rw [zero_mul, add_zero, zpow_zero, mul_one] at e1
        rw [one_mul, zpow_one] at e2
        rw [e1, show ((χ.order + 1 : ℕ) : ℤ) + 1 = ((0 : ℕ) : ℤ) + ((χ.order : ℤ) + 2) by push_cast; ring, e2, A_xv cs h2 hM hω hp, A_xv cs h2 hM hω hq,
          F16.Glue.geometricRepresentation_mul_apply _ (u0 * v⁻¹), X_gam, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, X_top cs h2 hω h3 hm, map_neg (ϱ v⁻¹), v1',
          Nat.cast_zero, zero_add, v2']
    have hcase : (q = p + 1 ∨ (p = χ.order + 1 ∧ q = 0)) ∨ (p = q + 1 ∨ (q = χ.order + 1 ∧ p = 0)) := by unfold Nxt at hn; omega
    rcases hcase with h | h
    · rw [hs]; exact key p q hp hq h
    · rw [hs, Finset.pair_comm]; exact key q p hq hp h
  obtain ⟨t0, n0, ht0, rfl⟩ := split_time t χ.order
  -- the second copy
  obtain ⟨D, hD, u2, hs'⟩ := hs'
  obtain ⟨p, q, hp, hq, hn, rfl⟩ := cluster_cases cs h2 hM hω hD
  rw [Finset.image_insert, Finset.image_singleton] at hs'
  have lift : ∀ r : ℕ, r ≤ χ.order + 1 → (⟨A cs χ i j r, ϱ u2 (xv χ (A cs χ i j r))⟩ : CPFVtx B) ∈ s' → ∀ m : ℤ,
      t0 + n0 * ((χ.order : ℤ) + 2) ≤ r + m * ((χ.order : ℤ) + 2) → r + m * ((χ.order : ℤ) + 2) ≤ t0 + n0 * ((χ.order : ℤ) + 2) + (χ.order + 1) →
      (⟨A cs χ i j r, ϱ u2 (xv χ (A cs χ i j r))⟩ : CPFVtx B) = vt cs χ ω i j u (r + m * ((χ.order : ℤ) + 2)) := by
    intro r hr hmem m b1 b2
    have l1 := hadj _ (by rw [hst]; exact Finset.mem_insert_self _ _) _ hmem
    have l2 := hadj _ (by rw [hst]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) _ hmem
    rw [link_iff cs h2 hM hω h3 hm hk u hr m ⟨_, rfl⟩ (by linarith) (by linarith)] at l1 l2
    obtain ⟨g, a1, a2⟩ := l1
    obtain ⟨g', c1, c2⟩ := l2
    have e := one_sheet cs h2 hω a1 a2 c1 c2
    have e1 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_zpow]; norm_num
    rw [vt_eq cs h2 hM hω h3 hm u hr, F16.Glue.geometricRepresentation_mul_apply, A_xv cs h2 hM hω hr, X_gam_pow]
    rw [A_xv cs h2 hM hω hr, X_lift cs h2 hω h3 hm m r, map_smul] at e
    have e2 := congrArg (fun v => ((-1 : ℝ) ^ m) • v) e
    simp only [smul_smul, e1, one_smul] at e2
    rw [e2]
  have hZ : (n0 + 1) * ((χ.order : ℤ) + 2) = n0 * ((χ.order : ℤ) + 2) + (χ.order + 2) := by ring
  have mem_p : (⟨A cs χ i j p, ϱ u2 (xv χ (A cs χ i j p))⟩ : CPFVtx B) ∈ s' := by rw [hs']; exact Finset.mem_insert_self _ _
  have mem_q : (⟨A cs χ i j q, ϱ u2 (xv χ (A cs χ i j q))⟩ : CPFVtx B) ∈ s' := by rw [hs']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have pick : ∀ r : ℕ, r ≤ χ.order + 1 → ∃ T : ℤ, t0 + n0 * ((χ.order : ℤ) + 2) ≤ T ∧ T ≤ t0 + n0 * ((χ.order : ℤ) + 2) + (χ.order + 1) ∧
      ((⟨A cs χ i j r, ϱ u2 (xv χ (A cs χ i j r))⟩ : CPFVtx B) ∈ s' → (⟨A cs χ i j r, ϱ u2 (xv χ (A cs χ i j r))⟩ : CPFVtx B) = vt cs χ ω i j u T) ∧
      ((t0 ≤ r ∧ T = r + n0 * ((χ.order : ℤ) + 2)) ∨ (r < t0 ∧ T = r + n0 * ((χ.order : ℤ) + 2) + (χ.order + 2))) := by
    intro r hr
    by_cases h : t0 ≤ r
    · exact ⟨_, by linarith [(by exact_mod_cast h : (t0 : ℤ) ≤ r)], by linarith [(by exact_mod_cast hr : (r : ℤ) ≤ χ.order + 1), Int.natCast_nonneg t0],
        fun hmem => lift r hr hmem n0 (by linarith [(by exact_mod_cast h : (t0 : ℤ) ≤ r)]) (by linarith [(by exact_mod_cast hr : (r : ℤ) ≤ χ.order + 1), Int.natCast_nonneg t0]), Or.inl ⟨h, rfl⟩⟩
    · have h' : (r : ℤ) + 1 ≤ t0 := by exact_mod_cast not_le.1 h
      have ht' : (t0 : ℤ) ≤ χ.order + 1 := by exact_mod_cast ht0
      refine ⟨r + (n0 + 1) * ((χ.order : ℤ) + 2), by rw [hZ]; linarith [Int.natCast_nonneg r], by rw [hZ]; linarith,
        fun hmem => lift r hr hmem (n0 + 1) (by rw [hZ]; linarith [Int.natCast_nonneg r]) (by rw [hZ]; linarith), Or.inr ⟨not_le.1 h, by rw [hZ]; ring⟩⟩
  obtain ⟨Tp, p1, p2, p3, p4⟩ := pick p hp
  obtain ⟨Tq, q1, q2, q3, q4⟩ := pick q hq
  have hs'' : s' = {vt cs χ ω i j u Tp, vt cs χ ω i j u Tq} := by rw [hs', p3 mem_p, q3 mem_q]
  have hord : (Tq = Tp + 1 ∨ Tq = Tp + (χ.order + 1)) ∨ (Tp = Tq + 1 ∨ Tp = Tq + (χ.order + 1)) := by
    unfold Nxt at hn
    generalize n0 * ((χ.order : ℤ) + 2) = Z at *
    omega
  rcases hord with h | h
  · exact ⟨u, _, Tp, Tq, p1, q2, h, by rw [hst, hs'', fct_eq]⟩
  · exact ⟨u, _, Tq, Tp, q1, p2, h, by rw [hst, hs'', Finset.pair_comm (vt cs χ ω i j u Tp), fct_eq]⟩

end Two

end FTDIH

namespace FTDIH

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

set_option linter.unusedSectionVars false

section Two
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {χ : Bicolouring cs}
  {i j : B} (h2 : Two χ i j) (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (h3 : 3 ≤ χ.order) (hm : M i j = χ.order)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

/-- the wall of the facet `c` opposite to `v` is crossed to a facet `c'` with a strict margin -/
def Good (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (c : Finset (XiVtx B)) (v : XiVtx B) : Prop :=
  ∃ c' ∈ xiFacets cs χ ω k, c.erase v ⊆ c' ∧ ∀ l : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, (∀ a ∈ c', l (xiRay χ k a) = 1) → l (xiRay χ k v) < 1

set_option maxHeartbeats 1000000 in
include h2 hM hω h3 hm in
/-- crossing the wall opposite to a vertex of the second copy; `T` stays -/
theorem good_second {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) (u : W) {t T T1 : ℤ} (h1 : t ≤ T) (h4 : T ≤ t + (χ.order + 1))
    (h1' : t ≤ T1) (h4' : T1 ≤ t + (χ.order + 1)) (h : (T1 = T + 1 ∨ T1 = T + (χ.order + 1)) ∨ (T = T1 + 1 ∨ T = T1 + (χ.order + 1))) :
    Good cs χ ω k (fct cs χ ω i j u t T T1) ⟨true, vt cs χ ω i j u T1⟩ := by
  classical
  obtain ⟨T2, b1, b2, b3, b4⟩ : ∃ T2 : ℤ, t ≤ T2 ∧ T2 ≤ t + (χ.order + 1) ∧ T2 ≠ T1 ∧ ((T2 = T + 1 ∨ T2 = T + (χ.order + 1)) ∨ (T = T2 + 1 ∨ T = T2 + (χ.order + 1))) := by
    rcases h with (h | h) | (h | h)
    · by_cases e : T = t
      · exact ⟨t + (χ.order + 1), by omega, by omega, by omega, by omega⟩
      · exact ⟨T - 1, by omega, by omega, by omega, by omega⟩
    · exact ⟨t + 1, by omega, by omega, by omega, by omega⟩
    · by_cases e : T = t + (χ.order + 1)
      · exact ⟨t, by omega, by omega, by omega, by omega⟩
      · exact ⟨T + 1, by omega, by omega, by omega, by omega⟩
    · exact ⟨T - 1, by omega, by omega, by omega, by omega⟩
  have hmem : fct cs χ ω i j u t T T2 ∈ xiFacets cs χ ω k := by
    rcases b4 with b | b
    · exact fct_mem cs h2 hM hω h3 hm hk u h1 b2 b
    · rw [fct_swap]; exact fct_mem cs h2 hM hω h3 hm hk u b1 h4 b
  refine ⟨_, hmem, ?_, fun l hl => ?_⟩
  · intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_erase.1 hx
    unfold fct at hx2 ⊢
    rcases Finset.mem_insert.1 hx2 with h | hx2
    · rw [h]; exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.1 hx2 with h | hx2
    · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    rcases Finset.mem_insert.1 hx2 with h | hx2
    · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    · exact absurd (Finset.mem_singleton.1 hx2) hx1
  -- the relation
  have hx : ∀ r : ℤ, (fun s => ϱ u (X cs χ ω i j (t + s))) (r + 1) =
      (2 * Real.cos (Real.pi / χ.order)) • (fun s => ϱ u (X cs χ ω i j (t + s))) r - (fun s => ϱ u (X cs χ ω i j (t + s))) (r - 1) := fun r => by
    have := X_rec cs h2 hω (t + r)
    rw [hm] at this
    show ϱ u (X cs χ ω i j (t + (r + 1))) = _
    rw [← add_assoc, this, map_sub, map_smul, add_sub_assoc]
  obtain ⟨a, ha⟩ : ∃ a : ℕ, T = t + a := ⟨(T - t).toNat, by omega⟩
  obtain ⟨a1, ha1⟩ : ∃ a : ℕ, T1 = t + a := ⟨(T1 - t).toNat, by omega⟩
  obtain ⟨a2, ha2⟩ : ∃ a : ℕ, T2 = t + a := ⟨(T2 - t).toNat, by omega⟩
  obtain ⟨D, D', α, β, κ, d1, d2, d3, d4⟩ := wall_cycle h3 (x := fun s => ϱ u (X cs χ ω i j (t + s))) hx (k := a) (k1 := a1) (k2 := a2) (by omega) (by omega) (by omega) (by unfold Nxt; omega) (by unfold Nxt; omega) (by omega)
  have ray : ∀ (b : Bool) (s : ℤ), xiRay χ k ⟨b, vt cs χ ω i j u (t + s)⟩ = rot (t * (Real.pi / ((χ.order : ℝ) + 2))) (pt (Real.pi / ((χ.order : ℝ) + 2)) (s + if b then 1 else 0) (ϱ u (X cs χ ω i j (t + s)))) := fun b s => by
    rw [vt_ray cs h2 hM hω h3 hm hk, add_assoc, pt_shift]
  have r0 := ray false 0
  have r1 := ray false 1
  have ra := ray true a
  have rb := ray true a1
  have rc := ray true a2
  simp only [Bool.false_eq_true, ite_false, ite_true, add_zero] at r0 r1 ra rb rc
  have rel := congrArg (rot (t * (Real.pi / ((χ.order : ℝ) + 2)))) d4
  simp only [map_add, map_smul, add_zero] at rel
  rw [← r0, ← r1, ← ra, ← rb, ← rc, ← ha, ← ha1, ← ha2] at rel
  have rel' := congrArg l rel
  simp only [map_add, map_smul, smul_eq_mul] at rel'
  have m0 := hl ⟨false, vt cs χ ω i j u t⟩ (by unfold fct; simp)
  have m1 := hl ⟨false, vt cs χ ω i j u (t + 1)⟩ (by unfold fct; simp)
  have ma := hl ⟨true, vt cs χ ω i j u T⟩ (by unfold fct; simp)
  have mc := hl ⟨true, vt cs χ ω i j u T2⟩ (by unfold fct; simp)
  rw [m0, m1, ma, mc] at rel'
  nlinarith

include h2 hM hω h3 hm in
theorem good_true {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {c : Finset (XiVtx B)} (hc : c ∈ xiFacets cs χ ω k) {v : CPFVtx B}
    (hv : (⟨true, v⟩ : XiVtx B) ∈ c) : Good cs χ ω k c ⟨true, v⟩ := by
  obtain ⟨u, t, T, T', h1, h4, h, rfl⟩ := fct_all cs h2 hM hω h3 hm hk hc
  unfold fct at hv
  simp only [Finset.mem_insert, Finset.mem_singleton, XiVtx.mk.injEq, Bool.true_eq_false, false_and, false_or, true_and] at hv
  rcases hv with rfl | rfl
  · rw [fct_swap]; exact good_second cs h2 hM hω h3 hm hk u (by omega) h4 h1 (by omega) (by omega)
  · exact good_second cs h2 hM hω h3 hm hk u h1 (by omega) (by omega) h4 (by omega)

theorem zmul_lin (χ : Bicolouring cs) : ∃ Z : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)), Function.Injective Z ∧ ∀ z, Z z = FANZETA.zmul χ z :=
  ⟨ROTCM.rotL B (Real.pi / ((χ.order : ℝ) + 2)), FANZETA.rotL_inj _, fun _ => rfl⟩

set_option maxHeartbeats 1000000 in
include h2 hM hω h3 hm in
/-- every wall of the fan is crossed with a strict margin -/
theorem good_all {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {c : Finset (XiVtx B)} (hc : c ∈ xiFacets cs χ ω k) {v : XiVtx B}
    (hv : v ∈ c) : Good cs χ ω k c v := by
  classical
  have hfx : facets (Xi cs χ ω k) = xiFacets cs χ ω k := F76.XiBase.facets_xi cs χ ω k
  have hXi : ∀ {f}, f ∈ xiFacets cs χ ω k → f ∈ Xi cs χ ω k := fun h => by rw [← hfx] at h; exact (Finset.mem_filter.1 h).1
  have hcard : ∀ {f}, f ∈ xiFacets cs χ ω k → f.card = 2 * Fintype.card B := fun h => ((FANCOUNT.unitProof_FANCOUNT B W M cs hM χ).2 ω hω k hk).2.1.1 _ (by rw [hfx]; exact h)
  have hdown : ∀ c ∈ Xi cs χ ω k, ∀ d ⊆ c, d ∈ Xi cs χ ω k := fun c hc d hd => by
    unfold Xi at hc ⊢
    obtain ⟨f, hf, hcf⟩ := Finset.mem_biUnion.1 hc
    exact Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_powerset.2 (hd.trans (Finset.mem_powerset.1 hcf))⟩
  -- the ray map is injective on the vertices
  have hinj : ∀ v v' : XiVtx B, {v} ∈ Xi cs χ ω k → {v'} ∈ Xi cs χ ω k → xiRay χ k v = xiRay χ k v' → v = v' := by
    intro v v' hv hv' e
    by_contra hne
    have h := ((FANCOUNT.unitProof_FANCOUNT B W M cs hM χ).2 ω hω k hk).2.2.2.1.2 v v' (F74.Def.mem_verts_of_mem_Xi cs χ ω k hv (Finset.mem_singleton_self v))
      (F74.Def.mem_verts_of_mem_Xi cs χ ω k hv' (Finset.mem_singleton_self v')) hne 1 one_pos
    exact h (by rw [one_smul]; exact e)
  obtain ⟨Z, hZi, hZ⟩ := zmul_lin cs χ
  have hray : ∀ v : XiVtx B, {v} ∈ Xi cs χ ω k → xiRay χ k (FANZETA.Zv χ v) = Z (xiRay χ k v) := by
    intro v hv
    have h := F74.Def.mem_verts_of_mem_Xi cs χ ω k hv (Finset.mem_singleton_self v)
    rw [hZ]
    obtain ⟨b, v⟩ := v
    cases b
    · exact FANZETA.ray_true χ k v
    · exact FANZETA.ray_R0 cs χ k hk h
  have hvx : ∀ {c}, c ∈ xiFacets cs χ ω k → ∀ v ∈ c, {v} ∈ Xi cs χ ω k := fun hc v hv => hdown _ (hXi hc) _ (Finset.singleton_subset_iff.2 hv)
  have hZinj : ∀ v v' : XiVtx B, {v} ∈ Xi cs χ ω k → {v'} ∈ Xi cs χ ω k → FANZETA.Zv χ v = FANZETA.Zv χ v' → v = v' := by
    intro v v' hv hv' e
    have h : Z (xiRay χ k v) = Z (xiRay χ k v') := (hray v hv).symm.trans ((congrArg (xiRay χ k) e).trans (hray v' hv'))
    exact hinj v v' hv hv' (hZi h)
  -- the vertex map permutes the facets
  have hmap : ∀ c ∈ xiFacets cs χ ω k, c.image (FANZETA.Zv χ) ∈ xiFacets cs χ ω k := by
    intro c hc
    have h1 := FANZETA.Xi_zeta cs hM χ hω k hk (hXi hc)
    obtain ⟨d, hd, hcd⟩ : ∃ d ∈ xiFacets cs χ ω k, c.image (FANZETA.Zv χ) ⊆ d := by
      unfold Xi at h1
      obtain ⟨d, hd, h⟩ := Finset.mem_biUnion.1 h1
      exact ⟨d, hd, Finset.mem_powerset.1 h⟩
    have h4 : (c.image (FANZETA.Zv χ)).card = d.card := by
      rw [Finset.card_image_of_injOn fun x hx y hy e => hZinj x y (hvx hc x hx) (hvx hc y hy) e, hcard hc, hcard hd]
    rw [Finset.eq_of_subset_of_card_le hcd h4.ge]; exact hd
  have hsurj : ∀ c ∈ xiFacets cs χ ω k, ∃ c0 ∈ xiFacets cs χ ω k, c = c0.image (FANZETA.Zv χ) := by
    have hi : Set.InjOn (fun c : Finset (XiVtx B) => c.image (FANZETA.Zv χ)) (xiFacets cs χ ω k) := by
      intro c hc d hd e
      have sub : ∀ {c d}, c ∈ xiFacets cs χ ω k → d ∈ xiFacets cs χ ω k → c.image (FANZETA.Zv χ) = d.image (FANZETA.Zv χ) → c ⊆ d := fun {c d} hc hd e x hx => by
        have : FANZETA.Zv χ x ∈ d.image (FANZETA.Zv χ) := e ▸ Finset.mem_image_of_mem _ hx
        obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 this
        rw [← hZinj y x (hvx hd y hy) (hvx hc x hx) hxy]; exact hy
      exact (sub hc hd e).antisymm (sub hd hc e.symm)
    have h1 : (xiFacets cs χ ω k).image (fun c => c.image (FANZETA.Zv χ)) = xiFacets cs χ ω k :=
      Finset.eq_of_subset_of_card_le (fun c hc => by obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc; exact hmap d hd) (Finset.card_image_of_injOn hi).ge
    intro c hc
    rw [← h1] at hc
    obtain ⟨d, hd, e⟩ := Finset.mem_image.1 hc
    exact ⟨d, hd, e.symm⟩
  obtain ⟨b, v⟩ := v
  cases b
  · obtain ⟨c0, hc0, rfl⟩ := hsurj c hc
    obtain ⟨v0, hv0, e⟩ := Finset.mem_image.1 hv
    obtain ⟨b0, v0⟩ := v0
    cases b0
    · exact absurd (congrArg XiVtx.half e) (by rw [FANZETA.Zv_false]; show ¬ (true = false); decide)
    · obtain ⟨c', hc', hsub, hlt⟩ := good_true cs h2 hM hω h3 hm hk hc0 hv0
      refine ⟨c'.image (FANZETA.Zv χ), hmap c' hc', ?_, fun l hl => ?_⟩
      · rw [← e]; exact (Finset.erase_image_subset_image_erase _ _ _).trans (Finset.image_subset_image hsub)
      · rw [← e, hray _ (hvx hc0 _ hv0)]
        exact hlt (l ∘ₗ Z) fun a ha => by
          rw [LinearMap.comp_apply, ← hray a (hvx hc' a ha)]; exact hl _ (Finset.mem_image_of_mem _ ha)
  · exact good_true cs h2 hM hω h3 hm hk hc hv

end Two

end FTDIH

namespace FTDIH

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

set_option linter.unusedSectionVars false

/-! ## the abstract step: a complete fan with a strict margin at each wall is the face fan of the convex hull of its rays -/

section Abs
variable {U : Type} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] {ι : Type} [LinearOrder ι]

theorem forms {ρ : ι → U} {Φ : Finset (Finset ι)} (hI : ∀ c ∈ Φ, LinearIndependent ℝ fun a : c => ρ (a : ι)) (hcard : ∀ c ∈ Φ, c.card = Module.finrank ℝ U)
    (hne : ∀ c ∈ Φ, c.Nonempty) : ∃ L : Finset ι → U →ₗ[ℝ] ℝ, (∀ c ∈ Φ, ∀ a ∈ c, L c (ρ a) = 1) ∧ ∀ c ∈ Φ, ∀ x, ∃ l : ι → ℝ, x = ∑ a ∈ c, l a • ρ a := by
  classical
  have h : ∀ c ∈ Φ, ∃ l : U →ₗ[ℝ] ℝ, (∀ a ∈ c, l (ρ a) = 1) ∧ ∀ x, ∃ l : ι → ℝ, x = ∑ a ∈ c, l a • ρ a := by
    intro c hc
    have : Nonempty c := (hne c hc).to_subtype
    let b := basisOfLinearIndependentOfCardEqFinrank (hI c hc) (by rw [Fintype.card_coe]; exact hcard c hc)
    have hb : ∀ a : c, b a = ρ a := fun a => by simp [b]
    refine ⟨b.constr ℝ fun _ => (1 : ℝ), fun a ha => ?_, fun x => ?_⟩
    · rw [← hb ⟨a, ha⟩, b.constr_basis]
    · refine ⟨fun a => if h : a ∈ c then b.repr x ⟨a, h⟩ else 0, ?_⟩
      conv_lhs => rw [← b.sum_repr x]
      rw [← Finset.sum_coe_sort c]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only
      rw [hb a, dite_eq_left a.2]
  choose! L hL using h
  exact ⟨L, fun c hc => (hL c hc).1, fun c hc => (hL c hc).2⟩

/-- the data of a strictly convex piecewise linear function with the value 1 on the rays -/
theorem strict_forms {ρ : ι → U} {Φ : Finset (Finset ι)} (hne : Φ.Nonempty) (hI : ∀ c ∈ Φ, LinearIndependent ℝ fun a : c => ρ (a : ι))
    (hcard : ∀ c ∈ Φ, c.card = Module.finrank ℝ U) (hpos : 0 < Module.finrank ℝ U)
    (hint : ∀ c ∈ Φ, ∀ c' ∈ Φ, coneOf ρ c ∩ coneOf ρ c' = coneOf ρ (c ∩ c'))
    (hwall : ∀ c ∈ Φ, ∀ v ∈ c, ∃ c' ∈ Φ, c.erase v ⊆ c' ∧ ∀ l : U →ₗ[ℝ] ℝ, (∀ a ∈ c', l (ρ a) = 1) → l (ρ v) < 1) :
    ∃ L : Finset ι → U →ₗ[ℝ] ℝ, (∀ c ∈ Φ, ∀ a ∈ c, L c (ρ a) = 1) ∧ ∀ c0 ∈ Φ, ∀ x ∈ coneOf ρ c0, ∀ c ∈ Φ, L c x ≤ L c0 x ∧ (L c x = L c0 x → x ∈ coneOf ρ c) := by
  obtain ⟨L, hL, hs⟩ := forms hI hcard fun c hc => Finset.card_pos.1 (by rw [hcard c hc]; exact hpos)
  refine ⟨L, hL, fun c0 hc0 x hx c hc => ?_⟩
  obtain ⟨m, hm, hmax⟩ := Φ.exists_max_image (fun c => L c x) hne
  have hcone := fun c hc h => max_cone ρ Φ hs L hL (fun c hc v hv => by
    obtain ⟨c', h1, h2, h3⟩ := hwall c hc v hv; exact ⟨c', h1, h2, h3 _ (hL c' h1)⟩) x (c := c) hc h
  have hxm : x ∈ coneOf ρ m := hcone m hm hmax
  have e : L c0 x = L m x := by
    have h : x ∈ coneOf ρ (c0 ∩ m) := by rw [← hint c0 hc0 m hm]; exact ⟨hx, hxm⟩
    obtain ⟨l, -, hl⟩ := h
    rw [hl, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 ha
    rw [map_smul, map_smul, hL c0 hc0 a h1, hL m hm a h2]
  exact ⟨e ▸ hmax c hc, fun h => hcone c hc fun c' hc' => by rw [h, e]; exact hmax c' hc'⟩

theorem cone_mono {ρ : ι → U} {c d : Finset ι} (hcd : c ⊆ d) : coneOf ρ c ⊆ coneOf ρ d := by
  classical
  rintro _ ⟨l, hl, rfl⟩
  refine ⟨fun a => if a ∈ c then l a else 0, fun a _ => ?_, ?_⟩
  · dsimp only; split_ifs with h
    · exact hl a h
    · exact le_rfl
  · rw [← Finset.sum_subset hcd fun a _ h => by dsimp only; rw [ite_eq_right h, zero_smul]]
    exact Finset.sum_congr rfl fun a ha => by dsimp only; rw [ite_eq_left ha]

/-- the convex hull of the rays, with its supporting function -/
theorem hull_data {ρ : ι → U} {Φ : Finset (Finset ι)} (hne : Φ.Nonempty) (hcne : ∀ c ∈ Φ, c.Nonempty) (hI : ∀ c ∈ Φ, LinearIndependent ℝ fun a : c => ρ (a : ι))
    {L : Finset ι → U →ₗ[ℝ] ℝ} (hL : ∀ c ∈ Φ, ∀ a ∈ c, L c (ρ a) = 1)
    (hstrict : ∀ c0 ∈ Φ, ∀ x ∈ coneOf ρ c0, ∀ c ∈ Φ, L c x ≤ L c0 x ∧ (L c x = L c0 x → x ∈ coneOf ρ c)) (hpt : ∀ z, ∃ c ∈ Φ, z ∈ coneOf ρ c)
    {R : Set U} (hR1 : ∀ c ∈ Φ, ∀ v ∈ c, ρ v ∈ R) (hR2 : ∀ z ∈ R, ∃ c ∈ Φ, ∃ v ∈ c, z = ρ v) :
    ∃ f : U → ℝ, (∀ c ∈ Φ, ∀ z ∈ coneOf ρ c, f z = L c z) ∧ (∀ z z', f (z + z') ≤ f z + f z') ∧
      (∀ z z', f (z + z') = f z + f z' → ∃ c ∈ Φ, z ∈ coneOf ρ c ∧ z' ∈ coneOf ρ c) ∧ (∀ z ∈ R, f z = 1) ∧ convexHull ℝ R = {z | f z ≤ 1} ∧
      (∀ c ∈ Φ, (∀ p ∈ convexHull ℝ R, L c p ≤ 1) ∧ coneOf ρ c = {z | ∃ t : ℝ, 0 ≤ t ∧ ∃ p ∈ convexHull ℝ R, L c p = 1 ∧ z = t • p}) ∧
      (convexHull ℝ R).extremePoints ℝ = R := by
  have hmono : ∀ c d : Finset ι, c ⊆ d → coneOf ρ c ⊆ coneOf ρ d := fun c d h => cone_mono h
  set S := convexHull ℝ (R) with hS
  have hSc : Convex ℝ S := convex_convexHull ℝ _
  let f : U → ℝ := fun z => Φ.sup' hne fun c => L c z
  have hle : ∀ c ∈ Φ, ∀ z, L c z ≤ f z := fun c hc z => Finset.le_sup' (fun c => L c z) hc
  have hf : ∀ c ∈ Φ, ∀ z ∈ coneOf (ρ) c, f z = L c z := fun c hc z hz =>
    le_antisymm (Finset.sup'_le hne _ fun c' hc' => (hstrict c hc z hz c' hc').1) (hle c hc z)
  have hback : ∀ c ∈ Φ, ∀ z, L c z = f z → z ∈ coneOf (ρ) c := fun c hc z h => by
    obtain ⟨d, hd, hz⟩ := hpt z
    exact (hstrict d hd z hz c hc).2 (by rw [h, hf d hd z hz])
  have hself : ∀ c : Finset (ι), ∀ v ∈ c, ρ v ∈ coneOf (ρ) c := fun c v hv => by
    refine hmono {v} c (Finset.singleton_subset_iff.2 hv) ⟨fun _ => 1, fun _ _ => zero_le_one, ?_⟩
    rw [Finset.sum_singleton, one_smul]
  have hr1 : ∀ z ∈ R, f z = 1 := by
    intro z hz
    obtain ⟨c, hc, v, hv, rfl⟩ := hR2 z hz
    rw [hf c hc _ (hself c v hv), hL c hc v hv]
  have hrS : ∀ c ∈ Φ, ∀ v ∈ c, ρ v ∈ S := fun c hc v hv => subset_convexHull ℝ _ (hR1 c hc v hv)
  have hval : ∀ c ∈ Φ, ∀ l : ι → ℝ, L c (∑ a ∈ c, l a • ρ a) = ∑ a ∈ c, l a := fun c hc l => by
    rw [map_sum]; exact Finset.sum_congr rfl fun a ha => by rw [map_smul, hL c hc a ha, smul_eq_mul, mul_one]

  have hunit : ∀ c ∈ Φ, ∀ z ∈ coneOf (ρ) c, 0 < L c z → (L c z)⁻¹ • z ∈ S := by
    rintro c hc _ ⟨l, hl, rfl⟩ hpos
    rw [hval c hc] at hpos ⊢
    rw [Finset.smul_sum]
    simp only [smul_smul]
    exact hSc.sum_mem (fun a ha => mul_nonneg (inv_nonneg.2 hpos.le) (hl a ha)) (by rw [← Finset.mul_sum, inv_mul_cancel₀ hpos.ne']) fun a ha => hrS c hc a ha
  have hzero : ∀ c ∈ Φ, ∀ z ∈ coneOf (ρ) c, 0 ≤ L c z ∧ (L c z = 0 → z = 0) := by
    rintro c hc _ ⟨l, hl, rfl⟩
    rw [hval c hc]
    refine ⟨Finset.sum_nonneg hl, fun h => Finset.sum_eq_zero fun a ha => ?_⟩
    rw [(Finset.sum_eq_zero_iff_of_nonneg hl).1 h a ha, zero_smul]
  have h0S : (0 : U) ∈ S := by
    obtain ⟨c, hc⟩ := hne
    obtain ⟨v, hv⟩ : c.Nonempty := hcne c hc
    obtain ⟨d, hd, hz⟩ := hpt (-ρ v)
    obtain ⟨z1, z2⟩ := hzero d hd _ hz
    rcases z1.eq_or_lt with h | h
    · have := z2 h.symm; rw [neg_eq_zero] at this; rw [← this]; exact hrS c hc v hv
    · have h1 := hunit d hd _ hz h
      set s := L d (-ρ v) with hs
      have h2 := hSc (hrS c hc v hv) h1 (a := 1 / (1 + s)) (b := s / (1 + s)) (by positivity) (by positivity) (by field_simp)
      have e : (1 / (1 + s)) • ρ v + (s / (1 + s)) • s⁻¹ • -ρ v = 0 := by
        rw [smul_smul, show s / (1 + s) * s⁻¹ = 1 / (1 + s) by field_simp, smul_neg, add_neg_cancel]
      rwa [e] at h2
  have hSf : S = {z | f z ≤ 1} := by
    apply Set.Subset.antisymm
    · refine convexHull_min (fun z hz => (hr1 z hz).le) fun x hx y hy a b ha hb hab => ?_
      obtain ⟨c, hc, hz⟩ := hpt (a • x + b • y)
      show f (a • x + b • y) ≤ 1
      rw [hf c hc _ hz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have e1 : L c x ≤ 1 := (hle c hc x).trans hx
      have e2 : L c y ≤ 1 := (hle c hc y).trans hy
      nlinarith
    · intro z hz
      obtain ⟨c, hc, hzc⟩ := hpt z
      have hz' : L c z ≤ 1 := by rw [← hf c hc z hzc]; exact hz
      obtain ⟨z1, z2⟩ := hzero c hc z hzc
      rcases z1.eq_or_lt with h | h
      · rw [z2 h.symm]; exact h0S
      · have h1 := hSc h0S (hunit c hc z hzc h) (a := 1 - L c z) (b := L c z) (by linarith) h.le (by ring)
        rwa [smul_zero, zero_add, smul_smul, mul_inv_cancel₀ h.ne', one_smul] at h1
  have hS1 : ∀ c ∈ Φ, ∀ p ∈ S, L c p ≤ 1 := fun c hc p hp => (hle c hc p).trans (by rw [hSf] at hp; exact hp)
  have hS2 : ∀ c ∈ Φ, ∀ p ∈ S, L c p = 1 → p ∈ coneOf (ρ) c := fun c hc p hp h => by
    refine hback c hc p (le_antisymm (hle c hc p) ?_)
    rw [h]; rw [hSf] at hp; exact hp
  refine ⟨f, hf, ?_, ?_, hr1, hSf, fun c hc => ⟨hS1 c hc, ?_⟩, ?_⟩
  · intro z z'
    obtain ⟨c, hc, hz⟩ := hpt (z + z')
    rw [hf c hc _ hz, map_add]; exact add_le_add (hle c hc z) (hle c hc z')
  · intro z z' h
    obtain ⟨c, hc, hz⟩ := hpt (z + z')
    rw [hf c hc _ hz, map_add] at h
    have e1 := hle c hc z
    have e2 := hle c hc z'
    exact ⟨c, hc, hback c hc z (by linarith), hback c hc z' (by linarith)⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨z1, z2⟩ := hzero c hc z hz
      rcases z1.eq_or_lt with h | h
      · obtain ⟨v, hv⟩ : c.Nonempty := hcne c hc
        exact ⟨0, le_rfl, _, hrS c hc v hv, hL c hc v hv, by rw [z2 h.symm, zero_smul]⟩
      · exact ⟨L c z, h.le, _, hunit c hc z hz h, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h.ne'], by rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul]⟩
    · rintro ⟨t, ht, p, hp, h, rfl⟩
      obtain ⟨l, hl, e⟩ := hS2 c hc p hp h
      exact ⟨fun a => t * l a, fun a ha => mul_nonneg ht (hl a ha), by rw [e, Finset.smul_sum]; simp only [smul_smul]⟩
  · refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
    intro z0 hz0
    obtain ⟨c, hc, v, hvc', rfl⟩ := hR2 z0 hz0
    have key : ∀ x ∈ S, ∀ y ∈ S, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 → a • x + b • y = ρ v → x = ρ v := by
      classical
      intro x hx y hy a b ha hb hab e
      have e1 := hS1 c hc x hx
      have e2 := hS1 c hc y hy
      have e3 := congrArg (L c) e
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hL c hc v hvc'] at e3
      have x1 : L c x = 1 := by nlinarith
      have y1 : L c y = 1 := by nlinarith
      obtain ⟨l, hl, ex⟩ := hS2 c hc x hx x1
      obtain ⟨l', hl', ey⟩ := hS2 c hc y hy y1
      have e4 : ∑ w ∈ c, (a * l w + b * l' w - if w = v then 1 else 0) • ρ w = 0 := by
        simp only [sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_smul, ite_smul, one_smul, zero_smul]
        rw [← Finset.smul_sum, ← Finset.smul_sum, ← ex, ← ey, e, Finset.sum_ite_eq', ite_eq_left hvc', sub_self]
      have e5 : ∀ w ∈ c, w ≠ v → l w = 0 := fun w hw hwv => by
        have := ROTCM.eq_zero_of (hI _ hc) e4 hw
        rw [ite_eq_right hwv, sub_zero] at this
        have h1 := mul_nonneg ha.le (hl w hw)
        have h2 := mul_nonneg hb.le (hl' w hw)
        exact (mul_eq_zero.1 (by linarith : a * l w = 0)).resolve_left ha.ne'
      have e6 : x = l v • ρ v := by
        rw [ex]; exact Finset.sum_eq_single_of_mem v hvc' fun w hw hwv => by rw [e5 w hw hwv, zero_smul]
      rw [e6, map_smul, hL c hc v hvc', smul_eq_mul, mul_one] at x1
      rw [e6, x1, one_smul]
    rw [mem_extremePoints]
    refine ⟨hrS c hc v hvc', fun x hx y hy h => ?_⟩
    obtain ⟨a, b, ha, hb, hab, e⟩ := h
    exact ⟨key x hx y hy a b ha hb hab e, key y hy x hx b a hb ha (by rw [add_comm]; exact hab) (by rw [add_comm]; exact e)⟩

end Abs

section Two
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {χ : Bicolouring cs}

end Two

section Norm
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {χ : Bicolouring cs}
variable {i j : B} (h2 : Two χ i j) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

include h2 hω in
/-- all weight vectors have the same norm -/
theorem X_norm (h3 : 3 ≤ χ.order) (hm : M i j = χ.order) (t : ℤ) :
    F16.CoxeterMatrix.geometricForm M (X cs χ ω i j t) (X cs χ ω i j t) = F16.CoxeterMatrix.geometricForm M (X cs χ ω i j 0) (X cs χ ω i j 0) := by
  have hc : 0 < Real.cos (Real.pi / M i j) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have : 0 < Real.pi / M i j := div_pos Real.pi_pos (by rw [hm]; positivity)
      linarith [Real.pi_pos]
    · rw [hm]
      exact div_lt_div_of_pos_left Real.pi_pos two_pos (by exact_mod_cast (show 2 < χ.order by omega))
  have hsym : ∀ u v : B →₀ ℝ, F16.CoxeterMatrix.geometricForm M u v = F16.CoxeterMatrix.geometricForm M v u := F16.Glue.geometricForm_comm
  -- the products of neighbours
  have key : ∀ t, F16.CoxeterMatrix.geometricForm M (X cs χ ω i j (t + 1)) (X cs χ ω i j t) = Real.cos (Real.pi / M i j) * F16.CoxeterMatrix.geometricForm M (X cs χ ω i j t) (X cs χ ω i j t) ∧
      F16.CoxeterMatrix.geometricForm M (X cs χ ω i j (t - 1)) (X cs χ ω i j t) = Real.cos (Real.pi / M i j) * F16.CoxeterMatrix.geometricForm M (X cs χ ω i j t) (X cs χ ω i j t) := by
    intro t
    obtain ⟨v, v1, v2⟩ := X_refl cs h2 hω t
    have e1 : F16.CoxeterMatrix.geometricForm M (X cs χ ω i j (t - 1)) (X cs χ ω i j t) = F16.CoxeterMatrix.geometricForm M (X cs χ ω i j (t + 1)) (X cs χ ω i j t) := by
      rw [← F16.Glue.geometricForm_geometricRepresentation cs v (X cs χ ω i j (t - 1)), v1, v2]
    have e2 := congrArg (fun z => F16.CoxeterMatrix.geometricForm M z (X cs χ ω i j t)) (X_rec cs h2 hω t)
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at e2
    constructor <;> linarith
  have step : ∀ t, F16.CoxeterMatrix.geometricForm M (X cs χ ω i j (t + 1)) (X cs χ ω i j (t + 1)) = F16.CoxeterMatrix.geometricForm M (X cs χ ω i j t) (X cs χ ω i j t) := by
    intro t
    have e1 := (key t).1
    have e2 := (key (t + 1)).2
    rw [add_sub_cancel_right, hsym] at e2
    exact mul_left_cancel₀ hc.ne' (e2.symm.trans e1)
  induction t using Int.induction_on with
  | zero => rfl
  | succ n ih => rw [step, ih]
  | pred n ih => rw [← ih, ← step (-(n : ℤ) - 1), sub_add_cancel]

end Norm

theorem unitProof_FTDIH : UNIT_FTDIH := by
  intro B W _ _ M _ _ cs hM hB χ ω hω k hk
  obtain ⟨i, j, h2, h3, hm⟩ := exists_two cs χ hM hB
  have hF : IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k) := SIGN1FAN.unitProof_SIGN1FAN.2.2.1 B W M cs hM χ ω hω k hk
  have hfx : facets (Xi cs χ ω k) = xiFacets cs χ ω k := F76.XiBase.facets_xi cs χ ω k
  have hXi : ∀ {f}, f ∈ facets (Xi cs χ ω k) → f ∈ Xi cs χ ω k := fun h => (Finset.mem_filter.1 h).1
  have hcount := ((FANCOUNT.unitProof_FANCOUNT B W M cs hM χ).2 ω hω k hk).2.1.1
  have hcover : ∀ t ∈ Xi cs χ ω k, ∃ c ∈ facets (Xi cs χ ω k), t ⊆ c := fun t ht => by
    rw [hfx]; unfold Xi at ht
    obtain ⟨c, hc, htc⟩ := Finset.mem_biUnion.1 ht
    exact ⟨c, hc, Finset.mem_powerset.1 htc⟩
  have hdown : ∀ c ∈ Xi cs χ ω k, ∀ d ⊆ c, d ∈ Xi cs χ ω k := fun c hc d hd => by
    unfold Xi at hc ⊢
    obtain ⟨f, hf, hcf⟩ := Finset.mem_biUnion.1 hc
    exact Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_powerset.2 (hd.trans (Finset.mem_powerset.1 hcf))⟩
  have hdim : Module.finrank ℝ ((B →₀ ℝ) × (B →₀ ℝ)) = 2 * Fintype.card B := by rw [Module.finrank_prod, Module.finrank_finsupp_self]; ring
  have hmono : ∀ c d : Finset (XiVtx B), c ⊆ d → coneOf (xiRay χ k) c ⊆ coneOf (xiRay χ k) d := fun c d h => cone_mono h
  have hpt : ∀ z, ∃ c ∈ facets (Xi cs χ ω k), z ∈ coneOf (xiRay χ k) c := fun z => by
    obtain ⟨c, hc, hz⟩ := hF.2.2.2.2 z trivial
    obtain ⟨d, hd, hcd⟩ := hcover c hc
    exact ⟨d, hd, hmono c d hcd hz⟩
  have hne : (facets (Xi cs χ ω k)).Nonempty := by obtain ⟨c, hc, -⟩ := hpt 0; exact ⟨c, hc⟩
  obtain ⟨L, hL, hstrict⟩ := strict_forms (ρ := xiRay χ k) hne (fun c hc => hF.2.2.1 c (hXi hc)) (fun c hc => by rw [hcount c hc, hdim]) (by rw [hdim, hB]; norm_num)
    (fun c hc c' hc' => hF.2.2.2.1 c (hXi hc) c' (hXi hc')) (fun c hc v hv => by
      rw [hfx] at hc ⊢; exact good_all cs h2 hM hω h3 hm hk hc hv)
  obtain ⟨f, f1, f2, f3, f4, f5, f6, f7⟩ := hull_data (ρ := xiRay χ k) hne (fun c hc => Finset.card_pos.1 (by rw [hcount c hc, hB]; norm_num)) (fun c hc => hF.2.2.1 c (hXi hc)) hL hstrict hpt
    (R := rays cs χ ω k) (fun c hc v hv => ⟨v, hdown c (hXi hc) _ (Finset.singleton_subset_iff.2 hv), rfl⟩) (by
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨c, hc, hvc⟩ := hcover _ hv
      exact ⟨c, hc, v, Finset.singleton_subset_iff.1 hvc, rfl⟩)
  refine ⟨fun c hc => ⟨L c, f6 c hc⟩, ⟨f, ?_, ⟨f2, ?_⟩, f4, f5⟩, f7, ?_⟩
  · rintro K ⟨c, hc, rfl⟩
    obtain ⟨d, hd, hcd⟩ := hcover c hc
    exact ⟨L d, fun z hz => f1 d hd z (hmono c d hcd hz)⟩
  · intro z z' h
    obtain ⟨c, hc, h1, h4⟩ := f3 z z' h
    exact ⟨_, ⟨c, hXi hc, rfl⟩, h1, h4⟩
  · refine ⟨F16.CoxeterMatrix.geometricForm M (X cs χ ω i j 0) (X cs χ ω i j 0), ?_, ?_⟩
    · refine F16.Glue.geometricForm_pos cs _ fun h => ?_
      unfold X at h
      have h5 := congrArg (F16.CoxeterSystem.geometricRepresentation cs (HXT190.gT χ 0)⁻¹) h
      rw [map_smul, F16.Glue.geometricRepresentation_inv_apply_apply, map_zero] at h5
      have h6 : ω (nd i j 0) = 0 := (smul_eq_zero.1 h5).resolve_left (by norm_num)
      have h7 : F16.CoxeterMatrix.geometricForm M (simpleRoot (nd i j 0)) (ω (nd i j 0)) = if nd i j 0 = nd i j 0 then 1 else 0 := hω _ _
      rw [h6, map_zero, ite_eq_left rfl] at h7
      exact zero_ne_one h7
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨c, hc, hvc⟩ := hcover _ hv
      rw [hfx] at hc
      obtain ⟨u, t, T, T', -, -, -, rfl⟩ := fct_all cs h2 hM hω h3 hm hk hc
      have hv' : ∃ (b : Bool) (S : ℤ), v = ⟨b, vt cs χ ω i j u S⟩ := by
        have := Finset.singleton_subset_iff.1 hvc
        unfold fct at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h | h | h <;> exact ⟨_, _, h⟩
      obtain ⟨b, S, rfl⟩ := hv'
      rw [vt_ray cs h2 hM hω h3 hm hk]
      unfold pt
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, F16.Glue.geometricForm_geometricRepresentation, X_norm cs h2 hω h3 hm S]
      linear_combination (F16.CoxeterMatrix.geometricForm M (X cs χ ω i j 0) (X cs χ ω i j 0)) * Real.cos_sq_add_sin_sq ((S + if b then 1 else 0 : ℤ) * (Real.pi / ((χ.order : ℝ) + 2)))

end FTDIH
