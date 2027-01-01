/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fantight
public import Library.Steps.Fanrowrk2

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.all false

/-! ## The statement -/

namespace FANTHM2

section Statement
open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix
open FANROWCERT (IsHeight Below Excluded O1 ray)
open FANTIGHT (Common CondE)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- if a linear function `L` of `Q_H` is tight at two rays `ζ^n g ω_i`, `ζ^(n+d) g' ω_j` with `3 ≤ d ≤ h - 1`, the two rays lie in a common cone of the fan. -/
def Mid (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (H : B → ℝ) : Prop :=
  ∀ L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, Below cs χ ω H L → ∀ (i j : B) (g g' : W) (n : ℤ) (d : ℕ), 3 ≤ d → d + 1 ≤ χ.order →
    L (zL χ n (F16.CoxeterSystem.geometricRepresentation cs g (ω i))) = H i → L (zL χ (n + d) (F16.CoxeterSystem.geometricRepresentation cs g' (ω j))) = H j →
      Common cs χ ω k (zL χ n (F16.CoxeterSystem.geometricRepresentation cs g (ω i))) (zL χ (n + d) (F16.CoxeterSystem.geometricRepresentation cs g' (ω j)))

/-- The vectors `ζ^n g ω_i / H_i`. -/
def Pts (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (H : B → ℝ) : Set ((B →₀ ℝ) × (B →₀ ℝ)) :=
  {z | ∃ (n : ℤ) (g : W) (i : B), z = (H i)⁻¹ • zL χ n (F16.CoxeterSystem.geometricRepresentation cs g (ω i))}

/-- **`H` is a strictly convex height, and the fan is polytopal by `H`**: there is a function `f` that is linear on each cone of the fan, has the value `H_i` at each vector `ζ^n g ω_i`, and is strictly convex;
the fan is the normal fan of the polytope `Q_H` (the linear functions that are at most `H_i` at each `ζ^n g ω_i`; `f` bounds each of them), and it is the fan of the faces of the polytope `{f ≤ 1}`, which is the
convex hull of the finitely many vectors `ζ^n g ω_i / H_i` and contains a positive multiple of each vector. -/
def ConvexHeight (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (H : B → ℝ) : Prop :=
  ∃ f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ, LinearOnCones cs χ ω k f ∧ (∀ (n : ℤ) (g : W) (i : B), f (zL χ n (F16.CoxeterSystem.geometricRepresentation cs g (ω i))) = H i) ∧ StrictlyConvex cs χ ω k f ∧
    IsNormalFanOf cs χ ω k {L | Below cs χ ω H L} ∧ (∀ L, Below cs χ ω H L → ∀ z, L z ≤ f z) ∧
    (Pts cs χ ω H).Finite ∧ {z | f z ≤ 1} = convexHull ℝ (Pts cs χ ω H) ∧ (∀ z, ∃ t : ℝ, 0 < t ∧ f (t • z) ≤ 1) ∧ IsFaceFanOf cs χ ω k {z | f z ≤ 1}
/-- Source: geometry paper, Theorem 5.1, for n = 2 (the case n <= 2 of Main Theorem A), and a step towards Main Theorem A for the types of higher rank.

Hand proof: Let theta = pi/(h+2) and let L be a linear function that is at most H_i at each vector zeta^n g omega_i. Suppose that L is equal to H_i at
n = n_0. As a function of n, the value L(zeta^n g omega_i) is A cos((n - n_0) theta) + B sin((n - n_0) theta) with A = H_i, and the bound at n_0 - 1
gives B >= -H_i tan(theta/2). So for 0 <= p <= h+2 the value at n_0 + p is at least H_i cos((p + 1/2) theta)/cos(theta/2). The same holds in the other
direction.

(First claim) Let L be tight at the vector of i at n and at the vector of j at n + p + q. At the phase n + p, apply L to the relation a g omega_i + a'
g' omega_j = sum c_x u_x omega_(e(x)). The left side is at least the left side of the claim, by the bounds above. The right side is at most sum c_x
H_(e(x)).

(Second claim) Let H be a height: H > 0, H_(i*) = H_i and N H < 2 H, with the condition on the matrix Gamma and the pair condition. The pair condition
says: if L is tight at two rays with a distance d in the time, 3 <= d <= h-1, then these rays are in a common cone. For the other distances this
follows from the two other conditions, by a theorem of this library. So any two rays at which one L is tight are in a common cone. By the criterion
for the tight inequalities, the function f that is linear on the cones with the values H is then strictly convex, and the fan is the normal fan of {L
: L <= H at all rays}. Each such L is at most f. The set {f <= 1} is convex, and it is the convex hull of the vectors zeta^n g omega_i / H_i: a point
with f <= 1 is a combination of the rays of one maximal cone with nonnegative weights of sum at most 1, and 0 is in the hull because v and -v are both
among the vectors. For a maximal cone take the linear function L that is equal to f on it. Then L <= f, with equality only on this cone. So the cone
is the cone over the face where L = 1.

(Third claim) Let n = 2. The values of L along the rays are waves in the two angles pi/h and pi/(h+2). The numerical inequalities for these waves show
that two rays with a time distance d, 2 <= d <= h-1, that are not in a common cone cannot both be tight. This gives the pair condition. The other
hypothesis of the second claim, Gamma H < 2 cos(theta) H, follows in rank 2 from N H < 2 H and the explicit matrix N. So by the second claim each
height is strictly convex. The constant height H = (1, 1) satisfies N H < 2 H, so it is a height.

Fidelity: The claim for the rank 2 is stronger than the printed one: each height, and not only one, gives a strictly convex function. For the rank 2
the statement has two more clauses: O1 and a second clause with Excluded. They say that certain pairs of rays that are in no common cone cannot both
be tight. The second claim holds for every W, under conditions that are stated explicitly. The equivalence with the other conditions of Theorem 5.1
and the types A3, A4, B3 are in other files. The rank 1 is in the file on the answer for all types. Lengths are in the form of the library. -/
def UNIT_FANTHM2 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → ∀ N : Matrix B B ℝ, IsFanMatrix cs χ ω N →

      -- `a V_p H_i + a' V_q H_j ≤ ∑ c_x H_(e x)`, with `V_p = cos((p + 1/2) θ) / cos(θ/2)`
      (∀ (H : B → ℝ) (L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ), Below cs χ ω H L → ∀ (i j : B) (g g' : W) (n : ℤ) (p q : ℕ), p ≤ χ.order + 2 → q ≤ χ.order + 2 →
        ∀ a a' : ℝ, 0 ≤ a → 0 ≤ a' → ∀ (s : Finset ℕ) (c : ℕ → ℝ) (u : ℕ → W) (e : ℕ → B), (∀ x ∈ s, 0 ≤ c x) →
          a • F16.CoxeterSystem.geometricRepresentation cs g (ω i) + a' • F16.CoxeterSystem.geometricRepresentation cs g' (ω j) = ∑ x ∈ s, c x • F16.CoxeterSystem.geometricRepresentation cs (u x) (ω (e x)) →
            L (zL χ n (F16.CoxeterSystem.geometricRepresentation cs g (ω i))) = H i → L (zL χ (n + p + q) (F16.CoxeterSystem.geometricRepresentation cs g' (ω j))) = H j →
              a * (Real.cos ((p + 1 / 2) * ang χ) / Real.cos (ang χ / 2) * H i) + a' * (Real.cos ((q + 1 / 2) * ang χ) / Real.cos (ang χ / 2) * H j) ≤ ∑ x ∈ s, c x * H (e x)) ∧

      (∀ H : B → ℝ, IsHeight cs ω N H → CondE χ H → Mid cs χ ω k H → ConvexHeight cs χ ω k H) ∧

      (Fintype.card B = 2 →

        O1 cs χ ω N ∧

        (∀ (x b : ℕ × B) (δ : ℕ), bit χ x.2 = x.1 % 2 → bit χ b.2 = b.1 % 2 → b.1 = x.1 + δ → 2 ≤ δ → δ + 1 ≤ χ.order → Excluded cs χ ω N (ray cs χ ω x 0) (ray cs χ ω b 0)) ∧
        ∀ H : B → ℝ, IsHeight cs ω N H →

          CondE χ H ∧

          Mid cs χ ω k H ∧
          (∀ L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, Below cs χ ω H L → ∀ (i j : B) (g g' : W) (n n' : ℤ),
            L (zL χ n (F16.CoxeterSystem.geometricRepresentation cs g (ω i))) = H i → L (zL χ n' (F16.CoxeterSystem.geometricRepresentation cs g' (ω j))) = H j →
              Common cs χ ω k (zL χ n (F16.CoxeterSystem.geometricRepresentation cs g (ω i))) (zL χ n' (F16.CoxeterSystem.geometricRepresentation cs g' (ω j)))) ∧

          ConvexHeight cs χ ω k H) ∧

      (Fintype.card B = 2 → IsHeight cs ω N (fun _ => 1) ∧ ConvexHeight cs χ ω k fun _ => 1)
end Statement
end FANTHM2

namespace FANTHM2

/-! ## Part 1. The numbers: waves in two angles (rank two) -/

section Num
open Real

/-- a wave in two angles -/
noncomputable def wav (A B C D x y : ℝ) : ℝ := A * cos x * cos y + B * cos x * sin y + C * sin x * cos y + D * sin x * sin y

variable {A B C D : ℝ}

theorem wav_pi (x y : ℝ) : wav A B C D (x + π) (y + π) = wav A B C D x y := by
  unfold wav; rw [cos_add_pi, sin_add_pi, cos_add_pi, sin_add_pi]; ring

/-- the midpoint identity (M) -/
theorem wav_mid (x y u v : ℝ) : wav A B C D (x - u) (y - v) + wav A B C D (x + u) (y + v) =
    2 * (cos u * cos v) * wav A B C D x y + 2 * (sin u * sin v) * wav A B C D (x + π / 2) (y + π / 2) := by
  unfold wav
  rw [cos_add_pi_div_two, sin_add_pi_div_two, cos_add_pi_div_two, sin_add_pi_div_two, cos_sub, cos_sub, sin_sub, sin_sub, cos_add, cos_add, sin_add, sin_add]; ring

theorem wav_shift (A B C D x₀ y₀ : ℝ) : ∃ A' B' C' D', ∀ x y, wav A B C D (x₀ + x) (y₀ + y) = wav A' B' C' D' x y :=
  ⟨wav A B C D x₀ y₀, wav A B C D x₀ (y₀ + π / 2), wav A B C D (x₀ + π / 2) y₀, wav A B C D (x₀ + π / 2) (y₀ + π / 2), fun x y => by
    unfold wav
    rw [cos_add_pi_div_two, sin_add_pi_div_two, cos_add_pi_div_two, sin_add_pi_div_two, cos_add, cos_add, sin_add, sin_add]; ring⟩

/-- the clock relation in the first angle -/
theorem wav_clock (x u v y : ℝ) : sin (u + v) * wav A B C D x y = sin v * wav A B C D (x + u) y + sin u * wav A B C D (x - v) y := by
  unfold wav
  rw [cos_add x, sin_add x, cos_sub, sin_sub, sin_add]
  have h1 := sin_sq_add_cos_sq u
  have h2 := sin_sq_add_cos_sq v
  ring

/-- **the Fact** of Section 5.1: `cos (k φ) / cos φ` is decreasing -/
theorem fact {k θ ψ : ℝ} (hk : 1 < k) (h0 : 0 < θ) (h1 : θ < ψ) (h2 : k * ψ ≤ π / 2) : cos (k * ψ) * cos θ < cos ψ * cos (k * θ) := by
  have hψ : ψ ≤ π / 2 := by nlinarith
  have e1 : cos (k * ψ + θ) < cos (k * θ + ψ) := cos_lt_cos_of_nonneg_of_le_pi (by nlinarith) (by linarith) (by nlinarith)
  have e2 : cos (k * ψ - θ) ≤ cos (ψ - k * θ) := by
    rw [← cos_abs (ψ - k * θ)]
    refine cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by nlinarith) (abs_le.2 ⟨by nlinarith, by nlinarith⟩)
  rw [cos_add, cos_add] at e1
  rw [cos_sub, cos_sub] at e2
  linarith

variable {m : ℕ} {θ ψ : ℝ} {hh : ℕ → ℝ}

/-- the numbers of rank two: `θ = π/(m+2)`, `ψ = π/m`, positive heights `hh b` of the vectors `l_b`, equal for `m` odd, with the rows (2.2) of `N(W)` for `m` even -/
structure Rk2 (m : ℕ) (θ ψ : ℝ) (hh : ℕ → ℝ) : Prop where
  three : 3 ≤ m
  ht : ((m : ℝ) + 2) * θ = π
  hp : (m : ℝ) * ψ = π
  pos : ∀ b, 0 < hh b
  two : ∀ b, hh (b + 2) = hh b
  odd : Odd m → ∀ b, hh (b + 1) = hh b
  row : ∀ d, m = 2 * (d + 1) → ∀ s, cos θ * cos ψ * hh (s + 1) + sin θ * sin ψ * hh (s + d) < hh s

variable (R : Rk2 m θ ψ hh)

include R in
theorem Rk2.basic : (3 : ℝ) ≤ m ∧ 0 < θ ∧ θ < ψ ∧ ψ ≤ π / 3 ∧ θ ≤ π / 5 := by
  have h3 : (3 : ℝ) ≤ m := by exact_mod_cast R.three
  have hπ := pi_pos
  have h1 := R.ht
  have h2 := R.hp
  have t0 : 0 < θ := by by_contra h; nlinarith
  have p0 : 0 < ψ := by by_contra h; nlinarith
  exact ⟨h3, t0, by nlinarith, by nlinarith, by nlinarith⟩

include R in
theorem Rk2.even_eq (b e : ℕ) : hh (b + 2 * e) = hh b := by
  induction e with
  | zero => rfl
  | succ e ih => rw [show b + 2 * (e + 1) = b + 2 * e + 2 by ring, R.two, ih]

include R in
theorem Rk2.const (h : Odd m) (b : ℕ) : hh b = hh 0 := by
  induction b with
  | zero => rfl
  | succ b ih => rw [R.odd h, ih]

include R in
theorem Rk2.per (b : ℕ) : hh (b + m) = hh b := by
  rcases Nat.even_or_odd' m with ⟨e, he | he⟩
  · conv_lhs => rw [he]
    exact R.even_eq b e
  · rw [R.const ⟨e, he⟩, R.const ⟨e, he⟩ b]

include R in
theorem Rk2.shift (r : ℕ) : Rk2 m θ ψ fun b => hh (r + b) :=
  ⟨R.three, R.ht, R.hp, fun b => R.pos _, fun b => R.two (r + b), fun h b => R.odd h (r + b), fun d hd s => by rw [← add_assoc, ← add_assoc]; exact R.row d hd (r + s)⟩

include R in
theorem Rk2.trig : 0 < cos θ ∧ 0 < cos ψ ∧ 0 < sin θ ∧ sin θ < sin ψ ∧ cos ψ < cos θ ∧ 0 < cos (ψ - θ) ∧ cos (ψ - θ) < 1 := by
  obtain ⟨h3, t0, tp, p3, t5⟩ := R.basic
  have hπ := pi_pos
  refine ⟨cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩, cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩, sin_pos_of_pos_of_lt_pi t0 (by linarith),
    sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) tp, cos_lt_cos_of_nonneg_of_le_pi t0.le (by linarith) tp, cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩, ?_⟩
  rw [← cos_zero]; exact cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)

include R in
/-- **Theorem D in rank two**: `Γ H < 2 cos θ H` -/
theorem Rk2.condE (s : ℕ) : cos ψ * hh (s + 1) < cos θ * hh s := by
  obtain ⟨c0, p0, s0, sp, cp, e0, e1⟩ := R.trig
  have h0 := R.pos s
  have h1 := R.pos (s + 1)
  rcases Nat.even_or_odd' m with ⟨e, he | he⟩
  · obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by have := R.three; omega⟩
    have r := R.row d he s
    have p1 := sin_sq_add_cos_sq θ
    have p2 := sin_sq_add_cos_sq ψ
    rcases Nat.even_or_odd' d with ⟨f, hf | hf⟩
    · -- `m / 2` odd: the carrier place has the node of `s`
      rw [hf, R.even_eq s f] at r
      have k1 : cos θ * (cos ψ * hh (s + 1)) < cos θ * (cos θ * hh s) := by nlinarith [mul_pos (mul_pos s0 (sub_pos.2 sp)) h0]
      exact lt_of_mul_lt_mul_left k1 c0.le
    · rw [hf, show s + (2 * f + 1) = s + 1 + 2 * f by ring, R.even_eq (s + 1) f] at r
      have k1 : cos (ψ - θ) * hh (s + 1) < hh s := by rw [cos_sub]; linarith
      have k2 : cos θ * cos (ψ - θ) - cos ψ = sin θ * sin (ψ - θ) := by
        have := cos_add θ (ψ - θ); rw [add_sub_cancel] at this; linarith
      have k3 : 0 < sin (ψ - θ) := by
        obtain ⟨-, t0, tp, p3, -⟩ := R.basic
        exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
      nlinarith [mul_pos (mul_pos s0 k3) h1, mul_lt_mul_of_pos_left k1 c0]
  · rw [R.odd ⟨e, he⟩]; exact mul_lt_mul_of_pos_right cp h0

/-- the bounds on the wave at the rays -/
def Bnd (θ ψ : ℝ) (hh : ℕ → ℝ) (F : ℝ → ℝ → ℝ) : Prop := ∀ (a : ℤ) (b : ℕ), F (a * θ) (b * ψ) ≤ hh b

include R in
/-- the signs and sizes of the coefficients in Theorem A -/
theorem Rk2.coef {δ : ℕ} (h2 : 2 ≤ δ) (hδ : δ + 1 ≤ m) {C₀ S K K' : ℝ} (hC : C₀ = cos (δ * θ / 2) * cos (δ * ψ / 2)) (hS : S = sin (δ * θ / 2) * sin (δ * ψ / 2))
    (hK : K = cos (θ / 2) * cos (ψ / 2)) (hK' : K' = sin (θ / 2) * sin (ψ / 2)) :
    0 < C₀ ∧ 0 < S ∧ C₀ ≤ 1 ∧ S ≤ 1 ∧ 0 < K' ∧ K' < K ∧ S * K' < C₀ * K ∧ C₀ * K' < S * K ∧ C₀ + S = cos (δ * (ψ - θ) / 2) ∧ C₀ + S ≤ 2 * (K + K') ^ 2 - 1 ∧ K + K' < 1 ∧ 3 / 4 ≤ K := by
  obtain ⟨h3, t0, tp, p3, t5⟩ := R.basic
  have hπ := pi_pos
  have d2 : (2 : ℝ) ≤ δ := by exact_mod_cast h2
  have d3 : (δ : ℝ) + 1 ≤ m := by exact_mod_cast hδ
  have p0 : 0 < ψ := by linarith
  have u1 := mul_le_mul_of_nonneg_right d2 t0.le
  have u2 := mul_le_mul_of_nonneg_right d2 p0.le
  have u3 := mul_le_mul_of_nonneg_right d3 t0.le
  have u4 := mul_le_mul_of_nonneg_right d3 p0.le
  have u5 := mul_le_mul_of_nonneg_right d2 (sub_pos.2 tp).le
  have v1 := R.ht
  have v2 := R.hp
  rw [add_mul] at u3 u4 v1
  rw [v2] at u4
  rw [mul_sub, mul_sub] at u5
  have b1 : 0 < cos (δ * θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have b2 : 0 < cos (δ * ψ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have b3 : 0 < sin (δ * θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have b4 : 0 < sin (δ * ψ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have b5 : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have b6 : 0 < cos (ψ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have b7 : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have b8 : 0 < sin (ψ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  -- `cos ((δ ± 1) x / 2)` and `sin ((δ - 1) x / 2)`
  have c1 : sin (δ * θ / 2) * sin (θ / 2) < cos (δ * θ / 2) * cos (θ / 2) := by
    have : 0 < cos (δ * θ / 2 + θ / 2) := cos_pos_of_mem_Ioo ⟨by nlinarith, by linarith⟩
    rw [cos_add] at this; linarith
  have c2 : sin (δ * ψ / 2) * sin (ψ / 2) ≤ cos (δ * ψ / 2) * cos (ψ / 2) := by
    have : 0 ≤ cos (δ * ψ / 2 + ψ / 2) := cos_nonneg_of_mem_Icc ⟨by nlinarith, by linarith⟩
    rw [cos_add] at this; linarith
  have c3 : cos (δ * θ / 2) * sin (θ / 2) < sin (δ * θ / 2) * cos (θ / 2) := by
    have : 0 < sin (δ * θ / 2 - θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [sin_sub] at this; linarith
  have c4 : cos (δ * ψ / 2) * sin (ψ / 2) < sin (δ * ψ / 2) * cos (ψ / 2) := by
    have : 0 < sin (δ * ψ / 2 - ψ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [sin_sub] at this; linarith
  have s1 : C₀ + S = cos (δ * (ψ - θ) / 2) := by rw [hC, hS, show (δ : ℝ) * (ψ - θ) / 2 = δ * ψ / 2 - δ * θ / 2 by ring, cos_sub]; ring
  have s2 : K + K' = cos ((ψ - θ) / 2) := by rw [hK, hK', show (ψ - θ) / 2 = ψ / 2 - θ / 2 by ring, cos_sub]; ring
  have K0 : 3 / 4 ≤ K := by
    have q1 : cos (π / 6) ≤ cos (ψ / 2) := cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    have q2 : cos (π / 6) ≤ cos (θ / 2) := cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    rw [cos_pi_div_six] at q1 q2
    have q3 := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have q4 := sqrt_nonneg 3
    rw [hK]; nlinarith [mul_le_mul q2 q1 (by positivity) b5.le]
  have K1 : K' < K := by
    have q1 : 0 < cos (θ / 2 + ψ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    rw [cos_add] at q1; rw [hK, hK']; linarith
  refine ⟨hC ▸ mul_pos b1 b2, hS ▸ mul_pos b3 b4, ?_, ?_, hK' ▸ mul_pos b7 b8, K1, ?_, ?_, s1, ?_, ?_, K0⟩
  · rw [hC]; exact mul_le_one₀ (cos_le_one _) b2.le (cos_le_one _)
  · rw [hS]; exact mul_le_one₀ (sin_le_one _) b4.le (sin_le_one _)
  · rw [hC, hS, hK, hK']
    have := mul_lt_mul c1 c2 (mul_pos b4 b8) (mul_pos b1 b5).le
    linarith
  · rw [hC, hS, hK, hK']
    have := mul_lt_mul'' c3 c4 (mul_pos b1 b7).le (mul_pos b2 b8).le
    linarith
  · rw [s1, s2, ← cos_two_mul]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by rw [mul_sub]; linarith) (by rw [mul_sub]; linarith)
  · rw [s2, ← cos_zero]; exact cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)

include R in
/-- the cost for `m` even and `δ = 2 q`: the rows (2.2) -/
theorem Rk2.cost {q d : ℕ} (h1 : 1 ≤ q) (hd : m = 2 * (d + 1)) (hq : 2 * q + 1 ≤ m) :
    cos (q * θ) * cos (q * ψ) * hh q + sin (q * θ) * sin (q * ψ) * hh (q + d + 1) < hh 0 := by
  obtain ⟨h3, t0, tp, p3, t5⟩ := R.basic
  obtain ⟨c0, p0, s0, sp, cp, e0, e1⟩ := R.trig
  have hπ := pi_pos
  have q1 : (1 : ℝ) ≤ q := by exact_mod_cast h1
  have q2 : 2 * (q : ℝ) + 1 ≤ m := by exact_mod_cast hq
  have p0' : 0 < ψ := by linarith
  have u1 := mul_le_mul_of_nonneg_right q1 t0.le
  have u2 := mul_le_mul_of_nonneg_right q1 p0'.le
  have u3 := mul_le_mul_of_nonneg_right q2 t0.le
  have u4 := mul_le_mul_of_nonneg_right q2 p0'.le
  have u5 := mul_le_mul_of_nonneg_right q1 (sub_pos.2 tp).le
  have v1 := R.ht
  have v2 := R.hp
  rw [add_mul] at u3 u4 v1
  rw [v2] at u4
  have a1 : (q : ℝ) * θ < π / 2 := by linarith
  have a2 : (q : ℝ) * ψ < π / 2 := by linarith
  have a3 : (q : ℝ) * (ψ - θ) ≤ π := by rw [mul_sub]; linarith
  have r := R.row d hd 0
  rw [zero_add, zero_add] at r
  have h0 := R.pos 0
  have hp1 := R.pos 1
  have T : cos (q * θ) * cos (q * ψ) + sin (q * θ) * sin (q * ψ) = cos (q * (ψ - θ)) := by rw [show (q : ℝ) * (ψ - θ) = q * ψ - q * θ by ring, cos_sub]; ring
  have T1 : cos θ * cos ψ + sin θ * sin ψ = cos (ψ - θ) := by rw [cos_sub]; ring
  have Tq : cos (q * (ψ - θ)) ≤ cos (ψ - θ) := cos_le_cos_of_nonneg_of_le_pi (by linarith) a3 (by linarith)
  have cq : 0 < cos (q * θ) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have cq' : 0 < cos (q * ψ) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have sq : 0 < sin (q * θ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have sq' : 0 < sin (q * ψ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have ev : ∀ e, hh (2 * e) = hh 0 := fun e => by have := R.even_eq 0 e; rwa [zero_add] at this
  have od : ∀ e, hh (2 * e + 1) = hh 1 := fun e => by have := R.even_eq 1 e; rwa [add_comm] at this
  have hs1 : sin (q * θ) * sin (q * ψ) ≤ 1 := mul_le_one₀ (sin_le_one _) sq'.le (sin_le_one _)
  have k0 : cos (q * θ) * cos (q * ψ) ≤ cos θ * cos ψ := mul_le_mul (cos_le_cos_of_nonneg_of_le_pi t0.le (by linarith) (by linarith)) (cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)) cq'.le c0.le
  have c00 : 0 < cos (q * θ) * cos (q * ψ) := mul_pos cq cq'
  have s00 : 0 < sin (q * θ) * sin (q * ψ) := mul_pos sq sq'
  have k1 : 4 ≤ m → 1 / 2 ≤ cos θ * cos ψ := fun h4 => by
    have : (4 : ℝ) ≤ m := by exact_mod_cast h4
    have p4 : ψ ≤ π / 4 := by have := mul_le_mul_of_nonneg_right this p0'.le; linarith
    have j1 : cos (π / 4) ≤ cos ψ := cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) p4
    have j2 : cos (π / 4) ≤ cos θ := cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    rw [cos_pi_div_four] at j1 j2
    have j3 := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have := mul_le_mul j2 j1 (by positivity) c0.le
    linarith [show √2 / 2 * (√2 / 2) = 1 / 2 by rw [div_mul_div_comm, ← pow_two, j3]; norm_num]
  have T2 : 2 ≤ q → cos (q * (ψ - θ)) ≤ 2 * cos (ψ - θ) ^ 2 - 1 := fun h => by
    rw [← cos_two_mul]
    have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ q by exact_mod_cast h) (sub_pos.2 tp).le
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) a3 this
  generalize cos (q * θ) * cos (q * ψ) = c at *
  generalize sin (q * θ) * sin (q * ψ) = s at *
  generalize cos (q * (ψ - θ)) = x at *
  generalize cos (ψ - θ) = y at *
  generalize cos θ * cos ψ = c' at *
  generalize sin θ * sin ψ = s' at *
  rcases Nat.even_or_odd' d with ⟨f, hf | hf⟩ <;> rcases Nat.even_or_odd' q with ⟨g, hg | hg⟩
  · -- `m/2` odd, `q` even
    rw [hf, ev] at r
    rw [show hh q = hh 0 by rw [hg, ev], show hh (q + d + 1) = hh 1 by rw [hg, hf, show 2 * g + 2 * f + 1 = 2 * (g + f) + 1 by ring, od]]
    have k5 : c * hh 0 + s * hh 1 = x * hh 0 + s * (hh 1 - hh 0) := by rw [← T]; ring
    rw [k5]
    by_cases hle : hh 1 ≤ hh 0
    · have w1 : x * hh 0 < 1 * hh 0 := mul_lt_mul_of_pos_right (by linarith) h0
      have w2 := mul_nonneg s00.le (sub_nonneg.2 hle)
      linarith
    · push Not at hle
      have k2 : c' * (hh 1 - hh 0) < (1 - y) * hh 0 := by rw [← T1]; linarith
      have k3 : s * (hh 1 - hh 0) ≤ 2 * c' * (hh 1 - hh 0) := mul_le_mul_of_nonneg_right (by linarith [k1 (by omega)]) (by linarith)
      have k4 : (x + 2 * (1 - y)) * hh 0 ≤ 1 * hh 0 := mul_le_mul_of_nonneg_right (by nlinarith [T2 (by omega)]) h0.le
      linarith
  · -- `m/2` odd, `q` odd
    rw [hf, ev] at r
    rw [show hh q = hh 1 by rw [hg, od], show hh (q + d + 1) = hh 0 by rw [hg, hf, show 2 * g + 1 + 2 * f + 1 = 2 * (g + f + 1) by ring, ev]]
    have k5 : c * hh 1 + s * hh 0 = x * hh 0 + c * (hh 1 - hh 0) := by rw [← T]; ring
    rw [k5]
    by_cases hle : hh 1 ≤ hh 0
    · have w1 : x * hh 0 < 1 * hh 0 := mul_lt_mul_of_pos_right (by linarith) h0
      have w2 := mul_nonneg c00.le (sub_nonneg.2 hle)
      linarith
    · push Not at hle
      have k2 : c' * (hh 1 - hh 0) < (1 - y) * hh 0 := by rw [← T1]; linarith
      have k3 : c * (hh 1 - hh 0) ≤ c' * (hh 1 - hh 0) := mul_le_mul_of_nonneg_right k0 (by linarith)
      have k4 : x * hh 0 ≤ y * hh 0 := mul_le_mul_of_nonneg_right Tq h0.le
      linarith
  · -- `m/2` even, `q` even
    rw [show hh q = hh 0 by rw [hg, ev], show hh (q + d + 1) = hh 0 by rw [hg, hf, show 2 * g + (2 * f + 1) + 1 = 2 * (g + f + 1) by ring, ev], ← add_mul, T]
    have w1 : x * hh 0 < 1 * hh 0 := mul_lt_mul_of_pos_right (by linarith) h0
    linarith
  · -- `m/2` even, `q` odd
    rw [hf, od] at r
    rw [show hh q = hh 1 by rw [hg, od], show hh (q + d + 1) = hh 1 by rw [hg, hf, show 2 * g + 1 + (2 * f + 1) + 1 = 2 * (g + f + 1) + 1 by ring, od], ← add_mul, T]
    rw [← add_mul, T1] at r
    exact (mul_le_mul_of_nonneg_right Tq hp1.le).trans_lt r

include R in
/-- **Theorem A**, the numbers: the rays of two places at the distance `δ`, `2 ≤ δ ≤ m - 1`, are not both tight -/
theorem Rk2.thmA {δ : ℕ} (h2 : 2 ≤ δ) (hδ : δ + 1 ≤ m) (hF : Bnd θ ψ hh (wav A B C D)) (t1 : wav A B C D 0 0 = hh 0) (t2 : wav A B C D (δ * θ) (δ * ψ) = hh δ) : False := by
  obtain ⟨C₀, hC⟩ : ∃ x, x = cos (δ * θ / 2) * cos (δ * ψ / 2) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ x, x = sin (δ * θ / 2) * sin (δ * ψ / 2) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ x, x = cos (θ / 2) * cos (ψ / 2) := ⟨_, rfl⟩
  obtain ⟨K', hK'⟩ : ∃ x, x = sin (θ / 2) * sin (ψ / 2) := ⟨_, rfl⟩
  obtain ⟨c0, s0, c1, s1, k0, k1, g1, g2, T, T2, k2, k3⟩ := R.coef h2 hδ hC hS hK hK'
  have h0 := R.pos 0
  have ht := R.ht
  have hp := R.hp
  obtain ⟨E, hE⟩ : ∃ x, x = wav A B C D (δ * θ / 2) (δ * ψ / 2) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ x, x = wav A B C D (δ * θ / 2 + π / 2) (δ * ψ / 2 + π / 2) := ⟨_, rfl⟩
  have m0 := wav_mid (A := A) (B := B) (C := C) (D := D) (δ * θ / 2) (δ * ψ / 2) (δ * θ / 2) (δ * ψ / 2)
  rw [sub_self, sub_self, add_halves, add_halves, t1, t2, ← hC, ← hS, ← hE, ← hG] at m0
  have m1 := wav_mid (A := A) (B := B) (C := C) (D := D) (δ * θ / 2) (δ * ψ / 2) (θ / 2) (ψ / 2)
  rw [← hK, ← hK', ← hE, ← hG] at m1
  have m2 := wav_mid (A := A) (B := B) (C := C) (D := D) (δ * θ / 2 + π / 2) (δ * ψ / 2 + π / 2) (θ / 2) (ψ / 2)
  rw [← hK, ← hK', ← hG, show δ * θ / 2 + π / 2 + π / 2 = δ * θ / 2 + π by ring, show δ * ψ / 2 + π / 2 + π / 2 = δ * ψ / 2 + π by ring, wav_pi, ← hE] at m2
  rcases Nat.even_or_odd' m with ⟨e, he | he⟩
  · obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
    have hm' : (m : ℝ) = 2 * (d + 1) := by exact_mod_cast he
    rcases Nat.even_or_odd' δ with ⟨q, hq | hq⟩
    · -- both are rays
      have hq' : (δ : ℝ) = 2 * q := by exact_mod_cast hq
      have e1 : E ≤ hh q := by
        have := hF q q
        rw [hE, show (δ : ℝ) * θ / 2 = ((q : ℤ) : ℝ) * θ by rw [hq']; push_cast; ring, show (δ : ℝ) * ψ / 2 = q * ψ by rw [hq']; ring]; exact this
      have e2 : G ≤ hh (q + d + 1) := by
        have := hF (q + d + 2) (q + d + 1)
        rw [hG, show (δ : ℝ) * θ / 2 + π / 2 = ((q + d + 2 : ℤ) : ℝ) * θ by rw [hq', ← ht, hm']; push_cast; ring, show (δ : ℝ) * ψ / 2 + π / 2 = ((q + d + 1 : ℕ) : ℝ) * ψ by rw [hq', ← hp, hm']; push_cast; ring]; exact this
      have c := R.cost (q := q) (by omega) he (by omega)
      rw [show (q : ℝ) * θ = δ * θ / 2 by rw [hq']; ring, show (q : ℝ) * ψ = δ * ψ / 2 by rw [hq']; ring, ← hC, ← hS] at c
      have h4 : hh δ = hh 0 := by have := R.even_eq 0 q; rwa [zero_add, ← hq] at this
      rw [h4] at m0
      have := mul_le_mul_of_nonneg_left e1 c0.le
      have := mul_le_mul_of_nonneg_left e2 s0.le
      linarith
    · -- none is a ray
      have hq' : (δ : ℝ) = 2 * q + 1 := by exact_mod_cast hq
      have hc : ∀ b, hh b + hh (b + 1) = hh 0 + hh 1 := fun b => by
        induction b with
        | zero => rfl
        | succ b ih => rw [R.two]; linarith
      have e1 : 2 * K * E + 2 * K' * G ≤ hh 0 + hh 1 := by
        rw [← m1, ← hc q]
        have a1 := hF q q
        have a2 := hF (q + 1) (q + 1)
        rw [show (δ : ℝ) * θ / 2 - θ / 2 = ((q : ℤ) : ℝ) * θ by rw [hq']; push_cast; ring, show (δ : ℝ) * ψ / 2 - ψ / 2 = q * ψ by rw [hq']; ring,
          show (δ : ℝ) * θ / 2 + θ / 2 = ((q + 1 : ℤ) : ℝ) * θ by rw [hq']; push_cast; ring, show (δ : ℝ) * ψ / 2 + ψ / 2 = ((q + 1 : ℕ) : ℝ) * ψ by rw [hq']; push_cast; ring]
        exact add_le_add a1 a2
      have e2 : 2 * K * G + 2 * K' * E ≤ hh 0 + hh 1 := by
        rw [← m2, ← hc (q + d + 1)]
        have a1 := hF (q + d + 2) (q + d + 1)
        have a2 := hF (q + d + 3) (q + d + 1 + 1)
        rw [show (δ : ℝ) * θ / 2 + π / 2 - θ / 2 = ((q + d + 2 : ℤ) : ℝ) * θ by rw [hq', ← ht, hm']; push_cast; ring, show (δ : ℝ) * ψ / 2 + π / 2 - ψ / 2 = ((q + d + 1 : ℕ) : ℝ) * ψ by rw [hq', ← hp, hm']; push_cast; ring,
          show (δ : ℝ) * θ / 2 + π / 2 + θ / 2 = ((q + d + 3 : ℤ) : ℝ) * θ by rw [hq', ← ht, hm']; push_cast; ring, show (δ : ℝ) * ψ / 2 + π / 2 + ψ / 2 = ((q + d + 1 + 1 : ℕ) : ℝ) * ψ by rw [hq', ← hp, hm']; push_cast; ring]
        exact add_le_add a1 a2
      have h4 : hh δ = hh 1 := by have := R.even_eq 1 q; rwa [add_comm, ← hq] at this
      rw [h4] at m0
      have h1 := R.pos 1
      have j1 := mul_le_mul_of_nonneg_left e1 (sub_nonneg.2 g1.le)
      have j2 := mul_le_mul_of_nonneg_left e2 (sub_nonneg.2 g2.le)
      have j3 : (K ^ 2 - K' ^ 2) * (hh 0 + hh 1) = (C₀ * K - S * K') * (2 * K * E + 2 * K' * G) + (S * K - C₀ * K') * (2 * K * G + 2 * K' * E) := by rw [m0]; ring
      have j4 : (C₀ + S) * ((K - K') * (hh 0 + hh 1)) < (K + K') * ((K - K') * (hh 0 + hh 1)) := by
        refine mul_lt_mul_of_pos_right ?_ (mul_pos (by linarith) (by linarith))
        have : 0 < (1 - (K + K')) * (2 * (K + K') + 1) := mul_pos (by linarith) (by linarith)
        linarith
      linarith
  · -- `m` odd: the heights are equal
    have cst := R.const ⟨e, he⟩
    have hm' : (m : ℝ) = 2 * e + 1 := by exact_mod_cast he
    rw [cst δ] at m0
    rcases Nat.even_or_odd' δ with ⟨q, hq | hq⟩
    · have hq' : (δ : ℝ) = 2 * q := by exact_mod_cast hq
      have e1 : E ≤ hh 0 := by
        have := hF q q
        rw [cst] at this
        rw [hE, show (δ : ℝ) * θ / 2 = ((q : ℤ) : ℝ) * θ by rw [hq']; push_cast; ring, show (δ : ℝ) * ψ / 2 = q * ψ by rw [hq']; ring]; exact this
      have e2 : 2 * K * G + 2 * K' * E ≤ hh 0 + hh 0 := by
        rw [← m2]
        have a1 := hF (q + e + 1) (q + e)
        have a2 := hF (q + e + 2) (q + e + 1)
        rw [cst] at a1 a2
        rw [show (δ : ℝ) * θ / 2 + π / 2 - θ / 2 = ((q + e + 1 : ℤ) : ℝ) * θ by rw [hq', ← ht, hm']; push_cast; ring, show (δ : ℝ) * ψ / 2 + π / 2 - ψ / 2 = ((q + e : ℕ) : ℝ) * ψ by rw [hq', ← hp, hm']; push_cast; ring,
          show (δ : ℝ) * θ / 2 + π / 2 + θ / 2 = ((q + e + 2 : ℤ) : ℝ) * θ by rw [hq', ← ht, hm']; push_cast; ring, show (δ : ℝ) * ψ / 2 + π / 2 + ψ / 2 = ((q + e + 1 : ℕ) : ℝ) * ψ by rw [hq', ← hp, hm']; push_cast; ring]
        exact add_le_add a1 a2
      have j1 := mul_le_mul_of_nonneg_left e1 (sub_nonneg.2 g1.le)
      have j2 := mul_le_mul_of_nonneg_left e2 s0.le
      have j3 : K * (hh 0 + hh 0) = 2 * ((C₀ * K - S * K') * E) + S * (2 * K * G + 2 * K' * E) := by rw [m0]; ring
      have j4 : (C₀ * K - S * K' + S) * hh 0 < K * hh 0 := by
        refine mul_lt_mul_of_pos_right ?_ h0
        have z0 : 0 < 1 - (K + K') := by linarith
        have z1 : S * (1 - (K + K')) ≤ 1 * (1 - (K + K')) := mul_le_mul_of_nonneg_right (by linarith) z0.le
        have z2 : 3 / 4 * (2 * (1 - (K + K')) * (1 + (K + K'))) ≤ K * (1 - (C₀ + S)) := mul_le_mul k3 (by linarith) (mul_pos (mul_pos two_pos z0) (by linarith)).le (by linarith)
        have z3 : (1 - (K + K')) * 1 < (1 - (K + K')) * (3 / 2 * (1 + (K + K'))) := mul_lt_mul_of_pos_left (by linarith) z0
        linarith
      linarith
    · have hq' : (δ : ℝ) = 2 * q + 1 := by exact_mod_cast hq
      have e1 : G ≤ hh 0 := by
        have := hF (q + e + 2) (q + e + 1)
        rw [cst] at this
        rw [hG, show (δ : ℝ) * θ / 2 + π / 2 = ((q + e + 2 : ℤ) : ℝ) * θ by rw [hq', ← ht, hm']; push_cast; ring, show (δ : ℝ) * ψ / 2 + π / 2 = ((q + e + 1 : ℕ) : ℝ) * ψ by rw [hq', ← hp, hm']; push_cast; ring]; exact this
      have e2 : 2 * K * E + 2 * K' * G ≤ hh 0 + hh 0 := by
        rw [← m1]
        have a1 := hF q q
        have a2 := hF (q + 1) (q + 1)
        rw [cst] at a1 a2
        rw [show (δ : ℝ) * θ / 2 - θ / 2 = ((q : ℤ) : ℝ) * θ by rw [hq']; push_cast; ring, show (δ : ℝ) * ψ / 2 - ψ / 2 = q * ψ by rw [hq']; ring,
          show (δ : ℝ) * θ / 2 + θ / 2 = ((q + 1 : ℤ) : ℝ) * θ by rw [hq']; push_cast; ring, show (δ : ℝ) * ψ / 2 + ψ / 2 = ((q + 1 : ℕ) : ℝ) * ψ by rw [hq']; push_cast; ring]
        exact add_le_add a1 a2
      have j1 := mul_le_mul_of_nonneg_left e1 (sub_nonneg.2 g2.le)
      have j2 := mul_le_mul_of_nonneg_left e2 c0.le
      have j3 : K * (hh 0 + hh 0) = 2 * ((S * K - C₀ * K') * G) + C₀ * (2 * K * E + 2 * K' * G) := by rw [m0]; ring
      have j4 : (S * K - C₀ * K' + C₀) * hh 0 < K * hh 0 := by
        refine mul_lt_mul_of_pos_right ?_ h0
        have z0 : 0 < 1 - (K + K') := by linarith
        have z1 : C₀ * (1 - (K + K')) ≤ 1 * (1 - (K + K')) := mul_le_mul_of_nonneg_right (by linarith) z0.le
        have z2 : 3 / 4 * (2 * (1 - (K + K')) * (1 + (K + K'))) ≤ K * (1 - (C₀ + S)) := mul_le_mul k3 (by linarith) (mul_pos (mul_pos two_pos z0) (by linarith)).le (by linarith)
        have z3 : (1 - (K + K')) * 1 < (1 - (K + K')) * (3 / 2 * (1 + (K + K'))) := mul_lt_mul_of_pos_left (by linarith) z0
        linarith
      linarith

include R in
/-- **Section 5.1**, the numbers: `y = l_0`, `y' = l_r` with `r ≥ δ + 1` -/
theorem Rk2.thmE {δ r : ℕ} (h2 : 2 ≤ δ) (hr : δ + 1 ≤ r) (hrm : r + 1 ≤ m) (hF : Bnd θ ψ hh (wav A B C D)) (t1 : wav A B C D 0 0 = hh 0) (t2 : wav A B C D (δ * θ) (r * ψ) = hh r) : False := by
  obtain ⟨h3, t0, tp, p3, t5⟩ := R.basic
  obtain ⟨c0, p0, s0, sp, cp, e0, e1⟩ := R.trig
  have hπ := pi_pos
  have h0 := R.pos 0
  have h1 := R.pos 1
  have ht := R.ht
  have hp := R.hp
  obtain ⟨p, q, hpq, hpq'⟩ : ∃ p q : ℕ, p + q = δ ∧ (q = p ∨ q = p + 1) := ⟨δ / 2, δ - δ / 2, by omega, by omega⟩
  have hδ : (δ : ℝ) = p + q := by exact_mod_cast hpq.symm
  have hrm' : (r : ℝ) + 1 ≤ m := by exact_mod_cast hrm
  have hr' : (δ : ℝ) + 1 ≤ r := by exact_mod_cast hr
  have dd : (2 : ℝ) ≤ δ := by exact_mod_cast h2
  have p0' : 0 < ψ := by linarith
  have qp : (q : ℝ) ≤ p + 1 := by exact_mod_cast (by omega : q ≤ p + 1)
  have pq : (p : ℝ) ≤ q := by exact_mod_cast (by omega : p ≤ q)
  have p1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have ang := mul_le_mul_of_nonneg_right (show (δ : ℝ) + 2 ≤ m by linarith) t0.le
  have w1 := mul_le_mul_of_nonneg_right hr' p0'.le
  have w2 := mul_le_mul_of_nonneg_right hrm' p0'.le
  have w4 := mul_le_mul_of_nonneg_right p1 t0.le
  have w5 := mul_le_mul_of_nonneg_right pq t0.le
  have w6 := mul_le_mul_of_nonneg_right qp t0.le
  have w7 := mul_le_mul_of_nonneg_right pq p0'.le
  have w8 := mul_le_mul_of_nonneg_right p1 p0'.le
  have w9 : (δ : ℝ) * θ = p * θ + q * θ := by rw [hδ]; ring
  have w10 : (δ : ℝ) * ψ = p * ψ + q * ψ := by rw [hδ]; ring
  have ht' := ht
  rw [add_mul] at ang w1 w2 w6 ht'
  rw [hp] at w2
  -- the relation of Lemma 1
  have sp0 : 0 ≤ sin (p * θ) := sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
  have sq0 : 0 ≤ sin (q * θ) := sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
  have r1 := wav_clock (A := A) (B := B) (C := C) (D := D) 0 (p * θ) θ 0
  have r2 := wav_clock (A := A) (B := B) (C := C) (D := D) (δ * θ) (-(q * θ)) (-θ) (r * ψ)
  rw [zero_add, t1] at r1
  rw [t2, show (δ : ℝ) * θ + -(q * θ) = p * θ by rw [hδ]; ring, show -((q : ℝ) * θ) + -θ = -(q * θ + θ) by ring, sin_neg, sin_neg, sin_neg] at r2
  have b1 : wav A B C D (0 - θ) 0 ≤ hh 0 := by have := hF (-1) 0; rwa [show ((-1 : ℤ) : ℝ) * θ = 0 - θ by push_cast; ring, Nat.cast_zero, zero_mul] at this
  have b2 : wav A B C D (δ * θ - -θ) (r * ψ) ≤ hh r := by have := hF (δ + 1) r; rwa [show ((δ + 1 : ℤ) : ℝ) * θ = δ * θ - -θ by push_cast; ring] at this
  have b3 : (sin (p * θ + θ) - sin (p * θ)) * hh 0 + (sin (q * θ + θ) - sin (q * θ)) * hh r ≤ sin θ * (wav A B C D (p * θ) 0 + wav A B C D (p * θ) (r * ψ)) := by
    have := mul_le_mul_of_nonneg_left b1 sp0
    have := mul_le_mul_of_nonneg_left b2 sq0
    linarith
  have m0 := wav_mid (A := A) (B := B) (C := C) (D := D) (p * θ) (r * ψ / 2) 0 (r * ψ / 2)
  rw [sub_self, sub_zero, add_zero, add_halves, cos_zero, sin_zero, one_mul, zero_mul, mul_zero, zero_mul, add_zero] at m0
  have cr : 0 < cos (r * ψ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have ev : ∀ e, hh (2 * e) = hh 0 := fun e => by have := R.even_eq 0 e; rwa [zero_add] at this
  have od : ∀ e, hh (2 * e + 1) = hh 1 := fun e => by have := R.even_eq 1 e; rwa [add_comm] at this
  rcases Nat.even_or_odd' r with ⟨e, he | he⟩
  · have he' : (r : ℝ) = 2 * e := by exact_mod_cast he
    have x1 : wav A B C D (p * θ) (r * ψ / 2) ≤ hh e := by have := hF p e; rwa [Int.cast_natCast, show (e : ℝ) * ψ = r * ψ / 2 by rw [he']; ring] at this
    have x2 : cos ψ * hh e ≤ cos θ * hh 0 := by
      rcases Nat.even_or_odd' e with ⟨f, hf | hf⟩
      · rw [hf, ev]; exact mul_le_mul_of_nonneg_right cp.le h0.le
      · rw [hf, od]; exact (R.condE 0).le
    have x3 : 2 * sin θ * cos ((δ + 1) / 2 * θ) ≤ (sin (p * θ + θ) - sin (p * θ)) + (sin (q * θ + θ) - sin (q * θ)) := by
      rcases hpq' with rfl | rfl
      · have y1 : sin (q * θ + θ) - sin (q * θ) = 2 * sin (θ / 2) * cos ((δ + 1) / 2 * θ) := by rw [sin_sub_sin, hδ]; congr 2 <;> ring_nf
        have y2 : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by rw [← sin_two_mul]; congr 1; ring
        have y3 : 0 < cos ((δ + 1) / 2 * θ) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        have y4 : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        rw [y1, y2]
        have := mul_nonneg (mul_pos y4 y3).le (sub_nonneg.2 (cos_le_one (θ / 2)))
        linarith
      · have y1 : sin ((p + 1 : ℕ) * θ + θ) - sin (p * θ) = 2 * sin θ * cos ((δ + 1) / 2 * θ) := by rw [sin_sub_sin, hδ]; congr 2 <;> (push_cast; ring_nf)
        have y2 : sin ((p + 1 : ℕ) * θ) = sin (p * θ + θ) := by congr 1; push_cast; ring
        rw [← y1, y2]; linarith
    have x4 : cos (r * ψ / 2) * cos θ < cos ψ * cos ((δ + 1) / 2 * θ) := by
      have y1 := fact (k := ((δ : ℝ) + 1) / 2) (by linarith) t0 tp (by linarith)
      have y2 : cos (r * ψ / 2) ≤ cos ((δ + 1) / 2 * ψ) := cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
      exact (mul_le_mul_of_nonneg_right y2 c0.le).trans_lt y1
    rw [he, ev, ← he, m0] at b3
    have z1 := mul_le_mul_of_nonneg_right x3 h0.le
    have z2 := mul_le_mul_of_nonneg_left x1 (mul_pos (mul_pos two_pos s0) cr).le
    have z3 : cos ψ * (sin θ * cos ((δ + 1) / 2 * θ) * hh 0) ≤ cos ψ * (sin θ * cos (r * ψ / 2) * hh e) := mul_le_mul_of_nonneg_left (by linarith) p0.le
    have z4 := mul_le_mul_of_nonneg_left x2 (mul_pos s0 cr).le
    have z5 := mul_lt_mul_of_pos_right x4 (mul_pos s0 h0)
    linarith
  · have he' : (r : ℝ) = 2 * e + 1 := by exact_mod_cast he
    have m1 := wav_mid (A := A) (B := B) (C := C) (D := D) (p * θ) (r * ψ / 2) 0 (ψ / 2)
    rw [sub_zero, add_zero, cos_zero, sin_zero, one_mul, zero_mul, mul_zero, zero_mul, add_zero] at m1
    have x1 : wav A B C D (p * θ) (r * ψ / 2 - ψ / 2) + wav A B C D (p * θ) (r * ψ / 2 + ψ / 2) ≤ hh 0 + hh 1 := by
      have y1 := hF p e
      have y2 := hF p (e + 1)
      rw [Int.cast_natCast, show (e : ℝ) * ψ = r * ψ / 2 - ψ / 2 by rw [he']; ring] at y1
      rw [Int.cast_natCast, show ((e + 1 : ℕ) : ℝ) * ψ = r * ψ / 2 + ψ / 2 by rw [he']; push_cast; ring] at y2
      rcases Nat.even_or_odd' e with ⟨f, hf | hf⟩
      · rw [show hh e = hh 0 by rw [hf, ev]] at y1; rw [show hh (e + 1) = hh 1 by rw [hf, od]] at y2; linarith
      · rw [show hh e = hh 1 by rw [hf, od]] at y1; rw [show hh (e + 1) = hh 0 by rw [hf, show 2 * f + 1 + 1 = 2 * (f + 1) by ring, ev]] at y2; linarith
    have cψ : 0 < cos (ψ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have sθ : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hrq : 2 * (q : ℝ) + 1 ≤ r := by exact_mod_cast (by omega : 2 * q + 1 ≤ r)
    have q1 : (1 : ℝ) ≤ q := by linarith
    have w3 := mul_le_mul_of_nonneg_right hrq p0'.le
    rw [add_mul] at w3
    have x2 : cos (r * ψ / 2) * cos (θ / 2) < cos (ψ / 2) * cos ((2 * q + 1) * (θ / 2)) := by
      have y1 := fact (k := 2 * (q : ℝ) + 1) (θ := θ / 2) (ψ := ψ / 2) (by linarith) (by linarith) (by linarith) (by linarith)
      have y2 : cos (r * ψ / 2) ≤ cos ((2 * q + 1) * (ψ / 2)) := cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
      exact (mul_le_mul_of_nonneg_right y2 (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).le).trans_lt y1
    have vq : sin (q * θ + θ) - sin (q * θ) = 2 * sin (θ / 2) * cos ((2 * q + 1) * (θ / 2)) := by rw [sin_sub_sin]; congr 2 <;> ring_nf
    have vp : sin (q * θ + θ) - sin (q * θ) ≤ sin (p * θ + θ) - sin (p * θ) := by
      have y1 : sin (p * θ + θ) - sin (p * θ) = 2 * sin (θ / 2) * cos ((2 * p + 1) * (θ / 2)) := by rw [sin_sub_sin]; congr 2 <;> ring_nf
      rw [vq, y1]
      refine mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)) (by linarith)
    have y2 : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by rw [← sin_two_mul]; congr 1; ring
    rw [he, od, ← he, m0] at b3
    have z1 := mul_le_mul_of_nonneg_right vp h0.le
    have z2 : (sin (q * θ + θ) - sin (q * θ)) * (hh 0 + hh 1) ≤ sin θ * (2 * cos (r * ψ / 2) * wav A B C D (p * θ) (r * ψ / 2)) := by linarith
    have z3 := mul_le_mul_of_nonneg_left x1 (mul_pos s0 cr).le
    have z4 := mul_le_mul_of_nonneg_left z2 cψ.le
    have z5 := mul_lt_mul_of_pos_right x2 (mul_pos (mul_pos two_pos sθ) (add_pos h0 h1))
    rw [m1] at z3
    rw [vq] at z4
    rw [y2] at z3 z4
    linarith

include R in
/-- **rank two, the numbers**: a pair `l_0` at the angle `0` and `l_r` at the angle `δ`, `0 < r < m`, `3 ≤ δ ≤ m - 1`, with `r ≠ δ - 1`, is not tight -/
theorem Rk2.core {δ r : ℕ} (h3 : 3 ≤ δ) (hδ : δ + 1 ≤ m) (hr : r + 1 ≠ δ) (hr0 : 0 < r) (hrm : r < m) (hF : Bnd θ ψ hh (wav A B C D)) (t1 : wav A B C D 0 0 = hh 0)
    (t2 : wav A B C D (δ * θ) (r * ψ) = hh r) : False := by
  rcases Nat.lt_trichotomy r δ with h | h | h
  · -- the other order
    obtain ⟨A', B', C', D', hs⟩ := wav_shift A B C D (δ * θ) (r * ψ)
    have R' := R.shift r
    have hF' : Bnd θ ψ (fun b => hh (r + b)) (wav A' B' C' D') := fun a b => by
      have := hF (δ + a) (r + b)
      rw [← hs, ← add_mul, ← add_mul]; push_cast at this; exact this
    have t1' : wav A' B' C' D' 0 0 = hh (r + 0) := by rw [← hs, add_zero, add_zero, add_zero, t2]
    have t2' : wav A' B' C' D' ((m + 2 - δ : ℕ) * θ) ((m - r : ℕ) * ψ) = hh (r + (m - r)) := by
      rw [← hs, Nat.cast_sub (by omega), Nat.cast_sub hrm.le, show (δ : ℝ) * θ + (((m + 2 : ℕ) : ℝ) - δ) * θ = 0 + π by rw [← R.ht]; push_cast; ring, show (r : ℝ) * ψ + ((m : ℝ) - r) * ψ = 0 + π by rw [← R.hp]; ring, wav_pi, t1,
        show r + (m - r) = 0 + m by omega, R.per]
    by_cases hr2 : r + 2 = δ
    · rw [show m - r = m + 2 - δ by omega] at t2'
      exact R'.thmA (by omega) (by omega) hF' t1' t2'
    · exact R'.thmE (by omega) (by omega) (by omega) hF' t1' t2'
  · subst h; exact R.thmA (by omega) hδ hF t1 t2
  · exact R.thmE (by omega) (by omega) (by omega) hF t1 t2
end Num

end FANTHM2

namespace FANTHM2

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix
open FANROWCERT (IsHeight Below RayOf Excluded O1Pair ray IsRowMatrix car rr car_spec rowMatrix_ex N_mul rowfacts height_eq zL_add_L wt_ne rho_ne)
open FANTIGHT (Common HBound CondE Rm_zL)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section PartG
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

/-! ## Part 2. Rank two: the vectors, the rows of `N(W)`, the pairs of rays -/

theorem xw_per (K q : ℕ) : xw cs χ (q + K * (2 * χ.order)) = xw cs χ q := by
  induction K with
  | zero => simp
  | succ K ih => rw [show q + (K + 1) * (2 * χ.order) = 2 * χ.order + (q + K * (2 * χ.order)) by ring, gam_pow, ih]

theorem lv_perK (K q : ℕ) (j : B) : lv cs χ ω (q + K * (2 * χ.order), j) = lv cs χ ω (q, j) := by unfold lv; rw [xw_per]

theorem lv_pow (K q : ℕ) (j : B) : lv cs χ ω (q + 2 * K, j) = ϱ ((χ.prod true * χ.prod false) ^ K) (lv cs χ ω (q, j)) := by
  induction K with
  | zero => simp
  | succ K ih => rw [show q + 2 * (K + 1) = q + 2 * K + 2 by ring, lv_two, ih, ← F16.Glue.geometricRepresentation_mul_apply, pow_succ']

theorem mr_e (e K : ℕ) (he : e ≤ 1) : mr cs χ (e + K * (2 * χ.order)) = cl cs χ e := by
  unfold mr
  rw [show e + K * (2 * χ.order) + 1 = e + 1 + K * (2 * χ.order) by ring, xw_per, xw_per]
  have h1 := xw_one cs χ
  have h2 : ∀ l, xw cs χ (l + 1) = xw cs χ l * cl cs χ l := fun _ => rfl
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
  · rw [h1, one_mul]
    have h3 := h2 0
    rw [zero_add, h1] at h3
    exact inv_eq_of_mul_eq_one_right h3.symm
  · rw [h2, h1, inv_one, mul_one, one_mul]

section Rk
variable (hc : Fintype.card B = 2) {m : ℕ} (hm : ∀ i j : B, i ≠ j → M i j = m)
variable {a : ℕ → B} (a1 : ∀ q, bit χ (a q) = q % 2) (a2 : ∀ q l, bit χ l = q % 2 → l = a q)

include a1 a2 in
theorem cl_a (q : ℕ) : cl cs χ q = cs.simple (a q) := by
  classical
  have h0 : (Finset.univ.filter fun i => χ.colour i = decide (q % 2 = 1)) = {a q} := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [col_iff cs χ l q]
    exact ⟨a2 q l, fun h => h ▸ a1 q⟩
  unfold cl Bicolouring.prod
  exact (Finset.noncommProd_congr h0 (fun _ _ => rfl) _).trans (Finset.noncommProd_singleton _ _)

include hω in
theorem lv_base (j : B) : ∃ q, 1 ≤ q ∧ bit χ j = q % 2 ∧ ω j = lv cs χ ω (q, j) := by
  have h1 : ω j = lv cs χ ω (1, j) := by unfold lv; rw [xw_one, F16.Glue.geometricRepresentation_one_apply]
  have hb := bit_le χ j
  rcases (by omega : bit χ j = 1 ∨ bit χ j = 0) with h | h
  · exact ⟨1, le_rfl, h, h1⟩
  · exact ⟨2, by omega, h, by rw [h1, FANTIGHT.lv_next hω (q := 1) (by omega)]⟩

include hω a1 a2 in
/-- **the orbits in rank two**: each vector `g ω_j` is the vector of a place of the node `j` -/
theorem orbit_rk (g : W) (j : B) : ∃ q, 1 ≤ q ∧ bit χ j = q % 2 ∧ ϱ g (ω j) = lv cs χ ω (q, j) := by
  induction g using cs.simple_induction_left with
  | one => obtain ⟨q, h0, h1, h2⟩ := lv_base (cs := cs) (χ := χ) hω j; exact ⟨q, h0, h1, by rw [F16.Glue.geometricRepresentation_one_apply]; exact h2⟩
  | mul_simple_left g i ih =>
    obtain ⟨q, h0, h1, h2⟩ := ih
    have hb := bit_le χ i
    have ho := ord_pos cs χ
    have e1 : cs.simple i = mr cs χ (bit χ i + q * (2 * χ.order)) := by
      rw [mr_e _ _ hb, cl_a a1 a2, ← a2 (bit χ i) i (by omega)]
    have h3 : q * 1 ≤ q * (2 * χ.order) := Nat.mul_le_mul_left _ (by omega)
    have h4 : q * (2 * χ.order) = 2 * (q * χ.order) := by ring
    refine ⟨2 * (bit χ i + q * (2 * χ.order) + 1) - q, by omega, by omega, ?_⟩
    rw [F16.Glue.geometricRepresentation_mul_apply, h2, e1, mr_lv cs χ hω _ (by omega) h1]

include hω hM hc hm a1 a2 in
theorem lv_neg (q : ℕ) : lv cs χ ω (q + m, a (q + m)) = -lv cs χ ω (q, a q) := by
  have h3 := (FANROWRK2.nodes (cs := cs) (χ := χ) hM hc hm).1
  have sf := FANROWRK2.sin_f h3
  have h := FANROWRK2.sine_rk hω hm a1 a2 (cs := cs) (χ := χ) q m
  have e : (m : ℝ) * (Real.pi / m) = Real.pi := by have : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
                                                   field_simp
  rw [sub_mul, e, one_mul, Real.sin_pi, zero_smul, zero_sub, Real.sin_pi_sub, ← smul_neg] at h
  exact smul_right_injective _ sf.ne' h

include hω hM hc hm a1 a2 in
/-- **pairs of vectors in rank two**: up to one element of `W` they are the vectors of two places at a distance `r ≤ m` -/
theorem pair_rk (g g' : W) (i j : B) : ∃ (g₁ : W) (q r : ℕ), r ≤ m ∧ i = a q ∧ j = a (q + r) ∧ ϱ g (ω i) = ϱ g₁ (lv cs χ ω (q, a q)) ∧ ϱ g' (ω j) = ϱ g₁ (lv cs χ ω (q + r, a (q + r))) := by
  have h3 := (FANROWRK2.nodes (cs := cs) (χ := χ) hM hc hm).1
  have ho := FANROWRK2.order_eq (cs := cs) (χ := χ) hM hc hm
  obtain ⟨q₀, k0, k1, k2⟩ := lv_base (cs := cs) (χ := χ) hω i
  obtain ⟨q', l0, l1, l2⟩ := orbit_rk hω a1 a2 (cs := cs) (χ := χ) (g⁻¹ * g') j
  have l3 : ϱ g' (ω j) = ϱ g (lv cs χ ω (q', j)) := by rw [← l2, ← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel_left]
  -- the first place late enough, the second one in the next period
  obtain ⟨Q, hQ, hQ1, hQ2⟩ : ∃ Q, 2 * m ≤ Q ∧ bit χ i = Q % 2 ∧ ω i = lv cs χ ω (Q, i) := ⟨q₀ + 1 * (2 * χ.order), by omega, by omega, by rw [lv_perK]; exact k2⟩
  obtain ⟨r, hr, hr1, hr2⟩ : ∃ r, r < 2 * m ∧ bit χ j = (Q + r) % 2 ∧ lv cs χ ω (q', j) = lv cs χ ω (Q + r, j) := by
    have hd := Nat.div_add_mod (q' + Q * (2 * m) - Q) (2 * m)
    have hl := Nat.mod_lt (q' + Q * (2 * m) - Q) (show 0 < 2 * m by omega)
    have hle : Q * 1 ≤ Q * (2 * m) := Nat.mul_le_mul_left _ (by omega)
    generalize (q' + Q * (2 * m) - Q) % (2 * m) = r at *
    generalize (q' + Q * (2 * m) - Q) / (2 * m) = K at *
    have e2 : q' + Q * (2 * m) = Q + r + K * (2 * m) := by rw [mul_comm K]; omega
    refine ⟨r, hl, ?_, ?_⟩
    · have e3 : q' + 2 * (Q * m) = Q + r + 2 * (K * m) := by linarith
      omega
    · rw [← lv_perK (cs := cs) (χ := χ) Q q' j, ← lv_perK (cs := cs) (χ := χ) K (Q + r) j, ho, e2]
  have hi := a2 Q i hQ1
  have hj := a2 (Q + r) j hr1
  rcases Nat.lt_or_ge m r with h | h
  · -- the mirror of the first place
    refine ⟨g * mr cs χ (Q - 1), Q, 2 * m - r, by omega, hi, a2 _ _ (by omega), ?_, ?_⟩
    · rw [F16.Glue.geometricRepresentation_mul_apply, mr_lv cs χ hω _ (by omega) (a1 Q), show 2 * (Q - 1 + 1) - Q = Q by omega, ← hi, ← hQ2]
    · rw [← a2 (Q + (2 * m - r)) j (by omega), F16.Glue.geometricRepresentation_mul_apply, mr_lv cs χ hω _ (by omega) (by omega), l3, hr2,
        ← lv_perK (cs := cs) (χ := χ) 1 (2 * (Q - 1 + 1) - (Q + (2 * m - r))) j, ho]
      rw [show 2 * (Q - 1 + 1) - (Q + (2 * m - r)) + 1 * (2 * m) = Q + r by omega]
  · exact ⟨g, Q, r, h, hi, hj, by rw [← hi, ← hQ2], by rw [← hj, ← hr2, l3]⟩

include hω hm a1 a2 in
/-- the vectors of the places in rank two, by cosines and sines -/
theorem lv_cs (h3 : 3 ≤ m) (q b : ℕ) : lv cs χ ω (q + b, a (q + b)) = Real.cos (b * (Real.pi / m)) • lv cs χ ω (q, a q) +
    Real.sin (b * (Real.pi / m)) • ((Real.sin (Real.pi / m))⁻¹ • (lv cs χ ω (q + 1, a (q + 1)) - Real.cos (Real.pi / m) • lv cs χ ω (q, a q))) := by
  have sf := FANROWRK2.sin_f h3
  refine smul_right_injective _ sf.ne' ?_
  show Real.sin (Real.pi / m) • _ = Real.sin (Real.pi / m) • _
  rw [FANROWRK2.sine_rk hω hm a1 a2, smul_add, smul_comm (Real.sin (Real.pi / m)) (Real.sin (b * (Real.pi / m))), smul_inv_smul₀ sf.ne', sub_mul, one_mul, Real.sin_sub]
  module

theorem split_pair (c s x y : ℝ) (u w : B →₀ ℝ) : (c • (x • u + y • w), s • (x • u + y • w)) =
    (c * x) • ((u, 0) : (B →₀ ℝ) × (B →₀ ℝ)) + (c * y) • ((w, 0) : (B →₀ ℝ) × (B →₀ ℝ)) + (s * x) • ((0, u) : (B →₀ ℝ) × (B →₀ ℝ)) + (s * y) • ((0, w) : (B →₀ ℝ) × (B →₀ ℝ)) := by
  refine Prod.ext ?_ ?_
  · show c • (x • u + y • w) = (c * x) • u + (c * y) • w + (s * x) • (0 : B →₀ ℝ) + (s * y) • (0 : B →₀ ℝ)
    module
  · show s • (x • u + y • w) = (c * x) • (0 : B →₀ ℝ) + (c * y) • (0 : B →₀ ℝ) + (s * x) • u + (s * y) • w
    module

include hω hm a1 a2 in
/-- a real linear function on the rays of rank two is a wave in two angles -/
theorem wave_rk (h3 : 3 ≤ m) (q : ℕ) (L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ) : ∃ A₁ A₂ A₃ A₄ : ℝ, ∀ (n : ℤ) (b : ℕ),
    L (zL χ n (lv cs χ ω (q + b, a (q + b)))) = wav A₁ A₂ A₃ A₄ (n * ang χ) (b * (Real.pi / m)) := by
  refine ⟨L (lv cs χ ω (q, a q), 0), L ((Real.sin (Real.pi / m))⁻¹ • (lv cs χ ω (q + 1, a (q + 1)) - Real.cos (Real.pi / m) • lv cs χ ω (q, a q)), 0),
    L (0, lv cs χ ω (q, a q)), L (0, (Real.sin (Real.pi / m))⁻¹ • (lv cs χ ω (q + 1, a (q + 1)) - Real.cos (Real.pi / m) • lv cs χ ω (q, a q))), fun n b => ?_⟩
  rw [lv_cs hω hm a1 a2 h3 q b, zL_apply]
  unfold wav
  generalize (Real.sin (Real.pi / m))⁻¹ • (lv cs χ ω (q + 1, a (q + 1)) - Real.cos (Real.pi / m) • lv cs χ ω (q, a q)) = w
  generalize lv cs χ ω (q, a q) = u
  generalize Real.cos (b * (Real.pi / m)) = x
  generalize Real.sin (b * (Real.pi / m)) = y
  have e : (Real.cos (n * ang χ) • (x • u + y • w), Real.sin (n * ang χ) • (x • u + y • w)) =
      (Real.cos (n * ang χ) * x) • ((u, 0) : (B →₀ ℝ) × (B →₀ ℝ)) + (Real.cos (n * ang χ) * y) • ((w, 0) : (B →₀ ℝ) × (B →₀ ℝ)) +
        (Real.sin (n * ang χ) * x) • ((0, u) : (B →₀ ℝ) × (B →₀ ℝ)) + (Real.sin (n * ang χ) * y) • ((0, w) : (B →₀ ℝ) × (B →₀ ℝ)) := by
    exact split_pair _ _ _ _ _ _
  rw [e, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  simp only [smul_eq_mul]; ring

variable {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N)

include hω hM hc hm a1 a2 hN in
/-- **the rows (2.2) of `N(W)`** in rank two for `m = 2 (d + 1)`: the carrier is one place at half a turn. -/
theorem row_even {d : ℕ} (hd : m = 2 * (d + 1)) (H : B → ℝ) (s : ℕ) :
    (N *ᵥ H) (a s) = 2 * (Real.cos (ang χ) * Real.cos (Real.pi / m) * H (a (s + 1)) + Real.sin (ang χ) * Real.sin (Real.pi / m) * H (a (s + d))) := by
  classical
  obtain ⟨P, hP⟩ := rowMatrix_ex (cs := cs) (χ := χ) hω hM
  have h3 := (FANROWRK2.nodes (cs := cs) (χ := χ) hM hc hm).1
  have ho := FANROWRK2.order_eq (cs := cs) (χ := χ) hM hc hm
  have sf := FANROWRK2.sin_f h3
  have h3' : (3 : ℝ) ≤ m := by exact_mod_cast h3
  set f := Real.pi / m with hf
  have hff : (m : ℝ) * f = Real.pi := by rw [hf]; field_simp
  have hang' : ((m : ℝ) + 2) * ang χ = Real.pi := by have := ang_mul χ; rwa [ho] at this
  have hd' : (m : ℝ) = 2 * (d + 1) := by exact_mod_cast hd
  -- a late time
  have hper : ∀ q K, a (q + 2 * K) = a q := fun q K => (a2 q _ (by rw [a1]; omega))
  obtain ⟨q, hq⟩ : ∃ q, q + d = s + 2 * m := ⟨s + 2 * m - d, by omega⟩
  have e1 := FANROWRK2.sine_rk hω hm a1 a2 (cs := cs) (χ := χ) q d
  have e2 := FANROWRK2.sine_rk hω hm a1 a2 (cs := cs) (χ := χ) q (d + 2)
  rw [← hf] at e1 e2
  have hdf : ((d : ℝ) + 1) * f = Real.pi / 2 := by rw [hd'] at hff; linarith
  have C : CarrierAt cs χ ω (q + d + 1) (a (q + d)) {(q, a q)} (fun _ => 2 * Real.sin f) := by
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx y hy hne _ => ?_, fun x _ => by linarith, ?_⟩
    · rw [Finset.mem_singleton.1 hx]; dsimp only; omega
    · rw [Finset.mem_singleton.1 hx]; exact a1 q
    · exact absurd ((Finset.mem_singleton.1 hx).trans (Finset.mem_singleton.1 hy).symm) hne
    · rw [Finset.sum_singleton, show q + d + 1 - 1 = q + d from rfl, show q + d + 1 + 1 = q + (d + 2) by ring]
      have e3 : a (q + (d + 2)) = a (q + d) := by rw [← add_assoc]; exact FANROWRK2.a_two a1 a2 _
      rw [e3] at e2
      refine smul_right_injective _ sf.ne' ?_
      show Real.sin f • _ = Real.sin f • _
      rw [smul_sub, e1, e2]
      have k1 : Real.sin ((d : ℝ) * f) = Real.cos f := by rw [show (d : ℝ) * f = Real.pi / 2 - f by linarith, Real.sin_pi_div_two_sub]
      have k2 : Real.sin (((d + 2 : ℕ) : ℝ) * f) = Real.cos f := by rw [show ((d + 2 : ℕ) : ℝ) * f = f + Real.pi / 2 by push_cast; linarith, Real.sin_add_pi_div_two]
      have k3 : Real.sin (((d : ℝ) - 1) * f) = 1 - 2 * Real.sin f ^ 2 := by
        rw [show ((d : ℝ) - 1) * f = Real.pi / 2 - 2 * f by linarith, Real.sin_pi_div_two_sub, Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq f]
      have k4 : Real.sin ((((d + 2 : ℕ) : ℝ) - 1) * f) = 1 := by rw [show (((d + 2 : ℕ) : ℝ) - 1) * f = Real.pi / 2 by push_cast; linarith, Real.sin_pi_div_two]
      rw [k1, k2, k3, k4]; module
  have hs' : χ.order ≤ q + d + 1 := by omega
  have r := N_mul hω hM hP hN hs' (a1 (q + d)) H
  obtain ⟨c1, c2⟩ := (car_spec hω hM hs' (a1 (q + d))).2 _ _ C
  rw [← c1, Finset.sum_singleton] at r
  have hta : ta χ (q + d + 1) (q, a q) = Real.pi / 2 := by unfold ta; push_cast; rw [hd'] at hang'; linarith
  have hPm : ∑ j, P (a (q + d)) j * H j = 2 * Real.cos (ang χ) * Real.cos f * H (a (q + d + 1)) := by
    rw [Finset.sum_eq_single (a (q + d + 1))]
    · rw [FANROWRK2.P_all hω hM hc hm hP (FANROWRK2.a_ne a1 (q + d))]
      unfold FANROWRK2.pm
      rw [if_pos ⟨d + 1, by omega⟩, show Real.pi / ((m : ℝ) + 2) = ang χ by rw [← hang']; field_simp]
    · intro l _ hl
      have b1 := bit_le χ l
      rw [((rowfacts hω hM hP hs' (a1 (q + d))).2 l).2.2.2.2.1 (by by_contra h6; exact hl (a2 (q + d + 1) l (by omega))), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hr : rr χ (q + d + 1) (car cs χ ω (q + d + 1) (a (q + d))).2 (q, a q) = Real.sin (ang χ) * (2 * Real.sin f) := by
    unfold rr; rw [← c2 _ (Finset.mem_singleton_self _), hta, Real.sin_pi_div_two, div_one]
  rw [hPm, hr] at r
  have x1 : a (q + d) = a s := by rw [hq]; exact hper s m
  have x2 : a (q + d + 1) = a (s + 1) := by rw [hq, show s + 2 * m + 1 = s + 1 + 2 * m by ring]; exact hper (s + 1) m
  have x3 : a q = a (s + d) := by rw [← hper q d, show q + 2 * d = s + d + 2 * m by omega]; exact hper (s + d) m
  rw [x1, x2, x3] at r
  rw [r]; ring

include hω hM hc hm a1 a2 hN in
/-- the heights of rank two give the numbers `Rk2` -/
theorem mkRk2 {H : B → ℝ} (hH : IsHeight cs ω N H) (q : ℕ) : Rk2 m (ang χ) (Real.pi / m) fun b => H (a (q + b)) := by
  have h3 := (FANROWRK2.nodes (cs := cs) (χ := χ) hM hc hm).1
  have ho := FANROWRK2.order_eq (cs := cs) (χ := χ) hM hc hm
  have h3' : (3 : ℝ) ≤ m := by exact_mod_cast h3
  refine ⟨h3, by have := ang_mul χ; rwa [ho] at this, by field_simp, fun b => hH.1 _, fun b => by rw [← add_assoc, FANROWRK2.a_two a1 a2], fun hodd b => ?_, fun d hd s => ?_⟩
  · have h1 := lv_neg hω hM hc hm a1 a2 (cs := cs) (χ := χ) (q + b)
    unfold lv at h1
    have h2 := hH.2.1 (a (q + b)) (a (q + b + m)) ((xw cs χ (q + b + m))⁻¹ * xw cs χ (q + b)) (by
      rw [F16.Glue.geometricRepresentation_mul_apply, ← map_neg, ← h1, F16.Glue.geometricRepresentation_inv_apply_apply])
    rw [← h2]
    congr 1
    obtain ⟨e, he⟩ := hodd
    exact a2 _ _ (by rw [a1]; omega)
  · have r := hH.2.2 (a (q + s))
    rw [row_even hω hM hc hm a1 a2 hN hd H (q + s)] at r
    rw [← add_assoc, ← add_assoc]
    linarith

include hω hM hc hm hN in
/-- **Theorem D in rank two**: `Γ H < 2 cos θ H` for all heights with `N(W) H < 2 H` -/
theorem condE_rk {H : B → ℝ} (hH : IsHeight cs ω N H) : CondE χ H := by
  obtain ⟨h3, a, a1, a2⟩ := FANROWRK2.nodes (cs := cs) (χ := χ) hM hc hm
  intro i
  obtain ⟨q, rfl⟩ : ∃ q, i = a q := ⟨bit χ i, a2 (bit χ i) i (by have := bit_le χ i; omega)⟩
  have R := (mkRk2 hω hM hc hm a1 a2 hN hH 0).condE q
  rw [zero_add, zero_add] at R
  have e : (FANPERRON.Gam M *ᵥ H) (a q) = 2 * Real.cos (Real.pi / m) * H (a (q + 1)) := by
    show ∑ j, FANPERRON.Gam M (a q) j * H j = _
    rw [Finset.sum_eq_single (a (q + 1))]
    · rw [FANROWRK2.Gam_rk hm a1 a2]
    · intro l _ hl
      have b1 := bit_le χ l
      have b2 := a1 q
      have b3 : bit χ l ≠ (q + 1) % 2 := fun h => hl (a2 _ l h)
      rw [FANROWCERT.Gam_same (χ := χ) (by omega), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [e]; linarith

include hω hM hc hm a1 a2 hN in
/-- **the pairs of places in rank two**: tight rays `ζ^n g l_q`, `ζ^(n+δ) g l_(q+r)` with `3 ≤ δ ≤ m - 1`, `0 < r < m` have `r = δ - 1` -/
theorem places_rk {H : B → ℝ} (hH : IsHeight cs ω N H) {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : HBound cs χ ω H L) (n : ℤ) (g : W) {q r δ : ℕ} (h1 : 3 ≤ δ) (h2 : δ + 1 ≤ m) (h3 : 0 < r) (h4 : r < m)
    (t1 : L (zL χ n (ϱ g (lv cs χ ω (q, a q)))) = H (a q)) (t2 : L (zL χ (n + δ) (ϱ g (lv cs χ ω (q + r, a (q + r))))) = H (a (q + r))) : r + 1 = δ := by
  have hm3 := (FANROWRK2.nodes (cs := cs) (χ := χ) hM hc hm).1
  obtain ⟨A₁, A₂, A₃, A₄, hw⟩ := wave_rk hω hm a1 a2 (cs := cs) (χ := χ) hm3 q (L ∘ₗ zwL cs χ n g)
  have hw' : ∀ (n' : ℤ) (b : ℕ), L (zL χ (n + n') (ϱ g (lv cs χ ω (q + b, a (q + b))))) = wav A₁ A₂ A₃ A₄ (n' * ang χ) (b * (Real.pi / m)) := fun n' b => by
    rw [← hw, LinearMap.comp_apply, Rm_zL]
  by_contra hr
  refine (mkRk2 hω hM hc hm a1 a2 hN hH q).core (A := A₁) (B := A₂) (C := A₃) (D := A₄) h1 h2 hr h3 h4 (fun n' b => ?_) ?_ ?_
  · rw [← hw']; unfold lv; rw [← F16.Glue.geometricRepresentation_mul_apply]; exact hL _ _ _
  · have := hw' 0 0
    rw [Int.cast_zero, Nat.cast_zero, zero_mul, zero_mul, add_zero, add_zero, t1] at this
    exact this.symm
  · have := hw' δ r
    rw [t2, Int.cast_natCast] at this
    exact this.symm

variable {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

include hω hM hk in
/-- two places at the distance `δ - 1`: the rays at the angle `δ` lie in a common cone ("linked"; every `W`) -/
theorem linked {q r : ℕ} {i j : B} (hi : bit χ i = q % 2) (hj : bit χ j = (q + r) % 2) (hr : r ≤ χ.order) (n : ℤ) (g : W) :
    Common cs χ ω k (zL χ n (ϱ g (lv cs χ ω (q, i)))) (zL χ (n + (r + 1 : ℕ)) (ϱ g (lv cs χ ω (q + r, j)))) := by
  obtain ⟨e, K, he, rfl⟩ : ∃ e K, e ≤ 1 ∧ q = e + 2 * K := ⟨q % 2, q / 2, by omega, by omega⟩
  have h := FANTIGHT.two_copies hω hM hk (e := e) (q := e + r) (i := i) (j := j) he (by omega) (by omega) (by omega)
  have h' := FANTIGHT.common_move hω hM hk h (n - e) (g * (χ.prod true * χ.prod false) ^ K)
  rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, ← lv_pow, ← lv_pow, show e + r + 2 * K = e + 2 * K + r by ring, show ((e : ℕ) : ℤ) + (n - e) = n by ring,
    show ((e + r + 1 : ℕ) : ℤ) + (n - e) = n + ((r + 1 : ℕ) : ℤ) by push_cast; ring] at h'
  exact h'

include hω hM hc hm hN hk in
/-- **rank two**: tight rays at an angle from `3` to `m - 1` lie in a common cone -/
theorem mid_rk {H : B → ℝ} (hH : IsHeight cs ω N H) {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : HBound cs χ ω H L) (i j : B) (g g' : W) (n : ℤ) (d : ℕ) (h1 : 3 ≤ d) (h2 : d + 1 ≤ χ.order)
    (t1 : L (zL χ n (ϱ g (ω i))) = H i) (t2 : L (zL χ (n + d) (ϱ g' (ω j))) = H j) : Common cs χ ω k (zL χ n (ϱ g (ω i))) (zL χ (n + d) (ϱ g' (ω j))) := by
  obtain ⟨h3, a, a1, a2⟩ := FANROWRK2.nodes (cs := cs) (χ := χ) hM hc hm
  have ho := FANROWRK2.order_eq (cs := cs) (χ := χ) hM hc hm
  obtain ⟨g₁, q, r, hr, ei, ej, e1, e2⟩ := pair_rk hω hM hc hm a1 a2 g g' i j
  rcases Nat.eq_zero_or_pos r with h0 | h0
  · -- one vector
    subst h0
    rw [add_zero] at ej e2
    have e3 : ϱ g' (ω j) = ϱ g (ω i) := by rw [e1, e2]
    rw [e3, ej, ← ei] at t2
    exact (FANTIGHT.plane hω hM hH.1 hL (by omega) (by omega) n t1 t2).elim
  rcases Nat.lt_or_ge r m with h4 | h4
  · have h5 := places_rk hω hM hc hm a1 a2 hN hH hL n g₁ (q := q) (r := r) (δ := d) h1 (by omega) h0 h4 (by rw [← e1, t1, ← ei]) (by rw [← e2, t2, ← ej])
    subst h5
    rw [e1, e2]
    exact linked hω hM hk (a1 q) (a1 (q + r)) (by omega) n g₁
  · -- opposite vectors
    obtain rfl : r = m := by omega
    have e3 : ϱ g' (ω j) = -ϱ g (ω i) := by rw [e1, e2, lv_neg hω hM hc hm a1 a2, map_neg]
    have e4 : H j = H i := hH.2.1 i j (g'⁻¹ * g) (by rw [F16.Glue.geometricRepresentation_mul_apply, ← map_neg, ← e3, F16.Glue.geometricRepresentation_inv_apply_apply])
    have e5 : zL χ (n + d) (ϱ g' (ω j)) = zL χ (n + d - (χ.order + 2)) (ϱ g (ω i)) := by
      rw [e3]; conv_lhs => rw [show n + (d : ℤ) = n + d - (χ.order + 2) + (χ.order + 2) by ring]
      rw [zL_add_L, neg_neg]
    rw [e5, e4] at t2
    exact (FANTIGHT.plane hω hM hH.1 hL (d := χ.order + 2 - d) (by omega) (by omega) (n + d - (χ.order + 2)) t2 (by
      rw [Nat.cast_sub (by omega)]; push_cast; rw [show n + (d : ℤ) - (χ.order + 2) + (χ.order + 2 - d) = n by ring]; exact t1)).elim
end Rk

end PartG
end FANTHM2

namespace FANTHM2

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix
open FANROWCERT (IsHeight Below RayOf Excluded O1Pair ray IsRowMatrix car rr car_spec rowMatrix_ex N_mul rowfacts height_eq zL_add_L wt_ne rho_ne)
open FANTIGHT (Common HBound CondE Rm_zL)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section PartA
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

/-! ## Part 3. From the pairs of rays to a strictly convex function and a polytope (every `W`) -/

theorem zL_perK (n K : ℤ) (v : B →₀ ℝ) : zL χ (n + K * (2 * (χ.order + 2))) v = zL χ n v := by
  have e : ((n + K * (2 * (χ.order + 2)) : ℤ) : ℝ) * ang χ = n * ang χ + K * (2 * Real.pi) := by
    have := ang_mul χ
    push_cast; rw [← this]; ring
  rw [zL_apply, zL_apply, e, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem vs_cos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) (p : ℕ) : FANTIGHT.vs θ p = Real.cos ((p + 1 / 2) * θ) / Real.cos (θ / 2) := by
  have s0 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 h1
  have c0 : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  unfold FANTIGHT.vs
  rw [div_eq_div_iff s0.ne' c0.ne', Real.sin_sub_sin]
  have e : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by rw [← Real.sin_two_mul]; congr 1; ring
  rw [e, show (((p : ℝ) + 1) * θ - p * θ) / 2 = θ / 2 by ring, show (((p : ℝ) + 1) * θ + p * θ) / 2 = (p + 1 / 2) * θ by ring]; ring

include hω hM in
/-- **Lemma 1, one phase, every `W`** -/
theorem lemma1 {H : B → ℝ} {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L) {i j : B} {g g' : W} {n : ℤ} {p q : ℕ} (hp : p ≤ χ.order + 2) (hq : q ≤ χ.order + 2)
    {a a' : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') {s : Finset ℕ} {c : ℕ → ℝ} {u : ℕ → W} {e : ℕ → B} (hc : ∀ x ∈ s, 0 ≤ c x) (hr : a • ϱ g (ω i) + a' • ϱ g' (ω j) = ∑ x ∈ s, c x • ϱ (u x) (ω (e x)))
    (t1 : L (zL χ n (ϱ g (ω i))) = H i) (t2 : L (zL χ (n + p + q) (ϱ g' (ω j))) = H j) :
    a * (Real.cos ((p + 1 / 2) * ang χ) / Real.cos (ang χ / 2) * H i) + a' * (Real.cos ((q + 1 / 2) * ang χ) / Real.cos (ang χ / 2) * H j) ≤ ∑ x ∈ s, c x * H (e x) := by
  have h1 := ang_pos χ
  have h2 : ang χ < Real.pi := by have := ang_mul χ; have h3 : (0 : ℝ) ≤ χ.order := Nat.cast_nonneg _; nlinarith
  rw [← vs_cos h1 h2, ← vs_cos h1 h2]
  have b1 := mul_le_mul_of_nonneg_left (FANTIGHT.clock_left hω hM L t1 (hL _ _ _) hp) ha
  have b2 := mul_le_mul_of_nonneg_left (FANTIGHT.clock_right hω hM L t2 (hL _ _ _) hq) ha'
  rw [show n + (p : ℤ) + q - q = n + p by ring] at b2
  have e1 := congrArg (fun v => L (zL χ (n + p) v)) hr
  simp only [map_add, map_smul, map_sum, smul_eq_mul] at e1
  have b3 : ∑ x ∈ s, c x * L (zL χ (n + p) (ϱ (u x) (ω (e x)))) ≤ ∑ x ∈ s, c x * H (e x) := Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hL _ _ _) (hc x hx)
  linarith

section Asm
variable {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N)

include hω hM hk hN in
/-- the pair sentence at all angles -/
theorem pairs {H : B → ℝ} (hH : IsHeight cs ω N H) (hE : CondE χ H) (hmid : Mid cs χ ω k H) {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : Below cs χ ω H L)
    (i j : B) (g g' : W) (n n' : ℤ) (t1 : L (zL χ n (ϱ g (ω i))) = H i) (t2 : L (zL χ n' (ϱ g' (ω j))) = H j) :
    Common cs χ ω k (zL χ n (ϱ g (ω i))) (zL χ n' (ϱ g' (ω j))) := by
  -- one order, angle at most `h + 2`
  have key : ∀ (i j : B) (g g' : W) (n : ℤ) (d : ℕ), d ≤ χ.order + 2 → L (zL χ n (ϱ g (ω i))) = H i → L (zL χ (n + d) (ϱ g' (ω j))) = H j →
      Common cs χ ω k (zL χ n (ϱ g (ω i))) (zL χ (n + d) (ϱ g' (ω j))) := by
    intro i j g g' n d hd t1 t2
    by_cases h1 : 3 ≤ d ∧ d + 1 ≤ χ.order
    · exact hmid L hL i j g g' n d h1.1 h1.2 t1 t2
    · exact FANTIGHT.near' hω hM hk hH.1 hH.2.1 hE hL (by omega) (fun _ => ⟨N, hN, hH.2.2⟩) n t1 t2
  have h0 : (0 : ℤ) < 2 * (χ.order + 2) := by positivity
  have hd := Int.emod_add_mul_ediv (n' - n) (2 * (χ.order + 2))
  have hd1 := Int.emod_nonneg (n' - n) h0.ne'
  have hd2 := Int.emod_lt_of_pos (n' - n) h0
  generalize (n' - n) % (2 * (χ.order + 2)) = r at *
  generalize (n' - n) / (2 * (χ.order + 2)) = K at *
  obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hd1
  have hn' : n' = n + d + K * (2 * (χ.order + 2)) := by linarith
  rcases le_or_gt d (χ.order + 2) with h | h
  · rw [hn', zL_perK] at t2 ⊢
    exact key i j g g' n d h t1 t2
  · -- the other order
    have e : n = n' + ((2 * (χ.order + 2) - d : ℕ) : ℤ) + (-1 - K) * (2 * (χ.order + 2)) := by
      rw [Nat.cast_sub (by omega), hn']; push_cast; ring
    have e2 : ∀ v : B →₀ ℝ, zL χ n v = zL χ (n' + ((2 * (χ.order + 2) - d : ℕ) : ℤ)) v := fun v => by conv_lhs => rw [e, zL_perK]
    rw [e2] at t1 ⊢
    exact (key j i g' g n' _ (by omega) t2 t1).symm

/-- the height of a ray of the fan: half of the height of its node, because `2 xiRay` is `ζ^n g ω_i` -/
noncomputable def hgt (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (H : B → ℝ) (v : XiVtx B) : ℝ := by
  classical exact if h : ∃ i, RayOf cs χ ω ((2 : ℝ) • xiRay χ k v) i then H h.choose / 2 else 1

include hω in
theorem hgt_eq {H : B → ℝ} (hh : ∀ (i i' : B) (g : W), ω i' = -ϱ g (ω i) → H i' = H i) {v : XiVtx B} {i : B} (h : RayOf cs χ ω ((2 : ℝ) • xiRay χ k v) i) : hgt cs χ ω k H v = H i / 2 := by
  have h' : ∃ i, RayOf cs χ ω ((2 : ℝ) • xiRay χ k v) i := ⟨i, h⟩
  unfold hgt
  rw [dif_pos h', height_eq hω hh h'.choose_spec h]

theorem f_smul {f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (hf : LinearOnCones cs χ ω k f) (hcov : ∀ z, ∃ c ∈ Xi cs χ ω k, z ∈ coneOf (xiRay χ k) c) {t : ℝ} (ht : 0 ≤ t) (z) : f (t • z) = t * f z := by
  obtain ⟨c, hc, hz⟩ := hcov z
  obtain ⟨L, hL⟩ := hf _ ⟨c, hc, rfl⟩
  rw [hL _ hz, hL _ (FANTIGHT.cone_scale ht hz), map_smul, smul_eq_mul]

include hω hM hk hN in
/-- **the step to the polytope, for every `W`**: heights with `N(W) H < 2 H` and `Γ H < 2 cos θ H` and the pair sentence give a strictly convex function that is linear on the cones, with the value `H_i` on each `ζ^n g ω_i`;
the fan is the normal fan of `Q_H` and the fan of the faces of the convex hull of the finitely many vectors `ζ^n g ω_i / H_i` -/
theorem assemble {H : B → ℝ} (hH : IsHeight cs ω N H) (hE : CondE χ H) (hmid : Mid cs χ ω k H) :
    ConvexHeight cs χ ω k H := by
  classical
  have hF := FANTIGHT.fan hω hM hk
  have hcov : ∀ z, ∃ c ∈ Xi cs χ ω k, z ∈ coneOf (xiRay χ k) c := fun z => hF.2.2.2.2 z trivial
  have hv0 : ∀ v, {v} ∈ Xi cs χ ω k → ∃ (n : ℤ) (g : W) (i : B), (2 : ℝ) • xiRay χ k v = zL χ n (ϱ g (ω i)) ∧ hgt cs χ ω k H v = H i / 2 := fun v hv => by
    obtain ⟨n, g, i, e⟩ := FANTIGHT.ray_fwd hω hM hk hv
    exact ⟨n, g, i, e, hgt_eq hω hH.2.1 ⟨n, g, e⟩⟩
  have hhalf : ∀ v : XiVtx B, xiRay χ k v = (1 / 2 : ℝ) • ((2 : ℝ) • xiRay χ k v) := fun v => by rw [smul_smul]; norm_num
  have hpos : ∀ v, {v} ∈ Xi cs χ ω k → 0 < hgt cs χ ω k H v := fun v hv => by
    obtain ⟨n, g, i, -, e⟩ := hv0 v hv
    rw [e]; exact half_pos (hH.1 i)
  -- `L` below `H` on the vectors and below the heights on the rays
  have hbel : ∀ L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, Below cs χ ω H L ↔ ∀ v, {v} ∈ Xi cs χ ω k → L (xiRay χ k v) ≤ hgt cs χ ω k H v := fun L => by
    constructor
    · intro hL v hv
      obtain ⟨n, g, i, e1, e2⟩ := hv0 v hv
      rw [e2, hhalf v, e1, map_smul, smul_eq_mul]
      linarith [hL n g i]
    · intro hL n g i
      obtain ⟨v, hv, e1⟩ := FANTIGHT.ray_bwd hω hM hk n g i
      have h1 := hL v hv
      rw [hgt_eq hω hH.2.1 ⟨n, g, e1⟩] at h1
      have h2 : L (zL χ n (ϱ g (ω i))) = 2 * L (xiRay χ k v) := by rw [← e1, map_smul, smul_eq_mul]
      rw [h2]; linarith
  have hpair : FANTIGHT.PairCond cs χ ω k (hgt cs χ ω k H) := by
    intro L hL v v' hv hv' t t'
    obtain ⟨n, g, i, e1, e2⟩ := hv0 v hv
    obtain ⟨n', g', j, e3, e4⟩ := hv0 v' hv'
    have h1 : L (zL χ n (ϱ g (ω i))) = H i := by rw [← e1, map_smul, smul_eq_mul, t, e2]; ring
    have h2 : L (zL χ n' (ϱ g' (ω j))) = H j := by rw [← e3, map_smul, smul_eq_mul, t', e4]; ring
    obtain ⟨_, ⟨c, hc, rfl⟩, k1, k2⟩ := pairs hω hM hk hN hH hE hmid ((hbel L).2 hL) i j g g' n n' h1 h2
    refine (FANTIGHT.common_iff hω hM hk hv hv').1 ⟨_, ⟨c, hc, rfl⟩, ?_, ?_⟩
    · rw [hhalf v, e1]; exact FANTIGHT.cone_scale (by norm_num) k1
    · rw [hhalf v', e3]; exact FANTIGHT.cone_scale (by norm_num) k2
  obtain ⟨f, f1, f2, -, f4, f5⟩ := (FANTIGHT.unitProof_FANTIGHT B W M cs hM χ ω hω k hk).1 (hgt cs χ ω k H) hpos
  have fs := f4.2 hpair
  have fh := fun {t : ℝ} (ht : 0 ≤ t) z => f_smul (cs := cs) (χ := χ) (ω := ω) f1 hcov ht z
  have fv : ∀ (n : ℤ) (g : W) (i : B), f (zL χ n (ϱ g (ω i))) = H i := fun n g i => by
    obtain ⟨v, hv, e1⟩ := FANTIGHT.ray_bwd hω hM hk n g i
    rw [← e1, fh zero_le_two, f2 v hv, hgt_eq hω hH.2.1 ⟨n, g, e1⟩]; ring
  have fle : ∀ L, Below cs χ ω H L → ∀ z, L z ≤ f z := fun L hL z => FANTIGHT.below_le hω hM hk f1 (fun v hv => by rw [f2 v hv]; exact (hbel L).1 hL v hv) z
  have hfac : ∀ z, ∃ c ∈ facets (Xi cs χ ω k), z ∈ coneOf (xiRay χ k) c := fun z => by
    obtain ⟨c0, hc0, hz⟩ := hcov z
    obtain ⟨c, hc, hcc⟩ := FANPOLY.facet_cover cs χ hF c0 hc0
    exact ⟨c, hc, FANREAL.cone_mono (ρ := xiRay χ k) hcc hz⟩
  have hrayv : ∀ v, {v} ∈ Xi cs χ ω k → (hgt cs χ ω k H v)⁻¹ • xiRay χ k v ∈ Pts cs χ ω H := fun v hv => by
    obtain ⟨n, g, i, e1, e2⟩ := hv0 v hv
    refine ⟨n, g, i, ?_⟩
    rw [e2, hhalf v, e1, smul_smul]; congr 1
    have := (hH.1 i).ne'
    field_simp
  have hconv : Convex ℝ {z | f z ≤ 1} := by
    intro x hx y hy a b ha hb hab
    have h1 := fs.1 (a • x) (b • y)
    rw [fh ha, fh hb] at h1
    have h2 := mul_le_mul_of_nonneg_left (show f x ≤ 1 from hx) ha
    have h3 := mul_le_mul_of_nonneg_left (show f y ≤ 1 from hy) hb
    show f (a • x + b • y) ≤ 1
    linarith
  obtain ⟨i0⟩ : Nonempty B := hM.1
  have hzero : (0 : (B →₀ ℝ) × (B →₀ ℝ)) ∈ convexHull ℝ (Pts cs χ ω H) := by
    have m1 : (H i0)⁻¹ • zL χ 0 (ϱ (1 : W) (ω i0)) ∈ convexHull ℝ (Pts cs χ ω H) := subset_convexHull ℝ _ ⟨0, 1, i0, rfl⟩
    have m2 : (H i0)⁻¹ • zL χ (0 + (χ.order + 2)) (ϱ (1 : W) (ω i0)) ∈ convexHull ℝ (Pts cs χ ω H) := subset_convexHull ℝ _ ⟨_, 1, i0, rfl⟩
    have := (convex_convexHull ℝ (Pts cs χ ω H)) m1 m2 (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    rw [zL_add_L, map_neg, smul_neg, smul_neg, add_neg_cancel] at this
    exact this
  refine ⟨f, f1, fv, fs, ?_, fle, ?_, ?_, fun z => ?_, ?_⟩
  · have e : {L | Below cs χ ω H L} = {L | ∀ v : XiVtx B, {v} ∈ Xi cs χ ω k → L (xiRay χ k v) ≤ hgt cs χ ω k H v} := Set.ext hbel
    rw [e]; exact f5 hpair
  · refine (((Xi cs χ ω k).biUnion id).finite_toSet.image fun v : XiVtx B => (hgt cs χ ω k H v)⁻¹ • xiRay χ k v).subset ?_
    rintro _ ⟨n, g, i, rfl⟩
    obtain ⟨v, hv, e1⟩ := FANTIGHT.ray_bwd hω hM hk n g i
    refine ⟨v, Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨_, hv, Finset.mem_singleton_self v⟩), ?_⟩
    show (hgt cs χ ω k H v)⁻¹ • xiRay χ k v = _
    rw [hgt_eq hω hH.2.1 ⟨n, g, e1⟩, ← e1, smul_smul]; congr 1
    have := (hH.1 i).ne'
    field_simp
  · apply Set.Subset.antisymm
    · intro z hz
      obtain ⟨c, hc, l, hl, e⟩ := hfac z
      have hcX := (Finset.mem_filter.1 hc).1
      have hsub : ∀ v ∈ c, {v} ∈ Xi cs χ ω k := fun v hv => hF.1.2 _ hcX _ (Finset.singleton_subset_iff.2 hv)
      obtain ⟨L, hL⟩ := f1 _ ⟨c, hcX, rfl⟩
      have hLv : ∀ v ∈ c, L (xiRay χ k v) = hgt cs χ ω k H v := fun v hv => by
        rw [← f2 v (hsub v hv)]
        refine (hL _ ?_).symm
        have := FANPOLY.cone_pt (ρ := xiRay χ k) hv zero_le_one
        rwa [one_smul] at this
      have h1 : ∑ v ∈ c, l v * hgt cs χ ω k H v ≤ 1 := by
        have h2 : f z = ∑ v ∈ c, l v * hgt cs χ ω k H v := by
          rw [hL z ⟨l, hl, e⟩, e, map_sum]
          exact Finset.sum_congr rfl fun v hv => by rw [map_smul, smul_eq_mul, hLv v hv]
        rw [← h2]; exact hz
      have hw : ∀ v ∈ c, 0 ≤ l v * hgt cs χ ω k H v := fun v hv => mul_nonneg (hl v hv) (hpos v (hsub v hv)).le
      have e2 : z = ∑ v ∈ c, (l v * hgt cs χ ω k H v) • ((hgt cs χ ω k H v)⁻¹ • xiRay χ k v) := by
        rw [e]; exact Finset.sum_congr rfl fun v hv => by rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hpos v (hsub v hv)).ne', mul_one]
      rcases (Finset.sum_nonneg hw).eq_or_lt with h0 | h0
      · have h3 := (Finset.sum_eq_zero_iff_of_nonneg hw).1 h0.symm
        have e3 : z = 0 := by rw [e2]; exact Finset.sum_eq_zero fun v hv => by rw [h3 v hv, zero_smul]
        rw [e3]; exact hzero
      · have m := (convex_convexHull ℝ (Pts cs χ ω H)).sum_mem (t := c) (w := fun v => (∑ v ∈ c, l v * hgt cs χ ω k H v)⁻¹ * (l v * hgt cs χ ω k H v)) (z := fun v => (hgt cs χ ω k H v)⁻¹ • xiRay χ k v)
          (fun v hv => mul_nonneg (inv_nonneg.2 h0.le) (hw v hv)) (by rw [← Finset.mul_sum, inv_mul_cancel₀ h0.ne']) (fun v hv => subset_convexHull ℝ _ (hrayv v (hsub v hv)))
        have m' := (convex_convexHull ℝ (Pts cs χ ω H)).smul_mem_of_zero_mem hzero m ⟨h0.le, h1⟩
        rw [Finset.smul_sum] at m'
        rw [e2]
        convert m' using 1
        refine Finset.sum_congr rfl fun v _ => ?_
        conv_rhs => rw [smul_smul, mul_inv_cancel_left₀ h0.ne']
    · refine convexHull_min ?_ hconv
      rintro _ ⟨n, g, i, rfl⟩
      show f _ ≤ 1
      rw [fh (inv_nonneg.2 (hH.1 i).le), fv, inv_mul_cancel₀ (hH.1 i).ne']
  · refine ⟨(1 + |f z|)⁻¹, by positivity, ?_⟩
    rw [fh (by positivity), inv_mul_le_iff₀ (by positivity)]
    linarith [le_abs_self (f z)]
  · intro c hc
    have hcX := (Finset.mem_filter.1 hc).1
    obtain ⟨L, hL⟩ := f1 _ ⟨c, hcX, rfl⟩
    have hLL := fun z => FANTIGHT.facet_le hω hM hk fs hc hL z
    refine ⟨L, fun p hp => (hLL p).1.trans hp, Set.ext fun z => ⟨fun hz => ?_, ?_⟩⟩
    · -- a vector with `L > 0` on the cone
      have hfpos : ∀ z, 0 ≤ f z := fun z => by
        have h1 := hcov z
        obtain ⟨c', hc', l, hl, e⟩ := h1
        obtain ⟨L', hL'⟩ := f1 _ ⟨c', hc', rfl⟩
        rw [hL' z ⟨l, hl, e⟩, e, map_sum]
        refine Finset.sum_nonneg fun v hv => ?_
        have hv' : {v} ∈ Xi cs χ ω k := hF.1.2 _ hc' _ (Finset.singleton_subset_iff.2 hv)
        have hm : xiRay χ k v ∈ coneOf (xiRay χ k) c' := by have := FANPOLY.cone_pt (ρ := xiRay χ k) hv zero_le_one; rwa [one_smul] at this
        rw [map_smul, smul_eq_mul, ← hL' _ hm, f2 v hv']
        exact mul_nonneg (hl v hv) (hpos v hv').le
      rcases (hfpos z).eq_or_lt with h0 | h0
      · -- `f z = 0` gives `z = 0`
        obtain ⟨l, hl, e⟩ := hz
        have hsub : ∀ v ∈ c, {v} ∈ Xi cs χ ω k := fun v hv => hF.1.2 _ hcX _ (Finset.singleton_subset_iff.2 hv)
        have hm : ∀ v ∈ c, xiRay χ k v ∈ coneOf (xiRay χ k) c := fun v hv => by have := FANPOLY.cone_pt (ρ := xiRay χ k) hv zero_le_one; rwa [one_smul] at this
        have hLv : ∀ v ∈ c, L (xiRay χ k v) = hgt cs χ ω k H v := fun v hv => by rw [← hL _ (hm v hv), f2 v (hsub v hv)]
        have h2 : ∑ v ∈ c, l v * hgt cs χ ω k H v = 0 := by
          rw [h0, hL z ⟨l, hl, e⟩, e, map_sum]
          exact Finset.sum_congr rfl fun v hv => by rw [map_smul, smul_eq_mul, hLv v hv]
        have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun v hv => mul_nonneg (hl v hv) (hpos v (hsub v hv)).le).1 h2
        have h4 : z = 0 := by
          rw [e]; exact Finset.sum_eq_zero fun v hv => by rw [(mul_eq_zero.1 (h3 v hv)).resolve_right (hpos v (hsub v hv)).ne', zero_smul]
        have hcne : c.Nonempty := by
          by_contra hne
          rw [Finset.not_nonempty_iff_eq_empty] at hne
          subst hne
          obtain ⟨v, hv, -⟩ := FANTIGHT.ray_bwd hω hM hk (k := k) 0 1 i0
          have := (Finset.mem_filter.1 hc).2 {v} hv (Finset.empty_subset _)
          exact absurd this.symm (Finset.singleton_ne_empty v)
        obtain ⟨v, hv⟩ := hcne
        have hp := hpos v (hsub v hv)
        refine ⟨0, le_rfl, (hgt cs χ ω k H v)⁻¹ • xiRay χ k v, ?_, ?_, by rw [h4, zero_smul]⟩
        · show f _ ≤ 1
          rw [fh (inv_nonneg.2 hp.le), f2 v (hsub v hv), inv_mul_cancel₀ hp.ne']
        · rw [map_smul, smul_eq_mul, hLv v hv, inv_mul_cancel₀ hp.ne']
      · refine ⟨f z, h0.le, (f z)⁻¹ • z, ?_, ?_, by rw [smul_smul, mul_inv_cancel₀ h0.ne', one_smul]⟩
        · show f _ ≤ 1
          rw [fh (inv_nonneg.2 h0.le), inv_mul_cancel₀ h0.ne']
        · rw [map_smul, smul_eq_mul, ← hL z hz, inv_mul_cancel₀ h0.ne']
    · rintro ⟨t, ht, p, hp, h1, rfl⟩
      exact FANTIGHT.cone_scale ht ((hLL p).2 (le_antisymm (hLL p).1 (by rw [h1]; exact hp)))
end Asm

end PartA
end FANTHM2

namespace FANTHM2

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix
open FANROWCERT (IsHeight Below RayOf Excluded O1Pair ray IsRowMatrix car rr car_spec rowMatrix_ex N_mul rowfacts height_eq zL_add_L wt_ne rho_ne)
open FANTIGHT (Common HBound CondE Rm_zL)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section PartU
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

theorem two_nodes (h : Fintype.card B = 2) : ∃ m : ℕ, ∀ i j : B, i ≠ j → M i j = m := by
  obtain ⟨x, y, hxy, hu⟩ := Finset.card_eq_two.1 (show (Finset.univ : Finset B).card = 2 by rw [Finset.card_univ]; exact h)
  have hm : ∀ i : B, i = x ∨ i = y := fun i => by
    have := Finset.mem_univ i
    rw [hu] at this
    simpa using this
  refine ⟨M x y, fun i j hij => ?_⟩
  rcases hm i with rfl | rfl <;> rcases hm j with rfl | rfl
  · exact absurd rfl hij
  · rfl
  · exact M.symmetric _ _
  · exact absurd rfl hij

include hω hM in
/-- **Theorem A**: two places at a distance `δ` from `2` to `m - 1` -/
theorem excl_rk (hc : Fintype.card B = 2) {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N) (x b : ℕ × B) (δ : ℕ) (h1 : bit χ x.2 = x.1 % 2) (h2 : bit χ b.2 = b.1 % 2) (h3 : b.1 = x.1 + δ) (h4 : 2 ≤ δ) (h5 : δ + 1 ≤ χ.order) :
    Excluded cs χ ω N (ray cs χ ω x 0) (ray cs χ ω b 0) := by
  obtain ⟨m, hm⟩ := two_nodes (M := M) hc
  obtain ⟨hm3, a, a1, a2⟩ := FANROWRK2.nodes (cs := cs) (χ := χ) hM hc hm
  have ho := FANROWRK2.order_eq (cs := cs) (χ := χ) hM hc hm
  obtain ⟨q, i⟩ := x
  obtain ⟨q', j⟩ := b
  dsimp only at h1 h2 h3
  subst h3
  rintro H hH L hL i' j' r1 r2 ⟨t1, t2⟩
  have hi := a2 q i h1
  have hj := a2 (q + δ) j h2
  have s1 : RayOf cs χ ω (ray cs χ ω (q, i) 0) i := ⟨_, _, rfl⟩
  have s2 : RayOf cs χ ω (ray cs χ ω (q + δ, j) 0) j := ⟨_, _, rfl⟩
  rw [height_eq hω hH.2.1 r1 s1] at t1
  rw [height_eq hω hH.2.1 r2 s2] at t2
  unfold ray at t1 t2
  dsimp only at t1 t2
  rw [hi] at t1
  rw [hj] at t2
  obtain ⟨A₁, A₂, A₃, A₄, hw⟩ := wave_rk hω hm a1 a2 (cs := cs) (χ := χ) hm3 q (L ∘ₗ zwL cs χ q 1)
  have hw' : ∀ (n' : ℤ) (b : ℕ), L (zL χ (q + n') (lv cs χ ω (q + b, a (q + b)))) = wav A₁ A₂ A₃ A₄ (n' * ang χ) (b * (Real.pi / m)) := fun n' b => by
    rw [← hw, LinearMap.comp_apply, Rm_zL, F16.Glue.geometricRepresentation_one_apply]
  refine (mkRk2 hω hM hc hm a1 a2 hN hH q).thmA (A := A₁) (B := A₂) (C := A₃) (D := A₄) h4 (by omega) (fun n' b => ?_) ?_ ?_
  · rw [← hw']; exact hL _ _ _
  · have := hw' 0 0
    rw [Int.cast_zero, Nat.cast_zero, zero_mul, zero_mul, add_zero, add_zero] at this
    rw [← this]; rw [add_zero] at t1; exact t1
  · have := hw' δ δ
    rw [Int.cast_natCast] at this
    rw [← this, ← t2]; congr 2

theorem unitProof_FANTHM2 : UNIT_FANTHM2 := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk N hN
  have main : Fintype.card B = 2 → ∀ H : B → ℝ, IsHeight cs ω N H → CondE χ H ∧ Mid cs χ ω k H := fun hc H hH => by
    obtain ⟨m, hm⟩ := two_nodes (M := M) hc
    exact ⟨condE_rk hω hM hc hm hN hH, fun L hL i j g g' n d h1 h2 t1 t2 => mid_rk hω hM hc hm hN hk hH hL i j g g' n d h1 h2 t1 t2⟩
  refine ⟨fun H L hL i j g g' n p q hp hq a a' ha ha' s c u e hc hr t1 t2 => lemma1 hω hM hL hp hq ha ha' hc hr t1 t2, fun H hH hE hmid => assemble hω hM hk hN hH hE hmid, fun hc => ⟨fun x b δ h => ?_, fun x b δ => excl_rk hω hM hc hN x b δ, fun H hH => ?_⟩, fun hc => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
    exact excl_rk hω hM hc hN x b δ h1 h2 h3 (by omega) h5
  · obtain ⟨hE, hmid⟩ := main hc H hH
    exact ⟨hE, hmid, fun L hL i j g g' n n' t1 t2 => pairs hω hM hk hN hH hE hmid hL i j g g' n n' t1 t2, assemble hω hM hk hN hH hE hmid⟩
  · obtain ⟨m, hm⟩ := two_nodes (M := M) hc
    have hH := FANROWRK2.height_one hω hM hc hm hN
    obtain ⟨hE, hmid⟩ := main hc _ hH
    exact ⟨hH, assemble hω hM hk hN hH hE hmid⟩

end PartU
end FANTHM2
