/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P2l7w
public import Library.Base026.MainOpt
public import Library.Base073.RootApi
public import Library.Base013.Para

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! ## Part 0 -/
namespace JALL
open Polynomial

section Conv
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (ℓ : G → ℕ) {R : Type*} [CommRing R]

/-- Convolution over the interval `[1, w]` of the absolute order. -/
def conv (F H : G → R) (w : G) : R := ∑ u : G, if ℓ u + ℓ (u⁻¹ * w) = ℓ w then F u * H (u⁻¹ * w) else 0

def unitFn (w : G) : R := if w = 1 then 1 else 0

/-- Natural powers for the convolution. -/
def npow (F : G → R) : ℕ → G → R
  | 0 => unitFn
  | m + 1 => conv ℓ F (npow F m)

/-- Real powers for the convolution. -/
noncomputable def rpow (F : G → ℝ) (x : ℝ) (w : G) : ℝ :=
  ∑ j ∈ Finset.range (ℓ w + 1), (descPochhammer ℝ j).eval x / (j.factorial : ℝ) * npow ℓ (fun v => F v - unitFn v) j w

structure IsLen : Prop where
  one : ℓ 1 = 0
  eq_one : ∀ g, ℓ g = 0 → g = 1
  mul_le : ∀ g h, ℓ (g * h) ≤ ℓ g + ℓ h

variable {ℓ}

theorem conv_unit_left (hℓ : IsLen ℓ) (F : G → R) : conv ℓ unitFn F = F := by
  funext w
  unfold conv unitFn
  rw [Finset.sum_eq_single 1]
  · simp [hℓ.one]
  · intro b _ hb; simp [hb]
  · simp

theorem conv_unit_right (hℓ : IsLen ℓ) (F : G → R) : conv ℓ F unitFn = F := by
  funext w
  unfold conv unitFn
  rw [Finset.sum_eq_single w]
  · simp [hℓ.one]
  · intro b _ hb
    have : b⁻¹ * w ≠ 1 := by
      intro h; apply hb; exact (inv_mul_eq_one.mp h)
    simp [this]
  · simp

theorem conv_add_left (F F' H : G → R) : conv ℓ (fun v => F v + F' v) H = fun w => conv ℓ F H w + conv ℓ F' H w := by
  funext w
  simp only [conv]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> ring

theorem conv_sum_right {ι : Type*} (s : Finset ι) (F : G → R) (c : ι → R) (H : ι → G → R) (w : G) :
    conv ℓ F (fun v => ∑ i ∈ s, c i * H i v) w = ∑ i ∈ s, c i * conv ℓ F (H i) w := by
  simp only [conv, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs
  · refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · simp

theorem conv_congr_right {F H H' : G → R} {w : G} (h : ∀ v, ℓ v ≤ ℓ w → H v = H' v) : conv ℓ F H w = conv ℓ F H' w := by
  unfold conv
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs with hu
  · rw [h _ (by omega)]
  · rfl

theorem conv_assoc (hℓ : IsLen ℓ) (F H K : G → R) : conv ℓ (conv ℓ F H) K = conv ℓ F (conv ℓ H K) := by
  funext w
  have L : conv ℓ (conv ℓ F H) K w = ∑ v : G, ∑ u : G,
      if ℓ v + ℓ (v⁻¹ * u) + ℓ (u⁻¹ * w) = ℓ w then F v * H (v⁻¹ * u) * K (u⁻¹ * w) else 0 := by
    rw [Finset.sum_comm]
    unfold conv
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs with hu
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : ℓ v + ℓ (v⁻¹ * u) = ℓ u
      · rw [if_pos hv, if_pos (by omega)]
      · rw [if_neg hv, if_neg (by omega), zero_mul]
    · symm
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [if_neg]
      intro h
      have h1 := hℓ.mul_le v (v⁻¹ * u)
      have h2 := hℓ.mul_le u (u⁻¹ * w)
      simp only [mul_inv_cancel_left] at h1 h2
      omega
  have L' : conv ℓ F (conv ℓ H K) w = ∑ v : G, ∑ x : G,
      if ℓ v + ℓ x + ℓ (x⁻¹ * (v⁻¹ * w)) = ℓ w then F v * H x * K (x⁻¹ * (v⁻¹ * w)) else 0 := by
    unfold conv
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with hv
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : ℓ x + ℓ (x⁻¹ * (v⁻¹ * w)) = ℓ (v⁻¹ * w)
      · rw [if_pos hx, if_pos (by omega)]; ring
      · rw [if_neg hx, if_neg (by omega), mul_zero]
    · symm
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [if_neg]
      intro h
      have h1 := hℓ.mul_le x (x⁻¹ * (v⁻¹ * w))
      have h2 := hℓ.mul_le v (v⁻¹ * w)
      simp only [mul_inv_cancel_left] at h1 h2
      omega
  rw [L, L']
  refine Finset.sum_congr rfl fun v _ => ?_
  refine Fintype.sum_equiv (Equiv.mulLeft v⁻¹) _ _ fun u => ?_
  simp [mul_assoc]

/-- Two class functions commute. -/
theorem conv_comm (hc : ∀ g h, ℓ (g * h * g⁻¹) = ℓ h) (F H : G → R) (hH : ∀ g h, H (g * h * g⁻¹) = H h) : conv ℓ F H = conv ℓ H F := by
  funext w
  unfold conv
  refine Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft w)) _ _ fun u => ?_
  have e : w * u⁻¹ = u * (u⁻¹ * w) * u⁻¹ := by group
  have h1 : ℓ (w * u⁻¹) = ℓ (u⁻¹ * w) := by rw [e, hc]
  have h2 : H (w * u⁻¹) = H (u⁻¹ * w) := by rw [e, hH]
  simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulLeft, h1, h2, mul_inv_rev, inv_inv, inv_mul_cancel_right]
  rw [add_comm, mul_comm (F u)]

theorem npow_succ' (hℓ : IsLen ℓ) (F : G → R) (m : ℕ) : npow ℓ F (m + 1) = conv ℓ (npow ℓ F m) F := by
  induction m with
  | zero => simp only [npow]; rw [conv_unit_left hℓ, conv_unit_right hℓ]
  | succ m ih =>
    calc npow ℓ F (m + 1 + 1) = conv ℓ F (npow ℓ F (m + 1)) := rfl
      _ = conv ℓ F (conv ℓ (npow ℓ F m) F) := by rw [ih]
      _ = conv ℓ (conv ℓ F (npow ℓ F m)) F := (conv_assoc hℓ _ _ _).symm
      _ = conv ℓ (npow ℓ F (m + 1)) F := rfl

/-- Powers of a function that vanishes at `1` are nilpotent. -/
theorem npow_eq_zero (hℓ : IsLen ℓ) {N : G → R} (hN : N 1 = 0) : ∀ (j : ℕ) (w : G), ℓ w < j → npow ℓ N j w = 0
  | 0, w, h => by omega
  | j + 1, w, h => by
    change conv ℓ N (npow ℓ N j) w = 0
    unfold conv
    refine Finset.sum_eq_zero fun u _ => ?_
    split_ifs with hu
    · by_cases h1 : u = 1
      · subst h1; rw [hN, zero_mul]
      · have : ℓ u ≠ 0 := fun h0 => h1 (hℓ.eq_one u h0)
        rw [npow_eq_zero hℓ hN j _ (by omega), mul_zero]
    · rfl

/-- The binomial formula for the natural powers. -/
theorem npow_binom (hℓ : IsLen ℓ) (F : G → ℝ) (hF : F 1 = 1) (K : ℕ) : ∀ (m : ℕ) (w : G), ℓ w ≤ K →
    npow ℓ F m w = ∑ j ∈ Finset.range (K + 1), (m.choose j : ℝ) * npow ℓ (fun v => F v - unitFn v) j w
  | 0, w, hw => by
    rw [Finset.sum_eq_single 0]
    · simp [npow]
    · intro b _ hb
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    · simp
  | m + 1, w, hw => by
    set N : G → ℝ := fun v => F v - unitFn v with hNd
    have hN : N 1 = 0 := by simp [hNd, unitFn, hF]
    have e : npow ℓ F (m + 1) = fun w => conv ℓ unitFn (npow ℓ F m) w + conv ℓ N (npow ℓ F m) w := by
      have : F = fun v => unitFn v + N v := by funext v; simp [hNd]
      change conv ℓ F (npow ℓ F m) = _
      conv_lhs => rw [show conv ℓ F (npow ℓ F m) = conv ℓ (fun v => unitFn v + N v) (npow ℓ F m) by rw [← this]]
      rw [conv_add_left]
    rw [e]
    simp only
    rw [conv_unit_left hℓ, npow_binom hℓ F hF K m w hw,
      conv_congr_right (H' := fun v => ∑ j ∈ Finset.range (K + 1), (m.choose j : ℝ) * npow ℓ N j v)
        (fun v hv => npow_binom hℓ F hF K m v (hv.trans hw)), conv_sum_right]
    have s1 : ∑ j ∈ Finset.range (K + 1), (m.choose j : ℝ) * conv ℓ N (npow ℓ N j) w = ∑ j ∈ Finset.range K, (m.choose j : ℝ) * npow ℓ N (j + 1) w := by
      rw [Finset.sum_range_succ, show conv ℓ N (npow ℓ N K) w = npow ℓ N (K + 1) w from rfl, npow_eq_zero hℓ hN (K + 1) w (by omega), mul_zero, add_zero]
      rfl
    rw [s1, Finset.sum_range_succ' _ K, Finset.sum_range_succ' _ K]
    simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, Finset.sum_add_distrib, Nat.choose_zero_right]
    ring

theorem rpow_natCast (hℓ : IsLen ℓ) (F : G → ℝ) (hF : F 1 = 1) (m : ℕ) : rpow ℓ F m = npow ℓ F m := by
  funext w
  rw [npow_binom hℓ F hF (ℓ w) m w le_rfl]
  unfold rpow
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_div_cancel_left₀ _ (by exact_mod_cast Nat.factorial_ne_zero j)]

/-- `rpow F x w` is a polynomial in `x`. -/
theorem rpow_poly (F : G → ℝ) (w : G) : ∃ p : ℝ[X], ∀ x, p.eval x = rpow ℓ F x w := by
  refine ⟨∑ j ∈ Finset.range (ℓ w + 1), C (npow ℓ (fun v => F v - unitFn v) j w / (j.factorial : ℝ)) * descPochhammer ℝ j, fun x => ?_⟩
  rw [eval_finsetSum]
  unfold rpow
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_mul, eval_C]; ring

end Conv

/-! ### Flows -/
section Flow
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ℓ : G → ℕ}

theorem poly_eq_of_nat {p q : ℝ[X]} (h : ∀ m : ℕ, p.eval (m : ℝ) = q.eval (m : ℝ)) : p = q := by
  refine Polynomial.eq_of_infinite_eval_eq p q (Set.Infinite.mono (s := Set.range fun m : ℕ => (m : ℝ)) ?_ (Set.infinite_range_of_injective Nat.cast_injective))
  rintro _ ⟨m, rfl⟩
  exact h m

theorem poly_eq_of_deriv {p q : ℝ[X]} (h : derivative p = derivative q) (h0 : p.eval 0 = q.eval 0) : p = q := by
  have h1 : derivative (p - q) = 0 := by rw [derivative_sub, h, sub_self]
  have h2 := Polynomial.eq_C_of_derivative_eq_zero h1
  have h3 : (p - q).coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero, eval_sub, h0, sub_self]
  rw [h3, C_0] at h2
  exact sub_eq_zero.mp h2

/-- The linear differential equation `P' = P * η` has at most one solution with given start. -/
theorem flow_unique (hℓ : IsLen ℓ) {η : G → ℝ} (hη : η 1 = 0) {P Q : G → ℝ[X]}
    (hP : ∀ w, derivative (P w) = conv ℓ P (fun v => C (η v)) w) (hQ : ∀ w, derivative (Q w) = conv ℓ Q (fun v => C (η v)) w)
    (h0 : ∀ w, (P w).eval 0 = (Q w).eval 0) : ∀ (n : ℕ) (w : G), ℓ w = n → P w = Q w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw
    refine poly_eq_of_deriv ?_ (h0 w)
    rw [hP, hQ]
    unfold conv
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs with hu
    · by_cases h1 : u⁻¹ * w = 1
      · simp [h1, hη]
      · have : ℓ (u⁻¹ * w) ≠ 0 := fun h => h1 (hℓ.eq_one _ h)
        rw [ih (ℓ u) (by omega) u rfl]
    · rfl

theorem derivative_conv (A : G → ℝ) (P : G → ℝ[X]) (w : G) :
    derivative (conv ℓ (fun v => C (A v)) P w) = conv ℓ (fun v => C (A v)) (fun v => derivative (P v)) w := by
  unfold conv
  rw [derivative_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs
  · rw [derivative_C_mul]
  · simp

theorem eval_conv (P Q : G → ℝ[X]) (x : ℝ) (w : G) :
    (conv ℓ P Q w).eval x = conv ℓ (fun v => (P v).eval x) (fun v => (Q v).eval x) w := by
  unfold conv
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs
  · rw [eval_mul]
  · simp

/-- `E` is the one-parameter group with the generator `κ`. -/
structure IsFlow (ℓ : G → ℕ) (κ : G → ℝ) (E : G → ℝ[X]) : Prop where
  gen_one : κ 1 = 0
  deriv : ∀ w, derivative (E w) = conv ℓ E (fun v => C (κ v)) w
  zero : ∀ w, (E w).eval 0 = unitFn w

/-- A solution of `P' = P * η` is `P(0) * exp(s η)`. -/
theorem flow_shift (hℓ : IsLen ℓ) {η : G → ℝ} {Ω P : G → ℝ[X]} (hΩ : IsFlow ℓ η Ω)
    (hP : ∀ w, derivative (P w) = conv ℓ P (fun v => C (η v)) w) (s : ℝ) (w : G) :
    (P w).eval s = conv ℓ (fun v => (P v).eval 0) (fun v => (Ω v).eval s) w := by
  have key := flow_unique hℓ hΩ.gen_one hP (Q := conv ℓ (fun v => C ((P v).eval 0)) Ω) ?_ ?_ (ℓ w) w rfl
  · rw [key, eval_conv]; simp
  · intro w
    rw [derivative_conv, conv_assoc hℓ]
    congr 1
    funext v
    exact hΩ.deriv v
  · intro w
    rw [eval_conv]
    have : (fun v => (Ω v).eval 0) = unitFn := by funext v; exact hΩ.zero v
    rw [this, conv_unit_right hℓ]; simp

theorem IsFlow.eval_nat (hℓ : IsLen ℓ) {κ : G → ℝ} {E : G → ℝ[X]} (hE : IsFlow ℓ κ E) (m : ℕ) (w : G) :
    (E w).eval (m : ℝ) = npow ℓ (fun v => (E v).eval 1) m w := by
  induction m generalizing w with
  | zero => rw [Nat.cast_zero, hE.zero w]; rfl
  | succ m ih =>
    have h := flow_shift hℓ hE (P := fun v => (E v).comp (X + 1)) ?_ m w
    · simp only [eval_comp, eval_add, eval_X, eval_one, zero_add] at h
      rw [Nat.cast_succ, h]
      change _ = conv ℓ _ _ w
      congr 1
      funext v
      exact ih v
    · intro w
      rw [derivative_comp, hE.deriv]
      unfold conv
      rw [show ∀ (g : G → ℝ[X]), (∑ i, g i).comp (X + 1) = ∑ i, (g i).comp (X + 1) from fun g => map_sum (Polynomial.compRingHom (X + 1 : ℝ[X])) g Finset.univ]
      simp only [derivative_add, derivative_X, derivative_one, add_zero, one_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs
      · rw [mul_comp, C_comp]
      · simp

theorem IsFlow.eval_one_one (hℓ : IsLen ℓ) {κ : G → ℝ} {E : G → ℝ[X]} (hE : IsFlow ℓ κ E) : E 1 = 1 := by
  refine poly_eq_of_deriv ?_ (by rw [hE.zero]; simp [unitFn])
  rw [hE.deriv, derivative_one]
  unfold conv
  refine Finset.sum_eq_zero fun u _ => ?_
  split_ifs with hu
  · rw [hℓ.one] at hu
    have : u = 1 := hℓ.eq_one u (by omega)
    subst this
    simp [hE.gen_one]
  · rfl

/-- The values of a one-parameter group are the real powers of its value at `1`. -/
theorem IsFlow.eval_eq (hℓ : IsLen ℓ) {κ : G → ℝ} {E : G → ℝ[X]} (hE : IsFlow ℓ κ E) (x : ℝ) (w : G) :
    (E w).eval x = rpow ℓ (fun v => (E v).eval 1) x w := by
  obtain ⟨p, hp⟩ := rpow_poly (ℓ := ℓ) (fun v => (E v).eval 1) w
  have : E w = p := by
    refine poly_eq_of_nat fun m => ?_
    rw [hp, rpow_natCast hℓ _ (by simp [hE.eval_one_one hℓ]), hE.eval_nat hℓ]
  rw [this, hp]

end Flow
end JALL

/-! ## Part 1 -/
namespace JALL
open Polynomial

/-- A class function on a group. -/
def Cls {G R : Type*} [Group G] (f : G → R) : Prop := ∀ g h, f (g * h * g⁻¹) = f h

/-! ### Antiderivative of a polynomial, towers -/

/-- The antiderivative of `p` with value `0` at `0`. -/
noncomputable def integ (p : ℝ[X]) : ℝ[X] := ∑ n ∈ p.support, monomial (n + 1) (p.coeff n / ((n : ℝ) + 1))

theorem derivative_integ (p : ℝ[X]) : derivative (integ p) = p := by
  unfold integ
  rw [derivative_sum]
  conv_rhs => rw [p.as_sum_support]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [derivative_monomial]
  have : ((n : ℝ) + 1) ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  rw [div_mul_cancel₀ _ this]

theorem integ_eval_zero (p : ℝ[X]) : (integ p).eval 0 = 0 := by
  unfold integ
  rw [eval_finsetSum]
  refine Finset.sum_eq_zero fun n _ => ?_
  simp [eval_monomial]

theorem tower_unique (t : ℝ) (N : ℕ) (P Q : ℕ → ℝ[X]) (hP : ∀ j, derivative (P j) = C t * P (j + 1))
    (hQ : ∀ j, derivative (Q j) = C t * Q (j + 1)) (h0 : ∀ j, (P j).eval 0 = (Q j).eval 0)
    (hN : ∀ j, N < j → P j = Q j) (j : ℕ) : P j = Q j := by
  have key : ∀ m j, N < j + m → P j = Q j := by
    intro m
    induction m with
    | zero => intro j hj; exact hN j (by omega)
    | succ m ih =>
      intro j hj
      refine poly_eq_of_deriv ?_ (h0 j)
      rw [hP, hQ, ih (j + 1) (by omega)]
  exact key (N + 1) j (by omega)

/-- `sum_i c(i+j)/i! X^i`. -/
noncomputable def tow (c : ℕ → ℝ) (N j : ℕ) : ℝ[X] := ∑ i ∈ Finset.range (N + 1), C (c (i + j) / (i.factorial : ℝ)) * X ^ i

theorem tow_deriv {c : ℕ → ℝ} {N : ℕ} (hc : ∀ i, N < i → c i = 0) (j : ℕ) : derivative (tow c N j) = tow c N (j + 1) := by
  unfold tow
  rw [derivative_sum, Finset.sum_range_succ' _ N, Finset.sum_range_succ _ N]
  rw [hc (N + (j + 1)) (by omega)]
  simp only [pow_zero, mul_one, derivative_C, add_zero, zero_div, C_0, zero_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [derivative_C_mul_X_pow, Nat.add_sub_cancel]
  congr 2
  rw [Nat.factorial_succ, show i + 1 + j = i + (j + 1) by ring]
  have h1 : ((i : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (i.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

theorem tow_eval_zero (c : ℕ → ℝ) (N j : ℕ) : (tow c N j).eval 0 = c j := by
  unfold tow
  rw [eval_finsetSum, Finset.sum_range_succ' _ N]
  simp

theorem tow_zero {c : ℕ → ℝ} {N : ℕ} (hc : ∀ i, N < i → c i = 0) {j : ℕ} (hj : N < j) : tow c N j = 0 := by
  unfold tow
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hc _ (by omega)]; simp

theorem tow_add {c : ℕ → ℝ} {N : ℕ} (hc : ∀ i, N < i → c i = 0) (y s : ℝ) :
    ∑ i ∈ Finset.range (N + 1), s ^ i / (i.factorial : ℝ) * (tow c N i).eval y = (tow c N 0).eval (s + y) := by
  have hc' : ∀ i, N < i → (fun i => (tow c N i).eval y) i = 0 := by
    intro i hi; simp only [tow_zero hc hi, eval_zero]
  have key := tower_unique 1 N (fun j => tow (fun i => (tow c N i).eval y) N j) (fun j => (tow c N j).comp (X + C y))
    (fun j => by rw [tow_deriv hc', C_1, one_mul])
    (fun j => by rw [derivative_comp, tow_deriv hc]; simp)
    (fun j => by rw [tow_eval_zero, eval_comp]; simp)
    (fun j hj => by rw [tow_zero hc' hj, tow_zero hc hj, zero_comp]) 0
  have h2 := congrArg (eval s) key
  simp only [eval_comp, eval_add, eval_X, eval_C] at h2
  rw [← h2]
  unfold tow
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X, add_zero]
  ring

section Alg
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ℓ : G → ℕ}

theorem conv_sub_left {R : Type*} [CommRing R] (F F' H : G → R) (w : G) :
    conv ℓ (fun v => F v - F' v) H w = conv ℓ F H w - conv ℓ F' H w := by
  simp only [conv]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> ring

theorem conv_sub_right {R : Type*} [CommRing R] (F H H' : G → R) (w : G) :
    conv ℓ F (fun v => H v - H' v) w = conv ℓ F H w - conv ℓ F H' w := by
  simp only [conv]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> ring

theorem conv_congr {R : Type*} [CommRing R] {F F' H H' : G → R} {w : G}
    (h : ∀ u, ℓ u + ℓ (u⁻¹ * w) = ℓ w → F u = F' u ∧ H (u⁻¹ * w) = H' (u⁻¹ * w)) : conv ℓ F H w = conv ℓ F' H' w := by
  unfold conv
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs with hu
  · rw [(h u hu).1, (h u hu).2]
  · rfl

theorem conv_cls {R : Type*} [CommRing R] (hc : Cls ℓ) {F H : G → R} (hF : Cls F) (hH : Cls H) : Cls (conv ℓ F H) := by
  intro g w
  unfold conv
  symm
  refine Fintype.sum_equiv (MulAut.conj g).toEquiv _ _ fun u => ?_
  have e : (g * u * g⁻¹)⁻¹ * (g * w * g⁻¹) = g * (u⁻¹ * w) * g⁻¹ := by group
  simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply, e, hc g, hF g, hH g]

theorem unitFn_cls {R : Type*} [CommRing R] : Cls (unitFn : G → R) := by
  intro g w
  unfold unitFn
  have : g * w * g⁻¹ = 1 ↔ w = 1 := by
    constructor
    · intro h
      have : w = g⁻¹ * (g * w * g⁻¹) * g := by group
      rw [this, h]; group
    · rintro rfl; group
  simp only [this]

theorem npow_cls {R : Type*} [CommRing R] (hc : Cls ℓ) {F : G → R} (hF : Cls F) : ∀ j, Cls (npow ℓ F j)
  | 0 => unitFn_cls
  | j + 1 => conv_cls hc hF (npow_cls hc hF j)

theorem npow_add {R : Type*} [CommRing R] (hℓ : IsLen ℓ) (F : G → R) (m n : ℕ) :
    npow ℓ F (m + n) = conv ℓ (npow ℓ F m) (npow ℓ F n) := by
  induction m with
  | zero => rw [Nat.zero_add]; change _ = conv ℓ unitFn _; rw [conv_unit_left hℓ]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by ring]
    change conv ℓ F (npow ℓ F (m + n)) = conv ℓ (conv ℓ F (npow ℓ F m)) _
    rw [ih, conv_assoc hℓ]

theorem deriv_conv (P Q : G → ℝ[X]) (w : G) :
    derivative (conv ℓ P Q w) = conv ℓ (fun v => derivative (P v)) Q w + conv ℓ P (fun v => derivative (Q v)) w := by
  unfold conv
  rw [derivative_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs
  · rw [derivative_mul]
  · simp

theorem eval_npow (K : G → ℝ[X]) (a : ℝ) : ∀ (j : ℕ) (w : G), (npow ℓ K j w).eval a = npow ℓ (fun v => (K v).eval a) j w
  | 0, w => by simp only [npow, unitFn]; split_ifs <;> simp
  | j + 1, w => by
    change (conv ℓ K (npow ℓ K j) w).eval a = conv ℓ _ _ w
    rw [eval_conv]
    congr 1
    funext v
    exact eval_npow K a j v

/-! ### The exponential -/

variable (ℓ) in
/-- `exp(s κ)` for the convolution, a polynomial in `s` at each element. -/
noncomputable def Exp (κ : G → ℝ) (w : G) : ℝ[X] := tow (fun i => npow ℓ κ i w) (Finset.univ.sup ℓ) 0

theorem npow_sup (hℓ : IsLen ℓ) {R : Type*} [CommRing R] {κ : G → R} (hκ : κ 1 = 0) (w : G) (i : ℕ) (hi : Finset.univ.sup ℓ < i) : npow ℓ κ i w = 0 :=
  npow_eq_zero hℓ hκ i w (lt_of_le_of_lt (Finset.le_sup (f := ℓ) (Finset.mem_univ w)) hi)

theorem Exp_flow (hℓ : IsLen ℓ) {κ : G → ℝ} (hκ : κ 1 = 0) : IsFlow ℓ κ (Exp ℓ κ) := by
  refine ⟨hκ, fun w => ?_, fun w => ?_⟩
  · unfold Exp
    rw [tow_deriv (npow_sup hℓ hκ w)]
    unfold tow conv
    simp only [add_zero, zero_add]
    have : ∀ u : G, (if ℓ u + ℓ (u⁻¹ * w) = ℓ w then (∑ i ∈ Finset.range (Finset.univ.sup ℓ + 1), C (npow ℓ κ i u / (i.factorial : ℝ)) * X ^ i) * C (κ (u⁻¹ * w)) else 0)
        = ∑ i ∈ Finset.range (Finset.univ.sup ℓ + 1), C ((if ℓ u + ℓ (u⁻¹ * w) = ℓ w then npow ℓ κ i u * κ (u⁻¹ * w) else 0) / (i.factorial : ℝ)) * X ^ i := by
      intro u
      split_ifs
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_right_comm, ← C_mul]
        congr 2
        ring
      · simp
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, ← map_sum, ← Finset.sum_div]
    congr 3
    rw [npow_succ' hℓ]
    rfl
  · unfold Exp
    rw [tow_eval_zero]
    rfl

theorem Exp_rpow (hℓ : IsLen ℓ) {κ : G → ℝ} (hκ : κ 1 = 0) (x : ℝ) (w : G) :
    rpow ℓ (fun v => (Exp ℓ κ v).eval 1) x w = (Exp ℓ κ w).eval x := ((Exp_flow hℓ hκ).eval_eq hℓ x w).symm

/-- The polynomial `x -> F^x(w)`. -/
noncomputable def powP (ℓ : G → ℕ) (F : G → ℝ) (w : G) : ℝ[X] := (rpow_poly (ℓ := ℓ) F w).choose

theorem powP_eval (F : G → ℝ) (w : G) (x : ℝ) : (powP ℓ F w).eval x = rpow ℓ F x w := (rpow_poly (ℓ := ℓ) F w).choose_spec x

variable (ℓ) in
/-- The logarithm for the convolution: the derivative of `x -> F^x` at `0`. -/
noncomputable def logF (F : G → ℝ) (w : G) : ℝ := (derivative (powP ℓ F w)).eval 0

/-- The addition law of the real powers: `F^(x+y) = F^x * F^y`. -/
theorem rpow_add (hℓ : IsLen ℓ) (F : G → ℝ) (hF : F 1 = 1) (x y : ℝ) (w : G) : rpow ℓ F (x + y) w = conv ℓ (rpow ℓ F x) (rpow ℓ F y) w := by
  have hn : ∀ (m : ℕ) w, (powP ℓ F w).eval (m : ℝ) = npow ℓ F m w := fun m w => by rw [powP_eval, rpow_natCast hℓ F hF]
  have add1 : ∀ (x : ℝ) (n : ℕ) (w : G), (powP ℓ F w).eval (x + n) = conv ℓ (fun v => (powP ℓ F v).eval x) (fun v => (powP ℓ F v).eval (n : ℝ)) w := by
    intro x n w
    have h : (powP ℓ F w).comp (X + C (n : ℝ)) = conv ℓ (powP ℓ F) (fun v => C ((powP ℓ F v).eval (n : ℝ))) w := by
      refine poly_eq_of_nat fun m => ?_
      rw [eval_comp, eval_conv]
      simp only [eval_add, eval_X, eval_C]
      rw [← Nat.cast_add, hn, npow_add hℓ]
      congr 1 <;> funext v <;> rw [hn]
    have h2 := congrArg (eval x) h
    rw [eval_comp, eval_conv] at h2
    simpa using h2
  have add2 : ∀ (x : ℝ) (w : G), (powP ℓ F w).comp (C x + X) = conv ℓ (fun v => C ((powP ℓ F v).eval x)) (powP ℓ F) w := by
    intro x w
    refine poly_eq_of_nat fun n => ?_
    rw [eval_comp, eval_conv]
    simp only [eval_add, eval_X, eval_C]
    exact add1 x n w
  have h := congrArg (eval y) (add2 x w)
  rw [eval_comp, eval_conv] at h
  simp only [eval_add, eval_X, eval_C, powP_eval] at h
  exact h

theorem powP_flow (hℓ : IsLen ℓ) (F : G → ℝ) (hF : F 1 = 1) : IsFlow ℓ (logF ℓ F) (powP ℓ F) := by
  have hn : ∀ (m : ℕ) w, (powP ℓ F w).eval (m : ℝ) = npow ℓ F m w := fun m w => by rw [powP_eval, rpow_natCast hℓ F hF]
  have hz : ∀ w, (powP ℓ F w).eval 0 = unitFn w := fun w => by have := hn 0 w; rw [Nat.cast_zero] at this; exact this
  have add1 : ∀ (x : ℝ) (n : ℕ) (w : G), (powP ℓ F w).eval (x + n) = conv ℓ (fun v => (powP ℓ F v).eval x) (fun v => (powP ℓ F v).eval (n : ℝ)) w := by
    intro x n w
    have h : (powP ℓ F w).comp (X + C (n : ℝ)) = conv ℓ (powP ℓ F) (fun v => C ((powP ℓ F v).eval (n : ℝ))) w := by
      refine poly_eq_of_nat fun m => ?_
      rw [eval_comp, eval_conv]
      simp only [eval_add, eval_X, eval_C]
      rw [← Nat.cast_add, hn, npow_add hℓ]
      congr 1 <;> funext v <;> rw [hn]
    have h2 := congrArg (eval x) h
    rw [eval_comp, eval_conv] at h2
    simpa using h2
  have add2 : ∀ (x : ℝ) (w : G), (powP ℓ F w).comp (C x + X) = conv ℓ (fun v => C ((powP ℓ F v).eval x)) (powP ℓ F) w := by
    intro x w
    refine poly_eq_of_nat fun n => ?_
    rw [eval_comp, eval_conv]
    simp only [eval_add, eval_X, eval_C]
    exact add1 x n w
  have hP1 : powP ℓ F 1 = 1 := by
    refine poly_eq_of_nat fun m => ?_
    rw [hn, eval_one]
    induction m with
    | zero => simp [npow, unitFn]
    | succ m ih =>
      change conv ℓ F (npow ℓ F m) 1 = 1
      unfold conv
      rw [Finset.sum_eq_single 1]
      · simp [hℓ.one, hF, ih]
      · intro b _ hb
        rw [if_neg]
        intro h
        rw [hℓ.one] at h
        exact hb (hℓ.eq_one b (by omega))
      · simp
  refine ⟨by unfold logF; rw [hP1]; simp, fun w => ?_, hz⟩
  refine Polynomial.funext fun x => ?_
  have h := congrArg (fun p => (derivative p).eval 0) (add2 x w)
  rw [derivative_conv, derivative_comp, eval_conv] at h
  rw [eval_conv]
  simpa [eval_comp, logF] using h

theorem logF_cls (hℓ : IsLen ℓ) (hc : Cls ℓ) (F : G → ℝ) (hF : F 1 = 1) (hFc : Cls F) : Cls (logF ℓ F) := by
  intro g w
  unfold logF
  congr 2
  refine poly_eq_of_nat fun m => ?_
  rw [powP_eval, powP_eval, rpow_natCast hℓ F hF]
  exact npow_cls hc hFc m g w

theorem rpow_eq_Exp (hℓ : IsLen ℓ) (F : G → ℝ) (hF : F 1 = 1) (x : ℝ) (w : G) : rpow ℓ F x w = (Exp ℓ (logF ℓ F) w).eval x := by
  have h1 := powP_flow hℓ F hF
  have h2 := Exp_flow hℓ h1.gen_one
  rw [← powP_eval, flow_unique hℓ h1.gen_one h1.deriv h2.deriv (fun w => by rw [h1.zero, h2.zero]) (ℓ w) w rfl]

end Alg
end JALL

/-! ## Part 2 -/
namespace JALL
open Polynomial

section Alg
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ℓ : G → ℕ}

/-! ### The flow -/

variable (ℓ) in
/-- `T_k f (z)`: the sum over reduced `z = u v` of `θ(u,z) k(u) f(v)`. -/
noncomputable def Tk (θ : G → G → ℝ) (k f : G → ℝ[X]) (z : G) : ℝ[X] :=
  ∑ u : G, if ℓ u + ℓ (u⁻¹ * z) = ℓ z then C (θ u z) * (k u * f (u⁻¹ * z)) else 0

/-- `n_k(u) = θ(u,u) k(u)`. -/
noncomputable def nk (θ : G → G → ℝ) (k : G → ℝ[X]) (u : G) : ℝ[X] := C (θ u u) * k u

variable (ℓ) in
/-- The solution `K` of `K' = T_K K - n_K * K`, `K(0) = κ`, by recursion on the length. -/
noncomputable def Kf (θ : G → G → ℝ) (κ : G → ℝ) (z : G) : ℝ[X] :=
  C (κ z) + integ (∑ u : G, if _h : 0 < ℓ u ∧ 0 < ℓ (u⁻¹ * z) ∧ ℓ u + ℓ (u⁻¹ * z) = ℓ z then
    C (θ u z - θ u u) * (Kf θ κ u * Kf θ κ (u⁻¹ * z)) else 0)
termination_by ℓ z
decreasing_by all_goals omega

variable (ℓ) in

noncomputable def Af (θ : G → G → ℝ) (κ : G → ℝ) (z : G) : ℝ[X] :=
  C (unitFn z) + integ (∑ u : G, if _h : 0 < ℓ u ∧ ℓ u + ℓ (u⁻¹ * z) = ℓ z then
    C (θ u z) * (Kf ℓ θ κ u * Af θ κ (u⁻¹ * z)) else 0)
termination_by ℓ z
decreasing_by all_goals omega

theorem Kf_zero (θ : G → G → ℝ) (κ : G → ℝ) (z : G) : (Kf ℓ θ κ z).eval 0 = κ z := by
  rw [Kf, eval_add, integ_eval_zero, eval_C, add_zero]

theorem Af_zero (θ : G → G → ℝ) (κ : G → ℝ) (z : G) : (Af ℓ θ κ z).eval 0 = unitFn z := by
  rw [Af, eval_add, integ_eval_zero, eval_C, add_zero]

theorem Kf_one (hℓ : IsLen ℓ) (θ : G → G → ℝ) {κ : G → ℝ} (hκ : κ 1 = 0) : Kf ℓ θ κ 1 = 0 := by
  rw [Kf, hκ, C_0, zero_add]
  rw [Finset.sum_eq_zero]
  · simp [integ]
  · intro u _
    rw [dif_neg]
    rintro ⟨h1, h2, h3⟩
    rw [hℓ.one] at h3
    omega

theorem Kf_deriv (hℓ : IsLen ℓ) (θ : G → G → ℝ) {κ : G → ℝ} (hκ : κ 1 = 0) (z : G) :
    derivative (Kf ℓ θ κ z) = Tk ℓ θ (Kf ℓ θ κ) (Kf ℓ θ κ) z - conv ℓ (nk θ (Kf ℓ θ κ)) (Kf ℓ θ κ) z := by
  rw [Kf, derivative_add, derivative_C, zero_add, derivative_integ]
  unfold Tk conv nk
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : ℓ u + ℓ (u⁻¹ * z) = ℓ z
  · rw [if_pos h, if_pos h]
    by_cases h1 : 0 < ℓ u
    · by_cases h2 : 0 < ℓ (u⁻¹ * z)
      · rw [dif_pos ⟨h1, h2, h⟩, C_sub]; ring
      · have h3 : u⁻¹ * z = 1 := hℓ.eq_one _ (by omega)
        rw [dif_neg (fun hh => h2 hh.2.1), h3, Kf_one hℓ θ hκ]; ring
    · have h3 : u = 1 := hℓ.eq_one _ (by omega)
      subst h3
      rw [dif_neg (fun hh => h1 hh.1), Kf_one hℓ θ hκ]; ring
  · rw [if_neg h, if_neg h, dif_neg (fun hh => h hh.2.2), sub_zero]

theorem Af_deriv (hℓ : IsLen ℓ) (θ : G → G → ℝ) {κ : G → ℝ} (hκ : κ 1 = 0) (z : G) :
    derivative (Af ℓ θ κ z) = Tk ℓ θ (Kf ℓ θ κ) (Af ℓ θ κ) z := by
  rw [Af, derivative_add, derivative_C, zero_add, derivative_integ]
  unfold Tk
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : ℓ u + ℓ (u⁻¹ * z) = ℓ z
  · rw [if_pos h]
    by_cases h1 : 0 < ℓ u
    · rw [dif_pos ⟨h1, h⟩]
    · have h3 : u = 1 := hℓ.eq_one _ (by omega)
      subst h3
      rw [dif_neg (fun hh => h1 hh.1), Kf_one hℓ θ hκ]; ring
  · rw [if_neg h, dif_neg (fun hh => h hh.2)]

theorem Af_one (hℓ : IsLen ℓ) (θ : G → G → ℝ) {κ : G → ℝ} (hκ : κ 1 = 0) : Af ℓ θ κ 1 = 1 := by
  refine poly_eq_of_deriv ?_ (by rw [Af_zero]; simp [unitFn])
  rw [Af_deriv hℓ θ hκ, derivative_one]
  unfold Tk
  refine Finset.sum_eq_zero fun u _ => ?_
  split_ifs with hu
  · rw [hℓ.one] at hu
    have : u = 1 := hℓ.eq_one u (by omega)
    subst this
    rw [Kf_one hℓ θ hκ]; ring
  · rfl

theorem Kf_cls (hc : Cls ℓ) {θ : G → G → ℝ} (hθ : ∀ g u z, θ (g * u * g⁻¹) (g * z * g⁻¹) = θ u z) {κ : G → ℝ} (hκ : Cls κ) :
    ∀ (n : ℕ) (z : G), ℓ z = n → ∀ g, Kf ℓ θ κ (g * z * g⁻¹) = Kf ℓ θ κ z := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro z hz g
    rw [Kf, Kf, hκ g z]
    congr 2
    symm
    refine Fintype.sum_equiv (MulAut.conj g).toEquiv _ _ fun u => ?_
    have e : (g * u * g⁻¹)⁻¹ * (g * z * g⁻¹) = g * (u⁻¹ * z) * g⁻¹ := by group
    simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply, e, hc g]
    split_ifs with h
    · rw [ih (ℓ u) (by omega) u rfl g, ih (ℓ (u⁻¹ * z)) (by omega) _ rfl g, hθ, hθ]
    · rfl

theorem Af_cls (hc : Cls ℓ) {θ : G → G → ℝ} (hθ : ∀ g u z, θ (g * u * g⁻¹) (g * z * g⁻¹) = θ u z) {κ : G → ℝ} (hκ : Cls κ) :
    ∀ (n : ℕ) (z : G), ℓ z = n → ∀ g, Af ℓ θ κ (g * z * g⁻¹) = Af ℓ θ κ z := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro z hz g
    rw [Af, Af, unitFn_cls g z]
    congr 2
    symm
    refine Fintype.sum_equiv (MulAut.conj g).toEquiv _ _ fun u => ?_
    have e : (g * u * g⁻¹)⁻¹ * (g * z * g⁻¹) = g * (u⁻¹ * z) * g⁻¹ := by group
    simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply, e, hc g]
    split_ifs with h
    · rw [Kf_cls hc hθ hκ _ u rfl g, ih (ℓ (u⁻¹ * z)) (by omega) _ rfl g, hθ]
    · rfl

variable (ℓ) in
/-- The four-term identity on a set `NC`, in operator form. -/
def Four (θ : G → G → ℝ) (NC : Set G) : Prop :=
  ∀ z ∈ NC, ∀ f k g : G → ℝ[X], Cls f → Cls k → Cls g →
    Tk ℓ θ k (conv ℓ f g) z = conv ℓ (Tk ℓ θ k f) g z + conv ℓ f (Tk ℓ θ k g) z - conv ℓ f (conv ℓ (nk θ k) g) z

variable (ℓ) in
/-- `NC` is closed under the two parts of a reduced product. -/
def Down (NC : Set G) : Prop := ∀ z ∈ NC, ∀ u, ℓ u + ℓ (u⁻¹ * z) = ℓ z → u ∈ NC ∧ u⁻¹ * z ∈ NC

variable {θ : G → G → ℝ} {NC : Set G} {κ : G → ℝ}

theorem nk_cls (hθ : ∀ g u z, θ (g * u * g⁻¹) (g * z * g⁻¹) = θ u z) {k : G → ℝ[X]} (hk : Cls k) : Cls (nk θ k) := by
  intro g u; unfold nk; rw [hk g u, hθ]

theorem npow_deriv (hℓ : IsLen ℓ) (hc : Cls ℓ) (hD : Down ℓ NC) (hθ : ∀ g u z, θ (g * u * g⁻¹) (g * z * g⁻¹) = θ u z)
    (hF : Four ℓ θ NC) (hκ : κ 1 = 0) (hκc : Cls κ) (j : ℕ) : ∀ z ∈ NC,
    derivative (npow ℓ (Kf ℓ θ κ) j z) = Tk ℓ θ (Kf ℓ θ κ) (npow ℓ (Kf ℓ θ κ) j) z - conv ℓ (nk θ (Kf ℓ θ κ)) (npow ℓ (Kf ℓ θ κ) j) z := by
  have hKc : Cls (Kf ℓ θ κ) := fun g z => Kf_cls hc hθ hκc _ z rfl g
  induction j with
  | zero =>
    intro z _
    have h1 : derivative (npow ℓ (Kf ℓ θ κ) 0 z) = 0 := by
      simp only [npow, unitFn]; split_ifs <;> simp
    rw [h1]
    symm
    rw [sub_eq_zero]
    unfold Tk conv nk
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs with h
    · by_cases h2 : u⁻¹ * z = 1
      · have : u = z := inv_mul_eq_one.mp h2
        subst this; ring
      · simp [npow, unitFn, h2]
    · rfl
  | succ j ih =>
    intro z hz
    set K := Kf ℓ θ κ with hK
    change derivative (conv ℓ K (npow ℓ K j) z) = Tk ℓ θ K (conv ℓ K (npow ℓ K j)) z - conv ℓ (nk θ K) (conv ℓ K (npow ℓ K j)) z
    rw [deriv_conv]
    rw [conv_congr (F' := fun v => Tk ℓ θ K K v - conv ℓ (nk θ K) K v) (H' := npow ℓ K j) (fun u _ => ⟨Kf_deriv hℓ θ hκ u, rfl⟩)]
    rw [conv_congr (F' := K) (H := fun v => derivative (npow ℓ K j v)) (H' := fun v => Tk ℓ θ K (npow ℓ K j) v - conv ℓ (nk θ K) (npow ℓ K j) v)
      (fun u hu => ⟨rfl, ih _ (hD z hz u hu).2⟩)]
    rw [conv_sub_left, conv_sub_right, hF z hz K K (npow ℓ K j) hKc hKc (npow_cls hc hKc j), conv_assoc hℓ (nk θ K) K]
    ring

theorem X_deriv (hℓ : IsLen ℓ) (hc : Cls ℓ) (hD : Down ℓ NC) (hθ : ∀ g u z, θ (g * u * g⁻¹) (g * z * g⁻¹) = θ u z)
    (hF : Four ℓ θ NC) (hκ : κ 1 = 0) (hκc : Cls κ) (j : ℕ) : ∀ z ∈ NC,
    derivative (conv ℓ (Af ℓ θ κ) (npow ℓ (Kf ℓ θ κ) j) z) = Tk ℓ θ (Kf ℓ θ κ) (conv ℓ (Af ℓ θ κ) (npow ℓ (Kf ℓ θ κ) j)) z := by
  intro z hz
  have hKc : Cls (Kf ℓ θ κ) := fun g z => Kf_cls hc hθ hκc _ z rfl g
  have hAc : Cls (Af ℓ θ κ) := fun g z => Af_cls hc hθ hκc _ z rfl g
  rw [deriv_conv, hF z hz _ _ _ hAc hKc (npow_cls hc hKc j)]
  rw [conv_congr (F := fun v => derivative (Af ℓ θ κ v)) (F' := Tk ℓ θ (Kf ℓ θ κ) (Af ℓ θ κ)) (H' := npow ℓ (Kf ℓ θ κ) j) (fun u _ => ⟨Af_deriv hℓ θ hκ u, rfl⟩)]
  rw [conv_congr (F' := Af ℓ θ κ) (H := fun v => derivative (npow ℓ (Kf ℓ θ κ) j v))
      (H' := fun v => Tk ℓ θ (Kf ℓ θ κ) (npow ℓ (Kf ℓ θ κ) j) v - conv ℓ (nk θ (Kf ℓ θ κ)) (npow ℓ (Kf ℓ θ κ) j) v)
      (fun u hu => ⟨rfl, npow_deriv hℓ hc hD hθ hF hκ hκc j _ (hD z hz u hu).2⟩)]
  rw [conv_sub_right]
  ring

/-- At an element where `θ(u,z) = t` for all `u ≤ z`, `u ≠ 1`, the derivative moves one step up. -/
theorem X_step (hℓ : IsLen ℓ) (hc : Cls ℓ) (hD : Down ℓ NC) (hθ : ∀ g u z, θ (g * u * g⁻¹) (g * z * g⁻¹) = θ u z)
    (hF : Four ℓ θ NC) (hκ : κ 1 = 0) (hκc : Cls κ) {z : G} (hz : z ∈ NC) {t : ℝ}
    (ht : ∀ u, u ≠ 1 → ℓ u + ℓ (u⁻¹ * z) = ℓ z → θ u z = t) (j : ℕ) :
    derivative (conv ℓ (Af ℓ θ κ) (npow ℓ (Kf ℓ θ κ) j) z) = C t * conv ℓ (Af ℓ θ κ) (npow ℓ (Kf ℓ θ κ) (j + 1)) z := by
  have hAc : Cls (Af ℓ θ κ) := fun g z => Af_cls hc hθ hκc _ z rfl g
  rw [X_deriv hℓ hc hD hθ hF hκ hκc j z hz]
  have e : conv ℓ (Af ℓ θ κ) (npow ℓ (Kf ℓ θ κ) (j + 1)) = conv ℓ (Kf ℓ θ κ) (conv ℓ (Af ℓ θ κ) (npow ℓ (Kf ℓ θ κ) j)) := by
    change conv ℓ (Af ℓ θ κ) (conv ℓ (Kf ℓ θ κ) (npow ℓ (Kf ℓ θ κ) j)) = _
    rw [← conv_assoc hℓ, ← conv_assoc hℓ, conv_comm hc (Kf ℓ θ κ) (Af ℓ θ κ) hAc]
  rw [e]
  unfold Tk
  conv_rhs => rw [conv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs with h
  · by_cases h1 : u = 1
    · subst h1; rw [Kf_one hℓ θ hκ]; ring
    · rw [ht u h1 h]
  · simp

/-- **The abstract form of (J).** -/
theorem abstract_J (hℓ : IsLen ℓ) (hc : Cls ℓ) (hD : Down ℓ NC) (hθ : ∀ g u z, θ (g * u * g⁻¹) (g * z * g⁻¹) = θ u z)
    (hF : Four ℓ θ NC) (chi : G → ℝ) (h1 : chi 1 = 1) (hcl : Cls chi) (a : ℝ) {z : G} (hz : z ∈ NC) {t : ℝ}
    (ht : ∀ u, u ≠ 1 → ℓ u + ℓ (u⁻¹ * z) = ℓ z → θ u z = t) (s : ℝ) :
    rpow ℓ chi (s + a * t) z = conv ℓ (fun w => (Af ℓ θ (logF ℓ chi) w).eval a)
      (rpow ℓ (fun w => (Exp ℓ (fun v => (Kf ℓ θ (logF ℓ chi) v).eval a) w).eval 1) s) z := by
  set κ := logF ℓ chi with hκd
  have hκ : κ 1 = 0 := (powP_flow hℓ chi h1).gen_one
  have hκc : Cls κ := logF_cls hℓ hc chi h1 hcl
  have hK1 : Kf ℓ θ κ 1 = 0 := Kf_one hℓ θ hκ
  set N := Finset.univ.sup ℓ with hN
  have hcz : ∀ i, N < i → npow ℓ κ i z = 0 := fun i hi => npow_sup hℓ hκ z i hi
  have hX0 : ∀ j, N < j → conv ℓ (Af ℓ θ κ) (npow ℓ (Kf ℓ θ κ) j) z = 0 := by
    intro j hj
    unfold conv
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [npow_sup hℓ hK1 _ j hj]; simp
  have key : ∀ j, conv ℓ (Af ℓ θ κ) (npow ℓ (Kf ℓ θ κ) j) z = (tow (fun i => npow ℓ κ i z) N j).comp (C t * X) := by
    refine tower_unique t N _ _ (X_step hℓ hc hD hθ hF hκ hκc hz ht) (fun j => ?_) (fun j => ?_) (fun j hj => ?_)
    · rw [derivative_comp, tow_deriv hcz]; simp
    · rw [eval_conv, eval_comp]
      simp only [eval_mul, eval_C, eval_X, mul_zero, tow_eval_zero]
      have e1 : (fun v => (Af ℓ θ κ v).eval 0) = unitFn := by funext v; exact Af_zero θ κ v
      have e2 : (fun v => (npow ℓ (Kf ℓ θ κ) j v).eval 0) = npow ℓ κ j := by
        funext v; rw [eval_npow]; congr 1; funext v; exact Kf_zero θ κ v
      rw [e1, e2, conv_unit_left hℓ]
    · rw [hX0 j hj, tow_zero hcz hj, zero_comp]
  have hω : (Kf ℓ θ κ 1).eval a = 0 := by rw [hK1, eval_zero]
  rw [rpow_eq_Exp hℓ chi h1]
  have e3 : rpow ℓ (fun w => (Exp ℓ (fun v => (Kf ℓ θ κ v).eval a) w).eval 1) s
      = fun w => ∑ i ∈ Finset.range (N + 1), (s ^ i / (i.factorial : ℝ)) * npow ℓ (fun v => (Kf ℓ θ κ v).eval a) i w := by
    funext w
    rw [Exp_rpow hℓ (κ := fun v => (Kf ℓ θ κ v).eval a) hω]
    unfold Exp tow
    rw [eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [eval_mul, eval_C, eval_pow, eval_X, add_zero]
    ring
  rw [e3, conv_sum_right]
  change (tow (fun i => npow ℓ κ i z) N 0).eval (s + a * t) = _
  rw [mul_comm a t, ← tow_add hcz (t * a) s]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have h2 := congrArg (eval a) (key i)
  rw [eval_conv, eval_comp] at h2
  simp only [eval_mul, eval_C, eval_X, eval_npow] at h2
  exact h2.symm

/-! ### The four-term identity from the sum over reduced triples -/

theorem expR (hℓ : IsLen ℓ) (Φ : G → G → ℝ[X]) (z : G) :
    (∑ u : G, if ℓ u + ℓ (u⁻¹ * z) = ℓ z then (∑ w : G, if ℓ w + ℓ (w⁻¹ * (u⁻¹ * z)) = ℓ (u⁻¹ * z) then Φ u w else 0) else 0) =
    ∑ u : G, ∑ w : G, if ℓ u + ℓ w + ℓ (w⁻¹ * (u⁻¹ * z)) = ℓ z then Φ u w else 0 := by
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs with h
  · refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h2 : ℓ w + ℓ (w⁻¹ * (u⁻¹ * z)) = ℓ (u⁻¹ * z)
    · rw [if_pos h2, if_pos (by omega)]
    · rw [if_neg h2, if_neg (by omega)]
  · symm
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [if_neg]
    intro h3
    have h1 := hℓ.mul_le w (w⁻¹ * (u⁻¹ * z))
    have h2 := hℓ.mul_le u (u⁻¹ * z)
    simp only [mul_inv_cancel_left] at h1 h2
    omega

theorem expL (hℓ : IsLen ℓ) (Φ : G → G → ℝ[X]) (z : G) :
    (∑ y : G, if ℓ y + ℓ (y⁻¹ * z) = ℓ z then (∑ x : G, if ℓ x + ℓ (x⁻¹ * y) = ℓ y then Φ x (x⁻¹ * y) else 0) else 0) =
    ∑ x : G, ∑ u : G, if ℓ x + ℓ u + ℓ (u⁻¹ * (x⁻¹ * z)) = ℓ z then Φ x u else 0 := by
  have L : (∑ y : G, if ℓ y + ℓ (y⁻¹ * z) = ℓ z then (∑ x : G, if ℓ x + ℓ (x⁻¹ * y) = ℓ y then Φ x (x⁻¹ * y) else 0) else 0) =
      ∑ y : G, ∑ x : G, if ℓ x + ℓ (x⁻¹ * y) + ℓ (y⁻¹ * z) = ℓ z then Φ x (x⁻¹ * y) else 0 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with h
    · refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h2 : ℓ x + ℓ (x⁻¹ * y) = ℓ y
      · rw [if_pos h2, if_pos (by omega)]
      · rw [if_neg h2, if_neg (by omega)]
    · symm
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [if_neg]
      intro h3
      have h1 := hℓ.mul_le x (x⁻¹ * y)
      have h2 := hℓ.mul_le y (y⁻¹ * z)
      simp only [mul_inv_cancel_left] at h1 h2
      omega
  rw [L, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Fintype.sum_equiv (Equiv.mulLeft x⁻¹) _ _ fun y => ?_
  simp [mul_assoc]

theorem swapT (hc : Cls ℓ) (Φ : G → G → ℝ[X]) (z : G) :
    (∑ x : G, ∑ u : G, if ℓ x + ℓ u + ℓ (u⁻¹ * (x⁻¹ * z)) = ℓ z then Φ x u else 0) =
    ∑ u : G, ∑ w : G, if ℓ u + ℓ w + ℓ (w⁻¹ * (u⁻¹ * z)) = ℓ z then Φ (u * w * u⁻¹) u else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  symm
  refine Fintype.sum_equiv (MulAut.conj u).toEquiv _ _ fun w => ?_
  have e : u⁻¹ * ((u * w * u⁻¹)⁻¹ * z) = w⁻¹ * (u⁻¹ * z) := by group
  simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply, e, hc u w]
  rw [add_comm (ℓ u) (ℓ w)]

theorem four_of_sum (hℓ : IsLen ℓ) (hc : Cls ℓ)
    (H : ∀ z ∈ NC, ∀ f k g : G → ℝ[X], Cls f → Cls k → Cls g →
      ∑ u : G, ∑ w : G, (if ℓ u + ℓ w + ℓ (w⁻¹ * (u⁻¹ * z)) = ℓ z then
        C (θ (u * w * u⁻¹) z + θ w w - θ (u * w * u⁻¹) (u * w) - θ w (u⁻¹ * z)) * (f u * k w * g (w⁻¹ * (u⁻¹ * z))) else 0) = 0) :
    Four ℓ θ NC := by
  intro z hz f k g hf hk hg
  have a1 : Tk ℓ θ k (conv ℓ f g) z = ∑ u : G, ∑ w : G, if ℓ u + ℓ w + ℓ (w⁻¹ * (u⁻¹ * z)) = ℓ z then
      C (θ (u * w * u⁻¹) z) * (f u * k w * g (w⁻¹ * (u⁻¹ * z))) else 0 := by
    have : Tk ℓ θ k (conv ℓ f g) z = ∑ x : G, if ℓ x + ℓ (x⁻¹ * z) = ℓ z then
        (∑ u : G, if ℓ u + ℓ (u⁻¹ * (x⁻¹ * z)) = ℓ (x⁻¹ * z) then C (θ x z) * (k x * (f u * g (u⁻¹ * (x⁻¹ * z)))) else 0) else 0 := by
      unfold Tk conv
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs
      · rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        split_ifs <;> simp
      · rfl
    rw [this, expR hℓ (fun x u => C (θ x z) * (k x * (f u * g (u⁻¹ * (x⁻¹ * z))))), swapT hc (fun x u => C (θ x z) * (k x * (f u * g (u⁻¹ * (x⁻¹ * z)))))]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
    have e : u⁻¹ * ((u * w * u⁻¹)⁻¹ * z) = w⁻¹ * (u⁻¹ * z) := by group
    simp only [e, hk u w]
    split_ifs
    · ring
    · rfl
  have a2 : conv ℓ (Tk ℓ θ k f) g z = ∑ u : G, ∑ w : G, if ℓ u + ℓ w + ℓ (w⁻¹ * (u⁻¹ * z)) = ℓ z then
      C (θ (u * w * u⁻¹) (u * w)) * (f u * k w * g (w⁻¹ * (u⁻¹ * z))) else 0 := by
    have : conv ℓ (Tk ℓ θ k f) g z = ∑ y : G, if ℓ y + ℓ (y⁻¹ * z) = ℓ z then
        (∑ x : G, if ℓ x + ℓ (x⁻¹ * y) = ℓ y then (fun x u => C (θ x (x * u)) * (k x * f u) * g ((x * u)⁻¹ * z)) x (x⁻¹ * y) else 0) else 0 := by
      unfold Tk conv
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> simp
      · rfl
    rw [this, expL hℓ (fun x u => C (θ x (x * u)) * (k x * f u) * g ((x * u)⁻¹ * z)) z, swapT hc (fun x u => C (θ x (x * u)) * (k x * f u) * g ((x * u)⁻¹ * z)) z]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
    have e : u * w * u⁻¹ * u = u * w := by group
    have e2 : (u * w)⁻¹ * z = w⁻¹ * (u⁻¹ * z) := by group
    simp only [e, e2, hk u w]
    split_ifs
    · ring
    · rfl
  have a3 : ∀ q : G → G → ℝ, (∑ u : G, if ℓ u + ℓ (u⁻¹ * z) = ℓ z then f u * (∑ w : G, if ℓ w + ℓ (w⁻¹ * (u⁻¹ * z)) = ℓ (u⁻¹ * z) then
      C (q w (u⁻¹ * z)) * (k w * g (w⁻¹ * (u⁻¹ * z))) else 0) else 0) = ∑ u : G, ∑ w : G, if ℓ u + ℓ w + ℓ (w⁻¹ * (u⁻¹ * z)) = ℓ z then
      C (q w (u⁻¹ * z)) * (f u * k w * g (w⁻¹ * (u⁻¹ * z))) else 0 := by
    intro q
    rw [← expR hℓ (fun u w => C (q w (u⁻¹ * z)) * (f u * k w * g (w⁻¹ * (u⁻¹ * z))))]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      split_ifs
      · ring
      · simp
    · rfl
  have a4 := a3 θ
  have a5 := a3 (fun w _ => θ w w)
  have b4 : conv ℓ f (Tk ℓ θ k g) z = _ := a4
  have b5 : conv ℓ f (conv ℓ (nk θ k) g) z = ∑ u : G, ∑ w : G, if ℓ u + ℓ w + ℓ (w⁻¹ * (u⁻¹ * z)) = ℓ z then
      C (θ w w) * (f u * k w * g (w⁻¹ * (u⁻¹ * z))) else 0 := by
    refine Eq.trans ?_ a5
    unfold conv nk
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs
    · congr 1
      refine Finset.sum_congr rfl fun w _ => ?_
      split_ifs
      · ring
      · rfl
    · rfl
  rw [a1, a2, b4, b5, ← sub_eq_zero]
  refine Eq.trans ?_ (H z hz f k g hf hk hg)
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
  split_ifs
  · simp only [C_add, C_sub]; ring
  · ring

end Alg
end JALL

/-! ## Part 3 -/
namespace JALL
open Polynomial

section Avg
variable {G : Type*} [Group G] {R : Type*} [Fintype R] [DecidableEq R] [MulAction G R]

open Classical in
/-- The orbit of `b` under the powers of `z`. -/
noncomputable def orb (z : G) (b : R) : Finset R := Finset.univ.filter fun b' => ∃ k : ℤ, z ^ k • b = b'

/-- `ρ(z,b) = 1 / (length of the z-orbit of b)`. -/
noncomputable def rho (z : G) (b : R) : ℝ := 1 / ((orb z b).card : ℝ)

theorem mem_orb {z : G} {b b' : R} : b' ∈ orb z b ↔ ∃ k : ℤ, z ^ k • b = b' := by
  classical
  simp [orb]

theorem orb_eq {z : G} {b b' : R} (h : b' ∈ orb z b) : orb z b' = orb z b := by
  obtain ⟨k, hk⟩ := mem_orb.mp h
  ext x
  rw [mem_orb, mem_orb]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m + k, by rw [zpow_add, mul_smul, hk, hm]⟩
  · rintro ⟨m, hm⟩
    refine ⟨m - k, ?_⟩
    rw [← hk, ← mul_smul, ← zpow_add, sub_add_cancel, hm]

theorem orb_self (z : G) (b : R) : b ∈ orb z b := mem_orb.mpr ⟨0, by simp⟩

theorem orb_symm {z : G} {b b' : R} (h : b' ∈ orb z b) : b ∈ orb z b' := by
  rw [orb_eq h]; exact orb_self z b

theorem orb_pos (z : G) (b : R) : 0 < (orb z b).card := Finset.card_pos.mpr ⟨b, orb_self z b⟩

theorem orb_conj (g z : G) (b : R) : (orb (g * z * g⁻¹) (g • b)).card = (orb z b).card := by
  symm
  refine Finset.card_bij (fun x _ => g • x) ?_ ?_ ?_
  · intro x hx
    obtain ⟨k, hk⟩ := mem_orb.mp hx
    refine mem_orb.mpr ⟨k, ?_⟩
    rw [conj_zpow, ← hk, ← mul_smul, ← mul_smul]; congr 1; group
  · intro x _ y _ h
    exact MulAction.injective g h
  · intro y hy
    obtain ⟨k, hk⟩ := mem_orb.mp hy
    refine ⟨z ^ k • b, mem_orb.mpr ⟨k, rfl⟩, ?_⟩
    rw [← hk, conj_zpow, ← mul_smul, ← mul_smul]; congr 1; group

theorem orb_le [Finite G] (z : G) (b : R) : (orb z b).card ≤ orderOf z := by
  classical
  have : orb z b ⊆ (Finset.range (orderOf z)).image (fun i => z ^ i • b) := by
    intro x hx
    obtain ⟨k, hk⟩ := mem_orb.mp hx
    have hpos : 0 < orderOf z := orderOf_pos z
    refine Finset.mem_image.mpr ⟨(k % (orderOf z : ℤ)).toNat, ?_, ?_⟩
    · rw [Finset.mem_range]
      have h1 := Int.emod_nonneg k (b := (orderOf z : ℤ)) (by exact_mod_cast hpos.ne')
      have h2 := Int.emod_lt_of_pos k (b := (orderOf z : ℤ)) (by exact_mod_cast hpos)
      omega
    · rw [← hk]
      congr 1
      have h1 := Int.emod_nonneg k (b := (orderOf z : ℤ)) (by exact_mod_cast hpos.ne')
      rw [← zpow_natCast, Int.toNat_of_nonneg h1, zpow_mod_orderOf]
  calc (orb z b).card ≤ _ := Finset.card_le_card this
    _ ≤ (Finset.range (orderOf z)).card := Finset.card_image_le
    _ = orderOf z := Finset.card_range _

/-- `1` if the signs of `x` and `y` differ, else `0`. -/
noncomputable def sd (pos : R → Prop) (x y : R) : ℝ := by
  classical exact if (pos x ↔ pos y) then 0 else 1

variable {pos : R → Prop}

theorem const_orb {z : G} (N : R → ℝ[X]) (hN : ∀ b, N (z • b) = N b) : ∀ b b', b' ∈ orb z b → N b' = N b := by
  have hNk : ∀ (k : ℤ) b, N (z ^ k • b) = N b := by
    intro k
    induction k using Int.induction_on with
    | zero => intro b; simp
    | succ i ih => intro b; rw [zpow_add_one, mul_smul, ih, hN]
    | pred i ih =>
      intro b
      rw [zpow_sub_one, mul_smul, ih]
      have := hN (z⁻¹ • b)
      rw [smul_inv_smul] at this
      exact this.symm
  intro b b' h
  obtain ⟨k, hk⟩ := mem_orb.mp h
  rw [← hk, hNk]

/-- The indicator of a step from positive to negative: `b` positive, `z⁻¹ b` not. -/
noncomputable def desc (pos : R → Prop) (z : G) (b : R) : ℝ := by
  classical exact if pos b ∧ ¬ pos (z⁻¹ • b) then 1 else 0

/-- One descent in each orbit: each orbit carries weight one. -/
theorem avg_desc {z : G} {Φ : Finset R}
    (hU : ∀ b ∈ Φ, ∃! b', b' ∈ orb z b ∧ pos b' ∧ ¬ pos (z⁻¹ • b'))
    (N : R → ℝ[X]) (hN : ∀ b, N (z • b) = N b) (h0 : ∀ b, b ∉ Φ → N b = 0) :
    ∑ b : R, C (desc pos z b) * N b = ∑ b : R, C (rho z b) * N b := by
  classical
  have hNo := const_orb N hN
  have h3 : ∀ b, C (rho z b) * N b = ∑ b' : R, if b' ∈ orb z b then C (desc pos z b' * rho z b') * N b' else 0 := by
    intro b
    by_cases hb : b ∈ Φ
    · obtain ⟨x, ⟨hx1, hx2⟩, hx3⟩ := hU b hb
      rw [Finset.sum_eq_single x]
      · rw [if_pos hx1, hNo b x hx1]
        have e1 : desc pos z x = 1 := by simp only [desc]; rw [if_pos hx2]
        have e2 : rho z x = rho z b := by unfold rho; rw [orb_eq hx1]
        rw [e1, e2, one_mul]
      · intro y _ hy
        by_cases hy1 : y ∈ orb z b
        · have : desc pos z y = 0 := by
            simp only [desc]
            rw [if_neg]
            intro h
            exact hy (hx3 y ⟨hy1, h⟩)
          rw [if_pos hy1, this]; simp
        · rw [if_neg hy1]
      · intro h; exact absurd (Finset.mem_univ x) h
    · rw [h0 b hb, mul_zero]
      symm
      refine Finset.sum_eq_zero fun y _ => ?_
      split_ifs with hy
      · rw [hNo b y hy, h0 b hb, mul_zero]
      · rfl
  rw [Finset.sum_congr rfl fun b _ => h3 b, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => ?_
  have h4 : ∀ b, (if b' ∈ orb z b then C (desc pos z b' * rho z b') * N b' else 0) = if b ∈ orb z b' then C (desc pos z b' * rho z b') * N b' else 0 := by
    intro b
    by_cases h : b' ∈ orb z b
    · rw [if_pos h, if_pos (orb_symm h)]
    · rw [if_neg h, if_neg (fun h' => h (orb_symm h'))]
  rw [Finset.sum_congr rfl fun b _ => h4 b, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  congr 1
  rw [← C_eq_natCast, ← C_mul]
  congr 1
  unfold rho
  have : ((orb z b').card : ℝ) ≠ 0 := by exact_mod_cast (orb_pos z b').ne'
  field_simp

/-- One step from positive to negative in each orbit gives the average. -/
theorem avg_core {z : G} {Φ : Finset R}
    (hU : ∀ b ∈ Φ, ∃! b', b' ∈ orb z b ∧ pos b' ∧ ¬ pos (z⁻¹ • b'))
    (N : R → ℝ[X]) (hN : ∀ b, N (z • b) = N b) (h0 : ∀ b, b ∉ Φ → N b = 0) :
    ∑ b : R, C (sd pos b (z⁻¹ • b)) * N b = 2 * ∑ b : R, C (rho z b) * N b := by
  classical
  set p : R → ℝ := fun b => if pos b then 1 else 0 with hp
  -- the two directions of change have the same total weight
  have h1 : ∑ b : R, C (p b) * N b = ∑ b : R, C (p (z⁻¹ • b)) * N b := by
    symm
    refine Fintype.sum_equiv (MulAction.toPerm z⁻¹) _ _ fun b => ?_
    have := hN (z⁻¹ • b)
    rw [smul_inv_smul] at this
    simp only [MulAction.toPerm_apply]
    rw [this]
  have h2 : ∀ b, C (sd pos b (z⁻¹ • b)) * N b = 2 * (C (desc pos z b) * N b) - (C (p b) * N b - C (p (z⁻¹ • b)) * N b) := by
    intro b
    have : sd pos b (z⁻¹ • b) = 2 * desc pos z b - (p b - p (z⁻¹ • b)) := by
      simp only [sd, desc, hp]
      by_cases a1 : pos b <;> by_cases a2 : pos (z⁻¹ • b) <;> simp [a1, a2] <;> norm_num
    rw [this]
    simp only [C_sub, C_mul, C_ofNat]
    ring
  rw [Finset.sum_congr rfl fun b _ => h2 b, Finset.sum_sub_distrib, Finset.sum_sub_distrib, h1, sub_self, sub_zero, ← Finset.mul_sum,
    avg_desc hU N hN h0]

/-- The average for a family of weighted subsets that `z` permutes. -/
theorem avg_fam {z : G} {Φ : Finset R}
    (hU : ∀ b ∈ Φ, ∃! b', b' ∈ orb z b ∧ pos b' ∧ ¬ pos (z⁻¹ • b'))
    {ι : Type*} [Fintype ι] (c : ι → ℝ[X]) (S : ι → Finset R) (σ : ι ≃ ι) (hc : ∀ i, c (σ i) = c i)
    (hS : ∀ i b, z • b ∈ S (σ i) ↔ b ∈ S i) (hsub : ∀ i, c i ≠ 0 → S i ⊆ Φ) :
    ∑ i, c i * C (∑ b ∈ S i, sd pos b (z⁻¹ • b)) = 2 * ∑ i, c i * C (∑ b ∈ S i, rho z b) := by
  classical
  have key : ∀ φ : R → ℝ, ∑ i, c i * C (∑ b ∈ S i, φ b) = ∑ b : R, C (φ b) * ∑ i, if b ∈ S i then c i else 0 := by
    intro φ
    have : ∀ i, c i * C (∑ b ∈ S i, φ b) = ∑ b : R, if b ∈ S i then C (φ b) * c i else 0 := by
      intro i
      rw [Finset.sum_ite_mem, Finset.univ_inter, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [key, key]
  refine avg_core hU _ (fun b => ?_) (fun b hb => ?_)
  · symm
    refine Fintype.sum_equiv σ _ _ fun i => ?_
    rw [hc i]
    by_cases h : b ∈ S i
    · rw [if_pos h, if_pos ((hS i b).mpr h)]
    · rw [if_neg h, if_neg (fun h' => h ((hS i b).mp h'))]
  · refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with h
    · by_contra hne
      exact hb (hsub i hne h)
    · rfl

/-- `θ(w,z)`: the mean of `ρ(z,b)` over `b ∈ Φ_w`. -/
noncomputable def theta (Φ : G → Finset R) (w z : G) : ℝ := (∑ b ∈ Φ w, rho z b) / ((Φ w).card : ℝ)

theorem theta_conj {Φ : G → Finset R} (hΦ : ∀ g w b, g • b ∈ Φ (g * w * g⁻¹) ↔ b ∈ Φ w) (g u z : G) :
    theta Φ (g * u * g⁻¹) (g * z * g⁻¹) = theta Φ u z := by
  have hbij : ∀ f1 f2 : R → ℝ, (∀ b, f2 (g • b) = f1 b) → ∑ b ∈ Φ u, f1 b = ∑ b ∈ Φ (g * u * g⁻¹), f2 b := by
    intro f1 f2 hf
    refine Finset.sum_bij (fun b _ => g • b) (fun b hb => (hΦ g u b).mpr hb) (fun a _ b _ h => MulAction.injective g h) ?_ (fun b _ => (hf b).symm)
    intro b hb
    refine ⟨g⁻¹ • b, ?_, smul_inv_smul g b⟩
    rw [← hΦ g u, smul_inv_smul]; exact hb
  unfold theta
  congr 1
  · symm
    refine hbij _ _ fun b => ?_
    unfold rho; rw [orb_conj]
  · have := hbij (fun _ => 1) (fun _ => 1) (fun _ => rfl)
    simpa using this.symm

end Avg

section FourT
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ℓ : G → ℕ} {R : Type*} [Fintype R] [DecidableEq R] [MulAction G R]
  {pos : R → Prop} {Φ : G → Finset R} {NC : Set G}

theorem card_conj (hΦ : ∀ g w b, g • b ∈ Φ (g * w * g⁻¹) ↔ b ∈ Φ w) (g w : G) : (Φ (g * w * g⁻¹)).card = (Φ w).card := by
  symm
  refine Finset.card_bij (fun b _ => g • b) (fun b hb => (hΦ g w b).mpr hb) (fun a _ b _ h => MulAction.injective g h) ?_
  intro b hb
  refine ⟨g⁻¹ • b, ?_, smul_inv_smul g b⟩
  rw [← hΦ g w, smul_inv_smul]; exact hb

/-- **The four-term identity** from the unique descent in each orbit and the four-sign identity. -/
theorem four_theta (hℓ : IsLen ℓ) (hc : Cls ℓ) (hD : Down ℓ NC)
    (hΦ : ∀ g w b, g • b ∈ Φ (g * w * g⁻¹) ↔ b ∈ Φ w)
    (hsub : ∀ z ∈ NC, ∀ u, ℓ u + ℓ (u⁻¹ * z) = ℓ z → Φ u ⊆ Φ z)
    (hU : ∀ z ∈ NC, ∀ b ∈ Φ z, ∃! b', b' ∈ orb z b ∧ pos b' ∧ ¬ pos (z⁻¹ • b'))
    (hS : ∀ z ∈ NC, ∀ u w, ℓ u + ℓ w + ℓ (w⁻¹ * (u⁻¹ * z)) = ℓ z → ∀ b ∈ Φ w,
      sd pos b (w⁻¹ • b) + sd pos (u • b) (z⁻¹ • u • b) = sd pos (u • b) (w⁻¹ • b) + sd pos b ((u⁻¹ * z)⁻¹ • b)) :
    Four ℓ (theta Φ) NC := by
  classical
  refine four_of_sum hℓ hc fun z hz f k g hf hk hg => ?_
  have hinv : ∀ z b, z • b ∈ Φ z ↔ b ∈ Φ z := by
    intro z b
    have := hΦ z z b
    rwa [mul_inv_cancel_right] at this
  -- length bookkeeping
  have red : ∀ u w, ℓ u + ℓ w + ℓ (w⁻¹ * (u⁻¹ * z)) = ℓ z →
      (ℓ u + ℓ (u⁻¹ * z) = ℓ z ∧ ℓ w + ℓ (w⁻¹ * (u⁻¹ * z)) = ℓ (u⁻¹ * z)) ∧
      (ℓ (u * w) + ℓ ((u * w)⁻¹ * z) = ℓ z ∧ ℓ (u * w * u⁻¹) + ℓ ((u * w * u⁻¹)⁻¹ * (u * w)) = ℓ (u * w)) ∧
      ℓ (u * w * u⁻¹) + ℓ ((u * w * u⁻¹)⁻¹ * z) = ℓ z ∧ ℓ w + ℓ (w⁻¹ * w) = ℓ w := by
    intro u w h
    have a1 := hℓ.mul_le w (w⁻¹ * (u⁻¹ * z))
    have a2 := hℓ.mul_le u (u⁻¹ * z)
    have a3 := hℓ.mul_le (u * w) ((u * w)⁻¹ * z)
    have a4 := hℓ.mul_le u w
    have e1 : (u * w)⁻¹ * z = w⁻¹ * (u⁻¹ * z) := by group
    have e2 : (u * w * u⁻¹)⁻¹ * (u * w) = u := by group
    have e3 : (u * w * u⁻¹)⁻¹ * z = u * (w⁻¹ * (u⁻¹ * z)) := by group
    have a5 := hℓ.mul_le u (w⁻¹ * (u⁻¹ * z))
    have a6 := hℓ.mul_le (u * w * u⁻¹) ((u * w * u⁻¹)⁻¹ * z)
    rw [mul_inv_cancel_left] at a1 a2 a3 a6
    rw [e1] at a3 ⊢
    rw [e2]
    rw [e3] at a6 ⊢
    rw [hc u w] at a6 ⊢
    rw [inv_mul_cancel, hℓ.one]
    omega
  set P : G → G → ℝ[X] := fun u w => if ℓ u + ℓ w + ℓ (w⁻¹ * (u⁻¹ * z)) = ℓ z then
    C (1 / ((Φ w).card : ℝ)) * (f u * k w * g (w⁻¹ * (u⁻¹ * z))) else 0 with hP
  have hPne : ∀ u w, P u w ≠ 0 → ℓ u + ℓ w + ℓ (w⁻¹ * (u⁻¹ * z)) = ℓ z := by
    intro u w h; by_contra h2; exact h (by simp only [hP]; rw [if_neg h2])
  -- the four sums
  have T1 : ∑ u : G, ∑ w : G, P u w * C (∑ b ∈ Φ w, sd pos b (w⁻¹ • b)) = 2 * ∑ u : G, ∑ w : G, P u w * C (∑ b ∈ Φ w, rho w b) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : P u w = 0
    · rw [h]; simp
    · have h1 := red u w (hPne u w h)
      have hwNC : w ∈ NC := (hD _ (hD z hz u h1.1.1).2 w h1.1.2).1
      have := avg_fam (z := w) (Φ := Φ w) (hU w hwNC) (ι := Unit) (fun _ => P u w) (fun _ => Φ w) (Equiv.refl _) (fun _ => rfl)
        (fun _ b => hinv w b) (fun _ _ => le_rfl)
      simpa using this
  have conjP : ∀ g' u w, g' * z * g'⁻¹ = z → P (g' * u * g'⁻¹) (g' * w * g'⁻¹) = P u w := by
    intro g' u w hg'
    have e : (g' * w * g'⁻¹)⁻¹ * ((g' * u * g'⁻¹)⁻¹ * z) = g' * (w⁻¹ * (u⁻¹ * z)) * g'⁻¹ := by
      conv_lhs => rw [← hg']
      group
    simp only [hP, e, hc g', hf g', hk g', hg g', card_conj hΦ]
  have T2 : ∑ u : G, ∑ w : G, P u w * C (∑ b ∈ Φ (u * w * u⁻¹), sd pos b (z⁻¹ • b)) =
      2 * ∑ u : G, ∑ w : G, P u w * C (∑ b ∈ Φ (u * w * u⁻¹), rho z b) := by
    have := avg_fam (z := z) (Φ := Φ z) (hU z hz) (ι := G × G) (fun x => P x.1 x.2) (fun x => Φ (x.1 * x.2 * x.1⁻¹))
      (Equiv.prodCongr (MulAut.conj z).toEquiv (MulAut.conj z).toEquiv)
      (fun x => by
        simp only [Equiv.prodCongr_apply, Prod.map, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply]
        exact conjP z x.1 x.2 (by group))
      (fun x b => by
        simp only [Equiv.prodCongr_apply, Prod.map, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply]
        rw [← hΦ z (x.1 * x.2 * x.1⁻¹) b]
        rw [show z * x.1 * z⁻¹ * (z * x.2 * z⁻¹) * (z * x.1 * z⁻¹)⁻¹ = z * (x.1 * x.2 * x.1⁻¹) * z⁻¹ by group])
      (fun x hx => hsub z hz _ (red x.1 x.2 (hPne _ _ hx)).2.2.1)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at this
    exact this
  have T4 : ∑ u : G, ∑ w : G, P u w * C (∑ b ∈ Φ w, sd pos b ((u⁻¹ * z)⁻¹ • b)) =
      2 * ∑ u : G, ∑ w : G, P u w * C (∑ b ∈ Φ w, rho (u⁻¹ * z) b) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : ℓ u + ℓ (u⁻¹ * z) = ℓ z
    · have hy : u⁻¹ * z ∈ NC := (hD z hz u hu).2
      refine avg_fam (z := u⁻¹ * z) (Φ := Φ (u⁻¹ * z)) (hU _ hy) (ι := G) (fun w => P u w) (fun w => Φ w)
        (MulAut.conj (u⁻¹ * z)).toEquiv (fun w => ?_) (fun w b => ?_) (fun w hw => ?_)
      · have e : ((u⁻¹ * z) * w * (u⁻¹ * z)⁻¹)⁻¹ * (u⁻¹ * z) = (u⁻¹ * z) * (w⁻¹ * (u⁻¹ * z)) * (u⁻¹ * z)⁻¹ := by group
        simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply, hP, e, hc (u⁻¹ * z), hk (u⁻¹ * z), hg (u⁻¹ * z), card_conj hΦ]
      · simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply]
        exact hΦ _ w b
      · exact hsub _ hy w (red u w (hPne _ _ hw)).1.2
    · have : ∀ w, P u w = 0 := by
        intro w; by_contra h; exact hu (red u w (hPne _ _ h)).1.1
      simp [this]
  have T3 : ∑ u : G, ∑ w : G, P u w * C (∑ b ∈ Φ (u * w * u⁻¹), sd pos b ((u * w)⁻¹ • b)) =
      2 * ∑ u : G, ∑ w : G, P u w * C (∑ b ∈ Φ (u * w * u⁻¹), rho (u * w) b) := by
    have sw : ∀ F : G → G → ℝ[X], ∑ u : G, ∑ w : G, F u (u * w) = ∑ x : G, ∑ u : G, F u x := by
      intro F
      rw [Finset.sum_comm (f := fun x u => F u x)]
      refine Finset.sum_congr rfl fun u _ => ?_
      exact Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun w => rfl
    have s1 := sw fun u x => P u (u⁻¹ * x) * C (∑ b ∈ Φ (x * u⁻¹), sd pos b (x⁻¹ • b))
    have s2 := sw fun u x => P u (u⁻¹ * x) * C (∑ b ∈ Φ (x * u⁻¹), rho x b)
    simp only [inv_mul_cancel_left] at s1 s2
    rw [s1, s2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : ℓ x + ℓ (x⁻¹ * z) = ℓ z
    · have hy : x ∈ NC := (hD z hz x hx).1
      refine avg_fam (z := x) (Φ := Φ x) (hU _ hy) (ι := G) (fun u => P u (u⁻¹ * x)) (fun u => Φ (x * u⁻¹))
        (MulAut.conj x).toEquiv (fun u => ?_) (fun u b => ?_) (fun u hu => ?_)
      · have e : (x * u * x⁻¹)⁻¹ * x = x * (u⁻¹ * x) * x⁻¹ := by group
        have e2 : ∀ u, (u⁻¹ * x)⁻¹ * (u⁻¹ * z) = x⁻¹ * z := by intro u; group
        simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply, hP, e2]
        simp only [e, hc x, hk x, hf x, card_conj hΦ]
      · simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply]
        rw [← hΦ x (x * u⁻¹) b, show x * (x * u * x⁻¹)⁻¹ = x * (x * u⁻¹) * x⁻¹ by group]
      · have := (red u (u⁻¹ * x) (hPne _ _ hu)).2.1.2
        rw [mul_inv_cancel_left] at this
        exact hsub _ hy _ this
    · have : ∀ u, P u (u⁻¹ * x) = 0 := by
        intro u; by_contra h
        have := (red u (u⁻¹ * x) (hPne _ _ h)).2.1.1
        rw [mul_inv_cancel_left] at this
        exact hx this
      simp [this]
  -- change of variable b = u b'
  have cv : ∀ (u w : G) (φ : R → ℝ), ∑ b ∈ Φ (u * w * u⁻¹), φ b = ∑ b ∈ Φ w, φ (u • b) := by
    intro u w φ
    symm
    refine Finset.sum_bij (fun b _ => u • b) (fun b hb => (hΦ u w b).mpr hb) (fun a _ b _ h => MulAction.injective u h) ?_ (fun b _ => rfl)
    intro b hb
    refine ⟨u⁻¹ • b, ?_, smul_inv_smul u b⟩
    rw [← hΦ u w, smul_inv_smul]; exact hb
  have sum0 : ∑ u : G, ∑ w : G, P u w * C (∑ b ∈ Φ w, sd pos b (w⁻¹ • b)) + ∑ u : G, ∑ w : G, P u w * C (∑ b ∈ Φ (u * w * u⁻¹), sd pos b (z⁻¹ • b)) =
      ∑ u : G, ∑ w : G, P u w * C (∑ b ∈ Φ (u * w * u⁻¹), sd pos b ((u * w)⁻¹ • b)) + ∑ u : G, ∑ w : G, P u w * C (∑ b ∈ Φ w, sd pos b ((u⁻¹ * z)⁻¹ • b)) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
    by_cases h : P u w = 0
    · rw [h]; ring
    · rw [← mul_add, ← mul_add, ← C_add, ← C_add, cv, cv, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 2
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [hS z hz u w (hPne u w h) b hb]
      congr 2
      rw [← mul_smul]; congr 1; group
  rw [T1, T2, T3, T4] at sum0
  have fin : ∑ u : G, ∑ w : G, P u w * C (∑ b ∈ Φ (u * w * u⁻¹), rho z b) + ∑ u : G, ∑ w : G, P u w * C (∑ b ∈ Φ w, rho w b)
      - ∑ u : G, ∑ w : G, P u w * C (∑ b ∈ Φ (u * w * u⁻¹), rho (u * w) b) - ∑ u : G, ∑ w : G, P u w * C (∑ b ∈ Φ w, rho (u⁻¹ * z) b) = 0 := by
    have h2 : (2 : ℝ[X]) ≠ 0 := two_ne_zero
    refine mul_left_cancel₀ h2 ?_
    linear_combination sum0
  refine Eq.trans ?_ fin
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
  simp only [hP]
  split_ifs with h
  · unfold theta
    rw [card_conj hΦ u w]
    have e : ∀ a b d e' c : ℝ, C (a / c + b / c - d / c - e' / c) = (C a + C b - C d - C e') * C (1 / c) := by
      intro a b d e' c
      rw [← C_add, ← C_sub, ← C_sub, ← C_mul]; congr 1; ring
    rw [e]
    ring
  · ring

end FourT
end JALL

/-! ## Part 4 -/
namespace JALL

section Geo
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm M

/-- `ω` is the family of fundamental weights: `(α_k, ω_i) = 1/2` if `k = i`, else `0`. -/
def IsWeight (M : CoxeterMatrix B) (ω : B → (B →₀ ℝ)) : Prop :=
  ∀ i k : B, F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) (ω i) = if k = i then (1 / 2 : ℝ) else 0

include cs in
theorem exists_weight : ∃ ω : B → (B →₀ ℝ), IsWeight M ω := by
  choose ω hω using fun i => P2HITKAux.exists_dual cs i
  refine ⟨fun i => (1 / 2 : ℝ) • ω i, fun i k => ?_⟩
  rw [map_smul, hω i k]
  split_ifs <;> simp

variable {ω : B → (B →₀ ℝ)} (hω : IsWeight M ω)
include hω

omit [Finite W] in
theorem weight_coef (i : B) (β : B →₀ ℝ) : Bf β (ω i) = β i / 2 := by
  rw [P2HITKAux.expand_form, Finset.sum_eq_single i]
  · rw [hω i i, if_pos rfl]; ring
  · intro k _ hk
    rw [hω i k, if_neg hk, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

omit [Finite W] [Fintype B] in
theorem s_weight (i j : B) : σ (cs.simple j) (ω i) = if j = i then ω i - F16.simpleRoot i else ω i := by
  rw [F16.Glue.geometricRepresentation_simple_apply, hω i j]
  split_ifs with h
  · subst h; norm_num
  · simp

omit [Finite W] [Fintype B] in
theorem word_weight (i : B) : ∀ r : List B, i ∉ r → σ (cs.wordProd r) (ω i) = ω i := by
  intro r
  induction r with
  | nil => intro _; rw [cs.wordProd_nil, F16.Glue.geometricRepresentation_one_apply]
  | cons j r ih =>
    intro h
    rw [cs.wordProd_cons, F16.Glue.geometricRepresentation_mul_apply, ih (fun h' => h (by simp [h'])), s_weight cs hω, if_neg]
    rintro rfl; exact h (by simp)

omit [Finite W] in
/-- A positive root that `z⁻¹` makes negative, `z` a product of distinct simple reflections, is `(1 - z) ω_i`. -/
theorem descent_weight : ∀ (r : List B), r.Nodup → ∀ β ∈ F16.positiveRoots cs, σ (cs.wordProd r)⁻¹ β ∉ F16.positiveRoots cs →
    ∃ i ∈ r, β = ω i - σ (cs.wordProd r) (ω i) := by
  intro r
  induction r with
  | nil =>
    intro _ β hβ h
    rw [cs.wordProd_nil, inv_one, F16.Glue.geometricRepresentation_one_apply] at h
    exact absurd hβ h
  | cons j r ih =>
    intro hn β hβ h
    obtain ⟨hj, hr⟩ := List.nodup_cons.mp hn
    by_cases hbj : β = F16.simpleRoot j
    · refine ⟨j, by simp, ?_⟩
      rw [cs.wordProd_cons, F16.Glue.geometricRepresentation_mul_apply, word_weight cs hω j r hj, s_weight cs hω, if_pos rfl, hbj]
      abel
    · have h1 := P2SPERM.unitProof_P2SPERM B W M cs j β hβ hbj
      rw [cs.wordProd_cons, mul_inv_rev, cs.inv_simple, F16.Glue.geometricRepresentation_mul_apply] at h
      obtain ⟨i, hi, e⟩ := ih hr _ h1 h
      refine ⟨i, by simp [hi], ?_⟩
      have hji : j ≠ i := by rintro rfl; exact hj hi
      have e2 := congrArg (σ (cs.simple j)) e
      rw [← F16.Glue.geometricRepresentation_mul_apply, cs.simple_mul_simple_self, F16.Glue.geometricRepresentation_one_apply, map_sub,
        s_weight cs hω, if_neg hji, ← F16.Glue.geometricRepresentation_mul_apply, ← cs.wordProd_cons] at e2
      exact e2

omit [Finite W] [Fintype B] [DecidableEq B] hω in
/-- `x - w x` is a nonnegative combination of simple roots for dominant `x`. -/
theorem dom_sub (x : B →₀ ℝ) (hx : ∀ i, 0 ≤ Bf (F16.simpleRoot i) x) : ∀ (n : ℕ) (w : W), cs.length w = n → F16.IsNonneg (x - σ w x) := by
  intro n
  induction n with
  | zero =>
    intro w hw
    rw [cs.length_eq_zero_iff.mp hw, F16.Glue.geometricRepresentation_one_apply, sub_self]
    intro i; simp
  | succ n ih =>
    intro w hw
    have hne : w ≠ 1 := by rintro rfl; simp at hw
    obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hne
    have hl : cs.length (w * cs.simple i) = n := by
      have h1 : cs.length (w * cs.simple i) < cs.length w := hi
      rcases cs.length_mul_simple w i with h | h <;> omega
    have h2 := ih _ hl
    have h3 : F16.IsNonneg (σ (w * cs.simple i) (F16.simpleRoot i)) := by
      refine F16.Glue.nonneg_of_length_lt cs _ i ?_
      rw [cs.simple_mul_simple_cancel_right]; exact hi
    have e : σ w x = σ (w * cs.simple i) x - (2 * Bf (F16.simpleRoot i) x) • σ (w * cs.simple i) (F16.simpleRoot i) := by
      rw [← map_smul, ← map_sub, F16.Glue.geometricRepresentation_mul_apply, map_sub, map_smul, F16.Glue.geometricRepresentation_simple_apply,
        F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricForm_simpleRoot_self]
      congr 1
      module
    intro k
    rw [e]
    have h4 := h2 k
    have h5 := h3 k
    have h6 := hx i
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at h4 ⊢
    nlinarith [mul_nonneg h6 h5]

omit [Fintype B] [Finite W] in
theorem weight_dom (i k : B) : 0 ≤ Bf (F16.simpleRoot k) (ω i) := by
  rw [hω i k]; split_ifs <;> norm_num

omit [Finite W] in
/-- At most one descent in each orbit. -/
theorem descent_unique {r : List B} (hr : r.Nodup) (k : ℤ) {b b' : B →₀ ℝ} (hk : σ (cs.wordProd r ^ k) b = b')
    (h1 : b ∈ F16.positiveRoots cs) (h2 : σ (cs.wordProd r)⁻¹ b ∉ F16.positiveRoots cs)
    (h3 : b' ∈ F16.positiveRoots cs) (h4 : σ (cs.wordProd r)⁻¹ b' ∉ F16.positiveRoots cs) : b' = b := by
  obtain ⟨i, -, ei⟩ := descent_weight cs hω r hr b h1 h2
  obtain ⟨j, -, ej⟩ := descent_weight cs hω r hr b' h3 h4
  set z := cs.wordProd r with hz
  have comm : ∀ x, σ (z ^ k) (σ z x) = σ z (σ (z ^ k) x) := by
    intro x
    rw [← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply]
    congr 2; group
  have hf : σ z (ω j - σ (z ^ k) (ω i)) = ω j - σ (z ^ k) (ω i) := by
    have : ω j - σ z (ω j) = σ (z ^ k) (ω i) - σ z (σ (z ^ k) (ω i)) := by
      rw [← ej, ← hk, ei, map_sub, comm]
    rw [map_sub]
    linear_combination (norm := module) (-1 : ℝ) • this
  have hfk : σ (z ^ (-k)) (ω j - σ (z ^ k) (ω i)) = ω j - σ (z ^ k) (ω i) := by
    have : ∀ m : ℤ, σ (z ^ m) (ω j - σ (z ^ k) (ω i)) = ω j - σ (z ^ k) (ω i) := by
      intro m
      induction m using Int.induction_on with
      | zero => rw [zpow_zero, F16.Glue.geometricRepresentation_one_apply]
      | succ m ih => rw [zpow_add_one, F16.Glue.geometricRepresentation_mul_apply, hf, ih]
      | pred m ih =>
        rw [zpow_sub_one, F16.Glue.geometricRepresentation_mul_apply]
        conv_lhs => rw [← hf, F16.Glue.geometricRepresentation_inv_apply_apply]
        exact ih
    exact this _
  have p := dom_sub cs (ω i) (weight_dom hω i) _ (z ^ k) rfl
  have q := dom_sub cs (ω j) (weight_dom hω j) _ (z ^ (-k)) rfl
  have e : ω j - σ (z ^ (-k)) (ω j) = -(ω i - σ (z ^ k) (ω i)) := by
    rw [map_sub, zpow_neg, F16.Glue.geometricRepresentation_inv_apply_apply] at hfk
    rw [zpow_neg]
    linear_combination (norm := module) (-1 : ℝ) • hfk
  have e0 : σ (z ^ k) (ω i) = ω i := by
    ext a
    have h5 := p a
    have h6 := q a
    rw [e] at h6
    simp only [Finsupp.sub_apply, Finsupp.neg_apply] at h5 h6
    linarith
  rw [← hk, ei, map_sub, comm, e0]

omit hω [DecidableEq B] in
/-- A root orthogonal to the fixed space has a descent in its orbit. -/
theorem descent_exists (z : W) {b : B →₀ ℝ} (hb : b ∈ F16.roots cs) (hperp : ∀ x, σ z x = x → Bf b x = 0) :
    ∃ k : ℤ, σ (z ^ k) b ∈ F16.positiveRoots cs ∧ σ z⁻¹ (σ (z ^ k) b) ∉ F16.positiveRoots cs := by
  classical
  have hroot : ∀ k : ℤ, σ (z ^ k) b ∈ F16.roots cs := fun k => F16.Glue.geometricRepresentation_mem_roots cs _ hb
  by_contra hcon
  push Not at hcon
  -- all signs in the orbit are equal
  have hstep : ∀ k : ℤ, σ (z ^ k) b ∈ F16.positiveRoots cs → σ (z ^ (k - 1)) b ∈ F16.positiveRoots cs := by
    intro k h
    have := hcon k h
    rwa [← F16.Glue.geometricRepresentation_mul_apply, ← zpow_neg_one, ← zpow_add, show (-1 : ℤ) + k = k - 1 by ring] at this
  have hord : 0 < orderOf z := orderOf_pos z
  have hdown : ∀ (n : ℕ) (k : ℤ), σ (z ^ k) b ∈ F16.positiveRoots cs → σ (z ^ (k - n)) b ∈ F16.positiveRoots cs := by
    intro n
    induction n with
    | zero => intro k h; simpa using h
    | succ n ih =>
      intro k h
      have := hstep _ (ih k h)
      rwa [show k - (n : ℤ) - 1 = k - ((n + 1 : ℕ) : ℤ) by push_cast; ring] at this
  have hall : ∀ k m : ℤ, σ (z ^ k) b ∈ F16.positiveRoots cs → σ (z ^ m) b ∈ F16.positiveRoots cs := by
    intro k m h
    have h1 := hdown (((k - m) % (orderOf z : ℤ)).toNat) k h
    have h2 := Int.emod_nonneg (k - m) (b := (orderOf z : ℤ)) (by exact_mod_cast hord.ne')
    rw [Int.toNat_of_nonneg h2] at h1
    have : z ^ (k - (k - m) % (orderOf z : ℤ)) = z ^ m := by
      rw [zpow_sub, zpow_mod_orderOf, ← zpow_sub]; congr 1; ring
    rwa [this] at h1
  -- the orbit sum is fixed and orthogonal to the fixed space
  set s : B →₀ ℝ := ∑ i ∈ Finset.range (orderOf z), σ (z ^ i) b with hs
  have hfix : σ z s = s := by
    rw [hs, map_sum]
    have h1 : ∀ i ∈ Finset.range (orderOf z), σ z (σ (z ^ i) b) = σ (z ^ (i + 1)) b := by
      intro i _
      rw [← F16.Glue.geometricRepresentation_mul_apply, ← pow_succ']
    rw [Finset.sum_congr rfl h1]
    have h2 := Finset.sum_range_succ (fun i => σ (z ^ i) b) (orderOf z)
    have h3 := Finset.sum_range_succ' (fun i => σ (z ^ i) b) (orderOf z)
    rw [h2] at h3
    simp only [pow_orderOf_eq_one, pow_zero] at h3
    exact (add_right_cancel h3).symm
  have hfixk : ∀ i : ℕ, σ (z ^ i) s = s := by
    intro i
    induction i with
    | zero => rw [pow_zero, F16.Glue.geometricRepresentation_one_apply]
    | succ i ih => rw [pow_succ, F16.Glue.geometricRepresentation_mul_apply, hfix, ih]
  have hss : Bf s s = 0 := by
    have h0 : ∀ v, Bf s v = ∑ i ∈ Finset.range (orderOf z), Bf (σ (z ^ i) b) v := by
      intro v
      rw [hs, map_sum, LinearMap.sum_apply]
    rw [h0]
    refine Finset.sum_eq_zero fun i _ => ?_
    conv_lhs => rw [← hfixk i, F16.Glue.geometricForm_geometricRepresentation]
    exact hperp s hfix
  have hs0 : s = 0 := by
    by_contra hne
    exact (F16.Glue.geometricForm_pos cs s hne).ne' hss
  have hbz : σ (z ^ (0 : ℤ)) b = b := by rw [zpow_zero, F16.Glue.geometricRepresentation_one_apply]
  have hb0 : b ≠ 0 := F16.Glue.root_ne_zero cs hb
  have h0mem : 0 ∈ Finset.range (orderOf z) := Finset.mem_range.mpr hord
  -- a sum of vectors of one sign is zero only if each is zero
  rcases F73.RootApi.pos_or_neg_mem_positiveRoots cs hb with hp | hn
  · have hpos : ∀ i : ℕ, F16.IsNonneg (σ (z ^ i) b) := by
      intro i
      have := hall 0 (i : ℤ) (by rw [hbz]; exact hp)
      rw [zpow_natCast] at this
      exact this.2
    apply hb0
    ext a
    have h1 : ∑ i ∈ Finset.range (orderOf z), (σ (z ^ i) b) a = 0 := by
      have := congrArg (fun v : B →₀ ℝ => v a) hs0
      rw [hs] at this
      simpa [Finsupp.finsetSum_apply] using this
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hpos i a)).mp h1 0 h0mem
    simpa [F16.Glue.geometricRepresentation_one_apply] using h2
  · have hnotpos : b ∉ F16.positiveRoots cs := by
      intro hp
      apply hb0
      ext a
      have h1 := hp.2 a
      have h2 := hn.2 a
      rw [Finsupp.neg_apply] at h2
      simp only [Finsupp.zero_apply]; linarith
    have hneg : ∀ i : ℕ, F16.IsNonneg (-(σ (z ^ i) b)) := by
      intro i
      rcases F73.RootApi.pos_or_neg_mem_positiveRoots cs (hroot i) with h | h
      · exfalso
        have := hall _ 0 h
        rw [hbz] at this
        exact hnotpos this
      · rw [zpow_natCast] at h; exact h.2
    apply hb0
    ext a
    have h1 : ∑ i ∈ Finset.range (orderOf z), (-(σ (z ^ i) b)) a = 0 := by
      have := congrArg (fun v : B →₀ ℝ => v a) hs0
      rw [hs] at this
      simp only [Finsupp.neg_apply, Finset.sum_neg_distrib]
      simpa [Finsupp.finsetSum_apply] using this
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hneg i a)).mp h1 0 h0mem
    simpa [F16.Glue.geometricRepresentation_one_apply] using h2

end Geo
end JALL

/-! ## Part 5 -/
namespace JALL
open PRINTBR

section Sign
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm M
local notation "ℓ" => PRINTBR.reflLen cs

omit [Fintype B] [DecidableEq B] [Finite W] in
theorem mem_fixSp' (w : W) (x : B →₀ ℝ) : x ∈ fixSp cs w ↔ σ w x = x := P2PARABAux.mem_fixSp cs w x

omit [DecidableEq B] in
theorem carter_dim (w : W) : ℓ w + Module.finrank ℝ (fixSp cs w) = Fintype.card B := F9.carter_reflLength_add_finrank_ker cs w

omit [DecidableEq B] in
theorem refl_mul_le (x y : W) : ℓ (x * y) ≤ ℓ x + ℓ y := P2HITRAux.reflLen_mul_le cs x y

omit [Fintype B] [DecidableEq B] [Finite W] in
/-- The reflection of a root. -/
theorem rootRefl {b : B →₀ ℝ} (hb : b ∈ F16.roots cs) : ∃ t : W, cs.IsReflection t ∧ F16.IsRootReflection cs b t ∧
    ∀ y, σ t y = y - (2 * Bf b y) • b := by
  obtain ⟨w, i, rfl⟩ := hb
  exact ⟨w * cs.simple i * w⁻¹, ⟨w, i, rfl⟩, ⟨w, i, rfl, rfl⟩, fun y => F16.Glue.geometricRepresentation_conj_apply cs w i y⟩

omit [DecidableEq B] [Finite W] [Fintype B] in
theorem root_norm {b : B →₀ ℝ} (hb : b ∈ F16.roots cs) : Bf b b = 1 := by
  obtain ⟨w, i, rfl⟩ := hb
  exact F16.Glue.geometricForm_root_self cs w i

omit [DecidableEq B] in
/-- Fixed spaces of the two parts of a reduced product: the intersection and the sum. -/
theorem fix_split {a b : W} (h : ℓ a + ℓ b ≤ ℓ (a * b)) :
    fixSp cs (a * b) = fixSp cs a ⊓ fixSp cs b ∧ fixSp cs a ⊔ fixSp cs b = ⊤ := by
  have h1 := HXP2INTAux.fixSp_mul_eq_inf_of_reflLen_add_le cs a b h
  refine ⟨h1, ?_⟩
  have h2 := refl_mul_le cs a b
  have ca := carter_dim cs a
  have cb := carter_dim cs b
  have cab := carter_dim cs (a * b)
  have hd := Submodule.finrank_sup_add_finrank_inf_eq (fixSp cs a) (fixSp cs b)
  rw [← h1] at hd
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [Module.finrank_finsupp_self]
  omega

/-- **The sign lemma** for a product `z` of distinct simple reflections: `z = u t_b v` reduced, `b > 0`; then not both `u b < 0`
and `v⁻¹ b < 0`. -/
theorem sign_word {r : List B} (hr : r.Nodup) {u v t : W} {b : B →₀ ℝ} (hb : b ∈ F16.positiveRoots cs) (ht : cs.IsReflection t)
    (htb : ∀ y, σ t y = y - (2 * Bf b y) • b) (hz : cs.wordProd r = u * (t * v)) (hred : ℓ u + (1 + ℓ v) ≤ ℓ (u * (t * v)))
    (h1 : -(σ u b) ∈ F16.positiveRoots cs) (h2 : σ v⁻¹ b ∉ F16.positiveRoots cs) : False := by
  obtain ⟨ω, hω⟩ := exists_weight cs
  have ht1 : ℓ t ≤ 1 := F9.Carter.reflLength_le_length cs [t] (List.forall_mem_singleton.mpr ht) (by simp)
  have hx1 := refl_mul_le cs t v
  have hx2 := refl_mul_le cs u (t * v)
  have f1 := (fix_split cs (a := t) (b := v) (by omega)).1
  have f2 := (fix_split cs (a := u) (b := t * v) (by omega)).2
  have hbb := root_norm cs hb.1
  have htb' : σ t b = -b := by rw [htb, hbb]; module
  have htinv : t⁻¹ = t := ht.inv
  -- the descent at `-u b`
  have hdes : σ (cs.wordProd r)⁻¹ (-(σ u b)) = σ v⁻¹ b := by
    rw [hz, mul_inv_rev, mul_inv_rev, htinv, map_neg, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply,
      F16.Glue.geometricRepresentation_mul_apply, htb', map_neg, neg_neg]
  obtain ⟨i, -, hi⟩ := descent_weight cs hω r hr _ h1 (by rw [hdes]; exact h2)
  -- the vector `ζ`
  have hbtop : b ∈ fixSp cs u ⊔ fixSp cs (t * v) := by rw [f2]; exact Submodule.mem_top
  obtain ⟨f, hf, ζ, hζ, hsum⟩ := Submodule.mem_sup.mp hbtop
  have hf' := (mem_fixSp' cs u f).mp hf
  have hζ' := (mem_fixSp' cs _ ζ).mp hζ
  have hζt : σ t ζ = ζ := by
    rw [f1] at hζ
    exact (mem_fixSp' cs t ζ).mp hζ.1
  have hbζ : Bf b ζ = 0 := by
    rw [htb] at hζt
    have h3 := sub_eq_self.mp hζt
    rcases smul_eq_zero.mp h3 with h | h
    · linarith
    · exact absurd h (F16.Glue.root_ne_zero cs hb.1)
  set z := cs.wordProd r with hzd
  have hzζ : σ z ζ = σ u ζ := by rw [hz, F16.Glue.geometricRepresentation_mul_apply, hζ']
  have hub : σ u b = f + σ u ζ := by rw [← hsum, map_add, hf']
  -- `y = ζ - ω_i` has `y - z y = b`
  have hy : σ z (ζ - ω i) = (ζ - ω i) - b := by
    rw [map_sub, hzζ]
    have e1 : σ z (ω i) = ω i + σ u b := by
      linear_combination (norm := module) (1 : ℝ) • hi
    rw [e1, hub]
    conv_rhs => rw [← hsum]
    module
  have hnorm := F16.Glue.geometricForm_geometricRepresentation cs z (ζ - ω i) (ζ - ω i)
  rw [hy] at hnorm
  have hexp : ∀ y, Bf (y - b) (y - b) = Bf y y - 2 * Bf b y + 1 := by
    intro y
    have hsymm := F16.Glue.geometricForm_comm (M := M) y b
    simp only [map_sub, LinearMap.sub_apply]
    rw [hsymm, hbb]; ring
  have hlin : Bf b (ζ - ω i) = Bf b ζ - Bf b (ω i) := map_sub _ _ _
  rw [hexp, hlin, hbζ, weight_coef hω i b] at hnorm
  have := hb.2 i
  linarith

/-- The frame of `z ≤ c`: `z` is conjugate to a product of distinct simple reflections, and the conjugation keeps the signs of the
roots orthogonal to the fixed space of `z`. -/
theorem frameNC {l : List B} (hl : P2BJVP.IsStdWord l) {z : W} (hz : absOrd cs z (cs.wordProd l)) :
    ∃ (t : W) (r : List B), r.Nodup ∧ z = t * cs.wordProd r * t⁻¹ ∧
      ∀ β ∈ F16.roots cs, (∀ x, σ z x = x → Bf β x = 0) → (β ∈ F16.positiveRoots cs ↔ σ t⁻¹ β ∈ F16.positiveRoots cs) := by
  classical
  rcases isEmpty_or_nonempty B with hemp | hne
  · obtain ⟨w, hw⟩ := cs.wordProd_surjective z
    have hw0 : w = [] := by
      cases w with
      | nil => rfl
      | cons a _ => exact hemp.elim a
    subst hw0
    refine ⟨1, [], List.nodup_nil, by simpa using hw.symm, fun β _ _ => ?_⟩
    rw [inv_one, F16.Glue.geometricRepresentation_one_apply]
  have PR := (P2BJVH.unitProof_P2BJVH (P2HITC.unitProof_P2HITC P2HITK.unitProof_P2HITK.1)).1
  obtain ⟨D, l', ts, hD, hl', hlD, hts, hprod⟩ := PR B W M cs l hl z hz
  obtain ⟨g, J, hP⟩ := P2PARABAux.hparab cs z
  obtain ⟨p, -, hp⟩ := P2SIMPTRAux.hsimptr cs g J (ncPar cs z) hP D hD
  set t := p * g with ht
  have hch : ∀ β : B →₀ ℝ, ∃ j : B, β ∈ D → σ t (F16.simpleRoot j) = β := by
    intro β
    by_cases h : β ∈ D
    · obtain ⟨j, -, hj⟩ := (hp β).mp h
      exact ⟨j, fun _ => hj⟩
    · exact ⟨hne.some, fun h' => absurd h' h⟩
  choose j hj using hch
  refine ⟨t, l'.map j, ?_, ?_, ?_⟩
  · refine List.Nodup.map_on ?_ hl'
    intro x hx y hy hxy
    have hx' : x ∈ D := by rw [← hlD]; simpa using hx
    have hy' : y ∈ D := by rw [← hlD]; simpa using hy
    rw [← hj x hx', ← hj y hy', hxy]
  · rw [hprod]
    have hmem : ∀ x ∈ l', x ∈ D := fun x hx => by rw [← hlD]; simpa using hx
    clear hl' hlD hprod
    induction hts with
    | nil => simp
    | @cons β s l1 l2 hβ _ ih =>
      obtain ⟨w, i, hw, rfl⟩ := hβ
      rw [List.prod_cons, ih (fun x hx => hmem x (by simp [hx])), List.map_cons, cs.wordProd_cons]
      have : w * cs.simple i * w⁻¹ = t * cs.simple (j β) * t⁻¹ :=
        F16.Glue.conj_eq_of_root_eq cs (hw.trans (hj β (hmem β (by simp))).symm)
      rw [this]; group
  · have fwd : ∀ β ∈ F16.positiveRoots cs, (∀ x, σ z x = x → Bf β x = 0) → F16.IsNonneg (σ t⁻¹ β) := by
      intro β hβ hperp
      obtain ⟨s, hs1, hs2, hs3⟩ := rootRefl cs hβ.1
      have hin : β ∈ P2BJV.posRootsIn cs (ncPar cs z) := by
        refine ⟨hβ, s, ?_, hs2⟩
        intro x hx
        have hx' := (mem_fixSp' cs z x).mp hx
        rw [mem_fixSp', hs3, hperp x hx']; simp
      obtain ⟨co, hco, hsum⟩ := hD.2.2 β hin
      rw [hsum, map_sum]
      intro a
      rw [Finsupp.finsetSum_apply]
      refine Finset.sum_nonneg fun d hd => ?_
      rw [map_smul]
      have e : σ t⁻¹ d = F16.simpleRoot (j d) := by
        conv_lhs => rw [← hj d hd]
        rw [F16.Glue.geometricRepresentation_inv_apply_apply]
      rw [e, Finsupp.smul_apply, smul_eq_mul]
      refine mul_nonneg (hco d hd) ?_
      rw [F16.simpleRoot, Finsupp.single_apply]; split_ifs <;> norm_num
    intro β hβ hperp
    refine ⟨fun h => ⟨F16.Glue.geometricRepresentation_mem_roots cs _ hβ, fwd β h hperp⟩, fun h => ?_⟩
    rcases F73.RootApi.pos_or_neg_mem_positiveRoots cs hβ with h1 | h1
    · exact h1
    · exfalso
      have h2 := fwd (-β) h1 (fun x hx => by rw [map_neg, LinearMap.neg_apply, hperp x hx, neg_zero])
      refine F16.Glue.root_ne_zero cs h.1 ?_
      ext a
      have h3 := h.2 a
      have h4 := h2 a
      rw [map_neg, Finsupp.neg_apply] at h4
      simp only [Finsupp.zero_apply]; linarith

end Sign
end JALL

/-! ## Part 6 -/
namespace JALL
open PRINTBR

section Inst
variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm M
local notation "ℓ" => PRINTBR.reflLen cs

/-- The roots as a type; the group acts on it by the geometric representation. -/
abbrev Rt (cs : CoxeterSystem M W) : Type := {b : B →₀ ℝ // b ∈ F16.roots cs}

theorem roots_fin [Finite W] : (F16.roots cs).Finite := by
  have : Finite B := F16.Glue.finite_index cs
  refine (Set.finite_range fun p : W × B => σ p.1 (F16.simpleRoot p.2)).subset ?_
  rintro b ⟨w, i, rfl⟩
  exact ⟨(w, i), rfl⟩

noncomputable instance [Finite W] : Fintype (Rt cs) := (roots_fin cs).fintype
noncomputable instance : DecidableEq (Rt cs) := Classical.decEq _
noncomputable instance rtAct : MulAction W (Rt cs) where
  smul w b := ⟨σ w b.1, F16.Glue.geometricRepresentation_mem_roots cs w b.2⟩
  one_smul b := Subtype.ext (F16.Glue.geometricRepresentation_one_apply cs b.1)
  mul_smul g h b := Subtype.ext (F16.Glue.geometricRepresentation_mul_apply cs g h b.1)

theorem smul_val (w : W) (b : Rt cs) : (w • b).1 = σ w b.1 := rfl

/-- The sign of a root. -/
def ps (b : Rt cs) : Prop := b.1 ∈ F16.positiveRoots cs

open Classical in
/-- `Φ_z`: the roots orthogonal to the fixed space of `z`. -/
noncomputable def Ph [Finite W] (z : W) : Finset (Rt cs) :=
  Finset.univ.filter fun b => ∀ x, σ z x = x → Bf b.1 x = 0

variable [Finite W]

theorem mem_Ph {z : W} {b : Rt cs} : b ∈ Ph cs z ↔ ∀ x, σ z x = x → Bf b.1 x = 0 := by
  classical
  simp [Ph]

theorem form_inv' (g : W) (u v : B →₀ ℝ) : Bf (σ g u) v = Bf u (σ g⁻¹ v) := by
  rw [← F16.Glue.geometricForm_geometricRepresentation cs g u (σ g⁻¹ v), F16.Glue.geometricRepresentation_apply_inv_apply]

theorem Ph_conj (g w : W) (b : Rt cs) : g • b ∈ Ph cs (g * w * g⁻¹) ↔ b ∈ Ph cs w := by
  rw [mem_Ph, mem_Ph]
  constructor
  · intro h x hx
    have := h (σ g x) (by
      rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply, hx])
    rwa [smul_val, F16.Glue.geometricForm_geometricRepresentation] at this
  · intro h x hx
    rw [smul_val, form_inv']
    refine h _ ?_
    have := congrArg (σ g⁻¹) hx
    rwa [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply] at this

/-- `NC(c)`: the elements below `c` in the absolute order. -/
def NCs (c : W) : Set W := {z | absOrd cs z c}

variable [Fintype B]

theorem isLen : IsLen (reflLen cs) where
  one := by
    have := F9.Carter.reflLength_le_length cs [] (by simp) (rfl : ([] : List W).prod = 1)
    exact Nat.le_zero.mp this
  eq_one g hg := by
    obtain ⟨l, h1, _, h3⟩ := F9.Carter.exists_list_reflLength cs g
    have h4 : l.length = 0 := h1.trans hg
    rw [List.length_eq_zero_iff.mp h4] at h3
    simpa using h3.symm
  mul_le := refl_mul_le cs

omit [Fintype B] [Finite W] in
theorem lenCls : Cls (reflLen cs) := fun g h => HXPRINTBR.reflLen_conj cs g h

theorem down (c : W) : Down (reflLen cs) (NCs cs c) := by
  intro z hz u hu
  have hz' : ℓ z + ℓ (z⁻¹ * c) = ℓ c := hz
  have a1 := refl_mul_le cs (u⁻¹ * z) (z⁻¹ * c)
  have a2 := refl_mul_le cs u (u⁻¹ * c)
  have e1 : (u⁻¹ * z) * (z⁻¹ * c) = u⁻¹ * c := by group
  have e2 : (u⁻¹ * z)⁻¹ * c = (z⁻¹ * u * z⁻¹⁻¹) * (z⁻¹ * c) := by group
  have a3 := refl_mul_le cs (z⁻¹ * u * z⁻¹⁻¹) (z⁻¹ * c)
  have a4 := refl_mul_le cs (u⁻¹ * z) ((u⁻¹ * z)⁻¹ * c)
  have h1 : ℓ (z⁻¹ * u * z⁻¹⁻¹) = ℓ u := lenCls cs _ _
  rw [e1] at a1
  rw [← e2, h1] at a3
  rw [mul_inv_cancel_left] at a2 a4
  constructor
  · show ℓ u + ℓ (u⁻¹ * c) = ℓ c
    omega
  · show ℓ (u⁻¹ * z) + ℓ ((u⁻¹ * z)⁻¹ * c) = ℓ c
    omega

theorem Ph_sub {u z : W} (h : ℓ u + ℓ (u⁻¹ * z) = ℓ z) : Ph cs u ⊆ Ph cs z ∧ Ph cs (u⁻¹ * z) ⊆ Ph cs z := by
  have h1 := HXP2INTAux.fixSp_eq_inf_of_absOrd cs h
  have key : ∀ w, fixSp cs z ≤ fixSp cs w → Ph cs w ⊆ Ph cs z := by
    intro w hw b hb
    rw [mem_Ph] at hb ⊢
    intro x hx
    exact hb x ((mem_fixSp' cs w x).mp (hw ((mem_fixSp' cs z x).mpr hx)))
  exact ⟨key _ (by rw [h1]; exact inf_le_left), key _ (by rw [h1]; exact inf_le_right)⟩

variable [DecidableEq B] {l : List B} (hl : P2BJVP.IsStdWord l)
include hl

theorem uniq_desc {z : W} (hz : z ∈ NCs cs (cs.wordProd l)) (b : Rt cs) (hb : b ∈ Ph cs z) :
    ∃! b', b' ∈ orb z b ∧ ps cs b' ∧ ¬ ps cs (z⁻¹ • b') := by
  obtain ⟨ω, hω⟩ := exists_weight cs
  obtain ⟨t, r, hr, hzt, hsg⟩ := frameNC cs hl hz
  have hinv : ∀ (g : W) (b : Rt cs), b ∈ Ph cs z → g ∈ Subgroup.zpowers z → g • b ∈ Ph cs z := by
    rintro g b hb ⟨k, rfl⟩
    have := (Ph_conj cs (z ^ k) z b).mpr hb
    rwa [show z ^ k * z * (z ^ k)⁻¹ = z by group] at this
  obtain ⟨k, hk1, hk2⟩ := descent_exists cs z b.2 ((mem_Ph cs).mp hb)
  refine ⟨z ^ k • b, ⟨mem_orb.mpr ⟨k, rfl⟩, hk1, hk2⟩, ?_⟩
  rintro y ⟨hy, hy1, hy2⟩
  have hx : z ^ k • b ∈ orb z b := mem_orb.mpr ⟨k, rfl⟩
  have hxP := hinv (z ^ k) b hb ⟨k, rfl⟩
  have hyx : y ∈ orb z (z ^ k • b) := by rw [orb_eq hx]; exact hy
  obtain ⟨m, hm⟩ := mem_orb.mp hyx
  have hyP : y ∈ Ph cs z := by rw [← hm]; exact hinv _ _ hxP ⟨m, rfl⟩
  have hmin : z⁻¹ ∈ Subgroup.zpowers z := inv_mem (Subgroup.mem_zpowers z)
  -- transport to the word
  have tr : ∀ x : Rt cs, x ∈ Ph cs z → (ps cs x ↔ σ t⁻¹ x.1 ∈ F16.positiveRoots cs) := fun x hx => hsg x.1 x.2 ((mem_Ph cs).mp hx)
  have mv : ∀ x : Rt cs, σ t⁻¹ (z⁻¹ • x).1 = σ (cs.wordProd r)⁻¹ (σ t⁻¹ x.1) := by
    intro x
    rw [smul_val, ← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply]
    congr 2; rw [hzt]; group
  have hfin := descent_unique cs hω hr m (b := σ t⁻¹ (z ^ k • b).1) (b' := σ t⁻¹ y.1) (by
      rw [← hm, smul_val cs (z ^ m), ← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply]
      congr 2; rw [hzt, conj_zpow]; group)
    ((tr _ hxP).mp hk1) (by rw [← mv, ← tr _ (hinv _ _ hxP hmin)]; exact hk2)
    ((tr _ hyP).mp hy1) (by rw [← mv, ← tr _ (hinv _ _ hyP hmin)]; exact hy2)
  exact Subtype.ext (F16.Glue.geometricRepresentation_apply_injective cs t⁻¹ hfin)

omit hl [Finite W] [Fintype B] [DecidableEq B] in
theorem neg_iff {b : B →₀ ℝ} (hb : b ∈ F16.roots cs) : b ∉ F16.positiveRoots cs ↔ -b ∈ F16.positiveRoots cs := by
  constructor
  · intro h
    exact (F73.RootApi.pos_or_neg_mem_positiveRoots cs hb).resolve_left h
  · intro h h'
    refine F16.Glue.root_ne_zero cs hb ?_
    ext a
    have h1 := h.2 a
    have h2 := h'.2 a
    rw [Finsupp.neg_apply] at h1
    simp only [Finsupp.zero_apply]; linarith

/-- **The sign lemma** for every `z ≤ c`. -/
theorem sign_NC {z : W} (hz : z ∈ NCs cs (cs.wordProd l)) {u v s : W} {b : B →₀ ℝ} (hb : b ∈ F16.roots cs) (hs : cs.IsReflection s)
    (hsb : ∀ y, σ s y = y - (2 * Bf b y) • b) (he : z = u * (s * v)) (hred : ℓ u + (1 + ℓ v) ≤ ℓ (u * (s * v))) :
    (σ u b ∈ F16.positiveRoots cs ↔ b ∈ F16.positiveRoots cs) ∨ (σ v⁻¹ b ∈ F16.positiveRoots cs ↔ b ∈ F16.positiveRoots cs) := by
  obtain ⟨t, r, hr, hzt, hsg⟩ := frameNC cs hl hz
  -- fixed spaces
  have ht1 : ℓ s ≤ 1 := F9.Carter.reflLength_le_length cs [s] (List.forall_mem_singleton.mpr hs) (by simp)
  have hx1 := refl_mul_le cs s v
  have hx2 := refl_mul_le cs u (s * v)
  have f1 := (fix_split cs (a := s) (b := v) (by omega)).1
  have f2 := (fix_split cs (a := u) (b := s * v) (by omega)).1
  have fz : ∀ x, σ z x = x → σ u x = x ∧ σ s x = x ∧ σ v x = x := by
    intro x hx
    have h1 : x ∈ fixSp cs (u * (s * v)) := (mem_fixSp' cs _ x).mpr (by rw [← he]; exact hx)
    rw [f2, f1] at h1
    exact ⟨(mem_fixSp' cs _ x).mp h1.1, (mem_fixSp' cs _ x).mp h1.2.1, (mem_fixSp' cs _ x).mp h1.2.2⟩
  have pb : ∀ x, σ z x = x → Bf b x = 0 := by
    intro x hx
    have h1 := (fz x hx).2.1
    rw [hsb] at h1
    rcases smul_eq_zero.mp (sub_eq_self.mp h1) with h | h
    · linarith
    · exact absurd h (F16.Glue.root_ne_zero cs hb)
  have inv_fix : ∀ (g : W) x, σ g x = x → σ g⁻¹ x = x := by
    intro g x h
    conv_lhs => rw [← h]
    exact F16.Glue.geometricRepresentation_inv_apply_apply cs g x
  have pub : ∀ x, σ z x = x → Bf (σ u b) x = 0 := by
    intro x hx
    rw [form_inv', inv_fix u x (fz x hx).1]; exact pb x hx
  have pvb : ∀ x, σ z x = x → Bf (σ v⁻¹ b) x = 0 := by
    intro x hx
    rw [form_inv', inv_inv, (fz x hx).2.2]; exact pb x hx
  have hub := F16.Glue.geometricRepresentation_mem_roots cs u hb
  have hvb := F16.Glue.geometricRepresentation_mem_roots cs v⁻¹ hb
  -- the contradiction for one sign
  have main : ∀ b : B →₀ ℝ, b ∈ F16.positiveRoots cs → (∀ y, σ s y = y - (2 * Bf b y) • b) → (∀ x, σ z x = x → Bf b x = 0) →
      (∀ x, σ z x = x → Bf (σ u b) x = 0) → (∀ x, σ z x = x → Bf (σ v⁻¹ b) x = 0) →
      σ u b ∉ F16.positiveRoots cs → σ v⁻¹ b ∉ F16.positiveRoots cs → False := by
    intro b hb hsb pb pub pvb h1 h2
    have hub := F16.Glue.geometricRepresentation_mem_roots cs u hb.1
    have hvb := F16.Glue.geometricRepresentation_mem_roots cs v⁻¹ hb.1
    have cj : ∀ g : W, ℓ (t⁻¹ * g * t⁻¹⁻¹) = ℓ g := fun g => lenCls cs _ _
    have mv : ∀ (g : W) (x : B →₀ ℝ), σ (t⁻¹ * g * t⁻¹⁻¹) (σ t⁻¹ x) = σ t⁻¹ (σ g x) := by
      intro g x
      rw [← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply]
      congr 2; group
    have ez : cs.wordProd r = (t⁻¹ * u * t⁻¹⁻¹) * ((t⁻¹ * s * t⁻¹⁻¹) * (t⁻¹ * v * t⁻¹⁻¹)) := by
      have : cs.wordProd r = t⁻¹ * z * t⁻¹⁻¹ := by rw [hzt]; group
      rw [this, he]; group
    have ez2 : (t⁻¹ * u * t⁻¹⁻¹) * ((t⁻¹ * s * t⁻¹⁻¹) * (t⁻¹ * v * t⁻¹⁻¹)) = t⁻¹ * (u * (s * v)) * t⁻¹⁻¹ := by group
    refine sign_word cs hr (b := σ t⁻¹ b) (u := t⁻¹ * u * t⁻¹⁻¹) (v := t⁻¹ * v * t⁻¹⁻¹) (t := t⁻¹ * s * t⁻¹⁻¹)
      ((hsg b hb.1 pb).mp hb) (hs.conj t⁻¹) (fun y => ?_) ez ?_ ?_ ?_
    · have h3 := mv s (σ t y)
      rw [F16.Glue.geometricRepresentation_inv_apply_apply, hsb, map_sub, map_smul, F16.Glue.geometricRepresentation_inv_apply_apply] at h3
      rw [h3, form_inv', inv_inv]
    · rw [ez2, cj, cj, cj]; exact hred
    · rw [mv, ← neg_iff cs (F16.Glue.geometricRepresentation_mem_roots cs t⁻¹ hub), ← hsg _ hub pub]; exact h1
    · rw [show (t⁻¹ * v * t⁻¹⁻¹)⁻¹ = t⁻¹ * v⁻¹ * t⁻¹⁻¹ by group, mv, ← hsg _ hvb pvb]; exact h2
  by_cases hp : b ∈ F16.positiveRoots cs
  · by_contra hcon
    push Not at hcon
    refine main b hp hsb pb pub pvb ?_ ?_
    · rcases hcon.1 with h | h
      · exact fun _ => h.2 hp
      · exact h.1
    · rcases hcon.2 with h | h
      · exact fun _ => h.2 hp
      · exact h.1
  · by_contra hcon
    push Not at hcon
    have hp' := (neg_iff cs hb).mp hp
    have h1 : σ u b ∈ F16.positiveRoots cs := by
      rcases hcon.1 with h | h
      · exact h.1
      · exact absurd h.2 hp
    have h2 : σ v⁻¹ b ∈ F16.positiveRoots cs := by
      rcases hcon.2 with h | h
      · exact h.1
      · exact absurd h.2 hp
    refine main (-b) hp' (fun y => ?_) ?_ ?_ ?_ ?_ ?_
    · rw [hsb, map_neg, LinearMap.neg_apply]; module
    · intro x hx; rw [map_neg, LinearMap.neg_apply, pb x hx, neg_zero]
    · intro x hx; rw [map_neg, map_neg, LinearMap.neg_apply, pub x hx, neg_zero]
    · intro x hx; rw [map_neg, map_neg, LinearMap.neg_apply, pvb x hx, neg_zero]
    · rw [map_neg, neg_iff cs ((F16.Glue.neg_mem_roots_iff cs _).mpr hub), neg_neg]; exact h1
    · rw [map_neg, neg_iff cs ((F16.Glue.neg_mem_roots_iff cs _).mpr hvb), neg_neg]; exact h2

/-- The four-sign identity. -/
theorem four_sign {z : W} (hz : z ∈ NCs cs (cs.wordProd l)) {u w : W} (hred : ℓ u + ℓ w + ℓ (w⁻¹ * (u⁻¹ * z)) = ℓ z)
    (b : Rt cs) (hb : b ∈ Ph cs w) :
    sd (ps cs) b (w⁻¹ • b) + sd (ps cs) (u • b) (z⁻¹ • u • b) = sd (ps cs) (u • b) (w⁻¹ • b) + sd (ps cs) b ((u⁻¹ * z)⁻¹ • b) := by
  classical
  have hlen := isLen cs
  obtain ⟨s, hs1, hs2, hs3⟩ := rootRefl cs b.2
  have hbb := root_norm cs b.2
  -- `s ≤ w`
  have hsw : ℓ (s * w) + 1 = ℓ w := by
    obtain ⟨g, i, hg, hsg⟩ := hs2
    have h1 : cs.simple i ∈ ncPar cs (g⁻¹ * w * g⁻¹⁻¹) := by
      intro x hx
      have hx' := (mem_fixSp' cs _ x).mp hx
      rw [mem_fixSp']
      have h2 : σ w (σ g x) = σ g x := by
        have := congrArg (σ g) hx'
        rw [← F16.Glue.geometricRepresentation_mul_apply] at this
        rw [← F16.Glue.geometricRepresentation_mul_apply]
        rwa [show g * (g⁻¹ * w * g⁻¹⁻¹) = w * g by group] at this
      have h3 := (mem_Ph cs).mp hb _ h2
      rw [← hg, F16.Glue.geometricForm_geometricRepresentation] at h3
      rw [F16.Glue.geometricRepresentation_simple_apply, h3]; simp
    have h2 := P2REFLP.unitProof_P2REFLP B W M cs _ i h1
    unfold absOrd at h2
    rw [P2HITRAux.reflLen_simple, cs.inv_simple, show cs.simple i * (g⁻¹ * w * g⁻¹⁻¹) = g⁻¹ * (s * w) * g⁻¹⁻¹ by rw [hsg]; group,
      lenCls cs, lenCls cs] at h2
    omega
  have hss : s * s = 1 := hs1.mul_self
  set w' := s * w with hw'
  have hww : w = s * w' := by rw [hw', ← mul_assoc, hss, one_mul]
  set v := w⁻¹ * (u⁻¹ * z) with hv
  have hzz : z = u * (s * (w' * v)) := by rw [hv, ← mul_assoc s, ← hww]; group
  -- lengths
  have b1 := refl_mul_le cs u w
  have b2 := refl_mul_le cs (u * w) v
  have b3 := refl_mul_le cs w' v
  have b4 := refl_mul_le cs u (w * v)
  have b5 := refl_mul_le cs s (w' * v)
  have e1 : u * w * v = z := by rw [hv]; group
  have ht1 : ℓ s ≤ 1 := F9.Carter.reflLength_le_length cs [s] (List.forall_mem_singleton.mpr hs1) (by simp)
  rw [e1] at b2
  rw [← mul_assoc s, ← hww] at b5
  have e2 : u * (w * v) = z := by rw [hv]; group
  rw [e2] at b4
  -- the sign lemma at `u w` and at `z`
  have hxNC : u * w ∈ NCs cs (cs.wordProd l) := by
    refine (down cs _ z hz (u * w) ?_).1
    have : (u * w)⁻¹ * z = v := by rw [hv]; group
    rw [this]; omega
  have S1 := sign_NC cs hl hxNC (u := u) (v := w') (s := s) b.2 hs1 hs3 (by rw [← hww]) (by rw [← hww]; omega)
  have S2 := sign_NC cs hl hz (u := u) (v := w' * v) (s := s) b.2 hs1 hs3 hzz (by rw [← hzz]; omega)
  have hsb : σ s b.1 = -b.1 := by rw [hs3, hbb]; module
  have m1 : σ w'⁻¹ b.1 = -(w⁻¹ • b).1 := by
    rw [hw', mul_inv_rev, hs1.inv, F16.Glue.geometricRepresentation_mul_apply, hsb, map_neg, smul_val]
  have m2 : σ (w' * v)⁻¹ b.1 = -((u⁻¹ * z)⁻¹ • b).1 := by
    have : (w' * v)⁻¹ = (u⁻¹ * z)⁻¹ * s := by
      rw [hv, hw']; simp only [mul_inv_rev, hs1.inv]; group
    rw [this, F16.Glue.geometricRepresentation_mul_apply, hsb, map_neg, smul_val]
  have m3 : z⁻¹ • u • b = (u⁻¹ * z)⁻¹ • b := by rw [← mul_smul]; congr 1; group
  rw [m1, ← neg_iff cs (w⁻¹ • b).2] at S1
  rw [m2, ← neg_iff cs ((u⁻¹ * z)⁻¹ • b).2] at S2
  rw [m3]
  have S1' : (ps cs (u • b) ↔ ps cs b) ∨ (¬ ps cs (w⁻¹ • b) ↔ ps cs b) := S1
  have S2' : (ps cs (u • b) ↔ ps cs b) ∨ (¬ ps cs ((u⁻¹ * z)⁻¹ • b) ↔ ps cs b) := S2
  unfold sd
  revert S1' S2'
  generalize ps cs b = A1
  generalize ps cs (u • b) = A2
  generalize ps cs (w⁻¹ • b) = A3
  generalize ps cs ((u⁻¹ * z)⁻¹ • b) = A4
  intro S1' S2'
  by_cases a1 : A1 <;> by_cases a2 : A2 <;> by_cases a3 : A3 <;> by_cases a4 : A4 <;> simp [a1, a2, a3, a4] at S1' S2' ⊢

/-- The four-term identity for `NC(c)`. -/
theorem four_NC [Fintype W] [DecidableEq W] : Four (reflLen cs) (theta (Ph cs)) (NCs cs (cs.wordProd l)) :=
  four_theta (pos := ps cs) (isLen cs) (lenCls cs) (down cs _) (Ph_conj cs) (fun z _ u hu => (Ph_sub cs hu).1)
    (fun _ hz b hb => uniq_desc cs hl hz b hb) (fun _ hz _ _ hr b hb => four_sign cs hl hz hr b hb)

end Inst
end JALL

/-! ## Part 7 -/
namespace JALL
open PRINTBR Polynomial

section Loc
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm M
local notation "ℓ" => PRINTBR.reflLen cs

omit [Fintype B] [DecidableEq B] in
theorem exists_col : Nonempty (F16.Bicolouring cs) := by
  obtain ⟨c, hc⟩ := F16.Glue.exists_bipartition cs
  refine ⟨⟨c, fun i j h => ?_⟩⟩
  by_cases hij : i = j
  · subst hij; exact Commute.refl _
  · have h1 := cs.simple_mul_simple_pow i j
    rw [hc i j hij h, pow_two] at h1
    have h2 := eq_inv_of_mul_eq_one_left h1
    rw [mul_inv_rev, cs.inv_simple, cs.inv_simple] at h2
    exact h2

open private distinct_words_conjugate from Library.Steps.P2l7w in
/-- All Coxeter elements are conjugate. -/
theorem cox_conj {l m : List B} (hl : P2BJVP.IsStdWord l) (hm : P2BJVP.IsStdWord m) : IsConj (cs.wordProd l) (cs.wordProd m) :=
  distinct_words_conjugate cs (J := Set.univ) hl.1 hm.1 (fun i => by simp [hl.2 i]) (fun i => by simp [hm.2 i])

theorem orderOf_isConj {G : Type*} [Group G] {a b : G} (h : IsConj a b) : orderOf a = orderOf b := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  rw [← hg]
  exact ((MulAut.conj g).orderOf_eq a).symm

/-- `|Φ| = n h` for every Coxeter element of an irreducible finite Coxeter group. -/
theorem card_roots (hirr : F16.IsIrreducible M) {l : List B} (hl : P2BJVP.IsStdWord l) :
    (F16.roots cs).ncard = Fintype.card B * orderOf (cs.wordProd l) := by
  obtain ⟨χ⟩ := exists_col cs
  obtain ⟨m, hm, he⟩ := P2BJVPAux.coxC_std χ
  have h1 := F26.coxnum cs ((F26.Glue.isIrreducible_iff_F16 M).mpr hirr) ⟨χ.colour, χ.comm⟩
  have h2 : orderOf (cs.wordProd l) = orderOf (cs.wordProd m) := orderOf_isConj (cox_conj cs hl hm)
  rw [h2, ← he]
  exact h1

theorem fix_cox {l : List B} (hl : P2BJVP.IsStdWord l) (x : B →₀ ℝ) (hx : σ (cs.wordProd l) x = x) : x = 0 := by
  have h := P2SRCHR.fixc0_proof B W M cs l hl
  have : x ∈ fixSp cs (cs.wordProd l) := (mem_fixSp' cs _ x).mpr hx
  rw [h] at this
  exact (Submodule.mem_bot ℝ).mp this

omit [Finite W] [Fintype B] [DecidableEq B] in
theorem one_NC (c : W) : c ∈ NCs cs c := by
  show ℓ c + ℓ (c⁻¹ * c) = ℓ c
  rw [inv_mul_cancel]
  have := F9.Carter.reflLength_le_length cs [] (by simp) (rfl : ([] : List W).prod = 1)
  have h : ℓ (1 : W) = 0 := Nat.le_zero.mp this
  omega

theorem rho_irr (hirr : F16.IsIrreducible M) {l : List B} (hl : P2BJVP.IsStdWord l) (b : Rt cs) :
    rho (cs.wordProd l) b = 1 / (orderOf (cs.wordProd l) : ℝ) := by
  classical
  set c := cs.wordProd l with hc
  have hall : ∀ b, b ∈ Ph cs c := fun b => (mem_Ph cs).mpr fun x hx => by rw [fix_cox cs hl x hx, map_zero]
  have h1 := avg_desc (pos := ps cs) (z := c) (Φ := Finset.univ) (fun b _ => uniq_desc cs hl (one_NC cs c) b (hall b)) (fun _ => 1) (fun _ => rfl)
    (fun b hb => absurd (Finset.mem_univ b) hb)
  simp only [mul_one, ← map_sum] at h1
  have h2 := C_injective h1
  obtain ⟨ω, hω⟩ := exists_weight cs
  -- at most `n` descents
  have h3 : ∑ b : Rt cs, desc (ps cs) c b ≤ (Fintype.card B : ℝ) := by
    have e : ∑ b : Rt cs, desc (ps cs) c b = ((Finset.univ.filter fun b : Rt cs => ps cs b ∧ ¬ ps cs (c⁻¹ • b)).card : ℝ) := by
      rw [Finset.card_filter]; push_cast
      exact Finset.sum_congr rfl fun b _ => by simp only [desc]
    rw [e]
    have hex : ∀ b : {b : Rt cs // ps cs b ∧ ¬ ps cs (c⁻¹ • b)}, ∃ i, b.1.1 = ω i - σ c (ω i) := by
      rintro ⟨b, hb1, hb2⟩
      obtain ⟨i, -, hi⟩ := descent_weight cs hω l hl.1 b.1 hb1 hb2
      exact ⟨i, hi⟩
    choose f hf using hex
    have hinj : Function.Injective f := by
      intro x y hxy
      refine Subtype.ext (Subtype.ext ?_)
      rw [hf x, hf y, hxy]
    have := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_subtype] at this
    exact_mod_cast this
  rw [h2] at h3
  have hpos : (0 : ℝ) < orderOf c := by exact_mod_cast orderOf_pos c
  have hge : ∀ b : Rt cs, 1 / (orderOf c : ℝ) ≤ rho c b := by
    intro b
    unfold rho
    refine one_div_le_one_div_of_le (by exact_mod_cast orb_pos c b) (by exact_mod_cast orb_le c b)
  have hcard : (Fintype.card (Rt cs) : ℝ) = Fintype.card B * orderOf c := by
    have h4 := card_roots cs hirr hl
    have h5 : (F16.roots cs).ncard = Fintype.card (Rt cs) := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    rw [← h5, h4]; push_cast; rfl
  have h6 : ∑ b : Rt cs, (rho c b - 1 / (orderOf c : ℝ)) ≤ 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    have : (Fintype.card B : ℝ) * orderOf c * (1 / orderOf c) = Fintype.card B := by field_simp
    rw [this]; linarith
  have h7 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sub_nonneg.mpr (hge b))).mp
    (le_antisymm h6 (Finset.sum_nonneg fun b _ => sub_nonneg.mpr (hge b))) b (Finset.mem_univ b)
  linarith

omit [DecidableEq B] in
theorem Ph_nonempty {u : W} (hu : u ≠ 1) : (Ph cs u).Nonempty := by
  obtain ⟨L, h1, h2, h3⟩ := F9.Carter.exists_list_reflLength cs u
  cases L with
  | nil => exact absurd (by simpa using h3.symm) hu
  | cons t L =>
    obtain ⟨⟨w, i, hw⟩, hL⟩ := List.forall_mem_cons.mp h2
    have a1 : ℓ t ≤ 1 := F9.Carter.reflLength_le_length cs [t] (List.forall_mem_singleton.mpr ⟨w, i, hw⟩) (by simp)
    have a2 : ℓ L.prod ≤ L.length := F9.Carter.reflLength_le_length cs L hL rfl
    rw [List.prod_cons] at h3
    rw [List.length_cons] at h1
    have h1' : L.length + 1 = ℓ u := h1
    have hfix := (fix_split cs (a := t) (b := L.prod) (by rw [h3]; omega)).1
    refine ⟨⟨σ w (F16.simpleRoot i), w, i, rfl⟩, (mem_Ph cs).mpr fun x hx => ?_⟩
    have hx' : x ∈ fixSp cs (t * L.prod) := by rw [h3]; exact (mem_fixSp' cs u x).mpr hx
    rw [hfix] at hx'
    have h4 := (mem_fixSp' cs t x).mp hx'.1
    rw [hw, F16.Glue.geometricRepresentation_conj_apply] at h4
    rcases smul_eq_zero.mp (sub_eq_self.mp h4) with h | h
    · show Bf (σ w (F16.simpleRoot i)) x = 0
      linarith
    · exact absurd h (F16.Glue.root_ne_zero cs ⟨w, i, rfl⟩)

theorem theta_irr (hirr : F16.IsIrreducible M) {l : List B} (hl : P2BJVP.IsStdWord l) {u : W} (hu : u ≠ 1) :
    theta (Ph cs) u (cs.wordProd l) = 1 / (orderOf (cs.wordProd l) : ℝ) := by
  unfold theta
  rw [Finset.sum_congr rfl fun b _ => rho_irr cs hirr hl b, Finset.sum_const, nsmul_eq_mul]
  have : ((Ph cs u).card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr (Ph_nonempty cs hu)).ne'
  field_simp

variable [Fintype W] [DecidableEq W]

/-- The function `α`. -/
noncomputable def alphaF (chi : W → ℝ) (a : ℝ) (w : W) : ℝ :=
  (Af (reflLen cs) (theta (Ph cs)) (logF (reflLen cs) chi) w).eval a

/-- The function `ω`. -/
noncomputable def omegaF (chi : W → ℝ) (a : ℝ) (w : W) : ℝ :=
  (Exp (reflLen cs) (fun v => (Kf (reflLen cs) (theta (Ph cs)) (logF (reflLen cs) chi) v).eval a) w).eval 1

/-- **The local form of (J)**: at each Coxeter element of an irreducible finite Coxeter group. -/
theorem local_J (hirr : F16.IsIrreducible M) {l : List B} (hl : P2BJVP.IsStdWord l) (chi : W → ℝ) (h1 : chi 1 = 1) (hcl : Cls chi)
    (a s : ℝ) :
    rpow (reflLen cs) chi (s + a / (orderOf (cs.wordProd l) : ℝ)) (cs.wordProd l) =
      conv (reflLen cs) (alphaF cs chi a) (rpow (reflLen cs) (omegaF cs chi a) s) (cs.wordProd l) := by
  have := abstract_J (isLen cs) (lenCls cs) (down cs (cs.wordProd l)) (theta_conj (Ph_conj cs)) (four_NC cs hl) chi h1 hcl a
    (one_NC cs _) (t := 1 / (orderOf (cs.wordProd l) : ℝ)) (fun u hu _ => theta_irr cs hirr hl hu) s
  rw [mul_one_div] at this
  exact this

end Loc
end JALL

/-! ## Part 8 -/
namespace JALL
open Polynomial

theorem Exp_trunc {H : Type*} [Group H] [Fintype H] [DecidableEq H] {m : H → ℕ} (hm : IsLen m) {k : H → ℝ} (hk : k 1 = 0) (w : H) :
    Exp m k w = ∑ i ∈ Finset.range (m w + 1), C (npow m k i w / (i.factorial : ℝ)) * X ^ i := by
  unfold JALL.Exp tow
  simp only [add_zero]
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Finset.le_sup (f := m) (Finset.mem_univ w)))) fun i _ hi => ?_
  rw [npow_eq_zero hm hk i w (by simpa using hi)]; simp

section Nat1
variable {G G' : Type*} [Group G] [Fintype G] [DecidableEq G] [Group G'] [Fintype G'] [DecidableEq G']
  {ℓ : G → ℕ} {ℓ' : G' → ℕ} {φ : G' →* G} {NC' : Set G'}

/-- A sum over the large group whose nonzero terms lie in the image of an injective homomorphism. -/
theorem sum_pull {A : Type*} [AddCommMonoid A] (hφ : Function.Injective φ) (S : G → A) (S' : G' → A) (h1 : ∀ u, S (φ u) = S' u)
    (h0 : ∀ u, S u ≠ 0 → ∃ u', φ u' = u) : ∑ u, S u = ∑ u', S' u' := by
  classical
  have e : ∑ u', S' u' = ∑ u ∈ Finset.univ.image φ, S u := by
    rw [Finset.sum_image (fun a _ b _ h => hφ h)]
    exact Finset.sum_congr rfl fun u _ => (h1 u).symm
  rw [e]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
  by_contra hne
  obtain ⟨u', hu'⟩ := h0 u hne
  exact hu (Finset.mem_image.mpr ⟨u', Finset.mem_univ _, hu'⟩)

variable (ℓ ℓ' φ NC') in
/-- An injective homomorphism that keeps the length and whose image holds all factors of the image of `NC'`. -/
structure Emb0 : Prop where
  inj : Function.Injective φ
  len : ∀ x, ℓ (φ x) = ℓ' x
  lift : ∀ z ∈ NC', ∀ u, ℓ u + ℓ (u⁻¹ * φ z) = ℓ (φ z) → ∃ u', φ u' = u
  down : Down ℓ' NC'

variable (E : Emb0 ℓ ℓ' φ NC')
include E

omit [Fintype G] [Fintype G'] [DecidableEq G] [DecidableEq G'] in
theorem Emb0.red {u z : G'} : ℓ (φ u) + ℓ ((φ u)⁻¹ * φ z) = ℓ (φ z) ↔ ℓ' u + ℓ' (u⁻¹ * z) = ℓ' z := by
  rw [← map_inv, ← map_mul, E.len, E.len, E.len]

omit [Fintype G] [Fintype G'] in
theorem Emb0.unit {R : Type*} [CommRing R] (x : G') : (unitFn (φ x) : R) = unitFn x := by
  unfold unitFn
  by_cases h : x = 1
  · subst h; simp
  · rw [if_neg h, if_neg (fun h' => h (E.inj (h'.trans (map_one φ).symm)))]

theorem Emb0.conv {R : Type*} [CommRing R] {F H : G → R} {F' H' : G' → R} (hF : ∀ x ∈ NC', F (φ x) = F' x) (hH : ∀ x ∈ NC', H (φ x) = H' x)
    {z : G'} (hz : z ∈ NC') : conv ℓ F H (φ z) = conv ℓ' F' H' z := by
  unfold JALL.conv
  refine sum_pull E.inj _ _ (fun u => ?_) (fun u hu => ?_)
  · by_cases h : ℓ' u + ℓ' (u⁻¹ * z) = ℓ' z
    · rw [if_pos h, if_pos (E.red.mpr h), hF u (E.down z hz u h).1, ← map_inv, ← map_mul, hH _ (E.down z hz u h).2]
    · rw [if_neg h, if_neg (fun h' => h (E.red.mp h'))]
  · refine E.lift z hz u ?_
    by_contra h; exact hu (if_neg h)

theorem Emb0.npow {R : Type*} [CommRing R] {F : G → R} {F' : G' → R} (hF : ∀ x ∈ NC', F (φ x) = F' x) (j : ℕ) :
    ∀ z ∈ NC', npow ℓ F j (φ z) = npow ℓ' F' j z := by
  induction j with
  | zero => intro z _; exact E.unit z
  | succ j ih => intro z hz; exact E.conv hF ih hz

theorem Emb0.rpow {F : G → ℝ} {F' : G' → ℝ} (hF : ∀ x ∈ NC', F (φ x) = F' x) (s : ℝ) : ∀ z ∈ NC', rpow ℓ F s (φ z) = rpow ℓ' F' s z := by
  intro z hz
  unfold JALL.rpow
  rw [E.len]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [E.npow (F' := fun v => F' v - unitFn v) (fun x hx => by rw [hF x hx, E.unit]) j z hz]

theorem Emb0.logF {F : G → ℝ} {F' : G' → ℝ} (hF : ∀ x ∈ NC', F (φ x) = F' x) : ∀ z ∈ NC', logF ℓ F (φ z) = logF ℓ' F' z := by
  intro z hz
  unfold JALL.logF
  congr 2
  refine Polynomial.funext fun x => ?_
  rw [powP_eval, powP_eval, E.rpow hF x z hz]

theorem Emb0.Expn (hℓ : IsLen ℓ) (hℓ' : IsLen ℓ') {κ : G → ℝ} {κ' : G' → ℝ} (h1 : κ 1 = 0) (h1' : κ' 1 = 0) (hκ : ∀ x ∈ NC', κ (φ x) = κ' x) : ∀ z ∈ NC', Exp ℓ κ (φ z) = Exp ℓ' κ' z := by
  intro z hz
  have t1 := Exp_trunc hℓ h1 (φ z)
  have t2 := Exp_trunc hℓ' h1' z
  rw [t1, t2, E.len]
  exact Finset.sum_congr rfl fun i _ => by rw [E.npow hκ i z hz]

variable {θ : G → G → ℝ} {θ' : G' → G' → ℝ} (hθ : ∀ u z, θ (φ u) (φ z) = θ' u z) {κ : G → ℝ} {κ' : G' → ℝ}
include hθ

theorem Emb0.Kf (hκ : ∀ x ∈ NC', κ (φ x) = κ' x) : ∀ (n : ℕ) (z : G'), ℓ' z = n → z ∈ NC' → Kf ℓ θ κ (φ z) = Kf ℓ' θ' κ' z := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro z hz hzN
    rw [JALL.Kf, JALL.Kf, hκ z hzN]
    congr 2
    refine sum_pull E.inj _ _ (fun u => ?_) (fun u hu => ?_)
    · have e : (0 < ℓ (φ u) ∧ 0 < ℓ ((φ u)⁻¹ * φ z) ∧ ℓ (φ u) + ℓ ((φ u)⁻¹ * φ z) = ℓ (φ z)) ↔
          (0 < ℓ' u ∧ 0 < ℓ' (u⁻¹ * z) ∧ ℓ' u + ℓ' (u⁻¹ * z) = ℓ' z) := by
        rw [← map_inv, ← map_mul, E.len, E.len, E.len]
      by_cases h : 0 < ℓ' u ∧ 0 < ℓ' (u⁻¹ * z) ∧ ℓ' u + ℓ' (u⁻¹ * z) = ℓ' z
      · have hd := E.down z hzN u h.2.2
        rw [dif_pos h, dif_pos (e.mpr h), hθ, hθ, ih (ℓ' u) (by omega) u rfl hd.1, ← map_inv, ← map_mul, ih (ℓ' (u⁻¹ * z)) (by omega) _ rfl hd.2]
      · rw [dif_neg h, dif_neg (fun h' => h (e.mp h'))]
    · refine E.lift z hzN u ?_
      by_contra h; exact hu (dif_neg fun h' => h h'.2.2)

theorem Emb0.Af (hκ : ∀ x ∈ NC', κ (φ x) = κ' x) : ∀ (n : ℕ) (z : G'), ℓ' z = n → z ∈ NC' → Af ℓ θ κ (φ z) = Af ℓ' θ' κ' z := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro z hz hzN
    rw [JALL.Af, JALL.Af, E.unit]
    congr 2
    refine sum_pull E.inj _ _ (fun u => ?_) (fun u hu => ?_)
    · have e : (0 < ℓ (φ u) ∧ ℓ (φ u) + ℓ ((φ u)⁻¹ * φ z) = ℓ (φ z)) ↔ (0 < ℓ' u ∧ ℓ' u + ℓ' (u⁻¹ * z) = ℓ' z) := by
        rw [← map_inv, ← map_mul, E.len, E.len, E.len]
      by_cases h : 0 < ℓ' u ∧ ℓ' u + ℓ' (u⁻¹ * z) = ℓ' z
      · have hd := E.down z hzN u h.2
        rw [dif_pos h, dif_pos (e.mpr h), hθ, E.Kf hθ hκ _ u rfl hd.1, ← map_inv, ← map_mul, ih (ℓ' (u⁻¹ * z)) (by omega) _ rfl hd.2]
      · rw [dif_neg h, dif_neg (fun h' => h (e.mp h'))]
    · refine E.lift z hzN u ?_
      by_contra h; exact hu (dif_neg fun h' => h h'.2)

end Nat1

/-! ### Products of two commuting factors -/

section Mul
variable {G G1 G2 : Type*} [Group G] [Fintype G] [DecidableEq G] [Group G1] [Fintype G1] [DecidableEq G1] [Group G2] [Fintype G2] [DecidableEq G2]
  {ℓ : G → ℕ} (hℓ : IsLen ℓ) {φ1 : G1 →* G} {φ2 : G2 →* G}

variable (ℓ φ1 φ2) in
/-- `G` is the product of the images of two commuting injective homomorphisms, and the length is additive. -/
structure Prod2 : Prop where
  bij : Function.Bijective fun p : G1 × G2 => φ1 p.1 * φ2 p.2
  comm : ∀ x y, φ1 x * φ2 y = φ2 y * φ1 x
  len : ∀ x y, ℓ (φ1 x * φ2 y) = ℓ (φ1 x) + ℓ (φ2 y)

variable (P : Prod2 ℓ φ1 φ2)
include hℓ P

omit [Fintype G] [DecidableEq G] [Fintype G1] [DecidableEq G1] [Fintype G2] [DecidableEq G2] hℓ in
theorem Prod2.div (u x : G1) (v y : G2) : (φ1 u * φ2 v)⁻¹ * (φ1 x * φ2 y) = φ1 (u⁻¹ * x) * φ2 (v⁻¹ * y) := by
  rw [mul_inv_rev, ← map_inv, ← map_inv, map_mul, map_mul, ← P.comm (u⁻¹) (v⁻¹)]
  have := P.comm x (v⁻¹)
  calc φ1 u⁻¹ * φ2 v⁻¹ * (φ1 x * φ2 y) = φ1 u⁻¹ * (φ2 v⁻¹ * φ1 x) * φ2 y := by group
    _ = φ1 u⁻¹ * (φ1 x * φ2 v⁻¹) * φ2 y := by rw [this]
    _ = _ := by group

omit [Fintype G] [DecidableEq G] [Fintype G1] [DecidableEq G1] [Fintype G2] [DecidableEq G2] in
theorem Prod2.red (u x : G1) (v y : G2) :
    ℓ (φ1 u * φ2 v) + ℓ ((φ1 u * φ2 v)⁻¹ * (φ1 x * φ2 y)) = ℓ (φ1 x * φ2 y) ↔
      ℓ (φ1 u) + ℓ (φ1 (u⁻¹ * x)) = ℓ (φ1 x) ∧ ℓ (φ2 v) + ℓ (φ2 (v⁻¹ * y)) = ℓ (φ2 y) := by
  rw [P.div, P.len, P.len, P.len]
  have h1 := hℓ.mul_le (φ1 u) (φ1 (u⁻¹ * x))
  have h2 := hℓ.mul_le (φ2 v) (φ2 (v⁻¹ * y))
  rw [← map_mul, mul_inv_cancel_left] at h1 h2
  omega

omit [DecidableEq G] [DecidableEq G1] [DecidableEq G2] hℓ in
theorem Prod2.sum {A : Type*} [AddCommMonoid A] (S : G → A) : ∑ g, S g = ∑ u : G1, ∑ v : G2, S (φ1 u * φ2 v) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_bijective _ P.bij _ _ fun _ => rfl).symm

omit [Fintype G] [DecidableEq G] [Fintype G1] [DecidableEq G1] [Fintype G2] [DecidableEq G2] in
theorem Prod2.one2 {v : G2} (h : ℓ (φ2 v) = 0) : v = 1 := by
  have h1 := hℓ.eq_one _ h
  have := @P.bij.1 (1, v) (1, 1) (by simp [h1])
  exact congrArg Prod.snd this

omit [Fintype G] [DecidableEq G] [Fintype G1] [DecidableEq G1] [Fintype G2] [DecidableEq G2] in
theorem Prod2.one1 {v : G1} (h : ℓ (φ1 v) = 0) : v = 1 := by
  have h1 := hℓ.eq_one _ h
  have := @P.bij.1 (v, 1) (1, 1) (by simp [h1])
  exact congrArg Prod.fst this

/-- The part of a reduced sum at `φ1 x`: only the first factor contributes. -/
theorem Prod2.pure1 {A : Type*} [AddCommMonoid A] (Ψ : G → A) (x : G1) :
    (∑ g, if ℓ g + ℓ (g⁻¹ * φ1 x) = ℓ (φ1 x) then Ψ g else 0) =
      ∑ u : G1, if ℓ (φ1 u) + ℓ (φ1 (u⁻¹ * x)) = ℓ (φ1 x) then Ψ (φ1 u) else 0 := by
  rw [P.sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single 1]
  · rw [map_one, mul_one, ← map_inv, ← map_mul]
  · intro v _ hv
    rw [if_neg]
    intro h
    have h' := (P.red hℓ u x v 1).mp (by rw [map_one, mul_one]; exact h)
    refine hv (P.one2 hℓ ?_)
    rw [map_one, hℓ.one] at h'; omega
  · intro h; exact absurd (Finset.mem_univ _) h

theorem Prod2.pure2 {A : Type*} [AddCommMonoid A] (Ψ : G → A) (y : G2) :
    (∑ g, if ℓ g + ℓ (g⁻¹ * φ2 y) = ℓ (φ2 y) then Ψ g else 0) =
      ∑ v : G2, if ℓ (φ2 v) + ℓ (φ2 (v⁻¹ * y)) = ℓ (φ2 y) then Ψ (φ2 v) else 0 := by
  rw [P.sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_eq_single 1]
  · rw [map_one, one_mul, ← map_inv, ← map_mul]
  · intro u _ hu
    rw [if_neg]
    intro h
    have h' := (P.red hℓ u 1 v y).mp (by rw [map_one, one_mul]; exact h)
    refine hu (P.one1 hℓ ?_)
    rw [map_one, hℓ.one] at h'; omega
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Products of multiplicative functions are multiplicative. -/
theorem Prod2.conv {F H : G → ℝ} (hF : ∀ x y, F (φ1 x * φ2 y) = F (φ1 x) * F (φ2 y)) (hH : ∀ x y, H (φ1 x * φ2 y) = H (φ1 x) * H (φ2 y)) (x : G1) (y : G2) :
    conv ℓ F H (φ1 x * φ2 y) = conv ℓ F H (φ1 x) * conv ℓ F H (φ2 y) := by
  unfold JALL.conv
  rw [P.pure1 hℓ (fun g => F g * H (g⁻¹ * φ1 x)), P.pure2 hℓ (fun g => F g * H (g⁻¹ * φ2 y)), P.sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases h1 : ℓ (φ1 u) + ℓ (φ1 (u⁻¹ * x)) = ℓ (φ1 x)
  · by_cases h2 : ℓ (φ2 v) + ℓ (φ2 (v⁻¹ * y)) = ℓ (φ2 y)
    · rw [if_pos h1, if_pos h2, if_pos ((P.red hℓ u x v y).mpr ⟨h1, h2⟩), P.div, hF, hH, map_mul, map_mul, map_inv, map_inv]; ring
    · rw [if_neg h2, if_neg (fun h => h2 ((P.red hℓ u x v y).mp h).2), mul_zero]
  · rw [if_neg h1, if_neg (fun h => h1 ((P.red hℓ u x v y).mp h).1), zero_mul]

omit [Fintype G] [Fintype G1] [DecidableEq G1] [Fintype G2] [DecidableEq G2] hℓ in
theorem Prod2.unit {R : Type*} [CommRing R] (x : G1) (y : G2) : (unitFn (φ1 x * φ2 y) : R) = unitFn (φ1 x) * unitFn (φ2 y) := by
  have a1 : ∀ x, φ1 x = 1 ↔ x = 1 := fun x => ⟨fun h => congrArg Prod.fst (@P.bij.1 (x, 1) (1, 1) (by simp [h])), fun h => by rw [h, map_one]⟩
  have a2 : ∀ y, φ2 y = 1 ↔ y = 1 := fun y => ⟨fun h => congrArg Prod.snd (@P.bij.1 (1, y) (1, 1) (by simp [h])), fun h => by rw [h, map_one]⟩
  have a3 : φ1 x * φ2 y = 1 ↔ x = 1 ∧ y = 1 :=
    ⟨fun h => by have := @P.bij.1 (x, y) (1, 1) (by simp [h]); exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩, fun h => by rw [h.1, h.2, map_one, map_one, one_mul]⟩
  unfold unitFn
  by_cases h1 : x = 1 <;> by_cases h2 : y = 1 <;> simp [a1, a2, a3, h1, h2]

theorem Prod2.npow {F : G → ℝ} (hF : ∀ x y, F (φ1 x * φ2 y) = F (φ1 x) * F (φ2 y)) (m : ℕ) : ∀ x y,
    npow ℓ F m (φ1 x * φ2 y) = npow ℓ F m (φ1 x) * npow ℓ F m (φ2 y) := by
  induction m with
  | zero => exact P.unit
  | succ m ih => exact P.conv hℓ hF ih

/-- The logarithm of a multiplicative function vanishes on mixed elements. -/
theorem Prod2.logF {F : G → ℝ} (h1 : F 1 = 1) (hF : ∀ x y, F (φ1 x * φ2 y) = F (φ1 x) * F (φ2 y)) {x : G1} {y : G2} (hx : x ≠ 1) (hy : y ≠ 1) :
    logF ℓ F (φ1 x * φ2 y) = 0 := by
  have e : powP ℓ F (φ1 x * φ2 y) = powP ℓ F (φ1 x) * powP ℓ F (φ2 y) := by
    refine poly_eq_of_nat fun m => ?_
    rw [eval_mul, powP_eval, powP_eval, powP_eval, rpow_natCast hℓ F h1, P.npow hℓ hF]
  have z1 : (powP ℓ F (φ1 x)).eval 0 = 0 := by
    rw [(powP_flow hℓ F h1).zero, unitFn, if_neg]
    intro h; exact hx (P.one1 hℓ (by rw [h, hℓ.one]))
  have z2 : (powP ℓ F (φ2 y)).eval 0 = 0 := by
    rw [(powP_flow hℓ F h1).zero, unitFn, if_neg]
    intro h; exact hy (P.one2 hℓ (by rw [h, hℓ.one]))
  unfold JALL.logF
  rw [e, derivative_mul, eval_add, eval_mul, eval_mul, z1, z2]; ring

variable {θ : G → G → ℝ} (hθ1 : ∀ u x y, θ (φ1 u) (φ1 x * φ2 y) = θ (φ1 u) (φ1 x)) (hθ2 : ∀ v x y, θ (φ2 v) (φ1 x * φ2 y) = θ (φ2 v) (φ2 y))
include hθ1 hθ2

/-- `K` vanishes on mixed elements. -/
theorem Prod2.Kf {κ : G → ℝ} (hκ : ∀ x y, x ≠ 1 → y ≠ 1 → κ (φ1 x * φ2 y) = 0) : ∀ (n : ℕ) (x : G1) (y : G2), ℓ (φ1 x * φ2 y) = n → x ≠ 1 → y ≠ 1 →
    Kf ℓ θ κ (φ1 x * φ2 y) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y hn hx hy
    rw [JALL.Kf, hκ x y hx hy, C_0, zero_add, Finset.sum_eq_zero]
    · simp [integ]
    · intro g _
      obtain ⟨⟨u, v⟩, rfl⟩ := P.bij.2 g
      simp only
      split_ifs with h
      · obtain ⟨h1, h2, h3⟩ := h
        by_cases hu : u = 1
        · subst hu
          by_cases hv : v = y
          · subst hv
            rw [map_one, one_mul, hθ2 v x v]
            have := hθ2 v 1 v
            rw [map_one, one_mul] at this
            rw [sub_self, C_0, zero_mul]
          · have hv' : v⁻¹ * y ≠ 1 := fun h => hv (inv_mul_eq_one.mp h)
            have := ih (ℓ ((φ1 1 * φ2 v)⁻¹ * (φ1 x * φ2 y))) (by omega) (1⁻¹ * x) (v⁻¹ * y) (by rw [P.div]) (by simpa using hx) hv'
            rw [P.div, this, mul_zero, mul_zero]
        · by_cases hv : v = 1
          · subst hv
            by_cases hu' : u = x
            · subst hu'
              rw [map_one, mul_one, hθ1 u u y, sub_self, C_0, zero_mul]
            · have hv' : u⁻¹ * x ≠ 1 := fun h => hu' (inv_mul_eq_one.mp h)
              have := ih (ℓ ((φ1 u * φ2 1)⁻¹ * (φ1 x * φ2 y))) (by omega) (u⁻¹ * x) (1⁻¹ * y) (by rw [P.div]) hv' (by simpa using hy)
              rw [P.div, this, mul_zero, mul_zero]
          · rw [ih (ℓ (φ1 u * φ2 v)) (by omega) u v rfl hu hv, zero_mul, mul_zero]
      · rfl

/-- A flow whose generator vanishes on mixed elements is multiplicative. -/
theorem Prod2.flow {k A : G → ℝ[X]} (hA0 : ∀ z, (A z).eval 0 = unitFn z)
    (hA : ∀ z, derivative (A z) = ∑ u : G, if ℓ u + ℓ (u⁻¹ * z) = ℓ z then C (θ u z) * (k u * A (u⁻¹ * z)) else 0)
    (hk1 : k 1 = 0) (hk : ∀ x y, x ≠ 1 → y ≠ 1 → k (φ1 x * φ2 y) = 0) : ∀ (n : ℕ) (x : G1) (y : G2), ℓ (φ1 x * φ2 y) = n →
    A (φ1 x * φ2 y) = A (φ1 x) * A (φ2 y) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y hn
    refine poly_eq_of_deriv ?_ (by rw [eval_mul, hA0, hA0, hA0, P.unit])
    rw [derivative_mul, hA, hA (φ1 x), hA (φ2 y), P.pure1 hℓ (fun g => C (θ g (φ1 x)) * (k g * A (g⁻¹ * φ1 x))),
      P.pure2 hℓ (fun g => C (θ g (φ2 y)) * (k g * A (g⁻¹ * φ2 y))), P.sum]
    have hpt : ∀ u v, (if ℓ (φ1 u * φ2 v) + ℓ ((φ1 u * φ2 v)⁻¹ * (φ1 x * φ2 y)) = ℓ (φ1 x * φ2 y) then
        C (θ (φ1 u * φ2 v) (φ1 x * φ2 y)) * (k (φ1 u * φ2 v) * A ((φ1 u * φ2 v)⁻¹ * (φ1 x * φ2 y))) else 0) =
        (if v = 1 then (if ℓ (φ1 u) + ℓ (φ1 (u⁻¹ * x)) = ℓ (φ1 x) then C (θ (φ1 u) (φ1 x)) * (k (φ1 u) * A ((φ1 u)⁻¹ * φ1 x)) else 0) * A (φ2 y) else 0) +
        (if u = 1 then A (φ1 x) * (if ℓ (φ2 v) + ℓ (φ2 (v⁻¹ * y)) = ℓ (φ2 y) then C (θ (φ2 v) (φ2 y)) * (k (φ2 v) * A ((φ2 v)⁻¹ * φ2 y)) else 0) else 0) := by
      intro u v
      by_cases hu : u = 1
      · by_cases hv : v = 1
        · subst hu; subst hv
          simp [hk1]
        · subst hu
          rw [if_neg hv, if_pos rfl, zero_add]
          by_cases h2 : ℓ (φ2 v) + ℓ (φ2 (v⁻¹ * y)) = ℓ (φ2 y)
          · have hr := (P.red hℓ 1 x v y).mpr ⟨by simp [hℓ.one], h2⟩
            have hvl : 0 < ℓ (φ2 v) := Nat.pos_of_ne_zero fun h => hv (P.one2 hℓ h)
            rw [if_pos h2, if_pos hr]
            have hr' := hr
            rw [P.div] at hr'
            have hlen := P.len 1 v
            rw [P.div, ih (ℓ (φ1 (1⁻¹ * x) * φ2 (v⁻¹ * y))) (by omega) _ _ rfl, map_one, one_mul, hθ2, inv_one, one_mul, map_mul φ2, map_inv]
            ring
          · rw [if_neg h2, if_neg (fun h => h2 ((P.red hℓ 1 x v y).mp h).2), mul_zero]
      · by_cases hv : v = 1
        · subst hv
          rw [if_pos rfl, if_neg hu, add_zero]
          by_cases h2 : ℓ (φ1 u) + ℓ (φ1 (u⁻¹ * x)) = ℓ (φ1 x)
          · have hr := (P.red hℓ u x 1 y).mpr ⟨h2, by simp [hℓ.one]⟩
            have hvl : 0 < ℓ (φ1 u) := Nat.pos_of_ne_zero fun h => hu (P.one1 hℓ h)
            rw [if_pos h2, if_pos hr]
            have hr' := hr
            rw [P.div] at hr'
            have hlen := P.len u 1
            rw [P.div, ih (ℓ (φ1 (u⁻¹ * x) * φ2 (1⁻¹ * y))) (by omega) _ _ rfl, map_one, mul_one, hθ1, inv_one, one_mul, map_mul φ1, map_inv]
            ring
          · rw [if_neg h2, if_neg (fun h => h2 ((P.red hℓ u x 1 y).mp h).1), zero_mul]
        · rw [if_neg hu, if_neg hv, hk u v hu hv]; simp
    rw [Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hpt u v]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_comm (f := fun u v => if u = 1 then _ else _)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_mul, Finset.mul_sum]

/-- `A` is multiplicative. -/
theorem Prod2.Af {κ : G → ℝ} (h1 : κ 1 = 0) (hκ : ∀ x y, x ≠ 1 → y ≠ 1 → κ (φ1 x * φ2 y) = 0) (x : G1) (y : G2) :
    Af ℓ θ κ (φ1 x * φ2 y) = Af ℓ θ κ (φ1 x) * Af ℓ θ κ (φ2 y) :=
  P.flow hℓ hθ1 hθ2 (Af_zero θ κ) (fun z => Af_deriv hℓ θ h1 z) (Kf_one hℓ θ h1) (fun x y hx hy => P.Kf hℓ hθ1 hθ2 hκ _ x y rfl hx hy) _ x y rfl

omit hθ1 hθ2 in
/-- The exponential of a function that vanishes on mixed elements is multiplicative. -/
theorem Prod2.Expn (hc : Cls ℓ) {η : G → ℝ} (h1 : η 1 = 0) (hηc : Cls η) (hη : ∀ x y, x ≠ 1 → y ≠ 1 → η (φ1 x * φ2 y) = 0) (x : G1) (y : G2) :
    Exp ℓ η (φ1 x * φ2 y) = Exp ℓ η (φ1 x) * Exp ℓ η (φ2 y) := by
  have hf := Exp_flow hℓ h1
  refine P.flow hℓ (θ := fun _ _ => 1) (k := fun g => C (η g)) (A := JALL.Exp ℓ η) (fun _ _ _ => rfl) (fun _ _ _ => rfl) hf.zero (fun z => ?_) (by simp [h1])
    (fun x y hx hy => by simp [hη x y hx hy]) _ x y rfl
  rw [hf.deriv, conv_comm hc _ _ (fun g h => by simp only [hηc g h])]
  unfold JALL.conv
  simp

end Mul
end JALL

/-! ## Part 9 -/
namespace JALL
open PRINTBR Polynomial

section CE
variable {B' W' B W : Type} [Group W'] [Group W] {M' : CoxeterMatrix B'} {M : CoxeterMatrix B} (cs' : CoxeterSystem M' W') (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "σ'" => F16.CoxeterSystem.geometricRepresentation cs'
local notation "Bf" => F16.CoxeterMatrix.geometricForm M
local notation "Bf'" => F16.CoxeterMatrix.geometricForm M'

/-- An embedding of Coxeter systems: an injective map of the index sets that keeps the matrix, and the homomorphism that extends it. -/
structure CEmb (ι : B' → B) (φ : W' →* W) : Prop where
  inj : Function.Injective ι
  mat : ∀ i j, M (ι i) (ι j) = M' i j
  simple : ∀ i, φ (cs'.simple i) = cs.simple (ι i)

/-- The linear map of the root spaces. -/
noncomputable def lm (ι : B' → B) : (B' →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := Finsupp.lmapDomain ℝ ℝ ι

theorem lm_simple (ι : B' → B) (i : B') : lm ι (F16.simpleRoot i) = F16.simpleRoot (ι i) := by
  unfold lm F16.simpleRoot
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

variable {cs' cs} {ι : B' → B} {φ : W' →* W} (E : CEmb cs' cs ι φ)
include E

theorem CEmb.lm_inj : Function.Injective (lm ι) := Finsupp.mapDomain_injective E.inj

theorem CEmb.form (u v : B' →₀ ℝ) : Bf (lm ι u) (lm ι v) = Bf' u v := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u1 u2 h1 h2 => rw [map_add (lm ι) u1 u2, LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_left, h1, h2]
  | single k a =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v1 v2 h1 h2 => rw [map_add (lm ι) v1 v2, LinearMap.BilinForm.add_right, LinearMap.BilinForm.add_right, h1, h2]
    | single l b =>
      have e : ∀ (k : B') (a : ℝ), lm ι (Finsupp.single k a) = Finsupp.single (ι k) a := fun k a => by
        unfold lm; rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      rw [e, e, F16.Glue.geometricForm_single_single, F16.Glue.geometricForm_single_single, E.mat]

theorem CEmb.act (g : W') : ∀ u, σ (φ g) (lm ι u) = lm ι (σ' g u) := by
  refine cs'.simple_induction (p := fun g => ∀ u, σ (φ g) (lm ι u) = lm ι (σ' g u)) g ?_ ?_ ?_
  · intro i u
    rw [E.simple, F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, lm_simple, ← lm_simple ι, E.form]
  · intro u
    rw [map_one, F16.Glue.geometricRepresentation_one_apply, F16.Glue.geometricRepresentation_one_apply]
  · intro g1 g2 h1 h2 u
    rw [map_mul, F16.Glue.geometricRepresentation_mul_apply, h2, h1, F16.Glue.geometricRepresentation_mul_apply]

theorem CEmb.hom_inj : Function.Injective φ := by
  rw [injective_iff_map_eq_one]
  intro g hg
  apply F16.Glue.geometricRepresentation_injective cs'
  rw [map_one]
  refine LinearMap.ext fun u => E.lm_inj ?_
  rw [← E.act g u, hg, F16.Glue.geometricRepresentation_one_apply, Module.End.one_apply]

theorem CEmb.word (l : List B') : φ (cs'.wordProd l) = cs.wordProd (l.map ι) := by
  induction l with
  | nil => simp
  | cons i l ih => rw [cs'.wordProd_cons, map_mul, E.simple, ih, List.map_cons, cs.wordProd_cons]

theorem CEmb.range_le : F16.parabolic cs (Set.range ι) ≤ φ.range := by
  rw [F16.Glue.parabolic_le_iff]
  rintro _ ⟨i, rfl⟩
  exact ⟨cs'.simple i, E.simple i⟩

theorem CEmb.root (b : Rt cs') : lm ι b.1 ∈ F16.roots cs := by
  obtain ⟨_, w, i, rfl⟩ := b
  exact ⟨φ w, ι i, by rw [← lm_simple, E.act]⟩

theorem CEmb.refl {p : W'} (h : cs'.IsReflection p) : cs.IsReflection (φ p) := by
  obtain ⟨w, i, rfl⟩ := h
  exact ⟨φ w, ι i, by rw [map_mul, map_mul, map_inv, E.simple]⟩

variable [Fintype B'] [Fintype B] [Finite W'] [Finite W]

omit E [Fintype B'] [Finite W'] in
/-- A dominant vector whose walls are the given simple roots. -/
theorem exists_wall (cs0 : CoxeterSystem M W) (J : Set B) : ∃ y : B →₀ ℝ, (∀ i, 0 ≤ Bf (F16.simpleRoot i) y) ∧ ∀ i, Bf (F16.simpleRoot i) y = 0 ↔ i ∈ J := by
  classical
  obtain ⟨ω, hω⟩ := exists_weight cs0
  have h : ∀ i, Bf (F16.simpleRoot i) (∑ k, if k ∈ J then (0 : B →₀ ℝ) else ω k) = if i ∈ J then (0 : ℝ) else 1 / 2 := by
    intro i
    rw [map_sum, Finset.sum_eq_single i]
    · split_ifs with h
      · rw [map_zero]
      · rw [hω i i, if_pos rfl]
    · intro k _ hk
      split_ifs
      · rw [map_zero]
      · rw [hω k i, if_neg (Ne.symm hk)]
    · intro h; exact absurd (Finset.mem_univ i) h
  refine ⟨∑ k, if k ∈ J then (0 : B →₀ ℝ) else ω k, fun i => ?_, fun i => ?_⟩
  · rw [h]; split_ifs <;> norm_num
  · rw [h]
    by_cases hi : i ∈ J <;> simp [hi]

omit [Fintype B'] [Finite W'] in
/-- An element that fixes what the image fixes lies in the image. -/
theorem CEmb.lift_fix {x : W'} {u : W} (h : ∀ v, σ (φ x) v = v → σ u v = v) : ∃ u', φ u' = u := by
  obtain ⟨y, hy1, hy2⟩ := exists_wall cs (Set.range ι)
  have hfix : ∀ g : W', σ (φ g) y = y := by
    intro g
    refine cs'.simple_induction (p := fun g => σ (φ g) y = y) g ?_ ?_ ?_
    · intro i
      rw [E.simple, F16.Glue.geometricRepresentation_simple_apply, (hy2 (ι i)).mpr ⟨i, rfl⟩]; simp
    · rw [map_one, F16.Glue.geometricRepresentation_one_apply]
    · intro g1 g2 h1 h2
      rw [map_mul, F16.Glue.geometricRepresentation_mul_apply, h2, h1]
  have h1 := P2PARABAux.stab_dom cs y hy1 _ u rfl (h y (hfix x))
  rw [show {i | Bf (F16.simpleRoot i) y = 0} = Set.range ι from Set.ext fun i => hy2 i] at h1
  exact E.range_le h1

omit E [Fintype B'] [Finite W'] in
theorem fix_le_of_red {a z : W} (h : reflLen cs a + reflLen cs (a⁻¹ * z) = reflLen cs z) (v : B →₀ ℝ) (hv : σ z v = v) : σ a v = v := by
  have h1 := HXP2INTAux.fixSp_eq_inf_of_absOrd cs h
  have h2 : v ∈ fixSp cs z := (mem_fixSp' cs z v).mpr hv
  rw [h1] at h2
  exact (mem_fixSp' cs a v).mp h2.1

theorem CEmb.refl_back {p : W'} (h : cs.IsReflection (φ p)) : cs'.IsReflection p := by
  have h1 := carter_dim cs' p
  obtain ⟨w, i, h2⟩ := h
  let f : (B' →₀ ℝ) →ₗ[ℝ] ℝ := (Bf (σ w (F16.simpleRoot i))).comp (lm ι)
  have h3 : fixSp cs' p = LinearMap.ker f := by
    ext x
    rw [mem_fixSp', LinearMap.mem_ker]
    show _ ↔ Bf (σ w (F16.simpleRoot i)) (lm ι x) = 0
    rw [← E.lm_inj.eq_iff, ← E.act, h2, F16.Glue.geometricRepresentation_conj_apply, sub_eq_self, smul_eq_zero]
    constructor
    · rintro (h | h)
      · linarith
      · exact absurd h (F16.Glue.root_ne_zero cs ⟨w, i, rfl⟩)
    · intro h; left; rw [h, mul_zero]
  have h4 := LinearMap.finrank_range_add_finrank_ker f
  have h5 := Submodule.finrank_le (LinearMap.range f)
  rw [Module.finrank_self] at h5
  rw [Module.finrank_finsupp_self] at h4
  rw [h3] at h1
  obtain ⟨L, hl, hr, hp⟩ := F9.Carter.exists_list_reflLength cs' p
  have hl' : L.length = reflLen cs' p := hl
  have h7 : reflLen cs' p ≠ 0 := by
    intro h8
    have h9 := (isLen cs').eq_one p h8
    rw [h9, map_one] at h2
    have h10 : cs.simple i = 1 := by
      have := congrArg (fun x => w⁻¹ * x * w) h2
      simpa [mul_assoc] using this.symm
    have h11 := cs.length_simple i
    rw [h10, cs.length_one] at h11
    exact absurd h11 (by norm_num)
  have h8 : L.length = 1 := by omega
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp h8
  rw [List.prod_singleton] at hp
  exact hp ▸ hr x List.mem_cons_self

/-- The reflection length is kept. -/
theorem CEmb.len (x : W') : reflLen cs (φ x) = reflLen cs' x := by
  apply le_antisymm
  · obtain ⟨L, h1, h2, h3⟩ := F9.Carter.exists_list_reflLength cs' x
    have h1' : L.length = reflLen cs' x := h1
    rw [← h1', ← L.length_map (f := φ)]
    refine F9.Carter.reflLength_le_length cs (L.map φ) ?_ (by rw [← map_list_prod, h3])
    intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact E.refl (h2 s hs)
  · obtain ⟨L, h1, h2, h3⟩ := F9.Carter.exists_list_reflLength cs (φ x)
    have h1' : L.length = reflLen cs (φ x) := h1
    have hfix : ∀ v, σ (φ x) v = v → ∀ t ∈ L, σ t v = v := by
      intro v hv t ht
      have := (HXP2INTAux.mem_fixSp_prod_iff_of_reduced cs L h2 (by rw [h3]; exact h1'.symm) v).mp (by rw [h3]; exact (mem_fixSp' cs _ v).mpr hv) t ht
      exact (mem_fixSp' cs t v).mp this
    have hex : ∀ L : List W, (∀ t ∈ L, cs.IsReflection t) → (∀ t ∈ L, ∃ t', φ t' = t) →
        ∃ L' : List W', L'.length = L.length ∧ (∀ t ∈ L', cs'.IsReflection t) ∧ φ L'.prod = L.prod := by
      intro L
      induction L with
      | nil => intro _ _; exact ⟨[], rfl, by simp, by simp⟩
      | cons t L ih =>
        intro ha hb
        obtain ⟨L', a1, a2, a3⟩ := ih (fun t ht => ha t (by simp [ht])) (fun t ht => hb t (by simp [ht]))
        obtain ⟨t', rfl⟩ := hb t (by simp)
        refine ⟨t' :: L', by simp [a1], ?_, by simp [a3]⟩
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact E.refl_back (ha _ (by simp))
        · exact a2 s hs
    obtain ⟨L', a1, a2, a3⟩ := hex L h2 fun t ht => E.lift_fix fun v hv => hfix v hv t ht
    rw [← h1', ← a1]
    exact F9.Carter.reflLength_le_length cs' L' a2 (E.hom_inj (a3.trans h3))

/-- The embedding fits the abstract frame. -/
theorem CEmb.emb0 (c : W') : Emb0 (reflLen cs) (reflLen cs') φ (NCs cs' c) where
  inj := E.hom_inj
  len := E.len
  lift z _ u h := E.lift_fix (x := z) (fun v hv => fix_le_of_red (cs := cs) h v hv)
  down := JALL.down cs' c

variable (cs) in
omit E [Fintype B'] [Finite W'] in
/-- A root lies in `Φ_u` exactly when its reflection lies below `u`. -/
theorem mem_Ph_iff {u s : W} (b : Rt cs) (hs1 : cs.IsReflection s) (hs2 : F16.IsRootReflection cs b.1 s) :
    b ∈ Ph cs u ↔ reflLen cs (s * u) + 1 = reflLen cs u := by
  constructor
  · intro hb
    obtain ⟨g, i, hg, hsg⟩ := hs2
    have h1 : cs.simple i ∈ ncPar cs (g⁻¹ * u * g⁻¹⁻¹) := by
      intro x hx
      have hx' := (mem_fixSp' cs _ x).mp hx
      rw [mem_fixSp']
      have h2 : σ u (σ g x) = σ g x := by
        have := congrArg (σ g) hx'
        rw [← F16.Glue.geometricRepresentation_mul_apply] at this
        rw [← F16.Glue.geometricRepresentation_mul_apply]
        rwa [show g * (g⁻¹ * u * g⁻¹⁻¹) = u * g by group] at this
      have h3 := (mem_Ph cs).mp hb _ h2
      rw [← hg, F16.Glue.geometricForm_geometricRepresentation] at h3
      rw [F16.Glue.geometricRepresentation_simple_apply, h3]; simp
    have h2 := P2REFLP.unitProof_P2REFLP B W M cs _ i h1
    unfold absOrd at h2
    rw [P2HITRAux.reflLen_simple, cs.inv_simple, show cs.simple i * (g⁻¹ * u * g⁻¹⁻¹) = g⁻¹ * (s * u) * g⁻¹⁻¹ by rw [hsg]; group,
      lenCls cs, lenCls cs] at h2
    omega
  · intro h
    have ht1 : reflLen cs s ≤ 1 := F9.Carter.reflLength_le_length cs [s] (List.forall_mem_singleton.mpr hs1) (by simp)
    have h2 := refl_mul_le cs s (s * u)
    rw [← mul_assoc, hs1.mul_self, one_mul] at h2
    refine (mem_Ph cs).mpr fun x hx => ?_
    have h3 := fix_le_of_red (cs := cs) (a := s) (z := u) (by rw [hs1.inv]; omega) x hx
    obtain ⟨g, i, hg, hsg⟩ := hs2
    rw [hsg, F16.Glue.geometricRepresentation_conj_apply, hg] at h3
    rcases smul_eq_zero.mp (sub_eq_self.mp h3) with h4 | h4
    · linarith
    · exact absurd h4 (F16.Glue.root_ne_zero cs b.2)

/-- The map on roots. -/
noncomputable def CEmb.rt (b : Rt cs') : Rt cs := ⟨lm ι b.1, E.root b⟩

omit [Fintype B'] [Fintype B] [Finite W'] [Finite W] in
theorem CEmb.rt_inj : Function.Injective E.rt := fun _ _ h => Subtype.ext (E.lm_inj (congrArg Subtype.val h))

omit [Fintype B'] [Fintype B] [Finite W'] [Finite W] in
theorem CEmb.rt_smul (g : W') (b : Rt cs') : E.rt (g • b) = φ g • E.rt b := Subtype.ext (E.act g b.1).symm

omit [Fintype B'] [Fintype B] in
theorem CEmb.rho (z : W') (b : Rt cs') : rho (φ z) (E.rt b) = rho z b := by
  unfold JALL.rho
  congr 2
  symm
  refine Finset.card_bij (fun x _ => E.rt x) ?_ (fun a _ b _ h => E.rt_inj h) ?_
  · intro x hx
    obtain ⟨k, hk⟩ := mem_orb.mp hx
    exact mem_orb.mpr ⟨k, by rw [← map_zpow, ← E.rt_smul, hk]⟩
  · intro y hy
    obtain ⟨k, hk⟩ := mem_orb.mp hy
    exact ⟨z ^ k • b, mem_orb.mpr ⟨k, rfl⟩, by rw [E.rt_smul, map_zpow, hk]⟩

theorem CEmb.mem_rt (u : W') (b : Rt cs') : E.rt b ∈ Ph cs (φ u) ↔ b ∈ Ph cs' u := by
  obtain ⟨_, w, i, rfl⟩ := b
  rw [mem_Ph_iff cs' (s := w * cs'.simple i * w⁻¹) _ ⟨w, i, rfl⟩ ⟨w, i, rfl, rfl⟩,
    mem_Ph_iff cs (s := φ (w * cs'.simple i * w⁻¹)) _ (E.refl ⟨w, i, rfl⟩)
      ⟨φ w, ι i, by show _ = lm ι _; rw [← lm_simple, E.act], by rw [map_mul, map_mul, map_inv, E.simple]⟩, ← map_mul, E.len, E.len]

theorem CEmb.Ph_img (u : W') : Ph cs (φ u) = (Ph cs' u).image E.rt := by
  ext b
  rw [Finset.mem_image]
  constructor
  · intro hb
    obtain ⟨s, hs1, hs2, hs3⟩ := rootRefl cs b.2
    obtain ⟨s', hs'⟩ := E.lift_fix (x := u) (u := s) (fun v hv => by rw [hs3, (mem_Ph cs).mp hb v hv]; simp)
    have hr : cs'.IsReflection s' := E.refl_back (by rw [hs']; exact hs1)
    obtain ⟨w, i, hw⟩ := hr
    -- the root of `s'`
    have hbb := root_norm cs b.2
    have e1 : ∀ v, σ s v = v - (2 * Bf (σ (φ w) (F16.simpleRoot (ι i))) v) • σ (φ w) (F16.simpleRoot (ι i)) := by
      intro v
      have e : φ (w * cs'.simple i * w⁻¹) = φ w * cs.simple (ι i) * (φ w)⁻¹ := by rw [map_mul, map_mul, map_inv, E.simple]
      rw [← hs', hw, e, F16.Glue.geometricRepresentation_conj_apply]
    set r := σ (φ w) (F16.simpleRoot (ι i)) with hr
    have hrr : Bf r r = 1 := F16.Glue.geometricForm_root_self cs _ _
    have h2 := e1 b.1
    rw [hs3, hbb] at h2
    have h3 : b.1 = (Bf r b.1) • r := by
      have : (2 : ℝ) • b.1 = (2 * Bf r b.1) • r := by linear_combination (norm := module) (-1 : ℝ) • h2
      have h4 := congrArg (fun v => (1 / 2 : ℝ) • v) this
      simp only [smul_smul] at h4
      rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at h4
      rw [h4]
      conv_rhs => rw [map_smul, hrr]
      congr 1; simp only [smul_eq_mul]; ring
    have h4 : Bf r b.1 * Bf r b.1 = 1 := by
      have : Bf b.1 b.1 = Bf r b.1 * Bf r b.1 := by
        have h6 := congrArg (fun v => Bf v b.1) h3
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h6
        exact h6
      rw [← this, hbb]
    have hr' : lm ι (σ' w (F16.simpleRoot i)) = r := by rw [← E.act, lm_simple]
    rcases mul_self_eq_one_iff.mp h4 with h5 | h5
    · have h6 : E.rt ⟨σ' w (F16.simpleRoot i), w, i, rfl⟩ = b := by
        apply Subtype.ext
        show lm ι (σ' w (F16.simpleRoot i)) = b.1
        rw [hr', h3, h5, one_smul]
      exact ⟨_, (E.mem_rt u _).mp (by rw [h6]; exact hb), h6⟩
    · have h6 : E.rt ⟨-(σ' w (F16.simpleRoot i)), (F16.Glue.neg_mem_roots_iff cs' _).mpr ⟨w, i, rfl⟩⟩ = b := by
        apply Subtype.ext
        show lm ι (-(σ' w (F16.simpleRoot i))) = b.1
        rw [map_neg, hr']
        conv_rhs => rw [h3, h5]
        module
      exact ⟨_, (E.mem_rt u _).mp (by rw [h6]; exact hb), h6⟩
  · rintro ⟨b', hb', rfl⟩
    exact (E.mem_rt u b').mpr hb'

theorem CEmb.theta (u z : W') : theta (Ph cs) (φ u) (φ z) = theta (Ph cs') u z := by
  unfold JALL.theta
  rw [E.Ph_img, Finset.sum_image (fun a _ b _ h => E.rt_inj h), Finset.card_image_of_injective _ E.rt_inj]
  congr 1
  exact Finset.sum_congr rfl fun b _ => E.rho z b

end CE
end JALL

/-! ## Part 10 -/
namespace JALL
open PRINTBR Polynomial

/-- A function on types: a real number for each Coxeter matrix. -/
def TypeFn : Type 1 := (B : Type) → CoxeterMatrix B → ℝ

/-- A multiplicative function on the finite types: `1` at the empty type, equal values at isomorphic matrices, and the product of the
values of the two parts when the index set splits into two parts without a bond between them. -/
structure IsMult (f : TypeFn) : Prop where
  empty : ∀ (B : Type) [IsEmpty B] (M : CoxeterMatrix B), f B M = 1
  iso : ∀ {B B' : Type} (e : B ≃ B') (M : CoxeterMatrix B) (M' : CoxeterMatrix B'), Finite M.Group → (∀ i j, M' (e i) (e j) = M i j) → f B' M' = f B M
  mul : ∀ {B : Type} (M : CoxeterMatrix B) (K : Set B), Finite M.Group → (∀ i ∈ K, ∀ j ∉ K, M i j = 2) →
    f B M = f K (F13.restrictMatrix M K) * f ↥Kᶜ (F13.restrictMatrix M Kᶜ)

section TY
variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm M

/-- `K` is a type of `w`: the parabolic closure `{u : Fix w ⊆ Fix u}` of `w` is conjugate to the standard parabolic subgroup `W_K`. -/
def IsTypeOf (w : W) (K : Set B) : Prop := ∃ t : W, ∀ u : W, u ∈ ncPar cs w ↔ t⁻¹ * u * t ∈ F16.parabolic cs K

open Classical in
/-- A chosen type of `w`. -/
noncomputable def typ (w : W) : Set B := if h : ∃ K, IsTypeOf cs w K then h.choose else ∅

/-- The function on `W` of a function on types: `w ↦ f(type of w)`. -/
noncomputable def onW (f : TypeFn) (w : W) : ℝ := f (typ cs w) (F13.restrictMatrix M (typ cs w))

theorem kEmb (K : Set B) : CEmb (F13.restrictMatrix M K).toCoxeterSystem cs Subtype.val (F13.Para.psi cs K) where
  inj := Subtype.val_injective
  mat _ _ := rfl
  simple i := F13.Para.psi_simple cs K i

variable [Finite W]

include cs in
theorem finK (K : Set B) : Finite (F13.restrictMatrix M K).Group := Finite.of_injective _ (F13.Para.psi_injective cs K)

theorem typ_spec (w : W) : IsTypeOf cs w (typ cs w) := by
  classical
  have h : ∃ K, IsTypeOf cs w K := by
    obtain ⟨g, J, h⟩ := P2PARABAux.hparab cs w
    exact ⟨J, g, h⟩
  unfold typ
  rw [dif_pos h]
  exact h.choose_spec

/-- Two types of one element are isomorphic. -/
theorem onW_eq {f : TypeFn} (hf : IsMult f) {w : W} {K : Set B} (hK : IsTypeOf cs w K) : onW cs f w = f K (F13.restrictMatrix M K) := by
  classical
  have key : ∀ {K K' : Set B}, IsTypeOf cs w K → IsTypeOf cs w K' → f K' (F13.restrictMatrix M K') = f K (F13.restrictMatrix M K) := by
    rintro K K' ⟨t, ht⟩ ⟨t', ht'⟩
    obtain ⟨D, hD, -⟩ := P2SSYSAux.ssys cs w
    obtain ⟨p, -, hp⟩ := P2SIMPTRAux.hsimptr cs t K _ ht D hD
    obtain ⟨p', -, hp'⟩ := P2SIMPTRAux.hsimptr cs t' K' _ ht' D hD
    set g := p * t
    set g' := p' * t'
    have h1 : ∀ i : K, ∃ j : K', σ g' (F16.simpleRoot j.1) = σ g (F16.simpleRoot i.1) := by
      intro i
      obtain ⟨j, hj, e⟩ := (hp' _).mp ((hp (σ g (F16.simpleRoot i.1))).mpr ⟨i.1, i.2, rfl⟩)
      exact ⟨⟨j, hj⟩, e⟩
    choose e he using h1
    have sinj : ∀ i j : B, (F16.simpleRoot i : B →₀ ℝ) = F16.simpleRoot j → i = j := by
      intro i j h
      unfold F16.simpleRoot at h
      exact Finsupp.single_left_injective one_ne_zero h
    have hbij : Function.Bijective e := by
      constructor
      · intro i j hij
        have h2 := he i
        rw [hij, he j] at h2
        exact Subtype.ext (sinj _ _ (F16.Glue.geometricRepresentation_apply_injective cs g h2)).symm
      · intro j
        obtain ⟨i, hi, e1⟩ := (hp _).mp ((hp' (σ g' (F16.simpleRoot j.1))).mpr ⟨j.1, j.2, rfl⟩)
        refine ⟨⟨i, hi⟩, Subtype.ext (sinj _ _ (F16.Glue.geometricRepresentation_apply_injective cs g' ?_))⟩
        rw [he, ← e1]
    refine hf.iso (Equiv.ofBijective e hbij) _ _ (finK cs K) fun i j => ?_
    show M (e i).1 (e j).1 = M i.1 j.1
    have c1 := F16.Glue.conj_eq_of_root_eq cs (he i)
    have c2 := F16.Glue.conj_eq_of_root_eq cs (he j)
    rw [← F16.Glue.orderOf_simple_mul_simple cs, ← F16.Glue.orderOf_simple_mul_simple cs]
    refine orderOf_isConj (isConj_iff.mpr ⟨g⁻¹ * g', ?_⟩)
    have e3 : g⁻¹ * g' * (cs.simple (e i).1 * cs.simple (e j).1) * (g⁻¹ * g')⁻¹ =
        g⁻¹ * ((g' * cs.simple (e i).1 * g'⁻¹) * (g' * cs.simple (e j).1 * g'⁻¹)) * g := by group
    rw [e3, c1, c2]; group
  exact key hK (typ_spec cs w)

theorem onW_cls {f : TypeFn} (hf : IsMult f) : Cls (onW cs f) := by
  intro g w
  obtain ⟨t, ht⟩ := typ_spec cs w
  have : IsTypeOf cs (g * w * g⁻¹) (typ cs w) := by
    refine ⟨g * t, fun u => ?_⟩
    rw [show (g * t)⁻¹ * u * (g * t) = t⁻¹ * (g⁻¹ * u * g) * t by group, ← ht]
    have mv : ∀ (h : W) x, σ (g * h * g⁻¹) (σ g x) = σ g (σ h x) := by
      intro h x
      rw [← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply]; congr 2; group
    constructor
    · intro hu x hx
      have h1 := hu ((mem_fixSp' cs _ (σ g x)).mpr (by rw [mv, (mem_fixSp' cs _ x).mp hx]))
      have h2 := (mem_fixSp' cs _ _).mp h1
      rw [mem_fixSp']
      apply F16.Glue.geometricRepresentation_apply_injective cs g
      rw [← mv, show g * (g⁻¹ * u * g) * g⁻¹ = u by group]; exact h2
    · intro hu x hx
      have hx' := (mem_fixSp' cs _ x).mp hx
      have h0 : σ w (σ g⁻¹ x) = σ g⁻¹ x := by
        apply F16.Glue.geometricRepresentation_apply_injective cs g
        rw [← mv, F16.Glue.geometricRepresentation_apply_inv_apply, hx']
      have h1 := (mem_fixSp' cs _ _).mp (hu ((mem_fixSp' cs _ _).mpr h0))
      rw [mem_fixSp']
      have h2 := mv (g⁻¹ * u * g) (σ g⁻¹ x)
      rw [h1, F16.Glue.geometricRepresentation_apply_inv_apply, show g * (g⁻¹ * u * g) * g⁻¹ = u by group] at h2
      exact h2
  rw [onW_eq cs hf this]
  rfl

variable [Fintype B]

/-- `Fix(w)` is the space orthogonal to the roots `t α_j`, `j ∈ J`. -/
def IsT (t : W) (J : Set B) (w : W) : Prop := ∀ v, σ w v = v ↔ ∀ j ∈ J, Bf (σ t (F16.simpleRoot j)) v = 0

omit [Finite W] [Fintype B] in
/-- `t W_J t⁻¹` fixes the vectors orthogonal to the roots `t α_j`. -/
theorem para_fix {t : W} {J : Set B} {v : B →₀ ℝ} (hv : ∀ j ∈ J, Bf (σ t (F16.simpleRoot j)) v = 0) {u : W} (hu : t⁻¹ * u * t ∈ F16.parabolic cs J) :
    σ u v = v := by
  let S : Subgroup W :=
    { carrier := {g | σ g (σ t⁻¹ v) = σ t⁻¹ v}
      one_mem' := F16.Glue.geometricRepresentation_one_apply cs _
      mul_mem' := fun {a b} ha hb => by
        show σ (a * b) _ = _
        rw [F16.Glue.geometricRepresentation_mul_apply, show σ b (σ t⁻¹ v) = σ t⁻¹ v from hb]; exact ha
      inv_mem' := fun {a} ha => by
        show σ a⁻¹ _ = _
        conv_lhs => rw [← show σ a (σ t⁻¹ v) = σ t⁻¹ v from ha]
        rw [F16.Glue.geometricRepresentation_inv_apply_apply] }
  have hS : F16.parabolic cs J ≤ S := by
    rw [F16.Glue.parabolic_le_iff]
    intro j hj
    show σ (cs.simple j) _ = _
    have h1 := hv j hj
    rw [← F16.Glue.geometricForm_geometricRepresentation cs t⁻¹, F16.Glue.geometricRepresentation_inv_apply_apply] at h1
    rw [F16.Glue.geometricRepresentation_simple_apply, h1]; simp
  have h2 : σ (t⁻¹ * u * t) (σ t⁻¹ v) = σ t⁻¹ v := hS hu
  apply F16.Glue.geometricRepresentation_apply_injective cs t⁻¹
  rw [← h2]
  simp only [← F16.Glue.geometricRepresentation_mul_apply]
  congr 2; group

theorem IsT.typeOf {t : W} {J : Set B} {w : W} (h : IsT cs t J w) : IsTypeOf cs w J := by
  refine ⟨t, fun u => ⟨fun hu => ?_, fun hu x hx => ?_⟩⟩
  · obtain ⟨y, hy1, hy2⟩ := exists_wall cs J
    have h1 : σ w (σ t y) = σ t y := (h _).mpr fun j hj => by
      rw [F16.Glue.geometricForm_geometricRepresentation]; exact (hy2 j).mpr hj
    have h2 := (mem_fixSp' cs _ _).mp (hu ((mem_fixSp' cs _ _).mpr h1))
    have h3 : σ (t⁻¹ * u * t) y = y := by
      rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, h2, F16.Glue.geometricRepresentation_inv_apply_apply]
    have h4 := P2PARABAux.stab_dom cs y hy1 _ _ rfl h3
    rwa [show {i | Bf (F16.simpleRoot i) y = 0} = J from Set.ext fun i => hy2 i] at h4
  · exact (mem_fixSp' cs _ _).mpr (para_fix cs ((h x).mp ((mem_fixSp' cs _ _).mp hx)) hu)

omit [Finite W] [Fintype B] in
theorem fix_conj_simple (t : W) (j : B) (v : B →₀ ℝ) : σ (t * cs.simple j * t⁻¹) v = v ↔ Bf (σ t (F16.simpleRoot j)) v = 0 := by
  rw [F16.Glue.geometricRepresentation_conj_apply, sub_eq_self, smul_eq_zero]
  constructor
  · rintro (h | h)
    · linarith
    · exact absurd h (F16.Glue.root_ne_zero cs ⟨t, j, rfl⟩)
  · intro h; left; rw [h, mul_zero]

omit [Fintype B] in
theorem exists_IsT (w : W) : ∃ t J, IsT cs t J w := by
  obtain ⟨t, ht⟩ := typ_spec cs w
  refine ⟨t, typ cs w, fun v => ⟨fun hv j hj => ?_, fun hv => ?_⟩⟩
  · rw [← fix_conj_simple]
    have h1 : t * cs.simple j * t⁻¹ ∈ ncPar cs w := by
      rw [ht, show t⁻¹ * (t * cs.simple j * t⁻¹) * t = cs.simple j by group]
      exact F16.Glue.simple_mem_parabolic cs hj
    exact (mem_fixSp' cs _ _).mp (h1 ((mem_fixSp' cs _ _).mpr hv))
  · exact para_fix cs hv ((ht w).mp (le_refl (fixSp cs w)))

open private distinct_word_fixed_iff from Library.Steps.P2l7w in
/-- The type of a product of distinct simple reflections. -/
theorem IsT_word {r : List B} (hr : r.Nodup) (t : W) : IsT cs t {i | i ∈ r} (t * cs.wordProd r * t⁻¹) := by
  have h0 : ∀ v, σ (cs.wordProd r) v = v ↔ ∀ j ∈ r, Bf (F16.simpleRoot j) v = 0 := by
    intro v
    have h1 : ∀ i, σ (cs.simple i) v = v ↔ Bf (F16.simpleRoot i) v = 0 := by
      intro i
      have := fix_conj_simple cs 1 i v
      rwa [one_mul, inv_one, mul_one, F16.Glue.geometricRepresentation_one_apply] at this
    rw [← mem_fixSp', distinct_word_fixed_iff cs r hr v]
    exact forall_congr' fun j => forall_congr' fun _ => by rw [mem_fixSp', h1]
  intro v
  have h2 : σ (t * cs.wordProd r * t⁻¹) v = v ↔ σ (cs.wordProd r) (σ t⁻¹ v) = σ t⁻¹ v := by
    rw [← (F16.Glue.geometricRepresentation_apply_injective cs t⁻¹).eq_iff]
    simp only [← F16.Glue.geometricRepresentation_mul_apply]
    rw [show t⁻¹ * (t * cs.wordProd r * t⁻¹) = cs.wordProd r * t⁻¹ by group]
  rw [h2, h0]
  refine forall_congr' fun j => forall_congr' fun _ => ?_
  rw [form_inv']

end TY
end JALL

/-! ## Part 11 -/
namespace JALL
open PRINTBR Polynomial

section SP
variable {B1 W1 B2 W2 B W : Type} [Group W1] [Group W2] [Group W] {M1 : CoxeterMatrix B1} {M2 : CoxeterMatrix B2} {M : CoxeterMatrix B}
  {cs1 : CoxeterSystem M1 W1} {cs2 : CoxeterSystem M2 W2} {cs : CoxeterSystem M W}
  {ι1 : B1 → B} {φ1 : W1 →* W} {ι2 : B2 → B} {φ2 : W2 →* W}

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm M

theorem cross_form (h : ∀ i j, M (ι1 i) (ι2 j) = 2) (u : B1 →₀ ℝ) (v : B2 →₀ ℝ) : Bf (lm ι1 u) (lm ι2 v) = 0 := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u1 u2 h1 h2 => rw [map_add (lm ι1) u1 u2, LinearMap.BilinForm.add_left, h1, h2, add_zero]
  | single k a =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v1 v2 h1 h2 => rw [map_add (lm ι2) v1 v2, LinearMap.BilinForm.add_right, h1, h2, add_zero]
    | single l b =>
      unfold lm
      rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, F16.Glue.geometricForm_single_single, h]
      simp

theorem CEmb.cross_act (E1 : CEmb cs1 cs ι1 φ1) (h : ∀ i j, M (ι1 i) (ι2 j) = 2) (x : W1) (v : B2 →₀ ℝ) : σ (φ1 x) (lm ι2 v) = lm ι2 v := by
  refine cs1.simple_induction (p := fun x => σ (φ1 x) (lm ι2 v) = lm ι2 v) x ?_ ?_ ?_
  · intro i
    rw [E1.simple, F16.Glue.geometricRepresentation_simple_apply, ← lm_simple ι1, cross_form h]; simp
  · rw [map_one, F16.Glue.geometricRepresentation_one_apply]
  · intro a b ha hb
    rw [map_mul, F16.Glue.geometricRepresentation_mul_apply, hb, ha]

variable (cs) in
theorem rep_ext {a b : W} (h : ∀ i, σ a (F16.simpleRoot i) = σ b (F16.simpleRoot i)) : a = b := by
  apply F16.Glue.geometricRepresentation_injective cs
  refine Finsupp.lhom_ext fun i r => ?_
  have e : (Finsupp.single i r : B →₀ ℝ) = r • F16.simpleRoot i := by simp [F16.simpleRoot]
  rw [e, map_smul, map_smul, h]

/-- Two embeddings with no bond between them whose index sets cover `B`. -/
structure Sp (cs1 : CoxeterSystem M1 W1) (cs2 : CoxeterSystem M2 W2) (cs : CoxeterSystem M W) (ι1 : B1 → B) (φ1 : W1 →* W) (ι2 : B2 → B)
    (φ2 : W2 →* W) : Prop where
  e1 : CEmb cs1 cs ι1 φ1
  e2 : CEmb cs2 cs ι2 φ2
  cross : ∀ i j, M (ι1 i) (ι2 j) = 2
  cover : ∀ b, (∃ i, ι1 i = b) ∨ ∃ j, ι2 j = b

variable (S : Sp cs1 cs2 cs ι1 φ1 ι2 φ2)
include S

theorem Sp.symm : Sp cs2 cs1 cs ι2 φ2 ι1 φ1 := ⟨S.e2, S.e1, fun i j => by rw [M.symmetric]; exact S.cross j i, fun b => (S.cover b).symm⟩

theorem Sp.a1 (x : W1) (v : B2 →₀ ℝ) : σ (φ1 x) (lm ι2 v) = lm ι2 v := S.e1.cross_act S.cross x v
theorem Sp.a2 (y : W2) (u : B1 →₀ ℝ) : σ (φ2 y) (lm ι1 u) = lm ι1 u := S.symm.a1 y u

theorem Sp.comm (x : W1) (y : W2) : φ1 x * φ2 y = φ2 y * φ1 x := by
  refine rep_ext cs fun b => ?_
  rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply]
  rcases S.cover b with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rw [← lm_simple ι1, S.a2, S.e1.act, S.a2]
  · rw [← lm_simple ι2, S.a1, S.e2.act, S.a1]

theorem Sp.surj (g : W) : ∃ x y, φ1 x * φ2 y = g := by
  refine cs.simple_induction (p := fun g => ∃ x y, φ1 x * φ2 y = g) g ?_ ⟨1, 1, by simp⟩ ?_
  · intro b
    rcases S.cover b with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨cs1.simple i, 1, by rw [map_one, mul_one, S.e1.simple]⟩
    · exact ⟨1, cs2.simple j, by rw [map_one, one_mul, S.e2.simple]⟩
  · rintro _ _ ⟨x, y, rfl⟩ ⟨x', y', rfl⟩
    refine ⟨x * x', y * y', ?_⟩
    rw [map_mul, map_mul]
    calc φ1 x * φ1 x' * (φ2 y * φ2 y') = φ1 x * (φ1 x' * φ2 y) * φ2 y' := by group
      _ = φ1 x * (φ2 y * φ1 x') * φ2 y' := by rw [S.comm]
      _ = _ := by group

theorem Sp.bij : Function.Bijective fun p : W1 × W2 => φ1 p.1 * φ2 p.2 := by
  constructor
  · rintro ⟨x, y⟩ ⟨x', y'⟩ h
    have h' : φ1 x * φ2 y = φ1 x' * φ2 y' := h
    have e : φ1 (x'⁻¹ * x) = φ2 (y' * y⁻¹) := by
      rw [map_mul, map_mul, map_inv, map_inv]
      calc (φ1 x')⁻¹ * φ1 x = (φ1 x')⁻¹ * (φ1 x * φ2 y) * (φ2 y)⁻¹ := by group
        _ = (φ1 x')⁻¹ * (φ1 x' * φ2 y') * (φ2 y)⁻¹ := by rw [h']
        _ = _ := by group
    have e1 : φ1 (x'⁻¹ * x) = 1 := by
      refine rep_ext cs fun b => ?_
      rw [F16.Glue.geometricRepresentation_one_apply]
      rcases S.cover b with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · rw [e, ← lm_simple ι1, S.a2]
      · rw [← lm_simple ι2, S.a1]
    have e2 := e1.symm.trans e
    have h1 := S.e1.hom_inj (e1.trans (map_one φ1).symm)
    have h2 := S.e2.hom_inj (e2.symm.trans (map_one φ2).symm)
    rw [inv_mul_eq_one] at h1
    rw [mul_inv_eq_one] at h2
    rw [h1, h2]
  · intro g
    obtain ⟨x, y, h⟩ := S.surj g
    exact ⟨(x, y), h⟩

variable [Finite W] [Finite W1] [Finite W2] [Fintype B] [Fintype B1] [Fintype B2]

omit [Finite W1] [Finite W2] [Fintype B1] [Fintype B2] in
/-- The fixed space of a product is the intersection of the fixed spaces. -/
theorem Sp.fix (x : W1) (y : W2) (v : B →₀ ℝ) : σ (φ1 x * φ2 y) v = v ↔ σ (φ1 x) v = v ∧ σ (φ2 y) v = v := by
  constructor
  · intro h
    rw [F16.Glue.geometricRepresentation_mul_apply] at h
    have h1 : σ (φ2 y) v = σ (φ1 x)⁻¹ v := by
      have := congrArg (σ (φ1 x)⁻¹) h
      rwa [F16.Glue.geometricRepresentation_inv_apply_apply] at this
    have hd : ∀ b, Bf (F16.simpleRoot b) (σ (φ2 y) v - v) = 0 := by
      intro b
      rw [map_sub, sub_eq_zero]
      rcases S.cover b with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · rw [← F16.Glue.geometricForm_geometricRepresentation cs (φ2 y) (F16.simpleRoot (ι1 i)) v]
        conv_rhs => rw [← lm_simple ι1, S.a2, lm_simple]
      · rw [h1, ← map_inv, ← F16.Glue.geometricForm_geometricRepresentation cs (φ1 x⁻¹) (F16.simpleRoot (ι2 j)) v]
        conv_rhs => rw [← lm_simple ι2, S.a1, lm_simple]
    have hz : σ (φ2 y) v - v = 0 := by
      by_contra hne
      have hpos := F16.Glue.geometricForm_pos cs _ hne
      rw [P2HITKAux.expand_form, Finset.sum_eq_zero (fun b _ => by rw [hd b, mul_zero])] at hpos
      exact lt_irrefl _ hpos
    have h2 := sub_eq_zero.mp hz
    exact ⟨by rw [h2] at h; exact h, h2⟩
  · rintro ⟨h1, h2⟩
    rw [F16.Glue.geometricRepresentation_mul_apply, h2, h1]

omit [Finite W1] [Finite W2] [Fintype B1] [Fintype B2] in
theorem Sp.len (x : W1) (y : W2) : reflLen cs (φ1 x * φ2 y) = reflLen cs (φ1 x) + reflLen cs (φ2 y) := by
  have h1 : fixSp cs (φ1 x * φ2 y) = fixSp cs (φ1 x) ⊓ fixSp cs (φ2 y) := by
    ext v
    rw [Submodule.mem_inf, mem_fixSp', mem_fixSp', mem_fixSp']
    exact S.fix x y v
  have h2 : fixSp cs (φ1 x) ⊔ fixSp cs (φ2 y) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    induction v using Finsupp.induction_linear with
    | zero => exact Submodule.zero_mem _
    | add u w hu hw => exact Submodule.add_mem _ (hu trivial) (hw trivial)
    | single b a =>
      have e : (Finsupp.single b a : B →₀ ℝ) = a • F16.simpleRoot b := by simp [F16.simpleRoot]
      rw [e]
      refine Submodule.smul_mem _ _ ?_
      rcases S.cover b with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · refine Submodule.mem_sup_right ((mem_fixSp' cs _ _).mpr ?_)
        rw [← lm_simple ι1, S.a2]
      · refine Submodule.mem_sup_left ((mem_fixSp' cs _ _).mpr ?_)
        rw [← lm_simple ι2, S.a1]
  have hd := Submodule.finrank_sup_add_finrank_inf_eq (fixSp cs (φ1 x)) (fixSp cs (φ2 y))
  rw [h2, ← h1, finrank_top, Module.finrank_finsupp_self] at hd
  have c1 := carter_dim cs (φ1 x)
  have c2 := carter_dim cs (φ2 y)
  have c3 := carter_dim cs (φ1 x * φ2 y)
  omega

omit [Finite W1] [Finite W2] [Fintype B1] [Fintype B2] in
theorem Sp.prod2 : Prod2 (reflLen cs) φ1 φ2 := ⟨S.bij, S.comm, S.len⟩

/-- The second factor does not change `θ` at the first factor. -/
theorem Sp.theta1 (u x : W1) (y : W2) : theta (Ph cs) (φ1 u) (φ1 x * φ2 y) = theta (Ph cs) (φ1 u) (φ1 x) := by
  unfold JALL.theta
  congr 1
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [S.e1.Ph_img] at hb
  obtain ⟨b', -, rfl⟩ := Finset.mem_image.mp hb
  unfold JALL.rho
  congr 3
  ext c
  rw [mem_orb, mem_orb]
  refine exists_congr fun k => ?_
  have h1 : (φ1 x * φ2 y) ^ k = φ1 x ^ k * φ2 y ^ k := Commute.mul_zpow (S.comm x y) k
  have h2 : φ2 y ^ k • S.e1.rt b' = S.e1.rt b' := by
    rw [← map_zpow]
    exact Subtype.ext (S.a2 (y ^ k) b'.1)
  rw [h1, mul_smul, h2]

omit S [Finite W2] [Fintype B2] in
/-- The type of the image under an embedding. -/
theorem CEmb.isT (E : CEmb cs1 cs ι1 φ1) {t x : W1} {J : Set B1} (h : IsT cs1 t J x) : IsT cs (φ1 t) (ι1 '' J) (φ1 x) := by
  intro v
  constructor
  · rintro hv _ ⟨i, hi, rfl⟩
    have h1 : (⟨F16.CoxeterSystem.geometricRepresentation cs1 t (F16.simpleRoot i), t, i, rfl⟩ : Rt cs1) ∈ Ph cs1 x :=
      (mem_Ph cs1).mpr fun w hw => (h w).mp hw i hi
    have h2 := (mem_Ph cs).mp ((E.mem_rt x _).mpr h1) v hv
    have h3 : (E.rt ⟨F16.CoxeterSystem.geometricRepresentation cs1 t (F16.simpleRoot i), t, i, rfl⟩).1 = σ (φ1 t) (F16.simpleRoot (ι1 i)) := by
      rw [← lm_simple, E.act]; rfl
    rw [h3] at h2; exact h2
  · intro hv
    refine para_fix cs hv ?_
    obtain ⟨y, hy1, hy2⟩ := exists_wall cs1 J
    have h1 : t⁻¹ * x * t ∈ F16.parabolic cs1 J := by
      have h2 : F16.CoxeterSystem.geometricRepresentation cs1 x (F16.CoxeterSystem.geometricRepresentation cs1 t y) = F16.CoxeterSystem.geometricRepresentation cs1 t y :=
        (h _).mpr fun j hj => by rw [F16.Glue.geometricForm_geometricRepresentation]; exact (hy2 j).mpr hj
      have h3 := P2PARABAux.stab_dom cs1 y hy1 _ (t⁻¹ * x * t) rfl (by
        rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, h2, F16.Glue.geometricRepresentation_inv_apply_apply])
      rwa [show {i | F16.CoxeterMatrix.geometricForm M1 (F16.simpleRoot i) y = 0} = J from Set.ext fun i => hy2 i] at h3
    have h4 : F16.parabolic cs1 J ≤ (F16.parabolic cs (ι1 '' J)).comap φ1 := by
      rw [F16.Glue.parabolic_le_iff]
      intro i hi
      rw [Subgroup.mem_comap, E.simple]
      exact F16.Glue.simple_mem_parabolic cs ⟨i, hi, rfl⟩
    have h5 := h4 h1
    rw [Subgroup.mem_comap, map_mul, map_mul, map_inv] at h5
    exact h5

/-- A function on types that is multiplicative gives a function on `W` that is multiplicative over the two factors. -/
theorem Sp.onW {f : TypeFn} (hf : IsMult f) (x : W1) (y : W2) : onW cs f (φ1 x * φ2 y) = onW cs f (φ1 x) * onW cs f (φ2 y) := by
  obtain ⟨t1, J1, h1⟩ := exists_IsT cs1 x
  obtain ⟨t2, J2, h2⟩ := exists_IsT cs2 y
  have k1 := S.e1.isT h1
  have k2 := S.e2.isT h2
  set I1 := ι1 '' J1 with hI1
  set I2 := ι2 '' J2 with hI2
  have k3 : IsT cs (φ1 t1 * φ2 t2) (I1 ∪ I2) (φ1 x * φ2 y) := by
    intro v
    rw [S.fix, k1 v, k2 v]
    have b1 : ∀ j ∈ I1, σ (φ1 t1 * φ2 t2) (F16.simpleRoot j) = σ (φ1 t1) (F16.simpleRoot j) := by
      rintro _ ⟨i, -, rfl⟩
      rw [F16.Glue.geometricRepresentation_mul_apply, ← lm_simple ι1, S.a2]
    have b2 : ∀ j ∈ I2, σ (φ1 t1 * φ2 t2) (F16.simpleRoot j) = σ (φ2 t2) (F16.simpleRoot j) := by
      rintro _ ⟨i, -, rfl⟩
      rw [S.comm, F16.Glue.geometricRepresentation_mul_apply, ← lm_simple ι2, S.a1]
    constructor
    · rintro ⟨h1, h2⟩ j (hj | hj)
      · rw [b1 j hj]; exact h1 j hj
      · rw [b2 j hj]; exact h2 j hj
    · intro h
      exact ⟨fun j hj => by rw [← b1 j hj]; exact h j (Or.inl hj), fun j hj => by rw [← b2 j hj]; exact h j (Or.inr hj)⟩
  have disj : ∀ j, j ∈ I1 → j ∉ I2 := by
    rintro _ ⟨i, -, rfl⟩ ⟨j, -, h⟩
    have := S.cross i j
    rw [h, M.diagonal] at this
    exact absurd this (by norm_num)
  rw [onW_eq cs hf k1.typeOf, onW_eq cs hf k2.typeOf, onW_eq cs hf k3.typeOf]
  have hm := hf.mul (F13.restrictMatrix M (I1 ∪ I2)) {j | j.1 ∈ I1} (finK cs _) (by
    rintro ⟨i, hi'⟩ hi ⟨j, hj⟩ hj'
    have hj2 : j ∈ I2 := hj.resolve_left hj'
    obtain ⟨i, -, rfl⟩ := hi
    obtain ⟨j, -, rfl⟩ := hj2
    exact S.cross i j)
  rw [hm]
  congr 1
  · let e : I1 ≃ ({j | j.1 ∈ I1} : Set ↥(I1 ∪ I2)) :=
      ⟨fun j => ⟨⟨j.1, Or.inl j.2⟩, j.2⟩, fun j => ⟨j.1.1, j.2⟩, fun _ => rfl, fun _ => rfl⟩
    exact hf.iso e _ _ (finK cs _) fun _ _ => rfl
  · let e : I2 ≃ ({j | j.1 ∈ I1}ᶜ : Set ↥(I1 ∪ I2)) :=
      ⟨fun j => ⟨⟨j.1, Or.inr j.2⟩, fun h => disj _ h j.2⟩, fun j => ⟨j.1.1, j.1.2.resolve_left j.2⟩, fun _ => rfl, fun _ => rfl⟩
    exact hf.iso e _ _ (finK cs _) fun _ _ => rfl

omit S in
/-- The two parts of a split index set. -/
theorem sp_of_split (cs : CoxeterSystem M W) (K : Set B) (h : ∀ i ∈ K, ∀ j ∉ K, M i j = 2) :
    Sp (F13.restrictMatrix M K).toCoxeterSystem (F13.restrictMatrix M Kᶜ).toCoxeterSystem cs Subtype.val (F13.Para.psi cs K) Subtype.val (F13.Para.psi cs Kᶜ) :=
  ⟨kEmb cs K, kEmb cs Kᶜ, fun i j => h i.1 i.2 j.1 j.2, fun b => by
    by_cases hb : b ∈ K
    · exact Or.inl ⟨⟨b, hb⟩, rfl⟩
    · exact Or.inr ⟨⟨b, hb⟩, rfl⟩⟩

end SP
end JALL

/-! ## Part 12 -/
namespace JALL
open PRINTBR Polynomial

section Cl
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ℓ : G → ℕ}

theorem Exp_cls (hc : Cls ℓ) {η : G → ℝ} (h : Cls η) : Cls (Exp ℓ η) := by
  intro g w
  unfold Exp tow
  exact Finset.sum_congr rfl fun i _ => by have e := npow_cls hc h (i + 0) g w; simp only [e]

theorem Exp_one (hℓ : IsLen ℓ) {η : G → ℝ} (h : η 1 = 0) : Exp ℓ η 1 = 1 := by
  rw [Exp_trunc hℓ h, hℓ.one]
  simp [npow, unitFn]

/-- The power at `z` uses only the values on `NC`. -/
theorem rpow_congr {NC : Set G} (hD : Down ℓ NC) {F H : G → ℝ} (h : ∀ x ∈ NC, F x = H x) (s : ℝ) : ∀ z ∈ NC, rpow ℓ F s z = rpow ℓ H s z := by
  have hn : ∀ (j : ℕ), ∀ z ∈ NC, npow ℓ (fun v => F v - unitFn v) j z = npow ℓ (fun v => H v - unitFn v) j z := by
    intro j
    induction j with
    | zero => intro z _; rfl
    | succ j ih =>
      intro z hz
      exact conv_congr fun u hu => ⟨by rw [h u (hD z hz u hu).1], ih _ (hD z hz u hu).2⟩
  intro z hz
  unfold rpow
  exact Finset.sum_congr rfl fun j _ => by rw [hn j z hz]

end Cl

/-! ### Families of functions on all finite Coxeter groups -/

/-- A family of functions, one on each finite Coxeter group. -/
def Fam : Type 1 := ∀ (B W : Type) [Group W] [Finite W] (M : CoxeterMatrix B) (_ : CoxeterSystem M W), W → ℝ

/-- The four properties that make a family come from a multiplicative function on types. -/
structure Good (H : Fam) : Prop where
  cls : ∀ {B W : Type} [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W), Cls (H B W M cs)
  one : ∀ {B W : Type} [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W), H B W M cs 1 = 1
  nat : ∀ {B' W' B W : Type} [Group W'] [Finite W'] [Group W] [Finite W] {M' : CoxeterMatrix B'} {M : CoxeterMatrix B} {cs' : CoxeterSystem M' W'}
    {cs : CoxeterSystem M W} {ι : B' → B} {φ : W' →* W}, CEmb cs' cs ι φ → ∀ l : List B', P2BJVP.IsStdWord l →
    H B W M cs (φ (cs'.wordProd l)) = H B' W' M' cs' (cs'.wordProd l)
  mul : ∀ {B1 W1 B2 W2 B W : Type} [Group W1] [Finite W1] [Group W2] [Finite W2] [Group W] [Finite W] {M1 : CoxeterMatrix B1} {M2 : CoxeterMatrix B2}
    {M : CoxeterMatrix B} {cs1 : CoxeterSystem M1 W1} {cs2 : CoxeterSystem M2 W2} {cs : CoxeterSystem M W} {ι1 : B1 → B} {φ1 : W1 →* W}
    {ι2 : B2 → B} {φ2 : W2 →* W}, Sp cs1 cs2 cs ι1 φ1 ι2 φ2 → ∀ x y, H B W M cs (φ1 x * φ2 y) = H B W M cs (φ1 x) * H B W M cs (φ2 y)

/-- A standard word: each index once. -/
theorem exists_std (B : Type) [Finite B] : ∃ l : List B, P2BJVP.IsStdWord l := by
  classical
  have := Fintype.ofFinite B
  exact ⟨Finset.univ.toList, Finset.nodup_toList _, fun i => by simp⟩

theorem fin_ix {B : Type} {M : CoxeterMatrix B} (h : Finite M.Group) : Finite B := F16.Glue.finite_index M.toCoxeterSystem

open Classical in
/-- The function on types of a family: the value at a Coxeter element of the Coxeter group of the matrix. -/
noncomputable def typF (H : Fam) : TypeFn := fun B M =>
  if h : Finite M.Group then
    haveI := fin_ix h
    H B M.Group M M.toCoxeterSystem (M.toCoxeterSystem.wordProd (exists_std B).choose) else 1

/-- An injective map of index sets that keeps the matrix extends to an embedding. -/
theorem exists_emb {B' W' B W : Type} [Group W'] [Group W] {M' : CoxeterMatrix B'} {M : CoxeterMatrix B} (cs' : CoxeterSystem M' W') (cs : CoxeterSystem M W)
    (ι : B' → B) (h1 : Function.Injective ι) (h2 : ∀ i j, M (ι i) (ι j) = M' i j) : ∃ φ : W' →* W, CEmb cs' cs ι φ := by
  have hl : M'.IsLiftable fun i => cs.simple (ι i) := fun i j => by rw [← h2]; exact cs.simple_mul_simple_pow _ _
  exact ⟨cs'.lift ⟨_, hl⟩, h1, h2, fun i => cs'.lift_apply_simple hl i⟩

section Typ
variable {H : Fam} (hH : Good H) {B W : Type} [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

include cs in
theorem fin_grp : Finite M.Group := by
  obtain ⟨φ, E⟩ := exists_emb M.toCoxeterSystem cs id Function.injective_id fun _ _ => rfl
  exact Finite.of_injective _ E.hom_inj

include hH

theorem typF_eq [Fintype B] {l : List B} (hl : P2BJVP.IsStdWord l) : typF H B M = H B W M cs (cs.wordProd l) := by
  classical
  have hf : Finite M.Group := fin_grp cs
  have hB : Finite B := fin_ix hf
  unfold typF
  rw [dif_pos hf]
  obtain ⟨φ, E⟩ := exists_emb M.toCoxeterSystem cs id Function.injective_id fun _ _ => rfl
  have h0 := (exists_std B).choose_spec
  rw [← hH.nat E _ h0, E.word, List.map_id]
  obtain ⟨g, hg⟩ := isConj_iff.mp (cox_conj cs h0 hl)
  rw [← hg, hH.cls cs]

/-- The function on types of a good family is multiplicative. -/
theorem typF_mult : IsMult (typF H) where
  empty B _ M := by
    unfold typF
    split_ifs with h
    · haveI := fin_ix h
      have : (exists_std B).choose = [] := by
        cases hx : (exists_std B).choose with
        | nil => rfl
        | cons a _ => exact isEmptyElim a
      rw [this, CoxeterSystem.wordProd_nil, hH.one]
    · rfl
  iso {B B'} e M M' hf hM := by
    classical
    obtain ⟨φ, E⟩ := exists_emb M'.toCoxeterSystem M.toCoxeterSystem e.symm e.symm.injective fun i j => by
      have := hM (e.symm i) (e.symm j); simpa using this.symm
    have hf' : Finite M'.Group := Finite.of_injective _ E.hom_inj
    have hB := fin_ix hf
    have hB' := fin_ix hf'
    haveI := Fintype.ofFinite B
    haveI := Fintype.ofFinite B'
    obtain ⟨l, hl⟩ := exists_std B'
    rw [typF_eq hH M'.toCoxeterSystem hl, ← hH.nat E l hl, E.word]
    symm
    refine typF_eq hH M.toCoxeterSystem ⟨hl.1.map e.symm.injective, fun i => ?_⟩
    exact List.mem_map.mpr ⟨e i, hl.2 _, by simp⟩
  mul {B} M K hf hM := by
    classical
    have hB := fin_ix hf
    haveI := Fintype.ofFinite B
    have S := sp_of_split M.toCoxeterSystem K hM
    haveI f1 := finK M.toCoxeterSystem K
    haveI f2 := finK M.toCoxeterSystem Kᶜ
    obtain ⟨l1, h1⟩ := exists_std K
    obtain ⟨l2, h2⟩ := exists_std ↥Kᶜ
    have hl : P2BJVP.IsStdWord (l1.map Subtype.val ++ l2.map Subtype.val) := by
      constructor
      · rw [List.nodup_append]
        refine ⟨h1.1.map Subtype.val_injective, h2.1.map Subtype.val_injective, ?_⟩
        rintro a ha b hb rfl
        obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
        obtain ⟨y, -, hy⟩ := List.mem_map.mp hb
        exact y.2 (hy ▸ x.2)
      · intro i
        rw [List.mem_append]
        by_cases hi : i ∈ K
        · exact Or.inl (List.mem_map.mpr ⟨⟨i, hi⟩, h1.2 _, rfl⟩)
        · exact Or.inr (List.mem_map.mpr ⟨⟨i, hi⟩, h2.2 _, rfl⟩)
    rw [typF_eq hH M.toCoxeterSystem hl, CoxeterSystem.wordProd_append, ← S.e1.word, ← S.e2.word, hH.mul S, hH.nat S.e1 l1 h1, hH.nat S.e2 l2 h2,
      typF_eq hH (F13.restrictMatrix M K).toCoxeterSystem h1, typF_eq hH (F13.restrictMatrix M Kᶜ).toCoxeterSystem h2]

/-- Below a Coxeter element, the function on `W` of the type function of a good family is the family. -/
theorem onW_typF [Fintype B] [DecidableEq B] {l : List B} (hl : P2BJVP.IsStdWord l) {w : W} (hw : w ∈ NCs cs (cs.wordProd l)) :
    onW cs (typF H) w = H B W M cs w := by
  classical
  obtain ⟨t, r, hr, rfl, -⟩ := frameNC cs hl hw
  rw [onW_eq cs (typF_mult hH) (IsT_word cs hr t).typeOf, hH.cls cs]
  set K : Set B := {i | i ∈ r} with hK
  haveI := finK cs K
  obtain ⟨r', hr'⟩ := F13.Para.exists_lift_list K r fun i hi => hi
  have hstd : P2BJVP.IsStdWord r' := by
    refine ⟨List.Nodup.of_map Subtype.val (by rw [hr']; exact hr), fun i => ?_⟩
    have h1 : i.1 ∈ r'.map Subtype.val := by rw [hr']; exact i.2
    obtain ⟨j, hj, h2⟩ := List.mem_map.mp h1
    rwa [← Subtype.ext h2]
  rw [typF_eq hH (F13.restrictMatrix M K).toCoxeterSystem hstd, ← hH.nat (kEmb cs K) r' hstd, (kEmb cs K).word, hr']

end Typ

/-! ### The two families `α` and `ω` -/

open Classical in
/-- The family `α`. -/
noncomputable def alphaH (f : TypeFn) (a : ℝ) : Fam := fun B W _ _ M cs =>
  letI := Fintype.ofFinite W
  alphaF cs (onW cs f) a

open Classical in
/-- The family `ω`. -/
noncomputable def omegaH (f : TypeFn) (a : ℝ) : Fam := fun B W _ _ M cs =>
  letI := Fintype.ofFinite W
  omegaF cs (onW cs f) a

section Goods
variable {f : TypeFn} (hf : IsMult f)
include hf

theorem onW_one {B W : Type} [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) : onW cs f 1 = 1 := by
  haveI := F16.Glue.finite_index cs
  haveI := Fintype.ofFinite B
  have h := (IsT_word cs List.nodup_nil 1).typeOf
  rw [cs.wordProd_nil, one_mul, inv_one, one_mul] at h
  rw [onW_eq cs hf h]
  haveI : IsEmpty ({i | i ∈ ([] : List B)} : Set B) := ⟨fun i => by simpa using i.2⟩
  exact hf.empty _ _

theorem onW_nat {B' W' B W : Type} [Group W'] [Finite W'] [Group W] [Finite W] {M' : CoxeterMatrix B'} {M : CoxeterMatrix B} {cs' : CoxeterSystem M' W'}
    {cs : CoxeterSystem M W} {ι : B' → B} {φ : W' →* W} (E : CEmb cs' cs ι φ) (x : W') : onW cs f (φ x) = onW cs' f x := by
  haveI := F16.Glue.finite_index cs
  haveI := Fintype.ofFinite B
  haveI := F16.Glue.finite_index cs'
  haveI := Fintype.ofFinite B'
  obtain ⟨t, J, h⟩ := exists_IsT cs' x
  rw [onW_eq cs hf (E.isT h).typeOf, onW_eq cs' hf h.typeOf]
  exact hf.iso (Equiv.Set.image ι J E.inj) _ _ (finK cs' J) fun i j => E.mat i.1 j.1

theorem kappa_one {B W : Type} [Group W] [Fintype W] [DecidableEq W] [Fintype B] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) :
    logF (reflLen cs) (onW cs f) 1 = 0 := (powP_flow (isLen cs) _ (onW_one hf cs)).gen_one

theorem good_alpha (a : ℝ) : Good (alphaH f a) where
  cls {B W} _ _ {M} cs := by
    classical
    haveI := F16.Glue.finite_index cs
    haveI := Fintype.ofFinite B
    letI := Fintype.ofFinite W
    intro g w
    show (Af _ _ _ _).eval a = (Af _ _ _ _).eval a
    rw [Af_cls (lenCls cs) (theta_conj (Ph_conj cs)) (logF_cls (isLen cs) (lenCls cs) _ (onW_one hf cs) (onW_cls cs hf)) _ w rfl g]
  one {B W} _ _ {M} cs := by
    classical
    haveI := F16.Glue.finite_index cs
    haveI := Fintype.ofFinite B
    letI := Fintype.ofFinite W
    show (Af _ _ _ _).eval a = 1
    rw [Af_one (isLen cs) _ (kappa_one hf cs), eval_one]
  nat {B' W' B W} _ _ _ _ {M' M cs' cs ι φ} E l hl := by
    classical
    haveI := F16.Glue.finite_index cs
    haveI := Fintype.ofFinite B
    letI := Fintype.ofFinite W
    haveI := F16.Glue.finite_index cs'
    haveI := Fintype.ofFinite B'
    letI := Fintype.ofFinite W'
    have E0 := E.emb0 (cs'.wordProd l)
    show (Af _ _ _ _).eval a = (Af _ _ _ _).eval a
    rw [E0.Af E.theta (E0.logF fun x _ => onW_nat hf E x) _ _ rfl (one_NC cs' _)]
  mul {B1 W1 B2 W2 B W} _ _ _ _ _ _ {M1 M2 M cs1 cs2 cs ι1 φ1 ι2 φ2} S x y := by
    classical
    haveI := F16.Glue.finite_index cs
    haveI := Fintype.ofFinite B
    letI := Fintype.ofFinite W
    haveI := F16.Glue.finite_index cs1
    haveI := Fintype.ofFinite B1
    letI := Fintype.ofFinite W1
    haveI := F16.Glue.finite_index cs2
    haveI := Fintype.ofFinite B2
    letI := Fintype.ofFinite W2
    show (Af _ _ _ _).eval a = (Af _ _ _ _).eval a * (Af _ _ _ _).eval a
    rw [S.prod2.Af (isLen cs) S.theta1 (fun v x y => by rw [S.comm]; exact S.symm.theta1 v y x) (kappa_one hf cs)
      (fun x y hx hy => S.prod2.logF (isLen cs) (onW_one hf cs) (S.onW hf) hx hy) x y, eval_mul]

theorem good_omega (a : ℝ) : Good (omegaH f a) where
  cls {B W} _ _ {M} cs := by
    classical
    haveI := F16.Glue.finite_index cs
    haveI := Fintype.ofFinite B
    letI := Fintype.ofFinite W
    intro g w
    show (Exp _ _ _).eval 1 = (Exp _ _ _).eval 1
    rw [Exp_cls (lenCls cs) (fun g w => by
      rw [Kf_cls (lenCls cs) (theta_conj (Ph_conj cs)) (logF_cls (isLen cs) (lenCls cs) _ (onW_one hf cs) (onW_cls cs hf)) _ w rfl g]) g w]
  one {B W} _ _ {M} cs := by
    classical
    haveI := F16.Glue.finite_index cs
    haveI := Fintype.ofFinite B
    letI := Fintype.ofFinite W
    show (Exp _ _ _).eval 1 = 1
    rw [Exp_one (isLen cs) (by rw [Kf_one (isLen cs) _ (kappa_one hf cs), eval_zero]), eval_one]
  nat {B' W' B W} _ _ _ _ {M' M cs' cs ι φ} E l hl := by
    classical
    haveI := F16.Glue.finite_index cs
    haveI := Fintype.ofFinite B
    letI := Fintype.ofFinite W
    haveI := F16.Glue.finite_index cs'
    haveI := Fintype.ofFinite B'
    letI := Fintype.ofFinite W'
    have E0 := E.emb0 (cs'.wordProd l)
    show (Exp _ _ _).eval 1 = (Exp _ _ _).eval 1
    rw [E0.Expn (κ' := fun v => (Kf (reflLen cs') (theta (Ph cs')) (logF (reflLen cs') (onW cs' f)) v).eval a) (isLen cs) (isLen cs') (by rw [Kf_one (isLen cs) _ (kappa_one hf cs), eval_zero]) (by rw [Kf_one (isLen cs') _ (kappa_one hf cs'), eval_zero])
      (fun x hx => by rw [E0.Kf E.theta (E0.logF fun x _ => onW_nat hf E x) _ x rfl hx]) _ (one_NC cs' _)]
  mul {B1 W1 B2 W2 B W} _ _ _ _ _ _ {M1 M2 M cs1 cs2 cs ι1 φ1 ι2 φ2} S x y := by
    classical
    haveI := F16.Glue.finite_index cs
    haveI := Fintype.ofFinite B
    letI := Fintype.ofFinite W
    haveI := F16.Glue.finite_index cs1
    haveI := Fintype.ofFinite B1
    letI := Fintype.ofFinite W1
    haveI := F16.Glue.finite_index cs2
    haveI := Fintype.ofFinite B2
    letI := Fintype.ofFinite W2
    show (Exp _ _ _).eval 1 = (Exp _ _ _).eval 1 * (Exp _ _ _).eval 1
    rw [S.prod2.Expn (isLen cs) (lenCls cs) (by rw [Kf_one (isLen cs) _ (kappa_one hf cs), eval_zero])
      (fun g w => by
        rw [Kf_cls (lenCls cs) (theta_conj (Ph_conj cs)) (logF_cls (isLen cs) (lenCls cs) _ (onW_one hf cs) (onW_cls cs hf)) _ w rfl g])
      (fun x y hx hy => by
        rw [S.prod2.Kf (isLen cs) S.theta1 (fun v x y => by rw [S.comm]; exact S.symm.theta1 v y x)
          (fun x y hx hy => S.prod2.logF (isLen cs) (onW_one hf cs) (S.onW hf) hx hy) _ x y rfl hx hy, eval_zero]) x y, eval_mul]

end Goods

/-- **Statement (J) for all finite types.** For every multiplicative function `χ` on the finite Coxeter types and every real `a` there is ONE pair
of multiplicative functions `α`, `ω` on the finite Coxeter types such that for every irreducible finite Coxeter group `W`, every Coxeter element `c`
(the product of a word `l` with each simple reflection once), `h` the order of `c`, and every real `s`:
`χ^(s + a/h)(c) = (α * ω^s)(c)`, powers and product for the convolution over the reduced factorizations in reflection length. -/
theorem J_all (χ : TypeFn) (hχ : IsMult χ) (a : ℝ) : ∃ α ω : TypeFn, IsMult α ∧ IsMult ω ∧
    ∀ (B W : Type) [Fintype B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W), F16.IsIrreducible M →
      ∀ l : List B, l.Nodup → (∀ i, i ∈ l) → ∀ s : ℝ,
        rpow (reflLen cs) (onW cs χ) (s + a / (orderOf (cs.wordProd l) : ℝ)) (cs.wordProd l) =
          conv (reflLen cs) (onW cs α) (rpow (reflLen cs) (onW cs ω) s) (cs.wordProd l) := by
  classical
  refine ⟨typF (alphaH χ a), typF (omegaH χ a), typF_mult (good_alpha hχ a), typF_mult (good_omega hχ a), ?_⟩
  intro B W i1 i2 i3 i4 M cs hirr l hn hm s
  have hl : P2BJVP.IsStdWord l := ⟨hn, hm⟩
  rw [local_J cs hirr hl (onW cs χ) (onW_one hχ cs) (onW_cls cs hχ) a s]
  have hdown := down cs (cs.wordProd l)
  refine conv_congr fun u hu => ?_
  have hd := hdown _ (one_NC cs _) u hu
  constructor
  · rw [onW_typF (good_alpha hχ a) cs hl hd.1]
    unfold alphaH
    congr!
  · refine rpow_congr hdown (fun x hx => ?_) s _ hd.2
    rw [onW_typF (good_omega hχ a) cs hl hx]
    unfold omegaH
    congr!

end JALL

/-! ## Part 13 -/
namespace JALL
open PRINTBR Polynomial

/-! ### Supplements: the values of a multiplicative function on the irreducible types are free -/

/-- A component of `M`: an irreducible part without a bond to the rest. -/
def IsComp {B : Type} (M : CoxeterMatrix B) (C : Set B) : Prop :=
  F16.IsIrreducible (F13.restrictMatrix M C) ∧ ∀ i ∈ C, ∀ j ∉ C, M i j = 2

/-- The product over the components. -/
noncomputable def prodComp (g : TypeFn) : TypeFn := fun B M => ∏ᶠ (C : Set B) (_ : IsComp M C), g C (F13.restrictMatrix M C)

theorem irr_iso {B B' : Type} (e : B ≃ B') (M : CoxeterMatrix B) (M' : CoxeterMatrix B') (h : ∀ i j, M' (e i) (e j) = M i j) :
    F16.IsIrreducible M' ↔ F16.IsIrreducible M := by
  let E : F16.coxeterGraph M ≃g F16.coxeterGraph M' := ⟨e, by
    intro a b
    unfold F16.coxeterGraph
    rw [SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj, h, h, e.injective.ne_iff]⟩
  unfold F16.IsIrreducible
  exact and_congr e.nonempty_congr.symm E.connected_iff.symm

/-- An irreducible set lies on one side of a split. -/
theorem irr_side {B : Type} (M : CoxeterMatrix B) (C K : Set B) (hC : F16.IsIrreducible (F13.restrictMatrix M C)) (hK : ∀ i ∈ K, ∀ j ∉ K, M i j = 2)
    {x : B} (hx : x ∈ C) (hxK : x ∈ K) : C ⊆ K := by
  intro y hy
  have hr := hC.2.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨p⟩ := hr
  have key : ∀ {a b : C} (_ : (F16.coxeterGraph (F13.restrictMatrix M C)).Walk a b), a.1 ∈ K → b.1 ∈ K := by
    intro a b p
    induction p with
    | nil => exact id
    | cons h _ ih =>
      intro ha
      refine ih ?_
      by_contra hb
      have h' := (SimpleGraph.fromRel_adj _ _ _).mp h
      rcases h'.2 with h1 | h1
      · exact h1 (hK _ ha _ hb)
      · exact h1 ((M.symmetric _ _).trans (hK _ ha _ hb))
  exact key p hxK

/-- `(M|_K)|_{C'}` is isomorphic to `M|_{C'}`. -/
theorem res_res {B : Type} (M : CoxeterMatrix B) (K : Set B) (C : Set K) (i j : C) :
    (F13.restrictMatrix M (Subtype.val '' C)) (Equiv.Set.image Subtype.val C Subtype.val_injective i) (Equiv.Set.image Subtype.val C Subtype.val_injective j) =
      (F13.restrictMatrix (F13.restrictMatrix M K) C) i j := rfl

theorem comp_res {B : Type} (M : CoxeterMatrix B) (K : Set B) (hK : ∀ i ∈ K, ∀ j ∉ K, M i j = 2) (C : Set K) :
    IsComp (F13.restrictMatrix M K) C ↔ IsComp M (Subtype.val '' C) := by
  unfold IsComp
  rw [← irr_iso _ _ _ (res_res M K C)]
  refine and_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
  · rintro _ ⟨i, hi, rfl⟩ j hj
    by_cases hjK : j ∈ K
    · exact h i hi ⟨j, hjK⟩ fun h' => hj ⟨_, h', rfl⟩
    · exact hK _ i.2 _ hjK
  · intro i hi j hj
    refine h _ ⟨i, hi, rfl⟩ j.1 ?_
    rintro ⟨x, hx, hxj⟩
    exact hj (Subtype.ext hxj ▸ hx)

/-- **Free values**: every isomorphism invariant function `g` on the irreducible types extends to a multiplicative function. -/
theorem exists_mult (g : TypeFn) (hg : ∀ {B B' : Type} (e : B ≃ B') (M : CoxeterMatrix B) (M' : CoxeterMatrix B'), (∀ i j, M' (e i) (e j) = M i j) → g B' M' = g B M) :
    ∃ χ : TypeFn, IsMult χ ∧ ∀ (B : Type) (M : CoxeterMatrix B), F16.IsIrreducible M → χ B M = g B M := by
  classical
  have half : ∀ {B : Type} (M : CoxeterMatrix B) (K : Set B), (∀ i ∈ K, ∀ j ∉ K, M i j = 2) →
      prodComp g K (F13.restrictMatrix M K) = ∏ᶠ C ∈ {C : Set B | IsComp M C ∧ C ⊆ K}, g C (F13.restrictMatrix M C) := by
    intro B M K hK
    refine finprod_mem_eq_of_bijOn (s := {C : Set K | IsComp (F13.restrictMatrix M K) C}) (fun C => Subtype.val '' C) ⟨?_, ?_, ?_⟩ ?_
    · intro C hC
      exact ⟨(comp_res M K hK C).mp hC, by rintro _ ⟨x, -, rfl⟩; exact x.2⟩
    · exact (Set.image_injective.mpr Subtype.val_injective).injOn
    · rintro C ⟨hC, hCK⟩
      have e : Subtype.val '' (Subtype.val ⁻¹' C : Set K) = C := by rw [Subtype.image_preimage_coe, Set.inter_eq_right.mpr hCK]
      exact ⟨Subtype.val ⁻¹' C, (comp_res M K hK _).mpr (by rw [e]; exact hC), e⟩
    · intro C _
      exact (hg _ _ _ (res_res M K C)).symm
  refine ⟨prodComp g, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro B _ M
    unfold prodComp
    have hno : ∀ C : Set B, IsComp M C ↔ False := fun C => ⟨fun hC => by obtain ⟨x⟩ := hC.1.1; exact isEmptyElim x.1, False.elim⟩
    simp only [hno, finprod_false, finprod_one]
  · intro B B' e M M' _ h
    symm
    refine finprod_mem_eq_of_bijOn (s := {C : Set B | IsComp M C}) (t := {C : Set B' | IsComp M' C}) (fun C => e '' C) ?_ ?_
    · have hc : ∀ C : Set B, IsComp M C ↔ IsComp M' (e '' C) := by
        intro C
        unfold IsComp
        rw [irr_iso (Equiv.Set.image e C e.injective) (F13.restrictMatrix M C) (F13.restrictMatrix M' (e '' C)) fun i j => h i.1 j.1]
        refine and_congr Iff.rfl ⟨fun hC => ?_, fun hC => ?_⟩
        · rintro _ ⟨i, hi, rfl⟩ j hj
          obtain ⟨j, rfl⟩ := e.surjective j
          rw [h]
          exact hC i hi j fun h' => hj ⟨j, h', rfl⟩
        · intro i hi j hj
          rw [← h]
          refine hC _ ⟨i, hi, rfl⟩ _ ?_
          rintro ⟨x, hx, hxj⟩
          exact hj (e.injective hxj ▸ hx)
      refine ⟨fun C hC => (hc C).mp hC, (Set.image_injective.mpr e.injective).injOn, fun C hC => ?_⟩
      have e1 : e '' (e ⁻¹' C) = C := Set.image_preimage_eq C e.surjective
      exact ⟨e ⁻¹' C, (hc _).mpr (by rw [e1]; exact hC), e1⟩
    · intro C _
      exact (hg (Equiv.Set.image e C e.injective) _ _ fun i j => h i.1 j.1).symm
  · intro B M K hf hK
    haveI := fin_ix hf
    have hK' : ∀ i ∈ Kᶜ, ∀ j ∉ Kᶜ, M i j = 2 := fun i hi j hj => (M.symmetric _ _).trans (hK j (not_not.mp hj) i hi)
    rw [half M K hK, half M Kᶜ hK', ← finprod_mem_union ?_ (Set.toFinite _) (Set.toFinite _)]
    · unfold prodComp
      refine finprod_congr fun C => ?_
      refine finprod_congr_Prop ?_ fun _ => rfl
      refine propext ⟨fun hC => ?_, fun hC => hC.elim And.left And.left⟩
      obtain ⟨x⟩ := hC.1.1
      by_cases hx : x.1 ∈ K
      · exact Or.inl ⟨hC, irr_side M C K hC.1 hK x.2 hx⟩
      · exact Or.inr ⟨hC, irr_side M C Kᶜ hC.1 hK' x.2 hx⟩
    · rw [Set.disjoint_left]
      rintro C ⟨hC, h1⟩ ⟨-, h2⟩
      obtain ⟨x⟩ := hC.1.1
      exact h2 x.2 (h1 x.2)
  · intro B M hM
    have hu : F16.IsIrreducible (F13.restrictMatrix M Set.univ) :=
      (irr_iso (Equiv.Set.univ B).symm M (F13.restrictMatrix M Set.univ) fun _ _ => rfl).mpr hM
    have hs : ∀ C : Set B, IsComp M C ↔ C = Set.univ := by
      intro C
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨x⟩ := h1.1
        exact Set.univ_subset_iff.mp (irr_side M Set.univ C hu h2 (Set.mem_univ x.1) x.2)
      · rintro rfl
        exact ⟨hu, fun i _ j hj => absurd (Set.mem_univ j) hj⟩
    unfold prodComp
    simp only [hs]
    rw [finprod_eq_single _ Set.univ (fun C hC => by simp [hC])]
    simp only [finprod_true]
    exact hg (Equiv.Set.univ B).symm M _ fun _ _ => rfl

/-- The value of the function on `W` at a Coxeter element of `W` is the value at the matrix of `W`. -/
theorem onW_cox {χ : TypeFn} (hχ : IsMult χ) {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    {l : List B} (h1 : l.Nodup) (h2 : ∀ i, i ∈ l) : onW cs χ (cs.wordProd l) = χ B M := by
  have h := (IsT_word cs h1 1).typeOf
  rw [one_mul, inv_one, mul_one] at h
  rw [onW_eq cs hχ h]
  exact hχ.iso (B := B) ⟨fun i => ⟨i, h2 i⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩ M _ (fin_grp cs) fun _ _ => rfl

/-- In (J) the value of `α` at the type of `W` is `χ^(a/h)(c)` (the case `s = 0`). -/
theorem alpha_value {α ω χ : TypeFn} (hα : IsMult α) (hω : IsMult ω) {B W : Type} [Fintype B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {l : List B} (h1 : l.Nodup) (h2 : ∀ i, i ∈ l) {b : ℝ}
    (h : ∀ s : ℝ, rpow (reflLen cs) (onW cs χ) (s + b) (cs.wordProd l) = conv (reflLen cs) (onW cs α) (rpow (reflLen cs) (onW cs ω) s) (cs.wordProd l)) :
    α B M = rpow (reflLen cs) (onW cs χ) b (cs.wordProd l) := by
  have h0 := h 0
  have e : rpow (reflLen cs) (onW cs ω) 0 = unitFn := by
    have := rpow_natCast (isLen cs) (onW cs ω) (onW_one hω cs) 0
    rw [Nat.cast_zero] at this; exact this
  rw [zero_add, e, conv_unit_right (isLen cs), onW_cox hα cs h1 h2] at h0
  exact h0.symm

end JALL

namespace JALL
open PRINTBR Polynomial

/-- statement (J) for all finite types with one pair `α`, `ω`, and the value of `α`. the type of an element exists, the
value `onW` does not depend on the choice of the type, and a Coxeter element of `W` has the type of `W`. the real powers extend the
natural powers and have the addition law. the values of a multiplicative function on the irreducible types are free. -/
def UNIT_FUSSJALL : Prop :=

  (∀ (χ : TypeFn), IsMult χ → ∀ a : ℝ, ∃ α ω : TypeFn, IsMult α ∧ IsMult ω ∧
    ∀ (B W : Type) [Fintype B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W), F16.IsIrreducible M →
      ∀ l : List B, l.Nodup → (∀ i, i ∈ l) →
        (∀ s : ℝ, rpow (reflLen cs) (onW cs χ) (s + a / (orderOf (cs.wordProd l) : ℝ)) (cs.wordProd l) =
          conv (reflLen cs) (onW cs α) (rpow (reflLen cs) (onW cs ω) s) (cs.wordProd l)) ∧
        α B M = rpow (reflLen cs) (onW cs χ) (a / (orderOf (cs.wordProd l) : ℝ)) (cs.wordProd l)) ∧

  (∀ (B W : Type) [Fintype B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (f : TypeFn), IsMult f →
    (∀ w : W, ∃ K : Set B, IsTypeOf cs w K) ∧
    (∀ (w : W) (K : Set B), IsTypeOf cs w K → onW cs f w = f K (F13.restrictMatrix M K)) ∧
    (∀ l : List B, l.Nodup → (∀ i, i ∈ l) → onW cs f (cs.wordProd l) = f B M)) ∧

  (∀ (B W : Type) [Fintype B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (F : W → ℝ), F 1 = 1 →
    (∀ m : ℕ, rpow (reflLen cs) F m = npow (reflLen cs) F m) ∧
    (∀ x y : ℝ, rpow (reflLen cs) F (x + y) = conv (reflLen cs) (rpow (reflLen cs) F x) (rpow (reflLen cs) F y))) ∧

  (∀ g : TypeFn, (∀ {B B' : Type} (e : B ≃ B') (M : CoxeterMatrix B) (M' : CoxeterMatrix B'), (∀ i j, M' (e i) (e j) = M i j) → g B' M' = g B M) →
    ∃ χ : TypeFn, IsMult χ ∧ ∀ (B : Type) (M : CoxeterMatrix B), F16.IsIrreducible M → χ B M = g B M)

theorem unitProof_FUSSJALL : UNIT_FUSSJALL := by
  refine ⟨fun χ hχ a => ?_, ?_, ?_, fun g hg => exists_mult g hg⟩
  · obtain ⟨α, ω, hα, hω, h⟩ := J_all χ hχ a
    refine ⟨α, ω, hα, hω, ?_⟩
    intro B W i1 i2 i3 i4 M cs hirr l hn hm
    exact ⟨h B W M cs hirr l hn hm, alpha_value hα hω cs hn hm (h B W M cs hirr l hn hm)⟩
  · intro B W i1 i2 i3 M cs f hf
    exact ⟨fun w => ⟨_, typ_spec cs w⟩, fun w K hK => onW_eq cs hf hK, fun l hn hm => onW_cox hf cs hn hm⟩
  · intro B W i1 i2 i3 i4 M cs F hF
    exact ⟨fun m => rpow_natCast (isLen cs) F hF m, fun x y => funext fun w => rpow_add (isLen cs) F hF x y w⟩

end JALL
