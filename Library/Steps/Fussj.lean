/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Fussfan

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FUSSJ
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
end FUSSJ

namespace FUSSJ
open Equiv Equiv.Perm Function

section Cyc
variable {α : Type*} [Fintype α] [DecidableEq α]

open Classical in
/-- The cycle of `w` that contains `z`, as a set of points (a fixed point is a cycle with one point). -/
noncomputable def orb (w : Perm α) (z : α) : Finset α := Finset.univ.filter fun t => w.SameCycle z t

open Classical in
/-- The set of all cycles of `w`. -/
noncomputable def cyc (w : Perm α) : Finset (Finset α) := Finset.univ.image (orb w)

theorem mem_orb {w : Perm α} {z t : α} : t ∈ orb w z ↔ w.SameCycle z t := by simp [orb]

theorem self_mem_orb (w : Perm α) (z : α) : z ∈ orb w z := mem_orb.2 (SameCycle.refl w z)

theorem orb_eq_of_mem {w : Perm α} {z t : α} (h : t ∈ orb w z) : orb w t = orb w z := by
  ext u
  rw [mem_orb] at h
  rw [mem_orb, mem_orb]
  exact ⟨fun h' => h.trans h', fun h' => h.symm.trans h'⟩

theorem orb_mem_cyc (w : Perm α) (z : α) : orb w z ∈ cyc w := by
  unfold cyc
  exact Finset.mem_image_of_mem _ (Finset.mem_univ z)

theorem mem_cyc {w : Perm α} {C : Finset α} : C ∈ cyc w ↔ ∃ z, orb w z = C := by simp [cyc]

theorem iterate_mul_period {g : α → α} {z : α} {m : ℕ} (h : g^[m] z = z) (q r : ℕ) : g^[m * q + r] z = g^[r] z := by
  rw [Nat.add_comm, iterate_add_apply]
  congr 1
  exact (show IsPeriodicPt g m z from h).mul_const q

/-- The cycle of `z` is the set of the first `m` iterates, if the `m`-th iterate returns to `z`. -/
theorem orb_eq_image (g : Perm α) (z : α) {m : ℕ} (hm : 0 < m) (h : g^[m] z = z) : orb g z = (Finset.range m).image fun k => g^[k] z := by
  ext t
  rw [mem_orb, Finset.mem_image]
  constructor
  · intro ht
    obtain ⟨i, -, hi⟩ := ht.exists_pow_eq'
    refine ⟨i % m, Finset.mem_range.2 (Nat.mod_lt _ hm), ?_⟩
    rw [← iterate_eq_pow] at hi
    rw [← hi]
    conv_rhs => rw [← Nat.div_add_mod i m]
    exact (iterate_mul_period h _ _).symm
  · rintro ⟨k, -, rfl⟩
    simp only [iterate_eq_pow]
    exact ⟨k, by simp⟩

/-- The length of the cycle of `z`. -/
noncomputable def per (g : Perm α) (z : α) : ℕ := minimalPeriod g z

theorem per_pos (g : Perm α) (z : α) : 0 < per g z := by
  refine minimalPeriod_pos_of_mem_periodicPts ⟨orderOf g, orderOf_pos g, ?_⟩
  change g^[orderOf g] z = z
  rw [iterate_eq_pow, pow_orderOf_eq_one]; rfl

theorem iterate_per (g : Perm α) (z : α) : g^[per g z] z = z := iterate_minimalPeriod

theorem iterate_inj {g : Perm α} {z : α} {i j : ℕ} (hi : i < per g z) (hj : j < per g z) (h : g^[i] z = g^[j] z) : i = j :=
  iterate_injOn_Iio_minimalPeriod (Set.mem_Iio.2 hi) (Set.mem_Iio.2 hj) h

theorem card_orb (g : Perm α) (z : α) : (orb g z).card = per g z := by
  rw [orb_eq_image g z (per_pos g z) (iterate_per g z), Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj h
  exact iterate_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h

theorem mem_orb_iff_iterate {g : Perm α} {z t : α} : t ∈ orb g z ↔ ∃ k < per g z, g^[k] z = t := by
  rw [orb_eq_image g z (per_pos g z) (iterate_per g z)]; simp

theorem iterate_mem_orb (g : Perm α) (z : α) (k : ℕ) : g^[k] z ∈ orb g z := by
  rw [mem_orb, iterate_eq_pow]; exact ⟨k, by simp⟩

section Split
variable {w : Perm α} {x : α} {i : ℕ}

theorem split_y (hi : 0 < i) (hip : i < per w x) : ∀ k, 0 < k → k ≤ i → (w * swap x (w^[i] x))^[k] (w^[i] x) = w^[k] x := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _ hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    · rw [iterate_succ_apply', ih hk0 (by omega), iterate_succ_apply', Perm.mul_apply, swap_apply_of_ne_of_ne]
      · intro h
        have := iterate_inj (g := w) (z := x) (i := k) (j := 0) (by omega) (by omega) (by simpa using h)
        omega
      · intro h
        have := iterate_inj (g := w) (z := x) (i := k) (j := i) (by omega) (by omega) h
        omega

theorem split_x (hi : 0 < i) (hip : i < per w x) : ∀ k, 0 < k → k + i ≤ per w x → (w * swap x (w^[i] x))^[k] x = w^[k + i] x := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _ hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [Nat.zero_add, iterate_one, Perm.mul_apply, swap_apply_left, Nat.add_comm, iterate_succ_apply']
    · rw [iterate_succ_apply', ih hk0 (by omega), show k + 1 + i = (k + i) + 1 by omega, iterate_succ_apply', Perm.mul_apply, swap_apply_of_ne_of_ne]
      · intro h
        have := iterate_inj (g := w) (z := x) (i := k + i) (j := 0) (by omega) (by omega) (by simpa using h)
        omega
      · intro h
        have := iterate_inj (g := w) (z := x) (i := k + i) (j := i) (by omega) (by omega) h
        omega

theorem orb_split_y (hi : 0 < i) (hip : i < per w x) : orb (w * swap x (w^[i] x)) (w^[i] x) = (Finset.Ioc 0 i).image fun k => w^[k] x := by
  rw [orb_eq_image _ _ hi (split_y hi hip i hi le_rfl)]
  ext t
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ioc]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact ⟨i, ⟨hi, le_rfl⟩, rfl⟩
    · exact ⟨k, ⟨hk0, hk.le⟩, (split_y hi hip k hk0 hk.le).symm⟩
  · rintro ⟨k, ⟨hk0, hk⟩, rfl⟩
    rcases hk.lt_or_eq with hk' | rfl
    · exact ⟨k, hk', split_y hi hip k hk0 hk⟩
    · exact ⟨0, hi, rfl⟩

theorem orb_split_x (hi : 0 < i) (hip : i < per w x) : orb (w * swap x (w^[i] x)) x = (Finset.Ioc i (per w x)).image fun k => w^[k] x := by
  have hret : (w * swap x (w^[i] x))^[per w x - i] x = x := by
    rw [split_x hi hip _ (by omega) (by omega), Nat.sub_add_cancel hip.le, iterate_per]
  rw [orb_eq_image _ _ (by omega : 0 < per w x - i) hret]
  ext t
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ioc]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact ⟨per w x, ⟨hip, le_rfl⟩, by rw [iterate_per]; rfl⟩
    · exact ⟨k + i, ⟨by omega, by omega⟩, (split_x hi hip k hk0 (by omega)).symm⟩
  · rintro ⟨k, ⟨hk0, hk⟩, rfl⟩
    rcases hk.lt_or_eq with hk' | rfl
    · refine ⟨k - i, by omega, ?_⟩
      rw [split_x hi hip _ (by omega) (by omega), Nat.sub_add_cancel hk0.le]
    · exact ⟨0, by omega, by rw [iterate_per]; rfl⟩

theorem injOn_Ioc (g : Perm α) (z : α) : Set.InjOn (fun k => g^[k] z) (Set.Ioc 0 (per g z)) := by
  intro a ha b hb h
  simp only [Set.mem_Ioc] at ha hb
  have key : ∀ c, 0 < c → c ≤ per g z → g^[c % per g z] z = g^[c] z := by
    intro c _ _
    conv_rhs => rw [← Nat.div_add_mod c (per g z)]
    exact (iterate_mul_period (iterate_per g z) _ _).symm
  have h2 := iterate_inj (Nat.mod_lt a (per_pos g z)) (Nat.mod_lt b (per_pos g z)) (by rw [key a ha.1 ha.2, key b hb.1 hb.2]; exact h)
  rcases ha.2.lt_or_eq with ha' | ha' <;> rcases hb.2.lt_or_eq with hb' | hb'
  · rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h2
  · rw [Nat.mod_eq_of_lt ha', hb', Nat.mod_self] at h2; omega
  · rw [Nat.mod_eq_of_lt hb', ha', Nat.mod_self] at h2; omega
  · omega

theorem orb_eq_Ioc (g : Perm α) (z : α) : orb g z = (Finset.Ioc 0 (per g z)).image fun k => g^[k] z := by
  ext t
  rw [orb_eq_image g z (per_pos g z) (iterate_per g z)]
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ioc]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact ⟨per g z, ⟨per_pos g z, le_rfl⟩, by rw [iterate_per]; rfl⟩
    · exact ⟨k, ⟨hk0, hk.le⟩, rfl⟩
  · rintro ⟨k, ⟨hk0, hk⟩, rfl⟩
    rcases hk.lt_or_eq with hk' | rfl
    · exact ⟨k, hk', rfl⟩
    · exact ⟨0, per_pos g z, by rw [iterate_per]; rfl⟩

theorem per_split_y (hi : 0 < i) (hip : i < per w x) : per (w * swap x (w^[i] x)) (w^[i] x) = i := by
  rw [← card_orb, orb_split_y hi hip, Finset.card_image_of_injOn, Nat.card_Ioc, Nat.sub_zero]
  intro a ha b hb h
  simp only [Finset.coe_Ioc, Set.mem_Ioc] at ha hb
  exact injOn_Ioc w x (Set.mem_Ioc.2 ⟨ha.1, by omega⟩) (Set.mem_Ioc.2 ⟨hb.1, by omega⟩) h

theorem per_split_x (hi : 0 < i) (hip : i < per w x) : per (w * swap x (w^[i] x)) x = per w x - i := by
  rw [← card_orb, orb_split_x hi hip, Finset.card_image_of_injOn, Nat.card_Ioc]
  intro a ha b hb h
  simp only [Finset.coe_Ioc, Set.mem_Ioc] at ha hb
  exact injOn_Ioc w x (Set.mem_Ioc.2 ⟨by omega, by omega⟩) (Set.mem_Ioc.2 ⟨by omega, by omega⟩) h

theorem orb_split_union (hi : 0 < i) (hip : i < per w x) :
    orb w x = orb (w * swap x (w^[i] x)) x ∪ orb (w * swap x (w^[i] x)) (w^[i] x) := by
  rw [orb_split_x hi hip, orb_split_y hi hip, orb_eq_Ioc w x, ← Finset.image_union]
  congr 1
  ext k
  simp only [Finset.mem_union, Finset.mem_Ioc]
  omega

theorem split_disjoint (hi : 0 < i) (hip : i < per w x) : w^[i] x ∉ orb (w * swap x (w^[i] x)) x := by
  rw [orb_split_x hi hip, Finset.mem_image]
  rintro ⟨k, hk, h⟩
  rw [Finset.mem_Ioc] at hk
  have := injOn_Ioc w x (Set.mem_Ioc.2 ⟨by omega, hk.2⟩) (Set.mem_Ioc.2 ⟨hi, hip.le⟩) h
  omega

end Split

/-- A cycle that does not meet `x`, `y` stays the same. -/
theorem orb_mul_swap_of_notMem {w : Perm α} {x y z : α} (hx : x ∉ orb w z) (hy : y ∉ orb w z) : orb (w * swap x y) z = orb w z := by
  have h : ∀ k, (w * swap x y)^[k] z = w^[k] z := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply', ih, iterate_succ_apply', Perm.mul_apply, swap_apply_of_ne_of_ne]
      · rintro h; exact hx (h ▸ iterate_mem_orb w z k)
      · rintro h; exact hy (h ▸ iterate_mem_orb w z k)
  rw [orb_eq_image _ z (per_pos w z) (by rw [h, iterate_per]), orb_eq_image w z (per_pos w z) (iterate_per w z)]
  refine Finset.image_congr fun k _ => h k

/-- Two points in different cycles: the transposition joins the two cycles. -/
theorem sameCycle_mul_swap {w : Perm α} {x y : α} (h : y ∉ orb w x) : y ∈ orb (w * swap x y) x := by
  have key : ∀ k, 0 < k → k ≤ per w y → (w * swap x y)^[k] x = w^[k] y := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _ hk
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp
      · rw [iterate_succ_apply', ih hk0 (by omega), iterate_succ_apply', Perm.mul_apply, swap_apply_of_ne_of_ne]
        · intro h'
          apply h
          have := iterate_mem_orb w y k
          rw [h', mem_orb] at this
          exact mem_orb.2 this.symm
        · intro h'
          have := iterate_inj (g := w) (z := y) (i := k) (j := 0) (by omega) (per_pos w y) (by simpa using h')
          omega
  have := key (per w y) (per_pos w y) le_rfl
  rw [iterate_per] at this
  have h2 := iterate_mem_orb (w * swap x y) x (per w y)
  rwa [this] at h2

theorem exists_iterate {w : Perm α} {x y : α} (h : y ∈ orb w x) (hne : y ≠ x) : ∃ i, 0 < i ∧ i < per w x ∧ w^[i] x = y := by
  obtain ⟨k, hk, rfl⟩ := mem_orb_iff_iterate.1 h
  refine ⟨k, Nat.pos_of_ne_zero ?_, hk, rfl⟩
  rintro rfl; exact hne rfl

/-- The cycles after a split. -/
theorem cyc_split {w : Perm α} {x y : α} (h : y ∈ orb w x) (hne : y ≠ x) :
    (cyc (w * swap x y)).erase (orb (w * swap x y) x) = insert (orb (w * swap x y) y) ((cyc w).erase (orb w x)) ∧ orb (w * swap x y) y ∉ (cyc w).erase (orb w x) := by
  obtain ⟨i, hi, hip, rfl⟩ := exists_iterate h hne
  set y := w^[i] x with hy
  set w' := w * swap x y with hw'
  have hU : orb w x = orb w' x ∪ orb w' y := orb_split_union hi hip
  have hD : y ∉ orb w' x := split_disjoint hi hip
  have hO : ∀ z, z ∉ orb w x → orb w' z = orb w z := by
    intro z hz
    refine orb_mul_swap_of_notMem ?_ ?_
    · intro h'; exact hz (by rw [mem_orb] at *; exact h'.symm)
    · intro h'; exact hz (by rw [← orb_eq_of_mem h, mem_orb]; rw [mem_orb] at h'; exact h'.symm)
  constructor
  · ext C
    simp only [Finset.mem_erase, Finset.mem_insert, mem_cyc]
    constructor
    · rintro ⟨hC, z, rfl⟩
      by_cases hz : z ∈ orb w x
      · rw [hU, Finset.mem_union] at hz
        rcases hz with hz | hz
        · exact absurd (orb_eq_of_mem hz) hC
        · exact Or.inl (orb_eq_of_mem hz)
      · refine Or.inr ⟨?_, z, (hO z hz).symm⟩
        rw [hO z hz]
        intro h'
        exact hz (h' ▸ self_mem_orb w z)
    · rintro (rfl | ⟨hC, z, rfl⟩)
      · exact ⟨fun h' => hD (h' ▸ self_mem_orb w' y), y, rfl⟩
      · have hz : z ∉ orb w x := fun hz => hC (orb_eq_of_mem hz)
        refine ⟨?_, z, hO z hz⟩
        intro h'
        have : z ∈ orb w' x := h' ▸ self_mem_orb w z
        exact hz (by rw [hU]; exact Finset.mem_union_left _ this)
  · rw [Finset.mem_erase, mem_cyc]
    rintro ⟨-, z, hz⟩
    have h1 : z ∈ orb w' y := hz ▸ self_mem_orb w z
    have h2 : z ∈ orb w x := by rw [hU]; exact Finset.mem_union_right _ h1
    have h3 : orb w x = orb w' y := by rw [← orb_eq_of_mem h2, hz]
    have h4 : x ∈ orb w' y := h3 ▸ self_mem_orb w x
    exact hD (by rw [mem_orb] at *; exact h4.symm)

theorem card_cyc_split {w : Perm α} {x y : α} (h : y ∈ orb w x) (hne : y ≠ x) : (cyc (w * swap x y)).card = (cyc w).card + 1 := by
  obtain ⟨h1, h2⟩ := cyc_split h hne
  have h3 := Finset.card_erase_add_one (orb_mem_cyc (w * swap x y) x)
  have h4 := Finset.card_erase_add_one (orb_mem_cyc w x)
  rw [h1, Finset.card_insert_of_notMem h2] at h3
  omega

theorem mul_swap_mul_swap (w : Perm α) (x y : α) : w * swap x y * swap x y = w := by
  rw [mul_assoc, swap_mul_self, mul_one]

theorem card_cyc_join {w : Perm α} {x y : α} (h : y ∉ orb w x) : (cyc w).card = (cyc (w * swap x y)).card + 1 := by
  have hne : y ≠ x := by rintro rfl; exact h (self_mem_orb w y)
  have := card_cyc_split (sameCycle_mul_swap h) hne
  rwa [mul_swap_mul_swap] at this

theorem cyc_one_card : (cyc (1 : Perm α)).card = Fintype.card α := by
  unfold cyc
  rw [Finset.card_image_of_injective, Finset.card_univ]
  intro a b h
  have : b ∈ orb (1 : Perm α) a := by
    change orb 1 a = orb 1 b at h
    rw [h]; exact self_mem_orb _ _
  rw [mem_orb, sameCycle_one] at this
  exact this

theorem cyc_card_le (w : Perm α) : (cyc w).card ≤ Fintype.card α := by
  unfold cyc
  exact Finset.card_image_le.trans_eq Finset.card_univ

end Cyc
end FUSSJ

namespace FUSSJ
open Equiv Equiv.Perm

section WL
variable {G : Type*} [Group G]

/-- The length of `g` for the generating set `T`: the least `k` such that `g` is a product of `k` elements of `T`. -/
noncomputable def wl (T : Set G) (g : G) : ℕ := sInf {k | ∃ l : List G, l.length = k ∧ (∀ t ∈ l, t ∈ T) ∧ l.prod = g}

theorem wl_le {T : Set G} {l : List G} (h : ∀ t ∈ l, t ∈ T) : wl T l.prod ≤ l.length := Nat.sInf_le ⟨l, rfl, h, rfl⟩

theorem wl_spec {T : Set G} (hT : ∀ g, ∃ l : List G, (∀ t ∈ l, t ∈ T) ∧ l.prod = g) (g : G) :
    ∃ l : List G, l.length = wl T g ∧ (∀ t ∈ l, t ∈ T) ∧ l.prod = g := by
  have : wl T g ∈ {k | ∃ l : List G, l.length = k ∧ (∀ t ∈ l, t ∈ T) ∧ l.prod = g} :=
    Nat.sInf_mem (by obtain ⟨l, h1, h2⟩ := hT g; exact ⟨_, l, rfl, h1, h2⟩)
  exact this

theorem isLen_wl {T : Set G} (hT : ∀ g, ∃ l : List G, (∀ t ∈ l, t ∈ T) ∧ l.prod = g) : IsLen (wl T) where
  one := by
    have := wl_le (T := T) (l := []) (by simp)
    simpa using this
  eq_one g h := by
    obtain ⟨l, h1, -, rfl⟩ := wl_spec hT g
    rw [h, List.length_eq_zero_iff] at h1
    simp [h1]
  mul_le g h := by
    obtain ⟨l, h1, h2, h3⟩ := wl_spec hT g
    obtain ⟨l', h1', h2', h3'⟩ := wl_spec hT h
    have := wl_le (T := T) (l := l ++ l') (by
      intro t ht
      rcases List.mem_append.1 ht with ht | ht
      · exact h2 t ht
      · exact h2' t ht)
    rwa [List.prod_append, h3, h3', List.length_append, h1, h1'] at this

theorem wl_conj_le {T : Set G} (hT : ∀ g, ∃ l : List G, (∀ t ∈ l, t ∈ T) ∧ l.prod = g) (hc : ∀ g t, t ∈ T → g * t * g⁻¹ ∈ T) (g h : G) :
    wl T (g * h * g⁻¹) ≤ wl T h := by
  obtain ⟨l, h1, h2, h3⟩ := wl_spec hT h
  have := wl_le (T := T) (l := l.map (MulAut.conj g)) (by
    intro t ht
    obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
    exact hc g t' (h2 t' ht'))
  rw [← map_list_prod, h3, List.length_map, h1] at this
  simpa using this

theorem wl_conj {T : Set G} (hT : ∀ g, ∃ l : List G, (∀ t ∈ l, t ∈ T) ∧ l.prod = g) (hc : ∀ g t, t ∈ T → g * t * g⁻¹ ∈ T) (g h : G) :
    wl T (g * h * g⁻¹) = wl T h := by
  refine le_antisymm (wl_conj_le hT hc g h) ?_
  have := wl_conj_le hT hc g⁻¹ (g * h * g⁻¹)
  rwa [show g⁻¹ * (g * h * g⁻¹) * g⁻¹⁻¹ = h by group] at this

end WL

section TL
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The least number of transpositions with the product `w`: the absolute (reflection) length of `S_N`. -/
noncomputable def tl (w : Perm α) : ℕ := wl {t : Perm α | t.IsSwap} w

theorem card_le_of_swaps (l : List (Perm α)) (h : ∀ t ∈ l, t.IsSwap) : Fintype.card α ≤ (cyc l.prod).card + l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [cyc_one_card]
  | append_singleton l t ih =>
    have h1 := ih fun t ht => h t (List.mem_append_left _ ht)
    obtain ⟨x, y, hxy, rfl⟩ := h t (by simp)
    rw [List.prod_append, List.prod_singleton, List.length_append, List.length_singleton]
    by_cases hy : y ∈ orb l.prod x
    · have := card_cyc_split hy hxy.symm; omega
    · have := card_cyc_join hy; omega

theorem apply_mem_orb (w : Perm α) (x : α) : w x ∈ orb w x := iterate_mem_orb w x 1

theorem exists_swaps : ∀ (n : ℕ) (w : Perm α), Fintype.card α = (cyc w).card + n → ∃ l : List (Perm α), l.length = n ∧ (∀ t ∈ l, t.IsSwap) ∧ l.prod = w := by
  intro n
  induction n with
  | zero =>
    intro w hw
    refine ⟨[], rfl, by simp, ?_⟩
    by_contra hne
    have : ∃ x, w x ≠ x := by
      by_contra h
      push Not at h
      exact hne (by ext x; simp [h x])
    obtain ⟨x, hx⟩ := this
    have h1 := card_cyc_split (apply_mem_orb w x) hx
    have h2 := cyc_card_le (w * swap x (w x))
    omega
  | succ n ih =>
    intro w hw
    have : ∃ x, w x ≠ x := by
      by_contra h
      push Not at h
      have h1 : w = 1 := by ext x; simp [h x]
      rw [h1, cyc_one_card] at hw
      omega
    obtain ⟨x, hx⟩ := this
    have h1 := card_cyc_split (apply_mem_orb w x) hx
    obtain ⟨l, hl, hs, hp⟩ := ih (w * swap x (w x)) (by omega)
    refine ⟨l ++ [swap x (w x)], by simp [hl], ?_, by rw [List.prod_append, hp, List.prod_singleton, mul_swap_mul_swap]⟩
    intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · exact hs t ht
    · rw [List.mem_singleton] at ht
      exact ⟨x, w x, hx.symm, ht⟩

theorem swaps_gen (w : Perm α) : ∃ l : List (Perm α), (∀ t ∈ l, t ∈ {t : Perm α | t.IsSwap}) ∧ l.prod = w := by
  obtain ⟨l, -, h1, h2⟩ := exists_swaps (Fintype.card α - (cyc w).card) w (by have := cyc_card_le w; omega)
  exact ⟨l, h1, h2⟩

theorem isLen_tl : IsLen (tl : Perm α → ℕ) := isLen_wl swaps_gen

/-- The absolute length is the number of points minus the number of cycles. -/
theorem tl_add_card (w : Perm α) : tl w + (cyc w).card = Fintype.card α := by
  have h0 := cyc_card_le w
  obtain ⟨l, hl, hs, hp⟩ := exists_swaps (Fintype.card α - (cyc w).card) w (by omega)
  have h1 : tl w ≤ l.length := by rw [← hp]; exact wl_le (T := {t : Perm α | t.IsSwap}) hs
  obtain ⟨l', hl', hs', hp'⟩ := wl_spec swaps_gen w
  have h2 := card_le_of_swaps l' hs'
  rw [hp', hl'] at h2
  change _ ≤ _ + tl w at h2
  omega

theorem tl_split {w : Perm α} {x y : α} (h : y ∈ orb w x) (hne : y ≠ x) : tl (w * swap x y) + 1 = tl w := by
  have h1 := card_cyc_split h hne
  have h2 := tl_add_card w
  have h3 := tl_add_card (w * swap x y)
  omega

theorem tl_join {w : Perm α} {x y : α} (h : y ∉ orb w x) : tl (w * swap x y) = tl w + 1 := by
  have h1 := card_cyc_join h
  have h2 := tl_add_card w
  have h3 := tl_add_card (w * swap x y)
  omega

/-- `v` moves only points of the cycle of `x`. -/
def Single (v : Perm α) (x : α) : Prop := ∀ z, z ∉ orb v x → v z = z

theorem per_eq_one_iff {v : Perm α} {x : α} : per v x = 1 ↔ v x = x := Function.minimalPeriod_eq_one_iff_isFixedPt

theorem one_lt_per {v : Perm α} {x : α} (h : v x ≠ x) : 1 < per v x := by
  have h1 := per_pos v x
  have h2 : per v x ≠ 1 := fun h' => h (per_eq_one_iff.1 h')
  omega

theorem orb_eq_singleton {v : Perm α} {x : α} (h : v x = x) : orb v x = {x} := by
  rw [orb_eq_image v x one_pos (by simpa using h)]; simp

theorem Single.eq_one {v : Perm α} {x : α} (h : Single v x) (hx : v x = x) : v = 1 := by
  ext z
  by_cases hz : z = x
  · simp [hz, hx]
  · rw [h z (by rw [orb_eq_singleton hx]; simpa using hz)]; rfl

theorem Single.split {v : Perm α} {x : α} (h : Single v x) (hx : v x ≠ x) :
    Single (v * swap x (v x)) x ∧ per (v * swap x (v x)) x + 1 = per v x ∧ v x ∉ orb (v * swap x (v x)) x := by
  have hp := one_lt_per hx
  have h1 := orb_split_union (w := v) (x := x) one_pos hp
  have h2 := per_split_x (w := v) (x := x) one_pos hp
  have h3 := split_disjoint (w := v) (x := x) one_pos hp
  simp only [Function.iterate_one] at h1 h2 h3
  have hy : (v * swap x (v x)) (v x) = v x := by simp
  refine ⟨?_, by omega, h3⟩
  intro z hz
  by_cases hzy : z = v x
  · rw [hzy, hy]
  · have hz' : z ∉ orb v x := by
      rw [h1, Finset.mem_union, orb_eq_singleton hy, Finset.mem_singleton]
      tauto
    have hzx : z ≠ x := by rintro rfl; exact hz (self_mem_orb _ _)
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hzx hzy, h z hz']

theorem Single.join {v : Perm α} {x y : α} (h : Single v x) (hy : y ∉ orb v x) :
    Single (v * swap x y) x ∧ per (v * swap x y) x = per v x + 1 ∧ (v * swap x y) x = y := by
  have hvy : v y = y := h y hy
  have hne : y ≠ x := by rintro rfl; exact hy (self_mem_orb _ _)
  have h0 : (v * swap x y) x = y := by simp [hvy]
  have hp : 1 < per (v * swap x y) x := one_lt_per (by rw [h0]; exact hne)
  have h1 := orb_split_union (w := v * swap x y) (x := x) one_pos hp
  have h2 := per_split_x (w := v * swap x y) (x := x) one_pos hp
  simp only [Function.iterate_one, h0, mul_swap_mul_swap] at h1 h2
  refine ⟨?_, by omega, h0⟩
  intro z hz
  rw [h1, Finset.mem_union, not_or] at hz
  have hzx : z ≠ x := by rintro rfl; exact hz.1 (self_mem_orb _ _)
  have hzy : z ≠ y := by rintro rfl; exact hz.2 (self_mem_orb _ _)
  rw [Perm.mul_apply, swap_apply_of_ne_of_ne hzx hzy, h z hz.1]

theorem Single.tl_add_one : ∀ (n : ℕ) (v : Perm α) (x : α), per v x = n + 1 → Single v x → tl v = n := by
  intro n
  induction n with
  | zero =>
    intro v x hp h
    rw [h.eq_one (per_eq_one_iff.1 hp)]
    exact isLen_tl.one
  | succ n ih =>
    intro v x hp h
    have hx : v x ≠ x := by
      intro h'; rw [per_eq_one_iff.2 h'] at hp; omega
    obtain ⟨h1, h2, -⟩ := h.split hx
    have h3 := ih _ x (by omega) h1
    have h4 := tl_split (apply_mem_orb v x) hx
    omega

theorem Single.tl {v : Perm α} {x : α} (h : Single v x) : tl v + 1 = per v x := by
  have := per_pos v x
  rw [Single.tl_add_one (per v x - 1) v x (by omega) h]; omega

/-! ### Multiplicative functions and the sum over the cycles below `w` -/

variable {R : Type*} [CommRing R]

/-- The product of `f (length of C)` over all cycles `C` of `w`. -/
noncomputable def mulf (f : ℕ → R) (w : Perm α) : R := ∏ C ∈ cyc w, f C.card

/-- The product over the cycles that do not contain `x`. -/
noncomputable def rst (f : ℕ → R) (w : Perm α) (x : α) : R := ∏ C ∈ (cyc w).erase (orb w x), f C.card

theorem mulf_eq (f : ℕ → R) (w : Perm α) (x : α) : mulf f w = f (per w x) * rst f w x := by
  unfold mulf rst
  rw [← Finset.mul_prod_erase _ _ (orb_mem_cyc w x), card_orb]

theorem rst_split (f : ℕ → R) {w : Perm α} {x y : α} (h : y ∈ orb w x) (hne : y ≠ x) :
    rst f (w * swap x y) x = f (per (w * swap x y) y) * rst f w x := by
  obtain ⟨h1, h2⟩ := cyc_split h hne
  unfold rst
  rw [h1, Finset.prod_insert h2, card_orb]

/-- The series `f 1 z + f 2 z ^ 2 + ...`. -/
noncomputable def ser (f : ℕ → R) : PowerSeries R := PowerSeries.mk fun n => if n = 0 then 0 else f n

open Classical in
/-- The cycles `v` of length `j` through `x` with `w = (w v⁻¹) v` reduced (`v = 1` for `j = 1`). -/
noncomputable def DD (j : ℕ) (w : Perm α) (x : α) : Finset (Perm α) :=
  Finset.univ.filter fun v => Single v x ∧ per v x = j ∧ tl (w * v⁻¹) + tl v = tl w

theorem mem_DD {j : ℕ} {w v : Perm α} {x : α} : v ∈ DD j w x ↔ Single v x ∧ per v x = j ∧ tl (w * v⁻¹) + tl v = tl w := by
  simp [DD]

theorem swap_quot (w v : Perm α) (x y : α) : w * swap x y * (v * swap x y)⁻¹ = w * v⁻¹ := by
  rw [mul_inv_rev, swap_inv, mul_assoc, ← mul_assoc (swap x y), swap_mul_self, one_mul]

theorem DD_fwd {j : ℕ} (hj : 0 < j) {w v : Perm α} {x : α} (h : v ∈ DD (j + 1) w x) :
    v x ∈ (orb w x).erase x ∧ v * swap x (v x) ∈ DD j (w * swap x (v x)) x := by
  obtain ⟨h1, h2, h3⟩ := mem_DD.1 h
  have hx : v x ≠ x := by intro h'; rw [per_eq_one_iff.2 h'] at h2; omega
  obtain ⟨s1, s2, -⟩ := h1.split hx
  have t1 := h1.tl
  have t2 := s1.tl
  have e : w * swap x (v x) = (w * v⁻¹) * (v * swap x (v x)) := by group
  have t3 := isLen_tl.mul_le (w * v⁻¹) (v * swap x (v x))
  rw [← e] at t3
  have hy : v x ∈ orb w x := by
    by_contra h'
    have := tl_join h'
    omega
  have t4 := tl_split hy hx
  refine ⟨Finset.mem_erase.2 ⟨hx, hy⟩, mem_DD.2 ⟨s1, by omega, ?_⟩⟩
  rw [swap_quot]
  omega

theorem DD_bwd {j : ℕ} {w v : Perm α} {x y : α} (hy : y ∈ (orb w x).erase x) (h : v ∈ DD j (w * swap x y) x) :
    v * swap x y ∈ DD (j + 1) w x ∧ (v * swap x y) x = y := by
  obtain ⟨h1, h2, h3⟩ := mem_DD.1 h
  obtain ⟨hne, hy⟩ := Finset.mem_erase.1 hy
  have t0 := tl_split hy hne
  have hyv : y ∉ orb v x := by
    intro h'
    have t1 := tl_split h' hne
    have t2 := isLen_tl.mul_le (w * swap x y * v⁻¹) (v * swap x y)
    rw [show w * Equiv.swap x y * v⁻¹ * (v * Equiv.swap x y) = w by rw [← mul_assoc, inv_mul_cancel_right, mul_swap_mul_swap]] at t2
    omega
  obtain ⟨s1, s2, s3⟩ := h1.join hyv
  refine ⟨mem_DD.2 ⟨s1, by omega, ?_⟩, s3⟩
  have t1 := h1.tl
  have t2 := s1.tl
  have e : w * (v * swap x y)⁻¹ = w * swap x y * v⁻¹ := by
    rw [mul_inv_rev, swap_inv, mul_assoc]
  rw [e]
  omega

theorem coeff_ser_pow_succ (f : ℕ → R) {j : ℕ} (hj : 0 < j) (p : ℕ) :
    PowerSeries.coeff p (ser f ^ (j + 1)) = ∑ i ∈ Finset.Ioo 0 p, f i * PowerSeries.coeff (p - i) (ser f ^ j) := by
  rw [pow_succ', PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a (ser f) * PowerSeries.coeff b (ser f ^ j))]
  symm
  have h0 : PowerSeries.coeff 0 (ser f ^ j) = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [ser, hj.ne']
  rw [Finset.sum_congr rfl (g := fun i => PowerSeries.coeff i (ser f) * PowerSeries.coeff (p - i) (ser f ^ j))]
  · refine Finset.sum_subset ?_ ?_
    · intro i hi; rw [Finset.mem_Ioo] at hi; rw [Finset.mem_range]; omega
    · intro i hi hi'
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Ioo] at hi'
      rcases Nat.eq_zero_or_pos i with rfl | h
      · simp [ser]
      · have : p - i = 0 := by omega
        rw [this, h0, mul_zero]
  · intro i hi
    rw [Finset.mem_Ioo] at hi
    simp [ser, hi.1.ne']

/-- **The cutting lemma**: the sum of the products over the cycles of `w v⁻¹`, for all cycles `v ≤ w` of length `j` through `x`. -/
theorem sum_DD (f : ℕ → R) : ∀ (j : ℕ), 0 < j → ∀ (w : Perm α) (x : α),
    ∑ v ∈ DD j w x, mulf f (w * v⁻¹) = rst f w x * PowerSeries.coeff (per w x) (ser f ^ j) := by
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro _ w x
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have : DD (0 + 1) w x = {1} := by
        ext v
        rw [mem_DD, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2, -⟩
          exact h1.eq_one (per_eq_one_iff.1 h2)
        · rintro rfl
          exact ⟨fun z _ => rfl, per_eq_one_iff.2 rfl, by simp [isLen_tl.one]⟩
      rw [this, Finset.sum_singleton, inv_one, mul_one, mulf_eq f w x, zero_add, pow_one]
      simp [ser, (per_pos w x).ne', mul_comm]
    · have step : ∑ v ∈ DD (j + 1) w x, mulf f (w * v⁻¹) =
          ∑ p ∈ ((orb w x).erase x).sigma fun y => DD j (w * swap x y) x, mulf f (w * swap x p.1 * p.2⁻¹) := by
        refine Finset.sum_nbij' (fun v => ⟨v x, v * swap x (v x)⟩) (fun p => p.2 * swap x p.1) ?_ ?_ ?_ ?_ ?_
        · intro v hv
          exact Finset.mem_sigma.2 (DD_fwd hj hv)
        · rintro ⟨y, v⟩ hp
          obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 hp
          exact (DD_bwd h1 h2).1
        · intro v _
          exact mul_swap_mul_swap v _ _
        · rintro ⟨y, v⟩ hp
          obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 hp
          have := (DD_bwd h1 h2).2
          simp only [this, mul_swap_mul_swap]
        · intro v _
          rw [swap_quot]
      rw [step, Finset.sum_sigma]
      have hset : (orb w x).erase x = (Finset.Ioo 0 (per w x)).image fun k => w^[k] x := by
        ext t
        rw [Finset.mem_erase, Finset.mem_image]
        constructor
        · rintro ⟨h1, h2⟩
          obtain ⟨i, h3, h4, h5⟩ := exists_iterate h2 h1
          exact ⟨i, Finset.mem_Ioo.2 ⟨h3, h4⟩, h5⟩
        · rintro ⟨i, hi, rfl⟩
          rw [Finset.mem_Ioo] at hi
          refine ⟨fun h' => ?_, iterate_mem_orb w x i⟩
          have := iterate_inj (g := w) (z := x) (i := i) (j := 0) hi.2 (per_pos w x) (by simpa using h')
          omega
      rw [hset, Finset.sum_image, coeff_ser_pow_succ f hj, Finset.mul_sum]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_Ioo] at hi
        have hne : w^[i] x ≠ x := by
          intro h'
          have := iterate_inj (g := w) (z := x) (i := i) (j := 0) hi.2 (per_pos w x) (by simpa using h')
          omega
        rw [ih hj, rst_split f (iterate_mem_orb w x i) hne, per_split_y hi.1 hi.2, per_split_x hi.1 hi.2]
        ring
      · intro a ha b hb h
        simp only [Finset.coe_Ioo, Set.mem_Ioo] at ha hb
        exact iterate_inj ha.2 hb.2 h

open Classical in
/-- The infinitesimal function with the value `g j` for each point of a cycle of length `j ≥ 2`, and `0` on all permutations that are not a single cycle. -/
noncomputable def kap (g : ℕ → R) (v : Perm α) : R := ∑ x, if v x ≠ x ∧ Single v x then g (per v x) else 0

theorem per_le_card (w : Perm α) (x : α) : per w x ≤ Fintype.card α := by
  rw [← card_orb]; exact Finset.card_le_univ _

theorem conv_kap (f g : ℕ → R) (w : Perm α) :
    conv tl (mulf f) (kap g) w = ∑ x, rst f w x * ∑ j ∈ Finset.Icc 2 (Fintype.card α), g j * PowerSeries.coeff (per w x) (ser f ^ j) := by
  classical
  have h1 : conv tl (mulf f) (kap g) w = ∑ v : Perm α, ∑ x, if tl (w * v⁻¹) + tl v = tl w ∧ v x ≠ x ∧ Single v x then mulf f (w * v⁻¹) * g (per v x) else 0 := by
    unfold conv
    symm
    refine Fintype.sum_equiv ((Equiv.inv (Perm α)).trans (Equiv.mulLeft w)) _ _ fun v => ?_
    simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulLeft, mul_inv_rev, inv_inv, inv_mul_cancel_right]
    by_cases h : tl (w * v⁻¹) + tl v = tl w
    · simp only [h, true_and, if_true, kap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> simp
    · simp [h]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_filter, Finset.mul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 2 (Fintype.card α)) (g := fun v => per v x)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have hs : ((Finset.univ.filter fun v : Perm α => tl (w * v⁻¹) + tl v = tl w ∧ v x ≠ x ∧ Single v x).filter fun v => per v x = j) = DD j w x := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_DD]
      constructor
      · rintro ⟨⟨a, b, c⟩, d⟩; exact ⟨c, d, a⟩
      · rintro ⟨c, d, a⟩
        refine ⟨⟨a, ?_, c⟩, d⟩
        intro h'; rw [per_eq_one_iff.2 h'] at d; omega
    rw [hs, mul_left_comm, ← sum_DD f j (by omega) w x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [(mem_DD.1 hv).2.1, mul_comm]
  · intro v hv
    obtain ⟨-, h, -⟩ := (Finset.mem_filter.1 hv).2
    exact Finset.mem_Icc.2 ⟨one_lt_per h, per_le_card v x⟩

theorem sum_orb (w : Perm α) (h : Finset α → R) : ∑ x, h (orb w x) = ∑ C ∈ cyc w, (C.card : R) * h C := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (t := cyc w) (g := orb w) (fun x _ => orb_mem_cyc w x)]
  refine Finset.sum_congr rfl fun C hC => ?_
  have hs : (Finset.univ.filter fun x => orb w x = C) = C := by
    obtain ⟨z, rfl⟩ := mem_cyc.1 hC
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h ▸ self_mem_orb w x, fun h => orb_eq_of_mem h⟩
  rw [Finset.sum_congr rfl (g := fun _ => h C), Finset.sum_const, hs, nsmul_eq_mul]
  intro x hx
  rw [(Finset.mem_filter.1 hx).2]

open Polynomial in
/-- **The differential equation of a multiplicative family**. -/
theorem deriv_mulf (f : ℕ → ℝ[X]) (g : ℕ → ℝ)
    (hf : ∀ n, 0 < n → n ≤ Fintype.card α → derivative (f n) = (n : ℝ[X]) * ∑ j ∈ Finset.Icc 2 (Fintype.card α), C (g j) * PowerSeries.coeff n (ser f ^ j))
    (w : Perm α) : derivative (mulf f w) = conv tl (mulf f) (fun v => C (kap g v)) w := by
  have hk : (fun v : Perm α => C (kap g v)) = kap fun j => C (g j) := by
    funext v
    unfold kap
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  rw [hk, conv_kap]
  unfold rst
  simp only [← card_orb]
  rw [sum_orb w (fun C' => (∏ D ∈ (cyc w).erase C', f D.card) * ∑ j ∈ Finset.Icc 2 (Fintype.card α), C (g j) * PowerSeries.coeff C'.card (ser f ^ j))]
  unfold mulf
  rw [derivative_prod_finset]
  refine Finset.sum_congr rfl fun D hD => ?_
  obtain ⟨z, rfl⟩ := mem_cyc.1 hD
  rw [hf _ (by rw [card_orb]; exact per_pos w z) (Finset.card_le_univ _)]
  ring

end TL
end FUSSJ

namespace FUSSJ
open PowerSeries

/-! ### Exponentials `exp (c G)` -/

/-- `exp (c G)` for a power series `G` without constant term. -/
noncomputable def EX (G : ℝ⟦X⟧) (c : ℝ) : ℝ⟦X⟧ := (rescale c (exp ℝ)).subst G

variable {G : ℝ⟦X⟧} (hG : constantCoeff G = 0)
include hG

theorem EX_mul (a b : ℝ) : EX G a * EX G b = EX G (a + b) := by
  unfold EX
  rw [← subst_mul (HasSubst.of_constantCoeff_zero' hG), exp_mul_exp_eq_exp_add]

theorem coeff_pow_zero {n i : ℕ} (h : n < i) : coeff n (G ^ i) = 0 := by
  have : (X : ℝ⟦X⟧) ^ i ∣ G ^ i := pow_dvd_pow_of_dvd (X_dvd_iff.2 hG) i
  exact X_pow_dvd_iff.1 this n h

theorem coeff_subst_range (f : ℝ⟦X⟧) (n : ℕ) {K : ℕ} (hK : n < K) : coeff n (f.subst G) = ∑ i ∈ Finset.range K, coeff i f * coeff n (G ^ i) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hG), finsum_eq_sum_of_support_subset (s := Finset.range K)]
  · simp [smul_eq_mul]
  · intro i hi
    rw [Function.mem_support] at hi
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact hi (by rw [coeff_pow_zero hG (by omega), smul_zero])

theorem coeff_EX (c : ℝ) (n : ℕ) {K : ℕ} (hK : n < K) : coeff n (EX G c) = ∑ i ∈ Finset.range K, c ^ i / (i.factorial : ℝ) * coeff n (G ^ i) := by
  unfold EX
  rw [coeff_subst_range hG _ n hK]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_rescale, coeff_exp]
  simp [div_eq_mul_inv]

theorem EX_zero : EX G 0 = 1 := by
  ext n
  rw [coeff_EX hG 0 n (Nat.lt_succ_self n), Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [hi]
  · simp

theorem constantCoeff_EX (c : ℝ) : constantCoeff (EX G c) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_EX hG c 0 one_pos]; simp

theorem derivative_EX (c : ℝ) : d⁄dX (EX G c) = c • (EX G c * d⁄dX G) := by
  unfold EX
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hG)]
  have : d⁄dX (rescale c (exp ℝ)) = c • rescale c (exp ℝ) := by
    ext n
    rw [coeff_derivative, coeff_rescale, coeff_smul, coeff_rescale, coeff_exp, coeff_exp, smul_eq_mul]
    simp only [one_div, eq_ratCast, Rat.cast_inv, Rat.cast_natCast, Nat.factorial_succ, Nat.cast_mul]
    have h1 : ((n.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have h2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    push_cast at *
    field_simp
    ring
  rw [this, subst_smul (HasSubst.of_constantCoeff_zero' hG), smul_mul_assoc]

theorem EX_pow (c : ℝ) (k : ℕ) : EX G c ^ k = EX G (k * c) := by
  induction k with
  | zero => simp [EX_zero hG]
  | succ k ih => rw [pow_succ, ih, EX_mul hG]; congr 1; push_cast; ring

/-! ### Lagrange inversion for `y = z exp (s G(y))` -/

/-- `g_s = y exp (-s G(y))`. -/
noncomputable def GS (G : ℝ⟦X⟧) (s : ℝ) : ℝ⟦X⟧ := X * EX G (-s)

theorem GS_zero (s : ℝ) : constantCoeff (GS G s) = 0 := by simp [GS]

theorem GS_one (s : ℝ) : IsUnit (coeff 1 (GS G s)) := by
  have : coeff 1 (GS G s) = 1 := by
    rw [GS, show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, constantCoeff_EX hG]
  rw [this]; exact isUnit_one

/-- `u_s`, the solution of `u = z exp (s G(u))`. -/
noncomputable def US (s : ℝ) : ℝ⟦X⟧ := (GS G s).substInvOfIsUnit (GS_one hG s)

theorem US_zero (s : ℝ) : constantCoeff (US hG s) = 0 := constantCoeff_substInvOfIsUnit _ _

/-- The residue computation without Laurent series. -/
theorem residue (s : ℝ) {N M : ℕ} (hM : 0 < M) (hMN : M ≤ N) :
    coeff (N - 1) (GS G s ^ (M - 1) * d⁄dX (GS G s) * EX G (N * s)) = if M = N then 1 else 0 := by
  have h1 : d⁄dX (GS G s) = EX G (-s) * (1 - X * (s • d⁄dX G)) := by
    unfold GS
    rw [Derivation.leibniz, derivative_EX hG]
    simp only [smul_eq_mul, derivative_X, mul_one, neg_smul, mul_neg, mul_smul_comm]
    rw [mul_sub, mul_one]
    simp only [mul_smul_comm]
    rw [show X * (EX G (-s) * d⁄dX G) = EX G (-s) * (X * d⁄dX G) by ring]
    ring
  have h2 : GS G s ^ (M - 1) * d⁄dX (GS G s) * EX G (N * s) = X ^ (M - 1) * (EX G (((N - M : ℕ) : ℝ) * s) * (1 - X * (s • d⁄dX G))) := by
    rw [h1, GS, mul_pow, EX_pow hG]
    calc _ = X ^ (M - 1) * ((EX G (((M - 1 : ℕ) : ℝ) * -s) * EX G (-s) * EX G (N * s)) * (1 - X * (s • d⁄dX G))) := by ring
      _ = _ := by
        rw [EX_mul hG, EX_mul hG]
        congr 3
        rw [Nat.cast_sub hMN, Nat.cast_sub hM]; push_cast; ring
  rw [h2]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hMN
  rw [show M + r - 1 = r + (M - 1) by omega, coeff_X_pow_mul, Nat.add_sub_cancel_left]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [EX_zero hG]
  · rw [if_neg (by omega)]
    obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
    have h3 : coeff q (EX G (((q + 1 : ℕ) : ℝ) * s) * (s • d⁄dX G)) * ((q + 1 : ℕ) : ℝ) = coeff (q + 1) (EX G (((q + 1 : ℕ) : ℝ) * s)) * ((q + 1 : ℕ) : ℝ) := by
      have h4 := coeff_derivative (EX G (((q + 1 : ℕ) : ℝ) * s)) q
      rw [derivative_EX hG] at h4
      push_cast at h4 ⊢
      rw [← h4, mul_smul_comm, coeff_smul, coeff_smul, smul_eq_mul, smul_eq_mul]
      ring
    have h5 : ((q + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast q.succ_ne_zero
    have h6 := mul_right_cancel₀ h5 h3
    rw [mul_sub, mul_one, map_sub, ← h6, show EX G (((q + 1 : ℕ) : ℝ) * s) * (X * (s • d⁄dX G)) = X * (EX G (((q + 1 : ℕ) : ℝ) * s) * (s • d⁄dX G)) by ring,
      coeff_succ_X_mul, sub_self]

/-- **Lagrange inversion**: `N [z^N] H(u_s(z)) = [y^(N-1)] H'(y) exp (N s G(y))`. -/
theorem lagrange (s : ℝ) {H : ℝ⟦X⟧} (N : ℕ) (hN : 0 < N) :
    coeff (N - 1) (d⁄dX H * EX G (N * s)) = N * coeff N (H.subst (US hG s)) := by
  set g := GS G s with hg
  have g0 : constantCoeff g = 0 := GS_zero hG s
  have hsg : HasSubst g := HasSubst.of_constantCoeff_zero' g0
  have hsu : HasSubst (US hG s) := HasSubst.of_constantCoeff_zero' (US_zero hG s)
  set h : ℝ⟦X⟧ := H.subst (US hG s) with hh
  have e : H = PowerSeries.subst g h := by
    rw [hh, subst_comp_subst_apply hsu hsg, US, subst_substInvOfIsUnit_left _ g0, X_subst]
  conv_lhs => rw [e]
  rw [derivative_subst hsg]
  have h1 : coeff (N - 1) (PowerSeries.subst g (d⁄dX h) * d⁄dX g * EX G (N * s)) =
      ∑ i ∈ Finset.range N, coeff i (d⁄dX h) * coeff (N - 1) (g ^ i * d⁄dX g * EX G (N * s)) := by
    rw [mul_assoc, coeff_mul]
    simp_rw [mul_assoc (g ^ _), coeff_mul (N - 1) (g ^ _), Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    rw [coeff_subst_range g0 _ p.1 (K := N) (by omega), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [h1, Finset.sum_eq_single (N - 1)]
  · have := residue hG s hN le_rfl
    rw [if_pos rfl] at this
    rw [this, mul_one, coeff_derivative, Nat.sub_add_cancel hN, mul_comm]
    congr 1
    rw [Nat.cast_sub hN]; push_cast; ring
  · intro i hi hne
    rw [Finset.mem_range] at hi
    have := residue hG s (N := N) (M := i + 1) (by omega) (by omega)
    rw [if_neg (by omega), Nat.add_sub_cancel] at this
    rw [this, mul_zero]
  · intro h'; exact absurd (Finset.mem_range.2 (by omega)) h'

end FUSSJ

namespace FUSSJ
open Equiv Equiv.Perm

/-! ### The explicit polynomials `p_N(s) = (1/N) [y^(N-1)] H'(y) exp (N s G(y))` -/

/-- `[y^(N-1)] F(y) exp (N s G(y))` as a polynomial in `s`. -/
noncomputable def QQ (G F : PowerSeries ℝ) (N : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range N, Polynomial.C ((N : ℝ) ^ i / (i.factorial : ℝ) * PowerSeries.coeff (N - 1) (F * G ^ i)) * Polynomial.X ^ i

/-- `p_N(s) = (1/N) [y^(N-1)] H'(y) exp (N s G(y))` as a polynomial in `s`. -/
noncomputable def pp (G H : PowerSeries ℝ) (N : ℕ) : Polynomial ℝ := Polynomial.C (1 / (N : ℝ)) * QQ G (PowerSeries.derivative H) N

variable {G : PowerSeries ℝ} (hG : PowerSeries.constantCoeff G = 0)

section
include hG

theorem coeff_mul_pow_zero (F : PowerSeries ℝ) {n i : ℕ} (h : n < i) : PowerSeries.coeff n (F * G ^ i) = 0 := by
  have : (PowerSeries.X : PowerSeries ℝ) ^ i ∣ F * G ^ i := Dvd.dvd.mul_left (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.2 hG) i) F
  exact PowerSeries.X_pow_dvd_iff.1 this n h

theorem eval_QQ (F : PowerSeries ℝ) {N : ℕ} (hN : 0 < N) (s : ℝ) : (QQ G F N).eval s = PowerSeries.coeff (N - 1) (F * EX G (N * s)) := by
  unfold QQ
  rw [Polynomial.eval_finsetSum, PowerSeries.coeff_mul]
  have h1 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal (N - 1), PowerSeries.coeff p.1 F * PowerSeries.coeff p.2 (EX G (N * s)) =
      ∑ i ∈ Finset.range N, PowerSeries.coeff p.1 F * (((N : ℝ) * s) ^ i / (i.factorial : ℝ) * PowerSeries.coeff p.2 (G ^ i)) := by
    intro p hp
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    rw [coeff_EX hG _ p.2 (K := N) (by omega), Finset.mul_sum]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, PowerSeries.coeff_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_pow]; ring

theorem coeff_QQ (F : PowerSeries ℝ) {N : ℕ} (hN : 0 < N) (i : ℕ) :
    (QQ G F N).coeff i = (N : ℝ) ^ i / (i.factorial : ℝ) * PowerSeries.coeff (N - 1) (F * G ^ i) := by
  unfold QQ
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases h : i < N
  · rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro h'; exact absurd (Finset.mem_range.2 h) h'
  · rw [coeff_mul_pow_zero hG F (by omega), mul_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [Finset.mem_range] at hb
    rw [if_neg (by omega), mul_zero]

theorem derivative_QQ (F : PowerSeries ℝ) {N : ℕ} (hN : 0 < N) : Polynomial.derivative (QQ G F N) = Polynomial.C (N : ℝ) * QQ G (F * G) N := by
  ext i
  rw [Polynomial.coeff_derivative, Polynomial.coeff_C_mul, coeff_QQ hG F hN, coeff_QQ hG (F * G) hN, pow_succ, pow_succ', ← mul_assoc F, Nat.factorial_succ]
  have h1 : ((i.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h2 : ((i : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

theorem eval_pp (H : PowerSeries ℝ) {N : ℕ} (hN : 0 < N) (s : ℝ) :
    (pp G H N).eval s = 1 / (N : ℝ) * PowerSeries.coeff (N - 1) (PowerSeries.derivative H * EX G (N * s)) := by
  rw [pp, Polynomial.eval_mul, Polynomial.eval_C, eval_QQ hG _ hN]

theorem eval_pp' (H : PowerSeries ℝ) {N : ℕ} (hN : 0 < N) (s : ℝ) : (pp G H N).eval s = PowerSeries.coeff N (H.subst (US hG s)) := by
  have h : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [eval_pp hG H hN, lagrange hG s N hN]
  field_simp

theorem eval_pp_zero (H : PowerSeries ℝ) {N : ℕ} (hN : 0 < N) : (pp G H N).eval 0 = PowerSeries.coeff N H := by
  have h : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [eval_pp hG H hN, mul_zero, EX_zero hG, mul_one, PowerSeries.coeff_derivative, Nat.sub_add_cancel hN, Nat.cast_sub hN]
  push_cast
  field_simp
  ring

theorem map_ser_pp {H : PowerSeries ℝ} (hH : PowerSeries.constantCoeff H = 0) (s : ℝ) :
    PowerSeries.map (Polynomial.evalRingHom s) (ser (pp G H)) = H.subst (US hG s) := by
  ext n
  rw [PowerSeries.coeff_map]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : PowerSeries.constantCoeff (H.subst (US hG s)) = 0 := PowerSeries.constantCoeff_subst_eq_zero (US_zero hG s) H hH
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply, this]
    simp [ser]
  · rw [← eval_pp' hG H hn]
    simp [ser, hn.ne']

/-- **The partial differential equation** `d/ds P = z d/dz Γ(P)`, coefficient by coefficient. -/
theorem pde {H Γ : PowerSeries ℝ} (hH : PowerSeries.constantCoeff H = 0) (h0 : PowerSeries.coeff 0 Γ = 0) (h1 : PowerSeries.coeff 1 Γ = 0)
    (hΓ : PowerSeries.derivative (Γ.subst H) = PowerSeries.derivative H * G) {N K : ℕ} (hN : 0 < N) (hK : N ≤ K) :
    Polynomial.derivative (pp G H N) = (N : Polynomial ℝ) * ∑ j ∈ Finset.Icc 2 K, Polynomial.C (PowerSeries.coeff j Γ) * PowerSeries.coeff N (ser (pp G H) ^ j) := by
  refine Polynomial.funext fun s => ?_
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hsu : PowerSeries.HasSubst (US hG s) := PowerSeries.HasSubst.of_constantCoeff_zero' (US_zero hG s)
  have hsH : PowerSeries.HasSubst H := PowerSeries.HasSubst.of_constantCoeff_zero' hH
  have hPc : PowerSeries.constantCoeff (H.subst (US hG s)) = 0 := PowerSeries.constantCoeff_subst_eq_zero (US_zero hG s) H hH
  have L : (Polynomial.derivative (pp G H N)).eval s = (N : ℝ) * PowerSeries.coeff N (Γ.subst (H.subst (US hG s))) := by
    rw [pp, Polynomial.derivative_C_mul, derivative_QQ hG _ hN, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, eval_QQ hG _ hN, ← hΓ,
      lagrange hG s N hN, PowerSeries.subst_comp_subst_apply hsH hsu]
    field_simp
  rw [L, coeff_subst_range hPc Γ N (K := K + 1) (by omega), Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_finsetSum]
  congr 1
  symm
  rw [Finset.sum_congr rfl (g := fun j => PowerSeries.coeff j Γ * PowerSeries.coeff N ((H.subst (US hG s)) ^ j))]
  · refine Finset.sum_subset ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro j hj hj'
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc] at hj'
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl
      · rw [h0, zero_mul]
      · rw [h1, zero_mul]
  · intro j _
    rw [Polynomial.eval_mul, Polynomial.eval_C, ← map_ser_pp hG hH s, ← map_pow, PowerSeries.coeff_map]
    rfl

end

/-! ### Integrals and inverse substitutions -/

/-- The integral from `0`. -/
noncomputable def itg (F : PowerSeries ℝ) : PowerSeries ℝ := PowerSeries.mk fun n => if n = 0 then 0 else PowerSeries.coeff (n - 1) F / (n : ℝ)

theorem derivative_itg (F : PowerSeries ℝ) : PowerSeries.derivative (itg F) = F := by
  ext n
  have : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [PowerSeries.coeff_derivative, itg, PowerSeries.coeff_mk, if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel]
  push_cast
  field_simp

theorem coeff_zero_itg (F : PowerSeries ℝ) : PowerSeries.coeff 0 (itg F) = 0 := by simp [itg]
theorem coeff_one_itg (F : PowerSeries ℝ) : PowerSeries.coeff 1 (itg F) = PowerSeries.constantCoeff F := by simp [itg]

theorem constantCoeff_itg (F : PowerSeries ℝ) : PowerSeries.constantCoeff (itg F) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_itg]

theorem exists_rightDiv {H : PowerSeries ℝ} (hH : PowerSeries.constantCoeff H = 0) (hH1 : PowerSeries.coeff 1 H = 1)
    (hG : PowerSeries.constantCoeff G = 0) : ∃ g : PowerSeries ℝ, PowerSeries.constantCoeff g = 0 ∧ g.subst H = G := by
  have hu : IsUnit (PowerSeries.coeff 1 H) := by rw [hH1]; exact isUnit_one
  have hs : PowerSeries.HasSubst (H.substInvOfIsUnit hu) := PowerSeries.HasSubst.substInvOfIsUnit _ _
  refine ⟨G.subst (H.substInvOfIsUnit hu), PowerSeries.constantCoeff_subst_eq_zero (PowerSeries.constantCoeff_substInvOfIsUnit _ _) G hG, ?_⟩
  rw [PowerSeries.subst_comp_subst_apply hs (PowerSeries.HasSubst.of_constantCoeff_zero' hH), PowerSeries.subst_substInvOfIsUnit_left _ hH, PowerSeries.X_subst]

theorem EX_one_logOf {φ : PowerSeries ℝ} (h : PowerSeries.constantCoeff φ = 1) : EX (PowerSeries.logOf φ) 1 = φ := by
  have hs : PowerSeries.HasSubst (φ - 1) := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [h])
  unfold EX
  rw [PowerSeries.rescale_one, RingHom.id_apply, PowerSeries.logOf_eq, ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.log hs, PowerSeries.subst_exp_log,
    PowerSeries.subst_add hs, PowerSeries.subst_X hs, ← PowerSeries.coe_substAlgHom hs, map_one]
  ring

/-- Every sequence with `f 1 = 1` is the value at `s = 1` of a one-parameter family. -/
theorem gen_exists (f : ℕ → ℝ) (hf : f 1 = 1) :
    ∃ g : PowerSeries ℝ, PowerSeries.constantCoeff g = 0 ∧ ∀ n, 0 < n → (pp g PowerSeries.X n).eval 1 = f n := by
  set φ : PowerSeries ℝ := ser f with hφ
  have φ0 : PowerSeries.constantCoeff φ = 0 := by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [hφ, ser]
  have φ1 : PowerSeries.coeff 1 φ = 1 := by simp [hφ, ser, hf]
  have hu : IsUnit (PowerSeries.coeff 1 φ) := by rw [φ1]; exact isUnit_one
  set K := φ.substInvOfIsUnit hu with hK
  have K0 : PowerSeries.constantCoeff K = 0 := PowerSeries.constantCoeff_substInvOfIsUnit _ _
  obtain ⟨K₁, hK₁⟩ := PowerSeries.X_dvd_iff.2 K0
  have K1 : PowerSeries.constantCoeff K₁ = 1 := by
    have h1 : PowerSeries.coeff 1 K = 1 := by
      rw [hK, PowerSeries.coeff_one_substInvOfIsUnit]
      have : hu.unit = 1 := Units.ext φ1
      rw [this]; simp
    rw [hK₁, show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h1
    exact h1
  have K2 : PowerSeries.constantCoeff K₁⁻¹ = 1 := by rw [PowerSeries.constantCoeff_inv, K1, inv_one]
  set g := PowerSeries.logOf K₁⁻¹ with hg
  have g0 : PowerSeries.constantCoeff g = 0 := PowerSeries.constantCoeff_logOf K2
  have e1 : EX g (-1) = K₁ := by
    have h1 : EX g (-1) * EX g 1 = 1 := by rw [EX_mul g0]; norm_num; exact EX_zero g0
    rw [EX_one_logOf K2] at h1
    have h2 : K₁ * K₁⁻¹ = 1 := PowerSeries.mul_inv_cancel K₁ (by rw [K1]; exact one_ne_zero)
    calc EX g (-1) = EX g (-1) * (K₁ * K₁⁻¹) := by rw [h2, mul_one]
      _ = (EX g (-1) * K₁⁻¹) * K₁ := by ring
      _ = K₁ := by rw [h1, one_mul]
  have e2 : GS g 1 = K := by rw [GS, e1, hK₁]
  have e3 : US g0 1 = φ := by
    symm
    refine PowerSeries.eq_substInvOfIsUnit_of_subst_eq_X _ (GS_zero g0 1) (GS_one g0 1) (PowerSeries.HasSubst.of_constantCoeff_zero' φ0) ?_
    rw [e2]
    exact PowerSeries.subst_substInvOfIsUnit_left _ φ0 hu
  refine ⟨g, g0, fun n hn => ?_⟩
  rw [eval_pp' g0 _ hn, PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' (US_zero g0 1)), e3]
  simp [hφ, ser, hn.ne']

/-! ### Flows in the symmetric group -/

section Sym
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem mulf_congr {R : Type*} [CommRing R] {f f' : ℕ → R} (h : ∀ n, 0 < n → f n = f' n) : (mulf f : Perm α → R) = mulf f' := by
  funext w
  refine Finset.prod_congr rfl fun C hC => ?_
  obtain ⟨z, rfl⟩ := mem_cyc.1 hC
  exact h _ (by rw [card_orb]; exact per_pos w z)

theorem eval_mulf (f : ℕ → Polynomial ℝ) (s : ℝ) (w : Perm α) : (mulf f w).eval s = mulf (fun n => (f n).eval s) w := by
  unfold mulf
  rw [Polynomial.eval_prod]

theorem mulf_one {R : Type*} [CommRing R] {f : ℕ → R} (h : f 1 = 1) : mulf f (1 : Perm α) = 1 := by
  refine Finset.prod_eq_one fun C hC => ?_
  obtain ⟨z, rfl⟩ := mem_cyc.1 hC
  rw [card_orb, per_eq_one_iff.2 rfl, h]

theorem mulf_X (w : Perm α) : mulf (fun n => PowerSeries.coeff n (PowerSeries.X : PowerSeries ℝ)) w = unitFn w := by
  unfold unitFn
  split_ifs with h
  · subst h; exact mulf_one (by simp)
  · have : ∃ x, w x ≠ x := by
      by_contra h'
      push Not at h'
      exact h (by ext x; simp [h' x])
    obtain ⟨x, hx⟩ := this
    rw [mulf_eq _ w x, PowerSeries.coeff_X, if_neg (one_lt_per hx).ne', zero_mul]

/-- The one-parameter group with the generator series `g`. -/
theorem isFlow_pp {g : PowerSeries ℝ} (g0 : PowerSeries.constantCoeff g = 0) :
    IsFlow (tl : Perm α → ℕ) (kap fun j => PowerSeries.coeff j (itg g)) (mulf (pp g PowerSeries.X)) where
  gen_one := by simp [kap]
  deriv := by
    refine deriv_mulf _ _ fun n hn hn' => ?_
    refine pde g0 (by simp) (coeff_zero_itg g) (by rw [coeff_one_itg, g0]) ?_ hn hn'
    rw [PowerSeries.X_subst, derivative_itg]
    simp
  zero w := by
    rw [eval_mulf, ← mulf_X w]
    exact congrFun (mulf_congr fun n hn => eval_pp_zero g0 _ hn) w

/-- **Master identity.** If `g ∘ H = G`, then `p_N(s) = (1/N) [y^(N-1)] H' exp (N s G)` is `alpha * phi^s` at the `N`-cycle; stated for all permutations. -/
theorem master {H g : PowerSeries ℝ} (hG : PowerSeries.constantCoeff G = 0) (hH : PowerSeries.constantCoeff H = 0) (g0 : PowerSeries.constantCoeff g = 0) (hg : g.subst H = G)
    (s : ℝ) (w : Perm α) :
    mulf (fun n => (pp G H n).eval s) w = conv tl (mulf fun n => PowerSeries.coeff n H) (rpow tl (mulf fun n => (pp g PowerSeries.X n).eval 1) s) w := by
  have hP : ∀ w : Perm α, Polynomial.derivative (mulf (pp G H) w) = conv tl (mulf (pp G H)) (fun v => Polynomial.C (kap (fun j => PowerSeries.coeff j (itg g)) v)) w := by
    refine deriv_mulf _ _ fun n hn hn' => ?_
    refine pde hG hH (coeff_zero_itg g) (by rw [coeff_one_itg, g0]) ?_ hn hn'
    rw [PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hH), derivative_itg, hg, mul_comm]
  have := flow_shift isLen_tl (isFlow_pp (α := α) g0) hP s w
  rw [eval_mulf] at this
  rw [this]
  congr 1
  · funext v
    rw [eval_mulf]
    exact congrFun (mulf_congr fun n hn => eval_pp_zero hG _ hn) v
  · funext v
    rw [(isFlow_pp (α := α) g0).eval_eq isLen_tl s v]
    congr 1
    funext v
    rw [eval_mulf]

/-- The real powers of a multiplicative function are multiplicative. -/
theorem rpow_mulf {g : PowerSeries ℝ} (g0 : PowerSeries.constantCoeff g = 0) (x : ℝ) (w : Perm α) :
    rpow tl (mulf fun n => (pp g PowerSeries.X n).eval 1) x w = mulf (fun n => (pp g PowerSeries.X n).eval x) w := by
  rw [← eval_mulf, (isFlow_pp (α := α) g0).eval_eq isLen_tl x w]
  congr 1
  funext v
  rw [eval_mulf]

theorem cyc_transitive {w : Perm α} (hw : ∀ x y, w.SameCycle x y) (x : α) : cyc w = {Finset.univ} := by
  ext C
  rw [mem_cyc, Finset.mem_singleton]
  have h : ∀ z, orb w z = Finset.univ := fun z => Finset.eq_univ_iff_forall.2 fun t => mem_orb.2 (hw z t)
  constructor
  · rintro ⟨z, rfl⟩; exact h z
  · rintro rfl; exact ⟨x, h x⟩

theorem mulf_transitive {R : Type*} [CommRing R] (f : ℕ → R) {w : Perm α} (hw : ∀ x y, w.SameCycle x y) (x : α) : mulf f w = f (Fintype.card α) := by
  unfold mulf
  rw [cyc_transitive hw x, Finset.prod_singleton, Finset.card_univ]

/-! ### The multiplicative functions in terms of the cycle type of Mathlib -/

/-- **The multiplicative function** with the value `f k` on a cycle of length `k ≥ 2`: the product over the cycles of `w`. (Type `A_(k-1)` is a cycle of length `k`.) -/
noncomputable def multA (f : ℕ → ℝ) (w : Perm α) : ℝ := (w.cycleType.map f).prod

theorem multA_eq {f : ℕ → ℝ} (hf : f 1 = 1) (w : Perm α) : multA f w = mulf f w := by
  classical
  have h1 : mulf f w = ∏ C ∈ (cyc w).filter fun C => C.card ≠ 1, f C.card := by
    unfold mulf
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun C _ => ?_
    split_ifs with h
    · rfl
    · push Not at h; rw [h, hf]
  have h2 : multA f w = ∏ c ∈ w.cycleFactorsFinset, f c.support.card := by
    unfold multA
    rw [cycleType_def, Multiset.map_map]
    rfl
  have key : ∀ c ∈ w.cycleFactorsFinset, ∀ a ∈ c.support, c.support = orb w a ∧ w a ≠ a := by
    intro c hc a ha
    have e := cycle_is_cycleOf ha hc
    have hwa : a ∈ w.support := mem_cycleFactorsFinset_support_le hc ha
    refine ⟨?_, mem_support.1 hwa⟩
    ext y
    rw [e, mem_support_cycleOf_iff, mem_orb]
    exact ⟨fun h => h.1, fun h => ⟨h, hwa⟩⟩
  rw [h1, h2]
  refine Finset.prod_bij (fun c _ => c.support) ?_ ?_ ?_ ?_
  · intro c hc
    obtain ⟨a, ha⟩ := (mem_cycleFactorsFinset_iff.1 hc).1.nonempty_support
    obtain ⟨e, hne⟩ := key c hc a ha
    rw [Finset.mem_filter, e, card_orb]
    exact ⟨orb_mem_cyc w a, (one_lt_per hne).ne'⟩
  · intro c hc c' hc' h
    obtain ⟨a, ha⟩ := (mem_cycleFactorsFinset_iff.1 hc).1.nonempty_support
    rw [cycle_is_cycleOf ha hc, cycle_is_cycleOf (h ▸ ha) hc']
  · intro C hC
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hC
    obtain ⟨z, rfl⟩ := mem_cyc.1 h3
    have hz : w z ≠ z := fun h => h4 (by rw [card_orb]; exact per_eq_one_iff.2 h)
    have hz' : z ∈ w.support := mem_support.2 hz
    refine ⟨w.cycleOf z, cycleOf_mem_cycleFactorsFinset_iff.2 hz', ?_⟩
    ext y
    rw [mem_support_cycleOf_iff, mem_orb]
    exact ⟨fun h => h.1, fun h => ⟨h, hz'⟩⟩
  · intro c _; rfl

theorem multA_norm (f : ℕ → ℝ) : (multA f : Perm α → ℝ) = mulf fun n => if n = 1 then 1 else f n := by
  funext w
  rw [← multA_eq (by simp)]
  unfold multA
  congr 1
  refine Multiset.map_congr rfl fun n hn => ?_
  rw [if_neg]
  have := two_le_of_mem_cycleType hn
  omega

end Sym

/-- no cited theorem. For every multiplicative function `chi` (values `f k` on the cycles of length `k`) there are multiplicative functions
`alpha`, `omega` such that `chi^(s + a/N) = alpha * omega^s` at each `N`-cycle, for all `N ≥ 1` and all real `s`. -/
theorem theorem4 (a : ℝ) (f : ℕ → ℝ) : ∃ α ω : ℕ → ℝ, ∀ N : ℕ, 0 < N → ∀ c : Perm (Fin N), (∀ i j, c.SameCycle i j) → ∀ s : ℝ,
    rpow tl (multA f) (s + a / N) c = conv tl (multA α) (rpow tl (multA ω) s) c := by
  obtain ⟨G, hG, hGf⟩ := gen_exists (fun n => if n = 1 then 1 else f n) (by simp)
  set H := itg (EX G a) with hH
  have H0 : PowerSeries.constantCoeff H = 0 := constantCoeff_itg _
  have H1 : PowerSeries.coeff 1 H = 1 := by rw [hH, coeff_one_itg, constantCoeff_EX hG]
  obtain ⟨g, g0, hg⟩ := exists_rightDiv H0 H1 hG
  refine ⟨fun n => PowerSeries.coeff n H, fun n => (pp g PowerSeries.X n).eval 1, fun N hN c hc s => ?_⟩
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hω : (pp g PowerSeries.X 1).eval 1 = 1 := by
    rw [eval_pp g0 _ one_pos]; simp [constantCoeff_EX g0]
  have e1 : (multA (fun n => PowerSeries.coeff n H) : Perm (Fin N) → ℝ) = mulf fun n => PowerSeries.coeff n H := funext fun w => multA_eq H1 w
  have e2 : (multA (fun n => (pp g PowerSeries.X n).eval 1) : Perm (Fin N) → ℝ) = mulf fun n => (pp g PowerSeries.X n).eval 1 := funext fun w => multA_eq hω w
  have e3 : (multA f : Perm (Fin N) → ℝ) = mulf fun n => (pp G PowerSeries.X n).eval 1 := by
    rw [multA_norm]; exact mulf_congr fun n hn => (hGf n hn).symm
  rw [e1, e2, e3, ← master hG H0 g0 hg, rpow_mulf hG, mulf_transitive _ hc ⟨0, hN⟩, mulf_transitive _ hc ⟨0, hN⟩, Fintype.card_fin, eval_pp hG _ hN, eval_pp hG _ hN, hH, derivative_itg,
    EX_mul hG]
  congr 3
  simp only [PowerSeries.derivative_X, one_mul]
  congr 1
  field_simp
  ring

end FUSSJ

namespace FUSSJ
open Equiv Equiv.Perm

/-! ### Lemma 1: the top terms -/

section Top
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ℓ : G → ℕ} {R : Type*} [CommRing R]

/-- `v ≤ w` in the absolute order (`w = v (v⁻¹ w)` is reduced). -/
def AbsLe (ℓ : G → ℕ) (v w : G) : Prop := ℓ v + ℓ (v⁻¹ * w) = ℓ w

theorem AbsLe.trans (hℓ : IsLen ℓ) {v u w : G} (h : AbsLe ℓ v u) (h' : AbsLe ℓ u w) : AbsLe ℓ v w := by
  unfold AbsLe at *
  have h1 := hℓ.mul_le (v⁻¹ * u) (u⁻¹ * w)
  have h2 := hℓ.mul_le v (v⁻¹ * w)
  rw [show v⁻¹ * u * (u⁻¹ * w) = v⁻¹ * w by group] at h1
  rw [mul_inv_cancel_left] at h2
  omega

theorem AbsLe.quot (hc : ∀ g h, ℓ (g * h * g⁻¹) = ℓ h) {u w : G} (h : AbsLe ℓ u w) : AbsLe ℓ (u⁻¹ * w) w := by
  unfold AbsLe at *
  have h1 := hc w⁻¹ u
  rw [show (u⁻¹ * w)⁻¹ * w = w⁻¹ * u * w⁻¹⁻¹ by group, h1]
  omega

theorem AbsLe.lt (hℓ : IsLen ℓ) {v w : G} (h : AbsLe ℓ v w) (hne : v ≠ w) : ℓ v < ℓ w := by
  unfold AbsLe at h
  have : ℓ (v⁻¹ * w) ≠ 0 := fun h0 => hne (inv_mul_eq_one.1 (hℓ.eq_one _ h0))
  omega

theorem npow_one (hℓ : IsLen ℓ) {Φ : G → R} (h : Φ 1 = 1) (m : ℕ) : npow ℓ Φ m 1 = 1 := by
  induction m with
  | zero => simp [npow, unitFn]
  | succ m ih =>
    change conv ℓ Φ (npow ℓ Φ m) 1 = 1
    unfold conv
    rw [Finset.sum_eq_single 1]
    · simp [hℓ.one, h, ih]
    · intro u _ hu
      rw [if_neg]
      rw [hℓ.one]
      intro h0
      exact hu (hℓ.eq_one u (by omega))
    · simp

/-- The powers at `x` use only the values on the interval `[1, x]`. -/
theorem npow_congr (hℓ : IsLen ℓ) (hc : ∀ g h, ℓ (g * h * g⁻¹) = ℓ h) {Φ Φ' : G → R} (m : ℕ) : ∀ x : G, (∀ v, AbsLe ℓ v x → Φ v = Φ' v) → npow ℓ Φ m x = npow ℓ Φ' m x := by
  induction m with
  | zero => intro x _; rfl
  | succ m ih =>
    intro x hx
    change conv ℓ Φ (npow ℓ Φ m) x = conv ℓ Φ' (npow ℓ Φ' m) x
    unfold conv
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs with hu
    · rw [hx u hu, ih _ fun v hv => hx v (hv.trans hℓ (AbsLe.quot hc hu))]
    · rfl

/-- Two convolutions with the same values below `w` differ at `w` by the top terms only. -/
theorem conv_diff (hℓ : IsLen ℓ) (hc : ∀ g h, ℓ (g * h * g⁻¹) = ℓ h) {F F' H H' : G → R} {w : G} (hw : w ≠ 1)
    (hF : ∀ v, AbsLe ℓ v w → v ≠ w → F v = F' v) (hH : ∀ v, AbsLe ℓ v w → v ≠ w → H v = H' v) :
    conv ℓ F H w - conv ℓ F' H' w = (F w - F' w) * H 1 + F 1 * (H w - H' w) := by
  have h1w : AbsLe ℓ 1 w := by unfold AbsLe; simp [hℓ.one]
  have hF1 := hF 1 h1w hw.symm
  have hH1 := hH 1 h1w hw.symm
  unfold conv
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_add w 1 hw]
  · simp [hℓ.one, hF1, hH1]; ring
  · rintro u - ⟨hu1, hu2⟩
    split_ifs with hu
    · rw [hF u hu hu1, hH _ (AbsLe.quot hc hu), sub_self]
      intro h
      exact hu2 (by simpa using h)
    · exact sub_self 0
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

theorem npow_diff (hℓ : IsLen ℓ) (hc : ∀ g h, ℓ (g * h * g⁻¹) = ℓ h) {Φ Φ' : G → R} {w : G} (hw : w ≠ 1) (h1 : Φ 1 = 1)
    (hΦ : ∀ v, AbsLe ℓ v w → v ≠ w → Φ v = Φ' v) (m : ℕ) : npow ℓ Φ m w - npow ℓ Φ' m w = m * (Φ w - Φ' w) := by
  induction m with
  | zero => simp [npow]
  | succ m ih =>
    change conv ℓ Φ (npow ℓ Φ m) w - conv ℓ Φ' (npow ℓ Φ' m) w = _
    rw [conv_diff hℓ hc hw hΦ, ih, npow_one hℓ h1, h1]
    · push_cast; ring
    · intro v hv hne
      refine npow_congr hℓ hc m v fun u hu => hΦ u (hu.trans hℓ hv) ?_
      rintro rfl
      have h2 := AbsLe.lt hℓ hv hne
      unfold AbsLe at hu
      omega

/-- Two pairs of functions with the same values below `w`: only the top terms differ. -/
theorem top_diff (hℓ : IsLen ℓ) (hc : ∀ g h, ℓ (g * h * g⁻¹) = ℓ h) {A A' Φ Φ' : G → R} {w : G} (hw : w ≠ 1) (hA : A 1 = 1) (h1 : Φ 1 = 1)
    (hAA : ∀ v, AbsLe ℓ v w → v ≠ w → A v = A' v) (hΦ : ∀ v, AbsLe ℓ v w → v ≠ w → Φ v = Φ' v) (m : ℕ) :
    conv ℓ A (npow ℓ Φ m) w - conv ℓ A' (npow ℓ Φ' m) w = (A w - A' w) + m * (Φ w - Φ' w) := by
  rw [conv_diff hℓ hc hw hAA, npow_diff hℓ hc hw h1 hΦ, npow_one hℓ h1, hA]
  · ring
  · intro v hv hne
    refine npow_congr hℓ hc m v fun u hu => hΦ u (hu.trans hℓ hv) ?_
    rintro rfl
    have h2 := AbsLe.lt hℓ hv hne
    unfold AbsLe at hu
    omega

/-- The function `F` with the value `0` in place of `F w`. -/
def cut (w : G) (F : G → R) (v : G) : R := if v = w then 0 else F v

theorem top_terms (hℓ : IsLen ℓ) (hc : ∀ g h, ℓ (g * h * g⁻¹) = ℓ h) {A Φ : G → R} {w : G} (hw : w ≠ 1) (hA : A 1 = 1) (h1 : Φ 1 = 1) (m : ℕ) :
    conv ℓ A (npow ℓ Φ m) w = A w + m * Φ w + conv ℓ (cut w A) (npow ℓ (cut w Φ) m) w := by
  have := top_diff (A' := cut w A) (Φ' := cut w Φ) hℓ hc hw hA h1 (fun v _ h => by simp [cut, h]) (fun v _ h => by simp [cut, h]) m
  simp only [cut, if_true, sub_zero] at this ⊢
  rw [← this]; ring

/-- two levels determine the top values. -/
theorem two_levels (hℓ : IsLen ℓ) (hc : ∀ g h, ℓ (g * h * g⁻¹) = ℓ h) {A A' Φ Φ' : G → ℝ} {w : G} (hw : w ≠ 1) (hA : A 1 = 1) (h1 : Φ 1 = 1)
    (hAA : ∀ v, AbsLe ℓ v w → v ≠ w → A v = A' v) (hΦ : ∀ v, AbsLe ℓ v w → v ≠ w → Φ v = Φ' v) {m₁ m₂ : ℕ} (hm : m₁ ≠ m₂)
    (e₁ : conv ℓ A (npow ℓ Φ m₁) w = conv ℓ A' (npow ℓ Φ' m₁) w) (e₂ : conv ℓ A (npow ℓ Φ m₂) w = conv ℓ A' (npow ℓ Φ' m₂) w) : A w = A' w ∧ Φ w = Φ' w := by
  have h₁ := top_diff hℓ hc hw hA h1 hAA hΦ m₁
  have h₂ := top_diff hℓ hc hw hA h1 hAA hΦ m₂
  rw [e₁, sub_self] at h₁
  rw [e₂, sub_self] at h₂
  have h₃ : ((m₁ : ℝ) - m₂) * (Φ w - Φ' w) = 0 := by linear_combination h₂ - h₁
  have h₄ : (m₁ : ℝ) - m₂ ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hm)
  have h₅ : Φ w - Φ' w = 0 := (mul_eq_zero.1 h₃).resolve_left h₄
  rw [h₅, mul_zero, add_zero] at h₁
  exact ⟨by linarith, by linarith⟩

end Top

/-! ### Lemma 1 in type `A`, with the values on the smaller cycles -/

section TopA

theorem swap_conj {α : Type*} [DecidableEq α] (g t : Perm α) (h : t ∈ {t : Perm α | t.IsSwap}) : g * t * g⁻¹ ∈ {t : Perm α | t.IsSwap} := by
  obtain ⟨x, y, hxy, rfl⟩ := h
  refine ⟨g x, g y, fun h => hxy (g.injective h), ?_⟩
  exact (Equiv.swap_apply_apply g x y).symm

theorem tl_conj {α : Type*} [Fintype α] [DecidableEq α] (g h : Perm α) : tl (g * h * g⁻¹) = tl h := wl_conj swaps_gen swap_conj g h

theorem multA_one {α : Type*} [Fintype α] [DecidableEq α] (f : ℕ → ℝ) : multA f (1 : Perm α) = 1 := by simp [multA]

theorem multA_transitive {N : ℕ} (hN : 2 ≤ N) (f : ℕ → ℝ) {c : Perm (Fin N)} (hc : ∀ i j, c.SameCycle i j) : multA f c = f N := by
  rw [multA_norm, mulf_transitive _ hc ⟨0, by omega⟩, Fintype.card_fin, if_neg (by omega)]

theorem tl_transitive {N : ℕ} (hN : 0 < N) {c : Perm (Fin N)} (hc : ∀ i j, c.SameCycle i j) : tl c + 1 = N := by
  have := tl_add_card c
  rwa [cyc_transitive hc ⟨0, hN⟩, Finset.card_singleton, Fintype.card_fin] at this

/-- Below an `N`-cycle all cycles have fewer than `N` points. -/
theorem multA_below {N : ℕ} (hN : 2 ≤ N) {c v : Perm (Fin N)} (hc : ∀ i j, c.SameCycle i j) (hv : AbsLe tl v c) (hne : v ≠ c) {f f' : ℕ → ℝ}
    (h : ∀ k, 2 ≤ k → k < N → f k = f' k) : multA f v = multA f' v := by
  rw [multA_norm, multA_norm]
  refine Finset.prod_congr rfl fun C hC => ?_
  obtain ⟨z, rfl⟩ := mem_cyc.1 hC
  have h0 := per_pos v z
  rw [card_orb]
  change (if per v z = 1 then (1 : ℝ) else f (per v z)) = if per v z = 1 then 1 else f' (per v z)
  split_ifs with h1
  · rfl
  · refine h _ (by omega) (lt_of_le_of_ne ((per_le_card v z).trans_eq (Fintype.card_fin N)) fun h2 => ?_)
    have h3 : orb v z = Finset.univ := (Finset.card_eq_iff_eq_univ _).1 (by rw [card_orb, h2, Fintype.card_fin])
    have h4 : ∀ i j, v.SameCycle i j := fun i j => by
      have hi : i ∈ orb v z := h3 ▸ Finset.mem_univ i
      have hj : j ∈ orb v z := h3 ▸ Finset.mem_univ j
      exact (mem_orb.1 hi).symm.trans (mem_orb.1 hj)
    have h5 := tl_transitive (by omega) h4
    have h6 := tl_transitive (by omega) hc
    have h7 := AbsLe.lt isLen_tl hv hne
    omega

theorem ne_one_of_transitive {N : ℕ} (hN : 2 ≤ N) {c : Perm (Fin N)} (hc : ∀ i j, c.SameCycle i j) : c ≠ 1 := by
  rintro rfl
  have := tl_transitive (by omega) hc
  rw [isLen_tl.one] at this
  omega

/-- `(alpha * phi^m)(c_N) = alpha(N) + m phi(N) + R(m)`, and `R(m)` depends only on the values on the cycles of lengths `2, ..., N - 1`. -/
theorem top_terms_A {N : ℕ} (hN : 2 ≤ N) {c : Perm (Fin N)} (hc : ∀ i j, c.SameCycle i j) {α φ α' φ' : ℕ → ℝ}
    (hα : ∀ k, 2 ≤ k → k < N → α k = α' k) (hφ : ∀ k, 2 ≤ k → k < N → φ k = φ' k) (m : ℕ) :
    conv tl (multA α) (npow tl (multA φ) m) c - (α N + m * φ N) = conv tl (multA α') (npow tl (multA φ') m) c - (α' N + m * φ' N) := by
  have := top_diff isLen_tl tl_conj (ne_one_of_transitive hN hc) (multA_one α) (multA_one φ) (fun v hv hne => multA_below hN hc hv hne hα) (fun v hv hne => multA_below hN hc hv hne hφ) m
  simp only [multA_transitive hN _ hc] at this
  linear_combination this

end TopA

/-! ### Corollary 5 -/

/-- For each `G` and each shift `a` one pair `alpha`, `omega` has the values `(1/N) [y^(N-1)] exp ((N s + a) G(y))` at the `N`-cycles. -/
theorem shift_core {G : PowerSeries ℝ} (hG : PowerSeries.constantCoeff G = 0) (a : ℝ) : ∃ α ω : ℕ → ℝ, ∀ N : ℕ, 0 < N → ∀ c : Perm (Fin N), (∀ i j, c.SameCycle i j) → ∀ s : ℝ,
    conv tl (multA α) (rpow tl (multA ω) s) c = 1 / (N : ℝ) * PowerSeries.coeff (N - 1) (EX G (N * s + a)) := by
  set H := itg (EX G a) with hH
  have H0 : PowerSeries.constantCoeff H = 0 := constantCoeff_itg _
  have H1 : PowerSeries.coeff 1 H = 1 := by rw [hH, coeff_one_itg, constantCoeff_EX hG]
  obtain ⟨g, g0, hg⟩ := exists_rightDiv H0 H1 hG
  refine ⟨fun n => PowerSeries.coeff n H, fun n => (pp g PowerSeries.X n).eval 1, fun N hN c hc s => ?_⟩
  have hω : (pp g PowerSeries.X 1).eval 1 = 1 := by
    rw [eval_pp g0 _ one_pos]; simp [constantCoeff_EX g0]
  have e1 : (multA (fun n => PowerSeries.coeff n H) : Perm (Fin N) → ℝ) = mulf fun n => PowerSeries.coeff n H := funext fun w => multA_eq H1 w
  have e2 : (multA (fun n => (pp g PowerSeries.X n).eval 1) : Perm (Fin N) → ℝ) = mulf fun n => (pp g PowerSeries.X n).eval 1 := funext fun w => multA_eq hω w
  rw [e1, e2, ← master hG H0 g0 hg, mulf_transitive _ hc ⟨0, hN⟩, Fintype.card_fin, eval_pp hG _ hN, hH, derivative_itg, EX_mul hG, add_comm a]

/-- `P N m` is any double sequence, for the source `P(A_(N-1), m) = N(A_(N-1), m) / N!`; `M N` is the range of the levels `m` for the type `A_(N-1)`, and it holds all `m ≥ N - 1`. -/
theorem corollary5 (P : ℕ → ℕ → ℝ) (M : ℕ → Set ℕ) (hM : ∀ N m, 2 ≤ N → N ≤ m + 1 → m ∈ M N)
    (ROOT : ∀ N : ℕ, 2 ≤ N → ∃ q : Polynomial ℝ, q.eval (-2 / (N : ℝ)) = 0 ∧ ∀ m : ℕ, N ≤ m + 1 → P N m = q.eval (m : ℝ)) :
    (∃ α φ : ℕ → ℝ, ∀ N : ℕ, 2 ≤ N → ∀ c : Perm (Fin N), (∀ i j, c.SameCycle i j) → ∀ m ∈ M N, P N m = conv tl (multA α) (npow tl (multA φ) m) c) ↔
      ∃ G : PowerSeries ℝ, PowerSeries.constantCoeff G = 0 ∧ ∀ N : ℕ, 2 ≤ N → ∀ m ∈ M N, P N m = 1 / (N : ℝ) * PowerSeries.coeff (N - 1) (EX G (m * N + 2)) := by
  constructor
  · rintro ⟨α, φ, h⟩
    obtain ⟨g, g0, hgf⟩ := gen_exists (fun n => if n = 1 then 1 else φ n) (by simp)
    set H : PowerSeries ℝ := ser fun n => if n = 1 then 1 else α n with hH
    have H0 : PowerSeries.constantCoeff H = 0 := by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [hH, ser]
    set G : PowerSeries ℝ := g.subst H with hG
    have G0 : PowerSeries.constantCoeff G = 0 := PowerSeries.constantCoeff_subst_eq_zero H0 g g0
    have key : ∀ N : ℕ, 2 ≤ N → ∀ m ∈ M N, P N m = (pp G H N).eval (m : ℝ) := by
      intro N hN m hm
      obtain ⟨c, hc⟩ : ∃ c : Perm (Fin N), ∀ i j, c.SameCycle i j := by
        obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
        exact ⟨finRotate (k + 2), fun i j => isCycle_finRotate.sameCycle (by rw [← mem_support, support_finRotate]; exact Finset.mem_univ i) (by rw [← mem_support, support_finRotate]; exact Finset.mem_univ j)⟩
      rw [h N hN c hc m hm]
      have h1 := master (α := Fin N) G0 H0 g0 rfl (m : ℝ) c
      rw [mulf_transitive _ hc ⟨0, by omega⟩, Fintype.card_fin] at h1
      rw [h1, rpow_natCast isLen_tl _ (mulf_one (by rw [hgf 1 one_pos]; simp))]
      congr 1
      · rw [multA_norm]; exact mulf_congr fun n hn => by simp [hH, ser, hn.ne']
      · congr 1
        rw [multA_norm]; exact mulf_congr fun n hn => (hgf n hn).symm
    have key2 : PowerSeries.derivative H * EX G (-2) = 1 := by
      ext n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_EX G0, mul_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative]
        simp [hH, ser]
      · obtain ⟨q, hq, hq'⟩ := ROOT (n + 1) (by omega)
        have hn1 : (((n + 1 : ℕ)) : ℝ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
        have e : q = pp G H (n + 1) := by
          refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono (s := Set.range fun k : ℕ => ((n + k : ℕ) : ℝ)) ?_ (Set.infinite_range_of_injective fun a b hab => by
            have : n + a = n + b := by exact_mod_cast hab
            omega))
          rintro _ ⟨k, rfl⟩
          change q.eval _ = _
          rw [← hq' (n + k) (by omega), key (n + 1) (by omega) (n + k) (hM _ _ (by omega) (by omega))]
        rw [e, eval_pp G0 _ (show 0 < n + 1 by omega), Nat.add_sub_cancel, mul_div_cancel₀ _ hn1] at hq
        have := (mul_eq_zero.1 hq).resolve_left (one_div_ne_zero hn1)
        rw [this, PowerSeries.coeff_one, if_neg hn.ne']
    have key3 : PowerSeries.derivative H = EX G 2 := by
      calc PowerSeries.derivative H = PowerSeries.derivative H * (EX G (-2) * EX G 2) := by rw [EX_mul G0]; norm_num [EX_zero G0]
        _ = (PowerSeries.derivative H * EX G (-2)) * EX G 2 := by ring
        _ = EX G 2 := by rw [key2, one_mul]
    refine ⟨G, G0, fun N hN m hm => ?_⟩
    rw [key N hN m hm, eval_pp G0 _ (by omega), key3, EX_mul G0]
    congr 3
    ring
  · rintro ⟨G, G0, h⟩
    obtain ⟨α, ω, h'⟩ := shift_core G0 2
    refine ⟨α, ω, fun N hN c hc m hm => ?_⟩
    rw [h N hN m hm, ← rpow_natCast isLen_tl _ (multA_one ω), h' N (by omega) c hc]
    congr 3
    ring

end FUSSJ

namespace FUSSJ

/-! ### Every finite Coxeter group: Lemma 1 for the reflection length -/

section Cox
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

theorem refl_gen (g : W) : ∃ l : List W, (∀ t ∈ l, t ∈ {t : W | cs.IsReflection t}) ∧ l.prod = g := by
  obtain ⟨ω, rfl⟩ := cs.wordProd_surjective g
  refine ⟨ω.map cs.simple, ?_, rfl⟩
  intro t ht
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 ht
  exact cs.isReflection_simple i

theorem reflLength_eq (g : W) : F9.reflLength cs g = wl {t : W | cs.IsReflection t} g := rfl

theorem isLen_refl : IsLen (F9.reflLength cs) := isLen_wl (refl_gen cs)

theorem refl_conj (g h : W) : F9.reflLength cs (g * h * g⁻¹) = F9.reflLength cs h :=
  wl_conj (refl_gen cs) (fun g _ ht => ht.conj g) g h

end Cox

/-! ### The incidence algebra of the interval `[1, c]` -/

section Inc
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (ℓ : G → ℕ)

/-- The product in the incidence algebra: the sum over all `v` in the interval `[u, w]` of the absolute order. -/
def iconv (A B : G → G → ℝ) (u w : G) : ℝ := ∑ v : G, if ℓ (u⁻¹ * v) + ℓ (v⁻¹ * w) = ℓ (u⁻¹ * w) then A u v * B v w else 0

/-- The powers in the incidence algebra. -/
def ipow (Φ : G → G → ℝ) : ℕ → G → G → ℝ
  | 0 => fun u w => if u = w then 1 else 0
  | m + 1 => iconv ℓ Φ (ipow Φ m)

variable {ℓ}

/-- A function of the quotient `u⁻¹ v` gives the convolution on the group. -/
theorem iconv_quot (F H : G → ℝ) (w : G) : iconv ℓ (fun u v => F (u⁻¹ * v)) (fun u v => H (u⁻¹ * v)) 1 w = conv ℓ F H w := by
  unfold iconv conv
  simp

theorem ipow_nilp (hℓ : IsLen ℓ) {N : G → G → ℝ} (hN : ∀ u, N u u = 0) : ∀ (j : ℕ) (u w : G), ℓ (u⁻¹ * w) < j → ipow ℓ N j u w = 0
  | 0, u, w, h => by omega
  | j + 1, u, w, h => by
    change iconv ℓ N (ipow ℓ N j) u w = 0
    unfold iconv
    refine Finset.sum_eq_zero fun v _ => ?_
    split_ifs with hv
    · by_cases h1 : u = v
      · subst h1; rw [hN, zero_mul]
      · have : ℓ (u⁻¹ * v) ≠ 0 := fun h0 => h1 (inv_mul_eq_one.1 (hℓ.eq_one _ h0))
        rw [ipow_nilp hℓ hN j v w (by omega), mul_zero]
    · rfl

theorem iconv_sum_right (A : G → G → ℝ) (s : Finset ℕ) (c : ℕ → ℝ) (H : ℕ → G → G → ℝ) (u w : G) :
    iconv ℓ A (fun v w => ∑ i ∈ s, c i * H i v w) u w = ∑ i ∈ s, c i * iconv ℓ A (H i) u w := by
  simp only [iconv, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · simp

theorem iconv_congr_right {A H H' : G → G → ℝ} {u w : G} (h : ∀ v, ℓ (v⁻¹ * w) ≤ ℓ (u⁻¹ * w) → H v w = H' v w) : iconv ℓ A H u w = iconv ℓ A H' u w := by
  unfold iconv
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs with hv
  · rw [h v (by omega)]
  · rfl

theorem ipow_binom (hℓ : IsLen ℓ) {Φ : G → G → ℝ} (hΦ : ∀ u, Φ u u = 1) (K : ℕ) : ∀ (m : ℕ) (u w : G), ℓ (u⁻¹ * w) ≤ K →
    ipow ℓ Φ m u w = ∑ j ∈ Finset.range (K + 1), (m.choose j : ℝ) * ipow ℓ (fun u v => Φ u v - if u = v then 1 else 0) j u w
  | 0, u, w, hw => by
    rw [Finset.sum_eq_single 0]
    · simp [ipow]
    · intro b _ hb
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    · simp
  | m + 1, u, w, hw => by
    set N : G → G → ℝ := fun u v => Φ u v - if u = v then 1 else 0 with hNd
    have hN : ∀ u, N u u = 0 := fun u => by simp [hNd, hΦ]
    have e : ipow ℓ Φ (m + 1) u w = ipow ℓ Φ m u w + iconv ℓ N (ipow ℓ Φ m) u w := by
      change iconv ℓ Φ (ipow ℓ Φ m) u w = _
      have h0 : ipow ℓ Φ m u w = ∑ v : G, if ℓ (u⁻¹ * v) + ℓ (v⁻¹ * w) = ℓ (u⁻¹ * w) then (if u = v then 1 else 0) * ipow ℓ Φ m v w else 0 := by
        rw [Finset.sum_eq_single u]
        · simp [hℓ.one]
        · intro b _ hb; simp [hb.symm]
        · simp
      conv_rhs => rw [h0]
      unfold iconv
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> simp [hNd, *]
    rw [e, ipow_binom hℓ hΦ K m u w hw,
      iconv_congr_right (H' := fun v w => ∑ j ∈ Finset.range (K + 1), (m.choose j : ℝ) * ipow ℓ N j v w)
        (fun v hv => ipow_binom hℓ hΦ K m v w (hv.trans hw)), iconv_sum_right]
    have s1 : ∑ j ∈ Finset.range (K + 1), (m.choose j : ℝ) * iconv ℓ N (ipow ℓ N j) u w = ∑ j ∈ Finset.range K, (m.choose j : ℝ) * ipow ℓ N (j + 1) u w := by
      rw [Finset.sum_range_succ, show iconv ℓ N (ipow ℓ N K) u w = ipow ℓ N (K + 1) u w from rfl, ipow_nilp hℓ hN (K + 1) u w (by omega), mul_zero, add_zero]
      rfl
    rw [s1, Finset.sum_range_succ' _ K, Finset.sum_range_succ' _ K]
    simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, Finset.sum_add_distrib, Nat.choose_zero_right]
    ring

/-- `m ↦ (A * Φ^m)(u, w)` is a combination of the binomial coefficients `binom(m, j)`, `j ≤` the rank of `[u, w]`. -/
theorem iconv_ipow (hℓ : IsLen ℓ) (A : G → G → ℝ) {Φ : G → G → ℝ} (hΦ : ∀ u, Φ u u = 1) {K : ℕ} {u w : G} (hK : ℓ (u⁻¹ * w) ≤ K) :
    ∃ b : ℕ → ℝ, ∀ m, iconv ℓ A (ipow ℓ Φ m) u w = ∑ j ∈ Finset.range (K + 1), (m.choose j : ℝ) * b j := by
  refine ⟨fun j => iconv ℓ A (ipow ℓ (fun u v => Φ u v - if u = v then 1 else 0) j) u w, fun m => ?_⟩
  rw [← iconv_sum_right]
  exact iconv_congr_right fun v hv => ipow_binom hℓ hΦ K m v w (hv.trans hK)

/-- **The sixth difference vanishes** on an interval of rank at most `5`. -/
theorem sixth_difference (hℓ : IsLen ℓ) (A : G → G → ℝ) {Φ : G → G → ℝ} (hΦ : ∀ u, Φ u u = 1) {u w : G} (h5 : ℓ (u⁻¹ * w) ≤ 5) :
    iconv ℓ A (ipow ℓ Φ 1) u w - 6 * iconv ℓ A (ipow ℓ Φ 2) u w + 15 * iconv ℓ A (ipow ℓ Φ 3) u w - 20 * iconv ℓ A (ipow ℓ Φ 4) u w +
      15 * iconv ℓ A (ipow ℓ Φ 5) u w - 6 * iconv ℓ A (ipow ℓ Φ 6) u w + iconv ℓ A (ipow ℓ Φ 7) u w = 0 := by
  obtain ⟨b, hb⟩ := iconv_ipow hℓ A hΦ h5
  simp only [hb, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose]
  ring

end Inc

/-! ### The sentence (N*) -/

section Nstar
open F1 F16 F74 FUSSP1 FUSSRAY FUSSRED ROTCM

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

open Classical in
/-- `N(W, m)`: `A`, `A'` are facets and each vertex of `A` is linked with each vertex of `A'`. -/
noncomputable def numLinked (m : ℕ) (vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B) : ℕ :=
  ((P1OF.cpfL cs χ m ×ˢ P1OF.cpfL cs χ m).filter fun p => FUSSFAN.Pr cs χ m vt p.1 p.2).card

open Classical in
/-- The equation of (N*) for one group `W`, in the weakest reading: `alpha`, `phi` are any functions on the pairs of elements (so on the intervals of `NC(W) = [1, c]`), chosen for this `W`, with `phi = 1` on the
trivial intervals; `N(W, m) = |W| (alpha * phi^m)(1, c)` for all `m ≥ 1` with `2m + 4 > n`. -/
def NstarAt : Prop :=
  letI := Fintype.ofFinite W
  ∃ A Φ : W → W → ℝ, (∀ u, Φ u u = 1) ∧ ∀ (m : ℕ) (vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B), 1 ≤ m → Fintype.card B < 2 * m + 4 → FUSSFAN.Mdl cs χ m vt →
    (numLinked cs χ m vt : ℝ) = Nat.card W * iconv (F9.reflLength cs) A (ipow (F9.reflLength cs) Φ m) 1 (χ.prod true * χ.prod false)

/-- not proved in Lean. -/
def countsB5 : List (ℕ × ℕ) := [(1, 63504), (2, 357940), (3, 1291968), (4, 3599526), (5, 8442564), (6, 17511032), (7, 33122880)]

/-- **In rank at most `5` the equation of (N*) forces the sixth difference of the counts to be `0`**, for every finite Coxeter group and every reading of `alpha`, `phi`. -/
theorem nstar_sixth (hB : Fintype.card B ≤ 5) (h : NstarAt cs χ) (vt : ℕ → ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B) (hV : ∀ m, 1 ≤ m → FUSSFAN.Mdl cs χ m (vt m)) :
    (numLinked cs χ 1 (vt 1) : ℝ) - 6 * numLinked cs χ 2 (vt 2) + 15 * numLinked cs χ 3 (vt 3) - 20 * numLinked cs χ 4 (vt 4) + 15 * numLinked cs χ 5 (vt 5) -
      6 * numLinked cs χ 6 (vt 6) + numLinked cs χ 7 (vt 7) = 0 := by
  classical
  let _ := Fintype.ofFinite W
  obtain ⟨A, Φ, hΦ, hN⟩ := h
  have h5 : F9.reflLength cs (1⁻¹ * (χ.prod true * χ.prod false)) ≤ 5 := by
    have := F9.carter_reflLength_add_finrank_ker cs (1⁻¹ * (χ.prod true * χ.prod false))
    omega
  have key := sixth_difference (isLen_refl cs) A hΦ h5
  have e : ∀ m, 1 ≤ m → (numLinked cs χ m (vt m) : ℝ) = Nat.card W * iconv (F9.reflLength cs) A (ipow (F9.reflLength cs) Φ m) 1 (χ.prod true * χ.prod false) :=
    fun m hm => hN m (vt m) hm (by omega) (hV m hm)
  rw [e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega), e 5 (by omega), e 6 (by omega), e 7 (by omega)]
  linear_combination (Nat.card W : ℝ) * key

/-- if the numbers of linked pairs of facets of `CPF^(m)(B_5)`, `m = 1, ..., 7`, are `|W|` times the numbers of `countsB5`, then the equation of (N*) fails for `B_5`, for all
functions `alpha`, `phi`. -/
theorem nstar_B5 (cs : CoxeterSystem (CoxeterMatrix.B 5) W) (χ : Bicolouring cs) (vt : ℕ → ℤ × (Fin 5 →₀ ℝ) → (Fin 5 →₀ ℝ) → FUSS.FussVtx (Fin 5))
    (hV : ∀ m, 1 ≤ m → FUSSFAN.Mdl cs χ m (vt m)) (COUNTS : ∀ p ∈ countsB5, numLinked cs χ p.1 (vt p.1) = Nat.card W * p.2) : ¬ NstarAt cs χ := by
  intro h
  have key := nstar_sixth cs χ (by simp) h vt hV
  rw [COUNTS (1, 63504) (by simp [countsB5]), COUNTS (2, 357940) (by simp [countsB5]), COUNTS (3, 1291968) (by simp [countsB5]), COUNTS (4, 3599526) (by simp [countsB5]),
    COUNTS (5, 8442564) (by simp [countsB5]), COUNTS (6, 17511032) (by simp [countsB5]), COUNTS (7, 33122880) (by simp [countsB5])] at key
  push_cast at key
  have h0 : (Nat.card W : ℝ) * 12 = 0 := by linear_combination key
  have h1 : (Nat.card W : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  exact h1 (by linarith)

end Nstar

end FUSSJ

namespace FUSSJ
open Equiv Equiv.Perm

/-! ### Bridges: the real powers, the `N`-cycle, the types, the two forms of (N*) -/

section Pow
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ℓ : G → ℕ}

theorem npow_add (hℓ : IsLen ℓ) {R : Type*} [CommRing R] (F : G → R) (m k : ℕ) : npow ℓ F (m + k) = conv ℓ (npow ℓ F m) (npow ℓ F k) := by
  induction m with
  | zero => rw [Nat.zero_add]; exact (conv_unit_left hℓ _).symm
  | succ m ih =>
    calc npow ℓ F (m + 1 + k) = npow ℓ F (m + k + 1) := by congr 1; omega
      _ = conv ℓ F (npow ℓ F (m + k)) := rfl
      _ = conv ℓ F (conv ℓ (npow ℓ F m) (npow ℓ F k)) := by rw [ih]
      _ = conv ℓ (conv ℓ F (npow ℓ F m)) (npow ℓ F k) := (conv_assoc hℓ _ _ _).symm

/-- `x ↦ F^x(w)` is the only polynomial function with the values `F^m(w)` at the natural numbers `m`. -/
theorem rpow_unique (hℓ : IsLen ℓ) {F : G → ℝ} (hF : F 1 = 1) (w : G) (p : Polynomial ℝ) (hp : ∀ m : ℕ, p.eval (m : ℝ) = npow ℓ F m w) (x : ℝ) : p.eval x = rpow ℓ F x w := by
  obtain ⟨q, hq⟩ := rpow_poly (ℓ := ℓ) F w
  have : p = q := poly_eq_of_nat fun m => by rw [hp, hq, rpow_natCast hℓ F hF]
  rw [this, hq]

/-- `F^(x + y) = F^x * F^y` for all real `x`, `y`. -/
theorem rpow_add (hℓ : IsLen ℓ) {F : G → ℝ} (hF : F 1 = 1) (x y : ℝ) : rpow ℓ F (x + y) = conv ℓ (rpow ℓ F x) (rpow ℓ F y) := by
  choose q hq using rpow_poly (ℓ := ℓ) F
  have step : ∀ (k : ℕ) (x : ℝ) (w : G), rpow ℓ F (x + k) w = conv ℓ (rpow ℓ F x) (rpow ℓ F k) w := by
    intro k x w
    have e : (q w).comp (Polynomial.X + Polynomial.C (k : ℝ)) = conv ℓ q (fun v => Polynomial.C (rpow ℓ F k v)) w := by
      refine poly_eq_of_nat fun m => ?_
      rw [eval_conv, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, hq, ← Nat.cast_add, rpow_natCast hℓ F hF, npow_add hℓ]
      congr 1
      · funext v; rw [hq, rpow_natCast hℓ F hF]
      · funext v; rw [Polynomial.eval_C, rpow_natCast hℓ F hF]
    have := congrArg (Polynomial.eval x) e
    rw [eval_conv, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, hq] at this
    rw [this]
    congr 1
    · funext v; exact hq v x
    · funext v; exact Polynomial.eval_C
  funext w
  have e : (q w).comp (Polynomial.C x + Polynomial.X) = conv ℓ (fun v => Polynomial.C (rpow ℓ F x v)) q w := by
    refine poly_eq_of_nat fun k => ?_
    rw [eval_conv, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, hq, step]
    congr 1
    · funext v; exact Polynomial.eval_C.symm
    · funext v; exact (hq v _).symm
  have := congrArg (Polynomial.eval y) e
  rw [eval_conv, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, hq] at this
  rw [this]
  congr 1
  · funext v; exact Polynomial.eval_C
  · funext v; exact hq v y

/-- `comp v` is the multiset of the types of the irreducible components of `W_v`; the element `w` is irreducible of the type `T`, and no `v` below `w` has a component of the type `T`.
Then `(alpha * phi^m)(w) = alpha(T) + m phi(T) + R(m)`, and `R(m)` depends only on the values of `alpha`, `phi` on the types that occur below `w`. -/
theorem top_terms_types {𝒯 : Type*} (hℓ : IsLen ℓ) (hc : ∀ g h, ℓ (g * h * g⁻¹) = ℓ h) (comp : G → Multiset 𝒯) {w : G} {T : 𝒯} (hw : w ≠ 1) (h1 : comp 1 = 0) (hT : comp w = {T})
    {α φ α' φ' : 𝒯 → ℝ} (hα : ∀ v, AbsLe ℓ v w → v ≠ w → ∀ U ∈ comp v, α U = α' U) (hφ : ∀ v, AbsLe ℓ v w → v ≠ w → ∀ U ∈ comp v, φ U = φ' U) (m : ℕ) :
    conv ℓ (fun v => ((comp v).map α).prod) (npow ℓ (fun v => ((comp v).map φ).prod) m) w - (α T + m * φ T) =
      conv ℓ (fun v => ((comp v).map α').prod) (npow ℓ (fun v => ((comp v).map φ').prod) m) w - (α' T + m * φ' T) := by
  have := top_diff (A := fun v => ((comp v).map α).prod) (A' := fun v => ((comp v).map α').prod) (Φ := fun v => ((comp v).map φ).prod) (Φ' := fun v => ((comp v).map φ').prod) hℓ hc hw
    (by simp [h1]) (by simp [h1]) (fun v hv hne => by rw [Multiset.map_congr rfl (hα v hv hne)]) (fun v hv hne => by rw [Multiset.map_congr rfl (hφ v hv hne)]) m
  simp only [hT, Multiset.map_singleton, Multiset.prod_singleton] at this
  linear_combination this

/-- The powers of a function of the quotient `u⁻¹ v` in the incidence algebra are the powers on the group. -/
theorem ipow_quot (F : G → ℝ) (m : ℕ) (u w : G) : ipow ℓ (fun u v => F (u⁻¹ * v)) m u w = npow ℓ F m (u⁻¹ * w) := by
  induction m generalizing u with
  | zero =>
    simp only [ipow, npow, unitFn]
    exact if_congr inv_mul_eq_one.symm rfl rfl
  | succ m ih =>
    change iconv ℓ _ (ipow ℓ _ m) u w = conv ℓ F (npow ℓ F m) (u⁻¹ * w)
    unfold iconv conv
    refine Fintype.sum_equiv (Equiv.mulLeft u⁻¹) _ _ fun v => ?_
    rw [ih, Equiv.coe_mulLeft, show (u⁻¹ * v)⁻¹ * (u⁻¹ * w) = v⁻¹ * w by group]

end Pow

/-- There is an `N`-cycle: the permutation `finRotate N`. -/
theorem finRotate_transitive (N : ℕ) (i j : Fin N) : (finRotate N).SameCycle i j := by
  match N, i, j with
  | 0, i, _ => exact i.elim0
  | 1, i, j => rw [Subsingleton.elim i j]
  | k + 2, i, j =>
    exact isCycle_finRotate.sameCycle (by rw [← mem_support, support_finRotate]; exact Finset.mem_univ i) (by rw [← mem_support, support_finRotate]; exact Finset.mem_univ j)

section NstarB
open F1 F16 F74 FUSSP1 FUSSRAY FUSSRED ROTCM

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

open Classical in
/-- The equation of (N*) for one group with functions `alpha`, `phi` on `W` (the multiplicative functions of the source are of this form: `f([u, v]) = f(u⁻¹ v)`, `f(1) = 1`). -/
def NstarFn {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  letI := Fintype.ofFinite W
  ∃ α φ : W → ℝ, φ 1 = 1 ∧ ∀ (m : ℕ) (vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B), 1 ≤ m → Fintype.card B < 2 * m + 4 → FUSSFAN.Mdl cs χ m vt →
    (numLinked cs χ m vt : ℝ) = Nat.card W * conv (F9.reflLength cs) α (npow (F9.reflLength cs) φ m) (χ.prod true * χ.prod false)

theorem NstarFn.nstarAt {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} (h : NstarFn cs χ) : NstarAt cs χ := by
  classical
  let _ := Fintype.ofFinite W
  obtain ⟨α, φ, h1, h2⟩ := h
  refine ⟨fun u v => α (u⁻¹ * v), fun u v => φ (u⁻¹ * v), fun u => by simp [h1], fun m vt hm hn hV => ?_⟩
  rw [h2 m vt hm hn hV, ← iconv_quot]
  congr 2
  funext u v
  exact (ipow_quot φ m u v).symm

/-- **The sentence (N\*)** in its weakest reading, for all finite irreducible Coxeter groups. -/
def NSTAR : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs, NstarAt cs χ

/-- Mathlib's matrix `B 5` is the matrix of the type `B_5`. -/
theorem B5_matrix : (CoxeterMatrix.B 5).M = !![1, 3, 2, 2, 2; 3, 1, 3, 2, 2; 2, 3, 1, 3, 2; 2, 2, 3, 1, 4; 2, 2, 2, 4, 1] := by decide

theorem B5_irreducible : IsIrreducible (CoxeterMatrix.B 5) := by
  refine ⟨⟨0⟩, ?_⟩
  have a1 : (coxeterGraph (CoxeterMatrix.B 5)).Adj 0 1 := ⟨by decide, by decide⟩
  have a2 : (coxeterGraph (CoxeterMatrix.B 5)).Adj 1 2 := ⟨by decide, by decide⟩
  have a3 : (coxeterGraph (CoxeterMatrix.B 5)).Adj 2 3 := ⟨by decide, by decide⟩
  have a4 : (coxeterGraph (CoxeterMatrix.B 5)).Adj 3 4 := ⟨by decide, by decide⟩
  have r1 := a1.reachable
  have r2 := r1.trans a2.reachable
  have r3 := r2.trans a3.reachable
  have r4 := r3.trans a4.reachable
  have r : ∀ i, (coxeterGraph (CoxeterMatrix.B 5)).Reachable 0 i := by
    intro i
    fin_cases i
    · exact SimpleGraph.Reachable.refl _
    · exact r1
    · exact r2
    · exact r3
    · exact r4
  exact (SimpleGraph.connected_iff _).2 ⟨fun i j => (r i).symm.trans (r j), ⟨0⟩⟩

/-- for one group of the type `B_5` and one two-colouring the numbers of linked pairs of facets at the levels `m = 1, ..., 7` are `|W|` times the numbers of `countsB5`. -/
def COUNTSB5 : Prop :=
  ∃ (W : Type) (_ : Group W) (_ : Finite W) (cs : CoxeterSystem (CoxeterMatrix.B 5) W) (χ : Bicolouring cs) (vt : ℕ → ℤ × (Fin 5 →₀ ℝ) → (Fin 5 →₀ ℝ) → FUSS.FussVtx (Fin 5)),
    (∀ m, 1 ≤ m → FUSSFAN.Mdl cs χ m (vt m)) ∧ ∀ p ∈ countsB5, numLinked cs χ p.1 (vt p.1) = Nat.card W * p.2

theorem countsB5_intro {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.B 5) W) (χ : Bicolouring cs)
    (h : ∀ p ∈ countsB5, ∀ vt : ℤ × (Fin 5 →₀ ℝ) → (Fin 5 →₀ ℝ) → FUSS.FussVtx (Fin 5), FUSSFAN.Mdl cs χ p.1 vt → numLinked cs χ p.1 vt = Nat.card W * p.2) : COUNTSB5 := by
  have hm : ∀ p ∈ countsB5, 1 ≤ p.1 := by decide
  choose vt hvt using fun m : {m : ℕ // 1 ≤ m} => FUSSFAN.mdl_ex cs B5_irreducible χ m.2
  have e : ∀ (m : ℕ) (h1 : 1 ≤ m), FUSSFAN.Mdl cs χ m ((fun m => if h : 1 ≤ m then vt ⟨m, h⟩ else vt ⟨1, le_rfl⟩) m) := fun m h1 => by
    simp only [dif_pos h1]; exact hvt ⟨m, h1⟩
  exact ⟨W, _, _, cs, χ, _, e, fun p hp => h p hp _ (e p.1 (hm p hp))⟩

theorem nstar_false (h : COUNTSB5) : ¬ NSTAR := by
  obtain ⟨W, _, _, cs, χ, vt, hV, hC⟩ := h
  exact fun H => nstar_B5 cs χ vt hV hC (H (Fin 5) W _ cs B5_irreducible χ)

end NstarB
end FUSSJ

namespace FUSSJ
open Equiv Equiv.Perm
open F16 (Bicolouring IsIrreducible)

/-- **Clause 1 (the real powers).** For each finite group with a length and each `F` with `F 1 = 1`: `F^m` is the `m`-fold convolution power for natural `m`; `x ↦ F^x(w)` is a polynomial function, the only one with these
values at the natural numbers; `F^(x + y) = F^x * F^y`. -/
def POWERS : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (ℓ : G → ℕ), IsLen ℓ → ∀ F : G → ℝ, F 1 = 1 →
    (∀ m : ℕ, rpow ℓ F m = npow ℓ F m) ∧ (∀ w, ∃! p : Polynomial ℝ, ∀ x : ℝ, p.eval x = rpow ℓ F x w) ∧
    (∀ (w : G) (p : Polynomial ℝ), (∀ m : ℕ, p.eval (m : ℝ) = npow ℓ F m w) → ∀ x : ℝ, p.eval x = rpow ℓ F x w) ∧ ∀ x y : ℝ, rpow ℓ F (x + y) = conv ℓ (rpow ℓ F x) (rpow ℓ F y)

/-- **Clause 2 (Lemma 1, the top terms).** For every finite Coxeter group, each `w ≠ 1` (for the source: `w = c_T`) and all functions `alpha`, `phi` with the value `1` at `1`:
`(alpha * phi^m)(w) = alpha(w) + m phi(w) + R(m)` with `R(m) = (alpha° * phi°^m)(w)`; `alpha°`, `phi°` are `alpha`, `phi` with the value `0` at `w`. So `R(m)` is a sum of products of values at elements `v < w`. -/
def LEMMA1 : Prop :=
  ∀ (B W : Type) (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W) (w : W), w ≠ 1 → ∀ α φ : W → ℝ, α 1 = 1 → φ 1 = 1 → ∀ m : ℕ,
    conv (F9.reflLength cs) α (npow (F9.reflLength cs) φ m) w = α w + m * φ w + conv (F9.reflLength cs) (cut w α) (npow (F9.reflLength cs) (cut w φ) m) w

/-- **Clause 3 (Lemma 1 with types).** The same for multiplicative functions: `comp v` is a multiset of types for each `v` (for the source: the types of the irreducible components of `W_v`), `comp 1 = 0`, `comp w = {T}`; the value of
`alpha` at `v` is the product of `alpha(U)` over `U ∈ comp v`. `R(m) = (alpha * phi^m)(w) - alpha(T) - m phi(T)` depends only on the values of `alpha`, `phi` on the types that occur below `w`. -/
def LEMMA1T : Prop :=
  ∀ (B W 𝒯 : Type) (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W) (comp : W → Multiset 𝒯) (w : W) (T : 𝒯), w ≠ 1 → comp 1 = 0 → comp w = {T} →
    ∀ α φ α' φ' : 𝒯 → ℝ, (∀ v, AbsLe (F9.reflLength cs) v w → v ≠ w → ∀ U ∈ comp v, α U = α' U) → (∀ v, AbsLe (F9.reflLength cs) v w → v ≠ w → ∀ U ∈ comp v, φ U = φ' U) → ∀ m : ℕ,
      conv (F9.reflLength cs) (fun v => ((comp v).map α).prod) (npow (F9.reflLength cs) (fun v => ((comp v).map φ).prod) m) w - (α T + m * φ T) =
        conv (F9.reflLength cs) (fun v => ((comp v).map α').prod) (npow (F9.reflLength cs) (fun v => ((comp v).map φ').prod) m) w - (α' T + m * φ' T)

/-- **Clause 4 (Lemma 1 in type `A`).** At each `N`-cycle `c`, `N ≥ 2`: `(alpha * phi^m)(c) - alpha(N) - m phi(N)` depends only on the values of `alpha`, `phi` on the cycles of the lengths `2, ..., N - 1`. -/
def LEMMA1A : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ c : Perm (Fin N), (∀ i j, c.SameCycle i j) → ∀ α φ α' φ' : ℕ → ℝ, (∀ k, 2 ≤ k → k < N → α k = α' k) → (∀ k, 2 ≤ k → k < N → φ k = φ' k) → ∀ m : ℕ,
    conv tl (multA α) (npow tl (multA φ) m) c - (α N + m * φ N) = conv tl (multA α') (npow tl (multA φ') m) c - (α' N + m * φ' N)

/-- **Clause 5 (Corollary 2).** Let `W` be a finite group with a Coxeter system, `w ≠ 1`, and `alpha`, `phi`, `alpha'`, `phi'` real functions on `W` with `alpha(1) = 1` and `phi(1) = 1`. If `alpha = alpha'` and `phi = phi'` at every
`v < w` (absolute order; `1` is such a `v`), and `(alpha * phi^m)(w) = (alpha' * phi'^m)(w)` for two different natural numbers `m = m₁` and `m = m₂`, then `alpha(w) = alpha'(w)` and `phi(w) = phi'(w)`. -/
def COR2 : Prop :=
  ∀ (B W : Type) (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W) (w : W), w ≠ 1 → ∀ α φ α' φ' : W → ℝ, α 1 = 1 → φ 1 = 1 →
    (∀ v, AbsLe (F9.reflLength cs) v w → v ≠ w → α v = α' v) → (∀ v, AbsLe (F9.reflLength cs) v w → v ≠ w → φ v = φ' v) → ∀ m₁ m₂ : ℕ, m₁ ≠ m₂ →
      conv (F9.reflLength cs) α (npow (F9.reflLength cs) φ m₁) w = conv (F9.reflLength cs) α' (npow (F9.reflLength cs) φ' m₁) w →
      conv (F9.reflLength cs) α (npow (F9.reflLength cs) φ m₂) w = conv (F9.reflLength cs) α' (npow (F9.reflLength cs) φ' m₂) w → α w = α' w ∧ φ w = φ' w

/-- **Clause 6 (Theorem 4: the statement (J) in type `A`, for every real shift `a`; `a = 2` is (J)).** For each real `a` and each multiplicative function `chi` on type `A` (the value `f k` on a cycle of length `k`) there are
multiplicative `alpha`, `omega` on type `A` with `chi^(s + a/N)(c) = (alpha * omega^s)(c)` for all `N ≥ 1`, all `N`-cycles `c` and all real `s`. -/
def JTYPEA : Prop :=
  ∀ (a : ℝ) (f : ℕ → ℝ), ∃ α ω : ℕ → ℝ, ∀ N : ℕ, 0 < N → ∀ c : Perm (Fin N), (∀ i j, c.SameCycle i j) → ∀ s : ℝ,
    rpow tl (multA f) (s + a / N) c = conv tl (multA α) (rpow tl (multA ω) s) c

/-- for each `N ≥ 2` the numbers `P N m`,
`m ≥ N - 1`, are the values of one polynomial that vanishes at `-2/N`. Then the equation of (N*) holds on the range `M` with one pair `alpha`, `phi` if and only if there is one power series `G` without constant term with
`P N m = (1/N) [y^(N-1)] exp ((m N + 2) G(y))` on the range. -/
def COR5 : Prop :=
  ∀ (P : ℕ → ℕ → ℝ) (M : ℕ → Set ℕ), (∀ N m, 2 ≤ N → N ≤ m + 1 → m ∈ M N) →
    (∀ N : ℕ, 2 ≤ N → ∃ q : Polynomial ℝ, q.eval (-2 / (N : ℝ)) = 0 ∧ ∀ m : ℕ, N ≤ m + 1 → P N m = q.eval (m : ℝ)) →
    ((∃ α φ : ℕ → ℝ, ∀ N : ℕ, 2 ≤ N → ∀ c : Perm (Fin N), (∀ i j, c.SameCycle i j) → ∀ m ∈ M N, P N m = conv tl (multA α) (npow tl (multA φ) m) c) ↔
      ∃ G : PowerSeries ℝ, PowerSeries.constantCoeff G = 0 ∧ ∀ N : ℕ, 2 ≤ N → ∀ m ∈ M N, P N m = 1 / (N : ℝ) * PowerSeries.coeff (N - 1) (EX G (m * N + 2)))

/-- **Clause 8 (the step of Theorem 3A).** For each finite Coxeter group of rank at most `5`, all functions `A`, `Φ` on the pairs of elements with `Φ(u, u) = 1`, and each `w`: the sixth difference of `m ↦ (A * Φ^m)(1, w)` at
`m = 1, ..., 7` is `0`. -/
def SIXTH : Prop :=
  ∀ (B W : Type) (M : CoxeterMatrix B) [Fintype B] [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W), Fintype.card B ≤ 5 → ∀ A Φ : W → W → ℝ, (∀ u, Φ u u = 1) → ∀ w : W,
    let S := fun m => iconv (F9.reflLength cs) A (ipow (F9.reflLength cs) Φ m) 1 w
    S 1 - 6 * S 2 + 15 * S 3 - 20 * S 4 + 15 * S 5 - 6 * S 6 + S 7 = 0

def NSTARFALSE : Prop := COUNTSB5 → ¬ NSTAR

/-- No published theorem is a premise. -/
def UNIT_FUSSJ : Prop := POWERS ∧ LEMMA1 ∧ LEMMA1T ∧ LEMMA1A ∧ COR2 ∧ JTYPEA ∧ COR5 ∧ SIXTH ∧ NSTARFALSE

theorem unitProof_FUSSJ : UNIT_FUSSJ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, theorem4, corollary5, ?_, nstar_false⟩
  · intro G _ _ _ ℓ hℓ F hF
    refine ⟨rpow_natCast hℓ F hF, fun w => ?_, rpow_unique hℓ hF, rpow_add hℓ hF⟩
    obtain ⟨p, hp⟩ := rpow_poly (ℓ := ℓ) F w
    exact ⟨p, hp, fun q hq => poly_eq_of_nat fun m => by rw [hp, hq]⟩
  · intro B W M _ _ _ cs w hw α φ h1 h2 m
    exact top_terms (isLen_refl cs) (refl_conj cs) hw h1 h2 m
  · intro B W 𝒯 M _ _ _ cs comp w T hw h1 hT α φ α' φ' hα hφ m
    exact top_terms_types (isLen_refl cs) (refl_conj cs) comp hw h1 hT hα hφ m
  · intro N hN c hc α φ α' φ' hα hφ m
    exact top_terms_A hN hc hα hφ m
  · intro B W M _ _ _ cs w hw α φ α' φ' h1 h2 hα hφ m₁ m₂ hm e₁ e₂
    exact two_levels (isLen_refl cs) (refl_conj cs) hw h1 h2 hα hφ hm e₁ e₂
  · intro B W M _ _ _ _ cs hB A Φ hΦ w S
    refine sixth_difference (isLen_refl cs) A hΦ ?_
    have := F9.carter_reflLength_add_finrank_ker cs (1⁻¹ * w)
    omega

/-- The statement (J) of the source in type `A`: the shift `2 / N`. -/
theorem j_type_A (f : ℕ → ℝ) : ∃ α ω : ℕ → ℝ, ∀ N : ℕ, 0 < N → ∀ s : ℝ,
    rpow tl (multA f) (s + 2 / N) (finRotate N) = conv tl (multA α) (rpow tl (multA ω) s) (finRotate N) := by
  obtain ⟨α, ω, h⟩ := theorem4 2 f
  exact ⟨α, ω, fun N hN s => h N hN _ (finRotate_transitive N) s⟩

end FUSSJ
