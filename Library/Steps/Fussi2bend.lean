/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fussi2

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- Statement numbers in the comments of this file are those of an earlier version of the text, unless the comment names the fan paper or the geometry paper.
`ClusterFan/CORRESPONDENCE.md` gives the present numbers. -/

/-! The bend inequalities of the doubled Fuss fan of rank two. -/

namespace FUSSI2P

open FUSSI2

/-! ## 1. One variable -/

/-- `g x = A cos (δ x) + S sin (σ x)`. If `g (Y - 2) = g Y = 1`, then `g (Y + 2) < 1`. -/
theorem side {δ σ Y A S : ℝ} (h1 : 0 < Real.sin δ) (h2 : 0 < Real.sin σ) (h3 : 0 < Real.cos δ) (h4 : 0 < Real.cos σ)
    (y1 : 0 < Real.cos (δ * Y) * Real.cos (σ * Y)) (y2 : 0 ≤ Real.sin (δ * Y) * Real.sin (σ * Y))
    (D : 0 < Real.cos (δ * (Y - 2)) * Real.sin (σ * Y) - Real.cos (δ * Y) * Real.sin (σ * (Y - 2)))
    (g1 : A * Real.cos (δ * (Y - 2)) + S * Real.sin (σ * (Y - 2)) = 1) (g2 : A * Real.cos (δ * Y) + S * Real.sin (σ * Y) = 1) :
    A * Real.cos (δ * (Y + 2)) + S * Real.sin (σ * (Y + 2)) < 1 := by
  have e1 : Real.cos (δ * (Y - 2)) = Real.cos (δ * Y) * (1 - 2 * Real.sin δ ^ 2) + Real.sin (δ * Y) * (2 * Real.sin δ * Real.cos δ) := by
    rw [mul_sub, Real.cos_sub, show δ * 2 = 2 * δ by ring, Real.sin_two_mul, Real.cos_two_mul]; linear_combination (2 * Real.cos (δ * Y)) * Real.sin_sq_add_cos_sq δ
  have e2 : Real.cos (δ * (Y + 2)) = Real.cos (δ * Y) * (1 - 2 * Real.sin δ ^ 2) - Real.sin (δ * Y) * (2 * Real.sin δ * Real.cos δ) := by
    rw [mul_add, Real.cos_add, show δ * 2 = 2 * δ by ring, Real.sin_two_mul, Real.cos_two_mul]; linear_combination (2 * Real.cos (δ * Y)) * Real.sin_sq_add_cos_sq δ
  have e3 : Real.sin (σ * (Y - 2)) = Real.sin (σ * Y) * (1 - 2 * Real.sin σ ^ 2) - Real.cos (σ * Y) * (2 * Real.sin σ * Real.cos σ) := by
    rw [mul_sub, Real.sin_sub, show σ * 2 = 2 * σ by ring, Real.sin_two_mul, Real.cos_two_mul]; linear_combination (2 * Real.sin (σ * Y)) * Real.sin_sq_add_cos_sq σ
  have e4 : Real.sin (σ * (Y + 2)) = Real.sin (σ * Y) * (1 - 2 * Real.sin σ ^ 2) + Real.cos (σ * Y) * (2 * Real.sin σ * Real.cos σ) := by
    rw [mul_add, Real.sin_add, show σ * 2 = 2 * σ by ring, Real.sin_two_mul, Real.cos_two_mul]; linear_combination (2 * Real.sin (σ * Y)) * Real.sin_sq_add_cos_sq σ
  rw [e1, e3] at D g1
  rw [e2, e4]
  generalize Real.cos (δ * Y) = c at *
  generalize Real.sin (δ * Y) = s at *
  generalize Real.cos (σ * Y) = C at *
  generalize Real.sin (σ * Y) = Z at *
  generalize Real.sin δ = p at *
  generalize Real.cos δ = q at *
  generalize Real.sin σ = P at *
  generalize Real.cos σ = Q at *
  have gap : 0 < 8 * (P * Q) * p ^ 2 * (c * C) + 8 * (p * q) * P ^ 2 * (s * Z) := by
    have : 0 < 8 * (P * Q) * p ^ 2 * (c * C) := by positivity
    have : 0 ≤ 8 * (p * q) * P ^ 2 * (s * Z) := by positivity
    linarith
  set d := (c * (1 - 2 * p ^ 2) + s * (2 * p * q)) * Z - c * (Z * (1 - 2 * P ^ 2) - C * (2 * P * Q)) with hd
  set G := A * (c * (1 - 2 * p ^ 2) - s * (2 * p * q)) + S * (Z * (1 - 2 * P ^ 2) + C * (2 * P * Q)) with hG
  have key : d * (1 - G) = 8 * (P * Q) * p ^ 2 * (c * C) + 8 * (p * q) * P ^ 2 * (s * Z) := by
    have k1 : d * G = ((c * (1 - 2 * p ^ 2) + s * (2 * p * q)) * (Z * (1 - 2 * P ^ 2) + C * (2 * P * Q)) - (c * (1 - 2 * p ^ 2) - s * (2 * p * q)) * (Z * (1 - 2 * P ^ 2) - C * (2 * P * Q))) * (A * c + S * Z)
        - (c * (Z * (1 - 2 * P ^ 2) + C * (2 * P * Q)) - (c * (1 - 2 * p ^ 2) - s * (2 * p * q)) * Z) * (A * (c * (1 - 2 * p ^ 2) + s * (2 * p * q)) + S * (Z * (1 - 2 * P ^ 2) - C * (2 * P * Q))) := by
      rw [hd, hG]; ring
    rw [g1, g2] at k1
    rw [mul_sub, k1, hd]; ring
  have := (mul_pos_iff_of_pos_left D).1 (key ▸ gap)
  linarith

/-- the values of `g` at `M - 3` and `M + 3`, when `g (M - 1) = g (M + 1) = 1` -/
theorem one_var {δ σ M N : ℝ} (hδ : 0 < δ) (hσ : δ < σ) (hN : 3 ≤ N) (hs : σ * N < Real.pi) (m1 : -(N / 2 - 1) ≤ M) (m2 : M ≤ N / 2 - 1) :
    ∃ A S : ℝ, A * Real.cos (δ * (M - 1)) + S * Real.sin (σ * (M - 1)) = 1 ∧ A * Real.cos (δ * (M + 1)) + S * Real.sin (σ * (M + 1)) = 1 ∧
      A * Real.cos (δ * (M - 3)) + S * Real.sin (σ * (M - 3)) < 1 ∧ A * Real.cos (δ * (M + 3)) + S * Real.sin (σ * (M + 3)) < 1 := by
  have hp := Real.pi_pos
  have hσ0 : 0 < σ := hδ.trans hσ
  have hds : δ * N < Real.pi := lt_of_le_of_lt (by nlinarith) hs
  have small : ∀ {τ : ℝ}, 0 < τ → τ * N < Real.pi → 0 < Real.sin τ ∧ 0 < Real.cos τ ∧ ∀ y, |y| ≤ N / 2 → 0 < Real.cos (τ * y) := by
    intro τ t0 t1
    refine ⟨Real.sin_pos_of_pos_of_lt_pi t0 (by nlinarith), Real.cos_pos_of_mem_Ioo ⟨by linarith, by nlinarith⟩, fun y hy => ?_⟩
    obtain ⟨y1, y2⟩ := abs_le.1 hy
    exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  obtain ⟨d1, d2, d3⟩ := small hδ hds
  obtain ⟨s1, s2, s3⟩ := small hσ0 hs
  have pp : ∀ y, |y| ≤ N / 2 → 0 ≤ Real.sin (δ * y) * Real.sin (σ * y) := by
    intro y hy
    obtain ⟨y1, y2⟩ := abs_le.1 hy
    rcases le_total 0 y with h | h
    · exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)) (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith))
    · exact mul_nonneg_of_nonpos_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by nlinarith)) (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by nlinarith))
  have hM : |M| ≤ N / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have D : 0 < Real.cos (δ * (M - 1)) * Real.sin (σ * (M + 1)) - Real.cos (δ * (M + 1)) * Real.sin (σ * (M - 1)) := by
    have e : Real.cos (δ * (M - 1)) * Real.sin (σ * (M + 1)) - Real.cos (δ * (M + 1)) * Real.sin (σ * (M - 1)) =
        2 * (Real.cos (δ * M) * Real.cos (σ * M) * Real.cos δ * Real.sin σ + Real.sin (δ * M) * Real.sin (σ * M) * Real.sin δ * Real.cos σ) := by
      rw [mul_sub, mul_add, mul_sub, mul_add, mul_one, mul_one, Real.cos_sub, Real.cos_add, Real.sin_sub, Real.sin_add]; ring
    rw [e]
    have := mul_pos (d3 M hM) (s3 M hM)
    have := pp M hM
    positivity
  set u := Real.cos (δ * (M - 1)) with hu
  set u' := Real.cos (δ * (M + 1)) with hu'
  set v := Real.sin (σ * (M - 1)) with hv
  set v' := Real.sin (σ * (M + 1)) with hv'
  have hD := D.ne'
  have g1 : (v' - v) / (u * v' - u' * v) * u + (u - u') / (u * v' - u' * v) * v = 1 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hD]; ring
  have g2 : (v' - v) / (u * v' - u' * v) * u' + (u - u') / (u * v' - u' * v) * v' = 1 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hD]; ring
  refine ⟨(v' - v) / (u * v' - u' * v), (u - u') / (u * v' - u' * v), g1, g2, ?_, ?_⟩
  · have hY : |-(M - 1)| ≤ N / 2 := by rw [abs_neg]; exact abs_le.2 ⟨by linarith, by linarith⟩
    have r1 : ∀ t x : ℝ, Real.cos (t * -x) = Real.cos (t * x) := fun t x => by rw [mul_neg, Real.cos_neg]
    have r2 : ∀ t x : ℝ, Real.sin (t * -x) = -Real.sin (t * x) := fun t x => by rw [mul_neg, Real.sin_neg]
    have := side (δ := δ) (σ := σ) (Y := -(M - 1)) (A := (v' - v) / (u * v' - u' * v)) (S := -((u - u') / (u * v' - u' * v))) d1 s1 d2 s2 (mul_pos (d3 _ hY) (s3 _ hY)) (pp _ hY)
      (by rw [show -(M - 1) - 2 = -(M + 1) by ring, r1, r1, r2, r2, ← hu, ← hu', ← hv, ← hv']; linarith)
      (by rw [show -(M - 1) - 2 = -(M + 1) by ring, r1, r2, ← hu', ← hv']; linarith)
      (by rw [r1, r2, ← hu, ← hv]; linarith)
    rw [show -(M - 1) + 2 = -(M - 3) by ring, r1, r2] at this
    linarith
  · have hY : |M + 1| ≤ N / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have := side (δ := δ) (σ := σ) (Y := M + 1) (A := (v' - v) / (u * v' - u' * v)) (S := (u - u') / (u * v' - u' * v)) d1 s1 d2 s2 (mul_pos (d3 _ hY) (s3 _ hY)) (pp _ hY)
      (by rw [show M + 1 - 2 = M - 1 by ring]; exact D) (by rw [show M + 1 - 2 = M - 1 by ring]; exact g1) g2
    rwa [show M + 1 + 2 = M + 3 by ring] at this

/-! ## 2. Linear forms on `ℝ⁴` -/

/-- the coordinates of a vector in four given vectors -/
theorem cramer (a b c d v : E4) : dt a b c d • v = dt v b c d • a + dt a v c d • b + dt a b v d • c + dt a b c v • d := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    simp only [dt, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

/-- a linear form is given by its values on four vectors with a determinant that is not 0 -/
theorem form_ext {a b c d : E4} (h : dt a b c d ≠ 0) {l l' : E4 →ₗ[ℝ] ℝ} (ha : l a = l' a) (hb : l b = l' b) (hc : l c = l' c) (hd : l d = l' d) : l = l' := by
  refine LinearMap.ext fun v => mul_left_cancel₀ h ?_
  have e1 := congrArg l (cramer a b c d v)
  have e2 := congrArg l' (cramer a b c d v)
  simp only [map_add, map_smul, smul_eq_mul] at e1 e2
  rw [e1, e2, ha, hb, hc, hd]

/-- a bend at a wall can be read on either side -/
theorem flip {a b p q r : E4} {l l' : E4 →ₗ[ℝ] ℝ} (la : l a = 1) (lb : l b = 1) (lq : l q = 1) (la' : l' a = 1) (lb' : l' b = 1) (lq' : l' q = 1) :
    dt a b q r * (l p - l' p) = -(dt a b p q * (l r - l' r)) := by
  have e1 := congrArg l (cramer a b q r p)
  have e2 := congrArg l' (cramer a b q r p)
  simp only [map_add, map_smul, smul_eq_mul, la, lb, lq, la', lb', lq'] at e1 e2
  have := dt_swap a b p q
  linear_combination e1 - e2 + (l r - l' r) * this

theorem trig_form (ψ φ A S α β : ℝ) {s : ℤ} (hs : s = 1 ∨ s = -1) : ∃ l : E4 →ₗ[ℝ] ℝ, ∀ T j : ℤ,
    l (ry ψ φ T j) = A * Real.cos (s * (j * ψ) - T * φ + α) - S * Real.cos (s * (j * ψ) + T * φ + β) := by
  let L : E4 →ₗ[ℝ] ℝ := (A * Real.cos α - S * Real.cos β) • (LinearMap.fst ℝ ℝ ℝ ∘ₗ LinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)) +
    ((s : ℝ) * (-(A * Real.sin α) + S * Real.sin β)) • (LinearMap.snd ℝ ℝ ℝ ∘ₗ LinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)) +
    (A * Real.sin α + S * Real.sin β) • (LinearMap.fst ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)) +
    ((s : ℝ) * (A * Real.cos α + S * Real.cos β)) • (LinearMap.snd ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
  refine ⟨L, fun T j => ?_⟩
  simp only [L, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, smul_eq_mul, ry]
  rcases hs with rfl | rfl
  · simp only [Int.cast_one, one_mul, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]; ring
  · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub, Real.cos_neg, Real.sin_neg]; ring

/-! ## 3. The bend at a strip -/

section Strip
variable {h m : ℕ}

local notation "ψ" => Real.pi / (h : ℝ)
local notation "φ" => Real.pi / ((m : ℝ) * (h : ℝ) + 2)

/-- a form with the value 1 on a strip is less than 1 at the two next points of the cycle -/
theorem bend (hh : 3 ≤ h) (hm : 1 ≤ m) {s : ℤ} (hs : s = 1 ∨ s = -1) (T j : ℤ) {k : ℤ} (k1 : 1 ≤ k) (k2 : k ≤ (h : ℤ) - 1)
    (hd : dt (ry ψ φ T j) (ry ψ φ (T + m) (j + s)) (ry ψ φ (T + (m * k + 1)) (j + s * k)) (ry ψ φ (T + (m * (k + 1) + 1)) (j + s * (k + 1))) ≠ 0)
    {l : E4 →ₗ[ℝ] ℝ} (l1 : l (ry ψ φ T j) = 1) (l2 : l (ry ψ φ (T + m) (j + s)) = 1) (l3 : l (ry ψ φ (T + (m * k + 1)) (j + s * k)) = 1)
    (l4 : l (ry ψ φ (T + (m * (k + 1) + 1)) (j + s * (k + 1))) = 1) :
    l (ry ψ φ (T + (m * (k - 1) + 1)) (j + s * (k - 1))) < 1 ∧ l (ry ψ φ (T + (m * (k + 2) + 1)) (j + s * (k + 2))) < 1 := by
  have hp := Real.pi_pos
  have hh' : (3 : ℝ) ≤ h := by exact_mod_cast hh
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hh0 : (0 : ℝ) < h := by linarith
  have hL : (0 : ℝ) < m * h + 2 := by positivity
  have k1' : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have k2' : (k : ℝ) ≤ h - 1 := by exact_mod_cast k2
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Real.pi / (h * (m * h + 2)) := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (m * h + 1) * δ := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have e1 : ψ = σ + δ := by rw [hσ, hδ]; field_simp; ring
  have e2 : φ = h * δ := by rw [hδ]; field_simp
  have e3 : h * σ = Real.pi - h * δ := by rw [hσ, hδ]; field_simp; ring
  have e4 : m * (h * δ) = σ - δ := by rw [hσ]; ring
  have hs2 : (s : ℝ) * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  obtain ⟨A, S, g1, g2, g3, g4⟩ := one_var (δ := δ) (σ := σ) (M := k - h / 2) (N := h) δ0 (by rw [hσ]; nlinarith [mul_pos (by linarith : (0 : ℝ) < m) hh0]) hh' (by nlinarith) (by linarith) (by linarith)
  clear hh hm
  rw [e1, e2] at hd l1 l2 l3 l4 ⊢
  obtain ⟨f, hf⟩ := trig_form (σ + δ) (h * δ) A S (-(s * (j * (σ + δ))) + T * (h * δ) - δ * (k - h / 2 + 1)) (-(s * (j * (σ + δ))) - T * (h * δ) - (σ * (k - h / 2 + 1) + Real.pi / 2)) hs
  -- the value at the points of the cycle
  have val : ∀ (n : ℤ) (x : ℝ), x = 2 * n - k - 1 - h / 2 → f (ry (σ + δ) (h * δ) (T + (m * n + 1)) (j + s * n)) = A * Real.cos (δ * x) + S * Real.sin (σ * x) := by
    intro n x hx
    rw [hf]
    have a1 : (s : ℝ) * (((j + s * n : ℤ) : ℝ) * (σ + δ)) - ((T + (m * n + 1) : ℤ) : ℝ) * (h * δ) + (-(s * (j * (σ + δ))) + T * (h * δ) - δ * (k - h / 2 + 1)) = δ * x := by
      push_cast; rw [hx]; linear_combination (n * (σ + δ)) * hs2 - n * e4
    have a2 : (s : ℝ) * (((j + s * n : ℤ) : ℝ) * (σ + δ)) + ((T + (m * n + 1) : ℤ) : ℝ) * (h * δ) + (-(s * (j * (σ + δ))) - T * (h * δ) - (σ * (k - h / 2 + 1) + Real.pi / 2)) = σ * x + Real.pi / 2 := by
      push_cast; rw [hx]; linear_combination (n * (σ + δ)) * hs2 + n * e4 + e3
    rw [a1, a2, Real.cos_add_pi_div_two]; ring
  have v1 : f (ry (σ + δ) (h * δ) T j) = 1 := by
    rw [hf]; refine Eq.trans ?_ g2
    have a1 : (s : ℝ) * ((j : ℝ) * (σ + δ)) - (T : ℝ) * (h * δ) + (-(s * (j * (σ + δ))) + T * (h * δ) - δ * (k - h / 2 + 1)) = -(δ * (k - h / 2 + 1)) := by ring
    have a2 : (s : ℝ) * ((j : ℝ) * (σ + δ)) + (T : ℝ) * (h * δ) + (-(s * (j * (σ + δ))) - T * (h * δ) - (σ * (k - h / 2 + 1) + Real.pi / 2)) = -(σ * (k - h / 2 + 1) + Real.pi / 2) := by ring
    rw [a1, a2, Real.cos_neg, Real.cos_neg, Real.cos_add_pi_div_two]; ring
  have v2 : f (ry (σ + δ) (h * δ) (T + m) (j + s)) = 1 := by
    rw [hf]; refine Eq.trans ?_ g1
    have a1 : (s : ℝ) * (((j + s : ℤ) : ℝ) * (σ + δ)) - ((T + m : ℤ) : ℝ) * (h * δ) + (-(s * (j * (σ + δ))) + T * (h * δ) - δ * (k - h / 2 + 1)) = -(δ * (k - h / 2 - 1)) := by
      push_cast; linear_combination (σ + δ) * hs2 - e4
    have a2 : (s : ℝ) * (((j + s : ℤ) : ℝ) * (σ + δ)) + ((T + m : ℤ) : ℝ) * (h * δ) + (-(s * (j * (σ + δ))) - T * (h * δ) - (σ * (k - h / 2 + 1) + Real.pi / 2)) = -(σ * (k - h / 2 - 1) + Real.pi / 2) := by
      push_cast; linear_combination (σ + δ) * hs2 + e4
    rw [a1, a2, Real.cos_neg, Real.cos_neg, Real.cos_add_pi_div_two]; ring
  have v3 := (val k (k - h / 2 - 1) (by ring)).trans g1
  have v4 := (val (k + 1) (k - h / 2 + 1) (by push_cast; ring)).trans g2
  have hlf : l = f := form_ext hd (l1.trans v1.symm) (l2.trans v2.symm) (l3.trans v3.symm) (l4.trans v4.symm)
  rw [hlf, val (k - 1) (k - h / 2 - 3) (by push_cast; ring), val (k + 2) (k - h / 2 + 3) (by push_cast; ring)]
  exact ⟨g3, g4⟩

end Strip

end FUSSI2P
