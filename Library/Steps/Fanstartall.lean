/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fano3
public import Library.Steps.Fanrad
public import Library.Steps.Cljump
public import Library.Steps.Phaselaw

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.all false

namespace FANSTART
section Statement
open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix
open FANROWCERT (IsHeight O1)
open FANTHM2 (Mid ConvexHeight)
open FANO3 (START AllPairs)

/-- `IsHeight cs ω N H`: `H > 0`, `H = H*`, `N H < 2 H`. -/
def UNIT_FANSTART : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (N : Matrix B B ℝ) (hN : IsFanMatrix cs χ ω N),

    START cs χ ω k N ∧

    O1 cs χ ω N ∧ (∀ H : B → ℝ, IsHeight cs ω N H → Mid cs χ ω k H ∧ AllPairs cs χ ω k H ∧ ConvexHeight cs χ ω k H) ∧
    -- (3) heights exist if and only if `ρ(N) < 2`
    ((∃ H : B → ℝ, IsHeight cs ω N H) ↔ spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2) ∧

    ((∃ P, IsNormalFanOf cs χ ω k P) ↔ spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2) ∧
    ((∃ P, IsFaceFanOf cs χ ω k P) ↔ spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2) ∧
    ((∃ f, LinearOnCones cs χ ω k f ∧ StrictlyConvex cs χ ω k f) ↔ spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2)

end Statement
end FANSTART

/-! ## Part 1. The scalar functions of the path of heights -/

/-! Scalar part of the path of heights: quotients that are monotone in the angle. -/

namespace FANSTART

open Finset

section Scalar

theorem dsin (c t x : ℝ) : HasDerivAt (fun y => Real.sin (c + t * y)) (t * Real.cos (c + t * x)) x := by
  have h : HasDerivAt (fun y : ℝ => c + t * y) t x := by
    simpa using ((hasDerivAt_id x).const_mul t).const_add c
  have := h.sin
  rwa [mul_comm] at this

theorem dcos (c t x : ℝ) : HasDerivAt (fun y => Real.cos (c + t * y)) (-(t * Real.sin (c + t * x))) x := by
  have h : HasDerivAt (fun y : ℝ => c + t * y) t x := by
    simpa using ((hasDerivAt_id x).const_mul t).const_add c
  have := h.cos
  rwa [neg_mul, mul_comm] at this

theorem dsin0 (t x : ℝ) : HasDerivAt (fun y => Real.sin (t * y)) (t * Real.cos (t * x)) x := by
  simpa using dsin 0 t x

theorem dcos0 (t x : ℝ) : HasDerivAt (fun y => Real.cos (t * y)) (-(t * Real.sin (t * x))) x := by
  simpa using dcos 0 t x

/-- a quotient with a positive denominator rises if the numerator of its derivative is `≥ 0` -/
theorem mono_quot {N D N' D' : ℝ → ℝ} {b : ℝ} (hN : ∀ x, HasDerivAt N (N' x) x) (hD : ∀ x, HasDerivAt D (D' x) x)
    (h0 : ∀ x ∈ Set.Icc 0 b, 0 < D x) (h : ∀ x ∈ Set.Ioo 0 b, 0 ≤ N' x * D x - N x * D' x) :
    MonotoneOn (fun x => N x / D x) (Set.Icc 0 b) := by
  have hq : ∀ x ∈ Set.Icc 0 b, HasDerivAt (fun x => N x / D x) ((N' x * D x - N x * D' x) / D x ^ 2) x := fun x hx =>
    (hN x).div (hD x) (h0 x hx).ne'
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 b) (fun x hx => (hq x hx).continuousAt.continuousWithinAt) (fun x hx => ?_) fun x hx => ?_
  · rw [interior_Icc] at hx
    exact (hq x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at hx
    rw [(hq x ⟨hx.1.le, hx.2.le⟩).deriv]
    exact div_nonneg (h x hx) (sq_nonneg _)

theorem star_le {s b : ℝ} (hs : 0 ≤ s) (hb : (s + 2) * b < Real.pi / 2) (st : s * Real.sin b ≤ Real.cos b * Real.cos (s * b)) {x : ℝ} (hx : x ∈ Set.Icc 0 b) :
    s * Real.sin x ≤ Real.cos x * Real.cos (s * x) := by
  obtain ⟨h0, h1⟩ := hx
  have hb0 : 0 ≤ b := h0.trans h1
  have hsb : 0 ≤ s * b := mul_nonneg hs hb0
  have e1 : Real.sin x ≤ Real.sin b := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by nlinarith) h1
  have e2 : Real.cos b ≤ Real.cos x := Real.cos_le_cos_of_nonneg_of_le_pi h0 (by nlinarith [Real.pi_pos]) h1
  have e3 : Real.cos (s * b) ≤ Real.cos (s * x) := Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hs h0) (by nlinarith [Real.pi_pos]) (mul_le_mul_of_nonneg_left h1 hs)
  have e4 : 0 ≤ Real.cos (s * b) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by nlinarith⟩
  have e5 : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by nlinarith⟩
  calc s * Real.sin x ≤ s * Real.sin b := mul_le_mul_of_nonneg_left e1 hs
    _ ≤ Real.cos b * Real.cos (s * b) := st
    _ ≤ Real.cos x * Real.cos (s * b) := mul_le_mul_of_nonneg_right e2 e4
    _ ≤ _ := mul_le_mul_of_nonneg_left e3 e5

/-- `t sin(t x) ≤ s sin(s x)` and `0 ≤ t sin(t x)` for `|t| ≤ s` -/
theorem tsin {s t x : ℝ} (ht : |t| ≤ s) (hx : 0 ≤ x) (hs : s * x < Real.pi / 2) :
    0 ≤ t * Real.sin (t * x) ∧ t * Real.sin (t * x) ≤ s * Real.sin (s * x) ∧ Real.cos (s * x) ≤ Real.cos (t * x) := by
  have e : t * Real.sin (t * x) = |t| * Real.sin (|t| * x) := by
    rcases abs_cases t with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    rw [neg_mul t x, Real.sin_neg]; ring
  have e' : Real.cos (t * x) = Real.cos (|t| * x) := by
    rcases abs_cases t with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    rw [neg_mul t x, Real.cos_neg]
  have a0 := abs_nonneg t
  have a1 : |t| * x ≤ s * x := mul_le_mul_of_nonneg_right ht hx
  have a2 : 0 ≤ |t| * x := mul_nonneg a0 hx
  have a3 : 0 ≤ Real.sin (|t| * x) := Real.sin_nonneg_of_nonneg_of_le_pi a2 (by linarith [Real.pi_pos])
  have a4 : Real.sin (|t| * x) ≤ Real.sin (s * x) := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hs.le a1
  rw [e, e']
  exact ⟨mul_nonneg a0 a3, mul_le_mul ht a4 a3 (a0.trans ht), Real.cos_le_cos_of_nonneg_of_le_pi a2 (by linarith [Real.pi_pos]) a1⟩

/-- the coefficients `a_r` rise -/
theorem a_mono {s t b : ℝ} (ht : |t| ≤ s) (hb : (s + 2) * b < Real.pi / 2) (st : s * Real.sin b ≤ Real.cos b * Real.cos (s * b)) :
    MonotoneOn (fun x => Real.sin x * Real.cos (t * x) / (1 + Real.sin (s * x))) (Set.Icc 0 b) := by
  have hs : 0 ≤ s := (abs_nonneg t).trans ht
  have hsx : ∀ x ∈ Set.Icc 0 b, s * x < Real.pi / 2 := fun x hx => by
    have := mul_le_mul_of_nonneg_left hx.2 hs; have := hx.1.trans hx.2; linarith
  refine mono_quot (N' := fun x => Real.cos x * Real.cos (t * x) + Real.sin x * -(t * Real.sin (t * x))) (D' := fun x => s * Real.cos (s * x))
    (fun x => (Real.hasDerivAt_sin x).mul (dcos0 t x)) (fun x => (dsin0 s x).const_add 1) (fun x hx => ?_) fun x hx => ?_
  · have := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hs hx.1) (by linarith [hsx x hx, Real.pi_pos]); linarith
  · have hx' : x ∈ Set.Icc 0 b := ⟨hx.1.le, hx.2.le⟩
    have g := hsx x hx'
    obtain ⟨t1, t2, t3⟩ := tsin ht hx.1.le g
    have S0 : 0 ≤ Real.sin (s * x) := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hs hx.1.le) (by linarith [Real.pi_pos])
    have C0 : 0 < Real.cos (s * x) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, mul_nonneg hs hx.1.le], g⟩
    have x0 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le (by nlinarith [Real.pi_pos, hx.2, hx.1, mul_nonneg hs (hx.1.le.trans hx.2.le)])
    have st' := star_le hs hb st hx'
    have p := Real.sin_sq_add_cos_sq (s * x)
    have h1 : 0 ≤ (Real.cos x * Real.cos (s * x) - s * Real.sin x) * Real.cos (t * x) * (1 + Real.sin (s * x)) :=
      mul_nonneg (mul_nonneg (by linarith) (C0.le.trans t3)) (by linarith)
    have h2 : 0 ≤ Real.sin x * (s * Real.sin (s * x) * Real.cos (t * x) - t * Real.sin (t * x) * Real.cos (s * x)) * (1 + Real.sin (s * x)) := by
      refine mul_nonneg (mul_nonneg x0 (sub_nonneg.2 ?_)) (by linarith)
      exact mul_le_mul t2 t3 C0.le (t1.trans t2)
    refine nonneg_of_mul_nonneg_right (a := Real.cos (s * x)) ?_ C0
    have e : Real.cos (s * x) * ((Real.cos x * Real.cos (t * x) + Real.sin x * -(t * Real.sin (t * x))) * (1 + Real.sin (s * x)) - Real.sin x * Real.cos (t * x) * (s * Real.cos (s * x))) =
        (Real.cos x * Real.cos (s * x) - s * Real.sin x) * Real.cos (t * x) * (1 + Real.sin (s * x)) +
        Real.sin x * (s * Real.sin (s * x) * Real.cos (t * x) - t * Real.sin (t * x) * Real.cos (s * x)) * (1 + Real.sin (s * x)) +
        s * Real.sin x * Real.cos (t * x) * (1 - (Real.sin (s * x) ^ 2 + Real.cos (s * x) ^ 2)) := by ring
    rw [e, p]; linarith

/-- the coefficients `b_r` rise (`a = s/2`, `β_r = π/4 + q x`, `β_1 = π/4 + a x`) -/
theorem b_mono {a q b : ℝ} (hq : |q| ≤ a) (hb : (2 * a + 2) * b < Real.pi / 2) (st : 2 * a * Real.sin b ≤ Real.cos b * Real.cos (2 * a * b)) :
    MonotoneOn (fun x => Real.sin x * Real.sin (Real.pi / 4 + q * x) / Real.sin (Real.pi / 4 + a * x)) (Set.Icc 0 b) := by
  have ha : 0 ≤ a := (abs_nonneg q).trans hq
  have hP := Real.pi_pos
  have hax : ∀ x ∈ Set.Icc 0 b, a * x < Real.pi / 4 := fun x hx => by
    have := mul_le_mul_of_nonneg_left hx.2 ha; have := hx.1.trans hx.2; nlinarith
  refine mono_quot (N' := fun x => Real.cos x * Real.sin (Real.pi / 4 + q * x) + Real.sin x * (q * Real.cos (Real.pi / 4 + q * x))) (D' := fun x => a * Real.cos (Real.pi / 4 + a * x))
    (fun x => (Real.hasDerivAt_sin x).mul (dsin _ q x)) (fun x => dsin _ a x) (fun x hx => ?_) fun x hx => ?_
  · have := mul_nonneg ha hx.1; have := hax x hx
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  · have hx' : x ∈ Set.Icc 0 b := ⟨hx.1.le, hx.2.le⟩
    have g := hax x hx'
    have g0 := mul_nonneg ha hx.1.le
    have q1 : |q * x| ≤ a * x := by rw [abs_mul, abs_of_pos hx.1]; exact mul_le_mul_of_nonneg_right hq hx.1.le
    obtain ⟨q2, q3⟩ := abs_le.1 q1
    obtain ⟨q4, q5⟩ := abs_le.1 hq
    set s1 := Real.sin (Real.pi / 4 + a * x) with hs1
    set c1 := Real.cos (Real.pi / 4 + a * x) with hc1
    set sq := Real.sin (Real.pi / 4 + q * x) with hsq
    set cq := Real.cos (Real.pi / 4 + q * x) with hcq
    have c1p : 0 < c1 := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have s1p : 0 < s1 := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have e1 : c1 = Real.sin (Real.pi / 4 - a * x) := by rw [hc1, ← Real.sin_pi_div_two_sub]; congr 1; ring
    have e2 : s1 = Real.cos (Real.pi / 4 - a * x) := by rw [hs1, ← Real.cos_pi_div_two_sub]; congr 1; ring
    have k1 : c1 ≤ sq := by rw [e1]; exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have k2 : cq ≤ s1 := by rw [e2]; exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    have k3 : 0 < cq := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have dbl : Real.cos (2 * a * x) = 2 * s1 * c1 := by
      rw [hs1, hc1, ← Real.sin_two_mul, show 2 * (Real.pi / 4 + a * x) = Real.pi / 2 - -(2 * a * x) by ring, Real.sin_pi_div_two_sub, Real.cos_neg]
    have st' := star_le (s := 2 * a) (by linarith) hb st hx'
    rw [dbl] at st'
    have x0 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le (by nlinarith [hx.2, hx.1])
    have p := Real.sin_sq_add_cos_sq (Real.pi / 4 + a * x)
    rw [← hs1, ← hc1] at p
    have K : 0 ≤ q * cq * c1 + a * s1 * sq := by
      have k4 : cq * c1 ≤ s1 * sq := mul_le_mul k2 k1 c1p.le s1p.le
      have k5 : -(a * (cq * c1)) ≤ q * (cq * c1) := by
        have := mul_le_mul_of_nonneg_right q4 (mul_pos k3 c1p).le; linarith
      have k6 := mul_le_mul_of_nonneg_left k4 ha
      nlinarith
    refine nonneg_of_mul_nonneg_right (a := c1) ?_ c1p
    have h1 : 0 ≤ (Real.cos x * (s1 * c1) - a * Real.sin x) * sq := mul_nonneg (by nlinarith) (c1p.le.trans k1)
    have h2 : 0 ≤ Real.sin x * s1 * (q * cq * c1 + a * s1 * sq) := mul_nonneg (mul_nonneg x0 s1p.le) K
    have e : c1 * ((Real.cos x * sq + Real.sin x * (q * cq)) * s1 - Real.sin x * sq * (a * c1)) =
        (Real.cos x * (s1 * c1) - a * Real.sin x) * sq + Real.sin x * s1 * (q * cq * c1 + a * s1 * sq) + a * Real.sin x * sq * (1 - (s1 ^ 2 + c1 ^ 2)) := by ring
    rw [e, p]; linarith

/-- `cos(y x) / cos((y+1) x)` rises -/
theorem r_mono {y b : ℝ} (hy : 0 ≤ y) (hb : (y + 1) * b < Real.pi / 2) : MonotoneOn (fun x => Real.cos (y * x) / Real.cos ((y + 1) * x)) (Set.Icc 0 b) := by
  have hP := Real.pi_pos
  have h1 : ∀ x ∈ Set.Icc 0 b, (y + 1) * x < Real.pi / 2 := fun x hx => by
    have := mul_le_mul_of_nonneg_left hx.2 (show 0 ≤ y + 1 by linarith); linarith
  refine mono_quot (fun x => dcos0 y x) (fun x => dcos0 (y + 1) x) (fun x hx => ?_) fun x hx => ?_
  · have := mul_nonneg (show 0 ≤ y + 1 by linarith) hx.1
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, h1 x hx⟩
  · have hx' : x ∈ Set.Icc 0 b := ⟨hx.1.le, hx.2.le⟩
    obtain ⟨t1, t2, t3⟩ := tsin (s := y + 1) (t := y) (by rw [abs_of_nonneg hy]; linarith) hx.1.le (h1 x hx')
    have c1 : 0 < Real.cos ((y + 1) * x) := Real.cos_pos_of_mem_Ioo ⟨by have := mul_nonneg (show 0 ≤ y + 1 by linarith) hx.1.le; linarith, h1 x hx'⟩
    have := mul_le_mul t2 t3 c1.le (t1.trans t2)
    linarith

set_option maxHeartbeats 1600000 in
/-- the function `A/κ_1` falls -/
theorem A_anti {s b : ℝ} (hs : 0 ≤ s) (hb : (s + 2) * b < Real.pi / 2) :
    MonotoneOn (fun x => -(Real.cos ((s + 2) * x) * (1 + Real.sin (s * x))) / ((1 + Real.sin ((s + 2) * x)) * Real.cos ((s + 1) * x))) (Set.Icc 0 b) := by
  have hP := Real.pi_pos
  have h2 : ∀ x ∈ Set.Icc 0 b, (s + 2) * x < Real.pi / 2 := fun x hx => by
    have := mul_le_mul_of_nonneg_left hx.2 (show 0 ≤ s + 2 by linarith); linarith
  refine mono_quot (N' := fun x => -(-((s + 2) * Real.sin ((s + 2) * x)) * (1 + Real.sin (s * x)) + Real.cos ((s + 2) * x) * (s * Real.cos (s * x))))
    (D' := fun x => (s + 2) * Real.cos ((s + 2) * x) * Real.cos ((s + 1) * x) + (1 + Real.sin ((s + 2) * x)) * -((s + 1) * Real.sin ((s + 1) * x)))
    (fun x => ((dcos0 (s + 2) x).mul ((dsin0 s x).const_add 1)).neg) (fun x => ((dsin0 (s + 2) x).const_add 1).mul (dcos0 (s + 1) x)) (fun x hx => ?_) fun x hx => ?_
  · have x0 := hx.1
    have g := h2 x hx
    have g0 := mul_nonneg hs x0
    have S0 : 0 ≤ Real.sin ((s + 2) * x) := Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by linarith)
    exact mul_pos (by linarith) (Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩)
  · have hx' : x ∈ Set.Icc 0 b := ⟨hx.1.le, hx.2.le⟩
    have x0 := hx.1
    have g := h2 x hx'
    have g0 := mul_nonneg hs x0.le
    set S := Real.sin ((s + 2) * x) with hS
    set C := Real.cos ((s + 2) * x) with hC
    set S1 := Real.sin ((s + 1) * x) with hS1
    set C1 := Real.cos ((s + 1) * x) with hC1
    set S2 := Real.sin (s * x) with hS2
    set C2 := Real.cos (s * x) with hC2
    have p0 : S ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have p1 : S1 ^ 2 + C1 ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have p2 : S2 ^ 2 + C2 ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have Sp : 0 ≤ S := Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by linarith)
    have S1p : 0 ≤ S1 := Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)
    have S2p : 0 ≤ S2 := Real.sin_nonneg_of_nonneg_of_le_pi g0 (by nlinarith)
    have Cp : 0 < C := Real.cos_pos_of_mem_Ioo ⟨by nlinarith, g⟩
    have C1p : 0 < C1 := Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
    have C2p : 0 < C2 := Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
    have C1C : C ≤ C1 := Real.cos_le_cos_of_nonneg_of_le_pi (by nlinarith) (by linarith) (by nlinarith)
    -- `(s x) cos((s+2) x) ≤ 1`
    have k1 : s * x * C ≤ 1 := by
      have a1 : s * x ≤ (s + 2) * x := by nlinarith
      have a2 : (s + 2) * x ≤ Real.tan ((s + 2) * x) := Real.le_tan (by nlinarith) g
      have a3 : (s + 2) * x * C ≤ S := by
        rw [Real.tan_eq_sin_div_cos] at a2
        exact (le_div_iff₀ Cp).1 a2
      have a4 : S ≤ 1 := Real.sin_le_one _
      have := mul_le_mul_of_nonneg_right a1 Cp.le
      linarith
    -- `cos(s x) - cos((s+1) x) ≤ x sin((s+1) x)`
    have k2 : C2 - C1 ≤ x * S1 := by
      have a1 : C2 - C1 = 2 * Real.sin (s * x + x / 2) * Real.sin (x / 2) := by
        have := Real.cos_sub_cos (s * x) ((s + 1) * x)
        rw [hC2, hC1, this, show (s * x + (s + 1) * x) / 2 = s * x + x / 2 by ring, show (s * x - (s + 1) * x) / 2 = -(x / 2) by ring, Real.sin_neg]; ring
      have a2 : Real.sin (x / 2) ≤ x / 2 := Real.sin_le (by linarith)
      have a3 : Real.sin (s * x + x / 2) ≤ S1 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by nlinarith) (by nlinarith)
      have a4 : 0 ≤ Real.sin (x / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by nlinarith)
      have a5 := mul_le_mul a3 a2 a4 S1p
      rw [a1]; linarith
    have k3 : Real.sin x = S1 * C2 - C1 * S2 := by
      rw [hS1, hC2, hC1, hS2, ← Real.sin_sub]; congr 1; ring
    have k4 : Real.sin x ≤ x := Real.sin_le x0.le
    -- the bracket
    have k5 : C2 * (1 + S1) - C1 * (1 + S2) ≤ x * (1 + S1) := by nlinarith
    have k6 : s * (C2 / (1 + S2)) ≤ s * (C1 / (1 + S1)) + s * x := by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ hs
      rw [div_add' _ _ _ (by linarith), div_le_div_iff₀ (by linarith) (by linarith)]
      have : 0 ≤ x * (1 + S1) * S2 := by positivity
      nlinarith
    have k7 : S1 / C1 = 1 / C1 - C1 / (1 + S1) := by
      field_simp; nlinarith
    have k8 : (s + 1) / C1 ≤ (s + 1) / C := div_le_div_of_nonneg_left (by linarith) Cp C1C
    have k9 : s * x ≤ 1 / C := (le_div_iff₀ Cp).2 k1
    have k10 : 0 ≤ C1 / (1 + S1) := div_nonneg C1p.le (by linarith)
    have br : 0 ≤ (s + 2) / C - s * (C2 / (1 + S2)) - (s + 1) * (S1 / C1) := by
      have e1 : (s + 2) / C = (s + 1) / C + 1 / C := by rw [← add_div]; congr 1; ring
      have e2 : (s + 1) * (S1 / C1) = (s + 1) / C1 - (s + 1) * (C1 / (1 + S1)) := by rw [k7]; ring
      rw [e1, e2]
      linarith
    have pos : 0 < C * (1 + S2) * (1 + S) * C1 := by positivity
    have := mul_nonneg pos.le br
    have e : C * (1 + S2) * (1 + S) * C1 * ((s + 2) / C - s * (C2 / (1 + S2)) - (s + 1) * (S1 / C1)) =
        (s + 2) * (1 + S2) * (1 + S) * C1 - s * C2 * C * (1 + S) * C1 - (s + 1) * S1 * C * (1 + S2) * (1 + S) := by
      have : (1 + S2) ≠ 0 := by linarith
      field_simp
    rw [e] at this
    have f : (-(-((s + 2) * S) * (1 + S2) + C * (s * C2))) * ((1 + S) * C1) - -(C * (1 + S2)) * ((s + 2) * C * C1 + (1 + S) * -((s + 1) * S1)) =
        (s + 2) * (1 + S2) * (1 + S) * C1 - s * C2 * C * (1 + S) * C1 - (s + 1) * S1 * C * (1 + S2) * (1 + S) - (s + 2) * (1 + S2) * C1 * (1 - (S ^ 2 + C ^ 2)) := by ring
    rw [f, p0]; linarith

/-- the number `H_l` at the angle `x` from the numbers `E_(r+1) = F r`, `p = h/2`, `m = h - 1` formula (2.2) -/
noncomputable def Hl (p : ℝ) (m : ℕ) (F : ℕ → ℝ) (x : ℝ) : ℝ := (∑ r ∈ range m, Real.cos ((p - (r + 1)) * x) * F r) / (2 * Real.cos (p * x))

/-- the function `Q_(j+1)` formula (5.1) -/
noncomputable def QQ (p : ℝ) (m : ℕ) (F : ℕ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  Real.cos ((p - j) * x) * F j - 2 * Real.sin x * ∑ r ∈ range j, Real.sin ((p - (r + 1)) * x) * F r - 2 * Real.sin x * (1 - Real.sin (p * x)) * Hl p m F x

/-- `Q_(j+1)` is positive on `[0, b]`, and `Q_(j+1)/κ_(j+1)` falls -/
def PP (p : ℝ) (m : ℕ) (F : ℕ → ℝ) (b : ℝ) (j : ℕ) : Prop :=
  (∀ x ∈ Set.Icc 0 b, 0 < QQ p m F j x) ∧ AntitoneOn (fun x => QQ p m F j x / Real.cos ((p - (j + 1)) * x)) (Set.Icc 0 b)

theorem anti_sum {b c : ℝ} {n : ℕ} {f : ℕ → ℝ → ℝ} {F : ℕ → ℝ} (hf : ∀ r ∈ range n, MonotoneOn (f r) (Set.Icc 0 b)) (hF : ∀ r ∈ range n, 0 ≤ F r) :
    AntitoneOn (fun x => c - ∑ r ∈ range n, f r x * F r) (Set.Icc 0 b) := fun x hx y hy h =>
  sub_le_sub_left (sum_le_sum fun r hr => mul_le_mul_of_nonneg_right (hf r hr hx hy h) (hF r hr)) c

theorem anti_mul {b : ℝ} {f g : ℝ → ℝ} (hf : AntitoneOn f (Set.Icc 0 b)) (hg : AntitoneOn g (Set.Icc 0 b)) (f0 : ∀ x ∈ Set.Icc 0 b, 0 ≤ f x) (g0 : ∀ x ∈ Set.Icc 0 b, 0 ≤ g x) :
    AntitoneOn (fun x => f x * g x) (Set.Icc 0 b) := fun x hx y hy h => mul_le_mul (hf hx hy h) (hg hx hy h) (g0 y hy) (f0 x hx)

/-- the closed form of `Q_1` (Lemma 4) -/
theorem Q0_form {n : ℕ} {F : ℕ → ℝ} (hF : F (n + 2) = F 0) {s x : ℝ} (hs : s = n / 2) (hC : Real.cos ((s + 2) * x) ≠ 0) (hS : 1 + Real.sin ((s + 2) * x) ≠ 0) (hS2 : 1 + Real.sin (s * x) ≠ 0) :
    QQ (s + 2) (n + 3) F 0 x = Real.cos ((s + 2) * x) * (1 + Real.sin (s * x)) / (1 + Real.sin ((s + 2) * x)) *
      (F 0 - ∑ r ∈ range (n + 1), Real.sin x * Real.cos ((s - r) * x) / (1 + Real.sin (s * x)) * F (r + 1)) := by
  have e1 : ∑ r ∈ range (n + 3), Real.cos ((s + 2 - (r + 1)) * x) * F r = 2 * Real.cos ((s + 1) * x) * F 0 + ∑ r ∈ range (n + 1), Real.cos ((s - r) * x) * F (r + 1) := by
    rw [sum_range_succ, sum_range_succ', hF]
    have a1 : Real.cos ((s + 2 - ((n + 2 : ℕ) + 1)) * x) = Real.cos ((s + 1) * x) := by
      rw [← Real.cos_neg]; congr 1; push_cast; rw [hs]; ring
    have a2 : Real.cos ((s + 2 - ((0 : ℕ) + 1)) * x) = Real.cos ((s + 1) * x) := by
      congr 1; push_cast; ring
    have a3 : ∑ k ∈ range (n + 1), Real.cos ((s + 2 - ((k + 1 : ℕ) + 1)) * x) * F (k + 1) = ∑ r ∈ range (n + 1), Real.cos ((s - r) * x) * F (r + 1) :=
      sum_congr rfl fun r _ => by congr 2; push_cast; ring
    rw [a1, a2, a3]; ring
  have e2 : ∑ r ∈ range (n + 1), Real.sin x * Real.cos ((s - r) * x) / (1 + Real.sin (s * x)) * F (r + 1) = Real.sin x / (1 + Real.sin (s * x)) * ∑ r ∈ range (n + 1), Real.cos ((s - r) * x) * F (r + 1) := by
    rw [mul_sum]; exact sum_congr rfl fun r _ => by ring
  have e3 : 2 * Real.sin x * Real.cos ((s + 1) * x) = Real.sin ((s + 2) * x) - Real.sin (s * x) := by
    rw [show (s + 2) * x = (s + 1) * x + x by ring, show s * x = (s + 1) * x - x by ring, Real.sin_add, Real.sin_sub]; ring
  have p := Real.sin_sq_add_cos_sq ((s + 2) * x)
  unfold QQ Hl
  rw [e1, e2, sum_range_zero, mul_zero, sub_zero, Nat.cast_zero, sub_zero]
  set T := ∑ r ∈ range (n + 1), Real.cos ((s - r) * x) * F (r + 1)
  set S := Real.sin ((s + 2) * x)
  set C := Real.cos ((s + 2) * x)
  set S2 := Real.sin (s * x)
  set C1 := Real.cos ((s + 1) * x)
  have q : (1 - S) / C = C / (1 + S) := by
    rw [div_eq_div_iff hC hS]; linear_combination (-1 : ℝ) * p
  have f1 : 2 * Real.sin x * (1 - S) * ((2 * C1 * F 0 + T) / (2 * C)) = (1 - S) / C * ((2 * Real.sin x * C1) * F 0 + Real.sin x * T) := by
    field_simp
  rw [f1, q, e3]
  field_simp
  ring

/-- **the nodes of the first kind** (Lemma 4) -/
theorem kind_a {n : ℕ} {F : ℕ → ℝ} (hF : F (n + 2) = F 0) (F0 : ∀ r, r ≤ n + 2 → 0 ≤ F r) {s b : ℝ} (hs : s = n / 2) (hb : (s + 2) * b < Real.pi / 2) (hb0 : 0 ≤ b)
    (st : s * Real.sin b ≤ Real.cos b * Real.cos (s * b)) (h : 0 < QQ (s + 2) (n + 3) F 0 b) : PP (s + 2) (n + 3) F b 0 := by
  have hP := Real.pi_pos
  have s0 : 0 ≤ s := by rw [hs]; positivity
  have facts : ∀ x ∈ Set.Icc 0 b, 0 < Real.cos ((s + 2) * x) ∧ 0 < 1 + Real.sin ((s + 2) * x) ∧ 0 < 1 + Real.sin (s * x) ∧ 0 < Real.cos ((s + 1) * x) := fun x hx => by
    have x0 := hx.1
    have g : (s + 2) * x < Real.pi / 2 := by have := mul_le_mul_of_nonneg_left hx.2 (show 0 ≤ s + 2 by linarith); linarith
    have g0 := mul_nonneg s0 x0
    have h1 := Real.sin_nonneg_of_nonneg_of_le_pi (x := (s + 2) * x) (by nlinarith) (by linarith)
    have h2 := Real.sin_nonneg_of_nonneg_of_le_pi (x := s * x) g0 (by nlinarith)
    exact ⟨Real.cos_pos_of_mem_Ioo ⟨by nlinarith, g⟩, by linarith, by linarith, Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩⟩
  set X : ℝ → ℝ := fun x => F 0 - ∑ r ∈ range (n + 1), Real.sin x * Real.cos ((s - r) * x) / (1 + Real.sin (s * x)) * F (r + 1) with hX
  have aX : AntitoneOn X (Set.Icc 0 b) := anti_sum (f := fun r x => Real.sin x * Real.cos ((s - r) * x) / (1 + Real.sin (s * x))) (F := fun r => F (r + 1))
    (fun r hr => a_mono (by
      have h1 : (r : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hr)
      have h2 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      rw [abs_le]; constructor <;> linarith) hb st) fun r hr => F0 _ (by have := mem_range.1 hr; omega)
  have form : ∀ x ∈ Set.Icc 0 b, QQ (s + 2) (n + 3) F 0 x = Real.cos ((s + 2) * x) * (1 + Real.sin (s * x)) / (1 + Real.sin ((s + 2) * x)) * X x := fun x hx =>
    Q0_form hF hs (facts x hx).1.ne' (facts x hx).2.1.ne' (facts x hx).2.2.1.ne'
  have Ap : ∀ x ∈ Set.Icc 0 b, 0 < Real.cos ((s + 2) * x) * (1 + Real.sin (s * x)) / (1 + Real.sin ((s + 2) * x)) := fun x hx =>
    div_pos (mul_pos (facts x hx).1 (facts x hx).2.2.1) (facts x hx).2.1
  have bm : b ∈ Set.Icc 0 b := ⟨hb0, le_rfl⟩
  have Xb : 0 < X b := by rw [form b bm] at h; exact (mul_pos_iff_of_pos_left (Ap b bm)).1 h
  have Xp : ∀ x ∈ Set.Icc 0 b, 0 < X x := fun x hx => Xb.trans_le (aX hx bm hx.2)
  refine ⟨fun x hx => by rw [form x hx]; exact mul_pos (Ap x hx) (Xp x hx), ?_⟩
  have aA := A_anti s0 hb
  have := anti_mul (f := fun x => Real.cos ((s + 2) * x) * (1 + Real.sin (s * x)) / ((1 + Real.sin ((s + 2) * x)) * Real.cos ((s + 1) * x))) (g := X)
    (fun x hx y hy hxy => by have := aA hx hy hxy; simp only [neg_div] at this; linarith) aX
    (fun x hx => (div_pos (mul_pos (facts x hx).1 (facts x hx).2.2.1) (mul_pos (facts x hx).2.1 (facts x hx).2.2.2)).le) fun x hx => (Xp x hx).le
  refine this.congr fun x hx => ?_
  show _ = QQ (s + 2) (n + 3) F 0 x / _
  rw [form x hx, show (s + 2 - ((0 : ℕ) + 1)) * x = (s + 1) * x by push_cast; ring]
  have := (facts x hx).2.1.ne'; have := (facts x hx).2.2.2.ne'
  field_simp

/-- one step of a chain formula (5.4) -/
theorem QQ_succ (p : ℝ) (m : ℕ) (F : ℕ → ℝ) (j : ℕ) (x : ℝ) :
    QQ p m F (j + 1) x = QQ p m F j x + Real.cos ((p - (j + 1)) * x) * F (j + 1) - Real.cos ((p - (j + 2)) * x) * F j := by
  have e : 2 * Real.sin x * Real.sin ((p - (j + 1)) * x) = Real.cos ((p - (j + 2)) * x) - Real.cos ((p - j) * x) := by
    rw [show (p - (j + 2)) * x = (p - (j + 1)) * x - x by ring, show (p - j) * x = (p - (j + 1)) * x + x by ring, Real.cos_add, Real.cos_sub]; ring
  unfold QQ
  rw [sum_range_succ]
  push_cast
  linear_combination (-F j) * e

/-- **the step of a chain** (Lemma 6 (i)) -/
theorem kind_c {p b : ℝ} {m : ℕ} {F : ℕ → ℝ} {j : ℕ} (hb0 : 0 ≤ b) (hj : (j : ℝ) + 2 ≤ p) (hb : p * b < Real.pi / 2) (F0 : 0 ≤ F j) (P : PP p m F b j) (h : 0 < QQ p m F (j + 1) b) :
    PP p m F b (j + 1) := by
  have hP := Real.pi_pos
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  set y : ℝ := p - (j + 2) with hy
  have y0 : 0 ≤ y := by linarith
  have yb : (y + 1) * b < Real.pi / 2 := by nlinarith
  have kp : ∀ x ∈ Set.Icc 0 b, 0 < Real.cos (y * x) ∧ 0 < Real.cos ((y + 1) * x) := fun x hx => by
    have g : (y + 1) * x < Real.pi / 2 := by have := mul_le_mul_of_nonneg_left hx.2 (show 0 ≤ y + 1 by linarith); linarith
    have g0 := mul_nonneg y0 hx.1
    have x0 := hx.1
    exact ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, by nlinarith⟩, Real.cos_pos_of_mem_Ioo ⟨by nlinarith, g⟩⟩
  have rm := r_mono y0 yb
  have ey : ∀ x, (p - ((j : ℝ) + 1)) * x = (y + 1) * x := fun x => by rw [hy]; ring
  have form : ∀ x ∈ Set.Icc 0 b, QQ p m F (j + 1) x / Real.cos ((y + 1) * x) = QQ p m F j x / Real.cos ((y + 1) * x) + F (j + 1) - Real.cos (y * x) / Real.cos ((y + 1) * x) * F j := fun x hx => by
    rw [QQ_succ, ey, ← hy]
    have := (kp x hx).2.ne'
    field_simp
  have a1 : AntitoneOn (fun x => QQ p m F (j + 1) x / Real.cos ((y + 1) * x)) (Set.Icc 0 b) := fun x hx z hz hxz => by
    have h1 := P.2 hx hz hxz
    simp only [ey] at h1
    have h2 := mul_le_mul_of_nonneg_right (rm hx hz hxz) F0
    show QQ p m F (j + 1) z / _ ≤ QQ p m F (j + 1) x / _
    rw [form x hx, form z hz]
    simp only at h2
    linarith
  have bm : b ∈ Set.Icc 0 b := ⟨hb0, le_rfl⟩
  have q1 : ∀ x ∈ Set.Icc 0 b, 0 < QQ p m F (j + 1) x / Real.cos ((y + 1) * x) := fun x hx => (div_pos h (kp b bm).2).trans_le (a1 hx bm hx.2)
  refine ⟨fun x hx => by have := mul_pos (q1 x hx) (kp x hx).2; rwa [div_mul_cancel₀ _ (kp x hx).2.ne'] at this, ?_⟩
  have a2 : AntitoneOn (fun x => Real.cos ((y + 1) * x) / Real.cos (y * x)) (Set.Icc 0 b) := fun x hx z hz hxz => by
    have h1 := rm hx hz hxz
    have h2 := one_div_le_one_div_of_le (div_pos (kp x hx).1 (kp x hx).2) h1
    simpa only [one_div_div] using h2
  refine (anti_mul a1 a2 (fun x hx => (q1 x hx).le) fun x hx => (div_pos (kp x hx).2 (kp x hx).1).le).congr fun x hx => ?_
  show QQ p m F (j + 1) x / Real.cos ((y + 1) * x) * (Real.cos ((y + 1) * x) / Real.cos (y * x)) = QQ p m F (j + 1) x / _
  rw [show (p - (((j + 1 : ℕ) : ℝ) + 1)) * x = y * x by rw [hy]; push_cast; ring, div_mul_div_cancel₀ (kp x hx).2.ne']

/-- the closed form of `Q_(h/2)` (Lemma 5) -/
theorem Qh_form {j : ℕ} {F : ℕ → ℝ} (hF : ∀ r, r < j → F (2 * j - r) = F r) {a x : ℝ} (ha : a = ((j : ℝ) - 1) / 2) (hu : 0 < Real.cos (Real.pi / 4 - (j + 1) * x / 2))
    (hC : 0 < Real.cos (((j : ℝ) + 1) * x)) (hB : 0 < Real.sin (Real.pi / 4 + a * x)) :
    QQ ((j : ℝ) + 1) (2 * j + 1) F j x = Real.sin (Real.pi / 4 + a * x) / Real.cos (Real.pi / 4 - (j + 1) * x / 2) *
      (F j - ∑ r ∈ range j, Real.sin x * Real.sin (Real.pi / 4 + (a - r) * x) / Real.sin (Real.pi / 4 + a * x) * (2 * F r)) := by
  set u := Real.pi / 4 - (j + 1) * x / 2 with hu'
  have e1 : ∑ r ∈ range (2 * j + 1), Real.cos (((j : ℝ) + 1 - (r + 1)) * x) * F r = F j + 2 * ∑ r ∈ range j, Real.cos (((j : ℝ) - r) * x) * F r := by
    rw [show 2 * j + 1 = (j + 1) + j by ring, sum_range_add, sum_range_succ]
    have a1 : Real.cos (((j : ℝ) + 1 - (j + 1)) * x) = 1 := by rw [sub_self, zero_mul, Real.cos_zero]
    have a2 : ∑ i ∈ range j, Real.cos (((j : ℝ) + 1 - ((j + 1 + i : ℕ) + 1)) * x) * F (j + 1 + i) = ∑ r ∈ range j, Real.cos (((j : ℝ) - r) * x) * F r := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun r hr => ?_
      have hr := mem_range.1 hr
      rw [show j + 1 + (j - 1 - r) = 2 * j - r by omega, hF r hr]
      congr 1
      rw [← Real.cos_neg]; congr 1
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have a3 : ∑ r ∈ range j, Real.cos (((j : ℝ) + 1 - (r + 1)) * x) * F r = ∑ r ∈ range j, Real.cos (((j : ℝ) - r) * x) * F r := sum_congr rfl fun r _ => by congr 2; ring
    rw [a1, a2, a3]; ring
  have eS : Real.sin (((j : ℝ) + 1) * x) = Real.cos u ^ 2 - Real.sin u ^ 2 := by
    rw [← Real.cos_two_mul', ← Real.cos_pi_div_two_sub]; congr 1; rw [hu']; ring
  have eC : Real.cos (((j : ℝ) + 1) * x) = 2 * Real.sin u * Real.cos u := by
    rw [← Real.sin_two_mul, ← Real.sin_pi_div_two_sub]; congr 1; rw [hu']; ring
  have pu := Real.sin_sq_add_cos_sq u
  have su : Real.sin u ≠ 0 := fun h => by rw [eC, h] at hC; simp at hC
  have eB : Real.sin (Real.pi / 4 + a * x) = Real.cos x * Real.cos u - Real.sin x * Real.sin u := by
    rw [← Real.cos_add, ← Real.sin_pi_div_two_sub]; congr 1; rw [hu', ha]; ring
  have eb : ∀ r : ℕ, Real.sin (Real.pi / 4 + (a - r) * x) = Real.sin (((j : ℝ) - r) * x) * Real.cos u + Real.cos (((j : ℝ) - r) * x) * Real.sin u := fun r => by
    rw [← Real.sin_add]; congr 1; rw [hu', ha]; ring
  have e2 : ∑ r ∈ range j, Real.sin x * Real.sin (Real.pi / 4 + (a - r) * x) / Real.sin (Real.pi / 4 + a * x) * (2 * F r) =
      2 * Real.sin x / Real.sin (Real.pi / 4 + a * x) * (Real.cos u * ∑ r ∈ range j, Real.sin (((j : ℝ) - r) * x) * F r + Real.sin u * ∑ r ∈ range j, Real.cos (((j : ℝ) - r) * x) * F r) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun r _ => by rw [eb r]; ring
  have e3 : ∑ r ∈ range j, Real.sin (((j : ℝ) + 1 - (r + 1)) * x) * F r = ∑ r ∈ range j, Real.sin (((j : ℝ) - r) * x) * F r := sum_congr rfl fun r _ => by congr 2; ring
  unfold QQ Hl
  rw [e1, e2, e3, show ((j : ℝ) + 1 - j) * x = x by ring]
  set T := ∑ r ∈ range j, Real.cos (((j : ℝ) - r) * x) * F r
  set T' := ∑ r ∈ range j, Real.sin (((j : ℝ) - r) * x) * F r
  have f1 : 2 * Real.sin x * (1 - Real.sin (((j : ℝ) + 1) * x)) * ((F j + 2 * T) / (2 * Real.cos (((j : ℝ) + 1) * x))) = Real.sin x * (Real.sin u / Real.cos u) * (F j + 2 * T) := by
    rw [eC, show 1 - Real.sin (((j : ℝ) + 1) * x) = 2 * Real.sin u ^ 2 by rw [eS]; linear_combination (-1 : ℝ) * pu]
    have := hu.ne'
    field_simp
  rw [f1]
  have q1 := hu.ne'
  have q2 := hB.ne'
  clear e1 e2 e3 f1 eb eS eC hC
  generalize Real.sin (Real.pi / 4 + a * x) = Bv at eB q2 ⊢
  field_simp
  rw [eB]; ring

/-- **the nodes of the second kind** (Lemma 5): `2k = h` -/
theorem kind_b {j : ℕ} (hj : 1 ≤ j) {F : ℕ → ℝ} (hF : ∀ r, r < j → F (2 * j - r) = F r) (F0 : ∀ r, r < j → 0 ≤ F r) {b : ℝ} (hb0 : 0 ≤ b) (hb : ((j : ℝ) + 1) * b < Real.pi / 2)
    (st : ((j : ℝ) - 1) * Real.sin b ≤ Real.cos b * Real.cos (((j : ℝ) - 1) * b)) (h : 0 < QQ ((j : ℝ) + 1) (2 * j + 1) F j b) : ∀ x ∈ Set.Icc 0 b, 0 < QQ ((j : ℝ) + 1) (2 * j + 1) F j x := by
  have hP := Real.pi_pos
  have j1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  set a : ℝ := ((j : ℝ) - 1) / 2 with ha
  have a0 : 0 ≤ a := by rw [ha]; linarith
  have facts : ∀ x ∈ Set.Icc 0 b, 0 < Real.cos (Real.pi / 4 - (j + 1) * x / 2) ∧ 0 < Real.cos (((j : ℝ) + 1) * x) ∧ 0 < Real.sin (Real.pi / 4 + a * x) := fun x hx => by
    have x0 := hx.1
    have g : ((j : ℝ) + 1) * x < Real.pi / 2 := by have := mul_le_mul_of_nonneg_left hx.2 (show 0 ≤ (j : ℝ) + 1 by linarith); linarith
    have g0 : 0 ≤ ((j : ℝ) + 1) * x := by positivity
    have g1 := mul_nonneg a0 x0
    have g2 : a * x ≤ ((j : ℝ) + 1) * x / 2 := by rw [ha]; nlinarith
    exact ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩, Real.cos_pos_of_mem_Ioo ⟨by linarith, g⟩, Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)⟩
  have form := fun x hx => Qh_form hF ha (facts x hx).1 (facts x hx).2.1 (facts x hx).2.2
  set X : ℝ → ℝ := fun x => F j - ∑ r ∈ range j, Real.sin x * Real.sin (Real.pi / 4 + (a - r) * x) / Real.sin (Real.pi / 4 + a * x) * (2 * F r) with hX
  have aX : AntitoneOn X (Set.Icc 0 b) := anti_sum (f := fun r x => Real.sin x * Real.sin (Real.pi / 4 + (a - r) * x) / Real.sin (Real.pi / 4 + a * x)) (F := fun r => 2 * F r)
    (fun r hr => b_mono (by
      have h1 : (r : ℝ) + 1 ≤ j := by exact_mod_cast mem_range.1 hr
      have h2 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      rw [abs_le]; constructor <;> linarith) (by rw [show 2 * a + 2 = (j : ℝ) + 1 by rw [ha]; ring]; exact hb) (by rw [show 2 * a = (j : ℝ) - 1 by rw [ha]; ring]; exact st))
    fun r hr => mul_nonneg zero_le_two (F0 r (mem_range.1 hr))
  have bm : b ∈ Set.Icc 0 b := ⟨hb0, le_rfl⟩
  have Xb : 0 < X b := by rw [form b bm] at h; exact (mul_pos_iff_of_pos_left (div_pos (facts b bm).2.2 (facts b bm).1)).1 h
  intro x hx
  rw [form x hx]
  exact mul_pos (div_pos (facts x hx).2.2 (facts x hx).1) (Xb.trans_le (aX hx bm hx.2))

end Scalar

end FANSTART

/-! ## Part 2. The path of heights for abstract data -/

/-! Matrix part of the path of heights: Theorem 1 of max-startb3 for abstract node data. -/

namespace FANSTART

open Finset Matrix

section Seq

variable {φ : ℝ} {hs E : ℕ → ℝ}

/-- the telescoping sum (2.4) -/
theorem tele (h0 : hs 0 = 0) (hr : ∀ j, hs (j + 2) + hs j = 2 * Real.cos φ * hs (j + 1) - E (j + 1)) {y : ℕ → ℝ} (hy : ∀ j, y (j + 2) + y j = 2 * Real.cos φ * y (j + 1)) :
    ∀ j, y j * hs (j + 1) - y (j + 1) * hs j = y 0 * hs 1 - ∑ r ∈ range j, y (r + 1) * E (r + 1) := by
  intro j
  induction j with
  | zero => simp [h0]
  | succ j ih =>
    rw [sum_range_succ]
    linear_combination ih + y (j + 1) * hr j - hs (j + 1) * hy j

theorem cos_rec (p φ : ℝ) (j : ℕ) : Real.cos ((p - ((j + 2 : ℕ) : ℝ)) * φ) + Real.cos ((p - (j : ℕ)) * φ) = 2 * Real.cos φ * Real.cos ((p - ((j + 1 : ℕ) : ℝ)) * φ) := by
  rw [show (p - ((j + 2 : ℕ) : ℝ)) * φ = (p - ((j + 1 : ℕ) : ℝ)) * φ - φ by push_cast; ring, show (p - (j : ℕ)) * φ = (p - ((j + 1 : ℕ) : ℝ)) * φ + φ by push_cast; ring, Real.cos_add, Real.cos_sub]; ring

theorem sin_rec (p φ : ℝ) (j : ℕ) : Real.sin ((p - ((j + 2 : ℕ) : ℝ)) * φ) + Real.sin ((p - (j : ℕ)) * φ) = 2 * Real.cos φ * Real.sin ((p - ((j + 1 : ℕ) : ℝ)) * φ) := by
  rw [show (p - ((j + 2 : ℕ) : ℝ)) * φ = (p - ((j + 1 : ℕ) : ℝ)) * φ - φ by push_cast; ring, show (p - (j : ℕ)) * φ = (p - ((j + 1 : ℕ) : ℝ)) * φ + φ by push_cast; ring, Real.sin_add, Real.sin_sub]; ring

/-- the row of `2 - N_φ` at a node with the number `k` (times `m cos(σ φ)`) -/
noncomputable def Rw (p φ : ℝ) (hs : ℕ → ℝ) (k : ℕ) : ℝ :=
  2 * Real.cos ((p - k) * φ) * hs k - (Real.cos ((p - k + 1) * φ) * hs (k + 1) + Real.cos ((p - k - 1) * φ) * hs (k - 1) + 2 * Real.sin φ * hs 1)

/-- formula (2.2) -/
theorem Hl_eq {h : ℕ} (hh : 1 ≤ h) {p : ℝ} (hp : 2 * p = h) (h0 : hs 0 = 0) (hr : ∀ j, hs (j + 2) + hs j = 2 * Real.cos φ * hs (j + 1) - E (j + 1)) (hh0 : hs h = 0) (hh1 : hs (h - 1) = hs 1)
    (hc : Real.cos (p * φ) ≠ 0) : Hl p (h - 1) (fun r => E (r + 1)) φ = hs 1 := by
  have t := tele h0 hr (y := fun j => Real.cos ((p - (j : ℕ)) * φ)) (cos_rec p φ) (h - 1)
  rw [show h - 1 + 1 = h by omega, hh0, hh1] at t
  simp only [mul_zero, zero_sub, Nat.cast_zero, sub_zero] at t
  have e : Real.cos ((p - (h : ℕ)) * φ) = Real.cos (p * φ) := by
    rw [← Real.cos_neg]; congr 1; rw [← hp]; ring
  rw [e] at t
  have e2 : ∑ r ∈ range (h - 1), Real.cos ((p - (r + 1)) * φ) * E (r + 1) = ∑ r ∈ range (h - 1), Real.cos ((p - ((r + 1 : ℕ) : ℝ)) * φ) * E (r + 1) :=
    sum_congr rfl fun r _ => by push_cast; rfl
  unfold Hl
  rw [e2, div_eq_iff (by simpa using hc)]
  linarith

/-- formula (2.1) -/
theorem Rw_eq {h : ℕ} (hh : 1 ≤ h) {p : ℝ} (hp : 2 * p = h) (h0 : hs 0 = 0) (hr : ∀ j, hs (j + 2) + hs j = 2 * Real.cos φ * hs (j + 1) - E (j + 1)) (hh0 : hs h = 0) (hh1 : hs (h - 1) = hs 1)
    (hc : Real.cos (p * φ) ≠ 0) (j : ℕ) : Rw p φ hs (j + 1) = QQ p (h - 1) (fun r => E (r + 1)) j φ := by
  have t := tele h0 hr (y := fun j => Real.sin ((p - (j : ℕ)) * φ)) (sin_rec p φ) j
  have e2 : ∑ r ∈ range j, Real.sin ((p - (r + 1)) * φ) * E (r + 1) = ∑ r ∈ range j, Real.sin ((p - ((r + 1 : ℕ) : ℝ)) * φ) * E (r + 1) :=
    sum_congr rfl fun r _ => by push_cast; rfl
  unfold QQ Rw
  rw [Hl_eq hh hp h0 hr hh0 hh1 hc, e2]
  simp only [Nat.cast_zero, sub_zero] at t
  have a1 : Real.cos ((p - ((j + 1 : ℕ) : ℝ) + 1) * φ) = Real.cos ((p - ((j + 1 : ℕ) : ℝ)) * φ) * Real.cos φ - Real.sin ((p - ((j + 1 : ℕ) : ℝ)) * φ) * Real.sin φ := by rw [add_mul, one_mul, Real.cos_add]
  have a2 : Real.cos ((p - ((j + 1 : ℕ) : ℝ) - 1) * φ) = Real.cos ((p - ((j + 1 : ℕ) : ℝ)) * φ) * Real.cos φ + Real.sin ((p - ((j + 1 : ℕ) : ℝ)) * φ) * Real.sin φ := by rw [sub_mul _ 1, one_mul, Real.cos_sub]
  have a3 : Real.cos ((p - (j : ℕ)) * φ) = Real.cos ((p - ((j + 1 : ℕ) : ℝ)) * φ) * Real.cos φ - Real.sin ((p - ((j + 1 : ℕ) : ℝ)) * φ) * Real.sin φ := by
    rw [show (p - (j : ℕ)) * φ = (p - ((j + 1 : ℕ) : ℝ)) * φ + φ by push_cast; ring, Real.cos_add]
  have a4 : Real.sin ((p - (j : ℕ)) * φ) = Real.sin ((p - ((j + 1 : ℕ) : ℝ)) * φ) * Real.cos φ + Real.cos ((p - ((j + 1 : ℕ) : ℝ)) * φ) * Real.sin φ := by
    rw [show (p - (j : ℕ)) * φ = (p - ((j + 1 : ℕ) : ℝ)) * φ + φ by push_cast; ring, Real.sin_add]
  have hr' := hr j
  have P := Real.sin_sq_add_cos_sq φ
  rw [Nat.add_sub_cancel, a1, a2, a3]
  rw [a4] at t
  set c := Real.cos φ
  set s := Real.sin φ
  set C := Real.cos ((p - ((j + 1 : ℕ) : ℝ)) * φ)
  set S := Real.sin ((p - ((j + 1 : ℕ) : ℝ)) * φ)
  linear_combination (-(C * c - S * s)) * hr' + (2 * s) * t + (-2 * C * hs (j + 1)) * P

end Seq

section Mat

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- `VV Γ j = U_(j-1)(Γ)` -/
noncomputable def VV (Γ : Matrix B B ℝ) : ℕ → Matrix B B ℝ
  | 0 => 0
  | 1 => 1
  | j + 2 => Γ * VV Γ (j + 1) - VV Γ j

theorem VV_comm (Γ : Matrix B B ℝ) : ∀ j, VV Γ j * Γ = Γ * VV Γ j
  | 0 => by simp [VV]
  | 1 => by simp [VV]
  | j + 2 => by
    rw [VV, sub_mul, mul_sub, mul_assoc, VV_comm Γ (j + 1), VV_comm Γ j]

/-- the numbers `h_j = (U_(j-1)(Γ) H)_l` -/
noncomputable def hh (Γ : Matrix B B ℝ) (H : B → ℝ) (l : B) (j : ℕ) : ℝ := (VV Γ j *ᵥ H) l

/-- `e = (2 cos φ - Γ) H` -/
noncomputable def eo (Γ : Matrix B B ℝ) (φ : ℝ) (H : B → ℝ) : B → ℝ := fun i => 2 * Real.cos φ * H i - (Γ *ᵥ H) i

theorem hh_zero (Γ : Matrix B B ℝ) (H : B → ℝ) (l : B) : hh Γ H l 0 = 0 := by simp [hh, VV]

theorem hh_one (Γ : Matrix B B ℝ) (H : B → ℝ) (l : B) : hh Γ H l 1 = H l := by simp [hh, VV]

/-- formula (2.3) -/
theorem hh_rec (Γ : Matrix B B ℝ) (φ : ℝ) (H : B → ℝ) (l : B) (j : ℕ) : hh Γ H l (j + 2) + hh Γ H l j = 2 * Real.cos φ * hh Γ H l (j + 1) - hh Γ (eo Γ φ H) l (j + 1) := by
  have e : eo Γ φ H = (2 * Real.cos φ) • H - Γ *ᵥ H := by ext i; simp [eo]
  have e1 : hh Γ H l (j + 2) = (Γ *ᵥ (VV Γ (j + 1) *ᵥ H)) l - hh Γ H l j := by
    simp only [hh, VV, sub_mulVec, Pi.sub_apply, mulVec_mulVec]
  have e2 : hh Γ (eo Γ φ H) l (j + 1) = 2 * Real.cos φ * hh Γ H l (j + 1) - (Γ *ᵥ (VV Γ (j + 1) *ᵥ H)) l := by
    rw [e]; simp only [hh, mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_mulVec, VV_comm]
  rw [e1, e2]; ring

theorem hh_sub (Γ : Matrix B B ℝ) (H H' : B → ℝ) (l : B) (j : ℕ) : hh Γ (fun i => H i - H' i) l j = hh Γ H l j - hh Γ H' l j := by
  have : (fun i => H i - H' i) = H - H' := rfl
  rw [this]; simp only [hh, mulVec_sub, Pi.sub_apply]

theorem hh_smul (Γ : Matrix B B ℝ) (H : B → ℝ) (c : ℝ) (l : B) (j : ℕ) : hh Γ (fun i => c * H i) l j = c * hh Γ H l j := by
  have : (fun i => c * H i) = c • H := rfl
  rw [this]; simp only [hh, mulVec_smul, Pi.smul_apply, smul_eq_mul]

theorem hh_mono {Γ : Matrix B B ℝ} {j : ℕ} (h0 : ∀ a b, 0 ≤ VV Γ j a b) {H H' : B → ℝ} (h : ∀ i, H i ≤ H' i) (l : B) : hh Γ H l j ≤ hh Γ H' l j :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (h0 l i)

theorem hh_nonneg {Γ : Matrix B B ℝ} {j : ℕ} (h0 : ∀ a b, 0 ≤ VV Γ j a b) {H : B → ℝ} (h : ∀ i, 0 ≤ H i) (l : B) : 0 ≤ hh Γ H l j :=
  Finset.sum_nonneg fun i _ => mul_nonneg (h0 l i) (h i)

/-- **The data of the nodes**: `k`, `l`, `m` of (1.3), with (1.1), (1.2), the chains of Lemma 3 and a positive eigenvector of `Γ`. -/
structure NData (h : ℕ) (Γ : Matrix B B ℝ) (st : B → B) (k : B → ℕ) (l : B → B) (m : B → ℝ) (c : ℝ) : Prop where
  h4 : 4 ≤ h
  g0 : ∀ i j, 0 ≤ Γ i j
  gst : ∀ i j, Γ (st i) (st j) = Γ i j
  stst : ∀ i, st (st i) = i
  nn : ∀ j, j ≤ h → ∀ a b, 0 ≤ VV Γ j a b
  inv : ∀ H : B → ℝ, (∀ i, H (st i) = H i) → ∀ j, j ≤ h → VV Γ (h - j) *ᵥ H = VV Γ j *ᵥ H
  k1 : ∀ i, 1 ≤ k i
  k2 : ∀ i, 2 * k i ≤ h
  mp : ∀ i, 0 < m i
  row : ∀ i j, VV Γ (k i) (l i) j = if j = i then m i else 0
  chain : ∀ i, 2 ≤ k i → 2 * k i < h → ∃ i', l i' = l i ∧ k i' + 1 = k i
  eig : ∃ v : B → ℝ, (∀ i, 0 < v i) ∧ Γ *ᵥ v = c • v

/-- the height `H` is in `K_φ`: it is positive, invariant under the star, and all rows of `2 - N_φ` are positive on it -/
def InK (h : ℕ) (Γ : Matrix B B ℝ) (st : B → B) (k : B → ℕ) (l : B → B) (φ : ℝ) (H : B → ℝ) : Prop :=
  (∀ i, 0 < H i) ∧ (∀ i, H (st i) = H i) ∧ ∀ i, 0 < Rw ((h : ℝ) / 2) φ (hh Γ H (l i)) (k i)

variable {h : ℕ} {Γ : Matrix B B ℝ} {st : B → B} {k : B → ℕ} {l : B → B} {m : B → ℝ} {c : ℝ}

theorem NData.hk (D : NData h Γ st k l m c) (H : B → ℝ) (i : B) : hh Γ H (l i) (k i) = m i * H i := by
  show ∑ j, VV Γ (k i) (l i) j * H j = _
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [D.row, ite_eq_right hj, zero_mul]) (fun hi => absurd (Finset.mem_univ i) hi), D.row, ite_eq_left rfl]

theorem NData.eo_st (D : NData h Γ st k l m c) {φ : ℝ} {H : B → ℝ} (hH : ∀ i, H (st i) = H i) (i : B) : eo Γ φ H (st i) = eo Γ φ H i := by
  have e : (Γ *ᵥ H) (st i) = (Γ *ᵥ H) i := by
    show ∑ j, Γ (st i) j * H j = ∑ j, Γ i j * H j
    refine Finset.sum_nbij' st st (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _) (fun j _ => D.stst j) (fun j _ => D.stst j) fun j _ => ?_
    rw [hH j, ← D.gst (st i) j, D.stst]
  unfold eo; rw [e, hH]

theorem NData.hh_top (D : NData h Γ st k l m c) {H : B → ℝ} (hH : ∀ i, H (st i) = H i) (a : B) : hh Γ H a h = 0 ∧ hh Γ H a (h - 1) = hh Γ H a 1 := by
  have h4 := D.h4
  constructor
  · have := D.inv H hH 0 (by omega)
    rw [Nat.sub_zero] at this
    show (VV Γ h *ᵥ H) a = 0
    rw [this]; simp [VV]
  · exact congrFun (D.inv H hH 1 (by omega)) a

/-- the row in terms of `e` (Lemma 1) -/
theorem NData.row_eq (D : NData h Γ st k l m c) {φ : ℝ} {H : B → ℝ} (hH : ∀ i, H (st i) = H i) (hc : Real.cos ((h : ℝ) / 2 * φ) ≠ 0) (i : B) :
    Rw ((h : ℝ) / 2) φ (hh Γ H (l i)) (k i) = QQ ((h : ℝ) / 2) (h - 1) (fun r => hh Γ (eo Γ φ H) (l i) (r + 1)) (k i - 1) φ := by
  have h4 := D.h4
  have := Rw_eq (hs := hh Γ H (l i)) (E := hh Γ (eo Γ φ H) (l i)) (φ := φ) (h := h) (by omega) (p := (h : ℝ) / 2) (by ring) (hh_zero _ _ _) (hh_rec Γ φ H (l i)) (D.hh_top hH _).1 (D.hh_top hH _).2 hc (k i - 1)
  rwa [Nat.sub_add_cancel (D.k1 i)] at this

/-- positivity of `(2 cos φ - Γ)⁻¹` -/
theorem NData.pos_of (D : NData h Γ st k l m c) {φ : ℝ} (hφ : c < 2 * Real.cos φ) {H : B → ℝ} (h0 : ∀ i, 0 ≤ eo Γ φ H i) : ∀ i, 0 ≤ H i := by
  obtain ⟨v, vp, ve⟩ := D.eig
  intro i
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ (fun j => H j / v j) ⟨i, Finset.mem_univ i⟩
  have hq : ∀ j, H a / v a * v j ≤ H j := fun j => by
    have := ha j (Finset.mem_univ j)
    rwa [le_div_iff₀ (vp j)] at this
  by_contra hi
  have q0 : H a / v a < 0 := lt_of_le_of_lt (ha i (Finset.mem_univ i)) (div_neg_of_neg_of_pos (not_le.1 hi) (vp i))
  have e1 : H a / v a * (c * v a) ≤ (Γ *ᵥ H) a := by
    have : c * v a = ∑ j, Γ a j * v j := (congrFun ve a).symm
    rw [this, Finset.mul_sum]
    show _ ≤ ∑ j, Γ a j * H j
    exact Finset.sum_le_sum fun j _ => by
      have := mul_le_mul_of_nonneg_left (hq j) (D.g0 a j); linarith
  have e2 := h0 a
  have e3 : H a / v a * v a = H a := div_mul_cancel₀ _ (vp a).ne'
  have e4 : H a < 0 := by rw [← e3]; exact mul_neg_of_neg_of_pos q0 (vp a)
  unfold eo at e2
  have e5 : H a / v a * (c * v a) = c * H a := by rw [← mul_assoc, mul_comm _ c, mul_assoc, e3]
  rw [e5] at e1
  nlinarith

/-- `H ↦ e` is injective -/
theorem NData.eo_inj (D : NData h Γ st k l m c) {φ : ℝ} (hφ : c < 2 * Real.cos φ) {H H' : B → ℝ} (he : eo Γ φ H = eo Γ φ H') : H = H' := by
  have key : ∀ H H' : B → ℝ, eo Γ φ H = eo Γ φ H' → ∀ i, 0 ≤ H i - H' i := fun H H' he => D.pos_of hφ (H := fun i => H i - H' i) fun i => by
    have e : (Γ *ᵥ fun i => H i - H' i) i = (Γ *ᵥ H) i - (Γ *ᵥ H') i := by
      have : (fun i => H i - H' i) = H - H' := rfl
      rw [this, mulVec_sub]; rfl
    have := congrFun he i
    unfold eo at this ⊢
    rw [e]; linarith
  ext i
  have h1 := key H H' he i
  have h2 := key H' H he.symm i
  linarith

theorem eo_eq (Γ : Matrix B B ℝ) (φ : ℝ) (H : B → ℝ) : eo Γ φ H = ((2 * Real.cos φ) • (1 : Matrix B B ℝ) - Γ) *ᵥ H := by
  ext i; simp [eo, sub_mulVec, smul_mulVec]

theorem NData.det_ne (D : NData h Γ st k l m c) {φ : ℝ} (hφ : c < 2 * Real.cos φ) : ((2 * Real.cos φ) • (1 : Matrix B B ℝ) - Γ).det ≠ 0 := by
  intro h0
  obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  refine v0 (D.eo_inj hφ (H' := 0) ?_)
  rw [eo_eq, eo_eq, hv, mulVec_zero]

/-- for `0 ≤ φ`, `h φ < π`: the angles of the rows -/
theorem ang_ok {h : ℕ} {φ : ℝ} (h0 : 0 ≤ φ) (h1 : (h : ℝ) * φ < Real.pi) {y : ℝ} (hy : |y| ≤ (h : ℝ) / 2) : 0 < Real.cos (y * φ) := by
  have : |y * φ| ≤ (h : ℝ) / 2 * φ := by rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_right hy h0
  obtain ⟨a, b⟩ := abs_le.1 this
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

/-- if `e ≥ 0`, only the first term of a row is positive -/
theorem NData.row_nonpos (D : NData h Γ st k l m c) {φ : ℝ} (hφ : c < 2 * Real.cos φ) (p0 : 0 < φ) (p1 : (h : ℝ) * φ < Real.pi) {G : B → ℝ} (hG : ∀ i, G (st i) = G i) (he : ∀ i, 0 ≤ eo Γ φ G i) {i : B}
    (hi : eo Γ φ G i = 0) : Rw ((h : ℝ) / 2) φ (hh Γ G (l i)) (k i) ≤ -(2 * Real.sin φ * (1 - Real.sin ((h : ℝ) / 2 * φ)) * G (l i)) := by
  have hP := Real.pi_pos
  have h4 := D.h4
  have h4' : (4 : ℝ) ≤ h := by exact_mod_cast h4
  have k1 := D.k1 i
  have k2 := D.k2 i
  have hc := ang_ok p0.le p1 (y := (h : ℝ) / 2) (by rw [abs_of_nonneg (by linarith)])
  rw [D.row_eq hG hc.ne']
  have e1 := Hl_eq (hs := hh Γ G (l i)) (E := hh Γ (eo Γ φ G) (l i)) (φ := φ) (h := h) (by omega) (p := (h : ℝ) / 2) (by ring) (hh_zero _ _ _) (hh_rec Γ φ G (l i)) (D.hh_top hG _).1 (D.hh_top hG _).2 hc.ne'
  unfold QQ
  beta_reduce
  rw [e1, hh_one, Nat.sub_add_cancel k1, D.hk, hi, mul_zero, mul_zero, zero_sub]
  have sp : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi p0.le (by nlinarith)
  have s1 : 0 ≤ ∑ r ∈ range (k i - 1), Real.sin (((h : ℝ) / 2 - (r + 1)) * φ) * hh Γ (eo Γ φ G) (l i) (r + 1) := sum_nonneg fun r hr => by
    have hr := mem_range.1 hr
    have a1 : (r : ℝ) + 1 ≤ (h : ℝ) / 2 := by
      have : ((2 * (r + 1) : ℕ) : ℝ) ≤ h := by exact_mod_cast (show 2 * (r + 1) ≤ h by omega)
      push_cast at this; linarith
    have a2 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by linarith) p0.le) (by nlinarith)) (hh_nonneg (D.nn _ (by omega)) he _)
  have := mul_nonneg sp s1
  linarith

/-- **Lemma 2: `e` is positive** -/
theorem NData.e_pos (D : NData h Γ st k l m c) {φ : ℝ} (hφ : c < 2 * Real.cos φ) (p0 : 0 < φ) (p1 : (h : ℝ) * φ < Real.pi) {H : B → ℝ} (hK : InK h Γ st k l φ H) : ∀ i, 0 < eo Γ φ H i := by
  classical
  have hP := Real.pi_pos
  have h4 := D.h4
  have h4' : (4 : ℝ) ≤ h := by exact_mod_cast h4
  obtain ⟨Hp, Hst, Hr⟩ := hK
  set A : Matrix B B ℝ := (2 * Real.cos φ) • (1 : Matrix B B ℝ) - Γ with hA
  have dA : IsUnit A.det := isUnit_iff_ne_zero.2 (D.det_ne hφ)
  have sol : ∀ w : B → ℝ, eo Γ φ (A⁻¹ *ᵥ w) = w := fun w => by rw [eo_eq, ← hA, mulVec_mulVec, Matrix.mul_nonsing_inv A dA, one_mulVec]
  set e := eo Γ φ H with he
  have est : ∀ i, e (st i) = e i := D.eo_st Hst
  have inv_st : ∀ w : B → ℝ, (∀ i, w (st i) = w i) → ∀ i, (A⁻¹ *ᵥ w) (st i) = (A⁻¹ *ᵥ w) i := fun w hw i => by
    have : (fun i => (A⁻¹ *ᵥ w) (st i)) = A⁻¹ *ᵥ w := D.eo_inj hφ (by
      rw [sol]
      ext j
      have e1 := congrFun (sol w) (st j)
      rw [hw j] at e1
      rw [← e1]
      unfold eo
      congr 1
      show ∑ a, Γ j a * (A⁻¹ *ᵥ w) (st a) = ∑ a, Γ (st j) a * (A⁻¹ *ᵥ w) a
      refine Finset.sum_nbij' st st (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _) (fun j _ => D.stst j) (fun j _ => D.stst j) fun a _ => ?_
      rw [D.gst])
    exact congrFun this i
  set P : B → ℝ := A⁻¹ *ᵥ fun i => max (e i) 0 with hP'
  set N : B → ℝ := A⁻¹ *ᵥ fun i => max (-e i) 0 with hN'
  have eP : eo Γ φ P = fun i => max (e i) 0 := sol _
  have eN : eo Γ φ N = fun i => max (-e i) 0 := sol _
  have sP : ∀ i, P (st i) = P i := inv_st _ fun i => by simp only [est]
  have sN : ∀ i, N (st i) = N i := inv_st _ fun i => by simp only [est]
  have P0 : ∀ i, 0 ≤ P i := D.pos_of hφ fun i => by rw [eP]; exact le_max_right _ _
  have N0 : ∀ i, 0 ≤ N i := D.pos_of hφ fun i => by rw [eN]; exact le_max_right _ _
  have HPN : H = fun i => P i - N i := D.eo_inj hφ (by
    ext i
    have e1 : (Γ *ᵥ fun i => P i - N i) i = (Γ *ᵥ P) i - (Γ *ᵥ N) i := by
      have : (fun i => P i - N i) = P - N := rfl
      rw [this, mulVec_sub]; rfl
    have e2 := congrFun eP i
    have e3 := congrFun eN i
    have e4 : e i = max (e i) 0 - max (-e i) 0 := by
      rcases le_total 0 (e i) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    show e i = _
    rw [e4]; beta_reduce at e2 e3; rw [← e2, ← e3]; unfold eo; rw [e1]; ring)
  have S1 : 0 < 1 - Real.sin ((h : ℝ) / 2 * φ) := by
    have hc := ang_ok p0.le p1 (y := (h : ℝ) / 2) (by rw [abs_of_nonneg (by linarith)])
    have := Real.sin_sq_add_cos_sq ((h : ℝ) / 2 * φ)
    nlinarith [Real.sin_le_one ((h : ℝ) / 2 * φ), sq_nonneg (Real.cos ((h : ℝ) / 2 * φ))]
  have sp : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi p0 (by nlinarith)
  -- the rows of the negative part are `≤ 0`
  have rN : ∀ i, Rw ((h : ℝ) / 2) φ (hh Γ N (l i)) (k i) ≤ 0 := fun i => by
    rcases le_total 0 (e i) with hle | hle
    · have := D.row_nonpos hφ p0 p1 sN (fun i => by rw [eN]; exact le_max_right _ _) (i := i) (by rw [eN]; exact max_eq_right (by linarith))
      have := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two sp.le) S1.le) (N0 (l i))
      linarith
    · have h1 := D.row_nonpos hφ p0 p1 sP (fun i => by rw [eP]; exact le_max_right _ _) (i := i) (by rw [eP]; exact max_eq_right hle)
      have h2 := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two sp.le) S1.le) (P0 (l i))
      have h3 := Hr i
      have h4 : Rw ((h : ℝ) / 2) φ (hh Γ H (l i)) (k i) = Rw ((h : ℝ) / 2) φ (hh Γ P (l i)) (k i) - Rw ((h : ℝ) / 2) φ (hh Γ N (l i)) (k i) := by
        rw [HPN]; unfold Rw; simp only [hh_sub]; ring
      rw [h4] at h3; linarith
  -- so the negative part is `0`
  have Nz : ∀ i, N i = 0 := by
    intro i
    obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (fun j => N j / H j) ⟨i, Finset.mem_univ i⟩
    set q := N a / H a with hq
    have hq1 : ∀ j, N j ≤ q * H j := fun j => by have := ha j (Finset.mem_univ j); rwa [div_le_iff₀ (Hp j)] at this
    have q0 : 0 ≤ q := div_nonneg (N0 a) (Hp a).le
    have e3 : q * H a = N a := div_mul_cancel₀ _ (Hp a).ne'
    have k1 := D.k1 a
    have k2 := D.k2 a
    have k2' : (k a : ℝ) ≤ (h : ℝ) / 2 := by
      have : ((2 * k a : ℕ) : ℝ) ≤ h := by exact_mod_cast k2
      push_cast at this; linarith
    have k1' : (1 : ℝ) ≤ k a := by exact_mod_cast k1
    have c1 := ang_ok p0.le p1 (y := (h : ℝ) / 2 - k a + 1) (by rw [abs_le]; constructor <;> linarith)
    have c2 := ang_ok p0.le p1 (y := (h : ℝ) / 2 - k a - 1) (by rw [abs_le]; constructor <;> linarith)
    have m1 := mul_le_mul_of_nonneg_left (hh_mono (D.nn (k a + 1) (by omega)) hq1 (l a)) c1.le
    have m2 := mul_le_mul_of_nonneg_left (hh_mono (D.nn (k a - 1) (by omega)) hq1 (l a)) c2.le
    have m3 := mul_le_mul_of_nonneg_left (hh_mono (D.nn 1 (by omega)) hq1 (l a)) (mul_nonneg zero_le_two sp.le)
    simp only [hh_smul] at m1 m2 m3
    have r1 := rN a
    have r2 := Hr a
    unfold Rw at r1 r2
    rw [D.hk] at r1 r2
    have qz : q = 0 := by
      by_contra hne
      have qp : 0 < q := lt_of_le_of_ne q0 (Ne.symm hne)
      have := mul_pos qp r2
      rw [← e3] at r1
      nlinarith
    have := hq1 i
    rw [qz, zero_mul] at this
    exact le_antisymm this (N0 i)
  have eNz : ∀ i, max (-e i) 0 = 0 := fun i => by
    have h1 := congrFun eN i
    beta_reduce at h1
    rw [← h1]
    have : N = 0 := funext Nz
    rw [this]; simp [eo]
  have e0 : ∀ i, 0 ≤ e i := fun i => by have := le_max_left (-e i) 0; rw [eNz i] at this; linarith
  intro i
  refine lt_of_le_of_ne (e0 i) fun h0 => ?_
  have h1 := D.row_nonpos hφ p0 p1 Hst e0 (i := i) h0.symm
  have h2 := Hr i
  have := mul_pos (mul_pos (mul_pos two_pos sp) S1) (Hp (l i))
  linarith

/-- they are continuous in `x`. -/
theorem NData.path (D : NData h Γ st k l m c) {b : ℝ} (hb : c < 2 * Real.cos b) (b0 : 0 < b) (b1 : (h : ℝ) * b < Real.pi) (star : ((h : ℝ) / 2 - 2) * Real.sin b ≤ Real.cos b * Real.cos (((h : ℝ) / 2 - 2) * b))
    {H : B → ℝ} (hK : InK h Γ st k l b H) : ∃ Hf : ℝ → B → ℝ, Hf b = H ∧ (∀ i, ContinuousOn (fun x => Hf x i) (Set.Icc 0 b)) ∧ ∀ x ∈ Set.Icc 0 b, InK h Γ st k l x (Hf x) := by
  classical
  have hP := Real.pi_pos
  have h4 := D.h4
  have h4' : (4 : ℝ) ≤ h := by exact_mod_cast h4
  have ep := D.e_pos hb b0 b1 hK
  obtain ⟨Hp, Hst, Hr⟩ := hK
  set e := eo Γ b H with he
  have est : ∀ i, e (st i) = e i := D.eo_st Hst
  set A : ℝ → Matrix B B ℝ := fun x => (2 * Real.cos x) • (1 : Matrix B B ℝ) - Γ with hA
  have hx : ∀ x ∈ Set.Icc 0 b, c < 2 * Real.cos x := fun x hx => by
    have := Real.cos_le_cos_of_nonneg_of_le_pi hx.1 (by nlinarith) hx.2
    linarith
  have hx1 : ∀ x ∈ Set.Icc 0 b, (h : ℝ) * x < Real.pi := fun x hx => by have := mul_le_mul_of_nonneg_left hx.2 (show (0 : ℝ) ≤ h by linarith); linarith
  have dA : ∀ x ∈ Set.Icc 0 b, IsUnit (A x).det := fun x h => isUnit_iff_ne_zero.2 (D.det_ne (hx x h))
  set Hf : ℝ → B → ℝ := fun x => (A x)⁻¹ *ᵥ e with hHf
  have sol : ∀ x ∈ Set.Icc 0 b, eo Γ x (Hf x) = e := fun x h => by rw [eo_eq, mulVec_mulVec, Matrix.mul_nonsing_inv _ (dA x h), one_mulVec]
  have bm : b ∈ Set.Icc 0 b := ⟨b0.le, le_rfl⟩
  have Hb : Hf b = H := D.eo_inj hb (sol b bm)
  have hst : ∀ x ∈ Set.Icc 0 b, ∀ i, Hf x (st i) = Hf x i := fun x h i => by
    have : (fun i => Hf x (st i)) = Hf x := D.eo_inj (hx x h) (by
      rw [sol x h]
      ext j
      have e1 := congrFun (sol x h) (st j)
      rw [est j] at e1
      rw [← e1]
      unfold eo
      congr 1
      show ∑ a, Γ j a * Hf x (st a) = ∑ a, Γ (st j) a * Hf x a
      refine Finset.sum_nbij' st st (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _) (fun j _ => D.stst j) (fun j _ => D.stst j) fun a _ => ?_
      rw [D.gst])
    exact congrFun this i
  have pos : ∀ x ∈ Set.Icc 0 b, ∀ i, 0 < Hf x i := fun x h i => by
    have h0 := D.pos_of (hx x h) (H := Hf x) fun i => by rw [sol x h]; exact (ep i).le
    have h1 := congrFun (sol x h) i
    unfold eo at h1
    have h2 : 0 ≤ (Γ *ᵥ Hf x) i := Finset.sum_nonneg fun j _ => mul_nonneg (D.g0 i j) (h0 j)
    have h3 := ep i
    refine lt_of_le_of_ne (h0 i) fun h5 => ?_
    rw [← h5] at h1; linarith
  have cont : ∀ i, ContinuousOn (fun x => Hf x i) (Set.Icc 0 b) := fun i => by
    have cA : Continuous A := by
      refine continuous_matrix fun a a' => ?_
      simp only [hA, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      fun_prop
    have c1 : ∀ x ∈ Set.Icc 0 b, Hf x i = (A x).det⁻¹ * ((A x).adjugate *ᵥ e) i := fun x _ => by
      simp only [hHf]
      rw [Matrix.inv_def, smul_mulVec, Pi.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    refine ContinuousOn.congr ?_ c1
    refine ContinuousOn.mul (ContinuousOn.inv₀ cA.matrix_det.continuousOn fun x h => (dA x h).ne_zero) ?_
    have : Continuous fun x => ((A x).adjugate *ᵥ e) i := (continuous_apply i).comp (cA.matrix_adjugate.matrix_mulVec continuous_const)
    exact this.continuousOn
  -- the functions `Q`
  have E0 : ∀ a r, r + 1 ≤ h → 0 ≤ hh Γ e a (r + 1) := fun a r hr => hh_nonneg (D.nn _ hr) (fun i => (ep i).le) a
  have Q : ∀ x ∈ Set.Icc 0 b, ∀ i, Rw ((h : ℝ) / 2) x (hh Γ (Hf x) (l i)) (k i) = QQ ((h : ℝ) / 2) (h - 1) (fun r => hh Γ e (l i) (r + 1)) (k i - 1) x := fun x h i => by
    have := D.row_eq (hst x h) (ang_ok h.1 (hx1 x h) (y := (_ : ℝ) / 2) (by rw [abs_of_nonneg (by linarith)])).ne' i
    rwa [sol x h] at this
  have Qb : ∀ i, 0 < QQ ((h : ℝ) / 2) (h - 1) (fun r => hh Γ e (l i) (r + 1)) (k i - 1) b := fun i => by rw [← Q b bm i, Hb]; exact Hr i
  obtain ⟨n, hn⟩ : ∃ n, h = n + 4 := ⟨h - 4, by omega⟩
  have hn' : (h : ℝ) = n + 4 := by rw [hn]; push_cast; ring
  have pb : (h : ℝ) / 2 * b < Real.pi / 2 := by linarith
  have mir : ∀ a r, r + 1 ≤ h - 1 → hh Γ e a (h - (r + 1)) = hh Γ e a (r + 1) := fun a r hr => congrFun (D.inv e est (r + 1) (by omega)) a
  -- chains
  have ch : ∀ j, ∀ i, k i = j + 1 → 2 * k i < h → PP ((h : ℝ) / 2) (h - 1) (fun r => hh Γ e (l i) (r + 1)) b j := by
    intro j
    induction j with
    | zero =>
      intro i hi hlt
      have := Qb i
      rw [hi] at this
      have e1 : (h : ℝ) / 2 = (n : ℝ) / 2 + 2 := by rw [hn']; ring
      have e2 : h - 1 = n + 3 := by omega
      have h5 := mir (l i) 0 (by omega)
      rw [show h - (0 + 1) = n + 2 + 1 by omega] at h5
      rw [e1, e2] at this ⊢
      rw [e1] at pb star
      rw [show (n : ℝ) / 2 + 2 - 2 = (n : ℝ) / 2 by ring] at star
      exact kind_a (F := fun r => hh Γ e (l i) (r + 1)) h5 (fun r hr => E0 _ r (by omega)) rfl pb b0.le star this
    | succ j ih =>
      intro i hi hlt
      obtain ⟨i', h1, h2⟩ := D.chain i (by omega) hlt
      have h3 := ih i' (by omega) (by omega)
      rw [h1] at h3
      have h5 := Qb i
      rw [hi, Nat.add_sub_cancel] at h5
      refine kind_c b0.le ?_ pb (E0 _ j (by omega)) h3 h5
      have : ((2 * (j + 2) : ℕ) : ℝ) ≤ h := by exact_mod_cast (show 2 * (j + 2) ≤ h by omega)
      push_cast at this; linarith
  refine ⟨Hf, Hb, cont, fun x hxm => ⟨pos x hxm, hst x hxm, fun i => ?_⟩⟩
  rw [Q x hxm i]
  have k1 := D.k1 i
  have k2 := D.k2 i
  rcases Nat.lt_or_ge (2 * k i) h with hlt | hge
  · exact (ch (k i - 1) i (by omega) hlt).1 x hxm
  · obtain ⟨j, hj⟩ : ∃ j, k i = j + 1 := ⟨k i - 1, by omega⟩
    have hh2 : h = 2 * (j + 1) := by omega
    have := Qb i
    rw [hj, Nat.add_sub_cancel] at this ⊢
    have e1 : (h : ℝ) / 2 = (j : ℝ) + 1 := by rw [hh2]; push_cast; ring
    have e2 : h - 1 = 2 * j + 1 := by omega
    rw [e1, e2] at this ⊢
    rw [e1] at pb star
    rw [show (j : ℝ) + 1 - 2 = (j : ℝ) - 1 by ring] at star
    refine kind_b (F := fun r => hh Γ e (l i) (r + 1)) (by omega) (fun r hr => ?_) (fun r hr => E0 _ r (by omega)) b0.le pb star this x hxm
    have := mir (l i) r (by omega)
    rwa [show h - (r + 1) = 2 * j - r + 1 by omega] at this

end Mat

end FANSTART

/-! ## Part 3. The data of the nodes for each W -/

/-! The data of the nodes for every finite irreducible Coxeter group with `h ≤ 6` and rank `≥ 3`, and the link with the matrix `N(W)`. -/

namespace FANSTART

section Data
open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix
open FANTIGHT (Ug)
open FANRAD (Gm Dq Dg)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

theorem VV_Ug (n : ℕ) : VV (FANPERRON.Gam M) (n + 1) = Ug M n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [FANTIGHT.Ug_zero]; rfl
  | one => rw [FANTIGHT.Ug_one]; show FANPERRON.Gam M * VV _ 1 - VV _ 0 = _; simp [VV]
  | more n h1 h2 => rw [FANTIGHT.Ug_rec, ← h1, ← h2]; rfl

theorem Gm_Gam (i j : B) : Gm M i j = FANPERRON.Gam M i j := by rw [← FANRAD.Gm_form, FANTIGHT.Gam_app]

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

include hω in
theorem early {T : ℕ} (q : ℕ) {l : B} (hl : bit χ l = T % 2) (j : B) : ⟪rt cs χ (T + (q + 1), j), lv cs χ ω (T, l)⟫ = VV (FANPERRON.Gam M) (q + 2) l j - VV (FANPERRON.Gam M) (q + 1) l j := by
  rw [FANO3.ent_early hω (Nat.succ_pos q) hl j, VV_Ug, VV_Ug]; rfl

include hω in
theorem late {t : ℕ} (ht : 1 ≤ t) (q : ℕ) {l : B} (hl : bit χ l = (t + q + 1) % 2) (j : B) : ⟪rt cs χ (t, j), lv cs χ ω (t + q + 1, l)⟫ = VV (FANPERRON.Gam M) (q + 1) l j - VV (FANPERRON.Gam M) q l j := by
  rw [FANO3.ent_late hω ht hl j, VV_Ug]
  cases q with
  | zero => simp [VV]
  | succ q => rw [VV_Ug, if_neg (Nat.succ_ne_zero q)]; rfl

/-- `(k, l, m)`, `k = q + 1`, are data of the node `i`: the row `l` of `U_q(Γ)` is `m` at `i` and `0` elsewhere, and the two places of the carrier are compatible -/
def Vd (M : CoxeterMatrix B) (h : ℕ) (i : B) (q : ℕ) (l : B) (m : ℝ) : Prop :=
  2 * (q + 1) ≤ h ∧ 0 < m ∧ (∀ j, VV (FANPERRON.Gam M) (q + 1) l j = if j = i then m else 0) ∧ (2 * (q + 1) < h → Ug M (2 * (q + 1)) l l = 0)

theorem Vd.rec {h : ℕ} {i l : B} {q : ℕ} {m : ℝ} (V : Vd M h i q l m) (j : B) : VV (FANPERRON.Gam M) (q + 2) l j + VV (FANPERRON.Gam M) q l j = m * FANPERRON.Gam M i j := by
  have e : VV (FANPERRON.Gam M) (q + 2) = VV (FANPERRON.Gam M) (q + 1) * FANPERRON.Gam M - VV (FANPERRON.Gam M) q := by rw [VV_comm]; rfl
  rw [e, Matrix.sub_apply, sub_add_cancel, Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [V.2.2.1, if_pos rfl]
  · intro a _ ha; rw [V.2.2.1, if_neg ha, zero_mul]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- the coefficients of the carrier `{x, x'}` -/
noncomputable def bb (m : ℝ) (x x' z : ℕ × B) : ℝ := (1 / m) * ((if z = x then 1 else 0) + (if z = x' then 1 else 0))

theorem bb_sum (m : ℝ) (x x' : ℕ × B) {V : Type*} [AddCommGroup V] [Module ℝ V] (f : ℕ × B → V) : ∑ z ∈ ({x, x'} : Finset (ℕ × B)), bb m x x' z • f z = (1 / m) • (f x + f x') := by
  rw [← FANRAD.two_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun z _ => by unfold bb; rw [mul_smul]

variable {st : B → B} (hs1 : ∀ j, (bit χ j + bit χ (st j) + χ.order) % 2 = 0)
  (hs2 : ∀ j q, bit χ j = (q + χ.order) % 2 → lv cs χ ω (q + χ.order, j) = -lv cs χ ω (q, st j))

include hω in
theorem Vd.col {i l : B} {q : ℕ} {m : ℝ} (V : Vd M χ.order i q l m) {s : ℕ} (hi : bit χ i = s % 2) : bit χ l = (s + q) % 2 := by
  have h1 := V.2.2.1 i
  rw [if_pos rfl, VV_Ug, FANTIGHT.Ug_place (cs := cs) (χ := χ) hω q s i l hi] at h1
  by_contra h
  rw [if_neg h] at h1
  exact absurd h1 V.2.1.ne

include hω hM hs1 hs2 in
/-- the carrier of a node with given data -/
theorem Vd.car {i l : B} {q : ℕ} {m : ℝ} (V : Vd M χ.order i q l m) {s : ℕ} (hi : bit χ i = s % 2) (hs' : χ.order ≤ s + 1) :
    CarrierAt cs χ ω (s + 1) i {(s - q, l), (s + 1 + (q + 1) - χ.order, st l)} (bb m (s - q, l) (s + 1 + (q + 1) - χ.order, st l)) := by
  have hb := V.col hω hi
  obtain ⟨h2, mp, row, cp⟩ := V
  have hst := hs1 l
  have hle := bit_le χ l
  have hle' := bit_le χ (st l)
  have ho := ord_two cs χ hω hM
  have rx : rt cs χ (s + 1 + (q + 1) - χ.order, st l) = -rt cs χ (s + 1 + (q + 1), l) := by
    have := rt_star cs χ hω hs1 hs2 l (s + 1 + (q + 1) - χ.order) (by omega)
    rw [show s + 1 + (q + 1) - χ.order + χ.order = s + 1 + (q + 1) by omega] at this
    rw [this, neg_neg]
  have lx : lv cs χ ω (s + 1 + (q + 1) - χ.order, st l) = -lv cs χ ω (s + 1 + (q + 1), l) := by
    have := hs2 l (s + 1 + (q + 1) - χ.order) (by omega)
    rw [show s + 1 + (q + 1) - χ.order + χ.order = s + 1 + (q + 1) by omega] at this
    rw [this, neg_neg]
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx y hy hne hle => ?_, fun x hx => ?_, ?_⟩
  · rcases Finset.mem_insert.1 hx with rfl | hx
    · constructor <;> dsimp only <;> omega
    · rw [Finset.mem_singleton.1 hx]; constructor <;> dsimp only <;> omega
  · rcases Finset.mem_insert.1 hx with rfl | hx
    · dsimp only; omega
    · rw [Finset.mem_singleton.1 hx]; dsimp only; omega
  · have same : 2 * (q + 1) = χ.order → s + 1 + (q + 1) - χ.order = s - q := fun h => by omega
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rcases Finset.mem_insert.1 hy with rfl | hy
      · exact absurd rfl hne
      · rw [Finset.mem_singleton.1 hy] at hne hle ⊢
        have e : 2 * (q + 1) = χ.order := by dsimp only at hle; omega
        rw [same e] at hne ⊢
        rw [pr_same cs χ hω, if_neg fun h => hne (by rw [← h])]
    · rw [Finset.mem_singleton.1 hx] at hne hle ⊢
      rcases Finset.mem_insert.1 hy with rfl | hy
      · rcases Nat.lt_or_ge (2 * (q + 1)) χ.order with h3 | h3
        · have h4 := cp h3
          rw [FANTIGHT.Ug_place (cs := cs) (χ := χ) hω (2 * (q + 1)) (s - q) l l (by omega), if_pos (by omega), show s - q + 2 * (q + 1) = s + 1 + (q + 1) by omega] at h4
          rw [rx, map_neg, LinearMap.neg_apply, h4, neg_zero]
        · rw [same (by omega)] at hne ⊢
          rw [pr_same cs χ hω, if_neg fun h => hne (by rw [h])]
      · exact absurd (Finset.mem_singleton.1 hy).symm hne
  · have : 0 < (if x = (s - q, l) then (1 : ℝ) else 0) + (if x = (s + 1 + (q + 1) - χ.order, st l) then 1 else 0) := by
      rcases Finset.mem_insert.1 hx with h | hx
      · rw [if_pos h]; split_ifs <;> norm_num
      · rw [if_pos (Finset.mem_singleton.1 hx)]; split_ifs <;> norm_num
    exact mul_pos (one_div_pos.2 mp) this
  · rw [bb_sum, lx, Nat.add_sub_cancel, show s + 1 + 1 = s + 2 by rfl]
    have f1 := frame (cs := cs) (χ := χ) hω (s + 1) (lv cs χ ω (s - q, l))
    have f2 := frame (cs := cs) (χ := χ) hω (s + 1) (lv cs χ ω (s + 1 + (q + 1), l))
    have g1 : ∀ j, ⟪rt cs χ (s + 1, j), lv cs χ ω (s - q, l)⟫ = VV (FANPERRON.Gam M) (q + 2) l j - VV (FANPERRON.Gam M) (q + 1) l j := fun j => by
      have := early (cs := cs) (χ := χ) hω (T := s - q) q (l := l) (by omega) j
      rwa [show s - q + (q + 1) = s + 1 by omega] at this
    have g2 : ∀ j, ⟪rt cs χ (s + 1, j), lv cs χ ω (s + 1 + (q + 1), l)⟫ = VV (FANPERRON.Gam M) (q + 1) l j - VV (FANPERRON.Gam M) q l j := fun j =>
      late (cs := cs) (χ := χ) hω (t := s + 1) (by omega) q (l := l) (by omega) j
    have V' : Vd M χ.order i q l m := ⟨h2, mp, row, cp⟩
    have sk : lv cs χ ω (s + 1, i) = lv cs χ ω (s + 2, i) := (FANRAD.lv_skip (q := s + 1) hω (by omega)).symm
    have w := FANTIGHT.lv_sum hω hi
    have e : lv cs χ ω (s - q, l) + -lv cs χ ω (s + 1 + (q + 1), l) = m • (lv cs χ ω (s, i) - lv cs χ ω (s + 2, i)) := by
      have e1 : m • (lv cs χ ω (s, i) - lv cs χ ω (s + 2, i)) = ∑ j, (m * FANPERRON.Gam M i j - 2 * (if j = i then m else 0)) • lv cs χ ω (s + 1, j) := by
        have : lv cs χ ω (s, i) - lv cs χ ω (s + 2, i) = (lv cs χ ω (s, i) + lv cs χ ω (s + 2, i)) - (2 : ℝ) • lv cs χ ω (s + 1, i) := by rw [sk, two_smul]; abel
        rw [this, w, smul_sub, Finset.smul_sum]
        simp only [sub_smul, Finset.sum_sub_distrib, mul_ite, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_smul]
        rw [smul_comm]
      rw [e1, f1, f2, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← sub_smul, g1, g2, ← V'.rec j, ← row j]
      congr 1; ring
    rw [e, smul_smul, one_div_mul_cancel mp.ne', one_smul]

include hω hM hs1 hs2 in
/-- **the row of `N(W)` in terms of the data** (formula (1.3) at the angle `θ`) -/
theorem Vd.link {i l : B} {q : ℕ} {m : ℝ} (V : Vd M χ.order i q l m) {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N) {H : B → ℝ} (hH : ∀ j, H (st j) = H j) :
    m * Real.cos (((χ.order : ℝ) / 2 - ((q + 1 : ℕ) : ℝ)) * ang χ) * (2 * H i - (N *ᵥ H) i) = Rw ((χ.order : ℝ) / 2) (ang χ) (hh (FANPERRON.Gam M) H l) (q + 1) := by
  classical
  obtain ⟨s, X, b, hi, hs, hs', C, hX⟩ := FANRAD.N_data hM hN i
  have hb := V.col hω hi
  have C0 := V.car hω hM hs1 hs2 hi hs'
  obtain ⟨rfl, e0⟩ := carrier_unique hω hM hi hs C C0
  have V' := V
  obtain ⟨h2, mp, row, -⟩ := V
  have ho := ord_two cs χ hω hM
  have hL := ang_mul χ
  have hst := hs1 l
  have hle := bit_le χ l
  have hP := Real.pi_pos
  have ha := ang_pos χ
  have h2' : 2 * ((q : ℝ) + 1) ≤ χ.order := by exact_mod_cast h2
  set θ := ang χ with hθ
  set x : ℕ × B := (s - q, l) with hx
  set x' : ℕ × B := (s + 1 + (q + 1) - χ.order, st l) with hx'
  set σ : ℝ := (χ.order : ℝ) / 2 - ((q + 1 : ℕ) : ℝ) with hσ
  have σ0 : 0 ≤ σ := by rw [hσ]; push_cast; linarith
  have c0 : 0 < Real.cos (σ * θ) := Real.cos_pos_of_mem_Ioo ⟨by have := mul_nonneg σ0 ha.le; linarith, by rw [hσ]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) q]⟩
  have t1 : ta χ (s + 1) x = Real.pi / 2 - σ * θ := by
    show ((((s + 1 : ℕ) : ℝ)) + 1 - ((s - q : ℕ) : ℝ)) * θ = _
    rw [Nat.cast_sub (by omega), hσ, ← hL]; push_cast; ring
  have t2 : ta χ (s + 1) x' = Real.pi / 2 + σ * θ := by
    show ((((s + 1 : ℕ) : ℝ)) + 1 - ((s + 1 + (q + 1) - χ.order : ℕ) : ℝ)) * θ = _
    rw [Nat.cast_sub (by omega), hσ, ← hL]; push_cast; ring
  have c1 : Real.cot (ta χ (s + 1) x) = Real.sin (σ * θ) / Real.cos (σ * θ) := by rw [t1, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  have c2 : Real.cot (ta χ (s + 1) x') = -(Real.sin (σ * θ) / Real.cos (σ * θ)) := by
    rw [t2, Real.cot_eq_cos_div_sin, add_comm, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_div]
  have s1 : Real.sin (ta χ (s + 1) x) = Real.cos (σ * θ) := by rw [t1, Real.sin_pi_div_two_sub]
  have s2 : Real.sin (ta χ (s + 1) x') = Real.cos (σ * θ) := by rw [t2, add_comm, Real.sin_add_pi_div_two]
  have sumR : ∀ f : ℕ × B → ℝ, ∑ z ∈ ({x, x'} : Finset (ℕ × B)), b z * f z = (1 / m) * (f x + f x') := fun f => by
    rw [← smul_eq_mul, ← bb_sum m x x' f]
    exact Finset.sum_congr rfl fun z hz => by rw [e0 z hz]; rfl
  have g1 : ∀ j, ⟪rt cs χ (s + 1, j), lv cs χ ω x⟫ = VV (FANPERRON.Gam M) (q + 2) l j - VV (FANPERRON.Gam M) (q + 1) l j := fun j => by
    have := early (cs := cs) (χ := χ) hω (T := s - q) q (l := l) (by omega) j
    rwa [show s - q + (q + 1) = s + 1 by omega] at this
  have g2 : ∀ j, ⟪rt cs χ (s + 1, j), lv cs χ ω x'⟫ = -(VV (FANPERRON.Gam M) (q + 1) l j - VV (FANPERRON.Gam M) q l j) := fun j => by
    have h3 := late (cs := cs) (χ := χ) hω (t := s + 1) (by omega) q (l := l) (by omega) j
    have h4 := hs2 l (s + 1 + (q + 1) - χ.order) (by omega)
    rw [show s + 1 + (q + 1) - χ.order + χ.order = s + 1 + q + 1 by omega] at h4
    rw [← h3, h4, map_neg, neg_neg]
  have pcv : ∀ j, pc χ ω s {x, x'} b i j = Real.cos θ * FANPERRON.Gam M i j - Real.sin θ * (Real.sin (σ * θ) / Real.cos (σ * θ)) / m * (VV (FANPERRON.Gam M) (q + 2) l j - VV (FANPERRON.Gam M) q l j) := fun j => by
    unfold pc wv
    rw [map_sub, map_smul, map_smul, up_eq hω hi, map_sum, smul_eq_mul, smul_eq_mul, FANTIGHT.Gam_app]
    have : ∑ z ∈ ({x, x'} : Finset (ℕ × B)), ⟪rt cs χ (s + 1, j), (b z * Real.cot (ta χ (s + 1) z)) • lv cs χ ω z⟫ = ∑ z ∈ ({x, x'} : Finset (ℕ × B)), b z * (Real.cot (ta χ (s + 1) z) * ⟪rt cs χ (s + 1, j), lv cs χ ω z⟫) :=
      Finset.sum_congr rfl fun z _ => by rw [map_smul, smul_eq_mul, mul_assoc]
    rw [this, sumR, c1, c2, g1, g2]
    congr 1; ring
  have e1 : (N *ᵥ H) i = Real.cos θ * (FANPERRON.Gam M *ᵥ H) i - Real.sin θ * (Real.sin (σ * θ) / Real.cos (σ * θ)) / m * (hh (FANPERRON.Gam M) H l (q + 2) - hh (FANPERRON.Gam M) H l q) + 2 * Real.sin θ / (m * Real.cos (σ * θ)) * H l := by
    have h5 : (N *ᵥ H) i = ∑ j, ent cs χ ω (s + 1) {x, x'} b i j * H j := Finset.sum_congr rfl fun j _ => by rw [← hX j]
    rw [h5, FANRAD.row_sum hω hM C hi hs hs' H]
    congr 1
    · have : ∀ j, pc χ ω s {x, x'} b i j * H j = Real.cos θ * (FANPERRON.Gam M i j * H j) - Real.sin θ * (Real.sin (σ * θ) / Real.cos (σ * θ)) / m * (VV (FANPERRON.Gam M) (q + 2) l j * H j - VV (FANPERRON.Gam M) q l j * H j) := fun j => by rw [pcv]; ring
      rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib]; rfl
    · have : ∀ z, Real.sin (ang χ) * b z / Real.sin (ta χ (s + 1) z) * H z.2 = b z * (Real.sin θ / Real.sin (ta χ (s + 1) z) * H z.2) := fun z => by ring
      rw [Finset.sum_congr rfl fun z _ => this z, sumR, s1, s2]
      show 1 / m * (Real.sin θ / Real.cos (σ * θ) * H l + Real.sin θ / Real.cos (σ * θ) * H (st l)) = _
      rw [hH]; field_simp; ring
  have e2 : m * (FANPERRON.Gam M *ᵥ H) i = hh (FANPERRON.Gam M) H l (q + 2) + hh (FANPERRON.Gam M) H l q := by
    show m * ∑ j, FANPERRON.Gam M i j * H j = ∑ j, VV _ (q + 2) l j * H j + ∑ j, VV _ q l j * H j
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, ← V'.rec j]; ring
  have e3 : hh (FANPERRON.Gam M) H l (q + 1) = m * H i := by
    show ∑ j, VV _ (q + 1) l j * H j = _
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [row, if_neg hj, zero_mul]) (fun hi => absurd (Finset.mem_univ i) hi), row, if_pos rfl]
  unfold Rw
  rw [e1, e3, hh_one, ← hσ, add_mul, sub_mul σ, one_mul, Real.cos_add, Real.cos_sub, Nat.add_sub_cancel, show q + 1 + 1 = q + 2 by rfl]
  have mn := mp.ne'
  have cn := c0.ne'
  field_simp
  linear_combination (-(Real.cos θ * Real.cos (σ * θ))) * e2

include hω hM in
/-- **each node has data** -/
theorem vd_ex (i : B) : ∃ q l m, Vd M χ.order i q l m := by
  classical
  obtain ⟨st, hs1, hs2⟩ := star_ex cs χ hω hM
  obtain ⟨s, hi, hs, hs'⟩ := first cs χ hM i
  obtain ⟨X, b, C⟩ := carrier_ex hω hM hi hs hs'
  obtain ⟨m1, -, -, l1, r1⟩ := C.mirror hω hM hs1 hs2 hi hs hs'
  have hT := C.times hω hM hi hs hs'
  have nn : ∀ j, bit χ j = s % 2 → ∀ x ∈ X, 0 ≤ ⟪rt cs χ (s, j), lv cs χ ω x⟫ := fun j hj x hx => by
    have h1 := hT x hx
    have h2 := C.plc x hx
    rcases Nat.lt_or_ge x.1 s with h | h
    · exact sgn cs χ hω hM (x := (s, j)) hj h2 h (by omega)
    · have : x = (s, x.2) := Prod.ext (by omega) rfl
      rw [this, pr_same cs χ hω]; split_ifs <;> norm_num
  have sm : ∀ j, bit χ j = s % 2 → ∑ x ∈ X, b x * ⟪rt cs χ (s, j), lv cs χ ω x⟫ = if j = i then 2 else 0 := fun j hj => by
    have h1 := congrArg (fun v => ⟪rt cs χ (s, j), v⟫) C.eq
    simp only [map_sum, map_smul, smul_eq_mul, Nat.add_sub_cancel, map_sub] at h1
    rw [← h1, pr_same cs χ hω]
    have h2 := antisym cs χ hω hi hj
    rw [pr_same cs χ hω] at h2
    rw [show s + 1 + 1 = s + 2 by rfl, ← neg_eq_iff_eq_neg.2 h2]
    by_cases h : j = i
    · rw [if_pos h, if_pos h.symm, if_pos h]; norm_num
    · rw [if_neg h, if_neg (Ne.symm h), if_neg h]; norm_num
  obtain ⟨x, hx, hxp⟩ : ∃ x ∈ X, 0 < ⟪rt cs χ (s, i), lv cs χ ω x⟫ := by
    by_contra hn
    push Not at hn
    have h1 := sm i hi
    rw [if_pos rfl] at h1
    have h2 : ∑ x ∈ X, b x * ⟪rt cs χ (s, i), lv cs χ ω x⟫ ≤ 0 := Finset.sum_nonpos fun x hx => mul_nonpos_of_nonneg_of_nonpos (C.pos x hx).le (hn x hx)
    linarith
  have hx' : 0 < ⟪rt cs χ (s, i), lv cs χ ω (mir χ st s x)⟫ := by
    have h1 := F16.Glue.geometricForm_geometricRepresentation cs (mr cs χ s) (rt cs χ (s, i)) (lv cs χ ω x)
    have h2 := mr_rt cs χ hω s hi
    rw [rt_flip cs χ hω s hi, map_neg, neg_neg] at h2
    have h3 : ϱ (mr cs χ s) (rt cs χ (s, i)) = -rt cs χ (s, i) := neg_eq_iff_eq_neg.1 h2
    rw [h3, map_neg, LinearMap.neg_apply] at h1
    rw [l1 x hx, map_neg, h1]; exact hxp
  obtain ⟨y, hy, hyp, hy2⟩ : ∃ y ∈ X, 0 < ⟪rt cs χ (s, i), lv cs χ ω y⟫ ∧ 2 * (s + 1) ≤ 2 * y.1 + χ.order := by
    have h1 := hT x hx
    have h2 := hT _ (m1 x hx)
    have h3 : (mir χ st s x).1 = 2 * (s + 1) - χ.order - x.1 := rfl
    rcases Nat.lt_or_ge (2 * x.1 + χ.order) (2 * (s + 1)) with h | h
    · exact ⟨_, m1 x hx, hx', by rw [h3]; omega⟩
    · exact ⟨x, hx, hxp, h⟩
  have hTy := hT y hy
  have py := C.plc y hy
  have ev : ∀ j, VV (FANPERRON.Gam M) (s - y.1 + 1) y.2 j = if bit χ j = s % 2 then ⟪rt cs χ (s, j), lv cs χ ω y⟫ else 0 := fun j => by
    rw [VV_Ug, FANO3.Ug_sym, FANTIGHT.Ug_place (cs := cs) (χ := χ) hω (s - y.1) y.1 y.2 j py, show y.1 + (s - y.1) = s by omega]
  refine ⟨s - y.1, y.2, ⟪rt cs χ (s, i), lv cs χ ω y⟫, by omega, hyp, fun j => ?_, fun hlt => ?_⟩
  · rw [ev]
    by_cases h : j = i
    · rw [h, if_pos hi, if_pos rfl]
    · rw [if_neg h]
      split_ifs with hj
      · have h1 := sm j hj
        rw [if_neg h] at h1
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun x hx => mul_nonneg (C.pos x hx).le (nn j hj x hx)).1 h1 y hy
        exact (mul_eq_zero.1 h2).resolve_left (C.pos y hy).ne'
      · rfl
  · have h3 : (mir χ st s y).1 = 2 * (s + 1) - χ.order - y.1 := rfl
    have h4 := C.cmp _ (m1 y hy) y hy (fun h => by rw [h] at h3; omega) (by rw [h3]; omega)
    rw [r1 y hy, map_neg, LinearMap.neg_apply, neg_eq_zero] at h4
    rw [FANTIGHT.Ug_place (cs := cs) (χ := χ) hω _ y.1 y.2 y.2 py, if_pos (by omega), show y.1 + 2 * (s - y.1 + 1) = 2 * (s + 1) - y.1 by omega]
    exact h4

/-- **Lemma 3 for `k = 2`**: if `(2, l, m)` are data of `i` and `h > 4`, then `(1, l, 1)` are data of `l` -/
theorem Vd.chain {v : B → ℝ} {κ : ℝ} (G : Dg M v κ) {h : ℕ} {i l : B} {m : ℝ} (V : Vd M h i 1 l m) (h4 : 4 < h) : Vd M h l 0 l 1 := by
  obtain ⟨-, mp, row, cp⟩ := V
  have cp := cp (by omega)
  have rG : ∀ j, FANPERRON.Gam M l j = if j = i then m else 0 := fun j => by have := row j; rwa [VV_Ug, FANTIGHT.Ug_one] at this
  have rc : ∀ n a, Ug M (n + 2) l a = m * Ug M (n + 1) i a - Ug M n l a := fun n a => by
    rw [FANTIGHT.Ug_rec, Matrix.sub_apply, Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [rG, if_pos rfl]
    · intro b _ hb; rw [rG, if_neg hb, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  have gil : FANPERRON.Gam M i l = m := by rw [FANO3.Gam_symm, rG, if_pos rfl]
  have u2 : Ug M 2 l l = m ^ 2 - 1 := by rw [rc 0 l, FANTIGHT.Ug_one, gil, FANTIGHT.Ug_zero, Matrix.one_apply_eq]; ring
  have u2i : Ug M 2 i i = Dq M i - 1 := by
    rw [FANTIGHT.Ug_rec 0, FANTIGHT.Ug_one, FANTIGHT.Ug_zero, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [FANO3.Gam_symm j i, Gm_Gam]; ring
  have u3 : Ug M 3 i l = m * (Dq M i - 1) - m := by rw [FANO3.Ug_sym, rc 1 i, u2i, FANTIGHT.Ug_one, rG, if_pos rfl]
  have u4 : m * (m * (Dq M i - 1) - m) - (m ^ 2 - 1) = 0 := by rw [← u3, ← u2, ← rc 2 l]; exact cp
  have hil : i ≠ l := fun h => by
    have := gil; rw [h, FANTIGHT.Gam_app, if_pos rfl] at this; exact mp.ne this
  obtain ⟨a, a1, a2, a3⟩ := G.third i l
  have a4 : Gm M i a ≠ 0 := a3.resolve_right fun h => h (by rw [Gm_Gam, rG, if_neg a1])
  have a5 := G.one_le a4
  have a6 := FANRAD.D2 (M := M) i (Ne.symm a2)
  rw [Gm_Gam i l, gil] at a6
  have a7 : 1 ≤ Gm M i a ^ 2 := by nlinarith
  have a8 : (m ^ 2 - 1) ^ 2 ≤ 0 := by
    have := mul_le_mul_of_nonneg_left (show m ^ 2 + 1 ≤ Dq M i by linarith) (sq_nonneg m)
    nlinarith
  have a9 : m ^ 2 - 1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm a8 (sq_nonneg _))
  refine ⟨by omega, one_pos, fun j => ?_, fun _ => by rw [show 2 * (0 + 1) = 2 by rfl, u2, a9]⟩
  rw [VV_Ug, FANTIGHT.Ug_zero, Matrix.one_apply]
  by_cases h : j = l
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

/-- in rank `≥ 3` some node has two neighbours, so `h ≥ 4` -/
theorem four_le {v : B → ℝ} {h : ℕ} (G : Dg M v (2 * Real.cos (Real.pi / h))) (h2 : 2 ≤ h) : 4 ≤ h := by
  have : Nonempty B := Fintype.card_pos_iff.1 (by have := G.card; omega)
  obtain ⟨i⟩ := this
  obtain ⟨a, a1, -, a2⟩ := G.third i i
  have a3 : Gm M i a ≠ 0 := a2.elim id id
  have key : 2 ≤ (2 * Real.cos (Real.pi / h)) ^ 2 := by
    obtain ⟨c, c1, c2, c3⟩ := G.third i a
    have g1 := G.one_le a3
    rcases c3 with c3 | c3
    · have g2 := G.one_le c3; have g3 := FANRAD.D2 (M := M) i (Ne.symm c2); have g4 := G.D_le i; nlinarith
    · have g2 := G.one_le c3; have g3 := FANRAD.D2 (M := M) a (Ne.symm c1); have g4 := G.D_le a; rw [G.symm a i] at g3; nlinarith
  by_contra hn
  have hh4 : (h : ℝ) < 4 := by exact_mod_cast not_le.1 hn
  have hh2 : (2 : ℝ) ≤ h := by exact_mod_cast h2
  have p0 := Real.pi_pos
  have b1 : Real.pi / 4 < Real.pi / h := div_lt_div_of_pos_left p0 (by linarith) hh4
  have b2 : Real.pi / h ≤ Real.pi / 2 := div_le_div_of_nonneg_left p0.le (by norm_num) hh2
  have b3 : Real.cos (Real.pi / h) < Real.cos (Real.pi / 4) := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by positivity) b2 b1
  have b4 : 0 ≤ Real.cos (Real.pi / h) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, b2⟩
  rw [Real.cos_pi_div_four] at b3
  have b5 := mul_self_lt_mul_self b4 b3
  nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

include hω hM hs1 hs2 in
/-- formula (1.2) -/
theorem inv_U {H : B → ℝ} (hH : ∀ i, H (st i) = H i) {n q : ℕ} (hn : n + q + 2 = χ.order) : Ug M n *ᵥ H = Ug M q *ᵥ H := by
  have hin : Function.Involutive st := fun j => st_st hω hs1 hs2 j
  have key : ∀ l i, Ug M n l i = Ug M q l (st i) := fun l i => by
    set T := bit χ i with hT
    have hle := bit_le χ i
    have h1 := hs1 i
    have h3 := bit_le χ (st i)
    have hle' := bit_le χ l
    by_cases h : bit χ l = (T + n) % 2
    · rw [FANO3.Ug_sym q l (st i), FANTIGHT.Ug_place (cs := cs) (χ := χ) hω n T i l (by omega), FANTIGHT.Ug_place (cs := cs) (χ := χ) hω q (T + n + 2) l (st i) (by omega), if_pos h, if_pos (by omega),
        show T + n + 2 + q = T + χ.order by omega, rt_star cs χ hω hs1 hs2 (st i) T (by omega), hin i, map_neg, LinearMap.neg_apply]
      exact antisym cs χ hω h (by omega)
    · rw [FANTIGHT.Ug_place (cs := cs) (χ := χ) hω n T i l (by omega), FANTIGHT.Ug_place (cs := cs) (χ := χ) hω q (T + χ.order) (st i) l (by omega), if_neg h, if_neg (by omega)]
  ext l
  show ∑ i, Ug M n l i * H i = ∑ i, Ug M q l i * H i
  rw [← Equiv.sum_comp (hin.toPerm st) fun i => Ug M q l i * H i]
  exact Finset.sum_congr rfl fun i _ => by
    show _ = Ug M q l (st i) * H (st i)
    rw [hH, key]

include hω hM hs1 hs2 in
/-- **the data of the nodes** for rank `≥ 3` and `h ≤ 6` -/
theorem ndata (hc : 3 ≤ Fintype.card B) (h6 : χ.order ≤ 6) : ∃ (k : B → ℕ) (l : B → B) (m : B → ℝ),
    NData χ.order (FANPERRON.Gam M) st k l m (2 * Real.cos (Real.pi / χ.order)) ∧ ∀ i, Vd M χ.order i (k i - 1) (l i) (m i) := by
  classical
  have h2 := ord_two cs χ hω hM
  obtain ⟨v, hv, he⟩ := perron cs χ hM
  have G := FANRAD.mkDg cs hM hc h2 hv he
  have h4 := four_le G h2
  have ex : ∀ i, ∃ q l m, Vd M χ.order i q l m ∧ (Vd M χ.order i 0 i 1 → q = 0 ∧ l = i) := fun i => by
    by_cases h : Vd M χ.order i 0 i 1
    · exact ⟨0, i, 1, h, fun _ => ⟨rfl, rfl⟩⟩
    · obtain ⟨q, l, m, V⟩ := vd_ex (cs := cs) (χ := χ) hω hM i
      exact ⟨q, l, m, V, fun h' => absurd h' h⟩
  choose q l m V F using ex
  have G0 : ∀ i j, 0 ≤ FANPERRON.Gam M i j := fun i j => by rw [← Gm_Gam]; exact G.nn i j
  have inv : ∀ H : B → ℝ, (∀ i, H (st i) = H i) → ∀ j, 1 ≤ j → j + 1 ≤ χ.order → VV (FANPERRON.Gam M) (χ.order - j) *ᵥ H = VV (FANPERRON.Gam M) j *ᵥ H := fun H hH j h1 h2 => by
    obtain ⟨a, ha⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
    obtain ⟨n, hn⟩ : ∃ n, χ.order - j = n + 1 := ⟨χ.order - j - 1, by omega⟩
    rw [hn, ha, VV_Ug, VV_Ug]
    exact inv_U hω hM hs1 hs2 hH (by omega)
  have top : ∀ H : B → ℝ, (∀ i, H (st i) = H i) → VV (FANPERRON.Gam M) χ.order *ᵥ H = 0 := fun H hH => by
    obtain ⟨n, hn⟩ : ∃ n, χ.order = n + 2 := ⟨χ.order - 2, by omega⟩
    have e1 := inv H hH 1 le_rfl (by omega)
    have e2 := inv H hH 2 (by omega) (by omega)
    rw [show χ.order - 1 = n + 1 by omega] at e1
    rw [show χ.order - 2 = n by omega] at e2
    have e3 : VV (FANPERRON.Gam M) (n + 2) *ᵥ H = FANPERRON.Gam M *ᵥ (VV (FANPERRON.Gam M) (n + 1) *ᵥ H) - VV (FANPERRON.Gam M) n *ᵥ H := by
      show (FANPERRON.Gam M * VV (FANPERRON.Gam M) (n + 1) - VV (FANPERRON.Gam M) n) *ᵥ H = _
      rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec]
    rw [hn, e3, e1, e2, VV_Ug 0, VV_Ug 1, FANTIGHT.Ug_zero, FANTIGHT.Ug_one, Matrix.one_mulVec, sub_self]
  refine ⟨fun i => q i + 1, l, m, ⟨h4, G0, fun i j => ?_, fun j => st_st hω hs1 hs2 j, fun j hj a b => ?_, fun H hH j hj => ?_, fun i => by omega, fun i => (V i).1, fun i => (V i).2.1, fun i j => (V i).2.2.1 j, fun i hi hlt => ?_, v, hv, ?_⟩, fun i => V i⟩
  · rw [← Gm_Gam, ← Gm_Gam]; exact FANRAD.Gm_star hω hs1 hs2 i j
  · cases j with
    | zero => exact le_rfl
    | succ n => rw [VV_Ug]; exact FANTIGHT.Ug_nonneg hω hM χ hj a b
  · rcases Nat.eq_zero_or_pos j with h | h
    · rw [h, Nat.sub_zero, top H hH]; simp [VV]
    · rcases Nat.lt_or_ge j χ.order with h' | h'
      · exact inv H hH j h h'
      · have : j = χ.order := le_antisymm hj h'
        rw [this, Nat.sub_self, top H hH]; simp [VV]
  · have q1 : q i = 1 := by omega
    have V1 := V i
    rw [q1] at V1
    have V2 := V1.chain G (by omega)
    obtain ⟨f1, f2⟩ := F (l i) V2
    exact ⟨l i, f2, by show q (l i) + 1 + 1 = q i + 1; omega⟩
  · ext i
    show ∑ j, FANPERRON.Gam M i j * v j = 2 * Real.cos (Real.pi / χ.order) * v i
    rw [← G.eig i]
    exact Finset.sum_congr rfl fun j _ => by rw [Gm_Gam]

end Data

end FANSTART

/-! ## Part 4. The continuation theorem -/

/-! Abstract continuation: a family of simplicial "polytopes" `{s : n_c · s ≤ h_c}` whose vertices are given by a fixed family of clusters stays of the same type along a path,
if no wall becomes flat. -/

namespace FANSTART

open Finset Matrix

section Cont

variable {A L ι : Type} [Fintype A] [Fintype L] [Fintype ι] [DecidableEq A] [DecidableEq L] [DecidableEq ι]

/-- `s` is the vertex of the cluster `b` -/
def Vtx (n : L → ι → ℝ) (h : L → ℝ) (b : ι → L) (s : ι → ℝ) : Prop := ∀ j, n (b j) ⬝ᵥ s = h (b j)

/-- all labels outside a cluster are strictly below at its vertex -/
def Strict (C : Set (ι → L)) (n : L → ι → ℝ) (h : L → ℝ) : Prop := ∀ b ∈ C, ∀ s, Vtx n h b s → ∀ c, (∀ j, b j ≠ c) → n c ⬝ᵥ s < h c

def Weak (C : Set (ι → L)) (n : L → ι → ℝ) (h : L → ℝ) : Prop := ∀ b ∈ C, ∀ s, Vtx n h b s → ∀ c, n c ⬝ᵥ s ≤ h c

/-- the cones of the clusters cover the space -/
def Covers (C : Set (ι → L)) (n : L → ι → ℝ) : Prop := ∀ y : ι → ℝ, ∃ b ∈ C, ∃ d : ι → ℝ, (∀ j, 0 ≤ d j) ∧ y = ∑ j, d j • n (b j)

/-- the matrix of a cluster -/
def Mx (n : L → ι → ℝ) (b : ι → L) : Matrix ι ι ℝ := Matrix.of fun j i => n (b j) i

theorem Mx_mul (n : L → ι → ℝ) (b : ι → L) (s : ι → ℝ) (j : ι) : (Mx n b *ᵥ s) j = n (b j) ⬝ᵥ s := rfl

theorem vtx_ex {n : L → ι → ℝ} {h : L → ℝ} {b : ι → L} (hd : (Mx n b).det ≠ 0) : ∃ s, Vtx n h b s := by
  refine ⟨(Mx n b)⁻¹ *ᵥ fun j => h (b j), fun j => ?_⟩
  rw [← Mx_mul, mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd), one_mulVec]

theorem vtx_uniq {n : L → ι → ℝ} {h : L → ℝ} {b : ι → L} (hd : (Mx n b).det ≠ 0) {s s' : ι → ℝ} (e : ∀ j, n (b j) ⬝ᵥ s = n (b j) ⬝ᵥ s') : s = s' := by
  have : Mx n b *ᵥ s = Mx n b *ᵥ s' := funext e
  have h1 := congrArg ((Mx n b)⁻¹ *ᵥ ·) this
  simpa [mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hd)] using h1

/-- the coordinates in the basis of a cluster -/
theorem coord_ex {n : L → ι → ℝ} {b : ι → L} (hd : (Mx n b).det ≠ 0) (y : ι → ℝ) : ∃ d : ι → ℝ, y = ∑ j, d j • n (b j) := by
  refine ⟨y ᵥ* (Mx n b)⁻¹, ?_⟩
  have : y = (y ᵥ* (Mx n b)⁻¹) ᵥ* Mx n b := by rw [vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hd), vecMul_one]
  conv_lhs => rw [this]
  ext i
  simp only [vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; rfl

theorem coord_adj {n : L → ι → ℝ} {b : ι → L} {y d : ι → ℝ} (e : y = ∑ j, d j • n (b j)) : y ᵥ* (Mx n b).adjugate = (Mx n b).det • d := by
  have : y = d ᵥ* Mx n b := by
    rw [e]; ext i
    simp only [vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; rfl
  rw [this, vecMul_vecMul, Matrix.mul_adjugate, vecMul_smul, vecMul_one]

theorem coord_uniq {n : L → ι → ℝ} {b : ι → L} (hd : (Mx n b).det ≠ 0) {d d' : ι → ℝ} (e : ∑ j, d j • n (b j) = ∑ j, d' j • n (b j)) : d = d' := by
  have h1 := coord_adj (n := n) (b := b) (d := d) rfl
  rw [e, coord_adj rfl] at h1
  exact (smul_right_injective _ hd h1).symm

theorem dot_coord {n : L → ι → ℝ} {b : ι → L} {y d s : ι → ℝ} (e : y = ∑ j, d j • n (b j)) : y ⬝ᵥ s = ∑ j, d j * (n (b j) ⬝ᵥ s) := by
  rw [e, sum_dotProduct]; exact sum_congr rfl fun j _ => by rw [smul_dotProduct, smul_eq_mul]

/-- a flip changes one coordinate -/
theorem flip_val {n : L → ι → ℝ} {h : L → ℝ} {b : ι → L} {i : ι} {x : L} {y d s s' : ι → ℝ} (e : y = ∑ j, d j • n (b j)) (hs : Vtx n h b s) (hs' : Vtx n h (Function.update b i x) s') :
    y ⬝ᵥ s' = y ⬝ᵥ s + d i * (n (b i) ⬝ᵥ s' - h (b i)) := by
  rw [dot_coord e, dot_coord e, ← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ (fun j => d j * (n (b j) ⬝ᵥ s)) (mem_univ i)]
  have : ∑ j ∈ univ.erase i, d j * (n (b j) ⬝ᵥ s') = ∑ j ∈ univ.erase i, d j * (n (b j) ⬝ᵥ s) := sum_congr rfl fun j hj => by
    have h1 := hs' j
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)] at h1
    rw [h1, hs j]
  rw [this, hs i]; ring

variable {C : Set (ι → L)} (inj : ∀ b ∈ C, Function.Injective b) (fl : ∀ b ∈ C, ∀ i, ∃ y, y ≠ b i ∧ Function.update b i y ∈ C)

include inj fl in
/-- **maximum over the clusters that contain given labels**: the coordinates at the other labels are `≥ 0` -/
theorem max_ex {n : L → ι → ℝ} {h : L → ℝ} (hd : ∀ b ∈ C, (Mx n b).det ≠ 0) (hS : ∀ b ∈ C, ∀ i y, y ≠ b i → Function.update b i y ∈ C → ∀ s, Vtx n h (Function.update b i y) s → n (b i) ⬝ᵥ s < h (b i))
    (F : Set L) {b0 : ι → L} (h0 : b0 ∈ C) (hF : ∀ f ∈ F, ∃ i, b0 i = f) (y : ι → ℝ) :
    ∃ b ∈ C, (∀ f ∈ F, ∃ i, b i = f) ∧ ∃ d : ι → ℝ, y = ∑ j, d j • n (b j) ∧ (∀ j, b j ∉ F → 0 ≤ d j) := by
  classical
  let G : Finset (ι → L) := univ.filter fun b => b ∈ C ∧ ∀ f ∈ F, ∃ i, b i = f
  have hv : ∀ b, ∃ s, b ∈ C → Vtx n h b s := fun b => by
    by_cases hb : b ∈ C
    · obtain ⟨s, hs⟩ := vtx_ex (h := h) (hd b hb); exact ⟨s, fun _ => hs⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose s hs using hv
  obtain ⟨b, hbG, hmax⟩ := Finset.exists_max_image G (fun b => y ⬝ᵥ s b) ⟨b0, mem_filter.2 ⟨mem_univ _, h0, hF⟩⟩
  obtain ⟨-, hb, hbF⟩ := mem_filter.1 hbG
  obtain ⟨d, hd'⟩ := coord_ex (hd b hb) y
  refine ⟨b, hb, hbF, d, hd', fun j hj => ?_⟩
  obtain ⟨x, hx, hbx⟩ := fl b hb j
  have h1 := hmax (Function.update b j x) (mem_filter.2 ⟨mem_univ _, hbx, fun f hf => by
    obtain ⟨i, hi⟩ := hbF f hf
    exact ⟨i, by rw [Function.update_of_ne (fun h => hj (by rw [← h, hi]; exact hf)), hi]⟩⟩)
  have h2 := hS b hb j x hx hbx _ (hs _ hbx)
  rw [flip_val hd' (hs b hb) (hs _ hbx)] at h1
  by_contra hn
  have := mul_pos_of_neg_of_neg (not_le.1 hn) (sub_neg.2 h2)
  linarith

include inj fl in
theorem covers_of {n : L → ι → ℝ} {h : L → ℝ} (hd : ∀ b ∈ C, (Mx n b).det ≠ 0) (hS : ∀ b ∈ C, ∀ i y, y ≠ b i → Function.update b i y ∈ C → ∀ s, Vtx n h (Function.update b i y) s → n (b i) ⬝ᵥ s < h (b i))
    (hne : C.Nonempty) : Covers C n := fun y => by
  obtain ⟨b0, h0⟩ := hne
  obtain ⟨b, hb, -, d, h1, h2⟩ := max_ex inj fl hd hS ∅ h0 (fun f hf => absurd hf (Set.notMem_empty f)) y
  exact ⟨b, hb, d, fun j => h2 j (Set.notMem_empty _), h1⟩

include inj in
theorem Strict.flip {n : L → ι → ℝ} {h : L → ℝ} (S : Strict C n h) : ∀ b ∈ C, ∀ i y, y ≠ b i → Function.update b i y ∈ C → ∀ s, Vtx n h (Function.update b i y) s → n (b i) ⬝ᵥ s < h (b i) :=
  fun b hb i y hy hby s hs => S _ hby s hs (b i) fun j hj => by
    by_cases hji : j = i
    · rw [hji, Function.update_self] at hj; exact hy hj
    · rw [Function.update_of_ne hji] at hj; exact hji (inj b hb hj)

/-- the number `det² (h_c - n_c · s_b)` -/
noncomputable def DD (n : L → ι → ℝ) (h : L → ℝ) (b : ι → L) (c : L) : ℝ := (Mx n b).det ^ 2 * h c - (Mx n b).det * (n c ⬝ᵥ ((Mx n b).adjugate *ᵥ fun j => h (b j)))

theorem DD_eq {n : L → ι → ℝ} {h : L → ℝ} {b : ι → L} {s : ι → ℝ} (hs : Vtx n h b s) (c : L) : DD n h b c = (Mx n b).det ^ 2 * (h c - n c ⬝ᵥ s) := by
  have : (fun j => h (b j)) = Mx n b *ᵥ s := funext fun j => (hs j).symm
  unfold DD
  rw [this, mulVec_mulVec, Matrix.adjugate_mul, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]; ring

variable {n : A → L → ℝ → ι → ℝ} {h : A → L → ℝ → ℝ} (cn : ∀ a c i, Continuous fun x => n a c x i) (ch : ∀ a c, Continuous (h a c))

include cn in
theorem cMx (a : A) (b : ι → L) : Continuous fun x => Mx (fun c => n a c x) b := continuous_matrix fun j i => cn a (b j) i

include cn ch in
theorem cDD (a : A) (b : ι → L) (c : L) : Continuous fun x => DD (fun c => n a c x) (fun c => h a c x) b c := by
  have h1 := cMx cn a b
  unfold DD
  refine ((h1.matrix_det.pow 2).mul (ch a c)).sub (h1.matrix_det.mul ?_)
  exact Continuous.dotProduct (continuous_pi (cn a c)) (h1.matrix_adjugate.matrix_mulVec (continuous_pi fun j => ch a (b j)))

include inj fl cn ch in

theorem continuation (hne : C.Nonempty) (cov : ∀ c : L, ∃ b ∈ C, ∃ i, b i = c) {T : ℝ} (hT : 0 ≤ T) (hd : ∀ a, ∀ b ∈ C, ∀ x ∈ Set.Icc 0 T, (Mx (fun c => n a c x) b).det ≠ 0)
    (start : ∀ a, Strict C (fun c => n a c 0) (fun c => h a c 0))
    (step : ∀ x, 0 < x → x ≤ T → (∀ a, Weak C (fun c => n a c x) (fun c => h a c x)) → (∀ a, Covers C (fun c => n a c x)) →
      ∀ a, ∀ b ∈ C, ∀ i y, y ≠ b i → Function.update b i y ∈ C → ∀ s, Vtx (fun c => n a c x) (fun c => h a c x) b s → n a y x ⬝ᵥ s < h a y x) :
    ∀ x ∈ Set.Icc 0 T, ∀ a, Strict C (fun c => n a c x) (fun c => h a c x) := by
  classical
  let u : Set ℝ := {x | (∀ a, ∀ b ∈ C, (Mx (fun c => n a c x) b).det ≠ 0) ∧ ∀ a, ∀ b ∈ C, ∀ c, (∀ j, b j ≠ c) → 0 < DD (fun c => n a c x) (fun c => h a c x) b c}
  have uo : IsOpen u := by
    have e : u = (⋂ a, ⋂ b, {x | b ∈ C → (Mx (fun c => n a c x) b).det ≠ 0}) ∩ ⋂ a, ⋂ b, ⋂ c, {x | b ∈ C → (∀ j, b j ≠ c) → 0 < DD (fun c => n a c x) (fun c => h a c x) b c} := by
      ext x; simp only [u, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
      exact ⟨fun h => ⟨fun a b hb => h.1 a b hb, fun a b c hb hc => h.2 a b hb c hc⟩, fun h => ⟨fun a b hb => h.1 a b hb, fun a b hb c hc => h.2 a b c hb hc⟩⟩
    rw [e]
    refine IsOpen.inter (isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_) (isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => isOpen_iInter_of_finite fun c => ?_)
    · by_cases hb : b ∈ C
      · simp only [hb, true_imp_iff]; exact isOpen_ne_fun (cMx cn a b).matrix_det continuous_const
      · simp only [hb, false_imp_iff, Set.setOf_true]; exact isOpen_univ
    · by_cases hb : b ∈ C ∧ ∀ j, b j ≠ c
      · simp only [hb.1, true_imp_iff]
        have : {x | (∀ j, b j ≠ c) → 0 < DD (fun c => n a c x) (fun c => h a c x) b c} = {x | 0 < DD (fun c => n a c x) (fun c => h a c x) b c} := by ext x; exact ⟨fun h => h hb.2, fun h _ => h⟩
        rw [this]; exact isOpen_lt continuous_const (cDD cn ch a b c)
      · have : {x | b ∈ C → (∀ j, b j ≠ c) → 0 < DD (fun c => n a c x) (fun c => h a c x) b c} = Set.univ := by ext x; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]; exact fun h1 h2 => absurd ⟨h1, h2⟩ hb
        rw [this]; exact isOpen_univ
  have toS : ∀ x ∈ u, ∀ a, Strict C (fun c => n a c x) (fun c => h a c x) := fun x hx a b hb s hs c hc => by
    have h1 := hx.2 a b hb c hc
    rw [DD_eq hs] at h1
    have h2 := sq_pos_of_ne_zero (hx.1 a b hb)
    have := (mul_pos_iff_of_pos_left h2).1 h1
    linarith
  have ofS : ∀ x ∈ Set.Icc 0 T, (∀ a, Strict C (fun c => n a c x) (fun c => h a c x)) → x ∈ u := fun x hx S => ⟨fun a b hb => hd a b hb x hx, fun a b hb c hc => by
    obtain ⟨s, hs⟩ := vtx_ex (h := fun c => h a c x) (hd a b hb x hx)
    rw [DD_eq hs]
    exact mul_pos (sq_pos_of_ne_zero (hd a b hb x hx)) (sub_pos.2 (S a b hb s hs c hc))⟩
  have key : closure u ∩ Set.Icc 0 T ⊆ u := by
    rintro x ⟨hxu, hx⟩
    rcases hx.1.eq_or_lt with h0 | h0
    · rw [← h0]; exact ofS 0 ⟨le_rfl, hT⟩ start
    -- the limit is weak
    have W : ∀ a, Weak C (fun c => n a c x) (fun c => h a c x) := fun a b hb s hs c => by
      by_cases hc : ∀ j, b j ≠ c
      · have h1 : x ∈ {x | 0 ≤ DD (fun c => n a c x) (fun c => h a c x) b c} := closure_minimal (fun x' hx' => (hx'.2 a b hb c hc).le) (isClosed_le continuous_const (cDD cn ch a b c)) hxu
        have h2 : 0 ≤ DD (fun c => n a c x) (fun c => h a c x) b c := h1
        rw [DD_eq hs] at h2
        have := (mul_nonneg_iff_of_pos_left (sq_pos_of_ne_zero (hd a b hb x hx))).1 h2
        linarith
      · push Not at hc
        obtain ⟨j, rfl⟩ := hc
        exact (hs j).le
    -- the limit covers
    have cl : ∀ a (b : ι → L) (y : ι → ℝ) (j : ι), IsClosed {x | 0 ≤ (Mx (fun c => n a c x) b).det * (y ᵥ* (Mx (fun c => n a c x) b).adjugate) j} := fun a b y j => by
      have h1 := cMx cn a b
      refine isClosed_le continuous_const (h1.matrix_det.mul ?_)
      exact (continuous_apply j).comp (Continuous.matrix_vecMul continuous_const h1.matrix_adjugate)
    have Cv : ∀ a, Covers C (fun c => n a c x) := fun a y => by
      have h1 : x ∈ ⋃ b : C, ⋂ j, {x | 0 ≤ (Mx (fun c => n a c x) (b : ι → L)).det * (y ᵥ* (Mx (fun c => n a c x) (b : ι → L)).adjugate) j} := by
        refine closure_minimal (fun x' hx' => ?_) (isClosed_iUnion_of_finite fun b : C => isClosed_iInter fun j => cl a (b : ι → L) y j) hxu
        obtain ⟨b, hb, d, d0, hy⟩ := covers_of inj fl (hx'.1 a) (Strict.flip inj (toS x' hx' a)) hne y
        refine Set.mem_iUnion.2 ⟨⟨b, hb⟩, Set.mem_iInter.2 fun j => ?_⟩
        rw [Set.mem_setOf_eq, coord_adj hy, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
        exact mul_nonneg (mul_self_nonneg _) (d0 j)
      obtain ⟨⟨b, hb⟩, h2⟩ := Set.mem_iUnion.1 h1
      obtain ⟨d, hy⟩ := coord_ex (hd a b hb x hx) y
      refine ⟨b, hb, d, fun j => ?_, hy⟩
      have h3 : 0 ≤ (Mx (fun c => n a c x) b).det * (y ᵥ* (Mx (fun c => n a c x) b).adjugate) j := Set.mem_iInter.1 h2 j
      rw [coord_adj hy, Pi.smul_apply, smul_eq_mul, ← mul_assoc] at h3
      exact (mul_nonneg_iff_of_pos_left (mul_self_pos.2 (hd a b hb x hx))).1 h3
    have FS := step x h0 hx.2 W Cv
    refine ofS x hx fun a b hb s hs c hc => ?_
    by_contra hn
    have heq : n a c x ⬝ᵥ s = h a c x := le_antisymm (W a b hb s hs c) (not_lt.1 hn)
    obtain ⟨d, hy⟩ := coord_ex (hd a b hb x hx) (n a c x)
    have d0 : ∀ j, 0 ≤ d j := fun j => by
      by_contra hj
      obtain ⟨y, hy1, hby⟩ := fl b hb j
      obtain ⟨s', hs'⟩ := vtx_ex (h := fun c => h a c x) (hd a _ hby x hx)
      have h1 := W a _ hby s' hs' c
      have h2 := flip_val hy hs hs'
      have h3 : n a (b j) x ⬝ᵥ s' < h a (b j) x := FS a _ hby j (b j) (by rw [Function.update_self]; exact hy1.symm) (by rw [Function.update_idem, Function.update_eq_self]; exact hb) s' hs'
      have := mul_pos_of_neg_of_neg (not_le.1 hj) (sub_neg.2 h3)
      beta_reduce at h1 h2 heq this
      linarith
    let F : Set L := {f | ∃ j, 0 < d j ∧ b j = f}
    -- the coordinates of `n_c` in another cluster that contains `F`
    have ex : ∀ b' ∈ C, (∀ f ∈ F, ∃ i, b' i = f) → n a c x = ∑ i, (∑ j, if b j = b' i then d j else 0) • n a (b' i) x := fun b' hb' hF => by
      rw [hy]
      simp only [Finset.sum_smul]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rcases (d0 j).eq_or_lt with h1 | h1
      · rw [← h1, zero_smul]; exact (Finset.sum_eq_zero fun i _ => by split_ifs <;> simp).symm
      · obtain ⟨i, hi⟩ := hF _ ⟨j, h1, rfl⟩
        rw [Finset.sum_eq_single i]
        · rw [if_pos hi.symm, hi]
        · intro i' _ hi'
          rw [if_neg fun h => hi' (inj b' hb' (by rw [hi, h])), zero_smul]
        · intro h; exact absurd (mem_univ i) h
    have pF : ∀ b' : ι → L, ∀ i, b' i ∈ F → 0 < ∑ j, if b j = b' i then d j else 0 := fun b' i hi => by
      obtain ⟨j, h1, h2⟩ := hi
      refine lt_of_lt_of_le h1 ?_
      have : d j = if b j = b' i then d j else 0 := by rw [if_pos h2]
      rw [this]
      exact Finset.single_le_sum (f := fun j => if b j = b' i then d j else 0) (fun j _ => by split_ifs; exacts [d0 j, le_rfl]) (mem_univ j)
    let V : Set ℝ := ⋂ b' : ι → L, ⋂ i, {x' | b' ∈ C → (∀ f ∈ F, ∃ i, b' i = f) → b' i ∈ F → 0 < (Mx (fun c => n a c x') b').det * (n a c x' ᵥ* (Mx (fun c => n a c x') b').adjugate) i}
    have Vo : IsOpen V := isOpen_iInter_of_finite fun b' => isOpen_iInter_of_finite fun i => by
      by_cases hP : b' ∈ C ∧ (∀ f ∈ F, ∃ i, b' i = f) ∧ b' i ∈ F
      · have : {x' | b' ∈ C → (∀ f ∈ F, ∃ i, b' i = f) → b' i ∈ F → 0 < (Mx (fun c => n a c x') b').det * (n a c x' ᵥ* (Mx (fun c => n a c x') b').adjugate) i} =
            {x' | 0 < (Mx (fun c => n a c x') b').det * (n a c x' ᵥ* (Mx (fun c => n a c x') b').adjugate) i} := by ext x'; exact ⟨fun h => h hP.1 hP.2.1 hP.2.2, fun h _ _ _ => h⟩
        rw [this]
        have h1 := cMx cn a b'
        exact isOpen_lt continuous_const (h1.matrix_det.mul ((continuous_apply i).comp (Continuous.matrix_vecMul (continuous_pi (cn a c)) h1.matrix_adjugate)))
      · have : {x' | b' ∈ C → (∀ f ∈ F, ∃ i, b' i = f) → b' i ∈ F → 0 < (Mx (fun c => n a c x') b').det * (n a c x' ᵥ* (Mx (fun c => n a c x') b').adjugate) i} = Set.univ := by
          ext x'; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]; exact fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hP
        rw [this]; exact isOpen_univ
    have xV : x ∈ V := Set.mem_iInter.2 fun b' => Set.mem_iInter.2 fun i => fun hb' hF hi => by
      rw [coord_adj (ex b' hb' hF), Pi.smul_apply, smul_eq_mul, ← mul_assoc]
      exact mul_pos (mul_self_pos.2 (hd a b' hb' x hx)) (pF b' i hi)
    obtain ⟨x', hx'V, hx'u⟩ := mem_closure_iff.1 hxu V Vo xV
    have S' := toS x' hx'u a
    obtain ⟨b', hb', hF', d', hy', hd'⟩ := max_ex inj fl (hx'u.1 a) (Strict.flip inj S') F hb (fun f ⟨j, _, hj⟩ => ⟨j, hj⟩) (n a c x')
    have d'0 : ∀ i, 0 ≤ d' i := fun i => by
      by_cases hi : b' i ∈ F
      · have h1 : 0 < (Mx (fun c => n a c x') b').det * (n a c x' ᵥ* (Mx (fun c => n a c x') b').adjugate) i := Set.mem_iInter.1 (Set.mem_iInter.1 hx'V b') i hb' hF' hi
        rw [coord_adj hy', Pi.smul_apply, smul_eq_mul, ← mul_assoc] at h1
        exact ((mul_pos_iff_of_pos_left (mul_self_pos.2 (hx'u.1 a b' hb'))).1 h1).le
      · exact hd' i hi
    have hcb : ∃ i, b' i = c := by
      by_contra hcn
      push Not at hcn
      obtain ⟨b2, hb2, i2, hi2⟩ := cov c
      obtain ⟨s1, hs1⟩ := vtx_ex (h := fun c => h a c x') (hx'u.1 a b' hb')
      obtain ⟨s2, hs2⟩ := vtx_ex (h := fun c => h a c x') (hx'u.1 a b2 hb2)
      have h1 := S' b' hb' s1 hs1 c hcn
      have h2 := hs2 i2
      rw [hi2] at h2
      have h3 : n a c x' ⬝ᵥ s2 ≤ n a c x' ⬝ᵥ s1 := by
        rw [dot_coord (n := fun c => n a c x') hy', dot_coord (n := fun c => n a c x') hy']
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (d'0 i)
        have h4 : n a (b' i) x' ⬝ᵥ s1 = h a (b' i) x' := hs1 i
        rw [h4]
        by_cases hi : ∀ j, b2 j ≠ b' i
        · exact (S' b2 hb2 s2 hs2 _ hi).le
        · push Not at hi
          obtain ⟨j, hj⟩ := hi
          rw [← hj]; exact (hs2 j).le
      beta_reduce at h1 h2
      linarith
    obtain ⟨i, hi⟩ := hcb
    have e1 := ex b' hb' hF'
    have e2 : n a c x = ∑ i', (if i' = i then (1 : ℝ) else 0) • n a (b' i') x := by
      simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', mem_univ, if_true]; rw [hi]
    have e3 := congrFun (coord_uniq (n := fun c => n a c x) (hd a b' hb' x hx) (e1.symm.trans e2)) i
    beta_reduce at e3
    rw [if_pos rfl, Finset.sum_eq_zero fun j _ => by rw [if_neg (by rw [hi]; exact hc j)]] at e3
    exact zero_ne_one e3
  have := isPreconnected_Icc.subset_of_closure_inter_subset (s := Set.Icc 0 T) uo ⟨0, ⟨le_rfl, hT⟩, ofS 0 ⟨le_rfl, hT⟩ start⟩ key
  exact fun x hx => toS x (this hx)

end Cont

end FANSTART

/-! ## Part 5. The states on a cluster and the values of a label -/

/-! The stars of the fan at an angle: values of a state on the lifts of all labels, the exchange of the fixed copy, the two types of a flip, the signs of a row. -/

namespace FANSTART

open F1 F16 F74 FANCHAR FANTRUNC FANCUTF FANTWO FANO3 SGAL SGAL.Gal
open HXT41 (levIdx)

section St
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

include hM in
/-- the lifts of a cluster in a window of length `h + 2` span the space -/
theorem wb {b : B → B →₀ ℝ} (hb : Lists χ b) (N : B → ℤ) (s : ℤ) (h0 : ∀ i, s ≤ time χ (b i) (N i)) (h1 : ∀ i, time χ (b i) (N i) ≤ s + χ.order + 1) :
    ∃ e : Module.Basis B ℝ (B →₀ ℝ), ∀ i, e i = lft χ (N i) (b i) := by
  classical
  have hl : LinearIndependent ℝ fun i => lft χ (N i) (b i) := Fintype.linearIndependent_iff.2 fun g hg => FANFLIP.indep cs χ hM hb N s h0 h1 g hg
  have hne : Nonempty B ∨ IsEmpty B := (isEmpty_or_nonempty B).symm
  rcases hne with hne | hne
  · refine ⟨basisOfLinearIndependentOfCardEqFinrank hl (by simp), fun i => by simp⟩
  · exact ⟨Module.Basis.empty _, fun i => isEmptyElim i⟩

variable (z : ℂ)

include hM in
theorem Ph_ex {b : B → B →₀ ℝ} (hb : Lists χ b) (w : B → ℂ) (s : ℤ) :
    ∃ F : (B →₀ ℝ) →ₗ[ℝ] ℂ, ∀ j m, s ≤ time χ (b j) m → time χ (b j) m ≤ s + χ.order + 1 → F (lft χ m (b j)) = z ^ (-time χ (b j) m) * w j := by
  choose N h0 h1 using fun j => winnum cs χ hM hb s j
  obtain ⟨e, he⟩ := wb cs χ hM hb N s h0 h1
  refine ⟨e.constr ℝ fun j => z ^ (-time χ (b j) (N j)) * w j, fun j m k0 k1 => ?_⟩
  rw [time_inj cs χ k0 k1 (h0 j) (h1 j), ← he, e.constr_basis]

/-- the linear map that sends each lift of the cluster `b` in the window of `s` to its value -/
noncomputable def Ph {b : B → B →₀ ℝ} (hb : Lists χ b) (w : B → ℂ) (s : ℤ) : (B →₀ ℝ) →ₗ[ℝ] ℂ := Classical.choose (Ph_ex cs χ hM z hb w s)

variable {b : B → B →₀ ℝ} (hb : Lists χ b)

theorem Ph_spec (w : B → ℂ) {s : ℤ} {j : B} {m : ℤ} (h0 : s ≤ time χ (b j) m) (h1 : time χ (b j) m ≤ s + χ.order + 1) : Ph cs χ hM z hb w s (lft χ m (b j)) = z ^ (-time χ (b j) m) * w j :=
  Classical.choose_spec (Ph_ex cs χ hM z hb w s) j m h0 h1

include hM hb in
theorem Ph_uniq {F F' : (B →₀ ℝ) →ₗ[ℝ] ℂ} (s : ℤ) (h : ∀ j m, s ≤ time χ (b j) m → time χ (b j) m ≤ s + χ.order + 1 → F (lft χ m (b j)) = F' (lft χ m (b j))) : F = F' := by
  choose N h0 h1 using fun j => winnum cs χ hM hb s j
  obtain ⟨e, he⟩ := wb cs χ hM hb N s h0 h1
  exact e.ext fun j => by rw [he]; exact h j _ (h0 j) (h1 j)

theorem Ph_exp (w : B → ℂ) {s : ℤ} {v : B →₀ ℝ} {g : B → ℝ} {N : B → ℤ} (hv : v = ∑ j, g j • lft χ (N j) (b j)) (h : ∀ j, g j ≠ 0 → s ≤ time χ (b j) (N j) ∧ time χ (b j) (N j) ≤ s + χ.order + 1) :
    Ph cs χ hM z hb w s v = ∑ j, (g j : ℂ) * (z ^ (-time χ (b j) (N j)) * w j) := by
  rw [hv, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  by_cases hg : g j = 0
  · rw [hg, zero_smul]; simp
  · rw [Ph_spec cs χ hM z hb w (h j hg).1 (h j hg).2, Complex.real_smul]

/-- the value of the lift number `0` of the label `c`, read in the backward window -/
noncomputable def ev (w : B → ℂ) (c : B →₀ ℝ) : ℂ := z ^ (levIdx χ c : ℤ) * Ph cs χ hM z hb w ((levIdx χ c : ℤ) - χ.order) c

/-- the value of the label `c`, read in the forward window -/
noncomputable def fv (w : B → ℂ) (c : B →₀ ℝ) : ℂ := z ^ (levIdx χ c : ℤ) * Ph cs χ hM z hb w ((levIdx χ c : ℤ) - 1) c

variable (hz : z ≠ 0)

include hz in
theorem Ph_shift (w : B → ℂ) (s k : ℤ) (v : B →₀ ℝ) : Ph cs χ hM z hb w (s + k * (χ.order + 2)) (lft χ k v) = z ^ (-(k * ((χ.order : ℤ) + 2))) * Ph cs χ hM z hb w s v := by
  have e : (Ph cs χ hM z hb w (s + k * (χ.order + 2))).comp (FANFLIP.lf cs χ k) = (LinearMap.mulLeft ℝ (z ^ (-(k * ((χ.order : ℤ) + 2))))).comp (Ph cs χ hM z hb w s) := by
    refine Ph_uniq cs χ hM hb s fun j m h0 h1 => ?_
    have ht : time χ (b j) (k + m) = time χ (b j) m + k * (χ.order + 2) := by unfold time; ring
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, FANFLIP.lf_eq, ← lft_add, Ph_spec cs χ hM z hb w (by rw [ht]; linarith) (by rw [ht]; linarith), Ph_spec cs χ hM z hb w h0 h1,
      ← mul_assoc, ← zpow_add₀ hz, ht]
    congr 2; ring
  exact LinearMap.congr_fun e v

include hz in
theorem ev_lift (w : B → ℂ) (c : B →₀ ℝ) (m : ℤ) : ev cs χ hM z hb w c = z ^ (time χ c m) * Ph cs χ hM z hb w (time χ c m - χ.order) (lft χ m c) := by
  rw [show time χ c m - χ.order = ((levIdx χ c : ℤ) - χ.order) + m * (χ.order + 2) by unfold time; ring, Ph_shift cs χ hM z hb hz, ← mul_assoc, ← zpow_add₀ hz]
  unfold ev; congr 2; unfold time; ring

include hz in
theorem fv_lift (w : B → ℂ) (c : B →₀ ℝ) (m : ℤ) : fv cs χ hM z hb w c = z ^ (time χ c m) * Ph cs χ hM z hb w (time χ c m - 1) (lft χ m c) := by
  rw [show time χ c m - 1 = ((levIdx χ c : ℤ) - 1) + m * (χ.order + 2) by unfold time; ring, Ph_shift cs χ hM z hb hz, ← mul_assoc, ← zpow_add₀ hz]
  unfold fv; congr 2; unfold time; ring

include hz in
/-- the value from an expansion in the backward window -/
theorem ev_exp (w : B → ℂ) {c : B →₀ ℝ} {m : ℤ} {g : B → ℝ} {N : B → ℤ} (hv : lft χ m c = ∑ j, g j • lft χ (N j) (b j))
    (h : ∀ j, g j ≠ 0 → time χ c m - χ.order ≤ time χ (b j) (N j) ∧ time χ (b j) (N j) ≤ time χ c m + 1) :
    ev cs χ hM z hb w c = ∑ j, (g j : ℂ) * (z ^ (time χ c m - time χ (b j) (N j)) * w j) := by
  rw [ev_lift cs χ hM z hb hz w c m, Ph_exp cs χ hM z hb w hv fun j hj => ⟨(h j hj).1, by linarith [(h j hj).2]⟩, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sub_eq_add_neg, zpow_add₀ hz]; ring

include hz in
theorem fv_exp (w : B → ℂ) {c : B →₀ ℝ} {m : ℤ} {g : B → ℝ} {N : B → ℤ} (hv : lft χ m c = ∑ j, g j • lft χ (N j) (b j))
    (h : ∀ j, g j ≠ 0 → time χ c m - 1 ≤ time χ (b j) (N j) ∧ time χ (b j) (N j) ≤ time χ c m + χ.order) :
    fv cs χ hM z hb w c = ∑ j, (g j : ℂ) * (z ^ (time χ c m - time χ (b j) (N j)) * w j) := by
  rw [fv_lift cs χ hM z hb hz w c m, Ph_exp cs χ hM z hb w hv fun j hj => ⟨(h j hj).1, by linarith [(h j hj).2]⟩, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sub_eq_add_neg, zpow_add₀ hz]; ring

/-- the value of a label of the cluster -/
theorem lft0 (v : B →₀ ℝ) : lft χ 0 v = v := FANFLIP.lft_zero cs χ v

theorem time0 (v : B →₀ ℝ) : time χ v 0 = levIdx χ v := by unfold time; ring

theorem delta_sum (N : B → ℤ) (j : B) : lft χ (N j) (b j) = ∑ e, (if e = j then (1 : ℝ) else 0) • lft χ (N e) (b e) := by simp

include hz in
theorem ev_self (w : B → ℂ) (j : B) : ev cs χ hM z hb w (b j) = w j := by
  have hord := χ.order.cast_nonneg (α := ℤ)
  rw [ev_exp cs χ hM z hb hz w (m := 0) (N := fun _ => 0) (delta_sum cs χ (fun _ => 0) j) (fun e he => by
    have : e = j := by by_contra h; exact he (if_neg h)
    subst this; constructor <;> linarith), Finset.sum_eq_single j]
  · simp
  · intro e _ he; simp [he]
  · intro h; exact absurd (Finset.mem_univ _) h

include hz in
theorem fv_self (w : B → ℂ) (j : B) : fv cs χ hM z hb w (b j) = w j := by
  have hord := χ.order.cast_nonneg (α := ℤ)
  rw [fv_exp cs χ hM z hb hz w (m := 0) (N := fun _ => 0) (delta_sum cs χ (fun _ => 0) j) (fun e he => by
    have : e = j := by by_contra h; exact he (if_neg h)
    subst this; constructor <;> linarith), Finset.sum_eq_single j]
  · simp
  · intro e _ he; simp [he]
  · intro h; exact absurd (Finset.mem_univ _) h

include hz in
/-- forward and backward: the label `R c` read forward is the label `c` read backward -/
theorem fv_R (w : B → ℂ) {c : B →₀ ℝ} (hc : c ∈ aPos cs) (h2 : ∀ g : B → ℝ, ∀ N : B → ℤ, c = ∑ j, g j • lft χ (N j) (b j) → (∀ j, g j ≠ 0 → (levIdx χ c : ℤ) - χ.order ≤ time χ (b j) (N j) ∧ time χ (b j) (N j) ≤ levIdx χ c + 1) → ∀ j, g j ≠ 0 → time χ (b j) (N j) ≤ levIdx χ c)
    (hex : ∃ g : B → ℝ, ∃ N : B → ℤ, c = ∑ j, g j • lft χ (N j) (b j) ∧ ∀ j, g j ≠ 0 → (levIdx χ c : ℤ) - χ.order ≤ time χ (b j) (N j) ∧ time χ (b j) (N j) ≤ levIdx χ c + 1) :
    fv cs χ hM z hb w (Rphi χ c) = -z ^ (-(χ.order : ℤ)) * ev cs χ hM z hb w c := by
  obtain ⟨g, N, e, hw⟩ := hex
  have h3 := h2 g N e hw
  obtain ⟨n1, n2⟩ := num_R cs χ hM hc
  have e' : lft χ (num χ (Rphi χ c) c) (Rphi χ c) = ∑ j, (-g j) • lft χ (N j) (b j) := by
    rw [n1]; conv_lhs => rw [e]
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => (neg_smul _ _).symm
  rw [fv_exp cs χ hM z hb hz w e' (fun j hj => by have := hw j (neg_ne_zero.1 hj); have := h3 j (neg_ne_zero.1 hj); rw [n2]; constructor <;> linarith),
    ev_exp cs χ hM z hb hz w (m := 0) (g := g) (N := N) (by rw [lft0]; exact e) (by rw [time0]; exact hw), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [n2, time0, show (levIdx χ c : ℤ) - χ.order - time χ (b j) (N j) = -(χ.order : ℤ) + (levIdx χ c - time χ (b j) (N j)) by ring, zpow_add₀ hz]
  push_cast; ring

end St

end FANSTART

/-! ## Part 6. Exchange of the base cluster and the two types of a flip -/

namespace FANSTART

open F1 F16 F74 FANCHAR FANTRUNC FANCUTF FANTWO FANO3 SGAL SGAL.Gal
open HXT41 (levIdx)

section St2
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

include hM in
theorem uniq2 {b : B → B →₀ ℝ} (hb : Lists χ b) (s : ℤ) {g g' : B → ℝ} {N N' : B → ℤ} (e : ∑ j, g j • lft χ (N j) (b j) = ∑ j, g' j • lft χ (N' j) (b j))
    (h : ∀ j, g j ≠ 0 → s ≤ time χ (b j) (N j) ∧ time χ (b j) (N j) ≤ s + χ.order + 1) (h' : ∀ j, g' j ≠ 0 → s ≤ time χ (b j) (N' j) ∧ time χ (b j) (N' j) ≤ s + χ.order + 1) (j : B) :
    g j = g' j ∧ (g j ≠ 0 → N j = N' j) := by
  choose n h0 h1 using fun j => winnum cs χ hM hb s j
  have k1 : ∀ j, g j • lft χ (N j) (b j) = g j • lft χ (n j) (b j) := fun j => by
    by_cases hj : g j = 0
    · rw [hj, zero_smul, zero_smul]
    · rw [time_inj cs χ (h j hj).1 (h j hj).2 (h0 j) (h1 j)]
  have k2 : ∀ j, g' j • lft χ (N' j) (b j) = g' j • lft χ (n j) (b j) := fun j => by
    by_cases hj : g' j = 0
    · rw [hj, zero_smul, zero_smul]
    · rw [time_inj cs χ (h' j hj).1 (h' j hj).2 (h0 j) (h1 j)]
  have k3 := FANFLIP.indep cs χ hM hb n s h0 h1 (fun j => g j - g' j) (by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← Finset.sum_congr rfl fun j _ => k1 j, ← Finset.sum_congr rfl fun j _ => k2 j, e, sub_self]) j
  have k4 : g j = g' j := by linarith
  exact ⟨k4, fun hj => (time_inj cs χ (h j hj).1 (h j hj).2 (h0 j) (h1 j)).trans (time_inj cs χ (h' j (k4 ▸ hj)).1 (h' j (k4 ▸ hj)).2 (h0 j) (h1 j)).symm⟩

include hM in
theorem lev_bd {c : B →₀ ℝ} (hc : c ∈ aPos cs) : (0 : ℤ) ≤ levIdx χ c ∧ (levIdx χ c : ℤ) ≤ χ.order + 1 :=
  ⟨by positivity, by exact_mod_cast (lev_R cs χ hM hc).1⟩

/-- the time of the lift of `v` in the backward window of the label `c` -/
noncomputable def tc (v c : B →₀ ℝ) : ℤ := time χ v (num χ v c)

include hM in
theorem tc_win {v c : B →₀ ℝ} (hv : v ∈ aPos cs) (hc : c ∈ aPos cs) : (levIdx χ c : ℤ) - χ.order ≤ tc cs χ v c ∧ tc cs χ v c ≤ levIdx χ c + 1 := by
  have h1 := lev_bd cs χ hM hv
  have h2 := lev_bd cs χ hM hc
  unfold tc time num
  split_ifs <;> constructor <;> linarith

open Classical in
/-- the coefficients of the label `c` in the lifts of the cluster `b` in the backward window of `c` -/
noncomputable def gc (b : B → B →₀ ℝ) (c : B →₀ ℝ) (j : B) : ℝ := if h : ∃ g : B → ℝ, c = ∑ j, g j • lft χ (num χ (b j) c) (b j) then Classical.choose h j else 0

variable {b b' : B → B →₀ ℝ}

include hM in
theorem gc_spec (hb : Lists χ b) {c : B →₀ ℝ} (hc : c ∈ aPos cs) : c = ∑ j, gc cs χ b c j • lft χ (num χ (b j) c) (b j) := by
  have hex : ∃ g : B → ℝ, c = ∑ j, g j • lft χ (num χ (b j) c) (b j) := by
    obtain ⟨e, he⟩ := wb cs χ hM hb (fun j => num χ (b j) c) ((levIdx χ c : ℤ) - χ.order) (fun j => (tc_win cs χ hM (mem_ap cs χ hb j) hc).1) (fun j => by have := (tc_win cs χ hM (mem_ap cs χ hb j) hc).2; unfold tc at this; linarith)
    exact ⟨fun j => e.repr c j, by conv_lhs => rw [← e.sum_repr c]
                                   exact Finset.sum_congr rfl fun j _ => by rw [he]⟩
  have := Classical.choose_spec hex
  have e : ∀ j, gc cs χ b c j = Classical.choose hex j := fun j => by unfold gc; rw [dif_pos hex]
  simp only [e]; exact this

include hM in
theorem gc_uniq (hb : Lists χ b) {c : B →₀ ℝ} (hc : c ∈ aPos cs) {m : ℤ} {g : B → ℝ} {N : B → ℤ} (hv : lft χ m c = ∑ j, g j • lft χ (N j) (b j))
    (h : ∀ j, g j ≠ 0 → time χ c m - χ.order ≤ time χ (b j) (N j) ∧ time χ (b j) (N j) ≤ time χ c m + 1) (j : B) : g j = gc cs χ b c j ∧ (g j ≠ 0 → time χ c m - time χ (b j) (N j) = levIdx χ c - tc cs χ (b j) c) := by
  have e : lft χ m c = ∑ j, gc cs χ b c j • lft χ (m + num χ (b j) c) (b j) := by
    conv_lhs => rw [gc_spec cs χ hM hb hc]
    rw [lft_sum]; exact Finset.sum_congr rfl fun i _ => by rw [lft_add]
  have ht : ∀ j, time χ (b j) (m + num χ (b j) c) = tc cs χ (b j) c + m * (χ.order + 2) := fun j => by unfold tc time; ring
  have hc' : time χ c m = levIdx χ c + m * (χ.order + 2) := rfl
  obtain ⟨h1, h2⟩ := uniq2 cs χ hM hb (time χ c m - χ.order) (hv.symm.trans e) (fun j hj => ⟨(h j hj).1, by linarith [(h j hj).2]⟩)
    (fun j _ => by have := tc_win cs χ hM (mem_ap cs χ hb j) hc; rw [ht]; constructor <;> linarith) j
  exact ⟨h1, fun hj => by rw [h2 hj, ht, hc']; ring⟩

include hM in
theorem gc_le (hb : Lists χ b) {c : B →₀ ℝ} (hc : c ∈ aPos cs) {j : B} (hj : gc cs χ b c j ≠ 0) : tc cs χ (b j) c ≤ levIdx χ c := by
  by_contra hn
  have h2 := (tc_win cs χ hM (mem_ap cs χ hb j) hc).2
  have h3 : tc cs χ (b j) c = levIdx χ c + 1 := by linarith [Int.add_one_le_iff.2 (not_le.1 hn)]
  refine hj ?_
  have e := congrArg (ip M (lft χ (num χ (b j) c) (xv χ (b j)))) (gc_spec cs χ hM hb hc)
  have h0 := dl_adj cs χ hM (mem_ap cs χ hb j) hc (m := num χ (b j) c) (n := 0) (by rw [time0]; exact h3)
  rw [lft0] at h0
  rw [h0, ip_sum, Finset.sum_eq_single j] at e
  · rw [ip_smul, cz cs χ hM hb le_rfl (by linarith [χ.order.cast_nonneg (α := ℤ)]), if_pos rfl, mul_one] at e
    exact e.symm
  · intro i _ hi
    have h4 := tc_win cs χ hM (mem_ap cs χ hb i) hc
    unfold tc at h3 h4
    rw [ip_smul, cz cs χ hM hb (by rw [h3]; exact h4.2) (by rw [h3]; linarith [h4.1]), if_neg (Ne.symm hi), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

variable (z : ℂ) (hz : z ≠ 0)

include hz in
theorem ev_gc (hb : Lists χ b) (w : B → ℂ) {c : B →₀ ℝ} (hc : c ∈ aPos cs) : ev cs χ hM z hb w c = ∑ j, (gc cs χ b c j : ℂ) * (z ^ ((levIdx χ c : ℤ) - tc cs χ (b j) c) * w j) := by
  rw [ev_exp cs χ hM z hb hz w (m := 0) (g := gc cs χ b c) (N := fun j => num χ (b j) c) (by rw [lft0]; exact gc_spec cs χ hM hb hc) (fun j _ => by rw [time0]; exact tc_win cs χ hM (mem_ap cs χ hb j) hc), time0]
  rfl

include hz in
theorem fv_ev (hb : Lists χ b) (w : B → ℂ) {c : B →₀ ℝ} (hc : c ∈ aPos cs) : fv cs χ hM z hb w (Rphi χ c) = -z ^ (-(χ.order : ℤ)) * ev cs χ hM z hb w c := by
  refine fv_R cs χ hM z hb hz w hc (fun g N e h j hj => ?_) ⟨gc cs χ b c, fun j => num χ (b j) c, gc_spec cs χ hM hb hc, fun j _ => tc_win cs χ hM (mem_ap cs χ hb j) hc⟩
  obtain ⟨h1, h2⟩ := gc_uniq cs χ hM hb hc (m := 0) (by rw [lft0]; exact e) (by rw [time0]; exact h) j
  have h3 := h2 hj
  have := gc_le cs χ hM hb hc (h1 ▸ hj)
  rw [time0] at h3; linarith

/-! ### Exchange of the fixed copy -/

noncomputable def Vm (a : B → B →₀ ℝ) (w : B → ℂ) : HH B →ₗ[ℝ] ℂ := (Finsupp.linearCombination ℝ fun p : B × ℤ => z ^ (-time χ (a p.1) p.2) * w p.1 : ((B × ℤ) →₀ ℝ) →ₗ[ℝ] ℂ)

theorem Vm_eA (a : B → B →₀ ℝ) (w : B → ℂ) (p : B × ℤ) : Vm cs χ z a w (eA p) = z ^ (-time χ (a p.1) p.2) * w p.1 := by
  unfold Vm eA; erw [Finsupp.linearCombination_single]; rw [one_smul]

include hz in
theorem Vm_eB {a : B → B →₀ ℝ} (ha : Lists χ a) (hb : Lists χ b) {G : Matrix B B ℝ} (hG : IsWindow χ a b G) (w : B → ℂ) (j : B) (m : ℤ) :
    Vm cs χ z a w (eB χ a b G (j, m)) = z ^ (-time χ (b j) m) * ev cs χ hM z ha w (b j) := by
  rw [ev_exp cs χ hM z ha hz w (m := m) (expl cs χ hG j m) (fun i _ => numwin cs χ hM ha hb i j m), Finset.mul_sum]
  unfold eB
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Vm_eA, Complex.real_smul]
  dsimp only
  rw [sub_eq_add_neg, zpow_add₀ hz]
  have : z ^ (-time χ (b j) m) * z ^ (time χ (b j) m) = 1 := by rw [← zpow_add₀ hz]; simp
  linear_combination (-(G i j : ℂ) * (z ^ (-time χ (a i) (m + num χ (a i) (b j))) * w i)) * this

include hz in
/-- reading forward in the second cluster gives back the state -/
theorem exch {a : B → B →₀ ℝ} (ha : Lists χ a) (hb : Lists χ b) (w : B → ℂ) (i : B) : fv cs χ hM z hb (fun j => ev cs χ hM z ha w (b j)) (a i) = w i := by
  obtain ⟨G, hG, -⟩ := ((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a b ha hb).1
  obtain ⟨⟨K, n, hKt, hKx, hKe⟩, -⟩ := (((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a b ha hb).2 G hG).1
  have h1 := congrArg (Vm cs χ z a w) (hKe i 0)
  rw [Vm_eA, map_sum] at h1
  rw [fv_exp cs χ hM z hb hz _ (m := 0) (g := fun j => K j i) (N := fun j => n i j) (by rw [lft0]; exact hKx i) (fun j hj => by have := hKt i j hj; rw [time0]; constructor <;> linarith)]
  have h2 : z ^ (time χ (a i) 0) * z ^ (-time χ (a i) 0) = 1 := by rw [← zpow_add₀ hz]; simp
  have h3 := congrArg (z ^ (time χ (a i) 0) * ·) h1
  simp only [← mul_assoc, h2, one_mul] at h3
  rw [h3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Vm_eB cs χ hM z hz ha hb hG, zero_add, Complex.real_smul, sub_eq_add_neg, zpow_add₀ hz]; ring

theorem Ph_add (hb : Lists χ b) (w w' : B → ℂ) (s : ℤ) : Ph cs χ hM z hb (w + w') s = Ph cs χ hM z hb w s + Ph cs χ hM z hb w' s :=
  Ph_uniq cs χ hM hb s fun j m h0 h1 => by rw [LinearMap.add_apply, Ph_spec cs χ hM z hb _ h0 h1, Ph_spec cs χ hM z hb _ h0 h1, Ph_spec cs χ hM z hb _ h0 h1, Pi.add_apply, mul_add]

theorem Ph_smul (hb : Lists χ b) (r : ℝ) (w : B → ℂ) (s : ℤ) : Ph cs χ hM z hb (r • w) s = r • Ph cs χ hM z hb w s :=
  Ph_uniq cs χ hM hb s fun j m h0 h1 => by rw [LinearMap.smul_apply, Ph_spec cs χ hM z hb _ h0 h1, Ph_spec cs χ hM z hb _ h0 h1, Pi.smul_apply, Complex.real_smul, Complex.real_smul]; ring

include hz in
/-- each state on the second cluster comes from a state on the first -/
theorem exch' {a : B → B →₀ ℝ} (ha : Lists χ a) (hb : Lists χ b) (v : B → ℂ) (j : B) : ev cs χ hM z ha (fun i => fv cs χ hM z hb v (a i)) (b j) = v j := by
  let T1 : (B → ℂ) →ₗ[ℝ] (B → ℂ) :=
    { toFun := fun w j => ev cs χ hM z ha w (b j)
      map_add' := fun w w' => by ext j; simp only [ev, Ph_add, LinearMap.add_apply, Pi.add_apply, mul_add]
      map_smul' := fun r w => by ext j; simp only [ev, Ph_smul, LinearMap.smul_apply, Pi.smul_apply, Complex.real_smul, RingHom.id_apply]; ring }
  let T2 : (B → ℂ) →ₗ[ℝ] (B → ℂ) :=
    { toFun := fun w i => fv cs χ hM z hb w (a i)
      map_add' := fun w w' => by ext j; simp only [fv, Ph_add, LinearMap.add_apply, Pi.add_apply, mul_add]
      map_smul' := fun r w => by ext j; simp only [fv, Ph_smul, LinearMap.smul_apply, Pi.smul_apply, Complex.real_smul, RingHom.id_apply]; ring }
  have h : T2 * T1 = 1 := LinearMap.ext fun w => funext fun i => exch cs χ hM z hz ha hb w i
  have h' : T1 * T2 = 1 := mul_eq_one_comm.1 h
  exact congrFun (LinearMap.congr_fun h' v) j

/-! ### Flips -/

/-- the lists `b`, `b'` differ in the label with the index `i0` only -/
structure Fl (b b' : B → B →₀ ℝ) (i0 : B) : Prop where
  l : Lists χ b
  l' : Lists χ b'
  e : ∀ e, e ≠ i0 → b e = b' e
  x : b i0 ≠ b' i0

theorem Fl.symm {i0 : B} (F : Fl cs χ b b' i0) : Fl cs χ b' b i0 := ⟨F.l', F.l, fun e h => (F.e e h).symm, F.x.symm⟩

/-- the time from the label `x` to the next lift of the label `y` -/
noncomputable def dd (x y : B →₀ ℝ) : ℤ := ((levIdx χ y : ℤ) - levIdx χ x) % ((χ.order : ℤ) + 2)

include hM in
theorem Fl.ex {i0 : B} (F : Fl cs χ b b' i0) (p : ℤ) : ∃ (q : ℤ) (κ : B → ℝ) (N : B → ℤ), time χ (b' i0) q = time χ (b i0) p + dd cs χ (b i0) (b' i0) ∧ κ i0 < 0 ∧ N i0 = p ∧
    (∀ e, e ≠ i0 → κ e ≠ 0 → time χ (b i0) p < time χ (b e) (N e) ∧ time χ (b e) (N e) < time χ (b' i0) q) ∧ lft χ q (b' i0) = ∑ e, κ e • lft χ (N e) (b e) := by
  obtain ⟨q, h1, h2⟩ := winnum cs χ hM F.l' (time χ (b i0) p) i0
  obtain ⟨-, κ, N, k1, k2, -, k4, k5⟩ := exp1 cs χ hM F.l F.l' F.e F.x h1 (by linarith)
  refine ⟨q, κ, N, ?_, k1, k2, k4, k5⟩
  have h3 := tau_eq cs χ h1 h2
  have h4 : dd cs χ (b i0) (b' i0) = time χ (b' i0) q - time χ (b i0) p := by
    rw [← h3]; unfold dd time
    rw [show (levIdx χ (b' i0) : ℤ) - (levIdx χ (b i0) + p * (χ.order + 2)) = (levIdx χ (b' i0) - levIdx χ (b i0)) - p * ((χ.order : ℤ) + 2) by ring, Int.sub_mul_emod_self_right]
  linarith

include hM in
theorem Fl.dd2 {i0 : B} (F : Fl cs χ b b' i0) : 2 ≤ dd cs χ (b i0) (b' i0) ∧ dd cs χ (b i0) (b' i0) ≤ χ.order := by
  obtain ⟨q, -, -, h, -⟩ := F.ex cs χ hM 0
  have := (exp1 cs χ hM F.l F.l' F.e F.x (p := 0) (q := q) (by rw [h]; have := Int.emod_nonneg ((levIdx χ (b' i0) : ℤ) - levIdx χ (b i0)) (show ((χ.order : ℤ) + 2) ≠ 0 by positivity); unfold dd; linarith)
    (by rw [h]; have := Int.emod_lt_of_pos ((levIdx χ (b' i0) : ℤ) - levIdx χ (b i0)) (show 0 < ((χ.order : ℤ) + 2) by positivity); unfold dd; linarith)).1
  rw [h] at this; constructor <;> linarith [this.1, this.2]

include hM in
theorem Fl.dd_symm {i0 : B} (F : Fl cs χ b b' i0) : dd cs χ (b' i0) (b i0) = χ.order + 2 - dd cs χ (b i0) (b' i0) := by
  obtain ⟨q, -, -, h, -⟩ := F.ex cs χ hM 0
  have h2 := F.dd2 cs χ hM
  have h3 := tau_eq cs χ (β := b i0) (m := 1) (T := time χ (b' i0) q) (by rw [h]; unfold time; linarith) (by rw [h]; unfold time; linarith)
  have h4 : dd cs χ (b' i0) (b i0) = time χ (b i0) 1 - time χ (b' i0) q := by
    rw [← h3]; unfold dd time
    rw [show (levIdx χ (b i0) : ℤ) - (levIdx χ (b' i0) + q * (χ.order + 2)) = (levIdx χ (b i0) - levIdx χ (b' i0)) - q * ((χ.order : ℤ) + 2) by ring, Int.sub_mul_emod_self_right]
  rw [h4, h]; unfold time; ring

/-- the values at the flip `y` are the values of the cluster `b`, for the fixed cluster `a` -/
def TI {a : B → B →₀ ℝ} (ha : Lists χ a) (hb : Lists χ b) (y : B →₀ ℝ) : Prop := ∀ w, ev cs χ hM z ha w y = ev cs χ hM z hb (fun j => ev cs χ hM z ha w (b j)) y

include hz in
/-- **the two types of a flip** -/
theorem types {i0 : B} (F : Fl cs χ b b' i0) {a : B → B →₀ ℝ} (ha : Lists χ a) : TI cs χ hM z ha F.l (b' i0) ∨ TI cs χ hM z ha F.l' (b i0) := by
  have hord := χ.order.cast_nonneg (α := ℤ)
  obtain ⟨q, h1, h2⟩ := winnum cs χ hM F.l' (time χ (b i0) 0) i0
  obtain ⟨⟨k1, k2⟩, m, m', c, c', n, n', m0, m0', c0, c0', ct, ct', e1, e2, hT⟩ := FANFLIP.unitProof_FANFLIP B W M cs hM χ b b' i0 F.l F.l' F.e F.x 0 q h1 (by linarith)
  obtain ⟨G, hG, -⟩ := ((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a b ha F.l).1
  obtain ⟨G', hG', -⟩ := ((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a b' ha F.l').1
  have hs : time χ (b i0) (0 + 1) = time χ (b i0) 0 + (χ.order + 2) := time_succ cs χ _ _
  have hz' : ∀ t : ℤ, z ^ t * z ^ (-t) = 1 := fun t => by rw [← zpow_add₀ hz]; simp
  rcases hT a G G' ha hG hG' with h | h
  · refine Or.inl fun w => ?_
    have h' := congrArg (Vm cs χ z a w) h
    rw [map_add, map_sum, map_smul, Vm_eB cs χ hM z hz ha F.l' hG', Vm_eB cs χ hM z hz ha F.l hG] at h'
    have e3 : lft χ q (b' i0) = ∑ e, (if e = i0 then m else c e) • lft χ (if e = i0 then 0 else n e) (b e) := by
      rw [e1, ← Finset.add_sum_erase _ (fun e => (if e = i0 then m else c e) • lft χ (if e = i0 then 0 else n e) (b e)) (Finset.mem_univ i0), if_pos rfl, if_pos rfl, ← Finset.add_sum_erase _ (fun e => c e • lft χ (n e) (b e)) (Finset.mem_univ i0), c0, zero_smul, zero_add]
      congr 1; exact Finset.sum_congr rfl fun e he => by rw [if_neg (Finset.ne_of_mem_erase he), if_neg (Finset.ne_of_mem_erase he)]
    rw [ev_exp cs χ hM z F.l hz _ e3 (fun e he => by
      by_cases hi : e = i0
      · subst hi; rw [if_pos rfl]; constructor <;> linarith
      · rw [if_neg hi] at he ⊢; have := ct e he; constructor <;> linarith)]
    have h3 := congrArg (z ^ (time χ (b' i0) q) * ·) h'
    simp only [← mul_assoc, hz', one_mul] at h3
    rw [h3, ← Finset.add_sum_erase _ (fun e => Vm cs χ z a w (c e • eB χ a b G (e, n e))) (Finset.mem_univ i0), c0, zero_smul, map_zero, zero_add, mul_add]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), if_pos rfl, if_pos rfl]
    congr 1
    · rw [Complex.real_smul, sub_eq_add_neg, zpow_add₀ hz]; ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [if_neg (Finset.ne_of_mem_erase he), if_neg (Finset.ne_of_mem_erase he), map_smul, Vm_eB cs χ hM z hz ha F.l hG, Complex.real_smul, sub_eq_add_neg, zpow_add₀ hz]; ring
  · refine Or.inr fun w => ?_
    have h' := congrArg (Vm cs χ z a w) h
    rw [map_add, map_sum, map_smul, Vm_eB cs χ hM z hz ha F.l' hG', Vm_eB cs χ hM z hz ha F.l hG] at h'
    have e3 : lft χ (0 + 1) (b i0) = ∑ e, (if e = i0 then m' else c' e) • lft χ (if e = i0 then q else n' e) (b' e) := by
      rw [e2, ← Finset.add_sum_erase _ (fun e => (if e = i0 then m' else c' e) • lft χ (if e = i0 then q else n' e) (b' e)) (Finset.mem_univ i0), if_pos rfl, if_pos rfl, ← Finset.add_sum_erase _ (fun e => c' e • lft χ (n' e) (b e)) (Finset.mem_univ i0), c0', zero_smul, zero_add]
      congr 1; exact Finset.sum_congr rfl fun e he => by rw [if_neg (Finset.ne_of_mem_erase he), if_neg (Finset.ne_of_mem_erase he), F.e e (Finset.ne_of_mem_erase he)]
    rw [ev_exp cs χ hM z F.l' hz _ e3 (fun e he => by
      by_cases hi : e = i0
      · subst hi; rw [if_pos rfl]; constructor <;> linarith
      · rw [if_neg hi] at he ⊢; have := ct' e he; rw [← F.e e hi]; constructor <;> linarith)]
    have h3 := congrArg (z ^ (time χ (b i0) (0 + 1)) * ·) h'
    simp only [← mul_assoc, hz', one_mul] at h3
    rw [h3, ← Finset.add_sum_erase _ (fun e => Vm cs χ z a w (c' e • eB χ a b G (e, n' e))) (Finset.mem_univ i0), c0', zero_smul, map_zero, zero_add, zero_add, mul_add]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), if_pos rfl, if_pos rfl]
    congr 1
    · rw [Complex.real_smul, sub_eq_add_neg, zpow_add₀ hz]; ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [if_neg (Finset.ne_of_mem_erase he), if_neg (Finset.ne_of_mem_erase he), map_smul, Vm_eB cs χ hM z hz ha F.l hG, Complex.real_smul, sub_eq_add_neg, zpow_add₀ hz, F.e e (Finset.ne_of_mem_erase he)]; ring

end St2

end FANSTART

/-! ## Part 7. The signs of a row of coefficients -/

namespace FANSTART

open F1 F16 F74 FANCHAR FANTRUNC FANCUTF FANTWO FANO3 SGAL SGAL.Gal
open HXT41 (levIdx)

section St3
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)
variable {b b' : B → B →₀ ℝ} {i0 : B} (F : Fl cs χ b b' i0)

include hM F in
/-- the coefficients after a flip, from an expansion of the old label in the new cluster -/
theorem sub_x {c : B →₀ ℝ} (hc : c ∈ aPos cs) {η : B → ℝ} {N : B → ℤ} (e : lft χ (num χ (b i0) c) (b i0) = ∑ j, η j • lft χ (N j) (b' j))
    (h : ∀ j, η j ≠ 0 → (levIdx χ c : ℤ) - χ.order ≤ time χ (b' j) (N j) ∧ time χ (b' j) (N j) ≤ levIdx χ c + 1) :
    gc cs χ b' c i0 = gc cs χ b c i0 * η i0 ∧ (η i0 ≠ 0 → tc cs χ (b' i0) c = time χ (b' i0) (N i0)) ∧ ∀ j, j ≠ i0 → gc cs χ b' c j = gc cs χ b c j + gc cs χ b c i0 * η j := by
  have k1 : ∀ j, η j • lft χ (N j) (b' j) = η j • lft χ (num χ (b' j) c) (b' j) := fun j => by
    by_cases hj : η j = 0
    · rw [hj, zero_smul, zero_smul]
    · have h2 := tc_win cs χ hM (mem_ap cs χ F.l' j) hc
      unfold tc at h2
      rw [time_inj cs χ (s := (levIdx χ c : ℤ) - χ.order) (h j hj).1 (by linarith [(h j hj).2]) h2.1 (by linarith [h2.2])]
  have k2 : lft χ 0 c = ∑ j, ((if j = i0 then 0 else gc cs χ b c j) + gc cs χ b c i0 * η j) • lft χ (num χ (b' j) c) (b' j) := by
    simp only [add_smul, Finset.sum_add_distrib, mul_smul]
    rw [← Finset.smul_sum, ← Finset.sum_congr rfl fun j _ => k1 j, ← e, lft0, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0), if_pos rfl, zero_smul, zero_add]
    conv_lhs => rw [gc_spec cs χ hM F.l hc, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    rw [add_comm]; congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj), F.e j (Finset.ne_of_mem_erase hj)]
  have k3 := gc_uniq cs χ hM F.l' hc k2 fun j _ => by rw [time0]; exact tc_win cs χ hM (mem_ap cs χ F.l' j) hc
  refine ⟨by have := (k3 i0).1; rw [if_pos rfl, zero_add] at this; exact this.symm, fun hj => ?_, fun j hj => by have := (k3 j).1; rw [if_neg hj] at this; exact this.symm⟩
  have h2 := tc_win cs χ hM (mem_ap cs χ F.l' i0) hc
  unfold tc at h2 ⊢
  rw [time_inj cs χ (s := (levIdx χ c : ℤ) - χ.order) (h i0 hj).1 (by linarith [(h i0 hj).2]) h2.1 (by linarith [h2.2])]

include hM F in
/-- the old label in terms of the next lift of the new label -/
theorem x_up (p : ℤ) : ∃ (q : ℤ) (κ : B → ℝ) (η : B → ℝ) (N : B → ℤ), time χ (b' i0) q = time χ (b i0) p + dd cs χ (b i0) (b' i0) ∧ κ i0 < 0 ∧ η i0 = (κ i0)⁻¹ ∧ N i0 = q ∧
    (∀ j, η j ≠ 0 → time χ (b i0) p < time χ (b' j) (N j) ∧ time χ (b' j) (N j) ≤ time χ (b' i0) q) ∧ lft χ p (b i0) = ∑ j, η j • lft χ (N j) (b' j) ∧
    (∃ N' : B → ℤ, N' i0 = p ∧ (∀ e, e ≠ i0 → κ e ≠ 0 → time χ (b i0) p < time χ (b e) (N' e) ∧ time χ (b e) (N' e) < time χ (b' i0) q) ∧ lft χ q (b' i0) = ∑ e, κ e • lft χ (N' e) (b e)) := by
  obtain ⟨q, κ, N, h1, h2, h3, h4, h5⟩ := F.ex cs χ hM p
  have hd := F.dd2 cs χ hM
  refine ⟨q, κ, fun j => if j = i0 then (κ i0)⁻¹ else -((κ i0)⁻¹ * κ j), fun j => if j = i0 then q else N j, h1, h2, if_pos rfl, if_pos rfl, fun j hj => ?_, ?_, N, h3, h4, h5⟩
  · beta_reduce at hj ⊢
    by_cases hi : j = i0
    · rw [if_pos hi, hi]; exact ⟨by linarith, le_rfl⟩
    · rw [if_neg hi] at hj ⊢
      have := h4 j hi fun h => hj (by rw [h, mul_zero, neg_zero])
      rw [← F.e j hi]; exact ⟨this.1, this.2.le⟩
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    beta_reduce
    rw [if_pos rfl, if_pos rfl, h5, ← Finset.add_sum_erase _ (fun e => κ e • lft χ (N e) (b e)) (Finset.mem_univ i0), smul_add, smul_smul, inv_mul_cancel₀ h2.ne, one_smul, h3, add_assoc, Finset.smul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_eq_zero, add_zero]
    intro j hj
    have hi := Finset.ne_of_mem_erase hj
    rw [if_neg hi, if_neg hi, ← F.e j hi, neg_smul, smul_smul, add_neg_cancel]

include hM F in
/-- the old label in terms of the lift of the new label before it -/
theorem x_dn (p : ℤ) : ∃ (q : ℤ) (κ : B → ℝ) (N : B → ℤ), time χ (b' i0) q = time χ (b i0) p - (χ.order + 2 - dd cs χ (b i0) (b' i0)) ∧ κ i0 < 0 ∧ N i0 = q ∧
    (∀ e, e ≠ i0 → κ e ≠ 0 → time χ (b' i0) q < time χ (b' e) (N e) ∧ time χ (b' e) (N e) < time χ (b i0) p) ∧ lft χ p (b i0) = ∑ e, κ e • lft χ (N e) (b' e) := by
  obtain ⟨q, -, -, h1, -⟩ := F.ex cs χ hM p
  obtain ⟨p', κ, N, k1, k2, k3, k4, k5⟩ := (F.symm cs χ).ex cs χ hM (q - 1)
  have hd := F.dd2 cs χ hM
  have h2 : time χ (b' i0) (q - 1) = time χ (b' i0) q - (χ.order + 2) := by unfold time; ring
  rw [F.dd_symm cs χ hM, h2, h1] at k1
  have hp : p' = p := time_inj cs χ (v := b i0) (s := time χ (b i0) p) (by linarith) (by linarith [χ.order.cast_nonneg (α := ℤ)]) le_rfl (by linarith [χ.order.cast_nonneg (α := ℤ)])
  subst hp
  exact ⟨q - 1, κ, N, by linarith, k2, k3, k4, k5⟩

include hM F in
/-- **sign of a row, first half** -/
theorem gc_pos {c : B →₀ ℝ} (hc : c ∈ aPos cs) (h : 0 < gc cs χ b c i0) : (levIdx χ c : ℤ) - tc cs χ (b i0) c ≤ dd cs χ (b i0) (b' i0) - 2 := by
  by_contra hn
  have hn := not_le.1 hn
  obtain ⟨q, κ, N, h1, h2, h3, h4, h5⟩ := F.ex cs χ hM (num χ (b i0) c)
  have hd := F.dd2 cs χ hM
  have hw := tc_win cs χ hM (mem_ap cs χ F.l i0) hc
  have h1' : time χ (b' i0) q = tc cs χ (b i0) c + dd cs χ (b i0) (b' i0) := h1
  have hT := (FANTRUNC.unitProof_FANTRUNC B W M cs hM χ b F.l c hc (b' i0) (mem_ap cs χ F.l' i0) 0 q (by rw [time0]; linarith) (by rw [time0]; linarith) (fun j => num χ (b j) c) (gc cs χ b c)
    (fun j => by rw [time0]; exact tc_win cs χ hM (mem_ap cs χ F.l j) hc) (by rw [lft0]; exact gc_spec cs χ hM F.l hc)).2.1
  have hv := exp1_val cs χ hM F.l (b' := b') (by rw [h1]; linarith) (by rw [h1]; linarith) h3 h4 h5
  rw [Finset.sum_eq_single i0, if_pos (by rw [h1]; linarith), ip_symm, hv] at hT
  · nlinarith
  · intro j _ hj
    split_ifs with hlt
    · have h6 := tc_win cs χ hM (mem_ap cs χ F.l j) hc
      unfold tc at h6
      rw [ip_symm, F.e j hj] at *
      rw [cz cs χ hM F.l' (i := i0) (j := j) hlt.le (by linarith), if_neg (Ne.symm hj), mul_zero]
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

include hM F in
/-- **sign of a row, second half** -/
theorem gc_neg {c : B →₀ ℝ} (hc : c ∈ aPos cs) (h : gc cs χ b c i0 < 0) : dd cs χ (b i0) (b' i0) ≤ levIdx χ c - tc cs χ (b i0) c := by
  by_contra hn
  have hn := not_le.1 hn
  have hd := F.dd2 cs χ hM
  have hw := tc_win cs χ hM (mem_ap cs χ F.l i0) hc
  have hle := gc_le cs χ hM F.l hc h.ne
  by_cases h1 : (levIdx χ c : ℤ) - tc cs χ (b i0) c ≤ dd cs χ (b i0) (b' i0) - 2
  · obtain ⟨q, κ, N, k1, k2, k3, k4, k5⟩ := x_dn cs χ hM F (num χ (b i0) c)
    have k1' : time χ (b' i0) q = tc cs χ (b i0) c - (χ.order + 2 - dd cs χ (b i0) (b' i0)) := k1
    have k4' : ∀ e, e ≠ i0 → κ e ≠ 0 → time χ (b' i0) q < time χ (b' e) (N e) ∧ time χ (b' e) (N e) < tc cs χ (b i0) c := k4
    obtain ⟨s1, s2, -⟩ := sub_x cs χ hM F hc k5 fun j hj => by
      by_cases hi : j = i0
      · rw [hi, k3, k1']; constructor <;> linarith
      · have := k4' j hi hj; constructor <;> linarith
    have := gc_pos cs χ hM (F.symm cs χ) hc (by rw [s1]; exact mul_pos_of_neg_of_neg h k2)
    rw [s2 k2.ne, k3, k1', F.dd_symm cs χ hM] at this
    linarith
  · have h2 : tc cs χ (b i0) c + dd cs χ (b i0) (b' i0) = levIdx χ c + 1 := by have := Int.add_one_le_iff.2 (not_le.1 h1); linarith [Int.add_one_le_iff.2 hn]
    obtain ⟨q, κ, η, N, k1, k2, k3, k4, k5, k6, -⟩ := x_up cs χ hM F (num χ (b i0) c)
    have k1' : time χ (b' i0) q = levIdx χ c + 1 := k1.trans h2
    have k5' : ∀ j, η j ≠ 0 → tc cs χ (b i0) c < time χ (b' j) (N j) ∧ time χ (b' j) (N j) ≤ time χ (b' i0) q := k5
    have hη : η i0 ≠ 0 := by rw [k3]; exact inv_ne_zero k2.ne
    obtain ⟨s1, s2, -⟩ := sub_x cs χ hM F hc k6 fun j hj => by have := k5' j hj; constructor <;> linarith
    have := gc_le cs χ hM F.l' hc (j := i0) (by rw [s1]; exact mul_ne_zero h.ne hη)
    rw [s2 hη, k4, k1'] at this
    linarith

variable (z : ℂ) (hz : z ≠ 0)

include hM F hz in
/-- **exclusion**: a negative coefficient excludes the second type -/
theorem excl {d : B → B →₀ ℝ} (hd : Lists χ d) {c : B →₀ ℝ} (hc : c ∈ aPos cs) {k : B} (hk : d k = Rphi χ c) (h : gc cs χ b c i0 < 0) (hL : ∀ r : ℝ, 0 < r → (r : ℂ) * z ^ ((χ.order : ℤ) + 2) ≠ 1) :
    ¬ TI cs χ hM z hd F.l' (b i0) := by
  intro hT
  have hdd := F.dd2 cs χ hM
  have hw := tc_win cs χ hM (mem_ap cs χ F.l i0) hc
  have hn := gc_neg cs χ hM F hc h
  let V : B → ℂ := Pi.single i0 1
  let U : B → ℂ := fun i => fv cs χ hM z F.l' V (d i)
  have hV : (fun j => ev cs χ hM z hd U (b' j)) = V := funext fun j => exch' cs χ hM z hz hd F.l' V j
  have h1 := hT U
  rw [hV] at h1
  -- the value of the old label
  obtain ⟨q, κ', N', k1, k2, k3, k4, k5⟩ := x_dn cs χ hM F (num χ (b i0) c)
  have h2 : ev cs χ hM z F.l' V (b i0) = κ' i0 * z ^ ((χ.order : ℤ) + 2 - dd cs χ (b i0) (b' i0)) := by
    rw [ev_exp cs χ hM z F.l' hz V k5 fun j hj => by
      by_cases hi : j = i0
      · rw [hi, k3, k1]; constructor <;> linarith
      · have := k4 j hi hj; rw [k1] at this; constructor <;> linarith, Finset.sum_eq_single i0]
    · rw [k3, k1]; simp only [V, Pi.single_eq_same, mul_one]; congr 2; ring
    · intro j _ hj; simp [V, hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- two readings of the state at `d k`
  have h3 : fv cs χ hM z F.l (fun j => ev cs χ hM z hd U (b j)) (d k) = fv cs χ hM z F.l' V (d k) := by rw [exch cs χ hM z hz hd F.l U k]
  rw [hk, fv_ev cs χ hM z hz F.l _ hc, fv_ev cs χ hM z hz F.l' _ hc] at h3
  have h4 := mul_left_cancel₀ (neg_ne_zero.2 (zpow_ne_zero _ hz)) h3
  rw [ev_gc cs χ hM z hz F.l _ hc, ev_gc cs χ hM z hz F.l' _ hc, Finset.sum_eq_single i0, Finset.sum_eq_single i0, h1, h2] at h4
  rotate_left
  · intro j _ hj; simp [V, hj]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro j _ hj
    have := congrFun hV j
    beta_reduce at this
    rw [F.e j hj, this]; simp [V, hj]
  · intro h; exact absurd (Finset.mem_univ _) h
  obtain ⟨q2, κ, η, N, l1, l2, l3, l4, l5, l6, -⟩ := x_up cs χ hM F (num χ (b i0) c)
  have l1' : time χ (b' i0) q2 = tc cs χ (b i0) c + dd cs χ (b i0) (b' i0) := l1
  have l5' : ∀ j, η j ≠ 0 → tc cs χ (b i0) c < time χ (b' j) (N j) ∧ time χ (b' j) (N j) ≤ time χ (b' i0) q2 := l5
  have hη : η i0 ≠ 0 := by rw [l3]; exact inv_ne_zero l2.ne
  obtain ⟨s1, s2, -⟩ := sub_x cs χ hM F hc l6 fun j hj => by have := l5' j hj; constructor <;> linarith
  rw [s1, s2 hη, l4, l1', l3] at h4
  simp only [V, Pi.single_eq_same, mul_one] at h4
  refine hL (κ i0 * κ' i0) (mul_pos_of_neg_of_neg l2 k2) ?_
  have hg : (gc cs χ b c i0 : ℂ) ≠ 0 := by exact_mod_cast h.ne
  have hκ : (κ i0 : ℂ) ≠ 0 := by exact_mod_cast l2.ne
  set ε : ℤ := (levIdx χ c : ℤ) - tc cs χ (b i0) c
  set δ := dd cs χ (b i0) (b' i0)
  rw [show (levIdx χ c : ℤ) - (tc cs χ (b i0) c + δ) = ε + -δ by simp only [ε]; ring, zpow_add₀ hz, show (χ.order : ℤ) + 2 - δ = ((χ.order : ℤ) + 2) + -δ by ring, zpow_add₀ hz ((χ.order : ℤ) + 2)] at h4
  have hz1 := zpow_ne_zero ε hz
  have hz2 := zpow_ne_zero (-δ) hz
  push_cast at h4 ⊢
  have h5 : (gc cs χ b c i0 : ℂ) * z ^ ε * z ^ (-δ) * ((κ i0 : ℂ) * (κ' i0 : ℂ) * z ^ ((χ.order : ℤ) + 2)) = (gc cs χ b c i0 : ℂ) * z ^ ε * z ^ (-δ) * 1 := by
    have h6 := congrArg ((κ i0 : ℂ) * ·) h4
    beta_reduce at h6
    have h7 : (κ i0 : ℂ) * (((gc cs χ b c i0 : ℂ) * (κ i0 : ℂ)⁻¹) * (z ^ ε * z ^ (-δ))) = (gc cs χ b c i0 : ℂ) * z ^ ε * z ^ (-δ) * 1 := by field_simp
    rw [← h7, ← h6]; ring
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hg hz1) hz2) h5

include hM F hz in
/-- a positive coefficient excludes the first type -/
theorem excl' {d : B → B →₀ ℝ} (hd : Lists χ d) {c : B →₀ ℝ} (hc : c ∈ aPos cs) {k : B} (hk : d k = Rphi χ c) (h : 0 < gc cs χ b c i0) (hL : ∀ r : ℝ, 0 < r → (r : ℂ) * z ^ ((χ.order : ℤ) + 2) ≠ 1) :
    ¬ TI cs χ hM z hd F.l (b' i0) := by
  have hd2 := F.dd2 cs χ hM
  have hw := tc_win cs χ hM (mem_ap cs χ F.l i0) hc
  have hp := gc_pos cs χ hM F hc h
  have hle := gc_le cs χ hM F.l hc h.ne'
  obtain ⟨q, κ, N, k1, k2, k3, k4, k5⟩ := x_dn cs χ hM F (num χ (b i0) c)
  have k1' : time χ (b' i0) q = tc cs χ (b i0) c - (χ.order + 2 - dd cs χ (b i0) (b' i0)) := k1
  have k4' : ∀ e, e ≠ i0 → κ e ≠ 0 → time χ (b' i0) q < time χ (b' e) (N e) ∧ time χ (b' e) (N e) < tc cs χ (b i0) c := k4
  obtain ⟨s1, s2, -⟩ := sub_x cs χ hM F hc k5 fun j hj => by
    by_cases hi : j = i0
    · rw [hi, k3, k1']; constructor <;> linarith
    · have := k4' j hi hj; constructor <;> linarith
  exact excl cs χ hM (F.symm cs χ) z hz hd hc hk (by rw [s1]; exact mul_neg_of_pos_of_neg h k2) hL

include hM F hz in
/-- **sign coherence of a row** -/
theorem coh {d : B → B →₀ ℝ} (hd : Lists χ d) {c c' : B →₀ ℝ} (hc : c ∈ aPos cs) (hc' : c' ∈ aPos cs) {k k' : B} (hk : d k = Rphi χ c) (hk' : d k' = Rphi χ c') (h : gc cs χ b c i0 < 0)
    (hL : ∀ r : ℝ, 0 < r → (r : ℂ) * z ^ ((χ.order : ℤ) + 2) ≠ 1) : gc cs χ b c' i0 ≤ 0 ∧ TI cs χ hM z hd F.l (b' i0) := by
  have h1 := excl cs χ hM F z hz hd hc hk h hL
  have h2 := (types cs χ hM z hz F hd).resolve_right h1
  exact ⟨not_lt.1 fun h3 => excl' cs χ hM F z hz hd hc' hk' h3 hL h2, h2⟩

end St3

end FANSTART

/-! ## Part 8. A flip of a smaller distance -/

namespace FANSTART

open F1 F16 F74 FANCHAR FANTRUNC FANCUTF FANTWO FANO3 SGAL SGAL.Gal
open HXT41 (levIdx)

section L8
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

include hM in
theorem flip_ex {b : B → B →₀ ℝ} (hb : Lists χ b) (e : B) : ∃ b', Fl cs χ b b' e := by
  obtain ⟨b', h1, h2, h3, h4⟩ := CLJUMP.flip_exists cs χ hM hb e
  exact ⟨b', h1, h2, fun i hi => (h3 i hi).symm, h4.symm⟩

include hM in
/-- two lifts at one time that are different have the pairing 0 -/
theorem orth {v w : B →₀ ℝ} (hv : v ∈ aPos cs) (hw : w ∈ aPos cs) {m n : ℤ} (h : time χ v m = time χ w n) (hne : lft χ m v ≠ lft χ n w) : ip M (lft χ m (xv χ v)) (lft χ n w) = 0 := by
  rw [dl cs χ hM]
  exact (SGINST.gal cs χ hM).wt_orth (mem_Fr cs χ hM hv m) (h ▸ mem_Fr cs χ hM hw n) hne

include hM in
/-- two lifts at one time with a pairing that is not 0 are one lift of one label -/
theorem orth' {v w : B →₀ ℝ} (hv : v ∈ aPos cs) (hw : w ∈ aPos cs) {m n : ℤ} (h : time χ v m = time χ w n) (hne : ip M (lft χ m (xv χ v)) (lft χ n w) ≠ 0) : v = w ∧ m = n ∧ lft χ m v = lft χ n w := by
  have h1 : lft χ m v = lft χ n w := by by_contra hh; exact hne (orth cs χ hM hv hw h hh)
  have h2 := (same cs χ hM hv hw h).1
  subst h2
  refine ⟨?_, rfl, h1⟩
  have h3 := congrArg (lft χ (-m)) h1
  rwa [← lft_add, ← lft_add, neg_add_cancel, lft0, lft0] at h3

variable {b b' : B → B →₀ ℝ} {i0 : B}

/-- the list `b1` contains the old label `x` (index `i1`) and all labels with a coefficient of the flip `y` -/
def Good (b : B → B →₀ ℝ) (i0 : B) (y : B →₀ ℝ) (b1 : B → B →₀ ℝ) (i1 : B) : Prop :=
  Lists χ b1 ∧ b1 i1 = b i0 ∧ ∀ e, e ≠ i0 → gc cs χ b y e ≠ 0 → ∃ j, j ≠ i1 ∧ b1 j = b e

variable (F : Fl cs χ b b' i0)

include hM F in
/-- the expansion of the flip, with the coefficients `gc` -/
theorem Fl.gy (p : ℤ) : ∃ (q : ℤ) (κ : B → ℝ) (N : B → ℤ), time χ (b' i0) q = time χ (b i0) p + dd cs χ (b i0) (b' i0) ∧ κ i0 < 0 ∧ N i0 = p ∧
    (∀ e, e ≠ i0 → κ e ≠ 0 → time χ (b i0) p < time χ (b e) (N e) ∧ time χ (b e) (N e) < time χ (b' i0) q) ∧ lft χ q (b' i0) = ∑ e, κ e • lft χ (N e) (b e) ∧
    (∀ e, κ e = gc cs χ b (b' i0) e) ∧ (levIdx χ (b' i0) : ℤ) - tc cs χ (b i0) (b' i0) = dd cs χ (b i0) (b' i0) := by
  obtain ⟨q, κ, N, h1, h2, h3, h4, h5⟩ := F.ex cs χ hM p
  have hd := F.dd2 cs χ hM
  have hu := gc_uniq cs χ hM F.l (mem_ap cs χ F.l' i0) h5 fun j hj => by
    by_cases hi : j = i0
    · rw [hi, h3, h1]; constructor <;> linarith
    · have := h4 j hi hj; rw [h1] at this ⊢; constructor <;> linarith
  refine ⟨q, κ, N, h1, h2, h3, h4, h5, fun e => (hu e).1, ?_⟩
  rw [← (hu i0).2 h2.ne, h3, h1]; ring

include hM F in
/-- the flip of `x` in a good list is not later than `y` -/
theorem good_le {b1 b1' : B → B →₀ ℝ} {i1 : B} (G : Good cs χ b i0 (b' i0) b1 i1) (F1 : Fl cs χ b1 b1' i1) (h : dd cs χ (b i0) (b' i0) ≤ dd cs χ (b i0) (b1' i1)) : b1' i1 = b' i0 := by
  obtain ⟨-, hx, hB⟩ := G
  obtain ⟨q, κ, N, h1, h2, h3, h4, h5, h6, -⟩ := F.gy cs χ hM 0
  obtain ⟨q1, κ1, N1, k1, k2, k3, k4, k5⟩ := F1.ex cs χ hM 0
  have hd := F.dd2 cs χ hM
  have hd1 := F1.dd2 cs χ hM
  rw [hx] at k1 hd1
  have hv := exp1_val cs χ hM F1.l (b' := b1') (by rw [k1, hx]; linarith) (by rw [k1, hx]; linarith) k3 k4 k5
  rw [hx] at hv
  have e1 : ip M (lft χ q1 (xv χ (b1' i1))) (lft χ q (b' i0)) = κ i0 * κ1 i1 := by
    rw [h5, ip_sum, Finset.sum_eq_single i0]
    · rw [ip_smul, h3, hv]
    · intro e _ he
      by_cases hk : κ e = 0
      · rw [hk, zero_smul]; unfold ip; simp
      · obtain ⟨j, hj, hj2⟩ := hB e he (by rw [← h6]; exact hk)
        have h7 := h4 e he hk
        rw [← hj2, F1.e j hj] at h7 ⊢
        rw [ip_smul, cz cs χ hM F1.l' (i := i1) (j := j) (by rw [k1]; linarith) (by rw [k1]; linarith), if_neg (Ne.symm hj), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpos : 0 < κ i0 * κ1 i1 := mul_pos_of_neg_of_neg h2 k2
  rcases h.eq_or_lt with h7 | h7
  · exact (orth' cs χ hM (mem_ap cs χ F1.l' i1) (mem_ap cs χ F.l' i0) (by rw [k1, h1, h7]) (by rw [e1]; exact hpos.ne')).1
  · have := dl_neg cs χ hM (mem_ap cs χ F1.l' i1) (mem_ap cs χ F.l' i0) (m := q1) (n := q) (by rw [k1, h1]; linarith) (by rw [k1, h1]; linarith)
    linarith

/-- the total time of a list from the label `y` -/
noncomputable def Tt (y : B →₀ ℝ) (b1 : B → B →₀ ℝ) : ℤ := ∑ j, dd cs χ y (b1 j)

include hM F in
theorem good_step (h3 : dd cs χ (b i0) (b' i0) ≥ 3) (hall : ∀ b1 b1' i1, Good cs χ b i0 (b' i0) b1 i1 → Fl cs χ b1 b1' i1 → b1' i1 = b' i0)
    {b1 : B → B →₀ ℝ} {i1 : B} (G : Good cs χ b i0 (b' i0) b1 i1) (hmin : ∀ b2 i2, Good cs χ b i0 (b' i0) b2 i2 → Tt cs χ (b' i0) b1 ≤ Tt cs χ (b' i0) b2) : False := by
  have hord := χ.order.cast_nonneg (α := ℤ)
  obtain ⟨b1', F1⟩ := flip_ex cs χ hM G.1 i1
  have hy := hall _ _ _ G F1
  have hG := G
  obtain ⟨hb1, hx, hB⟩ := G
  have hd := F.dd2 cs χ hM
  obtain ⟨q, κ, N, a1, a2, a3, a4, a5, a6, -⟩ := F.gy cs χ hM 0
  -- the next lift of `x` in the cluster of `y`
  have ht1 : time χ (b1 i1) 1 = time χ (b i0) 0 + (χ.order + 2) := by rw [hx]; unfold time; ring
  obtain ⟨-, κ', N', k1, k2, kw, k4, k5⟩ := exp1 cs χ hM F1.l' F1.l (fun e he => (F1.e e he).symm) F1.x.symm (p := q) (q := 1) (by rw [hy, a1, ht1]; linarith) (by rw [hy, a1, ht1]; linarith)
  -- a positive coefficient
  obtain ⟨e2, he2, hpos⟩ : ∃ e2, e2 ≠ i1 ∧ 0 < κ' e2 := by
    by_contra hcon
    push Not at hcon
    have f1 := dl_pos cs χ hM (mem_ap cs χ F1.l' i1) (mem_ap cs χ F1.l i1) (m := q) (n := 1) (by rw [hy, a1, ht1]; linarith) (by rw [hy, a1, ht1]; linarith)
    rw [k5, ip_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i1), ip_smul, k2, cz cs χ hM F1.l' le_rfl (by linarith), if_pos rfl, mul_one] at f1
    have f2 : ∑ e ∈ Finset.univ.erase i1, ip M (lft χ q (xv χ (b1' i1))) (κ' e • lft χ (N' e) (b1' e)) ≤ 0 := Finset.sum_nonpos fun e he => by
      have hei := Finset.ne_of_mem_erase he
      rw [ip_smul]
      by_cases hk : κ' e = 0
      · rw [hk, zero_mul]
      · obtain ⟨r1, r2⟩ := k4 e hei hk
        exact mul_nonpos_of_nonpos_of_nonneg (hcon e hei) (dl_pos cs χ hM (mem_ap cs χ F1.l' i1) (mem_ap cs χ F1.l' e) r1.le (by rw [ht1] at r2; rw [hy, a1]; linarith))
    linarith
  obtain ⟨r1, r2⟩ := k4 e2 he2 hpos.ne'
  rw [hy, a1] at r1
  rw [ht1] at r2
  have hz : b1' e2 = b1 e2 := (F1.e e2 he2).symm
  -- flip the label with the positive coefficient
  obtain ⟨b2, F2⟩ := flip_ex cs χ hM hb1 e2
  have G2 : Good cs χ b i0 (b' i0) b2 i1 := by
    refine ⟨F2.l', by rw [← F2.e i1 (Ne.symm he2), hx], fun e he hg => ?_⟩
    obtain ⟨j, hj, hj2⟩ := hB e he hg
    refine ⟨j, hj, ?_⟩
    rw [← F2.e j fun h => ?_, hj2]
    subst h
    obtain ⟨u1, u2⟩ := a4 e he (by rw [a6]; exact hg)
    rw [a1] at u2
    rw [hz, hj2] at r1 r2
    have := time_inj cs χ (v := b e) (s := time χ (b i0) 0) (m := N e) (m' := N' j) (by linarith) (by linarith) (by linarith) (by linarith)
    rw [this] at u2; linarith
  obtain ⟨b2', F2'⟩ := flip_ex cs χ hM F2.l' i1
  have hy2 := hall _ _ _ G2 F2'
  have F3 : Fl cs χ b1' b2' e2 := by
    refine ⟨F1.l', F2'.l', fun e he => ?_, ?_⟩
    · by_cases h : e = i1
      · rw [h, hy, hy2]
      · rw [← F1.e e h, ← F2'.e e h, F2.e e he]
    · rw [hz, ← F2'.e e2 he2]; exact F2.x
  -- the lift of the new label is after the old one
  have hm := hmin b2 i1 G2
  unfold Tt at hm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e2), ← Finset.add_sum_erase _ (fun j => dd cs χ (b' i0) (b2 j)) (Finset.mem_univ e2), Finset.sum_congr rfl fun j hj => by rw [F2.e j (Finset.ne_of_mem_erase hj)], add_le_add_iff_right] at hm
  obtain ⟨w, w1, w2⟩ := winnum cs χ hM F3.l' (time χ (b' i0) q) e2
  have ddt : ∀ {β : B →₀ ℝ} {m : ℤ}, time χ (b' i0) q ≤ time χ β m → time χ β m ≤ time χ (b' i0) q + χ.order + 1 → dd cs χ (b' i0) β = time χ β m - time χ (b' i0) q := fun {β m} h1 h2 => by
    rw [← tau_eq cs χ h1 h2]; unfold dd time
    rw [show (levIdx χ β : ℤ) - (levIdx χ (b' i0) + q * (χ.order + 2)) = (levIdx χ β - levIdx χ (b' i0)) - q * ((χ.order : ℤ) + 2) by ring, Int.sub_mul_emod_self_right]
  have hf : b2' e2 = b2 e2 := (F2'.e e2 he2).symm
  rw [ddt (β := b2 e2) (m := w) (by rw [← hf]; exact w1) (by rw [← hf]; exact w2), ddt (β := b1 e2) (m := N' e2) (by rw [← hz, a1]; linarith) (by rw [← hz, a1]; linarith), ← hf, ← hz] at hm
  have hm' : time χ (b1' e2) (N' e2) ≤ time χ (b2' e2) w := by linarith
  obtain ⟨⟨d1, d2⟩, κ2, N2, c1, c2, -, c4, c5⟩ := exp1 cs χ hM F3.l F3.l' F3.e F3.x hm' (by rw [a1] at w2; linarith)
  have hv := exp1_val cs χ hM F3.l (b' := b2') hm' d2 c2 c4 c5
  have hneg : κ' e2 * κ2 e2 < 0 := mul_neg_of_pos_of_neg hpos c1
  -- all the other pairings are 0
  have zer : ∀ e, e ≠ e2 → κ' e ≠ 0 → time χ (b1' e) (N' e) ≤ time χ (b2' e2) w → ip M (lft χ w (xv χ (b2' e2))) (lft χ (N' e) (b1' e)) = 0 := fun e he hk hle => by
    have hlow : time χ (b' i0) q ≤ time χ (b1' e) (N' e) := by
      by_cases h : e = i1
      · rw [h, k2, hy]
      · have := (k4 e h hk).1; rw [hy] at this; exact this.le
    rw [F3.e e he] at hle hlow ⊢
    rw [cz cs χ hM F3.l' hle (by linarith), if_neg (Ne.symm he)]
  by_cases hlt : time χ (b2' e2) w < time χ (b1 i1) 1
  · have T := (FANTRUNC.unitProof_FANTRUNC B W M cs hM χ b1' F1.l' (b1 i1) (mem_ap cs χ F1.l i1) (b2' e2) (mem_ap cs χ F3.l' e2) 1 w (by linarith) (by rw [ht1]; linarith) N' κ' kw k5).2.1
    rw [Finset.sum_eq_single e2] at T
    · rw [if_pos (by linarith), ip_symm, hv] at T; linarith
    · intro j _ hj
      split_ifs with h
      · by_cases hk : κ' j = 0
        · rw [hk, zero_mul]
        · rw [ip_symm, zer j hj hk h.le, mul_zero]
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hlt := not_lt.1 hlt
    have T : ip M (lft χ w (xv χ (b2' e2))) (lft χ 1 (b1 i1)) = κ' e2 * κ2 e2 := by
      rw [k5, ip_sum, Finset.sum_eq_single e2]
      · rw [ip_smul, hv]
      · intro j _ hj
        by_cases hk : κ' j = 0
        · rw [hk, zero_smul]; unfold ip; simp
        · rw [ip_smul, zer j hj hk ?_, mul_zero]
          by_cases hj1 : j = i1
          · rw [hj1, k2, hy]; exact w1
          · linarith [(k4 j hj1 hk).2]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hx2 : b1 i1 = b2 i1 := F2.e i1 (Ne.symm he2)
    rw [hf, hx2, cz cs χ hM F2.l' (i := e2) (j := i1) (by rw [← hx2, ← hf]; exact hlt) (by rw [← hx2, ← hf, ht1]; rw [a1] at w2; linarith), if_neg he2] at T
    linarith

include hM F in
/-- **a smaller angle** -/
theorem lem8 (h3 : dd cs χ (b i0) (b' i0) ≥ 3) : ∃ b1 b1' i1, Good cs χ b i0 (b' i0) b1 i1 ∧ Fl cs χ b1 b1' i1 ∧ dd cs χ (b i0) (b1' i1) < dd cs χ (b i0) (b' i0) := by
  classical
  by_contra hcon
  push Not at hcon
  have hall : ∀ b1 b1' i1, Good cs χ b i0 (b' i0) b1 i1 → Fl cs χ b1 b1' i1 → b1' i1 = b' i0 := fun b1 b1' i1 G F1 => good_le cs χ hM F G F1 (hcon b1 b1' i1 G F1)
  have G0 : Good cs χ b i0 (b' i0) b i0 := ⟨F.l, rfl, fun e he _ => ⟨e, he, rfl⟩⟩
  -- a good list with the least total time
  have hnn : ∀ b1, 0 ≤ Tt cs χ (b' i0) b1 := fun b1 => Finset.sum_nonneg fun j _ => Int.emod_nonneg _ (by positivity)
  obtain ⟨n0, ⟨b1, i1, G, hn⟩, hmin⟩ := Int.exists_least_of_bdd (P := fun n => ∃ b1 i1, Good cs χ b i0 (b' i0) b1 i1 ∧ Tt cs χ (b' i0) b1 = n) ⟨0, fun n ⟨b1, _, _, h⟩ => h ▸ hnn b1⟩ ⟨_, b, i0, G0, rfl⟩
  exact good_step cs χ hM F h3 hall G fun b2 i2 G2 => by rw [hn]; exact hmin _ ⟨b2, i2, G2, rfl⟩

end L8

end FANSTART

/-! ## Part 9. The walls of the distance h and 2 -/

namespace FANSTART

open F1 F16 F74 FANCHAR FANTRUNC FANCUTF FANTWO FANO3 SGAL SGAL.Gal
open HXT41 (levIdx)

/-- the two numbers of an angle: `z = e^(iφ)`, `κ = i e^(-ihφ/2)` -/
structure Ang (h : ℕ) (z κ : ℂ) : Prop where
  hz : z ≠ 0
  kk : κ * κ = -z ^ (-(h : ℤ))
  kim : ∀ ε : ℤ, 0 ≤ ε → ε ≤ h → 0 < (κ * z ^ ε).im
  zim : ∀ n : ℤ, 1 ≤ n → n ≤ h → 0 < (z ^ n).im
  zim' : ∀ n : ℤ, 1 ≤ n → n ≤ h → (z ^ (-n)).im < 0
  hL : ∀ r : ℝ, 0 < r → (r : ℂ) * z ^ ((h : ℤ) + 2) ≠ 1
  re0 : 0 ≤ κ.re
  re1 : κ.re < 1
  kinv : κ + κ⁻¹ = 2 * (κ.re : ℂ)

theorem Ang.k0 {h : ℕ} {z κ : ℂ} (A : Ang h z κ) : κ ≠ 0 := by
  intro h0; have := A.kim 0 le_rfl (by positivity); rw [h0] at this; simp at this

section Cl
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

include hM in
/-- each list is the image under `R` of a list -/
theorem lists_R_inv {a : B → B →₀ ℝ} (ha : Lists χ a) : ∃ c, Lists χ c ∧ ∀ k, Rphi χ (c k) = a k := by
  have hbij := F47.Shared.rphi_bijOn cs χ
  have hmem : ∀ j, a j ∈ aPos cs := mem_ap cs χ ha
  choose c hc1 hc2 using fun j => hbij.surjOn (hmem j)
  have hc1 : ∀ j, c j ∈ aPos cs := hc1
  have hc2 : ∀ j, Rphi χ (c j) = a j := hc2
  have hinj : Function.Injective c := fun i j h => ha.1 (by rw [← hc2 i, ← hc2 j, h])
  refine ⟨c, ⟨hinj, (F76.OneSheet.isCluster_iff cs χ _).mpr ⟨?_, by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]⟩⟩, hc2⟩
  have hg := ha.2.1
  rw [F44.Bridge.mem_gammaC_iff] at hg ⊢
  refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx; exact hc1 j
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hy
    have hij : c i ≠ c j := hxy
    have hij' : a i ≠ a j := fun h => hij (by rw [ha.1 h])
    refine (F44.Bridge.compat_rphi cs hM χ (hc1 i) (hc1 j) hij).1 ?_
    rw [hc2, hc2]
    exact hg.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)) hij'

variable (z κ : ℂ) (Hl : (B →₀ ℝ) → ℝ)

/-- the state `w` on the fixed cluster `a` has the heights `Hl` at the fixed copy -/
def Nm (a : B → B →₀ ℝ) (w : B → ℂ) : Prop := ∀ i, (κ⁻¹ * w i).re = Hl (a i)

/-- weak convexity of all stars -/
def Wk (hM : IsIrreducible M) : Prop := ∀ (a : B → B →₀ ℝ) (ha : Lists χ a) (w : B → ℂ), Nm κ Hl a w → ∀ b, Lists χ b → (∀ j, (ev cs χ hM z ha w (b j)).re = Hl (b j)) → ∀ c ∈ aPos cs, (ev cs χ hM z ha w c).re ≤ Hl c

/-- the cones of each star cover the space -/
def Cv : Prop := ∀ (b : B → B →₀ ℝ), Lists χ b → ∀ y : B → ℝ, ∃ c, Lists χ c ∧ ∃ d : B → ℝ, (∀ k, 0 ≤ d k) ∧ ∀ i, y i = ∑ k, d k * (gc cs χ b (c k) i * (κ * z ^ ((levIdx χ (c k) : ℤ) - tc cs χ (b i) (c k))).im)

/-- no cone of a star degenerates -/
def Nd (hM : IsIrreducible M) : Prop := ∀ (a : B → B →₀ ℝ) (ha : Lists χ a) (b : B → B →₀ ℝ), Lists χ b → ∃ w, Nm κ Hl a w ∧ ∀ j, (ev cs χ hM z ha w (b j)).re = Hl (b j)

/-- the row condition: a flip at the time distance 2 is not flat -/
def Row (hM : IsIrreducible M) : Prop := ∀ (b b' : B → B →₀ ℝ) (i0 : B) (F : Fl cs χ b b' i0), dd cs χ (b i0) (b' i0) = 2 → ∀ μ : B → ℂ, (∀ j, (μ j).re = Hl (b j)) →
  (∀ c ∈ aPos cs, (κ * ev cs χ hM z F.l μ c).re ≤ Hl c) → (μ i0 + ev cs χ hM z F.l μ (b' i0)).re < 2 * Hl (b i0)

variable {z κ Hl} (A : Ang χ.order z κ)

include A in
theorem ev_smul {b : B → B →₀ ℝ} (hb : Lists χ b) (r : ℂ) (w : B → ℂ) {c : B →₀ ℝ} (hc : c ∈ aPos cs) : ev cs χ hM z hb (fun j => r * w j) c = r * ev cs χ hM z hb w c := by
  rw [ev_gc cs χ hM z A.hz hb _ hc, ev_gc cs χ hM z A.hz hb _ hc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

variable (h0 : ∀ c ∈ aPos cs, 0 < Hl c) (hR : ∀ c ∈ aPos cs, Hl (Rphi χ c) = Hl c)

include A hM in
/-- `κ⁻¹` times the forward value of `R c` is `κ` times the backward value of `c` -/
theorem kfv {b : B → B →₀ ℝ} (hb : Lists χ b) (w : B → ℂ) {c : B →₀ ℝ} (hc : c ∈ aPos cs) : κ⁻¹ * fv cs χ hM z hb w (Rphi χ c) = κ * ev cs χ hM z hb w c := by
  rw [fv_ev cs χ hM z A.hz hb w hc, ← A.kk]
  have := A.k0
  field_simp

include A hR hM in
/-- the forward reading of a state is weakly convex -/
theorem fwk (K : Wk cs χ z κ Hl hM) {a : B → B →₀ ℝ} (ha : Lists χ a) {w : B → ℂ} (hw : Nm κ Hl a w) {b : B → B →₀ ℝ} (hb : Lists χ b) (ht : ∀ j, (ev cs χ hM z ha w (b j)).re = Hl (b j)) {c : B →₀ ℝ} (hc : c ∈ aPos cs) :
    (κ * ev cs χ hM z hb (fun j => ev cs χ hM z ha w (b j)) c).re ≤ Hl c := by
  obtain ⟨c3, hc3, e3⟩ := lists_R_inv cs χ hM ha
  have h1 := K b hb (fun j => κ * ev cs χ hM z ha w (b j)) (fun j => by rw [inv_mul_cancel_left₀ A.k0]; exact ht j) c3 hc3 (fun k => by
    rw [ev_smul cs χ hM A hb _ _ (mem_ap cs χ hc3 k), ← kfv cs χ hM A hb _ (mem_ap cs χ hc3 k), e3, exch cs χ hM z A.hz ha hb w k, hw k, ← e3, hR _ (mem_ap cs χ hc3 k)]) c hc
  rwa [ev_smul cs χ hM A hb _ _ hc] at h1

include A h0 hR hM in
/-- a flat flip at the time distance `h` is impossible -/
theorem case_h (K : Wk cs χ z κ Hl hM) {a : B → B →₀ ℝ} (ha : Lists χ a) {w : B → ℂ} (hw : Nm κ Hl a w) {b b' : B → B →₀ ℝ} {i0 : B} (F : Fl cs χ b b' i0) (ht : ∀ j, (ev cs χ hM z ha w (b j)).re = Hl (b j))
    (hy : (ev cs χ hM z ha w (b' i0)).re = Hl (b' i0)) (hT : ev cs χ hM z ha w (b' i0) = ev cs χ hM z F.l (fun j => ev cs χ hM z ha w (b j)) (b' i0)) (hd : dd cs χ (b i0) (b' i0) = χ.order) : False := by
  have hx := mem_ap cs χ F.l i0
  have hy' := mem_ap cs χ F.l' i0
  obtain ⟨q, κ1, N, h1, h2, h3, h4, h5⟩ := F.ex cs χ hM 0
  have hd2 := F.dd2 cs χ hM
  have hv := exp1_val cs χ hM F.l (b' := b') (by rw [h1]; linarith) (by rw [h1]; linarith) h3 h4 h5
  obtain ⟨n1, n2⟩ := num_R cs χ hM hy'
  have hRy : Rphi χ (b' i0) ∈ aPos cs := (F47.Shared.rphi_bijOn cs χ).mapsTo hy'
  set ν := num χ (Rphi χ (b' i0)) (b' i0)
  have e1 : lft χ (ν + q) (Rphi χ (b' i0)) = -lft χ q (b' i0) := by rw [add_comm, lft_add, n1]; exact map_neg (FANFLIP.lf cs χ q) _
  have e2 : lft χ (ν + q) (xv χ (Rphi χ (b' i0))) = -lft χ q (xv χ (b' i0)) := by rw [lX cs χ hM, e1, map_neg, ← lX cs χ hM]
  have e3 : time χ (Rphi χ (b' i0)) (ν + q) = time χ (b i0) 0 := by
    have : time χ (Rphi χ (b' i0)) (ν + q) = time χ (Rphi χ (b' i0)) ν + q * (χ.order + 2) := by unfold time; ring
    rw [this, n2]
    have : time χ (b' i0) q = levIdx χ (b' i0) + q * (χ.order + 2) := rfl
    rw [hd] at h1; linarith
  obtain ⟨g1, g2, g3⟩ := orth' cs χ hM hRy hx e3 (by
    rw [e2]; have : ip M (-lft χ q (xv χ (b' i0))) (lft χ 0 (b i0)) = -ip M (lft χ q (xv χ (b' i0))) (lft χ 0 (b i0)) := by unfold ip; rw [map_neg, LinearMap.neg_apply]; ring
    rw [this, hv]; linarith)
  have hH : Hl (b' i0) = Hl (b i0) := by rw [← g1, hR _ hy']
  have e4 : lft χ q (b' i0) = ∑ e, (if e = i0 then (-1 : ℝ) else 0) • lft χ 0 (b e) := by
    rw [e1] at g3
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← g3]; simp
  have hord := χ.order.cast_nonneg (α := ℤ)
  set μ : B → ℂ := fun j => ev cs χ hM z ha w (b j)
  have e5 : ev cs χ hM z F.l μ (b' i0) = -(z ^ (χ.order : ℤ) * μ i0) := by
    rw [ev_exp cs χ hM z F.l A.hz μ e4 (N := fun _ => 0) (fun j hj => by
      have : j = i0 := by by_contra h; exact hj (if_neg h)
      subst this; rw [h1, hd]; constructor <;> linarith), Finset.sum_eq_single i0]
    · rw [h1, hd]; simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have e6 := fwk cs χ hM A hR K ha hw F.l ht hy'
  have hk := A.k0
  have hzz : z ^ (χ.order : ℤ) = -(κ⁻¹ * κ⁻¹) := by
    have h7 := A.kk
    rw [zpow_neg] at h7
    have h8 : z ^ (χ.order : ℤ) ≠ 0 := zpow_ne_zero _ A.hz
    have h9 : κ * κ * z ^ (χ.order : ℤ) = -1 := by rw [h7]; field_simp
    field_simp
    linear_combination h9
  change (κ * ev cs χ hM z F.l μ (b' i0)).re ≤ _ at e6
  rw [e5, hzz] at e6
  have e7 : κ * -(-(κ⁻¹ * κ⁻¹) * μ i0) = κ⁻¹ * μ i0 := by field_simp
  rw [e7, hH] at e6
  have hμ : (μ i0).re = Hl (b i0) := ht i0
  have e8 : (ev cs χ hM z F.l μ (b' i0)).re = Hl (b i0) := by rw [← hH, ← hy, hT]
  rw [e5, hzz] at e8
  have e9 : μ i0 + -(-(κ⁻¹ * κ⁻¹) * μ i0) = (κ + κ⁻¹) * (κ⁻¹ * μ i0) := by field_simp
  have e10 := congrArg Complex.re e9
  rw [A.kinv, Complex.add_re, e8, hμ, show (2 * (κ.re : ℂ)) = ((2 * κ.re : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul] at e10
  have hp := h0 _ hx
  nlinarith [mul_le_mul_of_nonneg_left e6 A.re0, mul_lt_mul_of_pos_right A.re1 hp]

include A h0 hR hM in
/-- a flat flip at the time distance 2 is impossible -/
theorem case_2 (K : Wk cs χ z κ Hl hM) (R : Row cs χ z κ Hl hM) {a : B → B →₀ ℝ} (ha : Lists χ a) {w : B → ℂ} (hw : Nm κ Hl a w) {b b' : B → B →₀ ℝ} {i0 : B} (F : Fl cs χ b b' i0) (ht : ∀ j, (ev cs χ hM z ha w (b j)).re = Hl (b j))
    (hy : (ev cs χ hM z ha w (b' i0)).re = Hl (b' i0)) (hT : ev cs χ hM z ha w (b' i0) = ev cs χ hM z F.l (fun j => ev cs χ hM z ha w (b j)) (b' i0)) (hd : dd cs χ (b i0) (b' i0) = 2) : False := by
  have hx := mem_ap cs χ F.l i0
  have hy' := mem_ap cs χ F.l' i0
  obtain ⟨q, κ1, N, h1, h2, h3, h4, h5⟩ := F.ex cs χ hM 0
  have hd2 := F.dd2 cs χ hM
  have hv := exp1_val cs χ hM F.l (b' := b') (by rw [h1]; linarith) (by rw [h1]; linarith) h3 h4 h5
  obtain ⟨n1, n2⟩ := num_R cs χ hM hx
  have hRx : Rphi χ (b i0) ∈ aPos cs := (F47.Shared.rphi_bijOn cs χ).mapsTo hx
  set ν := num χ (Rphi χ (b i0)) (b i0)
  have e3 : time χ (b' i0) q = time χ (Rphi χ (b i0)) (ν + 1) := by rw [time_succ, n2, h1, hd, time0]; ring
  obtain ⟨s1, s2⟩ := same cs χ hM hy' hRx e3
  have hyR : b' i0 = Rphi χ (b i0) := by
    by_contra hne
    have h6 := s2 hne
    have e1 : lft χ (ν + 1) (Rphi χ (b i0)) = -lft χ 1 (b i0) := by rw [add_comm, lft_add, n1]; exact map_neg (FANFLIP.lf cs χ 1) _
    have e4 : ip M (lft χ (q + 1) (xv χ (b' i0))) (lft χ 1 (b i0)) = ip M (lft χ q (xv χ (b' i0))) (lft χ 0 (b i0)) := by
      rw [add_comm q 1, lft_add, lft0]
      unfold lft
      simp only [zpow_one]
      unfold ip
      simp only [map_smul, LinearMap.smul_apply, F16.Glue.geometricForm_geometricRepresentation, smul_eq_mul]; ring
    rw [e1, show ip M (lft χ (q + 1) (xv χ (b' i0))) (-lft χ 1 (b i0)) = -ip M (lft χ (q + 1) (xv χ (b' i0))) (lft χ 1 (b i0)) by unfold ip; rw [map_neg]; ring, e4, hv] at h6
    linarith
  have hH : Hl (b' i0) = Hl (b i0) := by rw [hyR, hR _ hx]
  have := R b b' i0 F hd (fun j => ev cs χ hM z ha w (b j)) ht fun c hc => fwk cs χ hM A hR K ha hw F.l ht hc
  beta_reduce at this
  rw [← hT, Complex.add_re, ht i0, hy, hH] at this
  linarith

include A hM in
/-- the values at the flip from the cover: evaluation of the relation on a state -/
theorem crev {b : B → B →₀ ℝ} (hb : Lists χ b) {y : B →₀ ℝ} (hy : y ∈ aPos cs) {c : B → B →₀ ℝ} (hc : Lists χ c) {α d : B → ℝ}
    (hr : ∀ i, (gc cs χ b y i : ℂ) * z ^ ((levIdx χ y : ℤ) - tc cs χ (b i) y) = α i + ∑ k, (d k : ℂ) * ((gc cs χ b (c k) i : ℂ) * (κ * z ^ ((levIdx χ (c k) : ℤ) - tc cs χ (b i) (c k))))) (μ : B → ℂ) :
    ev cs χ hM z hb μ y = ∑ i, (α i : ℂ) * μ i + ∑ k, (d k : ℂ) * (κ * ev cs χ hM z hb μ (c k)) := by
  rw [ev_gc cs χ hM z A.hz hb _ hy]
  have h1 : ∀ i, (gc cs χ b y i : ℂ) * (z ^ ((levIdx χ y : ℤ) - tc cs χ (b i) y) * μ i) = (α i : ℂ) * μ i + ∑ k, (d k : ℂ) * ((gc cs χ b (c k) i : ℂ) * (κ * z ^ ((levIdx χ (c k) : ℤ) - tc cs χ (b i) (c k)))) * μ i := fun i => by
    rw [← mul_assoc, hr i, add_mul, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ev_gc cs χ hM z A.hz hb _ (mem_ap cs χ hc k), Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end Cl

end FANSTART

/-! ## Part 10. No wall is flat -/

namespace FANSTART

open F1 F16 F74 FANCHAR FANTRUNC FANCUTF FANTWO FANO3 SGAL SGAL.Gal
open HXT41 (levIdx)

section Cl2
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)
variable {z κ : ℂ} {Hl : (B →₀ ℝ) → ℝ} (A : Ang χ.order z κ)
variable (h0 : ∀ c ∈ aPos cs, 0 < Hl c) (hR : ∀ c ∈ aPos cs, Hl (Rphi χ c) = Hl c)

/-- a flat wall of the first type with the time distance `n` -/
def Flat (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M) (z κ : ℂ) (Hl : (B →₀ ℝ) → ℝ) (n : ℤ) : Prop :=
  ∃ (a : B → B →₀ ℝ) (ha : Lists χ a) (w : B → ℂ) (b b' : B → B →₀ ℝ) (i0 : B) (F : Fl cs χ b b' i0), Nm κ Hl a w ∧ (∀ j, (ev cs χ hM z ha w (b j)).re = Hl (b j)) ∧
    (ev cs χ hM z ha w (b' i0)).re = Hl (b' i0) ∧ ev cs χ hM z ha w (b' i0) = ev cs χ hM z F.l (fun j => ev cs χ hM z ha w (b j)) (b' i0) ∧ dd cs χ (b i0) (b' i0) = n

include A hM in
theorem gim {b : B → B →₀ ℝ} (hb : Lists χ b) {c : B →₀ ℝ} (hc : c ∈ aPos cs) {j : B} (h : gc cs χ b c j ≠ 0) : 0 < (κ * z ^ ((levIdx χ c : ℤ) - tc cs χ (b j) c)).im :=
  A.kim _ (by linarith [gc_le cs χ hM hb hc h]) (by linarith [(tc_win cs χ hM (mem_ap cs χ hb j) hc).1])

include A h0 hR hM in
/-- **the closed step**: a flat wall with a time distance from 3 to `h - 1` gives a flat wall with a smaller distance -/
theorem step_mid (K : Wk cs χ z κ Hl hM) (Kc : Cv cs χ z κ) (Kd : Nd cs χ z κ Hl hM) {n : ℤ} (h3 : 3 ≤ n) (hn : n ≤ χ.order - 1) (hF : Flat cs χ hM z κ Hl n) : ∃ m, 2 ≤ m ∧ m < n ∧ Flat cs χ hM z κ Hl m := by
  classical
  obtain ⟨a, ha, w, b, b', i0, F, hw, ht, hy, hT, hd⟩ := hF
  have hya := mem_ap cs χ F.l' i0
  obtain ⟨q, κ1, N, f1, f2, f3, f4, f5, f6, f7⟩ := F.gy cs χ hM 0
  have hg0 : gc cs χ b (b' i0) i0 < 0 := by rw [← f6]; exact f2
  rw [hd] at f7
  -- the cover
  obtain ⟨c2, hc2, d, d0, hd1⟩ := Kc b F.l fun i => ((gc cs χ b (b' i0) i : ℂ) * z ^ ((levIdx χ (b' i0) : ℤ) - tc cs χ (b i) (b' i0))).im
  let α : B → ℝ := fun i => ((gc cs χ b (b' i0) i : ℂ) * z ^ ((levIdx χ (b' i0) : ℤ) - tc cs χ (b i) (b' i0))).re - ∑ k, d k * (gc cs χ b (c2 k) i * (κ * z ^ ((levIdx χ (c2 k) : ℤ) - tc cs χ (b i) (c2 k))).re)
  have hr : ∀ i, (gc cs χ b (b' i0) i : ℂ) * z ^ ((levIdx χ (b' i0) : ℤ) - tc cs χ (b i) (b' i0)) = α i + ∑ k, (d k : ℂ) * ((gc cs χ b (c2 k) i : ℂ) * (κ * z ^ ((levIdx χ (c2 k) : ℤ) - tc cs χ (b i) (c2 k)))) := fun i => by
    apply Complex.ext
    · rw [Complex.add_re, Complex.ofReal_re, Complex.re_sum]
      simp only [Complex.re_ofReal_mul, α]; ring
    · rw [Complex.add_im, Complex.ofReal_im, Complex.im_sum, zero_add]
      simp only [Complex.im_ofReal_mul]
      have := hd1 i
      simp only [Complex.im_ofReal_mul] at this
      exact this
  let a2 : B → B →₀ ℝ := fun k => Rphi χ (c2 k)
  have ha2 : Lists χ a2 := lists_R cs χ hM hc2
  have hcm := fun k => mem_ap cs χ hc2 k
  -- the row of `x`
  have row1 : ∑ k, d k * (gc cs χ b (c2 k) i0 * (κ * z ^ ((levIdx χ (c2 k) : ℤ) - tc cs χ (b i0) (c2 k))).im) < 0 := by
    rw [← hd1 i0, f7, Complex.im_ofReal_mul]
    exact mul_neg_of_neg_of_pos hg0 (A.zim _ (by linarith) (by linarith))
  obtain ⟨k0, hk0, hk1⟩ : ∃ k, 0 < d k ∧ gc cs χ b (c2 k) i0 < 0 := by
    by_contra hcon
    push Not at hcon
    refine absurd row1 (not_lt.2 (Finset.sum_nonneg fun k _ => ?_))
    rcases (d0 k).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · by_cases hg : gc cs χ b (c2 k) i0 = 0
      · rw [hg]; simp
      · exact mul_nonneg h.le (mul_nonneg (hcon k h) (gim cs χ hM A F.l (hcm k) hg).le)
  have hco := fun k => coh cs χ hM F z A.hz ha2 (hcm k0) (hcm k) (k := k0) (k' := k) rfl rfl hk1 A.hL
  have hT1 := (hco k0).2
  -- the coefficient of `x`
  have hα : α i0 < 0 := by
    have e1 := congrArg (fun u => (u * z ^ (-n)).im) (hr i0)
    beta_reduce at e1
    rw [f7, mul_assoc, ← zpow_add₀ A.hz, add_neg_cancel, zpow_zero, mul_one, Complex.ofReal_im, add_mul, Complex.add_im, Complex.im_ofReal_mul, Finset.sum_mul, Complex.im_sum] at e1
    have e2 : ∑ k, ((d k : ℂ) * ((gc cs χ b (c2 k) i0 : ℂ) * (κ * z ^ ((levIdx χ (c2 k) : ℤ) - tc cs χ (b i0) (c2 k)))) * z ^ (-n)).im < 0 := by
      have e3 : ∀ k, ((d k : ℂ) * ((gc cs χ b (c2 k) i0 : ℂ) * (κ * z ^ ((levIdx χ (c2 k) : ℤ) - tc cs χ (b i0) (c2 k)))) * z ^ (-n)).im = d k * (gc cs χ b (c2 k) i0 * (κ * z ^ ((levIdx χ (c2 k) : ℤ) - tc cs χ (b i0) (c2 k) - n)).im) := fun k => by
        rw [← Complex.im_ofReal_mul, ← Complex.im_ofReal_mul]; congr 1
        rw [sub_eq_add_neg _ n, zpow_add₀ A.hz _ (-n)]; ring
      have e4 : ∀ k, gc cs χ b (c2 k) i0 < 0 → 0 < (κ * z ^ ((levIdx χ (c2 k) : ℤ) - tc cs χ (b i0) (c2 k) - n)).im := fun k hk => by
        have := gc_neg cs χ hM F (hcm k) hk
        rw [hd] at this
        exact A.kim _ (by linarith) (by linarith [(tc_win cs χ hM (mem_ap cs χ F.l i0) (hcm k)).1])
      simp only [e3]
      refine Finset.sum_neg' (fun k _ => ?_) ⟨k0, Finset.mem_univ _, mul_neg_of_pos_of_neg hk0 (mul_neg_of_neg_of_pos hk1 (e4 k0 hk1))⟩
      rcases (hco k).1.eq_or_lt with h | h
      · rw [h]; simp
      · exact mul_nonpos_of_nonneg_of_nonpos (d0 k) (mul_neg_of_neg_of_pos h (e4 k h)).le
    have e5 := A.zim' n (by linarith) (by linarith)
    by_contra hcon
    have := mul_nonpos_of_nonneg_of_nonpos (not_lt.1 hcon) e5.le
    linarith
  -- the other rows
  have oth : ∀ e, e ≠ i0 → gc cs χ b (b' i0) e = 0 → (∀ k, 0 < d k → gc cs χ b (c2 k) e = 0) ∧ α e = 0 := fun e he hg => by
    obtain ⟨b3, F3⟩ := flip_ex cs χ hM F.l e
    have e1 := hd1 e
    rw [hg] at e1
    simp only [Complex.ofReal_zero, zero_mul, Complex.zero_im] at e1
    have key : ∀ k, d k * (gc cs χ b (c2 k) e * (κ * z ^ ((levIdx χ (c2 k) : ℤ) - tc cs χ (b e) (c2 k))).im) = 0 := by
      by_cases hneg : ∃ k', gc cs χ b (c2 k') e < 0
      · obtain ⟨k', hk'⟩ := hneg
        have h5 : ∀ k ∈ Finset.univ, 0 ≤ -(d k * (gc cs χ b (c2 k) e * (κ * z ^ ((levIdx χ (c2 k) : ℤ) - tc cs χ (b e) (c2 k))).im)) := fun k _ => by
          rcases (coh cs χ hM F3 z A.hz ha2 (hcm k') (hcm k) (k := k') (k' := k) rfl rfl hk' A.hL).1.eq_or_lt with h | h
          · rw [h]; simp
          · exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (d0 k) (mul_neg_of_neg_of_pos h (gim cs χ hM A F.l (hcm k) h.ne)).le)
        have h6 := (Finset.sum_eq_zero_iff_of_nonneg h5).1 (by rw [Finset.sum_neg_distrib, ← e1, neg_zero])
        exact fun k => neg_eq_zero.1 (h6 k (Finset.mem_univ k))
      · push Not at hneg
        have h5 : ∀ k ∈ Finset.univ, 0 ≤ d k * (gc cs χ b (c2 k) e * (κ * z ^ ((levIdx χ (c2 k) : ℤ) - tc cs χ (b e) (c2 k))).im) := fun k _ => by
          rcases (hneg k).eq_or_lt with h | h
          · rw [← h]; simp
          · exact mul_nonneg (d0 k) (mul_pos h (gim cs χ hM A F.l (hcm k) h.ne')).le
        have h6 := (Finset.sum_eq_zero_iff_of_nonneg h5).1 e1.symm
        exact fun k => h6 k (Finset.mem_univ k)
    have k2 : ∀ k, 0 < d k → gc cs χ b (c2 k) e = 0 := fun k hk => by
      by_contra h
      exact mul_ne_zero hk.ne' (mul_ne_zero h (gim cs χ hM A F.l (hcm k) h).ne') (key k)
    refine ⟨k2, ?_⟩
    simp only [α, hg]
    rw [Finset.sum_eq_zero]
    · simp
    · intro k _
      rcases (d0 k).eq_or_lt with h | h
      · rw [← h, zero_mul]
      · rw [k2 k h]; simp
  have hcr := crev cs χ hM A F.l hya hc2 hr
  -- the sum of the heights
  have h33 : Hl (b' i0) = ∑ i, α i * Hl (b i) + ∑ k, d k * Hl (c2 k) := by
    refine le_antisymm ?_ ?_
    · rw [← hy, hT, hcr, Complex.add_re, Complex.re_sum, Complex.re_sum]
      refine add_le_add (le_of_eq (Finset.sum_congr rfl fun i _ => by rw [Complex.re_ofReal_mul, ht i])) (Finset.sum_le_sum fun k _ => ?_)
      rw [Complex.re_ofReal_mul]
      exact mul_le_mul_of_nonneg_left (fwk cs χ hM A hR K ha hw F.l ht (hcm k)) (d0 k)
    · obtain ⟨w3, g1, g2⟩ := Kd b F.l c2 hc2
      let ν : B → ℂ := fun j => κ⁻¹ * w3 j
      let U : B → ℂ := fun k => fv cs χ hM z F.l ν (a2 k)
      have hU : ∀ j, ev cs χ hM z ha2 U (b j) = ν j := exch' cs χ hM z A.hz ha2 F.l ν
      have e1 : ∀ k, κ * ev cs χ hM z F.l ν (c2 k) = ev cs χ hM z F.l w3 (c2 k) := fun k => by
        rw [ev_smul cs χ hM A F.l _ _ (hcm k), mul_inv_cancel_left₀ A.k0]
      have hUn : Nm κ Hl a2 U := fun k => by
        simp only [U, a2]
        rw [kfv cs χ hM A F.l ν (hcm k), e1, g2, hR _ (hcm k)]
      have h5 := K a2 ha2 U hUn b F.l (fun j => by rw [hU]; exact g1 j) _ hya
      rw [hT1 U] at h5
      simp only [hU] at h5
      rw [hcr, Complex.add_re, Complex.re_sum, Complex.re_sum] at h5
      refine le_trans (le_of_eq ?_) h5
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by rw [Complex.re_ofReal_mul]; congr 1; exact (g1 i).symm
      · exact Finset.sum_congr rfl fun k _ => by rw [Complex.re_ofReal_mul, e1, g2]
  -- the smaller angle
  obtain ⟨b1, b1', i1, ⟨hb1, hx, hB⟩, F1, hlt⟩ := lem8 cs χ hM F (by rw [hd]; exact h3)
  obtain ⟨U, hUn, hUt⟩ := Kd a2 ha2 b1' F1.l'
  have hsame : ∀ i, i ≠ i0 → α i ≠ 0 → (ev cs χ hM z ha2 U (b i)).re = Hl (b i) := fun i hi hα' => by
    obtain ⟨j, hj, hj2⟩ := hB i hi fun h => hα' (oth i hi h).2
    rw [← hj2, F1.e j hj]; exact hUt j
  have hWy := K a2 ha2 U hUn b1' F1.l' hUt _ hya
  have hWx := K a2 ha2 U hUn b1' F1.l' hUt _ (mem_ap cs χ F.l i0)
  have hx1 : (ev cs χ hM z ha2 U (b i0)).re = Hl (b i0) := by
    have e1 := congrArg Complex.re ((hT1 U).trans (hcr _))
    rw [Complex.add_re, Complex.re_sum, Complex.re_sum] at e1
    have e2 : ∀ k, (κ * ev cs χ hM z F.l (fun j => ev cs χ hM z ha2 U (b j)) (c2 k)).re = Hl (c2 k) := fun k => by
      rw [← kfv cs χ hM A F.l _ (hcm k), show Rphi χ (c2 k) = a2 k from rfl, exch cs χ hM z A.hz ha2 F.l U k, hUn k]; exact hR _ (hcm k)
    simp only [Complex.re_ofReal_mul, e2] at e1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at e1 h33
    have e3 : ∑ i ∈ Finset.univ.erase i0, α i * (ev cs χ hM z ha2 U (b i)).re = ∑ i ∈ Finset.univ.erase i0, α i * Hl (b i) := Finset.sum_congr rfl fun i hi => by
      by_cases h : α i = 0
      · rw [h, zero_mul, zero_mul]
      · rw [hsame i (Finset.ne_of_mem_erase hi) h]
    rw [e3] at e1
    nlinarith
  -- the coefficient of `x` in the new list
  have hgc : gc cs χ b1 (c2 k0) i1 = gc cs χ b (c2 k0) i0 := by
    let g : B → ℝ := fun j => ∑ e, if b e = b1 j then gc cs χ b (c2 k0) e else 0
    have hin : ∀ e, gc cs χ b (c2 k0) e ≠ 0 → ∃ j, b1 j = b e := fun e he => by
      by_cases h : e = i0
      · exact ⟨i1, by rw [hx, h]⟩
      · obtain ⟨j, -, hj⟩ := hB e h fun h' => he ((oth e h h').1 k0 hk0)
        exact ⟨j, hj⟩
    have e1 : lft χ 0 (c2 k0) = ∑ j, g j • lft χ (num χ (b1 j) (c2 k0)) (b1 j) := by
      rw [lft0]
      conv_lhs => rw [gc_spec cs χ hM F.l (hcm k0)]
      simp only [g, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : gc cs χ b (c2 k0) e = 0
      · rw [he]; simp
      · obtain ⟨j, hj⟩ := hin e he
        rw [Finset.sum_eq_single j]
        · rw [if_pos hj.symm, hj]
        · intro j' _ hj'
          rw [if_neg fun h => hj' (hb1.1 (by rw [← h, hj])), zero_smul]
        · intro h; exact absurd (Finset.mem_univ _) h
    have e2 := (gc_uniq cs χ hM hb1 (hcm k0) e1 (fun j _ => by rw [time0]; exact tc_win cs χ hM (mem_ap cs χ hb1 j) (hcm k0)) i1).1
    rw [← e2]
    simp only [g]
    rw [Finset.sum_eq_single i0]
    · rw [if_pos hx.symm]
    · intro e _ he; rw [if_neg fun h => he (F.l.1 (h.trans hx))]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hT2 := (coh cs χ hM F1 z A.hz ha2 (hcm k0) (hcm k0) (k := k0) (k' := k0) rfl rfl (by rw [hgc]; exact hk1) A.hL).2
  have hd3 := F1.dd2 cs χ hM
  refine ⟨dd cs χ (b i0) (b1' i1), by rw [← hx]; exact hd3.1, by rw [← hd]; exact hlt, a2, ha2, U, b1, b1', i1, F1, hUn, fun j => ?_, hUt i1, hT2 U, by rw [hx]⟩
  by_cases hj : j = i1
  · rw [hj, hx]; exact hx1
  · rw [F1.e j hj]; exact hUt j

include A h0 hR hM in
/-- **no flat wall** -/
theorem no_flat (K : Wk cs χ z κ Hl hM) (Kc : Cv cs χ z κ) (Kd : Nd cs χ z κ Hl hM) (R : Row cs χ z κ Hl hM) {a : B → B →₀ ℝ} (ha : Lists χ a) {w : B → ℂ} (hw : Nm κ Hl a w) {b b' : B → B →₀ ℝ} {i0 : B} (F : Fl cs χ b b' i0)
    (ht : ∀ j, (ev cs χ hM z ha w (b j)).re = Hl (b j)) : (ev cs χ hM z ha w (b' i0)).re < Hl (b' i0) := by
  refine lt_of_le_of_ne (K a ha w hw b F.l ht _ (mem_ap cs χ F.l' i0)) fun hy => ?_
  -- there is no flat wall at all
  have no : ∀ N : ℕ, ∀ n : ℤ, n ≤ N → ¬ Flat cs χ hM z κ Hl n := by
    intro N
    induction N with
    | zero => rintro n hn ⟨a, ha, w, b, b', i0, F, hw, ht, hy, hT, hd⟩; have := F.dd2 cs χ hM; push_cast at hn; linarith
    | succ N ih =>
      intro n hn hF
      have hF' := hF
      obtain ⟨a, ha, w, b, b', i0, F, hw, ht, hy, hT, hd⟩ := hF
      have h2 := F.dd2 cs χ hM
      rw [hd] at h2
      by_cases e2 : n = 2
      · exact case_2 cs χ hM A h0 hR K R ha hw F ht hy hT (by rw [hd, e2])
      by_cases eh : n = χ.order
      · exact case_h cs χ hM A h0 hR K ha hw F ht hy hT (by rw [hd, eh])
      obtain ⟨m, -, m2, m3⟩ := step_mid cs χ hM A h0 hR K Kc Kd (n := n) (by omega) (by omega) hF'
      exact ih m (by push_cast at hn; linarith [Int.add_one_le_iff.2 m2]) m3
  rcases types cs χ hM z A.hz F ha with h | h
  · exact no (dd cs χ (b i0) (b' i0)).toNat _ (Int.self_le_toNat _) ⟨a, ha, w, b, b', i0, F, hw, ht, hy, h w, rfl⟩
  · refine no (dd cs χ (b' i0) (b i0)).toNat _ (Int.self_le_toNat _) ⟨a, ha, w, b', b, i0, F.symm cs χ, hw, fun j => ?_, ht i0, h w, rfl⟩
    by_cases hj : j = i0
    · rw [hj]; exact hy
    · rw [← F.e j hj]; exact ht j

end Cl2

end FANSTART

/-! ## Part 11. The angle 0 -/

namespace FANSTART

open F1 F16 F74 FANCHAR FANTRUNC FANCUTF FANTWO FANO3 SGAL SGAL.Gal
open HXT41 (levIdx)
open Matrix

section S0
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

/-- the labels -/
abbrev Lab (cs : CoxeterSystem M W) : Type := {c : B →₀ ℝ // c ∈ aPos cs}

/-- the lists of clusters, as lists of labels -/
def CL (χ : Bicolouring cs) : Set (B → Lab cs) := {b | Lists χ fun j => (b j).1}

/-- a list with values in the labels -/
def lab {b : B → B →₀ ℝ} (hb : Lists χ b) : B → Lab cs := fun j => ⟨b j, mem_ap cs χ hb j⟩

theorem lab_mem {b : B → B →₀ ℝ} (hb : Lists χ b) : lab cs χ hb ∈ CL cs χ := hb

theorem CL_inj : ∀ b ∈ CL cs χ, Function.Injective b := fun b hb i j h => hb.1 (congrArg Subtype.val h)

theorem Fl_upd {b : B → Lab cs} (hb : b ∈ CL cs χ) {i : B} {y : Lab cs} (hy : y ≠ b i) (hby : Function.update b i y ∈ CL cs χ) : Fl cs χ (fun j => (b j).1) (fun j => (Function.update b i y j).1) i :=
  ⟨hb, hby, fun e he => by rw [Function.update_of_ne he], by rw [Function.update_self]; exact fun h => hy (Subtype.ext h).symm⟩

theorem upd_Fl {b : B → Lab cs} {b' : B → B →₀ ℝ} {i : B} (F : Fl cs χ (fun j => (b j).1) b' i) : (fun j => (Function.update b i ⟨b' i, mem_ap cs χ F.l' i⟩ j).1) = b' := by
  funext j
  by_cases h : j = i
  · subst h; rw [Function.update_self]
  · rw [Function.update_of_ne h]; exact F.e j h

include hM in
theorem CL_fl : ∀ b ∈ CL cs χ, ∀ i, ∃ y, y ≠ b i ∧ Function.update b i y ∈ CL cs χ := fun b hb i => by
  obtain ⟨b', F⟩ := flip_ex cs χ hM hb i
  refine ⟨⟨b' i, mem_ap cs χ F.l' i⟩, fun h => F.x (congrArg Subtype.val h).symm, ?_⟩
  change Lists χ _
  rw [upd_Fl cs χ F]; exact F.l'

include hM in
theorem gc_self {b : B → B →₀ ℝ} (hb : Lists χ b) (j i : B) : gc cs χ b (b j) i = if i = j then 1 else 0 := by
  have hord := χ.order.cast_nonneg (α := ℤ)
  refine ((gc_uniq cs χ hM hb (mem_ap cs χ hb j) (m := 0) (N := fun _ => 0) (delta_sum cs χ (fun _ => 0) j) (fun e he => ?_) i).1).symm
  have : e = j := by by_contra h; exact he (if_neg h)
  subst this; constructor <;> linarith

include hM in
/-- a label with coefficients `≥ 0` in a cluster belongs to the cluster -/
theorem pos_mem {b : B → B →₀ ℝ} (hb : Lists χ b) {c : B →₀ ℝ} (hc : c ∈ aPos cs) (h : ∀ i, 0 ≤ gc cs χ b c i) : ∃ j, b j = c := by
  by_contra hcon
  push Not at hcon
  have hord := χ.order.cast_nonneg (α := ℤ)
  have e1 : ip M (lft χ 0 (xv χ c)) (lft χ 0 c) = 1 := by
    rw [dl cs χ hM]; exact (SGINST.gal cs χ hM).wt_self (mem_Fr cs χ hM hc 0)
  have e2 : ip M (lft χ 0 (xv χ c)) (lft χ 0 c) ≤ 0 := by
    rw [lft0 cs χ c, gc_spec cs χ hM hb hc]
    conv_lhs => rw [← gc_spec cs χ hM hb hc]
    rw [show ip M (lft χ 0 (xv χ c)) c = ip M (lft χ 0 (xv χ c)) (∑ j, gc cs χ b c j • lft χ (num χ (b j) c) (b j)) by rw [← gc_spec cs χ hM hb hc], ip_sum]
    refine Finset.sum_nonpos fun i _ => ?_
    rw [ip_smul]
    by_cases hg : gc cs χ b c i = 0
    · rw [hg, zero_mul]
    · refine mul_nonpos_of_nonneg_of_nonpos (h i) ?_
      have h1 := gc_le cs χ hM hb hc hg
      have h2 := tc_win cs χ hM (mem_ap cs χ hb i) hc
      rcases h1.eq_or_lt with h3 | h3
      · by_contra hn
        have := orth' cs χ hM hc (mem_ap cs χ hb i) (m := 0) (n := num χ (b i) c) (by rw [time0]; exact h3.symm) (fun h => hn h.le)
        exact hcon i this.1.symm
      · exact dl_neg cs χ hM hc (mem_ap cs χ hb i) (by rw [time0]; exact (by linarith [h2.1] : (levIdx χ c : ℤ) - χ.order - 1 ≤ tc cs χ (b i) c)) (by rw [time0]; exact h3)
  linarith

/-- the vector of a label at the angle 0 -/
noncomputable def n0 (a : B → B →₀ ℝ) (c : Lab cs) : B → ℝ := gc cs χ a c.1

include hM in
theorem ev_one {a : B → B →₀ ℝ} (ha : Lists χ a) (s : B → ℝ) {c : B →₀ ℝ} (hc : c ∈ aPos cs) : ev cs χ hM 1 ha (fun i => (s i : ℂ)) c = ((∑ i, gc cs χ a c i * s i : ℝ) : ℂ) := by
  rw [ev_gc cs χ hM 1 one_ne_zero ha _ hc]; push_cast
  exact Finset.sum_congr rfl fun i _ => by rw [_root_.one_zpow, one_mul]

include hM in
theorem det0 {a b : B → B →₀ ℝ} (ha : Lists χ a) (hb : Lists χ b) : (Matrix.of fun i j => gc cs χ a (b j) i : Matrix B B ℝ).det ≠ 0 := by
  have hG : IsWindow χ a b (Matrix.of fun i j => gc cs χ a (b j) i) := fun j => gc_spec cs χ hM ha (mem_ap cs χ hb j)
  obtain ⟨K, hK, -⟩ := K_exists cs χ hM ha hb hG
  exact (detG cs χ hM ha hb hG hK).1

include hM in
theorem hd0 {a : B → B →₀ ℝ} (ha : Lists χ a) : ∀ b ∈ CL cs χ, (Mx (n0 cs χ a) b).det ≠ 0 := fun b hb => by
  have := det0 cs χ hM ha hb
  rw [← Matrix.det_transpose] at this
  exact this

variable (H0 : (B →₀ ℝ) → ℝ) (hS : ∀ (b b' : B → B →₀ ℝ) (i0 : B), Fl cs χ b b' i0 → ∑ e, gc cs χ b (b' i0) e * H0 (b e) < H0 (b' i0))

include hM hS in
/-- the walls at the angle 0 are strict -/
theorem flip0 {a : B → B →₀ ℝ} (ha : Lists χ a) {b b' : B → B →₀ ℝ} {i0 : B} (F : Fl cs χ b b' i0) (s : B → ℝ) (ht : ∀ j, ∑ i, gc cs χ a (b j) i * s i = H0 (b j)) : ∑ i, gc cs χ a (b' i0) i * s i < H0 (b' i0) := by
  rcases types cs χ hM 1 one_ne_zero F ha with h | h
  · have h1 := h fun i => (s i : ℂ)
    simp only [ev_one cs χ hM ha s (mem_ap cs χ F.l' i0), fun j => ev_one cs χ hM ha s (mem_ap cs χ F.l j), ht] at h1
    rw [ev_one cs χ hM F.l _ (mem_ap cs χ F.l' i0)] at h1
    have h2 : ∑ i, gc cs χ a (b' i0) i * s i = ∑ i, gc cs χ b (b' i0) i * H0 (b i) := by exact_mod_cast h1
    rw [h2]; exact hS b b' i0 F
  · have h1 := h fun i => (s i : ℂ)
    simp only [ev_one cs χ hM ha s (mem_ap cs χ F.l i0), fun j => ev_one cs χ hM ha s (mem_ap cs χ F.l' j), ht] at h1
    rw [ev_one cs χ hM F.l' _ (mem_ap cs χ F.l i0)] at h1
    have h2 : H0 (b i0) = ∑ e, gc cs χ b' (b i0) e * ∑ i, gc cs χ a (b' e) i * s i := by exact_mod_cast h1
    have h3 := hS b' b i0 (F.symm cs χ)
    obtain ⟨q, κ, N, -, g1, -, -, -, g2, -⟩ := (F.symm cs χ).gy cs χ hM 0
    rw [g2] at g1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at h2 h3
    have h4 : ∑ e ∈ Finset.univ.erase i0, gc cs χ b' (b i0) e * ∑ i, gc cs χ a (b' e) i * s i = ∑ e ∈ Finset.univ.erase i0, gc cs χ b' (b i0) e * H0 (b' e) := Finset.sum_congr rfl fun e he => by
      rw [← F.e e (Finset.ne_of_mem_erase he), ht]
    rw [h4] at h2
    nlinarith

variable {z : ℂ} (hz : z ≠ 0) (hL : ∀ r : ℝ, 0 < r → (r : ℂ) * z ^ ((χ.order : ℤ) + 2) ≠ 1)

include hM hz hL in
/-- a row of a list of a cluster has one sign -/
theorem row_sign {a b : B → B →₀ ℝ} (ha : Lists χ a) (hb : Lists χ b) (i : B) : (∀ j, 0 ≤ gc cs χ a (b j) i) ∨ ∀ j, gc cs χ a (b j) i ≤ 0 := by
  by_cases h : ∃ j, gc cs χ a (b j) i < 0
  · obtain ⟨k, hk⟩ := h
    obtain ⟨a', F⟩ := flip_ex cs χ hM ha i
    exact Or.inr fun j => (coh cs χ hM F z hz (lists_R cs χ hM hb) (mem_ap cs χ hb k) (mem_ap cs χ hb j) (k := k) (k' := j) rfl rfl hk hL).1
  · push Not at h; exact Or.inl h

include hM hz hL hS in
/-- a set of clusters that is closed under flips contains each cluster -/
theorem conn {S : Set (B → Lab cs)} (hS1 : S ⊆ CL cs χ) (hS2 : S.Nonempty) (hS3 : ∀ b ∈ S, ∀ i y, y ≠ b i → Function.update b i y ∈ CL cs χ → Function.update b i y ∈ S) {b : B → B →₀ ℝ} (hb : Lists χ b) : ∃ c ∈ S, ∀ k, ∃ j, b j = (c k).1 := by
  have hc := covers_of (n := n0 cs χ b) (h := fun c => H0 c.1) (fun b hb => CL_inj cs χ b (hS1 hb)) (fun b hb i => by
    obtain ⟨y, h1, h2⟩ := CL_fl cs χ hM b (hS1 hb) i
    exact ⟨y, h1, hS3 b hb i y h1 h2⟩) (fun c hc => hd0 cs χ hM hb c (hS1 hc)) (fun c hc i y hy hcy s hs => by
      have F := (Fl_upd cs χ (hS1 hc) hy (hS1 hcy)).symm cs χ
      exact flip0 cs χ hM H0 hS hb F s fun j => hs j) hS2 (fun _ => 1)
  obtain ⟨c, hc, d, d0, hd⟩ := hc
  refine ⟨c, hc, fun k => pos_mem cs χ hM hb (c k).2 fun i => ?_⟩
  rcases row_sign cs χ hM hz hL hb (hS1 hc) i with h | h
  · exact h k
  · exfalso
    have h1 := congrFun hd i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    have : ∑ j, d j * n0 cs χ b (c j) i ≤ 0 := Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (d0 j) (h j)
    linarith

include hM in
/-- the coefficients after a flip of the cluster, for a row `≥ 0` -/
theorem flp_pos {b b' : B → B →₀ ℝ} {i0 : B} (F : Fl cs χ b b' i0) {c : B →₀ ℝ} (hc : c ∈ aPos cs) (h : 0 ≤ gc cs χ b c i0) (j : B) :
    gc cs χ b' c j = (if j = i0 then 0 else gc cs χ b c j) + gc cs χ b c i0 * gc cs χ b' (b i0) j := by
  have hd := F.dd2 cs χ hM
  rcases h.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, add_zero]
    refine ((gc_uniq cs χ hM F.l' hc (m := 0) (g := fun j => if j = i0 then 0 else gc cs χ b c j) (N := fun j => num χ (b' j) c) ?_ (fun j _ => by rw [time0]; exact tc_win cs χ hM (mem_ap cs χ F.l' j) hc) j).1).symm
    rw [lft0]
    conv_lhs => rw [gc_spec cs χ hM F.l hc]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = i0
    · rw [hj, if_pos rfl, ← h0, zero_smul, zero_smul]
    · rw [if_neg hj, F.e j hj]
  · obtain ⟨q, κ, N, k1, k2, k3, k4, k5⟩ := x_dn cs χ hM F (num χ (b i0) c)
    have k1' : time χ (b' i0) q = tc cs χ (b i0) c - (χ.order + 2 - dd cs χ (b i0) (b' i0)) := k1
    have k4' : ∀ e, e ≠ i0 → κ e ≠ 0 → time χ (b' i0) q < time χ (b' e) (N e) ∧ time χ (b' e) (N e) < tc cs χ (b i0) c := k4
    have hp := gc_pos cs χ hM F hc h0
    have hw := tc_win cs χ hM (mem_ap cs χ F.l i0) hc
    have hle := gc_le cs χ hM F.l hc h0.ne'
    obtain ⟨s1, -, s3⟩ := sub_x cs χ hM F hc k5 fun j hj => by
      by_cases hi : j = i0
      · rw [hi, k3, k1']; constructor <;> linarith
      · have := k4' j hi hj; constructor <;> linarith
    have e1 := fun j => (gc_uniq cs χ hM F.l' (mem_ap cs χ F.l i0) k5 (fun j hj => by
      by_cases hi : j = i0
      · rw [hi, k3, k1]; constructor <;> linarith
      · have := k4 j hi hj; rw [k1] at this; constructor <;> linarith) j).1
    by_cases hj : j = i0
    · rw [hj, if_pos rfl, zero_add, s1, e1]
    · rw [if_neg hj, s3 j hj, e1]

include hM in
/-- the coefficients after a flip of the cluster, for a row `≤ 0` -/
theorem flp_neg {b b' : B → B →₀ ℝ} {i0 : B} (F : Fl cs χ b b' i0) : ∃ η : B → ℝ, ∀ {c : B →₀ ℝ} (hc : c ∈ aPos cs) (h : gc cs χ b c i0 ≤ 0) (j : B),
    gc cs χ b' c j = (if j = i0 then 0 else gc cs χ b c j) + gc cs χ b c i0 * η j := by
  have hd := F.dd2 cs χ hM
  refine ⟨fun j => if j = i0 then (gc cs χ b (b' i0) i0)⁻¹ else -((gc cs χ b (b' i0) i0)⁻¹ * gc cs χ b (b' i0) j), fun {c} hc h j => ?_⟩
  rcases h.eq_or_lt with h0 | h0
  · rw [flp_pos cs χ hM F hc h0.ge j, h0, zero_mul, zero_mul]
  · obtain ⟨q, κ, N, k1, k2, k3, k4, k5, k6, -⟩ := F.gy cs χ hM (num χ (b i0) c)
    have k1' : time χ (b' i0) q = tc cs χ (b i0) c + dd cs χ (b i0) (b' i0) := k1
    have k4' : ∀ e, e ≠ i0 → κ e ≠ 0 → tc cs χ (b i0) c < time χ (b e) (N e) ∧ time χ (b e) (N e) < time χ (b' i0) q := k4
    have hp := gc_neg cs χ hM F hc h0
    have hw := tc_win cs χ hM (mem_ap cs χ F.l i0) hc
    have e1 : lft χ (num χ (b i0) c) (b i0) = ∑ j, (if j = i0 then (κ i0)⁻¹ else -((κ i0)⁻¹ * κ j)) • lft χ (if j = i0 then q else N j) (b' j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), if_pos rfl, if_pos rfl, k5, ← Finset.add_sum_erase _ (fun e => κ e • lft χ (N e) (b e)) (Finset.mem_univ i0), smul_add, smul_smul, inv_mul_cancel₀ k2.ne, one_smul, k3, add_assoc, Finset.smul_sum, ← Finset.sum_add_distrib,
        Finset.sum_eq_zero, add_zero]
      intro j hj
      have hi := Finset.ne_of_mem_erase hj
      rw [if_neg hi, if_neg hi, ← F.e j hi, neg_smul, smul_smul, add_neg_cancel]
    obtain ⟨s1, -, s3⟩ := sub_x cs χ hM F hc e1 fun j hj => by
      by_cases hi : j = i0
      · rw [if_pos hi, hi, k1']; constructor <;> linarith
      · rw [if_neg hi] at hj ⊢
        have := k4' j hi fun h => hj (by rw [h, mul_zero, neg_zero])
        rw [← F.e j hi]; constructor <;> linarith
    beta_reduce
    by_cases hj : j = i0
    · rw [hj, if_pos rfl, if_pos rfl, zero_add, s1, if_pos rfl, k6]
    · rw [if_neg hj, if_neg hj, s3 j hj, if_neg hj, k6, k6]

include hM hz hL hS in
/-- a label whose vector is in the cone of a cluster belongs to the cluster -/
theorem cone_mem {a b : B → B →₀ ℝ} (ha : Lists χ a) (hb : Lists χ b) {c : B →₀ ℝ} (hc : c ∈ aPos cs) {d : B → ℝ} (d0 : ∀ j, 0 ≤ d j) (hd : ∀ i, gc cs χ a c i = ∑ j, d j * gc cs χ a (b j) i) : ∃ j, b j = c := by
  let S : Set (B → Lab cs) := {x | x ∈ CL cs χ ∧ ∀ i, gc cs χ (fun k => (x k).1) c i = ∑ j, d j * gc cs χ (fun k => (x k).1) (b j) i}
  obtain ⟨x, ⟨hx, hx2⟩, hx3⟩ := conn cs χ hM H0 hS hz hL (S := S) (fun x hx => hx.1) ⟨lab cs χ ha, lab_mem cs χ ha, hd⟩ (fun x hx i y hy hxy => ⟨hxy, fun j => by
    have F := Fl_upd cs χ hx.1 hy hxy
    have hx2 := hx.2
    have key : ∀ η : B → ℝ, (∀ j, gc cs χ (fun k => (Function.update x i y k).1) c j = (if j = i then 0 else gc cs χ (fun k => (x k).1) c j) + gc cs χ (fun k => (x k).1) c i * η j) →
        (∀ m j, gc cs χ (fun k => (Function.update x i y k).1) (b m) j = (if j = i then 0 else gc cs χ (fun k => (x k).1) (b m) j) + gc cs χ (fun k => (x k).1) (b m) i * η j) →
        gc cs χ (fun k => (Function.update x i y k).1) c j = ∑ m, d m * gc cs χ (fun k => (Function.update x i y k).1) (b m) j := fun η e1 e2 => by
      rw [e1]
      simp only [e2, mul_add, Finset.sum_add_distrib]
      congr 1
      · by_cases h : j = i
        · simp [h]
        · simp only [if_neg h]; exact hx2 j
      · rw [hx2 i, Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ => by ring
    rcases row_sign cs χ hM hz hL hx.1 hb i with h | h
    · refine key _ (fun j => flp_pos cs χ hM F hc ?_ j) fun m j => flp_pos cs χ hM F (mem_ap cs χ hb m) (h m) j
      rw [hx2]; exact Finset.sum_nonneg fun m _ => mul_nonneg (d0 m) (h m)
    · obtain ⟨η, hη⟩ := flp_neg cs χ hM F
      refine key η (fun j => hη hc ?_ j) fun m j => hη (mem_ap cs χ hb m) (h m) j
      rw [hx2]; exact Finset.sum_nonpos fun m _ => mul_nonpos_of_nonneg_of_nonpos (d0 m) (h m)⟩) hb
  -- the cluster `x` is the cluster `b`
  choose σ hσ using hx3
  have hinj : Function.Injective σ := fun k k' h => CL_inj cs χ x hx (Subtype.ext (by rw [← hσ k, ← hσ k', h]))
  have hsur := Finite.surjective_of_injective hinj
  obtain ⟨k, hk⟩ := pos_mem cs χ hM hx hc fun i => by
    rw [hx2]
    refine Finset.sum_nonneg fun j _ => mul_nonneg (d0 j) ?_
    obtain ⟨k, rfl⟩ := hsur j
    rw [hσ k, gc_self cs χ hM hx k i]; split_ifs <;> norm_num
  exact ⟨σ k, by rw [hσ]; exact hk⟩

include hM hz hL hS in
/-- at the angle 0 each star is strictly convex -/
theorem start0 {a : B → B →₀ ℝ} (ha : Lists χ a) : Strict (CL cs χ) (n0 cs χ a) (fun c => H0 c.1) := by
  classical
  intro b hb s hs c hc
  have hv : ∀ b, ∃ s, b ∈ CL cs χ → Vtx (n0 cs χ a) (fun c => H0 c.1) b s := fun b => by
    by_cases hb : b ∈ CL cs χ
    · obtain ⟨s, hs⟩ := vtx_ex (h := fun c : Lab cs => H0 c.1) (hd0 cs χ hM ha b hb); exact ⟨s, fun _ => hs⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose sb hsb using hv
  -- a list with the largest value contains `c`
  have mx : ∀ b1 ∈ CL cs χ, (∀ b2 ∈ CL cs χ, n0 cs χ a c ⬝ᵥ sb b2 ≤ n0 cs χ a c ⬝ᵥ sb b1) → ∃ j, b1 j = c := fun b1 hb1 hmax => by
    obtain ⟨d, hd⟩ := coord_ex (hd0 cs χ hM ha b1 hb1) (n0 cs χ a c)
    have d0 : ∀ j, 0 ≤ d j := fun j => by
      obtain ⟨y, hy, hby⟩ := CL_fl cs χ hM b1 hb1 j
      have h1 := hmax _ hby
      rw [flip_val hd (hsb b1 hb1) (hsb _ hby)] at h1
      have h2 : n0 cs χ a (b1 j) ⬝ᵥ sb (Function.update b1 j y) < H0 (b1 j).1 :=
        flip0 cs χ hM H0 hS ha ((Fl_upd cs χ hb1 hy hby).symm cs χ) _ fun j' => hsb _ hby j'
      by_contra hn
      have := mul_pos_of_neg_of_neg (not_le.1 hn) (sub_neg.2 h2)
      linarith
    obtain ⟨j, hj⟩ := cone_mem cs χ hM H0 hS hz hL ha hb1 c.2 d0 fun i => by
      have := congrFun hd i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      exact this
    exact ⟨j, Subtype.ext hj⟩
  obtain ⟨b1, hb1, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun b => b ∈ CL cs χ) (fun b => n0 cs χ a c ⬝ᵥ sb b) ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩⟩
  have hb1' := (Finset.mem_filter.1 hb1).2
  have hmax' : ∀ b2 ∈ CL cs χ, n0 cs χ a c ⬝ᵥ sb b2 ≤ n0 cs χ a c ⬝ᵥ sb b1 := fun b2 hb2 => hmax b2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb2⟩)
  obtain ⟨j, hj⟩ := mx b1 hb1' hmax'
  have h1 : n0 cs χ a (b1 j) ⬝ᵥ sb b1 = H0 (b1 j).1 := hsb b1 hb1' j
  rw [hj] at h1
  change n0 cs χ a c ⬝ᵥ s < H0 c.1
  have h2 : s = sb b := vtx_uniq (h := fun c : Lab cs => H0 c.1) (hd0 cs χ hM ha b hb) fun j => (hs j).trans (hsb b hb j).symm
  rw [h2, ← h1]
  refine lt_of_le_of_ne (hmax' b hb) fun he => ?_
  obtain ⟨j, hj⟩ := mx b hb fun b2 hb2 => he ▸ hmax' b2 hb2
  exact hc j hj

include hM in
/-- each label is in a cluster -/
theorem lab_cov (c : Lab cs) : ∃ b ∈ CL cs χ, ∃ i, b i = c := by
  classical
  have h0 : ({c.1} : Finset (B →₀ ℝ)) ∈ (gammaC χ).filter fun D => c.1 ∈ D := Finset.mem_filter.2 ⟨(F44.Bridge.mem_gammaC_iff χ _).2 ⟨by simpa using c.2, fun a ha b hb hne => absurd (by rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb]) hne⟩, Finset.mem_singleton_self _⟩
  obtain ⟨D, hD, hmax⟩ := Finset.exists_max_image _ Finset.card ⟨_, h0⟩
  obtain ⟨hD1, hD2⟩ := Finset.mem_filter.1 hD
  obtain ⟨b, hb, hbD⟩ := exists_list cs χ (D := D) ⟨hD1, fun D' hD' h => Finset.eq_of_subset_of_card_le h (hmax D' (Finset.mem_filter.2 ⟨hD', h hD2⟩))⟩
  rw [← hbD] at hD2
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hD2
  exact ⟨lab cs χ hb, lab_mem cs χ hb, i, Subtype.ext hi⟩

end S0

end FANSTART

/-! ## Part 12. Strict stars at each angle of the path -/

namespace FANSTART

open F1 F16 F74 FANCHAR FANTRUNC FANCUTF FANTWO FANO3 SGAL SGAL.Gal
open HXT41 (levIdx)
open Matrix

/-- `z = e^(iφ)` -/
noncomputable def zz (φ : ℝ) : ℂ := Complex.exp (φ * Complex.I)

/-- `κ = i e^(-ihφ/2)` -/
noncomputable def ka (h : ℕ) (φ : ℝ) : ℂ := Complex.I * Complex.exp (((-((h : ℝ) / 2 * φ) : ℝ) : ℂ) * Complex.I)

theorem zz_pow (φ : ℝ) (n : ℤ) : zz φ ^ n = Complex.exp (((n * φ : ℝ) : ℂ) * Complex.I) := by
  unfold zz; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring

theorem ka_zz (h : ℕ) (φ : ℝ) (n : ℤ) : ka h φ * zz φ ^ n = Complex.I * Complex.exp (((((n : ℝ) - h / 2) * φ : ℝ) : ℂ) * Complex.I) := by
  rw [zz_pow]; unfold ka; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

theorem ka_re (h : ℕ) (φ : ℝ) (n : ℤ) : (ka h φ * zz φ ^ n).re = -Real.sin (((n : ℝ) - h / 2) * φ) := by
  rw [ka_zz, Complex.I_mul_re, Complex.exp_ofReal_mul_I_im]

theorem ka_im (h : ℕ) (φ : ℝ) (n : ℤ) : (ka h φ * zz φ ^ n).im = Real.cos (((n : ℝ) - h / 2) * φ) := by
  rw [ka_zz, Complex.I_mul_im, Complex.exp_ofReal_mul_I_re]

theorem ang_ex (h : ℕ) {φ : ℝ} (p0 : 0 < φ) (p1 : ((h : ℝ) + 2) * φ ≤ Real.pi) : Ang h (zz φ) (ka h φ) := by
  have hh : (0 : ℝ) ≤ h := by positivity
  have hb : (h : ℝ) / 2 * φ < Real.pi / 2 := by nlinarith
  have hb0 : 0 ≤ (h : ℝ) / 2 * φ := by positivity
  have hre : (ka h φ).re = Real.sin ((h : ℝ) / 2 * φ) := by
    have := ka_re h φ 0
    rw [zpow_zero, mul_one] at this
    rw [this, ← Real.sin_neg]; congr 1; push_cast; ring
  have hz0 : zz φ ≠ 0 := Complex.exp_ne_zero _
  refine ⟨hz0, ?_, fun ε e0 e1 => ?_, fun n n0 n1 => ?_, fun n n0 n1 => ?_, fun r r0 he => ?_, ?_, ?_, ?_⟩
  · rw [zz_pow]; unfold ka
    rw [mul_mul_mul_comm, Complex.I_mul_I, ← Complex.exp_add, neg_one_mul]; congr 2; push_cast; ring
  · rw [ka_im]
    have e0' : (0 : ℝ) ≤ ε := by exact_mod_cast e0
    have e1' : (ε : ℝ) ≤ h := by exact_mod_cast e1
    refine Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  · rw [zz_pow, Complex.exp_ofReal_mul_I_im]
    have e0' : (1 : ℝ) ≤ n := by exact_mod_cast n0
    have e1' : (n : ℝ) ≤ h := by exact_mod_cast n1
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  · rw [zz_pow, Complex.exp_ofReal_mul_I_im]
    have e0' : (1 : ℝ) ≤ n := by exact_mod_cast n0
    have e1' : (n : ℝ) ≤ h := by exact_mod_cast n1
    push_cast
    rw [neg_mul, Real.sin_neg, neg_lt_zero]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  · rw [zz_pow] at he
    have h1 := congrArg Complex.im he
    have h2 := congrArg Complex.re he
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Complex.one_im] at h1
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.one_re] at h2
    push_cast at h1 h2
    have h3 := (mul_eq_zero.1 h1).resolve_left r0.ne'
    have h4 : ((h : ℝ) + 2) * φ = Real.pi := by
      by_contra hne
      exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (lt_of_le_of_ne p1 hne)).ne' h3
    rw [h4, Real.cos_pi] at h2
    linarith
  · rw [hre]; exact Real.sin_nonneg_of_nonneg_of_le_pi hb0 (by linarith [Real.pi_pos])
  · rw [hre, ← Real.sin_pi_div_two]; exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) le_rfl hb
  · rw [hre]
    have h1 : (ka h φ)⁻¹ = -Complex.I * Complex.exp (((h : ℝ) / 2 * φ : ℝ) * Complex.I) := by
      unfold ka
      rw [mul_inv, Complex.inv_I, ← Complex.exp_neg]; congr 2; push_cast; ring
    rw [h1]; unfold ka
    apply Complex.ext
    · rw [Complex.add_re, Complex.I_mul_re, Complex.exp_ofReal_mul_I_im, neg_mul, Complex.neg_re, Complex.I_mul_re, Complex.exp_ofReal_mul_I_im, Real.sin_neg, show (2 * ((Real.sin ((h : ℝ) / 2 * φ) : ℝ) : ℂ)) = ((2 * Real.sin ((h : ℝ) / 2 * φ) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]; ring
    · rw [Complex.add_im, Complex.I_mul_im, Complex.exp_ofReal_mul_I_re, neg_mul, Complex.neg_im, Complex.I_mul_im, Complex.exp_ofReal_mul_I_re, Real.cos_neg, show (2 * ((Real.sin ((h : ℝ) / 2 * φ) : ℝ) : ℂ)) = ((2 * Real.sin ((h : ℝ) / 2 * φ) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im]; ring

section Pa
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

/-- the angle of a coefficient -/
noncomputable def al (a : B → B →₀ ℝ) (c : B →₀ ℝ) (i : B) (x : ℝ) : ℝ := ((((levIdx χ c : ℤ) - tc cs χ (a i) c : ℤ) : ℝ) - (χ.order : ℝ) / 2) * x

/-- the wall vector of the label `c` in the star of `a` at the angle `x` -/
noncomputable def nn (a : B → B →₀ ℝ) (c : B →₀ ℝ) (x : ℝ) (i : B) : ℝ := gc cs χ a c i * Real.cos (al cs χ a c i x)

/-- the height of the label `c` in the star of `a` at the angle `x` -/
noncomputable def ht (G : ℝ → (B →₀ ℝ) → ℝ) (a : B → B →₀ ℝ) (c : B →₀ ℝ) (x : ℝ) : ℝ := G x c + ∑ i, gc cs χ a c i * (Real.sin (al cs χ a c i x) * G x (a i))

/-- the state of a real vector -/
noncomputable def sta (h : ℕ) (Hl : (B →₀ ℝ) → ℝ) (x : ℝ) (a : B → B →₀ ℝ) (s : B → ℝ) (i : B) : ℂ := ka h x * ((Hl (a i) : ℂ) - Complex.I * s i)

theorem sta_nm {h : ℕ} {Hl : (B →₀ ℝ) → ℝ} {x : ℝ} (hk : ka h x ≠ 0) (a : B → B →₀ ℝ) (s : B → ℝ) : Nm (ka h x) Hl a (sta h Hl x a s) := fun i => by
  unfold sta; rw [inv_mul_cancel_left₀ hk]; simp

theorem nm_sta {h : ℕ} {Hl : (B →₀ ℝ) → ℝ} {x : ℝ} (hk : ka h x ≠ 0) {a : B → B →₀ ℝ} {w : B → ℂ} (hw : Nm (ka h x) Hl a w) : w = sta h Hl x a fun i => -((ka h x)⁻¹ * w i).im := by
  funext i
  unfold sta
  have : (Hl (a i) : ℂ) - Complex.I * ((-((ka h x)⁻¹ * w i).im : ℝ) : ℂ) = (ka h x)⁻¹ * w i := by
    rw [← hw i]
    apply Complex.ext <;> simp
  rw [this, mul_inv_cancel_left₀ hk]

include hM in
theorem ev_sta {x : ℝ} (hz : zz x ≠ 0) (G : ℝ → (B →₀ ℝ) → ℝ) {a : B → B →₀ ℝ} (ha : Lists χ a) (s : B → ℝ) {c : B →₀ ℝ} (hc : c ∈ aPos cs) :
    (ev cs χ hM (zz x) ha (sta χ.order (G x) x a s) c).re = nn cs χ a c x ⬝ᵥ s - (ht cs χ G a c x - G x c) := by
  rw [ev_gc cs χ hM _ hz ha _ hc, Complex.re_sum]
  unfold ht dotProduct
  rw [add_sub_cancel_left, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_ofReal_mul]
  unfold sta nn al
  rw [show zz x ^ ((levIdx χ c : ℤ) - tc cs χ (a i) c) * (ka χ.order x * ((G x (a i) : ℂ) - Complex.I * s i)) = (ka χ.order x * zz x ^ ((levIdx χ c : ℤ) - tc cs χ (a i) c)) * ((G x (a i) : ℂ) - Complex.I * s i) by ring, Complex.mul_re, ka_re, ka_im]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_mul_re, Complex.I_mul_im]
  ring

include hM in
theorem det_nn {x : ℝ} (x0 : 0 ≤ x) (x1 : ((χ.order : ℝ) + 2) * x ≤ Real.pi) {a b : B → B →₀ ℝ} (ha : Lists χ a) (hb : Lists χ b) : (Matrix.of fun j i => nn cs χ a (b j) x i : Matrix B B ℝ).det ≠ 0 := by
  rcases x0.eq_or_lt with h | h
  · have := det0 cs χ hM ha hb
    rw [← Matrix.det_transpose] at this
    convert this using 2
    ext j i
    simp only [Matrix.of_apply, Matrix.transpose_apply, nn, al, ← h, mul_zero, Real.cos_zero, mul_one]
  · have hG : IsWindow χ a b (Matrix.of fun i j => gc cs χ a (b j) i) := fun j => gc_spec cs χ hM ha (mem_ap cs χ hb j)
    have hh : (0 : ℝ) ≤ χ.order := by positivity
    have h1 := ((PHASELAW.unitProof_PHASELAW B W M cs hM χ).1 a b ha hb _ hG x (Real.pi / 2 - ((χ.order : ℝ) / 2 + 1) * x) h (by nlinarith) (by nlinarith)).1
    rw [← Matrix.det_transpose] at h1
    convert h1 using 2
    ext j i
    simp only [Matrix.of_apply, Matrix.transpose_apply, nn, al, PHASELAW.phM]
    rw [mul_comm, ← Real.sin_add_pi_div_two]
    congr 2
    unfold Eab tc
    push_cast; ring

include hM in
/-- **the path**: if the heights `G x` satisfy the row condition at each angle of the path and the walls are strict at the angle 0, then each star at each angle is strictly convex -/
theorem path_strict {T : ℝ} (hT : 0 < T) (hT2 : ((χ.order : ℝ) + 2) * T ≤ Real.pi) (G : ℝ → (B →₀ ℝ) → ℝ) (cG : ∀ c, Continuous fun x => G x c) (h0 : ∀ x ∈ Set.Icc 0 T, ∀ c ∈ aPos cs, 0 < G x c)
    (hR : ∀ x ∈ Set.Icc 0 T, ∀ c ∈ aPos cs, G x (Rphi χ c) = G x c) (hS : ∀ (b b' : B → B →₀ ℝ) (i0 : B), Fl cs χ b b' i0 → ∑ e, gc cs χ b (b' i0) e * G 0 (b e) < G 0 (b' i0))
    (hRow : ∀ x, 0 < x → x ≤ T → Row cs χ (zz x) (ka χ.order x) (G x) hM) {x : ℝ} (x0 : 0 < x) (x1 : x ≤ T) {a : B → B →₀ ℝ} (ha : Lists χ a) {w : B → ℂ} (hw : Nm (ka χ.order x) (G x) a w)
    {b : B → B →₀ ℝ} (hb : Lists χ b) (ht' : ∀ j, (ev cs χ hM (zz x) ha w (b j)).re = G x (b j)) {c : B →₀ ℝ} (hc : c ∈ aPos cs) (hcb : ∀ j, b j ≠ c) : (ev cs χ hM (zz x) ha w c).re < G x c := by
  classical
  have hh : (0 : ℝ) ≤ χ.order := by positivity
  have hle : ∀ {y : ℝ}, y ≤ T → ((χ.order : ℝ) + 2) * y ≤ Real.pi := fun {y} hy => (mul_le_mul_of_nonneg_left hy (by positivity)).trans hT2
  have hA : ∀ {y : ℝ}, 0 < y → y ≤ T → Ang χ.order (zz y) (ka χ.order y) := fun h1 h2 => ang_ex _ h1 (hle h2)
  let I := {b : B → Lab cs // b ∈ CL cs χ}
  let base : I → B → B →₀ ℝ := fun a j => (a.1 j).1
  have hbase : ∀ a : I, Lists χ (base a) := fun a => a.2
  -- a vertex is a state that is tight at the cluster
  have tr : ∀ {y : ℝ}, 0 < y → y ≤ T → ∀ (a : I) (b : B → Lab cs) (s : B → ℝ), Vtx (fun c : Lab cs => nn cs χ (base a) c.1 y) (fun c => ht cs χ G (base a) c.1 y) b s ↔
      ∀ j, (ev cs χ hM (zz y) (hbase a) (sta χ.order (G y) y (base a) s) (b j).1).re = G y (b j).1 := fun {y} h1 h2 a b s => by
    unfold Vtx
    refine forall_congr' fun j => ?_
    rw [ev_sta cs χ hM (hA h1 h2).hz G (hbase a) s (b j).2]
    constructor <;> intro h <;> linarith
  have main := continuation (A := I) (L := Lab cs) (C := CL cs χ) (CL_inj cs χ) (CL_fl cs χ hM) (n := fun a c y => nn cs χ (base a) c.1 y) (h := fun a c y => ht cs χ G (base a) c.1 y)
    (fun a c i => by unfold nn al; fun_prop) (fun a c => by
      unfold ht al
      have hterm : ∀ i, Continuous fun y => gc cs χ (base a) c.1 i * (Real.sin ((((levIdx χ c.1 : ℤ) - tc cs χ (base a i) c.1 : ℤ) - (χ.order : ℝ) / 2) * y) * G y (base a i)) := fun i => continuous_const.mul (Continuous.mul (by fun_prop) (cG _))
      exact (cG _).add (by first | exact continuous_finsetSum _ fun i _ => hterm i | exact Continuous.finset_sum _ fun i _ => hterm i | fun_prop))
    ⟨lab cs χ ha, lab_mem cs χ ha⟩ (lab_cov cs χ hM) hT.le (fun a b hb y hy => det_nn cs χ hM hy.1 (hle hy.2) (hbase a) hb)
    (fun a => by
      have := start0 cs χ hM (G 0) hS (hA hT le_rfl).hz (hA hT le_rfl).hL (hbase a)
      convert this using 1
      · funext c i; simp only [nn, al, n0, mul_zero, Real.cos_zero, mul_one]
      · funext c; simp only [ht, al, mul_zero, Real.sin_zero, zero_mul, Finset.sum_const_zero, add_zero])
    (fun y y0 y1 hW hC a b hb i c hc hbc s hs => by
      have A := hA y0 y1
      have F := Fl_upd cs χ hb hc hbc
      have hy : y ∈ Set.Icc 0 T := ⟨y0.le, y1⟩
      have K : Wk cs χ (zz y) (ka χ.order y) (G y) hM := fun a1 ha1 w1 hw1 b1 hb1 ht1 c1 hc1 => by
        have e1 := nm_sta A.k0 hw1
        rw [e1] at ht1 ⊢
        have := hW ⟨lab cs χ ha1, lab_mem cs χ ha1⟩ (lab cs χ hb1) (lab_mem cs χ hb1) _ ((tr y0 y1 ⟨lab cs χ ha1, lab_mem cs χ ha1⟩ (lab cs χ hb1) _).2 ht1) ⟨c1, hc1⟩
        rw [ev_sta cs χ hM A.hz G ha1 _ hc1]
        have h9 : nn cs χ a1 c1 y ⬝ᵥ (fun i => -((ka χ.order y)⁻¹ * w1 i).im) ≤ ht cs χ G a1 c1 y := this
        linarith
      have Kc : Cv cs χ (zz y) (ka χ.order y) := fun b1 hb1 v => by
        obtain ⟨c1, hc1, d, d0, hd⟩ := hC ⟨lab cs χ hb1, lab_mem cs χ hb1⟩ v
        refine ⟨fun j => (c1 j).1, hc1, d, d0, fun i => ?_⟩
        have := congrFun hd i
        rw [this, Finset.sum_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, ka_im]; rfl
      have Kd : Nd cs χ (zz y) (ka χ.order y) (G y) hM := fun a1 ha1 b1 hb1 => by
        obtain ⟨s1, hs1⟩ := vtx_ex (n := fun c : Lab cs => nn cs χ a1 c.1 y) (h := fun c => ht cs χ G a1 c.1 y) (b := lab cs χ hb1) (det_nn cs χ hM y0.le (hle y1) ha1 hb1)
        exact ⟨_, sta_nm A.k0 a1 s1, (tr y0 y1 ⟨lab cs χ ha1, lab_mem cs χ ha1⟩ (lab cs χ hb1) s1).1 hs1⟩
      have h5 := no_flat cs χ hM A (h0 y hy) (hR y hy) K Kc Kd (hRow y y0 y1) (hbase a) (sta_nm A.k0 (base a) s) F ((tr y0 y1 a b s).1 hs)
      rw [Function.update_self, ev_sta cs χ hM A.hz G (hbase a) s c.2] at h5
      change nn cs χ (base a) c.1 y ⬝ᵥ s < ht cs χ G (base a) c.1 y
      linarith) x ⟨x0.le, x1⟩
  have A := hA x0 x1
  have e1 := nm_sta A.k0 hw
  rw [e1] at ht' ⊢
  have h5 := main ⟨lab cs χ ha, lab_mem cs χ ha⟩ (lab cs χ hb) (lab_mem cs χ hb) _ ((tr x0 x1 ⟨lab cs χ ha, lab_mem cs χ ha⟩ (lab cs χ hb) _).2 ht') ⟨c, hc⟩ fun j h => hcb j (congrArg Subtype.val h)
  rw [ev_sta cs χ hM A.hz G ha _ hc]
  have h9 : nn cs χ a c x ⬝ᵥ (fun i => -((ka χ.order x)⁻¹ * w i).im) < ht cs χ G a c x := h5
  linarith

end Pa

end FANSTART

/-! ## Part 13. The places of the lifts -/

namespace FANSTART

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix
open FANCHAR (Lists lft num IsWindow)
open FANTRUNC (ip)
open HXT41 (levIdx)
open FANTIGHT (Ug)

section Pl
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

open Classical in
/-- the height of a label: the height of the node of its place -/
noncomputable def Hlb (H : B → ℝ) (c : B →₀ ℝ) : ℝ := if h : ∃ x : ℕ × B, x.1 ≤ χ.order + 1 ∧ bit χ x.2 = x.1 % 2 ∧ rt cs χ x = c then H (Classical.choose h).2 else 0

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

include hω hM in
theorem Hlb_rt (H : B → ℝ) {t : ℕ} {i : B} (ht : t ≤ χ.order + 1) (hi : bit χ i = t % 2) : Hlb cs χ H (rt cs χ (t, i)) = H i := by
  have hex : ∃ x : ℕ × B, x.1 ≤ χ.order + 1 ∧ bit χ x.2 = x.1 % 2 ∧ rt cs χ x = rt cs χ (t, i) := ⟨(t, i), ht, hi, rfl⟩
  unfold Hlb
  rw [dif_pos hex]
  obtain ⟨h1, h2, h3⟩ := Classical.choose_spec hex
  rw [rt_inj cs χ hω hM h1 ht h2 hi h3]

/-- the lift `m` of the label `c` is the place `(T, i)` -/
structure Dc (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (st : B → B) (c : B →₀ ℝ) (m : ℤ) (T : ℕ) (i : B) : Prop where
  t : FANCHAR.time χ c m = T
  b : bit χ i = T % 2
  r : lft χ m c = rt cs χ (T, i)
  w : lft χ m (xv χ c) = (1 / 2 : ℝ) • lv cs χ ω (T, i)
  H : ∀ H : B → ℝ, (∀ j, H (st j) = H j) → Hlb cs χ H c = H i

include hω hM in
theorem dc_zero (st : B → B) {t : ℕ} {i : B} (ht : t ≤ χ.order + 1) (hi : bit χ i = t % 2) : rt cs χ (t, i) ∈ aPos cs ∧ Dc cs χ ω st (rt cs χ (t, i)) 0 t i := by
  have hl : FANPOLY.lab cs χ (t / 2) i = rt cs χ (t, i) := rt_lab cs χ hω hi
  have h6 : 2 * (t / 2) + bit χ i ≤ χ.order + 1 := by omega
  refine ⟨rt_aPos cs χ hω hM ht hi, ?_, hi, lft0 cs χ _, ?_, fun H _ => Hlb_rt cs χ hω hM H ht hi⟩
  · rw [time0, HXT41.levIdx_eq cs hM χ ht (rt_lev cs χ hω hM ht hi)]
  · rw [lft0, ← hl, lab_xv cs χ hM hω _ _ h6, wt_xw cs χ hi]; rfl

variable {st : B → B} (hs1 : ∀ j, (bit χ j + bit χ (st j) + χ.order) % 2 = 0)
  (hs2 : ∀ j q, bit χ j = (q + χ.order) % 2 → lv cs χ ω (q + χ.order, j) = -lv cs χ ω (q, st j))

include hω hs1 hs2 in
theorem Dc.up {c : B →₀ ℝ} {m : ℤ} {T : ℕ} {i i' : B} (D : Dc cs χ ω st c m T i) (h : st i' = i) : Dc cs χ ω st c (m + 1) (T + (χ.order + 2)) i' := by
  have hb := D.b
  have h1 := hs1 i'
  have h2 := bit_le χ i'
  rw [h] at h1
  have h3 : bit χ i' = (T + 2 + χ.order) % 2 := by have := bit_le χ i; omega
  refine ⟨?_, by omega, ?_, ?_, fun H hH => by rw [D.H H hH, ← h, hH]⟩
  · rw [FANTWO.time_succ, D.t]; push_cast; ring
  · rw [FANFLIP.lft_succ, D.r, ← rt_two, show T + (χ.order + 2) = T + 2 + χ.order by ring, rt_star cs χ hω hs1 hs2 i' (T + 2) h3, h]
  · rw [FANFLIP.lft_succ, D.w, map_smul, ← lv_two, show T + (χ.order + 2) = T + 2 + χ.order by ring, hs2 i' (T + 2) h3, h, smul_neg]

include hω hM hs1 hs2 in
theorem dc_place (T : ℕ) : ∀ i, bit χ i = T % 2 → ∃ c m, c ∈ aPos cs ∧ Dc cs χ ω st c m T i := by
  induction T using Nat.strong_induction_on with
  | _ T ih =>
    intro i hi
    by_cases h : T ≤ χ.order + 1
    · exact ⟨_, 0, dc_zero cs χ hω hM st h hi⟩
    · obtain ⟨T', rfl⟩ : ∃ T', T = T' + (χ.order + 2) := ⟨T - (χ.order + 2), by omega⟩
      have h1 := hs1 i
      have := bit_le χ (st i)
      obtain ⟨c, m, hc, D⟩ := ih T' (by omega) (st i) (by omega)
      exact ⟨c, m + 1, hc, D.up cs χ hω hs1 hs2 rfl⟩

include hω hM hs1 hs2 in
theorem dc_lift {c : B →₀ ℝ} (hc : c ∈ aPos cs) {m : ℤ} {T : ℕ} (hT : FANCHAR.time χ c m = T) : ∃ i, Dc cs χ ω st c m T i := by
  obtain ⟨⟨t, i⟩, ht, hi, hr⟩ := rt_surj cs χ hω hM hc
  obtain ⟨-, D0⟩ := dc_zero cs χ hω hM st ht hi
  dsimp only at ht hi D0
  rw [hr] at D0
  have hl : (levIdx χ c : ℤ) = t := by rw [← time0]; exact D0.t
  have key : ∀ n : ℕ, ∃ i, Dc cs χ ω st c n (t + n * (χ.order + 2)) i := fun n => by
    induction n with
    | zero => exact ⟨i, by simpa using D0⟩
    | succ n ihn =>
      obtain ⟨i, D⟩ := ihn
      have := D.up cs χ hω hs1 hs2 (i' := st i) (st_st hω hs1 hs2 i)
      refine ⟨st i, ?_⟩
      rw [show t + (n + 1) * (χ.order + 2) = t + n * (χ.order + 2) + (χ.order + 2) by ring, show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring]
      exact this
  have hm : 0 ≤ m := by
    by_contra hn
    have : m ≤ -1 := by omega
    unfold FANCHAR.time at hT
    rw [hl] at hT
    have ht' : (t : ℤ) ≤ χ.order + 1 := by exact_mod_cast ht
    have hT' : (0 : ℤ) ≤ T := by positivity
    nlinarith
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  obtain ⟨i, D⟩ := key n
  have e : t + n * (χ.order + 2) = T := by
    have := D.t.symm.trans hT; exact_mod_cast this
  exact ⟨i, e ▸ D⟩

include χ in
theorem rt_injT {T : ℕ} {i j : B} (h : rt cs χ (T, i) = rt cs χ (T, j)) : i = j := by
  by_contra hne
  have h0 : ∀ v : B →₀ ℝ, v = v := fun _ => rfl
  have h1 : simpleRoot i = simpleRoot j := by
    have := congrArg (ϱ (xw cs χ T)⁻¹) h
    unfold rt at this
    simpa [F16.Glue.geometricRepresentation_inv_apply_apply] using this
  have h2 := DFunLike.congr_fun h1 i
  simp [F16.simpleRoot, hne, Ne.symm hne] at h2

include hω hM hs1 hs2 in
theorem Hlb_R {H : B → ℝ} (hH : ∀ j, H (st j) = H j) {c : B →₀ ℝ} (hc : c ∈ aPos cs) : Hlb cs χ H (Rphi χ c) = Hlb cs χ H c := by
  obtain ⟨n1, n2⟩ := FANCHAR.num_R cs χ hM hc
  have hR : Rphi χ c ∈ aPos cs := (F47.Shared.rphi_bijOn cs χ).mapsTo hc
  obtain ⟨i, D⟩ := dc_lift cs χ hω hM hs1 hs2 hc (m := 0) (T := levIdx χ c) (by rw [time0])
  obtain ⟨j, D'⟩ := dc_lift cs χ hω hM hs1 hs2 hR (m := num χ (Rphi χ c) c + 1) (T := levIdx χ c + 2) (by rw [FANTWO.time_succ, n2]; push_cast; ring)
  have e : rt cs χ (levIdx χ c + 2, j) = rt cs χ (levIdx χ c + 2, i) := by
    have h1 := D.r
    rw [lft0] at h1
    rw [← D'.r, FANFLIP.lft_succ, n1, map_neg, neg_neg, rt_two, ← h1]
  rw [D'.H H hH, D.H H hH, rt_injT cs χ e]

include hω hM in
theorem Hlb_pos {H : B → ℝ} (Hp : ∀ j, 0 < H j) {c : B →₀ ℝ} (hc : c ∈ aPos cs) : 0 < Hlb cs χ H c := by
  obtain ⟨⟨t, i⟩, ht, hi, hr⟩ := rt_surj cs χ hω hM hc
  rw [← hr, Hlb_rt cs χ hω hM H ht hi]; exact Hp i

/-! ### The mesh relation -/

include hω in
theorem gam_bit {i j : B} (h : FANPERRON.Gam M i j ≠ 0) {s : ℕ} (hi : bit χ i = s % 2) : bit χ j = (s + 1) % 2 := by
  by_contra hn
  have h1 := FANTIGHT.Ug_place (cs := cs) (χ := χ) hω 1 s i j hi
  rw [if_neg hn, FANTIGHT.Ug_one, FANO3.Gam_symm] at h1
  exact h h1

include hω in
theorem mesh_lv {i : B} {s : ℕ} (hi : bit χ i = s % 2) : lv cs χ ω (s, i) + lv cs χ ω (s + 2, i) = ∑ j, FANPERRON.Gam M i j • lv cs χ ω (s + 1, j) := by
  conv_lhs => rw [frame (cs := cs) (χ := χ) hω (s + 1) (lv cs χ ω (s, i) + lv cs χ ω (s + 2, i))]
  exact Finset.sum_congr rfl fun j _ => by rw [up_eq (cs := cs) hω hi, FANTIGHT.Gam_app]

include hω in
theorem mesh {i : B} {s : ℕ} (hi : bit χ i = s % 2) : rt cs χ (s, i) + rt cs χ (s + 2, i) = ∑ j, FANPERRON.Gam M i j • rt cs χ (s + 1, j) := by
  have h1 := mesh_lv cs χ hω hi
  have h2 := mesh_lv cs χ hω (i := i) (s := s + 2) (by omega)
  have h3 := two_rt cs χ hω (q := s) (j := i) hi
  have h4 := two_rt cs χ hω (q := s + 2) (j := i) (by omega)
  refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
  show (2 : ℝ) • (rt cs χ (s, i) + rt cs χ (s + 2, i)) = (2 : ℝ) • ∑ j, FANPERRON.Gam M i j • rt cs χ (s + 1, j)
  rw [smul_add, h3, h4, Finset.smul_sum]
  have h5 : ∀ j, (2 : ℝ) • FANPERRON.Gam M i j • rt cs χ (s + 1, j) = FANPERRON.Gam M i j • lv cs χ ω (s + 1, j) - FANPERRON.Gam M i j • lv cs χ ω (s + 2 + 1, j) := fun j => by
    by_cases h : FANPERRON.Gam M i j = 0
    · rw [h]; simp
    · rw [smul_comm, two_rt cs χ hω (gam_bit cs χ hω h hi), smul_sub, show s + 1 + 2 = s + 2 + 1 by ring]
  rw [Finset.sum_congr rfl fun j _ => h5 j, Finset.sum_sub_distrib, ← h1, ← h2]; abel

/-- a row of a matrix applied to vectors -/
noncomputable def Wc (A : Matrix B B ℝ) (f : B → B →₀ ℝ) (l : B) : B →₀ ℝ := ∑ j, A l j • f j

theorem Wc_mul (A C : Matrix B B ℝ) (f : B → B →₀ ℝ) (l : B) : Wc (A * C) f l = ∑ a, A l a • Wc C f a := by
  unfold Wc
  simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

theorem Wc_sub (A C : Matrix B B ℝ) (f : B → B →₀ ℝ) (l : B) : Wc (A - C) f l = Wc A f l - Wc C f l := by
  unfold Wc; simp only [Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem Wc_one (f : B → B →₀ ℝ) (l : B) : Wc (1 : Matrix B B ℝ) f l = f l := by
  unfold Wc; simp [Matrix.one_apply]

theorem Wc_zero (f : B → B →₀ ℝ) (l : B) : Wc (0 : Matrix B B ℝ) f l = 0 := by unfold Wc; simp

theorem Wc_rec (Γ : Matrix B B ℝ) (r : ℕ) (f : B → B →₀ ℝ) (l : B) : Wc (VV Γ (r + 2)) f l = ∑ a, Γ l a • Wc (VV Γ (r + 1)) f a - Wc (VV Γ r) f l := by
  rw [← Wc_mul, ← Wc_sub]; rfl

theorem VV_two (Γ : Matrix B B ℝ) : VV Γ 2 = Γ := by simp [VV]

include hω in
theorem evo1 (S : ℕ) : ∀ (r : ℕ) (l : B), bit χ l = (S + r + 1) % 2 →
    rt cs χ (S + r + 1, l) = Wc (VV (FANPERRON.Gam M) (r + 1)) (fun j => rt cs χ (S + 1, j)) l - Wc (VV (FANPERRON.Gam M) r) (fun j => rt cs χ (S, j)) l := by
  intro r
  induction r using Nat.twoStepInduction with
  | zero => intro l hl; show _ = Wc (1 : Matrix B B ℝ) _ l - Wc (0 : Matrix B B ℝ) _ l; rw [Wc_one, Wc_zero, sub_zero]
  | one =>
    intro l hl
    show _ = _ - Wc (1 : Matrix B B ℝ) _ l
    rw [Wc_one, VV_two, eq_sub_iff_add_eq, add_comm]
    exact mesh cs χ hω (by omega)
  | more r h1 h2 =>
    intro l hl
    have h3 := mesh cs χ hω (i := l) (s := S + r + 1) (by omega)
    rw [show S + (r + 2) + 1 = S + r + 1 + 2 by ring]
    rw [← eq_sub_iff_add_eq'] at h3
    rw [h3, Wc_rec _ (r + 1), Wc_rec _ r, h1 l (by omega)]
    have h4 : ∀ j, FANPERRON.Gam M l j • rt cs χ (S + r + 1 + 1, j) = FANPERRON.Gam M l j • Wc (VV (FANPERRON.Gam M) (r + 2)) (fun j => rt cs χ (S + 1, j)) j - FANPERRON.Gam M l j • Wc (VV (FANPERRON.Gam M) (r + 1)) (fun j => rt cs χ (S, j)) j := fun j => by
      by_cases h : FANPERRON.Gam M l j = 0
      · rw [h]; simp
      · rw [← smul_sub, ← h2 j (by have := gam_bit cs χ hω h (s := S + r + 1) (by omega); omega)]; rfl
    rw [Finset.sum_congr rfl fun j _ => h4 j, Finset.sum_sub_distrib]; abel

include hω in
theorem evo2 : ∀ (r S : ℕ) (l : B), bit χ l = S % 2 →
    rt cs χ (S, l) = Wc (VV (FANPERRON.Gam M) (r + 1)) (fun j => rt cs χ (S + r, j)) l - Wc (VV (FANPERRON.Gam M) r) (fun j => rt cs χ (S + r + 1, j)) l := by
  intro r
  induction r using Nat.twoStepInduction with
  | zero => intro S l hl; show _ = Wc (1 : Matrix B B ℝ) _ l - Wc (0 : Matrix B B ℝ) _ l; rw [Wc_one, Wc_zero, sub_zero]; rfl
  | one =>
    intro S l hl
    show _ = _ - Wc (1 : Matrix B B ℝ) _ l
    rw [Wc_one, VV_two, eq_sub_iff_add_eq]
    exact mesh cs χ hω hl
  | more r h1 h2 =>
    intro S l hl
    have h3 := mesh cs χ hω (i := l) (s := S) hl
    rw [← eq_sub_iff_add_eq] at h3
    rw [h3, Wc_rec _ (r + 1), Wc_rec _ r, h1 (S + 2) l (by omega)]
    have h4 : ∀ j, FANPERRON.Gam M l j • rt cs χ (S + 1, j) = FANPERRON.Gam M l j • Wc (VV (FANPERRON.Gam M) (r + 2)) (fun j => rt cs χ (S + (r + 2), j)) j - FANPERRON.Gam M l j • Wc (VV (FANPERRON.Gam M) (r + 1)) (fun j => rt cs χ (S + (r + 2) + 1, j)) j := fun j => by
      by_cases h : FANPERRON.Gam M l j = 0
      · rw [h]; simp
      · rw [← smul_sub, h2 (S + 1) j (gam_bit cs χ hω h hl), show S + 1 + (r + 1) = S + (r + 2) by ring]
    rw [Finset.sum_congr rfl fun j _ => h4 j, Finset.sum_sub_distrib, show S + 2 + r = S + (r + 2) by ring]; abel

end Pl

end FANSTART

/-! ## Part 14. The flip condition at the angle 0 -/

namespace FANSTART

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix
open FANCHAR (Lists lft num IsWindow)
open FANTRUNC (ip)
open HXT41 (levIdx)
open FANTIGHT (Ug)

section Pl
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)
variable {st : B → B} (hs1 : ∀ j, (bit χ j + bit χ (st j) + χ.order) % 2 = 0)
  (hs2 : ∀ j q, bit χ j = (q + χ.order) % 2 → lv cs χ ω (q + χ.order, j) = -lv cs χ ω (q, st j))
variable {b b' : B → B →₀ ℝ} {i0 : B}

include hω hM hs1 hs2 in
/-- the places of a flip -/
theorem Fl.pl (F : Fl cs χ b b' i0) : ∃ (t T : ℕ) (i i' : B) (q : ℤ) (κ : B → ℝ) (N : B → ℤ) (te : B → ℕ) (je : B → B), (T : ℤ) = t + dd cs χ (b i0) (b' i0) ∧ χ.order + 2 ≤ t ∧ κ i0 < 0 ∧ te i0 = t ∧ je i0 = i ∧
    (∀ e, e ≠ i0 → κ e ≠ 0 → t < te e ∧ te e < T) ∧ (∀ e, T ≤ te e + χ.order ∧ te e ≤ T + 1) ∧ (∀ e, Dc cs χ ω st (b e) (N e) (te e) (je e)) ∧ Dc cs χ ω st (b' i0) q T i' ∧
    rt cs χ (T, i') = ∑ e, κ e • rt cs χ (te e, je e) ∧ ∀ e, κ e = gc cs χ b (b' i0) e := by
  classical
  obtain ⟨q, κ, N, h1, h2, h3, h4, h5, h6, -⟩ := F.gy cs χ hM 1
  obtain ⟨d2, dh⟩ := F.dd2 cs χ hM
  have hmb := fun e => FANCHAR.mem_ap cs χ F.l e
  have ht : FANCHAR.time χ (b i0) 1 = ((levIdx χ (b i0) + (χ.order + 2) : ℕ) : ℤ) := by unfold FANCHAR.time; push_cast; ring
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ dd cs χ (b i0) (b' i0) by linarith)
  set t : ℕ := levIdx χ (b i0) + (χ.order + 2) with hts
  have hT : FANCHAR.time χ (b' i0) q = ((t + d : ℕ) : ℤ) := by rw [h1, ht, hd]; push_cast; ring
  have hw : ∀ e, ∃ n : ℤ, (κ e ≠ 0 ∨ e = i0 → n = N e) ∧ ((t + d : ℕ) : ℤ) - χ.order ≤ FANCHAR.time χ (b e) n ∧ FANCHAR.time χ (b e) n ≤ ((t + d : ℕ) : ℤ) + 1 := fun e => by
    by_cases h : κ e ≠ 0 ∨ e = i0
    · refine ⟨N e, fun _ => rfl, ?_⟩
      by_cases h' : e = i0
      · rw [h', h3, ht]; push_cast; constructor <;> linarith
      · have := h4 e h' (h.resolve_right h'); rw [ht, hT] at this; push_cast at this ⊢; constructor <;> linarith
    · obtain ⟨n, n1, n2⟩ := FANTWO.winnum cs χ hM F.l (((t + d : ℕ) : ℤ) - χ.order) e
      exact ⟨n, fun h' => absurd h' h, n1, by linarith⟩
  choose N' n0 n1 n2 using hw
  have hnn : ∀ e, 0 ≤ FANCHAR.time χ (b e) (N' e) := fun e => by have := n1 e; push_cast at this; have : (χ.order : ℤ) + 2 ≤ t := by rw [hts]; push_cast; linarith [(levIdx χ (b i0)).cast_nonneg (α := ℤ)]
                                                                 linarith
  choose te hte using fun e => Int.eq_ofNat_of_zero_le (hnn e)
  choose je hje using fun e => dc_lift cs χ hω hM hs1 hs2 (hmb e) (hte e)
  obtain ⟨i', D'⟩ := dc_lift cs χ hω hM hs1 hs2 (FANCHAR.mem_ap cs χ F.l' i0) hT
  have ht0 : te i0 = t := by have := hte i0; rw [n0 i0 (Or.inr rfl), h3, ht] at this; exact_mod_cast this.symm
  refine ⟨t, t + d, je i0, i', q, κ, N', te, je, by rw [hd]; push_cast; ring, by omega, h2, ht0, rfl, fun e he hk => ?_, fun e => ?_, hje, D', ?_, h6⟩
  · have := h4 e he hk
    rw [← n0 e (Or.inl hk), ht, hT, hte e] at this
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  · have a1 := n1 e; have a2 := n2 e
    rw [hte e] at a1 a2
    constructor <;> [skip; exact_mod_cast a2]
    have : ((t + d : ℕ) : ℤ) ≤ te e + χ.order := by linarith
    exact_mod_cast this
  · rw [← D'.r, h5]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hk : κ e = 0
    · rw [hk, zero_smul, zero_smul]
    · rw [← (hje e).r, n0 e (Or.inl hk)]

/-! ### The flip condition at the angle 0 -/

/-- the sign of the node `j` in the frame `s + 1` -/
noncomputable def sg (s : ℕ) (j : B) : ℝ := if bit χ j = (s + 1) % 2 then 1 else -1

/-- the vector with the height `H` on the places of the times `s` and `s + 1` -/
noncomputable def RR (ω : B → B →₀ ℝ) (H : B → ℝ) (s : ℕ) : B →₀ ℝ := ∑ j, (sg cs χ s j * H j) • lv cs χ ω (s + 1, j)

include hω in
theorem RR_pr (H : B → ℝ) (s : ℕ) (j : B) : ⟪rt cs χ (s + 1, j), RR cs χ ω H s⟫ = sg cs χ s j * H j := by
  unfold RR
  rw [map_sum, Finset.sum_eq_single j]
  · rw [map_smul, pr_same cs χ hω, if_pos rfl, smul_eq_mul, mul_one]
  · intro a _ ha; rw [map_smul, pr_same cs χ hω, if_neg (Ne.symm ha), smul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

include hω in
theorem RR_next (H : B → ℝ) {s : ℕ} {j : B} (hj : bit χ j = (s + 1) % 2) : ⟪rt cs χ (s + 1, j), RR cs χ ω H s⟫ = H j := by
  rw [RR_pr cs χ hω, sg, if_pos hj, one_mul]

include hω in
theorem RR_this (H : B → ℝ) {s : ℕ} {j : B} (hj : bit χ j = s % 2) : ⟪rt cs χ (s, j), RR cs χ ω H s⟫ = H j := by
  have h1 := RR_pr cs χ hω H s j
  rw [rt_flip cs χ hω s hj, map_neg, LinearMap.neg_apply, sg, if_neg (by omega)] at h1
  linarith

include hω in
theorem RR_diff (H : B → ℝ) (s : ℕ) : RR cs χ ω H (s + 1) - RR cs χ ω H s = ∑ i, (if bit χ i = s % 2 then 2 * H i - (FANPERRON.Gam M *ᵥ H) i else 0) • lv cs χ ω (s + 2, i) := by
  conv_lhs => rw [frame (cs := cs) (χ := χ) hω (s + 2) (RR cs χ ω H (s + 1) - RR cs χ ω H s)]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [map_sub, RR_pr cs χ hω H (s + 1) j]
  have hb := bit_le χ j
  by_cases h : bit χ j = s % 2
  · have h1 := mesh cs χ hω h
    rw [if_pos h, sg, if_pos (by omega), eq_sub_iff_add_eq'.2 h1, map_sub, LinearMap.sub_apply, RR_this cs χ hω H h, map_sum, LinearMap.sum_apply]
    have h2 : ∀ a, ⟪FANPERRON.Gam M j a • rt cs χ (s + 1, a), RR cs χ ω H s⟫ = FANPERRON.Gam M j a * H a := fun a => by
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      by_cases h3 : FANPERRON.Gam M j a = 0
      · rw [h3, zero_mul, zero_mul]
      · rw [RR_next cs χ hω H (gam_bit cs χ hω h3 h)]
    rw [Finset.sum_congr rfl fun a _ => h2 a]
    show _ = 2 * H j - ∑ a, FANPERRON.Gam M j a * H a
    ring
  · have h1 := rt_flip cs χ hω (s + 1) (j := j) (by omega)
    rw [if_neg h, sg, if_neg (by omega), h1, map_neg, LinearMap.neg_apply, RR_next cs χ hω H (by omega)]
    ring

include hω hM hs1 hs2 in
/-- **the flip condition at the angle 0** -/
theorem flat0 {H : B → ℝ} (hH : ∀ j, H (st j) = H j) (he : ∀ i, 0 < 2 * H i - (FANPERRON.Gam M *ᵥ H) i) (F : Fl cs χ b b' i0) :
    ∑ e, gc cs χ b (b' i0) e * Hlb cs χ H (b e) < Hlb cs χ H (b' i0) := by
  classical
  obtain ⟨t, T, i, i', q, κ, N, te, je, hT, ht2, hk0, hte, hje, hin, hwin, D, D', hY, hg⟩ := F.pl cs χ hω hM hs1 hs2
  obtain ⟨d2, dh⟩ := F.dd2 cs χ hM
  have hmb := fun e => FANCHAR.mem_ap cs χ F.l e
  have hYm := FANCHAR.mem_ap cs χ F.l' i0
  have htT : t + 2 ≤ T := by have : ((t + 2 : ℕ) : ℤ) ≤ T := by rw [hT]; push_cast; linarith
                             exact_mod_cast this
  have hTt : T ≤ t + χ.order := by have : (T : ℤ) ≤ ((t + χ.order : ℕ) : ℤ) := by rw [hT]; push_cast; linarith
                                   exact_mod_cast this
  let R := RR cs χ ω H
  let Fs : ℕ → ℝ := fun s => ∑ e, κ e * (if te e < s then ⟪rt cs χ (te e, je e), R s⟫ else H (je e))
  have hge : ∀ e, κ e ≠ 0 → t ≤ te e := fun e hk => by
    by_cases h : e = i0
    · rw [h, hte]
    · exact (hin e h hk).1.le
  have hlt : ∀ e, κ e ≠ 0 → te e < T := fun e hk => by
    by_cases h : e = i0
    · rw [h, hte]; omega
    · exact (hin e h hk).2
  have F0 : Fs t = ∑ e, gc cs χ b (b' i0) e * Hlb cs χ H (b e) := Finset.sum_congr rfl fun e _ => by
    rw [(D e).H H hH, ← hg e]
    by_cases hk : κ e = 0
    · rw [hk, zero_mul, zero_mul]
    · rw [if_neg (not_lt.2 (hge e hk))]
  have F1 : Fs T = Hlb cs χ H (b' i0) := by
    rw [D'.H H hH, ← RR_this cs χ hω H D'.b, hY, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    by_cases hk : κ e = 0
    · rw [hk, zero_mul, zero_mul]
    · rw [if_pos (hlt e hk)]
  let E : ℕ → B → ℝ := fun s i => if bit χ i = s % 2 then 2 * H i - (FANPERRON.Gam M *ᵥ H) i else 0
  have hstep : ∀ s, Fs (s + 1) - Fs s = ∑ i, E s i * ∑ e, (if te e < s + 1 then κ e * ⟪rt cs χ (te e, je e), lv cs χ ω (s + 2, i)⟫ else 0) := fun s => by
    have e1 : ∀ e, κ e * (if te e < s + 1 then ⟪rt cs χ (te e, je e), R (s + 1)⟫ else H (je e)) - κ e * (if te e < s then ⟪rt cs χ (te e, je e), R s⟫ else H (je e)) =
        if te e < s + 1 then κ e * ⟪rt cs χ (te e, je e), R (s + 1) - R s⟫ else 0 := fun e => by
      rw [map_sub]
      by_cases h1 : te e < s
      · rw [if_pos (by omega), if_pos h1, if_pos (by omega)]; ring
      · by_cases h2 : te e < s + 1
        · have h3 : te e = s := by omega
          have hb := (D e).b
          rw [if_pos h2, if_neg h1, if_pos h2, h3, RR_this cs χ hω H (h3 ▸ hb)]; ring
        · rw [if_neg h2, if_neg h1, if_neg h2, sub_self]
    show ∑ e, _ - ∑ e, _ = _
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun e _ => e1 e, RR_diff cs χ hω H s]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : te e < s + 1
    · rw [if_pos h, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [if_pos h, map_smul, smul_eq_mul]; ring
    · rw [if_neg h]; symm
      exact Finset.sum_eq_zero fun a _ => by rw [if_neg h, mul_zero]
  have hE : ∀ s i, 0 ≤ E s i := fun s i => by show 0 ≤ ite _ _ _; split_ifs; exacts [(he i).le, le_rfl]
  have mono : ∀ s, t ≤ s → s + 1 ≤ T → Fs s ≤ Fs (s + 1) := fun s h1 h2 => by
    have h3 : 0 ≤ Fs (s + 1) - Fs s := by
      rw [hstep s]
      refine Finset.sum_nonneg fun a _ => ?_
      by_cases ha : bit χ a = s % 2
      · refine mul_nonneg (hE s a) ?_
        obtain ⟨y, m, hy, Dy⟩ := dc_place cs χ hω hM hs1 hs2 (s + 2) a (by omega)
        have Q := (FANTRUNC.unitProof_FANTRUNC B W M cs hM χ b F.l (b' i0) hYm y hy q m (by rw [D'.t, Dy.t]; omega) (by rw [D'.t, Dy.t]; omega) N κ
          (fun e => by rw [D'.t, (D e).t]; have := hwin e; omega) (by rw [D'.r, hY]; exact Finset.sum_congr rfl fun e _ => by rw [(D e).r])).2.1
        refine Q.trans_eq (Finset.sum_congr rfl fun e _ => ?_)
        rw [(D e).t, Dy.t, (D e).r, Dy.w]
        have hip : ip M (rt cs χ (te e, je e)) ((1 / 2 : ℝ) • lv cs χ ω (s + 2, a)) = ⟪rt cs χ (te e, je e), lv cs χ ω (s + 2, a)⟫ := by
          unfold ip; rw [map_smul, smul_eq_mul]; ring
        rw [hip]
        by_cases h4 : te e < s + 1
        · rw [if_pos (by exact_mod_cast (by omega : te e < s + 2)), if_pos h4]
        · rw [if_neg h4]
          by_cases h5 : te e = s + 1
          · rw [if_pos (by exact_mod_cast (by omega : te e < s + 2)), h5]
            have hb := (D e).b
            rw [h5] at hb
            have h6 := rt_flip cs χ hω (s + 1) (j := je e) hb
            rw [← neg_eq_iff_eq_neg] at h6
            rw [← h6, map_neg, LinearMap.neg_apply, pr_same cs χ hω, if_neg (by rintro h7; rw [h7] at hb; omega), neg_zero, mul_zero]
          · rw [if_neg (by exact_mod_cast (by omega : ¬ te e < s + 2))]
      · have : E s a = 0 := if_neg ha
        rw [this, zero_mul]
    linarith
  have hfirst : Fs t < Fs (t + 1) := by
    have hbi : bit χ i = t % 2 := by have := (D i0).b; rwa [hte, hje] at this
    have h3 : Fs (t + 1) - Fs t = -κ i0 * (2 * H i - (FANPERRON.Gam M *ᵥ H) i) := by
      rw [hstep t]
      have e1 : ∀ a, ∑ e, (if te e < t + 1 then κ e * ⟪rt cs χ (te e, je e), lv cs χ ω (t + 2, a)⟫ else 0) = κ i0 * ⟪rt cs χ (t, i), lv cs χ ω (t + 2, a)⟫ := fun a => by
        rw [Finset.sum_eq_single i0]
        · rw [hte, hje, if_pos (by omega)]
        · intro e _ hne
          by_cases hk : κ e = 0
          · rw [hk]; simp
          · rw [if_neg (by have := (hin e hne hk).1; omega)]
        · intro h; exact absurd (Finset.mem_univ i0) h
      rw [Finset.sum_eq_single i]
      · rw [e1, antisym cs χ hω hbi (by omega), pr_same cs χ hω, if_pos rfl]
        show (if _ then _ else _) * _ = _
        rw [if_pos hbi]; ring
      · intro a _ ha
        rw [e1]
        by_cases hba : bit χ a = t % 2
        · rw [antisym cs χ hω hbi (by omega), pr_same cs χ hω, if_neg ha]; ring
        · show (if _ then _ else _) * _ = _
          rw [if_neg hba, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i) h
    have := mul_pos (neg_pos.2 hk0) (he i)
    linarith
  rw [← F0, ← F1]
  refine hfirst.trans_le ?_
  have : ∀ n, t + 1 + n ≤ T → Fs (t + 1) ≤ Fs (t + 1 + n) := fun n => by
    induction n with
    | zero => intro _; exact le_rfl
    | succ n ih => intro h; exact (ih (by omega)).trans (mono _ (by omega) (by omega))
  have h := this (T - (t + 1)) (by omega)
  rwa [show t + 1 + (T - (t + 1)) = T by omega] at h

end Pl

end FANSTART

/-! ## Part 15. The row condition -/

namespace FANSTART

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix
open FANCHAR (Lists lft num IsWindow)
open HXT41 (levIdx)
open FANTIGHT (Ug)

/-- the inequality behind the row condition -/
theorem row_ineq {S C s c a a' p p' m Hi Hl r : ℝ} (hC : 0 < C) (hm : 0 < m) (hs : 0 ≤ s) (sc : s * s + c * c = 1)
    (h1 : S * a - C * a' + m * ((c * C + s * S) * r + (s * C - c * S) * Hi) ≤ Hl) (h2 : -(S * p) - C * p' + m * ((c * C - s * S) * r + (s * C + c * S) * Hi) ≤ Hl)
    (hR : 0 < 2 * C * (m * Hi) - ((C * c - S * s) * a + (C * c + S * s) * p + 2 * s * Hl)) :
    m * Hi + c * (a + p) - s * (a' + p') - m * ((c * c - s * s) * Hi - 2 * s * c * r) < 2 * (m * Hi) := by
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hs
  have key : C * (m * Hi + c * (a + p) - s * (a' + p') - m * ((c * c - s * s) * Hi - 2 * s * c * r)) < C * (2 * (m * Hi)) := by
    have e : m * Hi - m * ((c * c - s * s) * Hi) = 2 * (s * s) * (m * Hi) := by linear_combination (m * Hi) * (-sc)
    nlinarith [h3, hR, e, congrArg (fun x => C * x) e]
  exact lt_of_mul_lt_mul_left key hC.le

section Pl
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)
variable {st : B → B} (hs1 : ∀ j, (bit χ j + bit χ (st j) + χ.order) % 2 = 0)
  (hs2 : ∀ j q, bit χ j = (q + χ.order) % 2 → lv cs χ ω (q + χ.order, j) = -lv cs χ ω (q, st j))
variable {b b' : B → B →₀ ℝ} {i0 : B}

include hω hM hs1 hs2 in
/-- a flip of the distance 2 replaces the place `(t, i)` by `(t + 2, i)`, and the cluster contains all neighbours at the time `t + 1` -/
theorem Fl.two (F : Fl cs χ b b' i0) (hd : dd cs χ (b i0) (b' i0) = 2) : ∃ (t : ℕ) (i : B) (p q : ℤ), χ.order + 2 ≤ t ∧ Dc cs χ ω st (b i0) p t i ∧ Dc cs χ ω st (b' i0) q (t + 2) i ∧
    ∀ j, FANPERRON.Gam M i j ≠ 0 → ∃ e n, Dc cs χ ω st (b e) n (t + 1) j := by
  classical
  obtain ⟨t, T, i, i', q, κ, N, te, je, hT, ht2, hk0, hte, hje, hin, -, D, D', hY, -⟩ := F.pl cs χ hω hM hs1 hs2
  have hT2 : T = t + 2 := by rw [hd] at hT; omega
  subst hT2
  have hbi : bit χ i = t % 2 := by have := (D i0).b; rwa [hte, hje] at this
  have hbi' : bit χ i' = t % 2 := by have := D'.b; omega
  have hm := mesh cs χ hω hbi'
  rw [← eq_sub_iff_add_eq'] at hm
  rw [hm] at hY
  have hflip : ∀ a, bit χ a = t % 2 → rt cs χ (t, a) = -rt cs χ (t + 1, a) := fun a ha => by rw [rt_flip cs χ hω t ha, neg_neg]
  -- pair with the weights of the frame `t + 1`
  have pairL : ∀ a, ⟪∑ j, FANPERRON.Gam M i' j • rt cs χ (t + 1, j) - rt cs χ (t, i'), lv cs χ ω (t + 1, a)⟫ = FANPERRON.Gam M i' a + if i' = a then 1 else 0 := fun a => by
    rw [map_sub, LinearMap.sub_apply, hflip i' hbi', map_neg, LinearMap.neg_apply, pr_same cs χ hω, sub_neg_eq_add, map_sum, LinearMap.sum_apply, Finset.sum_eq_single a]
    · rw [map_smul, LinearMap.smul_apply, pr_same cs χ hω, if_pos rfl, smul_eq_mul, mul_one]
    · intro x _ hx; rw [map_smul, LinearMap.smul_apply, pr_same cs χ hω, if_neg hx, smul_zero]
    · intro h; exact absurd (Finset.mem_univ a) h
  have term : ∀ a e, ⟪κ e • rt cs χ (te e, je e), lv cs χ ω (t + 1, a)⟫ = if e = i0 then -κ i0 * (if i = a then 1 else 0) else κ e * (if je e = a then 1 else 0) := fun a e => by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    by_cases he : e = i0
    · rw [if_pos he, he, hte, hje, hflip i hbi, map_neg, LinearMap.neg_apply, pr_same cs χ hω]; ring
    · rw [if_neg he]
      by_cases hk : κ e = 0
      · rw [hk, zero_mul, zero_mul]
      · have := hin e he hk
        rw [show te e = t + 1 by omega, pr_same cs χ hω]
  have pairR : ∀ a, FANPERRON.Gam M i' a + (if i' = a then 1 else 0) = ∑ e, if e = i0 then -κ i0 * (if i = a then 1 else 0) else κ e * (if je e = a then 1 else 0) := fun a => by
    rw [← pairL a, hY, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun e _ => term a e
  have hii : i' = i := by
    have h1 := pairR i'
    rw [if_pos rfl, FANTIGHT.Gam_app, if_pos rfl, zero_add, Finset.sum_eq_single i0] at h1
    · by_contra hne
      rw [if_pos rfl, if_neg (Ne.symm hne), mul_zero] at h1; exact one_ne_zero h1
    · intro e _ he
      rw [if_neg he]
      by_cases hk : κ e = 0
      · rw [hk, zero_mul]
      · have h2 := hin e he hk
        have h3 := (D e).b
        rw [if_neg (by rintro h4; rw [h4] at h3; omega), mul_zero]
    · intro h; exact absurd (Finset.mem_univ i0) h
  subst hii
  refine ⟨t, i', N i0, q, ht2, ?_, D', fun j hj => ?_⟩
  · have := D i0; rwa [hte, hje] at this
  · have h1 := pairR j
    have h5 : i' ≠ j := by rintro rfl; rw [FANTIGHT.Gam_app, if_pos rfl] at hj; exact hj rfl
    rw [if_neg h5, add_zero] at h1
    rw [h1] at hj
    obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    by_cases h2 : e = i0
    · rw [if_pos h2, mul_zero] at he; exact absurd rfl he
    · rw [if_neg h2] at he
      have h3 := hin e h2 (left_ne_zero_of_mul he)
      have h4 : je e = j := by by_contra h; rw [if_neg h, mul_zero] at he; exact he rfl
      have := D e
      rw [h4, show te e = t + 1 by omega] at this
      exact ⟨e, _, this⟩

/-- the data that the row condition uses: `1 ≤ k_i ≤ h/2`, `i ↦ i*` is an involution, and the matrices `U_(j-1)(Γ)`, `j ≤ h`, have entries `≥ 0` -/
structure RData (h : ℕ) (Γ : Matrix B B ℝ) (st : B → B) (k : B → ℕ) : Prop where
  stst : ∀ i, st (st i) = i
  nn : ∀ j, j ≤ h → ∀ a b, 0 ≤ VV Γ j a b
  k1 : ∀ i, 1 ≤ k i
  k2 : ∀ i, 2 * k i ≤ h

include hω hM hs1 hs2 in
/-- **the row condition**: the walls of the distance 2 do not become flat when `N_φ H < 2 H` -/
theorem row_ok {k : B → ℕ} {l : B → B} {m : B → ℝ} (D : RData χ.order (FANPERRON.Gam M) st k) (V : ∀ i, Vd M χ.order i (k i - 1) (l i) (m i)) {φ : ℝ} (p0 : 0 < φ) (p1 : ((χ.order : ℝ) + 2) * φ ≤ Real.pi)
    {H : B → ℝ} (K : InK χ.order (FANPERRON.Gam M) st k l φ H) : Row cs χ (zz φ) (ka χ.order φ) (Hlb cs χ H) hM := by
  classical
  intro b b' i0 F hd μ hμ hW
  have A := ang_ex χ.order p0 p1
  have hz := A.hz
  obtain ⟨Hp, hH, hRw⟩ := K
  obtain ⟨t, i, p, q, ht2, Dx, Dy, hE⟩ := F.two cs χ hω hM hs1 hs2 hd
  have hk1 := D.k1 i
  have hk2 := D.k2 i
  have h4 : 2 ≤ χ.order := by omega
  have hstst := D.stst
  have Vi := V i
  obtain ⟨-, hm0, hrow, -⟩ := V i
  rw [show k i - 1 + 1 = k i by omega] at hrow
  have hrec : ∀ j, VV (FANPERRON.Gam M) (k i + 1) (l i) j + VV (FANPERRON.Gam M) (k i - 1) (l i) j = m i * FANPERRON.Gam M i j := fun j => by
    have := Vi.rec j; rwa [show k i - 1 + 2 = k i + 1 by omega] at this
  have hsup1 : ∀ j, VV (FANPERRON.Gam M) (k i + 1) (l i) j ≠ 0 → FANPERRON.Gam M i j ≠ 0 := fun j hj h0 => by
    have h1 := hrec j
    have h2 := D.nn (k i + 1) (by omega) (l i) j
    have h3 := D.nn (k i - 1) (by omega) (l i) j
    rw [h0, mul_zero] at h1; exact hj (by linarith)
  have hsup2 : ∀ j, VV (FANPERRON.Gam M) (k i - 1) (l i) j ≠ 0 → FANPERRON.Gam M i j ≠ 0 := fun j hj h0 => by
    have h1 := hrec j
    have h2 := D.nn (k i + 1) (by omega) (l i) j
    have h3 := D.nn (k i - 1) (by omega) (l i) j
    rw [h0, mul_zero] at h1; exact hj (by linarith)
  have hbl : bit χ (l i) = (t + (k i - 1)) % 2 := Vi.col hω Dx.b
  -- the values of the neighbours
  have hν : ∀ j, ∃ v : ℂ, FANPERRON.Gam M i j ≠ 0 → v.re = H j ∧ ∀ s : ℤ, s ≤ t → (t : ℤ) + 1 ≤ s + χ.order + 1 → Ph cs χ hM (zz φ) F.l μ s (rt cs χ (t + 1, j)) = zz φ ^ (-((t : ℤ) + 1)) * v := fun j => by
    by_cases hj : FANPERRON.Gam M i j = 0
    · exact ⟨0, fun h => absurd hj h⟩
    · obtain ⟨e, n, De⟩ := hE j hj
      refine ⟨μ e, fun _ => ⟨by rw [hμ, De.H H hH], fun s h1 h2 => ?_⟩⟩
      have h3 := De.t
      push_cast at h3
      rw [← De.r, Ph_spec cs χ hM (zz φ) F.l μ (by rw [h3]; linarith) (by rw [h3]; linarith), h3]
  choose ν hν using hν
  have hsum : ∀ (g : B → ℝ), (∀ j, g j ≠ 0 → FANPERRON.Gam M i j ≠ 0) → ∀ s : ℤ, s ≤ t → (t : ℤ) + 1 ≤ s + χ.order + 1 →
      Ph cs χ hM (zz φ) F.l μ s (∑ j, g j • rt cs χ (t + 1, j)) = zz φ ^ (-((t : ℤ) + 1)) * ∑ j, (g j : ℂ) * ν j := fun g hg s h1 h2 => by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Complex.real_smul]
    by_cases hj : g j = 0
    · rw [hj]; simp
    · rw [(hν j (hg j hj)).2 s h1 h2]; ring
  have hsre : ∀ (g : B → ℝ), (∀ j, g j ≠ 0 → FANPERRON.Gam M i j ≠ 0) → (∑ j, (g j : ℂ) * ν j).re = ∑ j, g j * H j := fun g hg => by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.re_ofReal_mul]
    by_cases hj : g j = 0
    · rw [hj, zero_mul, zero_mul]
    · rw [(hν j (hg j hj)).1]
  have hx : ∀ s : ℤ, s ≤ t → (t : ℤ) ≤ s + χ.order + 1 → Ph cs χ hM (zz φ) F.l μ s (rt cs χ (t, i)) = zz φ ^ (-(t : ℤ)) * μ i0 := fun s h1 h2 => by
    rw [← Dx.r, Ph_spec cs χ hM (zz φ) F.l μ (by rw [Dx.t]; exact h1) (by rw [Dx.t]; exact h2), Dx.t]
  have hmx : ∀ T, Wc (VV (FANPERRON.Gam M) (k i)) (fun j => rt cs χ (T, j)) (l i) = m i • rt cs χ (T, i) := fun T => by
    unfold Wc
    rw [Finset.sum_eq_single i]
    · rw [hrow, if_pos rfl]
    · intro a _ ha; rw [hrow, if_neg ha, zero_smul]
    · intro h; exact absurd (Finset.mem_univ i) h
  set AA : ℂ := ∑ j, (VV (FANPERRON.Gam M) (k i + 1) (l i) j : ℂ) * ν j with hAA
  set CC : ℂ := ∑ j, (VV (FANPERRON.Gam M) (k i - 1) (l i) j : ℂ) * ν j with hCC
  set GG : ℂ := ∑ j, (FANPERRON.Gam M i j : ℂ) * ν j with hGG
  have hAC : AA + CC = (m i : ℂ) * GG := by
    rw [hAA, hCC, hGG, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← add_mul, ← mul_assoc, ← Complex.ofReal_add, ← Complex.ofReal_mul, hrec j]
  -- the first place of the carrier
  obtain ⟨c1, m1, hc1, D1⟩ := dc_place cs χ hω hM hs1 hs2 (t + k i + 1) (l i) (by omega)
  have ev1 : ev cs χ hM (zz φ) F.l μ c1 = zz φ ^ (k i : ℤ) * AA - (m i : ℂ) * (zz φ ^ ((k i : ℤ) + 1) * μ i0) := by
    rw [ev_lift cs χ hM _ F.l hz μ c1 m1, D1.t, D1.r, evo1 cs χ hω t (k i) (l i) (by omega), hmx, map_sub, map_smul, Complex.real_smul]
    have e1 := hsum _ hsup1 (((t + k i + 1 : ℕ) : ℤ) - χ.order) (by omega) (by omega)
    rw [show Wc (VV (FANPERRON.Gam M) (k i + 1)) (fun j => rt cs χ (t + 1, j)) (l i) = ∑ j, VV (FANPERRON.Gam M) (k i + 1) (l i) j • rt cs χ (t + 1, j) from rfl, e1, hx _ (by omega) (by omega), mul_sub, ← mul_assoc, ← zpow_add₀ hz,
      show ((t + k i + 1 : ℕ) : ℤ) + -((t : ℤ) + 1) = k i by push_cast; ring, mul_left_comm, ← mul_assoc (zz φ ^ _) (zz φ ^ _), ← zpow_add₀ hz, show ((t + k i + 1 : ℕ) : ℤ) + -(t : ℤ) = (k i : ℤ) + 1 by push_cast; ring]
  -- the second place
  obtain ⟨S, hS⟩ : ∃ S, S + (k i - 1) = t := ⟨t - (k i - 1), by omega⟩
  have hbS : bit χ (l i) = S % 2 := by omega
  have hsl := hs1 (l i)
  have hble := bit_le χ (st (l i))
  obtain ⟨c2, m2, hc2, D2⟩ := dc_place cs χ hω hM hs1 hs2 (S + χ.order) (st (l i)) (by omega)
  have ev2 : ev cs χ hM (zz φ) F.l μ c2 = zz φ ^ ((χ.order : ℤ) - k i) * CC - (m i : ℂ) * (zz φ ^ ((χ.order : ℤ) + 1 - k i) * μ i0) := by
    have e2 := evo2 cs χ hω (k i - 1) S (l i) hbS
    rw [hS, show k i - 1 + 1 = k i by omega, hmx] at e2
    rw [ev_lift cs χ hM _ F.l hz μ c2 m2, D2.t, D2.r, rt_star cs χ hω hs1 hs2 (st (l i)) S (by omega), hstst, e2, neg_sub, map_sub, map_smul, Complex.real_smul]
    have e1 := hsum _ hsup2 (((S + χ.order : ℕ) : ℤ) - χ.order) (by omega) (by omega)
    rw [show Wc (VV (FANPERRON.Gam M) (k i - 1)) (fun j => rt cs χ (t + 1, j)) (l i) = ∑ j, VV (FANPERRON.Gam M) (k i - 1) (l i) j • rt cs χ (t + 1, j) from rfl, e1, hx _ (by omega) (by omega), mul_sub, ← mul_assoc, ← zpow_add₀ hz,
      show ((S + χ.order : ℕ) : ℤ) + -((t : ℤ) + 1) = χ.order - k i by omega, mul_left_comm, ← mul_assoc (zz φ ^ _) (zz φ ^ _), ← zpow_add₀ hz, show ((S + χ.order : ℕ) : ℤ) + -(t : ℤ) = (χ.order : ℤ) + 1 - k i by omega]
  -- the label `y`
  have evy : ev cs χ hM (zz φ) F.l μ (b' i0) = zz φ ^ (1 : ℤ) * GG - zz φ ^ (2 : ℤ) * μ i0 := by
    have hme := mesh cs χ hω Dx.b
    rw [← eq_sub_iff_add_eq'] at hme
    rw [ev_lift cs χ hM _ F.l hz μ (b' i0) q, Dy.t, Dy.r, hme, map_sub, hsum _ (fun j h => h) _ (by push_cast; linarith) (by push_cast; linarith), hx _ (by push_cast; linarith) (by push_cast; linarith), mul_sub, ← mul_assoc, ← mul_assoc, ← zpow_add₀ hz, ← zpow_add₀ hz,
      show ((t + 2 : ℕ) : ℤ) + -((t : ℤ) + 1) = 1 by push_cast; ring, show ((t + 2 : ℕ) : ℤ) + -(t : ℤ) = 2 by push_cast; ring]
  have w1 := hW c1 hc1
  have w2 := hW c2 hc2
  rw [ev1, D1.H H hH] at w1
  rw [ev2, D2.H H hH, hH] at w2
  have reA : AA.re = hh (FANPERRON.Gam M) H (l i) (k i + 1) := hsre _ hsup1
  have reC : CC.re = hh (FANPERRON.Gam M) H (l i) (k i - 1) := hsre _ hsup2
  have hXre : (μ i0).re = H i := by rw [hμ, Dx.H H hH]
  have hhk : hh (FANPERRON.Gam M) H (l i) (k i) = m i * H i := by
    show ∑ j, VV (FANPERRON.Gam M) (k i) (l i) j * H j = _
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hrow, if_neg hj, zero_mul]) (fun hi => absurd (Finset.mem_univ i) hi), hrow, if_pos rfl]
  have hRi := hRw i
  unfold Rw at hRi
  rw [hhk, hh_one, ← reA, ← reC] at hRi
  -- trigonometry
  set σ : ℝ := ((χ.order : ℝ) / 2 - k i) * φ with hσ
  have hk2' : 2 * (k i : ℝ) ≤ χ.order := by exact_mod_cast hk2
  have hord : (2 : ℝ) ≤ χ.order := by exact_mod_cast h4
  have hk0 : (0 : ℝ) ≤ k i := by positivity
  have hC : 0 < Real.cos σ := Real.cos_pos_of_mem_Ioo ⟨by rw [hσ]; nlinarith [Real.pi_pos], by rw [hσ]; nlinarith⟩
  have hs0 : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi p0.le (by nlinarith)
  have hsc : Real.sin φ * Real.sin φ + Real.cos φ * Real.cos φ = 1 := by have := Real.sin_sq_add_cos_sq φ; nlinarith
  have t1 : ∀ (n : ℤ) (Z : ℂ), (ka χ.order φ * (zz φ ^ n * Z)).re = -Real.sin (((n : ℝ) - χ.order / 2) * φ) * Z.re - Real.cos (((n : ℝ) - χ.order / 2) * φ) * Z.im := fun n Z => by
    rw [← mul_assoc, Complex.mul_re, ka_re, ka_im]
  have t2 : ∀ (n : ℤ) (Z : ℂ), (zz φ ^ n * Z).re = Real.cos (n * φ) * Z.re - Real.sin (n * φ) * Z.im := fun n Z => by
    rw [zz_pow, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [mul_sub, Complex.sub_re, mul_left_comm (ka χ.order φ) ((m i : ℝ) : ℂ), Complex.re_ofReal_mul, t1, t1, hXre] at w1 w2
  rw [show (((k i : ℤ) : ℝ) - χ.order / 2) * φ = -σ by rw [hσ]; push_cast; ring, show (((((k i : ℤ) + 1 : ℤ)) : ℝ) - χ.order / 2) * φ = φ - σ by rw [hσ]; push_cast; ring,
    Real.sin_neg, Real.cos_neg, Real.sin_sub, Real.cos_sub] at w1
  rw [show ((((χ.order : ℤ) - k i : ℤ) : ℝ) - χ.order / 2) * φ = σ by rw [hσ]; push_cast; ring, show ((((χ.order : ℤ) + 1 - k i : ℤ) : ℝ) - χ.order / 2) * φ = φ + σ by rw [hσ]; push_cast; ring,
    Real.sin_add, Real.cos_add] at w2
  rw [show ((χ.order : ℝ) / 2 - k i + 1) * φ = σ + φ by rw [hσ]; ring, show ((χ.order : ℝ) / 2 - k i - 1) * φ = σ - φ by rw [hσ]; ring, Real.cos_add, Real.cos_sub] at hRi
  have fin := row_ineq (S := Real.sin σ) (C := Real.cos σ) (s := Real.sin φ) (c := Real.cos φ) (a := AA.re) (a' := AA.im) (p := CC.re) (p' := CC.im) (m := m i) (Hi := H i) (Hl := H (l i)) (r := (μ i0).im)
    hC hm0 hs0 hsc (by linarith) (by linarith) (by linarith)
  have g1 : AA.re + CC.re = m i * GG.re := by rw [← Complex.add_re, hAC, Complex.re_ofReal_mul]
  have g2 : AA.im + CC.im = m i * GG.im := by rw [← Complex.add_im, hAC, Complex.im_ofReal_mul]
  rw [g1, g2] at fin
  have hf : Hlb cs χ H (b i0) = H i := Dx.H H hH
  rw [hf, Complex.add_re, evy, Complex.sub_re, t2, t2, hXre]
  push_cast
  rw [one_mul, Real.cos_two_mul', Real.sin_two_mul]
  refine lt_of_mul_lt_mul_left ?_ hm0.le
  nlinarith [fin]

end Pl

end FANSTART

/-! ## Part 16. A wall of the fan at the angle theta -/

namespace FANSTART

open F1 F16 F74 F76 FANCHAR FANTRUNC FANCUTF FANTWO FANO3 SGAL SGAL.Gal
open FANPAIRS FANPOLY FANREAL
open VIII93U (zL ang ang_pos ang_mul zL_apply)
open FANRHO (lv rt)
open HXT41 (levIdx)

section End1
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

theorem half_ang : (χ.order : ℝ) / 2 * ang χ = Real.pi / 2 - ang χ := by have := ang_mul χ; linarith

/-- `κ = z` at the angle `θ` -/
theorem ka_ang : ka χ.order (ang χ) = zz (ang χ) := by
  have h1 := ka_re χ.order (ang χ) 0
  have h2 := ka_im χ.order (ang χ) 0
  rw [zpow_zero, mul_one, show (((0 : ℤ) : ℝ) - (χ.order : ℝ) / 2) * ang χ = ang χ - Real.pi / 2 by have := half_ang cs χ; push_cast; linarith] at h1 h2
  rw [Real.sin_sub_pi_div_two, neg_neg] at h1
  rw [Real.cos_sub_pi_div_two] at h2
  unfold zz
  exact Complex.ext (by rw [h1, Complex.exp_ofReal_mul_I_re]) (by rw [h2, Complex.exp_ofReal_mul_I_im])

theorem zz_L : zz (ang χ) ^ ((χ.order : ℤ) + 2) = -1 := by
  rw [zz_pow, show ((((χ.order : ℤ) + 2 : ℤ) : ℝ) * ang χ) = Real.pi by have := ang_mul χ; push_cast; linarith, Complex.exp_pi_mul_I]

/-- the complex form of a linear function on `V ⊕ iV` -/
noncomputable def Lam (L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ) : (B →₀ ℝ) →ₗ[ℝ] ℂ where
  toFun v := ((2 * L (v, 0) : ℝ) : ℂ) - Complex.I * ((2 * L (0, v) : ℝ) : ℂ)
  map_add' u v := by
    rw [show ((u + v, 0) : (B →₀ ℝ) × (B →₀ ℝ)) = (u, 0) + (v, 0) by simp, show ((0, u + v) : (B →₀ ℝ) × (B →₀ ℝ)) = (0, u) + (0, v) by simp, map_add, map_add]
    push_cast; ring
  map_smul' r v := by
    rw [show ((r • v, 0) : (B →₀ ℝ) × (B →₀ ℝ)) = r • (v, 0) by simp, show ((0, r • v) : (B →₀ ℝ) × (B →₀ ℝ)) = r • (0, v) by simp, map_smul, map_smul, RingHom.id_apply, Complex.real_smul]
    simp only [smul_eq_mul]; push_cast; ring

theorem Lam_re (L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ) (n : ℤ) (v : B →₀ ℝ) : (zz (ang χ) ^ n * Lam L v).re = 2 * L (zL χ n v) := by
  have e : zL χ n v = Real.cos (n * ang χ) • ((v, 0) : (B →₀ ℝ) × (B →₀ ℝ)) + Real.sin (n * ang χ) • ((0, v) : (B →₀ ℝ) × (B →₀ ℝ)) := by rw [zL_apply]; simp
  rw [e, map_add, map_smul, map_smul, zz_pow, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  show _ * (((2 * L (v, 0) : ℝ) : ℂ) - Complex.I * ((2 * L (0, v) : ℝ) : ℂ)).re - _ * (((2 * L (v, 0) : ℝ) : ℂ) - Complex.I * ((2 * L (0, v) : ℝ) : ℂ)).im = _
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_mul_re, Complex.I_mul_im, smul_eq_mul]
  ring

variable {a b b' : B → B →₀ ℝ} {G G' : Matrix B B ℝ}

include hM in
/-- the values on the second cluster are the values of the state -/
theorem tr_val (ha : Lists χ a) (hb : Lists χ b) (hG : IsWindow χ a b G) {σ : ℤ} {r : W} (hr : IsTrans χ a b G σ r) (Λ : (B →₀ ℝ) →ₗ[ℝ] ℂ) (u : B → ℂ)
    (hu : ∀ i m, σ ≤ time χ (a i) m → time χ (a i) m ≤ σ + χ.order + 1 → Λ (lft χ m (xv χ (a i))) = zz (ang χ) ^ (-time χ (a i) m) * u i) {j : B} {m : ℤ}
    (h1 : σ ≤ time χ (b j) m) (h2 : time χ (b j) m ≤ σ + χ.order + 1) : zz (ang χ) ^ (time χ (b j) m) * Λ (ϱ r (lft χ m (xv χ (b j)))) = ev cs χ hM (zz (ang χ)) ha u (b j) := by
  have hz : zz (ang χ) ≠ 0 := Complex.exp_ne_zero _
  have hord := χ.order.cast_nonneg (α := ℤ)
  have hbj := mem_ap cs χ hb j
  rw [ev_exp cs χ hM (zz (ang χ)) ha hz u (m := m) (expl cs χ hG j m) (fun i _ => numwin cs χ hM ha hb i j m), hr j m h1 h2]
  unfold yG yv
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Complex.real_smul]
  by_cases hg : G i j = 0
  · simp [hg]
  · obtain ⟨g1, g2⟩ := gc_uniq cs χ hM ha hbj (expl cs χ hG j m) (fun i _ => numwin cs χ hM ha hb i j m) i
    have g3 := gc_le cs χ hM ha hbj (j := i) (by rw [← g1]; exact hg)
    have g4 := g2 hg
    obtain ⟨n1, n2⟩ := numwin cs χ hM ha hb i j m
    set n := m + num χ (a i) (b j) with hn
    rw [mul_left_comm]
    congr 1
    split_ifs with hs
    · rw [hu i n hs (by linarith), ← mul_assoc, ← zpow_add₀ hz]; rfl
    · have ht : time χ (a i) (n + 1) = time χ (a i) n + (χ.order + 2) := time_succ cs χ _ _
      rw [lft_gam, map_neg, hu i (n + 1) (by rw [ht]; linarith) (by rw [ht]; linarith [not_le.1 hs]), ht, show -(time χ (a i) n + ((χ.order : ℤ) + 2)) = -time χ (a i) n + -((χ.order : ℤ) + 2) by ring, zpow_add₀ hz, zpow_neg _ ((χ.order : ℤ) + 2), zz_L cs χ,
        sub_eq_add_neg, zpow_add₀ hz]
      norm_num
      ring

/-- the strict stars at the angle `θ` -/
def SS (Hv : (B →₀ ℝ) → ℝ) : Prop := ∀ (a : B → B →₀ ℝ) (ha : Lists χ a) (w : B → ℂ), Nm (ka χ.order (ang χ)) Hv a w → ∀ b, Lists χ b →
  (∀ j, (ev cs χ hM (zz (ang χ)) ha w (b j)).re = Hv (b j)) → ∀ c ∈ aPos cs, (∀ j, b j ≠ c) → (ev cs χ hM (zz (ang χ)) ha w c).re < Hv c

/-- **a wall in terms of a linear function**: a linear function that is tight at the first cluster `a` and at the second cluster `b'` is strictly below the height at the other labels -/
theorem cross {Hv : (B →₀ ℝ) → ℝ} (S : SS cs χ hM Hv) (ha : Lists χ a) (hb : Lists χ b) (hb' : Lists χ b') (hG : IsWindow χ a b G) (hG' : IsWindow χ a b' G') {σ : ℤ} {gf r r' : W} (hr : IsTrans χ a b G σ r) (hr' : IsTrans χ a b' G' σ r')
    (L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ) (ta : ∀ i m, σ ≤ time χ (a i) m → time χ (a i) m ≤ σ + χ.order + 1 → 2 * L (zL χ (time χ (a i) m) (ϱ gf (lft χ m (xv χ (a i))))) = Hv (a i))
    (tb : ∀ j m, σ ≤ time χ (b' j) m → time χ (b' j) m ≤ σ + χ.order + 1 → 2 * L (zL χ (time χ (b' j) m + 1) (ϱ (gf * r') (lft χ m (xv χ (b' j))))) = Hv (b' j)) {i0 : B} (hx : ∀ j, b' j ≠ b i0) {m : ℤ}
    (h1 : σ ≤ time χ (b i0) m) (h2 : time χ (b i0) m ≤ σ + χ.order + 1) : 2 * L (zL χ (time χ (b i0) m + 1) (ϱ (gf * r) (lft χ m (xv χ (b i0))))) < Hv (b i0) := by
  have hz : zz (ang χ) ≠ 0 := Complex.exp_ne_zero _
  let Λ : (B →₀ ℝ) →ₗ[ℝ] ℂ := (Lam L).comp (ϱ gf)
  choose N n0 n1 using fun i => winnum cs χ hM ha σ i
  let u : B → ℂ := fun i => zz (ang χ) ^ (time χ (a i) (N i)) * Λ (lft χ (N i) (xv χ (a i)))
  have hu : ∀ i m, σ ≤ time χ (a i) m → time χ (a i) m ≤ σ + χ.order + 1 → Λ (lft χ m (xv χ (a i))) = zz (ang χ) ^ (-time χ (a i) m) * u i := fun i m k0 k1 => by
    have e : N i = m := time_inj cs χ (n0 i) (n1 i) k0 k1
    show _ = _ * (zz (ang χ) ^ (time χ (a i) (N i)) * Λ (lft χ (N i) (xv χ (a i))))
    rw [e, ← mul_assoc, ← zpow_add₀ hz, neg_add_cancel, zpow_zero, one_mul]
  let w : B → ℂ := fun i => zz (ang χ) * u i
  have hw : Nm (ka χ.order (ang χ)) Hv a w := fun i => by
    show ((ka χ.order (ang χ))⁻¹ * (zz (ang χ) * u i)).re = _
    rw [ka_ang, inv_mul_cancel_left₀ hz]
    show (zz (ang χ) ^ (time χ (a i) (N i)) * Lam L (ϱ gf (lft χ (N i) (xv χ (a i))))).re = _
    rw [Lam_re, ta i _ (n0 i) (n1 i)]
  have hew : ∀ c ∈ aPos cs, ev cs χ hM (zz (ang χ)) ha w c = zz (ang χ) * ev cs χ hM (zz (ang χ)) ha u c := fun c hc => by
    rw [ev_gc cs χ hM _ hz ha _ hc, ev_gc cs χ hM _ hz ha _ hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by show _ * (_ * (zz (ang χ) * u i)) = _; ring
  have val : ∀ (d : B → B →₀ ℝ) (Gd : Matrix B B ℝ) (hd : Lists χ d) (hGd : IsWindow χ a d Gd) (rd : W) (hrd : IsTrans χ a d Gd σ rd) (j : B) (n : ℤ), σ ≤ time χ (d j) n → time χ (d j) n ≤ σ + χ.order + 1 →
      2 * L (zL χ (time χ (d j) n + 1) (ϱ (gf * rd) (lft χ n (xv χ (d j))))) = (ev cs χ hM (zz (ang χ)) ha w (d j)).re := fun d Gd hd hGd rd hrd j n k0 k1 => by
    have h3 := tr_val cs χ hM ha hd hGd hrd Λ u hu k0 k1
    rw [hew _ (mem_ap cs χ hd j), ← h3, ← Lam_re, zpow_add₀ hz, zpow_one, F16.Glue.geometricRepresentation_mul_apply]
    show _ = (zz (ang χ) * (_ * Lam L (ϱ gf _))).re
    congr 1; ring
  rw [val b G hb hG r hr i0 m h1 h2]
  refine S a ha w hw b' hb' (fun j => ?_) _ (mem_ap cs χ hb i0) hx
  obtain ⟨n, k0, k1⟩ := winnum cs χ hM hb' σ j
  rw [← val b' G' hb' hG' r' hr' j n k0 k1, tb j n k0 k1]

end End1

end FANSTART

/-! ## Part 17. Strict stars give a convex function on the fan -/

namespace FANSTART

open F1 F16 F74 F76 FANCHAR FANTRUNC FANCUTF FANTWO FANO3 SGAL SGAL.Gal
open FANPAIRS FANPOLY FANREAL
open VIII93U (zL ang ang_pos ang_mul zL_apply xw bit_le)
open FANRHO
open HXT41 (levIdx)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section End2
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

include hω hM hk in
/-- the value of `f_H` at the ray of a lift of a label -/
theorem f_val {st : B → B} (hs1 : ∀ j, (bit χ j + bit χ (st j) + χ.order) % 2 = 0) (hs2 : ∀ j q, bit χ j = (q + χ.order) % 2 → lv cs χ ω (q + χ.order, j) = -lv cs χ ω (q, st j))
    {H : B → ℝ} (hH : ∀ j, H (st j) = H j) {f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (hf : LinearOnCones cs χ ω k f) (hv : ∀ (n : ℤ) (g : W) (i : B), f (zL χ n (ϱ g (ω i))) = H i)
    {c : B →₀ ℝ} (hc : c ∈ aPos cs) (o : Bool) {m : ℤ} (hm : 0 ≤ FANCHAR.time χ c m) (g : W) : 2 * f (xiRay χ k ⟨o, cls c m (ϱ g (lft χ m (xv χ c)))⟩) = Hlb cs χ H c := by
  obtain ⟨T, hT⟩ := Int.eq_ofNat_of_zero_le hm
  obtain ⟨i, D⟩ := dc_lift cs χ hω hM hs1 hs2 hc hT
  have e : (2 : ℝ) • xiRay χ k ⟨o, cls c m (ϱ g (lft χ m (xv χ c)))⟩ = zL χ (FANCHAR.time χ c m + (if o then 1 else 0)) (ϱ (g * xw cs χ T) (ω i)) := by
    rw [ray_cls cs χ hM hk hc o m, ← map_smul, D.w, ← map_smul, smul_smul]
    norm_num
    rfl
  rw [ray_val hω hM hk hf hv e, D.H H hH]; ring

theorem ray_Zv (hk : IsDecoration cs χ k) {v : XiVtx B} (h : v.vtx ∈ F11.verts (cpf cs χ)) : xiRay χ k (FANZETA.Zv χ v) = ROTCM.rotL B (Real.pi / ((χ.order : ℝ) + 2)) (xiRay χ k v) := by
  obtain ⟨b, v⟩ := v
  cases b
  · exact FANZETA.ray_true χ k v
  · exact FANZETA.ray_R0 cs χ k hk h

include hω hM hk in
/-- **strict stars at the angle `θ` give a convex function on the fan** -/
theorem convex_end {H : B → ℝ} (hst : ∀ (i i' : B) (g : W), ω i' = -ϱ g (ω i) → H i' = H i) (S : SS cs χ hM (Hlb cs χ H)) : ConvexAt cs χ ω k H := by
  classical
  obtain ⟨st, hs1, hs2⟩ := FANRHO.star_ex cs χ hω hM
  have hH : ∀ j, H (st j) = H j := fun j => by
    obtain ⟨q, hq⟩ : ∃ q, bit χ j = (q + χ.order) % 2 := ⟨bit χ j + χ.order, by have := bit_le χ j; omega⟩
    have h3 := hs2 j q hq
    refine hst j (st j) ((xw cs χ q)⁻¹ * xw cs χ (q + χ.order)) ?_
    unfold lv at h3
    rw [F16.Glue.geometricRepresentation_mul_apply, h3, map_neg, F16.Glue.geometricRepresentation_inv_apply_apply, neg_neg]
  obtain ⟨f, hf, hv⟩ := f_ex hω hM hk hst
  refine ⟨f, hf, hv, ?_⟩
  have hF := FANTIGHT.fan hω hM hk
  have hsub : ∀ {c}, c ∈ facets (Xi cs χ ω k) → ∀ v ∈ c, {v} ∈ Xi cs χ ω k := fun hc v hvc => hF.1.2 _ (Finset.mem_filter.1 hc).1 _ (Finset.singleton_subset_iff.2 hvc)
  have hvx : ∀ {v : XiVtx B}, {v} ∈ Xi cs χ ω k → v.vtx ∈ F11.verts (cpf cs χ) := fun h => F74.Def.mem_verts_of_mem_Xi cs χ ω k h (Finset.mem_singleton_self _)
  have hrayc : ∀ {c : Finset (XiVtx B)} {v}, v ∈ c → xiRay χ k v ∈ coneOf (xiRay χ k) c := fun h => by have := cone_pt (ρ := xiRay χ k) h zero_le_one; rwa [one_smul] at this
  have L0 : ∀ c : Finset (XiVtx B), ∃ L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, c ∈ facets (Xi cs χ ω k) → ∀ z ∈ coneOf (xiRay χ k) c, f z = L z := fun c => by
    by_cases h : c ∈ facets (Xi cs χ ω k)
    · obtain ⟨L, hL⟩ := hf _ ⟨c, (Finset.mem_filter.1 h).1, rfl⟩; exact ⟨L, fun _ => hL⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose L hL using L0
  have hLr : ∀ {c}, c ∈ facets (Xi cs χ ω k) → ∀ v ∈ c, L c (xiRay χ k v) = f (xiRay χ k v) := fun hc v hvc => (hL _ hc _ (hrayc hvc)).symm
  -- the value of `f` does not change under the rotation of the fan
  have hrot : ∀ v, {v} ∈ Xi cs χ ω k → f (xiRay χ k (FANZETA.Zv χ v)) = f (xiRay χ k v) := fun v h => by
    obtain ⟨n, g, i, e⟩ := FANTIGHT.ray_fwd hω hM hk h
    have e2 : (2 : ℝ) • xiRay χ k (FANZETA.Zv χ v) = zL χ (1 + n) (ϱ g (ω i)) := by
      rw [ray_Zv cs χ hk (hvx h), ← map_smul, e, zL_apply, zL_apply, ROTCM.rotL_apply]
      have ea : ((1 + n : ℤ) : ℝ) * ang χ = Real.pi / ((χ.order : ℝ) + 2) + n * ang χ := by unfold ang; push_cast; ring
      rw [ea, Real.cos_add, Real.sin_add]
      ext1 <;> simp only [smul_smul, ← sub_smul, ← add_smul]
    rw [ray_val hω hM hk hf hv e, ray_val hω hM hk hf hv e2]
  -- the walls of the second copy
  have wall : ∀ c ∈ facets (Xi cs χ ω k), ∀ w, (⟨true, w⟩ : XiVtx B) ∈ c → ∃ c' ∈ facets (Xi cs χ ω k), (∀ x ∈ c.erase ⟨true, w⟩, L c' (xiRay χ k x) = L c (xiRay χ k x)) ∧ L c' (xiRay χ k ⟨true, w⟩) < L c (xiRay χ k ⟨true, w⟩) := by
    intro c hc w hw
    obtain ⟨c', ⟨hc', hne, hs⟩, -⟩ := FANEX.closed cs χ hM hω k hk c hc _ hw
    refine ⟨c', hc', fun x hx => by rw [hLr hc' x (hs hx), hLr hc x (Finset.mem_of_mem_erase hx)], ?_⟩
    obtain ⟨a, b, b', i0, ha, hb, hb', hE, hx, hr, hfr⟩ := flip cs χ hM hω hk hc hc' hne hw rfl hs
    obtain ⟨gf, g, g', f1, f2, f3, f4, f5⟩ := hfr 0
    obtain ⟨G, hG, -⟩ := ((unitProof_FANCHAR B W M cs hM χ).1 a b ha hb).1
    obtain ⟨G', hG', -⟩ := ((unitProof_FANCHAR B W M cs hM χ).1 a b' ha hb').1
    obtain ⟨r, hr1⟩ := trans_exists cs χ hM ha hb hG 0
    obtain ⟨r', hr2⟩ := trans_exists cs χ hM ha hb' hG' 0
    obtain rfl := (pairs_iff cs χ hM ha hb hG hω hk 0 r hr1 gf g).1 f4
    obtain rfl := (pairs_iff cs χ hM ha hb' hG' hω hk 0 r' hr2 gf g').1 f5
    obtain ⟨i, m, m0, m1, e0⟩ := (f2 w).1 hw
    have hi : i = i0 := hb.1 (by rw [hr, e0]; rfl)
    subst hi
    have hfst : ∀ x, (⟨false, x⟩ : XiVtx B) ∈ c → (⟨false, x⟩ : XiVtx B) ∈ c' := fun x h => hs (Finset.mem_erase.2 ⟨fun h' => by have := congrArg XiVtx.half h'; exact absurd this (by simp), h⟩)
    have key := cross cs χ hM S ha hb hb' hG hG' hr1 hr2 (L c')
      (fun i m k0 k1 => by
        have h1 := hfst _ ((f1 (cls (a i) m (ϱ gf (lft χ m (xv χ (a i)))))).2 ⟨i, m, k0, k1, rfl⟩)
        have h2 := f_val cs χ hω hM hk hs1 hs2 hH hf hv (mem_ap cs χ ha i) false k0 gf
        rw [← h2, ← hLr hc' _ h1, ray_cls cs χ hM hk (mem_ap cs χ ha i) false m, if_neg (by decide), add_zero])
      (fun j m k0 k1 => by
        have h1 := (f3 (cls (b' j) m (ϱ (gf * r') (lft χ m (xv χ (b' j)))))).2 ⟨j, m, k0, k1, rfl⟩
        have h2 := f_val cs χ hω hM hk hs1 hs2 hH hf hv (mem_ap cs χ hb' j) true k0 (gf * r')
        rw [← h2, ← hLr hc' _ h1, ray_cls cs χ hM hk (mem_ap cs χ hb' j) true m, if_pos rfl])
      (i0 := i) (fun j h => by
        by_cases hj : j = i
        · rw [hj] at h; exact hx h.symm
        · rw [← hE j hj] at h; exact hj (hb.1 h)) m0 m1
    have h2 := f_val cs χ hω hM hk hs1 hs2 hH hf hv (mem_ap cs χ hb i) true m0 (gf * r)
    have h3 := ray_cls cs χ hM hk (mem_ap cs χ hb i) true m (ϱ (gf * r) (lft χ m (xv χ (b i))))
    rw [if_pos rfl] at h3
    rw [hLr hc _ hw, e0]
    rw [← h2, ← h3] at key
    linarith
  refine sub_of_le hω hM hk hf fun c0 hc0 => ⟨L c0, hL c0 hc0, fun v0 hv0 => ?_⟩
  by_contra hneg
  have hneg := not_le.1 hneg
  -- a pair (cone, ray) with the maximal excess
  let P : Finset (Finset (XiVtx B) × XiVtx B) := facets (Xi cs χ ω k) ×ˢ (facets (Xi cs χ ω k)).biUnion id
  have hPm : ∀ c v, c ∈ facets (Xi cs χ ω k) → {v} ∈ Xi cs χ ω k → (c, v) ∈ P := fun c v hc hv => by
    obtain ⟨c1, hc1, h1⟩ := FANPOLY.facet_cover cs χ hF _ hv
    exact Finset.mem_product.2 ⟨hc, Finset.mem_biUnion.2 ⟨c1, hc1, h1 (Finset.mem_singleton_self v)⟩⟩
  obtain ⟨⟨c, v⟩, hcv, hmax⟩ := Finset.exists_max_image P (fun p => L p.1 (xiRay χ k p.2) - f (xiRay χ k p.2)) ⟨(c0, v0), hPm _ _ hc0 hv0⟩
  obtain ⟨hc, hv1⟩ := Finset.mem_product.1 hcv
  dsimp only at hc hv1 hmax
  obtain ⟨c1, hc1, hv2⟩ := Finset.mem_biUnion.1 hv1
  have hvX : {v} ∈ Xi cs χ ω k := hsub hc1 v hv2
  have hpos : 0 < L c (xiRay χ k v) - f (xiRay χ k v) := by have := hmax _ (hPm _ _ hc0 hv0); dsimp only at this; linarith
  -- the rotated pair has the same excess
  obtain ⟨cz, hcz, hzc⟩ := FANPOLY.facet_cover cs χ hF _ (FANZETA.Xi_zeta cs hM χ hω k hk (Finset.mem_filter.1 hc).1)
  have hZ : ∀ x ∈ c, FANZETA.Zv χ x ∈ cz := fun x hx => hzc (Finset.mem_image_of_mem _ hx)
  let R := ROTCM.rotL B (Real.pi / ((χ.order : ℝ) + 2))
  have hZL : ∀ x ∈ c, L cz (R (xiRay χ k x)) = L c (xiRay χ k x) := fun x hx => by
    show L cz (ROTCM.rotL B _ _) = _
    rw [← ray_Zv cs χ hk (hvx (hsub hc x hx)), hLr hcz _ (hZ x hx), hrot x (hsub hc x hx), hLr hc x hx]
  obtain ⟨α, hα⟩ := coef cs χ hM hω hk hc (xiRay χ k v)
  have ext0 : ∀ Δ : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, ∀ u ∈ c, (∀ x ∈ c.erase u, Δ (xiRay χ k x) = 0) → Δ (xiRay χ k v) = α u * Δ (xiRay χ k u) := fun Δ u hu h => by
    rw [hα, map_sum, Finset.sum_eq_single_of_mem u hu]
    · rw [map_smul, smul_eq_mul]
    · intro x hx hne; rw [map_smul, h x (Finset.mem_erase.2 ⟨hne, hx⟩), smul_zero]
  have hZLv : L cz (R (xiRay χ k v)) = L c (xiRay χ k v) := by
    conv_lhs => rw [hα, map_sum, map_sum]
    conv_rhs => rw [hα, map_sum]
    exact Finset.sum_congr rfl fun x hx => by rw [map_smul, map_smul, map_smul, hZL x hx]
  have hZvX : {FANZETA.Zv χ v} ∈ Xi cs χ ω k := by simpa using FANZETA.Xi_zeta cs hM χ hω k hk hvX
  have hα0 : ∀ u ∈ c, 0 ≤ α u := by
    intro u hu
    obtain ⟨o, w⟩ := u
    cases o with
    | true =>
      obtain ⟨c', hc', q1, q2⟩ := wall c hc w hu
      have h1 := ext0 (L c' - L c) _ hu fun x hx => by rw [LinearMap.sub_apply, q1 x hx, sub_self]
      have h2 := hmax _ (hPm c' v hc' hvX)
      dsimp only at h2
      rw [LinearMap.sub_apply, LinearMap.sub_apply] at h1
      by_contra hn
      have := mul_pos_of_neg_of_neg (not_le.1 hn) (sub_neg.2 q2)
      linarith
    | false =>
      obtain ⟨c', hc', q1, q2⟩ := wall cz hcz w (hZ _ hu)
      have h1 := ext0 ((L c' - L cz).comp R) _ hu fun x hx => by
        have hxc := Finset.mem_of_mem_erase hx
        show (L c' - L cz) (ROTCM.rotL B _ _) = 0
        rw [← ray_Zv cs χ hk (hvx (hsub hc x hxc)), LinearMap.sub_apply, q1 _ (Finset.mem_erase.2 ⟨fun h => ?_, hZ x hxc⟩), sub_self]
        obtain ⟨o', w'⟩ := x
        cases o' with
        | true => rw [FANZETA.Zv_true] at h; have := congrArg XiVtx.half h; exact absurd this (by simp)
        | false => rw [FANZETA.Zv_false] at h; have := congrArg XiVtx.vtx h; dsimp only at this; exact (Finset.mem_erase.1 hx).1 (by rw [this])
      have h2 := hmax _ (hPm c' (FANZETA.Zv χ v) hc' hZvX)
      dsimp only at h2
      rw [hrot v hvX, ray_Zv cs χ hk (hvx hvX)] at h2
      have e1 : ((L c' - L cz).comp R) (xiRay χ k ⟨false, w⟩) < 0 := by
        show (L c' - L cz) (ROTCM.rotL B _ _) < 0
        rw [← ray_Zv cs χ hk (hvx (hsub hc _ hu)), LinearMap.sub_apply]
        exact sub_neg.2 q2
      have e2 : ((L c' - L cz).comp R) (xiRay χ k v) ≤ 0 := by
        rw [LinearMap.comp_apply, LinearMap.sub_apply, hZLv]
        change L c' (R (xiRay χ k v)) - _ ≤ _ at h2
        linarith
      by_contra hn
      have := mul_pos_of_neg_of_neg (not_le.1 hn) e1
      linarith
  have hin : xiRay χ k v ∈ coneOf (xiRay χ k) c := ⟨α, hα0, hα⟩
  have := hL c hc _ hin
  linarith

end End2

end FANSTART

namespace FANSTART

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix
open FANO3 (START ConvexAt)
open FANTIGHT (Ug)

section Fin
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

theorem Hlb_cont (H : ℝ → B → ℝ) (hH : ∀ i, Continuous fun x => H x i) (c : B →₀ ℝ) : Continuous fun x => Hlb cs χ (H x) c := by
  unfold Hlb
  by_cases h : ∃ x : ℕ × B, x.1 ≤ χ.order + 1 ∧ bit χ x.2 = x.1 % 2 ∧ rt cs χ x = c
  · simp only [dif_pos h]; exact hH _
  · simp only [dif_neg h]; exact continuous_const

/-- at the angle 0 the row condition is `Γ H < 2 H` -/
theorem inK_zero {st : B → B} {κ : B → ℕ} {l : B → B} {m : B → ℝ} (k1 : ∀ i, 1 ≤ κ i) (V : ∀ i, Vd M χ.order i (κ i - 1) (l i) (m i)) {H : B → ℝ} (K : InK χ.order (FANPERRON.Gam M) st κ l 0 H) (i : B) :
    0 < 2 * H i - (FANPERRON.Gam M *ᵥ H) i := by
  have h1 := K.2.2 i
  have hk1 := k1 i
  have Vi := V i
  obtain ⟨-, hm0, hrow, -⟩ := V i
  rw [show κ i - 1 + 1 = κ i by omega] at hrow
  have hrec : ∀ j, VV (FANPERRON.Gam M) (κ i + 1) (l i) j + VV (FANPERRON.Gam M) (κ i - 1) (l i) j = m i * FANPERRON.Gam M i j := fun j => by
    have := Vi.rec j; rwa [show κ i - 1 + 2 = κ i + 1 by omega] at this
  have e1 : hh (FANPERRON.Gam M) H (l i) (κ i) = m i * H i := by
    show ∑ j, VV (FANPERRON.Gam M) (κ i) (l i) j * H j = _
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hrow, if_neg hj, zero_mul]) (fun hi => absurd (Finset.mem_univ i) hi), hrow, if_pos rfl]
  have e2 : hh (FANPERRON.Gam M) H (l i) (κ i + 1) + hh (FANPERRON.Gam M) H (l i) (κ i - 1) = m i * (FANPERRON.Gam M *ᵥ H) i := by
    show ∑ j, VV (FANPERRON.Gam M) (κ i + 1) (l i) j * H j + ∑ j, VV (FANPERRON.Gam M) (κ i - 1) (l i) j * H j = m i * ∑ j, FANPERRON.Gam M i j * H j
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← add_mul, hrec]; ring
  unfold Rw at h1
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, zero_mul, add_zero, one_mul, mul_one] at h1
  have h2 : 0 < m i * (2 * H i - (FANPERRON.Gam M *ᵥ H) i) := by rw [mul_sub, ← e2]; rw [e1] at h1; linarith
  exact (mul_pos_iff_of_pos_left hm0).1 h2

include hω hM hk in
/-- **the path gives the convex function**: heights `Hf x` on the path from `0` to `θ` that satisfy all rows at each angle -/
theorem convex_of_path {st : B → B} (hs1 : ∀ j, (bit χ j + bit χ (st j) + χ.order) % 2 = 0) (hs2 : ∀ j q, bit χ j = (q + χ.order) % 2 → lv cs χ ω (q + χ.order, j) = -lv cs χ ω (q, st j))
    {κ : B → ℕ} {l : B → B} {m : B → ℝ} (D : RData χ.order (FANPERRON.Gam M) st κ) (V : ∀ i, Vd M χ.order i (κ i - 1) (l i) (m i)) {H : B → ℝ}
    (hst : ∀ (i i' : B) (g : W), ω i' = -ϱ g (ω i) → H i' = H i) {Hf : ℝ → B → ℝ} (h1 : Hf (ang χ) = H) (hc : ∀ i, ContinuousOn (fun x => Hf x i) (Set.Icc 0 (ang χ)))
    (hK : ∀ x ∈ Set.Icc 0 (ang χ), InK χ.order (FANPERRON.Gam M) st κ l x (Hf x)) : ConvexAt cs χ ω k H := by
  have hθ := ang_pos χ
  have hθ2 : ((χ.order : ℝ) + 2) * ang χ ≤ Real.pi := (ang_mul χ).le
  refine convex_end cs χ hω hM hk hst ?_
  let p : ℝ → ℝ := fun x => (Set.projIcc 0 (ang χ) hθ.le x : ℝ)
  have hp : ∀ x ∈ Set.Icc 0 (ang χ), p x = x := fun x hx => by show ((Set.projIcc 0 (ang χ) hθ.le x : Set.Icc 0 (ang χ)) : ℝ) = x; rw [Set.projIcc_of_mem hθ.le hx]
  let G : ℝ → (B →₀ ℝ) → ℝ := fun x => Hlb cs χ (Hf (p x))
  have hG : ∀ x ∈ Set.Icc 0 (ang χ), G x = Hlb cs χ (Hf x) := fun x hx => by show Hlb cs χ (Hf (p x)) = _; rw [hp x hx]
  have hθm : ang χ ∈ Set.Icc 0 (ang χ) := ⟨hθ.le, le_rfl⟩
  have h0m : (0 : ℝ) ∈ Set.Icc 0 (ang χ) := ⟨le_rfl, hθ.le⟩
  have cG : ∀ c, Continuous fun x => G x c := Hlb_cont cs χ (fun x => Hf (p x)) fun i => by
    have h2 := (hc i).restrict.comp (continuous_projIcc (h := hθ.le))
    exact h2
  intro a ha w hw b hb hb' c hcm hcb
  rw [← h1, ← hG _ hθm] at hw hb' ⊢
  refine path_strict cs χ hM hθ hθ2 G cG (fun x hx c hc => ?_) (fun x hx c hc => ?_) (fun b b' i0 F => ?_) (fun x x0 x1 => ?_) hθ le_rfl ha hw hb hb' hcm hcb
  · rw [hG x hx]; exact Hlb_pos cs χ hω hM (hK x hx).1 hc
  · rw [hG x hx]; exact Hlb_R cs χ hω hM hs1 hs2 (hK x hx).2.1 hc
  · rw [hG 0 h0m]
    exact flat0 cs χ hω hM hs1 hs2 (hK 0 h0m).2.1 (inK_zero cs χ D.k1 V (hK 0 h0m)) F
  · rw [hG x ⟨x0.le, x1⟩]
    exact row_ok cs χ hω hM hs1 hs2 D V x0 ((mul_le_mul_of_nonneg_left x1 (by positivity)).trans hθ2) (hK x ⟨x0.le, x1⟩)

include hω hM hk in
/-- the heights are constant on the path -/
theorem start_one (hc : Fintype.card B = 1) {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N) : START cs χ ω k N := by
  intro hρ
  obtain ⟨H, hH⟩ := FANO3.height_ex hω hM hN hρ
  refine ⟨H, hH, ?_⟩
  obtain ⟨st, hs1, hs2⟩ := star_ex cs χ hω hM
  have hsub : ∀ i j : B, i = j := Fintype.card_le_one_iff.1 hc.le
  have h2 := ord_two cs χ hω hM
  have hG : ∀ i j, FANPERRON.Gam M i j = 0 := fun i j => by rw [hsub i j, FANTIGHT.Gam_app, if_pos rfl]
  have hθ := ang_pos χ
  have hθ2 := ang_mul χ
  have h2' : (2 : ℝ) ≤ χ.order := by exact_mod_cast h2
  refine convex_of_path cs χ hω hM hk hs1 hs2 (κ := fun _ => 1) (l := fun i => i) (m := fun _ => 1) (H := H) ⟨fun i => hsub _ _, fun j hj a b => ?_, fun _ => le_rfl, fun _ => h2⟩ (fun i => ⟨h2, one_pos, fun j => ?_, fun h3 => ?_⟩) hH.2.1
    (Hf := fun _ => H) rfl (fun i => continuousOn_const) (fun x hx => ⟨hH.1, fun i => by rw [hsub (st i) i], fun i => ?_⟩)
  · cases j with
    | zero => simp [VV]
    | succ j => rw [VV_Ug]; exact FANTIGHT.Ug_nonneg (cs := cs) hω hM χ hj a b
  · show (1 : Matrix B B ℝ) i j = _
    rw [hsub i j, Matrix.one_apply, if_pos rfl]
  · have h4 := FANTIGHT.Ug_nonneg (cs := cs) hω hM χ (n := 2) (by omega) i i
    have h5 : Ug M 2 i i = -1 := by
      rw [← VV_Ug]
      show (FANPERRON.Gam M * VV (FANPERRON.Gam M) 2 - 1) i i = -1
      rw [Matrix.sub_apply, Matrix.mul_apply, Finset.sum_eq_zero fun j _ => by rw [hG, zero_mul], Matrix.one_apply, if_pos rfl]; ring
    rw [h5] at h4; norm_num at h4
  · have e2 : hh (FANPERRON.Gam M) H i 2 = 0 := by
      show ∑ j, VV (FANPERRON.Gam M) 2 i j * H j = 0
      exact Finset.sum_eq_zero fun j _ => by rw [VV_two, hG, zero_mul]
    unfold Rw
    rw [show 1 + 1 = 2 from rfl, show 1 - 1 = 0 from rfl, e2, hh_zero, hh_one]
    have h3 : Real.sin x < Real.cos (((χ.order : ℝ) / 2 - ((1 : ℕ) : ℝ)) * x) := by
      rw [← Real.cos_pi_div_two_sub]
      have hx1 := mul_le_mul_of_nonneg_left hx.2 (by positivity : (0 : ℝ) ≤ (χ.order : ℝ) + 2)
      have hx0 := hx.1
      refine Real.cos_lt_cos_of_nonneg_of_le_pi_div_two ?_ ?_ ?_
      · push_cast; nlinarith
      · linarith
      · push_cast
        rcases hx0.eq_or_lt with h | h
        · rw [← h]; have := Real.pi_pos; linarith
        · nlinarith
    have := mul_pos (sub_pos.2 h3) (hH.1 i)
    nlinarith

include hω hM hk in

theorem start_big (hc : 3 ≤ Fintype.card B) {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N) : START cs χ ω k N := by
  intro hρ
  obtain ⟨H, hH⟩ := FANO3.height_ex hω hM hN hρ
  refine ⟨H, hH, ?_⟩
  obtain ⟨st, hs1, hs2⟩ := star_ex cs χ hω hM
  have hHs : ∀ j, H (st j) = H j := fun j => by
    obtain ⟨q, hq⟩ : ∃ q, bit χ j = (q + χ.order) % 2 := ⟨bit χ j + χ.order, by have := bit_le χ j; omega⟩
    have h3 := hs2 j q hq
    refine hH.2.1 j (st j) ((xw cs χ q)⁻¹ * xw cs χ (q + χ.order)) ?_
    unfold lv at h3
    rw [F16.Glue.geometricRepresentation_mul_apply, h3, map_neg, F16.Glue.geometricRepresentation_inv_apply_apply, neg_neg]
  -- the order of the Coxeter element is at most 6
  have h6 : χ.order ≤ 6 := by
    by_contra h
    have h7 : 7 ≤ χ.order := by omega
    have h1 := FANRAD.refl_count cs χ hM
    have h2 : 3 * 7 ≤ Fintype.card B * χ.order := Nat.mul_le_mul hc h7
    exact absurd ((FANRAD.unitProof_FANRAD B W M cs hM hc (by omega) χ ω hω).2 N hN).1 (not_lt.2 hρ.le)
  obtain ⟨κ, l, m, D, V⟩ := ndata hω hM hs1 hs2 hc h6
  have h4 : (4 : ℝ) ≤ χ.order := by exact_mod_cast D.h4
  have h6' : (χ.order : ℝ) ≤ 6 := by exact_mod_cast h6
  have hθ := ang_pos χ
  have hθ2 := ang_mul χ
  have hπ := Real.pi_pos
  have hθ6 : ang χ ≤ Real.pi / 6 := by nlinarith
  have hK : InK χ.order (FANPERRON.Gam M) st κ l (ang χ) H := ⟨hH.1, hHs, fun i => by
    have h1 := (V i).link hω hM hs1 hs2 hN hHs
    have hk1 := D.k1 i
    have hk2 : 2 * (κ i : ℝ) ≤ χ.order := by exact_mod_cast D.k2 i
    have hk0 : (0 : ℝ) ≤ κ i := by positivity
    rw [show κ i - 1 + 1 = κ i by omega] at h1
    rw [← h1]
    refine mul_pos (mul_pos (D.mp i) (Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩)) (by have := hH.2.2 i; linarith)⟩
  obtain ⟨Hf, e, hcont, hall⟩ := D.path (b := ang χ) (by
      have h1 : ang χ < Real.pi / χ.order := by rw [lt_div_iff₀ (by linarith)]; nlinarith
      have := Real.cos_lt_cos_of_nonneg_of_le_pi hθ.le (by rw [div_le_iff₀ (by linarith)]; nlinarith) h1
      linarith) hθ (by nlinarith) (by
      have hs : Real.sin (ang χ) ≤ 1 / 2 := by rw [← Real.sin_pi_div_six]; exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hθ6
      have hs0 : 0 ≤ Real.sin (ang χ) := Real.sin_nonneg_of_nonneg_of_le_pi hθ.le (by linarith)
      have hc0 : 0 < Real.cos (ang χ) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have hx0 : 0 ≤ (χ.order : ℝ) / 2 - 2 := by linarith
      have hx1 : (χ.order : ℝ) / 2 - 2 ≤ 1 := by linarith
      have h1 : Real.cos (ang χ) ≤ Real.cos (((χ.order : ℝ) / 2 - 2) * ang χ) := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by nlinarith)
      have h2 := Real.sin_sq_add_cos_sq (ang χ)
      nlinarith [mul_le_mul_of_nonneg_left h1 hc0.le, mul_le_mul_of_nonneg_right hx1 hs0]) hK
  exact convex_of_path cs χ hω hM hk hs1 hs2 ⟨D.stst, D.nn, D.k1, D.k2⟩ V hH.2.1 e hcont hall

include hω hM hk in

theorem start_all {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N) : START cs χ ω k N := by
  have hne : Nonempty B := hM.1
  have h1 : 0 < Fintype.card B := Fintype.card_pos
  rcases (by omega : Fintype.card B = 1 ∨ Fintype.card B = 2 ∨ 3 ≤ Fintype.card B) with h | h | h
  · exact start_one cs χ hω hM hk h hN
  · intro _
    obtain ⟨h2, f, f1, f2, f3, -⟩ := (FANTHM2.unitProof_FANTHM2 B W M cs hM χ ω hω k hk N hN).2.2.2 h
    exact ⟨_, h2, f, f1, f2, f3.1⟩
  · exact start_big cs χ hω hM hk h hN

end Fin

end FANSTART

namespace FANSTART

/-- Source: Proposition 5.3 of the paper on the geometry (rho(N) < 2 is sufficient for polytopality).

Hand proof: A height is a vector H > 0 with H_i* = H_i and N H < 2 H, and f_H is the function that
is linear on each cone and has the value H_i on the vectors zeta^n g omega_i. Heights exist if and
only if rho(N) < 2: if N H < 2 H then N H <= c H with some c < 2, so rho(N) <= c; and if rho(N) < 2,
a partial sum of the series of the vectors 2^(-k) N^k (1,...,1) is a height, with H_i* = H_i because
N is invariant under i -> i*. Start: if rho < 2, some height gives a strictly convex function. For n
= 1 a constant height works. For n = 2 this is the theorem on the dihedral groups. Let n >= 3. By
the theorem on rho > 2, W has at most 10 reflections, so 3 h <= 20 and h <= 6; a node with two
neighbours exists, so h >= 4. Put e = (2 cos(theta) - Gamma) H with theta = pi/(h+2). Then e is
positive. Keep e fixed and put H_x = (2 cos(x) - Gamma)^(-1) e for 0 <= x <= theta. The coefficients
of the row inequalities, in closed form at a node, are monotone in x, so all row inequalities hold
along the path. At x = 0 the rows say Gamma H < 2 H and every flip is strict. Suppose that a wall
becomes flat at a first x. If the flipped labels have the distance d with 3 <= d < h, then a wall
with a smaller distance is also flat. The distance h is excluded because the heights H_x are
positive and do not change under R, and the distance 2 by the row condition. So no wall becomes
flat; the cones do not degenerate by the sign law. So all stars are strictly convex at x = theta,
which is the doubled fan. All heights: if f_H is convex for a height H, then it is strictly convex.
For this one shows that there is no flat wall: the distance 2 is excluded by N H < 2 H, and a flat
wall of a larger distance gives one of a smaller distance. Now take heights H0 and H1 with f_H0
convex. On the segment (1-t) H0 + t H1 the convexity conditions are finitely many affine functions
of t. They are positive at t = 0, and at each t where all are >= 0 all are > 0; so they are >= 0 at
t = 1, and f_H1 is strictly convex. The converse is the average argument: a strictly convex function
gives a height, so rho < 2. The other clauses of the statement are equivalent forms of these facts.

Fidelity: m = 1. The statement contains the printed one and gives more equivalent conditions, and it
says that all heights with N H < 2 H work. The set P in the clauses on the normal fan and on the
face fan is any set, not assumed to be a polytope; that a polytope exists comes from the clause on
ConvexHeight and from FANB3H.QPOLYTOPE. For n >= 3 the route is the printed one. For n = 2 the
formal proof uses the separate theorem on dihedral groups; the printed proof moves from the constant
function. -/
theorem unitProof_FANSTART : UNIT_FANSTART := fun B W _ _ _ _ M cs hM χ ω hω k hk N hN =>
  have S := start_all cs χ hω hM hk hN
  have U := FANO3.unitProof_FANO3 B W M cs hM χ ω hω k hk N hN
  have h4 := U.2.2.2.1 S
  have h5 := U.2.2.2.2
  ⟨S, h4.1, h4.2.1, ⟨fun ⟨_, h⟩ => FANO3.rho_of_height hω hM hN h, fun h => FANO3.height_ex hω hM hN h⟩, h5.2.1.1 S, h5.2.2.1.1 S, h5.2.2.2.1.1 S⟩

end FANSTART
