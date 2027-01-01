/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fussp1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- The numbers of statements in the comments of this file are those of an earlier version of the text, before it was divided into two papers.
`ClusterFan/CORRESPONDENCE.md` gives the present numbers. -/

/-! The sign law with a phase `τ < 0`, for the gallery of a pair of clusters of period `mh + 2`, `m ≥ 2`. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace FANPHASE

open F1 F16 Finset MGAL FUSSP1

/-- `sin(θ + τ) · w_n = sin(nθ + τ)` for `n ≥ 1`: both sides satisfy the recurrence `y_(n+1) = 2 cos θ y_n - y_(n-1)`. -/
theorem wt_phase (θ τ : ℝ) (h : Real.sin (θ + τ) ≠ 0) : ∀ n : ℕ, 1 ≤ n →
    Real.sin (θ + τ) * wt (2 * Real.cos θ) 1 (-Real.sin τ / Real.sin (θ + τ)) n = Real.sin (θ * n + τ)
  | 0, h => by omega
  | 1, _ => by simp [wt]
  | 2, _ => by
    have e : Real.sin (θ + τ) * wt (2 * Real.cos θ) 1 (-Real.sin τ / Real.sin (θ + τ)) 2 = 2 * Real.cos θ * Real.sin (θ + τ) - Real.sin τ := by
      rw [show wt (2 * Real.cos θ) 1 (-Real.sin τ / Real.sin (θ + τ)) 2 = 2 * Real.cos θ + -Real.sin τ / Real.sin (θ + τ) from rfl]
      field_simp; try ring
    have h1 : Real.sin τ = Real.sin (θ + τ) * Real.cos θ - Real.cos (θ + τ) * Real.sin θ := by
      rw [← Real.sin_sub]; congr 1; ring
    rw [e, h1, show θ * ((2 : ℕ) : ℝ) + τ = (θ + τ) + θ by push_cast; ring, Real.sin_add (θ + τ) θ]; ring
  | n + 3, _ => by
    have h1 := wt_phase θ τ h (n + 2) (by omega)
    have h2 := wt_phase θ τ h (n + 1) (by omega)
    rw [wt_rec, one_mul, mul_sub, h2, mul_left_comm, h1,
      show θ * ((n + 3 : ℕ) : ℝ) + τ = (θ * ((n + 2 : ℕ) : ℝ) + τ) + θ by push_cast; ring,
      show θ * ((n + 1 : ℕ) : ℝ) + τ = (θ * ((n + 2 : ℕ) : ℝ) + τ) - θ by push_cast; ring,
      Real.sin_sub (θ * ((n + 2 : ℕ) : ℝ) + τ) θ, Real.sin_add (θ * ((n + 2 : ℕ) : ℝ) + τ) θ]; ring

/-- the angle `θ` is below the root of the cost equation -/
theorem ang_phase {h : ℕ} (h2 : 2 ≤ h) {θ τ ω : ℝ} (h0 : 0 < θ) (h1 : 0 < θ + τ) (h3 : ((h : ℝ) + 1) * θ + τ < Real.pi)
    (hk : 0 ≤ -Real.sin τ / Real.sin (θ + τ)) (hω0 : 0 < ω) (hω1 : ω < Real.pi / h) (hr : FUSSK.ff h (-Real.sin τ / Real.sin (θ + τ)) ω = 0) : θ < ω := by
  have hpi := Real.pi_pos
  have h2r : (2 : ℝ) ≤ h := by exact_mod_cast h2
  have hθh : (h : ℝ) * θ < Real.pi := by nlinarith
  have hs : 0 < Real.sin (θ + τ) := Real.sin_pos_of_pos_of_lt_pi h1 (by nlinarith)
  have hs2 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by nlinarith)
  have hs3 : 0 < Real.sin (((h : ℝ) + 1) * θ + τ) := Real.sin_pos_of_pos_of_lt_pi (by nlinarith) h3
  have hval : 0 < FUSSK.ff h (-Real.sin τ / Real.sin (θ + τ)) θ := by
    have e : FUSSK.ff h (-Real.sin τ / Real.sin (θ + τ)) θ = Real.sin θ * Real.sin (((h : ℝ) + 1) * θ + τ) / Real.sin (θ + τ) := by
      unfold FUSSK.ff
      have h4 : Real.sin τ = Real.sin (θ + τ) * Real.cos θ - Real.cos (θ + τ) * Real.sin θ := by
        rw [← Real.sin_sub]; congr 1; ring
      rw [eq_div_iff hs.ne', add_mul, mul_right_comm, div_mul_cancel₀ _ hs.ne', h4, show ((h : ℝ) + 1) * θ = h * θ + θ by ring,
        show (h : ℝ) * θ + θ + τ = h * θ + (θ + τ) by ring, Real.sin_add (h * θ) θ, Real.sin_add (h * θ) (θ + τ)]
      ring
    rw [e]; positivity
  by_contra hcon
  rw [not_lt] at hcon
  have hlow := FUSSK.root_low h2 hk hω0 hω1 hr
  rcases eq_or_lt_of_le hcon with h' | h'
  · rw [h'] at hr; rw [hr] at hval; exact lt_irrefl _ hval
  · have h4 : θ < Real.pi / h := by rw [lt_div_iff₀ (by linarith)]; linarith
    have := FUSSK.ff_anti h2 hk hlow h' h4
    linarith

/-- The sign law with a phase `τ < 0`, for a pair in the form of the gallery. -/
theorem phase_gal {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hM : IsIrreducible M) (m : ℕ) (hm : 2 ≤ m) {a b : B → B →₀ ℝ} {ta tb : B → ℤ} {Gm : Matrix B B ℝ} (hP : LPair (tw cs χ hM m) a b ta tb Gm)
    {θ τ : ℝ} (h0 : 0 < θ) (h1 : 0 < θ + τ) (h3 : ((χ.order : ℝ) + 1) * θ + τ < Real.pi) (hτ : τ < 0) :
    (Matrix.of fun i j => Real.sin (θ * (El (per χ m) (ta i) (tb j) : ℝ) + τ) * Gm i j).det ≠ 0 ∧
      SignType.sign (Matrix.of fun i j => Real.sin (θ * (El (per χ m) (ta i) (tb j) : ℝ) + τ) * Gm i j).det = SignType.sign Gm.det := by
  classical
  have hcov := SGINST.cov cs χ hM
  have h2 := two_le_ord cs χ hM
  have hL : 2 * ((SGINST.gal cs χ hM).h : ℤ) + 2 ≤ per χ m := ord_lt cs χ hm
  have hpi := Real.pi_pos
  have h2r : (2 : ℝ) ≤ χ.order := by exact_mod_cast h2
  have hs : 0 < Real.sin (θ + τ) := Real.sin_pos_of_pos_of_lt_pi h1 (by nlinarith)
  have hθπ : (χ.order : ℝ) * θ < Real.pi := by nlinarith
  have hsτ : 0 < -Real.sin τ := by
    rw [← Real.sin_neg]; exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by nlinarith)
  set k := -Real.sin τ / Real.sin (θ + τ) with hk
  have hk0 : 0 < k := div_pos hsτ hs
  obtain ⟨ω, ⟨hω0, hω1, hω2⟩, -⟩ := FUSSK.root_unique h2 hk0.le
  have hlt : θ < ω := ang_phase h2 h0 h1 h3 hk0.le hω0 hω1 hω2
  obtain ⟨v, v', m0, δ0, Δ0, δ, K0, hc, htwo⟩ := FUSSK.two cs χ hM hk0.le hω0 hω1 hω2
  obtain ⟨Φ, hΦ⟩ := SGINST.finite_roots cs χ hM
  have hωpi : ω ≤ Real.pi := hω1.le.trans (div_le_self hpi.le (by linarith))
  have hcos : Real.cos ω < Real.cos θ := Real.cos_lt_cos_of_nonneg_of_le_pi h0.le hωpi hlt
  have hsgn := hP.sign hcov (eps_ne m) hL hc htwo hk0 (M := 2 * Real.cos θ) (by nlinarith) Φ hΦ
  have hmat : (Matrix.of fun i j => Real.sin (θ * (El (per χ m) (ta i) (tb j) : ℝ) + τ) * Gm i j)
      = Real.sin (θ + τ) • Nw (per χ m) ta tb Gm (wt (2 * Real.cos θ) 1 k) := by
    ext i j
    have hr := El_range (hP.hA.r0 i) (hP.hA.r1 i) (hP.hB.r0 j) (hP.hB.r1 j)
    have hw := wt_phase θ τ hs.ne' (El (per χ m) (ta i) (tb j)).toNat (by omega)
    have hcast : (((El (per χ m) (ta i) (tb j)).toNat : ℕ) : ℝ) = ((El (per χ m) (ta i) (tb j) : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ El (per χ m) (ta i) (tb j))
    rw [hcast] at hw
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    change _ = Real.sin (θ + τ) * (wt _ 1 k _ * Gm i j)
    rw [← mul_assoc, hk, hw]
  rw [hmat, Matrix.det_smul]
  refine ⟨mul_ne_zero (pow_ne_zero _ hs.ne') hsgn.1, ?_⟩
  rw [sign_mul, sign_pos (pow_pos hs _), one_mul]
  exact hsgn.2

end FANPHASE
