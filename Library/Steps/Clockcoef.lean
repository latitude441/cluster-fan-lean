/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fussk
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CLOCKCOEF

open F1 F16 F74 FANCHAR
open Polynomial

section Defs
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- The polynomial `det([E_ab]_m G_ab) / det(G_ab)` in the variable `m`. The bracket `[k]_m` is the rescaled Chebyshev polynomial `S_(k-1)`: `[0] = 0`, `[1] = 1`,
`[k+1] = m [k] - [k-1]`. -/
noncomputable def clockPol (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) : ℝ[X] :=
  C (G.det)⁻¹ * (Matrix.of fun i j => Polynomial.Chebyshev.S ℝ (Eab χ a a' i j - 1) * C (G i j)).det

end Defs

/-- For every finite irreducible Coxeter system, every colouring, all lists `a`, `a'` of two clusters with the window matrix `G`, and `κ = 2 cos(π/(h+1))`:
`det G` is not 0; the value of `clockPol` at each real `m` is `det([E_ab]_m G_ab) / det G`; `clockPol` is monic, and its degree is the dimension of the space of the
cut vectors modulo the shift; and for each real `m₀ ≥ κ` the coefficients of `clockPol` in powers of `m - m₀` (the coefficients of its Taylor polynomial at `m₀`) are
`≥ 0`; if `m₀ > κ`, all of them, from the power 0 to the degree, are `> 0`.

Source. Corollary 4.14 of the paper on the doubled cluster fan.

Hand proof. The determinant of G is not zero. By Proposition 4.4 the quotient of the two determinants is the
characteristic polynomial P of the operator Mo = Up + Dn on a real space of finite dimension, so P is monic of degree
dim V. By Theorem 4.10 each complex eigenvalue of Mo has absolute value at most kappa = 2 cos(pi/(h+1)). So for m_0 >=
kappa each root of P(m_0 + x) has real part at most 0, and for m_0 > kappa it has negative real part. A real
polynomial is a product of factors X - r and X^2 - 2 Re(z) X + |z|^2. With r <= 0 and Re(z) <= 0 all coefficients of
each factor are nonnegative, and so are those of the product. With strict inequalities all coefficients up to the
degree are positive.

Fidelity. Same ranges: m_0 >= kappa for nonnegative coefficients and m_0 > kappa for positive ones, in the powers from
0 to the degree. The matrix G is written with a numbering of the labels of the two clusters.
-/
def UNIT_CLOCKCOEF : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → ∀ G : Matrix B B ℝ, IsWindow χ a a' G →
      G.det ≠ 0 ∧ (∀ m : ℝ, (clockPol χ a a' G).eval m = (brM χ a a' G m).det / G.det) ∧
      (clockPol χ a a' G).Monic ∧ (clockPol χ a a' G).natDegree = Module.finrank ℝ (cutSeq χ a a' G) ∧
      ∀ m₀ : ℝ, 2 * Real.cos (Real.pi / ((χ.order : ℝ) + 1)) ≤ m₀ →
        (∀ k, 0 ≤ (taylor m₀ (clockPol χ a a' G)).coeff k) ∧
        (2 * Real.cos (Real.pi / ((χ.order : ℝ) + 1)) < m₀ → ∀ k ≤ (clockPol χ a a' G).natDegree, 0 < (taylor m₀ (clockPol χ a a' G)).coeff k)

end CLOCKCOEF

namespace CLOCKCOEF

open Polynomial

/-- all coefficients up to the degree are `≥ 0`, and `> 0` if `s` holds -/
def Good (s : Prop) (p : ℝ[X]) : Prop := (∀ k, 0 ≤ p.coeff k) ∧ (s → ∀ k ≤ p.natDegree, 0 < p.coeff k)

theorem Good.mul {s : Prop} {p q : ℝ[X]} (hp : Good s p) (hq : Good s q) (hp0 : p ≠ 0) (hq0 : q ≠ 0) : Good s (p * q) := by
  refine ⟨fun k => ?_, fun hs k hk => ?_⟩
  · rw [coeff_mul]; exact Finset.sum_nonneg fun x _ => mul_nonneg (hp.1 _) (hq.1 _)
  · rw [coeff_mul]
    rw [natDegree_mul hp0 hq0] at hk
    obtain ⟨i, j, hi, hj, rfl⟩ : ∃ i j, i ≤ p.natDegree ∧ j ≤ q.natDegree ∧ i + j = k := ⟨min k p.natDegree, k - min k p.natDegree, by omega, by omega, by omega⟩
    exact Finset.sum_pos' (fun x _ => mul_nonneg (hp.1 _) (hq.1 _)) ⟨(i, j), by simp, mul_pos (hp.2 hs i hi) (hq.2 hs j hj)⟩

/-- a monic real polynomial whose complex roots have real parts `≤ 0` (`< 0`) has coefficients `≥ 0` (`> 0` up to the degree) -/
theorem good_of_roots (s : Prop) : ∀ (n : ℕ) (p : ℝ[X]), p.natDegree ≤ n → p.Monic → (∀ z : ℂ, aeval z p = 0 → z.re ≤ 0 ∧ (s → z.re < 0)) → Good s p := by
  intro n
  induction n with
  | zero =>
    intro p hn hm _
    have h1 : p = 1 := eq_one_of_monic_natDegree_zero hm (Nat.le_zero.1 hn)
    subst h1
    refine ⟨fun k => ?_, fun _ k hk => ?_⟩
    · rw [coeff_one]; split_ifs <;> norm_num
    · rw [natDegree_one] at hk; rw [coeff_one, Nat.le_zero.1 hk]; norm_num
  | succ n ih =>
    intro p hn hm hz
    by_cases h0 : p.natDegree = 0
    · exact ih p (by omega) hm hz
    obtain ⟨z, hz0⟩ : ∃ z : ℂ, aeval z p = 0 := IsAlgClosed.exists_aeval_eq_zero _ p (by rw [degree_eq_natDegree hm.ne_zero]; exact_mod_cast h0)
    have hr := hz z hz0
    -- one factor `d`, monic of positive degree, with good coefficients
    have key : ∀ d : ℝ[X], d.Monic → 1 ≤ d.natDegree → Good s d → d ∣ p → Good s p := by
      rintro d hd h1 hg ⟨q, rfl⟩
      have hq : q.Monic := hd.of_mul_monic_left hm
      rw [hd.natDegree_mul hq] at hn
      exact hg.mul (ih q (by omega) hq fun w hw => hz w (by rw [map_mul, hw, mul_zero])) hd.ne_zero hq.ne_zero
    by_cases him : z.im = 0
    · refine key (X - C z.re) (monic_X_sub_C _) (by rw [natDegree_X_sub_C]) ⟨fun k => ?_, fun hs k hk => ?_⟩ ?_
      · rcases k with _ | _ | k
        · simp; exact hr.1
        · simp [coeff_X, coeff_C]
        · simp [coeff_X, coeff_C]
      · rw [natDegree_X_sub_C] at hk
        rcases k with _ | _ | k
        · simp; exact hr.2 hs
        · simp [coeff_X, coeff_C]
        · omega
      · rw [dvd_iff_isRoot, IsRoot.def]
        have e : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using him)
        rw [e] at hz0
        have h2 : ((p.eval z.re : ℝ) : ℂ) = 0 := by rw [← hz0]; exact (aeval_algebraMap_apply ℂ z.re p).symm
        exact_mod_cast h2
    · have hdeg : (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : ℝ[X]).natDegree = 2 := by compute_degree!
      have hmon : (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : ℝ[X]).Monic := by monicity!
      have hn0 : 0 < ‖z‖ ^ 2 := by have : z ≠ 0 := fun h => him (by rw [h]; rfl); positivity
      have c0 : (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : ℝ[X]).coeff 0 = ‖z‖ ^ 2 := by
        rw [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
      have c1 : (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : ℝ[X]).coeff 1 = -(2 * z.re) := by
        rw [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
      have c2 : (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : ℝ[X]).coeff 2 = 1 := by
        have := hmon.coeff_natDegree; rwa [hdeg] at this
      refine key _ hmon (by rw [hdeg]; norm_num) ⟨fun k => ?_, fun hs k hk => ?_⟩ (p.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hz0 him)
      · rcases k with _ | _ | _ | k
        · rw [c0]; exact hn0.le
        · rw [c1]; linarith [hr.1]
        · rw [c2]; norm_num
        · rw [coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; omega)]
      · rw [hdeg] at hk
        rcases k with _ | _ | _ | k
        · rw [c0]; exact hn0
        · rw [c1]; linarith [hr.2 hs]
        · rw [c2]; norm_num
        · omega

section Main
open F1 F16 F74 FANCHAR
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem eval_clockPol (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (m : ℝ) :
    (clockPol χ a a' G).eval m = (brM χ a a' G m).det / G.det := by
  unfold clockPol brM
  rw [eval_mul, eval_C, div_eq_inv_mul]
  congr 1
  rw [← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply]

end Main

theorem unitProof_CLOCKCOEF : UNIT_CLOCKCOEF := by
  intro B W _ _ M _ _ cs hM χ a a' ha ha' G hG
  have hd : G.det ≠ 0 := FUSSK.det_ne cs χ hM ha ha' hG
  obtain ⟨-, ⟨hfin, ⟨U, hU, -⟩, ⟨D, hD, -⟩⟩, hmain⟩ := ((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a a' ha ha').2 G hG
  obtain ⟨hdet, heig⟩ := hmain U D hU hD
  have := hfin
  have hev := eval_clockPol χ a a' G
  have hchar : clockPol χ a a' G = (U + D).charpoly := by
    refine Polynomial.funext fun m => ?_
    rw [hev, hdet, mul_div_cancel_left₀ _ hd, LinearMap.eval_charpoly]
    congr 1
  have hmon : (clockPol χ a a' G).Monic := by rw [hchar]; exact LinearMap.charpoly_monic _
  refine ⟨hd, hev, hmon, by rw [hchar, LinearMap.charpoly_natDegree], fun m₀ hm₀ => ?_⟩
  have hg : Good (2 * Real.cos (Real.pi / ((χ.order : ℝ) + 1)) < m₀) (taylor m₀ (clockPol χ a a' G)) := by
    refine good_of_roots _ _ _ le_rfl ?_ fun z hz => ?_
    · rw [Monic, leadingCoeff, natDegree_taylor, coeff_taylor_natDegree]; exact hmon
    · have h1 : aeval (z + (m₀ : ℂ)) (clockPol χ a a' G) = 0 := by
        rw [← hz, taylor_apply, aeval_comp]; simp
      have h2 : Module.End.HasEigenvalue ((U + D).baseChange ℂ) (z + (m₀ : ℂ)) := by
        rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, LinearMap.charpoly_baseChange, ← hchar, IsRoot.def, eval_map_algebraMap, h1]
      have h3 := (Complex.re_le_norm _).trans (heig _ h2)
      rw [Complex.add_re, Complex.ofReal_re] at h3
      exact ⟨by linarith, fun h => by linarith⟩
  refine ⟨hg.1, fun h k hk => hg.2 h k ?_⟩
  rw [natDegree_taylor]; exact hk

end CLOCKCOEF
