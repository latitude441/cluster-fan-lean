/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ShortFan.Family

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The example of type A_3 (Example 4.6 of the short paper on the doubled cluster fan)
-/

set_option linter.all false

namespace SHORTFAN
open F1 F16 F74 FANCHAR Polynomial
open HXT41 (levIdx)
open FANPLACE (Pl dd)
open FANPERRON (Gam)
open MOPOLY (MoPoly Labels At sl uu IsExps)
open REM8.TA3 (v v_iff m0 m1 m2 r0 r1 r2 s0 s1 s2 irr)

/-- the cluster `C` of the example: `-α_2`, `α_1`, `α_3` -/
noncomputable def exC : Fin 3 → Fin 3 →₀ ℝ := ![v 0 (-1) 0, v 1 0 0, v 0 0 1]
/-- the cluster `D` of the example: `α_1 + α_2 + α_3`, `α_2 + α_3`, `α_1 + α_2` -/
noncomputable def exD : Fin 3 → Fin 3 →₀ ℝ := ![v 1 1 1, v 0 1 1, v 1 1 0]
/-- the printed matrix `(G_ab)` -/
def exG : Matrix (Fin 3) (Fin 3) ℝ := !![-1, -1, -1; 1, 0, 1; 1, 1, 0]
/-- the printed matrix `(E_ab)` -/
def exE : Matrix (Fin 3) (Fin 3) ℤ := !![3, 4, 4; 2, 3, 3; 2, 3, 3]

section B
variable {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A 3) W) (χ : Bicolouring cs)
variable (h0 : χ.colour 0 = true) (h1 : χ.colour 1 = false) (h2 : χ.colour 2 = true)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

theorem repM (a b : W) (u : Fin 3 →₀ ℝ) : ρ (a * b) u = ρ a (ρ b u) := by rw [map_mul]; rfl

include h0 h1 h2 in
theorem lev6 : levIdx χ (v 0 (-1) 0) = 0 ∧ levIdx χ (v 1 0 0) = 1 ∧ levIdx χ (v 0 0 1) = 1 ∧ levIdx χ (v 1 1 1) = 2 ∧ levIdx χ (v 0 1 1) = 3 ∧ levIdx χ (v 1 1 0) = 3 := by
  have ho := REM8.TA3.ordB cs χ h0 h1 h2
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := REM8.TA3.lvlB cs χ h0 h1 h2
  have hLEV : ∀ {a : Fin 3 →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p := HXT41.levIdx_eq cs irr χ
  exact ⟨hLEV (by omega) k0, hLEV (by omega) k1, hLEV (by omega) k2, hLEV (by omega) k3, hLEV (by omega) k4, hLEV (by omega) k5⟩

include h0 h1 h2 in
theorem ex_num (i j : Fin 3) : num χ (exC i) (exD j) = 0 := by
  have ho := REM8.TA3.ordB cs χ h0 h1 h2
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := lev6 cs χ h0 h1 h2
  unfold num exC exD
  fin_cases i <;> fin_cases j <;> simp [k0, k1, k2, k3, k4, k5, ho]

include h0 h1 h2 in
theorem ex_E (i j : Fin 3) : Eab χ exC exD i j = exE i j := by
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := lev6 cs χ h0 h1 h2
  unfold Eab time
  rw [ex_num cs χ h0 h1 h2]
  unfold exC exD exE
  fin_cases i <;> fin_cases j <;> simp [k0, k1, k2, k3, k4, k5]

include h0 h1 h2 in
theorem ex_G : IsWindow χ exC exD exG := by
  intro j
  rw [Fin.sum_univ_three, ex_num cs χ h0 h1 h2, ex_num cs χ h0 h1 h2, ex_num cs χ h0 h1 h2, FANPAIRS.lft_zero, FANPAIRS.lft_zero, FANPAIRS.lft_zero]
  unfold exC exD exG
  fin_cases j <;> simp <;> (unfold v; module)

include h0 h1 h2 in
/-- the root of a place at the times 0 to 3 -/
theorem ex_dd (t : ℕ) (j : Fin 3) (u : Fin 3 →₀ ℝ) (hc : χ.colour j = decide ((t : ℤ) % 2 = 1)) (hl : levIdx χ u = t) (hd : dd χ (t, j) = ρ (χ.prod false) u) : At χ u ((t : ℤ), j) := by
  refine ⟨hc, 0, ?_, ?_⟩
  · unfold time; rw [hl]; simp
  · rw [FANPAIRS.lft_zero]; exact hd

theorem Fs1 : FANPLACE.Fs χ 1 = χ.prod false := by
  have := FANPLACE.Fs_succ cs χ 0
  rw [zero_add, FANPLACE.Fs_zero, one_mul] at this
  exact this
theorem Fs2 : FANPLACE.Fs χ 2 = χ.prod false * χ.prod true := by
  have := FANPLACE.Fs_succ cs χ 1
  rw [Fs1] at this
  exact this
theorem Fs3 : FANPLACE.Fs χ 3 = χ.prod false * χ.prod true * χ.prod false := by
  have := FANPLACE.Fs_succ cs χ 2
  rw [Fs2] at this
  exact this

include h0 h1 h2 in
theorem ex_places : Labels χ exC ![(0, 1), (1, 0), (1, 2)] ∧ Labels χ exD ![(2, 1), (3, 0), (3, 2)] := by
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := lev6 cs χ h0 h1 h2
  have hL := F44.OptApi.levelsL1_at cs irr χ
  have ho := REM8.TA3.ordB cs χ h0 h1 h2
  obtain ⟨l0, l1, l2, l3, l4, l5⟩ := REM8.TA3.lvlB cs χ h0 h1 h2
  have pF := REM8.TA3.pFB cs χ h0 h1 h2
  have pT := REM8.TA3.pTB cs χ h0 h1 h2
  have q0 : v 0 (-1) 0 ∈ aPos cs ∧ At χ (v 0 (-1) 0) (((0 : ℕ) : ℤ), 1) := by
    refine ⟨hL.1 _ (by omega) l0, ex_dd cs χ h0 h1 h2 0 1 _ (by simp [h1]) k0 ?_⟩
    unfold dd; simp only [Nat.cast_zero]
    rw [FANPLACE.Fs_zero, pF, r1, map_one, s1]
    change v 0 1 0 = _
    rw [v_iff]; norm_num
  have q1 : v 1 0 0 ∈ aPos cs ∧ At χ (v 1 0 0) (((1 : ℕ) : ℤ), 0) := by
    refine ⟨hL.1 _ (by omega) l1, ex_dd cs χ h0 h1 h2 1 0 _ (by simp [h0]) k1 ?_⟩
    unfold dd; simp only [Nat.cast_one]
    rw [Fs1, r0]
  have q2 : v 0 0 1 ∈ aPos cs ∧ At χ (v 0 0 1) (((1 : ℕ) : ℤ), 2) := by
    refine ⟨hL.1 _ (by omega) l2, ex_dd cs χ h0 h1 h2 1 2 _ (by simp [h2]) k2 ?_⟩
    unfold dd; simp only [Nat.cast_one]
    rw [Fs1, r2]
  have q3 : v 1 1 1 ∈ aPos cs ∧ At χ (v 1 1 1) (((2 : ℕ) : ℤ), 1) := by
    refine ⟨hL.1 _ (by omega) l3, ex_dd cs χ h0 h1 h2 2 1 _ (by simp [h1]) k3 ?_⟩
    unfold dd; simp only [Nat.cast_ofNat]
    rw [Fs2, pF, pT, r1, repM, repM, s2, s0, s1, s1, v_iff]; norm_num
  have q4 : v 0 1 1 ∈ aPos cs ∧ At χ (v 0 1 1) (((3 : ℕ) : ℤ), 0) := by
    refine ⟨hL.1 _ (by omega) l4, ex_dd cs χ h0 h1 h2 3 0 _ (by simp [h0]) k4 ?_⟩
    unfold dd; simp only [Nat.cast_ofNat]
    rw [Fs3, pF, pT, r0, repM, repM, repM, s1, s2, s0, s1, s1, v_iff]; norm_num
  have q5 : v 1 1 0 ∈ aPos cs ∧ At χ (v 1 1 0) (((3 : ℕ) : ℤ), 2) := by
    refine ⟨hL.1 _ (by omega) l5, ex_dd cs χ h0 h1 h2 3 2 _ (by simp [h2]) k5 ?_⟩
    unfold dd; simp only [Nat.cast_ofNat]
    rw [Fs3, pF, pT, r2, repM, repM, repM, s1, s2, s0, s1, s1, v_iff]; norm_num
  exact ⟨fun j => by fin_cases j <;> assumption, fun j => by fin_cases j <;> assumption⟩

end B

/-- the polynomial of the example has six complex zeros; two of them are not real -/
theorem ex_zeros (z : ℂ) : (z ^ 2 - 1) * (z ^ 4 - 2 * z ^ 2 - 1) = 0 ↔
    z = 1 ∨ z = -1 ∨ z = (√(1 + √2) : ℝ) ∨ z = -(√(1 + √2) : ℝ) ∨ z = (√(√2 - 1) : ℝ) * Complex.I ∨ z = -((√(√2 - 1) : ℝ) * Complex.I) := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h4 : 1 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h5 : √(√2 - 1) * √(√2 - 1) = √2 - 1 := Real.mul_self_sqrt (by linarith)
  have h6 : √(1 + √2) * √(1 + √2) = 1 + √2 := Real.mul_self_sqrt (by linarith)
  have h2' : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by rw [pow_two, ← Complex.ofReal_mul, h2]; norm_num
  have h5' : ((√(√2 - 1) : ℝ) : ℂ) ^ 2 = ((√2 : ℝ) : ℂ) - 1 := by rw [pow_two, ← Complex.ofReal_mul, h5]; push_cast; ring
  have h6' : ((√(1 + √2) : ℝ) : ℂ) ^ 2 = 1 + ((√2 : ℝ) : ℂ) := by rw [pow_two, ← Complex.ofReal_mul, h6]; push_cast; ring
  have key : (z ^ 2 - 1) * (z ^ 4 - 2 * z ^ 2 - 1) = (z - 1) * (z + 1) * (z - (√(1 + √2) : ℝ)) * (z + (√(1 + √2) : ℝ)) * (z - (√(√2 - 1) : ℝ) * Complex.I) * (z + (√(√2 - 1) : ℝ) * Complex.I) := by
    have a : (z - (√(1 + √2) : ℝ)) * (z + (√(1 + √2) : ℝ)) = z ^ 2 - 1 - ((√2 : ℝ) : ℂ) := by
      linear_combination -h6'
    have b : (z - (√(√2 - 1) : ℝ) * Complex.I) * (z + (√(√2 - 1) : ℝ) * Complex.I) = z ^ 2 - 1 + ((√2 : ℝ) : ℂ) := by
      linear_combination h5' - ((√(√2 - 1) : ℝ) : ℂ) ^ 2 * Complex.I_sq
    calc _ = (z - 1) * (z + 1) * ((z ^ 2 - 1 - ((√2 : ℝ) : ℂ)) * (z ^ 2 - 1 + ((√2 : ℝ) : ℂ))) := by linear_combination (z ^ 2 - 1) * h2'
      _ = _ := by rw [← a, ← b]; ring
  rw [key]
  simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc]

/-- **Example 4.6 (type A_3).**

SOURCE: the short paper on the doubled cluster fan, Example 4.6 (label `ex:A3pair`), all of its claims. The library had only the existence of a pair of clusters with this polynomial (`REM8.TYPEA3`, `ClusterFan.Question_8_9_c`).

HAND PROOF. The middle node is in `I_0`, so `c_0 = s_2`, `c_1 = s_1 s_3`, and `h = 4`. The places at the times `0`, `1`, `1` over the nodes `2`, `1`, `3` have the labels `-α_2`, `α_1`, `α_3`; the places at the times `2`, `3`, `3` over the same
nodes have the labels `α_1 + α_2 + α_3`, `α_2 + α_3`, `α_1 + α_2`: calculate `d_(t,j) = F_t α_j` with `F_1 = c_0`, `F_2 = c_0 c_1`, `F_3 = c_0 c_1 c_0`. All times of `C` are in the window `[T - 4, T + 1]` for `T = 2` and `T = 3`, so the numbers
`G_ab` are the coefficients in `α_1 + α_2 + α_3 = -(-α_2) + α_1 + α_3`, `α_2 + α_3 = -(-α_2) + α_3` and `α_1 + α_2 = -(-α_2) + α_1`, and `E_ab = T + 1 - t_a`. The expansion of the determinant gives `det(G_ab) = -1` and
`det([E_ab] G_ab) = [3]([3]² - 2[2][4])`. By Proposition 4.4, `det(μ - Mo) = [3](2[2][4] - [3]²)`, and with `[2] = μ`, `[3] = μ² - 1`, `[4] = μ³ - 2μ` this is `(μ² - 1)(μ⁴ - 2μ² - 1)`. In `μ²` the second factor has the zeros
`1 + √2` and `1 - √2 < 0`, so the zeros are `±1`, `±√(1 + √2)` and `±i√(√2 - 1)`. And `1 + √2 < (3 + √5)/2 = (2 cos(π/5))²`.

FIDELITY. The Coxeter matrix is Mathlib's `CoxeterMatrix.A 3`, with the nodes `0`, `1`, `2` for the printed `1`, `2`, `3`; `χ.colour 1 = false` says that the middle node is in `I_0`. `Labels` says that the lists `exC`, `exD` are the labels of the
printed places in the printed orders. "the places at the times 0 and 1 form a cluster" is `Lists χ exC`. The matrix `G` is the only window matrix; the matrix `E` is that of the library for this pair. The operator is `U + D` on the
space `cutSeq` of the periodic sequences in the cut spaces, the form of `Mo` in the release; the passage to the printed quotient is in the file `PrintedOperator`. The approximate numbers `1.554` and `1.618` are not in the statement; the exact comparison is. -/
theorem example_A3 {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A 3) W) (χ : Bicolouring cs) (h1 : χ.colour 1 = false) :
    χ.order = 4 ∧
    (Labels χ exC ![(0, 1), (1, 0), (1, 2)] ∧ Lists χ exC) ∧ (Labels χ exD ![(2, 1), (3, 0), (3, 2)] ∧ Lists χ exD) ∧
    (∀ G : Matrix (Fin 3) (Fin 3) ℝ, IsWindow χ exC exD G ↔ G = !![-1, -1, -1; 1, 0, 1; 1, 1, 0]) ∧
    (∀ i j, Eab χ exC exD i j = (!![3, 4, 4; 2, 3, 3; 2, 3, 3] : Matrix (Fin 3) (Fin 3) ℤ) i j) ∧
    (!![-1, -1, -1; 1, 0, 1; 1, 1, 0] : Matrix (Fin 3) (Fin 3) ℝ).det = -1 ∧
    (∀ m : ℝ, (brM χ exC exD exG m).det = (Chebyshev.S ℝ 2).eval m * ((Chebyshev.S ℝ 2).eval m ^ 2 - 2 * (Chebyshev.S ℝ 1).eval m * (Chebyshev.S ℝ 3).eval m)) ∧
    (∃ _ : Module.Finite ℝ (cutSeq χ exC exD exG), (∃! U : Module.End ℝ (cutSeq χ exC exD exG), IsUp χ exC exD exG U) ∧ (∃! D : Module.End ℝ (cutSeq χ exC exD exG), IsDn χ exC exD exG D) ∧
      ∀ U D : Module.End ℝ (cutSeq χ exC exD exG), IsUp χ exC exD exG U → IsDn χ exC exD exG D →
        (U + D).charpoly = Chebyshev.S ℝ 2 * (2 * Chebyshev.S ℝ 1 * Chebyshev.S ℝ 3 - Chebyshev.S ℝ 2 ^ 2) ∧
        (U + D).charpoly = (Polynomial.X ^ 2 - 1) * (Polynomial.X ^ 4 - 2 * Polynomial.X ^ 2 - 1)) ∧
    (∀ z : ℂ, (z ^ 2 - 1) * (z ^ 4 - 2 * z ^ 2 - 1) = 0 ↔
      z = 1 ∨ z = -1 ∨ z = (√(1 + √2) : ℝ) ∨ z = -(√(1 + √2) : ℝ) ∨ z = (√(√2 - 1) : ℝ) * Complex.I ∨ z = -((√(√2 - 1) : ℝ) * Complex.I)) ∧
    0 < √(√2 - 1) ∧
    (∀ x : ℝ, (x ^ 2 - 1) * (x ^ 4 - 2 * x ^ 2 - 1) = 0 → x ≤ √(1 + √2)) ∧ √(1 + √2) < 2 * Real.cos (Real.pi / 5) := by
  have hc := REM8.TA3.colours cs χ
  have h0 : χ.colour 0 = true := by have := hc.1; rw [h1] at this; simpa using this
  have h2 : χ.colour 2 = true := by have := hc.2; rw [h1] at this; simpa using this
  have la : Lists χ exC := REM8.TA3.laB cs χ h0 h1 h2
  have lb : Lists χ exD := REM8.TA3.lbB cs χ h0 h1 h2
  have hG := ex_G cs χ h0 h1 h2
  obtain ⟨p1, p2⟩ := ex_places cs χ h0 h1 h2
  have hE := ex_E cs χ h0 h1 h2
  have hC := (FANCHAR.unitProof_FANCHAR _ W _ cs irr χ).1 exC exD la lb
  have hdet : exG.det = -1 := by unfold exG; rw [Matrix.det_fin_three]; simp
  have hbr : ∀ m : ℝ, (brM χ exC exD exG m).det = (Chebyshev.S ℝ 2).eval m * ((Chebyshev.S ℝ 2).eval m ^ 2 - 2 * (Chebyshev.S ℝ 1).eval m * (Chebyshev.S ℝ 3).eval m) := fun m => by
    rw [Matrix.det_fin_three]
    simp only [brM, Matrix.of_apply, hE]
    simp [exE, exG]
    ring
  have e2 : 1 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have e3 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨REM8.TA3.ordB cs χ h0 h1 h2, ⟨p1, la⟩, ⟨p2, lb⟩, fun G => ⟨fun h => hC.1.unique h hG, fun h => h ▸ hG⟩, hE, hdet, hbr, ?_, ex_zeros,
    Real.sqrt_pos.2 (by linarith), fun x hx => ?_, ?_⟩
  · obtain ⟨-, ⟨hfin, hU, hD⟩, h3⟩ := hC.2 _ hG
    refine ⟨hfin, hU, hD, fun U D hU' hD' => ?_⟩
    have h4 := (h3 U D hU' hD').1
    have key : (U + D).charpoly = Chebyshev.S ℝ 2 * (2 * Chebyshev.S ℝ 1 * Chebyshev.S ℝ 3 - Chebyshev.S ℝ 2 ^ 2) := by
      refine Polynomial.funext fun m => ?_
      have h5 := h4 m
      rw [hbr, hdet] at h5
      rw [LinearMap.eval_charpoly, Algebra.algebraMap_eq_smul_one]
      simp only [eval_mul, eval_sub, eval_pow, eval_ofNat]
      linarith
    refine ⟨key, key.trans (Polynomial.funext fun m => ?_)⟩
    obtain ⟨c1, c2, c3⟩ := REM8.TA3.cheb m
    simp only [eval_mul, eval_sub, eval_pow, eval_ofNat, eval_X, eval_one, c1, c2, c3]
    ring
  · refine Real.le_sqrt_of_sq_le ?_
    rcases mul_eq_zero.1 hx with h | h
    · linarith
    · have h' : (x ^ 2 - 1 - √2) * (x ^ 2 - 1 + √2) = 0 := by linear_combination h - e3
      rcases mul_eq_zero.1 h' with h' | h' <;> linarith
  · rw [Real.cos_pi_div_five, Real.sqrt_lt' (by positivity)]
    have f5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
    have f6 : (2.2 : ℝ) < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have f7 : √2 < 1.5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith

end SHORTFAN
