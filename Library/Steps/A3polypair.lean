/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fussnp

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- Statement numbers in the comments of this file are those of an earlier version of the text, unless the comment names the fan paper or the geometry paper.
`ClusterFan/CORRESPONDENCE.md` gives the present numbers. -/

namespace A3POLY
open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ### Waves -/
section Wave

/-- the value at the angle `2 k t` of the wave with the coefficients `A`, `B` -/
noncomputable def wv (t A B : ℝ) (k : ℤ) : ℝ := A * Real.cos (2 * k * t) + B * Real.sin (2 * k * t)

/-- a wave that has its largest integer value `h` at `k₀` is close to `h cos` -/
theorem wave_bd {t A B h : ℝ} (ht : 0 < t) (ht' : t < Real.pi / 4) (hle : ∀ k, wv t A B k ≤ h) {k₀ : ℤ} (h0 : wv t A B k₀ = h) {e : ℤ} (he : e = 1 ∨ e = -1) {x : ℤ}
    (hx : 0 ≤ x) (hx' : 2 * (x : ℝ) * t ≤ Real.pi) :
    h * Real.cos ((2 * x + 1) * t) ≤ wv t A B (k₀ + e * x) * Real.cos t ∧ wv t A B (k₀ + e * x) * Real.cos t ≤ h * Real.cos ((2 * x - 1) * t) := by
  have hc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht (by linarith [Real.pi_pos])
  set c := -A * Real.sin (2 * k₀ * t) + B * Real.cos (2 * k₀ * t) with hcdef
  have hp : ∀ y : ℤ, wv t A B (k₀ + y) = h * Real.cos (2 * y * t) + c * Real.sin (2 * y * t) := by
    intro y
    rw [← h0, hcdef]; unfold wv
    rw [show 2 * ((k₀ + y : ℤ) : ℝ) * t = 2 * k₀ * t + 2 * y * t by push_cast; ring, Real.cos_add, Real.sin_add]; ring
  have e1 := hle (k₀ + 1)
  have e2 := hle (k₀ + (-1))
  rw [hp] at e1 e2
  have k1 : Real.cos (2 * ((1 : ℤ) : ℝ) * t) = 1 - 2 * Real.sin t ^ 2 := by rw [show 2 * ((1 : ℤ) : ℝ) * t = 2 * t by push_cast; ring, Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq t]
  have k2 : Real.sin (2 * ((1 : ℤ) : ℝ) * t) = 2 * Real.sin t * Real.cos t := by rw [show 2 * ((1 : ℤ) : ℝ) * t = 2 * t by push_cast; ring, Real.sin_two_mul]
  have k3 : 2 * ((-1 : ℤ) : ℝ) * t = -(2 * ((1 : ℤ) : ℝ) * t) := by push_cast; ring
  rw [k3, Real.cos_neg, Real.sin_neg] at e2
  rw [k1, k2] at e1 e2
  have c1 : c * Real.cos t ≤ h * Real.sin t := by
    have : Real.sin t * (c * Real.cos t) ≤ Real.sin t * (h * Real.sin t) := by nlinarith
    exact le_of_mul_le_mul_left this hs
  have c2 : -(h * Real.sin t) ≤ c * Real.cos t := by
    have : Real.sin t * (-(h * Real.sin t)) ≤ Real.sin t * (c * Real.cos t) := by nlinarith
    exact le_of_mul_le_mul_left this hs
  have hsx : 0 ≤ Real.sin (2 * x * t) := Real.sin_nonneg_of_nonneg_of_le_pi (by have : (0 : ℝ) ≤ x := by exact_mod_cast hx
                                                                                positivity) hx'
  rw [show (2 * (x : ℝ) + 1) * t = 2 * x * t + t by ring, show (2 * (x : ℝ) - 1) * t = 2 * x * t - t by ring, Real.cos_add, Real.cos_sub]
  rcases he with rfl | rfl
  · rw [one_mul, hp]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right c1 hsx, mul_le_mul_of_nonneg_right c2 hsx]
  · rw [neg_one_mul, hp, show 2 * ((-x : ℤ) : ℝ) * t = -(2 * x * t) by push_cast; ring, Real.cos_neg, Real.sin_neg]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right c1 hsx, mul_le_mul_of_nonneg_right c2 hsx]

end Wave

/-! ### The angle and the interval of heights -/
section Angle

/-- the data: `(2m+1) t = π/4` and `√2 cos t < β < √2 / cos t` -/
structure Dat (m : ℤ) (t β : ℝ) : Prop where
  hm : 1 ≤ m
  ht : (2 * m + 1) * t = Real.pi / 4
  lo : √2 * Real.cos t < β
  hi : β * Real.cos t < √2

variable {m : ℤ} {t β : ℝ} (P : Dat m t β)
include P

theorem Dat.tpos : 0 < t := by
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast P.hm
  have := P.ht
  by_contra h
  nlinarith [Real.pi_pos]

theorem Dat.tsmall : t ≤ Real.pi / 12 := by
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast P.hm
  have := P.ht
  nlinarith [P.tpos]

theorem Dat.tlt : t < Real.pi / 4 := by linarith [P.tsmall, Real.pi_pos]

theorem Dat.cpos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [P.tpos, Real.pi_pos], by linarith [P.tlt, Real.pi_pos]⟩
theorem Dat.spos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi P.tpos (by linarith [P.tlt, Real.pi_pos])
theorem Dat.scsq : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
theorem r2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
theorem Dat.bpos : 0 < β := lt_trans (mul_pos (by positivity) P.cpos) P.lo

/-- `sin t ≤ 0.2625` -/
theorem Dat.ssmall : Real.sin t ≤ 0.2625 := by
  have h1 := Real.sin_le P.tpos.le
  have h2 := P.tsmall
  have h3 := Real.pi_lt_d2
  linarith

theorem Dat.cbig : 0.96 ≤ Real.cos t := by
  have h1 := P.ssmall; have h2 := P.spos; have h3 := P.scsq; have h4 := P.cpos
  nlinarith

/-- `sin t < cos t` -/
theorem Dat.sc : Real.sin t < Real.cos t := by linarith [P.ssmall, P.cbig]

/-- the lower estimate of the mean of two waves with the same height -/
theorem Dat.mid {D : ℤ} (h0 : 0 ≤ D) (h1 : D ≤ 2 * m) : ∃ x : ℤ, 0 ≤ x ∧ x ≤ D ∧
    √2 ≤ Real.cos ((2 * x + 1) * t) + Real.cos ((2 * ((D - x : ℤ) : ℝ) + 1) * t) := by
  have hq := P.ht
  have ht := P.tpos
  have hc4 := Real.cos_pi_div_four
  have hs4 := Real.sin_pi_div_four
  rcases Int.even_or_odd' D with ⟨y, rfl | rfl⟩
  · refine ⟨y, by omega, by omega, ?_⟩
    have h2 : (y : ℝ) ≤ m := by exact_mod_cast (by omega : y ≤ m)
    have h3 : (0 : ℝ) ≤ y := by exact_mod_cast (by omega : 0 ≤ y)
    have h4 : Real.cos (Real.pi / 4) ≤ Real.cos ((2 * y + 1) * t) := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) (by nlinarith)
    rw [show 2 * y - y = y by ring]
    rw [hc4] at h4; linarith
  · refine ⟨y, by omega, by omega, ?_⟩
    have h2 : (y : ℝ) ≤ m - 1 := by exact_mod_cast (by omega : y ≤ m - 1)
    have h3 : (0 : ℝ) ≤ y := by exact_mod_cast (by omega : 0 ≤ y)
    have e : Real.cos ((2 * y + 1) * t) + Real.cos ((2 * ((2 * y + 1 - y : ℤ) : ℝ) + 1) * t) = 2 * Real.cos ((2 * y + 2) * t) * Real.cos t := by
      rw [show (2 * (y : ℝ) + 1) * t = (2 * y + 2) * t - t by ring, show (2 * ((2 * y + 1 - y : ℤ) : ℝ) + 1) * t = (2 * y + 2) * t + t by push_cast; ring, Real.cos_sub, Real.cos_add]; ring
    rw [e]
    have h4 : Real.cos (Real.pi / 4 - t) ≤ Real.cos ((2 * y + 2) * t) := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) (by nlinarith)
    rw [Real.cos_sub, hc4, hs4] at h4
    have h5 := P.cpos; have h6 := P.spos; have h7 := P.sc; have h8 := P.scsq
    have h9 : (0 : ℝ) < √2 := by positivity
    have h10 : 1 ≤ (Real.cos t + Real.sin t) * Real.cos t := by nlinarith
    have h11 := mul_le_mul_of_nonneg_right h4 h5.le
    nlinarith [mul_le_mul_of_nonneg_left h10 h9.le]

end Angle

/-! ### Which pairs of rays can be tight together -/
section Tight

/-- the coefficient functions on the four letters, the phase, and the sum over a set of letters -/
noncomputable def FF (t : ℝ) (a b : ZMod (3 + 1) → ℝ) (S : Finset (ZMod (3 + 1))) (k : ℤ) : ℝ := wv t (∑ p ∈ S, a p) (∑ p ∈ S, b p) k

/-- the height of a set of letters -/
noncomputable def hh (β : ℝ) (S : Finset (ZMod (3 + 1))) : ℝ := if S.card = 2 then β else 1

/-- the sums of the coefficients are zero -/
structure Zer (a b : ZMod (3 + 1) → ℝ) : Prop where
  sa : ∑ p, a p = 0
  sb : ∑ p, b p = 0

/-- all inequalities, for all proper nonempty sets and all phases -/
structure Lows (t β : ℝ) (a b : ZMod (3 + 1) → ℝ) : Prop extends Zer a b where
  le : ∀ S : Finset (ZMod (3 + 1)), S.Nonempty → S ≠ univ → ∀ k, FF t a b S k ≤ hh β S

variable {m : ℤ} {t β : ℝ} {a b : ZMod (3 + 1) → ℝ} (P : Dat m t β) (Q : Lows t β a b)

theorem FF_add (S T : Finset (ZMod (3 + 1))) (k : ℤ) : FF t a b (S ∪ T) k + FF t a b (S ∩ T) k = FF t a b S k + FF t a b T k := by
  have h1 := sum_union_inter (s₁ := S) (s₂ := T) (f := a)
  have h2 := sum_union_inter (s₁ := S) (s₂ := T) (f := b)
  unfold FF wv
  linear_combination Real.cos (2 * k * t) * h1 + Real.sin (2 * k * t) * h2

theorem FF_empty (k : ℤ) : FF t a b ∅ k = 0 := by unfold FF wv; simp

theorem FF_univ (Q : Zer a b) (k : ℤ) : FF t a b univ k = 0 := by unfold FF wv; rw [Q.sa, Q.sb]; ring

theorem FF_compl (Q : Zer a b) (S : Finset (ZMod (3 + 1))) (k : ℤ) : FF t a b Sᶜ k = -FF t a b S k := by
  have h := FF_add (t := t) (a := a) (b := b) S Sᶜ k
  rw [union_compl, inter_compl, FF_univ Q, FF_empty] at h; linarith

include P in
theorem FF_turn (S : Finset (ZMod (3 + 1))) (k : ℤ) : FF t a b S (k + (4 * m + 2)) = -FF t a b S k := by
  unfold FF wv
  have h : 2 * ((k + (4 * m + 2) : ℤ) : ℝ) * t = 2 * k * t + Real.pi := by push_cast; linear_combination 4 * P.ht
  rw [h, Real.cos_add_pi, Real.sin_add_pi]; ring

include P Q in
/-- the bounds for a tight set; `x` is the distance from the tight phase -/
theorem tight_bd {S : Finset (ZMod (3 + 1))} (h1 : S.Nonempty) (h2 : S ≠ univ) {k₀ k : ℤ} (h0 : FF t a b S k₀ = hh β S) (hk : |k - k₀| ≤ 4 * m + 2) :
    hh β S * Real.cos ((2 * |k - k₀| + 1) * t) ≤ FF t a b S k * Real.cos t ∧ FF t a b S k * Real.cos t ≤ hh β S * Real.cos ((2 * |k - k₀| - 1) * t) := by
  have hq := P.ht
  have hx : 2 * ((|k - k₀| : ℤ) : ℝ) * t ≤ Real.pi := by
    have : ((|k - k₀| : ℤ) : ℝ) ≤ 4 * m + 2 := by exact_mod_cast hk
    nlinarith [P.tpos]
  rcases le_total 0 (k - k₀) with h | h
  · have := wave_bd P.tpos P.tlt (Q.le S h1 h2) h0 (e := 1) (Or.inl rfl) (abs_nonneg (k - k₀)) hx
    rw [one_mul, abs_of_nonneg h, add_sub_cancel] at this
    rw [abs_of_nonneg h]; exact this
  · have := wave_bd P.tpos P.tlt (Q.le S h1 h2) h0 (e := -1) (Or.inr rfl) (abs_nonneg (k - k₀)) hx
    rw [neg_one_mul, abs_of_nonpos h, neg_neg, add_sub_cancel] at this
    rw [abs_of_nonpos h]; exact this

variable {S T : Finset (ZMod (3 + 1))} (hS : S.Nonempty) (hS' : S ≠ univ) (hT : T.Nonempty) (hT' : T ≠ univ) {k l : ℤ}
  (h1 : FF t a b S k = hh β S) (h2 : FF t a b T l = hh β T)

include P Q hS hS' h1 in
/-- (a) the same set twice -/
theorem ex_same (h2 : FF t a b S l = hh β S) (hD : |l - k| ≤ 2 * m + 1) : |l - k| ≤ 1 := by
  by_contra hc
  have hb := (tight_bd P Q hS hS' h1 (k := l) (by have := P.hm; omega)).2
  rw [h2] at hb
  have hpos : 0 < hh β S := by unfold hh; split_ifs; exacts [P.bpos, one_pos]
  have h3 := le_of_mul_le_mul_left hb hpos
  have h4 : (2 : ℝ) ≤ ((|l - k| : ℤ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ |l - k|)
  have h5 : ((|l - k| : ℤ) : ℝ) ≤ 2 * m + 1 := by exact_mod_cast hD
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := t) (y := (2 * ((|l - k| : ℤ) : ℝ) - 1) * t) P.tpos.le (by nlinarith [P.ht, P.tpos, Real.pi_pos]) (by nlinarith [P.tpos])
  linarith

include P Q hS hS' hT hT' h1 h2 in
/-- (b) two sets of the same height `η` whose union and intersection have together a height `κ` with `κ cos t < √2 η` -/
theorem ex_cross {η κ : ℝ} (hη : 0 < η) (e1 : hh β S = η) (e2 : hh β T = η) (hκ : ∀ j, FF t a b (S ∪ T) j + FF t a b (S ∩ T) j ≤ κ) (hκ' : κ * Real.cos t < √2 * η)
    (hD : |l - k| ≤ 2 * m) : False := by
  wlog hle : k ≤ l generalizing S T k l
  · exact this hT hT' hS hS' h2 h1 e2 e1 (by rw [union_comm, inter_comm]; exact hκ) (by rwa [abs_sub_comm]) (by omega)
  rw [abs_of_nonneg (by omega)] at hD
  obtain ⟨x, h3, h4, h5⟩ := P.mid (D := l - k) (by omega) hD
  have hm := P.hm
  have b1 := (tight_bd P Q hS hS' h1 (k := k + x) (by rw [add_sub_cancel_left, abs_of_nonneg h3]; omega)).1
  have b2 := (tight_bd P Q hT hT' h2 (k := k + x) (by rw [abs_of_nonpos (by omega)]; omega)).1
  rw [show |k + x - k| = x by rw [add_sub_cancel_left]; exact abs_of_nonneg h3, e1] at b1
  rw [show |k + x - l| = l - k - x by rw [abs_of_nonpos (by omega)]; ring, e2] at b2
  have h6 := hκ (k + x)
  rw [FF_add] at h6
  have h7 := mul_le_mul_of_nonneg_right h6 P.cpos.le
  have h8 := mul_le_mul_of_nonneg_left h5 hη.le
  nlinarith

include P Q hS hS' hT hT' h1 h2 in
/-- (c) two sets whose union and intersection have together the height at most `κ`, `κ` smaller than one height minus `tan t` times the other -/
theorem ex_far {κ : ℝ} (hκ : ∀ j, FF t a b (S ∪ T) j + FF t a b (S ∩ T) j ≤ κ) (hκ' : κ * Real.cos t < hh β S * Real.cos t - hh β T * Real.sin t)
    (hD : |l - k| ≤ 2 * m + 1) : False := by
  have hm := P.hm
  have hD' : |k - l| ≤ 2 * m + 1 := by rwa [abs_sub_comm]
  have b2 := (tight_bd P Q hT hT' h2 (k := k) (by omega)).1
  have h6 := hκ k
  rw [FF_add, h1] at h6
  have hT0 : 0 < hh β T := by unfold hh; split_ifs; exacts [P.bpos, one_pos]
  have h5 : ((|k - l| : ℤ) : ℝ) ≤ 2 * m + 1 := by exact_mod_cast hD'
  have h7 : -Real.sin t ≤ Real.cos ((2 * ((|k - l| : ℤ) : ℝ) + 1) * t) := by
    rw [← Real.cos_add_pi_div_two]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by have h3 := P.tpos.le; have h4 : (0 : ℝ) ≤ ((|k - l| : ℤ) : ℝ) := Int.cast_nonneg (abs_nonneg _); exact mul_nonneg (by linarith) h3) (by linarith [P.tlt, Real.pi_pos]) (by nlinarith [P.ht, P.tpos])
  have h8 := mul_le_mul_of_nonneg_left h7 hT0.le
  have h9 := mul_le_mul_of_nonneg_right h6 P.cpos.le
  nlinarith

include P Q in
/-- (d) one letter in a set of two letters -/
theorem ex_in {S T : Finset (ZMod (3 + 1))} (hS : S.Nonempty) (hS' : S ≠ univ) (hT : T.Nonempty) (hT' : T ≠ univ) {k l : ℤ} (h1 : FF t a b S k = hh β S) (h2 : FF t a b T l = hh β T)
    (e1 : hh β S = 1) (e2 : hh β T = β) (hκ : ∀ j, FF t a b T j - FF t a b S j ≤ 1) (hD : |l - k| ≤ 2 * m + 1) : |l - k| ≤ m + 1 := by
  by_contra hc
  have hm := P.hm
  -- the direction `m` steps behind `l`, seen from `k`
  obtain ⟨j, hj1, hj2⟩ : ∃ j : ℤ, |j - l| = m ∧ |j - k| = |l - k| + m := by
    rcases le_total k l with h | h
    · refine ⟨l + m, ?_, ?_⟩
      · rw [add_sub_cancel_left]; exact abs_of_nonneg (by omega)
      · rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; ring
    · refine ⟨l - m, ?_, ?_⟩
      · rw [show l - m - l = -m by ring, abs_neg]; exact abs_of_nonneg (by omega)
      · rw [abs_of_nonpos (by omega), abs_of_nonpos (by omega)]; ring
  have b1 := (tight_bd P Q hT hT' h2 (k := j) (by omega)).1
  have b2 := (tight_bd P Q hS hS' h1 (k := j) (by omega)).2
  rw [hj1, e2, P.ht, Real.cos_pi_div_four] at b1
  rw [hj2, e1, one_mul, Int.cast_add] at b2
  have h4 : (m : ℝ) + 2 ≤ ((|l - k| : ℤ) : ℝ) := by exact_mod_cast (by omega : m + 2 ≤ |l - k|)
  have h5 : ((|l - k| : ℤ) : ℝ) ≤ 2 * m + 1 := by exact_mod_cast hD
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h7 : Real.cos ((2 * (((|l - k| : ℤ) : ℝ) + m) - 1) * t) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [P.ht, P.tpos]) (by nlinarith [P.ht, P.tpos, Real.pi_pos])
  have h8 := mul_le_mul_of_nonneg_right (hκ j) P.cpos.le
  have h9 := P.lo
  have h10 : (0 : ℝ) < √2 := by positivity
  have h11 := mul_lt_mul_of_pos_right h9 h10
  have h12 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h13 : √2 * Real.cos t * √2 = 2 * Real.cos t := by linear_combination Real.cos t * h12
  rw [h13] at h11
  linarith

end Tight
end A3POLY
