/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base029.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F29

namespace ZeroPoly

section DetPoly

variable {B : Type*} [DecidableEq B]

/-- The matrix whose determinant is `detPoly M Y` (the same term as in the definition of `detPoly`). -/
noncomputable def detMat (M : CoxeterMatrix B) (Y : Finset B) : Matrix Y Y (Polynomial ℝ) :=
  Matrix.of fun u v : Y =>
    (if u = v then 1 + Polynomial.X ^ 2 else 0) - Polynomial.C (2 * chebN M u v) * Polynomial.X

theorem detPoly_eq_det (M : CoxeterMatrix B) (Y : Finset B) : detPoly M Y = (detMat M Y).det := rfl

theorem chebN_self (M : CoxeterMatrix B) (u : B) : chebN M u u = 0 := by
  simp [chebN]

/-- `P_Y(0) = 1`. -/
theorem detPoly_coeff_zero (M : CoxeterMatrix B) (Y : Finset B) : (detPoly M Y).coeff 0 = 1 := by
  rw [detPoly_eq_det, Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  have h : (Polynomial.evalRingHom (0 : ℝ)).mapMatrix (detMat M Y) = 1 := by
    ext u v
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, detMat, Matrix.of_apply, Matrix.one_apply]
    by_cases huv : u = v
    · rw [ite_eq_left huv, ite_eq_left huv]
      simp
    · rw [ite_eq_right huv, ite_eq_right huv]
      simp
  rw [h, Matrix.det_one]

/-- The ring hom `p ↦ p(-z)`, with values in power series. -/
noncomputable def negHom : Polynomial ℝ →+* PowerSeries ℝ :=
  (PowerSeries.rescale (-1 : ℝ)).comp Polynomial.coeToPowerSeries.ringHom

theorem negHom_apply (p : Polynomial ℝ) :
    negHom p = PowerSeries.rescale (-1 : ℝ) (p : PowerSeries ℝ) := rfl

theorem coeHom_apply (p : Polynomial ℝ) :
    Polynomial.coeToPowerSeries.ringHom p = (p : PowerSeries ℝ) := rfl

theorem rescale_C (a b : ℝ) : PowerSeries.rescale b (PowerSeries.C a) = PowerSeries.C a := by
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  by_cases hn : n = 0
  · rw [ite_eq_left hn, hn, pow_zero, one_mul]
  · rw [ite_eq_right hn, mul_zero]

theorem negHom_X : negHom (Polynomial.X : Polynomial ℝ) = -PowerSeries.X := by
  rw [negHom_apply, Polynomial.coe_X, PowerSeries.rescale_neg_one_X]

theorem negHom_C (a : ℝ) : negHom (Polynomial.C a) = PowerSeries.C a := by
  rw [negHom_apply, Polynomial.coe_C, rescale_C]

theorem coeHom_X : Polynomial.coeToPowerSeries.ringHom (Polynomial.X : Polynomial ℝ) = PowerSeries.X := by
  rw [coeHom_apply, Polynomial.coe_X]

theorem coeHom_C (a : ℝ) : Polynomial.coeToPowerSeries.ringHom (Polynomial.C a) = PowerSeries.C a := by
  rw [coeHom_apply, Polynomial.coe_C]

/-- The colour sign `ε u = ±1`. -/
noncomputable def sgn (col : B → Bool) (u : B) : ℝ := if col u then 1 else -1

omit [DecidableEq B] in
theorem sgn_mul_self (col : B → Bool) (u : B) : sgn col u * sgn col u = 1 := by
  unfold sgn
  split_ifs <;> norm_num

omit [DecidableEq B] in
theorem sgn_mul_sgn_of_ne (col : B → Bool) {u v : B} (h : col u ≠ col v) : sgn col u * sgn col v = -1 := by
  unfold sgn
  revert h
  cases col u <;> cases col v <;> simp

/-- conjugating by the colour sign matrix turns `A(z)` into `A(-z)`, when distinct nodes of
one colour have `N_uv = 0`. -/
theorem negHom_mapMatrix (M : CoxeterMatrix B) (col : B → Bool)
    (hcol : ∀ u v : B, u ≠ v → col u = col v → chebN M u v = 0) (Y : Finset B) :
    negHom.mapMatrix (detMat M Y) =
      Matrix.diagonal (fun u : Y => PowerSeries.C (sgn col u)) *
        Polynomial.coeToPowerSeries.ringHom.mapMatrix (detMat M Y) *
          Matrix.diagonal (fun u : Y => PowerSeries.C (sgn col u)) := by
  refine Matrix.ext fun u v => ?_
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, RingHom.mapMatrix_apply, Matrix.map_apply, detMat,
    Matrix.of_apply]
  by_cases huv : u = v
  · subst huv
    have hC : PowerSeries.C (sgn col (u : B)) * PowerSeries.C (sgn col (u : B)) = 1 := by
      rw [← map_mul, sgn_mul_self, map_one]
    rw [ite_eq_left rfl, chebN_self, mul_zero, map_zero, zero_mul, sub_zero, map_add, map_add, map_one, map_one,
      map_pow, map_pow, negHom_X, coeHom_X]
    linear_combination (-(1 + PowerSeries.X ^ 2 : PowerSeries ℝ)) * hC
  · have hne : (u : B) ≠ v := fun h => huv (Subtype.ext h)
    have hN : sgn col (u : B) * sgn col (v : B) * chebN M u v = -chebN M u v := by
      by_cases hc : col u = col v
      · rw [hcol u v hne hc]
        ring
      · rw [sgn_mul_sgn_of_ne col hc]
        ring
    have hprod : PowerSeries.C (sgn col (u : B)) * PowerSeries.C (sgn col (v : B)) *
        PowerSeries.C (2 * chebN M u v) = -PowerSeries.C (2 * chebN M u v) := by
      rw [← map_mul, ← map_mul, ← map_neg]
      congr 1
      linear_combination 2 * hN
    rw [ite_eq_right huv, zero_sub, map_neg negHom, map_neg Polynomial.coeToPowerSeries.ringHom,
      map_mul negHom, map_mul Polynomial.coeToPowerSeries.ringHom, negHom_X, negHom_C, coeHom_X, coeHom_C]
    linear_combination (PowerSeries.X : PowerSeries ℝ) * hprod

/-- `P_Y(-z) = P_Y(z)` (as power series), when distinct nodes of one colour have `N_uv = 0`. -/
theorem detPoly_rescale (M : CoxeterMatrix B) (col : B → Bool)
    (hcol : ∀ u v : B, u ≠ v → col u = col v → chebN M u v = 0) (Y : Finset B) :
    PowerSeries.rescale (-1 : ℝ) (detPoly M Y : PowerSeries ℝ) = (detPoly M Y : PowerSeries ℝ) := by
  rw [← negHom_apply, ← coeHom_apply, detPoly_eq_det, RingHom.map_det, RingHom.map_det,
    negHom_mapMatrix M col hcol Y, Matrix.det_mul, Matrix.det_mul]
  have hDD : Matrix.diagonal (fun u : Y => PowerSeries.C (sgn col (u : B))) *
      Matrix.diagonal (fun u : Y => PowerSeries.C (sgn col (u : B))) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have : (fun u : Y => PowerSeries.C (sgn col (u : B)) * PowerSeries.C (sgn col (u : B))) =
        fun _ => (1 : PowerSeries ℝ) := by
      funext u
      rw [← map_mul, sgn_mul_self, map_one]
    rw [this, Matrix.diagonal_one]
  have hdet : (Matrix.diagonal (fun u : Y => PowerSeries.C (sgn col (u : B)))).det *
      (Matrix.diagonal (fun u : Y => PowerSeries.C (sgn col (u : B)))).det = 1 := by
    rw [← Matrix.det_mul, hDD, Matrix.det_one]
  linear_combination (Polynomial.coeToPowerSeries.ringHom.mapMatrix (detMat M Y)).det * hdet

/-- the odd coefficients of `P_Y` vanish. -/
theorem detPoly_coeff_odd (M : CoxeterMatrix B) (col : B → Bool)
    (hcol : ∀ u v : B, u ≠ v → col u = col v → chebN M u v = 0) (Y : Finset B) {n : ℕ} (hn : Odd n) :
    (detPoly M Y).coeff n = 0 := by
  have h := congrArg (fun p => PowerSeries.coeff n p) (detPoly_rescale M col hcol Y)
  simp only [PowerSeries.coeff_rescale, Polynomial.coeff_coe, hn.neg_one_pow] at h
  linarith

end DetPoly

section Rescale

theorem rescale_inv_eq (g : PowerSeries ℝ) (hg0 : PowerSeries.constantCoeff g ≠ 0)
    (hg : PowerSeries.rescale (-1 : ℝ) g = g) : PowerSeries.rescale (-1 : ℝ) g⁻¹ = g⁻¹ := by
  calc PowerSeries.rescale (-1 : ℝ) g⁻¹ = PowerSeries.rescale (-1 : ℝ) g⁻¹ * (g * g⁻¹) := by
        rw [PowerSeries.mul_inv_cancel g hg0, mul_one]
    _ = (PowerSeries.rescale (-1 : ℝ) g⁻¹ * PowerSeries.rescale (-1 : ℝ) g) * g⁻¹ := by
        rw [hg]
        ring
    _ = PowerSeries.rescale (-1 : ℝ) (g⁻¹ * g) * g⁻¹ := by rw [map_mul]
    _ = g⁻¹ := by rw [PowerSeries.inv_mul_cancel g hg0, map_one, one_mul]

theorem coeff_odd_of_rescale (f : PowerSeries ℝ) (hf : PowerSeries.rescale (-1 : ℝ) f = f) {n : ℕ}
    (hn : Odd n) : PowerSeries.coeff n f = 0 := by
  have h := congrArg (fun p => PowerSeries.coeff n p) hf
  simp only [PowerSeries.coeff_rescale, hn.neg_one_pow] at h
  linarith

end Rescale

/-! ## Colours, path weights -/

section Colour

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- Distinct nodes of one colour have `N_uv = cos (π / 2) = 0`. -/
theorem chebN_eq_zero_of_colour_eq [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {u v : B}
    (huv : u ≠ v) (h : χ.colour u = χ.colour v) : chebN M u v = 0 := by
  have h2 : M u v = 2 := Glue.coxeterMatrix_eq_two_of_colour_eq χ huv h
  have : chebN M u v = Real.cos (Real.pi / (M u v : ℝ)) := by
    simp [chebN, huv]
  rw [this, h2]
  norm_num [Real.cos_pi_div_two]

open Classical in
/-- `π(s, t) ≠ 0`: every factor `2 cos (π / m_e)` over an edge `e` is `≥ 1`. -/
theorem pathWeight_ne_zero [Fintype B] (M : CoxeterMatrix B) (s t : B) : pathWeight M s t ≠ 0 := by
  unfold pathWeight
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  rw [Finset.mem_filter] at hp
  obtain ⟨hne, h2⟩ := Glue.coxeterGraph_adj_iff.mp hp.2.1
  have := Glue.gram_le_neg_half hne h2
  apply ne_of_gt
  linarith

end Colour

section Series

variable {B : Type*} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}

theorem exists_quotient (PS PX : Polynomial ℝ) (f : PowerSeries ℝ) (ρ : ℕ → ℝ) (h : ℕ)
    (hPSf : (PS : PowerSeries ℝ) * f = PX) (hodd : ∀ n : ℕ, Odd n → PowerSeries.coeff n f = 0)
    (hρ : ∀ l : ℕ, ρ l = PowerSeries.coeff (2 * l) f)
    (hper : ∀ l : ℕ, PowerSeries.coeff (2 * (l + h)) f = PowerSeries.coeff (2 * l) f) :
    ∃ q : Polynomial ℝ, PS * q = PX * (Polynomial.X ^ (2 * h) - 1) ∧
      ∀ l : ℕ, l < h → ρ l = -q.coeff (2 * l) := by
  set R : Polynomial ℝ := ∑ l ∈ Finset.range h, Polynomial.C (ρ l) * Polynomial.X ^ (2 * l) with hR
  have hRcoeff : ∀ n : ℕ, R.coeff n = ∑ l ∈ Finset.range h, if n = 2 * l then ρ l else 0 := by
    intro n
    rw [hR, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
  have hRf : (R : PowerSeries ℝ) = (1 - PowerSeries.X ^ (2 * h)) * f := by
    ext n
    rw [Polynomial.coeff_coe, hRcoeff, sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · by_cases hm : m < h
      · rw [Finset.sum_eq_single m, ite_eq_left rfl, ite_eq_right (by omega), sub_zero, hρ]
        · intro l _ hl
          exact ite_eq_right (by omega)
        · intro hm'
          exact absurd (Finset.mem_range.mpr hm) hm'
      · rw [Finset.sum_eq_zero, ite_eq_left (by omega)]
        · have hp := hper (m - h)
          rw [show m - h + h = m by omega] at hp
          rw [show 2 * m - 2 * h = 2 * (m - h) by omega, hp, sub_self]
        · intro l hl
          have := Finset.mem_range.mp hl
          exact ite_eq_right (by omega)
    · rw [Finset.sum_eq_zero, hodd (2 * m + 1) ⟨m, rfl⟩]
      · by_cases h2 : 2 * h ≤ 2 * m + 1
        · rw [ite_eq_left h2, hodd (2 * m + 1 - 2 * h) ⟨m - h, by omega⟩, sub_zero]
        · rw [ite_eq_right h2, sub_zero]
      · intro l _
        exact ite_eq_right (by omega)
  have hmain : PS * R = PX * (1 - Polynomial.X ^ (2 * h)) := by
    refine Polynomial.coe_inj.mp ?_
    rw [Polynomial.coe_mul, Polynomial.coe_mul, hRf, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_pow, Polynomial.coe_X, ← hPSf]
    ring
  refine ⟨-R, ?_, ?_⟩
  · rw [mul_neg, hmain]
    ring
  · intro l hl
    rw [Polynomial.coeff_neg, neg_neg, hRcoeff, Finset.sum_eq_single l, ite_eq_left rfl]
    · intro l' _ hl'
      exact ite_eq_right (by omega)
    · intro h'
      exact absurd (Finset.mem_range.mpr hl) h'

/-- `holeRho` at a natural number `l` is the coefficient of `z^(2 l)` of `P_X / P_S`. -/
theorem holeRho_natCast (M : CoxeterMatrix B) (s t : B) (l : ℕ) :
    holeRho M s t (l : ℤ) = PowerSeries.coeff (2 * l)
      ((detPoly M (Finset.univ \ pathSet M s t) : PowerSeries ℝ) *
        (detPoly M Finset.univ : PowerSeries ℝ)⁻¹) := by
  unfold holeRho
  rw [ite_eq_right (by omega), Int.toNat_natCast]

end Series

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- the quotient `q = P_{S-[s,t]}(z²) (z^{2h} - 1) / P_S(z²)` is a polynomial and
`ρ_{s,t}(l) = -[z^{2l}] q` for `0 ≤ l < h`, `h = χ.order`. 1 ≤ k`) as `∀`s; For finite irreducible `W`, every bicolouring and all `s`,
`t`. -/
theorem zeroPoly [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs)
    (hHoleB : ∀ (s t : B), χ.colour s = true → ∀ (k : ℕ),
      CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ k) (simpleRoot s) t =
        pathWeight M s t * holeRho M s t ((k : ℤ) - (((coxeterGraph M).dist s t + 1) / 2 : ℕ)))
    (hHoleW : ∀ (s t : B), χ.colour s = false → ∀ (k : ℕ), 1 ≤ k →
      CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ k) (simpleRoot s) t =
        -(pathWeight M s t * holeRho M s t ((k : ℤ) - 1 - ((coxeterGraph M).dist s t / 2 : ℕ))))
    (s t : B) :
    ∃ q : Polynomial ℝ,
      detPoly M Finset.univ * q =
          detPoly M (Finset.univ \ pathSet M s t) * (Polynomial.X ^ (2 * χ.order) - 1) ∧
        ∀ l : ℕ, l < χ.order → holeRho M s t l = -q.coeff (2 * l) := by

  have hcol : ∀ u v : B, u ≠ v → χ.colour u = χ.colour v → chebN M u v = 0 :=
    fun u v huv h => chebN_eq_zero_of_colour_eq χ huv h
  -- the power series `f = P_X / P_S`
  obtain ⟨f, hf⟩ : ∃ f : PowerSeries ℝ, f = (detPoly M (Finset.univ \ pathSet M s t) : PowerSeries ℝ) *
      (detPoly M Finset.univ : PowerSeries ℝ)⁻¹ := ⟨_, rfl⟩
  have hρ : ∀ l : ℕ, holeRho M s t (l : ℤ) = PowerSeries.coeff (2 * l) f := by
    intro l
    rw [holeRho_natCast, hf]

  have hPS0 : PowerSeries.constantCoeff (detPoly M Finset.univ : PowerSeries ℝ) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, detPoly_coeff_zero]
    exact one_ne_zero
  have hPSf : (detPoly M Finset.univ : PowerSeries ℝ) * f = detPoly M (Finset.univ \ pathSet M s t) := by
    rw [hf, mul_left_comm, PowerSeries.mul_inv_cancel _ hPS0, mul_one]

  have hodd : ∀ n : ℕ, Odd n → PowerSeries.coeff n f = 0 := by
    intro n hn
    apply coeff_odd_of_rescale f _ hn
    rw [hf, map_mul, detPoly_rescale M χ.colour hcol,
      rescale_inv_eq _ hPS0 (detPoly_rescale M χ.colour hcol Finset.univ)]

  have hpw : pathWeight M s t ≠ 0 := pathWeight_ne_zero M s t
  have hc : ∀ k : ℕ, (χ.prod true * χ.prod false) ^ (k + χ.order) = (χ.prod true * χ.prod false) ^ k := by
    intro k
    rw [pow_add, show (χ.prod true * χ.prod false) ^ χ.order = 1 from pow_orderOf_eq_one _, mul_one]
  have hper : ∀ l : ℕ, holeRho M s t ((l + χ.order : ℕ) : ℤ) = holeRho M s t (l : ℤ) := by
    intro l
    cases hs : χ.colour s with
    | false =>
      obtain ⟨e, he⟩ : ∃ e : ℕ, (coxeterGraph M).dist s t / 2 = e := ⟨_, rfl⟩
      have h1 := hHoleW s t hs (l + 1 + e) (by omega)
      have h2 := hHoleW s t hs (l + 1 + e + χ.order) (by omega)
      rw [hc, he] at h2
      rw [he] at h1
      have h3 := h2.symm.trans h1
      rw [neg_inj] at h3
      have h4 := mul_left_cancel₀ hpw h3
      have a1 : ((l + 1 + e + χ.order : ℕ) : ℤ) - 1 - (e : ℤ) = ((l + χ.order : ℕ) : ℤ) := by
        push_cast
        ring
      have a2 : ((l + 1 + e : ℕ) : ℤ) - 1 - (e : ℤ) = (l : ℤ) := by
        push_cast
        ring
      rw [a1, a2] at h4
      exact h4
    | true =>
      obtain ⟨e, he⟩ : ∃ e : ℕ, ((coxeterGraph M).dist s t + 1) / 2 = e := ⟨_, rfl⟩
      have h1 := hHoleB s t hs (l + e)
      have h2 := hHoleB s t hs (l + e + χ.order)
      rw [hc, he] at h2
      rw [he] at h1
      have h3 := h2.symm.trans h1
      have h4 := mul_left_cancel₀ hpw h3
      have a1 : ((l + e + χ.order : ℕ) : ℤ) - (e : ℤ) = ((l + χ.order : ℕ) : ℤ) := by
        push_cast
        ring
      have a2 : ((l + e : ℕ) : ℤ) - (e : ℤ) = (l : ℤ) := by
        push_cast
        ring
      rw [a1, a2] at h4
      exact h4
  have hper' : ∀ l : ℕ, PowerSeries.coeff (2 * (l + χ.order)) f = PowerSeries.coeff (2 * l) f := by
    intro l
    rw [← hρ, ← hρ]
    exact hper l

  exact exists_quotient _ _ f (fun l => holeRho M s t (l : ℤ)) χ.order hPSf hodd hρ hper'

end Exports

end ZeroPoly

end F29
