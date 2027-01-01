/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace C7Rec

open MvPolynomial Finset

section Scalar

variable {R : Type*} [CommRing R]

/-- The coefficients `C(j,s,g)` of the generating identity. -/
def coef (c : R) (j s g : ℕ) : R :=
  if j = 1 then 1
  else if g = 0 then (1 - 2 * c) * ∏ h ∈ range (j - 2), (1 + h * c)
  else (∏ l ∈ Icc 2 g, (1 - l * c)) * ∏ h ∈ range (j - g), (1 + ((s : R) - 2 + h) * c)

theorem coef_pos (c : R) (j s g : ℕ) (hg : 0 < g) (hj : g ≤ j) :
    coef c j s g = (∏ l ∈ Icc 2 g, (1 - l * c)) * ∏ h ∈ range (j - g), (1 + ((s : R) - 2 + h) * c) := by
  unfold coef
  by_cases h1 : j = 1
  · obtain rfl : g = 1 := by omega
    subst h1; simp
  · rw [ite_eq_right h1, ite_eq_right hg.ne']

theorem coef_zero (c : R) (m s : ℕ) :
    coef c (m + 2) s 0 = (1 - 2 * c) * ∏ h ∈ range m, (1 + (h : R) * c) := by
  unfold coef
  rw [ite_eq_right (by omega), ite_eq_left rfl, Nat.add_sub_cancel]

theorem prod_shift (a c : R) (m : ℕ) :
    ∏ h ∈ range (m + 1), (a + ((h : R) + 1) * c) - ∏ h ∈ range (m + 1), (a + (h : R) * c) =
      ((m : R) + 1) * c * ∏ h ∈ range m, (a + ((h : R) + 1) * c) := by
  rw [prod_range_succ, prod_range_succ' (fun h : ℕ => a + (h : R) * c)]
  have : ∏ h ∈ range m, (a + (((h + 1 : ℕ) : R)) * c) = ∏ h ∈ range m, (a + ((h : R) + 1) * c) :=
    prod_congr rfl fun h _ => by push_cast; ring
  rw [this]; push_cast; ring

theorem Icc_succ (c : R) (g : ℕ) (hg : 0 < g) :
    ∏ l ∈ Icc 2 (g + 1), (1 - (l : R) * c) = (∏ l ∈ Icc 2 g, (1 - (l : R) * c)) * (1 - ((g : R) + 1) * c) := by
  rw [prod_Icc_succ_top (by omega)]; push_cast; ring

/-- Exponent zero at the new label. -/
theorem rec_zero (c : R) (j s g : ℕ) (hj : 0 < j) (hg : g ≤ j) (hs : g = 0 → s = 0) :
    coef c (j + 1) s g = (1 + ((s : R) + j - g - 2) * c) * coef c j s g - if j = 1 ∧ g = 0 then c else 0 := by
  rcases Nat.eq_zero_or_pos g with h0 | h0
  · subst h0
    obtain rfl := hs rfl
    unfold coef
    by_cases h1 : j = 1
    · subst h1; simp; ring
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right h1, ite_eq_left rfl, ite_eq_right (by omega),
        show m + 2 + 1 - 2 = m + 1 by omega, show m + 2 - 2 = m by omega, prod_range_succ]
      push_cast; ring
  · rw [coef_pos c _ _ _ h0 (by omega), coef_pos c _ _ _ h0 hg, ite_eq_right (by omega),
      show j + 1 - g = (j - g) + 1 by omega, prod_range_succ, Nat.cast_sub hg]
    ring

/-- Exponent `v >= 2` at the new label. -/
theorem rec_large (c : R) (j s g v : ℕ) (hj : 0 < j) (hg : g ≤ j) :
    coef c (j + 1) (s + v + 1) (g + 1) - coef c (j + 1) (s + v) (g + 1) =
      c * ((j : R) - g) * coef c j (s + v + 1) (g + 1) := by
  rw [coef_pos c _ _ _ (Nat.succ_pos g) (by omega), coef_pos c _ _ _ (Nat.succ_pos g) (by omega)]
  rcases Nat.lt_or_ge g j with h | h
  · obtain ⟨m, rfl⟩ : ∃ m, j = g + 1 + m := ⟨j - (g + 1), by omega⟩
    rw [coef_pos c _ _ _ (Nat.succ_pos g) (by omega), show g + 1 + m + 1 - (g + 1) = m + 1 by omega,
      show g + 1 + m - (g + 1) = m by omega, ← mul_sub]
    have h1 := prod_shift (1 + ((s : R) + v - 2) * c) c m
    have e1 : ∀ N : ℕ, ∏ h ∈ range N, (1 + (((s + v + 1 : ℕ) : R) - 2 + h) * c) =
        ∏ h ∈ range N, (1 + ((s : R) + v - 2) * c + ((h : R) + 1) * c) := fun N =>
      prod_congr rfl fun h _ => by push_cast; ring
    have e2 : ∏ h ∈ range (m + 1), (1 + (((s + v : ℕ) : R) - 2 + h) * c) =
        ∏ h ∈ range (m + 1), (1 + ((s : R) + v - 2) * c + (h : R) * c) :=
      prod_congr rfl fun h _ => by push_cast; ring
    rw [e1, e1, e2, h1]; push_cast; ring
  · obtain rfl : g = j := le_antisymm hg h
    simp

/-- Exponent one at the new label. -/
theorem rec_one (c : R) (j s g : ℕ) (hj : 0 < j) (hg : g ≤ j) (hs : g = 0 → s = 0) :
    coef c (j + 1) (s + 1) (g + 1) - coef c (j + 1) s g =
      c * ((j : R) - g) * coef c j (s + 1) (g + 1) - c * ((j : R) - 1 + s) * coef c j s g := by
  rw [rec_zero c j s g hj hg hs, coef_pos c _ _ _ (Nat.succ_pos g) (by omega)]
  rcases Nat.eq_zero_or_pos g with h0 | h0
  · subst h0
    obtain rfl := hs rfl
    rw [coef_pos c _ _ _ (Nat.succ_pos 0) (by omega)]
    rcases Nat.lt_or_ge 1 j with h | h
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
      rw [coef_zero, ite_eq_right (by omega), show m + 2 + 1 - Nat.succ 0 = m + 1 + 1 by omega,
        show m + 2 - Nat.succ 0 = m + 1 by omega]
      have e1 : ∏ h ∈ range m, (1 + (((0 + 1 : ℕ) : R) - 2 + ((h + 1 : ℕ) : R)) * c) = ∏ h ∈ range m, (1 + (h : R) * c) :=
        prod_congr rfl fun h _ => by push_cast; ring
      have e2 : ∏ h ∈ range (m + 1), (1 + (((0 + 1 : ℕ) : R) - 2 + ((h + 1 : ℕ) : R)) * c) =
          (∏ h ∈ range m, (1 + (h : R) * c)) * (1 + (m : R) * c) := by
        rw [prod_range_succ, e1]; push_cast; ring
      have e3 : ∏ h ∈ range (m + 1 + 1), (1 + (((0 + 1 : ℕ) : R) - 2 + (h : R)) * c) =
          (∏ h ∈ range m, (1 + (h : R) * c)) * (1 + (m : R) * c) * (1 - c) := by
        rw [prod_range_succ', e2]; push_cast; ring
      have e4 : ∏ h ∈ range (m + 1), (1 + (((0 + 1 : ℕ) : R) - 2 + (h : R)) * c) =
          (∏ h ∈ range m, (1 + (h : R) * c)) * (1 - c) := by
        rw [prod_range_succ', e1]; push_cast; ring
      rw [e3, e4]; simp; ring
    · obtain rfl : j = 1 := by omega
      simp [coef]
  · rw [ite_eq_right (by omega), coef_pos c j s g h0 hg, Icc_succ c g h0]
    rcases Nat.lt_or_ge g j with h | h
    · obtain ⟨m, rfl⟩ : ∃ m, j = g + 1 + m := ⟨j - (g + 1), by omega⟩
      rw [coef_pos c _ _ _ (Nat.succ_pos g) (by omega), Icc_succ c g h0,
        show g + 1 + m + 1 - (g + 1) = m + 1 by omega, show g + 1 + m - (g + 1) = m by omega,
        show g + 1 + m - g = m + 1 by omega, prod_range_succ]
      have e : ∏ h ∈ range (m + 1), (1 + ((s : R) - 2 + h) * c) =
          (∏ h ∈ range m, (1 + (((s + 1 : ℕ) : R) - 2 + h) * c)) * (1 + ((s : R) - 2) * c) := by
        rw [prod_range_succ']
        have : ∏ h ∈ range m, (1 + ((s : R) - 2 + ((h + 1 : ℕ) : R)) * c) =
            ∏ h ∈ range m, (1 + (((s + 1 : ℕ) : R) - 2 + h) * c) :=
          prod_congr rfl fun h _ => by push_cast; ring
        rw [this]; push_cast; ring
      rw [e]; push_cast; ring
    · obtain rfl : g = j := le_antisymm hg h
      simp; ring

end Scalar

/-! ### Part A. Dunkl operators of type A over a domain -/

section Dunkl

variable {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}

/-- The polynomial ring `K[z_1..z_n]`. -/
abbrev Po (K : Type*) [CommRing K] (n : ℕ) := MvPolynomial (Fin n) K

/-- The exchange `s_ij` of two variables. -/
noncomputable def sw (i j : Fin n) : Po K n →ₐ[K] Po K n := rename (Equiv.swap i j)

theorem sw_X (i j m : Fin n) : sw i j (X m : Po K n) = X (Equiv.swap i j m) := rename_X _ _

theorem sw_comm (i j : Fin n) : (sw i j : Po K n →ₐ[K] Po K n) = sw j i := by
  rw [sw, sw, Equiv.swap_comm]

theorem sw_sw (i j : Fin n) (f : Po K n) : sw i j (sw i j f) = f := by
  rw [sw, rename_rename]
  have : (Equiv.swap i j : Fin n → Fin n) ∘ Equiv.swap i j = id := by ext x; simp
  rw [this]; simp

theorem X_sub_ne {i j : Fin n} (h : i ≠ j) : (X i - X j : Po K n) ≠ 0 :=
  sub_ne_zero.2 fun e => h (X_injective e)

theorem sub_dvd (i j : Fin n) (f : Po K n) : (X i - X j : Po K n) ∣ f - sw i j f := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  have hij : Ideal.Quotient.mk (Ideal.span {(X i - X j : Po K n)}) (X i) =
      Ideal.Quotient.mk (Ideal.span {(X i - X j : Po K n)}) (X j) :=
    Ideal.Quotient.eq.2 (Ideal.mem_span_singleton_self _)
  have : (Ideal.Quotient.mkₐ K (Ideal.span {(X i - X j : Po K n)})) =
      (Ideal.Quotient.mkₐ K (Ideal.span {(X i - X j : Po K n)})).comp (sw i j) := by
    refine MvPolynomial.algHom_ext fun m => ?_
    rw [AlgHom.comp_apply, sw_X, Ideal.Quotient.mkₐ_eq_mk]
    rcases eq_or_ne m i with rfl | hi
    · rw [Equiv.swap_apply_left]; exact hij
    · rcases eq_or_ne m j with rfl | hj
      · rw [Equiv.swap_apply_right]; exact hij.symm
      · rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  exact DFunLike.congr_fun this f

/-- The divided difference `(f - s_ij f) / (z_i - z_j)`; zero for `i = j`. -/
noncomputable def dd (i j : Fin n) : Po K n →ₗ[K] Po K n :=
  if h : i = j then 0 else
  { toFun := fun f => (sub_dvd i j f).choose
    map_add' := fun f g => mul_left_cancel₀ (X_sub_ne h) (by
      rw [mul_add, ← (sub_dvd i j _).choose_spec, ← (sub_dvd i j _).choose_spec,
        ← (sub_dvd i j _).choose_spec, map_add]; ring)
    map_smul' := fun a f => mul_left_cancel₀ (X_sub_ne h) (by
      rw [RingHom.id_apply, mul_smul_comm, ← (sub_dvd i j _).choose_spec, ← (sub_dvd i j _).choose_spec,
        map_smul, smul_sub]) }

theorem mul_dd {i j : Fin n} (h : i ≠ j) (f : Po K n) : (X i - X j) * dd i j f = f - sw i j f := by
  rw [dd, dite_eq_right h]; exact (sub_dvd i j f).choose_spec.symm

theorem eq_dd {i j : Fin n} (h : i ≠ j) {f g : Po K n} (e : (X i - X j) * g = f - sw i j f) : dd i j f = g :=
  mul_left_cancel₀ (X_sub_ne h) (by rw [mul_dd h, e])

/-- The Dunkl operator `D_i = d/dz_i - c sum_(j != i) (1 - s_ij)/(z_i - z_j)`. -/
noncomputable def D (c : K) (i : Fin n) : Po K n →ₗ[K] Po K n :=
  (pderiv i : Derivation K (Po K n) (Po K n)).toLinearMap - c • ∑ j ∈ univ.erase i, dd i j

theorem D_apply (c : K) (i : Fin n) (f : Po K n) :
    D c i f = pderiv i f - c • ∑ j ∈ univ.erase i, dd i j f := by
  simp [D, LinearMap.sum_apply]

theorem dd_anti (i j : Fin n) (f : Po K n) : dd j i f = -dd i j f := by
  rcases eq_or_ne i j with rfl | h
  · simp [dd]
  · refine eq_dd h.symm ?_
    rw [sw_comm j i]; linear_combination mul_dd h f

theorem dd_dd (i j : Fin n) (f : Po K n) : dd i j (dd i j f) = 0 := by
  rcases eq_or_ne i j with rfl | h
  · simp [dd]
  · refine eq_dd h ?_
    have h1 := congrArg (sw i j) (mul_dd h f)
    rw [map_mul, map_sub, map_sub, sw_X, sw_X, sw_sw, Equiv.swap_apply_left, Equiv.swap_apply_right] at h1
    have h2 := mul_dd h f
    refine mul_left_cancel₀ (X_sub_ne h) ?_
    linear_combination -h1 - h2

theorem rename_sw (e : Equiv.Perm (Fin n)) (i j : Fin n) (f : Po K n) :
    rename e (sw i j f) = sw (e i) (e j) (rename e f) := by
  rw [sw, sw, rename_rename, rename_rename]
  congr 1; ext x; simp [Equiv.swap_apply_def, apply_ite e, e.injective.eq_iff]

theorem rename_dd (e : Equiv.Perm (Fin n)) (i j : Fin n) (f : Po K n) :
    rename e (dd i j f) = dd (e i) (e j) (rename e f) := by
  rcases eq_or_ne i j with rfl | h
  · simp [dd]
  · refine (eq_dd (e.injective.ne h) ?_).symm
    have := congrArg (rename e) (mul_dd h f)
    rwa [map_mul, map_sub, map_sub, rename_X, rename_X, rename_sw] at this

theorem rename_D (c : K) (e : Equiv.Perm (Fin n)) (i : Fin n) (f : Po K n) :
    rename e (D c i f) = D c (e i) (rename e f) := by
  rw [D_apply, D_apply, map_sub, pderiv_rename e.injective, map_smul, map_sum]
  congr 2
  exact Finset.sum_equiv e (fun j => by simp [e.injective.eq_iff]) fun j _ => rename_dd e i j f

theorem sw_D (c : K) (a b i : Fin n) (f : Po K n) :
    sw a b (D c i f) = D c (Equiv.swap a b i) (sw a b f) := rename_D c _ i f

/-! Commutativity. The proof follows PaperLib, Combinatorics/SymmetricFunction/Jack/Dunkl.lean
(google-deepmind/formal-papers, Apache 2.0), rewritten for the divided difference above. -/

theorem mul_pderiv_dd {i j : Fin n} (hij : i ≠ j) (f : Po K n) :
    (X i - X j) * pderiv i (dd i j f) = pderiv i f - sw i j (pderiv j f) - dd i j f := by
  have hs : pderiv i (sw i j f) = sw i j (pderiv j f) := by
    simpa [sw, Equiv.swap_apply_right] using pderiv_rename (Equiv.injective (Equiv.swap i j)) j f
  have hmul := congrArg (pderiv i) (mul_dd hij f)
  rw [pderiv_mul, map_sub, pderiv_X_self, pderiv_X_of_ne hij.symm, map_sub, hs] at hmul
  linear_combination hmul

theorem pderiv_dd_pair {i j : Fin n} (hij : i ≠ j) (f : Po K n) :
    pderiv i (dd j i f) + dd i j (pderiv j f) = pderiv j (dd i j f) + dd j i (pderiv i f) := by
  apply mul_left_cancel₀ (X_sub_ne (K := K) hij)
  have h1 := mul_pderiv_dd hij f
  have h2 := mul_pderiv_dd hij.symm f
  rw [dd_anti i j, map_neg, sw_comm j i] at h2
  rw [dd_anti i j f, dd_anti i j (pderiv i f), map_neg]
  have h3 := mul_dd hij (pderiv j f)
  have h4 := mul_dd hij (pderiv i f)
  linear_combination -h1 - h2 + h3 + h4

theorem pderiv_dd_of_ne {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (f : Po K n) :
    pderiv i (dd j k f) = dd j k (pderiv i f) := by
  rcases eq_or_ne j k with rfl | h
  · simp [dd]
  · refine (eq_dd h ?_).symm
    have hs : pderiv i (sw j k f) = sw j k (pderiv i f) := by
      simpa [sw, Equiv.swap_apply_of_ne_of_ne hij hik] using
        pderiv_rename (Equiv.injective (Equiv.swap j k)) i f
    have hmul := congrArg (pderiv i) (mul_dd h f)
    rw [pderiv_mul, map_sub, pderiv_X_of_ne hij.symm, pderiv_X_of_ne hik.symm, map_sub, hs] at hmul
    linear_combination hmul

theorem sw_three {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : Po K n) :
    sw a b (sw b c f) = sw b c (sw c a f) := by
  rw [sw, sw, sw, rename_rename, rename_rename]
  refine congrArg (rename · f) (funext fun x => ?_)
  simp only [Function.comp_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

theorem dd_triple {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (f : Po K n) :
    dd i j (dd j k f) + dd j k (dd k i f) + dd k i (dd i j f) = 0 := by
  have hstep : ∀ (a b c : Fin n), a ≠ b → a ≠ c → b ≠ c →
      (X a - X b) * (X b - X c) * (X c - X a) * dd a b (dd b c f) =
        (X c - X a) * (f - sw b c f) + (X b - X c) * (sw a b f - sw a b (sw b c f)) := by
    intro a b c hab hac hbc
    have h1 := congrArg (sw a b) (mul_dd hbc f)
    rw [map_mul, map_sub, map_sub, sw_X, sw_X, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm] at h1
    linear_combination (X b - X c) * (X c - X a) * mul_dd hab (dd b c f) + (X c - X a) * mul_dd hbc f
      + (X b - X c) * h1
  have c1 := sw_three hij hik hjk f
  have c2 := sw_three hjk hij.symm hik.symm f
  have h1 := hstep i j k hij hik hjk
  have h2 := hstep j k i hjk hij.symm hik.symm
  have h3 := hstep k i j hik.symm hjk.symm hij
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (X_sub_ne hij) (X_sub_ne hjk)) (X_sub_ne hik.symm)) ?_
  rw [← c2, ← c1] at *
  rw [c1, c2] at h1 h2
  linear_combination h1 + h2 + h3

theorem dd_triple_comm {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (f : Po K n) :
    dd i j (dd j k f) + dd i k (dd j i f) + dd i k (dd j k f) =
      dd j i (dd i k f) + dd j k (dd i j f) + dd j k (dd i k f) := by
  have h1 := dd_triple hij hik hjk f
  have h2 := dd_triple hij.symm hjk hik f
  rw [dd_anti i k f, map_neg, dd_anti i k (dd i j f)] at h1
  rw [dd_anti j k f, map_neg, dd_anti j k (dd j i f)] at h2
  rw [dd_anti i j f, map_neg] at h2 ⊢
  linear_combination h1 - h2

theorem dd_comm_disj {i j k l : Fin n} (hij : i ≠ j) (hil : i ≠ l) (hkj : k ≠ j) (hkl : k ≠ l) (f : Po K n) :
    dd i k (dd j l f) = dd j l (dd i k f) := by
  rcases eq_or_ne i k with rfl | hik
  · simp [dd]
  rcases eq_or_ne j l with rfl | hjl
  · simp [dd]
  refine mul_left_cancel₀ (mul_ne_zero (X_sub_ne hik) (X_sub_ne hjl)) ?_
  have a1 := congrArg (sw i k) (mul_dd hjl f)
  have a2 := congrArg (sw j l) (mul_dd hik f)
  rw [map_mul, map_sub, map_sub, sw_X, sw_X, Equiv.swap_apply_of_ne_of_ne hij.symm hkj.symm,
    Equiv.swap_apply_of_ne_of_ne hil.symm hkl.symm] at a1
  rw [map_mul, map_sub, map_sub, sw_X, sw_X, Equiv.swap_apply_of_ne_of_ne hij hil,
    Equiv.swap_apply_of_ne_of_ne hkj hkl] at a2
  have a3 : sw i k (sw j l f) = sw j l (sw i k f) := by
    rw [sw, sw, rename_rename, rename_rename]
    refine congrArg (rename · f) (funext fun x => ?_)
    simp only [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all
  linear_combination (X j - X l) * mul_dd hik (dd j l f) - (X i - X k) * mul_dd hjl (dd i k f)
    + mul_dd hjl f - mul_dd hik f - a1 + a2 + a3

theorem quad {i j : Fin n} (hij : i ≠ j) (f : Po K n) :
    ∑ k ∈ univ.erase i, ∑ l ∈ univ.erase j, dd i k (dd j l f) =
      ∑ k ∈ univ.erase i, ∑ l ∈ univ.erase j, dd j l (dd i k f) := by
  set S : Finset (Fin n) := (univ.erase i).erase j with hS
  have hi : i ∈ univ.erase j := mem_erase.2 ⟨hij, mem_univ i⟩
  have hj : j ∈ univ.erase i := mem_erase.2 ⟨hij.symm, mem_univ j⟩
  have her : (univ.erase j).erase i = S := by rw [hS, erase_right_comm]
  have key : ∀ g : Fin n → Fin n → Po K n, ∑ k ∈ univ.erase i, ∑ l ∈ univ.erase j, g k l =
      g j i + ∑ k ∈ S, (g j k + g k i + g k k) + ∑ k ∈ S, ∑ l ∈ S.erase k, g k l := by
    intro g
    rw [← add_sum_erase _ _ hj, ← hS, ← add_sum_erase _ _ hi, her]
    have : ∑ k ∈ S, ∑ l ∈ univ.erase j, g k l = ∑ k ∈ S, (g k i + (g k k + ∑ l ∈ S.erase k, g k l)) :=
      sum_congr rfl fun k hk => by rw [← add_sum_erase _ _ hi, her, ← add_sum_erase _ _ hk]
    rw [this]; simp only [sum_add_distrib]; ring
  rw [key, key]
  have h0 : dd i j (dd j i f) = dd j i (dd i j f) := by
    rw [dd_anti i j f, map_neg, dd_dd, dd_anti i j, dd_dd]
  have h1 : ∑ k ∈ S, (dd i j (dd j k f) + dd i k (dd j i f) + dd i k (dd j k f)) =
      ∑ k ∈ S, (dd j k (dd i j f) + dd j i (dd i k f) + dd j k (dd i k f)) := sum_congr rfl fun k hk => by
    have hk1 := (mem_erase.1 hk).1
    have hk2 := (mem_erase.1 (mem_erase.1 hk).2).1
    rw [dd_triple_comm hij hk2.symm hk1.symm f]; ring
  have h2 : ∑ k ∈ S, ∑ l ∈ S.erase k, dd i k (dd j l f) = ∑ k ∈ S, ∑ l ∈ S.erase k, dd j l (dd i k f) :=
    sum_congr rfl fun k hk => sum_congr rfl fun l hl => by
      have hk1 := (mem_erase.1 hk).1
      have hl1 := (mem_erase.1 hl).1
      have hl2 := (mem_erase.1 (mem_erase.1 (mem_erase.1 hl).2).2).1
      exact dd_comm_disj hij hl2.symm hk1 hl1.symm f
  rw [h0, h1, h2]

/-- The Dunkl operators commute. -/
theorem D_comm (c : K) (i j : Fin n) (f : Po K n) : D c i (D c j f) = D c j (D c i f) := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  set S : Finset (Fin n) := (univ.erase i).erase j with hS
  have hi : i ∈ univ.erase j := mem_erase.2 ⟨hij, mem_univ i⟩
  have hj : j ∈ univ.erase i := mem_erase.2 ⟨hij.symm, mem_univ j⟩
  have her : (univ.erase j).erase i = S := by rw [hS, erase_right_comm]
  have hlin : ∑ k ∈ univ.erase j, pderiv i (dd j k f) + ∑ k ∈ univ.erase i, dd i k (pderiv j f) =
      ∑ k ∈ univ.erase i, pderiv j (dd i k f) + ∑ k ∈ univ.erase j, dd j k (pderiv i f) := by
    rw [← add_sum_erase _ _ hi, ← add_sum_erase _ _ hj, ← add_sum_erase _ _ hj, ← add_sum_erase _ _ hi, her, ← hS]
    have r1 : ∑ k ∈ S, pderiv i (dd j k f) = ∑ k ∈ S, dd j k (pderiv i f) := sum_congr rfl fun k hk =>
      pderiv_dd_of_ne hij (mem_erase.1 (mem_erase.1 hk).2).1.symm f
    have r2 : ∑ k ∈ S, pderiv j (dd i k f) = ∑ k ∈ S, dd i k (pderiv j f) := sum_congr rfl fun k hk =>
      pderiv_dd_of_ne hij.symm (mem_erase.1 hk).1.symm f
    rw [r1, r2]; linear_combination pderiv_dd_pair hij f
  have hq := quad hij f
  have e : ∀ a b : Fin n, D c a (D c b f) = pderiv a (pderiv b f)
      - c • (∑ k ∈ univ.erase b, pderiv a (dd b k f) + ∑ k ∈ univ.erase a, dd a k (pderiv b f))
      + (c * c) • ∑ k ∈ univ.erase a, ∑ l ∈ univ.erase b, dd a k (dd b l f) := by
    intro a b
    simp only [D_apply, map_sub, map_smul, map_sum, sum_sub_distrib, ← smul_sum]
    simp only [smul_add, smul_sub, smul_smul]
    rw [sum_comm (s := univ.erase b) (t := univ.erase a)]; ring
  rw [e, e, hlin, hq, sum_comm (s := univ.erase i) (t := univ.erase j), pderiv_comm i j f]

/-! The product rule and the products of the linear forms `z_i + w`. -/

theorem dd_mul (i j : Fin n) (f g : Po K n) : dd i j (f * g) = f * dd i j g + dd i j f * sw i j g := by
  rcases eq_or_ne i j with rfl | h
  · simp [dd]
  · refine eq_dd h ?_
    rw [map_mul]; linear_combination f * mul_dd h g + sw i j g * mul_dd h f

theorem D_mul (c : K) (p : Fin n) (f g : Po K n) :
    D c p (f * g) = f * D c p g + pderiv p f * g - c • ∑ j ∈ univ.erase p, dd p j f * sw p j g := by
  rw [D_apply, D_apply, pderiv_mul]
  simp only [dd_mul, sum_add_distrib, ← mul_sum, smul_add, mul_sub, mul_smul_comm]; ring

/-- The product of the forms `z_i + w` over the labels outside `J`. -/
noncomputable def zc (w : K) (J : Finset (Fin n)) : Po K n := ∏ i ∈ Jᶜ, (X i + C w)

theorem zc_erase (w : K) {J : Finset (Fin n)} {p : Fin n} (h : p ∉ J) :
    zc w J = (X p + C w) * zc w (insert p J) := by
  rw [zc, zc, compl_insert, mul_prod_erase _ (fun i => (X i + C w : Po K n)) (mem_compl.2 h)]

theorem prod_pderiv (w : K) (p : Fin n) (S : Finset (Fin n)) (h : p ∉ S) :
    pderiv p (∏ i ∈ S, (X i + C w : Po K n)) = 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [prod_insert ha, pderiv_mul, ih fun q => h (mem_insert_of_mem q), map_add, pderiv_C,
      pderiv_X_of_ne fun e : a = p => h (e ▸ mem_insert_self a S)]
    simp

theorem zc_pderiv_mem (w : K) {J : Finset (Fin n)} {p : Fin n} (h : p ∈ J) : pderiv p (zc w J) = 0 :=
  prod_pderiv w p _ (by simpa using h)

theorem zc_pderiv (w : K) {J : Finset (Fin n)} {p : Fin n} (h : p ∉ J) :
    pderiv p (zc w J) = zc w (insert p J) := by
  rw [zc_erase w h, pderiv_mul, zc_pderiv_mem w (mem_insert_self _ _), map_add, pderiv_C, pderiv_X_self]
  simp

/-- `s_ij` permutes the products. -/
theorem sw_zc (w : K) (i j : Fin n) (J : Finset (Fin n)) (h : i ∈ J ↔ j ∈ J) : sw i j (zc w J) = zc w J := by
  rw [zc, map_prod]
  refine Finset.prod_equiv (Equiv.swap i j) (fun a => ?_) fun a _ => by simp [sw]
  rcases eq_or_ne a i with rfl | hi
  · simp [h]
  · rcases eq_or_ne a j with rfl | hj
    · simp [h]
    · rw [Equiv.swap_apply_of_ne_of_ne hi hj]

theorem dd_zc_same (w : K) {i j : Fin n} (hij : i ≠ j) (J : Finset (Fin n)) (h : i ∈ J ↔ j ∈ J) :
    dd i j (zc w J) = 0 := eq_dd hij (by rw [sw_zc w i j J h]; ring)

theorem dd_zc_right (w : K) {p j : Fin n} (J : Finset (Fin n)) (hp : p ∉ J) (hj : j ∈ J) :
    dd p j (zc w J) = zc w (insert p J) := by
  have hpj : p ≠ j := fun e => hp (e ▸ hj)
  refine eq_dd hpj ?_
  have h1 : sw p j (zc w (insert p J)) = zc w (insert p J) := sw_zc w p j _ (by simp [hj])
  rw [zc_erase w hp, map_mul, h1, map_add, sw_X, Equiv.swap_apply_left]
  simp [sw]; ring

theorem dd_zc_left (w : K) {p j : Fin n} (J : Finset (Fin n)) (hp : p ∈ J) (hj : j ∉ J) :
    dd p j (zc w J) = -zc w (insert j J) := by rw [dd_anti j p, dd_zc_right w J hj hp]

theorem D_zc_notMem (c w : K) {p : Fin n} {J : Finset (Fin n)} (hp : p ∉ J) (g : Po K n) :
    D c p (zc w J * g) = zc w J * D c p g + zc w (insert p J) * g
      - c • ∑ j ∈ J, zc w (insert p J) * sw p j g := by
  rw [D_mul, zc_pderiv w hp]
  congr 2
  refine (sum_subset_zero_on_sdiff (fun j hj => mem_erase.2 ⟨fun e => hp (by rw [← e]; exact hj), mem_univ _⟩)
    (fun j hj => ?_) fun j hj => by rw [dd_zc_right w J hp hj]).symm
  obtain ⟨h1, h2⟩ := mem_sdiff.1 hj
  rw [dd_zc_same w (mem_erase.1 h1).1.symm J (by simp [hp, h2]), zero_mul]

theorem D_zc_mem (c w : K) {p : Fin n} {J : Finset (Fin n)} (hp : p ∈ J) (g : Po K n) :
    D c p (zc w J * g) = zc w J * D c p g + c • ∑ j ∈ Jᶜ, zc w (insert j J) * sw p j g := by
  rw [D_mul, zc_pderiv_mem w hp, zero_mul, add_zero, sub_eq_add_neg, ← smul_neg, ← sum_neg_distrib]
  congr 2
  refine (sum_subset_zero_on_sdiff (fun j hj => mem_erase.2 ⟨fun e => mem_compl.1 hj (by rw [e]; exact hp), mem_univ _⟩)
    (fun j hj => ?_) fun j hj => by rw [dd_zc_left w J hp (mem_compl.1 hj)]; ring).symm
  obtain ⟨h1, h2⟩ := mem_sdiff.1 hj
  rw [dd_zc_same w (mem_erase.1 h1).1.symm J (by simpa [hp] using h2)]; ring

/-! The Vandermonde polynomial. -/

/-- The Vandermonde polynomial `prod_(i<j) (z_j - z_i)`. -/
noncomputable def V (K : Type*) [CommRing K] (n : ℕ) : Po K n :=
  (Matrix.vandermonde fun i : Fin n => (X i : Po K n)).det

theorem V_eq : V K n = ∏ i : Fin n, ∏ j ∈ Ioi i, ((X j : Po K n) - X i) := Matrix.det_vandermonde _

theorem sw_V {i j : Fin n} (h : i ≠ j) : sw i j (V K n) = -V K n := by
  have h1 : sw i j (V K n) =
      ((Matrix.vandermonde fun i : Fin n => (X i : Po K n)).submatrix (Equiv.swap i j) id).det := by
    rw [V, AlgHom.map_det]
    congr 1
    ext a b
    simp [Matrix.vandermonde_apply, sw]
  rw [h1, Matrix.det_permute, Equiv.Perm.sign_swap h]
  simp [V]

/-! The commutative symbols: a polynomial `Q` acts as `Q(D_1..D_n)`. -/

/-- The algebra map `X_i ↦ D_i` to the endomorphisms. -/
noncomputable def act (c : K) : Po K n →ₐ[K] Module.End K (Po K n) :=
  letI : CommSemiring (Algebra.adjoin K (Set.range (D (n := n) c))) :=
    { (Algebra.adjoin K (Set.range (D (n := n) c))).toSemiring with
      mul_comm := (Algebra.isMulCommutative_adjoin K (by
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact LinearMap.ext fun f => D_comm c i j f)).is_comm.comm }
  (Algebra.adjoin K (Set.range (D (n := n) c))).val.comp
    (aeval (fun i => (⟨D c i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin K (Set.range (D (n := n) c)))) :
      Po K n →ₐ[K] Algebra.adjoin K (Set.range (D (n := n) c)))

theorem act_X (c : K) (i : Fin n) : act c (X i) = D c i := by simp [act]

theorem sw_act (c : K) (a b : Fin n) (Q f : Po K n) : sw a b (act c Q f) = act c (sw a b Q) (sw a b f) := by
  induction Q using MvPolynomial.induction_on generalizing f with
  | C r => simp [sw, MvPolynomial.algHom_C, Module.algebraMap_end_apply]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X Q i hQ =>
    rw [map_mul, Module.End.mul_apply, hQ, act_X, sw_D, map_mul, map_mul, Module.End.mul_apply, sw_X, act_X]

/-- `ev Q = Q(D) V`. -/
noncomputable def ev (c : K) : Po K n →ₗ[K] Po K n := (LinearMap.applyₗ (V K n)).comp (act c).toLinearMap

theorem ev_apply (c : K) (Q : Po K n) : ev c Q = act c Q (V K n) := rfl

theorem ev_X_mul (c : K) (i : Fin n) (Q : Po K n) : ev c (X i * Q) = D c i (ev c Q) := by
  rw [ev_apply, map_mul, Module.End.mul_apply, act_X, ev_apply]

theorem sw_ev (c : K) {a b : Fin n} (h : a ≠ b) (Q : Po K n) : sw a b (ev c Q) = -ev c (sw a b Q) := by
  rw [ev_apply, sw_act, sw_V h, map_neg, ev_apply]

/-! ### Part B. Symbols with the counting variable `u`, and the identity between their coefficients -/

/-- Power series in `u` over the polynomial ring. A symbol `X_i u` stands for `u D_i`. -/
abbrev Ps (K : Type*) [CommRing K] (n : ℕ) := PowerSeries (Po K n)

/-- Scalars. -/
noncomputable def ka : K →+* Ps K n := (PowerSeries.C).comp MvPolynomial.C

/-- The symbol `u X_p`. -/
noncomputable def xv (K : Type*) [CommRing K] {n : ℕ} (p : Fin n) : Ps K n := PowerSeries.X * PowerSeries.C (X p)

/-- The derivation `u d/du`. -/
noncomputable def th : Derivation (Po K n) (Ps K n) (Ps K n) := (PowerSeries.X : Ps K n) • (PowerSeries.derivative : Derivation (Po K n) (Ps K n) (Ps K n))

theorem coeff_th (m : ℕ) (F : Ps K n) : PowerSeries.coeff m (th F) = (m : Po K n) * PowerSeries.coeff m F := by
  have : th F = PowerSeries.X * PowerSeries.derivative F := rfl
  rw [this]
  cases m with
  | zero => simp
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring

/-- The series `M_J = sum_b C(|J|, |b|, #supp b) (uX)^b` over the exponents `b` on `J`; zero for empty `J`. -/
noncomputable def M (c : K) (J : Finset (Fin n)) : Ps K n :=
  PowerSeries.mk fun m => if J = ∅ then 0 else
    ∑ b ∈ finsuppAntidiag J m, monomial b (coef c #J m #b.support)

/-- The coefficient at `u^m` and `X^b`. -/
noncomputable def cf (m : ℕ) (b : Fin n →₀ ℕ) (F : Ps K n) : K := (PowerSeries.coeff m F).coeff b

theorem cf_add (m : ℕ) (b : Fin n →₀ ℕ) (F G : Ps K n) : cf m b (F + G) = cf m b F + cf m b G := by simp [cf]
theorem cf_sub (m : ℕ) (b : Fin n →₀ ℕ) (F G : Ps K n) : cf m b (F - G) = cf m b F - cf m b G := by simp [cf]
theorem cf_sum (m : ℕ) (b : Fin n →₀ ℕ) {ι : Type*} (S : Finset ι) (F : ι → Ps K n) :
    cf m b (∑ i ∈ S, F i) = ∑ i ∈ S, cf m b (F i) := by simp [cf, MvPolynomial.coeff_sum]
theorem cf_ka (m : ℕ) (b : Fin n →₀ ℕ) (a : K) (F : Ps K n) : cf m b (ka a * F) = a * cf m b F := by
  simp [cf, ka, PowerSeries.coeff_C_mul, MvPolynomial.coeff_C_mul]
theorem cf_th (m : ℕ) (b : Fin n →₀ ℕ) (F : Ps K n) : cf m b (th F) = m * cf m b F := by
  rw [cf, coeff_th, ← map_natCast (MvPolynomial.C : K →+* Po K n), MvPolynomial.coeff_C_mul]; rfl
theorem cf_const (m : ℕ) (b : Fin n →₀ ℕ) (a : K) :
    cf m b (ka a : Ps K n) = if m = 0 ∧ b = 0 then a else 0 := by
  rcases eq_or_ne m 0 with rfl | h
  · by_cases hb : b = 0
    · simp [cf, ka, hb]
    · simp [cf, ka, hb, MvPolynomial.coeff_C, Ne.symm hb]
  · simp [cf, ka, h, PowerSeries.coeff_C]

theorem cf_xv (m : ℕ) (b : Fin n →₀ ℕ) (p : Fin n) (F : Ps K n) :
    cf m b (xv K p * F) = if m ≠ 0 ∧ b p ≠ 0 then cf (m - 1) (b - Finsupp.single p 1) F else 0 := by
  cases m with
  | zero => simp [cf, xv, mul_assoc]
  | succ m =>
    rw [cf, xv, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, MvPolynomial.coeff_X_mul']
    simp [cf]

theorem cf_M (c : K) (J : Finset (Fin n)) (m : ℕ) (b : Fin n →₀ ℕ) :
    cf m b (M c J) = if J ≠ ∅ ∧ b.support ⊆ J ∧ ∑ i, b i = m then coef c #J m #b.support else 0 := by
  rw [cf, M, PowerSeries.coeff_mk]
  by_cases hJ : J = ∅
  · simp [hJ]
  rw [ite_eq_right hJ, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [sum_ite_eq' (finsuppAntidiag J m) b]
  congr 1
  rw [mem_finsuppAntidiag]
  apply propext
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨hJ, h2, ?_⟩
    rw [← h1]; exact (sum_subset (subset_univ J) fun x _ hx => by
      by_contra h; exact hx (h2 (Finsupp.mem_support_iff.2 h))).symm
  · rintro ⟨_, h2, h1⟩
    refine ⟨?_, h2⟩
    rw [← h1]; exact sum_subset (subset_univ J) fun x _ hx => by
      by_contra h; exact hx (h2 (Finsupp.mem_support_iff.2 h))

/-- The identity between the symbols. -/
theorem symbol (c : K) (J : Finset (Fin n)) (p : Fin n) (hp : p ∉ J) :
    M c (insert p J) - xv K p * M c (insert p J) + ka (c * #J) * M c J
        - ka c * ∑ l ∈ J, M c (insert p (J.erase l)) =
      M c J + ka c * th (M c J - xv K p * M c J) + ka (c * (#J - 2)) * (M c J - xv K p * M c J)
        - ka (if #J = 1 then c else 0) + ka (if J = ∅ then 1 else 0) := by
  refine PowerSeries.ext fun m => MvPolynomial.ext _ _ fun b => ?_
  change cf m b _ = cf m b _
  simp only [cf_add, cf_sub, cf_ka, cf_th, cf_const, cf_sum, cf_xv, cf_M]
  have hne : insert p J ≠ ∅ := insert_ne_empty _ _
  obtain ⟨d, hd⟩ : ∃ d : Fin n →₀ ℕ, d = b - Finsupp.single p 1 := ⟨_, rfl⟩
  rw [← hd]
  have hdp : d p = b p - 1 := by simp [hd]
  have hdx : ∀ x, x ≠ p → d x = b x := fun x hx => by simp [hd, Finsupp.single_eq_of_ne hx]
  have hbd : b p ≠ 0 → ∑ i, b i = ∑ i, d i + 1 := by
    intro h0
    have a0 : ∑ i ∈ univ.erase p, d i = ∑ i ∈ univ.erase p, b i := sum_congr rfl fun x hx => hdx x (mem_erase.1 hx).1
    have a1 : b p + ∑ i ∈ univ.erase p, b i = ∑ i, b i := add_sum_erase univ (fun i => b i) (mem_univ p)
    have a2 : d p + ∑ i ∈ univ.erase p, d i = ∑ i, d i := add_sum_erase univ (fun i => d i) (mem_univ p)
    omega
  have hds : b.support ⊆ insert p d.support := fun x hx => by
    rcases eq_or_ne x p with rfl | h
    · exact mem_insert_self _ _
    · refine mem_insert_of_mem (Finsupp.mem_support_iff.2 ?_)
      rw [hdx x h]; exact Finsupp.mem_support_iff.1 hx
  by_cases hm : ∑ i, b i = m
  swap
  · have e1 : ¬ (m = 0 ∧ b = 0) := by rintro ⟨rfl, rfl⟩; simp at hm
    have e3 : ∀ (Y : Finset (Fin n)) (z : K), (if m ≠ 0 ∧ b p ≠ 0 then
        if Y ≠ ∅ ∧ d.support ⊆ Y ∧ ∑ i, d i = m - 1 then z else 0 else 0) = 0 := by
      intro Y z
      by_cases h : m ≠ 0 ∧ b p ≠ 0
      · rw [ite_eq_left h, ite_eq_right]
        rintro ⟨h1, h2, h3⟩; have := hbd h.2; omega
      · rw [ite_eq_right h]
    simp only [e3]
    simp [hm, e1]
  have hq : (m ≠ 0 ∧ b p ≠ 0) ↔ b p ≠ 0 := ⟨fun h => h.2, fun h => ⟨by have := hbd h; omega, h⟩⟩
  simp only [hq]
  have hdm : b p ≠ 0 → ∑ i, d i = m - 1 := fun h => by have := hbd h; omega
  by_cases hs : b.support ⊆ insert p J
  swap
  · have f1 : ¬ d.support ⊆ insert p J := fun h => hs (hds.trans (insert_subset (mem_insert_self _ _) h))
    have f2 : ∀ Y ⊆ insert p J, ¬ b.support ⊆ Y := fun Y hY h => hs (h.trans hY)
    have f3 : ¬ d.support ⊆ J := fun h => f1 (h.trans (subset_insert _ _))
    have f4 : b ≠ 0 := by rintro rfl; simp at hs
    have f5 : ∀ l ∈ J, (if insert p (J.erase l) ≠ ∅ ∧ b.support ⊆ insert p (J.erase l) ∧ ∑ i, b i = m then
        coef c #(insert p (J.erase l)) m #b.support else 0) = 0 := fun l _ =>
      ite_eq_right fun h => f2 _ (insert_subset_insert _ (erase_subset _ _)) h.2.1
    rw [sum_eq_zero f5]
    simp [f1, f2 J (subset_insert _ _), f3, f4, hs]
  have hG : b.support.erase p ⊆ J := fun x hx => by
    obtain ⟨h1, h2⟩ := mem_erase.1 hx
    exact (mem_insert.1 (hs h2)).resolve_left h1
  have hsum : ∑ l ∈ J, (if insert p (J.erase l) ≠ ∅ ∧ b.support ⊆ insert p (J.erase l) ∧ ∑ i, b i = m then
        coef c #(insert p (J.erase l)) m #b.support else 0) =
      ((#J : K) - #(b.support.erase p)) * coef c #J m #b.support := by
    have g1 : ∀ l ∈ J, (if insert p (J.erase l) ≠ ∅ ∧ b.support ⊆ insert p (J.erase l) ∧ ∑ i, b i = m then
        coef c #(insert p (J.erase l)) m #b.support else 0) =
        if l ∉ b.support.erase p then coef c #J m #b.support else 0 := by
      intro l hl
      have hlp : l ≠ p := fun e => hp (e ▸ hl)
      have hc : #(insert p (J.erase l)) = #J := by
        rw [card_insert_of_notMem (fun h => hp (mem_of_mem_erase h)), card_erase_add_one hl]
      rw [hc]
      refine if_congr ⟨fun h hx => ?_, fun h => ⟨insert_ne_empty _ _, fun x hx => ?_, hm⟩⟩ rfl rfl
      · have := h.2.1 (mem_of_mem_erase hx)
        simp [hlp] at this
      · rcases eq_or_ne x p with rfl | hxp
        · exact mem_insert_self _ _
        · refine mem_insert_of_mem (mem_erase.2 ⟨?_, hG (mem_erase.2 ⟨hxp, hx⟩)⟩)
          rintro rfl; exact h (mem_erase.2 ⟨hxp, hx⟩)
    rw [sum_congr rfl g1, ← sum_filter, sum_const, nsmul_eq_mul, filter_notMem_eq_sdiff,
      card_sdiff_of_subset hG, Nat.cast_sub (card_le_card hG)]
  rw [hsum]
  have hci : #(insert p J) = #J + 1 := card_insert_of_notMem hp
  have hgj : #(b.support.erase p) ≤ #J := card_le_card hG
  rcases Nat.lt_trichotomy (b p) 1 with h0 | h1 | h2
  · -- exponent zero at p
    have h0 : b p = 0 := by omega
    have hpb : p ∉ b.support := by simp [h0]
    have her : b.support.erase p = b.support := erase_eq_of_notMem hpb
    rw [her] at hG hgj ⊢
    by_cases hJ : J = ∅
    · subst hJ
      have hb : b = 0 := Finsupp.support_eq_empty.1 (subset_empty.1 hG)
      subst hb
      have : m = 0 := by simpa using hm.symm
      subst this
      simp [coef]
    have hj : 0 < #J := card_pos.2 (nonempty_iff_ne_empty.2 hJ)
    have hb0 : (m = 0 ∧ b = 0) ↔ #b.support = 0 := by
      rw [card_eq_zero, Finsupp.support_eq_empty]
      exact ⟨fun h => h.2, fun h => ⟨by rw [← hm, h]; simp, h⟩⟩
    have key := rec_zero c #J m #b.support hj hgj fun h => (hb0.2 h).1
    simp only [hs, hG, hm, hJ, hne, h0, hci, hb0, ne_eq, not_true_eq_false, not_false_eq_true, and_self, and_true,
      ite_true, ite_false, sub_zero]
    rw [key]
    by_cases a1 : #J = 1 <;> by_cases a2 : #b.support = 0 <;> simp [a1, a2] <;> ring
  · -- exponent one at p
    have hpb : p ∈ b.support := by simp [h1]
    have hdsup : d.support = b.support.erase p := by
      ext x; rcases eq_or_ne x p with rfl | hx
      · simp [hdp, h1]
      · simp [hdx x hx, hx]
    have hbc : #b.support = #(b.support.erase p) + 1 := (card_erase_add_one hpb).symm
    have hnb : ¬ b.support ⊆ J := fun h => hp (h hpb)
    have hb0 : b ≠ 0 := by rintro rfl; simp at h1
    have hbp : b p ≠ 0 := by omega
    have hdm' := hdm hbp
    have hm1 : m = (m - 1) + 1 := by have := hbd hbp; omega
    rw [hdsup, hbc]
    set g := #(b.support.erase p) with hg
    have hds1 : b.support.erase p ⊆ insert p J := hG.trans (subset_insert _ _)
    by_cases hJ : J = ∅
    · subst hJ
      have : g = 0 := by simpa using hgj
      have hc1 : ∀ s g : ℕ, coef c 1 s g = 1 := fun _ _ => by simp [coef]
      simp only [hs, hm, hbp, hdm', hds1, hb0, hci, hne, hc1, this, card_empty, ne_eq, not_true_eq_false,
        not_false_eq_true, and_self, and_false, false_and, ite_true, ite_false, zero_add]
      simp
    have hj : 0 < #J := card_pos.2 (nonempty_iff_ne_empty.2 hJ)
    have hz : g = 0 → m - 1 = 0 := by
      intro h
      have : d = 0 := Finsupp.support_eq_empty.1 (by rw [hdsup]; exact card_eq_zero.1 h)
      rw [← hdm', this]; simp
    have key := rec_one c #J (m - 1) g hj hgj hz
    simp only [hs, hG, hm, hJ, hne, hbp, hci, hb0, hnb, hds1, hdm', ne_eq, not_true_eq_false, not_false_eq_true,
      and_self, and_true, and_false, false_and, ite_true, ite_false]
    rw [← hm1] at key
    have hmc : (m : K) = ((m - 1 : ℕ) : K) + 1 := by
      rw [← Nat.cast_add_one, ← hm1]
    rw [hmc]
    linear_combination key
  · -- exponent at least two at p
    have hpb : p ∈ b.support := by simp; omega
    have hdsup : d.support = b.support := by
      ext x; rcases eq_or_ne x p with rfl | hx
      · simp [hdp]; omega
      · simp [hdx x hx]
    have hbc : #b.support = #(b.support.erase p) + 1 := (card_erase_add_one hpb).symm
    have hnb : ¬ b.support ⊆ J := fun h => hp (h hpb)
    have hb0 : b ≠ 0 := by rintro rfl; simp at h2
    have hbp : b p ≠ 0 := by omega
    have hdm' := hdm hbp
    have hm2 : m = (m - 2) + 1 + 1 := by
      have := hbd hbp
      have h3 : d p ≤ ∑ i, d i := single_le_sum (f := fun i => d i) (fun _ _ => Nat.zero_le _) (mem_univ p)
      omega
    rw [hdsup, hbc]
    set g := #(b.support.erase p) with hg
    by_cases hJ : J = ∅
    · subst hJ
      have : g = 0 := by simpa using hgj
      have hc1 : ∀ s g : ℕ, coef c 1 s g = 1 := fun _ _ => by simp [coef]
      simp only [hs, hm, hbp, hdm', hb0, hci, hne, hc1, this, card_empty, ne_eq, not_true_eq_false,
        not_false_eq_true, and_self, and_false, false_and, ite_true, ite_false, zero_add]
      simp
    have hj : 0 < #J := card_pos.2 (nonempty_iff_ne_empty.2 hJ)
    have key := rec_large c #J 0 g (m - 1) hj hgj
    simp only [hs, hm, hJ, hne, hbp, hci, hb0, hnb, hdm', ne_eq, not_true_eq_false, not_false_eq_true,
      and_self, and_true, and_false, false_and, ite_true, ite_false]
    rw [zero_add, show m - 1 + 1 = m by omega] at key
    linear_combination key

/-! ### Part C. The operator recurrence -/

/-- A linear operator acts on the coefficients of a power series in `u`. -/
noncomputable def lift (φ : Po K n →ₗ[K] Po K n) : Ps K n →ₗ[K] Ps K n where
  toFun F := PowerSeries.mk fun m => φ (PowerSeries.coeff m F)
  map_add' F G := by ext1 m; simp
  map_smul' a F := by ext1 m; simp

theorem coeff_lift (φ : Po K n →ₗ[K] Po K n) (m : ℕ) (F : Ps K n) :
    PowerSeries.coeff m (lift φ F) = φ (PowerSeries.coeff m F) := by simp [lift]

theorem coeff_ka (a : K) (m : ℕ) (F : Ps K n) : PowerSeries.coeff m (ka a * F) = C a * PowerSeries.coeff m F := by
  simp [ka, PowerSeries.coeff_C_mul]

theorem lift_ka (φ : Po K n →ₗ[K] Po K n) (a : K) (F : Ps K n) : lift φ (ka a * F) = ka a * lift φ F := by
  ext1 m; rw [coeff_lift, coeff_ka, coeff_ka, coeff_lift, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul]

theorem lift_X_pow (φ : Po K n →ₗ[K] Po K n) (j : ℕ) (F : Ps K n) :
    lift φ (PowerSeries.X ^ j * F) = PowerSeries.X ^ j * lift φ F := by
  ext1 m
  rw [coeff_lift, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  split_ifs <;> simp [coeff_lift]

/-- The operator `D_p` on power series. -/
noncomputable abbrev Dh (c : K) (p : Fin n) : Ps K n →ₗ[K] Ps K n := lift (D c p)

/-- The value of a symbol on the Vandermonde. -/
noncomputable abbrev Eh (c : K) : Ps K n →ₗ[K] Ps K n := lift (ev c)

/-- The exchange on power series. -/
noncomputable def sh (i j : Fin n) : Ps K n →+* Ps K n := PowerSeries.map (sw i j : Po K n →ₐ[K] Po K n).toRingHom

theorem coeff_sh (i j : Fin n) (m : ℕ) (F : Ps K n) :
    PowerSeries.coeff m (sh i j F) = sw i j (PowerSeries.coeff m F) := by simp [sh]

/-- The product of `z_i + w` outside `J`, as a constant series. -/
noncomputable def Cz (w : K) (J : Finset (Fin n)) : Ps K n := PowerSeries.C (zc w J)

theorem Dh_notMem (c w : K) {p : Fin n} {J : Finset (Fin n)} (hp : p ∉ J) (G : Ps K n) :
    Dh c p (Cz w J * G) = Cz w J * Dh c p G + Cz w (insert p J) * G
      - ka c * (Cz w (insert p J) * ∑ j ∈ J, sh p j G) := by
  ext1 m
  simp only [coeff_lift, Cz, map_add, map_sub, coeff_ka, PowerSeries.coeff_C_mul, D_zc_notMem c w hp, map_sum, coeff_sh,
    smul_eq_C_mul, mul_sum]

theorem Dh_mem (c w : K) {p : Fin n} {J : Finset (Fin n)} (hp : p ∈ J) (G : Ps K n) :
    Dh c p (Cz w J * G) = Cz w J * Dh c p G + ka c * ∑ j ∈ Jᶜ, Cz w (insert j J) * sh p j G := by
  ext1 m
  simp only [coeff_lift, Cz, map_add, coeff_ka, PowerSeries.coeff_C_mul, D_zc_mem c w hp, map_sum, coeff_sh,
    smul_eq_C_mul]

theorem Eh_xv (c : K) (p : Fin n) (F : Ps K n) : Eh c (xv K p * F) = PowerSeries.X * Dh c p (Eh c F) := by
  ext1 m
  cases m with
  | zero => simp [coeff_lift, xv, mul_assoc]
  | succ m =>
    rw [coeff_lift, xv, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
      ev_X_mul, coeff_lift, coeff_lift]

theorem sh_Eh (c : K) {p l : Fin n} (h : p ≠ l) (F : Ps K n) : sh p l (Eh c F) = -Eh c (sh p l F) := by
  ext1 m; rw [coeff_sh, coeff_lift, sw_ev c h, map_neg, coeff_lift, coeff_sh]

theorem th_Eh (c : K) (F : Ps K n) : th (Eh c F) = Eh c (th F) := by
  ext1 m
  rw [coeff_th, coeff_lift, coeff_lift, coeff_th, ← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul]

theorem th_X_pow (w : K) (j : ℕ) (J : Finset (Fin n)) (G : Ps K n) :
    th (PowerSeries.X ^ j * Cz w J * G) = PowerSeries.X ^ j * Cz w J * (ka (j : K) * G + th G) := by
  ext1 m
  rw [coeff_th, mul_assoc, mul_assoc, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · rw [Cz, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, map_add, coeff_ka, coeff_th]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_sub_cancel_left, map_natCast]; push_cast; ring
  · simp

theorem cf_sh (m : ℕ) (b : Fin n →₀ ℕ) (i j : Fin n) (F : Ps K n) :
    cf m b (sh i j F) = cf m (Finsupp.equivMapDomain (Equiv.swap i j) b) F := by
  rw [cf, coeff_sh, cf, sw]
  have h := coeff_rename_mapDomain (R := K) (Equiv.swap i j) (Equiv.swap i j).injective (PowerSeries.coeff m F)
    (Finsupp.equivMapDomain (Equiv.swap i j) b)
  rw [← h]; congr 1
  ext x
  rw [← Finsupp.equivMapDomain_eq_mapDomain]; simp

theorem sh_M (c : K) {a b : Fin n} {J : Finset (Fin n)} (ha : a ∉ J) (hb : b ∈ J) :
    sh a b (M c J) = M c (insert a (J.erase b)) := by
  refine PowerSeries.ext fun m => MvPolynomial.ext _ _ fun e => ?_
  change cf m e _ = cf m e _
  have hab : a ≠ b := fun h => ha (h ▸ hb)
  have hc : #(insert a (J.erase b)) = #J := by
    rw [card_insert_of_notMem (fun h => ha (mem_of_mem_erase h)), card_erase_add_one hb]
  have hsupp : (Finsupp.equivMapDomain (Equiv.swap a b) e).support = e.support.map (Equiv.swap a b).toEmbedding := by
    ext x; simp [Finset.mem_map_equiv]
  rw [cf_sh, cf_M, cf_M, hc, hsupp, card_map]
  refine if_congr (and_congr (iff_of_true (ne_empty_of_mem hb) (insert_ne_empty _ _)) (and_congr ?_ ?_)) rfl rfl
  · constructor
    · intro h x hx
      have h1 := h (mem_map_of_mem (Equiv.swap a b).toEmbedding hx)
      simp only [Equiv.coe_toEmbedding] at h1
      rcases eq_or_ne x a with rfl | h2
      · exact mem_insert_self _ _
      rcases eq_or_ne x b with rfl | h3
      · rw [Equiv.swap_apply_right] at h1; exact absurd h1 ha
      · rw [Equiv.swap_apply_of_ne_of_ne h2 h3] at h1
        exact mem_insert_of_mem (mem_erase.2 ⟨h3, h1⟩)
    · intro h x hx
      obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
      simp only [Equiv.coe_toEmbedding]
      rcases mem_insert.1 (h hy) with rfl | h2
      · rwa [Equiv.swap_apply_left]
      · obtain ⟨h3, h4⟩ := mem_erase.1 h2
        rwa [Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem h4 ha) h3]
  · rw [show ∑ i, (Finsupp.equivMapDomain (Equiv.swap a b) e) i = ∑ i, e i from
      Fintype.sum_equiv (Equiv.swap a b) _ _ fun x => by simp]

/-- The symbol `E_B = prod_(p in B) (1 - u X_p)`. -/
noncomputable def EX (K : Type*) [CommRing K] {n : ℕ} (B : Finset (Fin n)) : Ps K n := ∏ i ∈ B, (1 - xv K i)

theorem EX_insert {p : Fin n} {B : Finset (Fin n)} (h : p ∉ B) : EX K (insert p B) = (1 - xv K p) * EX K B :=
  prod_insert h

theorem sh_xv (a b i : Fin n) : sh a b (xv K i) = xv K (Equiv.swap a b i) := by
  simp [sh, xv, sw_X]

theorem sh_EX_fix {a b : Fin n} {B : Finset (Fin n)} (ha : a ∉ B) (hb : b ∉ B) : sh a b (EX K B) = EX K B := by
  rw [EX, map_prod]
  refine prod_congr rfl fun i hi => ?_
  rw [map_sub, map_one, sh_xv, Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hi ha) (ne_of_mem_of_not_mem hi hb)]

theorem sh_EX_move {a b : Fin n} {B : Finset (Fin n)} (ha : a ∉ B) (hb : b ∈ B) :
    sh a b (EX K B) = EX K (insert a (B.erase b)) := by
  have h1 : EX K B = (1 - xv K b) * EX K (B.erase b) := by
    rw [← EX_insert (notMem_erase b B), insert_erase hb]
  rw [h1, EX_insert (fun h => ha (mem_of_mem_erase h)), map_mul, map_sub, map_one, sh_xv, Equiv.swap_apply_right,
    sh_EX_fix (fun h => ha (mem_of_mem_erase h)) (notMem_erase _ _)]

theorem th_xv (p : Fin n) : th (xv K p) = xv K p := by
  ext1 m; rw [coeff_th, xv]
  rcases m with _ | _ | m <;> simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C, PowerSeries.coeff_X]

theorem th_EX (B : Finset (Fin n)) : th (EX K B) = ka (#B : K) * EX K B - ∑ t ∈ B, EX K (B.erase t) := by
  induction B using Finset.induction_on with
  | empty => simp [EX]
  | insert a B ha ih =>
    have h1 : ∑ t ∈ B, EX K ((insert a B).erase t) = (1 - xv K a) * ∑ t ∈ B, EX K (B.erase t) := by
      rw [mul_sum]
      refine sum_congr rfl fun t ht => ?_
      rw [erase_insert_of_ne (ne_of_mem_of_not_mem ht ha).symm, EX_insert (fun h => ha (mem_of_mem_erase h))]
    rw [sum_insert ha, erase_insert ha, h1, EX_insert ha, Derivation.leibniz, ih, map_sub, Derivation.map_one_eq_zero,
      th_xv, card_insert_of_notMem ha]
    simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one, map_add, map_one]; ring

/-- `L_A = sum_(J in complement of A) u^|J| prod_(i not in J) (z_i + w) (M_J E_A)(uD) V`. -/
noncomputable def L (c w : K) (A : Finset (Fin n)) : Ps K n :=
  ∑ J ∈ Aᶜ.powerset, PowerSeries.X ^ #J * Cz w J * Eh c (M c J * EX K A)

/-- The same sum without the factor `z_p + w`. -/
noncomputable def L' (c w : K) (p : Fin n) (A : Finset (Fin n)) : Ps K n :=
  ∑ J ∈ Aᶜ.powerset, PowerSeries.X ^ #J * Cz w (insert p J) * Eh c (M c J * EX K A)

theorem L_eq (c w : K) {p : Fin n} {A : Finset (Fin n)} (hp : p ∈ A) :
    L c w A = PowerSeries.C (X p + C w) * L' c w p A := by
  rw [L, L', mul_sum]
  refine sum_congr rfl fun J hJ => ?_
  have : p ∉ J := fun h => mem_compl.1 (mem_powerset.1 hJ h) hp
  rw [Cz, zc_erase w this, map_mul, ← Cz]; ring

/-- Double counting of the pairs `(J, l)`, `l` in `T` outside `J`. -/
theorem double_count {R : Type*} [CommRing R] (T : Finset (Fin n)) (f : Finset (Fin n) → R) :
    ∑ J ∈ T.powerset, ∑ l ∈ T \ J, f (insert l J) = ∑ J ∈ T.powerset, (#J : R) * f J := by
  have : ∀ J ∈ T.powerset, (#J : R) * f J = ∑ l ∈ J, f J := fun J _ => by simp
  rw [sum_congr rfl this, sum_sigma', sum_sigma']
  refine sum_nbij' (fun x => ⟨insert x.2 x.1, x.2⟩) (fun x => ⟨x.1.erase x.2, x.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨J, l⟩ h
    simp only [mem_sigma, mem_powerset, mem_sdiff] at h ⊢
    exact ⟨insert_subset h.2.1 h.1, mem_insert_self _ _⟩
  · rintro ⟨J, l⟩ h
    simp only [mem_sigma, mem_powerset, mem_sdiff] at h ⊢
    exact ⟨(erase_subset _ _).trans h.1, h.1 h.2, notMem_erase _ _⟩
  · rintro ⟨J, l⟩ h
    simp only [mem_sigma, mem_powerset, mem_sdiff] at h
    simp [erase_insert h.2.2]
  · rintro ⟨J, l⟩ h
    simp only [mem_sigma, mem_powerset] at h
    simp [insert_erase h.2]
  · rintro ⟨J, l⟩ _; rfl

theorem sum_card_one {R : Type*} [CommRing R] (T : Finset (Fin n)) (f : Finset (Fin n) → R) :
    ∑ J ∈ T.powerset, (if #J = 1 then f J else 0) = ∑ i ∈ T, f {i} := by
  rw [← sum_filter, ← powersetCard_eq_filter, powersetCard_one, sum_map]; rfl

/-- The symbol identity after multiplication by `E_B` and evaluation. -/
theorem symbol_ev (c : K) {J B : Finset (Fin n)} {p : Fin n} (hJ : p ∉ J) (hB : p ∉ B) :
    Eh c ((1 - xv K p) * (M c (insert p J) * EX K B)) =
      Eh c (M c J * EX K B) - ka (c * #J) * Eh c (M c J * EX K B)
        + ka c * ∑ l ∈ J, Eh c (M c (insert p (J.erase l)) * EX K B)
        + ka c * (th (Eh c (M c J * EX K (insert p B))) + ka ((#J : K) - #B - 2) * Eh c (M c J * EX K (insert p B))
          + ∑ t ∈ B, Eh c (M c J * EX K ((insert p B).erase t)))
        + ka ((if J = ∅ then 1 else 0) - if #J = 1 then c else 0) * Eh c (EX K B) := by
  have h1 : ∀ t ∈ B, EX K ((insert p B).erase t) = (1 - xv K p) * EX K (B.erase t) := fun t ht => by
    rw [erase_insert_of_ne (ne_of_mem_of_not_mem ht hB).symm, EX_insert fun h => hB (mem_of_mem_erase h)]
  have h2 : ∑ t ∈ B, Eh c (M c J * EX K ((insert p B).erase t)) =
      Eh c (M c J * (1 - xv K p) * ∑ t ∈ B, EX K (B.erase t)) := by
    rw [mul_sum, map_sum]; exact sum_congr rfl fun t ht => by rw [h1 t ht, mul_assoc]
  rw [h2, th_Eh, ← map_sum, ← sum_mul]
  simp only [← lift_ka, ← map_add, ← map_sub]
  congr 1
  have s := symbol c J p hJ
  have e := th_EX (K := K) B
  have t1 : th (M c J * EX K (insert p B)) = th (M c J - xv K p * M c J) * EX K B
      + (M c J - xv K p * M c J) * th (EX K B) := by
    rw [EX_insert hB, show M c J * ((1 - xv K p) * EX K B) = (M c J - xv K p * M c J) * EX K B by ring,
      Derivation.leibniz]
    simp only [smul_eq_mul]; ring
  rw [t1, e, EX_insert hB]
  simp only [map_mul, map_sub, map_add, map_natCast] at s ⊢
  linear_combination EX K B * s

/-- The bookkeeping of the sums over the subsets. -/
theorem assemble {R ι : Type*} [CommRing R] (S : Finset ι) (X c v k : R) (a W f σ e te τ j δ : ι → R) :
    ∑ J ∈ S, (a J - X * W J * f J - c * (X * W J * σ J)) + ∑ J ∈ S, X * W J *
        (f J - c * j J * f J + c * σ J + c * (te J + (j J - k) * e J + τ J) + δ J * v) =
      ∑ J ∈ S, a J + X * ((∑ J ∈ S, W J * δ J) * v + c * (∑ J ∈ S, W J * (j J * e J + te J) - k * ∑ J ∈ S, W J * e J)
        + c * ∑ J ∈ S, W J * τ J - c * ∑ J ∈ S, j J * (W J * f J)) := by
  simp only [mul_sum, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun J _ => by ring

set_option maxHeartbeats 1600000 in
/-- The operator recurrence. Put `A = B + p`, `W_J = prod_(i not in J + p) (z_i + w)`. Then
`(1 - u D_p) L_B = L_A + u [ (W_0 - c u sum_(i not in A) W_i) E_B V + c (u d/du - |A| - 1) L'_A + c sum_(t in B) L'_(A - t) ]`. -/
theorem recurrence (c w : K) {p : Fin n} {B : Finset (Fin n)} (hB : p ∉ B) :
    L c w B - PowerSeries.X * Dh c p (L c w B) = L c w (insert p B) + PowerSeries.X *
      ((Cz w {p} - ka c * PowerSeries.X * ∑ i ∈ (insert p B)ᶜ, Cz w {p, i}) * Eh c (EX K B)
        + ka c * (th (L' c w p (insert p B)) - ka (#(insert p B) + 1 : K) * L' c w p (insert p B))
        + ka c * ∑ t ∈ B, L' c w p ((insert p B).erase t)) := by
  set T : Finset (Fin n) := (insert p B)ᶜ with hT
  have hpT : p ∉ T := by simp [hT]
  have hBc : Bᶜ = insert p T := by rw [hT, compl_insert, insert_erase (mem_compl.2 hB)]
  have hpJ : ∀ J ∈ T.powerset, p ∉ J := fun J hJ h => hpT (mem_powerset.1 hJ h)
  have hJB : ∀ J ∈ T.powerset, Disjoint J B := fun J hJ => by
    rw [disjoint_left]; intro x hx hxB
    exact mem_compl.1 (mem_powerset.1 hJ hx) (mem_insert_of_mem hxB)
  -- the sets without p
  have t1 : ∀ J ∈ T.powerset, PowerSeries.X ^ #J * Cz w J * Eh c (M c J * EX K B)
      - PowerSeries.X * Dh c p (PowerSeries.X ^ #J * Cz w J * Eh c (M c J * EX K B)) =
      PowerSeries.X ^ #J * Cz w J * Eh c (M c J * EX K (insert p B))
      - PowerSeries.X ^ (#J + 1) * Cz w (insert p J) * Eh c (M c J * EX K B)
      - ka c * (PowerSeries.X ^ (#J + 1) * Cz w (insert p J) *
          ∑ l ∈ J, Eh c (M c (insert p (J.erase l)) * EX K B)) := by
    intro J hJ
    have hs : ∑ l ∈ J, sh p l (Eh c (M c J * EX K B)) = -∑ l ∈ J, Eh c (M c (insert p (J.erase l)) * EX K B) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun l hl => ?_
      rw [sh_Eh c (ne_of_mem_of_not_mem hl (hpJ J hJ)).symm, map_mul, sh_M c (hpJ J hJ) hl,
        sh_EX_fix hB (disjoint_left.1 (hJB J hJ) hl)]
    have hx : Eh c (M c J * EX K (insert p B)) =
        Eh c (M c J * EX K B) - PowerSeries.X * Dh c p (Eh c (M c J * EX K B)) := by
      rw [← Eh_xv, ← map_sub, EX_insert hB]; congr 1; ring
    rw [mul_assoc, Dh, lift_X_pow, ← Dh, Dh_notMem c w (hpJ J hJ), hs, hx]; ring
  -- the sets with p
  have t2 : ∀ J ∈ T.powerset, PowerSeries.X ^ #(insert p J) * Cz w (insert p J) * Eh c (M c (insert p J) * EX K B)
      - PowerSeries.X * Dh c p (PowerSeries.X ^ #(insert p J) * Cz w (insert p J) *
          Eh c (M c (insert p J) * EX K B)) =
      PowerSeries.X ^ (#J + 1) * Cz w (insert p J) * Eh c ((1 - xv K p) * (M c (insert p J) * EX K B))
      + ka c * PowerSeries.X * ∑ l ∈ T \ J, PowerSeries.X ^ #(insert l J) * Cz w (insert p (insert l J)) *
          Eh c (M c (insert l J) * EX K B)
      + ka c * PowerSeries.X * ∑ l ∈ B, PowerSeries.X ^ #(insert l J) * Cz w (insert p (insert l J)) *
          Eh c (M c (insert l J) * EX K ((insert p B).erase l)) := by
    intro J hJ
    have hc : (insert p J)ᶜ = (T \ J) ∪ B := by
      ext x
      have h1 := hpJ J hJ
      have h2 : x ∈ J → x ∉ B := fun h => disjoint_left.1 (hJB J hJ) h
      simp only [mem_compl, mem_insert, mem_union, mem_sdiff, hT]
      by_cases hx : x = p
      · subst hx; simp [hB]
      · by_cases a : x ∈ J <;> by_cases b : x ∈ B <;> simp [a, b, hx]; exact h2 a b
    have hd : Disjoint (T \ J) B := by
      rw [disjoint_left]; intro x hx hxB
      exact mem_compl.1 (mem_sdiff.1 hx).1 (mem_insert_of_mem hxB)
    have hins : ∀ l, l ≠ p → insert l ((insert p J).erase p) = insert l J := fun l _ => by
      rw [erase_insert (hpJ J hJ)]
    have hsM : ∀ l, l ≠ p → l ∉ J → sh p l (M c (insert p J)) = M c (insert l J) := fun l h1 h2 => by
      have e : (sh p l : Ps K n →+* Ps K n) = sh l p := by rw [sh, sh, sw_comm]
      rw [e, sh_M c (by simp [h1, h2]) (mem_insert_self _ _), hins l h1]
    have s1 : ∑ l ∈ T \ J, Cz w (insert l (insert p J)) * sh p l (Eh c (M c (insert p J) * EX K B)) =
        -∑ l ∈ T \ J, Cz w (insert p (insert l J)) * Eh c (M c (insert l J) * EX K B) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun l hl => ?_
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hl
      have h3 : l ≠ p := ne_of_mem_of_not_mem h1 hpT
      rw [sh_Eh c h3.symm, map_mul, hsM l h3 h2, sh_EX_fix hB (disjoint_left.1 hd hl), insert_comm]; ring
    have s2 : ∑ l ∈ B, Cz w (insert l (insert p J)) * sh p l (Eh c (M c (insert p J) * EX K B)) =
        -∑ l ∈ B, Cz w (insert p (insert l J)) * Eh c (M c (insert l J) * EX K ((insert p B).erase l)) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun l hl => ?_
      have h3 : l ≠ p := ne_of_mem_of_not_mem hl hB
      rw [sh_Eh c h3.symm, map_mul, hsM l h3 (disjoint_right.1 (hJB J hJ) hl), sh_EX_move hB hl, insert_comm,
        erase_insert_of_ne h3.symm]; ring
    have p1 : ∑ l ∈ T \ J, PowerSeries.X ^ #(insert l J) * Cz w (insert p (insert l J)) *
          Eh c (M c (insert l J) * EX K B) = PowerSeries.X ^ (#J + 1) *
        ∑ l ∈ T \ J, Cz w (insert p (insert l J)) * Eh c (M c (insert l J) * EX K B) := by
      rw [mul_sum]; exact sum_congr rfl fun l hl => by
        rw [card_insert_of_notMem (mem_sdiff.1 hl).2, mul_assoc]
    have p2 : ∑ l ∈ B, PowerSeries.X ^ #(insert l J) * Cz w (insert p (insert l J)) *
          Eh c (M c (insert l J) * EX K ((insert p B).erase l)) = PowerSeries.X ^ (#J + 1) *
        ∑ l ∈ B, Cz w (insert p (insert l J)) * Eh c (M c (insert l J) * EX K ((insert p B).erase l)) := by
      rw [mul_sum]; exact sum_congr rfl fun l hl => by
        rw [card_insert_of_notMem (disjoint_right.1 (hJB J hJ) hl), mul_assoc]
    have hx : Eh c ((1 - xv K p) * (M c (insert p J) * EX K B)) = Eh c (M c (insert p J) * EX K B)
        - PowerSeries.X * Dh c p (Eh c (M c (insert p J) * EX K B)) := by
      rw [← Eh_xv, ← map_sub]; congr 1; ring
    rw [p1, p2, hx, mul_assoc, Dh, lift_X_pow, ← Dh, Dh_mem c w (mem_insert_self _ _), hc, sum_union hd, s1, s2,
      card_insert_of_notMem (hpJ J hJ)]
    ring
  -- the sums over the subsets
  have hLB : L c w B - PowerSeries.X * Dh c p (L c w B) =
      ∑ J ∈ T.powerset, (PowerSeries.X ^ #J * Cz w J * Eh c (M c J * EX K B)
        - PowerSeries.X * Dh c p (PowerSeries.X ^ #J * Cz w J * Eh c (M c J * EX K B)))
      + ∑ J ∈ T.powerset, (PowerSeries.X ^ #(insert p J) * Cz w (insert p J) * Eh c (M c (insert p J) * EX K B)
        - PowerSeries.X * Dh c p (PowerSeries.X ^ #(insert p J) * Cz w (insert p J) *
          Eh c (M c (insert p J) * EX K B))) := by
    rw [L, hBc, sum_powerset_insert hpT, map_add, map_sum, map_sum]
    simp only [sum_sub_distrib, ← mul_sum]; ring
  have hLt : ∀ t ∈ B, L' c w p ((insert p B).erase t) =
      ∑ J ∈ T.powerset, PowerSeries.X ^ #J * Cz w (insert p J) * Eh c (M c J * EX K ((insert p B).erase t))
      + ∑ J ∈ T.powerset, PowerSeries.X ^ #(insert t J) * Cz w (insert p (insert t J)) *
          Eh c (M c (insert t J) * EX K ((insert p B).erase t)) := by
    intro t ht
    have h1 : ((insert p B).erase t)ᶜ = insert t T := by rw [compl_erase, hT]
    rw [L', h1, sum_powerset_insert (by simp [hT, ht])]
  have hth : th (L' c w p (insert p B)) = ∑ J ∈ T.powerset, PowerSeries.X ^ #J * Cz w (insert p J) *
      (ka (#J : K) * Eh c (M c J * EX K (insert p B)) + th (Eh c (M c J * EX K (insert p B)))) := by
    rw [L', map_sum]; exact sum_congr rfl fun J _ => th_X_pow w _ _ _
  have hdc := double_count T fun J => PowerSeries.X ^ #J * Cz w (insert p J) * Eh c (M c J * EX K B)
  have hδ : ∑ J ∈ T.powerset, PowerSeries.X ^ #J * Cz w (insert p J) *
      (ka ((if J = ∅ then 1 else 0) - if #J = 1 then c else 0) : Ps K n) =
      Cz w {p} - ka c * PowerSeries.X * ∑ i ∈ T, Cz w {p, i} := by
    have h1 := sum_card_one T fun J => ka c * PowerSeries.X * Cz w (insert p J)
    have h0 : ∑ J ∈ T.powerset, (if J = ∅ then (Cz w {p} : Ps K n) else 0) = Cz w {p} := by
      rw [sum_ite_eq' T.powerset ∅]; simp
    rw [mul_sum, ← h0, ← h1, ← sum_sub_distrib]
    refine sum_congr rfl fun J _ => ?_
    by_cases a : J = ∅
    · subst a; simp
    · by_cases b : #J = 1 <;> simp [a, b]
      ring
  have t3 : ∀ J ∈ T.powerset, PowerSeries.X ^ (#J + 1) * Cz w (insert p J) *
      Eh c ((1 - xv K p) * (M c (insert p J) * EX K B)) = PowerSeries.X * (PowerSeries.X ^ #J * Cz w (insert p J)) *
      (Eh c (M c J * EX K B) - ka c * (#J : Ps K n) * Eh c (M c J * EX K B)
        + ka c * ∑ l ∈ J, Eh c (M c (insert p (J.erase l)) * EX K B)
        + ka c * (th (Eh c (M c J * EX K (insert p B)))
          + ((#J : Ps K n) - ka (#(insert p B) + 1 : K)) * Eh c (M c J * EX K (insert p B))
          + ∑ t ∈ B, Eh c (M c J * EX K ((insert p B).erase t)))
        + ka ((if J = ∅ then 1 else 0) - if #J = 1 then c else 0) * Eh c (EX K B)) := fun J hJ => by
    rw [symbol_ev c (hpJ J hJ) hB, card_insert_of_notMem hB]
    simp only [map_mul, map_sub, map_add, map_natCast, Nat.cast_add, Nat.cast_one, map_one, map_ofNat]; ring
  have t1' : ∀ J ∈ T.powerset, PowerSeries.X ^ #J * Cz w J * Eh c (M c J * EX K (insert p B))
      - PowerSeries.X ^ (#J + 1) * Cz w (insert p J) * Eh c (M c J * EX K B)
      - ka c * (PowerSeries.X ^ (#J + 1) * Cz w (insert p J) *
          ∑ l ∈ J, Eh c (M c (insert p (J.erase l)) * EX K B)) =
      PowerSeries.X ^ #J * Cz w J * Eh c (M c J * EX K (insert p B))
      - PowerSeries.X * (PowerSeries.X ^ #J * Cz w (insert p J)) * Eh c (M c J * EX K B)
      - ka c * (PowerSeries.X * (PowerSeries.X ^ #J * Cz w (insert p J)) *
          ∑ l ∈ J, Eh c (M c (insert p (J.erase l)) * EX K B)) := fun J _ => by ring
  have hτ : ∑ t ∈ B, L' c w p ((insert p B).erase t) =
      ∑ J ∈ T.powerset, PowerSeries.X ^ #J * Cz w (insert p J) * ∑ t ∈ B, Eh c (M c J * EX K ((insert p B).erase t))
      + ∑ J ∈ T.powerset, ∑ t ∈ B, PowerSeries.X ^ #(insert t J) * Cz w (insert p (insert t J)) *
          Eh c (M c (insert t J) * EX K ((insert p B).erase t)) := by
    rw [sum_congr rfl hLt, sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ sum_comm
    rw [sum_comm]
    exact sum_congr rfl fun J _ => (mul_sum _ _ _).symm
  have asm := assemble T.powerset (PowerSeries.X : Ps K n) (ka c) (Eh c (EX K B)) (ka (#(insert p B) + 1 : K))
    (fun J => PowerSeries.X ^ #J * Cz w J * Eh c (M c J * EX K (insert p B)))
    (fun J => PowerSeries.X ^ #J * Cz w (insert p J)) (fun J => Eh c (M c J * EX K B))
    (fun J => ∑ l ∈ J, Eh c (M c (insert p (J.erase l)) * EX K B))
    (fun J => Eh c (M c J * EX K (insert p B))) (fun J => th (Eh c (M c J * EX K (insert p B))))
    (fun J => ∑ t ∈ B, Eh c (M c J * EX K ((insert p B).erase t))) (fun J => (#J : Ps K n))
    (fun J => ka ((if J = ∅ then 1 else 0) - if #J = 1 then c else 0))
  beta_reduce at asm
  simp only [map_natCast] at hth
  rw [hLB, sum_congr rfl t1, sum_congr rfl t2, hth, hτ, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hdc,
    sum_congr rfl t1', sum_congr rfl t3, ← hδ, L, L', ← hT]
  linear_combination asm

/-! ### Part D. The cutoff in `u` -/

theorem zc_diff (w : K) {i j : Fin n} (h : i ≠ j) :
    (zc w {j} : Po K n) - zc w {i} = (X i - X j) * zc w {i, j} := by
  rw [zc_erase w (J := {j}) (p := i) (by simpa using h), zc_erase w (J := {i}) (p := j) (by simpa using h.symm),
    pair_comm j i]
  ring

theorem der_prod {ι : Type*} [DecidableEq ι] (Δ : Derivation K (Po K n) (Po K n)) (S : Finset ι)
    (f : ι → Po K n) (e : ι → Po K n) (h : ∀ i ∈ S, Δ (f i) = f i * e i) :
    Δ (∏ i ∈ S, f i) = (∏ i ∈ S, f i) * ∑ i ∈ S, e i := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [prod_insert ha, Derivation.leibniz, ih fun i hi => h i (mem_insert_of_mem hi),
      h a (mem_insert_self _ _), sum_insert ha, smul_eq_mul, smul_eq_mul]
    ring

/-- `sum_i (prod_(m != i) (z_m + w)) d/dz_i`. -/
noncomputable def Eu (w : K) : Derivation K (Po K n) (Po K n) := mkDerivation K fun i => zc w {i}

theorem der_sum_apply {ι : Type*} (S : Finset ι) (Δ : ι → Derivation K (Po K n) (Po K n)) (f : Po K n) :
    (∑ i ∈ S, Δ i) f = ∑ i ∈ S, Δ i f := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [sum_insert ha, sum_insert ha, Derivation.add_apply, ih]

theorem Eu_apply (w : K) (f : Po K n) : Eu w f = ∑ i, zc w {i} * pderiv i f := by
  have : Eu w = ∑ i, (zc w {i} : Po K n) • (pderiv i : Derivation K (Po K n) (Po K n)) := by
    refine MvPolynomial.derivation_ext fun j => ?_
    rw [Eu, mkDerivation_X, der_sum_apply, sum_eq_single j]
    · simp
    · intro i _ hij; simp [pderiv_X_of_ne hij.symm]
    · simp
  rw [this, der_sum_apply]
  rfl

theorem Eu_V (w : K) : Eu w (V K n) = -((∑ i : Fin n, ∑ j ∈ Ioi i, zc w {i, j}) * V K n) := by
  rw [V_eq, der_prod (Eu w) univ _ (fun i => ∑ j ∈ Ioi i, -zc w {i, j}) ?_]
  · simp only [sum_neg_distrib]; ring
  · intro i _
    refine der_prod (Eu w) (Ioi i) _ _ fun j hj => ?_
    have hij : i ≠ j := (mem_Ioi.1 hj).ne
    rw [map_sub, Eu, mkDerivation_X, mkDerivation_X, zc_diff w hij]; ring

theorem base_sum (c w : K) : ∑ i : Fin n, zc w {i} * D c i (V K n) =
    C (2 * c - 1) * ((∑ i : Fin n, ∑ j ∈ Ioi i, zc w {i, j}) * V K n) := by
  have hq : ∀ i j : Fin n, i ≠ j → (X i - X j) * dd i j (V K n) = 2 * V K n := fun i j h => by
    rw [mul_dd h, sw_V h]; ring
  have hS : ∑ i : Fin n, zc w {i} * ∑ j ∈ ({i}ᶜ : Finset (Fin n)), dd i j (V K n) =
      -(2 * ((∑ i : Fin n, ∑ j ∈ Ioi i, zc w {i, j}) * V K n)) := by
    have h1 : ∑ i : Fin n, zc w {i} * ∑ j ∈ ({i}ᶜ : Finset (Fin n)), dd i j (V K n) =
        ∑ i : Fin n, ∑ j ∈ ({i}ᶜ : Finset (Fin n)), zc w {i} * dd i j (V K n) :=
      sum_congr rfl fun i _ => mul_sum _ _ _
    rw [h1, ← sum_sum_Ioi_add_eq_sum_sum_off_diag (fun j i => zc w {i} * dd i j (V K n)),
      sum_mul, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := (mem_Ioi.1 hj).ne
    have a1 := zc_diff w hij
    have a2 := hq i j hij
    rw [dd_anti i j]
    linear_combination (-dd i j (V K n)) * a1 - zc w {i, j} * a2
  have hE := Eu_apply w (V K n)
  rw [Eu_V] at hE
  have h3 : ∑ i : Fin n, zc w {i} * D c i (V K n) = ∑ i : Fin n, zc w {i} * pderiv i (V K n)
      - C c * ∑ i : Fin n, zc w {i} * ∑ j ∈ ({i}ᶜ : Finset (Fin n)), dd i j (V K n) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [D_apply, smul_eq_C_mul, compl_singleton]; ring
  rw [h3, ← hE, hS, map_sub, map_mul, map_one, show (C 2 : Po K n) = 2 from map_ofNat C 2]
  ring

theorem sum_pairs {R : Type*} [CommRing R] (f : Finset (Fin n) → R) :
    ∑ J ∈ powersetCard 2 (univ : Finset (Fin n)), f J = ∑ i : Fin n, ∑ j ∈ Ioi i, f {i, j} := by
  rw [sum_sigma']
  symm
  refine sum_nbij (fun x => {x.1, x.2}) ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨i, j⟩ h
    simp only [mem_sigma, mem_univ, mem_Ioi, true_and] at h
    exact mem_powersetCard.2 ⟨subset_univ _, card_pair h.ne⟩
  · rintro ⟨i, j⟩ h ⟨i', j'⟩ h' e
    simp only [coe_sigma, Set.mem_sigma_iff, coe_univ, Set.mem_univ, coe_Ioi, Set.mem_Ioi, true_and] at h h'
    simp only at e
    have a1 : i ∈ ({i', j'} : Finset (Fin n)) := e ▸ mem_insert_self _ _
    have a2 : j ∈ ({i', j'} : Finset (Fin n)) := e ▸ mem_insert_of_mem (mem_singleton_self _)
    have a3 : i' ∈ ({i, j} : Finset (Fin n)) := e ▸ mem_insert_self _ _
    simp only [mem_insert, mem_singleton] at a1 a2 a3
    have : i = i' ∧ j = j' := by
      rcases a1 with rfl | rfl <;> rcases a2 with rfl | rfl <;> rcases a3 with h3 | h3 <;>
        first | exact ⟨rfl, rfl⟩ | (exfalso; order)
    obtain ⟨rfl, rfl⟩ := this; rfl
  · intro J hJ
    obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hJ).2
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨⟨i, j⟩, by simpa using h, rfl⟩
    · exact ⟨⟨j, i⟩, by simpa using h, pair_comm _ _⟩

theorem coeff_zero_M (c : K) {J : Finset (Fin n)} (hJ : J ≠ ∅) :
    PowerSeries.coeff 0 (M c J) = C (coef c #J 0 0) := by
  rw [M, PowerSeries.coeff_mk, ite_eq_right hJ]
  simp [finsuppAntidiag_zero]

theorem coeff_one_M (c : K) (i : Fin n) : PowerSeries.coeff 1 (M c {i}) = X i := by
  have h := symbol c (∅ : Finset (Fin n)) i (notMem_empty _)
  have h1 := congrArg (PowerSeries.coeff 1) h
  have e : (M c (∅ : Finset (Fin n)) : Ps K n) = 0 := by ext1 m; simp [M]
  have h0 := coeff_zero_M c (singleton_ne_empty i)
  simp only [e, insert_empty_eq, map_add, map_sub, sum_empty, mul_zero, coeff_ka, xv, mul_assoc,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, h0, map_zero] at h1
  simp [ka, coef, PowerSeries.coeff_C, sub_eq_zero] at h1
  exact h1

/-- The base case. -/
theorem base_two (c w : K) : PowerSeries.coeff 2 (L c w (∅ : Finset (Fin n))) = 0 := by
  have ht : ∀ J : Finset (Fin n), PowerSeries.coeff 2 (PowerSeries.X ^ #J * Cz w J * Eh c (M c J * EX K ∅)) =
      (if #J = 1 then zc w J * ev c (PowerSeries.coeff 1 (M c J)) else 0)
      + if #J = 2 then C (1 - 2 * c) * (zc w J * V K n) else 0 := by
    intro J
    rw [EX, prod_empty, mul_one, mul_assoc, PowerSeries.coeff_X_pow_mul', Cz, PowerSeries.coeff_C_mul, coeff_lift]
    rcases Nat.lt_trichotomy #J 1 with h | h | h
    · have : J = ∅ := card_eq_zero.1 (by omega)
      subst this; simp [M]
    · simp [h]
    · rcases Nat.lt_trichotomy #J 2 with h' | h' | h'
      · omega
      · have hJ : J ≠ ∅ := by rintro rfl; simp at h'
        have : ev c (C (1 - 2 * c)) = C (1 - 2 * c) * V K n := by
          rw [ev_apply, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, Module.algebraMap_end_apply,
            MvPolynomial.algebraMap_eq, smul_eq_C_mul]
        simp only [h', le_refl, Nat.sub_self, ite_true, coeff_zero_M c hJ]
        rw [show coef c 2 0 0 = 1 - 2 * c by simp [coef], this]
        simp; ring
      · simp [show ¬ #J ≤ 2 by omega, show #J ≠ 1 by omega, show #J ≠ 2 by omega]
  rw [L, map_sum, sum_congr rfl fun J _ => ht J, sum_add_distrib, sum_card_one _ fun J =>
    zc w J * ev c (PowerSeries.coeff 1 (M c J)), ← sum_filter, ← powersetCard_eq_filter, compl_empty, sum_pairs]
  have h1 : ∀ i : Fin n, zc w {i} * ev c (PowerSeries.coeff 1 (M c {i})) = zc w {i} * D c i (V K n) := fun i => by
    rw [coeff_one_M, ev_apply, act_X]
  rw [sum_congr rfl fun i _ => h1 i, base_sum]
  have h2 : ∑ i : Fin n, ∑ j ∈ Ioi i, C (1 - 2 * c) * (zc w {i, j} * V K n) =
      C (1 - 2 * c) * ((∑ i : Fin n, ∑ j ∈ Ioi i, zc w {i, j}) * V K n) := by
    simp only [sum_mul, mul_sum]
  rw [h2, ← add_mul, ← map_add]; simp

/-! Change of the base ring. -/

theorem M_empty (c : K) : (M c (∅ : Finset (Fin n)) : Ps K n) = 0 := by ext1 m; simp [M]

section BaseChange

variable {K' : Type*} [CommRing K'] [IsDomain K'] (φ : K →+* K')

theorem map_sw (i j : Fin n) (f : Po K n) : map φ (sw i j f) = sw i j (map φ f) := map_rename _ _ _

theorem map_dd (i j : Fin n) (f : Po K n) : map φ (dd i j f) = dd i j (map φ f) := by
  rcases eq_or_ne i j with rfl | h
  · simp [dd]
  · refine (eq_dd h ?_).symm
    have := congrArg (map φ) (mul_dd h f)
    rwa [map_mul, map_sub, map_sub, map_X, map_X, map_sw] at this

theorem map_D (c : K) (i : Fin n) (f : Po K n) : map φ (D c i f) = D (φ c) i (map φ f) := by
  rw [D_apply, D_apply, map_sub, pderiv_map, smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C, map_sum]
  simp only [map_dd]

theorem map_V : map φ (V K n) = V K' n := by
  rw [V_eq, V_eq]; simp [map_prod]

theorem map_act (c : K) (Q f : Po K n) : map φ (act c Q f) = act (φ c) (map φ Q) (map φ f) := by
  induction Q using MvPolynomial.induction_on generalizing f with
  | C r =>
    rw [map_C, ← MvPolynomial.algebraMap_eq, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply, smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X Q i hQ =>
    rw [map_mul, Module.End.mul_apply, hQ, act_X, map_D, map_mul, map_mul, Module.End.mul_apply, map_X, act_X]

theorem map_ev (c : K) (Q : Po K n) : map φ (ev c Q) = ev (φ c) (map φ Q) := by
  rw [ev_apply, map_act, map_V, ev_apply]

theorem map_zc (w : K) (J : Finset (Fin n)) : map φ (zc w J) = zc (φ w) J := by simp [zc, map_prod]

theorem map_coef (c : K) (j s g : ℕ) : φ (coef c j s g) = coef (φ c) j s g := by
  have h2 : φ 2 = 2 := map_ofNat φ 2
  unfold coef; split_ifs <;> simp [map_prod, h2]

/-- Base change on power series. -/
noncomputable def mp : Ps K n →+* Ps K' n := PowerSeries.map (map φ)

theorem coeff_mp (m : ℕ) (F : Ps K n) : PowerSeries.coeff m (mp φ F) = map φ (PowerSeries.coeff m F) := by simp [mp]

theorem mp_M (c : K) (J : Finset (Fin n)) : mp φ (M c J) = M (φ c) J := by
  ext1 m
  rw [coeff_mp, M, M, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  split_ifs
  · simp
  · simp only [map_sum, map_monomial, map_coef]

theorem mp_EX (A : Finset (Fin n)) : mp φ (EX K A) = EX K' A := by
  rw [EX, EX, map_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [map_sub, map_one]; simp [mp, xv]

theorem coeff_L (c w : K) (A : Finset (Fin n)) (m : ℕ) : PowerSeries.coeff m (L c w A) =
    ∑ J ∈ Aᶜ.powerset, zc w J * if #J ≤ m then ev c (PowerSeries.coeff (m - #J) (M c J * EX K A)) else 0 := by
  rw [L, map_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [mul_assoc, PowerSeries.coeff_X_pow_mul', Cz, PowerSeries.coeff_C_mul, coeff_lift]
  split_ifs <;> simp

theorem map_coeff_L (c w : K) (A : Finset (Fin n)) (m : ℕ) :
    map φ (PowerSeries.coeff m (L c w A)) = PowerSeries.coeff m (L (φ c) (φ w) A) := by
  rw [coeff_L, coeff_L, map_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [map_mul, map_zc, ← mp_M, ← mp_EX φ, ← map_mul, coeff_mp, ← map_ev]
  split_ifs <;> simp

end BaseChange

/-- No poles: a combination `sum_J prod_(i not in J) (z_i + w) P_J` with `P_J` free of `w` and `P_0 = 0`,
that every `z_p + w` divides, is zero. -/
theorem no_poles (P : Finset (Fin n) → Po K n) (h0 : P ∅ = 0)
    (h : ∀ p : Fin n, (X p + C Polynomial.X : Po (Polynomial K) n) ∣
      ∑ J ∈ (univ : Finset (Fin n)).powerset, zc Polynomial.X J * map Polynomial.C (P J)) :
    ∑ J ∈ (univ : Finset (Fin n)).powerset, zc (Polynomial.X : Polynomial K) J * map Polynomial.C (P J) = 0 := by
  set H := ∑ J ∈ (univ : Finset (Fin n)).powerset, zc (Polynomial.X : Polynomial K) J * map Polynomial.C (P J) with hH
  let Q : Polynomial (Po K n) := ∑ J ∈ (univ : Finset (Fin n)).powerset,
    (∏ i ∈ Jᶜ, (Polynomial.X + Polynomial.C (X i : Po K n))) * Polynomial.C (P J)
  have hdeg : Q.degree < (n : WithBot ℕ) := by
    refine Polynomial.mem_degreeLT.1 (Submodule.sum_mem _ fun J _ => Polynomial.mem_degreeLT.2 ?_)
    by_cases hJ : J = ∅
    · subst hJ; rw [h0]; simp [WithBot.bot_lt_coe]
    · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
      have h1 : (∏ i ∈ Jᶜ, (Polynomial.X + Polynomial.C (X i : Po K n))).degree = (#Jᶜ : WithBot ℕ) := by
        rw [Polynomial.degree_prod]; simp
      have h2 : #Jᶜ < n := by
        have := card_compl_lt_iff_nonempty J |>.2 (nonempty_iff_ne_empty.2 hJ)
        simpa using this
      rw [h1]
      calc (#Jᶜ : WithBot ℕ) + (Polynomial.C (P J)).degree ≤ (#Jᶜ : WithBot ℕ) + 0 := by
            gcongr; exact Polynomial.degree_C_le
        _ < n := by rw [add_zero]; exact_mod_cast h2
  have hev : ∀ p : Fin n, Polynomial.eval (-X p : Po K n) Q = 0 := by
    intro p
    let η : Po (Polynomial K) n →+* Po K n :=
      eval₂Hom (Polynomial.eval₂RingHom (C : K →+* Po K n) (-X p)) (fun i => (X i : Po K n))
    have h1 : η H = Polynomial.eval (-X p : Po K n) Q := by
      rw [hH, map_sum, Polynomial.eval_finsetSum]
      refine sum_congr rfl fun J _ => ?_
      rw [map_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      congr 1
      · rw [zc, map_prod]
        refine prod_congr rfl fun i _ => ?_
        simp [η]; ring
      · have : η.comp (map Polynomial.C) = RingHom.id _ := by
          refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_ <;> simp [η]
        exact RingHom.congr_fun this _
    rw [← h1]
    obtain ⟨R, hR⟩ := h p
    rw [hR, map_mul]; simp [η]
  have hQ : Q = 0 := by
    by_contra hne
    refine hne (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q (f := fun p : Fin n => (-X p : Po K n))
      (fun a b e => X_injective (neg_injective e)) hev ?_)
    rw [Fintype.card_fin]
    exact (Polynomial.natDegree_lt_iff_degree_lt hne).2 hdeg
  let χ : Polynomial (Po K n) →+* Po (Polynomial K) n :=
    Polynomial.eval₂RingHom (map Polynomial.C) (C Polynomial.X)
  have : χ Q = H := by
    rw [hH, map_sum]
    refine sum_congr rfl fun J _ => ?_
    rw [map_mul, map_prod, zc]
    congr 1
    · refine prod_congr rfl fun i _ => ?_
      simp [χ]; ring
    · simp [χ]
  rw [← this, hQ, map_zero]

/-- The coefficients of `E_B` vanish above `|B|`. -/
theorem coeff_EX (B : Finset (Fin n)) (m : ℕ) (h : #B < m) : PowerSeries.coeff m (EX K B) = 0 := by
  induction B using Finset.induction_on generalizing m with
  | empty => simp [EX, PowerSeries.coeff_one, show m ≠ 0 by simpa using h.ne']
  | insert a B ha ih =>
    rw [card_insert_of_notMem ha] at h
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [EX_insert ha, sub_mul, one_mul, map_sub, xv, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
      ih _ (by omega), ih _ (by omega)]
    simp

/-- The recurrence for the coefficients above the cutoff of `E_B`. -/
theorem step (c w : K) {p : Fin n} {B : Finset (Fin n)} (hB : p ∉ B) (m : ℕ) (hm : #B + 2 ≤ m) :
    PowerSeries.coeff (m + 1) (L c w B) - D c p (PowerSeries.coeff m (L c w B)) =
      PowerSeries.coeff (m + 1) (L c w (insert p B))
      + C c * (((m : Po K n) - ((#B : ℕ) : Po K n) - 2) * PowerSeries.coeff m (L' c w p (insert p B)))
      + C c * ∑ t ∈ B, PowerSeries.coeff m (L' c w p ((insert p B).erase t)) := by
  have h := congrArg (PowerSeries.coeff (m + 1)) (recurrence c w hB)
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have z1 : PowerSeries.coeff (k + 1) (Cz w {p} * Eh c (EX K B)) = 0 := by
    rw [Cz, PowerSeries.coeff_C_mul, coeff_lift, coeff_EX B _ (by omega)]; simp
  have z2 : PowerSeries.coeff (k + 1) (ka c * PowerSeries.X * (∑ i ∈ (insert p B)ᶜ, Cz w {p, i}) * Eh c (EX K B)) = 0 := by
    rw [mul_assoc, mul_assoc, coeff_ka, PowerSeries.coeff_succ_X_mul, sum_mul, map_sum, sum_eq_zero, mul_zero]
    intro i _
    rw [Cz, PowerSeries.coeff_C_mul, coeff_lift, coeff_EX B _ (by omega)]; simp
  rw [map_sub, PowerSeries.coeff_succ_X_mul, coeff_lift, map_add, PowerSeries.coeff_succ_X_mul, sub_mul, map_add, map_add,
    map_sub, z1, z2, coeff_ka, coeff_ka, map_sub, coeff_th, coeff_ka, map_sum, card_insert_of_notMem hB] at h
  rw [h]
  simp only [map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one]; ring

theorem X_add_ne (w : K) (p : Fin n) : (X p + C w : Po K n) ≠ 0 := fun h => by
  have := congrArg (fun q : Po K n => pderiv p q) h
  simp at this

theorem coeff_L_eq (c w : K) {p : Fin n} {A : Finset (Fin n)} (hp : p ∈ A) (m : ℕ) :
    PowerSeries.coeff m (L c w A) = (X p + C w) * PowerSeries.coeff m (L' c w p A) := by
  rw [L_eq c w hp, PowerSeries.coeff_C_mul]

theorem L'_zero (c w : K) {p : Fin n} {A : Finset (Fin n)} (hp : p ∈ A) (m : ℕ)
    (h : PowerSeries.coeff m (L c w A) = 0) : PowerSeries.coeff m (L' c w p A) = 0 := by
  rw [coeff_L_eq c w hp] at h
  exact (mul_eq_zero.1 h).resolve_left (X_add_ne w p)

/-- The cutoff for the empty set, with a free variable `w`. -/
theorem cut_empty_gen (c : K) (m : ℕ) (hm : 2 ≤ m) :
    PowerSeries.coeff m (L (Polynomial.C c) Polynomial.X (∅ : Finset (Fin n))) = 0 ∧
      (3 ≤ m → ∀ p : Fin n, PowerSeries.coeff m (L (Polynomial.C c) Polynomial.X ({p} : Finset (Fin n))) = 0) := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨base_two _ _, fun h => by omega⟩
  | succ m hm ih =>
    have key : ∀ p : Fin n, PowerSeries.coeff (m + 1) (L (Polynomial.C c) Polynomial.X (∅ : Finset (Fin n))) =
        PowerSeries.coeff (m + 1) (L (Polynomial.C c) Polynomial.X ({p} : Finset (Fin n))) := by
      intro p
      have h := step (Polynomial.C c) Polynomial.X (notMem_empty p) m (by simpa using hm)
      rw [ih.1, map_zero, sub_zero, insert_empty_eq, sum_empty, mul_zero, add_zero] at h
      rw [h]
      rcases Nat.eq_or_lt_of_le hm with rfl | h3
      · simp
      · rw [L'_zero _ _ (mem_singleton_self p) m (ih.2 h3 p)]; simp
    have hz : PowerSeries.coeff (m + 1) (L (Polynomial.C c) Polynomial.X (∅ : Finset (Fin n))) = 0 := by
      have e : PowerSeries.coeff (m + 1) (L (Polynomial.C c) Polynomial.X (∅ : Finset (Fin n))) =
          ∑ J ∈ (univ : Finset (Fin n)).powerset, zc (Polynomial.X : Polynomial K) J * map Polynomial.C
            (if #J ≤ m + 1 then ev c (PowerSeries.coeff (m + 1 - #J) (M c J * EX K ∅)) else 0) := by
        rw [coeff_L, compl_empty]
        refine sum_congr rfl fun J _ => ?_
        rw [← mp_M, ← mp_EX Polynomial.C, ← map_mul, coeff_mp, ← map_ev]
        split_ifs <;> simp
      rw [e]
      refine no_poles _ (by simp [M_empty]) fun p => ?_
      rw [← e, key p, coeff_L_eq _ _ (mem_singleton_self p)]
      exact dvd_mul_right _ _
    exact ⟨hz, fun _ p => by rw [← key p, hz]⟩

/-- The cutoff: `L_A` has degree at most `|A| + 1` in `u`. -/
theorem cutoff (c w : K) (A : Finset (Fin n)) (m : ℕ) (hm : #A + 2 ≤ m) : PowerSeries.coeff m (L c w A) = 0 := by
  induction hk : #A generalizing A m with
  | zero =>
    obtain rfl := card_eq_zero.1 hk
    have h := (cut_empty_gen (n := n) c m (by simpa using hm)).1
    have := congrArg (map (Polynomial.evalRingHom w)) h
    rw [map_coeff_L, map_zero] at this
    simpa using this
  | succ k ih =>
    obtain ⟨p, hp⟩ : A.Nonempty := card_pos.1 (by omega)
    obtain ⟨B, hB, rfl⟩ : ∃ B, p ∉ B ∧ A = insert p B := ⟨A.erase p, notMem_erase _ _, (insert_erase hp).symm⟩
    have hBk : #B = k := by rw [card_insert_of_notMem hB] at hk; omega
    rw [hk] at hm
    induction m, hm using Nat.le_induction with
    | base =>
      have h := step c w hB (k + 2) (by omega)
      rw [ih B (k + 2 + 1) (by omega) hBk, ih B (k + 2) (by omega) hBk, map_zero, sub_zero, sum_eq_zero, hBk] at h
      · push_cast at h
        rw [show k + 1 + 2 = k + 2 + 1 by omega]
        linear_combination -h
      · intro t ht
        refine L'_zero c w (mem_erase.2 ⟨(ne_of_mem_of_not_mem ht hB).symm, mem_insert_self _ _⟩) _
          (ih _ _ ?_ ?_) <;> rw [card_erase_of_mem (mem_insert_of_mem ht), hk] <;> omega
    | succ m hm ihm =>
      have h := step c w hB m (by omega)
      rw [ih B (m + 1) (by omega) hBk, ih B m (by omega) hBk, map_zero, sub_zero, sum_eq_zero,
        L'_zero c w (mem_insert_self _ _) m ihm] at h
      · linear_combination -h
      · intro t ht
        refine L'_zero c w (mem_erase.2 ⟨(ne_of_mem_of_not_mem ht hB).symm, mem_insert_self _ _⟩) _
          (ih _ _ ?_ ?_) <;> rw [card_erase_of_mem (mem_insert_of_mem ht), hk] <;> omega

/-! ### Part E. The marked form is a combination of shorter words -/

theorem single_series (c : K) (i : Fin n) : (M c {i} : Ps K n) - xv K i * M c {i} = 1 := by
  have h := symbol c (∅ : Finset (Fin n)) i (notMem_empty _)
  simpa [M_empty] using h

theorem coeff_M_single (c : K) (i : Fin n) (m : ℕ) : PowerSeries.coeff m (M c {i} : Ps K n) = X i ^ m := by
  have h := single_series c i
  induction m with
  | zero => rw [coeff_zero_M c (singleton_ne_empty i)]; simp [coef]
  | succ m ih =>
    have h1 := congrArg (PowerSeries.coeff (m + 1)) h
    rw [map_sub, xv, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, ih, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero m), sub_eq_zero] at h1
    rw [h1]; ring

theorem coeff_single_EX (c : K) (i : Fin n) (A : Finset (Fin n)) (m : ℕ) (hm : #A ≤ m) :
    PowerSeries.coeff m (M c {i} * EX K A) = X i ^ (m - #A) * ∏ p ∈ A, (X i - X p) := by
  induction A using Finset.induction_on generalizing m with
  | empty => simp [EX, coeff_M_single]
  | insert a B ha ih =>
    rw [card_insert_of_notMem ha] at hm ⊢
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [EX_insert ha, show M c {i} * ((1 - xv K a) * EX K B) = M c {i} * EX K B - xv K a * (M c {i} * EX K B) by ring,
      map_sub, xv, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, ih _ (by omega), ih _ (by omega),
      prod_insert ha, show m + 1 - #B = (m - #B) + 1 by omega, show m + 1 - (#B + 1) = m - #B by omega]
    ring

theorem cf_support (c : K) (J A : Finset (Fin n)) (m : ℕ) (b : Fin n →₀ ℕ) (h : cf m b (M c J * EX K A) ≠ 0) :
    ∑ i, b i = m ∧ b.support ⊆ J ∪ A := by
  induction A using Finset.induction_on generalizing m b with
  | empty =>
    rw [EX, prod_empty, mul_one, cf_M] at h
    by_cases h1 : J ≠ ∅ ∧ b.support ⊆ J ∧ ∑ i, b i = m
    · exact ⟨h1.2.2, by simpa using h1.2.1⟩
    · exact absurd (ite_eq_right h1) h
  | insert a B ha ih =>
    rw [EX_insert ha, show M c J * ((1 - xv K a) * EX K B) = M c J * EX K B - xv K a * (M c J * EX K B) by ring,
      cf_sub, cf_xv] at h
    by_cases h1 : cf m b (M c J * EX K B) = 0
    · rw [h1, zero_sub, neg_ne_zero] at h
      by_cases h2 : m ≠ 0 ∧ b a ≠ 0
      · rw [ite_eq_left h2] at h
        obtain ⟨h3, h4⟩ := ih _ _ h
        have h5 : b = (b - Finsupp.single a 1) + Finsupp.single a 1 := by
          ext x; rcases eq_or_ne x a with rfl | hx
          · simp; omega
          · simp [Finsupp.single_eq_of_ne hx]
        constructor
        · rw [h5]
          simp only [Finsupp.add_apply, sum_add_distrib]
          rw [h3]; simp [Finsupp.single_apply]; omega
        · intro x hx
          rcases eq_or_ne x a with rfl | hxa
          · simp
          · have : x ∈ (b - Finsupp.single a 1).support := by
              simp [Finsupp.single_eq_of_ne hxa]; simpa using hx
            have := h4 this
            simp only [mem_union, mem_insert] at this ⊢; tauto
      · exact absurd (ite_eq_right h2) h
    · obtain ⟨h3, h4⟩ := ih _ _ h1
      exact ⟨h3, h4.trans (union_subset_union_right (subset_insert _ _))⟩

/-- The word `D_1^(v_1) ... D_n^(v_n)`. -/
noncomputable def word (c : K) (v : Fin n → ℕ) : Module.End K (Po K n) :=
  ((List.finRange n).map fun i => D c i ^ v i).prod

theorem act_monomial (c : K) (v : Fin n →₀ ℕ) : act c (monomial v 1 : Po K n) = word c v := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_def, map_list_prod, List.map_map, word]
  congr 2
  ext1 i; simp [act_X]

theorem act_prod_sub (c : K) (i : Fin n) (A : Finset (Fin n)) :
    act c (∏ p ∈ A, (X i - X p) : Po K n) = (A.toList.map fun p => D c i - D c p).prod := by
  rw [← prod_map_toList, map_list_prod, List.map_map]
  congr 2
  ext1 p; simp [act_X]

/-- The marked form `F_A = sum_(i not in A) (prod_(m not in A, m != i) z_m) D_i prod_(p in A) (D_i - D_p) V` is a combination
of the terms `(prod_(m not in A or J) z_m) D^v V` with `|J| >= 2`, `J` disjoint from `A`, `|J| + |v| = |A| + 2`. -/
theorem marked_shorter (c : K) (A : Finset (Fin n)) :
    ∑ i ∈ Aᶜ, (∏ m ∈ Aᶜ.erase i, X m) * D c i ((A.toList.map fun p => D c i - D c p).prod (V K n)) ∈
      Submodule.span K {f : Po K n | ∃ (J : Finset (Fin n)) (v : Fin n → ℕ), J ⊆ Aᶜ ∧ 2 ≤ #J ∧ #J + ∑ i, v i = #A + 2 ∧
        (∀ i, v i ≠ 0 → i ∈ J ∪ A) ∧ f = (∏ m ∈ Aᶜ \ J, X m) * word c v (V K n)} := by
  set g : Finset (Fin n) → Po K n := fun J => (∏ m ∈ Aᶜ \ J, X m) *
    if #J ≤ #A + 2 then ev c (PowerSeries.coeff (#A + 2 - #J) (M c J * EX K A)) else 0 with hg
  have hsum : ∑ J ∈ Aᶜ.powerset, g J = 0 := by
    have h := cutoff c 0 A (#A + 2) le_rfl
    rw [coeff_L] at h
    have h1 : ∀ J ∈ Aᶜ.powerset, (zc 0 J * if #J ≤ #A + 2 then ev c (PowerSeries.coeff (#A + 2 - #J) (M c J * EX K A)) else 0)
        = (∏ m ∈ A, (X m : Po K n)) * g J := by
      intro J hJ
      have hJ' := mem_powerset.1 hJ
      have h2 : Jᶜ = A ∪ (Aᶜ \ J) := by
        ext x; have := @hJ' x
        simp only [mem_compl, mem_union, mem_sdiff] at this ⊢; tauto
      have h3 : Disjoint A (Aᶜ \ J) := by
        rw [disjoint_left]; intro x hx h4; exact mem_compl.1 (mem_sdiff.1 h4).1 hx
      rw [zc, h2, prod_union h3, hg]; simp only [map_zero, add_zero]; ring
    rw [sum_congr rfl h1, ← mul_sum] at h
    exact (mul_eq_zero.1 h).resolve_left (prod_ne_zero_iff.2 fun i _ => X_ne_zero i)
  have hone : ∀ i ∈ Aᶜ, g {i} = (∏ m ∈ Aᶜ.erase i, X m) * D c i ((A.toList.map fun p => D c i - D c p).prod (V K n)) := by
    intro i _
    rw [hg]
    simp only [card_singleton, sdiff_singleton_eq_erase]
    rw [ite_eq_left (by omega), coeff_single_EX c i A _ (by omega), show #A + 2 - 1 - #A = 1 by omega, pow_one, ev_X_mul,
      ev_apply, act_prod_sub]
  have hsplit : ∑ i ∈ Aᶜ, (∏ m ∈ Aᶜ.erase i, X m) * D c i ((A.toList.map fun p => D c i - D c p).prod (V K n)) =
      -∑ J ∈ Aᶜ.powerset, if #J = 1 then 0 else g J := by
    rw [← sum_congr rfl hone, ← sum_card_one, eq_neg_iff_add_eq_zero, ← sum_add_distrib]
    exact (sum_congr rfl fun J _ => by split_ifs <;> simp).trans hsum
  rw [hsplit]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun J hJ => ?_)
  split_ifs with h1
  · exact Submodule.zero_mem _
  rw [hg]; simp only
  rcases Nat.lt_or_ge #J 2 with h2 | h2
  · have : J = ∅ := card_eq_zero.1 (by omega)
    subst this; simp [M_empty]
  split_ifs with h3
  swap
  · simp
  set Q := PowerSeries.coeff (#A + 2 - #J) (M c J * EX K A) with hQ
  have hQs : Q = ∑ v ∈ Q.support, C (Q.coeff v) * monomial v 1 := by
    conv_lhs => rw [← support_sum_monomial_coeff Q]
    exact sum_congr rfl fun v _ => by rw [C_mul_monomial, mul_one]
  rw [hQs, map_sum, mul_sum]
  refine Submodule.sum_mem _ fun v hv => ?_
  rw [← smul_eq_C_mul, map_smul, mul_smul_comm]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨J, v, mem_powerset.1 hJ, h2, ?_, ?_, ?_⟩)
  · have := (cf_support c J A _ v (mem_support_iff.1 hv)).1
    omega
  · intro i hi
    exact (cf_support c J A _ v (mem_support_iff.1 hv)).2 (Finsupp.mem_support_iff.2 hi)
  · rw [ev_apply, act_monomial]

end Dunkl
end C7Rec
