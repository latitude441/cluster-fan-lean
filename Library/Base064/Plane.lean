/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base064.Basic
public import Library.Base016.Glue
public import Library.Base008.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F64.Plane

open F1 F16 F18 F39 F59

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section PlaneHelpers

/-- The multiples `k (2π/N)`, `k < N`, are pairwise different angles. -/
private theorem pl_angle_injOn (N : ℕ) (hN : 0 < N) {k k' : ℕ} (hk : k < N) (hk' : k' < N)
    (h : (((k : ℝ) * (2 * Real.pi / N) : ℝ) : Real.Angle) = (((k' : ℝ) * (2 * Real.pi / N) : ℝ) : Real.Angle)) :
    k = k' := by
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hm' : (k : ℝ) - k' = N * m := by
    field_simp at hm
    linarith
  have hz : (k : ℤ) - k' = N * m := by exact_mod_cast hm'
  have hkz : (k : ℤ) < N := by exact_mod_cast hk
  have hkz' : (k' : ℤ) < N := by exact_mod_cast hk'
  have hNz : (0 : ℤ) < N := by exact_mod_cast hN
  rcases lt_trichotomy m 0 with hm0 | hm0 | hm0
  · have : (N : ℤ) * m ≤ -N := by nlinarith
    omega
  · subst hm0; omega
  · have : (N : ℤ) ≤ N * m := by nlinarith
    omega

private theorem pl_angle_core (D : Finset Real.Angle) (h0 : (0 : Real.Angle) ∈ D)
    (hcl : ∀ x ∈ D, ∀ y ∈ D, (2 : ℤ) • x - y ∈ D) :
    ∃ N : ℕ, 0 < N ∧ ∀ x : Real.Angle,
      x ∈ D ↔ ∃ k < N, (((k : ℝ) * (2 * Real.pi / N) : ℝ) : Real.Angle) = x := by
  classical
  have hneg : ∀ y ∈ D, -y ∈ D := fun y hy => by simpa using hcl 0 h0 y hy
  have hcl' : ∀ r s : ℝ, ((r : ℝ) : Real.Angle) ∈ D → ((s : ℝ) : Real.Angle) ∈ D →
      (((2 * s - r : ℝ)) : Real.Angle) ∈ D := by
    intro r s hr hs
    have e : (2 * s - r : ℝ) = s + s - r := by ring
    rw [e, Real.Angle.coe_sub, Real.Angle.coe_add, ← two_zsmul]
    exact hcl _ hs _ hr
  by_cases hP : ∃ x ∈ D, 0 < x.toReal
  · obtain ⟨δ, hδF, hδmin⟩ := (D.filter (fun x => 0 < x.toReal)).exists_min_image Real.Angle.toReal
      (by obtain ⟨x, hx, hx'⟩ := hP; exact ⟨x, Finset.mem_filter.2 ⟨hx, hx'⟩⟩)
    rw [Finset.mem_filter] at hδF
    obtain ⟨hδD, hdpos⟩ := hδF
    set d := δ.toReal with hd
    have hdpi : d ≤ Real.pi := Real.Angle.toReal_le_pi δ
    have hδ : ((d : ℝ) : Real.Angle) = δ := Real.Angle.coe_toReal δ
    have hM : ∀ r : ℝ, 0 < r → r < d → ((r : ℝ) : Real.Angle) ∉ D := by
      intro r hr0 hrd hrD
      have hr : ((r : ℝ) : Real.Angle).toReal = r :=
        Real.Angle.toReal_coe_eq_self_iff.2 ⟨by linarith [Real.pi_pos], by linarith⟩
      have := hδmin _ (Finset.mem_filter.2 ⟨hrD, by rw [hr]; exact hr0⟩)
      rw [hr] at this
      linarith
    have hmulN : ∀ n : ℕ, (((n : ℝ) * d : ℝ) : Real.Angle) ∈ D ∧
        ((((n : ℝ) + 1) * d : ℝ) : Real.Angle) ∈ D := by
      intro n
      induction n with
      | zero => exact ⟨by simpa using h0, by simpa [hδ] using hδD⟩
      | succ n ih =>
        refine ⟨by push_cast; exact ih.2, ?_⟩
        have e : (((n + 1 : ℕ) : ℝ) + 1) * d = 2 * (((n : ℝ) + 1) * d) - (n : ℝ) * d := by push_cast; ring
        rw [e]
        exact hcl' _ _ ih.1 ih.2
    have hmulZ : ∀ j : ℤ, (((j : ℝ) * d : ℝ) : Real.Angle) ∈ D := by
      intro j
      obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
      · rw [Int.cast_natCast]; exact (hmulN n).1
      · have e : (((-(n : ℤ) : ℤ) : ℝ) * d) = -((n : ℝ) * d) := by push_cast; ring
        rw [e, Real.Angle.coe_neg]
        exact hneg _ (hmulN n).1
    -- N with N d = 2π
    set N := ⌈2 * Real.pi / d⌉₊ with hNdef
    have hq : 0 < 2 * Real.pi / d := by positivity
    have hN1 : 2 * Real.pi / d ≤ N := Nat.le_ceil _
    have hN2 : (N : ℝ) < 2 * Real.pi / d + 1 := Nat.ceil_lt_add_one hq.le
    have hNpos : 0 < N := by
      have : (0 : ℝ) < N := lt_of_lt_of_le hq hN1
      exact_mod_cast this
    have hNd1 : 2 * Real.pi ≤ N * d := by
      have := mul_le_mul_of_nonneg_right hN1 hdpos.le
      rwa [div_mul_cancel₀ _ hdpos.ne'] at this
    have hNd2 : (N : ℝ) * d < 2 * Real.pi + d := by
      have := mul_lt_mul_of_pos_right hN2 hdpos
      rwa [add_mul, div_mul_cancel₀ _ hdpos.ne', one_mul] at this
    have hNd : (N : ℝ) * d = 2 * Real.pi := by
      by_contra hne
      have hlt : 2 * Real.pi < N * d := lt_of_le_of_ne hNd1 (Ne.symm hne)
      apply hM (N * d - 2 * Real.pi) (by linarith) (by linarith)
      rw [Real.Angle.coe_sub, Real.Angle.coe_two_pi, sub_zero]
      have := hmulZ N
      rwa [Int.cast_natCast] at this
    have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hNpos.ne'
    have hdN : d = 2 * Real.pi / N := by field_simp; linarith
    refine ⟨N, hNpos, fun x => ⟨fun hx => ?_, ?_⟩⟩
    · -- x is an integer multiple of d
      have hm : ∃ m : ℤ, (((m : ℝ) * d : ℝ) : Real.Angle) = x := by
        set r := x.toReal with hr
        have hxr : ((r : ℝ) : Real.Angle) = x := Real.Angle.coe_toReal x
        set j := ⌊r / (2 * d)⌋ with hj
        have h2d : 0 < 2 * d := by positivity
        have hj1 : (j : ℝ) ≤ r / (2 * d) := Int.floor_le _
        have hj2 : r / (2 * d) < j + 1 := Int.lt_floor_add_one _
        have hs0 : 0 ≤ r - 2 * j * d := by
          have := mul_le_mul_of_nonneg_right hj1 h2d.le
          rw [div_mul_cancel₀ _ h2d.ne'] at this
          linarith
        have hs2 : r - 2 * j * d < 2 * d := by
          have := mul_lt_mul_of_pos_right hj2 h2d
          rw [div_mul_cancel₀ _ h2d.ne'] at this
          linarith
        have hsD : (((r - 2 * j * d : ℝ)) : Real.Angle) ∈ D := by
          have e : r - 2 * j * d = 2 * (((-j : ℤ) : ℝ) * d) - (-r) := by push_cast; ring
          rw [e]
          refine hcl' _ _ ?_ (hmulZ _)
          rw [Real.Angle.coe_neg, hxr]
          exact hneg _ hx
        rcases lt_trichotomy (r - 2 * j * d) d with hlt | heq | hgt
        · rcases hs0.lt_or_eq with hpos | hzero
          · exact absurd hsD (hM _ hpos hlt)
          · refine ⟨2 * j, ?_⟩
            rw [← hxr]
            congr 1
            push_cast
            linarith
        · refine ⟨2 * j + 1, ?_⟩
          rw [← hxr]
          congr 1
          push_cast
          linarith
        · exfalso
          apply hM (2 * d - (r - 2 * j * d)) (by linarith) (by linarith)
          refine hcl' _ _ hsD ?_
          rw [hδ]
          exact hδD
      obtain ⟨m, hmx⟩ := hm
      have hNz : (0 : ℤ) < N := by exact_mod_cast hNpos
      refine ⟨(m % (N : ℤ)).toNat, ?_, ?_⟩
      · have h1 := Int.emod_lt_of_pos m hNz
        have h2 := Int.emod_nonneg m hNz.ne'
        omega
      · have hk : (((m % (N : ℤ)).toNat : ℕ) : ℤ) = m % N := Int.toNat_of_nonneg (Int.emod_nonneg m hNz.ne')
        have hkR : (((m % (N : ℤ)).toNat : ℕ) : ℝ) = ((m % (N : ℤ) : ℤ) : ℝ) := by exact_mod_cast hk
        have hdiv : ((m % (N : ℤ) : ℤ) : ℝ) + ((m / (N : ℤ) : ℤ) : ℝ) * N = m := by
          exact_mod_cast Int.emod_add_ediv_mul m N
        rw [← hmx, hkR, ← hdN]
        apply Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨-(m / (N : ℤ)), ?_⟩
        push_cast
        rw [← hNd]
        linear_combination d * hdiv
    · rintro ⟨k, -, rfl⟩
      rw [← hdN]
      have := hmulZ k
      rwa [Int.cast_natCast] at this
  · simp only [not_exists, not_and, not_lt] at hP
    have hD0 : ∀ x ∈ D, x = 0 := by
      intro x hx
      by_contra hx0
      have hne : x.toReal ≠ 0 := fun h => hx0 (Real.Angle.toReal_eq_zero_iff.1 h)
      have hlt : x.toReal < 0 := lt_of_le_of_ne (hP x hx) hne
      have hgt := Real.Angle.neg_pi_lt_toReal x
      have hnx : ((-x.toReal : ℝ) : Real.Angle) = -x := by
        rw [Real.Angle.coe_neg, Real.Angle.coe_toReal]
      have hnr : ((-x.toReal : ℝ) : Real.Angle).toReal = -x.toReal :=
        Real.Angle.toReal_coe_eq_self_iff.2 ⟨by linarith, by linarith⟩
      have := hP _ (hneg x hx)
      rw [← hnx, hnr] at this
      linarith
    refine ⟨1, one_pos, fun x => ⟨fun hx => ⟨0, one_pos, ?_⟩, ?_⟩⟩
    · rw [hD0 x hx]; simp
    · rintro ⟨k, hk, rfl⟩
      obtain rfl : k = 0 := by omega
      simpa using h0

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]

/-- The Kähler form against the (negated) reflection of `b` in `ℝ a`. -/
private theorem pl_kahler_refl (o : Orientation ℝ E (Fin 2)) (a b : E) (ha : a ≠ 0) :
    o.kahler a (b - (2 * @inner ℝ E _ a b / @inner ℝ E _ a a) • a) =
      -(starRingEnd ℂ) (o.kahler a b) := by
  have hn : (‖a‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 ha
  rw [map_sub, map_smul, o.kahler_apply_self, real_inner_self_eq_norm_sq, Complex.real_smul]
  have e : ((2 * @inner ℝ E _ a b / ‖a‖ ^ 2 : ℝ) : ℂ) * (‖a‖ : ℂ) ^ 2 = ((2 * @inner ℝ E _ a b : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1
    field_simp
  rw [e]
  apply Complex.ext
  · simp [o.kahler_apply_apply]
    ring
  · simp [o.kahler_apply_apply]

/-- Doubled angles: the (negated) reflection in `ℝ a` sends the doubled angle `y` to `2 φ(a) - y`. -/
private theorem pl_phi_refl (o : Orientation ℝ E (Fin 2)) {a0 a b : E} (ha0 : a0 ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (hb' : b - (2 * @inner ℝ E _ a b / @inner ℝ E _ a a) • a ≠ 0) :
    (2 : ℤ) • o.oangle a0 (b - (2 * @inner ℝ E _ a b / @inner ℝ E _ a a) • a) =
      (2 : ℤ) • ((2 : ℤ) • o.oangle a0 a) - (2 : ℤ) • o.oangle a0 b := by
  have h1 := o.oangle_add ha0 ha hb'
  have h2 := o.oangle_add ha0 ha hb
  have hk : (starRingEnd ℂ) (o.kahler a b) ≠ 0 := by
    simpa using o.kahler_ne_zero ha hb
  have h3 : o.oangle a (b - (2 * @inner ℝ E _ a b / @inner ℝ E _ a a) • a) = -o.oangle a b + Real.pi := by
    simp only [Orientation.oangle]
    rw [pl_kahler_refl o a b ha, Complex.arg_neg_coe_angle hk, Complex.arg_conj_coe_angle]
  rw [← h1, ← h2, h3, smul_add, smul_add, smul_add, smul_neg, Real.Angle.two_zsmul_coe_pi]
  abel

end PlaneHelpers

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- L a finite set of lines of a
2-dimensional real inner product space, closed under the reflections in its members, |L| >= 1.  Stmt: L is the orbit of one
line under the rotations by pi/|L|": `R` a finite nonempty set of nonzero vectors of an oriented Euclidean plane, closed under
the reflections `b ↦ b - (2 ⟪a, b⟫ / ⟪a, a⟫) a` in its members; `L` = its set of lines `ℝ a`, `q = |L|`.  Then `L` is the set of
the `q` lines `ℝ (rotation (k π / q) v)`, `k < q`, for one nonzero `v`. -/
theorem plane_lines {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
    (o : Orientation ℝ E (Fin 2)) (R : Finset E) (hR0 : ∀ a ∈ R, a ≠ 0)
    (hrefl : ∀ a ∈ R, ∀ b ∈ R, b - (2 * @inner ℝ E _ a b / @inner ℝ E _ a a) • a ∈ R) (hne : R.Nonempty) :
    ∃ v : E, v ≠ 0 ∧
      R.image (fun a => Submodule.span ℝ {a}) =
        (Finset.range (R.image (fun a => Submodule.span ℝ {a})).card).image fun k : ℕ =>
          Submodule.span ℝ {(o.rotation (Real.Angle.coe
            ((k : ℝ) * Real.pi / ((R.image (fun a => Submodule.span ℝ {a})).card : ℝ))) v)} := by
  obtain ⟨a0, ha0R⟩ := hne
  have ha0 : a0 ≠ 0 := hR0 a0 ha0R
  -- doubled angles measured from `a0`
  have h0 : (0 : Real.Angle) ∈ R.image (fun b => (2 : ℤ) • o.oangle a0 b) :=
    Finset.mem_image.2 ⟨a0, ha0R, by simp⟩
  have hcl : ∀ x ∈ R.image (fun b => (2 : ℤ) • o.oangle a0 b),
      ∀ y ∈ R.image (fun b => (2 : ℤ) • o.oangle a0 b),
        (2 : ℤ) • x - y ∈ R.image (fun b => (2 : ℤ) • o.oangle a0 b) := by
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    refine Finset.mem_image.2 ⟨_, hrefl a ha b hb, ?_⟩
    exact pl_phi_refl o ha0 (hR0 a ha) (hR0 b hb) (hR0 _ (hrefl a ha b hb))
  obtain ⟨N, hNpos, hD⟩ := pl_angle_core _ h0 hcl
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hrot0 : ∀ θ : Real.Angle, o.rotation θ a0 ≠ 0 := fun θ => by simpa using ha0
  have hphi : ∀ k : ℕ, (2 : ℤ) • o.oangle a0 (o.rotation (Real.Angle.coe ((k : ℝ) * Real.pi / (N : ℝ))) a0) =
      (((k : ℝ) * (2 * Real.pi / N) : ℝ) : Real.Angle) := by
    intro k
    rw [o.oangle_rotation_self_right ha0, ← Real.Angle.coe_zsmul]
    congr 1
    simp only [zsmul_eq_mul]
    push_cast
    ring
  have hline : ∀ b c : E, b ≠ 0 → c ≠ 0 →
      ((2 : ℤ) • o.oangle a0 b = (2 : ℤ) • o.oangle a0 c ↔ Submodule.span ℝ {b} = Submodule.span ℝ {c}) :=
    fun b c hb hc => o.two_zsmul_oangle_right_iff_span_eq ha0 hb hc
  have hL : R.image (fun a => Submodule.span ℝ {a}) =
      (Finset.range N).image fun k : ℕ =>
        Submodule.span ℝ {(o.rotation (Real.Angle.coe ((k : ℝ) * Real.pi / (N : ℝ))) a0)} := by
    ext ℓ
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨k, hk, hfk⟩ := (hD _).1 (Finset.mem_image.2 ⟨b, hb, rfl⟩)
      refine ⟨k, hk, ((hline _ _ (hrot0 _) (hR0 b hb)).1 ?_)⟩
      rw [hphi, hfk]
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨b, hb, hbk⟩ := Finset.mem_image.1 ((hD _).2 ⟨k, hk, rfl⟩)
      refine ⟨b, hb, (hline _ _ (hR0 b hb) (hrot0 _)).1 ?_⟩
      rw [hphi, hbk]
  have hinj : Set.InjOn (fun k : ℕ =>
      Submodule.span ℝ {(o.rotation (Real.Angle.coe ((k : ℝ) * Real.pi / (N : ℝ))) a0)})
      (Finset.range N : Set ℕ) := by
    intro k hk k' hk' hkk
    simp only [Finset.coe_range, Set.mem_Iio] at hk hk'
    have := (hline _ _ (hrot0 _) (hrot0 _)).2 hkk
    rw [hphi, hphi] at this
    exact pl_angle_injOn N hNpos hk hk' this
  have hcard : (R.image (fun a => Submodule.span ℝ {a})).card = N := by
    rw [hL, Finset.card_image_of_injOn hinj, Finset.card_range]
  refine ⟨a0, ha0, ?_⟩
  rw [hcard]
  exact hL

end Exports

end F64.Plane
