/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base064.PlaneRoots
public import Library.Base016.Glue
public import Library.Base008.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F64.SimplePlane

open F1 F16 F18 F39 F59

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section SPGeneric

/-! ### Generic plane trigonometry (no Coxeter data) -/

/-- Reduce an integer multiple of `π / q` modulo `q`, up to a sign. -/
private lemma sp_wrap (q : ℕ) (hq : 0 < q) (x : ℝ) (n : ℤ) :
    ∃ k : ℕ, k < q ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      Real.cos (x + n * Real.pi / q) = s * Real.cos (x + k * Real.pi / q) ∧
      Real.sin (x + n * Real.pi / q) = s * Real.sin (x + k * Real.pi / q) := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  refine ⟨(n % (q : ℤ)).toNat, ?_, (-1 : ℝ) ^ (n / (q : ℤ)), ?_, ?_⟩
  · have h1 := Int.emod_lt_of_pos n hq'
    have h2 := Int.emod_nonneg n hq'.ne'
    omega
  · rcases Int.even_or_odd (n / (q : ℤ)) with h | h
    · exact Or.inl h.neg_one_zpow
    · exact Or.inr h.neg_one_zpow
  · have hk : (((n % (q : ℤ)).toNat : ℕ) : ℝ) = ((n % (q : ℤ) : ℤ) : ℝ) := by
      have := Int.toNat_of_nonneg (Int.emod_nonneg n hq'.ne')
      exact_mod_cast this
    have hn : (n : ℝ) = ((n % (q : ℤ) : ℤ) : ℝ) + (q : ℝ) * ((n / (q : ℤ) : ℤ) : ℝ) := by
      have := (Int.emod_add_mul_ediv n q).symm
      exact_mod_cast this
    have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have hang : x + n * Real.pi / q =
        (x + ((n % (q : ℤ)).toNat : ℕ) * Real.pi / q) + ((n / (q : ℤ) : ℤ) : ℝ) * Real.pi := by
      rw [hk, hn]; field_simp; ring
    rw [hang, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi]
    exact ⟨rfl, rfl⟩

/-- Reduce an integer multiple of `π / q` modulo `2 q`. -/
private lemma sp_wrap2 (q : ℕ) (hq : 0 < q) (n : ℤ) :
    ∃ j : ℤ, 0 ≤ j ∧ j < 2 * q ∧ Real.cos (n * Real.pi / q) = Real.cos (j * Real.pi / q) ∧
      Real.sin (n * Real.pi / q) = Real.sin (j * Real.pi / q) := by
  have hq' : (0 : ℤ) < 2 * q := by
    have : (0 : ℤ) < q := by exact_mod_cast hq
    omega
  refine ⟨n % (2 * q), Int.emod_nonneg n hq'.ne', Int.emod_lt_of_pos n hq', ?_⟩
  have hn : (n : ℝ) = ((n % (2 * (q : ℤ)) : ℤ) : ℝ) + 2 * (q : ℝ) * ((n / (2 * (q : ℤ)) : ℤ) : ℝ) := by
    have := (Int.emod_add_mul_ediv n (2 * q)).symm
    exact_mod_cast this
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hang : n * Real.pi / q = ((n % (2 * (q : ℤ)) : ℤ) : ℝ) * Real.pi / q +
      ((n / (2 * (q : ℤ)) : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hn]; field_simp; try ring
  rw [hang, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  exact ⟨rfl, rfl⟩

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma sp_desc_int (p : E → Prop) (e₁ e₂ : E) (a₀ : ℝ) (q : ℕ) (hq : 0 < q)
    (h : ∀ β : E, p β ↔ ∃ k : ℕ, k < q ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      β = s • (Real.cos (a₀ + k * Real.pi / q) • e₁ + Real.sin (a₀ + k * Real.pi / q) • e₂)) (β : E) :
    p β ↔ ∃ n : ℤ, β = Real.cos (a₀ + n * Real.pi / q) • e₁ + Real.sin (a₀ + n * Real.pi / q) • e₂ := by
  rw [h]
  constructor
  · rintro ⟨k, -, s, hs | hs, rfl⟩
    · refine ⟨k, ?_⟩
      rw [hs, one_smul, Int.cast_natCast]
    · refine ⟨(k : ℤ) + q, ?_⟩
      have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      have hang : a₀ + (((k : ℤ) + q : ℤ) : ℝ) * Real.pi / q = (a₀ + k * Real.pi / q) + Real.pi := by
        push_cast; field_simp; ring
      rw [hang, Real.cos_add_pi, Real.sin_add_pi, hs]
      simp only [neg_smul, one_smul, neg_add]
  · rintro ⟨n, rfl⟩
    obtain ⟨k, hk, s, hs, hc, hsn⟩ := sp_wrap q hq a₀ n
    exact ⟨k, hk, s, hs, by rw [hc, hsn, smul_add, smul_smul, smul_smul]⟩

private lemma sp_rot (e₁ e₂ : E) (φ x : ℝ) :
    Real.cos (φ + x) • e₁ + Real.sin (φ + x) • e₂ =
      Real.cos x • (Real.cos φ • e₁ + Real.sin φ • e₂) +
        Real.sin x • (Real.cos (φ + Real.pi / 2) • e₁ + Real.sin (φ + Real.pi / 2) • e₂) := by
  rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_add, Real.sin_add]
  module

private lemma sp_desc_shift (p : E → Prop) (e₁ e₂ f₁ : E) (a₀ : ℝ) (q : ℕ) (hq : 0 < q) (na : ℤ)
    (hf₁ : f₁ = Real.cos (a₀ + na * Real.pi / q) • e₁ + Real.sin (a₀ + na * Real.pi / q) • e₂)
    (h : ∀ β : E, p β ↔
      ∃ n : ℤ, β = Real.cos (a₀ + n * Real.pi / q) • e₁ + Real.sin (a₀ + n * Real.pi / q) • e₂) (β : E) :
    p β ↔ ∃ n : ℤ, β = Real.cos (n * Real.pi / q) • f₁ + Real.sin (n * Real.pi / q) •
      (Real.cos (a₀ + na * Real.pi / q + Real.pi / 2) • e₁ +
        Real.sin (a₀ + na * Real.pi / q + Real.pi / 2) • e₂) := by
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [h, hf₁]
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨n - na, ?_⟩
    have hang : a₀ + n * Real.pi / q = a₀ + na * Real.pi / q + ((n - na : ℤ) : ℝ) * Real.pi / q := by
      push_cast; field_simp; ring
    conv_lhs => rw [hang, sp_rot]
  · rintro ⟨n, rfl⟩
    refine ⟨n + na, ?_⟩
    have hang : a₀ + ((n + na : ℤ) : ℝ) * Real.pi / q = a₀ + na * Real.pi / q + n * Real.pi / q := by
      push_cast; field_simp; ring
    conv_rhs => rw [hang, sp_rot]

private lemma sp_desc_flip (p : E → Prop) (f₁ f₂ : E) (q : ℕ)
    (h : ∀ β : E, p β ↔ ∃ n : ℤ, β = Real.cos (n * Real.pi / q) • f₁ + Real.sin (n * Real.pi / q) • f₂)
    (β : E) :
    p β ↔ ∃ n : ℤ, β = Real.cos (n * Real.pi / q) • f₁ + Real.sin (n * Real.pi / q) • (-f₂) := by
  rw [h]
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨-n, ?_⟩
    have hang : ((-n : ℤ) : ℝ) * Real.pi / q = -(n * Real.pi / q) := by push_cast; ring
    simp only [hang, Real.cos_neg, Real.sin_neg, smul_neg, neg_smul, neg_neg]
  · rintro ⟨n, rfl⟩
    refine ⟨-n, ?_⟩
    have hang : ((-n : ℤ) : ℝ) * Real.pi / q = -(n * Real.pi / q) := by push_cast; ring
    simp only [hang, Real.cos_neg, Real.sin_neg, smul_neg, neg_smul, neg_neg]

/-- The root lines: `q` of them. -/
private lemma sp_lines (G : LinearMap.BilinForm ℝ E) (p : E → Prop) (α f : E) (q : ℕ) (hq : 0 < q)
    (hαα : G α α = 1) (hff : G f f = 1) (hfα : G f α = 0) (hαf : G α f = 0)
    (hD : ∀ β : E, p β ↔ ∃ n : ℤ, β = Real.cos (n * Real.pi / q) • α + Real.sin (n * Real.pi / q) • f) :
    ((fun β => Submodule.span ℝ {β}) '' {β | p β}).ncard = q := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hS : (fun β => Submodule.span ℝ {β}) '' {β | p β} =
      (fun k : ℕ => Submodule.span ℝ {Real.cos (k * Real.pi / q) • α + Real.sin (k * Real.pi / q) • f}) ''
        ((Finset.range q : Finset ℕ) : Set ℕ) := by
    ext L
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio]
    constructor
    · rintro ⟨β, hβ, rfl⟩
      obtain ⟨n, rfl⟩ := (hD β).1 hβ
      obtain ⟨k, hk, s, hs, hc, hsn⟩ := sp_wrap q hq 0 n
      simp only [zero_add] at hc hsn
      refine ⟨k, hk, ?_⟩
      have hs0 : IsUnit s := by
        rcases hs with rfl | rfl
        · exact isUnit_one
        · exact isUnit_one.neg
      rw [hc, hsn, ← smul_smul, ← smul_smul, ← smul_add, Submodule.span_singleton_smul_eq hs0]
    · rintro ⟨k, -, rfl⟩
      exact ⟨_, (hD _).2 ⟨k, by rw [Int.cast_natCast]⟩, rfl⟩
  rw [hS, Set.InjOn.ncard_image, Set.ncard_coe_finset, Finset.card_range]
  intro j hj k hk hjk
  simp only [Finset.coe_range, Set.mem_Iio] at hj hk
  have hmem : Real.cos (j * Real.pi / q) • α + Real.sin (j * Real.pi / q) • f ∈
      Submodule.span ℝ {Real.cos (k * Real.pi / q) • α + Real.sin (k * Real.pi / q) • f} := by
    simp only at hjk
    rw [← hjk]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hmem
  have e1 := congrArg (fun v => G v α) ha
  have e2 := congrArg (fun v => G v f) ha
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hαα, hff, hfα,
    hαf] at e1 e2
  have hsin : Real.sin (j * Real.pi / q - k * Real.pi / q) = 0 := by
    rw [Real.sin_sub]
    linear_combination (Real.sin (k * Real.pi / q)) * e1 - (Real.cos (k * Real.pi / q)) * e2
  have hjr : (j : ℝ) < q := by exact_mod_cast hj
  have hkr : (k : ℝ) < q := by exact_mod_cast hk
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hdiff : j * Real.pi / q - k * Real.pi / q = ((j : ℝ) - k) * Real.pi / q := by ring
  rw [hdiff] at hsin
  have hpi := Real.pi_pos
  have hlo : -Real.pi < ((j : ℝ) - k) * Real.pi / q := by
    rw [lt_div_iff₀ hqr]; nlinarith
  have hhi : ((j : ℝ) - k) * Real.pi / q < Real.pi := by
    rw [div_lt_iff₀ hqr]; nlinarith
  have h0 := (Real.sin_eq_zero_iff_of_lt_of_lt hlo hhi).1 hsin
  have h1 : ((j : ℝ) - k) * Real.pi = 0 := by
    rcases div_eq_zero_iff.1 h0 with h | h
    · exact h
    · exact absurd h hqr.ne'
  have h2 : (j : ℝ) - k = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd h Real.pi_ne_zero
  have h3 : (j : ℝ) = k := by linarith
  exact_mod_cast h3

end SPGeneric

section SPCox

/-! ### The Coxeter half: coordinates, the frame of the plane, the cone argument -/

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

private lemma sp_alpha_nonneg (t i : B) : 0 ≤ (F16.simpleRoot t : B →₀ ℝ) i := by
  classical
  unfold F16.simpleRoot
  rw [Finsupp.single_apply]
  split_ifs <;> norm_num

/-- the coordinates of a positive root of `P` are nonnegative. -/
private lemma sp_part_a (cs : CoxeterSystem M W) (t : B) (r : B →₀ ℝ) (hr : r ∈ F16.positiveRoots cs)
    (hrt : r t = 0) :
    ∀ β ∈ F16.positiveRoots cs, β ∈ Submodule.span ℝ {F16.simpleRoot t, r} →
        ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ β = x • F16.simpleRoot t + y • r := by
  classical
  intro β hβ hβP
  obtain ⟨x, y, hxy⟩ := Submodule.mem_span_pair.1 hβP
  have hr0 : r ≠ 0 := F16.Glue.root_ne_zero cs hr.1
  obtain ⟨j, hj⟩ : ∃ j, r j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hr0 (Finsupp.ext h)
  have hjpos : 0 < r j := lt_of_le_of_ne (hr.2 j) (Ne.symm hj)
  have hjt : j ≠ t := by
    rintro rfl
    exact hj hrt
  have hαj : (F16.simpleRoot t : B →₀ ℝ) j = 0 := by
    unfold F16.simpleRoot
    rw [Finsupp.single_apply]
    split_ifs with h
    · exact absurd h.symm hjt
    · rfl
  have hβt : β t = x := by
    rw [← hxy, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, F16.Glue.simpleRoot_apply_self, hrt,
      smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero]
  have hβj : β j = y * r j := by
    rw [← hxy, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, hαj, smul_eq_mul, smul_eq_mul, mul_zero,
      zero_add]
  refine ⟨x, y, ?_, ?_, hxy.symm⟩
  · rw [← hβt]
    exact hβ.2 t
  · by_contra hy
    push_neg at hy
    have := hβ.2 j
    rw [hβj] at this
    nlinarith

/-- The root reflection `s_r` acts as `v ↦ v - 2 B(r, v) r`. -/
private lemma sp_rootRefl_apply (cs : CoxeterSystem M W) {r : B →₀ ℝ} (hr : r ∈ F16.roots cs) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (F16.rootRefl cs r) v =
      v - (2 * F16.CoxeterMatrix.geometricForm M r v) • r := by
  have hex : ∃ x, F16.IsRootReflection cs r x := by
    obtain ⟨w, i, hwi⟩ := hr
    exact ⟨w * cs.simple i * w⁻¹, w, i, hwi, rfl⟩
  obtain ⟨w, i, hwi, heq⟩ := Classical.epsilon_spec hex
  unfold F16.rootRefl
  rw [heq, F16.Glue.geometricRepresentation_conj_apply, hwi]

/-- The frame of `P`: the roots of `P` are the `cos (n π / q) α_t +
sin (n π / q) f`, `n ∈ ℤ` (from `plane_lines_roots`). -/
private lemma sp_frame [Finite W] (cs : CoxeterSystem M W) (t : B) (r : B →₀ ℝ)
    (hr : r ∈ F16.positiveRoots cs) (hrt : r t = 0) :
    ∃ (f : B →₀ ℝ) (q : ℕ), 2 ≤ q ∧ F16.CoxeterMatrix.geometricForm M f f = 1 ∧
      F16.CoxeterMatrix.geometricForm M (F16.simpleRoot t) f = 0 ∧
      (∀ β, (β ∈ F16.roots cs ∧ β ∈ Submodule.span ℝ {F16.simpleRoot t, r}) ↔
        ∃ n : ℤ, β = Real.cos (n * Real.pi / q) • F16.simpleRoot t + Real.sin (n * Real.pi / q) • f) ∧
      0 < F16.CoxeterMatrix.geometricForm M r f := by
  have hα := F16.Glue.simpleRoot_mem_roots cs t
  have hr0 : r ≠ 0 := F16.Glue.root_ne_zero cs hr.1
  have hind : LinearIndependent ℝ ![F16.simpleRoot t, r] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h1 := congrArg (fun v => v t) hab
    simp only [Finsupp.add_apply, Finsupp.smul_apply, F16.Glue.simpleRoot_apply_self, hrt, smul_eq_mul, mul_one,
      mul_zero, add_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
    subst h1
    rw [zero_smul, zero_add, smul_eq_zero] at hab
    rcases hab with h | h
    · exact ⟨rfl, h⟩
    · exact absurd h hr0
  obtain ⟨e₁, e₂, a₀, q, hq, -, -, h11, h22, h12, hD⟩ :=
    F64.PlaneRoots.plane_lines_roots cs _ _ hα hr.1 hind
  have hq0 : 0 < q := by omega
  have h21 : F16.CoxeterMatrix.geometricForm M e₂ e₁ = 0 := by
    rw [F16.Glue.geometricForm_comm]; exact h12
  have hD1 := sp_desc_int (fun β => β ∈ F16.roots cs ∧ β ∈ Submodule.span ℝ {F16.simpleRoot t, r}) e₁ e₂ a₀ q
    hq0 hD
  have hαP : F16.simpleRoot t ∈ Submodule.span ℝ {F16.simpleRoot t, r} := Submodule.subset_span (by simp)
  have hrP : r ∈ Submodule.span ℝ {F16.simpleRoot t, r} := Submodule.subset_span (by simp)
  obtain ⟨na, hna⟩ := (hD1 _).1 ⟨hα, hαP⟩
  have hD2 := sp_desc_shift _ e₁ e₂ (F16.simpleRoot t) a₀ q hq0 na hna hD1
  have hform : ∀ (a b c d : ℝ), F16.CoxeterMatrix.geometricForm M (a • e₁ + b • e₂) (c • e₁ + d • e₂) =
      a * c + b * d := by
    intro a b c d
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h11, h22, h12, h21]
    ring
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : B →₀ ℝ, f₀ = Real.cos (a₀ + na * Real.pi / q + Real.pi / 2) • e₁ +
      Real.sin (a₀ + na * Real.pi / q + Real.pi / 2) • e₂ := ⟨_, rfl⟩
  rw [← hf₀] at hD2
  have hf₀f₀ : F16.CoxeterMatrix.geometricForm M f₀ f₀ = 1 := by
    rw [hf₀, hform]
    nlinarith [Real.sin_sq_add_cos_sq (a₀ + na * Real.pi / q + Real.pi / 2)]
  have hαf₀ : F16.CoxeterMatrix.geometricForm M (F16.simpleRoot t) f₀ = 0 := by
    rw [hna, hf₀, hform, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    ring
  obtain ⟨nr, hnr⟩ := (hD2 r).1 ⟨hr.1, hrP⟩
  have hGr : F16.CoxeterMatrix.geometricForm M r f₀ = Real.sin (nr * Real.pi / q) := by
    rw [hnr]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hαf₀, hf₀f₀]
    ring
  have hne : F16.CoxeterMatrix.geometricForm M r f₀ ≠ 0 := by
    intro h0
    rw [hGr] at h0
    have h1 := congrArg (fun v => v t) hnr
    simp only [Finsupp.add_apply, Finsupp.smul_apply, F16.Glue.simpleRoot_apply_self, hrt, smul_eq_mul, h0,
      mul_one, zero_mul, add_zero] at h1
    have hc : Real.cos (nr * Real.pi / q) = 0 := by linarith
    apply hr0
    rw [hnr, hc, h0, zero_smul, zero_smul, add_zero]
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine ⟨-f₀, q, hq, ?_, ?_, sp_desc_flip _ _ _ q hD2, ?_⟩
    · simp only [map_neg, LinearMap.neg_apply, neg_neg]
      exact hf₀f₀
    · simp only [map_neg, hαf₀, neg_zero]
    · simp only [map_neg]
      linarith
  · exact ⟨_, q, hq, hf₀f₀, hαf₀, hD2, hpos⟩

/-- The cone argument: `r = -cos (π / q) α_t + sin (π / q) f` (the angle of `α_t` and `r` is `π - π / q`). -/
private lemma sp_cone [Finite W] (cs : CoxeterSystem M W) (t : B) (r : B →₀ ℝ)
    (hr : r ∈ F16.positiveRoots cs) (hrt : r t = 0) (f : B →₀ ℝ) (q : ℕ) (hq : 2 ≤ q)
    (hff : F16.CoxeterMatrix.geometricForm M f f = 1)
    (haf : F16.CoxeterMatrix.geometricForm M (F16.simpleRoot t) f = 0)
    (hD : ∀ β, (β ∈ F16.roots cs ∧ β ∈ Submodule.span ℝ {F16.simpleRoot t, r}) ↔
        ∃ n : ℤ, β = Real.cos (n * Real.pi / q) • F16.simpleRoot t + Real.sin (n * Real.pi / q) • f)
    (hrf : 0 < F16.CoxeterMatrix.geometricForm M r f) :
    r = (-Real.cos (Real.pi / q)) • F16.simpleRoot t + Real.sin (Real.pi / q) • f := by
  have hαα : F16.CoxeterMatrix.geometricForm M (F16.simpleRoot t) (F16.simpleRoot t) = 1 :=
    F16.Glue.geometricForm_simpleRoot_self t
  have hfa : F16.CoxeterMatrix.geometricForm M f (F16.simpleRoot t) = 0 := by
    rw [F16.Glue.geometricForm_comm]; exact haf
  have hA := sp_part_a cs t r hr hrt
  have hq0 : 0 < q := by omega
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
  have hq2r : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hpi := Real.pi_pos
  have hrP : r ∈ Submodule.span ℝ {F16.simpleRoot t, r} := Submodule.subset_span (by simp)
  obtain ⟨n, hn⟩ := (hD r).1 ⟨hr.1, hrP⟩
  obtain ⟨j, hj0, hj2, hc, hs⟩ := sp_wrap2 q hq0 n
  rw [hc, hs] at hn
  have hGrf : F16.CoxeterMatrix.geometricForm M r f = Real.sin (j * Real.pi / q) := by
    rw [hn]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hff, haf]
    ring
  have hsj : 0 < Real.sin (j * Real.pi / q) := hGrf ▸ hrf
  have hj1 : 0 < j := by
    rcases lt_or_eq_of_le hj0 with h | h
    · exact h
    · rw [← h] at hsj
      simp at hsj
  have hjq : j < q := by
    by_contra h
    push_neg at h
    have hjr : (q : ℝ) ≤ j := by exact_mod_cast h
    have hj2r : (j : ℝ) < 2 * q := by exact_mod_cast hj2
    have h1 : Real.pi ≤ j * Real.pi / q := by
      rw [le_div_iff₀ hqr]; nlinarith
    have h2 : j * Real.pi / q - Real.pi ≤ Real.pi := by
      have : j * Real.pi / q < 2 * Real.pi := by
        rw [div_lt_iff₀ hqr]; nlinarith
      linarith
    have := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 h1) h2
    rw [Real.sin_sub_pi] at this
    linarith
  have hπq : 0 < Real.sin (Real.pi / q) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos hpi hqr) (by rw [div_lt_iff₀ hqr]; nlinarith)
  have hjeq : j = q - 1 := by
    by_contra hne
    have hlt : j + 1 < q := by omega
    have hjpos : (0 : ℝ) < j := by exact_mod_cast hj1
    have hlr : (j : ℝ) + 1 < q := by exact_mod_cast hlt
    have hψ0 : 0 < (j : ℝ) * Real.pi / q := div_pos (mul_pos hjpos hpi) hqr
    have hφψ : ((j + 1 : ℤ) : ℝ) * Real.pi / q = (j : ℝ) * Real.pi / q + Real.pi / q := by
      push_cast; ring
    have hφπ : ((j + 1 : ℤ) : ℝ) * Real.pi / q < Real.pi := by
      rw [div_lt_iff₀ hqr]; push_cast; nlinarith
    have hπq0 : 0 < Real.pi / q := div_pos hpi hqr
    have hsψ : 0 < Real.sin ((j : ℝ) * Real.pi / q) :=
      Real.sin_pos_of_pos_of_lt_pi hψ0 (by linarith)
    have hsφ : 0 < Real.sin (((j + 1 : ℤ) : ℝ) * Real.pi / q) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) hφπ
    have hsψφ : Real.sin ((j : ℝ) * Real.pi / q - ((j + 1 : ℤ) : ℝ) * Real.pi / q) < 0 := by
      rw [hφψ, show (j : ℝ) * Real.pi / q - ((j : ℝ) * Real.pi / q + Real.pi / q) = -(Real.pi / q) by ring,
        Real.sin_neg]
      linarith
    have hw := (hD (Real.cos (((j + 1 : ℤ) : ℝ) * Real.pi / q) • F16.simpleRoot t +
      Real.sin (((j + 1 : ℤ) : ℝ) * Real.pi / q) • f)).2 ⟨j + 1, rfl⟩
    rcases (F8.root_nonneg_or_nonpos cs _ hw.1).1 with hnn | hnp
    · obtain ⟨x, y, hx, hy, hxy⟩ := hA _ ⟨hw.1, hnn⟩ hw.2
      rw [hn] at hxy
      have e := congrArg (fun v => F16.CoxeterMatrix.geometricForm M v
        (Real.sin ((j : ℝ) * Real.pi / q) • F16.simpleRoot t - Real.cos ((j : ℝ) * Real.pi / q) • f)) hxy
      simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_eq_mul, hαα, hff, haf, hfa] at e
      have key : Real.sin ((j : ℝ) * Real.pi / q - ((j + 1 : ℤ) : ℝ) * Real.pi / q) =
          x * Real.sin ((j : ℝ) * Real.pi / q) := by
        rw [Real.sin_sub]
        linear_combination e
      nlinarith
    · have hnn' : F16.IsNonneg (-(Real.cos (((j + 1 : ℤ) : ℝ) * Real.pi / q) • F16.simpleRoot t +
          Real.sin (((j + 1 : ℤ) : ℝ) * Real.pi / q) • f)) := fun i => by
        have := hnp i
        rw [Finsupp.neg_apply]
        linarith
      have hroot := (F16.Glue.neg_mem_roots_iff cs _).2 hw.1
      obtain ⟨x, y, hx, hy, hxy⟩ := hA _ ⟨hroot, hnn'⟩ (Submodule.neg_mem _ hw.2)
      rw [hn] at hxy
      have e := congrArg (fun v => F16.CoxeterMatrix.geometricForm M v f) hxy
      simp only [map_add, map_neg, map_smul, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply,
        smul_eq_mul, hαα, hff, haf, hfa] at e
      nlinarith
  rw [hn, hjeq]
  have hang : (((q : ℤ) - 1 : ℤ) : ℝ) * Real.pi / q = Real.pi - Real.pi / q := by
    push_cast
    field_simp
  rw [hang, Real.cos_pi_sub, Real.sin_pi_sub]

end SPCox

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- Q : CoxFactor, t :  Stmt (a)-(d)": `t` a node, `r` a positive root with `r_t = 0`, `P = span (α_t, r)`, `q = |L(P)|` (the number of
root lines of `P`), `m = -<r, α_t^v> = -2 B(r, α_t)`.  (a) every positive root of `P` is `x α_t + y r` with `x, y ≥ 0`;
(b) `q ≥ 2`, `B(α_t, r) = -cos (π / q)` (the angle is `π - π/q`), `s_t s_r` has order `q`, `m = 0 ↔ q = 2`, `m = 1 ↔ q = 3`;
(c) `q` even: a positive multiple of `2 r + m α_t` (of `r + s_t r`) is a positive root (on the line `⊥ α_t`); (d) `q` odd:
`m < 2` and `(2 - m)^(-1/2) (α_t + r)` is a positive root (on the bisector). "t a node, C a component
of S - t, r* a positive root with support in C"; `r_t = 0` is "support in S - t", one component as a root's support is
connected. -/
theorem simple_plane [Finite W] (cs : CoxeterSystem M W) (t : B) (r : B →₀ ℝ) (hr : r ∈ F16.positiveRoots cs)
    (hrt : r t = 0) :
    (∀ β ∈ F16.positiveRoots cs, β ∈ Submodule.span ℝ {F16.simpleRoot t, r} →
        ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ β = x • F16.simpleRoot t + y • r) ∧
      2 ≤ ((fun β => Submodule.span ℝ {β}) ''
          {β | β ∈ F16.roots cs ∧ β ∈ Submodule.span ℝ {F16.simpleRoot t, r}}).ncard ∧
      F16.CoxeterMatrix.geometricForm M (F16.simpleRoot t) r =
        -Real.cos (Real.pi / ((fun β => Submodule.span ℝ {β}) ''
          {β | β ∈ F16.roots cs ∧ β ∈ Submodule.span ℝ {F16.simpleRoot t, r}}).ncard) ∧
      orderOf (cs.simple t * F16.rootRefl cs r) = ((fun β => Submodule.span ℝ {β}) ''
          {β | β ∈ F16.roots cs ∧ β ∈ Submodule.span ℝ {F16.simpleRoot t, r}}).ncard ∧
      (-(2 * F16.CoxeterMatrix.geometricForm M r (F16.simpleRoot t)) = 0 ↔ ((fun β => Submodule.span ℝ {β}) ''
          {β | β ∈ F16.roots cs ∧ β ∈ Submodule.span ℝ {F16.simpleRoot t, r}}).ncard = 2) ∧
      (-(2 * F16.CoxeterMatrix.geometricForm M r (F16.simpleRoot t)) = 1 ↔ ((fun β => Submodule.span ℝ {β}) ''
          {β | β ∈ F16.roots cs ∧ β ∈ Submodule.span ℝ {F16.simpleRoot t, r}}).ncard = 3) ∧
      (Even ((fun β => Submodule.span ℝ {β}) ''
          {β | β ∈ F16.roots cs ∧ β ∈ Submodule.span ℝ {F16.simpleRoot t, r}}).ncard →
        ∃ β ∈ F16.positiveRoots cs, ∃ c : ℝ, 0 < c ∧
          β = c • ((2 : ℝ) • r + (-(2 * F16.CoxeterMatrix.geometricForm M r (F16.simpleRoot t))) • F16.simpleRoot t)) ∧
      (Odd ((fun β => Submodule.span ℝ {β}) ''
          {β | β ∈ F16.roots cs ∧ β ∈ Submodule.span ℝ {F16.simpleRoot t, r}}).ncard →
        -(2 * F16.CoxeterMatrix.geometricForm M r (F16.simpleRoot t)) < 2 ∧
          (Real.sqrt (2 - -(2 * F16.CoxeterMatrix.geometricForm M r (F16.simpleRoot t))))⁻¹ •
            (F16.simpleRoot t + r) ∈ F16.positiveRoots cs) := by
  have hA := sp_part_a cs t r hr hrt
  obtain ⟨f, q, hq, hff, haf, hD, hrf⟩ := sp_frame cs t r hr hrt
  have hq0 : 0 < q := by omega
  have hαα : F16.CoxeterMatrix.geometricForm M (F16.simpleRoot t) (F16.simpleRoot t) = 1 :=
    F16.Glue.geometricForm_simpleRoot_self t
  have hfa : F16.CoxeterMatrix.geometricForm M f (F16.simpleRoot t) = 0 := by
    rw [F16.Glue.geometricForm_comm]; exact haf
  have hN : ((fun β => Submodule.span ℝ {β}) ''
      {β | β ∈ F16.roots cs ∧ β ∈ Submodule.span ℝ {F16.simpleRoot t, r}}).ncard = q :=
    sp_lines (F16.CoxeterMatrix.geometricForm M)
      (fun β => β ∈ F16.roots cs ∧ β ∈ Submodule.span ℝ {F16.simpleRoot t, r}) _ f q hq0 hαα hff hfa haf hD
  have hrr := sp_cone cs t r hr hrt f q hq hff haf hD hrf
  rw [hN]
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
  have hq2r : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hpi := Real.pi_pos
  have hπq0 : 0 < Real.pi / q := div_pos hpi hqr
  have hπq2 : Real.pi / q ≤ Real.pi / 2 := div_le_div_of_nonneg_left hpi.le two_pos hq2r
  have hs0 : 0 < Real.sin (Real.pi / q) := Real.sin_pos_of_pos_of_lt_pi hπq0 (by linarith)
  have hc0 : 0 ≤ Real.cos (Real.pi / q) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hπq2⟩
  have hc1 : Real.cos (Real.pi / q) < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) fun h => ?_
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1 h
    linarith
  have hGar : F16.CoxeterMatrix.geometricForm M (F16.simpleRoot t) r = -Real.cos (Real.pi / q) := by
    rw [hrr]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hαα, haf]
    ring
  have hm : -(2 * F16.CoxeterMatrix.geometricForm M r (F16.simpleRoot t)) = 2 * Real.cos (Real.pi / q) := by
    rw [F16.Glue.geometricForm_comm, hGar]; ring
  rw [hm]
  refine ⟨hA, hq, hGar, ?_, ?_, ?_, ?_, ?_⟩
  · -- the order of s_t s_r
    have hσr := sp_rootRefl_apply cs hr.1
    have hcs : Real.cos (Real.pi / q) ^ 2 + Real.sin (Real.pi / q) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have hcθ : Real.cos (2 * Real.pi / q) = 2 * Real.cos (Real.pi / q) ^ 2 - 1 := by
      rw [show 2 * Real.pi / q = 2 * (Real.pi / q) by ring, Real.cos_two_mul]
    have hsθ : Real.sin (2 * Real.pi / q) = 2 * Real.sin (Real.pi / q) * Real.cos (Real.pi / q) := by
      rw [show 2 * Real.pi / q = 2 * (Real.pi / q) by ring, Real.sin_two_mul]
    have step : ∀ a b : ℝ, F16.CoxeterSystem.geometricRepresentation cs (cs.simple t * F16.rootRefl cs r)
        (a • F16.simpleRoot t + b • f) =
        (a * Real.cos (2 * Real.pi / q) - b * Real.sin (2 * Real.pi / q)) • F16.simpleRoot t +
          (a * Real.sin (2 * Real.pi / q) + b * Real.cos (2 * Real.pi / q)) • f := by
      intro a b
      have e : F16.CoxeterSystem.geometricRepresentation cs (cs.simple t * F16.rootRefl cs r)
          (a • F16.simpleRoot t + b • f) =
          (-(a + 2 * (-(Real.cos (Real.pi / q)) * a + Real.sin (Real.pi / q) * b) * Real.cos (Real.pi / q))) •
              F16.simpleRoot t +
            (b - 2 * (-(Real.cos (Real.pi / q)) * a + Real.sin (Real.pi / q) * b) * Real.sin (Real.pi / q)) • f := by
        rw [F16.Glue.geometricRepresentation_mul_apply, hσr, F16.Glue.geometricRepresentation_simple_apply, hrr]
        simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
          smul_eq_mul, hαα, hff, haf, hfa]
        module
      rw [e, hcθ, hsθ]
      have h1 : -(a + 2 * (-(Real.cos (Real.pi / q)) * a + Real.sin (Real.pi / q) * b) * Real.cos (Real.pi / q)) =
          a * (2 * Real.cos (Real.pi / q) ^ 2 - 1) - b * (2 * Real.sin (Real.pi / q) * Real.cos (Real.pi / q)) := by
        ring
      have h2 : b - 2 * (-(Real.cos (Real.pi / q)) * a + Real.sin (Real.pi / q) * b) * Real.sin (Real.pi / q) =
          a * (2 * Real.sin (Real.pi / q) * Real.cos (Real.pi / q)) + b * (2 * Real.cos (Real.pi / q) ^ 2 - 1) := by
        linear_combination (-2 * b) * hcs
      rw [h1, h2]
    have hpow : ∀ k : ℕ, ∀ a b : ℝ, F16.CoxeterSystem.geometricRepresentation cs
        ((cs.simple t * F16.rootRefl cs r) ^ k) (a • F16.simpleRoot t + b • f) =
        (a * Real.cos (k * (2 * Real.pi / q)) - b * Real.sin (k * (2 * Real.pi / q))) • F16.simpleRoot t +
          (a * Real.sin (k * (2 * Real.pi / q)) + b * Real.cos (k * (2 * Real.pi / q))) • f := by
      intro k
      induction k with
      | zero =>
        intro a b
        simp [F16.Glue.geometricRepresentation_one_apply]
      | succ k ih =>
        intro a b
        rw [pow_succ, F16.Glue.geometricRepresentation_mul_apply, step, ih]
        rw [show ((k + 1 : ℕ) : ℝ) * (2 * Real.pi / q) = k * (2 * Real.pi / q) + 2 * Real.pi / q by push_cast; ring,
          Real.cos_add, Real.sin_add]
        module
    have hperp : ∀ k : ℕ, ∀ w : B →₀ ℝ, F16.CoxeterMatrix.geometricForm M (F16.simpleRoot t) w = 0 →
        F16.CoxeterMatrix.geometricForm M f w = 0 →
        F16.CoxeterSystem.geometricRepresentation cs ((cs.simple t * F16.rootRefl cs r) ^ k) w = w := by
      intro k w h1 h2
      have hrw : F16.CoxeterMatrix.geometricForm M r w = 0 := by
        rw [hrr]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h1, h2]
        ring
      have hg1 : F16.CoxeterSystem.geometricRepresentation cs (cs.simple t * F16.rootRefl cs r) w = w := by
        rw [F16.Glue.geometricRepresentation_mul_apply, hσr, hrw, mul_zero, zero_smul, sub_zero,
          F16.Glue.geometricRepresentation_simple_apply, h1, mul_zero, zero_smul, sub_zero]
      induction k with
      | zero => simp [F16.Glue.geometricRepresentation_one_apply]
      | succ k ih => rw [pow_succ, F16.Glue.geometricRepresentation_mul_apply, hg1, ih]
    rw [orderOf_eq_iff hq0]
    refine ⟨?_, ?_⟩
    · apply F16.Glue.geometricRepresentation_injective cs
      refine LinearMap.ext fun v => ?_
      rw [F16.Glue.geometricRepresentation_one_apply]
      obtain ⟨a, b, w, hw1, hw2, hv⟩ : ∃ (a b : ℝ) (w : B →₀ ℝ),
          F16.CoxeterMatrix.geometricForm M (F16.simpleRoot t) w = 0 ∧
          F16.CoxeterMatrix.geometricForm M f w = 0 ∧ v = a • F16.simpleRoot t + b • f + w := by
        refine ⟨F16.CoxeterMatrix.geometricForm M (F16.simpleRoot t) v, F16.CoxeterMatrix.geometricForm M f v,
          v - F16.CoxeterMatrix.geometricForm M (F16.simpleRoot t) v • F16.simpleRoot t -
            F16.CoxeterMatrix.geometricForm M f v • f, ?_, ?_, ?_⟩
        · simp [map_sub, map_smul, hαα, haf]
        · simp [map_sub, map_smul, hfa, hff]
        · abel
      subst hv
      have hθq : ((q : ℕ) : ℝ) * (2 * Real.pi / q) = 2 * Real.pi := by
        field_simp
      rw [map_add, hpow, hperp q w hw1 hw2, hθq, Real.cos_two_pi, Real.sin_two_pi]
      simp only [mul_one, mul_zero, sub_zero, zero_add]
    · intro k hk hk0 hgk
      have h1 := hpow k 1 0
      rw [hgk, F16.Glue.geometricRepresentation_one_apply] at h1
      have e := congrArg (F16.CoxeterMatrix.geometricForm M (F16.simpleRoot t)) h1
      simp only [map_add, map_smul, smul_eq_mul, hαα, haf] at e
      have hc : Real.cos (k * (2 * Real.pi / q)) = 1 := by linear_combination -e
      have hkr : (k : ℝ) < q := by exact_mod_cast hk
      have hk0r : (0 : ℝ) < k := by exact_mod_cast hk0
      have hlt : (k : ℝ) * (2 * Real.pi / q) < 2 * Real.pi := by
        rw [← mul_div_assoc, div_lt_iff₀ hqr]; nlinarith
      have hgt : 0 < (k : ℝ) * (2 * Real.pi / q) := mul_pos hk0r (by positivity)
      have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) hlt).1 hc
      linarith
  · -- m = 0 iff q = 2
    constructor
    · intro h
      have hc : Real.cos (Real.pi / q) = Real.cos (Real.pi / 2) := by
        rw [Real.cos_pi_div_two]; linarith
      have h1 := Real.injOn_cos ⟨hπq0.le, by linarith⟩ ⟨by linarith, by linarith⟩ hc
      have h2 := (div_eq_div_iff hqr.ne' two_ne_zero).1 h1
      have h3 : (2 : ℝ) = q := mul_left_cancel₀ hpi.ne' h2
      exact_mod_cast h3.symm
    · intro h
      subst h
      simp [Real.cos_pi_div_two]
  · -- m = 1 iff q = 3
    constructor
    · intro h
      have hc : Real.cos (Real.pi / q) = Real.cos (Real.pi / 3) := by
        rw [Real.cos_pi_div_three]; linarith
      have h1 := Real.injOn_cos ⟨hπq0.le, by linarith⟩ ⟨by positivity, by linarith⟩ hc
      have h2 := (div_eq_div_iff hqr.ne' three_ne_zero).1 h1
      have h3 : (3 : ℝ) = q := mul_left_cancel₀ hpi.ne' h2
      exact_mod_cast h3.symm
    · intro h
      subst h
      norm_num [Real.cos_pi_div_three]
  · -- q even
    rintro ⟨l, hl⟩
    have hl0 : (0 : ℝ) < l := by
      have : 0 < l := by omega
      exact_mod_cast this
    have hang : ((l : ℤ) : ℝ) * Real.pi / q = Real.pi / 2 := by
      rw [show (q : ℝ) = 2 * l by rw [hl]; push_cast; ring]
      push_cast
      field_simp
    have hfroot := (hD f).2 ⟨l, by
      rw [hang, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, zero_add]⟩
    have hv : (2 : ℝ) • r + (2 * Real.cos (Real.pi / q)) • F16.simpleRoot t = (2 * Real.sin (Real.pi / q)) • f := by
      rw [hrr]; module
    have hf' : f = (2 * Real.sin (Real.pi / q))⁻¹ •
        ((2 : ℝ) • r + (2 * Real.cos (Real.pi / q)) • F16.simpleRoot t) := by
      rw [hv, smul_smul, inv_mul_cancel₀ (mul_pos two_pos hs0).ne', one_smul]
    refine ⟨f, ⟨hfroot.1, fun i => ?_⟩, (2 * Real.sin (Real.pi / q))⁻¹, inv_pos.2 (mul_pos two_pos hs0), hf'⟩
    rw [hf']
    simp only [Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 (mul_pos two_pos hs0).le)
      (add_nonneg (mul_nonneg (by norm_num) (hr.2 i)) (mul_nonneg (by linarith) (sp_alpha_nonneg t i)))
  · -- q odd
    rintro ⟨l, hl⟩
    have hqlr : (q : ℝ) = 2 * l + 1 := by rw [hl]; push_cast; ring
    have hη0 : 0 < Real.pi / (2 * q) := by positivity
    have hηπ : Real.pi / (2 * q) < Real.pi := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    have hsη : 0 < Real.sin (Real.pi / (2 * q)) := Real.sin_pos_of_pos_of_lt_pi hη0 hηπ
    have hπq : Real.pi / q = 2 * (Real.pi / (2 * q)) := by
      field_simp
    have hcq : Real.cos (Real.pi / q) = 1 - 2 * Real.sin (Real.pi / (2 * q)) ^ 2 := by
      rw [hπq, Real.cos_two_mul]
      linear_combination 2 * Real.sin_sq_add_cos_sq (Real.pi / (2 * q))
    have hsq : Real.sin (Real.pi / q) =
        2 * Real.sin (Real.pi / (2 * q)) * Real.cos (Real.pi / (2 * q)) := by
      rw [hπq, Real.sin_two_mul]
    have hang : ((l : ℤ) : ℝ) * Real.pi / q = Real.pi / 2 - Real.pi / (2 * q) := by
      rw [hqlr]
      push_cast
      field_simp
      ring
    have hcl : Real.cos (((l : ℤ) : ℝ) * Real.pi / q) = Real.sin (Real.pi / (2 * q)) := by
      rw [hang, Real.cos_pi_div_two_sub]
    have hsl : Real.sin (((l : ℤ) : ℝ) * Real.pi / q) = Real.cos (Real.pi / (2 * q)) := by
      rw [hang, Real.sin_pi_div_two_sub]
    have hv : F16.simpleRoot t + r = (2 * Real.sin (Real.pi / (2 * q))) •
        (Real.cos (((l : ℤ) : ℝ) * Real.pi / q) • F16.simpleRoot t +
          Real.sin (((l : ℤ) : ℝ) * Real.pi / q) • f) := by
      rw [hcl, hsl, hrr, hcq, hsq]
      module
    have hm2 : 2 - 2 * Real.cos (Real.pi / q) = (2 * Real.sin (Real.pi / (2 * q))) ^ 2 := by
      rw [hcq]; ring
    refine ⟨by linarith, ?_, fun i => ?_⟩
    · rw [hm2, Real.sqrt_sq (by positivity), hv, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
      exact ((hD _).2 ⟨l, rfl⟩).1
    · simp only [Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (add_nonneg (sp_alpha_nonneg t i) (hr.2 i))

end Exports

end F64.SimplePlane
