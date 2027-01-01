/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base064.Plane
public import Library.Base016.Glue
public import Library.Base008.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F64.PlaneRoots

open F1 F16 F18 F39 F59

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Helpers

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- Every root has `B(β, β) = 1`. -/
private theorem pr_root_self (cs : CoxeterSystem M W) {β : B →₀ ℝ} (h : β ∈ F16.roots cs) :
    F16.CoxeterMatrix.geometricForm M β β = 1 := by
  obtain ⟨w, i, rfl⟩ := h
  exact F16.Glue.geometricForm_root_self cs w i

/-- The roots are closed under the reflections `γ ↦ γ - 2 B(β, γ) β` in roots `β`. -/
private theorem pr_refl_mem (cs : CoxeterSystem M W) {β γ : B →₀ ℝ} (hβ : β ∈ F16.roots cs)
    (hγ : γ ∈ F16.roots cs) :
    γ - (2 * F16.CoxeterMatrix.geometricForm M β γ) • β ∈ F16.roots cs := by
  obtain ⟨w, i, rfl⟩ := hβ
  rw [← F16.Glue.geometricRepresentation_conj_apply]
  exact F16.Glue.geometricRepresentation_mem_roots cs _ hγ

/-- The roots form a finite set when `W` is finite. -/
private theorem pr_roots_finite [Finite W] (cs : CoxeterSystem M W) : (F16.roots cs).Finite := by
  have := F16.Glue.finite_index cs
  have : F16.roots cs = Set.range (fun p : W × B =>
      F16.CoxeterSystem.geometricRepresentation cs p.1 (F16.simpleRoot p.2)) := by
    ext β
    simp [F16.roots]
  rw [this]
  exact Set.finite_range _

/-- Coordinates in a `B`-orthonormal pair. -/
private theorem pr_recon {e₁ e₂ x : B →₀ ℝ} (h11 : F16.CoxeterMatrix.geometricForm M e₁ e₁ = 1)
    (h22 : F16.CoxeterMatrix.geometricForm M e₂ e₂ = 1) (h12 : F16.CoxeterMatrix.geometricForm M e₁ e₂ = 0)
    (hx : x ∈ Submodule.span ℝ {e₁, e₂}) :
    x = F16.CoxeterMatrix.geometricForm M x e₁ • e₁ + F16.CoxeterMatrix.geometricForm M x e₂ • e₂ := by
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hx
  have h21 : F16.CoxeterMatrix.geometricForm M e₂ e₁ = 0 := by
    rw [F16.Glue.geometricForm_comm]; exact h12
  simp [h11, h22, h12, h21]

/-- A `B`-orthonormal basis `a, e₂` of the plane of two independent roots. -/
private theorem pr_onb [Finite W] (cs : CoxeterSystem M W) (a b : B →₀ ℝ) (ha : a ∈ F16.roots cs)
    (hb : b ∈ F16.roots cs) (hab : LinearIndependent ℝ ![a, b]) :
    ∃ e₂ : B →₀ ℝ, e₂ ∈ Submodule.span ℝ {a, b} ∧ F16.CoxeterMatrix.geometricForm M e₂ e₂ = 1 ∧
      F16.CoxeterMatrix.geometricForm M a e₂ = 0 ∧
      Submodule.span ℝ {a, b} ≤ Submodule.span ℝ {a, e₂} := by
  have haa := pr_root_self cs ha
  have hbb := pr_root_self cs hb
  set g := F16.CoxeterMatrix.geometricForm M a b with hg
  set u := b - g • a with hu
  have hu0 : u ≠ 0 := by
    intro h
    have := (LinearIndependent.pair_iff.mp hab) (-g) 1 (by rw [← h, hu]; module)
    exact one_ne_zero this.2
  have hupos : 0 < F16.CoxeterMatrix.geometricForm M u u := F16.Glue.geometricForm_pos cs u hu0
  set n := Real.sqrt (F16.CoxeterMatrix.geometricForm M u u) with hn_def
  have hn : 0 < n := Real.sqrt_pos.mpr hupos
  have hn2 : n * n = F16.CoxeterMatrix.geometricForm M u u := Real.mul_self_sqrt hupos.le
  have hau : F16.CoxeterMatrix.geometricForm M a u = 0 := by
    rw [hu]; simp [haa, ← hg]
  refine ⟨n⁻¹ • u, ?_, ?_, ?_, ?_⟩
  · refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ ?_))
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← hn2]
    field_simp
  · simp [hau]
  · rw [Submodule.span_le]
    intro x hx
    rcases hx with rfl | hx
    · exact Submodule.subset_span (by simp)
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      have : x = g • a + n • (n⁻¹ • u) := by
        rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul, hu]; abel
      rw [this]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

end Helpers

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- "Let P be a 2-plane of V spanned by two roots and L(P) the set of
lines R beta, beta in Phi n P.  Then q := |L(P)| >= 2 and, for some angle a0, the lines of L(P) are exactly the lines at the
angles a0 + k pi/q (k = 0, .., q - 1) of the Euclidean plane (P, B).  Each line of L(P) carries exactly two roots, +-beta"
"the instance: for every finite `W` and two linearly independent roots `a`, `b`
there are a `B`-orthonormal basis `e₁, e₂` of `P = span {a, b}`, an angle `a₀` and `q ≥ 2` such that the roots in `P` are
exactly `±(cos (a₀ + k π / q) e₁ + sin (a₀ + k π / q) e₂)`, `k < q`. -/
theorem plane_lines_roots [Finite W] (cs : CoxeterSystem M W) (a b : B →₀ ℝ) (ha : a ∈ F16.roots cs)
    (hb : b ∈ F16.roots cs) (hab : LinearIndependent ℝ ![a, b]) :
    ∃ (e₁ e₂ : B →₀ ℝ) (a₀ : ℝ) (q : ℕ), 2 ≤ q ∧
      e₁ ∈ Submodule.span ℝ {a, b} ∧ e₂ ∈ Submodule.span ℝ {a, b} ∧
      F16.CoxeterMatrix.geometricForm M e₁ e₁ = 1 ∧ F16.CoxeterMatrix.geometricForm M e₂ e₂ = 1 ∧
      F16.CoxeterMatrix.geometricForm M e₁ e₂ = 0 ∧
      ∀ β : B →₀ ℝ, (β ∈ F16.roots cs ∧ β ∈ Submodule.span ℝ {a, b}) ↔
        ∃ k : ℕ, k < q ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
          β = s • (Real.cos (a₀ + k * Real.pi / q) • e₁ + Real.sin (a₀ + k * Real.pi / q) • e₂) := by
  classical
  obtain ⟨e₂, he₂, h22, h12, hPle⟩ := pr_onb cs a b ha hb hab
  set P := Submodule.span ℝ ({a, b} : Set (B →₀ ℝ)) with hP
  have h11 : F16.CoxeterMatrix.geometricForm M a a = 1 := pr_root_self cs ha
  have h21 : F16.CoxeterMatrix.geometricForm M e₂ a = 0 := by
    rw [F16.Glue.geometricForm_comm]; exact h12
  have haP : a ∈ P := Submodule.subset_span (by simp)
  have hbP : b ∈ P := Submodule.subset_span (by simp)
  -- the coordinate map `P → ℂ`
  let φ : (B →₀ ℝ) → ℂ := fun x =>
    ⟨F16.CoxeterMatrix.geometricForm M x a, F16.CoxeterMatrix.geometricForm M x e₂⟩
  have hφre : ∀ x, (φ x).re = F16.CoxeterMatrix.geometricForm M x a := fun _ => rfl
  have hφim : ∀ x, (φ x).im = F16.CoxeterMatrix.geometricForm M x e₂ := fun _ => rfl
  have key : ∀ x ∈ P, x = (φ x).re • a + (φ x).im • e₂ := fun x hx =>
    pr_recon h11 h22 h12 (hPle hx)
  have hform : ∀ x ∈ P, ∀ y ∈ P, F16.CoxeterMatrix.geometricForm M x y =
      (φ x).re * (φ y).re + (φ x).im * (φ y).im := by
    intro x hx y hy
    have h1 := key x hx
    have h2 := key y hy
    generalize (φ x).re = c₁ at h1 ⊢
    generalize (φ x).im = d₁ at h1 ⊢
    generalize (φ y).re = c₂ at h2 ⊢
    generalize (φ y).im = d₂ at h2 ⊢
    subst h1 h2
    simp [h11, h22, h12, h21]
  have hinner : ∀ x ∈ P, ∀ y ∈ P, @inner ℝ ℂ _ (φ x) (φ y) = F16.CoxeterMatrix.geometricForm M x y := by
    intro x hx y hy
    rw [Complex.inner, hform x hx y hy]
    simp
    ring
  -- the finite set of the roots of `P`, in coordinates
  have hfin : (φ '' {β | β ∈ F16.roots cs ∧ β ∈ P}).Finite :=
    (Set.Finite.subset (pr_roots_finite cs) (t := {β | β ∈ F16.roots cs ∧ β ∈ P})
      (fun β h => h.1)).image _
  set R := hfin.toFinset with hRdef
  have hmemR : ∀ z, z ∈ R ↔ ∃ β, (β ∈ F16.roots cs ∧ β ∈ P) ∧ φ β = z := by
    intro z
    rw [hRdef, Set.Finite.mem_toFinset]
    rfl
  have : Fact (Module.finrank ℝ ℂ = 2) := Complex.finrank_real_complex_fact
  have hR0 : ∀ z ∈ R, z ≠ 0 := by
    intro z hz h0
    obtain ⟨β, ⟨hβ, hβP⟩, rfl⟩ := (hmemR z).1 hz
    have := key β hβP
    rw [h0] at this
    simp at this
    exact F16.Glue.root_ne_zero cs hβ this
  have hrefl : ∀ z ∈ R, ∀ w ∈ R, w - (2 * @inner ℝ ℂ _ z w / @inner ℝ ℂ _ z z) • z ∈ R := by
    intro z hz w hw
    obtain ⟨β, ⟨hβ, hβP⟩, rfl⟩ := (hmemR z).1 hz
    obtain ⟨γ, ⟨hγ, hγP⟩, rfl⟩ := (hmemR w).1 hw
    rw [hmemR]
    refine ⟨γ - (2 * F16.CoxeterMatrix.geometricForm M β γ) • β,
      ⟨pr_refl_mem cs hβ hγ, P.sub_mem hγP (P.smul_mem _ hβP)⟩, ?_⟩
    rw [hinner β hβP γ hγP, hinner β hβP β hβP, pr_root_self cs hβ, div_one]
    apply Complex.ext
    · simp [φ]
    · simp [φ]
  have hne : R.Nonempty := ⟨φ a, (hmemR _).2 ⟨a, ⟨ha, haP⟩, rfl⟩⟩
  obtain ⟨v, hv0, hlines⟩ := F64.Plane.plane_lines Complex.orientation R hR0 hrefl hne
  set L := R.image (fun z => Submodule.span ℝ {z}) with hL
  set q := L.card with hq
  set a₀ := Complex.arg v with ha₀
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  have hrot : ∀ k : ℕ, Complex.orientation.rotation (Real.Angle.coe ((k : ℝ) * Real.pi / (q : ℝ))) v =
      (‖v‖ : ℝ) • (⟨Real.cos (a₀ + k * Real.pi / q), Real.sin (a₀ + k * Real.pi / q)⟩ : ℂ) := by
    intro k
    rw [Complex.rotation, Real.Angle.coe_toCircle, Real.Angle.cos_coe, Real.Angle.sin_coe]
    have hc := Complex.cos_arg hv0
    have hs := Complex.sin_arg v
    rw [← ha₀] at hc hs
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.smul_re, smul_eq_mul,
        mul_zero, mul_one, sub_zero, add_zero]
      rw [Real.cos_add, hc, hs]
      field_simp
      ring
    · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.smul_im, smul_eq_mul,
        mul_zero, mul_one, sub_zero, add_zero]
      rw [Real.sin_add, hc, hs]
      field_simp
      ring
  -- each line of `L` carries exactly `±` one root vector
  have hline : ∀ k : ℕ, ∀ γ, γ ∈ F16.roots cs → γ ∈ P →
      Submodule.span ℝ {φ γ} = Submodule.span ℝ
        {Complex.orientation.rotation (Real.Angle.coe ((k : ℝ) * Real.pi / (q : ℝ))) v} →
      ∃ t : ℝ, (t = 1 ∨ t = -1) ∧
        γ = t • (Real.cos (a₀ + k * Real.pi / q) • a + Real.sin (a₀ + k * Real.pi / q) • e₂) := by
    intro k γ hγ hγP hsp
    have hmem : φ γ ∈ Submodule.span ℝ
        {Complex.orientation.rotation (Real.Angle.coe ((k : ℝ) * Real.pi / (q : ℝ))) v} :=
      hsp ▸ Submodule.mem_span_singleton_self _
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
    rw [hrot k, smul_smul] at ht
    have hre : (φ γ).re = t * ‖v‖ * Real.cos (a₀ + k * Real.pi / q) := by
      rw [← ht]; simp
    have him : (φ γ).im = t * ‖v‖ * Real.sin (a₀ + k * Real.pi / q) := by
      rw [← ht]; simp
    have h1 : F16.CoxeterMatrix.geometricForm M γ γ = 1 := pr_root_self cs hγ
    rw [hform γ hγP γ hγP, hre, him] at h1
    have hsq : (t * ‖v‖) * (t * ‖v‖) = 1 := by
      linear_combination h1 - (t * ‖v‖) ^ 2 * Real.sin_sq_add_cos_sq (a₀ + k * Real.pi / q)
    refine ⟨t * ‖v‖, mul_self_eq_one_iff.mp hsq, ?_⟩
    rw [key γ hγP, hre, him]
    simp only [smul_add, smul_smul]
  refine ⟨a, e₂, a₀, q, ?_, haP, he₂, h11, h22, h12, ?_⟩
  · have h1q : 1 < q := by
      rw [hq, Finset.one_lt_card_iff]
      refine ⟨Submodule.span ℝ {φ a}, Submodule.span ℝ {φ b},
        Finset.mem_image_of_mem _ ((hmemR _).2 ⟨a, ⟨ha, haP⟩, rfl⟩),
        Finset.mem_image_of_mem _ ((hmemR _).2 ⟨b, ⟨hb, hbP⟩, rfl⟩), ?_⟩
      intro heq
      have hm : φ a ∈ Submodule.span ℝ {φ b} := heq ▸ Submodule.mem_span_singleton_self _
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hm
      have hab' : a = t • b := by
        calc a = (φ a).re • a + (φ a).im • e₂ := key a haP
          _ = (t • φ b).re • a + (t • φ b).im • e₂ := by rw [ht]
          _ = t • ((φ b).re • a + (φ b).im • e₂) := by simp [smul_add, smul_smul]
          _ = t • b := by rw [← key b hbP]
      have := LinearIndependent.pair_iff.mp hab 1 (-t) (by rw [hab']; module)
      exact one_ne_zero this.1
    omega
  · intro β
    constructor
    · rintro ⟨hβ, hβP⟩
      have hz : φ β ∈ R := (hmemR _).2 ⟨β, ⟨hβ, hβP⟩, rfl⟩
      have hspan : Submodule.span ℝ {φ β} ∈ L := Finset.mem_image_of_mem _ hz
      rw [hlines] at hspan
      obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp hspan
      obtain ⟨t, ht, hβeq⟩ := hline k β hβ hβP hkeq.symm
      exact ⟨k, Finset.mem_range.mp hk, t, ht, hβeq⟩
    · rintro ⟨k, hk, s, hs, rfl⟩
      have hkL : Submodule.span ℝ
          {Complex.orientation.rotation (Real.Angle.coe ((k : ℝ) * Real.pi / (q : ℝ))) v} ∈ L := by
        rw [hlines]
        exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk)
      obtain ⟨z, hz, hzeq⟩ := Finset.mem_image.mp hkL
      obtain ⟨γ, ⟨hγ, hγP⟩, rfl⟩ := (hmemR z).1 hz
      obtain ⟨t, ht, hγeq⟩ := hline k γ hγ hγP hzeq
      have htt : t * t = 1 := by rcases ht with rfl | rfl <;> norm_num
      have hw : s • (Real.cos (a₀ + k * Real.pi / q) • a + Real.sin (a₀ + k * Real.pi / q) • e₂) =
          (s * t) • γ := by
        rw [hγeq, smul_smul, mul_assoc, htt, mul_one]
      rw [hw]
      refine ⟨?_, P.smul_mem _ hγP⟩
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
      · simpa using hγ
      · simpa [F16.Glue.neg_mem_roots_iff] using hγ
      · simpa [F16.Glue.neg_mem_roots_iff] using hγ
      · simpa using hγ

end Exports

end F64.PlaneRoots
