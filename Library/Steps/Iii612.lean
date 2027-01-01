/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Intrinsic
public import Library.Steps.D12

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

noncomputable section

open Set F26
open scoped BigOperators

namespace PaperIII

/-- The relative interior in the real simple-root coordinates. -/
def relint {I : Type} [Fintype I] (C : Set (I →₀ ℝ)) : Set (I →₀ ℝ) :=
  let coordinates := Finsupp.linearEquivFunOnFinite ℝ ℝ I
  coordinates ⁻¹' intrinsicInterior ℝ (coordinates '' C)

def ChartRays612 : Prop :=
  ∀ (I W : Type) [Fintype I] (M : CoxeterMatrix I) [Group W] [Finite W]
    (cs : CoxeterSystem M W),
    IsIrreducible M → 1 < Fintype.card I →
    ∀ (χ : Bicolouring cs) (e : Bool) (q : I →₀ ℝ), R0.IsBlockVec χ e q →
    ∀ u : W, R0B.IsElliptic cs q u →
    ∀ B : Set (I →₀ ℝ), R6.IsChartCone χ e q u B →
    ∀ (S : Finset (I →₀ ℝ)) (g : W),
      R0.IsFree χ e S → R7.IsNew χ e q S →
      g ∈ R0B.Stab cs q → R0B.IsRealised χ e u g S →
      relint (R6.Cell χ e g S) ⊆ relint B →
    ∀ D : Set (I →₀ ℝ), D3.IsLChamber cs q u D → B ⊆ D →
      ((D3.chartRays χ e q u D).ncard : ℚ) = D2.rK χ e Set.univ u

/-- A strictly positive coefficient vector maps into the relative interior of the image cone. -/
private theorem positive_mem_relint_image {A E : Type} [Fintype A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : (A → ℝ) →ₗ[ℝ] E) (k : A → ℝ) (hk : ∀ i, 0 < k i) :
    f k ∈ intrinsicInterior ℝ (f '' {a | ∀ i, 0 ≤ a i}) := by
  classical
  let P : Set (A → ℝ) := {a | ∀ i, 0 ≤ a i}
  have hP : Convex ℝ P := by
    intro a ha b hb r s hr hs _
    exact fun i => add_nonneg (mul_nonneg hr (ha i)) (mul_nonneg hs (hb i))
  have hcone := hP.linear_image f
  have hnonempty : (f '' P).Nonempty := ⟨f 0, 0, fun _ => le_rfl, rfl⟩
  obtain ⟨y, hy⟩ := hnonempty.intrinsicInterior hcone
  obtain ⟨a, ha, rfl⟩ := intrinsicInterior_subset hy
  let b := (∑ i, a i / k i) + 2
  have hb : 1 < b := by
    dsimp [b]
    have hsum : 0 ≤ ∑ i, a i / k i :=
      Finset.sum_nonneg fun i _ => div_nonneg (ha i) (hk i).le
    linarith
  have hb₀ : 0 < b := by linarith
  let t := 1 / b
  have ht₀ : 0 < t := div_pos one_pos hb₀
  have ht₁ : t < 1 := (div_lt_one₀ hb₀).2 hb
  have hta (i : A) : t * a i ≤ k i := by
    have hle : a i / k i ≤ ∑ j, a j / k j :=
      Finset.single_le_sum (fun j _ => div_nonneg (ha j) (hk j).le) (Finset.mem_univ i)
    have hle' : a i / k i ≤ b := by
      dsimp [b]
      linarith
    have hmul : a i ≤ b * k i := (div_le_iff₀ (hk i)).1 hle'
    have hdiv : a i / b ≤ k i := (div_le_iff₀ hb₀).2 (by simpa [mul_comm] using hmul)
    simpa [t, div_eq_mul_inv, mul_comm] using hdiv
  let v : A → ℝ := (1 - t)⁻¹ • (k - t • a)
  have hv : v ∈ P :=
    fun i => mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr ht₁.le)) (sub_nonneg.mpr (hta i))
  have hcomb : t • a + (1 - t) • v = k := by
    dsimp only [v]
    rw [smul_smul, mul_inv_cancel₀ (sub_pos.mpr ht₁).ne', one_smul]
    abel
  have hseg : f k ∈ openSegment ℝ (f a) (f v) := by
    refine ⟨t, 1 - t, ht₀, sub_pos.mpr ht₁, by ring, ?_⟩
    simpa only [map_add, map_smul] using congrArg f hcomb
  have hv' : f v ∈ f '' P := ⟨v, hv, rfl⟩
  exact hcone.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
    hy (subset_intrinsicClosure hv') hseg

private theorem cellInt_subset_relint {I W : Type} [Fintype I] {M : CoxeterMatrix I}
    [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (g : W) (S : Finset (I →₀ ℝ)) :
    R6.CellInt χ e g S ⊆ relint (R6.Cell χ e g S) := by
  classical
  let T := R3.atoms χ e S
  let E := Finsupp.linearEquivFunOnFinite ℝ ℝ I
  let v (a : Finset (I →₀ ℝ)) := CoxeterSystem.geometricRepresentation cs g (R3.MoOf χ e a)
  let f : (T → ℝ) →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun c => ∑ a : T, c a • E (v a)
      map_add' := by intro c d; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intro r c; simp [Finset.smul_sum, smul_smul] }
  have hsum (k : Finset (I →₀ ℝ) → ℝ) :
      f (fun a : T => k a) = E (∑ a ∈ T, k a • v a) := by
    change (∑ a : T, k a • E (v a)) = _
    rw [map_sum]
    simp only [map_smul]
    rw [Finset.sum_coe_sort_eq_attach]
    exact Finset.sum_attach T (fun a => k a • E (v a))
  have himage : E '' R6.Cell χ e g S = f '' {c | ∀ a, 0 ≤ c a} := by
    ext x
    constructor
    · rintro ⟨y, ⟨c, hc, rfl⟩, rfl⟩
      exact ⟨fun a : T => c a, fun a => hc a a.property, hsum c⟩
    · rintro ⟨c, hc, rfl⟩
      let k (a : Finset (I →₀ ℝ)) := if h : a ∈ T then c ⟨a, h⟩ else 0
      refine ⟨∑ a ∈ T, k a • v a, ⟨k, ?_, rfl⟩, ?_⟩
      · intro a ha
        change a ∈ T at ha
        simpa only [k, dite_eq_left ha] using hc (⟨a, ha⟩ : T)
      · rw [← hsum k]
        congr 1
        funext a
        simp only [k, dite_eq_left a.property]
  rintro _ ⟨k, hk, rfl⟩
  change E (∑ a ∈ T, k a • v a) ∈ intrinsicInterior ℝ (E '' R6.Cell χ e g S)
  rw [himage, ← hsum k]
  exact positive_mem_relint_image f _ (fun a => hk a a.property)

/-- A point of the relative interior can be extended past itself away from any point of the set. -/
private theorem relint_extend {I : Type} [Fintype I] {C : Set (I →₀ ℝ)} {x y : I →₀ ℝ}
    (hx : x ∈ relint C) (hy : y ∈ C) : ∃ t : ℝ, 0 < t ∧ x + t • (x - y) ∈ C := by
  let E := Finsupp.linearEquivFunOnFinite ℝ ℝ I
  change E x ∈ intrinsicInterior ℝ (E '' C) at hx
  obtain ⟨p, hp, hpx⟩ := mem_intrinsicInterior.1 hx
  have hy' : E y ∈ affineSpan ℝ (E '' C) := subset_affineSpan ℝ _ ⟨y, hy, rfl⟩
  let line (t : ℝ) : affineSpan ℝ (E '' C) :=
    ⟨(p : I → ℝ) + t • ((p : I → ℝ) - E y), by
      simpa only [vsub_eq_sub, vadd_eq_add, add_comm] using
        (affineSpan ℝ (E '' C)).smul_vsub_vadd_mem t p.property hy' p.property⟩
  have hline : Continuous line :=
    (continuous_const.add (continuous_id.smul continuous_const)).subtype_mk _
  have hzero : line 0 = p := by
    apply Subtype.ext
    change (p : I → ℝ) + (0 : ℝ) • ((p : I → ℝ) - E y) = p
    simp
  let U : Set (affineSpan ℝ (E '' C)) := interior ((↑) ⁻¹' (E '' C))
  have hopen : IsOpen (line ⁻¹' U) := isOpen_interior.preimage hline
  have h₀ : (0 : ℝ) ∈ line ⁻¹' U := by
    change line 0 ∈ U
    rw [hzero]
    exact hp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0 h₀
  have ht : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    linarith
  have ht' : line (ε / 2) ∈ U := hball ht
  obtain ⟨z, hz, hze⟩ := interior_subset ht'
  have hze' : E z = E (x + (ε / 2) • (x - y)) := by
    rw [hze]
    change (p : I → ℝ) + (ε / 2) • ((p : I → ℝ) - E y) = _
    rw [hpx, map_add, map_smul, map_sub]
  exact ⟨ε / 2, by linarith, E.injective hze' ▸ hz⟩

private theorem faceAt_of_mem_relint {I W : Type} [Fintype I] {M : CoxeterMatrix I}
    [Group W] (cs : CoxeterSystem M W) (q : I →₀ ℝ)
    {C : Set (I →₀ ℝ)} (hC : R5.IsFanFace cs q C) {x : I →₀ ℝ} (hx : x ∈ relint C) :
    R6.FaceAt cs q x = C := by
  obtain ⟨σ, ⟨y, hyV, hσ⟩, rfl⟩ := hC
  have hy := HXR5.self_mem cs q hyV hσ
  have hx' : x ∈ R5.FanFaceOf cs q σ := by
    let E := Finsupp.linearEquivFunOnFinite ℝ ℝ I
    change E x ∈ intrinsicInterior ℝ (E '' R5.FanFaceOf cs q σ) at hx
    obtain ⟨z, hz, heq⟩ := intrinsicInterior_subset hx
    exact E.injective heq ▸ hz
  obtain ⟨t, ht, hty⟩ := relint_extend hx hy
  have hsign (γ : I →₀ ℝ) (hγ : γ ∈ R0.PhiQ cs q) :
      SignType.sign (E1.formP M γ x) = σ γ := by
    have h₁ := hx'.2 γ hγ
    have h₂ := hty.2 γ hγ
    cases hs : σ γ with
    | zero => exact sign_eq_zero_iff.2 (h₁.1 hs)
    | pos =>
      have hypos := sign_eq_one_iff.1 ((hσ γ hγ).trans hs)
      have hxnonneg := h₁.2.1 hs
      have htnonneg := h₂.2.1 hs
      rw [HXR5.fP_add, HXR5.fP_smul, HXR5.fP_sub] at htnonneg
      apply sign_eq_one_iff.2
      by_contra! hbad
      have hzero : E1.formP M γ x = 0 := le_antisymm hbad hxnonneg
      rw [hzero] at htnonneg
      nlinarith [mul_pos ht hypos]
    | neg =>
      have hyneg := sign_eq_neg_one_iff.1 ((hσ γ hγ).trans hs)
      have hxnonpos := h₁.2.2 hs
      have htnonpos := h₂.2.2 hs
      rw [HXR5.fP_add, HXR5.fP_smul, HXR5.fP_sub] at htnonpos
      apply sign_eq_neg_one_iff.2
      by_contra! hbad
      have hzero : E1.formP M γ x = 0 := le_antisymm hxnonpos hbad
      rw [hzero] at htnonpos
      nlinarith [mul_neg_of_pos_of_neg ht hyneg]
  ext z
  simp only [R6.FaceAt, R5.FanFaceOf, Set.mem_ofPred_eq]
  apply and_congr_right
  intro _
  apply forall₂_congr
  intro γ hγ
  rw [hsign γ hγ]

theorem chartRays612 : ChartRays612 := by
  intro I W hI M hW hfin cs hirr hrank χ e q hq u hu B hB S g hfree hnew hg hreal hrel D hD hBD
  refine D12.unitProof_D12 I W M cs hirr hrank χ e q hq u hu B hB S g
    hfree hnew hg hreal ?_ D hD hBD
  intro x hx
  exact faceAt_of_mem_relint cs q hB.1 (hrel (cellInt_subset_relint χ e g S hx))

end PaperIII
