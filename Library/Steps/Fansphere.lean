/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base074.Basic
public import Library.Steps.P5c511s

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FANSPHERE

open F1 F74

/-- The point of the fan with the barycentric coordinates `t`: the sum of the `t a • ρ a` (a finite sum: `t` has finite support on a finite complex). -/
noncomputable def fanPt {U ι : Type} [AddCommGroup U] [Module ℝ U] (ρ : ι → U) (t : ι → ℝ) : U := ∑ᶠ a, t a • ρ a

/-- E ≃ N`: the point with the coordinates `t` goes to `L p / ‖L p‖`, `p = ∑ t a • ρ a`. -/
def IsRadial {U ι N : Type} [AddCommGroup U] [Module ℝ U] [NormedAddCommGroup N] [NormedSpace ℝ N] {E : Submodule ℝ U} (ρ : ι → U)
    (Φ : Finset (Finset ι)) (L : E ≃ₗ[ℝ] N) (e : ↥(P5C511S.Realization Φ) ≃ₜ ↥(Metric.sphere (0 : N) 1)) : Prop :=
  ∀ t : ↥(P5C511S.Realization Φ), ∃ h : fanPt ρ t.1 ∈ E, (e t : N) = ‖L ⟨fanPt ρ t.1, h⟩‖⁻¹ • L ⟨fanPt ρ t.1, h⟩

/-- E ≃ N`): The vertex type and the vector space are arbitrary. -/
def RADIAL : Prop :=
  ∀ (U ι : Type) [AddCommGroup U] [Module ℝ U] [LinearOrder ι] (E : Submodule ℝ U) (ρ : ι → U) (Φ : Finset (Finset ι)), IsCompleteFan E ρ Φ →
    ∀ (N : Type) [NormedAddCommGroup N] [NormedSpace ℝ N] (L : E ≃ₗ[ℝ] N),
      ∃ e : ↥(P5C511S.Realization Φ) ≃ₜ ↥(Metric.sphere (0 : N) 1), IsRadial ρ Φ L e ∧
        ∀ c ∈ Φ, ∀ t : ↥(P5C511S.Realization Φ), (∀ a ∉ c, t.1 a = 0) ↔ ∃ z : E, (z : U) ∈ coneOf ρ c ∧ (e t : N) = L z

/-- (2) So the realization is homeomorphic to the standard sphere of dimension `dim E - 1`; `E` has finite dimension. -/
def STANDARD : Prop :=
  ∀ (U ι : Type) [AddCommGroup U] [Module ℝ U] [LinearOrder ι] (E : Submodule ℝ U) (ρ : ι → U) (Φ : Finset (Finset ι)), IsCompleteFan E ρ Φ →
    FiniteDimensional ℝ E ∧
      Nonempty (↥(P5C511S.Realization Φ) ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1))

/-- (3) The radial map is equivariant: let the linear map `g` keep `E`, let the permutation `s` of the vertex type keep the faces and follow `g` on the rays, and
let `θ` be a norm-keeping linear map of `N` that is `g` in the coordinates `L`. Then moving the coordinates by `s` is `θ` on the sphere. -/
def EQUIVARIANT : Prop :=
  ∀ (U ι : Type) [AddCommGroup U] [Module ℝ U] [DecidableEq ι] (E : Submodule ℝ U) (ρ : ι → U) (Φ : Finset (Finset ι))
    (N : Type) [NormedAddCommGroup N] [NormedSpace ℝ N] (L : E ≃ₗ[ℝ] N) (e : ↥(P5C511S.Realization Φ) ≃ₜ ↥(Metric.sphere (0 : N) 1)), IsRadial ρ Φ L e →
      ∀ (g : U →ₗ[ℝ] U) (hg : ∀ z ∈ E, g z ∈ E) (s : ι ≃ ι) (θ : N →ₗᵢ[ℝ] N), (∀ c ∈ Φ, c.image s ∈ Φ) → (∀ c ∈ Φ, ∀ a ∈ c, ρ (s a) = g (ρ a)) →
        (∀ z : E, θ (L z) = L ⟨g z, hg z z.2⟩) →
          ∀ t : ↥(P5C511S.Realization Φ), ∃ h : (fun a => t.1 (s.symm a)) ∈ P5C511S.Realization Φ, (e ⟨_, h⟩ : N) = θ (e t)

def UNIT_FANSPHERE : Prop := RADIAL ∧ STANDARD ∧ EQUIVARIANT

end FANSPHERE

namespace FANSPHERE

open F1 F74 P5C511S

section Core

variable {U ι : Type} [AddCommGroup U] [Module ℝ U]

/-- A coordinate vector that vanishes off the finite set `s`: `fanPt` is the finite sum over `s`. -/
theorem fanPt_eq (ρ : ι → U) {s : Finset ι} {t : ι → ℝ} (h : ∀ a ∉ s, t a = 0) : fanPt ρ t = ∑ a ∈ s, t a • ρ a := by
  unfold fanPt
  refine finsum_eq_sum_of_support_subset _ fun a ha => ?_
  by_contra hn
  exact ha (by simp only [h a hn, zero_smul])

/-- The realization of a finite complex is compact: -/
theorem isCompact_realization (Φ : Finset (Finset ι)) : IsCompact (Realization Φ) := by
  have h : Realization Φ = ⋃ c ∈ Φ, {t : ι → ℝ | (∀ a, 0 ≤ t a) ∧ (∀ a, a ∉ c → t a = 0) ∧ ∑ a ∈ c, t a = 1} := by
    ext t
    simp only [Realization, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨h0, c, hc, h1, h2⟩
      exact ⟨c, hc, h0, h1, h2⟩
    · rintro ⟨c, hc, h0, h1, h2⟩
      exact ⟨h0, c, hc, h1, h2⟩
  rw [h]
  refine Φ.finite_toSet.isCompact_biUnion fun c _ => ?_
  have hbox : IsCompact (Set.pi Set.univ fun _ : ι => Set.Icc (0 : ℝ) 1) := isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset ?_ ?_
  · have c1 : IsClosed {t : ι → ℝ | ∀ a, 0 ≤ t a} := by
      have : {t : ι → ℝ | ∀ a, 0 ≤ t a} = ⋂ a, {t : ι → ℝ | 0 ≤ t a} := by ext; simp
      exact this ▸ isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)
    have c2 : IsClosed {t : ι → ℝ | ∀ a, a ∉ c → t a = 0} := by
      have : {t : ι → ℝ | ∀ a, a ∉ c → t a = 0} = ⋂ a, ⋂ (_ : a ∉ c), {t : ι → ℝ | t a = 0} := by ext; simp
      exact this ▸ isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_eq (continuous_apply a) continuous_const
    have c3 : IsClosed {t : ι → ℝ | ∑ a ∈ c, t a = 1} :=
      isClosed_eq (continuous_finsetSum _ fun a _ => continuous_apply a) continuous_const
    exact c1.inter (c2.inter c3)
  · rintro t ⟨h0, h1, h2⟩ a -
    refine ⟨h0 a, ?_⟩
    by_cases ha : a ∈ c
    · exact h2 ▸ Finset.single_le_sum (fun b _ => h0 b) ha
    · rw [h1 a ha]; exact zero_le_one

variable [LinearOrder ι] {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)}

theorem fanPt_mem (h : IsCompleteFan E ρ Φ) {c : Finset ι} (hc : c ∈ Φ) {t : ι → ℝ} (ht : ∀ a ∉ c, t a = 0) : fanPt ρ t ∈ E := by
  rw [fanPt_eq ρ ht]
  exact E.sum_mem fun a ha => E.smul_mem _ (h.2.1 c hc a ha)

/-- Coordinates in one cone are unique. -/
theorem coord_unique (h : IsCompleteFan E ρ Φ) {c : Finset ι} (hc : c ∈ Φ) {x y : ι → ℝ} (hx : ∀ a ∉ c, x a = 0) (hy : ∀ a ∉ c, y a = 0)
    (he : fanPt ρ x = fanPt ρ y) : x = y := by
  rw [fanPt_eq ρ hx, fanPt_eq ρ hy] at he
  have hi : LinearIndepOn ℝ ρ (c : Set ι) := h.2.2.1 c hc
  funext a
  by_cases ha : a ∈ c
  · exact linearIndepOn_finset_iffₛ.mp hi x y he a ha
  · rw [hx a ha, hy a ha]

/-- A point with nonnegative coordinates on the face `c` that lies in the cone of the face `d` has its coordinates on `c ∩ d`. -/
theorem coord_inter (h : IsCompleteFan E ρ Φ) {c d : Finset ι} (hc : c ∈ Φ) (hd : d ∈ Φ) {x : ι → ℝ} (hx0 : ∀ a, 0 ≤ x a) (hx : ∀ a ∉ c, x a = 0)
    (hm : fanPt ρ x ∈ coneOf ρ d) : ∀ a ∉ d, x a = 0 := by
  have hm' : fanPt ρ x ∈ coneOf ρ (c ∩ d) := by
    rw [← h.2.2.2.1 c hc d hd]
    exact ⟨⟨x, fun a _ => hx0 a, fanPt_eq ρ hx⟩, hm⟩
  obtain ⟨l, -, hl⟩ := hm'
  classical
  let z : ι → ℝ := fun a => if a ∈ c ∩ d then l a else 0
  have hz : ∀ a ∉ c ∩ d, z a = 0 := fun a ha => ite_eq_right ha
  have hzl : fanPt ρ z = fanPt ρ x := by
    rw [hl, fanPt_eq ρ hz]
    exact Finset.sum_congr rfl fun a ha => by rw [show z a = l a from ite_eq_left ha]
  have hxz : x = z := coord_unique h hc hx (fun a ha => hz a fun hn => ha (Finset.mem_inter.1 hn).1) hzl.symm
  intro a ha
  rw [hxz]
  exact hz a fun hn => ha (Finset.mem_inter.1 hn).2

/-- Two nonnegative coordinate vectors on faces with one point are equal. -/
theorem coord_eq (h : IsCompleteFan E ρ Φ) {c d : Finset ι} (hc : c ∈ Φ) (hd : d ∈ Φ) {x y : ι → ℝ} (hx0 : ∀ a, 0 ≤ x a) (hy0 : ∀ a, 0 ≤ y a)
    (hx : ∀ a ∉ c, x a = 0) (hy : ∀ a ∉ d, y a = 0) (he : fanPt ρ x = fanPt ρ y) : x = y := by
  have hm : fanPt ρ x ∈ coneOf ρ d := ⟨y, fun a _ => hy0 a, he.trans (fanPt_eq ρ hy)⟩
  exact coord_unique h hd (coord_inter h hc hd hx0 hx hm) hy he

omit [LinearOrder ι] in
theorem fanPt_smul (r : ℝ) {c : Finset ι} {t : ι → ℝ} (ht : ∀ a ∉ c, t a = 0) : fanPt ρ (fun a => r * t a) = r • fanPt ρ t := by
  rw [fanPt_eq ρ ht, fanPt_eq ρ (s := c) (fun a ha => by rw [ht a ha, mul_zero]), Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => mul_smul _ _ _

/-- The space of a complete fan is spanned by finitely many rays. -/
theorem finite_of_fan (h : IsCompleteFan E ρ Φ) : FiniteDimensional ℝ E := by
  classical
  have hle : E ≤ Submodule.span ℝ (((Φ.biUnion id).image ρ : Finset U) : Set U) := by
    intro x hx
    obtain ⟨c, hc, l, -, rfl⟩ := h.2.2.2.2 x hx
    refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem ρ (Finset.mem_biUnion.2 ⟨c, hc, ha⟩))
  exact Submodule.finiteDimensional_of_le hle

end Core

section Radial

variable {U ι N : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder ι] {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)}
  [NormedAddCommGroup N] [NormedSpace ℝ N]

theorem radial (h : IsCompleteFan E ρ Φ) (L : E ≃ₗ[ℝ] N) :
    ∃ e : ↥(Realization Φ) ≃ₜ ↥(Metric.sphere (0 : N) 1), IsRadial ρ Φ L e ∧
      ∀ c ∈ Φ, ∀ t : ↥(Realization Φ), (∀ a ∉ c, t.1 a = 0) ↔ ∃ z : E, (z : U) ∈ coneOf ρ c ∧ (e t : N) = L z := by
  classical
  have hE : ∀ t : ↥(Realization Φ), fanPt ρ t.1 ∈ E := fun t => by
    obtain ⟨c, hc, hz, -⟩ := t.2.2
    exact fanPt_mem h hc hz
  let P : ↥(Realization Φ) → N := fun t => L ⟨fanPt ρ t.1, hE t⟩
  have hP0 : ∀ t, P t ≠ 0 := by
    intro t hn
    obtain ⟨c, hc, hz, h1⟩ := t.2.2
    have h0 : fanPt ρ t.1 = 0 := congrArg Subtype.val (L.map_eq_zero_iff.1 hn)
    have ht : t.1 = fun _ => 0 := coord_unique h hc hz (fun _ _ => rfl) (h0.trans (by simp [fanPt]))
    rw [ht] at h1
    simp at h1
  have hN : ∀ t, 0 < ‖P t‖ := fun t => norm_pos_iff.2 (hP0 t)
  -- continuity: the point is a finite sum over all vertices of the complex
  have hcP : Continuous P := by
    let T := Φ.biUnion id
    let r : ι → N := fun a => if ha : ρ a ∈ E then L ⟨ρ a, ha⟩ else 0
    have hr : P = fun t : ↥(Realization Φ) => ∑ a ∈ T, t.1 a • r a := by
      funext t
      obtain ⟨c, hc, hz, -⟩ := t.2.2
      have hcT : c ⊆ T := fun a ha => Finset.mem_biUnion.2 ⟨c, hc, ha⟩
      have e1 : (⟨fanPt ρ t.1, hE t⟩ : E) = ∑ a ∈ c.attach, t.1 a.1 • (⟨ρ a.1, h.2.1 c hc a.1 a.2⟩ : E) := by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        change fanPt ρ t.1 = ∑ a ∈ c.attach, t.1 a.1 • ρ a.1
        rw [fanPt_eq ρ hz, ← Finset.sum_attach]
      change L ⟨fanPt ρ t.1, hE t⟩ = _
      rw [e1, map_sum, ← Finset.sum_subset hcT (fun a _ ha => by rw [hz a ha, zero_smul]), ← Finset.sum_attach c]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, show r a.1 = L ⟨ρ a.1, h.2.1 c hc a.1 a.2⟩ from dite_eq_left (h.2.1 c hc a.1 a.2)]
    rw [hr]
    exact continuous_finsetSum _ fun a _ => ((continuous_apply a).comp continuous_subtype_val).smul continuous_const
  let f : ↥(Realization Φ) → ↥(Metric.sphere (0 : N) 1) := fun t =>
    ⟨‖P t‖⁻¹ • P t, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hN t).ne']⟩
  have hcf : Continuous f := ((hcP.norm.inv₀ fun t => (hN t).ne').smul hcP).subtype_mk _
  -- the point of the sphere has the coordinates `t / ‖P t‖`
  let q : ↥(Realization Φ) → ι → ℝ := fun t a => ‖P t‖⁻¹ * t.1 a
  have hq0 : ∀ t a, 0 ≤ q t a := fun t a => mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (t.2.1 a)
  have hqE : ∀ t, fanPt ρ (q t) ∈ E := fun t => by
    obtain ⟨c, hc, hz, -⟩ := t.2.2
    exact fanPt_mem h hc fun a ha => by simp only [q, hz a ha, mul_zero]
  have hfq : ∀ t, (f t : N) = L ⟨fanPt ρ (q t), hqE t⟩ := by
    intro t
    obtain ⟨c, hc, hz, -⟩ := t.2.2
    change ‖P t‖⁻¹ • L ⟨fanPt ρ t.1, hE t⟩ = _
    rw [← map_smul]
    exact congrArg L (Subtype.ext (fanPt_smul (ρ := ρ) ‖P t‖⁻¹ hz).symm)
  have hinj : Function.Injective f := by
    intro t u he
    obtain ⟨c, hc, hz, h1⟩ := t.2.2
    obtain ⟨d, hd, hz', h1'⟩ := u.2.2
    have hz2 : ∀ a ∉ c, q t a = 0 := fun a ha => by simp only [q, hz a ha, mul_zero]
    have hz2' : ∀ a ∉ d, q u a = 0 := fun a ha => by simp only [q, hz' a ha, mul_zero]
    have he1 : fanPt ρ (q t) = fanPt ρ (q u) := by
      have := (hfq t).symm.trans ((congrArg Subtype.val he).trans (hfq u))
      exact congrArg Subtype.val (L.injective this)
    have hqq := coord_eq h hc hd (hq0 t) (hq0 u) hz2 hz2' he1
    -- compare the sums of the coordinates over `c ∪ d`
    have hs : ∀ v : ι → ℝ, ∀ b : Finset ι, b ⊆ c ∪ d → (∀ a ∉ b, v a = 0) → ∑ a ∈ c ∪ d, v a = ∑ a ∈ b, v a := fun v b hb hv =>
      (Finset.sum_subset hb fun a _ ha => hv a ha).symm
    have s1 : ∑ a ∈ c ∪ d, q t a = ‖P t‖⁻¹ := by
      rw [hs _ c Finset.subset_union_left hz2]
      simp only [q, ← Finset.mul_sum, h1, mul_one]
    have s2 : ∑ a ∈ c ∪ d, q u a = ‖P u‖⁻¹ := by
      rw [hs _ d Finset.subset_union_right hz2']
      simp only [q, ← Finset.mul_sum, h1', mul_one]
    have hn : ‖P t‖⁻¹ = ‖P u‖⁻¹ := by rw [← s1, ← s2, hqq]
    apply Subtype.ext
    funext a
    have ha : ‖P t‖⁻¹ * t.1 a = ‖P u‖⁻¹ * u.1 a := congrFun hqq a
    rw [← hn] at ha
    exact mul_left_cancel₀ (inv_ne_zero (hN t).ne') ha
  have hsurj : Function.Surjective f := by
    intro v
    have hv1 : ‖(v : N)‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
    obtain ⟨c, hc, l, hl, hlv⟩ := h.2.2.2.2 (L.symm v : E) (L.symm v).2
    let u : ι → ℝ := fun a => if a ∈ c then l a else 0
    have hu0 : ∀ a, 0 ≤ u a := fun a => by
      by_cases ha : a ∈ c
      · simpa only [u, ite_eq_left ha] using hl a ha
      · simp only [u, ite_eq_right ha, le_refl]
    have huz : ∀ a ∉ c, u a = 0 := fun a ha => ite_eq_right ha
    have hup : fanPt ρ u = (L.symm v : E) := by
      rw [hlv, fanPt_eq ρ huz]
      exact Finset.sum_congr rfl fun a ha => by rw [show u a = l a from ite_eq_left ha]
    have hS : 0 < ∑ a ∈ c, u a := by
      rcases (Finset.sum_nonneg fun a (_ : a ∈ c) => hu0 a).lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        have hall := (Finset.sum_eq_zero_iff_of_nonneg fun a (_ : a ∈ c) => hu0 a).1 heq.symm
        have h0 : (L.symm v : E) = 0 := by
          apply Subtype.ext
          rw [← hup, fanPt_eq ρ huz]
          exact Finset.sum_eq_zero fun a ha => by rw [hall a ha, zero_smul]
        have hv0 : (v : N) = 0 := by rw [← L.apply_symm_apply (v : N), h0, map_zero]
        rw [hv0, norm_zero] at hv1
        exact zero_ne_one hv1
    let S := ∑ a ∈ c, u a
    let t : ↥(Realization Φ) := ⟨fun a => S⁻¹ * u a, fun a => mul_nonneg (inv_nonneg.2 hS.le) (hu0 a), c, hc,
      fun a ha => by simp only [huz a ha, mul_zero], by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hS.ne'⟩
    have hPt : P t = S⁻¹ • (v : N) := by
      have e1 : (⟨fanPt ρ t.1, hE t⟩ : E) = S⁻¹ • L.symm v := by
        apply Subtype.ext
        rw [Submodule.coe_smul, ← hup]
        exact fanPt_smul (ρ := ρ) S⁻¹ huz
      change L ⟨fanPt ρ t.1, hE t⟩ = _
      rw [e1, map_smul, L.apply_symm_apply]
    refine ⟨t, Subtype.ext ?_⟩
    change ‖P t‖⁻¹ • P t = v
    rw [hPt, norm_smul, hv1, mul_one, Real.norm_of_nonneg (inv_nonneg.2 hS.le), inv_inv, smul_smul, mul_inv_cancel₀ hS.ne', one_smul]
  have : CompactSpace ↥(Realization Φ) := isCompact_iff_compactSpace.1 (isCompact_realization Φ)
  refine ⟨hcf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩), fun t => ⟨hE t, rfl⟩, fun c hc t => ?_⟩
  obtain ⟨d, hd, hz, -⟩ := t.2.2
  have hz2 : ∀ a ∉ d, q t a = 0 := fun a ha => by simp only [q, hz a ha, mul_zero]
  constructor
  · intro ht
    exact ⟨⟨fanPt ρ (q t), hqE t⟩, ⟨q t, fun a _ => hq0 t a, fanPt_eq ρ fun a ha => by simp only [q, ht a ha, mul_zero]⟩, hfq t⟩
  · rintro ⟨z, hz1, hz2'⟩ a ha
    have hzq : z = ⟨fanPt ρ (q t), hqE t⟩ := L.injective (hz2'.symm.trans (hfq t))
    rw [hzq] at hz1
    have := coord_inter h hd hc (hq0 t) hz2 hz1 a ha
    exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero (hN t).ne')

omit [LinearOrder ι] in
theorem equivariant [DecidableEq ι] (L : E ≃ₗ[ℝ] N) (e : ↥(Realization Φ) ≃ₜ ↥(Metric.sphere (0 : N) 1)) (he : IsRadial ρ Φ L e)
    (g : U →ₗ[ℝ] U) (hg : ∀ z ∈ E, g z ∈ E) (s : ι ≃ ι) (θ : N →ₗᵢ[ℝ] N) (hs : ∀ c ∈ Φ, c.image s ∈ Φ) (hr : ∀ c ∈ Φ, ∀ a ∈ c, ρ (s a) = g (ρ a))
    (hθ : ∀ z : E, θ (L z) = L ⟨g z, hg z z.2⟩) (t : ↥(Realization Φ)) :
    ∃ h : (fun a => t.1 (s.symm a)) ∈ Realization Φ, (e ⟨_, h⟩ : N) = θ (e t) := by
  obtain ⟨c, hc, hz, h1⟩ := t.2.2
  have hz' : ∀ a ∉ c.image s, t.1 (s.symm a) = 0 := fun a ha => hz _ fun hn => ha (Finset.mem_image.2 ⟨_, hn, s.apply_symm_apply a⟩)
  have hm : (fun a => t.1 (s.symm a)) ∈ Realization Φ := by
    refine ⟨fun a => t.2.1 _, c.image s, hs c hc, hz', ?_⟩
    rw [Finset.sum_image fun a _ b _ hab => s.injective hab]
    simpa only [Equiv.symm_apply_apply] using h1
  refine ⟨hm, ?_⟩
  obtain ⟨m1, e1⟩ := he ⟨_, hm⟩
  obtain ⟨m0, e0⟩ := he t
  have hp : fanPt ρ (fun a => t.1 (s.symm a)) = g (fanPt ρ t.1) := by
    rw [fanPt_eq ρ hz', fanPt_eq ρ hz, map_sum, Finset.sum_image fun a _ b _ hab => s.injective hab]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Equiv.symm_apply_apply, hr c hc a ha, map_smul]
  have hL : L ⟨fanPt ρ (fun a => t.1 (s.symm a)), m1⟩ = θ (L ⟨fanPt ρ t.1, m0⟩) := by
    rw [hθ]
    exact congrArg L (Subtype.ext hp)
  rw [e1, e0, hL, θ.norm_map, map_smul]

end Radial

theorem unitProof_FANSPHERE : UNIT_FANSPHERE := by
  refine ⟨fun U ι _ _ _ E ρ Φ h N _ _ L => radial h L, fun U ι _ _ _ E ρ Φ h => ?_, ?_⟩
  · have := finite_of_fan h
    refine ⟨this, ?_⟩
    obtain ⟨e, -⟩ := radial h ((Module.finBasis ℝ E).equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ E) → ℝ)).symm)
    exact ⟨e⟩
  · intro U ι _ _ _ E ρ Φ N _ _ L e he g hg s θ hs hr hθ t
    exact equivariant L e he g hg s θ hs hr hθ t

end FANSPHERE
