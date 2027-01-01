/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P5c511i
public import Library.Steps.P5c511j

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P5C511S

open F1 F2 F16 F18 F75 Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The geometric realization of a finite complex: the points of `A → ℝ` with non-negative coordinates, supported in a face, adding up to 1 over it. -/
def Realization {A : Type} (Δ : Finset (Finset A)) : Set (A → ℝ) :=
  {t | (∀ a, 0 ≤ t a) ∧ ∃ s ∈ Δ, (∀ a, a ∉ s → t a = 0) ∧ ∑ a ∈ s, t a = 1}

/-- Corollary 5.11 of the earlier paper on fixed complexes and folded associahedra: the complex `Σ_w` (no eigenvalue `-1`) and the complex `Σ_{-w}` (no eigenvalue `1`) are triangulated spheres of dimension `d - 1`. -/
def UNIT_P5C511S : Prop :=
  (∀ (Q : CoxFactor) (w : Q.G), P5P63.NoMinusOne Q.cs w → ∀ [LinearOrder (CoxVertex Q.cs)],
    Nonempty (↥(Realization (P5C511I.SigW Q w)) ≃ₜ
      ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ
        (LinearMap.ker (CoxeterSystem.geometricRepresentation Q.cs w - LinearMap.id))))) 1))) ∧
  (∀ (Q : CoxFactor) (w w0 : Q.G) (ι : Equiv.Perm Q.B) (hι : ∀ i j, Q.M (ι i) (ι j) = Q.M i j),
    (∀ v : Q.B →₀ ℝ, CoxeterSystem.geometricRepresentation Q.cs w0 v = -(Finsupp.lmapDomain ℝ ℝ ι v)) →
    P5C511J.NoOne Q w → ∀ [LinearOrder (CoxVertex Q.cs)],
    Nonempty (↥(Realization (P5C511J.SigNeg Q w w0 ι hι)) ≃ₜ
      ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ
        (LinearMap.ker (CoxeterSystem.geometricRepresentation Q.cs w + LinearMap.id))))) 1)))

end P5C511S

namespace HXP5C511SAux

open F2 F16 F18 Metric P5C511S

attribute [local instance] F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

private theorem sum_supported {A M : Type} [Fintype A] [AddCommMonoid M]
    {s : Finset A} {f : A → M} (hf : ∀ a ∉ s, f a = 0) :
    ∑ a ∈ s, f a = ∑ a, f a :=
  Finset.sum_subset (Finset.subset_univ s) (fun a _ ha => hf a ha)

private theorem sum_rays_supported {A V : Type} [Fintype A] [AddCommGroup V] [Module ℝ V]
    (r : A → V) {s : Finset A} {t : A → ℝ} (ht : ∀ a ∉ s, t a = 0) :
    ∑ a ∈ s, t a • r a = ∑ a, t a • r a :=
  sum_supported (fun a ha => by rw [ht a ha, zero_smul])

private theorem compact_barycentric {A : Type} [Fintype A] (Δ : Finset (Finset A)) :
    IsCompact (Realization Δ) := by
  classical
  let S : Set (A → ℝ) := Set.range fun t : Convexity.StdSimplex ℝ A => (t.weights : A → ℝ)
  have hS : IsCompact S :=
    isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ A).continuous
  have hS_iff (t : A → ℝ) : t ∈ S ↔ (∀ a, 0 ≤ t a) ∧ ∑ a, t a = 1 := by
    simp only [S, Convexity.StdSimplex.range_toFun_comp_weights, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_ofPred_eq]
  let Z (s : Finset A) : Set (A → ℝ) := {t | ∀ a ∉ s, t a = 0}
  have hZ (s : Finset A) : IsClosed (Z s) := by
    have hz : Z s = ⋂ a : {a : A // a ∉ s}, {t : A → ℝ | t a.1 = 0} := by
      ext t
      rw [Set.mem_iInter]
      exact ⟨fun ht a => ht a.1 a.2, fun ht a ha => ht ⟨a, ha⟩⟩
    rw [hz]
    exact isClosed_iInter fun a => isClosed_eq (continuous_apply a.1) continuous_const
  have hΔ : Realization Δ = ⋃ s : Δ, S ∩ Z s.1 := by
    ext t
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨ht, s, hs, hz, hsum⟩
      exact ⟨⟨s, hs⟩, (hS_iff t).mpr ⟨ht, (sum_supported hz).symm.trans hsum⟩, hz⟩
    · rintro ⟨s, hsimplex, hz⟩
      obtain ⟨ht, hsum⟩ := (hS_iff t).mp hsimplex
      exact ⟨ht, s.1, s.2, hz, (sum_supported hz).trans hsum⟩
  rw [hΔ]
  exact isCompact_iUnion fun s => hS.inter_right (hZ s.1)

private theorem same_face_coefficients {A V : Type} [Fintype A] [AddCommGroup V] [Module ℝ V]
    {r : A → V} {s : Finset A} (h : LinearIndependent ℝ (fun a : s => r a.1))
    {t u : A → ℝ} (ht : ∀ a ∉ s, t a = 0) (hu : ∀ a ∉ s, u a = 0)
    (he : ∑ a, t a • r a = ∑ a, u a • r a) : t = u := by
  have he' : ∑ a ∈ s, t a • r a = ∑ a ∈ s, u a • r a := by
    rw [sum_rays_supported r ht, sum_rays_supported r hu, he]
  funext a
  by_cases ha : a ∈ s
  · exact (linearIndepOn_finset_iffₛ.mp h) t u he' a ha
  · rw [ht a ha, hu a ha]

private theorem fan_coefficients {A V : Type} [LinearOrder A] [Fintype A]
    [AddCommGroup V] [Module ℝ V] {E : Submodule ℝ V} {r : A → V}
    {Δ : Finset (Finset A)} (h : F75.IsCompleteFan E r Δ)
    {s u : Finset A} (hs : s ∈ Δ) (hu : u ∈ Δ) {x y : A → ℝ}
    (hx : ∀ a ∈ s, 0 ≤ x a) (hy : ∀ a ∈ u, 0 ≤ y a)
    (hx0 : ∀ a ∉ s, x a = 0) (hy0 : ∀ a ∉ u, y a = 0)
    (he : ∑ a, x a • r a = ∑ a, y a • r a) : x = y := by
  have hm : (∑ a, x a • r a) ∈ F75.coneOf r s ∩ F75.coneOf r u :=
    ⟨⟨x, hx, (sum_rays_supported r hx0).symm⟩,
      ⟨y, hy, he.trans (sum_rays_supported r hy0).symm⟩⟩
  rw [h.2.2.2.1 s hs u hu] at hm
  obtain ⟨q, _, hq⟩ := hm
  let z (a : A) : ℝ := if a ∈ s ∩ u then q a else 0
  have hz (a : A) (ha : a ∉ s ∩ u) : z a = 0 := ite_eq_right ha
  have hrep : (∑ a, x a • r a) = ∑ a, z a • r a := by
    rw [← sum_rays_supported r hz, hq]
    exact Finset.sum_congr rfl fun a ha => by rw [show z a = q a from ite_eq_left ha]
  have hxs := same_face_coefficients (h.2.2.1 s hs) hx0
    (fun a ha => hz a fun hmem => ha (Finset.mem_inter.mp hmem).1) hrep
  have hyu := same_face_coefficients (h.2.2.1 u hu) hy0
    (fun a ha => hz a fun hmem => ha (Finset.mem_inter.mp hmem).2) (he.symm.trans hrep)
  exact hxs.trans hyu.symm

/-- Radial normalization of the barycentric map for a complete fan. -/
private theorem barycentric_sphere {A V : Type} [LinearOrder A] [Fintype A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {r : A → V} {Δ : Finset (Finset A)}
    (h : F75.IsCompleteFan ⊤ r Δ) :
    Nonempty (↥(Realization Δ) ≃ₜ ↥(sphere (0 : V) 1)) := by
  let L (t : A → ℝ) : V := ∑ a, t a • r a
  have hscale (c : ℝ) (t : A → ℝ) : L (fun a => c * t a) = c • L t := by
    simp only [L, Finset.smul_sum, smul_smul]
  have hsum (t : ↥(Realization Δ)) : ∑ a, t.1 a = 1 := by
    obtain ⟨s, _, hz, hs⟩ := t.2.2
    exact (sum_supported hz).symm.trans hs
  have hL (t : ↥(Realization Δ)) : L t.1 ≠ 0 := by
    intro hn
    obtain ⟨s, hs, hz, _⟩ := t.2.2
    have ht : t.1 = 0 := same_face_coefficients (h.2.2.1 s hs) hz (fun _ _ => rfl)
      (by simpa [L] using hn)
    have ht1 := hsum t
    rw [ht] at ht1
    simp at ht1
  let f (t : ↥(Realization Δ)) : ↥(sphere (0 : V) 1) :=
    ⟨NormedSpace.normalize (L t.1), mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (hL t))⟩
  have hcontL : Continuous (fun t : ↥(Realization Δ) => L t.1) :=
    continuous_finsetSum _ fun a _ =>
      ((continuous_apply a).comp continuous_subtype_val).smul continuous_const
  have hcont : Continuous f :=
    ((hcontL.norm.inv₀ (fun t => norm_ne_zero_iff.mpr (hL t))).smul hcontL).subtype_mk _
  have hinj : Function.Injective f := by
    intro t u he
    obtain ⟨s, hs, ht0, _⟩ := t.2.2
    obtain ⟨c, hc, hu0, _⟩ := u.2.2
    let p (x : ↥(Realization Δ)) (a : A) : ℝ := ‖L x.1‖⁻¹ * x.1 a
    have hp (x : ↥(Realization Δ)) (a : A) : 0 ≤ p x a :=
      mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (x.2.1 a)
    have he' : L (p t) = L (p u) := by
      rw [hscale, hscale]
      exact congrArg Subtype.val he
    have hpu : p t = p u := fan_coefficients h hs hc (fun a _ => hp t a)
      (fun a _ => hp u a) (fun a ha => by simp [p, ht0 a ha])
      (fun a ha => by simp [p, hu0 a ha]) he'
    have hnorm : ‖L t.1‖⁻¹ = ‖L u.1‖⁻¹ := by
      have hn := congrArg (fun x : A → ℝ => ∑ a, x a) hpu
      simpa only [p, ← Finset.mul_sum, hsum, mul_one] using hn
    apply Subtype.ext
    funext a
    have ha : ‖L t.1‖⁻¹ * t.1 a = ‖L u.1‖⁻¹ * u.1 a := congrFun hpu a
    rw [← hnorm] at ha
    exact mul_left_cancel₀ (inv_ne_zero (norm_ne_zero_iff.mpr (hL t))) ha
  have hsurj : Function.Surjective f := by
    intro v
    have hv : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    have hv0 : v.1 ≠ 0 := by
      intro he
      simp [he] at hv
    obtain ⟨s, hs, q, hq, hqv⟩ := h.2.2.2.2 v.1 (Submodule.mem_top)
    let u (a : A) : ℝ := if a ∈ s then q a else 0
    have hu (a : A) : 0 ≤ u a := by
      by_cases ha : a ∈ s <;> simp [u, ha, hq]
    have hu0 (a : A) (ha : a ∉ s) : u a = 0 := ite_eq_right ha
    have hLu : L u = v.1 := by
      change (∑ a, u a • r a) = v.1
      rw [← sum_rays_supported r hu0, hqv]
      exact Finset.sum_congr rfl fun a ha => by rw [show u a = q a from ite_eq_left ha]
    let total : ℝ := ∑ a, u a
    have htotal : 0 < total := by
      by_contra! hn
      have hu_eq : u = 0 := by
        funext a
        have hle : u a ≤ total := Finset.single_le_sum (fun a _ => hu a) (Finset.mem_univ a)
        exact le_antisymm (hle.trans hn) (hu a)
      apply hv0
      rw [← hLu, hu_eq]
      simp [L]
    let t (a : A) : ℝ := total⁻¹ * u a
    have ht0 (a : A) (ha : a ∉ s) : t a = 0 := by simp [t, hu0 a ha]
    have ht : t ∈ Realization Δ := by
      refine ⟨fun a => mul_nonneg (inv_nonneg.mpr htotal.le) (hu a), s, hs, ht0, ?_⟩
      rw [sum_supported ht0]
      change (∑ a, total⁻¹ * u a) = 1
      rw [← Finset.mul_sum, inv_mul_cancel₀ htotal.ne']
    refine ⟨⟨t, ht⟩, Subtype.ext ?_⟩
    change NormedSpace.normalize (L t) = v.1
    rw [show L t = total⁻¹ • L u from hscale _ _, hLu,
      NormedSpace.normalize_smul_of_pos (inv_pos.mpr htotal),
      NormedSpace.normalize_eq_self_of_norm_eq_one hv]
  let : CompactSpace ↥(Realization Δ) := isCompact_iff_compactSpace.mp (compact_barycentric Δ)
  exact ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩)⟩

/-- Transport the fan by linear coordinates on its span and use the Euclidean norm there. -/
private theorem fan_sphere {A U : Type} [LinearOrder A] [Fintype A] [AddCommGroup U] [Module ℝ U]
    {E : Submodule ℝ U} [FiniteDimensional ℝ E] {r : A → U} {Δ : Finset (Finset A)}
    (h : F75.IsCompleteFan E r Δ) :
    Nonempty (↥(Realization Δ) ≃ₜ ↥(sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1)) := by
  let V := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E ≃ₗ[ℝ] V :=
    (Module.finBasis ℝ E).equivFun.trans (WithLp.linearEquiv 2 ℝ _).symm
  let f : U →ₗ[ℝ] V := e.toLinearMap.comp E.subtype.leftInverse
  let g : V →ₗ[ℝ] U := E.subtype.comp e.symm.toLinearMap
  have hl (x : E) : E.subtype.leftInverse (E.subtype x) = x :=
    LinearMap.leftInverse_apply_of_inj E.ker_subtype x
  have hgf (x : U) (hx : x ∈ E) : g (f x) = x := by
    change E.subtype (e.symm (e (E.subtype.leftInverse (E.subtype ⟨x, hx⟩)))) = x
    rw [hl, e.symm_apply_apply]
    rfl
  have hfg (y : V) : f (g y) = y := by
    change e (E.subtype.leftInverse (E.subtype (e.symm y))) = y
    rw [hl, e.apply_symm_apply]
  let r' (a : A) : V := f (r a)
  have hsum (s : Finset A) (hs : s ∈ Δ) (t : A → ℝ) :
      g (∑ a ∈ s, t a • r' a) = ∑ a ∈ s, t a • r a := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun a ha => by
      rw [map_smul, show g (r' a) = r a from hgf (r a) (h.2.1 s hs a ha)]
  have hcone (s : Finset A) (hs : s ∈ Δ) (y : V) :
      y ∈ F75.coneOf r' s ↔ g y ∈ F75.coneOf r s := by
    constructor
    · rintro ⟨t, ht, he⟩
      exact ⟨t, ht, (congrArg g he).trans (hsum s hs t)⟩
    · rintro ⟨t, ht, he⟩
      refine ⟨t, ht, ?_⟩
      have he' := congrArg f (he.trans (hsum s hs t).symm)
      simpa only [hfg] using he'
  apply barycentric_sphere (r := r')
  refine ⟨h.1, fun _ _ _ _ => Submodule.mem_top, ?_, ?_, ?_⟩
  · intro s hs
    change LinearIndepOn ℝ r' (s : Set A)
    apply linearIndepOn_finset_iffₛ.mpr
    intro t u he
    apply linearIndepOn_finset_iffₛ.mp (h.2.2.1 s hs) t u
    exact (hsum s hs t).symm.trans ((congrArg g he).trans (hsum s hs u))
  · intro s hs t ht
    ext y
    change (y ∈ F75.coneOf r' s ∧ y ∈ F75.coneOf r' t) ↔ y ∈ F75.coneOf r' (s ∩ t)
    rw [hcone s hs, hcone t ht, hcone (s ∩ t) (h.1.2 s hs _ Finset.inter_subset_left),
      ← h.2.2.2.1 s hs t ht]
    rfl
  · intro y _
    obtain ⟨s, hs, hy⟩ := h.2.2.2.2 (g y) (e.symm y).2
    exact ⟨s, hs, (hcone s hs y).mpr hy⟩

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

/-- The orbit rays of a Coxeter action form a complete fan in its fixed subspace. -/
private theorem cox_action_sphere (Q : CoxFactor) [LinearOrder (CoxVertex Q.cs)]
    (w : Q.G) (d : Equiv.Perm Q.B) (hd : ∀ i j, Q.M (d i) (d j) = Q.M i j) :
    Nonempty (↥(Realization (orbitC (coxeterComplex Q.cs) (F75.coxAct Q.cs w d hd))) ≃ₜ
      ↥(sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ
        (LinearMap.ker ((ρ Q.cs w).comp (Finsupp.lmapDomain ℝ ℝ d) - LinearMap.id))))) 1)) := by
  obtain ⟨ω, hω⟩ := F37.Glue.exists_isFundamentalWeights Q.cs
  let r := HXT28.coxRay Q.cs ω
  let σ := (ρ Q.cs w).comp (Finsupp.lmapDomain ℝ ℝ d)
  let π := Equiv.ofBijective (HXT29.coxAct Q.cs w d hd) (HXT29.coxAct_bijective Q.cs w d hd)
  have hF : HXT22.IsCompleteFan (⊤ : Submodule ℝ (Q.B →₀ ℝ)) r (coxeterComplex Q.cs) :=
    HXT28.coxeterFan_isCompleteFan Q.cs ω hω
  have hr : ∀ c ∈ coxeterComplex Q.cs, ∀ a ∈ c, r (π a) = σ (r a) := by
    intro _ _ a _
    exact HXT29.coxAct_ray Q.cs w d hd ω hω a
  have hfaces : ∀ c ∈ coxeterComplex Q.cs, c.image π ∈ coxeterComplex Q.cs :=
    HXT29.coxAct_face Q.cs w d hd
  have hf := HXT22.isCompleteFan_trace hF σ π hr hfaces
  have hfix : HXT22.fixIn (⊤ : Submodule ℝ (Q.B →₀ ℝ)) σ =
      LinearMap.ker (σ - LinearMap.id) := top_inf_eq _
  rw [hfix] at hf
  let : Finite (AtomOf (CoxVertex Q.cs)) := Finite.of_injective AtomOf.val (by
    rintro ⟨a⟩ ⟨b⟩ he
    cases he
    rfl)
  let : Fintype (AtomOf (CoxVertex Q.cs)) := Fintype.ofFinite _
  exact fan_sphere (show F75.IsCompleteFan _ _ _ from hf)

private theorem sigW_sphere (Q : CoxFactor) [LinearOrder (CoxVertex Q.cs)] (w : Q.G) :
    Nonempty (↥(Realization (P5C511I.SigW Q w)) ≃ₜ
      ↥(sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ
        (LinearMap.ker (ρ Q.cs w - LinearMap.id))))) 1)) := by
  have h := cox_action_sphere Q w (1 : Equiv.Perm Q.B) (fun _ _ => rfl)
  have hid : Finsupp.lmapDomain ℝ ℝ (1 : Equiv.Perm Q.B) =
      (LinearMap.id : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) := Finsupp.lmapDomain_id ℝ ℝ
  rw [hid, LinearMap.comp_id] at h
  exact h

private theorem neg_kernel (Q : CoxFactor) (w w0 : Q.G) (ι : Equiv.Perm Q.B)
    (hι : ∀ i j, Q.M (ι i) (ι j) = Q.M i j)
    (hw0 : ∀ v : Q.B →₀ ℝ, ρ Q.cs w0 v = -(Finsupp.lmapDomain ℝ ℝ ι v)) :
    LinearMap.ker ((ρ Q.cs (w * w0)).comp (Finsupp.lmapDomain ℝ ℝ ι) - LinearMap.id) =
      LinearMap.ker (ρ Q.cs w + LinearMap.id) := by
  obtain ⟨ω, hω⟩ := F37.Glue.exists_isFundamentalWeights Q.cs
  have hop (i : Q.B) : ρ Q.cs w0 (ω i) = -ω (ι i) := by
    rw [hw0, Finsupp.lmapDomain_apply, HXT29.mapDomain_fundamentalWeights ι hι ω hω]
  have hi (i : Q.B) : ι (ι i) = i := by
    have hr : HXT28.coxRay Q.cs ω ⟨i, QuotientGroup.mk (w0 * w0)⟩ =
        HXT28.coxRay Q.cs ω ⟨ι (ι i), QuotientGroup.mk 1⟩ := by
      rw [HXT28.coxRay_mk Q.cs ω hω, HXT28.coxRay_mk Q.cs ω hω,
        F16.Glue.geometricRepresentation_mul_apply, hop, map_neg, hop, neg_neg,
        F16.Glue.geometricRepresentation_one_apply]
    exact (congrArg Sigma.fst (HXT28.coxRay_injective Q.cs ω hω hr)).symm
  have hσ : (ρ Q.cs (w * w0)).comp (Finsupp.lmapDomain ℝ ℝ ι) = -(ρ Q.cs w) := by
    apply LinearMap.ext
    intro v
    change ρ Q.cs (w * w0) (Finsupp.mapDomain ι v) = -(ρ Q.cs w v)
    rw [F16.Glue.geometricRepresentation_mul_apply, hw0, Finsupp.lmapDomain_apply,
      ← Finsupp.mapDomain_comp, show ((ι : Q.B → Q.B) ∘ ι) = id from funext hi,
      Finsupp.mapDomain_id, map_neg]
  rw [hσ, show -(ρ Q.cs w) - LinearMap.id = -(ρ Q.cs w + LinearMap.id) by abel,
    LinearMap.ker_neg]

private theorem sigNeg_sphere (Q : CoxFactor) [LinearOrder (CoxVertex Q.cs)] (w w0 : Q.G)
    (ι : Equiv.Perm Q.B) (hι : ∀ i j, Q.M (ι i) (ι j) = Q.M i j)
    (hw0 : ∀ v : Q.B →₀ ℝ, ρ Q.cs w0 v = -(Finsupp.lmapDomain ℝ ℝ ι v)) :
    Nonempty (↥(Realization (P5C511J.SigNeg Q w w0 ι hι)) ≃ₜ
      ↥(sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ
        (LinearMap.ker (ρ Q.cs w + LinearMap.id))))) 1)) := by
  have h := cox_action_sphere Q (w * w0) ι hι
  rw [neg_kernel Q w w0 ι hι hw0] at h
  exact h

end HXP5C511SAux

theorem P5C511S.unitProof_P5C511S : P5C511S.UNIT_P5C511S := by
  constructor
  · intro Q w _ _
    exact HXP5C511SAux.sigW_sphere Q w
  · intro Q w w0 ι hι hw0 _ _
    exact HXP5C511SAux.sigNeg_sphere Q w w0 ι hι hw0
