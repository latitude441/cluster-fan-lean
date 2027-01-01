/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fussclren
public import Library.Steps.Fussa1poly
public import Library.Steps.A3poly
public import Library.Steps.Fanend

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- Statement numbers in the comments of this file are those of an earlier version of the text, unless the comment names the fan paper or the geometry paper.
`ClusterFan/CORRESPONDENCE.md` gives the present numbers. -/

/-! # Tools for the classification: fans that agree under a linear map, homogeneity, and the diagrams with few reflections -/

namespace FUSSCLASS

open F1 F16 F74 FUSS FUSSRED FUSSNP
open FANATYPEA (IsPolytope0)

attribute [local instance high] Finset.decidableDforallFinset

/-- **the fan with the rays `r a` and the ray sets `Φ` is polytopal**: there is a function that is linear on each cone, convex, and strictly convex on the fan; the fan is the fan of the faces of
a convex polytope `P` with `0` inside (`FANATYPEA.IsPolytope0`: `P` is the convex hull of a finite set, and each vector has a positive multiple in `P`); and it is the normal fan of the convex hull of a finite set of
linear functions. -/
def Polytopal {U : Type} [AddCommGroup U] [Module ℝ U] {ι : Type} [LinearOrder ι] (r : ι → U) (Φ : Finset (Finset ι)) : Prop :=
  (∃ f : U → ℝ, LinearOnFan r Φ f ∧ ConvexOn ℝ Set.univ f ∧ StrictlyConvexOnFan r Φ f) ∧
    (∃ P : Set U, IsPolytope0 P ∧ IsFaceFan r Φ P) ∧
    ∃ S : Set (U →ₗ[ℝ] ℝ), S.Finite ∧ IsNormalFan r Φ (convexHull ℝ S)

section Gen
variable {U U' : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup U'] [Module ℝ U'] {ι κ : Type} [LinearOrder ι] [LinearOrder κ] {r : ι → U} {r' : κ → U'}
  {Φ : Finset (Finset ι)} {Φ' : Finset (Finset κ)}

theorem facets_im {T : ι → κ} (hT : Function.Injective T) : facets (Φ.image fun c => c.image T) = (facets Φ).image fun c => c.image T := by
  have inj := Finset.image_injective hT
  ext d
  simp only [facets, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨c, hc, rfl⟩, h⟩
    exact ⟨c, ⟨hc, fun t ht hct => inj (h _ ⟨t, ht, rfl⟩ (Finset.image_subset_image hct))⟩, rfl⟩
  · rintro ⟨c, ⟨hc, h⟩, rfl⟩
    refine ⟨⟨c, hc, rfl⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩ hct
    exact congrArg _ (h t ht ((Finset.image_subset_image_iff hT).1 hct))

theorem facet_over {c : Finset ι} (hc : c ∈ Φ) : ∃ d ∈ facets Φ, c ⊆ d := by
  obtain ⟨d, hd, hmax⟩ := (Φ.filter fun d => c ⊆ d).exists_max_image Finset.card ⟨c, Finset.mem_filter.2 ⟨hc, Finset.Subset.refl _⟩⟩
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hd
  exact ⟨d, Finset.mem_filter.2 ⟨h1, fun t ht hdt => Finset.eq_of_subset_of_card_le hdt (hmax t (Finset.mem_filter.2 ⟨ht, h2.trans hdt⟩))⟩, h2⟩

/-- the two fans have the same cones, up to the linear map `E` -/
def Same (E : U ≃ₗ[ℝ] U') (r : ι → U) (Φ : Finset (Finset ι)) (r' : κ → U') (Φ' : Finset (Finset κ)) : Prop :=
  (∀ c ∈ Φ, ∃ d ∈ Φ', coneOf r' d = E '' coneOf r c) ∧ (∀ d ∈ Φ', ∃ c ∈ Φ, coneOf r' d = E '' coneOf r c) ∧
    ∀ c ∈ facets Φ, ∃ d ∈ facets Φ', coneOf r' d = E '' coneOf r c

theorem same_im {T : ι → κ} (hT : Function.Injective T) (E : U ≃ₗ[ℝ] U') (h : ∀ c ∈ Φ, ∀ a ∈ c, r' (T a) = E (r a)) : Same E r Φ r' (Φ.image fun c => c.image T) := by
  have co : ∀ c ∈ Φ, coneOf r' (c.image T) = E '' coneOf r c := fun c hc => by
    rw [FANONE.cone_im (ρ := fun a => E (r a)) hT (h c hc)]
    ext z; constructor
    · rintro ⟨l, hl, rfl⟩
      exact ⟨_, ⟨l, hl, rfl⟩, by rw [map_sum]; simp only [map_smul]⟩
    · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
      exact ⟨l, hl, by rw [map_sum]; simp only [map_smul]⟩
  refine ⟨fun c hc => ⟨_, Finset.mem_image_of_mem _ hc, co c hc⟩, fun d hd => ?_, fun c hc => ⟨c.image T, ?_, co c (Finset.mem_filter.1 hc).1⟩⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hd
    exact ⟨c, hc, co c hc⟩
  · rw [facets_im hT]; exact Finset.mem_image_of_mem _ hc

theorem same_symm {T : ι → κ} (hT : Function.Injective T) (E : U ≃ₗ[ℝ] U') (h : ∀ c ∈ Φ, ∀ a ∈ c, r' (T a) = E (r a)) : Same E.symm r' (Φ.image fun c => c.image T) r Φ := by
  obtain ⟨h1, h2, -⟩ := same_im hT E h
  have key : ∀ {A : Set U} {C : Set U'}, C = E '' A → A = E.symm '' C := fun {A C} h => by
    rw [h, Set.image_image]; simp
  refine ⟨fun d hd => ?_, fun c hc => ?_, fun d hd => ?_⟩
  · obtain ⟨c, hc, e⟩ := h2 d hd; exact ⟨c, hc, key e⟩
  · obtain ⟨d, hd, e⟩ := h1 c hc; exact ⟨d, hd, key e⟩
  · rw [facets_im hT] at hd
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hd
    refine ⟨c, hc, ?_⟩
    obtain ⟨d, -, -⟩ := h1 c (Finset.mem_filter.1 hc).1
    have co : coneOf r' (c.image T) = E '' coneOf r c := by
      rw [FANONE.cone_im (ρ := fun a => E (r a)) hT (h c (Finset.mem_filter.1 hc).1)]
      ext z; constructor
      · rintro ⟨l, hl, rfl⟩
        exact ⟨_, ⟨l, hl, rfl⟩, by rw [map_sum]; simp only [map_smul]⟩
      · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
        exact ⟨l, hl, by rw [map_sum]; simp only [map_smul]⟩
    exact key co

variable {E : U ≃ₗ[ℝ] U'} (S : Same E r Φ r' Φ')
include S

theorem lin_pull {f : U' → ℝ} (h : LinearOnFan r' Φ' f) : LinearOnFan r Φ (f ∘ E) := fun c hc => by
  obtain ⟨d, hd, e⟩ := S.1 c hc
  obtain ⟨L, hL⟩ := h d hd
  exact ⟨L ∘ₗ E.toLinearMap, fun z hz => hL (E z) (by rw [e]; exact ⟨z, hz, rfl⟩)⟩

theorem str_pull {f : U' → ℝ} (h : StrictlyConvexOnFan r' Φ' f) : StrictlyConvexOnFan r Φ (f ∘ E) := by
  refine ⟨fun z z' => by simp only [Function.comp, map_add]; exact h.1 _ _, fun z z' h1 => ?_⟩
  simp only [Function.comp, map_add] at h1
  obtain ⟨d, hd, h2, h3⟩ := h.2 _ _ h1
  obtain ⟨c, hc, e⟩ := S.2.1 d hd
  rw [e] at h2 h3
  exact ⟨c, hc, by simpa using h2, by simpa using h3⟩

theorem face_pull {P : Set U'} (h : IsFaceFan r' Φ' P) : IsFaceFan r Φ (E ⁻¹' P) := fun c hc => by
  obtain ⟨d, hd, e⟩ := S.2.2 c hc
  obtain ⟨L, h1, h2⟩ := h d hd
  refine ⟨L ∘ₗ E.toLinearMap, fun p hp => h1 _ hp, ?_⟩
  ext z
  have : z ∈ coneOf r c ↔ E z ∈ coneOf r' d := by rw [e]; simp
  rw [this, h2]
  constructor
  · rintro ⟨t, ht, p, hp, h3, h4⟩
    exact ⟨t, ht, E.symm p, by simpa using hp, by simpa using h3, E.injective (by rw [h4, map_smul, E.apply_symm_apply])⟩
  · rintro ⟨t, ht, p, hp, h3, rfl⟩
    exact ⟨t, ht, E p, hp, h3, map_smul _ _ _⟩

/-- the linear functions, moved by `E` -/
theorem norm_pull {Q : Set (U' →ₗ[ℝ] ℝ)} (h : IsNormalFan r' Φ' Q) : IsNormalFan r Φ ((fun L : U' →ₗ[ℝ] ℝ => L ∘ₗ E.toLinearMap) '' Q) := fun c hc => by
  obtain ⟨d, hd, e⟩ := S.2.2 c hc
  obtain ⟨p, h1, h2⟩ := h d hd
  refine ⟨_, ⟨p, h1, rfl⟩, ?_⟩
  ext z
  have : z ∈ coneOf r c ↔ E z ∈ coneOf r' d := by rw [e]; simp
  rw [this, h2]
  constructor
  · rintro h3 _ ⟨q, hq, rfl⟩; exact h3 q hq
  · exact fun h3 q hq => h3 _ ⟨q, hq, rfl⟩

theorem poly_pull (h : Polytopal r' Φ') : Polytopal r Φ := by
  obtain ⟨⟨f, h1, h2, h3⟩, ⟨P, ⟨⟨A, h4, h5⟩, h6⟩, h7⟩, Q, h8, h9⟩ := h
  refine ⟨⟨f ∘ E, lin_pull S h1, h2.comp_linearMap E.toLinearMap, str_pull S h3⟩, ⟨_, ⟨⟨E.symm '' A, h4.image _, ?_⟩, fun z => ?_⟩, face_pull S h7⟩, _, h8.image (fun L : U' →ₗ[ℝ] ℝ => L ∘ₗ E.toLinearMap), ?_⟩
  · have := E.symm.toLinearMap.image_convexHull A
    rw [h5, ← LinearEquiv.image_symm_eq_preimage]; exact this
  · obtain ⟨t, ht, h⟩ := h6 (E z)
    exact ⟨t, ht, by change E _ ∈ P; rwa [map_smul]⟩
  · have := (LinearMap.lcomp ℝ ℝ E.toLinearMap).image_convexHull Q
    have h10 := norm_pull S h9
    change IsNormalFan r Φ ((LinearMap.lcomp ℝ ℝ E.toLinearMap) '' convexHull ℝ Q) at h10
    rw [this] at h10; exact h10

end Gen

/-- the rigid case goes to a fan with the same cones -/
theorem rigid_pull {U : Type} [AddCommGroup U] [Module ℝ U] {ι κ : Type} [LinearOrder ι] [LinearOrder κ] {r : ι → U} {r' : κ → U} {Φ : Finset (Finset ι)} {Φ' : Finset (Finset κ)}
    (S : Same (LinearEquiv.refl ℝ U) r Φ r' Φ') (h : NotPolytopal r Φ) : NotPolytopal r' Φ' ∨ ¬ Same (LinearEquiv.refl ℝ U) r' Φ' r Φ := by
  by_cases S' : Same (LinearEquiv.refl ℝ U) r' Φ' r Φ
  · refine Or.inl ⟨fun f h1 h2 => h.1 f (lin_pull S h1) h2, fun ⟨f, h1, h2⟩ => h.2.1 ⟨_, lin_pull S h1, str_pull S h2⟩, fun ⟨P, h1⟩ => h.2.2.1 ⟨_, face_pull S h1⟩, fun ⟨P, h1⟩ => h.2.2.2 ⟨_, norm_pull S h1⟩⟩
  · exact Or.inr S'

section Fan
variable {U : Type} [AddCommGroup U] [Module ℝ U] {ι : Type} [LinearOrder ι] {r : ι → U} {Φ : Finset (Finset ι)}

theorem homog (hF : IsCompleteFan ⊤ r Φ) {f : U → ℝ} (h : LinearOnFan r Φ f) {t : ℝ} (ht : 0 ≤ t) (z : U) : f (t • z) = t * f z := by
  obtain ⟨c, hc, l, hl, hz⟩ := hF.2.2.2.2 z trivial
  obtain ⟨L, hL⟩ := h c hc
  rw [hL z ⟨l, hl, hz⟩, hL (t • z) ⟨fun a => t * l a, fun a ha => mul_nonneg ht (hl a ha), by rw [hz, Finset.smul_sum]; simp only [smul_smul]⟩, map_smul, smul_eq_mul]

theorem conv_of (hF : IsCompleteFan ⊤ r Φ) {f : U → ℝ} (h : LinearOnFan r Φ f) (hs : ∀ z z', f (z + z') ≤ f z + f z') : ConvexOn ℝ Set.univ f :=
  ⟨convex_univ, fun x _ y _ a b ha hb _ => by rw [smul_eq_mul, smul_eq_mul, ← homog hF h ha, ← homog hF h hb]; exact hs _ _⟩

omit [LinearOrder ι] in
theorem cone_sub {c d : Finset ι} (h : c ⊆ d) : coneOf r c ⊆ coneOf r d := by
  classical
  rintro _ ⟨l, hl, rfl⟩
  refine ⟨fun a => if a ∈ c then l a else 0, fun a _ => ?_, ?_⟩
  · by_cases ha : a ∈ c
    · simp only [ha, ite_true]; exact hl a ha
    · simp only [ha, ite_false]; exact le_rfl
  · rw [← Finset.sum_subset h fun a _ ha => by simp [ha]]
    exact Finset.sum_congr rfl fun a ha => by simp [ha]

/-- the set `f ≤ 1` of a function that is linear on the cones has a positive multiple of each vector -/
theorem absorb (hF : IsCompleteFan ⊤ r Φ) {f : U → ℝ} (h : LinearOnFan r Φ f) (z : U) : ∃ t : ℝ, 0 < t ∧ f (t • z) ≤ 1 := by
  have h0 : 0 < |f z| + 1 := by positivity
  refine ⟨(|f z| + 1)⁻¹, inv_pos.2 h0, ?_⟩
  rw [homog hF h (inv_nonneg.2 h0.le), inv_mul_le_iff₀ h0, mul_one]
  linarith [le_abs_self (f z)]

/-- a complete fan that is the normal fan of some set is the normal fan of the convex hull of a finite set: one function for each maximal cone is enough -/
theorem norm_fin (hF : IsCompleteFan ⊤ r Φ) {Q : Set (U →ₗ[ℝ] ℝ)} (h : IsNormalFan r Φ Q) : ∃ S : Set (U →ₗ[ℝ] ℝ), S.Finite ∧ IsNormalFan r Φ (convexHull ℝ S) := by
  choose p h1 h2 using h
  refine ⟨Set.range fun c : {c // c ∈ facets Φ} => p c.1 c.2, Set.finite_range _, fun c hc => ⟨p c hc, subset_convexHull ℝ _ ⟨⟨c, hc⟩, rfl⟩, Set.Subset.antisymm (fun z hz q hq => ?_) fun z hz => ?_⟩⟩
  · have hcv : Convex ℝ {q : U →ₗ[ℝ] ℝ | q z ≤ p c hc z} := convex_halfSpace_le (f := fun q : U →ₗ[ℝ] ℝ => q z) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _
    refine convexHull_min ?_ hcv hq
    rintro _ ⟨d, rfl⟩
    rw [h2 c hc] at hz
    exact hz _ (h1 d.1 d.2)
  · obtain ⟨c0, hc0, hz0⟩ := hF.2.2.2.2 z trivial
    obtain ⟨d, hd, hcd⟩ := facet_over hc0
    have hzd : z ∈ coneOf r d := cone_sub hcd hz0
    rw [h2 d hd] at hzd
    rw [h2 c hc]
    exact fun q hq => (hzd q hq).trans (hz _ (subset_convexHull ℝ _ ⟨⟨d, hd⟩, rfl⟩))

/-- a function that is strictly convex on the fan is linear only if the space is `0`: `z` and `-z` would lie in one cone -/
theorem not_linear (hF : IsCompleteFan ⊤ r Φ) {f : U → ℝ} (h : StrictlyConvexOnFan r Φ f) {L : U →ₗ[ℝ] ℝ} (hL : ∀ z, f z = L z) (z : U) : z = 0 := by
  obtain ⟨c, hc, ⟨l, hl, e1⟩, ⟨l', hl', e2⟩⟩ := h.2 z (-z) (by rw [hL, hL, hL, map_add])
  have e3 : ∑ a ∈ c, (l a + l' a) • r a = 0 := by
    rw [Finset.sum_congr rfl fun a _ => add_smul (l a) (l' a) (r a), Finset.sum_add_distrib, ← e1, ← e2, add_neg_cancel]
  have e4 : ∀ a ∈ c, l a + l' a = 0 := linearIndepOn_finset_iff.1 (hF.2.2.1 c hc) _ e3
  rw [e1]
  refine Finset.sum_eq_zero fun a ha => ?_
  have h5 := e4 a ha; have h6 := hl a ha; have h7 := hl' a ha
  rw [show l a = 0 by linarith, zero_smul]

end Fan
end FUSSCLASS
