/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base051.IsoApiAux4
public import Library.Base051.Base
public import Library.Base051.DihApi
public import Library.Base044.MainOpt
public import Library.Base047.Main
public import Library.Base047.MainOpt
public import Library.Base020.Main
public import Library.Base020.Glue
public import Library.Base016.Main
public import Library.Base018.Main
public import Library.Base009.Main
public import Library.Base009.Glue
public import Library.Base008.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F51

namespace IsoApiAux6

open F1 F16 F18 IsoApiAux1 IsoApiAux2

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Link

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
  {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'}

/-- `mapDomain e v` has `i`-th coordinate `0` when `i` is not in the range of `e`. -/
theorem mapDomain_apply_notin {e : B' → B} {i : B} (hr : ∀ k, k ≠ i ↔ ∃ k', e k' = k) (v : B' →₀ ℝ) :
    (Finsupp.mapDomain e v) i = 0 := by
  apply Finsupp.mapDomain_notin_range
  rintro ⟨k', hk'⟩
  exact ((hr i).2 ⟨k', hk'⟩) rfl

open Classical in
/-- `u ∈ Φ_{≥-1}` with `u_i = 0` iff `u = e(v)`,
`v ∈ Φ_{≥-1}(B')`. -/
theorem link_vertices {cs : CoxeterSystem M W} {χ : Bicolouring cs} (hC1 : CompatC1 χ) (hC5 : LinkNegC5 χ)
    (i : B) {cs' : CoxeterSystem M' W'} (χ' : Bicolouring cs') (e : B' → B) (he : Function.Injective e)
    (hr : ∀ k, k ≠ i ↔ ∃ k', e k' = k) (hM : ∀ k l, M' k l = M (e k) (e l))
    (hc : ∀ k, χ'.colour k = χ.colour (e k)) (u : B →₀ ℝ) :
    (u ∈ aPos cs ∧ u i = 0) ↔ ∃ v ∈ aPos cs', u = Finsupp.mapDomain e v := by
  constructor
  · rintro ⟨hu, hui⟩
    have hne : (-simpleRoot i : B →₀ ℝ) ≠ u := by
      intro h
      have := congrArg (fun w : B →₀ ℝ => w i) h
      simp only [negSimple_apply_self] at this
      rw [hui] at this
      norm_num at this
    have hcomp : Compat χ (-simpleRoot i) u := (compat_negSimple_iff hC1 i hu).2 hui
    have hpair := (pair_mem_gammaC_iff hC1 (negSimple_mem_aPos cs i) hu hne).2 hcomp
    obtain ⟨g, hg, hfg⟩ := (hC5 i cs' χ' e he hr hM hc {-simpleRoot i, u}).1 ⟨hpair, by simp⟩
    have hu_mem : u ∈ insert (-simpleRoot i) (g.image (Finsupp.mapDomain e)) := by
      rw [← hfg]; simp
    rw [Finset.mem_insert] at hu_mem
    rcases hu_mem with h | h
    · exact absurd h.symm hne
    · rw [Finset.mem_image] at h
      obtain ⟨v, hvg, hv⟩ := h
      exact ⟨v, ((mem_gammaC χ' g).1 hg).1 hvg, hv.symm⟩
  · rintro ⟨v, hv, rfl⟩
    have hsing : ({v} : Finset (B' →₀ ℝ)) ∈ gammaC χ' := by
      rw [mem_gammaC]
      refine ⟨by simpa using hv, ?_⟩
      intro a ha b hb hab
      simp only [Finset.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hab
    obtain ⟨hf, hmem⟩ := (hC5 i cs' χ' e he hr hM hc
      (insert (-simpleRoot i) (Finset.image (Finsupp.mapDomain e : (B' →₀ ℝ) → B →₀ ℝ) {v}))).2
      ⟨{v}, hsing, rfl⟩
    refine ⟨?_, mapDomain_apply_notin hr v⟩
    have hsub := ((mem_gammaC χ _).1 hf).1
    apply hsub
    simp

open Classical in
/-- `f ∈ Γ(χ')` iff `{-α_i} ∪ e(f) ∈ Γ(χ)`, for `f ⊆ Φ_{≥-1}(B')`. -/
theorem link_face_iff {cs : CoxeterSystem M W} {χ : Bicolouring cs} (hC1 : CompatC1 χ)
    (hC5 : LinkNegC5 χ) (i : B) {cs' : CoxeterSystem M' W'} (χ' : Bicolouring cs') (e : B' → B)
    (he : Function.Injective e) (hr : ∀ k, k ≠ i ↔ ∃ k', e k' = k) (hM : ∀ k l, M' k l = M (e k) (e l))
    (hc : ∀ k, χ'.colour k = χ.colour (e k)) (f : Finset (B' →₀ ℝ)) (hf : f ⊆ aPos cs') :
    f ∈ gammaC χ' ↔ insert (-simpleRoot i) (f.image (Finsupp.mapDomain e)) ∈ gammaC χ := by
  have hinj : Function.Injective (Finsupp.mapDomain e : (B' →₀ ℝ) → B →₀ ℝ) :=
    Finsupp.mapDomain_injective he
  have hnot : ∀ v ∈ aPos cs', Finsupp.mapDomain e v ≠ -simpleRoot i := by
    intro v _ h
    have := congrArg (fun w : B →₀ ℝ => w i) h
    simp only [negSimple_apply_self] at this
    rw [mapDomain_apply_notin hr v] at this
    norm_num at this
  constructor
  · intro hfΓ
    exact ((hC5 i cs' χ' e he hr hM hc _).2 ⟨f, hfΓ, rfl⟩).1
  · intro hΦ
    obtain ⟨g, hg, hfg⟩ := (hC5 i cs' χ' e he hr hM hc _).1 ⟨hΦ, by simp⟩
    have hgA : g ⊆ aPos cs' := ((mem_gammaC χ' g).1 hg).1
    have hfg' : f = g := by
      ext v
      constructor
      · intro hv
        have h1 : Finsupp.mapDomain e v ∈ insert (-simpleRoot i) (g.image (Finsupp.mapDomain e)) := by
          rw [← hfg]
          apply Finset.mem_insert_of_mem
          exact Finset.mem_image_of_mem _ hv
        rw [Finset.mem_insert] at h1
        rcases h1 with h | h
        · exact absurd h (hnot v (hf hv))
        · rw [Finset.mem_image] at h
          obtain ⟨v'', hv'', hvv⟩ := h
          rw [← hinj hvv]
          exact hv''
      · intro hv
        have h1 : Finsupp.mapDomain e v ∈ insert (-simpleRoot i) (f.image (Finsupp.mapDomain e)) := by
          rw [hfg]
          apply Finset.mem_insert_of_mem
          exact Finset.mem_image_of_mem _ hv
        rw [Finset.mem_insert] at h1
        rcases h1 with h | h
        · exact absurd h (hnot v (hgA hv))
        · rw [Finset.mem_image] at h
          obtain ⟨v'', hv'', hvv⟩ := h
          rw [← hinj hvv]
          exact hv''
    rw [hfg']
    exact hg

end Link

section LinkIso

variable {B W B₂ W₂ : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] [Group W₂]
  {M₂ : CoxeterMatrix B₂} [Fintype B₂] [Finite W₂]
  {B' W' B₂' W₂' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'}
  [Fintype B₂'] [Group W₂'] [Finite W₂'] {M₂' : CoxeterMatrix B₂'}

open Classical in
/-- an isomorphism `G` of cluster
complexes with `G(-α_i) = -α_{i₂}` induces an isomorphism `Γ(χ') → Γ(χ₂')` of the sub-complexes on `B ∖ {i}` and
`B₂ ∖ {i₂}`, compatible with the embeddings. -/
theorem link_iso {cs : CoxeterSystem M W} {χ : Bicolouring cs} {cs₂ : CoxeterSystem M₂ W₂}
    {χ₂ : Bicolouring cs₂} (hC1 : CompatC1 χ) (hC5 : LinkNegC5 χ) (hC1₂ : CompatC1 χ₂) (hC5₂ : LinkNegC5 χ₂)
    {G : (B →₀ ℝ) → (B₂ →₀ ℝ)} (hG : GIso χ χ₂ G) (i : B) (i₂ : B₂)
    (hGα : G (-simpleRoot i) = -simpleRoot i₂)
    {cs' : CoxeterSystem M' W'} (χ' : Bicolouring cs') (e : B' → B) (he : Function.Injective e)
    (hr : ∀ k, k ≠ i ↔ ∃ k', e k' = k) (hM : ∀ k l, M' k l = M (e k) (e l))
    (hc : ∀ k, χ'.colour k = χ.colour (e k))
    {cs₂' : CoxeterSystem M₂' W₂'} (χ₂' : Bicolouring cs₂') (e₂ : B₂' → B₂) (he₂ : Function.Injective e₂)
    (hr₂ : ∀ k, k ≠ i₂ ↔ ∃ k', e₂ k' = k) (hM₂ : ∀ k l, M₂' k l = M₂ (e₂ k) (e₂ l))
    (hc₂ : ∀ k, χ₂'.colour k = χ₂.colour (e₂ k)) :
    ∃ ft : (B' →₀ ℝ) → (B₂' →₀ ℝ), GIso χ' χ₂' ft ∧
      ∀ v ∈ aPos cs', Finsupp.mapDomain e₂ (ft v) = G (Finsupp.mapDomain e v) := by
  have hinj : Function.Injective (Finsupp.mapDomain e : (B' →₀ ℝ) → B →₀ ℝ) :=
    Finsupp.mapDomain_injective he
  have hinj₂ : Function.Injective (Finsupp.mapDomain e₂ : (B₂' →₀ ℝ) → B₂ →₀ ℝ) :=
    Finsupp.mapDomain_injective he₂
  have hnegA : (-simpleRoot i₂ : B₂ →₀ ℝ) ∈ aPos cs₂ := negSimple_mem_aPos cs₂ i₂
  have hex : ∀ v ∈ aPos cs', ∃ v' ∈ aPos cs₂', Finsupp.mapDomain e₂ v' = G (Finsupp.mapDomain e v) := by
    intro v hv
    have hu := (link_vertices hC1 hC5 i χ' e he hr hM hc (Finsupp.mapDomain e v)).2 ⟨v, hv, rfl⟩
    have hneu : (-simpleRoot i : B →₀ ℝ) ≠ Finsupp.mapDomain e v := by
      intro h
      have h1 := congrArg (fun w : B →₀ ℝ => w i) h
      simp only [negSimple_apply_self] at h1
      rw [hu.2] at h1
      norm_num at h1
    have hcomp : Compat χ (-simpleRoot i) (Finsupp.mapDomain e v) := (compat_negSimple_iff hC1 i hu.1).2 hu.2
    have h2 := ((GIso.compat_iff hC1 hC1₂ hG) (negSimple_mem_aPos cs i) hu.1 hneu).1 hcomp
    rw [hGα] at h2
    have hGu : G (Finsupp.mapDomain e v) ∈ aPos cs₂ := hG.1.mapsTo hu.1
    have h3 := (compat_negSimple_iff hC1₂ i₂ hGu).1 h2
    obtain ⟨v', hv', hv'eq⟩ :=
      (link_vertices hC1₂ hC5₂ i₂ χ₂' e₂ he₂ hr₂ hM₂ hc₂ (G (Finsupp.mapDomain e v))).1 ⟨hGu, h3⟩
    exact ⟨v', hv', hv'eq.symm⟩
  let ft : (B' →₀ ℝ) → (B₂' →₀ ℝ) := fun v =>
    if h : v ∈ aPos cs' then Classical.choose (hex v h) else 0
  have hft : ∀ v ∈ aPos cs', ft v ∈ aPos cs₂' ∧ Finsupp.mapDomain e₂ (ft v) = G (Finsupp.mapDomain e v) := by
    intro v hv
    simp only [ft, dif_pos hv]
    exact Classical.choose_spec (hex v hv)
  have hmaps : Set.MapsTo ft (aPos cs' : Set (B' →₀ ℝ)) (aPos cs₂' : Set (B₂' →₀ ℝ)) :=
    fun v hv => (hft v hv).1
  have hinjOn : Set.InjOn ft (aPos cs' : Set (B' →₀ ℝ)) := by
    intro v₁ hv₁ v₂ hv₂ h12
    have e1 := (hft v₁ hv₁).2
    have e2 := (hft v₂ hv₂).2
    rw [h12] at e1
    have hu₁ := ((link_vertices hC1 hC5 i χ' e he hr hM hc (Finsupp.mapDomain e v₁)).2 ⟨v₁, hv₁, rfl⟩).1
    have hu₂ := ((link_vertices hC1 hC5 i χ' e he hr hM hc (Finsupp.mapDomain e v₂)).2 ⟨v₂, hv₂, rfl⟩).1
    have : Finsupp.mapDomain e v₁ = Finsupp.mapDomain e v₂ :=
      hG.1.injOn hu₁ hu₂ (e1.symm.trans e2)
    exact hinj this
  have hsurj : Set.SurjOn ft (aPos cs' : Set (B' →₀ ℝ)) (aPos cs₂' : Set (B₂' →₀ ℝ)) := by
    intro v' hv'
    have hu' := (link_vertices hC1₂ hC5₂ i₂ χ₂' e₂ he₂ hr₂ hM₂ hc₂ (Finsupp.mapDomain e₂ v')).2 ⟨v', hv', rfl⟩
    obtain ⟨u, hu, hGu⟩ := hG.1.surjOn hu'.1
    have hne : (-simpleRoot i : B →₀ ℝ) ≠ u := by
      intro h
      rw [← h, hGα] at hGu
      have h1 := congrArg (fun w : B₂ →₀ ℝ => w i₂) hGu
      simp only [negSimple_apply_self] at h1
      rw [hu'.2] at h1
      norm_num at h1
    have hc2 : Compat χ₂ (-simpleRoot i₂) (G u) := by
      rw [hGu]; exact (compat_negSimple_iff hC1₂ i₂ hu'.1).2 hu'.2
    have hc1 : Compat χ (-simpleRoot i) u := by
      refine ((GIso.compat_iff hC1 hC1₂ hG) (negSimple_mem_aPos cs i) hu hne).2 ?_
      rw [hGα]; exact hc2
    have hui : u i = 0 := (compat_negSimple_iff hC1 i hu).1 hc1
    obtain ⟨v, hv, hveq⟩ := (link_vertices hC1 hC5 i χ' e he hr hM hc u).1 ⟨hu, hui⟩
    refine ⟨v, hv, ?_⟩
    apply hinj₂
    rw [(hft v hv).2, ← hveq, hGu]
  refine ⟨ft, ⟨⟨hmaps, hinjOn, hsurj⟩, ?_⟩, fun v hv => (hft v hv).2⟩
  intro f hf
  have hΦsub : insert (-simpleRoot i) (f.image (Finsupp.mapDomain e)) ⊆ aPos cs := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact negSimple_mem_aPos cs i
    · rw [Finset.mem_image] at hx
      obtain ⟨v, hv, rfl⟩ := hx
      exact ((link_vertices hC1 hC5 i χ' e he hr hM hc _).2 ⟨v, hf hv, rfl⟩).1
  have himg_sub : f.image ft ⊆ aPos cs₂' := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    exact (hft v (hf hv)).1
  rw [link_face_iff hC1 hC5 i χ' e he hr hM hc f hf, hG.2 _ hΦsub,
    link_face_iff hC1₂ hC5₂ i₂ χ₂' e₂ he₂ hr₂ hM₂ hc₂ (f.image ft) himg_sub]
  have himg : (insert (-simpleRoot i) (f.image (Finsupp.mapDomain e))).image G =
      insert (-simpleRoot i₂) ((f.image ft).image (Finsupp.mapDomain e₂)) := by
    rw [Finset.image_insert, hGα, Finset.image_image, Finset.image_image]
    congr 1
    apply Finset.image_congr
    intro v hv
    simp only [Function.comp_apply]
    exact ((hft v (hf hv)).2).symm
  rw [himg]

end LinkIso

end IsoApiAux6

end F51
