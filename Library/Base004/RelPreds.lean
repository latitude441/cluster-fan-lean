/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base004.Defs
public import Library.Base001.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F4.RelPreds

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V V' : Type*} [LinearOrder V] [LinearOrder V'] (e : V ≃ V')

/-! ## Combinatorics of `e(Δ) = Δ.image (Finset.map e)` -/

omit [LinearOrder V] [LinearOrder V'] in
/-- `e⁻¹(e(s)) = s`. -/
theorem map_symm_map (s : Finset V) :
    (s.map e.toEmbedding).map e.symm.toEmbedding = s := by
  ext x
  simp [Finset.mem_map_equiv]

omit [LinearOrder V] [LinearOrder V'] in
/-- `e(e⁻¹(t)) = t`. -/
theorem map_map_symm (t : Finset V') :
    (t.map e.symm.toEmbedding).map e.toEmbedding = t := by
  ext x
  simp [Finset.mem_map_equiv]

omit [LinearOrder V] in
/-- (suggested): membership in a relabelled complex. -/
theorem mem_relabel (Δ : Finset (Finset V)) (t : Finset V') :
    t ∈ relabel e Δ ↔ t.map e.symm.toEmbedding ∈ Δ := by
  unfold relabel
  rw [Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rwa [map_symm_map]
  · intro h
    exact ⟨_, h, map_map_symm e t⟩

omit [LinearOrder V] in
/-- `e(s) ∈ e(Δ) ↔ s ∈ Δ`. -/
theorem mem_relabel_map (Δ : Finset (Finset V)) (s : Finset V) :
    s.map e.toEmbedding ∈ relabel e Δ ↔ s ∈ Δ := by
  rw [mem_relabel, map_symm_map]

omit [LinearOrder V] in
/-- `{e v} ∈ e(Δ) ↔ {v} ∈ Δ`. -/
theorem mem_relabel_singleton (Δ : Finset (Finset V)) (v : V) :
    ({e v} : Finset V') ∈ relabel e Δ ↔ ({v} : Finset V) ∈ Δ := by
  have h : ({v} : Finset V).map e.toEmbedding = {e v} := by simp
  rw [← h, mem_relabel_map]

omit [LinearOrder V] [LinearOrder V'] in
/-- two complexes on `V'` are equal once they agree on every `e(s)`. -/
theorem relabel_ext {Δ₁ Δ₂ : Finset (Finset V')}
    (h : ∀ s : Finset V, s.map e.toEmbedding ∈ Δ₁ ↔ s.map e.toEmbedding ∈ Δ₂) : Δ₁ = Δ₂ := by
  ext t
  have := h (t.map e.symm.toEmbedding)
  rwa [map_map_symm] at this

omit [LinearOrder V] [LinearOrder V'] in
/-- `t.map e⁻¹ ⊆ s ↔ t ⊆ e(s)`. -/
theorem map_symm_subset_iff (t : Finset V') (s : Finset V) :
    t.map e.symm.toEmbedding ⊆ s ↔ t ⊆ s.map e.toEmbedding := by
  conv_rhs => rw [← map_map_symm e t]
  rw [Finset.map_subset_map]

omit [LinearOrder V] [LinearOrder V'] in
/-- `s ⊆ t.map e⁻¹ ↔ e(s) ⊆ t`. -/
theorem subset_map_symm_iff (s : Finset V) (t : Finset V') :
    s ⊆ t.map e.symm.toEmbedding ↔ s.map e.toEmbedding ⊆ t := by
  conv_rhs => rw [← map_map_symm e t]
  rw [Finset.map_subset_map]

/-- membership in a deletion. -/
theorem mem_deletion {W : Type*} [LinearOrder W] (Δ : Finset (Finset W)) (v : W) (s : Finset W) :
    s ∈ deletion Δ v ↔ s ∈ Δ ∧ v ∉ s := by
  simp only [deletion, Finset.mem_filter]

/-- the library's `relabel_isComplex`. -/
theorem relabel_isComplex' (Δ : Finset (Finset V)) : IsComplex (relabel e Δ) ↔ IsComplex Δ := by
  unfold IsComplex
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨?_, fun s hs t hts => ?_⟩
    · rw [mem_relabel] at h0
      simpa using h0
    · rw [← mem_relabel_map e]
      exact h1 _ ((mem_relabel_map e Δ s).2 hs) _ (Finset.map_subset_map.2 hts)
  · rintro ⟨h0, h1⟩
    refine ⟨?_, fun s hs t hts => ?_⟩
    · rw [mem_relabel]
      simpa using h0
    · rw [mem_relabel] at hs ⊢
      exact h1 _ hs _ (Finset.map_subset_map.2 hts)

/-- the library's `relabel_dim`. -/
theorem relabel_dim' (Δ : Finset (Finset V)) : dim (relabel e Δ) = dim Δ := by
  have h : (Finset.card ∘ Finset.map e.toEmbedding : Finset V → ℕ) = Finset.card := by
    funext s
    simp [Finset.card_map]
  unfold dim relabel
  rw [Finset.sup_image, h]

/-- the library's `relabel_facets`. -/
theorem relabel_facets' (Δ : Finset (Finset V)) : facets (relabel e Δ) = relabel e (facets Δ) := by
  apply relabel_ext e
  intro s
  rw [F1.Glue.mem_facets_iff, mem_relabel_map, mem_relabel_map, F1.Glue.mem_facets_iff]
  constructor
  · rintro ⟨hs, hmax⟩
    refine ⟨hs, fun t ht hst => ?_⟩
    exact Finset.map_inj.1
      (hmax (t.map e.toEmbedding) ((mem_relabel_map e Δ t).2 ht) (Finset.map_subset_map.2 hst))
  · rintro ⟨hs, hmax⟩
    refine ⟨hs, fun t ht hst => ?_⟩
    rw [mem_relabel] at ht
    rw [← subset_map_symm_iff] at hst
    rw [hmax _ ht hst, map_map_symm]

/-- the library's `relabel_isPure`. -/
theorem relabel_isPure' (Δ : Finset (Finset V)) : IsPure (relabel e Δ) ↔ IsPure Δ := by
  unfold IsPure
  rw [relabel_facets', relabel_dim']
  constructor
  · intro h s hs
    have := h (s.map e.toEmbedding) ((mem_relabel_map e _ s).2 hs)
    rwa [Finset.card_map] at this
  · intro h t ht
    rw [mem_relabel] at ht
    have := h _ ht
    rwa [Finset.card_map] at this

/-- the library's `relabel_induced`. -/
theorem relabel_induced' (Δ : Finset (Finset V)) (A : Finset V) :
    induced (relabel e Δ) (A.map e.toEmbedding) = relabel e (induced Δ A) := by
  apply relabel_ext e
  intro s
  rw [F1.Glue.mem_induced_iff, mem_relabel_map, mem_relabel_map, F1.Glue.mem_induced_iff,
    Finset.map_subset_map]

/-- the library's `relabel_link`. -/
theorem relabel_link' (Δ : Finset (Finset V)) (s : Finset V) :
    link (relabel e Δ) (s.map e.toEmbedding) = relabel e (link Δ s) := by
  apply relabel_ext e
  intro t
  rw [F1.Glue.mem_link_iff, mem_relabel_map, mem_relabel_map, F1.Glue.mem_link_iff,
    Finset.disjoint_map, ← Finset.map_union, mem_relabel_map]

/-- the library's `relabel_deletion`. -/
theorem relabel_deletion' (Δ : Finset (Finset V)) (v : V) :
    deletion (relabel e Δ) (e v) = relabel e (deletion Δ v) := by
  apply relabel_ext e
  intro s
  rw [mem_deletion, mem_relabel_map, mem_relabel_map, mem_deletion, Finset.mem_map_equiv,
    Equiv.symm_apply_apply]

/-! ## Transport of the homological predicates, given homology invariance -/

/-- a vanishing group transfers along relabelling. -/
theorem subsingleton_homology_iff (hH : RelHomologyProp V V') (Δ : Finset (Finset V)) (i : ℤ) :
    Subsingleton (homology (relabel e Δ) i) ↔ Subsingleton (homology Δ i) := by
  obtain ⟨φ⟩ := hH e Δ i
  exact ⟨fun h => @Equiv.subsingleton _ _ φ.toEquiv h,
    fun h => @Equiv.subsingleton _ _ φ.symm.toEquiv h⟩

/-- a group `≅ ℤ` transfers along relabelling. -/
theorem nonempty_homology_equiv_iff (hH : RelHomologyProp V V') (Δ : Finset (Finset V)) (i : ℤ) :
    Nonempty (homology (relabel e Δ) i ≃ₗ[ℤ] ℤ) ↔ Nonempty (homology Δ i ≃ₗ[ℤ] ℤ) := by
  obtain ⟨φ⟩ := hH e Δ i
  exact ⟨fun ⟨ψ⟩ => ⟨φ.trans ψ⟩, fun ⟨ψ⟩ => ⟨φ.symm.trans ψ⟩⟩

/-- the library's `relabel_isCM`, given homology invariance. -/
theorem relabel_isCM' (hH : RelHomologyProp V V') (Δ : Finset (Finset V)) :
    IsCM (relabel e Δ) ↔ IsCM Δ := by
  unfold IsCM
  rw [relabel_isComplex']
  refine and_congr Iff.rfl ?_
  constructor
  · intro h s hs i hi
    have := h (s.map e.toEmbedding) ((mem_relabel_map e Δ s).2 hs) i
    rw [relabel_link', relabel_dim', subsingleton_homology_iff e hH] at this
    exact this hi
  · intro h t ht i hi
    rw [mem_relabel] at ht
    rw [← map_map_symm e t] at hi ⊢
    rw [relabel_link', relabel_dim'] at hi
    rw [relabel_link', subsingleton_homology_iff e hH]
    exact h _ ht i hi

/-- the library's `relabel_isHomologySphere`, given homology invariance. -/
theorem relabel_isHomologySphere' (hH : RelHomologyProp V V') (Δ : Finset (Finset V)) (d : ℤ) :
    IsHomologySphere (relabel e Δ) d ↔ IsHomologySphere Δ d := by
  unfold IsHomologySphere
  rw [relabel_isComplex']
  refine and_congr Iff.rfl ?_
  constructor
  · intro h s hs i
    have := h (s.map e.toEmbedding) ((mem_relabel_map e Δ s).2 hs) i
    rwa [relabel_link', Finset.card_map, subsingleton_homology_iff e hH,
      nonempty_homology_equiv_iff e hH] at this
  · intro h t ht i
    rw [mem_relabel] at ht
    have := h _ ht i
    rw [← map_map_symm e t, relabel_link', Finset.card_map, subsingleton_homology_iff e hH,
      nonempty_homology_equiv_iff e hH]
    exact this

/-- the library's `relabel_isDoublyCM`, given homology invariance. -/
theorem relabel_isDoublyCM' (hH : RelHomologyProp V V') (Δ : Finset (Finset V)) :
    IsDoublyCM (relabel e Δ) ↔ IsDoublyCM Δ := by
  unfold IsDoublyCM
  rw [relabel_isCM' e hH, relabel_dim']
  refine and_congr Iff.rfl ?_
  constructor
  · intro h v hv
    have := h (e v) ((mem_relabel_singleton e Δ v).2 hv)
    rwa [relabel_deletion', relabel_isCM' e hH, relabel_dim'] at this
  · intro h w hw
    obtain ⟨v, rfl⟩ := e.surjective w
    rw [mem_relabel_singleton] at hw
    rw [relabel_deletion', relabel_isCM' e hH, relabel_dim']
    exact h v hw

end F4.RelPreds
