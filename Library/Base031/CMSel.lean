/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base031.CplxGlue
public import Library.Base031.SplitDefs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F31

namespace CM

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type} [LinearOrder V]

section SelInternal

variable [Fintype V]

/-- ℤ`), whose facets each have exactly `e` vertices in `VD`:
the induced subcomplex `Δ[univ \ VD]` is pure of dimension `d - 1 - e`. Its faces lie in the sets `σ \ VD` (`σ` a
facet of `Δ`), which are faces of it with `d - e` vertices (internal; used for `Δ` and for its links). -/
theorem sel_isPure_dim (Δ : Finset (Finset V)) (hΔ : IsComplex Δ) (hp : IsPure Δ) (d : ℤ)
    (hdim : dim Δ = d - 1) (VD : Finset V) (e : ℕ) (he : ∀ s ∈ facets Δ, (s ∩ VD).card = e) :
    IsPure (induced Δ (Finset.univ \ VD)) ∧ dim (induced Δ (Finset.univ \ VD)) = d - 1 - e := by
  -- every facet of `Δ` has `d` vertices
  have hfc : ∀ σ ∈ facets Δ, (σ.card : ℤ) = d := by
    intro σ hσ
    have h1 := hp σ hσ
    omega
  -- `σ \ VD` has `d - e` vertices for a facet `σ`
  have hsd : ∀ σ ∈ facets Δ, ((σ \ VD).card : ℤ) = d - e := by
    intro σ hσ
    have h1 := Finset.card_inter_add_card_sdiff σ VD
    have h2 := he σ hσ
    have h3 := hfc σ hσ
    have h4 : ((σ ∩ VD).card : ℤ) + ((σ \ VD).card : ℤ) = (σ.card : ℤ) := by exact_mod_cast h1
    rw [h2] at h4
    omega
  -- `σ \ VD` is a face of the induced complex
  have hmem : ∀ σ ∈ facets Δ, σ \ VD ∈ induced Δ (Finset.univ \ VD) := by
    intro σ hσ
    rw [CplxGlue.mem_induced]
    refine ⟨hΔ.2 σ (CplxGlue.mem_facets.1 hσ).1 _ Finset.sdiff_subset, ?_⟩
    intro x hx
    rw [Finset.mem_sdiff] at hx ⊢
    exact ⟨Finset.mem_univ x, hx.2⟩
  -- every face of the induced complex lies in some `σ \ VD`
  have habove : ∀ t ∈ induced Δ (Finset.univ \ VD), ∃ σ ∈ facets Δ, t ⊆ σ \ VD := by
    intro t ht
    rw [CplxGlue.mem_induced] at ht
    obtain ⟨σ, hσ, htσ⟩ := CplxGlue.facet_above ht.1
    refine ⟨σ, hσ, ?_⟩
    intro x hx
    rw [Finset.mem_sdiff]
    exact ⟨htσ hx, (Finset.mem_sdiff.1 (ht.2 hx)).2⟩
  -- so every face of the induced complex has at most `d - e` vertices
  have hle : ∀ t ∈ induced Δ (Finset.univ \ VD), (t.card : ℤ) ≤ d - e := by
    intro t ht
    obtain ⟨σ, hσ, htσ⟩ := habove t ht
    have h1 : (t.card : ℤ) ≤ ((σ \ VD).card : ℤ) := by exact_mod_cast Finset.card_le_card htσ
    have h2 := hsd σ hσ
    omega
  -- the dimension, from a facet `σ₀` of `Δ` (above the empty face)
  obtain ⟨σ₀, hσ₀, -⟩ := CplxGlue.facet_above hΔ.1
  have hdimI : dim (induced Δ (Finset.univ \ VD)) = d - 1 - e := by
    refine CplxGlue.dim_eq_of (hmem σ₀ hσ₀) ?_ ?_
    · have h1 := hsd σ₀ hσ₀
      omega
    · intro t ht
      have h1 := hle t ht
      omega
  refine ⟨?_, hdimI⟩
  -- purity: a facet `t` of the induced complex equals `σ \ VD` for a facet `σ ⊇ t` of `Δ`
  intro t ht
  rw [CplxGlue.mem_facets] at ht
  obtain ⟨htI, hmax⟩ := ht
  obtain ⟨σ, hσ, htσ⟩ := habove t htI
  have heq : t = σ \ VD := hmax (σ \ VD) (hmem σ hσ) htσ
  have h1 := hsd σ hσ
  rw [heq, hdimI]
  omega

end SelInternal

/-- with `hLV : SplitLV V`, for `Δ` CM, pure, `dim Δ = d - 1` and
every facet having `e` vertices in `VD`, `Δ[univ \ VD]` is CM, pure, of dimension `d - 1 - e`. -/
theorem splitSel_of_lv [Fintype V] (hLV : SplitLV V) (Δ : Finset (Finset V)) (d : ℕ) (hCM : IsCM Δ)
    (hp : IsPure Δ) (hdim : dim Δ = (d : ℤ) - 1) (VD : Finset V) (e : ℕ)
    (he : ∀ s ∈ facets Δ, (s ∩ VD).card = e) :
    IsCM (induced Δ (Finset.univ \ VD)) ∧ IsPure (induced Δ (Finset.univ \ VD)) ∧
      dim (induced Δ (Finset.univ \ VD)) = (d : ℤ) - 1 - e := by
  have hΔ : IsComplex Δ := hCM.1

  obtain ⟨hpI, hdimI⟩ := sel_isPure_dim Δ hΔ hp (d : ℤ) hdim VD e he
  refine ⟨⟨CplxGlue.isComplex_induced Δ _ hΔ, ?_⟩, hpI, hdimI⟩

  intro s hs i hi
  rw [CplxGlue.mem_induced] at hs
  obtain ⟨hsΔ, hsC⟩ := hs
  rw [CplxGlue.link_induced Δ _ s hsC] at hi ⊢
  -- `Λ := lk_Δ s` is a CM, pure complex of dimension `(d - |s|) - 1`
  have hΛc : IsComplex (link Δ s) := CplxGlue.isComplex_link Δ s hΔ hsΔ
  have hΛcm : IsCM (link Δ s) := CplxGlue.isCM_link Δ hCM s hsΔ
  have hΛp : IsPure (link Δ s) := CplxGlue.isPure_link Δ hΔ hp s hsΔ
  have hΛd : dim (link Δ s) = ((d : ℤ) - s.card) - 1 := by
    rw [CplxGlue.dim_link_of_isPure Δ hΔ hp s hsΔ, hdim]
    ring
  -- `s` has no vertex in `VD`
  have hsVD : s ∩ VD = ∅ := by
    rw [← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_left]
    intro x hx hxD
    exact (Finset.mem_sdiff.1 (hsC hx)).2 hxD

  have hΛe : ∀ t ∈ facets (link Δ s), (t ∩ VD).card = e := by
    intro t ht
    have hf := CplxGlue.union_mem_facets_of_mem_facets_link Δ hΔ s t ht
    have h1 := he _ hf
    rw [Finset.union_inter_distrib_right, hsVD, Finset.union_empty] at h1
    exact h1

  obtain ⟨-, hdimL⟩ := sel_isPure_dim (link Δ s) hΛc hΛp ((d : ℤ) - s.card) hΛd VD e hΛe
  rw [hdimL] at hi
  exact hLV (link Δ s) ((d : ℤ) - s.card) hΛcm hΛp hΛd VD e hΛe i hi

end CM

end F31
