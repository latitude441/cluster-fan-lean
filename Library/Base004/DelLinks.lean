/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base004.Defs
public import Library.Base001.Main
public import Library.Base002.CsContract

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F4.DelLinks

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type*} [LinearOrder V]

/-- (suggested). -/
theorem deletion_induced_int (Δ : Finset (Finset V)) (W : Finset V) (v : V) :
    deletion (induced Δ W) v = induced Δ (W.erase v) := by
  ext t
  simp only [deletion, induced, Finset.mem_filter, Finset.subset_erase]
  tauto

/-- (suggested): for a face `τ` of `Δ[W]`, `dim Δ[W] - |τ| ≤ dim lk(τ)[W]`. -/
theorem le_dim_link_induced [Fintype V] (hfac : CompletionFacetsProp V) (Δ : Finset (Finset V)) (N : ℤ)
    (W : Finset V) (hΔ : IsHomologySphere Δ N)
    (hdim : dim (induced Δ W) + dim (induced Δ Wᶜ) ≤ N - 1) (τ : Finset V) (hτ : τ ∈ induced Δ W) :
    dim (induced Δ W) - τ.card ≤ dim (induced (link Δ τ) W) := by
  rw [F1.Sphere.mem_induced] at hτ
  obtain ⟨hτΔ, hτW⟩ := hτ

  obtain ⟨s, hsΔ, hτs, hmax⟩ := F1.Sphere.exists_maximal Δ τ hτΔ
  have hsfac : s ∈ facets Δ :=
    F1.Glue.mem_facets_iff.2 ⟨hsΔ, fun u hu hsu => (hmax u hu hsu).symm⟩
  have hcard : ((s ∩ W).card : ℤ) = dim (induced Δ W) + 1 :=
    ((hfac Δ N W hΔ hdim).2.2.2 s hsfac).1
  -- `σ := (s ∩ W) \ τ` is a face of `lk(τ)[W]` with `p + 1 - |τ|` vertices
  have hτsW : τ ⊆ s ∩ W := Finset.subset_inter hτs hτW
  have hσΔ : (s ∩ W) \ τ ∈ Δ :=
    hΔ.1.2 s hsΔ _ (Finset.sdiff_subset.trans Finset.inter_subset_left)
  have hsWΔ : s ∩ W ∈ Δ := hΔ.1.2 s hsΔ _ Finset.inter_subset_left
  have hunion : (s ∩ W) \ τ ∪ τ = s ∩ W := Finset.sdiff_union_of_subset hτsW
  have hσlink : (s ∩ W) \ τ ∈ link Δ τ :=
    (F1.Sphere.mem_link Δ τ _).2 ⟨hσΔ, Finset.sdiff_disjoint, by rw [hunion]; exact hsWΔ⟩
  have hσW : (s ∩ W) \ τ ⊆ W := Finset.sdiff_subset.trans Finset.inter_subset_right
  have hσind : (s ∩ W) \ τ ∈ induced (link Δ τ) W :=
    (F1.Sphere.mem_induced (link Δ τ) W _).2 ⟨hσlink, hσW⟩
  have hσcard : ((s ∩ W) \ τ).card = (s ∩ W).card - τ.card := Finset.card_sdiff_of_subset hτsW
  have hτle : τ.card ≤ (s ∩ W).card := Finset.card_le_card hτsW
  have hle := F2.CsContract.card_le_dim_add_one (induced (link Δ τ) W) _ hσind
  rw [hσcard, Nat.cast_sub hτle] at hle
  linarith

/-- (suggested): one colour class is doubly Cohen–Macaulay. -/
theorem isDoublyCM_side [Fintype V] (hfac : CompletionFacetsProp V) (hlink : CompletionLinkProp V)
    (hlv : LowerVanishProp V) (hdv : DelVanishProp V) (Δ : Finset (Finset V)) (N : ℤ) (W : Finset V)
    (hΔ : IsHomologySphere Δ N) (hdim : dim (induced Δ W) + dim (induced Δ Wᶜ) ≤ N - 1) :
    IsDoublyCM (induced Δ W) := by
  have hsum : dim (induced Δ W) + dim (induced Δ Wᶜ) = N - 1 := (hfac Δ N W hΔ hdim).2.2.1
  have hCM : IsCM (induced Δ W) := (F2.CsContract.colourSphere_isCM' Δ N W hΔ hsum).1.2
  refine ⟨hCM, fun v _ => ?_⟩
  rw [deletion_induced_int]
  -- `X := Δ[W \ {v}]`: a complex whose faces have at most `p + 1` vertices
  have hX : IsComplex (induced Δ (W.erase v)) := F1.Sphere.isComplex_induced Δ _ hΔ.1
  have hbound : ∀ s ∈ induced Δ (W.erase v), (s.card : ℤ) ≤ dim (induced Δ W) + 1 := by
    intro s hs
    rw [F1.Sphere.mem_induced] at hs
    exact F2.CsContract.card_le_dim_add_one _ s
      ((F1.Sphere.mem_induced Δ W s).2 ⟨hs.1, hs.2.trans (Finset.erase_subset v W)⟩)
  -- lower vanishing in every link of `X`: `lk_X τ = lk(τ)[W \ {v}]`, and the deletion vanishing on `lk(τ)`
  have hlow : ∀ τ ∈ induced Δ (W.erase v), ∀ i : ℤ, i < dim (induced Δ W) - τ.card →
      Subsingleton (homology (link (induced Δ (W.erase v)) τ) i) := by
    intro τ hτ i hi
    rw [F1.Sphere.mem_induced] at hτ
    obtain ⟨hτΔ, hτWv⟩ := hτ
    have hτW : τ ⊆ W := hτWv.trans (Finset.erase_subset v W)
    rw [F1.Sphere.link_induced Δ (W.erase v) τ hτWv]
    obtain ⟨hS', hdim'⟩ := hlink Δ N W hΔ hdim τ hτΔ
    have hsum' := (hfac (link Δ τ) (N - τ.card) W hS' hdim').2.2.1
    exact hdv (link Δ τ) (N - τ.card) W v hS' hsum' i
      (lt_of_lt_of_le hi (le_dim_link_induced hfac Δ N W hΔ hdim τ
        ((F1.Sphere.mem_induced Δ W τ).2 ⟨hτΔ, hτW⟩)))
  obtain ⟨_, hCMX, hdimX⟩ := hlv _ (dim (induced Δ W)) hX hbound hlow
  exact ⟨hCMX, hdimX⟩

theorem doublyCM_of [Fintype V] (hfac : CompletionFacetsProp V) (hlink : CompletionLinkProp V)
    (hlv : LowerVanishProp V) (hdv : DelVanishProp V) : CompletionDoublyCMProp V := by
  intro Δ N W hΔ hdim
  refine ⟨isDoublyCM_side hfac hlink hlv hdv Δ N W hΔ hdim, ?_⟩
  have hdim' : dim (induced Δ Wᶜ) + dim (induced Δ Wᶜᶜ) ≤ N - 1 := by
    rw [compl_compl]
    linarith
  exact isDoublyCM_side hfac hlink hlv hdv Δ N Wᶜ hΔ hdim'

theorem linkDoublyCM_of [Fintype V] (hdcm : CompletionDoublyCMProp V) (hlink : CompletionLinkProp V)
    (Δ : Finset (Finset V)) (N : ℤ) (W : Finset V)
    (hΔ : IsHomologySphere Δ N) (hdim : dim (induced Δ W) + dim (induced Δ Wᶜ) ≤ N - 1) :
    (∀ τ ∈ induced Δ W, IsDoublyCM (link (induced Δ W) τ)) ∧
      (∀ τ ∈ induced Δ Wᶜ, IsDoublyCM (link (induced Δ Wᶜ) τ)) := by
  refine ⟨fun τ hτ => ?_, fun τ hτ => ?_⟩
  · rw [F1.Sphere.mem_induced] at hτ
    rw [F1.Sphere.link_induced Δ W τ hτ.2]
    obtain ⟨hS', hdim'⟩ := hlink Δ N W hΔ hdim τ hτ.1
    exact (hdcm (link Δ τ) (N - τ.card) W hS' hdim').1
  · rw [F1.Sphere.mem_induced] at hτ
    rw [F1.Sphere.link_induced Δ Wᶜ τ hτ.2]
    obtain ⟨hS', hdim'⟩ := hlink Δ N W hΔ hdim τ hτ.1
    exact (hdcm (link Δ τ) (N - τ.card) W hS' hdim').2

end F4.DelLinks
