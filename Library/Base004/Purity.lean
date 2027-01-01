/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base004.Defs
public import Library.Base002.CsContract

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F4.Purity

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type*} [LinearOrder V]

omit [LinearOrder V] in
/-- (suggested): a Finset of faces containing a face, all of whose faces have at most `m + 1` vertices,
has dimension at most `m`. -/
theorem dim_le_of_card_le (X : Finset (Finset V)) (m : ℤ) (hne : X.Nonempty)
    (h : ∀ s ∈ X, (s.card : ℤ) ≤ m + 1) : dim X ≤ m := by
  obtain ⟨s, hs, hc⟩ := F2.CsContract.exists_card_eq_dim_add_one X hne
  have := h s hs
  omega

/-- (suggested): -/
theorem completion_facets_aux [Fintype V] (Δ : Finset (Finset V)) (N : ℤ) (W : Finset V)
    (hΔ : IsHomologySphere Δ N) (hdim : dim (induced Δ W) + dim (induced Δ Wᶜ) ≤ N - 1) :
    IsPure Δ ∧ dim Δ = N ∧ dim (induced Δ W) + dim (induced Δ Wᶜ) = N - 1 ∧
      ∀ s ∈ facets Δ, ((s ∩ W).card : ℤ) = dim (induced Δ W) + 1 ∧
        ((s \ W).card : ℤ) = dim (induced Δ Wᶜ) + 1 := by
  have hC := hΔ.1
  have hfac := F2.CsContract.card_facet_of_sphere Δ N hΔ
  -- every face `s` has at most `p + 1` vertices in `W` and at most `q + 1` outside
  have hW : ∀ s ∈ Δ, ((s ∩ W).card : ℤ) ≤ dim (induced Δ W) + 1 := by
    intro s hs
    apply F2.CsContract.card_le_dim_add_one
    rw [F1.Sphere.mem_induced]
    exact ⟨hC.2 s hs _ Finset.inter_subset_left, Finset.inter_subset_right⟩
  have hWc : ∀ s ∈ Δ, ((s \ W).card : ℤ) ≤ dim (induced Δ Wᶜ) + 1 := by
    intro s hs
    apply F2.CsContract.card_le_dim_add_one
    rw [F1.Sphere.mem_induced]
    refine ⟨hC.2 s hs _ Finset.sdiff_subset, ?_⟩
    intro x hx
    rw [Finset.mem_sdiff] at hx
    exact Finset.mem_compl.2 hx.2
  have hsplit : ∀ s : Finset V, ((s ∩ W).card : ℤ) + ((s \ W).card : ℤ) = s.card := by
    intro s
    have := Finset.card_inter_add_card_sdiff s W
    exact_mod_cast this
  -- a facet through the empty face
  obtain ⟨s0, hs0, -, hmax0⟩ := F1.Sphere.exists_maximal Δ ∅ hC.1
  have hs0f : s0 ∈ facets Δ := by
    rw [F1.Glue.mem_facets_iff]
    exact ⟨hs0, fun t ht hst => (hmax0 t ht hst).symm⟩
  have hc0 := hfac s0 hs0f
  have hW0 := hW s0 hs0
  have hWc0 := hWc s0 hs0
  have hsp0 := hsplit s0
  have heq : dim (induced Δ W) + dim (induced Δ Wᶜ) = N - 1 := by omega
  have hdimΔ : dim Δ = N := by
    obtain ⟨t, ht, htc⟩ := F2.CsContract.exists_card_eq_dim_add_one Δ ⟨∅, hC.1⟩
    have h1 := F1.Sphere.sphere_card_le Δ N hΔ t ht
    have h2 := F2.CsContract.card_le_dim_add_one Δ s0 hs0
    omega
  refine ⟨?_, hdimΔ, heq, ?_⟩
  · intro s hs
    have := hfac s hs
    omega
  · intro s hs
    have hsΔ := (F1.Glue.mem_facets_iff.1 hs).1
    have hc := hfac s hs
    have h1 := hW s hsΔ
    have h2 := hWc s hsΔ
    have h3 := hsplit s
    constructor <;> omega

/-- (suggested): the colour-`W` part of the dimension bound in links: for a face `τ` of `Δ`,
`dim lk(τ)[W] ≤ dim Δ[W] - |τ ∩ W|` (no sphere hypothesis needed beyond `IsComplex Δ`). -/
theorem dim_link_induced_le (Δ : Finset (Finset V)) (hΔ : IsComplex Δ) (W τ : Finset V) (hτ : τ ∈ Δ) :
    dim (induced (link Δ τ) W) ≤ dim (induced Δ W) - (τ ∩ W).card := by
  apply dim_le_of_card_le
  · refine ⟨∅, ?_⟩
    rw [F1.Sphere.mem_induced, F1.Sphere.mem_link]
    exact ⟨⟨hΔ.1, Finset.disjoint_empty_left τ, by rw [Finset.empty_union]; exact hτ⟩,
      Finset.empty_subset W⟩
  · intro σ hσ
    rw [F1.Sphere.mem_induced, F1.Sphere.mem_link] at hσ
    obtain ⟨⟨-, hdisj, hun⟩, hσW⟩ := hσ
    have hsub : σ ∪ (τ ∩ W) ⊆ σ ∪ τ :=
      Finset.union_subset_union (subset_refl σ) Finset.inter_subset_left
    have hmem : σ ∪ (τ ∩ W) ∈ induced Δ W := by
      rw [F1.Sphere.mem_induced]
      exact ⟨hΔ.2 _ hun _ hsub, Finset.union_subset hσW Finset.inter_subset_right⟩
    have h1 := F2.CsContract.card_le_dim_add_one _ _ hmem
    have hd : Disjoint σ (τ ∩ W) := Finset.disjoint_of_subset_right Finset.inter_subset_left hdisj
    have h2 : ((σ ∪ (τ ∩ W)).card : ℤ) = σ.card + (τ ∩ W).card := by
      exact_mod_cast Finset.card_union_of_disjoint hd
    omega

theorem completionFacetsProp [Fintype V] : CompletionFacetsProp V := by
  exact fun Δ N W hΔ hdim => completion_facets_aux Δ N W hΔ hdim

theorem completionLinkProp [Fintype V] : CompletionLinkProp V := by
  intro Δ N W hΔ hdim τ hτ
  refine ⟨F1.Sphere.sphere_link Δ N τ hΔ hτ, ?_⟩
  have ha := completion_facets_aux Δ N W hΔ hdim
  have h1 := dim_link_induced_le Δ hΔ.1 W τ hτ
  have h2 := dim_link_induced_le Δ hΔ.1 Wᶜ τ hτ
  have h3 : ((τ ∩ W).card : ℤ) + ((τ ∩ Wᶜ).card : ℤ) = τ.card := by
    have := Finset.card_inter_add_card_sdiff τ W
    rw [Finset.sdiff_eq_inter_compl] at this
    exact_mod_cast this
  have h4 := ha.2.2.1
  omega

theorem deletion_induced' (Δ : Finset (Finset V)) (W : Finset V) (v : V) :
    deletion (induced Δ W) v = induced Δ (W.erase v) := by
  ext t
  simp only [deletion, induced, Finset.mem_filter, Finset.subset_erase]
  tauto

/-- lower vanishing at every face forces purity, dimension `p` and Cohen–Macaulayness. -/
theorem lowerVanishProp : LowerVanishProp V := by
  intro X p hX hcard hvan
  -- (i) a maximal face `τ` has `lk τ = {∅}`, whose `H~_{-1}` is not zero: so `|τ| = p + 1`
  have hmaxcard : ∀ τ ∈ X, (∀ u ∈ X, τ ⊆ u → u = τ) → (τ.card : ℤ) = p + 1 := by
    intro τ hτ hmax
    have hle := hcard τ hτ
    by_contra hne
    have h := hvan τ hτ (-1) (by omega)
    rw [F1.Sphere.link_maximal X hX τ hτ hmax] at h
    exact F1.Sphere.homology_empty_neg1_not_subsingleton h
  -- (ii) `dim X = p`
  obtain ⟨s0, hs0, -, hmax0⟩ := F1.Sphere.exists_maximal X ∅ hX.1
  have hc0 := hmaxcard s0 hs0 hmax0
  have hdimle : dim X ≤ p := dim_le_of_card_le X p ⟨∅, hX.1⟩ hcard
  have hdimge := F2.CsContract.card_le_dim_add_one X s0 hs0
  have hdim : dim X = p := by omega
  refine ⟨?_, ⟨hX, ?_⟩, hdim⟩
  · -- (iii) purity
    intro s hs
    rw [F1.Glue.mem_facets_iff] at hs
    have := hmaxcard s hs.1 (fun u hu hsu => (hs.2 u hu hsu).symm)
    omega
  · -- (iv) Reisner: `dim lk s ≤ p - |s|`, so the hypothesis covers every `i < dim lk s`
    intro s hs i hi
    apply hvan s hs i
    have hlk : dim (link X s) ≤ p - s.card := by
      apply dim_le_of_card_le
      · refine ⟨∅, ?_⟩
        rw [F1.Sphere.mem_link]
        exact ⟨hX.1, Finset.disjoint_empty_left s, by rw [Finset.empty_union]; exact hs⟩
      · intro σ hσ
        rw [F1.Sphere.mem_link] at hσ
        obtain ⟨-, hdisj, hun⟩ := hσ
        have h1 := hcard _ hun
        have h2 : ((σ ∪ s).card : ℤ) = σ.card + s.card := by
          exact_mod_cast Finset.card_union_of_disjoint hdisj
        omega
    omega

end F4.Purity
