/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base031.Basic
public import Library.Base001.Sphere
public import Library.Base006.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F31

namespace CplxGlue

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type} [LinearOrder V]

/-! ## 1. Complexes, links, induced subcomplexes -/

theorem mem_link (Δ : Finset (Finset V)) (s t : Finset V) :
    t ∈ link Δ s ↔ t ∈ Δ ∧ Disjoint t s ∧ t ∪ s ∈ Δ :=
  F1.Sphere.mem_link Δ s t

theorem mem_induced (Δ : Finset (Finset V)) (A t : Finset V) :
    t ∈ induced Δ A ↔ t ∈ Δ ∧ t ⊆ A :=
  F1.Sphere.mem_induced Δ A t

theorem isComplex_link (Δ : Finset (Finset V)) (s : Finset V) (hΔ : IsComplex Δ) (hs : s ∈ Δ) :
    IsComplex (link Δ s) :=
  F1.Sphere.isComplex_link Δ s hΔ hs

theorem isComplex_induced (Δ : Finset (Finset V)) (A : Finset V) (hΔ : IsComplex Δ) :
    IsComplex (induced Δ A) :=
  F1.Sphere.isComplex_induced Δ A hΔ

theorem link_empty (Δ : Finset (Finset V)) : link Δ ∅ = Δ :=
  F1.Sphere.link_empty Δ

theorem link_link (Δ : Finset (Finset V)) (s t : Finset V) (hΔ : IsComplex Δ) (ht : t ∈ link Δ s) :
    link (link Δ s) t = link Δ (s ∪ t) :=
  F1.Sphere.link_link Δ s t hΔ ht

/-- links commute with induced subcomplexes, for faces `s ⊆ W` of the subcomplex only. -/
theorem link_induced (Δ : Finset (Finset V)) (W s : Finset V) (hs : s ⊆ W) :
    link (induced Δ W) s = induced (link Δ s) W :=
  F1.Sphere.link_induced Δ W s hs

theorem induced_induced (Δ : Finset (Finset V)) (A C : Finset V) :
    induced (induced Δ A) C = induced Δ (A ∩ C) := by
  ext t
  simp only [mem_induced, Finset.subset_inter_iff, and_assoc]

theorem induced_univ_sdiff [Fintype V] (Δ : Finset (Finset V)) (I : Finset V) :
    induced Δ (Finset.univ \ I) = induced Δ Iᶜ := by
  rw [Finset.compl_eq_univ_sdiff]

/-- The cap link `L_τ = {σ ∈ lk_Δ τ : σ ∩ C = ∅}` is the induced subcomplex `(lk_Δ τ)[univ \ C]`. -/
theorem capLink_eq_induced [Fintype V] (Δ : Finset (Finset V)) (C τ : Finset V) :
    F6.capLink Δ C τ = induced (link Δ τ) (Finset.univ \ C) := by
  ext σ
  simp only [F6.capLink, Finset.mem_filter, mem_induced, Finset.subset_sdiff, Finset.subset_univ,
    true_and]

/-! ## 2. CM, purity, dimension -/

theorem isCM_link (X : Finset (Finset V)) (h : IsCM X) (s : Finset V) (hs : s ∈ X) :
    IsCM (link X s) := by
  refine ⟨F1.Sphere.isComplex_link X s h.1 hs, ?_⟩
  intro u hu
  rw [F1.Sphere.link_link X s u h.1 hu]
  have hu' := (F1.Sphere.mem_link X s u).1 hu
  apply h.2
  rw [Finset.union_comm]
  exact hu'.2.2

omit [LinearOrder V] in

theorem card_le_dim {K : Finset (Finset V)} {t : Finset V} (ht : t ∈ K) :
    (t.card : ℤ) ≤ dim K + 1 := by
  have := Finset.le_sup (f := Finset.card) ht
  unfold dim
  omega

omit [LinearOrder V] in

theorem exists_card_dim {K : Finset (Finset V)} (hK : K.Nonempty) :
    ∃ t ∈ K, (t.card : ℤ) = dim K + 1 := by
  obtain ⟨t, ht, he⟩ := Finset.exists_mem_eq_sup K hK Finset.card
  refine ⟨t, ht, ?_⟩
  unfold dim
  rw [he]
  omega

omit [LinearOrder V] in

theorem dim_eq_of {K : Finset (Finset V)} {d : ℤ} {s : Finset V} (hs : s ∈ K)
    (hsd : (s.card : ℤ) = d + 1) (hle : ∀ t ∈ K, (t.card : ℤ) ≤ d + 1) : dim K = d := by
  obtain ⟨t, ht, he⟩ := exists_card_dim ⟨s, hs⟩
  have h1 := card_le_dim hs
  have h2 := hle t ht
  omega

theorem mem_facets {K : Finset (Finset V)} {s : Finset V} :
    s ∈ facets K ↔ s ∈ K ∧ ∀ t ∈ K, s ⊆ t → s = t := by
  simp only [facets, Finset.mem_filter]

theorem facet_above {K : Finset (Finset V)} {s : Finset V} (hs : s ∈ K) :
    ∃ t ∈ facets K, s ⊆ t := by
  obtain ⟨t, ht, hst, hmax⟩ := F1.Sphere.exists_maximal K s hs
  exact ⟨t, mem_facets.2 ⟨ht, fun u hu htu => (hmax u hu htu).symm⟩, hst⟩

theorem link_maximal (Δ : Finset (Finset V)) (hΔ : IsComplex Δ) (t : Finset V) (ht : t ∈ Δ)
    (hmax : ∀ u ∈ Δ, t ⊆ u → u = t) : link Δ t = {∅} :=
  F1.Sphere.link_maximal Δ hΔ t ht hmax

theorem homology_empty_neg1_not_subsingleton :
    ¬ Subsingleton (homology ({∅} : Finset (Finset V)) (-1)) :=
  F1.Sphere.homology_empty_neg1_not_subsingleton

/-- In a pure complex the link of a face `s` has dimension `dim Δ - |s|`. -/
theorem dim_link_of_isPure (Δ : Finset (Finset V)) (hΔ : IsComplex Δ) (hp : IsPure Δ) (s : Finset V)
    (hs : s ∈ Δ) : dim (link Δ s) = dim Δ - s.card := by
  obtain ⟨t, htf, hst⟩ := facet_above hs
  have htK := (mem_facets.1 htf).1
  have hct := hp t htf
  refine dim_eq_of (s := t \ s) ?_ ?_ ?_
  · rw [mem_link]
    refine ⟨hΔ.2 t htK _ Finset.sdiff_subset, Finset.sdiff_disjoint, ?_⟩
    rw [Finset.sdiff_union_of_subset hst]
    exact htK
  · have h1 := Finset.card_sdiff_add_card_eq_card hst
    have h2 : ((t \ s).card : ℤ) + s.card = t.card := by exact_mod_cast h1
    omega
  · intro u hu
    rw [mem_link] at hu
    obtain ⟨_, hd, hus⟩ := hu
    have h1 := card_le_dim hus
    rw [Finset.card_union_of_disjoint hd] at h1
    push_cast at h1
    omega

/-- a facet `t` of `lk_Δ τ` completes to the facet `t ∪ τ` of `Δ` (`Δ` a complex). -/
theorem union_mem_facets_of_mem_facets_link (Δ : Finset (Finset V)) (hΔ : IsComplex Δ) (τ t : Finset V)
    (ht : t ∈ facets (link Δ τ)) : t ∪ τ ∈ facets Δ := by
  rw [mem_facets] at ht ⊢
  obtain ⟨htl, hmax⟩ := ht
  rw [mem_link] at htl
  obtain ⟨_, hdisj, hunion⟩ := htl
  refine ⟨hunion, fun u hu hsub => ?_⟩
  have hτu : τ ⊆ u := fun x hx => hsub (Finset.mem_union_right t hx)
  have hmem : u \ τ ∈ link Δ τ := by
    rw [mem_link]
    refine ⟨hΔ.2 u hu _ Finset.sdiff_subset, Finset.sdiff_disjoint, ?_⟩
    rw [Finset.sdiff_union_of_subset hτu]
    exact hu
  have htsub : t ⊆ u \ τ := by
    intro x hx
    rw [Finset.mem_sdiff]
    exact ⟨hsub (Finset.mem_union_left τ hx), Finset.disjoint_left.mp hdisj hx⟩
  have heq := hmax (u \ τ) hmem htsub
  rw [heq, Finset.sdiff_union_of_subset hτu]

/-- the link of a face of a pure complex is pure. -/
theorem isPure_link (Δ : Finset (Finset V)) (hΔ : IsComplex Δ) (hp : IsPure Δ) (τ : Finset V)
    (hτ : τ ∈ Δ) : IsPure (link Δ τ) := by
  intro t ht
  have hf := union_mem_facets_of_mem_facets_link Δ hΔ τ t ht
  have hcard := hp _ hf
  have htl : t ∈ link Δ τ := (mem_facets.1 ht).1
  rw [mem_link] at htl
  rw [dim_link_of_isPure Δ hΔ hp τ hτ, ← hcard, Finset.card_union_of_disjoint htl.2.1]
  push_cast
  ring

/-- for a complex `K`, a vertex set `C`, `p ≥ 1` and `n`: -/
theorem rel_stage_subsingleton (K : Finset (Finset V)) (C : Finset V) (hK : IsComplex K) (p : ℕ)
    (hp : 1 ≤ p) (n : ℤ)
    (h : ∀ τ ∈ F6.capFaces K C p, Subsingleton (homology (F6.capLink K C τ) (n - p))) :
    Subsingleton (F6.relHomology (F6.stage K C p) (F6.stage K C (p - 1)) n) := by
  obtain ⟨e⟩ := F6.cap_filtration K C hK p hp n
  have : ∀ τ : F6.capFaces K C p, Subsingleton (homology (F6.capLink K C (τ : Finset V)) (n - p)) :=
    fun τ => h τ τ.2
  exact e.toEquiv.subsingleton

theorem homology_subsingleton_of_rel (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B)
    (hAB : A ⊆ B) (n : ℤ) (h0 : Subsingleton (homology A n))
    (h1 : Subsingleton (F6.relHomology B A n)) : Subsingleton (homology B n) := by
  have key : ∀ z : homology B n, z = 0 := by
    intro z
    have hz : z ∈ LinearMap.ker (F6.relProjHom B A n) := by
      rw [LinearMap.mem_ker]
      exact Subsingleton.elim _ _
    rw [← F6.exact_at_total A B hA hB hAB n] at hz
    obtain ⟨w, hw⟩ := LinearMap.mem_range.mp hz
    rw [← hw, Subsingleton.elim w 0, map_zero]
  exact ⟨fun x y => by rw [key x, key y]⟩

theorem homology_subsingleton_of_rel_succ (A B : Finset (Finset V)) (hA : IsComplex A)
    (hB : IsComplex B) (hAB : A ⊆ B) (n : ℤ) (h0 : Subsingleton (homology B n))
    (h1 : Subsingleton (F6.relHomology B A (n + 1))) : Subsingleton (homology A n) := by
  have key : ∀ z : homology A n, z = 0 := by
    intro z
    have hz : z ∈ LinearMap.ker (F6.inclHom A B n) := by
      rw [LinearMap.mem_ker]
      exact Subsingleton.elim _ _
    rw [← F6.exact_at_base A B hA hB hAB n] at hz
    obtain ⟨w, hw⟩ := LinearMap.mem_range.mp hz
    rw [← hw, Subsingleton.elim w 0, map_zero]
  exact ⟨fun x y => by rw [key x, key y]⟩

end CplxGlue

end F31
