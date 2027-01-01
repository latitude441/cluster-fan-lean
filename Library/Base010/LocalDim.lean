/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base010.Defs
public import Library.Base010.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F10.LocalDim

open F1 F10

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type} [LinearOrder V]

/-- every face lies in a facet. -/
theorem exists_facet {Δ : Finset (Finset V)} {s : Finset V} (hs : s ∈ Δ) :
    ∃ σ ∈ facets Δ, s ⊆ σ := by
  obtain ⟨t, ht, hmax⟩ :=
    Finset.exists_max_image (Δ.filter (fun u => s ⊆ u)) Finset.card
      ⟨s, Finset.mem_filter.2 ⟨hs, subset_refl s⟩⟩
  rw [Finset.mem_filter] at ht
  refine ⟨t, ?_, ht.2⟩
  unfold facets
  rw [Finset.mem_filter]
  refine ⟨ht.1, fun u hu htu => ?_⟩
  have hle := hmax u (Finset.mem_filter.2 ⟨hu, ht.2.trans htu⟩)
  exact Finset.eq_of_subset_of_card_le htu hle

theorem facets_nonempty {Δ : Finset (Finset V)} (hΔ : IsComplex Δ) : (facets Δ).Nonempty := by
  obtain ⟨σ, hσ, -⟩ := exists_facet hΔ.1
  exact ⟨σ, hσ⟩

theorem mem_of_facet {Δ : Finset (Finset V)} {σ : Finset V} (h : σ ∈ facets Δ) : σ ∈ Δ := by
  unfold facets at h
  exact (Finset.mem_filter.1 h).1

theorem mem_induced' {Δ : Finset (Finset V)} {A t : Finset V} :
    t ∈ induced Δ A ↔ t ∈ Δ ∧ t ⊆ A := by
  unfold induced
  rw [Finset.mem_filter]

/-- facet cardinality in a pure complex. -/
theorem card_facet {Δ : Finset (Finset V)} (hp : IsPure Δ) {σ : Finset V} (h : σ ∈ facets Δ) :
    σ.card = Δ.sup Finset.card := by
  have := hp σ h
  unfold dim at this
  omega

/-- (A): the top card of `Δ[U]` is `kmax`. -/
theorem sup_induced (Δ : Finset (Finset V)) (hΔ : IsComplex Δ) (U : Finset V) :
    (induced Δ U).sup Finset.card = kmax Δ U := by
  unfold kmax
  apply le_antisymm
  · refine Finset.sup_le fun ρ hρ => ?_
    rw [mem_induced'] at hρ
    obtain ⟨σ, hσ, hρσ⟩ := exists_facet hρ.1
    calc ρ.card ≤ (σ ∩ U).card :=
          Finset.card_le_card (Finset.subset_inter hρσ hρ.2)
      _ ≤ _ := Finset.le_sup (f := fun σ => (σ ∩ U).card) hσ
  · refine Finset.sup_le fun σ hσ => ?_
    have hm : σ ∩ U ∈ induced Δ U :=
      mem_induced'.2 ⟨hΔ.2 σ (mem_of_facet hσ) _ Finset.inter_subset_left, Finset.inter_subset_right⟩
    exact Finset.le_sup (f := Finset.card) hm

theorem kmin_eq (Δ : Finset (Finset V)) (hΔ : IsComplex Δ) (U : Finset V) :
    kmin Δ U = (facets Δ).inf' (facets_nonempty hΔ) (fun σ => (σ ∩ U).card) := by
  unfold kmin
  split
  · rfl
  · exact absurd (facets_nonempty hΔ) ‹_›

theorem kmin_le (Δ : Finset (Finset V)) (hΔ : IsComplex Δ) (U : Finset V) {σ : Finset V}
    (hσ : σ ∈ facets Δ) : kmin Δ U ≤ (σ ∩ U).card := by
  rw [kmin_eq Δ hΔ U]
  exact Finset.inf'_le (fun σ => (σ ∩ U).card) hσ

theorem le_kmax (Δ : Finset (Finset V)) (U : Finset V) {σ : Finset V}
    (hσ : σ ∈ facets Δ) : (σ ∩ U).card ≤ kmax Δ U := by
  unfold kmax
  exact Finset.le_sup (f := fun σ => (σ ∩ U).card) hσ

theorem exists_kmin (Δ : Finset (Finset V)) (hΔ : IsComplex Δ) (U : Finset V) :
    ∃ σ ∈ facets Δ, (σ ∩ U).card = kmin Δ U := by
  rw [kmin_eq Δ hΔ U]
  obtain ⟨σ, hσ, h⟩ := Finset.exists_mem_eq_inf' (facets_nonempty hΔ) (fun σ => (σ ∩ U).card)
  exact ⟨σ, hσ, h.symm⟩

theorem exists_kmax (Δ : Finset (Finset V)) (hΔ : IsComplex Δ) (U : Finset V) :
    ∃ σ ∈ facets Δ, (σ ∩ U).card = kmax Δ U := by
  unfold kmax
  obtain ⟨σ, hσ, h⟩ := Finset.exists_mem_eq_sup (facets Δ) (facets_nonempty hΔ)
    (fun σ => (σ ∩ U).card)
  exact ⟨σ, hσ, h.symm⟩

theorem card_inter_compl [Fintype V] (σ U : Finset V) :
    (σ ∩ Uᶜ).card + (σ ∩ U).card = σ.card := by
  rw [← Finset.sdiff_eq_inter_compl]
  have := Finset.card_inter_add_card_sdiff σ U
  omega

/-- (B): the top card of `Δ[Uᶜ]` plus `kmin` is the facet size. -/
theorem sup_induced_compl [Fintype V] (Δ : Finset (Finset V)) (hΔ : IsComplex Δ) (hp : IsPure Δ)
    (U : Finset V) :
    (induced Δ Uᶜ).sup Finset.card + kmin Δ U = Δ.sup Finset.card := by
  obtain ⟨σ0, hσ0, hk0⟩ := exists_kmin Δ hΔ U
  apply le_antisymm
  · have : (induced Δ Uᶜ).sup Finset.card ≤ Δ.sup Finset.card - kmin Δ U := by
      refine Finset.sup_le fun ρ hρ => ?_
      rw [mem_induced'] at hρ
      obtain ⟨σ, hσ, hρσ⟩ := exists_facet hρ.1
      have h1 : ρ.card ≤ (σ ∩ Uᶜ).card :=
        Finset.card_le_card (Finset.subset_inter hρσ hρ.2)
      have h2 := card_inter_compl σ U
      have h3 := card_facet hp hσ
      have h4 := kmin_le Δ hΔ U hσ
      omega
    have h2 := card_inter_compl σ0 U
    have h3 := card_facet hp hσ0
    omega
  · have hm : σ0 ∩ Uᶜ ∈ induced Δ Uᶜ :=
      mem_induced'.2 ⟨hΔ.2 σ0 (mem_of_facet hσ0) _ Finset.inter_subset_left,
        Finset.inter_subset_right⟩
    have h1 := Finset.le_sup (f := Finset.card) hm
    have h2 := card_inter_compl σ0 U
    have h3 := card_facet hp hσ0
    omega

/-- the library's `local_dim`. `dim Δ[U] + dim Δ[V \ U] = N - 1 + (kmax - kmin)`, where `kmax`, `kmin` are the largest and the
smallest number of vertices in `U` of a facet. -/
theorem local_dim' [Fintype V] (Δ : Finset (Finset V)) (N : ℤ) (hΔ : IsComplex Δ) (hp : IsPure Δ)
    (hN : dim Δ = N) (U : Finset V) :
    dim (induced Δ U) + dim (induced Δ Uᶜ) = N - 1 + ((kmax Δ U : ℤ) - (kmin Δ U : ℤ)) := by
  have hA := sup_induced Δ hΔ U
  have hB := sup_induced_compl Δ hΔ hp U
  unfold dim at hN ⊢
  rw [hA]
  omega

/-- the library's `local_iff`.
`dim Δ[U] + dim Δ[V \ U] ≤ N - 1` iff every facet has the same number of vertices in `U`, and
`dim Δ[U] + dim Δ[V \ U] ≤ N - 1` iff `dim Δ[U] + dim Δ[V \ U] = N - 1`. -/
theorem local_iff' [Fintype V] (Δ : Finset (Finset V)) (N : ℤ) (hΔ : IsComplex Δ) (hp : IsPure Δ)
    (hN : dim Δ = N) (U : Finset V) :
    (dim (induced Δ U) + dim (induced Δ Uᶜ) ≤ N - 1 ↔
        ∀ σ ∈ facets Δ, ∀ σ' ∈ facets Δ, (σ ∩ U).card = (σ' ∩ U).card) ∧
      (dim (induced Δ U) + dim (induced Δ Uᶜ) ≤ N - 1 ↔
        dim (induced Δ U) + dim (induced Δ Uᶜ) = N - 1) := by
  have hd := local_dim' Δ N hΔ hp hN U
  obtain ⟨σ0, hσ0, hk0⟩ := exists_kmin Δ hΔ U
  obtain ⟨σ1, hσ1, hk1⟩ := exists_kmax Δ hΔ U
  have hle : kmin Δ U ≤ kmax Δ U := hk0 ▸ le_kmax Δ U hσ0
  rw [hd]
  refine ⟨⟨fun h σ hσ σ' hσ' => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have a1 := kmin_le Δ hΔ U hσ
    have a2 := le_kmax Δ U hσ
    have a3 := kmin_le Δ hΔ U hσ'
    have a4 := le_kmax Δ U hσ'
    omega
  · have := h σ0 hσ0 σ1 hσ1
    omega
  · omega
  · omega

end F10.LocalDim
