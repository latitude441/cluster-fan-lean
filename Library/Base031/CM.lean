/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base031.CplxGlue
public import Library.Base031.PureGlue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F31

namespace CM

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type} [LinearOrder V]

section CMInternal

/-- The empty face lies in the link of every face of a complex (internal). -/
theorem cm_empty_mem_link (Δ : Finset (Finset V)) (hΔ : IsComplex Δ) (s : Finset V) (hs : s ∈ Δ) :
    (∅ : Finset V) ∈ link Δ s := by
  rw [CplxGlue.mem_link]
  refine ⟨hΔ.1, Finset.disjoint_empty_left s, ?_⟩
  rw [Finset.empty_union]
  exact hs

/-- For every face `s` of a complex `Δ` (no purity): `dim (lk_Δ s) ≤ dim Δ - |s|`, because a face `t` of the link
is disjoint from `s` with `t ∪ s ∈ Δ`, so `|t| + |s| ≤ dim Δ + 1` (internal). -/
theorem cm_dim_link_le (Δ : Finset (Finset V)) (hΔ : IsComplex Δ) (s : Finset V) (hs : s ∈ Δ) :
    dim (link Δ s) ≤ dim Δ - s.card := by
  obtain ⟨t, ht, htc⟩ := CplxGlue.exists_card_dim ⟨∅, cm_empty_mem_link Δ hΔ s hs⟩
  rw [CplxGlue.mem_link] at ht
  obtain ⟨_, hd, hts⟩ := ht
  have h1 := CplxGlue.card_le_dim hts
  rw [Finset.card_union_of_disjoint hd] at h1
  push_cast at h1
  omega

end CMInternal

/-- `Δ` is CM over `ℤ` iff it has depth `≥ dim Δ + 1` (no purity hypothesis). -/
theorem isCM_iff_isDepthGe (Δ : Finset (Finset V)) : IsCM Δ ↔ IsDepthGe Δ (dim Δ + 1) := by
  constructor
  ·
    intro h
    have hp : IsPure Δ := PureGlue.isPure_of_isCM Δ h
    refine ⟨h.1, fun s hs i hi => h.2 s hs i ?_⟩
    rw [CplxGlue.dim_link_of_isPure Δ h.1 hp s hs]
    omega
  · -- (←): no purity needed: `i < dim (lk_Δ s) ≤ dim Δ - |s| = (dim Δ + 1) - 1 - |s|`.
    intro h
    refine ⟨h.1, fun s hs i hi => h.2 s hs i ?_⟩
    have hle := cm_dim_link_le Δ h.1 s hs
    omega

end CM

end F31
