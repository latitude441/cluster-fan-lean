/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base006.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F6.Stage

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type} [LinearOrder V]

/-- (suggested): membership in a stage. -/
theorem mem_stage {Δ : Finset (Finset V)} {C s : Finset V} {p : ℕ} :
    s ∈ stage Δ C p ↔ s ∈ Δ ∧ (s ∩ C).card ≤ p := Finset.mem_filter

/-- (suggested): membership in a cap link. -/
theorem mem_capLink {Δ : Finset (Finset V)} {C τ σ : Finset V} :
    σ ∈ capLink Δ C τ ↔ σ ∈ Δ ∧ Disjoint σ τ ∧ σ ∪ τ ∈ Δ ∧ Disjoint σ C := by
  simp only [capLink, link, Finset.mem_filter, and_assoc]

theorem stage_isComplex' (Δ : Finset (Finset V)) (C : Finset V) (p : ℕ) (hΔ : IsComplex Δ) :
    IsComplex (stage Δ C p) := by
  refine ⟨mem_stage.2 ⟨hΔ.1, by simp⟩, fun s hs t hts => ?_⟩
  rw [mem_stage] at hs ⊢
  exact ⟨hΔ.2 s hs.1 t hts,
    (Finset.card_le_card (Finset.inter_subset_inter_right hts)).trans hs.2⟩

theorem stage_subset_succ' (Δ : Finset (Finset V)) (C : Finset V) (p : ℕ) :
    stage Δ C p ⊆ stage Δ C (p + 1) := by
  intro s hs
  rw [mem_stage] at hs ⊢
  exact ⟨hs.1, Nat.le_succ_of_le hs.2⟩

theorem stage_zero' [Fintype V] (Δ : Finset (Finset V)) (C : Finset V) :
    stage Δ C 0 = induced Δ Cᶜ := by
  ext s
  rw [mem_stage, induced, Finset.mem_filter, Nat.le_zero, Finset.card_eq_zero,
    ← Finset.disjoint_iff_inter_eq_empty, Finset.subset_compl_iff_disjoint_right]

theorem stage_of_card_le' (Δ : Finset (Finset V)) (C : Finset V) (p : ℕ) (h : C.card ≤ p) :
    stage Δ C p = Δ := by
  exact Finset.filter_true_of_mem fun _ _ => (Finset.card_le_card Finset.inter_subset_right).trans h

theorem capLink_isComplex' (Δ : Finset (Finset V)) (C τ : Finset V) (hΔ : IsComplex Δ) (hτ : τ ∈ Δ) :
    IsComplex (capLink Δ C τ) := by
  refine ⟨mem_capLink.2 ⟨hΔ.1, Finset.disjoint_empty_left _, by simpa using hτ,
    Finset.disjoint_empty_left _⟩, fun σ hσ σ' hσ' => ?_⟩
  rw [mem_capLink] at hσ ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hσ
  exact ⟨hΔ.2 σ h1 σ' hσ', h2.mono_left hσ',
    hΔ.2 _ h3 _ (Finset.union_subset_union hσ' subset_rfl), h4.mono_left hσ'⟩

theorem capLink_empty' [Fintype V] (Δ : Finset (Finset V)) (C : Finset V) :
    capLink Δ C ∅ = induced Δ Cᶜ := by
  ext σ
  rw [mem_capLink, induced, Finset.mem_filter, Finset.union_empty,
    Finset.subset_compl_iff_disjoint_right]
  exact ⟨fun h => ⟨h.1, h.2.2.2⟩, fun h => ⟨h.1, Finset.disjoint_empty_right _, h.1, h.2⟩⟩

end F6.Stage
