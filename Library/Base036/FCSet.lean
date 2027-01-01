/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base036.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F36

namespace FCSet

section CardSplit

variable {V : Type*} [DecidableEq V]

/-- for `D ⊆ U`, `|φ ∩ U| = |φ ∩ D| + |φ ∩ (U \ D)|` (the disjoint union
`φ ∩ U = (φ ∩ D) ∪ (φ ∩ (U \ D))`). -/
theorem card_split (φ U D : Finset V) (hDU : D ⊆ U) :
    (φ ∩ U).card = (φ ∩ D).card + (φ ∩ (U \ D)).card := by
  have hdisj : Disjoint (φ ∩ D) (φ ∩ (U \ D)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_inter] at hx1
    rw [Finset.mem_inter, Finset.mem_sdiff] at hx2
    exact hx2.2.2 hx1.2
  have hunion : φ ∩ U = (φ ∩ D) ∪ (φ ∩ (U \ D)) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hx, hU⟩
      by_cases hD : x ∈ D
      · exact Or.inl ⟨hx, hD⟩
      · exact Or.inr ⟨hx, hU, hD⟩
    · rintro (⟨hx, hD⟩ | ⟨hx, hU, _⟩)
      · exact ⟨hx, hDU hD⟩
      · exact ⟨hx, hU⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- `|φ ∩ (U \ D)| ≤ |φ ∩ U|` (no hypothesis on `D`). -/
theorem card_inter_sdiff_le (φ U D : Finset V) : (φ ∩ (U \ D)).card ≤ (φ ∩ U).card := by
  apply Finset.card_le_card
  intro x hx
  rw [Finset.mem_inter, Finset.mem_sdiff] at hx
  exact Finset.mem_inter.mpr ⟨hx.1, hx.2.1⟩

end CardSplit

section Exports

variable {V : Type*} [DecidableEq V]

theorem tpNec_a (facets : Finset (Finset V)) (U D : Finset V) (hDU : D ⊆ U) (hM : (U \ D).Nonempty)
    (hcov : ∀ v ∈ U \ D, ∃ φ ∈ facets, v ∈ φ) (h1 : CountU1 facets U) (h2 : CountU2 facets U D) :
    IsTransversal facets U D := by
  unfold CountU1 at h1
  unfold CountU2 at h2
  unfold IsTransversal
  obtain ⟨c, hc⟩ := h1
  obtain ⟨cD, hcD, hle⟩ := h2
  obtain ⟨v, hv⟩ := hM
  obtain ⟨φ0, hφ0, hvφ0⟩ := hcov v hv
  have hpos : 0 < (φ0 ∩ (U \ D)).card :=
    Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hvφ0, hv⟩⟩
  have hs0 := card_split φ0 U D hDU
  have hc0 := hc φ0 hφ0
  have hd0 := hcD φ0 hφ0
  have hl0 := hle φ0 hφ0
  intro φ hφ
  have hs := card_split φ U D hDU
  have hcφ := hc φ hφ
  have hdφ := hcD φ hφ
  omega

theorem tpNec_b (facets : Finset (Finset V)) (U D : Finset V) (hDU : D ⊆ U) (h1 : CountU1 facets U)
    (ht : IsTransversal facets U D) :
    CountU2 facets U D ∧ ∀ φ ∈ facets, (φ ∩ D).card + 1 = (φ ∩ U).card := by
  unfold CountU1 at h1
  unfold IsTransversal at ht
  unfold CountU2
  obtain ⟨c, hc⟩ := h1
  have key : ∀ φ ∈ facets, (φ ∩ D).card + 1 = (φ ∩ U).card := by
    intro φ hφ
    have hs := card_split φ U D hDU
    have ht1 := ht φ hφ
    omega
  refine ⟨⟨c - 1, ?_, ?_⟩, key⟩
  · intro φ hφ
    have hk := key φ hφ
    have hcφ := hc φ hφ
    omega
  · intro φ hφ
    have hk := key φ hφ
    have hcφ := hc φ hφ
    omega

theorem osI {S : Type*} [DecidableEq S] (KK : Finset (Finset S)) (hKK : KK.Nonempty) (T : Finset S)
    (hT : ∀ t ∈ T, ∃ K ∈ KK, t ∉ K) :
    T.card ≤ 1 ↔ (∀ K ∈ KK, (T \ K).card ≤ 1) ∧ ∃ K ∈ KK, Disjoint K T := by
  constructor
  · intro hT1
    refine ⟨fun K _ => le_trans (Finset.card_le_card (fun x hx => (Finset.mem_sdiff.mp hx).1)) hT1, ?_⟩
    rcases T.eq_empty_or_nonempty with h | h
    · obtain ⟨K, hK⟩ := hKK
      refine ⟨K, hK, ?_⟩
      rw [h]
      exact Finset.disjoint_empty_right K
    · obtain ⟨t, ht⟩ := h
      obtain ⟨K, hK, htK⟩ := hT t ht
      refine ⟨K, hK, ?_⟩
      rw [Finset.disjoint_left]
      intro a haK haT
      have hat : a = t := Finset.card_le_one.mp hT1 a haT t ht
      apply htK
      rw [← hat]
      exact haK
  · rintro ⟨hle, K, hK, hdisj⟩
    have hTK : T \ K = T := Finset.sdiff_eq_self_of_disjoint hdisj.symm
    have h := hle K hK
    rwa [hTK] at h

theorem u2I (facets : Finset (Finset V)) (U D : Finset V) (hDU : D ⊆ U) (h2 : CountU2 facets U D) :
    CondI facets U D := by
  unfold CountU2 at h2
  unfold CondI
  obtain ⟨cD, hcD, hle⟩ := h2
  intro φ hφ
  have hs := card_split φ U D hDU
  have hd := hcD φ hφ
  have hl := hle φ hφ
  omega

theorem cmaxI (facets : Finset (Finset V)) (U D : Finset V) (hc : ∀ φ ∈ facets, (φ ∩ U).card ≤ 1) :
    CondI facets U D := by
  unfold CondI
  intro φ hφ
  exact le_trans (card_inter_sdiff_le φ U D) (hc φ hφ)

end Exports

end FCSet

end F36
