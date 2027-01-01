/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base011.Defs
public import Library.Base011.Glue
public import Library.Base002.JoinLinks
public import Library.Base005.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F11.JLink

open F1 F11

attribute [local instance high] Finset.decidableDforallFinset

variable {V W : Type} [LinearOrder V] [LinearOrder W]

/-- (suggested): -/
theorem joinsOf_joinClosure (P : ∀ (V : Type) [LinearOrder V] [Fintype V], Finset (Finset V) → Prop)
    (U : Type) [LinearOrder U] [Fintype U] (Γ : Finset (Finset U)) (h : JoinsOf P U Γ) :
    F5.JoinClosure P U Γ := by
  induction h with
  | ofP Δ hP => exact F5.JoinClosure.ofP Δ hP
  | empty => exact F5.JoinClosure.empty
  | joinMem K L _ _ ihK ihL => exact F5.JoinClosure.joinMem K L ihK ihL

/-- the link of a facet is `{∅}`. -/
theorem link_facet' (W : Type) [LinearOrder W] (Y : Finset (Finset W)) (hY : IsComplex Y)
    (t : Finset W) (ht : t ∈ facets Y) : link Y t = {∅} := by
  unfold facets at ht
  rw [Finset.mem_filter] at ht
  obtain ⟨htY, hmax⟩ := ht
  ext u
  rw [F1.Sphere.mem_link, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hdisj, hut⟩
    have heq : t = u ∪ t := hmax (u ∪ t) hut Finset.subset_union_right
    have hsub : u ⊆ t := by
      rw [heq]; exact Finset.subset_union_left
    exact Finset.disjoint_self_iff_empty u |>.mp (Finset.disjoint_of_subset_right hsub hdisj)
  · rintro rfl
    refine ⟨hY.1, Finset.disjoint_empty_left t, ?_⟩
    rw [Finset.empty_union]; exact htY

/-- a complex other than `{∅}` has a nonempty facet. -/
theorem exists_nonempty_facet' (W : Type) [LinearOrder W] (Y : Finset (Finset W)) (hY : IsComplex Y)
    (hne : Y ≠ {∅}) : ∃ t ∈ facets Y, t.Nonempty := by
  have hs : ∃ s ∈ Y, s ≠ ∅ := by
    by_contra hcon
    push Not at hcon
    exact hne ((Finset.eq_singleton_iff_unique_mem).mpr ⟨hY.1, hcon⟩)
  obtain ⟨s, hsY, hsne⟩ := hs
  obtain ⟨t, htY, htmax⟩ := Finset.exists_max_image Y Finset.card ⟨s, hsY⟩
  refine ⟨t, ?_, ?_⟩
  · unfold facets
    rw [Finset.mem_filter]
    refine ⟨htY, fun u huY htu => ?_⟩
    exact Finset.eq_of_subset_of_card_le htu (htmax u huY)
  · rw [← Finset.card_pos]
    have h1 : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hsne)
    exact lt_of_lt_of_le h1 (htmax s hsY)

theorem jlFacts : JLFacts := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V W _ _ X Y t
    have h := F2.JoinLinks.link_join' X Y (∅ : Finset V) t
    rw [F1.Sphere.link_empty] at h
    exact h
  · intro V W _ _ X Y s
    have h := F2.JoinLinks.link_join' X Y s (∅ : Finset W)
    rw [F1.Sphere.link_empty] at h
    exact h
  · intro W _ Y hY t ht
    exact link_facet' W Y hY t ht
  · intro W _ Y hY hne
    exact exists_nonempty_facet' W Y hY hne

theorem isCM_of_joinClosed'' (hsi : SIFacts)
    (P : ∀ (V : Type) [LinearOrder V] [Fintype V], Finset (Finset V) → Prop)
    (hC : ∀ (V : Type) [LinearOrder V] [Fintype V] (Δ : Finset (Finset V)), P V Δ → IsComplex Δ)
    (hJ0 : ∀ (V : Type) [LinearOrder V] [Fintype V] (Δ : Finset (Finset V)), P V Δ →
      ∀ s ∈ Δ, s.Nonempty → ∃ (W : Type) (_ : LinearOrder W) (_ : Fintype W)
        (Γ : Finset (Finset W)), JoinsOf P W Γ ∧ SimpIso (link Δ s) Γ)
    (hV0 : ∀ (V : Type) [LinearOrder V] [Fintype V] (Δ : Finset (Finset V)), P V Δ →
      LowerVanishing Δ) :
    ∀ (V : Type) [LinearOrder V] [Fintype V] (Δ : Finset (Finset V)), P V Δ → IsCM Δ := by
  refine F5.isCM_of_linkClosed P (fun V _ _ Δ h => ⟨hC V Δ h, hV0 V Δ h⟩) ?_
  intro V _ _ Δ h s hs hne
  obtain ⟨W, i1, i2, Γ, hΓ, hiso⟩ := hJ0 V Δ h s hs hne
  exact ⟨W, i1, i2, Γ, joinsOf_joinClosure P W Γ hΓ, hsi.homIso V W (link Δ s) Γ hiso⟩

end F11.JLink
