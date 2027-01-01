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

namespace F11.Master

open F1 F11

attribute [local instance high] Finset.decidableDforallFinset

variable {I : Type*} (V : I → Type) [∀ i, LinearOrder (V i)] [∀ i, Fintype (V i)]
  (X : ∀ i, Finset (Finset (V i))) (r : I → ℕ)

/-- (suggested): -/
theorem famJoin_isComplex_lowerVanishing (S : I → Prop)
    (hS : ∀ j, S j → IsComplex (X j) ∧ LowerVanishing (X j))
    (U : Type) [LinearOrder U] [Fintype U] (Γ : Finset (Finset U)) (h : FamJoin V X S U Γ) :
    IsComplex Γ ∧ LowerVanishing Γ := by
  have key : F5.JoinClosure (fun U _ _ Γ => IsComplex Γ ∧ LowerVanishing Γ) U Γ := by
    induction h with
    | empty => exact F5.JoinClosure.empty
    | mem j hj => exact F5.JoinClosure.ofP _ (hS j hj)
    | joinMem K L _ _ ihK ihL => exact F5.JoinClosure.joinMem K L ihK ihL
  exact F5.joinClosure_complex_lowerVanishing _ (fun _ _ _ _ h => h) U Γ key

/-- (suggested): -/
theorem isCM_of_links {U : Type} [LinearOrder U] (Δ : Finset (Finset U)) (hΔ : IsComplex Δ)
    (h0 : LowerVanishing Δ) (h : ∀ s ∈ Δ, s.Nonempty → LowerVanishing (link Δ s)) : IsCM Δ := by
  refine (F11.Glue.isCM_iff_links Δ).2 ⟨hΔ, fun s hs => ?_⟩
  by_cases hs0 : s = ∅
  · subst hs0
    rw [F1.Sphere.link_empty]
    exact h0
  · exact h s hs (Finset.nonempty_iff_ne_empty.2 hs0)

/-- (suggested): Step 1. Under (J<) and the induction hypothesis at `n = r i`, the link of every
nonempty face of `X i` has lower vanishing. -/
theorem link_lowerVanishing (hsi : SIFacts) (_hX : ∀ i, IsComplex (X i)) (hJ : JLess V X r) (n : ℕ)
    (hIH : ∀ j, r j < n → IsCM (X j)) (i : I) (hi : r i = n) :
    ∀ s ∈ X i, s.Nonempty → LowerVanishing (link (X i) s) := by
  intro s hs hne
  obtain ⟨W, _, _, Γ, hΓ, hiso⟩ := hJ i s hs hne
  have hS : ∀ j, r j < r i → IsComplex (X j) ∧ LowerVanishing (X j) := fun j hj =>
    F5.lowerVanishing_of_isCM (X j) (hIH j (hi ▸ hj))
  exact (hsi.lowerVanishing _ _ _ _ hiso).2 (famJoin_isComplex_lowerVanishing V X _ hS W Γ hΓ).2

theorem isCM_of_joinReducible' (hsi : SIFacts) (hsij : SIJoinFacts) (hjl : JLFacts)
    (hX : ∀ i, IsComplex (X i)) (hJ : JLess V X r) (n : ℕ)
    (hIH : ∀ j, r j < n → IsCM (X j)) (i : I) (hi : r i = n)
    (W W' : Type) [LinearOrder W] [Fintype W] [LinearOrder W'] [Fintype W']
    (Y : Finset (Finset W)) (Z : Finset (Finset W')) (hY : IsComplex Y) (hZ : IsComplex Z)
    (hY0 : Y ≠ {∅}) (hZ0 : Z ≠ {∅}) (hiso : SimpIso (X i) (join Y Z)) :
    IsCM (X i) := by
  have hL := link_lowerVanishing V X r hsi hX hJ n hIH i hi
  obtain ⟨e', he'⟩ := hsi.symm _ _ _ _ hiso
  have hYZ : IsComplex (join Y Z) := F2.JoinLinks.isComplex_join' Y Z hY hZ
  -- transport a nonempty face `u` of `join Y Z` to `X i`: the link of `u` has lower vanishing
  have hT : ∀ u ∈ join Y Z, u.Nonempty → LowerVanishing (link (join Y Z) u) := by
    intro u hu hne
    have h1 := (hsi.faces_onto _ _ _ _ e' he').1 u hu
    have hsne : (imageFace (join Y Z) (X i) e' u).Nonempty := by
      rw [← Finset.card_pos, h1.2]; exact Finset.card_pos.2 hne
    have hlk := hsi.link_map _ _ (join Y Z) (X i) hYZ e' he' u hu
    exact (hsi.lowerVanishing _ _ _ _ hlk).2 (hL _ h1.1 hsne)
  have hLY : LowerVanishing Y := by
    obtain ⟨t, ht, htne⟩ := hjl.exists_nonempty_facet W' Z hZ hZ0
    have htZ : t ∈ Z := (Finset.mem_filter.1 ht).1
    have hu : joinFace (∅ : Finset W) t ∈ join Y Z :=
      Finset.mem_image.2 ⟨(∅, t), Finset.mem_product.2 ⟨hY.1, htZ⟩, rfl⟩
    have hune : (joinFace (∅ : Finset W) t).Nonempty := by
      rw [← Finset.card_pos, F11.Glue.joinFace_eq_F2, F2.JoinLinks.card_joinFace]
      simpa using Finset.card_pos.2 htne
    have h2 := hT _ hu hune
    rw [hjl.link_join_right, hjl.link_facet W' Z hZ t ht] at h2
    exact (hsi.lowerVanishing _ _ _ _ (hsij.join_empty_right W W' Y hY)).1 h2
  have hLZ : LowerVanishing Z := by
    obtain ⟨t, ht, htne⟩ := hjl.exists_nonempty_facet W Y hY hY0
    have htY : t ∈ Y := (Finset.mem_filter.1 ht).1
    have hu : joinFace t (∅ : Finset W') ∈ join Y Z :=
      Finset.mem_image.2 ⟨(t, ∅), Finset.mem_product.2 ⟨htY, hZ.1⟩, rfl⟩
    have hune : (joinFace t (∅ : Finset W')).Nonempty := by
      rw [← Finset.card_pos, F11.Glue.joinFace_eq_F2, F2.JoinLinks.card_joinFace]
      simpa using Finset.card_pos.2 htne
    have h2 := hT _ hu hune
    rw [hjl.link_join_left, hjl.link_facet W Y hY t ht] at h2
    exact (hsi.lowerVanishing _ _ _ _ (hsij.join_empty_left W' W Z hZ)).1 h2
  have hLYZ : LowerVanishing (join Y Z) := F5.join_lowerVanishing Y Z hY hZ hLY hLZ
  exact isCM_of_links (X i) (hX i) ((hsi.lowerVanishing _ _ _ _ hiso).2 hLYZ) hL

theorem isCM_of_rankInduction' (hsi : SIFacts) (hsij : SIJoinFacts) (hjl : JLFacts)
    (hX : ∀ i, IsComplex (X i)) (hJ : JLess V X r) (hV : VLess V X r) :
    ∀ i, IsCM (X i) := by
  suffices H : ∀ n, ∀ i, r i = n → IsCM (X i) from fun i => H (r i) i rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n IH =>
    intro i hi
    have hIH : ∀ j, r j < n → IsCM (X j) := fun j hj => IH (r j) hj j rfl
    by_cases hJI : JoinIrreducible (X i)
    · exact isCM_of_links (X i) (hX i) (hV n hIH i hi hJI)
        (link_lowerVanishing V X r hsi hX hJ n hIH i hi)
    · by_contra hC
      apply hJI
      refine ⟨hX i, ?_⟩
      intro W W' _ _ _ _ Y Z hY hZ hY0 hZ0 hiso
      exact hC (isCM_of_joinReducible' V X r hsi hsij hjl hX hJ n hIH i hi W W' Y Z hY hZ hY0 hZ0 hiso)

theorem vLess_of_isCM' (hCM : ∀ i, IsCM (X i)) : VLess V X r := by
  exact fun _ _ i _ _ => (F5.lowerVanishing_of_isCM (X i) (hCM i)).2

end F11.Master
