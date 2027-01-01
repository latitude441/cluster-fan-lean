/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base031.CplxGlue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F31

namespace Depth

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type} [LinearOrder V]

section Internal

/-- Faces of `induced Δ A` are faces of `Δ`. -/
theorem dd_induced_subset (Δ : Finset (Finset V)) (A : Finset V) : induced Δ A ⊆ Δ :=
  fun t ht => ((CplxGlue.mem_induced Δ A t).1 ht).1

/-- Faces of `link Δ s` are faces of `Δ`. -/
theorem dd_link_subset (Δ : Finset (Finset V)) (s : Finset V) : link Δ s ⊆ Δ :=
  fun t ht => ((CplxGlue.mem_link Δ s t).1 ht).1

/-- `Δ[univ] = Δ`. -/
theorem dd_induced_univ [Fintype V] (Δ : Finset (Finset V)) : induced Δ Finset.univ = Δ := by
  ext t
  rw [CplxGlue.mem_induced]
  exact ⟨fun h => h.1, fun h => ⟨h, Finset.subset_univ t⟩⟩

/-- An independent set of `Δ` is independent in every subfamily of `Δ` (links, induced subcomplexes). -/
theorem dd_indep_mono {Δ Δ' : Finset (Finset V)} (h : Δ' ⊆ Δ) {I : Finset V} (hI : IsIndependent Δ I) :
    IsIndependent Δ' I :=
  fun u hu u' hu' hne hmem => hI u hu u' hu' hne (h hmem)

/-- Independence: a face of the complex `Δ` has at most one vertex in the independent set `I` (two distinct
ones `u ≠ u'` would span the face `{u, u'}` by closure). -/
theorem dd_card_inter_le_one {Δ : Finset (Finset V)} (hΔ : IsComplex Δ) {I : Finset V}
    (hI : IsIndependent Δ I) {s : Finset V} (hs : s ∈ Δ) : (s ∩ I).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  by_contra hab
  rw [Finset.mem_inter] at ha hb
  apply hI a ha.2 b hb.2 hab
  apply hΔ.2 s hs
  rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact ⟨ha.1, hb.1⟩

/-- Independence: -/
theorem dd_stage_one {Δ : Finset (Finset V)} (hΔ : IsComplex Δ) {I : Finset V}
    (hI : IsIndependent Δ I) : F6.stage Δ I 1 = Δ := by
  ext s
  rw [F6.Stage.mem_stage]
  exact ⟨fun h => h.1, fun h => ⟨h, dd_card_inter_le_one hΔ hI h⟩⟩

theorem dd_stage_zero [Fintype V] (Δ : Finset (Finset V)) (I : Finset V) :
    F6.stage Δ I 0 = induced Δ (Finset.univ \ I) := by
  rw [F6.stage_zero, CplxGlue.induced_univ_sdiff]

/-- Independence again: for a nonempty face `τ ⊆ I`, no face of `lk_Δ τ` meets `I` (a vertex `x ∈ σ ∩ I` and
a vertex `v ∈ τ` would span the face `{x, v}` of `σ ∪ τ`), so the cap link `L_τ` is the whole link. -/
theorem dd_capLink_eq_link {Δ : Finset (Finset V)} (hΔ : IsComplex Δ) {I τ : Finset V}
    (hI : IsIndependent Δ I) (hτI : τ ⊆ I) (hτ : τ.Nonempty) : F6.capLink Δ I τ = link Δ τ := by
  ext σ
  rw [F6.Stage.mem_capLink, CplxGlue.mem_link]
  constructor
  · rintro ⟨hσΔ, hστ, hστΔ, _⟩
    exact ⟨hσΔ, hστ, hστΔ⟩
  · rintro ⟨hσΔ, hστ, hστΔ⟩
    refine ⟨hσΔ, hστ, hστΔ, ?_⟩
    obtain ⟨v, hv⟩ := hτ
    rw [Finset.disjoint_left]
    intro x hxσ hxI
    have hxv : x ≠ v := by
      intro hxv
      rw [hxv] at hxσ
      exact Finset.disjoint_left.mp hστ hxσ hv
    apply hI x hxI v (hτI hv) hxv
    apply hΔ.2 _ hστΔ
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨Finset.mem_union_left _ hxσ, Finset.mem_union_right _ hv⟩

/-- The link of a face `s` of a complex of depth `≥ d` has depth `≥ d - |s|`: `lk_{lk s} t = lk (s ∪ t)`
(`link_link`) and `|s ∪ t| = |s| + |t|`. -/
theorem dd_depth_link {Δ : Finset (Finset V)} {d : ℤ} (hD : IsDepthGe Δ d) {s : Finset V}
    (hs : s ∈ Δ) : IsDepthGe (link Δ s) (d - s.card) := by
  refine ⟨CplxGlue.isComplex_link Δ s hD.1 hs, ?_⟩
  intro t ht i hi
  rw [CplxGlue.link_link Δ s t hD.1 ht]
  obtain ⟨_, hdisj, hunion⟩ := (CplxGlue.mem_link Δ s t).1 ht
  apply hD.2 (s ∪ t) (by rw [Finset.union_comm]; exact hunion)
  rw [Finset.card_union_of_disjoint hdisj.symm]
  push_cast
  omega

/-- a complex `Λ` of depth `≥ d'` and an independent set `I` of `Λ` give
`H~_i(Λ[univ \ I]) = 0` for every `i < d' - 2`. `K_{≤1} = Λ` and
`K_{≤0} = Λ[univ \ I]` (independence); -/
theorem dd_emptyFace [Fintype V] (Λ : Finset (Finset V)) (d' : ℤ) (hΛ : IsDepthGe Λ d')
    (I : Finset V) (hI : IsIndependent Λ I) (i : ℤ) (hi : i < d' - 2) :
    Subsingleton (homology (induced Λ (Finset.univ \ I)) i) := by
  have hC : IsComplex Λ := hΛ.1
  have hst1 : F6.stage Λ I 1 = Λ := dd_stage_one hC hI

  have hrel : Subsingleton (F6.relHomology (F6.stage Λ I 1) (F6.stage Λ I 0) (i + 1)) := by
    have hp := CplxGlue.rel_stage_subsingleton Λ I hC 1 le_rfl (i + 1) (by
      intro τ hτ
      rw [F6.capFaces, Finset.mem_filter] at hτ
      obtain ⟨hτΛ, hτI, hτc⟩ := hτ
      have hne : τ.Nonempty := by
        rw [← Finset.card_pos, hτc]
        exact Nat.one_pos
      rw [dd_capLink_eq_link hC hI hτI hne]
      apply hΛ.2 τ hτΛ
      rw [hτc]
      push_cast
      omega)
    exact hp
  -- H~_i(K_{≤1}) = H~_i(Λ) = 0: depth at the empty face
  have hB : Subsingleton (homology (F6.stage Λ I 1) i) := by
    rw [hst1]
    have hE := hΛ.2 ∅ hC.1 i (by simp only [Finset.card_empty, Nat.cast_zero]; omega)
    rw [CplxGlue.link_empty] at hE
    exact hE

  have key := CplxGlue.homology_subsingleton_of_rel_succ (F6.stage Λ I 0) (F6.stage Λ I 1)
    (F6.stage_isComplex Λ I 0 hC) (F6.stage_isComplex Λ I 1 hC) (F6.stage_subset_succ Λ I 0) i hB hrel
  rw [dd_stage_zero] at key
  exact key

end Internal

/-- deleting an independent set lowers the depth by at most one. -/
theorem depthDel [Fintype V] (Δ : Finset (Finset V)) (d : ℤ) (hD : IsDepthGe Δ d) (I : Finset V)
    (hI : IsIndependent Δ I) : IsDepthGe (induced Δ (Finset.univ \ I)) (d - 1) := by
  refine ⟨CplxGlue.isComplex_induced Δ _ hD.1, ?_⟩
  intro s hs i hi
  obtain ⟨hsΔ, hsW⟩ := (CplxGlue.mem_induced Δ _ s).1 hs
  rw [CplxGlue.link_induced Δ _ s hsW]
  exact dd_emptyFace (link Δ s) (d - s.card) (dd_depth_link hD hsΔ) I
    (dd_indep_mono (dd_link_subset Δ s) hI) i (by omega)

/-- deleting the union of `r` independent sets leaves depth `≥ d - r`. -/
theorem depthDel_iter [Fintype V] (Δ : Finset (Finset V)) (d : ℤ) (hD : IsDepthGe Δ d)
    (Is : List (Finset V)) (hI : ∀ I ∈ Is, IsIndependent Δ I) :
    IsDepthGe (induced Δ (Finset.univ \ Is.foldr (· ∪ ·) ∅)) (d - Is.length) := by
  induction Is with
  | nil =>
    simp only [List.foldr_nil, Finset.sdiff_empty, List.length_nil, Nat.cast_zero, sub_zero]
    rw [dd_induced_univ]
    exact hD
  | cons J Js ih =>
    obtain ⟨hJ, hJs⟩ := List.forall_mem_cons.1 hI
    have h := depthDel (induced Δ (Finset.univ \ Js.foldr (· ∪ ·) ∅)) (d - Js.length) (ih hJs) J
      (dd_indep_mono (dd_induced_subset Δ _) hJ)
    rw [CplxGlue.induced_induced] at h
    have hset : (Finset.univ \ Js.foldr (· ∪ ·) ∅) ∩ (Finset.univ \ J) =
        Finset.univ \ (J :: Js).foldr (· ∪ ·) ∅ := by
      ext x
      simp only [List.foldr_cons, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_union, not_or]
      tauto
    have hlen : d - (Js.length : ℤ) - 1 = d - ((J :: Js).length : ℤ) := by
      rw [List.length_cons]
      push_cast
      ring
    rw [hset, hlen] at h
    exact h

end Depth

end F31
