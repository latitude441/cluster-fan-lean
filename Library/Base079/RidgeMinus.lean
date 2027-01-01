/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base079.Kit

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F79.RidgeMinus

open F1 F16 F74 F76
open HXT41 (levIdx kDec)
open HXT61 (chainU chainV labelY ClusterSpans)
open HXT64 (ClusterPure)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section U3

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- The vertex map of a translated sheet depends only on `σ(u)` and `σ(u r)`. -/
theorem sheetVtx_congr (cs : CoxeterSystem M W) (χ : Bicolouring cs) (u r u' r' : W) (d d' : B → B →₀ ℝ)
    (hu : CoxeterSystem.geometricRepresentation cs u = CoxeterSystem.geometricRepresentation cs u')
    (hur : CoxeterSystem.geometricRepresentation cs (u * r) =
      CoxeterSystem.geometricRepresentation cs (u' * r')) :
    F79.Kit.sheetVtx cs χ u r d d' = F79.Kit.sheetVtx cs χ u' r' d d' := by
  funext s
  rcases s with i | j
  · rw [F79.Kit.sheetVtx_inl, F79.Kit.sheetVtx_inl, hu]
  · rw [F79.Kit.sheetVtx_inr, F79.Kit.sheetVtx_inr, hur]

/-- a vertex of the translated sheet `(u, r, d, d')` is a vertex of the translated sheet
`(u, r, e, e')` when the enumerations have the same images (`image d = image e`, `image d' = image e'`). -/
theorem sheetVtx_mem_of_image (cs : CoxeterSystem M W) (χ : Bicolouring cs) (u r : W) (d d' e e' : B → B →₀ ℝ)
    (h1 : Finset.univ.image d = Finset.univ.image e) (h2 : Finset.univ.image d' = Finset.univ.image e')
    (x : XiVtx B) (hx : ∃ s, F79.Kit.sheetVtx cs χ u r d d' s = x) :
    ∃ s, F79.Kit.sheetVtx cs χ u r e e' s = x := by
  obtain ⟨s, rfl⟩ := hx
  rcases s with i | j
  · have hi : d i ∈ Finset.univ.image e := by
      rw [← h1]
      exact Finset.mem_image_of_mem d (Finset.mem_univ i)
    obtain ⟨i', -, hi'⟩ := Finset.mem_image.1 hi
    exact ⟨Sum.inl i', by rw [F79.Kit.sheetVtx_inl, F79.Kit.sheetVtx_inl, hi']⟩
  · have hj : d' j ∈ Finset.univ.image e' := by
      rw [← h2]
      exact Finset.mem_image_of_mem d' (Finset.mem_univ j)
    obtain ⟨j', -, hj'⟩ := Finset.mem_image.1 hj
    exact ⟨Sum.inr j', by rw [F79.Kit.sheetVtx_inr, F79.Kit.sheetVtx_inr, hj']⟩

/--  The new frame is `r' = r''`, the new root `b1 = d' j1` (the new vertex `a'` of `c'`). -/
theorem ridge_minus_of_enum (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (e e' : B → B →₀ ℝ) (u r : W) (he : Function.Injective e) (he' : Function.Injective e')
    (hC : IsCluster χ (Finset.univ.image e)) (hC' : IsCluster χ (Finset.univ.image e'))
    (hr : SheetAdj cs χ ω k (Finset.univ.image e) (Finset.univ.image e') r)
    {c c' : Finset (XiVtx B)} (hce : ∀ x, x ∈ c ↔ ∃ s, F79.Kit.sheetVtx cs χ u r e e' s = x)
    (hcard' : c'.card = 2 * Fintype.card B)
    (d d' : B → B →₀ ℝ) (u'' r'' : W) (hd : Function.Injective d) (hd' : Function.Injective d')
    (hD' : IsCluster χ (Finset.univ.image d'))
    (hr'' : SheetAdj cs χ ω k (Finset.univ.image d) (Finset.univ.image d') r'')
    (hce' : ∀ x, x ∈ c' ↔ ∃ s, F79.Kit.sheetVtx cs χ u'' r'' d d' s = x)
    (a : XiVtx B) (ha : a ∈ c) (hhalf : a.half = true) (hne : c' ≠ c) (hsub : c.erase a ⊆ c') :
    ∃ (j0 : B) (b1 : B →₀ ℝ) (r' : W), a = F79.Kit.sheetVtx cs χ u r e e' (Sum.inr j0) ∧ b1 ∉ Set.range e' ∧
      IsCluster χ (Finset.univ.image (Function.update e' j0 b1)) ∧
      SheetAdj cs χ ω k (Finset.univ.image e) (Finset.univ.image (Function.update e' j0 b1)) r' ∧
      (∀ j, j ≠ j0 → CoxeterSystem.geometricRepresentation cs r' (xv χ (e' j)) =
        CoxeterSystem.geometricRepresentation cs r (xv χ (e' j))) ∧
      ∀ x, x ∈ c' ↔ ∃ s, F79.Kit.sheetVtx cs χ u r' e (Function.update e' j0 b1) s = x := by
  -- (1) the removed vertex is an X- vertex of the sheet: `a = sheetVtx u r e e' (inr j0)`
  obtain ⟨s0, hs0⟩ := (hce a).1 ha
  rcases s0 with i0 | j0
  · have h : false = true := (congrArg XiVtx.half hs0).trans hhalf
    exact absurd h (by decide)
  subst hs0
  -- (3) every X+ vertex of `c` lies in `c'`: the X+ clusters agree and `σ(u'') = σ(u)` (the labels `x_C` span)
  have hinl : ∀ i, F79.Kit.sheetVtx cs χ u r e e' (Sum.inl i) ∈ c' := by
    intro i
    refine hsub (Finset.mem_erase.2 ⟨fun h => ?_, (hce _).2 ⟨Sum.inl i, rfl⟩⟩)
    have h2 : false = true := congrArg XiVtx.half h
    exact absurd h2 (by decide)
  obtain ⟨hdE, hu''⟩ := F79.Kit.plus_part cs χ u r u'' r'' e e' d d' he hd c' hce' hinl
  obtain ⟨bE, hbE⟩ := F79.Kit.exists_labelBasis cs hM χ e hC
  have hσu : CoxeterSystem.geometricRepresentation cs u'' = CoxeterSystem.geometricRepresentation cs u :=
    F79.Kit.rep_eq_of_labels cs χ e bE hbE u'' u hu''
  -- (4) the frame of `c'`: `σ(u'' r'') = σ(u r'')`, so `c'` is the sheet `(u, r'', d, d')`
  have hσur : CoxeterSystem.geometricRepresentation cs (u'' * r'') =
      CoxeterSystem.geometricRepresentation cs (u * r'') := by
    rw [map_mul, map_mul, hσu]
  have hce2 : ∀ x, x ∈ c' ↔ ∃ s, F79.Kit.sheetVtx cs χ u r'' d d' s = x := by
    rw [← sheetVtx_congr cs χ u'' r'' u r'' d d' hσu hσur]
    exact hce'
  -- (5) the other X- vertices of `c` lie in `c'`: their roots are in `image d'` and `σ(r'')`, `σ(r)` agree there
  have hinr : ∀ j, j ≠ j0 → F79.Kit.sheetVtx cs χ u r e e' (Sum.inr j) ∈ c' := by
    intro j hj
    refine hsub (Finset.mem_erase.2 ⟨fun h => ?_, (hce _).2 ⟨Sum.inr j, rfl⟩⟩)
    exact hj (Sum.inr_injective (F79.Kit.sheetVtx_injective cs χ u r e e' he he' h))
  have hkey : ∀ j, j ≠ j0 → (∃ j', d' j' = e' j) ∧
      CoxeterSystem.geometricRepresentation cs (u * r'') (xv χ (e' j)) =
        CoxeterSystem.geometricRepresentation cs (u * r) (xv χ (e' j)) := by
    intro j hj
    obtain ⟨s, hs⟩ := (hce2 _).1 (hinr j hj)
    rcases s with i' | j'
    · have h3 : false = true := congrArg XiVtx.half hs
      exact absurd h3 (by decide)
    · have h1 : d' j' = e' j := congrArg (fun v : XiVtx B => v.vtx.root) hs
      have h2 : CoxeterSystem.geometricRepresentation cs (u * r'') (xv χ (d' j')) =
          CoxeterSystem.geometricRepresentation cs (u * r) (xv χ (e' j)) :=
        congrArg (fun v : XiVtx B => v.vtx.pt) hs
      rw [h1] at h2
      exact ⟨⟨j', h1⟩, h2⟩
  have hagree : ∀ j, j ≠ j0 → CoxeterSystem.geometricRepresentation cs r'' (xv χ (e' j)) =
      CoxeterSystem.geometricRepresentation cs r (xv χ (e' j)) := by
    intro j hj
    have h := (hkey j hj).2
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply] at h
    exact F16.Glue.geometricRepresentation_apply_injective cs u h
  -- (6) the cards and the unique new vertex `a'` of `c'`; it is an X- vertex `sheetVtx u r'' d d' (inr j1)`
  have hcardc : c.card = 2 * Fintype.card B := by
    have hc : c = Finset.univ.image (F79.Kit.sheetVtx cs χ u r e e') := by
      ext x
      rw [hce x]
      simp
    rw [hc, Finset.card_image_of_injective _ (F79.Kit.sheetVtx_injective cs χ u r e e' he he'),
      Finset.card_univ, Fintype.card_sum, two_mul]
  obtain ⟨a', ha'c', ha'c, -, -⟩ := F79.Kit.ridge_new c c' (hcard'.trans hcardc.symm) _ ha hne hsub
  obtain ⟨s1, hs1⟩ := (hce2 a').1 ha'c'
  rcases s1 with i1 | j1
  · -- an X+ new vertex would be a vertex of `c` (both X+ parts are `σ(u)(C, 1)+`)
    exfalso
    have hi : d i1 ∈ Finset.univ.image e := by
      rw [← hdE]
      exact Finset.mem_image_of_mem d (Finset.mem_univ i1)
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hi
    apply ha'c
    rw [← hs1]
    exact (hce _).2 ⟨Sum.inl i, by rw [F79.Kit.sheetVtx_inl, F79.Kit.sheetVtx_inl, hi]⟩
  -- (7) the new root `b1 = d' j1` is not a root of `C'`
  have hb1 : d' j1 ∉ Set.range e' := by
    rintro ⟨j, hj⟩
    by_cases hjj : j = j0
    ·
      rw [hjj] at hj
      have hsubE : Finset.univ.image e' ⊆ Finset.univ.image d' := by
        intro x hx
        obtain ⟨j2, -, rfl⟩ := Finset.mem_image.1 hx
        by_cases hj2 : j2 = j0
        · rw [hj2, hj]
          exact Finset.mem_image_of_mem d' (Finset.mem_univ j1)
        · obtain ⟨⟨j', hj'⟩, -⟩ := hkey j2 hj2
          rw [← hj']
          exact Finset.mem_image_of_mem d' (Finset.mem_univ j')
      have hdE' : Finset.univ.image d' = Finset.univ.image e' :=
        (Finset.eq_of_subset_of_card_le hsubE (by
          rw [Finset.card_image_of_injective _ hd', Finset.card_image_of_injective _ he'])).symm
      have hrr : r = r'' :=
        HXT60.sheet_unique cs χ ω hω k (F79.Base.clusterSpans cs hM χ) (Finset.univ.image e)
          (Finset.univ.image e') hC hC' r r'' hr (by rw [← hdE, ← hdE']; exact hr'')
      apply ha'c
      rw [← hs1, ← hrr]
      exact (hce _).2 ⟨Sum.inr j0, by rw [F79.Kit.sheetVtx_inr, F79.Kit.sheetVtx_inr, hj]⟩
    · -- `b1 = e' j`, `j ≠ j0`: then `a'` is the shared vertex `sheetVtx u r e e' (inr j) ∈ c`
      apply ha'c
      rw [← hs1]
      refine (hce _).2 ⟨Sum.inr j, ?_⟩
      rw [F79.Kit.sheetVtx_inr, F79.Kit.sheetVtx_inr, ← hj, (hkey j hjj).2]
  -- (8) the X- cluster of `c'` is the flip `image (update e' j0 b1)`
  have hsub8 : Finset.univ.image (Function.update e' j0 (d' j1)) ⊆ Finset.univ.image d' := by
    rw [F79.Kit.image_update e' he' j0 (d' j1)]
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Finset.mem_image_of_mem d' (Finset.mem_univ j1)
    · obtain ⟨hxne, hx⟩ := Finset.mem_erase.1 hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      have hj : j ≠ j0 := fun h => hxne (by rw [h])
      obtain ⟨⟨j', hj'⟩, -⟩ := hkey j hj
      rw [← hj']
      exact Finset.mem_image_of_mem d' (Finset.mem_univ j')
  have h8 : Finset.univ.image (Function.update e' j0 (d' j1)) = Finset.univ.image d' :=
    Finset.eq_of_subset_of_card_le hsub8 (by
      rw [Finset.card_image_of_injective _ hd',
        Finset.card_image_of_injective _ (F79.Kit.injective_update e' he' j0 (d' j1) hb1)])
  -- (9) the characterization of `c'`
  refine ⟨j0, d' j1, r'', rfl, hb1, ?_, ?_, hagree, ?_⟩
  · rw [h8]
    exact hD'
  · rw [h8, ← hdE]
    exact hr''
  · intro x
    rw [hce2 x]
    exact ⟨sheetVtx_mem_of_image cs χ u r'' d d' e (Function.update e' j0 (d' j1)) hdE h8.symm x,
      sheetVtx_mem_of_image cs χ u r'' e (Function.update e' j0 (d' j1)) d d' hdE.symm h8 x⟩

/-- the second facet `c'` through the ridge `c - {a}`, `a` an X- vertex
of the enumerated sheet `c = σ(u)((C, 1)+ ∪ (C', r)-)`, is the sheet `σ(u)((C, 1)+ ∪ (C'', r')-)` for the flip
`C'' = image (update e' j0 b1)`, `b1 ∉ C'`, of `C'` at the index `j0` of `a`, with `σ(r') x_b = σ(r) x_b` for the
shared roots `b = e' j`, `j ≠ j0`. -/
theorem ridge_minus (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (e e' : B → B →₀ ℝ) (u r : W) (he : Function.Injective e) (he' : Function.Injective e')
    (hC : IsCluster χ (Finset.univ.image e)) (hC' : IsCluster χ (Finset.univ.image e'))
    (hr : SheetAdj cs χ ω k (Finset.univ.image e) (Finset.univ.image e') r)
    {c c' : Finset (XiVtx B)} (hce : ∀ x, x ∈ c ↔ ∃ s, F79.Kit.sheetVtx cs χ u r e e' s = x)
    (hc' : c' ∈ facets (Xi cs χ ω k)) (a : XiVtx B) (ha : a ∈ c) (hhalf : a.half = true) (hne : c' ≠ c)
    (hsub : c.erase a ⊆ c') :
    ∃ (j0 : B) (b1 : B →₀ ℝ) (r' : W), a = F79.Kit.sheetVtx cs χ u r e e' (Sum.inr j0) ∧ b1 ∉ Set.range e' ∧
      IsCluster χ (Finset.univ.image (Function.update e' j0 b1)) ∧
      SheetAdj cs χ ω k (Finset.univ.image e) (Finset.univ.image (Function.update e' j0 b1)) r' ∧
      (∀ j, j ≠ j0 → CoxeterSystem.geometricRepresentation cs r' (xv χ (e' j)) =
        CoxeterSystem.geometricRepresentation cs r (xv χ (e' j))) ∧
      ∀ x, x ∈ c' ↔ ∃ s, F79.Kit.sheetVtx cs χ u r' e (Function.update e' j0 b1) s = x := by
  obtain ⟨d, d', u'', r'', hd, hd', -, hD', hr'', hce'⟩ := F79.Kit.exists_sheet_enum cs χ ω k hc'
  exact ridge_minus_of_enum cs hM χ ω hω k e e' u r he he' hC hC' hr hce (F79.Kit.card_facet cs χ ω k hc')
    d d' u'' r'' hd hd' hD' hr'' hce' a ha hhalf hne hsub

end U3

end F79.RidgeMinus
