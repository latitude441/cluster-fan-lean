/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base002.Defs
public import Library.Base001.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F2.JoinLinks

open F1 F2

attribute [local instance high] Finset.decidableDforallFinset

variable {V V' : Type*} [LinearOrder V] [LinearOrder V']

/-! ## Membership in join faces and in the two parts -/

omit [LinearOrder V] [LinearOrder V'] in
/-- Membership in a join face. -/
theorem mem_joinFace (s : Finset V) (t : Finset V') (x : V ⊕ₗ V') :
    x ∈ joinFace s t ↔ ofLex x ∈ s.disjSum t := by
  unfold joinFace
  rw [Finset.mem_map_equiv, toLex_symm_eq]

omit [LinearOrder V] [LinearOrder V'] in
theorem inl_mem_joinFace (s : Finset V) (t : Finset V') (a : V) :
    toLex (Sum.inl a : V ⊕ V') ∈ joinFace s t ↔ a ∈ s := by
  rw [mem_joinFace, ofLex_toLex, Finset.inl_mem_disjSum]

omit [LinearOrder V] [LinearOrder V'] in
theorem inr_mem_joinFace (s : Finset V) (t : Finset V') (b : V') :
    toLex (Sum.inr b : V ⊕ V') ∈ joinFace s t ↔ b ∈ t := by
  rw [mem_joinFace, ofLex_toLex, Finset.inr_mem_disjSum]

omit [LinearOrder V] [LinearOrder V'] in
theorem mem_joinL (u : Finset (V ⊕ₗ V')) (a : V) : a ∈ joinL u ↔ toLex (Sum.inl a : V ⊕ V') ∈ u := by
  unfold joinL
  rw [Finset.mem_toLeft, Finset.mem_map_equiv, ofLex_symm_eq]

omit [LinearOrder V] [LinearOrder V'] in
theorem mem_joinR (u : Finset (V ⊕ₗ V')) (b : V') : b ∈ joinR u ↔ toLex (Sum.inr b : V ⊕ V') ∈ u := by
  unfold joinR
  rw [Finset.mem_toRight, Finset.mem_map_equiv, ofLex_symm_eq]

omit [LinearOrder V] [LinearOrder V'] in
/-- Case analysis on a vertex of the join. -/
theorem lex_cases {P : V ⊕ₗ V' → Prop} (hl : ∀ a : V, P (toLex (Sum.inl a)))
    (hr : ∀ b : V', P (toLex (Sum.inr b))) (x : V ⊕ₗ V') : P x := by
  obtain ⟨y, rfl⟩ := toLex.surjective x
  cases y with
  | inl a => exact hl a
  | inr b => exact hr b

/-! ## The suggested internal lemmas -/

omit [LinearOrder V] [LinearOrder V'] in
/-- Internal. -/
theorem joinL_joinFace (s : Finset V) (t : Finset V') : joinL (joinFace s t) = s := by
  ext a
  rw [mem_joinL, inl_mem_joinFace]

omit [LinearOrder V] [LinearOrder V'] in
/-- Internal. -/
theorem joinR_joinFace (s : Finset V) (t : Finset V') : joinR (joinFace s t) = t := by
  ext b
  rw [mem_joinR, inr_mem_joinFace]

omit [LinearOrder V] [LinearOrder V'] in
/-- every finite set of vertices of the join is the join face of its two parts. -/
theorem joinFace_joinL_joinR (u : Finset (V ⊕ₗ V')) : joinFace (joinL u) (joinR u) = u := by
  ext x
  refine lex_cases (P := fun x => x ∈ joinFace (joinL u) (joinR u) ↔ x ∈ u) ?_ ?_ x
  · intro a
    rw [inl_mem_joinFace, mem_joinL]
  · intro b
    rw [inr_mem_joinFace, mem_joinR]

/-- Internal. -/
theorem mem_join_iff (K : Finset (Finset V)) (L : Finset (Finset V')) (u : Finset (V ⊕ₗ V')) :
    u ∈ join K L ↔ joinL u ∈ K ∧ joinR u ∈ L := by
  unfold join
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨s, t⟩, hst, rfl⟩
    rw [Finset.mem_product] at hst
    rw [joinL_joinFace, joinR_joinFace]
    exact hst
  · rintro ⟨h1, h2⟩
    exact ⟨(joinL u, joinR u), Finset.mem_product.2 ⟨h1, h2⟩, joinFace_joinL_joinR u⟩

omit [LinearOrder V] [LinearOrder V'] in
/-- Internal. -/
theorem card_joinFace (s : Finset V) (t : Finset V') : (joinFace s t).card = s.card + t.card := by
  unfold joinFace
  rw [Finset.card_map, Finset.card_disjSum]

/-! ## Componentwise inclusion, union, disjointness -/

omit [LinearOrder V] [LinearOrder V'] in
theorem subset_iff_parts (u v : Finset (V ⊕ₗ V')) :
    u ⊆ v ↔ joinL u ⊆ joinL v ∧ joinR u ⊆ joinR v := by
  constructor
  · intro h
    refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · rw [mem_joinL] at ha ⊢
      exact h ha
    · rw [mem_joinR] at hb ⊢
      exact h hb
  · rintro ⟨h1, h2⟩ x hx
    refine lex_cases (P := fun x => x ∈ u → x ∈ v) ?_ ?_ x hx
    · intro a ha
      rw [← mem_joinL] at ha ⊢
      exact h1 ha
    · intro b hb
      rw [← mem_joinR] at hb ⊢
      exact h2 hb

omit [LinearOrder V'] in
/-- Stated for any `DecidableEq` instance on the vertices of the join (the link's union uses the one of the
linear order `V ⊕ₗ V'`). -/
theorem joinL_union [DecidableEq (V ⊕ₗ V')] (u v : Finset (V ⊕ₗ V')) :
    joinL (u ∪ v) = joinL u ∪ joinL v := by
  ext a
  rw [Finset.mem_union, mem_joinL, mem_joinL, mem_joinL, Finset.mem_union]

omit [LinearOrder V] in
theorem joinR_union [DecidableEq (V ⊕ₗ V')] (u v : Finset (V ⊕ₗ V')) :
    joinR (u ∪ v) = joinR u ∪ joinR v := by
  ext b
  rw [Finset.mem_union, mem_joinR, mem_joinR, mem_joinR, Finset.mem_union]

omit [LinearOrder V] [LinearOrder V'] in
theorem joinL_empty : joinL (∅ : Finset (V ⊕ₗ V')) = ∅ := by
  ext a
  rw [mem_joinL]
  simp

omit [LinearOrder V] [LinearOrder V'] in
theorem joinR_empty : joinR (∅ : Finset (V ⊕ₗ V')) = ∅ := by
  ext b
  rw [mem_joinR]
  simp

omit [LinearOrder V] [LinearOrder V'] in
theorem disjoint_iff_parts (u v : Finset (V ⊕ₗ V')) :
    Disjoint u v ↔ Disjoint (joinL u) (joinL v) ∧ Disjoint (joinR u) (joinR v) := by
  simp only [Finset.disjoint_left]
  constructor
  · intro h
    refine ⟨fun a ha ha' => ?_, fun b hb hb' => ?_⟩
    · rw [mem_joinL] at ha ha'
      exact h ha ha'
    · rw [mem_joinR] at hb hb'
      exact h hb hb'
  · rintro ⟨h1, h2⟩ x hx
    refine lex_cases (P := fun x => x ∈ u → x ∉ v) ?_ ?_ x hx
    · intro a ha ha'
      rw [← mem_joinL] at ha ha'
      exact h1 ha ha'
    · intro b hb hb'
      rw [← mem_joinR] at hb hb'
      exact h2 hb hb'

/-! ## Dimension of a join; no homology above the largest face -/

theorem sup_card_join (K : Finset (Finset V)) (L : Finset (Finset V')) (hK : K.Nonempty)
    (hL : L.Nonempty) :
    (join K L).sup Finset.card = K.sup Finset.card + L.sup Finset.card := by
  apply le_antisymm
  · rw [Finset.sup_le_iff]
    intro u hu
    rw [mem_join_iff] at hu
    rw [← joinFace_joinL_joinR u, card_joinFace]
    exact Nat.add_le_add (Finset.le_sup (f := Finset.card) hu.1)
      (Finset.le_sup (f := Finset.card) hu.2)
  · obtain ⟨s, hs, hs'⟩ := Finset.exists_mem_eq_sup K hK Finset.card
    obtain ⟨t, ht, ht'⟩ := Finset.exists_mem_eq_sup L hL Finset.card
    rw [hs', ht', ← card_joinFace]
    apply Finset.le_sup (f := Finset.card)
    rw [mem_join_iff, joinL_joinFace, joinR_joinFace]
    exact ⟨hs, ht⟩

/-- `dim (K * L) = dim K + dim L + 1` when both contain the empty face. -/
theorem dim_join (K : Finset (Finset V)) (L : Finset (Finset V')) (hK : ∅ ∈ K) (hL : ∅ ∈ L) :
    dim (join K L) = dim K + dim L + 1 := by
  unfold dim
  rw [sup_card_join K L ⟨∅, hK⟩ ⟨∅, hL⟩]
  push_cast
  ring

/-- (restated without the unused `[Fintype V]` and complex hypothesis): no faces with `n + 1`
vertices, no homology in degree `n`. The chain group `C~_n` is then the zero module. -/
theorem homology_subsingleton_of_card_le {W : Type*} [LinearOrder W] (K : Finset (Finset W)) (e : ℤ)
    (hcard : ∀ s ∈ K, (s.card : ℤ) ≤ e + 1) (n : ℤ) (hn : e < n) : Subsingleton (homology K n) := by
  have hE : IsEmpty (faces K n) := by
    constructor
    rintro ⟨s, hs⟩
    simp only [faces, Finset.mem_filter] at hs
    have := hcard s hs.1
    omega
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  have hxy : x = y := Subtype.ext (funext fun f => (hE.false f).elim)
  rw [hxy]

/-! ## The exports -/

theorem isComplex_join' (K : Finset (Finset V)) (L : Finset (Finset V')) (hK : IsComplex K)
    (hL : IsComplex L) : IsComplex (join K L) := by
  refine ⟨?_, ?_⟩
  · rw [mem_join_iff, joinL_empty, joinR_empty]
    exact ⟨hK.1, hL.1⟩
  · intro u hu w hw
    rw [mem_join_iff] at hu ⊢
    rw [subset_iff_parts] at hw
    exact ⟨hK.2 _ hu.1 _ hw.1, hL.2 _ hu.2 _ hw.2⟩

theorem link_join' (K : Finset (Finset V)) (L : Finset (Finset V')) (s : Finset V) (t : Finset V') :
    link (join K L) (joinFace s t) = join (link K s) (link L t) := by
  ext u
  simp only [link, Finset.mem_filter, mem_join_iff, disjoint_iff_parts, joinL_union, joinR_union,
    joinL_joinFace, joinR_joinFace]
  tauto

/-- Every face of a join is the join face of a face of each factor. -/
theorem exists_of_mem_join {K : Finset (Finset V)} {L : Finset (Finset V')} {u : Finset (V ⊕ₗ V')}
    (hu : u ∈ join K L) : ∃ s t, s ∈ K ∧ t ∈ L ∧ joinFace s t = u := by
  rw [mem_join_iff] at hu
  exact ⟨joinL u, joinR u, hu.1, hu.2, joinFace_joinL_joinR u⟩

/-- Faces of a join of complexes whose faces have at most `p + 1`, `q + 1` vertices have at most
`(p + q + 1) + 1` vertices. -/
theorem card_le_of_mem_join {K : Finset (Finset V)} {L : Finset (Finset V')} {p q : ℤ}
    (hK : ∀ s ∈ K, (s.card : ℤ) ≤ p + 1) (hL : ∀ t ∈ L, (t.card : ℤ) ≤ q + 1) :
    ∀ u ∈ join K L, (u.card : ℤ) ≤ p + q + 1 + 1 := by
  intro u hu
  obtain ⟨s, t, hs, ht, rfl⟩ := exists_of_mem_join hu
  rw [card_joinFace]
  have h1 := hK s hs
  have h2 := hL t ht
  push_cast
  linarith

/-- The top homology and the vanishing below the top of a homology sphere, read at the empty face. -/
theorem sphere_top_and_below {W : Type*} [LinearOrder W] [Fintype W] (Δ : Finset (Finset W)) (d : ℤ)
    (hΔ : IsHomologySphere Δ d) :
    Nonempty (homology Δ d ≃ₗ[ℤ] ℤ) ∧ ∀ i : ℤ, i < d → Subsingleton (homology Δ i) := by
  have hS : SphereFacts W := F1.Sphere.sphereFacts
  refine ⟨?_, fun i hi => ?_⟩
  · have h := (hΔ.2 ∅ hΔ.1.1 d).1 (by simp)
    rwa [hS.link_empty] at h
  · have h := (hΔ.2 ∅ hΔ.1.1 i).2 (by simp; omega)
    rwa [hS.link_empty] at h

theorem join_isHomologySphere' [Fintype V] [Fintype V'] (hv : JoinVanishProp V V')
    (ht : JoinTopProp V V') (K : Finset (Finset V)) (L : Finset (Finset V')) (p q : ℤ)
    (hK : IsHomologySphere K p) (hL : IsHomologySphere L q) :
    IsHomologySphere (join K L) (p + q + 1) := by
  have hS : SphereFacts V := F1.Sphere.sphereFacts
  have hS' : SphereFacts V' := F1.Sphere.sphereFacts
  refine ⟨isComplex_join' K L hK.1 hL.1, ?_⟩
  intro u hu i
  obtain ⟨s, t, hs, htL, rfl⟩ := exists_of_mem_join hu
  rw [link_join', card_joinFace]
  have hKs := hS.sphere_link K p s hK hs
  have hLt := hS'.sphere_link L q t hL htL
  obtain ⟨topK, vanK⟩ := sphere_top_and_below _ _ hKs
  obtain ⟨topL, vanL⟩ := sphere_top_and_below _ _ hLt
  have hdeg : p + q + 1 - ((s.card + t.card : ℕ) : ℤ) =
      (p - (s.card : ℤ)) + (q - (t.card : ℤ)) + 1 := by
    push_cast
    ring
  rw [hdeg]
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · subst hi
    exact ht _ _ _ _ hKs.1 hLt.1 (hS.sphere_card_le _ _ hKs) (hS'.sphere_card_le _ _ hLt) topK topL
  · rcases lt_or_gt_of_ne hi with hlt | hgt
    · exact hv _ _ _ _ hKs.1 hLt.1 vanK vanL i hlt
    · exact homology_subsingleton_of_card_le _ _
        (card_le_of_mem_join (hS.sphere_card_le _ _ hKs) (hS'.sphere_card_le _ _ hLt)) i hgt

theorem join_isCM' [Fintype V] [Fintype V'] (hv : JoinVanishProp V V') (K : Finset (Finset V))
    (L : Finset (Finset V')) (hK : IsCM K) (hL : IsCM L) : IsCM (join K L) := by
  have hS : SphereFacts V := F1.Sphere.sphereFacts
  have hS' : SphereFacts V' := F1.Sphere.sphereFacts
  refine ⟨isComplex_join' K L hK.1 hL.1, ?_⟩
  intro u hu i hi
  obtain ⟨s, t, hs, htL, rfl⟩ := exists_of_mem_join hu
  rw [link_join'] at hi ⊢
  have hKc := hS.isComplex_link K s hK.1 hs
  have hLc := hS'.isComplex_link L t hL.1 htL
  rw [dim_join _ _ hKc.1 hLc.1] at hi
  exact hv _ _ _ _ hKc hLc (fun j hj => hK.2 s hs j hj) (fun j hj => hL.2 t htL j hj) i hi

end F2.JoinLinks
