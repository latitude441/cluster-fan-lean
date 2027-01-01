/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base007.Defs
public import Library.Base007.Bridge
public import Library.Base001.Sphere
public import Library.Base001.Glue
public import Library.Base002.JoinLinks

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F7.SC

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type*} [LinearOrder V]

/-! ## Facets and ridge adjacency in a vertex link -/

omit [LinearOrder V] in
private theorem union_singleton_eq [DecidableEq V] (s : Finset V) (v : V) : s ∪ {v} = insert v s :=
  Finset.union_singleton v s

/-- the facets of the vertex link `lk {v}` are the facets of `Δ` through `v`, minus `v`. -/
theorem mem_facets_link_iff (Δ : Finset (Finset V)) (hΔ : IsComplex Δ) (v : V) (t : Finset V) :
    t ∈ facets (link Δ {v}) ↔ v ∉ t ∧ insert v t ∈ facets Δ := by
  rw [F1.Glue.mem_facets_iff, F1.Glue.mem_facets_iff, F1.Sphere.mem_link,
    Finset.disjoint_singleton_right, union_singleton_eq]
  constructor
  · rintro ⟨⟨_, hvt, hins⟩, hmax⟩
    refine ⟨hvt, hins, fun u hu hsub => ?_⟩
    have hvu : v ∈ u := hsub (Finset.mem_insert_self v t)
    have h1 : u.erase v ∈ link Δ {v} := by
      rw [F1.Sphere.mem_link, Finset.disjoint_singleton_right, union_singleton_eq,
        Finset.insert_erase hvu]
      exact ⟨hΔ.2 u hu _ (Finset.erase_subset v u), Finset.notMem_erase v u, hu⟩
    have h4 : t ⊆ u.erase v := by
      intro x hx
      rw [Finset.mem_erase]
      exact ⟨fun h => hvt (h ▸ hx), hsub (Finset.mem_insert_of_mem hx)⟩
    have e := hmax (u.erase v) h1 h4
    rw [e, Finset.insert_erase hvu]
  · rintro ⟨hvt, hins, hmax⟩
    refine ⟨⟨hΔ.2 _ hins t (Finset.subset_insert v t), hvt, hins⟩, fun t' ht' hsub => ?_⟩
    rw [F1.Sphere.mem_link, Finset.disjoint_singleton_right, union_singleton_eq] at ht'
    obtain ⟨_, hvt', hins'⟩ := ht'
    have e := hmax (insert v t') hins' (Finset.insert_subset_insert v hsub)
    have e' := congrArg (fun s => s.erase v) e
    simp only [Finset.erase_insert hvt, Finset.erase_insert hvt'] at e'
    exact e'

/-- ridge adjacency in a vertex link is ridge adjacency of the facets through `v`. -/
theorem ridgeAdj_link_iff (Δ : Finset (Finset V)) (hΔ : IsComplex Δ) (v : V) (t t' : Finset V) :
    RidgeAdj (link Δ {v}) t t' ↔ v ∉ t ∧ v ∉ t' ∧ RidgeAdj Δ (insert v t) (insert v t') := by
  have key : v ∉ t → v ∉ t' →
      (insert v t ∩ insert v t').card = (t ∩ t').card + 1 ∧ (insert v t).card = t.card + 1 ∧
        (insert v t').card = t'.card + 1 := fun hvt hvt' => by
    have hvi : v ∉ t ∩ t' := fun h => hvt (Finset.mem_inter.1 h).1
    refine ⟨?_, Finset.card_insert_of_notMem hvt, Finset.card_insert_of_notMem hvt'⟩
    rw [← Finset.insert_inter_distrib, Finset.card_insert_of_notMem hvi]
  unfold RidgeAdj
  rw [mem_facets_link_iff Δ hΔ v t, mem_facets_link_iff Δ hΔ v t']
  constructor
  · rintro ⟨⟨hvt, hF⟩, ⟨hvt', hF'⟩, h1, h2⟩
    obtain ⟨k1, k2, k3⟩ := key hvt hvt'
    exact ⟨hvt, hvt', hF, hF', by omega, by omega⟩
  · rintro ⟨hvt, hvt', hF, hF', h1, h2⟩
    obtain ⟨k1, k2, k3⟩ := key hvt hvt'
    exact ⟨⟨hvt, hF⟩, ⟨hvt', hF'⟩, by omega, by omega⟩

/-- two facets of `Δ` through a vertex `a` are joined by a ridge chain, provided the link of `a`
is strongly connected (lift a chain of link facets by `insert a`). -/
theorem reach_of_mem_vertex (Δ : Finset (Finset V)) (hΔ : IsComplex Δ) (a : V)
    (hlk : StronglyConnected (link Δ {a})) (H H' : Finset V) (hH : H ∈ facets Δ) (hH' : H' ∈ facets Δ)
    (haH : a ∈ H) (haH' : a ∈ H') : Relation.ReflTransGen (RidgeAdj Δ) H H' := by
  have e1 : H.erase a ∈ facets (link Δ {a}) := by
    rw [mem_facets_link_iff Δ hΔ, Finset.insert_erase haH]
    exact ⟨Finset.notMem_erase a H, hH⟩
  have e2 : H'.erase a ∈ facets (link Δ {a}) := by
    rw [mem_facets_link_iff Δ hΔ, Finset.insert_erase haH']
    exact ⟨Finset.notMem_erase a H', hH'⟩
  have hc := hlk _ e1 _ e2
  have hc' : Relation.ReflTransGen (RidgeAdj Δ) (insert a (H.erase a)) (insert a (H'.erase a)) :=
    Relation.ReflTransGen.lift (insert a)
      (fun x y hxy => ((ridgeAdj_link_iff Δ hΔ a x y).1 hxy).2.2) _ _ hc
  rwa [Finset.insert_erase haH, Finset.insert_erase haH'] at hc'

/-- every face lies in a facet. -/
theorem exists_facet_superset (Δ : Finset (Finset V)) (s : Finset V) (hs : s ∈ Δ) :
    ∃ H ∈ facets Δ, s ⊆ H := by
  obtain ⟨t, ht, hst, hmax⟩ := F1.Sphere.exists_maximal Δ s hs
  exact ⟨t, F1.Glue.mem_facets_iff.2 ⟨ht, fun u hu htu => (hmax u hu htu).symm⟩, hst⟩

theorem stronglyConnected_of_links' (Δ : Finset (Finset V)) (hΔ : IsComplex Δ) (hpure : IsPure Δ)
    (hskel : SkeletonConnected Δ) (hlk : ∀ v : V, {v} ∈ Δ → StronglyConnected (link Δ {v})) :
    StronglyConnected Δ := by
  intro F hF G hG
  by_cases hF0 : F = ∅
  · subst hF0
    have e := (F1.Glue.mem_facets_iff.1 hF).2 G (F1.Glue.mem_facets_iff.1 hG).1 (Finset.empty_subset G)
    subst e
    exact Relation.ReflTransGen.refl
  by_cases hG0 : G = ∅
  · subst hG0
    have e := (F1.Glue.mem_facets_iff.1 hG).2 F (F1.Glue.mem_facets_iff.1 hF).1 (Finset.empty_subset F)
    subst e
    exact Relation.ReflTransGen.refl
  obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.2 hF0
  obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.2 hG0
  have hu1 : ({u} : Finset V) ∈ Δ :=
    hΔ.2 F (F1.Glue.mem_facets_iff.1 hF).1 {u} (Finset.singleton_subset_iff.2 hu)
  have hw1 : ({w} : Finset V) ∈ Δ :=
    hΔ.2 G (F1.Glue.mem_facets_iff.1 hG).1 {w} (Finset.singleton_subset_iff.2 hw)

  have hP : ∀ b : V, Relation.ReflTransGen (fun a b : V => ({a, b} : Finset V) ∈ Δ) u b →
      ∀ H ∈ facets Δ, b ∈ H → Relation.ReflTransGen (RidgeAdj Δ) F H := by
    intro b hb
    induction hb with
    | refl =>
      exact fun H hH huH => reach_of_mem_vertex Δ hΔ u (hlk u hu1) F H hF hH hu huH
    | @tail b c _ hbc ih =>
      intro H hH hcH
      obtain ⟨H₀, hH₀, hsub⟩ := exists_facet_superset Δ _ hbc
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
      have hc1 : ({c} : Finset V) ∈ Δ :=
        hΔ.2 _ hbc {c} (Finset.singleton_subset_iff.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self c)))
      exact (ih H₀ hH₀ hsub.1).trans (reach_of_mem_vertex Δ hΔ c (hlk c hc1) H₀ H hH₀ hH hsub.2 hcH)
  exact hP w (hskel u w hu1 hw1) G hG hw

/-! ## Joins -/

section JoinSC

variable {V' : Type*} [LinearOrder V']

/-- the facets of a join are the join faces of facets of the two factors. -/
theorem mem_facets_join_iff (K : Finset (Finset V)) (L : Finset (Finset V')) (u : Finset (V ⊕ₗ V')) :
    u ∈ facets (F2.join K L) ↔ F2.joinL u ∈ facets K ∧ F2.joinR u ∈ facets L := by
  rw [F1.Glue.mem_facets_iff, F1.Glue.mem_facets_iff, F1.Glue.mem_facets_iff,
    F2.JoinLinks.mem_join_iff K L u]
  constructor
  · rintro ⟨⟨hL, hR⟩, hmax⟩
    refine ⟨⟨hL, fun s hs hsub => ?_⟩, ⟨hR, fun t ht hsub => ?_⟩⟩
    · have hm : F2.joinFace s (F2.joinR u) ∈ F2.join K L := by
        rw [F2.JoinLinks.mem_join_iff, F2.JoinLinks.joinL_joinFace, F2.JoinLinks.joinR_joinFace]
        exact ⟨hs, hR⟩
      have hsu : u ⊆ F2.joinFace s (F2.joinR u) := by
        rw [F2.JoinLinks.subset_iff_parts, F2.JoinLinks.joinL_joinFace, F2.JoinLinks.joinR_joinFace]
        exact ⟨hsub, subset_rfl⟩
      exact (congrArg F2.joinL (hmax _ hm hsu)).trans (F2.JoinLinks.joinL_joinFace _ _)
    · have hm : F2.joinFace (F2.joinL u) t ∈ F2.join K L := by
        rw [F2.JoinLinks.mem_join_iff, F2.JoinLinks.joinL_joinFace, F2.JoinLinks.joinR_joinFace]
        exact ⟨hL, ht⟩
      have hsu : u ⊆ F2.joinFace (F2.joinL u) t := by
        rw [F2.JoinLinks.subset_iff_parts, F2.JoinLinks.joinL_joinFace, F2.JoinLinks.joinR_joinFace]
        exact ⟨subset_rfl, hsub⟩
      exact (congrArg F2.joinR (hmax _ hm hsu)).trans (F2.JoinLinks.joinR_joinFace _ _)
  · rintro ⟨⟨hL, hLmax⟩, ⟨hR, hRmax⟩⟩
    refine ⟨⟨hL, hR⟩, fun t ht hut => ?_⟩
    rw [F2.JoinLinks.mem_join_iff] at ht
    rw [F2.JoinLinks.subset_iff_parts] at hut
    have e1 := hLmax _ ht.1 hut.1
    have e2 := hRmax _ ht.2 hut.2
    calc u = F2.joinFace (F2.joinL u) (F2.joinR u) := (F2.JoinLinks.joinFace_joinL_joinR u).symm
      _ = F2.joinFace (F2.joinL t) (F2.joinR t) := by rw [e1, e2]
      _ = t := F2.JoinLinks.joinFace_joinL_joinR t

/-- a join face is a facet of the join iff both parts are facets. -/
theorem joinFace_mem_facets_join_iff (K : Finset (Finset V)) (L : Finset (Finset V')) (s : Finset V)
    (t : Finset V') : F2.joinFace s t ∈ facets (F2.join K L) ↔ s ∈ facets K ∧ t ∈ facets L := by
  rw [mem_facets_join_iff, F2.JoinLinks.joinL_joinFace, F2.JoinLinks.joinR_joinFace]

omit [LinearOrder V] [LinearOrder V'] in
/-- the number of vertices shared by two join faces with the same right part (any
`DecidableEq` instance on the join's vertices). -/
theorem card_joinFace_inter_left [DecidableEq V] [DecidableEq (V ⊕ₗ V')] (F F' : Finset V)
    (G : Finset V') : (F2.joinFace F G ∩ F2.joinFace F' G).card = (F ∩ F').card + G.card := by
  have e : F2.joinFace F G ∩ F2.joinFace F' G = F2.joinFace (F ∩ F') G := by
    ext x
    refine F2.JoinLinks.lex_cases
      (P := fun x => x ∈ F2.joinFace F G ∩ F2.joinFace F' G ↔ x ∈ F2.joinFace (F ∩ F') G) ?_ ?_ x
    · intro a
      rw [Finset.mem_inter, F2.JoinLinks.inl_mem_joinFace, F2.JoinLinks.inl_mem_joinFace,
        F2.JoinLinks.inl_mem_joinFace, Finset.mem_inter]
    · intro b
      rw [Finset.mem_inter, F2.JoinLinks.inr_mem_joinFace, F2.JoinLinks.inr_mem_joinFace,
        F2.JoinLinks.inr_mem_joinFace, and_self]
  rw [e, F2.JoinLinks.card_joinFace]

omit [LinearOrder V] [LinearOrder V'] in
/-- the same with the same left part. -/
theorem card_joinFace_inter_right [DecidableEq V'] [DecidableEq (V ⊕ₗ V')] (F : Finset V)
    (G G' : Finset V') : (F2.joinFace F G ∩ F2.joinFace F G').card = F.card + (G ∩ G').card := by
  have e : F2.joinFace F G ∩ F2.joinFace F G' = F2.joinFace F (G ∩ G') := by
    ext x
    refine F2.JoinLinks.lex_cases
      (P := fun x => x ∈ F2.joinFace F G ∩ F2.joinFace F G' ↔ x ∈ F2.joinFace F (G ∩ G')) ?_ ?_ x
    · intro a
      rw [Finset.mem_inter, F2.JoinLinks.inl_mem_joinFace, F2.JoinLinks.inl_mem_joinFace,
        F2.JoinLinks.inl_mem_joinFace, and_self]
    · intro b
      rw [Finset.mem_inter, F2.JoinLinks.inr_mem_joinFace, F2.JoinLinks.inr_mem_joinFace,
        F2.JoinLinks.inr_mem_joinFace, Finset.mem_inter]
  rw [e, F2.JoinLinks.card_joinFace]

/-- a ridge move in the left factor is a ridge move in the join. -/
theorem ridgeAdj_join_left (K : Finset (Finset V)) (L : Finset (Finset V')) {F F' : Finset V}
    {G : Finset V'} (h : RidgeAdj K F F') (hG : G ∈ facets L) :
    RidgeAdj (F2.join K L) (F2.joinFace F G) (F2.joinFace F' G) := by
  obtain ⟨hF, hF', h1, h2⟩ := h
  refine ⟨(joinFace_mem_facets_join_iff K L F G).2 ⟨hF, hG⟩,
    (joinFace_mem_facets_join_iff K L F' G).2 ⟨hF', hG⟩, ?_, ?_⟩
  · rw [card_joinFace_inter_left, F2.JoinLinks.card_joinFace]
    omega
  · rw [card_joinFace_inter_left, F2.JoinLinks.card_joinFace]
    omega

/-- a ridge move in the right factor is a ridge move in the join. -/
theorem ridgeAdj_join_right (K : Finset (Finset V)) (L : Finset (Finset V')) {F : Finset V}
    {G G' : Finset V'} (hF : F ∈ facets K) (h : RidgeAdj L G G') :
    RidgeAdj (F2.join K L) (F2.joinFace F G) (F2.joinFace F G') := by
  obtain ⟨hG, hG', h1, h2⟩ := h
  refine ⟨(joinFace_mem_facets_join_iff K L F G).2 ⟨hF, hG⟩,
    (joinFace_mem_facets_join_iff K L F G').2 ⟨hF, hG'⟩, ?_, ?_⟩
  · rw [card_joinFace_inter_right, F2.JoinLinks.card_joinFace]
    omega
  · rw [card_joinFace_inter_right, F2.JoinLinks.card_joinFace]
    omega

end JoinSC

theorem stronglyConnected_join' {V' : Type*} [LinearOrder V'] (K : Finset (Finset V))
    (L : Finset (Finset V')) (hK : IsComplex K) (hL : IsComplex L) (hKp : IsPure K) (hLp : IsPure L)
    (hKs : StronglyConnected K) (hLs : StronglyConnected L) : StronglyConnected (join K L) := by
  rw [F7.Bridge.join_eq_port]
  intro u hu u' hu'
  rw [mem_facets_join_iff] at hu hu'
  have h1 : Relation.ReflTransGen (RidgeAdj (F2.join K L))
      (F2.joinFace (F2.joinL u) (F2.joinR u)) (F2.joinFace (F2.joinL u') (F2.joinR u)) :=
    Relation.ReflTransGen.lift (fun F => F2.joinFace F (F2.joinR u))
      (fun a b hab => ridgeAdj_join_left K L hab hu.2) _ _ (hKs _ hu.1 _ hu'.1)
  have h2 : Relation.ReflTransGen (RidgeAdj (F2.join K L))
      (F2.joinFace (F2.joinL u') (F2.joinR u)) (F2.joinFace (F2.joinL u') (F2.joinR u')) :=
    Relation.ReflTransGen.lift (fun G => F2.joinFace (F2.joinL u') G)
      (fun a b hab => ridgeAdj_join_right K L hu'.1 hab) _ _ (hLs _ hu.2 _ hu'.2)
  have h := h1.trans h2
  rwa [F2.JoinLinks.joinFace_joinL_joinR, F2.JoinLinks.joinFace_joinL_joinR] at h

theorem eq_of_stronglyConnected' {α : Type*} (Δ : Finset (Finset V)) (hΔ : StronglyConnected Δ)
    (f : Finset V → α) (hf : ∀ F G, RidgeAdj Δ F G → f F = f G) :
    ∀ F ∈ facets Δ, ∀ G ∈ facets Δ, f F = f G := by
  intro F hF G hG
  have h := hΔ F hF G hG
  clear hG
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (hf _ _ hbc)

end F7.SC
