/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

-- Library: SlantJoin.del, SlantJoin.link, SlantJoin.VD, SlantJoin.PureN, SlantJoin.IsShelling, SlantJoin.Shellable, SlantJoin.onLabels, SlantJoin.StepClosed, SlantJoin.PS, SlantJoin.LinkClosed

open Finset

namespace SlantJoin

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The faces without the vertex `v`. -/
def del (K : Set (Finset α)) (v : α) : Set (Finset α) := {s | s ∈ K ∧ v ∉ s}

/-- The link of the vertex `v`. -/
def link (K : Set (Finset α)) (v : α) : Set (Finset α) := {s | v ∉ s ∧ insert v s ∈ K}

/-- Vertex decomposable, facets with `n` vertices. -/
inductive VD : ℕ → Set (Finset α) → Prop
  | simplex (σ : Finset α) : VD σ.card {s | s ⊆ σ}
  | step {n : ℕ} {K : Set (Finset α)} (v : α) (down : ∀ s ∈ K, ∀ t, t ⊆ s → t ∈ K)
      (hd : VD (n + 1) (del K v)) (hl : VD n (link K v)) : VD (n + 1) K

/-- Each face lies in a face with `n` vertices. -/
def PureN (n : ℕ) (K : Set (Finset α)) : Prop := ∀ s ∈ K, ∃ t ∈ K, s ⊆ t ∧ t.card = n

/-- A list of sets is a shelling: each set `F` of the list meets each earlier set `G` inside a set `F - x` that is
the intersection of `F` with an earlier set `H`. -/
def IsShelling (l : List (Finset α)) : Prop :=
  ∀ a F b, l = a ++ F :: b → ∀ G ∈ a, ∃ H ∈ a, ∃ x ∈ F, G ∩ F ⊆ F.erase x ∧ H ∩ F = F.erase x

/-- `K` is shellable with facets of `n` vertices: a list without repetition of all the facets is a shelling. -/
def Shellable (n : ℕ) (K : Set (Finset α)) : Prop :=
  ∃ l : List (Finset α), l.Nodup ∧ (∀ F, F ∈ l ↔ F ∈ K ∧ F.card = n) ∧ IsShelling l

/-- The faces with all labels in `S`. -/
def onLabels (K : Set (Finset α)) (lab : α → β) (S : Set β) : Set (Finset α) := {s | s ∈ K ∧ ∀ v ∈ s, lab v ∈ S}

/-- A property of complexes that passes from the deletion and the link of a vertex to the complex. -/
def StepClosed (P : ℕ → Set (Finset α) → Prop) : Prop :=
  ∀ (n : ℕ) (K : Set (Finset α)) (v : α), (∀ s ∈ K, ∀ t, t ⊆ s → t ∈ K) →
    P (n + 1) (del K v) → P n (link K v) → P (n + 1) K

theorem stepClosed_vd : StepClosed (α := α) VD := fun _ _ v down hd hl => VD.step v down hd hl

/-- Pure and shellable. -/
def PS (n : ℕ) (K : Set (Finset α)) : Prop := PureN n K ∧ Shellable n K

theorem stepClosed_ps : StepClosed (α := α) PS := by
  intro n K v down hd hl
  obtain ⟨pd, l1, nd1, m1, s1⟩ := hd
  obtain ⟨pl, l2, nd2, m2, s2⟩ := hl
  refine ⟨?_, l1 ++ l2.map (insert v), ?_, ?_, ?_⟩
  · intro s hs
    by_cases hv : v ∈ s
    · have h1 : s.erase v ∈ link K v := ⟨Finset.notMem_erase v s, by rwa [Finset.insert_erase hv]⟩
      obtain ⟨t, ht, hst, hc⟩ := pl _ h1
      refine ⟨insert v t, ht.2, ?_, by rw [Finset.card_insert_of_notMem ht.1, hc]⟩
      rw [← Finset.insert_erase hv]
      exact Finset.insert_subset_insert v hst
    · obtain ⟨t, ht, hst, hc⟩ := pd s ⟨hs, hv⟩
      exact ⟨t, ht.1, hst, hc⟩
  · refine List.Nodup.append nd1 ?_ ?_
    · refine (List.nodup_map_iff_inj_on nd2).2 ?_
      intro x hx y hy hxy
      have hvx := ((m2 x).1 hx).1.1
      have hvy := ((m2 y).1 hy).1.1
      rw [← Finset.erase_insert hvx, ← Finset.erase_insert hvy, hxy]
    · intro F hF hF'
      obtain ⟨F', _, rfl⟩ := List.mem_map.1 hF'
      exact ((m1 _).1 hF).1.2 (Finset.mem_insert_self v F')
  · intro F
    rw [List.mem_append, List.mem_map, m1]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨F', h1, rfl⟩)
      · exact ⟨h1.1, h2⟩
      · obtain ⟨h1, h2⟩ := (m2 F').1 h1
        exact ⟨h1.2, by rw [Finset.card_insert_of_notMem h1.1, h2]⟩
    · rintro ⟨h1, h2⟩
      by_cases hv : v ∈ F
      · refine Or.inr ⟨F.erase v, (m2 _).2 ⟨⟨Finset.notMem_erase v F, by rwa [Finset.insert_erase hv]⟩, ?_⟩,
          Finset.insert_erase hv⟩
        rw [Finset.card_erase_of_mem hv, h2]; rfl
      · exact Or.inl ⟨⟨h1, hv⟩, h2⟩
  · intro a F b hab G hG
    rcases List.append_eq_append_iff.1 hab with ⟨c, rfl, hc⟩ | ⟨c, hc1, hc2⟩
    · -- `F` is a new facet
      obtain ⟨a2, r, hl2, hca, hr⟩ := List.map_eq_append_iff.1 hc
      obtain ⟨F', b2, rfl, hF', hb2⟩ := List.map_eq_cons_iff.1 hr
      subst hF' hca
      have hFl : F' ∈ link K v ∧ F'.card = n := (m2 F').1 (by rw [hl2]; simp)
      have hvF := hFl.1.1
      have her : (insert v F').erase v = F' := Finset.erase_insert hvF
      rcases List.mem_append.1 hG with hG | hG
      · -- against an old facet
        have hGv : v ∉ G := ((m1 G).1 hG).1.2
        have hFd : F' ∈ del K v := ⟨down _ hFl.1.2 _ (Finset.subset_insert v F'), hvF⟩
        obtain ⟨H, hH, hsub, hc⟩ := pd F' hFd
        refine ⟨H, List.mem_append_left _ ((m1 H).2 ⟨hH, hc⟩), v, Finset.mem_insert_self v F', ?_, ?_⟩
        · intro x hx
          rw [Finset.mem_inter] at hx
          exact Finset.mem_erase.2 ⟨fun h => hGv (h ▸ hx.1), hx.2⟩
        · rw [her, Finset.inter_insert_of_notMem hH.2]
          exact Finset.inter_eq_right.2 hsub
      · -- against an earlier new facet
        obtain ⟨G', hG', rfl⟩ := List.mem_map.1 hG
        obtain ⟨H', hH', x, hx, h1, h2⟩ := s2 a2 F' b2 hl2 G' hG'
        have hxv : x ≠ v := fun h => hvF (h ▸ hx)
        refine ⟨insert v H', List.mem_append_right _ (List.mem_map_of_mem hH'), x,
          Finset.mem_insert_of_mem hx, ?_, ?_⟩
        · rw [← Finset.insert_inter_distrib, Finset.erase_insert_of_ne hxv.symm]
          exact Finset.insert_subset_insert v h1
        · rw [← Finset.insert_inter_distrib, Finset.erase_insert_of_ne hxv.symm, h2]
    · -- `F` is an old facet
      rcases c with _ | ⟨F0, c⟩
      · -- the cut is at the end of the old list
        simp only [List.append_nil] at hc1
        simp only [List.nil_append] at hc2
        subst hc1
        obtain ⟨F', b2, hl2, hF', hb2⟩ := List.map_eq_cons_iff.1 hc2.symm
        subst hF'
        have hFl : F' ∈ link K v ∧ F'.card = n := (m2 F').1 (by rw [hl2]; simp)
        have hvF := hFl.1.1
        have hGv : v ∉ G := ((m1 G).1 hG).1.2
        have hFd : F' ∈ del K v := ⟨down _ hFl.1.2 _ (Finset.subset_insert v F'), hvF⟩
        obtain ⟨H, hH, hsub, hc⟩ := pd F' hFd
        refine ⟨H, (m1 H).2 ⟨hH, hc⟩, v, Finset.mem_insert_self v F', ?_, ?_⟩
        · intro x hx
          rw [Finset.mem_inter] at hx
          exact Finset.mem_erase.2 ⟨fun h => hGv (h ▸ hx.1), hx.2⟩
        · rw [Finset.erase_insert hvF, Finset.inter_insert_of_notMem hH.2]
          exact Finset.inter_eq_right.2 hsub
      · simp only [List.cons_append, List.cons.injEq] at hc2
        obtain ⟨rfl, _⟩ := hc2
        exact s1 a F c hc1 G hG

omit [DecidableEq β] in
/-- One label: all atoms over `l` are deleted one after the other. No lifting is needed. -/
theorem atom_step [Finite α] {P : ℕ → Set (Finset α) → Prop} (hP : StepClosed P) {n : ℕ} {K : Set (Finset α)}
    {lab : α → β} (down : ∀ s ∈ K, ∀ t, t ⊆ s → t ∈ K)
    (inj : ∀ s ∈ K, ∀ v ∈ s, ∀ w ∈ s, lab v = lab w → v = w) {S : Set β} {l : β}
    (hlk : ∀ v, lab v = l → {v} ∈ onLabels K lab S → P n (link (onLabels K lab S) v))
    (hd : P (n + 1) (onLabels K lab (S \ {l}))) : P (n + 1) (onLabels K lab S) := by
  classical
  have := Fintype.ofFinite α
  set W := onLabels K lab S with hW
  have hdown : ∀ s ∈ W, ∀ t, t ⊆ s → t ∈ W := fun s hs t hts => ⟨down s hs.1 t hts, fun v hv => hs.2 v (hts hv)⟩
  have key : ∀ A : Finset α, (∀ v ∈ A, lab v = l) → P (n + 1) {s | s ∈ W ∧ ∀ v ∈ s, lab v = l → v ∈ A} := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro _
      have : {s | s ∈ W ∧ ∀ v ∈ s, lab v = l → v ∈ (∅ : Finset α)} = onLabels K lab (S \ {l}) := by
        ext s
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h1.1, fun v hv => ⟨h1.2 v hv, fun h => absurd (h2 v hv (Set.mem_singleton_iff.1 h)) (Finset.notMem_empty v)⟩⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, fun v hv => (h2 v hv).1⟩, fun v hv h => absurd (Set.mem_singleton_iff.2 h) (h2 v hv).2⟩
      rw [this]; exact hd
    | insert v A hvA ih =>
      intro hA
      have hv : lab v = l := hA v (Finset.mem_insert_self v A)
      have ih' := ih fun w hw => hA w (Finset.mem_insert_of_mem hw)
      have hdel : del {s | s ∈ W ∧ ∀ w ∈ s, lab w = l → w ∈ insert v A} v
          = {s | s ∈ W ∧ ∀ w ∈ s, lab w = l → w ∈ A} := by
        ext s
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨h1, fun w hw hwl => (Finset.mem_insert.1 (h2 w hw hwl)).resolve_left fun h => h3 (h ▸ hw)⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, fun w hw hwl => Finset.mem_insert_of_mem (h2 w hw hwl)⟩, fun h => hvA (h2 v h hv)⟩
      by_cases hvW : ({v} : Finset α) ∈ W
      · refine hP n _ v ?_ (by rw [hdel]; exact ih') ?_
        · rintro s ⟨h1, h2⟩ t hts
          exact ⟨hdown s h1 t hts, fun w hw => h2 w (hts hw)⟩
        · have : link {s | s ∈ W ∧ ∀ w ∈ s, lab w = l → w ∈ insert v A} v = link W v := by
            ext s
            constructor
            · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
            · rintro ⟨h1, h2⟩
              refine ⟨h1, h2, fun w hw hwl => ?_⟩
              rw [inj _ h2.1 w hw v (Finset.mem_insert_self v s) (hwl.trans hv.symm)]
              exact Finset.mem_insert_self v A
          rw [this]; exact hlk v hv hvW
      · have : {s | s ∈ W ∧ ∀ w ∈ s, lab w = l → w ∈ insert v A}
            = {s | s ∈ W ∧ ∀ w ∈ s, lab w = l → w ∈ A} := by
          rw [← hdel]
          ext s
          exact ⟨fun h => ⟨h, fun hvs => hvW (hdown s h.1 {v} (Finset.singleton_subset_iff.2 hvs))⟩, fun h => h.1⟩
        rw [this]; exact ih'
  have h := key (Finset.univ.filter fun v => lab v = l) (by simp)
  have e : {s | s ∈ W ∧ ∀ v ∈ s, lab v = l → v ∈ Finset.univ.filter fun v => lab v = l} = W := by
    ext s; simp
  rwa [e] at h

omit [DecidableEq β] in
/-- The link of an atom in a window is the window of the link without the label of the atom. -/
theorem link_onLabels {K : Set (Finset α)} {lab : α → β} (inj : ∀ s ∈ K, ∀ v ∈ s, ∀ w ∈ s, lab v = lab w → v = w)
    {S : Set β} {v : α} (hv : lab v ∈ S) :
    link (onLabels K lab S) v = onLabels (link K v) lab (S \ {lab v}) := by
  ext s
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, fun w hw => ⟨h3 w (Finset.mem_insert_of_mem hw), fun h => h1 ?_⟩⟩
    rw [← inj _ h2 w (Finset.mem_insert_of_mem hw) v (Finset.mem_insert_self v s) (Set.mem_singleton_iff.1 h)]
    exact hw
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, h2, fun w hw => ?_⟩
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact hv
    · exact (h3 w hw).1

/-- each member is a base (it has the property `P`), or one label `l` of `S`
can go: the window without `l` is in the class, and for each atom `v` over `l` the link of `v` without `l` is in it. -/
structure LinkClosed (P : ℕ → Set (Finset α) → Prop) (lab : α → β)
    (Cls : ℕ → Set (Finset α) → Set β → Prop) : Prop where
  down : ∀ n K S, Cls n K S → ∀ s ∈ K, ∀ t, t ⊆ s → t ∈ K
  inj : ∀ n K S, Cls n K S → ∀ s ∈ K, ∀ v ∈ s, ∀ w ∈ s, lab v = lab w → v = w
  step : ∀ n K S, Cls n K S → P n (onLabels K lab S) ∨ ∃ m l, n = m + 1 ∧ l ∈ S ∧ Cls (m + 1) K (S \ {l}) ∧
    ∀ v, lab v = l → {v} ∈ K → Cls m (link K v) (S \ {l})

omit [DecidableEq β] in
/-- In a link-closed class every window has the property. The link windows are no longer a hypothesis:
only the base windows are. -/
theorem join_rule [Finite α] {P : ℕ → Set (Finset α) → Prop} (hP : StepClosed P) {lab : α → β}
    {Cls : ℕ → Set (Finset α) → Set β → Prop} (hC : LinkClosed P lab Cls) :
    ∀ (N : ℕ) (n : ℕ) (K : Set (Finset α)) (S : Set β), S.Finite → S.ncard = N → Cls n K S →
      P n (onLabels K lab S) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro n K S hS hN hc
    rcases hC.step n K S hc with h | ⟨m, l, rfl, hl, h1, h2⟩
    · exact h
    · have hlt : (S \ {l}).ncard < N := by rw [← hN]; exact Set.ncard_sdiff_singleton_lt_of_mem hl hS
      refine atom_step hP (hC.down _ _ _ hc) (hC.inj _ _ _ hc) (l := l) (fun v hv hvK => ?_)
        (ih _ hlt _ _ _ hS.sdiff rfl h1)
      have hl' : lab v ∈ S := by rw [hv]; exact hl
      rw [link_onLabels (hC.inj _ _ _ hc) hl', hv]
      exact ih _ hlt _ _ _ hS.sdiff rfl (h2 v hv hvK.1)

omit [DecidableEq β] in
/-- The two uses: bases that are vertex decomposable, and bases that are pure and shellable. -/
theorem join_vd [Finite α] {lab : α → β} {Cls : ℕ → Set (Finset α) → Set β → Prop} (hC : LinkClosed VD lab Cls)
    {n : ℕ} {K : Set (Finset α)} {S : Set β} (hS : S.Finite) (h : Cls n K S) : VD n (onLabels K lab S) :=
  join_rule stepClosed_vd hC _ n K S hS rfl h

omit [DecidableEq β] in
theorem join_ps [Finite α] {lab : α → β} {Cls : ℕ → Set (Finset α) → Set β → Prop} (hC : LinkClosed PS lab Cls)
    {n : ℕ} {K : Set (Finset α)} {S : Set β} (hS : S.Finite) (h : Cls n K S) :
    PureN n (onLabels K lab S) ∧ Shellable n (onLabels K lab S) :=
  join_rule stepClosed_ps hC _ n K S hS rfl h

end SlantJoin
