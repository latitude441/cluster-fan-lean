/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base011.Defs
public import Library.Base011.Glue
public import Library.Base002.JoinLinks

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F11.SIJoin

open F1 F11

attribute [local instance high] Finset.decidableDforallFinset

variable {V W V' W' : Type} [LinearOrder V] [LinearOrder W] [LinearOrder V'] [LinearOrder W']

/-- (suggested): the sum of two embeddings, on the lexicographic sums. -/
def sumLexEmb (f : V ↪ V') (g : W ↪ W') : V ⊕ₗ W ↪ V' ⊕ₗ W' where
  toFun x := toLex (Sum.map f g (ofLex x))
  inj' := by
    intro x y h
    exact ofLex.injective ((f.sumMap g).injective (toLex.injective h))

section Faces

variable {A B C : Type} [LinearOrder A] [LinearOrder B] [LinearOrder C]

omit [LinearOrder A] [LinearOrder B] in
/-- Auxiliary statement. -/
theorem inl_mem (s : Finset A) (t : Finset B) (a : A) :
    toLex (Sum.inl a : A ⊕ B) ∈ joinFace s t ↔ a ∈ s :=
  F2.JoinLinks.inl_mem_joinFace s t a

omit [LinearOrder A] [LinearOrder B] in
/-- Auxiliary statement. -/
theorem inr_mem (s : Finset A) (t : Finset B) (b : B) :
    toLex (Sum.inr b : A ⊕ B) ∈ joinFace s t ↔ b ∈ t :=
  F2.JoinLinks.inr_mem_joinFace s t b

/-- the left summand embedding into a lexicographic sum. -/
def inlLex (A B : Type) : A ↪ A ⊕ₗ B :=
  ⟨fun a => toLex (Sum.inl a), fun _ _ h => Sum.inl_injective (toLex.injective h)⟩

/-- the right summand embedding into a lexicographic sum. -/
def inrLex (A B : Type) : B ↪ A ⊕ₗ B :=
  ⟨fun b => toLex (Sum.inr b), fun _ _ h => Sum.inr_injective (toLex.injective h)⟩

/-- the swap of a lexicographic sum. -/
def swapLex (A B : Type) : A ⊕ₗ B ≃ B ⊕ₗ A :=
  (ofLex.trans (Equiv.sumComm A B)).trans toLex

/-- the reassociation of a lexicographic sum. -/
def assocLex (A B C : Type) : (A ⊕ₗ B) ⊕ₗ C ≃ A ⊕ₗ (B ⊕ₗ C) :=
  ofLex.trans ((Equiv.sumCongr ofLex (Equiv.refl C)).trans
    ((Equiv.sumAssoc A B C).trans ((Equiv.sumCongr (Equiv.refl A) toLex).trans toLex)))

omit [LinearOrder A] [LinearOrder B] in
/-- Internal. -/
theorem joinFace_empty_right (s : Finset A) :
    joinFace s (∅ : Finset B) = s.map (inlLex A B) := by
  ext x
  refine F2.JoinLinks.lex_cases
    (P := fun x => x ∈ joinFace s (∅ : Finset B) ↔ x ∈ s.map (inlLex A B)) ?_ ?_ x
  · intro a
    rw [inl_mem, Finset.mem_map]
    constructor
    · intro h
      exact ⟨a, h, rfl⟩
    · rintro ⟨a0, h, he⟩
      have : a0 = a := Sum.inl_injective (toLex.injective he)
      subst this
      exact h
  · intro b
    rw [inr_mem, Finset.mem_map]
    constructor
    · intro h
      exact absurd h (Finset.notMem_empty b)
    · rintro ⟨a0, _, he⟩
      exact absurd (toLex.injective he) Sum.inl_ne_inr

omit [LinearOrder A] [LinearOrder B] in
/-- Internal. -/
theorem joinFace_empty_left (t : Finset B) :
    joinFace (∅ : Finset A) t = t.map (inrLex A B) := by
  ext x
  refine F2.JoinLinks.lex_cases
    (P := fun x => x ∈ joinFace (∅ : Finset A) t ↔ x ∈ t.map (inrLex A B)) ?_ ?_ x
  · intro a
    rw [inl_mem, Finset.mem_map]
    constructor
    · intro h
      exact absurd h (Finset.notMem_empty a)
    · rintro ⟨b0, _, he⟩
      exact absurd (toLex.injective he) Sum.inr_ne_inl
  · intro b
    rw [inr_mem, Finset.mem_map]
    constructor
    · intro h
      exact ⟨b, h, rfl⟩
    · rintro ⟨b0, h, he⟩
      have : b0 = b := Sum.inr_injective (toLex.injective he)
      subst this
      exact h

omit [LinearOrder A] [LinearOrder B] in
/-- Internal. -/
theorem joinFace_swap (s : Finset A) (t : Finset B) :
    (joinFace s t).map (swapLex A B).toEmbedding = joinFace t s := by
  ext x
  rw [Finset.mem_map_equiv]
  refine F2.JoinLinks.lex_cases
    (P := fun x => (swapLex A B).symm x ∈ joinFace s t ↔ x ∈ joinFace t s) ?_ ?_ x
  · intro b
    show toLex (Sum.inr b : A ⊕ B) ∈ joinFace s t ↔ _
    rw [inr_mem, inl_mem]
  · intro a
    show toLex (Sum.inl a : A ⊕ B) ∈ joinFace s t ↔ _
    rw [inl_mem, inr_mem]

omit [LinearOrder A] [LinearOrder B] [LinearOrder C] in
/-- Internal. -/
theorem joinFace_assoc (s : Finset A) (t : Finset B) (r : Finset C) :
    (joinFace (joinFace s t) r).map (assocLex A B C).toEmbedding = joinFace s (joinFace t r) := by
  ext x
  rw [Finset.mem_map_equiv]
  refine F2.JoinLinks.lex_cases
    (P := fun x => (assocLex A B C).symm x ∈ joinFace (joinFace s t) r ↔ x ∈ joinFace s (joinFace t r))
    ?_ ?_ x
  · intro a
    show toLex (Sum.inl (toLex (Sum.inl a : A ⊕ B)) : (A ⊕ₗ B) ⊕ C) ∈ joinFace (joinFace s t) r ↔ _
    rw [inl_mem, inl_mem, inl_mem]
  · intro y
    refine F2.JoinLinks.lex_cases
      (P := fun y => (assocLex A B C).symm (toLex (Sum.inr y)) ∈ joinFace (joinFace s t) r ↔
        toLex (Sum.inr y) ∈ joinFace s (joinFace t r)) ?_ ?_ y
    · intro b
      show toLex (Sum.inl (toLex (Sum.inr b : A ⊕ B)) : (A ⊕ₗ B) ⊕ C) ∈ joinFace (joinFace s t) r ↔ _
      rw [inl_mem, inr_mem, inr_mem, inl_mem]
    · intro c
      show toLex (Sum.inr c : (A ⊕ₗ B) ⊕ C) ∈ joinFace (joinFace s t) r ↔ _
      rw [inr_mem, inr_mem, inr_mem]

omit [LinearOrder V] [LinearOrder W] [LinearOrder V'] [LinearOrder W'] in
/-- Internal. -/
theorem joinFace_map (f : V ↪ V') (g : W ↪ W') (s : Finset V) (t : Finset W) :
    joinFace (s.map f) (t.map g) = (joinFace s t).map (sumLexEmb f g) := by
  ext x
  rw [Finset.mem_map]
  constructor
  · refine F2.JoinLinks.lex_cases (P := fun x => x ∈ joinFace (s.map f) (t.map g) →
      ∃ y ∈ joinFace s t, sumLexEmb f g y = x) ?_ ?_ x
    · intro a h
      rw [inl_mem, Finset.mem_map] at h
      obtain ⟨a0, ha0, rfl⟩ := h
      exact ⟨toLex (Sum.inl a0), (inl_mem _ _ _).2 ha0, rfl⟩
    · intro b h
      rw [inr_mem, Finset.mem_map] at h
      obtain ⟨b0, hb0, rfl⟩ := h
      exact ⟨toLex (Sum.inr b0), (inr_mem _ _ _).2 hb0, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    revert hy
    refine F2.JoinLinks.lex_cases (P := fun y => y ∈ joinFace s t →
      sumLexEmb f g y ∈ joinFace (s.map f) (t.map g)) ?_ ?_ y
    · intro a ha
      rw [inl_mem] at ha
      show toLex (Sum.inl (f a) : V' ⊕ W') ∈ _
      rw [inl_mem]
      exact Finset.mem_map_of_mem f ha
    · intro b hb
      rw [inr_mem] at hb
      show toLex (Sum.inr (g b) : V' ⊕ W') ∈ _
      rw [inr_mem]
      exact Finset.mem_map_of_mem g hb

end Faces

/-- (suggested): the join of images is the image of the join. -/
theorem join_image (f : V ↪ V') (g : W ↪ W') (X : Finset (Finset V)) (Y : Finset (Finset W)) :
    join (X.image (Finset.map f)) (Y.image (Finset.map g)) = (join X Y).image (Finset.map (sumLexEmb f g)) := by
  ext u
  unfold join
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨s', t', ⟨⟨s, hs, rfl⟩, ⟨t, ht, rfl⟩⟩, rfl⟩
    exact ⟨_, ⟨s, t, ⟨hs, ht⟩, rfl⟩, (joinFace_map f g s t).symm⟩
  · rintro ⟨_, ⟨s, t, ⟨hs, ht⟩, rfl⟩, rfl⟩
    exact ⟨_, _, ⟨⟨s, hs, rfl⟩, ⟨t, ht, rfl⟩⟩, joinFace_map f g s t⟩

/-- membership form of `join_image` (no `Finset.image` on the join's vertex type). -/
theorem mem_join_map (f : V ↪ V') (g : W ↪ W') (X : Finset (Finset V)) (Y : Finset (Finset W))
    (X' : Finset (Finset V')) (Y' : Finset (Finset W')) (hX : ∀ u, u ∈ X' ↔ ∃ s ∈ X, s.map f = u)
    (hY : ∀ u, u ∈ Y' ↔ ∃ t ∈ Y, t.map g = u) (u : Finset (V' ⊕ₗ W')) :
    u ∈ join X' Y' ↔ ∃ w ∈ join X Y, w.map (sumLexEmb f g) = u := by
  unfold join
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists, hX, hY]
  constructor
  · rintro ⟨s', t', ⟨⟨s, hs, rfl⟩, ⟨t, ht, rfl⟩⟩, rfl⟩
    exact ⟨_, ⟨s, t, ⟨hs, ht⟩, rfl⟩, (joinFace_map f g s t).symm⟩
  · rintro ⟨_, ⟨s, t, ⟨hs, ht⟩, rfl⟩, rfl⟩
    exact ⟨_, _, ⟨⟨s, hs, rfl⟩, ⟨t, ht, rfl⟩⟩, joinFace_map f g s t⟩

section Laws

variable {A B C : Type} [LinearOrder A] [LinearOrder B] [LinearOrder C]

/-- `hsi.image` in membership form (the `Finset.image` stays inside a generic vertex type, so its
decidability instance is the one of `SIFacts.image`). -/
theorem simpIso_of_emb (hsi : SIFacts) (f : A ↪ B) (K : Finset (Finset A)) (L : Finset (Finset B))
    (hK : IsComplex K) (h : ∀ u, u ∈ L ↔ ∃ w ∈ K, w.map f = u) : SimpIso K L := by
  have hL : L = K.image (Finset.map f) := by
    ext u
    rw [h, Finset.mem_image]
  rw [hL]
  exact hsi.image A B f K hK

/-- Internal. -/
theorem mem_join_empty_right (X : Finset (Finset A)) (u : Finset (A ⊕ₗ B)) :
    u ∈ join X ({∅} : Finset (Finset B)) ↔ ∃ w ∈ X, w.map (inlLex A B) = u := by
  unfold join
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_singleton, Prod.exists]
  constructor
  · rintro ⟨s, t, ⟨hs, rfl⟩, rfl⟩
    exact ⟨s, hs, (joinFace_empty_right s).symm⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, ∅, ⟨hs, rfl⟩, joinFace_empty_right s⟩

/-- Internal. -/
theorem mem_join_empty_left (X : Finset (Finset B)) (u : Finset (A ⊕ₗ B)) :
    u ∈ join ({∅} : Finset (Finset A)) X ↔ ∃ w ∈ X, w.map (inrLex A B) = u := by
  unfold join
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_singleton, Prod.exists]
  constructor
  · rintro ⟨s, t, ⟨rfl, ht⟩, rfl⟩
    exact ⟨t, ht, (joinFace_empty_left t).symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨∅, t, ⟨rfl, ht⟩, joinFace_empty_left t⟩

/-- Internal. -/
theorem mem_join_comm (X : Finset (Finset A)) (Y : Finset (Finset B)) (u : Finset (B ⊕ₗ A)) :
    u ∈ join Y X ↔ ∃ w ∈ join X Y, w.map (swapLex A B).toEmbedding = u := by
  unfold join
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨t, s, ⟨ht, hs⟩, rfl⟩
    exact ⟨_, ⟨s, t, ⟨hs, ht⟩, rfl⟩, joinFace_swap s t⟩
  · rintro ⟨_, ⟨s, t, ⟨hs, ht⟩, rfl⟩, rfl⟩
    exact ⟨t, s, ⟨ht, hs⟩, (joinFace_swap s t).symm⟩

/-- Internal. -/
theorem mem_join_assoc (X : Finset (Finset A)) (Y : Finset (Finset B)) (Z : Finset (Finset C))
    (u : Finset (A ⊕ₗ (B ⊕ₗ C))) :
    u ∈ join X (join Y Z) ↔ ∃ w ∈ join (join X Y) Z, w.map (assocLex A B C).toEmbedding = u := by
  unfold join
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨s, _, ⟨hs, ⟨t, r, ⟨ht, hr⟩, rfl⟩⟩, rfl⟩
    exact ⟨_, ⟨_, r, ⟨⟨s, t, ⟨hs, ht⟩, rfl⟩, hr⟩, rfl⟩, joinFace_assoc s t r⟩
  · rintro ⟨_, ⟨_, r, ⟨⟨s, t, ⟨hs, ht⟩, rfl⟩, hr⟩, rfl⟩, rfl⟩
    exact ⟨s, _, ⟨hs, ⟨t, r, ⟨ht, hr⟩, rfl⟩⟩, (joinFace_assoc s t r).symm⟩

end Laws

section Restrict

variable {A B : Type} [LinearOrder A] [LinearOrder B]

/-- a complex `X` with `X ≅ X'` and `X'` are images of one complex on the vertex subtype `verts X`. -/
theorem exists_common_preimage (hsi : SIFacts) (X : Finset (Finset A)) (X' : Finset (Finset B))
    (hX : IsComplex X) (h : SimpIso X X') :
    ∃ (K : Finset (Finset (verts X))) (a : verts X ↪ A) (a' : verts X ↪ B),
      IsComplex K ∧ (∀ u, u ∈ X ↔ ∃ k ∈ K, k.map a = u) ∧ (∀ u, u ∈ X' ↔ ∃ k ∈ K, k.map a' = u) := by
  obtain ⟨e, he⟩ := h
  have hon := hsi.faces_onto _ _ X X' e he
  obtain ⟨h1, -, -⟩ := he
  refine ⟨X.image (fun s => s.subtype (· ∈ verts X)), Function.Embedding.subtype _,
    e.toEmbedding.trans (Function.Embedding.subtype _), ⟨?_, ?_⟩, ?_, ?_⟩
  · exact Finset.mem_image.2 ⟨∅, hX.1, by ext x; simp⟩
  · intro k hk t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hk
    have hsub : t.map (Function.Embedding.subtype (· ∈ verts X)) ⊆ s := by
      have h2 : t.map (Function.Embedding.subtype (· ∈ verts X)) ⊆
          (s.subtype (· ∈ verts X)).map (Function.Embedding.subtype (· ∈ verts X)) :=
        Finset.map_subset_map.2 ht
      rwa [Finset.subtype_map_of_mem (h1 s hs)] at h2
    refine Finset.mem_image.2 ⟨_, hX.2 s hs _ hsub, ?_⟩
    ext x
    simp
  · intro u
    constructor
    · intro hu
      exact ⟨u.subtype (· ∈ verts X), Finset.mem_image_of_mem _ hu, Finset.subtype_map_of_mem (h1 u hu)⟩
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hk
      rw [Finset.subtype_map_of_mem (h1 s hs)]
      exact hs
  · intro u
    constructor
    · intro hu
      obtain ⟨s, hs, rfl⟩ := hon.2 u hu
      refine ⟨s.subtype (· ∈ verts X), Finset.mem_image_of_mem _ hs, ?_⟩
      rw [← Finset.map_map]
      rfl
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hk
      rw [← Finset.map_map]
      exact (hon.1 s hs).1

end Restrict

/-- the field `join_congr`. -/
theorem join_congr_of (hsi : SIFacts) (X : Finset (Finset V)) (Y : Finset (Finset W))
    (X' : Finset (Finset V')) (Y' : Finset (Finset W')) (hX : IsComplex X) (hY : IsComplex Y)
    (hXX' : SimpIso X X') (hYY' : SimpIso Y Y') : SimpIso (join X Y) (join X' Y') := by
  obtain ⟨K, a, a', hK, hXa, hXa'⟩ := exists_common_preimage hsi X X' hX hXX'
  obtain ⟨L, b, b', hL, hYb, hYb'⟩ := exists_common_preimage hsi Y Y' hY hYY'
  have hKL : IsComplex (join K L) := F2.JoinLinks.isComplex_join' K L hK hL
  have i1 : SimpIso (join K L) (join X Y) :=
    simpIso_of_emb hsi (sumLexEmb a b) _ _ hKL (mem_join_map a b K L X Y hXa hYb)
  have i2 : SimpIso (join K L) (join X' Y') :=
    simpIso_of_emb hsi (sumLexEmb a' b') _ _ hKL (mem_join_map a' b' K L X' Y' hXa' hYb')
  exact hsi.trans _ _ _ _ _ _ (hsi.symm _ _ _ _ i1) i2

theorem siJoinFacts (hsi : SIFacts) : SIJoinFacts := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro V W V' W' _ _ _ _ X Y X' Y' hX hY hXX' hYY'
    exact join_congr_of hsi X Y X' Y' hX hY hXX' hYY'
  · intro V W U _ _ _ X Y Z hX hY hZ
    exact simpIso_of_emb hsi (assocLex V W U).toEmbedding _ _
      (F2.JoinLinks.isComplex_join' _ _ (F2.JoinLinks.isComplex_join' X Y hX hY) hZ)
      (mem_join_assoc X Y Z)
  · intro V W _ _ X Y hX hY
    exact simpIso_of_emb hsi (swapLex V W).toEmbedding _ _ (F2.JoinLinks.isComplex_join' X Y hX hY)
      (mem_join_comm X Y)
  · intro V W _ _ X hX
    exact hsi.symm _ _ _ _ (simpIso_of_emb hsi (inlLex V W) _ _ hX (mem_join_empty_right X))
  · intro V W _ _ X hX
    exact hsi.symm _ _ _ _ (simpIso_of_emb hsi (inrLex W V) _ _ hX (mem_join_empty_left X))

end F11.SIJoin
