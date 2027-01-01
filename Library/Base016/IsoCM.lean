/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Glue
public import Library.Base001.Sphere
public import Library.Base004.RelPreds
public import Library.Base004.RelChain
public import Library.Base005.CC

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F16

namespace IsoCM

attribute [local instance high] Finset.decidableDforallFinset

open F1

attribute [local instance] CPFVtx.linearOrder

attribute [local instance] AtomOf.linearOrder

/-! ## Internal lemmas -/

section Internal

/-- relabelling by the identity equivalence gives back the same set of faces (for any order on the
target; the decidable equality used by the image does not change its value). -/
theorem relabel_refl_eq {V : Type} (o : LinearOrder V) (Δ : Finset (Finset V)) :
    @F4.relabel V V o (Equiv.refl V) Δ = Δ := by
  ext s
  unfold F4.relabel
  rw [Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have h : Finset.map (Equiv.refl V).toEmbedding t = t := by
      ext x
      simp
    rwa [h]
  · intro hs
    refine ⟨s, hs, ?_⟩
    ext x
    simp

/-- in a set of faces of dimension `≤ 0` every face has at most one vertex. -/
theorem card_le_one_of_dim_le_zero {V : Type} (X : Finset (Finset V)) (hd : dim X ≤ 0)
    {s : Finset V} (hs : s ∈ X) : s.card ≤ 1 := by
  have h1 : s.card ≤ X.sup Finset.card := Finset.le_sup (f := Finset.card) hs
  have h2 : ((X.sup Finset.card : ℕ) : ℤ) - 1 ≤ 0 := hd
  omega

/-- in a set of faces of dimension `≤ 0`, a nonempty face is a facet. -/
theorem mem_facets_of_dim_le_zero {V : Type} [LinearOrder V] (X : Finset (Finset V)) (hd : dim X ≤ 0)
    {s : Finset V} (hs : s ∈ X) (hne : s.Nonempty) : s ∈ facets X := by
  unfold facets
  rw [Finset.mem_filter]
  refine ⟨hs, fun t ht hst => ?_⟩
  have h1 := card_le_one_of_dim_le_zero X hd ht
  have h2 : 0 < s.card := Finset.card_pos.2 hne
  exact Finset.eq_of_subset_of_card_le hst (by omega)

/-- a complex of dimension `0` has a vertex. -/
theorem exists_vertex_of_dim_eq_zero {V : Type} (X : Finset (Finset V)) (hX : IsComplex X)
    (hd : dim X = 0) : ∃ v : V, ({v} : Finset V) ∈ X := by
  have hne : X.Nonempty := ⟨∅, hX.1⟩
  obtain ⟨s, hs, hsup⟩ := Finset.exists_mem_eq_sup X hne Finset.card
  have h2 : ((X.sup Finset.card : ℕ) : ℤ) - 1 = 0 := hd
  have h3 : s.card = 1 := by omega
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h3
  exact ⟨v, hs⟩

/-- a complex with a vertex has `H~_{-1} = 0`, because the empty
face is the boundary of the vertex. -/
theorem homology_neg_one_subsingleton {V : Type} [LinearOrder V] (K : Finset (Finset V))
    (hK : IsComplex K) (hv : ∃ v : V, ({v} : Finset V) ∈ K) : Subsingleton (homology K (-1)) := by
  obtain ⟨v, hv⟩ := hv
  have h0 : (∅ : Finset V) ∈ faces K (-1) := by
    simp only [faces, Finset.mem_filter, Finset.card_empty]
    exact ⟨hK.1, by norm_num⟩
  have h1 : ({v} : Finset V) ∈ faces K (-1 + 1) := by
    simp only [faces, Finset.mem_filter, Finset.card_singleton]
    exact ⟨hv, by norm_num⟩
  have hsurj : ∀ c : Chains K (-1), c ∈ LinearMap.range (bd K (-1 + 1) (-1)) := by
    intro c
    refine ⟨fun s => if (s : Finset V) = {v} then c ⟨∅, h0⟩ else 0, ?_⟩
    funext t
    have ht : (t : Finset V) = ∅ := by
      have h := t.2
      simp only [faces, Finset.mem_filter] at h
      exact Finset.card_eq_zero.1 (by omega)
    have hct : c t = c ⟨∅, h0⟩ := congrArg c (Subtype.ext ht)
    rw [hct]
    simp only [bd, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single ⟨{v}, h1⟩]
    · simp [bdMatrix, ht, sign, Finset.filter_singleton]
    · intro s _ hs
      have : (s : Finset V) ≠ {v} := fun h => hs (Subtype.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨fun a b => ?_⟩
  have hz : ∀ x : homology K (-1), x = 0 := by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H z =>
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
      exact hsurj _
  rw [hz a, hz b]

/-- `{∅}` has lower vanishing (its dimension is `-1` and there are no faces below `-1`). -/
theorem lowerVanishing_singleton_empty {V : Type} [LinearOrder V] :
    LowerVanishing ({∅} : Finset (Finset V)) := by
  intro i hi
  rw [Glue.dim_singleton_empty] at hi
  have := F1.Sphere.isEmpty_faces_of_lt ({∅} : Finset (Finset V)) i hi
  exact F5.CC.homology_subsingleton_of_isEmpty _ i

/-- a complex of dimension `≤ 0` has lower vanishing (degrees `< -1`: no faces; degree `-1`, which
occurs only when the dimension is `0`: there is a vertex). -/
theorem lowerVanishing_of_dim_le_zero {V : Type} [LinearOrder V] (X : Finset (Finset V))
    (hX : IsComplex X) (hd : dim X ≤ 0) : LowerVanishing X := by
  intro i hi
  rcases lt_or_eq_of_le (show i ≤ -1 by omega) with h | h
  · have := F1.Sphere.isEmpty_faces_of_lt X i h
    exact F5.CC.homology_subsingleton_of_isEmpty X i
  · subst h
    exact homology_neg_one_subsingleton X hX (exists_vertex_of_dim_eq_zero X hX (by omega))

end Internal

section Exports

/-- "Homology and IsCM do not depend on
the order ... an API theorem states it for the choice made". -/
theorem isCM_iff_of_linearOrder {V : Type} (o₁ o₂ : LinearOrder V) (Δ : Finset (Finset V)) :
    @IsCM V o₁ Δ ↔ @IsCM V o₂ Δ := by
  have h := @F4.RelPreds.relabel_isCM' V V o₁ o₂ (Equiv.refl V)
    (@F4.RelChain.relHomologyProp V V o₁ o₂) Δ
  rw [relabel_refl_eq o₂ Δ] at h
  exact h.symm

/-- a complex of dimension `≤ 0` (`{∅}` or a nonempty set of points) is
Cohen-Macaulay over `ℤ`. -/
theorem isCM_of_dim_le_zero {V : Type} [LinearOrder V] (X : Finset (Finset V)) (hX : IsComplex X)
    (hd : dim X ≤ 0) : IsCM X := by
  refine Glue.isCM_of_links X hX (lowerVanishing_of_dim_le_zero X hX hd) ?_
  intro s hs hne
  rw [Glue.link_facet X hX s (mem_facets_of_dim_le_zero X hd hs hne)]
  exact lowerVanishing_singleton_empty

end Exports

end IsoCM

end F16
