/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base011.Defs
public import Library.Base011.Glue
public import Library.Base011.Iso
public import Library.Base011.SIJoin
public import Library.Base011.JLink
public import Library.Base011.Master

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F11

open F1

attribute [local instance high] Finset.decidableDforallFinset

/-! ## The theorems -/

section JL

variable {V W : Type} [LinearOrder V] [LinearOrder W]

/--
`lk_{X * Y}(∅ ⊔ t) = X * lk_Y(t)`. (The identity holds for all `X`, `Y`, `t`.) -/
theorem link_join_right (X : Finset (Finset V)) (Y : Finset (Finset W)) (t : Finset W) :
    link (join X Y) (joinFace (∅ : Finset V) t) = join X (link Y t) := by
  exact JLink.jlFacts.link_join_right V W X Y t

/--
`lk_{X * Y}(s ⊔ ∅) = lk_X(s) * Y`. -/
theorem link_join_left (X : Finset (Finset V)) (Y : Finset (Finset W)) (s : Finset V) :
    link (join X Y) (joinFace s (∅ : Finset W)) = join (link X s) Y := by
  exact JLink.jlFacts.link_join_left V W X Y s

end JL

section FL

variable {W : Type} [LinearOrder W]

/-- `lk_Y(t) = {∅}`. -/
theorem link_facet (Y : Finset (Finset W)) (hY : IsComplex Y) (t : Finset W) (ht : t ∈ facets Y) :
    link Y t = {∅} := by
  exact JLink.jlFacts.link_facet W Y hY t ht

theorem exists_nonempty_facet (Y : Finset (Finset W)) (hY : IsComplex Y) (hne : Y ≠ {∅}) :
    ∃ t ∈ facets Y, t.Nonempty := by
  exact JLink.jlFacts.exists_nonempty_facet W Y hY hne

end FL

section SI

variable {V W U : Type} [LinearOrder V] [LinearOrder W] [LinearOrder U]

/-- reflexivity.** A complex is isomorphic to itself. -/
theorem simpIso_refl (X : Finset (Finset V)) (hX : IsComplex X) : SimpIso X X := by
  exact Iso.siFacts.refl V X hX

/-- symmetry.** -/
theorem simpIso_symm (X : Finset (Finset V)) (Y : Finset (Finset W)) (h : SimpIso X Y) :
    SimpIso Y X := by
  exact Iso.siFacts.symm V W X Y h

/-- transitivity.** -/
theorem simpIso_trans (X : Finset (Finset V)) (Y : Finset (Finset W)) (Z : Finset (Finset U))
    (h₁ : SimpIso X Y) (h₂ : SimpIso Y Z) : SimpIso X Z := by
  exact Iso.siFacts.trans V W U X Y Z h₁ h₂

theorem isSimpIsoMap_faces (X : Finset (Finset V)) (Y : Finset (Finset W)) (e : verts X ≃ verts Y)
    (he : IsSimpIsoMap X Y e) :
    (∀ s ∈ X, imageFace X Y e s ∈ Y ∧ (imageFace X Y e s).card = s.card) ∧
      ∀ t ∈ Y, ∃ s ∈ X, imageFace X Y e s = t := by
  exact Iso.siFacts.faces_onto V W X Y e he

theorem simpIso_isComplex (X : Finset (Finset V)) (Y : Finset (Finset W)) (h : SimpIso X Y) :
    IsComplex X ↔ IsComplex Y := by
  exact Iso.siFacts.isComplex V W X Y h

theorem simpIso_homIso (X : Finset (Finset V)) (Y : Finset (Finset W)) (h : SimpIso X Y) :
    HomIso X Y := by
  exact Iso.siFacts.homIso V W X Y h

theorem simpIso_lowerVanishing (X : Finset (Finset V)) (Y : Finset (Finset W)) (h : SimpIso X Y) :
    LowerVanishing X ↔ LowerVanishing Y := by
  exact Iso.siFacts.lowerVanishing V W X Y h

theorem simpIso_isCM (X : Finset (Finset V)) (Y : Finset (Finset W)) (h : SimpIso X Y) :
    IsCM X ↔ IsCM Y := by
  exact Iso.siFacts.isCM V W X Y h

/-- for every
face `s` of `X`, `lk_X(s) ≅ lk_Y(e(s))`. -/
theorem isSimpIsoMap_link (X : Finset (Finset V)) (Y : Finset (Finset W)) (hX : IsComplex X)
    (e : verts X ≃ verts Y) (he : IsSimpIsoMap X Y e) (s : Finset V) (hs : s ∈ X) :
    SimpIso (link X s) (link Y (imageFace X Y e s)) := by
  exact Iso.siFacts.link_map V W X Y hX e he s hs

end SI

section SIJoin

variable {V W V' W' U : Type} [LinearOrder V] [LinearOrder W] [LinearOrder V'] [LinearOrder W']
  [LinearOrder U]

theorem simpIso_join (X : Finset (Finset V)) (Y : Finset (Finset W)) (X' : Finset (Finset V'))
    (Y' : Finset (Finset W')) (hX : IsComplex X) (hY : IsComplex Y) (h₁ : SimpIso X X')
    (h₂ : SimpIso Y Y') : SimpIso (join X Y) (join X' Y') := by
  exact (SIJoin.siJoinFacts Iso.siFacts).join_congr V W V' W' X Y X' Y' hX hY h₁ h₂

theorem simpIso_join_assoc (X : Finset (Finset V)) (Y : Finset (Finset W)) (Z : Finset (Finset U))
    (hX : IsComplex X) (hY : IsComplex Y) (hZ : IsComplex Z) :
    SimpIso (join (join X Y) Z) (join X (join Y Z)) := by
  exact (SIJoin.siJoinFacts Iso.siFacts).join_assoc V W U X Y Z hX hY hZ

theorem simpIso_join_comm (X : Finset (Finset V)) (Y : Finset (Finset W)) (hX : IsComplex X)
    (hY : IsComplex Y) : SimpIso (join X Y) (join Y X) := by
  exact (SIJoin.siJoinFacts Iso.siFacts).join_comm V W X Y hX hY

theorem simpIso_join_empty_right (X : Finset (Finset V)) (hX : IsComplex X) :
    SimpIso (join X ({∅} : Finset (Finset W))) X := by
  exact (SIJoin.siJoinFacts Iso.siFacts).join_empty_right V W X hX

theorem simpIso_join_empty_left (X : Finset (Finset V)) (hX : IsComplex X) :
    SimpIso (join ({∅} : Finset (Finset W)) X) X := by
  exact (SIJoin.siJoinFacts Iso.siFacts).join_empty_left V W X hX

end SIJoin

section M0

/--
Then every member of `P` is Cohen–Macaulay over `ℤ`. -/
theorem isCM_of_joinClosed
    (P : ∀ (V : Type) [LinearOrder V] [Fintype V], Finset (Finset V) → Prop)
    (hiso : ∀ (V V' : Type) [LinearOrder V] [Fintype V] [LinearOrder V'] [Fintype V']
      (K : Finset (Finset V)) (L : Finset (Finset V')), P V K → SimpIso K L → P V' L)
    (hC : ∀ (V : Type) [LinearOrder V] [Fintype V] (Δ : Finset (Finset V)), P V Δ → IsComplex Δ)
    (hJ0 : ∀ (V : Type) [LinearOrder V] [Fintype V] (Δ : Finset (Finset V)), P V Δ →
      ∀ s ∈ Δ, s.Nonempty → ∃ (W : Type) (_ : LinearOrder W) (_ : Fintype W)
        (Γ : Finset (Finset W)), JoinsOf P W Γ ∧ SimpIso (link Δ s) Γ)
    (hV0 : ∀ (V : Type) [LinearOrder V] [Fintype V] (Δ : Finset (Finset V)), P V Δ →
      LowerVanishing Δ) :
    ∀ (V : Type) [LinearOrder V] [Fintype V] (Δ : Finset (Finset V)), P V Δ → IsCM Δ := by
  exact JLink.isCM_of_joinClosed'' Iso.siFacts P hC hJ0 hV0

theorem isCM_of_joinClosed'
    (P : ∀ (V : Type) [LinearOrder V] [Fintype V], Finset (Finset V) → Prop)
    (hC : ∀ (V : Type) [LinearOrder V] [Fintype V] (Δ : Finset (Finset V)), P V Δ → IsComplex Δ)
    (hJ0 : ∀ (V : Type) [LinearOrder V] [Fintype V] (Δ : Finset (Finset V)), P V Δ →
      ∀ s ∈ Δ, s.Nonempty → ∃ (W : Type) (_ : LinearOrder W) (_ : Fintype W)
        (Γ : Finset (Finset W)), JoinsOf P W Γ ∧ SimpIso (link Δ s) Γ)
    (hV0 : ∀ (V : Type) [LinearOrder V] [Fintype V] (Δ : Finset (Finset V)), P V Δ →
      LowerVanishing Δ) :
    ∀ (V : Type) [LinearOrder V] [Fintype V] (Δ : Finset (Finset V)), P V Δ → IsCM Δ := by
  exact JLink.isCM_of_joinClosed'' Iso.siFacts P hC hJ0 hV0

end M0

section M

variable {I : Type*} (V : I → Type) [∀ i, LinearOrder (V i)] [∀ i, Fintype (V i)]
  (X : ∀ i, Finset (Finset (V i))) (r : I → ℕ)

/-- the rank-inductive class criterion with join reduction.** Let
`(X i)_{i ∈ I}` be a family of complexes with a rank `r : I → ℕ` on the index, satisfying (J<) (`JLess`)
and (V<) (`VLess`). Then every `X i` is Cohen–Macaulay over `ℤ`. -/
theorem isCM_of_rankInduction (hX : ∀ i, IsComplex (X i)) (hJ : JLess V X r) (hV : VLess V X r) :
    ∀ i, IsCM (X i) := by
  exact Master.isCM_of_rankInduction' V X r Iso.siFacts (SIJoin.siJoinFacts Iso.siFacts) JLink.jlFacts hX hJ hV

theorem vLess_of_isCM (hCM : ∀ i, IsCM (X i)) : VLess V X r := by
  exact Master.vLess_of_isCM' V X r hCM

theorem isCM_iff_vLess (hX : ∀ i, IsComplex (X i)) (hJ : JLess V X r) :
    (∀ i, IsCM (X i)) ↔ VLess V X r := by
  exact ⟨vLess_of_isCM V X r, isCM_of_rankInduction V X r hX hJ⟩

/-- join reduction.** Under (J<) and the induction hypothesis at
`n` (every `X j` with `r j < n` is Cohen–Macaulay over `ℤ`), every `X i` with `r i = n` that is
isomorphic to a join `Y * Z` of complexes `Y ≠ {∅}`, `Z ≠ {∅}` is Cohen–Macaulay over `ℤ` -- with no
vanishing hypothesis on `X i`. -/
theorem isCM_of_joinReducible (hX : ∀ i, IsComplex (X i)) (hJ : JLess V X r) (n : ℕ)
    (hIH : ∀ j, r j < n → IsCM (X j)) (i : I) (hi : r i = n)
    (W W' : Type) [LinearOrder W] [Fintype W] [LinearOrder W'] [Fintype W']
    (Y : Finset (Finset W)) (Z : Finset (Finset W')) (hY : IsComplex Y) (hZ : IsComplex Z)
    (hY0 : Y ≠ {∅}) (hZ0 : Z ≠ {∅}) (hiso : SimpIso (X i) (join Y Z)) :
    IsCM (X i) := by
  exact Master.isCM_of_joinReducible' V X r Iso.siFacts (SIJoin.siJoinFacts Iso.siFacts) JLink.jlFacts hX hJ n hIH i hi
    W W' Y Z hY hZ hY0 hZ0 hiso

end M

end F11
