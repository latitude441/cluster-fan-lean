/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base011.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F11

open F1

attribute [local instance high] Finset.decidableDforallFinset

/-- `link_map` are the theorems `simpIso_refl` ...
`isSimpIsoMap_link` quantified over the vertex types, and `image`: a complex is isomorphic to its image under an
injective map of vertex types (no order compatibility). -/
structure SIFacts : Prop where
  refl : ∀ (V : Type) [LinearOrder V] (X : Finset (Finset V)), IsComplex X → SimpIso X X
  symm : ∀ (V W : Type) [LinearOrder V] [LinearOrder W] (X : Finset (Finset V)) (Y : Finset (Finset W)),
    SimpIso X Y → SimpIso Y X
  trans : ∀ (V W U : Type) [LinearOrder V] [LinearOrder W] [LinearOrder U] (X : Finset (Finset V))
    (Y : Finset (Finset W)) (Z : Finset (Finset U)), SimpIso X Y → SimpIso Y Z → SimpIso X Z
  faces_onto : ∀ (V W : Type) [LinearOrder V] [LinearOrder W] (X : Finset (Finset V)) (Y : Finset (Finset W))
    (e : verts X ≃ verts Y), IsSimpIsoMap X Y e →
      (∀ s ∈ X, imageFace X Y e s ∈ Y ∧ (imageFace X Y e s).card = s.card) ∧
        ∀ t ∈ Y, ∃ s ∈ X, imageFace X Y e s = t
  isComplex : ∀ (V W : Type) [LinearOrder V] [LinearOrder W] (X : Finset (Finset V)) (Y : Finset (Finset W)),
    SimpIso X Y → (IsComplex X ↔ IsComplex Y)
  homIso : ∀ (V W : Type) [LinearOrder V] [LinearOrder W] (X : Finset (Finset V)) (Y : Finset (Finset W)),
    SimpIso X Y → HomIso X Y
  lowerVanishing : ∀ (V W : Type) [LinearOrder V] [LinearOrder W] (X : Finset (Finset V))
    (Y : Finset (Finset W)), SimpIso X Y → (LowerVanishing X ↔ LowerVanishing Y)
  isCM : ∀ (V W : Type) [LinearOrder V] [LinearOrder W] (X : Finset (Finset V)) (Y : Finset (Finset W)),
    SimpIso X Y → (IsCM X ↔ IsCM Y)
  link_map : ∀ (V W : Type) [LinearOrder V] [LinearOrder W] (X : Finset (Finset V)) (Y : Finset (Finset W)),
    IsComplex X → ∀ (e : verts X ≃ verts Y), IsSimpIsoMap X Y e → ∀ s ∈ X,
      SimpIso (link X s) (link Y (imageFace X Y e s))
  image : ∀ (V W : Type) [LinearOrder V] [LinearOrder W] (f : V ↪ W) (X : Finset (Finset V)),
    IsComplex X → SimpIso X (X.image (Finset.map f))

/-- `join_empty_left` are the theorems `simpIso_join`,
`simpIso_join_assoc`, `simpIso_join_comm`, `simpIso_join_empty_right`, `simpIso_join_empty_left`, quantified over
the vertex types. -/
structure SIJoinFacts : Prop where
  join_congr : ∀ (V W V' W' : Type) [LinearOrder V] [LinearOrder W] [LinearOrder V'] [LinearOrder W']
    (X : Finset (Finset V)) (Y : Finset (Finset W)) (X' : Finset (Finset V')) (Y' : Finset (Finset W')),
      IsComplex X → IsComplex Y → SimpIso X X' → SimpIso Y Y' → SimpIso (join X Y) (join X' Y')
  join_assoc : ∀ (V W U : Type) [LinearOrder V] [LinearOrder W] [LinearOrder U] (X : Finset (Finset V))
    (Y : Finset (Finset W)) (Z : Finset (Finset U)), IsComplex X → IsComplex Y → IsComplex Z →
      SimpIso (join (join X Y) Z) (join X (join Y Z))
  join_comm : ∀ (V W : Type) [LinearOrder V] [LinearOrder W] (X : Finset (Finset V)) (Y : Finset (Finset W)),
    IsComplex X → IsComplex Y → SimpIso (join X Y) (join Y X)
  join_empty_right : ∀ (V W : Type) [LinearOrder V] [LinearOrder W] (X : Finset (Finset V)),
    IsComplex X → SimpIso (join X ({∅} : Finset (Finset W))) X
  join_empty_left : ∀ (V W : Type) [LinearOrder V] [LinearOrder W] (X : Finset (Finset V)),
    IsComplex X → SimpIso (join ({∅} : Finset (Finset W)) X) X

structure JLFacts : Prop where
  link_join_right : ∀ (V W : Type) [LinearOrder V] [LinearOrder W] (X : Finset (Finset V))
    (Y : Finset (Finset W)) (t : Finset W),
      link (join X Y) (joinFace (∅ : Finset V) t) = join X (link Y t)
  link_join_left : ∀ (V W : Type) [LinearOrder V] [LinearOrder W] (X : Finset (Finset V))
    (Y : Finset (Finset W)) (s : Finset V),
      link (join X Y) (joinFace s (∅ : Finset W)) = join (link X s) Y
  link_facet : ∀ (W : Type) [LinearOrder W] (Y : Finset (Finset W)), IsComplex Y →
    ∀ t ∈ facets Y, link Y t = {∅}
  exists_nonempty_facet : ∀ (W : Type) [LinearOrder W] (Y : Finset (Finset W)), IsComplex Y → Y ≠ {∅} →
    ∃ t ∈ facets Y, t.Nonempty

end F11
