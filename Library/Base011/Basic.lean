/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base001.Basic
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.Sum.Order
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Powerset

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F11

open F1

attribute [local instance high] Finset.decidableDforallFinset

/-! ## Joins on a linearly ordered disjoint sum -/

section Join

variable {V V' : Type*} [LinearOrder V] [LinearOrder V']

/-- The face `s ⊔ t` of a join: the disjoint union of `s ⊆ V` and `t ⊆ V'`, as a finite subset of
the lexicographically ordered sum `V ⊕ₗ V'`. -/
def joinFace (s : Finset V) (t : Finset V') : Finset (V ⊕ₗ V') :=
  (s.disjSum t).map toLex.toEmbedding

/-- The join `K * L = {s ⊔ t : s ∈ K, t ∈ L}` (the empty face allowed in each factor, so `K` and `L`
are subcomplexes of `K * L`). -/
def join (K : Finset (Finset V)) (L : Finset (Finset V')) : Finset (Finset (V ⊕ₗ V')) :=
  (K ×ˢ L).image (fun p => joinFace p.1 p.2)

end Join

/-! ## Lower vanishing and homology isomorphism -/

section LV

variable {V : Type*} [LinearOrder V]

/-- `Δ` has lower vanishing: `H~_i(Δ; ℤ) = 0` for every `i < dim Δ`. -/
def LowerVanishing (Δ : Finset (Finset V)) : Prop :=
  ∀ i : ℤ, i < dim Δ → Subsingleton (homology Δ i)

/-- `K` (on `V`) and `L` (on `V'`) have the same dimension and isomorphic reduced homology over `ℤ`
in every degree. -/
def HomIso {V' : Type*} [LinearOrder V'] (K : Finset (Finset V)) (L : Finset (Finset V')) : Prop :=
  dim K = dim L ∧ ∀ i : ℤ, Nonempty (homology K i ≃ₗ[ℤ] homology L i)

end LV

/-! ## Vertex sets and simplicial isomorphisms -/

section Iso

variable {V : Type*} [LinearOrder V]

/-- The vertex set of `X`: the elements `v` of the vertex type with `{v}` a face of `X`. (The vertex
type may contain elements that are not vertices.) -/
def verts (X : Finset (Finset V)) : Finset V :=
  (X.biUnion id).filter (fun v => ({v} : Finset V) ∈ X)

/-- `e` is a simplicial isomorphism from `X` (on `V`) to `Y` (on `W`): -/
def IsSimpIsoMap {W : Type*} [LinearOrder W] (X : Finset (Finset V)) (Y : Finset (Finset W))
    (e : verts X ≃ verts Y) : Prop :=
  (∀ s ∈ X, s ⊆ verts X) ∧ (∀ t ∈ Y, t ⊆ verts Y) ∧
    ∀ s : Finset (verts X), s.map (Function.Embedding.subtype (· ∈ verts X)) ∈ X ↔
      (s.map e.toEmbedding).map (Function.Embedding.subtype (· ∈ verts Y)) ∈ Y

/-- `X ≅ Y`: there is a simplicial isomorphism from `X` to `Y` (the vertex types may differ). -/
def SimpIso {W : Type*} [LinearOrder W] (X : Finset (Finset V)) (Y : Finset (Finset W)) : Prop :=
  ∃ e : verts X ≃ verts Y, IsSimpIsoMap X Y e

/-- The image `e(s) ⊆ W` of a set `s ⊆ V` under a bijection `e : verts X ≃ verts Y` (the elements of
`s` that are not vertices of `X` are dropped; for a face `s` of `X` there are none). -/
def imageFace {W : Type*} [LinearOrder W] (X : Finset (Finset V)) (Y : Finset (Finset W))
    (e : verts X ≃ verts Y) (s : Finset V) : Finset W :=
  ((s.subtype (· ∈ verts X)).map e.toEmbedding).map (Function.Embedding.subtype (· ∈ verts Y))

/-- `X` is join-irreducible: `X` is a complex and there are no complexes `Y ≠ {∅}`, `Z ≠ {∅}` (on any
finite linearly ordered vertex types in `Type`; they need not belong to any class) with
`X ≅ Y * Z`. -/
def JoinIrreducible (X : Finset (Finset V)) : Prop :=
  IsComplex X ∧
    ∀ (W W' : Type) [LinearOrder W] [Fintype W] [LinearOrder W'] [Fintype W']
      (Y : Finset (Finset W)) (Z : Finset (Finset W')), IsComplex Y → IsComplex Z →
        Y ≠ {∅} → Z ≠ {∅} → ¬ SimpIso X (join Y Z)

end Iso

/-! ## Finite joins of members -/

/-- The joins of finitely many members of a class `P` of complexes (vertex types in `Type`, linearly
ordered and finite): a member of `P`; the complex `{∅}` on any vertex type (the empty join, `k = 0`);
the join `K * L` (on `V ⊕ₗ V'`) of two such joins. -/
inductive JoinsOf (P : ∀ (V : Type) [LinearOrder V] [Fintype V], Finset (Finset V) → Prop) :
    ∀ (V : Type) [LinearOrder V] [Fintype V], Finset (Finset V) → Prop
  | ofP {V : Type} [LinearOrder V] [Fintype V] (Δ : Finset (Finset V)) :
      P V Δ → JoinsOf P V Δ
  | empty {V : Type} [LinearOrder V] [Fintype V] :
      JoinsOf P V {∅}
  | joinMem {V V' : Type} [LinearOrder V] [Fintype V] [LinearOrder V'] [Fintype V']
      (K : Finset (Finset V)) (L : Finset (Finset V')) :
      JoinsOf P V K → JoinsOf P V' L → JoinsOf P (V ⊕ₗ V') (join K L)

/-- The joins of finitely many members `X j` of a family with `S j` (repetitions allowed): a member
`X j` with `S j` (on its own vertex type `V j`); the complex `{∅}` on any vertex type (the empty join,
`k = 0`); the join `K * L` (on `W ⊕ₗ W'`) of two such joins. -/
inductive FamJoin {I : Type*} (V : I → Type) [∀ i, LinearOrder (V i)] [∀ i, Fintype (V i)]
    (X : ∀ i, Finset (Finset (V i))) (S : I → Prop) :
    ∀ (W : Type) [LinearOrder W] [Fintype W], Finset (Finset W) → Prop
  | empty {W : Type} [LinearOrder W] [Fintype W] :
      FamJoin V X S W {∅}
  | mem (j : I) :
      S j → FamJoin V X S (V j) (X j)
  | joinMem {W W' : Type} [LinearOrder W] [Fintype W] [LinearOrder W'] [Fintype W']
      (K : Finset (Finset W)) (L : Finset (Finset W')) :
      FamJoin V X S W K → FamJoin V X S W' L → FamJoin V X S (W ⊕ₗ W') (join K L)

section Family

variable {I : Type*} (V : I → Type) [∀ i, LinearOrder (V i)] [∀ i, Fintype (V i)]
  (X : ∀ i, Finset (Finset (V i)))

/-- (J<): * X j_k` (`k ≥ 0`; `k = 0` is `{∅}`) of members with
`r j_l < r i` for every `l`. -/
def JLess (r : I → ℕ) : Prop :=
  ∀ i, ∀ s ∈ X i, s.Nonempty →
    ∃ (W : Type) (_ : LinearOrder W) (_ : Fintype W) (Γ : Finset (Finset W)),
      FamJoin V X (fun j => r j < r i) W Γ ∧ SimpIso (link (X i) s) Γ

def VLess (r : I → ℕ) : Prop :=
  ∀ n : ℕ, (∀ j, r j < n → IsCM (X j)) →
    ∀ i, r i = n → JoinIrreducible (X i) → LowerVanishing (X i)

end Family

end F11
