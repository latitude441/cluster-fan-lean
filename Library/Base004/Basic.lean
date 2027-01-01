/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base001.Basic
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.Sum.Order
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F4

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

/-! ## Deletion, doubly Cohen–Macaulay complexes, relabelling -/

section Defs

variable {V : Type*} [LinearOrder V]

/-- The deletion `Δ - v = {s ∈ Δ : v ∉ s}`: the faces of `Δ` not containing `v`. -/
def deletion (Δ : Finset (Finset V)) (v : V) : Finset (Finset V) :=
  Δ.filter (fun s => v ∉ s)

/-- Doubly Cohen–Macaulay over `ℤ` (Baclawski's 2-CM): `Δ` is Cohen–Macaulay over `ℤ`, and for every
vertex `v` of `Δ` the deletion `Δ - v` is Cohen–Macaulay over `ℤ` of the same dimension as `Δ`. -/
def IsDoublyCM (Δ : Finset (Finset V)) : Prop :=
  IsCM Δ ∧ ∀ v : V, {v} ∈ Δ → IsCM (deletion Δ v) ∧ dim (deletion Δ v) = dim Δ

/-- The relabelled complex `e(Δ) = {e(s) : s ∈ Δ}` for a bijection `e : V ≃ V'` (no compatibility with
the orders of `V` and `V'` is assumed; the orientation signs of `e(Δ)` come from the order of `V'`). -/
def relabel {V' : Type*} [LinearOrder V'] (e : V ≃ V') (Δ : Finset (Finset V)) :
    Finset (Finset V') :=
  Δ.image (Finset.map e.toEmbedding)

end Defs

end F4
