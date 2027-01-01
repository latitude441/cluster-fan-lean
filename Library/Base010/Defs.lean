/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base010.Basic
public import Mathlib.Order.Hom.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F10

open F1

attribute [local instance high] Finset.decidableDforallFinset

section Defs

variable {V : Type*} [LinearOrder V]

/-- The boundary of the simplex `σ`: the proper subsets of `σ` (`∂{v} = {∅}`, `∂∅ = ∅`, the void `Finset`). For
`σ` nonempty it is a complex of dimension `|σ| - 2`. -/
def bdSimplex (σ : Finset V) : Finset (Finset V) :=
  σ.powerset.filter (fun α => α ≠ σ)

/-- The image of `K` (on `W`) under the order embedding `f : W ↪o V`: `{f(s) : s ∈ K}`. -/
def push {W : Type*} [LinearOrder W] (f : W ↪o V) (K : Finset (Finset W)) : Finset (Finset V) :=
  K.image (Finset.map f.toEmbedding)

end Defs

section Interfaces

def StellarMemProp : Prop :=
  ∀ (W : Type) [LinearOrder W] (Δ : Finset (Finset W)) (τ : Finset W) (n : W) (ρ : Finset W),
    ρ ∈ stellar Δ τ n ↔
      (ρ ∈ Δ ∧ ¬ τ ⊆ ρ) ∨ ∃ α, α ⊂ τ ∧ ∃ β ∈ link Δ τ, ρ = insert n (α ∪ β)

def StellarComplexProp : Prop :=
  ∀ (W : Type) [LinearOrder W] (Δ : Finset (Finset W)) (τ : Finset W) (n : W), IsComplex Δ →
    τ ∈ Δ → τ.Nonempty → (∀ s ∈ Δ, n ∉ s) → IsComplex (stellar Δ τ n)

def StellarInducedProp : Prop :=
  ∀ (W : Type) [LinearOrder W] (Δ : Finset (Finset W)) (τ : Finset W) (n : W), IsComplex Δ →
    τ ∈ Δ → τ.Nonempty → (∀ s ∈ Δ, n ∉ s) → ∀ (U : Finset W), n ∉ U →
      induced (stellar Δ τ n) U = (induced Δ U).filter (fun ρ => ¬ τ ⊆ ρ)

def StellarSphereProp : Prop :=
  ∀ (W : Type) [LinearOrder W] (Δ : Finset (Finset W)) (d : ℤ), IsHomologySphere Δ d →
    ∀ (τ : Finset W), τ ∈ Δ → τ.Nonempty → ∀ (n : W), (∀ s ∈ Δ, n ∉ s) →
      IsHomologySphere (stellar Δ τ n) d

/-- `push` along an order embedding preserves everything the proofs use, and every complex on `V`
with its vertices in a finite set `S` is the push of a complex on the finite type `{x // x ∈ S}`. -/
structure PushFacts : Prop where
  push_isComplex : ∀ (W V : Type) [LinearOrder W] [LinearOrder V] (f : W ↪o V) (K : Finset (Finset W)),
    IsComplex (push f K) ↔ IsComplex K
  push_link : ∀ (W V : Type) [LinearOrder W] [LinearOrder V] (f : W ↪o V) (K : Finset (Finset W))
    (s : Finset W), link (push f K) (s.map f.toEmbedding) = push f (link K s)
  push_homology : ∀ (W V : Type) [LinearOrder W] [LinearOrder V] (f : W ↪o V) (K : Finset (Finset W))
    (i : ℤ), Nonempty (homology (push f K) i ≃ₗ[ℤ] homology K i)
  push_isHomologySphere : ∀ (W V : Type) [LinearOrder W] [LinearOrder V] (f : W ↪o V)
    (K : Finset (Finset W)) (d : ℤ), IsHomologySphere (push f K) d ↔ IsHomologySphere K d
  push_isCM : ∀ (W V : Type) [LinearOrder W] [LinearOrder V] (f : W ↪o V) (K : Finset (Finset W)),
    IsCM (push f K) ↔ IsCM K
  push_stellar : ∀ (W V : Type) [LinearOrder W] [LinearOrder V] (f : W ↪o V) (K : Finset (Finset W))
    (τ : Finset W) (m : W), stellar (push f K) (τ.map f.toEmbedding) (f m) = push f (stellar K τ m)
  exists_pull : ∀ (V : Type) [LinearOrder V] (Δ : Finset (Finset V)) (S : Finset V), (∀ s ∈ Δ, s ⊆ S) →
    ∃ K : Finset (Finset {x // x ∈ S}), push (OrderEmbedding.subtype (fun x => x ∈ S)) K = Δ

/-- the boundary of a nonempty simplex `σ` is a `ℤ`-homology `(|σ| - 2)`-sphere (on a finite
vertex type). -/
def BdSimplexSphereProp : Prop :=
  ∀ (W : Type) [LinearOrder W] [Fintype W] (σ : Finset W), σ.Nonempty →
    IsHomologySphere (bdSimplex σ) ((σ.card : ℤ) - 2)

/-- a stellar subdivision of a complex at a nonempty face with a
fresh vertex has the reduced homology of the complex, in every degree (on a finite vertex type). -/
def StellarHomologyProp : Prop :=
  ∀ (W : Type) [LinearOrder W] [Fintype W] (Δ : Finset (Finset W)) (τ : Finset W) (n : W),
    IsComplex Δ → τ ∈ Δ → τ.Nonempty → (∀ s ∈ Δ, n ∉ s) →
      ∀ i : ℤ, Nonempty (homology (stellar Δ τ n) i ≃ₗ[ℤ] homology Δ i)

/-- in a stellar subdivision of a `ℤ`-homology `d`-sphere, the link
of every face `s ∋ n` (`s = n ∪ α ∪ β`, `lk = ∂(τ \ α) * lk_Δ(τ ∪ β)`) is a `ℤ`-homology `(d - |s|)`-sphere (on a
finite vertex type). -/
def LinkNewProp : Prop :=
  ∀ (W : Type) [LinearOrder W] [Fintype W] (Δ : Finset (Finset W)) (d : ℤ), IsHomologySphere Δ d →
    ∀ (τ : Finset W), τ ∈ Δ → τ.Nonempty → ∀ (n : W), (∀ s ∈ Δ, n ∉ s) →
      ∀ s ∈ stellar Δ τ n, n ∈ s → IsHomologySphere (link (stellar Δ τ n) s) (d - s.card)

/-- such a face `s` is a face of `Δ` not containing `τ`; if
`s ∪ τ ∉ Δ` its link is unchanged; if `s ∪ τ ∈ Δ` its link is the stellar subdivision of `lk_Δ(s)` at the
nonempty face `τ \ s` of `lk_Δ(s)`, with `n` fresh for `lk_Δ(s)`. -/
def LinkOldProp : Prop :=
  ∀ (W : Type) [LinearOrder W] (Δ : Finset (Finset W)) (τ : Finset W) (n : W), IsComplex Δ →
    τ ∈ Δ → τ.Nonempty → (∀ s ∈ Δ, n ∉ s) → ∀ s ∈ stellar Δ τ n, n ∉ s →
      s ∈ Δ ∧ ¬ τ ⊆ s ∧ (s ∪ τ ∉ Δ → link (stellar Δ τ n) s = link Δ s) ∧
        (s ∪ τ ∈ Δ → link (stellar Δ τ n) s = stellar (link Δ s) (τ \ s) n ∧ τ \ s ∈ link Δ s ∧
          (τ \ s).Nonempty ∧ ∀ t ∈ link Δ s, n ∉ t)

end Interfaces

end F10
