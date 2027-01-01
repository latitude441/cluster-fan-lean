/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base002.Basic
public import Library.Base001.Defs
public import Mathlib.GroupTheory.Coxeter.Length

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F2

open F1

attribute [local instance high] Finset.decidableDforallFinset

/-! ## 1. Joins: the two parts of a finite set of vertices of `V ⊕ₗ V'` -/

section Join

variable {V V' : Type*} [LinearOrder V] [LinearOrder V']

/-- The `V`-part of a finite set of vertices of the join (so `u = joinFace (joinL u) (joinR u)`). -/
def joinL (u : Finset (V ⊕ₗ V')) : Finset V :=
  (u.map ofLex.toEmbedding).toLeft

/-- The `V'`-part of a finite set of vertices of the join. -/
def joinR (u : Finset (V ⊕ₗ V')) : Finset V' :=
  (u.map ofLex.toEmbedding).toRight

end Join

section Contract

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- `h` is a partial contraction of the augmented chains of `K` below degree `b`: it maps the `n`-chains of `K`
into the `(n + 1)`-chains of `K` (every `n`), and `∂ h + h ∂ = id` on the `n`-chains of `K` for every `n < b`. -/
def IsPartialContraction (K : Finset (Finset V)) (b : ℤ) (h : (Finset V → ℤ) →ₗ[ℤ] (Finset V → ℤ)) :
    Prop :=
  (∀ (n : ℤ) (x : Finset V → ℤ), x ∈ supp K ⊓ gradeC V n → h x ∈ supp K ⊓ gradeC V (n + 1)) ∧
    ∀ (n : ℤ) (x : Finset V → ℤ), n < b → x ∈ supp K ⊓ gradeC V n → gbd (h x) + h (gbd x) = x

end Contract

/-! ## 3. Discrete Morse theory: level functions and shelling partitions -/

section Morse

variable {V : Type*} [LinearOrder V]

/-- A level function for the matching `M`: along every gradient step `τ ⟶ σ' ⟶ τ'` (`p = (σ, τ) ∈ M`, `σ'` a facet of
`τ` that is the lower face of another pair `q = (σ', τ') ∈ M`) the level strictly drops. -/
def IsMorseLevel (M : Finset (Finset V × Finset V)) (r : Finset V → ℕ) : Prop :=
  ∀ p ∈ M, ∀ q ∈ M, q ≠ p → IsCover q.1 p.2 → r q.2 < r p.2

/-- A shelling partition of `Δ` (Björner's restriction map in partition form): intervals `[R i, F i]`, `i ∈ I`, of
finite sets, every set of an interval a face, every face in exactly one interval, and deleting a vertex of `R i` from a
face of the interval `i` leads into an interval of strictly smaller rank. -/
structure ShellingPartition (Δ : Finset (Finset V)) {ι : Type*} (I : Finset ι) (F R : ι → Finset V)
    (rk : ι → ℕ) : Prop where
  sub : ∀ i ∈ I, R i ⊆ F i
  mem : ∀ i ∈ I, ∀ G : Finset V, R i ⊆ G → G ⊆ F i → G ∈ Δ
  cover : ∀ G ∈ Δ, ∃ i ∈ I, R i ⊆ G ∧ G ⊆ F i
  unique : ∀ i ∈ I, ∀ j ∈ I, ∀ G : Finset V, R i ⊆ G → G ⊆ F i → R j ⊆ G → G ⊆ F j → i = j
  drop : ∀ i ∈ I, ∀ j ∈ I, ∀ G : Finset V, R i ⊆ G → G ⊆ F i → ∀ v ∈ R i,
    R j ⊆ G.erase v → G.erase v ⊆ F j → rk j < rk i

end Morse

/-! ## 4. Coxeter systems: minimal coset representatives and the parabolic facts -/

section Coxeter

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `u` has minimal length in its left coset `u W_J` (TauCeti's `CoxeterSystem.IsMinimalCosetRep`, same text). -/
def IsMinRep (cs : CoxeterSystem M W) (J : Set B) (u : W) : Prop :=
  ∀ v ∈ parabolic cs J, cs.length u ≤ cs.length (u * v)

structure ParabolicFacts (cs : CoxeterSystem M W) : Prop where
  /-- `W_I ∩ W_J = W_{I ∩ J}`. -/
  inf_eq : ∀ I J : Set B, parabolic cs I ⊓ parabolic cs J = parabolic cs (I ∩ J)
  /-- Every left coset `w W_J` contains a minimal-length element. -/
  exists_minRep : ∀ (J : Set B) (w : W), ∃ v ∈ parabolic cs J, IsMinRep cs J (w * v)
  /-- The minimal-length element of a left coset of `W_J` is unique. -/
  minRep_unique : ∀ (J : Set B) (u u' : W), IsMinRep cs J u → IsMinRep cs J u' →
    u⁻¹ * u' ∈ parabolic cs J → u = u'
  /-- Minimality in the coset is the absence of right descents in `J`. -/
  minRep_iff : ∀ (J : Set B) (u : W),
    IsMinRep cs J u ↔ ∀ j ∈ J, cs.length u < cs.length (u * cs.simple j)
  /-- For finite `W`: exactly one element of `W_K` has every `s ∈ K` as a right descent (the longest element
  `w₀(K)`). -/
  existsUnique_fullDescent : Finite W → ∀ K : Set B,
    ∃! u : W, u ∈ parabolic cs K ∧ ∀ s ∈ K, cs.length (u * cs.simple s) < cs.length u

end Coxeter

section Interfaces

/-- a complex whose reduced homology vanishes below `b` has a partial contraction below `b`. -/
def ContractProp (V : Type*) [LinearOrder V] [Fintype V] : Prop :=
  ∀ (K : Finset (Finset V)) (b : ℤ), IsComplex K → (∀ j : ℤ, j < b → Subsingleton (homology K j)) →
    ∃ h : (Finset V → ℤ) →ₗ[ℤ] (Finset V → ℤ), IsPartialContraction K b h

/-- connectivity of joins over ℤ (no Künneth, no Tor): `H~_i(K) = 0` for `i < a` and
`H~_j(L) = 0` for `j < b` give `H~_n(K * L) = 0` for `n < a + b + 1`. -/
def JoinVanishProp (V V' : Type*) [LinearOrder V] [LinearOrder V'] : Prop :=
  ∀ (K : Finset (Finset V)) (L : Finset (Finset V')) (a b : ℤ), IsComplex K → IsComplex L →
    (∀ i : ℤ, i < a → Subsingleton (homology K i)) → (∀ j : ℤ, j < b → Subsingleton (homology L j)) →
    ∀ n : ℤ, n < a + b + 1 → Subsingleton (homology (join K L) n)

/-- the top homology of a join. If every face of `K` has at most `p + 1` vertices, every face of
`L` at most `q + 1`, and `H~_p(K) ≅ ℤ ≅ H~_q(L)`, then `H~_{p+q+1}(K * L) ≅ ℤ`. -/
def JoinTopProp (V V' : Type*) [LinearOrder V] [LinearOrder V'] : Prop :=
  ∀ (K : Finset (Finset V)) (L : Finset (Finset V')) (p q : ℤ), IsComplex K → IsComplex L →
    (∀ s ∈ K, (s.card : ℤ) ≤ p + 1) → (∀ t ∈ L, (t.card : ℤ) ≤ q + 1) →
    Nonempty (homology K p ≃ₗ[ℤ] ℤ) → Nonempty (homology L q ≃ₗ[ℤ] ℤ) →
    Nonempty (homology (join K L) (p + q + 1) ≃ₗ[ℤ] ℤ)

/-- every acyclic matching has a level function. -/
def MorseLevelProp (V : Type*) [LinearOrder V] : Prop :=
  ∀ (Δ : Finset (Finset V)) (M : Finset (Finset V × Finset V)), IsMatching Δ M → IsAcyclic Δ M →
    ∃ r : Finset V → ℕ, IsMorseLevel M r

def MorseProp (V : Type*) [LinearOrder V] : Prop :=
  ∀ (Δ : Finset (Finset V)) (M : Finset (Finset V × Finset V)) (d : ℤ), IsComplex Δ → IsMatching Δ M →
    IsAcyclic Δ M → (∀ s ∈ critical Δ M, (s.card : ℤ) = d + 1) →
    (∀ i : ℤ, i ≠ d → Subsingleton (homology Δ i)) ∧ Nonempty (homology Δ d ≃ₗ[ℤ] (critical Δ M → ℤ))

/-- a shelling partition (intervals indexed by `ι`) gives an acyclic matching whose critical faces
are the facets `F i` of the intervals with `R i = F i`. -/
def ShellMatchProp (V : Type*) [LinearOrder V] (ι : Type*) : Prop :=
  ∀ (Δ : Finset (Finset V)) (I : Finset ι) (F R : ι → Finset V) (rk : ι → ℕ), IsComplex Δ →
    ShellingPartition Δ I F R rk →
    ∃ M : Finset (Finset V × Finset V), IsMatching Δ M ∧ IsAcyclic Δ M ∧
      critical Δ M = (I.filter (fun i => R i = F i)).image F

end Interfaces

end F2
