/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base007.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F7

open F1
open DoubleCoset

attribute [local instance high] Finset.decidableDforallFinset

section CoxeterProps

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- DC (ii) and DC (iii) for the Coxeter system `cs` (the library's `exists_mul_minRepLeft` and
`mul_mem_of_doubleCoset_eq`, every quantifier as there). No finiteness. -/
structure DCFacts (cs : CoxeterSystem M W) : Prop where
  /-- DC (ii): `x = a x'` with `a ∈ W_J`, `x'` minimal in `W_J x'`, lengths adding. -/
  exists_mul : ∀ (J : Set B) (x : W), ∃ a ∈ parabolic cs J, ∃ x' : W, x = a * x' ∧ IsMinRepLeft cs J x' ∧
    cs.length x = cs.length a + cs.length x'
  /-- DC (iii): minimal elements of `W_J`-cosets in one `(J, K)`-double coset lie in one left `W_K`-coset. -/
  mul_mem : ∀ (J K : Set B) (u u' : W), IsMinRepLeft cs J u → IsMinRepLeft cs J u' →
    doubleCoset u (parabolic cs J : Set W) (parabolic cs K : Set W) =
      doubleCoset u' (parabolic cs J : Set W) (parabolic cs K : Set W) →
    u⁻¹ * u' ∈ parabolic cs K

/-- The seven conclusions of the library's `longest_spec` (the library version assumes `Finite W_K`). -/
def LongestFacts (cs : CoxeterSystem M W) (K : Set B) : Prop :=
  longest cs K ∈ parabolic cs K ∧
    (∀ s ∈ K, cs.length (longest cs K * cs.simple s) < cs.length (longest cs K)) ∧
    (∀ v ∈ parabolic cs K, cs.length (longest cs K * v) + cs.length v = cs.length (longest cs K)) ∧
    cs.length (longest cs K) =
      Nat.card {t : W // ∃ w ∈ parabolic cs K, ∃ i ∈ K, t = w * cs.simple i * w⁻¹} ∧
    longest cs K * longest cs K = 1 ∧
    (∀ v ∈ parabolic cs K, cs.length v ≤ cs.length (longest cs K)) ∧
    (∀ v ∈ parabolic cs K, cs.length v = cs.length (longest cs K) → v = longest cs K)

/-- The three conclusions of the library's `opp_spec` (text identical). -/
def OppFacts (cs : CoxeterSystem M W) (K : Set B) : Prop :=
  (∀ i ∈ K, opp cs K i ∈ K ∧
      longest cs K * cs.simple i * longest cs K = cs.simple (opp cs K i)) ∧
    (∀ i ∈ K, opp cs K (opp cs K i) = i) ∧
    (∀ i ∈ K, ∀ j ∈ K, M (opp cs K i) (opp cs K j) = M i j)

/-- The five conclusions of the library's `longest_univ_spec` (the library version assumes `Finite W`). -/
def LongestUnivFacts (cs : CoxeterSystem M W) : Prop :=
  (∀ v : W, cs.length (longest cs Set.univ * v) + cs.length v = cs.length (longest cs Set.univ)) ∧
    cs.length (longest cs Set.univ) = Nat.card {t : W // cs.IsReflection t} ∧
    longest cs Set.univ * longest cs Set.univ = 1 ∧
    (∀ v : W, cs.length v ≤ cs.length (longest cs Set.univ)) ∧
    (∀ v : W, cs.length v = cs.length (longest cs Set.univ) → v = longest cs Set.univ)

/-- The three conclusions of the library's `opp_univ_spec` (the library version assumes `Finite W`). -/
def OppUnivFacts (cs : CoxeterSystem M W) : Prop :=
  Function.Involutive (opp cs Set.univ) ∧
    (∀ i : B, longest cs Set.univ * cs.simple i * longest cs Set.univ =
      cs.simple (opp cs Set.univ i)) ∧
    (∀ i j : B, M (opp cs Set.univ i) (opp cs Set.univ j) = M i j)

end CoxeterProps

/-- The library's `bip_swap_card_even` on the finite vertex type `V`: an involutive colour-swapping automorphism of
any graph on `V` forces `|V|` even. -/
def BipCardProp (V : Type*) [Fintype V] : Prop :=
  ∀ (G : SimpleGraph V) (c : V → Bool) (φ : G ≃g G), (∀ v, φ (φ v) = v) → (∀ v, c (φ v) ≠ c v) →
    Even (Fintype.card V)

def SCLinksProp (V : Type*) [LinearOrder V] : Prop :=
  ∀ Δ : Finset (Finset V), IsComplex Δ → IsPure Δ → SkeletonConnected Δ →
    (∀ v : V, {v} ∈ Δ → StronglyConnected (link Δ {v})) → StronglyConnected Δ

end F7
