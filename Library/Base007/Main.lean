/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base007.DC
public import Library.Base007.VD
public import Library.Base007.W0
public import Library.Base007.Par
public import Library.Base007.Bip
public import Library.Base007.CC
public import Library.Base007.SC
public import Library.Base007.Sph

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F7

open F1

attribute [local instance high] Finset.decidableDforallFinset

/-! ## The theorems -/

section DoubleCosets

open DoubleCoset

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem doubleCoset_existsUnique_minDoubleRep (cs : CoxeterSystem M W) (J K : Set B) (x : W) :
    ∃! d : W, d ∈ doubleCoset x (parabolic cs J : Set W) (parabolic cs K : Set W) ∧
      IsMinDoubleRep cs J K d := by
  exact DC.doubleCoset_existsUnique_minDoubleRep' cs J K x

theorem minDoubleRep_length_le (cs : CoxeterSystem M W) (J K : Set B) (d : W)
    (hd : IsMinDoubleRep cs J K d) :
    ∀ z ∈ doubleCoset d (parabolic cs J : Set W) (parabolic cs K : Set W),
      cs.length d ≤ cs.length z ∧ (cs.length z = cs.length d → z = d) := by
  exact DC.minDoubleRep_length_le' cs J K d hd

theorem exists_mul_minRepLeft (cs : CoxeterSystem M W) (J : Set B) (x : W) :
    ∃ a ∈ parabolic cs J, ∃ x' : W, x = a * x' ∧ IsMinRepLeft cs J x' ∧
      cs.length x = cs.length a + cs.length x' := by
  exact DC.exists_mul_minRepLeft' cs J x

/-- `u⁻¹ u' ∈ W_K`. -/
theorem mul_mem_of_doubleCoset_eq (cs : CoxeterSystem M W) (J K : Set B) (u u' : W)
    (hu : IsMinRepLeft cs J u) (hu' : IsMinRepLeft cs J u')
    (h : doubleCoset u (parabolic cs J : Set W) (parabolic cs K : Set W) =
      doubleCoset u' (parabolic cs J : Set W) (parabolic cs K : Set W)) :
    u⁻¹ * u' ∈ parabolic cs K := by
  exact DC.mul_mem_of_doubleCoset_eq' cs J K u u' hu hu' h

/-- if
`W_J y W_{S-t} = W_J y' W_{S-t}` for every `t ∈ T`, then `W_J y W_{S-T} = W_J y' W_{S-T}`. No finiteness. -/
theorem tuple_lemma (cs : CoxeterSystem M W) (J T : Set B) (y y' : W)
    (h : ∀ t ∈ T, doubleCoset y (parabolic cs J : Set W) (maxParabolic cs t : Set W) =
      doubleCoset y' (parabolic cs J : Set W) (maxParabolic cs t : Set W)) :
    doubleCoset y (parabolic cs J : Set W) (parabolic cs Tᶜ : Set W) =
      doubleCoset y' (parabolic cs J : Set W) (parabolic cs Tᶜ : Set W) := by
  exact VD.tuple_lemma' cs ⟨exists_mul_minRepLeft cs, mul_mem_of_doubleCoset_eq cs⟩ J T y y' h

/-- if
`W_{S-i} y W_{S-t} = W_{S-i} y' W_{S-t}` for all `i ∈ A`, `t ∈ T`, then
`W_{S-A} y W_{S-T} = W_{S-A} y' W_{S-T}`. strictly stronger than the checked statement for finite `W`. -/
theorem coxvd (cs : CoxeterSystem M W) (A T : Set B) (y y' : W)
    (h : ∀ i ∈ A, ∀ t ∈ T,
      doubleCoset y (maxParabolic cs i : Set W) (maxParabolic cs t : Set W) =
        doubleCoset y' (maxParabolic cs i : Set W) (maxParabolic cs t : Set W)) :
    doubleCoset y (parabolic cs Aᶜ : Set W) (parabolic cs Tᶜ : Set W) =
      doubleCoset y' (parabolic cs Aᶜ : Set W) (parabolic cs Tᶜ : Set W) := by
  exact VD.coxvd' cs ⟨exists_mul_minRepLeft cs, mul_mem_of_doubleCoset_eq cs⟩ A T y y' h

end DoubleCosets

section Longest

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/--
`ℓ (w₀(K) v) = ℓ w₀(K) - ℓ v`, has length the number of reflections of `W_K` (the `W_K`-conjugates of the
`s_k`, `k ∈ K`), is an involution, and is the unique element of maximal length in `W_K`. -/
theorem longest_spec (cs : CoxeterSystem M W) (K : Set B) (hK : Finite (parabolic cs K)) :
    longest cs K ∈ parabolic cs K ∧
      (∀ s ∈ K, cs.length (longest cs K * cs.simple s) < cs.length (longest cs K)) ∧
      (∀ v ∈ parabolic cs K, cs.length (longest cs K * v) + cs.length v = cs.length (longest cs K)) ∧
      cs.length (longest cs K) =
        Nat.card {t : W // ∃ w ∈ parabolic cs K, ∃ i ∈ K, t = w * cs.simple i * w⁻¹} ∧
      longest cs K * longest cs K = 1 ∧
      (∀ v ∈ parabolic cs K, cs.length v ≤ cs.length (longest cs K)) ∧
      (∀ v ∈ parabolic cs K, cs.length v = cs.length (longest cs K) → v = longest cs K) := by
  exact W0.longest_spec' cs K hK

/-- for `i ∈ K`, `ι_K i ∈ K` and
`w₀(K) s_i w₀(K) = s_{ι_K i}`; `ι_K` is an involution of `K`; and `M (ι_K i) (ι_K j) = M i j`. -/
theorem opp_spec (cs : CoxeterSystem M W) (K : Set B) (hK : Finite (parabolic cs K)) :
    (∀ i ∈ K, opp cs K i ∈ K ∧
        longest cs K * cs.simple i * longest cs K = cs.simple (opp cs K i)) ∧
      (∀ i ∈ K, opp cs K (opp cs K i) = i) ∧
      (∀ i ∈ K, ∀ j ∈ K, M (opp cs K i) (opp cs K j) = M i j) := by
  exact W0.opp_spec' cs K hK (longest_spec cs K hK)

/-- `ℓ (w₀ v) = ℓ w₀ - ℓ v`, `ℓ w₀` = the number of reflections,
`w₀² = 1`, and `w₀` is the unique element of maximal length. -/
theorem longest_univ_spec [Finite W] (cs : CoxeterSystem M W) :
    (∀ v : W, cs.length (longest cs Set.univ * v) + cs.length v = cs.length (longest cs Set.univ)) ∧
      cs.length (longest cs Set.univ) = Nat.card {t : W // cs.IsReflection t} ∧
      longest cs Set.univ * longest cs Set.univ = 1 ∧
      (∀ v : W, cs.length v ≤ cs.length (longest cs Set.univ)) ∧
      (∀ v : W, cs.length v = cs.length (longest cs Set.univ) → v = longest cs Set.univ) := by
  exact W0.longest_univ_spec' cs (longest_spec cs Set.univ inferInstance)

/-- `M (ι i) (ι j) = M i j`. -/
theorem opp_univ_spec [Finite W] (cs : CoxeterSystem M W) :
    Function.Involutive (opp cs Set.univ) ∧
      (∀ i : B, longest cs Set.univ * cs.simple i * longest cs Set.univ =
        cs.simple (opp cs Set.univ i)) ∧
      (∀ i j : B, M (opp cs Set.univ i) (opp cs Set.univ j) = M i j) := by
  exact W0.opp_univ_spec' cs (longest_spec cs Set.univ inferInstance)

end Longest

section Parity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem parity_finrank_ker (g : E →ₗᵢ[ℝ] E) :
    Even ((Module.finrank ℝ E : ℤ) -
      (Module.finrank ℝ (LinearMap.ker (g.toLinearMap - LinearMap.id)) : ℤ) -
      (Module.finrank ℝ (LinearMap.ker (g.toLinearMap + LinearMap.id)) : ℤ)) := by
  exact Par.parity_finrank_ker' g

theorem odd_finrank_of_fix_one (g : E →ₗᵢ[ℝ] E)
    (h1 : Module.finrank ℝ (LinearMap.ker (g.toLinearMap - LinearMap.id)) = 1)
    (h2 : LinearMap.ker (g.toLinearMap + LinearMap.id) = ⊥) :
    Odd (Module.finrank ℝ E) := by
  exact Par.odd_finrank_of_fix_one' g h1 h2

end Parity

section Bipartite

variable {V : Type*}

theorem bip_preserve_or_swap (G : SimpleGraph V) (hG : G.Connected) (c : V → Bool)
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (φ : G ≃g G) :
    (∀ v, c (φ v) = c v) ∨ (∀ v, c (φ v) ≠ c v) := by
  exact Bip.bip_preserve_or_swap' G hG c hc φ

theorem bip_swap_ne (G : SimpleGraph V) (c : V → Bool) (φ : G ≃g G) (hswap : ∀ v, c (φ v) ≠ c v) :
    ∀ v, φ v ≠ v := by
  exact Bip.bip_swap_ne' G c φ hswap

theorem bip_swap_card_even [Fintype V] (G : SimpleGraph V) (c : V → Bool) (φ : G ≃g G)
    (hinv : ∀ v, φ (φ v) = v) (hswap : ∀ v, c (φ v) ≠ c v) :
    Even (Fintype.card V) := by
  exact Bip.bip_swap_card_even' G c φ hinv hswap

/-- Then
`σ` preserves both colour classes or swaps them; if it swaps them, it fixes no node and `|B|` is even. -/
theorem bip_coxeterGraph {B : Type*} [Fintype B] (M : CoxeterMatrix B)
    (hconn : (coxeterGraph M).Connected) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (σ : B → B) (hσ : Function.Involutive σ)
    (hM : ∀ i j, M (σ i) (σ j) = M i j) :
    ((∀ i, c (σ i) = c i) ∨ (∀ i, c (σ i) ≠ c i)) ∧
      ((∀ i, c (σ i) ≠ c i) → (∀ i, σ i ≠ i) ∧ Even (Fintype.card B)) := by
  exact Bip.bip_coxeterGraph' M hconn c hc σ hσ hM

end Bipartite

section CC

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- Then
`h` is even iff the opposition involution `ι` preserves both colour classes; `h` is odd iff `ι` swaps them;
if `h` is odd, `ι` fixes no node and `|B|` is even. Uniform relative to the named input AW. -/
theorem cc_of_awWord [Fintype B] [Nonempty B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (hAW : χ.AWWord) :
    (Even χ.order ↔ ∀ i, χ.colour (opp cs Set.univ i) = χ.colour i) ∧
      (Odd χ.order ↔ ∀ i, χ.colour (opp cs Set.univ i) ≠ χ.colour i) ∧
      (Odd χ.order → ∀ i, opp cs Set.univ i ≠ i) ∧
      (Odd χ.order → Even (Fintype.card B)) := by
  exact CC.cc_of_awWord' cs (fun G c φ hinv hswap => bip_swap_card_even G c φ hinv hswap)
    (longest_univ_spec cs) (opp_univ_spec cs) χ hAW

end CC

section StrongTheorems

variable {V : Type*} [LinearOrder V]

theorem stronglyConnected_of_links (Δ : Finset (Finset V)) (hΔ : IsComplex Δ) (hpure : IsPure Δ)
    (hskel : SkeletonConnected Δ) (hlk : ∀ v : V, {v} ∈ Δ → StronglyConnected (link Δ {v})) :
    StronglyConnected Δ := by
  exact SC.stronglyConnected_of_links' Δ hΔ hpure hskel hlk

theorem stronglyConnected_join {V' : Type*} [LinearOrder V'] (K : Finset (Finset V))
    (L : Finset (Finset V')) (hK : IsComplex K) (hL : IsComplex L) (hKp : IsPure K) (hLp : IsPure L)
    (hKs : StronglyConnected K) (hLs : StronglyConnected L) : StronglyConnected (join K L) := by
  exact SC.stronglyConnected_join' K L hK hL hKp hLp hKs hLs

theorem isHomologySphere_stronglyConnected [Fintype V] (Δ : Finset (Finset V)) (d : ℤ)
    (hΔ : IsHomologySphere Δ d) : IsPure Δ ∧ StronglyConnected Δ := by
  exact Sph.isHomologySphere_stronglyConnected'
    (fun Δ' h1 h2 h3 h4 => stronglyConnected_of_links Δ' h1 h2 h3 h4) Δ d hΔ

theorem eq_of_stronglyConnected {α : Type*} (Δ : Finset (Finset V)) (hΔ : StronglyConnected Δ)
    (f : Finset V → α) (hf : ∀ F G, RidgeAdj Δ F G → f F = f G) :
    ∀ F ∈ facets Δ, ∀ G ∈ facets Δ, f F = f G := by
  exact SC.eq_of_stronglyConnected' Δ hΔ f hf

end StrongTheorems

end F7
