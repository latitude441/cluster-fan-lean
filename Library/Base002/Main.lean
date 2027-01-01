/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base002.CsContract
public import Library.Base002.JoinLinks
public import Library.Base002.JoinChain
public import Library.Base002.MorseAlg
public import Library.Base002.MorseComb
public import Library.Base002.CoxGeom
public import Library.Base002.CoxParabolic
public import Library.Base002.CoxLinks
public import Library.Base001.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F2

open F1

attribute [local instance high] Finset.decidableDforallFinset

section Spheres

variable {V : Type*} [LinearOrder V]

/-- Then the induced subcomplex `Δ[W]` is Cohen–Macaulay
over `ℤ`. -/
theorem induced_isCM_of_const [Fintype V] (Δ : Finset (Finset V)) (d : ℤ) (W : Finset V) (k : ℕ)
    (hΔ : IsHomologySphere Δ d) (hk : ∀ F ∈ facets Δ, (F ∩ W).card = k) :
    IsCM (induced Δ W) := by
  exact F1.Glue.rsjProp_of F1.Sphere.sphereFacts
    (fun Δ' d' hΔ' A' i' => F1.alexander_duality Δ' d' hΔ' A' i') Δ d W k hΔ hk

/-- Then `Δ[W]` and
`Δ[V \ W]` are both pure and Cohen–Macaulay over `ℤ`. -/
theorem colourSphere_isCM [Fintype V] (Δ : Finset (Finset V)) (N : ℤ) (W : Finset V)
    (hΔ : IsHomologySphere Δ N) (hdim : dim (induced Δ W) + dim (induced Δ Wᶜ) = N - 1) :
    (IsPure (induced Δ W) ∧ IsCM (induced Δ W)) ∧
      (IsPure (induced Δ Wᶜ) ∧ IsCM (induced Δ Wᶜ)) := by
  exact CsContract.colourSphere_isCM' Δ N W hΔ hdim

/-- Then `H~_i(Δ; ℤ) = 0` for every `i ≠ d`, and `H~_d(Δ; ℤ)` is free with a
basis indexed by the critical faces. -/
theorem morse_homology [Fintype V] (Δ : Finset (Finset V)) (hΔ : IsComplex Δ)
    (M : Finset (Finset V × Finset V)) (hM : IsMatching Δ M) (hacyc : IsAcyclic Δ M) (d : ℤ)
    (hcrit : ∀ s ∈ critical Δ M, (s.card : ℤ) = d + 1) :
    (∀ i : ℤ, i ≠ d → Subsingleton (homology Δ i)) ∧
      Nonempty (homology Δ d ≃ₗ[ℤ] (critical Δ M → ℤ)) := by
  exact MorseAlg.morseProp_of MorseComb.morseLevelProp Δ M d hΔ hM hacyc hcrit

end Spheres

section JoinTheorems

variable {V V' : Type*} [LinearOrder V] [LinearOrder V']

theorem isComplex_join (K : Finset (Finset V)) (L : Finset (Finset V')) (hK : IsComplex K)
    (hL : IsComplex L) : IsComplex (join K L) := by
  exact JoinLinks.isComplex_join' K L hK hL

/-- the identity holds for all `K`, `L`, `s`, `t`. -/
theorem link_join (K : Finset (Finset V)) (L : Finset (Finset V')) (s : Finset V) (t : Finset V') :
    link (join K L) (joinFace s t) = join (link K s) (link L t) := by
  exact JoinLinks.link_join' K L s t

theorem join_isHomologySphere [Fintype V] [Fintype V'] (K : Finset (Finset V))
    (L : Finset (Finset V')) (p q : ℤ) (hK : IsHomologySphere K p) (hL : IsHomologySphere L q) :
    IsHomologySphere (join K L) (p + q + 1) := by
  exact JoinLinks.join_isHomologySphere'
    (JoinChain.joinVanishProp_of CsContract.contractProp CsContract.contractProp)
    JoinChain.joinTopProp K L p q hK hL

theorem join_isCM [Fintype V] [Fintype V'] (K : Finset (Finset V)) (L : Finset (Finset V'))
    (hK : IsCM K) (hL : IsCM L) : IsCM (join K L) := by
  exact JoinLinks.join_isCM'
    (JoinChain.joinVanishProp_of CsContract.contractProp CsContract.contractProp) K L hK hL

end JoinTheorems

section CoxeterTheorems

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem coxeterComplex_isComplex [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    [LinearOrder (CoxVertex cs)] : IsComplex (coxeterComplex cs) := by
  exact CoxLinks.isComplex' cs

theorem coxeterComplex_colour_injective [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    [LinearOrder (CoxVertex cs)] :
    ∀ σ ∈ coxeterComplex cs, ∀ u ∈ σ, ∀ v ∈ σ, u.1 = v.1 → u = v := by
  exact CoxLinks.colour_injective' cs

theorem coxeterComplex_isBalanced [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    [LinearOrder (CoxVertex cs)] (d : ℕ) (e : B ≃ Fin (d + 1)) :
    IsBalanced (coxeterComplex cs) (fun v => e v.1) := by
  exact CoxLinks.isBalanced' cs d e

theorem coxeterComplex_isPure_dim [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    [LinearOrder (CoxVertex cs)] :
    IsPure (coxeterComplex cs) ∧ dim (coxeterComplex cs) = (Fintype.card B : ℤ) - 1 := by
  exact CoxLinks.isPure_dim' cs

/-- s ∈ B}` is a bijection from `W`
onto the facets of the Coxeter complex. -/
theorem coxeterComplex_facets [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    [LinearOrder (CoxVertex cs)] :
    (∀ w : W, chamber cs w ∈ facets (coxeterComplex cs)) ∧ Function.Injective (chamber cs) ∧
      ∀ F ∈ facets (coxeterComplex cs), ∃ w : W, chamber cs w = F := by
  exact CoxLinks.facets' cs (CoxParabolic.parabolicFacts cs (CoxGeom.simple_injective cs))

theorem coxeterComplex_isHomologySphere [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    [LinearOrder (CoxVertex cs)] :
    IsHomologySphere (coxeterComplex cs) ((Fintype.card B : ℤ) - 1) := by
  have : Fintype (CoxVertex cs) := Fintype.ofFinite _
  exact CoxLinks.isHomologySphere_of cs
    (CoxParabolic.parabolicFacts cs (CoxGeom.simple_injective cs))
    (MorseComb.shellMatchProp W) (MorseAlg.morseProp_of MorseComb.morseLevelProp)

end CoxeterTheorems

end F2
