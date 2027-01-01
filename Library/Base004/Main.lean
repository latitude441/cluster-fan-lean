/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base004.Purity
public import Library.Base004.TopUct
public import Library.Base004.TopDual
public import Library.Base004.DelCochain
public import Library.Base004.DelLinks
public import Library.Base004.RelChain
public import Library.Base004.RelPreds
public import Library.Base004.JoinColour
public import Library.Base001.Main
public import Library.Base002.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F4

open F1

attribute [local instance high] Finset.decidableDforallFinset

section Completion

variable {V : Type*} [LinearOrder V]

/-- every link) and `W` a set of
vertices with `dim Δ[W] + dim Δ[V \ W] ≤ N - 1`. Then `Δ` is pure of dimension `N`,
`dim Δ[W] + dim Δ[V \ W] = N - 1`, and every facet of `Δ` has exactly `dim Δ[W] + 1` vertices in `W`
and `dim Δ[V \ W] + 1` vertices outside `W`. -/
theorem completion_facets [Fintype V] (Δ : Finset (Finset V)) (N : ℤ) (W : Finset V)
    (hΔ : IsHomologySphere Δ N) (hdim : dim (induced Δ W) + dim (induced Δ Wᶜ) ≤ N - 1) :
    IsPure Δ ∧ dim Δ = N ∧ dim (induced Δ W) + dim (induced Δ Wᶜ) = N - 1 ∧
      ∀ s ∈ facets Δ, ((s ∩ W).card : ℤ) = dim (induced Δ W) + 1 ∧
        ((s \ W).card : ℤ) = dim (induced Δ Wᶜ) + 1 := by
  exact Purity.completionFacetsProp Δ N W hΔ hdim

theorem completion_isCM [Fintype V] (Δ : Finset (Finset V)) (N : ℤ) (W : Finset V)
    (hΔ : IsHomologySphere Δ N) (hdim : dim (induced Δ W) + dim (induced Δ Wᶜ) ≤ N - 1) :
    (IsPure (induced Δ W) ∧ IsCM (induced Δ W)) ∧
      (IsPure (induced Δ Wᶜ) ∧ IsCM (induced Δ Wᶜ)) := by
  exact F2.colourSphere_isCM Δ N W hΔ (completion_facets Δ N W hΔ hdim).2.2.1

/--
`H~_i(Δ[W]; ℤ) ≅ H~^{N-1-i}(Δ[V \ W]; ℤ)` for every `i`; the top groups `H~_p(Δ[W]; ℤ)` and
`H~_q(Δ[V \ W]; ℤ)` are finitely generated and free; `H~_p(Δ[W]; ℤ) ≅ Hom_ℤ(H~_q(Δ[V \ W]; ℤ), ℤ)`;
and the two top groups have the same rank. -/
theorem completion_top [Fintype V] (Δ : Finset (Finset V)) (N : ℤ) (W : Finset V)
    (hΔ : IsHomologySphere Δ N) (hdim : dim (induced Δ W) + dim (induced Δ Wᶜ) ≤ N - 1) :
    (∀ i : ℤ, Nonempty (homology (induced Δ W) i ≃ₗ[ℤ] cohomology (induced Δ Wᶜ) (N - 1 - i))) ∧
      (Module.Finite ℤ (homology (induced Δ W) (dim (induced Δ W))) ∧
        Module.Free ℤ (homology (induced Δ W) (dim (induced Δ W)))) ∧
      (Module.Finite ℤ (homology (induced Δ Wᶜ) (dim (induced Δ Wᶜ))) ∧
        Module.Free ℤ (homology (induced Δ Wᶜ) (dim (induced Δ Wᶜ)))) ∧
      Nonempty (homology (induced Δ W) (dim (induced Δ W)) ≃ₗ[ℤ]
        Module.Dual ℤ (homology (induced Δ Wᶜ) (dim (induced Δ Wᶜ)))) ∧
      Module.finrank ℤ (homology (induced Δ W) (dim (induced Δ W))) =
        Module.finrank ℤ (homology (induced Δ Wᶜ) (dim (induced Δ Wᶜ))) := by
  exact TopDual.completion_top' TopUct.topUCTProp Δ N W hΔ (completion_facets Δ N W hΔ hdim).2.2.1
    (completion_isCM Δ N W hΔ hdim).1.2 (completion_isCM Δ N W hΔ hdim).2.2

theorem deletion_induced (Δ : Finset (Finset V)) (W : Finset V) (v : V) :
    deletion (induced Δ W) v = induced Δ (W.erase v) := by
  exact Purity.deletion_induced' Δ W v

theorem completion_isDoublyCM [Fintype V] (Δ : Finset (Finset V)) (N : ℤ) (W : Finset V)
    (hΔ : IsHomologySphere Δ N) (hdim : dim (induced Δ W) + dim (induced Δ Wᶜ) ≤ N - 1) :
    IsDoublyCM (induced Δ W) ∧ IsDoublyCM (induced Δ Wᶜ) := by
  exact DelLinks.doublyCM_of Purity.completionFacetsProp Purity.completionLinkProp Purity.lowerVanishProp
    DelCochain.delVanishProp Δ N W hΔ hdim

theorem induced_link (Δ : Finset (Finset V)) (W τ : Finset V) (hτ : τ ⊆ W) :
    induced (link Δ τ) W = link (induced Δ W) τ := by
  exact (F1.Sphere.link_induced Δ W τ hτ).symm

/-- it is a `ℤ`-homology `(N - |τ|)`-sphere
and `dim lk(τ)[W] + dim lk(τ)[V \ W] ≤ (N - |τ|) - 1`. -/
theorem completion_link [Fintype V] (Δ : Finset (Finset V)) (N : ℤ) (W : Finset V)
    (hΔ : IsHomologySphere Δ N) (hdim : dim (induced Δ W) + dim (induced Δ Wᶜ) ≤ N - 1)
    (τ : Finset V) (hτ : τ ∈ Δ) :
    IsHomologySphere (link Δ τ) (N - τ.card) ∧
      dim (induced (link Δ τ) W) + dim (induced (link Δ τ) Wᶜ) ≤ (N - τ.card) - 1 := by
  exact Purity.completionLinkProp Δ N W hΔ hdim τ hτ

theorem link_isDoublyCM [Fintype V] (Δ : Finset (Finset V)) (N : ℤ) (W : Finset V)
    (hΔ : IsHomologySphere Δ N) (hdim : dim (induced Δ W) + dim (induced Δ Wᶜ) ≤ N - 1) :
    (∀ τ ∈ induced Δ W, IsDoublyCM (link (induced Δ W) τ)) ∧
      (∀ τ ∈ induced Δ Wᶜ, IsDoublyCM (link (induced Δ Wᶜ) τ)) := by
  exact DelLinks.linkDoublyCM_of
    (DelLinks.doublyCM_of Purity.completionFacetsProp Purity.completionLinkProp Purity.lowerVanishProp
      DelCochain.delVanishProp)
    Purity.completionLinkProp Δ N W hΔ hdim

end Completion

section Relabel

variable {V V' : Type*} [LinearOrder V] [LinearOrder V'] (e : V ≃ V')

theorem relabel_isComplex (Δ : Finset (Finset V)) : IsComplex (relabel e Δ) ↔ IsComplex Δ := by
  exact RelPreds.relabel_isComplex' e Δ

theorem relabel_dim (Δ : Finset (Finset V)) : dim (relabel e Δ) = dim Δ := by
  exact RelPreds.relabel_dim' e Δ

theorem relabel_facets (Δ : Finset (Finset V)) : facets (relabel e Δ) = relabel e (facets Δ) := by
  exact RelPreds.relabel_facets' e Δ

theorem relabel_isPure (Δ : Finset (Finset V)) : IsPure (relabel e Δ) ↔ IsPure Δ := by
  exact RelPreds.relabel_isPure' e Δ

theorem relabel_induced (Δ : Finset (Finset V)) (A : Finset V) :
    induced (relabel e Δ) (A.map e.toEmbedding) = relabel e (induced Δ A) := by
  exact RelPreds.relabel_induced' e Δ A

theorem relabel_link (Δ : Finset (Finset V)) (s : Finset V) :
    link (relabel e Δ) (s.map e.toEmbedding) = relabel e (link Δ s) := by
  exact RelPreds.relabel_link' e Δ s

theorem relabel_deletion (Δ : Finset (Finset V)) (v : V) :
    deletion (relabel e Δ) (e v) = relabel e (deletion Δ v) := by
  exact RelPreds.relabel_deletion' e Δ v

/-- `H~_i(Δ; ℤ) ≅ H~_i(e(Δ); ℤ)` for every `i`, although `e` need not preserve
the orders that define the orientation signs. -/
theorem relabel_homology (Δ : Finset (Finset V)) (i : ℤ) :
    Nonempty (homology Δ i ≃ₗ[ℤ] homology (relabel e Δ) i) := by
  exact RelChain.relabel_homology' e Δ i

/-- `H~^i(Δ; ℤ) ≅ H~^i(e(Δ); ℤ)` for every `i`. -/
theorem relabel_cohomology (Δ : Finset (Finset V)) (i : ℤ) :
    Nonempty (cohomology Δ i ≃ₗ[ℤ] cohomology (relabel e Δ) i) := by
  exact RelChain.relabel_cohomology' e Δ i

theorem relabel_isCM (Δ : Finset (Finset V)) : IsCM (relabel e Δ) ↔ IsCM Δ := by
  exact RelPreds.relabel_isCM' e RelChain.relHomologyProp Δ

theorem relabel_isHomologySphere (Δ : Finset (Finset V)) (d : ℤ) :
    IsHomologySphere (relabel e Δ) d ↔ IsHomologySphere Δ d := by
  exact RelPreds.relabel_isHomologySphere' e RelChain.relHomologyProp Δ d

theorem relabel_isDoublyCM (Δ : Finset (Finset V)) : IsDoublyCM (relabel e Δ) ↔ IsDoublyCM Δ := by
  exact RelPreds.relabel_isDoublyCM' e RelChain.relHomologyProp Δ

end Relabel

section JoinColour

variable {V V' : Type*} [LinearOrder V] [LinearOrder V']

/-- `(K * L)[W ⊔ W'] = K[W] * L[W']`. -/
theorem induced_join (K : Finset (Finset V)) (L : Finset (Finset V')) (W : Finset V)
    (W' : Finset V') :
    induced (join K L) (joinFace W W') = join (induced K W) (induced L W') := by
  exact JoinColour.induced_join' K L W W'

theorem compl_joinFace [Fintype V] [Fintype V'] (W : Finset V) (W' : Finset V') :
    (joinFace W W')ᶜ = joinFace Wᶜ W'ᶜ := by
  exact JoinColour.compl_joinFace' W W'

theorem dim_join (K : Finset (Finset V)) (L : Finset (Finset V')) (hK : IsComplex K)
    (hL : IsComplex L) : dim (join K L) = dim K + dim L + 1 := by
  exact JoinColour.dim_join' K L hK hL

/--
`dim (K * L)[W ⊔ W'] + dim (K * L)[(W ⊔ W')ᶜ] = (dim K[W] + dim K[Wᶜ]) + (dim L[W'] + dim L[W'ᶜ]) + 2`. -/
theorem join_dim_colour [Fintype V] [Fintype V'] (K : Finset (Finset V)) (L : Finset (Finset V'))
    (hK : IsComplex K) (hL : IsComplex L) (W : Finset V) (W' : Finset V') :
    dim (induced (join K L) (joinFace W W')) + dim (induced (join K L) (joinFace W W')ᶜ) =
      (dim (induced K W) + dim (induced K Wᶜ)) + (dim (induced L W') + dim (induced L W'ᶜ)) + 2 := by
  exact JoinColour.join_dim_colour' K L hK hL W W'

theorem join_completion [Fintype V] [Fintype V'] (K : Finset (Finset V)) (L : Finset (Finset V'))
    (p q : ℤ) (W : Finset V) (W' : Finset V') (hK : IsHomologySphere K p)
    (hL : IsHomologySphere L q) (hW : dim (induced K W) + dim (induced K Wᶜ) ≤ p - 1)
    (hW' : dim (induced L W') + dim (induced L W'ᶜ) ≤ q - 1) :
    IsHomologySphere (join K L) (p + q + 1) ∧
      dim (induced (join K L) (joinFace W W')) + dim (induced (join K L) (joinFace W W')ᶜ) =
        (p + q + 1) - 1 ∧
      IsDoublyCM (induced (join K L) (joinFace W W')) ∧
      IsDoublyCM (induced (join K L) (joinFace W W')ᶜ) := by
  exact JoinColour.join_completion' Purity.completionFacetsProp
    (DelLinks.doublyCM_of Purity.completionFacetsProp Purity.completionLinkProp Purity.lowerVanishProp
      DelCochain.delVanishProp)
    K L p q W W' hK hL hW hW'

end JoinColour

end F4
