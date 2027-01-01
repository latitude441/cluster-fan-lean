/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base076.Basic
public import Library.Base060.Main
public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F76.XiBase

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Statements

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- `Finset.mem_filter` for ANY decidability instance of the predicate, taken as an ordinary
implicit argument, so a rewrite matches the instance instead of synthesizing it (the rule facets `xiFacets` filter
under `open Classical`; their predicate has no instance outside it). -/
theorem mem_filter_inst {α : Type*} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a := by
  exact Finset.mem_filter

/-- a facet of `CPF(W)` has `n`. -/
theorem card_of_mem_xiFacets (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) :
    ∀ c ∈ xiFacets cs χ ω k, c.card = 2 * Fintype.card B := by
  intro c hc
  rw [xiFacets, Finset.mem_image] at hc
  obtain ⟨p, hp, rfl⟩ := hc
  rw [mem_filter_inst, Finset.mem_product] at hp
  obtain ⟨⟨hp1, hp2⟩, -⟩ := hp

  have h1 : p.1.card = Fintype.card B := (F60.ridge_cpf cs χ).1 p.1 hp1
  have h2 : p.2.card = Fintype.card B := (F60.ridge_cpf cs χ).1 p.2 hp2
  have hinj : ∀ b : Bool, Function.Injective (XiVtx.mk (B := B) b) := by
    intro b x y h
    exact (XiVtx.mk.inj h).2
  -- the two halves are disjoint (the half flag)
  have hdisj : Disjoint (p.1.image (XiVtx.mk false)) (p.2.image (XiVtx.mk true)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [Finset.mem_image] at ha hb
    obtain ⟨x, -, rfl⟩ := ha
    obtain ⟨y, -, hy⟩ := hb
    exact Bool.false_ne_true (XiVtx.mk.inj hy).1.symm
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (hinj false),
    Finset.card_image_of_injective _ (hinj true), h1, h2, two_mul]

/--  The facets of the complex `Ξ(W)` are exactly the rule facets `xiFacets`. -/
theorem facets_xi (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) :
    facets (Xi cs χ ω k) = xiFacets cs χ ω k := by
  ext s
  constructor
  · -- a maximal face lies in a rule facet `G`, which is a face, so it is `G`
    intro hs
    rw [facets, Finset.mem_filter] at hs
    obtain ⟨hsX, hmax⟩ := hs
    have hsX' := hsX
    rw [Xi, Finset.mem_biUnion] at hsX'
    obtain ⟨G, hG, hsG⟩ := hsX'
    have hGX : G ∈ Xi cs χ ω k := by
      rw [Xi, Finset.mem_biUnion]
      exact ⟨G, hG, Finset.mem_powerset_self G⟩
    rw [hmax G hGX (Finset.mem_powerset.mp hsG)]
    exact hG
  · -- a rule facet is a face, and maximal: all rule facets have `2n` vertices
    intro hs
    rw [facets, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [Xi, Finset.mem_biUnion]
      exact ⟨s, hs, Finset.mem_powerset_self s⟩
    · intro t ht hst
      rw [Xi, Finset.mem_biUnion] at ht
      obtain ⟨G, hG, htG⟩ := ht
      have htG' : t ⊆ G := Finset.mem_powerset.mp htG
      have hsG : s = G := Finset.eq_of_subset_of_card_le (hst.trans htG')
        (by rw [card_of_mem_xiFacets cs χ ω k s hs, card_of_mem_xiFacets cs χ ω k G hG])
      subst hsG
      exact Finset.Subset.antisymm hst htG'

/--  `Ξ(W)` is a simplicial complex once it has a facet. -/
theorem xi_isComplex (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hne : (xiFacets cs χ ω k).Nonempty) :
    IsComplex (Xi cs χ ω k) := by
  obtain ⟨F, hF⟩ := hne
  refine ⟨?_, ?_⟩
  · rw [Xi, Finset.mem_biUnion]
    exact ⟨F, hF, Finset.empty_mem_powerset F⟩
  · intro s hs t hts
    rw [Xi, Finset.mem_biUnion] at hs ⊢
    obtain ⟨G, hG, hsG⟩ := hs
    exact ⟨G, hG, Finset.mem_powerset.mpr (hts.trans (Finset.mem_powerset.mp hsG))⟩

/--  `V ⊗ ℂ = V × V` has real dimension `2n`. -/
theorem finrank_top_prod :
    Module.finrank ℝ (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) = 2 * Fintype.card B := by
  rw [finrank_top, Module.finrank_prod, Module.finrank_finsupp_self]
  ring

-- `hcard` at `U = V × V`).
/-- `V × V` has real dimension `2n`. -/
theorem finrank_prod : Module.finrank ℝ ((B →₀ ℝ) × (B →₀ ℝ)) = 2 * Fintype.card B := by
  rw [Module.finrank_prod, Module.finrank_finsupp_self]
  ring

end Statements

end F76.XiBase
