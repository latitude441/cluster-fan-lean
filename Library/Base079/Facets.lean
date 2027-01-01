/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base079.Basic
public import Library.Base074.Act
public import Library.Base076.Main
public import Library.Tools074.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F79.Facets

open F1 F16 F74 F76
open HXT41 (levIdx kDec)
open HXT61 (chainU chainV labelY ClusterSpans)
open HXT64 (ClusterPure)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section U3

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/--
Proof: `r = u⁻¹ u'`.  No named hypothesis. -/
theorem mem_facets_xi_iff (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (c : Finset (XiVtx B)) :
    c ∈ facets (Xi cs χ ω k) ↔ ∃ C C' : Finset (B →₀ ℝ), IsCluster χ C ∧ IsCluster χ C' ∧ ∃ u r : W,
      SheetAdj cs χ ω k C C' r ∧
        c = C.image (fun a => (⟨false, ⟨a, CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩⟩ : XiVtx B)) ∪
          C'.image (fun b => (⟨true, ⟨b, CoxeterSystem.geometricRepresentation cs (u * r) (xv χ b)⟩⟩ : XiVtx B)) := by

  rw [F76.facets_xi cs χ ω k]
  unfold F74.xiFacets
  rw [Finset.mem_image]
  constructor
  ·
    rintro ⟨⟨s1, s2⟩, hp, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨h1, h2⟩, hadj⟩ := hp
    obtain ⟨C, hC, u, rfl⟩ := (F74.Act.mem_facets_cpf_iff cs χ s1).1 h1
    obtain ⟨C', hC', u', rfl⟩ := (F74.Act.mem_facets_cpf_iff cs χ s2).1 h2
    refine ⟨C, C', hC, hC', u, u⁻¹ * u', ?_, ?_⟩
    ·
      intro a ha b hb
      have hab := hadj _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb)
      refine (F74.Act.mixedAdj_act cs χ ω k u _ _).1 ?_
      have e : act cs u (⟨b, CoxeterSystem.geometricRepresentation cs (u⁻¹ * u') (xv χ b)⟩ : CPFVtx B) =
          ⟨b, CoxeterSystem.geometricRepresentation cs u' (xv χ b)⟩ := by
        show (⟨b, CoxeterSystem.geometricRepresentation cs u
          (CoxeterSystem.geometricRepresentation cs (u⁻¹ * u') (xv χ b))⟩ : CPFVtx B) = _
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
      rw [e]
      exact hab
    · -- the facet itself, compared through membership (`u (u⁻¹ u') = u'`)
      ext v
      simp only [Finset.mem_union, Finset.mem_image, exists_exists_and_eq_and, mul_inv_cancel_left]
  · -- (←) the pair `((C, u), (C', u r))` of facets of `X`, completely adjacent by `hr` translated by `u`
    rintro ⟨C, C', hC, hC', u, r, hr, rfl⟩
    refine ⟨(C.image (fun a => (⟨a, CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩ : CPFVtx B)),
      C'.image (fun b => (⟨b, CoxeterSystem.geometricRepresentation cs (u * r) (xv χ b)⟩ : CPFVtx B))), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨(F74.Act.mem_facets_cpf_iff cs χ _).2 ⟨C, hC, u, rfl⟩,
        (F74.Act.mem_facets_cpf_iff cs χ _).2 ⟨C', hC', u * r, rfl⟩⟩, ?_⟩
      intro v hv w hw
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hw
      have hab := (F74.Act.mixedAdj_act cs χ ω k u _ _).2 (hr a ha b hb)
      have e : act cs u (⟨b, CoxeterSystem.geometricRepresentation cs r (xv χ b)⟩ : CPFVtx B) =
          ⟨b, CoxeterSystem.geometricRepresentation cs (u * r) (xv χ b)⟩ := by
        show (⟨b, CoxeterSystem.geometricRepresentation cs u
          (CoxeterSystem.geometricRepresentation cs r (xv χ b))⟩ : CPFVtx B) = _
        rw [map_mul, Module.End.mul_apply]
      rw [e] at hab
      exact hab
    · ext v
      simp only [Finset.mem_union, Finset.mem_image, exists_exists_and_eq_and]

end U3

end F79.Facets
