/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base051.Rank3ApiAux2
public import Library.Base051.Base
public import Library.Base051.DihApi
public import Library.Base051.P3Api
public import Library.Base044.MainOpt
public import Library.Base047.Main
public import Library.Base047.MainOpt
public import Library.Base020.Main
public import Library.Base020.Glue
public import Library.Base016.Main
public import Library.Base018.Main
public import Library.Base009.Main
public import Library.Base009.Glue
public import Library.Base008.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F51

namespace Rank3ApiAux3

open F1 F16 F18 IsoApiAux1 IsoApiAux2 IsoApiAux3 IsoApiAux4 Rank3ApiAux1 Rank3ApiAux2

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Rho

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] {cs : CoxeterSystem M W}

theorem form_three {a b : B} (h : M a b = 3) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot a) (simpleRoot b) = -1 / 2 := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  have h3 : (M a b : ℝ) = 3 := by exact_mod_cast h
  rw [h3, Real.cos_pi_div_three]
  norm_num

/-- The facts about `ρ = α_x + α_y` (`m_xy = 3`) in a linear system `x - y - z`. -/
theorem rho_facts {χ : Bicolouring cs} (hirr : IsIrreducible M) (hC1 : CompatC1 χ) (x y z : B)
    (hB : ∀ b, b = x ∨ b = y ∨ b = z) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (h1 : M x y ≠ 2)
    (h2 : M y z ≠ 2) (hM3 : M x y = 3) :
    (simpleRoot x + simpleRoot y : B →₀ ℝ) ∈ aPos cs ∧ IsNonneg (simpleRoot x + simpleRoot y) ∧
      (simpleRoot x + simpleRoot y : B →₀ ℝ) z = 0 ∧
      tauE χ (χ.colour y) (simpleRoot x + simpleRoot y) = simpleRoot x ∧
      Compat χ (simpleRoot x) (simpleRoot x + simpleRoot y) := by
  classical
  have hMyx : M y x = 3 := by rw [M.symmetric y x]; exact hM3
  have hyx : y ≠ x := Ne.symm hxy
  -- ρ is the root `s_y α_x`
  obtain ⟨c, hc, hcval, hρ, hρpos⟩ := refl_root cs (j := y) (p := x) hyx (by rw [hMyx]; norm_num)
  have hc1 : c = 1 := by
    rw [hcval]
    have h3 : (M y x : ℝ) = 3 := by exact_mod_cast hMyx
    rw [h3, Real.cos_pi_div_three]; norm_num
  have hρeq : F16.CoxeterSystem.geometricRepresentation cs (cs.simple y) (simpleRoot x) =
      simpleRoot x + simpleRoot y := by rw [hρ, hc1, one_smul]
  rw [hρeq] at hρpos
  have hρA : (simpleRoot x + simpleRoot y : B →₀ ℝ) ∈ aPos cs := mem_aPos_of_pos hρpos
  have hρnn : IsNonneg (simpleRoot x + simpleRoot y) := hρpos.2
  have hρz : (simpleRoot x + simpleRoot y : B →₀ ℝ) z = 0 := by
    simp [simpleRoot, Finsupp.single_apply, hxz.symm, hyz.symm]
  have hρx : (simpleRoot x + simpleRoot y : B →₀ ℝ) x = 1 := by
    simp [simpleRoot, Finsupp.single_apply, hxy]
  -- colours
  have hcolxy : χ.colour x ≠ χ.colour y :=
    F16.Glue.colour_ne_of_adj χ ((coxeterGraph_adj_iff' M x y).2 ⟨hxy, h1⟩)
  have hcolzy : χ.colour z ≠ χ.colour y :=
    (F16.Glue.colour_ne_of_adj χ ((coxeterGraph_adj_iff' M y z).2 ⟨hyz, h2⟩)).symm
  have hBρ_y : F16.CoxeterMatrix.geometricForm M (simpleRoot y) (simpleRoot x + simpleRoot y) = 1 / 2 := by
    rw [map_add, F16.Glue.geometricForm_simpleRoot_self, F16.Glue.geometricForm_comm, form_three hM3]
    · norm_num
  have hBρ_x : F16.CoxeterMatrix.geometricForm M (simpleRoot x) (simpleRoot x + simpleRoot y) = 1 / 2 := by
    rw [map_add, F16.Glue.geometricForm_simpleRoot_self, form_three hM3]
    norm_num
  refine ⟨hρA, hρnn, hρz, ?_, ?_⟩
  · -- `τ_{ε(y)} ρ = α_x`
    rw [tauE_of_nonneg χ (χ.colour y) hρA hρnn, prod_apply_F16]
    have hfilter : (Finset.univ.filter (fun i => χ.colour i = χ.colour y)) = {y} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hi
        rcases hB i with h | h | h
        · rw [h] at hi; exact absurd hi hcolxy
        · exact h
        · rw [h] at hi; exact absurd hi hcolzy
      · rintro rfl; rfl
    rw [hfilter, Finset.sum_singleton, hBρ_y]
    have : (2 * (1 / 2 : ℝ)) • (simpleRoot y : B →₀ ℝ) = simpleRoot y := by
      rw [show (2 * (1 / 2 : ℝ)) = 1 by norm_num, one_smul]
    rw [this]
    abel
  · -- `α_x ∥ ρ`, by `τ_{ε(x)}`
    have hxA : simpleRoot x ∈ aPos cs := F47.Shared.simpleRoot_mem_aPos' cs x
    have hne : (simpleRoot x : B →₀ ℝ) ≠ simpleRoot x + simpleRoot y := by
      intro e
      have h3 := congrArg (fun w : B →₀ ℝ => w y) e
      simp [simpleRoot, Finsupp.single_apply, hyx] at h3
    have key := (GIso.compat_iff hC1 hC1 (tauE_giso hirr hC1 (χ.colour x)) hxA hρA hne).2
    apply key
    rw [tauE_simple_self χ rfl, tauE_of_nonneg χ (χ.colour x) hρA hρnn]
    have hmem : tauE χ (χ.colour x) (simpleRoot x + simpleRoot y) ∈ aPos cs :=
      tauE_mem_aPos χ _ hρA
    rw [tauE_of_nonneg χ (χ.colour x) hρA hρnn] at hmem
    refine (compat_negSimple_iff hC1 x hmem).2 ?_
    rw [prod_coord_self cs χ rfl, hρx, hBρ_x]
    norm_num

end Rho

theorem bool_eq_of_ne {a b c : Bool} (h1 : a ≠ c) (h2 : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

section Core

variable {B W B₂ W₂ : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] [Group W₂]
  {M₂ : CoxeterMatrix B₂} [Fintype B₂] [Finite W₂]
  {cs : CoxeterSystem M W} {cs₂ : CoxeterSystem M₂ W₂} {χ : Bicolouring cs} {χ₂ : Bicolouring cs₂}

/-- no isomorphism with `G(-y) = -y₂`, `G(-z) = -z₂`, `G(-x) = x₂` when
`m_{x₂y₂} = 3`. -/
theorem core (hC1 : CompatC1 χ) (hC1₂ : CompatC1 χ₂)
    (x y z : B) (hB : ∀ b, b = x ∨ b = y ∨ b = z) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (h1 : M x y ≠ 2) (h2 : M y z ≠ 2) (h3 : M x z = 2)
    (x₂ y₂ z₂ : B₂) (hB₂ : ∀ b, b = x₂ ∨ b = y₂ ∨ b = z₂) (hxy₂ : x₂ ≠ y₂) (hyz₂ : y₂ ≠ z₂)
    (hxz₂ : x₂ ≠ z₂) (h1₂ : M₂ x₂ y₂ ≠ 2) (h2₂ : M₂ y₂ z₂ ≠ 2) (hM3 : M₂ x₂ y₂ = 3)
    {G : (B →₀ ℝ) → (B₂ →₀ ℝ)} (hG : GIso χ χ₂ G)
    (hy : G (-simpleRoot y) = -simpleRoot y₂) (hz : G (-simpleRoot z) = -simpleRoot z₂)
    (hx : G (-simpleRoot x) = simpleRoot x₂) : False := by
  classical
  have hirr : IsIrreducible M := rank3_irr x y z hB hxy hyz h1 h2
  have hirr₂ : IsIrreducible M₂ := rank3_irr x₂ y₂ z₂ hB₂ hxy₂ hyz₂ h1₂ h2₂
  obtain ⟨hρA, hρnn, hρz, hρτ, hρcomp⟩ :=
    rho_facts hirr₂ hC1₂ x₂ y₂ z₂ hB₂ hxy₂ hyz₂ hxz₂ h1₂ h2₂ hM3
  have hρx : (simpleRoot x₂ + simpleRoot y₂ : B₂ →₀ ℝ) ≠ simpleRoot x₂ := by
    intro e
    have h3 := congrArg (fun w : B₂ →₀ ℝ => w y₂) e
    simp [simpleRoot, Finsupp.single_apply, hxy₂.symm] at h3
  have hρ1 : (simpleRoot x₂ + simpleRoot y₂ : B₂ →₀ ℝ) ∈ nbr χ₂ (simpleRoot x₂) :=
    (mem_nbr).2 ⟨hρA, hρx, hρcomp⟩
  have hρ2 : (simpleRoot x₂ + simpleRoot y₂ : B₂ →₀ ℝ) ∈ nbr χ₂ (-simpleRoot z₂) :=
    (mem_nbr_negSimple hC1₂ z₂).2 ⟨hρA, hρz⟩
  obtain ⟨u, hu, hGu⟩ := hG.1.surjOn hρA
  have hu' : u ∈ aPos cs := hu
  have hnx : u ∈ nbr χ (-simpleRoot x) := by
    have himg := giso_image_nbr hC1 hC1₂ hG (negSimple_mem_aPos cs x)
    rw [hx] at himg
    have hmem : G u ∈ (nbr χ (-simpleRoot x)).image G := by rw [himg, hGu]; exact hρ1
    obtain ⟨u', hu'm, hu'eq⟩ := Finset.mem_image.1 hmem
    have : u' = u := hG.1.injOn ((mem_nbr).1 hu'm).1 hu' hu'eq
    rw [← this]; exact hu'm
  have hnz : u ∈ nbr χ (-simpleRoot z) := by
    have himg := giso_image_nbr hC1 hC1₂ hG (negSimple_mem_aPos cs z)
    rw [hz] at himg
    have hmem : G u ∈ (nbr χ (-simpleRoot z)).image G := by rw [himg, hGu]; exact hρ2
    obtain ⟨u', hu'm, hu'eq⟩ := Finset.mem_image.1 hmem
    have : u' = u := hG.1.injOn ((mem_nbr).1 hu'm).1 hu' hu'eq
    rw [← this]; exact hu'm
  have hux : u x = 0 := ((mem_nbr_negSimple hC1 x).1 hnx).2
  have huz : u z = 0 := ((mem_nbr_negSimple hC1 z).1 hnz).2
  rcases rank3_common cs x y z hB hu' hux huz with hu_eq | hu_eq
  · -- `u = -α_y`: `G u = -α_{y₂}`, but `G u = ρ ≥ 0`
    rw [hu_eq, hy] at hGu
    exact ne_negSimple_of_nonneg hρnn y₂ hGu.symm
  · -- `u = α_y`: `G α_y = ρ`
    rw [hu_eq] at hGu hu'
    have hyA : simpleRoot y ∈ aPos cs := hu'
    have c1 : (nbr χ₂ (simpleRoot x₂ + simpleRoot y₂)).card = (nbr χ (simpleRoot y)).card := by
      rw [← hGu]; exact giso_nbr_card hC1 hC1₂ hG hyA
    have c2 : (nbr χ (simpleRoot y)).card = 4 := by
      have hh := giso_nbr_card hC1 hC1 (tauE_giso hirr hC1 (χ.colour y)) (negSimple_mem_aPos cs y)
      rw [tauE_negSimple_self χ (e := χ.colour y) (i := y) rfl] at hh
      rw [hh]
      exact rank3_nbr_negY_card hC1 x y z hB hxy hyz hxz h3
    have c3 : (nbr χ₂ (simpleRoot x₂)).card = (nbr χ₂ (simpleRoot x₂ + simpleRoot y₂)).card := by
      have hh := giso_nbr_card hC1₂ hC1₂ (tauE_giso hirr₂ hC1₂ (χ₂.colour y₂)) hρA
      rw [hρτ] at hh
      exact hh
    have c4 : (nbr χ₂ (simpleRoot x₂)).card = (nbr χ₂ (-simpleRoot x₂)).card := by
      have hh := giso_nbr_card hC1₂ hC1₂ (tauE_giso hirr₂ hC1₂ (χ₂.colour x₂)) (negSimple_mem_aPos cs₂ x₂)
      rw [tauE_negSimple_self χ₂ (e := χ₂.colour x₂) (i := x₂) rfl] at hh
      exact hh
    have c5 := nbr_negX_card_ge_five hC1₂ x₂ y₂ z₂ hxy₂ hxz₂ hyz₂ h2₂
    omega

/-- compose with `τ_{ε(x₂)}`, which swaps the roles of `x` and `z`. -/
theorem rank3_main (hC1 : CompatC1 χ) (hC1₂ : CompatC1 χ₂)
    (x y z : B) (hB : ∀ b, b = x ∨ b = y ∨ b = z) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (h1 : M x y ≠ 2) (h2 : M y z ≠ 2) (h3 : M x z = 2)
    (x₂ y₂ z₂ : B₂) (hB₂ : ∀ b, b = x₂ ∨ b = y₂ ∨ b = z₂) (hxy₂ : x₂ ≠ y₂) (hyz₂ : y₂ ≠ z₂)
    (hxz₂ : x₂ ≠ z₂) (h1₂ : M₂ x₂ y₂ ≠ 2) (h2₂ : M₂ y₂ z₂ ≠ 2) (h3₂ : M₂ x₂ z₂ = 2)
    {G : (B →₀ ℝ) → (B₂ →₀ ℝ)} (hG : GIso χ χ₂ G)
    (hy : G (-simpleRoot y) = -simpleRoot y₂) (hz : G (-simpleRoot z) = -simpleRoot z₂)
    (hx : G (-simpleRoot x) = simpleRoot x₂) : False := by
  by_cases hM3 : M₂ x₂ y₂ = 3
  · exact core hC1 hC1₂ x y z hB hxy hyz hxz h1 h2 h3 x₂ y₂ z₂ hB₂ hxy₂ hyz₂ hxz₂ h1₂ h2₂ hM3 hG hy hz hx
  · have hp3 := F51.P3Api.p3 cs₂ x₂ y₂ z₂ hxy₂ hyz₂ hxz₂ h1₂ h2₂ h3₂
    have hM3' : M₂ y₂ z₂ = 3 := hp3.resolve_left hM3
    have hirr₂ : IsIrreducible M₂ := rank3_irr x₂ y₂ z₂ hB₂ hxy₂ hyz₂ h1₂ h2₂
    have hcolxy : χ₂.colour x₂ ≠ χ₂.colour y₂ :=
      F16.Glue.colour_ne_of_adj χ₂ ((coxeterGraph_adj_iff' M₂ x₂ y₂).2 ⟨hxy₂, h1₂⟩)
    have hcolzy : χ₂.colour z₂ ≠ χ₂.colour y₂ :=
      (F16.Glue.colour_ne_of_adj χ₂ ((coxeterGraph_adj_iff' M₂ y₂ z₂).2 ⟨hyz₂, h2₂⟩)).symm
    have hcolxz : χ₂.colour z₂ = χ₂.colour x₂ := bool_eq_of_ne hcolzy hcolxy
    have hG2 : GIso χ χ₂ (tauE χ₂ (χ₂.colour x₂) ∘ G) :=
      giso_comp hG (tauE_giso hirr₂ hC1₂ (χ₂.colour x₂))
    have hy2 : (tauE χ₂ (χ₂.colour x₂) ∘ G) (-simpleRoot y) = -simpleRoot y₂ := by
      simp only [Function.comp_apply]
      rw [hy]
      exact tauE_negSimple_ne χ₂ hcolxy.symm
    have hx2 : (tauE χ₂ (χ₂.colour x₂) ∘ G) (-simpleRoot x) = -simpleRoot x₂ := by
      simp only [Function.comp_apply]
      rw [hx]
      exact tauE_simple_self χ₂ rfl
    have hz2 : (tauE χ₂ (χ₂.colour x₂) ∘ G) (-simpleRoot z) = simpleRoot z₂ := by
      simp only [Function.comp_apply]
      rw [hz]
      exact tauE_negSimple_self χ₂ hcolxz
    have hM3'' : M₂ z₂ y₂ = 3 := by rw [M₂.symmetric z₂ y₂]; exact hM3'
    have h3' : M z x = 2 := by rw [M.symmetric z x]; exact h3
    have h1' : M z y ≠ 2 := by rw [M.symmetric z y]; exact h2
    have h2' : M y x ≠ 2 := by rw [M.symmetric y x]; exact h1
    have h1₂' : M₂ z₂ y₂ ≠ 2 := by rw [M₂.symmetric z₂ y₂]; exact h2₂
    have h2₂' : M₂ y₂ x₂ ≠ 2 := by rw [M₂.symmetric y₂ x₂]; exact h1₂
    exact core hC1 hC1₂ z y x (fun b => by rcases hB b with h | h | h <;> simp [h]) hyz.symm hxy.symm hxz.symm
      h1' h2' h3' z₂ y₂ x₂ (fun b => by rcases hB₂ b with h | h | h <;> simp [h]) hyz₂.symm hxy₂.symm hxz₂.symm
      h1₂' h2₂' hM3'' hG2 hy2 hx2 hz2

end Core

end Rank3ApiAux3

end F51
