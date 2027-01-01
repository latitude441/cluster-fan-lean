/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base053.Basic
public import Library.Base053.Shared
public import Library.Base008.Main
public import Library.Base016.MainOpt
public import Library.Base016.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F53

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace WtApi

section Aux

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- A product of simple reflections whose indices avoid `l` fixes the fundamental weight `ω_l`
(`σ(s_i) ω_l = ω_l - 2 B(α_i, ω_l) α_i = ω_l` for `i ≠ l`). -/
theorem noncommProd_simple_fix (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω0 : ∀ i l, i ≠ l → F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (ω l) = 0)
    (l : B) (S : Finset B) (hS : (S : Set B).Pairwise (Function.onFun Commute cs.simple))
    (hlS : l ∉ S) :
    F16.CoxeterSystem.geometricRepresentation cs (S.noncommProd cs.simple hS) (ω l) = ω l := by
  refine Finset.noncommProd_induction S cs.simple hS
    (fun w => F16.CoxeterSystem.geometricRepresentation cs w (ω l) = ω l) ?_ ?_ ?_
  · intro a b ha hb
    rw [F16.Glue.geometricRepresentation_mul_apply, hb, ha]
  · exact F16.Glue.geometricRepresentation_one_apply cs _
  · intro i hi
    have hil : i ≠ l := fun h => hlS (h ▸ hi)
    show F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) (ω l) = ω l
    rw [F16.Glue.geometricRepresentation_simple_apply, hω0 i l hil]
    simp

/-- A product of commuting simple reflections is an involution. -/
theorem noncommProd_simple_mul_self (cs : CoxeterSystem M W) (S : Finset B)
    (hS : (S : Set B).Pairwise (Function.onFun Commute cs.simple)) :
    S.noncommProd cs.simple hS * S.noncommProd cs.simple hS = 1 := by
  rw [← Finset.noncommProd_mul_distrib cs.simple cs.simple hS hS hS]
  rw [Finset.noncommProd_eq_pow_card S _ _ 1 ?_, one_pow]
  intro x _
  simp [cs.simple_mul_simple_self]

/-- `c_b` and `c_w` are involutions. -/
theorem prod_mul_self [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) :
    χ.prod b * χ.prod b = 1 := by
  unfold F16.Bicolouring.prod
  exact noncommProd_simple_mul_self cs _ _

/-- `σ(c_b) σ(c_b) = 1` on vectors. -/
theorem prod_apply_apply [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool)
    (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod b)
        (F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) v) = v := by
  rw [← F16.Glue.geometricRepresentation_mul_apply, prod_mul_self cs χ b,
    F16.Glue.geometricRepresentation_one_apply]

/-- `ω_l` is fixed by the product of the simple reflections of a colour other than the colour of `l`. -/
theorem prod_fix_of_colour_ne [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ}
    (hω0 : ∀ i l, i ≠ l → F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (ω l) = 0)
    (b : Bool) (l : B) (hl : χ.colour l ≠ b) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) (ω l) = ω l := by
  unfold F16.Bicolouring.prod
  apply noncommProd_simple_fix cs hω0 l
  intro hmem
  exact hl (Finset.mem_filter.mp hmem).2

/-- A product of commuting simple reflections whose index set contains `l` sends `ω_l` to `ω_l - 2 α_l`
(the other factors fix `ω_l`, `σ(s_l) ω_l = ω_l - 2 B(α_l, ω_l) α_l`). -/
theorem noncommProd_simple_flip [DecidableEq B] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω1 : ∀ l, F16.CoxeterMatrix.geometricForm M (F16.simpleRoot l) (ω l) = 1)
    (hω0 : ∀ i l, i ≠ l → F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (ω l) = 0)
    (l : B) (S : Finset B) (hS : (S : Set B).Pairwise (Function.onFun Commute cs.simple))
    (hlS : l ∈ S) :
    F16.CoxeterSystem.geometricRepresentation cs (S.noncommProd cs.simple hS) (ω l) =
      ω l - (2 : ℝ) • F16.simpleRoot l := by
  have hS' : ((S.erase l : Finset B) : Set B).Pairwise (Function.onFun Commute cs.simple) :=
    hS.mono (Finset.coe_subset.2 (Finset.erase_subset l S))
  rw [← Finset.mul_noncommProd_erase S hlS cs.simple hS hS']
  rw [F16.Glue.geometricRepresentation_mul_apply,
    noncommProd_simple_fix cs hω0 l (S.erase l) hS' (Finset.notMem_erase l S),
    F16.Glue.geometricRepresentation_simple_apply, hω1 l]
  norm_num

/-- The product of the simple reflections of the colour of `l` sends `ω_l` to `ω_l - 2 α_l`. -/
theorem prod_flip_of_colour_eq [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) {ω : B → B →₀ ℝ}
    (hω1 : ∀ l, F16.CoxeterMatrix.geometricForm M (F16.simpleRoot l) (ω l) = 1)
    (hω0 : ∀ i l, i ≠ l → F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (ω l) = 0)
    (b : Bool) (l : B) (hl : χ.colour l = b) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) (ω l) = ω l - (2 : ℝ) • F16.simpleRoot l := by
  unfold F16.Bicolouring.prod
  apply noncommProd_simple_flip cs hω1 hω0 l
  simp [hl]

/-- **`x_{-α_l}` is a nonzero multiple of `c_w ω_l`** (`(1 - c)(c_w ω_l) = c_w ω_l - c_b ω_l = ± 2 α_l`,
`c = c_b c_w`). -/
theorem xv_neg_simpleRoot [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) {ω : B → B →₀ ℝ}
    (hω1 : ∀ l, F16.CoxeterMatrix.geometricForm M (F16.simpleRoot l) (ω l) = 1)
    (hω0 : ∀ i l, i ≠ l → F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (ω l) = 0) (l : B) :
    ∃ lam : ℝ, lam ≠ 0 ∧
      xv χ (-F16.simpleRoot l) =
        lam • F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (ω l) := by
  obtain ⟨hbij, hsol⟩ := F16.one_sub_cox_bijective cs χ
  have hinj : ∀ x y : B →₀ ℝ,
      x - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x =
        y - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) y → x = y := by
    intro x y h
    apply hbij.1
    simpa only [LinearMap.sub_apply, LinearMap.id_apply] using h
  have hcalc : ∀ lam : ℝ,
      (lam • F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (ω l)) -
        F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
          (lam • F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (ω l)) =
      lam • (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (ω l) -
        F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) (ω l)) := by
    intro lam
    rw [F16.Glue.geometricRepresentation_mul_apply, map_smul, map_smul, prod_apply_apply cs χ false,
      smul_sub]
  have key : ∀ lam : ℝ,
      (lam • (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (ω l) -
        F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) (ω l)) = -F16.simpleRoot l) →
      xv χ (-F16.simpleRoot l) =
        lam • F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (ω l) := by
    intro lam hlam
    apply hinj
    rw [hsol (-F16.simpleRoot l), hcalc lam, hlam]
  rcases hc : χ.colour l with _ | _
  · -- `l` white: `c_w ω_l = ω_l - 2 α_l`, `c_b ω_l = ω_l`
    have h1 := prod_flip_of_colour_eq cs χ hω1 hω0 false l hc
    have h2 := prod_fix_of_colour_ne cs χ hω0 true l (by simp [hc])
    refine ⟨1 / 2, by norm_num, key _ ?_⟩
    rw [h1, h2]
    module
  · -- `l` black: `c_w ω_l = ω_l`, `c_b ω_l = ω_l - 2 α_l`
    have h1 := prod_fix_of_colour_ne cs χ hω0 false l (by simp [hc])
    have h2 := prod_flip_of_colour_eq cs χ hω1 hω0 true l hc
    refine ⟨-1 / 2, by norm_num, key _ ?_⟩
    rw [h1, h2]
    module

/-- The vertex point of the face: `σ(z c_w) x_{-α_l}` is a nonzero multiple of `σ(z) ω_l`. -/
theorem vertex_form [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) {ω : B → B →₀ ℝ}
    (hω1 : ∀ l, F16.CoxeterMatrix.geometricForm M (F16.simpleRoot l) (ω l) = 1)
    (hω0 : ∀ i l, i ≠ l → F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (ω l) = 0)
    (z : W) (l : B) :
    ∃ lam : ℝ, lam ≠ 0 ∧
      F16.CoxeterSystem.geometricRepresentation cs (z * χ.prod false) (xv χ (-F16.simpleRoot l)) =
        lam • F16.CoxeterSystem.geometricRepresentation cs z (ω l) := by
  obtain ⟨lam, hne, hx⟩ := xv_neg_simpleRoot cs χ hω1 hω0 l
  refine ⟨lam, hne, ?_⟩
  rw [hx, F16.Glue.geometricRepresentation_mul_apply, map_smul, prod_apply_apply cs χ false, map_smul]

/-- `u` fixes the nonzero multiple `λ σ(z) ω` of `σ(z) ω` iff `σ(z⁻¹ u z)` fixes `ω`. -/
theorem fix_smul_iff (cs : CoxeterSystem M W) (u z : W) (ω : B →₀ ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    F16.CoxeterSystem.geometricRepresentation cs u
        (lam • F16.CoxeterSystem.geometricRepresentation cs z ω) =
      lam • F16.CoxeterSystem.geometricRepresentation cs z ω ↔
    F16.CoxeterSystem.geometricRepresentation cs (z⁻¹ * u * z) ω = ω := by
  have h1 : F16.CoxeterSystem.geometricRepresentation cs u
      (lam • F16.CoxeterSystem.geometricRepresentation cs z ω) =
        lam • F16.CoxeterSystem.geometricRepresentation cs (u * z) ω := by
    rw [map_smul, ← F16.Glue.geometricRepresentation_mul_apply]
  have hz : u * z = z * (z⁻¹ * u * z) := by group
  have h2 : F16.CoxeterSystem.geometricRepresentation cs (u * z) ω =
      F16.CoxeterSystem.geometricRepresentation cs z
        (F16.CoxeterSystem.geometricRepresentation cs (z⁻¹ * u * z) ω) := by
    rw [← F16.Glue.geometricRepresentation_mul_apply, ← hz]
  rw [h1, h2]
  constructor
  · intro h
    have h3 := smul_right_injective _ hlam h
    exact F16.Glue.geometricRepresentation_apply_injective cs z h3
  · intro h
    rw [h]

end Aux

/-- `y⁻¹ Stab_P(τ) y = Stab_W(σ'')`. -/
theorem face_of_parabolic {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (z : W) (K : Finset B) :
    ∃ σ' ∈ cpf cs χ, stabF cs σ' = (F16.parabolic cs (K : Set B)).map (MulAut.conj z).toMonoidHom ∧
      σ'.card + K.card = Fintype.card B := by
  obtain ⟨ω, hω⟩ := F8.exists_isFundamentalWeights cs
  have hω1 : ∀ l, F16.CoxeterMatrix.geometricForm M (F16.simpleRoot l) (ω l) = 1 := by
    intro l
    have h : F16.CoxeterMatrix.geometricForm M (F16.simpleRoot l) (ω l) = if l = l then 1 else 0 :=
      hω l l
    simpa using h
  have hω0 : ∀ i l, i ≠ l →
      F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (ω l) = 0 := by
    intro i l hil
    have h : F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (ω l) = if i = l then 1 else 0 :=
      hω l i
    simpa [hil] using h
  choose lam hlam0 hvert using fun l => vertex_form cs χ hω1 hω0 z l
  let vtx : B → CPFVtx B := fun l =>
    ⟨-F16.simpleRoot l,
      F16.CoxeterSystem.geometricRepresentation cs (z * χ.prod false) (xv χ (-F16.simpleRoot l))⟩
  have hmem : (Kᶜ).image vtx ∈ cpf cs χ := by
    rw [F16.CpfApi.mem_cpf_iff]
    refine ⟨(Kᶜ).image (fun l => -F16.simpleRoot l), ?_, z * χ.prod false, ?_⟩
    · rw [F16.CpfApi.mem_gammaC_iff]
      refine ⟨?_, ?_⟩
      · intro a ha
        obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 ha
        exact (F16.CpfApi.mem_aPos cs _).2 (Or.inr ⟨l, rfl⟩)
      · intro a ha b hb hab
        obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨l', -, rfl⟩ := Finset.mem_image.1 hb
        have hll : l' ≠ l := fun h => hab (by rw [h])
        refine ⟨0, l, rfl, ?_⟩
        show (-F16.simpleRoot l') l = 0
        simp [F16.simpleRoot, hll]
    · intro v
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨l, hl, rfl⟩
        exact ⟨-F16.simpleRoot l, ⟨l, hl, rfl⟩, rfl⟩
      · rintro ⟨a, ⟨l, hl, rfl⟩, rfl⟩
        exact ⟨l, hl, rfl⟩
  refine ⟨(Kᶜ).image vtx, hmem, ?_, ?_⟩
  · ext u
    rw [F18.mem_stabF_iff cs χ _ hmem u, Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
    have hfix := F8.fixer_fundamentalWeights cs hω ((K : Set B)ᶜ) (z⁻¹ * u * z)
    rw [compl_compl] at hfix
    refine Iff.trans ?_ hfix
    simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      Set.mem_compl_iff, Finset.mem_coe, Finset.mem_compl]
    refine forall_congr' fun t => forall_congr' fun ht => ?_
    have hv : act cs u (vtx t) = vtx t ↔
        F16.CoxeterSystem.geometricRepresentation cs u
            (lam t • F16.CoxeterSystem.geometricRepresentation cs z (ω t)) =
          lam t • F16.CoxeterSystem.geometricRepresentation cs z (ω t) := by
      simp only [act, vtx, hvert t, CPFVtx.mk.injEq, true_and]
    rw [hv]
    exact fix_smul_iff cs u z (ω t) (hlam0 t)
  · have hinj : Function.Injective vtx := by
      intro l l' h
      have h1 : -F16.simpleRoot l = -F16.simpleRoot l' := congrArg CPFVtx.root h
      have h2 : F16.simpleRoot l = F16.simpleRoot l' := neg_injective h1
      exact Finsupp.single_left_injective one_ne_zero h2
    rw [Finset.card_image_of_injective _ hinj]
    exact Finset.card_compl_add_card K

end WtApi

end F53
