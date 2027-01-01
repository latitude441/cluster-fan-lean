/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P6dihgen
public import Library.Steps.P6lfh34a
public import Library.Steps.P6lxr
public import Library.Steps.P6s5cr

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P6LKGEN

open F1 F16 P6V Classical

attribute [local instance] F16.CPFVtx.linearOrder

section Defs

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The link cycle `LK(D, z)` as an integral chain of `X` in degree `n - 1`. -/
noncomputable def linkChain (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ) (D : Finset (B →₀ ℝ)) (z : W) :
    F1.Chains (cpf cs χ) ((Fintype.card B : ℤ) - 1) :=
  fun s => LKc χ o D z s.1

/-- Generation. Every link chain is a cycle. The link cycles span the group of integral top cycles, and their classes span
the integral homology `H_(n-1)(X; ℤ)`. -/
def Generation (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ) : Prop :=
  let X := cpf cs χ
  let d : ℤ := (Fintype.card B : ℤ) - 1
  (∀ D ∈ clusters χ, ∀ z : W, F1.bd X d (d - 1) (linkChain χ o D z) = 0) ∧
    Submodule.span ℤ {x | ∃ D ∈ clusters χ, ∃ z : W, x = linkChain χ o D z} = LinearMap.ker (F1.bd X d (d - 1)) ∧
    Submodule.span ℤ {x : F1.homology X d | ∃ D ∈ clusters χ, ∃ (z : W) (c : LinearMap.ker (F1.bd X d (d - 1))),
      c.1 = linkChain χ o D z ∧ x = Submodule.Quotient.mk c} = ⊤

/-- The data of the printed order of the facets: `θ`, `η` strictly dominant, `z ↦ (z⁻¹ θ, η)` injective on `W`, and `rk` a
linear extension of the flip relation of the clusters. -/
def OrderData (χ : Bicolouring cs) (θ η : B →₀ ℝ) (rk : Finset (B →₀ ℝ) → ℕ) : Prop :=
  (∀ i : B, 0 < F16.CoxeterMatrix.geometricForm M θ (Finsupp.single i 1)) ∧
    (∀ i : B, 0 < F16.CoxeterMatrix.geometricForm M η (Finsupp.single i 1)) ∧
    Function.Injective (fun z : W =>
      F16.CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs z⁻¹ θ) η) ∧
    (∀ C ∈ clusters χ, ∀ C' ∈ clusters χ, rk C = rk C' → C = C') ∧
    (∀ C ∈ clusters χ, ∀ C' ∈ clusters χ, P6LF.flipLT χ C C' → rk C < rk C')

def LastOfLink (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ) (θ η : B →₀ ℝ) (rk : Finset (B →₀ ℝ) → ℕ)
    (C0 : Finset (B →₀ ℝ)) (z0 : W) (D : Finset (B →₀ ℝ)) (z : W) : Prop :=
  (LKc χ o D z (cfacet χ C0 z0) = 1 ∨ LKc χ o D z (cfacet χ C0 z0) = -1) ∧
    P6LF.IsLastFacet χ θ η rk (LKc χ o D z) C0 z0

/-- Leading facets: every last facet of a non-zero top cycle is the last facet of a link cycle, with coefficient `± 1`. -/
def LeadingFacets (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ) (θ η : B →₀ ℝ) (rk : Finset (B →₀ ℝ) → ℕ) : Prop :=
  ∀ (C0 : Finset (B →₀ ℝ)) (z0 : W), P6LF.IsLead χ θ η rk C0 z0 →
    ∃ D ∈ clusters χ, ∃ z : W, LastOfLink χ o θ η rk C0 z0 D z

/-- A basis of link cycles: choose, for each last facet of a non-zero top cycle, a link cycle with this last facet. Then each
top cycle has exactly one expression as an integral combination of the chosen link cycles. -/
def LinkBasis (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ) (θ η : B →₀ ℝ) (rk : Finset (B →₀ ℝ) → ℕ) : Prop :=
  letI : Fintype W := Fintype.ofFinite W
  ∀ Dz : Finset (B →₀ ℝ) → W → Finset (B →₀ ℝ) × W,
    (∀ C0 z0, P6LF.IsLead χ θ η rk C0 z0 →
      (Dz C0 z0).1 ∈ clusters χ ∧ LastOfLink χ o θ η rk C0 z0 (Dz C0 z0).1 (Dz C0 z0).2) →
    ∀ c : Finset (CPFVtx B) → ℤ,
      F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2) (fun s => c s.1) = 0 →
      ∃! k : Finset (B →₀ ℝ) → W → ℤ, (∀ C0 z0, ¬ P6LF.IsLead χ θ η rk C0 z0 → k C0 z0 = 0) ∧
        ∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
          c s = ∑ C0 ∈ clusters χ, ∑ z0 : W, k C0 z0 * LKc χ o (Dz C0 z0).1 (Dz C0 z0).2 s

/-- Theorem A: the values of the link map `Φ` are top cycles, its kernel is the group of coboundaries, it is onto the top
cycles, and `u S Φ = (-1)^n Φ u SR` for every `u`. -/
def TheoremA (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ) : Prop :=
  (∀ φ : Finset (CPFVtx B) → ℤ,
      F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2) (fun s => P6THAW.Phi χ o φ s.1) = 0) ∧
    (∀ φ : Finset (CPFVtx B) → ℤ,
      (∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1), P6THAW.Phi χ o φ s = 0) ↔
        ∃ ψ : Finset (CPFVtx B) → ℤ, ∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1), φ s = P6THAW.cob ψ s) ∧
    (∀ c : Finset (CPFVtx B) → ℤ,
      F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2) (fun s => c s.1) = 0 →
      ∃ φ : Finset (CPFVtx B) → ℤ, ∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1), c s = P6THAW.Phi χ o φ s) ∧
    (∀ (u : W) (φ φ' : Finset (CPFVtx B) → ℤ),
      (∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
        φ' (s.image (act cs u ∘ Fx χ F16.Refl.SR)) = P6THAW.vsign (act cs u ∘ Fx χ F16.Refl.SR) s * φ s) →
      ∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
        P6THAW.Phi χ o φ' (s.image (act cs u ∘ Fx χ F16.Refl.S)) =
          (-1) ^ Fintype.card B * (P6THAW.vsign (act cs u ∘ Fx χ F16.Refl.S) s * P6THAW.Phi χ o φ s))

end Defs

/-- For every finite irreducible Coxeter system of rank at least two and either colouring: all partner elements
exist and are unique; an orientation of the cluster sphere and the data of the printed order exist; and for every orientation
the link cycles generate, every last facet is the last facet of a link cycle, the chosen link cycles are a basis, and
Theorem A holds. No hypothesis on the type: `H_3`, `H_4` and `I_2(m)` are included. -/
def UNIT_P6LKGEN : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → 2 ≤ Fintype.card B → ∀ χ : Bicolouring cs,
      (∀ C ∈ clusters χ, ∀ D ∈ clusters χ, ∃! ρ : W, Partner χ C D ρ) ∧
      (∃ o : Finset (B →₀ ℝ) → ℤ, IsTopCycle χ o ∧ ∀ C ∈ clusters χ, o C = 1 ∨ o C = -1) ∧
      (∃ θ η rk, OrderData χ θ η rk) ∧
      ∀ o : Finset (B →₀ ℝ) → ℤ, IsTopCycle χ o → (∀ C ∈ clusters χ, o C = 1 ∨ o C = -1) →
        Generation χ o ∧
        (∀ θ η rk, OrderData χ θ η rk → LeadingFacets χ o θ η rk ∧ LinkBasis χ o θ η rk) ∧
        TheoremA χ o

end P6LKGEN

namespace HXP6LKGENAux

section Lifted

set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

open F1 F16 P6V Classical
open F1 P6V P6L43B
open private shellable_boundary_exact dual_link_kernel phi_cycle phi_congr from Library.Steps.P6thaw
open private coefficient coefficient_cycle coefficient_unit from Library.Steps.P6ori
open private invSign invSign_sq invSign_congr image_erase_of_injOn invSign_erase invSign_comp vtx_inj cfacet_card cluster_iff cpf_iff cfacet_mem_top top_cfacet cfacet_inj act_cfacet act_vertex_injective osign_act lk_sheet exists_erase ridge_labels ridge_clusters ridge_opposite ridge_reflection cfacet_subset ridge_sheets fx_injOn fx_top fx_invol_face deg_sq deg_mul fx_orientation joined_reflect_iff from Library.Steps.P6l43b
open P6DOM P6LF HXP6DOMAux
open private extend_face cluster_labels column_data terminal_iff exists_g g_unique zero_pairing_for_compat wall_at_label root_exchange wall_root_ne sum_pairing cluster_expansion single_wall_pair coeff_wall_pair terminal_weight compat_of_near support_at_clusters exchange_labels wall_symm supports_diff across_for_face K_wall incoming_at_nonK from Library.Steps.P6dom
open private linkCoeff_at_facet linkCoeff_unit cluster_iff_full_face lastFacet_wall_pairing_neg later_of_coord_le lpt_eq_fan_point partner_fixes_common_label wall_off_label_unique SheetCharts SheetCharts.coord SheetCharts.partner SheetCharts.paired SheetCharts.expand exists_sheetCharts signedCoord coveredCharts covered_parity_across base_chart_expand exists_orbit_with_negative_coordinates sum_budget_lower_bound rank_lt_of_flip_chain from Library.Steps.P6lfh34a
open private col_lt_order from Library.Steps.P6bnd
open private exists_unit_simple_pairings exists_generic_pair exists_flip_rank from Library.Steps.P6lxr
open private span_of_unit_last topFace_eq_cfacet from Library.Steps.P6s5cr
open private phi_onto from Library.Steps.P6thaw

attribute [local instance] F16.CPFVtx.linearOrder P6V.rootOrder

variable {I W : Type} [Fintype I] [Group W] [Finite W] {M : CoxeterMatrix I} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

private theorem supportFormula (hirr : IsIrreducible M) (a : I →₀ ℝ) (ha : a ∈ aPos cs)
    (b : I →₀ ℝ) (hb : b ∈ aPos cs) :
    beta χ a b = F16.CoxeterMatrix.geometricForm M (lpt χ a) (lpt χ b) +
      (if SUP1.Terminal χ a then 0 else max 0 (-(F16.CoxeterMatrix.geometricForm M (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) a) (lpt χ b)))) := by
  let hlevels := F72.Rot.levelsL1_of cs hirr χ
  have column_data (d : I →₀ ℝ) (hd : d ∈ F16.aPos cs) :
      P6V.col χ d ≤ χ.order + 1 ∧ d ∈ F16.lev χ (P6V.col χ d) := by
    obtain ⟨k, ⟨hk, hdk⟩, _⟩ := hlevels.2.1 d hd
    exact ⟨(Nat.sInf_le (s := {j : ℕ | d ∈ F16.lev χ j}) hdk).trans hk,
      Nat.sInf_mem (s := {j : ℕ | d ∈ F16.lev χ j}) ⟨k, hdk⟩⟩
  obtain ⟨hA, hlevA⟩ := column_data a ha
  obtain ⟨hB, hlevB⟩ := column_data b hb
  have hterm : SUP1.Terminal χ a ↔ χ.order ≤ P6V.col χ a := by
    obtain ⟨hwhite, hblack⟩ := F44.top_levels cs χ hlevels
    constructor
    · rintro (hw | hk)
      · have hm : a ∈ F16.lev χ χ.order := by rwa [hwhite]
        exact (F72.Lev.lev_unique cs hirr χ hm hlevA (Nat.le_succ _) hA).le
      · have hm : a ∈ F16.lev χ (χ.order + 1) := by rwa [hblack]
        have he := F72.Lev.lev_unique cs hirr χ hm hlevA le_rfl hA
        omega
    · intro h
      rcases (show P6V.col χ a = χ.order ∨ P6V.col χ a = χ.order + 1 by omega) with he | he
      · exact Or.inl (by rwa [he, hwhite] at hlevA)
      · exact Or.inr (by rwa [he, hblack] at hlevA)
  by_cases ht : SUP1.Terminal χ a
  · have h := hterm.mp ht
    have hnear : ¬ P6V.col χ a + 2 ≤ P6V.col χ b := by omega
    simp only [P6V.beta, ite_eq_right hnear, ite_eq_left ht, add_zero]
  have hlt : P6V.col χ a < χ.order := Nat.lt_of_not_ge (fun h => ht (hterm.mpr h))
  have hpair : F16.CoxeterMatrix.geometricForm M
      (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) a) (P6V.lpt χ b) =
      F16.CoxeterMatrix.geometricForm M (F16.xv χ b) a :=
    (F16.Glue.geometricForm_geometricRepresentation cs (χ.prod false) a (F16.xv χ b)).trans
      (F16.Glue.geometricForm_comm a (F16.xv χ b))
  have hsign := HXSUP1Aux.pairing_sign hirr hlevA hlevB hlt hB
  by_cases hfar : P6V.col χ a + 2 ≤ P6V.col χ b
  · have hs := hsign.2 (by omega)
    have hr : P6V.lpt χ (F16.Rphi χ a) = P6V.lpt χ a -
        F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) a := by
      have hdiff := congrArg (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false))
        (F44.Bridge.xv_sub cs χ a)
      rw [map_sub] at hdiff
      simp only [P6V.lpt, F48.Levels.Rphi_eq_of_mem_lev cs χ hlevels (by omega) hlevA, F44.Orth.xv_cox]
      rw [← hdiff]
      abel
    rw [P6V.beta, ite_eq_left hfar, ite_eq_right ht, hr, map_sub, LinearMap.sub_apply,
      hpair, max_eq_right (neg_nonneg.mpr hs), sub_eq_add_neg]
  · have hs := hsign.1 (by omega)
    simp only [P6V.beta, ite_eq_right hfar, ite_eq_right ht, hpair, max_eq_left (neg_nonpos.mpr hs), add_zero]

private theorem coordinateBounds (hirr : IsIrreducible M) (C : Finset (I →₀ ℝ)) (hC : C ∈ clusters χ)
    (a : I →₀ ℝ) (ha : a ∈ aPos cs)
    (hwhite : ¬ ∃ i, χ.colour i = false ∧ a = simpleRoot i)
    (hblack : ¬ ∃ i, χ.colour i = true ∧ a = -simpleRoot i)
    (g : I →₀ ℝ) (hg : ∀ b ∈ C, F16.CoxeterMatrix.geometricForm M (lpt χ b) g = beta χ a b) (j : I) :
    0 ≤ (lpt χ a - g) j ∧ (lpt χ a - g) j ≤ (lpt χ a - lpt χ (Rphi χ a)) j := by
  obtain ⟨hp, hal⟩ := HXT41.levIdx_spec cs hirr χ ha
  exact HXP6BNDAux.coordinate_bounds hirr hC hal (col_lt_order hirr hp hal hwhite hblack) hg j

private theorem gramBounds (hirr : IsIrreducible M) (C : Finset (I →₀ ℝ)) (hC : C ∈ clusters χ)
    (a : I →₀ ℝ) (ha : a ∈ aPos cs) (b : I →₀ ℝ) (hb : b ∈ aPos cs)
    (hgap : col χ a + 2 ≤ col χ b) (hh : col χ b ≤ col χ a + χ.order)
    (g g' : I →₀ ℝ) (hg : ∀ c ∈ C, F16.CoxeterMatrix.geometricForm M (lpt χ c) g = beta χ a c)
    (hg' : ∀ c ∈ C, F16.CoxeterMatrix.geometricForm M (lpt χ c) g' = beta χ b c) :
    F16.CoxeterMatrix.geometricForm M (lpt χ a) (lpt χ b) ≤ F16.CoxeterMatrix.geometricForm M g g' ∧
      F16.CoxeterMatrix.geometricForm M g g' ≤ F16.CoxeterMatrix.geometricForm M (lpt χ (Rphi χ a)) (lpt χ b) :=
  HXP6GRAMAux.gram_bounds cs χ hirr hC ha hb hgap hh hg hg'

private theorem sub_pairing (hirr : IsIrreducible M)
    {C : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) {a g : (I →₀ ℝ)} (ha : a ∈ aPos cs)
    (hg : IsG χ C a g) {b : (I →₀ ℝ)} (hb : b ∈ C) :
    (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) a - g) ((P6V.lpt χ) b) =
      if SUP1.Terminal χ a then 0 else min 0 ((F16.CoxeterMatrix.geometricForm M) (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) a) ((P6V.lpt χ) b)) := by
  classical
  have h := supportFormula (χ := χ) hirr a ha b (cluster_labels hC hb)
  rw [map_sub, LinearMap.sub_apply, Glue.geometricForm_comm g, hg b hb, h]
  by_cases ht : SUP1.Terminal χ a
  · simp [ht]
  · simp only [ite_eq_right ht]
    by_cases hp : 0 ≤ (F16.CoxeterMatrix.geometricForm M) (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) a) ((P6V.lpt χ) b)
    · rw [max_eq_left (neg_nonpos.mpr hp), min_eq_left hp]
      ring
    · have hn := le_of_not_ge hp
      rw [max_eq_right (neg_nonneg.mpr hn), min_eq_right hn]
      ring

private theorem g_le_label (hirr : IsIrreducible M)
    {C : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) {a g : (I →₀ ℝ)} (ha : a ∈ aPos cs)
    (hg : IsG χ C a g) (i : I) : g i ≤ (P6V.lpt χ) a i := by
  by_cases ht : SUP1.Terminal χ a
  · have he : (P6V.lpt χ) a - g = 0 := by
      apply HXP6S3Aux.eq_of_cluster_pairings hirr hC
      intro b hb
      rw [sub_pairing hirr hC ha hg hb, ite_eq_left ht, map_zero, LinearMap.zero_apply]
    rw [sub_eq_zero.mp he]
  · have h := coordinateBounds hirr C hC a ha
      (fun hw => ht (Or.inl hw)) (fun hb => ht (Or.inr hb)) g hg i
    exact sub_nonneg.mp h.1

private theorem g_eq_label_of_mem (hirr : IsIrreducible M)
    {C : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) {a g : (I →₀ ℝ)} (ha : a ∈ C) (hg : IsG χ C a g) :
    g = (P6V.lpt χ) a := by
  have hapos := cluster_labels hC ha
  symm
  apply sub_eq_zero.mp
  apply HXP6S3Aux.eq_of_cluster_pairings hirr hC
  intro b hb
  rw [sub_pairing hirr hC hapos hg hb, map_zero, LinearMap.zero_apply]
  by_cases ht : SUP1.Terminal χ a
  · simp [ht]
  rw [ite_eq_right ht, min_eq_left_iff]
  obtain ⟨hq, hbl⟩ := column_data hirr (cluster_labels hC hb)
  obtain ⟨_, hal⟩ := column_data hirr hapos
  by_cases hnear : col χ b ≤ col χ a + 1
  · rw [lpt, Glue.geometricForm_geometricRepresentation, Glue.geometricForm_comm a]
    exact (HXSUP1Aux.pairing_sign hirr hal hbl (Nat.lt_of_not_ge ((terminal_iff hirr hapos).not.mp ht)) hq).1 hnear
  · exact (zero_pairing_for_compat hirr hapos (cluster_labels hC hb) (by omega)
      (((F16.CpfApi.mem_gammaC_iff χ C).mp (HXP6S3Aux.mem_clusters_iff.mp hC).1).2
        a ha b hb (by intro he; subst b; omega))).ge

private theorem partner_eq_one_of_fixed_K (hirr : IsIrreducible M)
    {C D : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) {w : W}
    (hw : Partner χ C D w)
    (hfix : ∀ k ∈ Kset χ D, ∀ g : (I →₀ ℝ), IsG χ C k g → (P6V.lpt χ) k - g = 0) :
    w = 1 := by
  -- A dominant vector has strictly negative cluster coordinates outside K.
  obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights cs
  let θ : (I →₀ ℝ) := ∑ i, ω i
  have hθ (v : (I →₀ ℝ)) : (F16.CoxeterMatrix.geometricForm M) v θ = ∑ i, v i := by
    simp only [θ, map_sum, F44.Orth.form_weight hω]
  obtain ⟨c, hc⟩ := cluster_expansion hirr hD θ
  have hneg {b : (I →₀ ℝ)} (hb : b ∈ D) (hbK : b ∉ Kset χ D) : c b < 0 := by
    obtain ⟨E, hE, r, hr, hoff⟩ := wall_at_label hD hb
    have hbE := (Finset.mem_sdiff.mp (hoff.symm ▸ Finset.mem_singleton_self b)).2
    have hnr : (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) b) < 0 := by
      apply lt_of_le_of_ne _ (single_wall_pair hirr hD hr hoff)
      exact le_of_not_gt fun h => hbK (Finset.mem_filter.mpr ⟨hb, E, hE, r, hr, hbE, h⟩)
    obtain ⟨i, hi⟩ := wall_root_ne hr.2.2.1
    have hpos : 0 < (F16.CoxeterMatrix.geometricForm M) r θ := by
      rw [hθ]
      exact Finset.sum_pos' (fun j _ => hr.2.2.1.2 j) ⟨i, Finset.mem_univ _, hi⟩
    rw [coeff_wall_pair hr hoff c θ hc] at hpos
    exact neg_of_mul_pos_left hpos hnr.le
  have hfixed {b : (I →₀ ℝ)} (hb : b ∈ D) (hbK : b ∈ Kset χ D) : F16.CoxeterSystem.geometricRepresentation cs w ((P6V.lpt χ) b) = (P6V.lpt χ) b :=
    (sub_eq_zero.mp (hfix b hbK _ (fun a ha => hw a ha b hb))).symm
  have hd (i : I) : (F16.CoxeterSystem.geometricRepresentation cs w θ - θ) i =
      ∑ b ∈ D, c b * (F16.CoxeterSystem.geometricRepresentation cs w ((P6V.lpt χ) b) i - (P6V.lpt χ) b i) := by
    have he := congrArg (F16.CoxeterSystem.geometricRepresentation cs w) hc
    simp only [map_sum, map_smul] at he
    rw [Finsupp.sub_apply, he, hc, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply,
      ← Finset.sum_sub_distrib]
    simp only [Finsupp.smul_apply, smul_eq_mul, mul_sub]
  have hterm {b : (I →₀ ℝ)} (hb : b ∈ D) (i : I) : 0 ≤ c b * (F16.CoxeterSystem.geometricRepresentation cs w ((P6V.lpt χ) b) i - (P6V.lpt χ) b i) := by
    by_cases hbK : b ∈ Kset χ D
    · rw [hfixed hb hbK, sub_self, mul_zero]
    · exact mul_nonneg_of_nonpos_of_nonpos (hneg hb hbK).le
        (sub_nonpos.mpr (g_le_label hirr hC (cluster_labels hD hb) (fun a ha => hw a ha b hb) i))
  have hd0 : F16.CoxeterSystem.geometricRepresentation cs w θ - θ = 0 := by
    by_contra hn
    have hnonneg (i : I) : 0 ≤ (F16.CoxeterSystem.geometricRepresentation cs w θ - θ) i := by
      rw [hd]
      exact Finset.sum_nonneg fun b hb => hterm hb i
    have hn' : ∃ i, 0 < (F16.CoxeterSystem.geometricRepresentation cs w θ - θ) i := by
      by_contra! h
      exact hn (Finsupp.ext fun i => le_antisymm (h i) (hnonneg i))
    have hp : 0 < (F16.CoxeterMatrix.geometricForm M) (F16.CoxeterSystem.geometricRepresentation cs w θ - θ) θ := by
      rw [hθ]
      obtain ⟨i, hi⟩ := hn'
      exact Finset.sum_pos' (fun j _ => hnonneg j) ⟨i, Finset.mem_univ _, hi⟩
    have hsq := Glue.geometricForm_pos cs _ hn
    have hnorm := Glue.geometricForm_geometricRepresentation cs w θ θ
    rw [map_sub, LinearMap.sub_apply] at hp
    simp only [map_sub, LinearMap.sub_apply, Glue.geometricForm_comm θ (F16.CoxeterSystem.geometricRepresentation cs w θ)] at hsq
    linarith
  apply HXP6JUAux.eq_of_action_on_cluster hirr hD
  intro b hb
  rw [Glue.geometricRepresentation_one_apply]
  by_cases hbK : b ∈ Kset χ D
  · exact hfixed hb hbK
  · ext i
    have hs := hd i
    rw [hd0, Finsupp.zero_apply] at hs
    have ht := Finset.single_le_sum (f := fun v => c v * (F16.CoxeterSystem.geometricRepresentation cs w ((P6V.lpt χ) v) i - (P6V.lpt χ) v i))
      (fun v hv => hterm hv i) hb
    rw [← hs] at ht
    exact sub_eq_zero.mp ((mul_eq_zero.mp (le_antisymm ht (hterm hb i))).resolve_left (hneg hb hbK).ne)

private theorem compat_of_equal_beta (hirr : IsIrreducible M)
 {a b : (I →₀ ℝ)} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (hne : a ≠ b)
    (hle : col χ a ≤ col χ b) (he : beta χ a b = (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) a) ((P6V.lpt χ) b)) : Compat χ a b := by
  by_cases hclose : col χ b ≤ col χ a + 1
  · exact compat_of_near hirr ha hb hne hle hclose
  obtain ⟨_, hal⟩ := column_data (χ := χ) hirr ha
  obtain ⟨hq, hbl⟩ := column_data (χ := χ) hirr hb
  have hlt : col χ a < χ.order := by omega
  have ht : ¬ SUP1.Terminal χ a := fun h => (not_le_of_gt hlt) ((terminal_iff hirr ha).mp h)
  have hc := supportFormula (χ := χ) hirr a ha b hb
  rw [he, ite_eq_right ht] at hc
  have hh : (F16.CoxeterMatrix.geometricForm M) (xv χ b) a = (F16.CoxeterMatrix.geometricForm M) (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) a) ((P6V.lpt χ) b) := by
    rw [lpt, Glue.geometricForm_geometricRepresentation, Glue.geometricForm_comm a]
  have hn := (HXSUP1Aux.pairing_sign hirr hal hbl hlt hq).2 (by omega)
  apply (F48.EdgeAux.compat_iff_form cs χ (F72.Rot.levelsL1_of cs hirr χ)
    (F49.compat_c1 cs χ) hle hq hal hbl).mpr
  rw [← hh, max_eq_right (neg_nonneg.mpr hn)] at hc
  linarith

private theorem gram_lower_of_order (hirr : IsIrreducible M)
    {C : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) {a b g h : (I →₀ ℝ)} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs)
    (hne : a ≠ b) (hle : col χ a ≤ col χ b) (hg : IsG χ C a g) (hh : IsG χ C b h) :
    (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) a) ((P6V.lpt χ) b) ≤ (F16.CoxeterMatrix.geometricForm M) g h := by
  by_cases ht : SUP1.Terminal χ b
  · have he : (P6V.lpt χ) b - h = 0 := by
      apply HXP6S3Aux.eq_of_cluster_pairings hirr hC
      intro d hd
      rw [sub_pairing hirr hC hb hh hd, ite_eq_left ht, map_zero, LinearMap.zero_apply]
    obtain ⟨i, hi⟩ := terminal_weight ht
    rw [← sub_eq_zero.mp he, hi, hi]
    have hle' := g_le_label hirr hC ha hg i
    linarith
  by_cases hnear : col χ b ≤ col χ a + 1
  · have hac := compat_of_near hirr ha hb hne hle hnear
    have hface : ({a, b} : Finset (I →₀ ℝ)) ∈ gammaC χ := by
      apply (F16.CpfApi.mem_gammaC_iff χ _).mpr
      constructor
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ha
        · exact hb
      · intro x hx y hy hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact (hxy (hx.trans hy.symm)).elim
        · simpa [hx, hy] using hac
        · simpa [hx, hy] using ((F49.compat_c1 cs χ).1 a ha b hb).mp hac
        · exact (hxy (hx.trans hy.symm)).elim
    obtain ⟨D, hD, hsub⟩ := extend_face hface
    obtain ⟨w, hw⟩ := HXP6S3Aux.partner_exists hirr hC hD
    rw [g_unique hirr hC hg (fun d hd => hw d hd a (hsub (by simp))),
      g_unique hirr hC hh (fun d hd => hw d hd b (hsub (by simp))),
      Glue.geometricForm_geometricRepresentation]
  · have hlt : col χ b < χ.order := Nat.lt_of_not_ge
      (fun hb' => ht ((terminal_iff hirr hb).mpr hb'))
    exact (gramBounds hirr C hC a ha b hb (by omega) (by omega) g h hg hh).1

private theorem gram_lower (hirr : IsIrreducible M)
    {C : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) {a b g h : (I →₀ ℝ)} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs)
    (hne : a ≠ b) (hg : IsG χ C a g) (hh : IsG χ C b h) :
    (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) a) ((P6V.lpt χ) b) ≤ (F16.CoxeterMatrix.geometricForm M) g h := by
  rcases le_total (col χ a) (col χ b) with hle | hle
  · exact gram_lower_of_order hirr hC ha hb hne hle hg hh
  · rw [Glue.geometricForm_comm ((P6V.lpt χ) a), Glue.geometricForm_comm g]
    exact gram_lower_of_order hirr hC hb ha hne.symm hle hh hg

private theorem stays_on_wrong_side (hirr : IsIrreducible M)
    {C D E : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) (hE : E ∈ clusters χ)
    {r : (I →₀ ℝ)} (hw : IsWall χ C D r) (hu : Partner χ C E 1) {b : (I →₀ ℝ)} (hb : b ∈ E)
    (hneg : (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) b) < 0) : Partner χ D E 1 := by
  obtain ⟨v, hv⟩ := HXP6S3Aux.partner_exists hirr hD hE
  rcases HXP6S3Aux.partners_across_wall hirr hC hE hw hu hv with he | hr
  · exact he ▸ hv
  · have hr' : IsRootReflection cs r v := by simpa using hr
    obtain ⟨i, hi⟩ := wall_root_ne hw.2.2.1
    have hle := g_le_label hirr hD (cluster_labels hE hb) (fun a ha => hv a ha b hb) i
    rw [root_exchange hr', Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at hle
    nlinarith [mul_neg_of_neg_of_pos hneg hi]

private theorem identity_partner_self (hirr : IsIrreducible M)
    {C : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) : Partner χ C C 1 := by
  obtain ⟨w, hw⟩ := HXP6S3Aux.partner_exists hirr hC hC
  intro b hb a ha
  have he := g_eq_label_of_mem hirr hC ha (fun d hd => hw d hd a ha)
  rw [Glue.geometricRepresentation_one_apply, ← he]
  exact hw b hb a ha

private theorem crossing_changes_outgoing (hirr : IsIrreducible M)
    {C D : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ)
    {a r : (I →₀ ℝ)} (hr : IsWall χ C D r) (ha : C \ D = {a})
    (hbN : ∀ b ∈ D \ C, (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) b) < 0) :
    IsG χ D a ((P6V.lpt χ) a - (2 * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) a)) • r) := by
  obtain ⟨b, hb, hnc⟩ := exchange_labels hC hD hr ha
  have ha' := Finset.mem_sdiff.mp (ha.symm ▸ Finset.mem_singleton_self a)
  have hb' := Finset.mem_sdiff.mp (hb.symm ▸ Finset.mem_singleton_self b)
  have hne : a ≠ b := fun he => ha'.2 (he ▸ hb'.1)
  have hstay := stays_on_wrong_side hirr hD hC hD (wall_symm hC hD hr)
    (identity_partner_self hirr hD) hb'.1 (hbN b (hb.symm ▸ Finset.mem_singleton_self b))
  obtain ⟨w, hw⟩ := HXP6S3Aux.partner_exists hirr hD hC
  rcases HXP6S3Aux.partners_across_wall hirr hC hC hr (identity_partner_self hirr hC) hw with h | h
  · exfalso
    apply hnc
    rcases le_total (col χ a) (col χ b) with hc | hc
    · apply compat_of_equal_beta hirr (cluster_labels hC ha'.1) (cluster_labels hD hb'.1) hne hc
      have hh := hw b hb'.1 a ha'.1
      rw [h, Glue.geometricRepresentation_one_apply, Glue.geometricForm_comm] at hh
      exact hh.symm
    · apply ((F49.compat_c1 cs χ).1 b (cluster_labels hD hb'.1) a (cluster_labels hC ha'.1)).mp
      apply compat_of_equal_beta hirr (cluster_labels hD hb'.1) (cluster_labels hC ha'.1) hne.symm hc
      have hh := hstay a ha'.1 b hb'.1
      rw [Glue.geometricRepresentation_one_apply, Glue.geometricForm_comm] at hh
      exact hh.symm
  · have h' : IsRootReflection cs r w := by simpa using h
    intro d hd
    rw [← root_exchange h']
    exact hw d hd a ha'.1

private theorem negative_wall_on_fixed (hirr : IsIrreducible M)
    {p : Finset (I →₀ ℝ) → (I →₀ ℝ)} {s : (I →₀ ℝ) → ℝ}
    (hs : ∀ C ∈ clusters χ, ∀ b ∈ aPos cs,
      (b ∈ C → (F16.CoxeterMatrix.geometricForm M) (p C) ((P6V.lpt χ) b) = s b) ∧ (b ∉ C → (F16.CoxeterMatrix.geometricForm M) (p C) ((P6V.lpt χ) b) < s b))
    {C D E : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) (hE : E ∈ clusters χ)
    {a r : (I →₀ ℝ)} (hr : IsWall χ C D r) (ha : C \ D = {a}) (hn : (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) a) < 0)
    (hfix : Partner χ C E 1) :
    ∀ b ∈ E, (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) b) ≤ 0 := by
  obtain ⟨b, hb, _⟩ := exchange_labels hC hD hr ha
  obtain ⟨hbD, hbC⟩ := Finset.mem_sdiff.mp (hb.symm ▸ Finset.mem_singleton_self b)
  obtain ⟨t, ht, hta⟩ := supports_diff hirr hs hC hD hr ha
  have htN : t < 0 := neg_of_mul_pos_left hta hn.le
  have htb : t * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) b) < 0 := by
    have hp : (F16.CoxeterMatrix.geometricForm M) (p C - p D) ((P6V.lpt χ) b) < 0 := by
      rw [map_sub, LinearMap.sub_apply, (hs D hD b (cluster_labels hD hbD)).1 hbD]
      exact sub_neg.mpr ((hs C hC b (cluster_labels hD hbD)).2 hbC)
    simpa only [ht, map_smul, LinearMap.smul_apply, smul_eq_mul] using hp
  have hbP : 0 < (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) b) := pos_of_mul_neg_right htb htN.le
  have hg := crossing_changes_outgoing hirr hD hC (wall_symm hC hD hr) hb
    (fun d hd => (Finset.mem_singleton.mp (ha ▸ hd)).symm ▸ hn)
  intro d hd
  have hdG : IsG χ C d ((P6V.lpt χ) d) := fun x hx => by
    simpa only [Glue.geometricRepresentation_one_apply] using hfix x hx d hd
  have hdb : d ≠ b := by
    rintro rfl
    have he := g_unique hirr hC hdG hg
    obtain ⟨i, hi⟩ := wall_root_ne hr.2.2.1
    have hei := congrArg (fun v : (I →₀ ℝ) => v i) he
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at hei
    nlinarith [mul_pos hbP hi]
  have hgL := gram_lower hirr hC (cluster_labels hE hd) (cluster_labels hD hbD) hdb hdG hg
  rw [map_sub, map_smul, smul_eq_mul, Glue.geometricForm_comm ((P6V.lpt χ) d) r] at hgL
  exact nonpos_of_mul_nonpos_right
    (show (2 * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) b)) * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) d) ≤ 0 by linarith only [hgL]) (by positivity)

private theorem upward_to_fixed (hirr : IsIrreducible M)
    {p : Finset (I →₀ ℝ) → (I →₀ ℝ)} {s : (I →₀ ℝ) → ℝ}
    (hs : ∀ C ∈ clusters χ, ∀ b ∈ aPos cs,
      (b ∈ C → (F16.CoxeterMatrix.geometricForm M) (p C) ((P6V.lpt χ) b) = s b) ∧ (b ∉ C → (F16.CoxeterMatrix.geometricForm M) (p C) ((P6V.lpt χ) b) < s b))
    {C E : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (hE : E ∈ clusters χ)
    (hne : C ≠ E) (hfix : Partner χ C E 1) :
    ∃ D ∈ clusters χ, P6LF.flipLT χ C D ∧ Partner χ D E 1 ∧
      ∑ i, p D i < ∑ i, p C i := by
  have hnot : ¬ E ⊆ C := fun h => hne (Finset.eq_of_subset_of_card_le h
    (by rw [HXP6S3Aux.card_of_mem_clusters hC, HXP6S3Aux.card_of_mem_clusters hE])).symm
  obtain ⟨b, hbE, hbC⟩ := Finset.not_subset.mp hnot
  obtain ⟨c, hc⟩ := cluster_expansion hirr hC ((P6V.lpt χ) b)
  have hnegs : ∃ a ∈ C, c a < 0 := by
    by_contra! hn
    have hl : (F16.CoxeterMatrix.geometricForm M) (p E - p C) ((P6V.lpt χ) b) ≤ 0 := by
      rw [hc, sum_pairing]
      apply Finset.sum_nonpos
      intro d hd
      apply mul_nonpos_of_nonneg_of_nonpos (hn d hd)
      rw [map_sub, LinearMap.sub_apply, (hs C hC d (cluster_labels hC hd)).1 hd]
      by_cases hdE : d ∈ E
      · rw [(hs E hE d (cluster_labels hC hd)).1 hdE, sub_self]
      · exact (sub_neg.mpr ((hs E hE d (cluster_labels hC hd)).2 hdE)).le
    rw [map_sub, LinearMap.sub_apply, (hs E hE b (cluster_labels hE hbE)).1 hbE] at hl
    exact (not_lt_of_ge (sub_nonpos.mp hl) ((hs C hC b (cluster_labels hE hbE)).2 hbC))
  obtain ⟨a, ha, hca⟩ := hnegs
  obtain ⟨D, hD, r, hr, hoff⟩ := wall_at_label hC ha
  have hpair := coeff_wall_pair hr hoff c ((P6V.lpt χ) b) hc
  have haP : 0 < (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) a) := by
    rcases lt_or_gt_of_ne (single_wall_pair hirr hC hr hoff) with hn | hp
    · have h := negative_wall_on_fixed hirr hs hC hD hE hr hoff hn hfix b hbE
      rw [hpair] at h
      exact (not_lt_of_ge h (mul_pos_of_neg_of_neg hca hn)).elim
    · exact hp
  have hbN : (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) b) < 0 := hpair ▸ mul_neg_of_neg_of_pos hca haP
  obtain ⟨t, ht, hta⟩ := supports_diff hirr hs hC hD hr hoff
  have htP := pos_of_mul_pos_left hta haP.le
  refine ⟨D, hD, ⟨r, hr, fun d hd => (Finset.mem_singleton.mp (hoff ▸ hd)).symm ▸ haP⟩,
    stays_on_wrong_side hirr hC hD hE hr hfix hbE hbN, ?_⟩
  have hs' : ∑ i, (p C - p D) i = ∑ i, t * r i := by
    rw [ht]
    simp only [Finsupp.smul_apply, smul_eq_mul]
  simp only [Finsupp.sub_apply, Finset.sum_sub_distrib] at hs'
  have hpos : 0 < ∑ i, t * r i := by
    obtain ⟨i, hi⟩ := wall_root_ne hr.2.2.1
    exact Finset.sum_pos' (fun i _ => mul_nonneg htP.le (hr.2.2.1.2 i))
      ⟨i, Finset.mem_univ _, mul_pos htP hi⟩
  linarith

private theorem order (hirr : IsIrreducible M) :
    ∀ E ∈ clusters χ, ∀ C ∈ clusters χ,
      (∀ k ∈ Kset χ E, ∀ g : (I →₀ ℝ), IsG χ C k g → lpt χ k - g = 0) →
        C = E ∨ Relation.TransGen
          (fun X Y => X ∈ clusters χ ∧ Y ∈ clusters χ ∧ P6LF.flipLT χ X Y) C E := by
  classical
  intro E hE C hC hK
  obtain ⟨w, hw⟩ := HXP6S3Aux.partner_exists hirr hC hE
  have he := partner_eq_one_of_fixed_K hirr hC hE hw hK
  rw [he] at hw
  let R := fun X Y : Finset (I →₀ ℝ) => X ∈ clusters χ ∧ Y ∈ clusters χ ∧ P6LF.flipLT χ X Y
  obtain ⟨p, s, hs⟩ := support_at_clusters hirr χ
  let U := (clusters χ).filter (fun D => Relation.ReflTransGen R C D ∧ Partner χ D E 1)
  have hCU : C ∈ U := Finset.mem_filter.mpr ⟨hC, Relation.ReflTransGen.refl, hw⟩
  obtain ⟨X, hX, hmin⟩ := Finset.exists_min_image U (fun X => ∑ i, p X i) ⟨C, hCU⟩
  obtain ⟨hXC, hpath, hfix⟩ := Finset.mem_filter.mp hX
  have hXE : X = E := by
    by_contra hne
    obtain ⟨D, hD, hflip, hDfix, hlt⟩ := upward_to_fixed hirr hs hXC hE hne hfix
    have hDU : D ∈ U := Finset.mem_filter.mpr ⟨hD, hpath.tail ⟨hXC, hD, hflip⟩, hDfix⟩
    exact (not_lt_of_ge (hmin D hDU)) hlt
  subst X
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hpath with heq | htrans
  · exact Or.inl heq.symm
  · exact Or.inr htrans

private theorem support_pairing (hirr : IsIrreducible M)
    {C : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) {a b g : (I →₀ ℝ)} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs)
    (hg : IsG χ C a g) : (F16.CoxeterMatrix.geometricForm M) g ((P6V.lpt χ) b) ≤ beta χ a b := by
  by_cases ht : SUP1.Terminal χ a
  · have he : (P6V.lpt χ) a - g = 0 := by
      apply HXP6S3Aux.eq_of_cluster_pairings hirr hC
      intro d hd
      rw [sub_pairing hirr hC ha hg hd, ite_eq_left ht, map_zero, LinearMap.zero_apply]
    rw [← sub_eq_zero.mp he, supportFormula (χ := χ) hirr a ha b hb, ite_eq_left ht, add_zero]
  let Q : F18.CoxFactor :=
    @F18.CoxFactor.mk I inferInstance inferInstance M W inferInstance inferInstance cs χ hirr
  let r := F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) a
  have hr : r ∈ roots cs := Glue.geometricRepresentation_mem_roots cs _
    (F44.Vert.mem_roots_of_mem_aPos cs ha)
  have hcl : HXRF.IsCluster Q C := (HXP6S3Aux.mem_clusters_iff.mp hC)
  have hcharts : HXRF.U09pAux.ClusterInterpolation Q := by
    intro E hE f
    have hEc : E ∈ clusters χ := HXP6S3Aux.mem_clusters_iff.mpr hE
    have hbase := HXP6JUAux.lpt_linearIndependent_of_face hirr hE.1
    let bas : Module.Basis E ℝ (I →₀ ℝ) :=
      Module.Basis.mk hbase (HXP6JUAux.span_lpt_of_cluster hirr hEc).ge
    refine ⟨bas.constr ℝ (fun d => f d), fun d hd => ?_⟩
    change bas.constr ℝ (fun d : E => f d) ((P6V.lpt χ) d) = f d
    rw [← show bas ⟨d, hd⟩ = (P6V.lpt χ) d from Module.Basis.mk_apply _ _ _, Module.Basis.constr_basis]
  obtain ⟨l, hl, hle⟩ := HXRF.U09pAux.supporting_forms Q (HXRF.unitProof_ConvAll Q)
    (R := {r}) (fun d hd => (Finset.mem_singleton.mp hd).symm ▸ hr) hcharts
    (HXRF.U09pAux.directedGalleries Q) C hcl
  have hform (d : (I →₀ ℝ)) : HXRF.U09pAux.rayCost Q {r} d = |(F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) d)| := by
    simp only [HXRF.U09pAux.rayCost, Finset.sum_singleton]
    exact congrArg abs (Glue.geometricForm_comm _ _)
  have habs (v : ℝ) : 2 * max 0 (-v) + v = |v| := by
    rcases le_total 0 v with hp | hn
    · rw [max_eq_left (neg_nonpos.mpr hp), abs_of_nonneg hp]
      ring
    · rw [max_eq_right (neg_nonneg.mpr hn), abs_of_nonpos hn]
      ring
  let m := (2 : ℝ) • ((F16.CoxeterMatrix.geometricForm M) g - (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) a)) + (F16.CoxeterMatrix.geometricForm M) r
  have hm : m = l := by
    apply LinearMap.ext_on_range (HXP6JUAux.span_lpt_of_cluster hirr hC)
    intro d
    have he := hg d.val d.property
    rw [supportFormula (χ := χ) hirr a ha d.val (cluster_labels hC d.property),
      ite_eq_right ht] at he
    have hh := hl d.val d.property
    change l ((P6V.lpt χ) d.val) = _ at hh
    rw [hform] at hh
    simp only [m, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [Glue.geometricForm_comm g, he, hh]
    change 2 * ((F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) a) ((P6V.lpt χ) d.val) + max 0 (-(F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) d.val)) - (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) a) ((P6V.lpt χ) d.val)) +
      (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) d.val) = |(F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) d.val)|
    linarith [habs ((F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) d.val))]
  have he := hle b hb
  change l ((P6V.lpt χ) b) ≤ _ at he
  rw [hform, ← hm] at he
  simp only [m, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at he
  rw [supportFormula (χ := χ) hirr a ha b hb, ite_eq_right ht]
  linarith [habs ((F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) b))]

private theorem dominance_coefficients (hirr : IsIrreducible M)
    {C0 : Finset (I →₀ ℝ)} (hC0 : C0 ∈ clusters χ) {a g0 : (I →₀ ℝ)} (ha : a ∈ aPos cs)
    (hac : insert a (Kset χ C0) ∈ gammaC χ) (hg0 : IsG χ C0 a g0)
    (x : (I →₀ ℝ) → ℝ) (hx : g0 = ∑ b ∈ C0, x b • (P6V.lpt χ) b) :
    ∀ k ∈ Kset χ C0, 0 ≤ x k := by
  obtain ⟨E, hE, hs⟩ := extend_face hac
  have haE : a ∈ E := hs (Finset.mem_insert_self a _)
  obtain ⟨p, s, hp⟩ := support_at_clusters hirr χ
  intro k hk
  have hkE : k ∈ E := hs (Finset.mem_insert_of_mem hk)
  obtain ⟨D, hD, r, hr, hoff, hpos⟩ := K_wall χ hk
  have hneg : ∀ b ∈ D \ C0, (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) b) < 0 := by
    intro b hb
    obtain ⟨t, ht, hta⟩ := supports_diff hirr hp hC0 hD hr hoff
    have htP := pos_of_mul_pos_left hta hpos.le
    obtain ⟨hbD, hbC0⟩ := Finset.mem_sdiff.mp hb
    have hlt : (F16.CoxeterMatrix.geometricForm M) (p C0 - p D) ((P6V.lpt χ) b) < 0 := by
      rw [map_sub, LinearMap.sub_apply, (hp D hD b (cluster_labels hD hbD)).1 hbD]
      exact sub_neg.mpr ((hp C0 hC0 b (cluster_labels hD hbD)).2 hbC0)
    rw [ht, map_smul, LinearMap.smul_apply, smul_eq_mul] at hlt
    exact neg_of_mul_neg_right hlt htP.le
  have hmove := crossing_changes_outgoing hirr hC0 hD hr hoff hneg
  obtain ⟨u, v, hu, hv, he⟩ := across_for_face hirr hC0 hD hE hr
  have hkC0 := (Finset.mem_filter.mp hk).1
  have huK := g_eq_label_of_mem hirr hC0 hkC0 (fun b hb => hu b hb k hkE)
  have hne : (P6V.lpt χ) k - (2 * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) k)) • r ≠ (P6V.lpt χ) k := by
    intro h
    rw [sub_eq_self] at h
    exact (smul_ne_zero (ne_of_gt (mul_pos (by norm_num) hpos)) (Glue.root_ne_zero cs hr.2.2.1.1)) h
  have href := he.resolve_left (fun h =>
    hne ((g_unique hirr hD hmove (fun b hb => hv b hb k hkE)).trans
      ((congrArg (fun w => F16.CoxeterSystem.geometricRepresentation cs w ((P6V.lpt χ) k)) h).trans huK)))
  have haU := g_unique hirr hC0 hg0 (fun b hb => hu b hb a haE)
  have hb := support_pairing hirr hD ha (cluster_labels hC0 hkC0) (fun b hb => hv b hb a haE)
  rw [← hg0 k hkC0, href, ← haU] at hb
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Glue.geometricForm_comm ((P6V.lpt χ) k) g0] at hb
  have hgr : 0 ≤ (F16.CoxeterMatrix.geometricForm M) r g0 := by
    exact nonneg_of_mul_nonneg_right
      (nonneg_of_mul_nonneg_left
        (show (2 : ℝ) * (F16.CoxeterMatrix.geometricForm M) r g0 * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) k) ≥ 0 by linarith only [hb]) hpos)
      (by norm_num)
  rw [coeff_wall_pair hr hoff x g0 hx] at hgr
  exact nonneg_of_mul_nonneg_left hgr hpos

private theorem mono_g_flip (hirr : IsIrreducible M)
    {C D : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ)
    (hflip : P6LF.flipLT χ C D) {a g g' : (I →₀ ℝ)} (ha : a ∈ aPos cs)
    (hg : IsG χ C a g) (hg' : IsG χ D a g') (i : I) : g' i ≤ g i := by
  obtain ⟨r, hr, hpos⟩ := hflip
  have hcard := Finset.card_sdiff_add_card_inter C D
  have hcard' := hr.2.1
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (show (C \ D).card = 1 by omega)
  have hmem : b ∈ C \ D := hb.symm ▸ Finset.mem_singleton_self b
  have hbC := (Finset.mem_sdiff.mp hmem).1
  obtain ⟨E, hE, hEa⟩ := extend_face (F44.Vert.singleton_mem_gammaC cs χ ha)
  have haE := hEa (Finset.mem_singleton_self a)
  obtain ⟨u, w, hu, hw, h⟩ := across_for_face hirr hC hD hE hr
  have h1 := g_unique hirr hC hg (fun d hd => hu d hd a haE)
  have h2 := g_unique hirr hD hg' (fun d hd => hw d hd a haE)
  rcases h with hw | hw
  · rw [h1, h2, hw]
  · have hmove : g' = g - (2 * (F16.CoxeterMatrix.geometricForm M) r g) • r := by
      rw [h1, h2, hw]
    have hle := support_pairing hirr hD ha (cluster_labels hC hbC) hg'
    rw [hmove, ← hg b hbC] at hle
    simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Glue.geometricForm_comm ((P6V.lpt χ) b) g] at hle
    have hnonneg := nonneg_of_mul_nonneg_left
      (show 0 ≤ (2 * (F16.CoxeterMatrix.geometricForm M) r g) * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) b) by linarith only [hle]) (hpos b hmem)
    rw [hmove, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    exact sub_le_self _ (mul_nonneg hnonneg (hr.2.2.1.2 i))

private theorem mono_g_order (hirr : IsIrreducible M)
    {C D : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ)
    (h : Relation.ReflTransGen
      (fun X Y => X ∈ clusters χ ∧ Y ∈ clusters χ ∧ P6LF.flipLT χ X Y) C D)
    {a : (I →₀ ℝ)} (ha : a ∈ aPos cs) {g : (I →₀ ℝ)} (hg : IsG χ C a g) :
    ∀ {g' : (I →₀ ℝ)}, IsG χ D a g' → ∀ i : I, g' i ≤ g i := by
  induction h with
  | refl =>
      intro g' hg' i
      rw [g_unique hirr hC hg' hg]
  | tail _ hs ih =>
      intro g' hg' i
      obtain ⟨u, hu⟩ := exists_g hirr hs.1 ha
      exact (mono_g_flip hirr hs.1 hs.2.1 hs.2.2 ha hu hg' i).trans (ih hu i)

private theorem dominance_across_flip (hirr : IsIrreducible M)
    {C0 C : Finset (I →₀ ℝ)} (hC0 : C0 ∈ clusters χ) (hC : C ∈ clusters χ)
    (hflip : P6LF.flipLT χ C0 C) {a g0 g : (I →₀ ℝ)}
    (hac : insert a (Kset χ C0) ∈ gammaC χ) (hg0 : IsG χ C0 a g0) (hg : IsG χ C a g)
    (x : (I →₀ ℝ) → ℝ) (hx : g0 = ∑ b ∈ C0, x b • (P6V.lpt χ) b) (h : (I →₀ ℝ) → (I →₀ ℝ))
    (hh : ∀ b ∈ Kset χ C0, IsG χ C b (h b)) (i : I) :
    g0 i - g i = ∑ b ∈ Kset χ C0, x b * ((P6V.lpt χ) b i - h b i) := by
  obtain ⟨r, hr, hpos⟩ := hflip
  have hcard := Finset.card_sdiff_add_card_inter C0 C
  have hcard' := hr.2.1
  obtain ⟨k, hoff⟩ := Finset.card_eq_one.mp (show (C0 \ C).card = 1 by omega)
  have hkoff : k ∈ C0 \ C := hoff.symm ▸ Finset.mem_singleton_self k
  obtain ⟨hk0, hkC⟩ := Finset.mem_sdiff.mp hkoff
  have hkK : k ∈ Kset χ C0 := Finset.mem_filter.mpr ⟨hk0, C, hC, r, hr, hkC, hpos k hkoff⟩
  obtain ⟨D, hD, hsub⟩ := extend_face hac
  have haD := hsub (Finset.mem_insert_self a _)
  obtain ⟨u, v, hu, hv, hw⟩ := across_for_face hirr hC0 hC hD hr
  have h0 := g_unique hirr hC0 hg0 (fun d hd => hu d hd a haD)
  have h1 := g_unique hirr hC hg (fun d hd => hv d hd a haD)
  have hterm : ∑ b ∈ Kset χ C0, x b * ((P6V.lpt χ) b i - h b i) = x k * ((P6V.lpt χ) k i - h k i) := by
    apply Finset.sum_eq_single_of_mem k hkK
    intro b hb hbk
    have hb0 := (Finset.mem_filter.mp hb).1
    have hbC : b ∈ C := by
      by_contra hn
      exact hbk (Finset.mem_singleton.mp (hoff ▸ Finset.mem_sdiff.mpr ⟨hb0, hn⟩))
    rw [g_eq_label_of_mem hirr hC hbC (hh b hb), sub_self, mul_zero]
  rw [hterm]
  have hkD := hsub (Finset.mem_insert_of_mem hkK)
  have hkU := g_eq_label_of_mem hirr hC0 hk0 (fun d hd => hu d hd k hkD)
  have hkV := g_unique hirr hC (hh k hkK) (fun d hd => hv d hd k hkD)
  rcases hw with he | he
  · rw [h0, h1, he, hkV, he, hkU, sub_self, sub_self, mul_zero]
  · have hga : g = g0 - (2 * (F16.CoxeterMatrix.geometricForm M) r g0) • r := by rw [h1, he, ← h0]
    have hgk : h k = (P6V.lpt χ) k - (2 * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) k)) • r := by rw [hkV, he, hkU]
    have hcoef := coeff_wall_pair hr hoff x g0 hx
    rw [hga, hgk, Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul, hcoef]
    ring

private theorem incoming_strict (hirr : IsIrreducible M)
    {X D : Finset (I →₀ ℝ)} (hX : X ∈ clusters χ) (hD : D ∈ clusters χ)
    {v : W} (hv : Partner χ X D v) {y : (I →₀ ℝ)} {i : I}
    (hstrict : ∀ E ∈ clusters χ, P6LF.flipLT χ E X →
      ∀ w : W, Partner χ E D w → F16.CoxeterSystem.geometricRepresentation cs v y i < F16.CoxeterSystem.geometricRepresentation cs w y i)
    {E : Finset (I →₀ ℝ)} (hE : E ∈ clusters χ) {r : (I →₀ ℝ)} (hr : IsWall χ E X r)
    (hpos : ∀ b ∈ E \ X, 0 < (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) b)) :
    0 < r i ∧ (F16.CoxeterMatrix.geometricForm M) r (F16.CoxeterSystem.geometricRepresentation cs v y) < 0 ∧ ∀ b ∈ D, (F16.CoxeterMatrix.geometricForm M) r (F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) b)) ≤ 0 := by
  obtain ⟨w, hw⟩ := HXP6S3Aux.partner_exists hirr hE hD
  have hlt := hstrict E hE ⟨r, hr, hpos⟩ w hw
  have hne : w ≠ v := by rintro rfl; exact lt_irrefl _ hlt
  have hrw := (HXP6S3Aux.partners_across_wall hirr hX hD
    (wall_symm hE hX hr) hv hw).resolve_left hne
  have href (z : (I →₀ ℝ)) : F16.CoxeterSystem.geometricRepresentation cs w z = F16.CoxeterSystem.geometricRepresentation cs v z - (2 * (F16.CoxeterMatrix.geometricForm M) r (F16.CoxeterSystem.geometricRepresentation cs v z)) • r := by
    have h := root_exchange hrw (F16.CoxeterSystem.geometricRepresentation cs v z)
    rwa [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_inv_apply_apply] at h
  rw [href, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at hlt
  have hi : 0 < r i := lt_of_le_of_ne (hr.2.2.1.2 i) (by intro e; rw [← e, mul_zero, sub_zero] at hlt; exact lt_irrefl _ hlt)
  have hneg : 2 * (F16.CoxeterMatrix.geometricForm M) r (F16.CoxeterSystem.geometricRepresentation cs v y) < 0 := neg_of_mul_neg_left (by linarith only [hlt] :
    2 * (F16.CoxeterMatrix.geometricForm M) r (F16.CoxeterSystem.geometricRepresentation cs v y) * r i < 0) hi.le
  refine ⟨hi, by linarith only [hneg], ?_⟩
  intro b hb
  have hc := Finset.card_sdiff_add_card_inter E X
  have hn := hr.2.1
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp (show (E \ X).card = 1 by omega)
  have hm : d ∈ E \ X := hd.symm ▸ Finset.mem_singleton_self d
  have hdE := (Finset.mem_sdiff.mp hm).1
  have ht := support_pairing hirr hX (cluster_labels hD hb)
    (cluster_labels hE hdE) (fun z hz => hv z hz b hb)
  rw [← hw d hdE b hb, href, map_sub, map_smul, smul_eq_mul,
    Glue.geometricForm_comm ((P6V.lpt χ) d) r, Glue.geometricForm_comm ((P6V.lpt χ) d)] at ht
  have hnp : 2 * (F16.CoxeterMatrix.geometricForm M) r (F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) b)) ≤ 0 :=
    nonpos_of_mul_nonpos_left (by linarith only [ht] :
      2 * (F16.CoxeterMatrix.geometricForm M) r (F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) b)) * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) d) ≤ 0) (hpos d hm)
  linarith only [hnp]

private theorem drop_witness (hirr : IsIrreducible M)
    {C X : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (hX : X ∈ clusters χ)
    {a g g' : (I →₀ ℝ)} (ha : a ∈ aPos cs) (hg : IsG χ C a g) (hg' : IsG χ X a g')
    {i : I} (hlt : g' i < g i) :
    ∃ b ∈ X, b ∉ Kset χ X ∧ (F16.CoxeterMatrix.geometricForm M) g ((P6V.lpt χ) b) < beta χ a b ∧
      ∃ E ∈ clusters χ, ∃ r : (I →₀ ℝ), IsWall χ E X r ∧ X \ E = {b} ∧
        (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) b) < 0 ∧ (∀ c ∈ E \ X, 0 < (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) c)) ∧ 0 < r i := by
  obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights cs
  obtain ⟨c, hc⟩ := cluster_expansion hirr hX (ω i)
  have hd : 0 < ∑ b ∈ X, c b * (F16.CoxeterMatrix.geometricForm M) (g - g') ((P6V.lpt χ) b) := by
    rw [← sum_pairing, ← hc, F44.Orth.form_weight hω, Finsupp.sub_apply]
    exact sub_pos.mpr hlt
  obtain ⟨b, hb, hp⟩ : ∃ b ∈ X, 0 < c b * (F16.CoxeterMatrix.geometricForm M) (g - g') ((P6V.lpt χ) b) := by
    by_contra! hn
    exact not_lt_of_ge (Finset.sum_nonpos hn) hd
  have hle : (F16.CoxeterMatrix.geometricForm M) (g - g') ((P6V.lpt χ) b) ≤ 0 := by
    rw [map_sub, LinearMap.sub_apply, Glue.geometricForm_comm g', hg' b hb]
    exact sub_nonpos.mpr (support_pairing hirr hC ha (cluster_labels hX hb) hg)
  have hneg := neg_of_mul_pos_left hp hle
  have hbk : b ∉ Kset χ X := by
    intro h
    obtain ⟨E, _, r, hr, hoff, hpos⟩ := K_wall χ h
    have hpair := coeff_wall_pair hr hoff c (ω i) hc
    rw [F44.Orth.form_weight hω] at hpair
    have hi := hr.2.2.1.2 i
    rw [hpair] at hi
    exact (not_lt_of_ge hi) (mul_neg_of_neg_of_pos hneg hpos)
  have hn := neg_of_mul_pos_right hp hneg.le
  rw [map_sub, LinearMap.sub_apply, Glue.geometricForm_comm g', hg' b hb] at hn
  obtain ⟨E, hE, r, hr, hoff, hrb, he⟩ := incoming_at_nonK hirr hX hb hbk
  have hpair := coeff_wall_pair (wall_symm hE hX hr) hoff c (ω i) hc
  rw [F44.Orth.form_weight hω] at hpair
  refine ⟨b, hb, hbk, sub_neg.mp hn, E, hE, r, hr, hoff, hrb, he, ?_⟩
  rw [hpair]
  exact mul_pos_of_neg_of_neg hneg hrb

private theorem strict_coefficients (hirr : IsIrreducible M)
    {X D : Finset (I →₀ ℝ)} (hX : X ∈ clusters χ) (hD : D ∈ clusters χ)
    {v : W} (hv : Partner χ X D v) {y : (I →₀ ℝ)} {i : I}
    (hstrict : ∀ E ∈ clusters χ, P6LF.flipLT χ E X →
      ∀ w : W, Partner χ E D w → F16.CoxeterSystem.geometricRepresentation cs v y i < F16.CoxeterSystem.geometricRepresentation cs w y i)
    (c : (I →₀ ℝ) → ℝ) (hc : F16.CoxeterSystem.geometricRepresentation cs v y = ∑ b ∈ X, c b • (P6V.lpt χ) b) :
    ∀ b ∈ X, b ∉ Kset χ X → 0 < c b := by
  intro b hb hbk
  obtain ⟨E, hE, r, hr, hoff, hrb, he⟩ := incoming_at_nonK hirr hX hb hbk
  have hn := (incoming_strict hirr hX hD hv hstrict hE hr he).2.1
  rw [coeff_wall_pair (wall_symm hE hX hr) hoff c _ hc] at hn
  exact pos_of_mul_neg_left hn hrb.le

private theorem residual_formula (hirr : IsIrreducible M)
    {C0 D : Finset (I →₀ ℝ)} (hC0 : C0 ∈ clusters χ) {a g0 : (I →₀ ℝ)}
    (haD : a ∈ D) (hkD : Kset χ C0 ⊆ D) (hg0 : IsG χ C0 a g0)
    {u : W} (hu : Partner χ C0 D u) (x : (I →₀ ℝ) → ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs u ((P6V.lpt χ) a - ∑ k ∈ Kset χ C0, x k • (P6V.lpt χ) k) =
      g0 - ∑ k ∈ Kset χ C0, x k • (P6V.lpt χ) k := by
  have ha := g_unique hirr hC0 hg0 (fun b hb => hu b hb a haD)
  rw [map_sub, ← ha, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [map_smul, g_eq_label_of_mem hirr hC0 (Finset.mem_filter.mp hk).1
    (fun b hb => hu b hb k (hkD hk))]

private theorem residual_for_fixed (hirr : IsIrreducible M)
    {C0 D X : Finset (I →₀ ℝ)} (hC0 : C0 ∈ clusters χ) (hX : X ∈ clusters χ)
    {a : (I →₀ ℝ)} (ha : a ∈ aPos cs) (haD : a ∈ D) (hkD : Kset χ C0 ⊆ D)
    {u v : W} (hu : Partner χ C0 D u) (hv : Partner χ X D v)
    (hf : ∀ k ∈ Kset χ C0, F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) k) = (P6V.lpt χ) k)
    (x : (I →₀ ℝ) → ℝ) (i : I) :
    F16.CoxeterSystem.geometricRepresentation cs u ((P6V.lpt χ) a - ∑ k ∈ Kset χ C0, x k • (P6V.lpt χ) k) i ≤
      F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) a - ∑ k ∈ Kset χ C0, x k • (P6V.lpt χ) k) i := by
  have hfix : ∀ k ∈ Kset χ C0, ∀ g : (I →₀ ℝ), IsG χ X k g → (P6V.lpt χ) k - g = 0 := by
    intro k hk g hg
    rw [g_unique hirr hX hg (fun b hb => hv b hb k (hkD hk)), hf k hk, sub_self]
  have hpath : Relation.ReflTransGen (fun A Z =>
      A ∈ clusters χ ∧ Z ∈ clusters χ ∧ P6LF.flipLT χ A Z) X C0 := by
    classical
    rcases order hirr C0 hC0 X hX hfix with h | h
    · exact h ▸ Relation.ReflTransGen.refl
    · exact h.to_reflTransGen
  have h1 : IsG χ C0 a (F16.CoxeterSystem.geometricRepresentation cs u ((P6V.lpt χ) a)) := fun b hb => hu b hb a haD
  have h2 : IsG χ X a (F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) a)) := fun b hb => hv b hb a haD
  have hs : F16.CoxeterSystem.geometricRepresentation cs v (∑ k ∈ Kset χ C0, x k • (P6V.lpt χ) k) = ∑ k ∈ Kset χ C0, x k • (P6V.lpt χ) k := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [map_smul, hf k hk]
  rw [residual_formula hirr hC0 haD hkD h1 hu x, map_sub, hs,
    Finsupp.sub_apply, Finsupp.sub_apply]
  exact sub_le_sub (mono_g_order hirr hX hpath ha h2 h1 i) le_rfl

private theorem base_moves (hirr : IsIrreducible M)
    {C0 D : Finset (I →₀ ℝ)} (hC0 : C0 ∈ clusters χ) (hD : D ∈ clusters χ)
    {a g0 : (I →₀ ℝ)} (haD : a ∈ D) (hnot : a ∉ C0)
    (hg0 : IsG χ C0 a g0) (x : (I →₀ ℝ) → ℝ) (hx : g0 = ∑ b ∈ C0, x b • (P6V.lpt χ) b)
    (hcoeff : ∀ k ∈ Kset χ C0, 0 ≤ x k) : g0 ≠ (P6V.lpt χ) a := by
  intro hfix
  rw [hfix] at hg0 hx
  have ha := cluster_labels hD haD
  obtain ⟨p, s, hp⟩ := support_at_clusters hirr χ
  have hpos : 0 < (F16.CoxeterMatrix.geometricForm M) (p D - p C0) ((P6V.lpt χ) a) := by
    rw [map_sub, LinearMap.sub_apply, (hp D hD a ha).1 haD]
    exact sub_pos.mpr ((hp C0 hC0 a ha).2 hnot)
  rw [hx, sum_pairing] at hpos
  apply not_le_of_gt hpos
  apply Finset.sum_nonpos
  intro b hb
  have hbP := cluster_labels hC0 hb
  have hneg : (F16.CoxeterMatrix.geometricForm M) (p D - p C0) ((P6V.lpt χ) b) ≤ 0 := by
    rw [map_sub, LinearMap.sub_apply, (hp C0 hC0 b hbP).1 hb]
    apply sub_nonpos.mpr
    by_cases hbD : b ∈ D
    · exact ((hp D hD b hbP).1 hbD).le
    · exact ((hp D hD b hbP).2 hbD).le
  apply mul_nonpos_of_nonneg_of_nonpos _ hneg
  by_cases hbK : b ∈ Kset χ C0
  · exact hcoeff b hbK
  obtain ⟨E, hE, r, hr, hoff, hrb, he⟩ := incoming_at_nonK hirr hC0 hb hbK
  have hc := Finset.card_sdiff_add_card_inter E C0
  have hn := hr.2.1
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp (show (E \ C0).card = 1 by omega)
  have hm : d ∈ E \ C0 := hd.symm ▸ Finset.mem_singleton_self d
  have hdE := (Finset.mem_sdiff.mp hm).1
  have hdpos := he d hm
  have hgD := crossing_changes_outgoing hirr hE hC0 hr hd
    (fun z hz => (Finset.mem_singleton.mp (hoff ▸ hz)).symm ▸ hrb)
  have hne : a ≠ d := by
    rintro rfl
    have heq := (g_unique hirr hC0 hgD hg0)
    rw [sub_eq_self] at heq
    exact smul_ne_zero (ne_of_gt (mul_pos (by norm_num) hdpos))
      (Glue.root_ne_zero cs hr.2.2.1.1) heq
  have hgram := gram_lower hirr hC0 ha (cluster_labels hE hdE) hne hg0 hgD
  rw [map_sub, map_smul, smul_eq_mul, Glue.geometricForm_comm ((P6V.lpt χ) a) r] at hgram
  have hnonpos : (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) a) ≤ 0 := nonpos_of_mul_nonpos_right
    (show (2 * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) d)) * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) a) ≤ 0 by linarith only [hgram]) (by positivity)
  rw [coeff_wall_pair (wall_symm hE hC0 hr) hoff x _ hx] at hnonpos
  exact le_of_not_gt fun h => not_lt_of_ge hnonpos (mul_pos_of_neg_of_neg h hrb)

private theorem base_drop (hirr : IsIrreducible M)
    {C0 D : Finset (I →₀ ℝ)} (hC0 : C0 ∈ clusters χ) (hD : D ∈ clusters χ)
    {a g0 : (I →₀ ℝ)} (haD : a ∈ D) (hnot : a ∉ C0)
    (hg0 : IsG χ C0 a g0) (x : (I →₀ ℝ) → ℝ) (hx : g0 = ∑ b ∈ C0, x b • (P6V.lpt χ) b)
    (hcoeff : ∀ k ∈ Kset χ C0, 0 ≤ x k) :
    ∃ j : I, g0 j < (P6V.lpt χ) a j := by
  by_contra! hn
  apply base_moves hirr hC0 hD haD hnot hg0 x hx hcoeff
  exact Finsupp.ext fun j => le_antisymm
    (g_le_label hirr hC0 (cluster_labels hD haD) hg0 j) (hn j)

private theorem earlier_label (hirr : IsIrreducible M)
    {C0 D : Finset (I →₀ ℝ)} (hC0 : C0 ∈ clusters χ) (hD : D ∈ clusters χ)
    {a g0 : (I →₀ ℝ)} (haD : a ∈ D) (hnot : a ∉ C0) (hkD : Kset χ C0 ⊆ D)
    (hg0 : IsG χ C0 a g0) (hnt : ¬ SUP1.Terminal χ a) {i : I}
    (hpart : (P6V.lpt χ) (Rphi χ a) i < g0 i) :
    ∃ k ∈ Kset χ C0, col χ k < col χ a ∧ 0 < (F16.CoxeterMatrix.geometricForm M) (g0 - (P6V.lpt χ) (Rphi χ a)) ((P6V.lpt χ) k) ∧
      ∃ E ∈ clusters χ, ∃ r : (I →₀ ℝ), IsWall χ C0 E r ∧ C0 \ E = {k} ∧ 0 < r i := by
  have ha := cluster_labels hD haD
  obtain ⟨_, hal⟩ := column_data (χ := χ) hirr ha
  have hlt : col χ a < χ.order := Nat.lt_of_not_ge ((terminal_iff hirr ha).not.mp hnt)
  have heq : (P6V.lpt χ) (Rphi χ a) = (P6V.lpt χ) a - F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) a := by
    have hdiff := congrArg (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false)) (F44.Bridge.xv_sub cs χ a)
    rw [map_sub] at hdiff
    simp only [lpt, F48.Levels.Rphi_eq_of_mem_lev cs χ (F72.Rot.levelsL1_of cs hirr χ)
      (by omega) hal, F44.Orth.xv_cox]
    rw [← hdiff]
    abel
  have hform (b : (I →₀ ℝ)) (hb : b ∈ C0) :
      (F16.CoxeterMatrix.geometricForm M) (g0 - (P6V.lpt χ) (Rphi χ a)) ((P6V.lpt χ) b) =
        max 0 ((F16.CoxeterMatrix.geometricForm M) (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) a) ((P6V.lpt χ) b)) := by
    have hsub := sub_pairing hirr hC0 ha hg0 hb
    rw [ite_eq_right hnt, map_sub, LinearMap.sub_apply] at hsub
    rw [heq, map_sub, LinearMap.sub_apply, map_sub, LinearMap.sub_apply]
    rcases le_total 0 ((F16.CoxeterMatrix.geometricForm M) (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) a) ((P6V.lpt χ) b)) with hp | hp
    · rw [min_eq_left hp] at hsub
      rw [max_eq_right hp]
      linarith only [hsub]
    · rw [min_eq_right hp] at hsub
      rw [max_eq_left hp]
      linarith only [hsub]
  obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights cs
  obtain ⟨c, hc⟩ := cluster_expansion hirr hC0 (ω i)
  have hpos : 0 < ∑ b ∈ C0, c b * (F16.CoxeterMatrix.geometricForm M) (g0 - (P6V.lpt χ) (Rphi χ a)) ((P6V.lpt χ) b) := by
    rw [← sum_pairing, ← hc, F44.Orth.form_weight hω, Finsupp.sub_apply]
    exact sub_pos.mpr hpart
  obtain ⟨k, hk, hp⟩ : ∃ k ∈ C0, 0 < c k * (F16.CoxeterMatrix.geometricForm M) (g0 - (P6V.lpt χ) (Rphi χ a)) ((P6V.lpt χ) k) := by
    by_contra! hn
    exact not_lt_of_ge (Finset.sum_nonpos hn) hpos
  have hck := pos_of_mul_pos_left hp (show 0 ≤ (F16.CoxeterMatrix.geometricForm M) (g0 - (P6V.lpt χ) (Rphi χ a)) ((P6V.lpt χ) k) by
    rw [hform k hk]; exact le_max_left _ _)
  have hkp := pos_of_mul_pos_right hp hck.le
  obtain ⟨E, hE, r, hr, hoff⟩ := wall_at_label hC0 hk
  have hpair := coeff_wall_pair hr hoff c (ω i) hc
  rw [F44.Orth.form_weight hω] at hpair
  have hrk : 0 < (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) k) := by
    apply lt_of_le_of_ne _ (single_wall_pair hirr hC0 hr hoff).symm
    exact nonneg_of_mul_nonneg_right (hpair ▸ hr.2.2.1.2 i) hck
  have hkK : k ∈ Kset χ C0 := Finset.mem_filter.mpr ⟨hk, E, hE, r, hr,
    (Finset.mem_sdiff.mp (hoff.symm ▸ Finset.mem_singleton_self k)).2, hrk⟩
  refine ⟨k, hkK, ?_, hkp, E, hE, r, hr, hoff, by rw [hpair]; exact mul_pos hck hrk⟩
  by_contra! hn
  have haK := ((F16.CpfApi.mem_gammaC_iff χ D).mp (HXP6S3Aux.mem_clusters_iff.mp hD).1).2
    a haD k (hkD hkK) (fun he => hnot (he.symm ▸ hk))
  rw [hform k hk, zero_pairing_for_compat hirr ha (cluster_labels hC0 hk) hn haK, max_self] at hkp
  exact lt_irrefl _ hkp

private theorem later_label (hirr : IsIrreducible M)
    {C0 D : Finset (I →₀ ℝ)} (hC0 : C0 ∈ clusters χ) (hD : D ∈ clusters χ)
    {a g0 : (I →₀ ℝ)} (haD : a ∈ D) (hg0 : IsG χ C0 a g0)
    {j : I} (hj : g0 j < (P6V.lpt χ) a j) :
    ∃ b ∈ C0, b ∉ Kset χ C0 ∧ col χ a + 2 ≤ col χ b ∧ (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) a) ((P6V.lpt χ) b) < beta χ a b := by
  have hself : IsG χ D a ((P6V.lpt χ) a) := fun d hd => by
    simpa only [Glue.geometricRepresentation_one_apply] using
      identity_partner_self hirr hD d hd a haD
  obtain ⟨b, hb, hbk, hlt, _⟩ := drop_witness hirr hD hC0 (cluster_labels hD haD) hself hg0 hj
  refine ⟨b, hb, hbk, ?_, hlt⟩
  by_contra hn
  rw [beta, ite_eq_right hn] at hlt
  exact lt_irrefl _ hlt

private theorem single_terminal (hirr : IsIrreducible M)
    {C0 D : Finset (I →₀ ℝ)} (hC0 : C0 ∈ clusters χ) (hD : D ∈ clusters χ)
    {a b g0 : (I →₀ ℝ)} (haD : a ∈ D) (hnot : a ∉ C0) (hkD : Kset χ C0 ⊆ D)
    (hb : b ∈ C0) (hbk : b ∉ Kset χ C0) (ht : SUP1.Terminal χ b)
    (hone : ∀ z ∈ C0, z ∉ Kset χ C0 → z = b)
    (hg0 : IsG χ C0 a g0) (x : (I →₀ ℝ) → ℝ) (hx : g0 = ∑ z ∈ C0, x z • (P6V.lpt χ) z)
    {s : (I →₀ ℝ)} (hs : s ∈ positiveRoots cs) :
    (F16.CoxeterMatrix.geometricForm M) s (g0 - ∑ k ∈ Kset χ C0, x k • (P6V.lpt χ) k) ≤ 0 := by
  classical
  have hsub : C0 ⊆ insert b (Kset χ C0) := by
    intro z hz
    by_cases hk : z ∈ Kset χ C0
    · exact Finset.mem_insert_of_mem hk
    · exact Finset.mem_insert.mpr (Or.inl (hone z hz hk))
  have heq : C0 = insert b (Kset χ C0) :=
    Finset.Subset.antisymm hsub (Finset.insert_subset hb (Finset.filter_subset _ _))
  have hbD : b ∉ D := by
    intro h
    have hle : C0 ⊆ D := Finset.Subset.trans hsub (Finset.insert_subset h hkD)
    have he : C0 = D := Finset.eq_of_subset_of_card_le hle
      (by rw [HXP6S3Aux.card_of_mem_clusters hD, HXP6S3Aux.card_of_mem_clusters hC0])
    exact hnot (he.symm ▸ haD)
  have hoff : C0 \ D = {b} := by
    ext z
    rw [Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨fun h => hone z h.1 (fun hk => h.2 (hkD hk)), fun h => h.symm ▸ And.intro hb hbD⟩
  have hc := Finset.card_sdiff_add_card_inter C0 D
  rw [hoff, Finset.card_singleton, add_comm] at hc
  obtain ⟨E, hE, r, hr, hbE, hrb, _⟩ := incoming_at_nonK hirr hC0 hb hbk
  have hw : IsWall χ C0 D r := by
    refine ⟨fun h => hbD (h ▸ hb), hc, hr.2.2.1, ?_⟩
    intro z hz
    obtain ⟨hz0, hzD⟩ := Finset.mem_inter.mp hz
    have hzE : z ∈ E := by
      by_contra hn
      have he : z = b := Finset.mem_singleton.mp (hbE ▸ Finset.mem_sdiff.mpr ⟨hz0, hn⟩)
      exact hbD (he ▸ hzD)
    exact hr.2.2.2 z (Finset.mem_inter.mpr ⟨hzE, hz0⟩)
  have hcard := Finset.card_sdiff_add_card_inter D C0
  rw [Finset.inter_comm, HXP6S3Aux.card_of_mem_clusters hD] at hcard
  rw [HXP6S3Aux.card_of_mem_clusters hC0] at hc
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp (show (D \ C0).card = 1 by omega)
  have had : a = d := Finset.mem_singleton.mp (hd ▸ Finset.mem_sdiff.mpr ⟨haD, hnot⟩)
  subst d
  have hga := crossing_changes_outgoing hirr hD hC0 (wall_symm hC0 hD hw) hd
    (fun z hz => (Finset.mem_singleton.mp (hoff ▸ hz)).symm ▸ hrb)
  have hm := g_unique hirr hC0 hg0 hga
  have hpair := coeff_wall_pair hw hoff x g0 hx
  have hpos : 0 < (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) a) := by
    apply lt_of_le_of_ne _ (single_wall_pair hirr hD (wall_symm hC0 hD hw) hd).symm
    obtain ⟨i, hi⟩ := wall_root_ne hw.2.2.1
    have h := g_le_label hirr hC0 (cluster_labels hD haD) hga i
    rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at h
    have hh := nonneg_of_mul_nonneg_left
      (show 0 ≤ 2 * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) a) * r i by linarith only [h]) hi
    linarith only [hh]
  have hrev : (F16.CoxeterMatrix.geometricForm M) r g0 = - (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) a) := by
    obtain ⟨u, hu⟩ := HXP6S3Aux.partner_exists hirr hC0 hD
    have hnorm : (F16.CoxeterMatrix.geometricForm M) g0 g0 = (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) a) ((P6V.lpt χ) a) := by
      rw [g_unique hirr hC0 hg0 (fun z hz => hu z hz a haD), Glue.geometricForm_geometricRepresentation]
    have he : (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) a - g0) ((P6V.lpt χ) a + g0) = 0 := by
      simp only [map_sub, LinearMap.sub_apply, map_add, hnorm, Glue.geometricForm_comm g0 ((P6V.lpt χ) a)]
      ring
    have hdiff : (P6V.lpt χ) a - g0 = (2 * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) a)) • r := by rw [hm, sub_sub_cancel]
    rw [hdiff, map_smul, LinearMap.smul_apply, smul_eq_mul, map_add] at he
    have hz := (mul_eq_zero.mp he).resolve_left (ne_of_gt (mul_pos (by norm_num) hpos))
    linarith only [hz]
  have hxb : 0 ≤ x b := by
    rw [hrev] at hpair
    exact (pos_of_mul_neg_left (show x b * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) b) < 0 by linarith only [hpair, hpos]) hrb.le).le
  rw [heq, Finset.sum_insert hbk] at hx
  rw [hx, add_sub_cancel_right, map_smul, smul_eq_mul]
  obtain ⟨i, hi⟩ := terminal_weight ht
  rw [hi]
  exact mul_nonpos_of_nonneg_of_nonpos hxb (neg_nonpos.mpr (div_nonneg (hs.2 i) (by norm_num)))

private theorem lower_bound_by_rotation (hirr : IsIrreducible M)
    {C : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) {a g : (I →₀ ℝ)} (ha : a ∈ aPos cs)
    (hg : IsG χ C a g) (hnt : ¬ SUP1.Terminal χ a) (i : I) :
    (P6V.lpt χ) (Rphi χ a) i ≤ g i := by
  have h := (coordinateBounds hirr C hC a ha
    (fun hw => hnt (Or.inl hw)) (fun hb => hnt (Or.inr hb)) g hg i).2
  simp only [Finsupp.sub_apply] at h
  linarith only [h]

private theorem residual_comparison (hirr : IsIrreducible M)
    {C0 D : Finset (I →₀ ℝ)} (hC0 : C0 ∈ clusters χ) (hD : D ∈ clusters χ)
    {a g0 : (I →₀ ℝ)} (ha : a ∈ aPos cs) (hnot : a ∉ C0)
    (haD : a ∈ D) (hkD : Kset χ C0 ⊆ D) (hg0 : IsG χ C0 a g0)
    (x : (I →₀ ℝ) → ℝ) (hx : g0 = ∑ b ∈ C0, x b • (P6V.lpt χ) b)
    (hcoeff : ∀ k ∈ Kset χ C0, 0 ≤ x k) (i : I)
    {C : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) {w : W} (hw : Partner χ C D w) :
    (g0 - ∑ k ∈ Kset χ C0, x k • (P6V.lpt χ) k) i ≤
      F16.CoxeterSystem.geometricRepresentation cs w ((P6V.lpt χ) a - ∑ k ∈ Kset χ C0, x k • (P6V.lpt χ) k) i := by
  classical
  let y := (P6V.lpt χ) a - ∑ k ∈ Kset χ C0, x k • (P6V.lpt χ) k
  let p := g0 - ∑ k ∈ Kset χ C0, x k • (P6V.lpt χ) k
  obtain ⟨u, hu⟩ := HXP6S3Aux.partner_exists hirr hC0 hD
  have hu0 : F16.CoxeterSystem.geometricRepresentation cs u y = p := residual_formula hirr hC0 haD hkD hg0 hu x
  obtain ⟨X, hX, v, hv, hmin, hstrict⟩ := earliest_minimum hirr hD y i
  apply le_trans _ (hmin C hC w hw)
  change p i ≤ F16.CoxeterSystem.geometricRepresentation cs v y i
  have hgX : IsG χ X a (F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) a)) := fun b hb => hv b hb a haD
  have hsum : ∑ k ∈ Kset χ C0, x k * F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) k) i ≤ ∑ k ∈ Kset χ C0, x k * (P6V.lpt χ) k i := by
    apply Finset.sum_le_sum
    intro k hk
    exact mul_le_mul_of_nonneg_left (g_le_label hirr hX
      (cluster_labels hD (hkD hk)) (fun b hb => hv b hb k (hkD hk)) i) (hcoeff k hk)
  by_cases hdrop : F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) a) i < g0 i
  · have hnt : ¬ SUP1.Terminal χ a := by
      intro hterm
      have hzero : (P6V.lpt χ) a - F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) a) = 0 := by
        apply HXP6S3Aux.eq_of_cluster_pairings hirr hX
        intro b hb
        rw [sub_pairing hirr hX ha hgX hb, ite_eq_left hterm, map_zero, LinearMap.zero_apply]
      have hle := g_le_label hirr hC0 ha hg0 i
      rw [sub_eq_zero.mp hzero] at hle
      exact not_lt_of_ge hle hdrop
    have hA : col χ a < χ.order := Nat.lt_of_not_ge ((terminal_iff hirr ha).not.mp hnt)
    let T := χ.prod false * χ.prod true
    let R := fun z : (I →₀ ℝ) => (P6V.lpt χ) z - F16.CoxeterSystem.geometricRepresentation cs T ((P6V.lpt χ) z)
    let Q := fun z g : (I →₀ ℝ) => g - F16.CoxeterSystem.geometricRepresentation cs T ((P6V.lpt χ) z)
    let early := fun z : (I →₀ ℝ) => col χ z ≤ col χ a
    have rot (z : (I →₀ ℝ)) (hz : z ∈ aPos cs) (ht : col χ z < χ.order) :
        (P6V.lpt χ) (Rphi χ z) = F16.CoxeterSystem.geometricRepresentation cs T ((P6V.lpt χ) z) ∧ R z = F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) z := by
      obtain ⟨_, hl⟩ := column_data (χ := χ) hirr hz
      have e : (P6V.lpt χ) (Rphi χ z) = F16.CoxeterSystem.geometricRepresentation cs T ((P6V.lpt χ) z) := by
        simp only [lpt, T, F48.Levels.Rphi_eq_of_mem_lev cs χ
          (F72.Rot.levelsL1_of cs hirr χ) (by omega) hl, F44.Orth.xv_cox cs χ,
          ← Glue.geometricRepresentation_mul_apply, mul_assoc]
      refine ⟨e, ?_⟩
      have h := congrArg (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false)) (F44.Bridge.xv_sub cs χ z)
      rw [map_sub] at h
      dsimp only [R]
      rw [← e]
      simp only [lpt, F48.Levels.Rphi_eq_of_mem_lev cs χ
        (F72.Rot.levelsL1_of cs hirr χ) (by omega) hl, F44.Orth.xv_cox]
      exact h
    have rsign (z b : (I →₀ ℝ)) (hz : z ∈ aPos cs) (hb : b ∈ aPos cs) (ht : col χ z < χ.order) :
        (col χ b ≤ col χ z → 0 ≤ (F16.CoxeterMatrix.geometricForm M) (R z) ((P6V.lpt χ) b)) ∧
        (col χ z < col χ b → (F16.CoxeterMatrix.geometricForm M) (R z) ((P6V.lpt χ) b) ≤ 0) := by
      obtain ⟨_, hl⟩ := column_data (χ := χ) hirr hz
      obtain ⟨hp, hbl⟩ := column_data (χ := χ) hirr hb
      rw [(rot z hz ht).2, lpt, Glue.geometricForm_geometricRepresentation, Glue.geometricForm_comm z]
      obtain ⟨hn, hp'⟩ := HXSUP1Aux.pairing_sign hirr hl hbl ht hp
      exact ⟨fun h => hn (by omega), fun h => hp' (by omega)⟩
    have qtest {Y : Finset (I →₀ ℝ)} (hY : Y ∈ clusters χ) {z g : (I →₀ ℝ)}
        (hz : z ∈ aPos cs) (ht : col χ z < χ.order) (hg : IsG χ Y z g)
        (b : (I →₀ ℝ)) (hb : b ∈ Y) :
        (F16.CoxeterMatrix.geometricForm M) (Q z g) ((P6V.lpt χ) b) = if col χ b ≤ col χ z then (F16.CoxeterMatrix.geometricForm M) (R z) ((P6V.lpt χ) b) else 0 := by
      have hs := sub_pairing hirr hY hz hg hb
      have hn : ¬ SUP1.Terminal χ z := fun h => ht.not_ge ((terminal_iff hirr hz).mp h)
      rw [ite_eq_right hn, ← (rot z hz ht).2] at hs
      have he : Q z g = R z - ((P6V.lpt χ) z - g) := by unfold Q R; abel
      rw [he, map_sub, LinearMap.sub_apply, hs]
      obtain ⟨hp, hm⟩ := rsign z b hz (cluster_labels hY hb) ht
      split_ifs with h
      · rw [min_eq_left (hp h), sub_zero]
      · rw [min_eq_right (hm (by omega)), sub_self]
    have orth {Y : Finset (I →₀ ℝ)} (hY : Y ∈ clusters χ) {b z : (I →₀ ℝ)}
        (hb : b ∈ Y) (hz : z ∈ Y) (he : early b) (hl : ¬ early z) :
        (F16.CoxeterMatrix.geometricForm M) (R b) ((P6V.lpt χ) z) = 0 := by
      unfold early at he hl
      rw [(rot b (cluster_labels hY hb) (by omega)).2]
      apply zero_pairing_for_compat hirr (cluster_labels hY hb) (cluster_labels hY hz) (by omega)
      exact ((F16.CpfApi.mem_gammaC_iff χ Y).mp (HXP6S3Aux.mem_clusters_iff.mp hY).1).2
        b hb z hz (by intro h; subst z; omega)
    have decomp {Y : Finset (I →₀ ℝ)} (hY : Y ∈ clusters χ) (g : (I →₀ ℝ)) (hg : IsG χ Y a g)
        (c : (I →₀ ℝ) → ℝ) (hc : g = ∑ z ∈ Y, c z • (P6V.lpt χ) z) :
        Q a g = ∑ z ∈ Y.filter early, c z • R z ∧
        ∀ d : (I →₀ ℝ), (∀ z ∈ Y, ¬ early z → (F16.CoxeterMatrix.geometricForm M) (R d) ((P6V.lpt χ) z) = 0) →
          (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) d) g = (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) d) ((P6V.lpt χ) a) := by
      let A := ∑ z ∈ Y.filter early, c z • (P6V.lpt χ) z
      let U := ∑ z ∈ Y.filter (fun z => ¬ early z), c z • (P6V.lpt χ) z
      have hgu : g = A + U := hc.trans (Finset.sum_filter_add_sum_filter_not Y early _).symm
      have hua (d : (I →₀ ℝ)) (hd : ∀ z ∈ Y, ¬ early z → (F16.CoxeterMatrix.geometricForm M) (R d) ((P6V.lpt χ) z) = 0) :
          (F16.CoxeterMatrix.geometricForm M) (F16.CoxeterSystem.geometricRepresentation cs T ((P6V.lpt χ) d)) U = (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) d) U := by
        apply sub_eq_zero.mp
        rw [← LinearMap.sub_apply, ← map_sub, ← neg_sub]
        change (F16.CoxeterMatrix.geometricForm M) (-(R d)) U = 0
        rw [map_neg, LinearMap.neg_apply]
        unfold U
        rw [sum_pairing]
        simp only [neg_eq_zero]
        exact Finset.sum_eq_zero fun z hz => by
          rw [hd z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2, mul_zero]
      have hAU : (F16.CoxeterMatrix.geometricForm M) (F16.CoxeterSystem.geometricRepresentation cs T A) U = (F16.CoxeterMatrix.geometricForm M) A U := by
        simp only [A, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        apply Finset.sum_congr rfl
        intro d hd
        rw [hua d (fun z hz hl => orth hY (Finset.mem_filter.mp hd).1 hz
          (Finset.mem_filter.mp hd).2 hl)]
      have h1 : (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) a) A = (F16.CoxeterMatrix.geometricForm M) g A := by
        unfold A
        rw [sum_pairing, sum_pairing]
        apply Finset.sum_congr rfl
        intro d hd
        obtain ⟨hd, he⟩ := Finset.mem_filter.mp hd
        unfold early at he
        rw [Glue.geometricForm_comm g, hg d hd, beta, ite_eq_right (by omega)]
      have h2 : (F16.CoxeterMatrix.geometricForm M) (F16.CoxeterSystem.geometricRepresentation cs T ((P6V.lpt χ) a)) U = (F16.CoxeterMatrix.geometricForm M) g U := by
        apply sub_eq_zero.mp
        rw [← LinearMap.sub_apply, ← map_sub, ← neg_sub]
        change (F16.CoxeterMatrix.geometricForm M) (-(Q a g)) U = 0
        rw [map_neg, LinearMap.neg_apply, neg_eq_zero]
        unfold U
        rw [sum_pairing]
        apply Finset.sum_eq_zero
        intro z hz
        obtain ⟨hz, hl⟩ := Finset.mem_filter.mp hz
        rw [qtest hY ha hA hg z hz, ite_eq_right hl, mul_zero]
      have hnorm : (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) a) ((P6V.lpt χ) a) = (F16.CoxeterMatrix.geometricForm M) g g := by
        obtain ⟨w', hw'⟩ := HXP6S3Aux.partner_exists hirr hY hD
        rw [g_unique hirr hY hg (fun b hb => hw' b hb a haD), Glue.geometricForm_geometricRepresentation]
      have he : F16.CoxeterSystem.geometricRepresentation cs T ((P6V.lpt χ) a) = F16.CoxeterSystem.geometricRepresentation cs T A + U := by
        have hdot : (F16.CoxeterMatrix.geometricForm M) (F16.CoxeterSystem.geometricRepresentation cs T ((P6V.lpt χ) a)) (F16.CoxeterSystem.geometricRepresentation cs T A + U) = (F16.CoxeterMatrix.geometricForm M) g g := by
          rw [map_add, Glue.geometricForm_geometricRepresentation, h1, h2, ← map_add, ← hgu]
        have hsq : (F16.CoxeterMatrix.geometricForm M) (F16.CoxeterSystem.geometricRepresentation cs T A + U) (F16.CoxeterSystem.geometricRepresentation cs T A + U) = (F16.CoxeterMatrix.geometricForm M) g g := by
          rw [hgu]
          simp only [map_add, LinearMap.add_apply, Glue.geometricForm_geometricRepresentation,
            Glue.geometricForm_comm U (F16.CoxeterSystem.geometricRepresentation cs T A), Glue.geometricForm_comm U A, hAU]
        by_contra hne
        have hp := Glue.geometricForm_pos cs _ (sub_ne_zero.mpr hne)
        simp only [map_sub, LinearMap.sub_apply, hdot, hsq,
          Glue.geometricForm_geometricRepresentation, hnorm,
          Glue.geometricForm_comm (F16.CoxeterSystem.geometricRepresentation cs T A + U) (F16.CoxeterSystem.geometricRepresentation cs T ((P6V.lpt χ) a))] at hp
        linarith only [hp]
      constructor
      · unfold Q
        rw [he, hgu, add_sub_add_right_eq_sub]
        simp only [A, R, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
      · intro d hd
        rw [← Glue.geometricForm_geometricRepresentation cs T ((P6V.lpt χ) d) ((P6V.lpt χ) a), he, map_add,
          Glue.geometricForm_geometricRepresentation, hua d hd, ← map_add, ← hgu]
    have incoming {Y : Finset (I →₀ ℝ)} (hY : Y ∈ clusters χ) {g : (I →₀ ℝ)} (hg : IsG χ Y a g)
        {b : (I →₀ ℝ)} (hb : b ∈ Y) (hk : b ∉ Kset χ Y) (he : early b) :
        ∃ E ∈ clusters χ, P6LF.flipLT χ E Y ∧ IsG χ E a g ∧
          ∃ r : (I →₀ ℝ), IsWall χ E Y r ∧ Y \ E = {b} ∧ (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) b) < 0 ∧
          ∃ d ∈ E, col χ d < col χ b ∧ 0 < (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) d) ∧
            IsG χ Y d ((P6V.lpt χ) d - (2 * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) d)) • r) := by
      obtain ⟨E, hE, r, hr, hoff, hrb, hp⟩ := incoming_at_nonK hirr hY hb hk
      obtain ⟨d, hd, _⟩ := exchange_labels hY hE (wall_symm hE hY hr) hoff
      have hm : d ∈ E \ Y := hd.symm ▸ Finset.mem_singleton_self d
      have hdE := (Finset.mem_sdiff.mp hm).1
      have hpos := hp d hm
      have hgd := crossing_changes_outgoing hirr hE hY hr hd
        (fun z hz => (Finset.mem_singleton.mp (hoff ▸ hz)).symm ▸ hrb)
      have hlt : col χ d < col χ b := by
        by_contra hn
        have h := hgd b hb
        rw [beta, ite_eq_right (by omega), map_sub, map_smul, smul_eq_mul,
          Glue.geometricForm_comm ((P6V.lpt χ) b) r, Glue.geometricForm_comm ((P6V.lpt χ) b)] at h
        linarith only [h, mul_neg_of_pos_of_neg (show 0 < 2 * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) d) by positivity) hrb]
      refine ⟨E, hE, ⟨r, hr, hp⟩, ?_, r, hr, hoff, hrb, d, hdE, hlt, hpos, hgd⟩
      intro z hz
      by_cases hzY : z ∈ Y
      · exact hg z hzY
      have heq : z = d := Finset.mem_singleton.mp (hd ▸ Finset.mem_sdiff.mpr ⟨hz, hzY⟩)
      subst z
      have hed : early d := le_trans hlt.le he
      obtain ⟨c, hc⟩ := cluster_expansion hirr hY g
      rw [beta, ite_eq_right (by unfold early at hed; omega), Glue.geometricForm_comm ((P6V.lpt χ) a)]
      apply (decomp hY g hg c hc).2
      intro z hz hl
      apply orth hE hdE _ hed hl
      by_contra hn
      exact hl ((Finset.mem_singleton.mp (hoff ▸ Finset.mem_sdiff.mpr ⟨hz, hn⟩) : z = b).symm ▸ he)
    have hXE : ∀ b ∈ X, early b → b ∈ Kset χ X := by
      intro b hb he
      by_contra hn
      obtain ⟨E, hE, hf, hg, _⟩ := incoming hX hgX hb hn he
      obtain ⟨w', hw'⟩ := HXP6S3Aux.partner_exists hirr hE hD
      have hs := hstrict E hE hf w' hw'
      have heq := g_unique hirr hE hg (fun z hz => hw' z hz a haD)
      have hm : ∑ k ∈ Kset χ C0, x k * F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) k) i ≤
          ∑ k ∈ Kset χ C0, x k * F16.CoxeterSystem.geometricRepresentation cs w' ((P6V.lpt χ) k) i := by
        apply Finset.sum_le_sum
        intro k hk
        exact mul_le_mul_of_nonneg_left (mono_g_flip hirr hE hX hf (cluster_labels hD (hkD hk))
          (fun z hz => hw' z hz k (hkD hk)) (fun z hz => hv z hz k (hkD hk)) i) (hcoeff k hk)
      simp only [y, map_sub, map_sum, map_smul, Finsupp.sub_apply, Finsupp.finsetSum_apply,
        Finsupp.smul_apply, smul_eq_mul, heq] at hs
      exact not_lt_of_ge (sub_le_sub_left hm _) hs
    have hde := (decomp hC0 g0 hg0 x hx).1
    have xearly (b : (I →₀ ℝ)) (hb : b ∈ C0) (he : early b) : 0 ≤ x b := by
      by_cases hk : b ∈ Kset χ C0
      · exact hcoeff b hk
      obtain ⟨E, hE, _, hg, r, hr, hoff, hrb, d, hd, hdb, hpos, hgd⟩ := incoming hC0 hg0 hb hk he
      have hda : col χ d < col χ a := lt_of_lt_of_le hdb he
      have hne : d ≠ a := by intro h; subst d; omega
      have h := gram_lower hirr hC0 (cluster_labels hE hd) ha hne hgd hg0
      rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        hg d hd, beta, ite_eq_right (by omega), Glue.geometricForm_comm ((P6V.lpt χ) a)] at h
      have hle := nonpos_of_mul_nonpos_right
        (show 2 * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) d) * (F16.CoxeterMatrix.geometricForm M) r g0 ≤ 0 by linarith only [h]) (by positivity)
      rw [coeff_wall_pair (wall_symm hE hC0 hr) hoff x _ hx] at hle
      exact le_of_not_gt fun hn => not_lt_of_ge hle (mul_pos_of_neg_of_neg hn hrb)
    obtain ⟨l, hl⟩ := cluster_expansion hirr hC0 ((P6V.lpt χ) a)
    have ksign (k : (I →₀ ℝ)) (hk : k ∈ Kset χ C0) (he : early k) : 0 ≤ l k := by
      obtain ⟨F, hF, r, hr, hoff, hp⟩ := K_wall χ hk
      have hkC := (Finset.mem_filter.mp hk).1
      obtain ⟨f, s, hs⟩ := support_at_clusters hirr χ
      have hneg : ∀ b ∈ F \ C0, (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) b) < 0 := by
        intro b hb
        obtain ⟨t, ht, ht'⟩ := supports_diff hirr hs hC0 hF hr hoff
        have htP := pos_of_mul_pos_left ht' hp.le
        obtain ⟨hbf, hbn⟩ := Finset.mem_sdiff.mp hb
        have hlt : (F16.CoxeterMatrix.geometricForm M) (f C0 - f F) ((P6V.lpt χ) b) < 0 := by
          rw [map_sub, LinearMap.sub_apply, (hs F hF b (cluster_labels hF hbf)).1 hbf]
          exact sub_neg.mpr ((hs C0 hC0 b (cluster_labels hF hbf)).2 hbn)
        rw [ht, map_smul, LinearMap.smul_apply, smul_eq_mul] at hlt
        exact neg_of_mul_neg_right hlt htP.le
      have hmove := crossing_changes_outgoing hirr hC0 hF hr hoff hneg
      have h := support_pairing hirr hF (cluster_labels hC0 hkC) ha hmove
      have hf := identity_partner_self hirr hD a haD k (hkD hk)
      rw [Glue.geometricRepresentation_one_apply, Glue.geometricForm_comm] at hf
      rw [← hf, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
      have hle := nonneg_of_mul_nonneg_right
        (show 0 ≤ 2 * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) k) * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) a) by linarith only [h]) (by positivity)
      rw [coeff_wall_pair hr hoff l _ hl] at hle
      exact nonneg_of_mul_nonneg_left hle hp
    have qpos (z g : (I →₀ ℝ)) (hz : z ∈ aPos cs) (he : early z) (hg : IsG χ C0 z g)
        (hle : ∀ b ∈ C0, col χ b ≤ col χ z → 0 ≤ l b) : 0 ≤ (F16.CoxeterMatrix.geometricForm M) (Q z g) ((P6V.lpt χ) a) := by
      rw [hl, sum_pairing]
      apply Finset.sum_nonneg
      intro b hb
      have ht : col χ z < χ.order := lt_of_le_of_lt he hA
      rw [qtest hC0 hz ht hg b hb]
      split_ifs with h
      · exact mul_nonneg (hle b hb h) ((rsign z b hz (cluster_labels hC0 hb) ht).1 h)
      · rw [mul_zero]
    have lpos : ∀ b ∈ C0, early b → 0 ≤ l b := by
      suffices H : ∀ n : ℕ, ∀ b ∈ C0, col χ b < n → early b → 0 ≤ l b from
        fun b hb he => H _ b hb (Nat.lt_succ_self _) he
      intro n
      induction n with
      | zero => intro b hb h; omega
      | succ n ih =>
        intro b hb hbn he
        by_cases hk : b ∈ Kset χ C0
        · exact ksign b hk he
        obtain ⟨E, hE, _, _, r, hr, hoff, hrb, d, hd, hdb, hpos, hgd⟩ := incoming hC0 hg0 hb hk he
        have hda : col χ d < col χ a := lt_of_lt_of_le hdb he
        have hdp := cluster_labels hE hd
        have hq := qpos d _ hdp hda.le hgd (fun z hz hzd =>
          ih z hz (by omega) (le_trans hzd hda.le))
        have hm := (rsign d a hdp ha (by omega)).2 hda
        have e : Q d ((P6V.lpt χ) d - (2 * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) d)) • r) = R d - (2 * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) d)) • r := by
          unfold Q R
          abel
        rw [e, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at hq
        have hle := nonpos_of_mul_nonpos_right
          (show 2 * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) d) * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) a) ≤ 0 by linarith only [hq, hm]) (by positivity)
        rw [coeff_wall_pair (wall_symm hE hC0 hr) hoff l _ hl] at hle
        exact le_of_not_gt fun hn => not_lt_of_ge hle (mul_pos_of_neg_of_neg hn hrb)
    have hqle : (F16.CoxeterMatrix.geometricForm M) (Q a g0) ((P6V.lpt χ) a) ≤ 0 := by
      rw [hde, Glue.geometricForm_comm, map_sum]
      apply Finset.sum_nonpos
      intro b hb
      obtain ⟨hb, he⟩ := Finset.mem_filter.mp hb
      rw [map_smul, smul_eq_mul, Glue.geometricForm_comm]
      apply mul_nonpos_of_nonneg_of_nonpos (xearly b hb he)
      have hbp := cluster_labels hC0 hb
      have ht : col χ b < χ.order := lt_of_le_of_lt he hA
      rcases lt_or_eq_of_le (show col χ b ≤ col χ a from he) with h | h
      · exact (rsign b a hbp ha ht).2 h
      have hne : b ≠ a := fun h => hnot (h ▸ hb)
      rw [(rot b hbp ht).2, zero_pairing_for_compat hirr hbp ha h.le
        (compat_of_near hirr hbp ha hne h.le (by omega))]
    have xzero (b : (I →₀ ℝ)) (hb : b ∈ C0) (he : early b) (hk : b ∉ Kset χ C0) : x b = 0 := by
      by_contra hn
      have hxb := lt_of_le_of_ne (xearly b hb he) (Ne.symm hn)
      have hbP := cluster_labels hC0 hb
      have ht : col χ b < χ.order := lt_of_le_of_lt he hA
      have hdiag : 0 < (F16.CoxeterMatrix.geometricForm M) (R b) ((P6V.lpt χ) b) := by
        have hne : R b ≠ 0 := by
          rw [(rot b hbP ht).2]
          exact Glue.root_ne_zero cs (Glue.geometricRepresentation_mem_roots cs _
            (F44.Vert.mem_roots_of_mem_aPos cs hbP))
        have hp := Glue.geometricForm_pos cs _ hne
        simp only [R, map_sub, LinearMap.sub_apply, Glue.geometricForm_geometricRepresentation,
          Glue.geometricForm_comm (F16.CoxeterSystem.geometricRepresentation cs T ((P6V.lpt χ) b)) ((P6V.lpt χ) b)] at hp ⊢
        linarith only [hp]
      have hq : 0 < (F16.CoxeterMatrix.geometricForm M) (Q a g0) ((P6V.lpt χ) b) := by
        rw [hde, Glue.geometricForm_comm, map_sum]
        apply Finset.sum_pos'
        · intro z hz
          obtain ⟨hz, hez⟩ := Finset.mem_filter.mp hz
          rw [map_smul, smul_eq_mul, Glue.geometricForm_comm]
          apply mul_nonneg (xearly z hz hez)
          have hzp := cluster_labels hC0 hz
          have hzt : col χ z < χ.order := lt_of_le_of_lt hez hA
          rcases le_or_gt (col χ b) (col χ z) with h | h
          · exact (rsign z b hzp hbP hzt).1 h
          have hc := ((F16.CpfApi.mem_gammaC_iff χ C0).mp
            (HXP6S3Aux.mem_clusters_iff.mp hC0).1).2 z hz b hb (by intro e; subst z; omega)
          rw [(rot z hzp hzt).2, zero_pairing_for_compat hirr hzp hbP h.le hc]
        · refine ⟨b, Finset.mem_filter.mpr ⟨hb, he⟩, ?_⟩
          rw [map_smul, smul_eq_mul, Glue.geometricForm_comm]
          exact mul_pos hxb hdiag
      have hlb : l b = 0 := by
        apply le_antisymm _ (lpos b hb he)
        by_contra! h
        apply not_lt_of_ge hqle
        rw [hl, sum_pairing]
        apply Finset.sum_pos' _ ⟨b, hb, mul_pos h hq⟩
        intro z hz
        rw [qtest hC0 ha hA hg0 z hz]
        split_ifs with hz'
        · exact mul_nonneg (lpos z hz hz') ((rsign a z ha (cluster_labels hC0 hz) hA).1 hz')
        · rw [mul_zero]
      obtain ⟨E, hE, _, hg, r, hr, hoff, hrb, d, hd, hdb, hpos, hgd⟩ := incoming hC0 hg0 hb hk he
      have hra := coeff_wall_pair (wall_symm hE hC0 hr) hoff l _ hl
      rw [hlb, zero_mul] at hra
      have hda : col χ d < col χ a := lt_of_lt_of_le hdb he
      have hdp := cluster_labels hE hd
      have hq' := qpos d _ hdp hda.le hgd (fun z hz hzd => lpos z hz (le_trans hzd hda.le))
      have e : Q d ((P6V.lpt χ) d - (2 * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) d)) • r) = R d - (2 * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) d)) • r := by
        unfold Q R
        abel
      rw [e, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hra,
        mul_zero, sub_zero] at hq'
      have hub : (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) d - (2 * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) d)) • r) g0 ≤ (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) d) ((P6V.lpt χ) a) := by
        by_cases hsep : col χ d + 2 ≤ col χ a
        · have h := (gramBounds hirr C0 hC0 d hdp a ha
            hsep (by omega) _ _ hgd hg0).2
          rw [(rot d hdp (by omega)).1] at h
          unfold R at hq'
          rw [map_sub, LinearMap.sub_apply] at hq'
          exact h.trans (sub_nonneg.mp hq')
        have hc := compat_of_near hirr hdp ha (by intro h; subst d; omega) hda.le (by omega)
        have hface : ({d, a} : Finset (I →₀ ℝ)) ∈ gammaC χ := by
          apply (F16.CpfApi.mem_gammaC_iff χ _).mpr
          constructor
          · intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hdp
            · exact ha
          · intro z hz t ht hzt
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz ht
            rcases hz with hz | hz <;> rcases ht with ht | ht
            · exact (hzt (hz.trans ht.symm)).elim
            · simpa [hz, ht] using hc
            · simpa [hz, ht] using ((F49.compat_c1 cs χ).1 d hdp a ha).mp hc
            · exact (hzt (hz.trans ht.symm)).elim
        obtain ⟨F, hF, hs⟩ := extend_face hface
        obtain ⟨w', hw'⟩ := HXP6S3Aux.partner_exists hirr hC0 hF
        rw [g_unique hirr hC0 hgd (fun z hz => hw' z hz d (hs (by simp))),
          g_unique hirr hC0 hg0 (fun z hz => hw' z hz a (hs (by simp))),
          Glue.geometricForm_geometricRepresentation]
      rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hg d hd,
        beta, ite_eq_right (by omega), Glue.geometricForm_comm ((P6V.lpt χ) a),
        coeff_wall_pair (wall_symm hE hC0 hr) hoff x _ hx] at hub
      linarith only [hub, mul_neg_of_pos_of_neg (show 0 < 2 * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) d) by positivity)
        (mul_neg_of_pos_of_neg hxb hrb)]
    let S := (Kset χ C0).filter early
    have hSC : S ⊆ C0 := fun k hk => (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1
    have hSK : S ⊆ Kset χ C0 := Finset.filter_subset _ _
    have hqr : Q a g0 = ∑ k ∈ S, x k • R k := by
      rw [hde]
      symm
      apply Finset.sum_subset
      · exact fun k hk => Finset.mem_filter.mpr ⟨hSC hk, (Finset.mem_filter.mp hk).2⟩
      · intro z hz hn
        obtain ⟨hz, he⟩ := Finset.mem_filter.mp hz
        rw [xzero z hz he (fun hk => hn (Finset.mem_filter.mpr ⟨hk, he⟩)), zero_smul]
    have test (b : (I →₀ ℝ)) (hb : b ∈ X) (he : early b) :
        ∃ H : (I →₀ ℝ), (∀ z ∈ C0, (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) z) H = beta χ z b) ∧ (F16.CoxeterMatrix.geometricForm M) g0 H ≤ (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) a) ((P6V.lpt χ) b) := by
      have hbp := cluster_labels hX hb
      unfold early at he
      by_cases hsmall : col χ b < 2
      · refine ⟨(P6V.lpt χ) b, fun z _ => ?_, ?_⟩
        · rw [beta, ite_eq_right (by omega)]
        · have h := support_pairing hirr hC0 ha hbp hg0
          rwa [beta, ite_eq_right (by omega)] at h
      let n := col χ b - 2
      have hn : n + 2 = col χ b := by unfold n; omega
      have hlev := F72.Rot.levelsL1_of cs hirr χ
      have hbl := (column_data (χ := χ) hirr hbp).2
      have him := hlev.2.2 n (by omega)
      rw [hn, Nat.mod_eq_of_lt (by omega : col χ b < χ.order + 2)] at him
      rw [← him] at hbl
      obtain ⟨t, htl, htb⟩ := hbl
      have htp := hlev.1 n (by omega) htl
      have htc := HXP6S3Aux.col_eq_at_level hirr (show n ≤ χ.order + 1 by omega) htl
      have hrot : F16.CoxeterSystem.geometricRepresentation cs T ((P6V.lpt χ) t) = (P6V.lpt χ) b := by rw [← (rot t htp (by omega)).1, htb]
      obtain ⟨H, hH⟩ := exists_g hirr hC0 htp
      refine ⟨H, ?_, ?_⟩
      · intro z hz
        rw [hH z hz, beta, beta]
        by_cases h : col χ t + 2 ≤ col χ z
        · rw [ite_eq_left h, ite_eq_right (by omega), htb, Glue.geometricForm_comm]
        rw [ite_eq_right h]
        by_cases h' : col χ z + 2 ≤ col χ b
        · rw [ite_eq_left h', (rot z (cluster_labels hC0 hz) (by omega)).1,
            ← hrot, Glue.geometricForm_geometricRepresentation, Glue.geometricForm_comm]
        rw [ite_eq_right h']
        have hzp := cluster_labels hC0 hz
        have hc := compat_of_near hirr htp hzp (by intro e; subst z; omega)
          (by omega : col χ t ≤ col χ z) (by omega)
        have ho : (F16.CoxeterMatrix.geometricForm M) (R t) ((P6V.lpt χ) z) = 0 := by
          rw [(rot t htp (by omega)).2]
          exact zero_pairing_for_compat hirr htp hzp (by omega) hc
        unfold R at ho
        rw [map_sub, LinearMap.sub_apply, hrot] at ho
        rw [Glue.geometricForm_comm ((P6V.lpt χ) z)]
        exact sub_eq_zero.mp ho
      · have h := (gramBounds hirr C0 hC0 t htp a ha
          (by omega) (by omega) H g0 hH hg0).2
        rw [htb, Glue.geometricForm_comm H, Glue.geometricForm_comm ((P6V.lpt χ) b)] at h
        exact h
    let Z := F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) a) - g0 + ∑ k ∈ S, x k • ((P6V.lpt χ) k - F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) k))
    have zearly (b : (I →₀ ℝ)) (hb : b ∈ X) (he : early b) : 0 ≤ (F16.CoxeterMatrix.geometricForm M) Z ((P6V.lpt χ) b) := by
      obtain ⟨H, hH, hupp⟩ := test b hb he
      have hh : (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) b - H) g0 =
          ∑ k ∈ S, x k * (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) b) ((P6V.lpt χ) k - F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) k)) := by
        rw [hx, sum_pairing]
        calc
          _ = ∑ k ∈ S, x k * (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) b - H) ((P6V.lpt χ) k) := by
            symm
            apply Finset.sum_subset hSC
            intro k hk hn
            by_cases he' : early k
            · rw [xzero k hk he' (fun h => hn (Finset.mem_filter.mpr ⟨h, he'⟩)), zero_mul]
            · unfold early at he' he
              rw [map_sub, LinearMap.sub_apply, Glue.geometricForm_comm H, hH k hk, beta,
                ite_eq_right (by omega), Glue.geometricForm_comm ((P6V.lpt χ) b), sub_self, mul_zero]
          _ = _ := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [map_sub, LinearMap.sub_apply, map_sub, Glue.geometricForm_comm H, hH k (hSC hk),
              hv b hb k (hkD (hSK hk))]
      unfold Z
      rw [Glue.geometricForm_comm, map_add, map_sub, hgX b hb, beta,
        ite_eq_right (by unfold early at he; omega), map_sum]
      simp only [map_smul, smul_eq_mul]
      rw [← hh, map_sub, LinearMap.sub_apply, Glue.geometricForm_comm H]
      linarith only [hupp]
    have zlate (b : (I →₀ ℝ)) (hb : b ∈ X) (he : ¬ early b) : (F16.CoxeterMatrix.geometricForm M) Z ((P6V.lpt χ) b) = 0 := by
      have e : Z = Q a (F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) a)) - ∑ k ∈ S, x k • Q k (F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) k)) := by
        have eq : F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) a) - g0 = Q a (F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) a)) - Q a g0 := by
          unfold Q
          abel
        unfold Z
        rw [eq, hqr]
        have hsum' : (∑ k ∈ S, x k • ((P6V.lpt χ) k - F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) k))) =
            (∑ k ∈ S, x k • R k) - ∑ k ∈ S, x k • Q k (F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) k)) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro k hk
          rw [← smul_sub]
          unfold R Q
          rw [sub_sub_sub_cancel_right]
        rw [hsum']
        abel
      rw [e, map_sub, LinearMap.sub_apply, qtest hX ha hA hgX b hb,
        ite_eq_right he, Glue.geometricForm_comm, map_sum]
      suffices h : (∑ k ∈ S, (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) b) (x k • Q k (F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) k)))) = 0 by rw [h, sub_zero]
      apply Finset.sum_eq_zero
      intro k hk
      have he' : early k := (Finset.mem_filter.mp hk).2
      have hkP := cluster_labels hC0 (hSC hk)
      have hkG : IsG χ X k (F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) k)) := fun z hz => hv z hz k (hkD (hSK hk))
      unfold early at he he'
      rw [map_smul, smul_eq_mul, Glue.geometricForm_comm, qtest hX hkP (by omega) hkG b hb,
        ite_eq_right (by omega), mul_zero]
    have zi : 0 ≤ Z i := by
      obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights cs
      obtain ⟨c, hc⟩ := cluster_expansion hirr hX (ω i)
      rw [← F44.Orth.form_weight hω, hc, sum_pairing]
      apply Finset.sum_nonneg
      intro b hb
      by_cases he : early b
      · obtain ⟨E, _, r, hr, hoff, hp⟩ := K_wall χ (hXE b hb he)
        have ht := coeff_wall_pair hr hoff c (ω i) hc
        rw [F44.Orth.form_weight hω] at ht
        have hci : 0 ≤ c b := nonneg_of_mul_nonneg_left (ht ▸ hr.2.2.1.2 i) hp
        exact mul_nonneg hci (zearly b hb he)
      · rw [zlate b hb he, mul_zero]
    have hle : ∑ k ∈ S, x k * ((P6V.lpt χ) k i - F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) k) i) ≤
        ∑ k ∈ Kset χ C0, x k * ((P6V.lpt χ) k i - F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) k) i) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hSK
      intro k hk _
      exact mul_nonneg (hcoeff k hk) (sub_nonneg.mpr (g_le_label hirr hX
        (cluster_labels hD (hkD hk)) (fun z hz => hv z hz k (hkD hk)) i))
    simp only [Z, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib] at zi hle
    simp only [p, y, map_sub, map_sum, map_smul, Finsupp.sub_apply, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul]
    linarith only [zi, hle]
  · simp only [p, y, map_sub, map_sum, map_smul, Finsupp.sub_apply,
      Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    exact sub_le_sub (le_of_not_gt hdrop) hsum

private theorem dominanceStatement (hirr : IsIrreducible M) :
    ∀ C0 ∈ clusters χ, ∀ a ∈ aPos cs, a ∉ C0 → insert a (Kset χ C0) ∈ gammaC χ →
      ∃ ν : (I →₀ ℝ) → ℝ,
        (∀ k ∈ Kset χ C0, 0 ≤ ν k) ∧
        (∀ g0 : (I →₀ ℝ), IsG χ C0 a g0 → ∀ x : (I →₀ ℝ) → ℝ, g0 = ∑ b ∈ C0, x b • lpt χ b →
          ∀ k ∈ Kset χ C0, ν k ≤ x k) ∧
        (∀ C ∈ clusters χ, ∀ g g0 : (I →₀ ℝ), IsG χ C a g → IsG χ C0 a g0 →
          ∀ h : (I →₀ ℝ) → (I →₀ ℝ), (∀ k ∈ Kset χ C0, IsG χ C k (h k)) →
          ∀ i, (lpt χ a - g) i ≤ (lpt χ a - g0) i + ∑ k ∈ Kset χ C0, ν k * (lpt χ k - h k) i) := by
  intro C0 hC0 a ha hnot hac
  obtain ⟨gBase, hgBase⟩ := exists_g hirr hC0 ha
  obtain ⟨x, hx⟩ := cluster_expansion hirr hC0 gBase
  have hcoeff := dominance_coefficients hirr hC0 ha
    hac hgBase x hx
  refine ⟨x, hcoeff, ?_, ?_⟩
  · intro g0 hg0 y hy k hk
    obtain ⟨D, _, r, hr, hoff, hpos⟩ := K_wall χ hk
    have he := g_unique hirr hC0 hg0 hgBase
    have h1 := coeff_wall_pair hr hoff x gBase hx
    have h2 := coeff_wall_pair hr hoff y g0 hy
    rw [he, h1] at h2
    exact le_of_eq (mul_right_cancel₀ hpos.ne' h2)
  · intro C hC g g0 hg hg0 h hh i
    have he := g_unique hirr hC0 hg0 hgBase
    rw [he]
    simp only [Finsupp.sub_apply]
    by_cases hbelow : Relation.ReflTransGen (fun X Y =>
      X ∈ P6V.clusters χ ∧ Y ∈ P6V.clusters χ ∧ P6LF.flipLT χ X Y) C C0
    · have hcomp := mono_g_order hirr hC hbelow ha hg hgBase i
      have hsum : 0 ≤ ∑ k ∈ P6DOM.Kset χ C0, x k * ((P6V.lpt χ k) i - (h k) i) := by
        apply Finset.sum_nonneg
        intro k hk
        have hkA := cluster_labels hC0 (Finset.mem_filter.mp hk).1
        exact mul_nonneg (hcoeff k hk)
          (sub_nonneg.mpr (g_le_label hirr hC hkA (hh k hk) i))
      linarith
    · by_cases hflip : P6LF.flipLT χ C0 C
      · have hw := dominance_across_flip hirr hC0 hC hflip
          hac
          hgBase hg x hx h hh i
        linarith
      · obtain ⟨D, hD, hsub⟩ := extend_face hac
        have haD := hsub (Finset.mem_insert_self a _)
        have hkD : P6DOM.Kset χ C0 ⊆ D := fun k hk => hsub (Finset.mem_insert_of_mem hk)
        obtain ⟨v, hv⟩ := HXP6S3Aux.partner_exists hirr hC hD
        have hcomp := residual_comparison hirr hC0 hD ha hnot haD hkD
          hgBase x hx hcoeff i hC hv
        have heq : F16.CoxeterSystem.geometricRepresentation cs v (P6V.lpt χ a - ∑ k ∈ P6DOM.Kset χ C0, x k • P6V.lpt χ k) =
            g - ∑ k ∈ P6DOM.Kset χ C0, x k • h k := by
          have he1 := g_unique hirr hC hg (fun b hb => hv b hb a haD)
          rw [map_sub, he1, map_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro k hk
          rw [map_smul, g_unique hirr hC (hh k hk) (fun b hb => hv b hb k (hkD hk))]
        rw [heq] at hcomp
        simp only [Finsupp.sub_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at hcomp
        simp only [mul_sub, Finset.sum_sub_distrib]
        linarith only [hcomp]

private theorem partner_coord_le_label [DecidableEq I] (hirr : IsIrreducible M)
    {C D : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ)
    {ρ : W} (hρ : Partner χ C D ρ) {a : I →₀ ℝ} (ha : a ∈ D) (i : I) :
    (F16.CoxeterSystem.geometricRepresentation cs ρ (lpt χ a)) i ≤ lpt χ a i := by
  have hlevels := F72.Rot.levelsL1_of cs hirr χ
  have hterminal (hcol : χ.order ≤ col χ a) : F16.CoxeterSystem.geometricRepresentation cs ρ (lpt χ a) = lpt χ a := by
    apply HXP6JUAux.eq_of_cluster_pairings hirr hC
    intro b hb
    have hbpos := ((CpfApi.mem_gammaC_iff χ C).mp (cluster_iff_full_face.mp hC).1).1 hb
    obtain ⟨j, ⟨hj, hbj⟩, _⟩ := hlevels.2.1 b hbpos
    have he := HXP6S3Aux.col_eq_at_level hirr hj hbj
    rw [hρ b hb a ha, beta, ite_eq_right (show ¬ col χ a + 2 ≤ col χ b by omega),
      F16.Glue.geometricForm_comm]
  obtain ⟨hwhite, hblack⟩ := F44.top_levels cs χ hlevels
  by_cases hw : ∃ j, χ.colour j = false ∧ a = simpleRoot j
  · have hl : a ∈ lev χ χ.order := by rw [hwhite]; exact hw
    simp only [hterminal (HXP6S3Aux.col_eq_at_level hirr (Nat.le_succ _) hl).ge, le_refl]
  by_cases hb : ∃ j, χ.colour j = true ∧ a = -simpleRoot j
  · have hl : a ∈ lev χ (χ.order + 1) := by rw [hblack]; exact hb
    have he := HXP6S3Aux.col_eq_at_level hirr le_rfl hl
    simp only [hterminal (by omega), le_refl]
  have hapos := ((CpfApi.mem_gammaC_iff χ D).mp (cluster_iff_full_face.mp hD).1).1 ha
  exact sub_nonneg.mp (by simpa only [Finsupp.sub_apply] using
    (coordinateBounds hirr C hC a hapos hw hb _ (fun b hb' => hρ b hb' a ha) i).1)

private theorem covered_at_negative_base (hirr : IsIrreducible M)
 {C0 : Finset (I →₀ ℝ)} (hC0 : C0 ∈ clusters χ)
    (A : SheetCharts χ C0) {v : (I →₀ ℝ)} (hv : ∀ a ∈ C0, SheetCharts.coord A C0 v a < 0) :
    coveredCharts A v = {C0} := by
  classical
  let K := P6DOM.Kset χ C0
  have hK0 : K ⊆ C0 := Finset.filter_subset _ _
  ext D
  rw [Finset.mem_singleton]
  change (D ∈ (clusters χ).filter _) ↔ D = C0
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hD, hKD, hSign⟩
    let w := SheetCharts.partner A D
    let p := SheetCharts.coord A D v
    let j := D ∩ C0
    let U := D \ C0
    let y := ∑ a ∈ j, p a • lpt χ a
    let z := ∑ a ∈ U, p a • lpt χ a
    have hpa (a : (I →₀ ℝ)) (ha : a ∈ U) : 0 < p a := by
      obtain ⟨haD, ha0⟩ := Finset.mem_sdiff.mp ha
      have haK : a ∉ K := fun hk => ha0 (hK0 hk)
      simpa only [signedCoord, ite_eq_right ha0, p] using hSign a (Finset.mem_sdiff.mpr ⟨haD, haK⟩)
    have hyz : v = F16.CoxeterSystem.geometricRepresentation cs w z + y := by
      let f (a : (I →₀ ℝ)) := p a • F16.CoxeterSystem.geometricRepresentation cs w (lpt χ a)
      have hsplit : D \ j = U := Finset.sdiff_inter_self_left D C0
      have hs : (∑ a ∈ U, f a) + ∑ a ∈ j, f a = ∑ a ∈ D, f a := by
        rw [← hsplit, Finset.sum_sdiff (Finset.inter_subset_left (s₁ := D) (s₂ := C0))]
      have hY : (∑ a ∈ j, f a) = y := by
        apply Finset.sum_congr rfl
        intro a ha
        obtain ⟨haD, haC⟩ := Finset.mem_inter.mp ha
        dsimp only [f, w]
        rw [partner_fixes_common_label (SheetCharts.paired A D hD) haC haD]
      have hZ : (∑ a ∈ U, f a) = F16.CoxeterSystem.geometricRepresentation cs w z := by simp only [z, f, map_sum, map_smul]
      rw [hY, hZ] at hs
      exact (SheetCharts.expand A D hD v).trans hs.symm
    let q (b : (I →₀ ℝ)) := SheetCharts.coord A C0 v b - if b ∈ D then p b else 0
    have hY : y = ∑ b ∈ C0, (if b ∈ D then p b else 0) • lpt χ b := by
      have he : j = C0.filter (fun b => b ∈ D) := by
        ext b
        simp only [j, Finset.mem_inter, Finset.mem_filter, and_comm]
      dsimp only [y]
      rw [he, Finset.sum_filter]
      exact Finset.sum_congr rfl fun b _ => by
        by_cases hb : b ∈ D <;> simp [hb]
    have hzExpand : F16.CoxeterSystem.geometricRepresentation cs w z = ∑ b ∈ C0, q b • lpt χ b := by
      calc
        _ = v - y := eq_sub_of_add_eq hyz.symm
        _ = _ := by
          conv_lhs => rw [base_chart_expand hC0 A v, hY]
          simp only [q, sub_smul, Finset.sum_sub_distrib]
    have hdiff (b : (I →₀ ℝ)) (hb : b ∈ C0) : 0 ≤ (F16.CoxeterMatrix.geometricForm M) (lpt χ b) (F16.CoxeterSystem.geometricRepresentation cs w z - z) := by
      simp only [z, map_sub, map_sum, map_smul, smul_eq_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_nonneg
      intro a ha
      have haD := (Finset.mem_sdiff.mp ha).1
      have hapos := ((CpfApi.mem_gammaC_iff χ D).mp (cluster_iff_full_face.mp hD).1).1 haD
      have ht := sub_pairing hirr hC0 hapos (fun c hc => SheetCharts.paired A D hD c hc a haD) hb
      have hn : (F16.CoxeterMatrix.geometricForm M) (lpt χ a - F16.CoxeterSystem.geometricRepresentation cs w (lpt χ a)) (lpt χ b) ≤ 0 := by
        rw [ht]
        split <;> simp
      rw [map_sub, LinearMap.sub_apply, F16.Glue.geometricForm_comm (lpt χ a),
        F16.Glue.geometricForm_comm (F16.CoxeterSystem.geometricRepresentation cs w (lpt χ a))] at hn
      rw [← mul_sub]
      exact mul_nonneg (hpa a ha).le (by linarith only [hn])
    have hGram : (F16.CoxeterMatrix.geometricForm M) (F16.CoxeterSystem.geometricRepresentation cs w z) (F16.CoxeterSystem.geometricRepresentation cs w z - z) ≤ 0 := by
      calc
        _ = (F16.CoxeterMatrix.geometricForm M) (∑ b ∈ C0, q b • lpt χ b) (F16.CoxeterSystem.geometricRepresentation cs w z - z) :=
          congrArg (fun l => (F16.CoxeterMatrix.geometricForm M) l (F16.CoxeterSystem.geometricRepresentation cs w z - z)) hzExpand
        _ ≤ 0 := by
          simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
          apply Finset.sum_nonpos
          intro b hb
          by_cases hbD : b ∈ D
          · have he := F16.Glue.geometricForm_geometricRepresentation cs w (lpt χ b) z
            change (F16.CoxeterMatrix.geometricForm M) (F16.CoxeterSystem.geometricRepresentation cs (SheetCharts.partner A D) (lpt χ b)) (F16.CoxeterSystem.geometricRepresentation cs w z) = _ at he
            rw [partner_fixes_common_label (SheetCharts.paired A D hD) hb hbD] at he
            rw [map_sub, he, sub_self, mul_zero]
          · exact mul_nonpos_of_nonpos_of_nonneg
              (by simpa only [q, ite_eq_right hbD, sub_zero] using (hv b hb).le) (hdiff b hb)
    have hzEq : F16.CoxeterSystem.geometricRepresentation cs w z = z := by
      by_contra hn
      have hpos := F16.Glue.geometricForm_pos cs _ (sub_ne_zero.mpr hn)
      have hnorm := F16.Glue.geometricForm_geometricRepresentation cs w z z
      rw [LinearMap.BilinForm.sub_left, LinearMap.BilinForm.sub_right,
        LinearMap.BilinForm.sub_right, F16.Glue.geometricForm_comm z (F16.CoxeterSystem.geometricRepresentation cs w z), hnorm] at hpos
      rw [map_sub, hnorm] at hGram
      linarith only [hGram, hpos]
    have hsub : D ⊆ C0 := by
      intro a haD
      by_contra ha0
      have haU : a ∈ U := Finset.mem_sdiff.mpr ⟨haD, ha0⟩
      have hface := (cluster_iff_full_face.mp hD).1
      have hapos := ((CpfApi.mem_gammaC_iff χ D).mp hface).1 haD
      have hac : insert a K ∈ gammaC χ :=
        (CpfApi.gammaC_isComplex cs χ).2 D hface _ (Finset.insert_subset_iff.mpr ⟨haD, hKD⟩)
      have hg : P6DOM.IsG χ C0 a (F16.CoxeterSystem.geometricRepresentation cs w (lpt χ a)) := fun b hb => SheetCharts.paired A D hD b hb a haD
      have hex := base_chart_expand hC0 A (F16.CoxeterSystem.geometricRepresentation cs w (lpt χ a))
      have hn := dominance_coefficients hirr hC0 hapos hac hg _ hex
      obtain ⟨i, hdrop⟩ := base_drop hirr hC0 hD haD ha0 hg _ hex hn
      have hpos : 0 < ∑ b ∈ U, p b * (lpt χ b i - (F16.CoxeterSystem.geometricRepresentation cs w (lpt χ b)) i) :=
        Finset.sum_pos'
          (fun b hb => mul_nonneg (hpa b hb).le
            (sub_nonneg.mpr (partner_coord_le_label hirr hC0 hD (SheetCharts.paired A D hD)
              (Finset.mem_sdiff.mp hb).1 i)))
          ⟨a, haU, mul_pos (hpa a haU) (sub_pos.mpr hdrop)⟩
      have he := congrArg (fun x : (I →₀ ℝ) => x i) hzEq
      simp only [z, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finsupp.smul_apply, smul_eq_mul] at he
      simp only [mul_sub, Finset.sum_sub_distrib, he, sub_self, lt_self_iff_false] at hpos
    exact Finset.eq_of_subset_of_card_le hsub (by
      rw [HXP6S3Aux.card_of_mem_clusters hC0, HXP6S3Aux.card_of_mem_clusters hD])
  · rintro rfl
    exact ⟨hC0, hK0, fun a ha => by
      have ha0 := (Finset.mem_sdiff.mp ha).1
      simpa only [signedCoord, ite_eq_left ha0, neg_pos] using hv a ha0⟩

private theorem sheet_coordinates (hirr : IsIrreducible M)
    {C0 : Finset (I →₀ ℝ)} (hC0 : C0 ∈ clusters χ) {θ : (I →₀ ℝ)}
    (hθ : ∀ i : I, 0 < (F16.CoxeterMatrix.geometricForm M) θ (simpleRoot i)) (u : W) :
    let K := P6DOM.Kset χ C0
    ∃ D ∈ clusters χ, K ⊆ D ∧ D \ K ⊆ P6DOM.linkVerts χ K ∧ ∃ ρ₀ : W,
      Partner χ C0 D ρ₀ ∧ ∃ q : (I →₀ ℝ) → ℝ,
        F16.CoxeterSystem.geometricRepresentation cs u θ = ∑ a ∈ D, q a • F16.CoxeterSystem.geometricRepresentation cs ρ₀ (lpt χ a) ∧
        ∀ a ∈ D \ K, if a ∈ C0 then q a < 0 else 0 < q a := by
  classical
  let K := P6DOM.Kset χ C0
  obtain ⟨A⟩ := exists_sheetCharts hirr hC0
  obtain ⟨u₀, hu₀⟩ := exists_orbit_with_negative_coordinates hirr hC0 A hθ
  have hParity : ∀ w : W, (coveredCharts A (F16.CoxeterSystem.geometricRepresentation cs w θ)).card % 2 =
      (coveredCharts A (F16.CoxeterSystem.geometricRepresentation cs (1 : W) θ)).card % 2 := by
    intro w
    apply cs.simple_induction_right (p := fun w =>
      (coveredCharts A (F16.CoxeterSystem.geometricRepresentation cs w θ)).card % 2 = (coveredCharts A (F16.CoxeterSystem.geometricRepresentation cs (1 : W) θ)).card % 2)
    · rfl
    · intro w i h
      exact (covered_parity_across hirr hC0 A hθ w i).symm.trans h
  have hOdd := (hParity u).trans (hParity u₀).symm
  rw [covered_at_negative_base hirr hC0 A hu₀, Finset.card_singleton] at hOdd
  obtain ⟨D, hD⟩ := Finset.card_pos.mp (show 0 < (coveredCharts A (F16.CoxeterSystem.geometricRepresentation cs u θ)).card by omega)
  change D ∈ (clusters χ).filter _ at hD
  obtain ⟨hD, hKD, hSign⟩ := Finset.mem_filter.mp hD
  refine ⟨D, hD, hKD, ?_, SheetCharts.partner A D, SheetCharts.paired A D hD, SheetCharts.coord A D (F16.CoxeterSystem.geometricRepresentation cs u θ),
    SheetCharts.expand A D hD _, ?_⟩
  · intro a ha
    obtain ⟨haD, haK⟩ := Finset.mem_sdiff.mp ha
    have hface := (cluster_iff_full_face.mp hD).1
    exact Finset.mem_filter.mpr
      ⟨((CpfApi.mem_gammaC_iff χ D).mp hface).1 haD, haK,
        (CpfApi.gammaC_isComplex cs χ).2 D hface (insert a K)
          (Finset.insert_subset_iff.mpr ⟨haD, hKD⟩)⟩
  · intro a ha
    by_cases ha0 : a ∈ C0 <;>
      simpa only [signedCoord, ha0, ite_true, ite_false, neg_pos] using hSign a ha

private theorem sheet_loss_bounds
    (hirr : IsIrreducible M)
    {C0 D : Finset (I →₀ ℝ)} (hC0 : C0 ∈ clusters χ) (hD : D ∈ clusters χ)
    {ρ₀ : W} (hρ₀ : Partner χ C0 D ρ₀)
    (hKD : P6DOM.Kset χ C0 ⊆ D)
    (hlink : D \ P6DOM.Kset χ C0 ⊆ P6DOM.linkVerts χ (P6DOM.Kset χ C0))
    (coord : (I →₀ ℝ) →ₗ[ℝ] ((I →₀ ℝ) → ℝ))
    (expand : ∀ v : (I →₀ ℝ), v = ∑ b ∈ C0, coord v b • lpt χ b)
    (hBasis : ∀ a ∈ C0, ∀ k ∈ C0, coord (lpt χ a) k = if k = a then 1 else 0)
    (q : (I →₀ ℝ) → ℝ)
    (hSign : ∀ a ∈ D \ P6DOM.Kset χ C0, if a ∈ C0 then q a < 0 else 0 < q a) :
    let K := P6DOM.Kset χ C0
    ∃ labelPoint : (I →₀ ℝ) → (I →₀ ℝ) → ℝ,
      (∀ a ∈ D \ K, ∀ k ∈ K, labelPoint a k ≤ q a * coord (F16.CoxeterSystem.geometricRepresentation cs ρ₀ (lpt χ a)) k) ∧
      ∀ C ∈ clusters χ, ∀ ρ : W, Partner χ C D ρ → ∀ a ∈ D \ K, ∀ i : I,
        -(∑ k ∈ K, labelPoint a k * (lpt χ k i - (F16.CoxeterSystem.geometricRepresentation cs ρ (lpt χ k)) i)) ≤
          q a * ((F16.CoxeterSystem.geometricRepresentation cs ρ (lpt χ a)) i - (F16.CoxeterSystem.geometricRepresentation cs ρ₀ (lpt χ a)) i) := by
  classical
  let K := P6DOM.Kset χ C0
  have hKC0 : K ⊆ C0 := Finset.filter_subset _ _
  have perLabel (a : (I →₀ ℝ)) (ha : a ∈ D \ K) :
      ∃ labelPoint : (I →₀ ℝ) → ℝ, (∀ k ∈ K, labelPoint k ≤ q a * coord (F16.CoxeterSystem.geometricRepresentation cs ρ₀ (lpt χ a)) k) ∧
        ∀ C ∈ clusters χ, ∀ ρ : W, Partner χ C D ρ → ∀ i : I,
          -(∑ k ∈ K, labelPoint k * (lpt χ k i - (F16.CoxeterSystem.geometricRepresentation cs ρ (lpt χ k)) i)) ≤
            q a * ((F16.CoxeterSystem.geometricRepresentation cs ρ (lpt χ a)) i - (F16.CoxeterSystem.geometricRepresentation cs ρ₀ (lpt χ a)) i) := by
    obtain ⟨haD, haK⟩ := Finset.mem_sdiff.mp ha
    by_cases ha0 : a ∈ C0
    · have hfix := partner_fixes_common_label hρ₀ ha0 haD
      have hq : q a < 0 := by simpa only [ite_eq_left ha0] using hSign a ha
      refine ⟨fun _ => 0, ?_, ?_⟩
      · intro k hk
        have hne : k ≠ a := fun he => haK (he ▸ hk)
        simp only [hfix, hBasis a ha0 k (hKC0 hk), ite_eq_right hne, mul_zero, le_refl]
      · intro C hC ρ hρ i
        have hdiff := sub_nonpos.mpr (partner_coord_le_label hirr hC hD hρ haD i)
        simpa only [zero_mul, Finset.sum_const_zero, neg_zero, hfix] using
          mul_nonneg_of_nonpos_of_nonpos hq.le hdiff
    · have hq : 0 < q a := by simpa only [ite_eq_right ha0] using hSign a ha
      have halink := hlink ha
      unfold P6DOM.linkVerts at halink
      obtain ⟨hapos, _, hface⟩ := Finset.mem_filter.mp halink
      obtain ⟨ν, _, hνUpper, hνLoss⟩ := dominanceStatement hirr C0 hC0 a hapos ha0 hface
      have hg0 : P6DOM.IsG χ C0 a (F16.CoxeterSystem.geometricRepresentation cs ρ₀ (lpt χ a)) := fun b hb => hρ₀ b hb a haD
      refine ⟨fun k => q a * ν k, ?_, ?_⟩
      · intro k hk
        exact mul_le_mul_of_nonneg_left (hνUpper _ hg0 _ (expand _) k hk) hq.le
      · intro C hC ρ hρ i
        have hn := hνLoss C hC _ _ (fun b hb => hρ b hb a haD) hg0
          (fun k => F16.CoxeterSystem.geometricRepresentation cs ρ (lpt χ k)) (fun k hk b hb => hρ b hb k (hKD hk)) i
        simp only [Finsupp.sub_apply] at hn
        have hd :
            -(∑ k ∈ K, ν k * (lpt χ k i - (F16.CoxeterSystem.geometricRepresentation cs ρ (lpt χ k)) i)) ≤
              (F16.CoxeterSystem.geometricRepresentation cs ρ (lpt χ a)) i - (F16.CoxeterSystem.geometricRepresentation cs ρ₀ (lpt χ a)) i := by
          linarith only [hn]
        simpa only [mul_neg, Finset.mul_sum, mul_assoc] using mul_le_mul_of_nonneg_left hd hq.le
  let labelPoint (a k : (I →₀ ℝ)) := if ha : a ∈ D \ K then (perLabel a ha).choose k else 0
  refine ⟨labelPoint, ?_, ?_⟩
  · intro a ha k hk
    have ha' : a ∈ D \ K := ha
    simpa only [labelPoint, dite_eq_left ha'] using (perLabel a ha').choose_spec.1 k hk
  · intro C hC ρ hρ a ha i
    have ha' : a ∈ D \ K := ha
    simpa only [labelPoint, dite_eq_left ha'] using (perLabel a ha').choose_spec.2 C hC ρ hρ i

private theorem partner_dominance (hirr : IsIrreducible M)
    {K C0 D : Finset (I →₀ ℝ)} (hKC0 : K ⊆ C0) (hKD : K ⊆ D) (hD : D ∈ clusters χ)
    {ρ₀ : W} (hρ₀ : Partner χ C0 D ρ₀) {v : (I →₀ ℝ)}
    (coord : (I →₀ ℝ) →ₗ[ℝ] ((I →₀ ℝ) → ℝ))
    (hBasis : ∀ a ∈ C0, ∀ k ∈ C0, coord (lpt χ a) k = if k = a then 1 else 0)
    (hNeg : ∀ k ∈ K, coord v k < 0)
    {q : (I →₀ ℝ) → ℝ} {labelPoint : (I →₀ ℝ) → (I →₀ ℝ) → ℝ}
    (hq : v = ∑ a ∈ D, q a • F16.CoxeterSystem.geometricRepresentation cs ρ₀ (lpt χ a))
    (hUpper : ∀ a ∈ D \ K, ∀ k ∈ K, labelPoint a k ≤ q a * coord (F16.CoxeterSystem.geometricRepresentation cs ρ₀ (lpt χ a)) k)
    (hLoss : ∀ C ∈ clusters χ, ∀ ρ : W, Partner χ C D ρ → ∀ a ∈ D \ K, ∀ i : I,
      -(∑ k ∈ K, labelPoint a k * (lpt χ k i - (F16.CoxeterSystem.geometricRepresentation cs ρ (lpt χ k)) i)) ≤
        q a * ((F16.CoxeterSystem.geometricRepresentation cs ρ (lpt χ a)) i - (F16.CoxeterSystem.geometricRepresentation cs ρ₀ (lpt χ a)) i)) :
    ∀ C ∈ clusters χ, ∀ ρ : W, Partner χ C D ρ →
      (∀ i : I, v i ≤ (F16.CoxeterSystem.geometricRepresentation cs (ρ * ρ₀⁻¹) v) i) ∧
        (F16.CoxeterSystem.geometricRepresentation cs (ρ * ρ₀⁻¹) v = v → ∀ k ∈ K, lpt χ k - F16.CoxeterSystem.geometricRepresentation cs ρ (lpt χ k) = 0) := by
  classical
  let budget (k : (I →₀ ℝ)) := -q k - ∑ a ∈ D \ K, labelPoint a k
  have hBudget (k : (I →₀ ℝ)) (hk : k ∈ K) : 0 < budget k := by
    let f (a : (I →₀ ℝ)) := q a * coord (F16.CoxeterSystem.geometricRepresentation cs ρ₀ (lpt χ a)) k
    have hk0 := hKC0 hk
    have hs : coord v k = ∑ a ∈ D, f a := by
      rw [hq, map_sum]
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f]
    have hSumK : ∑ a ∈ K, f a = q k := by
      rw [Finset.sum_eq_single_of_mem k hk]
      · simp [f, partner_fixes_common_label hρ₀ hk0 (hKD hk), hBasis k hk0 k hk0]
      · intro a ha hne
        simp only [f, partner_fixes_common_label hρ₀ (hKC0 ha) (hKD ha),
          hBasis a (hKC0 ha) k hk0, ite_eq_right hne.symm, mul_zero]
    have hSplit : (∑ a ∈ D \ K, f a) + ∑ a ∈ K, f a = coord v k :=
      (Finset.sum_sdiff hKD).trans hs.symm
    have hSumUpper : ∑ a ∈ D \ K, labelPoint a k ≤ ∑ a ∈ D \ K, f a :=
      Finset.sum_le_sum fun a ha => hUpper a ha k hk
    dsimp only [budget]
    linarith only [hSplit, hSumK, hSumUpper, hNeg k hk]
  intro C hC ρ hρ
  let p (k : (I →₀ ℝ)) (i : I) := lpt χ k i - (F16.CoxeterSystem.geometricRepresentation cs ρ (lpt χ k)) i
  have hp (k : (I →₀ ℝ)) (hk : k ∈ K) (i : I) : 0 ≤ p k i :=
    sub_nonneg.mpr (partner_coord_le_label hirr hC hD hρ (hKD hk) i)
  have hNonneg (i : I) (k : (I →₀ ℝ)) (hk : k ∈ K) : 0 ≤ budget k * p k i :=
    mul_nonneg (hBudget k hk).le (hp k hk i)
  have hDom (i : I) : (∑ k ∈ K, budget k * p k i) ≤ (F16.CoxeterSystem.geometricRepresentation cs (ρ * ρ₀⁻¹) v) i - v i := by
    let f (a : (I →₀ ℝ)) := q a * ((F16.CoxeterSystem.geometricRepresentation cs ρ (lpt χ a)) i - (F16.CoxeterSystem.geometricRepresentation cs ρ₀ (lpt χ a)) i)
    have hface (k : (I →₀ ℝ)) (hk : k ∈ K) : f k = -q k * p k i := by
      dsimp only [f, p]
      rw [partner_fixes_common_label hρ₀ (hKC0 hk) (hKD hk)]
      ring
    have hsum : (∑ k ∈ K, budget k * p k i) ≤ ∑ a ∈ D, f a :=
      sum_budget_lower_bound hKD labelPoint hface (fun a ha => hLoss C hC ρ hρ a ha i)
    have hBefore : v i = ∑ a ∈ D, q a * (F16.CoxeterSystem.geometricRepresentation cs ρ₀ (lpt χ a)) i := by
      simpa only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul] using
        congrArg (fun x : (I →₀ ℝ) => x i) hq
    have hstep (a : (I →₀ ℝ)) : F16.CoxeterSystem.geometricRepresentation cs (ρ * ρ₀⁻¹) (F16.CoxeterSystem.geometricRepresentation cs ρ₀ (lpt χ a)) = F16.CoxeterSystem.geometricRepresentation cs ρ (lpt χ a) := by
      rw [← F16.Glue.geometricRepresentation_mul_apply]
      simp [mul_assoc]
    have hAfter : (F16.CoxeterSystem.geometricRepresentation cs (ρ * ρ₀⁻¹) v) i = ∑ a ∈ D, q a * (F16.CoxeterSystem.geometricRepresentation cs ρ (lpt χ a)) i := by
      rw [hq, map_sum]
      simp only [map_smul, hstep, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [hBefore, hAfter]
    simpa only [f, mul_sub, Finset.sum_sub_distrib] using hsum
  refine ⟨fun i => sub_nonneg.mp ((Finset.sum_nonneg (hNonneg i)).trans (hDom i)), ?_⟩
  intro he k hk
  ext i
  have hle := hDom i
  rw [he, sub_self] at hle
  have hsum := le_antisymm hle (Finset.sum_nonneg (hNonneg i))
  have hprod := (Finset.sum_eq_zero_iff_of_nonneg (hNonneg i)).mp hsum k hk
  have hz := (mul_eq_zero.mp hprod).resolve_left (hBudget k hk).ne'
  simpa only [Finsupp.sub_apply, Finsupp.zero_apply, p] using hz

private theorem leadingFacet (hirr : IsIrreducible M) {o : Finset (I →₀ ℝ) → ℤ}
    (hUnit : ∀ C ∈ clusters χ, o C = 1 ∨ o C = -1) (θ η : (I →₀ ℝ)) (hθ : ∀ i : I, 0 < (F16.CoxeterMatrix.geometricForm M) θ (Finsupp.single i 1))
    (hη : ∀ i : I, 0 < (F16.CoxeterMatrix.geometricForm M) η (Finsupp.single i 1))
    (hgeneric : Function.Injective (fun z : W => (F16.CoxeterMatrix.geometricForm M) (F16.CoxeterSystem.geometricRepresentation cs z⁻¹ θ) η))
    (rk : Finset (I →₀ ℝ) → ℕ) (hRank : ∀ C ∈ clusters χ, ∀ C' ∈ clusters χ, rk C = rk C' → C = C')
    (hFlip : ∀ C ∈ clusters χ, ∀ C' ∈ clusters χ, P6LF.flipLT χ C C' → rk C < rk C')
    (c : Finset (CPFVtx I) → ℤ)
    (hc : F1.bd (cpf cs χ) ((Fintype.card I : ℤ) - 1) ((Fintype.card I : ℤ) - 2) (fun s => c s.val) = 0)
    (C0 : Finset (I →₀ ℝ)) (hC0 : C0 ∈ clusters χ) (z0 : W)
    (hlast : P6LF.IsLastFacet χ θ η rk c C0 z0) :
    ∃ D ∈ clusters χ, ∃ z₂ : W,
      (LKc χ o D z₂ (cfacet χ C0 z0) = 1 ∨ LKc χ o D z₂ (cfacet χ C0 z0) = -1) ∧
      ∀ C ∈ clusters χ, ∀ z : W, ¬ (C = C0 ∧ z = z0) →
        LKc χ o D z₂ (cfacet χ C z) ≠ 0 →
        P6LF.later (cs := cs) θ η rk C0 z0 C z := by
  let _ : DecidableEq I := Classical.decEq I
  have hWalls : ∀ C ∈ P6V.clusters χ, ∀ r : I →₀ ℝ, P6V.IsWall χ C0 C r →
      (∀ a ∈ C0, a ∉ C → 0 < F16.CoxeterMatrix.geometricForm M r (P6V.lpt χ a)) →
      F16.CoxeterMatrix.geometricForm M r (F16.CoxeterSystem.geometricRepresentation cs z0⁻¹ θ) < 0 := by
    intro C hC r hw hs
    apply lastFacet_wall_pairing_neg hη c hc hC0 hC hlast hw
    apply hFlip C0 hC0 C hC
    let _ : DecidableEq I := Classical.decEq I
    refine ⟨r, hw, fun a ha => ?_⟩
    obtain ⟨ha₀, ha₁⟩ := Finset.mem_sdiff.mp ha
    exact hs a ha₀ ha₁
  let geoRep := F16.CoxeterSystem.geometricRepresentation cs
  let θ₀ := geoRep z0⁻¹ θ
  let K := P6DOM.Kset χ C0
  obtain ⟨coord, expandC0, recoverC0⟩ := HXP1L34Aux.cluster_coordinates (χ := χ) C0
    (HXP6S3Aux.card_of_mem_clusters hC0)
    (HXP1L34Aux.face_independent χ (cluster_iff_full_face.mp hC0).1)
  have hNeg (k : I →₀ ℝ) (hk : k ∈ K) : coord θ₀ k < 0 := by
    obtain ⟨hk0, C, hC, r, hw, hkn, hp⟩ := Finset.mem_filter.mp hk
    have hwall := hWalls C hC r hw (fun b hb hbn => by
      simpa only [wall_off_label_unique hw hb hbn hk0 hkn] using hp)
    have horth (b : I →₀ ℝ) (hb : b ∈ C0) (hbk : b ≠ k) :
        F16.CoxeterMatrix.geometricForm M r (P1OD3.yM χ false b) = 0 := by
      have hbc : b ∈ C := by
        by_contra hbn
        exact hbk (wall_off_label_unique hw hb hbn hk0 hkn)
      rw [← lpt_eq_fan_point, F16.Glue.geometricForm_comm]
      let _ : DecidableEq I := Classical.decEq I
      exact hw.2.2.2 b (Finset.mem_inter.mpr ⟨hb, hbc⟩)
    have hpair := HXP1L34Aux.pair_expansion_at_wall hk0 (P1OD3.yM χ false) r horth (coord θ₀)
    rw [← expandC0 θ₀, ← lpt_eq_fan_point] at hpair
    change F16.CoxeterMatrix.geometricForm M r θ₀ < 0 at hwall
    rw [hpair] at hwall
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg hn hp.le)) hwall
  have hKC0 : K ⊆ C0 := Finset.filter_subset _ _
  have expand (v : I →₀ ℝ) : v = ∑ b ∈ C0, coord v b • P6V.lpt χ b := by
    simpa only [lpt_eq_fan_point] using expandC0 v
  have hBasis (a : I →₀ ℝ) (ha : a ∈ C0) (k : I →₀ ℝ) (hk : k ∈ C0) :
      coord (P6V.lpt χ a) k = if k = a then 1 else 0 := by
    apply recoverC0 (fun b => if b = a then 1 else 0) _ ?_ k hk
    rw [Finset.sum_eq_single_of_mem a ha]
    · simp [lpt_eq_fan_point]
    · intro b _ hba
      simp [hba]
  obtain ⟨D, hD, hKD, hlink, ρ₀, hρ₀, q, hq, hSign⟩ :=
    sheet_coordinates hirr hC0 hθ z0⁻¹
  obtain ⟨labelPoint, hUpper, hLoss⟩ :=
    sheet_loss_bounds hirr hC0 hD hρ₀ hKD hlink coord expand hBasis q hSign
  have hDom :=
    partner_dominance hirr hKC0 hKD hD hρ₀ coord hBasis hNeg hq hUpper hLoss
  let z₂ := z0 * ρ₀
  have hp₀ : P6V.Partner χ C0 D (z0⁻¹ * z₂) := by simpa [z₂] using hρ₀
  refine ⟨D, hD, z₂, linkCoeff_unit hirr o hC0 (hUnit C0 hC0) hp₀, ?_⟩
  intro C hC z hne hnz
  let ρ := z⁻¹ * z₂
  have hp : P6V.Partner χ C D ρ := by
    by_contra hp
    exact hnz (by rw [linkCoeff_at_facet hirr o hC, ite_eq_right hp])
  obtain ⟨hCoords, hTie⟩ := hDom C hC ρ hp
  have hvec : geoRep (ρ * ρ₀⁻¹) θ₀ = geoRep z⁻¹ θ := by
    change F16.CoxeterSystem.geometricRepresentation cs (ρ * ρ₀⁻¹)
      (F16.CoxeterSystem.geometricRepresentation cs z0⁻¹ θ) = geoRep z⁻¹ θ
    rw [← F16.Glue.geometricRepresentation_mul_apply]
    simp [geoRep, ρ, z₂, mul_assoc]
  refine later_of_coord_le hη hgeneric hRank hC0 hC hne (fun i => ?_) ?_
  · change θ₀ i ≤ (geoRep z⁻¹ θ) i
    rw [← hvec]
    exact hCoords i
  · intro hz
    have hEqual : geoRep (ρ * ρ₀⁻¹) θ₀ = θ₀ := by rw [hvec, hz]
    have hZero (k : I →₀ ℝ) (hk : k ∈ K) (g : I →₀ ℝ) (hg : P6DOM.IsG χ C k g) :
        P6V.lpt χ k - g = 0 := by
      have he : g = geoRep ρ (P6V.lpt χ k) :=
        HXP6JUAux.eq_of_cluster_pairings hirr hC
          (fun b hb => (hg b hb).trans (hp b hb k (hKD hk)).symm)
      rw [he]
      exact hTie hEqual k hk
    rcases order hirr C0 hC0 C hC hZero with he | hchain
    · exact (congrArg rk he).le
    · exact (rank_lt_of_flip_chain hFlip hchain).le

private theorem generation (hirr : IsIrreducible M) {o : Finset (I →₀ ℝ) → ℤ} (ho : IsTopCycle χ o)
    (hUnit : ∀ C ∈ clusters χ, o C = 1 ∨ o C = -1) (c : Finset (CPFVtx I) → ℤ)
    (hc : F1.bd (cpf cs χ) ((Fintype.card I : ℤ) - 1) ((Fintype.card I : ℤ) - 2) (fun s => c s.val) = 0) :
    ∃ k : Finset (I →₀ ℝ) → W → ℤ, letI : Fintype W := Fintype.ofFinite W
      ∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card I : ℤ) - 1), c s = ∑ D ∈ clusters χ, ∑ z : W, k D z * LKc χ o D z s := by
  obtain ⟨θ, hθone⟩ := exists_unit_simple_pairings cs
  have hθ (i : I) : 0 < F16.CoxeterMatrix.geometricForm M θ (Finsupp.single i 1) := by rw [hθone]; exact zero_lt_one
  obtain ⟨η, hη, hgeneric⟩ := exists_generic_pair cs hθone
  obtain ⟨rk, hrk, hflip⟩ := exists_flip_rank hirr χ hθ
  let : Fintype W := Fintype.ofFinite W
  let indices := clusters χ ×ˢ (Finset.univ : Finset W)
  have memPair (p : Finset (I →₀ ℝ) × W) : p ∈ indices ↔ p.1 ∈ clusters χ := by
    simp [indices]
  let score : W → ℝ := fun z =>
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs z⁻¹ θ) η
  have hscore : Function.Injective score := hgeneric
  let key : (Finset (I →₀ ℝ) × W) → ℝ ×ₗ ℕ := fun p => toLex (-score p.2, rk p.1)
  have hkey : Set.InjOn key (indices : Set (Finset (I →₀ ℝ) × W)) := by
    intro p hp q hq he
    have hs : -score p.2 = -score q.2 := congrArg (fun x : ℝ ×ₗ ℕ => (ofLex x).1) he
    have hr : rk p.1 = rk q.1 := congrArg (fun x : ℝ ×ₗ ℕ => (ofLex x).2) he
    exact Prod.ext (hrk p.1 ((memPair p).mp hp) q.1 ((memPair q).mp hq) hr)
      (hscore (neg_inj.mp hs))
  have horder (p q : Finset (I →₀ ℝ) × W) :
      key q < key p ↔ P6LF.later (cs := cs) θ η rk p.1 p.2 q.1 q.2 := by
    change toLex (-score q.2, rk q.1) < toLex (-score p.2, rk p.1) ↔
      score p.2 < score q.2 ∨ (p.2 = q.2 ∧ rk q.1 < rk p.1)
    simp only [Prod.Lex.toLex_lt_toLex, neg_lt_neg_iff, neg_inj]
    constructor
    · rintro (h | ⟨h, hr⟩)
      · exact Or.inl h
      · exact Or.inr ⟨(hscore h).symm, hr⟩
    · rintro (h | ⟨h, hr⟩)
      · exact Or.inl h
      · exact Or.inr ⟨congrArg score h.symm, hr⟩
  let face := fun p : Finset (I →₀ ℝ) × W => cfacet χ p.1 p.2
  let chain := fun p : Finset (I →₀ ℝ) × W => LKc χ o p.1 p.2
  let boundary := F1.bd (cpf cs χ) ((Fintype.card I : ℤ) - 1) ((Fintype.card I : ℤ) - 2)
  let cycle : (Finset (CPFVtx I) → ℤ) → Prop := fun f => boundary (fun s => f s.1) = 0
  have hsub : ∀ f, cycle f → ∀ d ∈ indices, ∀ a : ℤ,
      cycle (fun s => f s - a * chain d s) := by
    intro f hf d hd a
    have hdCycle : boundary (fun s => chain d s.1) = 0 :=
      HXP6S4CAux.cycle_of_partner_exists hirr ((memPair d).mp hd)
        (fun _ hC => HXP6S3Aux.partner_exists hirr hC ((memPair d).mp hd)) ho d.2
    change boundary (fun s => f s.1) = 0 at hf
    change boundary (fun s => f s.1 - a * chain d s.1) = 0
    have hcoeff : (fun s : F1.faces (cpf cs χ) ((Fintype.card I : ℤ) - 1) =>
        f s.1 - a * chain d s.1) = (fun s => f s.1) - a • (fun s => chain d s.1) := by
      funext s
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hcoeff, map_sub, map_smul, hf, hdCycle, smul_zero, sub_self]
  have hpivot : ∀ f, cycle f → ∀ p ∈ indices, f (face p) ≠ 0 →
      (∀ q ∈ indices, q ≠ p → f (face q) ≠ 0 → key q < key p) →
      ∃ d ∈ indices, (chain d (face p) = 1 ∨ chain d (face p) = -1) ∧
        ∀ q ∈ indices, q ≠ p → chain d (face q) ≠ 0 → key q < key p := by
    intro f hf p hp hfp hlast
    have hpLast : P6LF.IsLastFacet χ θ η rk f p.1 p.2 := by
      refine ⟨hfp, ?_⟩
      intro C hC z hne hnz
      apply (horder p (C, z)).mp
      exact hlast (C, z) ((memPair (C, z)).mpr hC)
        (fun he => hne ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩) hnz
    obtain ⟨D, hD, z, hunit, hsmall⟩ := leadingFacet hirr hUnit θ η hθ hη hgeneric rk hrk hflip f hf p.1 ((memPair p).mp hp) p.2 hpLast
    refine ⟨(D, z), (memPair (D, z)).mpr hD, hunit, ?_⟩
    intro q hq hne hnz
    exact (horder p q).mpr (hsmall q.1 ((memPair q).mp hq) q.2
      (fun h => hne (Prod.ext h.1 h.2)) hnz)
  obtain ⟨k, hk⟩ := span_of_unit_last indices key face chain cycle hkey hsub hpivot c hc
  refine ⟨fun D z => k (D, z), ?_⟩
  intro s hs
  obtain ⟨C, hC, z, rfl⟩ := topFace_eq_cfacet hs
  simpa only [indices, face, chain, Finset.sum_product] using hk (C, z) ((memPair (C, z)).mpr hC)

end Lifted

section Final

open F1 F16 P6V P6LF Classical
open private triangular_independent triangular_span top_faces_iff_cfacet link_diagonal_square from Library.Steps.P6c54c
open private coefficient coefficient_cycle coefficient_unit from Library.Steps.P6ori
open private exists_unit_simple_pairings exists_generic_pair exists_flip_rank from Library.Steps.P6lxr

attribute [local instance] F16.CPFVtx.linearOrder

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {χ : Bicolouring cs}

theorem link_cycle (hirr : IsIrreducible M) {o : Finset (B →₀ ℝ) → ℤ} (ho : IsTopCycle χ o)
    {D : Finset (B →₀ ℝ)} (hD : D ∈ clusters χ) (z : W) :
    F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2) (fun s => LKc χ o D z s.1) = 0 :=
  HXP6S4CAux.cycle_of_partner_exists hirr hD (fun _ hC => HXP6S3Aux.partner_exists hirr hC hD) ho z

/-- An orientation of the cluster sphere exists. -/
theorem orientation (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card B) (χ : Bicolouring cs) :
    ∃ o : Finset (B →₀ ℝ) → ℤ, IsTopCycle χ o ∧ ∀ C ∈ clusters χ, o C = 1 ∨ o C = -1 := by
  have hk : (Fintype.card B - 1) + 1 = Fintype.card B := by omega
  let e := Fintype.equivFinOfCardEq hk.symm
  refine ⟨coefficient χ e, coefficient_cycle χ e hk hirr hn, ?_⟩
  intro C hC
  obtain ⟨h3, h4⟩ := HXP6S4CAux.cluster_iff_top_face.1 hC
  exact coefficient_unit χ e h3 (h4.trans hk.symm)

/-- The data of the printed order exist. -/
theorem order_data (hirr : IsIrreducible M) (χ : Bicolouring cs) : ∃ θ η rk, P6LKGEN.OrderData χ θ η rk := by
  obtain ⟨θ, hθone⟩ := exists_unit_simple_pairings cs
  have hθ (i : B) : 0 < F16.CoxeterMatrix.geometricForm M θ (Finsupp.single i 1) := by
    rw [hθone]; exact zero_lt_one
  obtain ⟨η, hη, hgeneric⟩ := exists_generic_pair cs hθone
  obtain ⟨rk, hrk, hflip⟩ := exists_flip_rank hirr χ hθ
  exact ⟨θ, η, rk, hθ, hη, hgeneric, hrk, hflip⟩

/-- The link cycles span the top cycles, as submodules of the chain group and in homology. -/
theorem generation_span (hirr : IsIrreducible M) {o : Finset (B →₀ ℝ) → ℤ} (ho : IsTopCycle χ o)
    (hUnit : ∀ C ∈ clusters χ, o C = 1 ∨ o C = -1) : P6LKGEN.Generation χ o := by
  let X := cpf cs χ
  let d : ℤ := (Fintype.card B : ℤ) - 1
  let G : Set (F1.Chains X d) := {x | ∃ D ∈ clusters χ, ∃ z : W, x = P6LKGEN.linkChain χ o D z}
  have hd : (Fintype.card B : ℤ) - 2 = d - 1 := by dsimp [d]; omega
  have hcyc : ∀ D ∈ clusters χ, ∀ z : W, F1.bd X d (d - 1) (P6LKGEN.linkChain χ o D z) = 0 := by
    intro D hD z
    have h := link_cycle hirr ho hD z
    rw [hd] at h
    exact h
  have hle : Submodule.span ℤ G ≤ LinearMap.ker (F1.bd X d (d - 1)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨D, hD, z, rfl⟩
    exact LinearMap.mem_ker.mpr (hcyc D hD z)
  have hspan : Submodule.span ℤ G = LinearMap.ker (F1.bd X d (d - 1)) := by
    apply le_antisymm hle
    intro c hc
    let cExt := F1.Bridge.extZ X d c
    have hce : (fun s : F1.faces X d => cExt s.1) = c := funext fun s => F1.Bridge.extZ_of_mem c s.2
    let : Fintype W := Fintype.ofFinite W
    obtain ⟨k, hk⟩ := generation hirr ho hUnit cExt (by
      rw [hd]
      change F1.bd X d (d - 1) (fun s : F1.faces X d => cExt s.1) = 0
      rw [hce]
      exact LinearMap.mem_ker.mp hc)
    have hsum : c = ∑ D ∈ clusters χ, ∑ z : W, k D z • P6LKGEN.linkChain χ o D z := by
      funext s
      rw [← congrFun hce s, hk s.1 s.2]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, P6LKGEN.linkChain]
    rw [hsum]
    exact Submodule.sum_mem _ fun D hD => Submodule.sum_mem _ fun z _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨D, hD, z, rfl⟩)
  refine ⟨hcyc, hspan, ?_⟩
  rw [eq_top_iff]
  rintro x -
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨c, hc⟩ := c
  have hc' : c ∈ Submodule.span ℤ G := hspan ▸ hc
  induction hc' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, z, rfl⟩ := hx
    exact Submodule.subset_span ⟨D, hD, z, ⟨_, hc⟩, rfl, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add x y hx hy ihx ihy =>
    exact Submodule.add_mem _ (ihx (hle hx)) (ihy (hle hy))
  | smul a x hx ihx => exact Submodule.smul_mem _ a (ihx (hle hx))

/-- Leading facets. -/
theorem leading (hirr : IsIrreducible M) {o : Finset (B →₀ ℝ) → ℤ}
    (hUnit : ∀ C ∈ clusters χ, o C = 1 ∨ o C = -1) {θ η : B →₀ ℝ} {rk : Finset (B →₀ ℝ) → ℕ}
    (hord : P6LKGEN.OrderData χ θ η rk) : P6LKGEN.LeadingFacets χ o θ η rk := by
  obtain ⟨hθ, hη, hgeneric, hrk, hflip⟩ := hord
  rintro C0 z0 ⟨hC0, c, hc, hlast⟩
  obtain ⟨D, hD, z, hu, hs⟩ := leadingFacet hirr hUnit θ η hθ hη hgeneric rk hrk hflip c hc C0 hC0 z0 hlast
  refine ⟨D, hD, z, hu, ?_, hs⟩
  rcases hu with h | h <;> rw [h] <;> norm_num

theorem basis_parts (hirr : IsIrreducible M) {o : Finset (B →₀ ℝ) → ℤ} (ho : IsTopCycle χ o)
    (hor : ∀ C ∈ clusters χ, o C = 1 ∨ o C = -1) {θ η : B →₀ ℝ} {rk : Finset (B →₀ ℝ) → ℕ}
    (hgeneric : Function.Injective (fun z : W =>
      F16.CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs z⁻¹ θ) η))
    (hrk : ∀ C ∈ clusters χ, ∀ C' ∈ clusters χ, rk C = rk C' → C = C')
    (Dz : Finset (B →₀ ℝ) → W → Finset (B →₀ ℝ) × W)
    (hDz : ∀ C0 z0, IsLead χ θ η rk C0 z0 →
      (Dz C0 z0).1 ∈ clusters χ ∧ LKc χ o (Dz C0 z0).1 (Dz C0 z0).2 (cfacet χ C0 z0) ≠ 0 ∧
        ∀ C' ∈ clusters χ, ∀ z' : W, ¬ (C' = C0 ∧ z' = z0) →
          LKc χ o (Dz C0 z0).1 (Dz C0 z0).2 (cfacet χ C' z') ≠ 0 → later (cs := cs) θ η rk C0 z0 C' z') :
    letI : Fintype W := Fintype.ofFinite W
    (∀ k : Finset (B →₀ ℝ) → W → ℤ,
      (∀ C0 z0, ¬ IsLead χ θ η rk C0 z0 → k C0 z0 = 0) →
      (∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
        ∑ C0 ∈ clusters χ, ∑ z0 : W, k C0 z0 * LKc χ o (Dz C0 z0).1 (Dz C0 z0).2 s = 0) →
      ∀ C0 z0, k C0 z0 = 0) ∧
    (∀ c : Finset (CPFVtx B) → ℤ,
      F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2) (fun s => c s.1) = 0 →
      ∃ k : Finset (B →₀ ℝ) → W → ℤ, (∀ C0 z0, ¬ IsLead χ θ η rk C0 z0 → k C0 z0 = 0) ∧
        ∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
          c s = ∑ C0 ∈ clusters χ, ∑ z0 : W, k C0 z0 * LKc χ o (Dz C0 z0).1 (Dz C0 z0).2 s) := by
  let : Fintype W := Fintype.ofFinite W
  let I := Finset (B →₀ ℝ) × W
  let X := Finset (CPFVtx B)
  let S : Finset I := clusters χ ×ˢ (Finset.univ : Finset W)
  let f (a : I) : X := cfacet χ a.1 a.2
  let v (a : I) : X → ℤ := LKc χ o (Dz a.1 a.2).1 (Dz a.1 a.2).2
  let lead (a : I) : Prop := IsLead χ θ η rk a.1 a.2
  let cycle (c : X → ℤ) : Prop :=
    F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2) (fun s => c s.1) = 0
  let score (z : W) :=
    F16.CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs z⁻¹ θ) η
  let key (a : I) : ℝ ×ₗ ℕ := toLex (-score a.2, rk a.1)
  have compare (a b : I) : key b < key a ↔ later (cs := cs) θ η rk a.1 a.2 b.1 b.2 := by
    change toLex (-score b.2, rk b.1) < toLex (-score a.2, rk a.1) ↔
      score a.2 < score b.2 ∨ (a.2 = b.2 ∧ rk b.1 < rk a.1)
    rw [Prod.Lex.toLex_lt_toLex]
    constructor
    · rintro (h | ⟨h, hr⟩)
      · exact Or.inl (neg_lt_neg_iff.mp h)
      · have heq : score a.2 = score b.2 := by linarith
        exact Or.inr ⟨hgeneric heq, hr⟩
    · rintro (h | ⟨h, hr⟩)
      · exact Or.inl (neg_lt_neg h)
      · exact Or.inr ⟨congrArg (fun z => -score z) h.symm, hr⟩
  have hkey : ∀ a ∈ S, ∀ b ∈ S, key a = key b → a = b := by
    intro a ha b hb hab
    have hs : -score a.2 = -score b.2 := congrArg (fun t : ℝ ×ₗ ℕ => (ofLex t).1) hab
    have hs' : score a.2 = score b.2 := by linarith
    have hr : rk a.1 = rk b.1 := congrArg (fun t : ℝ ×ₗ ℕ => (ofLex t).2) hab
    exact Prod.ext (hrk _ (Finset.mem_product.mp ha).1 _ (Finset.mem_product.mp hb).1 hr) (hgeneric hs')
  have hlead : ∀ a, lead a → a ∈ S := by
    intro a ha
    exact Finset.mem_product.mpr ⟨ha.1, Finset.mem_univ _⟩
  have hnonzero (a : I) (ha : lead a) : v a (f a) ≠ 0 := (hDz _ _ ha).2.1
  have hdiag : ∀ a ∈ S, lead a → v a (f a) * v a (f a) = 1 := by
    intro a _ ha
    exact link_diagonal_square hirr χ o hor (hDz _ _ ha).1 _ (hnonzero a ha)
  have hupper : ∀ a ∈ S, lead a → ∀ b ∈ S, b ≠ a → v a (f b) ≠ 0 → key b < key a := by
    intro a _ hla b hb hba hv
    have hne : ¬ (b.1 = a.1 ∧ b.2 = a.2) := fun h => hba (Prod.ext h.1 h.2)
    exact (compare a b).mpr ((hDz _ _ hla).2.2 _ (Finset.mem_product.mp hb).1 _ hne hv)
  have hmakeLead : ∀ a ∈ S, ∀ c, cycle c → c (f a) ≠ 0 →
      (∀ b ∈ S, b ≠ a → c (f b) ≠ 0 → key b < key a) → lead a := by
    intro a ha c hc hca hlast
    refine ⟨(Finset.mem_product.mp ha).1, c, hc, hca, ?_⟩
    intro C hC z hne hnz
    have hb : (C, z) ∈ S := Finset.mem_product.mpr ⟨hC, Finset.mem_univ z⟩
    have hba : (C, z) ≠ a := fun e => hne ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
    exact (compare a (C, z)).mp (hlast (C, z) hb hba hnz)
  have hvcycle : ∀ a ∈ S, lead a → cycle (v a) := by
    intro a _ ha
    exact link_cycle hirr ho (hDz _ _ ha).1 _
  have hsub : ∀ c d, cycle c → cycle d → ∀ m : ℤ, cycle (fun s => c s - m * d s) := by
    intro c d hc hd m
    let boundary := F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2)
    change boundary (fun s => c s.1) = 0 at hc
    change boundary (fun s => d s.1) = 0 at hd
    change boundary (fun s => c s.1 - m * d s.1) = 0
    calc
      _ = boundary ((fun s => c s.1) - m • (fun s => d s.1)) := by
        apply congrArg boundary
        funext s
        simp [zsmul_eq_mul]
      _ = 0 := by rw [map_sub, map_smul, hc, hd, smul_zero, sub_zero]
  have sum_by_cluster (k : I → ℤ) (s : X) :
      (∑ a ∈ S, k a * v a s) = ∑ C ∈ clusters χ, ∑ z : W, k (C, z) * v (C, z) s := by
    exact Finset.sum_product (clusters χ) (Finset.univ : Finset W) (fun a => k a * v a s)
  constructor
  · intro k hk hzero
    let coeff (a : I) := k a.1 a.2
    have hsum : ∀ a ∈ S, ∑ b ∈ S, coeff b * v b (f a) = 0 := by
      intro a ha
      have hface := (top_faces_iff_cfacet χ (f a)).mpr
        ⟨a.1, (Finset.mem_product.mp ha).1, a.2, rfl⟩
      rw [sum_by_cluster]
      exact hzero _ hface
    intro C z
    exact triangular_independent S key f v lead hkey hlead (fun a _ => hnonzero a)
      hupper coeff (fun a => hk a.1 a.2) hsum (C, z)
  · intro c hc
    obtain ⟨coeff, hcoeff, hrep⟩ :=
      triangular_span S key f v lead cycle hkey hdiag hupper hmakeLead hvcycle hsub c hc
    refine ⟨fun C z => coeff (C, z), fun C z => hcoeff (C, z), ?_⟩
    intro s hs
    obtain ⟨C, hC, z, rfl⟩ := (top_faces_iff_cfacet χ s).mp hs
    have ha : (C, z) ∈ S := Finset.mem_product.mpr ⟨hC, Finset.mem_univ z⟩
    simpa only [sum_by_cluster] using hrep (C, z) ha

/-- A basis of link cycles. -/
theorem link_basis (hirr : IsIrreducible M) {o : Finset (B →₀ ℝ) → ℤ} (ho : IsTopCycle χ o)
    (hor : ∀ C ∈ clusters χ, o C = 1 ∨ o C = -1) {θ η : B →₀ ℝ} {rk : Finset (B →₀ ℝ) → ℕ}
    (hord : P6LKGEN.OrderData χ θ η rk) : P6LKGEN.LinkBasis χ o θ η rk := by
  intro Dz hDz c hc
  obtain ⟨hind, hsp⟩ := basis_parts hirr ho hor hord.2.2.1 hord.2.2.2.1 Dz
    (fun C0 z0 h => ⟨(hDz C0 z0 h).1, (hDz C0 z0 h).2.2⟩)
  obtain ⟨k, hk0, hk⟩ := hsp c hc
  refine ⟨k, ⟨hk0, hk⟩, ?_⟩
  rintro k' ⟨hk0', hk'⟩
  funext C z
  refine sub_eq_zero.mp (hind (fun C z => k' C z - k C z) (fun C z h => ?_) (fun s hs => ?_) C z)
  · rw [hk0 C z h, hk0' C z h, sub_zero]
  · simp only [sub_mul, Finset.sum_sub_distrib]
    rw [← hk s hs, ← hk' s hs, sub_self]

end Final

end HXP6LKGENAux

open F1 F16 P6V HXP6LKGENAux in
attribute [local instance] F16.CPFVtx.linearOrder in
theorem P6LKGEN.unitProof_P6LKGEN : P6LKGEN.UNIT_P6LKGEN := by
  intro B W _ _ M _ _ cs hirr hn χ
  refine ⟨fun C hC D hD => ?_, orientation hirr hn χ, order_data hirr χ, fun o ho hUnit =>
    ⟨generation_span hirr ho hUnit, fun θ η rk hord => ⟨leading hirr hUnit hord, link_basis hirr ho hUnit hord⟩,
      P6DIHLINK.thmA_of_span cs hirr hn χ o ho hUnit (generation hirr ho hUnit)⟩⟩
  obtain ⟨ρ, hρ⟩ := HXP6S3Aux.partner_exists hirr hC hD
  exact ⟨ρ, hρ, fun σ hσ => HXP6JUAux.partner_unique hirr hC hD hσ hρ⟩
