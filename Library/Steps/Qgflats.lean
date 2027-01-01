/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Qgflats.Part1
public import Library.Steps.Hxflatb
public import Library.Steps.W2fuss
public import Library.Steps.P6lkgen
public import Library.Steps.P6thaw
public import Library.Base001.Main
public import Batteries.Tactic.OpenPrivate

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open private gramBounds sub_pairing g_le_label g_eq_label_of_mem gram_lower crossing_changes_outgoing order support_pairing sheet_coordinates
  sheet_loss_bounds partner_dominance generation from Library.Steps.P6lkgen
section ModFanN

/-! # X. The colour swap turns columns into rows -/

namespace QGFan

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
open private cfacet_subset_iff cfacet_mem_cpf card_cfacet topFace_iff cluster_at_wall exists_dominant_avoiding from Library.Steps.P6lfh34a Library.Steps.P6lxr
open private col_lt_order from Library.Steps.P6bnd
open private exists_unit_simple_pairings exists_generic_pair exists_flip_rank from Library.Steps.P6lxr
open private span_of_unit_last topFace_eq_cfacet from Library.Steps.P6s5cr
open private phi_onto from Library.Steps.P6thaw

attribute [local instance] F16.CPFVtx.linearOrder P6V.rootOrder

open HXP6LKGENAux QGChain QGLink

variable {I W : Type} [Fintype I] [Group W] [Finite W] {M : CoxeterMatrix I} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

/-- The opposite colouring. -/
def op (χ : Bicolouring cs) : Bicolouring cs := ⟨fun i => !χ.colour i, fun i j h => χ.comm i j (by simpa using h)⟩

theorem op_colour (i : I) : (op χ).colour i = !χ.colour i := rfl

theorem op_prod (e : Bool) : (op χ).prod e = χ.prod (!e) := by
  unfold Bicolouring.prod
  refine Finset.noncommProd_congr ?_ (fun _ _ => rfl) _
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, op_colour]
  cases e <;> cases h : χ.colour i <;> simp [h]

theorem op_op : op (op χ) = χ := by
  cases χ
  simp [op]

theorem prod_sq (e : Bool) : χ.prod e * χ.prod e = 1 := by
  exact F49.BaseApi.prod_mul_self16 cs χ e

theorem T_op (x : I →₀ ℝ) : T χ (T (op χ) x) = x := by
  unfold T
  rw [← F16.Glue.geometricRepresentation_mul_apply, op_prod, op_prod]
  simp only [Bool.not_false, Bool.not_true]
  rw [show χ.prod false * χ.prod true * (χ.prod true * χ.prod false) = χ.prod false * (χ.prod true * χ.prod true) * χ.prod false by group, prod_sq, mul_one, prod_sq,
    F16.Glue.geometricRepresentation_one_apply]

theorem op_order : (op χ).order = χ.order := by
  unfold Bicolouring.order
  rw [op_prod, op_prod]
  simp only [Bool.not_false, Bool.not_true]
  have h : χ.prod false * χ.prod true = MulAut.conj (χ.prod false) (χ.prod true * χ.prod false) := by rw [MulAut.conj_apply]; group
  rw [h]
  exact MulEquiv.orderOf_eq (MulAut.conj (χ.prod false)) _

theorem lpt_op (a : I →₀ ℝ) : lpt (op χ) a = -lpt χ a := by
  have h1 := delta_eq (cs := cs) (χ := χ) a
  have h2 := delta_eq (cs := cs) (χ := op χ) a
  rw [op_prod] at h2
  simp only [Bool.not_false] at h2
  have h3 : σ (χ.prod false) a = T χ (σ (χ.prod true) a) := by
    unfold T
    rw [← F16.Glue.geometricRepresentation_mul_apply, mul_assoc, prod_sq, mul_one]
  have h4 : (lpt χ a + lpt (op χ) a) - T χ (lpt χ a + lpt (op χ) a) = 0 := by
    have h5 := congrArg (T χ) h2
    rw [map_sub, T_op, ← h3, ← h1] at h5
    rw [map_add]
    have : lpt χ a + lpt (op χ) a - (T χ (lpt χ a) + T χ (lpt (op χ) a)) = (lpt χ a - T χ (lpt χ a)) - (T χ (lpt (op χ) a) - lpt (op χ) a) := by abel
    rw [this, h5, sub_self]
  exact eq_neg_of_add_eq_zero_right (delta_inj h4)

theorem R_op {a : I →₀ ℝ} (ha : a ∈ aPos cs) : Rphi χ (Rphi (op χ) a) = a := by
  have h1 := F49.BaseApi.tau_eq16 cs χ
  have h2 := F49.BaseApi.tau_eq16 cs (op χ)
  have h3 := (F49.BaseApi.tau_aPos16 cs χ).1
  have flip : ∀ (e : Bool) (a : I →₀ ℝ), F49.tauC (op χ) e a = F49.tauC χ (!e) a := by
    intro e a
    unfold F49.tauC
    rw [op_prod]
    have : (∃ i, (op χ).colour i ≠ e ∧ a = -simpleRoot i) ↔ (∃ i, χ.colour i ≠ !e ∧ a = -simpleRoot i) := by
      refine exists_congr (fun i => and_congr_left (fun _ => ?_))
      rw [op_colour]
      cases e <;> cases χ.colour i <;> simp
    by_cases h : ∃ i, (op χ).colour i ≠ e ∧ a = -simpleRoot i
    · rw [if_pos h, if_pos (this.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]
  rw [(h2.2.1) a, (h1.2.1), flip true, flip false]
  simp only [Bool.not_true, Bool.not_false]
  rw [h1.2.2.2 false _ (h3 true a ha), h1.2.2.2 true a ha]

/-- The levels of the opposite colouring are the levels in the opposite order. -/
theorem lev_op (hirr : IsIrreducible M) : ∀ (p : ℕ) (a : I →₀ ℝ), p ≤ χ.order + 1 → a ∈ lev χ p → a ∈ lev (op χ) (χ.order + 1 - p) := by
  have hL := F72.Rot.levelsL1_of cs hirr χ
  have hL' := F72.Rot.levelsL1_of cs hirr (op χ)
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro a hp ha
    rcases Nat.lt_or_ge p 2 with h2 | h2
    · obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
      · obtain ⟨j, hj, rfl⟩ := (F44.Bridge.mem_lev_zero χ a).1 ha
        have h := (F44.top_levels cs (op χ) hL').2
        rw [op_order] at h
        rw [Nat.sub_zero, h]
        exact ⟨j, by rw [op_colour, hj]; rfl, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := (F44.Bridge.mem_lev_one χ a).1 ha
        have h3 := hL'.2.2 χ.order (by rw [op_order]; omega)
        rw [op_order, Nat.mod_self] at h3
        have hj' : (op χ).colour j = false := by rw [op_colour, hj]; rfl
        have h4 : -simpleRoot j ∈ lev (op χ) 0 := (F44.Bridge.mem_lev_zero (op χ) _).2 ⟨j, hj', rfl⟩
        rw [← h3] at h4
        obtain ⟨b, hb, hbe⟩ := h4
        have hba : b ∈ aPos cs := hL'.1 _ (by rw [op_order]; omega) hb
        have hR : Rphi (op χ) (simpleRoot j) = -simpleRoot j := by unfold Rphi; exact if_pos ⟨j, hj', rfl⟩
        have := (F44.Bridge.rphi_bijOn cs (op χ)).injOn hba (hL.1 1 hp ha) (hbe.trans hR.symm)
        rw [← this, Nat.add_sub_cancel]
        exact hb
    · obtain ⟨b, hb, rfl⟩ := F72.Prim.lev_down χ ha h2
      have h3 := ih (p - 2) (by omega) b (by omega) hb
      obtain ⟨a', ha', hae⟩ := F72.Prim.lev_down (op χ) h3 (by omega)
      have ha'a : a' ∈ aPos cs := hL'.1 _ (by rw [op_order]; omega) ha'
      rw [← hae, R_op ha'a]
      rwa [show χ.order + 1 - (p - 2) - 2 = χ.order + 1 - p by omega] at ha'

theorem col_op (hirr : IsIrreducible M) {a : I →₀ ℝ} (ha : a ∈ aPos cs) : col χ a ≤ χ.order + 1 ∧ col (op χ) a = χ.order + 1 - col χ a := by
  obtain ⟨p, ⟨hp, hap⟩, _⟩ := (F72.Rot.levelsL1_of cs hirr χ).2.1 a ha
  have h1 := HXP6S3Aux.col_eq_at_level hirr hp hap
  rw [h1]
  exact ⟨hp, HXP6S3Aux.col_eq_at_level hirr (by rw [op_order]; omega) (lev_op hirr p a hp hap)⟩

theorem clusters_op (hirr : IsIrreducible M) : clusters (op χ) = clusters χ := by
  have h : gammaC (op χ) = gammaC χ := by
    ext s
    rw [F16.CpfApi.mem_gammaC_iff, F16.CpfApi.mem_gammaC_iff]
    refine and_congr_right fun hs => ?_
    refine forall₂_congr fun a ha => forall₂_congr fun b hb => forall_congr' fun _ => ?_
    exact F49.OptColind.compat_swap cs χ (op χ) (fun _ => rfl) a (hs ha) b (hs hb)
  ext s
  rw [cluster_iff_full_face, cluster_iff_full_face, h]

theorem G_nn (x y : I →₀ ℝ) : G (-x) (-y) = G x y := by simp only [map_neg, LinearMap.neg_apply, neg_neg]

theorem beta_op (hirr : IsIrreducible M) {a b : I →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) : beta (op χ) a b = beta χ b a := by
  obtain ⟨a1, a2⟩ := col_op (χ := χ) hirr ha
  obtain ⟨b1, b2⟩ := col_op (χ := χ) hirr hb
  rcases Nat.lt_or_ge (col χ b + 1) (col χ a) with h | h
  · rw [beta_far hirr ha hb (by omega), beta_far hirr hb ha (by omega), lpt_op, lpt_op, map_neg (T (op χ)), G_nn,
      ← G_T (χ := χ) (T (op χ) (lpt χ a)), T_op, G_symm]
  · rw [beta_near hirr ha hb (by omega), beta_near hirr hb ha (by omega), lpt_op, lpt_op, G_nn, G_symm]

/-- The row vectors of a colouring are the negative column vectors of the opposite colouring. -/
theorem isG_op (hirr : IsIrreducible M) {C : Finset (I →₀ ℝ)} (hC : C ⊆ aPos cs) {b g : I →₀ ℝ} (hb : b ∈ aPos cs) : IsG χ C b g ↔ IsH (op χ) C b (-g) := by
  refine forall₂_congr fun c hc => ?_
  rw [lpt_op, G_nn, beta_op hirr (hC hc) hb]

theorem csg_op (hirr : IsIrreducible M) {b c : I →₀ ℝ} (hb : b ∈ aPos cs) (hc : c ∈ aPos cs) : csg (op χ) b c = rs χ c b := by
  obtain ⟨a1, a2⟩ := col_op (χ := χ) hirr hb
  obtain ⟨b1, b2⟩ := col_op (χ := χ) hirr hc
  unfold csg rs
  by_cases h : col χ b + 2 ≤ col χ c
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

end Lifted

end QGFan

end ModFanN

section ModFanO

/-! # Y. Cofaces on the two sides, the adjoint determinant, the insertion sign -/

namespace QGFan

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
open private cfacet_subset_iff cfacet_mem_cpf card_cfacet topFace_iff cluster_at_wall exists_dominant_avoiding from Library.Steps.P6lfh34a Library.Steps.P6lxr
open private col_lt_order from Library.Steps.P6bnd
open private exists_unit_simple_pairings exists_generic_pair exists_flip_rank from Library.Steps.P6lxr
open private span_of_unit_last topFace_eq_cfacet from Library.Steps.P6s5cr
open private phi_onto from Library.Steps.P6thaw

attribute [local instance] F16.CPFVtx.linearOrder P6V.rootOrder

open HXP6LKGENAux QGChain QGLink

variable {I W : Type} [Fintype I] [Group W] [Finite W] {M : CoxeterMatrix I} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

/-- Then exactly one label `a` outside `R` gives a face `R ∪ a` with an unfolded vector in the span of `B` and `0 < L`. -/
theorem coface_side (hirr : IsIrreducible M) {E : Finset (I →₀ ℝ)} (hE : E ∈ clusters χ) {y : (I →₀ ℝ) → (I →₀ ℝ) → ℝ}
    (hy : ∀ a ∈ aPos cs, IsH χ E a (∑ d ∈ E, y a d • lpt χ d)) {B : Finset (I →₀ ℝ)} (hB : B ⊆ E) (lam x0 : (I →₀ ℝ) → ℝ) (hx0 : 0 < ∑ d ∈ B, lam d * x0 d)
    {R C0 : Finset (I →₀ ℝ)} (hC0 : C0 ∈ clusters χ) (hRC : R ⊆ C0) (hRB : ∀ r ∈ R, ∀ d ∈ E, d ∉ B → y r d = 0)
    (hRb : ∀ r ∈ R, ∑ d ∈ B, lam d * (csg χ r d * y r d) = 0) (hcard : R.card + 1 = B.card) :
    ∃ a, a ∉ R ∧ (∃ C ∈ clusters χ, insert a R ⊆ C) ∧ (∀ d ∈ E, d ∉ B → y a d = 0) ∧ 0 < ∑ d ∈ B, lam d * (csg χ a d * y a d) ∧
      ∀ a', a' ∉ R → (∃ C ∈ clusters χ, insert a' R ⊆ C) → (∀ d ∈ E, d ∉ B → y a' d = 0) → 0 < ∑ d ∈ B, lam d * (csg χ a' d * y a' d) → a' = a := by
  classical
  obtain ⟨hnear, hinj⟩ := unfold_facts hirr hE hy
  let L : (I →₀ ℝ) → ℝ := fun a => ∑ d ∈ B, lam d * (csg χ a d * y a d)
  change ∃ a, a ∉ R ∧ (∃ C ∈ clusters χ, insert a R ⊆ C) ∧ (∀ d ∈ E, d ∉ B → y a d = 0) ∧ 0 < L a ∧
      ∀ a', a' ∉ R → (∃ C ∈ clusters χ, insert a' R ⊆ C) → (∀ d ∈ E, d ∉ B → y a' d = 0) → 0 < L a' → a' = a
  let xx : (I →₀ ℝ) → ℝ := fun d => if d ∈ B then x0 d else 0
  have hCa : ∀ {C}, C ∈ clusters χ → ∀ a ∈ C, a ∈ aPos cs := fun hC a ha => cluster_labels hC ha
  -- comparison of coordinates
  have coef : ∀ (f g : (I →₀ ℝ) → ℝ), ∑ d ∈ E, f d • lpt χ d = ∑ d ∈ E, g d • lpt χ d → ∀ d ∈ E, f d = g d := fun f g h => expand_uniq hirr hE h
  have hvsum (S : Finset (I →₀ ℝ)) (s : (I →₀ ℝ) → ℝ) : ∑ a ∈ S, s a • vv χ E y a = ∑ d ∈ E, (∑ a ∈ S, s a * (csg χ a d * y a d)) • lpt χ d := by
    unfold vv
    simp only [Finset.smul_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => smul_smul _ _ _
  -- existence
  obtain ⟨η, hη, C, hC, hRC', s, hs0, hsR, hsum⟩ := hnear R C0 hC0 hRC (∑ d ∈ E, xx d • lpt χ d)
  have hsum' : ∀ d ∈ E, ∑ a ∈ C, s a * (csg χ a d * y a d) = ∑ r ∈ R, csg χ r d * y r d + η * xx d := by
    have h1 : ∑ r ∈ R, vv χ E y r = ∑ r ∈ R, (1 : ℝ) • vv χ E y r := Finset.sum_congr rfl fun r _ => (one_smul _ _).symm
    have h2 : η • ∑ d ∈ E, xx d • lpt χ d = ∑ d ∈ E, (η * xx d) • lpt χ d := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun d _ => smul_smul _ _ _
    rw [h1, hvsum, hvsum, h2, ← Finset.sum_add_distrib] at hsum
    intro d hd
    have := coef _ (fun d => ∑ r ∈ R, 1 * (csg χ r d * y r d) + η * xx d) (by
      rw [hsum]; exact Finset.sum_congr rfl fun d _ => (add_smul _ _ _).symm) d hd
    simpa only [one_mul] using this
  have hsig : ∀ d ∈ E, (∀ a ∈ C, 0 ≤ s a * (csg χ a d * y a d)) ∨ (∀ a ∈ C, s a * (csg χ a d * y a d) ≤ 0) := by
    intro d hd
    rcases col_signed hirr hC hE hd (y := y) (fun a ha => hy a (hCa hC a ha)) with h | h
    · exact Or.inl fun a ha => mul_nonneg (hs0 a ha) (h a ha)
    · exact Or.inr fun a ha => mul_nonpos_of_nonneg_of_nonpos (hs0 a ha) (h a ha)
  have hzero : ∀ d ∈ E, d ∉ B → ∀ a ∈ C, s a * (csg χ a d * y a d) = 0 := by
    intro d hd hdB
    have h1 := hsum' d hd
    have hz : ∑ r ∈ R, csg χ r d * y r d = 0 := Finset.sum_eq_zero fun r hr => by rw [hRB r hr d hd hdB, mul_zero]
    rw [hz, show xx d = 0 from ite_eq_right hdB, mul_zero, add_zero] at h1
    rcases hsig d hd with h | h
    · exact (Finset.sum_eq_zero_iff_of_nonneg h).1 h1
    · exact (Finset.sum_eq_zero_iff_of_nonpos h).1 h1
  have hlin : ∀ (S : Finset (I →₀ ℝ)) (c : (I →₀ ℝ) → ℝ), ∑ a ∈ S, c a * L a = ∑ d ∈ B, lam d * ∑ a ∈ S, c a * (csg χ a d * y a d) := by
    intro S c
    simp only [L, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => by ring
  have hpos : ∃ a ∈ C, 0 < s a * L a := by
    have h1 : ∑ a ∈ C, s a * L a = η * ∑ d ∈ B, lam d * x0 d := by
      rw [hlin]
      have h2 : ∑ r ∈ R, (1 : ℝ) * L r = 0 := Finset.sum_eq_zero fun r hr => by rw [show L r = 0 from hRb r hr, mul_zero]
      rw [hlin] at h2
      rw [Finset.mul_sum, ← zero_add (∑ d ∈ B, η * (lam d * x0 d)), ← h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [hsum' d (hB hd), show xx d = x0 d from ite_eq_left hd]
      simp only [one_mul]
      ring
    by_contra! hn
    have h3 := Finset.sum_nonpos hn
    rw [h1] at h3
    exact absurd h3 (not_le.2 (mul_pos hη hx0))
  obtain ⟨a, haC, hapos⟩ := hpos
  have hsa : 0 < s a := lt_of_le_of_ne (hs0 a haC) fun h => by rw [← h, zero_mul] at hapos; exact lt_irrefl _ hapos
  have hab : 0 < L a := (mul_pos_iff_of_pos_left hsa).1 hapos
  have haR : a ∉ R := fun h => by rw [show L a = 0 from hRb a h] at hab; exact lt_irrefl _ hab
  have haB : ∀ d ∈ E, d ∉ B → y a d = 0 := by
    intro d hd hdB
    have h1 := (mul_eq_zero.1 (hzero d hd hdB a haC)).resolve_left hsa.ne'
    have h2 : csg χ a d ≠ 0 := by
      intro h0
      have := csg_sq (χ := χ) a d
      rw [h0] at this
      norm_num at this
    exact (mul_eq_zero.1 h1).resolve_left h2
  refine ⟨a, haR, ⟨C, hC, Finset.insert_subset haC hRC'⟩, haB, hab, fun a' ha'R hC' ha'B ha'b => ?_⟩
  obtain ⟨C', hC', hsub'⟩ := hC'
  -- the unfolded vectors of `R ∪ a` are a basis of the span of `B`
  let S := insert a R
  have hSC : S ⊆ C := Finset.insert_subset haC hRC'
  have hSB : ∀ q ∈ S, ∀ d ∈ E, d ∉ B → y q d = 0 := by
    intro q hq d hd hdB
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact haB d hd hdB
    · exact hRB q hq d hd hdB
  let Φ : (S → ℝ) →ₗ[ℝ] (B → ℝ) := LinearMap.pi fun d => ∑ q : S, (csg χ q.1 d.1 * y q.1 d.1) • LinearMap.proj q
  have hΦ (c : S → ℝ) (d : B) : Φ c d = ∑ q : S, c q * (csg χ q.1 d.1 * y q.1 d.1) := by
    simp only [Φ, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun q _ => mul_comm _ _
  have hΦinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    let c' : (I →₀ ℝ) → ℝ := fun q => if h : q ∈ S then c ⟨q, h⟩ else 0
    have hc' (q : S) : c' q.1 = c q := dite_eq_left q.2
    have hu : ∑ q ∈ C, c' q • vv χ E y q = 0 := by
      rw [← Finset.sum_subset hSC fun q _ hq => by rw [show c' q = 0 from dite_eq_right hq, zero_smul], hvsum]
      refine Finset.sum_eq_zero fun d hd => ?_
      have : ∑ q ∈ S, c' q * (csg χ q d * y q d) = 0 := by
        by_cases hdB : d ∈ B
        · have h1 := congrFun hc ⟨d, hdB⟩
          rw [hΦ] at h1
          rw [← Finset.sum_coe_sort]
          simp only [hc']
          exact h1
        · exact Finset.sum_eq_zero fun q hq => by rw [hSB q hq d hd hdB, mul_zero, mul_zero]
      rw [this, zero_smul]
    have hx0 : ∑ q ∈ C, c' q • lpt χ q = 0 := by
      by_contra hne
      have := unfold_pos hirr hC hE (fun a ha => hy a (hCa hC a ha)) c' hne
      have hu' : ∑ a ∈ C, c' a • ∑ d ∈ E, (csg χ a d * y a d) • lpt χ d = 0 := hu
      rw [hu', map_zero, sub_zero, map_zero] at this
      exact lt_irrefl _ this
    funext q
    have h1 := expand_uniq hirr hC (c := c') (c' := fun _ => 0) (by rw [hx0]; simp) q.1 (hSC q.2)
    rw [hc'] at h1
    exact h1
  have hScard : S.card = B.card := by rw [Finset.card_insert_of_notMem haR, hcard]
  have hΦsurj : Function.Surjective Φ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hScard])).1 hΦinj
  obtain ⟨c, hc⟩ := hΦsurj fun d => csg χ a' d.1 * y a' d.1
  let c' : (I →₀ ℝ) → ℝ := fun q => if h : q ∈ S then c ⟨q, h⟩ else 0
  have hc' (q : S) : c' q.1 = c q := dite_eq_left q.2
  have hrep : ∀ d ∈ E, csg χ a' d * y a' d = ∑ q ∈ S, c' q * (csg χ q d * y q d) := by
    intro d hd
    by_cases hdB : d ∈ B
    · have h1 := congrFun hc ⟨d, hdB⟩
      rw [hΦ] at h1
      rw [← Finset.sum_coe_sort]
      simp only [hc']
      exact h1.symm
    · rw [ha'B d hd hdB, mul_zero]
      exact (Finset.sum_eq_zero fun q hq => by rw [hSB q hq d hd hdB, mul_zero, mul_zero]).symm
  have hca : 0 < c' a := by
    have h1 : L a' = ∑ q ∈ S, c' q * L q := by
      rw [hlin]
      exact Finset.sum_congr rfl fun d hd => by rw [hrep d (hB hd)]
    rw [Finset.sum_insert haR, Finset.sum_eq_zero fun r hr => by rw [show L r = 0 from hRb r hr, mul_zero], add_zero] at h1
    rw [h1] at ha'b
    exact (mul_pos_iff_of_pos_right hab).1 ha'b
  -- a common point of the two cones
  let ε : ℝ := (1 + ∑ r ∈ R, |c' r|)⁻¹
  have hden : 0 < 1 + ∑ r ∈ R, |c' r| := by have := Finset.sum_nonneg (s := R) (f := fun r => |c' r|) fun _ _ => abs_nonneg _; linarith
  have hε : 0 < ε := inv_pos.2 hden
  have hεr : ∀ r ∈ R, 0 < 1 + ε * c' r := by
    intro r hr
    have h1 : |c' r| ≤ ∑ r ∈ R, |c' r| := Finset.single_le_sum (f := fun r => |c' r|) (fun _ _ => abs_nonneg _) hr
    have h2 : ε * |c' r| < 1 := by
      rw [inv_mul_lt_iff₀ hden]; linarith
    have h3 : -(ε * |c' r|) ≤ ε * c' r := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_abs_le _) hε.le
    linarith
  let s1 : (I →₀ ℝ) → ℝ := fun q => if q = a' then ε else if q ∈ R then 1 else 0
  let s2 : (I →₀ ℝ) → ℝ := fun q => if q = a then ε * c' a else if q ∈ R then 1 + ε * c' q else 0
  have hS' : insert a' R ⊆ C' := hsub'
  have v1 : s1 a' = ε := ite_eq_left rfl
  have v1' : ∀ r ∈ R, s1 r = 1 := fun r hr => (ite_eq_right (fun h : r = a' => ha'R (h ▸ hr))).trans (ite_eq_left hr)
  have v1o : ∀ q, q ≠ a' → q ∉ R → s1 q = 0 := fun q h h' => (ite_eq_right h).trans (ite_eq_right h')
  have v2 : s2 a = ε * c' a := ite_eq_left rfl
  have v2' : ∀ r ∈ R, s2 r = 1 + ε * c' r := fun r hr => (ite_eq_right (fun h : r = a => haR (h ▸ hr))).trans (ite_eq_left hr)
  have v2o : ∀ q, q ≠ a → q ∉ R → s2 q = 0 := fun q h h' => (ite_eq_right h).trans (ite_eq_right h')
  have e1 : ∑ q ∈ C', s1 q • vv χ E y q = ε • vv χ E y a' + ∑ r ∈ R, vv χ E y r := by
    rw [← Finset.sum_subset hS' fun q _ hq => by
      rw [Finset.mem_insert, not_or] at hq
      rw [v1o q hq.1 hq.2, zero_smul], Finset.sum_insert ha'R, v1]
    congr 1
    exact Finset.sum_congr rfl fun r hr => by rw [v1' r hr, one_smul]
  have e2 : ∑ q ∈ C, s2 q • vv χ E y q = ε • ∑ q ∈ S, c' q • vv χ E y q + ∑ r ∈ R, vv χ E y r := by
    rw [← Finset.sum_subset hSC fun q _ hq => by
      rw [Finset.mem_insert, not_or] at hq
      rw [v2o q hq.1 hq.2, zero_smul], Finset.sum_insert haR, Finset.sum_insert haR, smul_add, smul_smul, Finset.smul_sum, add_assoc, ← Finset.sum_add_distrib, v2]
    congr 1
    exact Finset.sum_congr rfl fun r hr => by rw [v2' r hr, smul_smul, add_smul, one_smul, add_comm]
  have e3 : vv χ E y a' = ∑ q ∈ S, c' q • vv χ E y q := by
    rw [hvsum]
    unfold vv
    exact Finset.sum_congr rfl fun d hd => by rw [hrep d hd]
  have h1pos : ∀ q ∈ C', 0 ≤ s1 q := fun q _ => by
    by_cases h : q = a'
    · rw [h, v1]; exact hε.le
    · by_cases h' : q ∈ R
      · rw [v1' q h']; exact zero_le_one
      · rw [v1o q h h']
  have h2pos : ∀ q ∈ C, 0 ≤ s2 q := fun q _ => by
    by_cases h : q = a
    · rw [h, v2]; exact (mul_pos hε hca).le
    · by_cases h' : q ∈ R
      · rw [v2' q h']; exact (hεr q h').le
      · rw [v2o q h h']
  have hpt := hinj C' hC' C hC s1 s2 h1pos h2pos (by rw [e1, e2, e3])
  have h3 := cone_uniq hirr hC' hC h1pos h2pos hpt a' (hS' (Finset.mem_insert_self _ _)) (by rw [v1]; exact hε.ne')
  by_contra hne
  have h5 := h3.2
  rw [v2o a' hne ha'R, v1] at h5
  exact hε.ne h5

/-- The unfolded vectors of a face are independent. -/
theorem unfold_indep (hirr : IsIrreducible M) {C E : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (hE : E ∈ clusters χ)
    {y : (I →₀ ℝ) → (I →₀ ℝ) → ℝ} (hy : ∀ a ∈ C, IsH χ E a (∑ d ∈ E, y a d • lpt χ d)) (c : (I →₀ ℝ) → ℝ)
    (h : ∀ d ∈ E, ∑ q ∈ C, c q * (csg χ q d * y q d) = 0) : ∀ q ∈ C, c q = 0 := by
  have hx0 : ∑ q ∈ C, c q • lpt χ q = 0 := by
    by_contra hne
    have := unfold_pos hirr hC hE hy c hne
    have hu : ∑ a ∈ C, c a • ∑ d ∈ E, (csg χ a d * y a d) • lpt χ d = 0 := by
      simp only [Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun d hd => ?_
      simp only [smul_smul]
      rw [← Finset.sum_smul, h d hd, zero_smul]
    rw [hu, map_zero, sub_zero, map_zero] at this
    exact lt_irrefl _ this
  intro q hq
  exact expand_uniq hirr hC (c := c) (c' := fun _ => 0) (by rw [hx0]; simp) q hq

end Lifted

section Abstract

open Matrix

/-- `F = -1` on `span e` modulo `span f`, and `F' = -1` on `span f` modulo `span e`, both with values in the common
part. Then the two restrictions have the same determinant. -/
theorem adj_det {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι] [DecidableEq ι] (q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hq : ∀ x, x ≠ 0 → 0 < q x x) (F F' : V →ₗ[ℝ] V) (hadj : ∀ x y, q (F x) y = q x (F' y)) {e f : ι → V} (he : LinearIndependent ℝ e) (hf : LinearIndependent ℝ f)
    (P1 P2 : Matrix ι ι ℝ) (h1 : ∀ j, F (e j) = ∑ k, P1 j k • e k) (h2 : ∀ j, F' (f j) = ∑ k, P2 j k • f k)
    (h3 : ∀ j, F (e j) + e j ∈ Submodule.span ℝ (Set.range f)) (h4 : ∀ j, F' (f j) + f j ∈ Submodule.span ℝ (Set.range e)) : P1.det = P2.det := by
  classical
  let Z := Submodule.span ℝ (Set.range e) ⊓ Submodule.span ℝ (Set.range f)
  let z := Module.finBasis ℝ Z
  have hN : ∀ j, F (e j) + e j ∈ Z := fun j => ⟨by
    refine Submodule.add_mem _ ?_ (Submodule.subset_span ⟨j, rfl⟩)
    rw [h1]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩), h3 j⟩
  have hN' : ∀ j, F' (f j) + f j ∈ Z := fun j => ⟨h4 j, by
    refine Submodule.add_mem _ ?_ (Submodule.subset_span ⟨j, rfl⟩)
    rw [h2]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)⟩
  -- the general half
  have half : ∀ (F : V →ₗ[ℝ] V) (e : ι → V), LinearIndependent ℝ e → ∀ P1 : Matrix ι ι ℝ, (∀ j, F (e j) = ∑ k, P1 j k • e k) → (∀ j, F (e j) + e j ∈ Z) →
      (∀ k, (z k : V) ∈ Submodule.span ℝ (Set.range e)) →
      ∃ al : Matrix (Fin (Module.finrank ℝ Z)) (Fin (Module.finrank ℝ Z)) ℝ, (∀ k, F (z k) = ∑ l, al k l • (z l : V)) ∧ P1.det = (-1) ^ Fintype.card ι * ((-1) ^ Module.finrank ℝ Z * al.det) := by
    intro F e he P1 h1 hN hz
    choose p hp using fun k => (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hz k)
    let n : Matrix ι (Fin (Module.finrank ℝ Z)) ℝ := Matrix.of fun j k => z.repr ⟨_, hN j⟩ k
    let p' : Matrix (Fin (Module.finrank ℝ Z)) ι ℝ := Matrix.of p
    have hn : ∀ j, F (e j) + e j = ∑ k, n j k • (z k : V) := by
      intro j
      have := congrArg Subtype.val (z.sum_repr ⟨_, hN j⟩)
      rw [Submodule.coe_sum] at this
      exact this.symm
    have hP : P1 = n * p' - 1 := by
      ext j j'
      have h5 : ∑ k, P1 j k • e k = ∑ k, (n * p' - 1 : Matrix ι ι ℝ) j k • e k := by
        rw [← h1]
        have h6 : ∑ k, (n * p' - 1 : Matrix ι ι ℝ) j k • e k = ∑ k, (n * p') j k • e k - e j := by
          simp only [Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        rw [h6, eq_sub_iff_add_eq, hn]
        simp only [Matrix.mul_apply, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← hp k, Finset.smul_sum]
        exact Finset.sum_congr rfl fun l _ => smul_smul _ _ _
      exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 he (fun k => P1 j k - (n * p' - 1 : Matrix ι ι ℝ) j k) (by simp only [sub_smul, Finset.sum_sub_distrib]; rw [h5, sub_self]) j')
    refine ⟨p' * n - 1, fun k => ?_, ?_⟩
    · have h6 : ∑ l, (p' * n - 1 : Matrix (Fin (Module.finrank ℝ Z)) (Fin (Module.finrank ℝ Z)) ℝ) k l • (z l : V) = ∑ l, (p' * n) k l • (z l : V) - z k := by
        simp only [Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [h6, eq_sub_iff_add_eq]
      conv_lhs => rw [← hp k]
      rw [map_sum, ← Finset.sum_add_distrib]
      simp only [Matrix.mul_apply, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, ← smul_add, hn, Finset.smul_sum]
      exact Finset.sum_congr rfl fun l _ => smul_smul _ _ _
    · have h7 : (n * p' - 1).det = (-1) ^ Fintype.card ι * (1 - n * p').det := by rw [← Matrix.det_neg, neg_sub]
      have h8 : (p' * n - 1).det = (-1) ^ Module.finrank ℝ Z * (1 - p' * n).det := by
        rw [show p' * n - 1 = -(1 - p' * n) by rw [neg_sub], Matrix.det_neg, Fintype.card_fin]
      rw [hP, h7, h8, ← mul_assoc ((-1 : ℝ) ^ Module.finrank ℝ Z), ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, Matrix.det_one_sub_mul_comm]
  obtain ⟨al, a1, a2⟩ := half F e he P1 h1 hN fun k => (z k).2.1
  obtain ⟨be, b1, b2⟩ := half F' f hf P2 h2 hN' fun k => (z k).2.2
  rw [a2, b2]
  congr 2
  let S : Matrix (Fin (Module.finrank ℝ Z)) (Fin (Module.finrank ℝ Z)) ℝ := Matrix.of fun k l => q (z k) (z l)
  have hS : al * S = S * beᵀ := by
    ext k m
    simp only [Matrix.mul_apply, Matrix.transpose_apply, S, Matrix.of_apply]
    have h5 := hadj (z k) (z m)
    rw [a1, b1, map_sum, LinearMap.sum_apply, map_sum] at h5
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h5
    rw [h5]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hSd : S.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hvS⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    let x : V := ∑ k, v k • (z k : V)
    have hx : x ≠ 0 := by
      intro hx0
      apply hv
      have h6 : ∑ k, v k • z k = 0 := Subtype.ext (by rw [Submodule.coe_sum]; exact hx0)
      exact funext fun k => Fintype.linearIndependent_iff.1 z.linearIndependent v h6 k
    have h7 := hq x hx
    have h8 : q x x = 0 := by
      change q x (∑ m, v m • (z m : V)) = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun m _ => ?_
      have h9 : q x (z m) = 0 := by
        have := congrFun hvS m
        simp only [Matrix.vecMul, dotProduct, S, Matrix.of_apply, Pi.zero_apply] at this
        rw [← this]
        change q (∑ k, v k • (z k : V)) (z m) = _
        rw [map_sum, LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun k _ => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [map_smul, h9, smul_zero]
    exact h7.ne' h8
  have h9 := congrArg Matrix.det hS
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mul_comm] at h9
  exact mul_left_cancel₀ hSd h9

/-- The sign of an insertion in a sorted alternating product. -/
theorem insert_sign {V P : Type*} [LinearOrder V] [AddCommGroup P] [Module ℝ P] {n : ℕ} (om : P [⋀^Fin (n + 1)]→ₗ[ℝ] ℝ) (f : V → P) {r : Finset V} (hr : r.card = n) {v : V}
    (hv : v ∉ r) (h : (insert v r).card = n + 1) :
    om (fun i => f ((insert v r).orderEmbOfFin h i)) = ((F1.sign (insert v r) v : ℤ) : ℝ) * om (Matrix.vecCons (f v) fun i => f (r.orderEmbOfFin hr i)) := by
  classical
  let o := (insert v r).orderEmbOfFin h
  obtain ⟨p, hp⟩ : ∃ p, o p = v := by
    have : v ∈ Set.range o := by rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.2 (Finset.mem_insert_self _ _)
    exact this
  have hsign : F1.sign (insert v r) v = (-1) ^ (p : ℕ) := by
    unfold F1.sign
    congr 1
    have h1 : (insert v r).filter (fun u => u < v) = (Finset.univ.filter fun i : Fin (n + 1) => i < p).map o.toEmbedding := by
      ext u
      rw [Finset.mem_filter, Finset.mem_map]
      constructor
      · rintro ⟨h2, h3⟩
        have : u ∈ Set.range o := by rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.2 h2
        obtain ⟨i, rfl⟩ := this
        exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, o.lt_iff_lt.1 (by rwa [hp])⟩, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨Finset.orderEmbOfFin_mem _ h i, by have := o.lt_iff_lt.2 (Finset.mem_filter.1 hi).2; rwa [hp] at this⟩
    rw [h1, Finset.card_map]
    have h2 : (Finset.univ.filter fun i : Fin (n + 1) => i < p) = Finset.Iio p := by ext i; simp
    rw [h2, Fin.card_Iio]
  have hr' : ∀ j, r.orderEmbOfFin hr j = o (p.succAbove j) := by
    have h1 : (fun j => o (p.succAbove j)) = r.orderEmbOfFin hr := by
      refine Finset.orderEmbOfFin_unique hr (fun j => ?_) (o.strictMono.comp (Fin.strictMono_succAbove p))
      have h2 : o (p.succAbove j) ∈ insert v r := Finset.orderEmbOfFin_mem _ h _
      refine (Finset.mem_insert.1 h2).resolve_left fun h3 => Fin.succAbove_ne p j (o.injective ?_)
      rw [h3, hp]
    exact fun j => (congrFun h1 j).symm
  have h2 : (fun i => f ((insert v r).orderEmbOfFin h i)) = p.insertNth (f v) (fun i => f (r.orderEmbOfFin hr i)) := by
    funext i
    refine Fin.succAboveCases p ?_ (fun j => ?_) i
    · rw [Fin.insertNth_apply_same]; exact congrArg f hp
    · rw [Fin.insertNth_apply_succAbove, hr']
  rw [h2, hsign]
  have := om.map_insertNth p (f v) (fun i => f (r.orderEmbOfFin hr i))
  rw [this]
  simp

end Abstract

end QGFan

end ModFanO

section ModFanP

/-! # Z. Signs of sorted minors of the unfolded coordinates form a cycle -/

namespace QGFan

/-- The determinant of the vectors `f v`, `v ∈ s`, in the increasing order of `s`; `0` if `s` has another size. -/
noncomputable def DT {V : Type*} [LinearOrder V] (d : ℕ) (s : Finset V) (f : V → Fin d → ℝ) : ℝ :=
  if h : s.card = d then Matrix.det (Matrix.of fun i => f (s.orderEmbOfFin h i)) else 0

theorem DT_insert {V : Type*} [LinearOrder V] {n : ℕ} (f : V → Fin (n + 1) → ℝ) {r : Finset V} (hr : r.card = n) {v : V} (hv : v ∉ r) :
    DT (n + 1) (insert v r) f = ((F1.sign (insert v r) v : ℤ) : ℝ) * Matrix.det (Matrix.of (Matrix.vecCons (f v) fun i => f (r.orderEmbOfFin hr i))) := by
  have h : (insert v r).card = n + 1 := by rw [Finset.card_insert_of_notMem hv, hr]
  unfold DT
  rw [dif_pos h]
  exact insert_sign Matrix.detRowAlternating f hr hv h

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
open private cfacet_subset_iff cfacet_mem_cpf card_cfacet topFace_iff cluster_at_wall exists_dominant_avoiding from Library.Steps.P6lfh34a Library.Steps.P6lxr
open private col_lt_order from Library.Steps.P6bnd
open private exists_unit_simple_pairings exists_generic_pair exists_flip_rank from Library.Steps.P6lxr
open private span_of_unit_last topFace_eq_cfacet from Library.Steps.P6s5cr
open private phi_onto from Library.Steps.P6thaw

attribute [local instance] F16.CPFVtx.linearOrder P6V.rootOrder

open HXP6LKGENAux QGChain QGLink

variable {I W : Type} [Fintype I] [Group W] [Finite W] {M : CoxeterMatrix I} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

/-- `A` is a face with `|B|` labels whose coordinates outside `B` vanish. -/
def Good (χ : Bicolouring cs) (E B : Finset (I →₀ ℝ)) (y : (I →₀ ℝ) → (I →₀ ℝ) → ℝ) (A : Finset (I →₀ ℝ)) : Prop :=
  (∃ C ∈ clusters χ, A ⊆ C) ∧ A.card = B.card ∧ ∀ a ∈ A, ∀ d ∈ E, d ∉ B → y a d = 0

/-- The minor of a good face is not zero. -/
theorem minor_ne (hirr : IsIrreducible M) {E : Finset (I →₀ ℝ)} (hE : E ∈ clusters χ) {y : (I →₀ ℝ) → (I →₀ ℝ) → ℝ}
    (hy : ∀ a ∈ aPos cs, IsH χ E a (∑ d ∈ E, y a d • lpt χ d)) {B : Finset (I →₀ ℝ)} {d : ℕ} (b : Fin d → (I →₀ ℝ)) (hbB : Finset.univ.image b = B)
    (P : (I →₀ ℝ) → CPFVtx I) (hP : ∀ a, (P a).root = a) {A : Finset (I →₀ ℝ)} (hA : Good χ E B y A) (hd : B.card = d) :
    DT d (A.image P) (fun v j => csg χ v.root (b j) * y v.root (b j)) ≠ 0 := by
  classical
  obtain ⟨⟨C, hC, hAC⟩, hAc, hA0⟩ := hA
  have hPi : Function.Injective P := fun a a' h => by rw [← hP a, ← hP a', h]
  have hc : (A.image P).card = d := by rw [Finset.card_image_of_injective _ hPi, hAc, hd]
  unfold DT
  rw [dif_pos hc]
  intro h0
  obtain ⟨c, hc0, hcM⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  apply hc0
  let o := (A.image P).orderEmbOfFin hc
  have hoA : ∀ i, (o i).root ∈ A := fun i => by
    obtain ⟨a, ha, he⟩ := Finset.mem_image.1 (Finset.orderEmbOfFin_mem _ hc i)
    rw [show o i = P a from he.symm, hP]; exact ha
  have hoP : ∀ i, o i = P (o i).root := fun i => by
    obtain ⟨a, ha, he⟩ := Finset.mem_image.1 (Finset.orderEmbOfFin_mem _ hc i)
    rw [show o i = P a from he.symm, hP]
  have hoi : Function.Injective fun i => (o i).root := fun i j h => o.injective (by rw [hoP i, hoP j]; exact congrArg P h)
  have hoim : Finset.univ.image (fun i => (o i).root) = A := by
    refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) ?_
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ha; exact hoA i
    · rw [Finset.card_image_of_injective _ hoi, Finset.card_fin, hAc, hd]
  let c' : (I →₀ ℝ) → ℝ := fun a => ∑ i, if (o i).root = a then c i else 0
  have hc' : ∀ i, c' (o i).root = c i := fun i => by
    change ∑ j, (if (o j).root = (o i).root then c j else 0) = c i
    rw [Finset.sum_eq_single i (fun j _ hne => ite_eq_right fun h => hne (hoi h)) (fun h => (h (Finset.mem_univ _)).elim), ite_eq_left rfl]
  have hc'0 : ∀ a, a ∉ A → c' a = 0 := fun a ha => Finset.sum_eq_zero fun i _ => ite_eq_right fun h : (o i).root = a => ha (h ▸ hoA i)
  have key := unfold_indep hirr hC hE (fun a ha => hy a (cluster_labels hC ha)) c' (by
    intro d hdE
    rw [← Finset.sum_subset hAC fun a _ ha => by rw [hc'0 a ha, zero_mul]]
    by_cases hdB : d ∈ B
    · rw [← hbB] at hdB
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hdB
      rw [← hoim, Finset.sum_image fun i _ j _ h => hoi h]
      have := congrFun hcM j
      simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => by rw [hc']
    · exact Finset.sum_eq_zero fun a ha => by rw [hA0 a ha d hdE hdB, mul_zero, mul_zero])
  funext i
  rw [← hc' i]
  exact key _ (hAC (hoA i))

theorem col_cycle (hirr : IsIrreducible M) {E : Finset (I →₀ ℝ)} (hE : E ∈ clusters χ) {y : (I →₀ ℝ) → (I →₀ ℝ) → ℝ}
    (hy : ∀ a ∈ aPos cs, IsH χ E a (∑ d ∈ E, y a d • lpt χ d)) {B : Finset (I →₀ ℝ)} (hB : B ⊆ E) {n : ℕ} (b : Fin (n + 1) → (I →₀ ℝ)) (hb : Function.Injective b)
    (hbB : Finset.univ.image b = B) (P : (I →₀ ℝ) → CPFVtx I) (hP : ∀ a, (P a).root = a) (U : Finset (CPFVtx I)) (hU : ∀ A, Good χ E B y A → ∀ a ∈ A, P a ∈ U)
    (c : Finset (CPFVtx I) → ℤ) (h1 : ∀ A, Good χ E B y A → c (A.image P) = SignType.sign (DT (n + 1) (A.image P) fun v j => csg χ v.root (b j) * y v.root (b j)))
    (h0 : ∀ s, c s ≠ 0 → ∃ A, Good χ E B y A ∧ s = A.image P) : ∀ r, r.card = n → D U c r = 0 := by
  classical
  intro r hr
  have hPi : Function.Injective P := fun a a' h => by rw [← hP a, ← hP a', h]
  have hBc : B.card = n + 1 := by rw [← hbB, Finset.card_image_of_injective _ hb, Finset.card_fin]
  let f : CPFVtx I → Fin (n + 1) → ℝ := fun v j => csg χ v.root (b j) * y v.root (b j)
  let ell : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ := (Matrix.detRowAlternating (R := ℝ) (n := Fin (n + 1))).toMultilinearMap.toLinearMap (Matrix.vecCons 0 fun i => f (r.orderEmbOfFin hr i)) 0
  have hell : ∀ x, ell x = Matrix.det (Matrix.of (Matrix.vecCons x fun i => f (r.orderEmbOfFin hr i))) := by
    intro x
    change Matrix.detRowAlternating (Function.update (Matrix.vecCons 0 fun i => f (r.orderEmbOfFin hr i)) 0 x) = _
    rw [show Function.update (Matrix.vecCons (0 : Fin (n + 1) → ℝ) fun i => f (r.orderEmbOfFin hr i)) 0 x = Matrix.vecCons x fun i => f (r.orderEmbOfFin hr i) from Fin.update_cons_zero _ _ _]
    rfl
  by_cases hex : ∃ v ∈ U \ r, c (insert v r) ≠ 0
  swap
  · push Not at hex
    exact Finset.sum_eq_zero fun v hv => by rw [hex v hv, mul_zero]
  -- the ridge is a face
  have unpl : ∀ v, v ∉ r → c (insert v r) ≠ 0 → ∃ a R, a ∉ R ∧ Good χ E B y (insert a R) ∧ v = P a ∧ r = R.image P := by
    intro v hv hne
    obtain ⟨A, hA, he⟩ := h0 _ hne
    obtain ⟨a, ha, hav⟩ := Finset.mem_image.1 (he ▸ Finset.mem_insert_self v r)
    refine ⟨a, A.erase a, Finset.notMem_erase _ _, by rwa [Finset.insert_erase ha], hav.symm, ?_⟩
    rw [Finset.image_erase hPi, ← he, hav, Finset.erase_insert hv]
  obtain ⟨v0, hv0, hne0⟩ := hex
  obtain ⟨a0, R, ha0, hgood0, rfl, hrR⟩ := unpl v0 (Finset.mem_sdiff.1 hv0).2 hne0
  have hRi : ∀ R', r = R'.image P → R' = R := fun R' h => Finset.image_injective hPi (h.symm.trans hrR)
  obtain ⟨⟨C0, hC0, hsub0⟩, hcard0, hz0⟩ := hgood0
  have hRc : R.card + 1 = B.card := by rw [← hcard0, Finset.card_insert_of_notMem ha0]
  have hPr : ∀ a, a ∉ R → P a ∉ r := by
    intro a ha h
    rw [hrR] at h
    obtain ⟨a', h1, h2⟩ := Finset.mem_image.1 h
    exact ha (hPi h2 ▸ h1)
  have hins : ∀ a, insert (P a) r = (insert a R).image P := fun a => by rw [Finset.image_insert, hrR]
  -- the functional on labels
  let co : (I →₀ ℝ) → Fin (n + 1) → ℝ := fun a j => csg χ a (b j) * y a (b j)
  have hco : ∀ a, f (P a) = co a := fun a => by funext j; simp only [f, co, hP]
  let lam : (I →₀ ℝ) → ℝ := fun d => ∑ j, if b j = d then ell (Pi.single j 1) else 0
  have hlam : ∀ j, lam (b j) = ell (Pi.single j 1) := fun j => by
    change ∑ i, (if b i = b j then ell (Pi.single i 1) else 0) = _
    rw [Finset.sum_eq_single j (fun i _ hne => ite_eq_right fun h => hne (hb h)) (fun h => (h (Finset.mem_univ _)).elim), ite_eq_left rfl]
  have hsum : ∀ g : (I →₀ ℝ) → ℝ, ∑ d ∈ B, lam d * g d = ell fun j => g (b j) := by
    intro g
    rw [← hbB, Finset.sum_image fun i _ j _ h => hb h]
    conv_rhs => rw [show (fun j => g (b j)) = ∑ j, g (b j) • (Pi.single j 1 : Fin (n + 1) → ℝ) by
      funext i; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hlam, map_smul, smul_eq_mul, mul_comm]
  have hval : ∀ a, a ∉ R → Good χ E B y (insert a R) → ((F1.sign (insert (P a) r) (P a) : ℤ) : ℤ) * c (insert (P a) r) = SignType.sign (ell (co a)) ∧ ell (co a) ≠ 0 := by
    intro a ha hg
    have h2 := h1 _ hg
    have h3 := minor_ne hirr hE hy b hbB P hP hg hBc
    rw [← hins] at h2 h3
    have h4 := DT_insert f hr (hPr a ha)
    rw [← hell, hco] at h4
    change c _ = SignType.sign (DT (n + 1) _ f) at h2
    change DT (n + 1) _ f ≠ 0 at h3
    rw [h4] at h2 h3
    refine ⟨?_, right_ne_zero_of_mul h3⟩
    rw [h2]
    have h5 : F1.sign (insert (P a) r) (P a) = 1 ∨ F1.sign (insert (P a) r) (P a) = -1 := neg_one_pow_eq_or ℤ _
    rcases h5 with h5 | h5 <;> rw [h5]
    · simp
    · simp [Left.sign_neg]
  have hR0 : ∀ q ∈ R, ell (co q) = 0 := by
    intro q hq
    rw [hell]
    obtain ⟨i, hi⟩ : ∃ i, r.orderEmbOfFin hr i = P q := by
      have : P q ∈ Set.range (r.orderEmbOfFin hr) := by rw [Finset.range_orderEmbOfFin, hrR]; exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hq)
      exact this
    refine Matrix.det_zero_of_row_eq (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm ?_
    funext j
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
    rw [hi, hco]
  have hzR : ∀ q ∈ R, ∀ d ∈ E, d ∉ B → y q d = 0 := fun q hq => hz0 q (Finset.mem_insert_of_mem hq)
  have hRC : R ⊆ C0 := (Finset.subset_insert _ _).trans hsub0
  have hne : ell (co a0) ≠ 0 := (hval a0 ha0 ⟨⟨C0, hC0, hsub0⟩, hcard0, hz0⟩).2
  -- the two sides
  have side : ∀ e : ℝ, e ≠ 0 → ∃ a, a ∉ R ∧ Good χ E B y (insert a R) ∧ 0 < e * ell (co a) ∧ ∀ a', a' ∉ R → Good χ E B y (insert a' R) → 0 < e * ell (co a') → a' = a := by
    intro e he
    have hs : ∀ g : (I →₀ ℝ) → ℝ, ∑ d ∈ B, (e * lam d) * g d = e * ell fun j => g (b j) := fun g => by
      rw [← hsum, Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => mul_assoc _ _ _
    obtain ⟨a, u1, u2, u3, u4, u5⟩ := coface_side hirr hE hy hB (fun d => e * lam d) (fun d => (e * ell (co a0)) * (csg χ a0 d * y a0 d)) (by
      rw [hs]
      have : (fun j => (e * ell (co a0)) * (csg χ a0 (b j) * y a0 (b j))) = (e * ell (co a0)) • co a0 := rfl
      rw [this, map_smul, smul_eq_mul, mul_comm (e * ell (co a0)), ← mul_assoc]
      exact mul_self_pos.2 (mul_ne_zero he hne)) hC0 hRC hzR (fun q hq => by rw [hs]; exact (congrArg (e * ·) (hR0 q hq)).trans (mul_zero _)) hRc
    rw [hs] at u4
    refine ⟨a, u1, ⟨u2, by rw [Finset.card_insert_of_notMem u1, hRc], fun q hq => ?_⟩, u4, fun a' w1 w2 w3 => u5 a' w1 w2.1 (w2.2.2 a' (Finset.mem_insert_self _ _)) (by rw [hs]; exact w3)⟩
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact u3
    · exact hzR q hq
  obtain ⟨p, p1, p2, p3, p4⟩ := side 1 one_ne_zero
  obtain ⟨m, m1, m2, m3, m4⟩ := side (-1) (by norm_num)
  rw [one_mul] at p3
  have hpm : p ≠ m := by rintro rfl; linarith
  have hPmem : ∀ a, a ∉ R → Good χ E B y (insert a R) → P a ∈ U \ r := fun a ha hg => Finset.mem_sdiff.2 ⟨hU _ hg a (Finset.mem_insert_self _ _), hPr a ha⟩
  unfold D
  rw [Finset.sum_eq_add (P p) (P m) (fun h => hpm (hPi h)) (fun v hv hvn => ?_) (fun h => (h (hPmem p p1 p2)).elim) (fun h => (h (hPmem m m1 m2)).elim)]
  · rw [(hval p p1 p2).1, (hval m m1 m2).1, sign_pos p3, sign_neg (by linarith)]
    simp
  · by_cases hz : c (insert v r) = 0
    · rw [hz, mul_zero]
    · exfalso
      obtain ⟨a, R', w1, w2, rfl, w4⟩ := unpl v (Finset.mem_sdiff.1 hv).2 hz
      obtain rfl := hRi R' w4
      rcases lt_or_gt_of_ne (hval a w1 w2).2 with h | h
      · exact hvn.2 (congrArg P (m4 a w1 w2 (by linarith)))
      · exact hvn.1 (congrArg P (p4 a w1 w2 (by linarith)))

end Lifted

end QGFan

end ModFanP

section ModFanQ

namespace QGFan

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
open private cfacet_subset_iff cfacet_mem_cpf card_cfacet topFace_iff cluster_at_wall exists_dominant_avoiding from Library.Steps.P6lfh34a Library.Steps.P6lxr
open private col_lt_order from Library.Steps.P6bnd
open private exists_unit_simple_pairings exists_generic_pair exists_flip_rank from Library.Steps.P6lxr
open private span_of_unit_last topFace_eq_cfacet from Library.Steps.P6s5cr
open private phi_onto from Library.Steps.P6thaw

attribute [local instance] F16.CPFVtx.linearOrder P6V.rootOrder

open HXP6LKGENAux QGChain QGLink

variable {I W : Type} [Fintype I] [Group W] [Finite W] {M : CoxeterMatrix I} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

/-- `A ⊆ C`, `B ⊆ E` have `d` labels each; the column vectors of `A` lie in the span of `B` and the row vectors
of `B` lie in the span of `A`. The signed minor of the columns and the signed minor of the rows have the same sign. -/
theorem minor_symm (hirr : IsIrreducible M) {C E : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (hE : E ∈ clusters χ) {ρ : W} (hρ : Partner χ C E ρ)
    {y x : (I →₀ ℝ) → (I →₀ ℝ) → ℝ} (hy : ∀ a ∈ aPos cs, IsH χ E a (∑ d ∈ E, y a d • lpt χ d)) (hx : ∀ b ∈ aPos cs, IsG χ C b (∑ i ∈ C, x b i • lpt χ i))
    {d : ℕ} (a b : Fin d → (I →₀ ℝ)) (ha : Function.Injective a) (hb : Function.Injective b) (haC : ∀ i, a i ∈ C) (hbE : ∀ j, b j ∈ E)
    (hA0 : ∀ i, ∀ e ∈ E, (∀ j, b j ≠ e) → y (a i) e = 0) (hB0 : ∀ j, ∀ e ∈ C, (∀ i, a i ≠ e) → x (b j) e = 0) :
    SignType.sign (Matrix.det (Matrix.of fun i j => csg χ (a i) (b j) * y (a i) (b j))) = SignType.sign (Matrix.det (Matrix.of fun j i => rs χ (a i) (b j) * x (b j) (a i))) := by
  classical
  have hCa : ∀ a ∈ C, a ∈ aPos cs := fun a ha => cluster_labels hC ha
  have hEa : ∀ a ∈ E, a ∈ aPos cs := fun a ha => cluster_labels hE ha
  -- sums over the clusters are sums over the indices
  have resE : ∀ (i : Fin d) (f : (I →₀ ℝ) → ℝ), ∑ e ∈ E, (f e * y (a i) e) • lpt χ e = ∑ j, (f (b j) * y (a i) (b j)) • lpt χ (b j) := by
    intro i f
    rw [← Finset.sum_image (s := Finset.univ) (g := b) (f := fun e => (f e * y (a i) e) • lpt χ e) fun j _ j' _ h => hb h]
    refine (Finset.sum_subset (fun e he => ?_) fun e he hn => ?_).symm
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 he; exact hbE j
    · rw [hA0 i e he fun j h => hn (Finset.mem_image.2 ⟨j, Finset.mem_univ _, h⟩), mul_zero, zero_smul]
  have resC : ∀ (j : Fin d) (f : (I →₀ ℝ) → ℝ), ∑ e ∈ C, (f e * x (b j) e) • lpt χ e = ∑ i, (f (a i) * x (b j) (a i)) • lpt χ (a i) := by
    intro j f
    rw [← Finset.sum_image (s := Finset.univ) (g := a) (f := fun e => (f e * x (b j) e) • lpt χ e) fun j _ j' _ h => ha h]
    refine (Finset.sum_subset (fun e he => ?_) fun e he hn => ?_).symm
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 he; exact haC j
    · rw [hB0 j e he fun i h => hn (Finset.mem_image.2 ⟨i, Finset.mem_univ _, h⟩), mul_zero, zero_smul]
  let V : Fin d → (I →₀ ℝ) := fun i => ∑ j, (csg χ (a i) (b j) * y (a i) (b j)) • lpt χ (b j)
  let V' : Fin d → (I →₀ ℝ) := fun j => ∑ i, (rs χ (a i) (b j) * x (b j) (a i)) • lpt χ (a i)
  have hh : ∀ i, σ ρ⁻¹ (lpt χ (a i)) = ∑ j, y (a i) (b j) • lpt χ (b j) := by
    intro i
    rw [← isH_uniq hirr hE (hy _ (hCa _ (haC i))) (h_of_partner hρ (haC i))]
    have := resE i fun _ => 1
    simpa only [one_mul] using this
  have hg : ∀ j, σ ρ (lpt χ (b j)) = ∑ i, x (b j) (a i) • lpt χ (a i) := by
    intro j
    rw [isG_uniq hirr hC (fun q hq => hρ q hq _ (hbE j)) (hx _ (hEa _ (hbE j)))]
    have := resC j fun _ => 1
    simpa only [one_mul] using this
  have hV : ∀ i, V i - T χ (V i) = (2 : ℝ) • lpt χ (a i) - σ ρ⁻¹ (lpt χ (a i)) - T χ (σ ρ⁻¹ (lpt χ (a i))) := by
    intro i
    have e1 : V i = pp χ E (y (a i)) (a i) - qq χ E (y (a i)) (a i) := by rw [pp_sub_qq, resE i (csg χ (a i))]
    have e2 : σ ρ⁻¹ (lpt χ (a i)) = pp χ E (y (a i)) (a i) + qq χ E (y (a i)) (a i) := by
      rw [pp_add_qq]; exact (isH_uniq hirr hE (hy _ (hCa _ (haC i))) (h_of_partner hρ (haC i))).symm
    have e3 := split_h hirr hE (hCa _ (haC i)) (hy _ (hCa _ (haC i)))
    rw [e1, e2, map_sub, map_add]
    conv_rhs => rw [e3]
    module
  have hV' : ∀ j, V' j - T χ (V' j) = σ ρ (lpt χ (b j)) + T χ (σ ρ (lpt χ (b j))) - (2 : ℝ) • T χ (lpt χ (b j)) := by
    intro j
    have hbj := hEa _ (hbE j)
    have e0 := hx _ hbj
    have e1 : σ ρ (lpt χ (b j)) = ∑ i ∈ C, x (b j) i • lpt χ i := isG_uniq hirr hC (fun q hq => hρ q hq _ (hbE j)) e0
    have e2 := split_g hirr hC hbj e0 rfl
    set P := ∑ c ∈ C.filter (fun c => col χ c ≤ col χ (b j) + 1), x (b j) c • lpt χ c with hP
    set Q := ∑ c ∈ C.filter (fun c => ¬ col χ c ≤ col χ (b j) + 1), x (b j) c • lpt χ c with hQ
    have e3 : ∑ i ∈ C, x (b j) i • lpt χ i = P + Q := (Finset.sum_filter_add_sum_filter_not C _ _).symm
    have e4 : ∑ c ∈ C.filter (fun c => col χ c ≤ col χ (b j) + 1), x (b j) c • (lpt χ c - T χ (lpt χ c)) = P - T χ P := by
      rw [hP, map_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ => by rw [map_smul, smul_sub]
    have e5 : V' j = P - Q := by
      change ∑ i, (rs χ (a i) (b j) * x (b j) (a i)) • lpt χ (a i) = _
      rw [← resC j fun e => rs χ e (b j), ← Finset.sum_filter_add_sum_filter_not C (fun c => col χ c ≤ col χ (b j) + 1), sub_eq_add_neg, hQ, ← Finset.sum_neg_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun c hc => by
          have := (Finset.mem_filter.1 hc).2
          rw [show rs χ c (b j) = 1 from ite_eq_right (by omega), one_mul]
      · exact Finset.sum_congr rfl fun c hc => by
          have := (Finset.mem_filter.1 hc).2
          rw [show rs χ c (b j) = -1 from ite_eq_left (by omega), neg_one_mul, neg_smul]
    rw [e3, e4] at e2
    have e6 : T χ (lpt χ (b j)) = Q + T χ P := by
      have : T χ (lpt χ (b j)) = (P + Q) - (P + Q - T χ (lpt χ (b j))) := by abel
      rw [this, e2]; abel
    rw [e1, e3, e5, e6, map_sub, map_add]
    module
  -- the two operators
  let De : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ) := LinearMap.id - T χ
  have hDe : ∀ v, De v = v - T χ v := fun v => rfl
  have hDi : Function.Injective De := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun v hv => delta_inj hv
  let De' := LinearEquiv.ofInjectiveEndo De hDi
  let F : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ) := De'.symm.toLinearMap ∘ₗ ((2 : ℝ) • σ ρ - LinearMap.id - T χ)
  let F' : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ) := De'.symm.toLinearMap ∘ₗ (LinearMap.id + T χ - (2 : ℝ) • (T χ ∘ₗ σ ρ⁻¹))
  have hDs : ∀ v, De (De'.symm v) = v := fun v => LinearEquiv.apply_symm_apply De' v
  have hF : ∀ v, F v - T χ (F v) = (2 : ℝ) • σ ρ v - v - T χ v := fun v => hDs _
  have hF' : ∀ v, F' v - T χ (F' v) = v + T χ v - (2 : ℝ) • T χ (σ ρ⁻¹ v) := fun v => hDs _
  have uniq : ∀ {u v : I →₀ ℝ}, u - T χ u = v - T χ v → u = v := fun {u v} h => hDi h
  have hρρ : ∀ v, σ ρ (σ ρ⁻¹ v) = v := fun v => F16.Glue.geometricRepresentation_apply_inv_apply cs _ _
  have hρρ' : ∀ v, σ ρ⁻¹ (σ ρ v) = v := fun v => F16.Glue.geometricRepresentation_inv_apply_apply cs _ _
  let q : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ) →ₗ[ℝ] ℝ := G ∘ₗ De
  have hq : ∀ u v, q u v = G (u - T χ u) v := fun u v => rfl
  have hadj : ∀ u v, q (F u) v = q u (F' v) := by
    intro u v
    have h1 : G (T χ u) (F' v) = G (T χ u) (v + T χ v - (2 : ℝ) • T χ (σ ρ⁻¹ v)) + G u (F' v) := by
      rw [← hF' v, map_sub (G (T χ u)), G_T]; ring
    have h2 : G u (σ ρ⁻¹ v) = G (σ ρ u) v := by
      rw [← F16.Glue.geometricForm_geometricRepresentation cs ρ, hρρ]
    rw [hq, hq, hF, show G (u - T χ u) (F' v) = G u (F' v) - G (T χ u) (F' v) by rw [map_sub, LinearMap.sub_apply], h1]
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, G_T, h2]
    ring
  let X : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun j i => x (b j) (a i)
  let Yy : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => y (a i) (b j)
  let M1 : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => csg χ (a i) (b j) * y (a i) (b j)
  let M2 : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun j i => rs χ (a i) (b j) * x (b j) (a i)
  have ind : ∀ {C : Finset (I →₀ ℝ)}, C ∈ clusters χ → ∀ a : Fin d → (I →₀ ℝ), Function.Injective a → (∀ i, a i ∈ C) → LinearIndependent ℝ fun i => lpt χ (a i) := by
    intro C hC a ha haC
    have h1 := ind_lpt (χ := χ) hirr hC (Finset.Subset.refl C) (1 : W)
    have h2 := h1.comp (fun i : Fin d => (⟨a i, haC i⟩ : C)) fun i j h => ha (congrArg Subtype.val h)
    simpa only [Function.comp_def, F16.Glue.geometricRepresentation_one_apply] using h2
  have hbi := ind hE b hb hbE
  have hai := ind hC a ha haC
  have matsum : ∀ (P Q : Matrix (Fin d) (Fin d) ℝ) (e : Fin d → (I →₀ ℝ)) (j : Fin d), ∑ k, (P * Q) j k • e k = ∑ i, P j i • ∑ k, Q i k • e k := by
    intro P Q e j
    simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  have hFb : ∀ j, F (lpt χ (b j)) = ∑ i, x (b j) (a i) • V i := by
    intro j
    apply uniq
    rw [hF, map_sum, ← Finset.sum_sub_distrib]
    have h1 : ∀ i, x (b j) (a i) • V i - T χ (x (b j) (a i) • V i) = (2 : ℝ) • (x (b j) (a i) • lpt χ (a i)) - x (b j) (a i) • σ ρ⁻¹ (lpt χ (a i)) - T χ (x (b j) (a i) • σ ρ⁻¹ (lpt χ (a i))) := by
      intro i
      rw [map_smul, ← smul_sub, hV, map_smul]; module
    simp only [h1]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, ← hg, ← map_sum]
    have h2 : ∑ i, x (b j) (a i) • σ ρ⁻¹ (lpt χ (a i)) = lpt χ (b j) := by
      rw [← hρρ' (lpt χ (b j)), hg, map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm
    rw [h2]
  have hFa : ∀ i, F' (lpt χ (a i)) = ∑ j, y (a i) (b j) • V' j := by
    intro i
    apply uniq
    rw [hF', map_sum, ← Finset.sum_sub_distrib]
    have h1 : ∀ j, y (a i) (b j) • V' j - T χ (y (a i) (b j) • V' j) = y (a i) (b j) • σ ρ (lpt χ (b j)) + T χ (y (a i) (b j) • σ ρ (lpt χ (b j))) - (2 : ℝ) • T χ (y (a i) (b j) • lpt χ (b j)) := by
      intro j
      rw [map_smul, ← smul_sub, hV', map_smul, map_smul]; module
    simp only [h1]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.smul_sum, ← map_sum, ← map_sum, ← hh]
    have h2 : ∑ j, y (a i) (b j) • σ ρ (lpt χ (b j)) = lpt χ (a i) := by
      rw [← hρρ (lpt χ (a i)), hh, map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm
    rw [h2]
  have key := adj_det q (fun v hv => delta_pos (χ := χ) hv) F F' hadj hbi hai (X * M1) (Yy * M2) (fun j => by rw [hFb, matsum]; rfl) (fun i => by rw [hFa, matsum]; rfl)
    (fun j => by
      have h1 : F (lpt χ (b j)) + lpt χ (b j) = V' j + σ ρ (lpt χ (b j)) := by
        apply uniq
        have := hF (lpt χ (b j))
        have h2 := hV' j
        rw [map_add, map_add]
        calc _ = (F (lpt χ (b j)) - T χ (F (lpt χ (b j)))) + (lpt χ (b j) - T χ (lpt χ (b j))) := by abel
          _ = (V' j - T χ (V' j)) + (σ ρ (lpt χ (b j)) - T χ (σ ρ (lpt χ (b j)))) := by rw [this, h2]; module
          _ = _ := by abel
      rw [h1, hg]
      exact Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
    (fun i => by
      have h1 : F' (lpt χ (a i)) + lpt χ (a i) = V i + σ ρ⁻¹ (lpt χ (a i)) := by
        apply uniq
        have := hF' (lpt χ (a i))
        have h2 := hV i
        rw [map_add, map_add]
        calc _ = (F' (lpt χ (a i)) - T χ (F' (lpt χ (a i)))) + (lpt χ (a i) - T χ (lpt χ (a i))) := by abel
          _ = (V i - T χ (V i)) + (σ ρ⁻¹ (lpt χ (a i)) - T χ (σ ρ⁻¹ (lpt χ (a i)))) := by rw [this, h2]; module
          _ = _ := by abel
      rw [h1, hh]
      exact Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
  have hXY : X * Yy = 1 := by
    ext j k
    have h1 : ∑ k, (X * Yy) j k • lpt χ (b k) = ∑ k, (1 : Matrix (Fin d) (Fin d) ℝ) j k • lpt χ (b k) := by
      rw [matsum]
      have h2 : ∀ i, ∑ k, Yy i k • lpt χ (b k) = σ ρ⁻¹ (lpt χ (a i)) := fun i => (hh i).symm
      simp only [h2, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [← hρρ' (lpt χ (b j)), hg, map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hbi (fun k => (X * Yy) j k - (1 : Matrix (Fin d) (Fin d) ℝ) j k) (by simp only [sub_smul, Finset.sum_sub_distrib]; rw [h1, sub_self]) k)
  have hdet : X.det * Yy.det = 1 := by rw [← Matrix.det_mul, hXY, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_mul] at key
  have h1 : M1.det = Yy.det * Yy.det * M2.det := by
    calc M1.det = (X.det * Yy.det) * M1.det := by rw [hdet, one_mul]
      _ = Yy.det * (X.det * M1.det) := by ring
      _ = _ := by rw [key]; ring
  change SignType.sign M1.det = SignType.sign M2.det
  have h2 : 0 < Yy.det * Yy.det := mul_self_pos.2 fun h => by rw [h, mul_zero] at hdet; exact zero_ne_one hdet
  rw [h1, sign_mul, sign_pos h2, one_mul]

end Lifted

end QGFan

end ModFanQ

section ModFanR

namespace QGFan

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
open private cfacet_subset_iff cfacet_mem_cpf card_cfacet topFace_iff cluster_at_wall exists_dominant_avoiding from Library.Steps.P6lfh34a Library.Steps.P6lxr
open private col_lt_order from Library.Steps.P6bnd
open private exists_unit_simple_pairings exists_generic_pair exists_flip_rank from Library.Steps.P6lxr
open private span_of_unit_last topFace_eq_cfacet from Library.Steps.P6s5cr
open private phi_onto from Library.Steps.P6thaw

attribute [local instance] F16.CPFVtx.linearOrder P6V.rootOrder

open HXP6LKGENAux QGChain QGLink QGFlats FUSS

variable {I W : Type} [Fintype I] [Group W] [Finite W] {M : CoxeterMatrix I} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

/-- Then each integral top
cycle of `Y` is an integral combination of the `Zs t`. -/
theorem gen_sel (hirr : IsIrreducible M) {R0 : Set (I →₀ ℝ)} (hR0 : R0 ⊆ roots cs) (Zs : Finset (CPFVtx I) → Finset (CPFVtx I) → ℤ)
    (hZs : ∀ t ∈ XF cs χ (flatOf M R0), t.card = Module.finrank ℝ (flatOf M R0) → ∀ E ∈ clusters χ, ∀ y : (I →₀ ℝ) → (I →₀ ℝ) → ℝ,
      (∀ a ∈ aPos cs, IsH χ E a (∑ d ∈ E, y a d • lpt χ d)) → ∀ (u : W) (B : Finset (I →₀ ℝ)), B ⊆ E → t = cfacet χ B u →
      (∀ s, Zs t s ≠ 0 → ∃ A : Finset (I →₀ ℝ), (∃ C ∈ clusters χ, A ⊆ C) ∧ A.card = B.card ∧ (∀ a ∈ A, ∀ d ∈ E, d ∉ B → y a d = 0) ∧
        s = A.image fun a => (⟨a, σ u (∑ d ∈ E, y a d • lpt χ d)⟩ : CPFVtx I)) ∧
      (∀ A : Finset (I →₀ ℝ), (∃ C ∈ clusters χ, A ⊆ C) → A.card = B.card → (∀ a ∈ A, ∀ d ∈ E, d ∉ B → y a d = 0) →
        Zs t (A.image fun a => (⟨a, σ u (∑ d ∈ E, y a d • lpt χ d)⟩ : CPFVtx I)) = 1 ∨ Zs t (A.image fun a => (⟨a, σ u (∑ d ∈ E, y a d • lpt χ d)⟩ : CPFVtx I)) = -1) ∧
      ∀ r, r.card + 1 = B.card → D (verts (cpf cs χ)) (Zs t) r = 0)
    (c : Finset (CPFVtx I) → ℤ) (hsup : ∀ s, c s ≠ 0 → s ∈ XF cs χ (flatOf M R0) ∧ s.card = Module.finrank ℝ (flatOf M R0))
    (hc : ∀ t, t.card + 1 = Module.finrank ℝ (flatOf M R0) → D (verts (cpf cs χ)) c t = 0) :
    ∃ (T : Finset (Finset (CPFVtx I))) (k : Finset (CPFVtx I) → ℤ) (Z : Finset (CPFVtx I) → Finset (CPFVtx I) → ℤ),
      (∀ q ∈ T, (∃ t, (t ∈ XF cs χ (flatOf M R0) ∧ t.card = Module.finrank ℝ (flatOf M R0)) ∧ Z q = Zs t) ∧ ∀ s, Z q s ≠ 0 → s ∈ XF cs χ (flatOf M R0) ∧ s.card = Module.finrank ℝ (flatOf M R0)) ∧
        ∀ s, c s = ∑ q ∈ T, k q * Z q s := by
  let _ : DecidableEq I := Classical.decEq I
  let : Fintype W := Fintype.ofFinite W
  set Y := flatOf M R0 with hY
  set d := Module.finrank ℝ Y with hd
  let XY := (cpf cs χ).filter fun s => ∀ v ∈ s, v.pt ∈ Y
  have hXY {s : Finset (CPFVtx I)} : s ∈ XY ↔ s ∈ cpf cs χ ∧ ∀ v ∈ s, v.pt ∈ Y := Finset.mem_filter
  have hXYc : ∀ s ∈ XY, ∀ t, t ⊆ s → t ∈ XY := fun s hs t ht => by
    obtain ⟨h1, h2⟩ := hXY.1 hs
    exact hXY.2 ⟨(CpfApi.cpf_isComplex cs χ).2 s h1 t ht, fun v hv => h2 v (ht hv)⟩
  have hla : ∀ {C}, C ∈ clusters χ → ∀ a ∈ C, a ∈ aPos cs := fun hC a ha => cluster_labels hC ha
  have hpin : ∀ (z : W) (v : I →₀ ℝ), σ z⁻¹ (σ z v) = v := fun z v => F16.Glue.geometricRepresentation_inv_apply_apply cs _ _
  have hpin' : ∀ (z : W) (v : I →₀ ℝ), σ z (σ z⁻¹ v) = v := fun z v => F16.Glue.geometricRepresentation_apply_inv_apply cs _ _
  have hGz : ∀ (z : W) (u v : I →₀ ℝ), G (σ z u) v = G u (σ z⁻¹ v) := fun z u v => by
    rw [← F16.Glue.geometricForm_geometricRepresentation cs z⁻¹, hpin]
  -- the signed row vectors
  choose! gg hgg _ using fun (C : Finset (I →₀ ℝ)) (hC : C ∈ clusters χ) (b : I →₀ ℝ) (hb : b ∈ aPos cs) => exists_isG hirr hC hb
  choose! X hX using fun (C : Finset (I →₀ ℝ)) (hC : C ∈ clusters χ) (b : I →₀ ℝ) => expand (cs := cs) (χ := χ) hirr hC (gg C b)
  let rw' : Finset (I →₀ ℝ) → (I →₀ ℝ) → (I →₀ ℝ) := fun C b => ∑ i ∈ C, (rs χ i b * X C b i) • lpt χ i
  -- a generic point near `- x.pt`
  let ι := ((W × (clusters χ) × ((aPos cs).powerset)) ⊕ (W × {r : I →₀ ℝ // r ∈ positiveRoots cs})) ⊕ W
  have hfin : (positiveRoots cs).Finite := by
    refine (Set.finite_range fun q : W × I => σ q.1 (simpleRoot q.2)).subset ?_
    rintro r ⟨⟨w, i, h⟩, _⟩
    exact ⟨(w, i), h⟩
  have : Finite {r : I →₀ ℝ // r ∈ positiveRoots cs} := hfin
  have : Finite ι := inferInstance
  let S : ι → Submodule ℝ (I →₀ ℝ) := fun j => match j with
    | Sum.inl (Sum.inl (z, C, B)) => Submodule.span ℝ ((fun b => σ z (rw' C.1 b)) '' (B.1 : Set (I →₀ ℝ)))
    | Sum.inl (Sum.inr (z, r)) => LinearMap.ker (G (σ z r.1))
    | Sum.inr z => LinearMap.ker (σ z - (LinearMap.id : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ)))
  obtain ⟨θ, hθY, hgen, hnear⟩ := generic_near χ Y Y.zero_mem S
  have g1 : ∀ r ∈ positiveRoots cs, ∀ z : W, G (σ z r) θ = 0 → ∀ v ∈ Y, G (σ z r) v = 0 := fun r hr z h v hv => hgen (Sum.inl (Sum.inr (z, ⟨r, hr⟩))) h hv
  have g2 : ∀ z : W, σ z θ = θ → ∀ v ∈ Y, σ z v = v := fun z h v hv => by
    have := hgen (Sum.inr z) (show (σ z - (LinearMap.id : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ))) θ = 0 by rw [LinearMap.sub_apply, h, LinearMap.id_apply, sub_self]) hv
    have h2 : (σ z - (LinearMap.id : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ))) v = 0 := this
    rwa [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at h2
  have g3 : ∀ z : W, ∀ C ∈ clusters χ, ∀ B : Finset (I →₀ ℝ), B ⊆ aPos cs → θ ∈ Submodule.span ℝ ((fun b => σ z (rw' C b)) '' (B : Set (I →₀ ℝ))) →
      Y ≤ Submodule.span ℝ ((fun b => σ z (rw' C b)) '' (B : Set (I →₀ ℝ))) := fun z C hC B hB h => hgen (Sum.inl (Sum.inl (z, ⟨C, hC⟩, ⟨B, Finset.mem_powerset.2 hB⟩))) h
  -- the height vector
  obtain ⟨θ1, hθ1⟩ := exists_unit_simple_pairings cs
  obtain ⟨η, hη0, hsep⟩ : ∃ η : I →₀ ℝ, (∀ i : I, 0 < G η (Finsupp.single i 1)) ∧ ∀ z z' : W, G (σ z⁻¹ θ) η = G (σ z'⁻¹ θ) η → σ z⁻¹ θ = σ z'⁻¹ θ := by
    let dd (q : {q : W × W // σ q.1⁻¹ θ ≠ σ q.2⁻¹ θ}) : I →₀ ℝ := σ q.1.1⁻¹ θ - σ q.1.2⁻¹ θ
    obtain ⟨η, h1, h2⟩ := exists_dominant_avoiding cs hθ1 dd fun q => sub_ne_zero.2 q.2
    refine ⟨η, h1, fun z z' h => ?_⟩
    by_contra hne
    apply h2 ⟨(z, z'), hne⟩
    change G (σ z⁻¹ θ - σ z'⁻¹ θ) η = 0
    rw [map_sub, LinearMap.sub_apply, h, sub_self]
  have hη : ∀ r ∈ positiveRoots cs, 0 < G r η := fun r hr =>
    (F73.RootApi.mem_positiveRoots_iff_form_pos cs (fun i => by rw [F16.Glue.geometricForm_comm]; exact hη0 i) hr.1).mp hr
  -- the order of the faces
  obtain ⟨nb, hnb⟩ := exists_nb χ
  have hfc : ∀ A : Finset (I →₀ ℝ), ∃ C, (∃ E ∈ clusters χ, A ⊆ E) → C ∈ clusters χ ∧ A ⊆ C ∧ ∀ E ∈ clusters χ, A ⊆ E → ky nb E ≤ ky nb C := by
    intro A
    by_cases h : ∃ E ∈ clusters χ, A ⊆ E
    · obtain ⟨E, hE, hAE⟩ := h
      obtain ⟨C, hC, hmax⟩ := Finset.exists_max_image ((clusters χ).filter fun C => A ⊆ C) (ky nb) ⟨E, Finset.mem_filter.2 ⟨hE, hAE⟩⟩
      obtain ⟨c1, c2⟩ := Finset.mem_filter.1 hC
      exact ⟨C, fun _ => ⟨c1, c2, fun E hE hAE => hmax E (Finset.mem_filter.2 ⟨hE, hAE⟩)⟩⟩
    · exact ⟨∅, fun h' => (h h').elim⟩
  choose fc hfc using hfc
  have hzz : ∀ s : Finset (CPFVtx I), ∃ z : W, s ∈ cpf cs χ → (∃ C ∈ clusters χ, s.image CPFVtx.root ⊆ C) ∧ cfacet χ (s.image CPFVtx.root) z = s := by
    intro s
    by_cases hs : s ∈ cpf cs χ
    · obtain ⟨z, h⟩ := face_rep hs
      exact ⟨z, fun _ => h⟩
    · exact ⟨1, fun h => (hs h).elim⟩
  choose zz hzz using hzz
  let ht : Finset (CPFVtx I) → ℝ := fun s => G (σ (zz s)⁻¹ θ) η
  let key : Finset (CPFVtx I) → ℝ ×ₗ (Colex (Finset ℕᵒᵈ))ᵒᵈ := fun s => toLex (-ht s, OrderDual.toDual (ky nb (fc (s.image CPFVtx.root))))
  let Idx := XY.filter fun s => s.card = d
  have hIdx {s : Finset (CPFVtx I)} : s ∈ Idx ↔ s ∈ XY ∧ s.card = d := Finset.mem_filter
  -- the data of a face of full size
  have rep : ∀ s ∈ XY, s.card = d → (∃ C ∈ clusters χ, s.image CPFVtx.root ⊆ C) ∧ cfacet χ (s.image CPFVtx.root) (zz s) = s ∧ (s.image CPFVtx.root).card = d ∧
      ∀ a ∈ s.image CPFVtx.root, σ (zz s) (lpt χ a) ∈ Y := by
    intro s hs hsc
    obtain ⟨h1, h2⟩ := hXY.1 hs
    obtain ⟨h3, h4⟩ := hzz s h1
    refine ⟨h3, h4, ?_, fun a ha => ?_⟩
    · have := card_cfacet (χ := χ) (s.image CPFVtx.root) (zz s)
      rw [h4] at this
      omega
    · have : vtx χ (zz s) a ∈ s := by
        have := Finset.mem_image_of_mem (vtx χ (zz s)) ha
        rwa [show (s.image CPFVtx.root).image (vtx χ (zz s)) = s from h4] at this
      exact h2 _ this
  -- the same vector and the same first cluster give the same face
  have same : ∀ s ∈ XY, s.card = d → ∀ s' ∈ XY, s'.card = d → σ (zz s)⁻¹ θ = σ (zz s')⁻¹ θ → (∀ v ∈ Y, σ (zz s)⁻¹ v = σ (zz s')⁻¹ v) := by
    intro s hs hsc s' hs' hsc' he
    -- `zz s * (zz s')⁻¹` fixes `θ`, so it fixes the flat
    have hfix : σ (zz s * (zz s')⁻¹) θ = θ := by rw [F16.Glue.geometricRepresentation_mul_apply, ← he, hpin']
    have hfixY := g2 _ hfix
    intro v hv
    have := congrArg (σ (zz s)⁻¹) (hfixY v hv)
    rw [F16.Glue.geometricRepresentation_mul_apply, hpin] at this
    exact this.symm
  have pivot : ∀ c : Finset (CPFVtx I) → ℤ, (∀ s, c s ≠ 0 → s ∈ XY ∧ s.card = d) → (∀ t ∈ XY, t.card + 1 = d → D (verts (cpf cs χ)) c t = 0) →
      ∀ s ∈ Idx, c s ≠ 0 → (∀ s' ∈ Idx, s' ≠ s → c s' ≠ 0 → key s' < key s) →
      ∃ Z : Finset (CPFVtx I) → ℤ, (∀ t, Z t ≠ 0 → t ∈ XY ∧ t.card = d) ∧ (∀ t, t.card + 1 = d → D (verts (cpf cs χ)) Z t = 0) ∧ (∃ t, (t ∈ XF cs χ Y ∧ t.card = d) ∧ Z = Zs t) ∧
        (Z s = 1 ∨ Z s = -1) ∧ ∀ t ∈ Idx, t ≠ s → Z t ≠ 0 → key t < key s := by
    intro c csup ccy s hsI hcs hlast
    obtain ⟨hsXY, hsd⟩ := hIdx.1 hsI
    obtain ⟨hAE, hcf, hAd, hAY⟩ := rep s hsXY hsd
    set A := s.image CPFVtx.root with hA
    set z := zz s with hz
    obtain ⟨hC0, hAC0, hmax0⟩ := hfc A hAE
    set C0 := fc A with hC0def
    set θ0 := σ z⁻¹ θ with hθ0
    obtain ⟨e', he'⟩ := span_face hirr hC0 hAC0 hAY hAd θ hθY
    let e : (I →₀ ℝ) → ℝ := fun a => if a ∈ A then e' a else 0
    have heA : ∀ a, a ∉ A → e a = 0 := fun a ha => ite_eq_right ha
    have hθe : θ0 = ∑ a ∈ C0, e a • lpt χ a := by
      rw [← Finset.sum_subset hAC0 fun a _ ha => by rw [heA a ha, zero_smul], hθ0, he', map_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [map_smul, hpin, show e a = e' a from ite_eq_left ha]
    have hfree := free_of_first hirr hnb hC0 hAC0 hmax0
    have pk : ∀ r : I →₀ ℝ, ∀ k ∈ C0, (∀ d ∈ C0, d ≠ k → G r (lpt χ d) = 0) → G r θ0 = e k * G r (lpt χ k) := by
      intro r k hk h
      rw [hθe, map_sum, Finset.sum_eq_single_of_mem k hk]
      · rw [map_smul, smul_eq_mul]
      · intro d hd hne
        rw [map_smul, h d hd hne, smul_zero]
    -- the coordinates at the free labels of the face are negative
    have good : ∀ k ∈ A, Free χ C0 k → e k < 0 := by
      rintro k hkA ⟨r, hr, hrk, hro⟩
      have hval := pk r k (hAC0 hkA) hro
      have hval' : G (σ z r) θ = e k * G r (lpt χ k) := by rw [hGz, ← hval]
      · by_contra! hek0
        have hek : 0 < e k := by
          refine lt_of_le_of_ne hek0 fun h0 => ?_
          have h1 := g1 r hr z (by rw [hval', ← h0, zero_mul]) _ (hAY k hkA)
          rw [hGz, hpin] at h1
          exact hrk.ne' h1
        let f := A.erase k
        have hfA : f ⊆ A := Finset.erase_subset _ _
        have hfC0 : f ⊆ C0 := hfA.trans hAC0
        have hfree' : ∀ q ∈ C0, q ∉ f → Free χ C0 q := by
          intro q hq hqf
          by_cases hqk : q = k
          · rw [hqk]; exact ⟨r, hr, hrk, hro⟩
          · exact hfree q hq fun h => hqf (Finset.mem_erase.2 ⟨hqk, h⟩)
        let t0 := cfacet χ f z
        have ht0s : t0 ⊆ s := by rw [← hcf]; exact Finset.image_subset_image hfA
        have ht0 : t0 ∈ XY := hXYc s hsXY _ ht0s
        have hfc' : f.card + 1 = d := by rw [Finset.card_erase_add_one hkA, hAd]
        have ht0c : t0.card + 1 = d := by rw [show t0.card = f.card from card_cfacet f z]; exact hfc'
        let vk := vtx χ z k
        have hvk : vk ∉ t0 := fun h => (Finset.mem_erase.1 (mem_cfacet.1 h).1).1 rfl
        have hins : insert vk t0 = s := by
          rw [← hcf]
          change insert (vtx χ z k) (f.image (vtx χ z)) = A.image (vtx χ z)
          rw [← Finset.image_insert, Finset.insert_erase hkA]
        have hsv := sub_verts (hXY.1 hsXY).1
        have hvkU : vk ∈ verts (cpf cs χ) \ t0 := Finset.mem_sdiff.2 ⟨hsv (by rw [← hins]; exact Finset.mem_insert_self _ _), hvk⟩
        obtain ⟨v, hv, hvne, hcv⟩ : ∃ v ∈ verts (cpf cs χ) \ t0, v ≠ vk ∧ c (insert v t0) ≠ 0 := by
          by_contra! hall
          have h1 : D (verts (cpf cs χ)) c t0 = F1.sign (insert vk t0) vk * c (insert vk t0) :=
            Finset.sum_eq_single vk (fun v hv hne => by rw [hall v hv hne, mul_zero]) (fun h => (h hvkU).elim)
          rw [ccy t0 ht0 ht0c, hins] at h1
          rcases mul_eq_zero.1 h1.symm with h | h
          · unfold F1.sign at h
            exact pow_ne_zero _ (by norm_num) h
          · exact hcs h
        have hvt := (Finset.mem_sdiff.1 hv).2
        set s' := insert v t0 with hs'
        have hs'I : s' ∈ Idx := hIdx.2 (csup s' hcv)
        obtain ⟨hs'XY, hs'd⟩ := hIdx.1 hs'I
        have hs'ne : s' ≠ s := by
          intro h
          rw [← hins] at h
          have : v ∈ insert vk t0 := h ▸ Finset.mem_insert_self _ _
          exact (Finset.mem_insert.1 this).elim hvne hvt
        have hkey := hlast s' hs'I hs'ne hcv
        obtain ⟨hA'E, hcf', hA'd, hA'Y⟩ := rep s' hs'XY hs'd
        obtain ⟨hC1, hA'C1, _⟩ := hfc _ hA'E
        have hfA' : ∀ b ∈ f, b ∈ s'.image CPFVtx.root ∧ σ (zz s') (lpt χ b) = σ z (lpt χ b) := by
          intro b hb
          have h1 : vtx χ z b ∈ s' := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb)
          rw [← hcf'] at h1
          obtain ⟨h2, h3⟩ := mem_cfacet.1 h1
          exact ⟨h2, h3.symm⟩
        let w := (zz s')⁻¹ * z
        have hwf : ∀ b ∈ f, σ w (lpt χ b) = lpt χ b := by
          intro b hb
          rw [F16.Glue.geometricRepresentation_mul_apply, ← (hfA' b hb).2, hpin]
        have hθ' : σ (zz s')⁻¹ θ = σ w θ0 := by
          rw [hθ0, F16.Glue.geometricRepresentation_mul_apply, hpin']
        -- residual descent
        have hdrop : 0 ≤ G θ0 η - G (σ w θ0) η := by
          choose! ρ hρ1 hρ2 hρ3 using hfree'
          let Q : F18.CoxFactor := ⟨I, M, W, cs, χ, hirr⟩
          let TT := f.image fun a => ((a, 1) : (I →₀ ℝ) × ℕ)
          let NN := (C0.filter fun q => q ∉ f).image fun a => ((a, 1) : (I →₀ ℝ) × ℕ)
          have mT {a : (I →₀ ℝ) × ℕ} : a ∈ TT ↔ a.1 ∈ f ∧ a.2 = 1 := by
            constructor
            · intro h; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h; exact ⟨hb, rfl⟩
            · rintro ⟨h1, h2⟩; exact Finset.mem_image.2 ⟨a.1, h1, Prod.ext rfl h2.symm⟩
          have mN {a : (I →₀ ℝ) × ℕ} : a ∈ NN ↔ (a.1 ∈ C0 ∧ a.1 ∉ f) ∧ a.2 = 1 := by
            constructor
            · intro h; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h; exact ⟨Finset.mem_filter.1 hb, rfl⟩
            · rintro ⟨h1, h2⟩; exact Finset.mem_image.2 ⟨a.1, Finset.mem_filter.2 h1, Prod.ext rfl h2.symm⟩
          have hRes : QGFlats.Residual Q (fun a => lpt χ a.1) (fun _ => 1) TT NN (fun a => ρ a.1) := by
            refine ⟨fun a ha => hρ1 a.1 (mN.1 ha).1.1 (mN.1 ha).1.2, fun a ha b hb hne => ?_, fun a ha => ?_, fun a ha h => (mN.1 ha).1.2 (mT.1 h).1, fun q hq hqT => ?_⟩
            · refine hρ3 a.1 (mN.1 ha).1.1 (mN.1 ha).1.2 b.1 ?_ fun h => hne ?_
              · rcases hb with hb | hb
                · exact hfC0 (mT.1 hb).1
                · exact (mN.1 hb).1.1
              · refine Prod.ext h ?_
                rw [(mN.1 ha).2]
                rcases hb with hb | hb
                · exact (mT.1 hb).2
                · exact (mN.1 hb).2
            · rw [one_mul]
              exact hρ2 a.1 (mN.1 ha).1.1 (mN.1 ha).1.2
            · have hqf : ∀ b ∈ C0, b ∈ f → G q (lpt χ b) = 0 := fun b _ hb => hqT (b, 1) (mT.2 ⟨hb, rfl⟩)
              have hqp := residual_pos hirr hC0 (f := f) (fun q hq hqf => ⟨ρ q, hρ1 q hq hqf, hρ2 q hq hqf, hρ3 q hq hqf⟩) hq hqf
              refine ⟨fun a => G q (lpt χ a.1) / G (ρ a.1) (lpt χ a.1), fun a ha => div_nonneg (hqp a.1 (mN.1 ha).1.1) (hρ2 a.1 (mN.1 ha).1.1 (mN.1 ha).1.2).le, ?_⟩
              rw [Finset.sum_image fun a _ b _ h => congrArg Prod.fst h]
              refine sub_eq_zero.1 (isG_zero hirr hC0 fun b hb => ?_)
              rw [G_symm, map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply]
              by_cases hbf : b ∈ f
              · rw [hqf b hb hbf, Finset.sum_eq_zero, sub_zero]
                intro a ha
                obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
                rw [map_smul, LinearMap.smul_apply, hρ3 a a1 a2 b hb (fun h => a2 (h ▸ hbf)), smul_zero]
              · rw [Finset.sum_eq_single_of_mem b (Finset.mem_filter.2 ⟨hb, hbf⟩)]
                · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ (hρ2 b hb hbf).ne', sub_self]
                · intro a ha hne
                  obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
                  rw [map_smul, LinearMap.smul_apply, hρ3 a a1 a2 b hb hne.symm, smul_zero]
          obtain ⟨cc, hcc, hce⟩ := hRes.descend (v := θ0) (fun q hq hqT => by
            have hqf : ∀ b ∈ C0, b ∈ f → G q (lpt χ b) = 0 := fun b _ hb => hqT (b, 1) (mT.2 ⟨hb, rfl⟩)
            have hqp := residual_pos hirr hC0 (f := f) (fun q hq hqf => ⟨ρ q, hρ1 q hq hqf, hρ2 q hq hqf, hρ3 q hq hqf⟩) hq hqf
            change 0 ≤ G q θ0
            rw [hθe, map_sum]
            refine Finset.sum_nonneg fun b hb => ?_
            rw [map_smul, smul_eq_mul]
            by_cases hbA : b ∈ A
            · by_cases hbk : b = k
              · rw [hbk]; exact mul_nonneg hek.le (hqp k (hAC0 hkA))
              · rw [hqf b hb (Finset.mem_erase.2 ⟨hbk, hbA⟩), mul_zero]
            · rw [heA b hbA, zero_mul]) w (fun a ha => hwf a.1 (mT.1 ha).1)
          have h1 : G θ0 η - G (σ w θ0) η = G (θ0 - σ w θ0) η := by rw [map_sub, LinearMap.sub_apply]
          rw [h1]
          have h2 : θ0 - σ w θ0 = ∑ a ∈ NN, cc a • ρ a.1 := hce
          rw [h2, map_sum, LinearMap.sum_apply]
          refine Finset.sum_nonneg fun a ha => ?_
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
          exact mul_nonneg (hcc a ha) (hη _ (hρ1 a.1 (mN.1 ha).1.1 (mN.1 ha).1.2)).le
        have hkyle : ky nb (fc (s'.image CPFVtx.root)) ≤ ky nb C0 := by
          by_cases h : fc (s'.image CPFVtx.root) = C0
          · rw [h]
          · exact (first_of_free hirr hnb hC0 hfC0 hfree' _ hC1 (fun b hb => hA'C1 (hfA' b hb).1) h).le
        rcases Prod.Lex.toLex_lt_toLex.1 hkey with h | ⟨_, h⟩
        · have h1 : -ht s' < -ht s := h
          have h2 : ht s' = G (σ w θ0) η := by simp only [ht]; rw [hθ']
          have h3 : ht s = G θ0 η := rfl
          linarith
        · exact absurd hkyle (not_le.2 (OrderDual.toDual_lt_toDual.1 h))
    -- the column cluster
    obtain ⟨E, hE, tt, htt, hrow⟩ := row_cover hirr hC0 fun i => -e i
    have hXG : ∀ b ∈ E, IsG χ C0 b (∑ i ∈ C0, X C0 b i • lpt χ i) := fun b hb => by rw [← hX C0 hC0 b]; exact hgg C0 hC0 b (hla hE b hb)
    have hrowX := hrow (X C0) hXG
    obtain ⟨ρ₀, hρ₀⟩ := HXP6S3Aux.partner_exists hirr hC0 hE
    have hρl : ∀ b ∈ E, σ ρ₀ (lpt χ b) = ∑ i ∈ C0, X C0 b i • lpt χ i := fun b hb => isG_uniq hirr hC0 (fun q hq => hρ₀ q hq b hb) (hXG b hb)
    let B := E.filter fun b => tt b ≠ 0
    have hBE : B ⊆ E := Finset.filter_subset _ _
    have hBz : ∀ b ∈ B, ∀ i ∈ C0, i ∉ A → X C0 b i = 0 := by
      intro b hb i hi hiA
      obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
      have h1 := hrowX i hi
      rw [heA i hiA, neg_zero] at h1
      have h2 : tt b * (rs χ i b * X C0 b i) = 0 := by
        rcases row_signed hirr hC0 hE hi hXG with h | h
        · exact (Finset.sum_eq_zero_iff_of_nonneg fun q hq => mul_nonneg (htt q hq) (h q hq)).1 h1 b b1
        · exact (Finset.sum_eq_zero_iff_of_nonpos fun q hq => mul_nonpos_of_nonneg_of_nonpos (htt q hq) (h q hq)).1 h1 b b1
      have h3 : rs χ i b ≠ 0 := by unfold rs; split <;> norm_num
      exact (mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left b2)).resolve_left h3
    let u := z * ρ₀
    have hBY : ∀ b ∈ B, σ u (lpt χ b) ∈ Y := by
      intro b hb
      rw [F16.Glue.geometricRepresentation_mul_apply, hρl b (hBE hb), map_sum]
      refine Y.sum_mem fun i hi => ?_
      rw [map_smul]
      by_cases hiA : i ∈ A
      · exact Y.smul_mem _ (hAY i hiA)
      · rw [hBz b hb i hi hiA, zero_smul]; exact Y.zero_mem
    have hθB : θ0 = -∑ b ∈ B, tt b • rw' C0 b := by
      have h1 : ∑ b ∈ B, tt b • rw' C0 b = ∑ b ∈ E, tt b • rw' C0 b := Finset.sum_subset hBE fun b hb hn => by
        have : tt b = 0 := by by_contra h; exact hn (Finset.mem_filter.2 ⟨hb, h⟩)
        rw [this, zero_smul]
      rw [h1, hθe]
      simp only [rw', Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_smul, hrowX i hi, neg_smul, neg_neg]
    have hBd : B.card = d := by
      apply le_antisymm
      · have hind : LinearIndependent ℝ fun b : B => (⟨σ u (lpt χ b.1), hBY b.1 b.2⟩ : Y) := LinearIndependent.of_comp Y.subtype (ind_lpt hirr hE hBE u)
        have := hind.fintype_card_le_finrank
        rwa [Fintype.card_coe] at this
      · have hmem : θ ∈ Submodule.span ℝ ((fun b => σ z (rw' C0 b)) '' (B : Set (I →₀ ℝ))) := by
          have h1 : θ = -∑ b ∈ B, tt b • σ z (rw' C0 b) := by
            have := congrArg (σ z) hθB
            rw [hθ0, hpin', map_neg, map_sum] at this
            rw [this]
            simp only [map_smul]
          rw [h1]
          exact Submodule.neg_mem _ (Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, hb, rfl⟩))
        have h2 := g3 z C0 hC0 B (fun b hb => hla hE b (hBE hb)) hmem
        rw [← Finset.coe_image] at h2
        exact (Submodule.finrank_mono h2).trans ((finrank_span_finset_le_card _).trans Finset.card_image_le)
    obtain ⟨y, hy⟩ := exists_col (cs := cs) hirr hE
    have htB : cfacet χ B u ∈ XF cs χ Y ∧ (cfacet χ B u).card = d := ⟨mem_XF.2 ⟨cfacet_mem_cpf ((CpfApi.gammaC_isComplex cs χ).2 _ (cluster_iff_full_face.mp hE).1 _ hBE) _, fun v hv => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hv
      exact hBY b hb⟩, by rw [card_cfacet, hBd]⟩
    let Z := Zs (cfacet χ B u)
    obtain ⟨Z1, Z2, Z3⟩ := hZs _ htB.1 htB.2 E hE y hy u B hBE rfl
    let pl : (I →₀ ℝ) → CPFVtx I := fun a => ⟨a, σ u (∑ d ∈ E, y a d • lpt χ d)⟩
    have hplv : ∀ C' ∈ clusters χ, ∀ ρ' : W, Partner χ C' E ρ' → ∀ a ∈ C', pl a = vtx χ (u * ρ'⁻¹) a := by
      intro C' hC' ρ' hρ' a ha
      have h1 := isH_uniq hirr hE (hy a (hla hC' a ha)) (h_of_partner hρ' ha)
      change CPFVtx.mk a (σ u (∑ d ∈ E, y a d • lpt χ d)) = CPFVtx.mk a (σ (u * ρ'⁻¹) (lpt χ a))
      rw [h1]
      exact congrArg (CPFVtx.mk a) (F16.Glue.geometricRepresentation_mul_apply cs u ρ'⁻¹ _).symm
    -- coordinates in the span of `B` and points in the flat
    have hcoY : ∀ a, (∀ q ∈ E, q ∉ B → y a q = 0) → (pl a).pt ∈ Y := by
      intro a h
      change σ u (∑ d ∈ E, y a d • lpt χ d) ∈ Y
      rw [map_sum]
      refine Y.sum_mem fun q hq => ?_
      rw [map_smul]
      by_cases hqB : q ∈ B
      · exact Y.smul_mem _ (hBY q hqB)
      · rw [h q hq hqB, zero_smul]; exact Y.zero_mem
    have hYco : ∀ a, (pl a).pt ∈ Y → ∀ q ∈ E, q ∉ B → y a q = 0 := by
      intro a h q hq hqB
      obtain ⟨cc, hcc⟩ := span_face hirr hE hBE hBY hBd _ h
      have h1 : ∑ d ∈ E, y a d • lpt χ d = ∑ d ∈ E, (if d ∈ B then cc d else 0) • lpt χ d := by
        have := congrArg (σ u⁻¹) hcc
        change σ u⁻¹ (σ u (∑ d ∈ E, y a d • lpt χ d)) = _ at this
        rw [hpin, map_sum] at this
        rw [this, ← Finset.sum_subset hBE fun d _ hd => by rw [ite_eq_right hd, zero_smul]]
        exact Finset.sum_congr rfl fun d hd => by rw [map_smul, hpin, ite_eq_left hd]
      have := expand_uniq hirr hE h1 q hq
      rwa [ite_eq_right hqB] at this
    have hplA : ∀ a ∈ A, pl a = vtx χ z a := by
      intro a ha
      rw [hplv C0 hC0 ρ₀ hρ₀ a (hAC0 ha)]
      simp only [u, mul_inv_cancel_right]
    have hAs : A.image pl = s := by rw [← hcf]; exact Finset.image_congr fun a ha => hplA a ha
    have hZX : ∀ t, Z t ≠ 0 → ∃ A' : Finset (I →₀ ℝ), (∃ C ∈ clusters χ, A' ⊆ C) ∧ A'.card = d ∧ (∀ a ∈ A', (pl a).pt ∈ Y) ∧ t = A'.image pl ∧ t ∈ XY ∧ t.card = d := by
      intro t htne
      obtain ⟨A', ⟨C', hC', hAC'⟩, a2, a3, a4⟩ := Z1 t htne
      have h1 : ∀ a ∈ A', (pl a).pt ∈ Y := fun a ha => hcoY a (a3 a ha)
      obtain ⟨ρ', hρ'⟩ := HXP6S3Aux.partner_exists hirr hC' hE
      have h2 : t = cfacet χ A' (u * ρ'⁻¹) := by rw [a4]; exact Finset.image_congr fun a ha => hplv C' hC' ρ' hρ' a (hAC' ha)
      refine ⟨A', ⟨C', hC', hAC'⟩, by rw [a2, hBd], h1, a4, hXY.2 ⟨?_, fun v hv => ?_⟩, ?_⟩
      · rw [h2]
        exact cfacet_mem_cpf ((CpfApi.gammaC_isComplex cs χ).2 _ (cluster_iff_full_face.mp hC').1 _ hAC') _
      · rw [a4] at hv
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
        exact h1 a ha
      · rw [h2, card_cfacet, a2, hBd]
    refine ⟨Z, fun t ht => ?_, fun t ht => Z3 t (by rw [hBd]; exact ht), ⟨_, htB, rfl⟩, ?_, fun t htI htne hZt => ?_⟩
    · obtain ⟨_, _, _, _, _, h5, h6⟩ := hZX t ht
      exact ⟨h5, h6⟩
    · have h1 := Z2 A ⟨C0, hC0, hAC0⟩ (by rw [hAd, hBd]) fun a ha => hYco a (by rw [hplA a ha]; exact hAY a ha)
      change Z (A.image pl) = 1 ∨ Z (A.image pl) = -1 at h1
      rwa [hAs] at h1
    -- the comparison with another face of the support
    obtain ⟨htXY, htd⟩ := hIdx.1 htI
    obtain ⟨A'', _, _, a3, a4, _, _⟩ := hZX t hZt
    have hA'' : t.image CPFVtx.root = A'' := by
      rw [a4, Finset.image_image]
      exact (Finset.image_congr fun a _ => rfl).trans Finset.image_id
    obtain ⟨hA'E, hcf', hA'd, hA'Y⟩ := rep t htXY htd
    rw [hA''] at hA'E hcf' hA'd hA'Y
    obtain ⟨hC1, hA'C1, hmax1⟩ := hfc A'' hA'E
    set C1 := fc A'' with hC1def
    obtain ⟨ρ', hρ'⟩ := HXP6S3Aux.partner_exists hirr hC1 hE
    set z' := zz t with hz'
    have hsheet : ∀ a ∈ A'', σ z' (lpt χ a) = σ (u * ρ'⁻¹) (lpt χ a) := by
      intro a ha
      have h1 : pl a ∈ cfacet χ A'' z' := by rw [hcf', a4]; exact Finset.mem_image_of_mem _ ha
      have h2 := (mem_cfacet.1 h1).2
      rw [hplv C1 hC1 ρ' hρ' a (hA'C1 ha)] at h2
      exact h2.symm
    have hzv : ∀ v ∈ Y, σ z'⁻¹ v = σ ρ' (σ u⁻¹ v) := by
      intro v hv
      rw [sheet_agree hirr hC1 hA'C1 hA'Y hA'd hsheet v hv, mul_inv_rev, inv_inv, F16.Glue.geometricRepresentation_mul_apply]
    obtain ⟨w0, hw0⟩ := isJ_exists (cs := cs) (χ := χ) hirr ρ₀ (∑ b ∈ E, tt b • lpt χ b)
    have hρw : σ ρ₀ w0 = -θ0 := by
      choose jj hjj using fun b : I →₀ ℝ => isJ_exists (cs := cs) (χ := χ) hirr ρ₀ (lpt χ b)
      have h1 := isJ_sum E tt (fun b => lpt χ b) jj fun b _ => hjj b
      rw [isJ_uniq hw0 h1, map_sum]
      have h2 : ∑ b ∈ E, σ ρ₀ (tt b • jj b) = ∑ b ∈ E, tt b • rw' C0 b := Finset.sum_congr rfl fun b hb => by
        rw [map_smul, rho_J hirr hC0 hE hρ₀ hb (hjj b) (hρl b hb)]
      have h3 : ∑ b ∈ B, tt b • rw' C0 b = ∑ b ∈ E, tt b • rw' C0 b := Finset.sum_subset hBE fun b hb hn => by
        have : tt b = 0 := by by_contra h; exact hn (Finset.mem_filter.2 ⟨hb, h⟩)
        rw [this, zero_smul]
      rw [h2, ← h3, hθB, neg_neg]
    have huθ : σ u⁻¹ θ = -w0 := by
      have h1 : σ u⁻¹ θ = σ ρ₀⁻¹ θ0 := by rw [mul_inv_rev, F16.Glue.geometricRepresentation_mul_apply]
      rw [h1, ← neg_neg θ0, ← hρw, map_neg, hpin]
    have hts : ht s = G θ0 η := rfl
    have htt' : ht t = -G (σ ρ' w0) η := by
      change G (σ z'⁻¹ θ) η = _
      rw [hzv θ hθY, huθ, map_neg, map_neg, LinearMap.neg_apply]
    have hdom := dominance hirr hE hC0 hC1 hη hρ₀ hρ' htt hw0
    rw [hρw, map_neg, LinearMap.neg_apply] at hdom
    have hkt : key t = toLex (-ht t, OrderDual.toDual (ky nb C1)) := by simp only [key]; rw [hA'']
    have hks : key s = toLex (-ht s, OrderDual.toDual (ky nb C0)) := rfl
    rw [hkt, hks, Prod.Lex.toLex_lt_toLex]
    rcases lt_or_eq_of_le (show ht s ≤ ht t by rw [hts, htt']; linarith) with hlt | heq
    · exact Or.inl (neg_lt_neg hlt)
    right
    refine ⟨by rw [heq], OrderDual.toDual_lt_toDual.2 ?_⟩
    -- equal heights: the two sheets agree on the flat
    have hvec : σ z⁻¹ θ = σ z'⁻¹ θ := hsep z z' heq
    have hsame := same s hsXY hsd t htXY htd hvec
    by_contra! hkle
    have hsp1 : ∀ a ∈ A'', ∃ cc : (I →₀ ℝ) → ℝ, lpt χ a = ∑ q ∈ A, cc q • lpt χ q := by
      intro a ha
      obtain ⟨cc, hcc⟩ := span_face hirr hC0 hAC0 hAY hAd _ (hA'Y a ha)
      refine ⟨cc, ?_⟩
      have h1 := hsame _ (hA'Y a ha)
      rw [hpin, hcc, map_sum] at h1
      rw [← h1]
      exact Finset.sum_congr rfl fun q _ => by rw [map_smul, hpin]
    rcases eq_or_lt_of_le hkle with hkeq | hklt
    · -- the same first cluster
      have hCC : C1 = C0 := ky_inj hnb (cluster_labels hC1) (cluster_labels hC0) hkeq
      have hsub : A'' ⊆ A := by
        intro a ha
        obtain ⟨cc, hcc⟩ := hsp1 a ha
        by_contra hn
        have haC0 : a ∈ C0 := hCC ▸ hA'C1 ha
        have h1 : ∑ q ∈ C0, (if q = a then (1 : ℝ) else 0) • lpt χ q = ∑ q ∈ C0, (if q ∈ A then cc q else 0) • lpt χ q := by
          rw [Finset.sum_eq_single_of_mem a haC0 fun q _ hne => by rw [ite_eq_right hne, zero_smul], ite_eq_left rfl, one_smul, hcc,
            ← Finset.sum_subset hAC0 fun q _ hq => by rw [ite_eq_right hq, zero_smul]]
          exact Finset.sum_congr rfl fun q hq => by rw [ite_eq_left hq]
        have h2 := expand_uniq hirr hC0 h1 a haC0
        rw [ite_eq_left rfl, ite_eq_right hn] at h2
        exact one_ne_zero h2
      have hAA : A'' = A := Finset.eq_of_subset_of_card_le hsub (by rw [hAd, hA'd])
      apply htne
      rw [← hcf', ← hcf, hAA]
      refine Finset.image_congr fun a ha => ?_
      have ha' : a ∈ A := ha
      have h1 := hsame _ (hAY a ha')
      rw [hpin] at h1
      have h2 := congrArg (σ z') h1
      rw [hpin'] at h2
      exact congrArg (CPFVtx.mk a) h2
    · -- a later first cluster is impossible
      obtain ⟨k, k1, k2, k3⟩ := ky_diff hnb (cluster_labels hC0) (cluster_labels hC1) hklt
      have hka := hla hC0 k k1
      have hgk := hgg C1 hC1 k hka
      obtain ⟨h1, h2, h3, h4, h5⟩ := first_root hirr hnb hC0 hC1 k1 k2 k3 hgk
      set r := lpt χ k - gg C1 k with hr
      by_cases hkA : k ∈ A
      · -- the label `k` is free, so the coordinate is negative
        have hfk : Free χ C0 k := by
          obtain ⟨C2, hC2, q, hq, hqi⟩ := wall_at_label hC0 k1
          have hqo : ∀ d ∈ C0, d ≠ k → G q (lpt χ d) = 0 := by
            intro d hd hne
            have hd' : d ∈ C2 := by
              by_contra hn
              have : d ∈ C0 \ C2 := Finset.mem_sdiff.2 ⟨hd, hn⟩
              rw [hqi, Finset.mem_singleton] at this
              exact hne this
            rw [G_symm]
            exact hq.2.2.2 d (Finset.mem_inter.2 ⟨hd, hd'⟩)
          have hqk : G q (lpt χ k) ≠ 0 := by
            intro h0
            refine F16.Glue.root_ne_zero cs hq.2.2.1.1 (isG_zero hirr hC0 fun b hb => ?_)
            rw [G_symm]
            by_cases hba : b = k
            · rw [hba]; exact h0
            · exact hqo b hb hba
          refine ⟨q, hq.2.2.1, ?_, hqo⟩
          have hrq : r = (G r (lpt χ k) / G q (lpt χ k)) • q := by
            refine sub_eq_zero.1 (isG_zero hirr hC0 fun b hb => ?_)
            rw [G_symm, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
            by_cases hba : b = k
            · rw [hba, div_mul_cancel₀ _ hqk, sub_self]
            · rw [h1 b hb hba, hqo b hb hba, mul_zero, sub_zero]
          by_contra! hle
          have hneg : G q (lpt χ k) < 0 := lt_of_le_of_ne hle hqk
          obtain ⟨i, hi⟩ := wall_root_ne hq.2.2.1
          have h6 := h3 i
          rw [hrq, Finsupp.smul_apply, smul_eq_mul] at h6
          exact absurd h6 (not_le.2 (mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg h2 hneg) hi))
        have hek := good k hkA hfk
        have h6 : G r θ0 < 0 := by
          rw [pk r k k1 h1]
          exact mul_neg_of_neg_of_pos hek h2
        have h7 : 0 ≤ G r θ0 := by
          rw [hθB, map_neg, map_sum, neg_nonneg]
          refine Finset.sum_nonpos fun b hb => ?_
          have hbE := hBE hb
          have h8 : G r (rw' C0 b) = rs χ k b * G r (σ ρ₀ (lpt χ b)) := by
            have pick (f : (I →₀ ℝ) → ℝ) : G r (∑ i ∈ C0, f i • lpt χ i) = f k * G r (lpt χ k) := by
              rw [map_sum, Finset.sum_eq_single_of_mem k k1]
              · rw [map_smul, smul_eq_mul]
              · intro d hd hne
                rw [map_smul, h1 d hd hne, smul_zero]
            rw [hρl b hbE]
            have e1 := pick fun i => rs χ i b * X C0 b i
            have e2 := pick fun i => X C0 b i
            rw [e2]
            refine e1.trans ?_
            ring
          -- the two partner elements agree on `l_b`
          have h9 : σ ρ₀ (lpt χ b) = σ ρ' (lpt χ b) := by
            have e1 := hsame _ (hBY b hb)
            rw [hzv _ (hBY b hb), hpin] at e1
            rw [← e1, F16.Glue.geometricRepresentation_mul_apply, hpin]
          have h10 := h5 b (hla hE b hbE) (σ ρ' (lpt χ b)) fun q hq => hρ' q hq b hbE
          rw [map_smul, smul_eq_mul, h8, h9]
          refine mul_nonpos_of_nonneg_of_nonpos (htt b hbE) ?_
          unfold rs
          split
          · rename_i h; have := h10.1 h; linarith
          · rename_i h; have := h10.2 h; linarith
        exact absurd h6 (not_lt.2 h7)
      · -- a new label before all differences fits on the face
        have h6 : ∀ a ∈ A'', G r (lpt χ a) = 0 := by
          intro a ha
          obtain ⟨cc, hcc⟩ := hsp1 a ha
          rw [hcc, map_sum]
          refine Finset.sum_eq_zero fun q hq => ?_
          rw [map_smul, h1 q (hAC0 hq) (fun h => hkA (h ▸ hq)), smul_zero]
        have hkC : ∀ q ∈ C1.filter (fun q => nb q < nb k) ∪ A'', q ∈ C1 ∧ Compat χ k q := by
          intro q hq
          have hqC1 : q ∈ C1 := by
            rcases Finset.mem_union.1 hq with h | h
            · exact (Finset.mem_filter.1 h).1
            · exact hA'C1 h
          have hqa := hla hC1 q hqC1
          have hkq : k ≠ q := fun h => k2 (h ▸ hqC1)
          refine ⟨hqC1, ?_⟩
          by_cases hlt : nb q < nb k
          · exact compat_of_mem hC0 k1 ((k3 q hqa hlt).2 hqC1) hkq
          · have hqA : q ∈ A'' := by
              rcases Finset.mem_union.1 hq with h | h
              · exact (hlt (Finset.mem_filter.1 h).2).elim
              · exact h
            have hcol : col χ k ≤ col χ q := by
              by_contra! hh
              exact hlt (hnb.2 q hqa k hka hh)
            by_contra hinc
            refine delta_ne hirr hka hqa hcol hinc ?_
            rw [← h4 q hqC1 hcol]
            exact h6 q hqA
        have hF : insert k (C1.filter (fun q => nb q < nb k) ∪ A'') ∈ gammaC χ := by
          refine (F16.CpfApi.mem_gammaC_iff χ _).mpr ⟨fun q hq => ?_, fun q hq q' hq' hne => ?_⟩
          · rcases Finset.mem_insert.1 hq with rfl | hq
            · exact hka
            · exact hla hC1 q (hkC q hq).1
          · rcases Finset.mem_insert.1 hq with rfl | hq <;> rcases Finset.mem_insert.1 hq' with rfl | hq'
            · exact (hne rfl).elim
            · exact (hkC q' hq').2
            · exact (F44.Bridge.compat_symm cs hirr χ (hla hC1 q (hkC q hq).1) hka hne).2 (hkC q hq).2
            · exact compat_of_mem hC1 (hkC q hq).1 (hkC q' hq').1 hne
        obtain ⟨C2, hC2, hFC⟩ := extend_face hF
        have hA'C2 : A'' ⊆ C2 := fun q hq => hFC (Finset.mem_insert_of_mem (Finset.mem_union_right _ hq))
        refine absurd (ky_lt hnb (cluster_labels hC2) (cluster_labels hC1) (hFC (Finset.mem_insert_self _ _)) k2 fun q hq hqC2 => ?_) (not_lt.2 (hmax1 C2 hC2 hA'C2))
        have hqa := hla hC1 q hq
        rcases lt_trichotomy (nb k) (nb q) with h | h | h
        · exact h
        · exact (k2 (hnb.1 k hka q hqa h ▸ hq)).elim
        · exact (hqC2 (hFC (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hq, h⟩))))).elim
  -- the order separates the faces
  have keyinj : Set.InjOn key (Idx : Set (Finset (CPFVtx I))) := by
    intro s hs s' hs' he
    obtain ⟨hsX, hsd⟩ := hIdx.1 hs
    obtain ⟨hsX', hsd'⟩ := hIdx.1 hs'
    have h1 : -ht s = -ht s' := congrArg (fun q : ℝ ×ₗ (Colex (Finset ℕᵒᵈ))ᵒᵈ => (ofLex q).1) he
    have h2 : OrderDual.toDual (ky nb (fc (s.image CPFVtx.root))) = OrderDual.toDual (ky nb (fc (s'.image CPFVtx.root))) :=
      congrArg (fun q : ℝ ×ₗ (Colex (Finset ℕᵒᵈ))ᵒᵈ => (ofLex q).2) he
    obtain ⟨a1, a2, a3, a4⟩ := rep s hsX hsd
    obtain ⟨b1, b2, b3, b4⟩ := rep s' hsX' hsd'
    obtain ⟨c1, c2, _⟩ := hfc _ a1
    obtain ⟨d1, d2, _⟩ := hfc _ b1
    have hCC := ky_inj hnb (cluster_labels c1) (cluster_labels d1) (OrderDual.toDual.injective h2)
    have hsame := same s hsX hsd s' hsX' hsd' (hsep _ _ (neg_injective h1))
    have hsub : s'.image CPFVtx.root ⊆ s.image CPFVtx.root := by
      intro a ha
      obtain ⟨cc, hcc⟩ := span_face hirr c1 c2 a4 a3 _ (b4 a ha)
      have e1 : lpt χ a = ∑ q ∈ s.image CPFVtx.root, cc q • lpt χ q := by
        have e2 := hsame _ (b4 a ha)
        rw [hpin, hcc, map_sum] at e2
        rw [← e2]
        exact Finset.sum_congr rfl fun q _ => by rw [map_smul, hpin]
      by_contra hn
      have haC0 : a ∈ fc (s.image CPFVtx.root) := hCC ▸ d2 ha
      have e3 : ∑ q ∈ fc (s.image CPFVtx.root), (if q = a then (1 : ℝ) else 0) • lpt χ q =
          ∑ q ∈ fc (s.image CPFVtx.root), (if q ∈ s.image CPFVtx.root then cc q else 0) • lpt χ q := by
        rw [Finset.sum_eq_single_of_mem a haC0 fun q _ hne => by rw [ite_eq_right hne, zero_smul], ite_eq_left rfl, one_smul, e1,
          ← Finset.sum_subset c2 fun q _ hq => by rw [ite_eq_right hq, zero_smul]]
        exact Finset.sum_congr rfl fun q hq => by rw [ite_eq_left hq]
      have e4 := expand_uniq hirr c1 e3 a haC0
      rw [ite_eq_left rfl, ite_eq_right hn] at e4
      exact one_ne_zero e4
    have hAA := Finset.eq_of_subset_of_card_le hsub (by rw [a3, b3])
    rw [← a2, ← b2, hAA]
    refine Finset.image_congr fun a ha => ?_
    have e1 := hsame _ (a4 a ha)
    rw [hpin] at e1
    have e2 := congrArg (σ (zz s')) e1
    rw [hpin'] at e2
    exact congrArg (CPFVtx.mk a) e2.symm
  let P : Finset (CPFVtx I) → (Finset (CPFVtx I) → ℤ) → Prop := fun s Z => (∀ t, Z t ≠ 0 → t ∈ XY ∧ t.card = d) ∧ (∀ t, t.card + 1 = d → D (verts (cpf cs χ)) Z t = 0) ∧
    (∃ t, (t ∈ XF cs χ Y ∧ t.card = d) ∧ Z = Zs t) ∧ (Z s = 1 ∨ Z s = -1) ∧ ∀ t ∈ Idx, t ≠ s → Z t ≠ 0 → key t < key s
  let gch : Finset (CPFVtx I) → Finset (CPFVtx I) → ℤ := fun s => if h : ∃ Z, P s Z then h.choose else fun _ => 0
  have gchP : ∀ s, (∃ Z, P s Z) → P s (gch s) := fun s h => by
    have : gch s = h.choose := dite_eq_left h
    rw [this]; exact h.choose_spec
  have g0 : ∀ s, (∀ t, gch s t ≠ 0 → t ∈ XY ∧ t.card = d) ∧ (∀ t, t.card + 1 = d → D (verts (cpf cs χ)) (gch s) t = 0) := by
    intro s
    by_cases h : ∃ Z, P s Z
    · obtain ⟨h1, h2, _⟩ := gchP s h
      exact ⟨h1, h2⟩
    · have : gch s = fun _ => 0 := dite_eq_right h
      rw [this]
      exact ⟨fun t ht => (ht rfl).elim, fun t _ => by unfold D; simp⟩
  have hsup' : ∀ s, c s ≠ 0 → s ∈ XY ∧ s.card = d := fun s hs => ⟨hXY.2 (mem_XF.1 (hsup s hs).1), (hsup s hs).2⟩
  let cycle : (Finset (CPFVtx I) → ℤ) → Prop := fun f => (∀ s, f s ≠ 0 → s ∈ XY ∧ s.card = d) ∧ ∀ t ∈ XY, t.card + 1 = d → D (verts (cpf cs χ)) f t = 0
  have scal : ∀ (k : ℤ) (f : Finset (CPFVtx I) → ℤ) (t : Finset (CPFVtx I)), D (verts (cpf cs χ)) (fun s => k * f s) t = k * D (verts (cpf cs χ)) f t := by
    intro k f t
    unfold D
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  obtain ⟨k, hk⟩ := span_of_unit_last Idx key id gch cycle keyinj (by
      intro f hf q hq k
      refine ⟨fun s hs => ?_, fun t ht htd => ?_⟩
      · by_contra hn
        have h1 : f s = 0 := by by_contra h; exact hn (hf.1 s h)
        have h2 : gch q s = 0 := by by_contra h; exact hn ((g0 q).1 s h)
        exact hs (by dsimp only; rw [h1, h2, mul_zero, sub_zero])
      · rw [D_sub, hf.2 t ht htd, scal, (g0 q).2 t htd, mul_zero, sub_zero]) (by
      intro f hf q hq hfq hlast
      obtain ⟨_, _, _, h4, h5⟩ := gchP q (pivot f hf.1 hf.2 q hq hfq hlast)
      exact ⟨q, hq, h4, h5⟩) c ⟨hsup', fun t _ htd => hc t htd⟩
  let T := Idx.filter fun q => ∃ Z, P q Z
  have hzero : ∀ q, q ∉ T → q ∈ Idx → ∀ s, gch q s = 0 := by
    intro q hq hqI s
    have h : ¬ ∃ Z, P q Z := fun h => hq (Finset.mem_filter.2 ⟨hqI, h⟩)
    have : gch q = fun _ => 0 := dite_eq_right h
    rw [this]
  refine ⟨T, k, gch, fun q hq => ?_, fun s => ?_⟩
  · obtain ⟨h1, _, h3, _⟩ := gchP q (Finset.mem_filter.1 hq).2
    exact ⟨h3, fun s hs => ⟨mem_XF.2 (hXY.1 (h1 s hs).1), (h1 s hs).2⟩⟩
  · rw [Finset.sum_subset (Finset.filter_subset _ _) fun q hqI hq => by rw [hzero q hq hqI s, mul_zero]]
    by_cases hsI : s ∈ Idx
    · exact hk s hsI
    · have h1 : c s = 0 := by
        by_contra hne
        exact hsI (hIdx.2 (hsup' s hne))
      rw [h1]
      refine (Finset.sum_eq_zero fun q _ => ?_).symm
      have : gch q s = 0 := by
        by_contra hne
        exact hsI (hIdx.2 ((g0 q).1 s hne))
      rw [this, mul_zero]

end Lifted

end QGFan

end ModFanR

section ModFanS

namespace QGFlats

open F1 F16 P6V

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder

section Defs
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

open Classical in
/-- The faces of full size of the `m = 1` complex on the subspace `Y`: `dim Y` vertices, all points in `Y`. -/
noncomputable def topFaces (cs : CoxeterSystem M W) (χ : Bicolouring cs) (Y : Submodule ℝ (B →₀ ℝ)) : Finset (Finset (CPFVtx B)) :=
  (cpf cs χ).filter fun s => (∀ v ∈ s, v.pt ∈ Y) ∧ s.card = Module.finrank ℝ Y

/-- `s` and `t` are joined: `(q, p) = β_b(l_a)` for each vertex `(a, p)` of `s` and each vertex `(b, q)` of `t`. -/
def Joined {cs : CoxeterSystem M W} (χ : Bicolouring cs) (s t : Finset (CPFVtx B)) : Prop :=
  ∀ v ∈ s, ∀ w ∈ t, F16.CoxeterMatrix.geometricForm M w.pt v.pt = beta χ w.root v.root

/-- `c` is a cycle at `r`: `∑ sign(v) c(r ∪ v) = 0`, over the vertices `v` of the complex outside `r`. -/
noncomputable def CycleAt (cs : CoxeterSystem M W) (χ : Bicolouring cs) (c : Finset (CPFVtx B) → ℤ) (r : Finset (CPFVtx B)) : Prop :=
  ∑ v ∈ verts (cpf cs χ) \ r, F1.sign (insert v r) v * c (insert v r) = 0

end Defs

def UNIT_DUALF : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (A : Set (B →₀ ℝ)), A ⊆ roots cs →
      let Y := flatOf M A
      let F := topFaces cs χ Y
      ∃ N : Finset (CPFVtx B) → Finset (CPFVtx B) → ℤ,
        -- the entries
        (∀ s t, N s t ≠ 0 → s ∈ F ∧ t ∈ F) ∧
        (∀ s ∈ F, ∀ t ∈ F, (Joined χ s t → N s t = 1 ∨ N s t = -1) ∧ (¬ Joined χ s t → N s t = 0)) ∧
        -- each column and each row is a cycle
        (∀ t r, r.card + 1 = Module.finrank ℝ Y → CycleAt cs χ (fun s => N s t) r) ∧
        (∀ s r, r.card + 1 = Module.finrank ℝ Y → CycleAt cs χ (fun t => N s t) r) ∧
        -- the transposed matrix is the rotated matrix, up to `(-1) ^ dim Y` and the reorder sign
        (∀ s ∈ F, ∀ t ∈ F, t.image (Rx χ) ∈ F ∧ N (t.image (Rx χ)) s = (-1) ^ Module.finrank ℝ Y * P6THAW.vsign (Rx χ) t * N s t) ∧
        -- the reflections `S` and `SR` on the two sides, and the elements of `W` that keep `Y`
        (∀ s ∈ F, ∀ t ∈ F, s.image (Fx χ F16.Refl.S) ∈ F ∧ t.image (Fx χ F16.Refl.SR) ∈ F ∧
          N (s.image (Fx χ F16.Refl.S)) (t.image (Fx χ F16.Refl.SR)) =
            (-1) ^ Module.finrank ℝ Y * (P6THAW.vsign (Fx χ F16.Refl.S) s * P6THAW.vsign (Fx χ F16.Refl.SR) t * N s t)) ∧
        (∀ u : W, (∀ v ∈ Y, CoxeterSystem.geometricRepresentation cs u v ∈ Y) → ∀ s ∈ F, ∀ t ∈ F, s.image (act cs u) ∈ F ∧ t.image (act cs u) ∈ F ∧
          N (s.image (act cs u)) (t.image (act cs u)) = P6THAW.vsign (act cs u) s * P6THAW.vsign (act cs u) t * N s t) ∧
        -- the columns span the integral top cycles
        (∀ c : Finset (CPFVtx B) → ℤ, (∀ s, c s ≠ 0 → s ∈ F) → (∀ r, r.card + 1 = Module.finrank ℝ Y → CycleAt cs χ c r) →
          ∃ φ : Finset (CPFVtx B) → ℤ, ∀ s, c s = ∑ t ∈ F, N s t * φ t) ∧
        -- the kernel is the group of coboundaries
        ∀ φ : Finset (CPFVtx B) → ℤ, (∀ s ∈ F, ∑ t ∈ F, N s t * φ t = 0) ↔
          ∃ ψ : Finset (CPFVtx B) → ℤ, ∀ t ∈ F, φ t = ∑ v ∈ t, F1.sign t v * ψ (t.erase v)

end QGFlats

namespace QGFan

section Copy
open F1 F16 P6V

theorem boundary_squared {V : Type} [LinearOrder V] (X : Finset (Finset V))
    (hX : IsComplex X) (i : ℤ) (c : Chains X (i + 1)) :
    bd X i (i - 1) (bd X (i + 1) i c) = 0 := by
  classical
  -- Restrict the ambient vertices to the finite support of the complex.
  let A := X.biUnion id
  let f := A.orderEmbOfFin rfl
  let Y := (Finset.univ : Finset (Finset (Fin A.card))).filter
    (fun s => s.map f.toEmbedding ∈ X)
  have hpush : Y.image (Finset.map f.toEmbedding) = X := by
    ext t
    rw [Finset.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact (Finset.mem_filter.mp hs).2
    · intro ht
      have hsub : t ⊆ Finset.univ.map f.toEmbedding := by
        rw [show Finset.univ.map f.toEmbedding = A from A.map_orderEmbOfFin_univ rfl]
        exact fun x hx => Finset.mem_biUnion.mpr ⟨t, ht, hx⟩
      obtain ⟨s, _, he⟩ := Finset.subset_map_iff.mp hsub
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he ▸ ht⟩, he.symm⟩
  revert c
  rw [← hpush] at hX ⊢
  intro c
  have hY := (HXSHCMAux.push_isComplex_iff f Y).mp hX
  apply (HXSHCMAux.pchainEquiv f Y (i - 1)).injective
  rw [map_zero, HXSHCMAux.bd_pchainEquiv, HXSHCMAux.bd_pchainEquiv]
  apply F1.Bridge.extZ_injective Y (i - 1)
  rw [map_zero, F1.Bridge.extZ_bd Y hY i (i - 1) (by omega),
    F1.Bridge.extZ_bd Y hY (i + 1) i rfl, F1.Chain.gbd_gbd]

theorem dualExt_cob_on_face {V : Type} [LinearOrder V] (X : Finset (Finset V))
    (hX : IsComplex X) (m n : ℤ) (hmn : m = n + 1) (ψ : Cochains X n) (s : faces X m) :
    F1.Bridge.dualExt X m (cobd X n m ψ) s.1 =
      ∑ v ∈ s.1, F1.sign s.1 v * F1.Bridge.dualExt X n ψ (s.1.erase v) := by
  classical
  rw [F1.Bridge.dualExt_apply, F1.Bridge.extZ_of_mem _ s.2, F1.Bridge.dcoord_cobd]
  simp only [bdMatrix, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv => ?_
  obtain ⟨hs, hcard⟩ := F1.Glue.mem_faces_iff.mp s.2
  have ht : s.1.erase v ∈ faces X n := F1.Glue.mem_faces_iff.mpr
    ⟨hX.2 _ hs _ (Finset.erase_subset _ _), by
      have hc := Finset.card_erase_add_one hv
      omega⟩
  rw [Finset.sum_eq_single (⟨s.1.erase v, ht⟩ : faces X n)]
  · rw [ite_eq_left rfl, F1.Bridge.dualExt_apply, F1.Bridge.extZ_of_mem _ ht]
  · intro t _ hne
    exact ite_eq_right (fun h => hne (Subtype.ext h.symm))
  · simp

theorem dual_link_kernel {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    (d : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (e : (κ → ℤ) →ₗ[ℤ] (μ → ℤ))
    (hex : LinearMap.range d = LinearMap.ker e)
    (F : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] LinearMap.ker d) (hsurj : Function.Surjective F)
    (hkill : ∀ ψ, F (d.dualMap ψ) = 0) (φ : Module.Dual ℤ (ι → ℤ)) :
    F φ = 0 ↔ ∃ ψ, d.dualMap ψ = φ := by
  let boundaries := LinearMap.range d.dualMap
  have hle : boundaries ≤ LinearMap.ker F := by
    rintro _ ⟨ψ, rfl⟩
    exact LinearMap.mem_ker.mpr (hkill ψ)
  let Q := boundaries.liftQ F hle
  obtain ⟨E⟩ := F4.TopUct.dual_coker_equiv d e hex
  let G := Q.comp E.symm.toLinearMap
  have heval (p : Module.Dual ℤ (ι → ℤ)) : G (E (Submodule.Quotient.mk p)) = F p := by
    change Q (E.symm (E (Submodule.Quotient.mk p))) = F p
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have hG : Function.Surjective G := by
    intro c
    obtain ⟨p, rfl⟩ := hsurj c
    exact ⟨E (Submodule.Quotient.mk p), heval p⟩
  obtain ⟨hfin, hfree⟩ := F4.TopUct.ker_finite_free d
  let := hfin
  let := hfree
  have hinj := (P6THA.unitProof_P6THA _ G hG).1
  constructor
  · intro hφ
    have hzero : G (E (Submodule.Quotient.mk φ)) = G (E 0) := by
      rw [heval, hφ, map_zero, map_zero]
    change φ ∈ boundaries
    rw [← Submodule.Quotient.mk_eq_zero]
    exact E.injective (hinj hzero)
  · rintro ⟨ψ, rfl⟩
    exact hkill ψ

end Copy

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
open private cfacet_subset_iff cfacet_mem_cpf card_cfacet topFace_iff cluster_at_wall exists_dominant_avoiding from Library.Steps.P6lfh34a Library.Steps.P6lxr
open private col_lt_order from Library.Steps.P6bnd
open private exists_unit_simple_pairings exists_generic_pair exists_flip_rank from Library.Steps.P6lxr
open private span_of_unit_last topFace_eq_cfacet from Library.Steps.P6s5cr
open private phi_onto from Library.Steps.P6thaw

attribute [local instance] F16.CPFVtx.linearOrder P6V.rootOrder

open HXP6LKGENAux QGChain QGLink

variable {I W : Type} [Fintype I] [Group W] [Finite W] {M : CoxeterMatrix I} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

open QGFlats

/-- A point of a flat with the pairings and the norm of a vector is the image of this vector. -/
theorem pin (hirr : IsIrreducible M) {C A : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (hA : A ⊆ C) {z : W} {Y : Submodule ℝ (I →₀ ℝ)}
    (hY : ∀ a ∈ A, σ z (lpt χ a) ∈ Y) (hc : A.card = Module.finrank ℝ Y) {p g : I →₀ ℝ} (hp : p ∈ Y) (hn : G g g = G p p)
    (h : ∀ a ∈ A, G (lpt χ a) g = G (σ z (lpt χ a)) p) : p = σ z g := by
  obtain ⟨c, hcp⟩ := span_face hirr hC hA hY hc p hp
  have h1 : G p (σ z g) = G p p := by
    conv_lhs => rw [hcp]
    conv_rhs => arg 1; rw [hcp]
    rw [map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, F16.Glue.geometricForm_geometricRepresentation, h a ha]
  exact (eq_of_norm cs (by rw [F16.Glue.geometricForm_geometricRepresentation, hn]) (by rw [G_symm, h1])).symm

theorem coord_zero (hirr : IsIrreducible M) {E B : Finset (I →₀ ℝ)} (hE : E ∈ clusters χ) (hB : B ⊆ E) {u : W} {Y : Submodule ℝ (I →₀ ℝ)}
    (hY : ∀ a ∈ B, σ u (lpt χ a) ∈ Y) (hc : B.card = Module.finrank ℝ Y) {y : (I →₀ ℝ) → ℝ} (h : σ u (∑ d ∈ E, y d • lpt χ d) ∈ Y) : ∀ q ∈ E, q ∉ B → y q = 0 := by
  classical
  intro q hq hqB
  obtain ⟨cc, hcc⟩ := span_face hirr hE hB hY hc _ h
  have h1 : ∑ d ∈ E, y d • lpt χ d = ∑ d ∈ E, (if d ∈ B then cc d else 0) • lpt χ d := by
    have := congrArg (σ u⁻¹) hcc
    rw [F16.Glue.geometricRepresentation_inv_apply_apply, map_sum] at this
    rw [this, ← Finset.sum_subset hB fun d _ hd => by rw [ite_eq_right hd, zero_smul]]
    exact Finset.sum_congr rfl fun d hd => by rw [map_smul, F16.Glue.geometricRepresentation_inv_apply_apply, ite_eq_left hd]
  have := expand_uniq hirr hE h1 q hq
  rwa [ite_eq_right hqB] at this

theorem coord_flat {E B : Finset (I →₀ ℝ)} {u : W} {Y : Submodule ℝ (I →₀ ℝ)}
    (hY : ∀ a ∈ B, σ u (lpt χ a) ∈ Y) {y : (I →₀ ℝ) → ℝ} (h : ∀ q ∈ E, q ∉ B → y q = 0) : σ u (∑ d ∈ E, y d • lpt χ d) ∈ Y := by
  rw [map_sum]
  refine Y.sum_mem fun q hq => ?_
  rw [map_smul]
  by_cases hqB : q ∈ B
  · exact Y.smul_mem _ (hY q hqB)
  · rw [h q hq hqB, zero_smul]; exact Y.zero_mem

/-- The faces joined to `[B, u]` are the placed good faces. -/
theorem col_key (hirr : IsIrreducible M) {Y : Submodule ℝ (I →₀ ℝ)} {E : Finset (I →₀ ℝ)} (hE : E ∈ clusters χ) {y : (I →₀ ℝ) → (I →₀ ℝ) → ℝ}
    (hy : ∀ a ∈ aPos cs, IsH χ E a (∑ d ∈ E, y a d • lpt χ d)) {B : Finset (I →₀ ℝ)} (hBE : B ⊆ E) {u : W} (hBY : ∀ b ∈ B, σ u (lpt χ b) ∈ Y)
    (hBd : B.card = Module.finrank ℝ Y) (s : Finset (CPFVtx I)) :
    ((s ∈ XF cs χ Y ∧ s.card = Module.finrank ℝ Y) ∧ Joined χ s (cfacet χ B u)) ↔ ∃ A, Good χ E B y A ∧ s = A.image fun a => (⟨a, σ u (∑ d ∈ E, y a d • lpt χ d)⟩ : CPFVtx I) := by
  classical
  have hla : ∀ {C}, C ∈ clusters χ → ∀ a ∈ C, a ∈ aPos cs := fun hC a ha => cluster_labels hC ha
  constructor
  · rintro ⟨⟨hs, hsc⟩, hj⟩
    obtain ⟨h1, h2⟩ := mem_XF.1 hs
    obtain ⟨z, ⟨C, hC, hAC⟩, he⟩ := face_rep h1
    set A := s.image CPFVtx.root with hA
    obtain ⟨ρ, hρ⟩ := HXP6S3Aux.partner_exists hirr hC hE
    have hAc : A.card = s.card := by rw [← he, card_cfacet]
    have hpt : ∀ a ∈ A, σ z (lpt χ a) = σ u (∑ d ∈ E, y a d • lpt χ d) := by
      intro a ha
      have hm : vtx χ z a ∈ s := by
        have := Finset.mem_image_of_mem (vtx χ z) ha
        rwa [show A.image (vtx χ z) = s from he] at this
      refine pin hirr hE hBE hBY hBd (h2 _ hm) ?_ fun b hb => ?_
      · rw [isH_uniq hirr hE (hy a (hla hC a (hAC ha))) (h_of_partner hρ (hAC ha)), F16.Glue.geometricForm_geometricRepresentation]
        exact (F16.Glue.geometricForm_geometricRepresentation cs z _ _).symm
      · rw [hy a (hla hC a (hAC ha)) b (hBE hb)]
        exact (hj _ hm (vtx χ u b) (Finset.mem_image_of_mem _ hb)).symm
    refine ⟨A, ⟨⟨C, hC, hAC⟩, by rw [hAc, hsc, hBd], fun a ha => ?_⟩, ?_⟩
    · refine coord_zero hirr hE hBE hBY hBd ?_
      rw [← hpt a ha]
      have hm : vtx χ z a ∈ s := by
        have := Finset.mem_image_of_mem (vtx χ z) ha
        rwa [show A.image (vtx χ z) = s from he] at this
      exact h2 _ hm
    · conv_lhs => rw [← he]
      exact Finset.image_congr fun a ha => congrArg (CPFVtx.mk a) (hpt a ha)
  · rintro ⟨A, ⟨⟨C, hC, hAC⟩, hAc, hA0⟩, rfl⟩
    obtain ⟨ρ, hρ⟩ := HXP6S3Aux.partner_exists hirr hC hE
    have he : (A.image fun a => (⟨a, σ u (∑ d ∈ E, y a d • lpt χ d)⟩ : CPFVtx I)) = cfacet χ A (u * ρ⁻¹) := by
      refine Finset.image_congr fun a ha => ?_
      have h1 := isH_uniq hirr hE (hy a (hla hC a (hAC ha))) (h_of_partner hρ (hAC ha))
      change CPFVtx.mk a (σ u (∑ d ∈ E, y a d • lpt χ d)) = CPFVtx.mk a (σ (u * ρ⁻¹) (lpt χ a))
      rw [h1]
      exact congrArg (CPFVtx.mk a) (F16.Glue.geometricRepresentation_mul_apply cs u ρ⁻¹ _).symm
    refine ⟨⟨mem_XF.2 ⟨?_, fun v hv => ?_⟩, ?_⟩, fun v hv w hw => ?_⟩
    · rw [he]; exact cfacet_mem_cpf ((CpfApi.gammaC_isComplex cs χ).2 _ (cluster_iff_full_face.mp hC).1 _ hAC) _
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
      exact coord_flat hBY (hA0 a ha)
    · rw [he, card_cfacet, hAc, hBd]
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hw
      change G (σ u (lpt χ b)) (σ u _) = beta χ b a
      rw [F16.Glue.geometricForm_geometricRepresentation]
      exact hy a (hla hC a (hAC ha)) b (hBE hb)

/-- The faces to which `[A, z]` is joined are the good faces of the opposite colouring. -/
theorem row_key (hirr : IsIrreducible M) {Y : Submodule ℝ (I →₀ ℝ)} {C : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) {x : (I →₀ ℝ) → (I →₀ ℝ) → ℝ}
    (hx : ∀ b ∈ aPos cs, IsG χ C b (∑ i ∈ C, x b i • lpt χ i)) {A : Finset (I →₀ ℝ)} (hAC : A ⊆ C) {z : W} (hAY : ∀ a ∈ A, σ z (lpt χ a) ∈ Y)
    (hAd : A.card = Module.finrank ℝ Y) (t : Finset (CPFVtx I)) :
    ((t ∈ XF cs χ Y ∧ t.card = Module.finrank ℝ Y) ∧ Joined χ (cfacet χ A z) t) ↔ ∃ B, Good (op χ) C A x B ∧ t = B.image fun b => (⟨b, σ z (∑ i ∈ C, x b i • lpt χ i)⟩ : CPFVtx I) := by
  classical
  have hla : ∀ {C}, C ∈ clusters χ → ∀ a ∈ C, a ∈ aPos cs := fun hC a ha => cluster_labels hC ha
  constructor
  · rintro ⟨⟨ht, htc⟩, hj⟩
    obtain ⟨h1, h2⟩ := mem_XF.1 ht
    obtain ⟨u, ⟨E, hE, hBE⟩, he⟩ := face_rep h1
    set B := t.image CPFVtx.root with hB
    obtain ⟨ρ, hρ⟩ := HXP6S3Aux.partner_exists hirr hC hE
    have hBc : B.card = t.card := by rw [← he, card_cfacet]
    have hm : ∀ b ∈ B, vtx χ u b ∈ t := fun b hb => by
      have := Finset.mem_image_of_mem (vtx χ u) hb
      rwa [show B.image (vtx χ u) = t from he] at this
    have hgρ : ∀ b ∈ E, σ ρ (lpt χ b) = ∑ i ∈ C, x b i • lpt χ i := fun b hb => isG_uniq hirr hC (fun q hq => hρ q hq b hb) (hx b (hla hE b hb))
    have hpt : ∀ b ∈ B, σ u (lpt χ b) = σ z (∑ i ∈ C, x b i • lpt χ i) := by
      intro b hb
      refine pin hirr hC hAC hAY hAd (h2 _ (hm b hb)) ?_ fun a ha => ?_
      · rw [← hgρ b (hBE hb), F16.Glue.geometricForm_geometricRepresentation]
        exact (F16.Glue.geometricForm_geometricRepresentation cs u _ _).symm
      · rw [hx b (hla hE b (hBE hb)) a (hAC ha), G_symm]
        exact (hj (vtx χ z a) (Finset.mem_image_of_mem _ ha) _ (hm b hb)).symm
    refine ⟨B, ⟨⟨E, by rw [clusters_op hirr]; exact hE, hBE⟩, by rw [hBc, htc, hAd], fun b hb => ?_⟩, ?_⟩
    · refine coord_zero hirr hC hAC hAY hAd ?_
      rw [← hpt b hb]
      exact h2 _ (hm b hb)
    · conv_lhs => rw [← he]
      exact Finset.image_congr fun a ha => congrArg (CPFVtx.mk a) (hpt a ha)
  · rintro ⟨B, ⟨⟨E, hE, hBE⟩, hBc, hB0⟩, rfl⟩
    rw [clusters_op hirr] at hE
    obtain ⟨ρ, hρ⟩ := HXP6S3Aux.partner_exists hirr hC hE
    have hgρ : ∀ b ∈ E, σ ρ (lpt χ b) = ∑ i ∈ C, x b i • lpt χ i := fun b hb => isG_uniq hirr hC (fun q hq => hρ q hq b hb) (hx b (hla hE b hb))
    have he : (B.image fun b => (⟨b, σ z (∑ i ∈ C, x b i • lpt χ i)⟩ : CPFVtx I)) = cfacet χ B (z * ρ) := by
      refine Finset.image_congr fun b hb => ?_
      change CPFVtx.mk b (σ z (∑ i ∈ C, x b i • lpt χ i)) = CPFVtx.mk b (σ (z * ρ) (lpt χ b))
      rw [← hgρ b (hBE hb)]
      exact congrArg (CPFVtx.mk b) (F16.Glue.geometricRepresentation_mul_apply cs z ρ _).symm
    refine ⟨⟨mem_XF.2 ⟨?_, fun v hv => ?_⟩, ?_⟩, fun v hv w hw => ?_⟩
    · rw [he]; exact cfacet_mem_cpf ((CpfApi.gammaC_isComplex cs χ).2 _ (cluster_iff_full_face.mp hE).1 _ hBE) _
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hv
      exact coord_flat hAY (hB0 b hb)
    · rw [he, card_cfacet, hBc, hAd]
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hw
      change G (σ z _) (σ z (lpt χ a)) = beta χ b a
      rw [F16.Glue.geometricForm_geometricRepresentation, G_symm]
      exact hx b (hla hE b (hBE hb)) a (hAC ha)

end Lifted

end QGFan

end ModFanS

section ModFanSR

namespace QGFan

open private invSign invSign_erase from Library.Steps.P6l43b
open private at_first_column at_last_column reflected_first_label reflected_second_label reflected_pair from Library.Steps.P6s1

/-- The sign of a reordering in a sorted alternating product. -/
theorem reorder_sign {V P : Type*} [LinearOrder V] [AddCommGroup P] [Module ℝ P] (g : V → V) : ∀ (n : ℕ) (om : P [⋀^Fin n]→ₗ[ℝ] ℝ) (f : V → P) (s : Finset V) (hs : s.card = n)
    (h : (s.image g).card = n), Set.InjOn g s →
    om (fun i => f ((s.image g).orderEmbOfFin h i)) = ((invSign g s : ℤ) : ℝ) * om (fun i => f (g (s.orderEmbOfFin hs i))) := by
  intro n
  induction n with
  | zero =>
    intro om f s hs h _
    obtain rfl := Finset.card_eq_zero.1 hs
    have : invSign g (∅ : Finset V) = 1 := by unfold invSign; simp
    rw [this, Int.cast_one, one_mul]
    congr 1
    funext i; exact i.elim0
  | succ n ih =>
    intro om f s hs h hg
    obtain ⟨v, hv⟩ : s.Nonempty := Finset.card_pos.1 (by omega)
    set r := s.erase v with hr
    have hvr : v ∉ r := Finset.notMem_erase _ _
    have hsr : insert v r = s := Finset.insert_erase hv
    have hrc : r.card = n := by rw [hr, Finset.card_erase_of_mem hv, hs]; rfl
    have hgr : Set.InjOn g r := hg.mono (Finset.erase_subset _ _)
    have hrc' : (r.image g).card = n := by rw [Finset.card_image_of_injOn hgr, hrc]
    have hgv : g v ∉ r.image g := by
      intro hm
      obtain ⟨w, hw, he⟩ := Finset.mem_image.1 hm
      exact hvr (hg (Finset.mem_of_mem_erase hw) hv he ▸ hw)
    have him : insert (g v) (r.image g) = s.image g := by rw [← Finset.image_insert, hsr]
    have h1 := insert_sign om f hrc' hgv (by rw [him]; exact h)
    have h2 := insert_sign om (fun w => f (g w)) hrc hvr (by rw [hsr]; exact hs)
    have h3 := ih (om.curryLeft (f (g v))) f r hrc hrc' hgr
    have h4 := invSign_erase hg hv
    simp only [him] at h1
    simp only [hsr] at h2
    change om (Matrix.vecCons (f (g v)) fun i => f ((r.image g).orderEmbOfFin hrc' i)) = _ * om (Matrix.vecCons (f (g v)) fun i => f (g (r.orderEmbOfFin hrc i))) at h3
    rw [h1, h2, h3]
    have h5 : F1.sign (s.image g) (g v) * F1.sign (s.image g) (g v) = 1 := by unfold F1.sign; rw [← mul_pow]; norm_num
    have h6 : F1.sign (s.image g) (g v) * invSign g r = invSign g s * F1.sign s v := by
      have h7 : F1.sign s v * F1.sign s v = 1 := by unfold F1.sign; rw [← mul_pow]; norm_num
      have h8 : invSign g s = F1.sign s v * invSign g r * F1.sign (s.image g) (g v) := by
        have := congrArg (· * F1.sign (s.image g) (g v)) h4
        simp only [mul_assoc, h5, mul_one] at this
        rw [this, mul_assoc]
      rw [h8]
      linear_combination (-(F1.sign (s.image g) (g v) * invSign g r)) * h7
    rw [← mul_assoc, ← mul_assoc, ← Int.cast_mul, ← Int.cast_mul, h6]

theorem DT_image {V : Type*} [LinearOrder V] {d : ℕ} (g : V → V) (f : V → Fin d → ℝ) {s : Finset V} (hs : s.card = d) (hg : Set.InjOn g s) :
    DT d (s.image g) f = ((invSign g s : ℤ) : ℝ) * DT d s fun v => f (g v) := by
  have h : (s.image g).card = d := by rw [Finset.card_image_of_injOn hg, hs]
  unfold DT
  rw [dite_eq_left h, dite_eq_left hs]
  exact reorder_sign g d Matrix.detRowAlternating f s hs h hg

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
open private cfacet_subset_iff cfacet_mem_cpf card_cfacet topFace_iff cluster_at_wall exists_dominant_avoiding from Library.Steps.P6lfh34a Library.Steps.P6lxr
open private col_lt_order from Library.Steps.P6bnd
open private exists_unit_simple_pairings exists_generic_pair exists_flip_rank from Library.Steps.P6lxr
open private span_of_unit_last topFace_eq_cfacet from Library.Steps.P6s5cr
open private phi_onto from Library.Steps.P6thaw

attribute [local instance] F16.CPFVtx.linearOrder P6V.rootOrder

open HXP6LKGENAux QGChain QGLink

variable {I W : Type} [Fintype I] [Group W] [Finite W] {M : CoxeterMatrix I} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

open QGFlats

theorem vsign_eq (g : CPFVtx I → CPFVtx I) (s : Finset (CPFVtx I)) : P6THAW.vsign g s = invSign g s := rfl

/-- The rotation on the faces, and its effect on a vertex. -/
theorem rot_face (hirr : IsIrreducible M) : (∀ v ∈ verts (cpf cs χ), Rx χ v = ⟨Rphi χ v.root, eps χ v.root • v.pt⟩) ∧ Set.InjOn (Rx χ) (verts (cpf cs χ)) ∧
    ∀ s ∈ cpf cs χ, s.image (Rx χ) ∈ cpf cs χ := by
  classical
  have hL := F72.Rot.levelsL1_of cs hirr χ
  obtain ⟨hS1, _, hS3⟩ := F44.JvS.jvS_amb cs hirr χ
  obtain ⟨hR1, _, _⟩ := F44.JvSR.jvSR_amb cs hirr χ hL
  have hRx : ∀ v ∈ verts (cpf cs χ), Fx χ F16.Refl.S (Fx χ F16.Refl.SR v) = Rx χ v := by
    intro v hv
    refine hS3 (Rx χ v) ((F44.Vert.mem_verts_cpf cs χ _).mpr ⟨rphi_pos hirr ((F44.Vert.mem_verts_cpf cs χ v).mp hv).1, _, rfl⟩)
  refine ⟨fun v hv => ?_, ?_, fun s hs => ?_⟩
  · have h7 : (Rx χ v).pt = eps χ v.root • v.pt := by
      rw [(F44.RLift.rlift cs χ hL _ hv).1]
      unfold eps
      by_cases ht : SUP1.Terminal χ v.root
      · rw [ite_eq_left ht, neg_one_smul]
        exact ite_eq_left ht
      · rw [ite_eq_right ht, one_smul]
        exact ite_eq_right ht
    rw [← h7]
    rfl
  · intro v hv v' hv' he
    rw [← hRx v hv, ← hRx v' hv'] at he
    exact hR1.1.2.1 hv hv' (hS1.1.2.1 (hR1.1.1 hv) (hR1.1.1 hv') he)
  · have hF := sub_verts hs
    have h1 : s.image (Fx χ F16.Refl.SR) ∈ cpf cs χ := (hR1.2 _ hF).1 hs
    have h2 : (s.image (Fx χ F16.Refl.SR)).image (Fx χ F16.Refl.S) ∈ cpf cs χ := (hS1.2 _ (sub_verts h1)).1 h1
    rw [Finset.image_image] at h2
    rwa [show s.image (Rx χ) = s.image (Fx χ F16.Refl.S ∘ Fx χ F16.Refl.SR) from Finset.image_congr fun v hv => (hRx v (hF hv)).symm]

/-- The entries of the column matrix at a rotated label are the negative entries of the row matrix. -/
theorem rot_entry (hirr : IsIrreducible M) {E : Finset (I →₀ ℝ)} (hE : E ∈ clusters χ) {y x : (I →₀ ℝ) → (I →₀ ℝ) → ℝ}
    (hy : ∀ a ∈ aPos cs, IsH χ E a (∑ d ∈ E, y a d • lpt χ d)) (hx : ∀ b ∈ aPos cs, IsG χ E b (∑ i ∈ E, x b i • lpt χ i)) {b c : I →₀ ℝ} (hb : b ∈ aPos cs) (hc : c ∈ E) :
    csg χ (Rphi χ b) c * y (Rphi χ b) c = -(rs χ c b * x b c) := by
  have hca := cluster_labels hE hc
  have hR := rphi_pos (χ := χ) hirr hb
  have h1 : ∑ d ∈ E, y (Rphi χ b) d • lpt χ d = ∑ d ∈ E, (eps χ b * x b d) • lpt χ d := by
    refine isH_uniq hirr hE (hy _ hR) fun d hd => ?_
    have h2 : ∑ d ∈ E, (eps χ b * x b d) • lpt χ d = eps χ b • ∑ d ∈ E, x b d • lpt χ d := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun d _ => (smul_smul _ _ _).symm
    rw [h2, map_smul, smul_eq_mul, hx b hb d hd, beta_rot hirr (cluster_labels hE hd) hb]
  rw [expand_uniq hirr hE h1 c hc]
  have hcc := (column_data (χ := χ) hirr hca).1
  by_cases ht : SUP1.Terminal χ b
  · obtain ⟨_, h3⟩ := (rphi_lpt hirr hb).1 ht
    have h4 := (column_data (χ := χ) hirr hb).1
    have h5 := (terminal_iff hirr hb).mp ht
    unfold csg rs eps
    rw [ite_eq_left ht, ite_eq_right (by omega), ite_eq_right (by omega)]
    ring
  · obtain ⟨_, h3⟩ := (rphi_lpt hirr hb).2 ht
    unfold csg rs eps
    rw [ite_eq_right ht]
    rcases lt_trichotomy (col χ c) (col χ b + 1) with h | h | h
    · rw [ite_eq_left (by omega), ite_eq_right (by omega)]; ring
    · rw [near_zero hirr hE hc hb h (hx b hb)]; ring
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; ring

/-- Rotation exchanges the two sides of the joined relation. -/
theorem rot_joined (hirr : IsIrreducible M) {s t : Finset (CPFVtx I)} (hs : s ⊆ verts (cpf cs χ)) (ht : t ⊆ verts (cpf cs χ)) :
    Joined χ (t.image (Rx χ)) s ↔ Joined χ s t := by
  have hR := (rot_face (cs := cs) (χ := χ) hirr).1
  have key : ∀ v ∈ s, ∀ w ∈ t, (G v.pt (Rx χ w).pt = beta χ v.root (Rx χ w).root ↔ G w.pt v.pt = beta χ w.root v.root) := by
    intro v hv w hw
    have hva := ((F44.Vert.mem_verts_cpf cs χ v).mp (hs hv)).1
    have hwa := ((F44.Vert.mem_verts_cpf cs χ w).mp (ht hw)).1
    rw [hR w (ht hw)]
    change G v.pt (eps χ w.root • w.pt) = beta χ v.root (Rphi χ w.root) ↔ _
    rw [beta_rot hirr hva hwa, map_smul, smul_eq_mul, G_symm]
    have h0 : eps χ w.root ≠ 0 := fun h => by have := eps_sq (χ := χ) w.root; rw [h] at this; norm_num at this
    exact mul_right_inj' h0
  constructor
  · intro h v hv w hw
    exact (key v hv w hw).1 (h _ (Finset.mem_image_of_mem _ hw) v hv)
  · intro h w' hw' v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hw'
    exact (key v hv w hw).2 (h v hv w hw)

/-- The two reflections on a vertex: the columns are reversed, and the point changes its sign except in the first (the last) column. -/
theorem refl_vertex (hirr : IsIrreducible M) {v : CPFVtx I} (hv : v ∈ verts (cpf cs χ)) :
    ((Fx χ F16.Refl.S v).pt = (if col χ v.root = 0 then (1 : ℝ) else -1) • v.pt ∧ col χ (Fx χ F16.Refl.S v).root = if col χ v.root = 0 then 0 else χ.order + 2 - col χ v.root) ∧
      ((Fx χ F16.Refl.SR v).pt = (if col χ v.root = χ.order + 1 then (1 : ℝ) else -1) • v.pt ∧
        col χ (Fx χ F16.Refl.SR v).root = if col χ v.root = χ.order + 1 then χ.order + 1 else χ.order - col χ v.root) := by
  classical
  have hL := F72.Rot.levelsL1_of cs hirr χ
  have ha := ((F44.Vert.mem_verts_cpf cs χ v).mp hv).1
  obtain ⟨hp, hl⟩ := column_data (χ := χ) hirr ha
  change ((Sx χ v).pt = _ ∧ col χ (Sphi χ v.root) = _) ∧ ((SRx χ v).pt = _ ∧ col χ (Sphi χ (Rphi χ v.root)) = _)
  rw [F44.sx_eq cs χ v hv, (F44.rx_eq cs χ hL v hv).2]
  simp only [at_first_column hL hp hl, at_last_column hL hp hl]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · split <;> simp
  · split
    · rename_i h
      obtain ⟨k, hk, he⟩ := (at_first_column hL hp hl).2 h
      rw [he, F44.Vert.sphi_white χ hk, ← he, h]
    · rename_i h
      exact HXP6S3Aux.col_eq_at_level hirr (by omega) (reflected_first_label hL hp h hl).1
  · split <;> simp
  · split
    · rename_i h
      obtain ⟨k, hk, he⟩ := (at_last_column hL hp hl).2 h
      rw [he, F44.Vert.srphi_neg_black χ hk, ← he, h]
    · rename_i h
      exact HXP6S3Aux.col_eq_at_level hirr (by omega) (reflected_second_label hL (by omega) hl).1

/-- Column coordinates vanish at a label in the previous column, cyclically. -/
theorem col_near_zero (hirr : IsIrreducible M) {E : Finset (I →₀ ℝ)} (hE : E ∈ clusters χ) {y : (I →₀ ℝ) → ℝ} {a d : I →₀ ℝ} (ha : a ∈ aPos cs) (hd : d ∈ E)
    (hy : IsH χ E a (∑ d ∈ E, y d • lpt χ d)) (h : col χ a = col χ d + 1 ∨ (col χ a = 0 ∧ col χ d = χ.order + 1)) : y d = 0 := by
  have hda := cluster_labels hE hd
  rcases h with h | ⟨h1, h2⟩
  · have hE' : E ∈ clusters (op χ) := by rw [clusters_op hirr]; exact hE
    obtain ⟨a1, a2⟩ := col_op (χ := χ) hirr ha
    obtain ⟨d1, d2⟩ := col_op (χ := χ) hirr hda
    refine near_zero (χ := op χ) hirr hE' hd ha (by omega) (x := y) ?_
    rw [isG_op hirr (cluster_labels hE') ha, op_op, ← Finset.sum_neg_distrib]
    simpa only [lpt_op, smul_neg, neg_neg] using hy
  · -- the first and the last column hold negative simple roots
    have h3 : ∑ d ∈ E, y d • lpt χ d = lpt χ a := by
      refine isH_uniq hirr hE hy fun e he => ?_
      rw [beta_near hirr (cluster_labels hE he) ha (by omega)]
    have hL := F72.Rot.levelsL1_of cs hirr χ
    have hne : a ≠ d := by rintro rfl; omega
    have hc : Compat χ a d := by
      obtain ⟨i, _, hi⟩ := (at_first_column hL (column_data (χ := χ) hirr ha).1 (column_data (χ := χ) hirr ha).2).2 h1
      obtain ⟨j, _, hj⟩ := (at_last_column hL (column_data (χ := χ) hirr hda).1 (column_data (χ := χ) hirr hda).2).2 h2
      rw [hi, hj]
      exact F44.Bridge.compat_neg_neg cs hirr χ (fun hij => hne (by rw [hi, hj, hij]))
    have h4 := delta_orth hirr ha hda (by omega) hc
    have h5 : lpt χ a - T χ (lpt χ a) = ∑ e ∈ E, y e • (lpt χ e - T χ (lpt χ e)) := by
      rw [← h3, map_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e _ => by rw [map_smul, smul_sub]
    rw [h5, map_sum, LinearMap.sum_apply, Finset.sum_eq_single_of_mem d hd] at h4
    · rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at h4
      exact (mul_eq_zero.1 h4).resolve_right (delta_pos (lpt_ne hirr hda)).ne'
    · intro e he hne
      rw [map_smul, LinearMap.smul_apply, delta_orth hirr (cluster_labels hE he) hda (by have := (column_data (χ := χ) hirr (cluster_labels hE he)).1; omega) (compat_of_mem hE he hd hne), smul_zero]

/-- The two reflections keep the joined relation. -/
theorem refl_joined [DecidableEq I] (hirr : IsIrreducible M) {s t : Finset (CPFVtx I)} (hs : s ⊆ verts (cpf cs χ)) (ht : t ⊆ verts (cpf cs χ)) :
    Joined χ (s.image (Fx χ F16.Refl.S)) (t.image (Fx χ F16.Refl.SR)) ↔ Joined χ s t := by
  have hL := F72.Rot.levelsL1_of cs hirr χ
  obtain ⟨hS1, _, hS3⟩ := F44.JvS.jvS_amb cs hirr χ
  obtain ⟨hR1, _, hR3⟩ := F44.JvSR.jvSR_amb cs hirr χ hL
  constructor
  · intro h v hv w hw
    have h1 := reflected_pair (χ := χ) hL (hR1.1.1 (ht hw)) (hS1.1.1 (hs hv)) (by rw [G_symm]; exact h _ (Finset.mem_image_of_mem _ hv) _ (Finset.mem_image_of_mem _ hw))
    rw [hS3 v (hs hv), hR3 w (ht hw), G_symm] at h1
    exact h1
  · intro h v' hv' w' hw'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hv'
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hw'
    rw [G_symm]
    exact reflected_pair (χ := χ) hL (ht hw) (hs hv) (by rw [G_symm]; exact h v hv w hw)

end Lifted

end QGFan

end ModFanSR

section ModFanT

namespace QGFan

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
open private cfacet_subset_iff cfacet_mem_cpf card_cfacet topFace_iff cluster_at_wall exists_dominant_avoiding from Library.Steps.P6lfh34a Library.Steps.P6lxr
open private col_lt_order from Library.Steps.P6bnd
open private exists_unit_simple_pairings exists_generic_pair exists_flip_rank from Library.Steps.P6lxr
open private span_of_unit_last topFace_eq_cfacet from Library.Steps.P6s5cr
open private phi_onto from Library.Steps.P6thaw

attribute [local instance] F16.CPFVtx.linearOrder P6V.rootOrder

open HXP6LKGENAux QGChain QGLink

variable {I W : Type} [Fintype I] [Group W] [Finite W] {M : CoxeterMatrix I} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

open QGFlats

theorem mem_top {Y : Submodule ℝ (I →₀ ℝ)} {s : Finset (CPFVtx I)} : s ∈ topFaces cs χ Y ↔ s ∈ XF cs χ Y ∧ s.card = Module.finrank ℝ Y := by
  unfold topFaces
  rw [Finset.mem_filter, mem_XF, and_assoc]

/-- The label at the place `j` of a face. -/
noncomputable def lab (d : ℕ) (t : Finset (CPFVtx I)) : Fin d → (I →₀ ℝ) := fun j => if h : t.card = d then (t.orderEmbOfFin h j).root else 0

theorem lab_inj {d : ℕ} {A : Finset (I →₀ ℝ)} {P : (I →₀ ℝ) → CPFVtx I} (hP : ∀ a, (P a).root = a) (h : (A.image P).card = d) :
    Function.Injective (lab d (A.image P)) ∧ Finset.univ.image (lab d (A.image P)) = A := by
  classical
  have hv : ∀ j, lab d (A.image P) j = ((A.image P).orderEmbOfFin h j).root := fun j => dite_eq_left h
  have hPi : Function.Injective P := fun a a' h => by rw [← hP a, ← hP a', h]
  have hm : ∀ j, lab d (A.image P) j ∈ A ∧ (A.image P).orderEmbOfFin h j = P (lab d (A.image P) j) := fun j => by
    obtain ⟨a, ha, he⟩ := Finset.mem_image.1 (Finset.orderEmbOfFin_mem _ h j)
    rw [hv, ← he, hP]
    exact ⟨ha, rfl⟩
  have hi : Function.Injective (lab d (A.image P)) := fun i j hij => ((A.image P).orderEmbOfFin h).injective (by rw [(hm i).2, (hm j).2, hij])
  refine ⟨hi, Finset.eq_of_subset_of_card_le (fun a ha => ?_) ?_⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ha; exact (hm i).1
  · rw [Finset.card_image_of_injective _ hi, Finset.card_fin, ← h, Finset.card_image_of_injective _ hPi]

/-- entries, columns, rows, generation. -/
theorem join_matrix (hirr : IsIrreducible M) {R0 : Set (I →₀ ℝ)} (hR0 : R0 ⊆ roots cs) : ∃ N : Finset (CPFVtx I) → Finset (CPFVtx I) → ℤ,
    (∀ s t, N s t ≠ 0 → s ∈ topFaces cs χ (flatOf M R0) ∧ t ∈ topFaces cs χ (flatOf M R0)) ∧
    (∀ s ∈ topFaces cs χ (flatOf M R0), ∀ t ∈ topFaces cs χ (flatOf M R0), (Joined χ s t → N s t = 1 ∨ N s t = -1) ∧ (¬ Joined χ s t → N s t = 0)) ∧
    (∀ t r, r.card + 1 = Module.finrank ℝ (flatOf M R0) → D (verts (cpf cs χ)) (fun s => N s t) r = 0) ∧
    (∀ s r, r.card + 1 = Module.finrank ℝ (flatOf M R0) → D (verts (cpf cs χ)) (fun t => N s t) r = 0) ∧
    (∀ s ∈ topFaces cs χ (flatOf M R0), ∀ t ∈ topFaces cs χ (flatOf M R0), t.image (Rx χ) ∈ topFaces cs χ (flatOf M R0) ∧
      N (t.image (Rx χ)) s = (-1) ^ Module.finrank ℝ (flatOf M R0) * P6THAW.vsign (Rx χ) t * N s t) ∧
        (∀ s ∈ topFaces cs χ (flatOf M R0), ∀ t ∈ topFaces cs χ (flatOf M R0), s.image (Fx χ F16.Refl.S) ∈ topFaces cs χ (flatOf M R0) ∧ t.image (Fx χ F16.Refl.SR) ∈ topFaces cs χ (flatOf M R0) ∧
          N (s.image (Fx χ F16.Refl.S)) (t.image (Fx χ F16.Refl.SR)) =
            (-1) ^ Module.finrank ℝ (flatOf M R0) * (P6THAW.vsign (Fx χ F16.Refl.S) s * P6THAW.vsign (Fx χ F16.Refl.SR) t * N s t)) ∧
        (∀ u : W, (∀ v ∈ flatOf M R0, σ u v ∈ flatOf M R0) → ∀ s ∈ topFaces cs χ (flatOf M R0), ∀ t ∈ topFaces cs χ (flatOf M R0), s.image (act cs u) ∈ topFaces cs χ (flatOf M R0) ∧ t.image (act cs u) ∈ topFaces cs χ (flatOf M R0) ∧
          N (s.image (act cs u)) (t.image (act cs u)) = P6THAW.vsign (act cs u) s * P6THAW.vsign (act cs u) t * N s t) ∧
    (∀ c : Finset (CPFVtx I) → ℤ, (∀ s, c s ≠ 0 → s ∈ topFaces cs χ (flatOf M R0)) → (∀ r, r.card + 1 = Module.finrank ℝ (flatOf M R0) → D (verts (cpf cs χ)) c r = 0) →
      ∃ φ : Finset (CPFVtx I) → ℤ, ∀ s, c s = ∑ t ∈ topFaces cs χ (flatOf M R0), N s t * φ t) := by
  classical
  set Y := flatOf M R0 with hY
  set d := Module.finrank ℝ Y with hd
  let F := topFaces cs χ Y
  have hla : ∀ {C}, C ∈ clusters χ → ∀ a ∈ C, a ∈ aPos cs := fun hC a ha => cluster_labels hC ha
  have hmem : ∀ {s}, s ∈ F ↔ s ∈ XF cs χ Y ∧ s.card = d := mem_top
  -- a representation of each face
  have hrep : ∀ t : Finset (CPFVtx I), ∃ (E : Finset (I →₀ ℝ)) (u : W) (y x : (I →₀ ℝ) → (I →₀ ℝ) → ℝ), t ∈ F → E ∈ clusters χ ∧ t.image CPFVtx.root ⊆ E ∧
      cfacet χ (t.image CPFVtx.root) u = t ∧ (∀ a ∈ aPos cs, IsH χ E a (∑ d ∈ E, y a d • lpt χ d)) ∧ (∀ b ∈ aPos cs, IsG χ E b (∑ i ∈ E, x b i • lpt χ i)) := by
    intro t
    by_cases ht : t ∈ F
    · obtain ⟨u, ⟨E, hE, hBE⟩, he⟩ := face_rep (mem_XF.1 (hmem.1 ht).1).1
      obtain ⟨y, hy⟩ := exists_col (cs := cs) hirr hE
      choose! g hg _ using fun (b : I →₀ ℝ) (hb : b ∈ aPos cs) => exists_isG hirr hE hb
      choose x hx using fun b : I →₀ ℝ => expand (cs := cs) (χ := χ) hirr hE (g b)
      exact ⟨E, u, y, x, fun _ => ⟨hE, hBE, he, hy, fun b hb => by rw [← hx]; exact hg b hb⟩⟩
    · exact ⟨∅, 1, fun _ _ => 0, fun _ _ => 0, fun h => (ht h).elim⟩
  choose EE uu yy xx hrep using hrep
  have hBd : ∀ t ∈ F, (t.image CPFVtx.root).card = d := fun t ht => by
    have := card_cfacet (χ := χ) (t.image CPFVtx.root) (uu t)
    rw [(hrep t ht).2.2.1, (hmem.1 ht).2] at this
    exact this.symm
  have hBY : ∀ t ∈ F, ∀ b ∈ t.image CPFVtx.root, σ (uu t) (lpt χ b) ∈ Y := fun t ht b hb => by
    have : vtx χ (uu t) b ∈ t := by
      have h1 := Finset.mem_image_of_mem (vtx χ (uu t)) hb
      rwa [show (t.image CPFVtx.root).image (vtx χ (uu t)) = t from (hrep t ht).2.2.1] at h1
    exact (mem_XF.1 (hmem.1 ht).1).2 _ this
  have hpin : ∀ (z : W) (v : I →₀ ℝ), σ z⁻¹ (σ z v) = v := fun z v => F16.Glue.geometricRepresentation_inv_apply_apply cs _ _
  let P : Finset (CPFVtx I) → (I →₀ ℝ) → CPFVtx I := fun t a => ⟨a, σ (uu t) (∑ e ∈ EE t, yy t a e • lpt χ e)⟩
  let P' : Finset (CPFVtx I) → (I →₀ ℝ) → CPFVtx I := fun s b => ⟨b, σ (uu s) (∑ i ∈ EE s, xx s b i • lpt χ i)⟩
  let mc : Finset (CPFVtx I) → CPFVtx I → Fin d → ℝ := fun t v j => csg χ v.root (lab d t j) * yy t v.root (lab d t j)
  let mr : Finset (CPFVtx I) → CPFVtx I → Fin d → ℝ := fun s w i => csg (op χ) w.root (lab d s i) * xx s w.root (lab d s i)
  let N : Finset (CPFVtx I) → Finset (CPFVtx I) → ℤ := fun s t => if (s ∈ F ∧ t ∈ F) ∧ Joined χ s t then ((SignType.sign (DT d s (mc t)) : SignType) : ℤ) else 0
  have ck : ∀ t ∈ F, ∀ s, (s ∈ F ∧ Joined χ s t) ↔ ∃ A, Good χ (EE t) (t.image CPFVtx.root) (yy t) A ∧ s = A.image (P t) := by
    intro t ht s
    obtain ⟨h1, h2, h3, h4, _⟩ := hrep t ht
    have := col_key hirr h1 h4 h2 (hBY t ht) (hBd t ht) s
    rw [h3] at this
    rw [hmem]
    exact this
  have rk : ∀ s ∈ F, ∀ t, (t ∈ F ∧ Joined χ s t) ↔ ∃ B, Good (op χ) (EE s) (s.image CPFVtx.root) (xx s) B ∧ t = B.image (P' s) := by
    intro s hs t
    obtain ⟨h1, h2, h3, _, h5⟩ := hrep s hs
    have := row_key hirr h1 h5 h2 (hBY s hs) (hBd s hs) t
    rw [h3] at this
    rw [hmem]
    exact this
  -- the labels of a face, as an image
  have labB : ∀ t ∈ F, Function.Injective (lab d t) ∧ Finset.univ.image (lab d t) = t.image CPFVtx.root := by
    intro t ht
    have h1 : (t.image CPFVtx.root).image (vtx χ (uu t)) = t := (hrep t ht).2.2.1
    have h2 := lab_inj (d := d) (A := t.image CPFVtx.root) (P := vtx χ (uu t)) (fun _ => rfl) (by rw [h1]; exact (hmem.1 ht).2)
    rwa [h1] at h2
  have DTlab : ∀ s ∈ F, ∀ f : (I →₀ ℝ) → Fin d → ℝ, DT d s (fun v => f v.root) = Matrix.det (Matrix.of fun i => f (lab d s i)) := by
    intro s hs f
    unfold DT
    rw [dite_eq_left (hmem.1 hs).2]
    congr 1
    ext i j
    simp only [Matrix.of_apply, lab, dite_eq_left (hmem.1 hs).2]
  have symm : ∀ s ∈ F, ∀ t ∈ F, Joined χ s t → SignType.sign (DT d s (mc t)) = SignType.sign (DT d t (mr s)) := by
    intro s hs t ht hj
    obtain ⟨s1, s2, s3, _, s5⟩ := hrep s hs
    obtain ⟨t1, t2, t3, t4, _⟩ := hrep t ht
    obtain ⟨ρ, hρ⟩ := HXP6S3Aux.partner_exists hirr s1 t1
    obtain ⟨A, ⟨_, _, hA0⟩, hAe⟩ := (ck t ht s).1 ⟨hs, hj⟩
    obtain ⟨B, ⟨_, _, hB0⟩, hBe⟩ := (rk s hs t).1 ⟨ht, hj⟩
    have hAr : s.image CPFVtx.root = A := by rw [hAe, Finset.image_image]; exact (Finset.image_congr fun a _ => rfl).trans Finset.image_id
    have hBr : t.image CPFVtx.root = B := by rw [hBe, Finset.image_image]; exact (Finset.image_congr fun a _ => rfl).trans Finset.image_id
    have hai : ∀ i, lab d s i ∈ s.image CPFVtx.root := fun i => (labB s hs).2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hbj : ∀ i, lab d t i ∈ t.image CPFVtx.root := fun i => (labB t ht).2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have key := minor_symm hirr s1 t1 hρ t4 s5 (lab d s) (lab d t) (labB s hs).1 (labB t ht).1 (fun i => s2 (hai i)) (fun j => t2 (hbj j))
      (fun i e he hn => hA0 _ (hAr ▸ hai i) e he fun h => by
        rw [← (labB t ht).2] at h
        obtain ⟨j, _, hj⟩ := Finset.mem_image.1 h
        exact hn j hj)
      (fun j e he hn => hB0 _ (hBr ▸ hbj j) e he fun h => by
        rw [← (labB s hs).2] at h
        obtain ⟨i, _, hi⟩ := Finset.mem_image.1 h
        exact hn i hi)
    rw [DTlab s hs fun a j => csg χ a (lab d t j) * yy t a (lab d t j), DTlab t ht fun b i => csg (op χ) b (lab d s i) * xx s b (lab d s i), key]
    congr 2
    ext j i
    simp only [Matrix.of_apply]
    rw [csg_op hirr (hla t1 _ (t2 (hbj j))) (hla s1 _ (s2 (hai i)))]
  have hsub : ∀ s ∈ F, s ⊆ verts (cpf cs χ) := fun s hs => XF_verts (hmem.1 hs).1
  -- the values
  have hN1 : ∀ s ∈ F, ∀ t ∈ F, Joined χ s t → N s t = 1 ∨ N s t = -1 := by
    intro s hs t ht hj
    obtain ⟨t1, t2, t3, t4, _⟩ := hrep t ht
    obtain ⟨A, hA, hAe⟩ := (ck t ht s).1 ⟨hs, hj⟩
    have h1 := minor_ne hirr t1 t4 (lab d t) (labB t ht).2 (P t) (fun _ => rfl) hA (hBd t ht)
    rw [← hAe] at h1
    change DT d s (mc t) ≠ 0 at h1
    have h2 : N s t = ((SignType.sign (DT d s (mc t)) : SignType) : ℤ) := ite_eq_left ⟨⟨hs, ht⟩, hj⟩
    rw [h2]
    rcases lt_or_gt_of_ne h1 with h | h
    · right; rw [sign_neg h]; rfl
    · left; rw [sign_pos h]; rfl
  have hN0 : ∀ s t, N s t ≠ 0 → (s ∈ F ∧ t ∈ F) ∧ Joined χ s t := fun s t h => by by_contra hn; exact h (ite_eq_right hn)
  -- the columns
  have hcol : ∀ t r, r.card + 1 = d → D (verts (cpf cs χ)) (fun s => N s t) r = 0 := by
    intro t r hr
    by_cases ht : t ∈ F
    · obtain ⟨t1, t2, t3, t4, _⟩ := hrep t ht
      have gen : ∀ d' : ℕ, d' = d → ∀ n, d' = n + 1 → r.card = n → D (verts (cpf cs χ)) (fun s => N s t) r = 0 := by
        rintro d' rfl n hn hrn
        have key := col_cycle (n := n) hirr t1 t4 t2 (fun j => lab d t (Fin.cast hn.symm j)) (fun i j h => Fin.cast_injective _ ((labB t ht).1 h)) (by
          rw [← (labB t ht).2]
          ext a
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨j, h⟩ => ⟨_, h⟩, fun ⟨j, h⟩ => ⟨Fin.cast hn j, h⟩⟩) (P t) (fun _ => rfl) (verts (cpf cs χ)) (fun A hA a ha => hsub _ ((ck t ht _).2 ⟨A, hA, rfl⟩).1 (Finset.mem_image_of_mem _ ha))
          (fun s => N s t) (fun A hA => by
            obtain ⟨u1, u2⟩ := (ck t ht _).2 ⟨A, hA, rfl⟩
            have h2 : N (A.image (P t)) t = ((SignType.sign (DT d (A.image (P t)) (mc t)) : SignType) : ℤ) := ite_eq_left ⟨⟨u1, ht⟩, u2⟩
            change N (A.image (P t)) t = _
            rw [h2]
            congr 2
            unfold DT
            have c1 := (hmem.1 u1).2
            rw [dite_eq_left c1, dite_eq_left (c1.trans hn)]
            rw [← Matrix.det_submatrix_equiv_self (finCongr hn.symm)]
            rfl) (fun s hs => by
            obtain ⟨⟨u1, _⟩, u2⟩ := hN0 s t hs
            exact (ck t ht s).1 ⟨u1, u2⟩)
        exact key r hrn
      exact gen d rfl r.card hr.symm rfl
    · exact Finset.sum_eq_zero fun v _ => by
        have : N (insert v r) t = 0 := by by_contra h; exact ht (hN0 _ _ h).1.2
        exact (congrArg (_ * ·) this).trans (mul_zero _)
  -- the rows
  have hrow : ∀ s r, r.card + 1 = d → D (verts (cpf cs χ)) (fun t => N s t) r = 0 := by
    intro s r hr
    by_cases hs : s ∈ F
    · obtain ⟨s1, s2, s3, _, s5⟩ := hrep s hs
      have s1' : EE s ∈ clusters (op χ) := by rw [clusters_op hirr]; exact s1
      have s5' : ∀ b ∈ aPos cs, IsH (op χ) (EE s) b (∑ i ∈ EE s, xx s b i • lpt (op χ) i) := by
        intro b hb
        have h1 := (isG_op hirr (cluster_labels s1) hb).1 (s5 b hb)
        rw [← Finset.sum_neg_distrib] at h1
        simpa only [lpt_op, smul_neg] using h1
      have gen : ∀ d' : ℕ, d' = d → ∀ n, d' = n + 1 → r.card = n → D (verts (cpf cs χ)) (fun t => N s t) r = 0 := by
        rintro d' rfl n hn hrn
        have key := col_cycle (n := n) hirr s1' s5' s2 (fun j => lab d s (Fin.cast hn.symm j)) (fun i j h => Fin.cast_injective _ ((labB s hs).1 h)) (by
          rw [← (labB s hs).2]
          ext a
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨j, h⟩ => ⟨_, h⟩, fun ⟨j, h⟩ => ⟨Fin.cast hn j, h⟩⟩) (P' s) (fun _ => rfl) (verts (cpf cs χ)) (fun A hA a ha => hsub _ ((rk s hs _).2 ⟨A, hA, rfl⟩).1 (Finset.mem_image_of_mem _ ha))
          (fun t => N s t) (fun A hA => by
            obtain ⟨u1, u2⟩ := (rk s hs _).2 ⟨A, hA, rfl⟩
            have h2 : N s (A.image (P' s)) = ((SignType.sign (DT d s (mc (A.image (P' s)))) : SignType) : ℤ) := ite_eq_left ⟨⟨hs, u1⟩, u2⟩
            change N s (A.image (P' s)) = _
            rw [h2, symm s hs _ u1 u2]
            congr 2
            unfold DT
            have c1 := (hmem.1 u1).2
            rw [dite_eq_left c1, dite_eq_left (c1.trans hn)]
            rw [← Matrix.det_submatrix_equiv_self (finCongr hn.symm)]
            rfl) (fun t ht => by
            obtain ⟨⟨_, u1⟩, u2⟩ := hN0 s t ht
            exact (rk s hs t).1 ⟨u1, u2⟩)
        exact key r hrn
      exact gen d rfl r.card hr.symm rfl
    · exact Finset.sum_eq_zero fun v _ => by
        have : N s (insert v r) = 0 := by by_contra h; exact hs (hN0 _ _ h).1.1
        exact (congrArg (_ * ·) this).trans (mul_zero _)
  -- the rotation
  have hrot : ∀ s ∈ F, ∀ t ∈ F, t.image (Rx χ) ∈ F ∧ N (t.image (Rx χ)) s = (-1) ^ d * P6THAW.vsign (Rx χ) t * N s t := by
    intro s hs t ht
    obtain ⟨r1, r2, r3⟩ := rot_face (cs := cs) (χ := χ) hirr
    have hinj : Set.InjOn (Rx χ) t := r2.mono (hsub t ht)
    obtain ⟨t1, t2⟩ := mem_XF.1 (hmem.1 ht).1
    have hRt : t.image (Rx χ) ∈ F := hmem.2 ⟨mem_XF.2 ⟨r3 t t1, fun v hv => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
      rw [r1 w (hsub t ht hw)]
      exact Y.smul_mem _ (t2 w hw)⟩, by rw [Finset.card_image_of_injOn hinj]; exact (hmem.1 ht).2⟩
    refine ⟨hRt, ?_⟩
    have hj := rot_joined (cs := cs) (χ := χ) hirr (hsub s hs) (hsub t ht)
    by_cases h : Joined χ s t
    · have e1 : N (t.image (Rx χ)) s = ((SignType.sign (DT d (t.image (Rx χ)) (mc s)) : SignType) : ℤ) := ite_eq_left ⟨⟨hRt, hs⟩, hj.2 h⟩
      have e2 : N s t = ((SignType.sign (DT d s (mc t)) : SignType) : ℤ) := ite_eq_left ⟨⟨hs, ht⟩, h⟩
      obtain ⟨s1, s2, s3, s4, s5⟩ := hrep s hs
      have hai : ∀ i, lab d s i ∈ EE s := fun i => s2 ((labB s hs).2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have e3 : DT d t (fun w => mc s (Rx χ w)) = (-1) ^ d * DT d t (mr s) := by
        unfold DT
        rw [dite_eq_left (hmem.1 ht).2, dite_eq_left (hmem.1 ht).2]
        have : (Matrix.of fun i => mc s (Rx χ (t.orderEmbOfFin (hmem.1 ht).2 i))) = -(Matrix.of fun i => mr s (t.orderEmbOfFin (hmem.1 ht).2 i)) := by
          ext i j
          have hw : t.orderEmbOfFin (hmem.1 ht).2 i ∈ t := Finset.orderEmbOfFin_mem _ _ _
          have hwa := ((F44.Vert.mem_verts_cpf cs χ _).mp (hsub t ht hw)).1
          rw [Matrix.neg_apply]
          change csg χ (Rphi χ (t.orderEmbOfFin (hmem.1 ht).2 i).root) (lab d s j) * yy s (Rphi χ (t.orderEmbOfFin (hmem.1 ht).2 i).root) (lab d s j) =
            -(csg (op χ) (t.orderEmbOfFin (hmem.1 ht).2 i).root (lab d s j) * xx s (t.orderEmbOfFin (hmem.1 ht).2 i).root (lab d s j))
          rw [rot_entry hirr s1 s4 s5 hwa (hai j), csg_op hirr hwa (hla s1 _ (hai j))]
        rw [this, Matrix.det_neg, Fintype.card_fin]
      rw [e1, e2, symm s hs t ht h, DT_image (Rx χ) (mc s) (hmem.1 ht).2 hinj, e3, ← vsign_eq]
      have h5 : P6THAW.vsign (Rx χ) t = 1 ∨ P6THAW.vsign (Rx χ) t = -1 := neg_one_pow_eq_or ℤ _
      have h6 : ((-1 : ℝ) ^ d = 1 ∧ (-1 : ℤ) ^ d = 1) ∨ ((-1 : ℝ) ^ d = -1 ∧ (-1 : ℤ) ^ d = -1) := by
        rcases Nat.even_or_odd d with h | h
        · exact Or.inl ⟨h.neg_one_pow, h.neg_one_pow⟩
        · exact Or.inr ⟨h.neg_one_pow, h.neg_one_pow⟩
      rcases h5 with h5 | h5 <;> rcases h6 with ⟨h6, h7⟩ | ⟨h6, h7⟩ <;> rw [h5, h6, h7] <;> simp [Left.sign_neg]
    · have e1 : N (t.image (Rx χ)) s = 0 := ite_eq_right fun hh => h (hj.1 hh.2)
      have e2 : N s t = 0 := ite_eq_right fun hh => h hh.2
      rw [e1, e2, mul_zero]
  -- coordinates in the points of a face
  have hind : ∀ t ∈ F, ∀ c c' : CPFVtx I → ℝ, ∑ w ∈ t, c w • w.pt = ∑ w ∈ t, c' w • w.pt → ∀ w ∈ t, c w = c' w := by
    intro t ht c c' h
    obtain ⟨t1, t2, t3, _, _⟩ := hrep t ht
    have hinj : Function.Injective (vtx χ (uu t)) := fun a b h => congrArg CPFVtx.root h
    have hs : ∀ c : CPFVtx I → ℝ, ∑ w ∈ t, c w • w.pt = ∑ a ∈ t.image CPFVtx.root, c (vtx χ (uu t) a) • σ (uu t) (lpt χ a) := fun c => by
      conv_lhs => rw [show t = (t.image CPFVtx.root).image (vtx χ (uu t)) from t3.symm]
      rw [Finset.sum_image fun a _ b _ h => hinj h]
      rfl
    rw [hs, hs] at h
    have h2 : ∑ a ∈ EE t, (if a ∈ t.image CPFVtx.root then c (vtx χ (uu t) a) else 0) • lpt χ a = ∑ a ∈ EE t, (if a ∈ t.image CPFVtx.root then c' (vtx χ (uu t) a) else 0) • lpt χ a := by
      have h3 := congrArg (σ (uu t)⁻¹) h
      rw [map_sum, map_sum] at h3
      rw [← Finset.sum_subset t2 fun a _ ha => by rw [ite_eq_right ha, zero_smul], ← Finset.sum_subset t2 fun a _ ha => by rw [ite_eq_right ha, zero_smul]]
      refine Eq.trans (Finset.sum_congr rfl fun a ha => ?_) (h3.trans (Finset.sum_congr rfl fun a ha => ?_))
      · rw [map_smul, hpin, ite_eq_left ha]
      · rw [map_smul, hpin, ite_eq_left ha]
    intro w hw
    have hwr : w.root ∈ t.image CPFVtx.root := Finset.mem_image_of_mem _ hw
    have h3 := expand_uniq hirr t1 h2 _ (t2 hwr)
    rw [ite_eq_left hwr, ite_eq_left hwr] at h3
    have h4 : vtx χ (uu t) w.root = w := by
      have : w ∈ cfacet χ (t.image CPFVtx.root) (uu t) := by rw [t3]; exact hw
      obtain ⟨a, _, ha⟩ := Finset.mem_image.1 this
      rw [← ha]; rfl
    rwa [h4] at h3
  have hcoord : ∀ t ∈ F, ∀ s ∈ F, Joined χ s t → ∀ v ∈ s, v.pt = ∑ w ∈ t, yy t v.root w.root • w.pt := by
    intro t ht s hs hj v hv
    obtain ⟨t1, t2, t3, _, _⟩ := hrep t ht
    obtain ⟨A, ⟨_, _, hA0⟩, hAe⟩ := (ck t ht s).1 ⟨hs, hj⟩
    rw [hAe] at hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
    have hinj : Function.Injective (vtx χ (uu t)) := fun a b h => congrArg CPFVtx.root h
    change σ (uu t) (∑ e ∈ EE t, yy t a e • lpt χ e) = ∑ w ∈ t, yy t a w.root • w.pt
    have hf : ∀ f : (I →₀ ℝ) → ℝ, ∑ w ∈ t, f w.root • w.pt = ∑ b ∈ t.image CPFVtx.root, f b • σ (uu t) (lpt χ b) := fun f => by
      conv_lhs => rw [show t = (t.image CPFVtx.root).image (vtx χ (uu t)) from t3.symm]
      rw [Finset.sum_image fun a _ b _ h => hinj h]
      rfl
    rw [hf fun b => yy t a b, ← Finset.sum_subset t2 fun e he hn => by rw [hA0 a ha e he hn, zero_smul], map_sum]
    exact Finset.sum_congr rfl fun e _ => map_smul _ _ _
  -- a general symmetry
  have hsymm : ∀ (g g' : CPFVtx I → CPFVtx I) (e e' : CPFVtx I → ℝ) (u : W) (kap : ℝ) (kap' : ℤ), (kap = 1 ∧ kap' = 1 ∨ kap = -1 ∧ kap' = -1) →
      ∀ s ∈ F, ∀ t ∈ F, s.image g ∈ F → t.image g' ∈ F → (Joined χ (s.image g) (t.image g') ↔ Joined χ s t) → Set.InjOn g s → Set.InjOn g' t →
      (∀ v ∈ s, (g v).pt = e v • σ u v.pt) → (∀ w ∈ t, (g' w).pt = e' w • σ u w.pt ∧ e' w * e' w = 1) →
      (∀ v ∈ s, ∀ w ∈ t, yy t v.root w.root ≠ 0 → csg χ (g v).root (g' w).root * (e v * e' w) = kap * csg χ v.root w.root) →
      N (s.image g) (t.image g') = kap' ^ d * (P6THAW.vsign g s * P6THAW.vsign g' t * N s t) := by
    intro g g' e e' u kap kap' hkap s hs t ht hs' ht' hjj hg hg' hgp hgp' hent
    by_cases h : Joined χ s t
    swap
    · have e1 : N (s.image g) (t.image g') = 0 := ite_eq_right fun hh => h (hjj.1 hh.2)
      have e2 : N s t = 0 := ite_eq_right fun hh => h hh.2
      rw [e1, e2, mul_zero, mul_zero]
    have e1 : N (s.image g) (t.image g') = ((SignType.sign (DT d (s.image g) (mc (t.image g'))) : SignType) : ℤ) := ite_eq_left ⟨⟨hs', ht'⟩, hjj.2 h⟩
    have e2 : N s t = ((SignType.sign (DT d s (mc t)) : SignType) : ℤ) := ite_eq_left ⟨⟨hs, ht⟩, h⟩
    let t' := t.image g'
    have sc := (hmem.1 hs).2
    have tc := (hmem.1 ht).2
    have tc' : t'.card = d := (hmem.1 ht').2
    -- the coordinates
    have hyy : ∀ v ∈ s, ∀ w ∈ t, yy t' (g v).root (g' w).root = e v * e' w * yy t v.root w.root := by
      intro v hv w hw
      have h1 := hcoord t' ht' _ hs' (hjj.2 h) (g v) (Finset.mem_image_of_mem _ hv)
      rw [Finset.sum_image hg', hgp v hv, hcoord t ht s hs h v hv] at h1
      have h2 := congrArg (σ u⁻¹) h1
      rw [map_smul, hpin, map_sum, Finset.smul_sum] at h2
      have h3 := hind t ht (fun w => e v * yy t v.root w.root) (fun w => yy t' (g v).root (g' w).root * e' w) (by
        refine Eq.trans (Finset.sum_congr rfl fun w _ => (smul_smul _ _ _).symm) (h2.trans (Finset.sum_congr rfl fun w hw => ?_))
        rw [(hgp' w hw).1, map_smul, map_smul, hpin, smul_smul]) w hw
      calc yy t' (g v).root (g' w).root = yy t' (g v).root (g' w).root * e' w * e' w := by rw [mul_assoc, (hgp' w hw).2, mul_one]
        _ = _ := by rw [← h3]; ring
    let Kt : CPFVtx I → CPFVtx I → ℝ := fun v w => csg χ v.root w.root * yy t v.root w.root
    let Kt' : CPFVtx I → CPFVtx I → ℝ := fun v w => csg χ v.root w.root * yy t' v.root w.root
    have hKK : ∀ v ∈ s, ∀ w ∈ t, Kt' (g v) (g' w) = kap * Kt v w := by
      intro v hv w hw
      change csg χ (g v).root (g' w).root * yy t' (g v).root (g' w).root = kap * (csg χ v.root w.root * yy t v.root w.root)
      rw [hyy v hv w hw]
      by_cases h0 : yy t v.root w.root = 0
      · rw [h0]; ring
      · have := hent v hv w hw h0
        linear_combination (yy t v.root w.root) * this
    have lt : ∀ j, lab d t j = (t.orderEmbOfFin tc j).root := fun j => dite_eq_left tc
    have lt' : ∀ j, lab d t' j = (t'.orderEmbOfFin tc' j).root := fun j => dite_eq_left tc'
    have k1 : DT d s (fun v => mc t' (g v)) = DT d t' (fun w i => Kt' (g (s.orderEmbOfFin sc i)) w) := by
      unfold DT
      rw [dite_eq_left sc, dite_eq_left tc', ← Matrix.det_transpose]
      congr 1
      ext i j
      simp only [Matrix.transpose_apply, Matrix.of_apply, mc, Kt', lt']
    have k2 : DT d t (fun w i => Kt' (g (s.orderEmbOfFin sc i)) (g' w)) = kap ^ d * DT d s (mc t) := by
      unfold DT
      rw [dite_eq_left sc, dite_eq_left tc, ← Matrix.det_transpose]
      have : Matrix.transpose (Matrix.of fun i => (fun w i => Kt' (g (s.orderEmbOfFin sc i)) (g' w)) (t.orderEmbOfFin tc i)) = kap • (Matrix.of fun i => mc t (s.orderEmbOfFin sc i)) := by
        ext i j
        simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
        rw [hKK _ (Finset.orderEmbOfFin_mem _ _ _) _ (Finset.orderEmbOfFin_mem _ _ _)]
        simp only [mc, Kt, lt]
      rw [this, Matrix.det_smul, Fintype.card_fin]
    have k3 : DT d (s.image g) (mc t') = ((P6THAW.vsign g s : ℤ) : ℝ) * (((P6THAW.vsign g' t : ℤ) : ℝ) * (kap ^ d * DT d s (mc t))) := by
      rw [DT_image g (mc t') sc hg, k1, DT_image g' _ tc hg', k2, ← vsign_eq, ← vsign_eq]
    rw [e1, e2, k3]
    have h5 : P6THAW.vsign g s = 1 ∨ P6THAW.vsign g s = -1 := neg_one_pow_eq_or ℤ _
    have h5' : P6THAW.vsign g' t = 1 ∨ P6THAW.vsign g' t = -1 := neg_one_pow_eq_or ℤ _
    have h6 : (kap ^ d = 1 ∧ kap' ^ d = 1) ∨ (kap ^ d = -1 ∧ kap' ^ d = -1) := by
      rcases hkap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨one_pow _, one_pow _⟩
      · rcases Nat.even_or_odd d with h | h
        · exact Or.inl ⟨h.neg_one_pow, h.neg_one_pow⟩
        · exact Or.inr ⟨h.neg_one_pow, h.neg_one_pow⟩
    rcases h5 with h5 | h5 <;> rcases h5' with h5' | h5' <;> rcases h6 with ⟨h6, h7⟩ | ⟨h6, h7⟩ <;> rw [h5, h5', h6, h7] <;> simp [Left.sign_neg]
  have himg : ∀ (g : CPFVtx I → CPFVtx I) (s : Finset (CPFVtx I)), s ∈ F → s.image g ∈ cpf cs χ → Set.InjOn g s → (∀ v ∈ s, (g v).pt ∈ Y) → s.image g ∈ F := by
    intro g s hs h1 h2 h3
    refine hmem.2 ⟨mem_XF.2 ⟨h1, fun v hv => ?_⟩, by rw [Finset.card_image_of_injOn h2]; exact (hmem.1 hs).2⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
    exact h3 w hw
  have hact : ∀ u : W, (∀ v ∈ Y, σ u v ∈ Y) → ∀ s ∈ F, ∀ t ∈ F, s.image (act cs u) ∈ F ∧ t.image (act cs u) ∈ F ∧
      N (s.image (act cs u)) (t.image (act cs u)) = P6THAW.vsign (act cs u) s * P6THAW.vsign (act cs u) t * N s t := by
    intro u hu s hs t ht
    have hinj : ∀ s : Finset (CPFVtx I), Set.InjOn (act cs u) s := by
      intro s v _ w _ h
      have h1 : v.root = w.root := show (act cs u v).root = (act cs u w).root from congrArg CPFVtx.root h
      have h2 := congrArg (σ u⁻¹) (show (act cs u v).pt = (act cs u w).pt from congrArg CPFVtx.pt h)
      change σ u⁻¹ (σ u v.pt) = σ u⁻¹ (σ u w.pt) at h2
      rw [hpin, hpin] at h2
      cases v; cases w
      simp only at h1 h2
      rw [h1, h2]
    have him : ∀ s ∈ F, s.image (act cs u) ∈ F := fun s hs => himg _ s hs (by
      have h1 : (s.image CPFVtx.root).image (vtx χ (uu s)) = s := (hrep s hs).2.2.1
      have h2 : s.image (act cs u) = cfacet χ (s.image CPFVtx.root) (u * uu s) := by
        conv_lhs => rw [← h1]
        rw [Finset.image_image]
        refine Finset.image_congr fun a _ => ?_
        exact congrArg (CPFVtx.mk a) (F16.Glue.geometricRepresentation_mul_apply cs u (uu s) _).symm
      rw [h2]
      exact cfacet_mem_cpf ((CpfApi.gammaC_isComplex cs χ).2 _ (cluster_iff_full_face.mp (hrep s hs).1).1 _ (hrep s hs).2.1) _) (hinj s) fun v hv => hu _ ((mem_XF.1 (hmem.1 hs).1).2 v hv)
    refine ⟨him s hs, him t ht, ?_⟩
    have key := hsymm (act cs u) (act cs u) (fun _ => 1) (fun _ => 1) u 1 1 (Or.inl ⟨rfl, rfl⟩) s hs t ht (him s hs) (him t ht) (by
      constructor
      · intro h v hv w hw
        have := h _ (Finset.mem_image_of_mem _ hv) _ (Finset.mem_image_of_mem _ hw)
        exact (F16.Glue.geometricForm_geometricRepresentation cs u _ _).symm.trans this
      · intro h v' hv' w' hw'
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hv'
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hw'
        exact (F16.Glue.geometricForm_geometricRepresentation cs u _ _).trans (h v hv w hw)) (hinj s) (hinj t) (fun v _ => (one_smul _ _).symm) (fun w _ => ⟨(one_smul _ _).symm, one_mul _⟩)
      (fun v _ w _ _ => by rw [mul_one, mul_one, one_mul]; rfl)
    rw [key, one_pow, one_mul]
  have hrefl : ∀ s ∈ F, ∀ t ∈ F, s.image (Fx χ F16.Refl.S) ∈ F ∧ t.image (Fx χ F16.Refl.SR) ∈ F ∧
      N (s.image (Fx χ F16.Refl.S)) (t.image (Fx χ F16.Refl.SR)) = (-1) ^ d * (P6THAW.vsign (Fx χ F16.Refl.S) s * P6THAW.vsign (Fx χ F16.Refl.SR) t * N s t) := by
    intro s hs t ht
    have hL := F72.Rot.levelsL1_of cs hirr χ
    obtain ⟨hS1, _, _⟩ := F44.JvS.jvS_amb cs hirr χ
    obtain ⟨hR1, _, _⟩ := F44.JvSR.jvSR_amb cs hirr χ hL
    have iS : Set.InjOn (Fx χ F16.Refl.S) s := hS1.1.2.1.mono (hsub s hs)
    have iR : Set.InjOn (Fx χ F16.Refl.SR) t := hR1.1.2.1.mono (hsub t ht)
    have hs' := himg _ s hs ((hS1.2 _ (hsub s hs)).1 (mem_XF.1 (hmem.1 hs).1).1) iS fun v hv => by
      rw [(refl_vertex hirr (hsub s hs hv)).1.1]; exact Y.smul_mem _ ((mem_XF.1 (hmem.1 hs).1).2 v hv)
    have ht' := himg _ t ht ((hR1.2 _ (hsub t ht)).1 (mem_XF.1 (hmem.1 ht).1).1) iR fun v hv => by
      rw [(refl_vertex hirr (hsub t ht hv)).2.1]; exact Y.smul_mem _ ((mem_XF.1 (hmem.1 ht).1).2 v hv)
    obtain ⟨t1, t2, _, t4, _⟩ := hrep t ht
    refine ⟨hs', ht', hsymm _ _ (fun v => if col χ v.root = 0 then 1 else -1) (fun w => if col χ w.root = χ.order + 1 then 1 else -1) 1 (-1) (-1) (Or.inr ⟨rfl, rfl⟩) s hs t ht hs' ht'
      (refl_joined hirr (hsub s hs) (hsub t ht)) iS iR (fun v hv => ?_) (fun w hw => ⟨?_, ?_⟩) (fun v hv w hw h0 => ?_)⟩
    · rw [F16.Glue.geometricRepresentation_one_apply]; exact (refl_vertex hirr (hsub s hs hv)).1.1
    · rw [F16.Glue.geometricRepresentation_one_apply]; exact (refl_vertex hirr (hsub t ht hw)).2.1
    · split <;> norm_num
    · have hva := ((F44.Vert.mem_verts_cpf cs χ v).mp (hsub s hs hv)).1
      have hwE : w.root ∈ EE t := t2 (Finset.mem_image_of_mem _ hw)
      have hvc := (column_data (χ := χ) hirr hva).1
      have hwc := (column_data (χ := χ) hirr (hla t1 _ hwE)).1
      have hz := col_near_zero hirr t1 hva hwE (t4 _ hva)
      unfold csg
      rw [(refl_vertex hirr (hsub s hs hv)).1.2, (refl_vertex hirr (hsub t ht hw)).2.2]
      by_cases c1 : col χ v.root = 0
      · by_cases c2 : col χ w.root = χ.order + 1
        · exact (h0 (hz (Or.inr ⟨c1, c2⟩))).elim
        · simp only [ite_eq_left c1, ite_eq_right c2]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]; norm_num
      · by_cases c2 : col χ w.root = χ.order + 1
        · simp only [ite_eq_right c1, ite_eq_left c2]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]; norm_num
        · simp only [ite_eq_right c1, ite_eq_right c2]
          rcases lt_trichotomy (col χ v.root) (col χ w.root + 1) with h | h | h
          · rw [ite_eq_left (by omega), ite_eq_right (by omega)]; norm_num
          · exact (h0 (hz (Or.inl h))).elim
          · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; norm_num
  refine ⟨N, fun s t h => (hN0 s t h).1, fun s hs t ht => ⟨hN1 s hs t ht, fun hj => by by_contra h; exact hj (hN0 s t h).2⟩, hcol, hrow, hrot, hrefl, hact, fun c hsup hc => ?_⟩
  obtain ⟨T, k, Z, h1, h2⟩ := gen_sel hirr hR0 (fun t s => N s t) (fun t ht htd E hE y hy u B hBE he => by
    have htF : t ∈ F := hmem.2 ⟨ht, htd⟩
    have hBc : B.card = d := by rw [he, card_cfacet] at htd; exact htd
    have hBYt : ∀ b ∈ B, σ u (lpt χ b) ∈ Y := fun b hb => (mem_XF.1 ht).2 (vtx χ u b) (he ▸ Finset.mem_image_of_mem _ hb)
    have key := col_key hirr hE hy hBE hBYt hBc
    rw [← he] at key
    refine ⟨fun s hs => ?_, fun A a1 a2 a3 => ?_, fun r hr => hcol t r (by rw [← hBc]; exact hr)⟩
    · obtain ⟨⟨u1, _⟩, u2⟩ := hN0 s t hs
      obtain ⟨A, ⟨g1, g2, g3⟩, g4⟩ := (key s).1 ⟨hmem.1 u1, u2⟩
      exact ⟨A, g1, g2, g3, g4⟩
    · obtain ⟨u1, u2⟩ := (key _).2 ⟨A, ⟨a1, a2, a3⟩, rfl⟩
      exact hN1 _ (hmem.2 u1) t htF u2) c (fun s hs => hmem.1 (hsup s hs)) hc
  choose! τ hτ using fun q (hq : q ∈ T) => (h1 q hq).1
  refine ⟨fun t => ∑ q ∈ T, if τ q = t then k q else 0, fun s => ?_⟩
  rw [h2]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨w1, w2⟩ := hτ q hq
  rw [Finset.sum_eq_single_of_mem (τ q) (hmem.2 w1) fun t _ hne => by rw [ite_eq_right (Ne.symm hne), mul_zero], ite_eq_left rfl, w2, mul_comm]

end Lifted

end QGFan

end ModFanT

section ModFanU

namespace QGFan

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
open private cfacet_subset_iff cfacet_mem_cpf card_cfacet topFace_iff cluster_at_wall exists_dominant_avoiding from Library.Steps.P6lfh34a Library.Steps.P6lxr
open private col_lt_order from Library.Steps.P6bnd
open private exists_unit_simple_pairings exists_generic_pair exists_flip_rank from Library.Steps.P6lxr
open private span_of_unit_last topFace_eq_cfacet from Library.Steps.P6s5cr
open private phi_onto from Library.Steps.P6thaw

attribute [local instance] F16.CPFVtx.linearOrder P6V.rootOrder

open HXP6LKGENAux QGChain QGLink

variable {I W : Type} [Fintype I] [Group W] [Finite W] {M : CoxeterMatrix I} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

open QGFlats

/-- A matrix with cycles as rows kills coboundaries. -/
theorem kill {U : Finset (CPFVtx I)} {F : Finset (Finset (CPFVtx I))} (hU : ∀ s ∈ F, s ⊆ U) {d : ℕ} (hd : ∀ s ∈ F, s.card = d) (g : Finset (CPFVtx I) → ℤ)
    (hg : ∀ t, g t ≠ 0 → t ∈ F) (hD : ∀ r, r.card + 1 = d → D U g r = 0) (ψ : Finset (CPFVtx I) → ℤ) :
    ∑ t ∈ F, g t * ∑ v ∈ t, F1.sign t v * ψ (t.erase v) = 0 := by
  classical
  let Rr := F.biUnion fun t => t.image fun v => t.erase v
  have h1 : ∑ r ∈ Rr, ψ r * D U g r = 0 := Finset.sum_eq_zero fun r hr => by
    obtain ⟨t, ht, hr⟩ := Finset.mem_biUnion.1 hr
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hr
    rw [hD _ (by rw [Finset.card_erase_add_one hv, hd t ht]), mul_zero]
  rw [← h1]
  unfold D
  simp only [Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij_ne_zero (fun q _ _ => ⟨q.1.erase q.2, q.2⟩) (fun q hq _ => ?_) (fun q hq _ q' hq' _ he => ?_) (fun q hq hne => ?_) (fun q hq _ => ?_)
  · obtain ⟨h2, h3⟩ := Finset.mem_sigma.1 hq
    exact Finset.mem_sigma.2 ⟨Finset.mem_biUnion.2 ⟨q.1, h2, Finset.mem_image_of_mem _ h3⟩, Finset.mem_sdiff.2 ⟨hU _ h2 h3, Finset.notMem_erase _ _⟩⟩
  · obtain ⟨h2, h3⟩ := Finset.mem_sigma.1 hq
    obtain ⟨h4, h5⟩ := Finset.mem_sigma.1 hq'
    obtain ⟨t, v⟩ := q
    obtain ⟨t', v'⟩ := q'
    simp only [Sigma.mk.injEq, heq_eq_eq] at he h3 h5
    obtain ⟨e1, rfl⟩ := he
    have : t = t' := by rw [← Finset.insert_erase h3, ← Finset.insert_erase h5, e1]
    rw [this]
  · obtain ⟨r, v⟩ := q
    obtain ⟨_, h3⟩ := Finset.mem_sigma.1 hq
    have hv : v ∉ r := (Finset.mem_sdiff.1 h3).2
    have hgn : g (insert v r) ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hne)
    refine ⟨⟨insert v r, v⟩, Finset.mem_sigma.2 ⟨hg _ hgn, Finset.mem_insert_self _ _⟩, ?_, ?_⟩
    · change g (insert v r) * (F1.sign (insert v r) v * ψ ((insert v r).erase v)) ≠ 0
      rw [Finset.erase_insert hv]
      intro h
      apply hne
      change ψ r * (F1.sign (insert v r) v * g (insert v r)) = 0
      rw [← h]; ring
    · simp only [Finset.erase_insert hv]
  · obtain ⟨t, v⟩ := q
    obtain ⟨_, h3⟩ := Finset.mem_sigma.1 hq
    change g t * (F1.sign t v * ψ (t.erase v)) = ψ (t.erase v) * (F1.sign (insert v (t.erase v)) v * g (insert v (t.erase v)))
    rw [Finset.insert_erase h3]
    ring

theorem dual_flat [DecidableEq I] (hirr : IsIrreducible M) {R0 : Set (I →₀ ℝ)} (hR0 : R0 ⊆ roots cs) (N : Finset (CPFVtx I) → Finset (CPFVtx I) → ℤ)
    (h0 : ∀ s t, N s t ≠ 0 → s ∈ topFaces cs χ (flatOf M R0) ∧ t ∈ topFaces cs χ (flatOf M R0))
    (hcol : ∀ t r, r.card + 1 = Module.finrank ℝ (flatOf M R0) → D (verts (cpf cs χ)) (fun s => N s t) r = 0)
    (hrow : ∀ s r, r.card + 1 = Module.finrank ℝ (flatOf M R0) → D (verts (cpf cs χ)) (fun t => N s t) r = 0)
    (hgen : ∀ c : Finset (CPFVtx I) → ℤ, (∀ s, c s ≠ 0 → s ∈ topFaces cs χ (flatOf M R0)) → (∀ r, r.card + 1 = Module.finrank ℝ (flatOf M R0) → D (verts (cpf cs χ)) c r = 0) →
      ∃ φ : Finset (CPFVtx I) → ℤ, ∀ s, c s = ∑ t ∈ topFaces cs χ (flatOf M R0), N s t * φ t) (φ : Finset (CPFVtx I) → ℤ) :
    (∀ s ∈ topFaces cs χ (flatOf M R0), ∑ t ∈ topFaces cs χ (flatOf M R0), N s t * φ t = 0) ↔
      ∃ ψ : Finset (CPFVtx I) → ℤ, ∀ t ∈ topFaces cs χ (flatOf M R0), φ t = ∑ v ∈ t, F1.sign t v * ψ (t.erase v) := by
  set Y := flatOf M R0 with hY
  let X := XF cs χ Y
  let TF := topFaces cs χ Y
  let m : ℤ := (Module.finrank ℝ Y : ℤ) - 1
  let n : ℤ := (Module.finrank ℝ Y : ℤ) - 2
  let d := bd X m n
  have hmn : m = n + 1 := by dsimp [m, n]; omega
  have hXU : ∀ s ∈ X, s ⊆ verts (cpf cs χ) := fun s hs => XF_verts hs
  have hTF : ∀ {s}, s ∈ TF ↔ s ∈ faces X m := by
    intro s
    rw [F1.Glue.mem_faces_iff]
    refine mem_top.trans (and_congr_right fun _ => ?_)
    dsimp [m]
    omega
  have hTU : ∀ s ∈ TF, s ⊆ verts (cpf cs χ) := fun s hs => hXU s (mem_top.1 hs).1
  have hsm := smallF (cs := cs) (χ := χ) hirr hR0 ∅ (by simp)
  have hsm' : (XF cs χ (flatOf M R0)).filter (fun s => Disjoint s ∅) = X := Finset.filter_true_of_mem fun s _ => Finset.disjoint_empty_right s
  rw [hsm'] at hsm
  obtain ⟨hcm, hdim⟩ := hsm.isCM hXU
  change dim X + 1 = (Module.finrank ℝ Y : ℤ) at hdim
  have hX : IsComplex X := hcm.1
  have hbelow : n < dim X := by dsimp [n]; omega
  have hex : LinearMap.range d = LinearMap.ker (bd X n (n - 1)) := by
    refine (F4.TopUct.range_bd_congr X m (n + 1) n hmn).trans ?_
    have hvan := (HXSPHHAux.homology_of_isCM X hcm).1 n (ne_of_lt hbelow)
    refine le_antisymm ?_ ((F4.TopUct.subsingleton_homology_iff X n).mp hvan)
    rintro _ ⟨c, rfl⟩
    exact LinearMap.mem_ker.mpr (boundary_squared X hcm.1 n c)
  let Ph : (Finset (CPFVtx I) → ℤ) → Finset (CPFVtx I) → ℤ := fun φ s => ∑ t ∈ TF, N s t * φ t
  have hPh0 : ∀ φ s, Ph φ s ≠ 0 → s ∈ X := fun φ s hs => by
    obtain ⟨t, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    exact (mem_top.1 (h0 s t (left_ne_zero_of_mul hne)).1).1
  have hcycles : ∀ φ, bd X m n (fun s => Ph φ s.1) = 0 := by
    intro φ
    funext r
    rw [D_univ hXU (hPh0 φ) m n hmn r]
    have hr : r.1.card + 1 = Module.finrank ℝ Y := by
      have := (F1.Glue.mem_faces_iff.mp r.2).2
      dsimp [n] at this
      omega
    change D _ (fun s => ∑ t ∈ TF, N s t * φ t) r.1 = 0
    rw [D_sum]
    refine Finset.sum_eq_zero fun t _ => ?_
    have := hcol t r.1 hr
    unfold D at this ⊢
    calc _ = φ t * ∑ v ∈ verts (cpf cs χ) \ r.1, F1.sign (insert v r.1) v * N (insert v r.1) t := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
      _ = 0 := by rw [this, mul_zero]
  let F₀ : Cochains X m →ₗ[ℤ] Chains X m :=
    { toFun := fun p s => Ph (F1.Bridge.dualExt X m p) s.1
      map_add' := fun a b => by
        funext s
        rw [map_add]
        simp only [Ph, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r a => by
        funext s
        rw [map_smul]
        simp only [Ph, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring }
  let F : Cochains X m →ₗ[ℤ] LinearMap.ker d := F₀.codRestrict _ (fun p => LinearMap.mem_ker.mpr (hcycles (F1.Bridge.dualExt X m p)))
  have F_eval (p : Cochains X m) (s : faces X m) : (F p).1 s = Ph (F1.Bridge.dualExt X m p) s.1 := rfl
  have Ph_congr : ∀ {φ φ' : Finset (CPFVtx I) → ℤ}, (∀ t ∈ faces X m, φ t = φ' t) → Ph φ = Ph φ' := by
    intro φ φ' h
    funext s
    exact Finset.sum_congr rfl fun t ht => by rw [h t (hTF.1 ht)]
  have hcoords (φ : Finset (CPFVtx I) → ℤ) : Ph (F1.Bridge.dualExt X m (F1.Bridge.ofCoord X m (fun s => φ s.1))) = Ph φ := by
    apply Ph_congr
    intro s hs
    rw [F1.Bridge.dualExt_apply, F1.Bridge.extZ_of_mem _ hs, F1.Bridge.dcoord_ofCoord]
  have hsurj : Function.Surjective F := by
    intro c
    let c' : Finset (CPFVtx I) → ℤ := fun s => if h : s ∈ faces X m then c.1 ⟨s, h⟩ else 0
    have hc' : ∀ s : faces X m, c' s.1 = c.1 s := fun s => dite_eq_left s.2
    have hc'0 : ∀ s, c' s ≠ 0 → s ∈ faces X m := fun s hs => by by_contra h; exact hs (dite_eq_right h)
    obtain ⟨φ, hφ⟩ := hgen c' (fun s hs => hTF.2 (hc'0 s hs)) (fun r hr => by
      by_cases hrX : r ∈ X
      · have hrf : r ∈ faces X n := F1.Glue.mem_faces_iff.mpr ⟨hrX, by dsimp [n]; omega⟩
        have h2 := congrFun (LinearMap.mem_ker.mp c.2) ⟨r, hrf⟩
        have h3 := D_univ hXU (c := c') (fun s hs => (F1.Glue.mem_faces_iff.mp (hc'0 s hs)).1) m n hmn ⟨r, hrf⟩
        rw [← h3, show (fun s : faces X m => c' s.1) = c.1 from funext hc']
        exact h2
      · refine Finset.sum_eq_zero fun v _ => ?_
        have : c' (insert v r) = 0 := by
          by_contra hne
          exact hrX (hX.2 _ (F1.Glue.mem_faces_iff.mp (hc'0 _ hne)).1 _ (Finset.subset_insert _ _))
        rw [this, mul_zero])
    refine ⟨F1.Bridge.ofCoord X m (fun s => φ s.1), Subtype.ext (funext fun s => ?_)⟩
    rw [F_eval, hcoords, ← hc' s]
    exact (hφ s.1).symm
  have hkill : ∀ (ψ : Finset (CPFVtx I) → ℤ) s, Ph (fun t => ∑ v ∈ t, F1.sign t v * ψ (t.erase v)) s = 0 := fun ψ s =>
    kill hTU (fun t ht => (mem_top.1 ht).2) (fun t => N s t) (fun t ht => (h0 s t ht).2) (hrow s) ψ
  have hdual (p : Cochains X n) (s : faces X m) :
      F1.Bridge.dualExt X m (d.dualMap p) s.1 = ∑ v ∈ s.1, F1.sign s.1 v * F1.Bridge.dualExt X n p (s.1.erase v) :=
    dualExt_cob_on_face X hX m n hmn p s
  have hkillF (p : Cochains X n) : F (d.dualMap p) = 0 := by
    apply Subtype.ext
    funext s
    rw [F_eval, Ph_congr (φ' := fun t => ∑ v ∈ t, F1.sign t v * F1.Bridge.dualExt X n p (t.erase v)) (fun t ht => hdual p ⟨t, ht⟩)]
    exact hkill (F1.Bridge.dualExt X n p) s.1
  constructor
  · intro hφ
    let p := F1.Bridge.ofCoord X m (fun s => φ s.1)
    have hp : F p = 0 := by
      apply Subtype.ext
      funext s
      rw [F_eval, hcoords]
      exact hφ s.1 (hTF.2 s.2)
    obtain ⟨q, hq⟩ := (dual_link_kernel d (bd X n (n - 1)) hex F hsurj hkillF p).mp hp
    refine ⟨F1.Bridge.dualExt X n q, fun s hs => ?_⟩
    have hs' := hTF.1 hs
    rw [← hdual q ⟨s, hs'⟩, hq, F1.Bridge.dualExt_apply, F1.Bridge.extZ_of_mem _ hs']
    change φ s = F1.Bridge.dcoord X m (F1.Bridge.ofCoord X m (fun t => φ t.1)) ⟨s, hs'⟩
    rw [F1.Bridge.dcoord_ofCoord]
  · rintro ⟨ψ, hψ⟩ s hs
    have := hkill ψ s
    rw [← Ph_congr (φ := φ) fun t ht => hψ t (hTF.2 ht)] at this
    exact this

end Lifted

end QGFan

theorem QGFlats.unitProof_DUALF : QGFlats.UNIT_DUALF := by
  intro B W _ _ M _ _ cs hM χ A hA
  obtain ⟨N, h1, h2, h3, h4, h6, h7, h8, h5⟩ := QGFan.join_matrix (cs := cs) (χ := χ) hM hA
  exact ⟨N, h1, h2, h3, h4, h6, h7, h8, h5, QGFan.dual_flat hM hA N h1 h3 h4 h5⟩

end ModFanU

section ModFanV

namespace QGFlats

open F1 F16 FUSS

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder

/-- `D` is a finite set of vertices of any size such that every two different vertices of `D` have
labels in one common cluster (equal labels allowed) and lie in no common face. Then `X_Y` without `D` is Cohen-Macaulay over `ℤ` and its facets have `dim Y` vertices. -/
def UNIT_INDEP : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 2 ≤ Fintype.card B →
    ∀ (χ : Bicolouring cs) (A : Set (B →₀ ℝ)), A ⊆ roots cs → ∀ D : Finset (FussVtx B),
      (∀ v ∈ D, ∀ w ∈ D, v ≠ w → (∃ C ∈ P6V.clusters χ, v.root ∈ C ∧ w.root ∈ C) ∧ ∀ s ∈ cpfM cs χ 1, v ∈ s → w ∉ s) →
      IsCM (del (placedIn cs χ 1 (flatOf M A)) D) ∧ dim (del (placedIn cs χ 1 (flatOf M A)) D) + 1 = (Module.finrank ℝ (flatOf M A) : ℤ)

end QGFlats

namespace QGFan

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
open private cfacet_subset_iff cfacet_mem_cpf card_cfacet topFace_iff cluster_at_wall exists_dominant_avoiding from Library.Steps.P6lfh34a Library.Steps.P6lxr
open private col_lt_order from Library.Steps.P6bnd
open private exists_unit_simple_pairings exists_generic_pair exists_flip_rank from Library.Steps.P6lxr
open private span_of_unit_last topFace_eq_cfacet from Library.Steps.P6s5cr
open private phi_onto from Library.Steps.P6thaw

attribute [local instance] F16.CPFVtx.linearOrder P6V.rootOrder

open HXP6LKGENAux QGChain QGLink

variable {I W : Type} [Fintype I] [Group W] [Finite W] {M : CoxeterMatrix I} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

open FUSS QGFlats

attribute [local instance] FUSS.FussVtx.linearOrder

theorem indepF [DecidableEq I] (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card I) {R0 : Set (I →₀ ℝ)} (hR0 : R0 ⊆ roots cs) (D : Finset (FussVtx I))
    (hD : ∀ v ∈ D, ∀ w ∈ D, v ≠ w → (∃ C ∈ clusters χ, v.root ∈ C ∧ w.root ∈ C) ∧ ∀ s ∈ cpfM cs χ 1, v ∈ s → w ∉ s) :
    IsCM (del (placedIn cs χ 1 (flatOf M R0)) D) ∧ dim (del (placedIn cs χ 1 (flatOf M R0)) D) + 1 = (Module.finrank ℝ (flatOf M R0) : ℤ) := by
  classical
  let E : Finset (CPFVtx I) := (verts (cpf cs χ)).filter fun v => up v ∈ D ∧ v.pt ∈ flatOf M R0
  have hEv : ∀ x ∈ E, x ∈ verts (cpf cs χ) := fun x hx => (Finset.mem_filter.1 hx).1
  have hEY : ∀ x ∈ E, x.pt ∈ flatOf M R0 := fun x hx => (Finset.mem_filter.1 hx).2.2
  have hED : del (placedIn cs χ 1 (flatOf M R0)) D = del (placedIn cs χ 1 (flatOf M R0)) (E.map up) := by
    unfold del
    refine Finset.filter_congr fun s hs => ?_
    rw [upF_image, Finset.mem_image] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    rw [Finset.disjoint_left, Finset.disjoint_left]
    refine forall_congr' fun v => forall_congr' fun hv => not_congr ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
    refine ⟨fun h => Finset.mem_map_of_mem _ (Finset.mem_filter.2 ⟨XF_verts ht hw, h, (mem_XF.1 ht).2 w hw⟩), fun h => ?_⟩
    obtain ⟨w', hw', he⟩ := Finset.mem_map.1 h
    rw [← he]
    exact (Finset.mem_filter.1 hw').2.1
  rw [hED]
  have hUU : ∀ s ∈ (XF cs χ (flatOf M R0)).filter (fun s => Disjoint s E), s ⊆ verts (cpf cs χ) := fun s hs => XF_verts (Finset.mem_filter.1 hs).1
  -- from the relative form to the statement
  have fin : CMn ((XF cs χ (flatOf M R0)).filter fun s => Disjoint s E) (verts (cpf cs χ)) (Module.finrank ℝ (flatOf M R0)) →
      IsCM (del (placedIn cs χ 1 (flatOf M R0)) (E.map up)) ∧ dim (del (placedIn cs χ 1 (flatOf M R0)) (E.map up)) + 1 = (Module.finrank ℝ (flatOf M R0) : ℤ) := by
    intro h
    refine ⟨(delF_iso _ E).2 (h.isCM hUU).1, ?_⟩
    have h1 := (h.isCM hUU).2
    have h2 : (del (placedIn cs χ 1 (flatOf M R0)) (E.map up)).sup Finset.card = ((XF cs χ (flatOf M R0)).filter fun s => Disjoint s E).sup Finset.card := by
      apply le_antisymm
      · refine Finset.sup_le fun s hs => ?_
        obtain ⟨a, b⟩ := Finset.mem_filter.1 hs
        rw [upF_image, Finset.mem_image] at a
        obtain ⟨t, ht, rfl⟩ := a
        rw [Finset.card_map]
        exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨ht, (Finset.disjoint_map up).1 b⟩)
      · refine Finset.sup_le fun s hs => ?_
        obtain ⟨a, b⟩ := Finset.mem_filter.1 hs
        have := Finset.le_sup (f := Finset.card) (show s.map up ∈ del (placedIn cs χ 1 (flatOf M R0)) (E.map up) from Finset.mem_filter.2 ⟨mem_upF.2 a, (Finset.disjoint_map up).2 b⟩)
        rwa [Finset.card_map] at this
    unfold dim at h1 ⊢
    rw [h2]
    exact h1
  refine fin (hardF hirr hR0 hn E hEv hEY fun x hx y hy hxy => ?_)
  obtain ⟨h1, h2⟩ := hD (up x) (Finset.mem_filter.1 hx).2.1 (up y) (Finset.mem_filter.1 hy).2.1 fun h => hxy (up.injective h)
  exact ⟨h1, fun s hs hxs hys => h2 (s.map up) (mem_up.2 hs) (Finset.mem_map_of_mem up hxs) (Finset.mem_map_of_mem up hys)⟩

end Lifted

end QGFan

theorem QGFlats.unitProof_INDEP : QGFlats.UNIT_INDEP := by
  intro B W _ _ M _ _ cs hM hn χ A hA D hD
  exact QGFan.indepF hM hn hA D hD

end ModFanV

