/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base020.Basic
public import Library.Base020.Glue
public import Library.Base020.TauApi
public import Library.Base020.L0Api
public import Library.Base020.PathApi
public import Library.Base020.OrbApi
public import Library.Base020.VecApi
public import Library.Base020.LabApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F20

namespace OptApi

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `B(σ(w) u, v) = B(u, σ(w⁻¹) v)`. -/
theorem form_rep_left (cs : CoxeterSystem M W) (w : W) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w u) v =
      CoxeterMatrix.geometricForm M u (CoxeterSystem.geometricRepresentation cs w⁻¹ v) := by
  conv_lhs => rw [← Glue.geometricRepresentation_apply_inv_apply cs w v]
  rw [Glue.geometricForm_geometricRepresentation]

/-- `B(u, σ(w) v) = B(σ(w⁻¹) u, v)`. -/
theorem form_rep_right (cs : CoxeterSystem M W) (w : W) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M u (CoxeterSystem.geometricRepresentation cs w v) =
      CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w⁻¹ u) v := by
  rw [form_rep_left, inv_inv]

/-- The coefficient pairing: `B(ω_k, v) = v_k` (`v = Σ v_j α_j`, `B(ω_k, α_j) = δ_{jk}`). -/
theorem form_omega_apply [DecidableEq B] (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (k : B)
    (v : B →₀ ℝ) : CoxeterMatrix.geometricForm M (ω k) v = v k := by
  refine Finsupp.induction_linear v ?_ ?_ ?_
  · rw [map_zero, Finsupp.zero_apply]
  · intro f g hf hg
    rw [map_add, hf, hg, Finsupp.add_apply]
  · intro a r
    have e : Finsupp.single a r = r • simpleRoot a := by
      unfold simpleRoot
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e, map_smul, Glue.geometricForm_comm, hω k a, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
    unfold simpleRoot
    rw [Finsupp.single_apply]

/-- A class product on a simple root of its own colour: -/
theorem prod_simpleRoot_same [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : B) :
    CoxeterSystem.geometricRepresentation cs (χ.prod (χ.colour t)) (simpleRoot t) = -simpleRoot t := by
  rw [Glue.prod_apply, Finset.sum_eq_single t]
  · rw [Glue.geometricForm_simpleRoot_self]
    module
  · intro i hi hit
    rw [Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hit (Finset.mem_filter.mp hi).2, mul_zero,
      zero_smul]
  · intro ht
    exact (ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩)).elim

/-- `σ(c_w)` keeps the black coordinates (class formula: it only adds white simple roots). -/
theorem prod_white_apply_black [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (v : B →₀ ℝ) (i : B) (hi : χ.colour i = true) :
    CoxeterSystem.geometricRepresentation cs (χ.prod false) v i = v i := by
  rw [Glue.prod_apply, Finsupp.sub_apply, Finsupp.finsetSum_apply, Finset.sum_eq_zero, sub_zero]
  intro j hj
  have hji : i ≠ j := by
    rintro rfl
    have hj' := (Finset.mem_filter.mp hj).2
    rw [hi] at hj'
    exact absurd hj' (by decide)
  rw [Finsupp.smul_apply, smul_eq_mul]
  unfold simpleRoot
  rw [Finsupp.single_eq_of_ne hji, mul_zero]

/-- `c_b b = b` gives `c_w x_b = -x_b` (F-POS (i)). -/
theorem cw_xv_of_fixed [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (b : B →₀ ℝ) (hb : CoxeterSystem.geometricRepresentation cs (χ.prod true) b = b) :
    CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ b) = -xv χ b := by
  have h1 : xv χ b = -CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ b) := by
    have := VecApi.xv_cb cs χ b
    rwa [hb] at this
  conv_lhs => rw [h1]
  rw [map_neg, VecApi.prod_prod_apply]

/-- `a_i = 2 B(α_i, x_a)` (`a = x_a - c x_a`, `c⁻¹ ω_i = ω_i - 2 α_i`). -/
theorem coeff_white [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (i : B) (hi : χ.colour i = false)
    (a : B →₀ ℝ) :
    a i = 2 * CoxeterMatrix.geometricForm M (simpleRoot i) (xv χ a) := by
  have hc : CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)⁻¹ (ω i) =
      ω i - (2 : ℝ) • simpleRoot i := by
    rw [VecApi.cox_inv, Glue.geometricRepresentation_mul_apply,
      VecApi.prod_omega_other cs χ ω hω i true (by rw [hi]; decide),
      VecApi.prod_omega_same cs χ ω hω i false hi]
  rw [← form_omega_apply ω hω i a]
  conv_lhs => rw [← Glue.xv_sub cs χ a]
  rw [map_sub, form_rep_right cs (χ.prod true * χ.prod false), hc, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul]
  ring

/-- `a_i = 2 B(α_i, c_w x_a)` (`c⁻¹ ω_i = ω_i - 2 c_w α_i`). -/
theorem coeff_black [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (i : B) (hi : χ.colour i = true)
    (a : B →₀ ℝ) :
    a i = 2 * CoxeterMatrix.geometricForm M (simpleRoot i)
      (CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ a)) := by
  have hc : CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)⁻¹ (ω i) =
      ω i - (2 : ℝ) • CoxeterSystem.geometricRepresentation cs (χ.prod false) (simpleRoot i) := by
    rw [VecApi.cox_inv, Glue.geometricRepresentation_mul_apply,
      VecApi.prod_omega_same cs χ ω hω i true hi, map_sub, map_smul,
      VecApi.prod_omega_other cs χ ω hω i false (by rw [hi]; decide)]
  rw [← form_omega_apply ω hω i a]
  conv_lhs => rw [← Glue.xv_sub cs χ a]
  rw [map_sub, form_rep_right cs (χ.prod true * χ.prod false), hc, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, form_rep_left cs (χ.prod false),
    inv_eq_of_mul_eq_one_right (Glue.prod_mul_self cs χ false)]
  ring

/-- `q_L(ι s) = σ(c_w) q_L(s)` for `s` of colour `κ(SR)` (`h` even; the step at `L - 1`
is the white one, linear by `VecApi.qWalk_step`). -/
theorem qMid_opp [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (heven : Even χ.order) (s : B) (hs : χ.colour s = kapF χ Refl.SR) :
    qMid χ (opp cs Set.univ s) = CoxeterSystem.geometricRepresentation cs (χ.prod false) (qMid χ s) := by
  obtain ⟨r, hr⟩ := heven
  have hL : (χ.order + 2) / 2 = r + 1 := by omega
  have h1 := PathApi.twPath_b cs hirr χ hRED hSC s (r + 1) (by omega) (by omega)
  have e1 : χ.order + 3 - (r + 1) - 1 = r + 1 := by omega
  have e2 : r + 1 - 1 = r := by omega
  rw [e1, e2] at h1
  have he : (if r % 2 = 0 then χ.colour s else !χ.colour s) = false := by
    unfold kapF at hs
    rw [hL] at hs
    rcases Nat.mod_two_eq_zero_or_one r with h | h
    · have h' : (r + 1) % 2 = 1 := by omega
      rw [ite_eq_left h'] at hs
      rw [ite_eq_left h, hs]
      rfl
    · have h' : ¬ ((r + 1) % 2 = 1) := by omega
      have h'' : ¬ (r % 2 = 0) := by omega
      rw [ite_eq_right h'] at hs
      rw [ite_eq_right h'', hs]
      rfl
  show qWalk χ (opp cs Set.univ s) ((χ.order + 2) / 2 - 1) =
    CoxeterSystem.geometricRepresentation cs (χ.prod false) (qWalk χ s ((χ.order + 2) / 2 - 1))
  rw [hL, Nat.add_sub_cancel, ← h1, VecApi.qWalk_step cs hirr χ hRED hSC s r (by omega), he]

theorem w0_comm_ZSR [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (heven : Even χ.order) :
    longest cs Set.univ * ZF χ Refl.SR = ZF χ Refl.SR * longest cs Set.univ := by
  have hw0 := (PathApi.path_COR cs hirr χ).1 heven
  obtain ⟨r, hr⟩ := heven
  have hhalf : χ.order / 2 = r := by omega
  rw [hw0, hhalf]
  have ha := Glue.prod_mul_self cs χ true
  have hb := Glue.prod_mul_self cs χ false
  have hord : (χ.prod true * χ.prod false) ^ (r + r) = 1 := by
    rw [← hr]
    exact pow_orderOf_eq_one _
  have hcr : ((χ.prod true * χ.prod false) ^ r)⁻¹ = (χ.prod true * χ.prod false) ^ r := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add, hord]
  have hcw : Commute ((χ.prod true * χ.prod false) ^ r) (χ.prod false) := by
    show _ * _ = _ * _
    rw [VecApi.grp_swap _ _ ha hb r, hcr]
  show _ * (if χ.order % 4 = 0 then _ else _) = (if χ.order % 4 = 0 then _ else _) * _
  split_ifs
  · exact ((Commute.pow_pow_self _ r _).mul_right hcw).eq
  · exact (Commute.pow_pow_self _ r _).eq

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- every
finite `W`; white `i`: `x_{-α_i} = c_w ω_i = c⁻¹ ω_i = ω_i - α_i`; black `k`:
`x_{-α_k} = -ω_k = w₀ ω_{ι k}`. -/
theorem baseVec [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) :
    (∀ i, χ.colour i = false →
      xv χ (-simpleRoot i) = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs (χ.prod false) (ω i) ∧
        xv χ (-simpleRoot i) =
          (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)⁻¹ (ω i) ∧
        xv χ (-simpleRoot i) = (1 / 2 : ℝ) • ω i - simpleRoot i) ∧
      ∀ k, χ.colour k = true →
        xv χ (-simpleRoot k) = -((1 / 2 : ℝ) • ω k) ∧
          xv χ (-simpleRoot k) = (1 / 2 : ℝ) •
            CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (ω (opp cs Set.univ k)) := by
  refine ⟨fun i hi => ?_, fun k hk => ?_⟩
  · have h1 := VecApi.xv_negSimple_white cs χ ω hω i hi
    refine ⟨h1, ?_, ?_⟩
    · rw [h1, VecApi.cox_inv, Glue.geometricRepresentation_mul_apply,
        VecApi.prod_omega_other cs χ ω hω i true (by rw [hi]; decide)]
    · rw [h1, VecApi.prod_omega_same cs χ ω hω i false hi]
      module
  · have h1 := VecApi.xv_negSimple_black cs χ ω hω k hk
    refine ⟨h1, ?_⟩
    rw [h1, VecApi.longest_omega cs ω hω, (Glue.opp_univ_involutive cs).1 k]
    module

/-- every finite `W`), with
`x = (1 - c)⁻¹ = xv χ`: (i) `x c_b = -c_w x`; (ii) `c_b b = b ⇒ x b ∈ span {α_t : t white}`; (iii) for white `k`
and `c_b b = b`: both sides
are linear in `ω_k`, so the normalisation of `ω` does not enter; (iv) if moreover `b` is nonnegative, then
`B(ω_k, x b) ≥ 0`, with equality iff `b k = 0`. -/
theorem fPos [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) :
    (∀ v, xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod true) v) =
        -CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ v)) ∧
      (∀ b, CoxeterSystem.geometricRepresentation cs (χ.prod true) b = b →
        xv χ b ∈ Submodule.span ℝ (simpleRoot '' {t | χ.colour t = false})) ∧
      (∀ k, χ.colour k = false → ∀ b, CoxeterSystem.geometricRepresentation cs (χ.prod true) b = b →
        CoxeterMatrix.geometricForm M (ω k) (xv χ b) =
          (1 / 2 : ℝ) * CoxeterMatrix.geometricForm M (ω k) b) ∧
      ∀ k, χ.colour k = false → ∀ b, CoxeterSystem.geometricRepresentation cs (χ.prod true) b = b →
        IsNonneg b → 0 ≤ CoxeterMatrix.geometricForm M (ω k) (xv χ b) ∧
          (CoxeterMatrix.geometricForm M (ω k) (xv χ b) = 0 ↔ b k = 0) := by
  have h2 : ∀ b, CoxeterSystem.geometricRepresentation cs (χ.prod true) b = b →
      xv χ b ∈ Submodule.span ℝ (simpleRoot '' {t | χ.colour t = false}) := by
    intro b hb
    have hcf := Glue.prod_apply cs χ false (xv χ b)
    rw [cw_xv_of_fixed cs χ b hb] at hcf
    have key : xv χ b = (1 / 2 : ℝ) • (xv χ b - -xv χ b) := by module
    rw [key, hcf, sub_sub_cancel]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j, (Finset.mem_filter.mp hj).2, rfl⟩))
  have h3 : ∀ k, χ.colour k = false → ∀ b, CoxeterSystem.geometricRepresentation cs (χ.prod true) b = b →
      CoxeterMatrix.geometricForm M (ω k) (xv χ b) =
        (1 / 2 : ℝ) * CoxeterMatrix.geometricForm M (ω k) b := by
    intro k hk b hb
    have hcw := cw_xv_of_fixed cs χ b hb
    have hk' : CoxeterSystem.geometricRepresentation cs (χ.prod true) (ω k) = ω k :=
      VecApi.prod_omega_other cs χ ω hω k true (by rw [hk]; decide)
    have hinv : CoxeterMatrix.geometricForm M (ω k)
        (CoxeterSystem.geometricRepresentation cs (χ.prod true) (xv χ b)) =
        CoxeterMatrix.geometricForm M (ω k) (xv χ b) := by
      conv_lhs => rw [← hk']
      rw [Glue.geometricForm_geometricRepresentation]
    have hB2 : CoxeterMatrix.geometricForm M (ω k) b =
        CoxeterMatrix.geometricForm M (ω k) (xv χ b) + CoxeterMatrix.geometricForm M (ω k) (xv χ b) := by
      conv_lhs => rw [← Glue.xv_sub cs χ b]
      rw [Glue.geometricRepresentation_mul_apply, hcw, map_neg, sub_neg_eq_add, map_add, hinv]
    rw [hB2]
    ring
  refine ⟨VecApi.xv_cb cs χ, h2, h3, ?_⟩
  intro k hk b hb hnn
  rw [h3 k hk b hb, form_omega_apply ω hω k b]
  have hbk := hnn k
  exact ⟨by linarith, ⟨fun h => by linarith, fun h => by rw [h]; ring⟩⟩

/-- `h` even): the statement is invariant
under rescaling `ω`. -/
theorem labOrth [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (heven : Even χ.order) (F : Refl) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) :
    ∀ i, χ.colour i = !F.colour → ∀ s, χ.colour s = kapF χ F →
      ((mF χ F s) i ≠ 0 ↔ CoxeterMatrix.geometricForm M (simpleRoot i)
        (CoxeterSystem.geometricRepresentation cs ((AF χ F)⁻¹ * ZF χ F) (ω s)) ≠ 0) := by
  intro i hi s hs
  have hCC : ∀ j, χ.colour (opp cs Set.univ j) = χ.colour j := (Glue.lemmaCC cs hirr χ).1.mp heven
  have hZ : CoxeterSystem.geometricRepresentation cs (ZF χ F) (ω s) = (2 : ℝ) • xv χ (mF χ F s) := by
    rw [VecApi.bch_xv cs hirr χ hRED hSC heven F ω hω s hs, smul_smul]
    norm_num
  cases F with
  | S =>
    have hiw : χ.colour i = false := hi
    have hcwi : CoxeterSystem.geometricRepresentation cs (χ.prod false) (simpleRoot i) = -simpleRoot i := by
      have := prod_simpleRoot_same cs χ i
      rwa [hiw] at this
    have key : CoxeterMatrix.geometricForm M (simpleRoot i)
        (CoxeterSystem.geometricRepresentation cs ((AF χ Refl.S)⁻¹ * ZF χ Refl.S) (ω s)) =
        -(mF χ Refl.S s) i := by
      show CoxeterMatrix.geometricForm M (simpleRoot i)
        (CoxeterSystem.geometricRepresentation cs ((χ.prod false)⁻¹ * ZF χ Refl.S) (ω s)) = _
      rw [Glue.geometricRepresentation_mul_apply, hZ, map_smul, map_smul, form_rep_right, inv_inv, hcwi,
        map_neg, LinearMap.neg_apply, coeff_white cs χ ω hω i hiw (mF χ Refl.S s), smul_eq_mul]
      ring
    rw [key, neg_ne_zero]
  | SR =>
    have hib : χ.colour i = true := hi
    have hιs : χ.colour (opp cs Set.univ s) = kapF χ Refl.SR := by
      rw [hCC]
      exact hs
    have hZι : CoxeterSystem.geometricRepresentation cs (ZF χ Refl.SR) (ω (opp cs Set.univ s)) =
        (2 : ℝ) • xv χ (qMid χ (opp cs Set.univ s)) := by
      show _ = (2 : ℝ) • xv χ (mF χ Refl.SR (opp cs Set.univ s))
      rw [VecApi.bch_xv cs hirr χ hRED hSC heven Refl.SR ω hω (opp cs Set.univ s) hιs, smul_smul]
      norm_num
    have hgrp : (AF χ Refl.SR)⁻¹ * ZF χ Refl.SR =
        χ.prod false * (ZF χ Refl.SR * longest cs Set.univ) := by
      show (longest cs Set.univ * χ.prod false)⁻¹ * ZF χ Refl.SR = _
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_right (Glue.prod_mul_self cs χ false), Glue.longest_inv,
        mul_assoc, w0_comm_ZSR cs hirr χ heven]
    have key : CoxeterMatrix.geometricForm M (simpleRoot i)
        (CoxeterSystem.geometricRepresentation cs ((AF χ Refl.SR)⁻¹ * ZF χ Refl.SR) (ω s)) =
        -(mF χ Refl.SR s) i := by
      rw [hgrp, Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_mul_apply,
        VecApi.longest_omega cs ω hω s, map_neg, hZι, map_neg, map_smul, map_neg, map_smul, smul_eq_mul]
      show -(2 * CoxeterMatrix.geometricForm M (simpleRoot i)
        (CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ (qMid χ (opp cs Set.univ s))))) =
          -(qMid χ s) i
      rw [← coeff_black cs χ ω hω i hib, qMid_opp cs hirr χ hRED hSC heven s hs,
        prod_white_apply_black cs χ _ i hib]
    rw [key, neg_ne_zero]

end Exports

end OptApi

end F20
