/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base064.Wrong
public import Library.Base064.Lift
public import Library.Base064.Xv
public import Library.Base047.OptApi
public import Library.Base059.OppAux

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F64.TwPair

open F1 F16 F18 F39 F59

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `c_w α_k = -α_k` for a white node `k` (any bicoloured system). -/
private theorem cw_white [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : B)
    (hk : χ.colour k = false) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (F16.simpleRoot k) = -F16.simpleRoot k := by
  rw [F44.Bridge.prod_apply, Finset.sum_eq_single_of_mem k (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩)]
  · rw [F16.Glue.geometricForm_simpleRoot_self]
    module
  · intro i hi hik
    rw [F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hik
      (by rw [(Finset.mem_filter.1 hi).2, hk]), mul_zero, zero_smul]

/-- `F = S`, `θ` a
colour-preserving diagram involution, `t` white, `θ t = t`, `S - t` presented by `(cs', χ', e)` with `θ'`; "r* the tau_w^C theta-fixed positive root of the stretch of j
(not white simple, so c_w^C theta r* = r*)"; `r = e r'`, `X = x^C_{r*}`, `Y = c_w^C X`, `m = -<r*, α_t^v>`, `ρ = s_t r*`,
`d = R r*`.  (i) `c_b^C θ Y = -Y`, `c_C X = -θ Y`, `r* = X + θ Y`, `<X, α_t^v> = <Y, α_t^v> = -m/2`;
(iii) `x_{r*} = X + (m/2) om_t`; `x_ρ = X - (m/2) om_t + m α_t`; `x_d = -θ Y + (m/2) om_t`; `x_{S θ r*} = -θ Y - (m/2) om_t`;
`x_ρ - x_d = r* - m s_t om_t`. -/
theorem tw_wrong_pair (Q : CoxFactor) (θ : Equiv.Perm Q.B) (hθ : IsColDiag Q θ) (hθ2 : θ * θ = 1)
    (ω : Q.B → Q.B →₀ ℝ) (hω : IsFundWt Q.M ω) (t : Q.B) (htw : Q.chi.colour t = false) (hθt : θ t = t)
    {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'} (cs' : CoxeterSystem M' W')
    (χ' : Bicolouring cs') (e : B' → Q.B) (he : Function.Injective e) (hrange : ∀ k, k ≠ t ↔ ∃ k', e k' = k)
    (hM : ∀ k l, M' k l = Q.M (e k) (e l)) (hc : ∀ k, χ'.colour k = Q.chi.colour (e k))
    (θ' : Equiv.Perm B') (hθ' : ∀ k, e (θ' k) = θ (e k))
    (r' : B' →₀ ℝ) (hr' : r' ∈ F16.positiveRoots cs')
    (hfix : F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) (Finsupp.mapDomain θ' r') = r')
    (r X Y : Q.B →₀ ℝ) (hr : r = Finsupp.mapDomain e r') (hX : X = Finsupp.mapDomain e (F16.xv χ' r'))
    (hY : Y = Finsupp.mapDomain e (F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) (F16.xv χ' r')))
    (m : ℝ) (hm : m = -(2 * F16.CoxeterMatrix.geometricForm Q.M r (F16.simpleRoot t))) :
    F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod true)
        (Finsupp.mapDomain θ' (F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) (F16.xv χ' r'))) =
      -F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) (F16.xv χ' r') ∧
    F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod true * χ'.prod false) (F16.xv χ' r') =
      -Finsupp.mapDomain θ' (F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) (F16.xv χ' r')) ∧
    r = X + Finsupp.mapDomain θ Y ∧
    2 * F16.CoxeterMatrix.geometricForm Q.M X (F16.simpleRoot t) = -(m / 2) ∧
    2 * F16.CoxeterMatrix.geometricForm Q.M Y (F16.simpleRoot t) = -(m / 2) ∧
    F16.xv Q.chi r = X + (m / 2) • ((1 / 2 : ℝ) • ω t) ∧
    F16.xv Q.chi (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple t) r) =
      X - (m / 2) • ((1 / 2 : ℝ) • ω t) + m • F16.simpleRoot t ∧
    F16.xv Q.chi (F16.Rphi Q.chi r) = -Finsupp.mapDomain θ Y + (m / 2) • ((1 / 2 : ℝ) • ω t) ∧
    F16.xv Q.chi (Fp Q.chi Refl.S θ r) = -Finsupp.mapDomain θ Y - (m / 2) • ((1 / 2 : ℝ) • ω t) ∧
    F16.xv Q.chi (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple t) r) - F16.xv Q.chi (F16.Rphi Q.chi r) =
      r - m • F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple t) ((1 / 2 : ℝ) • ω t) := by
  have hW := F64.Wrong.wrong_root Q θ hθ hθ2 t htw hθt cs' χ' e he hrange hM hc θ' hθ' r' hfix
  have hT := F64.Lift.transport Q t htw cs' χ' e he hrange hM hc
  have hTT := F64.Lift.theta_transport Q θ hθ hθ2 ω hω t hθt cs' χ' e he hrange hM hc θ' hθ'
  have hWS := F64.Lift.white_simple Q ω hω t htw
  have hL := F64.Lift.lift Q ω hω t htw cs' χ' e he hrange hM hc r'
  have hXT := F64.Xv.xv_theta Q θ hθ
  -- (i)
  have h3 : r = X + Finsupp.mapDomain θ Y := by
    rw [hr, hX, hY, hTT.2.2.2.1, ← Finsupp.mapDomain_add, ← hW.2.2.1]
  have hB4 : 2 * F16.CoxeterMatrix.geometricForm Q.M X (F16.simpleRoot t) = -(m / 2) := by
    rw [hm, hX, hW.2.2.2.1, hr]
    ring
  have hB5 : 2 * F16.CoxeterMatrix.geometricForm Q.M Y (F16.simpleRoot t) = -(m / 2) := by
    rw [hm, hY, hW.2.2.2.2, hr]
    ring
  -- positivity of r
  have hnn : ∀ j, 0 ≤ r j := by
    intro j
    by_cases hj : ∃ k, e k = j
    · obtain ⟨k, rfl⟩ := hj
      rw [hr, Finsupp.mapDomain_apply_of_injective he]
      exact hr'.2 k
    · have h0 : j ∉ Set.range e := by
        rintro ⟨k, hk⟩
        exact hj ⟨k, hk⟩
      simp only [hr, Finsupp.mapDomain_of_notMem_range r' j h0, le_refl]
  -- (iii) x_{r*}
  have h6 : F16.xv Q.chi r = X + (m / 2) • ((1 / 2 : ℝ) • ω t) := by
    rw [hr, hL, ← hX]
    have h : F16.CoxeterMatrix.geometricForm Q.M X (F16.simpleRoot t) = -(m / 4) := by linarith
    rw [h]
    module
  -- x_ρ, ρ = s_t r*
  have hst : F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple t) r = r + m • F16.simpleRoot t := by
    rw [F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricForm_comm (F16.simpleRoot t) r, hm]
    module
  have h7 : F16.xv Q.chi (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple t) r) =
      X - (m / 2) • ((1 / 2 : ℝ) • ω t) + m • F16.simpleRoot t := by
    rw [hst, F44.Orth.xv_add Q.cs Q.chi, F44.Orth.xv_smul Q.cs Q.chi, hWS.2.1, h6]
    module
  -- x_d, d = R r* = c r*
  have hR : F16.Rphi Q.chi r =
      F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod true * Q.chi.prod false) r := by
    unfold F16.Rphi
    split_ifs with h1 h2
    · exfalso
      obtain ⟨i, hiw, hi⟩ := h1
      have hit : i ≠ t := by
        intro hit
        have h0 := hT.2.1 r'
        rw [← hr, hi, hit] at h0
        simp [F16.simpleRoot] at h0
      obtain ⟨k, hk⟩ := (hrange i).1 hit
      have hr'k : r' = F16.simpleRoot k := by
        apply Finsupp.mapDomain_injective he
        rw [← hr, hi, ← hk]
        simp [F16.simpleRoot, Finsupp.mapDomain_single]
      have hkw : χ'.colour (θ' k) = false := by
        rw [hTT.2.1, hc, hk, hiw]
      have hfix' := hfix
      rw [hr'k, F16.simpleRoot, Finsupp.mapDomain_single] at hfix'
      have hcw := cw_white cs' χ' (θ' k) hkw
      unfold F16.simpleRoot at hcw
      rw [hcw] at hfix'
      have h0 := congrArg (fun f => f k) hfix'
      rcases eq_or_ne (θ' k) k with hk' | hk'
      · norm_num [hk'] at h0
      · norm_num [Finsupp.single_apply, hk'] at h0
    · exfalso
      obtain ⟨i, -, hi⟩ := h2
      have h1 : r i = -1 := by
        rw [hi]
        simp [F16.simpleRoot]
      have h2 := hnn i
      linarith
    · rfl
  have h8 : F16.xv Q.chi (F16.Rphi Q.chi r) = -Finsupp.mapDomain θ Y + (m / 2) • ((1 / 2 : ℝ) • ω t) := by
    rw [hR, F47.OptApi.xv_cox Q.cs Q.chi r, F47.OptApi.cox_xv Q.cs Q.chi r, h6]
    rw [h3]
    module
  -- x_{S θ r*}
  have hraPos : r ∈ F16.aPos Q.cs := by
    rw [hr]
    exact F49.BaseApi.mapDomain_mem_aPos Q.cs cs' e hM r' ((F16.mem_aPos cs' r').2 (Or.inl hr'))
  have hθr : Finsupp.mapDomain θ r ∈ F16.aPos Q.cs :=
    F49.BaseApi.mapDomain_mem_aPos Q.cs Q.cs θ (fun k l => (hθ.1 k l).symm) r hraPos
  have hFp : Fp Q.chi Refl.S θ r =
      F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod true) (Finsupp.mapDomain θ r) := by
    show F39.flab Q.chi Refl.S (Finsupp.mapDomain θ r) = _
    rw [F59.OppAux.flab_eq_tauC Q.cs Q.chi Refl.S hθr]
    unfold F49.tauC
    split_ifs with h
    · exfalso
      obtain ⟨i, -, hi⟩ := h
      have h1 : (Finsupp.mapDomain θ r) i = -1 := by
        rw [hi]
        simp [F16.simpleRoot]
      have h2 : 0 ≤ (Finsupp.mapDomain θ r) i := by
        rw [← Equiv.apply_symm_apply θ i, Finsupp.mapDomain_apply_of_injective θ.injective]
        exact hnn (θ.symm i)
      linarith
    · rfl
  have hBθ : F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot t) (Finsupp.mapDomain θ X) =
      F16.CoxeterMatrix.geometricForm Q.M X (F16.simpleRoot t) := by
    conv_lhs => rw [← hTT.2.2.2.2.1]
    rw [F59.BaseApi.form_mapDomain_mapDomain θ hθ.1, F16.Glue.geometricForm_comm]
  have hcwθX : F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (Finsupp.mapDomain θ X) =
      Finsupp.mapDomain θ Y + (m / 2) • F16.simpleRoot t := by
    have hθX : Finsupp.mapDomain θ X = Finsupp.mapDomain e (Finsupp.mapDomain θ' (F16.xv χ' r')) := by
      rw [hX, hTT.2.2.2.1]
    have hθY : Finsupp.mapDomain θ Y = Finsupp.mapDomain e (Finsupp.mapDomain θ'
        (F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) (F16.xv χ' r'))) := by
      rw [hY, hTT.2.2.2.1]
    have hc1 := hT.2.2.2 (Finsupp.mapDomain θ' (F16.xv χ' r'))
    rw [← F47.Shared.l0_cox cs' χ' θ' hTT.1 hTT.2.1 false, ← hθX, ← hθY, hBθ, hB4] at hc1
    rw [hc1]
    module
  have h9 : F16.xv Q.chi (Fp Q.chi Refl.S θ r) = -Finsupp.mapDomain θ Y - (m / 2) • ((1 / 2 : ℝ) • ω t) := by
    rw [hFp, hXT.2 r, h6, Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Finsupp.mapDomain_smul,
      hTT.2.2.2.2.2, map_add, map_smul, map_smul, hWS.2.2.2.1, hcwθX]
    module
  have h10 : F16.xv Q.chi (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple t) r) -
      F16.xv Q.chi (F16.Rphi Q.chi r) =
      r - m • F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple t) ((1 / 2 : ℝ) • ω t) := by
    rw [h7, h8, map_smul, hWS.2.2.2.2.2]
    rw [h3]
    module
  exact ⟨hW.1, hW.2.1, h3, hB4, hB5, h6, h7, h8, h9, h10⟩

end Exports

end F64.TwPair
