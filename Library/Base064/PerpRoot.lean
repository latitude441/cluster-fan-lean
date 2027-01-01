/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base064.Wrong
public import Library.Base064.Lift
public import Library.Base064.Xv
public import Library.Base059.OppAux

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F64.PerpRoot

open F1 F16 F18 F39 F59

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `F = S` side, `θ` a
colour-preserving diagram involution, `t` white, `θ t = t`, `S - t` presented by `(cs', χ', e)` with `θ'`; `r'` a positive root of
the parabolic with `c_w^C θ r* = r*`, `r = e r'`, `X = x^C_{r*}`;  Then `β` is a positive root, a B label of the row `(SR, θ)`, and `x_β = l s_t X`.  (L's
hypothesis `Fp SR θ r = s_t r` is this kit's `c_w^C θ r* = r*` read in `W`: the model checks the two agree, PR-hyp-forms-agree.
-/
theorem perp_root (Q : CoxFactor) (θ : Equiv.Perm Q.B) (hθ : IsColDiag Q θ) (hθ2 : θ * θ = 1)
    (t : Q.B) (htw : Q.chi.colour t = false) (hθt : θ t = t)
    {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'} (cs' : CoxeterSystem M' W')
    (χ' : Bicolouring cs') (e : B' → Q.B) (he : Function.Injective e) (hrange : ∀ k, k ≠ t ↔ ∃ k', e k' = k)
    (hM : ∀ k l, M' k l = Q.M (e k) (e l)) (hc : ∀ k, χ'.colour k = Q.chi.colour (e k))
    (θ' : Equiv.Perm B') (hθ' : ∀ k, e (θ' k) = θ (e k))
    (r' : B' →₀ ℝ) (hr' : r' ∈ F16.positiveRoots cs')
    (hfix : F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) (Finsupp.mapDomain θ' r') = r')
    (k l : ℝ) (hl : 0 < l) (β : Q.B →₀ ℝ) (hβr : β ∈ F16.roots Q.cs)
    (hβ : β = k • F16.simpleRoot t + l • Finsupp.mapDomain e r')
    (hperp : F16.CoxeterMatrix.geometricForm Q.M β (F16.simpleRoot t) = 0) :
    β ∈ F16.positiveRoots Q.cs ∧ IsBLabel Q.cs Q.chi Refl.SR θ β ∧
      F16.xv Q.chi β = l • F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple t)
        (Finsupp.mapDomain e (F16.xv χ' r')) := by
  obtain ⟨ω, hω⟩ := F59.BaseApi.exists_isFundWt Q.cs
  have hW := F64.Wrong.wrong_root Q θ hθ hθ2 t htw hθt cs' χ' e he hrange hM hc θ' hθ' r' hfix
  have hX2 := hW.2.2.2.1
  have hT := F64.Lift.transport Q t htw cs' χ' e he hrange hM hc
  have hTT := F64.Lift.theta_transport Q θ hθ hθ2 ω hω t hθt cs' χ' e he hrange hM hc θ' hθ'
  have hWS := F64.Lift.white_simple Q ω hω t htw
  have hL := F64.Lift.lift Q ω hω t htw cs' χ' e he hrange hM hc r'
  have hk : k + l * F16.CoxeterMatrix.geometricForm Q.M (Finsupp.mapDomain e r') (F16.simpleRoot t) = 0 := by
    have h := hperp
    rw [hβ, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      smul_eq_mul, smul_eq_mul, F16.Glue.geometricForm_simpleRoot_self, mul_one] at h
    exact h
  -- positivity
  have hr'0 : r' ≠ 0 := F16.Glue.root_ne_zero cs' hr'.1
  obtain ⟨k0, hk0⟩ : ∃ k0, r' k0 ≠ 0 := by
    by_contra h
    exact hr'0 (Finsupp.ext fun k1 => by_contra fun hk1 => h ⟨k1, hk1⟩)
  have hk0pos : 0 < r' k0 := lt_of_le_of_ne (hr'.2 k0) (Ne.symm hk0)
  have hαk0 : (F16.simpleRoot t : Q.B →₀ ℝ) (e k0) = 0 := by
    unfold F16.simpleRoot
    rw [Finsupp.single_apply, if_neg]
    intro h
    exact ((hrange (e k0)).2 ⟨k0, rfl⟩) h.symm
  have hβk0 : β (e k0) = l * r' k0 := by
    rw [hβ, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.mapDomain_apply_of_injective he r' k0, smul_eq_mul,
      smul_eq_mul, hαk0, mul_zero, zero_add]
  have hβpos : 0 < β (e k0) := by
    rw [hβk0]
    exact mul_pos hl hk0pos
  have hnn : F16.IsNonneg β := by
    rcases (F8.root_nonneg_or_nonpos Q.cs β hβr).1 with h | h
    · exact h
    · exact absurd (h (e k0)) (not_le.2 hβpos)
  have hpos : β ∈ F16.positiveRoots Q.cs := ⟨hβr, hnn⟩
  have haPos : β ∈ F16.aPos Q.cs := (F16.mem_aPos Q.cs β).2 (Or.inl hpos)
  -- the label: Fp SR θ β = c_w θ β = β
  have hθβ : Finsupp.mapDomain θ β =
      k • F16.simpleRoot t + l • Finsupp.mapDomain e (Finsupp.mapDomain θ' r') := by
    rw [hβ, Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Finsupp.mapDomain_smul, hTT.2.2.2.2.1, hTT.2.2.2.1]
  have hB : F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot t)
      (Finsupp.mapDomain e (Finsupp.mapDomain θ' r')) =
      F16.CoxeterMatrix.geometricForm Q.M (Finsupp.mapDomain e r') (F16.simpleRoot t) := by
    rw [← hTT.2.2.2.1 r']
    conv_lhs => rw [← hTT.2.2.2.2.1]
    rw [F59.BaseApi.form_mapDomain_mapDomain θ hθ.1, F16.Glue.geometricForm_comm]
  have hcwθβ : F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (Finsupp.mapDomain θ β) = β := by
    rw [hθβ, map_add, map_smul, map_smul, hWS.2.2.2.2.1, hT.2.2.2 (Finsupp.mapDomain θ' r'), hfix, hB, hβ,
      smul_sub, smul_smul]
    have h2 : l * (2 * F16.CoxeterMatrix.geometricForm Q.M (Finsupp.mapDomain e r') (F16.simpleRoot t)) =
        -(2 * k) := by linarith
    rw [h2]
    module
  have hθβmem : Finsupp.mapDomain θ β ∈ F16.aPos Q.cs :=
    F49.BaseApi.mapDomain_mem_aPos Q.cs Q.cs θ (fun k l => (hθ.1 k l).symm) β haPos
  have hFp : Fp Q.chi Refl.SR θ β = β := by
    show F39.flab Q.chi Refl.SR (Finsupp.mapDomain θ β) = β
    rw [F59.OppAux.flab_eq_tauC Q.cs Q.chi Refl.SR hθβmem]
    unfold F49.tauC
    split_ifs with h
    · exfalso
      obtain ⟨i, -, hi⟩ := h
      have h1 : (Finsupp.mapDomain θ β) i = -1 := by
        rw [hi]
        simp [F16.simpleRoot]
      have h2 : 0 ≤ (Finsupp.mapDomain θ β) i := by
        rw [← Equiv.apply_symm_apply θ i, Finsupp.mapDomain_apply_of_injective θ.injective]
        exact hnn (θ.symm i)
      linarith
    · exact hcwθβ
  have hnotA : ¬ InAset Q.chi Refl.SR β := by
    rintro ⟨i, -, hi⟩
    have h1 : β i = -1 := by
      rw [hi]
      simp [F16.simpleRoot]
    have h2 := hnn i
    linarith
  -- the vector: x_β = l s_t X
  have hxβ : F16.xv Q.chi β = l • F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple t)
      (Finsupp.mapDomain e (F16.xv χ' r')) := by
    have hk2 : k = -(l * (2 * F16.CoxeterMatrix.geometricForm Q.M (Finsupp.mapDomain e (F16.xv χ' r'))
        (F16.simpleRoot t))) := by
      rw [hX2]
      linarith
    rw [hβ, F44.Orth.xv_add Q.cs Q.chi, F44.Orth.xv_smul Q.cs Q.chi, F44.Orth.xv_smul Q.cs Q.chi, hWS.2.1, hL,
      F16.Glue.geometricRepresentation_simple_apply,
      F16.Glue.geometricForm_comm (F16.simpleRoot t) (Finsupp.mapDomain e (F16.xv χ' r')), hk2]
    module
  exact ⟨hpos, ⟨haPos, hFp, hnotA⟩, hxβ⟩

end Exports

end F64.PerpRoot
