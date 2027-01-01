/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base064.RefDom
public import Library.Base064.Lift
public import Library.Base064.Xv
public import Library.Base059.Main
public import Library.Base059.OppAux
public import Library.Base044.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F64.RefOrbit

open F1 F16 F18 F39 F59

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/--  `F = S`, `t` white, `θ t = t`, `S - t` presented by `(cs', χ', e)`.
(i) every `(S, θ)`-B label `b`: `B(x_{-α_t}, x_b) = -b_t / 4` and `B(om_t, x_b) = b_t / 4`;
(iii) the lift: `x_{e γ'} = x'_{γ'} - B(x'_{γ'}, α_t) ω_t` for every `γ'` of `V_{S-t}` (`= x' - <x', α_t^v> om_t`); a B label
`b'` with `b'_t = 0` has `x_{b'} = x'_{b'}` in `V_{S-t}` and `s_t x_{b'} = x_{b'}`;
(iv), its part over proj's objects: `s_t x_{-α_t} = om_t`, and for such `b'` the orbit `W_{S-t} x_{b'}` lies in `V_{S-t}` and
contains a positive multiple of ONE `ω^P_j` (its dominant point). -/
theorem ref_orbit (Q : CoxFactor) (θ : Equiv.Perm Q.B) (hθ : IsColDiag Q θ) (hθ2 : θ * θ = 1)
    (ω : Q.B → Q.B →₀ ℝ) (hω : IsFundWt Q.M ω) (t : Q.B) (htw : Q.chi.colour t = false) (hθt : θ t = t)
    {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'} (cs' : CoxeterSystem M' W')
    (χ' : Bicolouring cs') (e : B' → Q.B) (he : Function.Injective e) (hrange : ∀ k, k ≠ t ↔ ∃ k', e k' = k)
    (hM : ∀ k l, M' k l = Q.M (e k) (e l)) (hc : ∀ k, χ'.colour k = Q.chi.colour (e k)) :
    (∀ b : Q.B →₀ ℝ, IsBLabel Q.cs Q.chi Refl.S θ b →
        F16.CoxeterMatrix.geometricForm Q.M (F16.xv Q.chi (-F16.simpleRoot t)) (F16.xv Q.chi b) = -(b t) / 4 ∧
          F16.CoxeterMatrix.geometricForm Q.M ((1 / 2 : ℝ) • ω t) (F16.xv Q.chi b) = b t / 4) ∧
      (∀ γ' : B' →₀ ℝ, F16.xv Q.chi (Finsupp.mapDomain e γ') =
          Finsupp.mapDomain e (F16.xv χ' γ') -
            F16.CoxeterMatrix.geometricForm Q.M (Finsupp.mapDomain e (F16.xv χ' γ')) (F16.simpleRoot t) • ω t) ∧
      (∀ b' : Q.B →₀ ℝ, IsBLabel Q.cs Q.chi Refl.S θ b' → b' t = 0 →
        ∃ b'' : B' →₀ ℝ, Finsupp.mapDomain e b'' = b' ∧
          F16.xv Q.chi b' = Finsupp.mapDomain e (F16.xv χ' b'') ∧
          F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple t) (F16.xv Q.chi b') = F16.xv Q.chi b') ∧
      F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple t) (F16.xv Q.chi (-F16.simpleRoot t)) =
        (1 / 2 : ℝ) • ω t ∧
      ∀ b' : Q.B →₀ ℝ, IsBLabel Q.cs Q.chi Refl.S θ b' → b' t = 0 →
        (∀ u ∈ F16.parabolic Q.cs ({t}ᶜ : Set Q.B),
          (F16.CoxeterSystem.geometricRepresentation Q.cs u (F16.xv Q.chi b')) t = 0) ∧
        ∃ u ∈ F16.parabolic Q.cs ({t}ᶜ : Set Q.B), ∃ j : Q.B, j ≠ t ∧ ∃ c : ℝ, 0 < c ∧
          F16.CoxeterSystem.geometricRepresentation Q.cs u (F16.xv Q.chi b') = c • omP Q.M ω t j := by
  have hT := F64.Lift.transport Q t htw cs' χ' e he hrange hM hc
  have hWS := F64.Lift.white_simple Q ω hω t htw
  have hXT := F64.Xv.xv_theta Q θ hθ
  have hθω : Finsupp.mapDomain θ (ω t) = ω t := by
    rw [F59.BaseApi.mapDomain_fundWt Q.cs hω θ hθ.1 t, hθt]
  have hθα : Finsupp.mapDomain θ (F16.simpleRoot t) = F16.simpleRoot t := by
    unfold F16.simpleRoot
    rw [Finsupp.mapDomain_single, hθt]
  -- (i): B(ω_t, x_b) = B(α_t, x_b) = b_t / 2 for an (S, θ) label b
  have key : ∀ b : Q.B →₀ ℝ, IsBLabel Q.cs Q.chi Refl.S θ b →
      F16.CoxeterMatrix.geometricForm Q.M (ω t) (F16.xv Q.chi b) = b t / 2 ∧
        F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot t) (F16.xv Q.chi b) = b t / 2 := by
    intro b hb
    obtain ⟨hbA, hbF, hbN⟩ := hb
    have hαx : F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot t) (F16.xv Q.chi b) = b t / 2 :=
      (F44.form_xv Q.cs Q.chi b).1 t htw
    have hθb : Finsupp.mapDomain θ b ∈ F16.aPos Q.cs :=
      F49.BaseApi.mapDomain_mem_aPos Q.cs Q.cs θ (fun k l => (hθ.1 k l).symm) b hbA
    have hcb : F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod true) (Finsupp.mapDomain θ b) = b := by
      have h := hbF
      change F39.flab Q.chi Refl.S (Finsupp.mapDomain θ b) = b at h
      rw [F59.OppAux.flab_eq_tauC Q.cs Q.chi Refl.S hθb] at h
      unfold F49.tauC at h
      split_ifs at h with h1
      · exfalso
        obtain ⟨i, hi, hi2⟩ := h1
        apply hbN
        have hiw : Q.chi.colour i = false := by simpa [F39.reflColour] using hi
        refine ⟨i, ?_, ?_⟩
        · rw [hiw]
          rfl
        · rw [← h]
          exact hi2
      · exact h
    have hxb : F16.xv Q.chi b = -F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false)
        (Finsupp.mapDomain θ (F16.xv Q.chi b)) := by
      have h := hXT.2 b
      rw [hcb] at h
      exact h
    have h1 : F16.CoxeterMatrix.geometricForm Q.M (ω t) (F16.xv Q.chi b) =
        -F16.CoxeterMatrix.geometricForm Q.M (ω t) (F16.xv Q.chi b) +
          2 * F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot t) (F16.xv Q.chi b) := by
      conv_lhs => rw [hxb]
      rw [map_neg, ← F44.Orth.form_selfAdj Q.cs (F44.Bridge.prod_mul_self Q.cs Q.chi false), hWS.2.2.2.1,
        map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      conv_lhs => rw [← hθω, ← hθα]
      rw [F59.BaseApi.form_mapDomain_mapDomain θ hθ.1, F59.BaseApi.form_mapDomain_mapDomain θ hθ.1]
      ring
    exact ⟨by linarith, hαx⟩
  have hL : ∀ γ' : B' →₀ ℝ, F16.xv Q.chi (Finsupp.mapDomain e γ') =
      Finsupp.mapDomain e (F16.xv χ' γ') -
        F16.CoxeterMatrix.geometricForm Q.M (Finsupp.mapDomain e (F16.xv χ' γ')) (F16.simpleRoot t) • ω t :=
    fun γ' => F64.Lift.lift Q ω hω t htw cs' χ' e he hrange hM hc γ'
  -- (iii): a label with b'_t = 0 comes from the parabolic, x_{b'} = e x'', s_t fixes it
  have part3 : ∀ b' : Q.B →₀ ℝ, IsBLabel Q.cs Q.chi Refl.S θ b' → b' t = 0 →
      ∃ b'' : B' →₀ ℝ, b'' ∈ F16.aPos cs' ∧ Finsupp.mapDomain e b'' = b' ∧
        F16.xv Q.chi b' = Finsupp.mapDomain e (F16.xv χ' b'') ∧
        F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple t) (F16.xv Q.chi b') = F16.xv Q.chi b' := by
    intro b' hb' hb't
    obtain ⟨b'', hb''A, hb''⟩ :=
      ((F49.link_neg_restrict Q.cs Q.chi t cs' χ' e he hrange hM hc).1 b' hb'.1).1 hb't
    obtain ⟨hωx, hαx⟩ := key b' hb'
    have hlift := hL b''
    rw [hb''] at hlift
    have hc0 : F16.CoxeterMatrix.geometricForm Q.M (Finsupp.mapDomain e (F16.xv χ' b'')) (F16.simpleRoot t) = 0 := by
      have h1 : F16.CoxeterMatrix.geometricForm Q.M (ω t) (F16.xv Q.chi b') = 0 := by
        rw [hωx, hb't, zero_div]
      rw [hlift, map_sub, map_smul, smul_eq_mul] at h1
      have h2 : F16.CoxeterMatrix.geometricForm Q.M (ω t) (Finsupp.mapDomain e (F16.xv χ' b'')) = 0 := by
        rw [F16.Glue.geometricForm_comm, F44.Orth.form_weight hω, hT.2.1]
      rw [h2, zero_sub, neg_eq_zero] at h1
      exact (mul_eq_zero.1 h1).resolve_right (F59.BaseApi.bh_form_fundWt_self_ne Q.cs hω t)
    have hxe : F16.xv Q.chi b' = Finsupp.mapDomain e (F16.xv χ' b'') := by
      rw [hlift, hc0, zero_smul, sub_zero]
    refine ⟨b'', hb''A, hb'', hxe, ?_⟩
    rw [F16.Glue.geometricRepresentation_simple_apply, hαx, hb't]
    simp
  have hmem : ∀ (φ : W' →* Q.G), (∀ k, φ (cs'.simple k) = Q.cs.simple (e k)) → ∀ g : W',
      φ g ∈ F16.parabolic Q.cs ({t}ᶜ : Set Q.B) := by
    intro φ hφ g
    induction g using CoxeterSystem.simple_induction_left cs' with
    | one =>
      rw [map_one]
      exact Subgroup.one_mem _
    | mul_simple_left g k ih =>
      rw [map_mul, hφ]
      exact Subgroup.mul_mem _ (F16.Glue.simple_mem_parabolic Q.cs
        (Set.mem_compl_singleton_iff.2 ((hrange (e k)).2 ⟨k, rfl⟩))) ih
  refine ⟨fun b hb => ?_, hL, fun b' hb' hb't => ?_, hWS.2.2.1, fun b' hb' hb't => ?_⟩
  · obtain ⟨hωx, hαx⟩ := key b hb
    constructor
    · rw [hWS.1, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hωx, hαx]
      ring
    · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hωx]
      ring
  · obtain ⟨b'', -, hb'', hxe, hst⟩ := part3 b' hb' hb't
    exact ⟨b'', hb'', hxe, hst⟩
  · obtain ⟨b'', hb''A, -, hxe, -⟩ := part3 b' hb' hb't
    constructor
    · intro u hu
      have hfixu : F16.CoxeterSystem.geometricRepresentation Q.cs u (ω t) = ω t :=
        (F59.BaseApi.fixer_fundWt Q.cs hω {t} u).2 hu t (Set.mem_singleton t)
      rw [← F44.Orth.form_weight hω _ t]
      conv_lhs => rw [← hfixu]
      rw [F16.Glue.geometricForm_geometricRepresentation, F44.Orth.form_weight hω, hxe, hT.2.1]
    · classical
      obtain ⟨ω', hω'⟩ := F59.BaseApi.exists_isFundWt cs'
      obtain ⟨g, j, hg⟩ := F64.RefDom.orbit_fundWt cs' χ' ω' hω' b'' hb''A
      obtain ⟨φ, hφ⟩ := F49.BaseApi.exists_lift Q.cs cs' e hM
      refine ⟨φ g, hmem φ hφ g, e j, (hrange (e j)).2 ⟨j, rfl⟩, 1 / 2, by norm_num, ?_⟩
      rw [hxe, F49.BaseApi.transport_apply Q.cs cs' e hM φ hφ g, hg, Finsupp.mapDomain_smul,
        F64.RefDom.omP_mapDomain Q ω hω t e he hrange hM ω' hω' j]

end Exports

end F64.RefOrbit
