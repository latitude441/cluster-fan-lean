/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base064.Basic
public import Library.Base059.BaseApi
public import Library.Base058.XjApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F64.Lift

open F1 F16 F18 F39 F59

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `t` white, `S - t` presented by `(cs', χ', e)`:  Route: its `hrange` is
`k ∉ {t} ↔ ...`: -/
theorem lift (Q : CoxFactor) (ω : Q.B → Q.B →₀ ℝ) (hω : IsFundWt Q.M ω) (t : Q.B) (htw : Q.chi.colour t = false)
    {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'} (cs' : CoxeterSystem M' W')
    (χ' : Bicolouring cs') (e : B' → Q.B) (he : Function.Injective e) (hrange : ∀ k, k ≠ t ↔ ∃ k', e k' = k)
    (hM : ∀ k l, M' k l = Q.M (e k) (e l)) (hc : ∀ k, χ'.colour k = Q.chi.colour (e k)) (γ' : B' →₀ ℝ) :
    F16.xv Q.chi (Finsupp.mapDomain e γ') =
      Finsupp.mapDomain e (F16.xv χ' γ') -
        F16.CoxeterMatrix.geometricForm Q.M (Finsupp.mapDomain e (F16.xv χ' γ')) (F16.simpleRoot t) • ω t := by
  apply F59.BaseApi.eq_of_form_simpleRoot Q.cs
  intro j
  rw [map_sub, map_smul, smul_eq_mul, hω t j]
  by_cases hj : j = t
  · rw [hj, if_pos rfl, mul_one]
    have h0 := (F58.XjApi.xv_white_perp Q.cs Q.chi {t}
      (fun i hi => by rw [Finset.mem_singleton.1 hi]; exact htw) e
      (fun k => by rw [Finset.mem_singleton]; exact hrange k) γ').1 t (Finset.mem_singleton_self t)
    rw [h0, F16.Glue.geometricForm_comm (Finsupp.mapDomain e (F16.xv χ' γ')) (F16.simpleRoot t), sub_self]
  · rw [if_neg hj, mul_zero, sub_zero]
    obtain ⟨k, rfl⟩ := (hrange j).1 hj
    have h0 := F58.XjApi.xv_decomp Q.cs Q.chi cs' χ' e he hM hc γ' k
    rw [map_sub, sub_eq_zero] at h0
    exact h0

/-- `om_t = ω_t / 2`: `t` white:
`x_{-α_t} = ½ ω_t - α_t`, `x_{α_t} = α_t - ½ ω_t`, `s_t x_{-α_t} = ½ ω_t`, `c_w ω_t = ω_t - 2 α_t`, `c_w α_t = -α_t`,
`s_t ω_t = ω_t - 2 α_t`.  Route: `x_{α_i} = -c_w(½ ω_i)`, `x_{-α_i} = c_w(½ ω_i)`; -/
theorem white_simple (Q : CoxFactor) (ω : Q.B → Q.B →₀ ℝ) (hω : IsFundWt Q.M ω) (t : Q.B)
    (htw : Q.chi.colour t = false) :
    F16.xv Q.chi (-F16.simpleRoot t) = (1 / 2 : ℝ) • ω t - F16.simpleRoot t ∧
      F16.xv Q.chi (F16.simpleRoot t) = F16.simpleRoot t - (1 / 2 : ℝ) • ω t ∧
      F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple t) (F16.xv Q.chi (-F16.simpleRoot t)) =
        (1 / 2 : ℝ) • ω t ∧
      F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (ω t) = ω t - (2 : ℝ) • F16.simpleRoot t ∧
      F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (F16.simpleRoot t) = -F16.simpleRoot t ∧
      F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple t) (ω t) = ω t - (2 : ℝ) • F16.simpleRoot t := by
  have hW2 := (F41.xv_simpleRoot Q.cs ⟨Q.chi.colour, Q.chi.comm⟩ ω hω).2 t htw
  have hneg : F16.xv Q.chi (-F16.simpleRoot t) =
      F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) ((1 / 2 : ℝ) • ω t) := hW2.2.2
  have hpos : F16.xv Q.chi (F16.simpleRoot t) =
      -F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) ((1 / 2 : ℝ) • ω t) := hW2.2.1
  have hcw : F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (ω t) =
      ω t - (2 : ℝ) • F16.simpleRoot t := F44.Orth.prod_weight_eq Q.cs Q.chi hω htw
  have hcwa : F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (F16.simpleRoot t) =
      -F16.simpleRoot t := by
    rw [F44.Bridge.prod_apply, Finset.sum_eq_single_of_mem t (Finset.mem_filter.2 ⟨Finset.mem_univ t, htw⟩)]
    · rw [F16.Glue.geometricForm_simpleRoot_self]
      module
    · intro i hi hit
      rw [F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi hit
        (by rw [(Finset.mem_filter.1 hi).2, htw]), mul_zero, zero_smul]
  have hst : ∀ v : Q.B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple t) v =
      v - (2 * F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot t) v) • F16.simpleRoot t :=
    F16.Glue.geometricRepresentation_simple_apply Q.cs t
  have hsw : F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple t) (ω t) =
      ω t - (2 : ℝ) • F16.simpleRoot t := by
    rw [hst, hω t t, if_pos rfl, mul_one]
  have hxneg : F16.xv Q.chi (-F16.simpleRoot t) = (1 / 2 : ℝ) • ω t - F16.simpleRoot t := by
    rw [hneg, map_smul, hcw, smul_sub, smul_smul]
    norm_num
  refine ⟨hxneg, ?_, ?_, hcw, hcwa, hsw⟩
  · rw [hpos, map_smul, hcw, smul_sub, smul_smul]
    norm_num
  · rw [hxneg, map_sub, map_smul, hsw, hst (F16.simpleRoot t), F16.Glue.geometricForm_simpleRoot_self]
    module

/-- `B(e u, e v) = B'(u, v)`; `(e v)_t = 0`;
`c_b (e v) = e (c'_b v)`; `c_w (e v) = e (c'_w v) - 2 B(α_t, e v) α_t` (`t` is the only node outside the range of `e`,
and it is white).  Route: -/
theorem transport (Q : CoxFactor) (t : Q.B) (htw : Q.chi.colour t = false)
    {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'} (cs' : CoxeterSystem M' W')
    (χ' : Bicolouring cs') (e : B' → Q.B) (he : Function.Injective e) (hrange : ∀ k, k ≠ t ↔ ∃ k', e k' = k)
    (hM : ∀ k l, M' k l = Q.M (e k) (e l)) (hc : ∀ k, χ'.colour k = Q.chi.colour (e k)) :
    (∀ u v : B' →₀ ℝ, F16.CoxeterMatrix.geometricForm Q.M (Finsupp.mapDomain e u) (Finsupp.mapDomain e v) =
        F16.CoxeterMatrix.geometricForm M' u v) ∧
      (∀ v : B' →₀ ℝ, (Finsupp.mapDomain e v) t = 0) ∧
      (∀ v : B' →₀ ℝ, F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod true) (Finsupp.mapDomain e v) =
        Finsupp.mapDomain e (F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod true) v)) ∧
      ∀ v : B' →₀ ℝ, F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (Finsupp.mapDomain e v) =
        Finsupp.mapDomain e (F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) v) -
          (2 * F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot t) (Finsupp.mapDomain e v)) • F16.simpleRoot t := by
  have hout : ∀ l, (∀ k, e k ≠ l) → l = t := by
    intro l hl
    by_contra hlt
    obtain ⟨k, hk⟩ := (hrange l).1 hlt
    exact hl k hk
  refine ⟨fun u v => ?_, fun v => ?_, fun v => ?_, fun v => ?_⟩
  · induction u using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [Finsupp.mapDomain_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hf, hg]
    | single k a =>
      rw [Finsupp.mapDomain_single, F59.BaseApi.bh_single_eq_smul, F59.BaseApi.bh_single_eq_smul, map_smul, map_smul,
        LinearMap.smul_apply, LinearMap.smul_apply, F49.BaseApi.form_mapDomain e hM k v]
  · apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨k, hk⟩
    exact ((hrange t).2 ⟨k, hk⟩) rfl
  · rw [F49.BaseApi.prod_mapDomain Q.cs Q.chi cs' χ' e he hM hc true v, Finset.filter_congr_decidable,
      Finset.sum_eq_zero, sub_zero]
    intro l hl
    obtain ⟨-, hlc, hle⟩ := Finset.mem_filter.1 hl
    rw [hout l hle, htw] at hlc
    exact absurd hlc Bool.false_ne_true
  · rw [F49.BaseApi.prod_mapDomain Q.cs Q.chi cs' χ' e he hM hc false v, Finset.filter_congr_decidable,
      Finset.sum_eq_single_of_mem t]
    all_goals first
      | exact Finset.mem_filter.2 ⟨Finset.mem_univ t, htw, fun k hk => ((hrange t).2 ⟨k, hk⟩) rfl⟩
      | exact fun l hl hlt => absurd (hout l (Finset.mem_filter.1 hl).2.2) hlt

/-- `θ'` (with `e ∘ θ' = θ ∘ e`) is a colour-preserving diagram involution
of the parabolic; `θ (e v) = e (θ' v)`; `θ α_t = α_t` and `θ ω_t = ω_t` (`θ t = t`).  Route: `he` for the involution;
`Finsupp.mapDomain_comp`; `Finsupp.mapDomain_single`;  (`θ` commutes with `c_b`, `c_w`, `c`,
`s_i` and `x`). -/
theorem theta_transport (Q : CoxFactor) (θ : Equiv.Perm Q.B) (hθ : IsColDiag Q θ) (hθ2 : θ * θ = 1)
    (ω : Q.B → Q.B →₀ ℝ) (hω : IsFundWt Q.M ω) (t : Q.B) (hθt : θ t = t)
    {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'} (cs' : CoxeterSystem M' W')
    (χ' : Bicolouring cs') (e : B' → Q.B) (he : Function.Injective e) (hrange : ∀ k, k ≠ t ↔ ∃ k', e k' = k)
    (hM : ∀ k l, M' k l = Q.M (e k) (e l)) (hc : ∀ k, χ'.colour k = Q.chi.colour (e k))
    (θ' : Equiv.Perm B') (hθ' : ∀ k, e (θ' k) = θ (e k)) :
    (∀ k l, M' (θ' k) (θ' l) = M' k l) ∧ (∀ k, χ'.colour (θ' k) = χ'.colour k) ∧ θ' * θ' = 1 ∧
      (∀ v : B' →₀ ℝ, Finsupp.mapDomain θ (Finsupp.mapDomain e v) = Finsupp.mapDomain e (Finsupp.mapDomain θ' v)) ∧
      Finsupp.mapDomain θ (F16.simpleRoot t) = F16.simpleRoot t ∧ Finsupp.mapDomain θ (ω t) = ω t := by
  refine ⟨fun k l => ?_, fun k => ?_, ?_, fun v => ?_, ?_, ?_⟩
  · rw [hM, hM, hθ', hθ', hθ.1]
  · rw [hc, hc, hθ', hθ.2]
  · apply Equiv.ext
    intro k
    apply he
    have h2 := Equiv.ext_iff.1 hθ2 (e k)
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at h2 ⊢
    rw [hθ', hθ', h2]
  · rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    congr 1
    funext k
    exact (hθ' k).symm
  · unfold F16.simpleRoot
    rw [Finsupp.mapDomain_single, hθt]
  · rw [F59.BaseApi.mapDomain_fundWt Q.cs hω θ hθ.1 t, hθt]

end Exports

end F64.Lift
