/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base059.BaseApi
public import Library.Base059.Orb

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F59.Zero

open F1 F16 F18 F39

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Helpers

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

private lemma xv_Rphi [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    ∃ (ε : ℝ) (g : W), ε ≠ 0 ∧ F16.xv χ (F16.Rphi χ a) =
      ε • F16.CoxeterSystem.geometricRepresentation cs g (F16.xv χ a) := by
  unfold F16.Rphi
  split_ifs with h1 h2
  · refine ⟨-1, 1, by norm_num, ?_⟩
    rw [F59.BaseApi.xv_neg cs χ, F16.Glue.geometricRepresentation_one_apply]
    simp
  · refine ⟨-1, 1, by norm_num, ?_⟩
    rw [F59.BaseApi.xv_neg cs χ, F16.Glue.geometricRepresentation_one_apply]
    simp
  · refine ⟨1, χ.prod true * χ.prod false, one_ne_zero, ?_⟩
    rw [F59.BaseApi.xv_cox cs χ, one_smul]

/-- `x_{-α_i}` is `± σ(g) (1/2) ω_i`. -/
private lemma xv_neg_simple [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundWt M ω) (i : B) :
    (χ.colour i = true → F16.xv χ (-F16.simpleRoot i) = -((1 / 2 : ℝ) • ω i)) ∧
    (χ.colour i = false → F16.xv χ (-F16.simpleRoot i) =
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) ((1 / 2 : ℝ) • ω i)) := by
  have h := F41.xv_simpleRoot cs (⟨χ.colour, χ.comm⟩ : F41.Bicolouring cs) ω hω
  exact ⟨fun hi => (h.1 i hi).2, fun hi => (h.2 i hi).2.2⟩

/-- along an `R`-orbit into `-Π`, `x_a = ε σ(g) ω_u`. -/
private lemma xv_form_of_iterate [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundWt M ω) :
    ∀ (k : ℕ) (a : B →₀ ℝ) (i : B), (F16.Rphi χ)^[k] a = -F16.simpleRoot i →
      ∃ (ε : ℝ) (g : W) (u : B), ε ≠ 0 ∧
        F16.xv χ a = ε • F16.CoxeterSystem.geometricRepresentation cs g (ω u) := by
  intro k
  induction k with
  | zero =>
    intro a i h
    simp only [Function.iterate_zero, id_eq] at h
    subst h
    obtain ⟨hb, hw⟩ := xv_neg_simple cs χ hω i
    cases hci : χ.colour i
    · refine ⟨1 / 2, χ.prod false, i, by norm_num, ?_⟩
      rw [hw hci, map_smul]
    · refine ⟨-(1 / 2), 1, i, by norm_num, ?_⟩
      rw [hb hci, F16.Glue.geometricRepresentation_one_apply]
      simp
  | succ k ih =>
    intro a i h
    rw [Function.iterate_succ_apply] at h
    obtain ⟨ε', g', u, hε', hx'⟩ := ih (F16.Rphi χ a) i h
    obtain ⟨ε, g, hε, hx⟩ := xv_Rphi cs χ a
    refine ⟨ε⁻¹ * ε', g⁻¹ * g', u, mul_ne_zero (inv_ne_zero hε) hε', ?_⟩
    have h1 : F16.xv χ a = ε⁻¹ • F16.CoxeterSystem.geometricRepresentation cs g⁻¹
        (F16.xv χ (F16.Rphi χ a)) := by
      rw [hx, map_smul, F16.Glue.geometricRepresentation_inv_apply_apply, smul_smul,
        inv_mul_cancel₀ hε, one_smul]
    rw [h1, hx', map_smul, F16.Glue.geometricRepresentation_mul_apply, smul_smul]

end Helpers

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- for every finite irreducible `W`, either colouring, `F` and
colour-preserving diagram involution `θ`. -/
theorem zero (Q : CoxFactor) (F : Refl) (θ : Equiv.Perm Q.B) (hθ : IsColDiag Q θ) (hθ2 : θ * θ = 1)
    (ω : Q.B → Q.B →₀ ℝ) (hω : IsFundWt Q.M ω) (hB : ∃ b' : Q.B →₀ ℝ, IsBLabel Q.cs Q.chi F θ b') :
    (∀ i, Q.chi.colour (F16.opp Q.cs Set.univ i) = Q.chi.colour i) ∧ Q.chi.order % 2 = 0 ∧
      ∀ a : Q.B →₀ ℝ, IsALabel Q.chi F θ a → ∀ t : Q.B, HasType Q.cs Q.chi ω a t →
        Q.chi.colour t = !F39.reflColour F ∧ θ t = t := by
  classical
  obtain ⟨b', hb1, hb2, hb3⟩ := hB

  have hsign : labSign Q.chi F b' = -1 := by
    unfold labSign
    simp [hb3]
  obtain ⟨w, hw⟩ := F59.BaseApi.xv_Fp Q.cs Q.chi F θ hθ.1 hθ.2 hb1
  rw [hb2, hsign] at hw

  obtain ⟨k, i₀, hk⟩ := (F49.rot_neg Q.cs Q.chi).1 b' hb1
  obtain ⟨ε, g, u, hε, hx⟩ := xv_form_of_iterate Q.cs Q.chi hω k b' i₀ hk
  obtain ⟨φ, hφ⟩ := F49.BaseApi.exists_lift Q.cs Q.cs θ (fun k l => (hθ.1 k l).symm)
  have hmd : Finsupp.mapDomain θ (F16.xv Q.chi b') =
      ε • F16.CoxeterSystem.geometricRepresentation Q.cs (φ g) (ω (θ u)) := by
    rw [hx, Finsupp.mapDomain_smul, ← F59.BaseApi.mapDomain_fundWt Q.cs hω θ hθ.1 u,
      F49.BaseApi.transport_apply Q.cs Q.cs θ (fun k l => (hθ.1 k l).symm) φ hφ g]
  rw [hmd, hx] at hw

  have h2 : F16.CoxeterSystem.geometricRepresentation Q.cs g (ω u) =
      -F16.CoxeterSystem.geometricRepresentation Q.cs (w * φ g) (ω (θ u)) := by
    apply smul_right_injective _ hε
    show ε • _ = ε • _
    rw [hw, map_smul, F16.Glue.geometricRepresentation_mul_apply, smul_neg, neg_one_smul]
  set v := F16.opp Q.cs Set.univ (θ u) with hv
  have hvv : F16.opp Q.cs Set.univ v = θ u := F59.BaseApi.opp_opp Q.cs Set.univ (Set.mem_univ _)
  have hlong := F59.BaseApi.longest_fundWt Q.cs hω v
  rw [hvv] at hlong
  have h3 : F16.CoxeterSystem.geometricRepresentation Q.cs
      (g⁻¹ * (w * φ g * F16.longest Q.cs Set.univ)) ((1 : ℝ) • ω v) = (1 : ℝ) • ω u := by
    rw [one_smul, one_smul, F16.Glue.geometricRepresentation_mul_apply,
      F16.Glue.geometricRepresentation_mul_apply, hlong, map_neg, ← h2,
      F16.Glue.geometricRepresentation_inv_apply_apply]
  have hιu : v = u := (F59.BaseApi.fundWt_type_unique Q.cs hω one_pos one_pos h3).1

  have heven : Q.chi.order % 2 = 0 := by
    by_contra hne
    have hodd : Odd Q.chi.order := Nat.odd_iff.mpr (by omega)
    have hcc := (F9.lemmaCC Q.cs ((F16.Glue.isIrreducible_iff_F9 Q.M).mp Q.irr)
      (F16.Glue.toF9 Q.chi)).2.1
    rw [← F16.Glue.order_eq_F9] at hcc
    have h4 := hcc.mp hodd (θ u)
    apply h4
    change Q.chi.colour (F16.opp Q.cs Set.univ (θ u)) = Q.chi.colour (θ u)
    rw [← hv, hιu, hθ.2 u]
  have hcol := (F59.Orb.orb_c Q).mpr heven
  refine ⟨hcol, heven, ?_⟩

  rintro a ⟨i, hi, hθi, rfl⟩ t ⟨u₀, c, hc, h⟩
  obtain ⟨hb, hwh⟩ := xv_neg_simple Q.cs Q.chi hω i
  cases hci : Q.chi.colour i
  · rw [hwh hci] at h
    have h' : F16.CoxeterSystem.geometricRepresentation Q.cs (u₀ * Q.chi.prod false)
        ((1 / 2 : ℝ) • ω i) = c • ω t := by
      rw [F16.Glue.geometricRepresentation_mul_apply]; exact h
    have hit : i = t := (F59.BaseApi.fundWt_type_unique Q.cs hω (by norm_num) hc h').1
    subst hit
    exact ⟨hi, hθi⟩
  · rw [hb hci] at h
    have h' : F16.CoxeterSystem.geometricRepresentation Q.cs (u₀ * F16.longest Q.cs Set.univ)
        ((1 / 2 : ℝ) • ω (F16.opp Q.cs Set.univ i)) = c • ω t := by
      rw [F16.Glue.geometricRepresentation_mul_apply, map_smul, F59.BaseApi.longest_fundWt Q.cs hω,
        F59.BaseApi.opp_opp Q.cs Set.univ (Set.mem_univ _), smul_neg]
      exact h
    have hit : F16.opp Q.cs Set.univ i = t := (F59.BaseApi.fundWt_type_unique Q.cs hω (by norm_num) hc h').1
    subst hit
    refine ⟨?_, ?_⟩
    · exact (hcol i).trans hi
    · have h5 := F59.BaseApi.opp_diag Q.cs θ hθ.1 Set.univ (fun _ => Iff.rfl) (Set.mem_univ i)
      rw [hθi] at h5
      exact h5.symm

end Exports

end F59.Zero
