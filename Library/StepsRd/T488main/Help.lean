/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base020.Main
public import Library.Base032.Main
public import Library.Base016.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT488Aux

open Real

section Core

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem thetaV_eq_mapDomain (δ : Equiv.Perm B) (a : B →₀ ℝ) : F20.thetaV δ a = Finsupp.mapDomain δ a := by
  simp only [F20.thetaV, Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain]

/-- `B(γ, ω_t) = γ_t` for a family of fundamental weights `ω` (`B(α_j, ω_i) = δ_ij`). -/
theorem form_fw [DecidableEq B] {ω : B → B →₀ ℝ} (hω : F20.IsFundamentalWeights M ω) (γ : B →₀ ℝ) (t : B) :
    F20.CoxeterMatrix.geometricForm M γ (ω t) = γ t := by
  induction γ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, LinearMap.add_apply, hf, hg, Finsupp.add_apply]
  | single i r =>
    have h1 : (Finsupp.single i r : B →₀ ℝ) = r • F20.simpleRoot i := by
      simp [F20.simpleRoot]
    rw [h1, map_smul, LinearMap.smul_apply, hω t i, smul_eq_mul, Finsupp.smul_apply, F20.simpleRoot,
      Finsupp.single_apply, smul_eq_mul]

/-- Along a walk, `x_{q_{k+1}(t')} = s • σ(g) ω_{t'}` with `s ≠ 0` and `g` the same for every `t'` of the colour of `t`. -/
theorem walk_x [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : F20.IsIrreducible M)
    (χ : F20.Bicolouring cs) {ω : B → B →₀ ℝ} (hω : F20.IsFundamentalWeights M ω) (t : B) (k : ℕ)
    (hk : k + 1 ≤ χ.order + 2) :
    ∃ (s : ℝ) (g : W), s ≠ 0 ∧ ∀ t' : B, χ.colour t' = χ.colour t →
      F20.xv χ (F20.qWalk χ t' k) = s • F20.CoxeterSystem.geometricRepresentation cs g (ω t') := by
  have hV := fun t' m => F20.path_V cs hirr χ (F32.Glue.hred20 cs hirr χ) (F32.Glue.hsc20 cs) ω hω t' m
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' k
  · have e : 2 * m + 1 - 1 = k := by omega
    have hle : 2 * m + 1 ≤ χ.order + 2 := by omega
    cases hc : χ.colour t
    · refine ⟨1 / 2, (χ.prod true * χ.prod false) ^ m * χ.prod false, by norm_num, fun t' ht' => ?_⟩
      have := ((hV t' m).1 ht').1 hle
      rw [e] at this; exact this
    · refine ⟨-(1 / 2), ((χ.prod true * χ.prod false) ^ m)⁻¹, by norm_num, fun t' ht' => ?_⟩
      have := ((hV t' m).2 ht').1 hle
      rw [e] at this; rw [this, neg_smul]
  · have e : 2 * m + 2 - 1 = k := by omega
    have hle : 2 * m + 2 ≤ χ.order + 2 := by omega
    cases hc : χ.colour t
    · refine ⟨-(1 / 2), ((χ.prod true * χ.prod false) ^ m)⁻¹ * χ.prod false, by norm_num, fun t' ht' => ?_⟩
      have := ((hV t' m).1 ht').2 hle
      rw [e] at this; rw [this, neg_smul]
    · refine ⟨1 / 2, (χ.prod true * χ.prod false) ^ m, by norm_num, fun t' ht' => ?_⟩
      have := ((hV t' m).2 ht').2 hle
      rw [e] at this; exact this

/-- for a colour-preserving diagram automorphism `δ` (any order),
`a ∈ Φ_{≥-1}` and a root `β`, `(β, x_a + x_{δ a}) = 0` gives `(β, x_a) = 0` and `(β, x_{δ a}) = 0`. -/
theorem sc_core [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : F20.IsIrreducible M)
    (χ : F20.Bicolouring cs) (δ : Equiv.Perm B) (hM : ∀ i j, M (δ i) (δ j) = M i j)
    (hχ : ∀ i, χ.colour (δ i) = χ.colour i) (a : B →₀ ℝ) (ha : a ∈ F20.aPos cs) (β : B →₀ ℝ)
    (hβ : β ∈ F20.roots cs)
    (h : F20.CoxeterMatrix.geometricForm M β (F20.xv χ a + F20.xv χ (F20.thetaV δ a)) = 0) :
    F20.CoxeterMatrix.geometricForm M β (F20.xv χ a) = 0 ∧
      F20.CoxeterMatrix.geometricForm M β (F20.xv χ (F20.thetaV δ a)) = 0 := by
  obtain ⟨ω, hω⟩ := F20.Glue.exists_isFundamentalWeights cs
  obtain ⟨t, j, hj1, hj2, hq⟩ :=
    (F20.path_E cs hirr χ (F32.Glue.hred20 cs hirr χ) (F32.Glue.hsc20 cs)).1 a ha
  have hδq : F20.thetaV δ a = F20.qWalk χ (δ t) (j - 1) := by
    rw [← hq]; exact F20.twPath_a cs χ δ hM hχ t (j - 1)
  obtain ⟨s, g, hs, hx⟩ := walk_x cs hirr χ hω t (j - 1) (by omega)
  have h1 : F20.xv χ a = s • F20.CoxeterSystem.geometricRepresentation cs g (ω t) := by
    rw [← hq]; exact hx t rfl
  have h2 : F20.xv χ (F20.thetaV δ a) = s • F20.CoxeterSystem.geometricRepresentation cs g (ω (δ t)) := by
    rw [hδq]; exact hx (δ t) (hχ t)
  set γ := F20.CoxeterSystem.geometricRepresentation cs g⁻¹ β with hγdef
  have hγ : γ ∈ F20.roots cs := F20.Glue.geometricRepresentation_mem_roots cs g⁻¹ hβ
  have hB : ∀ u : B →₀ ℝ, F20.CoxeterMatrix.geometricForm M β
      (s • F20.CoxeterSystem.geometricRepresentation cs g u) = s * F20.CoxeterMatrix.geometricForm M γ u := by
    intro u
    rw [map_smul, smul_eq_mul, ← F20.Glue.geometricForm_geometricRepresentation cs g⁻¹ β
      (F20.CoxeterSystem.geometricRepresentation cs g u), F20.Glue.geometricRepresentation_inv_apply_apply]
  have hsum : γ t + γ (δ t) = 0 := by
    rw [h1, h2, map_add, hB, hB, form_fw hω, form_fw hω, ← mul_add] at h
    exact (mul_eq_zero.mp h).resolve_left hs
  have hz : γ t = 0 ∧ γ (δ t) = 0 := by
    rcases (F20.Glue.root_nonneg_or_nonpos cs γ hγ).1 with hn | hn
    · have e1 := hn t; have e2 := hn (δ t)
      exact ⟨by linarith, by linarith⟩
    · have e1 := hn t; have e2 := hn (δ t)
      exact ⟨by linarith, by linarith⟩
  rw [h1, h2, hB, hB, form_fw hω, form_fw hω, hz.1, hz.2]
  simp

end Core

end HXT488Aux
