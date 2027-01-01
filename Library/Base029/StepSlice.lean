/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base029.Glue
public import Library.Base029.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F29

namespace StepSlice

section Coord

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- the coordinates of a class product, `[α_i] σ(χ.prod b) v = v_i - 2 B(α_i, v)` if `i` has colour `b`, and
`v_i` otherwise. -/
theorem prod_apply_coord [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool)
    (v : B →₀ ℝ) (i : B) :
    CoxeterSystem.geometricRepresentation cs (χ.prod b) v i =
      if χ.colour i = b then v i - 2 * CoxeterMatrix.geometricForm M (simpleRoot i) v else v i := by
  rw [Glue.prod_apply, Finsupp.sub_apply, Finsupp.finsetSum_apply]
  have hterm : ∀ k ∈ Finset.univ.filter (fun k => χ.colour k = b),
      ((2 * CoxeterMatrix.geometricForm M (simpleRoot k) v) • simpleRoot k) i =
        if k = i then 2 * CoxeterMatrix.geometricForm M (simpleRoot i) v else 0 := by
    intro k _
    rw [Finsupp.smul_apply, smul_eq_mul]
    by_cases hki : k = i
    · subst hki
      rw [ite_eq_left rfl, Glue.simpleRoot_apply_self, mul_one]
    · rw [ite_eq_right hki, Glue.simpleRoot_apply_of_ne (Ne.symm hki), mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hib : χ.colour i = b
  · have hmem : i ∈ Finset.univ.filter (fun k => χ.colour k = b) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hib⟩
    rw [ite_eq_left hmem, ite_eq_left hib]
  · have hmem : i ∉ Finset.univ.filter (fun k => χ.colour k = b) :=
      fun h => hib (Finset.mem_filter.mp h).2
    rw [ite_eq_right hmem, ite_eq_right hib, sub_zero]

/-- the label of a class product, `B(α_i, σ(χ.prod b) v) = B(α_i, v) - Σ_{colour k = b} 2 B(α_k, v) B(α_i, α_k)`. -/
theorem form_prod_apply [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) (v : B →₀ ℝ)
    (i : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (CoxeterSystem.geometricRepresentation cs (χ.prod b) v) =
      CoxeterMatrix.geometricForm M (simpleRoot i) v -
        ∑ k ∈ Finset.univ.filter (fun k => χ.colour k = b),
          2 * CoxeterMatrix.geometricForm M (simpleRoot k) v *
            CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot k) := by
  rw [Glue.prod_apply, map_sub, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul]

/-- `[α_i] (x - σ(c) x) = 2 B(α_i, x)` for `χ.colour i = false`. -/
theorem rho_white [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (x : B →₀ ℝ)
    {i : B} (hi : χ.colour i = false) :
    (x - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x) i =
      2 * CoxeterMatrix.geometricForm M (simpleRoot i) x := by
  have hne : ¬ χ.colour i = true := by
    simp [hi]
  rw [Finsupp.sub_apply, Glue.geometricRepresentation_mul_apply, prod_apply_coord, prod_apply_coord,
    ite_eq_right hne, ite_eq_left hi]
  ring

/-- `[α_i] (x - σ(c) x) = 2 B(α_i, σ(c_w) x)` for `χ.colour i = true`. -/
theorem rho_black [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (x : B →₀ ℝ)
    {i : B} (hi : χ.colour i = true) :
    (x - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x) i =
      2 * CoxeterMatrix.geometricForm M (simpleRoot i)
        (CoxeterSystem.geometricRepresentation cs (χ.prod false) x) := by
  have hne : ¬ χ.colour i = false := by
    simp [hi]
  rw [Finsupp.sub_apply, Glue.geometricRepresentation_mul_apply, prod_apply_coord, prod_apply_coord,
    ite_eq_left hi, ite_eq_right hne]
  ring

/-- if every white neighbour `k` of the black node `i` has
`B(α_k, x) = 0`, then `B(α_i, σ(c_w) x) = B(α_i, x)` (a white non-neighbour `k` has `B(α_i, α_k) = 0`). -/
theorem form_prod_false_eq [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (x : B →₀ ℝ) {i : B}
    (hi : χ.colour i = true)
    (hnb : ∀ k, χ.colour k = false → (coxeterGraph M).Adj i k →
      CoxeterMatrix.geometricForm M (simpleRoot k) x = 0) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (CoxeterSystem.geometricRepresentation cs (χ.prod false) x) =
      CoxeterMatrix.geometricForm M (simpleRoot i) x := by
  rw [form_prod_apply, Finset.sum_eq_zero, sub_zero]
  intro k hk
  have hkw : χ.colour k = false := (Finset.mem_filter.mp hk).2
  by_cases hadj : (coxeterGraph M).Adj i k
  · rw [hnb k hkw hadj]
    ring
  · have hik : i ≠ k := by
      rintro rfl
      rw [hi] at hkw
      exact Bool.noConfusion hkw
    rw [Glue.geometricForm_simpleRoot_of_not_adj hik hadj]
    ring

end Coord

section Comp

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- let `C` be closed under adjacency inside `{t}ᶜ`, and let `B(α_t, x) = 0` if `t` is white.  If `ρ = x - σ(c) x`
vanishes on `C`, then so do the labels `B(α_i, x)`, `i ∈ C`. -/
theorem labels_zero_of_rho_zero [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (x : B →₀ ℝ) (t : B)
    (htw : χ.colour t = false → CoxeterMatrix.geometricForm M (simpleRoot t) x = 0)
    (C : Set B) (hC : ∀ i ∈ C, ∀ i', i' ≠ t → (coxeterGraph M).Adj i i' → i' ∈ C)
    (hρC : ∀ i ∈ C, (x - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x) i = 0) :
    ∀ i ∈ C, CoxeterMatrix.geometricForm M (simpleRoot i) x = 0 := by
  have hwhite : ∀ i ∈ C, χ.colour i = false → CoxeterMatrix.geometricForm M (simpleRoot i) x = 0 := by
    intro i hi hiw
    have h := hρC i hi
    rw [rho_white cs χ x hiw] at h
    linarith
  intro i hi
  cases hcol : χ.colour i with
  | false => exact hwhite i hi hcol
  | true =>
    have h := hρC i hi
    rw [rho_black cs χ x hcol, form_prod_false_eq cs χ x hcol] at h
    · linarith
    · intro k hkw hadj
      by_cases hkt : k = t
      · subst hkt
        exact htw hkw
      · exact hwhite k (hC i hi k hkt hadj) hkw

/-- on a set `C` closed under adjacency inside `{t}ᶜ`, if the labels `B(α_i, x)`, `i ∈ C`,
vanish (and `B(α_t, x) = 0` when `t` is white), then `ρ = x - σ(c) x` vanishes on `C`. -/
theorem rho_zero_of_labels_zero [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (x : B →₀ ℝ) (t : B)
    (htw : χ.colour t = false → CoxeterMatrix.geometricForm M (simpleRoot t) x = 0)
    (C : Set B) (hC : ∀ i ∈ C, ∀ i', i' ≠ t → (coxeterGraph M).Adj i i' → i' ∈ C)
    (hlab : ∀ i ∈ C, CoxeterMatrix.geometricForm M (simpleRoot i) x = 0) :
    ∀ i ∈ C, (x - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x) i = 0 := by
  intro i hi
  cases hcol : χ.colour i with
  | false => rw [rho_white cs χ x hcol, hlab i hi, mul_zero]
  | true =>
    rw [rho_black cs χ x hcol, form_prod_false_eq cs χ x hcol, hlab i hi, mul_zero]
    intro k hkw hadj
    by_cases hkt : k = t
    · subst hkt
      exact htw hkw
    · exact hlab k (hC i hi k hkt hadj)

end Comp

section Orbit

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem rho_eq_smul [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (t : B) (m : ℕ) (hWD : Defs.WalkDropFacts cs χ) :
    ∃ w : W, CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) (ω t) -
        CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
          (CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) (ω t)) =
      (2 : ℝ) • CoxeterSystem.geometricRepresentation cs w (simpleRoot t) := by
  have hcx : CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
      (CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) (ω t)) =
      CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) (ω t) -
        (2 : ℝ) • CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m)
          (if χ.colour t = true then simpleRoot t
            else CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot t)) := by
    rw [← Glue.geometricRepresentation_mul_apply, ← pow_succ', pow_succ, Glue.geometricRepresentation_mul_apply,
      (hWD ω hω t).1, map_sub, map_smul]
  rw [hcx, sub_sub_cancel]
  by_cases hct : χ.colour t = true
  · refine ⟨(χ.prod true * χ.prod false) ^ m, ?_⟩
    rw [ite_eq_left hct]
  · refine ⟨(χ.prod true * χ.prod false) ^ m * χ.prod true, ?_⟩
    rw [ite_eq_right hct, Glue.geometricRepresentation_mul_apply]

/-- `B(ω_t, y) = y_t`. -/
theorem rho_apply_self [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (t : B) (m : ℕ)
    (hstep : CoxeterMatrix.geometricForm M (ω t)
        (CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ (m + 1)) (ω t)) =
      CoxeterMatrix.geometricForm M (ω t)
        (CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) (ω t))) :
    (CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) (ω t) -
        CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
          (CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) (ω t))) t = 0 := by
  rw [Glue.fundamentalWeight_form hω, Glue.fundamentalWeight_form hω, pow_succ',
    Glue.geometricRepresentation_mul_apply] at hstep
  rw [Finsupp.sub_apply, hstep, sub_self]

end Orbit

section Graph

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem reachable_of_ne_zero [Finite W] (cs : CoxeterSystem M W) (w : W) (t : B) (ρ : B →₀ ℝ)
    (hρ : ρ = (2 : ℝ) • CoxeterSystem.geometricRepresentation cs w (simpleRoot t)) (ht : ρ t = 0)
    {a b : B} (ha : ρ a ≠ 0) (hb : ρ b ≠ 0) (ha' : a ≠ t) (hb' : b ≠ t) :
    ((coxeterGraph M).induce {t}ᶜ).Reachable ⟨a, ha'⟩ ⟨b, hb'⟩ := by
  have hs : ρ.support = (CoxeterSystem.geometricRepresentation cs w (simpleRoot t)).support := by
    rw [hρ]
    exact Finsupp.support_smul_eq two_ne_zero
  have hconn := Glue.supp_connected cs w t
  rw [← hs] at hconn
  have hsub : (ρ.support : Set B) ⊆ {t}ᶜ := by
    intro i hi
    rw [Set.mem_compl_singleton_iff]
    rintro rfl
    exact (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hi)) ht
  have h1 := hconn.preconnected ⟨a, Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr ha)⟩
    ⟨b, Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hb)⟩
  exact h1.map ((coxeterGraph M).induceHomOfLE hsub).toHom

end Graph

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem stepSlice [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (t : B) (m : ℕ)
    (hstep : CoxeterMatrix.geometricForm M (ω t)
        (CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ (m + 1)) (ω t)) =
      CoxeterMatrix.geometricForm M (ω t)
        (CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) (ω t)))
    (x : B →₀ ℝ) (hx : x = CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) (ω t))
    (ρ : B →₀ ℝ) (hρ : ρ = x - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x)
    (hNF : Defs.NoFixFacts cs) (hWD : Defs.WalkDropFacts cs χ) :
    ρ ≠ 0 ∧ ρ t = 0 ∧ (∃ j, j ≠ t ∧ CoxeterMatrix.geometricForm M (simpleRoot j) x ≠ 0) ∧
      ∀ (j k : B) (hj : j ≠ t) (hk : k ≠ t), CoxeterMatrix.geometricForm M (simpleRoot j) x ≠ 0 → ρ k ≠ 0 →
        ((coxeterGraph M).induce {t}ᶜ).Reachable ⟨j, hj⟩ ⟨k, hk⟩ := by

  clear hNF

  obtain ⟨w, hw⟩ := rho_eq_smul cs χ hω t m hWD
  rw [← hx, ← hρ] at hw
  have ht0 := rho_apply_self cs χ hω t m hstep
  rw [← hx, ← hρ] at ht0

  have hroot : CoxeterSystem.geometricRepresentation cs w (simpleRoot t) ≠ 0 := by
    intro h
    apply Glue.simpleRoot_ne_zero t
    apply Glue.geometricRepresentation_apply_injective cs w
    rw [h, map_zero]
  have hρne : ρ ≠ 0 := by
    rw [hw]
    exact smul_ne_zero two_ne_zero hroot

  have htw : χ.colour t = false → CoxeterMatrix.geometricForm M (simpleRoot t) x = 0 := by
    intro hwt
    have h := rho_white cs χ x hwt
    rw [← hρ, ht0] at h
    linarith

  have hex : ∃ j, j ≠ t ∧ CoxeterMatrix.geometricForm M (simpleRoot j) x ≠ 0 := by
    by_contra hne
    push Not at hne
    apply hρne
    have hall := rho_zero_of_labels_zero cs χ x t htw {t}ᶜ
      (fun _ _ i' hi' _ => Set.mem_compl_singleton_iff.mpr hi')
      (fun i hi => hne i (Set.mem_compl_singleton_iff.mp hi))
    rw [← hρ] at hall
    ext i
    rw [Finsupp.zero_apply]
    by_cases hit : i = t
    · rw [hit, ht0]
    · exact hall i (Set.mem_compl_singleton_iff.mpr hit)
  refine ⟨hρne, ht0, hex, ?_⟩

  intro j k hj hk hjx hρk
  have hC : ∀ i ∈ {i : B | ∃ hi : i ≠ t, ((coxeterGraph M).induce {t}ᶜ).Reachable ⟨j, hj⟩ ⟨i, hi⟩},
      ∀ i', i' ≠ t → (coxeterGraph M).Adj i i' →
        i' ∈ {i : B | ∃ hi : i ≠ t, ((coxeterGraph M).induce {t}ᶜ).Reachable ⟨j, hj⟩ ⟨i, hi⟩} := by
    rintro i ⟨hi, hr⟩ i' hi' hadj
    exact ⟨hi', hr.trans (SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr hadj))⟩
  have hjC : j ∈ {i : B | ∃ hi : i ≠ t, ((coxeterGraph M).induce {t}ᶜ).Reachable ⟨j, hj⟩ ⟨i, hi⟩} :=
    ⟨hj, SimpleGraph.Reachable.refl _⟩
  have hk' : ∃ k' ∈ {i : B | ∃ hi : i ≠ t, ((coxeterGraph M).induce {t}ᶜ).Reachable ⟨j, hj⟩ ⟨i, hi⟩},
      ρ k' ≠ 0 := by
    by_contra hne
    push Not at hne
    rw [hρ] at hne
    exact hjx (labels_zero_of_rho_zero cs χ x t htw _ hC hne j hjC)
  obtain ⟨k', ⟨hk't, hrk'⟩, hρk'⟩ := hk'
  exact hrk'.trans (reachable_of_ne_zero cs w t ρ hw ht0 hρk' hρk hk't hk)

end Exports

end StepSlice

end F29
