/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base070.Basic
public import Library.Base008.Main
public import Library.Base013.MainOpt
public import Library.Base059.BaseApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F70.Line

open F1 F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- the `(-1)`-line of `w` spanned by `q` transports to the `(-1)`-line of `a w a⁻¹` spanned by `σ(a) q`. -/
private theorem line_conj (cs : CoxeterSystem M W) (w a : W) (q : B →₀ ℝ)
    (hline : ∀ x : B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs w x = -x ↔ ∃ t : ℝ, x = t • q) :
    ∀ x : B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs (a * w * a⁻¹) x = -x ↔
      ∃ t : ℝ, x = t • F16.CoxeterSystem.geometricRepresentation cs a q := by
  intro x
  rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply]
  constructor
  · intro hx
    have h1 : F16.CoxeterSystem.geometricRepresentation cs w
        (F16.CoxeterSystem.geometricRepresentation cs a⁻¹ x) =
        -F16.CoxeterSystem.geometricRepresentation cs a⁻¹ x := by
      have h := congrArg (F16.CoxeterSystem.geometricRepresentation cs a⁻¹) hx
      rwa [F16.Glue.geometricRepresentation_inv_apply_apply, map_neg] at h
    obtain ⟨t, ht⟩ := (hline _).1 h1
    refine ⟨t, ?_⟩
    have h := congrArg (F16.CoxeterSystem.geometricRepresentation cs a) ht
    rwa [F16.Glue.geometricRepresentation_apply_inv_apply, map_smul] at h
  · rintro ⟨t, rfl⟩
    have hq : F16.CoxeterSystem.geometricRepresentation cs w q = -q := (hline q).2 ⟨1, (one_smul ℝ q).symm⟩
    rw [map_smul, F16.Glue.geometricRepresentation_inv_apply_apply, map_smul, hq, map_smul, map_neg, smul_neg]

/-- `w₀⁻¹ = w₀` (finite `W`). -/
private theorem longest_inv [Finite W] (cs : CoxeterSystem M W) :
    (F16.longest cs Set.univ)⁻¹ = F16.longest cs Set.univ :=
  inv_eq_of_mul_eq_one_right (F59.BaseApi.longest_mul_self cs Set.univ)

/-- `σ(w₀) σ(w₀) y = y` (finite `W`). -/
private theorem longest_longest_apply [Finite W] (cs : CoxeterSystem M W) (y : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ)
      (F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) y) = y := by
  rw [← F16.Glue.geometricRepresentation_mul_apply, F59.BaseApi.longest_mul_self cs Set.univ,
    F16.Glue.geometricRepresentation_one_apply]

theorem minus_line [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (ω : B → B →₀ ℝ) (hω : F59.IsFundWt M ω) (w : W) (q : B →₀ ℝ) (hq : q ≠ 0)
    (hline : ∀ x : B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs w x = -x ↔ ∃ t : ℝ, x = t • q) :
    ∃ (a : W) (i : B) (c : ℝ), 0 < c ∧
      ((F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (ω i) = -ω i ∧
          F16.CoxeterSystem.geometricRepresentation cs a q = c • ω i) ∨
        ∃ i' : B, i' ≠ i ∧
          F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (ω i) = -ω i' ∧
          F16.CoxeterSystem.geometricRepresentation cs a q = c • (ω i + ω i') ∧
          F16.CoxeterSystem.geometricRepresentation cs (a * w * a⁻¹) (ω i - ω i') = ω i - ω i') := by
  classical
  obtain ⟨a, ha⟩ := F8.exists_mem_closedChamber cs q
  have hcl : ∀ j, 0 ≤ F16.CoxeterMatrix.geometricForm M (F16.simpleRoot j)
      (F16.CoxeterSystem.geometricRepresentation cs a q) := ha
  have hl' := line_conj cs w a q hline
  obtain ⟨w', hw'⟩ : ∃ w' : W, a * w * a⁻¹ = w' := ⟨_, rfl⟩
  rw [hw'] at hl'
  have hq'neg : F16.CoxeterSystem.geometricRepresentation cs w' (F16.CoxeterSystem.geometricRepresentation cs a q) =
      -F16.CoxeterSystem.geometricRepresentation cs a q :=
    (hl' _).2 ⟨1, (one_smul ℝ _).symm⟩
  -- (3) `σ(w₀ w') q' = -σ(w₀) q'` is in the closed chamber, hence equals `q'`
  have hclosed2 : ∀ j, 0 ≤ F16.CoxeterMatrix.geometricForm M (F16.simpleRoot j)
      (F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ * w')
        (F16.CoxeterSystem.geometricRepresentation cs a q)) := by
    intro j
    rw [F16.Glue.geometricRepresentation_mul_apply, hq'neg, map_neg, map_neg, F59.BaseApi.bh_form_sigma_right,
      longest_inv, F59.BaseApi.longest_simpleRoot cs Set.univ (Set.mem_univ j)]
    simp only [map_neg, LinearMap.neg_apply, neg_neg]
    exact hcl _
  have hfix : F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ * w')
      (F16.CoxeterSystem.geometricRepresentation cs a q) = F16.CoxeterSystem.geometricRepresentation cs a q :=
    F8.eq_of_mem_closedChamber cs ha hclosed2
  have hσw0q : F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ)
      (F16.CoxeterSystem.geometricRepresentation cs a q) = -F16.CoxeterSystem.geometricRepresentation cs a q := by
    have h := hfix
    rw [F16.Glue.geometricRepresentation_mul_apply, hq'neg, map_neg] at h
    exact neg_eq_iff_eq_neg.mp h
  -- (4) `w₀ w'` lies in the parabolic subgroup of the walls of `q'`, which fixes `ω_t` for `t ∈ I`
  have hpar := (F8.fix_iff_mem_parabolic cs ha _).1 hfix
  let I : Set B := {i | F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i)
    (F16.CoxeterSystem.geometricRepresentation cs a q) ≠ 0}
  have hset : Iᶜ = F8.wallIndices M (F16.CoxeterSystem.geometricRepresentation cs a q) := by
    ext i
    exact Iff.intro (fun h => by exact not_not.mp h) (fun h => by exact not_not.mpr h)
  have hpar' : F16.longest cs Set.univ * w' ∈ F16.parabolic cs Iᶜ := by
    rw [hset]
    exact hpar
  have hfixω := (F59.BaseApi.fixer_fundWt cs hω I _).2 hpar'
  have hw'ω : ∀ t ∈ I, F16.CoxeterSystem.geometricRepresentation cs w' (ω t) =
      -ω (F16.opp cs Set.univ t) := by
    intro t ht
    have h := hfixω t ht
    rw [F16.Glue.geometricRepresentation_mul_apply] at h
    have h2 := congrArg (F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ)) h
    rwa [longest_longest_apply, F59.BaseApi.longest_fundWt cs hω] at h2
  -- (5) a node `i` with `c_i > 0`
  have hne : ∃ i, F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i)
      (F16.CoxeterSystem.geometricRepresentation cs a q) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have h0 : F16.CoxeterSystem.geometricRepresentation cs a q = 0 :=
      F59.BaseApi.eq_of_form_simpleRoot cs (fun j => by rw [hcon j, map_zero])
    apply hq
    have h := congrArg (F16.CoxeterSystem.geometricRepresentation cs a⁻¹) h0
    rwa [F16.Glue.geometricRepresentation_inv_apply_apply, map_zero] at h
  obtain ⟨i, hi⟩ := hne
  have hci : 0 < F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i)
      (F16.CoxeterSystem.geometricRepresentation cs a q) := lt_of_le_of_ne (hcl i) (Ne.symm hi)
  obtain ⟨i', hi'⟩ : ∃ i' : B, F16.opp cs Set.univ i = i' := ⟨_, rfl⟩
  have hii : F16.opp cs Set.univ i' = i := by
    rw [← hi']
    exact F59.BaseApi.opp_opp cs Set.univ (Set.mem_univ i)
  have hci' : F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i')
      (F16.CoxeterSystem.geometricRepresentation cs a q) =
      F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i)
      (F16.CoxeterSystem.geometricRepresentation cs a q) := by
    have h1 : F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i')
        (F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ)
          (F16.CoxeterSystem.geometricRepresentation cs a q)) =
        -F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i')
          (F16.CoxeterSystem.geometricRepresentation cs a q) := by
      rw [hσw0q, map_neg]
    rw [F59.BaseApi.bh_form_sigma_right, longest_inv,
      F59.BaseApi.longest_simpleRoot cs Set.univ (Set.mem_univ i'), hii] at h1
    simp only [map_neg, LinearMap.neg_apply] at h1
    linarith
  have hiI : i ∈ I := hi
  have hi'I : i' ∈ I := by
    show _ ≠ 0
    rw [hci']
    exact hi
  have hsum : F16.CoxeterSystem.geometricRepresentation cs w' (ω i + ω i') = -(ω i + ω i') := by
    rw [map_add, hw'ω i hiI, hw'ω i' hi'I, hi', hii]
    abel
  obtain ⟨t, ht⟩ := (hl' _).1 hsum
  have hpair : F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (ω i + ω i') =
      t * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (F16.CoxeterSystem.geometricRepresentation cs a q) := by
    rw [ht, map_smul, smul_eq_mul]
  have hωii : F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (ω i) = 1 := by
    rw [hω i i, if_pos rfl]
  have hωi' : 0 ≤ F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (ω i') := by
    rw [hω i' i]
    split_ifs <;> norm_num
  have htpos : 0 < t := by
    have h : 0 < t * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i)
        (F16.CoxeterSystem.geometricRepresentation cs a q) := by
      rw [← hpair, map_add]
      linarith
    by_contra hneg
    have : t * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i)
        (F16.CoxeterSystem.geometricRepresentation cs a q) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) (le_of_lt hci)
    linarith
  have hq'eq : F16.CoxeterSystem.geometricRepresentation cs a q = t⁻¹ • (ω i + ω i') := by
    rw [ht, smul_smul, inv_mul_cancel₀ (ne_of_gt htpos), one_smul]
  by_cases hii' : i' = i
  · refine ⟨a, i, t⁻¹ * 2, mul_pos (inv_pos.mpr htpos) two_pos, Or.inl ⟨?_, ?_⟩⟩
    · rw [F59.BaseApi.longest_fundWt cs hω, hi', hii']
    · rw [hq'eq, hii', ← two_smul ℝ (ω i), smul_smul]
  · refine ⟨a, i, t⁻¹, inv_pos.mpr htpos, Or.inr ⟨i', hii', ?_, hq'eq, ?_⟩⟩
    · rw [F59.BaseApi.longest_fundWt cs hω, hi']
    · rw [hw', map_sub, hw'ω i hiI, hw'ω i' hi'I, hi', hii]
      abel

theorem eMinus_one_coxeterLine [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (ω : B → B →₀ ℝ) (hω : F59.IsFundWt M ω) (w : W)
    (hneg : ∃ z : W, ∀ y : B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs z y = -y)
    (hem : Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w + 1)) = 1) :
    ∃ (a : W) (i : B), ∀ x : B →₀ ℝ,
      F16.CoxeterSystem.geometricRepresentation cs w x = -x ↔
        ∃ t : ℝ, x = t • F16.CoxeterSystem.geometricRepresentation cs a (ω i) := by
  classical
  have := Module.Free.of_divisionRing ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w + 1))
  obtain ⟨v, hv0, hv⟩ := (finrank_eq_one_iff' (K := ℝ)
    (V := LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w + 1))).1 hem
  have hvker : F16.CoxeterSystem.geometricRepresentation cs w (v : B →₀ ℝ) + (v : B →₀ ℝ) = 0 := by
    have h := v.2
    rwa [LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply] at h
  have hq : (v : B →₀ ℝ) ≠ 0 := fun h => hv0 (Subtype.ext h)
  have hline : ∀ x : B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs w x = -x ↔
      ∃ t : ℝ, x = t • (v : B →₀ ℝ) := by
    intro x
    constructor
    · intro hx
      have hxk : x ∈ LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w + 1) := by
        rw [LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply, hx, neg_add_cancel]
      obtain ⟨c, hc⟩ := hv ⟨x, hxk⟩
      refine ⟨c, ?_⟩
      have h := congrArg Subtype.val hc
      rw [Submodule.coe_smul] at h
      exact h.symm
    · rintro ⟨t, rfl⟩
      rw [map_smul, eq_neg_of_add_eq_zero_left hvker, smul_neg]
  obtain ⟨a, i, c, hc, hcase⟩ := minus_line cs ω hω w (v : B →₀ ℝ) hq hline
  -- `σ(w₀) = -1` when `-1 ∈ W`: `σ(z w₀)` maps an open point into the open chamber
  obtain ⟨z, hz⟩ := hneg
  have hlong : ∀ y : B →₀ ℝ,
      F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) y = -y := by
    have hL : F8.IsLongest cs Set.univ (F16.longest cs Set.univ) :=
      F13.Glue.isLongest_longest cs Set.univ inferInstance
    have hp : (∑ j, ω j) ∈ F8.openChamber M := by
      intro j
      show 0 < F16.CoxeterMatrix.geometricForm M (F16.simpleRoot j) (∑ k, ω k)
      have hω' : ∀ k, F16.CoxeterMatrix.geometricForm M (F16.simpleRoot j) (ω k) = if j = k then 1 else 0 :=
        fun k => hω k j
      rw [map_sum]
      simp only [hω', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      norm_num
    have himg : F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (∑ j, ω j) ∈
        (fun x => F8.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) x) '' F8.openChamber M :=
      ⟨_, hp, rfl⟩
    rw [F8.longest_openChamber cs _ hL] at himg
    have h2 : F8.CoxeterSystem.geometricRepresentation cs (z * F16.longest cs Set.univ) (∑ j, ω j) ∈
        F8.openChamber M := by
      show ∀ j, 0 < F16.CoxeterMatrix.geometricForm M (F16.simpleRoot j)
        (F16.CoxeterSystem.geometricRepresentation cs (z * F16.longest cs Set.univ) (∑ j, ω j))
      rw [F16.Glue.geometricRepresentation_mul_apply, hz]
      exact himg
    have h1 : z * F16.longest cs Set.univ = 1 := F8.eq_one_of_mem_openChamber cs hp h2
    intro y
    rw [eq_inv_of_mul_eq_one_right h1]
    have h := hz (F16.CoxeterSystem.geometricRepresentation cs z⁻¹ y)
    rw [F16.Glue.geometricRepresentation_apply_inv_apply] at h
    exact (neg_eq_iff_eq_neg.mpr h).symm
  rcases hcase with ⟨_, hqa⟩ | ⟨i', hi'ne, hw0i, _, _⟩
  · refine ⟨a⁻¹, i, fun x => ?_⟩
    have hqv : (v : B →₀ ℝ) = c • F16.CoxeterSystem.geometricRepresentation cs a⁻¹ (ω i) := by
      have h := congrArg (F16.CoxeterSystem.geometricRepresentation cs a⁻¹) hqa
      rwa [F16.Glue.geometricRepresentation_inv_apply_apply, map_smul] at h
    rw [hline x]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t * c, by rw [hqv, smul_smul]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t / c, by rw [hqv, smul_smul, div_mul_cancel₀ _ (ne_of_gt hc)]⟩
  · exfalso
    rw [hlong] at hw0i
    have h := congrArg (F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i)) (neg_injective hw0i)
    rw [hω i i, hω i' i, if_pos rfl, if_neg (Ne.symm hi'ne)] at h
    exact one_ne_zero h

end F70.Line
