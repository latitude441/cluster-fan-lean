/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base076.Basic
public import Library.Base009.Glue
public import Library.Base016.Glue
public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F76.Flag

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Helpers

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `B(v, ω_k) = v_k`. -/
private theorem form_weight [DecidableEq B] {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (v : B →₀ ℝ) (k : B) : CoxeterMatrix.geometricForm M v (ω k) = v k := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, LinearMap.add_apply, hf, hg, Finsupp.add_apply]
  | single a b =>
    have e : Finsupp.single a b = b • simpleRoot a := by
      rw [simpleRoot, Finsupp.smul_single_one]
    rw [e, map_smul, LinearMap.smul_apply, hω k a, Finsupp.smul_apply, simpleRoot, Finsupp.single_apply]

private theorem form_simpleRoot_weight [DecidableEq B] {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (cs : CoxeterSystem M W) (u : W) (i k : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (CoxeterSystem.geometricRepresentation cs u (ω k)) =
      (CoxeterSystem.geometricRepresentation cs u⁻¹ (simpleRoot i)) k := by
  have h1 := F16.Glue.geometricForm_geometricRepresentation cs u
    (CoxeterSystem.geometricRepresentation cs u⁻¹ (simpleRoot i)) (ω k)
  rw [F16.Glue.geometricRepresentation_apply_inv_apply] at h1
  rw [h1, form_weight hω]

private theorem form_simpleRoot_ray [DecidableEq B] {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (cs : CoxeterSystem M W) (u g : W) (t : ℝ) (i k : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i)
        (CoxeterSystem.geometricRepresentation cs u (t • CoxeterSystem.geometricRepresentation cs g (ω k))) =
      t * (CoxeterSystem.geometricRepresentation cs (u * g)⁻¹ (simpleRoot i)) k := by
  rw [map_smul, ← F16.Glue.geometricRepresentation_mul_apply, map_smul, form_simpleRoot_weight hω cs (u * g),
    smul_eq_mul]

private theorem root_sign (cs : CoxeterSystem M W) (u : W) (i : B) :
    (∀ k, 0 ≤ (CoxeterSystem.geometricRepresentation cs u (simpleRoot i)) k) ∨
      (∀ k, (CoxeterSystem.geometricRepresentation cs u (simpleRoot i)) k ≤ 0) :=
  (F9.Glue.root_nonneg_or_nonpos cs (CoxeterSystem.geometricRepresentation cs u (simpleRoot i))
    ⟨u, i, rfl⟩).1

/-- every point has a `W`-translate in `C̄`. -/
private theorem exists_mem_closed [Finite W] (cs : CoxeterSystem M W) (x : B →₀ ℝ) :
    ∃ w : W, ∀ i, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot i)
      (CoxeterSystem.geometricRepresentation cs w x) :=
  F9.Glue.exists_mem_closedChamber cs x

/-- each `W`-orbit meets `C̄` once. -/
private theorem eq_of_mem_closed [Finite W] (cs : CoxeterSystem M W) {x : B →₀ ℝ} {w : W}
    (hx : ∀ i, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot i) x)
    (hwx : ∀ i, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot i)
      (CoxeterSystem.geometricRepresentation cs w x)) :
    CoxeterSystem.geometricRepresentation cs w x = x :=
  F9.Glue.eq_of_mem_closedChamber cs hx hwx

end Helpers

theorem coxFlag : CoxFlag := by
  unfold CoxFlag
  intro B W _ _ M _ _ cs ω hω S hS
  -- the sum of `S` has a translate `σ(w) (∑ S)` in `C̄`
  obtain ⟨w, hw⟩ := exists_mem_closed cs (∑ y ∈ S, y)
  -- (1) every `y ∈ S` has `σ(w) y ∈ C̄`: a `y` strictly beyond the wall `α_i` forces some `y2` strictly inside it,
  -- and the closed chamber common to `y`, `y2` lies on one side of the root hyperplane of `σ(w)⁻¹ α_i`
  have hall : ∀ y ∈ S, ∀ i, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot i)
      (CoxeterSystem.geometricRepresentation cs w y) := by
    intro y hy i
    by_contra hneg
    push Not at hneg
    have hsum : CoxeterMatrix.geometricForm M (simpleRoot i)
        (CoxeterSystem.geometricRepresentation cs w (∑ y ∈ S, y)) =
        ∑ x ∈ S, CoxeterMatrix.geometricForm M (simpleRoot i)
          (CoxeterSystem.geometricRepresentation cs w x) := by
      rw [map_sum, map_sum]
    obtain ⟨y2, hy2, hpos⟩ : ∃ y2 ∈ S, 0 < CoxeterMatrix.geometricForm M (simpleRoot i)
        (CoxeterSystem.geometricRepresentation cs w y2) := by
      by_contra hcon
      push Not at hcon
      have hle : ∑ x ∈ S.erase y, CoxeterMatrix.geometricForm M (simpleRoot i)
          (CoxeterSystem.geometricRepresentation cs w x) ≤ 0 :=
        Finset.sum_nonpos (fun x hx => hcon x (Finset.mem_of_mem_erase hx))
      have hsplit : CoxeterMatrix.geometricForm M (simpleRoot i)
            (CoxeterSystem.geometricRepresentation cs w y) +
          ∑ x ∈ S.erase y, CoxeterMatrix.geometricForm M (simpleRoot i)
            (CoxeterSystem.geometricRepresentation cs w x) =
          ∑ x ∈ S, CoxeterMatrix.geometricForm M (simpleRoot i)
            (CoxeterSystem.geometricRepresentation cs w x) :=
        Finset.add_sum_erase S (fun x => CoxeterMatrix.geometricForm M (simpleRoot i)
          (CoxeterSystem.geometricRepresentation cs w x)) hy
      linarith [hw i]
    obtain ⟨u, i1, i2, t, t', ht, ht', hy1, hy2'⟩ := hS y hy y2 hy2
    rw [hy1, form_simpleRoot_ray hω cs w u t i i1] at hneg
    rw [hy2', form_simpleRoot_ray hω cs w u t' i i2] at hpos
    rcases root_sign cs (w * u)⁻¹ i with hn | hn
    · nlinarith [hn i1]
    · nlinarith [hn i2]
  -- (2) each `y ∈ S` is a weight ray `t • σ(w⁻¹) ω_i`: `σ(w u) ω_i ∈ C̄` and `ω_i ∈ C̄` give `σ(w u) ω_i = ω_i`
  refine ⟨w⁻¹, fun y hy => ?_⟩
  obtain ⟨u, i1, _, t, _, ht, _, hy1, _⟩ := hS y hy y hy
  refine ⟨i1, t, ht, ?_⟩
  have hc : ∀ i, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot i)
      (CoxeterSystem.geometricRepresentation cs (w * u) (ω i1)) := by
    intro i
    have h1 := hall y hy i
    rw [hy1, map_smul, ← F16.Glue.geometricRepresentation_mul_apply, map_smul, smul_eq_mul] at h1
    nlinarith
  have hω0 : ∀ i, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot i) (ω i1) := by
    intro i
    rw [hω i1 i]
    split_ifs <;> norm_num
  have hfix := eq_of_mem_closed cs hω0 hc
  have key : CoxeterSystem.geometricRepresentation cs w⁻¹ (ω i1) =
      CoxeterSystem.geometricRepresentation cs u (ω i1) := by
    conv_lhs => rw [← hfix]
    rw [← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel_left]
  rw [hy1, key]

end F76.Flag
