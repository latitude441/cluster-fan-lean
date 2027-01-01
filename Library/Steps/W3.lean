/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.L3split

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace W3

open F16

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The paper's inner product `(x, y)` of Part I, in which every root has norm `2`: -/
noncomputable def formP (M : CoxeterMatrix B) (x y : B →₀ ℝ) : ℝ :=
  2 * F16.CoxeterMatrix.geometricForm M x y

/-- The vector of `x` for the ordered pair `(J, J')` in which `J` is the colour class `e` of `χ` and `J'` the other
class: `λ_x = Σ_{j ∈ J} x_j ω_j - Σ_{i ∈ J'} x_i ω_i`, where `ω_i = TWM.fundW M i` is the fundamental weight of the
library. -/
noncomputable def lamP [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (x : B →₀ ℝ) :
    B →₀ ℝ :=
  ∑ i : B, (if χ.colour i = e then x i else -x i) • TWM.fundW M i

open Classical in
/-- The map `F` of the labels for `J` = the class `e`: `F b = b` if `b = -α_j` with `j ∈ J`, and `F b = c_{J'} b`
otherwise (`c_{J'} = χ.prod (!e)`, the product of the simple reflections of `J'`). -/
noncomputable def Flab [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (b : B →₀ ℝ) :
    B →₀ ℝ :=
  if ∃ j : B, χ.colour j = e ∧ b = -simpleRoot j then b
  else F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) b

open Classical in
/-- The map `F'` of the labels for `J` = the class `e`: `F' b = b` if `b = -α_i` with `i ∈ J'`, and `F' b = c_J b`
otherwise (`c_J = χ.prod e`). -/
noncomputable def Flab' [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (b : B →₀ ℝ) :
    B →₀ ℝ :=
  if ∃ i : B, χ.colour i = !e ∧ b = -simpleRoot i then b
  else F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) b

end Defs

def UNIT_W3 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool),
    -- the fundamental weights: `(α_i, ω_i) = 1` and `(α_l, ω_i) = 0` for `l ≠ i`
    (∀ i : B, formP M (simpleRoot i) (TWM.fundW M i) = 1) ∧
    (∀ i l : B, l ≠ i → formP M (simpleRoot l) (TWM.fundW M i) = 0) ∧
    -- `c_{J'} λ_x - c_J λ_x = x`
    (∀ x : B →₀ ℝ,
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) (lamP χ e x) -
        F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) (lamP χ e x) = x) ∧
    -- `λ_{c_{J'} x} = -c_J λ_x`
    (∀ x : B →₀ ℝ, lamP χ e (F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) x) =
      -F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) (lamP χ e x)) ∧
    -- `λ_{c_J x} = -c_{J'} λ_x`
    (∀ x : B →₀ ℝ, lamP χ e (F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) x) =
      -F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) (lamP χ e x)) ∧
    -- `λ_{F b} = -c_J λ_b` for every label `b ∉ {-α_j : j ∈ J}`
    (∀ b ∈ aPos cs, (¬ ∃ j : B, χ.colour j = e ∧ b = -simpleRoot j) →
      lamP χ e (Flab χ e b) = -F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) (lamP χ e b)) ∧
    -- `λ_{F' b} = -c_{J'} λ_b` for every label `b ∉ {-α_i : i ∈ J'}`
    (∀ b ∈ aPos cs, (¬ ∃ i : B, χ.colour i = !e ∧ b = -simpleRoot i) →
      lamP χ e (Flab' χ e b) = -F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) (lamP χ e b)) ∧
    -- `(α_j, λ_x) = x_j` for `j ∈ J`
    (∀ (x : B →₀ ℝ) (j : B), χ.colour j = e → formP M (simpleRoot j) (lamP χ e x) = x j) ∧
    -- `(α_i, λ_x) = -x_i` for `i ∈ J'`
    (∀ (x : B →₀ ℝ) (i : B), χ.colour i = !e → formP M (simpleRoot i) (lamP χ e x) = -x i) ∧
    -- `λ_{-α_j} = -ω_j` for `j ∈ J`
    (∀ j : B, χ.colour j = e → lamP χ e (-simpleRoot j) = -TWM.fundW M j) ∧
    -- `λ_{-α_i} = ω_i` for `i ∈ J'`
    (∀ i : B, χ.colour i = !e → lamP χ e (-simpleRoot i) = TWM.fundW M i)

end W3

namespace HXW3Aux

open F16

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W) (χ : Bicolouring cs)

theorem lamP_true (x : B →₀ ℝ) : W3.lamP χ true x = TWU.lamV χ x := by
  unfold W3.lamP TWU.lamV
  rw [Finsupp.sum_fintype _ _ (fun i => by simp)]
  apply Finset.sum_congr rfl
  intro i _
  unfold TWU.epsCol
  cases h : χ.colour i <;> simp

theorem lamP_false (x : B →₀ ℝ) : W3.lamP χ false x = -TWU.lamV χ x := by
  rw [← lamP_true]
  unfold W3.lamP
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : χ.colour i <;> simp

theorem base1 (x : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (TWU.lamV χ x) -
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) (TWU.lamV χ x) = x := by
  have hs : F16.xv χ x - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true)
      (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (F16.xv χ x)) = x := by
    simpa [Module.End.mul_apply] using F39.SxSign.xv_spec cs χ x
  rw [LD1Aux.lam_eq_cw_xv cs χ x, LD1Aux.colour_twice cs χ false]
  exact hs

theorem part1 (e : Bool) (x : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) (W3.lamP χ e x) -
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) (W3.lamP χ e x) = x := by
  cases e
  · simp only [Bool.not_false]
    rw [lamP_false, map_neg, map_neg, sub_neg_eq_add, neg_add_eq_sub]
    exact base1 cs χ x
  · simp only [Bool.not_true]
    rw [lamP_true]
    exact base1 cs χ x

theorem part2 (e : Bool) (x : B →₀ ℝ) :
    W3.lamP χ e (F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) x) =
      -F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) (W3.lamP χ e x) := by
  cases e
  · rw [lamP_false, lamP_false, map_neg, neg_neg, LD1Aux.lam_colour cs χ false x, neg_neg]
  · rw [lamP_true, lamP_true]
    exact LD1Aux.lam_colour cs χ true x

theorem part3 (e : Bool) (x : B →₀ ℝ) :
    W3.lamP χ e (F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) x) =
      -F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) (W3.lamP χ e x) := by
  cases e
  · have h := LD1Aux.lam_colour cs χ true x
    simp only [Bool.not_true] at h
    simp only [Bool.not_false]
    rw [lamP_false, lamP_false, map_neg, neg_neg, h, neg_neg]
  · have h := LD1Aux.lam_colour cs χ false x
    simp only [Bool.not_false] at h
    simp only [Bool.not_true]
    rw [lamP_true, lamP_true]
    exact h

theorem pair_J (e : Bool) (x : B →₀ ℝ) (j : B) (hj : χ.colour j = e) :
    W3.formP M (simpleRoot j) (W3.lamP χ e x) = x j := by
  have h := LD1Aux.lam_pair cs χ x j
  unfold TWU.epsCol at h
  unfold W3.formP
  cases e
  · rw [lamP_false, map_neg]
    simp only [hj, Bool.false_eq_true, ↓reduceIte] at h
    linarith
  · rw [lamP_true]
    simp only [hj, ↓reduceIte] at h
    linarith

theorem pair_K (e : Bool) (x : B →₀ ℝ) (i : B) (hi : χ.colour i = !e) :
    W3.formP M (simpleRoot i) (W3.lamP χ e x) = -x i := by
  have h := LD1Aux.lam_pair cs χ x i
  unfold TWU.epsCol at h
  unfold W3.formP
  cases e
  · rw [lamP_false, map_neg]
    simp only [Bool.not_false] at hi
    simp only [hi, ↓reduceIte] at h
    linarith
  · rw [lamP_true]
    simp only [Bool.not_true] at hi
    simp only [hi, Bool.false_eq_true, ↓reduceIte] at h
    linarith

theorem lam_negJ (e : Bool) (j : B) (hj : χ.colour j = e) :
    W3.lamP χ e (-simpleRoot j) = -TWM.fundW M j := by
  unfold W3.lamP
  rw [Finset.sum_eq_single j]
  · simp [hj, simpleRoot]
  · intro i _ hij
    have hji : j ≠ i := fun h => hij h.symm
    simp [simpleRoot, Finsupp.single_apply, hji]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem lam_negK (e : Bool) (i : B) (hi : χ.colour i = !e) :
    W3.lamP χ e (-simpleRoot i) = TWM.fundW M i := by
  have hne : χ.colour i ≠ e := by
    rw [hi]
    cases e <;> decide
  unfold W3.lamP
  rw [Finset.sum_eq_single i]
  · simp [hne, simpleRoot]
  · intro k _ hki
    have hik : i ≠ k := fun h => hki h.symm
    simp [simpleRoot, Finsupp.single_apply, hik]
  · intro h
    exact absurd (Finset.mem_univ i) h

end HXW3Aux

theorem W3.unitProof_W3 : W3.UNIT_W3 := by
  intro B W _ M _ _ cs χ e
  refine ⟨fun i => ?_, fun i l hli => ?_, HXW3Aux.part1 cs χ e, HXW3Aux.part2 cs χ e, HXW3Aux.part3 cs χ e,
    fun b _ hb => ?_, fun b _ hb => ?_, fun x j hj => HXW3Aux.pair_J cs χ e x j hj,
    fun x i hi => HXW3Aux.pair_K cs χ e x i hi, fun j hj => HXW3Aux.lam_negJ cs χ e j hj,
    fun i hi => HXW3Aux.lam_negK cs χ e i hi⟩
  · have h := LD1Aux.weight_spec cs i i
    unfold W3.formP
    simpa using h
  · have h := LD1Aux.weight_spec cs i l
    unfold W3.formP
    simpa [hli] using h
  · unfold W3.Flab
    rw [if_neg hb]
    exact HXW3Aux.part2 cs χ e b
  · unfold W3.Flab'
    rw [if_neg hb]
    exact HXW3Aux.part3 cs χ e b
