/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.L3split

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace E1

open F16

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The paper's inner product `(x, y)` of Part I, in which every root has norm `2`: -/
noncomputable def formP (M : CoxeterMatrix B) (x y : B →₀ ℝ) : ℝ :=
  2 * F16.CoxeterMatrix.geometricForm M x y

/-- The vector of `x` for the ordered pair `(J, J')` in which `J` is the colour class `e` of `χ` and `J'` the other
class: `λ_x = Σ_{j ∈ J} x_j ω_j - Σ_{i ∈ J'} x_i ω_i`, where `ω_i = TWM.fundW M i`. -/
noncomputable def lamP [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (x : B →₀ ℝ) :
    B →₀ ℝ :=
  ∑ i : B, (if χ.colour i = e then x i else -x i) • TWM.fundW M i

/-- The bilinear form `E` of Section 3 for the pair `(J, J')`, `J` = the class `e`, `J'` = the other class:
`E(x, y) = Σ_{i ∈ I} x_i y_i + Σ_{j ∈ J, i ∈ J'} (α_j, α_i) x_j y_i`. -/
noncomputable def Eform [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (x y : B →₀ ℝ) :
    ℝ :=
  ∑ i : B, x i * y i +
    ∑ j ∈ Finset.univ.filter (fun j => χ.colour j = e),
      ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = !e),
        formP M (simpleRoot j) (simpleRoot i) * x j * y i

end Defs

def UNIT_E1 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool),
    -- the fundamental weights: `(α_i, ω_i) = 1` and `(α_l, ω_i) = 0` for `l ≠ i`
    (∀ i : B, formP M (simpleRoot i) (TWM.fundW M i) = 1) ∧
    (∀ i l : B, l ≠ i → formP M (simpleRoot l) (TWM.fundW M i) = 0) ∧
    -- (a) `E(x, y) + E(y, x) = (x, y)`, `E(x, x) = (x, x) / 2`, and `E(x, x) > 0` for `x ≠ 0`
    (∀ x y : B →₀ ℝ, Eform χ e x y + Eform χ e y x = formP M x y) ∧
    (∀ x : B →₀ ℝ, Eform χ e x x = 1 / 2 * formP M x x) ∧
    (∀ x : B →₀ ℝ, x ≠ 0 → 0 < Eform χ e x x) ∧
    -- (b) for `i ∈ J'`: `E(α_i, y) = y_i` and `E(y, α_i) = -(c_{J'} y)_i`
    (∀ (i : B) (y : B →₀ ℝ), χ.colour i = !e → Eform χ e (simpleRoot i) y = y i) ∧
    (∀ (i : B) (y : B →₀ ℝ), χ.colour i = !e →
      Eform χ e y (simpleRoot i) = -(F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) y) i) ∧
    -- (b) for `j ∈ J`: `E(y, α_j) = y_j` and `E(α_j, y) = -(c_J y)_j`
    (∀ (j : B) (y : B →₀ ℝ), χ.colour j = e → Eform χ e y (simpleRoot j) = y j) ∧
    (∀ (j : B) (y : B →₀ ℝ), χ.colour j = e →
      Eform χ e (simpleRoot j) y = -(F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) y) j) ∧
    -- (c) `E(x, c_J y) = -(λ_x, y)` and `E(c_{J'} y, x) = (λ_x, y)`
    (∀ x y : B →₀ ℝ, Eform χ e x (F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) y) =
      -formP M (lamP χ e x) y) ∧
    (∀ x y : B →₀ ℝ, Eform χ e (F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) y) x =
      formP M (lamP χ e x) y) ∧
    -- (d) `E(c_J x, c_J y) = E(y, x) = E(c_{J'} x, c_{J'} y)`
    (∀ x y : B →₀ ℝ, Eform χ e (F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) x)
      (F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) y) = Eform χ e y x) ∧
    (∀ x y : B →₀ ℝ, Eform χ e (F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) x)
      (F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) y) = Eform χ e y x) ∧
    -- (e) if no node of the support of `x` is joined by a path of the Coxeter graph to a node of the support
    -- of `y` (so `x` and `y` lie in different components), then `E(x, y) = 0`
    (∀ x y : B →₀ ℝ, (∀ k l : B, x k ≠ 0 → y l ≠ 0 → ¬ (F16.coxeterGraph M).Reachable k l) →
      Eform χ e x y = 0)

end E1

namespace HXE1Aux

open F16

section Form

variable {B : Type} [Fintype B] {M : CoxeterMatrix B}

theorem expandL (u p : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M u p =
      ∑ i, u i * F16.CoxeterMatrix.geometricForm M (simpleRoot i) p := by
  classical
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [LinearMap.BilinForm.add_left, hf, hg, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
  | single a b =>
    rw [Finset.sum_eq_single a]
    · have hs : Finsupp.single a b = b • simpleRoot a := by
        unfold F16.simpleRoot
        rw [Finsupp.smul_single_one]
      rw [Finsupp.single_eq_same, hs, LinearMap.BilinForm.smul_left]
    · intro k _ hk
      simp only [Finsupp.single_apply, Ne.symm hk, ↓reduceIte, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ a) h

theorem fsymm (x y : B →₀ ℝ) : E1.formP M x y = E1.formP M y x := by
  unfold E1.formP
  rw [F16.Glue.geometricForm_comm]

theorem expandR (u p : B →₀ ℝ) : E1.formP M u p = ∑ l, p l * E1.formP M u (simpleRoot l) := by
  rw [fsymm]
  unfold E1.formP
  rw [expandL, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [F16.Glue.geometricForm_comm]
  ring

theorem expand2 (x y : B →₀ ℝ) :
    E1.formP M x y = ∑ k, ∑ l, x k * y l * E1.formP M (simpleRoot k) (simpleRoot l) := by
  have h : E1.formP M x y = ∑ k, x k * E1.formP M (simpleRoot k) y := by
    unfold E1.formP
    rw [expandL, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [h]
  apply Finset.sum_congr rfl
  intro k _
  rw [expandR, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem G_self (k : B) : E1.formP M (simpleRoot k) (simpleRoot k) = 2 := by
  unfold E1.formP
  rw [F16.Glue.geometricForm_simpleRoot_self]
  norm_num

theorem formP_neg (u v : B →₀ ℝ) : E1.formP M (-u) v = -E1.formP M u v := by
  unfold E1.formP
  rw [LinearMap.BilinForm.neg_left]
  ring

end Form

section Main

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable {cs : CoxeterSystem M W} (χ : Bicolouring cs)

theorem G_same {k l : B} (hkl : k ≠ l) (hc : χ.colour k = χ.colour l) :
    E1.formP M (simpleRoot k) (simpleRoot l) = 0 := by
  unfold E1.formP
  rw [F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hkl hc]
  ring

theorem not_both (c e : Bool) : ¬ (c = e ∧ c = !e) := by
  cases c <;> cases e <;> decide

open Classical in
/-- The form `E` as a double sum over all pairs of nodes. -/
theorem Eform_eq (e : Bool) (x y : B →₀ ℝ) :
    E1.Eform χ e x y = ∑ k, ∑ l, ((if k = l then x k * y l else 0) +
      (if χ.colour k = e ∧ χ.colour l = !e then E1.formP M (simpleRoot k) (simpleRoot l) * x k * y l else 0)) := by
  have h1 : ∀ k, ∑ l, (if k = l then x k * y l else 0) = x k * y k := by
    intro k
    rw [Finset.sum_ite_eq]
    simp
  simp only [Finset.sum_add_distrib, h1]
  unfold E1.Eform
  congr 1
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_filter]
  by_cases hk : χ.colour k = e
  · simp only [hk, true_and, if_true]
  · simp only [hk, false_and, if_false, Finset.sum_const_zero]

/-- The form `E` row by row. -/
theorem Eform_row (e : Bool) (x z : B →₀ ℝ) :
    E1.Eform χ e x z = ∑ k, x k * (z k + (if χ.colour k = e then
      ∑ l ∈ Finset.univ.filter (fun l => χ.colour l = !e), E1.formP M (simpleRoot k) (simpleRoot l) * z l else 0)) := by
  unfold E1.Eform
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : χ.colour k = e
  · simp only [hk, if_true, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  · simp only [hk, if_false, mul_zero]

/-- `(α_k, y) = 2 y_k + Σ_{l of the other colour} (α_k, α_l) y_l`. -/
theorem rowsplit (k : B) (y : B →₀ ℝ) :
    E1.formP M (simpleRoot k) y = 2 * y k +
      ∑ l ∈ Finset.univ.filter (fun l => ¬ χ.colour l = χ.colour k), E1.formP M (simpleRoot k) (simpleRoot l) * y l := by
  rw [expandR, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l => χ.colour l = χ.colour k)]
  congr 1
  · rw [Finset.sum_eq_single k]
    · rw [G_self]
      ring
    · intro l hl hlk
      rw [Finset.mem_filter] at hl
      rw [G_same χ (Ne.symm hlk) hl.2.symm]
      ring
    · intro h
      simp at h
  · apply Finset.sum_congr rfl
    intro l _
    ring

theorem weight_pair (cs : CoxeterSystem M W) (k : B) (y : B →₀ ℝ) : E1.formP M (TWM.fundW M k) y = y k := by
  classical
  rw [expandR]
  rw [Finset.sum_eq_single k]
  · rw [fsymm]
    unfold E1.formP
    rw [LD1Aux.weight_spec cs k k]
    simp
  · intro l _ hlk
    rw [fsymm]
    unfold E1.formP
    rw [LD1Aux.weight_spec cs k l, if_neg hlk]
    ring
  · intro h
    exact absurd (Finset.mem_univ k) h

theorem lamPair (e : Bool) (x y : B →₀ ℝ) :
    E1.formP M (E1.lamP χ e x) y = ∑ k, (if χ.colour k = e then x k * y k else -(x k * y k)) := by
  unfold E1.lamP
  have h : ∀ (v : B → B →₀ ℝ), E1.formP M (∑ k, v k) y = ∑ k, E1.formP M (v k) y := by
    intro v
    unfold E1.formP
    rw [map_sum, LinearMap.sum_apply, Finset.mul_sum]
  rw [h]
  apply Finset.sum_congr rfl
  intro k _
  have hs : ∀ (t : ℝ), E1.formP M (t • TWM.fundW M k) y = t * y k := by
    intro t
    have := weight_pair cs k y
    unfold E1.formP at this ⊢
    rw [LinearMap.BilinForm.smul_left]
    rw [← this]
    ring
  rw [hs]
  by_cases hk : χ.colour k = e
  · simp [hk]
  · simp [hk]

theorem lamP_not (e : Bool) (x : B →₀ ℝ) : E1.lamP χ (!e) x = -E1.lamP χ e x := by
  unfold E1.lamP
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : χ.colour i <;> cases e <;> simp

theorem lamP_true (x : B →₀ ℝ) : E1.lamP χ true x = TWU.lamV χ x := by
  unfold E1.lamP TWU.lamV
  rw [Finsupp.sum_fintype _ _ (fun i => by simp)]
  apply Finset.sum_congr rfl
  intro i _
  unfold TWU.epsCol
  cases h : χ.colour i <;> simp

theorem lamP_false (x : B →₀ ℝ) : E1.lamP χ false x = -TWU.lamV χ x := by
  have := lamP_not χ true x
  simp only [Bool.not_true] at this
  rw [this, lamP_true]

/-- `λ_{c_J x} = -c_{J'} λ_x`. -/
theorem lam_cJ (e : Bool) (x : B →₀ ℝ) :
    E1.lamP χ e (F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) x) =
      -F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) (E1.lamP χ e x) := by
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

theorem cJ_coord_other (e : Bool) (y : B →₀ ℝ) (l : B) (hl : χ.colour l = !e) :
    (F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) y) l = y l := by
  rw [LD1Aux.colour_action_coord cs χ e y l]
  have : ¬ χ.colour l = e := by
    rw [hl]
    cases e <;> decide
  simp [this]

theorem cJ_coord_same (e : Bool) (y : B →₀ ℝ) (k : B) (hk : χ.colour k = e) :
    (F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) y) k = y k - E1.formP M (simpleRoot k) y := by
  rw [LD1Aux.colour_action_coord cs χ e y k, if_pos hk]
  rfl

/-- (a) first identity. -/
theorem partA (e : Bool) (x y : B →₀ ℝ) : E1.Eform χ e x y + E1.Eform χ e y x = E1.formP M x y := by
  classical
  rw [Eform_eq χ e x y, Eform_eq χ e y x, expand2]
  rw [Finset.sum_comm (f := fun k l => (if k = l then y k * x l else 0) +
      (if χ.colour k = e ∧ χ.colour l = !e then E1.formP M (simpleRoot k) (simpleRoot l) * y k * x l else 0))]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  by_cases hkl : k = l
  · subst hkl
    rw [G_self]
    have h1 := not_both (χ.colour k) e
    simp only [if_true, h1, if_false]
    ring
  · have hlk : l ≠ k := fun h => hkl h.symm
    have hsym : E1.formP M (simpleRoot l) (simpleRoot k) = E1.formP M (simpleRoot k) (simpleRoot l) := fsymm _ _
    simp only [hkl, hlk, if_false, zero_add]
    by_cases hc : χ.colour k = χ.colour l
    · rw [G_same χ hkl hc]
      have h2 : ¬ (χ.colour k = e ∧ χ.colour l = !e) := by
        rw [hc]; exact not_both _ e
      have h3 : ¬ (χ.colour l = e ∧ χ.colour k = !e) := by
        rw [hc]; exact not_both _ e
      simp only [h2, h3, if_false]
      ring
    · rw [hsym]
      cases hk : χ.colour k <;> cases hl : χ.colour l <;> cases e <;> simp_all <;> ring

theorem partB1 (e : Bool) (i : B) (y : B →₀ ℝ) (hi : χ.colour i = !e) :
    E1.Eform χ e (simpleRoot i) y = y i := by
  unfold E1.Eform
  have hz : ∑ j ∈ Finset.univ.filter (fun j => χ.colour j = e),
      ∑ l ∈ Finset.univ.filter (fun l => χ.colour l = !e),
        E1.formP M (simpleRoot j) (simpleRoot l) * (simpleRoot i : B →₀ ℝ) j * y l = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_filter] at hj
    have hji : i ≠ j := by
      intro h
      rw [h, hj.2] at hi
      cases e <;> simp at hi
    apply Finset.sum_eq_zero
    intro l _
    simp [F16.simpleRoot, Finsupp.single_apply, hji]
  rw [hz, add_zero, Finset.sum_eq_single i]
  · simp [F16.simpleRoot]
  · intro k _ hki
    simp [F16.simpleRoot, Finsupp.single_apply, Ne.symm hki]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem partB3 (e : Bool) (j : B) (y : B →₀ ℝ) (hj : χ.colour j = e) :
    E1.Eform χ e y (simpleRoot j) = y j := by
  unfold E1.Eform
  have hz : ∑ k ∈ Finset.univ.filter (fun k => χ.colour k = e),
      ∑ l ∈ Finset.univ.filter (fun l => χ.colour l = !e),
        E1.formP M (simpleRoot k) (simpleRoot l) * y k * (simpleRoot j : B →₀ ℝ) l = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro l hl
    rw [Finset.mem_filter] at hl
    have hjl : j ≠ l := by
      intro h
      rw [← h, hj] at hl
      cases e <;> simp at hl
    simp [F16.simpleRoot, Finsupp.single_apply, hjl]
  rw [hz, add_zero, Finset.sum_eq_single j]
  · simp [F16.simpleRoot]
  · intro k _ hkj
    simp [F16.simpleRoot, Finsupp.single_apply, Ne.symm hkj]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem partB2 (e : Bool) (i : B) (y : B →₀ ℝ) (hi : χ.colour i = !e) :
    E1.Eform χ e y (simpleRoot i) = -(F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) y) i := by
  have ha := partA χ e (simpleRoot i) y
  rw [partB1 χ e i y hi] at ha
  rw [cJ_coord_same χ (!e) y i hi]
  linarith

theorem partB4 (e : Bool) (j : B) (y : B →₀ ℝ) (hj : χ.colour j = e) :
    E1.Eform χ e (simpleRoot j) y = -(F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) y) j := by
  have ha := partA χ e y (simpleRoot j)
  rw [partB3 χ e j y hj] at ha
  rw [cJ_coord_same χ e y j hj, fsymm (simpleRoot j) y]
  linarith

theorem partC1 (e : Bool) (x y : B →₀ ℝ) :
    E1.Eform χ e x (F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) y) = -E1.formP M (E1.lamP χ e x) y := by
  rw [Eform_row, lamPair, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : χ.colour k = e
  · rw [if_pos hk, if_pos hk, cJ_coord_same χ e y k hk, rowsplit χ k y]
    have hf : Finset.univ.filter (fun l => ¬ χ.colour l = χ.colour k) =
        Finset.univ.filter (fun l => χ.colour l = !e) := by
      apply Finset.filter_congr
      intro l _
      rw [hk]
      cases χ.colour l <;> cases e <;> decide
    rw [hf]
    have hs : ∑ l ∈ Finset.univ.filter (fun l => χ.colour l = !e),
        E1.formP M (simpleRoot k) (simpleRoot l) * (F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) y) l =
        ∑ l ∈ Finset.univ.filter (fun l => χ.colour l = !e), E1.formP M (simpleRoot k) (simpleRoot l) * y l := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [Finset.mem_filter] at hl
      rw [cJ_coord_other χ e y l hl.2]
    rw [hs]
    ring
  · rw [if_neg hk, if_neg hk]
    have hk' : χ.colour k = !e := by
      cases h : χ.colour k <;> cases e <;> simp_all
    rw [cJ_coord_other χ e y k hk']
    ring

theorem Eswap (e : Bool) (x y : B →₀ ℝ) : E1.Eform χ e x y = E1.Eform χ (!e) y x := by
  classical
  rw [Eform_eq χ e x y, Eform_eq χ (!e) y x]
  rw [Finset.sum_comm (f := fun k l => (if k = l then y k * x l else 0) +
      (if χ.colour k = !e ∧ χ.colour l = !!e then E1.formP M (simpleRoot k) (simpleRoot l) * y k * x l else 0))]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  have hsym : E1.formP M (simpleRoot l) (simpleRoot k) = E1.formP M (simpleRoot k) (simpleRoot l) := fsymm _ _
  rw [hsym, Bool.not_not]
  by_cases hkl : k = l
  · subst hkl
    simp only [if_true]
    cases hk : χ.colour k <;> cases e <;> simp <;> ring
  · have hlk : l ≠ k := fun h => hkl h.symm
    simp only [hkl, hlk, if_false, zero_add]
    cases hk : χ.colour k <;> cases hl : χ.colour l <;> cases e <;> simp <;> ring

theorem partC2 (e : Bool) (x y : B →₀ ℝ) :
    E1.Eform χ e (F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) y) x = E1.formP M (E1.lamP χ e x) y := by
  rw [Eswap χ e, partC1 χ (!e) x y, lamP_not, formP_neg, neg_neg]

theorem form_inv (cs : CoxeterSystem M W) (g : W) (hg : g * g = 1) (u y : B →₀ ℝ) :
    E1.formP M (F16.CoxeterSystem.geometricRepresentation cs g u) y =
      E1.formP M u (F16.CoxeterSystem.geometricRepresentation cs g y) := by
  unfold E1.formP
  congr 1
  conv_lhs => rw [show y = F16.CoxeterSystem.geometricRepresentation cs g
      (F16.CoxeterSystem.geometricRepresentation cs g y) by
        rw [← F16.Glue.geometricRepresentation_mul_apply, hg, F16.Glue.geometricRepresentation_one_apply]]
  rw [F16.Glue.geometricForm_geometricRepresentation]

theorem partD1 (e : Bool) (x y : B →₀ ℝ) :
    E1.Eform χ e (F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) x)
      (F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) y) = E1.Eform χ e y x := by
  rw [partC1 χ e, lam_cJ χ e, formP_neg, neg_neg]
  rw [form_inv cs (χ.prod (!e)) (LD1Aux.colour_sq cs χ (!e))]
  have h := partC2 χ e x (F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) y)
  rw [LD1Aux.colour_twice cs χ (!e)] at h
  exact h.symm

theorem partD2 (e : Bool) (x y : B →₀ ℝ) :
    E1.Eform χ e (F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) x)
      (F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) y) = E1.Eform χ e y x := by
  rw [Eswap χ e, partD1 χ (!e), ← Eswap χ e]

theorem partE (e : Bool) (x y : B →₀ ℝ)
    (h : ∀ k l : B, x k ≠ 0 → y l ≠ 0 → ¬ (F16.coxeterGraph M).Reachable k l) : E1.Eform χ e x y = 0 := by
  unfold E1.Eform
  have h1 : ∀ k, x k * y k = 0 := by
    intro k
    by_contra hne
    rcases mul_ne_zero_iff.mp hne with ⟨hx, hy⟩
    exact h k k hx hy (SimpleGraph.Reachable.refl k)
  have h2 : ∀ j l, E1.formP M (simpleRoot j) (simpleRoot l) * x j * y l = 0 := by
    intro j l
    by_cases hx : x j = 0
    · simp [hx]
    by_cases hy : y l = 0
    · simp [hy]
    have hr := h j l hx hy
    have hjl : j ≠ l := fun hjl => hr (hjl ▸ SimpleGraph.Reachable.refl j)
    have hna : ¬ (F16.coxeterGraph M).Adj j l := fun ha => hr ha.reachable
    have hM : M j l = 2 := by
      by_contra hne
      apply hna
      unfold F16.coxeterGraph
      rw [SimpleGraph.fromRel_adj]
      exact ⟨hjl, Or.inl hne⟩
    unfold E1.formP
    rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, hM]
    simp
  simp only [h1, h2, Finset.sum_const_zero, add_zero]

end Main

end HXE1Aux

theorem E1.unitProof_E1 : E1.UNIT_E1 := by
  intro B W _ M _ _ cs χ e
  refine ⟨fun i => ?_, fun i l hli => ?_, HXE1Aux.partA χ e, fun x => ?_, fun x hx => ?_,
    fun i y hi => HXE1Aux.partB1 χ e i y hi, fun i y hi => HXE1Aux.partB2 χ e i y hi,
    fun j y hj => HXE1Aux.partB3 χ e j y hj, fun j y hj => HXE1Aux.partB4 χ e j y hj,
    HXE1Aux.partC1 χ e, HXE1Aux.partC2 χ e, HXE1Aux.partD1 χ e, HXE1Aux.partD2 χ e,
    fun x y h => HXE1Aux.partE χ e x y h⟩
  · have h := LD1Aux.weight_spec cs i i
    unfold E1.formP
    simpa using h
  · have h := LD1Aux.weight_spec cs i l
    unfold E1.formP
    simpa [hli] using h
  · have h := HXE1Aux.partA χ e x x
    linarith
  · have h := HXE1Aux.partA χ e x x
    have hp := F16.Glue.geometricForm_pos cs x hx
    unfold E1.formP at h
    linarith
