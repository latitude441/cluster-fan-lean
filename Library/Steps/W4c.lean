/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.L3split

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace W4C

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

end Defs

/-- after the
pinning of the weights `ω_i`, for every `s ≥ 1` and every node `i` in `J` (odd `s`) or in `J'` (even `s`), the label
`b = uu_{s-1} α_i` of the slice `A_s` has `λ_b = xx_s ω_i = xx_{s-1} ω_i`; and for `i ∈ J'` the label `b = -α_i` of
`A_0` has `λ_b = xx_0 ω_i`. -/
def UNIT_W4C : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool),
    -- the fundamental weights: `(α_i, ω_i) = 1` and `(α_l, ω_i) = 0` for `l ≠ i`
    (∀ i : B, formP M (simpleRoot i) (TWM.fundW M i) = 1) ∧
    (∀ i l : B, l ≠ i → formP M (simpleRoot l) (TWM.fundW M i) = 0) ∧
    -- odd `s`, `i ∈ J`: `λ_{uu_{s-1} α_i} = xx_s ω_i = xx_{s-1} ω_i`
    (∀ (s : ℕ) (i : B), 1 ≤ s → Odd s → χ.colour i = e →
      lamP χ e (F16.CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod e) (χ.prod (!e)) (s - 1))
          (simpleRoot i)) =
        F16.CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod (!e)) (χ.prod e) s) (TWM.fundW M i) ∧
      F16.CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod (!e)) (χ.prod e) s) (TWM.fundW M i) =
        F16.CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod (!e)) (χ.prod e) (s - 1)) (TWM.fundW M i)) ∧
    -- even `s`, `i ∈ J'`: `λ_{uu_{s-1} α_i} = xx_s ω_i = xx_{s-1} ω_i`
    (∀ (s : ℕ) (i : B), 1 ≤ s → Even s → χ.colour i = !e →
      lamP χ e (F16.CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod e) (χ.prod (!e)) (s - 1))
          (simpleRoot i)) =
        F16.CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod (!e)) (χ.prod e) s) (TWM.fundW M i) ∧
      F16.CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod (!e)) (χ.prod e) s) (TWM.fundW M i) =
        F16.CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod (!e)) (χ.prod e) (s - 1)) (TWM.fundW M i)) ∧
    -- `A_0`: for `i ∈ J'`, `λ_{-α_i} = xx_0 ω_i`
    (∀ i : B, χ.colour i = !e →
      lamP χ e (-simpleRoot i) =
        F16.CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod (!e)) (χ.prod e) 0) (TWM.fundW M i))

end W4C

namespace HXW4CAux

open F16

theorem alt_snoc {W : Type} [Group W] (k : ℕ) : ∀ x y : W,
    F9.altProd x y (k + 1) = F9.altProd x y k * (if Even k then x else y) := by
  induction k with
  | zero =>
    intro x y
    show x * 1 = 1 * x
    rw [mul_one, one_mul]
  | succ k ih =>
    intro x y
    show x * F9.altProd y x (k + 1) = x * F9.altProd y x k * _
    rw [ih y x, mul_assoc]
    congr 2
    by_cases hk : Even k
    · have : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hk
      rw [if_pos hk, if_neg this]
    · have : Even (k + 1) := by rw [Nat.even_add_one]; exact hk
      rw [if_neg hk, if_pos this]

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W) (χ : Bicolouring cs)

theorem lamP_true (x : B →₀ ℝ) : W4C.lamP χ true x = TWU.lamV χ x := by
  unfold W4C.lamP TWU.lamV
  rw [Finsupp.sum_fintype _ _ (fun i => by simp)]
  apply Finset.sum_congr rfl
  intro i _
  unfold TWU.epsCol
  cases h : χ.colour i <;> simp

theorem lamP_false (x : B →₀ ℝ) : W4C.lamP χ false x = -TWU.lamV χ x := by
  rw [← lamP_true]
  unfold W4C.lamP
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : χ.colour i <;> simp

theorem lam_swap (e : Bool) (x : B →₀ ℝ) : W4C.lamP χ (!e) x = -W4C.lamP χ e x := by
  unfold W4C.lamP
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← neg_smul]
  congr 1
  cases h : χ.colour i <;> cases e <;> simp

theorem part3 (e : Bool) (x : B →₀ ℝ) :
    W4C.lamP χ e (F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) x) =
      -F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) (W4C.lamP χ e x) := by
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

/-- `λ(uu_k x) = (-1)^k xx_k λ_x`. -/
theorem lam_alt (k : ℕ) : ∀ (e : Bool) (x : B →₀ ℝ),
    W4C.lamP χ e (F16.CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod e) (χ.prod (!e)) k) x) =
      ((-1 : ℝ) ^ k) • F16.CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod (!e)) (χ.prod e) k)
        (W4C.lamP χ e x) := by
  induction k with
  | zero =>
    intro e x
    show W4C.lamP χ e (F16.CoxeterSystem.geometricRepresentation cs 1 x) =
      ((-1 : ℝ) ^ 0) • F16.CoxeterSystem.geometricRepresentation cs 1 (W4C.lamP χ e x)
    rw [F16.Glue.geometricRepresentation_one_apply, F16.Glue.geometricRepresentation_one_apply, pow_zero, one_smul]
  | succ k ih =>
    intro e x
    show W4C.lamP χ e (F16.CoxeterSystem.geometricRepresentation cs
        (χ.prod e * F9.altProd (χ.prod (!e)) (χ.prod e) k) x) =
      ((-1 : ℝ) ^ (k + 1)) • F16.CoxeterSystem.geometricRepresentation cs
        (χ.prod (!e) * F9.altProd (χ.prod e) (χ.prod (!e)) k) (W4C.lamP χ e x)
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, part3]
    have h1 := ih (!e) x
    simp only [Bool.not_not] at h1
    have h2 : W4C.lamP χ e (F16.CoxeterSystem.geometricRepresentation cs
        (F9.altProd (χ.prod (!e)) (χ.prod e) k) x) =
        ((-1 : ℝ) ^ k) • F16.CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod e) (χ.prod (!e)) k)
          (W4C.lamP χ e x) := by
      have ha := lam_swap cs χ e (F16.CoxeterSystem.geometricRepresentation cs
        (F9.altProd (χ.prod (!e)) (χ.prod e) k) x)
      have hb := lam_swap cs χ e x
      rw [h1, hb, map_neg, smul_neg] at ha
      have := congrArg Neg.neg ha
      rw [neg_neg, neg_neg] at this
      exact this.symm
    rw [h2, map_smul, pow_succ, mul_neg_one, neg_smul]

theorem lam_simpleJ (e : Bool) (j : B) (hj : χ.colour j = e) :
    W4C.lamP χ e (simpleRoot j) = TWM.fundW M j := by
  unfold W4C.lamP
  rw [Finset.sum_eq_single j]
  · simp [hj, simpleRoot]
  · intro k _ hkj
    have hjk : j ≠ k := fun h => hkj h.symm
    simp [simpleRoot, Finsupp.single_apply, hjk]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem lam_simpleK (e : Bool) (i : B) (hi : χ.colour i = !e) :
    W4C.lamP χ e (simpleRoot i) = -TWM.fundW M i := by
  have hne : χ.colour i ≠ e := by
    rw [hi]
    cases e <;> decide
  unfold W4C.lamP
  rw [Finset.sum_eq_single i]
  · simp [hne, simpleRoot]
  · intro k _ hki
    have hik : i ≠ k := fun h => hki h.symm
    simp [simpleRoot, Finsupp.single_apply, hik]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem lam_negK (e : Bool) (i : B) (hi : χ.colour i = !e) :
    W4C.lamP χ e (-simpleRoot i) = TWM.fundW M i := by
  have hne : χ.colour i ≠ e := by
    rw [hi]
    cases e <;> decide
  unfold W4C.lamP
  rw [Finset.sum_eq_single i]
  · simp [hne, simpleRoot]
  · intro k _ hki
    have hik : i ≠ k := fun h => hki h.symm
    simp [simpleRoot, Finsupp.single_apply, hik]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- A class product of the other class fixes `ω_i`. -/
theorem fix_weight (b : Bool) (i : B) (hi : χ.colour i ≠ b) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) (TWM.fundW M i) = TWM.fundW M i := by
  ext l
  rw [LD1Aux.colour_action_coord cs χ b (TWM.fundW M i) l]
  by_cases hl : χ.colour l = b
  · rw [if_pos hl, LD1Aux.weight_spec cs i l]
    have hli : l ≠ i := by
      intro h
      rw [h] at hl
      exact hi hl
    rw [if_neg hli, sub_zero]
  · rw [if_neg hl, sub_zero]

theorem xx_step (e : Bool) (s : ℕ) (i : B) (hs : 1 ≤ s)
    (hcol : χ.colour i ≠ (if Even (s - 1) then !e else e)) :
    F16.CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod (!e)) (χ.prod e) s) (TWM.fundW M i) =
      F16.CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod (!e)) (χ.prod e) (s - 1))
        (TWM.fundW M i) := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hcol ⊢
  rw [alt_snoc, F16.Glue.geometricRepresentation_mul_apply]
  congr 1
  by_cases hk : Even k
  · rw [if_pos hk] at hcol ⊢
    exact fix_weight cs χ (!e) i hcol
  · rw [if_neg hk] at hcol ⊢
    exact fix_weight cs χ e i hcol

end HXW4CAux

theorem W4C.unitProof_W4C : W4C.UNIT_W4C := by
  intro B W _ M _ _ cs χ e
  refine ⟨fun i => ?_, fun i l hli => ?_, fun s i hs ho hi => ?_, fun s i hs he hi => ?_, fun i hi => ?_⟩
  · have h := LD1Aux.weight_spec cs i i
    unfold W4C.formP
    simpa using h
  · have h := LD1Aux.weight_spec cs i l
    unfold W4C.formP
    simpa [hli] using h
  · have hev : Even (s - 1) := by
      obtain ⟨m, hm⟩ := ho
      exact ⟨m, by omega⟩
    have hstep := HXW4CAux.xx_step cs χ e s i hs (by rw [if_pos hev, hi]; cases e <;> decide)
    refine ⟨?_, hstep⟩
    rw [hstep, HXW4CAux.lam_alt cs χ (s - 1) e, HXW4CAux.lam_simpleJ cs χ e i hi, Even.neg_one_pow hev, one_smul]
  · have hod : ¬ Even (s - 1) := by
      intro h
      obtain ⟨m, hm⟩ := h
      obtain ⟨n, hn⟩ := he
      omega
    have hstep := HXW4CAux.xx_step cs χ e s i hs (by rw [if_neg hod, hi]; cases e <;> decide)
    refine ⟨?_, hstep⟩
    have hodd : Odd (s - 1) := Nat.not_even_iff_odd.mp hod
    rw [hstep, HXW4CAux.lam_alt cs χ (s - 1) e, HXW4CAux.lam_simpleK cs χ e i hi, Odd.neg_one_pow hodd, map_neg,
      neg_smul, one_smul, neg_neg]
  · rw [HXW4CAux.lam_negK cs χ e i hi]
    show _ = F16.CoxeterSystem.geometricRepresentation cs 1 (TWM.fundW M i)
    rw [F16.Glue.geometricRepresentation_one_apply]
