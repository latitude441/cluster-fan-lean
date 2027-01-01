/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.L3split

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace W6

open F16

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- The map `F` of the labels for `J` = the class `e`: `F b = b` if `b = -α_j` with `j ∈ J`, and `F b = c_{J'} b`
otherwise (`c_{J'} = χ.prod (!e)`). -/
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

/-- The sequence `b, F' b, F F' b, F' F F' b, ...`: term `n + 1` is `F'` of term `n` for even `n` and `F` of term `n`
for odd `n`. -/
noncomputable def altSeq [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (b : B →₀ ℝ) :
    ℕ → (B →₀ ℝ)
  | 0 => b
  | n + 1 => if Even n then Flab' χ e (altSeq χ e b n) else Flab χ e (altSeq χ e b n)

end Defs

/-- for every finite Coxeter system (irreducible or not), every colouring
and both orders of the pair (`J` = the class `e`), for every label `b` one of the labels `b, F' b, F F' b, F' F F' b, ...`
is a negative simple root. -/
def UNIT_W6 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool),
    ∀ b ∈ aPos cs, ∃ (n : ℕ) (i : B), altSeq χ e b n = -simpleRoot i

end W6

namespace HXW6Aux

open F16

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable {cs : CoxeterSystem M W}

/-- The colouring with the two colours exchanged. -/
def swapC (χ : Bicolouring cs) : Bicolouring cs where
  colour i := !χ.colour i
  comm i j h := χ.comm i j (by simpa using h)

theorem swap_prod (χ : Bicolouring cs) (b : Bool) : (swapC χ).prod b = χ.prod (!b) := by
  unfold Bicolouring.prod
  apply Finset.noncommProd_congr
  · ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, swapC]
    cases h : χ.colour i <;> cases b <;> simp [h]
  · intro x _
    rfl

theorem swap_tau (χ : Bicolouring cs) (b : Bool) (a : B →₀ ℝ) :
    F49.tauC (swapC χ) b a = F49.tauC χ (!b) a := by
  unfold F49.tauC
  rw [swap_prod]
  have hc : (∃ i, (swapC χ).colour i ≠ b ∧ a = -simpleRoot i) ↔ (∃ i, χ.colour i ≠ !b ∧ a = -simpleRoot i) := by
    simp only [swapC]
    constructor
    · rintro ⟨i, hi, ha⟩
      exact ⟨i, by cases h : χ.colour i <;> cases b <;> simp_all, ha⟩
    · rintro ⟨i, hi, ha⟩
      exact ⟨i, by cases h : χ.colour i <;> cases b <;> simp_all, ha⟩
  by_cases h : ∃ i, (swapC χ).colour i ≠ b ∧ a = -simpleRoot i
  · rw [if_pos h, if_pos (hc.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hc.mpr h'))]

variable (χ : Bicolouring cs)

theorem flab_eq (e : Bool) (b : B →₀ ℝ) : W6.Flab χ e b = F49.tauC χ (!e) b := by
  unfold W6.Flab F49.tauC
  have hc : (∃ j : B, χ.colour j = e ∧ b = -simpleRoot j) ↔ (∃ i : B, χ.colour i ≠ !e ∧ b = -simpleRoot i) := by
    constructor
    · rintro ⟨j, hj, hb⟩
      exact ⟨j, by rw [hj]; cases e <;> decide, hb⟩
    · rintro ⟨j, hj, hb⟩
      refine ⟨j, ?_, hb⟩
      cases h : χ.colour j <;> cases e <;> simp_all
  by_cases h : ∃ j : B, χ.colour j = e ∧ b = -simpleRoot j
  · rw [if_pos h, if_pos (hc.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hc.mpr h'))]

theorem flab'_eq (e : Bool) (b : B →₀ ℝ) : W6.Flab' χ e b = F49.tauC χ e b := by
  unfold W6.Flab' F49.tauC
  have hc : (∃ j : B, χ.colour j = !e ∧ b = -simpleRoot j) ↔ (∃ i : B, χ.colour i ≠ e ∧ b = -simpleRoot i) := by
    constructor
    · rintro ⟨j, hj, hb⟩
      exact ⟨j, by rw [hj]; cases e <;> decide, hb⟩
    · rintro ⟨j, hj, hb⟩
      refine ⟨j, ?_, hb⟩
      cases h : χ.colour j <;> cases e <;> simp_all
  by_cases h : ∃ j : B, χ.colour j = !e ∧ b = -simpleRoot j
  · rw [if_pos h, if_pos (hc.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hc.mpr h'))]

theorem alt_even (e : Bool) (b : B →₀ ℝ) (k : ℕ) :
    W6.altSeq χ e b (2 * k) = (fun a => W6.Flab χ e (W6.Flab' χ e a))^[k] b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
    rw [h1]
    show (if Even (2 * k + 1) then _ else _) = _
    rw [if_neg (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one k))]
    show W6.Flab χ e (if Even (2 * k) then _ else _) = _
    rw [if_pos (even_two_mul k)]

theorem pair_rot (e : Bool) : ∃ χ' : Bicolouring cs,
    (fun a => W6.Flab χ e (W6.Flab' χ e a)) = Rphi χ' := by
  cases e
  · refine ⟨χ, funext fun a => ?_⟩
    rw [flab_eq, flab'_eq, (F49.BaseApi.tau_eq16 cs χ).2.1 a]
    rfl
  · refine ⟨swapC χ, funext fun a => ?_⟩
    rw [flab_eq, flab'_eq, (F49.BaseApi.tau_eq16 cs (swapC χ)).2.1 a, swap_tau, swap_tau]
    rfl

end HXW6Aux

theorem W6.unitProof_W6 : W6.UNIT_W6 := by
  intro B W _ M _ _ cs χ e b hb
  obtain ⟨χ', hχ'⟩ := HXW6Aux.pair_rot χ e
  obtain ⟨k, i, hk⟩ := F49.C1Api.iterate_neg cs χ' b hb
  refine ⟨2 * k, i, ?_⟩
  rw [HXW6Aux.alt_even χ e b k, hχ', hk]
