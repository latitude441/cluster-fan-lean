/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Parts of this file are changed copies from the Tau Ceti project (github.com/TauCetiProject/TauCeti), under the Apache License 2.0,
Copyright (c) 2026 The Tau Ceti contributors. -/
module

public import Library.Base016.Basic
public import Library.Base049.Basic
public import Library.StepsL3s.L3split
public import Library.Steps.O2a

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1WALLY

def UNIT_P1WALLY : Prop := P1O2A.WALLY

end P1WALLY

namespace HXP1WALLYAux

namespace F2.CoxParabolic

variable {B N : Type*} [Monoid N]

theorem prod_map_alternatingWord (f : B → N) (i i' : B) (m : ℕ) :
    ((CoxeterSystem.alternatingWord i i' m).map f).prod
      = (if Even m then 1 else f i') * (f i * f i') ^ (m / 2) := by
  induction m with
  | zero => simp [CoxeterSystem.alternatingWord]
  | succ m ih =>
    rw [CoxeterSystem.alternatingWord_succ', List.map_cons, List.prod_cons, ih]
    by_cases hm : Even m
    · have h₁ : ¬ Even (m + 1) := by simp [hm, parity_simps]
      have h₂ : (m + 1) / 2 = m / 2 := Nat.succ_div_of_not_dvd <| by rwa [← even_iff_two_dvd]
      simp [hm, h₁, h₂]
    · have h₁ : Even (m + 1) := by simp [hm, parity_simps]
      have h₂ : (m + 1) / 2 = m / 2 + 1 := Nat.succ_div_of_dvd h₁.two_dvd
      simp [hm, h₁, h₂, ← pow_succ', ← mul_assoc]

private theorem alternatingWord_two_mul_succ (i i' : B) (m : ℕ) :
    CoxeterSystem.alternatingWord i i' (2 * (m + 1))
      = i :: i' :: CoxeterSystem.alternatingWord i i' (2 * m) := by
  have h : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
  rw [h, CoxeterSystem.alternatingWord_succ', CoxeterSystem.alternatingWord_succ']
  simp

private theorem alternatingWord_two_mul_succ' (i i' : B) (m : ℕ) :
    CoxeterSystem.alternatingWord i i' (2 * (m + 1))
      = CoxeterSystem.alternatingWord i i' (2 * m) ++ [i, i'] := by
  have h : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
  rw [h, CoxeterSystem.alternatingWord_succ, CoxeterSystem.alternatingWord_succ]
  simp

theorem reverse_alternatingWord_two_mul (i i' : B) (m : ℕ) :
    (CoxeterSystem.alternatingWord i i' (2 * m)).reverse
      = CoxeterSystem.alternatingWord i' i (2 * m) := by
  induction m with
  | zero => simp [CoxeterSystem.alternatingWord]
  | succ m ih =>
    rw [alternatingWord_two_mul_succ' i i' m, alternatingWord_two_mul_succ i' i m]
    simp [ih]

variable {W : Type*} [Group W] {M : CoxeterMatrix B}

end F2.CoxParabolic

namespace F2.CoxParabolic

open CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local prefix:100 "ℓ " => cs.length
local prefix:100 "π " => cs.wordProd
local prefix:100 "ris " => cs.rightInvSeq
local prefix:100 "lis " => cs.leftInvSeq

section Reduced

variable {cs}

theorem IsReduced.isChain_ne {ω : List B} (hω : cs.IsReduced ω) : ω.IsChain (· ≠ ·) := by
  revert hω
  induction ω with
  | nil => intro _; simp
  | cons a ρ ih =>
      cases ρ with
      | nil => intro _; simp
      | cons b τ =>
          intro hω
          have hρ : cs.IsReduced (b :: τ) := by simpa using hω.drop 1
          refine List.isChain_cons_cons.mpr ⟨?_, ih hρ⟩
          rintro rfl
          have hprod : π (a :: a :: τ) = π τ := by
            rw [cs.wordProd_cons, cs.wordProd_cons, cs.simple_mul_simple_cancel_left]
          have hle := cs.length_wordProd_le τ
          have heq := hω.eq
          rw [hprod] at heq
          simp only [List.length_cons] at heq
          omega

end Reduced

theorem simple_conj_conj (i : B) (w : W) :
    cs.simple i * (cs.simple i * w * cs.simple i) * cs.simple i = w := by
  rw [mul_assoc (cs.simple i) w, cs.simple_mul_simple_cancel_left,
    cs.simple_mul_simple_cancel_right]

theorem simple_conj_eq_simple_iff (i : B) (w : W) :
    cs.simple i * w * cs.simple i = cs.simple i ↔ w = cs.simple i := by
  constructor
  · intro h
    have h' := congrArg (fun x ↦ cs.simple i * x * cs.simple i) h
    simpa [simple_conj_conj cs i w, cs.simple_mul_simple_self i] using h'
  · rintro rfl
    rw [cs.simple_mul_simple_self, one_mul]

theorem leftInvSeq_alternatingWord_two_mul (i i' : B) {m : ℕ}
    (hm : (cs.simple i * cs.simple i') ^ m = 1) :
    lis (CoxeterSystem.alternatingWord i' i (2 * m))
      = ((List.range m).map fun k ↦ cs.simple i' * (cs.simple i * cs.simple i') ^ k)
        ++ ((List.range m).map fun k ↦ cs.simple i' * (cs.simple i * cs.simple i') ^ k) := by
  have hlen : (lis (CoxeterSystem.alternatingWord i' i (2 * m))).length = 2 * m := by
    rw [cs.length_leftInvSeq, CoxeterSystem.length_alternatingWord]
  have hentry : ∀ n : ℕ, π (CoxeterSystem.alternatingWord i i' (2 * n + 1))
      = cs.simple i' * (cs.simple i * cs.simple i') ^ n := by
    intro n
    have hodd : ¬ Even (2 * n + 1) := by simp
    have hdiv : (2 * n + 1) / 2 = n := by omega
    rw [cs.prod_alternatingWord_eq_mul_pow]
    simp [hodd, hdiv]
  refine List.ext_getElem (by rw [hlen]; simp; omega) fun k h₁ h₂ ↦ ?_
  rw [hlen] at h₁
  rw [cs.getElem_leftInvSeq_alternatingWord i' i m k h₁, hentry k]
  rcases lt_or_ge k m with hk | hk
  · rw [List.getElem_append_left (by simpa using hk)]
    simp
  · have hk' : k = (k - m) + m := by omega
    have hpow : (cs.simple i * cs.simple i') ^ (k - m) = (cs.simple i * cs.simple i') ^ k := by
      conv_rhs => rw [hk']
      rw [pow_add, hm, mul_one]
    rw [List.getElem_append_right (by simpa using hk)]
    simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
    rw [hpow]

section Cocycle

variable [DecidableEq W]

def reflectionSwapFun (i : B) (p : W × ZMod 2) : W × ZMod 2 :=
  (cs.simple i * p.1 * cs.simple i, p.2 + if p.1 = cs.simple i then 1 else 0)

theorem reflectionSwapFun_involutive (i : B) :
    Function.Involutive (reflectionSwapFun cs i) := by
  rintro ⟨w, e⟩
  have hz : ∀ e x : ZMod 2, e + x + x = e := by decide
  simp only [reflectionSwapFun, simple_conj_eq_simple_iff cs i w, simple_conj_conj cs i w,
    Prod.mk.injEq, true_and]
  exact hz _ _

def reflectionSwap (i : B) : Equiv.Perm (W × ZMod 2) :=
  (reflectionSwapFun_involutive cs i).toPerm _

theorem reflectionSwap_apply (i : B) (p : W × ZMod 2) :
    reflectionSwap cs i p
      = (cs.simple i * p.1 * cs.simple i, p.2 + if p.1 = cs.simple i then 1 else 0) := (rfl)

theorem prod_map_reflectionSwap_apply (ω : List B) (w : W) (e : ZMod 2) :
    (ω.map (reflectionSwap cs)).prod (w, e)
      = (π ω * w * (π ω)⁻¹, e + (((ris ω).count w : ℕ) : ZMod 2)) := by
  induction ω generalizing w e with
  | nil => simp
  | cons i ω ih =>

    have hris : ris (i :: ω) = ((π ω)⁻¹ * cs.simple i * π ω) :: ris ω := by
      simp [CoxeterSystem.rightInvSeq]
    have hiff : (π ω * w * (π ω)⁻¹ = cs.simple i) ↔ ((π ω)⁻¹ * cs.simple i * π ω = w) := by
      constructor
      · intro h; rw [← h]; simp [mul_assoc]
      · intro h; rw [← h]; simp [mul_assoc]
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih, reflectionSwap_apply, hris]
    refine Prod.ext ?_ ?_
    · simp only [cs.wordProd_cons, mul_inv_rev, cs.inv_simple]
      simp [mul_assoc]
    · simp only [List.count_cons, beq_iff_eq, Nat.cast_add,
        apply_ite ((↑) : ℕ → ZMod 2), Nat.cast_one, Nat.cast_zero, hiff]
      ring

theorem isLiftable_reflectionSwap : M.IsLiftable (reflectionSwap cs) := by
  intro i i'
  have hm : (cs.simple i * cs.simple i') ^ M i i' = 1 := cs.simple_mul_simple_pow i i'
  have hprod : ((CoxeterSystem.alternatingWord i i' (2 * M i i')).map
      (reflectionSwap cs)).prod = (reflectionSwap cs i * reflectionSwap cs i') ^ M i i' := by
    simp [prod_map_alternatingWord]
  have hword : π (CoxeterSystem.alternatingWord i i' (2 * M i i')) = 1 := by
    rw [CoxeterSystem.wordProd]
    simp [prod_map_alternatingWord, hm]
  have hseq : ris (CoxeterSystem.alternatingWord i i' (2 * M i i'))
      = (lis (CoxeterSystem.alternatingWord i' i (2 * M i i'))).reverse := by
    rw [← cs.rightInvSeq_reverse, reverse_alternatingWord_two_mul]
  refine Equiv.ext fun p ↦ ?_
  obtain ⟨w, e⟩ := p
  rw [← hprod, prod_map_reflectionSwap_apply, hword, hseq, List.count_reverse,
    leftInvSeq_alternatingWord_two_mul cs i i' hm, List.count_append, Nat.cast_add,
    CharTwo.add_self_eq_zero]
  simp

noncomputable def reflectionSwapHom : W →* Equiv.Perm (W × ZMod 2) :=
  cs.lift ⟨reflectionSwap cs, isLiftable_reflectionSwap cs⟩

noncomputable def reflectionParity (v t : W) : ZMod 2 :=
  (reflectionSwapHom cs v (t, 0)).2

theorem reflectionSwapHom_wordProd (ω : List B) :
    reflectionSwapHom cs (π ω) = (ω.map (reflectionSwap cs)).prod := by
  rw [CoxeterSystem.wordProd, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ ↦ cs.lift_apply_simple _ i)

theorem reflectionParity_wordProd (ω : List B) (t : W) :
    reflectionParity cs (π ω) t = (((ris ω).count t : ℕ) : ZMod 2) := by
  simp only [reflectionParity, reflectionSwapHom_wordProd, prod_map_reflectionSwap_apply]
  simp

theorem reflectionSwapHom_apply (v : W) (p : W × ZMod 2) :
    reflectionSwapHom cs v p = (v * p.1 * v⁻¹, p.2 + reflectionParity cs v p.1) := by
  obtain ⟨w, e⟩ := p
  obtain ⟨ω, -, rfl⟩ := cs.exists_isReduced v
  simp only [reflectionParity, reflectionSwapHom_wordProd, prod_map_reflectionSwap_apply]
  simp

theorem reflectionParity_one (t : W) : reflectionParity cs 1 t = 0 := by
  simp [reflectionParity]

theorem reflectionParity_mul (u v t : W) :
    reflectionParity cs (u * v) t
      = reflectionParity cs u (v * t * v⁻¹) + reflectionParity cs v t := by
  have h : reflectionSwapHom cs (u * v) (t, 0)
      = reflectionSwapHom cs u (reflectionSwapHom cs v (t, 0)) := by
    rw [map_mul, Equiv.Perm.mul_apply]
  have h2 := congrArg Prod.snd h
  rw [reflectionSwapHom_apply cs (u * v) (t, 0), reflectionSwapHom_apply cs v (t, 0),
    reflectionSwapHom_apply cs u] at h2
  simpa [add_comm] using h2

theorem reflectionParity_inv (v t : W) :
    reflectionParity cs v⁻¹ (v * t * v⁻¹) = reflectionParity cs v t := by
  have h : reflectionParity cs (v⁻¹ * v) t = 0 := by rw [inv_mul_cancel, reflectionParity_one]
  rw [reflectionParity_mul] at h
  have h2 : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
  exact h2 _ _ h

theorem reflectionParity_simple_self (i : B) :
    reflectionParity cs (cs.simple i) (cs.simple i) = 1 := by
  rw [reflectionParity, reflectionSwapHom, cs.lift_apply_simple, reflectionSwap_apply]
  simp

theorem reflectionParity_self_of_isReflection {t : W} (ht : cs.IsReflection t) :
    reflectionParity cs t t = 1 := by
  obtain ⟨v, i, rfl⟩ := ht
  have hsplit : v * (cs.simple i * v⁻¹) = v * cs.simple i * v⁻¹ := by simp [mul_assoc]
  have hconj : cs.simple i * v⁻¹ * (v * cs.simple i * v⁻¹) * (cs.simple i * v⁻¹)⁻¹
      = cs.simple i := by simp [mul_assoc]
  have hconj' : v⁻¹ * (v * cs.simple i * v⁻¹) * v⁻¹⁻¹ = cs.simple i := by simp [mul_assoc]
  have key1 := reflectionParity_mul cs v (cs.simple i * v⁻¹) (v * cs.simple i * v⁻¹)
  rw [hsplit, hconj] at key1
  have key2 := reflectionParity_mul cs (cs.simple i) v⁻¹ (v * cs.simple i * v⁻¹)
  rw [hconj', reflectionParity_simple_self, reflectionParity_inv] at key2
  rw [key1, key2]
  generalize reflectionParity cs v (cs.simple i) = x
  revert x
  decide

theorem isRightInversion_of_reflectionParity {v t : W}
    (h : reflectionParity cs v t = 1) : cs.IsRightInversion v t := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced v
  rw [reflectionParity_wordProd] at h
  refine cs.isRightInversion_of_mem_rightInvSeq hω ?_
  by_contra hmem
  rw [List.count_eq_zero.mpr hmem, Nat.cast_zero] at h
  exact zero_ne_one h

theorem reflectionParity_of_isRightInversion {v t : W}
    (h : cs.IsRightInversion v t) : reflectionParity cs v t = 1 := by
  by_contra hne
  have h0 : reflectionParity cs v t = 0 := by
    revert hne
    generalize reflectionParity cs v t = x
    revert x
    decide
  have he : t * t * t⁻¹ = t := by rw [h.1.mul_self, one_mul, h.1.inv]
  have hvt : reflectionParity cs (v * t) t = 1 := by
    rw [reflectionParity_mul, he, h0, reflectionParity_self_of_isReflection cs h.1, zero_add]
  exact h.1.not_isRightInversion_mul_left_iff.mpr h (isRightInversion_of_reflectionParity cs hvt)

end Cocycle

theorem mem_rightInvSeq_of_isRightInversion (ω : List B) {t : W}
    (ht : cs.IsRightInversion (π ω) t) : t ∈ ris ω := by
  classical
  by_contra hmem
  have hp := reflectionParity_of_isRightInversion cs ht
  rw [reflectionParity_wordProd, List.count_eq_zero.mpr hmem, Nat.cast_zero] at hp
  exact zero_ne_one hp

theorem mem_leftInvSeq_of_isLeftInversion (ω : List B) {t : W}
    (ht : cs.IsLeftInversion (π ω) t) : t ∈ lis ω := by
  rw [← List.mem_reverse, ← cs.rightInvSeq_reverse]
  refine mem_rightInvSeq_of_isRightInversion cs _ ?_
  rwa [cs.wordProd_reverse, CoxeterSystem.isRightInversion_inv_iff]

@[simp]
theorem mem_rightInvSeq_iff_isRightInversion {ω : List B} (hω : cs.IsReduced ω) {t : W} :
    t ∈ ris ω ↔ cs.IsRightInversion (π ω) t :=
  ⟨cs.isRightInversion_of_mem_rightInvSeq hω, mem_rightInvSeq_of_isRightInversion cs ω⟩

@[simp]
theorem mem_leftInvSeq_iff_isLeftInversion {ω : List B} (hω : cs.IsReduced ω) {t : W} :
    t ∈ lis ω ↔ cs.IsLeftInversion (π ω) t :=
  ⟨cs.isLeftInversion_of_mem_leftInvSeq hω, mem_leftInvSeq_of_isLeftInversion cs ω⟩

theorem strongExchange {ω : List B} {t : W} (ht : cs.IsLeftInversion (π ω) t) :
    ∃ j < ω.length, t * π ω = π (ω.eraseIdx j) := by
  obtain ⟨j, hj, hjt⟩ := List.mem_iff_getElem.mp (mem_leftInvSeq_of_isLeftInversion cs ω ht)
  rw [cs.length_leftInvSeq] at hj
  refine ⟨j, hj, ?_⟩
  rw [← hjt, ← List.getD_eq_getElem (lis ω) 1 (by rw [cs.length_leftInvSeq]; exact hj),
    cs.getD_leftInvSeq_mul_wordProd]

theorem strongExchange_right {ω : List B} {t : W} (ht : cs.IsRightInversion (π ω) t) :
    ∃ j < ω.length, π ω * t = π (ω.eraseIdx j) := by
  obtain ⟨j, hj, hjt⟩ := List.mem_iff_getElem.mp (mem_rightInvSeq_of_isRightInversion cs ω ht)
  rw [cs.length_rightInvSeq] at hj
  refine ⟨j, hj, ?_⟩
  rw [← hjt, ← List.getD_eq_getElem (ris ω) 1 (by rw [cs.length_rightInvSeq]; exact hj),
    cs.wordProd_mul_getD_rightInvSeq]

theorem exchangeCondition {ω : List B} (hω : cs.IsReduced ω) {i : B}
    (hi : cs.IsLeftDescent (π ω) i) :
    ∃ j < ω.length, cs.simple i * π ω = π (ω.eraseIdx j) ∧ cs.IsReduced (ω.eraseIdx j) := by
  obtain ⟨j, hj, hje⟩ :=
    strongExchange cs ((cs.isLeftInversion_simple_iff_isLeftDescent _ i).mpr hi)
  refine ⟨j, hj, hje, ?_⟩
  have hlen : (ω.eraseIdx j).length + 1 = ω.length := List.length_eraseIdx_add_one hj
  have hl : ℓ (π (ω.eraseIdx j)) + 1 = ω.length := by
    rw [← hje, cs.isLeftDescent_iff.mp hi, hω.eq]

  exact show ℓ (π (ω.eraseIdx j)) = (ω.eraseIdx j).length from by omega

theorem exchangeCondition_right {ω : List B} (hω : cs.IsReduced ω) {i : B}
    (hi : cs.IsRightDescent (π ω) i) :
    ∃ j < ω.length, π ω * cs.simple i = π (ω.eraseIdx j) ∧ cs.IsReduced (ω.eraseIdx j) := by
  obtain ⟨j, hj, hje⟩ :=
    strongExchange_right cs ((cs.isRightInversion_simple_iff_isRightDescent _ i).mpr hi)
  refine ⟨j, hj, hje, ?_⟩
  have hlen : (ω.eraseIdx j).length + 1 = ω.length := List.length_eraseIdx_add_one hj
  have hl : ℓ (π (ω.eraseIdx j)) + 1 = ω.length := by
    rw [← hje, cs.isRightDescent_iff.mp hi, hω.eq]

  exact show ℓ (π (ω.eraseIdx j)) = (ω.eraseIdx j).length from by omega

theorem deletionCondition {ω : List B} (hω : ¬ cs.IsReduced ω) :
    ∃ j k, j < k ∧ k < ω.length ∧ π ω = π ((ω.eraseIdx k).eraseIdx j) := by
  classical
  have hex : ∃ k, ¬ cs.IsReduced (List.take (k + 1) ω) :=
    ⟨ω.length, by rwa [List.take_of_length_le (by omega)]⟩
  set k := Nat.find hex
  have hk : ¬ cs.IsReduced (List.take (k + 1) ω) := Nat.find_spec hex
  have hred : cs.IsReduced (List.take k ω) := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0]
      simp [CoxeterSystem.IsReduced]
    · have h := Nat.find_min hex (m := k - 1) (by omega)
      have hk1 : k - 1 + 1 = k := by omega
      rw [not_not, hk1] at h
      exact h
  have hklt : k < ω.length := by
    by_contra hcon
    rw [List.take_of_length_le (by omega)] at hred
    exact hω hred
  have hlenk : (List.take k ω).length = k := by rw [List.length_take]; omega
  have hlen1 : (List.take (k + 1) ω).length = k + 1 := by rw [List.length_take]; omega
  have hprod : π (List.take (k + 1) ω) = π (List.take k ω) * cs.simple ω[k] := by
    rw [← List.take_concat_get hklt, List.concat_eq_append, cs.wordProd_append,
      cs.wordProd_singleton]
  have hdesc : cs.IsRightDescent (π (List.take k ω)) ω[k] := by
    by_contra hcon
    rw [cs.not_isRightDescent_iff] at hcon

    exact hk (show ℓ (π (List.take (k + 1) ω)) = (List.take (k + 1) ω).length from by
      rw [hprod, hcon, hred.eq, hlenk, hlen1])
  obtain ⟨j, hj, hje, -⟩ := exchangeCondition_right cs hred hdesc
  rw [hlenk] at hj
  refine ⟨j, k, hj, hklt, ?_⟩
  have hera : (ω.eraseIdx k).eraseIdx j
      = ((List.take k ω).eraseIdx j) ++ List.drop (k + 1) ω := by
    rw [List.eraseIdx_eq_take_drop_succ ω k,
      List.eraseIdx_append_of_lt_length (by rw [hlenk]; exact hj)]
  rw [hera, cs.wordProd_append, ← hje, ← hprod, ← cs.wordProd_append, List.take_append_drop]

theorem exists_isReduced_sublist (ω : List B) :
    ∃ σ : List B, σ.Sublist ω ∧ cs.IsReduced σ ∧ π σ = π ω := by
  suffices H : ∀ n : ℕ, ∀ ω : List B, ω.length ≤ n →
      ∃ σ : List B, σ.Sublist ω ∧ cs.IsReduced σ ∧ π σ = π ω from H ω.length ω le_rfl
  intro n
  induction n with
  | zero =>
    intro ω hω

    obtain rfl : ω = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hω)
    exact ⟨[], List.Sublist.refl [], by simp [CoxeterSystem.IsReduced], rfl⟩
  | succ n ih =>
    intro ω hω
    by_cases hred : cs.IsReduced ω
    · exact ⟨ω, List.Sublist.refl ω, hred, rfl⟩
    obtain ⟨j, k, -, hk, hprod⟩ := deletionCondition cs hred
    have hlen : ((ω.eraseIdx k).eraseIdx j).length ≤ n := by
      have h₁ := (List.eraseIdx_sublist (ω.eraseIdx k) j).length_le
      have h₂ := List.length_eraseIdx_add_one hk
      omega
    obtain ⟨σ, hσ, hσred, hσprod⟩ := ih ((ω.eraseIdx k).eraseIdx j) hlen
    exact ⟨σ, hσ.trans ((List.eraseIdx_sublist (ω.eraseIdx k) j).trans
      (List.eraseIdx_sublist ω k)), hσred, by rw [hσprod, ← hprod]⟩

end F2.CoxParabolic

namespace F2.CoxParabolic

open CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local prefix:100 "s " => cs.simple
local prefix:100 "π " => cs.wordProd
local prefix:100 "ℓ " => cs.length

def parabolic (J : Set B) : Subgroup W := Subgroup.closure (cs.simple '' J)

theorem simple_mem_parabolic {J : Set B} {i : B} (hi : i ∈ J) : s i ∈ parabolic cs J :=
  Subgroup.subset_closure ⟨i, hi, rfl⟩

@[simp]
theorem parabolic_le_iff {J : Set B} {H : Subgroup W} :
    parabolic cs J ≤ H ↔ ∀ i ∈ J, s i ∈ H := by
  rw [parabolic, Subgroup.closure_le, Set.image_subset_iff]
  exact Iff.rfl

@[simp]
theorem parabolic_empty : parabolic cs (∅ : Set B) = ⊥ := by
  rw [parabolic, Set.image_empty, Subgroup.closure_empty]

theorem wordProd_mem_parabolic {J : Set B} {ω : List B} (hω : ∀ i ∈ ω, i ∈ J) :
    π ω ∈ parabolic cs J := by
  induction ω with
  | nil => simp
  | cons a ω ih =>
    rw [cs.wordProd_cons]
    exact mul_mem (simple_mem_parabolic cs (hω a (by simp)))
      (ih fun i hi => hω i (List.mem_cons_of_mem a hi))

@[simp]
theorem parabolic_univ : parabolic cs (Set.univ : Set B) = ⊤ := by
  refine le_antisymm le_top fun w _ => ?_
  obtain ⟨ω, rfl⟩ := cs.wordProd_surjective w
  exact wordProd_mem_parabolic cs fun i _ => Set.mem_univ i

theorem exists_wordProd_eq_of_mem_parabolic {J : Set B} {w : W} (hw : w ∈ parabolic cs J) :
    ∃ ω : List B, (∀ i ∈ ω, i ∈ J) ∧ π ω = w := by
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact ⟨[i], by simpa using hi, cs.wordProd_singleton i⟩
  | one => exact ⟨[], by simp, cs.wordProd_nil⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨ω₁, h₁, rfl⟩ := ihx
    obtain ⟨ω₂, h₂, rfl⟩ := ihy
    refine ⟨ω₁ ++ ω₂, fun i hi => ?_, cs.wordProd_append ω₁ ω₂⟩
    rcases List.mem_append.mp hi with hi | hi
    exacts [h₁ i hi, h₂ i hi]
  | inv x _ ih =>
    obtain ⟨ω, h, rfl⟩ := ih
    exact ⟨ω.reverse, fun i hi => h i (by simpa using hi), cs.wordProd_reverse ω⟩

theorem mem_parabolic_iff_exists_wordProd_eq {J : Set B} {w : W} :
    w ∈ parabolic cs J ↔ ∃ ω : List B, (∀ i ∈ ω, i ∈ J) ∧ π ω = w :=
  ⟨exists_wordProd_eq_of_mem_parabolic cs,
    fun ⟨_, hω, hp⟩ => hp ▸ wordProd_mem_parabolic cs hω⟩

theorem exists_isReduced_wordProd_eq_of_mem_parabolic {J : Set B} {w : W}
    (hw : w ∈ parabolic cs J) :
    ∃ ω : List B, cs.IsReduced ω ∧ (∀ i ∈ ω, i ∈ J) ∧ π ω = w := by
  obtain ⟨ω, hωJ, rfl⟩ := exists_wordProd_eq_of_mem_parabolic cs hw
  obtain ⟨σ, hsub, hred, hprod⟩ := exists_isReduced_sublist cs ω
  exact ⟨σ, hred, fun i hi => hωJ i (hsub.subset hi), hprod⟩

theorem simple_mem_parabolic_of_isLeftDescent {J : Set B} {w : W} (hw : w ∈ parabolic cs J)
    {i : B} (hi : cs.IsLeftDescent w i) : s i ∈ parabolic cs J := by
  obtain ⟨ω, hred, hωJ, rfl⟩ := exists_isReduced_wordProd_eq_of_mem_parabolic cs hw
  obtain ⟨k, -, hke, -⟩ := exchangeCondition cs hred hi
  have h : s i = π (ω.eraseIdx k) * (π ω)⁻¹ := by
    rw [← hke, mul_assoc, mul_inv_cancel, mul_one]
  rw [h]
  exact mul_mem
    (wordProd_mem_parabolic cs fun a ha => hωJ a (List.mem_of_mem_eraseIdx ha)) (inv_mem hw)

theorem simple_mem_parabolic_of_isReduced {J : Set B} :
    ∀ ω : List B, cs.IsReduced ω → π ω ∈ parabolic cs J → ∀ i ∈ ω, s i ∈ parabolic cs J := by
  intro ω
  induction ω with
  | nil => simp
  | cons a ω ih =>
    intro hred hw
    have hlen : ℓ (π (a :: ω)) = ω.length + 1 := by simpa using hred.eq
    have hcancel : π ω = s a * π (a :: ω) := by
      rw [cs.wordProd_cons, cs.simple_mul_simple_cancel_left]
    have hredω : cs.IsReduced ω := by simpa using hred.drop 1
    have hdesc : cs.IsLeftDescent (π (a :: ω)) a :=
      cs.isLeftDescent_iff.mpr (by rw [← hcancel, hlen, hredω.eq])
    have hsa : s a ∈ parabolic cs J := simple_mem_parabolic_of_isLeftDescent cs hw hdesc
    have hωmem : π ω ∈ parabolic cs J := by rw [hcancel]; exact mul_mem hsa hw
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hsa
    · exact ih hredω hωmem i hi

theorem exists_rightDescent_mem_of_mem_parabolic_of_ne_one {J : Set B} {v : W}
    (hv : v ∈ parabolic cs J) (hv₁ : v ≠ 1) : ∃ i ∈ J, cs.IsRightDescent v i := by
  obtain ⟨ω, hred, hωJ, rfl⟩ := exists_isReduced_wordProd_eq_of_mem_parabolic cs hv
  obtain rfl | ⟨ω', i, rfl⟩ := List.eq_nil_or_concat' ω
  · exact absurd cs.wordProd_nil hv₁

  refine ⟨i, hωJ i (by simp), ?_⟩
  rw [IsRightDescent, hred.eq, cs.wordProd_append, cs.wordProd_singleton,
    cs.simple_mul_simple_cancel_right, List.length_append, List.length_singleton]
  exact Nat.lt_succ_of_le (cs.length_wordProd_le ω')

def IsMinimalCosetRep (J : Set B) (u : W) : Prop := ∀ v ∈ parabolic cs J, ℓ u ≤ ℓ (u * v)

theorem exists_isMinimalCosetRep (J : Set B) (w : W) :
    ∃ v ∈ parabolic cs J, IsMinimalCosetRep cs J (w * v) := by
  classical
  have hex : ∃ n : ℕ, ∃ v, v ∈ parabolic cs J ∧ ℓ (w * v) = n :=
    ⟨ℓ (w * 1), 1, one_mem _, rfl⟩
  obtain ⟨v₀, hv₀mem, hv₀⟩ := Nat.find_spec hex
  refine ⟨v₀, hv₀mem, fun v hv => ?_⟩
  rw [hv₀, mul_assoc]
  exact Nat.find_le ⟨v₀ * v, mul_mem hv₀mem hv, rfl⟩

private theorem not_isRightDescent_mul_of_isMinimalCosetRep_aux {J : Set B} {u : W}
    (hu : IsMinimalCosetRep cs J u) {v : W} (hv : v ∈ parabolic cs J) (huv : ℓ (u * v) = ℓ u + ℓ v)
    {i : B} (hi : s i ∈ parabolic cs J) (hvi : ¬ cs.IsRightDescent v i) :
    ¬ cs.IsRightDescent (u * v) i := by
  intro hdesc
  obtain ⟨α, hαred, rfl⟩ := cs.exists_isReduced u
  obtain ⟨ω, hωred, rfl⟩ := cs.exists_isReduced v
  rw [← cs.wordProd_append] at huv hdesc

  have hcat : cs.IsReduced (α ++ ω) :=
    show ℓ (π (α ++ ω)) = (α ++ ω).length by rw [huv, hαred.eq, hωred.eq, List.length_append]
  obtain ⟨k, hk, hke, -⟩ := exchangeCondition_right cs hcat hdesc
  rw [List.length_append] at hk
  rcases Nat.lt_or_ge k α.length with hkα | hkα
  ·
    rw [List.eraseIdx_append_of_lt_length hkα, cs.wordProd_append, cs.wordProd_append] at hke
    have hmin := hu _ (mul_mem (mul_mem hv hi) (inv_mem hv))
    rw [← mul_assoc, ← mul_assoc, hke, mul_inv_cancel_right, hαred.eq] at hmin
    have := cs.length_wordProd_le (α.eraseIdx k)
    have := List.length_eraseIdx_add_one hkα
    omega
  ·
    rw [List.eraseIdx_append_of_length_le hkα, cs.wordProd_append, cs.wordProd_append,
      mul_assoc] at hke
    have hle := cs.length_wordProd_le (ω.eraseIdx (k - α.length))
    rw [← mul_left_cancel hke, cs.not_isRightDescent_iff.mp hvi, hωred.eq] at hle
    have := List.length_eraseIdx_add_one (by omega : k - α.length < ω.length)
    omega

theorem length_mul_of_isMinimalCosetRep {J : Set B} {u : W} (hu : IsMinimalCosetRep cs J u)
    {v : W} (hv : v ∈ parabolic cs J) : ℓ (u * v) = ℓ u + ℓ v := by
  obtain ⟨n, hn⟩ : ∃ n, ℓ v = n := ⟨_, rfl⟩
  induction n generalizing v with
  | zero => simp [cs.length_eq_zero_iff.mp hn]
  | succ n ih =>

    obtain ⟨j, hj, hdesc⟩ := exists_rightDescent_mem_of_mem_parabolic_of_ne_one cs hv fun h => by
      simp [h] at hn
    have hlen := cs.isRightDescent_iff.mp hdesc
    have hvj : v * s j ∈ parabolic cs J := mul_mem hv (simple_mem_parabolic cs hj)
    have hIH := ih hvj (by omega)
    have h := cs.not_isRightDescent_iff.mp <|
      not_isRightDescent_mul_of_isMinimalCosetRep_aux cs hu hvj hIH (simple_mem_parabolic cs hj)
        (cs.isRightDescent_iff_not_isRightDescent_mul.mp hdesc)
    rw [hIH, ← mul_assoc, cs.simple_mul_simple_cancel_right] at h
    omega

@[simp]
theorem isMinimalCosetRep_iff {J : Set B} {u : W} :
    IsMinimalCosetRep cs J u ↔ ∀ i ∈ J, ¬ cs.IsRightDescent u i := by
  refine ⟨fun hu i hi hdesc => (hu _ (simple_mem_parabolic cs hi)).not_gt ?_, fun hu => ?_⟩
  · rwa [IsRightDescent] at hdesc

  obtain ⟨v₀, hv₀, hmin⟩ := exists_isMinimalCosetRep cs J u
  obtain ⟨m, y, hy, hm, rfl⟩ : ∃ m y, y ∈ parabolic cs J ∧ IsMinimalCosetRep cs J m ∧ u = m * y :=
    ⟨u * v₀, v₀⁻¹, inv_mem hv₀, hmin, (mul_inv_cancel_right u v₀).symm⟩
  rcases eq_or_ne y 1 with rfl | hy₁
  · rwa [mul_one]

  obtain ⟨i, hiJ, hdesc⟩ := exists_rightDescent_mem_of_mem_parabolic_of_ne_one cs hy hy₁
  refine absurd (cs.isRightDescent_iff.mpr ?_) (hu i hiJ)
  rw [mul_assoc, length_mul_of_isMinimalCosetRep cs hm (mul_mem hy (simple_mem_parabolic cs hiJ)),
    length_mul_of_isMinimalCosetRep cs hm hy, ← cs.isRightDescent_iff.mp hdesc, add_assoc]

end F2.CoxParabolic

namespace F2.CoxParabolic

open CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local prefix:100 "s " => cs.simple
local prefix:100 "π " => cs.wordProd
local prefix:100 "ℓ " => cs.length

theorem simple_mem_parabolic_iff (hinj : Function.Injective cs.simple) {J : Set B} {i : B} :
    s i ∈ parabolic cs J ↔ i ∈ J := by
  refine ⟨fun h => ?_, simple_mem_parabolic cs⟩
  obtain ⟨ω, hred, hωJ, hω⟩ := exists_isReduced_wordProd_eq_of_mem_parabolic cs h
  have hlen : ω.length = 1 := by
    have h1 : ℓ (π ω) = ω.length := hred.eq
    rw [hω, cs.length_simple] at h1
    omega
  obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp hlen
  have hj : s j = s i := by rw [← cs.wordProd_singleton, hω]
  rw [← hinj hj]
  exact hωJ j (by simp)

end F2.CoxParabolic

namespace F8

open F1

attribute [local instance high] Finset.decidableDforallFinset

section GeomRep

open Real

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

noncomputable def geometricReflection (i : B) : Module.End ℝ (B →₀ ℝ) :=
  LinearMap.id -
    (LinearMap.toSpanSingleton ℝ (B →₀ ℝ) (Finsupp.single i 1)).comp
      ((2 : ℝ) • F16.CoxeterMatrix.geometricForm M (Finsupp.single i 1))

theorem isLiftable_geometricReflection : M.IsLiftable (geometricReflection M) := by
  exact F2.CoxGeom.CoxeterMatrix.isLiftable_geometricReflection M

end CoxeterMatrix

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

noncomputable def geometricRepresentation : Representation ℝ W (B →₀ ℝ) :=
  cs.lift ⟨CoxeterMatrix.geometricReflection M, CoxeterMatrix.isLiftable_geometricReflection M⟩

end CoxeterSystem

end GeomRep

section Parabolic

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

def parabolic (cs : CoxeterSystem M W) (J : Set B) : Subgroup W :=
  Subgroup.closure (cs.simple '' J)

end Parabolic

section Roots

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

noncomputable def simpleRoot (i : B) : B →₀ ℝ :=
  Finsupp.single i 1

def roots (cs : CoxeterSystem M W) : Set (B →₀ ℝ) :=
  {β | ∃ (w : W) (i : B), CoxeterSystem.geometricRepresentation cs w (simpleRoot i) = β}

def IsNonneg (v : B →₀ ℝ) : Prop :=
  ∀ i, 0 ≤ v i

def IsNonpos (v : B →₀ ℝ) : Prop :=
  ∀ i, v i ≤ 0

def positiveRoots (cs : CoxeterSystem M W) : Set (B →₀ ℝ) :=
  {β | β ∈ roots cs ∧ IsNonneg β}

end Roots

end F8

namespace F8

section Interfaces

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

def DihFacts (cs : CoxeterSystem M W) : Prop :=
  (∀ (i j : B), i ≠ j → ∀ (ω : List B), cs.IsReduced ω → cs.wordProd ω ∈ parabolic cs {i, j} →
    ω = CoxeterSystem.alternatingWord i j ω.length ∨
      ω = CoxeterSystem.alternatingWord j i ω.length) ∧
  (∀ (i j : B), i ≠ j → ∀ (k : ℕ),
    cs.IsReduced (CoxeterSystem.alternatingWord i j k) ↔ (M i j = 0 ∨ k ≤ M i j))

def TitsFacts (cs : CoxeterSystem M W) : Prop :=
  (∀ (w : W) (i : B), cs.length w < cs.length (w * cs.simple i) →
    IsNonneg (CoxeterSystem.geometricRepresentation cs w (simpleRoot i))) ∧
  (∀ (w : W) (i : B), cs.length (w * cs.simple i) < cs.length w →
    IsNonpos (CoxeterSystem.geometricRepresentation cs w (simpleRoot i))) ∧
  (∀ β ∈ roots cs, (IsNonneg β ∨ IsNonpos β) ∧ ¬ (IsNonneg β ∧ IsNonpos β))

end Interfaces
end F8

namespace F8.Bridge

open Real

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem geometricForm_single_single (i j : B) (a b : ℝ) :
    F16.CoxeterMatrix.geometricForm M (Finsupp.single i a) (Finsupp.single j b) =
      a * b * -cos (π / M i j) :=
  F2.CoxGeom.CoxeterMatrix.geometricForm_single_single M i j a b

theorem geometricForm_comm (u v : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M u v = F16.CoxeterMatrix.geometricForm M v u :=
  F2.CoxGeom.CoxeterMatrix.geometricForm_comm M u v

theorem geometricForm_simpleRoot_simpleRoot (i j : B) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -cos (π / M i j) := by
  rw [simpleRoot, simpleRoot, geometricForm_single_single, one_mul, one_mul]

theorem geometricForm_simpleRoot_self (i : B) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 :=
  F2.CoxGeom.CoxeterMatrix.geometricForm_single_self M i

theorem geometricReflection_apply (i : B) (v : B →₀ ℝ) :
    CoxeterMatrix.geometricReflection M i v =
      v - (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F2.CoxGeom.CoxeterMatrix.geometricReflection_apply M i v

theorem geometricRepresentation_simple (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) = CoxeterMatrix.geometricReflection M i :=
  F2.CoxGeom.CoxeterSystem.geometricRepresentation_simple cs i

theorem geometricRepresentation_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v =
      v - (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i := by
  rw [geometricRepresentation_simple, geometricReflection_apply]

theorem geometricRepresentation_simple_simpleRoot (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) (simpleRoot i) = -simpleRoot i := by
  rw [geometricRepresentation_simple_apply, geometricForm_simpleRoot_self]
  module

theorem geometricForm_geometricRepresentation (cs : CoxeterSystem M W) (w : W) (u v : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w u)
        (CoxeterSystem.geometricRepresentation cs w v) =
      F16.CoxeterMatrix.geometricForm M u v :=
  F2.CoxGeom.CoxeterSystem.geometricForm_geometricRepresentation cs w u v

theorem geometricRepresentation_mul_apply (cs : CoxeterSystem M W) (w w' : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * w') v =
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w' v) := by
  rw [map_mul, Module.End.mul_apply]

theorem geometricRepresentation_one_apply (cs : CoxeterSystem M W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs 1 v = v := by
  rw [map_one, Module.End.one_apply]

theorem geometricRepresentation_inv_apply_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w⁻¹ (CoxeterSystem.geometricRepresentation cs w v) = v := by
  rw [← geometricRepresentation_mul_apply, inv_mul_cancel, geometricRepresentation_one_apply]

theorem geometricRepresentation_mul_simple_simpleRoot (cs : CoxeterSystem M W) (w : W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i) (simpleRoot i) =
      -CoxeterSystem.geometricRepresentation cs w (simpleRoot i) := by
  rw [geometricRepresentation_mul_apply, geometricRepresentation_simple_simpleRoot, map_neg]

theorem geometricForm_root_self (cs : CoxeterSystem M W) (w : W) (i : B) :
    F16.CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w (simpleRoot i))
        (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) = 1 := by
  rw [geometricForm_geometricRepresentation, geometricForm_simpleRoot_self]

theorem simpleRoot_apply_self (i : B) : simpleRoot i i = 1 := by
  simp [simpleRoot]

theorem simpleRoot_ne_zero (i : B) : simpleRoot i ≠ 0 := by
  intro h
  have := congrArg (fun v : B →₀ ℝ => v i) h
  simp [simpleRoot] at this

theorem simpleRoot_mem_roots (cs : CoxeterSystem M W) (i : B) : simpleRoot i ∈ roots cs :=
  ⟨1, i, geometricRepresentation_one_apply cs _⟩

theorem root_ne_zero (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) : β ≠ 0 := by
  obtain ⟨w, i, rfl⟩ := hβ
  intro h
  apply simpleRoot_ne_zero i
  have := congrArg (CoxeterSystem.geometricRepresentation cs w⁻¹) h
  rwa [geometricRepresentation_inv_apply_apply, map_zero] at this

theorem geometricRepresentation_mem_roots (cs : CoxeterSystem M W) (w : W) {β : B →₀ ℝ}
    (hβ : β ∈ roots cs) : CoxeterSystem.geometricRepresentation cs w β ∈ roots cs := by
  obtain ⟨u, i, rfl⟩ := hβ
  exact ⟨w * u, i, geometricRepresentation_mul_apply cs w u _⟩

theorem simple_injective (cs : CoxeterSystem M W) : Function.Injective cs.simple :=
  F2.CoxGeom.CoxeterSystem.simple_injective cs

theorem orderOf_simple_mul_simple (cs : CoxeterSystem M W) (i j : B) :
    orderOf (cs.simple i * cs.simple j) = M i j :=
  F2.CoxGeom.CoxeterSystem.orderOf_simple_mul_simple cs i j

theorem simple_mem_parabolic (cs : CoxeterSystem M W) {J : Set B} {i : B} (hi : i ∈ J) :
    cs.simple i ∈ parabolic cs J :=
  F2.CoxParabolic.simple_mem_parabolic cs hi

theorem simple_mem_parabolic_iff (cs : CoxeterSystem M W) {J : Set B} {i : B} :
    cs.simple i ∈ parabolic cs J ↔ i ∈ J :=
  F2.CoxParabolic.simple_mem_parabolic_iff cs (simple_injective cs)

theorem parabolic_empty (cs : CoxeterSystem M W) : parabolic cs (∅ : Set B) = ⊥ :=
  F2.CoxParabolic.parabolic_empty cs

theorem parabolic_univ (cs : CoxeterSystem M W) : parabolic cs (Set.univ : Set B) = ⊤ :=
  F2.CoxParabolic.parabolic_univ cs

theorem parabolic_le_iff (cs : CoxeterSystem M W) {J : Set B} {H : Subgroup W} :
    parabolic cs J ≤ H ↔ ∀ i ∈ J, cs.simple i ∈ H :=
  F2.CoxParabolic.parabolic_le_iff cs

theorem mem_parabolic_iff_exists_wordProd_eq (cs : CoxeterSystem M W) {J : Set B} {w : W} :
    w ∈ parabolic cs J ↔ ∃ ω : List B, (∀ i ∈ ω, i ∈ J) ∧ cs.wordProd ω = w :=
  F2.CoxParabolic.mem_parabolic_iff_exists_wordProd_eq cs

theorem exists_isReduced_wordProd_eq_of_mem_parabolic (cs : CoxeterSystem M W) {J : Set B} {w : W}
    (hw : w ∈ parabolic cs J) :
    ∃ ω : List B, cs.IsReduced ω ∧ (∀ i ∈ ω, i ∈ J) ∧ cs.wordProd ω = w :=
  F2.CoxParabolic.exists_isReduced_wordProd_eq_of_mem_parabolic cs hw

end F8.Bridge

namespace F8.Dih.Port

open _root_.CoxeterSystem _root_.HXP1WALLYAux.F2.CoxParabolic

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local prefix:100 "s " => cs.simple
local prefix:100 "π " => cs.wordProd
local prefix:100 "ℓ " => cs.length

private theorem eq_alternatingWord_aux :
    ∀ (n : ℕ) (i i' : B) (ω : List B), ω.length = n → (∀ j ∈ ω, j = i ∨ j = i') →
      ω.IsChain (· ≠ ·) → (∀ j ∈ ω.getLast?, j = i') → ω = alternatingWord i i' n := by
  intro n
  induction n with
  | zero =>
      intro i i' ω hlen _ _ _
      rw [List.length_eq_zero_iff] at hlen
      simp [hlen, alternatingWord]
  | succ n ih =>
      intro i i' ω hlen hmem hchain hlast
      obtain rfl | ⟨σ, a, rfl⟩ := List.eq_nil_or_concat' ω
      · simp at hlen
      have ha : i' = a := (hlast a (by simp)).symm
      subst ha
      have hσlen : σ.length = n := by simpa using hlen
      obtain ⟨hσchain, -, hjoin⟩ := List.isChain_append.mp hchain
      have hσ : σ = alternatingWord i' i n := by
        refine ih i' i σ hσlen (fun j hj => (hmem j (by simp [hj])).symm) hσchain ?_
        intro j hj
        have hjne : j ≠ i' := hjoin j hj i' (by simp)
        have hjmem : j ∈ σ := List.mem_of_mem_getLast? hj
        exact (hmem j (by simp [hjmem])).resolve_right hjne
      rw [alternatingWord_succ, hσ]
      simp

theorem eq_alternatingWord_of_forall_mem_pair {i i' : B} {ω : List B}
    (hmem : ∀ j ∈ ω, j = i ∨ j = i') (hchain : ω.IsChain (· ≠ ·))
    (hlast : ∀ j ∈ ω.getLast?, j = i') : ω = alternatingWord i i' ω.length :=
  eq_alternatingWord_aux ω.length i i' ω rfl hmem hchain hlast

theorem eq_alternatingWord_or_of_forall_mem_pair {i i' : B} {ω : List B}
    (hmem : ∀ j ∈ ω, j = i ∨ j = i') (hchain : ω.IsChain (· ≠ ·)) :
    ω = alternatingWord i i' ω.length ∨ ω = alternatingWord i' i ω.length := by
  rcases hgl : ω.getLast? with - | a
  · have hnil : ω = [] := List.getLast?_eq_none_iff.mp hgl
    subst hnil
    exact Or.inl (by simp [alternatingWord])
  · have hamem : a ∈ ω.getLast? := by simp [hgl]
    have hlast : ∀ j ∈ ω.getLast?, j = a := by
      intro j hj
      rw [hgl, Option.mem_some_iff] at hj
      exact hj.symm
    rcases hmem a (List.mem_of_mem_getLast? hamem) with rfl | rfl
    · exact Or.inr (eq_alternatingWord_of_forall_mem_pair (fun j hj => (hmem j hj).symm) hchain
        hlast)
    · exact Or.inl (eq_alternatingWord_of_forall_mem_pair hmem hchain hlast)

theorem eq_alternatingWord_or_of_isReduced {i i' : B} {ω : List B} (hω : cs.IsReduced ω)
    (hmem : ∀ j ∈ ω, j = i ∨ j = i') :
    ω = alternatingWord i i' ω.length ∨ ω = alternatingWord i' i ω.length :=
  eq_alternatingWord_or_of_forall_mem_pair hmem (F2.CoxParabolic.IsReduced.isChain_ne hω)

end F8.Dih.Port

namespace F8.Dih

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem mem_alternatingWord {i j a : B} :
    ∀ {k : ℕ}, a ∈ CoxeterSystem.alternatingWord i j k → a = i ∨ a = j := by
  intro k
  induction k generalizing i j with
  | zero => intro h; simp [CoxeterSystem.alternatingWord] at h
  | succ k ih =>
    intro h
    rw [CoxeterSystem.alternatingWord_succ, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at h
    rcases h with h | h
    · exact (ih h).symm
    · exact Or.inr h

theorem length_wordProd_mod_two (cs : CoxeterSystem M W) (ω : List B) :
    cs.length (cs.wordProd ω) % 2 = ω.length % 2 := by
  induction ω with
  | nil => simp
  | cons a ω ih =>
    rw [cs.wordProd_cons, cs.length_mul_mod_two, cs.length_simple, List.length_cons]
    omega

theorem simple_mul_simple_inv (cs : CoxeterSystem M W) (i j : B) :
    (cs.simple i * cs.simple j)⁻¹ = cs.simple j * cs.simple i := by
  rw [mul_inv_rev, cs.inv_simple, cs.inv_simple]

theorem pow_eq_one_of_wordProd_alternatingWord_eq (cs : CoxeterSystem M W) (i j : B) {k l : ℕ}
    (hpar : k % 2 = l % 2) (hlt : l < k)
    (h : cs.wordProd (CoxeterSystem.alternatingWord i j k) =
      cs.wordProd (CoxeterSystem.alternatingWord i j l)) :
    (cs.simple i * cs.simple j) ^ (k / 2 - l / 2) = 1 := by
  rw [cs.prod_alternatingWord_eq_mul_pow, cs.prod_alternatingWord_eq_mul_pow] at h
  have hev : Even k ↔ Even l := by
    simp only [Nat.even_iff]
    omega
  have hε : (if Even k then (1 : W) else cs.simple j) = (if Even l then 1 else cs.simple j) := by
    simp only [hev]
  rw [hε] at h
  have h' := mul_left_cancel h
  have hkl : k / 2 = l / 2 + (k / 2 - l / 2) := by omega
  rw [hkl, pow_add] at h'
  exact mul_eq_left.mp h'

theorem pow_eq_one_of_wordProd_alternatingWord_eq_swap (cs : CoxeterSystem M W) (i j : B)
    {k l : ℕ} (hpar : k % 2 = l % 2)
    (h : cs.wordProd (CoxeterSystem.alternatingWord i j k) =
      cs.wordProd (CoxeterSystem.alternatingWord j i l)) :
    (cs.simple i * cs.simple j) ^ ((k + l) / 2) = 1 := by
  rw [cs.prod_alternatingWord_eq_mul_pow, cs.prod_alternatingWord_eq_mul_pow,
    ← simple_mul_simple_inv cs i j, inv_pow] at h
  rcases Nat.even_or_odd k with hk | hk
  · have hl : Even l := by
      rw [Nat.even_iff] at hk ⊢
      omega
    simp only [hk, hl, ↓reduceIte, one_mul] at h
    have hkl : (k + l) / 2 = k / 2 + l / 2 := by
      rw [Nat.even_iff] at hk hl
      omega
    rw [hkl, pow_add, h, inv_mul_cancel]
  · have hl : ¬ Even l := by
      rw [Nat.not_even_iff_odd]
      rw [Nat.odd_iff] at hk ⊢
      omega
    have hk' : ¬ Even k := Nat.not_even_iff_odd.mpr hk
    simp only [hk', hl, ↓reduceIte] at h
    have hkl : (k + l) / 2 = k / 2 + l / 2 + 1 := by
      rw [Nat.odd_iff] at hk
      rw [Nat.not_even_iff_odd, Nat.odd_iff] at hl
      omega
    calc (cs.simple i * cs.simple j) ^ ((k + l) / 2)
        = cs.simple i * (cs.simple j * (cs.simple i * cs.simple j) ^ (k / 2)) *
            (cs.simple i * cs.simple j) ^ (l / 2) := by
          rw [hkl, pow_succ', pow_add]
          simp only [mul_assoc]
      _ = cs.simple i * (cs.simple i * ((cs.simple i * cs.simple j) ^ (l / 2))⁻¹) *
            (cs.simple i * cs.simple j) ^ (l / 2) := by rw [h]
      _ = 1 := by rw [cs.simple_mul_simple_cancel_left, inv_mul_cancel]

theorem rotation_pow_ne_one (cs : CoxeterSystem M W) (i j : B) {n : ℕ} (hn : 0 < n)
    (hm : M i j = 0 ∨ n < M i j) : (cs.simple i * cs.simple j) ^ n ≠ 1 := by
  intro h
  have hd := orderOf_dvd_of_pow_eq_one h
  rw [Bridge.orderOf_simple_mul_simple] at hd
  rcases hm with h0 | hlt
  · rw [h0, zero_dvd_iff] at hd
    omega
  · have := Nat.le_of_dvd hn hd
    omega

theorem isReduced_alternatingWord_of (cs : CoxeterSystem M W) {i j : B} (_hij : i ≠ j) (k : ℕ)
    (hk : M i j = 0 ∨ k ≤ M i j) : cs.IsReduced (CoxeterSystem.alternatingWord i j k) := by
  by_contra hred
  obtain ⟨σ, hsub, hσred, hσprod⟩ :=
    F2.CoxParabolic.exists_isReduced_sublist cs (CoxeterSystem.alternatingWord i j k)
  have hmem : ∀ a ∈ σ, a = i ∨ a = j := fun a ha => mem_alternatingWord (hsub.subset ha)
  have hlt : σ.length < k := by
    have h1 := hσred.eq
    have h2 := cs.length_wordProd_le (CoxeterSystem.alternatingWord i j k)
    rw [CoxeterSystem.length_alternatingWord] at h2
    have h3 : cs.length (cs.wordProd (CoxeterSystem.alternatingWord i j k)) ≠ k := by
      intro h
      apply hred
      rw [CoxeterSystem.IsReduced, CoxeterSystem.length_alternatingWord]
      exact h
    rw [hσprod] at h1
    omega
  have hpar : k % 2 = σ.length % 2 := by
    have h := length_wordProd_mod_two cs (CoxeterSystem.alternatingWord i j k)
    rw [CoxeterSystem.length_alternatingWord, ← hσprod, hσred.eq] at h
    omega
  have hne : ∀ n : ℕ, 0 < n → n < k → (cs.simple i * cs.simple j) ^ n ≠ 1 := by
    intro n hn hnk
    refine rotation_pow_ne_one cs i j hn ?_
    rcases hk with h0 | hle
    · exact Or.inl h0
    · exact Or.inr (by omega)
  rcases Port.eq_alternatingWord_or_of_isReduced cs hσred hmem with hσ | hσ
  · have h := pow_eq_one_of_wordProd_alternatingWord_eq cs i j hpar hlt
      (hσprod.symm.trans (congrArg cs.wordProd hσ))
    exact hne _ (by omega) (by omega) h
  · have h := pow_eq_one_of_wordProd_alternatingWord_eq_swap cs i j hpar
      (hσprod.symm.trans (congrArg cs.wordProd hσ))
    exact hne _ (by omega) (by omega) h

theorem reducedWord_eq_alternatingWord' (cs : CoxeterSystem M W) {i j : B} (_hij : i ≠ j)
    {ω : List B} (hω : cs.IsReduced ω) (hW : cs.wordProd ω ∈ parabolic cs {i, j}) :
    ω = CoxeterSystem.alternatingWord i j ω.length ∨
      ω = CoxeterSystem.alternatingWord j i ω.length := by

  have hmem : ∀ a ∈ ω, a = i ∨ a = j := by
    intro a ha
    have h1 := F2.CoxParabolic.simple_mem_parabolic_of_isReduced cs ω hω hW a ha
    have h2 : a ∈ ({i, j} : Set B) := (Bridge.simple_mem_parabolic_iff cs).mp h1
    simpa using h2
  exact Port.eq_alternatingWord_or_of_isReduced cs hω hmem

theorem isReduced_alternatingWord_iff' (cs : CoxeterSystem M W) {i j : B} (hij : i ≠ j) (k : ℕ) :
    cs.IsReduced (CoxeterSystem.alternatingWord i j k) ↔ (M i j = 0 ∨ k ≤ M i j) := by
  refine ⟨fun hred => ?_, isReduced_alternatingWord_of cs hij k⟩
  by_cases hM : M i j = 0
  · exact Or.inl hM
  · refine Or.inr (Nat.le_of_not_lt fun hk => ?_)
    exact cs.not_isReduced_alternatingWord i j hM hk hred

end F8.Dih

namespace F8.Tits

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

open Real

noncomputable def dihCoeff (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | (n + 2) => 2 * c * dihCoeff c (n + 1) - dihCoeff c n

theorem dihCoeff_zero (c : ℝ) : dihCoeff c 0 = 0 := rfl

theorem dihCoeff_one (c : ℝ) : dihCoeff c 1 = 1 := rfl

theorem dihCoeff_add_two (c : ℝ) (n : ℕ) :
    dihCoeff c (n + 1 + 1) = 2 * c * dihCoeff c (n + 1) - dihCoeff c n := rfl

theorem dihCoeff_cos_zero (n : ℕ) :
    dihCoeff 1 n = n ∧ dihCoeff 1 (n + 1) = n + 1 := by
  induction n with
  | zero => simp [dihCoeff_zero, dihCoeff_one]
  | succ n ih =>
    refine ⟨by rw [ih.2, Nat.cast_succ], ?_⟩
    rw [dihCoeff_add_two, ih.1, ih.2, Nat.cast_succ]
    ring

theorem dihCoeff_mul_sin (θ : ℝ) (n : ℕ) :
    dihCoeff (cos θ) n * sin θ = sin ((n : ℝ) * θ) ∧
      dihCoeff (cos θ) (n + 1) * sin θ = sin (((n + 1 : ℕ) : ℝ) * θ) := by
  induction n with
  | zero => simp [dihCoeff_zero, dihCoeff_one]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have key : sin (((n + 1 + 1 : ℕ) : ℝ) * θ) =
        2 * cos θ * sin (((n + 1 : ℕ) : ℝ) * θ) - sin ((n : ℝ) * θ) := by
      have e1 : (((n + 1 + 1 : ℕ) : ℝ)) * θ = ((n : ℝ) + 1) * θ + θ := by push_cast; ring
      have e2 : (((n + 1 : ℕ) : ℝ)) * θ = ((n : ℝ) + 1) * θ := by push_cast; ring
      have e3 : (n : ℝ) * θ = ((n : ℝ) + 1) * θ - θ := by ring
      rw [e1, e2, e3, sin_add, sin_sub]
      ring
    rw [key, dihCoeff_add_two, ← ih.1, ← ih.2]
    ring

theorem dihCoeff_nonneg {m : ℕ} (hm : m ≠ 1) {n : ℕ} (h : m = 0 ∨ n ≤ m) :
    0 ≤ dihCoeff (cos (π / (m : ℝ))) n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp only [Nat.cast_zero, div_zero, cos_zero]
    rw [(dihCoeff_cos_zero n).1]
    positivity
  · have hn : n ≤ m := h.resolve_left (by omega)
    have hm2' : 2 ≤ m := by omega
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2'
    have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
    have hθ0 : 0 < π / (m : ℝ) := div_pos pi_pos hmpos
    have hθπ : π / (m : ℝ) < π := by
      rw [div_lt_iff₀ hmpos]
      nlinarith [pi_pos]
    have hsin : 0 < sin (π / (m : ℝ)) := sin_pos_of_pos_of_lt_pi hθ0 hθπ
    have hnθ : (n : ℝ) * (π / (m : ℝ)) ≤ π := by
      have hnm : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hn
      calc (n : ℝ) * (π / (m : ℝ)) ≤ (m : ℝ) * (π / (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hnm hθ0.le
        _ = π := by field_simp
    have hs : 0 ≤ sin ((n : ℝ) * (π / (m : ℝ))) :=
      sin_nonneg_of_nonneg_of_le_pi (by positivity) hnθ
    have hx := (dihCoeff_mul_sin (π / (m : ℝ)) n).1
    by_contra hneg
    rw [not_le] at hneg
    have : dihCoeff (cos (π / (m : ℝ))) n * sin (π / (m : ℝ)) < 0 := mul_neg_of_neg_of_pos hneg hsin
    linarith

theorem simple_apply_pair_right (cs : CoxeterSystem M W) (i j : B) (p q : ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple j) (p • simpleRoot i + q • simpleRoot j) =
      p • simpleRoot i + (2 * cos (π / (M i j : ℝ)) * p - q) • simpleRoot j := by
  rw [Bridge.geometricRepresentation_simple_apply, map_add, map_smul, map_smul,
    Bridge.geometricForm_simpleRoot_simpleRoot (M := M) j i,
    Bridge.geometricForm_simpleRoot_self (M := M) j, M.symmetric j i]
  simp only [smul_eq_mul]
  module

theorem simple_apply_pair_left (cs : CoxeterSystem M W) (i j : B) (p q : ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) (p • simpleRoot i + q • simpleRoot j) =
      (2 * cos (π / (M i j : ℝ)) * q - p) • simpleRoot i + q • simpleRoot j := by
  rw [Bridge.geometricRepresentation_simple_apply, map_add, map_smul, map_smul,
    Bridge.geometricForm_simpleRoot_simpleRoot (M := M) i j,
    Bridge.geometricForm_simpleRoot_self (M := M) i]
  simp only [smul_eq_mul]
  module

theorem alternatingWord_apply (cs : CoxeterSystem M W) (i j : B) (k : ℕ) :
    CoxeterSystem.geometricRepresentation cs (cs.wordProd (CoxeterSystem.alternatingWord i j k))
        (simpleRoot i) =
      (if Even k then dihCoeff (cos (π / (M i j : ℝ))) (k + 1)
        else dihCoeff (cos (π / (M i j : ℝ))) k) • simpleRoot i +
      (if Even k then dihCoeff (cos (π / (M i j : ℝ))) k
        else dihCoeff (cos (π / (M i j : ℝ))) (k + 1)) • simpleRoot j := by
  induction k with
  | zero =>
    simp [CoxeterSystem.alternatingWord, dihCoeff_zero, dihCoeff_one]
  | succ k ih =>
    rw [CoxeterSystem.alternatingWord_succ', cs.wordProd_cons,
      Bridge.geometricRepresentation_mul_apply, ih]
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := Nat.even_add_one.not.mpr (not_not.mpr hk)
      rw [ite_eq_left hk, ite_eq_left hk, ite_eq_left hk, ite_eq_right hk1, ite_eq_right hk1,
        simple_apply_pair_right, dihCoeff_add_two]
    · have hk1 : Even (k + 1) := Nat.even_add_one.mpr hk
      rw [ite_eq_right hk, ite_eq_right hk, ite_eq_right hk, ite_eq_left hk1, ite_eq_left hk1,
        simple_apply_pair_left, dihCoeff_add_two]

theorem isNonneg_add_smul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {x y : B →₀ ℝ} (hx : IsNonneg x)
    (hy : IsNonneg y) : IsNonneg (a • x + b • y) := by
  intro l
  rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx l)) (mul_nonneg hb (hy l))

theorem key_lemma (cs : CoxeterSystem M W) (hD : DihFacts cs) :
    ∀ (n : ℕ) (w : W), cs.length w = n → ∀ i : B, cs.length w < cs.length (w * cs.simple i) →
      IsNonneg (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hwn i hwi
  by_cases hw1 : w = 1
  · classical
    subst hw1
    rw [Bridge.geometricRepresentation_one_apply]
    intro l
    rw [simpleRoot, Finsupp.single_apply]
    split_ifs <;> norm_num
  obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hw1
  have hj' : cs.length (w * cs.simple j) < cs.length w := hj
  have hij : i ≠ j := by
    rintro rfl
    omega

  obtain ⟨y, hyJ, hmin⟩ := F2.CoxParabolic.exists_isMinimalCosetRep cs ({i, j} : Set B) w
  obtain ⟨v, hv⟩ : ∃ v, v = w * y := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = y⁻¹ := ⟨_, rfl⟩
  rw [← hv] at hmin
  have huJ : u ∈ F2.CoxParabolic.parabolic cs ({i, j} : Set B) := by
    rw [hu]; exact inv_mem hyJ
  have hw : w = v * u := by rw [hv, hu, mul_inv_cancel_right]
  have hlen : cs.length w = cs.length v + cs.length u := by
    rw [hw]; exact F2.CoxParabolic.length_mul_of_isMinimalCosetRep cs hmin huJ
  have hvdesc := (F2.CoxParabolic.isMinimalCosetRep_iff cs).1 hmin
  have hnd : ∀ k ∈ ({i, j} : Set B), cs.length v < cs.length (v * cs.simple k) := by
    intro k hk
    have h1 := hvdesc k hk
    have h2 := cs.length_mul_simple_ne v k
    unfold CoxeterSystem.IsRightDescent at h1
    omega
  have hu1 : u ≠ 1 := by
    intro h
    have hwv : w = v := by rw [hw, h, mul_one]
    have := hnd j (by simp)
    rw [← hwv] at this
    omega
  have hulen : 0 < cs.length u := by
    rcases Nat.eq_zero_or_pos (cs.length u) with h | h
    · exact absurd ((cs.length_eq_zero_iff).1 h) hu1
    · exact h
  have hvlt : cs.length v < n := by omega
  have hvi := ih _ hvlt v rfl i (hnd i (by simp))
  have hvj := ih _ hvlt v rfl j (hnd j (by simp))

  have hsi : cs.simple i ∈ F2.CoxParabolic.parabolic cs ({i, j} : Set B) :=
    F2.CoxParabolic.simple_mem_parabolic cs (by simp)
  have hui : cs.length u < cs.length (u * cs.simple i) := by
    have h1 : cs.length (w * cs.simple i) = cs.length v + cs.length (u * cs.simple i) := by
      rw [hw, mul_assoc]
      exact F2.CoxParabolic.length_mul_of_isMinimalCosetRep cs hmin (mul_mem huJ hsi)
    omega

  obtain ⟨ω, hωred, hωu⟩ := cs.exists_isReduced u
  have hωlen : ω.length = cs.length u := by
    rw [hωu]; exact (hωred : cs.length (cs.wordProd ω) = ω.length).symm
  have hωJ : cs.wordProd ω ∈ parabolic cs ({i, j} : Set B) := by rw [← hωu]; exact huJ
  rcases hD.1 i j hij ω hωred hωJ with hω | hω
  ·
    have hred : cs.IsReduced (CoxeterSystem.alternatingWord j i (ω.length + 1)) := by
      unfold CoxeterSystem.IsReduced
      rw [CoxeterSystem.length_alternatingWord, CoxeterSystem.alternatingWord_succ, ← hω,
        cs.wordProd_concat, ← hωu]
      rcases cs.length_mul_simple u i with h | h <;> omega
    have hM := (hD.2 j i hij.symm (ω.length + 1)).1 hred
    rw [M.symmetric j i] at hM
    have hoff : M i j ≠ 1 := M.off_diagonal i j hij
    have hx0 : 0 ≤ dihCoeff (cos (π / (M i j : ℝ))) ω.length :=
      dihCoeff_nonneg hoff (hM.imp id (fun h => by omega))
    have hx1 : 0 ≤ dihCoeff (cos (π / (M i j : ℝ))) (ω.length + 1) :=
      dihCoeff_nonneg hoff hM
    have hσu := alternatingWord_apply cs i j ω.length
    rw [← hω, ← hωu] at hσu
    rw [hw, Bridge.geometricRepresentation_mul_apply, hσu, map_add, map_smul, map_smul]
    apply isNonneg_add_smul _ _ hvi hvj
    · split_ifs <;> assumption
    · split_ifs <;> assumption
  ·
    exfalso
    obtain ⟨k', hk'⟩ : ∃ k', ω.length = k' + 1 := ⟨ω.length - 1, by omega⟩
    rw [hk', CoxeterSystem.alternatingWord_succ] at hω
    have hus : u * cs.simple i = cs.wordProd (CoxeterSystem.alternatingWord i j k') := by
      rw [hωu, hω, cs.wordProd_concat, cs.simple_mul_simple_cancel_right]
    have h3 := cs.length_wordProd_le (CoxeterSystem.alternatingWord i j k')
    rw [CoxeterSystem.length_alternatingWord, ← hus] at h3
    omega

theorem titsFacts' (cs : CoxeterSystem M W) (hD : DihFacts cs) : TitsFacts cs := by
  have h1 : ∀ (w : W) (i : B), cs.length w < cs.length (w * cs.simple i) →
      IsNonneg (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) :=
    fun w i h => key_lemma cs hD _ w rfl i h
  have h2 : ∀ (w : W) (i : B), cs.length (w * cs.simple i) < cs.length w →
      IsNonpos (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) := by
    intro w i h
    have h' : cs.length (w * cs.simple i) < cs.length (w * cs.simple i * cs.simple i) := by
      rw [cs.simple_mul_simple_cancel_right]; exact h
    have hn := h1 _ _ h'
    rw [Bridge.geometricRepresentation_mul_simple_simpleRoot] at hn
    intro l
    have hl := hn l
    rw [Finsupp.neg_apply] at hl
    linarith
  refine ⟨h1, h2, ?_⟩
  rintro β ⟨w, i, rfl⟩
  refine ⟨?_, ?_⟩
  · rcases cs.length_mul_simple w i with h | h
    · exact Or.inl (h1 w i (by omega))
    · exact Or.inr (h2 w i (by omega))
  · rintro ⟨hn, hp⟩
    apply Bridge.root_ne_zero cs ⟨w, i, rfl⟩
    ext l
    rw [Finsupp.zero_apply]
    exact le_antisymm (hp l) (hn l)

theorem neg_mem_roots_iff' (cs : CoxeterSystem M W) (β : B →₀ ℝ) :
    -β ∈ roots cs ↔ β ∈ roots cs := by
  constructor
  · rintro ⟨w, i, h⟩
    exact ⟨w * cs.simple i, i, by rw [Bridge.geometricRepresentation_mul_simple_simpleRoot, h, neg_neg]⟩
  · rintro ⟨w, i, h⟩
    exact ⟨w * cs.simple i, i, by rw [Bridge.geometricRepresentation_mul_simple_simpleRoot, h]⟩

end F8.Tits

/-! ### Choosing the positive normal -/

theorem F8.titsFacts {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) : F8.TitsFacts cs :=
  F8.Tits.titsFacts' cs
    ⟨fun _ _ hij _ hω hW => F8.Dih.reducedWord_eq_alternatingWord' cs hij hω hW,
     fun _ _ hij => F8.Dih.isReduced_alternatingWord_iff' cs hij⟩

theorem positive_normal {B W : Type} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {r : B →₀ ℝ} (hr : r ∈ F16.roots cs) :
    r ∈ F16.positiveRoots cs ∨ -r ∈ F16.positiveRoots cs := by
  rcases ((F8.titsFacts cs).2.2 r hr).1 with hp | hn
  · exact Or.inl ⟨hr, hp⟩
  · exact Or.inr ⟨(F8.Tits.neg_mem_roots_iff' cs r).2 hr, fun i => by simpa using hn i⟩

namespace F8.Inv

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem mem_positiveRoots_iff (cs : CoxeterSystem M W) (β : B →₀ ℝ) :
    β ∈ positiveRoots cs ↔ β ∈ roots cs ∧ IsNonneg β :=
  Iff.rfl

theorem simpleRoot_apply_of_ne {i l : B} (h : l ≠ i) : simpleRoot i l = 0 :=
  Finsupp.single_eq_of_ne h

theorem isNonneg_simpleRoot (i : B) : IsNonneg (simpleRoot i) := by
  intro l
  by_cases h : l = i
  · subst h
    rw [Bridge.simpleRoot_apply_self]
    exact zero_le_one
  · rw [simpleRoot_apply_of_ne h]

theorem simpleRoot_mem_positiveRoots (cs : CoxeterSystem M W) (i : B) :
    simpleRoot i ∈ positiveRoots cs :=
  ⟨Bridge.simpleRoot_mem_roots cs i, isNonneg_simpleRoot i⟩

theorem not_isNonneg_neg_simpleRoot (i : B) : ¬ IsNonneg (-simpleRoot i) := by
  intro h
  have := h i
  rw [Finsupp.neg_apply, Bridge.simpleRoot_apply_self] at this
  linarith

theorem neg_cos_diag (i : B) : -Real.cos (Real.pi / M i i) = 1 := by
  have h := Bridge.geometricForm_simpleRoot_simpleRoot (M := M) i i
  rw [Bridge.geometricForm_simpleRoot_self] at h
  exact h.symm

theorem eq_simpleRoot_of_support (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs)
    (hnn : IsNonneg β) (i : B) (hsupp : ∀ l, l ≠ i → β l = 0) : β = simpleRoot i := by
  have hβeq : β = Finsupp.single i (β i) := by
    ext l
    by_cases h : l = i
    · subst h
      rw [Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne h, hsupp l h]
  have hform : F16.CoxeterMatrix.geometricForm M β β = 1 := by
    obtain ⟨w, j, hw⟩ := hβ
    rw [← hw]
    exact Bridge.geometricForm_root_self cs w j
  rw [hβeq, Bridge.geometricForm_single_single, neg_cos_diag, mul_one] at hform
  have h0 : 0 ≤ β i := hnn i
  have h1 : β i = 1 := by nlinarith
  rw [hβeq, h1]
  rfl

theorem simple_apply_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i)
        (CoxeterSystem.geometricRepresentation cs (cs.simple i) v) = v := by
  rw [← Bridge.geometricRepresentation_mul_apply, cs.simple_mul_simple_self,
    Bridge.geometricRepresentation_one_apply]

theorem simple_apply_apply_of_ne (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) {l : B}
    (h : l ≠ i) : CoxeterSystem.geometricRepresentation cs (cs.simple i) v l = v l := by
  rw [Bridge.geometricRepresentation_simple_apply, Finsupp.sub_apply, Finsupp.smul_apply,
    simpleRoot_apply_of_ne h, smul_eq_mul, mul_zero, sub_zero]

theorem simple_apply_mem_positiveRoots (cs : CoxeterSystem M W) (hT : TitsFacts cs) (i : B)
    {β : B →₀ ℝ} (hβ : β ∈ positiveRoots cs) (hne : β ≠ simpleRoot i) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) β ∈ positiveRoots cs ∧
      CoxeterSystem.geometricRepresentation cs (cs.simple i) β ≠ simpleRoot i := by
  obtain ⟨hroot, hnn⟩ := hβ

  have hex : ∃ l, l ≠ i ∧ β l ≠ 0 := by
    by_contra hcon
    refine hne (eq_simpleRoot_of_support cs hroot hnn i fun l hl => ?_)
    by_contra hl0
    exact hcon ⟨l, hl, hl0⟩
  obtain ⟨l, hli, hl0⟩ := hex
  have hlpos : 0 < β l := lt_of_le_of_ne (hnn l) (Ne.symm hl0)
  have hroot' := Bridge.geometricRepresentation_mem_roots cs (cs.simple i) hroot
  have hcoord : 0 < CoxeterSystem.geometricRepresentation cs (cs.simple i) β l := by
    rw [simple_apply_apply_of_ne cs i β hli]
    exact hlpos
  have hnn' : IsNonneg (CoxeterSystem.geometricRepresentation cs (cs.simple i) β) := by
    rcases (hT.2.2 _ hroot').1 with h | h
    · exact h
    · exact absurd (h l) (not_le.mpr hcoord)
  refine ⟨⟨hroot', hnn'⟩, ?_⟩
  intro heq
  have hβ' : β = -simpleRoot i := by
    have := congrArg (CoxeterSystem.geometricRepresentation cs (cs.simple i)) heq
    rw [simple_apply_simple_apply, Bridge.geometricRepresentation_simple_simpleRoot] at this
    exact this
  rw [hβ'] at hnn
  exact not_isNonneg_neg_simpleRoot i hnn

end F8.Inv

namespace F19

section GeomRep

open Real

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

noncomputable def geometricReflection (i : B) : Module.End ℝ (B →₀ ℝ) :=
  LinearMap.id -
    (LinearMap.toSpanSingleton ℝ (B →₀ ℝ) (Finsupp.single i 1)).comp
      ((2 : ℝ) • F16.CoxeterMatrix.geometricForm M (Finsupp.single i 1))

theorem isLiftable_geometricReflection : M.IsLiftable (geometricReflection M) := by
  exact F8.CoxeterMatrix.isLiftable_geometricReflection M

end CoxeterMatrix

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

noncomputable def geometricRepresentation : Representation ℝ W (B →₀ ℝ) :=
  cs.lift ⟨CoxeterMatrix.geometricReflection M, CoxeterMatrix.isLiftable_geometricReflection M⟩

end CoxeterSystem

end GeomRep

section Roots

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

def parabolic (cs : CoxeterSystem M W) (J : Set B) : Subgroup W :=
  Subgroup.closure (cs.simple '' J)

noncomputable def simpleRoot (i : B) : B →₀ ℝ :=
  Finsupp.single i 1

def roots (cs : CoxeterSystem M W) : Set (B →₀ ℝ) :=
  {β | ∃ (w : W) (i : B), CoxeterSystem.geometricRepresentation cs w (simpleRoot i) = β}

def IsNonneg (v : B →₀ ℝ) : Prop :=
  ∀ i, 0 ≤ v i

def positiveRoots (cs : CoxeterSystem M W) : Set (B →₀ ℝ) :=
  {β | β ∈ roots cs ∧ IsNonneg β}

end Roots

section Graphs

def coxeterGraph {B : Type*} (M : CoxeterMatrix B) : SimpleGraph B :=
  SimpleGraph.fromRel fun i j => M i j ≠ 2

end Graphs

section NewDefs

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

noncomputable def tElt [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool) (e : Bool) : W :=
  cs.wordProd (Finset.univ.filter (fun i => c i = e)).toList

noncomputable def aprRoots (cs : CoxeterSystem M W) : Set (B →₀ ℝ) :=
  positiveRoots cs ∪ Set.range (fun i => -simpleRoot i)

open Classical in

noncomputable def tau [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool) (e : Bool) (α : B →₀ ℝ) :
    B →₀ ℝ :=
  if ∃ i, c i ≠ e ∧ α = -simpleRoot i then α
  else CoxeterSystem.geometricRepresentation cs (tElt cs c e) α

noncomputable def epsForm [Fintype B] (c : B → Bool) (u v : B →₀ ℝ) : ℝ :=
  ∑ i, (if c i then (1 : ℝ) else -1) * u i * v i

noncomputable def fzD [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool) (α β : B →₀ ℝ) : ℝ :=
  max (max (epsForm c α (tau cs c true β)) (epsForm c (tau cs c true α) β)) 0

end NewDefs
end F19

namespace F19.Defs

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

def SuppCFacts (cs : CoxeterSystem M W) : Prop :=
  ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
    ∃ k, β = simpleRoot k ∨ β = -simpleRoot k

def TProdFacts [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool) : Prop :=
  (∀ (e : Bool) (v : B →₀ ℝ) (j : B),
      CoxeterSystem.geometricRepresentation cs (tElt cs c e) v j =
        if c j = e then v j - 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) v else v j) ∧
    ∀ e : Bool, tElt cs c e * tElt cs c e = 1

def FZAFacts [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool) : Prop :=
  ∀ e : Bool, Set.BijOn (tau cs c e) (aprRoots cs) (aprRoots cs) ∧
    (∀ α ∈ aprRoots cs, tau cs c e (tau cs c e α) = α) ∧
    ∀ α ∈ positiveRoots cs ∪ {x | ∃ i, c i = e ∧ x = -simpleRoot i},
      tau cs c e α = CoxeterSystem.geometricRepresentation cs (tElt cs c e) α

def FZBFacts [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool) : Prop :=
  ∀ (e : Bool) (u v : B →₀ ℝ),
    epsForm c u (CoxeterSystem.geometricRepresentation cs (tElt cs c e) v) =
      -epsForm c (CoxeterSystem.geometricRepresentation cs (tElt cs c (!e)) u) v

end F19.Defs

namespace F19.Glue

open Real

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

theorem mem_positiveRoots_iff (cs : CoxeterSystem M W) (β : B →₀ ℝ) :
    β ∈ positiveRoots cs ↔ β ∈ roots cs ∧ ∀ i, 0 ≤ β i := Iff.rfl

theorem geometricForm_comm (u v : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M u v = F16.CoxeterMatrix.geometricForm M v u :=
  F8.Bridge.geometricForm_comm (M := M) u v

theorem geometricForm_simpleRoot_simpleRoot (i j : B) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -cos (π / M i j) :=
  F8.Bridge.geometricForm_simpleRoot_simpleRoot (M := M) i j

theorem geometricForm_simpleRoot_self (i : B) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 :=
  F8.Bridge.geometricForm_simpleRoot_self (M := M) i

theorem geometricRepresentation_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v =
      v - (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F8.Bridge.geometricRepresentation_simple_apply cs i v

theorem geometricRepresentation_mul_apply (cs : CoxeterSystem M W) (w w' : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * w') v =
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w' v) :=
  F8.Bridge.geometricRepresentation_mul_apply cs w w' v

theorem geometricRepresentation_one_apply (cs : CoxeterSystem M W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs 1 v = v :=
  F8.Bridge.geometricRepresentation_one_apply cs v

theorem simpleRoot_apply_self (i : B) : simpleRoot i i = 1 := F8.Bridge.simpleRoot_apply_self i

theorem simpleRoot_apply_of_ne {i l : B} (h : l ≠ i) : simpleRoot i l = 0 := F8.Inv.simpleRoot_apply_of_ne h

theorem root_ne_zero (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) : β ≠ 0 :=
  F8.Bridge.root_ne_zero cs hβ

theorem geometricRepresentation_mem_roots (cs : CoxeterSystem M W) (w : W) {β : B →₀ ℝ}
    (hβ : β ∈ roots cs) : CoxeterSystem.geometricRepresentation cs w β ∈ roots cs :=
  F8.Bridge.geometricRepresentation_mem_roots cs w hβ

theorem root_nonneg_or_nonpos (cs : CoxeterSystem M W) :
    ∀ β ∈ roots cs, (IsNonneg β ∨ ∀ i, β i ≤ 0) ∧ ¬ (IsNonneg β ∧ ∀ i, β i ≤ 0) :=
  (F8.titsFacts cs).2.2

theorem neg_mem_roots_iff (cs : CoxeterSystem M W) (β : B →₀ ℝ) :
    -β ∈ roots cs ↔ β ∈ roots cs :=
  F8.Tits.neg_mem_roots_iff' cs β

theorem eq_simpleRoot_of_support (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs)
    (hnn : IsNonneg β) (i : B) (hsupp : ∀ l, l ≠ i → β l = 0) : β = simpleRoot i :=
  F8.Inv.eq_simpleRoot_of_support cs hβ hnn i hsupp

theorem simple_apply_apply_of_ne (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) {l : B}
    (h : l ≠ i) : CoxeterSystem.geometricRepresentation cs (cs.simple i) v l = v l :=
  F8.Inv.simple_apply_apply_of_ne cs i v h

theorem simple_apply_mem_positiveRoots (cs : CoxeterSystem M W) (i : B) {β : B →₀ ℝ}
    (hβ : β ∈ positiveRoots cs) (hne : β ≠ simpleRoot i) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) β ∈ positiveRoots cs ∧
      CoxeterSystem.geometricRepresentation cs (cs.simple i) β ≠ simpleRoot i :=
  F8.Inv.simple_apply_mem_positiveRoots cs (F8.titsFacts cs) i hβ hne

theorem isNonneg_simpleRoot (i : B) : IsNonneg (simpleRoot i) := F8.Inv.isNonneg_simpleRoot i

theorem simpleRoot_mem_positiveRoots (cs : CoxeterSystem M W) (i : B) :
    simpleRoot i ∈ positiveRoots cs :=
  F8.Inv.simpleRoot_mem_positiveRoots cs i

theorem not_isNonneg_neg_simpleRoot (i : B) : ¬ IsNonneg (-simpleRoot i) :=
  F8.Inv.not_isNonneg_neg_simpleRoot i

theorem form_eq_sum (v x : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M v x =
      ∑ k ∈ v.support, v k * F16.CoxeterMatrix.geometricForm M (simpleRoot k) x :=
  by
    conv_lhs => rw [← Finsupp.sum_single v]
    rw [Finsupp.sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finsupp.smul_single_one, map_smul, LinearMap.smul_apply, smul_eq_mul, simpleRoot]

theorem coxeterGraph_adj_iff {k l : B} : (coxeterGraph M).Adj k l ↔ k ≠ l ∧ M k l ≠ 2 :=
  by
    rw [coxeterGraph, SimpleGraph.fromRel_adj, M.symmetric l k, or_self]

theorem simple_apply_apply_self (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v i =
      v i - 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) v := by
  rw [geometricRepresentation_simple_apply, Finsupp.sub_apply, Finsupp.smul_apply, simpleRoot_apply_self,
    smul_eq_mul, mul_one]

theorem mem_positiveRoots_of_pos (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) {i : B}
    (hi : 0 < β i) : β ∈ positiveRoots cs := by
  refine ⟨hβ, ?_⟩
  rcases (root_nonneg_or_nonpos cs β hβ).1 with h | h
  · exact h
  · exact absurd (h i) (not_le.mpr hi)

theorem neg_mem_positiveRoots_of_neg (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) {i : B}
    (hi : β i < 0) : -β ∈ positiveRoots cs := by
  refine mem_positiveRoots_of_pos cs ((neg_mem_roots_iff cs β).mpr hβ) (i := i) ?_
  rw [Finsupp.neg_apply]
  linarith

theorem geometricForm_simpleRoot_of_eq_two {i j : B} (h : M i j = 2) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 := by
  rw [geometricForm_simpleRoot_simpleRoot, h]
  simp [Real.cos_pi_div_two]

theorem eq_two_of_not_adj {i j : B} (hij : i ≠ j) (h : ¬ (coxeterGraph M).Adj i j) : M i j = 2 := by
  by_contra h2
  exact h (coxeterGraph_adj_iff.mpr ⟨hij, h2⟩)

theorem geometricForm_simpleRoot_of_not_adj {i j : B} (hij : i ≠ j) (h : ¬ (coxeterGraph M).Adj i j) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 :=
  geometricForm_simpleRoot_of_eq_two (eq_two_of_not_adj hij h)

theorem colour_ne_of_adj {c : B → Bool} (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) {i j : B}
    (h : (coxeterGraph M).Adj i j) : c i ≠ c j := fun he =>
  (coxeterGraph_adj_iff.mp h).2 (hc i j (coxeterGraph_adj_iff.mp h).1 he)

theorem geometricForm_simpleRoot_of_colour_eq {c : B → Bool} (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2)
    {i j : B} (hij : i ≠ j) (h : c i = c j) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 :=
  geometricForm_simpleRoot_of_eq_two (hc i j hij h)

end F19.Glue

namespace F19.Supp

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

theorem neg_mem_positiveRoots_of_nonpos (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs)
    (hnp : ∀ i, β i ≤ 0) : -β ∈ positiveRoots cs := by
  refine ⟨(Glue.neg_mem_roots_iff cs β).mpr hβ, ?_⟩
  intro i
  rw [Finsupp.neg_apply]
  linarith [hnp i]

theorem form_simpleRoot_eq_apply_of_indep {β : B →₀ ℝ} {j : B} (hj : β j ≠ 0)
    (hind : ∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot j) β = β j := by
  rw [Glue.geometricForm_comm, Glue.form_eq_sum, Finset.sum_eq_single j]
  · rw [Glue.geometricForm_simpleRoot_self, mul_one]
  · intro k hk hkj
    rw [Glue.geometricForm_simpleRoot_of_not_adj hkj
      (hind k j (Finsupp.mem_support_iff.mp hk) hj), mul_zero]
  · intro hj'
    exact absurd (Finsupp.mem_support_iff.mpr hj) hj'

theorem supp_c_pos (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ positiveRoots cs)
    (hind : ∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) :
    ∃ k, β = simpleRoot k := by
  obtain ⟨hroot, hnn⟩ := (Glue.mem_positiveRoots_iff cs β).mp hβ
  have hne0 : β ≠ 0 := Glue.root_ne_zero cs hroot
  obtain ⟨j, hj⟩ : ∃ j, β j ≠ 0 := by
    by_contra h
    push Not at h
    exact hne0 (by ext a; simp [h a])
  have hjpos : 0 < β j := lt_of_le_of_ne (hnn j) (Ne.symm hj)
  have hγroot : CoxeterSystem.geometricRepresentation cs (cs.simple j) β ∈ roots cs :=
    Glue.geometricRepresentation_mem_roots cs _ hroot
  have hγj : CoxeterSystem.geometricRepresentation cs (cs.simple j) β j = -β j := by
    rw [Glue.simple_apply_apply_self, form_simpleRoot_eq_apply_of_indep hj hind]
    ring
  have hγneg : CoxeterSystem.geometricRepresentation cs (cs.simple j) β j < 0 := by
    rw [hγj]
    linarith
  have hneg : -CoxeterSystem.geometricRepresentation cs (cs.simple j) β ∈ positiveRoots cs :=
    Glue.neg_mem_positiveRoots_of_neg cs hγroot hγneg
  refine ⟨j, Glue.eq_simpleRoot_of_support cs hroot hnn j ?_⟩
  intro l hl
  have h1 : 0 ≤ (-CoxeterSystem.geometricRepresentation cs (cs.simple j) β) l :=
    ((Glue.mem_positiveRoots_iff cs _).mp hneg).2 l
  rw [Finsupp.neg_apply, Glue.simple_apply_apply_of_ne cs j β hl] at h1
  linarith [hnn l]

theorem supp_c (cs : CoxeterSystem M W) :
    ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k := by
  intro β hβ hind
  rcases (Glue.root_nonneg_or_nonpos cs β hβ).1 with hnn | hnp
  · obtain ⟨k, hk⟩ := supp_c_pos cs ((Glue.mem_positiveRoots_iff cs β).mpr ⟨hβ, hnn⟩) hind
    exact ⟨k, Or.inl hk⟩
  · have hind' : ∀ i j, (-β) i ≠ 0 → (-β) j ≠ 0 → ¬ (coxeterGraph M).Adj i j := by
      intro i j hi hj
      rw [Finsupp.neg_apply, neg_ne_zero] at hi hj
      exact hind i j hi hj
    obtain ⟨k, hk⟩ := supp_c_pos cs (neg_mem_positiveRoots_of_nonpos cs hβ hnp) hind'
    refine ⟨k, Or.inr ?_⟩
    rw [← hk, neg_neg]

end F19.Supp

namespace F19

namespace TProd

section Commuting

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem commute_simple (cs : CoxeterSystem M W) {c : B → Bool}
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) {i j : B} (h : c i = c j) :
    Commute (cs.simple i) (cs.simple j) := by
  by_cases hij : i = j
  · subst hij
    exact Commute.refl _
  · have h2 : (cs.simple i * cs.simple j) ^ 2 = 1 := by
      have := cs.simple_mul_simple_pow i j
      rwa [hc i j hij h] at this
    rw [pow_two, mul_eq_one_iff_eq_inv, mul_inv_rev, cs.inv_simple, cs.inv_simple] at h2
    exact h2

theorem wordProd_mul_self_of_colour (cs : CoxeterSystem M W) {c : B → Bool}
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (e : Bool) :
    ∀ l : List B, (∀ i ∈ l, c i = e) → cs.wordProd l * cs.wordProd l = 1 := by
  intro l
  induction l with
  | nil =>
    intro _
    rw [CoxeterSystem.wordProd_nil, one_mul]
  | cons a l ih =>
    intro hl
    have ha : c a = e := hl a List.mem_cons_self
    have hl' : ∀ i ∈ l, c i = e := fun i hi => hl i (List.mem_cons_of_mem a hi)
    have hcomm : Commute (cs.simple a) (cs.wordProd l) := by
      unfold CoxeterSystem.wordProd
      apply Commute.list_prod_right
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact commute_simple cs hc (ha.trans (hl' i hi).symm)
    rw [CoxeterSystem.wordProd_cons]
    calc cs.simple a * cs.wordProd l * (cs.simple a * cs.wordProd l)
        = cs.simple a * (cs.wordProd l * cs.simple a) * cs.wordProd l := by
          simp only [mul_assoc]
      _ = cs.simple a * (cs.simple a * cs.wordProd l) * cs.wordProd l := by
          rw [← hcomm.eq]
      _ = cs.simple a * cs.simple a * (cs.wordProd l * cs.wordProd l) := by
          simp only [mul_assoc]
      _ = 1 := by
          rw [cs.simple_mul_simple_self, ih hl', one_mul]

end Commuting

section Formula

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem simpleRoot_apply [DecidableEq B] (i j : B) :
    simpleRoot i j = if i = j then 1 else 0 := by
  unfold simpleRoot
  rw [Finsupp.single_apply]

theorem form_simpleRoot_single (i j : B) (s : ℝ) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot i) (Finsupp.single j s) =
      s * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) := by
  rw [← Finsupp.smul_single_one, map_smul, smul_eq_mul]
  rfl

theorem wordProd_apply_of_colour [DecidableEq B] (cs : CoxeterSystem M W) {c : B → Bool}
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (e : Bool) :
    ∀ l : List B, l.Nodup → (∀ i ∈ l, c i = e) → ∀ v : B →₀ ℝ,
      CoxeterSystem.geometricRepresentation cs (cs.wordProd l) v =
        v - ∑ i ∈ l.toFinset, (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i := by
  intro l
  induction l with
  | nil =>
    intro _ _ v
    rw [CoxeterSystem.wordProd_nil, Glue.geometricRepresentation_one_apply, List.toFinset_nil,
      Finset.sum_empty, sub_zero]
  | cons a l ih =>
    intro hnd hl v
    have ha : c a = e := hl a List.mem_cons_self
    have hl' : ∀ i ∈ l, c i = e := fun i hi => hl i (List.mem_cons_of_mem a hi)
    have hal : a ∉ l := (List.nodup_cons.mp hnd).1
    have hnd' : l.Nodup := (List.nodup_cons.mp hnd).2
    have hal' : a ∉ l.toFinset := fun h => hal (List.mem_toFinset.mp h)
    have hB : F16.CoxeterMatrix.geometricForm M (simpleRoot a)
        (v - ∑ i ∈ l.toFinset, (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i) =
        F16.CoxeterMatrix.geometricForm M (simpleRoot a) v := by
      rw [map_sub, map_sum]
      have h0 : ∑ i ∈ l.toFinset, F16.CoxeterMatrix.geometricForm M (simpleRoot a)
          ((2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hil : i ∈ l := List.mem_toFinset.mp hi
        have hai : a ≠ i := by
          rintro rfl
          exact hal hil
        rw [map_smul, Glue.geometricForm_simpleRoot_of_colour_eq hc hai (ha.trans (hl' i hil).symm),
          smul_zero]
      rw [h0, sub_zero]
    rw [CoxeterSystem.wordProd_cons, Glue.geometricRepresentation_mul_apply, ih hnd' hl' v,
      Glue.geometricRepresentation_simple_apply, hB, List.toFinset_cons, Finset.sum_insert hal']
    abel

theorem tElt_apply_vec [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (e : Bool) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (tElt cs c e) v =
      v - ∑ i ∈ Finset.univ.filter (fun i => c i = e),
        (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i := by
  have hL := wordProd_apply_of_colour cs hc e (Finset.univ.filter (fun i => c i = e)).toList
    (Finset.nodup_toList _) (fun i hi => by simpa using hi) v
  rw [Finset.toList_toFinset] at hL
  exact hL

end Formula

section Coord

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem tElt_apply_coord [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (e : Bool) (v : B →₀ ℝ) (j : B) :
    CoxeterSystem.geometricRepresentation cs (tElt cs c e) v j =
      if c j = e then v j - 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) v else v j := by
  classical
  rw [tElt_apply_vec cs c hc e v, Finsupp.sub_apply, Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul, simpleRoot_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> ring

theorem tElt_apply_of_ne [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) {e : Bool} (v : B →₀ ℝ) {j : B} (hj : c j ≠ e) :
    CoxeterSystem.geometricRepresentation cs (tElt cs c e) v j = v j := by
  rw [tElt_apply_coord cs c hc e v j, ite_eq_right hj]

theorem tElt_apply_simpleRoot [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) {e : Bool} {i : B} (hi : c i = e) :
    CoxeterSystem.geometricRepresentation cs (tElt cs c e) (simpleRoot i) = -simpleRoot i := by
  ext j
  rw [tElt_apply_coord cs c hc e, Finsupp.neg_apply]
  by_cases hji : j = i
  · subst hji
    rw [ite_eq_left hi, Glue.geometricForm_simpleRoot_self, Glue.simpleRoot_apply_self]
    norm_num
  · rw [Glue.simpleRoot_apply_of_ne hji]
    split_ifs with hj
    · rw [Glue.geometricForm_simpleRoot_of_colour_eq hc hji (hj.trans hi.symm)]
      norm_num
    · norm_num

theorem tElt_mul_self' [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (e : Bool) : tElt cs c e * tElt cs c e = 1 := by
  unfold tElt
  exact wordProd_mul_self_of_colour cs hc e _ (fun i hi => by simpa using hi)

theorem tElt_apply_apply [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (e : Bool) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (tElt cs c e)
        (CoxeterSystem.geometricRepresentation cs (tElt cs c e) v) = v := by
  rw [← Glue.geometricRepresentation_mul_apply, tElt_mul_self' cs c hc e,
    Glue.geometricRepresentation_one_apply]

end Coord

section EpsForm

variable {B : Type*} [Fintype B]

theorem epsForm_zero_left (c : B → Bool) (v : B →₀ ℝ) : epsForm c 0 v = 0 := by
  simp [epsForm]

theorem epsForm_zero_right (c : B → Bool) (u : B →₀ ℝ) : epsForm c u 0 = 0 := by
  simp [epsForm]

theorem epsForm_add_left (c : B → Bool) (u u' v : B →₀ ℝ) :
    epsForm c (u + u') v = epsForm c u v + epsForm c u' v := by
  simp only [epsForm, ← Finset.sum_add_distrib, Finsupp.add_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem epsForm_add_right (c : B → Bool) (u v v' : B →₀ ℝ) :
    epsForm c u (v + v') = epsForm c u v + epsForm c u v' := by
  simp only [epsForm, ← Finset.sum_add_distrib, Finsupp.add_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem epsForm_single_left (c : B → Bool) (a : B) (r : ℝ) (v : B →₀ ℝ) :
    epsForm c (Finsupp.single a r) v = (if c a then 1 else -1) * r * v a := by
  unfold epsForm
  rw [Fintype.sum_eq_single a]
  · rw [Finsupp.single_eq_same]
  · intro x hx
    rw [Finsupp.single_eq_of_ne hx, mul_zero, zero_mul]

theorem epsForm_single_right (c : B → Bool) (u : B →₀ ℝ) (b : B) (s : ℝ) :
    epsForm c u (Finsupp.single b s) = (if c b then 1 else -1) * u b * s := by
  unfold epsForm
  rw [Fintype.sum_eq_single b]
  · rw [Finsupp.single_eq_same]
  · intro x hx
    rw [Finsupp.single_eq_of_ne hx, mul_zero]

end EpsForm

section FZB

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem fz_b_single [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (e : Bool) (a b : B) (r s : ℝ) :
    epsForm c (Finsupp.single a r)
        (CoxeterSystem.geometricRepresentation cs (tElt cs c e) (Finsupp.single b s)) =
      -epsForm c (CoxeterSystem.geometricRepresentation cs (tElt cs c (!e)) (Finsupp.single a r))
        (Finsupp.single b s) := by
  rw [epsForm_single_left, epsForm_single_right, tElt_apply_coord cs c hc e,
    tElt_apply_coord cs c hc (!e), form_simpleRoot_single, form_simpleRoot_single,
    Glue.geometricForm_comm (simpleRoot b) (simpleRoot a)]
  by_cases hab : a = b
  · subst hab
    rw [Glue.geometricForm_simpleRoot_self, Finsupp.single_eq_same, Finsupp.single_eq_same]
    cases e <;> cases hca : c a <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, Bool.not_true, Bool.not_false, ↓reduceIte] <;> ring
  · rw [Finsupp.single_eq_of_ne hab, Finsupp.single_eq_of_ne (Ne.symm hab)]
    by_cases hcab : c a = c b
    · rw [Glue.geometricForm_simpleRoot_of_colour_eq hc hab hcab]
      simp
    · cases e <;> cases hca : c a <;> cases hcb : c b <;> simp_all <;> ring

end FZB

section FZA

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem tElt_mem_positiveRoots [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (e : Bool) (hS : Defs.SuppCFacts cs)
    {β : B →₀ ℝ} (hβ : β ∈ positiveRoots cs) (hne : ∀ k, c k = e → β ≠ simpleRoot k) :
    CoxeterSystem.geometricRepresentation cs (tElt cs c e) β ∈ positiveRoots cs := by
  have hroot : CoxeterSystem.geometricRepresentation cs (tElt cs c e) β ∈ roots cs :=
    Glue.geometricRepresentation_mem_roots cs _ hβ.1
  by_cases h : ∃ j, c j ≠ e ∧ 0 < β j
  · obtain ⟨j, hj, hpos⟩ := h
    apply Glue.mem_positiveRoots_of_pos cs hroot (i := j)
    rw [tElt_apply_of_ne cs c hc β hj]
    exact hpos
  · simp only [not_exists, not_and, not_lt] at h
    have hsupp : ∀ j, β j ≠ 0 → c j = e := by
      intro j hj
      by_contra hce
      exact hj (le_antisymm (h j hce) (hβ.2 j))
    obtain ⟨k, hk | hk⟩ := hS β hβ.1 (fun i j hi hj hadj =>
      Glue.colour_ne_of_adj hc hadj ((hsupp i hi).trans (hsupp j hj).symm))
    · exfalso
      have hck : c k = e := hsupp k (by rw [hk, Glue.simpleRoot_apply_self]; norm_num)
      exact hne k hck hk
    · exfalso
      apply Glue.not_isNonneg_neg_simpleRoot k
      rw [← hk]
      exact hβ.2

end FZA

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem tElt_apply [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (e : Bool) (v : B →₀ ℝ) (j : B) :
    CoxeterSystem.geometricRepresentation cs (tElt cs c e) v j =
      if c j = e then v j - 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) v else v j := by
  exact tElt_apply_coord cs c hc e v j

theorem tElt_mul_self [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (e : Bool) : tElt cs c e * tElt cs c e = 1 := by
  exact tElt_mul_self' cs c hc e

theorem fz_b [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (e : Bool) (u v : B →₀ ℝ) :
    epsForm c u (CoxeterSystem.geometricRepresentation cs (tElt cs c e) v) =
      -epsForm c (CoxeterSystem.geometricRepresentation cs (tElt cs c (!e)) u) v := by
  induction u using Finsupp.induction_linear with
  | zero => rw [epsForm_zero_left, map_zero, epsForm_zero_left, neg_zero]
  | add u₁ u₂ h₁ h₂ => rw [epsForm_add_left, map_add, epsForm_add_left, h₁, h₂, neg_add]
  | single a r =>
    induction v using Finsupp.induction_linear with
    | zero => rw [map_zero, epsForm_zero_right, epsForm_zero_right, neg_zero]
    | add v₁ v₂ h₁ h₂ => rw [map_add, epsForm_add_right, epsForm_add_right, h₁, h₂, neg_add]
    | single b s => exact fz_b_single cs c hc e a b r s

theorem fz_a [Finite W] [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (e : Bool) (hS : Defs.SuppCFacts cs) :
    Set.BijOn (tau cs c e) (aprRoots cs) (aprRoots cs) ∧
      (∀ α ∈ aprRoots cs, tau cs c e (tau cs c e α) = α) ∧
      ∀ α ∈ positiveRoots cs ∪ {x | ∃ i, c i = e ∧ x = -simpleRoot i},
        tau cs c e α = CoxeterSystem.geometricRepresentation cs (tElt cs c e) α := by
  classical

  have hcond : ∀ α ∈ positiveRoots cs ∪ {x | ∃ i, c i = e ∧ x = -simpleRoot i},
      ¬ ∃ i, c i ≠ e ∧ α = -simpleRoot i := by
    rintro α (hα | ⟨i, hi, rfl⟩) ⟨i', hi', hα'⟩
    · apply Glue.not_isNonneg_neg_simpleRoot i'
      rw [← hα']
      exact hα.2
    · have hii : i = i' :=
        Finsupp.single_left_injective (one_ne_zero : (1 : ℝ) ≠ 0) (neg_injective hα')
      exact hi' (by rw [← hii]; exact hi)
  have h3 : ∀ α ∈ positiveRoots cs ∪ {x | ∃ i, c i = e ∧ x = -simpleRoot i},
      tau cs c e α = CoxeterSystem.geometricRepresentation cs (tElt cs c e) α := by
    intro α hα
    rw [tau, ite_eq_right (hcond α hα)]

  have hinv : ∀ α ∈ aprRoots cs, tau cs c e (tau cs c e α) = α := by
    intro α hα
    by_cases hA : ∃ i, c i ≠ e ∧ α = -simpleRoot i
    · have h1 : tau cs c e α = α := by rw [tau, ite_eq_left hA]
      rw [h1, h1]
    · simp only [aprRoots, Set.mem_union, Set.mem_range] at hα
      have hα' : α ∈ positiveRoots cs ∪ {x | ∃ i, c i = e ∧ x = -simpleRoot i} := by
        rcases hα with hα | ⟨i, rfl⟩
        · exact Or.inl hα
        · refine Or.inr ⟨i, ?_, rfl⟩
          by_contra hi
          exact hA ⟨i, hi, rfl⟩
      rw [h3 α hα']
      have hB : ¬ ∃ i, c i ≠ e ∧
          CoxeterSystem.geometricRepresentation cs (tElt cs c e) α = -simpleRoot i := by
        rintro ⟨i', hi', hTα⟩
        have hαi : α i' = -1 := by
          have h : CoxeterSystem.geometricRepresentation cs (tElt cs c e)
              (CoxeterSystem.geometricRepresentation cs (tElt cs c e) α) =
              CoxeterSystem.geometricRepresentation cs (tElt cs c e) (-simpleRoot i') := by
            rw [hTα]
          rw [tElt_apply_apply cs c hc e] at h
          rw [h, tElt_apply_of_ne cs c hc _ hi', Finsupp.neg_apply, Glue.simpleRoot_apply_self]
        rcases hα' with hα' | ⟨i, hi, rfl⟩
        · linarith [hα'.2 i']
        · have hii : i' ≠ i := by
            rintro rfl
            exact hi' hi
          rw [Finsupp.neg_apply, Glue.simpleRoot_apply_of_ne hii] at hαi
          norm_num at hαi
      rw [tau, ite_eq_right hB, tElt_apply_apply cs c hc e]

  have hmaps : Set.MapsTo (tau cs c e) (aprRoots cs) (aprRoots cs) := by
    intro α hα
    by_cases hA : ∃ i, c i ≠ e ∧ α = -simpleRoot i
    · rw [tau, ite_eq_left hA]
      exact hα
    · simp only [aprRoots, Set.mem_union, Set.mem_range] at hα
      rcases hα with hα | ⟨i, rfl⟩
      · rw [h3 α (Or.inl hα)]
        by_cases hk : ∃ k, c k = e ∧ α = simpleRoot k
        · obtain ⟨k, hk, rfl⟩ := hk
          rw [tElt_apply_simpleRoot cs c hc hk]
          exact Or.inr (Set.mem_range_self k)
        · exact Or.inl (tElt_mem_positiveRoots cs c hc e hS hα (fun k hk' h => hk ⟨k, hk', h⟩))
      · have hi : c i = e := by
          by_contra hi
          exact hA ⟨i, hi, rfl⟩
        rw [h3 _ (Or.inr ⟨i, hi, rfl⟩), map_neg, tElt_apply_simpleRoot cs c hc hi, neg_neg]
        exact Or.inl (Glue.simpleRoot_mem_positiveRoots cs i)
  exact ⟨Set.InvOn.bijOn ⟨hinv, hinv⟩ hmaps hmaps, hinv, h3⟩

end Exports

end TProd

end F19

namespace F19

namespace FZ

section MaxAlg

theorem max_max_zero_of_le {a b : ℝ} (h : a ≤ max b 0) : max (max a b) 0 = max b 0 := by
  apply le_antisymm
  · exact max_le (max_le h (le_max_left _ _)) (le_max_right _ _)
  · exact max_le_max (le_max_right _ _) le_rfl

theorem max_max_zero_of_le' {a b : ℝ} (h : a ≤ max b 0) : max (max b a) 0 = max b 0 := by
  rw [max_comm b a]
  exact max_max_zero_of_le h

end MaxAlg

section Eps

variable {B : Type*} [Fintype B]

theorem epsForm_comm (c : B → Bool) (u v : B →₀ ℝ) : epsForm c u v = epsForm c v u := by
  unfold epsForm
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem epsForm_neg_left (c : B → Bool) (u v : B →₀ ℝ) : epsForm c (-u) v = -epsForm c u v := by
  unfold epsForm
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.neg_apply]
  ring

theorem epsForm_simpleRoot_left (c : B → Bool) (i : B) (v : B →₀ ℝ) :
    epsForm c (simpleRoot i) v = (if c i then (1 : ℝ) else -1) * v i := by
  unfold epsForm
  rw [Fintype.sum_eq_single i]
  · rw [Glue.simpleRoot_apply_self, mul_one]
  · intro j hj
    rw [Glue.simpleRoot_apply_of_ne hj, mul_zero, zero_mul]

theorem epsForm_neg_simpleRoot_left (c : B → Bool) (i : B) (v : B →₀ ℝ) :
    epsForm c (-simpleRoot i) v = -((if c i then (1 : ℝ) else -1) * v i) := by
  rw [epsForm_neg_left, epsForm_simpleRoot_left]

end Eps

section Apr

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

theorem mem_aprRoots_iff {β : B →₀ ℝ} :
    β ∈ aprRoots cs ↔ β ∈ positiveRoots cs ∨ ∃ k, β = -simpleRoot k := by
  unfold aprRoots
  rw [Set.mem_union, Set.mem_range]
  constructor
  · rintro (h | ⟨k, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨k, rfl⟩
  · rintro (h | ⟨k, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨k, rfl⟩

end Apr

section Tau

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B} [Fintype B]
  (cs : CoxeterSystem M W) (c : B → Bool)

theorem tElt_apply_simpleRoot (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2)
    (hT : Defs.TProdFacts cs c) {e : Bool} {k : B} (hk : c k = e) :
    CoxeterSystem.geometricRepresentation cs (tElt cs c e) (simpleRoot k) = -simpleRoot k := by
  ext j
  rw [hT.1 e (simpleRoot k) j, Finsupp.neg_apply]
  by_cases hj : j = k
  · subst hj
    rw [ite_eq_left hk, Glue.simpleRoot_apply_self, Glue.geometricForm_simpleRoot_self]
    norm_num
  · rw [Glue.simpleRoot_apply_of_ne hj, neg_zero]
    by_cases hje : c j = e
    · rw [ite_eq_left hje, Glue.geometricForm_simpleRoot_of_colour_eq hc hj (hje.trans hk.symm)]
      ring
    · rw [ite_eq_right hje]

theorem tau_neg_simpleRoot_of_eq (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2)
    (hT : Defs.TProdFacts cs c) (hA : Defs.FZAFacts cs c) {e : Bool} {k : B} (hk : c k = e) :
    tau cs c e (-simpleRoot k) = simpleRoot k := by
  rw [(hA e).2.2 (-simpleRoot k) (Or.inr ⟨k, hk, rfl⟩), map_neg, tElt_apply_simpleRoot cs c hc hT hk,
    neg_neg]

theorem tau_neg_simpleRoot_of_ne {e : Bool} {k : B} (hk : c k ≠ e) :
    tau cs c e (-simpleRoot k) = -simpleRoot k := by
  rw [tau, ite_eq_left ⟨k, hk, rfl⟩]

theorem tau_apply_of_ne (hT : Defs.TProdFacts cs c) {e : Bool} (α : B →₀ ℝ) {j : B} (hj : c j ≠ e) :
    tau cs c e α j = α j := by
  rw [tau]
  split_ifs with h
  · rfl
  · rw [hT.1 e α j, ite_eq_right hj]

theorem neg_tau_apply_le (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2)
    (hT : Defs.TProdFacts cs c) (hA : Defs.FZAFacts cs c) {e : Bool} {i : B} (hi : c i = e)
    {β : B →₀ ℝ} (hβ : β ∈ aprRoots cs) : -(tau cs c e β i) ≤ max (β i) 0 := by
  rcases (mem_aprRoots_iff cs).1 hβ with hβ | ⟨k, rfl⟩
  · rw [(hA e).2.2 β (Or.inl hβ), hT.1 e β i, ite_eq_left hi]
    by_cases hβi : β = simpleRoot i
    · subst hβi
      rw [Glue.simpleRoot_apply_self, Glue.geometricForm_simpleRoot_self]
      have h0 : (1 : ℝ) ≤ max 1 0 := le_max_left _ _
      linarith
    · have h := (Glue.simple_apply_mem_positiveRoots cs i hβ hβi).1.2 i
      rw [Glue.simple_apply_apply_self] at h
      have h0 : (0 : ℝ) ≤ max (β i) 0 := le_max_right _ _
      linarith
  · have h0 : (0 : ℝ) ≤ max ((-simpleRoot k) i) 0 := le_max_right _ _
    by_cases hk : c k = e
    · rw [tau_neg_simpleRoot_of_eq cs c hc hT hA hk]
      have h1 : 0 ≤ simpleRoot k i := Glue.isNonneg_simpleRoot k i
      linarith
    · rw [tau_neg_simpleRoot_of_ne cs c hk]
      have hik : i ≠ k := fun h => hk (h ▸ hi)
      rw [Finsupp.neg_apply, Glue.simpleRoot_apply_of_ne hik]
      norm_num

end Tau

section D

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B} [Fintype B]
  (cs : CoxeterSystem M W) (c : B → Bool)

theorem fzD_comm (α β : B →₀ ℝ) : fzD cs c α β = fzD cs c β α := by
  unfold fzD
  rw [epsForm_comm c α (tau cs c true β), epsForm_comm c (tau cs c true α) β,
    max_comm (epsForm c (tau cs c true β) α)]

theorem fzDm_comm (α β : B →₀ ℝ) :
    max (max (-epsForm c (tau cs c false α) β) (-epsForm c α (tau cs c false β))) 0 =
      max (max (-epsForm c (tau cs c false β) α) (-epsForm c β (tau cs c false α))) 0 := by
  rw [epsForm_comm c (tau cs c false α) β, epsForm_comm c α (tau cs c false β),
    max_comm (-epsForm c β (tau cs c false α))]

theorem fzD_neg_simpleRoot (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2)
    (hT : Defs.TProdFacts cs c) (hA : Defs.FZAFacts cs c) (i : B) {β : B →₀ ℝ}
    (hβ : β ∈ aprRoots cs) : fzD cs c (-simpleRoot i) β = max (β i) 0 := by
  unfold fzD
  by_cases hci : c i = true
  · rw [tau_neg_simpleRoot_of_eq cs c hc hT hA hci, epsForm_neg_simpleRoot_left, epsForm_simpleRoot_left,
      ite_eq_left hci, one_mul, one_mul]
    exact max_max_zero_of_le (neg_tau_apply_le cs c hc hT hA hci hβ)
  · rw [tau_neg_simpleRoot_of_ne cs c hci, epsForm_neg_simpleRoot_left, epsForm_neg_simpleRoot_left,
      tau_apply_of_ne cs c hT β hci, ite_eq_right hci, max_self]
    rw [show -((-1 : ℝ) * β i) = β i by ring]

theorem fzDm_neg_simpleRoot (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2)
    (hT : Defs.TProdFacts cs c) (hA : Defs.FZAFacts cs c) (i : B) {β : B →₀ ℝ}
    (hβ : β ∈ aprRoots cs) :
    max (max (-epsForm c (tau cs c false (-simpleRoot i)) β)
        (-epsForm c (-simpleRoot i) (tau cs c false β))) 0 = max (β i) 0 := by
  by_cases hci : c i = true
  · have hne : c i ≠ false := by simp [hci]
    rw [tau_neg_simpleRoot_of_ne cs c hne, epsForm_neg_simpleRoot_left, epsForm_neg_simpleRoot_left,
      tau_apply_of_ne cs c hT β hne, ite_eq_left hci, one_mul, neg_neg, max_self]
  · have hf : c i = false := by simpa using hci
    rw [tau_neg_simpleRoot_of_eq cs c hc hT hA hf, epsForm_simpleRoot_left, epsForm_neg_simpleRoot_left,
      ite_eq_right hci, neg_neg]
    rw [show -((-1 : ℝ) * β i) = β i by ring,
      show (-1 : ℝ) * tau cs c false β i = -(tau cs c false β i) by ring]
    exact max_max_zero_of_le' (neg_tau_apply_le cs c hc hT hA hf hβ)

theorem fzD_pos_pos (hA : Defs.FZAFacts cs c) (hB : Defs.FZBFacts cs c) {α β : B →₀ ℝ}
    (hα : α ∈ positiveRoots cs) (hβ : β ∈ positiveRoots cs) :
    fzD cs c α β =
      max (max (-epsForm c (tau cs c false α) β) (-epsForm c α (tau cs c false β))) 0 := by
  unfold fzD
  rw [(hA true).2.2 α (Or.inl hα), (hA true).2.2 β (Or.inl hβ), (hA false).2.2 α (Or.inl hα),
    (hA false).2.2 β (Or.inl hβ)]
  have h1 := hB true α β
  have h2 := hB true β α
  rw [Bool.not_true] at h1 h2
  rw [h1, epsForm_comm c (CoxeterSystem.geometricRepresentation cs (tElt cs c true) α) β, h2,
    epsForm_comm c (CoxeterSystem.geometricRepresentation cs (tElt cs c false) β) α]

theorem fzD_eq (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2)
    (hT : Defs.TProdFacts cs c) (hA : Defs.FZAFacts cs c) (hB : Defs.FZBFacts cs c) {α β : B →₀ ℝ}
    (hα : α ∈ aprRoots cs) (hβ : β ∈ aprRoots cs) :
    fzD cs c α β =
      max (max (-epsForm c (tau cs c false α) β) (-epsForm c α (tau cs c false β))) 0 := by
  rcases (mem_aprRoots_iff cs).1 hα with hα' | ⟨i, rfl⟩
  · rcases (mem_aprRoots_iff cs).1 hβ with hβ' | ⟨j, rfl⟩
    · exact fzD_pos_pos cs c hA hB hα' hβ'
    · rw [fzD_comm, fzD_neg_simpleRoot cs c hc hT hA j hα, fzDm_comm,
        fzDm_neg_simpleRoot cs c hc hT hA j hα]
  · rw [fzD_neg_simpleRoot cs c hc hT hA i hβ, fzDm_neg_simpleRoot cs c hc hT hA i hβ]

theorem fzD_tau (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2)
    (hT : Defs.TProdFacts cs c) (hA : Defs.FZAFacts cs c) (hB : Defs.FZBFacts cs c) (e : Bool)
    {α β : B →₀ ℝ} (hα : α ∈ aprRoots cs) (hβ : β ∈ aprRoots cs) :
    fzD cs c (tau cs c e α) (tau cs c e β) = fzD cs c α β := by
  cases e
  · have hα' := (hA false).1.mapsTo hα
    have hβ' := (hA false).1.mapsTo hβ
    rw [fzD_eq cs c hc hT hA hB hα' hβ', (hA false).2.1 α hα, (hA false).2.1 β hβ,
      fzD_eq cs c hc hT hA hB hα hβ, max_comm (-epsForm c α (tau cs c false β))]
  · unfold fzD
    rw [(hA true).2.1 α hα, (hA true).2.1 β hβ, max_comm (epsForm c (tau cs c true α) β)]

end D

end FZ
end F19

section Compatibility

open _root_.HXP1WALLYAux.F19

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)

omit [Fintype B] [Finite W] in
theorem colour_matrix : ∀ i j, i ≠ j → χ.colour i = χ.colour j → M i j = 2 := by
  intro i j hij h
  have h2 : (cs.simple i * cs.simple j) ^ 2 = 1 := by
    rw [(χ.comm i j h).mul_pow, cs.simple_sq, cs.simple_sq, one_mul]
  have hd : M i j ∣ 2 := by
    rw [← F8.Bridge.orderOf_simple_mul_simple cs i j]
    exact orderOf_dvd_of_pow_eq_one h2
  exact ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left (M.off_diagonal i j hij)

omit [Finite W] in
theorem colour_tProd : Defs.TProdFacts cs χ.colour :=
  ⟨TProd.tElt_apply cs χ.colour (colour_matrix χ), TProd.tElt_mul_self cs χ.colour (colour_matrix χ)⟩

theorem colour_tauFacts : Defs.FZAFacts cs χ.colour :=
  fun e => TProd.fz_a cs χ.colour (colour_matrix χ) e (Supp.supp_c cs)

omit [Finite W] in
theorem colour_epsFacts : Defs.FZBFacts cs χ.colour := TProd.fz_b cs χ.colour (colour_matrix χ)

omit [Finite W] in
theorem colour_product (e : Bool) : χ.prod e = tElt cs χ.colour e := by
  have key (s : Finset B) (f : B → W) (comm) :
      s.noncommProd f comm = (s.toList.map f).prod := by
    have h : ∀ (m : Multiset W) (c : {x | x ∈ m}.Pairwise Commute), m = ↑(s.toList.map f) →
        m.noncommProd c = (s.toList.map f).prod := by
      intro m c he
      subst he
      exact Multiset.noncommProd_coe _ _
    exact h _ _ (by rw [← Finset.coe_toList s]; rfl)
  exact key _ cs.simple _

omit [Finite W] in
theorem tau_eq (e : Bool) (x : B →₀ ℝ) : F49.tauC χ e x = tau cs χ.colour e x := by
  unfold F49.tauC tau
  rw [colour_product]
  rfl

theorem rotation_eq (x : B →₀ ℝ) :
    F16.Rphi χ x = tau cs χ.colour true (tau cs χ.colour false x) := by
  classical
  unfold F16.Rphi
  by_cases hw : ∃ i, χ.colour i = false ∧ x = F16.simpleRoot i
  · rw [ite_eq_left hw]
    obtain ⟨i, hi, rfl⟩ := hw
    change -simpleRoot i = tau _ _ true (tau _ _ false (simpleRoot i))
    have h := (colour_tauFacts χ false).2.2 _ (Or.inl (Glue.simpleRoot_mem_positiveRoots cs i))
    rw [h, TProd.tElt_apply_simpleRoot cs χ.colour (colour_matrix χ) hi,
      FZ.tau_neg_simpleRoot_of_ne cs χ.colour (by simp [hi])]
  rw [ite_eq_right hw]
  by_cases hb : ∃ i, χ.colour i = true ∧ x = -F16.simpleRoot i
  · rw [ite_eq_left hb]
    obtain ⟨i, hi, rfl⟩ := hb
    change - -simpleRoot i = tau _ _ true (tau _ _ false (-simpleRoot i))
    rw [FZ.tau_neg_simpleRoot_of_ne cs χ.colour (by simp [hi]),
      FZ.tau_neg_simpleRoot_of_eq cs χ.colour (colour_matrix χ) (colour_tProd χ) (colour_tauFacts χ) hi, neg_neg]
  rw [ite_eq_right hb, colour_product, colour_product]
  have h₁ : ¬ ∃ i, χ.colour i ≠ false ∧ x = -simpleRoot i := by
    rintro ⟨i, hi, h⟩
    exact hb ⟨i, by simpa using hi, h⟩
  have h₂ : ¬ ∃ i, χ.colour i ≠ true ∧
      CoxeterSystem.geometricRepresentation cs (tElt cs χ.colour false) x = -simpleRoot i := by
    rintro ⟨i, hi, h⟩
    have hc : χ.colour i = false := by simpa using hi
    have hh := congrArg (CoxeterSystem.geometricRepresentation cs (tElt cs χ.colour false)) h
    rw [TProd.tElt_apply_apply cs χ.colour (colour_matrix χ), map_neg,
      TProd.tElt_apply_simpleRoot cs χ.colour (colour_matrix χ) hc, neg_neg] at hh
    exact hw ⟨i, hc, hh⟩
  change CoxeterSystem.geometricRepresentation cs (_ * _) x = _
  simp only [Glue.geometricRepresentation_mul_apply, tau, ite_eq_right h₁, ite_eq_right h₂]

theorem apr_of_label {a : B →₀ ℝ} (ha : a ∈ F16.aPos cs) : a ∈ aprRoots cs := by
  classical
  obtain h | h := Finset.mem_union.mp ha
  · obtain ⟨hm, hn⟩ := Finset.mem_filter.mp h
    obtain ⟨⟨w,i⟩, _, he⟩ := Finset.mem_image.mp hm
    exact Or.inl ⟨⟨w, i, he⟩, hn⟩
  · obtain ⟨i, _, he⟩ := Finset.mem_image.mp h
    exact Or.inr ⟨i, he⟩

theorem rotation_apr : Set.MapsTo (F16.Rphi χ) (aprRoots cs) (aprRoots cs) := by
  intro a ha
  rw [rotation_eq]
  exact (colour_tauFacts χ true).1.mapsTo ((colour_tauFacts χ false).1.mapsTo ha)

theorem tau_degree (e : Bool) {a b : B →₀ ℝ} (ha : a ∈ aprRoots cs) (hb : b ∈ aprRoots cs) :
    fzD cs χ.colour (tau cs χ.colour e a) (tau cs χ.colour e b) = fzD cs χ.colour a b :=
  FZ.fzD_tau cs χ.colour (colour_matrix χ) (colour_tProd χ) (colour_tauFacts χ) (colour_epsFacts χ) e ha hb

theorem iterate_degree (k : ℕ) {a b : B →₀ ℝ} (ha : a ∈ aprRoots cs) (hb : b ∈ aprRoots cs) :
    fzD cs χ.colour ((F16.Rphi χ)^[k] a) ((F16.Rphi χ)^[k] b) = fzD cs χ.colour a b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', rotation_eq, rotation_eq]
    have ha' := (rotation_apr χ).iterate k ha
    have hb' := (rotation_apr χ).iterate k hb
    rw [tau_degree χ true ((colour_tauFacts χ false).1.mapsTo ha') ((colour_tauFacts χ false).1.mapsTo hb'),
      tau_degree χ false ha' hb', ih]

theorem degree_of_compat {a b : B →₀ ℝ} (ha : a ∈ aprRoots cs) (hb : b ∈ aprRoots cs)
    (hab : F16.Compat χ a b) : fzD cs χ.colour a b = 0 := by
  obtain ⟨k, i, hi, hz⟩ := hab
  rw [← iterate_degree χ k ha hb, hi]
  change fzD cs χ.colour (-simpleRoot i) _ = _
  rw [FZ.fzD_neg_simpleRoot cs χ.colour (colour_matrix χ) (colour_tProd χ)
    (colour_tauFacts χ) i ((rotation_apr χ).iterate k hb), hz, max_self]

theorem coord_zero_of_degree {x : B →₀ ℝ} {i : B} (hx : x ∈ aprRoots cs)
    (hne : x ≠ -simpleRoot i) (hd : fzD cs χ.colour (-simpleRoot i) x = 0) : x i = 0 := by
  rw [FZ.fzD_neg_simpleRoot cs χ.colour (colour_matrix χ) (colour_tProd χ) (colour_tauFacts χ) i hx] at hd
  rcases hx with hp | ⟨j, rfl⟩
  · rwa [max_eq_left (hp.2 i)] at hd
  · have hji : j ≠ i := fun h => hne (h ▸ rfl)
    simp [simpleRoot, hji]

end Compatibility

section Weights

open _root_.HXP1WALLYAux.F19
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

omit [Fintype B] in
/-- Averaging the representation kills every simple root, as its own reflection negates it. -/
theorem sum_action_eq_zero (v : B →₀ ℝ) :
    letI : Fintype W := Fintype.ofFinite W
    ∑ w : W, CoxeterSystem.geometricRepresentation cs w v = 0 := by
  classical
  let : Fintype W := Fintype.ofFinite W
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [Finset.sum_add_distrib, hu, hv]
  | single i a =>
    have h := Fintype.sum_equiv (Equiv.mulRight (cs.simple i))
      (fun w : W => CoxeterSystem.geometricRepresentation cs (w * cs.simple i) (simpleRoot i))
      (fun w : W => CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) (fun _ => rfl)
    change (∑ w : W, CoxeterSystem.geometricRepresentation cs (w * cs.simple i) (simpleRoot i)) = _ at h
    have hneg (w : W) : CoxeterSystem.geometricRepresentation cs (w * cs.simple i) (simpleRoot i) =
        -CoxeterSystem.geometricRepresentation cs w (simpleRoot i) := F8.Bridge.geometricRepresentation_mul_simple_simpleRoot cs w i
    simp only [hneg] at h
    have hh : (∑ w : W, CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) = 0 := by
      ext j
      have hj := congrArg (fun z : B →₀ ℝ => z j) h
      simp only [Finset.sum_neg_distrib, Finsupp.neg_apply] at hj
      change (∑ w : W, CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) j = 0
      linarith
    have he : Finsupp.single i a = a • simpleRoot i := by simp [simpleRoot]
    simp [he, ← Finset.smul_sum, hh]

include cs in
omit [Fintype B] in
theorem radical_zero {v : B →₀ ℝ} (h : ∀ i, F16.CoxeterMatrix.geometricForm M (simpleRoot i) v = 0) : v = 0 := by
  classical
  let : Fintype W := Fintype.ofFinite W
  have fixed (w : W) : CoxeterSystem.geometricRepresentation cs w v = v := by
    apply cs.simple_induction_left (p := fun g => CoxeterSystem.geometricRepresentation cs g v = v) w
    · simp
    · intro g i hg
      rw [Glue.geometricRepresentation_mul_apply, hg, Glue.geometricRepresentation_simple_apply, h i]
      simp
  have hz := sum_action_eq_zero cs v
  simp only [fixed, Finset.sum_const, Finset.card_univ] at hz
  exact (smul_eq_zero.mp hz).resolve_left (NeZero.ne (Fintype.card W))

include cs in
open Classical in
theorem weight_spec (i j : B) :
    2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) (TWM.fundW M i) = if j = i then 1 else 0 := by
  let L : (B →₀ ℝ) →ₗ[ℝ] (B → ℝ) := LinearMap.pi fun k => F16.CoxeterMatrix.geometricForm M (simpleRoot k)
  have hinj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).2
    intro v hv
    exact radical_zero cs (fun k => congrFun hv k)
  have honto : Function.Surjective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinj
  obtain ⟨v, hv⟩ := honto (fun k => if k = i then (1/2 : ℝ) else 0)
  have hex : ∃ x : B →₀ ℝ, ∀ k : B, TWM.corootPair M x k = if k = i then 1 else 0 := by
    refine ⟨v, fun k => ?_⟩
    have hk : F16.CoxeterMatrix.geometricForm M (simpleRoot k) v = _ := congrFun hv k
    change 2 * F16.CoxeterMatrix.geometricForm M v (simpleRoot k) / F16.CoxeterMatrix.geometricForm M (simpleRoot k) (simpleRoot k) = _
    rw [Glue.geometricForm_simpleRoot_self, div_one, Glue.geometricForm_comm, hk]
    split_ifs <;> norm_num
  have hs := Classical.epsilon_spec hex j
  change 2 * F16.CoxeterMatrix.geometricForm M (TWM.fundW M i) (simpleRoot j) / F16.CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot j) = _ at hs
  rwa [Glue.geometricForm_simpleRoot_self, div_one, Glue.geometricForm_comm] at hs

theorem lambda_simple (χ : F16.Bicolouring cs) (x : B →₀ ℝ) (j : B) :
    2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) (TWU.lamV χ x) = x j * TWU.epsCol χ j := by
  classical
  rw [TWU.lamV, Finsupp.sum_fintype _ _ (by simp)]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  calc
    _ = ∑ i : B, (x i * TWU.epsCol χ i) * (2 * F16.CoxeterMatrix.geometricForm M
          (simpleRoot j) (TWM.fundW M i)) := Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by simp [weight_spec cs]

theorem lambda_pair (χ : F16.Bicolouring cs) (r x : B →₀ ℝ) :
    2 * F16.CoxeterMatrix.geometricForm M r (TWU.lamV χ x) = epsForm χ.colour r x := by
  induction r using Finsupp.induction_linear with
  | zero => simp [TProd.epsForm_zero_left]
  | add a b ha hb => simp [mul_add, ha, hb, TProd.epsForm_add_left]
  | single i t =>
    have he : Finsupp.single i t = t • simpleRoot i := by simp [simpleRoot]
    rw [TProd.epsForm_single_left, he, map_smul, LinearMap.smul_apply, smul_eq_mul,
      mul_left_comm, lambda_simple]
    unfold TWU.epsCol
    split <;> ring

end Weights

section WallTransport

open _root_.HXP1WALLYAux.F19
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)

/-- A set of almost-positive roots with pairwise zero compatibility degree. -/
def CompatibleSet (S : Set (B →₀ ℝ)) : Prop :=
  S ⊆ aprRoots cs ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → fzD cs χ.colour x y = 0

/-- A positive root perpendicular to all weight labels, in signed simple-root coordinates. -/
def HasNormal (S : Set (B →₀ ℝ)) : Prop :=
  ∃ r ∈ positiveRoots cs, ∀ x ∈ S, epsForm χ.colour r x = 0

theorem compatible_tau (e : Bool) {S : Set (B →₀ ℝ)} (h : CompatibleSet χ S) :
    CompatibleSet χ (tau cs χ.colour e '' S) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (colour_tauFacts χ e).1.mapsTo (h.1 hx)
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    rw [tau_degree χ e (h.1 hx) (h.1 hy)]
    exact h.2 x hx y hy (fun he => hne (congrArg _ he))

theorem rotation_image (S : Set (B →₀ ℝ)) :
    F16.Rphi χ '' S = tau cs χ.colour true '' (tau cs χ.colour false '' S) := by
  rw [Set.image_image]
  exact congrArg (fun f => f '' S) (funext (rotation_eq χ))

theorem compatible_rotation {S : Set (B →₀ ℝ)} (h : CompatibleSet χ S) :
    CompatibleSet χ (F16.Rphi χ '' S) := by
  rw [rotation_image]
  exact compatible_tau χ true (compatible_tau χ false h)

omit [Fintype B] [Finite W] in
open Classical in
theorem subset_action_coord {e : Bool} (A : Finset B) (hc : ∀ i ∈ A, χ.colour i = e)
    (v : B →₀ ℝ) (j : B) :
    CoxeterSystem.geometricRepresentation cs (cs.wordProd A.toList) v j =
      v j - if j ∈ A then 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) v else 0 := by
  classical
  have h := TProd.wordProd_apply_of_colour cs (colour_matrix χ) e A.toList A.nodup_toList
    (fun i hi => hc i (Finset.mem_toList.mp hi)) v
  rw [Finset.toList_toFinset] at h
  rw [h, Finsupp.sub_apply, Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul, TProd.simpleRoot_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']

/-- Undo a half-rotation using the opposite colour reflections except those indexed by
fixed negative simple labels in the face. -/
theorem normal_of_tau (e : Bool) {S : Set (B →₀ ℝ)} (hs : CompatibleSet χ S)
    (hn : HasNormal χ (tau cs χ.colour e '' S)) : HasNormal χ S := by
  classical
  obtain ⟨r, hr, ho⟩ := hn
  let A := Finset.univ.filter fun i => χ.colour i = !e ∧ -simpleRoot i ∉ S
  let g := cs.wordProd A.toList
  let v := CoxeterSystem.geometricRepresentation cs g r
  have hA (i : B) : i ∈ A ↔ χ.colour i = !e ∧ -simpleRoot i ∉ S := by simp [A]
  have hv (i : B) : v i = r i - if i ∈ A then 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) r else 0 :=
    subset_action_coord χ A (fun j hj => ((hA j).1 hj).1) r i
  have horth (x : B →₀ ℝ) (hx : x ∈ S) : epsForm χ.colour v x = 0 := by
    have hp := ho _ (Set.mem_image_of_mem (tau cs χ.colour e) hx)
    by_cases hf : ∃ j, χ.colour j ≠ e ∧ x = -simpleRoot j
    · obtain ⟨j, hj, rfl⟩ := hf
      rw [FZ.tau_neg_simpleRoot_of_ne cs χ.colour hj, FZ.epsForm_comm, FZ.epsForm_neg_simpleRoot_left] at hp
      have hjA : j ∉ A := fun h => ((hA j).1 h).2 hx
      rwa [FZ.epsForm_comm, FZ.epsForm_neg_simpleRoot_left, hv, ite_eq_right hjA, sub_zero]
    · rw [tau, ite_eq_right hf, colour_epsFacts χ e, neg_eq_zero] at hp
      rw [← hp]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : χ.colour j = !e
      · by_cases hm : -simpleRoot j ∈ S
        · have hne : x ≠ -simpleRoot j := fun he => hf ⟨j, by cases e <;> simp_all, he⟩
          have hxj := coord_zero_of_degree χ (hs.1 hx) hne (hs.2 _ hm _ hx hne.symm)
          simp only [hxj, mul_zero]
        · rw [hv, ite_eq_left ((hA j).2 ⟨hj, hm⟩),
            TProd.tElt_apply_coord cs χ.colour (colour_matrix χ), ite_eq_left hj]
      · have hjA : j ∉ A := fun h => hj ((hA j).1 h).1
        rw [hv, ite_eq_right hjA, sub_zero, TProd.tElt_apply_coord cs χ.colour (colour_matrix χ), ite_eq_right hj]
  have hvroot : v ∈ roots cs := Glue.geometricRepresentation_mem_roots cs g hr.1
  rcases positive_normal cs hvroot with hvp | hvn
  · exact ⟨v, hvp, horth⟩
  · exact ⟨-v, hvn, fun x hx => by rw [FZ.epsForm_neg_left, horth x hx, neg_zero]⟩

theorem normal_tau (e : Bool) {S : Set (B →₀ ℝ)} (hs : CompatibleSet χ S)
    (hn : HasNormal χ S) : HasNormal χ (tau cs χ.colour e '' S) := by
  apply normal_of_tau χ e (compatible_tau χ e hs)
  have he : tau cs χ.colour e '' (tau cs χ.colour e '' S) = S := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rwa [(colour_tauFacts χ e).2.1 _ (hs.1 hy)]
    · intro hx
      exact ⟨_, ⟨x, hx, rfl⟩, (colour_tauFacts χ e).2.1 _ (hs.1 hx)⟩
  rwa [he]

theorem normal_of_rotation {S : Set (B →₀ ℝ)} (hs : CompatibleSet χ S)
    (hn : HasNormal χ (F16.Rphi χ '' S)) : HasNormal χ S := by
  rw [rotation_image] at hn
  exact normal_of_tau χ false hs (normal_of_tau χ true (compatible_tau χ false hs) hn)

theorem normal_of_iterate (k : ℕ) {S : Set (B →₀ ℝ)} (hs : CompatibleSet χ S)
    (hn : HasNormal χ ((F16.Rphi χ)^[k] '' S)) : HasNormal χ S := by
  induction k generalizing S with
  | zero => simpa using hn
  | succ k ih =>
    apply normal_of_rotation χ hs
    apply ih (compatible_rotation χ hs)
    rwa [Set.image_image]

end WallTransport

section ClusterWalls

open _root_.HXP1WALLYAux.F19
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)

theorem rotation_inj : Set.InjOn (F16.Rphi χ) (aprRoots cs) := by
  intro x hx y hy h
  rw [rotation_eq, rotation_eq] at h
  exact (colour_tauFacts χ false).1.injOn hx hy ((colour_tauFacts χ true).1.injOn
    ((colour_tauFacts χ false).1.mapsTo hx) ((colour_tauFacts χ false).1.mapsTo hy) h)

/-- Rotate the distinguished label to a negative simple root. The compatibility degree
forces the corresponding coordinate to vanish on every other rotated label. -/
theorem cluster_normal {C : Finset (B →₀ ℝ)} (hC : C ∈ F16.gammaC χ)
    (hc : C.card = Fintype.card B) {a : B →₀ ℝ} (ha : a ∈ C) :
    CompatibleSet χ {x | x ∈ C ∧ x ≠ a} ∧ HasNormal χ {x | x ∈ C ∧ x ≠ a} := by
  classical
  obtain ⟨hp, hrel⟩ := Finset.mem_filter.mp hC
  have labels (x : B →₀ ℝ) (hx : x ∈ C) := apr_of_label ((Finset.mem_powerset.mp hp) hx)
  let S : Set (B →₀ ℝ) := {x | x ∈ C ∧ x ≠ a}
  have hs : CompatibleSet χ S :=
    ⟨fun _ hx => labels _ hx.1, fun x hx y hy hxy =>
      degree_of_compat χ (labels x hx.1) (labels y hy.1) (hrel x hx.1 y hy.1 hxy)⟩
  refine ⟨hs, ?_⟩
  change HasNormal χ S
  by_cases h : ∃ y, y ∈ S
  · obtain ⟨y, hy⟩ := h
    obtain ⟨k, i, hneg, _⟩ := hrel a ha y hy.1 hy.2.symm
    apply normal_of_iterate χ k hs
    refine ⟨simpleRoot i, Glue.simpleRoot_mem_positiveRoots cs i, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hd := degree_of_compat χ (labels a ha) (labels x hx.1) (hrel a ha x hx.1 hx.2.symm)
    rw [← iterate_degree χ k (labels a ha) (labels x hx.1), hneg] at hd
    have hne : (F16.Rphi χ)^[k] x ≠ -simpleRoot i := by
      intro he
      exact hx.2 ((rotation_inj χ).iterate (rotation_apr χ) k (labels x hx.1) (labels a ha) (he.trans hneg.symm))
    have hz := coord_zero_of_degree χ ((rotation_apr χ).iterate k (labels x hx.1)) hne hd
    rw [FZ.epsForm_simpleRoot_left, hz, mul_zero]
  · obtain ⟨i⟩ := Fintype.card_pos_iff.mp (hc ▸ Finset.card_pos.mpr ⟨a, ha⟩)
    exact ⟨simpleRoot i, Glue.simpleRoot_mem_positiveRoots cs i, fun x hx => (h ⟨x, hx⟩).elim⟩

theorem wall_witness (b : Bool) {C : Finset (B →₀ ℝ)} (hC : C ∈ F16.gammaC χ)
    (hc : C.card = Fintype.card B) {a : B →₀ ℝ} (ha : a ∈ C) :
    ∃ r ∈ F16.positiveRoots cs, ∀ x ∈ C, x ≠ a →
      F16.CoxeterMatrix.geometricForm M r (P1OD3.yM χ b x) = 0 := by
  obtain ⟨hs, hn⟩ := cluster_normal χ hC hc ha
  cases b with
  | false =>
    obtain ⟨r, hr, h⟩ := hn
    refine ⟨r, hr, fun x hx hxa => ?_⟩
    have hz := h x ⟨hx,hxa⟩
    change F16.CoxeterMatrix.geometricForm M r (TWU.lamV χ x) = 0
    linarith [lambda_pair cs χ r x]
  | true =>
    obtain ⟨r, hr, h⟩ := normal_tau χ true hs hn
    refine ⟨r, hr, fun x hx hxa => ?_⟩
    have hz := h _ (Set.mem_image_of_mem (tau cs χ.colour true) (show x ∈ {z | z ∈ C ∧ z ≠ a} from ⟨hx,hxa⟩))
    change F16.CoxeterMatrix.geometricForm M r (-TWU.lamV χ (F49.tauC χ true x)) = 0
    rw [map_neg, tau_eq, neg_eq_zero]
    linarith [lambda_pair cs χ r (tau cs χ.colour true x)]

end ClusterWalls

end HXP1WALLYAux

theorem P1WALLY.unitProof_P1WALLY : P1WALLY.UNIT_P1WALLY := by
  intro B W _ _ M _ _ cs χ b C hC hc a ha
  exact Classical.epsilon_spec (HXP1WALLYAux.wall_witness χ b hC hc ha)

theorem HXP1WALLYAux.F8.positiveRoots_bridge {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) :
    HXP1WALLYAux.F8.positiveRoots cs = F9.positiveRoots cs := rfl

theorem HXP1WALLYAux.F19.positiveRoots_bridge {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) :
    HXP1WALLYAux.F19.positiveRoots cs = F9.positiveRoots cs := rfl
