/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Third-party parts of this file (Section 4 (b) of the licence: they are changed copies, and only the declarations that are used are kept).

The declarations on alternating words, strong exchange, parabolic subgroups and dihedral groups from the Tau Ceti project:
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE. Authors: The Tau Ceti contributors.
Source: github.com/TauCetiProject/TauCeti, folder TauCeti/GroupTheory/Coxeter (files Basic, StrongExchange, Parabolic, Dihedral), commit cebc9b6046b14d2bd8d1c1088707109cdbac3a77.
Changed: the namespaces, and some calls.
-/
module

public import Library.Base016.Basic
public import Library.Base049.Basic
public import Library.Steps.P1fc1p
public import Library.Steps.Hxfussb
public import Library.Steps.O1b

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1L61

open F1 F16 FUSS P1OF

/-- `γ = c_K c_J`. -/
noncomputable def gam {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) : W :=
  χ.prod false * χ.prod true

/-- `x(a) = c_K λ(a)`. -/
noncomputable def xv {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (a : (B →₀ ℝ) × ℕ) : B →₀ ℝ :=
  CoxeterSystem.geometricRepresentation cs (χ.prod false) (lamL χ a)

/-- `u(f)`: the product of the reflections of the labels of `f`, in increasing order of `ρ`. -/
noncomputable def uf {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (f : Finset ((B →₀ ℝ) × ℕ)) : W :=
  ((f.toList.mergeSort (fun a b => decide (ρ a ≤ ρ b))).map fun a => rootRefl cs a.1).prod

/-- **Lemma 6.1 of the earlier paper on shellings**. -/
def L61 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
      ∀ f ∈ gammaP χ m,
        (∀ a ∈ f, CoxeterSystem.geometricRepresentation cs (gam χ * (uf cs ρ f)⁻¹) (xv χ a) = xv χ a) ∧
        (IsCl χ m f → uf cs ρ f = gam χ)

/-- Lemma 6.1 of the earlier paper on shellings. -/
def UNIT_P1L61 : Prop := L61

end P1L61

namespace HXP1L61Aux

namespace F8

def IsNonpos {B : Type*} (v : B →₀ ℝ) : Prop := ∀ i, v i ≤ 0

end F8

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
      · intro h; rw [← h]; group
      · intro h; rw [← h]; group
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih, reflectionSwap_apply, hris]
    refine Prod.ext ?_ ?_
    · simp only [cs.wordProd_cons, mul_inv_rev, cs.inv_simple]
      group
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
  have hsplit : v * (cs.simple i * v⁻¹) = v * cs.simple i * v⁻¹ := by group
  have hconj : cs.simple i * v⁻¹ * (v * cs.simple i * v⁻¹) * (cs.simple i * v⁻¹)⁻¹
      = cs.simple i := by group
  have hconj' : v⁻¹ * (v * cs.simple i * v⁻¹) * v⁻¹⁻¹ = cs.simple i := by group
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

theorem wordProd_mem_parabolic {J : Set B} {ω : List B} (hω : ∀ i ∈ ω, i ∈ J) :
    π ω ∈ parabolic cs J := by
  induction ω with
  | nil => simp
  | cons a ω ih =>
    rw [cs.wordProd_cons]
    exact mul_mem (simple_mem_parabolic cs (hω a (by simp)))
      (ih fun i hi => hω i (List.mem_cons_of_mem a hi))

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

open F16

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

open F16

open Real

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem geometricForm_single_single (i j : B) (a b : ℝ) :
    CoxeterMatrix.geometricForm M (Finsupp.single i a) (Finsupp.single j b) =
      a * b * -cos (π / M i j) :=
  _root_.F2.CoxGeom.CoxeterMatrix.geometricForm_single_single M i j a b

theorem geometricForm_simpleRoot_simpleRoot (i j : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -cos (π / M i j) := by
  rw [simpleRoot, simpleRoot, geometricForm_single_single, one_mul, one_mul]

theorem geometricForm_simpleRoot_self (i : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 :=
  _root_.F2.CoxGeom.CoxeterMatrix.geometricForm_single_self M i

theorem geometricReflection_apply (i : B) (v : B →₀ ℝ) :
    CoxeterMatrix.geometricReflection M i v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  _root_.F2.CoxGeom.CoxeterMatrix.geometricReflection_apply M i v

theorem geometricRepresentation_simple (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) = CoxeterMatrix.geometricReflection M i :=
  _root_.F2.CoxGeom.CoxeterSystem.geometricRepresentation_simple cs i

theorem geometricRepresentation_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i := by
  rw [geometricRepresentation_simple, geometricReflection_apply]

theorem geometricRepresentation_simple_simpleRoot (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) (simpleRoot i) = -simpleRoot i := by
  rw [geometricRepresentation_simple_apply, geometricForm_simpleRoot_self]
  module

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

theorem simpleRoot_apply_self (i : B) : simpleRoot i i = 1 := by
  simp [simpleRoot]

theorem simpleRoot_ne_zero (i : B) : simpleRoot i ≠ 0 := by
  intro h
  have := congrArg (fun v : B →₀ ℝ => v i) h
  simp [simpleRoot] at this

theorem root_ne_zero (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) : β ≠ 0 := by
  obtain ⟨w, i, rfl⟩ := hβ
  intro h
  apply simpleRoot_ne_zero i
  have := congrArg (CoxeterSystem.geometricRepresentation cs w⁻¹) h
  rwa [geometricRepresentation_inv_apply_apply, map_zero] at this

theorem simple_injective (cs : CoxeterSystem M W) : Function.Injective cs.simple :=
  _root_.F2.CoxGeom.CoxeterSystem.simple_injective cs

theorem orderOf_simple_mul_simple (cs : CoxeterSystem M W) (i j : B) :
    orderOf (cs.simple i * cs.simple j) = M i j :=
  _root_.F2.CoxGeom.CoxeterSystem.orderOf_simple_mul_simple cs i j

theorem simple_mem_parabolic (cs : CoxeterSystem M W) {J : Set B} {i : B} (hi : i ∈ J) :
    cs.simple i ∈ parabolic cs J :=
  F2.CoxParabolic.simple_mem_parabolic cs hi

theorem simple_mem_parabolic_iff (cs : CoxeterSystem M W) {J : Set B} {i : B} :
    cs.simple i ∈ parabolic cs J ↔ i ∈ J :=
  F2.CoxParabolic.simple_mem_parabolic_iff cs (simple_injective cs)

theorem exists_isReduced_wordProd_eq_of_mem_parabolic (cs : CoxeterSystem M W) {J : Set B} {w : W}
    (hw : w ∈ parabolic cs J) :
    ∃ ω : List B, cs.IsReduced ω ∧ (∀ i ∈ ω, i ∈ J) ∧ cs.wordProd ω = w :=
  F2.CoxParabolic.exists_isReduced_wordProd_eq_of_mem_parabolic cs hw

end F8.Bridge

namespace F8.Dih.Port

open F16

open CoxeterSystem F2.CoxParabolic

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

open F16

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

theorem reducedWord_eq_alternatingWord' (cs : CoxeterSystem M W) {i j : B} (hij : i ≠ j)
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

open F16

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

end F8.Tits

namespace F8.Roots

open F16

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem injective (cs : CoxeterSystem M W) (hT : TitsFacts cs) :
    Function.Injective (CoxeterSystem.geometricRepresentation cs) := by
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hne
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hne
  have h1 := hT.2.1 w i hi
  rw [hw, Module.End.one_apply] at h1
  have h2 := h1 i
  rw [Bridge.simpleRoot_apply_self] at h2
  linarith

end F8.Roots

open F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private noncomputable abbrev act := CoxeterSystem.geometricRepresentation cs
private noncomputable abbrev form (M : CoxeterMatrix B) := CoxeterMatrix.geometricForm M

private theorem act_mul (g h : W) (x : B →₀ ℝ) :
    act cs (g * h) x = act cs g (act cs h x) := by rw [map_mul]; rfl

private theorem act_one (x : B →₀ ℝ) : act cs 1 x = x := by rw [map_one]; rfl

private theorem act_simple (i : B) (x : B →₀ ℝ) :
    act cs (cs.simple i) x = x - (2 * form M (simpleRoot i) x) • simpleRoot i := by
  change F2.CoxGeom.CoxeterSystem.geometricRepresentation cs _ _ = _
  rw [F2.CoxGeom.CoxeterSystem.geometricRepresentation_simple]
  exact F2.CoxGeom.CoxeterMatrix.geometricReflection_apply M i x

private theorem form_self_simple (i : B) : form M (simpleRoot i) (simpleRoot i) = 1 :=
  F2.CoxGeom.CoxeterMatrix.geometricForm_single_self M i

private theorem form_symm (x y : B →₀ ℝ) : form M x y = form M y x :=
  F2.CoxGeom.CoxeterMatrix.geometricForm_comm M x y

private theorem form_act (w : W) (x y : B →₀ ℝ) :
    form M (act cs w x) (act cs w y) = form M x y :=
  F2.CoxGeom.CoxeterSystem.geometricForm_geometricRepresentation cs w x y

/-- The orbit sum of each simple root is zero by right multiplication by its reflection. -/
private theorem orbit_sum_zero [Fintype W] (x : B →₀ ℝ) :
    (∑ w : W, act cs w x) = 0 := by
  classical
  let A : Module.End ℝ (B →₀ ℝ) := ∑ w : W, act cs w
  have hA (i : B) : A (simpleRoot i) = 0 := by
    have hs : act cs (cs.simple i) (simpleRoot i) = -simpleRoot i := by
      rw [act_simple, form_self_simple]; module
    have he : A (simpleRoot i) = -A (simpleRoot i) := calc
      A (simpleRoot i) = ∑ w : W, act cs (w * cs.simple i) (simpleRoot i) := by
        simp only [A, LinearMap.sum_apply]
        exact (Fintype.sum_equiv (Equiv.mulRight (cs.simple i)) _ _ (fun _ => rfl)).symm
      _ = -A (simpleRoot i) := by
        simp only [act_mul, hs, map_neg, A, LinearMap.sum_apply, Finset.sum_neg_distrib]
    exact Finsupp.ext fun j => by
      have h := congrArg (fun v : B →₀ ℝ => v j) he
      change A (simpleRoot i) j = -A (simpleRoot i) j at h
      change A (simpleRoot i) j = 0
      linarith
  have hz : A = 0 := by
    apply Finsupp.lhom_ext'
    intro i
    apply LinearMap.ext_ring
    exact hA i
  simpa only [A, LinearMap.sum_apply, LinearMap.zero_apply] using LinearMap.congr_fun hz x

include cs in
private theorem radical_zero [Finite W] (x : B →₀ ℝ)
    (h : ∀ i, form M (simpleRoot i) x = 0) : x = 0 := by
  classical
  let _ := Fintype.ofFinite W
  have hf (w : W) : act cs w x = x := by
    apply cs.simple_induction_left w
    · exact act_one cs x
    · intro u i hu
      rw [act_mul, hu, act_simple, h i]; simp
  have he := orbit_sum_zero cs x
  simp only [hf, Finset.sum_const, Finset.card_univ] at he
  exact (smul_eq_zero.mp (show (Fintype.card W : ℝ) • x = 0 by exact_mod_cast he)).resolve_left
    (by exact_mod_cast Fintype.card_ne_zero)

open Classical in
include cs in
private theorem fund_pair [Fintype B] [Finite W] (i j : B) :
    2 * form M (simpleRoot j) (TWM.fundW M i) = if j = i then 1 else 0 := by
  classical
  let e := Finsupp.linearEquivFunOnFinite ℝ ℝ B
  let c : (B →₀ ℝ) →ₗ[ℝ] (B → ℝ) := LinearMap.pi fun j => form M (simpleRoot j)
  have hc : Function.Injective c := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun x h => radical_zero cs x (fun k => congrFun h k)
  let g := c.comp e.symm.toLinearMap
  have hg : Function.Injective g := fun _ _ h => e.symm.injective (hc h)
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective.1 hg) (fun k => if k = i then 1/2 else 0)
  have hspec : ∃ y : B →₀ ℝ, ∀ k, TWM.corootPair M y k = if k = i then 1 else 0 := by
    refine ⟨e.symm v, fun k => ?_⟩
    have hk : form M (simpleRoot k) (e.symm v) = _ := congrFun hv k
    change 2 * form M (e.symm v) (simpleRoot k) / form M (simpleRoot k) (simpleRoot k) = _
    rw [form_self_simple, div_one, form_symm, hk]
    split <;> norm_num
  have h := (Classical.epsilon_spec hspec) j
  change 2 * form M (TWM.fundW M i) (simpleRoot j) / form M (simpleRoot j) (simpleRoot j) = _ at h
  rwa [form_self_simple, div_one, form_symm] at h

private theorem colour_square [Fintype B] (χ : Bicolouring cs) (b : Bool) :
    χ.prod b * χ.prod b = 1 := by
  have h (s : Finset B) (hc : (s : Set B).Pairwise (Function.onFun Commute cs.simple)) :
      s.noncommProd cs.simple hc * s.noncommProd cs.simple hc = 1 := by
    rw [← Finset.noncommProd_mul_distrib cs.simple cs.simple hc hc hc]
    exact (Finset.noncommProd_eq_pow_card s (cs.simple * cs.simple) _ 1
      (fun i _ => cs.simple_mul_simple_self i)).trans (one_pow _)
  unfold Bicolouring.prod
  exact h _ _

private theorem prod_fixes (s : Finset B) (comm : (s : Set B).Pairwise (Function.onFun Commute cs.simple))
    (x : B →₀ ℝ) (h : ∀ i ∈ s, act cs (cs.simple i) x = x) :
    act cs (s.noncommProd cs.simple comm) x = x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi, act_mul,
      ih _ (fun k hk => h k (Finset.mem_insert_of_mem hk))]
    exact h i (Finset.mem_insert_self _ _)

private theorem colour_fund [Fintype B] [Finite W] (χ : Bicolouring cs) (b : Bool) (i : B) :
    act cs (χ.prod b) (TWM.fundW M i) =
      if χ.colour i = b then TWM.fundW M i - simpleRoot i else TWM.fundW M i := by
  classical
  let s := Finset.univ.filter fun j => χ.colour j = b
  have hc : (s : Set B).Pairwise (Function.onFun Commute cs.simple) :=
    fun j hj k hk _ => χ.comm j k ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hk).2.symm)
  have hout (j : B) (hj : j ≠ i) : act cs (cs.simple j) (TWM.fundW M i) = TWM.fundW M i := by
    rw [act_simple, fund_pair cs i j]; simp [hj]
  change act cs (s.noncommProd cs.simple hc) _ = _
  by_cases hi : χ.colour i = b
  · have hm : i ∈ s := by simp [s, hi]
    rw [ite_eq_left hi, ← Finset.mul_noncommProd_erase s hm cs.simple hc, act_mul]
    have he : act cs ((s.erase i).noncommProd cs.simple (hc.mono (Finset.erase_subset i s))) (TWM.fundW M i) = TWM.fundW M i :=
      prod_fixes cs (s.erase i) (hc.mono (Finset.erase_subset i s)) _ (fun j hj => hout j (Finset.mem_erase.mp hj).1)
    rw [he, act_simple, fund_pair cs]
    simp
  · rw [ite_eq_right hi]
    exact prod_fixes cs _ _ _ (fun j hj => hout j (fun h => hi (h ▸ (Finset.mem_filter.mp hj).2)))

/-- Subtracting the two colour actions on the signed fundamental-weight expansion recovers the root. -/
theorem colour_difference [Fintype B] [Finite W] (χ : Bicolouring cs) (v : B →₀ ℝ) :
    act cs (χ.prod false) (TWU.lamV χ v) - act cs (χ.prod true) (TWU.lamV χ v) = v := by
  classical
  simp only [TWU.lamV, Finsupp.sum, map_sum, map_smul, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ i ∈ v.support, Finsupp.single i (v i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [colour_fund, colour_fund]
      cases hi : χ.colour i <;> simp [TWU.epsCol, hi, smul_sub, simpleRoot]
    _ = v := Finsupp.sum_single v

private theorem inverse_displacement [Fintype B] [Finite W] (χ : Bicolouring cs) (a : (B →₀ ℝ) × ℕ) :
    act cs (P1L61.gam χ)⁻¹ (P1L61.xv χ a) = P1L61.xv χ a - a.1 := by
  have hc : (χ.prod true)⁻¹ = χ.prod true := (eq_inv_of_mul_eq_one_right (colour_square cs χ true)).symm
  change act cs (χ.prod false * χ.prod true)⁻¹ (act cs (χ.prod false) _) = _
  rw [← act_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, hc]
  change act cs (χ.prod true) (TWU.lamV χ a.1) = act cs (χ.prod false) (TWU.lamV χ a.1) - a.1
  conv_rhs => rhs; rw [← colour_difference cs χ a.1]
  abel

private theorem reflection_apply {r : B →₀ ℝ} (hr : r ∈ roots cs) (v : B →₀ ℝ) :
    act cs (rootRefl cs r) v = v - (2 * form M r v) • r := by
  obtain ⟨w, i, hi⟩ := hr
  have ht : ∃ t, IsRootReflection cs r t := ⟨_, w, i, hi, rfl⟩
  obtain ⟨g, j, hj, he⟩ := Classical.epsilon_spec ht
  change rootRefl cs r = _ at he
  have hh : act cs g (act cs g⁻¹ v) = v := by rw [← act_mul, mul_inv_cancel, act_one]
  have hp := form_act cs g (simpleRoot j) (act cs g⁻¹ v)
  change act cs g (simpleRoot j) = r at hj
  rw [hh, hj] at hp
  rw [he, act_mul, act_mul, act_simple, map_sub, map_smul, hh, hj, ← hp]

private theorem root_norm {r : B →₀ ℝ} (hr : r ∈ roots cs) : form M r r = 1 := by
  obtain ⟨w,i,rfl⟩ := hr
  exact (form_act cs w _ _).trans (form_self_simple _)

private theorem label_root [Fintype B] [Finite W] {m : ℕ} {a : (B →₀ ℝ) × ℕ}
    (ha : a ∈ FUSS.labelsM cs m) : a.1 ∈ roots cs := by
  classical
  have hap := (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).1
  change a.1 ∈ aPos cs at hap
  unfold aPos at hap
  rcases Finset.mem_union.mp hap with hp | hn
  · obtain ⟨⟨g, i⟩, _, he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hp).1
    exact ⟨g, i, he⟩
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hn
    refine ⟨cs.simple i, i, ?_⟩
    change act cs (cs.simple i) (simpleRoot i) = _
    rw [act_simple, form_self_simple, ← hi]; module

private theorem pair_displacement [Fintype B] [Finite W] (χ : Bicolouring cs) (a b : (B →₀ ℝ) × ℕ) :
    form M b.1 (act cs (P1L61.gam χ)⁻¹ (P1L61.xv χ a)) = -form M a.1 (P1L61.xv χ b) := by
  have h := form_act cs (P1L61.gam χ)⁻¹ (P1L61.xv χ a) (P1L61.xv χ b)
  rw [inverse_displacement, inverse_displacement] at h
  simp only [map_sub, LinearMap.sub_apply] at h
  rw [inverse_displacement, map_sub, form_symm b.1 (P1L61.xv χ a), form_symm b.1 a.1]
  linarith

private theorem diagonal_pair [Fintype B] [Finite W] (χ : Bicolouring cs) (a : (B →₀ ℝ) × ℕ)
    (ha : a.1 ∈ roots cs) : 2 * form M a.1 (P1L61.xv χ a) = 1 := by
  have h := pair_displacement cs χ a a
  rw [inverse_displacement, map_sub, root_norm cs ha] at h
  linarith

private theorem reflect_displaced [Fintype B] [Finite W] (χ : Bicolouring cs) (a : (B →₀ ℝ) × ℕ)
    (ha : a.1 ∈ roots cs) :
    act cs (rootRefl cs a.1) (act cs (P1L61.gam χ)⁻¹ (P1L61.xv χ a)) = P1L61.xv χ a := by
  rw [reflection_apply cs ha, pair_displacement, mul_neg, diagonal_pair cs χ a ha, inverse_displacement]
  simp

private theorem list_fixes {A : Type} (t : A → W) (l : List A) (x : B →₀ ℝ)
    (h : ∀ a ∈ l, act cs (t a) x = x) : act cs (l.map t).prod x = x := by
  induction l with
  | nil => exact act_one cs _
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, act_mul, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    exact h _ List.mem_cons_self

/-- In a triangular list the factors after a label fix its displaced vector. The factors before
it fix its original vector. The factor at the label interchanges those two vectors. -/
private theorem list_product [Fintype B] [Finite W] (χ : Bicolouring cs) (l : List ((B →₀ ℝ) × ℕ))
    (hl : ∀ a ∈ l, a.1 ∈ roots cs)
    (ht : l.Pairwise (fun a b => form M a.1 (P1L61.xv χ b) = 0)) :
    ∀ a ∈ l, act cs (l.map fun b => rootRefl cs b.1).prod
      (act cs (P1L61.gam χ)⁻¹ (P1L61.xv χ a)) = P1L61.xv χ a := by
  induction l with
  | nil => simp
  | cons z l ih =>
    obtain ⟨hz, htail⟩ := List.pairwise_cons.mp ht
    have hr := hl z List.mem_cons_self
    have hl' := fun b hb => hl b (List.mem_cons_of_mem z hb)
    intro a ha
    rw [List.map_cons, List.prod_cons, act_mul]
    rcases List.mem_cons.mp ha with rfl | h
    · rw [list_fixes, reflect_displaced cs χ _ hr]
      intro b hb
      rw [reflection_apply cs (hl' _ hb), pair_displacement, hz b hb]
      simp
    · rw [ih hl' htail a h, reflection_apply cs hr, hz a h]
      simp

private abbrev Label (B : Type) := (B →₀ ℝ) × ℕ

private theorem face_labels [Fintype B] [Finite W] {χ : Bicolouring cs} {m : ℕ}
    {f : Finset (Label B)} (hf : f ∈ P1OF.gammaP χ m) : f ⊆ FUSS.labelsM cs m := by
  classical
  exact Finset.mem_powerset.mp (Finset.mem_filter.mp hf).1

private theorem sorted_pairs {α : Type*} (l : List α) (ρ : α → ℕ) (R : α → α → Prop)
    (hi : Set.InjOn ρ {x | x ∈ l}) (hd : l.Nodup)
    (ho : l.Pairwise fun a b => ρ a ≤ ρ b)
    (ht : ∀ a ∈ l, ∀ b ∈ l, ρ a < ρ b → R a b) : l.Pairwise R := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    obtain ⟨haa, hd'⟩ := List.nodup_cons.mp hd
    obtain ⟨ha, ho'⟩ := List.pairwise_cons.mp ho
    refine List.pairwise_cons.mpr ⟨fun b hb => ht a List.mem_cons_self b (List.mem_cons_of_mem _ hb)
      ((ha b hb).lt_of_ne fun he => haa ((hi List.mem_cons_self (List.mem_cons_of_mem _ hb) he) ▸ hb)), ?_⟩
    exact ih (hi.mono (fun _ h => List.mem_cons_of_mem _ h)) hd' ho'
      (fun b hb c hc => ht b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc))

theorem fixed_of_ordered_pairing [Fintype B] [Finite W] (χ : Bicolouring cs) (m : ℕ)
    (ρ : Label B → ℕ) (ho : P1OF.IsLabOrd cs χ m ρ) (f : Finset (Label B)) (hf : f ∈ P1OF.gammaP χ m)
    (hp : ∀ a ∈ f, ∀ b ∈ f, ρ a < ρ b → form M a.1 (P1L61.xv χ b) = 0) :
    ∀ a ∈ f, act cs (P1L61.gam χ * (P1L61.uf cs ρ f)⁻¹) (P1L61.xv χ a) = P1L61.xv χ a := by
  classical
  let l := f.toList.mergeSort (fun a b => decide (ρ a ≤ ρ b))
  have hperm : l.Perm f.toList := List.mergeSort_perm _ _
  have hm (a : Label B) : a ∈ l ↔ a ∈ f := hperm.mem_iff.trans Finset.mem_toList
  have hle : l.Pairwise fun a b => ρ a ≤ ρ b := by
    simpa [l] using List.pairwise_mergeSort (le := fun a b => decide (ρ a ≤ ρ b))
      (by simpa using (fun a b c => @le_trans ℕ _ (ρ a) (ρ b) (ρ c)))
      (by simpa using (fun a b => le_total (ρ a) (ρ b))) f.toList
  have hpair := sorted_pairs l ρ (fun a b => form M a.1 (P1L61.xv χ b) = 0)
    (ho.1.mono (fun a ha => face_labels cs hf ((hm a).mp ha))) (hperm.nodup_iff.mpr f.nodup_toList) hle
    (fun a ha b hb => hp a ((hm a).mp ha) b ((hm b).mp hb))
  intro a ha
  have he := list_product cs χ l (fun b hb => label_root cs (face_labels cs hf ((hm b).mp hb))) hpair a ((hm a).mpr ha)
  change act cs (P1L61.uf cs ρ f) (act cs (P1L61.gam χ)⁻¹ (P1L61.xv χ a)) = _ at he
  have he' := congrArg (act cs (P1L61.gam χ * (P1L61.uf cs ρ f)⁻¹)) he
  rw [← act_mul, ← act_mul] at he'
  simpa [mul_assoc, act_one] using he'.symm

theorem independent_of_ordered_pairing [Fintype B] [Finite W] (χ : Bicolouring cs) (m : ℕ)
    (ρ : Label B → ℕ) (ho : P1OF.IsLabOrd cs χ m ρ) (f : Finset (Label B)) (hf : f ∈ P1OF.gammaP χ m)
    (hp : ∀ a ∈ f, ∀ b ∈ f, ρ a < ρ b → form M a.1 (P1L61.xv χ b) = 0) :
    LinearIndependent ℝ (fun a : f => P1L61.xv χ a.val) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun g hg i => ?_
  suffices h : ∀ n, ∀ a : f, ρ a = n → g a = 0 from h _ i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a ha
    have he := congrArg (form M a.val.1) hg
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at he
    rw [Finset.sum_eq_single a] at he
    · have hdiag := diagonal_pair cs χ a.val (label_root cs (face_labels cs hf a.property))
      exact (mul_eq_zero.mp he).resolve_right (by linarith)
    · intro b _ hba
      have hne : ρ a.val ≠ ρ b.val := fun hh => hba (Subtype.ext
        (ho.1 (face_labels cs hf a.property) (face_labels cs hf b.property) hh)).symm
      rcases lt_or_gt_of_ne hne with h | h
      · rw [hp _ a.property _ b.property h, mul_zero]
      · rw [ih _ (h.trans_eq ha) b rfl, zero_mul]
    · simp

theorem cluster_product_of_ordered_pairing [Fintype B] [Finite W] (χ : Bicolouring cs) (m : ℕ)
    (ρ : Label B → ℕ) (ho : P1OF.IsLabOrd cs χ m ρ) (f : Finset (Label B)) (hC : P1OF.IsCl χ m f)
    (hp : ∀ a ∈ f, ∀ b ∈ f, ρ a < ρ b → form M a.1 (P1L61.xv χ b) = 0)
    (hfaithful : Function.Injective (act cs)) : P1L61.uf cs ρ f = P1L61.gam χ := by
  have hi := independent_of_ordered_pairing cs χ m ρ ho f hC.1 hp
  have hs := hi.span_eq_top_of_card_eq_finrank' (by simpa [Module.finrank_finsupp_self] using hC.2)
  have hfix := fixed_of_ordered_pairing cs χ m ρ ho f hC.1 hp
  have he : act cs (P1L61.gam χ * (P1L61.uf cs ρ f)⁻¹) = act cs 1 := by
    apply LinearMap.ext_on_range hs
    intro a
    exact (hfix a.val a.property).trans (act_one cs _).symm
  exact (mul_inv_eq_one.mp (hfaithful he)).symm

private theorem tits_signs : F8.TitsFacts cs :=
  F8.Tits.titsFacts' cs ⟨fun _ _ hij _ hr hw => F8.Dih.reducedWord_eq_alternatingWord' cs hij hr hw,
    fun _ _ hij k => F8.Dih.isReduced_alternatingWord_iff' cs hij k⟩

private theorem faithful : Function.Injective (act cs) := F8.Roots.injective cs (tits_signs cs)

namespace Coded

open F18 FUSS Classical
open HXFUSS (sg Fst code icode)
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

variable (Q : CoxFactor) (m : ℕ)

noncomputable abbrev grp := act Q.cs
noncomputable abbrev bf := form Q.M
noncomputable abbrev lam := TWU.lamV Q.chi
abbrev IsPosRoot (r : Q.B →₀ ℝ) := r ∈ positiveRoots Q.cs

theorem mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (a : B →₀ ℝ) :
    a ∈ aPos cs ↔ a ∈ positiveRoots cs ∨ ∃ i, a = -simpleRoot i := by
  unfold aPos positiveRoots roots
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    Prod.exists, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨⟨w, i, rfl⟩, hn⟩ | ⟨i, rfl⟩)
    · exact Or.inl ⟨⟨w, i, rfl⟩, hn⟩
    · exact Or.inr ⟨i, rfl⟩
  · rintro (⟨⟨w, i, rfl⟩, hn⟩ | ⟨i, rfl⟩)
    · exact Or.inl ⟨⟨w, i, rfl⟩, hn⟩
    · exact Or.inr ⟨i, rfl⟩

theorem coxeterMatrix_eq_two_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i j : B}
    (hij : i ≠ j) (h : χ.colour i = χ.colour j) : M i j = 2 := by
  have h2 : (cs.simple i * cs.simple j) ^ 2 = 1 := by
    rw [(χ.comm i j h).mul_pow, cs.simple_sq, cs.simple_sq, one_mul]
  have hd : M i j ∣ 2 := by
    rw [← F8.Bridge.orderOf_simple_mul_simple cs i j]
    exact orderOf_dvd_of_pow_eq_one h2
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h1
  · exact absurd h1 (M.off_diagonal i j hij)
  · exact h1

theorem geometricForm_simpleRoot_eq_zero_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {i j : B} (hij : i ≠ j) (h : χ.colour i = χ.colour j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 := by
  rw [F8.Bridge.geometricForm_simpleRoot_simpleRoot, coxeterMatrix_eq_two_of_colour_eq χ hij h]
  simp [Real.cos_pi_div_two]

theorem group_mul (g h : Q.G) (v : Q.B →₀ ℝ) : grp Q (g*h) v = grp Q g (grp Q h v) := act_mul Q.cs g h v

theorem colour_sum (d : Bool) (s : Finset Q.B) (hs : ∀ i ∈ s, Q.chi.colour i = d)
    (comm : (↑s : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple)) (x : Q.B →₀ ℝ) :
    grp Q (s.noncommProd Q.cs.simple comm) x =
    x - ∑ i ∈ s, (2 * bf Q x (simpleRoot i)) • simpleRoot i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [grp]
  | @insert j s hj ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hj, group_mul, ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))]
    rw [grp, act_simple, Finset.sum_insert hj]
    have horth (i : Q.B) (hi : i ∈ s) :
        F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (simpleRoot i) = 0 :=
      geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi (fun e => hj (e ▸ hi))
        ((hs j (Finset.mem_insert_self ..)).trans (hs i (Finset.mem_insert_of_mem hi)).symm)
    simp only [map_sub, map_sum, map_smul, smul_eq_mul, Finset.sum_congr rfl
      (fun i hi => show (2 * bf Q x (simpleRoot i)) *
        F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (simpleRoot i) = 0 by rw [horth i hi, mul_zero]),
      Finset.sum_const_zero, sub_zero]
    rw [form_symm (simpleRoot j) x]
    unfold bf
    abel

theorem colour_act (d : Bool) (x : Q.B →₀ ℝ) (i : Q.B) :
    grp Q (Q.chi.prod d) x i =
      x i - (if Q.chi.colour i = d then 2 * bf Q x (simpleRoot i) else 0) := by
  classical
  let s := Finset.univ.filter (fun j : Q.B => Q.chi.colour j = d)
  have e : grp Q (Q.chi.prod d) x = x - ∑ j ∈ s, (2 * bf Q x (simpleRoot j)) • simpleRoot j :=
    colour_sum Q d s (fun j hj => (Finset.mem_filter.mp hj).2) _ x
  rw [e]
  dsimp [s]
  simp [simpleRoot, Finsupp.single_apply, Finsupp.smul_apply,
    Finset.sum_ite_eq', mul_ite]

theorem lam_pair (a : Q.B →₀ ℝ) (j : Q.B) :
    2 * bf Q (simpleRoot j) (lam Q a) = a j * TWU.epsCol Q.chi j := by
  classical
  rw [lam, TWU.lamV, Finsupp.sum_fintype _ _ (by simp)]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  calc
    _ = ∑ i : Q.B, (a i * TWU.epsCol Q.chi i) * (2 * bf Q (simpleRoot j) (TWM.fundW Q.M i)) :=
      Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by simp [bf, fund_pair Q.cs]

theorem delta_inj : Function.Injective
    (grp Q (Q.chi.prod false) - grp Q (Q.chi.prod true) : Module.End ℝ (Q.B →₀ ℝ)) := by
  apply LinearMap.injective_iff_surjective.mpr
  exact fun v => ⟨lam Q v, colour_difference Q.cs Q.chi v⟩

theorem geom_root (g : Q.G) {r : Q.B →₀ ℝ} (hr : r ∈ roots Q.cs) : grp Q g r ∈ roots Q.cs := by
  obtain ⟨w,i,rfl⟩ := hr
  exact ⟨g*w,i,act_mul Q.cs _ _ _⟩

theorem grp_inj (g : Q.G) : Function.Injective (grp Q g) := by
  intro v w h
  have e := congrArg (grp Q g⁻¹) h
  simpa only [← group_mul, inv_mul_cancel, grp, act_one] using e

theorem root_ne_zero {r : Q.B →₀ ℝ} (hr : r ∈ roots Q.cs) : r ≠ 0 := by
  intro e
  have h := root_norm Q.cs hr
  rw [e, map_zero] at h
  exact zero_ne_one h

theorem crossing (i : Q.B) {γ : Q.B →₀ ℝ} (hr : γ ∈ roots Q.cs) (hp : ∀ j, 0 ≤ γ j)
    (hn : ∀ j, grp Q (Q.cs.simple i) γ j ≤ 0) : γ = simpleRoot i := by
  have he : γ = γ i • simpleRoot i := by
    ext j; by_cases hij : i = j
    · subst j; simp [simpleRoot,Finsupp.smul_apply]
    · have h := hn j
      simp [grp,act_simple,simpleRoot,Finsupp.single_apply,hij,Finsupp.smul_apply] at h ⊢
      exact le_antisymm h (hp j)
  have norm : bf Q γ γ = 1 := root_norm Q.cs hr
  conv at norm => lhs; rw [he]
  have hn' : γ i * (γ i) = 1 := by
    simpa [bf, smul_eq_mul, form_self_simple] using norm
  have h := hp i
  have h1 : γ i = 1 := by nlinarith
  conv_lhs => rw [he,h1,one_smul]

theorem product_cross (d : Bool) (s : Finset Q.B) (hs : ∀ i ∈ s, Q.chi.colour i = d)
    (hc : (↑s : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple))
    (r : Q.B →₀ ℝ) (hr : IsPosRoot Q r)
    (hn : ¬ ∀ i, 0 ≤ grp Q (s.noncommProd Q.cs.simple hc) r i) :
    ∃ i ∈ s, r = simpleRoot i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty, grp, act_one] at hn
    exact (hn hr.2).elim
  | @insert i s hi ih =>
    have hc' : (↑s : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple) :=
      fun a ha b hb => hc (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb)
    let w := s.noncommProd Q.cs.simple hc'
    have hs' := fun j (hj : j ∈ s) => hs j (Finset.mem_insert_of_mem hj)
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi,group_mul] at hn
    have hroot : grp Q w r ∈ roots Q.cs := geom_root Q w hr.1
    by_cases hpos : ∀ j, 0 ≤ grp Q w r j
    · have hneg := ((tits_signs Q.cs).2.2 _ (geom_root Q (Q.cs.simple i) hroot)).1.resolve_left hn
      have eq := crossing Q i hroot hpos hneg
      have hfix : grp Q w (simpleRoot i) = simpleRoot i := by
        rw [show grp Q w (simpleRoot i) = _ from colour_sum Q d s hs' hc' _]
        have hz (j) (hj : j ∈ s) : bf Q (simpleRoot i) (simpleRoot j) = 0 :=
          geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi (fun h => hi (h ▸ hj))
            ((hs i (Finset.mem_insert_self ..)).trans (hs' j hj).symm)
        simp [Finset.sum_eq_zero (fun j hj => show (2*bf Q (simpleRoot i) (simpleRoot j)) • simpleRoot j = 0 by rw [hz j hj]; simp)]
      exact ⟨i,Finset.mem_insert_self ..,grp_inj Q w (eq.trans hfix.symm)⟩
    · obtain ⟨j,hj,e⟩ := ih hs' hc' hpos
      exact ⟨j,Finset.mem_insert_of_mem hj,e⟩

theorem sg_not (d : Bool) : sg (!d) = -sg d := by cases d <;> simp [sg]

noncomputable abbrev P1L61_col (d : Bool) := grp Q (Q.chi.prod d)

noncomputable def P1L61_L (d : Bool) (a : Q.B →₀ ℝ) : Q.B →₀ ℝ := sg d • lam Q a

theorem bf_smul (c : ℝ) (x y : Q.B →₀ ℝ) : bf Q x (c • y) = c * bf Q x y := by
  unfold bf; rw [map_smul, smul_eq_mul]

theorem bf_neg (x y : Q.B →₀ ℝ) : bf Q x (-y) = -bf Q x y := by
  unfold bf; rw [map_neg]

theorem neg_bf (x y : Q.B →₀ ℝ) : bf Q (-x) y = -bf Q x y := by
  unfold bf; rw [map_neg, LinearMap.neg_apply]

theorem bf_comm (x y : Q.B →₀ ℝ) : bf Q x y = bf Q y x := form_symm x y

theorem bf_grp (w : Q.G) (x y : Q.B →₀ ℝ) : bf Q (grp Q w x) (grp Q w y) = bf Q x y := form_act Q.cs w x y

theorem col_col (d : Bool) (x : Q.B →₀ ℝ) : P1L61_col Q d (P1L61_col Q d x) = x := by rw [← group_mul, colour_square, grp, act_one]

theorem bf_col (d : Bool) (x y : Q.B →₀ ℝ) : bf Q (P1L61_col Q d x) y = bf Q x (P1L61_col Q d y) := by
  rw [← bf_grp Q (Q.chi.prod d) x, col_col]

theorem bf_sum {ι : Type*} (s : Finset ι) (f : ι → Q.B →₀ ℝ) (y : Q.B →₀ ℝ) : bf Q (∑ i ∈ s, f i) y = ∑ i ∈ s, bf Q (f i) y := by
  unfold bf; rw [map_sum, LinearMap.sum_apply]

theorem smul_bf (c : ℝ) (x y : Q.B →₀ ℝ) : bf Q (c • x) y = c * bf Q x y := by
  rw [bf_comm, bf_smul, bf_comm]

theorem bf_expand (x z : Q.B →₀ ℝ) : bf Q x z = ∑ i, x i * bf Q (simpleRoot i) z := by
  have hx : x = ∑ i, x i • simpleRoot i := by
    ext j
    simp [simpleRoot]
  conv_lhs => rw [hx]
  rw [bf_sum]
  exact Finset.sum_congr rfl fun i _ => smul_bf Q _ _ _

theorem L_not (d : Bool) (a : Q.B →₀ ℝ) : P1L61_L Q (!d) a = -P1L61_L Q d a := by
  unfold P1L61_L; rw [sg_not, neg_smul]

theorem L_neg (d : Bool) (a : Q.B →₀ ℝ) : P1L61_L Q d (-a) = -P1L61_L Q d a := by
  let D : Module.End ℝ (Q.B →₀ ℝ) := P1L61_col Q false - P1L61_col Q true
  have h (v) : D (lam Q v) = v := colour_difference Q.cs Q.chi v
  have hneg : lam Q (-a) = -lam Q a := by
    apply delta_inj Q
    change D _ = D _
    rw [h, map_neg, h]
  rw [P1L61_L, P1L61_L, hneg, smul_neg]

theorem L_pair (d : Bool) (i : Q.B) (a : Q.B →₀ ℝ) :
    bf Q (simpleRoot i) (P1L61_L Q d a) = if Q.chi.colour i = d then -(a i / 2) else a i / 2 := by
  unfold P1L61_L
  rw [bf_smul]
  have h := lam_pair Q a i
  cases h1 : Q.chi.colour i <;> cases d <;> simp [TWU.epsCol, h1, sg] at h ⊢ <;> linarith

theorem L_symm (d : Bool) (x y : Q.B →₀ ℝ) : bf Q x (P1L61_L Q d y) = bf Q y (P1L61_L Q d x) := by
  rw [bf_expand, bf_expand Q y]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L_pair, L_pair]
  split <;> ring

theorem L_simple (d : Bool) (i : Q.B) (g : Q.B →₀ ℝ) :
    bf Q g (P1L61_L Q d (simpleRoot i)) = if Q.chi.colour i = d then -(g i / 2) else g i / 2 := by
  rw [L_symm, L_pair]

theorem L_col (d : Bool) (a : Q.B →₀ ℝ) : P1L61_L Q (!d) (P1L61_col Q (!d) a) = P1L61_col Q d (P1L61_L Q d a) := by
  let D : Module.End ℝ (Q.B →₀ ℝ) := P1L61_col Q false - P1L61_col Q true
  have hd (v) : D (lam Q v) = v := colour_difference Q.cs Q.chi v
  have ht (t : Bool) : lam Q (P1L61_col Q t a) = -P1L61_col Q (!t) (lam Q a) := by
    apply delta_inj Q
    change D _ = D _
    rw [hd, map_neg]
    have h := congrArg (P1L61_col Q t) (hd a)
    cases t <;> simp only [D, LinearMap.sub_apply, Bool.not_true, Bool.not_false,
      map_sub, col_col] at h ⊢ <;> rw [← h] <;> abel
  unfold P1L61_L
  rw [ht, Bool.not_not, sg_not, neg_smul, smul_neg, neg_neg, map_smul]

theorem col_other {d : Bool} {i : Q.B} (hi : Q.chi.colour i ≠ d) (x : Q.B →₀ ℝ) : P1L61_col Q d x i = x i := by
  rw [colour_act, ite_eq_right hi, sub_zero]

theorem col_simple {d : Bool} {i : Q.B} (hi : Q.chi.colour i = d) : P1L61_col Q d (simpleRoot i) = -simpleRoot i := by
  ext k
  rw [colour_act]
  by_cases hk : k = i
  · subst hk
    rw [ite_eq_left hi, show bf Q (simpleRoot k) (simpleRoot k) = 1 from form_self_simple _]
    simp [simpleRoot]
    norm_num
  · by_cases hkd : Q.chi.colour k = d
    · rw [ite_eq_left hkd, show bf Q (simpleRoot i) (simpleRoot k) = 0 from
        geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi (Ne.symm hk) (hi.trans hkd.symm)]
      simp [simpleRoot, Ne.symm hk]
    · rw [ite_eq_right hkd]
      simp [simpleRoot, Ne.symm hk]

noncomputable def P1L61_E (d : Bool) (a b : Q.B →₀ ℝ) : ℝ := bf Q a (P1L61_col Q d (P1L61_L Q d b))

theorem E_neg (d : Bool) (a b : Q.B →₀ ℝ) : P1L61_E Q d a (-b) = -P1L61_E Q d a b := by
  unfold P1L61_E; rw [L_neg, map_neg, bf_neg]

theorem neg_E (d : Bool) (a b : Q.B →₀ ℝ) : P1L61_E Q d (-a) b = -P1L61_E Q d a b := neg_bf Q _ _

theorem E_col (d : Bool) (a b : Q.B →₀ ℝ) : P1L61_E Q (!d) (P1L61_col Q (!d) a) (P1L61_col Q (!d) b) = P1L61_E Q d a b := by
  unfold P1L61_E
  rw [bf_grp, L_col]

theorem E_first {d : Bool} {j : Q.B} (hj : Q.chi.colour j ≠ d) (b : Q.B →₀ ℝ) : P1L61_E Q d b (simpleRoot j) = b j / 2 := by
  unfold P1L61_E
  rw [← bf_col, L_simple, ite_eq_right hj, col_other Q hj]

theorem E_second {d : Bool} {i : Q.B} (hi : Q.chi.colour i = d) (b : Q.B →₀ ℝ) : P1L61_E Q d (simpleRoot i) b = b i / 2 := by
  unfold P1L61_E
  rw [← bf_col, col_simple Q hi, neg_bf, L_pair, ite_eq_left hi, neg_neg]

theorem ne_iff {d e : Bool} : e ≠ d ↔ e = !d := by cases d <;> cases e <;> simp

theorem E_first' {d : Bool} {j : Q.B} (hj : Q.chi.colour j ≠ d) (b : Q.B →₀ ℝ) : P1L61_E Q d (simpleRoot j) b = -(P1L61_col Q (!d) b j / 2) := by
  have hj' := ne_iff.1 hj
  rw [← E_col, col_simple Q hj', neg_E, E_second Q hj']

noncomputable def P1L61_gam (d : Bool) (a : Q.B →₀ ℝ) : Q.B →₀ ℝ := P1L61_col Q d (P1L61_col Q (!d) a)

theorem E_gam (d : Bool) (a b : Q.B →₀ ℝ) : P1L61_E Q d (P1L61_gam Q d b) a = -P1L61_E Q d a b := by
  unfold P1L61_E P1L61_gam
  rw [bf_grp, L_symm, ← neg_neg (P1L61_L Q d (P1L61_col Q (!d) b)), ← L_not, L_col, bf_neg]

theorem E_gam_gam (d : Bool) (a b : Q.B →₀ ℝ) : P1L61_E Q d (P1L61_gam Q d a) (P1L61_gam Q d b) = P1L61_E Q d a b := by
  rw [E_gam, E_gam, neg_neg]

theorem simple_pos (i : Q.B) : IsPosRoot Q (simpleRoot i) := ⟨⟨1, i, act_one Q.cs _⟩, fun j => by classical simp [simpleRoot, Finsupp.single_apply]; split <;> norm_num⟩

theorem simple_inj {i j : Q.B} (h : (simpleRoot i : Q.B →₀ ℝ) = simpleRoot j) : i = j :=
  Finsupp.single_left_injective one_ne_zero h

theorem simple_ne {i j : Q.B} (h : i ≠ j) : (simpleRoot i : Q.B →₀ ℝ) j = 0 := by simp [simpleRoot, h]

theorem not_both {r : Q.B →₀ ℝ} (h : IsPosRoot Q r) (h' : IsPosRoot Q (-r)) : False := by
  apply root_ne_zero Q h.1
  ext i
  exact le_antisymm (by simpa using h'.2 i) (h.2 i)

theorem root_grp {r : Q.B →₀ ℝ} (w : Q.G) (hr : r ∈ roots Q.cs) : grp Q w r ∈ roots Q.cs := geom_root Q w hr

theorem col_pos {d : Bool} {b : Q.B →₀ ℝ} (hb : IsPosRoot Q b) (h : ∀ j, Q.chi.colour j = d → b ≠ simpleRoot j) : IsPosRoot Q (P1L61_col Q d b) := by
  refine ⟨root_grp Q _ hb.1, ?_⟩
  by_contra hn
  obtain ⟨i, hi, he⟩ := product_cross Q d _ (fun i hi => (Finset.mem_filter.1 hi).2) _ b hb hn
  exact h i (Finset.mem_filter.1 hi).2 he

def P1L61_Lab (d : Bool) (x : (Q.B →₀ ℝ) × ℕ) : Prop :=
  (IsPosRoot Q x.1 ∧ 1 ≤ x.2 ∧ x.2 ≤ m) ∨ (x.2 = 0 ∧ ∃ i, Q.chi.colour i = d ∧ x.1 = simpleRoot i) ∨ (x.2 = m + 1 ∧ Fst Q d x.1)

def P1L61_Rel (d : Bool) (x y : (Q.B →₀ ℝ) × ℕ) : Prop :=
  (x.2 < y.2 → P1L61_E Q d x.1 y.1 = 0) ∧ (y.2 < x.2 → P1L61_E Q d y.1 x.1 = 0) ∧ (x.2 = y.2 → 0 ≤ P1L61_E Q d x.1 y.1 ∧ 0 ≤ P1L61_E Q d y.1 x.1)

theorem rel_symm {d : Bool} {x y : (Q.B →₀ ℝ) × ℕ} (h : P1L61_Rel Q d x y) : P1L61_Rel Q d y x :=
  ⟨h.2.1, h.1, fun he => (h.2.2 he.symm).symm⟩

theorem rel_comm {d : Bool} {x y : (Q.B →₀ ℝ) × ℕ} : P1L61_Rel Q d x y ↔ P1L61_Rel Q d y x := ⟨rel_symm Q, rel_symm Q⟩

theorem rel_signed {d : Bool} {x y : (Q.B →₀ ℝ) × ℕ} (h1 : P1L61_E Q d x.1 y.1 ≤ 0) (h2 : 0 ≤ P1L61_E Q d y.1 x.1) :
    P1L61_Rel Q d x y ↔ (x.2 ≤ y.2 → P1L61_E Q d x.1 y.1 = 0) ∧ (y.2 < x.2 → P1L61_E Q d y.1 x.1 = 0) := by
  unfold P1L61_Rel
  constructor
  · rintro ⟨a, b, c⟩
    refine ⟨fun h => ?_, b⟩
    rcases h.lt_or_eq with h | h
    · exact a h
    · exact le_antisymm h1 (c h).1
  · rintro ⟨a, b⟩
    exact ⟨fun h => a h.le, b, fun h => ⟨(a h.le).ge, h2⟩⟩

theorem lab_pos {d : Bool} {x : (Q.B →₀ ℝ) × ℕ} (h : P1L61_Lab Q m d x) : IsPosRoot Q x.1 := by
  rcases h with h | ⟨_, i, _, h⟩ | ⟨_, j, _, h⟩
  · exact h.1
  · rw [h]; exact simple_pos Q i
  · rw [h]; exact simple_pos Q j

theorem lab_le {d : Bool} {x : (Q.B →₀ ℝ) × ℕ} (h : P1L61_Lab Q m d x) : x.2 ≤ m + 1 := by
  rcases h with h | h | h <;> omega

theorem lab_cases {d : Bool} {x : (Q.B →₀ ℝ) × ℕ} (h : P1L61_Lab Q m d x) :
    (∃ i, Q.chi.colour i = d ∧ x = (simpleRoot i, 0)) ∨
    (∃ j c, Q.chi.colour j ≠ d ∧ 1 ≤ c ∧ c ≤ m + 1 ∧ x = (simpleRoot j, c)) ∨
    (∃ b c, IsPosRoot Q b ∧ ¬ Fst Q d b ∧ 1 ≤ c ∧ c ≤ m ∧ x = (b, c)) := by
  obtain ⟨a, k⟩ := x
  rcases h with ⟨h, h1, h2⟩ | ⟨h0, i, hi, h⟩ | ⟨h0, j, hj, h⟩ <;> dsimp only at *
  · by_cases hf : Fst Q d a
    · obtain ⟨j, hj, rfl⟩ := hf
      exact Or.inr (Or.inl ⟨j, k, hj, h1, by omega, rfl⟩)
    · exact Or.inr (Or.inr ⟨a, k, h, hf, h1, h2, rfl⟩)
  · subst h0 h
    exact Or.inl ⟨i, hi, rfl⟩
  · subst h0 h
    exact Or.inr (Or.inl ⟨j, _, hj, by omega, le_rfl, rfl⟩)

theorem ord_pos {d : Bool} {b : Q.B →₀ ℝ} (hb : IsPosRoot Q b) (h : ¬ Fst Q d b) : IsPosRoot Q (P1L61_col Q (!d) b) :=
  col_pos Q hb fun j hj he => h ⟨j, ne_iff.2 hj, he⟩

theorem rel_zero {d : Bool} {i : Q.B} (hi : Q.chi.colour i = d) {y : (Q.B →₀ ℝ) × ℕ} (hy : P1L61_Lab Q m d y) (hne : y ≠ (simpleRoot i, 0)) :
    P1L61_Rel Q d (simpleRoot i, 0) y ↔ y.1 i = 0 := by
  have e : P1L61_E Q d (simpleRoot i) y.1 = y.1 i / 2 := E_second Q hi _
  by_cases h0 : y.2 = 0
  · rcases hy with ⟨_, h, _⟩ | ⟨_, k, hk, h⟩ | ⟨h, _⟩
    · omega
    · have hki : k ≠ i := fun he => hne (Prod.ext (by rw [h, he]) h0)
      have hz : y.1 i = 0 := by rw [h]; exact simple_ne Q hki
      refine ⟨fun _ => hz, fun _ => ⟨fun hl => ?_, fun hl => ?_, fun _ => ?_⟩⟩
      · simp [h0] at hl
      · simp [h0] at hl
      · dsimp only
        rw [e, hz, h, E_second Q hk, simple_ne Q hki.symm]
        simp
    · omega
  · refine ⟨fun h => ?_, fun h => ⟨fun _ => ?_, fun hl => ?_, fun hl => ?_⟩⟩
    · have := h.1 (by dsimp only; omega)
      dsimp only at this
      linarith
    · dsimp only
      rw [e, h, zero_div]
    · simp at hl
    · exact (h0 hl.symm).elim

theorem rel_last {d : Bool} {j : Q.B} (hj : Q.chi.colour j ≠ d) {y : (Q.B →₀ ℝ) × ℕ} (hy : P1L61_Lab Q m d y) (hne : y ≠ (simpleRoot j, m + 1)) :
    P1L61_Rel Q d (simpleRoot j, m + 1) y ↔ y.1 j = 0 := by
  have e : P1L61_E Q d y.1 (simpleRoot j) = y.1 j / 2 := E_first Q hj _
  have hle := lab_le Q m hy
  by_cases h0 : y.2 = m + 1
  · rcases hy with ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨_, k, hk, h⟩
    · omega
    · omega
    · have hki : k ≠ j := fun he => hne (Prod.ext (by rw [h, he]) h0)
      have hz : y.1 j = 0 := by rw [h]; exact simple_ne Q hki
      refine ⟨fun _ => hz, fun _ => ⟨fun hl => ?_, fun hl => ?_, fun _ => ?_⟩⟩
      · simp [h0] at hl
      · simp [h0] at hl
      · dsimp only
        rw [e, hz, h, E_first Q hk, simple_ne Q hki.symm]
        simp
  · refine ⟨fun h => ?_, fun h => ⟨fun hl => ?_, fun _ => ?_, fun hl => ?_⟩⟩
    · have := h.2.1 (by dsimp only; omega)
      dsimp only at this
      linarith
    · dsimp only at hl
      omega
    · dsimp only
      rw [e, h, zero_div]
    · exact (h0 hl.symm).elim

theorem zero_lab {d : Bool} {i : Q.B} (hi : Q.chi.colour i = d) : P1L61_Lab Q m d (simpleRoot i, 0) := Or.inr (Or.inl ⟨rfl, i, hi, rfl⟩)

noncomputable def P1L61_Rc (d : Bool) (x : (Q.B →₀ ℝ) × ℕ) : (Q.B →₀ ℝ) × ℕ :=
  if x.2 < m ∨ (x.2 = m ∧ Fst Q d x.1) then (x.1, x.2 + 1)
  else if x.2 = m + 1 then (-P1L61_gam Q d x.1, 1)
  else if ∃ i, Q.chi.colour i = d ∧ P1L61_gam Q d x.1 = -simpleRoot i then (-P1L61_gam Q d x.1, 0)
  else (P1L61_gam Q d x.1, 1)

theorem gam_fst {d : Bool} {j : Q.B} (hj : Q.chi.colour j ≠ d) : -P1L61_gam Q d (simpleRoot j) = P1L61_col Q d (simpleRoot j) := by
  unfold P1L61_gam
  rw [col_simple Q (ne_iff.1 hj), map_neg, neg_neg]

theorem gam_fst_pos {d : Bool} {j : Q.B} (hj : Q.chi.colour j ≠ d) : IsPosRoot Q (-P1L61_gam Q d (simpleRoot j)) := by
  rw [gam_fst Q hj]
  exact col_pos Q (simple_pos Q j) fun i hi h => hj (simple_inj Q h ▸ hi)

theorem gam_ord {d : Bool} {b : Q.B →₀ ℝ} (hb : IsPosRoot Q b) (hf : ¬ Fst Q d b) :
    (∃ i, Q.chi.colour i = d ∧ P1L61_gam Q d b = -simpleRoot i) ∨ IsPosRoot Q (P1L61_gam Q d b) := by
  have hp := ord_pos Q hb hf
  by_cases h : ∃ i, Q.chi.colour i = d ∧ P1L61_col Q (!d) b = simpleRoot i
  · obtain ⟨i, hi, he⟩ := h
    refine Or.inl ⟨i, hi, ?_⟩
    unfold P1L61_gam
    rw [he, col_simple Q hi]
  · push Not at h
    exact Or.inr (col_pos Q hp h)

theorem gam_inj {d : Bool} {a b : Q.B →₀ ℝ} (h : P1L61_gam Q d a = P1L61_gam Q d b) : a = b := by
  unfold P1L61_gam at h
  have h1 : P1L61_col Q (!d) a = P1L61_col Q (!d) b := by rw [← col_col Q d (P1L61_col Q (!d) a), h, col_col]
  rw [← col_col Q (!d) a, h1, col_col]

theorem rc_cases {d : Bool} {x : (Q.B →₀ ℝ) × ℕ} (hx : P1L61_Lab Q m d x) :
    ((x.2 < m ∨ (x.2 = m ∧ Fst Q d x.1)) ∧ P1L61_Rc Q m d x = (x.1, x.2 + 1)) ∨
    (∃ j, Q.chi.colour j ≠ d ∧ x = (simpleRoot j, m + 1) ∧ P1L61_Rc Q m d x = (-P1L61_gam Q d (simpleRoot j), 1)) ∨
    (∃ b, IsPosRoot Q b ∧ ¬ Fst Q d b ∧ x = (b, m) ∧ ((∃ i, Q.chi.colour i = d ∧ P1L61_gam Q d b = -simpleRoot i ∧ P1L61_Rc Q m d x = (simpleRoot i, 0)) ∨
      (IsPosRoot Q (P1L61_gam Q d b) ∧ P1L61_Rc Q m d x = (P1L61_gam Q d b, 1)))) := by
  by_cases h : x.2 < m ∨ (x.2 = m ∧ Fst Q d x.1)
  · exact Or.inl ⟨h, ite_eq_left h⟩
  right
  have hR : P1L61_Rc Q m d x = if x.2 = m + 1 then (-P1L61_gam Q d x.1, 1) else if ∃ i, Q.chi.colour i = d ∧ P1L61_gam Q d x.1 = -simpleRoot i then (-P1L61_gam Q d x.1, 0)
      else (P1L61_gam Q d x.1, 1) := ite_eq_right h
  by_cases hm1 : x.2 = m + 1
  · left
    rcases hx with ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨_, j, hj, hj1⟩
    · omega
    · omega
    · refine ⟨j, hj, Prod.ext hj1 hm1, ?_⟩
      rw [hR, ite_eq_left hm1, hj1]
  · right
    push Not at h
    have hxm : x.2 = m := by have := lab_le Q m hx; omega
    have hb := lab_pos Q m hx
    have hf := h.2 hxm
    refine ⟨x.1, hb, hf, Prod.ext rfl hxm, ?_⟩
    rw [hR, ite_eq_right hm1]
    by_cases hi : ∃ i, Q.chi.colour i = d ∧ P1L61_gam Q d x.1 = -simpleRoot i
    · left
      obtain ⟨i, hi', he⟩ := hi
      refine ⟨i, hi', he, ?_⟩
      rw [ite_eq_left ⟨i, hi', he⟩, he, neg_neg]
    · right
      refine ⟨(gam_ord Q hb hf).resolve_left hi, ite_eq_right hi⟩

theorem rc_shift_last {d : Bool} {x : (Q.B →₀ ℝ) × ℕ} {j : Q.B} (hx : P1L61_Lab Q m d x) (hj : Q.chi.colour j ≠ d) (hxs : x.2 < m ∨ (x.2 = m ∧ Fst Q d x.1)) :
    P1L61_Rel Q d (simpleRoot j, m + 1) x ↔ P1L61_Rel Q d (-P1L61_gam Q d (simpleRoot j), 1) (x.1, x.2 + 1) := by
  rw [rel_last Q m hj hx (fun h => by rw [h] at hxs; dsimp only at hxs; omega)]
  have e : P1L61_E Q d (-P1L61_gam Q d (simpleRoot j)) x.1 = x.1 j / 2 := by rw [neg_E, E_gam, neg_neg, E_first Q hj]
  by_cases h0 : x.2 = 0
  · rcases hx with ⟨_, h, _⟩ | ⟨_, i, hi, hxi⟩ | ⟨h, _⟩
    · omega
    · have hz : x.1 j = 0 := by rw [hxi]; exact simple_ne Q fun he => hj (he ▸ hi)
      refine ⟨fun _ => ⟨fun h => ?_, fun h => ?_, fun _ => ⟨?_, ?_⟩⟩, fun _ => hz⟩
      · dsimp only at h; omega
      · dsimp only at h; omega
      · dsimp only
        rw [e, hz, zero_div]
      · dsimp only
        rw [hxi, E_second Q hi]
        have := (gam_fst_pos Q hj).2 i
        linarith
    · omega
  · constructor
    · intro hz
      refine ⟨fun _ => ?_, fun h => ?_, fun h => ?_⟩
      · dsimp only
        rw [e, hz, zero_div]
      · dsimp only at h; omega
      · dsimp only at h; omega
    · intro h
      have := h.1 (by dsimp only; omega)
      dsimp only at this
      linarith

theorem rc_shift_ord (hm : 1 ≤ m) {d : Bool} {x x' : (Q.B →₀ ℝ) × ℕ} {b : Q.B →₀ ℝ} (hx : P1L61_Lab Q m d x) (hb : IsPosRoot Q b) (hf : ¬ Fst Q d b)
    (hxs : x.2 < m ∨ (x.2 = m ∧ Fst Q d x.1))
    (hx' : (∃ i, Q.chi.colour i = d ∧ P1L61_gam Q d b = -simpleRoot i ∧ x' = (simpleRoot i, 0)) ∨ (IsPosRoot Q (P1L61_gam Q d b) ∧ x' = (P1L61_gam Q d b, 1))) :
    P1L61_Rel Q d x (b, m) ↔ P1L61_Rel Q d (x.1, x.2 + 1) x' := by
  have hz : P1L61_E Q d x'.1 x.1 = 0 ↔ P1L61_E Q d x.1 b = 0 := by
    rcases hx' with ⟨i, hi, he, rfl⟩ | ⟨_, rfl⟩
    · dsimp only
      rw [← neg_neg (simpleRoot i), ← he, neg_E, E_gam, neg_neg]
    · dsimp only
      rw [E_gam, neg_eq_zero]
  have hl1 : x'.2 ≤ 1 := by rcases hx' with ⟨i, hi, he, rfl⟩ | ⟨_, rfl⟩ <;> simp
  by_cases hlt : x'.2 < x.2 + 1
  · have hnew : P1L61_Rel Q d (x.1, x.2 + 1) x' ↔ P1L61_E Q d x'.1 x.1 = 0 := by
      constructor
      · exact fun h => h.2.1 hlt
      · exact fun h => ⟨fun h' => by dsimp only at h'; omega, fun _ => h, fun h' => by dsimp only at h'; omega⟩
    rw [hnew, hz]
    rcases hxs with h | ⟨h, j, hj, hxj⟩
    · constructor
      · exact fun h' => h'.1 h
      · exact fun h' => ⟨fun _ => h', fun h'' => by dsimp only at h''; omega, fun h'' => by dsimp only at h''; omega⟩
    · have e1 : P1L61_E Q d x.1 b = -(P1L61_col Q (!d) b j / 2) := by rw [hxj]; exact E_first' Q hj b
      have e2 : P1L61_E Q d b x.1 = b j / 2 := by rw [hxj]; exact E_first Q hj b
      have p1 := hb.2 j
      have p2 := (ord_pos Q hb hf).2 j
      rw [rel_signed Q (by dsimp only; linarith) (by dsimp only; linarith)]
      dsimp only
      exact ⟨fun h' => h'.1 h.le, fun h' => ⟨fun _ => h', fun h'' => by omega⟩⟩
  · have h0 : x.2 = 0 := by omega
    have h1 : x'.2 = 1 := by omega
    rcases hx' with ⟨i, hi, he, rfl⟩ | ⟨hg, rfl⟩
    · simp at h1
    rcases hx with ⟨_, h, _⟩ | ⟨_, i, hi, hxi⟩ | ⟨h, _⟩
    · omega
    · have hxe : x = (simpleRoot i, 0) := Prod.ext hxi h0
      subst hxe
      have e1 : P1L61_E Q d (simpleRoot i) b = b i / 2 := E_second Q hi b
      have e2 : P1L61_E Q d (P1L61_gam Q d b) (simpleRoot i) = -(b i / 2) := by rw [E_gam, e1]
      have e3 : P1L61_E Q d (simpleRoot i) (P1L61_gam Q d b) = P1L61_gam Q d b i / 2 := E_second Q hi _
      have p1 := hb.2 i
      have p2 := hg.2 i
      rw [rel_zero Q m hi (Or.inl ⟨hb, hm, le_rfl⟩) (fun h => by have := congrArg Prod.snd h; dsimp only at this; omega), rel_comm,
        rel_signed Q (by dsimp only; linarith) (by dsimp only; linarith)]
      dsimp only
      rw [e2]
      constructor
      · exact fun h => ⟨fun _ => by rw [h]; simp, fun h' => by omega⟩
      · intro h
        have := h.1 (by omega)
        linarith
    · omega

theorem rc_last_ord {d : Bool} {j : Q.B} {x' : (Q.B →₀ ℝ) × ℕ} {b : Q.B →₀ ℝ} (hm : 1 ≤ m) (hj : Q.chi.colour j ≠ d) (hb : IsPosRoot Q b) (hf : ¬ Fst Q d b)
    (hx' : (∃ i, Q.chi.colour i = d ∧ P1L61_gam Q d b = -simpleRoot i ∧ x' = (simpleRoot i, 0)) ∨ (IsPosRoot Q (P1L61_gam Q d b) ∧ x' = (P1L61_gam Q d b, 1))) :
    P1L61_Rel Q d (simpleRoot j, m + 1) (b, m) ↔ P1L61_Rel Q d (-P1L61_gam Q d (simpleRoot j), 1) x' := by
  rw [rel_last Q m hj (Or.inl ⟨hb, hm, le_rfl⟩) (fun h => by have := congrArg Prod.snd h; dsimp only at this; omega)]
  dsimp only
  have p1 := hb.2 j
  rcases hx' with ⟨i, hi, he, rfl⟩ | ⟨hg, rfl⟩
  · have e : P1L61_E Q d (simpleRoot i) (-P1L61_gam Q d (simpleRoot j)) = b j / 2 := by
      rw [← neg_neg (simpleRoot i), ← he, neg_E, E_neg, neg_neg, E_gam_gam, E_first Q hj]
    constructor
    · intro h
      refine ⟨fun h' => by dsimp only at h'; omega, fun _ => ?_, fun h' => by dsimp only at h'; omega⟩
      dsimp only
      rw [e, h, zero_div]
    · intro h
      have := h.2.1 (by dsimp only; omega)
      dsimp only at this
      linarith
  · have e1 : P1L61_E Q d (-P1L61_gam Q d (simpleRoot j)) (P1L61_gam Q d b) = P1L61_col Q (!d) b j / 2 := by
      rw [neg_E, E_gam_gam, E_first' Q hj, neg_neg]
    have e2 : P1L61_E Q d (P1L61_gam Q d b) (-P1L61_gam Q d (simpleRoot j)) = -(b j / 2) := by
      rw [E_neg, E_gam_gam, E_first Q hj]
    have p2 := (ord_pos Q hb hf).2 j
    rw [rel_comm, rel_signed Q (by dsimp only; linarith) (by dsimp only; linarith)]
    dsimp only
    rw [e2]
    constructor
    · exact fun h => ⟨fun _ => by rw [h]; simp, fun h' => by omega⟩
    · intro h
      have := h.1 le_rfl
      linarith

theorem rc_rel (hm : 1 ≤ m) {d : Bool} {x y : (Q.B →₀ ℝ) × ℕ} (hx : P1L61_Lab Q m d x) (hy : P1L61_Lab Q m d y) (hne : x ≠ y) :
    P1L61_Rel Q d x y ↔ P1L61_Rel Q d (P1L61_Rc Q m d x) (P1L61_Rc Q m d y) := by
  rcases rc_cases Q m hx with ⟨hxs, hxR⟩ | ⟨j, hj, hxe, hxR⟩ | ⟨b, hb, hf, hxe, hxR⟩ <;>
    rcases rc_cases Q m hy with ⟨hys, hyR⟩ | ⟨j', hj', hye, hyR⟩ | ⟨b', hb', hf', hye, hyR⟩
  · rw [hxR, hyR]
    unfold P1L61_Rel
    simp only [Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
  · rw [hxR, hyR, hye, rel_comm, rel_comm Q (y := (-P1L61_gam Q d (simpleRoot j'), 1))]
    exact rc_shift_last Q m hx hj' hxs
  · rw [hxR, hye]
    rw [hye] at hyR
    exact rc_shift_ord Q m hm hx hb' hf' hxs (by simpa using hyR)
  · rw [hxR, hyR, hxe]
    exact rc_shift_last Q m hy hj hys
  · rw [hxR, hyR, hxe, hye]
    have hjj : j ≠ j' := fun h => hne (by rw [hxe, hye, h])
    unfold P1L61_Rel
    simp only [lt_irrefl, false_imp_iff, true_imp_iff, true_and]
    rw [neg_E, neg_E, E_neg, E_neg, E_gam_gam, E_gam_gam, E_first Q hj', E_first Q hj]
    simp
  · rw [hxR, hxe, hye]
    rw [hye] at hyR
    exact rc_last_ord Q m hm hj hb' hf' (by simpa using hyR)
  · rw [hyR, hxe, rel_comm, rel_comm Q (y := (y.1, y.2 + 1))]
    rw [hxe] at hxR
    exact rc_shift_ord Q m hm hy hb hf hys (by simpa using hxR)
  · rw [hyR, hxe, hye, rel_comm, rel_comm Q (y := (-P1L61_gam Q d (simpleRoot j'), 1))]
    rw [hxe] at hxR
    exact rc_last_ord Q m hm hj' hb hf (by simpa using hxR)
  · have hbb : b ≠ b' := fun h => hne (by rw [hxe, hye, h])
    have mixed {a c : Q.B →₀ ℝ} {i : Q.B} (hi : Q.chi.colour i = d) (ha : P1L61_gam Q d a = -simpleRoot i) (hc : IsPosRoot Q c) (hg : IsPosRoot Q (P1L61_gam Q d c)) :
        P1L61_Rel Q d (a, m) (c, m) ↔ P1L61_Rel Q d (simpleRoot i, 0) (P1L61_gam Q d c, 1) := by
      have e1 : P1L61_E Q d a c = -(P1L61_gam Q d c i / 2) := by rw [← E_gam_gam, ha, neg_E, E_second Q hi]
      have e2 : P1L61_E Q d c a = c i / 2 := by rw [← E_gam_gam, ha, E_neg, E_gam, neg_neg, E_second Q hi]
      have p1 := hc.2 i
      have p2 := hg.2 i
      rw [rel_signed Q (by dsimp only; linarith) (by dsimp only; linarith)]
      dsimp only
      rw [e1]
      constructor
      · intro h
        have := h.1 le_rfl
        refine ⟨fun _ => ?_, fun h' => by dsimp only at h'; omega, fun h' => by dsimp only at h'; omega⟩
        dsimp only
        rw [E_second Q hi]
        linarith
      · intro h
        have := h.1 (by dsimp only; omega)
        dsimp only at this
        rw [E_second Q hi] at this
        exact ⟨fun _ => by linarith, fun h' => by omega⟩
    rcases hxR with ⟨i, hi, he, hxR⟩ | ⟨hg, hxR⟩ <;> rcases hyR with ⟨i', hi', he', hyR⟩ | ⟨hg', hyR⟩ <;> rw [hxR, hyR, hxe, hye]
    · have hii : i ≠ i' := fun h => hbb (gam_inj Q (he.trans (by rw [he', h])))
      unfold P1L61_Rel
      simp only [lt_irrefl, false_imp_iff, true_imp_iff, true_and]
      rw [← E_gam_gam Q d b b', ← E_gam_gam Q d b' b, he, he', neg_E, neg_E, E_neg, E_neg, neg_neg, neg_neg]
    · exact mixed hi he hb' hg'
    · rw [rel_comm, rel_comm Q (x := (P1L61_gam Q d b, 1))]
      exact mixed hi' he' hb hg
    · unfold P1L61_Rel
      simp only [lt_irrefl, false_imp_iff, true_imp_iff, true_and]
      rw [E_gam_gam, E_gam_gam]

def P1L61_Cod (a x : (Q.B →₀ ℝ) × ℕ) : Prop :=
  (IsPosRoot Q a.1 ∧ 1 ≤ a.2 ∧ a.2 ≤ m ∧ x = a) ∨ (∃ i, Q.chi.colour i = true ∧ a = (-simpleRoot i, 1) ∧ x = (simpleRoot i, 0)) ∨
    (∃ j, Q.chi.colour j ≠ true ∧ a = (-simpleRoot j, 1) ∧ x = (simpleRoot j, m + 1))

theorem cod_lab {a x : (Q.B →₀ ℝ) × ℕ} (h : P1L61_Cod Q m a x) : P1L61_Lab Q m true x := by
  rcases h with ⟨h1, h2, h3, rfl⟩ | ⟨i, hi, _, rfl⟩ | ⟨j, hj, _, rfl⟩
  · exact Or.inl ⟨h1, h2, h3⟩
  · exact zero_lab Q m hi
  · exact Or.inr (Or.inr ⟨rfl, j, hj, rfl⟩)

theorem neg_not_pos (i : Q.B) : ¬ IsPosRoot Q (-simpleRoot i) := fun h => not_both Q (simple_pos Q i) h

theorem cod_code {a x : (Q.B →₀ ℝ) × ℕ} (h : P1L61_Cod Q m a x) : code Q m a = x := by
  unfold code
  rcases h with ⟨h1, h2, h3, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
  · rw [ite_eq_right, ite_eq_right]
    · rintro ⟨i, hi⟩
      exact neg_not_pos Q i (hi ▸ h1)
    · rintro ⟨i, _, hi⟩
      exact neg_not_pos Q i (hi ▸ h1)
  · rw [ite_eq_left ⟨i, hi, rfl⟩, neg_neg]
  · rw [ite_eq_right, ite_eq_left ⟨j, rfl⟩, neg_neg]
    rintro ⟨i, hi, he⟩
    exact hj (simple_inj Q (neg_injective he) ▸ hi)

theorem cod_icode {a x : (Q.B →₀ ℝ) × ℕ} (h : P1L61_Cod Q m a x) : icode Q m x = a := by
  unfold icode
  rcases h with ⟨h1, h2, h3, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
  · exact ite_eq_left ⟨h2, h3⟩
  · exact ite_eq_right (by simp)
  · exact ite_eq_right (by simp)

theorem cod_inj {a b x : (Q.B →₀ ℝ) × ℕ} (h : P1L61_Cod Q m a x) (h' : P1L61_Cod Q m b x) : a = b := by rw [← cod_icode Q m h, cod_icode Q m h']

theorem mem_labels (hm : 1 ≤ m) {a : (Q.B →₀ ℝ) × ℕ} : a ∈ labelsM Q.cs m ↔ P1L61_Cod Q m a (code Q m a) := by
  unfold labelsM
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, mem_aPos]
  constructor
  · rintro ⟨⟨h | ⟨i, hi⟩, h1, h2⟩, h3⟩
    · have hc : P1L61_Cod Q m a a := Or.inl ⟨h, h1, h2, rfl⟩
      rwa [cod_code Q m hc]
    · have hk : a.2 = 1 := h3.resolve_left fun h => neg_not_pos Q i (hi ▸ h)
      have ha : a = (-simpleRoot i, 1) := Prod.ext hi hk
      by_cases hc : Q.chi.colour i = true
      · have hc : P1L61_Cod Q m a (simpleRoot i, 0) := Or.inr (Or.inl ⟨i, hc, ha, rfl⟩)
        rwa [cod_code Q m hc]
      · have hc : P1L61_Cod Q m a (simpleRoot i, m + 1) := Or.inr (Or.inr ⟨i, hc, ha, rfl⟩)
        rwa [cod_code Q m hc]
  · rintro (⟨h1, h2, h3, _⟩ | ⟨i, hi, ha, _⟩ | ⟨j, hj, ha, _⟩)
    · exact ⟨⟨Or.inl h1, h2, h3⟩, Or.inl h1⟩
    · rw [ha]
      exact ⟨⟨Or.inr ⟨i, rfl⟩, le_rfl, hm⟩, Or.inr rfl⟩
    · rw [ha]
      exact ⟨⟨Or.inr ⟨j, rfl⟩, le_rfl, hm⟩, Or.inr rfl⟩

theorem rphi_gam (a : Q.B →₀ ℝ) (h1 : ¬ ∃ i, Q.chi.colour i = false ∧ a = simpleRoot i) (h2 : ¬ ∃ i, Q.chi.colour i = true ∧ a = -simpleRoot i) :
    Rphi Q.chi a = P1L61_gam Q true a := by
  unfold Rphi
  rw [ite_eq_right h1, ite_eq_right h2]
  exact group_mul Q _ _ a

theorem cod_rot (hm : 1 ≤ m) {a x : (Q.B →₀ ℝ) × ℕ} (h : P1L61_Cod Q m a x) : P1L61_Cod Q m (rotM Q.chi m a) (P1L61_Rc Q m true x) := by
  rcases h with ⟨h1, h2, h3, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
  · by_cases hlt : x.2 < m
    · have e1 : rotM Q.chi m x = (x.1, x.2 + 1) := ite_eq_left ⟨h1, hlt⟩
      have e2 : P1L61_Rc Q m true x = (x.1, x.2 + 1) := ite_eq_left (Or.inl hlt)
      rw [e1, e2]
      exact Or.inl ⟨h1, by dsimp only; omega, by dsimp only; omega, rfl⟩
    · have e1 : rotM Q.chi m x = (Rphi Q.chi x.1, 1) := ite_eq_right fun h => hlt h.2
      have hxm : x.2 = m := by omega
      rw [e1]
      by_cases hf : Fst Q true x.1
      · have e2 : P1L61_Rc Q m true x = (x.1, x.2 + 1) := ite_eq_left (Or.inr ⟨hxm, hf⟩)
        obtain ⟨j, hj, he⟩ := hf
        have e3 : Rphi Q.chi x.1 = -x.1 := ite_eq_left ⟨j, by simpa using hj, he⟩
        rw [e2, e3, hxm, he]
        exact Or.inr (Or.inr ⟨j, hj, rfl, rfl⟩)
      · have e3 : Rphi Q.chi x.1 = P1L61_gam Q true x.1 := rphi_gam Q _ (by
          rintro ⟨i, hi, he⟩
          exact hf ⟨i, by simp [hi], he⟩) (by
          rintro ⟨i, _, he⟩
          exact neg_not_pos Q i (he ▸ h1))
        rw [e3]
        rcases rc_cases Q m (d := true) (x := x) (Or.inl ⟨h1, h2, h3⟩) with ⟨h, _⟩ | ⟨j, _, hxe, _⟩ | ⟨b, hb, _, hxe, ⟨i, hi, he, hR⟩ | ⟨hg, hR⟩⟩
        · rcases h with h | h
          · exact (hlt h).elim
          · exact (hf h.2).elim
        · rw [hxe] at hxm
          simp at hxm
        · rw [hR]
          rw [hxe]
          dsimp only
          rw [he]
          exact Or.inr (Or.inl ⟨i, hi, rfl, rfl⟩)
        · rw [hR]
          rw [hxe]
          exact Or.inl ⟨hg, le_rfl, hm, rfl⟩
  · have e1 : rotM Q.chi m (-simpleRoot i, 1) = (Rphi Q.chi (-simpleRoot i), 1) := ite_eq_right fun h => neg_not_pos Q i h.1
    have e2 : P1L61_Rc Q m true (simpleRoot i, 0) = (simpleRoot i, 1) := ite_eq_left (Or.inl hm)
    have e3 : Rphi Q.chi (-simpleRoot i) = simpleRoot i := by
      unfold Rphi
      rw [ite_eq_right, ite_eq_left ⟨i, hi, rfl⟩, neg_neg]
      rintro ⟨k, _, he⟩
      exact neg_not_pos Q i (he ▸ simple_pos Q k)
    rw [e1, e2, e3]
    exact Or.inl ⟨simple_pos Q i, le_rfl, hm, rfl⟩
  · have e1 : rotM Q.chi m (-simpleRoot j, 1) = (Rphi Q.chi (-simpleRoot j), 1) := ite_eq_right fun h => neg_not_pos Q j h.1
    have e2 : P1L61_Rc Q m true (simpleRoot j, m + 1) = (-P1L61_gam Q true (simpleRoot j), 1) := by
      unfold P1L61_Rc
      rw [ite_eq_right (by dsimp only; omega), ite_eq_left rfl]
    have e3 : Rphi Q.chi (-simpleRoot j) = -P1L61_gam Q true (simpleRoot j) := by
      rw [rphi_gam]
      · unfold P1L61_gam
        rw [map_neg, map_neg]
      · rintro ⟨k, _, he⟩
        exact neg_not_pos Q j (he ▸ simple_pos Q k)
      · rintro ⟨k, hk, he⟩
        exact hj (simple_inj Q (neg_injective he) ▸ hk)
    rw [e1, e2, e3]
    exact Or.inl ⟨gam_fst_pos Q hj, le_rfl, hm, rfl⟩

theorem cod_root {a x : (Q.B →₀ ℝ) × ℕ} (h : P1L61_Cod Q m a x) (i : Q.B) : a.1 i = 0 ↔ x.1 i = 0 := by
  rcases h with ⟨h1, h2, h3, rfl⟩ | ⟨k, hk, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
  · rfl
  · simp
  · simp

theorem cod_neg {i : Q.B} {x : (Q.B →₀ ℝ) × ℕ} (h : P1L61_Cod Q m (-simpleRoot i, 1) x) :
    (Q.chi.colour i = true ∧ x = (simpleRoot i, 0)) ∨ (Q.chi.colour i ≠ true ∧ x = (simpleRoot i, m + 1)) := by
  rcases h with ⟨h1, _⟩ | ⟨k, hk, he, rfl⟩ | ⟨k, hk, he, rfl⟩
  · exact (neg_not_pos Q i h1).elim
  · obtain rfl := simple_inj Q (neg_injective (congrArg Prod.fst he))
    exact Or.inl ⟨hk, rfl⟩
  · obtain rfl := simple_inj Q (neg_injective (congrArg Prod.fst he))
    exact Or.inr ⟨hk, rfl⟩

theorem compat_rel (hm : 1 ≤ m) {a b x y : (Q.B →₀ ℝ) × ℕ} (ha : P1L61_Cod Q m a x) (hb : P1L61_Cod Q m b y) (hne : a ≠ b) : CompatM Q.chi m a b → P1L61_Rel Q true x y := by
  have it (n : ℕ) : P1L61_Cod Q m ((rotM Q.chi m)^[n] a) ((P1L61_Rc Q m true)^[n] x) ∧ P1L61_Cod Q m ((rotM Q.chi m)^[n] b) ((P1L61_Rc Q m true)^[n] y) ∧
      ((rotM Q.chi m)^[n] a ≠ (rotM Q.chi m)^[n] b → (P1L61_Rel Q true x y ↔ P1L61_Rel Q true ((P1L61_Rc Q m true)^[n] x) ((P1L61_Rc Q m true)^[n] y))) := by
    induction n with
    | zero => exact ⟨ha, hb, fun _ => Iff.rfl⟩
    | succ n ih =>
      obtain ⟨h1, h2, h4⟩ := ih
      simp only [Function.iterate_succ_apply']
      refine ⟨cod_rot Q m hm h1, cod_rot Q m hm h2, ?_⟩
      intro hnew
      have h3 := fun h => hnew (congrArg (rotM Q.chi m) h)
      apply (h4 h3).trans
      exact rc_rel Q m hm (cod_lab Q m h1) (cod_lab Q m h2) fun h => h3 (cod_inj Q m h1 (h ▸ h2))
  have crit (n : ℕ) (i : Q.B) (hn : (rotM Q.chi m)^[n] a = (-simpleRoot i, 1)) (hz : ((rotM Q.chi m)^[n] b).1 i = 0) : P1L61_Rel Q true x y := by
    obtain ⟨h1, h2, h4⟩ := it n
    have h3 : (rotM Q.chi m)^[n] a ≠ (rotM Q.chi m)^[n] b := by
      intro he
      rw [← he, hn] at hz
      simpa [simpleRoot] using hz
    rw [h4 h3]
    rw [cod_root Q m h2] at hz
    have hd : (P1L61_Rc Q m true)^[n] y ≠ (P1L61_Rc Q m true)^[n] x := fun h => h3 (cod_inj Q m h1 (h ▸ h2))
    have h1' := h1
    rw [hn] at h1'
    rcases cod_neg Q m h1' with ⟨hi, he⟩ | ⟨hi, he⟩
    · rw [he] at hd ⊢
      exact (rel_zero Q m hi (cod_lab Q m h2) hd).2 hz
    · rw [he] at hd ⊢
      exact (rel_last Q m hi (cod_lab Q m h2) hd).2 hz
  rintro ⟨n, i, hn, hz⟩
  exact crit n i hn hz

/-- Colour acting at step `n`, starting with `d`. -/
def side (d : Bool) (n : ℕ) := if n % 2 = 0 then d else !d

theorem side_succ (d : Bool) (n : ℕ) : side d (n+1) = !side d n := by
  by_cases he : n % 2 = 0
  · simp [side, he, show (n+1)%2 = 1 by omega]
  · simp [side, he, show (n+1)%2 = 0 by omega]

noncomputable def walk (d : Bool) (v : Q.B →₀ ℝ) : ℕ → Q.B →₀ ℝ
  | 0 => v
  | n+1 => P1L61_col Q (side d n) (walk d v n)

theorem walk_shift (d : Bool) (v : Q.B →₀ ℝ) (n : ℕ) :
    walk Q d v (n+1) = walk Q (!d) (P1L61_col Q d v) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hs : side d (n+1) = side (!d) n := by rw [side_succ]; simp [side]; split <;> simp
    exact (congrArg₂ (fun t x => P1L61_col Q t x) hs ih)

theorem walk_word (d : Bool) (v : Q.B →₀ ℝ) (n : ℕ) :
    grp Q (altProd (Q.chi.prod d) (Q.chi.prod (!d)) n) (walk Q d v n) = v := by
  induction n generalizing d v with
  | zero => exact act_one Q.cs v
  | succ n ih =>
    rw [walk_shift, altProd, group_mul]
    have h := ih (!d) (P1L61_col Q d v)
    rw [Bool.not_not] at h
    rw [h]; exact col_col Q d v

private noncomputable abbrev twoStep (d : Bool) : Q.G := Q.chi.prod (!d) * Q.chi.prod d

theorem twoStep_order (d : Bool) : orderOf (twoStep Q d) = Q.chi.order := by
  cases d
  · rfl
  · exact SemiconjBy.orderOf_eq (Q.chi.prod true) (by simp [twoStep, SemiconjBy, mul_assoc])

theorem walk_even (d : Bool) (v : Q.B →₀ ℝ) (n : ℕ) : walk Q d v (2*n) = grp Q (twoStep Q d ^ n) v := by
  induction n with
  | zero => simp [walk, grp, act_one]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, walk, walk, ih, pow_succ', group_mul]
    simp [side, twoStep, group_mul, P1L61_col]

theorem walk_period (d : Bool) (v : Q.B →₀ ℝ) : walk Q d v (2*Q.chi.order) = v := by
  rw [walk_even, ← twoStep_order Q d, pow_orderOf_eq_one, grp, act_one]

private theorem walk_not_nonneg (d : Bool) (v : Q.B →₀ ℝ) (hv : IsPosRoot Q v) :
    ∃ n, ¬ IsNonneg (walk Q d v n) := by
  let g := twoStep Q d
  have hu : ∃ u, v = u - grp Q g u := by
    cases d
    · refine ⟨P1L61_col Q false (lam Q v), ?_⟩
      change v = _ - grp Q (Q.chi.prod true * Q.chi.prod false) _
      rw [group_mul, show grp Q (Q.chi.prod false) (P1L61_col Q false (lam Q v)) = lam Q v from col_col Q false _]
      exact (colour_difference Q.cs Q.chi v).symm
    · refine ⟨-(P1L61_col Q true (lam Q v)), ?_⟩
      change v = _ - grp Q (Q.chi.prod false * Q.chi.prod true) _
      rw [map_neg, group_mul, show grp Q (Q.chi.prod true) (P1L61_col Q true (lam Q v)) = lam Q v from col_col Q true _, neg_sub_neg]
      exact (colour_difference Q.cs Q.chi v).symm
  obtain ⟨u, hu⟩ := hu
  have hsum (k : ℕ) : ∑ t ∈ Finset.range k, grp Q (g^t) v = u - grp Q (g^k) u := by
    induction k with
    | zero => simp [grp, act_one]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hu, map_sub, ← group_mul, ← pow_succ]; abel
  have hz := hsum Q.chi.order
  rw [← twoStep_order Q d, show g ^ orderOf (twoStep Q d) = 1 from pow_orderOf_eq_one g, grp, act_one, sub_self] at hz
  by_contra hn
  have hp (t : ℕ) : IsNonneg (grp Q (g^t) v) := by
    rw [← walk_even]; exact Classical.byContradiction fun h => hn ⟨_, h⟩
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h; exact root_ne_zero Q hv.1 (Finsupp.ext h)
  have hi' : 0 < grp Q (g^0) v i := by simpa [grp, act_one] using lt_of_le_of_ne (hv.2 i) hi.symm
  have h0 : 0 < Q.chi.order := orderOf_pos _
  have hpos : 0 < ∑ t ∈ Finset.range Q.chi.order, grp Q (g^t) v i :=
    Finset.sum_pos' (fun t _ => hp t i) ⟨0, Finset.mem_range.mpr h0, hi'⟩
  have he := congrArg (Finsupp.lapply i : (Q.B →₀ ℝ) →ₗ[ℝ] ℝ) hz
  simp only [map_sum, map_zero, Finsupp.lapply_apply, twoStep_order] at he
  exact (ne_of_gt hpos) he

theorem walk_root (d : Bool) (v : Q.B →₀ ℝ) (hv : v ∈ roots Q.cs) (n : ℕ) :
    walk Q d v n ∈ roots Q.cs := by
  induction n with
  | zero => exact hv
  | succ n ih => exact geom_root Q _ ih

/-- The first boundary is at most half a period away. At a boundary the simple root
changes sign, so the following walk retraces the preceding positive roots with opposite sign. -/
theorem first_boundary (d : Bool) (v : Q.B →₀ ℝ) (hv : IsPosRoot Q v) :
    ∃ k, k < Q.chi.order ∧ (∀ t ≤ k, IsPosRoot Q (walk Q d v t)) ∧
      (∃ i, Q.chi.colour i = side d k ∧ walk Q d v k = simpleRoot i) ∧
      (∀ t < k, ¬ ∃ i, Q.chi.colour i = side d t ∧ walk Q d v t = simpleRoot i) := by
  let bad := walk_not_nonneg Q d v hv
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find bad ≠ 0 by
    intro h; have he := Nat.find_spec bad; rw [h] at he; exact he hv.2)
  have neg : ¬ IsNonneg (walk Q d v (k+1)) := by
    have hn : ¬ IsNonneg (walk Q d v (Nat.find bad)) := Nat.find_spec bad
    rw [hk] at hn
    exact hn
  have pos (t : ℕ) (ht : t ≤ k) : IsPosRoot Q (walk Q d v t) :=
    ⟨walk_root Q d v hv.1 t, Classical.byContradiction fun hbad =>
      (Nat.find_min bad (show t < Nat.find bad by omega)) hbad⟩
  obtain ⟨i, hi, hroot⟩ : ∃ i, Q.chi.colour i = side d k ∧ walk Q d v k = simpleRoot i := by
    by_contra! hn
    exact neg (col_pos Q (pos k le_rfl) hn).2
  have first (t : ℕ) (ht : t < k) : ¬ ∃ j, Q.chi.colour j = side d t ∧ walk Q d v t = simpleRoot j := by
    rintro ⟨j,hj,he⟩
    have h := pos (t+1) (by omega)
    rw [walk, he, col_simple Q hj] at h
    exact neg_not_pos Q j h
  have back (j : ℕ) (hj : j ≤ k) : walk Q d v (k+1+j) = -walk Q d v (k-j) := by
    induction j with
    | zero => simp only [Nat.add_zero, Nat.sub_zero, walk, hroot, col_simple Q hi]
    | succ j ih =>
      have hpred : k-j = (k-(j+1))+1 := by omega
      have hs : side d (k+1+j) = side d (k-(j+1)) := by
        unfold side; rw [show (k+1+j)%2 = (k-(j+1))%2 by omega]
      rw [show k+1+(j+1) = (k+1+j)+1 by omega, walk, ih (by omega), hpred, walk, hs, map_neg, col_col]
  refine ⟨k, ?_, pos, ⟨i,hi,hroot⟩, first⟩
  by_contra! hle
  have hperiod := walk_period Q d v
  have hklt : k < 2*Q.chi.order := by
    by_contra! h
    have hpw : walk Q d v (k+1) = walk Q d v (k+1-2*Q.chi.order) := by
      have loop (t : ℕ) : walk Q d v (2*Q.chi.order+t) = walk Q d v t := by
        induction t with
        | zero => exact hperiod
        | succ t ih =>
          have hs : side d (2*Q.chi.order+t) = side d t := by simp [side]
          exact congrArg₂ (fun e z => P1L61_col Q e z) hs ih
      have e := loop (k+1-2*Q.chi.order)
      rwa [show 2*Q.chi.order+(k+1-2*Q.chi.order) = k+1 by omega] at e
    have hpos : 0 < Q.chi.order := orderOf_pos _
    exact neg (hpw ▸ (pos _ (by omega)).2)
  let j := 2*Q.chi.order-(k+1)
  have hj : j ≤ k := by dsimp [j]; omega
  have hb := back j hj
  rw [show k+1+j = 2*Q.chi.order by dsimp [j]; omega, hperiod] at hb
  exact not_both Q (pos (k-j) (Nat.sub_le ..)) (hb ▸ hv)

end Coded

namespace P1MKB

open F1 F16 FUSS P1OF
open P1F1 (swapC)

section Bridge

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- (filter membership, any decidability instance) -/
theorem mem_filter_any' {α : Type*} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {x : α} :
    x ∈ @Finset.filter α p inst s ↔ x ∈ s ∧ p x := @Finset.mem_filter α p inst s x

theorem swap_twice {cs : CoxeterSystem M W} (χ : Bicolouring cs) : swapC (swapC χ) = χ := by
  cases χ
  simp [swapC]

/-- (the swapped colouring) its class products are those of the other colour. -/
theorem swapC_prod [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    (swapC χ).prod b = χ.prod (!b) := by
  unfold Bicolouring.prod
  refine Finset.noncommProd_congr ?_ (fun _ _ => rfl) _
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, swapC]
  cases h : χ.colour i <;> cases b <;> simp [h]

open Classical in

theorem RP_eq_Rphi_swap [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : RP χ = Rphi (swapC χ) := by
  funext x
  have h1 : (∃ i, (swapC χ).colour i = false ∧ x = simpleRoot i) ↔ (∃ j, χ.colour j = true ∧ x = simpleRoot j) := by
    simp [swapC]
  have h2 : (∃ i, (swapC χ).colour i = true ∧ x = -simpleRoot i) ↔ (∃ i, χ.colour i = false ∧ x = -simpleRoot i) := by
    simp [swapC]
  unfold RP Rphi
  rw [swapC_prod, swapC_prod]
  by_cases a : ∃ j, χ.colour j = true ∧ x = simpleRoot j
  · rw [if_pos a, if_pos (h1.2 a)]
  · rw [if_neg a, if_neg (fun h => a (h1.1 h))]
    by_cases b : ∃ i, χ.colour i = false ∧ x = -simpleRoot i
    · rw [if_pos b, if_pos (h2.2 b)]
    · rw [if_neg b, if_neg (fun h => b (h2.1 h))]
      rfl

theorem rotP_eq_rotM_swap [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) :
    rotP χ m = rotM (swapC χ) m := by
  funext a
  unfold rotP rotM
  rw [RP_eq_Rphi_swap]

theorem gammaP_eq_gammaM_swap [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) :
    gammaP χ m = gammaM (swapC χ) m := by
  have h : CompatP χ m = CompatM (swapC χ) m := by
    funext a b
    unfold CompatP CompatM
    rw [rotP_eq_rotM_swap]
  ext f
  unfold gammaP gammaM
  rw [mem_filter_any', mem_filter_any', h]

end Bridge

end P1MKB

namespace Coded

open F18 P1OF FUSS Classical
open HXFUSS (sg Fst code icode)
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

variable (Q : CoxFactor)

private abbrev paperCol := P1F1.swapC Q.chi

theorem paper_order : (paperCol Q).order = Q.chi.order := by
  unfold Bicolouring.order
  rw [paperCol, P1MKB.swapC_prod, P1MKB.swapC_prod]
  exact twoStep_order Q true

private theorem slice_iff (v : Q.B →₀ ℝ) (k : ℕ) :
    InSlice (paperCol Q) (k+1) v ↔
    k < Q.chi.order ∧ ∃ i, Q.chi.colour i = side false k ∧ walk Q false v k = simpleRoot i := by
  have hbool (i : Q.B) :
      (paperCol Q).colour i = decide ((k+1)%2 = 1) ↔ Q.chi.colour i = side false k := by
    change (!Q.chi.colour i) = _ ↔ _
    by_cases hk : k%2=0
    · simp [side, hk, show (k+1)%2 = 1 by omega]
    · simp [side, hk, show (k+1)%2 = 0 by omega]
  let w := altProd (Q.chi.prod false) (Q.chi.prod true) k
  have hw : grp Q w (walk Q false v k) = v := walk_word Q false v k
  unfold InSlice
  rw [paper_order, Nat.succ_sub_one]
  change (_ ∧ _ ∧ ∃ i : Q.B, _ ∧ grp Q (altProd ((P1F1.swapC Q.chi).prod true)
    ((P1F1.swapC Q.chi).prod false) k) (simpleRoot i) = v) ↔ _
  rw [P1MKB.swapC_prod, P1MKB.swapC_prod]
  constructor
  · rintro ⟨_, h, i, hi, he⟩
    exact ⟨h, i, (hbool i).mp hi, grp_inj Q w (hw.trans he.symm)⟩
  · rintro ⟨h, i, hi, he⟩
    exact ⟨by omega, h, i, (hbool i).mpr hi, he ▸ hw⟩

theorem slice_certificate {v : Q.B →₀ ℝ} (hv : IsPosRoot Q v) :
    ∃ k, sliceOf (paperCol Q) v = k+1 ∧ k < Q.chi.order ∧ (∀ t ≤ k, IsPosRoot Q (walk Q false v t)) ∧
      ∃ i, Q.chi.colour i = side false k ∧ walk Q false v k = simpleRoot i := by
  obtain ⟨k, hk, hp, hb, hmin⟩ := first_boundary Q false v hv
  have hs := (slice_iff Q v k).mpr ⟨hk, hb⟩
  have hm : InSlice (paperCol Q) (sliceOf (paperCol Q) v) v :=
    Nat.sInf_mem (s := {s | InSlice (paperCol Q) s v}) ⟨k+1, hs⟩
  refine ⟨k, le_antisymm (Nat.sInf_le (s := {s | InSlice (paperCol Q) s v}) hs) ?_, hk, hp, hb⟩
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm.1)
  rw [ht] at hm ⊢
  by_contra! hn
  exact hmin t (by omega) ((slice_iff Q v t).mp hm).2

theorem E_walk (d : Bool) (v w : Q.B →₀ ℝ) (n : ℕ) :
    P1L61_E Q (!(side d n)) (walk Q d v n) (walk Q d w n) = P1L61_E Q (!d) v w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walk, walk, side_succ, Bool.not_not]
    refine Eq.trans ?_ ih
    simpa only [Bool.not_not] using E_col Q (!(side d n)) (walk Q d v n) (walk Q d w n)

/-- For distinct positive roots in increasing slice order the forward pairing is nonpositive.
At the earlier root's first boundary, the other root is still positive. -/
theorem ordered_slice_nonpos {v w : Q.B →₀ ℝ} (hv : IsPosRoot Q v) (hw : IsPosRoot Q w)
    (hne : v ≠ w) (h : sliceOf (paperCol Q) v ≤ sliceOf (paperCol Q) w) : P1L61_E Q true v w ≤ 0 := by
  obtain ⟨k, hk, _, _, i, hi, he⟩ := slice_certificate Q hv
  obtain ⟨t, ht, _, hp, _⟩ := slice_certificate Q hw
  let d := side false k
  let y := walk Q false w k
  have hy : IsPosRoot Q y := hp k (by omega)
  have hne' : y ≠ simpleRoot i := by
    intro e
    apply hne
    have hvw := walk_word Q false v k
    have hww := walk_word Q false w k
    rw [he] at hvw
    change grp Q _ y = w at hww
    rw [e] at hww
    exact hvw.symm.trans hww
  have hcoord : 0 ≤ P1L61_col Q d y i := by
    by_cases hyf : ∃ j, Q.chi.colour j = d ∧ y = simpleRoot j
    · obtain ⟨j,hj,ej⟩ := hyf
      have hij : j ≠ i := fun e => hne' (e ▸ ej)
      rw [ej, col_simple Q hj]
      simp [simple_ne Q hij]
    · push Not at hyf
      exact (col_pos Q hy hyf).2 i
  have hE := E_walk Q false v w k
  change P1L61_E Q (!d) (walk Q false v k) y = P1L61_E Q true v w at hE
  have hnot : Q.chi.colour i ≠ !d := by
    have hi' : Q.chi.colour i = d := hi
    rw [hi']; cases d <;> decide
  rw [← hE, he, E_first' Q hnot, Bool.not_not]
  linarith

theorem paper_vector (a : Label Q.B) : P1L61.xv (paperCol Q) a = P1L61_col Q true (P1L61_L Q true a.1) := by
  have hswap (r : Q.B →₀ ℝ) : TWU.lamV (paperCol Q) r = -lam Q r := by
    simp only [lam, TWU.lamV, Finsupp.sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have h : TWU.epsCol (paperCol Q) i = -TWU.epsCol Q.chi i := by
      unfold TWU.epsCol
      change (if (!Q.chi.colour i) = true then _ else _) = _
      cases Q.chi.colour i <;> norm_num
    rw [h, mul_neg, neg_smul]
  unfold P1L61.xv lamL
  rw [hswap, paperCol, P1MKB.swapC_prod]
  simp [P1L61_L, sg, P1L61_col, grp]

private noncomputable def codePos (m : ℕ) (x : Label Q.B) : ℕ :=
  if x.2 = 0 then 0 else if x.2 = m+1 then m*Q.chi.order+1
    else sliceOf (paperCol Q) x.1 + (x.2-1)*Q.chi.order

private theorem pos_code {m : ℕ} {a x : Label Q.B} (ha : P1L61_Cod Q m a x) :
    pos (paperCol Q) m a = codePos Q m x := by
  rcases ha with ⟨h, hlo, hhi, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
  · have hn (i : Q.B) : x.1 ≠ -simpleRoot i := fun he => neg_not_pos Q i (he ▸ h)
    unfold pos codePos
    rw [ite_eq_right (by rintro ⟨i, _, hi⟩; exact hn i hi),
        ite_eq_right (by rintro ⟨i, _, hi⟩; exact hn i hi),
        ite_eq_right (by omega), ite_eq_right (by omega), paper_order]
  · have hi' : (paperCol Q).colour i = false := by change (!Q.chi.colour i) = false; simp [hi]
    unfold pos codePos
    rw [ite_eq_left ⟨i, hi', rfl⟩, ite_eq_left rfl]
  · have hj' : (paperCol Q).colour j = true := by change (!Q.chi.colour j) = true; simpa using hj
    unfold pos codePos
    rw [ite_eq_right (by
      rintro ⟨i, hi, e⟩
      have he : j = i := simple_inj Q (neg_injective e)
      rw [← he, hj'] at hi
      contradiction), ite_eq_left ⟨j,hj',rfl⟩, paper_order]
    simp

private theorem code_bounds {m : ℕ} {x : Label Q.B} (hx : P1L61_Lab Q m true x) :
    codePos Q m x ≤ x.2 * Q.chi.order ∧
      (0 < x.2 → (x.2-1)*Q.chi.order < codePos Q m x) := by
  obtain ⟨k, hk, hk', _⟩ := slice_certificate Q (lab_pos Q m hx)
  have hh : 0 < Q.chi.order := orderOf_pos _
  unfold codePos
  split
  · rename_i h; simp [h]
  split
  · rename_i h; rw [h, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]; omega
  · rename_i h; have hx1 : 0 < x.2 := by omega
    have he : x.2*Q.chi.order = (x.2-1)*Q.chi.order + Q.chi.order := by
      conv_lhs => rw [show x.2 = (x.2-1)+1 by omega, Nat.add_mul, Nat.one_mul]
    rw [he, hk]; omega

theorem pairing_of_rel {m : ℕ} {x y : Label Q.B} (hx : P1L61_Lab Q m true x) (hy : P1L61_Lab Q m true y)
    (hne : x ≠ y) (hrel : P1L61_Rel Q true x y) (hpos : codePos Q m x ≤ codePos Q m y) :
    P1L61_E Q true x.1 y.1 = 0 := by
  have hxB := code_bounds Q hx
  have hyB := code_bounds Q hy
  have hle : x.2 ≤ y.2 := by
    by_contra! hn
    have hu := Nat.mul_le_mul_right Q.chi.order (show y.2 ≤ x.2-1 by omega)
    have hl := hxB.2 (by omega)
    omega
  rcases hle.lt_or_eq with h | hc
  · exact hrel.1 h
  have hne' : x.1 ≠ y.1 := fun h => hne (Prod.ext h hc)
  by_cases h0 : x.2 = 0
  · obtain ⟨i,hi,he⟩ : ∃ i, Q.chi.colour i = true ∧ x.1 = simpleRoot i := by
      rcases hx with h | h | h <;> first | exact h.2 | omega
    obtain ⟨j,hj,hj'⟩ : ∃ j, Q.chi.colour j = true ∧ y.1 = simpleRoot j := by
      rcases hy with h | h | h <;> first | exact h.2 | omega
    have hij : j ≠ i := by intro e; exact hne' (he.trans (e ▸ hj').symm)
    rw [he, hj', E_second Q hi, simple_ne Q hij]; norm_num
  by_cases hlast : x.2 = m+1
  · obtain ⟨i,hi,he⟩ : ∃ i, Q.chi.colour i ≠ true ∧ x.1 = simpleRoot i := by
      rcases hx with h | h | h <;> first | exact h.2 | omega
    obtain ⟨j,hj,hj'⟩ : ∃ j, Q.chi.colour j ≠ true ∧ y.1 = simpleRoot j := by
      rcases hy with h | h | h <;> first | exact h.2 | omega
    have hij : i ≠ j := by intro e; exact hne' (he.trans (e ▸ hj').symm)
    rw [he, hj', E_first Q hj, simple_ne Q hij]; norm_num
  · have hs : sliceOf (paperCol Q) x.1 ≤ sliceOf (paperCol Q) y.1 := by
      simpa only [codePos, ← hc, ite_eq_right h0, ite_eq_right hlast, Nat.add_le_add_iff_right] using hpos
    exact le_antisymm (ordered_slice_nonpos Q (lab_pos Q m hx) (lab_pos Q m hy) hne' hs) ((hrel.2.2 hc).1)

private theorem cod_sign {m : ℕ} {a x : Label Q.B} (h : P1L61_Cod Q m a x) : a.1 = x.1 ∨ a.1 = -x.1 := by
  rcases h with ⟨_,_,_, rfl⟩ | ⟨_,_,rfl,rfl⟩ | ⟨_,_,rfl,rfl⟩ <;> simp

theorem earlier_pair {m : ℕ} (hm : 1 ≤ m) {a b : Label Q.B}
    (ha : a ∈ labelsM Q.cs m) (hb : b ∈ labelsM Q.cs m) (hne : a ≠ b)
    (hcomp : CompatP (paperCol Q) m a b) (hpos : pos (paperCol Q) m a ≤ pos (paperCol Q) m b) :
    form Q.M a.1 (P1L61.xv (paperCol Q) b) = 0 := by
  have hc : CompatM Q.chi m a b := by
    unfold CompatM
    unfold CompatP at hcomp
    rw [P1MKB.rotP_eq_rotM_swap, paperCol, P1MKB.swap_twice] at hcomp
    exact hcomp
  have hA := (mem_labels Q m hm).mp ha
  have hB := (mem_labels Q m hm).mp hb
  have hr := compat_rel Q m hm hA hB hne hc
  rw [pos_code Q hA, pos_code Q hB] at hpos
  have he := pairing_of_rel Q (cod_lab Q m hA) (cod_lab Q m hB)
    (fun e => hne (cod_inj Q m hA (e ▸ hB))) hr hpos
  rw [paper_vector Q b]
  change P1L61_E Q true a.1 b.1 = 0
  rcases cod_sign Q hA with h | h <;> rw [h] <;>
    rcases cod_sign Q hB with h' | h' <;> rw [h'] <;> simp only [neg_E, E_neg, he, neg_zero]

end Coded

theorem face_pairing [Fintype B] [DecidableEq B] [Finite W] (hir : IsIrreducible M)
    (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (ρ : Label B → ℕ)
    (ho : P1OF.IsLabOrd cs χ m ρ) {f : Finset (Label B)} (hf : f ∈ P1OF.gammaP χ m) :
    ∀ a ∈ f, ∀ b ∈ f, ρ a < ρ b → form M a.1 (P1L61.xv χ b) = 0 := by
  classical
  let Q := F18.CoxFactor.mk B M W cs (P1F1.swapC χ) hir
  have hχ : Coded.paperCol Q = χ := P1MKB.swap_twice χ
  intro a ha b hb hlt
  have hla := face_labels cs hf ha
  have hlb := face_labels cs hf hb
  have hab : a ≠ b := fun he => hlt.ne (congrArg ρ he)
  have hface := hf
  unfold P1OF.gammaP at hface
  rw [P1MKB.mem_filter_any'] at hface
  have hcomp : P1OF.CompatP χ m a b := hface.2 a ha b hb hab
  have hpos : P1OF.pos χ m a ≤ P1OF.pos χ m b := le_of_not_gt fun hh => (ho.2 b hlb a hla hh).asymm hlt
  rw [← hχ] at hcomp hpos ⊢
  exact Coded.earlier_pair Q hm hla hlb hab hcomp hpos

end HXP1L61Aux

theorem HXP1L61Aux.Coded.P1L61_col_bridge : @HXP1L61Aux.Coded.P1L61_col = @HXFUSS.col := rfl
theorem HXP1L61Aux.Coded.P1L61_gam_bridge : @HXP1L61Aux.Coded.P1L61_gam = @HXFUSS.gam := rfl
theorem HXP1L61Aux.Coded.P1L61_Rc_bridge : @HXP1L61Aux.Coded.P1L61_Rc = @HXFUSS.Rc := rfl
theorem HXP1L61Aux.Coded.P1L61_Lab_bridge : @HXP1L61Aux.Coded.P1L61_Lab = @HXFUSS.Lab := rfl
theorem HXP1L61Aux.Coded.P1L61_Cod_bridge : @HXP1L61Aux.Coded.P1L61_Cod = @HXFUSS.Cod := rfl

theorem P1L61.unitProof_P1L61 : P1L61.UNIT_P1L61 := by
  intro B W _ _ M _ _ cs hir χ m hm ρ ho f hf
  have hp := HXP1L61Aux.face_pairing cs hir χ m hm ρ ho hf
  exact ⟨HXP1L61Aux.fixed_of_ordered_pairing cs χ m ρ ho f hf hp, fun hC =>
    HXP1L61Aux.cluster_product_of_ordered_pairing cs χ m ρ ho f hC hp (HXP1L61Aux.faithful cs)⟩
