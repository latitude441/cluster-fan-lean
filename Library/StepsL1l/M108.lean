/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base001.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.DeriveFintype
public import Library.Base002.JoinLinks
public import Library.Base011.Main
public import Library.Base010.Glueing
public import Library.Base010.PureConn
public import Mathlib.Tactic
public import Library.StepsL1l.M007
public import Library.StepsL1l.M042
public import Library.StepsL1l.M107

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace DNM7MSB0Aux

open DNM1 DNM2 DNM4A DNM5 DNM7MS L40MS L40MSQ

set_option maxHeartbeats 1000000

set_option maxErrors 1000

@[simp] theorem stdSign_nil (p e : List ℕ) (i : Fin (rk p [] e)) :
    stdSign p [] e i = false := by
  simp [stdSign]

theorem stdRep_even (p e : List ℕ) : IsEven (stdRep p [] e) := by
  simp [IsEven, stdRep]

@[simp] theorem act_at_succ (p e : List ℕ) (X : Vec (rk p [] e)) (i : Fin (rk p [] e)) :
    spAct (stdRep p [] e) X (stdPerm p [] e i) = X i := by
  simp [spAct, stdRep]

theorem odd_rank {p e : List ℕ} (hp : ∀ x ∈ p, x % 2 = 1)
    (he : ∀ x ∈ e, x % 2 = 0 ∧ 0 < x) (ha : p.length % 2 = 1) : rk p [] e % 2 = 1 := by
  have h₁ := BASEMSAux.sum_parity p 1 hp
  have h₂ := BASEMSAux.sum_parity e 0 (fun x hx => (he x hx).1)
  simp at h₁ h₂
  simp only [rk,List.sum_nil,Nat.add_zero]
  omega

theorem no_T_vertex {p e : List ℕ} (hp : ∀ x ∈ p, x % 2 = 1)
    (he : ∀ x ∈ e, x % 2 = 0 ∧ 0 < x) (ha : p.length % 2 = 1)
    (B₀ : Fin 0 → Option Bool) (B : Fin e.length → Option Bool) :
    QVx.N (.T B₀ B) ∉ qverts p [] e := by
  have hr := odd_rank hp he ha
  have hs : lsize e B % 2 = 0 := by
    simpa using BASEMSAux.size_parity e 0 (fun x hx => (he x hx).1) B
  have h₀ : lsize [] B₀ = 0 := by simp [lsize]
  simp [qverts, isQVx, isVx, qv, levT, h₀] <;> omega

private def joinBlock (m : ℕ) (L : List ℕ) :
    (Fin m ⊕ Fin L.sum) ≃ Fin (m :: L).sum :=
  finSumFinEquiv.trans (finCongr List.sum_cons.symm)

theorem blockPerm_head (m : ℕ) (L : List ℕ) (i : Fin m) :
    blockPerm (m :: L) (joinBlock m L (.inl i)) =
      joinBlock m L (.inl (finRotate m i)) := by
  change (joinBlock m L) ((Equiv.sumCongr (finRotate m) (blockPerm L))
    (finSumFinEquiv.symm ((finCongr List.sum_cons.symm).symm ((joinBlock m L) (.inl i))))) = _
  simp only [joinBlock, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl]

theorem blockPerm_tail (m : ℕ) (L : List ℕ) (i : Fin L.sum) :
    blockPerm (m :: L) (joinBlock m L (.inr i)) =
      joinBlock m L (.inr (blockPerm L i)) := by
  change (joinBlock m L) ((Equiv.sumCongr (finRotate m) (blockPerm L))
    (finSumFinEquiv.symm ((finCongr List.sum_cons.symm).symm ((joinBlock m L) (.inr i))))) = _
  simp only [joinBlock, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr]

/-- Coordinate number inside one specified cycle of the block permutation. -/
def slot : (L : List ℕ) → (k : Fin L.length) → Fin (L.get k) → Fin L.sum
  | [], k => k.elim0
  | m :: L, ⟨0, _⟩ => fun j => joinBlock m L (.inl j)
  | m :: L, ⟨k+1, h⟩ => fun j => joinBlock m L (.inr (slot L ⟨k, by simpa using h⟩ j))

theorem slot_rotate (L : List ℕ) (k : Fin L.length) (i : Fin (L.get k)) :
    blockPerm L (slot L k i) = slot L k (finRotate _ i) := by
  induction L with
  | nil => exact k.elim0
  | cons m L ih =>
    obtain ⟨k,hk⟩ := k
    cases k with
    | zero => exact blockPerm_head _ _ _
    | succ k =>
      exact (blockPerm_tail m L _).trans
        (congrArg (fun j => joinBlock m L (.inr j)) (ih ⟨k,by simpa using hk⟩ i))

theorem slot_value (L : List ℕ) (k : Fin L.length) (i : Fin (L.get k)) :
    (slot L k i).val = (L.take k.val).sum + i.val := by
  induction L with
  | nil => exact k.elim0
  | cons m L ih =>
    obtain ⟨k,hk⟩ := k
    cases k with
    | zero => change i.val = 0 + i.val; omega
    | succ k =>
      change m + (slot L ⟨k, by simpa using hk⟩ i).val = (m + (L.take k).sum) + i.val
      rw [ih, Nat.add_assoc]

theorem slot_surj (L : List ℕ) (x : Fin L.sum) :
    ∃ k : Fin L.length, ∃ i : Fin (L.get k), slot L k i = x := by
  induction L with
  | nil => exact x.elim0
  | cons m L ih =>
    obtain ⟨v, rfl⟩ := (joinBlock m L).surjective x
    cases v with
    | inl i => exact ⟨0, i, rfl⟩
    | inr j =>
      obtain ⟨k, i, rfl⟩ := ih j
      exact ⟨k.succ, i, rfl⟩

private abbrev rowCast (p e : List ℕ) :
    Fin (rowLens p [] e).sum ≃ Fin (rk p [] e) :=
  finCongr (by simp [rowLens, rk, List.sum_append])

def rowSlot (p e : List ℕ) (k : Fin (rowLens p [] e).length)
    (j : Fin ((rowLens p [] e).get k)) : Fin (rk p [] e) :=
  rowCast p e (slot _ k j)

theorem rowSlot_rotate (p e : List ℕ) (k : Fin (rowLens p [] e).length)
    (i : Fin ((rowLens p [] e).get k)) :
    stdPerm p [] e (rowSlot p e k i) = rowSlot p e k (finRotate _ i) := by
  change ((rowCast p e).permCongr _) ((rowCast p e) _) = _
  simp [rowSlot, Equiv.permCongr_apply, slot_rotate]

theorem rowSlot_val (p e : List ℕ) (k : Fin (rowLens p [] e).length)
    (i : Fin ((rowLens p [] e).get k)) :
    (rowSlot p e k i).val = ((rowLens p [] e).take k.val).sum + i.val :=
  slot_value _ _ _

theorem rowSlot_surj (p e : List ℕ) (x : Fin (rk p [] e)) :
    ∃ k, ∃ j, rowSlot p e k j = x := by
  obtain ⟨y, rfl⟩ := (rowCast p e).surjective x
  obtain ⟨k, j, rfl⟩ := slot_surj _ y
  exact ⟨k, j, rfl⟩

theorem stable_iff_rotations (p e : List ℕ) (X : Vec (rk p [] e)) (s : ℤ) :
    spAct (stdRep p [] e) X = s • X ↔ ∀ k j,
      X (rowSlot p e k j) = s * X (rowSlot p e k (finRotate _ j)) := by
  constructor
  · intro h k j
    have eq := congrFun h (stdPerm p [] e (rowSlot p e k j))
    rw [act_at_succ] at eq
    simpa only [Pi.smul_apply, smul_eq_mul, rowSlot_rotate] using eq
  · intro h
    funext i
    obtain ⟨i, rfl⟩ := (stdPerm p [] e).surjective i
    obtain ⟨k, j, rfl⟩ := rowSlot_surj p e i
    rw [act_at_succ]
    simpa only [Pi.smul_apply, smul_eq_mul, rowSlot_rotate] using h k j

/-- A word transported with sign ±1 is determined by its first entry. -/
private theorem rotate_step {m : ℕ} (hm : 0 < m) (j : Fin m) :
    (finRotate m j).val = (j.val+1)%m := by
  cases m with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      obtain rfl : j = 0 := Fin.ext (by have := j.isLt; omega)
      decide
    | succ m => simp [finRotate_apply,Fin.val_add]

/-- A word transported with sign ±1 is determined by its first entry. -/
theorem rotation_word {m : ℕ} (hm : 0 < m) (X : Fin m → ℤ) (s : ℤ)
    (hs : s*s = 1) (h : ∀ j, X j = s * X (finRotate m j)) :
    ∀ j, X j = s ^ j.val * X ⟨0, hm⟩ := by
  have step (i : Fin m) : X (finRotate m i) = s * X i := by
    calc
      _ = (s*s) * X (finRotate m i) := by rw [hs, one_mul]
      _ = s * X i := by rw [mul_assoc, ← h i]
  rintro ⟨j, hj⟩
  induction j with
  | zero => simp
  | succ j ih =>
    let i : Fin m := ⟨j, by omega⟩
    have er : finRotate m i = ⟨j+1, hj⟩ := by
      exact Fin.ext ((rotate_step hm i).trans (Nat.mod_eq_of_lt hj))
    calc
      X ⟨j+1,hj⟩ = X (finRotate m i) := congrArg X er.symm
      _ = s * X i := step i
      _ = s^(j+1) * X ⟨0,hm⟩ := by
        rw [show X i = s^j * X ⟨0,hm⟩ from ih _,pow_succ',mul_assoc]

theorem odd_antistable_zero {m : ℕ} (hm : m % 2 = 1) (X : Fin m → ℤ)
    (h : ∀ j, X j = -1 * X (finRotate m j)) : ∀ j, X j = 0 := by
  have pos : 0 < m := by omega
  have form := rotation_word pos X (-1) (by decide) h
  let last : Fin m := ⟨m-1, by omega⟩
  have wrap : finRotate m last = ⟨0,pos⟩ := by
    cases m with
    | zero => omega
    | succ m => exact finRotate_last
  have pe : Even last.val := ⟨(m-1)/2, by dsimp [last]; omega⟩
  have eq := form last
  rw [pe.neg_one_pow, one_mul] at eq
  have last_eq := h last
  rw [wrap, eq] at last_eq
  have hz : X ⟨0,pos⟩ = 0 := by omega
  intro j
  rw [form j, hz, mul_zero]

theorem mem_atoms_iff {n : ℕ} {F : Fold} {w : SPerm n} {a : AtomC n} :
    a ∈ atomsC n F w ↔ a.val ∈ gAtoms n F w := by
  constructor
  · intro h
    obtain ⟨b,hb,eq⟩ := Finset.mem_map.mp h
    exact (congrArg AtomC.val eq) ▸ hb
  · intro h
    exact Finset.mem_map.mpr ⟨a.val,h,rfl⟩

theorem sum_slots (L : List ℕ) (f : Fin L.sum → ℕ) :
    ∑ i, f i = ∑ k, ∑ j, f (slot L k j) := by
  induction L with
  | nil =>
    change Fin 0 → ℕ at f
    change (∑ i : Fin 0, f i) = ∑ k : Fin 0, ∑ j, f (slot [] k j)
    simp
  | cons m L ih =>
    rw [← (joinBlock m L).sum_comp f, Fintype.sum_sum_type]
    change _ = ∑ k : Fin (L.length+1), ∑ j, f (slot (m::L) k j)
    rw [Fin.sum_univ_succ]
    exact congrArg (_ + ·) (ih (fun i => f (joinBlock m L (.inr i))))

theorem sum_rowSlots (p e : List ℕ) (f : Fin (rk p [] e) → ℕ) :
    ∑ i, f i = ∑ k, ∑ j, f (rowSlot p e k j) := by
  rw [← (rowCast p e).sum_comp f]
  exact sum_slots _ _

def assemble {α : Type*} : (L : List ℕ) → ((k : Fin L.length) → Fin (L.get k) → α) →
    Fin L.sum → α
  | [], _, i => i.elim0
  | m :: L, S, i => Sum.elim (S 0) (assemble L (fun k => S k.succ)) ((joinBlock m L).symm i)

theorem assemble_slot {α : Type*} (L : List ℕ) (S : (k : Fin L.length) → Fin (L.get k) → α)
    (k : Fin L.length) (j : Fin (L.get k)) : assemble L S (slot L k j) = S k j := by
  induction L with
  | nil => exact k.elim0
  | cons m L ih =>
    obtain ⟨k,hk⟩ := k
    cases k with
    | zero =>
      simp only [assemble,slot,Equiv.symm_apply_apply,Sum.elim_inl] <;> rfl
    | succ k =>
      simp only [assemble,slot,Equiv.symm_apply_apply,Sum.elim_inr]
      exact ih (fun k => S k.succ) ⟨k,by simpa using hk⟩ j

def letter : Option Bool → ℤ
  | none => 0
  | some true => 1
  | some false => -1

def rowIndex (p e : List ℕ) : (Fin p.length ⊕ Fin e.length) ≃ Fin (rowLens p [] e).length :=
  finSumFinEquiv.trans (finCongr (by simp [rowLens]))

def rowLabel {α : Type*} (p e : List ℕ) (A : Fin p.length → α) (B : Fin e.length → α) :
    Fin (rowLens p [] e).length → α := fun k => Sum.elim A B ((rowIndex p e).symm k)

@[simp] theorem rowLabel_left {α : Type*} (p e : List ℕ) (A B) (k : Fin p.length) :
    rowLabel (α := α) p e A B (rowIndex p e (.inl k)) = A k := by simp [rowLabel]

@[simp] theorem rowLabel_right {α : Type*} (p e : List ℕ) (A B) (k : Fin e.length) :
    rowLabel (α := α) p e A B (rowIndex p e (.inr k)) = B k := by simp [rowLabel]

theorem rowLabel_split {α : Type*} (p e : List ℕ) (A : Fin (rowLens p [] e).length → α) :
    rowLabel p e (fun k => A (rowIndex p e (.inl k))) (fun k => A (rowIndex p e (.inr k))) = A := by
  funext j
  obtain ⟨k,rfl⟩ := (rowIndex p e).surjective j
  cases k <;> simp

@[simp] theorem rowLen_left (p e : List ℕ) (k : Fin p.length) :
    (rowLens p [] e).get (rowIndex p e (.inl k)) = p.get k := by
  change (p ++ [] ++ e)[k.val] = p[k.val]
  simp [List.getElem_append_left,k.isLt]

@[simp] theorem rowLen_right (p e : List ℕ) (k : Fin e.length) :
    (rowLens p [] e).get (rowIndex p e (.inr k)) = e.get k := by
  change (p ++ [] ++ e)[p.length + k.val] = e[k.val]
  simp [List.getElem_append_right]

theorem row_positive {p e : List ℕ} (hp : ∀ x ∈ p, x%2=1)
    (he : ∀ x ∈ e, x%2=0 ∧ 0<x) (k : Fin (rowLens p [] e).length) : 0 < (rowLens p [] e).get k := by
  obtain ⟨k,rfl⟩ := (rowIndex p e).surjective k
  cases k with
  | inl j => rw [rowLen_left]; have := hp (p.get j) (List.get_mem ..); omega
  | inr j => rw [rowLen_right]; exact (he (e.get j) (List.get_mem ..)).2

theorem lsize_row (p e : List ℕ) (A B) :
    lsize (rowLens p [] e) (rowLabel p e A B) = lsize p A + lsize e B := by
  unfold lsize
  rw [← (rowIndex p e).sum_comp (fun k => if ((rowLabel p e A B) k).isSome then (rowLens p [] e).get k else 0)]
  simp only [Fintype.sum_sum_type, rowLabel_left, rowLabel_right, rowLen_left, rowLen_right]

theorem letter_injective : Function.Injective letter := by decide

def readLetter (i : ℤ) : Option Bool := if i = 0 then none else some (decide (0 < i))

theorem letter_read {i : ℤ} (hi : i = 0 ∨ i = 1 ∨ i = -1) : letter (readLetter i) = i := by
  rcases hi with rfl | rfl | rfl <;> decide

/-- The same assembly reads stable orientations at sign 1 and alternating
halves at sign -1. In the alternating case an odd block must be absent. -/
def labelVector (p e : List ℕ) (s : ℤ) (A : Fin (rowLens p [] e).length → Option Bool) :
    Vec (rk p [] e) :=
  fun i => assemble _ (fun k j => s^j.val * letter (A k)) ((rowCast p e).symm i)

@[simp] theorem labelVector_slot (p e : List ℕ) (s : ℤ) (A) (k) (j) :
    labelVector p e s A (rowSlot p e k j) = s^j.val * letter (A k) := by
  simp [labelVector,rowSlot,assemble_slot]

theorem labelVector_injective {p e : List ℕ} (pos : ∀ k, 0 < (rowLens p [] e).get k) (s : ℤ) :
    Function.Injective (labelVector p e s) := by
  intro A B h
  funext k
  apply letter_injective
  simpa using congrFun h (rowSlot p e k ⟨0, pos k⟩)

theorem sign_pow_even {s : ℤ} (hs : s*s=1) {j : ℕ} (hj : j % 2 = 0) : s^j = 1 := by
  rw [show j = 2*(j/2) by omega, pow_mul, pow_two, hs, one_pow]

theorem labelVector_action {p e : List ℕ} {s : ℤ} (hs : s*s=1)
    (A : Fin (rowLens p [] e).length → Option Bool)
    (wrap : ∀ k, ((rowLens p [] e).get k) % 2 = 1 → s = 1 ∨ A k = none) :
    spAct (stdRep p [] e) (labelVector p e s A) = s • labelVector p e s A := by
  apply (stable_iff_rotations p e _ s).mpr
  intro k j
  let m := (rowLens p [] e).get k
  have hj : j.val < m := j.isLt
  rw [labelVector_slot, labelVector_slot, rotate_step (by omega : 0 < m)]
  by_cases hi : j.val+1 < m
  · rw [Nat.mod_eq_of_lt hi, pow_succ']
    calc
      _ = (s*s) * (s^j.val * letter (A k)) := by rw [hs,one_mul]
      _ = _ := by ring
  · have last : j.val+1=m := by omega
    rw [last,Nat.mod_self,pow_zero,one_mul]
    by_cases he : m % 2 = 0
    · have odd : j.val = j.val/2*2+1 := by omega
      have pow : s^j.val = s := by
        calc
          _ = s^(j.val/2*2+1) := congrArg (s^·) odd
          _ = s := by rw [pow_succ, Nat.mul_comm, pow_mul, pow_two, hs, one_pow, one_mul]
      rw [pow]
    · rcases wrap k (by change m%2=1; omega) with rfl | hz
      · simp
      · simp [hz,letter]

theorem signed_dictionary {p e : List ℕ} (pos : ∀ k, 0 < (rowLens p [] e).get k)
    {s : ℤ} (hs : s*s=1) (X : Vec (rk p [] e)) (signed : ∀ i, X i=0 ∨ X i=1 ∨ X i= -1) :
    spAct (stdRep p [] e) X = s • X ↔
      ∃ A, (∀ k, ((rowLens p [] e).get k) % 2 = 1 → s=1 ∨ A k=none) ∧
        X = labelVector p e s A := by
  constructor
  · intro act
    have rot := (stable_iff_rotations p e X s).mp act
    let A := fun k => readLetter (X (rowSlot p e k ⟨0, pos k⟩))
    refine ⟨A, ?_, ?_⟩
    · intro k hk
      by_cases one : s=1
      · exact Or.inl one
      have fact : (s-1)*(s+1) = 0 := by nlinarith
      have neg : s= -1 := by rcases mul_eq_zero.mp fact with h|h <;> omega
      subst s
      have zero := odd_antistable_zero hk (fun j => X (rowSlot p e k j)) (rot k) ⟨0,pos k⟩
      exact Or.inr (by simp [A,zero,readLetter])
    · funext i
      obtain ⟨k,j,rfl⟩ := rowSlot_surj p e i
      rw [labelVector_slot,show letter (A k) = _ from letter_read (signed _)]
      exact rotation_word (pos k) (fun j => X (rowSlot p e k j)) s hs (rot k) j
  · rintro ⟨A,hw,rfl⟩
    exact labelVector_action hs A hw

theorem labelVector_support {p e : List ℕ} {s : ℤ} (hs : s ≠ 0) (A) :
    (Finset.univ.filter fun i => labelVector p e s A i ≠ 0).card = lsize (rowLens p [] e) A := by
  classical
  have cnt : (Finset.univ.filter fun i => labelVector p e s A i ≠ 0).card =
      ∑ i, (if labelVector p e s A i ≠ 0 then 1 else 0 : ℕ) := by
    rw [← Finset.sum_filter]; simp
  rw [cnt,sum_rowSlots,lsize]
  apply Finset.sum_congr rfl
  intro k _
  cases hv : A k with
  | none => simp [hv,letter]
  | some b => cases b <;> simp [hv,letter,hs]

def itemVector (p e : List ℕ) (I : Fin (rowLens p [] e).length → Option (Bool × Bool)) :
    Vec (rk p [] e) :=
  fun i => (labelVector p e 1 (fun k => (I k).map Prod.fst) i +
    labelVector p e (-1) (fun k => (I k).map Prod.snd) i) / 2

/-- The item on an even cycle is the intersection of its stable orientation
and its alternating half. On an odd cycle the half has to vanish. -/
theorem cap_dictionary {p e : List ℕ} (pos : ∀ k, 0 < (rowLens p [] e).get k)
    (X : Vec (rk p [] e)) (signed : ∀ i, X i=0 ∨ X i=1 ∨ X i= -1)
    (twice : spAct (stdRep p [] e) (spAct (stdRep p [] e) X) = X)
    (sep : ∀ i, X i = 0 ∨ spAct (stdRep p [] e) X i = 0) :
    ∃ I, (∀ k, (rowLens p [] e).get k % 2 = 1 → I k = none) ∧ X = itemVector p e I := by
  let w := stdRep p [] e
  let Y := spAct w X
  have ydef (i) : Y i = X ((stdPerm p [] e).symm i) := by simp [Y,w,spAct,stdRep]
  have back (i) : Y ((stdPerm p [] e).symm i) = X i := by
    have h : spAct w Y i = X i := congrFun twice i
    simpa [w,spAct,stdRep] using h
  have ysign (i) : Y i=0 ∨ Y i=1 ∨ Y i= -1 := by
    simpa [Y,w,spAct,stdRep] using signed ((stdPerm p [] e).symm i)
  have add : spAct w (X+Y) = (1 : ℤ) • (X+Y) := by
    funext i
    simp [spAct,w,stdRep,back,← ydef i,add_comm]
  have sub : spAct w (X-Y) = (-1 : ℤ) • (X-Y) := by
    funext i
    simp [spAct,w,stdRep,back,← ydef i,Pi.smul_apply,smul_eq_mul]
  have shape (i) : ((X+Y) i=0 ∨ (X+Y) i=1 ∨ (X+Y) i= -1) ∧
      ((X-Y) i=0 ∨ (X-Y) i=1 ∨ (X-Y) i= -1) := by
    have hd : X i=0 ∨ Y i=0 := sep i
    have xh := signed i
    have yh := ysign i
    simp only [Pi.add_apply,Pi.sub_apply]
    omega
  obtain ⟨A,_,ha⟩ := (signed_dictionary pos (s := 1) (by decide) (X+Y) (fun i => (shape i).1)).mp add
  obtain ⟨B,hodd,hb⟩ := (signed_dictionary pos (s := -1) (by decide) (X-Y) (fun i => (shape i).2)).mp sub
  have supp (k) : A k = none ↔ B k = none := by
    let i := rowSlot p e k ⟨0,pos k⟩
    have hs : X i+Y i = letter (A k) := by simpa [i] using congrFun ha i
    have ht : X i-Y i = letter (B k) := by simpa [i] using congrFun hb i
    have hd : X i=0 ∨ Y i=0 := sep i
    have test (o) : letter o = 0 ↔ o = none := by cases o with
      | none => decide
      | some b => cases b <;> decide
    rw [← test, ← test, ← hs, ← ht]
    omega
  let I := fun k => (A k).bind fun a => (B k).map fun b => (a,b)
  have parts (k) : (I k).map Prod.fst = A k ∧ (I k).map Prod.snd = B k := by
    have h := supp k
    cases a : A k <;> cases b : B k <;> simp_all [I]
  refine ⟨I,fun k hk => ?_,?_⟩
  · have none : B k = none := (hodd k hk).resolve_left (by decide)
    simp [I, (supp k).mpr none]
  · funext i
    change X i = (labelVector p e 1 _ i + labelVector p e (-1) _ i) / 2
    rw [funext (fun k => (parts k).1), funext (fun k => (parts k).2), ← ha, ← hb]
    simp only [Pi.add_apply,Pi.sub_apply]
    omega

/-- Decomposition of a full label on a diameter orbit into complementary
stable and antistable labels, including the empty antistable part at the top. -/
theorem diameter_dictionary {p e : List ℕ} (pos : ∀ k, 0 < (rowLens p [] e).get k)
    (X : Vec (rk p [] e)) (full : ∀ i, X i=1 ∨ X i= -1)
    (twice : spAct (stdRep p [] e) (spAct (stdRep p [] e) X) = X) :
    ∃ P Q, (∀ k, (P k = none ↔ Q k ≠ none)) ∧
      (∀ k, (rowLens p [] e).get k % 2 = 1 → Q k = none) ∧
      X = labelVector p e 1 P + labelVector p e (-1) Q := by
  let π := stdPerm p [] e
  let w := stdRep p [] e
  let Y := spAct w X
  have ydef (i) : Y i = X (π.symm i) := by simp [Y,w,π,spAct,stdRep]
  have inv (i) : Y (π.symm i) = X i := by simpa [Y,w,spAct,stdRep,π] using congrFun twice i
  have yfull (i) : Y i=1 ∨ Y i= -1 := by rw [ydef]; exact full _
  let U : Vec (rk p [] e) := fun i => (X i+Y i)/2
  let V : Vec (rk p [] e) := fun i => (X i-Y i)/2
  have shape (i) : (U i = 0 ∨ U i=1 ∨ U i= -1) ∧ (V i=0 ∨ V i=1 ∨ V i= -1) ∧
      (U i = 0 ↔ V i ≠ 0) ∧ X i = U i + V i := by
    rcases full i with hx|hx <;> rcases yfull i with hy|hy <;> simp [U,V,hx,hy]
  have ua : spAct w U = (1:ℤ) • U := by
    funext i
    change (if stdSign p [] e i then -1 else 1) * U (π.symm i) = 1 * U i
    simp [U, inv, ← ydef, add_comm]
  have va : spAct w V = (-1:ℤ) • V := by
    funext i
    change (if stdSign p [] e i then -1 else 1) * V (π.symm i) = -1 * V i
    rcases full i with hx|hx <;> rcases yfull i with hy|hy <;> simp [V,inv,← ydef i,hx,hy]
  obtain ⟨P,_,hP⟩ := (signed_dictionary pos (s := 1) (by decide) U (fun i => (shape i).1)).mp ua
  obtain ⟨Q,hodd,hQ⟩ := (signed_dictionary pos (s := -1) (by decide) V (fun i => (shape i).2.1)).mp va
  refine ⟨P,Q,fun k => ?_, fun k hk => (hodd k hk).resolve_left (by decide), ?_⟩
  · have h := (shape (rowSlot p e k ⟨0,pos k⟩)).2.2.1
    rw [hP,hQ,labelVector_slot,labelVector_slot] at h
    have test (o) : letter o = 0 ↔ o = none := by cases o with
      | none => decide
      | some b => cases b <;> decide
    simpa [test] using h
  · rw [← hP,← hQ]; exact funext fun i => (shape i).2.2.2

private theorem neg_pow_sign (m : ℕ) : (-1 : ℤ)^m = 1 ∨ (-1 : ℤ)^m = -1 := by
  induction m with
  | zero => simp
  | succ m ih => rcases ih with h|h <;> simp [pow_succ,h]

theorem itemVector_data (p e : List ℕ) (I : Fin (rowLens p [] e).length → Option (Bool × Bool))
    (odd : ∀ k, (rowLens p [] e).get k % 2 = 1 → I k=none) :
    let X := itemVector p e I
    let Y := spAct (stdRep p [] e) X
    (∀ i, X i=0 ∨ X i=1 ∨ X i= -1) ∧ spAct (stdRep p [] e) Y = X ∧
      (∀ i, X i=0 ∨ Y i=0) ∧
      2*(Finset.univ.filter fun i => X i ≠ 0).card =
        lsize (rowLens p [] e) (fun k => (I k).map Prod.fst) := by
  classical
  let w := stdRep p [] e
  let π := stdPerm p [] e
  let A := fun k => (I k).map Prod.fst
  let B := fun k => (I k).map Prod.snd
  let U := labelVector p e 1 A
  let V := labelVector p e (-1) B
  let X := itemVector p e I
  let Y := spAct w X
  have uact := labelVector_action (p := p) (e := e) (s := 1) (by decide) A (fun _ _ => Or.inl rfl)
  have vact := labelVector_action (p := p) (e := e) (s := -1) (by decide) B (fun k hk =>
    Or.inr (by simp [B,odd k hk]))
  have Uπ (i) : U (π.symm i) = U i := by simpa [U,π,spAct,stdRep] using congrFun uact i
  have Vπ (i) : V (π.symm i) = -V i := by simpa [V,π,spAct,stdRep] using congrFun vact i
  have Xat (i) : X i = (U i + V i)/2 := rfl
  have Yat (i) : Y i = (U i - V i)/2 := by
    change (if stdSign p [] e i then -1 else 1) * X (π.symm i) = _
    simp [Xat,Uπ,Vπ,sub_eq_add_neg]
  have shape (i) : (X i=0 ∨ X i=1 ∨ X i= -1) ∧ (X i=0 ∨ Y i=0) ∧
      (U i ≠ 0 ↔ X i ≠ 0 ∨ Y i ≠ 0) := by
    obtain ⟨k,j,rfl⟩ := rowSlot_surj p e i
    simp only [Xat,Yat,U,V,A,B,labelVector_slot,one_pow,one_mul]
    cases hv : I k with
    | none => simp [letter]
    | some v =>
      obtain ⟨a,b⟩ := v
      rcases neg_pow_sign j.val with h|h <;> cases a <;> cases b <;> simp [h,letter]
  refine ⟨fun i => (shape i).1,?_,fun i => (shape i).2.1,?_⟩
  · funext i
    change (if stdSign p [] e i then -1 else 1) * Y (π.symm i) = X i
    simp [Yat,Xat,Uπ,Vπ]
  · let S := Finset.univ.filter fun i => X i ≠ 0
    let T := Finset.univ.filter fun i => Y i ≠ 0
    have both : Finset.univ.filter (fun i => U i ≠ 0) = S ∪ T := by
      ext i; simp [S,T,(shape i).2.2]
    have disjoint : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro i hi hj
      have := (shape i).2.1
      simp_all [S,T]
    have mapS : T = S.map π.toEmbedding := by
      ext i; simp [T,S,π,Y,spAct,w,stdRep,Finset.mem_map_equiv]
    have size := labelVector_support (p := p) (e := e) (s := 1) (by decide) A
    change (Finset.univ.filter fun i => U i ≠ 0).card = _ at size
    rw [both,Finset.card_union_of_disjoint disjoint,mapS,Finset.card_map] at size
    change 2*S.card = _
    simpa only [two_mul] using size

theorem incl_vectors {p e : List ℕ} (pos : ∀ k, 0 < (rowLens p [] e).get k)
    (s : ℤ) (A B : Fin (rowLens p [] e).length → Option Bool) :
    lsub (labelVector p e s A) (labelVector p e s B) ↔ incl A B = true := by
  have zero (a : Option Bool) : letter a=0 ↔ a=none := by
    cases a with
    | none => decide
    | some b => cases b <;> decide
  rw [incl,decide_eq_true_eq]
  constructor
  · intro h k
    by_cases hz : A k=none
    · exact Or.inl hz
    · right
      have test := h (rowSlot p e k ⟨0,pos k⟩) (by simp [zero,hz])
      exact letter_injective (by simpa using test.symm)
  · intro h i nz
    obtain ⟨k,j,rfl⟩ := rowSlot_surj p e i
    rcases h k with z|eq
    · simp [z,letter] at nz
    · simp [eq]

theorem incl_row {p e : List ℕ} (A A' : Fin p.length → Option Bool) (B B' : Fin e.length → Option Bool) :
    incl (rowLabel p e A B) (rowLabel p e A' B') = true ↔ incl A A'=true ∧ incl B B'=true := by
  simp only [incl,decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨fun k => by simpa using h (rowIndex p e (.inl k)),fun k => by simpa using h (rowIndex p e (.inr k))⟩
  · rintro ⟨ha,hb⟩ k
    obtain ⟨k,rfl⟩ := (rowIndex p e).surjective k
    cases k with
    | inl k => simpa using ha k
    | inr k => simpa using hb k

private theorem incl_weight (l : List ℕ) (A B : Fin l.length → Option Bool) (h : incl A B=true) :
    lsize l A ≤ lsize l B := by
  have hh : ∀ k, A k=none ∨ A k=B k := by simpa [incl] using h
  apply Finset.sum_le_sum
  intro k _
  rcases hh k with hz|eq
  · simp [hz]
  · simp [eq]

private def itemCode (i : Option (Bool × Bool)) : ℤ × ℤ :=
  let a := letter (i.map Prod.fst)
  let b := letter (i.map Prod.snd)
  ((a+b)/2,(a-b)/2)

private theorem itemCode_inj : Function.Injective itemCode := by decide

theorem cap_labels_injective (p e : List ℕ) (he : ∀ x ∈ e, x%2=0 ∧ 0<x)
    {I J : Fin e.length → Option (Bool × Bool)}
    (eq : itemVector p e (rowLabel p e (fun _ => none) I) =
      itemVector p e (rowLabel p e (fun _ => none) J)) : I=J := by
  funext k
  let b := rowIndex p e (.inr k)
  let m := (rowLens p [] e).get b
  have two : 2 ≤ m := by
    have h := he (e.get k) (List.get_mem ..)
    change 2 ≤ (rowLens p [] e).get (rowIndex p e (.inr k))
    rw [rowLen_right]; omega
  let j₀ : Fin m := ⟨0,by omega⟩
  let j₁ : Fin m := ⟨1,by omega⟩
  apply itemCode_inj
  apply Prod.ext
  · simpa [itemCode,itemVector,b,j₀] using congrFun eq (rowSlot p e b j₀)
  · simpa [itemCode,itemVector,b,j₁,sub_eq_add_neg] using congrFun eq (rowSlot p e b j₁)

theorem antistable_even (p e : List ℕ) (X : Vec (rk p [] e))
    (hX : spAct (stdRep p [] e) X = (-1 : ℤ) • X) :
    (Finset.univ.filter fun i => X i ≠ 0).card % 2 = 0 := by
  classical
  have h := (stable_iff_rotations p e X (-1)).mp hX
  let f := fun i => if X i ≠ 0 then 1 else 0
  change (Finset.univ.filter fun i => X i ≠ 0).card % 2 = 0
  have support : (Finset.univ.filter fun i => X i ≠ 0).card = ∑ i, (f i : ℕ) := by
    dsimp only [f]; rw [← Finset.sum_filter]; simp
  rw [support, sum_rowSlots]
  apply Nat.dvd_iff_mod_eq_zero.mp
  apply Finset.dvd_sum
  intro k _
  let m := (rowLens p [] e).get k
  let Y : Fin m → ℤ := fun j => X (rowSlot p e k j)
  by_cases hm : 0 < m
  · have form := rotation_word hm Y (-1) (by decide) (h k)
    by_cases ho : m % 2 = 1
    · have hz := odd_antistable_zero ho Y (h k)
      have z (j : Fin m) : f (rowSlot p e k j) = 0 := by
        change (if Y j ≠ 0 then 1 else 0) = 0
        simp [hz]
      simp [z]
    · have even : 2 ∣ m := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have nz (j : Fin m) : Y j ≠ 0 ↔ Y ⟨0, hm⟩ ≠ 0 := by rw [form]; simp
      change 2 ∣ ∑ j : Fin m, if Y j ≠ 0 then 1 else 0
      simp_rw [nz]
      split_ifs <;> simp [even]
  · have empty : IsEmpty (Fin m) := ⟨fun j => by have := j.isLt; omega⟩
    change 2 ∣ ∑ j : Fin m, f (rowSlot p e k j)
    simp

/-- Doubled midpoint of the representative side in the reflection window. -/
def midpoint (n : ℕ) (E : PE) : ℤ := 2 * wrep n E + plen n E - 3

theorem midpoint_bounds {n : ℕ} (hn : 4 ≤ n) (E : PE) :
    0 ≤ midpoint n E ∧ midpoint n E < 2*n := by
  have := DNM1Aux.rep_bounds hn E
  unfold midpoint
  omega

theorem rep_of_bounds {n : ℕ} (E : PE) {a : ℤ} (hm : a ≡ ppos E [ZMOD (n:ℤ)])
    (hlo : 3 ≤ 2*a + plen n E) (hhi : 2*a + plen n E ≤ 2*n + 2) :
    wrep n E = a := by
  let lo : ℤ := 2 - (((plen n E + 1) / 2 : ℕ) : ℤ)
  have hm' := hm.sub_right lo
  change (a-lo) % n = ((ppos E : ℤ)-lo) % n at hm'
  change lo + (((ppos E : ℤ)-lo)%n) = a
  rw [← hm', Int.emod_eq_of_lt (by dsimp [lo]; omega) (by dsimp [lo]; omega)]
  omega

@[simp] theorem ref_length (n : ℕ) (E : PE) : plen n (Ref n .S E) = plen n E := by
  cases E <;> rfl

private theorem ref_pos_mod {n : ℕ} (hn : 4 ≤ n) (E : PE) :
    3 - wrep n E - plen n E ≡ ppos (Ref n .S E) [ZMOD (n:ℤ)] := by
  have hr : wrep n E ≡ ppos E [ZMOD (n:ℤ)] := DNM1Aux.rep_mod _ _
  refine ((Int.ModEq.refl 3 |>.sub hr).sub_right _).trans ?_
  have cast (x : ℤ) : (((x % n).toNat : ℕ) : ℤ) = x % n :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  cases E with
  | P v L =>
    change (3 - (v:ℤ) - L) % n = ((((3-(v:ℤ)-L) % n).toNat : ℤ) % n)
    rw [cast, Int.emod_emod]
  | D v c =>
    change (3 - (v:ℤ) - n) % n = ((((3-(v:ℤ)) % n).toNat : ℤ) % n)
    rw [cast, Int.emod_emod]
    simp

theorem ref_rep {n : ℕ} (hn : 4 ≤ n) (E : PE) :
    wrep n (Ref n .S E) = 3 - wrep n E - plen n E +
      (if midpoint n E = 0 then 0 else (n : ℤ)) := by
  have hm := ref_pos_mod hn E
  have hb := midpoint_bounds hn E
  unfold midpoint at *
  split_ifs with hz
  · rw [add_zero]
    apply rep_of_bounds _ hm <;> rw [ref_length] <;> omega
  · apply rep_of_bounds
    · simpa [Int.ModEq] using hm
    all_goals rw [ref_length]; omega

theorem ref_midpoint {n : ℕ} (hn : 4 ≤ n) (E : PE) :
    midpoint n (Ref n .S E) = if midpoint n E = 0 then 0 else 2*n - midpoint n E := by
  unfold midpoint
  rw [ref_rep hn, ref_length]
  unfold midpoint
  split_ifs <;> omega

theorem ref_sign {n : ℕ} (hn : 4 ≤ n) (E : PE) :
    eps n .S E = if midpoint n E = 0 then 1 else -1 := by
  unfold eps
  rw [ref_rep hn]
  change (if (3 - wrep n E - plen n E - _) % (2*(n:ℤ)) = 0 then _ else _) = _
  by_cases h : midpoint n E = 0
  · simp [h]
  · have remn : (-(n:ℤ)) % (2*n) = n := by
      calc
        _ = (-(n:ℤ) + 2*n) % (2*n) := by simp
        _ = n := by rw [show -(n:ℤ)+2*n=n by ring, Int.emod_eq_of_lt (by omega) (by omega)]
    simp [h, remn, show n ≠ 0 by omega]

theorem chord_cross_of_lifts {n v v' L M : ℕ} (hn : 4 ≤ n) (he : PE.P v L ∈ polyElems n)
    (he' : PE.P v' M ∈ polyElems n) {a b : ℤ} (ha : a ≡ v [ZMOD (n:ℤ)])
    (hb : b ≡ v' [ZMOD (n:ℤ)])
    (h : (a<b ∧ b<a+L ∧ a+L<b+M) ∨ (b<a ∧ a<b+M ∧ b+M<a+L)) :
    polyCompat n (.P v L) (.P v' M) ≠ true := by
  intro pc
  obtain ⟨a',ha',ea⟩ := DNM4AAux.raw_side (L := L) ha
  obtain ⟨b',hb',eb⟩ := DNM4AAux.raw_side (L := M) hb
  have yes := DNM4AAux.partial_cross hn (DNM1Aux.p_mem.mp he).2 (DNM1Aux.p_mem.mp he').2 h
  have eq := DNM4AAux.cross_congr (L := L) (M := M) ea eb
  simp only [polyCompat,List.all_eq_true,Bool.not_eq_true'] at pc
  exact Bool.noConfusion ((pc _ ha' _ hb').symm.trans (eq ▸ yes))

/-- For the member of a two-chord orbit with midpoint strictly between the
axes, compatibility forces its entire far arc to lie in that quarter. -/
theorem cap_interval_of_compat (bij : BIJ) (polys : POLYS) {n v L : ℕ}
    (hn : 4 ≤ n) (he : PE.P v L ∈ polyElems n)
    (h₀ : 0 < midpoint n (.P v L)) (h₁ : midpoint n (.P v L) < n)
    (ok : polyCompat n (.P v L) (Ref n .S (.P v L)) = true) :
    (L : ℤ) ≤ midpoint n (.P v L) ∧ midpoint n (.P v L) + L ≤ n := by
  let x := wrep n (.P v L)
  let v' := ppos (Ref n .S (.P v L))
  have he' : PE.P v' L ∈ polyElems n := ((polys bij n hn).1 .S _ he).1
  have a : x ≡ v [ZMOD (n:ℤ)] := DNM1Aux.rep_mod n (.P v L)
  have b : 3-x-L ≡ v' [ZMOD (n:ℤ)] := ref_pos_mod hn (.P v L)
  have forbid {y : ℤ} (hy : y ≡ v' [ZMOD (n:ℤ)]) :
      ¬ ((x<y ∧ y<x+L ∧ x+L<y+L) ∨ (y<x ∧ x<y+L ∧ y+L<x+L)) :=
    fun h => chord_cross_of_lifts hn he he' a hy h ok
  have left := forbid b
  have right := forbid (y := 3-x-L+n) (by simpa [Int.ModEq] using b)
  change 0 < 2*x+L-3 at h₀
  change 2*x+L-3 < n at h₁
  change (L:ℤ) ≤ 2*x+L-3 ∧ 2*x+L-3+L ≤ n
  omega

private theorem cross_equal_length {n L : ℕ} (hn : 4 ≤ n) (hL : 2 ≤ L ∧ L<n) (a b : ℤ) :
    cross n (a,a+L) (b,b+L) = true ↔
      let d := (b-a) % (2*(n:ℤ))
      (0<d ∧ d<L) ∨ 2*n-L<d := by
  let N : ℤ := 2*n
  let d := (b-a)%N
  have lo : 0 ≤ d := Int.emod_nonneg _ (by dsimp [N]; omega)
  have hi : d < N := Int.emod_lt_of_pos _ (by dsimp [N]; omega)
  have pos : (0:ℤ)<L := by omega
  have hsmall : (L:ℤ)<N := by dsimp [N]; omega
  have tip : (b+L-a) % N = (d+L)%N := by
    rw [show b+L-a = b-a+L by ring]
    simp [d,Int.emod_add_emod]
  have mod_form (x y : ℤ) : Int.emod x y = x%y := rfl
  simp only [cross,inArc,outArc,mod_form,add_sub_cancel_left,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq]
  change ((0<d ∧ d < (L:ℤ)%N) ∧ (L:ℤ)%N < (b+L-a)%N) ∨
      ((0<(b+L-a)%N ∧ (b+L-a)%N < (L:ℤ)%N) ∧ (L:ℤ)%N<d) ↔ _
  rw [tip,Int.emod_eq_of_lt pos.le hsmall]
  change _ ↔ (0<d ∧ d<L) ∨ N-L<d
  by_cases wrap : d+L<N
  · rw [Int.emod_eq_of_lt (by omega) wrap]
    dsimp [N] at *; omega
  · have red : (d+L)%N = d+L-N := by
      calc
        _ = (d+L-N)%N := by simp
        _ = _ := Int.emod_eq_of_lt (by omega) (by omega)
    rw [red]
    dsimp [N] at *; omega

private theorem no_cross_mod {n L : ℕ} (hn : 4 ≤ n) (hl : 2 ≤ L ∧ L<n) {a b : ℤ}
    (lo : (L:ℤ) ≤ (b-a)%n) (hi : (b-a)%n + L ≤ n) :
    cross n (a,a+L) (b,b+L) = false := by
  by_contra! yes
  have h := (cross_equal_length hn hl a b).mp (by simpa using yes)
  let d := (b-a)%(2*(n:ℤ))
  have dl : 0 ≤ d := Int.emod_nonneg _ (by omega)
  have dh : d < 2*n := Int.emod_lt_of_pos _ (by omega)
  have m : d%(n:ℤ) = (b-a)%n := Int.emod_emod_of_dvd _ (dvd_mul_left _ _)
  rcases h with h|h
  · change 0<d ∧ d<L at h
    rw [Int.emod_eq_of_lt dl (by omega)] at m
    omega
  · change 2*(n:ℤ)-L < d at h
    have m' : d%(n:ℤ) = d-n := by
      calc
        _ = (d-n)%n := by simp
        _ = _ := Int.emod_eq_of_lt (by omega) (by omega)
    omega

theorem cap_compatible {n v L : ℕ} (hn : 4 ≤ n) (he : PE.P v L ∈ polyElems n)
    (left : (L:ℤ) ≤ midpoint n (.P v L)) (right : midpoint n (.P v L)+L ≤ n) :
    polyCompat n (.P v L) (Ref n .S (.P v L)) = true := by
  let E := PE.P v L
  let u := ppos (Ref n .S E)
  let m := midpoint n E
  have len := (DNM1Aux.p_mem.mp he).2
  have lx : (L:ℤ) ≤ m := left
  have ux : m+L ≤ n := right
  have start : (wrep n E : ℤ) ≡ v [ZMOD (n:ℤ)] := DNM1Aux.rep_mod _ _
  have refl : 3-wrep n E-L ≡ u [ZMOD (n:ℤ)] := ref_pos_mod hn E
  have corr : -(m:ℤ) ≡ (u:ℤ)-v [ZMOD (n:ℤ)] := by
    convert refl.sub start using 1
    unfold m midpoint E; simp only [plen]; ring
  have red : ((u:ℤ)-v)%n = n-m := by
    calc
      _ = (-m)%n := corr.symm
      _ = (-m+n)%n := by simp
      _ = n-m := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  have sub (a b : ℤ) (mab : b-a ≡ (u:ℤ)-v [ZMOD (n:ℤ)]) :
      cross n (a,a+L) (b,b+L) = false := by
    have eq : (b-a)%n = n-m := Eq.trans mab red
    apply no_cross_mod hn ⟨len.1, by omega⟩ <;> omega
  change polyCompat n (.P v L) (.P u L) = true
  simp only [polyCompat,chords,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,
    Bool.not_eq_true']
  exact ⟨⟨sub _ _ (by rfl),sub _ _ (by simp [Int.ModEq,add_sub_right_comm])⟩,
    sub _ _ (by simp [Int.ModEq,sub_add_eq_sub_sub]),
    sub _ _ (by simp [Int.ModEq])⟩

private theorem flip_equal_cross {n L : ℕ} (hn : 4 ≤ n) (hL : 2 ≤ L ∧ L<n) (a b : ℤ) :
    cross n (a,a+L) (b,b+L) = true ↔ cross n (b,b+L) (a,a+L) = true := by
  rw [cross_equal_length hn hL,cross_equal_length hn hL]
  let N : ℤ := 2*n
  let d := (b-a)%N
  have lo : 0 ≤ d := Int.emod_nonneg _ (by dsimp [N]; omega)
  have hi : d<N := Int.emod_lt_of_pos _ (by dsimp [N]; omega)
  have eq : (a-b)%N = (-d)%N := by
    have cong : b-a ≡ d [ZMOD N] := (Int.emod_emod _ _).symm
    simpa only [neg_sub,Int.ModEq] using cong.neg
  change (0<d ∧ d<L ∨ N-L<d) ↔ (0<(a-b)%N ∧ (a-b)%N<L ∨ N-L<(a-b)%N)
  rw [eq]
  by_cases h : d=0
  · simp [h,N] <;> omega
  · have neg : (-d)%N = N-d := by
      calc
        _ = (-d+N)%N := by simp
        _ = N-d := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    rw [neg]
    dsimp [N] at *; omega

theorem compatible_swap_chords {n v w L : ℕ} (hn : 4 ≤ n) (hL : 2 ≤ L ∧ L<n)
    (pc : polyCompat n (.P v L) (.P w L) = true) : polyCompat n (.P w L) (.P v L) = true := by
  have raw {u : ℕ} {g : ℤ × ℤ} (h : g ∈ chords n (.P u L)) : ∃ a : ℤ, g=(a,a+L) := by
    simp [chords] at h
    rcases h with rfl|rfl <;> exact ⟨_,rfl⟩
  simp only [polyCompat,List.all_eq_true,Bool.not_eq_true'] at pc ⊢
  intro g hg k hk
  obtain ⟨a,rfl⟩ := raw hg
  obtain ⟨b,rfl⟩ := raw hk
  cases h : cross n (a,a+L) (b,b+L) with
  | false => rfl
  | true => exact Bool.noConfusion ((pc _ hk _ hg).symm.trans ((flip_equal_cross hn hL a b).mp h))

theorem mem_Kc_iff {n : ℕ} {F : Fold} {w : SPerm n} {A : Finset (AtomC n)} :
    A ∈ Kc n F w ↔ A ⊆ atomsC n F w ∧ A.biUnion AtomC.val ∈ cpfC n := by
  classical
  simp [Kc, atomsC]

theorem atom_iff_one_orbit (bij : BIJ) (polys : POLYS) (td : TRANSDIM)
    {n : ℕ} (hn : 4 ≤ n) {F : Fold} {w : SPerm n} (hw : IsEven w)
    {f : Finset PE} (hf : f ⊆ polyElems n) (hc : IsCompat n f)
    {u : SPerm n} (hu : IsEven u) (hfix : gImg n F w (sigma n f u) = sigma n f u) :
    AtomC.mk (sigma n f u) ∈ atomsC n F w ↔ (fOrbits n F f).card = 1 := by
  classical
  have h := td bij polys n hn F w hw
  obtain ⟨A, hA, hU, hcard, huniq⟩ := (h.2.2.2.2 f hf hc u hu hfix).2
  have cpf := (h.1 (sigma n f u)).2 ⟨f, hf, hc, u, hu, rfl⟩
  constructor
  · intro ha
    have hs : {AtomC.mk (sigma n f u)} ∈ Kc n F w := by
      apply mem_Kc_iff.mpr
      exact ⟨by simpa using ha, by simpa using cpf⟩
    have heq := huniq _ hs (by simp)
    rw [← hcard, ← heq, Finset.card_singleton]
  · intro h1
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (hcard.trans h1)
    have ha := (mem_Kc_iff.mp hA).1 (Finset.mem_singleton_self a)
    have hv : a.val = sigma n f u := by simpa using hU
    have eq : a = AtomC.mk (sigma n f u) := by cases a; exact congrArg AtomC.mk hv
    exact eq ▸ ha

theorem atom_presentation (bij : BIJ) (polys : POLYS) (td : TRANSDIM)
    {n : ℕ} (hn : 4 ≤ n) {F : Fold} {w : SPerm n} (hw : IsEven w)
    {a : AtomC n} : a ∈ atomsC n F w ↔
      ∃ f : Finset PE, f ⊆ polyElems n ∧ IsCompat n f ∧
        ∃ u : SPerm n, IsEven u ∧ a.val = sigma n f u ∧
          transCond n F w f u ∧ (fOrbits n F f).card = 1 := by
  classical
  have h := td bij polys n hn F w hw
  cases a with
  | mk σ =>
    constructor
    · intro ha
      have hg := Finset.mem_filter.mp (mem_atoms_iff.mp ha)
      obtain ⟨f, hf, hc, u, hu, rfl⟩ := (h.1 _).mp hg.1
      have fix := hg.2.2.1
      exact ⟨f, hf, hc, u, hu, rfl, (h.2.2.1 f hf hc u hu).mp fix,
        (atom_iff_one_orbit bij polys td hn hw hf hc hu fix).mp ha⟩
    · rintro ⟨f, hf, hc, u, hu, rfl, ht, ho⟩
      exact (atom_iff_one_orbit bij polys td hn hw hf hc hu
        ((h.2.2.1 f hf hc u hu).mpr ht)).mpr ho

/-- A concrete face uses at most one label over each root. -/
theorem face_inj_fst (bij : BIJ) {n : ℕ} (hn : 4 ≤ n)
    {σ : Finset (Vec n × Vec n)} (hσ : IsFace n σ) :
    Set.InjOn Prod.fst (↑σ : Set (Vec n × Vec n)) := by
  obtain ⟨f, hf, _, u, _, rfl⟩ := hσ
  intro p hp q hq he
  obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hq
  obtain rfl := (bij n hn).2.1 (hf hE) (hf hG) he
  rfl

theorem face_subset {n : ℕ} {σ τ : Finset (Vec n × Vec n)} (h : IsFace n σ)
    (ht : τ ⊆ σ) : IsFace n τ := by
  classical
  obtain ⟨f, hf, hc, u, hu, rfl⟩ := h
  let label := fun E => (Theta n E, spAct u (xtwo n E))
  refine ⟨f.filter (fun E => label E ∈ τ), (Finset.filter_subset _ _).trans hf,
    fun E hE G hG => hc E (Finset.mem_filter.mp hE).1 G (Finset.mem_filter.mp hG).1,
    u, hu, ?_⟩
  ext p
  constructor
  · intro hp
    obtain ⟨E, he, rfl⟩ := Finset.mem_image.mp (ht hp)
    exact Finset.mem_image.mpr ⟨E, Finset.mem_filter.mpr ⟨he, hp⟩, rfl⟩
  · intro hp
    obtain ⟨E, he, rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.mem_filter.mp he).2

/-- The action on a fixed concrete face squares to the identity even for a
standard representative whose order is greater than two. -/
theorem square_on_face (bij : BIJ) (polys : POLYS) (td : TRANSDIM)
    {n : ℕ} (hn : 4 ≤ n) {F : Fold} {w : SPerm n} (hw : IsEven w)
    {σ : Finset (Vec n × Vec n)} (hσ : IsFace n σ) (fix : gImg n F w σ = σ)
    {p : Vec n × Vec n} (hp : p ∈ σ) : gAct n F w (gAct n F w p) = p := by
  have closed {q} (hq : q ∈ σ) : gAct n F w q ∈ σ :=
    fix ▸ Finset.mem_image_of_mem (gAct n F w) hq
  apply face_inj_fst bij hn hσ (closed (closed hp)) hp
  obtain ⟨f, hf, hc, u, hu, rfl⟩ := hσ
  obtain ⟨E, he, rfl⟩ := Finset.mem_image.mp hp
  have h := td bij polys n hn F w hw
  have ref := (h.2.2.2.2 f hf hc u hu fix).1 E he
  have poly := (polys bij n hn).1 F
  change Fmap n F (Fmap n F (Theta n E)) = Theta n E
  rw [(poly E (hf he)).2.1, (poly _ (poly E (hf he)).1).2.1, ref]

theorem atom_pair_of_square (bij : BIJ) (polys : POLYS) (td : TRANSDIM)
    {n : ℕ} (hn : 4 ≤ n) {F : Fold} {w : SPerm n} (hw : IsEven w)
    (p : Vec n × Vec n) (sq : gAct n F w (gAct n F w p) = p)
    (face : IsFace n {p, gAct n F w p}) :
    AtomC.mk {p, gAct n F w p} ∈ atomsC n F w := by
  classical
  let g := gAct n F w
  have cpf := ((td bij polys n hn F w hw).1 _).mpr face
  apply mem_atoms_iff.mpr
  apply Finset.mem_filter.mpr
  refine ⟨cpf, Finset.insert_nonempty _ _, ?_, ?_⟩
  · simp [gImg, sq, Finset.pair_comm]
  · intro t _ ht ne fix
    have closed {x} (hx : x ∈ t) : g x ∈ t := fix ▸ Finset.mem_image_of_mem g hx
    obtain ⟨x, hx⟩ := ne
    have hp : p ∈ t := by
      rcases Finset.mem_insert.mp (ht hx) with rfl | eq
      · exact hx
      · obtain rfl := Finset.mem_singleton.mp eq
        simpa [g, sq] using closed hx
    exact Finset.Subset.antisymm ht (Finset.insert_subset hp (Finset.singleton_subset_iff.mpr (closed hp)))

theorem atom_eq_pair (bij : BIJ) (polys : POLYS) (td : TRANSDIM)
    {n : ℕ} (hn : 4 ≤ n) {F : Fold} {w : SPerm n} (hw : IsEven w)
    {A : AtomC n} (ha : A ∈ atomsC n F w) {p} (hp : p ∈ A.val) :
    A.val = {p, gAct n F w p} := by
  classical
  have h := Finset.mem_filter.mp (mem_atoms_iff.mp ha)
  have hσ := ((td bij polys n hn F w hw).1 _).mp h.1
  have hgp : gAct n F w p ∈ A.val := h.2.2.1 ▸ Finset.mem_image_of_mem _ hp
  have sub := Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hgp)
  have sq := square_on_face bij polys td hn hw hσ h.2.2.1 hp
  have hpair := Finset.mem_filter.mp (mem_atoms_iff.mp
    (atom_pair_of_square bij polys td hn hw p sq (face_subset hσ sub)))
  exact (h.2.2.2 _ hpair.1 sub hpair.2.1 hpair.2.2.1).symm

theorem singleton_compat (n : ℕ) (E : PE) : IsCompat n {E} := by
  intro a ha b hb hab
  exact (hab ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)).elim

private theorem singleton_face_iff (bij : BIJ) {n : ℕ} (hn : 4 ≤ n)
    {E : PE} (hE : E ∈ polyElems n) (y : Vec n) :
    IsFace n {(Theta n E,y)} ↔ ∃ u : SPerm n, IsEven u ∧ y = spAct u (xtwo n E) := by
  simpa [cfg] using DNM4AAux.faceOrb bij hn (Finset.singleton_subset_iff.mpr hE)
    (singleton_compat n E) (fun _ => y)

private theorem match_support {n : ℕ} (X Y : Vec n)
    (hc : (Finset.univ.filter fun i => X i ≠ 0).card = (Finset.univ.filter fun i => Y i ≠ 0).card) :
    ∃ π : Equiv.Perm (Fin n), ∀ i, Y (π i) = 0 ↔ X i = 0 := by
  classical
  obtain ⟨π, hπ⟩ := DNM4AAux.matchFibers (fun i => decide (X i ≠ 0)) (fun i => decide (Y i ≠ 0)) (by
    intro b
    cases b
    · have x := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun i => X i ≠ 0)
      have y := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun i => Y i ≠ 0)
      simp at x y hc ⊢
      omega
    · simpa using hc)
  refine ⟨π,fun i => ?_⟩
  have eq := hπ i
  by_cases h : X i = 0 <;> simpa [h] using eq

theorem singleton_chord_iff (bij : BIJ) {n : ℕ} (hn : 4 ≤ n)
    {E : PE} (hE : E ∈ polyElems n) (ch : isChord E = true) (y : Vec n) :
    IsFace n {(Theta n E,y)} ↔ (∀ i, y i=0 ∨ y i=2 ∨ y i= -2) ∧
      (Finset.univ.filter fun i => y i ≠ 0).card = plen n E-1 := by
  classical
  let X := xtwo n E
  have hs := DNM4AAux.short_of hE ch
  have hx := DNM4AAux.frame_shape hn hs ch
  have z := DNM4AAux.frame_zero hn hs ch
  rw [singleton_face_iff bij hn hE]
  constructor
  · rintro ⟨u, _, rfl⟩
    constructor
    · intro i
      rcases hx.1 (u.1.symm i) with e|e|e <;> cases h : u.2 i <;> simp [spAct,h,e]
    · have eq : (Finset.univ.filter fun i => spAct u (xtwo n E) i ≠ 0) =
          (Finset.univ.filter fun i => xtwo n E i ≠ 0).map u.1.toEmbedding := by
        ext i
        cases h : u.2 i <;> simp [spAct,h,Finset.mem_map_equiv]
      rw [eq,Finset.card_map,hx.2]
  · rintro ⟨hy, cnt⟩
    obtain ⟨π,perm⟩ := match_support X y (hx.2.trans cnt.symm)
    let u : SPerm n := (π,fun i => decide (y i ≠ X (π.symm i)))
    have act : y = spAct u X := by
      funext i
      have h : y i=0 ↔ X (π.symm i)=0 := by simpa using perm (π.symm i)
      rcases hy i with yi|yi|yi <;> rcases hx.1 (π.symm i) with xi|xi|xi <;>
        change X (π.symm i) = _ at xi <;> simp_all [spAct,u]
    obtain ⟨w,hw,eq⟩ := DNM4AAux.parity (f := {E}) (v := xtwo n) (y := fun _ => y)
      ⟨n-1,by omega⟩ (by simpa using z) u (by simpa using act)
    exact ⟨w,hw,eq E (by simp)⟩

private theorem distinct_equal_chords {n v w L : ℕ} (hn : 4 ≤ n)
    (hv : PE.P v L ∈ polyElems n) (hw : PE.P w L ∈ polyElems n) (ne : v ≠ w)
    (s t : Bool) : ¬ far n (.P w L) t ⊆ far n (.P v L) s := by
  intro sub
  let E := PE.P v L
  let G := PE.P w L
  have h := (DNM4AAux.boxes hn (DNM4AAux.short_of hv rfl) (DNM4AAux.short_of hw rfl) s t).1.mp sub
  let a := DNM4AAux.sideStart n E s
  let b := DNM4AAux.aligned n E G s t
  change a ≤ b ∧ b+L ≤ a+L at h
  have ha : a ≡ v [ZMOD (n:ℤ)] := by
    cases s <;> simpa [a,DNM4AAux.sideStart,E,Int.ModEq,ppos] using DNM1Aux.rep_mod n (.P v L)
  have hb : b ≡ w [ZMOD (n:ℤ)] := by
    cases s <;> simpa [b,DNM4AAux.aligned,DNM4AAux.sideStart,G,Int.ModEq,ppos] using DNM1Aux.rep_mod n (.P w L)
  have eq : a=b := by omega
  rw [eq] at ha
  have vw := ha.symm.trans hb
  change (v:ℤ)%n = (w:ℤ)%n at vw
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (DNM1Aux.p_mem.mp hv).1),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (DNM1Aux.p_mem.mp hw).1)] at vw
  exact ne (by exact_mod_cast vw)

theorem pair_compatibility (bij : BIJ) {n : ℕ} (hn : 4 ≤ n) {E G : PE}
    (he : E ∈ polyElems n) (hg : G ∈ polyElems n) {x y : Vec n}
    (h : IsFace n {(Theta n E,x),(Theta n G,y)}) : IsCompat n {E,G} := by
  obtain ⟨f,hf,hc,u,_,eq⟩ := h
  have present (H : PE) (hH : H ∈ polyElems n) {z : Vec n}
      (hz : (Theta n H,z) ∈ sigma n f u) : H ∈ f := by
    obtain ⟨R,hR,r⟩ := Finset.mem_image.mp hz
    exact (bij n hn).2.1 (hf hR) hH (congrArg Prod.fst r) ▸ hR
  have sub : {E,G} ⊆ f := Finset.insert_subset (present E he (z := x) (by rw [← eq]; simp))
    (Finset.singleton_subset_iff.mpr (present G hg (z := y) (by rw [← eq]; simp)))
  exact fun a ha b hb => hc a (sub ha) b (sub hb)

private def sideTests {n : ℕ} (E : PE) (X : Vec n) (G : PE) (Y : Vec n) : Prop :=
  ∀ s t : Bool, (far n G t ⊆ far n E s → lsub (lab Y t) (lab X s)) ∧
    (Disjoint (far n G t) (far n E s) → ldisj (lab Y t) (lab X s))

theorem two_chord_face (bij : BIJ) (polys : POLYS) (fz : FZD) {n : ℕ} (hn : 4 ≤ n)
    {E G : PE} (he : E ∈ polyElems n) (hg : G ∈ polyElems n) (ch : isChord E=true)
    (ch' : isChord G=true) (ne : E≠G) (X Y : Vec n)
    (sx : IsFace n {(Theta n E,X)}) (sy : IsFace n {(Theta n G,Y)}) :
    IsFace n {(Theta n E,X),(Theta n G,Y)} ↔
      IsCompat n {E,G} ∧ sideTests E X G Y ∧ sideTests G Y E X := by
  classical
  let f := ({E,G} : Finset PE)
  let z := fun H => if H=E then X else Y
  have hf : f ⊆ polyElems n := Finset.insert_subset he (Finset.singleton_subset_iff.mpr hg)
  have mem (a : PE) (h : a ∈ f) : a=E ∨ a=G := by simpa [f] using h
  have allChord (a) (h : a ∈ f) : isChord a=true := by rcases mem a h with rfl|rfl; exact ch; exact ch'
  have cfgEq : cfg n f z = {(Theta n E,X),(Theta n G,Y)} := by simp [cfg,f,z,ne.symm]
  have single (a) (h : a ∈ f) : L1 n {a} z ∧ L2 n {a} z := by
    apply (unitProof_VECC bij polys fz n hn _ (Finset.singleton_subset_iff.mpr (hf h))
      (by simpa using allChord a h) (singleton_compat n a) z).mp
    rcases mem a h with rfl|rfl
    · simpa [cfg,z] using sx
    · simpa [cfg,z,ne.symm] using sy
  have mE : E ∈ f := by simp [f]
  have mG : G ∈ f := by simp [f]
  constructor
  · intro h
    have comp := pair_compatibility bij hn he hg h
    have rule := ((unitProof_VECC bij polys fz n hn f hf allChord comp z).mp (cfgEq.symm ▸ h)).2
    exact ⟨comp,by simpa [sideTests,z,ne.symm] using rule E mE G mG,
      by simpa [sideTests,z,ne.symm] using rule G mG E mE⟩
  · rintro ⟨comp,forward,back⟩
    rw [← cfgEq]
    apply (unitProof_VECC bij polys fz n hn f hf allChord comp z).mpr
    refine ⟨fun a ha => (single a ha).1 _ (by simp),?_⟩
    intro a ha b hb
    rcases mem a ha with ea|ea <;> rcases mem b hb with eb|eb <;> subst a <;> subst b
    · exact (single E mE).2 _ (by simp) _ (by simp)
    · simpa [sideTests,z,ne.symm] using forward
    · simpa [sideTests,z,ne.symm] using back
    · exact (single G mG).2 _ (by simp) _ (by simp)

/-- Comparing any two far sides reduces to their midpoint separation after
choosing the nearest lift. Endpoints shared by two sides count as disjoint
when their boundary-edge sets are disjoint. -/
theorem chord_intervals {n : ℕ} (hn : 4 ≤ n) {E G : PE}
    (he : E ∈ polyElems n) (hg : G ∈ polyElems n)
    (ch : isChord E=true) (ch' : isChord G=true) (s t : Bool) :
    let d := midpoint n G - midpoint n E +
      2*(if s=t then 0 else if midpoint n G ≤ midpoint n E then 1 else -1)*(n:ℤ)
    (far n G t ⊆ far n E s ↔ |d| + plen n G ≤ plen n E) ∧
      (Disjoint (far n G t) (far n E s) ↔ (plen n E : ℤ)+plen n G ≤ |d|) := by
  obtain ⟨i,j,_⟩ := DNM4AAux.boxes hn (DNM4AAux.short_of he ch) (DNM4AAux.short_of hg ch') s t
  rw [i,j]
  unfold DNM4AAux.aligned DNM4AAux.off DNM4AAux.offset DNM4AAux.center DNM4AAux.sideStart midpoint
  cases s <;> cases t <;> simp [abs_eq_max_neg] <;>
    (try split_ifs) <;> (try simp_all [abs_eq_max_neg]) <;> omega

/-- In the lift with nearest midpoints, polygon crossing is strict
interleaving of the four ordinary endpoints. -/
private theorem ordinary_cross {n L M : ℕ} (hn : 4 ≤ n) (hl : 2 ≤ L ∧ L≤n) (hm : 2 ≤ M ∧ M≤n)
    (short : L+M<2*n)
    (a b : ℤ) (low : -(2*(n:ℤ)) ≤ (2*b+M)-(2*a+L)) (high : (2*b+M)-(2*a+L) ≤ 2*n) :
    cross n (a,a+L) (b,b+M) = true ↔
      (a<b ∧ b<a+L ∧ a+L<b+M) ∨ (b<a ∧ a<b+M ∧ b+M<a+L) := by
  let N : ℤ := 2*n
  have rem (z : ℤ) (hz : -N<z ∧ z<N) : z%N = if z<0 then z+N else z := by
    split_ifs with neg
    · calc
        _ = (z+N)%N := by simp
        _ = _ := Int.emod_eq_of_lt (by omega) (by omega)
    · exact Int.emod_eq_of_lt (by omega) hz.2
  have lo : -N+L < b-a := by dsimp [N]; omega
  have hi : b+M-a < N := by dsimp [N]; omega
  have h₁ := rem (b-a) (by dsimp [N] at *; omega)
  have h₂ := rem (b+M-a) (by dsimp [N] at *; omega)
  have mod_form (x y : ℤ) : Int.emod x y = x%y := rfl
  simp only [cross,inArc,outArc,mod_form,add_sub_cancel_left,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq]
  change ((0<(b-a)%N ∧ (b-a)%N<(L:ℤ)%N) ∧ (L:ℤ)%N<(b+M-a)%N) ∨
    ((0<(b+M-a)%N ∧ (b+M-a)%N<(L:ℤ)%N) ∧ (L:ℤ)%N<(b-a)%N) ↔ _
  rw [h₁,h₂,Int.emod_eq_of_lt (by omega : 0 ≤ (L:ℤ)) (by dsimp [N]; omega)]
  split_ifs <;> dsimp [N] at * <;> omega

private theorem side_lift {n : ℕ} (E : PE) {a : ℤ} (h : a ≡ ppos E [ZMOD (n:ℤ)]) :
    ∃ s : Bool, a ≡ DNM4AAux.sideStart n E s [ZMOD 2*(n:ℤ)] := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp (h.trans ((show wrep n E ≡ ppos E [ZMOD (n:ℤ)] from
    DNM1Aux.rep_mod n E).symm))
  by_cases even : k%2=0
  · refine ⟨false,Int.modEq_iff_dvd.mpr ⟨k/2,?_⟩⟩
    change wrep n E+0-a = _
    rw [add_zero,hk]
    nth_rw 1 [show k=2*(k/2) by omega]; ring
  · refine ⟨true,Int.modEq_iff_dvd.mpr ⟨k/2+1,?_⟩⟩
    calc
      _ = (wrep n E-a)+n := by dsimp [DNM4AAux.sideStart]; ring
      _ = (n:ℤ)*(k+1) := by rw [hk]; ring
      _ = _ := by rw [show k+1=2*(k/2+1) by omega]; ring

private theorem aligned_mod (n : ℕ) (E G : PE) (s t : Bool) :
    DNM4AAux.sideStart n G t ≡ DNM4AAux.aligned n E G s t [ZMOD 2*(n:ℤ)] := by
  let A := DNM4AAux.center n E
  let B := DNM4AAux.center n G
  refine Int.modEq_iff_dvd.mpr ⟨if s=t then 0 else if s then (if B≤A then 1 else 0)
    else (if B≤A then 0 else -1),?_⟩
  cases s <;> cases t <;> by_cases hb : B≤A <;>
    simp [DNM4AAux.aligned,DNM4AAux.sideStart,DNM4AAux.off,DNM4AAux.offset,← show
      A = DNM4AAux.center n E from rfl,← show B = DNM4AAux.center n G from rfl,hb] <;> ring

theorem compatible_of_far_intervals {n v w L M : ℕ} (hn : 4 ≤ n)
    (he : PE.P v L ∈ polyElems n) (hg : PE.P w M ∈ polyElems n)
    (lam : ∀ s t : Bool, far n (.P w M) t ⊆ far n (.P v L) s ∨
      far n (.P v L) s ⊆ far n (.P w M) t ∨ Disjoint (far n (.P w M) t) (far n (.P v L) s)) :
    polyCompat n (.P v L) (.P w M) = true := by
  let E := PE.P v L
  let G := PE.P w M
  have raw (u K : ℕ) (g : ℤ × ℤ) (h : g ∈ chords n (.P u K)) :
      ∃ a : ℤ, g=(a,a+K) ∧ a ≡ u [ZMOD (n:ℤ)] := by
    simp [chords] at h
    rcases h with rfl|rfl
    · exact ⟨_,rfl,Int.ModEq.refl _⟩
    · exact ⟨_,rfl,by simp [Int.ModEq]⟩
  simp only [polyCompat,List.all_eq_true,Bool.not_eq_true']
  intro g hg' k hk
  obtain ⟨a,rfl,ha⟩ := raw _ _ _ hg'
  obtain ⟨b,rfl,hb⟩ := raw _ _ _ hk
  obtain ⟨s,sa⟩ := side_lift E ha
  obtain ⟨t,sb⟩ := side_lift G hb
  rw [DNM4AAux.cross_congr (L := L) (M := M) sa (sb.trans (aligned_mod n E G s t))]
  obtain ⟨h₁,h₂,h₃⟩ := DNM4AAux.boxes hn (DNM4AAux.short_of he rfl) (DNM4AAux.short_of hg rfl) s t
  have l := lam s t
  rw [h₁,h₂,h₃] at l
  have p := DNM4AAux.placement hn E G s t
  have e := (DNM1Aux.p_mem.mp he).2
  have f := (DNM1Aux.p_mem.mp hg).2
  have law := ordinary_cross hn (L := L) (M := M) ⟨e.1,by omega⟩ ⟨f.1,by omega⟩ (by omega) _ _ p.1 p.2
  let a := DNM4AAux.sideStart n E s
  let b := DNM4AAux.aligned n E G s t
  change (a≤b ∧ b+M≤a+L) ∨ (b≤a ∧ a+L≤b+M) ∨ (b+M≤a ∨ a+L≤b) at l
  by_contra! no
  have bad : (a<b ∧ b<a+L ∧ a+L<b+M) ∨ (b<a ∧ a<b+M ∧ b+M<a+L) :=
    law.mp (by simpa using no)
  omega

/-- Distinct compatible chord pairs of one length have disjoint far arcs
in every sign. Their full concrete pair test is unsigned support disjointness. -/
theorem equal_chord_face (bij : BIJ) (polys : POLYS) (fz : FZD)
    {n v w L : ℕ} (hn : 4 ≤ n) (hv : PE.P v L ∈ polyElems n) (hw : PE.P w L ∈ polyElems n)
    (ne : v ≠ w) (hc : IsCompat n {.P v L, .P w L}) (Y Z : Vec n)
    (sy : IsFace n {(Theta n (.P v L),Y)}) (sz : IsFace n {(Theta n (.P w L),Z)}) :
    IsFace n {(Theta n (.P v L),Y),(Theta n (.P w L),Z)} ↔ ∀ i, Y i=0 ∨ Z i=0 := by
  classical
  let E := PE.P v L
  let G := PE.P w L
  have sep : G ≠ E := by simpa [E,G] using ne.symm
  let y := fun a => if a=E then Y else Z
  let f := ({E,G} : Finset PE)
  have hf : f ⊆ polyElems n := Finset.insert_subset hv (Finset.singleton_subset_iff.mpr hw)
  have ch : ∀ a ∈ f, isChord a=true := by intro a h; simp [f] at h; rcases h with rfl|rfl <;> rfl
  have yesE : E ∈ f := by simp [f]
  have yesG : G ∈ f := by simp [f]
  have yy : cfg n f y = {(Theta n E,Y),(Theta n G,Z)} := by simp [cfg,f,y,sep]
  have vy : (∀ i, Y i=0 ∨ Y i=2 ∨ Y i= -2) ∧ _ := (singleton_chord_iff bij hn hv rfl Y).mp sy
  have vz : (∀ i, Z i=0 ∨ Z i=2 ∨ Z i= -2) ∧ _ := (singleton_chord_iff bij hn hw rfl Z).mp sz
  rw [← yy,unitProof_VECC bij polys fz n hn f hf ch hc y]
  constructor
  · rintro ⟨_,rule⟩ i
    have dis (s t : Bool) : Disjoint (far n G t) (far n E s) := by
      rcases DNM4AAux.laminar fz hn hf ch hc yesE yesG s t with sub|sub|d
      · exact (distinct_equal_chords hn hv hw ne s t sub).elim
      · exact (distinct_equal_chords hn hw hv ne.symm t s sub).elim
      · exact d
    have a := (rule E yesE G yesG false false).2 (dis false false) i
    have b := (rule E yesE G yesG true false).2 (dis true false) i
    rcases vy.1 i with h|h|h <;> rcases vz.1 i with k|k|k <;> simp_all [lab,y]
  · intro avoid
    have singles (H) (hh : H ∈ f) : L1 n {H} y ∧ L2 n {H} y := by
      apply (unitProof_VECC bij polys fz n hn {H} (Finset.singleton_subset_iff.mpr (hf hh))
        (by simpa using ch H hh) (singleton_compat n H) y).mp
      rcases Finset.mem_insert.mp hh with rfl|hh
      · simpa [cfg,y] using sy
      · obtain rfl := Finset.mem_singleton.mp hh
        simpa [cfg,y,sep] using sz
    refine ⟨fun a ha => (singles a ha).1 _ (by simp),?_⟩
    intro a ha b hb s t
    by_cases eq : a=b
    · subst b; exact (singles a ha).2 _ (by simp) _ (by simp) s t
    have cross (a b : PE) (na : ¬ far n b t ⊆ far n a s)
        (nz : ∀ i, y a i=0 ∨ y b i=0) :
        (far n b t ⊆ far n a s → lsub (lab (y b) t) (lab (y a) s)) ∧
          (Disjoint (far n b t) (far n a s) → ldisj (lab (y b) t) (lab (y a) s)) := by
      refine ⟨fun h => (na h).elim,?_⟩
      intro _ i hi
      rcases nz i with h|h
      · simpa [lab,h] using Ne.symm hi
      · simp [lab,h] at hi
    have mem (a) (h : a ∈ f) : a=E ∨ a=G := by simpa [f] using h
    rcases mem _ ha with rfl|rfl <;> rcases mem _ hb with rfl|rfl
    · exact (eq rfl).elim
    · apply cross E G (distinct_equal_chords hn hv hw ne s t)
      simpa only [y,if_pos rfl,if_neg sep] using avoid
    · apply cross G E (distinct_equal_chords hn hw hv ne.symm s t)
      intro i
      simpa only [y,if_pos rfl,if_neg sep] using (avoid i).symm
    · exact (eq rfl).elim

private theorem centered_sides {n v w L M : ℕ} (hn : 4 ≤ n)
    (he : PE.P v L ∈ polyElems n) (hg : PE.P w M ∈ polyElems n)
    (a : midpoint n (.P v L) = 0) (b : midpoint n (.P w M) = 0) (s t : Bool) :
    (far n (.P w M) t ⊆ far n (.P v L) s ↔ s=t ∧ M≤L) ∧
      (Disjoint (far n (.P w M) t) (far n (.P v L) s) ↔ s≠t) := by
  obtain ⟨sub,dis⟩ := chord_intervals hn he hg rfl rfl s t
  have h₁ := (DNM1Aux.p_mem.mp he).2
  have h₂ := (DNM1Aux.p_mem.mp hg).2
  rw [sub,dis,a,b]
  cases s <;> cases t <;> simp [plen,abs_of_nonneg] <;> omega

@[simp] private theorem chord_lab_pos {n : ℕ} (X : Vec n) : lab ((2:ℤ) • X) false = X := by
  funext i; simp [lab,Pi.smul_apply,smul_eq_mul]

@[simp] private theorem chord_lab_neg {n : ℕ} (X : Vec n) : lab ((2:ℤ) • X) true = -X := by
  funext i; simp [lab,Pi.smul_apply,smul_eq_mul]

private theorem signed_nesting {n : ℕ} {X Y : Vec n} (h : lsub X Y) :
    lsub (-X) (-Y) ∧ ldisj (-X) Y ∧ ldisj X (-Y) ∧ ldisj Y (-X) ∧ ldisj (-Y) X := by
  have forward (i) := h i
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro i hi <;> have h := forward i <;>
    simp only [Pi.neg_apply] at * <;> omega

/-- Pair comparison for two distinct nested F-cuts. -/
theorem centered_chord_face (bij : BIJ) (polys : POLYS) (fz : FZD) {n v w L M : ℕ}
    (hn : 4 ≤ n) (he : PE.P v L ∈ polyElems n) (hg : PE.P w M ∈ polyElems n)
    (a : midpoint n (.P v L)=0) (b : midpoint n (.P w M)=0) (lt : L<M)
    (X Y : Vec n) (sx : IsFace n {(Theta n (.P v L),(2:ℤ) • X)})
    (sy : IsFace n {(Theta n (.P w M),(2:ℤ) • Y)}) :
    IsFace n {(Theta n (.P v L),(2:ℤ) • X),(Theta n (.P w M),(2:ℤ) • Y)} ↔ lsub X Y := by
  let E := PE.P v L
  let G := PE.P w M
  have off : E≠G := by intro h; have := PE.P.inj h; omega
  have geom := centered_sides hn he hg a b
  have back := centered_sides hn hg he b a
  have forwardPC := compatible_of_far_intervals hn he hg (fun s t => by
    by_cases st : s=t
    · exact Or.inr (Or.inl ((back t s).1.mpr ⟨st.symm,lt.le⟩))
    · exact Or.inr (Or.inr ((geom s t).2.mpr st)))
  have reversePC := compatible_of_far_intervals hn hg he (fun s t => by
    by_cases st : s=t
    · exact Or.inl ((back s t).1.mpr ⟨st,lt.le⟩)
    · exact Or.inr (Or.inr ((back s t).2.mpr st)))
  have comp : IsCompat n {E,G} := by
    intro i hi j hj ne
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · exact (ne rfl).elim
    · exact (fz n hn E he G hg ne).mpr forwardPC
    · exact (fz n hn G hg E he ne).mpr reversePC
    · exact (ne rfl).elim
  rw [two_chord_face bij polys fz hn he hg rfl rfl off _ _ sx sy]
  constructor
  · rintro ⟨_,_,rules⟩
    simpa only [chord_lab_pos] using (rules false false).1 ((back false false).1.mpr ⟨rfl,lt.le⟩)
  · intro sub
    obtain ⟨both,d₁,d₂,d₃,d₄⟩ := signed_nesting sub
    refine ⟨comp,?_,?_⟩ <;> intro s t
    · rw [(geom s t).1,(geom s t).2]
      cases s <;> cases t <;> simp only [chord_lab_pos,chord_lab_neg] <;> simp_all
    · rw [(back s t).1,(back s t).2]
      cases s <;> cases t <;> simp only [chord_lab_pos,chord_lab_neg] <;> simp_all

theorem singleton_diameter_iff (bij : BIJ) {n : ℕ} (hn : 4 ≤ n) {v c : ℕ}
    (hE : PE.D v c ∈ polyElems n) (y : Vec n) :
    IsFace n {(Theta n (.D v c),y)} ↔ (∀ i, y i=1 ∨ y i= -1) ∧
      DNM4B.nneg y % 2 = DNM4B.nneg (xtwo n (.D v c)) % 2 := by
  have full := DNM4BAux.diameter_full hn v c
  let X := xtwo n (.D v c)
  rw [singleton_face_iff bij hn hE]
  constructor
  · rintro ⟨u,hu,rfl⟩
    refine ⟨fun i => ?_,(DNM4BAux.parity_iff u _ full).mpr hu⟩
    rcases full (u.1.symm i) with h|h <;> cases s : u.2 i <;> simp [spAct,s,h]
  · rintro ⟨hy,par⟩
    let u : SPerm n := (Equiv.refl _,fun i => decide (y i ≠ X i))
    have act : y = spAct u X := by
      funext i
      rcases hy i with h|h <;> rcases full i with g|g <;>
        change X i = _ at g <;> simp [spAct,u,g,h]
    exact ⟨u,(DNM4BAux.parity_iff u _ full).mp (act ▸ par),act⟩

theorem singleton_atom_iff (bij : BIJ) (polys : POLYS) (td : TRANSDIM)
    {n : ℕ} (hn : 4 ≤ n) {w : SPerm n} (hw : IsEven w) {E : PE} (hE : E ∈ polyElems n)
    (y : Vec n) :
    AtomC.mk {(Theta n E,y)} ∈ atomsC n .S w ↔
      IsFace n {(Theta n E,y)} ∧ Ref n .S E = E ∧ eps n .S E • spAct w y = y := by
  classical
  let p := (Theta n E,y)
  have tr := (polys bij n hn).1 Fold.S E hE
  have fixed : gAct n .S w p = p ↔ Ref n .S E = E ∧ eps n .S E • spAct w y = y := by
    change (Fmap n .S (Theta n E),sF n .S (Theta n E) • spAct w y) = _ ↔ _
    rw [tr.2.1,tr.2.2,Prod.mk.injEq]
    exact and_congr ⟨(bij n hn).2.1 tr.1 hE,congrArg _⟩ Iff.rfl
  constructor
  · intro ha
    have h := Finset.mem_filter.mp (mem_atoms_iff.mp ha)
    have f : gAct n .S w p = p := by simpa [gImg,p] using h.2.2.1
    exact ⟨((td bij polys n hn .S w hw).1 _).mp h.1, fixed.mp f⟩
  · rintro ⟨face, h₁,h₂⟩
    have f := fixed.mpr ⟨h₁,h₂⟩
    have pair := atom_pair_of_square bij polys td hn (F := .S) hw p ((congrArg (gAct n .S w) f).trans f)
      (show IsFace n {p,gAct n .S w p} by simpa only [f,Finset.insert_eq_of_mem (Finset.mem_singleton_self _)] using face)
    simpa only [f,Finset.insert_eq_of_mem (Finset.mem_singleton_self _)] using pair

theorem ref_fixed_iff (bij : BIJ) (polys : POLYS) {n : ℕ} (hn : 4 ≤ n)
    (ho : n%2=1) {E : PE} (hE : E ∈ polyElems n) :
    Ref n .S E = E ↔ midpoint n E = 0 ∨ midpoint n E = n := by
  have hb := midpoint_bounds hn E
  have hm := ref_midpoint hn E
  constructor
  · intro h
    rw [h] at hm
    split_ifs at hm <;> omega
  · intro h
    have eq : midpoint n (Ref n .S E) = midpoint n E := by
      rw [hm]; split_ifs <;> omega
    unfold midpoint at eq
    rw [ref_length] at eq
    have same : wrep n (Ref n .S E) = wrep n E := by omega
    have bound {G : PE} (hg : G ∈ polyElems n) : ppos G < n := by
      cases G with
      | P => exact (DNM1Aux.p_mem.mp hg).1
      | D => exact (DNM1Aux.d_mem.mp hg).1
    have pos := DNM1Aux.same_pos (bound ((polys bij n hn).1 .S E hE).1) (bound hE) same
    cases E with
    | P => exact congrArg (fun v => PE.P v _) pos
    | D v c =>
      simpa [ppos,Ref,swapCol,show ¬ n%2=0 by omega] using congrArg (fun v => PE.D v c) pos

theorem ref_ref (bij : BIJ) (polys : POLYS) {n : ℕ} (hn : 4 ≤ n) (ho : n%2=1)
    {E : PE} (he : E ∈ polyElems n) : Ref n .S (Ref n .S E) = E := by
  have poly := (polys bij n hn).1 Fold.S
  have m := midpoint_bounds hn E
  have eq : midpoint n (Ref n .S (Ref n .S E)) = midpoint n E := by
    rw [ref_midpoint hn, ref_midpoint hn]
    split_ifs <;> omega
  unfold midpoint at eq
  simp only [ref_length] at eq
  have rep : wrep n (Ref n .S (Ref n .S E)) = wrep n E := by omega
  have bound {G : PE} (hg : G ∈ polyElems n) : ppos G < n := by
    cases G with
    | P => exact (DNM1Aux.p_mem.mp hg).1
    | D => exact (DNM1Aux.d_mem.mp hg).1
  have pos := DNM1Aux.same_pos (bound (poly _ (poly _ he).1).1) (bound he) rep
  cases E with
  | P => exact congrArg (fun v => PE.P v _) pos
  | D v c =>
    simpa [ppos,Ref,swapCol,show ¬ n%2=0 by omega] using congrArg (fun v => PE.D v c) pos

theorem act_root_label (bij : BIJ) (polys : POLYS) {n : ℕ} (hn : 4 ≤ n) (w : SPerm n)
    {E : PE} (he : E ∈ polyElems n) (y : Vec n) :
    gAct n .S w (Theta n E,y) = (Theta n (Ref n .S E),eps n .S E • spAct w y) := by
  have h := ((polys bij n hn).1 .S E he).2
  simp [gAct,h.1,h.2]

theorem double_action (bij : BIJ) (polys : POLYS) {n : ℕ} (hn : 4 ≤ n) (ho : n%2=1)
    (w : SPerm n) {E : PE} (he : E ∈ polyElems n) (y : Vec n) :
    gAct n .S w (gAct n .S w (Theta n E,y)) = (Theta n E,spAct w (spAct w y)) := by
  rw [act_root_label bij polys hn w he,act_root_label bij polys hn w (((polys bij n hn).1 .S E he).1),
    ref_ref bij polys hn ho he]
  congr 1
  change eps n .S (Ref n .S E) • spAct w (eps n .S E • spAct w y) = spAct w (spAct w y)
  rw [ref_sign hn,ref_sign hn,ref_midpoint hn]
  have hb := midpoint_bounds hn E
  by_cases mid : midpoint n E=0
  · simp [mid]
  · have ne : 2*(n:ℤ) - midpoint n E ≠ 0 := by omega
    simp only [mid,ne,if_false,neg_one_smul]
    funext i
    simp [spAct,Pi.neg_apply]

theorem act_square (bij : BIJ) (polys : POLYS) {n : ℕ} (hn : 4 ≤ n) (ho : n%2=1)
    (w : SPerm n) {E : PE} (he : E ∈ polyElems n) (y : Vec n) (hy : spAct w (spAct w y) = y) :
    gAct n .S w (gAct n .S w (Theta n E,y)) = (Theta n E,y) := by
  rw [double_action bij polys hn ho w he,hy]

/-- Both the existence of an F-cut atom and the exclusion of the T-end.
The length fixes the support size of the raw chord label. -/
theorem fixed_chord_atoms (bij : BIJ) (polys : POLYS) (td : TRANSDIM)
    (p e : List ℕ) (hn : 4 ≤ rk p [] e) (ho : rk p [] e % 2 = 1)
    {v L : ℕ} (hE : PE.P v L ∈ polyElems (rk p [] e)) (y : Vec (rk p [] e)) :
    AtomC.mk {(Theta (rk p [] e) (.P v L),y)} ∈ atomsC (rk p [] e) .S (stdRep p [] e) ↔
      midpoint (rk p [] e) (.P v L) = 0 ∧ (∀ i, y i=0 ∨ y i=2 ∨ y i= -2) ∧
      (Finset.univ.filter fun i => y i ≠ 0).card = L-1 ∧ spAct (stdRep p [] e) y = y := by
  rw [singleton_atom_iff bij polys td hn (stdRep_even p e) hE,
    singleton_chord_iff bij hn hE rfl,ref_fixed_iff bij polys hn ho hE,ref_sign hn]
  change ((_ ∧ (Finset.univ.filter fun i => y i ≠ 0).card = L-1) ∧ _) ↔ _
  by_cases mid : midpoint (rk p [] e) (.P v L) = 0
  · simp [mid,and_assoc]
  · simp only [mid, false_or, if_false, false_and, iff_false]
    rintro ⟨⟨_,cnt⟩,top,fix⟩
    have anti : spAct (stdRep p [] e) y = (-1 : ℤ) • y := by
      calc
        _ = ((-1 : ℤ) * (-1)) • spAct (stdRep p [] e) y := by norm_num
        _ = (-1 : ℤ) • y := by rw [mul_smul, fix]
    have even := antistable_even p e y anti
    rw [cnt] at even
    have len := (DNM1Aux.p_mem.mp hE).2.1
    change 2 * wrep (rk p [] e) (.P v L) + (L:ℤ) - 3 = (rk p [] e : ℤ) at top
    omega

theorem fixed_diameter_atoms (bij : BIJ) (polys : POLYS) (td : TRANSDIM)
    (p e : List ℕ) (hn : 4 ≤ rk p [] e) (ho : rk p [] e % 2 = 1)
    {v c : ℕ} (hE : PE.D v c ∈ polyElems (rk p [] e)) (y : Vec (rk p [] e)) :
    AtomC.mk {(Theta (rk p [] e) (.D v c),y)} ∈ atomsC (rk p [] e) .S (stdRep p [] e) ↔
      midpoint (rk p [] e) (.D v c) = 0 ∧ (∀ i, y i=1 ∨ y i= -1) ∧
      DNM4B.nneg y % 2 = DNM4B.nneg (xtwo (rk p [] e) (.D v c)) % 2 ∧
      spAct (stdRep p [] e) y = y := by
  rw [singleton_atom_iff bij polys td hn (stdRep_even p e) hE,
    singleton_diameter_iff bij hn hE,ref_fixed_iff bij polys hn ho hE,ref_sign hn]
  have never : midpoint (rk p [] e) (.D v c) ≠ rk p [] e := by
    change 2 * wrep (rk p [] e) (.D v c) + (rk p [] e : ℤ) - 3 ≠ (rk p [] e : ℤ)
    omega
  by_cases mid : midpoint (rk p [] e) (.D v c) = 0 <;> simp [mid,never,and_assoc]

private def cutPos (n L : ℕ) : ℕ := (((3-(L:ℤ))/2) % n).toNat

theorem canonical_member (bij : BIJ) (polys : POLYS) (td : TRANSDIM) {p e : List ℕ}
    (hn : 4 ≤ rk p [] e) (odd : rk p [] e % 2 = 1)
    {A : AtomC (rk p [] e)} (ha : A ∈ atomsC (rk p [] e) .S (stdRep p [] e)) :
    ∃ E ∈ polyElems (rk p [] e), ∃ y : Vec (rk p [] e),
      (Theta (rk p [] e) E,y) ∈ A.val ∧ midpoint (rk p [] e) E < rk p [] e := by
  classical
  let n := rk p [] e
  let w := stdRep p [] e
  have hw := stdRep_even p e
  have h := Finset.mem_filter.mp (mem_atoms_iff.mp ha)
  have face := ((td bij polys _ hn .S w hw).1 _).mp h.1
  obtain ⟨z,hz⟩ := h.2.1
  obtain ⟨E,he,y,eq⟩ : ∃ E ∈ polyElems n, ∃ y, z = (Theta n E,y) := by
    obtain ⟨f,hf,_,u,_,eq⟩ := face
    have mem := eq ▸ hz
    obtain ⟨E,he,hzE⟩ := Finset.mem_image.mp mem
    exact ⟨E,hf he,_,hzE.symm⟩
  subst z
  have closed : gAct n .S w (Theta n E,y) ∈ A.val := h.2.2.1 ▸ Finset.mem_image_of_mem _ hz
  by_cases lt : midpoint n E < n
  · exact ⟨E,he,y,hz,lt⟩
  have tr := act_root_label bij polys hn w he y
  by_cases top : midpoint n E = n
  · have rr := (ref_fixed_iff bij polys hn odd he).mpr (Or.inr top)
    have same : gAct n .S w (Theta n E,y) = (Theta n E,y) :=
      face_inj_fst bij hn face closed hz (by rw [tr,rr])
    have shape := atom_eq_pair bij polys td hn hw ha hz
    rw [same,Finset.insert_eq_of_mem (Finset.mem_singleton_self _)] at shape
    have at' : AtomC.mk {(Theta n E,y)} ∈ atomsC n .S w := by
      have eq : A = AtomC.mk {(Theta n E,y)} := by cases A; exact congrArg AtomC.mk shape
      exact eq ▸ ha
    cases E with
    | P v L =>
      have zero := ((fixed_chord_atoms bij polys td p e hn odd he y).mp at').1
      dsimp only [n] at top; omega
    | D v c =>
      have zero := ((fixed_diameter_atoms bij polys td p e hn odd he y).mp at').1
      dsimp only [n] at top; omega
  · rw [tr] at closed
    refine ⟨Ref n .S E,((polys bij n hn).1 .S E he).1,_,closed,?_⟩
    rw [ref_midpoint hn]
    dsimp only [n] at lt top ⊢
    split_ifs <;> omega

theorem canonical_member_unique (bij : BIJ) (polys : POLYS) (td : TRANSDIM)
    {n : ℕ} (hn : 4 ≤ n) (odd : n%2=1) {w : SPerm n} (hw : IsEven w)
    {A : AtomC n} (ha : A ∈ atomsC n .S w) {E G : PE} (he : E ∈ polyElems n) (hg : G ∈ polyElems n)
    (le : midpoint n E < n) (lg : midpoint n G < n) {y z : Vec n}
    (hy : (Theta n E,y) ∈ A.val) (hz : (Theta n G,z) ∈ A.val) : E=G ∧ y=z := by
  classical
  have inj := (bij n hn).2.1
  have h := Finset.mem_filter.mp (mem_atoms_iff.mp ha)
  have face := ((td bij polys n hn .S w hw).1 _).mp h.1
  have eq : E=G := by
    rw [atom_eq_pair bij polys td hn hw ha hy,act_root_label bij polys hn w he] at hz
    rcases Finset.mem_insert.mp hz with eq | other
    · exact inj he hg (congrArg Prod.fst eq).symm
    · have rr : G = Ref n .S E := inj hg (((polys bij n hn).1 .S E he).1)
        (congrArg Prod.fst (Finset.mem_singleton.mp other))
      rw [rr,ref_midpoint hn] at lg
      have mid : midpoint n E = 0 := by split_ifs at lg <;> omega
      exact ((ref_fixed_iff bij polys hn odd he).mpr (Or.inl mid)).symm.trans rr.symm
  exact ⟨eq,congrArg Prod.snd (face_inj_fst bij hn face hy hz (congrArg (Theta n) eq))⟩

theorem orbit_label_data (bij : BIJ) (polys : POLYS) (td : TRANSDIM) {n : ℕ}
    (hn : 4 ≤ n) (ho : n%2=1) {w : SPerm n} (hw : IsEven w) {A : AtomC n}
    (ha : A ∈ atomsC n .S w) {E : PE} (he : E ∈ polyElems n) (Y : Vec n)
    (hY : (Theta n E,Y) ∈ A.val) :
    spAct w (spAct w Y) = Y ∧ IsCompat n {E,Ref n .S E} ∧
      A.val = {(Theta n E,Y),(Theta n (Ref n .S E),eps n .S E • spAct w Y)} ∧
      IsFace n A.val := by
  classical
  have tr := act_root_label bij polys hn w he Y
  have info := Finset.mem_filter.mp (mem_atoms_iff.mp ha)
  have face := ((td bij polys _ hn .S w hw).1 _).mp info.1
  have square := square_on_face bij polys td hn hw face info.2.2.1 hY
  rw [double_action bij polys hn ho w he] at square
  have shape := atom_eq_pair bij polys td hn hw ha hY
  rw [tr] at shape
  refine ⟨congrArg Prod.snd square,?_,shape,face⟩
  obtain ⟨f,hf,hcomp,u,_,eq⟩ := face
  have sub : {E,Ref n .S E} ⊆ f := by
    have belongs (G : PE) (hg : G ∈ polyElems n) (z : Vec n) (hz : (Theta n G,z) ∈ A.val) : G ∈ f := by
      rw [eq] at hz
      obtain ⟨H,hH,e⟩ := Finset.mem_image.mp hz
      exact (bij n hn).2.1 (hf hH) hg (congrArg Prod.fst e) ▸ hH
    exact Finset.insert_subset (belongs E he Y hY)
      (Finset.singleton_subset_iff.mpr (belongs _ (((polys bij n hn).1 .S E he).1)
        (eps n .S E • spAct w Y) (by rw [shape]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  exact fun a h b k => hcomp a (sub h) b (sub k)

theorem diameter_frames_opposite {n v : ℕ} (hn : 4 ≤ n) (hv : v<n) :
    DNM4B.nneg (xtwo n (.D v 0)) % 2 ≠ DNM4B.nneg (xtwo n (.D v 1)) % 2 := by
  let E := PE.D v 0
  let G := PE.D v 1
  have hf : {E,G} ⊆ polyElems n :=
    Finset.insert_subset (DNM1Aux.d_mem.mpr ⟨hv,by decide⟩)
      (Finset.singleton_subset_iff.mpr (DNM1Aux.d_mem.mpr ⟨hv,by decide⟩))
  obtain ⟨s,k,flip,same,_⟩ := DNM4BAux.frame_B hn hf v (by simp [E]) (by simp [G])
  let u : SPerm n := (Equiv.refl _,fun i => decide (i=k))
  have eq : xtwo n G = spAct u (xtwo n E) := by
    funext i
    by_cases h : i=k
    · subst i
      cases s <;> simp [DNM4B.labD] at flip <;> simp [spAct,u,G,E] <;> omega
    · have he := same i h
      cases s <;> simp [DNM4B.labD] at he <;> simp [spAct,u,G,E,h] <;> omega
  have odd : ¬ IsEven u := by
    have eq : (Finset.univ.filter fun i : Fin n => decide (i=k) = true) = {k} := by ext; simp
    change ¬ (Finset.univ.filter fun i : Fin n => decide (i=k) = true).card % 2 = 0
    rw [eq,Finset.card_singleton] <;> decide
  intro h
  apply odd
  apply (DNM4BAux.parity_iff u _ (DNM4BAux.diameter_full hn v 0)).mp
  exact eq ▸ h.symm

def parityColor (n v : ℕ) (y : Vec n) : ℕ :=
  if DNM4B.nneg y % 2 = DNM4B.nneg (xtwo n (.D v 0)) % 2 then 0 else 1

theorem parityColor_unique {n v : ℕ} (hn : 4 ≤ n) (hv : v<n) (y : Vec n) (c : ℕ) (hc : c<2) :
    DNM4B.nneg y % 2 = DNM4B.nneg (xtwo n (.D v c)) % 2 ↔ c = parityColor n v y := by
  have h := diameter_frames_opposite hn hv
  have alt : DNM4B.nneg y % 2 = DNM4B.nneg (xtwo n (.D v 1)) % 2 ↔
      DNM4B.nneg y % 2 ≠ DNM4B.nneg (xtwo n (.D v 0)) % 2 := by
    have h₀ := Nat.mod_lt (DNM4B.nneg y) (by decide : 0<2)
    have h₁ := Nat.mod_lt (DNM4B.nneg (xtwo n (.D v 0))) (by decide : 0<2)
    have h₂ := Nat.mod_lt (DNM4B.nneg (xtwo n (.D v 1))) (by decide : 0<2)
    omega
  rcases (show c=0 ∨ c=1 by omega) with rfl|rfl
  · by_cases eq : DNM4B.nneg y % 2 = DNM4B.nneg (xtwo n (.D v 0)) % 2 <;> simp [parityColor,eq]
  · rw [alt]
    by_cases eq : DNM4B.nneg y % 2 = DNM4B.nneg (xtwo n (.D v 0)) % 2 <;> simp [parityColor,eq]

def diameterPoint (p e : List ℕ) (Ppo : Fin p.length → Option Bool)
    (Ppe Qpe : Fin e.length → Option Bool) : Vec (rk p [] e) × Vec (rk p [] e) :=
  let n := rk p [] e
  let v := cutPos n (tau p e Ppo Ppe)
  let y := labelVector p e 1 (rowLabel p e Ppo Ppe) +
    labelVector p e (-1) (rowLabel p e (fun _ => none) Qpe)
  (Theta n (.D v (parityColor n v y)),y)

def capPoint (p e : List ℕ) (al : ℕ) (I : Fin e.length → Option (Bool × Bool)) :
    Vec (rk p [] e) × Vec (rk p [] e) :=
  let n := rk p [] e
  let v := ((al+3)/2) % n
  let L := capU e I / 2 + 1
  (Theta n (.P v L),(2:ℤ) • itemVector p e (rowLabel p e (fun _ => none) I))

theorem diameter_labels_injective {p e : List ℕ} (hp : ∀ x ∈ p, x%2=1)
    (he : ∀ x ∈ e, x%2=0 ∧ 0<x) {A B C A' B' C'}
    (eq : (diameterPoint p e A B C).2 = (diameterPoint p e A' B' C').2) :
    A=A' ∧ B=B' ∧ C=C' := by
  have po (k : Fin p.length) : A k=A' k := by
    let b := rowIndex p e (.inl k)
    let j : Fin ((rowLens p [] e).get b) := ⟨0,row_positive hp he b⟩
    apply letter_injective
    simpa [diameterPoint,Pi.add_apply,b,j,letter] using congrFun eq (rowSlot p e b j)
  have pe (k : Fin e.length) : B k=B' k ∧ C k=C' k := by
    let b := rowIndex p e (.inr k)
    let m := (rowLens p [] e).get b
    have two : 2 ≤ m := by
      have := he (e.get k) (List.get_mem ..)
      change 2 ≤ (rowLens p [] e).get (rowIndex p e (.inr k))
      rw [rowLen_right]; omega
    let j₀ : Fin m := ⟨0,by omega⟩
    let j₁ : Fin m := ⟨1,by omega⟩
    have e₀ := congrFun eq (rowSlot p e b j₀)
    have e₁ := congrFun eq (rowSlot p e b j₁)
    simp [diameterPoint,b,j₀,j₁,Pi.add_apply] at e₀ e₁
    exact ⟨letter_injective (by omega),letter_injective (by omega)⟩
  exact ⟨funext po,funext (fun k => (pe k).1),funext (fun k => (pe k).2)⟩

theorem cut_geometry {n L : ℕ} (hn : 4 ≤ n) (odd : L%2=1) (hl : 2 ≤ L) (hh : L+1 ≤ n) :
    PE.P (cutPos n L) L ∈ polyElems n ∧ midpoint n (.P (cutPos n L) L) = 0 := by
  let x : ℤ := (3-(L:ℤ))/2
  have hx : 2*x + L = 3 := by dsimp [x]; omega
  have lb := Int.emod_nonneg x (show (n:ℤ) ≠ 0 by omega)
  have ub := Int.emod_lt_of_pos x (show 0 < (n:ℤ) by omega)
  refine ⟨DNM1Aux.p_mem.mpr ⟨by change (x % n).toNat < n; omega,hl,by omega⟩,?_⟩
  have eq : x ≡ ppos (.P (cutPos n L) L) [ZMOD (n:ℤ)] := by
    change x%n = ((x%n).toNat : ℤ)%n
    rw [Int.toNat_of_nonneg lb,Int.emod_emod]
  have rep := rep_of_bounds (.P (cutPos n L) L) eq (by change 3 ≤ 2*x+L; omega)
    (by change 2*x+L ≤ 2*n+2; omega)
  simpa [midpoint,rep,plen] using sub_eq_zero.mpr hx

def fPoint (p e : List ℕ) (A : Fin p.length → Option Bool) (B : Fin e.length → Option Bool) :
    Vec (rk p [] e) × Vec (rk p [] e) :=
  let L := levF p e A B
  (Theta (rk p [] e) (.P (cutPos (rk p [] e) L) L),
    (2:ℤ) • labelVector p e 1 (rowLabel p e A B))

theorem fPoint_atom (bij : BIJ) (polys : POLYS) (td : TRANSDIM) {p e : List ℕ}
    (hp : ∀ x ∈ p, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x) (ha : p.length%2=1) (hn : 4 ≤ rk p [] e)
    (A B) (hv : QVx.N (.F A B) ∈ qverts p [] e) :
    AtomC.mk {fPoint p e A B} ∈ atomsC (rk p [] e) .S (stdRep p [] e) := by
  let L := levF p e A B
  let C := rowLabel p e A B
  let X := labelVector p e 1 C
  have valid : (L%2=1 ∧ L ≤ rk p [] e) ∧ 2 ≤ L ∧ L+1 ≤ rk p [] e := by
    simpa [qverts,isQVx,isVx,qv,L,and_assoc] using hv
  obtain ⟨hE,hmid⟩ := cut_geometry hn valid.1.1 valid.2.1 valid.2.2
  have act : spAct (stdRep p [] e) X = X := by
    simpa [X] using labelVector_action (p := p) (e := e) (s := 1) (by decide) C (fun _ _ => Or.inl rfl)
  apply (fixed_chord_atoms bij polys td p e hn (odd_rank hp he ha) hE _).mpr
  refine ⟨hmid,?_,?_,?_⟩
  · intro i
    obtain ⟨k,j,rfl⟩ := rowSlot_surj p e i
    simp only [Pi.smul_apply,smul_eq_mul,labelVector_slot,one_pow,one_mul]
    cases h : rowLabel p e A B k with
    | none => simp [h,letter]
    | some b => cases b <;> simp [h,letter]
  · simpa [Pi.smul_apply,smul_eq_mul,lsize_row,L,levF] using
      labelVector_support (p := p) (e := e) (s := 1) (by decide) (rowLabel p e A B)
  · funext i
    have h := congrFun act i
    change spAct (stdRep p [] e) ((2:ℤ) • X) i = ((2:ℤ) • X) i
    simpa [spAct,stdRep,Pi.smul_apply,smul_eq_mul] using congrArg (fun t : ℤ => 2*t) h

theorem fPoint_unique {p e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x)
    {A B A' B'} (h : fPoint p e A B = fPoint p e A' B') : A=A' ∧ B=B' := by
  have eq := congrArg Prod.snd h
  have eq' : labelVector p e 1 (rowLabel p e A B) = labelVector p e 1 (rowLabel p e A' B') := by
    funext i
    have h := congrFun eq i
    change 2 * _ = 2 * _ at h
    omega
  have labs := labelVector_injective (row_positive hp he) 1 eq'
  exact ⟨funext (fun k => by simpa using congrFun labs (rowIndex p e (.inl k))),
    funext (fun k => by simpa using congrFun labs (rowIndex p e (.inr k)))⟩

/-- An invalid T-cut has no role in
the bijection, so its total-function value can be the empty configuration. -/
def modelAtom (p e : List ℕ) : QVx p.length 0 e.length (rk p [] e + 1) → AtomC (rk p [] e)
  | .N (.F A B) => ⟨{fPoint p e A B}⟩
  | .N (.T _ _) => ⟨∅⟩
  | .N (.D A B _ C) =>
    let x := diameterPoint p e A B C
    ⟨{x,gAct _ .S (stdRep p [] e) x}⟩
  | .C al I =>
    let x := capPoint p e al I
    ⟨{x,gAct _ .S (stdRep p [] e) x}⟩

/-- Reading off a fixed chord recovers its two orientation lists. -/
theorem fPoint_surj (bij : BIJ) (polys : POLYS) (td : TRANSDIM) {p e : List ℕ}
    (hp : ∀ x ∈ p, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x) (ha : p.length%2=1) (hn : 4 ≤ rk p [] e)
    {v L : ℕ} (hE : PE.P v L ∈ polyElems (rk p [] e)) (y : Vec (rk p [] e))
    (hatom : AtomC.mk {(Theta (rk p [] e) (.P v L), y)} ∈ atomsC (rk p [] e) .S (stdRep p [] e)) :
    ∃ A B, QVx.N (.F A B) ∈ qverts p [] e ∧ fPoint p e A B = (Theta (rk p [] e) (.P v L),y) := by
  obtain ⟨mid,shape,card,act⟩ := (fixed_chord_atoms bij polys td p e hn (odd_rank hp he ha) hE y).mp hatom
  let X : Vec (rk p [] e) := fun i => y i / 2
  have hX (i) : X i=0 ∨ X i=1 ∨ X i= -1 := by
    rcases shape i with h|h|h <;> simp [X,h]
  have rebuild (i) : 2*X i = y i := by rcases shape i with h|h|h <;> simp [X,h]
  have fix : spAct (stdRep p [] e) X = (1:ℤ) • X := by
    funext i
    have h := congrFun act i
    simp [spAct,stdRep] at h
    simp [spAct,stdRep,X,h]
  obtain ⟨C,_,code⟩ := (signed_dictionary (row_positive hp he) (s := 1) (by decide) X hX).mp fix
  let A := fun k => C (rowIndex p e (.inl k))
  let B := fun k => C (rowIndex p e (.inr k))
  have labs : rowLabel p e A B = C := rowLabel_split p e C
  have hcnt := labelVector_support (p := p) (e := e) (s := 1) (by decide) C
  rw [← code] at hcnt
  have nz (i) : X i ≠ 0 ↔ y i ≠ 0 := by have := rebuild i; omega
  simp only [nz] at hcnt
  have len := (DNM1Aux.p_mem.mp hE).2
  have lev : levF p e A B = L := by
    have mass := lsize_row p e A B
    rw [labs] at mass
    unfold levF
    omega
  change 2*wrep (rk p [] e) (.P v L) + (L:ℤ) - 3 = 0 at mid
  have odd : L%2=1 := by omega
  have pos := (DNM1Aux.p_mem.mp hE).1
  have vm : v = cutPos (rk p [] e) L := by
    have hr := DNM1Aux.rep_mod (rk p [] e) (.P v L)
    change _ = (v:ℤ) % (rk p [] e) at hr
    rw [Int.emod_eq_of_lt (a := (v:ℤ)) (by omega) (by exact_mod_cast pos)] at hr
    have mid' : (3-(L:ℤ))/2 = wrep (rk p [] e) (.P v L) := by omega
    simp [cutPos,mid',hr]
  refine ⟨A,B,?_,?_⟩
  · simp [qverts,isQVx,isVx,qv,lev,odd,len.1,show L ≤ rk p [] e by omega,show L+1 ≤ rk p [] e by omega] <;> omega
  · apply Prod.ext
    · change Theta _ (.P (cutPos _ (levF p e A B)) _) = _
      rw [lev,← vm]
    · funext i
      change 2 * labelVector p e 1 (rowLabel p e A B) i = y i
      rw [labs,← code]
      exact rebuild i

private theorem cap_geometry {n a K : ℕ} (hn : 4 ≤ n) (odd : a%2=1)
    (right : a+K+2 ≤ n) (wide : a+4 ≤ a+K+2) :
    let v := ((a+3)/2)%n
    let L := K/2+1
    PE.P v L ∈ polyElems n ∧ midpoint n (.P v L) = (a:ℤ)+L ∧ 0 < (a:ℤ)+L ∧ (a:ℤ)+L < n := by
  let v := ((a+3)/2)%n
  let L := K/2+1
  have len : 2 ≤ L ∧ L<n := by dsimp [L]; omega
  have pos : v = (a+3)/2 := Nat.mod_eq_of_lt (by omega)
  refine ⟨DNM1Aux.p_mem.mpr ⟨by change v<n; omega,len.1,by omega⟩,?_,?_,?_⟩
  · have mod : (v:ℤ) ≡ ppos (.P v L) [ZMOD (n:ℤ)] := Int.ModEq.refl _
    have lo : 3 ≤ 2*(v:ℤ)+L := by omega
    have hi : 2*(v:ℤ)+L ≤ 2*(n:ℤ)+2 := by dsimp [L] at *; omega
    change midpoint n (.P v L) = (a:ℤ)+L
    rw [midpoint,rep_of_bounds _ mod lo hi]; simp only [plen]; omega
  · dsimp; omega
  · dsimp; omega

theorem capPoint_atom (bij : BIJ) (polys : POLYS) (fz : FZD) (td : TRANSDIM) {p e : List ℕ}
    (hp : ∀ x ∈ p, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x) (ha : p.length%2=1) (hn : 4 ≤ rk p [] e)
    (al : Fin (rk p [] e+1)) (I : Fin e.length → Option (Bool × Bool))
    (valid : QVx.C al I ∈ qverts p [] e) :
    modelAtom p e (.C al I) ∈ atomsC (rk p [] e) .S (stdRep p [] e) := by
  classical
  let n := rk p [] e
  let K := capU e I
  let L := K/2+1
  let v := ((al.val+3)/2)%n
  let E := PE.P v L
  let w := stdRep p [] e
  let J := rowLabel p e (fun _ => none) I
  let X := itemVector p e J
  let Y := spAct w X
  have ok : (al.val%2 = 1 ∧ al.val ≤ n) ∧ ((al.val+K+2)%2=1 ∧ al.val+K+2 ≤ n) ∧
      al.val+4 ≤ al.val+K+2 := by simpa [qverts,isQVx,qv,beta,K,n,and_assoc] using valid
  have len : 2 ≤ L ∧ L<n := by dsimp [L]; omega
  have cg := cap_geometry hn ok.1.1 ok.2.1.2 ok.2.2
  have hE : E ∈ polyElems n := cg.1
  have mid : midpoint n E = (al.val : ℤ)+L := cg.2.1
  have low : (L:ℤ) ≤ midpoint n E := by omega
  have high : midpoint n E + L ≤ n := by dsimp [L] at *; omega
  let G := Ref n Fold.S E
  let v' := ppos G
  have hG : PE.P v' L ∈ polyElems n := ((polys bij n hn).1 .S E hE).1
  have ne : v≠v' := by
    intro eq
    have same : G = E := congrArg (fun z => PE.P z L) eq.symm
    have ends : midpoint n E = 0 ∨ midpoint n E = n :=
      (ref_fixed_iff bij polys hn (odd_rank hp he ha) hE).mp same
    omega
  have fcomp := cap_compatible hn hE low high
  have bcomp := compatible_swap_chords hn len fcomp
  have comp : IsCompat n {E,G} := by
    intro a h₁ b h₂ off
    simp only [Finset.mem_insert,Finset.mem_singleton] at h₁ h₂
    rcases h₁ with rfl|rfl <;> rcases h₂ with rfl|rfl
    · exact (off rfl).elim
    · exact (fz n hn E hE G hG off).mpr fcomp
    · exact (fz n hn G hG E hE off).mpr bcomp
    · exact (off rfl).elim
  have absent (k) (hk : (rowLens p [] e).get k%2=1) : J k=none := by
    obtain ⟨k,rfl⟩ := (rowIndex p e).surjective k
    cases k with
    | inl j => simp [J]
    | inr j =>
      have z := (he (e.get j) (List.get_mem ..)).1
      rw [rowLen_right,z] at hk; contradiction
  obtain ⟨signed,square,sep,mass⟩ := itemVector_data p e J absent
  have rowMap : (fun k => (J k).map Prod.fst) =
      rowLabel p e (fun _ => none) (fun k => (I k).map Prod.fst) := by
    funext k
    obtain ⟨k,rfl⟩ := (rowIndex p e).surjective k
    cases k <;> simp [J]
  rw [rowMap,lsize_row] at mass
  have count : 2*(Finset.univ.filter fun i => X i ≠ 0).card = K := by
    simpa [K,X,lsize,capU] using mass
  have Ycount : (Finset.univ.filter fun i => Y i ≠ 0).card = (Finset.univ.filter fun i => X i ≠ 0).card := by
    have eq : (Finset.univ.filter fun i => Y i ≠ 0) =
        (Finset.univ.filter fun i => X i ≠ 0).map (stdPerm p [] e).toEmbedding := by
      ext i; simp [Y,w,spAct,stdRep,Finset.mem_map_equiv]
    rw [eq,Finset.card_map]
  have singX := (singleton_chord_iff bij hn hE rfl ((2:ℤ) • X)).mpr (by
    constructor
    · intro i; rcases signed i with h|h|h <;> simp [Pi.smul_apply,smul_eq_mul,X] at h ⊢ <;> omega
    · change (Finset.univ.filter fun i => 2*X i ≠ 0).card = L-1
      have eq (i) : (2:ℤ)*X i ≠ 0 ↔ X i ≠ 0 := by omega
      simp only [eq]
      dsimp only [L]; omega)
  have singY := (singleton_chord_iff bij hn hG rfl ((-2:ℤ) • Y)).mpr (by
    constructor
    · intro i
      have h : Y i=0 ∨ Y i=1 ∨ Y i= -1 := by simpa [Y,w,spAct,stdRep,X] using signed ((stdPerm p [] e).symm i)
      simp only [Pi.smul_apply,smul_eq_mul]; omega
    · change (Finset.univ.filter fun i => -2*Y i ≠ 0).card = L-1
      have eq (i) : (-2:ℤ)*Y i ≠ 0 ↔ Y i ≠ 0 := by omega
      simp only [eq]
      dsimp only [L]; omega)
  have pointFace := (equal_chord_face bij polys fz hn hE hG ne comp _ _ singX singY).mpr
    (fun i => by simpa [X,Y,w,Pi.smul_apply,smul_eq_mul] using sep i)
  have scale (Z : Vec n) : spAct w ((2:ℤ) • Z) = (2:ℤ) • spAct w Z := by
    funext i; simp [w,spAct,stdRep,Pi.smul_apply,smul_eq_mul]
  let z := (Theta n E,(2:ℤ) • X)
  change AtomC.mk {z,gAct n .S w z} ∈ _
  apply atom_pair_of_square bij polys td hn (stdRep_even p e)
  · apply act_square bij polys hn (odd_rank hp he ha) w hE
    rw [scale,scale,square]
  · change IsFace n {(Theta n E,(2:ℤ) • X),gAct n .S w (Theta n E,(2:ℤ) • X)}
    rw [act_root_label bij polys hn w hE,ref_sign hn,if_neg (show midpoint n E ≠ 0 by omega),scale,smul_smul]
    exact pointFace

/-- The canonical member of a moving chord orbit determines the cap's
left endpoint and item on every positive even cycle. -/
theorem read_cap (bij : BIJ) (polys : POLYS) (fz : FZD) (td : TRANSDIM) {p e : List ℕ}
    (hp : ∀ x ∈ p, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x) (ha : p.length%2=1) (hn : 4 ≤ rk p [] e)
    {A : AtomC (rk p [] e)} (hA : A ∈ atomsC (rk p [] e) .S (stdRep p [] e))
    {v L : ℕ} (hE : PE.P v L ∈ polyElems (rk p [] e)) (y : Vec (rk p [] e))
    (hy : (Theta (rk p [] e) (.P v L),y) ∈ A.val) (lo : 0 < midpoint (rk p [] e) (.P v L))
    (hi : midpoint (rk p [] e) (.P v L) < rk p [] e) :
    ∃ al I, QVx.C al I ∈ qverts p [] e ∧ modelAtom p e (.C al I) = A := by
  classical
  let n := rk p [] e
  let w := stdRep p [] e
  let E := PE.P v L
  let G := Ref n .S E
  let v' := ppos G
  have odd := odd_rank hp he ha
  have hw := stdRep_even p e
  have hG : PE.P v' L ∈ polyElems n := ((polys bij n hn).1 .S E hE).1
  obtain ⟨sq,fc,shape,face⟩ := orbit_label_data bij polys td hn odd hw hA hE y hy
  have ne : v ≠ v' := by
    intro eq
    have fixed : Ref n .S E=E := congrArg (fun z => PE.P z L) eq.symm
    have := (ref_fixed_iff bij polys hn odd hE).mp fixed
    omega
  have off : E ≠ G := fun eq => ne (congrArg ppos eq)
  have pc := (fz _ hn E hE G hG off).mp (fc E (Finset.mem_insert_self ..) G
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) off)
  obtain ⟨left,right⟩ := cap_interval_of_compat bij polys hn hE lo hi pc
  rw [ref_sign hn,if_neg (by omega),neg_one_smul] at shape
  have sy := face_subset face (Finset.singleton_subset_iff.mpr hy)
  have hz : (Theta n G,-spAct w y) ∈ A.val := by rw [shape]; simp [G,E,w,n]
  have sz := face_subset face (Finset.singleton_subset_iff.mpr hz)
  have dis := (equal_chord_face bij polys fz hn hE hG ne fc _ _ sy sz).mp (shape ▸ face)
  have yc := (singleton_chord_iff bij hn hE rfl y).mp sy
  let X : Vec n := fun i => y i / 2
  have code (i) : X i=0 ∨ X i=1 ∨ X i= -1 := by rcases yc.1 i with h|h|h <;> simp [X,h]
  have scale (i) : 2*X i=y i := by rcases yc.1 i with h|h|h <;> simp [X,h]
  have sx : spAct w (spAct w X) = X := by
    funext i
    have h := congrFun sq i
    simp [spAct,stdRep] at h
    simp [w,spAct,stdRep,X,h]
  have sep (i) : X i=0 ∨ spAct w X i=0 := by
    have h := dis i
    simp [spAct,stdRep,w,Pi.neg_apply] at h ⊢
    rcases h with h|h <;> simp [X,h]
  obtain ⟨J,absent,xj⟩ := cap_dictionary (row_positive hp he) X code sx sep
  let I := fun k => J (rowIndex p e (.inr k))
  have jj : rowLabel p e (fun _ => none) I = J := by
    funext j
    obtain ⟨j,rfl⟩ := (rowIndex p e).surjective j
    cases j with
    | inl k =>
      rw [rowLabel_left]
      exact (absent _ (by rw [rowLen_left]; exact hp _ (List.get_mem ..))).symm
    | inr k => simp [I]
  have data := itemVector_data p e J absent
  have mass := data.2.2.2
  have mapped : (fun k => (J k).map Prod.fst) =
      rowLabel p e (fun _ => none) (fun k => (I k).map Prod.fst) := by
    rw [← jj]
    funext k; obtain ⟨k,rfl⟩ := (rowIndex p e).surjective k
    cases k <;> simp
  have size : capU e I = 2*(L-1) := by
    rw [← xj,mapped,lsize_row] at mass
    have nz (i) : X i ≠ 0 ↔ y i ≠ 0 := by have := scale i; omega
    simpa [lsize,capU,nz,yc.2,plen] using mass.symm
  let a : ℤ := midpoint n E - L
  have lbound := (DNM1Aux.p_mem.mp hE).2
  have al₀ : 0 ≤ a := by dsimp [a,E,n]; omega
  have al₁ : a<n := by dsimp [a,E,n]; omega
  let al : Fin (n+1) := ⟨a.toNat,by omega⟩
  have cast : (al.val:ℤ)=a := Int.toNat_of_nonneg al₀
  have arith : a = 2*wrep n E - 3 := by dsimp [a,midpoint,E,plen]; ring
  have oddA : al.val%2=1 := by omega
  have length : capU e I/2+1=L := by omega
  have vertex : QVx.C al I ∈ qverts p [] e := by
    simp [qverts,isQVx,qv,beta,size,oddA]
    dsimp [a,E,n] at cast
    omega
  have point : capPoint p e al.val I = (Theta n E,y) := by
    have av : ((al.val+3)/2)%n = v := by
      have h := DNM1Aux.rep_mod n E
      have hv := (DNM1Aux.p_mem.mp hE).1
      change wrep n E % n = (v:ℤ)%n at h
      rw [Int.emod_eq_of_lt (a := (v:ℤ)) (by omega) (by exact_mod_cast hv)] at h
      have eq : (((al.val+3)/2 : ℕ):ℤ) = wrep n E := by omega
      exact_mod_cast ((congrArg (fun x : ℤ => x%n) eq).trans h)
    apply Prod.ext
    · simp [capPoint,av,length,E,n]
    · funext i
      change 2*itemVector p e (rowLabel p e (fun _ => none) I) i = y i
      rw [jj,← xj]
      exact scale i
  refine ⟨al,I,vertex,?_⟩
  cases A with
  | mk σ =>
    apply congrArg AtomC.mk
    change {capPoint p e al.val I,gAct n .S w (capPoint p e al.val I)} = σ
    rw [point]
    exact (atom_eq_pair bij polys td hn hw hA hy).symm

/-- Flagness of the chord-only part of the concrete complex, with arbitrary
labels. Chords in the same atom can be passed as a pair as well. -/
theorem chord_flag (bij : BIJ) (polys : POLYS) (fz : FZD) {n : ℕ} (hn : 4 ≤ n)
    {f : Finset PE} (hf : f ⊆ polyElems n) (ch : ∀ E ∈ f, isChord E = true)
    (hc : IsCompat n f) (y : PE → Vec n)
    (pairs : ∀ E ∈ f, ∀ G ∈ f, IsFace n (cfg n {E,G} y)) : IsFace n (cfg n f y) := by
  have localRules (E) (he : E ∈ f) (G) (hg : G ∈ f) :
      L1 n {E,G} y ∧ L2 n {E,G} y := by
    have sub : {E,G} ⊆ f := Finset.insert_subset he (Finset.singleton_subset_iff.mpr hg)
    exact (unitProof_VECC bij polys fz n hn _ (sub.trans hf) (fun a h => ch a (sub h))
      (fun a h b k => hc a (sub h) b (sub k)) y).mp (pairs E he G hg)
  refine (unitProof_VECC bij polys fz n hn _ hf ch hc y).mpr ⟨?_,?_⟩
  · intro E he
    exact (localRules E he E he).1 E (by simp)
  · intro E he G hg
    exact (localRules E he G hg).2 E (by simp) G (by simp)

private theorem chord_inside_diameter {n : ℕ} (hn : 4 ≤ n) {E : PE} (hE : E ∈ polyElems n)
    (ch : isChord E = true) {v c : ℕ} {u : SPerm n} (t s : Bool)
    (sub : far n E t ⊆ far n (.D v c) s) (i : Fin n)
    (hi : lab (spAct u (xtwo n E)) t i ≠ 0) :
    lab (spAct u (xtwo n E)) t i = DNM4B.labD (spAct u (xtwo n (.D v c))) s i := by
  let sign : ℤ := if u.2 i then -1 else 1
  have a : lab (spAct u (xtwo n E)) t i = sign * lab (xtwo n E) t (u.1.symm i) := by
    have hx := (DNM4AAux.frame_shape hn (DNM4AAux.short_of hE ch) ch).1 (u.1.symm i)
    rcases hx with h|h|h <;> cases eq : u.2 i <;> cases t <;> simp [lab,sign,spAct,eq,h]
  have b : DNM4B.labD (spAct u (xtwo n (.D v c))) s i =
      sign * DNM4B.labD (xtwo n (.D v c)) s (u.1.symm i) := by
    simp only [DNM4B.labD,spAct,sign]; ring
  rw [a] at hi
  rw [a,b,(DNM4BAux.frame_sub_diam hn (DNM4AAux.short_of hE ch) ch s t sub _
    (right_ne_zero_of_mul hi)).2]

/-- A chord in a specified diameter side can be attached exactly when each
of its letters belongs to that side's label. -/
theorem chord_diameter_face (bij : BIJ) {n : ℕ} (hn : 4 ≤ n) {E : PE}
    (he : E ∈ polyElems n) (ch : isChord E=true) {v c : ℕ} (hd : PE.D v c ∈ polyElems n)
    (hc : IsCompat n {E,.D v c}) (t s : Bool) (sub : far n E t ⊆ far n (.D v c) s)
    (X Y : Vec n) (singleX : IsFace n {(Theta n E,X)}) (singleY : IsFace n {(Theta n (.D v c),Y)}) :
    IsFace n {(Theta n E,X),(Theta n (.D v c),Y)} ↔
      ∀ i, lab X t i ≠ 0 → lab X t i = DNM4B.labD Y s i := by
  classical
  let G := PE.D v c
  let y := fun H => if H=E then X else Y
  have ne : G≠E := by rintro rfl; cases ch
  have yy : cfg n {E,G} y = {(Theta n E,X),(Theta n G,Y)} := by simp [cfg,y,ne]
  change IsFace n {(Theta n E,X),(Theta n G,Y)} ↔ _
  rw [← yy,DNM4AAux.faceOrb bij hn (Finset.insert_subset he (Finset.singleton_subset_iff.mpr hd)) hc]
  constructor
  · rintro ⟨u,_,eq⟩ i hi
    have xe : X = spAct u (xtwo n E) := by simpa [y] using eq E (by simp)
    have ye : Y = spAct u (xtwo n G) := by simpa [y,ne] using eq G (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rw [xe] at hi ⊢
    rw [ye]
    exact chord_inside_diameter hn he ch t s sub i hi
  · intro inc
    have xf := (singleton_chord_iff bij hn he ch X).mp singleX
    have yf := (singleton_diameter_iff bij hn hd Y).mp singleY
    have f₀ := DNM4AAux.frame_shape hn (DNM4AAux.short_of he ch) ch
    have f₁ := DNM4BAux.diameter_full hn v c
    obtain ⟨π,hπ⟩ := match_support (xtwo n E) X (f₀.2.trans xf.2.symm)
    let u : SPerm n := (π,fun i => decide (Y i ≠ xtwo n G (π.symm i)))
    have yact : Y = spAct u (xtwo n G) := by
      funext i
      rcases yf.1 i with a|a <;> rcases f₁ (π.symm i) with b|b <;>
        change xtwo n G (π.symm i) = _ at b <;> simp [spAct,u,a,b]
    have xact : X = spAct u (xtwo n E) := by
      funext i
      let z := spAct u (xtwo n E)
      have supp : X i=0 ↔ z i=0 := by
        by_cases b : Y i = xtwo n G (π.symm i) <;>
          simpa [z,spAct,u,b] using hπ (π.symm i)
      have zs : z i=0 ∨ z i=2 ∨ z i= -2 := by
        rcases f₀.1 (π.symm i) with b|b|b <;> by_cases h : Y i = xtwo n G (π.symm i) <;>
          simp [spAct,z,u,b,h]
      have exactOnZ : lab z t i ≠ 0 → lab z t i = DNM4B.labD Y s i := by
        rw [yact]; exact chord_inside_diameter hn he ch t s sub i
      have exactOnX := inc i
      change X i=z i
      rcases xf.1 i with x|x|x <;> rcases zs with y|y|y <;> cases t <;>
        (try norm_num [lab,x,y] at supp) <;>
        (try norm_num [lab,x,y] at exactOnX) <;>
        (try norm_num [lab,x,y] at exactOnZ) <;>
        (try norm_num [lab,x,y]) <;> omega
    refine ⟨u,(DNM4BAux.parity_iff u _ f₁).mp (yact ▸ yf.2),?_⟩
    intro H hH
    rcases Finset.mem_insert.mp hH with rfl|hH
    · simpa [y] using xact
    · obtain rfl := Finset.mem_singleton.mp hH
      change (if G=E then X else Y) = _
      rw [if_neg ne]; exact yact

/-- Pairwise faces supply all concrete face rules except the common
realization of the diameters. The mixed-colour chord rule follows by applying
the two chord-diameter inclusions at the exceptional coordinate. -/
theorem face_of_pairs_and_diameters (bij : BIJ) (polys : POLYS) (fz : FZD)
    {n : ℕ} (hn : 4 ≤ n) {f : Finset PE} (hf : f ⊆ polyElems n) (hc : IsCompat n f) (y : PE → Vec n)
    (pairs : ∀ E ∈ f, ∀ G ∈ f, IsFace n (cfg n {E,G} y))
    (diams : ∃ u : SPerm n, ∀ E ∈ f, isChord E=false → y E = spAct u (xtwo n E)) :
    IsFace n (cfg n f y) := by
  classical
  let pairSub (E) (he : E ∈ f) (G) (hg : G ∈ f) : {E,G} ⊆ f :=
    Finset.insert_subset he (Finset.singleton_subset_iff.mpr hg)
  have pairComp (E) (he : E ∈ f) (G) (hg : G ∈ f) : IsCompat n {E,G} :=
    fun a ha b hb => hc a (pairSub E he G hg ha) b (pairSub E he G hg hb)
  have rules (E) (he : E ∈ f) (G) (hg : G ∈ f) :=
    (unitProof_VECD bij polys fz n hn _ ((pairSub E he G hg).trans hf) (pairComp E he G hg) y).mp
      (pairs E he G hg)
  have inc {E : PE} (he : E ∈ f) (ch : isChord E=true) {v c : ℕ}
      (hd : PE.D v c ∈ f) (t s : Bool) (sub : far n E t ⊆ far n (.D v c) s)
      (i : Fin n) (hi : lab (y E) t i ≠ 0) : lab (y E) t i = DNM4B.labD (y (.D v c)) s i := by
    obtain ⟨u,_,eq⟩ := (DNM4AAux.faceOrb bij hn ((pairSub E he _ hd).trans hf)
      (pairComp E he _ hd) y).mp (pairs E he _ hd)
    rw [eq E (by simp)] at hi ⊢
    rw [eq (.D v c) (by simp)]
    exact chord_inside_diameter hn (hf he) ch t s sub i hi
  apply (unitProof_VECD bij polys fz n hn _ hf hc y).mpr
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
  · intro E h
    obtain ⟨he,ch⟩ := Finset.mem_filter.mp h
    exact (rules E he E he).1.1 E (by simp [ch])
  · intro E he
    exact (rules E he E he).1.2 E (by simp)
  · intro E he G hg
    obtain ⟨he,ch⟩ := Finset.mem_filter.mp he
    obtain ⟨hg,ch'⟩ := Finset.mem_filter.mp hg
    exact (rules E he G hg).2.1 E (by simp [ch]) G (by simp [ch'])
  · obtain ⟨u,eq⟩ := diams
    let z := fun E => spAct u (xtwo n E)
    have good := DNM4BAux.transport_good (y := z) u (fun _ _ => rfl) (DNM4BAux.frame_good hn hf)
    intro col j hj
    have same : DNM4B.secLab n f y j = DNM4B.secLab n f z j := by
      ext l
      simp only [DNM4B.secLab,Finset.mem_filter,Finset.mem_univ,true_and]
      apply forall_congr'; intro E
      apply forall_congr'; intro he
      apply forall_congr'; intro ch
      rw [eq E he ch]
    rw [same,good.2.2.1 col j hj]
  · intro _ j _ E he ch t sub i hi G hg hd s hj
    cases G with
    | P => contradiction
    | D v c =>
      exact (inc he ch hg t s (fun _ h => ((Finset.mem_filter.mp (sub h)).2 _ hg hd s).mp hj) i hi).symm
  · intro v h₀ h₁
    obtain ⟨s,k,diff,agree,_⟩ := (rules _ h₀ _ h₁).2.2.2.2.1 v (by simp) (by simp)
    refine ⟨s,k,diff,agree,?_⟩
    intro E he ch t r sub i hi
    have zero := inc he ch h₀ t r sub i hi
    have sub' : far n E t ⊆ far n (.D v 1) r := sub
    have one := inc he ch h₁ t r sub' i hi
    refine ⟨?_,zero⟩
    rintro rfl
    have eq := zero.symm.trans one
    cases r <;> cases s <;> simp [DNM4B.labD] at eq diff zero <;> omega
  · intro E he
    exact (rules E he E he).2.2.2.2.2 E (by simp)

def cost (a b : ℤ) : ℕ := if a=b then 0 else 1
private def hamming {n : ℕ} (X Y : Vec n) := ∑ i, cost (X i) (Y i)

private theorem hamming_action {n : ℕ} (u : SPerm n) (X Y : Vec n) :
    hamming (spAct u X) (spAct u Y) = hamming X Y := by
  unfold hamming
  rw [← Equiv.sum_comp u.1 (fun i => cost (spAct u X i) (spAct u Y i))]
  apply Finset.sum_congr rfl
  intro i _
  cases h : u.2 (u.1 i) <;> simp [cost,spAct,h]

theorem hamming_card {n : ℕ} (a b : Vec n) :
    hamming a b = (Finset.univ.filter fun i => a i ≠ b i).card := by
  have step (i) : cost (a i) (b i) = if a i ≠ b i then 1 else 0 := by
    by_cases h : a i = b i <;> simp [cost,h]
  simp only [hamming,step,← Finset.sum_filter,Finset.sum_const_zero,Finset.sum_const,
    smul_eq_mul,mul_one]

private theorem pair_full_realize {n : ℕ} (X X' Y Y' : Vec n)
    (x : ∀ i, X i=1 ∨ X i= -1) (x' : ∀ i, X' i=1 ∨ X' i= -1)
    (y : ∀ i, Y i=1 ∨ Y i= -1) (y' : ∀ i, Y' i=1 ∨ Y' i= -1)
    (dist : hamming X X' = hamming Y Y') (par : DNM4B.nneg Y % 2 = DNM4B.nneg X % 2) :
    ∃ u : SPerm n, IsEven u ∧ Y = spAct u X ∧ Y' = spAct u X' := by
  have same : (Finset.univ.filter fun i => (X-X') i ≠ 0).card =
      (Finset.univ.filter fun i => (Y-Y') i ≠ 0).card := by
    simpa [hamming_card,sub_ne_zero] using dist
  obtain ⟨π,matchZero⟩ := match_support (X-X') (Y-Y') same
  let u : SPerm n := (π,fun i => decide (Y i ≠ X (π.symm i)))
  have first : Y = spAct u X := by
    funext i
    rcases x (π.symm i) with a|a <;> rcases y i with b|b <;> simp [spAct,u,a,b]
  refine ⟨u,(DNM4BAux.parity_iff u X x).mp (first ▸ par),first,?_⟩
  funext i
  have test := matchZero (π.symm i)
  simp only [Pi.sub_apply,Equiv.apply_symm_apply,sub_eq_zero] at test
  rcases x (π.symm i) with a|a <;> rcases x' (π.symm i) with b|b <;>
    rcases y i with c|c <;> rcases y' i with d|d <;> simp [a,b,c,d] at test <;> simp [spAct,u,a,b,c,d]

def weight (x : ℤ) : ℕ := if x=0 then 0 else 1
private def polarized (u v : ℤ) : Prop :=
  (u=1 ∧ v=0) ∨ (u= -1 ∧ v=0) ∨ (u=0 ∧ v=1) ∨ (u=0 ∧ v= -1)

private theorem polarized_cost {u v r t : ℤ} (a : polarized u v) (b : polarized r t) :
    let q := weight u + cost (u+v) (r+t) + cost (u-v) (r-t)
    weight r ≤ q ∧ (q=weight r ↔ (u≠0 → r=u) ∧ (t≠0 → v=t)) := by
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

private theorem transport_lsub {n : ℕ} (w : SPerm n) {X Y : Vec n} (h : lsub X Y) :
    lsub (spAct w X) (spAct w Y) := by
  intro i ne
  change (if w.2 i then -1 else 1) * X (w.1.symm i) ≠ 0 at ne
  exact congrArg (fun z : ℤ => (if w.2 i then -1 else 1) * z) (h _ (right_ne_zero_of_mul ne))

theorem stable_sub_diameter {n : ℕ} (w : SPerm n) (X U V : Vec n)
    (fix : spAct w X=X) (act : spAct w (U+V)=U-V) (full : ∀ i, polarized (U i) (V i)) :
    lsub X (U+V) ↔ lsub X U := by
  constructor
  · intro h i ne
    have h' := transport_lsub w h
    rw [fix,act] at h'
    have a := h i ne
    have b := h' i ne
    simp only [Pi.add_apply,Pi.sub_apply] at a b
    omega
  · intro h i ne
    have a := h i ne
    have f := full i
    change U i + V i = X i
    unfold polarized at f
    omega

/-- The two transported diameter labels give an exact inclusion test. Adding
their Hamming distances counts a change from alternating to stable once,
and counts a disagreement on a retained block twice. -/
theorem diameter_nesting {n : ℕ} (w : SPerm n) (U V U' V' : Vec n)
    (p : ∀ i, polarized (U i) (V i)) (p' : ∀ i, polarized (U' i) (V' i))
    (act : spAct w (U+V) = U-V) (act' : spAct w (U'+V') = U'-V') :
    (Finset.univ.filter (fun i => U i ≠ 0)).card + 2*hamming (U+V) (U'+V') =
        (Finset.univ.filter (fun i => U' i ≠ 0)).card ↔ lsub U U' ∧ lsub V' V := by
  classical
  let q (i : Fin n) := weight (U i) + cost ((U+V) i) ((U'+V') i) + cost ((U-V) i) ((U'-V') i)
  let r (i : Fin n) := weight (U' i)
  have order (i) : r i ≤ q i := (polarized_cost (p i) (p' i)).1
  have same (i) : q i=r i ↔ (U i≠0 → U' i=U i) ∧ (V' i≠0 → V i=V' i) :=
    (polarized_cost (p i) (p' i)).2
  have wt (Z : Vec n) : ∑ i, weight (Z i) = (Finset.univ.filter fun i => Z i ≠ 0).card := by
    have h (i) : weight (Z i) = if Z i ≠ 0 then 1 else 0 := by by_cases hz : Z i=0 <;> simp [weight,hz]
    simp only [h,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  have d := hamming_action w (U+V) (U'+V')
  rw [act,act'] at d
  have sumq : ∑ i, q i = (Finset.univ.filter fun i => U i ≠ 0).card + 2*hamming (U+V) (U'+V') := by
    simp only [q,Finset.sum_add_distrib,wt]
    change _ + hamming (U+V) (U'+V') + hamming (U-V) (U'-V') = _
    rw [d]; omega
  have sumr : ∑ i, r i = (Finset.univ.filter fun i => U' i ≠ 0).card := wt U'
  rw [← sumq,← sumr]
  constructor
  · intro h
    have total : (∑ i, (q i-r i)) + ∑ i, r i = ∑ i, q i := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (order i)
    have z : ∑ i, (q i-r i) = 0 := by omega
    have each (i) : q i=r i := by
      have := (Finset.sum_eq_zero_iff.mp z) i (Finset.mem_univ i)
      have := order i
      omega
    exact ⟨fun i => ((same i).mp (each i)).1,fun i => ((same i).mp (each i)).2⟩
  · rintro ⟨h,k⟩
    exact Finset.sum_congr rfl fun i _ => (same i).mpr ⟨h i,k i⟩

private theorem sum_one {α : Type*} [DecidableEq α] (S : Finset α) (w : α → ℕ) :
    ∑ i ∈ S, w i = 1 ↔ ∃ k ∈ S, w k = 1 ∧ ∀ j ∈ S, j ≠ k → w j = 0 := by
  constructor
  · intro hs
    have pos : ∃ k ∈ S, w k ≠ 0 := by
      by_contra! h
      have z := Finset.sum_eq_zero (fun k hk => h k hk)
      omega
    obtain ⟨k,hk,nz⟩ := pos
    have drop := Finset.add_sum_erase S w hk
    have one : w k = 1 := by omega
    have zero : ∑ i ∈ S.erase k, w i = 0 := by omega
    exact ⟨k,hk,one,fun j hj ne => (Finset.sum_eq_zero_iff.mp zero) _ (Finset.mem_erase.mpr ⟨ne,hj⟩)⟩
  · rintro ⟨k,hk,one,none⟩
    rw [Finset.sum_eq_single k,one]
    · exact none
    · exact fun h => (h hk).elim

theorem stable_hamming_one {p e : List ℕ} (pos : ∀ k, 0 < (rowLens p [] e).get k)
    (A B : Fin (rowLens p [] e).length → Option Bool) :
    hamming (labelVector p e 1 A) (labelVector p e 1 B) = 1 ↔
      ∃ k, (rowLens p [] e).get k = 1 ∧ A k ≠ B k ∧ ∀ j, j ≠ k → A j = B j := by
  let L := rowLens p [] e
  let w := fun k : Fin L.length => if A k=B k then 0 else L.get k
  have eq : hamming (labelVector p e 1 A) (labelVector p e 1 B) = ∑ k, w k := by
    unfold hamming
    rw [sum_rowSlots]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hab : A k=B k
    · simp [labelVector_slot,cost,w,hab]
    · have ne : letter (A k) ≠ letter (B k) := fun h => hab (letter_injective h)
      simp [cost,w,hab,ne,L]
  rw [eq,sum_one]
  simp only [Finset.mem_univ,true_and,forall_const]
  constructor
  · rintro ⟨k,one,others⟩
    have ne : A k ≠ B k := by intro h; simp [w,h] at one
    refine ⟨k,by simpa [w,ne,L] using one,ne,?_⟩
    intro j hj
    by_contra h
    have z := others j hj
    simp only [w,if_neg h] at z
    exact (Nat.ne_of_gt (pos j)) z
  · rintro ⟨k,one,ne,others⟩
    exact ⟨k,by simpa only [w,if_neg ne] using one,fun j hj => by simp [w,others j hj]⟩

theorem top_frame_distance {n v : ℕ} (hn : 4 ≤ n) (hv : v<n) :
    hamming (xtwo n (.D v 0)) (xtwo n (.D v 1)) = 1 := by
  let E := PE.D v 0
  let G := PE.D v 1
  have hf : {E,G} ⊆ polyElems n :=
    Finset.insert_subset (DNM1Aux.d_mem.mpr ⟨hv,by decide⟩)
      (Finset.singleton_subset_iff.mpr (DNM1Aux.d_mem.mpr ⟨hv,by decide⟩))
  obtain ⟨s,k,flip,same,_⟩ := DNM4BAux.frame_B hn hf v (by simp [E]) (by simp [G])
  unfold hamming
  apply (sum_one ..).mpr
  refine ⟨k,Finset.mem_univ _,?_,?_⟩
  · have full := DNM4BAux.diameter_full hn v 0 k
    cases s <;> simp [DNM4B.labD] at flip <;> unfold cost <;> split_ifs <;> omega
  · intro j _ ne
    have h := same j ne
    cases s <;> simp [DNM4B.labD] at h <;> simp [cost,h]

theorem top_diff_labels {p e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x)
    (A A' : Fin p.length → Option Bool) (B B' : Fin e.length → Option Bool) :
    hamming (labelVector p e 1 (rowLabel p e A B)) (labelVector p e 1 (rowLabel p e A' B'))=1 ↔
      (∃ k, p.get k=1 ∧ A k≠A' k ∧ ∀ j, j≠k → A j=A' j) ∧ B=B' := by
  rw [stable_hamming_one (row_positive hp he)]
  constructor
  · rintro ⟨q,len,ne,same⟩
    obtain ⟨k,rfl⟩ := (rowIndex p e).surjective q
    cases k with
    | inr k =>
      have even := (he (e.get k) (List.get_mem ..)).1
      rw [rowLen_right] at len
      omega
    | inl k =>
      refine ⟨⟨k,by simpa only [rowLen_left] using len,by simpa using ne,fun j off => ?_⟩,funext (fun j => ?_)⟩
      · simpa using same (rowIndex p e (.inl j)) (by simp [off])
      · simpa using same (rowIndex p e (.inr j)) (by simp)
  · rintro ⟨⟨k,len,ne,same⟩,rfl⟩
    refine ⟨rowIndex p e (.inl k),by simpa only [rowLen_left] using len,by simpa using ne,?_⟩
    intro i hi
    obtain ⟨j,rfl⟩ := (rowIndex p e).surjective i
    cases j with
    | inl j => simpa using same j (fun eq => hi (by rw [eq]))
    | inr j => simp

private theorem hamming_comm {n : ℕ} (X Y : Vec n) : hamming X Y = hamming Y X := by
  rw [hamming_card,hamming_card]
  simp only [ne_comm]

private theorem hamming_parity {n : ℕ} (X Y : Vec n) (hx : ∀ i, X i=1 ∨ X i= -1)
    (hy : ∀ i, Y i=1 ∨ Y i= -1) :
    DNM4B.nneg Y % 2 = DNM4B.nneg X % 2 ↔ hamming X Y % 2 = 0 := by
  let u : SPerm n := (Equiv.refl _,fun i => decide (X i ≠ Y i))
  have eq : Y=spAct u X := by
    funext i
    rcases hx i with a|a <;> rcases hy i with b|b <;> simp [spAct,u,a,b]
  have law := DNM4BAux.parity_iff u X hx
  rw [← eq] at law
  simpa [u,IsEven,hamming_card] using law

/-- The joint realization test for two coloured diameter labels is Hamming
distance together with the even-sign constraint from either diameter. -/
theorem two_diameter_face (bij : BIJ) {n : ℕ} (hn : 4 ≤ n) {v c v' c' : ℕ}
    (ha : PE.D v c ∈ polyElems n) (hb : PE.D v' c' ∈ polyElems n)
    (diff : PE.D v c ≠ .D v' c') (hc : IsCompat n {.D v c, .D v' c'})
    (Y Z : Vec n) (fullY : ∀ i, Y i=1 ∨ Y i= -1) (fullZ : ∀ i, Z i=1 ∨ Z i= -1)
    (par : DNM4B.nneg Y % 2 = DNM4B.nneg (xtwo n (.D v c)) % 2) :
    IsFace n {(Theta n (.D v c),Y),(Theta n (.D v' c'),Z)} ↔
      hamming Y Z = hamming (xtwo n (.D v c)) (xtwo n (.D v' c')) := by
  classical
  let A := PE.D v c
  let B := PE.D v' c'
  let y := fun E => if E=A then Y else Z
  have yy : cfg n {A,B} y = {(Theta n A,Y),(Theta n B,Z)} := by simp [cfg,y,show B≠A from diff.symm]
  change IsFace n {(Theta n A,Y),(Theta n B,Z)} ↔ _
  rw [← yy,DNM4AAux.faceOrb bij hn (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hc]
  constructor
  · rintro ⟨u,_,h⟩
    have one : Y = spAct u (xtwo n A) := by simpa [y] using h A (Finset.mem_insert_self ..)
    have two : Z = spAct u (xtwo n B) := by
      simpa [y,show B≠A from diff.symm] using h B (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rw [one,two,hamming_action]
  · intro h
    obtain ⟨u,even,one,two⟩ := pair_full_realize _ _ _ _
      (DNM4BAux.diameter_full hn v c) (DNM4BAux.diameter_full hn v' c') fullY fullZ h.symm par
    refine ⟨u,even,?_⟩
    intro E he
    rcases Finset.mem_insert.mp he with rfl|he
    · change (if A=A then Y else Z) = _
      rw [if_pos rfl]; exact one
    · obtain rfl := Finset.mem_singleton.mp he
      change (if B=A then Y else Z) = _
      rw [if_neg diff.symm]; exact two

/-- The two colours of one fixed diameter form an edge precisely on a
one-coordinate flip. The colours are determined by the singleton faces. -/
theorem top_pair_iff (bij : BIJ) (fz : FZD) {n v c d : ℕ} (hn : 4 ≤ n)
    (hc : PE.D v c ∈ polyElems n) (hd : PE.D v d ∈ polyElems n) (X Y : Vec n)
    (sx : IsFace n {(Theta n (.D v c),X)}) (sy : IsFace n {(Theta n (.D v d),Y)}) (ne : X≠Y) :
    IsFace n {(Theta n (.D v c),X),(Theta n (.D v d),Y)} ↔ hamming X Y=1 := by
  obtain ⟨fx,px⟩ := (singleton_diameter_iff bij hn hc X).mp sx
  obtain ⟨fy,py⟩ := (singleton_diameter_iff bij hn hd Y).mp sy
  by_cases same : c=d
  · subst d
    have even := (hamming_parity X Y fx fy).mp (py.trans px.symm)
    constructor
    · intro face
      exact (ne (congrArg Prod.snd (face_inj_fst bij hn face
        (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) rfl))).elim
    · intro one; omega
  · let E := PE.D v c
    let G := PE.D v d
    have neq : E≠G := by simpa [E,G] using same
    have comp : IsCompat n {E,G} := by
      intro a ha b hb off
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      · exact (off rfl).elim
      · exact (fz n hn E hc G hd off).mpr (by simp [E,G,polyCompat,same])
      · exact (fz n hn G hd E hc off).mpr (by simp [E,G,polyCompat,Ne.symm same])
      · exact (off rfl).elim
    rw [two_diameter_face bij hn hc hd neq comp X Y fx fy px]
    have bound₀ := (DNM1Aux.d_mem.mp hc).2
    have bound₁ := (DNM1Aux.d_mem.mp hd).2
    have h : hamming (xtwo n E) (xtwo n G)=1 := by
      have t := top_frame_distance hn (DNM1Aux.d_mem.mp hc).1
      change hamming (xtwo n (.D v c)) (xtwo n (.D v d))=1
      interval_cases c <;> interval_cases d <;> first | exact t | exact (hamming_comm ..).trans t | omega
    rw [show hamming (xtwo n (.D v c)) (xtwo n (.D v d))=1 from h]

theorem diameter_frame_distance {n : ℕ} (hn : 4 ≤ n) (v w c : ℕ)
    (ord : DNM4BAux.delta n v ≤ DNM4BAux.delta n w) :
    hamming (xtwo n (.D v c)) (xtwo n (.D w c)) = DNM4BAux.delta n w - DNM4BAux.delta n v := by
  classical
  let a := DNM4BAux.delta n v
  let b := DNM4BAux.delta n w
  let D := (Finset.univ : Finset (Fin n)).filter (fun r => a ≤ r.val ∧ r.val < b)
  let π := DNM4BAux.idxPerm hn
  have eq : (Finset.univ.filter fun i => xtwo n (.D v c) i ≠ xtwo n (.D w c) i) = D.map π.toEmbedding := by
    ext i
    obtain ⟨r,rfl⟩ := π.surjective i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map_equiv,Equiv.symm_apply_apply,D]
    change xtwo n (.D v c) (DNM4BAux.idx hn r) ≠ xtwo n (.D w c) (DNM4BAux.idx hn r) ↔ _
    rw [DNM4BAux.diameter_coord hn, DNM4BAux.diameter_coord hn]
    have nz : DNM4BAux.signAt n c r ≠ 0 := by
      simp only [DNM4BAux.signAt,DNM1Aux.colorSign]; split_ifs <;> decide
    dsimp [a,b]
    split_ifs <;> simp_all <;> omega
  have count : D.card = (Finset.Ico a b).card := by
    apply Finset.card_bij (fun (r : Fin n) _ => r.val)
    · intro r hr; simpa [D] using hr
    · intro r _ s _ h; exact Fin.ext h
    · intro t ht
      obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp ht
      have small : b < n := DNM4BAux.delta_lt hn w
      exact ⟨⟨t,by omega⟩,by simp [D,h₁,h₂],rfl⟩
  rw [hamming_card,eq,Finset.card_map,count,Nat.card_Ico]

/-- The conjugate diameter in the quarter has frame distance τ from the
representative when the representative has midpoint n-τ. -/
theorem diameter_ref_distance {n : ℕ} (hn : 4 ≤ n) (ho : n%2=1) (v c : ℕ)
    (hpos : 0 < midpoint n (.D v c)) (hmid : midpoint n (.D v c) ≤ n) :
    (hamming (xtwo n (.D v c)) (xtwo n (Ref n .S (.D v c))) : ℤ) =
      (n:ℤ) - midpoint n (.D v c) := by
  let u := ppos (Ref n .S (.D v c))
  have ref : Ref n .S (.D v c) = .D u c := by simp [Ref,u,swapCol,ppos,show ¬n%2=0 by omega]
  have hm := ref_rep hn (.D v c)
  rw [if_neg (by omega),ref,DNM4BAux.drep hn,DNM4BAux.drep hn] at hm
  have orig := DNM4BAux.drep hn v c
  dsimp [midpoint,plen] at hmid ⊢
  rw [orig] at hmid ⊢
  change _ = 3 - _ - (n:ℤ) + n at hm
  have ord : DNM4BAux.delta n v ≤ DNM4BAux.delta n u := by omega
  rw [ref,diameter_frame_distance hn _ _ _ ord, Nat.cast_sub ord]
  omega

private theorem diameter_labels (p e : List ℕ) (hp : ∀ x ∈ p, x%2=1)
    (he : ∀ x ∈ e, x%2=0 ∧ 0<x) (Ppo : Fin p.length → Option Bool)
    (Ppe Qpe : Fin e.length → Option Bool)
    (po : ∀ k, (Ppo k).isSome = true)
    (pe : ∀ k, (Ppe k).isSome ≠ (Qpe k).isSome) :
    let U := labelVector p e 1 (rowLabel p e Ppo Ppe)
    let V := labelVector p e (-1) (rowLabel p e (fun _ => none) Qpe)
    let w := stdRep p [] e
    (∀ i, (U+V) i=1 ∨ (U+V) i= -1) ∧
      spAct w (U+V) = U-V ∧ spAct w (U-V) = U+V ∧ hamming (U+V) (-(U-V)) = tau p e Ppo Ppe := by
  classical
  let A := rowLabel p e Ppo Ppe
  let B := rowLabel p e (fun _ => none) Qpe
  let U := labelVector p e 1 A
  let V := labelVector p e (-1) B
  have opposite (k) : (A k).isSome ≠ (B k).isSome := by
    obtain ⟨k,rfl⟩ := (rowIndex p e).surjective k
    cases k with
    | inl j => simp [A,B,po]
    | inr j => simpa [A,B] using pe j
  have ua := labelVector_action (p := p) (e := e) (s := 1) (by decide) A (fun _ _ => Or.inl rfl)
  have va := labelVector_action (p := p) (e := e) (s := -1) (by decide) B (fun k hk => by
    obtain ⟨k,rfl⟩ := (rowIndex p e).surjective k
    cases k with
    | inl j => simp [B]
    | inr j =>
      have even := (he (e.get j) (List.get_mem ..)).1
      rw [rowLen_right,even] at hk; contradiction)
  have uh (i) : U ((stdPerm p [] e).symm i) = U i := by simpa [U,spAct,stdRep] using congrFun ua i
  have vh (i) : V ((stdPerm p [] e).symm i) = -V i := by simpa [V,spAct,stdRep] using congrFun va i
  change (∀ i, (U+V) i=1 ∨ (U+V) i= -1) ∧ _ ∧ _ ∧ hamming (U+V) (-(U-V)) = _
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    obtain ⟨k,j,rfl⟩ := rowSlot_surj p e i
    have h := opposite k
    simp only [Pi.add_apply,U,V,labelVector_slot,one_pow,one_mul]
    cases a : A k with
    | none =>
      cases b : B k with
      | none => simp_all
      | some v => rcases neg_pow_sign j.val with z|z <;> cases v <;> simp [letter,z]
    | some u =>
      cases b : B k with
      | none => cases u <;> simp [letter]
      | some v => simp_all
  · funext i
    change (if stdSign p [] e i then -1 else 1) * ((U+V) _) = (U-V) i
    simp [stdRep,uh,vh,sub_eq_add_neg]
  · funext i
    change (if stdSign p [] e i then -1 else 1) * ((U-V) _) = (U+V) i
    simp [stdRep,uh,vh]
  · have h (i) : (U+V) i ≠ (-(U-V)) i ↔ U i ≠ 0 := by
      simp only [Pi.add_apply,Pi.neg_apply,Pi.sub_apply]; omega
    rw [hamming_card]
    simp only [h]
    exact (labelVector_support (p := p) (e := e) (s := 1) (by decide) A).trans (lsize_row p e Ppo Ppe)

private theorem diam_geometry {n t : ℕ} (hn : 4 ≤ n) (odd : t%2=1) (bound : t ≤ n) (c : ℕ) :
    cutPos n t < n ∧ midpoint n (.D (cutPos n t) c) = (n:ℤ)-t := by
  let x : ℤ := (3-(t:ℤ))/2
  have hx : 2*x+t=3 := by dsimp [x]; omega
  have lo := Int.emod_nonneg x (show (n:ℤ) ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos x (show 0 < (n:ℤ) by omega)
  refine ⟨by change (x%n).toNat < n; omega,?_⟩
  have eq : x ≡ ppos (.D (cutPos n t) c) [ZMOD (n:ℤ)] := by
    change x%n = ((x%n).toNat : ℤ)%n
    rw [Int.toNat_of_nonneg lo,Int.emod_emod]
  rw [midpoint,rep_of_bounds _ eq (by change 3 ≤ 2*x+n; omega) (by change 2*x+n ≤ 2*n+2; omega)]
  simp only [plen]; omega

theorem diameterPoint_atom (bij : BIJ) (polys : POLYS) (fz : FZD) (td : TRANSDIM) {p e : List ℕ}
    (hp : ∀ x ∈ p, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x) (ha : p.length%2=1) (hn : 4 ≤ rk p [] e)
    (A : Fin p.length → Option Bool) (B C : Fin e.length → Option Bool) (Q : Fin 0 → Option Bool)
    (valid : QVx.N (.D A B Q C) ∈ qverts p [] e) :
    modelAtom p e (.N (.D A B Q C)) ∈ atomsC (rk p [] e) .S (stdRep p [] e) := by
  classical
  let n := rk p [] e
  let t := tau p e A B
  let v := cutPos n t
  let w := stdRep p [] e
  let U := labelVector p e 1 (rowLabel p e A B)
  let V := labelVector p e (-1) (rowLabel p e (fun _ => none) C)
  let Y : Vec n := U+V
  let c := parityColor n v Y
  let E := PE.D v c
  have val : (∀ k, (A k).isSome=true) ∧ (∀ k,(B k).isSome ≠ (C k).isSome) ∧ t%2=1 ∧ t ≤ n := by
    simpa [qverts,isQVx,isVx,qv,and_assoc,t,n] using valid
  obtain ⟨full,act,act',dist⟩ := diameter_labels p e hp he A B C val.1 val.2.1
  have ac : spAct w Y = U-V := act
  have sq : spAct w (spAct w Y) = Y := by rw [ac]; exact act'
  have ho : n%2=1 := odd_rank hp he ha
  have hc : c<2 := by dsimp [c,parityColor]; split_ifs <;> decide
  have geo := diam_geometry hn val.2.2.1 val.2.2.2 c
  have hv : v < n := geo.1
  have hE : E ∈ polyElems n := DNM1Aux.d_mem.mpr ⟨hv,hc⟩
  have mid : midpoint n E = (n:ℤ)-t := geo.2
  have par := (parityColor_unique hn hv Y c hc).mpr rfl
  have face : IsFace n {(Theta n E,Y)} := (singleton_diameter_iff bij hn hE Y).mpr ⟨full,par⟩
  change AtomC.mk {(Theta n E,Y),gAct n .S w (Theta n E,Y)} ∈ _
  apply atom_pair_of_square bij polys td hn (stdRep_even p e) _ (act_square bij polys hn ho w hE Y sq)
  rw [act_root_label bij polys hn w hE,ref_sign hn]
  by_cases top : midpoint n E = 0
  · have ttop : t=n := by omega
    have cnt : (Finset.univ.filter fun i => Y i ≠ -(spAct w Y i)).card = n := by
      change (Finset.univ.filter fun i => Y i ≠ (-(spAct w Y)) i).card = _
      rw [← hamming_card,ac]
      exact (show hamming Y (-(U-V)) = t from dist).trans ttop
    have all : (Finset.univ.filter fun i => Y i ≠ -(spAct w Y i)) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simp [cnt])
    have Yfull (i : Fin n) : spAct w Y i = 1 ∨ spAct w Y i = -1 := by
      simpa [Y,U,V,w,spAct,stdRep] using full ((stdPerm p [] e).symm i)
    have fix : spAct w Y = Y := by
      funext i
      have hi := Finset.mem_filter.mp (all.symm ▸ Finset.mem_univ i)
      have h := full i
      have h' := Yfull i
      change (Y i=1 ∨ Y i= -1) at h
      have bad : Y i ≠ -(spAct w Y i) := hi.2
      omega
    have eq := (ref_fixed_iff bij polys hn ho hE).mpr (Or.inl top)
    change IsFace n {(Theta n E,Y),(Theta n (Ref n .S E),(if midpoint n E=0 then (1:ℤ) else -1) • spAct w Y)}
    change Ref n .S E=E at eq
    rw [eq]
    simpa only [if_pos top,one_smul,fix,Finset.insert_eq_of_mem (Finset.mem_singleton_self _)] using face
  · let v' := ppos (Ref n .S E)
    have ref : Ref n .S E = .D v' c := by
      simp [E,Ref,v',swapCol,ppos,show ¬ n%2=0 by omega]
    have hE' : PE.D v' c ∈ polyElems n := ref ▸ ((polys bij n hn).1 Fold.S E hE).1
    have hmid : midpoint n E < n := by have := val.2.2.1; omega
    have diff : E ≠ .D v' c := by
      intro eq
      have fixed := (ref_fixed_iff bij polys hn ho hE).mp (ref.trans eq.symm)
      change midpoint n E=0 ∨ midpoint n E=n at fixed
      omega
    have vne : v ≠ v' := by intro eq; apply diff; change PE.D v c = _; rw [eq]
    have comp : IsCompat n {E, .D v' c} := by
      intro a ha b hb ne
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      · exact (ne rfl).elim
      · exact (fz n hn _ hE _ hE' ne).mpr (by simp [E,polyCompat,vne])
      · exact (fz n hn _ hE' _ hE ne).mpr (by simp [E,polyCompat,vne.symm])
      · exact (ne rfl).elim
    have full' (i : Fin n) : (-(spAct w Y)) i=1 ∨ (-(spAct w Y)) i= -1 := by
      have y := full ((stdPerm p [] e).symm i)
      change Y ((stdPerm p [] e).symm i)=1 ∨ Y ((stdPerm p [] e).symm i)= -1 at y
      simpa [w,spAct,stdRep] using (show -Y ((stdPerm p [] e).symm i)=1 ∨ -Y ((stdPerm p [] e).symm i)= -1 by omega)
    rw [if_neg top, neg_one_smul,ref]
    apply (two_diameter_face bij hn hE hE' diff comp Y _ full full' par).mpr
    have dst := diameter_ref_distance hn ho v c (show 0 < midpoint n E by omega) hmid.le
    change (_ : ℤ) = (n:ℤ) - midpoint n E at dst
    rw [show Ref n .S (.D v c) = _ from ref, mid] at dst
    rw [ac]
    change hamming (U+V) (-(U-V)) = _
    change hamming (U+V) (-(U-V)) = t at dist
    change (hamming (xtwo n E) (xtwo n (.D v' c)) : ℤ)=(n:ℤ)-(n-t) at dst
    rw [dist]
    exact_mod_cast (show (t:ℤ) = hamming (xtwo n E) (xtwo n (.D v' c)) by omega)

theorem read_diameter (bij : BIJ) (polys : POLYS) (td : TRANSDIM) {p e : List ℕ}
    (hp : ∀ x ∈ p, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x) (ha : p.length%2=1) (hn : 4 ≤ rk p [] e)
    {a : AtomC (rk p [] e)} (hat : a ∈ atomsC (rk p [] e) .S (stdRep p [] e))
    {v c : ℕ} (hE : PE.D v c ∈ polyElems (rk p [] e)) (y : Vec (rk p [] e))
    (hy : (Theta (rk p [] e) (.D v c),y) ∈ a.val) (hi : midpoint (rk p [] e) (.D v c) < rk p [] e) :
    ∃ A B Q C, QVx.N (.D A B Q C) ∈ qverts p [] e ∧ modelAtom p e (.N (.D A B Q C)) = a := by
  classical
  let n := rk p [] e
  let w := stdRep p [] e
  let E := PE.D v c
  let G := Ref n .S E
  let v' := ppos G
  have odd := odd_rank hp he ha
  have hw := stdRep_even p e
  have ref : G = .D v' c := by simp [G,E,Ref,v',ppos,swapCol,show n%2≠0 by omega]
  have hG : PE.D v' c ∈ polyElems n := ref ▸ ((polys bij n hn).1 .S E hE).1
  obtain ⟨sq,fc,shape,face⟩ := orbit_label_data bij polys td hn odd hw hat hE y hy
  have sy := face_subset face (Finset.singleton_subset_iff.mpr hy)
  obtain ⟨full,par⟩ := (singleton_diameter_iff bij hn hE y).mp sy
  obtain ⟨P,T,comp,absent,raw⟩ := diameter_dictionary (row_positive hp he) y full sq
  let A := fun k => P (rowIndex p e (.inl k))
  let B := fun k => P (rowIndex p e (.inr k))
  let C := fun k => T (rowIndex p e (.inr k))
  let Q : Fin 0 → Option Bool := Fin.elim0
  have pcode : rowLabel p e A B = P := rowLabel_split ..
  have noOdd (k : Fin p.length) : T (rowIndex p e (.inl k)) = none := by
    apply absent
    rw [rowLen_left]
    exact hp _ (List.get_mem ..)
  have tcode : rowLabel p e (fun _ => Option.none) C = T := by
    funext j
    obtain ⟨j,rfl⟩ := (rowIndex p e).surjective j
    cases j with
    | inl k => simp [noOdd]
    | inr k => simp [C]
  have po (k) : (A k).isSome = true := by
    apply Option.isSome_iff_ne_none.mpr
    intro hz
    exact ((comp (rowIndex p e (.inl k))).mp hz) (noOdd k)
  have pe (k) : (B k).isSome ≠ (C k).isSome := by
    have h := comp (rowIndex p e (.inr k))
    change B k=none ↔ C k≠none at h
    cases b : B k <;> cases q : C k <;> simp_all
  let t := tau p e A B
  have raw' : y = labelVector p e 1 (rowLabel p e A B) +
      labelVector p e (-1) (rowLabel p e (fun _ => none) C) := by rwa [pcode,tcode]
  obtain ⟨_,ac,_,dist⟩ := diameter_labels p e hp he A B C po pe
  have size : hamming y (-(spAct w y)) = t := by rw [raw',ac]; exact dist
  have m : (t:ℤ) = (n:ℤ)-midpoint n E := by
    by_cases top : midpoint n E=0
    · have rr := (ref_fixed_iff bij polys hn odd hE).mpr (Or.inl top)
      have hz : (Theta n E,spAct w y) ∈ a.val := by
        rw [shape,ref_sign hn,rr,if_pos top,one_smul]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have same : y = spAct w y := congrArg Prod.snd (face_inj_fst bij hn face hy hz rfl)
      have everywhere : Finset.univ.filter (fun i => y i ≠ (-y) i) = Finset.univ := by
        ext i; rcases full i with h|h <;> simp [h]
      rw [← same,hamming_card,everywhere,Finset.card_univ,Fintype.card_fin] at size
      rw [top,sub_zero]; exact_mod_cast size.symm
    · have positive := (midpoint_bounds hn E).1
      have ne : E ≠ .D v' c := by
        intro eq
        have := (ref_fixed_iff bij polys hn odd hE).mp (ref.trans eq.symm)
        change midpoint n E=0 ∨ midpoint n E=n at this
        have small : midpoint n E<n := hi
        omega
      have fc' : IsCompat n {E,.D v' c} := ref ▸ fc
      have pair : IsFace n {(Theta n E,y),(Theta n (.D v' c),-(spAct w y))} := by
        rw [shape,ref_sign hn,if_neg top,neg_one_smul,show Ref n .S E = _ from ref] at face
        exact face
      have full' (i) : (-(spAct w y)) i=1 ∨ (-(spAct w y)) i= -1 := by
        have h := full ((stdPerm p [] e).symm i)
        simp [w,spAct,stdRep,Pi.neg_apply]; omega
      have d := (two_diameter_face bij hn hE hG ne fc' y _ full full' par).mp pair
      have g := diameter_ref_distance hn odd v c (lt_of_le_of_ne (show 0≤midpoint n E from positive) (Ne.symm top)) hi.le
      rw [show Ref n .S (.D v c) = _ from ref, ← d,size] at g
      exact g
  have oddT : t%2=1 := by
    change (t:ℤ) = (n:ℤ) - (2*wrep n E + (n:ℤ)-3) at m
    omega
  have tle : t≤n := by have h : 0≤midpoint n E := (midpoint_bounds hn E).1; omega
  have pos := (DNM1Aux.d_mem.mp hE).1
  have col := (DNM1Aux.d_mem.mp hE).2
  have vcode : cutPos n t = v := by
    change (t:ℤ) = (n:ℤ)-(2*wrep n E+(n:ℤ)-3) at m
    have x : (3-(t:ℤ))/2 = wrep n E := by omega
    have r := DNM1Aux.rep_mod n E
    change wrep n E % n = (v:ℤ)%n at r
    change ((3-(t:ℤ))/2 % n).toNat = v
    rw [x,r,Int.emod_eq_of_lt (by positivity) (by exact_mod_cast pos),Int.toNat_natCast]
  have color := (parityColor_unique hn pos y c col).mp par
  have good : QVx.N (.D A B Q C) ∈ qverts p [] e := by
    simp [qverts,isQVx,isVx,qv,po,pe,show tau p e A B % 2=1 from oddT,tle,t] <;> exact tle
  have point : diameterPoint p e A B C = (Theta n E,y) := by
    change (Theta n (.D (cutPos n t) (parityColor n (cutPos n t) _)),_) = _
    rw [vcode,← raw',← color]
  refine ⟨A,B,Q,C,good,?_⟩
  cases a with
  | mk σ =>
    apply congrArg AtomC.mk
    change {diameterPoint p e A B C,gAct n .S w (diameterPoint p e A B C)} = σ
    rw [point]
    exact (atom_eq_pair bij polys td hn hw hat hy).symm

theorem modelAtom_surjOn (bij : BIJ) (polys : POLYS) (fz : FZD) (td : TRANSDIM) {p e : List ℕ}
    (hp : ∀ x ∈ p, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x) (ha : p.length%2=1) (hn : 4 ≤ rk p [] e) :
    Set.SurjOn (modelAtom p e) (↑(qverts p [] e)) (↑(atomsC (rk p [] e) .S (stdRep p [] e))) := by
  classical
  intro a hat
  have odd := odd_rank hp he ha
  have hw := stdRep_even p e
  obtain ⟨E,hE,y,hy,hi⟩ := canonical_member bij polys td hn odd hat
  cases E with
  | D v c =>
    obtain ⟨A,B,Q,C,h,eq⟩ := read_diameter bij polys td hp he ha hn hat hE y hy hi
    exact ⟨.N (.D A B Q C),h,eq⟩
  | P v L =>
    let n := rk p [] e
    let w := stdRep p [] e
    let E := PE.P v L
    by_cases mid : midpoint n E=0
    · obtain ⟨_,_,shape,face⟩ := orbit_label_data bij polys td hn odd hw hat hE y hy
      have eq := (ref_fixed_iff bij polys hn odd hE).mpr (Or.inl mid)
      rw [eq,ref_sign hn,if_pos mid,one_smul] at shape
      have hy' : (Theta n E,spAct w y) ∈ a.val := by rw [shape]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have fixed : (Theta n E,y) = (Theta n E,spAct w y) := face_inj_fst bij hn face hy hy' rfl
      rw [← fixed,Finset.insert_eq_of_mem (Finset.mem_singleton_self _)] at shape
      have singleton : a = AtomC.mk {(Theta n E,y)} := by cases a; exact congrArg AtomC.mk shape
      obtain ⟨A,B,h,val⟩ := fPoint_surj bij polys td hp he ha hn hE y (singleton ▸ hat)
      exact ⟨.N (.F A B),h,by rw [singleton]; change AtomC.mk {fPoint p e A B} = _; rw [val]⟩
    · obtain ⟨al,I,h,eq⟩ := read_cap bij polys fz td hp he ha hn hat hE y hy
          (lt_of_le_of_ne (show 0 ≤ midpoint n E from (midpoint_bounds hn E).1) (Ne.symm mid)) hi
      exact ⟨.C al I,h,eq⟩

theorem modelAtom_mapsTo (bij : BIJ) (polys : POLYS) (fz : FZD) (td : TRANSDIM) {p e : List ℕ}
    (hp : ∀ x ∈ p, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x) (ha : p.length%2=1) (hn : 4 ≤ rk p [] e) :
    Set.MapsTo (modelAtom p e) (↑(qverts p [] e)) (↑(atomsC (rk p [] e) .S (stdRep p [] e))) := by
  intro x hx
  cases x with
  | C al I => exact capPoint_atom bij polys fz td hp he ha hn al I hx
  | N x =>
    cases x with
    | F A B => exact fPoint_atom bij polys td hp he ha hn A B hx
    | T A B => exact (no_T_vertex hp he ha A B hx).elim
    | D A B Q C => exact diameterPoint_atom bij polys fz td hp he ha hn A B C Q hx

private def quarterEntry (p e : List ℕ) :
    QVx p.length 0 e.length (rk p [] e+1) → PE × Vec (rk p [] e)
  | .N (.F A B) => (.P (cutPos (rk p [] e) (levF p e A B)) (levF p e A B),(fPoint p e A B).2)
  | .N (.T _ _) => (.P 0 0,0)
  | .N (.D A B _ C) =>
    let Y := (diameterPoint p e A B C).2
    let v := cutPos (rk p [] e) (tau p e A B)
    (.D v (parityColor _ v Y),Y)
  | .C al I => (.P (((al.val+3)/2)%(rk p [] e)) (capU e I/2+1),(capPoint p e al I).2)

private theorem quarterEntry_valid {p e : List ℕ} (hp : ∀ x ∈ p, x%2=1)
    (he : ∀ x ∈ e, x%2=0 ∧ 0<x) (ha : p.length%2=1) (hn : 4 ≤ rk p [] e)
    {x} (hx : x ∈ qverts p [] e) :
    let z := quarterEntry p e x
    z.1 ∈ polyElems (rk p [] e) ∧ midpoint (rk p [] e) z.1 < rk p [] e ∧
      (Theta (rk p [] e) z.1,z.2) ∈ (modelAtom p e x).val := by
  cases x with
  | C al I =>
    have h : (al.val%2=1 ∧ al.val≤rk p [] e) ∧
        ((beta e al.val I)%2=1 ∧ beta e al.val I≤rk p [] e) ∧ al.val+4≤beta e al.val I := by
      simpa [qverts,isQVx,qv,and_assoc] using hx
    have g := cap_geometry hn h.1.1 h.2.1.2 h.2.2
    exact ⟨g.1,lt_of_eq_of_lt g.2.1 g.2.2.2,Finset.mem_insert_self ..⟩
  | N a =>
    cases a with
    | T A B => exact (no_T_vertex hp he ha A B hx).elim
    | F A B =>
      let L := levF p e A B
      have h : (L%2=1 ∧ L≤rk p [] e) ∧ 2≤L ∧ L+1≤rk p [] e := by
        simpa [qverts,isQVx,isVx,qv,L,and_assoc] using hx
      have g := cut_geometry hn h.1.1 h.2.1 h.2.2
      exact ⟨g.1,lt_of_eq_of_lt g.2 (by omega),Finset.mem_singleton_self _⟩
    | D A B Q C =>
      let t := tau p e A B
      let v := cutPos (rk p [] e) t
      let c := parityColor (rk p [] e) v (diameterPoint p e A B C).2
      have h : t%2=1 ∧ t≤rk p [] e := by
        simp [qverts,isQVx,isVx,qv,t] at hx; tauto
      have g := diam_geometry hn h.1 h.2 c
      have small : c<2 := by dsimp [c,parityColor]; split_ifs <;> decide
      refine ⟨DNM1Aux.d_mem.mpr ⟨g.1,small⟩,?_,Finset.mem_insert_self ..⟩
      change midpoint _ (.D v c) < _
      rw [g.2]; omega

theorem modelAtom_injOn (bij : BIJ) (polys : POLYS) (fz : FZD) (td : TRANSDIM) {p e : List ℕ}
    (hp : ∀ x ∈ p, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x) (ha : p.length%2=1) (hn : 4 ≤ rk p [] e) :
    Set.InjOn (modelAtom p e) (↑(qverts p [] e)) := by
  intro x hx y hy eq
  have a := quarterEntry_valid hp he ha hn hx
  have b := quarterEntry_valid hp he ha hn hy
  obtain ⟨roots,labels⟩ := canonical_member_unique bij polys td hn (odd_rank hp he ha) (stdRep_even p e)
    (modelAtom_mapsTo bij polys fz td hp he ha hn hx) a.1 b.1 a.2.1 b.2.1 a.2.2 (eq.symm ▸ b.2.2)
  have capF (al I A B) (cap : QVx.C al I ∈ qverts p [] e) (cut : QVx.N (.F A B) ∈ qverts p [] e) :
      (quarterEntry p e (.C al I)).1 ≠ (quarterEntry p e (.N (.F A B))).1 := by
    have cc : (al.val%2=1 ∧ al.val≤rk p [] e) ∧
        ((beta e al.val I)%2=1 ∧ beta e al.val I≤rk p [] e) ∧ al.val+4≤beta e al.val I := by
      simpa [qverts,isQVx,qv,and_assoc] using cap
    let L := levF p e A B
    have ff : (L%2=1 ∧ L≤rk p [] e) ∧ 2≤L ∧ L+1≤rk p [] e := by
      simpa [qverts,isQVx,isVx,qv,L,and_assoc] using cut
    have c := cap_geometry hn cc.1.1 cc.2.1.2 cc.2.2
    have f := cut_geometry hn ff.1.1 ff.2.1 ff.2.2
    intro h
    have m := congrArg (midpoint (rk p [] e)) h
    change midpoint _ (.P _ _) = midpoint _ (.P (cutPos (rk p [] e) L) L) at m
    rw [c.2.1,f.2] at m
    have lt := c.2.2.1
    omega
  cases x with
  | C al I =>
    cases y with
    | C al' J =>
      have code : itemVector p e (rowLabel p e (fun _ => none) I) = itemVector p e (rowLabel p e (fun _ => none) J) := by
        funext i
        have eq := congrFun labels i
        change 2*_ = 2*_ at eq; omega
      obtain rfl := cap_labels_injective p e he code
      have h := PE.P.inj roots
      have h₀ : al.val%2=1 := by simp [qverts,isQVx,qv] at hx; tauto
      have h₁ : al'.val%2=1 := by simp [qverts,isQVx,qv] at hy; tauto
      have r := h.1
      change ((al.val+3)/2)%(rk p [] e) = ((al'.val+3)/2)%(rk p [] e) at r
      have l := al.isLt
      have l' := al'.isLt
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at r
      have eq : al=al' := Fin.ext (by omega)
      rw [eq]
    | N z =>
      cases z with
      | T A B => exact (no_T_vertex hp he ha A B hy).elim
      | F A B => exact (capF _ _ _ _ hx hy roots).elim
      | D => cases roots
  | N z =>
    cases z with
    | T A B => exact (no_T_vertex hp he ha A B hx).elim
    | F A B =>
      cases y with
      | C => exact (capF _ _ _ _ hy hx roots.symm).elim
      | N z =>
        cases z with
        | T U V => exact (no_T_vertex hp he ha U V hy).elim
        | D => cases roots
        | F A' B' =>
          obtain ⟨rfl,rfl⟩ := fPoint_unique hp he (Prod.ext (congrArg (Theta _) roots) labels)
          rfl
    | D A B Q C =>
      cases y with
      | C => cases roots
      | N z =>
        cases z with
        | T U V => exact (no_T_vertex hp he ha U V hy).elim
        | F => cases roots
        | D A' B' Q' C' =>
          obtain ⟨rfl,rfl,rfl⟩ := diameter_labels_injective hp he labels
          rw [Subsingleton.elim Q Q']

private theorem hamming_between {n : ℕ} (X Y Z : Vec n) :
    hamming X Y + hamming Y Z = hamming X Z ↔
      ∀ i, cost (X i) (Y i) + cost (Y i) (Z i) = cost (X i) (Z i) := by
  classical
  let c := fun i => cost (X i) (Z i)
  let b := fun i => cost (X i) (Y i) + cost (Y i) (Z i)
  have le (i) : c i ≤ b i := by dsimp [b,c,cost]; split_ifs <;> simp_all
  have total : (∑ i, (b i-c i)) + ∑ i, c i = ∑ i, b i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (le i)
  change (∑ i, cost (X i) (Y i)) + ∑ i, cost (Y i) (Z i) = ∑ i, c i ↔ ∀ i, b i = c i
  rw [← Finset.sum_add_distrib]
  change (∑ i, b i) = ∑ i, c i ↔ _
  constructor
  · intro h i
    have z : ∑ i, (b i-c i) = 0 := by omega
    have one := (Finset.sum_eq_zero_iff.mp z) i (Finset.mem_univ i)
    exact Nat.le_antisymm (by omega) (le i)
  · intro h; exact Finset.sum_congr rfl fun i _ => h i

private theorem perm_of_chain {α ι : Type*} [Fintype α] [Fintype ι]
    (d : ι → ℕ) (A B : ι → Finset α)
    (ale : ∀ j k, d j ≤ d k → A j ⊆ A k) (ble : ∀ j k, d j ≤ d k → B j ⊆ B k)
    (cnt : ∀ j, (A j).card = (B j).card) :
    ∃ π : Equiv.Perm α, ∀ i j, π i ∈ B j ↔ i ∈ A j := by
  classical
  let key (C : ι → Finset α) (i : α) := Finset.univ.filter fun j => i ∈ C j
  have base (P : Finset ι) : (DNM4AAux.mass A P ∅).card = (DNM4AAux.mass B P ∅).card := by
    by_cases hP : P.Nonempty
    · obtain ⟨m,hm,hmin⟩ := P.exists_min_image d hP
      have minSet (C : ι → Finset α) (cle : ∀ j k, d j ≤ d k → C j ⊆ C k) :
          DNM4AAux.mass C P ∅ = C m := by
        ext i
        simp only [DNM4AAux.mass,Finset.mem_filter,Finset.mem_univ,true_and,
          Finset.notMem_empty,IsEmpty.forall_iff,implies_true,and_true]
        exact ⟨fun h => h m hm, fun h j hj => cle m j (hmin j hj) h⟩
      rw [minSet _ ale,minSet _ ble,cnt]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hP,DNM4AAux.mass]
  have fiber (C : ι → Finset α) (P : Finset ι) :
      (Finset.univ.filter fun i => key C i = P) = DNM4AAux.mass C P (Finset.univ \ P) := by
    ext i
    simp only [DNM4AAux.mass,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff]
    constructor
    · rintro rfl
      simp [key]
    · rintro ⟨pos,neg⟩
      ext j; simp only [key,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨fun h => by by_contra hn; exact neg j hn h, pos j⟩
  obtain ⟨π,hπ⟩ := DNM4AAux.matchFibers (key A) (key B)
    (fun P => by rw [fiber,fiber]; exact DNM4AAux.mass_eq _ _ base _ _)
  exact ⟨π,fun i j => by simpa [key] using Finset.ext_iff.mp (hπ i) j⟩

/-- Common realization of binary-sign vectors along a Hamming geodesic
follows from equal pair distances. -/
private theorem chain_realize {ι : Type*} [Fintype ι] {n : ℕ}
    (d : ι → ℕ) (o : ι) (least : ∀ j, d o ≤ d j) (X Y : ι → Vec n)
    (xf : ∀ j i, X j i=1 ∨ X j i= -1) (yf : ∀ j i, Y j i=1 ∨ Y j i= -1)
    (line : ∀ j k, d j ≤ d k → hamming (X o) (X j) + hamming (X j) (X k) = hamming (X o) (X k))
    (eq : ∀ j k, hamming (X j) (X k) = hamming (Y j) (Y k)) :
    ∃ u : SPerm n, ∀ j, Y j = spAct u (X j) := by
  classical
  let S (T : ι → Vec n) (j : ι) := Finset.univ.filter fun i => T j i ≠ T o i
  have chain (T : ι → Vec n) (geo : ∀ j k, d j ≤ d k →
      hamming (T o) (T j) + hamming (T j) (T k) = hamming (T o) (T k)) (j k) (h : d j ≤ d k) :
      S T j ⊆ S T k := by
    intro i hi
    obtain ⟨_,ne⟩ := Finset.mem_filter.mp hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro agree
    have c := (hamming_between ..).mp (geo j k h) i
    simp [cost,agree,ne,Ne.symm ne] at c
  have size (T : ι → Vec n) (j) : (S T j).card = hamming (T o) (T j) := by
    simp [S,hamming_card,eq_comm]
  obtain ⟨π,mem⟩ := perm_of_chain d (S X) (S Y) (chain X line)
    (chain Y (fun j k h => by rw [← eq,← eq,← eq]; exact line j k h))
    (fun j => by rw [size,size,eq])
  let u : SPerm n := (π,fun i => decide (Y o i ≠ X o (π.symm i)))
  refine ⟨u,fun j => ?_⟩
  funext i
  have sign := mem (π.symm i) j
  simp [S] at sign
  rcases xf j (π.symm i) with a|a <;> rcases yf j i with b|b <;>
    rcases xf o (π.symm i) with c|c <;> rcases yf o i with e|e <;> simp_all [u,spAct]

theorem concrete_cfg_flag (bij : BIJ) (polys : POLYS) (fz : FZD) {n : ℕ} (hn : 4 ≤ n)
    {f : Finset PE} (hf : f ⊆ polyElems n) (hc : IsCompat n f) (y : PE → Vec n)
    (pairs : ∀ E ∈ f, ∀ G ∈ f, IsFace n (cfg n {E,G} y)) : IsFace n (cfg n f y) := by
  classical
  apply face_of_pairs_and_diameters bij polys fz hn hf hc y pairs
  have pair (E) (he : E ∈ f) (G) (hg : G ∈ f) :
      ∃ u : SPerm n, y E = spAct u (xtwo n E) ∧ y G = spAct u (xtwo n G) := by
    have sub := Finset.insert_subset he (Finset.singleton_subset_iff.mpr hg)
    obtain ⟨u,_,eq⟩ := (DNM4AAux.faceOrb bij hn (sub.trans hf)
      (fun a ha b hb => hc a (sub ha) b (sub hb)) y).mp (pairs E he G hg)
    exact ⟨u,eq E (by simp),eq G (by simp)⟩
  rcases DNM4BAux.diam_cases hn hf hc fz with none | mono | ⟨v,hv⟩
  · exact ⟨(Equiv.refl _,fun _ => false),fun E he no => by simp [none E he] at no⟩
  · obtain ⟨⟨G,hG,hD⟩,colors⟩ := mono
    let D := f.filter fun E => isChord E = false
    let ι := {E // E ∈ D}
    have hf' (i : ι) := (Finset.mem_filter.mp i.property).1
    have hd' (i : ι) := (Finset.mem_filter.mp i.property).2
    let c := DNM4B.dcol G
    have diam (i : ι) : i.val = PE.D (ppos i.val) c := by
      have eq := colors G hG i.val (hf' i) hD (hd' i)
      have h := hd' i
      cases e : i.val with
      | P => simp [e,isChord] at h
      | D v b => simp [c,e,DNM4B.dcol,ppos] at eq ⊢; exact eq.symm
    let d (i : ι) := DNM4BAux.delta n (ppos i.val)
    let X (i : ι) := xtwo n i.val
    let Y (i : ι) := y i.val
    have XF (i : ι) (j : Fin n) : X i j=1 ∨ X i j= -1 := by
      exact (congrArg (fun E => xtwo n E j=1 ∨ xtwo n E j= -1) (diam i)).mpr
        (DNM4BAux.diameter_full hn (ppos i.val) c j)
    have YF (i : ι) (k : Fin n) : Y i k=1 ∨ Y i k= -1 := by
      obtain ⟨u,eq,_⟩ := pair i.val (hf' i) i.val (hf' i)
      change y i.val k = 1 ∨ y i.val k = -1
      rw [eq]
      rcases XF i (u.1.symm k) with h|h <;> change xtwo n i.val (u.1.symm k) = _ at h <;>
        cases s : u.2 k <;> simp [spAct,s,h]
    have ne : (Finset.univ : Finset ι).Nonempty := ⟨⟨G,Finset.mem_filter.mpr ⟨hG,hD⟩⟩,Finset.mem_univ _⟩
    obtain ⟨o,_,low⟩ := Finset.univ.exists_min_image d ne
    have least (i : ι) := low i (Finset.mem_univ _)
    have eq (i j : ι) : hamming (X i) (X j) = hamming (Y i) (Y j) := by
      obtain ⟨u,ei,ej⟩ := pair _ (hf' i) _ (hf' j)
      simpa [X,Y,ei,ej] using (hamming_action u (xtwo n i.val) (xtwo n j.val)).symm
    have line (i j : ι) (hij : d i ≤ d j) :
        hamming (X o) (X i) + hamming (X i) (X j) = hamming (X o) (X j) := by
      apply (hamming_between ..).mpr
      intro k
      obtain ⟨r,rfl⟩ := (DNM4BAux.idxPerm hn).surjective k
      have coord (s : ι) : X s (DNM4BAux.idxPerm hn r) =
          (if r.val < d s then -1 else 1) * DNM4BAux.signAt n c r := by
        change xtwo n s.val (DNM4BAux.idx hn r) = _
        calc
          _ = xtwo n (.D (ppos s.val) c) (DNM4BAux.idx hn r) :=
            congrArg (fun E => xtwo n E (DNM4BAux.idx hn r)) (diam s)
          _ = _ := DNM4BAux.diameter_coord hn _ _ _
      rw [coord,coord,coord]
      have ho := least i
      split_ifs <;> first | omega | simp [cost]
    obtain ⟨u,all⟩ := chain_realize d o least X Y XF YF line eq
    exact ⟨u,fun E he hd => all ⟨E,Finset.mem_filter.mpr ⟨he,hd⟩⟩⟩
  · obtain ⟨u,h₀,h₁⟩ := pair _ hv.1 _ hv.2.1
    refine ⟨u,fun E he hd => ?_⟩
    cases E with
    | P => contradiction
    | D w c =>
      obtain ⟨rfl,rfl|rfl⟩ := hv.2.2 w c he
      · exact h₀
      · exact h₁

theorem concrete_flag (bij : BIJ) (polys : POLYS) (fz : FZD) {n : ℕ} (hn : 4 ≤ n)
    (σ : Finset (Vec n × Vec n)) (pairs : ∀ p ∈ σ, ∀ q ∈ σ, IsFace n {p,q}) :
    IsFace n σ := by
  classical
  let fibers (E : PE) := ∃ y, (Theta n E,y) ∈ σ
  let f := (polyElems n).filter fibers
  let y (E : PE) : Vec n := if h : fibers E then h.choose else 0
  have hf : f ⊆ polyElems n := Finset.filter_subset _ _
  have present (E : PE) (he : E ∈ f) : (Theta n E,y E) ∈ σ := by
    have h := (Finset.mem_filter.mp he).2
    simpa [y,h] using h.choose_spec
  have comp : IsCompat n f := by
    intro E he F hF ne
    obtain ⟨g,hg,hcomp,u,_,image⟩ := pairs _ (present E he) _ (present F hF)
    have lift (G : PE) (hG : G ∈ f) (hm : (Theta n G,y G) ∈ sigma n g u) : G ∈ g := by
      obtain ⟨H,hH,eq⟩ := Finset.mem_image.mp hm
      exact (bij n hn).2.1 (hg hH) (hf hG) (congrArg Prod.fst eq) ▸ hH
    apply hcomp E (lift _ he (image ▸ (by simp))) F (lift _ hF (image ▸ (by simp))) ne
  have eq : cfg n f y = σ := by
    ext p
    constructor
    · intro hp; obtain ⟨E,he,rfl⟩ := Finset.mem_image.mp hp; exact present E he
    · intro hp
      obtain ⟨g,hg,_,u,_,eq⟩ := pairs p hp p hp
      have hm : p ∈ sigma n g u := eq ▸ (by simp)
      obtain ⟨E,he,rfl⟩ := Finset.mem_image.mp hm
      have he' : E ∈ f := Finset.mem_filter.mpr ⟨hg he,_,hp⟩
      have h := pairs _ (present E he') _ hp
      exact Finset.mem_image.mpr ⟨E,he',face_inj_fst bij hn h (by simp) (by simp) rfl⟩
  rw [← eq]
  apply concrete_cfg_flag bij polys fz hn hf comp y
  intro E he G hg
  simpa [cfg] using pairs _ (present E he) _ (present G hg)

theorem atom_flag (bij : BIJ) (polys : POLYS) (fz : FZD) (td : TRANSDIM)
    {n : ℕ} (hn : 4 ≤ n) {F : Fold} {w : SPerm n} (hw : IsEven w)
    (A : Finset (AtomC n)) (hA : A ⊆ atomsC n F w)
    (pairs : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → IsFace n (a.val ∪ b.val)) :
    IsFace n (A.biUnion AtomC.val) := by
  classical
  apply concrete_flag bij polys fz hn
  intro p hp q hq
  obtain ⟨a,ha,hpa⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨b,hb,hqb⟩ := Finset.mem_biUnion.mp hq
  by_cases eq : a=b
  · subst b
    have h := Finset.mem_filter.mp (mem_atoms_iff.mp (hA ha))
    apply face_subset (((td bij polys n hn F w hw).1 _).mp h.1)
    exact Finset.insert_subset hpa (Finset.singleton_subset_iff.mpr hqb)
  · apply face_subset (pairs a ha b hb eq)
    exact Finset.insert_subset (Finset.mem_union_left _ hpa)
      (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hqb))

/-- For two known faces, only the pairs joining their two sets of points
need to be tested. -/
theorem two_faces_union (bij : BIJ) (polys : POLYS) (fz : FZD) {n : ℕ} (hn : 4 ≤ n)
    {σ τ : Finset (Vec n × Vec n)} (hσ : IsFace n σ) (hτ : IsFace n τ) :
    IsFace n (σ ∪ τ) ↔ ∀ x ∈ σ, ∀ y ∈ τ, IsFace n {x,y} := by
  classical
  constructor
  · intro h x hx y hy
    exact face_subset h (Finset.insert_subset (Finset.mem_union_left _ hx)
      (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hy)))
  · intro h
    apply concrete_flag bij polys fz hn
    intro x hx y hy
    rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy
    · exact face_subset hσ (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
    · exact h x hx y hy
    · simpa [Finset.pair_comm] using h y hy x hx
    · exact face_subset hτ (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))

private def arcTest {n : ℕ} (d : ℤ) (L M : ℕ) (X Y : Vec n) : Prop :=
  (d + M ≤ L ∧ lsub Y X) ∨ (d + L ≤ M ∧ lsub X Y) ∨
    ((L:ℤ) + M ≤ d ∧ ldisj X Y)

theorem disj_comm {n : ℕ} (X Y : Vec n) : ldisj X Y ↔ ldisj Y X := by
  constructor <;> intro h i nz eq <;> apply h i (by omega) <;> omega

private theorem sub_neg {n : ℕ} (X Y : Vec n) : lsub (-X) (-Y) ↔ lsub X Y := by
  unfold lsub; simp only [Pi.neg_apply,neg_ne_zero,neg_inj]

private theorem disj_neg {n : ℕ} (X Y : Vec n) : ldisj (-X) (-Y) ↔ ldisj X Y := by
  unfold ldisj; simp only [Pi.neg_apply,neg_ne_zero,ne_eq,neg_inj]

private theorem arcTest_neg {n L M : ℕ} (d : ℤ) (X Y : Vec n) :
    arcTest d L M (-X) (-Y) ↔ arcTest d L M X Y := by
  simp only [arcTest,sub_neg,disj_neg]

private theorem chord_tests {n v u L M : ℕ} (bij : BIJ) (polys : POLYS) (fz : FZD)
    (hn : 4 ≤ n) (hE : PE.P v L ∈ polyElems n) (hG : PE.P u M ∈ polyElems n)
    (ne : PE.P v L ≠ .P u M) (X Y : Vec n)
    (hx : IsFace n {(Theta n (.P v L),(2:ℤ) • X)})
    (hy : IsFace n {(Theta n (.P u M),(2:ℤ) • Y)}) :
    let d := |midpoint n (.P u M) - midpoint n (.P v L)|
    IsFace n {(Theta n (.P v L),(2:ℤ) • X),(Theta n (.P u M),(2:ℤ) • Y)} ↔
      arcTest d L M X Y ∧ arcTest (2*n-d) L M X (-Y) := by
  let E := PE.P v L
  let G := PE.P u M
  let d := |midpoint n G - midpoint n E|
  let gap := fun s t : Bool => if s=t then d else 2*(n:ℤ)-d
  have be := midpoint_bounds hn E
  have bg := midpoint_bounds hn G
  have norm (a b : ℤ) (ha : 0 ≤ a ∧ a < 2*n) (hb : 0 ≤ b ∧ b < 2*n) (s t : Bool) :
      |b-a+2*(if s=t then 0 else if b≤a then 1 else -1)*(n:ℤ)| =
        if s=t then |b-a| else 2*(n:ℤ)-|b-a| := by
    by_cases h : s=t <;> by_cases k : b≤a <;> simp [h,k,abs_eq_max_neg] <;> omega
  have boxes (s t : Bool) :
      (far n G t ⊆ far n E s ↔ gap s t + M ≤ L) ∧
      (far n E s ⊆ far n G t ↔ gap s t + L ≤ M) ∧
      (Disjoint (far n G t) (far n E s) ↔ (L:ℤ)+M ≤ gap s t) := by
    have a := chord_intervals hn hE hG rfl rfl s t
    have b := chord_intervals hn hG hE rfl rfl t s
    dsimp only [plen] at a b
    rw [norm _ _ be bg] at a
    rw [norm _ _ bg be,abs_sub_comm (midpoint n E) (midpoint n G)] at b
    have swap : (t=s)=(s=t) := propext eq_comm
    exact ⟨a.1,by simpa only [gap,d,swap] using b.1,a.2⟩
  have leL := (DNM1Aux.p_mem.mp hE).2.1
  have leM := (DNM1Aux.p_mem.mp hG).2.1
  have gap_pos (s t : Bool) : 0 ≤ gap s t := by
    dsimp only [gap,d]; split_ifs <;> simp only [abs_eq_max_neg] <;> omega
  have unequal (s t : Bool) (h₁ : gap s t + M ≤ L) (h₂ : gap s t + L ≤ M) : False := by
    have := gap_pos s t
    obtain rfl : L=M := by omega
    have vu : v≠u := fun eq => ne (by rw [eq])
    exact distinct_equal_chords hn hE hG vu s t ((boxes s t).1.mpr h₁)
  let test (s t : Bool) := arcTest (gap s t) L M (lab ((2:ℤ) • X) s) (lab ((2:ℤ) • Y) t)
  have four : (∀ s t, test s t) ↔ arcTest d L M X Y ∧ arcTest (2*n-d) L M X (-Y) := by
    constructor
    · intro h
      exact ⟨by simpa only [test,gap,if_pos rfl,ite_true,chord_lab_pos] using h false false,
        by simpa only [test,gap,Bool.false_eq_true,if_false,chord_lab_pos,chord_lab_neg] using h false true⟩
    · rintro ⟨h,k⟩ s t
      cases s <;> cases t
      · exact (show test false false from by simpa only [test,gap,if_pos rfl,ite_true,chord_lab_pos] using h)
      · simpa only [test,gap,Bool.false_eq_true,if_false,chord_lab_pos,chord_lab_neg] using k
      · have z := (arcTest_neg (L := L) (M := M) (2*n-d) X (-Y)).mpr k
        simpa only [test,gap,Bool.true_eq_false,if_false,chord_lab_pos,chord_lab_neg,neg_neg] using z
      · simpa only [test,gap,if_pos rfl,ite_true,chord_lab_neg,arcTest_neg] using h
  change IsFace n {(Theta n E,_),(Theta n G,_)} ↔ _
  rw [← four,two_chord_face bij polys fz hn hE hG rfl rfl ne _ _ hx hy]
  constructor
  · rintro ⟨compat,forward,back⟩ s t
    have hf : {E,G} ⊆ polyElems n := Finset.insert_subset hE (Finset.singleton_subset_iff.mpr hG)
    have chord : ∀ a ∈ ({E,G} : Finset PE), isChord a=true := by
      intro a ha; simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl <;> rfl
    obtain h|h|h := DNM4AAux.laminar fz hn hf chord compat (Finset.mem_insert_self ..)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) s t
    · exact Or.inl ⟨(boxes s t).1.mp h,(forward s t).1 h⟩
    · exact Or.inr (Or.inl ⟨(boxes s t).2.1.mp h,(back t s).1 h⟩)
    · exact Or.inr (Or.inr ⟨(boxes s t).2.2.mp h,(back t s).2 h.symm⟩)
  · intro tests
    have lam (s t : Bool) : far n G t ⊆ far n E s ∨ far n E s ⊆ far n G t ∨
        Disjoint (far n G t) (far n E s) := by
      rw [(boxes s t).1,(boxes s t).2.1,(boxes s t).2.2]
      rcases tests s t with h|h|h <;> tauto
    have pc := compatible_of_far_intervals hn hE hG lam
    have cp := compatible_of_far_intervals hn hG hE (fun t s => by
      rcases lam s t with h|h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h.symm))
    have comp : IsCompat n {E,G} := by
      intro a ha b hb off
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      · exact (off rfl).elim
      · exact (fz n hn E hE G hG ne).mpr pc
      · exact (fz n hn G hG E hE ne.symm).mpr cp
      · exact (off rfl).elim
    refine ⟨comp,?_,?_⟩
    · intro s t
      rw [(boxes s t).1,(boxes s t).2.2]
      rcases tests s t with ⟨h,l⟩|⟨h,l⟩|⟨h,l⟩
      · exact ⟨fun _ => l,fun k => False.elim (by omega)⟩
      · exact ⟨fun k => False.elim (unequal s t k h),fun k => False.elim (by omega)⟩
      · exact ⟨fun k => False.elim (by omega),fun _ => (disj_comm _ _).mp l⟩
    · intro t s
      rw [(boxes s t).2.1,disjoint_comm,(boxes s t).2.2]
      rcases tests s t with ⟨h,l⟩|⟨h,l⟩|⟨h,l⟩
      · exact ⟨fun k => False.elim (unequal s t h k),fun k => False.elim (by omega)⟩
      · exact ⟨fun _ => l,fun k => False.elim (by omega)⟩
      · exact ⟨fun k => False.elim (by omega),fun _ => l⟩

private theorem row_test {p e : List ℕ} (hp : ∀ x ∈ p, x%2=1)
    (he : ∀ x ∈ e, x%2=0 ∧ 0<x) (C : Fin (rk p [] e) → Prop)
    (P : Fin p.length → Prop) (Q : Fin e.length → ℤ → Prop)
    (left : ∀ k j, C (rowSlot p e (rowIndex p e (.inl k)) j) ↔ P k)
    (right : ∀ k j, C (rowSlot p e (rowIndex p e (.inr k)) j) ↔ Q k ((-1)^j.val)) :
    (∀ i, C i) ↔ (∀ k, P k) ∧ ∀ k, Q k 1 ∧ Q k (-1) := by
  constructor
  · intro h
    refine ⟨fun k => (left k ⟨0,row_positive hp he _⟩).mp (h _),fun k => ?_⟩
    have two : 2 ≤ (rowLens p [] e).get (rowIndex p e (.inr k)) := by
      rw [rowLen_right]; have := he _ (List.get_mem e k); omega
    exact ⟨by simpa only [pow_zero] using (right k ⟨0,by omega⟩).mp (h _),
      by simpa only [pow_one] using (right k ⟨1,by omega⟩).mp (h _)⟩
  · rintro ⟨h,l⟩ i
    obtain ⟨k,j,rfl⟩ := rowSlot_surj p e i
    obtain ⟨k,rfl⟩ := (rowIndex p e).surjective k
    cases k with
    | inl k => exact (left k j).mpr (h k)
    | inr k =>
      apply (right k j).mpr
      rcases neg_pow_sign j.val with g|g
      · rw [g]; exact (l k).1
      · rw [g]; exact (l k).2

private def itemAt (a : Option (Bool × Bool)) (s : ℤ) : ℤ :=
  (letter (a.map Prod.fst) + s * letter (a.map Prod.snd))/2

def separate {n : ℕ} (X Y : Vec n) : Prop := ∀ i, X i=0 ∨ Y i=0

private theorem item_stable_tests {p e : List ℕ} (hp : ∀ x ∈ p, x%2=1)
    (he : ∀ x ∈ e, x%2=0 ∧ 0<x) (A B I) :
    let X := labelVector p e 1 (rowLabel p e A B)
    let Y := itemVector p e (rowLabel p e (fun _ => none) I)
    (lsub Y X ↔ orientIn I B=true) ∧ (separate X Y ↔ avoids I B=true) := by
  let X := labelVector p e 1 (rowLabel p e A B)
  let Y := itemVector p e (rowLabel p e (fun _ => none) I)
  have test (R : ℤ → ℤ → Prop) (z : ∀ a, R a 0) :
      (∀ i, R (X i) (Y i)) ↔ ∀ k, R (letter (B k)) (itemAt (I k) 1) ∧
        R (letter (B k)) (itemAt (I k) (-1)) := by
    rw [row_test hp he _ (fun k => R (letter (A k)) 0)
      (fun k s => R (letter (B k)) (itemAt (I k) s))]
    · exact and_iff_right (fun _ => z _)
    · intro k j; simp [X,Y,itemVector,letter]
    · intro k j; simp [X,Y,itemVector,itemAt]
  have one : ∀ (a : Option (Bool × Bool)) (b : Option Bool),
      ((itemAt a 1≠0 → letter b=itemAt a 1) ∧ (itemAt a (-1)≠0 → letter b=itemAt a (-1))) ↔
        a=none ∨ b=a.map Prod.fst := by decide
  have two : ∀ (a : Option (Bool × Bool)) (b : Option Bool),
      ((letter b=0 ∨ itemAt a 1=0) ∧ (letter b=0 ∨ itemAt a (-1)=0)) ↔
        a=none ∨ b=none := by decide
  change (lsub Y X ↔ _) ∧ (separate X Y ↔ _)
  constructor
  · unfold lsub orientIn
    rw [decide_eq_true_eq,test (fun x y => y≠0 → x=y) (by simp)]
    exact forall_congr' fun k => one (I k) (B k)
  · unfold separate avoids
    rw [decide_eq_true_eq,test (fun x y => x=0 ∨ y=0) (by simp)]
    exact forall_congr' fun k => two (I k) (B k)

private theorem two_disj {n : ℕ} (X Y : Vec n)
    (sx : ∀ i, X i=0 ∨ X i=1 ∨ X i= -1) (sy : ∀ i, Y i=0 ∨ Y i=1 ∨ Y i= -1) :
    ldisj X Y ∧ ldisj X (-Y) ↔ separate X Y := by
  constructor
  · rintro ⟨a,b⟩ i
    have h := a i; have k := b i
    simp only [Pi.neg_apply] at k
    have := sx i; have := sy i
    omega
  · intro h
    constructor <;> intro i nz <;> have := h i <;> (try simp only [Pi.neg_apply]) <;> omega

private theorem centered_cap_test {n L M : ℕ} {a : ℤ} (ha : 0 < a)
    (hL : 2 ≤ L ∧ L < n) (hM : 2 ≤ M) (hb : a+2*M ≤ n)
    (X Y : Vec n) (sx : ∀ i, X i=0 ∨ X i=1 ∨ X i= -1) (sy : ∀ i, Y i=0 ∨ Y i=1 ∨ Y i= -1) :
    (arcTest (a+M) L M X Y ∧ arcTest (2*n-(a+M)) L M X (-Y)) ↔
      (L≤a ∧ separate X Y) ∨ (a+2*M≤L ∧ lsub Y X) := by
  rw [← two_disj X Y sx sy]
  have incompatible : ¬ (a+M+(L:ℤ) ≤ M) := by omega
  have farL : ¬ (2*(n:ℤ)-(a+M)+M ≤ L) := by omega
  have farM : ¬ (2*(n:ℤ)-(a+M)+L ≤ M) := by omega
  have farD : (L:ℤ)+M ≤ 2*n-(a+M) := by omega
  have inside : a+M+M ≤ L ↔ a+2*M ≤ L := by omega
  have outside : (L:ℤ)+M ≤ a+M ↔ L≤a := by omega
  simp only [arcTest,incompatible,farL,farM,farD,inside,outside,false_and,true_and,false_or]
  have nested (h : lsub Y X) : ldisj X (-Y) := (signed_nesting h).2.2.2.1
  tauto

private theorem vertex_face (bij : BIJ) (polys : POLYS) (fz : FZD) (td : TRANSDIM)
    {p e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x)
    (ha : p.length%2=1) (hn : 4 ≤ rk p [] e) {x} (hx : x ∈ qverts p [] e) :
    IsFace (rk p [] e) (modelAtom p e x).val := by
  have mem := modelAtom_mapsTo bij polys fz td hp he ha hn hx
  exact ((td bij polys _ hn .S _ (stdRep_even p e)).1 _).mp
    (Finset.mem_filter.mp (mem_atoms_iff.mp mem)).1

private theorem f_cap_edge (bij : BIJ) (polys : POLYS) (fz : FZD) (td : TRANSDIM)
    {p e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x)
    (ha : p.length%2=1) (hn : 4 ≤ rk p [] e) (A B al I)
    (hx : QVx.N (.F A B) ∈ qverts p [] e) (hy : QVx.C al I ∈ qverts p [] e) :
    IsFace (rk p [] e) ((modelAtom p e (.N (.F A B))).val ∪ (modelAtom p e (.C al I)).val) ↔
      qadj p [] e (.N (.F A B)) (.C al I) = true := by
  let n := rk p [] e
  let w := stdRep p [] e
  let L := levF p e A B
  let a := al.val
  let K := capU e I
  let M := K/2+1
  let E := PE.P (cutPos n L) L
  let G := PE.P (((a+3)/2)%n) M
  let G' := Ref n .S G
  let X := labelVector p e 1 (rowLabel p e A B)
  let Y := itemVector p e (rowLabel p e (fun _ => none) I)
  let Y' := spAct w Y
  have vf : (L%2=1 ∧ L≤n) ∧ 2≤L ∧ L+1≤n := by
    simpa [qverts,isQVx,isVx,qv,L,n,and_assoc] using hx
  have vc : (a%2=1 ∧ a≤n) ∧ ((a+K+2)%2=1 ∧ a+K+2≤n) ∧ a+4≤a+K+2 := by
    simpa [qverts,isQVx,qv,beta,a,K,n,and_assoc] using hy
  obtain ⟨hE,zE⟩ := cut_geometry hn vf.1.1 vf.2.1 vf.2.2
  obtain ⟨hG,zG,lG,rG⟩ := cap_geometry hn vc.1.1 vc.2.1.2 vc.2.2
  change midpoint n E=0 at zE
  change midpoint n G=(a:ℤ)+M at zG
  change 0 < (a:ℤ)+M at lG
  change (a:ℤ)+M<n at rG
  have nz : midpoint n G≠0 := by omega
  have zG' : midpoint n G'=2*n-((a:ℤ)+M) := by dsimp only [G']; rw [ref_midpoint hn,if_neg nz,zG]
  have ne : E≠G := fun eq => nz (eq ▸ zE)
  have ne' : E≠G' := by intro eq; have h := congrArg (midpoint n) eq; omega
  have hG' : PE.P (ppos G') M ∈ polyElems n := ((polys bij n hn).1 Fold.S G hG).1
  let x := (Theta n E,(2:ℤ) • X)
  let y := (Theta n G,(2:ℤ) • Y)
  let z := (Theta n G',(2:ℤ) • (-Y'))
  have scale : spAct w ((2:ℤ) • Y) = (2:ℤ) • Y' := by
    funext i; simp [Y',w,spAct,stdRep,Pi.smul_apply,smul_eq_mul]
  have reflect : gAct n .S w y = z := by
    change gAct n .S w (Theta n G,(2:ℤ) • Y) = _
    rw [act_root_label bij polys hn w hG,ref_sign hn,if_neg nz,scale,neg_one_smul]
    change (Theta n G', -((2:ℤ) • Y')) = (Theta n G', (2:ℤ) • (-Y'))
    rw [smul_neg]
  have sx : IsFace n {x} := vertex_face bij polys fz td hp he ha hn hx
  have syz := vertex_face bij polys fz td hp he ha hn hy
  change IsFace n {y,gAct n .S w y} at syz
  rw [reflect] at syz
  have sy := face_subset syz (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self y {z}))
  have sz := face_subset syz (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self z)))
  have hX (i) : X i=0 ∨ X i=1 ∨ X i= -1 := by
    obtain ⟨k,j,rfl⟩ := rowSlot_surj p e i
    simp only [X,labelVector_slot,one_pow,one_mul]
    cases h : rowLabel p e A B k with
    | none => decide
    | some b => cases b <;> decide
  have sh := (singleton_chord_iff bij hn hG rfl _).mp sy
  have hY (i) : Y i=0 ∨ Y i=1 ∨ Y i= -1 := by
    have v := sh.1 i
    change 2*Y i=0 ∨ 2*Y i=2 ∨ 2*Y i= -2 at v; omega
  have hY' (i) : Y' i=0 ∨ Y' i=1 ∨ Y' i= -1 := by
    simpa [Y',w,spAct,stdRep] using hY ((stdPerm p [] e).symm i)
  have Mval : a+2*M=beta e a I := by change a+2*(K/2+1)=a+K+2; omega
  have bound : (a:ℤ)+2*M≤n := by dsimp only [M]; omega
  have test := centered_cap_test (L := L) (M := M) (a := (a:ℤ)) (n := n) (by omega)
    ⟨vf.2.1,by omega⟩ (by dsimp only [M]; omega) bound X
  let condition (U : Vec n) := ((L:ℤ)≤a ∧ separate X U) ∨ ((a:ℤ)+2*M≤L ∧ lsub U X)
  have near : IsFace n {x,y} ↔ condition Y := by
    have t := chord_tests bij polys fz hn hE hG ne X Y sx sy
    change IsFace n {x,y} ↔ _ at t
    rw [show |midpoint n G-midpoint n E|=(a:ℤ)+M by rw [zE,zG,sub_zero,abs_of_pos lG]] at t
    exact t.trans (test Y hX hY)
  have farSide : IsFace n {x,z} ↔ condition Y' := by
    have t := chord_tests bij polys fz hn hE hG' ne' X (-Y') sx sz
    change IsFace n {x,z} ↔ arcTest |midpoint n G'-midpoint n E| L M X (-Y') ∧
      arcTest (2*n-|midpoint n G'-midpoint n E|) L M X (- -Y') at t
    rw [zE,zG',sub_zero,abs_of_nonneg (by omega),neg_neg,
      show 2*(n:ℤ)-(2*n-(a+M))=(a:ℤ)+M by ring] at t
    exact t.trans (and_comm.trans (test Y' hX hY'))
  have xact : spAct w X = X := by
    simpa only [one_smul] using labelVector_action (p := p) (e := e) (s := 1)
      (by decide) (rowLabel p e A B) (fun _ _ => Or.inl rfl)
  have shift : condition Y → condition Y' := by
    rintro (⟨le,sep⟩|⟨le,inc⟩)
    · refine Or.inl ⟨le,fun i => ?_⟩
      have eq := congrFun xact i
      have h := sep ((stdPerm p [] e).symm i)
      simp [w,spAct,stdRep] at eq
      change X i=0 ∨ spAct w Y i=0
      simpa [w,spAct,stdRep,eq] using h
    · exact Or.inr ⟨le,xact ▸ transport_lsub w inc⟩
  change IsFace n ({x} ∪ {y,gAct n .S w y}) ↔ _
  rw [reflect,two_faces_union bij polys fz hn sx syz]
  simp only [Finset.mem_singleton,forall_eq,Finset.mem_insert,forall_eq_or_imp,near,farSide,
    and_iff_left_of_imp shift]
  change (IsFace n {x,y} ∧ IsFace n {x,z}) ↔ _
  rw [near,farSide,and_iff_left_of_imp shift]
  have dict := item_stable_tests hp he A B I
  change condition Y ↔ qadj p [] e (.N (.F A B)) (.C al I) = true
  have st : lsub Y X ↔ orientIn I B=true := dict.1
  have av : separate X Y ↔ avoids I B=true := dict.2
  change _ ↔ ((decide (L≤a) && avoids I B) || (decide (beta e a I≤L) && orientIn I B))=true
  simp only [condition,st,av,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,← Mval]
  norm_cast

private theorem aligned_gap {n : ℕ} (hn : 4 ≤ n) (E G : PE) (s t : Bool) :
    let a := DNM4AAux.sideStart n E s
    let b := DNM4AAux.aligned n E G s t
    let d := |midpoint n G - midpoint n E|
    |(2*b+plen n G)-(2*a+plen n E)| = if s=t then d else 2*n-d := by
  have e := midpoint_bounds hn E
  have g := midpoint_bounds hn G
  dsimp only
  unfold DNM4AAux.aligned DNM4AAux.sideStart DNM4AAux.off DNM4AAux.offset DNM4AAux.center
  unfold midpoint at *
  cases s <;> cases t <;> (try split_ifs) <;> simp [abs_eq_max_neg] <;> omega

private theorem diameter_contains {n v c u L : ℕ} (hn : 4 ≤ n) (hg : PE.P u L ∈ polyElems n) (s : Bool) :
    let E := PE.D v c
    let G := PE.P u L
    let d := |midpoint n G-midpoint n E|
    far n G false ⊆ far n E s ↔ (if s then 2*n-d else d)+L ≤ n := by
  let E := PE.D v c
  let G := PE.P u L
  let a := DNM4AAux.sideStart n E s
  let b := DNM4AAux.aligned n E G s false
  have g := aligned_gap hn E G s false
  change |(2*b+L)-(2*a+n)| = _ at g
  have geo : far n G false ⊆ far n E s ↔ a≤b ∧ b+L≤a+n := by
    refine ⟨DNM4BAux.d_includes hn (DNM4AAux.short_of hg rfl) s false,?_⟩
    rintro ⟨lo,hi⟩
    have eq := DNM4AAux.far_align n G s false (DNM4AAux.center n E) (DNM4AAux.center n G)
    change far n G false = DNM4AAux.arc n b L at eq
    change far n G false ⊆ DNM4AAux.arc n a n
    rw [eq]
    intro j hj
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
    have := Finset.mem_range.mp hk
    exact DNM4AAux.mem_arc (by omega) (by omega)
  change far n G false ⊆ far n E s ↔ (if s then 2*(n:ℤ)-|midpoint n G-midpoint n E| else |midpoint n G-midpoint n E|)+L≤n
  rw [geo]
  cases s <;> simp only [if_false,if_true,Bool.false_eq_true,Bool.true_eq_false,if_false,if_true] at g ⊢ <;>
    simp only [abs_eq_max_neg] at g ⊢ <;> omega

private theorem diameter_compatible_of_gap (fz : FZD) {n v c u L : ℕ}
    (hn : 4 ≤ n) (he : PE.D v c ∈ polyElems n) (hg : PE.P u L ∈ polyElems n)
    (ok : let d := |midpoint n (.P u L) - midpoint n (.D v c)|
          d+L≤n ∨ 2*n-d+L≤n) : IsCompat n {.P u L,.D v c} := by
  let E := PE.D v c
  let G := PE.P u L
  have len := (DNM1Aux.p_mem.mp hg).2
  have no (x y : ℤ) (xe : x ≡ v [ZMOD (n:ℤ)]) (yg : y ≡ u [ZMOD (n:ℤ)]) :
      cross n (x,x+n) (y,y+L) = false ∧ cross n (y,y+L) (x,x+n) = false := by
    obtain ⟨s,sa⟩ := side_lift E xe
    obtain ⟨t,sb⟩ := side_lift G yg
    let a := DNM4AAux.sideStart n E s
    let b := DNM4AAux.aligned n E G s t
    have ha : x ≡ a [ZMOD 2*(n:ℤ)] := sa
    have hb : y ≡ b [ZMOD 2*(n:ℤ)] := sb.trans (aligned_mod n E G s t)
    rw [DNM4AAux.cross_congr (L := n) (M := L) ha hb,DNM4AAux.cross_congr (L := L) (M := n) hb ha]
    have place := DNM4AAux.placement hn E G s t
    change -(2*(n:ℤ)) ≤ (2*b+L)-(2*a+n) ∧ (2*b+L)-(2*a+n) ≤ 2*n at place
    have f := ordinary_cross hn (L := n) (M := L) ⟨by omega,le_rfl⟩ ⟨len.1,by omega⟩
      (by omega) a b place.1 place.2
    have g := ordinary_cross hn (L := L) (M := n) ⟨len.1,by omega⟩ ⟨by omega,le_rfl⟩
      (by omega) b a (by omega) (by omega)
    have gap := aligned_gap hn E G s t
    change |(2*b+L)-(2*a+n)| = if s=t then |midpoint n G-midpoint n E| else _ at gap
    change |midpoint n G-midpoint n E|+L≤n ∨ 2*n-|midpoint n G-midpoint n E|+L≤n at ok
    constructor
    · by_contra! yes
      have bad := f.mp (by simpa using yes)
      split_ifs at gap <;> simp only [abs_eq_max_neg] at gap ok <;> omega
    · by_contra! yes
      have bad := g.mp (by simpa using yes)
      split_ifs at gap <;> simp only [abs_eq_max_neg] at gap ok <;> omega
  have first := no v u (Int.ModEq.refl _) (Int.ModEq.refl _)
  have second := no v ((u:ℤ)+n) (Int.ModEq.refl _) (by simp [Int.ModEq])
  have cg : polyCompat n G E = true := by simp [G,E,polyCompat,chords,first.2,second.2]
  have gc : polyCompat n E G = true := by simp [G,E,polyCompat,chords,first.1,second.1]
  intro a ha b hb off
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact (off rfl).elim
  · exact (fz _ hn _ hg _ he off).mpr cg
  · exact (fz _ hn _ he _ hg off).mpr gc
  · exact (off rfl).elim

private theorem chord_diameter_test (bij : BIJ) (fz : FZD) {n v c u L : ℕ}
    (hn : 4 ≤ n) (he : PE.D v c ∈ polyElems n) (hg : PE.P u L ∈ polyElems n)
    (X Y : Vec n) (sx : IsFace n {(Theta n (.P u L),(2:ℤ) • X)})
    (sy : IsFace n {(Theta n (.D v c),Y)}) :
    let d := |midpoint n (.P u L)-midpoint n (.D v c)|
    IsFace n {(Theta n (.P u L),(2:ℤ) • X),(Theta n (.D v c),Y)} ↔
      (d+L≤n ∧ lsub X Y) ∨ (2*n-d+L≤n ∧ lsub X (-Y)) := by
  let E := PE.D v c
  let G := PE.P u L
  let d := |midpoint n G-midpoint n E|
  have sub (s : Bool) := diameter_contains (v := v) (c := c) hn hg s
  have rule (s : Bool) (comp : IsCompat n {G,E}) (inside : far n G false ⊆ far n E s) :
      IsFace n {(Theta n G,(2:ℤ) • X),(Theta n E,Y)} ↔ lsub X (if s then -Y else Y) := by
    rw [chord_diameter_face bij hn hg rfl he comp false s inside _ _ sx sy]
    cases s <;> simp only [chord_lab_pos,DNM4B.labD,one_mul,neg_one_mul,if_true,if_false,
      Bool.false_eq_true,lsub,Pi.neg_apply] <;> exact forall_congr' fun i => imp_congr_right fun _ => eq_comm
  constructor
  · intro face
    have comp := pair_compatibility bij hn hg he face
    have off : E≠G := by change PE.D v c ≠ PE.P u L; intro eq; cases eq
    have pc := (fz n hn E he G hg off).mp
      (comp E (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) G (Finset.mem_insert_self ..) off)
    obtain ⟨s,hs⟩ := DNM4BAux.chord_side hn hg pc false
    cases s with
    | false => exact Or.inl ⟨(sub false).mp hs,(rule false comp hs).mp face⟩
    | true => exact Or.inr ⟨(sub true).mp hs,(rule true comp hs).mp face⟩
  · rintro (⟨bound,inc⟩|⟨bound,inc⟩)
    · exact (rule false (diameter_compatible_of_gap fz hn he hg (Or.inl bound))
        ((sub false).mpr bound)).mpr inc
    · exact (rule true (diameter_compatible_of_gap fz hn he hg (Or.inr bound))
        ((sub true).mpr bound)).mpr inc

private theorem label_signed {p e : List ℕ} (A) (sign : ℤ) (hs : sign=1 ∨ sign= -1)
    (i : Fin (rk p [] e)) : labelVector p e sign A i=0 ∨ labelVector p e sign A i=1 ∨
      labelVector p e sign A i= -1 := by
  obtain ⟨k,j,rfl⟩ := rowSlot_surj p e i
  rw [labelVector_slot]
  have pow : sign^j.val=1 ∨ sign^j.val= -1 := by
    rcases hs with rfl|rfl
    · simp
    · exact neg_pow_sign _
  rcases pow with h|h <;> rw [h] <;> cases g : A k with
  | none => decide
  | some b => cases b <;> decide

private theorem cut_diameter_sides (bij : BIJ) (fz : FZD) {n v c u L t : ℕ}
    (hn : 4 ≤ n) (he : PE.D v c ∈ polyElems n) (hg : PE.P u L ∈ polyElems n)
    (bound : t≤n) (sg : Bool) (ed : midpoint n (.D v c) = if sg then (n:ℤ)+t else n-t)
    (eg : midpoint n (.P u L)=0)
    (X Y : Vec n) (sx : IsFace n {(Theta n (.P u L),(2:ℤ) • X)})
    (sy : IsFace n {(Theta n (.D v c),Y)}) :
    IsFace n {(Theta n (.P u L),(2:ℤ) • X),(Theta n (.D v c),Y)} ↔
      L≤t ∧ lsub X (if sg then -Y else Y) := by
  have rule := chord_diameter_test bij fz hn he hg X Y sx sy
  dsimp only at rule
  rw [rule,eg,ed,zero_sub,abs_neg]
  have l := (DNM1Aux.p_mem.mp hg).2.1
  cases sg
  · change ((|(n:ℤ)-t|+L≤n ∧ lsub X Y) ∨ (2*n-|(n:ℤ)-t|+L≤n ∧ lsub X (-Y))) ↔ L≤t ∧ lsub X Y
    have near : (n:ℤ)-t+L≤n ↔ L≤t := by omega
    have far : ¬ (2*(n:ℤ)-(n-t)+L≤n) := by omega
    rw [abs_of_nonneg (show 0≤(n:ℤ)-t by omega)]
    simp only [near,far,false_and,or_false]
  · change ((|(n:ℤ)+t|+L≤n ∧ lsub X Y) ∨ (2*n-|(n:ℤ)+t|+L≤n ∧ lsub X (-Y))) ↔ L≤t ∧ lsub X (-Y)
    have near : ¬ ((n:ℤ)+t+L≤n) := by omega
    have far : 2*(n:ℤ)-(n+t)+L≤n ↔ L≤t := by omega
    rw [abs_of_nonneg (show 0≤(n:ℤ)+t by omega)]
    simp only [near,far,false_and,false_or]

private theorem f_diameter_edge (bij : BIJ) (polys : POLYS) (fz : FZD) (td : TRANSDIM)
    {p e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x)
    (ha : p.length%2=1) (hn : 4 ≤ rk p [] e) (A B P R Q C)
    (hx : QVx.N (.F A B) ∈ qverts p [] e) (hy : QVx.N (.D P R Q C) ∈ qverts p [] e) :
    IsFace (rk p [] e) ((modelAtom p e (.N (.F A B))).val ∪ (modelAtom p e (.N (.D P R Q C))).val) ↔
      qadj p [] e (.N (.F A B)) (.N (.D P R Q C)) = true := by
  let n := rk p [] e
  let w := stdRep p [] e
  let L := levF p e A B
  let t := tau p e P R
  let F := PE.P (cutPos n L) L
  let X := labelVector p e 1 (rowLabel p e A B)
  let U := labelVector p e 1 (rowLabel p e P R)
  let V := labelVector p e (-1) (rowLabel p e (fun _ => none) C)
  let Y := U+V
  let v := cutPos n t
  let c := parityColor n v Y
  let D := PE.D v c
  let y := (Theta n D,Y)
  let x := (Theta n F,(2:ℤ) • X)
  have vf : (L%2=1 ∧ L≤n) ∧ 2≤L ∧ L+1≤n := by
    simpa [qverts,isQVx,isVx,qv,L,n,and_assoc] using hx
  have vd : (∀ k, (P k).isSome=true) ∧ (∀ k,(R k).isSome ≠ (C k).isSome) ∧ t%2=1 ∧ t ≤ n := by
    simpa [qverts,isQVx,isVx,qv,and_assoc,t,n] using hy
  obtain ⟨full,ac,_,_⟩ := diameter_labels p e hp he P R C vd.1 vd.2.1
  have pol (i) : polarized (U i) (V i) := by
    have h : (U+V) i=1 ∨ (U+V) i= -1 := full i
    have u : U i=0 ∨ U i=1 ∨ U i= -1 := label_signed _ 1 (Or.inl rfl) i
    have vv : V i=0 ∨ V i=1 ∨ V i= -1 := label_signed _ (-1) (Or.inr rfl) i
    unfold polarized; simp only [Pi.add_apply] at h; omega
  have fix : spAct w X = X := by
    simpa only [one_smul] using labelVector_action (p := p) (e := e) (s := 1)
      (by decide) (rowLabel p e A B) (fun _ _ => Or.inl rfl)
  have labs : lsub X Y ↔ incl A P=true ∧ incl B R=true :=
    (stable_sub_diameter w X U V fix ac pol).trans
      ((incl_vectors (row_positive hp he) 1 _ _).trans (incl_row A P B R))
  have gF := cut_geometry hn vf.1.1 vf.2.1 vf.2.2
  have gd := diam_geometry hn vd.2.2.1 vd.2.2.2 c
  have small : c<2 := by dsimp only [c,parityColor]; split_ifs <;> decide
  have hD : D ∈ polyElems n := DNM1Aux.d_mem.mpr ⟨gd.1,small⟩
  have mid : midpoint n D = (n:ℤ)-t := gd.2
  have sx : IsFace n {x} := vertex_face bij polys fz td hp he ha hn hx
  have both : IsFace n {y,gAct n .S w y} := vertex_face bij polys fz td hp he ha hn hy
  have sy := face_subset both (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..))
  have near : IsFace n {x,y} ↔ L≤t ∧ lsub X Y :=
    cut_diameter_sides bij fz hn hD gF.1 vd.2.2.2 false mid gF.2 X Y sx sy
  have second (h : IsFace n {x,y}) : IsFace n {x,gAct n .S w y} := by
    have tr := act_root_label bij polys hn w hD Y
    change gAct n .S w y = _ at tr
    rw [tr,ref_sign hn]
    by_cases z : midpoint n D=0
    · have ref := (ref_fixed_iff bij polys hn (odd_rank hp he ha) hD).mpr (Or.inl z)
      have eq := face_inj_fst bij hn both (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        (Finset.mem_insert_self ..) (show (gAct n .S w y).1=y.1 by rw [tr,ref])
      rw [tr,ref_sign hn,if_pos z] at eq
      rw [if_pos z,eq]; exact h
    · let v' := ppos (Ref n .S D)
      have ref : Ref n .S D = .D v' c := by
        simp [D,Ref,v',ppos,swapCol,show ¬n%2=0 by have := odd_rank hp he ha; dsimp only [n]; omega]
      have hD' : PE.D v' c ∈ polyElems n := ref ▸ ((polys bij n hn).1 .S D hD).1
      have mid' : midpoint n (.D v' c) = (n:ℤ)+t := by
        rw [← ref,ref_midpoint hn,if_neg z,mid]; ring
      have sz := face_subset both (Finset.singleton_subset_iff.mpr
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      rw [tr,ref_sign hn,if_neg z,neg_one_smul,ref] at sz
      rw [if_neg z,neg_one_smul,ref]
      apply (cut_diameter_sides bij fz hn hD' gF.1 vd.2.2.2 true mid' gF.2 X _ sx sz).mpr
      have inc := transport_lsub w (near.mp h).2
      rw [fix] at inc
      exact ⟨(near.mp h).1,by simpa only [if_true,neg_neg] using inc⟩
  change IsFace n ({x} ∪ {y,gAct n .S w y}) ↔ _
  rw [two_faces_union bij polys fz hn sx both]
  have pairs : (∀ a ∈ ({x} : Finset _), ∀ b ∈ ({y,gAct n .S w y} : Finset _), IsFace n {a,b}) ↔ IsFace n {x,y} := by
    simp only [Finset.mem_singleton,Finset.mem_insert,forall_eq,forall_eq_or_imp,and_iff_left_of_imp second]
  rw [pairs,near,labs]
  simp [qadj,adj,rule,L,t,and_assoc]

abbrev capVector (p e : List ℕ) (I : Fin e.length → Option (Bool × Bool)) :=
  itemVector p e (rowLabel p e (fun _ => none) I)

theorem cap_parts (p e : List ℕ) (I : Fin e.length → Option (Bool × Bool))
    (he : ∀ x ∈ e, x%2=0 ∧ 0<x) :
    let J := rowLabel p e (fun _ => none) I
    let U := labelVector p e 1 (fun k => (J k).map Prod.fst)
    let V := labelVector p e (-1) (fun k => (J k).map Prod.snd)
    ∀ i, spAct (stdRep p [] e) (capVector p e I) i = (U i - V i)/2 := by
  let J := rowLabel p e (fun _ => none) I
  let A := fun k => (J k).map Prod.fst
  let B := fun k => (J k).map Prod.snd
  have ha := labelVector_action (p := p) (e := e) (s := 1) (by decide) A (fun _ _ => Or.inl rfl)
  have hb := labelVector_action (p := p) (e := e) (s := -1) (by decide) B (fun k odd => by
    right
    obtain ⟨v,rfl⟩ := (rowIndex p e).surjective k
    cases v with
    | inl v => simp [B,J]
    | inr v => rw [rowLen_right,(he _ (List.get_mem ..)).1] at odd; contradiction)
  dsimp only
  intro i
  have a := congrFun ha i
  have b := congrFun hb i
  simp only [spAct,stdRep,stdSign_nil,Bool.false_eq_true,if_false,one_mul,one_smul,
    neg_one_smul,Pi.neg_apply] at a b
  change (if stdSign p [] e i then -1 else 1) *
    ((labelVector p e 1 A ((stdPerm p [] e).symm i) +
      labelVector p e (-1) B ((stdPerm p [] e).symm i))/2) = _
  rw [stdSign_nil]
  simp only [Bool.false_eq_true,if_false,one_mul,a,b,sub_eq_add_neg] <;> rfl

private theorem item_item_tests {p e : List ℕ} (hp : ∀ x ∈ p, x%2=1)
    (he : ∀ x ∈ e, x%2=0 ∧ 0<x) (I J : Fin e.length → Option (Bool × Bool)) :
    let X := capVector p e I
    let Y := capVector p e J
    (lsub X Y ↔ inclI I J=true) ∧
      ((separate X Y ∧ separate X (spAct (stdRep p [] e) Y)) ↔ disjI I J=true) := by
  let X := capVector p e I
  let Y := capVector p e J
  let W := spAct (stdRep p [] e) Y
  have test (R : ℤ → ℤ → ℤ → Prop) (z : R 0 0 0) :
      (∀ i, R (X i) (Y i) (W i)) ↔ ∀ k,
        R (itemAt (I k) 1) (itemAt (J k) 1) (itemAt (J k) (-1)) ∧
        R (itemAt (I k) (-1)) (itemAt (J k) (-1)) (itemAt (J k) 1) := by
    rw [row_test hp he _ (fun _ => True)
      (fun k s => R (itemAt (I k) s) (itemAt (J k) s) (itemAt (J k) (-s)))]
    · simp
    · intro k j
      simp [X,Y,W,capVector,cap_parts p e J he,itemVector,letter,z]
    · intro k j
      simp [X,Y,W,capVector,cap_parts p e J he,itemVector,itemAt,sub_eq_add_neg]
  have one : ∀ (a b : Option (Bool × Bool)),
      ((itemAt a 1≠0 → itemAt b 1=itemAt a 1) ∧ (itemAt a (-1)≠0 → itemAt b (-1)=itemAt a (-1))) ↔
        a=none ∨ a=b := by decide
  have two : ∀ (a b : Option (Bool × Bool)),
      (((itemAt a 1=0 ∨ itemAt b 1=0) ∧ (itemAt a 1=0 ∨ itemAt b (-1)=0)) ∧
        ((itemAt a (-1)=0 ∨ itemAt b (-1)=0) ∧ (itemAt a (-1)=0 ∨ itemAt b 1=0))) ↔
        a=none ∨ b=none := by decide
  change (lsub X Y ↔ _) ∧ ((separate X Y ∧ separate X W) ↔ _)
  constructor
  · unfold lsub inclI
    rw [decide_eq_true_eq,test (fun x y _ => x≠0 → y=x) (by simp)]
    exact forall_congr' fun k => one (I k) (J k)
  · unfold separate disjI
    rw [← forall_and,decide_eq_true_eq,test (fun x y w => (x=0 ∨ y=0) ∧ (x=0 ∨ w=0)) (by simp)]
    exact forall_congr' fun k => two (I k) (J k)

private theorem cap_cap_levels {n L M : ℕ} {a b : ℤ}
    (ha : 0<a) (hb : 0<b) (l : 2≤L) (m : 2≤M) (endA : a+2*L≤n) (endB : b+2*M≤n)
    (X Y : Vec n) (sx : ∀ i, X i=0 ∨ X i=1 ∨ X i= -1) (sy : ∀ i, Y i=0 ∨ Y i=1 ∨ Y i= -1) :
    let d := |(b+M)-(a+L)|
    (arcTest d L M X Y ∧ arcTest (2*n-d) L M X (-Y)) ↔
      (a≤b ∧ b+2*M≤a+2*L ∧ lsub Y X) ∨ (b≤a ∧ a+2*L≤b+2*M ∧ lsub X Y) ∨
        ((a+2*L≤b ∨ b+2*M≤a) ∧ separate X Y) := by
  let d := |(b+M)-(a+L)|
  have less : d+M≤L ↔ a≤b ∧ b+2*M≤a+2*L := by dsimp [d,abs_eq_max_neg]; omega
  have more : d+L≤M ↔ b≤a ∧ a+2*L≤b+2*M := by dsimp [d,abs_eq_max_neg]; omega
  have sep : (L:ℤ)+M≤d ↔ a+2*L≤b ∨ b+2*M≤a := by dsimp [d,abs_eq_max_neg]; omega
  have far : (L:ℤ)+M≤2*n-d := by dsimp [d,abs_eq_max_neg]; omega
  have h₁ : ¬ (2*n-d+M≤L) := by omega
  have h₂ : ¬ (2*n-d+L≤M) := by omega
  change (arcTest d L M X Y ∧ arcTest (2*n-d) L M X (-Y)) ↔ _
  simp only [arcTest,less,more,sep,h₁,h₂,far,false_and,true_and,false_or,← two_disj X Y sx sy]
  have n₁ (h : lsub Y X) : ldisj X (-Y) := (signed_nesting h).2.2.2.1
  have n₂ (h : lsub X Y) : ldisj X (-Y) := (signed_nesting h).2.2.1
  constructor
  · rintro ⟨(⟨⟨c,f⟩,s⟩|⟨⟨c,f⟩,s⟩|⟨c,s⟩),k⟩
    · exact Or.inl ⟨c,f,s⟩
    · exact Or.inr (Or.inl ⟨c,f,s⟩)
    · exact Or.inr (Or.inr ⟨c,s,k⟩)
  · rintro (⟨c,f,s⟩|⟨c,f,s⟩|⟨c,s,k⟩)
    · exact ⟨Or.inl ⟨⟨c,f⟩,s⟩,n₁ s⟩
    · exact ⟨Or.inr (Or.inl ⟨⟨c,f⟩,s⟩),n₂ s⟩
    · exact ⟨Or.inr (Or.inr ⟨c,s⟩),k⟩

private theorem opposite_cap_levels {n L M : ℕ} {a b : ℤ}
    (ha : 0<a) (hb : 0<b) (l : 2≤L) (m : 2≤M) (endA : a+2*L≤n) (endB : b+2*M≤n)
    (X Y : Vec n) (sx : ∀ i, X i=0 ∨ X i=1 ∨ X i= -1) (sy : ∀ i, Y i=0 ∨ Y i=1 ∨ Y i= -1) :
    let d := 2*n-(a+L)-(b+M)
    (arcTest d L M X (-Y) ∧ arcTest (2*n-d) L M X Y) ↔ separate X Y := by
  let d := 2*(n:ℤ)-(a+L)-(b+M)
  have far : (L:ℤ)+M≤d := by dsimp [d]; omega
  have near : (L:ℤ)+M≤2*n-d := by dsimp [d]; omega
  have h₁ : ¬ (d+M≤L) := by omega
  have h₂ : ¬ (d+L≤M) := by omega
  have h₃ : ¬ (2*n-d+M≤L) := by omega
  have h₄ : ¬ (2*n-d+L≤M) := by omega
  change (arcTest d L M X (-Y) ∧ arcTest (2*n-d) L M X Y) ↔ _
  simp only [arcTest,h₁,h₂,h₃,h₄,far,near,false_and,true_and,false_or,← two_disj X Y sx sy]
  exact and_comm

def cp {n : ℕ} (v L : ℕ) (X : Vec n) := (Theta n (.P v L),(2:ℤ) • X)

private structure CapInfo (n : ℕ) (w : SPerm n) (a b : ℕ) (X : Vec n)
    (points : Finset (Vec n × Vec n)) where
  v : ℕ
  r : ℕ
  L : ℕ
  start : v=((a+3)/2)%n
  width : a+2*L=b
  positive : 0<a
  bound : b≤n
  long : 2≤L
  mem : PE.P v L ∈ polyElems n
  reflected_mem : PE.P r L ∈ polyElems n
  center : midpoint n (.P v L)=(a:ℤ)+L
  reflected_center : midpoint n (.P r L)=2*n-((a:ℤ)+L)
  entries : points = {cp v L X,cp r L (-(spAct w X))}
  signed : ∀ i, X i=0 ∨ X i=1 ∨ X i= -1
  reflects_twice : spAct w (spAct w X)=X
  apart : separate X (spAct w X)
  face : IsFace n points

private noncomputable def capInfo (bij : BIJ) (polys : POLYS) (fz : FZD) (td : TRANSDIM)
    {p e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x)
    (ha : p.length%2=1) (hn : 4≤rk p [] e) (al I) (hx : QVx.C al I ∈ qverts p [] e) :
    CapInfo (rk p [] e) (stdRep p [] e) al.val (beta e al.val I) (capVector p e I)
      (modelAtom p e (.C al I)).val := by
  let n := rk p [] e
  let a := al.val
  let K := capU e I
  let L := K/2+1
  let v := ((a+3)/2)%n
  let E := PE.P v L
  let w := stdRep p [] e
  let X := capVector p e I
  let r := ppos (Ref n .S E)
  have val : (a%2=1 ∧ a≤n) ∧ ((a+K+2)%2=1 ∧ a+K+2≤n) ∧ a+4≤a+K+2 := by
    simpa [qverts,isQVx,qv,beta,a,K,n,and_assoc] using hx
  have geo := cap_geometry hn val.1.1 val.2.1.2 val.2.2
  have hc : midpoint n E=(a:ℤ)+L := geo.2.1
  have nz : midpoint n E≠0 := by have h : 0<(a:ℤ)+L := geo.2.2.1; omega
  have ref : Ref n .S E=.P r L := rfl
  have odd (k) (hk : (rowLens p [] e).get k%2=1) : rowLabel p e (fun _ => none) I k=none := by
    obtain ⟨k,rfl⟩ := (rowIndex p e).surjective k
    cases k with
    | inl j => simp
    | inr j => rw [rowLen_right,(he _ (List.get_mem ..)).1] at hk; contradiction
  obtain ⟨signed,sq,sep,_⟩ := itemVector_data p e _ odd
  refine ⟨v,r,L,rfl,?_,by omega,val.2.1.2,?_,geo.1,?_,hc,?_,?_,signed,sq,sep,
    vertex_face bij polys fz td hp he ha hn hx⟩
  · change a+2*(K/2+1)=a+K+2; omega
  · dsimp only [L]; omega
  · exact ref ▸ ((polys bij n hn).1 .S E geo.1).1
  · rw [← ref,ref_midpoint hn,if_neg nz,hc]
  · change {cp v L X,gAct n .S w (Theta n E,(2:ℤ) • X)} = _
    have scale : spAct w ((2:ℤ) • X)=(2:ℤ) • spAct w X := by
      funext i; simp [spAct,w,stdRep,Pi.smul_apply,smul_eq_mul]
    rw [act_root_label bij polys hn w geo.1,ref_sign hn,if_neg nz,neg_one_smul,scale,ref]
    simp only [cp,smul_neg] <;> rfl

private theorem pair_unions {n : ℕ} (bij : BIJ) (polys : POLYS) (fz : FZD) (hn : 4≤n)
    (a b c d : Vec n × Vec n) (h : IsFace n {a,b}) (k : IsFace n {c,d}) :
    IsFace n ({a,b} ∪ {c,d}) ↔ IsFace n {a,c} ∧ IsFace n {a,d} ∧ IsFace n {b,c} ∧ IsFace n {b,d} := by
  rw [two_faces_union bij polys fz hn h k]
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq,and_assoc]

private theorem two_singles {n : ℕ} {p q : Vec n × Vec n} (h : IsFace n {p,q}) :
    IsFace n {p} ∧ IsFace n {q} :=
  ⟨face_subset h (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..)),
   face_subset h (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩

private theorem std_rel {p e : List ℕ} (X Y : Vec (rk p [] e)) (R : ℤ → ℤ → Prop) :
    (∀ i, R (spAct (stdRep p [] e) X i) (spAct (stdRep p [] e) Y i)) ↔ ∀ i, R (X i) (Y i) := by
  simp only [spAct,stdRep,stdSign_nil,Bool.false_eq_true,if_false,one_mul]
  constructor
  · intro h i; obtain ⟨j,rfl⟩ := (stdPerm p [] e).symm.surjective i; exact h j
  · exact fun h i => h _

theorem cap_cap_edge (bij : BIJ) (polys : POLYS) (fz : FZD) (td : TRANSDIM)
    {p e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x)
    (ha : p.length%2=1) (hn : 4≤rk p [] e) (al I al' J)
    (hx : QVx.C al I ∈ qverts p [] e) (hy : QVx.C al' J ∈ qverts p [] e)
    (off : QVx.C (a := p.length) (b := 0) al I ≠ .C al' J) :
    IsFace (rk p [] e) ((modelAtom p e (.C al I)).val ∪ (modelAtom p e (.C al' J)).val) ↔
      qadj p [] e (.C al I) (.C al' J)=true := by
  let n := rk p [] e
  let w := stdRep p [] e
  let a := al.val
  let b := al'.val
  let A := beta e a I
  let B := beta e b J
  let X := capVector p e I
  let Y := capVector p e J
  let f := capInfo bij polys fz td hp he ha hn al I hx
  let g := capInfo bij polys fz td hp he ha hn al' J hy
  have wa : a+2*f.L=A := f.width
  have wb : b+2*g.L=B := g.width
  have bounds : 0<a ∧ 0<b ∧ A≤n ∧ B≤n ∧ 2≤f.L ∧ 2≤g.L :=
    ⟨f.positive,g.positive,f.bound,g.bound,f.long,g.long⟩
  let pred (U V : Vec n) := (a≤b ∧ B≤A ∧ lsub V U) ∨ (b≤a ∧ A≤B ∧ lsub U V) ∨
      ((A≤b ∨ B≤a) ∧ separate U V)
  have dict := item_item_tests hp he I J
  have oppdict := item_item_tests hp he J I
  have nodup : ¬ (a=b ∧ A=B) → PE.P f.v f.L≠PE.P g.v g.L ∧ PE.P f.r f.L≠PE.P g.r g.L := by
    intro h
    constructor <;> intro eq
    · obtain ⟨_,hh⟩ := PE.P.inj eq
      have μ := congrArg (midpoint n) eq
      rw [f.center,g.center] at μ; apply h; constructor <;> omega
    · obtain ⟨_,hh⟩ := PE.P.inj eq
      have μ := congrArg (midpoint n) eq
      rw [f.reflected_center,g.reflected_center] at μ; apply h; constructor <;> omega
  have fy := f.face
  have gy := g.face
  rw [f.entries] at fy ⊢
  rw [g.entries] at gy ⊢
  rw [pair_unions bij polys fz hn _ _ _ _ fy gy]
  obtain ⟨f₀,f₁⟩ := two_singles fy
  obtain ⟨g₀,g₁⟩ := two_singles gy
  change _ ↔ capcap e a I b J=true
  by_cases eq : a=b ∧ A=B
  · have len : f.L=g.L := by omega
    have v : f.v=g.v := by rw [f.start,g.start]; change ((a+3)/2)%n=((b+3)/2)%n; rw [eq.1]
    have roots : PE.P f.v f.L=.P g.v g.L := by rw [v,len]
    have no : ¬ IsFace n {cp f.v f.L X,cp g.v g.L Y} := by
      intro face
      have z := face_inj_fst bij hn face (Finset.mem_insert_self ..)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (congrArg (Theta n) roots)
      have same : X=Y := by
        funext i; have val := congrFun (congrArg Prod.snd z) i
        change 2*X i=2*Y i at val; omega
      exact off (congrArg₂ (fun α K => QVx.C α K) (Fin.ext eq.1) (cap_labels_injective p e he same))
    have bad : capcap e a I b J=false := by
      unfold capcap
      rw [decide_eq_true eq.1,decide_eq_true (show beta e a I = beta e b J from eq.2)] <;> rfl
    rw [bad]
    exact iff_of_false (fun h => no h.1) (by decide)
  · have nd := nodup eq
    have d₀ : 0 < (a:ℤ)+f.L ∧ (a:ℤ)+f.L<n ∧ 0<(b:ℤ)+g.L ∧ (b:ℤ)+g.L<n := by omega
    have cross₁ : PE.P f.v f.L ≠ PE.P g.r g.L := by
      intro h; have z := congrArg (midpoint n) h; rw [f.center,g.reflected_center] at z; omega
    have cross₂ : PE.P f.r f.L ≠ PE.P g.v g.L := by
      intro h; have z := congrArg (midpoint n) h; rw [f.reflected_center,g.center] at z; omega
    have signs (U : Vec n) (h : ∀ i, U i=0 ∨ U i=1 ∨ U i= -1) (i) :
        spAct w U i=0 ∨ spAct w U i=1 ∨ spAct w U i= -1 := by
      simpa [spAct,w,stdRep] using h ((stdPerm p [] e).symm i)
    have level (U V : Vec n) (sU : ∀ i,U i=0 ∨ U i=1 ∨ U i= -1)
        (sV : ∀ i,V i=0 ∨ V i=1 ∨ V i= -1) :
        let d := |((b:ℤ)+g.L)-(a+f.L)|
        (arcTest d f.L g.L U V ∧ arcTest (2*n-d) f.L g.L U (-V)) ↔ pred U V := by
      have h := cap_cap_levels (n := n) (a := (a:ℤ)) (b := (b:ℤ)) (by omega) (by omega)
        f.long g.long (by omega) (by omega) U V sU sV
      refine h.trans ?_
      have ar : (a:ℤ)+2*f.L=(A:ℤ) := by exact_mod_cast wa
      have br : (b:ℤ)+2*g.L=(B:ℤ) := by exact_mod_cast wb
      rw [ar,br]
      simp only [pred,Nat.cast_le]
    have crossLevel := opposite_cap_levels (n := n) (a := (a:ℤ)) (b := (b:ℤ)) (by omega) (by omega)
      f.long g.long (by omega) (by omega)
    have main := chord_tests bij polys fz hn f.mem g.mem nd.1 X Y f₀ g₀
    dsimp only at main
    rw [f.center,g.center] at main
    have h₀ := main.trans (level X Y f.signed g.signed)
    have crossA := chord_tests bij polys fz hn f.mem g.reflected_mem cross₁ X (-(spAct w Y)) f₀ g₁
    dsimp only at crossA
    rw [f.center,g.reflected_center,abs_of_nonneg (by omega),neg_neg] at crossA
    have shift₁ : (2*(n:ℤ)-(b+g.L))-(a+f.L)=2*n-(a+f.L)-(b+g.L) := by ring
    rw [shift₁] at crossA
    have h₁ := crossA.trans (crossLevel X (spAct w Y) f.signed (signs Y g.signed))
    have crossB := chord_tests bij polys fz hn f.reflected_mem g.mem cross₂ (-(spAct w X)) Y f₁ g₀
    dsimp only at crossB
    rw [f.reflected_center,g.center,abs_of_nonpos (by omega)] at crossB
    have shift₂ : -(((b:ℤ)+g.L)-(2*n-(a+f.L)))=2*n-(a+f.L)-(b+g.L) := by ring
    rw [shift₂] at crossB
    have swap (d : ℤ) (U V : Vec n) : arcTest d f.L g.L (-U) V ↔ arcTest d f.L g.L U (-V) := by
      simpa only [neg_neg] using arcTest_neg (L := f.L) (M := g.L) d U (-V)
    have h₂ := crossB.trans ((and_congr (swap _ (spAct w X) Y)
      (arcTest_neg _ (spAct w X) Y)).trans (crossLevel (spAct w X) Y (signs X f.signed) g.signed))
    have other := chord_tests bij polys fz hn f.reflected_mem g.reflected_mem nd.2 (-(spAct w X)) (-(spAct w Y)) f₁ g₁
    dsimp only at other
    rw [f.reflected_center,g.reflected_center] at other
    have rev : |(2*(n:ℤ)-(b+g.L))-(2*n-(a+f.L))| = |((b:ℤ)+g.L)-(a+f.L)| := by
      rw [show (2*(n:ℤ)-(b+g.L))-(2*n-(a+f.L)) = -(((b:ℤ)+g.L)-(a+f.L)) by ring,abs_neg]
    rw [rev] at other
    have h₃ := other.trans ((and_congr (arcTest_neg _ (spAct w X) (spAct w Y))
      (arcTest_neg _ (spAct w X) (-(spAct w Y)))).trans (level _ _ (signs X f.signed) (signs Y g.signed)))
    refine (and_congr h₀ (and_congr h₁ (and_congr h₂ h₃))).trans ?_
    have inc (U V : Vec n) : lsub (spAct w U) (spAct w V) ↔ lsub U V := std_rel U V (fun a b => a≠0 → b=a)
    have sep (U V : Vec n) : separate (spAct w U) (spAct w V) ↔ separate U V := std_rel U V (fun a b => a=0 ∨ b=0)
    have shifted : separate (spAct w X) Y ↔ separate X (spAct w Y) := by
      have z := sep X (spAct w Y); rwa [g.reflects_twice] at z
    have protect (h : lsub X Y) : separate X (spAct w Y) := by
      intro i
      rcases g.apart i with hz|hz
      · by_cases z : X i=0
        · exact Or.inl z
        · exact (z ((h i z).symm.trans hz)).elim
      · exact Or.inr hz
    have protect' (h : lsub Y X) : separate X (spAct w Y) := by
      apply shifted.mp
      intro i
      rcases f.apart i with hz|hz
      · by_cases z : Y i=0
        · exact Or.inr z
        · exact (z ((h i z).symm.trans hz)).elim
      · exact Or.inl hz
    simp only [pred,inc,sep,shifted,capcap,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
      Bool.and_eq_false_iff,decide_eq_true_eq,decide_eq_false_iff_not]
    change _ ↔ (¬a=b ∨ ¬A=B) ∧ _
    have di : lsub X Y ↔ inclI I J=true := dict.1
    have dj : lsub Y X ↔ inclI J I=true := oppdict.1
    have ds : separate X Y ∧ separate X (spAct w Y) ↔ disjI I J=true := dict.2
    have off' : (¬a=b) ∨ (¬A=B) := by
      by_cases h : a=b
      · exact Or.inr (fun k => eq ⟨h,k⟩)
      · exact Or.inl h
    constructor
    · rintro ⟨main,paired,_,_⟩
      refine ⟨off',?_⟩
      rcases main with ⟨l,r,s⟩|⟨l,r,s⟩|⟨g,h⟩
      · exact Or.inl (Or.inr ⟨⟨l,r⟩,dj.mp s⟩)
      · exact Or.inl (Or.inl ⟨⟨l,r⟩,di.mp s⟩)
      · exact Or.inr ⟨g,ds.mp ⟨h,paired⟩⟩
    · rintro ⟨_,(h|h)|h⟩
      · have inc := di.mpr h.2
        have main : pred X Y := Or.inr (Or.inl ⟨h.1.1,h.1.2,inc⟩)
        exact ⟨main,protect inc,protect inc,main⟩
      · have inc := dj.mpr h.2
        have main : pred X Y := Or.inl ⟨h.1.1,h.1.2,inc⟩
        exact ⟨main,protect' inc,protect' inc,main⟩
      · have both := ds.mpr h.2
        have main : pred X Y := Or.inr (Or.inr ⟨h.1,both.1⟩)
        exact ⟨main,both.2,both.2,main⟩

private theorem diameter_gap {n v u c : ℕ} (hn : 4≤n) :
    2*(hamming (xtwo n (.D v c)) (xtwo n (.D u c)) : ℤ) =
      |midpoint n (.D u c) - midpoint n (.D v c)| := by
  have form (k) : midpoint n (.D k c)=2*(DNM4BAux.start n + DNM4BAux.delta n k)+(n:ℤ)-3 := by
    rw [midpoint,DNM4BAux.drep hn]; rfl
  rw [form,form]
  rcases le_total (DNM4BAux.delta n v) (DNM4BAux.delta n u) with h|h
  · rw [diameter_frame_distance hn _ _ _ h,Nat.cast_sub h,abs_of_nonneg (by omega)]; ring
  · rw [hamming_comm,diameter_frame_distance hn _ _ _ h,Nat.cast_sub h,abs_of_nonpos (by omega)]; ring

private theorem distinct_diameter_test (bij : BIJ) (fz : FZD) {n u v c d : ℕ}
    (hn : 4≤n) (e : PE.D u c ∈ polyElems n) (g : PE.D v d ∈ polyElems n) (ne : u≠v)
    (X Y : Vec n) (sx : IsFace n {(Theta n (.D u c),X)}) (sy : IsFace n {(Theta n (.D v d),Y)}) :
    IsFace n {(Theta n (.D u c),X),(Theta n (.D v d),Y)} ↔
      2*(hamming X Y : ℤ) = |midpoint n (.D v d)-midpoint n (.D u c)| := by
  have diff : PE.D u c ≠ PE.D v d := fun h => ne (PE.D.inj h).1
  obtain ⟨fx,px⟩ := (singleton_diameter_iff bij hn e X).mp sx
  obtain ⟨fy,py⟩ := (singleton_diameter_iff bij hn g Y).mp sy
  have h := diameter_gap (v := u) (u := v) (c := c) hn
  change 2*(hamming (xtwo n (.D u c)) (xtwo n (.D v c)) : ℤ) = |midpoint n (.D v d)-midpoint n (.D u c)| at h
  constructor
  · intro pair
    have comp := pair_compatibility bij hn e g pair
    have pc := (fz _ hn _ e _ g diff).mp (comp _ (Finset.mem_insert_self ..) _
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) diff)
    obtain rfl : c=d := by simpa [polyCompat,ne] using pc
    have dist := (two_diameter_face bij hn e g diff comp X Y fx fy px).mp pair
    rw [dist]; exact h
  · intro dist
    have eq : hamming X Y=hamming (xtwo n (.D u c)) (xtwo n (.D v c)) := by omega
    have p₁ := hamming_parity X Y fx fy
    have p₂ := hamming_parity _ _ (DNM4BAux.diameter_full hn u c) (DNM4BAux.diameter_full hn v c)
    rw [eq,px] at p₁
    have parity : DNM4B.nneg Y%2=DNM4B.nneg (xtwo n (.D v c))%2 := by
      have same := p₁.trans p₂.symm
      have := Nat.mod_two_eq_zero_or_one (DNM4B.nneg Y)
      have := Nat.mod_two_eq_zero_or_one (DNM4B.nneg (xtwo n (.D v c)))
      have := Nat.mod_two_eq_zero_or_one (DNM4B.nneg (xtwo n (.D u c)))
      omega
    have gu := DNM1Aux.d_mem.mp g
    have ec := DNM1Aux.d_mem.mp e
    obtain rfl : c=d := ((parityColor_unique hn gu.1 Y c ec.2).mp parity).trans
      ((parityColor_unique hn gu.1 Y d gu.2).mp py).symm
    have comp : IsCompat n {.D u c,.D v c} := by
      intro a ha b hb off
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      · exact (off rfl).elim
      · exact (fz _ hn _ e _ g off).mpr (by simp [polyCompat,ne])
      · exact (fz _ hn _ g _ e off).mpr (by simp [polyCompat,Ne.symm ne])
      · exact (off rfl).elim
    exact (two_diameter_face bij hn e g diff comp X Y fx fy px).mpr eq

private def dpos (n t : ℕ) (flip : Bool) (c : ℕ) : ℕ :=
  let v := cutPos n t
  if flip then ppos (Ref n .S (.D v c)) else v

private def dlabel {n : ℕ} (w : SPerm n) (flip : Bool) (Y : Vec n) :=
  if flip then -(spAct w Y) else Y

def dp {n : ℕ} (t c : ℕ) (w : SPerm n) (flip : Bool) (Y : Vec n) :=
  (Theta n (.D (dpos n t flip c) c),dlabel w flip Y)

private structure DiamInfo (n : ℕ) (w : SPerm n) (t : ℕ) (U V : Vec n)
    (points : Finset (Vec n × Vec n)) where
  c : ℕ
  positive : 0<t
  bound : t≤n
  pol : ∀ i, polarized (U i) (V i)
  action : spAct w (U+V)=U-V
  square : spAct w (U-V)=U+V
  weight : (Finset.univ.filter fun i => U i ≠ 0).card=t
  mem : ∀ f, PE.D (dpos n t f c) c ∈ polyElems n
  center : ∀ f, (f=true → t<n) → midpoint n (.D (dpos n t f c) c) =
    if f then (n:ℤ)+t else (n:ℤ)-t
  entries : ∀ z, z∈points ↔ ∃ f : Bool, (f=true → t<n) ∧ z=dp t c w f (U+V)
  face : IsFace n points

private noncomputable def diamInfo (bij : BIJ) (polys : POLYS) (fz : FZD) (td : TRANSDIM)
    {p e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x)
    (ha : p.length%2=1) (hn : 4≤rk p [] e) (A B Q C)
    (hx : QVx.N (.D A B Q C) ∈ qverts p [] e) :
    DiamInfo (rk p [] e) (stdRep p [] e) (tau p e A B)
      (labelVector p e 1 (rowLabel p e A B)) (labelVector p e (-1) (rowLabel p e (fun _ => none) C))
      (modelAtom p e (.N (.D A B Q C))).val := by
  let n := rk p [] e
  let w := stdRep p [] e
  let t := tau p e A B
  let U := labelVector p e 1 (rowLabel p e A B)
  let V := labelVector p e (-1) (rowLabel p e (fun _ => none) C)
  let Y := U+V
  let c := parityColor n (cutPos n t) Y
  let E := PE.D (cutPos n t) c
  let z := (Theta n E,Y)
  have vd : (∀ k,(A k).isSome=true) ∧ (∀ k,(B k).isSome≠(C k).isSome) ∧ t%2=1 ∧ t≤n := by
    simpa [qverts,isQVx,isVx,qv,t,n,and_assoc] using hx
  obtain ⟨full,ac,sq,_⟩ := diameter_labels p e hp he A B C vd.1 vd.2.1
  have geo := diam_geometry hn vd.2.2.1 vd.2.2.2 c
  have hE : E ∈ polyElems n := DNM1Aux.d_mem.mpr ⟨geo.1,by dsimp only [c,parityColor]; split_ifs <;> decide⟩
  have mid : midpoint n E=(n:ℤ)-t := geo.2
  have odd := odd_rank hp he ha
  have ref : Ref n .S E=.D (dpos n t true c) c := by
    simp [E,dpos,Ref,ppos,swapCol,show ¬n%2=0 by dsimp only [n]; omega]
  have trans := act_root_label bij polys hn w hE Y
  change gAct n .S w z = _ at trans
  have face : IsFace n {z,gAct n .S w z} := vertex_face bij polys fz td hp he ha hn hx
  refine ⟨c,by omega,vd.2.2.2,?_,ac,sq,?_,?_,?_,?_,face⟩
  · intro i
    have f : (U+V) i=1 ∨ (U+V) i= -1 := full i
    have u : U i=0 ∨ U i=1 ∨ U i= -1 := label_signed _ 1 (Or.inl rfl) i
    have v : V i=0 ∨ V i=1 ∨ V i= -1 := label_signed _ (-1) (Or.inr rfl) i
    have aux (u v : ℤ) (a : u+v=1 ∨ u+v= -1) (b : u=0 ∨ u=1 ∨ u= -1) (c : v=0 ∨ v=1 ∨ v= -1) :
        polarized u v := by unfold polarized; omega
    exact aux _ _ f u v
  · exact (labelVector_support (p := p) (e := e) (s := 1) (by decide) _).trans (lsize_row p e A B)
  · intro f; cases f
    · exact hE
    · exact ref ▸ ((polys bij n hn).1 .S E hE).1
  · intro f ok
    cases f with
    | false => exact mid
    | true =>
      have := ok rfl
      rw [← ref,ref_midpoint hn,if_neg (show midpoint n E≠0 by omega),mid]; simp; ring
  · intro a
    change a∈({z,gAct n .S w z} : Finset _) ↔ _
    by_cases top : t=n
    · have zero : midpoint n E=0 := by omega
      have eq := (ref_fixed_iff bij polys hn odd hE).mpr (Or.inl zero)
      have point := face_inj_fst bij hn face (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        (Finset.mem_insert_self ..) (show (gAct n .S w z).1=z.1 by rw [trans,eq])
      rw [point]
      simp only [Bool.exists_bool,Finset.mem_insert,Finset.mem_singleton,or_self]
      change a=z ↔ ((false=true → t<n) ∧ a=z) ∨ ((True → t<n) ∧ _)
      simp [top]
    · have lt : t<n := by omega
      have point : gAct n .S w z=dp t c w true Y := by
        rw [trans,ref_sign hn,if_neg (show midpoint n E≠0 by omega),neg_one_smul,ref]; rfl
      rw [point]
      simp only [Finset.mem_insert,Finset.mem_singleton,Bool.exists_bool]
      change a=z ∨ _ ↔ ((false=true → t<n) ∧ a=z) ∨ ((True → t<n) ∧ _)
      simp [lt] <;> rfl

private theorem item_half_test {p e : List ℕ} (hp : ∀ x ∈ p, x%2=1)
    (he : ∀ x ∈ e, x%2=0 ∧ 0<x) (I C) :
    lsub (capVector p e I) (labelVector p e (-1) (rowLabel p e (fun _ => none) C)) ↔ halfIn I C=true := by
  let X := capVector p e I
  let V := labelVector p e (-1) (rowLabel p e (fun _ => none) C)
  let test := fun k s => itemAt (I k) s ≠ 0 → s*letter (C k)=itemAt (I k) s
  have row : (∀ i, X i≠0 → V i=X i) ↔ (∀ k : Fin p.length, True) ∧
      ∀ k, test k 1 ∧ test k (-1) := by
    apply row_test hp he
    · intro k j; simp [X,capVector,V,itemVector,letter]
    · intro k j; simp [X,capVector,V,itemVector,itemAt,test]
  have one : ∀ (a : Option (Bool × Bool)) (b : Option Bool),
      ((itemAt a 1≠0 → 1*letter b=itemAt a 1) ∧
       (itemAt a (-1)≠0 → (-1)*letter b=itemAt a (-1))) ↔ a=none ∨ b=a.map Prod.snd := by decide
  change (∀ i, X i≠0 → V i=X i) ↔ _
  rw [row,and_iff_right (fun _ => trivial),halfIn,decide_eq_true_eq]
  exact forall_congr' fun k => one (I k) (C k)

private theorem cap_diam_labels {n : ℕ} (X U V : Vec n) (pol : ∀ i, polarized (U i) (V i)) :
    (lsub X (U+V) ∧ lsub X (U-V) ↔ lsub X U) ∧
    (lsub X (U+V) ∧ lsub X (-(U-V)) ↔ lsub X V) := by
  have split₁ (b : Bool) : (lsub X (U+V) ∧ lsub X (if b then -(U-V) else U-V)) ↔
      lsub X (if b then V else U) := by
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;> constructor
    all_goals first
      | rintro ⟨s,h⟩ i z
        have a := s i z
        have b := h i z
        simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply] at a b
        omega
      | intro h
        constructor <;> intro i z <;> have a := h i z <;> have pol' := pol i <;>
          simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply] <;> unfold polarized at pol' <;> omega
  exact ⟨split₁ false,split₁ true⟩

private theorem cap_diam_levels (a b L n t : ℕ) (width : a+2*L=b) (positive : 0<a)
    (long : 2≤L) (bound : b≤n) (vt : 0<t) (ht : t≤n) (i j : Bool) (P Q : Prop) :
    let d := |(if i then 2*(n:ℤ)-(a+L) else (a:ℤ)+L) -
      (if j then (n:ℤ)+t else (n:ℤ)-t)|
    ((d+L≤n ∧ P) ∨ (2*n-d+L≤n ∧ Q)) ↔
      if i=j then P else (t≤a ∧ P) ∨ (b≤t ∧ Q) := by
  have width' : (a:ℤ)+2*L=(b:ℤ) := by exact_mod_cast width
  have same (x : ℤ) (h : |x|≤(n:ℤ)-L) :
      ((|x|+L≤n ∧ P) ∨ (2*n-|x|+L≤n ∧ Q)) ↔ P := by
    have u : |x|+L≤n := by omega
    have v : ¬(2*(n:ℤ)-|x|+L≤n) := by omega
    simp only [u,v,true_and,false_and,or_false]
  have opp (x : ℤ) (h : |x|=(n:ℤ)+t-(a+L)) :
      ((|x|+L≤n ∧ P) ∨ (2*n-|x|+L≤n ∧ Q)) ↔ (t≤a ∧ P) ∨ (b≤t ∧ Q) := by
    have u : (n:ℤ)+t-(a+L)+L≤n ↔ t≤a := by omega
    have v : 2*(n:ℤ)-(n+t-(a+L))+L≤n ↔ b≤t := by omega
    rw [h,u,v]
  cases i <;> cases j
  · apply same (((a:ℤ)+L)-(n-t))
    exact abs_le.mpr ⟨by omega,by omega⟩
  · apply opp (((a:ℤ)+L)-(n+t))
    rw [abs_of_nonpos (by omega)]; ring
  · apply opp (2*(n:ℤ)-(a+L)-(n-t))
    rw [abs_of_nonneg (by omega)]; ring
  · apply same (2*(n:ℤ)-(a+L)-(n+t))
    exact abs_le.mpr ⟨by omega,by omega⟩

private theorem cap_diameter_edge (bij : BIJ) (polys : POLYS) (fz : FZD) (td : TRANSDIM)
    {p e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x)
    (ha : p.length%2=1) (hn : 4≤rk p [] e) (al I A B Q C)
    (hx : QVx.C al I ∈ qverts p [] e) (hy : QVx.N (.D A B Q C) ∈ qverts p [] e) :
    IsFace (rk p [] e) ((modelAtom p e (.C al I)).val ∪ (modelAtom p e (.N (.D A B Q C))).val) ↔
      qadj p [] e (.C al I) (.N (.D A B Q C))=true := by
  let n := rk p [] e
  let w := stdRep p [] e
  let X := capVector p e I
  let U := labelVector p e 1 (rowLabel p e A B)
  let V := labelVector p e (-1) (rowLabel p e (fun _ => none) C)
  let Y := U+V
  let t := tau p e A B
  let a := al.val
  let b := beta e al.val I
  let S := (modelAtom p e (.C al I)).val
  let T := (modelAtom p e (.N (.D A B Q C))).val
  let H : CapInfo n w a b X S := capInfo bij polys fz td hp he ha hn al I hx
  let D : DiamInfo n w t U V T := diamInfo bij polys fz td hp he ha hn A B Q C hy
  let u := fun (i : Bool) => if i then H.r else H.v
  let Z := fun (i : Bool) => if i then -(spAct w X) else X
  let x := fun i => cp (u i) H.L (Z i)
  let y := fun j => dp t D.c w j Y
  have mem (i) : x i ∈ S := by
    rw [H.entries]
    cases i
    · exact Finset.mem_insert_self ..
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have dmem (j) (ok : j=true → t<n) : y j ∈ T := (D.entries _).mpr ⟨j,ok,rfl⟩
  have cross (i j : Bool) (ok : j=true → t<n) :
      IsFace n {x i,y j} ↔ if i=j then lsub (Z i) (dlabel w j Y) else
        (t≤a ∧ lsub (Z i) (dlabel w j Y)) ∨ (b≤t ∧ lsub (Z i) (-(dlabel w j Y))) := by
    have hg : PE.P (u i) H.L ∈ polyElems n := by cases i; exact H.mem; exact H.reflected_mem
    have cg : midpoint n (.P (u i) H.L)=if i then 2*(n:ℤ)-(a+H.L) else (a:ℤ)+H.L := by
      cases i; exact H.center; exact H.reflected_center
    have h := chord_diameter_test bij fz hn (D.mem j) hg (Z i) (dlabel w j Y)
      (face_subset H.face (Finset.singleton_subset_iff.mpr (mem i)))
      (face_subset D.face (Finset.singleton_subset_iff.mpr (dmem j ok)))
    dsimp only at h
    rw [cg,D.center j ok] at h
    exact h.trans (cap_diam_levels a b H.L n t H.width H.positive H.long H.bound D.positive D.bound i j _ _)
  have both : IsFace n (S ∪ T) ↔ ∀ i j, (j=true → t<n) → IsFace n {x i,y j} := by
    rw [two_faces_union bij polys fz hn H.face D.face]
    constructor
    · exact fun h i j ok => h _ (mem i) _ (dmem j ok)
    · intro h z hz v hv
      obtain ⟨j,ok,rfl⟩ := (D.entries _).mp hv
      rw [H.entries] at hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact h false j ok
      · obtain rfl := Finset.mem_singleton.mp hz; exact h true j ok
  have neg (Z : Vec n) : spAct w (-Z) = -(spAct w Z) := by
    funext i; simp [spAct,w,stdRep]
  have tr (X' Y' : Vec n) : lsub (spAct w X') (spAct w Y') ↔ lsub X' Y' :=
    std_rel X' Y' (fun u v => u≠0 → v=u)
  have act : spAct w Y=U-V := D.action
  have sq : spAct w (U-V)=Y := D.square
  have ab : lsub (-(spAct w X)) Y ↔ lsub X (-(U-V)) := by
    rw [← tr X (-(U-V)),neg,sq]
    simpa only [neg_neg] using (sub_neg (-(spAct w X)) Y).symm
  have ba : lsub (-(spAct w X)) (-Y) ↔ lsub X (U-V) := by rw [sub_neg,← tr X (U-V),sq]
  have ok₀ : false=true → t<n := by simp
  have labs := cap_diam_labels X U V D.pol
  have st : lsub X U ↔ orientIn I B=true := (item_stable_tests hp he A B I).1
  have at' : lsub X V ↔ halfIn I C=true := item_half_test hp he I C
  change IsFace n (S ∪ T) ↔ _
  rw [both]
  change _ ↔ ((decide (b≤t) && orientIn I B) || (decide (t≤a) && halfIn I C))=true
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,← st,← at']
  constructor
  · intro h
    have h₀ : lsub X Y := (cross false false ok₀).mp (h false false ok₀)
    have h₁ : (t≤a ∧ lsub (-(spAct w X)) Y) ∨ (b≤t ∧ lsub (-(spAct w X)) (-Y)) :=
      (cross true false ok₀).mp (h true false ok₀)
    rcases h₁ with ⟨s,k⟩|⟨s,k⟩
    · exact Or.inr ⟨s,labs.2.mp ⟨h₀,ab.mp k⟩⟩
    · exact Or.inl ⟨s,labs.1.mp ⟨h₀,ba.mp k⟩⟩
  · intro h i j ok
    apply (cross i j ok).mpr
    have base : lsub X Y := h.elim (fun k => (labs.1.mpr k.2).1) (fun k => (labs.2.mpr k.2).1)
    have mixed : (t≤a ∧ lsub X (-(U-V))) ∨ (b≤t ∧ lsub X (U-V)) :=
      h.elim (fun k => Or.inr ⟨k.1,(labs.1.mpr k.2).2⟩) (fun k => Or.inl ⟨k.1,(labs.2.mpr k.2).2⟩)
    cases i <;> cases j
    · exact base
    · simpa only [Z,dlabel,ite_false,ite_true,Bool.false_eq_true,act,neg_neg] using mixed
    · exact mixed.elim (fun k => Or.inl ⟨k.1,ab.mpr k.2⟩) (fun k => Or.inr ⟨k.1,ba.mpr k.2⟩)
    · exact (sub_neg ..).mpr ((tr X Y).mpr base)

private theorem hamming_neg {n : ℕ} (X Y : Vec n) : hamming (-X) (-Y)=hamming X Y := by
  simp only [hamming,cost,Pi.neg_apply,neg_inj]

private theorem mixed_hamming {n : ℕ} (U V U' V' : Vec n)
    (p : ∀ i, polarized (U i) (V i)) (q : ∀ i, polarized (U' i) (V' i))
    (hv : lsub V' V) :
    hamming (U+V) (U'+V') + hamming (U+V) (-(U'-V')) = (Finset.univ.filter fun i => U' i≠0).card := by
  classical
  have one : ∀ u v r s : ℤ, polarized u v → polarized r s → (s≠0 → v=s) →
      cost (u+v) (r+s) + cost (u+v) (-(r-s)) = if r≠0 then 1 else 0 := by
    intro u v r s h k
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  unfold hamming
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ i, if U' i≠0 then 1 else 0 := Finset.sum_congr rfl fun i _ =>
      one _ _ _ _ (p i) (q i) (hv i)
    _ = _ := by simp only [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]

private theorem diam_pairs {n t s : ℕ} {w : SPerm n} {U V R Z : Vec n} {S T}
    (bij : BIJ) (polys : POLYS) (fz : FZD) (hn : 4≤n)
    (A : DiamInfo n w t U V S) (B : DiamInfo n w s R Z T) :
    IsFace n (S ∪ T) ↔ ∀ i j, (i=true → t<n) → (j=true → s<n) →
      IsFace n {dp t A.c w i (U+V),dp s B.c w j (R+Z)} := by
  rw [two_faces_union bij polys fz hn A.face B.face]
  constructor
  · exact fun h i j hi hj => h _ ((A.entries _).mpr ⟨i,hi,rfl⟩) _ ((B.entries _).mpr ⟨j,hj,rfl⟩)
  · intro h x hx y hy
    obtain ⟨i,hi,rfl⟩ := (A.entries _).mp hx
    obtain ⟨j,hj,rfl⟩ := (B.entries _).mp hy
    exact h i j hi hj

private theorem diam_ascending {n t s : ℕ} {w : SPerm n} {U V R Z : Vec n} {S T}
    (bij : BIJ) (polys : POLYS) (fz : FZD) (hn : 4≤n)
    (A : DiamInfo n w t U V S) (B : DiamInfo n w s R Z T) (lt : t<s) :
    IsFace n (S ∪ T) ↔ lsub U R ∧ lsub Z V := by
  let Y := U+V
  let Y' := R+Z
  have pair (i j : Bool) (hi : i=true → t<n) (hj : j=true → s<n) :
      IsFace n {dp t A.c w i Y, dp s B.c w j Y'} ↔
        2*(hamming (dlabel w i Y) (dlabel w j Y') : ℤ)=if i=j then (s:ℤ)-t else (s:ℤ)+t := by
    have m := A.center i hi
    have k := B.center j hj
    have gap : |midpoint n (.D (dpos n s j B.c) B.c)-midpoint n (.D (dpos n t i A.c) A.c)| =
        if i=j then (s:ℤ)-t else (s:ℤ)+t := by
      rw [m,k]
      cases i <;> cases j <;> simp [abs_eq_max_neg] <;> omega
    have off : dpos n t i A.c ≠ dpos n s j B.c := by
      intro eq
      have same : midpoint n (.D (dpos n t i A.c) A.c) = midpoint n (.D (dpos n s j B.c) B.c) := by rw [eq]; rfl
      rw [same,sub_self,abs_zero] at gap
      split_ifs at gap <;> omega
    exact (distinct_diameter_test bij fz hn (A.mem i) (B.mem j) off _ _
      (face_subset A.face (Finset.singleton_subset_iff.mpr ((A.entries _).mpr ⟨i,hi,rfl⟩)))
      (face_subset B.face (Finset.singleton_subset_iff.mpr ((B.entries _).mpr ⟨j,hj,rfl⟩)))).trans
        (by rw [gap])
  have norm := diameter_nesting w U V R Z A.pol B.pol A.action B.action
  rw [A.weight,B.weight] at norm
  rw [diam_pairs bij polys fz hn A B]
  constructor
  · intro h
    have lo : 2*(hamming Y Y' : ℤ)=(s:ℤ)-t := (pair false false (by simp) (by simp)).mp
      (h false false (by simp) (by simp))
    apply norm.mp
    change t + 2*hamming Y Y'=s
    omega
  · intro h i j hi hj
    have base : t+2*hamming Y Y'=s := norm.mpr h
    have mix : hamming Y Y' + hamming Y (-(R-Z))=s := (mixed_hamming _ _ _ _ A.pol B.pol h.2).trans B.weight
    have neg (X : Vec n) : spAct w (-X)= -(spAct w X) := by
      funext k; simp [spAct,Pi.neg_apply]
    have rev : hamming (-(spAct w Y)) Y'=hamming Y (-(R-Z)) := by
      have k := hamming_action w Y (-(R-Z))
      rw [neg,B.square] at k
      calc
        _ = hamming (spAct w Y) (-Y') := by simpa only [neg_neg] using hamming_neg (spAct w Y) (-Y')
        _ = _ := k
    have same : hamming (-(spAct w Y)) (-(spAct w Y'))=hamming Y Y' :=
      (hamming_neg ..).trans (hamming_action ..)
    apply (pair i j hi hj).mpr
    cases i <;> cases j
    · change 2*(hamming Y Y' : ℤ)=s-t; omega
    · change 2*(hamming Y (-(spAct w Y')) : ℤ)=(s:ℤ)+t
      rw [show spAct w Y'=R-Z from B.action]; omega
    · change 2*(hamming (-(spAct w Y)) Y' : ℤ)=(s:ℤ)+t; rw [rev]; omega
    · change 2*(hamming (-(spAct w Y)) (-(spAct w Y')) : ℤ)=s-t; rw [same]; omega

private theorem diam_tie_labels {n t : ℕ} {w : SPerm n} {U V R Z : Vec n} {S T}
    (bij : BIJ) (polys : POLYS) (fz : FZD) (hn : 4≤n)
    (A : DiamInfo n w t U V S) (B : DiamInfo n w t R Z T) (lt : t<n) (face : IsFace n (S ∪ T)) :
    U+V=R+Z := by
  let a := dpos n t true A.c
  let b := dpos n t false B.c
  have h := (diam_pairs bij polys fz hn A B).mp face
  have pr := h true false (by simp [lt]) (by simp)
  have ne : a≠b := by
    intro eq
    have e : midpoint n (.D a A.c)=midpoint n (.D b B.c) := by rw [eq]; rfl
    have ma : midpoint n (.D a A.c)=(n:ℤ)+t := A.center true (fun _ => lt)
    have mb : midpoint n (.D b B.c)=(n:ℤ)-t := B.center false (by simp)
    have pos := A.positive
    omega
  have d : PE.D a A.c ≠ PE.D b B.c := fun eq => ne (PE.D.inj eq).1
  have pc := pair_compatibility bij hn (A.mem true) (B.mem false) pr
  have compat := (fz n hn _ (A.mem true) _ (B.mem false) d).mp
    (pc _ (Finset.mem_insert_self ..) _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) d)
  have color : A.c=B.c := by
    simpa [polyCompat,show dpos n t true A.c≠dpos n t false B.c from ne] using compat
  have pair := h false false (by simp) (by simp)
  have eq := face_inj_fst bij hn pair (Finset.mem_insert_self ..)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    (show (dp t A.c w false (U+V)).1=(dp t B.c w false (R+Z)).1 by rw [color]; rfl)
  exact congrArg Prod.snd eq

/-- On strictly increasing F-cut levels, inclusion of both cycle labels
is equivalent to compatibility of the two singleton atoms. -/
private theorem f_edge_lt (bij : BIJ) (polys : POLYS) (fz : FZD) (td : TRANSDIM)
    {p e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x)
    (ha : p.length%2=1) (hn : 4 ≤ rk p [] e) (A B A' B')
    (hx : QVx.N (.F A B) ∈ qverts p [] e) (hy : QVx.N (.F A' B') ∈ qverts p [] e)
    (lt : levF p e A B < levF p e A' B') :
    IsFace (rk p [] e) {fPoint p e A B,fPoint p e A' B'} ↔
      qadj p [] e (.N (.F A B)) (.N (.F A' B')) = true := by
  let n := rk p [] e
  have info (A B) (h : QVx.N (.F A B) ∈ qverts p [] e) :
      let L := levF p e A B
      PE.P (cutPos n L) L ∈ polyElems n ∧ midpoint n (.P (cutPos n L) L)=0 ∧
        IsFace n {fPoint p e A B} := by
    have h' : (levF p e A B%2=1 ∧ levF p e A B≤n) ∧ 2≤levF p e A B ∧ levF p e A B+1≤n := by
      simpa [qverts,isQVx,isVx,qv,n,and_assoc] using h
    have g := cut_geometry hn h'.1.1 h'.2.1 h'.2.2
    have at' := fPoint_atom bij polys td hp he ha hn A B h
    exact ⟨g.1,g.2,((td bij polys _ hn .S _ (stdRep_even p e)).1 _).mp
      (Finset.mem_filter.mp (mem_atoms_iff.mp at')).1⟩
  have l := info A B hx
  have r := info A' B' hy
  have inc := (incl_vectors (row_positive hp he) 1 (rowLabel p e A B) (rowLabel p e A' B')).trans
    (incl_row A A' B B')
  have main := (centered_chord_face bij polys fz hn l.1 r.1 l.2.1 r.2.1 lt _ _ l.2.2 r.2.2).trans inc
  have impossible (u : incl A' A = true) (v : incl B' B = true) : False := by
    have a := incl_weight p _ _ u
    have b := incl_weight e _ _ v
    unfold levF at lt; omega
  change IsFace n {fPoint p e A B,fPoint p e A' B'} ↔ _
  rw [show IsFace n {fPoint p e A B,fPoint p e A' B'} ↔ _ from main]
  simp [qadj,adj,rule,lt.ne,lt.ne',Bool.and_eq_true,Bool.or_eq_true] <;> tauto

private theorem all_used_of_full_weight (l : List ℕ) (positive : ∀ k ∈ l, 0<k)
    (s : Fin l.length → Option Bool) (full : lsize l s=l.sum) : ∀ k, (s k).isSome=true := by
  induction l with
  | nil => exact fun k => k.elim0
  | cons a l ih =>
    have pos := positive a (by simp)
    have bound := BASEMSAux.size_bound l (fun k => s k.succ)
    rw [BASEMSAux.size_cons,List.sum_cons] at full
    have zero : (s 0).isSome=true := by
      cases h : (s 0).isSome <;> simp_all

    have small := ih (fun k hk => positive k (by simp [hk])) (fun k => s k.succ)
      (by rw [zero] at full; simpa using full)
    exact Fin.cases zero small

private theorem top_atom_data (bij : BIJ) (polys : POLYS) (fz : FZD) (td : TRANSDIM)
    {p e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x)
    (ha : p.length%2=1) (hn : 4 ≤ rk p [] e) (A B Q C)
    (hx : QVx.N (.D A B Q C) ∈ qverts p [] e) (ht : tau p e A B = rk p [] e) :
    let n := rk p [] e
    let U := labelVector p e 1 (rowLabel p e A B)
    let v := cutPos n n
    let c := parityColor n v U
    C = (fun _ => none) ∧ PE.D v c ∈ polyElems n ∧
      (modelAtom p e (.N (.D A B Q C))).val = {(Theta n (.D v c),U)} ∧ IsFace n {(Theta n (.D v c),U)} := by
  let n := rk p [] e
  let U := labelVector p e 1 (rowLabel p e A B)
  let v := cutPos n n
  let c := parityColor n v U
  let w := stdRep p [] e
  let E := PE.D v c
  have pe : ∀ i, (B i).isSome ≠ (C i).isSome := by
    simp [qverts,isQVx,isVx] at hx; tauto
  have ub := BASEMSAux.size_bound e B
  have up := BASEMSAux.size_bound p A
  have full : lsize e B=e.sum := by
    simp [tau,rk] at ht; omega
  have b := all_used_of_full_weight e (fun a h => (he a h).2) B full
  have cz : C = fun _ => none := by
    funext k
    have h := pe k
    cases c : C k <;> simp_all
  have vz : labelVector p e (-1) (rowLabel p e (fun _ => none) C) = 0 := by
    funext i
    obtain ⟨k,j,rfl⟩ := rowSlot_surj p e i
    obtain ⟨k,rfl⟩ := (rowIndex p e).surjective k
    cases k <;> simp [cz,letter]
  have pt : diameterPoint p e A B C = (Theta n E,U) := by simp [diameterPoint,v,n,c,E,U,ht,vz]
  have geo := diam_geometry hn (odd_rank hp he ha) (Nat.le_refl n) c
  have el : E ∈ polyElems n := DNM1Aux.d_mem.mpr ⟨geo.1,by dsimp [c,parityColor]; split_ifs <;> decide⟩
  have mid : midpoint n E = 0 := geo.2.trans (sub_self _)
  have same := (ref_fixed_iff bij polys hn (odd_rank hp he ha) el).mpr (Or.inl mid)
  have act : spAct w U = U := by
    simpa [U,w] using labelVector_action (p := p) (e := e) (s := 1) (by decide) (rowLabel p e A B)
      (fun _ _ => Or.inl rfl)
  have eq : (modelAtom p e (.N (.D A B Q C))).val = {(Theta n E,U)} := by
    change {diameterPoint p e A B C,gAct n .S w (diameterPoint p e A B C)} = _
    rw [pt,act_root_label bij polys hn w el,ref_sign hn,if_pos mid,same,act]
    simp [n]
  have atom := mem_atoms_iff.mp (diameterPoint_atom bij polys fz td hp he ha hn A B C Q hx)
  refine ⟨cz,el,eq,?_⟩
  have emb : IsFace n (modelAtom p e (.N (.D A B Q C))).val :=
    ((td bij polys n hn .S w (stdRep_even p e)).1 _).mp (Finset.mem_filter.mp atom).1
  exact eq ▸ emb

theorem top_edge (bij : BIJ) (polys : POLYS) (fz : FZD) (td : TRANSDIM)
    {p e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x)
    (ha : p.length%2=1) (hn : 4 ≤ rk p [] e) (A B Q C A' B' Q' C')
    (hx : QVx.N (.D A B Q C) ∈ qverts p [] e) (hy : QVx.N (.D A' B' Q' C') ∈ qverts p [] e)
    (ht : tau p e A B = rk p [] e) (ht' : tau p e A' B' = rk p [] e)
    (ne : QVx.N (N := rk p [] e+1) (.D A B Q C) ≠ QVx.N (.D A' B' Q' C')) :
    IsFace (rk p [] e) ((modelAtom p e (.N (.D A B Q C))).val ∪
      (modelAtom p e (.N (.D A' B' Q' C'))).val) ↔
      qadj p [] e (.N (.D A B Q C)) (.N (.D A' B' Q' C'))=true := by
  have l := top_atom_data bij polys fz td hp he ha hn A B Q C hx ht
  have r := top_atom_data bij polys fz td hp he ha hn A' B' Q' C' hy ht'
  have distinct : labelVector p e 1 (rowLabel p e A B) ≠ labelVector p e 1 (rowLabel p e A' B') := by
    intro h
    have eq : (modelAtom p e (.N (.D A B Q C))).val = (modelAtom p e (.N (.D A' B' Q' C'))).val := by
      rw [l.2.2.1,r.2.2.1,h]
    exact ne (modelAtom_injOn bij polys fz td hp he ha hn hx hy (congrArg AtomC.mk eq))
  rw [l.2.2.1,r.2.2.1,Finset.singleton_union,
    top_pair_iff bij fz hn l.2.1 r.2.1 _ _ l.2.2.2 r.2.2.2 distinct,top_diff_labels hp he]
  have qeq : Q=Q' := by funext i; exact Fin.elim0 i
  have ceq : C=C' := l.1.trans r.1.symm
  have rev : (∃ k, p.get k=1 ∧ A' k≠A k ∧ ∀ j, j≠k → A' j=A j) ↔
      ∃ k, p.get k=1 ∧ A k≠A' k ∧ ∀ j, j≠k → A j=A' j := by
    constructor <;> rintro ⟨k,h,ne,same⟩ <;> exact ⟨k,h,ne.symm,fun j hj => (same j hj).symm⟩
  simp [qadj,adj,rule,ht,ht',qeq,ceq,Bool.and_eq_true,Bool.or_eq_true,rev,
    show (B'=B ↔ B=B') from eq_comm] <;>
    exact fun k hk hne hs hb => ⟨rev.mp ⟨k,hk,hne,hs⟩,hb⟩

private theorem diameter_edge_lt (bij : BIJ) (polys : POLYS) (fz : FZD) (td : TRANSDIM)
    {p e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x)
    (ha : p.length%2=1) (hn : 4≤rk p [] e) (A B Q C A' B' Q' C')
    (hx : QVx.N (.D A B Q C) ∈ qverts p [] e) (hy : QVx.N (.D A' B' Q' C') ∈ qverts p [] e)
    (lt : tau p e A B < tau p e A' B') :
    IsFace (rk p [] e) ((modelAtom p e (.N (.D A B Q C))).val ∪ (modelAtom p e (.N (.D A' B' Q' C'))).val) ↔
      qadj p [] e (.N (.D A B Q C)) (.N (.D A' B' Q' C'))=true := by
  let f := diamInfo bij polys fz td hp he ha hn A B Q C hx
  let g := diamInfo bij polys fz td hp he ha hn A' B' Q' C' hy
  have bound := g.bound
  have nontop : tau p e A B ≠ rk p [] e := by omega
  rw [diam_ascending bij polys fz hn f g lt,incl_vectors (row_positive hp he),incl_row,
    incl_vectors (row_positive hp he),incl_row]
  have empty : incl Q' Q=true := decide_eq_true (fun i => Fin.elim0 i)
  have idem : incl (fun _ : Fin p.length => (none : Option Bool)) (fun _ => none)=true := by simp [incl]
  simp [qadj,adj,rule,lt,not_lt_of_ge lt.le,nontop,empty,idem,and_assoc]

private theorem diameter_edge (bij : BIJ) (polys : POLYS) (fz : FZD) (td : TRANSDIM)
    {p e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x)
    (ha : p.length%2=1) (hn : 4≤rk p [] e) (A B Q C A' B' Q' C')
    (hx : QVx.N (.D A B Q C) ∈ qverts p [] e) (hy : QVx.N (.D A' B' Q' C') ∈ qverts p [] e)
    (ne : QVx.N (N := rk p [] e+1) (.D A B Q C) ≠ QVx.N (.D A' B' Q' C')) :
    IsFace (rk p [] e) ((modelAtom p e (.N (.D A B Q C))).val ∪ (modelAtom p e (.N (.D A' B' Q' C'))).val) ↔
      qadj p [] e (.N (.D A B Q C)) (.N (.D A' B' Q' C'))=true := by
  rcases lt_trichotomy (tau p e A B) (tau p e A' B') with lt|eq|gt
  · exact diameter_edge_lt bij polys fz td hp he ha hn _ _ _ _ _ _ _ _ hx hy lt
  · by_cases top : tau p e A B = rk p [] e
    · exact top_edge bij polys fz td hp he ha hn _ _ _ _ _ _ _ _ hx hy top (eq.symm.trans top) ne
    let f := diamInfo bij polys fz td hp he ha hn A B Q C hx
    let g := diamInfo bij polys fz td hp he ha hn A' B' Q' C' hy
    have below : tau p e A B < rk p [] e := lt_of_le_of_ne f.bound top
    have no : ¬ IsFace (rk p [] e) ((modelAtom p e (.N (.D A B Q C))).val ∪ (modelAtom p e (.N (.D A' B' Q' C'))).val) := by
      intro face
      have h := diam_tie_labels bij polys fz hn f (eq.symm ▸ g) below face
      obtain ⟨rfl,rfl,rfl⟩ := diameter_labels_injective (p := p) (e := e) hp he
        (A := A) (B := B) (C := C) (A' := A') (B' := B') (C' := C') h
      have same : Q=Q' := by funext i; exact Fin.elim0 i
      exact ne (by rw [same])
    simp [qadj,adj,rule,no,← eq,top]
  · rw [Finset.union_comm]
    simpa only [qadj,adj,Bool.or_comm] using
      diameter_edge_lt bij polys fz td hp he ha hn _ _ _ _ _ _ _ _ hy hx gt

theorem f_edge (bij : BIJ) (polys : POLYS) (fz : FZD) (td : TRANSDIM)
    {p e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x)
    (ha : p.length%2=1) (hn : 4 ≤ rk p [] e) (A B A' B')
    (hx : QVx.N (.F A B) ∈ qverts p [] e) (hy : QVx.N (.F A' B') ∈ qverts p [] e)
    (ne : QVx.N (N := rk p [] e+1) (b := 0) (.F A B) ≠ QVx.N (.F A' B')) :
    IsFace (rk p [] e) ((modelAtom p e (.N (.F A B))).val ∪ (modelAtom p e (.N (.F A' B'))).val) ↔
      qadj p [] e (.N (.F A B)) (.N (.F A' B')) = true := by
  change IsFace _ ({fPoint p e A B} ∪ {fPoint p e A' B'}) ↔ _
  rw [Finset.singleton_union]
  rcases lt_trichotomy (levF p e A B) (levF p e A' B') with lt|eq|gt
  · exact f_edge_lt bij polys fz td hp he ha hn _ _ _ _ hx hy lt
  · have no : ¬ IsFace (rk p [] e) {fPoint p e A B,fPoint p e A' B'} := by
      intro face
      have first : (fPoint p e A B).1=(fPoint p e A' B').1 := by simp [fPoint,eq]
      have pair := face_inj_fst bij hn face (Finset.mem_insert_self ..)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) first
      obtain ⟨rfl,rfl⟩ := fPoint_unique hp he pair
      exact ne rfl
    simp [qadj,adj,rule,eq,no]
  · rw [Finset.pair_comm]
    have h := f_edge_lt bij polys fz td hp he ha hn _ _ _ _ hy hx gt
    simpa only [qadj,adj,Bool.or_comm] using h

theorem assemble_faces (p e : List ℕ) (bij : BIJ) (polys : POLYS) (td : TRANSDIM)
    (hn : 4 ≤ rk p [] e)
    (ψ : QVx p.length 0 e.length (rk p [] e + 1) → AtomC (rk p [] e))
    (bijective : Set.BijOn ψ (↑(qverts p [] e)) (↑(atomsC (rk p [] e) .S (stdRep p [] e))))
    (edge : ∀ x ∈ qverts p [] e, ∀ y ∈ qverts p [] e, x ≠ y →
      (IsFace (rk p [] e) ((ψ x).val ∪ (ψ y).val) ↔ qadj p [] e x y = true))
    (flag : ∀ A : Finset (AtomC (rk p [] e)), A ⊆ atomsC (rk p [] e) .S (stdRep p [] e) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → IsFace (rk p [] e) (a.val ∪ b.val)) →
        IsFace (rk p [] e) (A.biUnion AtomC.val)) :
    ∃ φ : AtomC (rk p [] e) → QVx p.length 0 e.length (rk p [] e + 1),
      (∀ a ∈ atomsC (rk p [] e) .S (stdRep p [] e), φ a ∈ qverts p [] e ∧ ψ (φ a) = a) ∧
      (∀ x ∈ qverts p [] e, ψ x ∈ atomsC (rk p [] e) .S (stdRep p [] e) ∧ φ (ψ x) = x) ∧
      ∀ A : Finset (AtomC (rk p [] e)), A ⊆ atomsC (rk p [] e) .S (stdRep p [] e) →
        (A ∈ Kc (rk p [] e) .S (stdRep p [] e) ↔ A.image φ ∈ QMS p [] e) := by
  classical
  let V := qverts p [] e
  let At := atomsC (rk p [] e) .S (stdRep p [] e)
  let φ := fun a => if h : ∃ x ∈ V, ψ x = a then h.choose else QVx.N (.F (fun _ => none) (fun _ => none))
  have leftInv {a} (ha : a ∈ At) : φ a ∈ V ∧ ψ (φ a) = a := by
    obtain ⟨x,hx,hax⟩ := bijective.2.2 ha
    have h : ∃ x ∈ V, ψ x = a := ⟨x,hx,hax⟩
    dsimp only [φ]
    rw [dif_pos h]
    exact h.choose_spec
  have rightInv {x} (hx : x ∈ V) : ψ x ∈ At ∧ φ (ψ x) = x := by
    have hx' := bijective.1 hx
    have hy := leftInv hx'
    exact ⟨hx',bijective.2.1 hy.1 hx hy.2⟩
  have cpf := (td bij polys _ hn .S (stdRep p [] e) (stdRep_even p e)).1
  refine ⟨φ, fun _ => leftInv, fun _ => rightInv, ?_⟩
  intro A hA
  have images : A.image φ ⊆ V := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    exact (leftInv (hA ha)).1
  rw [mem_Kc_iff, and_iff_right hA,cpf]
  simp only [QMS, Finset.mem_filter, Finset.mem_powerset, and_iff_right images]
  constructor
  · intro h
    refine ⟨images,?_⟩
    intro x hx y hy ne
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    have a' := leftInv (hA ha)
    have b' := leftInv (hA hb)
    apply (edge _ a'.1 _ b'.1 ne).mp
    rw [a'.2,b'.2]
    apply face_subset h
    intro z hz
    rcases Finset.mem_union.mp hz with hz|hz
    · exact Finset.mem_biUnion.mpr ⟨a,ha,hz⟩
    · exact Finset.mem_biUnion.mpr ⟨b,hb,hz⟩
  · intro adj
    apply flag A hA
    intro a ha b hb ne
    have a' := leftInv (hA ha)
    have b' := leftInv (hA hb)
    have distinct : φ a ≠ φ b := by
      intro eq
      exact ne (a'.2.symm.trans ((congrArg ψ eq).trans b'.2))
    have pair := (edge _ a'.1 _ b'.1 distinct).mpr
      (adj.2 _ (Finset.mem_image_of_mem φ ha) _ (Finset.mem_image_of_mem φ hb) distinct)
    simpa only [a'.2,b'.2] using pair

end DNM7MSB0Aux

theorem unitProof_MSB0MODEL : DNM7MSB0.MSB0MODEL := by
  classical
  intro bij polys fz td p e hp he ha hn
  let ψ := DNM7MSB0Aux.modelAtom p e
  suffices edge : ∀ x ∈ L40MSQ.qverts p [] e, ∀ y ∈ L40MSQ.qverts p [] e, x ≠ y →
        (DNM4A.IsFace (L40MS.rk p [] e) ((ψ x).val ∪ (ψ y).val) ↔
          L40MSQ.qadj p [] e x y = true) by
    obtain ⟨φ,h⟩ := DNM7MSB0Aux.assemble_faces p e bij polys td hn ψ
      ⟨DNM7MSB0Aux.modelAtom_mapsTo bij polys fz td hp he ha hn,
        DNM7MSB0Aux.modelAtom_injOn bij polys fz td hp he ha hn,
        DNM7MSB0Aux.modelAtom_surjOn bij polys fz td hp he ha hn⟩ edge
      (DNM7MSB0Aux.atom_flag bij polys fz td hn (DNM7MSB0Aux.stdRep_even p e))
    exact ⟨φ,ψ,h⟩
  intro x hx y hy ne
  have atF (A B) (z) (hf : L40MSQ.QVx.N (.F A B) ∈ L40MSQ.qverts p [] e)
      (hz : z ∈ L40MSQ.qverts p [] e) (off : L40MSQ.QVx.N (.F A B) ≠ z) :
      DNM4A.IsFace _ ((ψ (.N (.F A B))).val ∪ (ψ z).val) ↔
        L40MSQ.qadj p [] e (.N (.F A B)) z = true := by
    cases z with
    | C al I => exact DNM7MSB0Aux.f_cap_edge bij polys fz td hp he ha hn A B al I hf hz
    | N v =>
      cases v with
      | F A' B' => exact DNM7MSB0Aux.f_edge bij polys fz td hp he ha hn A B A' B' hf hz off
      | T A' B' => exact (DNM7MSB0Aux.no_T_vertex hp he ha A' B' hz).elim
      | D P R Q C => exact DNM7MSB0Aux.f_diameter_edge bij polys fz td hp he ha hn A B P R Q C hf hz
  by_cases fx : ∃ A B, x = .N (.F A B)
  · obtain ⟨A,B,rfl⟩ := fx
    exact atF A B y hx hy ne
  by_cases fy : ∃ A B, y = .N (.F A B)
  · obtain ⟨A,B,rfl⟩ := fy
    rw [Finset.union_comm]
    have h := atF A B x hy hx (Ne.symm ne)
    cases x with
    | C => exact h
    | N v => simpa only [L40MSQ.qadj,L40MS.adj,Bool.or_comm] using h
  cases x with
  | C al I =>
    cases y with
    | C bl J => exact DNM7MSB0Aux.cap_cap_edge bij polys fz td hp he ha hn _ _ _ _ hx hy ne
    | N v =>
      cases v with
      | F P R => exact (fy ⟨P,R,rfl⟩).elim
      | T P R => exact (DNM7MSB0Aux.no_T_vertex hp he ha P R hy).elim
      | D P R Q C => exact DNM7MSB0Aux.cap_diameter_edge bij polys fz td hp he ha hn _ _ _ _ _ _ hx hy
  | N v =>
    cases v with
    | F P R => exact (fx ⟨P,R,rfl⟩).elim
    | T P R => exact (DNM7MSB0Aux.no_T_vertex hp he ha P R hx).elim
    | D P R Q C =>
      cases y with
      | C al I =>
        rw [Finset.union_comm]
        exact DNM7MSB0Aux.cap_diameter_edge bij polys fz td hp he ha hn _ _ _ _ _ _ hy hx
      | N u =>
        cases u with
        | F A B => exact (fy ⟨A,B,rfl⟩).elim
        | T A B => exact (DNM7MSB0Aux.no_T_vertex hp he ha A B hy).elim
        | D A B Q' C' => exact DNM7MSB0Aux.diameter_edge bij polys fz td hp he ha hn _ _ _ _ _ _ _ _ hx hy ne
