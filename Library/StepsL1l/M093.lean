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
public import Library.StepsL1l.M085

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace DNM7EEAux

open DNM1 DNM2 DNM4A DNM5 DNM7EE

noncomputable section
set_option maxHeartbeats 2000000

@[local simp] private theorem pair_subset {α : Type*} [DecidableEq α]
    {a b : α} {s : Finset α} : ({a,b} : Finset α) ⊆ s ↔ a ∈ s ∧ b ∈ s :=
  ⟨fun h => ⟨h (by simp),h (by simp)⟩,
    fun h => Finset.insert_subset h.1 (Finset.singleton_subset_iff.mpr h.2)⟩

/-- A block start is strictly below the end of its row. -/
private theorem start_lt_sum (l : List ℕ) (hp : ∀ x ∈ l, 0 < x) {k : ℕ}
    (hk : k < l.length) : (l.take k).sum < l.sum := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x l ih =>
    cases k with
    | zero => simpa using Nat.add_pos_left (hp x (by simp)) l.sum
    | succ k =>
      have h := ih (fun y hy => hp y (by simp [hy])) (k := k) (by simpa using hk)
      simpa using h

private theorem start_strict (l : List ℕ) (hp : ∀ x ∈ l, 0 < x) {i j : ℕ}
    (hij : i < j) (hj : j < l.length) : (l.take i).sum < (l.take j).sum := by
  induction l generalizing i j with
  | nil => simp at hj
  | cons x l ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero => simpa using Nat.add_pos_left (hp x (by simp)) (l.take j).sum
      | succ i =>
        have h := ih (fun y hy => hp y (by simp [hy])) (i := i) (j := j)
          (by omega) (by simpa using hj)
        simpa using h

private theorem split_blocks (l : List ℕ) (k : Fin l.length) :
    l = l.take k.val ++ l.get k :: l.drop (k.val+1) := by
  induction l with
  | nil => exact Fin.elim0 k
  | cons x l ih =>
    refine Fin.cases ?_ (fun j => ?_) k
    · rfl
    · simpa using congrArg (List.cons x) (ih j)

private theorem block_bound (l : List ℕ) (k : Fin l.length) :
    (l.take k.val).sum+l.get k ≤ l.sum := by
  have h := congrArg List.sum (split_blocks l k)
  simp only [List.sum_append,List.sum_cons] at h
  omega

/-- Consecutive block coordinates also work for lists containing empty blocks. -/
private def address (l : List ℕ) (k : Fin l.length) (r : Fin (l.get k)) : Fin l.sum :=
  ⟨(l.take k.val).sum+r.val,by have := block_bound l k; have := r.isLt; omega⟩

private theorem end_le_start (l : List ℕ) (i j : Fin l.length) (lt : i < j) :
    (l.take i.val).sum+l.get i ≤ (l.take j.val).sum := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons x l ih =>
    revert lt
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · intro _
        change 0+x ≤ x+(l.take j.val).sum
        omega
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · intro h
        have a := ih i j (Fin.succ_lt_succ_iff.mp h)
        change x+(l.take i.val).sum+l.get i ≤ x+(l.take j.val).sum
        omega

private theorem address_bijective (l : List ℕ) :
    Function.Bijective (fun q : (k : Fin l.length) × Fin (l.get k) => address l q.1 q.2) := by
  constructor
  · rintro ⟨i,r⟩ ⟨j,s⟩ eq
    have h := congrArg Fin.val eq
    change (l.take i.val).sum+r.val = (l.take j.val).sum+s.val at h
    have hr := r.isLt
    have hs := s.isLt
    rcases lt_trichotomy i j with a|a|a
    · have := end_le_start l i j a; omega
    · subst j
      exact congrArg (Sigma.mk i) (Fin.ext (by omega))
    · have := end_le_start l j i a; omega
  · induction l with
    | nil => exact fun j => Fin.elim0 j
    | cons x l ih =>
      intro j
      by_cases h : j.val < x
      · exact ⟨⟨0,⟨j.val,h⟩⟩,Fin.ext (by change 0+j.val=j.val; omega)⟩
      · have hj := j.isLt
        simp only [List.sum_cons] at hj
        obtain ⟨⟨i,r⟩,eq⟩ := ih ⟨j.val-x,by omega⟩
        have e := congrArg Fin.val eq
        change (l.take i.val).sum+r.val=j.val-x at e
        refine ⟨⟨i.succ,r⟩,Fin.ext ?_⟩
        change x+(l.take i.val).sum+r.val=j.val
        omega

def starts (l : List ℕ) (hp : ∀ x ∈ l, 0 < x) (s N : ℕ) (h : s+l.sum ≤ N) :
    Fin l.length ↪ Fin N where
  toFun k := ⟨s+(l.take k.val).sum, by have := start_lt_sum l hp k.isLt; omega⟩
  inj' := by
    intro i j eq
    have e : s+(l.take i.val).sum = s+(l.take j.val).sum := congrArg Fin.val eq
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with a|a|a
    · have := start_strict l hp a j.isLt; omega
    · exact a
    · have := start_strict l hp a i.isLt; omega

theorem std_even (p b c e : List ℕ) (hb : ∀ x ∈ b, 0 < x) (he : ∀ x ∈ e, 0 < x)
    (hpar : (b.length+e.length)%2=0) : IsEven (stdRep p b c e) := by
  classical
  let N := L40EEQ.rk p b c e
  let B := starts b hb p.sum N (by dsimp [N,L40EEQ.rk]; omega)
  let E := starts e he (p.sum+b.sum+c.sum) N (by exact le_rfl)
  have dis : Disjoint (Finset.univ.map B) (Finset.univ.map E) := by
    apply Finset.disjoint_left.mpr
    intro j hj hk
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨k,_,eq⟩ := Finset.mem_map.mp hk
    have h := congrArg Fin.val eq
    change p.sum+b.sum+c.sum+(e.take k.val).sum = p.sum+(b.take i.val).sum at h
    have := start_lt_sum b hb i.isLt
    omega
  have eq : (Finset.univ.filter fun j => stdSign p b c e j = true) =
      (Finset.univ.map B) ∪ (Finset.univ.map E) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, stdSign, decide_eq_true_eq,
      Finset.mem_union, Finset.mem_map]
    constructor
    · rintro (⟨k,h⟩|⟨k,h⟩)
      · exact Or.inl ⟨k, Fin.ext h.symm⟩
      · exact Or.inr ⟨k, Fin.ext h.symm⟩
    · rintro (⟨k,h⟩|⟨k,h⟩)
      · exact Or.inl ⟨k,(congrArg Fin.val h).symm⟩
      · exact Or.inr ⟨k,(congrArg Fin.val h).symm⟩
  change (Finset.univ.filter fun j => stdSign p b c e j = true).card % 2 = 0
  rw [eq,Finset.card_union_of_disjoint dis]
  simpa using hpar

private theorem ref_position_ne {n v : ℕ} (hn : 4 ≤ n) (even : n%2=0) :
    ((3-(v:ℤ))%(n:ℤ)).toNat ≠ v := by
  intro eq
  have hpos : (0:ℤ) < n := by omega
  have hmod : (3-(v:ℤ))%(n:ℤ) = v := by
    have h := congrArg (fun k : ℕ => (k : ℤ)) eq
    simpa only [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')] using h
  have small : (v:ℤ) % n = v := (congrArg (fun z : ℤ => z%(n:ℤ)) hmod.symm).trans
    ((Int.emod_emod _ _).trans hmod)
  have hcong : 3-(v:ℤ) ≡ v [ZMOD (n:ℤ)] := hmod.trans small.symm
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hcong
  have half : (n:ℤ) = 2*(n/2:ℕ) := by omega
  rw [half,mul_assoc] at hk
  omega

private def blockJoin (m : ℕ) (L : List ℕ) :
    Fin m ⊕ Fin L.sum ≃ Fin (m::L).sum :=
  finSumFinEquiv.trans (finCongr List.sum_cons.symm)

private theorem block_left_val (m : ℕ) (L : List ℕ) (i : Fin m) :
    ((blockJoin m L) (.inl i)).val = i.val := rfl

private theorem block_right_val (m : ℕ) (L : List ℕ) (i : Fin L.sum) :
    ((blockJoin m L) (.inr i)).val = m+i.val := by
  change (finSumFinEquiv (Sum.inr i) : Fin (m+L.sum)).val = m+i.val
  rw [finSumFinEquiv_apply_right]
  rfl

private theorem block_action (m : ℕ) (L : List ℕ) (j : Fin m ⊕ Fin L.sum) :
    DNM7MS.blockPerm (m::L) (blockJoin m L j) =
      blockJoin m L ((Equiv.sumCongr (finRotate m) (DNM7MS.blockPerm L)) j) := by
  unfold DNM7MS.blockPerm blockJoin
  simp only [Equiv.trans_apply,Equiv.permCongr_apply,Equiv.symm_apply_apply]
  cases L <;> rfl

/-- The permutation advances the local coordinate of a block by one cyclic step. -/
theorem blockPerm_coordinate (pre post : List ℕ) (m : ℕ) (r : Fin m)
    (j : Fin (pre ++ m::post).sum) (hj : j.val = pre.sum + r.val) :
    (DNM7MS.blockPerm (pre ++ m::post) j).val = pre.sum + (finRotate m r).val := by
  induction pre with
  | nil =>
    have he : j = blockJoin m post (.inl r) := Fin.ext (by change j.val=r.val; simpa using hj)
    subst j
    change (DNM7MS.blockPerm (m::post) (blockJoin m post (.inl r))).val = 0+_
    rw [block_action, Nat.zero_add]
    rfl
  | cons a pre ih =>
    let L := pre ++ m::post
    let k : Fin L.sum := ⟨pre.sum+r.val,by
      have hr := r.isLt
      simp only [L,List.sum_append,List.sum_cons]
      omega⟩
    have he : j = blockJoin a L (.inr k) := by
      apply Fin.ext
      rw [block_right_val]
      simpa [k,Nat.add_assoc] using hj
    have h := congrArg Fin.val (block_action a L (.inr k))
    rw [he]
    change (DNM7MS.blockPerm (a::L) (blockJoin a L (.inr k))).val = _
    rw [h]
    change (blockJoin a L (.inr (DNM7MS.blockPerm L k))).val = _
    rw [block_right_val,ih k rfl]
    simp [Nat.add_assoc]

theorem stdPerm_coordinate (p b c e pre post : List ℕ) (m : ℕ)
    (split : rowLens p b c e = pre ++ m::post) (r : Fin m)
    (j : Fin (L40EEQ.rk p b c e)) (hj : j.val = pre.sum+r.val) :
    (stdPerm p b c e j).val = pre.sum+(finRotate m r).val := by
  have hsum : (rowLens p b c e).sum = L40EEQ.rk p b c e := by
    simp [rowLens,L40EEQ.rk,List.sum_append,Nat.add_assoc]
  let k := (finCongr hsum).symm j
  have hk : k.val = pre.sum+r.val := hj
  change ((finCongr hsum) (DNM7MS.blockPerm (rowLens p b c e) k)).val = _
  change (DNM7MS.blockPerm (rowLens p b c e) k).val = _
  have coord (L : List ℕ) (hs : L = pre ++ m::post) (k : Fin L.sum)
      (h : k.val = pre.sum+r.val) :
      (DNM7MS.blockPerm L k).val = pre.sum+(finRotate m r).val := by
    subst L
    exact blockPerm_coordinate pre post m r k h
  exact coord _ split k hk

/-- At even rank a fixed face for S contains only chords. -/
theorem fixed_chords (bij : BIJ) (polys : POLYS) (fz : FZD) (td : TRANSDIM)
    {n : ℕ} (hn : 4 ≤ n) (even : n%2=0) {w u : SPerm n} (hw : IsEven w)
    {f : Finset PE} (hf : f ⊆ polyElems n) (hc : IsCompat n f) (hu : IsEven u)
    (fixed : gImg n .S w (sigma n f u) = sigma n f u) :
    ∀ E ∈ f, isChord E = true := by
  classical
  have tr := ((td bij polys n hn .S w hw).2.2.1 f hf hc u hu).mp fixed
  intro E hE
  cases E with
  | P v L => rfl
  | D v c =>
    let d := PE.D v c
    have hd : Ref n .S d ∈ f := tr.1 ▸ Finset.mem_image_of_mem (Ref n .S) hE
    have hv := ref_position_ne (v := v) hn even
    have hcol := (DNM1Aux.d_mem.mp (hf hE)).2
    have hc' : c ≠ 1-c := by omega
    have ne : d ≠ Ref n .S d := by
      simpa [d,Ref,cen,swapCol,even,hc']
    have bad := (fz n hn d (hf hE) _ (hf hd) ne).mp (hc d hE _ hd ne)
    simp [d,Ref,cen,swapCol,even,polyCompat,hc',Ne.symm hv] at bad
    exact (hv bad.symm).elim

inductive Family where
  | po | no | pe | ne
  deriving DecidableEq

instance : Fintype Family where
  elems := {.po,.no,.pe,.ne}
  complete t := by cases t <;> simp

namespace Family

def lengths (p b c e : List ℕ) : Family → List ℕ
  | po => p | no => b | pe => c | ne => e

def before (p b c : List ℕ) : Family → List ℕ
  | po => [] | no => p | pe => p++b | ne => p++b++c

def after (b c e : List ℕ) : Family → List ℕ
  | po => b++c++e | no => c++e | pe => e | ne => []

def negative : Family → Bool
  | no | ne => true
  | _ => false

variable (p b c e : List ℕ)

private theorem split_row (t : Family) :
    rowLens p b c e = before p b c t ++ lengths p b c e t ++ after b c e t := by
  cases t <;> simp [rowLens,before,lengths,after,List.append_assoc]

private theorem end_bound (t : Family) :
    (before p b c t).sum + (lengths p b c e t).sum ≤ L40EEQ.rk p b c e := by
  cases t <;> simp [before,lengths,L40EEQ.rk,List.sum_append] <;> omega

def coord (t : Family) (k : Fin (lengths p b c e t).length)
    (r : Fin ((lengths p b c e t).get k)) : Fin (L40EEQ.rk p b c e) :=
  ⟨(before p b c t).sum+(address _ k r).val,by
    have := (address _ k r).isLt
    have := end_bound p b c e t
    omega⟩

theorem rotate_coord (t : Family) (k : Fin (lengths p b c e t).length)
    (r : Fin ((lengths p b c e t).get k)) :
    stdPerm p b c e (coord p b c e t k r) = coord p b c e t k (finRotate _ r) := by
  let l := lengths p b c e t
  let pre := before p b c t ++ l.take k.val
  let post := l.drop (k.val+1) ++ after b c e t
  have split : rowLens p b c e = pre ++ l.get k :: post := by
    calc
      _ = before p b c t ++ l ++ after b c e t := split_row p b c e t
      _ = _ := by
        have hs := congrArg (fun T : List ℕ => before p b c t ++ T ++ after b c e t) (split_blocks l k)
        simpa only [pre,post,List.append_assoc,List.cons_append] using hs
  apply Fin.ext
  have h := stdPerm_coordinate p b c e pre post (l.get k) split r (coord p b c e t k r)
    (by simp [coord,address,pre,l,List.sum_append,Nat.add_assoc])
  simpa [coord,address,pre,l,List.sum_append,Nat.add_assoc] using h

private theorem addr_bounds (t : Family) (k : Fin (lengths p b c e t).length)
    (r : Fin ((lengths p b c e t).get k)) :
    (before p b c t).sum ≤ (coord p b c e t k r).val ∧
      (coord p b c e t k r).val < (before p b c t).sum+(lengths p b c e t).sum := by
  have h := (address _ k r).isLt
  change _ ≤ (before p b c t).sum+_ ∧ (before p b c t).sum+_ < _
  omega

private theorem addr_start (l : List ℕ) (hp : ∀ x ∈ l, 0 < x)
    (k : Fin l.length) (r : Fin (l.get k)) :
    (∃ j : Fin l.length, (address l k r).val = (l.take j.val).sum) ↔ r.val=0 := by
  constructor
  · rintro ⟨j,eq⟩
    let z : Fin (l.get j) := ⟨0,hp _ (List.get_mem _ _)⟩
    have same : address l k r = address l j z := Fin.ext (by simpa [address,z] using eq)
    have pair : (⟨k,r⟩ : (i : Fin l.length) × Fin (l.get i)) = ⟨j,z⟩ :=
      (address_bijective l).1 same
    exact congrArg (fun q : (i : Fin l.length) × Fin (l.get i) => q.2.val) pair
  · intro eq
    exact ⟨k,by simp [address,eq]⟩

theorem sign_coord (hb : ∀ x ∈ b, 0 < x) (he : ∀ x ∈ e, 0 < x)
    (t : Family) (k : Fin (lengths p b c e t).length) (r : Fin ((lengths p b c e t).get k)) :
    stdSign p b c e (coord p b c e t k r) = (t.negative && decide (r.val=0)) := by
  apply MSQAux.bool_ext
  simp only [stdSign,decide_eq_true_eq,Bool.and_eq_true]
  have bd := addr_bounds p b c e t k r
  have bstart (i : Fin b.length) := start_lt_sum b hb i.isLt
  have estart (i : Fin e.length) := start_lt_sum e he i.isLt
  cases t with
  | po =>
    simp only [before,lengths,List.sum_nil,zero_add] at bd
    simp only [negative,Bool.false_eq_true,false_and,iff_false]
    rintro (⟨i,hi⟩|⟨i,hi⟩) <;> omega
  | pe =>
    simp only [before,lengths,List.sum_append] at bd
    simp only [negative,Bool.false_eq_true,false_and,iff_false]
    rintro (⟨i,hi⟩|⟨i,hi⟩)
    · have := bstart i; omega
    · omega
  | no =>
    simp only [before,lengths] at bd
    simp only [negative,true_and]
    constructor
    · rintro (⟨i,hi⟩|⟨i,hi⟩)
      · apply (addr_start b hb k r).mp
        exact ⟨i,Nat.add_left_cancel hi⟩
      · omega
    · intro hz
      obtain ⟨i,hi⟩ := (addr_start b hb k r).mpr hz
      exact Or.inl ⟨i,congrArg (p.sum+·) hi⟩
  | ne =>
    simp only [before,lengths,List.sum_append] at bd
    simp only [negative,true_and]
    have pos : (before p b c .ne).sum = p.sum+b.sum+c.sum := by simp [before,List.sum_append,Nat.add_assoc]
    constructor
    · rintro (⟨i,hi⟩|⟨i,hi⟩)
      · have := bstart i; omega
      · apply (addr_start e he k r).mp
        exact ⟨i,Nat.add_left_cancel (by simpa only [coord,pos,lengths] using hi :
          (p.sum+b.sum+c.sum)+(address e k r).val = _ )⟩
    · intro hz
      obtain ⟨i,hi⟩ := (addr_start e he k r).mpr hz
      exact Or.inr ⟨i,by simpa only [coord,pos,lengths] using congrArg ((p.sum+b.sum+c.sum)+·) hi⟩

abbrev Slot := (t : Family) × (k : Fin (lengths p b c e t).length) × Fin ((lengths p b c e t).get k)

def index (s : Slot p b c e) : Fin (L40EEQ.rk p b c e) := coord p b c e s.1 s.2.1 s.2.2

private theorem index_bijective : Function.Bijective (index p b c e) := by
  constructor
  · rintro ⟨t,i,r⟩ ⟨u,j,s⟩ eq
    have h : (coord p b c e t i r).val = (coord p b c e u j s).val := congrArg Fin.val eq
    have lt := addr_bounds p b c e t i r
    have lu := addr_bounds p b c e u j s
    have same : t = u := by
      cases t <;> cases u <;> first | rfl | (simp only [before,lengths,List.sum_append,List.sum_nil,zero_add] at lt lu; omega)
    subst u
    have ea : address _ i r = address _ j s := Fin.ext (Nat.add_left_cancel h)
    have es : (⟨i,r⟩ : (k : Fin (lengths p b c e t).length) × Fin ((lengths p b c e t).get k)) = ⟨j,s⟩ :=
      (address_bijective _).1 ea
    exact congrArg (Sigma.mk t) es
  · intro j
    have locate (t : Family) (left : (before p b c t).sum ≤ j.val)
        (right : j.val < (before p b c t).sum+(lengths p b c e t).sum) :
        ∃ s, index p b c e s = j := by
      let a : Fin (lengths p b c e t).sum := ⟨j.val-(before p b c t).sum,by omega⟩
      obtain ⟨⟨k,r⟩,ha⟩ := (address_bijective _).2 a
      refine ⟨⟨t,k,r⟩,Fin.ext ?_⟩
      have av : (address _ k r).val = j.val-(before p b c t).sum := congrArg Fin.val ha
      change (before p b c t).sum+(address _ k r).val=j.val
      omega
    have hj := j.isLt
    simp only [L40EEQ.rk] at hj
    by_cases a : j.val < p.sum
    · apply locate .po <;> simp [before,lengths, *]
    by_cases b' : j.val < p.sum+b.sum
    · apply locate .no <;> simp only [before,lengths] <;> omega
    by_cases c' : j.val < p.sum+b.sum+c.sum
    · apply locate .pe <;> simp only [before,lengths,List.sum_append] <;> omega
    apply locate .ne <;> simp only [before,lengths,List.sum_append] <;> omega

noncomputable def coordinates : Slot p b c e ≃ Fin (L40EEQ.rk p b c e) :=
  Equiv.ofBijective _ (index_bijective p b c e)

end Family

/-- The two signs acting on a coordinate and their iterates along a block. -/
def twist (anti : Bool) (k : ℕ) (z : ℤ) : ℤ :=
  if anti && decide (k%2=1) then -z else z

private theorem twist_succ (anti : Bool) (k : ℕ) (z : ℤ) :
    twist anti (k+1) z = if anti then -(twist anti k z) else twist anti k z := by
  cases anti <;> simp [twist] <;> split_ifs <;> omega

/-- The return sign at the seam and the parity of the block decide which
eigenlabels can be nonzero. The label everywhere is read from its first entry. -/
theorem block_eigen_iff (m : ℕ) (neg anti : Bool) (x : Fin (m+1) → ℤ) :
    ((∀ i : Fin m, x i.succ = if anti then -x i.castSucc else x i.castSucc) ∧
      (if neg then -x 0 else x 0) =
        (if anti then -x (Fin.last m) else x (Fin.last m))) ↔
      (∀ r : Fin (m+1), x r = twist anti r.val (x 0)) ∧
        ((neg = (anti && decide ((m+1)%2=1))) ∨ x 0 = 0) := by
  constructor
  · rintro ⟨step,seam⟩
    have all (r : Fin (m+1)) : x r = twist anti r.val (x 0) := by
      induction r using Fin.induction with
      | zero => simp [twist]
      | succ i ih =>
        change x i.succ = twist anti (i.val+1) (x 0)
        rw [twist_succ,step,ih]
        rfl
    refine ⟨all,?_⟩
    rw [all (Fin.last m)] at seam
    cases anti <;> cases neg <;> simp [twist] at seam ⊢ <;> (try split_ifs at seam) <;> omega
  · rintro ⟨all,ok⟩
    constructor
    · intro i
      rw [all i.succ,all i.castSucc]
      exact twist_succ anti i.val (x 0)
    · rw [all (Fin.last m)]
      cases anti <;> cases neg <;> simp [twist] at ok ⊢ <;> (try split_ifs) <;> omega

theorem spAct_at_image {n : ℕ} (w : SPerm n) (x : Vec n) (i : Fin n) :
    spAct w x (w.1 i) = if w.2 (w.1 i) then -x i else x i := by
  cases h : w.2 (w.1 i) <;> simp [spAct,h]

private theorem rot_succ (m : ℕ) (i : Fin m) :
    finRotate (m+1) i.castSucc = i.succ := by
  first
  | exact finRotate_of_lt i.isLt
  | exact finRotate_of_lt i.castSucc i.isLt
  | exact finRotate_of_lt (i := i.castSucc) i.isLt
  | apply Fin.ext
    simp [finRotate_apply,Fin.val_add,Fin.val_one,Fin.val_castSucc,Fin.val_succ]
    all_goals have h := i.isLt; omega

private theorem rotate_eigen_iff (m : ℕ) (neg anti : Bool) (x : Fin (m+1) → ℤ) :
    (∀ r : Fin (m+1), (if neg && decide ((finRotate (m+1) r).val = 0) then -x r else x r)
        = if anti then -x (finRotate _ r) else x (finRotate _ r)) ↔
      (∀ r : Fin (m+1), x r = twist anti r.val (x 0)) ∧
        (neg = (anti && decide ((m+1)%2=1)) ∨ x 0 = 0) := by
  rw [← block_eigen_iff]
  constructor
  · intro h
    constructor
    · intro i
      have a := h i.castSucc
      rw [rot_succ] at a
      cases anti <;> simp_all <;> omega
    · have a := h (Fin.last m)
      rw [finRotate_last] at a
      cases anti <;> cases neg <;> simp at a ⊢ <;> omega
  · rintro ⟨step,seam⟩ r
    refine Fin.lastCases ?_ (fun i => ?_) r
    ·
      rw [finRotate_last]
      cases anti <;> cases neg <;> simp at seam ⊢ <;> omega
    ·
      rw [rot_succ]
      have h := step i
      cases anti <;> simp at h ⊢ <;> omega

def labelVal : Option Bool → ℤ
  | none => 0 | some false => -1 | some true => 1

def readVal (x : ℤ) : Option Bool := if x = 0 then none else some (decide (0 < x))

private theorem read_label (q : Option Bool) : readVal (labelVal q) = q := by
  rcases q with _|(_|_) <;> decide

private theorem label_read (x : ℤ) (hx : x = 0 ∨ x = 1 ∨ x = -1) :
    labelVal (readVal x) = x := by
  rcases hx with rfl|rfl|rfl <;> decide

def Signed {n : ℕ} (x : Vec n) : Prop := ∀ j, x j = 0 ∨ x j = 1 ∨ x j = -1

section Eigen

open Family
variable (p b c e : List ℕ)
local notation "rowRank" => L40EEQ.rk p b c e
local notation "W" => stdRep p b c e
local notation "Lens" => Family.lengths p b c e
local notation "ix" => Family.coord p b c e

private theorem eigen_coordinates (hb : ∀ x ∈ b, 0 < x) (he : ∀ x ∈ e, 0 < x)
    (anti : Bool) (x : Vec rowRank) :
    spAct W x = (if anti then -x else x) ↔
      ∀ (t : Family) (k : Fin (Lens t).length) (r : Fin ((Lens t).get k)),
        let r' := finRotate ((Lens t).get k) r
        (if t.negative && decide (r'.val=0) then -x (ix t k r) else x (ix t k r)) =
          if anti then -x (ix t k r') else x (ix t k r') := by
  have eq (t : Family) (k : Fin (Lens t).length) (r : Fin ((Lens t).get k)) :
      spAct W x (ix t k (finRotate _ r)) =
        if t.negative && decide ((finRotate _ r).val=0) then -x (ix t k r) else x (ix t k r) := by
    have h := spAct_at_image W x (ix t k r)
    change spAct W x (stdPerm p b c e _) = if stdSign p b c e (stdPerm p b c e _) then _ else _ at h
    rwa [Family.rotate_coord,Family.sign_coord p b c e hb he] at h
  constructor
  · intro h t k r
    dsimp only
    rw [← eq,h]
    cases anti <;> rfl
  · intro h
    funext j
    obtain ⟨⟨t,k,r⟩,rfl⟩ := (Family.coordinates p b c e).surjective j
    change spAct W x (ix t k r) = _
    have a := h t k ((finRotate _).symm r)
    have e' := eq t k ((finRotate _).symm r)
    simp only [Equiv.apply_symm_apply] at a e'
    cases anti <;> exact e'.trans a

private theorem all_lengths_pos (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1)
    (hc : ∀ x ∈ c, x%2=0 ∧ 0<x) (he : ∀ x ∈ e, x%2=0 ∧ 0<x) :
    ∀ (t : Family) (k : Fin (Lens t).length), 0 < (Lens t).get k := by
  intro t k
  cases t with
  | po => have h := hp _ (List.get_mem p k); dsimp [Family.lengths] at *; omega
  | no => have h := hb _ (List.get_mem b k); dsimp [Family.lengths] at *; omega
  | pe => exact (hc _ (List.get_mem c k)).2
  | ne => exact (he _ (List.get_mem e k)).2

private theorem cyclic_dictionary {m : ℕ} (hm : 0<m) (neg anti : Bool) (x : Fin m → ℤ) :
    (∀ r, (if neg && decide ((finRotate m r).val=0) then -x r else x r)
        = if anti then -x (finRotate m r) else x (finRotate m r)) ↔
      (∀ r, x r = twist anti r.val (x ⟨0,hm⟩)) ∧
        (neg = (anti && decide (m%2=1)) ∨ x ⟨0,hm⟩ = 0) := by
  cases m with
  | zero => omega
  | succ m => exact rotate_eigen_iff m neg anti x

private theorem eigen_dictionary (hb : ∀ x ∈ b, 0 < x) (he : ∀ x ∈ e, 0 < x)
    (pos : ∀ (t : Family) (k : Fin (Lens t).length), 0 < (Lens t).get k)
    (anti : Bool) (x : Vec rowRank) :
    spAct W x = (if anti then -x else x) ↔
      ∀ (t : Family) (k : Fin (Lens t).length), let seed := x (ix t k ⟨0,pos t k⟩)
        (∀ r, x (ix t k r) = twist anti r.val seed) ∧
          (t.negative = (anti && decide (((Lens t).get k)%2=1)) ∨ seed=0) := by
  rw [eigen_coordinates p b c e hb he]
  constructor
  · intro h t k
    exact (cyclic_dictionary (pos t k) t.negative anti (fun r => x (ix t k r))).mp (h t k)
  · intro h t k
    exact (cyclic_dictionary (pos t k) t.negative anti (fun r => x (ix t k r))).mpr (h t k)

abbrev CutLab (anti : Bool) :=
  (Fin (if anti then b else p).length → Option Bool) × (Fin c.length → Option Bool)

def seedLab : (anti : Bool) → CutLab p b c anti → (t : Family) → Fin (Lens t).length → Option Bool
  | false, A, .po => A.1
  | true, A, .no => A.1
  | _, A, .pe => A.2
  | _, _, _ => fun _ => none

noncomputable def cutVec (anti : Bool) (A : CutLab p b c anti) (j : Fin rowRank) : ℤ :=
  let s := (Family.coordinates p b c e).symm j
  twist anti s.2.2.val (labelVal (seedLab p b c e anti A s.1 s.2.1))

private theorem cutVec_at (anti : Bool) (A : CutLab p b c anti) (t : Family)
    (k : Fin (Lens t).length) (r : Fin ((Lens t).get k)) :
    cutVec p b c e anti A (ix t k r) = twist anti r.val (labelVal (seedLab p b c e anti A t k)) := by
  let s : Family.Slot p b c e := ⟨t,k,r⟩
  have h : (Family.coordinates p b c e).symm (ix t k r) = s := (Family.coordinates p b c e).symm_apply_apply s
  exact congrArg (fun q : Family.Slot p b c e =>
    twist anti q.2.2.val (labelVal (seedLab p b c e anti A q.1 q.2.1))) h

private theorem cutVec_signed (anti : Bool) (A : CutLab p b c anti) :
    Signed (cutVec p b c e anti A) := by
  intro j
  obtain ⟨⟨t,k,r⟩,rfl⟩ := (Family.coordinates p b c e).surjective j
  change cutVec p b c e anti A (ix t k r) = 0 ∨
    cutVec p b c e anti A (ix t k r) = 1 ∨ cutVec p b c e anti A (ix t k r) = -1
  rw [cutVec_at]
  rcases seedLab p b c e anti A t k with _|(_|_) <;>
    unfold twist <;> split <;> decide

variable (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1)
  (hc : ∀ x ∈ c, x%2=0 ∧ 0<x) (he : ∀ x ∈ e, x%2=0 ∧ 0<x)

include hp hb hc in
private theorem seed_seam (anti : Bool) (A : CutLab p b c anti) (t : Family) (k : Fin (Lens t).length) :
    t.negative = (anti && decide (((Lens t).get k)%2=1)) ∨ labelVal (seedLab p b c e anti A t k)=0 := by
  cases t with
  | po =>
    cases anti
    · exact Or.inl rfl
    · exact Or.inr rfl
  | no =>
    cases anti
    · exact Or.inr rfl
    · apply Or.inl
      change true=(true && decide (b.get k%2=1))
      simp [hb _ (List.get_mem b k)]
  | pe =>
    cases anti
    · exact Or.inl rfl
    · apply Or.inl
      change false=(true && decide (c.get k%2=1))
      simp [(hc _ (List.get_mem c k)).1]
  | ne => cases anti <;> exact Or.inr rfl

include hp hb hc he in
theorem cutVec_eigen (anti : Bool) (A : CutLab p b c anti) :
    spAct W (cutVec p b c e anti A) =
      if anti then -(cutVec p b c e anti A) else cutVec p b c e anti A := by
  have pos := all_lengths_pos p b c e hp hb hc he
  apply (eigen_dictionary p b c e (fun x hx => by have := hb x hx; omega)
    (fun x hx => (he x hx).2) pos anti _).mpr
  intro t k
  dsimp only
  have z : twist anti 0 (labelVal (seedLab p b c e anti A t k)) = labelVal (seedLab p b c e anti A t k) := by
    simp [twist]
  simp only [cutVec_at,Fin.val_mk,z]
  exact ⟨fun _ => trivial,seed_seam p b c e hp hb hc anti A t k⟩

def readLab (pos : ∀ (t : Family) (k : Fin (Lens t).length), 0 < (Lens t).get k)
    (x : Vec rowRank) : (anti : Bool) → CutLab p b c anti
  | false => (fun k => readVal (x (ix .po k ⟨0,pos .po k⟩)),
      fun k => readVal (x (ix .pe k ⟨0,pos .pe k⟩)))
  | true => (fun k => readVal (x (ix .no k ⟨0,pos .no k⟩)),
      fun k => readVal (x (ix .pe k ⟨0,pos .pe k⟩)))

private theorem read_cut (pos : ∀ (t : Family) (k : Fin (Lens t).length), 0 < (Lens t).get k)
    (anti : Bool) (A : CutLab p b c anti) :
    readLab p b c e pos (cutVec p b c e anti A) anti = A := by
  have read (a : Bool) (B : CutLab p b c a) (t : Family) (k : Fin (Lens t).length) :
      readVal (cutVec p b c e a B (ix t k ⟨0,pos t k⟩)) = seedLab p b c e a B t k := by
    rw [cutVec_at]
    simpa only [twist,Fin.val_mk,Nat.zero_mod, Nat.zero_ne_one, decide_false,
      Bool.and_false, Bool.false_eq_true, if_false] using read_label (seedLab p b c e a B t k)
  cases anti <;> apply Prod.ext <;> funext k
  · exact read false A .po k
  · exact read false A .pe k
  · exact read true A .no k
  · exact read true A .pe k

include hp hb hc he in
noncomputable def cutEquiv (anti : Bool) : CutLab p b c anti ≃
    {x : Vec rowRank // Signed x ∧ spAct W x = (if anti then -x else x)} := by
  let pos := all_lengths_pos p b c e hp hb hc he
  refine {
    toFun := fun A => ⟨cutVec p b c e anti A,cutVec_signed p b c e anti A,
      cutVec_eigen p b c e hp hb hc he anti A⟩
    invFun := fun x => readLab p b c e pos x.val anti
    left_inv := read_cut p b c e pos anti
    right_inv := ?_ }
  rintro ⟨x,hx,eq⟩
  apply Subtype.ext
  funext j
  obtain ⟨⟨t,k,r⟩,rfl⟩ := (Family.coordinates p b c e).surjective j
  change cutVec p b c e anti _ (ix t k r) = x (ix t k r)
  have info := (eigen_dictionary p b c e (fun x hx => by have := hb x hx; omega)
    (fun x hx => (he x hx).2) pos anti x).mp eq t k
  rw [cutVec_at,info.1 r]
  congr 1
  have seam := info.2
  have shape := label_read _ (hx (ix t k ⟨0,pos t k⟩))
  clear info
  cases t with
  | po =>
    cases anti
    · exact shape
    · have h := hp _ (List.get_mem p k)
      change (false = (true && decide (p.get k % 2 = 1)) ∨ _) at seam
      exact (seam.resolve_left (by simp [h])).symm
  | no =>
    cases anti
    · exact (seam.resolve_left (by change true ≠ false; decide)).symm
    · exact shape
  | pe => cases anti <;> exact shape
  | ne =>
    cases anti
    · exact (seam.resolve_left (by change true ≠ false; decide)).symm
    · have h := (he _ (List.get_mem e k)).1
      change (true = (true && decide (e.get k % 2 = 1)) ∨ _) at seam
      exact (seam.resolve_left (by simp [h])).symm

private theorem family_sum (F : Family → ℕ) :
    (∑ t, F t) = F .po + F .no + F .pe + F .ne := by
  have all : (Finset.univ : Finset Family) = {.po,.no,.pe,.ne} := by decide
  rw [all]
  simp [Nat.add_assoc]

private theorem slot_count (f : Fin rowRank → Prop) [DecidablePred f] :
    (Finset.univ.filter f).card =
      ∑ t : Family, ∑ k : Fin (Lens t).length, ∑ r : Fin ((Lens t).get k),
        if f (ix t k r) then 1 else 0 := by
  classical
  calc
    _ = ∑ j : Fin rowRank, if f j then 1 else 0 := by
      rw [← Finset.sum_filter]; simp
    _ = ∑ s : Family.Slot p b c e, (if f ((Family.coordinates p b c e) s) then 1 else 0) :=
      ((Family.coordinates p b c e).sum_comp (fun j => if f j then (1:ℕ) else 0)).symm
    _ = _ := by simp only [Family.Slot,Fintype.sum_sigma]; rfl

private theorem twist_zero (anti : Bool) (k : ℕ) (q : Option Bool) :
    twist anti k (labelVal q) = 0 ↔ q = none := by
  rcases q with _|(_|_) <;> simp [twist,labelVal] <;> split_ifs <;> decide

private theorem cut_count_block (anti : Bool) (A : CutLab p b c anti)
    (t : Family) (k : Fin (Lens t).length) :
    (∑ r : Fin ((Lens t).get k), if cutVec p b c e anti A (ix t k r) ≠ 0 then (1:ℕ) else 0) =
    if (seedLab p b c e anti A t k).isSome then (Lens t).get k else 0 := by
  have h (r : Fin ((Lens t).get k)) :
      cutVec p b c e anti A (ix t k r) = 0 ↔ seedLab p b c e anti A t k = none := by
    rw [cutVec_at,twist_zero]
  cases hs : seedLab p b c e anti A t k with
  | none =>
    have hz (r : Fin ((Lens t).get k)) := (h r).mpr hs
    simp [hz]
  | some val =>
    have nz (r : Fin ((Lens t).get k)) : cutVec p b c e anti A (ix t k r) ≠ 0 := by
      intro z
      have zz := (h r).mp z
      rw [hs] at zz
      contradiction
    simp [nz]

private theorem cut_count_families (anti : Bool) (A : CutLab p b c anti) :
    (∑ t : Family, L40MS.lsize (Lens t) (seedLab p b c e anti A t)) =
      L40MS.lsize (if anti then b else p) A.1 + L40MS.lsize c A.2 := by
  have empty (xs : List ℕ) : L40MS.lsize xs (fun _ => none) = 0 := by simp [L40MS.lsize]
  rw [family_sum]
  cases anti
  · change L40MS.lsize p A.1 + L40MS.lsize b (fun _ => none) +
      L40MS.lsize c A.2 + L40MS.lsize e (fun _ => none) = _
    rw [empty b,empty e,add_zero,add_zero]
    rfl
  · change L40MS.lsize p (fun _ => none) + L40MS.lsize b A.1 +
      L40MS.lsize c A.2 + L40MS.lsize e (fun _ => none) = _
    rw [empty p,empty e,zero_add,add_zero]
    rfl

theorem cutVec_count (anti : Bool) (A : CutLab p b c anti) :
    (Finset.univ.filter fun j => cutVec p b c e anti A j ≠ 0).card =
      L40MS.lsize (if anti then b else p) A.1 + L40MS.lsize c A.2 := by
  calc
    _ = ∑ t : Family, ∑ k : Fin (Lens t).length, ∑ r : Fin ((Lens t).get k),
        if cutVec p b c e anti A (ix t k r) ≠ 0 then (1:ℕ) else 0 :=
      slot_count p b c e (fun j => cutVec p b c e anti A j ≠ 0)
    _ = ∑ t : Family, L40MS.lsize (Lens t) (seedLab p b c e anti A t) := by
      apply Finset.sum_congr rfl
      intro t _
      exact Finset.sum_congr rfl (fun k _ => cut_count_block p b c e anti A t k)
    _ = _ := cut_count_families p b c e anti A

private theorem zero_of_support (anti : Bool) (A : CutLab p b c anti) (t : Family)
    (k : Fin (Lens t).length) (r : Fin ((Lens t).get k)) :
    cutVec p b c e anti A (ix t k r) = 0 ↔ seedLab p b c e anti A t k = none := by
  rw [cutVec_at,twist_zero]

private theorem cut_inclusion
    (pos : ∀ (t : Family) (k : Fin (Lens t).length), 0 < (Lens t).get k)
    (anti : Bool) (A B : CutLab p b c anti) :
    lsub (cutVec p b c e anti A) (cutVec p b c e anti B) ↔
      L40MS.incl A.1 B.1 = true ∧ L40MS.incl A.2 B.2 = true := by
  have localSub : lsub (cutVec p b c e anti A) (cutVec p b c e anti B) ↔
      ∀ (t : Family) (k : Fin (Lens t).length),
        seedLab p b c e anti A t k = none ∨ seedLab p b c e anti A t k = seedLab p b c e anti B t k := by
    constructor
    · intro h t k
      by_cases hz : seedLab p b c e anti A t k = none
      · exact Or.inl hz
      · have v := h (ix t k ⟨0,pos t k⟩) (mt (zero_of_support p b c e anti A t k _).mp hz)
        simp only [cutVec_at,twist,Fin.val_mk] at v
        apply Or.inr
        have eq := congrArg readVal v.symm
        simpa [read_label] using eq
    · intro h j hn
      obtain ⟨⟨t,k,r⟩,rfl⟩ := (Family.coordinates p b c e).surjective j
      rcases h t k with nul|eq
      · exact (hn ((zero_of_support p b c e anti A t k r).mpr nul)).elim
      · change cutVec p b c e anti B (ix t k r) = cutVec p b c e anti A (ix t k r)
        rw [cutVec_at,cutVec_at,eq]
  rw [localSub]
  simp only [L40MS.incl,decide_eq_true_eq]
  constructor
  · intro all
    cases anti
    · exact ⟨all .po,all .pe⟩
    · exact ⟨all .no,all .pe⟩
  · rintro ⟨a,b'⟩ t k
    cases anti <;> cases t <;> first | exact a k | exact b' k | exact Or.inl rfl

end Eigen

private theorem spAct_add {n : ℕ} (w : SPerm n) (x y : Vec n) :
    spAct w (x+y) = spAct w x + spAct w y := by
  funext i
  simp [spAct,mul_add]

private theorem spAct_sub {n : ℕ} (w : SPerm n) (x y : Vec n) :
    spAct w (x-y) = spAct w x - spAct w y := by
  funext i
  simp [spAct,mul_sub]

/-- For a cap, the sum and difference of the labels of the two chords
recover the stable orientation and antistable half on the same support. -/
theorem cap_labels {n : ℕ} (w : SPerm n) (x : Vec n)
    (fix : spAct w (spAct w x) = x)
    (dis : ∀ i, x i = 0 ∨ spAct w x i = 0) :
    let y := spAct w x
    spAct w (x+y) = x+y ∧ spAct w (x-y) = -(x-y) ∧
      (∀ i, (x+y) i = 0 ↔ (x-y) i = 0) ∧
      ∀ i, x i = ((x+y) i+(x-y) i)/2 := by
  dsimp only
  refine ⟨by rw [spAct_add,fix,add_comm],by rw [spAct_sub,fix,neg_sub],?_,?_⟩
  · intro i
    rcases dis i with h|h <;> simp [h]
  · intro i
    simp only [Pi.add_apply,Pi.sub_apply]
    omega

section CapDictionary

open Family
variable (p b c e : List ℕ)
local notation "rowRank" => L40EEQ.rk p b c e
local notation "W" => stdRep p b c e
local notation "Lens" => Family.lengths p b c e
local notation "ix" => Family.coord p b c e
local notation "Items" => Fin c.length → Option (Bool × Bool)

def itemCut (anti : Bool) (I : Items) : CutLab p b c anti :=
  (fun _ => none,fun k => (I k).map (if anti then Prod.snd else Prod.fst))

private abbrev itemPart (anti : Bool) (I : Items) := cutVec p b c e anti (itemCut p b c anti I)

noncomputable def capVec (I : Items) : Vec rowRank := fun j =>
  (itemPart p b c e false I j + itemPart p b c e true I j)/2

private theorem itemPart_shape (I : Items) (j : Fin rowRank) :
    (itemPart p b c e false I j=0 ∧ itemPart p b c e true I j=0) ∨
      ((itemPart p b c e false I j=1 ∨ itemPart p b c e false I j= -1) ∧
       (itemPart p b c e true I j=1 ∨ itemPart p b c e true I j= -1)) := by
  obtain ⟨⟨t,k,r⟩,rfl⟩ := (Family.coordinates p b c e).surjective j
  have loc : (Family.coordinates p b c e) ⟨t,k,r⟩ = ix t k r := rfl
  change (cutVec p b c e false _ (ix t k r)=0 ∧ cutVec p b c e true _ (ix t k r)=0) ∨ _
  simp only [loc,itemPart,cutVec_at]
  have aux (q : Option (Bool × Bool)) :
      (twist false r.val (labelVal (q.map Prod.fst))=0 ∧ twist true r.val (labelVal (q.map Prod.snd))=0) ∨
      ((twist false r.val (labelVal (q.map Prod.fst))=1 ∨ twist false r.val (labelVal (q.map Prod.fst))= -1) ∧
       (twist true r.val (labelVal (q.map Prod.snd))=1 ∨ twist true r.val (labelVal (q.map Prod.snd))= -1)) := by
    rcases q with _|⟨(_|_),(_|_)⟩ <;> simp [twist,labelVal] <;> omega
  cases t with
  | po | no | ne =>
    apply Or.inl
    change twist false r.val 0=0 ∧ twist true r.val 0=0
    simp [twist]
  | pe => exact aux (I k)

private theorem cap_double (I : Items) (j : Fin rowRank) :
    2*capVec p b c e I j = itemPart p b c e false I j + itemPart p b c e true I j := by
  have shape := itemPart_shape p b c e I j
  dsimp only [capVec]
  omega

variable (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1)
  (hc : ∀ x ∈ c, x%2=0 ∧ 0<x) (he : ∀ x ∈ e, x%2=0 ∧ 0<x)

include hp hb hc he in
private theorem cap_moved (I : Items) (j : Fin rowRank) :
    2*spAct W (capVec p b c e I) j = itemPart p b c e false I j - itemPart p b c e true I j := by
  have a := congrFun (cutVec_eigen p b c e hp hb hc he false (itemCut p b c false I)) j
  have b' := congrFun (cutVec_eigen p b c e hp hb hc he true (itemCut p b c true I)) j
  have cd := cap_double p b c e I (W.1.symm j)
  change (if W.2 j then (-1:ℤ) else 1)*itemPart p b c e false I (W.1.symm j) = itemPart p b c e false I j at a
  change (if W.2 j then (-1:ℤ) else 1)*itemPart p b c e true I (W.1.symm j) = -itemPart p b c e true I j at b'
  simp only [spAct]
  cases h : W.2 j <;> simp [h] at a b' ⊢ <;> omega

include hp hb hc he in
theorem cap_parts (I : Items) :
    let x := capVec p b c e I
    x + spAct W x = itemPart p b c e false I ∧ x - spAct W x = itemPart p b c e true I := by
  dsimp only
  constructor <;> funext j <;> have h := cap_double p b c e I j <;>
    have a := cap_moved p b c e hp hb hc he I j <;>
    simp only [Pi.add_apply,Pi.sub_apply] <;> omega

include hp hb hc he in
theorem cap_valid (I : Items) :
    let x := capVec p b c e I
    Signed x ∧ spAct W (spAct W x) = x ∧ ∀ j, x j = 0 ∨ spAct W x j = 0 := by
  dsimp only
  have classify (j : Fin rowRank) :
      (capVec p b c e I j=0 ∨ capVec p b c e I j=1 ∨ capVec p b c e I j= -1) ∧
      (capVec p b c e I j=0 ∨ spAct W (capVec p b c e I) j=0) := by
    have h := itemPart_shape p b c e I j
    have cd := cap_double p b c e I j
    have cm := cap_moved p b c e hp hb hc he I j
    omega
  refine ⟨fun j => (classify j).1,?_,fun j => (classify j).2⟩
  have parts := cap_parts p b c e hp hb hc he I
  have h := cutVec_eigen p b c e hp hb hc he false (itemCut p b c false I)
  change spAct W (itemPart p b c e false I) = itemPart p b c e false I at h
  rw [← parts.1,spAct_add] at h
  funext j
  have h' := congrFun h j
  simp only [Pi.add_apply] at h'
  omega

private theorem signed_moved (w : SPerm rowRank) {x : Vec rowRank} (hx : Signed x) : Signed (spAct w x) := by
  intro j
  have h := hx (w.1.symm j)
  cases s : w.2 j <;> simp [spAct,s] <;> omega

include hp hb hc he in
theorem capVec_surjective (x : Vec rowRank) (hx : Signed x) (fix : spAct W (spAct W x) = x)
    (dis : ∀ j, x j=0 ∨ spAct W x j=0) : ∃ I : Items, capVec p b c e I = x := by
  let y := spAct W x
  have hy : Signed y := signed_moved p b c e W hx
  obtain ⟨ast,bst,supp,recover⟩ := cap_labels W x fix dis
  have shapes (j : Fin rowRank) :
      ((x+y) j=0 ∨ (x+y) j=1 ∨ (x+y) j= -1) ∧
      ((x-y) j=0 ∨ (x-y) j=1 ∨ (x-y) j= -1) := by
    have h := hx j
    have h' := hy j
    have d : x j=0 ∨ y j=0 := dis j
    simp only [Pi.add_apply,Pi.sub_apply]
    omega
  obtain ⟨A,hA⟩ := (cutEquiv p b c e hp hb hc he false).surjective
    ⟨x+y,fun j => (shapes j).1,ast⟩
  obtain ⟨B,hB⟩ := (cutEquiv p b c e hp hb hc he true).surjective
    ⟨x-y,fun j => (shapes j).2,bst⟩
  have a : cutVec p b c e false A = x+y := congrArg Subtype.val hA
  have b' : cutVec p b c e true B = x-y := congrArg Subtype.val hB
  have pos := all_lengths_pos p b c e hp hb hc he
  have same (t : Family) (k : Fin (Lens t).length) :
      seedLab p b c e false A t k = none ↔ seedLab p b c e true B t k = none := by
    let r : Fin ((Lens t).get k) := ⟨0,pos t k⟩
    rw [← zero_of_support p b c e false A t k r,← zero_of_support p b c e true B t k r,a,b']
    exact supp _
  let I : Items := fun k => (A.2 k).bind fun o => (B.2 k).map fun h => (o,h)
  have parts : itemCut p b c false I = A ∧ itemCut p b c true I = B := by
    constructor <;> apply Prod.ext
    · funext k; exact ((same .po k).mpr rfl).symm
    · funext k
      have h := same .pe k
      change A.2 k = none ↔ B.2 k = none at h
      change ((A.2 k).bind fun o => (B.2 k).map fun h => (o,h)).map Prod.fst = A.2 k
      cases ho : A.2 k <;> cases hh : B.2 k <;> simp [ho,hh] at h ⊢
    · funext k; exact ((same .no k).mp rfl).symm
    · funext k
      have h := same .pe k
      change A.2 k = none ↔ B.2 k = none at h
      change ((A.2 k).bind fun o => (B.2 k).map fun h => (o,h)).map Prod.snd = B.2 k
      cases ho : A.2 k <;> cases hh : B.2 k <;> simp [ho,hh] at h ⊢
  refine ⟨I,?_⟩
  funext j
  change (cutVec p b c e false (itemCut p b c false I) j +
    cutVec p b c e true (itemCut p b c true I) j)/2 = x j
  rw [parts.1,parts.2,a,b']
  exact (recover j).symm

include hp hb hc he in
theorem capVec_injective : Function.Injective (capVec p b c e) := by
  intro I J eq
  have parts := cap_parts p b c e hp hb hc he I
  have parts' := cap_parts p b c e hp hb hc he J
  rw [eq] at parts
  have lab (anti : Bool) (h : itemPart p b c e anti I = itemPart p b c e anti J) :
      itemCut p b c anti I = itemCut p b c anti J := by
    exact (cutEquiv p b c e hp hb hc he anti).injective (Subtype.ext h)
  have ho := lab false (parts.1.symm.trans parts'.1)
  have hh := lab true (parts.2.symm.trans parts'.2)
  funext k
  have o := congrFun (congrArg Prod.snd ho) k
  have h := congrFun (congrArg Prod.snd hh) k
  change (I k).map Prod.fst = (J k).map Prod.fst at o
  change (I k).map Prod.snd = (J k).map Prod.snd at h
  cases a : I k <;> cases b' : J k <;> simp_all [Prod.ext_iff]

def support {n : ℕ} (x : Vec n) : Finset (Fin n) := Finset.univ.filter fun j => x j ≠ 0

private theorem support_spAct {n : ℕ} (w : SPerm n) (x : Vec n) :
    support (spAct w x) = (support x).map w.1.toEmbedding := by
  ext j
  simp only [support,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,
    Equiv.toEmbedding_apply]
  constructor
  · intro h
    refine ⟨w.1.symm j,?_,w.1.apply_symm_apply j⟩
    intro hz
    exact h (by simp [spAct,hz])
  · rintro ⟨i,hi,rfl⟩
    cases s : w.2 (w.1 i) <;> simp [spAct,s,hi]

include hp hb hc he in
theorem capVec_count (I : Items) :
    2*(Finset.univ.filter fun j => capVec p b c e I j ≠ 0).card = L40MSQ.capU c I := by
  let x := capVec p b c e I
  let y := spAct W x
  have dis := (cap_valid p b c e hp hb hc he I).2.2
  have add : support (x+y) = support x ∪ support y := by
    ext j
    have h : x j=0 ∨ y j=0 := dis j
    simp [support,Pi.add_apply]; omega
  have d : Disjoint (support x) (support y) := by
    apply Finset.disjoint_left.mpr
    intro j h h'
    exact (dis j).elim (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp h').2
  have sy : (support y).card = (support x).card := by simp [y,support_spAct]
  have a : x+y = itemPart p b c e false I := (cap_parts p b c e hp hb hc he I).1
  have cnt := cutVec_count p b c e false (itemCut p b c false I)
  change (support (itemPart p b c e false I)).card = _ at cnt
  rw [← a,add,Finset.card_union_of_disjoint d,sy] at cnt
  change 2*(support x).card = _
  rw [two_mul,cnt]
  simp [itemCut,L40MS.lsize,L40MSQ.capU]

end CapDictionary

/-- Doubled midpoint in the half polygon, with the F axis at zero. -/
def midpoint (n : ℕ) (E : PE) : ℤ := 2*wrep n E + plen n E - 3

private theorem mid_bounds {n : ℕ} (hn : 4 ≤ n) (E : PE) :
    0 ≤ midpoint n E ∧ midpoint n E < 2*n := by
  have := DNM1Aux.rep_bounds hn E
  dsimp [midpoint]
  omega

private theorem rep_unique {n : ℕ} (E : PE) {x : ℤ}
    (h : x ≡ ppos E [ZMOD (n:ℤ)]) (bounds : 3 ≤ 2*x+plen n E ∧ 2*x+plen n E ≤ 2*n+2) :
    wrep n E = x := by
  let lo : ℤ := 2-(((plen n E+1)/2 : ℕ):ℤ)
  have e := h.sub_right lo
  change (x-lo)%(n:ℤ) = ((ppos E:ℤ)-lo)%n at e
  change lo+(((ppos E:ℤ)-lo)%n) = x
  rw [← e,Int.emod_eq_of_lt (by dsimp [lo]; omega) (by dsimp [lo]; omega)]
  omega

private theorem reflect_rep {n : ℕ} (hn : 4 ≤ n) (v L : ℕ) :
    wrep n (Ref n .S (.P v L)) = 3-wrep n (.P v L)-L +
      (if midpoint n (.P v L) = 0 then 0 else (n:ℤ)) := by
  let E := PE.P v L
  have h : wrep n E ≡ v [ZMOD (n:ℤ)] := DNM1Aux.rep_mod n E
  have h' := ((Int.ModEq.refl (n := (n:ℤ)) 3).sub h).sub_right (L:ℤ)
  have hb := mid_bounds hn E
  change wrep n (Ref n .S E) = 3-wrep n E-L + (if midpoint n E = 0 then 0 else (n:ℤ))
  apply rep_unique
  · change _ % (n:ℤ) = (((3-(v:ℤ)-L)%(n:ℤ)).toNat : ℤ) % n
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega : (n:ℤ) ≠ 0)),Int.emod_emod]
    split <;> simpa [Int.ModEq] using h'
  · change 3 ≤ 2*_+(L:ℤ) ∧ 2*_+(L:ℤ) ≤ 2*n+2
    split <;> dsimp [midpoint,E,plen] at * <;> omega

theorem reflect_midpoint {n : ℕ} (hn : 4 ≤ n) (v L : ℕ) :
    midpoint n (Ref n .S (.P v L)) =
      if midpoint n (.P v L) = 0 then 0 else 2*n-midpoint n (.P v L) := by
  change 2*wrep n (Ref n .S (.P v L))+(L:ℤ)-3 = _
  rw [reflect_rep hn]
  split <;> dsimp [midpoint,plen] at * <;> omega

theorem reflect_eps {n : ℕ} (hn : 4 ≤ n) (v L : ℕ) :
    eps n .S (.P v L) = if midpoint n (.P v L)=0 then 1 else -1 := by
  unfold eps
  rw [reflect_rep hn]
  change (if (3-wrep n (.P v L)-L-(3-wrep n (.P v L)-L+_))%(2*(n:ℤ))=0 then _ else _) = _
  by_cases h : midpoint n (.P v L) = 0
  · simp [h]
  · have modn : (-(n:ℤ))%(2*(n:ℤ)) = n := by
      calc
        _ = (-(n:ℤ)+2*n)%(2*(n:ℤ)) := by simp
        _ = n := by rw [show -(n:ℤ)+2*n=n by ring,Int.emod_eq_of_lt (by positivity) (by omega)]
    simp [h,modn,show n ≠ 0 by omega]

private theorem chord_eq_of_midpoint {n v w L : ℕ} (hv : v < n) (hw : w < n)
    (eq : midpoint n (.P v L) = midpoint n (.P w L)) : PE.P v L = .P w L := by
  have eq' : wrep n (.P v L) = wrep n (.P w L) := by dsimp [midpoint,plen] at eq; omega
  have e := DNM1Aux.same_pos (E := .P v L) (F := .P w L) hv hw eq'
  exact congrArg (fun k => PE.P k L) e

theorem fixed_chord_iff {n v L : ℕ} (hn : 4 ≤ n) (hv : v < n) :
    Ref n .S (.P v L) = .P v L ↔ midpoint n (.P v L) = 0 ∨ midpoint n (.P v L) = n := by
  have refl := reflect_midpoint hn v L
  constructor
  · intro eq
    rw [eq] at refl
    split at refl <;> omega
  · intro h
    have lt : ((3-(v:ℤ)-L)%(n:ℤ)).toNat < n := by
      have := Int.emod_lt_of_pos (3-(v:ℤ)-L) (by omega : 0<(n:ℤ))
      omega
    apply chord_eq_of_midpoint lt hv
    change midpoint n (Ref n .S (.P v L)) = _
    rw [refl]
    split <;> omega

/-- A midpoint and a length of opposite parities determine a unique chord. -/
theorem midpoint_chord {n L : ℕ} (hn : 4 ≤ n) (hL : 2 ≤ L ∧ L ≤ n-1) (z : ℤ)
    (hz : 0 ≤ z ∧ z < 2*n) (parity : (z+3-L)%2=0) :
    ∃! v : ℕ, PE.P v L ∈ polyElems n ∧ midpoint n (.P v L) = z := by
  let x := (z+3-L)/2
  let v := (x%(n:ℤ)).toNat
  have nonneg := Int.emod_nonneg x (by omega : (n:ℤ) ≠ 0)
  have lt := Int.emod_lt_of_pos x (by omega : 0 < (n:ℤ))
  have hv : v < n := by dsimp [v]; omega
  have hm : x ≡ (v:ℤ) [ZMOD (n:ℤ)] := by
    simp [v,Int.ModEq,Int.toNat_of_nonneg nonneg]
  have rep := rep_unique (PE.P v L) hm (by dsimp [x,plen]; omega)
  have target : midpoint n (.P v L) = z := by dsimp [midpoint,plen]; rw [rep]; dsimp [x]; omega
  refine ⟨v,⟨DNM1Aux.p_mem.mpr ⟨hv,hL⟩,target⟩,?_⟩
  intro w hw
  have eq := chord_eq_of_midpoint (DNM1Aux.p_mem.mp hw.1).1 hv (hw.2.trans target.symm)
  exact (PE.P.inj eq).1

/-- A nonfixed orbit has its unique near representative strictly within the quarter. -/
theorem quarter_interval (fz : FZD) {n v L : ℕ} (hn : 4 ≤ n)
    (hf : ({PE.P v L,Ref n .S (.P v L)} : Finset PE) ⊆ polyElems n)
    (hc : IsCompat n {PE.P v L,Ref n .S (.P v L)})
    (near : 0 < midpoint n (.P v L) ∧ midpoint n (.P v L) < n) :
    0 ≤ midpoint n (.P v L)-L ∧ midpoint n (.P v L)+L ≤ n := by
  classical
  let E := PE.P v L
  let G := Ref n .S E
  let f : Finset PE := {E,G}
  have ee : E ∈ f := by simp [f]
  have gg : G ∈ f := by simp [f]
  have ch (P) (hp : P ∈ f) : isChord P = true := by
    simp only [f,Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> rfl
  have hE := DNM4AAux.short_of (hf ee) (ch E ee)
  have hG := DNM4AAux.short_of (hf gg) (ch G gg)
  have hb (t : Bool) := DNM4AAux.boxes hn hE hG false t
  have hl (t : Bool) := DNM4AAux.laminar fz hn hf ch hc ee gg false t
  have rel (t : Bool) := (hl t).imp ((hb t).1.mp)
    (Or.imp ((hb t).2.2.mp) ((hb t).2.1.mp))
  have hr := reflect_rep hn v L
  have hne : midpoint n (.P v L) ≠ 0 := by omega
  rw [if_neg hne] at hr
  have hlG : plen n G = L := rfl
  have hlE : plen n E = L := rfl
  have hwG : wrep n G = 3-wrep n E-L+n := hr
  have lt : DNM4AAux.center n E < DNM4AAux.center n G := by
    simp only [DNM4AAux.center,hlG,hlE,hwG]
    change 0 < 2*wrep n E+(L:ℤ)-3 ∧ 2*wrep n E+(L:ℤ)-3 < n at near
    omega
  have ht := rel false
  have hft := rel true
  simp only [DNM4AAux.aligned,DNM4AAux.sideStart,DNM4AAux.off,DNM4AAux.offset,
    not_le.mpr lt,hlG,hlE,hwG] at ht hft
  simp at ht hft
  change 0 < 2*wrep n E+(L:ℤ)-3 ∧ 2*wrep n E+(L:ℤ)-3 < n at near
  change 0 ≤ 2*wrep n E+(L:ℤ)-3-L ∧ 2*wrep n E+(L:ℤ)-3+L ≤ n
  omega

/-- In lifts with midpoint difference at most a half turn, testing for a
crossing uses only the order of the four endpoints. -/
private theorem crossing_iff {n L M : ℕ} (hn : 4 ≤ n) (hL : 2 ≤ L ∧ L ≤ n-1)
    (hM : 2 ≤ M ∧ M ≤ n-1) (a b : ℤ)
    (hd : -(2*(n:ℤ)) ≤ (2*b+M)-(2*a+L) ∧ (2*b+M)-(2*a+L) ≤ 2*n) :
    cross n (a,a+L) (b,b+M) = false ↔
      (a ≤ b ∧ b+M ≤ a+L) ∨ (b ≤ a ∧ a+L ≤ b+M) ∨ b+M ≤ a ∨ a+L ≤ b := by
  have wrap (z : ℤ) (h : L-2*(n:ℤ) < z ∧ z < 2*n) :
      z%(2*(n:ℤ)) = if 0 ≤ z then z else z+2*n := by
    split
    · exact Int.emod_eq_of_lt (by assumption) h.2
    · calc
        _ = (z+2*n)%(2*(n:ℤ)) := by simp
        _ = _ := Int.emod_eq_of_lt (by omega) (by omega)
  have h1 := wrap (b-a) (by omega)
  have h2 := wrap (b+M-a) (by omega)
  have hl : (L:ℤ)%(2*(n:ℤ))=L := Int.emod_eq_of_lt (by omega) (by omega)
  have mod_form (x m : ℤ) : Int.emod x m = x%m := rfl
  unfold cross inArc outArc
  dsimp only
  simp only [mod_form,add_sub_cancel_left,Bool.or_eq_false_iff,Bool.and_eq_false_imp,
    Bool.and_eq_true,decide_eq_true_eq,decide_eq_false_iff_not]
  by_cases h₁ : 0 ≤ b-a <;> by_cases h₂ : 0 ≤ b+M-a <;>
    simp [h₁,h₂] at h1 h2 <;> omega

private theorem ref_chord_twice {n v L : ℕ} (hn : 4 ≤ n) (hv : v < n) :
    Ref n .S (Ref n .S (.P v L)) = .P v L := by
  let m := (((3-(v:ℤ)-L)%(n:ℤ)).toNat)
  change PE.P (((3-(m:ℤ)-L)%(n:ℤ)).toNat) L = .P v L
  have hr : (m:ℤ) = (3-(v:ℤ)-L)%(n:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have e : (m:ℤ) ≡ 3-(v:ℤ)-L [ZMOD (n:ℤ)] := by simp [Int.ModEq,hr]
  have he := ((Int.ModEq.refl (n := (n:ℤ)) 3).sub e).sub_right (L:ℤ)
  change (3-(m:ℤ)-L)%(n:ℤ) = (3-(3-(v:ℤ)-L)-L)%(n:ℤ) at he
  rw [he,show (3:ℤ)-(3-v-L)-L=v by ring,
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hv),Int.toNat_natCast]

private theorem far_nonempty {n : ℕ} (E : PE) (s : Bool) (hp : 0 < plen n E) :
    (far n E s).Nonempty := ⟨_,Finset.mem_image_of_mem _ (Finset.mem_range.mpr hp)⟩

private theorem opposite_far {n : ℕ} (hn : 4 ≤ n) (E : PE)
    (he : E ∈ polyElems n) (ch : isChord E = true) (s : Bool) :
    Disjoint (far n E s) (far n E (!s)) := by
  have h := DNM4AAux.short_of he ch
  apply (DNM4AAux.boxes hn h h (!s) s).2.1.mpr
  dsimp [DNM4AAux.short] at h
  cases s <;> simp [DNM4AAux.sideStart,DNM4AAux.aligned,DNM4AAux.off,DNM4AAux.offset] <;> omega

private theorem mirror_far {n v L : ℕ} (hn : 4 ≤ n) (he : PE.P v L ∈ polyElems n)
    (zlo : 0 < midpoint n (.P v L)) (zhi : midpoint n (.P v L) < n)
    (fits : 0 ≤ midpoint n (.P v L)-L ∧ midpoint n (.P v L)+L ≤ n) (s t : Bool) :
    Disjoint (far n (Ref n .S (.P v L)) t) (far n (.P v L) s) := by
  let E := PE.P v L
  let G := Ref n .S E
  have sh : DNM4AAux.short n E := (DNM1Aux.p_mem.mp he).2
  have sg : DNM4AAux.short n G := sh
  have rep : wrep n G = 3-wrep n E-L+n := by
    rw [show wrep n G = wrep n (Ref n .S (.P v L)) by rfl,reflect_rep hn,if_neg (ne_of_gt zlo)]
  have len : plen n G = L := rfl
  have le' : plen n E = L := rfl
  change 0 < 2*wrep n E+(L:ℤ)-3 at zlo
  change 2*wrep n E+(L:ℤ)-3 < n at zhi
  change 0 ≤ 2*wrep n E+(L:ℤ)-3-L ∧ 2*wrep n E+(L:ℤ)-3+L ≤ n at fits
  have lt : DNM4AAux.center n E < DNM4AAux.center n G := by
    simp only [DNM4AAux.center,len,le',rep]; omega
  apply (DNM4AAux.boxes hn sh sg s t).2.1.mpr
  cases s <;> cases t <;>
    simp [DNM4AAux.sideStart,DNM4AAux.aligned,DNM4AAux.off,DNM4AAux.offset,
      not_le.mpr lt,len,le',rep] <;> omega

private theorem side_congr {n : ℕ} (E G : PE) (s t : Bool) :
    DNM4AAux.aligned n E G s t ≡ DNM4AAux.sideStart n G t [ZMOD 2*(n:ℤ)] := by
  dsimp [DNM4AAux.aligned,DNM4AAux.sideStart,DNM4AAux.off,DNM4AAux.offset]
  cases s <;> cases t <;> by_cases lt : DNM4AAux.center n G ≤ DNM4AAux.center n E <;>
    simp [lt,Int.ModEq] <;> first
    | rfl
    | apply Int.modEq_iff_dvd.mpr; exact ⟨1,by ring1⟩
    | apply Int.modEq_iff_dvd.mpr; exact ⟨-1,by ring1⟩
    | apply Int.modEq_iff_dvd.mpr; exact ⟨0,by ring1⟩

private theorem represent_side {n v L : ℕ} {a : ℤ} (h : (a,a+L) ∈ chords n (.P v L)) :
    ∃ s : Bool, DNM4AAux.sideStart n (.P v L) s ≡ a [ZMOD 2*(n:ℤ)] := by
  have e : wrep n (.P v L) ≡ v [ZMOD (n:ℤ)] := DNM1Aux.rep_mod n _
  have eq : a = v ∨ a = v+n := by
    simpa [chords] using h
  obtain ⟨k,eqk⟩ := Int.modEq_iff_dvd.mp e
  rcases eq with rfl|rfl <;> by_cases h : k%2=0
  · refine ⟨false,Int.modEq_iff_dvd.mpr ⟨k/2,?_⟩⟩
    simp only [DNM4AAux.sideStart,Bool.false_eq_true,if_false,add_zero]
    calc
      _ = (n:ℤ)*k := eqk
      _ = _ := by nth_rw 1 [show k=2*(k/2) by omega]; ring
  · refine ⟨true,Int.modEq_iff_dvd.mpr ⟨k/2,?_⟩⟩
    change (v:ℤ)-(wrep n (.P v L)+n)=_
    calc
      _ = (v-wrep n (.P v L))-n := by ring
      _ = _ := by rw [eqk]; nth_rw 1 [show k=2*(k/2)+1 by omega]; ring
  · refine ⟨true,Int.modEq_iff_dvd.mpr ⟨k/2,?_⟩⟩
    change (v:ℤ)+n-(wrep n (.P v L)+n)=_
    calc
      _ = v-wrep n (.P v L) := by ring
      _ = _ := by rw [eqk]; nth_rw 1 [show k=2*(k/2) by omega]; ring
  · refine ⟨false,Int.modEq_iff_dvd.mpr ⟨k/2+1,?_⟩⟩
    change (v:ℤ)+n-(wrep n (.P v L)+0)=_
    calc
      _ = (v-wrep n (.P v L))+n := by ring
      _ = _ := by rw [eqk]; nth_rw 1 [show k=2*(k/2)+1 by omega]; ring

private theorem compat_of_laminar (fz : FZD) {n : ℕ} (hn : 4 ≤ n) (f : Finset PE)
    (hf : f ⊆ polyElems n) (hp : ∀ E ∈ f, isChord E = true)
    (lam : ∀ E ∈ f, ∀ G ∈ f, ∀ s t : Bool,
      far n G t ⊆ far n E s ∨ far n E s ⊆ far n G t ∨ Disjoint (far n G t) (far n E s)) :
    IsCompat n f := by
  intro E hE G hG ne
  apply (fz n hn _ (hf hE) _ (hf hG) ne).mpr
  cases E with
  | D v c => exact Bool.noConfusion (hp _ hE)
  | P v L =>
    cases G with
    | D v' c' => exact Bool.noConfusion (hp _ hG)
    | P v' M =>
      let E := PE.P v L
      let G := PE.P v' M
      have lE := DNM4AAux.short_of (hf hE) (hp _ hE)
      have lG := DNM4AAux.short_of (hf hG) (hp _ hG)
      simp only [polyCompat,List.all_eq_true,Bool.not_eq_true']
      intro a ha b hb
      have lift (v' L' : ℕ) (p : ℤ × ℤ) (h : p ∈ chords n (.P v' L')) : p.2 = p.1+L' := by
        simp [chords] at h
        rcases h with rfl|rfl <;> rfl
      obtain ⟨a,A⟩ := a
      obtain ⟨b,B⟩ := b
      have eA : A = a+L := lift v L (a,A) ha
      have eB : B = b+M := lift v' M (b,B) hb
      subst A
      subst B
      obtain ⟨s,hs⟩ := represent_side ha
      obtain ⟨t,ht⟩ := represent_side hb
      have boxes := DNM4AAux.boxes hn lE lG s t
      have relation := lam E hE G hG s t
      have interval := relation.imp boxes.1.mp (Or.imp boxes.2.2.mp boxes.2.1.mp)
      have aligned := (crossing_iff hn lE lG _ _ (DNM4AAux.placement hn E G s t)).mpr interval
      rw [← DNM4AAux.cross_congr (L := L) (M := M) hs ((side_congr E G s t).trans ht)]
      exact aligned

def Apart (n : ℕ) (f : Finset PE) : Prop :=
  ∀ E ∈ f, ∀ G ∈ f, ∀ s t : Bool, ¬(E = G ∧ s = t) → Disjoint (far n G t) (far n E s)

private theorem cap_apart {n v L : ℕ} (hn : 4 ≤ n) (he : PE.P v L ∈ polyElems n)
    (zlo : 0 < midpoint n (.P v L)) (zhi : midpoint n (.P v L) < n)
    (fits : 0 ≤ midpoint n (.P v L)-L ∧ midpoint n (.P v L)+L ≤ n)
    (hg : Ref n .S (.P v L) ∈ polyElems n) :
    Apart n {.P v L,Ref n .S (.P v L)} := by
  have self (P : PE) (hP : P ∈ polyElems n) (ch : isChord P = true) (s t : Bool)
      (ne : ¬(P=P ∧ s=t)) : Disjoint (far n P t) (far n P s) := by
    have eq : s = !t := by cases s <;> cases t <;> simp_all
    rw [eq]
    exact opposite_far hn P hP ch t
  intro E hE G hG s t ne
  simp only [Finset.mem_insert,Finset.mem_singleton] at hE hG
  rcases hE with rfl|rfl <;> rcases hG with rfl|rfl
  · exact self _ he rfl s t ne
  · exact mirror_far hn he zlo zhi fits s t
  · exact (mirror_far hn he zlo zhi fits t s).symm
  · exact self _ hg rfl s t ne

private theorem compat_apart (fz : FZD) {n : ℕ} (hn : 4 ≤ n) (f : Finset PE)
    (hf : f ⊆ polyElems n) (hp : ∀ E ∈ f, isChord E = true) (ap : Apart n f) : IsCompat n f := by
  apply compat_of_laminar fz hn f hf hp
  intro E he G hg s t
  by_cases eq : E = G ∧ s = t
  · obtain ⟨rfl,rfl⟩ := eq; exact Or.inl (Finset.Subset.refl _)
  · exact Or.inr (Or.inr (ap E he G hg s t eq))

private theorem L2_apart {n : ℕ} (f : Finset PE) (ap : Apart n f)
    (pos : ∀ E ∈ f, 0 < plen n E) (y : PE → Vec n) : L2 n f y ↔
    ∀ E ∈ f, ∀ G ∈ f, ∀ s t : Bool, ¬(E = G ∧ s = t) → ldisj (lab (y G) t) (lab (y E) s) := by
  constructor
  · intro h E he G hg s t ne
    exact (h E he G hg s t).2 (ap E he G hg s t ne)
  · intro h E he G hg s t
    by_cases same : E=G ∧ s=t
    · obtain ⟨rfl,rfl⟩ := same
      refine ⟨fun _ _ _ => rfl,fun d => ?_⟩
      obtain ⟨j,hj⟩ := far_nonempty _ _ (pos _ hg)
      exact (Finset.disjoint_left.mp d hj hj).elim
    · have dis := ap E he G hg s t same
      refine ⟨fun sub => ?_,fun _ => h E he G hg s t same⟩
      obtain ⟨j,hj⟩ := far_nonempty _ _ (pos _ hg)
      exact (Finset.disjoint_left.mp dis hj (sub hj)).elim

private theorem subface {n : ℕ} {s t : Finset (Vec n × Vec n)}
    (ht : IsFace n t) (hs : s ⊆ t) : IsFace n s := by
  classical
  obtain ⟨f,hf,hc,u,hu,rfl⟩ := ht
  let pair := fun E => (Theta n E, spAct u (xtwo n E))
  let f' := f.filter fun E => pair E ∈ s
  refine ⟨f',(Finset.filter_subset _ _).trans hf,?_,u,hu,?_⟩
  · intro E hE F hF
    exact hc E (Finset.mem_filter.mp hE).1 F (Finset.mem_filter.mp hF).1
  · ext p
    constructor
    · intro hp
      obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp (hs hp)
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hE,hp⟩)
    · intro hp
      obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp hp
      exact (Finset.mem_filter.mp hE).2

private theorem mem_atomsC {n F w} (A : AtomC n) :
    A ∈ DNM7MS.atomsC n F w ↔ A.val ∈ gAtoms n F w := by
  classical
  cases A with
  | mk s =>
    constructor
    · intro h
      obtain ⟨t,ht,eq⟩ := Finset.mem_map.mp h
      have e : t=s := AtomC.mk.inj eq
      exact e ▸ ht
    · intro h
      exact Finset.mem_map.mpr ⟨s,h,rfl⟩

private theorem mem_Kc {n F w} (As : Finset (AtomC n)) :
    As ∈ Kc n F w ↔ As ⊆ DNM7MS.atomsC n F w ∧ As.biUnion AtomC.val ∈ cpfC n := by
  classical
  simp [Kc, DNM7MS.atomsC]

/-- Rank one in the orbit complex is equivalent to exactly one orbit on the base. -/
theorem atom_iff_one_orbit (bij : BIJ) (polys : POLYS) (td : TRANSDIM)
    {n : ℕ} (hn : 4 ≤ n) (F : Fold) (w : SPerm n) (hw : IsEven w)
    {f : Finset PE} (hf : f ⊆ polyElems n) (hc : IsCompat n f)
    {u : SPerm n} (hu : IsEven u) (fix : gImg n F w (sigma n f u) = sigma n f u) :
    sigma n f u ∈ gAtoms n F w ↔ (fOrbits n F f).card = 1 := by
  classical
  have T := td bij polys n hn F w hw
  obtain ⟨As,hAs,hunion,hcard,hunique⟩ := (T.2.2.2.2 f hf hc u hu fix).2
  constructor
  · intro ha
    let a : AtomC n := ⟨sigma n f u⟩
    have hmem : a ∈ DNM7MS.atomsC n F w := (mem_atomsC a).mpr ha
    have h1 : ({a} : Finset (AtomC n)) ∈ Kc n F w := by
      apply (mem_Kc _).mpr
      refine ⟨by simpa using hmem,?_⟩
      simpa [a] using (Finset.mem_filter.mp ha).1
    have he := hunique {a} h1 (by simp [a])
    rw [← hcard, ← he,Finset.card_singleton]
  · intro h1
    obtain ⟨a,eq⟩ := Finset.card_eq_one.mp (hcard.trans h1)
    rw [eq] at hAs hunion
    have ha := (mem_Kc _).mp hAs
    have hm := (mem_atomsC a).mp (ha.1 (Finset.mem_singleton_self a))
    have he : a.val = sigma n f u := by simpa using hunion
    rwa [← he]

theorem one_orbit_iff {n : ℕ} {F : Fold} {f : Finset PE}
    (closed : f.image (Ref n F) = f) (inv : ∀ E ∈ f, Ref n F (Ref n F E) = E) :
    (fOrbits n F f).card = 1 ↔ ∃ E ∈ f, f = {E, Ref n F E} := by
  classical
  constructor
  · intro h
    obtain ⟨s,hs⟩ := Finset.card_eq_one.mp h
    have hs' : s ∈ fOrbits n F f := by rw [hs]; simp
    obtain ⟨E,hE,eq⟩ := Finset.mem_image.mp hs'
    refine ⟨E,hE,Finset.Subset.antisymm ?_ ?_⟩
    · intro G hG
      have hg : ({G,Ref n F G} : Finset PE) ∈ fOrbits n F f :=
        Finset.mem_image_of_mem _ hG
      rw [hs,Finset.mem_singleton] at hg
      rw [eq,← hg]
      simp
    · have hr : Ref n F E ∈ f := closed ▸ Finset.mem_image_of_mem _ hE
      simpa using And.intro hE hr
  · rintro ⟨E,hE,eq⟩
    have h := inv E hE
    rw [eq]
    simp [fOrbits,h,Finset.pair_comm]

theorem atom_description (bij : BIJ) (polys : POLYS) (fz : FZD) (td : TRANSDIM)
    {n : ℕ} (hn : 4 ≤ n) (even : n%2=0) (w : SPerm n) (hw : IsEven w) (A : AtomC n) :
    A ∈ DNM7MS.atomsC n .S w ↔ ∃ E ∈ polyElems n, isChord E = true ∧
      ∃ u : SPerm n, IsEven u ∧
        IsCompat n {E,Ref n .S E} ∧ transCond n .S w {E,Ref n .S E} u ∧
        A.val = sigma n {E,Ref n .S E} u := by
  classical
  have T := td bij polys n hn .S w hw
  rw [mem_atomsC]
  constructor
  · intro h
    obtain ⟨hm,_,fix,_⟩ := Finset.mem_filter.mp h
    obtain ⟨f,hf,hc,u,hu,eq⟩ := (T.1 _).mp hm
    rw [eq] at fix h
    have tr := (T.2.2.1 f hf hc u hu).mp fix
    have card := (atom_iff_one_orbit bij polys td hn .S w hw hf hc hu fix).mp h
    obtain ⟨E,hE,orb⟩ := (one_orbit_iff tr.1 (T.2.2.2.2 f hf hc u hu fix).1).mp card
    exact ⟨E,hf hE,fixed_chords bij polys fz td hn even hw hf hc hu fix E hE,
      u,hu,orb ▸ hc,orb ▸ tr,orb ▸ eq⟩
  · rintro ⟨E,hE,_,u,hu,hc,tr,eq⟩
    have hr := ((polys bij n hn).1 Fold.S E hE).1
    have hf : ({E,Ref n .S E} : Finset PE) ⊆ polyElems n := by simp [hE,hr]
    have fix := (T.2.2.1 _ hf hc u hu).mpr tr
    rw [eq]
    apply (atom_iff_one_orbit bij polys td hn .S w hw hf hc hu fix).mpr
    exact (one_orbit_iff tr.1 (T.2.2.2.2 _ hf hc u hu fix).1).mpr ⟨E,by simp,rfl⟩

/-- Fixedness for an assignment of vertex vectors, without choosing the signed
permutation realizing the configuration. -/
theorem cfg_fixed_iff (bij : BIJ) (polys : POLYS) {n : ℕ} (hn : 4 ≤ n)
    (F : Fold) (w : SPerm n) (f : Finset PE) (hf : f ⊆ polyElems n) (y : PE → Vec n) :
    gImg n F w (cfg n f y) = cfg n f y ↔ f.image (Ref n F) = f ∧
      ∀ E ∈ f, y (Ref n F E) = eps n F E • spAct w (y E) := by
  classical
  let r := Ref n F
  let point := fun E => (Theta n E,y E)
  let moved := fun E => (Theta n (r E),eps n F E • spAct w (y E))
  have p := (polys bij n hn).1 F
  have img : gImg n F w (cfg n f y) = f.image moved := by
    unfold gImg cfg
    rw [Finset.image_image]
    apply Finset.image_congr
    intro E hE
    simp [gAct,moved,r,(p E (hf hE)).2.1,(p E (hf hE)).2.2]
  rw [img]
  change f.image moved = f.image point ↔ _
  constructor
  · intro eq
    have extract (E) (hE : E ∈ f) : r E ∈ f ∧ y (r E) = eps n F E • spAct w (y E) := by
      have hm : moved E ∈ f.image point := eq ▸ Finset.mem_image_of_mem moved hE
      obtain ⟨G,hG,e⟩ := Finset.mem_image.mp hm
      have e' : G = r E := (bij n hn).2.1 (hf hG) (p E (hf hE)).1 (congrArg Prod.fst e)
      exact ⟨e' ▸ hG,e' ▸ congrArg Prod.snd e⟩
    refine ⟨Finset.Subset.antisymm ?_ ?_,fun E he => (extract E he).2⟩
    · intro G hg
      obtain ⟨E,he,rfl⟩ := Finset.mem_image.mp hg
      exact (extract E he).1
    · intro G hg
      have hm : point G ∈ f.image moved := eq.symm ▸ Finset.mem_image_of_mem point hg
      obtain ⟨E,he,e⟩ := Finset.mem_image.mp hm
      exact Finset.mem_image.mpr
        ⟨E,he,(bij n hn).2.1 (p E (hf he)).1 (hf hg) (congrArg Prod.fst e)⟩
  · rintro ⟨closed,lab⟩
    calc
      f.image moved = f.image (point ∘ r) := Finset.image_congr fun E he =>
        Prod.ext rfl (lab E he).symm
      _ = (f.image r).image point := Finset.image_image.symm
      _ = f.image point := by rw [show f.image r = f from closed]

theorem orbit_cfg_atom (bij : BIJ) (polys : POLYS) (td : TRANSDIM)
    {n : ℕ} (hn : 4 ≤ n) (F : Fold) (w : SPerm n) (hw : IsEven w)
    (E : PE) (he : E ∈ polyElems n) (y : PE → Vec n)
    (hc : IsCompat n {E,Ref n F E}) :
    cfg n {E,Ref n F E} y ∈ gAtoms n F w ↔
      IsFace n (cfg n {E,Ref n F E} y) ∧
      gImg n F w (cfg n {E,Ref n F E} y) = cfg n {E,Ref n F E} y := by
  classical
  let f : Finset PE := {E,Ref n F E}
  have T := td bij polys n hn F w hw
  have hr := ((polys bij n hn).1 F E he).1
  have hf : f ⊆ polyElems n := by simp [f,he,hr]
  constructor
  · intro hm
    obtain ⟨h,_,fix,_⟩ := Finset.mem_filter.mp hm
    exact ⟨(T.1 _).mp h,fix⟩
  · rintro ⟨h,fix⟩
    obtain ⟨u,hu,labels⟩ := (DNM4AAux.faceOrb bij hn hf hc y).mp h
    have eq : cfg n f y = sigma n f u :=
      Finset.image_congr fun G hG => Prod.ext rfl (labels G hG)
    change cfg n f y ∈ gAtoms n F w
    change gImg n F w (cfg n f y) = cfg n f y at fix
    rw [eq] at fix ⊢
    apply (atom_iff_one_orbit bij polys td hn F w hw hf hc hu fix).mpr
    have closed := ((T.2.2.1 f hf hc u hu).mp fix).1
    exact (one_orbit_iff closed (T.2.2.2.2 f hf hc u hu fix).1).mpr
      ⟨E,by simp [f],rfl⟩

private theorem invariant_pair_minimal {α : Type*} [DecidableEq α] (g : α → α) (p : α)
    (fixed : ({p,g p} : Finset α).image g = {p,g p})
    (s : Finset α) (sub : s ⊆ {p,g p}) (nonempty : s.Nonempty) (hs : s.image g = s) :
    s = {p,g p} := by
  classical
  have closed (q : α) (hq : q ∈ s) : g q ∈ s := hs ▸ Finset.mem_image_of_mem g hq
  have back : g (g p) = p ∨ g p = p := by
    have hp : p ∈ ({p,g p} : Finset α).image g := by rw [fixed]; simp
    obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl
    · exact Or.inr eq
    · exact Or.inl eq
  obtain ⟨q,hq⟩ := nonempty
  have alt := sub hq
  simp only [Finset.mem_insert,Finset.mem_singleton] at alt
  have hp : p ∈ s := by
    rcases alt with rfl|rfl
    · exact hq
    · rcases back with h|h
      · exact h ▸ closed _ hq
      · exact h ▸ hq
  exact Finset.Subset.antisymm sub (by simp [hp,closed _ hp])

private theorem point_orbit_atom (bij : BIJ) (polys : POLYS) (td : TRANSDIM)
    {n : ℕ} (hn : 4 ≤ n) (F : Fold) (w : SPerm n) (hw : IsEven w)
    (p : Vec n × Vec n) :
    let s := ({p,gAct n F w p} : Finset _)
    s ∈ gAtoms n F w ↔ IsFace n s ∧ gImg n F w s = s := by
  classical
  have T := td bij polys n hn F w hw
  simp only [gAtoms,Finset.mem_filter,T.1]
  constructor
  · exact fun h => ⟨h.1,h.2.2.1⟩
  · rintro ⟨face,fix⟩
    exact ⟨face,by simp,fix,fun t _ sub h fix' =>
      invariant_pair_minimal _ p fix t sub h fix'⟩

structure ChordMark (n : ℕ) where
  v : ℕ
  len : ℕ
  x : Vec n

namespace ChordMark

def chord {n : ℕ} (M : ChordMark n) : PE := .P M.v M.len
def point {n : ℕ} (M : ChordMark n) := (Theta n M.chord,M.x)
def orbit {n : ℕ} (w : SPerm n) (M : ChordMark n) : AtomC n :=
  ⟨{M.point,gAct n .S w M.point}⟩
def Valid {n : ℕ} (w : SPerm n) (M : ChordMark n) : Prop :=
  M.chord ∈ polyElems n ∧ midpoint n M.chord ≤ n ∧
    IsFace n (M.orbit w).val ∧ gImg n .S w (M.orbit w).val = (M.orbit w).val

private theorem fixed_of_ref_near {n v L : ℕ} (hn : 4 ≤ n) (hv : v < n)
    (h : midpoint n (.P v L) ≤ n) (hr : midpoint n (Ref n .S (.P v L)) ≤ n) :
    Ref n .S (.P v L) = .P v L := by
  apply (fixed_chord_iff hn hv).mpr
  rw [reflect_midpoint hn] at hr
  split at hr <;> omega

private theorem root_functional (bij : BIJ) {n : ℕ} (hn : 4 ≤ n)
    {s : Finset (Vec n × Vec n)} (hs : IsFace n s) {p q : Vec n × Vec n}
    (hp : p ∈ s) (hq : q ∈ s) (h : p.1 = q.1) : p = q := by
  obtain ⟨f,hf,_,u,_,rfl⟩ := hs
  obtain ⟨E,he,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨G,hg,rfl⟩ := Finset.mem_image.mp hq
  have eq : E = G := (bij n hn).2.1 (hf he) (hf hg) h
  rw [eq]

private theorem orbit_inj (bij : BIJ) (polys : POLYS) {n : ℕ} (hn : 4 ≤ n)
    (w : SPerm n) (A B : ChordMark n) (ha : A.Valid w) (hb : B.Valid w)
    (eq : A.orbit w = B.orbit w) : A = B := by
  classical
  have hp : A.point ∈ (B.orbit w).val := by rw [← eq]; simp [orbit]
  have hq : B.point ∈ (B.orbit w).val := by simp [orbit]
  have h' := hp
  change A.point ∈ ({B.point,gAct n .S w B.point} : Finset _) at h'
  simp only [Finset.mem_insert,Finset.mem_singleton] at h'
  have same : A.chord = B.chord := by
    rcases h' with e|e
    · exact (bij n hn).2.1 ha.1 hb.1 (congrArg Prod.fst e)
    · have tr := (polys bij n hn).1 Fold.S B.chord hb.1
      have r : A.chord = Ref n .S B.chord :=
        (bij n hn).2.1 ha.1 tr.1 ((congrArg Prod.fst e).trans tr.2.1)
      have hnear := r ▸ ha.2.1
      exact r.trans (fixed_of_ref_near hn (DNM1Aux.p_mem.mp hb.1).1 hb.2.1 hnear)
  have pp := root_functional bij hn hb.2.2.1 hp hq (congrArg (Theta n) same)
  rcases A with ⟨v,L,x⟩
  rcases B with ⟨v',L',x'⟩
  obtain ⟨rfl,rfl⟩ := PE.P.inj same
  have xx : x = x' := congrArg Prod.snd pp
  rw [xx]

noncomputable def orbit_equiv (bij : BIJ) (polys : POLYS) (fz : FZD) (td : TRANSDIM)
    {n : ℕ} (hn : 4 ≤ n) (even : n%2=0) (w : SPerm n) (hw : IsEven w) :
    {M : ChordMark n // M.Valid w} ≃ {A // A ∈ DNM7MS.atomsC n .S w} := by
  classical
  let toAtom (M : {M : ChordMark n // M.Valid w}) : {A // A ∈ DNM7MS.atomsC n .S w} :=
    ⟨M.val.orbit w,(mem_atomsC _).mpr ((point_orbit_atom bij polys td hn .S w hw M.val.point).mpr M.property.2.2)⟩
  refine Equiv.ofBijective toAtom ⟨?_,?_⟩
  · intro A B eq
    exact Subtype.ext (orbit_inj bij polys hn w _ _ A.property B.property (congrArg Subtype.val eq))
  · rintro ⟨A,hA⟩
    obtain ⟨E,hE,ch,u,hu,hc,tr,eq⟩ := (atom_description bij polys fz td hn even w hw A).mp hA
    cases E with
    | D v col => contradiction
    | P v L =>
      let E := PE.P v L
      let G := Ref n .S E
      let f : Finset PE := {E,G}
      let y := fvec n u
      have hg := ((polys bij n hn).1 Fold.S E hE).1
      have hf : f ⊆ polyElems n := pair_subset.mpr ⟨hE,hg⟩
      have T := td bij polys n hn .S w hw
      have fixed := (T.2.2.1 f hf hc u hu).mpr tr
      have inv := (T.2.2.2.2 f hf hc u hu fixed).1 E (by simp [f])
      have lab := ((cfg_fixed_iff bij polys hn .S w f hf y).mp fixed).2
      have mv (P : PE) (hP : P ∈ f) :
          gAct n .S w (Theta n P,y P) = (Theta n (Ref n .S P),y (Ref n .S P)) := by
        have h := (polys bij n hn).1 Fold.S P (hf hP)
        simp only [gAct,h.2.1,h.2.2,lab P hP]
      have make (v' : ℕ) (hp : PE.P v' L ∈ f) (near : midpoint n (.P v' L) ≤ n)
          (orb : f = {.P v' L,Ref n .S (.P v' L)}) :
          ∃ M, toAtom M = ⟨A,hA⟩ := by
        let P := PE.P v' L
        let M : ChordMark n := ⟨v',L,y P⟩
        have body : (M.orbit w).val = A.val := by
          rw [eq]
          change {(Theta n P,y P),gAct n .S w (Theta n P,y P)} = sigma n f u
          rw [mv P hp,orb]
          simp [sigma,P,y,fvec]
        have eq' : M.orbit w = A := by cases A; exact congrArg AtomC.mk body
        have ha := (point_orbit_atom bij polys td hn .S w hw M.point).mp
          (show (M.orbit w).val ∈ gAtoms n .S w by rw [eq']; exact (mem_atomsC _).mp hA)
        exact ⟨⟨M,hf hp,near,ha⟩,Subtype.ext eq'⟩
      by_cases near : midpoint n E ≤ n
      · exact make v (Finset.mem_insert_self E _) near rfl
      · have hn' : midpoint n G ≤ n := by
          rw [show midpoint n G = midpoint n (Ref n .S (.P v L)) from rfl,reflect_midpoint hn]
          change ¬midpoint n (.P v L) ≤ n at near
          split <;> omega
        apply make _ (show G ∈ f by simp [f]) hn'
        change {E,G} = {G,Ref n .S G}
        rw [inv,Finset.pair_comm]

end ChordMark

private theorem singleton_chord_L2 {n : ℕ} (hn : 4 ≤ n) (E : PE)
    (he : E ∈ polyElems n) (ch : isChord E = true) (y : PE → Vec n) :
    L2 n {E} y := by
  classical
  intro G hg H hh s t
  have eG : G = E := Finset.mem_singleton.mp hg
  have eH : H = E := Finset.mem_singleton.mp hh
  subst G
  subst H
  have hL := DNM4AAux.short_of he ch
  have box := DNM4AAux.boxes hn hL hL s t
  rcases box with ⟨sub,dis,_⟩
  dsimp [DNM4AAux.short] at hL
  rw [sub,dis]
  cases s <;> cases t <;>
    simp [DNM4AAux.aligned,DNM4AAux.off,DNM4AAux.offset,DNM4AAux.sideStart,
      lsub,ldisj,lab] <;> (repeat' first | constructor | intro) <;> omega

/-- The single-chord construction and its inverse use the same scaled vertex
vector.  At the F axis it is stable, and at the T axis it is antistable. -/
theorem cut_atom_iff (bij : BIJ) (polys : POLYS) (fz : FZD) (td : TRANSDIM)
    {n v L : ℕ} (hn : 4 ≤ n) (w : SPerm n) (hw : IsEven w)
    (he : PE.P v L ∈ polyElems n) (fixed : Ref n .S (.P v L) = .P v L)
    (x : Vec n) :
    {(Theta n (.P v L),x)} ∈ gAtoms n .S w ↔
      ((∀ i, x i=0 ∨ x i=2 ∨ x i= -2) ∧ (Finset.univ.filter fun i => x i ≠ 0).card=L-1) ∧
      x = (if midpoint n (.P v L)=0 then (1:ℤ) else -1) • spAct w x := by
  classical
  let E := PE.P v L
  let y : PE → Vec n := fun _ => x
  have hfix : Ref n .S E = E := fixed
  have hc : IsCompat n {E,Ref n .S E} := by
    simp [hfix,IsCompat]
  have h := orbit_cfg_atom bij polys td hn .S w hw E he y hc
  rw [hfix,Finset.insert_eq_of_mem (Finset.mem_singleton_self E)] at h
  have hf : ({E} : Finset PE) ⊆ polyElems n := by simpa using he
  have hch : ∀ G ∈ ({E} : Finset PE), isChord G = true := by simp [E,isChord]
  have hc' : IsCompat n {E} := by simp [IsCompat]
  rw [unitProof_VECC bij polys fz n hn _ hf hch hc' y,cfg_fixed_iff bij polys hn .S w _ hf y,
    and_iff_left (singleton_chord_L2 hn E he rfl y)] at h
  simpa [cfg,L1,hfix,E,plen,y,reflect_eps hn] using h

def twice {n : ℕ} (x : Vec n) : Vec n := fun i => 2*x i

private theorem twice_inj {n : ℕ} : Function.Injective (twice (n := n)) := by
  intro x y eq
  funext i
  have h := congrFun eq i
  dsimp [twice] at h
  omega

private theorem act_twice {n : ℕ} (w : SPerm n) (x : Vec n) : spAct w (twice x) = twice (spAct w x) := by
  funext i
  simp only [twice,spAct]
  ring

private theorem twice_neg {n : ℕ} (x : Vec n) : twice (-x) = -(twice x) := by
  funext i; simp [twice]

private theorem act_neg {n : ℕ} (w : SPerm n) (x : Vec n) : spAct w (-x) = -(spAct w x) := by
  funext i; simp [spAct]

private theorem lab_twice {n : ℕ} (x : Vec n) (s : Bool) :
    lab (twice x) s = if s then -x else x := by
  funext i
  cases s <;> simp [lab,twice]

private theorem entry_shape {n : ℕ} (x : Vec n) :
    (∀ i, twice x i = 0 ∨ twice x i = 2 ∨ twice x i = -2) ↔ Signed x := by
  unfold twice Signed
  constructor <;> intro h i <;> specialize h i <;> omega

private theorem twice_count {n : ℕ} (x : Vec n) :
    (Finset.univ.filter fun i => twice x i ≠ 0).card = (support x).card := by simp [twice,support]

private theorem scale_of_entries {n : ℕ} (x : Vec n) (h : ∀ i, x i=0 ∨ x i=2 ∨ x i= -2) :
    ∃ y, x=twice y ∧ Signed y := by
  let y := fun i => x i/2
  have eq : x = twice y := by funext i; have a := h i; dsimp [twice,y]; omega
  exact ⟨y,eq,(entry_shape y).mp (eq ▸ h)⟩

private theorem cap_pair_L2 {n : ℕ} (E G : PE) (ne : E ≠ G) (y : PE → Vec n)
    (x z : Vec n) (a : y E = twice x) (b : y G = twice z) (hs : Signed x) (ht : Signed z)
    (apart : Apart n {E,G}) (pos : ∀ P ∈ ({E,G} : Finset PE), 0 < plen n P) :
    L2 n {E,G} y ↔ ∀ j, x j=0 ∨ z j=0 := by
  classical
  rw [L2_apart _ apart pos]
  constructor
  · intro h j
    have u := h E (by simp) G (by simp) false false (by simp [ne])
    have v' := h E (by simp) G (by simp) true false (by simp [ne])
    simp only [a,b,lab_twice,Bool.false_eq_true,if_false,if_true] at u v'
    have r := hs j
    have s := ht j
    by_cases hz : z j=0
    · exact Or.inr hz
    · have u' := u j hz
      have v'' := v' j hz
      simp only [Pi.neg_apply] at v''
      omega
  · intro h P hp Q hq s t nd j hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp hq
    have r := h j
    rcases hp with hP|hP <;> rcases hq with hQ|hQ <;> subst P <;> subst Q <;>
      cases s <;> cases t <;> simp only [a,b,lab_twice,if_true,if_false,Bool.false_eq_true,
        Pi.neg_apply] at hz ⊢ <;> simp at nd <;> omega

theorem cut_mark (bij : BIJ) (polys : POLYS) (fz : FZD) (td : TRANSDIM)
    {n v L : ℕ} (hn : 4 ≤ n) (w : SPerm n) (hw : IsEven w) (he : PE.P v L ∈ polyElems n)
    (axis : midpoint n (.P v L) = 0 ∨ midpoint n (.P v L) = n) (y : Vec n) :
    (ChordMark.mk v L y).Valid w ↔
      (∀ i, y i=0 ∨ y i=2 ∨ y i= -2) ∧
      (support y).card=L-1 ∧ y = (if midpoint n (.P v L)=0 then (1:ℤ) else -1) • spAct w y := by
  classical
  let E := PE.P v L
  let M : ChordMark n := ⟨v,L,y⟩
  have fix := (fixed_chord_iff hn (DNM1Aux.p_mem.mp he).1).mpr axis
  have tr := (polys bij n hn).1 Fold.S E he
  have move : (gAct n .S w M.point).1 = M.point.1 := tr.2.1.trans (congrArg (Theta n) fix)
  have near : midpoint n E ≤ n := by rcases axis with h|h <;> dsimp [E] <;> omega
  have equ : M.Valid w ↔ {(Theta n E,y)} ∈ gAtoms n .S w := by
    constructor
    · intro h
      have same := ChordMark.root_functional bij hn h.2.2.1
        (show gAct n .S w M.point ∈ (M.orbit w).val by simp [ChordMark.orbit])
        (show M.point ∈ (M.orbit w).val by simp [ChordMark.orbit]) move
      have hm := (point_orbit_atom bij polys td hn .S w hw M.point).mpr h.2.2
      change ({M.point,gAct n .S w M.point} : Finset _) ∈ gAtoms n .S w at hm
      rw [same,Finset.insert_eq_of_mem (Finset.mem_singleton_self _)] at hm
      exact hm
    · intro h
      have hm := (Finset.mem_filter.mp h)
      have closed := hm.2.2.1
      have mem : gAct n .S w M.point ∈ ({M.point} : Finset _) := by
        rw [← show gImg n .S w {M.point} = {M.point} from closed]
        exact Finset.mem_image_of_mem _ (Finset.mem_singleton_self _)
      have same := Finset.mem_singleton.mp mem
      refine ⟨he,near,?_⟩
      apply (point_orbit_atom bij polys td hn .S w hw M.point).mp
      change ({M.point,gAct n .S w M.point} : Finset _) ∈ gAtoms n .S w
      rw [same,Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]
      exact h
  rw [show (ChordMark.mk v L y).Valid w = M.Valid w from rfl,equ,cut_atom_iff bij polys fz td hn w hw he fix]
  exact and_assoc

private theorem pair_data (bij : BIJ) {n : ℕ} (hn : 4 ≤ n) {E G : PE}
    (he : E ∈ polyElems n) (hg : G ∈ polyElems n) {x y : Vec n}
    (face : IsFace n {(Theta n E,x),(Theta n G,y)}) :
    (E = G → x = y) ∧ (E ≠ G → fzCompat n (Theta n E) (Theta n G)) := by
  classical
  obtain ⟨f,hf,hc,u,_,eq⟩ := face
  have member (P : PE) (hP : P ∈ polyElems n) (z : Vec n)
      (hz : (Theta n P,z) ∈ sigma n f u) : P ∈ f ∧ z = fvec n u P := by
    obtain ⟨Q,hQ,eq'⟩ := Finset.mem_image.mp hz
    have e : Q = P := (bij n hn).2.1 (hf hQ) hP (congrArg Prod.fst eq')
    subst Q
    exact ⟨hQ,(congrArg Prod.snd eq').symm⟩
  have a := member E he x (by rw [← eq]; simp)
  have b := member G hg y (by rw [← eq]; simp)
  exact ⟨fun e => a.2.trans ((congrArg (fvec n u) e).trans b.2.symm), hc E a.1 G b.1⟩

theorem marked_shape (bij : BIJ) (polys : POLYS) (fz : FZD) {n : ℕ} (hn : 4 ≤ n)
    (w : SPerm n) (M : ChordMark n) (h : M.Valid w) :
    (∀ i, M.x i=0 ∨ M.x i=2 ∨ M.x i= -2) ∧ (support M.x).card=M.len-1 := by
  classical
  let E := M.chord
  have s : IsFace n {M.point} := subface h.2.2.1 (by simp [ChordMark.orbit])
  have c : IsCompat n {E} := by simp [IsCompat]
  have tests := (unitProof_VECC bij polys fz n hn {E} (by simpa using h.1)
    (by simp [E,ChordMark.chord,isChord]) c (fun _ => M.x)).mp
    (by simpa [cfg,E,ChordMark.point] using s)
  exact tests.1 E (by simp)

theorem cap_mark (bij : BIJ) (polys : POLYS) (fz : FZD)
    {n v L : ℕ} (hn : 4 ≤ n) (w : SPerm n) (he : PE.P v L ∈ polyElems n)
    (near : 0 < midpoint n (.P v L) ∧ midpoint n (.P v L) < n) (x : Vec n) :
    (ChordMark.mk v L (twice x)).Valid w ↔
      (0 ≤ midpoint n (.P v L)-L ∧ midpoint n (.P v L)+L ≤ n) ∧
      Signed x ∧ (support x).card=L-1 ∧ spAct w (spAct w x)=x ∧
      ∀ j, x j=0 ∨ spAct w x j=0 := by
  classical
  let E := PE.P v L
  let G := Ref n .S E
  let f : Finset PE := {E,G}
  let M : ChordMark n := ⟨v,L,twice x⟩
  let z := -(spAct w x)
  let y : PE → Vec n := fun P => if P=E then twice x else twice z
  have pe := (polys bij n hn).1 .S E he
  have pg := (polys bij n hn).1 .S G pe.1
  have inv : Ref n .S G = E := ref_chord_twice hn (DNM1Aux.p_mem.mp he).1
  have ne : G ≠ E := by
    intro eq
    have a := (fixed_chord_iff hn (DNM1Aux.p_mem.mp he).1).mp eq
    omega
  have epsE : eps n .S E = -1 := by rw [reflect_eps hn,if_neg (ne_of_gt near.1)]
  have mir : midpoint n G = 2*n-midpoint n E := by
    rw [show midpoint n G = midpoint n (Ref n .S (.P v L)) from rfl,reflect_midpoint hn,if_neg (ne_of_gt near.1)]
  have epsG : eps n .S G = -1 := by
    change eps n .S (.P _ L) = -1
    rw [reflect_eps hn,if_neg]
    change midpoint n G ≠ 0
    rw [mir]
    change _ ∧ midpoint n E < n at near
    omega
  have a : y E = twice x := if_pos rfl
  have b' : y G = twice z := if_neg ne
  have mv : gAct n .S w M.point = (Theta n G,twice z) := by
    change (Fmap n .S (Theta n E),sF n .S (Theta n E) • spAct w (twice x)) = _
    rw [pe.2.1,pe.2.2,epsE,act_twice]
    simp [z,twice_neg,G]
  have body : (M.orbit w).val = cfg n f y := by
    change {M.point,gAct n .S w M.point} = _
    rw [mv]
    simp [cfg,f,a,b',M,ChordMark.point,ChordMark.chord,E]
  have hf : f ⊆ polyElems n := pair_subset.mpr ⟨he,pe.1⟩
  have ch (P) (hP : P ∈ f) : isChord P=true := by
    simp only [f,Finset.mem_insert,Finset.mem_singleton] at hP
    rcases hP with rfl|rfl <;> rfl
  have pos (P) (hP : P ∈ f) : 0 < plen n P := by
    have s := DNM4AAux.short_of (hf hP) (ch P hP)
    dsimp [DNM4AAux.short] at s
    omega
  have baseClosed : f.image (Ref n .S) = f := by
    simp [f,show Ref n .S E = G from rfl,inv,Finset.pair_comm]
  have closure : gImg n .S w (M.orbit w).val = (M.orbit w).val ↔ spAct w (spAct w x) = x := by
    rw [body,cfg_fixed_iff bij polys hn .S w f hf y,and_iff_right baseClosed]
    constructor
    · intro tr
      have h := tr G (by simp [f])
      rw [inv,a,b',epsG,act_twice] at h
      have h' : twice x = twice (spAct w (spAct w x)) := by
        simpa [z,act_neg,twice_neg] using h
      exact (twice_inj h').symm
    · intro fix P hp
      simp only [f,Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl
      · change y G = _
        simp [b',a,epsE,act_twice,z,twice_neg]
      · simp [inv,a,b',epsG,z,act_twice,act_neg,twice_neg,fix]
  have localFace (fits : 0 ≤ midpoint n E-L ∧ midpoint n E+L ≤ n)
      (comp : IsCompat n f) :
      IsFace n (M.orbit w).val ↔ Signed x ∧ (support x).card=L-1 ∧
        ∀ j, x j=0 ∨ spAct w x j=0 := by
    have apart := cap_apart hn he near.1 near.2 fits pe.1
    rw [body,unitProof_VECC bij polys fz n hn f hf ch comp y]
    constructor
    · rintro ⟨l1,l2⟩
      have h := l1 E (by simp [f])
      rw [a,entry_shape,twice_count] at h
      have hz : Signed z := by
        have b := l1 G (by simp [f]); rw [b',entry_shape] at b; exact b.1
      have d := (cap_pair_L2 E G ne.symm y x z a b' h.1 hz apart pos).mp l2
      exact ⟨h.1,h.2,by simpa [z] using d⟩
    · rintro ⟨sx,size,sep⟩
      have sz : Signed z := by
        intro j
        have u := sx (w.1.symm j)
        cases hh : w.2 j <;> simp [z,spAct,hh] <;> omega
      have cz : (support z).card = (support x).card := by
        have h : support z = support (spAct w x) := by ext i; simp [z,support]
        rw [h,support_spAct]; simp
      refine ⟨?_,(cap_pair_L2 E G ne.symm y x z a b' sx sz apart pos).mpr (by simpa [z] using sep)⟩
      intro P hp
      simp only [f,Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl
      · rw [a,entry_shape,twice_count]; exact ⟨sx,size⟩
      · rw [b',entry_shape,twice_count,cz]; exact ⟨sz,size⟩
  constructor
  · intro h
    have face := h.2.2.1
    have pair : IsFace n {(Theta n E,twice x),(Theta n G,twice z)} := by
      have eq : (M.orbit w).val = {(Theta n E,twice x),(Theta n G,twice z)} := by
        change {M.point,gAct n .S w M.point} = _
        rw [mv] <;> rfl
      exact eq ▸ face
    have comp : IsCompat n f := by
      intro P hp Q hq diff
      simp only [f,Finset.mem_insert,Finset.mem_singleton] at hp hq
      rcases hp with rfl|rfl <;> rcases hq with rfl|rfl
      · exact (diff rfl).elim
      · exact (pair_data bij hn he pe.1 pair).2 diff
      · exact (pair_data bij hn pe.1 he (by simpa [Finset.pair_comm] using pair)).2 diff
      · exact (diff rfl).elim
    have fits := quarter_interval fz hn hf comp near
    obtain ⟨hx,sz,dis⟩ := (localFace fits comp).mp face
    exact ⟨fits,hx,sz,closure.mp h.2.2.2,dis⟩
  · rintro ⟨fits,sx,size,fix,sep⟩
    have comp := compat_apart fz hn f hf ch (cap_apart hn he near.1 near.2 fits pe.1)
    exact ⟨he,near.2.le,(localFace fits comp).mpr ⟨sx,size,sep⟩,closure.mpr fix⟩

/-- The single- and two-chord tests suffice for a configuration of arbitrary size. -/
private theorem cfg_pairs (bij : BIJ) (polys : POLYS) (fz : FZD) {n : ℕ} (hn : 4 ≤ n)
    (f : Finset PE) (hf : f ⊆ polyElems n) (ch : ∀ E ∈ f, isChord E = true)
    (y : PE → Vec n)
    (pairs : ∀ E ∈ f, ∀ G ∈ f, IsFace n {(Theta n E,y E),(Theta n G,y G)}) :
    IsFace n (cfg n f y) := by
  classical
  have hc : IsCompat n f := fun E hE G hG =>
    (pair_data bij hn (hf hE) (hf hG) (pairs E hE G hG)).2
  have localRules (E) (hE : E ∈ f) (G) (hG : G ∈ f) :
      L1 n {E,G} y ∧ L2 n {E,G} y := by
    have sub : ({E,G} : Finset PE) ⊆ f := by simp [hE,hG]
    have localFace : IsFace n (cfg n {E,G} y) := by simpa [cfg] using pairs E hE G hG
    exact (unitProof_VECC bij polys fz n hn _ (sub.trans hf) (fun H h => ch H (sub h))
      (fun H h K k => hc H (sub h) K (sub k)) y).mp localFace
  apply (unitProof_VECC bij polys fz n hn f hf ch hc y).mpr
  exact ⟨fun E he => (localRules E he E he).1 E (by simp),
    fun E he G hg => (localRules E he G hg).2 E (by simp) G (by simp)⟩

theorem chord_flag (bij : BIJ) (polys : POLYS) (fz : FZD) {n : ℕ} (hn : 4 ≤ n)
    (s : Finset (Vec n × Vec n))
    (ch : ∀ p ∈ s, ∃ E ∈ polyElems n, isChord E = true ∧ Theta n E = p.1)
    (pairFace : ∀ p ∈ s, ∀ q ∈ s, IsFace n {p,q}) : IsFace n s := by
  classical
  let f := (polyElems n).filter fun E => ∃ x, (Theta n E,x) ∈ s
  have witness (E) (he : E ∈ f) : ∃ x, (Theta n E,x) ∈ s := (Finset.mem_filter.mp he).2
  let y := fun E => if h : E ∈ f then (witness E h).choose else 0
  have mem (E) (he : E ∈ f) : (Theta n E,y E) ∈ s := by
    simpa [y,he] using (witness E he).choose_spec
  have hf : f ⊆ polyElems n := fun _ h => (Finset.mem_filter.mp h).1
  have chords (E) (he : E ∈ f) : isChord E = true := by
    obtain ⟨G,hG,cG,eq⟩ := ch _ (mem E he)
    exact (show G = E from (bij n hn).2.1 hG (hf he) eq) ▸ cG
  have eq : s = cfg n f y := by
    ext p
    constructor
    · rcases p with ⟨a,x⟩
      intro hp
      obtain ⟨E,hE,_,rfl⟩ := ch _ hp
      have he : E ∈ f := Finset.mem_filter.mpr ⟨hE,x,hp⟩
      have e := (pair_data bij hn hE hE (pairFace _ (mem E he) _ hp)).1 rfl
      exact Finset.mem_image.mpr ⟨E,he,Prod.ext rfl e⟩
    · intro hp
      obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp hp
      exact mem E hE
  rw [eq]
  exact cfg_pairs bij polys fz hn f hf chords y fun E he G hg =>
    pairFace _ (mem E he) _ (mem G hg)

/-- The EE orbit complex is flag, including the empty face. -/
theorem orbit_flag (bij : BIJ) (polys : POLYS) (fz : FZD) (td : TRANSDIM)
    {n : ℕ} (hn : 4 ≤ n) (even : n%2=0) (w : SPerm n) (hw : IsEven w)
    (As : Finset (AtomC n)) (sub : As ⊆ DNM7MS.atomsC n .S w) :
    As ∈ Kc n .S w ↔ ∀ A ∈ As, ∀ B ∈ As, A ≠ B → IsFace n (A.val ∪ B.val) := by
  classical
  have T := td bij polys n hn .S w hw
  rw [mem_Kc, and_iff_right sub,T.1]
  constructor
  · intro h A ha B hb _
    exact subface h (Finset.union_subset (fun _ hp => Finset.mem_biUnion.mpr ⟨A,ha,hp⟩)
      (fun _ hp => Finset.mem_biUnion.mpr ⟨B,hb,hp⟩))
  · intro h
    apply chord_flag bij polys fz hn
    · intro p hp
      obtain ⟨A,ha,hp⟩ := Finset.mem_biUnion.mp hp
      have a := (mem_atomsC A).mp (sub ha)
      obtain ⟨hm,_,fix,_⟩ := Finset.mem_filter.mp a
      obtain ⟨f,hf,hc,u,hu,eq⟩ := (T.1 _).mp hm
      rw [eq] at fix hp
      obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp hp
      exact ⟨E,hf hE,fixed_chords bij polys fz td hn even hw hf hc hu fix E hE,rfl⟩
    · intro p hp q hq
      obtain ⟨A,ha,pa⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨B,hb,qb⟩ := Finset.mem_biUnion.mp hq
      by_cases eq : A = B
      · subst B
        have a := (mem_atomsC A).mp (sub ha)
        exact subface ((T.1 _).mp (Finset.mem_filter.mp a).1) (by simp [pa,qb])
      · exact subface (h A ha B hb eq) (by simp [pa,qb])

section Assembly

/-- The two side tests use both implications for inclusion. This also forces
equal vector labels whenever the two underlying chords coincide. -/
private def SideFit {n : ℕ} (A B : Finset ℕ) (x y : Vec n) : Prop :=
  (B ⊆ A ∨ A ⊆ B ∨ Disjoint B A) ∧
    (B ⊆ A → lsub y x) ∧ (A ⊆ B → lsub x y) ∧ (Disjoint B A → ldisj y x)

private theorem ldisj_comm {n : ℕ} {x y : Vec n} : ldisj x y ↔ ldisj y x := by
  have swap (a b : Vec n) (h : ldisj a b) : ldisj b a := by
    intro i hi eq
    exact h i (by rwa [eq]) eq.symm
  exact ⟨swap x y,swap y x⟩

private theorem sideFit_swap {n : ℕ} {A B : Finset ℕ} {x y : Vec n} :
    SideFit A B x y → SideFit B A y x := by
  rintro ⟨l,le,ge,d⟩
  exact ⟨l.elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h.symm))),
    ge,le,fun dis => ldisj_comm.mp (d dis.symm)⟩

private def paint {n : ℕ} (s : Bool) (x : Vec n) : Vec n := if s then -x else x

private def ChordFit (n : ℕ) (E G : PE) (x y : Vec n) : Prop :=
  ∀ s t : Bool, SideFit (far n E s) (far n G t) (paint s x) (paint t y)

private theorem pair_fit_iff (bij : BIJ) (polys : POLYS) (fz : FZD) {n : ℕ} (hn : 4 ≤ n)
    (E G : PE) (he : E ∈ polyElems n) (hg : G ∈ polyElems n) (che : isChord E=true) (chg : isChord G=true)
    (x y : Vec n) (fe : IsFace n {(Theta n E,twice x)}) (fg : IsFace n {(Theta n G,twice y)}) :
    IsFace n {(Theta n E,twice x),(Theta n G,twice y)} ↔ ChordFit n E G x y := by
  classical
  let f : Finset PE := {E,G}
  let lab' := fun P : PE => if P=E then twice x else twice y
  have hf : f ⊆ polyElems n := by simp [f,he,hg]
  have ch (P) (hp : P ∈ f) : isChord P=true := by
    simp only [f,Finset.mem_insert,Finset.mem_singleton] at hp
    exact hp.elim (fun e => e.symm ▸ che) (fun e => e.symm ▸ chg)
  have E_mem : E ∈ f := by simp [f]
  have G_mem : G ∈ f := by simp [f]
  have setup (same : E=G → x=y) :
      lab' E=twice x ∧ lab' G=twice y ∧ cfg n f lab'={(Theta n E,twice x),(Theta n G,twice y)} := by
    have a : lab' E=twice x := if_pos rfl
    have b : lab' G=twice y := by by_cases eq : G=E <;> simp [lab',eq, *]
    exact ⟨a,b,by simp [cfg,f,a,b]⟩
  constructor
  · intro face
    obtain ⟨ae,ag,body⟩ := setup (fun eq => twice_inj ((pair_data bij hn he hg face).1 eq))
    have comp : IsCompat n f := by
      intro P hp Q hq ne
      simp only [f,Finset.mem_insert,Finset.mem_singleton] at hp hq
      rcases hp with rfl|rfl <;> rcases hq with rfl|rfl
      · exact (ne rfl).elim
      · exact (pair_data bij hn he hg face).2 ne
      · exact (pair_data bij hn hg he (by simpa [Finset.pair_comm] using face)).2 ne
      · exact (ne rfl).elim
    have tests := ((unitProof_VECC bij polys fz n hn f hf ch comp lab').mp (body.symm ▸ face)).2
    intro s t
    have l := DNM4AAux.laminar fz hn hf ch comp E_mem G_mem s t
    have a := tests E E_mem G G_mem s t
    have b := tests G G_mem E E_mem t s
    simp only [ae,ag,lab_twice] at a b
    exact ⟨l,a.1,b.1,a.2⟩
  · intro fit
    have same : E=G → x=y := by
      rintro rfl
      have h := fit false false
      have s : lsub x y := h.2.2.1 (Finset.Subset.refl _)
      have t : lsub y x := h.2.1 (Finset.Subset.refl _)
      funext i
      by_cases hx : x i=0
      · by_cases hy : y i=0
        · exact hx.trans hy.symm
        · exact t i hy
      · exact (s i hx).symm
    obtain ⟨ae,ag,body⟩ := setup same
    have singletonFit (P : PE) (hP : P ∈ f) (z : Vec n) (hface : IsFace n {(Theta n P,twice z)}) :
        L1 n {P} (fun _ => twice z) ∧ ChordFit n P P z z := by
      have hc : IsCompat n {P} := by simp [IsCompat]
      have m : ({P} : Finset PE) ⊆ polyElems n := by simp [hf hP]
      have ch' (Q) (hq : Q ∈ ({P} : Finset PE)) : isChord Q=true := by
        rw [Finset.mem_singleton.mp hq]; exact ch P hP
      have data := (unitProof_VECC bij polys fz n hn _ m ch' hc (fun _ => twice z)).mp
        (by simpa [cfg] using hface)
      refine ⟨data.1,?_⟩
      intro s t
      have l := DNM4AAux.laminar fz hn m ch' hc (Finset.mem_singleton_self P) (Finset.mem_singleton_self P) s t
      have a := data.2 P (by simp) P (by simp) s t
      have b := data.2 P (by simp) P (by simp) t s
      simp only [lab_twice] at a b
      exact ⟨l,a.1,b.1,a.2⟩
    have a := singletonFit E E_mem x fe
    have b := singletonFit G G_mem y fg
    have both (P) (hp : P ∈ f) (Q) (hq : Q ∈ f) (s t : Bool) :
        SideFit (far n P s) (far n Q t) (lab (lab' P) s) (lab (lab' Q) t) := by
      simp only [f,Finset.mem_insert,Finset.mem_singleton] at hp hq
      rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> simp only [ae,ag,lab_twice] <;>
        first | exact a.2 s t | exact fit s t | exact sideFit_swap (fit t s) | exact b.2 s t
    have hc := compat_of_laminar fz hn f hf ch (fun P hp Q hq s t => (both P hp Q hq s t).1)
    rw [← body,unitProof_VECC bij polys fz n hn f hf ch hc]
    constructor
    · intro P hP
      simp only [f,Finset.mem_insert,Finset.mem_singleton] at hP
      rcases hP with rfl|rfl
      · rw [ae]; exact a.1 _ (by simp)
      · rw [ag]; exact b.1 _ (by simp)
    · intro P hp Q hq s t
      have d := both P hp Q hq s t
      exact ⟨d.2.1,d.2.2.2⟩

private def LineFit {n : ℕ} (d : ℤ) (L M : ℕ) (x y : Vec n) : Prop :=
  (d+M ≤ L ∨ d+L ≤ M ∨ (L:ℤ)+M ≤ d) ∧
    (d+M ≤ L → lsub y x) ∧ (d+L ≤ M → lsub x y) ∧ ((L:ℤ)+M ≤ d → ldisj y x)

private def CircleFit (n : ℕ) (a b : ℤ) (L M : ℕ) (x y : Vec n) : Prop :=
  ∀ d : ℤ, d ≡ b-a [ZMOD 4*(n:ℤ)] → -(2*(n:ℤ)) ≤ d → d ≤ 2*n → LineFit |d| L M x y

private theorem abs_unique {n : ℕ} {d d' : ℤ} (hn : 0 < n)
    (hd : -(2*(n:ℤ)) ≤ d ∧ d ≤ 2*n) (hd' : -(2*(n:ℤ)) ≤ d' ∧ d' ≤ 2*n)
    (h : d ≡ d' [ZMOD 4*(n:ℤ)]) : |d| = |d'| := by
  have shifted := h.add_right (2*(n:ℤ))
  change (d+2*n)%(4*(n:ℤ))=(d'+2*n)%(4*(n:ℤ)) at shifted
  have rd (z : ℤ) (lo : 0 ≤ z) (hi : z ≤ 4*n) :
      z%(4*(n:ℤ))=if z=4*n then 0 else z := by
    split
    · rename_i eq; rw [eq,Int.emod_self]
    · exact Int.emod_eq_of_lt lo (by omega)
  rw [rd _ (by omega) (by omega),rd _ (by omega) (by omega)] at shifted
  have alt : d=d' ∨ d= -d' := by split_ifs at shifted <;> omega
  rcases alt with h|h <;> simp [h]

private theorem circle_at {n : ℕ} (hn : 0 < n) {a b d : ℤ} (h : d ≡ b-a [ZMOD 4*(n:ℤ)])
    (bd : -(2*(n:ℤ)) ≤ d ∧ d ≤ 2*n) (L M : ℕ) (x y : Vec n) :
    CircleFit n a b L M x y ↔ LineFit |d| L M x y := by
  constructor
  · exact fun s => s d h bd.1 bd.2
  · intro s z e hl hr
    rw [abs_unique hn ⟨hl,hr⟩ bd (e.trans h.symm)]
    exact s

private def sideMid (n : ℕ) (E : PE) (s : Bool) : ℤ :=
  midpoint n E + if s then 2*(n:ℤ) else 0

private theorem side_mid_start (n : ℕ) (E : PE) (s : Bool) :
    sideMid n E s = 2*DNM4AAux.sideStart n E s+plen n E-3 := by
  cases s <;> simp [sideMid,midpoint,DNM4AAux.sideStart] <;> ring

private theorem side_circle {n : ℕ} (hn : 4 ≤ n) (E G : PE)
    (hE : DNM4AAux.short n E) (hG : DNM4AAux.short n G) (s t : Bool) (x y : Vec n) :
    SideFit (far n E s) (far n G t) x y ↔
    CircleFit n (sideMid n E s) (sideMid n G t) (plen n E) (plen n G) x y := by
  let a := DNM4AAux.sideStart n E s
  let b := DNM4AAux.aligned n E G s t
  let d := (2*b+plen n G)-(2*a+plen n E)
  have bd : -(2*(n:ℤ)) ≤ d ∧ d ≤ 2*n := DNM4AAux.placement hn E G s t
  have mod' : d ≡ sideMid n G t-sideMid n E s [ZMOD 4*(n:ℤ)] := by
    obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp (side_congr (n := n) E G s t)
    apply Int.modEq_iff_dvd.mpr
    refine ⟨k,?_⟩
    simp only [side_mid_start,d,a,b]
    linear_combination 2*hk
  rw [circle_at (by omega) mod' bd]
  rcases DNM4AAux.boxes hn hE hG s t with ⟨le,dis,ge⟩
  have eq1 : far n G t ⊆ far n E s ↔ |d|+plen n G ≤ plen n E := by
    rw [le]
    change a ≤ b ∧ b+plen n G ≤ a+plen n E ↔ _
    by_cases hd : 0 ≤ d
    · rw [abs_of_nonneg hd]; dsimp [d] at *; omega
    · rw [abs_of_neg (by omega : d<0)]; dsimp [d] at *; omega
  have eq2 : far n E s ⊆ far n G t ↔ |d|+plen n E ≤ plen n G := by
    rw [ge]
    change b ≤ a ∧ a+plen n E ≤ b+plen n G ↔ _
    by_cases hd : 0 ≤ d
    · rw [abs_of_nonneg hd]; dsimp [d] at *; omega
    · rw [abs_of_neg (by omega : d<0)]; dsimp [d] at *; omega
  have eq3 : Disjoint (far n G t) (far n E s) ↔ (plen n E:ℤ)+plen n G ≤ |d| := by
    rw [dis]
    change b+plen n G ≤ a ∨ a+plen n E ≤ b ↔ _
    by_cases hd : 0 ≤ d
    · rw [abs_of_nonneg hd]; dsimp [d] at *; omega
    · rw [abs_of_neg (by omega : d<0)]; dsimp [d] at *; omega
  simp only [SideFit,LineFit,eq1,eq2,eq3]

private def echoChord (n : ℕ) (E : PE) (r : Bool) : PE := if r then Ref n .S E else E

private def echoVec {n : ℕ} (w : SPerm n) (E : PE) (x : Vec n) (r : Bool) : Vec n :=
  if r then eps n .S E • spAct w x else x

private def echoPoint {n : ℕ} (w : SPerm n) (E : PE) (x : Vec n) (r : Bool) :=
  (Theta n (echoChord n E r),twice (echoVec w E x r))

private theorem echo_orbit (bij : BIJ) (polys : POLYS) {n : ℕ} (hn : 4 ≤ n)
    (w : SPerm n) (v L : ℕ) (x : Vec n) (he : PE.P v L ∈ polyElems n) :
    ((ChordMark.mk v L (twice x)).orbit w).val =
      (Finset.univ : Finset Bool).image (echoPoint w (.P v L) x) := by
  have p := (polys bij n hn).1 Fold.S (.P v L) he
  have mv : gAct n .S w (Theta n (.P v L),twice x) = echoPoint w (.P v L) x true := by
    apply Prod.ext
    · exact p.2.1
    · funext j
      change (sF n .S (Theta n (.P v L)) • spAct w (twice x)) j = twice (eps n .S (.P v L) • spAct w x) j
      rw [p.2.2,act_twice]
      change _*(2*_) = 2*(_*_)
      ring
  change {(Theta n (.P v L),twice x),gAct n .S w (Theta n (.P v L),twice x)} = _
  rw [mv,show (Finset.univ : Finset Bool) = {false,true} by decide]
  simp [show (Theta n (.P v L),twice x) = echoPoint w (.P v L) x false from rfl]

private theorem orbit_pair_fit (bij : BIJ) (polys : POLYS) (fz : FZD) {n : ℕ} (hn : 4 ≤ n)
    (w : SPerm n) (v L v' M : ℕ) (x y : Vec n)
    (ha : (ChordMark.mk v L (twice x)).Valid w) (hb : (ChordMark.mk v' M (twice y)).Valid w) :
    IsFace n (((ChordMark.mk v L (twice x)).orbit w).val ∪ ((ChordMark.mk v' M (twice y)).orbit w).val) ↔
    ∀ r r' : Bool, ChordFit n (echoChord n (.P v L) r) (echoChord n (.P v' M) r')
      (echoVec w (.P v L) x r) (echoVec w (.P v' M) y r') := by
  classical
  let E := PE.P v L
  let G := PE.P v' M
  let a := ((ChordMark.mk v L (twice x)).orbit w).val
  let b := ((ChordMark.mk v' M (twice y)).orbit w).val
  have data (i l : ℕ) (z : Vec n) (h : (ChordMark.mk i l (twice z)).Valid w) (r : Bool) :
      echoChord n (.P i l) r ∈ polyElems n ∧
        echoPoint w (.P i l) z r ∈ ((ChordMark.mk i l (twice z)).orbit w).val ∧
        isChord (echoChord n (.P i l) r) = true := by
    refine ⟨?_,?_,by cases r <;> rfl⟩
    · cases r
      · exact h.1
      · exact ((polys bij n hn).1 Fold.S _ h.1).1
    · rw [echo_orbit bij polys hn w _ _ _ h.1]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
  have converse (r r' : Bool) : IsFace n {echoPoint w E x r,echoPoint w G y r'} ↔
      ChordFit n (echoChord n E r) (echoChord n G r') (echoVec w E x r) (echoVec w G y r') := by
    have d := data v L x ha r
    have d' := data v' M y hb r'
    exact pair_fit_iff bij polys fz hn _ _ d.1 d'.1 d.2.2 d'.2.2 _ _
      (subface ha.2.2.1 (Finset.singleton_subset_iff.mpr d.2.1))
      (subface hb.2.2.1 (Finset.singleton_subset_iff.mpr d'.2.1))
  have ae : a = Finset.univ.image (echoPoint w E x) := echo_orbit bij polys hn _ _ _ _ ha.1
  have be : b = Finset.univ.image (echoPoint w G y) := echo_orbit bij polys hn _ _ _ _ hb.1
  constructor
  · intro h r r'
    apply (converse r r').mp
    have p := (data v L x ha r).2.1
    have q := (data v' M y hb r').2.1
    exact subface h (by simp [p,q,E,G])
  · intro fit
    apply chord_flag bij polys fz hn
    · intro p hp
      change p ∈ a ∪ b at hp
      rw [ae,be] at hp
      rcases Finset.mem_union.mp hp with h|h
      · obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp h
        have d := data v L x ha r
        exact ⟨_,d.1,d.2.2,rfl⟩
      · obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp h
        have d := data v' M y hb r
        exact ⟨_,d.1,d.2.2,rfl⟩
    · intro p hp q hq
      have ab (p q) (hp : p ∈ a) (hq : q ∈ b) : IsFace n {p,q} := by
        rw [ae] at hp
        rw [be] at hq
        obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hq
        exact (converse r s).mpr (fit r s)
      rcases Finset.mem_union.mp hp with hp|hp <;> rcases Finset.mem_union.mp hq with hq|hq
      · exact subface ha.2.2.1 (by simp [hp,hq])
      · exact ab p q hp hq
      · simpa [Finset.pair_comm] using ab q p hq hp
      · exact subface hb.2.2.1 (by simp [hp,hq])

def reflected {n : ℕ} (w : SPerm n) (r : Bool) (x : Vec n) := if r then spAct w x else x
private def reflectedPos (r : Bool) (z : ℤ) := if r then -z else z
private def posSide (n : ℕ) (r t : Bool) (z : ℤ) := reflectedPos r z + if t then 2*(n:ℤ) else 0

private theorem circle_congr {n : ℕ} {a b a' b' : ℤ} (ha : a ≡ a' [ZMOD 4*(n:ℤ)])
    (hb : b ≡ b' [ZMOD 4*(n:ℤ)]) (L M : ℕ) (x y : Vec n) :
    CircleFit n a b L M x y ↔ CircleFit n a' b' L M x y := by
  have eq := hb.sub ha
  exact ⟨fun h d hd => h d (hd.trans eq.symm),fun h d hd => h d (hd.trans eq)⟩

private def actualSide (r : Bool) (z : ℤ) (t : Bool) := if r && decide (z≠0) then !t else t

private theorem actual_inv (r : Bool) (z : ℤ) (t : Bool) :
    actualSide r z (actualSide r z t) = t := by
  dsimp [actualSide]
  split_ifs <;> simp

private theorem normalize_side {n v L : ℕ} (hn : 4 ≤ n) (w : SPerm n)
    (r t : Bool) (x : Vec n) :
    let E := PE.P v L
    let z := midpoint n E
    let s := actualSide r z t
    sideMid n (echoChord n E r) s ≡ posSide n r t z [ZMOD 4*(n:ℤ)] ∧
      paint s (echoVec w E x r) = paint t (reflected w r x) := by
  dsimp only
  cases r with
  | false => exact ⟨Int.ModEq.refl _,rfl⟩
  | true =>
    by_cases h : midpoint n (.P v L)=0
    · simp [actualSide,echoChord,echoVec,sideMid,posSide,reflectedPos,reflected,
        reflect_midpoint hn,reflect_eps hn,h]
    · cases t <;> simp [actualSide,echoChord,echoVec,sideMid,posSide,reflectedPos,reflected,paint,
        reflect_midpoint hn,reflect_eps hn,h] <;>
        apply Int.modEq_iff_dvd.mpr <;> first | exact ⟨0,by ring1⟩ | exact ⟨-1,by ring1⟩ | exact ⟨1,by ring1⟩

structure QuarterCode (n : ℕ) where
  len : ℕ
  mid : ℤ
  label : Vec n

private theorem normalized_pair (bij : BIJ) (polys : POLYS) (fz : FZD)
    {n v L v' M : ℕ} (hn : 4 ≤ n) (w : SPerm n) (x y : Vec n)
    (ha : (ChordMark.mk v L (twice x)).Valid w) (hb : (ChordMark.mk v' M (twice y)).Valid w) :
    IsFace n (((ChordMark.mk v L (twice x)).orbit w).val ∪ ((ChordMark.mk v' M (twice y)).orbit w).val) ↔
      ∀ r u s t : Bool, CircleFit n (posSide n r s (midpoint n (.P v L))) (posSide n u t (midpoint n (.P v' M)))
        L M (paint s (reflected w r x)) (paint t (reflected w u y)) := by
  let E := PE.P v L
  let G := PE.P v' M
  let z := midpoint n E
  let z' := midpoint n G
  have h (r u s t : Bool) :
      SideFit (far n (echoChord n E r) (actualSide r z s)) (far n (echoChord n G u) (actualSide u z' t))
        (paint (actualSide r z s) (echoVec w E x r)) (paint (actualSide u z' t) (echoVec w G y u)) ↔
      CircleFit n (posSide n r s z) (posSide n u t z') L M (paint s (reflected w r x)) (paint t (reflected w u y)) := by
    have he : DNM4AAux.short n (echoChord n E r) := by cases r <;> exact (DNM1Aux.p_mem.mp ha.1).2
    have hg : DNM4AAux.short n (echoChord n G u) := by cases u <;> exact (DNM1Aux.p_mem.mp hb.1).2
    have a := normalize_side (v := v) (L := L) hn w r s x
    have b' := normalize_side (v := v') (L := M) hn w u t y
    rw [side_circle hn _ _ he hg]
    have len1 : plen n (echoChord n E r) = L := by cases r <;> rfl
    have len2 : plen n (echoChord n G u) = M := by cases u <;> rfl
    rw [len1,len2,a.2,b'.2]
    exact circle_congr a.1 b'.1 _ _ _ _
  rw [orbit_pair_fit bij polys fz hn w v L v' M x y ha hb]
  constructor
  · intro fit r u s t
    exact (h r u s t).mp (fit r u _ _)
  · intro fit r u s t
    simpa only [actual_inv] using (h r u (actualSide r z s) (actualSide u z' t)).mpr (fit r u _ _)

private theorem line_paint {n : ℕ} (d : ℤ) (L M : ℕ) (s : Bool) (x y : Vec n) :
    LineFit d L M (paint s x) (paint s y) ↔ LineFit d L M x y := by
  cases s <;> simp [LineFit,paint,lsub,ldisj]

private theorem coeff_test {n : ℕ} (w : SPerm n) (x y : Vec n) (j : Fin n) :
    (spAct w x j = spAct w y j ↔ x (w.1.symm j)=y (w.1.symm j)) ∧
      (spAct w x j=0 ↔ x (w.1.symm j)=0) := by
  cases s : w.2 j <;> simp [spAct,s]

private theorem line_act {n : ℕ} (d : ℤ) (L M : ℕ) (w : SPerm n) (x y : Vec n) :
    LineFit d L M (spAct w x) (spAct w y) ↔ LineFit d L M x y := by
  have sub (x y : Vec n) : lsub (spAct w x) (spAct w y) ↔ lsub x y := by
    constructor
    · intro h i hi
      have a : spAct w x (w.1 i) ≠ 0 := fun h' => hi (by simpa using (coeff_test w x y (w.1 i)).2.mp h')
      simpa only [Equiv.symm_apply_apply] using (coeff_test w y x _).1.mp (h _ a)
    · intro h j hj
      exact (coeff_test w y x _).1.mpr (h _ (mt (coeff_test w x y _).2.mpr hj))
  have dis : ldisj (spAct w y) (spAct w x) ↔ ldisj y x := by
    constructor
    · intro h i hi eq
      have a : spAct w y (w.1 i) ≠ 0 := fun h' => hi (by simpa using (coeff_test w y x (w.1 i)).2.mp h')
      exact h _ a ((coeff_test w x y _).1.mpr (by simpa using eq))
    · intro h j hj eq
      exact h _ (mt (coeff_test w y x _).2.mpr hj) ((coeff_test w x y _).1.mp eq)
  simp only [LineFit,sub,dis]

private theorem circle_mirror {n : ℕ} (a b : ℤ) (L M : ℕ) (w : SPerm n) (x y : Vec n) :
    CircleFit n (-a) (-b) L M (spAct w x) (spAct w y) ↔ CircleFit n a b L M x y := by
  constructor <;> intro h d hd hl hr
  · have mod' := hd.neg
    rw [neg_sub] at mod'
    have h' := h (-d) (by convert mod' using 1 <;> ring) (by omega) (by omega)
    rwa [abs_neg,line_act] at h'
  · have mod' := hd.neg
    have h' := h (-d) (by convert mod' using 1 <;> ring) (by omega) (by omega)
    simpa [line_act] using h'

private theorem transform_fit {n : ℕ} (a b : ℤ) (L M : ℕ) (w : SPerm n)
    (r s : Bool) (x y : Vec n) :
    CircleFit n (posSide n r s a) (posSide n r s b) L M
      (paint s (reflected w r x)) (paint s (reflected w r y)) ↔ CircleFit n a b L M x y := by
  have shift (a b h : ℤ) (x y : Vec n) : CircleFit n (a+h) (b+h) L M (paint s x) (paint s y) ↔
      CircleFit n a b L M x y := by simp [CircleFit,add_sub_add_right_eq_sub,line_paint]
  unfold posSide
  rw [shift]
  cases r
  · rfl
  · exact circle_mirror a b L M w x y

private def QuarterFit {n : ℕ} (w : SPerm n) (z u : ℤ) (L M : ℕ) (x y : Vec n) : Prop :=
  ∀ r s : Bool, CircleFit n z (posSide n r s u) L M x (paint s (reflected w r y))

private theorem reduce_sides {n : ℕ} (w : SPerm n) (z u : ℤ) (L M : ℕ) (x y : Vec n)
    (fix : spAct w (spAct w y)=y) :
    (∀ r v s t : Bool, CircleFit n (posSide n r s z) (posSide n v t u)
      L M (paint s (reflected w r x)) (paint t (reflected w v y))) ↔ QuarterFit w z u L M x y := by
  constructor
  · intro all r s
    simpa [paint,reflected,posSide,reflectedPos] using all false r false s
  · intro test r v s t
    have h := (transform_fit z (posSide n (r != v) (s != t) u) L M w r s x
      (paint (s != t) (reflected w (r != v) y))).mpr (test (r != v) (s != t))
    have eq : posSide n r s (posSide n (r != v) (s != t) u) ≡ posSide n v t u [ZMOD 4*(n:ℤ)] := by
      cases r <;> cases v <;> cases s <;> cases t <;>
        simp [posSide,reflectedPos] <;> apply Int.modEq_iff_dvd.mpr <;>
        first | exact ⟨0,by ring1⟩ | exact ⟨1,by ring1⟩ | exact ⟨-1,by ring1⟩
    have lab : paint s (reflected w r (paint (s != t) (reflected w (r != v) y))) = paint t (reflected w v y) := by
      cases r <;> cases v <;> cases s <;> cases t <;> simp [paint,reflected,act_neg,fix]
    rw [lab] at h
    exact (circle_congr (Int.ModEq.refl _) eq _ _ _ _).mp h

namespace QuarterCode

private def fourTests {n : ℕ} (w : SPerm n) (C D : QuarterCode n) : Prop :=
  LineFit |D.mid-C.mid| C.len D.len C.label D.label ∧
  LineFit (2*n-|D.mid-C.mid|) C.len D.len C.label (-D.label) ∧
  LineFit (C.mid+D.mid) C.len D.len C.label (spAct w D.label) ∧
  LineFit (2*n-(C.mid+D.mid)) C.len D.len C.label (-(spAct w D.label))

private theorem four_iff {n : ℕ} (hn : 4 ≤ n) (w : SPerm n) (C D : QuarterCode n)
    (hc : 0 ≤ C.mid ∧ C.mid ≤ n) (hd : 0 ≤ D.mid ∧ D.mid ≤ n) :
    QuarterFit w C.mid D.mid C.len D.len C.label D.label ↔ fourTests w C D := by
  have ff : CircleFit n C.mid (posSide n false false D.mid) C.len D.len C.label (paint false (reflected w false D.label)) ↔
      LineFit |D.mid-C.mid| C.len D.len C.label D.label := by
    simpa [posSide,reflectedPos,paint,reflected] using
      (circle_at (n := n) (a := C.mid) (b := D.mid) (by omega) (Int.ModEq.refl _) (by constructor <;> omega)
        C.len D.len C.label D.label)
  have ft : CircleFit n C.mid (posSide n false true D.mid) C.len D.len C.label (paint true (reflected w false D.label)) ↔
      LineFit (2*n-|D.mid-C.mid|) C.len D.len C.label (-D.label) := by
    simp only [posSide,reflectedPos,paint,reflected,Bool.false_eq_true,if_false,if_true]
    by_cases ord : D.mid ≤ C.mid
    · rw [circle_at (by omega) (Int.ModEq.refl _) (by constructor <;> omega)]
      have eq : |D.mid+2*(n:ℤ)-C.mid|=2*n-|D.mid-C.mid| := by
        rw [abs_of_nonneg (by omega),abs_of_nonpos (by omega)]; ring
      rw [eq]
    · have mod' : D.mid-2*(n:ℤ)-C.mid ≡ D.mid+2*n-C.mid [ZMOD 4*(n:ℤ)] :=
        Int.modEq_iff_dvd.mpr ⟨1,by ring⟩
      rw [circle_at (by omega) mod' (by constructor <;> omega)]
      have eq : |D.mid-2*(n:ℤ)-C.mid|=2*n-|D.mid-C.mid| := by
        rw [abs_of_nonpos (by omega),abs_of_nonneg (by omega)]; ring
      rw [eq]
  have tf : CircleFit n C.mid (posSide n true false D.mid) C.len D.len C.label (paint false (reflected w true D.label)) ↔
      LineFit (C.mid+D.mid) C.len D.len C.label (spAct w D.label) := by
    simp only [posSide,reflectedPos,paint,reflected,Bool.false_eq_true,if_false,if_true,add_zero]
    rw [circle_at (by omega) (Int.ModEq.refl _) (by constructor <;> omega),
      abs_of_nonpos (by omega : -D.mid-C.mid ≤ 0),show -(-D.mid-C.mid)=C.mid+D.mid by ring]
  have tt : CircleFit n C.mid (posSide n true true D.mid) C.len D.len C.label (paint true (reflected w true D.label)) ↔
      LineFit (2*n-(C.mid+D.mid)) C.len D.len C.label (-(spAct w D.label)) := by
    simp only [posSide,reflectedPos,paint,reflected,if_true]
    rw [circle_at (by omega) (Int.ModEq.refl _) (by constructor <;> omega),
      abs_of_nonneg (by omega : 0 ≤ -D.mid+2*(n:ℤ)-C.mid),show -D.mid+2*(n:ℤ)-C.mid=2*n-(C.mid+D.mid) by ring]
  constructor
  · exact fun h => ⟨ff.mp (h false false),ft.mp (h false true),tf.mp (h true false),tt.mp (h true true)⟩
  · intro h r s
    cases r <;> cases s
    · exact ff.mpr h.1
    · exact ft.mpr h.2.1
    · exact tf.mpr h.2.2.1
    · exact tt.mpr h.2.2.2

def Admissible {n : ℕ} (C : QuarterCode n) : Prop :=
  (2 ≤ C.len ∧ C.len ≤ n-1) ∧ (0 ≤ C.mid ∧ C.mid < 2*n) ∧ (C.mid+3-C.len)%2=0

noncomputable def mark {n : ℕ} (C : QuarterCode n) : ChordMark n := by
  classical
  exact ⟨if h : ∃ v, PE.P v C.len ∈ polyElems n ∧ midpoint n (.P v C.len)=C.mid
    then h.choose else 0,C.len,twice C.label⟩

private theorem mark_spec {n : ℕ} (hn : 4 ≤ n) (C : QuarterCode n) (h : C.Admissible) :
    C.mark.chord ∈ polyElems n ∧ midpoint n C.mark.chord = C.mid := by
  classical
  have e := (midpoint_chord hn h.1 C.mid h.2.1 h.2.2).exists
  simpa [mark,ChordMark.chord,dif_pos e] using e.choose_spec

private theorem pair_iff_four (bij : BIJ) (polys : POLYS) (fz : FZD) {n : ℕ}
    (hn : 4 ≤ n) (w : SPerm n) (C D : QuarterCode n) (hc : C.Admissible) (hd : D.Admissible)
    (vc : C.mark.Valid w) (vd : D.mark.Valid w) (fix : spAct w (spAct w D.label)=D.label) :
    IsFace n ((C.mark.orbit w).val ∪ (D.mark.orbit w).val) ↔ fourTests w C D := by
  have mc := (mark_spec hn C hc).2
  have md := (mark_spec hn D hd).2
  have h := normalized_pair bij polys fz hn w C.label D.label vc vd
  change (IsFace n ((C.mark.orbit w).val ∪ (D.mark.orbit w).val) ↔
    ∀ r u s t : Bool, CircleFit n (posSide n r s (midpoint n C.mark.chord)) (posSide n u t (midpoint n D.mark.chord))
      C.len D.len (paint s (reflected w r C.label)) (paint t (reflected w u D.label))) at h
  rw [mc,md,reduce_sides w C.mid D.mid C.len D.len C.label D.label fix] at h
  exact h.trans (four_iff hn w C D ⟨hc.2.1.1,mc ▸ vc.2.1⟩ ⟨hd.2.1.1,md ▸ vd.2.1⟩)

private theorem mark_inj {n : ℕ} (hn : 4 ≤ n) {C D : QuarterCode n} (hc : C.Admissible)
    (hd : D.Admissible) (eq : C.mark = D.mark) : C = D := by
  have len : C.len = D.len := congrArg ChordMark.len eq
  have mid : C.mid = D.mid := (mark_spec hn C hc).2.symm.trans
    ((congrArg (fun M : ChordMark n => midpoint n M.chord) eq).trans (mark_spec hn D hd).2)
  have lab : C.label = D.label := twice_inj (congrArg ChordMark.x eq)
  rcases C with ⟨l,z,x⟩
  rcases D with ⟨m,u,y⟩
  change l=m at len
  change z=u at mid
  change x=y at lab
  subst m
  subst u
  subst y
  rfl

private theorem recover_mark {n : ℕ} (hn : 4 ≤ n) (M : ChordMark n) (he : M.chord ∈ polyElems n)
    (x : Vec n) (eq : twice x = M.x) :
    (mk M.len (midpoint n M.chord) x).mark = M := by
  let C := mk M.len (midpoint n M.chord) x
  have shape := DNM1Aux.p_mem.mp he
  have adm : C.Admissible := ⟨shape.2,mid_bounds hn M.chord,by
    change (2*wrep n M.chord+M.len-3+3-M.len)%2=0
    omega⟩
  have spec := mark_spec hn C adm
  have ev := chord_eq_of_midpoint (DNM1Aux.p_mem.mp spec.1).1 shape.1 spec.2
  have hv := (PE.P.inj ev).1
  cases M with
  | mk v L Y =>
    let v' := (mk L (midpoint n (PE.P v L)) x).mark.v
    change ChordMark.mk v' L (twice x) = ⟨v,L,Y⟩
    change v'=v at hv
    rw [hv,eq]

end QuarterCode

variable {p b c e : List ℕ}
local notation "nEE" => L40EEQ.rk p b c e
local notation "W" => stdRep p b c e
local notation "Q" => L40MSQ.QVx p.length b.length c.length (nEE+1)
local notation "V" => L40EEQ.everts p b c e
local notation "At" => DNM7MS.atomsC nEE Fold.S W

private def cutLength (anti : Bool) (A : CutLab p b c anti) :=
  L40MS.lsize (if anti then b else p) A.1 + L40MS.lsize c A.2 + 1

private noncomputable def cutCode (anti : Bool) (A : CutLab p b c anti) : QuarterCode nEE :=
  ⟨cutLength anti A,if anti then (nEE:ℤ) else 0,cutVec p b c e anti A⟩

private def capLength (I : Fin c.length → Option (Bool × Bool)) := L40MSQ.capU c I/2 + 1

private noncomputable def capCode (al : Fin (nEE+1)) (I : Fin c.length → Option (Bool × Bool)) : QuarterCode nEE :=
  ⟨capLength I,(al.val:ℤ)+capLength I,capVec p b c e I⟩

private def cutVertex : (a : Bool) → CutLab p b c a → Q
  | false, A => .N (.F A.1 A.2)
  | true, A => .N (.T A.1 A.2)

private noncomputable def vertexCode : Q → QuarterCode nEE
  | .N (.F a v) => cutCode false (a,v)
  | .N (.T b' v) => cutCode true (b',v)
  | .N (.D _ _ _ _) => ⟨0,0,0⟩
  | .C a I => capCode a I

private theorem code_cut (anti : Bool) (A : CutLab p b c anti) :
    vertexCode (cutVertex (e := e) anti A) = cutCode anti A := by cases anti <;> rfl

theorem cut_mem (even : nEE%2=0) (anti : Bool) (A : CutLab p b c anti) :
    cutVertex (e := e) anti A ∈ V ↔
      2 ≤ cutLength anti A ∧ cutLength anti A ≤ nEE-1 ∧ (cutLength anti A)%2=1 ∧ cutLength anti A < nEE := by
  cases anti <;>
    simp [cutVertex,L40EEQ.everts,L40EEQ.isEVx,L40EEQ.qv,cutLength,L40MS.levF,L40MS.levT] <;> omega

theorem cap_mem (al : Fin (nEE+1)) (I : Fin c.length → Option (Bool × Bool)) :
    L40MSQ.QVx.C al I ∈ V ↔ al.val%2=1 ∧ (L40MSQ.beta c al.val I)%2=1 ∧
      L40MSQ.beta c al.val I < nEE ∧ 2 ≤ L40MSQ.capU c I := by
  simp [L40EEQ.everts,L40EEQ.isEVx,L40EEQ.qv,L40MSQ.beta] <;> omega

variable (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1)
  (hc : ∀ x ∈ c, x%2=0 ∧ 0<x) (he : ∀ x ∈ e, x%2=0 ∧ 0<x)

include hp hb hc he in
private theorem code_admissible (hn : 4 ≤ nEE) (even : nEE%2=0) {q : Q} (hq : q ∈ V) :
    (vertexCode q).Admissible := by
  cases q with
  | N q =>
    have cut (a : Bool) (A : CutLab p b c a) (h : cutVertex (e := e) a A ∈ V) :
        (cutCode (e := e) a A).Admissible := by
      have v := (cut_mem even a A).mp h
      cases a <;> dsimp [QuarterCode.Admissible,cutCode] <;> omega
    cases q with
    | F a v => exact cut false (a,v) hq
    | T d v => exact cut true (d,v) hq
    | D _ _ _ _ => simp [L40EEQ.everts,L40EEQ.isEVx] at hq
  | C al I =>
    have m := (cap_mem al I).mp hq
    have count := capVec_count p b c e hp hb hc he I
    dsimp [QuarterCode.Admissible,vertexCode,capCode,capLength]
    unfold L40MSQ.beta at m
    omega

include hp hb hc he in
private theorem code_valid (bij : BIJ) (polys : POLYS) (fz : FZD) (td : TRANSDIM)
    (hn : 4 ≤ nEE) (even : nEE%2=0) (hw : IsEven W) {q : Q} (hq : q ∈ V) :
    (vertexCode q).mark.Valid W := by
  have spec := QuarterCode.mark_spec hn (vertexCode q) (code_admissible hp hb hc he hn even hq)
  cases q with
  | N q =>
    have cut (a : Bool) (A : CutLab p b c a) (h : cutVertex (e := e) a A ∈ V) :
        (cutCode (e := e) a A).mark.Valid W := by
      let C := cutCode (e := e) a A
      have spec := QuarterCode.mark_spec hn C (by
        rw [show C = vertexCode (cutVertex (e := e) a A) from (code_cut a A).symm]
        exact code_admissible hp hb hc he hn even h)
      have eq := cutVec_eigen p b c e hp hb hc he a A
      have signed := cutVec_signed p b c e a A
      have count := cutVec_count p b c e a A
      have mid : midpoint nEE C.mark.chord = if a then (nEE:ℤ) else 0 := spec.2
      have axis : midpoint nEE C.mark.chord=0 ∨ midpoint nEE C.mark.chord=nEE := by
        cases a
        · exact Or.inl mid
        · exact Or.inr mid
      apply (cut_mark bij polys fz td hn W hw spec.1 axis (twice (cutVec p b c e a A))).mpr
      refine ⟨(entry_shape _).mpr signed,?_,?_⟩
      · change (Finset.univ.filter fun j => twice (cutVec p b c e a A) j ≠ 0).card = cutLength a A-1
        rw [twice_count]
        simpa [support,cutLength] using count
      · change twice (cutVec p b c e a A) = (if midpoint nEE C.mark.chord=0 then (1:ℤ) else -1) •
          spAct W (twice (cutVec p b c e a A))
        rw [mid,act_twice,eq]
        cases a <;> simp [twice_neg,show (nEE:ℤ) ≠ 0 by omega,show nEE ≠ 0 by omega]
    cases q with
    | F a v => exact cut false (a,v) hq
    | T d v => exact cut true (d,v) hq
    | D _ _ _ _ => simp [L40EEQ.everts,L40EEQ.isEVx] at hq
  | C al I =>
    let C := capCode al I
    have m := (cap_mem al I).mp hq
    unfold L40MSQ.beta at m
    have count := capVec_count p b c e hp hb hc he I
    have mid : midpoint nEE C.mark.chord = (al.val:ℤ)+capLength I := spec.2
    have qlen : C.mark.len = L40MSQ.capU c I/2+1 := rfl
    have near : 0 < midpoint nEE C.mark.chord ∧ midpoint nEE C.mark.chord < nEE := by
      rw [mid]; dsimp [capLength]; omega
    apply (cap_mark bij polys fz hn W spec.1 near (capVec p b c e I)).mpr
    have body := cap_valid p b c e hp hb hc he I
    refine ⟨?_,body.1,?_,body.2⟩
    · change 0 ≤ midpoint nEE C.mark.chord-C.mark.len ∧ midpoint nEE C.mark.chord+C.mark.len ≤ nEE
      rw [mid,qlen]; dsimp [capLength]; omega
    · change (Finset.univ.filter fun j => capVec p b c e I j ≠ 0).card = L40MSQ.capU c I/2+1-1
      omega

include hp hb hc he in
private theorem code_surjective (bij : BIJ) (polys : POLYS) (fz : FZD) (td : TRANSDIM)
    (hn : 4 ≤ nEE) (even : nEE%2=0) (hw : IsEven W) (M : ChordMark nEE) (hm : M.Valid W) :
    ∃ q ∈ V, (vertexCode q).mark = M := by
  have shape := marked_shape bij polys fz hn W M hm
  obtain ⟨x,eq,hx⟩ := scale_of_entries M.x shape.1
  let z := midpoint nEE M.chord
  have zz : 0 ≤ z ∧ z ≤ nEE := ⟨(mid_bounds hn M.chord).1,hm.2.1⟩
  have bounds := (DNM1Aux.p_mem.mp hm.1).2
  have parity : (z+3-M.len)%2=0 := by change (2*wrep nEE M.chord+M.len-3+3-M.len)%2=0; omega
  have nz : (support x).card=M.len-1 := by
    have h := shape.2
    rw [eq] at h
    simpa [support,twice] using h
  have recover (q : Q) (l : (vertexCode q).len=M.len) (m : (vertexCode q).mid=z)
      (v : (vertexCode q).label=x) : (vertexCode q).mark=M := by
    let C : QuarterCode nEE := ⟨M.len,z,x⟩
    have e' : vertexCode q = C := by
      cases h : vertexCode q with
      | mk n' z' x' =>
        rw [h] at l m v
        dsimp at l m v
        subst n'
        subst z'
        subst x'
        rfl
    rw [e']
    exact QuarterCode.recover_mark hn M hm.1 x eq.symm
  have findCut (a : Bool) (axis : z = if a then (nEE:ℤ) else 0)
      (eigen : spAct W x = if a then -x else x) :
      ∃ q ∈ V, (vertexCode q).mark = M := by
    obtain ⟨A,aEq⟩ := (cutEquiv p b c e hp hb hc he a).surjective ⟨x,hx,eigen⟩
    have vx : cutVec p b c e a A=x := congrArg Subtype.val aEq
    have len : cutLength a A=M.len := by
      have count := cutVec_count p b c e a A
      rw [vx] at count
      change (support x).card = _ at count
      dsimp [cutLength]
      omega
    refine ⟨cutVertex a A,(cut_mem even a A).mpr ?_,?_⟩
    · cases a <;> simp only [Bool.false_eq_true,if_false,if_true] at axis <;> omega
    · apply recover <;> rw [code_cut]
      · exact len
      · exact axis.symm
      · exact vx
  by_cases axes : z=0 ∨ z=nEE
  · have h : ChordMark.Valid W ⟨M.v,M.len,M.x⟩ := hm
    have cut := ((cut_mark bij polys fz td hn W hw hm.1 axes M.x).mp h).2.2
    change M.x = (if z=0 then (1:ℤ) else -1) • spAct W M.x at cut
    rw [eq,act_twice] at cut
    rcases axes with zero|last
    · apply findCut false zero
      exact (twice_inj (by simpa [zero] using cut)).symm
    · apply findCut true last
      have zne : z≠0 := by omega
      have neg : twice x = twice (-(spAct W x)) := by simpa [zne,twice_neg] using cut
      have h := congrArg Neg.neg (twice_inj neg)
      simpa using h.symm
  · have near : 0 < z ∧ z < nEE := by omega
    have h : (ChordMark.mk M.v M.len (twice x)).Valid W := by rw [← eq]; exact hm
    obtain ⟨fits,_,_,fix,dis⟩ := (cap_mark bij polys fz hn W hm.1 near x).mp h
    obtain ⟨I,vi⟩ := capVec_surjective p b c e hp hb hc he x hx fix dis
    have count := capVec_count p b c e hp hb hc he I
    rw [vi] at count
    change 2*(support x).card = _ at count
    have len : capLength I=M.len := by dsimp [capLength]; omega
    change 0 ≤ z-M.len ∧ z+M.len ≤ nEE at fits
    let al : Fin (nEE+1) := ⟨(z-M.len).toNat,by omega⟩
    have av : (al.val:ℤ) = z-M.len := Int.toNat_of_nonneg fits.1
    have bval : (L40MSQ.beta c al.val I : ℤ) = z+M.len := by
      unfold L40MSQ.beta
      omega
    refine ⟨.C al I,(cap_mem al I).mpr ?_,recover _ len ?_ vi⟩
    · omega
    · change (al.val:ℤ)+capLength I=z
      rw [len]; omega

include hp hb hc he in
private theorem code_injective (hn : 4 ≤ nEE) (even : nEE%2=0) {q r : Q} (hq : q ∈ V) (hr : r ∈ V)
    (eq : (vertexCode q).mark=(vertexCode r).mark) : q=r := by
  have codes := QuarterCode.mark_inj hn (code_admissible hp hb hc he hn even hq)
    (code_admissible hp hb hc he hn even hr) eq
  have cutInj (a : Bool) (A B : CutLab p b c a) (h : cutCode (e := e) a A=cutCode a B) : A=B :=
    (cutEquiv p b c e hp hb hc he a).injective (Subtype.ext (congrArg QuarterCode.label h))
  have capMid (al : Fin (nEE+1)) (I : Fin c.length → Option (Bool × Bool))
      (h : L40MSQ.QVx.C al I ∈ V) :
      0 < (capCode al I).mid ∧ (capCode al I).mid < nEE := by
    have m := (cap_mem al I).mp h
    unfold L40MSQ.beta at m
    dsimp [capCode,capLength]
    omega
  have diff (a : Bool) (A : CutLab p b c a) (al : Fin (nEE+1)) (I : Fin c.length → Option (Bool × Bool))
      (h : L40MSQ.QVx.C al I ∈ V) : cutCode (e := e) a A ≠ capCode al I := by
    intro eq'
    have m := congrArg QuarterCode.mid eq'
    have bounds := capMid al I h
    cases a <;> change _ = (capCode al I).mid at m <;> dsimp only [cutCode] at m <;> omega
  have ft (A : CutLab p b c false) (B : CutLab p b c true) :
      cutCode (e := e) false A ≠ cutCode true B := by
    intro e'
    have m : (0:ℤ)=nEE := congrArg QuarterCode.mid e'
    omega
  cases q with
  | N q =>
    cases q with
    | D _ _ _ _ => simp [L40EEQ.everts,L40EEQ.isEVx] at hq
    | F a v =>
      cases r with
      | C al I => exact (diff false (a,v) al I hr codes).elim
      | N r =>
        cases r with
        | D _ _ _ _ => simp [L40EEQ.everts,L40EEQ.isEVx] at hr
        | T d v' => exact (ft (a,v) (d,v') codes).elim
        | F a' v' => exact congrArg (cutVertex (e := e) false) (cutInj false (a,v) (a',v') codes)
    | T d v =>
      cases r with
      | C al I => exact (diff true (d,v) al I hr codes).elim
      | N r =>
        cases r with
        | D _ _ _ _ => simp [L40EEQ.everts,L40EEQ.isEVx] at hr
        | F a v' => exact (ft (a,v') (d,v) codes.symm).elim
        | T d' v' => exact congrArg (cutVertex (e := e) true) (cutInj true (d,v) (d',v') codes)
  | C al I =>
    cases r with
    | N r =>
      cases r with
      | D _ _ _ _ => simp [L40EEQ.everts,L40EEQ.isEVx] at hr
      | F a v => exact (diff false (a,v) al I hq codes.symm).elim
      | T d v => exact (diff true (d,v) al I hq codes.symm).elim
    | C al' J =>
      have items := capVec_injective p b c e hp hb hc he (congrArg QuarterCode.label codes :
        capVec p b c e I = capVec p b c e J)
      subst J
      have m : (al.val:ℤ)+capLength I=(al'.val:ℤ)+capLength I := congrArg QuarterCode.mid codes
      have al_eq : al = al' := Fin.ext (by omega)
      rw [al_eq]

include hp hb hc he in
private noncomputable def modelMarks (bij : BIJ) (polys : POLYS) (fz : FZD) (td : TRANSDIM)
    (hn : 4 ≤ nEE) (even : nEE%2=0) (hw : IsEven W) :
    {q // q ∈ V} ≃ {M : ChordMark nEE // M.Valid W} :=
  Equiv.ofBijective
    (fun q => ⟨(vertexCode q.val).mark,code_valid hp hb hc he bij polys fz td hn even hw q.property⟩)
    ⟨fun a b eq => Subtype.ext (code_injective hp hb hc he hn even a.property b.property (congrArg Subtype.val eq)),
      fun M => by
        obtain ⟨q,hq,eq⟩ := code_surjective hp hb hc he bij polys fz td hn even hw M.val M.property
        exact ⟨⟨q,hq⟩,Subtype.ext eq⟩⟩

/-- A bijection of the vertex sets preserving the two-atom face test extends to
the two ambient maps in the statement, even when both vertex sets are empty. -/
theorem assemble (bij : BIJ) (polys : POLYS) (fz : FZD) (td : TRANSDIM)
    (hn : 4 ≤ nEE) (even : nEE%2=0) (hw : IsEven W)
    (v : {a // a ∈ At} ≃ {q // q ∈ V})
    (edge : ∀ a b' : {a // a ∈ At}, a ≠ b' →
      (IsFace nEE (a.val.val ∪ b'.val.val) ↔ L40EEQ.eadj p b c e (v a).val (v b').val = true)) :
    ∃ φ : AtomC nEE → Q, ∃ ψ : Q → AtomC nEE,
      (∀ A ∈ At, φ A ∈ V ∧ ψ (φ A) = A) ∧
      (∀ x ∈ V, ψ x ∈ At ∧ φ (ψ x) = x) ∧
      ∀ As : Finset (AtomC nEE), As ⊆ At →
        (As ∈ Kc nEE .S W ↔ As.image φ ∈ L40EEQ.QEE p b c e) := by
  classical
  let φ : AtomC nEE → Q := fun A => if h : A ∈ At then (v ⟨A,h⟩).val
    else .N (.F (fun _ => none) (fun _ => none))
  let ψ : Q → AtomC nEE := fun x => if h : x ∈ V then (v.symm ⟨x,h⟩).val else ⟨∅⟩
  have va (A) (h : A ∈ At) : φ A = (v ⟨A,h⟩).val := dif_pos h
  have vs (x) (h : x ∈ V) : ψ x = (v.symm ⟨x,h⟩).val := dif_pos h
  have left (A) (h : A ∈ At) : φ A ∈ V ∧ ψ (φ A) = A := by
    rw [va A h]
    exact ⟨(v ⟨A,h⟩).property,(vs _ (v ⟨A,h⟩).property).trans
      (congrArg Subtype.val (v.symm_apply_apply ⟨A,h⟩))⟩
  refine ⟨φ,ψ,left,?_,?_⟩
  · intro x h
    rw [vs x h]
    exact ⟨(v.symm ⟨x,h⟩).property,(va _ (v.symm ⟨x,h⟩).property).trans
      (congrArg Subtype.val (v.apply_symm_apply ⟨x,h⟩))⟩
  · intro As sub
    have im : As.image φ ⊆ V := by
      intro x hx
      obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hx
      exact (left A (sub hA)).1
    rw [orbit_flag bij polys fz td hn even W hw As sub]
    simp only [L40EEQ.QEE,Finset.mem_filter,Finset.mem_powerset,and_iff_right im]
    constructor
    · intro h x hx y hy ne
      obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hy
      have ab : A ≠ B := fun eq => ne (congrArg φ eq)
      rw [va A (sub hA),va B (sub hB)]
      exact (edge ⟨A,sub hA⟩ ⟨B,sub hB⟩ (fun eq => ab (congrArg Subtype.val eq))).mp
        (h A hA B hB ab)
    · intro h A hA B hB ab
      have ne : φ A ≠ φ B := by
        intro eq
        exact ab ((left A (sub hA)).2.symm.trans ((congrArg ψ eq).trans (left B (sub hB)).2))
      apply (edge ⟨A,sub hA⟩ ⟨B,sub hB⟩ (fun eq => ab (congrArg Subtype.val eq))).mpr
      rw [← va A (sub hA),← va B (sub hB)]
      exact h _ (Finset.mem_image_of_mem _ hA) _ (Finset.mem_image_of_mem _ hB) ne

def ModelEdges (p b c e : List ℕ) : Prop :=
  ∀ q ∈ L40EEQ.everts p b c e, ∀ r ∈ L40EEQ.everts p b c e, q ≠ r →
    (IsFace (L40EEQ.rk p b c e)
      (((vertexCode (p := p) (b := b) (c := c) (e := e) q).mark.orbit (stdRep p b c e)).val ∪
       ((vertexCode (p := p) (b := b) (c := c) (e := e) r).mark.orbit (stdRep p b c e)).val) ↔
      L40EEQ.eadj p b c e q r = true)

private def Separated {n : ℕ} (x y : Vec n) := ∀ i, x i=0 ∨ y i=0

private theorem sep_iff {n : ℕ} (x y : Vec n) (hx : Signed x) (hy : Signed y) :
    Separated x y ↔ ldisj y x ∧ ldisj (-y) x := by
  constructor
  · intro h
    constructor <;> intro i hi eq <;> have s := h i <;> (try simp only [Pi.neg_apply] at *) <;> omega
  · rintro ⟨a,b⟩ i
    have s := hx i
    have t := hy i
    by_contra! h
    have a' := a i h.2
    have b' := b i (by simpa using h.2)
    simp only [Pi.neg_apply] at b'
    omega

private theorem nested_neg_disj {n : ℕ} (x y : Vec n) (h : lsub x y ∨ lsub y x) : ldisj (-y) x := by
  intro i hi eq
  simp only [Pi.neg_apply] at *
  rcases h with h|h
  · have h' := h i (by omega); omega
  · have h' := h i (by omega); omega

private theorem line_out {n : ℕ} {d : ℤ} {L M : ℕ} (hL : 0<L) (hM : 0<M) (h : (L:ℤ)+M ≤ d)
    (x y : Vec n) : LineFit d L M x y ↔ ldisj y x := by
  simp [LineFit,h,show ¬d+M ≤ L by omega,show ¬d+L ≤ M by omega]

private theorem line_in {n : ℕ} {d : ℤ} {L M : ℕ} (hM : 0<M) (h : d+M ≤ L) (strict : d+L > M)
    (x y : Vec n) : LineFit d L M x y ↔ lsub y x := by
  simp [LineFit,h,not_le.mpr strict,show ¬(L:ℤ)+M ≤ d by omega]

private theorem line_swap {n : ℕ} (d : ℤ) (L M : ℕ) (x y : Vec n) :
    LineFit d L M x y ↔ LineFit d M L y x := by
  have ar : (M:ℤ)+L = L+M := add_comm _ _
  unfold LineFit
  rw [ar,show ldisj x y ↔ ldisj y x from ldisj_comm]
  tauto

private theorem line_zero {n : ℕ} (L M : ℕ) (hL : 0<L) (hM : 0<M) (x y : Vec n) :
    LineFit 0 L M x y ↔ (M ≤ L → lsub y x) ∧ (L ≤ M → lsub x y) := by
  have h : ((M:ℤ)≤L ∨ (L:ℤ)≤M) := le_total _ _
  simp [LineFit,show ¬(L:ℤ)+M≤0 by omega] <;> omega

private theorem lsub_antisymm {n : ℕ} {x y : Vec n} (h : lsub x y) (k : lsub y x) : x=y := by
  funext i
  by_cases x0 : x i=0
  · by_cases y0 : y i=0
    · exact x0.trans y0.symm
    · exact k i y0
  · exact (h i x0).symm

private theorem card_mono_sub {n : ℕ} {x y : Vec n} (h : lsub x y) :
    (support x).card ≤ (support y).card := Finset.card_le_card (by
  intro i hi
  have h' := (Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rwa [h i h']⟩)

private theorem concentric {n : ℕ} {L M : ℕ} (x y : Vec n)
    (hL : L=(support x).card+1) (hM : M=(support y).card+1) (ne : x ≠ y) :
    LineFit 0 L M x y ↔ L ≠ M ∧ (lsub x y ∨ lsub y x) := by
  rw [line_zero L M (by omega) (by omega)]
  constructor
  · rintro ⟨b,a⟩
    refine ⟨fun eq => ne (lsub_antisymm (a eq.le) (b eq.ge)),?_⟩
    rcases le_total L M with le|le
    · exact Or.inl (a le)
    · exact Or.inr (b le)
  · rintro ⟨diff,l|l⟩
    · have h := card_mono_sub l
      exact ⟨fun h' => by omega,fun _ => l⟩
    · have h := card_mono_sub l
      exact ⟨fun _ => l,fun h' => by omega⟩

include hp hb hc he in
private theorem vertex_tests (bij : BIJ) (polys : POLYS) (fz : FZD) (td : TRANSDIM)
    (hn : 4 ≤ nEE) (even : nEE%2=0) (hw : IsEven W) (q r : Q) (hq : q ∈ V) (hr : r ∈ V) :
    IsFace nEE (((vertexCode q).mark.orbit W).val ∪ ((vertexCode r).mark.orbit W).val) ↔
    QuarterCode.fourTests W (vertexCode q) (vertexCode r) := by
  apply QuarterCode.pair_iff_four bij polys fz hn W _ _
    (code_admissible hp hb hc he hn even hq) (code_admissible hp hb hc he hn even hr)
    (code_valid hp hb hc he bij polys fz td hn even hw hq) (code_valid hp hb hc he bij polys fz td hn even hw hr)
  cases r with
  | N r =>
    cases r with
    | F a v =>
      have eq : spAct W (cutVec p b c e false (a,v)) = cutVec p b c e false (a,v) :=
        cutVec_eigen p b c e hp hb hc he false (a,v)
      exact (congrArg (spAct W) eq).trans eq
    | T b' v =>
      have eq := cutVec_eigen p b c e hp hb hc he true (b',v)
      change spAct W (spAct W (cutVec p b c e true (b',v))) = cutVec p b c e true (b',v)
      rw [eq]; simp [act_neg,eq]
    | D _ _ _ _ => simp [L40EEQ.everts,L40EEQ.isEVx] at hr
  | C al I => exact (cap_valid p b c e hp hb hc he I).2.1

private theorem sub_sum {n : ℕ} (x y a : Vec n) (d : Separated x y) :
    lsub (x+y) a ↔ lsub x a ∧ lsub y a := by
  constructor
  · intro h
    constructor <;> intro i hi <;> have di := d i <;> have u := h i <;> simp only [Pi.add_apply] at * <;> omega
  · rintro ⟨h,k⟩ i hi
    have di := d i
    have u := h i
    have v := k i
    simp only [Pi.add_apply] at *; omega

private theorem sep_sum {n : ℕ} (x y a : Vec n) (d : Separated x y) :
    Separated a (x+y) ↔ Separated a x ∧ Separated a y := by
  constructor
  · intro h
    constructor <;> intro i <;> have di := d i <;> have u := h i <;> simp only [Pi.add_apply] at * <;> omega
  · rintro ⟨h,k⟩ i
    have u := h i
    have v := k i
    simp only [Pi.add_apply]; omega

private theorem sep_symm {n : ℕ} {x y : Vec n} (h : Separated x y) : Separated y x := fun i => (h i).symm

private theorem sep_act {n : ℕ} (w : SPerm n) {x y : Vec n} (h : Separated x y) :
    Separated (spAct w x) (spAct w y) := by
  intro j
  exact (h (w.1.symm j)).imp (coeff_test w x y j).2.mpr (coeff_test w y x j).2.mpr

private theorem sub_act {n : ℕ} (w : SPerm n) {x y : Vec n} (h : lsub x y) :
    lsub (spAct w x) (spAct w y) := by
  intro j hj
  exact (coeff_test w y x j).1.mpr (h _ (mt (coeff_test w x y j).2.mpr hj))

include hp hb hc he in
private theorem cut_separated (a d : Bool) (A : CutLab p b c a) (B : CutLab p b c d) :
    Separated (cutVec p b c e a A) (cutVec p b c e d B) ↔
      ∀ (t : Family) (k : Fin (Family.lengths p b c e t).length),
        seedLab p b c e a A t k=none ∨ seedLab p b c e d B t k=none := by
  constructor
  · intro h t k
    have pos := all_lengths_pos p b c e hp hb hc he t k
    have z := h (Family.coord p b c e t k ⟨0,pos⟩)
    simpa only [zero_of_support] using z
  · intro h j
    obtain ⟨⟨t,k,r⟩,rfl⟩ := (Family.coordinates p b c e).surjective j
    exact (h t k).imp (zero_of_support p b c e a A t k r).mpr (zero_of_support p b c e d B t k r).mpr

include hp hb hc he in
private theorem ft_disj (A : CutLab p b c false) (B : CutLab p b c true) :
    Separated (cutVec p b c e false A) (cutVec p b c e true B) ↔ L40MS.disj A.2 B.2=true := by
  rw [cut_separated hp hb hc he]
  simp only [L40MS.disj,decide_eq_true_eq]
  exact ⟨fun h => h .pe,fun h t k => by cases t <;> first | exact h k | exact Or.inl rfl | exact Or.inr rfl⟩

include hp hb hc he in
private theorem cut_avoids (a : Bool) (A : CutLab p b c a) (I : Fin c.length → Option (Bool × Bool)) :
    Separated (cutVec p b c e a A) (itemPart p b c e false I) ↔ L40MSQ.avoids I A.2=true := by
  rw [cut_separated hp hb hc he]
  simp only [L40MSQ.avoids,decide_eq_true_eq]
  have pe (u : Bool) (B : CutLab p b c u) (k : Fin c.length) :
      seedLab p b c e u B .pe k = B.2 k := by cases u <;> rfl
  constructor
  · intro h k
    have hk := h .pe k
    rw [pe,pe] at hk
    change A.2 k = none ∨ (I k).map Prod.fst = none at hk
    simpa [or_comm] using hk
  · intro h t k
    cases t with
    | po | no | ne => exact Or.inr rfl
    | pe =>
      cases a <;>
        change A.2 k = none ∨ (I k).map Prod.fst = none <;>
        simpa [or_comm] using h k

include hp hb hc he in
private theorem cut_contains (a : Bool) (A : CutLab p b c a) (I : Fin c.length → Option (Bool × Bool)) :
    lsub (itemPart p b c e a I) (cutVec p b c e a A) ↔
      (if a then L40MSQ.halfIn I A.2 else L40MSQ.orientIn I A.2) = true := by
  rw [cut_inclusion p b c e (all_lengths_pos p b c e hp hb hc he)]
  cases a <;> simp [itemCut,L40MS.incl,L40MSQ.halfIn,L40MSQ.orientIn,eq_comm]

include hp hb hc he in
private theorem item_disj (I J : Fin c.length → Option (Bool × Bool)) :
    Separated (itemPart p b c e false I) (itemPart p b c e false J) ↔ L40MSQ.disjI I J=true := by
  rw [cut_separated hp hb hc he]
  simp only [L40MSQ.disjI,decide_eq_true_eq]
  constructor
  · intro h k
    have hk := h .pe k
    change (I k).map Prod.fst = none ∨ (J k).map Prod.fst = none at hk
    simpa using hk
  · intro h t k
    cases t with
    | po | no | ne => exact Or.inl rfl
    | pe =>
      change (I k).map Prod.fst = none ∨ (J k).map Prod.fst = none
      simpa using h k

include hp hb hc he in
private theorem item_sub (I J : Fin c.length → Option (Bool × Bool)) :
    lsub (capVec p b c e I) (capVec p b c e J) ↔ L40MSQ.inclI I J=true := by
  let x := capVec p b c e I
  let y := capVec p b c e J
  have di := (cap_valid p b c e hp hb hc he I).2.2
  have dj := (cap_valid p b c e hp hb hc he J).2.2
  have i := cap_parts p b c e hp hb hc he I
  have j := cap_parts p b c e hp hb hc he J
  have both : lsub x y ↔
      lsub (itemPart p b c e false I) (itemPart p b c e false J) ∧
      lsub (itemPart p b c e true I) (itemPart p b c e true J) := by
    rw [← i.1,← i.2,← j.1,← j.2]
    constructor
    · intro h
      have k := sub_act W h
      constructor <;> intro r nz <;>
        have h' := h r <;> have k' := k r <;> have a := di r <;> have b' := dj r <;>
        change x r=0 ∨ spAct W x r=0 at a <;> change y r=0 ∨ spAct W y r=0 at b' <;>
        change spAct W x r≠0 → spAct W y r=spAct W x r at k' <;>
        simp only [Pi.add_apply,Pi.sub_apply] at * <;> dsimp only [x,y] at * <;> omega
    · rintro ⟨a,b'⟩ r nz
      have a' := a r
      have b'' := b' r
      have d := di r
      simp only [Pi.add_apply,Pi.sub_apply] at *
      dsimp only [x,y] at *
      omega
  change lsub x y ↔ _
  rw [both,cut_inclusion p b c e (all_lengths_pos p b c e hp hb hc he),
    cut_inclusion p b c e (all_lengths_pos p b c e hp hb hc he)]
  have inc (a : Bool) :
      (L40MS.incl (itemCut p b c a I).1 (itemCut p b c a J).1=true ∧
       L40MS.incl (itemCut p b c a I).2 (itemCut p b c a J).2=true) ↔
      ∀ k, I k = none ∨ (I k).map (if a then Prod.snd else Prod.fst) =
        (J k).map (if a then Prod.snd else Prod.fst) := by
    simp [L40MS.incl,itemCut]
  rw [inc,inc]
  simp only [if_true,Bool.false_eq_true,if_false,L40MSQ.inclI,decide_eq_true_eq]
  constructor
  · rintro ⟨a,b'⟩ k
    specialize a k
    specialize b' k
    cases hi : I k <;> cases hj : J k <;> simp [hi,hj,Prod.ext_iff] at a b' ⊢ <;> tauto
  · intro h
    constructor <;> intro k <;> rcases h k with u|u <;> simp [u]

include hp hb hc he in
private theorem item_avoids_all (I J : Fin c.length → Option (Bool × Bool)) :
    let x := capVec p b c e I
    let y := capVec p b c e J
    Separated x y ∧ Separated x (spAct W y) ↔ L40MSQ.disjI I J=true := by
  dsimp only
  let x := capVec p b c e I
  let y := capVec p b c e J
  have vi := cap_valid p b c e hp hb hc he I
  have vj := cap_valid p b c e hp hb hc he J
  rw [← item_disj hp hb hc he I J,← (cap_parts p b c e hp hb hc he I).1,
    ← (cap_parts p b c e hp hb hc he J).1]
  rw [sep_sum _ _ _ vj.2.2]
  constructor
  · rintro ⟨a,b'⟩
    have c := sep_act W a
    have d := sep_act W b'
    rw [vj.2.1] at d
    exact ⟨sep_symm ((sep_sum _ _ _ vi.2.2).mpr ⟨sep_symm a,sep_symm d⟩),
      sep_symm ((sep_sum _ _ _ vi.2.2).mpr ⟨sep_symm b',sep_symm c⟩)⟩
  · rintro ⟨a,b'⟩
    exact ⟨sep_symm (((sep_sum _ _ _ vi.2.2).mp (sep_symm a)).1),
      sep_symm (((sep_sum _ _ _ vi.2.2).mp (sep_symm b')).1)⟩

private def FitsEdge (q r : Q) := QuarterCode.fourTests W (vertexCode q) (vertexCode r) ↔
  L40EEQ.eadj p b c e q r = true

include hp hb hc he in
private theorem same_cut_edges (hn : 4 ≤ nEE) (even : nEE%2=0) (a : Bool) (A B : CutLab p b c a)
    (ha : cutVertex (e := e) a A ∈ V) (hb' : cutVertex (e := e) a B ∈ V)
    (ne : cutVertex (e := e) a A ≠ cutVertex a B) :
    FitsEdge (cutVertex (e := e) a A) (cutVertex a B) := by
  let x := cutVec p b c e a A
  let y := cutVec p b c e a B
  let L := cutLength a A
  let M := cutLength a B
  have ba := (cut_mem even a A).mp ha
  have bb := (cut_mem even a B).mp hb'
  have hL : 0<L := by dsimp [L]; omega
  have hM : 0<M := by dsimp [M]; omega
  have remote : (L:ℤ)+M ≤ 2*nEE := by dsimp [L,M]; omega
  have lx : L=(support x).card+1 := congrArg (·+1) (cutVec_count p b c e a A).symm
  have ly : M=(support y).card+1 := congrArg (·+1) (cutVec_count p b c e a B).symm
  have xy : x ≠ y := fun eq => ne (congrArg (cutVertex (e := e) a)
    ((cutEquiv p b c e hp hb hc he a).injective (Subtype.ext eq)))
  have eig : spAct W y = if a then -y else y := cutVec_eigen p b c e hp hb hc he a B
  have four : QuarterCode.fourTests W (cutCode (e := e) a A) (cutCode a B) ↔
      LineFit 0 L M x y ∧ ldisj (-y) x := by
    change (LineFit |_ - _| L M x y ∧ LineFit (2*(nEE:ℤ)-|_ - _|) L M x (-y) ∧
      LineFit (_ + _) L M x (spAct W y) ∧ LineFit (2*(nEE:ℤ)-(_+_)) L M x (-(spAct W y))) ↔ _
    cases a <;> simp [cutCode,QuarterCode.fourTests,eig,line_out hL hM remote,
      show (nEE:ℤ)+nEE = 2*nEE by ring] at * <;> tauto
  have test : QuarterCode.fourTests W (cutCode (e := e) a A) (cutCode a B) ↔
      L≠M ∧ (lsub x y ∨ lsub y x) := by
    rw [four,concentric x y lx ly xy]
    exact ⟨And.left,fun h => ⟨h,nested_neg_disj x y h.2⟩⟩
  have pos := all_lengths_pos p b c e hp hb hc he
  unfold FitsEdge
  rw [code_cut,code_cut]
  rw [test,show lsub x y ↔ _ from cut_inclusion p b c e pos a A B,
    show lsub y x ↔ _ from cut_inclusion p b c e pos a B A]
  cases a <;>
    simp only [cutVertex,L40EEQ.eadj,L40EEQ.nadj,L40EEQ.nrule,L,M,cutLength,L40MS.levF,L40MS.levT,
      Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
      Bool.false_eq_true,if_false,if_true] <;>
    (try clear * -) <;> grind only

include hp hb hc he in
private theorem ft_edges (hn : 4 ≤ nEE) (even : nEE%2=0) (A : CutLab p b c false) (B : CutLab p b c true)
    (ha : cutVertex (e := e) false A ∈ V) (hb' : cutVertex (e := e) true B ∈ V) :
    FitsEdge (cutVertex (e := e) false A) (cutVertex true B) := by
  let x := cutVec p b c e false A
  let y := cutVec p b c e true B
  let L := cutLength false A
  let M := cutLength true B
  have ba := (cut_mem even false A).mp ha
  have bb := (cut_mem even true B).mp hb'
  have dist (xx yy : Vec nEE) : LineFit (nEE:ℤ) L M xx yy ↔ (L+M≤nEE ∧ ldisj yy xx) := by
    have a : ¬(nEE:ℤ)+M ≤ L := by dsimp [L,M]; omega
    have b' : ¬(nEE:ℤ)+L ≤ M := by dsimp [L,M]; omega
    have compare : (L:ℤ)+M ≤ nEE ↔ L+M ≤ nEE := by omega
    simp [LineFit,a,b',compare] <;> tauto
  have eq : spAct W y = -y := cutVec_eigen p b c e hp hb hc he true B
  have test : QuarterCode.fourTests W (cutCode (e := e) false A) (cutCode true B) ↔
      L+M≤nEE ∧ Separated x y := by
    change (LineFit |(nEE:ℤ)-0| L M x y ∧ LineFit (2*(nEE:ℤ)-|(nEE:ℤ)-0|) L M x (-y) ∧
      LineFit (0+(nEE:ℤ)) L M x (spAct W y) ∧ LineFit (2*(nEE:ℤ)-(0+nEE)) L M x (-(spAct W y))) ↔ _
    rw [sep_iff x y (cutVec_signed p b c e _ A) (cutVec_signed p b c e _ B)]
    simp [eq,show 2*(nEE:ℤ)-nEE=nEE by ring,dist] <;> tauto
  unfold FitsEdge
  rw [code_cut,code_cut,test,show Separated x y ↔ _ from ft_disj hp hb hc he A B]
  change (L+M ≤ nEE ∧ L40MS.disj A.2 B.2=true) ↔
    ((decide (L+M ≤ nEE) && L40MS.disj A.2 B.2) || false)=true
  simp only [Bool.or_false,Bool.and_eq_true,decide_eq_true_eq]

private theorem cut_cap_geometry {n : ℕ} (d : ℤ) (L M : ℕ) (x y z : Vec n)
    (hx : Signed x) (hy : Signed y) (hz : Signed z) (hl : 0<L) (hm : 0<M) (far : (M:ℤ) ≤ d) :
    (LineFit d L M x y ∧ LineFit d L M x z ∧ ldisj (-y) x ∧ ldisj (-z) x) ↔
      ((L:ℤ)+M ≤ d ∧ Separated x y ∧ Separated x z) ∨
      (d+M ≤ L ∧ lsub y x ∧ lsub z x) := by
  by_cases outside : (L:ℤ)+M ≤ d
  · rw [line_out hl hm outside,line_out hl hm outside,sep_iff x y hx hy,sep_iff x z hx hz]
    have no : ¬d+M ≤ L := by omega
    simp [outside,no]; tauto
  · by_cases inside : d+M ≤ L
    · have strict : d+L > M := by omega
      rw [line_in hm inside strict,line_in hm inside strict]
      simp only [outside,inside,false_and,false_or,true_and]
      exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,nested_neg_disj x y (Or.inr h.1),
        nested_neg_disj x z (Or.inr h.2)⟩⟩
    · simp [LineFit,outside,inside,show ¬d+L ≤ M by omega]

include hp hb hc he in
private theorem cut_cap_edges (hn : 4 ≤ nEE) (even : nEE%2=0) (a : Bool) (A : CutLab p b c a)
    (al : Fin (nEE+1)) (I : Fin c.length → Option (Bool × Bool))
    (ha : cutVertex (e := e) a A ∈ V) (hi : L40MSQ.QVx.C al I ∈ V) :
    FitsEdge (cutVertex (e := e) a A) (.C al I) := by
  let x := cutVec p b c e a A
  let y := capVec p b c e I
  let z := if a then -(spAct W y) else spAct W y
  let L := cutLength a A
  let M := capLength I
  let u := (al.val:ℤ)+M
  let d := if a then (nEE:ℤ)-u else u
  have valid := cap_valid p b c e hp hb hc he I
  have hx := cutVec_signed p b c e a A
  have hy : Signed y := valid.1
  have hz : Signed z := by
    have h := signed_moved p b c e W hy
    intro i
    have h' := h i
    cases a <;> simp [z] <;> omega
  have ba := (cut_mem even a A).mp ha
  have m := (cap_mem al I).mp hi
  have count := capVec_count p b c e hp hb hc he I
  have beta : (L40MSQ.beta c al.val I:ℤ) = u+M := by
    dsimp [u,M,capLength,L40MSQ.beta]; omega
  have range : (M:ℤ) ≤ u ∧ u+M ≤ nEE := by dsimp [u]; omega
  have hL : 0<L := by dsimp [L]; omega
  have hM : 0<M := by dsimp [M,capLength]; omega
  have far : (M:ℤ) ≤ d := by cases a <;> dsimp [d] <;> omega
  have remote : (L:ℤ)+M ≤ 2*nEE-d := by cases a <;> dsimp [d,L] <;> omega
  have hsum : Separated x y ∧ Separated x z ↔ L40MSQ.avoids I A.2 = true := by
    rw [← cut_avoids hp hb hc he a A I,← (cap_parts p b c e hp hb hc he I).1,sep_sum _ _ _ valid.2.2]
    cases a <;> simp [z,Separated,y,x]
  have hinc : lsub y x ∧ lsub z x ↔
      (if a then L40MSQ.halfIn I A.2 else L40MSQ.orientIn I A.2)=true := by
    rw [← cut_contains hp hb hc he a A I]
    have dz : Separated y z := by cases a <;> simpa [z,Separated,y] using valid.2.2
    rw [← sub_sum y z x dz]
    cases a
    · rw [show y+z = itemPart p b c e false I from (cap_parts p b c e hp hb hc he I).1]
    · rw [show y+z = itemPart p b c e true I by simpa [z,sub_eq_add_neg,y] using (cap_parts p b c e hp hb hc he I).2]
  have four : QuarterCode.fourTests W (cutCode (e := e) a A) (capCode al I) ↔
      LineFit d L M x y ∧ LineFit d L M x z ∧ ldisj (-y) x ∧ ldisj (-z) x := by
    have up : 0 ≤ u := by omega
    have dn : u-nEE ≤ 0 := by omega
    change (LineFit |u-(if a then (nEE:ℤ) else 0)| L M x y ∧
       LineFit (2*nEE-|u-(if a then (nEE:ℤ) else 0)|) L M x (-y) ∧
       LineFit ((if a then (nEE:ℤ) else 0)+u) L M x (spAct W y) ∧
       LineFit (2*nEE-((if a then (nEE:ℤ) else 0)+u)) L M x (-(spAct W y))) ↔ _
    cases a
    · have rr : (L:ℤ)+M ≤ 2*nEE-u := remote
      simp [d,z,abs_of_nonneg up,line_out hL hM rr] <;> tauto
    · have e₁ : -(u-nEE)=nEE-u := by ring
      have e₂ : 2*(nEE:ℤ)-(nEE-u)=nEE+u := by ring
      have e₃ : 2*(nEE:ℤ)-(nEE+u)=nEE-u := by ring
      have rr : (L:ℤ)+M ≤ nEE+u := by dsimp [d] at remote; omega
      simp [d,z,abs_of_nonpos dn,e₁,e₂,e₃,line_out hL hM rr] <;> tauto
  unfold FitsEdge
  rw [code_cut,show vertexCode (L40MSQ.QVx.C al I) = capCode al I from rfl,
    four,cut_cap_geometry d L M x y z hx hy hz hL hM far,hsum,hinc]
  cases a
  · change (((L:ℤ)+M ≤ u ∧ _) ∨ (u+M ≤ L ∧ _)) ↔
      ((decide (L ≤ al.val) && L40MSQ.avoids I A.2) ||
       (decide (L40MSQ.beta c al.val I ≤ L) && L40MSQ.orientIn I A.2))=true
    have eq₁ : (L:ℤ)+M ≤ u ↔ L ≤ al.val := by dsimp [u]; omega
    have eq₂ : u+M ≤ L ↔ L40MSQ.beta c al.val I ≤ L := by omega
    simp only [eq₁,eq₂,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] <;> rfl
  · change (((L:ℤ)+M ≤ nEE-u ∧ _) ∨ (nEE-u+M ≤ L ∧ _)) ↔
      ((decide (L40MSQ.beta c al.val I ≤ nEE-L) && L40MSQ.avoids I A.2) ||
       (decide (nEE-L ≤ al.val) && L40MSQ.halfIn I A.2))=true
    have le : L ≤ nEE := by change cutLength true A ≤ nEE; omega
    have eq₁ : (L:ℤ)+M ≤ nEE-u ↔ L40MSQ.beta c al.val I ≤ nEE-L := by omega
    have eq₂ : (nEE:ℤ)-u+M ≤ L ↔ nEE-L ≤ al.val := by dsimp [u]; omega
    simp only [eq₁,eq₂,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] <;> rfl

include hp hb hc he in
private theorem cap_edges (hn : 4 ≤ nEE) (al bl : Fin (nEE+1)) (I J : Fin c.length → Option (Bool × Bool))
    (ha : L40MSQ.QVx.C al I ∈ V) (hb' : L40MSQ.QVx.C bl J ∈ V)
    (ne : (L40MSQ.QVx.C al I : Q) ≠ .C bl J) :
    FitsEdge (L40MSQ.QVx.C al I) (.C bl J) := by
  let L := capLength I
  let M := capLength J
  let z := (al.val:ℤ)+L
  let u := (bl.val:ℤ)+M
  let x := capVec p b c e I
  let y := capVec p b c e J
  have ba := (cap_mem al I).mp ha
  have bb := (cap_mem bl J).mp hb'
  have ca := capVec_count p b c e hp hb hc he I
  have cb := capVec_count p b c e hp hb hc he J
  have betaA : (L40MSQ.beta c al.val I:ℤ) = z+L := by dsimp [L40MSQ.beta,z,L,capLength]; omega
  have betaB : (L40MSQ.beta c bl.val J:ℤ) = u+M := by dsimp [L40MSQ.beta,u,M,capLength]; omega
  have alphaA : (al.val:ℤ)=z-L := by dsimp [z]; ring
  have alphaB : (bl.val:ℤ)=u-M := by dsimp [u]; ring
  have hL : 0<L := by dsimp [L,capLength]; omega
  have hM : 0<M := by dsimp [M,capLength]; omega
  have near₁ : (L:ℤ)+M ≤ z+u := by omega
  have near₂ : (L:ℤ)+M ≤ 2*nEE-(z+u) := by omega
  have opposite : (L:ℤ)+M ≤ 2*nEE-|u-z| := by
    by_cases h : z≤u
    · rw [abs_of_nonneg (by omega)]; omega
    · rw [abs_of_neg (by omega)]; omega
  have dataI := cap_valid p b c e hp hb hc he I
  have dataJ := cap_valid p b c e hp hb hc he J
  have wy : Signed (spAct W y) := signed_moved p b c e W dataJ.1
  let rest := ldisj (-y) x ∧ ldisj (spAct W y) x ∧ ldisj (-(spAct W y)) x
  have nested (h : lsub x y ∨ lsub y x) : rest := by
    have sep : Separated x (spAct W y) := by
      intro k
      have a : x k=0 ∨ spAct W x k=0 := dataI.2.2 k
      have b' : y k=0 ∨ spAct W y k=0 := dataJ.2.2 k
      rcases h with h|h
      · have := h k; omega
      · have := sub_act W h k; omega
    exact ⟨nested_neg_disj x y h,(sep_iff x (spAct W y) dataI.1 wy).mp sep⟩
  have outside : ldisj y x ∧ rest ↔ L40MSQ.disjI I J=true := by
    have equiv : Separated x y ∧ Separated x (spAct W y) ↔ L40MSQ.disjI I J=true :=
      item_avoids_all hp hb hc he I J
    rw [← equiv]
    change _ ↔ Separated x y ∧ Separated x (spAct W y)
    rw [sep_iff x y dataI.1 dataJ.1,sep_iff x (spAct W y) dataI.1 wy]
    dsimp [rest]; tauto
  have four : QuarterCode.fourTests W (capCode al I) (capCode bl J) ↔ LineFit |u-z| L M x y ∧ rest := by
    change (LineFit |u-z| L M x y ∧ LineFit (2*nEE-|u-z|) L M x (-y) ∧
      LineFit (z+u) L M x (spAct W y) ∧ LineFit (2*nEE-(z+u)) L M x (-(spAct W y))) ↔ _
    rw [line_out hL hM opposite,line_out hL hM near₁,line_out hL hM near₂]
  have order₁ : |u-z|+M ≤ L ↔ al.val ≤ bl.val ∧ L40MSQ.beta c bl.val J ≤ L40MSQ.beta c al.val I := by
    by_cases h : z≤u
    · rw [abs_of_nonneg (by omega)]; omega
    · rw [abs_of_neg (by omega)]; omega
  have order₂ : |u-z|+L ≤ M ↔ bl.val ≤ al.val ∧ L40MSQ.beta c al.val I ≤ L40MSQ.beta c bl.val J := by
    by_cases h : z≤u
    · rw [abs_of_nonneg (by omega)]; omega
    · rw [abs_of_neg (by omega)]; omega
  have order₃ : (L:ℤ)+M ≤ |u-z| ↔ L40MSQ.beta c al.val I ≤ bl.val ∨ L40MSQ.beta c bl.val J ≤ al.val := by
    by_cases h : z≤u
    · rw [abs_of_nonneg (by omega)]; omega
    · rw [abs_of_neg (by omega)]; omega
  have upper : lsub y x ↔ L40MSQ.inclI J I = true := item_sub hp hb hc he J I
  have lower : lsub x y ↔ L40MSQ.inclI I J = true := item_sub hp hb hc he I J
  change QuarterCode.fourTests W (capCode al I) (capCode bl J) ↔ L40MSQ.capcap c al.val I bl.val J = true
  rw [four]
  simp only [L40MSQ.capcap,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_false_iff,
    decide_eq_true_eq,decide_eq_false_iff_not]
  have ends : (al.val ≠ bl.val ∨ L40MSQ.beta c al.val I ≠ L40MSQ.beta c bl.val J) ↔
      ¬ (|u-z|+M ≤ L ∧ |u-z|+L ≤ M) := by rw [order₁,order₂]; omega
  rw [ends,← order₂,← order₁,← order₃]
  by_cases a : |u-z|+M ≤ L
  · by_cases b' : |u-z|+L ≤ M
    · have ends₁ := order₁.mp a
      have ends₂ := order₂.mp b'
      have e₁ : al=bl := Fin.ext (by omega)
      have fail : ¬(LineFit |u-z| L M x y ∧ rest) := by
        rintro ⟨h,_⟩
        have xy := lsub_antisymm (h.2.2.1 b') (h.2.1 a)
        have ie := capVec_injective p b c e hp hb hc he xy
        exact ne (by rw [e₁,ie])
      simp only [a,b',true_and,not_true_eq_false,false_and,iff_false]; exact fail
    · have no : ¬(L:ℤ)+M ≤ |u-z| := by omega
      rw [line_in hM a (lt_of_not_ge b')]
      simp only [a,b',no,and_false,not_false_eq_true,true_and,false_and,false_or,or_false]
      exact ⟨fun h => upper.mp h.1,fun h => ⟨upper.mpr h,nested (Or.inr (upper.mpr h))⟩⟩
  · by_cases b' : |u-z|+L ≤ M
    · have no : ¬(L:ℤ)+M ≤ |u-z| := by omega
      rw [line_swap,line_in hL b' (lt_of_not_ge a)]
      simp only [a,b',no,false_and,not_false_eq_true,true_and,false_or,or_false]
      exact ⟨fun h => lower.mp h.1,fun h => ⟨lower.mpr h,nested (Or.inl (lower.mpr h))⟩⟩
    · by_cases o : (L:ℤ)+M ≤ |u-z|
      · rw [line_out hL hM o,outside]
        simp [a,b',o]
      · simp [LineFit,a,b',o]

include hp hb hc he in
theorem modelEdges (bij : BIJ) (polys : POLYS) (fz : FZD) (td : TRANSDIM)
    (hn : 4 ≤ nEE) (even : nEE%2=0) (hw : IsEven W) : ModelEdges p b c e := by
  classical
  have tests := vertex_tests hp hb hc he bij polys fz td hn even hw
  have swap (q r : Q) (hq : q ∈ V) (hr : r ∈ V) (fit : FitsEdge q r)
      (adj : L40EEQ.eadj p b c e q r = L40EEQ.eadj p b c e r q) : FitsEdge r q := by
    unfold FitsEdge at *
    rw [← tests r q hr hq,Finset.union_comm,tests q r hq hr,fit,adj]
  intro q hq r hr diff
  apply (tests q r hq hr).trans
  change FitsEdge q r
  cases q with
  | N q =>
    cases q with
    | D _ _ _ _ => simp [L40EEQ.everts,L40EEQ.isEVx] at hq
    | F a v =>
      cases r with
      | C al I => exact cut_cap_edges hp hb hc he hn even false (a,v) al I hq hr
      | N r =>
        cases r with
        | D _ _ _ _ => simp [L40EEQ.everts,L40EEQ.isEVx] at hr
        | F a' v' => exact same_cut_edges hp hb hc he hn even false (a,v) (a',v') hq hr diff
        | T b' v' => exact ft_edges hp hb hc he hn even (a,v) (b',v') hq hr
    | T b' v =>
      cases r with
      | C al I => exact cut_cap_edges hp hb hc he hn even true (b',v) al I hq hr
      | N r =>
        cases r with
        | D _ _ _ _ => simp [L40EEQ.everts,L40EEQ.isEVx] at hr
        | F a v' =>
          apply swap _ _ hr hq (ft_edges hp hb hc he hn even (a,v') (b',v) hr hq)
          simp [L40EEQ.eadj,L40EEQ.nadj,Bool.or_comm]
        | T d v' => exact same_cut_edges hp hb hc he hn even true (b',v) (d,v') hq hr diff
  | C al I =>
    cases r with
    | C bl J => exact cap_edges hp hb hc he hn al bl I J hq hr diff
    | N r =>
      cases r with
      | D _ _ _ _ => simp [L40EEQ.everts,L40EEQ.isEVx] at hr
      | F a v => exact swap _ _ hr hq (cut_cap_edges hp hb hc he hn even false (a,v) al I hr hq) rfl
      | T b' v => exact swap _ _ hr hq (cut_cap_edges hp hb hc he hn even true (b',v) al I hr hq) rfl

include hp hb hc he in
theorem assemble_codes (bij : BIJ) (polys : POLYS) (fz : FZD) (td : TRANSDIM)
    (hn : 4 ≤ nEE) (even : nEE%2=0) (hw : IsEven W) (edges : ModelEdges p b c e) :
    ∃ φ : AtomC nEE → Q, ∃ ψ : Q → AtomC nEE,
      (∀ A ∈ At, φ A ∈ V ∧ ψ (φ A) = A) ∧
      (∀ x ∈ V, ψ x ∈ At ∧ φ (ψ x) = x) ∧
      ∀ As : Finset (AtomC nEE), As ⊆ At →
        (As ∈ Kc nEE .S W ↔ As.image φ ∈ L40EEQ.QEE p b c e) := by
  let v := (modelMarks hp hb hc he bij polys fz td hn even hw).trans
    (ChordMark.orbit_equiv bij polys fz td hn even W hw)
  apply assemble bij polys fz td hn even hw v.symm
  intro A B ne
  let q := v.symm A
  let r := v.symm B
  have e := edges q.val q.property r.val r.property (fun eq => ne
    (v.symm.injective (Subtype.ext eq)))
  have hA : (v q).val.val = A.val.val := congrArg (fun a : {a // a ∈ At} => a.val.val) (v.apply_symm_apply A)
  have hB : (v r).val.val = B.val.val := congrArg (fun a : {a // a ∈ At} => a.val.val) (v.apply_symm_apply B)
  change (IsFace nEE ((v q).val.val ∪ (v r).val.val) ↔ _) at e
  rwa [hA,hB] at e

end Assembly

end

end DNM7EEAux

theorem unitProof_EEMODEL : DNM7EE.EEMODEL := by
  classical
  intro bij polys fz td p b c e hp hb hc he even parity hn
  have hw := DNM7EEAux.std_even p b c e (fun x hx => by have := hb x hx; omega)
    (fun x hx => (he x hx).2) parity
  apply DNM7EEAux.assemble_codes hp hb hc he bij polys fz td hn even hw
  exact DNM7EEAux.modelEdges hp hb hc he bij polys fz td hn even hw
