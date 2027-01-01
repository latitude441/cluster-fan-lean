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
public import Mathlib.Tactic
public import Library.StepsL1l.M042
public import Library.StepsL1l.M075

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace DNM6CAux

open DNM1 DNM2 DNM4A DNM5 DNM6C L40VVNQ

/-- The start of a block, counted from the beginning of its list of lengths. -/
private def startAt (L : List ℕ) (k : ℕ) := (L.take k).sum

private theorem startAt_succ (L : List ℕ) (k : Fin L.length) :
    startAt L (k.val+1) = startAt L k.val + L[k.val] := by
  induction L with
  | nil => exact Fin.elim0 k
  | cons l L ih =>
    cases k using Fin.cases with
    | zero => simp [startAt]
    | succ i => simpa [startAt,Fin.val_succ,Nat.add_assoc] using congrArg (l + ·) (ih i)

private theorem startAt_mono (L : List ℕ) {a b : ℕ} (hab : a ≤ b) :
    startAt L a ≤ startAt L b := by
  induction L generalizing a b with
  | nil => simp [startAt]
  | cons l L ih =>
    cases a with
    | zero => simp [startAt]
    | succ a =>
      cases b with
      | zero => omega
      | succ b => simpa [startAt] using Nat.add_le_add_left (ih (Nat.le_of_succ_le_succ hab)) l

private theorem block_bound (L : List ℕ) (k : Fin L.length) :
    startAt L k.val + L[k.val] ≤ L.sum := by
  rw [← startAt_succ]
  simpa [startAt] using startAt_mono L (show k.val+1 ≤ L.length from k.isLt)

private theorem starts_strict {L : List ℕ} (pos : ∀ x ∈ L, 0 < x)
    {i j : Fin L.length} (h : i < j) : startAt L i.val < startAt L j.val := by
  have hle := startAt_mono L (show i.val + 1 ≤ j.val from h)
  rw [startAt_succ] at hle
  have := pos _ (List.getElem_mem (l := L) i.isLt)
  omega

private theorem block_index_unique {L : List ℕ} (pos : ∀ x ∈ L, 0 < x)
    {k j : Fin L.length} {r : ℕ} (hr : r < L[k.val])
    (eq : startAt L k.val + r = startAt L j.val) : j = k ∧ r = 0 := by
  rcases lt_trichotomy j k with h|rfl|h
  · have := starts_strict pos h
    omega
  · exact ⟨rfl,by omega⟩
  · have hle := startAt_mono L (show k.val + 1 ≤ j.val from h)
    rw [startAt_succ] at hle
    omega

private theorem start_lt_sum {L : List ℕ} (pos : ∀ x ∈ L, 0 < x) (k : Fin L.length) :
    startAt L k.val < L.sum := by
  have := block_bound L k
  have := pos _ (List.getElem_mem (l := L) k.isLt)
  omega

private theorem sign_count (po no pe ne : List ℕ)
    (hp : ∀ x ∈ no, 0 < x) (he : ∀ x ∈ ne, 0 < x) :
    (Finset.univ.filter fun j => stdSign po no pe ne j = true).card = no.length + ne.length := by
  classical
  let n := rk po no pe ne
  let f : Fin no.length → Fin n := fun k =>
    ⟨po.sum + startAt no k.val, by dsimp [n,rk]; have := start_lt_sum hp k; omega⟩
  let g : Fin ne.length → Fin n := fun k =>
    ⟨po.sum + no.sum + pe.sum + startAt ne k.val, by dsimp [n,rk]; have := start_lt_sum he k; omega⟩
  have emb {L : List ℕ} (pos : ∀ x ∈ L, 0 < x) {a b : Fin L.length}
      (eq : startAt L a.val = startAt L b.val) : a = b := by
    rcases lt_trichotomy a b with h|h|h
    · have := starts_strict pos h; omega
    · exact h
    · have := starts_strict pos h; omega
  have fi : Function.Injective f := by
    intro i j eq
    apply emb hp
    exact Nat.add_left_cancel (congrArg Fin.val eq)
  have gi : Function.Injective g := by
    intro i j eq
    apply emb he
    exact Nat.add_left_cancel (congrArg Fin.val eq)
  have sets : (Finset.univ.filter fun j => stdSign po no pe ne j = true) =
      Finset.univ.image f ∪ Finset.univ.image g := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,stdSign,decide_eq_true_eq,Finset.mem_union,
      Finset.mem_image,exists_const]
    constructor
    · rintro (⟨k,h⟩|⟨k,h⟩)
      · exact Or.inl ⟨k,Fin.ext h.symm⟩
      · exact Or.inr ⟨k,Fin.ext h.symm⟩
    · rintro (⟨k,h⟩|⟨k,h⟩)
      · exact Or.inl ⟨k,(congrArg Fin.val h).symm⟩
      · exact Or.inr ⟨k,(congrArg Fin.val h).symm⟩
  have dis : Disjoint (Finset.univ.image f) (Finset.univ.image g) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hx'
    have e := congrArg Fin.val eq
    change po.sum + no.sum + pe.sum + startAt ne j.val = po.sum + startAt no i.val at e
    have := start_lt_sum hp i
    omega
  rw [sets,Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ fi,
    Finset.card_image_of_injective _ gi]
  simp

private abbrev BlockPos (L : List ℕ) := (k : Fin L.length) × Fin L[k.val]

private def posVal (L : List ℕ) (p : BlockPos L) : Fin L.sum :=
  ⟨startAt L p.1.val + p.2.val, by have := block_bound L p.1; have := p.2.isLt; omega⟩

private theorem posVal_inj (L : List ℕ) : Function.Injective (posVal L) := by
  rintro ⟨k,i⟩ ⟨j,r⟩ eq
  have e := congrArg Fin.val eq
  change startAt L k.val + i.val = startAt L j.val + r.val at e
  have hi := i.isLt
  have hr := r.isLt
  rcases lt_trichotomy k j with h|rfl|h
  · have le := startAt_mono L (show k.val+1 ≤ j.val from h)
    rw [startAt_succ] at le
    omega
  · have : i = r := Fin.ext (by omega)
    subst r
    rfl
  · have le := startAt_mono L (show j.val+1 ≤ k.val from h)
    rw [startAt_succ] at le
    omega

private theorem posVal_surj (L : List ℕ) : Function.Surjective (posVal L) := by
  induction L with
  | nil => intro j; exact Fin.elim0 j
  | cons m L ih =>
    intro j
    by_cases h : j.val < m
    · exact ⟨⟨0,⟨j.val,h⟩⟩,Fin.ext (by change 0 + j.val = j.val; omega)⟩
    · have bound := j.isLt
      simp only [List.sum_cons] at bound
      obtain ⟨⟨k,i⟩,eq⟩ := ih ⟨j.val-m,by omega⟩
      refine ⟨⟨k.succ,i⟩,Fin.ext ?_⟩
      have e := congrArg Fin.val eq
      change startAt L k.val + i.val = j.val - m at e
      change (m + startAt L k.val) + i.val = j.val
      omega

noncomputable def positions (L : List ℕ) : BlockPos L ≃ Fin L.sum :=
  Equiv.ofBijective _ ⟨posVal_inj L,posVal_surj L⟩

private abbrev RowPos (po no pe ne : List ℕ) :=
  ((BlockPos po ⊕ BlockPos no) ⊕ BlockPos pe) ⊕ BlockPos ne

private noncomputable def rowCoords (po no pe ne : List ℕ) :
    RowPos po no pe ne ≃ Fin (rk po no pe ne) :=
  ((((((positions po).sumCongr (positions no)).trans finSumFinEquiv).sumCongr
    (positions pe)).trans finSumFinEquiv).sumCongr (positions ne)).trans finSumFinEquiv

theorem std_even (po no pe ne : List ℕ) (ho : ∀ x ∈ no, x % 2 = 1)
    (he : ∀ x ∈ ne, x % 2 = 0 ∧ 0 < x) (par : (no.length + ne.length) % 2 = 0) :
    IsEven (stdRep po no pe ne) := by
  change (Finset.univ.filter fun j => stdSign po no pe ne j = true).card % 2 = 0
  rw [sign_count po no pe ne (fun x hx => by have := ho x hx; omega) (fun x hx => (he x hx).2)]
  exact par

private def consCoord (l : ℕ) (T : List ℕ) : Fin l ⊕ Fin T.sum ≃ Fin (l::T).sum :=
  finSumFinEquiv.trans (finCongr List.sum_cons.symm)

private theorem perm_coord (l : ℕ) (T : List ℕ) (x : Fin l ⊕ Fin T.sum) :
    blockPerm (l::T) (consCoord l T x) = consCoord l T (Equiv.sumCongr (finRotate l) (blockPerm T) x) := by
  change (finCongr List.sum_cons.symm) (finSumFinEquiv
    ((Equiv.sumCongr (finRotate l) (blockPerm T)) (finSumFinEquiv.symm
      ((finCongr List.sum_cons.symm).symm ((finCongr List.sum_cons.symm) (finSumFinEquiv x)))))) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply] <;> rfl

private theorem perm_inside (P T : List ℕ) {m : ℕ} (r : Fin m)
    (j : Fin (P ++ m :: T).sum) (hj : j.val = P.sum + r.val) :
    (blockPerm (P ++ m :: T) j).val = P.sum + (finRotate m r).val := by
  induction P with
  | nil =>
    have h : j = consCoord m T (.inl r) := by
      apply Fin.ext
      change j.val = r.val
      simpa using hj
    change (blockPerm (m::T) j).val = 0 + _
    rw [h,perm_coord,zero_add] <;> rfl
  | cons l P ih =>
    let j' : Fin (P ++ m :: T).sum := ⟨P.sum + r.val,by simp; omega⟩
    have h : j = consCoord l (P ++ m :: T) (.inr j') := by
      apply Fin.ext
      change j.val = l + j'.val
      simpa [j',Nat.add_assoc] using hj
    change (blockPerm (l :: (P ++ m :: T)) j).val = (l+P.sum) + _
    rw [h,perm_coord]
    change l + (blockPerm (P ++ m :: T) j').val = _
    rw [ih j' rfl,Nat.add_assoc]

private theorem split_block (L : List ℕ) (k : Fin L.length) :
    L.take k.val ++ L[k.val] :: L.drop (k.val+1) = L := by
  induction L with
  | nil => exact Fin.elim0 k
  | cons l L ih =>
    cases k using Fin.cases with
    | zero => rfl
    | succ i => simpa using congrArg (l :: ·) (ih i)

private def blockCoord {b m n : ℕ} (h : b + m ≤ n) (r : Fin m) : Fin n :=
  ⟨b+r.val,by have := r.isLt; omega⟩

private theorem std_shift (po no pe ne P T : List ℕ) {m b : ℕ}
    (eq : rowLens po no pe ne = P ++ m :: T) (eb : b = P.sum)
    (h : b + m ≤ rk po no pe ne) (r : Fin m) :
    (stdPerm po no pe ne) (blockCoord h r) = blockCoord h (finRotate m r) := by
  have calcPerm (L : List ℕ) (e : L = P ++ m :: T) (j : Fin L.sum)
      (v : j.val = b + r.val) : (blockPerm L j).val = b + (finRotate m r).val := by
    subst L b
    exact perm_inside P T r j v
  apply Fin.ext
  exact calcPerm _ eq _ rfl

/-- On a signed block these two equations describe the entire action,
including the sign on the edge which closes the cycle. -/
private structure SignedBlock {n : ℕ} (w : SPerm n) (m : ℕ) (neg : Bool) where
  coord : Fin m → Fin n
  shift : ∀ i, w.1 (coord i) = coord (finRotate m i)
  sign : ∀ i, w.2 (coord i) = (neg && decide (i.val = 0))

private def neBlock (po no pe ne : List ℕ) (hn : ∀ x ∈ no, 0 < x)
    (he : ∀ x ∈ ne, 0 < x) (k : Fin ne.length) :
    SignedBlock (stdRep po no pe ne) ne[k.val] true := by
  let b := po.sum + no.sum + pe.sum + startAt ne k.val
  have bound : b + ne[k.val] ≤ rk po no pe ne := by
    dsimp [b,rk]; have := block_bound ne k; omega
  refine ⟨blockCoord bound, ?_, ?_⟩
  · apply std_shift po no pe ne (po ++ no ++ pe ++ ne.take k.val) (ne.drop (k.val+1))
    · simp only [rowLens,List.append_assoc,split_block]
    · simp [b,startAt,Nat.add_assoc]
  · intro r
    simp only [stdRep,stdSign,Bool.true_and]
    rw [decide_eq_decide]
    change ((∃ j : Fin no.length, b + r.val = po.sum + startAt no j.val) ∨
        ∃ j : Fin ne.length, b + r.val = po.sum + no.sum + pe.sum + startAt ne j.val) ↔ _
    constructor
    · rintro (⟨j,eq⟩|⟨j,eq⟩)
      · have := start_lt_sum hn j; dsimp [b] at eq; omega
      · have hr := r.isLt
        exact (block_index_unique he hr (by dsimp [b] at eq; omega : startAt ne k.val + r.val = startAt ne j.val)).2
    · intro eq
      exact Or.inr ⟨k,by simp [b,eq]⟩

theorem SignedBlock.next {n m : ℕ} {w : SPerm n} {neg : Bool}
    (B : SignedBlock w m neg) (v : Vec n) (i : Fin m) :
    spAct w v (B.coord (finRotate m i)) =
      (if neg && decide ((finRotate m i).val = 0) then -1 else 1) * v (B.coord i) := by
  unfold spAct
  rw [B.sign,← B.shift,w.1.symm_apply_apply]

private theorem pos_block_shift (po no pe ne P T : List ℕ) {m : ℕ}
    (h : rowLens po no pe ne = P ++ m :: T) (f : Fin m → Fin (rk po no pe ne))
    (offset : ∀ r, (f r).val = P.sum + r.val) (r : Fin m) :
    (stdPerm po no pe ne) (f r) = f (finRotate m r) := by
  have bound : P.sum + m ≤ rk po no pe ne := by
    have := congrArg List.sum h
    simp only [rowLens,List.sum_append,List.sum_cons,rk] at *
    omega
  have eq (j : Fin m) : f j = blockCoord bound j := Fin.ext (offset _)
  rw [eq,eq (finRotate m r)]
  exact std_shift po no pe ne P T h rfl bound r

private noncomputable def poBlock (po no pe ne : List ℕ) (ho : ∀ x ∈ no, 0 < x) (k : Fin po.length) :
    SignedBlock (stdRep po no pe ne) po[k.val] false := by
  let f (r : Fin po[k.val]) := rowCoords po no pe ne (.inl (.inl (.inl ⟨k,r⟩)))
  have offset (r) : (f r).val = startAt po k.val + r.val := rfl
  refine ⟨f,?_,?_⟩
  · apply pos_block_shift po no pe ne (po.take k.val) (po.drop (k.val+1) ++ no ++ pe ++ ne)
    · simpa only [rowLens,List.append_assoc,List.cons_append] using
        congrArg (fun a => a ++ no ++ pe ++ ne) (split_block po k).symm
    · exact offset
  · intro r
    have := block_bound po k
    have := r.isLt
    simp only [stdRep,stdSign,offset,Bool.false_and,decide_eq_false_iff_not,not_or,not_exists]
    constructor <;> intro j <;> omega

private noncomputable def noBlock (po no pe ne : List ℕ) (ho : ∀ x ∈ no, 0 < x) (k : Fin no.length) :
    SignedBlock (stdRep po no pe ne) no[k.val] true := by
  let f (r : Fin no[k.val]) := rowCoords po no pe ne (.inl (.inl (.inr ⟨k,r⟩)))
  have offset (r) : (f r).val = po.sum + (startAt no k.val + r.val) := rfl
  refine ⟨f,?_,?_⟩
  · apply pos_block_shift po no pe ne (po ++ no.take k.val) (no.drop (k.val+1) ++ pe ++ ne)
    · simpa only [rowLens,List.append_assoc,List.cons_append] using
        congrArg (fun a => po ++ a ++ pe ++ ne) (split_block no k).symm
    · intro r; simp [offset,startAt,Nat.add_assoc]
  · intro r
    simp only [stdRep,stdSign,Bool.true_and,decide_eq_decide,offset]
    change ((∃ j : Fin no.length, _ = po.sum + startAt no j.val) ∨
      ∃ j : Fin ne.length, _ = po.sum + no.sum + pe.sum + startAt ne j.val) ↔ _
    constructor
    · rintro (⟨j,eq⟩|⟨j,eq⟩)
      · exact (block_index_unique ho r.isLt (Nat.add_left_cancel eq)).2
      · have := block_bound no k; have := r.isLt; omega
    · intro eq; exact Or.inl ⟨k,by simp [eq]⟩

private noncomputable def peBlock (po no pe ne : List ℕ) (ho : ∀ x ∈ no, 0 < x) (k : Fin pe.length) :
    SignedBlock (stdRep po no pe ne) pe[k.val] false := by
  let f (r : Fin pe[k.val]) := rowCoords po no pe ne (.inl (.inr ⟨k,r⟩))
  have offset (r) : (f r).val = po.sum + no.sum + (startAt pe k.val + r.val) := rfl
  refine ⟨f,?_,?_⟩
  · apply pos_block_shift po no pe ne (po ++ no ++ pe.take k.val) (pe.drop (k.val+1) ++ ne)
    · simpa only [rowLens,List.append_assoc,List.cons_append] using
        congrArg (fun a => po ++ no ++ a ++ ne) (split_block pe k).symm
    · intro r; simp [offset,startAt,Nat.add_assoc]
  · intro r
    simp only [stdRep,stdSign,Bool.false_and,decide_eq_false_iff_not,offset,not_or,not_exists]
    constructor
    · intro j
      have := start_lt_sum ho j
      change _ ≠ po.sum + startAt no j.val
      omega
    · intro j
      have := block_bound pe k; have := r.isLt
      omega

private theorem rotate_step {m : ℕ} (i : Fin m) (hi : i.val+1<m) :
    finRotate m i = ⟨i.val+1,hi⟩ := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ k => exact finRotate_of_lt (by omega)

private theorem rotate_wrap {m : ℕ} (hm : 0 < m) :
    finRotate m ⟨m-1,by omega⟩ = ⟨0,hm⟩ := by
  cases m with
  | zero => omega
  | succ k => exact finRotate_last

/-- On each block the two vectors in a square-fixed orbit alternate their
initial entries. This includes the length-one blocks. -/
private theorem block_profile {n m : ℕ} {w : SPerm n} {neg : Bool}
    (B : SignedBlock w m neg) (hm : 0 < m) (v : Vec n)
    (fix : spAct w (spAct w v) = v) :
    let z := B.coord ⟨0,hm⟩
    ∀ i : Fin m,
      (v (B.coord i),spAct w v (B.coord i)) =
      if i.val % 2 = 0 then (v z,spAct w v z) else (spAct w v z,v z) := by
  let z := B.coord ⟨0,hm⟩
  suffices H : ∀ r (hr : r < m),
      (v (B.coord ⟨r,hr⟩),spAct w v (B.coord ⟨r,hr⟩)) =
      if r % 2 = 0 then (v z,spAct w v z) else (spAct w v z,v z) from fun i => H i.val i.isLt
  intro r
  induction r with
  | zero => intro hr; rfl
  | succ r ih =>
    intro hr
    let i : Fin m := ⟨r,by omega⟩
    have rot : finRotate m i = ⟨r+1,hr⟩ := rotate_step i hr
    have h₁ := B.next v i
    have h₂ := B.next (spAct w v) i
    rw [rot] at h₁
    rw [fix,rot] at h₂
    simp only [Nat.succ_ne_zero,decide_false,Bool.and_false,Bool.false_eq_true,ite_false,one_mul] at h₁ h₂
    have h := ih i.isLt
    by_cases par : r % 2 = 0
    · rw [if_pos par] at h
      rw [if_neg (by omega : (r+1)%2 ≠ 0)]
      exact Prod.ext (h₂.trans (congrArg Prod.snd h)) (h₁.trans (congrArg Prod.fst h))
    · rw [if_neg par] at h
      rw [if_pos (by omega : (r+1)%2 = 0)]
      exact Prod.ext (h₂.trans (congrArg Prod.snd h)) (h₁.trans (congrArg Prod.fst h))

/-- The two initial values on a positive odd block agree, on a negative odd
block they are opposites, and on a negative even block they both vanish. -/
private theorem block_closure {n m : ℕ} {w : SPerm n} {neg : Bool}
    (B : SignedBlock w m neg) (hm : 0 < m) (v : Vec n) (fix : spAct w (spAct w v) = v) :
    let z := B.coord ⟨0,hm⟩
    (m % 2 = 1 → spAct w v z = (if neg then -1 else 1) * v z) ∧
    (m % 2 = 0 → neg = true → v z = 0 ∧ spAct w v z = 0) := by
  let i : Fin m := ⟨m-1,by omega⟩
  have h₁ := B.next v i
  have h₂ := B.next (spAct w v) i
  rw [show finRotate m i = _ from rotate_wrap hm] at h₁ h₂
  rw [fix] at h₂
  simp only [decide_true,Bool.and_true] at h₁ h₂
  have h := block_profile B hm v fix i
  constructor
  · intro par
    rw [if_pos (show i.val%2 = 0 by dsimp [i]; omega)] at h
    exact h₁.trans (congrArg ((if neg then (-1:ℤ) else 1) * ·) (congrArg Prod.fst h))
  · intro par e
    rw [if_neg (show i.val%2 ≠ 0 by dsimp [i]; omega)] at h
    have h₃ := congrArg Prod.fst h
    have h₄ := congrArg Prod.snd h
    simp only [e,ite_true,neg_one_mul] at h₁ h₂
    dsimp only at h₃ h₄ ⊢
    constructor <;> omega

def alt (a b : ℤ) (r : ℕ) := if r % 2 = 0 then a else b

private theorem act_alt {n m : ℕ} {w : SPerm n} {neg : Bool}
    (B : SignedBlock w m neg) (v : Vec n) (a b : ℤ)
    (hv : ∀ i, v (B.coord i) = alt a b i.val)
    (wrap : b = (if neg then -1 else 1) * alt a b (m-1))
    (i : Fin m) : spAct w v (B.coord i) = alt b a i.val := by
  obtain ⟨j,rfl⟩ := (finRotate m).surjective i
  rw [B.next,hv]
  by_cases h : j.val+1 < m
  · rw [rotate_step j h]
    by_cases h' : j.val % 2 = 0 <;> simp [alt,h',show (j.val+1)%2 = (1-j.val%2) by omega] <;> omega
  · have pos := Nat.zero_lt_of_lt j.isLt
    have eq : j = ⟨m-1,by omega⟩ := Fin.ext (by change j.val = m-1; have := j.isLt; omega)
    rw [eq]
    rw [rotate_wrap pos]
    simpa [alt] using wrap.symm

private noncomputable def rowVector (po no pe ne : List ℕ) (v : RowPos po no pe ne → ℤ) :
    Vec (rk po no pe ne) := v ∘ (rowCoords po no pe ne).symm

private theorem rowVector_eval (po no pe ne : List ℕ) (v : RowPos po no pe ne → ℤ)
    (i : RowPos po no pe ne) :
    rowVector po no pe ne v (rowCoords po no pe ne i) = v i := by simp [rowVector]

def oriented (σ : Option Bool) := DNM6A.sgnO σ

private def pairOfItem : Option (Bool × Bool) → ℤ × ℤ
  | none => (0,0)
  | some (false,false) => (1,0)
  | some (false,true) => (0,1)
  | some (true,false) => (0,-1)
  | some (true,true) => (-1,0)

private def signedEntry (a : ℤ) := a = 0 ∨ a = 1 ∨ a = -1

private def decodeO (a : ℤ) : Option Bool :=
  if a = 0 then none else some (decide (a < 0))

private theorem oriented_decode {a : ℤ} (h : signedEntry a) : oriented (decodeO a) = a := by
  rcases h with rfl|rfl|rfl <;> decide

private theorem decode_oriented (x : Option Bool) : decodeO (oriented x) = x := by
  cases x with
  | none => rfl
  | some v => cases v <;> rfl

private def decodeI (a b : ℤ) : Option (Bool × Bool) :=
  if a = 0 then (decodeO b).map (fun s => (s,!s))
  else (decodeO a).map (fun s => (s,s))

private theorem item_decode {a b : ℤ} (ha : signedEntry a) (hb : signedEntry b)
    (dis : a = 0 ∨ b = 0) : pairOfItem (decodeI a b) = (a,b) := by
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> first | rfl | norm_num at dis

private theorem decode_item (x : Option (Bool × Bool)) :
    decodeI (pairOfItem x).1 (pairOfItem x).2 = x := by
  cases x with
  | none => rfl
  | some p => obtain ⟨a,b⟩ := p; cases a <;> cases b <;> rfl

private theorem profile_values {n m : ℕ} {w : SPerm n} {neg : Bool}
    (B : SignedBlock w m neg) (hm : 0<m) {v : Vec n} (sq : spAct w (spAct w v) = v)
    (i : Fin m) :
    v (B.coord i) = alt (v (B.coord ⟨0,hm⟩)) (spAct w v (B.coord ⟨0,hm⟩)) i.val := by
  have := congrArg Prod.fst (block_profile B hm v sq i)
  simpa [alt,apply_ite] using this

private theorem sp_signed {n : ℕ} (w : SPerm n) {v : Vec n}
    (hv : ∀ i, signedEntry (v i)) (i : Fin n) : signedEntry (spAct w v i) := by
  rcases hv (w.1.symm i) with h|h|h <;> cases eq : w.2 i <;>
    simp [spAct,eq,h,signedEntry]

private theorem square_of_eigen {n : ℕ} {w : SPerm n} {v : Vec n}
    (h : spAct w v = v ∨ spAct w v = -v) : spAct w (spAct w v) = v := by
  rcases h with h|h
  · rw [h,h]
  · have eq : spAct w (-v) = -spAct w v := by
      funext i
      exact mul_neg _ _
    rw [h,eq,h,neg_neg]

noncomputable def stable (po no pe ne : List ℕ)
    (A : Fin po.length → Option Bool) (C : Fin pe.length → Option Bool) :=
  rowVector po no pe ne fun
    | .inl (.inl (.inl p)) => oriented (A p.1)
    | .inl (.inr p) => oriented (C p.1)
    | _ => 0

noncomputable def anti (po no pe ne : List ℕ)
    (B : Fin no.length → Option Bool) (C : Fin pe.length → Option Bool) :=
  rowVector po no pe ne fun
    | .inl (.inl (.inr p)) => alt (oriented (B p.1)) (-oriented (B p.1)) p.2.val
    | .inl (.inr p) => alt (oriented (C p.1)) (-oriented (C p.1)) p.2.val
    | _ => 0

noncomputable def items (po no pe ne : List ℕ) (I : Fin pe.length → Option (Bool × Bool)) :=
  rowVector po no pe ne fun
    | .inl (.inr p) => alt (pairOfItem (I p.1)).1 (pairOfItem (I p.1)).2 p.2.val
    | _ => 0

private structure RowParity (po no pe ne : List ℕ) : Prop where
  poOdd : ∀ x ∈ po, x%2=1
  noOdd : ∀ x ∈ no, x%2=1
  peEven : ∀ x ∈ pe, x%2=0 ∧ 0<x
  neEven : ∀ x ∈ ne, x%2=0 ∧ 0<x

private theorem RowParity.noPos {po no pe ne : List ℕ} (h : RowParity po no pe ne) :
    ∀ x ∈ no, 0 < x := fun x hx => by have := h.noOdd x hx; omega

private theorem row_ne_coord (po no pe ne : List ℕ) (ho he) (k : Fin ne.length) (i : Fin ne[k.val]) :
    (neBlock po no pe ne ho he k).coord i = rowCoords po no pe ne (.inr ⟨k,i⟩) := by
  apply Fin.ext
  change po.sum + no.sum + pe.sum + startAt ne k.val + i.val =
    po.sum + no.sum + pe.sum + (startAt ne k.val + i.val)
  omega

private theorem stable_inj {po no pe ne : List ℕ} (row : RowParity po no pe ne)
    {A A' : Fin po.length → Option Bool} {C C' : Fin pe.length → Option Bool}
    (e : stable po no pe ne A C = stable po no pe ne A' C') : A = A' ∧ C = C' := by
  constructor
  · funext k
    have := row.poOdd _ (List.getElem_mem k.isLt)
    let r : Fin po[k.val] := ⟨0,by omega⟩
    have h := congrFun e (rowCoords po no pe ne (.inl (.inl (.inl ⟨k,r⟩))))
    simpa [stable,rowVector_eval,decode_oriented] using congrArg decodeO h
  · funext k
    let r : Fin pe[k.val] := ⟨0,(row.peEven _ (List.getElem_mem k.isLt)).2⟩
    have h := congrFun e (rowCoords po no pe ne (.inl (.inr ⟨k,r⟩)))
    simpa [stable,rowVector_eval,decode_oriented] using congrArg decodeO h

private theorem anti_inj {po no pe ne : List ℕ} (row : RowParity po no pe ne)
    {B B' : Fin no.length → Option Bool} {C C' : Fin pe.length → Option Bool}
    (e : anti po no pe ne B C = anti po no pe ne B' C') : B = B' ∧ C = C' := by
  constructor
  · funext k
    let r : Fin no[k.val] := ⟨0,row.noPos _ (List.getElem_mem k.isLt)⟩
    have h := congrFun e (rowCoords po no pe ne (.inl (.inl (.inr ⟨k,r⟩))))
    simpa [anti,rowVector_eval,alt,r,decode_oriented] using congrArg decodeO h
  · funext k
    let r : Fin pe[k.val] := ⟨0,(row.peEven _ (List.getElem_mem k.isLt)).2⟩
    have h := congrFun e (rowCoords po no pe ne (.inl (.inr ⟨k,r⟩)))
    simpa [anti,rowVector_eval,alt,r,decode_oriented] using congrArg decodeO h

private theorem items_inj {po no pe ne : List ℕ} (row : RowParity po no pe ne)
    {I J : Fin pe.length → Option (Bool × Bool)}
    (e : items po no pe ne I = items po no pe ne J) : I = J := by
  funext k
  have hm := row.peEven _ (List.getElem_mem k.isLt)
  have h (r : Fin pe[k.val]) := congrFun e (rowCoords po no pe ne (.inl (.inr ⟨k,r⟩)))
  have a := h ⟨0,by omega⟩
  have b := h ⟨1,by omega⟩
  simp [items,rowVector_eval,alt] at a b
  have eq : pairOfItem (I k) = pairOfItem (J k) := Prod.ext a b
  simpa [decode_item] using congrArg (fun p : ℤ × ℤ => decodeI p.1 p.2) eq

private abbrev CyclePair (L : List ℕ) := Fin L.length → ℤ × ℤ

private noncomputable def altRows (po no pe ne : List ℕ) (P : CyclePair po)
    (N : CyclePair no) (C : CyclePair pe) :=
  rowVector po no pe ne fun
    | .inl (.inl (.inl ⟨k,i⟩)) => alt (P k).1 (P k).2 i.val
    | .inl (.inl (.inr ⟨k,i⟩)) => alt (N k).1 (N k).2 i.val
    | .inl (.inr ⟨k,i⟩) => alt (C k).1 (C k).2 i.val
    | .inr _ => 0

private theorem action_rows {po no pe ne : List ℕ} (row : RowParity po no pe ne)
    (P : CyclePair po) (N : CyclePair no) (C : CyclePair pe)
    (hP : ∀ k, (P k).2 = (P k).1) (hN : ∀ k, (N k).2 = -(N k).1) :
    spAct (stdRep po no pe ne) (altRows po no pe ne P N C) =
      altRows po no pe ne (Prod.swap ∘ P) (Prod.swap ∘ N) (Prod.swap ∘ C) := by
  funext j
  obtain ⟨p,rfl⟩ := (rowCoords po no pe ne).surjective j
  let v := altRows po no pe ne P N C
  rcases p with (((⟨k,i⟩|⟨k,i⟩)|⟨k,i⟩)|⟨k,i⟩) <;>
    conv_rhs => rw [altRows,rowVector_eval]
  · let b := poBlock po no pe ne row.noPos k
    change spAct _ v (b.coord i) = alt (P k).2 (P k).1 i.val
    apply act_alt b
    · intro r
      change altRows po no pe ne P N C (rowCoords po no pe ne (.inl (.inl (.inl ⟨k,r⟩)))) = _
      rw [altRows,rowVector_eval]
    · simp [alt,hP]
  · let b := noBlock po no pe ne row.noPos k
    change spAct _ v (b.coord i) = alt (N k).2 (N k).1 i.val
    apply act_alt b
    · intro r
      change altRows po no pe ne P N C (rowCoords po no pe ne (.inl (.inl (.inr ⟨k,r⟩)))) = _
      rw [altRows,rowVector_eval]
    · have := row.noOdd _ (List.getElem_mem k.isLt)
      simp [alt,show (no[k.val]-1)%2 = 0 by omega,hN]
  · let b := peBlock po no pe ne row.noPos k
    change spAct _ v (b.coord i) = alt (C k).2 (C k).1 i.val
    apply act_alt b
    · intro r
      change altRows po no pe ne P N C (rowCoords po no pe ne (.inl (.inr ⟨k,r⟩))) = _
      rw [altRows,rowVector_eval]
    · have := row.peEven _ (List.getElem_mem k.isLt)
      simp [alt,show (pe[k.val]-1)%2 ≠ 0 by omega]
  · let b := neBlock po no pe ne row.noPos (fun x hx => (row.neEven x hx).2) k
    have zero (r) : v (b.coord r) = 0 := by
      change v ((neBlock _ _ _ _ _ _ _).coord r) = 0
      rw [row_ne_coord]
      exact rowVector_eval _ _ _ _ _ _
    rw [←row_ne_coord po no pe ne row.noPos (fun x hx => (row.neEven x hx).2)]
    simpa [alt] using act_alt b v 0 0 (by simpa [alt] using zero) (by simp [alt]) i

private theorem stable_rows (po no pe ne : List ℕ) (A : Fin po.length → Option Bool)
    (C : Fin pe.length → Option Bool) :
    stable po no pe ne A C = altRows po no pe ne (fun k => (oriented (A k),oriented (A k)))
      (fun _ => (0,0)) (fun k => (oriented (C k),oriented (C k))) := by
  funext j
  obtain ⟨p,rfl⟩ := (rowCoords po no pe ne).surjective j
  rcases p with (((p|p)|p)|p) <;> simp [stable,altRows,rowVector_eval,alt]

private theorem anti_rows (po no pe ne : List ℕ) (B : Fin no.length → Option Bool)
    (C : Fin pe.length → Option Bool) :
    anti po no pe ne B C = altRows po no pe ne (fun _ => (0,0))
      (fun k => (oriented (B k),-oriented (B k))) (fun k => (oriented (C k),-oriented (C k))) := by
  funext j
  obtain ⟨p,rfl⟩ := (rowCoords po no pe ne).surjective j
  rcases p with (((p|p)|p)|p) <;> simp [anti,altRows,rowVector_eval,alt]

private theorem items_rows (po no pe ne : List ℕ) (I : Fin pe.length → Option (Bool × Bool)) :
    items po no pe ne I = altRows po no pe ne (fun _ => (0,0)) (fun _ => (0,0)) (pairOfItem ∘ I) := by
  funext j
  obtain ⟨p,rfl⟩ := (rowCoords po no pe ne).surjective j
  rcases p with (((p|p)|p)|p) <;> simp [items,altRows,rowVector_eval,alt]

private theorem fix_stable {po no pe ne : List ℕ} (row : RowParity po no pe ne)
    (A : Fin po.length → Option Bool) (C : Fin pe.length → Option Bool) :
    spAct (stdRep po no pe ne) (stable po no pe ne A C) = stable po no pe ne A C := by
  rw [stable_rows,action_rows row _ _ _ (fun _ => rfl) (fun _ => rfl)] <;> rfl

private theorem fix_anti {po no pe ne : List ℕ} (row : RowParity po no pe ne)
    (B : Fin no.length → Option Bool) (C : Fin pe.length → Option Bool) :
    spAct (stdRep po no pe ne) (anti po no pe ne B C) = -anti po no pe ne B C := by
  rw [anti_rows,action_rows row _ _ _ (fun _ => rfl) (fun _ => rfl)]
  funext j
  obtain ⟨p,rfl⟩ := (rowCoords po no pe ne).surjective j
  rcases p with (((p|p)|p)|p) <;> simp [altRows,rowVector_eval,alt,apply_ite] <;> split_ifs <;> omega

private theorem fix_items {po no pe ne : List ℕ} (row : RowParity po no pe ne)
    (I : Fin pe.length → Option (Bool × Bool)) :
    let w := stdRep po no pe ne
    let v := items po no pe ne I
    spAct w (spAct w v) = v ∧ ∀ j, v j = 0 ∨ spAct w v j = 0 := by
  dsimp only
  rw [items_rows]
  have step := action_rows row (fun _ => (0,0)) (fun _ => (0,0)) (pairOfItem ∘ I)
    (fun _ => rfl) (fun _ => rfl)
  rw [step,action_rows row _ _ _ (fun _ => rfl) (fun _ => rfl)]
  refine ⟨rfl,?_⟩
  intro j
  obtain ⟨p,rfl⟩ := (rowCoords po no pe ne).surjective j
  rcases p with (((p|p)|⟨k,i⟩)|p) <;> simp [altRows,rowVector_eval,alt]
  cases e : I k with
  | none => simp [pairOfItem]
  | some x => rcases x with ⟨a,b⟩; cases a <;> cases b <;> by_cases hi : i.val%2=0 <;> simp [pairOfItem,hi]

/-- Recover the F labels from the initial entries on the positive cycles. -/
private theorem decode_stable {po no pe ne : List ℕ} (row : RowParity po no pe ne)
    {v : Vec (rk po no pe ne)} (signed : ∀ i, signedEntry (v i))
    (fix : spAct (stdRep po no pe ne) v = v) :
    ∃ A C, stable po no pe ne A C = v := by
  let P := poBlock po no pe ne row.noPos
  let N := noBlock po no pe ne row.noPos
  let C := peBlock po no pe ne row.noPos
  let D := neBlock po no pe ne row.noPos (fun x hx => (row.neEven x hx).2)
  have p₀ (k : Fin po.length) : 0 < po[k.val] := by
    have := row.poOdd _ (List.getElem_mem k.isLt); omega
  have n₀ (k : Fin no.length) : 0 < no[k.val] := row.noPos _ (List.getElem_mem k.isLt)
  have c₀ (k : Fin pe.length) : 0 < pe[k.val] := (row.peEven _ (List.getElem_mem k.isLt)).2
  have d₀ (k : Fin ne.length) : 0 < ne[k.val] := (row.neEven _ (List.getElem_mem k.isLt)).2
  let A (k : Fin po.length) := decodeO (v ((P k).coord ⟨0,p₀ k⟩))
  let U (k : Fin pe.length) := decodeO (v ((C k).coord ⟨0,c₀ k⟩))
  have sq := square_of_eigen (Or.inl fix)
  have const {m neg} (B : SignedBlock (stdRep po no pe ne) m neg)
      (hm : 0 < m) (i : Fin m) : v (B.coord i) = v (B.coord ⟨0,hm⟩) := by
    simpa [fix,alt] using profile_values B hm sq i
  refine ⟨A,U,?_⟩
  funext j
  obtain ⟨p,rfl⟩ := (rowCoords po no pe ne).surjective j
  rcases p with (((⟨k,i⟩|⟨k,i⟩)|⟨k,i⟩)|⟨k,i⟩) <;> rw [stable,rowVector_eval]
  · exact (oriented_decode (signed _)).trans (const (P k) _ i).symm
  · have h := (block_closure (N k) (n₀ k) v sq).1 (row.noOdd _ (List.getElem_mem k.isLt))
    rw [fix] at h
    have hc := const (N k) (n₀ k) i
    change 0 = v ((N k).coord i)
    simp only [ite_true,neg_one_mul] at h
    omega
  · exact (oriented_decode (signed _)).trans (const (C k) _ i).symm
  · have h := ((block_closure (D k) (d₀ k) v sq).2 (row.neEven _ (List.getElem_mem k.isLt)).1 rfl).1
    change 0 = v (rowCoords po no pe ne (.inr ⟨k,i⟩))
    rw [←row_ne_coord po no pe ne row.noPos (fun x hx => (row.neEven x hx).2)]
    exact (h ▸ (const (D k) _ i)).symm

private theorem decode_anti {po no pe ne : List ℕ} (row : RowParity po no pe ne)
    {v : Vec (rk po no pe ne)} (signed : ∀ i, signedEntry (v i))
    (fix : spAct (stdRep po no pe ne) v = -v) :
    ∃ B C, anti po no pe ne B C = v := by
  let P := poBlock po no pe ne row.noPos
  let N := noBlock po no pe ne row.noPos
  let C := peBlock po no pe ne row.noPos
  let D := neBlock po no pe ne row.noPos (fun x hx => (row.neEven x hx).2)
  have p₀ (k : Fin po.length) : 0 < po[k.val] := by
    have := row.poOdd _ (List.getElem_mem (l := po) k.isLt); omega
  have n₀ (k : Fin no.length) : 0 < no[k.val] := row.noPos _ (List.getElem_mem k.isLt)
  have c₀ (k : Fin pe.length) : 0 < pe[k.val] := (row.peEven _ (List.getElem_mem k.isLt)).2
  have d₀ (k : Fin ne.length) : 0 < ne[k.val] := (row.neEven _ (List.getElem_mem k.isLt)).2
  let B (k : Fin no.length) := decodeO (v ((N k).coord ⟨0,n₀ k⟩))
  let U (k : Fin pe.length) := decodeO (v ((C k).coord ⟨0,c₀ k⟩))
  have sq := square_of_eigen (Or.inr fix)
  have val {m neg} (b : SignedBlock (stdRep po no pe ne) m neg)
      (hm : 0 < m) (i : Fin m) : v (b.coord i) =
        alt (v (b.coord ⟨0,hm⟩)) (-v (b.coord ⟨0,hm⟩)) i.val := by
    simpa only [fix,Pi.neg_apply] using profile_values b hm sq i
  refine ⟨B,U,?_⟩
  funext j
  obtain ⟨p,rfl⟩ := (rowCoords po no pe ne).surjective j
  rcases p with (((⟨k,i⟩|⟨k,i⟩)|⟨k,i⟩)|⟨k,i⟩) <;> rw [anti,rowVector_eval]
  · have h := (block_closure (P k) (p₀ k) v sq).1 (row.poOdd _ (List.getElem_mem k.isLt))
    change spAct (stdRep po no pe ne) v ((P k).coord ⟨0,p₀ k⟩) = 1 * v _ at h
    rw [fix,Pi.neg_apply,one_mul] at h
    have hz : v ((P k).coord ⟨0,p₀ k⟩) = 0 := by omega
    change 0 = v ((P k).coord i)
    simpa [hz,alt] using (val (P k) (p₀ k) i).symm
  · change alt (oriented (B k)) (-oriented (B k)) i.val = v ((N k).coord i)
    simpa only [B,oriented_decode (signed _)] using (val (N k) (n₀ k) i).symm
  · change alt (oriented (U k)) (-oriented (U k)) i.val = v ((C k).coord i)
    simpa only [U,oriented_decode (signed _)] using (val (C k) (c₀ k) i).symm
  · have h := ((block_closure (D k) (d₀ k) v sq).2 (row.neEven _ (List.getElem_mem k.isLt)).1 rfl).1
    change 0 = v (rowCoords po no pe ne (.inr ⟨k,i⟩))
    rw [←row_ne_coord po no pe ne row.noPos (fun x hx => (row.neEven x hx).2)]
    simpa [h,alt] using (val (D k) (d₀ k) i).symm

private theorem decode_items {po no pe ne : List ℕ} (row : RowParity po no pe ne)
    {v : Vec (rk po no pe ne)} (signed : ∀ i, signedEntry (v i))
    (sq : spAct (stdRep po no pe ne) (spAct (stdRep po no pe ne) v) = v)
    (dis : ∀ j, v j = 0 ∨ spAct (stdRep po no pe ne) v j = 0) :
    ∃ I, items po no pe ne I = v := by
  let w := stdRep po no pe ne
  let P := poBlock po no pe ne row.noPos
  let N := noBlock po no pe ne row.noPos
  let C := peBlock po no pe ne row.noPos
  let D := neBlock po no pe ne row.noPos (fun x hx => (row.neEven x hx).2)
  let ck (k : Fin pe.length) := (C k).coord ⟨0,(row.peEven _ (List.getElem_mem k.isLt)).2⟩
  let I (k : Fin pe.length) := decodeI (v (ck k)) (spAct w v (ck k))
  refine ⟨I,?_⟩
  have odd {m neg} (b : SignedBlock w m neg) (par : m%2=1) (i : Fin m) :
      v (b.coord i) = 0 := by
    have hm : 0<m := by omega
    let z := b.coord ⟨0,hm⟩
    have h : spAct w v z = (if neg then -1 else 1) * v z := (block_closure b hm v sq).1 par
    have both : v z = 0 ∧ spAct w v z = 0 := by
      rcases dis z with hz|hz <;> cases neg <;> simp_all [w]
    simpa [z,alt,both.1,both.2] using profile_values b hm sq i
  funext j
  obtain ⟨p,rfl⟩ := (rowCoords po no pe ne).surjective j
  rcases p with (((⟨k,i⟩|⟨k,i⟩)|⟨k,i⟩)|⟨k,i⟩) <;> rw [items,rowVector_eval]
  · exact (odd (P k) (row.poOdd _ (List.getElem_mem k.isLt)) i).symm
  · exact (odd (N k) (row.noOdd _ (List.getElem_mem k.isLt)) i).symm
  · have e : pairOfItem (I k) = (v (ck k),spAct w v (ck k)) :=
      item_decode (signed _) (sp_signed w signed _) (dis _)
    change alt (pairOfItem (I k)).1 (pairOfItem (I k)).2 i.val = v ((C k).coord i)
    rw [e]
    exact (profile_values (C k) _ sq i).symm
  · have hm := row.neEven _ (List.getElem_mem k.isLt)
    obtain ⟨hz,hw⟩ := (block_closure (D k) hm.2 v sq).2 hm.1 rfl
    change 0 = v (rowCoords po no pe ne (.inr ⟨k,i⟩))
    rw [←row_ne_coord po no pe ne row.noPos (fun x hx => (row.neEven x hx).2)]
    simpa [hz,hw,alt] using (profile_values (D k) hm.2 sq i).symm

def wt {n : ℕ} (v : Vec n) : ℕ := (Finset.univ.filter fun i => v i ≠ 0).card

private theorem signed_neg {a : ℤ} (h : signedEntry a) : signedEntry (-a) := by
  unfold signedEntry at *; omega

private theorem signed_oriented (A : Option Bool) : signedEntry (oriented A) := by
  cases A with
  | none => exact Or.inl rfl
  | some b => cases b <;> simp [signedEntry,oriented,DNM6A.sgnO]

private theorem signed_stable (po no pe ne : List ℕ) (A C) (i) :
    signedEntry (stable po no pe ne A C i) := by
  obtain ⟨p,rfl⟩ := (rowCoords po no pe ne).surjective i
  rcases p with (((p|p)|p)|p) <;> rw [stable,rowVector_eval] <;> first | exact signed_oriented _ | exact Or.inl rfl

private theorem signed_anti (po no pe ne : List ℕ) (B C) (i) :
    signedEntry (anti po no pe ne B C i) := by
  obtain ⟨p,rfl⟩ := (rowCoords po no pe ne).surjective i
  rcases p with (((p|p)|p)|p) <;> rw [anti,rowVector_eval]
  · exact Or.inl rfl
  · change signedEntry (alt (oriented (B p.1)) (-oriented (B p.1)) p.2.val)
    unfold alt; split <;> first | exact signed_oriented _ | exact signed_neg (signed_oriented _)
  · change signedEntry (alt (oriented (C p.1)) (-oriented (C p.1)) p.2.val)
    unfold alt; split <;> first | exact signed_oriented _ | exact signed_neg (signed_oriented _)
  · exact Or.inl rfl

private theorem signed_items (po no pe ne : List ℕ) (I) (i) :
    signedEntry (items po no pe ne I i) := by
  obtain ⟨p,rfl⟩ := (rowCoords po no pe ne).surjective i
  rcases p with (((p|p)|⟨k,r⟩)|p) <;> rw [items,rowVector_eval]
  · exact Or.inl rfl
  · exact Or.inl rfl
  · change signedEntry (alt (pairOfItem (I k)).1 (pairOfItem (I k)).2 r.val)
    cases h : I k with
    | none => simp [pairOfItem,alt,signedEntry]
    | some p =>
        rcases p with ⟨o,b⟩
        cases o <;> cases b <;> unfold alt <;> split <;> simp [signedEntry,pairOfItem]
  · exact Or.inl rfl

private theorem wt_neg {n} (v : Vec n) : wt (-v) = wt v := by simp [wt]

private theorem wt_spAct {n} (u : SPerm n) (v : Vec n) : wt (spAct u v) = wt v := by
  have eq : (Finset.univ.filter fun i => spAct u v i ≠ 0) =
      (Finset.univ.filter fun i => v i ≠ 0).map u.1.toEmbedding := by
    ext j
    cases h : u.2 j <;> simp [spAct,h,Finset.mem_map_equiv]
  unfold wt
  rw [eq,Finset.card_map]

private theorem row_weight (po no pe ne : List ℕ) (v : RowPos po no pe ne → ℤ) :
    wt (rowVector po no pe ne v) =
      (∑ p : BlockPos po, if v (.inl (.inl (.inl p))) ≠ 0 then 1 else 0) +
      (∑ p : BlockPos no, if v (.inl (.inl (.inr p))) ≠ 0 then 1 else 0) +
      (∑ p : BlockPos pe, if v (.inl (.inr p)) ≠ 0 then 1 else 0) +
      (∑ p : BlockPos ne, if v (.inr p) ≠ 0 then 1 else 0) := by
  classical
  rw [wt,Finset.card_filter]
  rw [← (rowCoords po no pe ne).sum_comp]
  simp [rowVector_eval,Fintype.sum_sum_type]

private theorem label_weight (L : List ℕ) (A : Fin L.length → Option Bool) :
    (∑ p : BlockPos L, if oriented (A p.1) ≠ 0 then 1 else 0) = L40MS.lsize L A := by
  rw [Fintype.sum_sigma]
  unfold L40MS.lsize
  apply Finset.sum_congr rfl
  intro k _
  cases e : A k with
  | none => simp [oriented,DNM6A.sgnO,e]
  | some b => cases b <;> simp [oriented,DNM6A.sgnO,e]

private theorem wt_stable (po no pe ne : List ℕ) (A : Fin po.length → Option Bool)
    (C : Fin pe.length → Option Bool) :
    wt (stable po no pe ne A C) = L40MS.lsize po A + L40MS.lsize pe C := by
  unfold stable
  rw [row_weight]
  simp [←label_weight]

private theorem alt_nz (a : ℤ) (r : ℕ) : alt a (-a) r ≠ 0 ↔ a ≠ 0 := by
  unfold alt
  split <;> simp

private theorem wt_anti (po no pe ne : List ℕ) (B : Fin no.length → Option Bool)
    (C : Fin pe.length → Option Bool) :
    wt (anti po no pe ne B C) = L40MS.lsize no B + L40MS.lsize pe C := by
  unfold anti
  rw [row_weight]
  simp [alt_nz,←label_weight]

theorem count_parity (m p : ℕ) (hm : m % 2 = 0) (hp : p < 2) :
    (∑ i : Fin m, if i.val % 2 = p then 1 else 0) = m/2 := by
  suffices h : ∀ d, (∑ i : Fin (2*d), if i.val%2=p then 1 else 0) = d by
    obtain ⟨d,hd⟩ : ∃ d, m=2*d := ⟨m/2,by omega⟩
    subst m
    simpa using h d
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
    simp only [Fin.val_last,Fin.val_castSucc,Nat.mul_mod_right,Nat.add_mod,zero_add,
      Nat.mod_succ, Nat.zero_mod, Nat.reduceMod]
    rw [ih]
    rcases (show p = 0 ∨ p = 1 by omega) with rfl|rfl <;> simp <;> omega

private theorem wt_items (po no pe ne : List ℕ) (he : ∀ m ∈ pe, m%2=0 ∧ 0<m)
    (I : Fin pe.length → Option (Bool × Bool)) :
    2 * wt (items po no pe ne I) = L40VVQ.capU pe I := by
  unfold items
  rw [row_weight]
  simp only [ne_eq,not_true_eq_false,ite_false,Finset.sum_const_zero,zero_add,add_zero]
  rw [Fintype.sum_sigma,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have par := (he _ (List.getElem_mem (l := pe) k.isLt)).1
  have c₀ := count_parity pe[k.val] 0 par (by decide)
  have c₁ := count_parity pe[k.val] 1 par (by decide)
  have par' (i : Fin pe[k.val]) : i.val%2 ≠ 0 ↔ i.val%2 = 1 := by omega
  cases e : I k with
  | none => simp [e,pairOfItem,alt]
  | some pair =>
    obtain ⟨o,h⟩ := pair
    cases o <;> cases h <;>
      simp [e,pairOfItem,alt,apply_ite,par',c₀,c₁] <;> omega

private def chordAt (n : ℕ) (a : ℤ) (L : ℕ) : PE := .P ((a % n).toNat) L

private structure Generator (n : ℕ) where
  first : ℤ
  len : ℕ
  label : Vec n

private def Generator.elt {n : ℕ} (g : Generator n) := chordAt n g.first g.len

def Generator.pt {n : ℕ} (g : Generator n) : Vec n × Vec n :=
  (Theta n g.elt,(2:ℤ) • g.label)

/-- Use signs on the actual quarter arc. For the F-cut the window selects
the antipodal arc, so its full vertex vector has the opposite sign. -/
noncomputable def gen (po no pe ne : List ℕ)
    (x : L40VVQ.VVx po.length no.length pe.length (rk po no pe ne + 1)) : Generator (rk po no pe ne) :=
  let n := rk po no pe ne
  match x with
    | .N (.F A C) =>
      let L := L40MS.levF po pe A C
      ⟨(n:ℤ)+1-(L/2:ℕ),L,-stable po no pe ne A C⟩
    | .N (.T B C) =>
      let L := L40MS.levT no pe B C
      ⟨1+((n-L)/2:ℕ),L,anti po no pe ne B C⟩
    | .C α I =>
      let L := (L40VVQ.beta pe α.val I - α.val)/2
      ⟨1+(α.val/2:ℕ),L,items po no pe ne I⟩
    | .N (.D _ _ _ _) => ⟨0,0,0⟩

private noncomputable def vertexAtom (po no pe ne : List ℕ)
    (x : L40VVQ.VVx po.length no.length pe.length (rk po no pe ne + 1)) : AtomC (rk po no pe ne) :=
  let n := rk po no pe ne
  let p := (gen po no pe ne x).pt
  ⟨{p,gAct n .SR (stdRep po no pe ne) p}⟩

private theorem mem_atoms {n F w} {a : AtomC n} :
    a ∈ atomsC n F w ↔ a.val ∈ gAtoms n F w := by
  rcases a with ⟨s⟩
  constructor
  · intro h
    obtain ⟨t,ht,e⟩ := Finset.mem_map.mp h
    exact AtomC.mk.inj e ▸ ht
  · exact fun h => Finset.mem_map.mpr ⟨s,h,rfl⟩

private theorem sp_smul {n : ℕ} (w : SPerm n) (k : ℤ) (a : Vec n) :
    spAct w (k • a) = k • spAct w a := by
  funext i
  exact mul_left_comm _ _ _

private theorem negEven_square_zero {n m : ℕ} {w : SPerm n} (B : SignedBlock w m true)
    (hm : m % 2 = 0) {v : Vec n} (h : spAct w (spAct w v) = v)
    (i : Fin m) : v (B.coord i) = 0 := by
  have pos : 0 < m := Nat.zero_lt_of_lt i.isLt
  obtain ⟨hz,hw⟩ := (block_closure B pos v h).2 hm rfl
  have P := block_profile B pos v h i
  simp [hz,hw] at P
  exact P.1

private theorem act_on_fixed (bij : BIJ) (pol : POLYS) {n : ℕ} (hn : 4 ≤ n)
    {F : Fold} {w u : SPerm n} {f : Finset PE} (sub : f ⊆ polyElems n)
    (fix : gImg n F w (sigma n f u) = sigma n f u) (E : PE) (hE : E ∈ f) :
    Ref n F E ∈ f ∧ gAct n F w (Theta n E,fvec n u E) =
      (Theta n (Ref n F E),fvec n u (Ref n F E)) := by
  have p := (pol bij n hn).1 F E (sub hE)
  have mem : gAct n F w (Theta n E,fvec n u E) ∈ gImg n F w (sigma n f u) :=
    Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hE)
  rw [fix] at mem
  obtain ⟨D,hD,eq⟩ := Finset.mem_image.mp mem
  have ef : Theta n D = Fmap n F (Theta n E) := congrArg Prod.fst eq
  have : D = Ref n F E := (bij n hn).2.1 (sub hD) p.1 (ef.trans p.2.1)
  subst D
  exact ⟨hD,eq.symm⟩

theorem ref_length (n : ℕ) (F : Fold) (E : PE) : plen n (Ref n F E) = plen n E := by
  cases E <;> rfl

/-- Doubled midpoint of the window chord, measured from the reflection axis
at position one. Its representative lies in the half-open interval (0,2n]. -/
def mid (n : ℕ) (E : PE) : ℤ := 2*wrep n E + plen n E - 2

private theorem mid_bounds {n : ℕ} (hn : 4 ≤ n) (E : PE) :
    0 < mid n E ∧ mid n E ≤ 2 * n := by
  have := DNM1Aux.rep_bounds hn E
  dsimp [mid]
  omega

private theorem mid_ref {n v L : ℕ} (hn : 4 ≤ n) :
    let E := PE.P v L
    let R := Ref n .SR E
    (if mid n E = 2 * n then mid n R = 2 * n ∧ eps n .SR E = 1
     else mid n R = 2 * n - mid n E ∧ eps n .SR E = -1) := by
  let E := PE.P v L
  let R := Ref n .SR E
  have hE := mid_bounds hn E
  have hR := mid_bounds hn R
  have er : wrep n E ≡ (v : ℤ) [ZMOD (n:ℤ)] := DNM1Aux.rep_mod n E
  have rr : wrep n R ≡ 2 - (v:ℤ) - L [ZMOD (n:ℤ)] := by
    apply (DNM1Aux.rep_mod n R).trans
    change ((((2 - (v:ℤ) - L) % (n:ℤ)).toNat : ℤ) % n) = _
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),Int.emod_emod]
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp (er.add rr)
  have sum : mid n E + mid n R = 2 * ((n:ℤ) * (-k)) := by
    change _ - (wrep n E + wrep n R) = _ at hk
    change 2*wrep n E + (L:ℤ) - 2 + (2*wrep n R + L - 2) = _
    linarith
  have kpos : 0 < -k := by
    by_contra! hk'
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (n:ℤ) by omega) hk'
    omega
  have kle : -k ≤ 2 := by
    by_contra! hgt
    have := mul_le_mul_of_nonneg_left (show (3:ℤ) ≤ -k by omega) (show 0 ≤ (n:ℤ) by omega)
    linarith
  change ite (mid n E = 2 * n) _ _
  have val (a : ℤ) (h : mid n E + mid n R = 2*a) :
      eps n .SR E = (if (-a) % (2*(n:ℤ)) = 0 then 1 else -1) := by
    unfold eps
    congr 2
    change (2 - wrep n E - (L:ℤ) - wrep n R) % _ = _
    congr 1
    change 2*wrep n E + (L:ℤ) - 2 + (2*wrep n R + L - 2) = _ at h
    omega
  rcases (show -k = 1 ∨ -k = 2 by omega) with e|e
  · rw [e,mul_one] at sum
    rw [if_neg (by omega : mid n E ≠ 2*n)]
    refine ⟨(show mid n R = 2*n - mid n E by omega),?_⟩
    rw [val _ sum,if_neg]
    have negmod : (-(n:ℤ)) % (2*(n:ℤ)) = n := by
      calc
        _ = (-(n:ℤ)+2*n) % (2*(n:ℤ)) := by simp
        _ = (n:ℤ) := by rw [show -(n:ℤ)+2*n=n by ring,Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  · rw [e] at sum
    rw [if_pos (by omega : mid n E = 2*n)]
    refine ⟨(show mid n R = 2*n by omega),?_⟩
    rw [val (2*(n:ℤ)) (by omega)]
    simp

private theorem chord_eq_of_mid {n v w L : ℕ} (hv : v < n) (hw : w < n)
    (eq : mid n (.P v L) = mid n (.P w L)) : v = w := by
  change 2*wrep n (.P v L) + (L:ℤ) - 2 = 2*wrep n (.P w L) + L - 2 at eq
  have re : wrep n (.P v L) = wrep n (.P w L) := by omega
  have vm := DNM1Aux.rep_mod n (.P v L)
  have wm := DNM1Aux.rep_mod n (.P w L)
  rw [re] at vm
  change _ = (v:ℤ) % n at vm
  change _ = (w:ℤ) % n at wm
  rw [Int.emod_eq_of_lt (by omega) (by omega : (v:ℤ)<n)] at vm
  rw [Int.emod_eq_of_lt (by omega) (by omega : (w:ℤ)<n)] at wm
  omega

private theorem chordAt_mem {n L : ℕ} (hn : 4 ≤ n) (a : ℤ) (hL : 2 ≤ L ∧ L ≤ n-1) :
    chordAt n a L ∈ polyElems n := by
  have := Int.emod_lt_of_pos a (by omega : (0:ℤ)<n)
  apply DNM1Aux.p_mem.mpr
  exact ⟨by omega,hL⟩

private theorem chordAt_window {n L : ℕ} (hn : 4 ≤ n) {a : ℤ}
    (lo : 0 < 2*a+L-2) (hi : 2*a+L-2 ≤ 2*n) : wrep n (chordAt n a L) = a := by
  let E := chordAt n a L
  have h := mid_bounds hn E
  change 0 < 2*wrep n E + L - 2 ∧ 2*wrep n E + L - 2 ≤ 2*n at h
  have rep : wrep n E ≡ a [ZMOD (n:ℤ)] := by
    apply (DNM1Aux.rep_mod n E).trans
    change (((a % (n:ℤ)).toNat : ℤ) % n) = _
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),Int.emod_emod]
  obtain ⟨k,eq⟩ := Int.modEq_iff_dvd.mp rep
  rcases lt_trichotomy k 0 with hk|rfl|hk
  · have := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (show (0:ℤ) ≤ n by omega)
    change a - wrep n E = _ at eq
    change wrep n E = a
    linarith
  · change wrep n E = a
    simp at eq
    omega
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (show (0:ℤ) ≤ n by omega)
    change a - wrep n E = _ at eq
    change wrep n E = a
    linarith

private theorem gen_valid {po no pe ne : List ℕ} (hn : 4 ≤ rk po no pe ne)
    (par : rk po no pe ne % 2 = 0) {x} (hx : x ∈ nverts po no pe ne) :
    let n := rk po no pe ne
    let g := gen po no pe ne x
    g.elt ∈ polyElems n ∧ wrep n g.elt = g.first ∧
      (match x with
       | .N (.F _ _) => mid n g.elt = 2*n
       | .N (.T _ _) => mid n g.elt = n
       | .C α I => mid n g.elt = (α.val:ℤ) + g.len ∧ mid n g.elt < n
       | .N (.D _ _ _ _) => False) := by
  have h := (Finset.mem_filter.mp hx).2
  let n := rk po no pe ne
  have forGen (a : ℤ) (L : ℕ) (short : 2 ≤ L ∧ L ≤ n-1)
      (lo : 0 < 2*a+L-2) (hi : 2*a+L-2 ≤ 2*n) :
      chordAt n a L ∈ polyElems n ∧ wrep n (chordAt n a L) = a ∧
        mid n (chordAt n a L) = 2*a+L-2 := by
    have e : wrep n (chordAt n a L) = a := chordAt_window hn lo hi
    exact ⟨chordAt_mem hn _ short,e,by simp only [mid,e]; rfl⟩
  cases x with
  | N v =>
    cases v with
    | D => exact Bool.noConfusion h
    | F A C =>
      let L := L40MS.levF po pe A C
      change (qv po no pe ne L && decide (2≤L) && decide (L+1 ≤ n)) = true at h
      simp only [qv,Bool.and_eq_true,decide_eq_true_eq] at h
      let a : ℤ := (n:ℤ)+1-(L/2:ℕ)
      have m : 2*a+L-2 = 2*n := by dsimp [a]; omega
      obtain ⟨a₁,a₂,a₃⟩ := forGen a L (by omega) (by omega) (by omega)
      exact ⟨a₁,a₂,a₃.trans m⟩
    | T B C =>
      let L := L40MS.levT no pe B C
      change (qv po no pe ne (n-L) && decide (2≤L) && decide (L+1 ≤ n)) = true at h
      simp only [qv,Bool.and_eq_true,decide_eq_true_eq] at h
      let a : ℤ := 1+((n-L)/2:ℕ)
      have m : 2*a+L-2 = n := by dsimp [a]; omega
      obtain ⟨a₁,a₂,a₃⟩ := forGen a L (by omega) (by omega) (by omega)
      exact ⟨a₁,a₂,a₃.trans m⟩
  | C α I =>
    let β := L40VVQ.beta pe α.val I
    change (qv po no pe ne α.val && qv po no pe ne β && decide (α.val+4 ≤ β)) = true at h
    simp only [qv,Bool.and_eq_true,decide_eq_true_eq] at h
    let L := (β-α.val)/2
    let a : ℤ := 1+(α.val/2:ℕ)
    have m : 2*a+L-2 = (α.val:ℤ)+L := by dsimp [a]; omega
    have bd : (α.val:ℤ)+L < n := by dsimp [L,n]; omega
    obtain ⟨a₁,a₂,a₃⟩ := forGen a L (by dsimp [L,n]; omega) (by omega) (by omega)
    exact ⟨a₁,a₂,a₃.trans m,(a₃.trans m).trans_lt bd⟩

/-- For arcs with aligned midpoints, the polygon crossing test is just
strict interleaving of the four endpoints. Touching an endpoint is allowed. -/
theorem cross_aligned {n L M : ℕ} (hn : 4 ≤ n)
    (hL : 2 ≤ L ∧ L ≤ n-1) (hM : 2 ≤ M ∧ M ≤ n-1) {a b : ℤ}
    (hd : -(2*(n:ℤ)) ≤ (2*b+M)-(2*a+L) ∧ (2*b+M)-(2*a+L) ≤ 2*n) :
    cross n (a,a+L) (b,b+M) = true ↔
      (a < b ∧ b < a+L ∧ a+L < b+M) ∨ (b < a ∧ a < b+M ∧ b+M < a+L) := by
  refine ⟨?_,DNM4AAux.partial_cross hn hL hM⟩
  have modAt (x : ℤ) (lo : -(2*(n:ℤ)) < x) (hi : x < 2*n) :
      x % (2*(n:ℤ)) = if x < 0 then x+2*n else x := by
    split
    · calc _ = (x+2*n) % (2*(n:ℤ)) := by simp
           _ = _ := Int.emod_eq_of_lt (by omega) (by omega)
    · exact Int.emod_eq_of_lt (by omega) hi
  have left := modAt (b-a) (by omega) (by omega)
  have right := modAt (b+M-a) (by omega) (by omega)
  have atL := Int.emod_eq_of_lt (a := (L:ℤ)) (by omega) (by omega : (L:ℤ) < 2*n)
  simp only [cross,inArc,outArc,add_sub_cancel_left,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  change (0 < (b-a)%(2*(n:ℤ)) ∧ (b-a)%(2*(n:ℤ)) < (L:ℤ)%(2*n)) ∧
      (L:ℤ)%(2*n) < (b+M-a)%(2*n) ∨
      (0 < (b+M-a)%(2*n) ∧ (b+M-a)%(2*n) < (L:ℤ)%(2*n)) ∧
      ((L:ℤ)%(2*n) < (b-a)%(2*n)) → _
  rw [left,right,atL]
  split_ifs <;> omega

theorem reflect_midpoint (pol : POLYS) (bij : BIJ) {n : ℕ} (hn : 4 ≤ n)
    {E : PE} (he : E ∈ polyElems n) (ch : isChord E = true) :
    (mid n (Ref n .SR E) = (if mid n E = 2*n then 2*(n:ℤ) else 2*n - mid n E)) ∧
    eps n .SR E = (if mid n E = 2*n then 1 else -1) ∧
    (mid n (Ref n .SR E) = mid n E → Ref n .SR E = E) := by
  cases E with
  | D => exact Bool.noConfusion ch
  | P v L =>
    have ref := mid_ref (v := v) (L := L) hn
    have h := (pol bij n hn).1 Fold.SR _ he
    have eq (e : mid n (Ref n .SR (.P v L)) = mid n (.P v L)) : Ref n .SR (.P v L) = .P v L := by
      exact congrArg (PE.P · L) (chord_eq_of_mid (DNM1Aux.p_mem.mp h.1).1 (DNM1Aux.p_mem.mp he).1 e)
    by_cases axis : mid n (.P v L) = 2*n
    · simp only [if_pos axis] at ref ⊢
      exact ⟨ref.1,ref.2,eq⟩
    · simp only [if_neg axis] at ref ⊢
      exact ⟨ref.1,ref.2,eq⟩

private theorem cut_fixed (pol : POLYS) (bij : BIJ) {po no pe ne : List ℕ}
    (row : RowParity po no pe ne) (hn : 4 ≤ rk po no pe ne) (par : rk po no pe ne % 2 = 0)
    (v : L40MS.MVx po.length no.length pe.length)
    (hx : L40VVQ.VVx.N v ∈ nverts po no pe ne) :
    let g := gen po no pe ne (.N v)
    gAct _ .SR (stdRep po no pe ne) g.pt = g.pt := by
  let n := rk po no pe ne
  let w := stdRep po no pe ne
  let g := gen po no pe ne (.N v)
  obtain ⟨he,_,hm⟩ := gen_valid hn par hx
  let E := g.elt
  have refl := reflect_midpoint pol bij hn he (rfl : isChord E = true)
  have root := (pol bij n hn).1 Fold.SR E he
  change gAct n .SR w g.pt = g.pt
  have suffice_sign (r : Ref n .SR E = E) (sign : eps n .SR E • spAct w g.label = g.label) :
      gAct n .SR w g.pt = g.pt := by
    apply Prod.ext
    · exact root.2.1.trans (congrArg _ r)
    · change sF n .SR (Theta n E) • spAct w ((2:ℤ) • g.label) = _
      rw [root.2.2,sp_smul,smul_comm,sign] <;> rfl
  cases v with
  | D => exact False.elim hm
  | F A C =>
    change mid n E = 2*n at hm
    rw [if_pos hm,if_pos hm] at refl
    apply suffice_sign (refl.2.2 (refl.1.trans hm.symm))
    rw [refl.2.1,one_smul]
    change spAct w (-stable po no pe ne A C) = -stable po no pe ne A C
    have eq : spAct w (-stable po no pe ne A C) = -(spAct w (stable po no pe ne A C)) :=
      funext fun i => mul_neg _ _
    rw [eq,fix_stable row]
  | T B C =>
    change mid n E = n at hm
    have notF : mid n E ≠ 2*n := by dsimp [n] at *; omega
    rw [if_neg notF,if_neg notF] at refl
    apply suffice_sign (refl.2.2 (by rw [refl.1,hm]; omega))
    rw [refl.2.1,neg_one_smul]
    change -spAct w (anti po no pe ne B C) = anti po no pe ne B C
    rw [fix_anti row,neg_neg]

private theorem reflect_twice (pol : POLYS) (bij : BIJ) {n : ℕ} (hn : 4≤n)
    {E : PE} (he : E ∈ polyElems n) (hp : isChord E = true) : Ref n .SR (Ref n .SR E) = E := by
  cases E with
  | D => exact Bool.noConfusion hp
  | P v L =>
    let E := PE.P v L
    let R := Ref n .SR E
    have hR := ((pol bij n hn).1 .SR E he).1
    have hRR := ((pol bij n hn).1 .SR R hR).1
    have m₁ := (reflect_midpoint pol bij hn he hp).1
    have m₂ := (reflect_midpoint pol bij hn hR rfl).1
    have bounds := mid_bounds hn E
    have m : mid n (Ref n .SR R) = mid n E := by
      change mid n R = (if mid n E = 2*n then 2*(n:ℤ) else 2*n-mid n E) at m₁
      change mid n (Ref n .SR R) = (if mid n R = 2*n then 2*(n:ℤ) else 2*n-mid n R) at m₂
      split_ifs at m₁ m₂ <;> omega
    exact congrArg (PE.P · L) (chord_eq_of_mid (DNM1Aux.p_mem.mp hRR).1 (DNM1Aux.p_mem.mp he).1 m)

def kind {a b c N : ℕ} : L40VVQ.VVx a b c N → ℕ
  | .N (.F _ _) => 0
  | .N (.T _ _) => 1
  | .C _ _ => 2
  | .N (.D _ _ _ _) => 3

private theorem gen_kind {po no pe ne : List ℕ} (hn : 4 ≤ rk po no pe ne)
    (par : rk po no pe ne % 2 = 0) {x} (hx : x ∈ nverts po no pe ne) :
    let n := rk po no pe ne
    let m := mid n (gen po no pe ne x).elt
    kind x = if m = 2*n then 0 else if m = n then 1 else 2 := by
  have hm := (gen_valid hn par hx).2.2
  cases x with
  | N v =>
    cases v with
    | F => exact (if_pos hm).symm
    | T =>
      dsimp only [kind]
      rw [if_neg (by omega),if_pos hm]
    | D => exact False.elim hm
  | C α I =>
    obtain ⟨_,ht⟩ := hm
    dsimp only [kind]
    rw [if_neg (by omega),if_neg (by omega)]

private theorem gen_inj (bij : BIJ) {po no pe ne : List ℕ} (row : RowParity po no pe ne)
    (hn : 4 ≤ rk po no pe ne) (par : rk po no pe ne % 2 = 0) {x z}
    (hx : x ∈ nverts po no pe ne) (hz : z ∈ nverts po no pe ne)
    (eq : (gen po no pe ne x).pt = (gen po no pe ne z).pt) : x = z := by
  have gx := gen_valid hn par hx
  have gz := gen_valid hn par hz
  have sameE := (bij _ hn).2.1 gx.1 gz.1 (congrArg Prod.fst eq)
  have pos := gx.2.1.symm.trans ((congrArg (wrep _) sameE).trans gz.2.1)
  have tag : kind x = kind z := by rw [gen_kind hn par hx,gen_kind hn par hz,sameE]
  have label : (gen po no pe ne x).label = (gen po no pe ne z).label := by
    funext i
    have e := congrFun (congrArg Prod.snd eq) i
    change 2 * _ = 2 * _ at e
    omega
  cases x with
  | N v =>
    cases v with
    | D => exact False.elim gx.2.2
    | F A C =>
      cases z with
      | C => simp [kind] at tag
      | N v =>
        cases v with
        | D => simp [kind] at tag
        | T => simp [kind] at tag
        | F A' C' =>
          obtain ⟨rfl,rfl⟩ := stable_inj row (neg_injective label)
          rfl
    | T B C =>
      cases z with
      | C => simp [kind] at tag
      | N v =>
        cases v with
        | D => simp [kind] at tag
        | F => simp [kind] at tag
        | T B' C' =>
          obtain ⟨rfl,rfl⟩ := anti_inj row label
          rfl
  | C α I =>
    cases z with
    | N v => cases v <;> simp [kind] at tag
    | C β J =>
      have eI := items_inj row label
      subst J
      have a := (Finset.mem_filter.mp hx).2
      have b := (Finset.mem_filter.mp hz).2
      simp only [isNVx,qv,Bool.and_eq_true,decide_eq_true_eq] at a b
      change (1:ℤ)+(α.val/2:ℕ) = 1+(β.val/2:ℕ) at pos
      have e : α = β := Fin.ext (by omega)
      subst β
      rfl

private theorem vertex_inj (bij : BIJ) (pol : POLYS) {po no pe ne : List ℕ}
    (row : RowParity po no pe ne) (hn : 4 ≤ rk po no pe ne) (par : rk po no pe ne % 2 = 0) :
    Set.InjOn (vertexAtom po no pe ne) ↑(nverts po no pe ne) := by
  intro x hx z hz eq
  let n := rk po no pe ne
  let w := stdRep po no pe ne
  let g := gen po no pe ne
  have mem : (g x).pt ∈ (vertexAtom po no pe ne z).val := by
    rw [←eq]; exact Finset.mem_insert_self _ _
  change (g x).pt ∈ ({(g z).pt,gAct n .SR w (g z).pt} : Finset _) at mem
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  apply gen_inj bij row hn par hx hz
  rcases mem with h|h
  · exact h
  · cases z with
    | N v => exact h.trans (cut_fixed pol bij row hn par v hz)
    | C α I =>
      let z : L40VVQ.VVx po.length no.length pe.length (n+1) := .C α I
      have gx := gen_valid hn par hx
      have gz := gen_valid hn par hz
      have trans := (pol bij n hn).1 Fold.SR (g z).elt gz.1
      have first : Theta n (g x).elt = Fmap n .SR (Theta n (g z).elt) := congrArg Prod.fst h
      have e := (bij n hn).2.1 gx.1 trans.1 (first.trans trans.2.1)
      have m := congrArg (mid n) e
      have gr := (reflect_midpoint pol bij hn gz.1 (rfl : isChord (g z).elt = true)).1
      have zlt : mid n (g z).elt < n := gz.2.2.2
      have zpos := (mid_bounds hn (g z).elt).1
      have neq : mid n (g z).elt ≠ 2*n := by change 4≤n at hn; omega
      have mr : mid n (g x).elt = 2*n-mid n (g z).elt := m.trans (gr.trans (if_neg neq))
      exfalso
      have bnd : mid n (g x).elt = 2*n ∨ mid n (g x).elt ≤ n := by
        cases x with
        | N v => cases v with
                 | D => exact False.elim gx.2.2
                 | F => exact Or.inl gx.2.2
                 | T => exact Or.inr gx.2.2.le
        | C => exact Or.inr gx.2.2.2.le
      have key : ∀ (A B : ℤ) (N : ℕ), A = 2*(N:ℤ) - B → 0 < B → B < N → (A = 2*N ∨ A ≤ N) → False := by
        intro A B N h1 h2 h3 h4; omega
      exact key _ _ n mr zpos zlt bnd

/-- The member of a two-chord orbit with midpoint strictly between the axes
has its entire arc in that quarter. The two disjointness tests use the
reflected chord and its antipode respectively. -/
theorem cap_bounds (fz : FZD) {n v L : ℕ} (hn : 4 ≤ n) {f : Finset PE}
    (hf : f ⊆ polyElems n) (hp : ∀ E ∈ f, isChord E = true) (hc : IsCompat n f)
    (hE : PE.P v L ∈ f) (hR : Ref n .SR (.P v L) ∈ f)
    (hc' : mid n (.P v L) < n) :
    (L:ℤ) ≤ mid n (.P v L) ∧ mid n (.P v L) + L ≤ n := by
  let E := PE.P v L
  let R := Ref n .SR E
  have he := DNM4AAux.short_of (hf hE) (hp _ hE)
  have hr := DNM4AAux.short_of (hf hR) (hp _ hR)
  have refl := mid_ref (v := v) (L := L) hn
  change (if mid n E = 2*n then _ else _) at refl
  change mid n E < n at hc'
  rw [if_neg (by omega : mid n E ≠ 2*n)] at refl
  have hmid : mid n R = 2*n - mid n E := refl.1
  have hm := mid_bounds hn E
  have order : ¬ DNM4AAux.center n R ≤ DNM4AAux.center n E := by
    change ¬ 2*wrep n R+(L:ℤ) ≤ 2*wrep n E+L
    change 2*wrep n R + (L:ℤ) - 2 = 2*n - (2*wrep n E + (L:ℤ) - 2) at hmid
    change 2*wrep n E+(L:ℤ)-2 < n at hc'
    omega
  have sep (t : Bool) :=
    DNM4AAux.laminar fz hn hf hp hc hE hR false t
  have boxes (t : Bool) := DNM4AAux.boxes hn he hr false t
  have test (t : Bool) := (boxes t).1.or ((boxes t).2.2.or (boxes t).2.1)
  have h₁ := (test false).mp (sep false)
  have h₂ := (test true).mp (sep true)
  change (L:ℤ) ≤ mid n E ∧ mid n E + L ≤ n
  dsimp [DNM4AAux.aligned,DNM4AAux.sideStart,DNM4AAux.off,DNM4AAux.offset] at h₁ h₂
  change ¬ DNM4AAux.center n (Ref n .SR (.P v L)) ≤ DNM4AAux.center n (.P v L) at order
  simp only [order,if_false,zero_mul,neg_one_mul,add_zero] at h₁ h₂
  change 2*wrep n R + (L:ℤ) - 2 = 2*n - (2*wrep n E + L - 2) at hmid
  change 0 < 2*wrep n E + (L:ℤ) - 2 ∧ _ at hm
  change 2*wrep n E+(L:ℤ)-2 < n at hc'
  change (L:ℤ) ≤ 2*wrep n E + L - 2 ∧ 2*wrep n E + L - 2 + L ≤ n
  let a := wrep n E
  let b := wrep n R
  change (a ≤ b ∧ b+L ≤ a+L) ∨ (b ≤ a ∧ a+L ≤ b+L) ∨ b+L ≤ a ∨ a+L ≤ b at h₁
  change (a ≤ b+-↑n ∧ b+-↑n+L ≤ a+L) ∨ (b+-↑n ≤ a ∧ a+L ≤ b+-↑n+L) ∨
    b+-↑n+L ≤ a ∨ a+L ≤ b+-↑n at h₂
  dsimp only [a,b] at h₁ h₂
  omega

private theorem choose_side {n : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (n:ℤ)]) :
    ∃ s : Bool, a ≡ b + (if s then (n:ℤ) else 0) [ZMOD 2*(n:ℤ)] := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp h
  by_cases even : k%2=0
  · refine ⟨false,Int.modEq_iff_dvd.mpr ⟨k/2,?_⟩⟩
    simp only [Bool.false_eq_true,ite_false,add_zero]
    calc b-a = n*k := hk
         _ = _ := by nth_rw 1 [show k=2*(k/2) by omega]; ring
  · refine ⟨true,Int.modEq_iff_dvd.mpr ⟨k/2+1,?_⟩⟩
    simp only [ite_true]
    calc b+n-a = (b-a)+n := by ring
         _ = n*(k+1) := by rw [hk]; ring
         _ = _ := by rw [show k+1=2*(k/2+1) by omega]; ring

private theorem choose_chord_side {n v L : ℕ} {g : ℤ × ℤ} (hg : g ∈ chords n (.P v L)) :
    g.2 = g.1 + L ∧ ∃ s : Bool, g.1 ≡ DNM4AAux.sideStart n (.P v L) s [ZMOD 2*(n:ℤ)] := by
  simp only [chords,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl
  · exact ⟨rfl,choose_side (DNM1Aux.rep_mod n (.P v L)).symm⟩
  · refine ⟨rfl,choose_side ?_⟩
    exact (show (v:ℤ)+n ≡ v [ZMOD (n:ℤ)] by simp [Int.ModEq]).trans
      (DNM1Aux.rep_mod n (.P v L)).symm

private theorem aligned_mod (n : ℕ) (E D : PE) (s t : Bool) :
    DNM4AAux.sideStart n D t ≡ DNM4AAux.aligned n E D s t [ZMOD 2*(n:ℤ)] := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨if s=t then 0 else if s then
    (if DNM4AAux.center n D ≤ DNM4AAux.center n E then 1 else 0)
    else (if DNM4AAux.center n D ≤ DNM4AAux.center n E then 0 else -1),?_⟩
  cases s <;> cases t <;> by_cases h : DNM4AAux.center n D ≤ DNM4AAux.center n E <;>
    simp [DNM4AAux.aligned,DNM4AAux.off,DNM4AAux.offset,DNM4AAux.sideStart,h] <;> ring

/-- Shortest distance of doubled midpoints on the boundary circle, including
the antipodal displacement if the two side choices differ. -/
private def sideDist (n : ℕ) (m₁ m₂ : ℤ) (s t : Bool) :=
  if s=t then |m₁-m₂| else 2*n-|m₁-m₂|

private theorem distance_tests {n : ℕ} (hn : 4≤n) {E D : PE} (hE : DNM4AAux.short n E)
    (hD : DNM4AAux.short n D) (s t : Bool) :
    let d := sideDist n (mid n E) (mid n D) s t
    (far n D t ⊆ far n E s ↔ d + plen n D ≤ plen n E) ∧
    (Disjoint (far n D t) (far n E s) ↔ (plen n E:ℤ) + plen n D ≤ d) ∧
    (far n E s ⊆ far n D t ↔ d + plen n E ≤ plen n D) := by
  let a := DNM4AAux.sideStart n E s
  let b := DNM4AAux.aligned n E D s t
  let L := (plen n E:ℤ)
  let M := (plen n D:ℤ)
  let d := sideDist n (mid n E) (mid n D) s t
  have boundE := mid_bounds hn E
  have boundD := mid_bounds hn D
  have dist : |(2*a+L)-(2*b+M)| = d := by
    have bE := DNM1Aux.rep_bounds hn E
    have bD := DNM1Aux.rep_bounds hn D
    dsimp only [a,b,L,M,d]
    simp only [sideDist,DNM4AAux.aligned,DNM4AAux.sideStart,DNM4AAux.off,
      DNM4AAux.offset,DNM4AAux.center,mid]
    by_cases hc : 2 * wrep n D + (plen n D:ℤ) ≤ 2 * wrep n E + (plen n E:ℤ) <;>
    cases s <;> cases t <;> simp only [hc, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, ite_true,
      ite_false, one_mul, neg_one_mul, zero_mul, add_zero, abs_eq_max_neg, max_def] <;> split_ifs <;> omega
  obtain ⟨sub,dis,rev⟩ := DNM4AAux.boxes hn hE hD s t
  rw [sub,dis,rev]
  change ((a ≤ b ∧ b+M ≤ a+L) ↔ d+M ≤ L) ∧
    ((b+M ≤ a ∨ a+L ≤ b) ↔ L+M ≤ d) ∧ ((b ≤ a ∧ a+L ≤ b+M) ↔ d+L ≤ M)
  rw [←dist,abs_eq_max_neg]
  omega

/-- Converse to laminarity for two chord pairs. The side quantifiers
include both antipodes and the two tests include touching endpoints. -/
private theorem poly_of_laminar {n v d L M : ℕ} (hn : 4 ≤ n)
    (hL : 2 ≤ L ∧ L ≤ n-1) (hM : 2 ≤ M ∧ M ≤ n-1)
    (lam : ∀ s t : Bool, far n (.P d M) t ⊆ far n (.P v L) s ∨
      far n (.P v L) s ⊆ far n (.P d M) t ∨ Disjoint (far n (.P d M) t) (far n (.P v L) s)) :
    polyCompat n (.P v L) (.P d M) = true := by
  simp only [polyCompat,List.all_eq_true,Bool.not_eq_true']
  intro g hg h hh
  obtain ⟨eg,s,gs⟩ := choose_chord_side hg
  obtain ⟨eh,t,ht⟩ := choose_chord_side hh
  let E := PE.P v L
  let D := PE.P d M
  let a := DNM4AAux.sideStart n E s
  let b := DNM4AAux.aligned n E D s t
  have ca : cross n (g.1,g.1+L) (h.1,h.1+M) = cross n (a,a+L) (b,b+M) :=
    DNM4AAux.cross_congr gs (ht.trans (aligned_mod n E D s t))
  have eqg : g = (g.1,g.1+L) := Prod.ext rfl eg
  have eqh : h = (h.1,h.1+M) := Prod.ext rfl eh
  have same : cross n g h = cross n (a,a+L) (b,b+M) :=
    (congrArg₂ (cross n) eqg eqh).trans ca
  rw [same,Bool.eq_false_iff]
  intro crosses
  have inter := (cross_aligned hn hL hM (DNM4AAux.placement hn E D s t)).mp crosses
  have boxes := DNM4AAux.boxes (E := E) (F := D) hn hL hM s t
  have dirs := (boxes.1.or (boxes.2.2.or boxes.2.1)).mp (lam s t)
  change (a ≤ b ∧ b+M ≤ a+L) ∨ (b ≤ a ∧ a+L ≤ b+M) ∨ b+M ≤ a ∨ a+L ≤ b at dirs
  change (a < b ∧ b < a+L ∧ a+L < b+M) ∨ (b < a ∧ a < b+M ∧ b+M < a+L) at inter
  omega

private theorem cap_sides_disjoint {n v L : ℕ} (hn : 4 ≤ n)
    (hL : 2 ≤ L ∧ L ≤ n-1) (lo : (L:ℤ) ≤ mid n (.P v L))
    (hi : mid n (.P v L) + L ≤ n) (s t : Bool) :
    Disjoint (far n (Ref n .SR (.P v L)) t) (far n (.P v L) s) := by
  let E := PE.P v L
  let R := Ref n .SR E
  have H := mid_ref (v := v) (L := L) hn
  change (if mid n E = 2*n then _ else _) at H
  change mid n E + L ≤ n at hi
  have neq : mid n E ≠ 2*n := by omega
  rw [if_neg neq] at H
  have eq : 2*wrep n R + (L:ℤ) - 2 = 2*n - (2*wrep n E + L - 2) := H.1
  change (L:ℤ) ≤ 2*wrep n E + L - 2 at lo
  change 2*wrep n E + (L:ℤ) - 2 + L ≤ n at hi
  have order : ¬ DNM4AAux.center n R ≤ DNM4AAux.center n E := by
    change ¬ 2*wrep n R + (L:ℤ) ≤ 2*wrep n E + L
    omega
  apply (DNM4AAux.boxes (E := E) (F := R) hn hL hL s t).2.1.mpr
  cases s <;> cases t <;>
    simp only [DNM4AAux.sideStart,DNM4AAux.aligned,DNM4AAux.off,DNM4AAux.offset,
      order,reduceCtorEq,if_true,if_false,zero_mul,add_zero,neg_one_mul] <;>
    change _ + (L:ℤ) ≤ _ ∨ _ + (L:ℤ) ≤ _ <;> omega

private theorem eps_back {n : ℕ} {F : Fold} {E : PE} (h : Ref n F (Ref n F E) = E) :
    eps n F (Ref n F E) = eps n F E := by
  unfold eps
  rw [h,ref_length]
  rw [show cen F - wrep n (Ref n F E) - (plen n E : ℤ) - wrep n E =
    cen F - wrep n E - (plen n E : ℤ) - wrep n (Ref n F E) by ring]

private theorem square_on_fixed (bij : BIJ) (pol : POLYS) (td : TRANSDIM)
    {n : ℕ} (hn : 4 ≤ n) {F : Fold} {w u : SPerm n} (hw : IsEven w)
    {f : Finset PE} (hf : f ⊆ polyElems n) (hc : IsCompat n f) (hu : IsEven u)
    (fix : gImg n F w (sigma n f u) = sigma n f u) {E : PE} (hE : E ∈ f) :
    gAct n F w (gAct n F w (Theta n E,fvec n u E)) = (Theta n E,fvec n u E) ∧
      spAct w (spAct w (fvec n u E)) = fvec n u E := by
  obtain ⟨hr,step⟩ := act_on_fixed bij pol hn hf fix E hE
  have back := (act_on_fixed bij pol hn hf fix _ hr).2
  have invol := ((td bij pol n hn F w hw).2.2.2.2 f hf hc u hu fix).1 E hE
  rw [invol] at back
  refine ⟨by rw [step,back],?_⟩
  have e₁ := (pol bij n hn).1 F E (hf hE)
  have e₂ := (pol bij n hn).1 F _ (hf hr)
  have es : eps n F E * eps n F E = 1 := by unfold eps; split <;> decide
  have eq := congrArg Prod.snd (calc
    gAct n F w (gAct n F w (Theta n E,fvec n u E)) =
      gAct n F w (Theta n (Ref n F E),fvec n u (Ref n F E)) := congrArg _ step
    _ = _ := back)
  change sF n F (Fmap n F (Theta n E)) • spAct w (sF n F (Theta n E) • spAct w _) = _ at eq
  rwa [e₁.2.1,e₂.2.2,e₁.2.2,eps_back invol,sp_smul,smul_smul,es,one_smul] at eq

private theorem no_diameter (bij : BIJ) (pol : POLYS) (td : TRANSDIM)
    (po no pe ne : List ℕ) (ho : ∀ x ∈ no, x % 2 = 1)
    (he : ∀ x ∈ ne, x % 2 = 0 ∧ 0 < x) (hne : ne ≠ [])
    (hw : IsEven (stdRep po no pe ne)) (hn : 4 ≤ rk po no pe ne)
    {a : AtomC (rk po no pe ne)} (ha : a ∈ atomsC _ .SR (stdRep po no pe ne)) :
    ∀ p ∈ a.val, ∃ E ∈ polyElems (rk po no pe ne), isChord E = true ∧ Theta _ E = p.1 := by
  let n := rk po no pe ne
  let w := stdRep po no pe ne
  have h := Finset.mem_filter.mp (mem_atoms.mp ha)
  obtain ⟨f,hf,hc,u,hu,eq⟩ := ((td bij pol n hn .SR w hw).1 _).mp h.1
  have fix := h.2.2.1
  rw [eq] at fix
  intro p hp
  rw [eq] at hp
  obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp hp
  refine ⟨E,hf hE,?_,rfl⟩
  cases E with
  | P => rfl
  | D v c =>
    have kl : 0 < ne.length := List.length_pos_iff.mpr hne
    let k : Fin ne.length := ⟨0,kl⟩
    have hk := he _ (List.getElem_mem (l := ne) k.isLt)
    let B := neBlock po no pe ne (fun x hx => by have := ho x hx; omega) (fun x hx => (he x hx).2) k
    let j := B.coord ⟨0,hk.2⟩
    have sq := (square_on_fixed bij pol td hn hw hf hc hu fix hE).2
    have zero : fvec n u (.D v c) j = 0 := negEven_square_zero B hk.1 sq _
    have shape := DNM4BAux.diameter_full hn v c (u.1.symm j)
    change (if u.2 j then -1 else 1) * xtwo n (.D v c) (u.1.symm j) = 0 at zero
    rcases shape with sh|sh <;> rw [sh] at zero <;> split at zero <;> norm_num at zero

theorem face_subset {n : ℕ} {s t : Finset (Vec n × Vec n)}
    (hs : IsFace n s) (ht : t ⊆ s) : IsFace n t := by
  classical
  obtain ⟨f, hf, hc, u, hu, rfl⟩ := hs
  let v := fun E => (Theta n E, spAct u (xtwo n E))
  let g := f.filter fun E => v E ∈ t
  have sub : g ⊆ f := Finset.filter_subset _ _
  refine ⟨g, sub.trans hf, fun E hE D hD => hc E (sub hE) D (sub hD), u, hu, ?_⟩
  ext p
  constructor
  · intro h
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp (ht h)
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hE,h⟩)
  · intro h
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hE).2

/-- Every atom is one orbit of one or two points. Conversely any such orbit
whose underlying set is a concrete face is an atom. -/
private theorem orbit_iff (bij : BIJ) (pol : POLYS) (td : TRANSDIM) {n : ℕ} (hn : 4 ≤ n)
    {F : Fold} {w : SPerm n} (hw : IsEven w) (a : AtomC n) :
    a ∈ atomsC n F w ↔ IsFace n a.val ∧ ∃ p, a.val = {p,gAct n F w p} ∧
      gAct n F w (gAct n F w p) = p := by
  classical
  have cpf := (td bij pol n hn F w hw).1
  rw [mem_atoms]
  change a.val ∈ (cpfC n).filter _ ↔ _
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨ha,⟨p,hp⟩,fix,least⟩
    have face := (cpf _).mp ha
    refine ⟨face,p,?_⟩
    obtain ⟨f,hf,hc,u,hu,eq⟩ := face
    have closed : gAct n F w p ∈ a.val := fix ▸ Finset.mem_image_of_mem _ hp
    have sub : ({p,gAct n F w p} : Finset _) ⊆ a.val := by simpa [Finset.insert_subset_iff] using And.intro hp closed
    have fa := face_subset ((cpf _).mp ha) sub
    have sq : gAct n F w (gAct n F w p) = p := by
      rw [eq] at hp fix
      obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp hp
      exact (square_on_fixed bij pol td hn hw hf hc hu fix hE).1
    refine ⟨(least _ ((cpf _).mpr fa) sub (by simp) ?_).symm,sq⟩
    simp [gImg,sq,Finset.pair_comm]
  · rintro ⟨face,p,eq,sq⟩
    refine ⟨(cpf _).mpr face,eq ▸ (by simp),?_,?_⟩
    · rw [eq]
      simp [gImg,sq,Finset.pair_comm]
    · intro t ht sub non fixed
      have closed (q) (hq : q ∈ t) : gAct n F w q ∈ t := fixed ▸ Finset.mem_image_of_mem _ hq
      obtain ⟨q,hq⟩ := non
      have qmem := sub hq
      rw [eq] at qmem
      simp only [Finset.mem_insert,Finset.mem_singleton] at qmem
      have hp : p ∈ t := by
        rcases qmem with rfl|rfl
        · exact hq
        · simpa [sq] using closed _ hq
      exact Finset.Subset.antisymm sub (eq ▸ (by simpa [Finset.insert_subset_iff] using And.intro hp (closed _ hp)))

/-- A family of chord vertices is a face if each pair, including each diagonal
pair, belongs to some concrete face. The witnesses may use different frames. -/
private theorem flag_chords (bij : BIJ) (pol : POLYS) (fz : FZD) {n : ℕ}
    (hn : 4 ≤ n) (s : Finset (Vec n × Vec n))
    (ch : ∀ p ∈ s, ∃ E ∈ polyElems n, isChord E = true ∧ Theta n E = p.1)
    (pairs : ∀ p ∈ s, ∀ q ∈ s, ∃ t, IsFace n t ∧ p ∈ t ∧ q ∈ t) : IsFace n s := by
  classical
  let f := (polyElems n).filter fun E => ∃ z : Vec n, (Theta n E,z) ∈ s
  have hf : f ⊆ polyElems n := Finset.filter_subset _ _
  have hit (E) (h : E ∈ f) : ∃ z : Vec n, (Theta n E,z) ∈ s := (Finset.mem_filter.mp h).2
  let y (E : PE) : Vec n := if h : E ∈ f then (hit E h).choose else 0
  have hy (E) (h : E ∈ f) : (Theta n E,y E) ∈ s := by
    simpa [y,h] using (hit E h).choose_spec
  have hp (E) (h : E ∈ f) : isChord E = true := by
    obtain ⟨D,hD,hd,eq⟩ := ch _ (hy E h)
    exact (bij n hn).2.1 hD (hf h) eq ▸ hd
  have liftPt {t : Finset PE} {u : SPerm n} (ht : t ⊆ polyElems n) {E z}
      (he : E ∈ polyElems n) (h : (Theta n E,z) ∈ sigma n t u) :
      E ∈ t ∧ z = spAct u (xtwo n E) := by
    obtain ⟨D,hD,eq⟩ := Finset.mem_image.mp h
    have : D = E := (bij n hn).2.1 (ht hD) he (congrArg Prod.fst eq)
    subst D
    exact ⟨hD,(congrArg Prod.snd eq).symm⟩
  have chart (E) (hE : E ∈ f) (D) (hD : D ∈ f) :
      ∃ t, t ⊆ polyElems n ∧ IsCompat n t ∧ E ∈ t ∧ D ∈ t ∧
        ∃ u : SPerm n, IsEven u ∧ y E = spAct u (xtwo n E) ∧ y D = spAct u (xtwo n D) := by
    obtain ⟨_,⟨t,ht,hc,u,hu,rfl⟩,he,hd⟩ := pairs _ (hy E hE) _ (hy D hD)
    obtain ⟨het,hye⟩ := liftPt ht (hf hE) he
    obtain ⟨hdt,hyd⟩ := liftPt ht (hf hD) hd
    exact ⟨t,ht,hc,het,hdt,u,hu,hye,hyd⟩
  have hc : IsCompat n f := by
    intro E hE D hD
    obtain ⟨t,_,ct,et,dt,_⟩ := chart E hE D hD
    exact ct E et D dt
  have localRules (E) (hE : E ∈ f) (D) (hD : D ∈ f) :
      L1 n {E,D} y ∧ L2 n {E,D} y := by
    have sub : ({E,D} : Finset PE) ⊆ f := by simpa [Finset.insert_subset_iff] using And.intro hE hD
    have comp : IsCompat n {E,D} := fun a ha b hb => hc a (sub ha) b (sub hb)
    obtain ⟨_,_,_,_,_,u,hu,ye,yd⟩ := chart E hE D hD
    apply (unitProof_VECC bij pol fz n hn _ (sub.trans hf) (fun a ha => hp a (sub ha)) comp y).mp
    apply (DNM4AAux.faceOrb bij hn (sub.trans hf) comp y).mpr
    exact ⟨u,hu,by simpa using And.intro ye yd⟩
  have eq : s = cfg n f y := by
    ext p
    constructor
    · intro h
      obtain ⟨E,he,_,eq⟩ := ch p h
      have pEq : (Theta n E, p.2) = p := Prod.ext eq rfl
      have hin : (Theta n E,p.2) ∈ s := pEq ▸ h
      have hE : E ∈ f := Finset.mem_filter.mpr ⟨he,_,hin⟩
      obtain ⟨_,⟨t,ht,_,u,_,rfl⟩,h₁,h₂⟩ := pairs _ (hy E hE) _ hin
      have ey := (liftPt ht he h₁).2.trans (liftPt ht he h₂).2.symm
      exact Finset.mem_image.mpr ⟨E,hE,Prod.ext eq ey⟩
    · intro h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      exact hy a ha
  rw [eq]
  apply (unitProof_VECC bij pol fz n hn f hf hp hc y).mpr
  exact ⟨fun E hE => (localRules E hE E hE).1 E (by simp),
    fun E hE D hD => (localRules E hE D hD).2 E (by simp) D (by simp)⟩

private def pairTests {n : ℕ} (E : PE) (y : Vec n) (D : PE) (z : Vec n) : Prop :=
  ∀ s t : Bool,
    (far n D t ⊆ far n E s → lsub (lab z t) (lab y s)) ∧
    (Disjoint (far n D t) (far n E s) → ldisj (lab z t) (lab y s))

private theorem self_tests {n : ℕ} (hn : 4 ≤ n) {E : PE} (he : DNM4AAux.short n E)
    (v : Vec n) : pairTests E v E v := by
  intro s t
  obtain ⟨sub,dis,_⟩ := distance_tests hn he he s t
  rw [sub,dis]
  have hp : (0:ℤ) < plen n E := by have := he.1; omega
  by_cases eq : s = t
  · subst t
    constructor
    · exact fun _ _ _ => rfl
    · intro impossible
      simp [sideDist] at impossible
      omega
  · constructor
    · intro impossible
      simp [sideDist,eq] at impossible
      omega
    · intro _ i hi
      cases s <;> cases t <;> simp_all [lab] <;> omega

private theorem far_nonempty {n} (E : PE) (s : Bool) (h : 0 < plen n E) : (far n E s).Nonempty :=
  Finset.image_nonempty.mpr ⟨0,Finset.mem_range.mpr h⟩

private theorem pair_disjoint_labels {n} {E D : PE} {v z : Vec n} (hlen : 0 < plen n D)
    (sep : ∀ s t, Disjoint (far n D t) (far n E s)) (labels : ∀ i, v i = 0 ∨ z i = 0) :
    pairTests E ((2:ℤ) • v) D ((2:ℤ) • z) := by
  intro s t
  constructor
  · intro sub
    obtain ⟨p,hp⟩ := far_nonempty D t hlen
    exact (Finset.disjoint_left.mp (sep s t) hp (sub hp)).elim
  · intro _ i hi
    rcases labels i with h|h <;> simp [lab,h] at hi ⊢ <;> omega

private def sideVec {n : ℕ} (s : Bool) (v : Vec n) : Vec n := if s then -v else v

private theorem lab_two {n : ℕ} (v : Vec n) (s : Bool) : lab ((2:ℤ) • v) s = sideVec s v := by
  funext i
  cases s <;> simp [lab,sideVec]

private theorem lsub_antisymm {n : ℕ} {v z : Vec n} (vz : lsub v z) (zv : lsub z v) : v = z := by
  funext i
  by_cases h : v i = 0
  · by_cases e : z i = 0
    · exact h.trans e.symm
    · exact zv i e
  · exact (vz i h).symm

private theorem ldisj_symm {n : ℕ} {v z : Vec n} (h : ldisj v z) : ldisj z v := by
  intro i hi e
  exact h i (e ▸ hi) e.symm

private def distRule {n : ℕ} (d L M : ℤ) (v z : Vec n) : Prop :=
  (d+M ≤ L ∨ d+L ≤ M ∨ L+M ≤ d) ∧ (d+M ≤ L → lsub z v) ∧
    (d+L ≤ M → lsub v z) ∧ (L+M ≤ d → ldisj z v)

private theorem singleton_chord (bij : BIJ) (pol : POLYS) (fz : FZD) {n : ℕ} (hn : 4 ≤ n)
    {E : PE} (he : E ∈ polyElems n) (ch : isChord E = true) (v : Vec n) :
    IsFace n {(Theta n E,(2:ℤ) • v)} ↔
      (∀ i, signedEntry (v i)) ∧ wt v = plen n E - 1 := by
  have compat : IsCompat n {E} := by intro a ha b hb nd; simp_all
  have iff := unitProof_VECC bij pol fz n hn {E} (by simpa) (by simpa) compat (fun _ => (2:ℤ) • v)
  have L₂ : L2 n {E} (fun _ => (2:ℤ) • v) := by
    intro A hA B hB
    simp only [Finset.mem_singleton] at hA hB
    subst A; subst B
    exact self_tests hn (DNM4AAux.short_of he ch) _
  simp only [cfg,Finset.image_singleton] at iff
  refine iff.trans ?_
  rw [iff_true_intro L₂,and_true]
  simp only [L1,Finset.mem_singleton,forall_eq]
  change ((∀ i, 2*v i=0 ∨ 2*v i=2 ∨ 2*v i= -2) ∧
    (Finset.univ.filter fun i => 2*v i ≠ 0).card = _) ↔ _
  have entries (i) : (2*v i=0 ∨ 2*v i=2 ∨ 2*v i= -2) ↔ signedEntry (v i) := by
    unfold signedEntry; omega
  have nz (i) : 2*v i ≠ 0 ↔ v i ≠ 0 := by omega
  simp only [entries,nz,wt]

private theorem halve_chord (bij : BIJ) (pol : POLYS) (fz : FZD) {n : ℕ} (hn : 4 ≤ n)
    {E : PE} (he : E ∈ polyElems n) (ch : isChord E = true) {z : Vec n}
    (hz : IsFace n {(Theta n E,z)}) : ∃ v : Vec n,
      (2:ℤ) • v = z ∧ (∀ i, signedEntry (v i)) ∧ wt v = plen n E - 1 := by
  have good := (unitProof_VECC bij pol fz n hn {E} (by simpa) (by simpa)
    (by intro a ha b hb nd; simp_all) (fun _ => z)).mp (by simpa [cfg] using hz)
  let v (i : Fin n) := z i / 2
  have eq : (2:ℤ) • v = z := by
    funext i
    have shape := (good.1 E (by simp)).1 i
    change 2 * (z i / 2) = z i
    change z i = 0 ∨ z i = 2 ∨ z i = -2 at shape
    omega
  exact ⟨v,eq,(singleton_chord bij pol fz hn he ch v).mp (eq ▸ hz)⟩

private theorem gen_singleton (bij : BIJ) (pol : POLYS) (fz : FZD)
    {po no pe ne : List ℕ} (row : RowParity po no pe ne) (hn : 4 ≤ rk po no pe ne)
    (par : rk po no pe ne % 2 = 0) {x} (hx : x ∈ nverts po no pe ne) :
    IsFace (rk po no pe ne) {(gen po no pe ne x).pt} := by
  let g := gen po no pe ne x
  apply (singleton_chord bij pol fz hn (gen_valid hn par hx).1 (rfl : isChord g.elt = true) g.label).mpr
  change (∀ i, signedEntry (g.label i)) ∧ wt g.label = g.len - 1
  cases x with
  | N v =>
    cases v with
    | D => exact False.elim (gen_valid hn par hx).2.2
    | F A C =>
      exact ⟨fun i => signed_neg (signed_stable po no pe ne A C i),
        (wt_neg _).trans (wt_stable po no pe ne A C)⟩
    | T B C =>
      exact ⟨signed_anti po no pe ne B C,wt_anti po no pe ne B C⟩
  | C α I =>
    refine ⟨signed_items po no pe ne I,?_⟩
    change wt (items po no pe ne I) = (L40VVQ.beta pe α.val I - α.val)/2-1
    have := wt_items po no pe ne row.peEven I
    unfold L40VVQ.beta; omega

/-- Once the individual vertices are faces, the pair tests need only compare
different vertices. Equal roots still require equal fibre coordinates. -/
private theorem two_chords (bij : BIJ) (pol : POLYS) (fz : FZD) {n : ℕ} (hn : 4 ≤ n)
    {E D : PE} {y z : Vec n} (hE : E ∈ polyElems n) (hD : D ∈ polyElems n)
    (cE : isChord E = true) (cD : isChord D = true)
    (pE : IsFace n {(Theta n E,y)}) (pD : IsFace n {(Theta n D,z)}) :
    IsFace n {(Theta n E,y),(Theta n D,z)} ↔
      (E = D → y = z) ∧
      (E ≠ D → polyCompat n E D = true ∧ polyCompat n D E = true) ∧
      pairTests E y D z ∧ pairTests D z E y := by
  classical
  let f : Finset PE := {E,D}
  let Y (X : PE) := if X = E then y else z
  have hf : f ⊆ polyElems n := by simpa [f,Finset.insert_subset_iff] using And.intro hE hD
  have ch : ∀ X ∈ f, isChord X = true := by simpa [f] using And.intro cE cD
  have yE : Y E = y := if_pos rfl
  have yD (h : E = D → y = z) : Y D = z := by
    by_cases e : D = E
    · rw [e,yE]; exact h e.symm
    · exact if_neg e
  have eq (h : E = D → y = z) :
      cfg n f Y = {(Theta n E,y),(Theta n D,z)} := by simp [cfg,f,yE,yD h]
  have singleton (X : PE) (x : Vec n) (hX : X ∈ polyElems n) (cX : isChord X = true)
      (pX : IsFace n {(Theta n X,x)}) :
      L1 n {X} (fun _ => x) ∧ pairTests X x X x := by
    have good := (unitProof_VECC bij pol fz n hn {X} (by simpa)
      (by simpa) (by intro a ha b hb ne; simp_all) (fun _ => x)).mp (by simpa [cfg] using pX)
    exact ⟨good.1,good.2 X (by simp) X (by simp)⟩
  constructor
  · intro face
    obtain ⟨t,ht,ct,u,hu,e⟩ := face
    have see (X : PE) (x : Vec n) (hX : X ∈ polyElems n)
        (hx : (Theta n X,x) ∈ sigma n t u) : X ∈ t ∧ x = spAct u (xtwo n X) := by
      obtain ⟨C,hC,eq'⟩ := Finset.mem_image.mp hx
      have ex : C = X := (bij n hn).2.1 (ht hC) hX (congrArg Prod.fst eq')
      subst C
      exact ⟨hC,(congrArg Prod.snd eq').symm⟩
    obtain ⟨et,ey⟩ := see E y hE (e ▸ (by simp))
    obtain ⟨dt,dz⟩ := see D z hD (e ▸ (by simp))
    have same : E = D → y = z := fun h => ey.trans (h ▸ dz.symm)
    have sub : f ⊆ t := by simpa [f,Finset.insert_subset_iff] using And.intro et dt
    have comp : IsCompat n f := fun a ha b hb => ct a (sub ha) b (sub hb)
    have good := (unitProof_VECC bij pol fz n hn f hf ch comp Y).mp
      (eq same ▸ (show IsFace n {(Theta n E,y),(Theta n D,z)} from ⟨t,ht,ct,u,hu,e⟩))
    refine ⟨same,fun nd => ⟨(fz n hn E hE D hD nd).mp (ct E et D dt nd),
      (fz n hn D hD E hE nd.symm).mp (ct D dt E et nd.symm)⟩,?_,?_⟩
    · simpa only [pairTests,yE,yD same] using good.2 E (by simp [f]) D (by simp [f])
    · simpa only [pairTests,yE,yD same] using good.2 D (by simp [f]) E (by simp [f])
  · rintro ⟨same,polys,ed,de⟩
    have comp : IsCompat n f := by
      intro a ha b hb nd
      simp only [f,Finset.mem_insert,Finset.mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      · exact (nd rfl).elim
      · exact (fz n hn _ hE _ hD nd).mpr (polys nd).1
      · exact (fz n hn _ hD _ hE nd).mpr (polys nd.symm).2
      · exact (nd rfl).elim
    rw [← eq same]
    apply (unitProof_VECC bij pol fz n hn f hf ch comp Y).mpr
    obtain ⟨L₁,L₂⟩ := singleton E y hE cE pE
    obtain ⟨M₁,M₂⟩ := singleton D z hD cD pD
    constructor
    · intro a ha
      simp only [f,Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl
      · simpa [yE] using L₁ _ (by simp)
      · simpa [yD same] using M₁ _ (by simp)
    · intro a ha b hb
      change pairTests a (Y a) b (Y b)
      simp only [f,Finset.mem_insert,Finset.mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
        simp only [yE,yD same] <;> assumption

private theorem face_distance (bij : BIJ) (pol : POLYS) (fz : FZD)
    {n a b L M : ℕ} (hn : 4≤n) {v z : Vec n}
    (he : PE.P a L ∈ polyElems n) (hd : PE.P b M ∈ polyElems n)
    (ve : IsFace n {(Theta n (.P a L),(2:ℤ) • v)}) (zd : IsFace n {(Theta n (.P b M),(2:ℤ) • z)}) :
    let E := PE.P a L
    let D := PE.P b M
    IsFace n {(Theta n E,(2:ℤ) • v),(Theta n D,(2:ℤ) • z)} ↔
      ∀ s t : Bool, distRule (sideDist n (mid n E) (mid n D) s t) L M (sideVec s v) (sideVec t z) := by
  let E := PE.P a L
  let D := PE.P b M
  have eL := (DNM1Aux.p_mem.mp he).2
  have dM := (DNM1Aux.p_mem.mp hd).2
  have geo (s t) := distance_tests (E := E) (D := D) hn eL dM s t
  have iff := two_chords bij pol fz hn he hd rfl rfl ve zd
  refine ⟨?_,?_⟩
  · intro face
    obtain ⟨_,compat,ed,de⟩ := iff.mp face
    let f : Finset PE := {E,D}
    have sub : f ⊆ polyElems n := by simpa [f,Finset.insert_subset_iff] using And.intro he hd
    have comp : IsCompat n f := by
      intro x hx y hy nd
      simp only [f,Finset.mem_insert,Finset.mem_singleton] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
      · exact (nd rfl).elim
      · exact (fz n hn E he D hd nd).mpr (compat nd).1
      · exact (fz n hn D hd E he nd).mpr (compat nd.symm).2
      · exact (nd rfl).elim
    intro s t
    have lam := DNM4AAux.laminar fz hn sub (by simp [f,E,D,isChord]) comp (by simp [f] : E ∈ f)
      (by simp [f] : D ∈ f) s t
    obtain ⟨inc,dis,rev⟩ := geo s t
    have ed' := ed s t
    have de' := de t s
    simp only [lab_two] at ed' de'
    exact ⟨(inc.or (rev.or dis)).mp lam,fun h => ed'.1 (inc.mpr h),
      fun h => de'.1 (rev.mpr h),fun h => ed'.2 (dis.mpr h)⟩
  · intro rule
    apply iff.mpr
    have lam (s t : Bool) := ((geo s t).1.or ((geo s t).2.2.or (geo s t).2.1)).mpr (rule s t).1
    refine ⟨?_,fun _ => ⟨poly_of_laminar hn eL dM lam,poly_of_laminar hn dM eL ?_⟩,?_,?_⟩
    · intro e
      have m : mid n E = mid n D := congrArg _ e
      have len : L = M := congrArg (plen n) e
      have h := rule false false
      change distRule (sideDist n (mid n E) (mid n D) false false) L M v z at h
      simp only [distRule,sideDist,if_true,m,sub_self,abs_zero,zero_add,len,le_refl,true_or,
        true_and,forall_const] at h
      exact congrArg ((2:ℤ) • ·) (lsub_antisymm h.2.1 h.1)
    · intro s t
      rcases lam t s with h|h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h.symm)
    · intro s t
      rw [lab_two,lab_two]
      exact ⟨fun h => (rule s t).2.1 ((geo s t).1.mp h),
        fun h => (rule s t).2.2.2 ((geo s t).2.1.mp h)⟩
    · intro t s
      rw [lab_two,lab_two]
      exact ⟨fun h => (rule s t).2.2.1 ((geo s t).2.2.mp h),
        fun h => ldisj_symm ((rule s t).2.2.2 ((geo s t).2.1.mp h.symm))⟩

private theorem chord_action (bij : BIJ) (pol : POLYS) {n : ℕ} (hn : 4≤n)
    {E : PE} (he : E ∈ polyElems n) (w : SPerm n) (v : Vec n) :
    gAct n .SR w (Theta n E,(2:ℤ) • v) =
      (Theta n (Ref n .SR E),(2:ℤ) • (eps n .SR E • spAct w v)) := by
  have eq := (pol bij n hn).1 Fold.SR E he
  unfold gAct
  rw [eq.2.1,eq.2.2,sp_smul,smul_comm]

private theorem join_iff (bij : BIJ) (pol : POLYS) (fz : FZD) {n : ℕ} (hn : 4 ≤ n)
    {s t : Finset (Vec n × Vec n)} (hs : IsFace n s) (ht : IsFace n t)
    (ch : ∀ p ∈ s∪t, ∃ E ∈ polyElems n, isChord E = true ∧ Theta n E = p.1) :
    IsFace n (s∪t) ↔ ∀ p ∈ s, ∀ q ∈ t, IsFace n {p,q} := by
  constructor
  · intro h p hp q hq
    exact face_subset h (by
      simpa [Finset.insert_subset_iff] using
        And.intro (Finset.mem_union_left t hp) (Finset.mem_union_right s hq))
  · intro pairs
    apply flag_chords bij pol fz hn _ ch
    intro p hp q hq
    rcases Finset.mem_union.mp hp with ps|pt <;> rcases Finset.mem_union.mp hq with qs|qt
    · exact ⟨s,hs,ps,qs⟩
    · exact ⟨_,pairs p ps q qt,by simp,by simp⟩
    · exact ⟨_,pairs q qs p pt,by simp,by simp⟩
    · exact ⟨t,ht,pt,qt⟩

private theorem cap_sound (bij : BIJ) (pol : POLYS) (fz : FZD) {n v L : ℕ} (hn : 4≤n)
    (w : SPerm n) (X : Vec n) (he : PE.P v L ∈ polyElems n)
    (low : (L:ℤ) ≤ mid n (.P v L)) (hi : mid n (.P v L) + L ≤ n)
    (signed : ∀ i, signedEntry (X i)) (mass : wt X = L-1)
    (sq : spAct w (spAct w X) = X) (free : ∀ i, X i = 0 ∨ spAct w X i = 0) :
    let p := (Theta n (.P v L),(2:ℤ) • X)
    IsFace n {p,gAct n .SR w p} ∧ gAct n .SR w (gAct n .SR w p) = p := by
  let E := PE.P v L
  let R := Ref n .SR E
  let Z := - spAct w X
  have hL := (DNM1Aux.p_mem.mp he).2
  have er := ((pol bij n hn).1 Fold.SR E he).1
  have mir := reflect_midpoint pol bij hn he (rfl : isChord E = true)
  have inv := reflect_twice pol bij hn he (rfl : isChord E = true)
  have notF : mid n E ≠ 2*n := by change mid n E + L ≤ n at hi; omega
  have ep : eps n .SR E = -1 := mir.2.1.trans (if_neg notF)
  have forward : gAct n .SR w (Theta n E,(2:ℤ) • X) = (Theta n R,(2:ℤ) • Z) := by
    rw [chord_action bij pol hn he,ep,neg_one_smul]
  have sep := cap_sides_disjoint hn hL low hi
  have apart : ∀ i, X i=0 ∨ Z i=0 := fun i => (free i).imp_right fun e => by simp [Z,e]
  have pE := (singleton_chord bij pol fz hn he rfl X).mpr ⟨signed,mass⟩
  have pR := (singleton_chord bij pol fz hn er (rfl : isChord R = true) Z).mpr
    ⟨fun i => signed_neg (sp_signed w signed i),(wt_neg _).trans ((wt_spAct w X).trans mass)⟩
  change IsFace n {(Theta n E,(2:ℤ) • X),gAct n .SR w (Theta n E,(2:ℤ) • X)} ∧ _
  constructor
  · rw [forward]
    apply (two_chords bij pol fz hn he er rfl rfl pE pR).mpr
    refine ⟨?_,fun _ => ⟨?_,?_⟩,pair_disjoint_labels (by change 0<L; omega) sep apart,
      pair_disjoint_labels (by change 0<L; omega) (fun s t => (sep t s).symm) (fun i => (apart i).symm)⟩
    · intro eq
      have m := congrArg (mid n) eq
      have mr : mid n R = 2*n - mid n E := mir.1.trans (if_neg notF)
      change mid n E + L ≤ n at hi
      change mid n E = mid n R at m
      exfalso; omega
    · exact poly_of_laminar hn hL hL (fun s t => Or.inr (Or.inr (sep s t)))
    · exact poly_of_laminar hn hL hL (fun s t => Or.inr (Or.inr (sep t s).symm))
  · change gAct n .SR w (gAct n .SR w (Theta n E,(2:ℤ) • X)) = _
    rw [forward,chord_action bij pol hn er]
    change (Theta n (Ref n .SR (Ref n .SR E)),_) = _
    rw [inv]
    have ez : eps n .SR R = -1 := (eps_back inv).trans ep
    have wz : spAct w Z = -X := by
      have neg : spAct w Z = -(spAct w (spAct w X)) := funext fun _ => mul_neg _ _
      rw [neg,sq]
    rw [ez,wz,neg_one_smul,neg_neg]

private theorem vertex_mem (bij : BIJ) (pol : POLYS) (fz : FZD) (td : TRANSDIM)
    {po no pe ne : List ℕ} (row : RowParity po no pe ne) (hn : 4 ≤ rk po no pe ne)
    (par : rk po no pe ne % 2 = 0) (hw : IsEven (stdRep po no pe ne)) {x} (hx : x ∈ nverts po no pe ne) :
    vertexAtom po no pe ne x ∈ atomsC _ .SR (stdRep po no pe ne) := by
  let n := rk po no pe ne
  let w := stdRep po no pe ne
  let g := gen po no pe ne x
  apply (orbit_iff bij pol td hn hw _).mpr
  suffices ok : IsFace n {g.pt,gAct n .SR w g.pt} ∧ gAct n .SR w (gAct n .SR w g.pt) = g.pt from
    ⟨ok.1,g.pt,rfl,ok.2⟩
  cases x with
  | N v =>
    have fix := cut_fixed pol bij row hn par v hx
    change gAct n .SR w g.pt = g.pt at fix
    simpa [fix] using gen_singleton bij pol fz row hn par hx
  | C α I =>
    have valid := gen_valid hn par hx
    have ax := (Finset.mem_filter.mp hx).2
    simp only [isNVx,qv,Bool.and_eq_true,decide_eq_true_eq] at ax
    let L := (L40VVQ.beta pe α.val I - α.val)/2
    let midE := mid n g.elt
    have atM : midE = (α.val:ℤ)+L := valid.2.2.1
    have hi : midE + L ≤ n := by dsimp [L,n] at *; omega
    have mass := wt_items po no pe ne row.peEven I
    exact cap_sound bij pol fz hn w (items po no pe ne I) valid.1
      (show (L:ℤ) ≤ midE by omega) hi (signed_items po no pe ne I)
      (by change wt (items po no pe ne I) = L-1; dsimp [L,L40VVQ.beta]; omega)
      (fix_items row I).1 (fix_items row I).2

private noncomputable def pointElt (po no pe ne : List ℕ) (x) (r : Bool) :=
  let E := (gen po no pe ne x).elt
  if r then Ref (rk po no pe ne) .SR E else E

private noncomputable def pointVec (po no pe ne : List ℕ)
    (x : L40VVQ.VVx po.length no.length pe.length (rk po no pe ne + 1)) (r : Bool) :
    Vec (rk po no pe ne) :=
  match x with
  | .N (.F A C) => -stable po no pe ne A C
  | .N (.T B C) => anti po no pe ne B C
  | .C _ I => if r then -spAct (stdRep po no pe ne) (items po no pe ne I) else items po no pe ne I
  | .N (.D _ _ _ _) => 0

private def pointMid (po no pe ne : List ℕ)
    (x : L40VVQ.VVx po.length no.length pe.length (rk po no pe ne + 1)) (r : Bool) : ℤ :=
  let n := rk po no pe ne
  match x with
  | .N (.F _ _) => 2*n
  | .N (.T _ _) => n
  | .C α I =>
    let m : ℤ := (α.val:ℤ) + ((L40VVQ.beta pe α.val I - α.val)/2 : ℕ)
    if r then 2*n-m else m
  | .N (.D _ _ _ _) => 0

private noncomputable def qpoint (po no pe ne : List ℕ) (x) (r : Bool) :=
  (Theta (rk po no pe ne) (pointElt po no pe ne x r),(2:ℤ) • pointVec po no pe ne x r)

private theorem orbit_points (bij : BIJ) (pol : POLYS) {po no pe ne : List ℕ}
    (row : RowParity po no pe ne) (hn : 4 ≤ rk po no pe ne) (par : rk po no pe ne % 2 = 0)
    {x} (hx : x ∈ nverts po no pe ne) :
    let n := rk po no pe ne
    let w := stdRep po no pe ne
    let g := gen po no pe ne x
    (∀ r, qpoint po no pe ne x r = if r then gAct n .SR w g.pt else g.pt) ∧
    ∀ r, mid n (pointElt po no pe ne x r) = pointMid po no pe ne x r := by
  let n := rk po no pe ne
  let g := gen po no pe ne x
  have info := gen_valid hn par hx
  have reflect := reflect_midpoint pol bij hn info.1 (rfl : isChord g.elt = true)
  have act := chord_action bij pol hn info.1 (stdRep po no pe ne) g.label
  cases x with
  | N v =>
    have fix := cut_fixed pol bij row hn par v hx
    cases v with
    | D => exact False.elim info.2.2
    | F A C =>
      have m : mid n g.elt = 2*n := info.2.2
      have e := reflect.2.2 ((reflect.1.trans (if_pos m)).trans m.symm)
      constructor
      · intro r; cases r
        · rfl
        · rw [if_pos rfl,fix]
          change (Theta n (Ref n .SR g.elt),_) = _
          rw [e]; rfl
      · intro r; cases r
        · exact m
        · exact reflect.1.trans (if_pos m)
    | T B C =>
      have m : mid n g.elt = n := info.2.2
      have noF : mid n g.elt ≠ 2*n := by change 4≤n at hn; omega
      have mr := reflect.1.trans (if_neg noF)
      have em : mid n (Ref n .SR g.elt) = n := by rw [mr,m]; omega
      have e := reflect.2.2 (em.trans m.symm)
      constructor
      · intro r; cases r
        · rfl
        · rw [if_pos rfl,fix]
          change (Theta n (Ref n .SR g.elt),_) = _
          rw [e]; rfl
      · intro r; cases r
        · exact m
        · exact em
  | C α I =>
    have m : mid n g.elt = (α.val:ℤ) + g.len := info.2.2.1
    have b : mid n g.elt < n := info.2.2.2
    have noF : mid n g.elt ≠ 2*n := by change 4≤n at hn; omega
    have ep := reflect.2.1.trans (if_neg noF)
    constructor
    · intro r; cases r
      · rfl
      · change (Theta n (Ref n .SR g.elt),_) = gAct n .SR _ g.pt
        change gAct n .SR _ g.pt = _ at act
        rw [act,ep,neg_one_smul]; rfl
    · intro r; cases r
      · exact m
      · exact (reflect.1.trans (if_neg noF)).trans (congrArg (2*(n:ℤ)- ·) m)

private def orbitRule (po no pe ne : List ℕ)
    (x z : L40VVQ.VVx po.length no.length pe.length (rk po no pe ne + 1)) : Prop :=
  ∀ r r' s t : Bool, distRule
    (sideDist (rk po no pe ne) (pointMid po no pe ne x r) (pointMid po no pe ne z r') s t)
    (gen po no pe ne x).len (gen po no pe ne z).len (sideVec s (pointVec po no pe ne x r))
    (sideVec t (pointVec po no pe ne z r'))

private theorem neg_sub_iff {n} {v z : Vec n} : lsub (-v) (-z) ↔ lsub v z := by
  simp only [lsub,Pi.neg_apply,neg_ne_zero,neg_inj]

private theorem neg_disj_iff {n} {v z : Vec n} : ldisj (-v) (-z) ↔ ldisj v z := by
  simp only [ldisj,Pi.neg_apply,neg_ne_zero,ne_eq,neg_inj]

private def noOverlap {n : ℕ} (v z : Vec n) := ∀ i, v i=0 ∨ z i=0

private theorem signs_disjoint {n : ℕ} (v z : Vec n) (sv : ∀ i, signedEntry (v i)) (sz : ∀ i, signedEntry (z i)) :
    ldisj z v ∧ ldisj (-z) v ↔ noOverlap v z := by
  constructor
  · rintro ⟨plus,minus⟩ i
    have p := plus i
    have m := minus i
    change -z i≠0 → v i≠ -z i at m
    have v' := sv i
    have z' := sz i
    unfold signedEntry at v' z'
    omega
  · rintro h
    constructor <;> intro i hn eq <;> have dis := h i <;>
      try simp only [Pi.neg_apply] at *
    all_goals omega

private theorem dist_neg {n} (d L M : ℤ) (v z : Vec n) :
    distRule d L M (-v) (-z) ↔ distRule d L M v z := by
  simp only [distRule,neg_sub_iff,neg_disj_iff]

private theorem sp_neg {n} (w : SPerm n) (v : Vec n) : spAct w (-v) = -spAct w v :=
  funext fun _ => mul_neg _ _

private theorem sp_entries {n} (w : SPerm n) (v z : Vec n) :
    (lsub (spAct w v) (spAct w z) ↔ lsub v z) ∧
    (ldisj (spAct w v) (spAct w z) ↔ ldisj v z) := by
  have sub (i) : (spAct w v (w.1 i) ≠ 0 → spAct w z (w.1 i) = spAct w v (w.1 i)) ↔
      (v i≠0 → z i=v i) := by
    cases h : w.2 (w.1 i) <;> simp [spAct,h]
  have dis (i) : (spAct w v (w.1 i) ≠ 0 → spAct w z (w.1 i) ≠ spAct w v (w.1 i)) ↔
      (v i≠0 → z i≠v i) := by
    cases h : w.2 (w.1 i) <;> simp [spAct,h]
  constructor
  · constructor
    · exact fun h i => (sub i).mp (h _)
    · intro h j; obtain ⟨i,rfl⟩ := w.1.surjective j; exact (sub i).mpr (h i)
  · constructor
    · exact fun h i => (dis i).mp (h _)
    · intro h j; obtain ⟨i,rfl⟩ := w.1.surjective j; exact (dis i).mpr (h i)

private theorem dist_sp {n} (w : SPerm n) (d L M : ℤ) (v z : Vec n) :
    distRule d L M (spAct w v) (spAct w z) ↔ distRule d L M v z := by
  simp only [distRule,(sp_entries w z v).1,(sp_entries w v z).1,(sp_entries w z v).2]

private theorem cut_reflected {n} (w : SPerm n) (dx fx L M : ℤ) (v z : Vec n)
    (sign : Bool) (hv : spAct w v = sideVec sign v) :
    (distRule dx L M v (sideVec sign (spAct w z)) ∧ distRule fx L M v (-sideVec sign (spAct w z))) ↔
    (distRule dx L M v z ∧ distRule fx L M v (-z)) := by
  have a := dist_sp w dx L M v z
  have b := dist_sp w fx L M v (-z)
  rw [hv] at a
  rw [hv,sp_neg] at b
  cases sign with
  | false => exact a.and b
  | true =>
    change (distRule dx L M v (-spAct w z) ∧ distRule fx L M v (- -spAct w z)) ↔ _
    have c := dist_neg dx L M (-v) (spAct w z)
    have e := dist_neg fx L M (-v) (-spAct w z)
    rw [neg_neg] at c e
    exact (c.trans a).and (e.trans b)

private theorem opposite_disjoint {n} {v z : Vec n} (sub : lsub v z ∨ lsub z v) :
    ldisj v (-z) ∧ ldisj (-v) z := by
  constructor <;> intro i hi e <;> rcases sub with sub|sub <;>
    specialize sub i <;> simp only [Pi.neg_apply] at hi e ⊢ <;> omega

private theorem cut_cap_piece {n : ℕ} (L M d f : ℤ) (hL : 0<L) (hM : 0<M)
    (hm : M≤d) (far : L+M ≤ f) (v z : Vec n)
    (sv : ∀ i, signedEntry (v i)) (sz : ∀ i, signedEntry (z i)) :
    distRule d L M v z ∧ distRule f L M v (-z) ↔
      (d+M≤L ∧ lsub z v) ∨ (L+M≤d ∧ noOverlap v z) := by
  have hn : ¬ d+L ≤ M := by omega
  have f₁ : ¬ f+M ≤ L := by omega
  have f₂ : ¬ f+L ≤ M := by omega
  simp only [distRule,hn,f₁,f₂,far,false_or,or_false,false_implies,true_and,forall_const,
    true_or,and_true]
  constructor
  · rintro ⟨⟨nest|disj,inner,outer⟩,other⟩
    · exact Or.inl ⟨nest,inner nest⟩
    · exact Or.inr ⟨disj,(signs_disjoint v z sv sz).mp ⟨outer disj,other⟩⟩
  · rintro (⟨nest,inner⟩|⟨disj,apart⟩)
    · exact ⟨⟨Or.inl nest,fun _ => inner,fun bad => False.elim (by omega)⟩,
        (opposite_disjoint (Or.inl inner)).2⟩
    · have h := (signs_disjoint v z sv sz).mpr apart
      exact ⟨⟨Or.inr disj,fun bad => False.elim (by omega),fun _ => h.1⟩,h.2⟩

theorem concentric_rules {n : ℕ} (L M u : ℤ) (hL : 0<L ∧ L<n) (hM : 0<M ∧ M<n)
    (v z : Vec n) :
    (∀ s t : Bool, distRule (sideDist n u u s t) L M (sideVec s v) (sideVec t z)) ↔
      (M ≤ L → lsub z v) ∧ (L ≤ M → lsub v z) := by
  constructor
  · intro h
    have H := h false false
    simpa only [distRule,sideDist,if_true,sub_self,abs_zero,zero_add,sideVec,Bool.false_eq_true,if_false]
      using And.intro H.2.1 H.2.2.1
  · rintro ⟨zv,vz⟩
    have sub : lsub z v ∨ lsub v z := (le_total M L).imp zv vz
    obtain ⟨h₁,h₂⟩ := opposite_disjoint sub
    have far : ¬ L+M ≤ 0 := by omega
    have sep : L+M ≤ 2*n := by omega
    have lt₁ : ¬2*(n:ℤ)+M ≤ L := by omega
    have lt₂ : ¬2*(n:ℤ)+L ≤ M := by omega
    intro s t
    cases s <;> cases t <;>
      simp [sideDist,distRule,sideVec,neg_sub_iff,far,sep,lt₁,lt₂,zv,vz,h₁,h₂,le_total] <;> exact ⟨zv,vz⟩

private theorem aligned_cuts {n : ℕ} (L M : ℤ) (hL : 0<L ∧ L<n) (hM : 0<M ∧ M<n)
    (v z : Vec n) (sv : ∀ i, signedEntry (v i)) (sz : ∀ i, signedEntry (z i)) :
    (∀ s t : Bool, distRule (sideDist n (2*n) n s t) L M (sideVec s v) (sideVec t z)) ↔
      L+M ≤ n ∧ ∀ i, v i=0 ∨ z i=0 := by
  have d (s t : Bool) : sideDist n (2*n) n s t = n := by
    simp [sideDist,show 2*(n:ℤ)-n=n by ring,abs_of_nonneg (by omega : (0:ℤ)≤n),two_mul]
  have lt₁ : ¬ (n:ℤ)+M ≤ L := by omega
  have lt₂ : ¬ (n:ℤ)+L ≤ M := by omega
  simp only [d,distRule,lt₁,lt₂,false_or,false_implies,true_and]
  constructor
  · intro h
    refine ⟨(h false false).1,?_⟩
    intro i
    have ff := (h false false).2 (h false false).1 i
    have ft := (h false true).2 (h false true).1 i
    change z i ≠ 0 → v i ≠ z i at ff
    change -z i ≠ 0 → v i ≠ -z i at ft
    have v' := sv i
    have z' := sz i
    unfold signedEntry at v' z'
    omega
  · rintro ⟨bound,h⟩ s t
    refine ⟨bound,fun _ i hi eq => ?_⟩
    rcases h i with e|e <;> cases s <;> cases t <;> simp [sideVec,e] at hi eq <;> omega

private theorem sign_sub : ∀ a b : Option Bool,
    (oriented a ≠ 0 → oriented b = oriented a) ↔ a = none ∨ a = b := by decide

private theorem sign_eq_zero : ∀ a : Option Bool, oriented a = 0 ↔ a = none := by decide

private theorem stable_sub {po no pe ne : List ℕ} (row : RowParity po no pe ne)
    (A A' : Fin po.length → Option Bool) (C C' : Fin pe.length → Option Bool) :
    lsub (stable po no pe ne A C) (stable po no pe ne A' C') ↔
      L40MS.incl A A' = true ∧ L40MS.incl C C' = true := by
  simp only [L40MS.incl,decide_eq_true_eq]
  constructor
  · intro h
    constructor
    · intro k
      have := row.poOdd _ (List.getElem_mem k.isLt)
      let r : Fin po[k.val] := ⟨0,by omega⟩
      apply (sign_sub _ _).mp
      simpa only [stable,rowVector_eval] using h (rowCoords po no pe ne (.inl (.inl (.inl ⟨k,r⟩))))
    · intro k
      let r : Fin pe[k.val] := ⟨0,(row.peEven _ (List.getElem_mem k.isLt)).2⟩
      apply (sign_sub _ _).mp
      simpa only [stable,rowVector_eval] using h (rowCoords po no pe ne (.inl (.inr ⟨k,r⟩)))
  · rintro ⟨ha,hc⟩ i
    obtain ⟨p,rfl⟩ := (rowCoords po no pe ne).surjective i
    rcases p with (((p|p)|p)|p) <;> simp only [stable,rowVector_eval,ne_eq,not_true_eq_false,IsEmpty.forall_iff] <;>
      first | exact (sign_sub _ _).mpr (ha _) | exact (sign_sub _ _).mpr (hc _) | simp

private theorem anti_sub {po no pe ne : List ℕ} (row : RowParity po no pe ne)
    (B B' : Fin no.length → Option Bool) (C C' : Fin pe.length → Option Bool) :
    lsub (anti po no pe ne B C) (anti po no pe ne B' C') ↔
      L40MS.incl B B' = true ∧ L40MS.incl C C' = true := by
  simp only [L40MS.incl,decide_eq_true_eq]
  constructor
  · intro h
    constructor
    · intro k
      let r : Fin no[k.val] := ⟨0,row.noPos _ (List.getElem_mem k.isLt)⟩
      apply (sign_sub _ _).mp
      simpa [anti,rowVector_eval,alt,r] using h (rowCoords po no pe ne (.inl (.inl (.inr ⟨k,r⟩))))
    · intro k
      let r : Fin pe[k.val] := ⟨0,(row.peEven _ (List.getElem_mem k.isLt)).2⟩
      apply (sign_sub _ _).mp
      simpa [anti,rowVector_eval,alt,r] using h (rowCoords po no pe ne (.inl (.inr ⟨k,r⟩)))
  · rintro ⟨hb,hc⟩ i
    obtain ⟨p,rfl⟩ := (rowCoords po no pe ne).surjective i
    rcases p with (((p|p)|p)|p) <;> simp only [anti,rowVector_eval] <;> try simp
    · by_cases h : p.2.val%2=0 <;> simpa [alt,h] using (sign_sub _ _).mpr (hb p.1)
    · by_cases h : p.2.val%2=0 <;> simpa [alt,h] using (sign_sub _ _).mpr (hc p.1)

theorem cut_support {po no pe ne : List ℕ} (row : RowParity po no pe ne)
    (A : Fin po.length → Option Bool) (B : Fin no.length → Option Bool) (C D : Fin pe.length → Option Bool) :
    (∀ i, (-stable po no pe ne A C) i = 0 ∨ anti po no pe ne B D i = 0) ↔ L40MS.disj C D = true := by
  simp only [L40MS.disj,decide_eq_true_eq]
  constructor
  · intro h k
    let r : Fin pe[k.val] := ⟨0,(row.peEven _ (List.getElem_mem k.isLt)).2⟩
    simpa [stable,anti,rowVector_eval,alt,r,sign_eq_zero]
      using h (rowCoords po no pe ne (.inl (.inr ⟨k,r⟩)))
  · intro h i
    obtain ⟨p,rfl⟩ := (rowCoords po no pe ne).surjective i
    rcases p with (((p|p)|p)|p) <;> simp [stable,anti,rowVector_eval,alt,sign_eq_zero]
    rcases h p.1 with e|e <;> simp [e,oriented,DNM6A.sgnO]

private theorem on_pe {po no pe ne : List ℕ} (P : Fin (rk po no pe ne) → Prop)
    (p : ∀ x, P (rowCoords po no pe ne (.inl (.inl (.inl x)))))
    (q : ∀ x, P (rowCoords po no pe ne (.inl (.inl (.inr x)))))
    (d : ∀ x, P (rowCoords po no pe ne (.inr x))) :
    (∀ i, P i) ↔ ∀ (k : Fin pe.length) (r : Fin pe[k.val]), P (rowCoords po no pe ne (.inl (.inr ⟨k,r⟩))) := by
  refine ⟨fun h k r => h _,?_⟩
  intro h i
  obtain ⟨x,rfl⟩ := (rowCoords po no pe ne).surjective i
  rcases x with (((x|x)|⟨k,i⟩)|x)
  · exact p x
  · exact q x
  · exact h k i
  · exact d x

private theorem both_offsets {m : ℕ} (hm : 2 ≤ m) (A B : ℤ × ℤ) (p : ℤ → ℤ → Prop) :
    (∀ i : Fin m, p (alt A.1 A.2 i.val) (alt B.1 B.2 i.val)) ↔ p A.1 B.1 ∧ p A.2 B.2 := by
  constructor
  · intro h; exact ⟨h ⟨0,by omega⟩,h ⟨1,by omega⟩⟩
  · intro h i; by_cases e : i.val%2=0 <;> simp [alt,e,h.1,h.2]

private def subEntry (a b : ℤ) := a ≠ 0 → b=a
private def apartEntry (a b : ℤ) := a=0 ∨ b=0

private theorem item_tests : ∀ (I : Option (Bool × Bool)) (A : Option Bool),
    let u := pairOfItem I
    let a := oriented A
    ((subEntry u.1 a ∧ subEntry u.2 a) ↔ I=none ∨ A=I.map Prod.fst) ∧
    ((subEntry u.1 a ∧ subEntry u.2 (-a)) ↔ I=none ∨ A=I.map Prod.snd) ∧
    ((apartEntry u.1 a ∧ apartEntry u.2 a) ↔ I=none ∨ A=none) ∧
    ((apartEntry u.1 a ∧ apartEntry u.2 (-a)) ↔ I=none ∨ A=none) := by
  unfold subEntry apartEntry
  decide

private theorem cap_F_labels {po no pe ne : List ℕ} (row : RowParity po no pe ne)
    (A : Fin po.length → Option Bool) (C : Fin pe.length → Option Bool) (I : Fin pe.length → Option (Bool × Bool)) :
    (lsub (items po no pe ne I) (stable po no pe ne A C) ↔ L40VVQ.orientIn I C = true) ∧
    (noOverlap (stable po no pe ne A C) (items po no pe ne I) ↔ L40VVQ.avoids I C = true) := by
  have localize (p : ℤ → ℤ → Prop) (h : ∀ b, p 0 b) :
      (∀ j, p (items po no pe ne I j) (stable po no pe ne A C j)) ↔
        ∀ k, p (pairOfItem (I k)).1 (oriented (C k)) ∧ p (pairOfItem (I k)).2 (oriented (C k)) := by
    rw [on_pe (po := po) (no := no) (pe := pe) (ne := ne) _
      (fun i => by simp [items,rowVector_eval,h]) (fun i => by simp [items,rowVector_eval,h])
      (fun i => by simp [items,rowVector_eval,h])]
    apply forall_congr'
    intro k
    have e := row.peEven _ (List.getElem_mem k.isLt)
    simpa [items,stable,rowVector_eval,alt] using
      both_offsets (by omega : 2 ≤ pe[k.val]) (pairOfItem (I k)) (oriented (C k),oriented (C k)) p
  constructor
  · change (∀ i, subEntry _ _) ↔ _
    rw [localize subEntry (by simp [subEntry])]
    simp only [L40VVQ.orientIn,decide_eq_true_eq]
    exact forall_congr' fun k => (item_tests (I k) (C k)).1
  · unfold noOverlap
    simp only [or_comm (a := stable po no pe ne A C _ = 0)]
    change (∀ i, apartEntry _ _) ↔ _
    rw [localize apartEntry (by simp [apartEntry])]
    simp only [L40VVQ.avoids,decide_eq_true_eq]
    exact forall_congr' fun k => (item_tests (I k) (C k)).2.2.1

private theorem cap_T_labels {po no pe ne : List ℕ} (row : RowParity po no pe ne)
    (B : Fin no.length → Option Bool) (C : Fin pe.length → Option Bool) (I : Fin pe.length → Option (Bool × Bool)) :
    (lsub (items po no pe ne I) (anti po no pe ne B C) ↔ L40VVQ.halfIn I C = true) ∧
    (noOverlap (anti po no pe ne B C) (items po no pe ne I) ↔ L40VVQ.avoids I C = true) := by
  have localize (p : ℤ → ℤ → Prop) (h : ∀ b, p 0 b) :
      (∀ j, p (items po no pe ne I j) (anti po no pe ne B C j)) ↔
        ∀ k, p (pairOfItem (I k)).1 (oriented (C k)) ∧ p (pairOfItem (I k)).2 (-oriented (C k)) := by
    rw [on_pe (po := po) (no := no) (pe := pe) (ne := ne) _
      (fun i => by simp [items,rowVector_eval,h]) (fun i => by simp [items,rowVector_eval,h])
      (fun i => by simp [items,rowVector_eval,h])]
    apply forall_congr'
    intro k
    have e := row.peEven _ (List.getElem_mem k.isLt)
    simpa [items,anti,rowVector_eval] using both_offsets (by omega : 2 ≤ pe[k.val]) (pairOfItem (I k))
      (oriented (C k),-oriented (C k)) p
  constructor
  · change (∀ i, subEntry _ _) ↔ _
    rw [localize subEntry (by simp [subEntry])]
    simp only [L40VVQ.halfIn,decide_eq_true_eq]
    exact forall_congr' fun k => (item_tests (I k) (C k)).2.1
  · unfold noOverlap
    simp only [or_comm (a := anti po no pe ne B C _ = 0)]
    change (∀ i, apartEntry _ _) ↔ _
    rw [localize apartEntry (by simp [apartEntry])]
    simp only [L40VVQ.avoids,decide_eq_true_eq]
    exact forall_congr' fun k => (item_tests (I k) (C k)).2.2.2

private def threeDisj {n : ℕ} (w : SPerm n) (v z : Vec n) : Prop :=
  ldisj (-z) v ∧ ldisj (spAct w z) v ∧ ldisj (-spAct w z) v

private def disjEntry (v z : ℤ) : Prop := v ≠ 0 → z ≠ v

private theorem item_pair_tests : ∀ I J : Option (Bool × Bool),
    let a := pairOfItem I
    let b := pairOfItem J
    ((subEntry a.1 b.1 ∧ subEntry a.2 b.2) ↔ I=none ∨ I=J) ∧
    (((disjEntry (-b.1) a.1 ∧ disjEntry b.2 a.1 ∧ disjEntry (-b.2) a.1) ∧
       (disjEntry (-b.2) a.2 ∧ disjEntry b.1 a.2 ∧ disjEntry (-b.1) a.2)) ↔
      I=none ∨ J=none ∨ I=J) ∧
    (((disjEntry b.1 a.1 ∧ disjEntry (-b.1) a.1 ∧ disjEntry b.2 a.1 ∧ disjEntry (-b.2) a.1) ∧
       (disjEntry b.2 a.2 ∧ disjEntry (-b.2) a.2 ∧ disjEntry b.1 a.2 ∧ disjEntry (-b.1) a.2)) ↔
      I=none ∨ J=none) := by
  intro I J
  rcases I with _|⟨_|_,_|_⟩ <;> rcases J with _|⟨_|_,_|_⟩ <;>
    simp [subEntry,disjEntry,pairOfItem]

private theorem cap_pair_labels {po no pe ne : List ℕ} (row : RowParity po no pe ne)
    (I J : Fin pe.length → Option (Bool × Bool)) :
    let w := stdRep po no pe ne
    let v := items po no pe ne I
    let z := items po no pe ne J
    (lsub v z ↔ L40VVQ.inclI I J = true) ∧
    (threeDisj w v z ↔ ∀ k, I k=none ∨ J k=none ∨ I k=J k) ∧
    (ldisj z v ∧ threeDisj w v z ↔ L40VVQ.disjI I J = true) := by
  let w := stdRep po no pe ne
  let v := items po no pe ne I
  let z := items po no pe ne J
  have shifted : spAct w z = altRows po no pe ne (fun _ => (0,0)) (fun _ => (0,0))
      (fun k => (pairOfItem (J k)).swap) := by
    dsimp only [w,z]
    rw [items_rows,action_rows row _ _ _ (fun _ => rfl) (fun _ => rfl)] <;> rfl
  have localize (p : ℤ → ℤ → ℤ → Prop) (h₀ : p 0 0 0) :
      (∀ i, p (v i) (z i) (spAct w z i)) ↔ ∀ k,
      let a := pairOfItem (I k)
      let b := pairOfItem (J k)
      p a.1 b.1 b.2 ∧ p a.2 b.2 b.1 := by
    rw [shifted]
    rw [on_pe (po := po) (no := no) (pe := pe) (ne := ne) _
      (fun i => by simp [v,z,items,altRows,rowVector_eval,alt,h₀])
      (fun i => by simp [v,z,items,altRows,rowVector_eval,alt,h₀])
      (fun i => by simp [v,z,items,altRows,rowVector_eval,alt,h₀])]
    apply forall_congr'
    intro k
    have e := row.peEven _ (List.getElem_mem k.isLt)
    simp only [v,z,items,altRows,rowVector_eval,Prod.swap]
    constructor
    · intro h
      exact ⟨h ⟨0,by omega⟩,h ⟨1,by omega⟩⟩
    · intro h i; by_cases eq : i.val%2=0 <;> simp [alt,eq,h.1,h.2]
  constructor
  · calc
      lsub v z ↔ _ := localize (fun a b _ => subEntry a b) (by simp [subEntry])
      _ ↔ _ := by simp only [L40VVQ.inclI,decide_eq_true_eq]; exact forall_congr' fun k => (item_pair_tests _ _).1
  constructor
  · unfold threeDisj ldisj
    simp only [Pi.neg_apply,←forall_and]
    exact (localize (fun a b c => disjEntry (-b) a ∧ disjEntry c a ∧ disjEntry (-c) a)
      (by simp [disjEntry])).trans (forall_congr' fun k => (item_pair_tests (I k) (J k)).2.1)
  · unfold threeDisj ldisj
    simp only [Pi.neg_apply,←forall_and,L40VVQ.disjI,decide_eq_true_eq]
    exact (localize (fun a b c => disjEntry b a ∧ disjEntry (-b) a ∧ disjEntry c a ∧ disjEntry (-c) a)
      (by simp [disjEntry])).trans (forall_congr' fun k => (item_pair_tests (I k) (J k)).2.2)

private theorem wt_mono {n} {v z : Vec n} (h : lsub v z) : wt v ≤ wt z := by
  apply Finset.card_le_card
  intro i hi
  have nv := (Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(h i nv).symm ▸ nv⟩

private theorem nested_sizes {n L M : ℕ} {v z : Vec n} (hL : 0<L) (hM : 0<M)
    (hv : wt v = L-1) (hz : wt z = M-1) (ne : v ≠ z) :
    ((M:ℤ) ≤ L → lsub z v) ∧ ((L:ℤ) ≤ M → lsub v z) ↔
      L≠M ∧ (lsub v z ∨ lsub z v) := by
  constructor
  · rintro ⟨a,b⟩
    refine ⟨fun e => ne (lsub_antisymm (b (by omega)) (a (by omega))),?_⟩
    rcases le_total L M with h|h
    · exact Or.inl (b (by omega))
    · exact Or.inr (a (by omega))
  · rintro ⟨diff,h|h⟩
    · have := wt_mono h
      exact ⟨fun bad => False.elim (by omega),fun _ => h⟩
    · have := wt_mono h
      exact ⟨fun _ => h,fun bad => False.elim (by omega)⟩

set_option maxHeartbeats 1600000 in
private theorem rule_FF {po no pe ne : List ℕ} (row : RowParity po no pe ne)
    {A A' : Fin po.length → Option Bool} {C C' : Fin pe.length → Option Bool}
    (hx : L40VVQ.VVx.N (.F A C) ∈ nverts po no pe ne)
    (hz : L40VVQ.VVx.N (.F A' C') ∈ nverts po no pe ne)
    (neq : (L40MS.MVx.F A C : L40MS.MVx po.length no.length pe.length) ≠ .F A' C') :
    orbitRule po no pe ne (.N (.F A C)) (.N (.F A' C')) ↔
      vadj po no pe ne (.N (.F A C)) (.N (.F A' C')) = true := by
  let n := rk po no pe ne
  let L := L40MS.levF po pe A C
  let M := L40MS.levF po pe A' C'
  let X := stable po no pe ne A C
  let Y := stable po no pe ne A' C'
  have a := (Finset.mem_filter.mp hx).2
  have b := (Finset.mem_filter.mp hz).2
  simp only [isNVx,qv,Bool.and_eq_true,decide_eq_true_eq] at a b
  have hL : 2≤L ∧ L<n := ⟨a.1.2,a.2⟩
  have hM : 2≤M ∧ M<n := ⟨b.1.2,b.2⟩
  have neXY : -X ≠ -Y := by
    intro h
    obtain ⟨rfl,rfl⟩ := stable_inj row (neg_injective h)
    exact neq rfl
  have sizes := nested_sizes (v := -X) (z := -Y) (by omega : 0<L) (by omega : 0<M)
    ((wt_neg _).trans (wt_stable po no pe ne A C)) ((wt_neg _).trans (wt_stable po no pe ne A' C')) neXY
  have main := (concentric_rules (n := n) L M (2*n) (by omega) (by omega) (-X) (-Y)).trans sizes
  change (∀ _ _ : Bool, ∀ s t : Bool, distRule (sideDist n (2*n) (2*n) s t) L M
      (sideVec s (-X)) (sideVec t (-Y))) ↔ _
  simp only [forall_const]
  rw [main]
  dsimp only [X,Y]
  simp only [neg_sub_iff,stable_sub row,vadj,nadj,nrule,Bool.or_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',decide_eq_false_iff_not]
  constructor
  · exact Or.inl
  · rintro (h | ⟨ne',h⟩)
    · exact h
    · exact ⟨fun e => ne' e.symm,h.symm⟩

set_option maxHeartbeats 1600000 in
private theorem rule_TT {po no pe ne : List ℕ} (row : RowParity po no pe ne)
    {B B' : Fin no.length → Option Bool} {C C' : Fin pe.length → Option Bool}
    (hx : L40VVQ.VVx.N (.T B C) ∈ nverts po no pe ne)
    (hz : L40VVQ.VVx.N (.T B' C') ∈ nverts po no pe ne)
    (neq : (L40MS.MVx.T B C : L40MS.MVx po.length no.length pe.length) ≠ .T B' C') :
    orbitRule po no pe ne (.N (.T B C)) (.N (.T B' C')) ↔
      vadj po no pe ne (.N (.T B C)) (.N (.T B' C')) = true := by
  let n := rk po no pe ne
  let L := L40MS.levT no pe B C
  let M := L40MS.levT no pe B' C'
  let X := anti po no pe ne B C
  let Y := anti po no pe ne B' C'
  have a := (Finset.mem_filter.mp hx).2
  have b := (Finset.mem_filter.mp hz).2
  simp only [isNVx,qv,Bool.and_eq_true,decide_eq_true_eq] at a b
  have hL : 2≤L ∧ L<n := ⟨a.1.2,a.2⟩
  have hM : 2≤M ∧ M<n := ⟨b.1.2,b.2⟩
  have neXY : X ≠ Y := by
    intro h
    obtain ⟨rfl,rfl⟩ := anti_inj row h
    exact neq rfl
  have sizes := nested_sizes (v := X) (z := Y) (by omega : 0<L) (by omega : 0<M)
    (wt_anti po no pe ne B C) (wt_anti po no pe ne B' C') neXY
  have main := (concentric_rules (n := n) L M n (by omega) (by omega) X Y).trans sizes
  change (∀ _ _ : Bool, ∀ s t : Bool, distRule (sideDist n n n s t) L M (sideVec s X) (sideVec t Y)) ↔ _
  simp only [forall_const]
  rw [main]
  dsimp only [X,Y]
  simp only [anti_sub row,vadj,nadj,nrule,Bool.or_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',decide_eq_false_iff_not]
  constructor
  · exact Or.inl
  · rintro (h | ⟨ne',h⟩)
    · exact h
    · exact ⟨fun e => ne' e.symm,h.symm⟩

private theorem rule_FT {po no pe ne : List ℕ} (row : RowParity po no pe ne)
    {A : Fin po.length → Option Bool} {B : Fin no.length → Option Bool} {C D : Fin pe.length → Option Bool}
    (hx : L40VVQ.VVx.N (.F A C) ∈ nverts po no pe ne) (hz : L40VVQ.VVx.N (.T B D) ∈ nverts po no pe ne) :
    orbitRule po no pe ne (.N (.F A C)) (.N (.T B D)) ↔ vadj po no pe ne (.N (.F A C)) (.N (.T B D)) = true := by
  let n := rk po no pe ne
  let L := L40MS.levF po pe A C
  let M := L40MS.levT no pe B D
  let X := stable po no pe ne A C
  let Y := anti po no pe ne B D
  have a := (Finset.mem_filter.mp hx).2
  have b := (Finset.mem_filter.mp hz).2
  simp only [isNVx,qv,Bool.and_eq_true,decide_eq_true_eq] at a b
  have hL : 2≤L ∧ L<n := ⟨a.1.2,a.2⟩
  have hM : 2≤M ∧ M<n := ⟨b.1.2,b.2⟩
  change (∀ _ _ : Bool, ∀ s t : Bool, distRule (sideDist n (2*n) n s t) L M
    (sideVec s (-X)) (sideVec t Y)) ↔ _
  simp only [forall_const]
  have aligned := aligned_cuts (n := n) L M (by omega) (by omega) (-X) Y
    (fun i => signed_neg (signed_stable po no pe ne A C i)) (signed_anti po no pe ne B D)
  have support : (∀ i, (-X) i = 0 ∨ Y i = 0) ↔ L40MS.disj C D = true := cut_support row A B C D
  rw [aligned,support]
  simp [vadj,nadj,nrule,L,M,n] <;> intro _ <;> omega

private theorem cap_numbers {po no pe ne : List ℕ} {α I}
    (h : L40VVQ.VVx.C α I ∈ nverts po no pe ne) :
    let β := L40VVQ.beta pe α.val I
    let M := (β-α.val)/2
    let n := rk po no pe ne
    2 ≤ M ∧ β = α.val+2*M ∧ β ≤ n := by
  have a := (Finset.mem_filter.mp h).2
  simp only [isNVx,qv,Bool.and_eq_true,decide_eq_true_eq] at a
  dsimp only
  omega

private theorem rule_Fcap {po no pe ne : List ℕ} (row : RowParity po no pe ne)
    {A : Fin po.length → Option Bool} {C : Fin pe.length → Option Bool} {α I}
    (hx : L40VVQ.VVx.N (.F A C) ∈ nverts po no pe ne) (hz : L40VVQ.VVx.C α I ∈ nverts po no pe ne) :
    orbitRule po no pe ne (.N (.F A C)) (.C α I) ↔ vadj po no pe ne (.N (.F A C)) (.C α I) = true := by
  let n := rk po no pe ne
  let w := stdRep po no pe ne
  let L := L40MS.levF po pe A C
  let β := L40VVQ.beta pe α.val I
  let M := (β-α.val)/2
  let d : ℤ := (α.val:ℤ)+M
  let f : ℤ := 2*n-d
  let v := stable po no pe ne A C
  let z := items po no pe ne I
  have a := (Finset.mem_filter.mp hx).2
  simp only [isNVx,qv,Bool.and_eq_true,decide_eq_true_eq] at a
  have hL : 2≤L ∧ L<n := ⟨a.1.2,a.2⟩
  have b : 2≤M ∧ β=α.val+2*M ∧ β≤n := cap_numbers hz
  have cent : 0≤d ∧ d≤n := by dsimp [d]; omega
  have D {r s t : Bool} : sideDist n (2*n) (if r then f else d) s t =
      if s=t then (if r then d else f) else (if r then f else d) := by
    cases r <;> by_cases h : s=t <;> simp [sideDist,h,f,abs_of_nonneg (by omega : 0 ≤ 2*(n:ℤ)-d),
      abs_of_nonneg cent.1] <;> ring
  have norm : orbitRule po no pe ne (.N (.F A C)) (.C α I) ↔
      ((distRule d L M v z ∧ distRule f L M v (-z)) ∧
        (distRule d L M v (spAct w z) ∧ distRule f L M v (-spAct w z))) := by
    change (∀ _ r s t : Bool, distRule (sideDist n (2*n) (if r then f else d) s t) L M
      (sideVec s (-v)) (sideVec t (if r then -spAct w z else z))) ↔ _
    simp only [D,Bool.forall_bool,sideVec,Bool.false_eq_true,ite_true,ite_false,reduceCtorEq,neg_neg]
    have hv (u : Vec n) (k : ℤ) : distRule k L M (-v) u ↔ distRule k L M v (-u) := by
      simpa only [neg_neg] using dist_neg k L M v (-u)
    simp only [hv,neg_neg]
    tauto
  have second := cut_reflected w d f L M v z false (fix_stable row A C)
  change (distRule d L M v (spAct w z) ∧ distRule f L M v (-spAct w z)) ↔ _ at second
  rw [norm,second,and_self,cut_cap_piece L M d f (by omega) (by omega) (by dsimp [d]; omega)
    (by dsimp [d,f]; omega) v z (signed_stable _ _ _ _ _ _) (signed_items _ _ _ _ _),
    (cap_F_labels row A C I).1,(cap_F_labels row A C I).2]
  simp only [vadj,capV,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  change (d+M≤L ∧ _ ∨ (L:ℤ)+M≤d ∧ _) ↔ (L≤α.val ∧ _ ∨ β≤L ∧ _)
  have sub : d+M≤L ↔ β≤L := by dsimp only [d]; omega
  have dis : (L:ℤ)+M≤d ↔ L≤α.val := by dsimp only [d]; omega
  rw [sub,dis,or_comm]

private theorem rule_Tcap {po no pe ne : List ℕ} (row : RowParity po no pe ne)
    {B : Fin no.length → Option Bool} {C : Fin pe.length → Option Bool} {α I}
    (hx : L40VVQ.VVx.N (.T B C) ∈ nverts po no pe ne) (hz : L40VVQ.VVx.C α I ∈ nverts po no pe ne) :
    orbitRule po no pe ne (.N (.T B C)) (.C α I) ↔ vadj po no pe ne (.N (.T B C)) (.C α I) = true := by
  let n := rk po no pe ne
  let w := stdRep po no pe ne
  let L := L40MS.levT no pe B C
  let β := L40VVQ.beta pe α.val I
  let M := (β-α.val)/2
  let m : ℤ := (α.val:ℤ)+M
  let d : ℤ := n-m
  let f : ℤ := n+m
  let v := anti po no pe ne B C
  let z := items po no pe ne I
  have a := (Finset.mem_filter.mp hx).2
  simp only [isNVx,qv,Bool.and_eq_true,decide_eq_true_eq] at a
  have hL : 2≤L ∧ L<n := ⟨a.1.2,a.2⟩
  have b : 2≤M ∧ β=α.val+2*M ∧ β≤n := cap_numbers hz
  have cent : 0≤m ∧ m≤n := by dsimp [m]; omega
  have D {r s t : Bool} : sideDist n n (if r then 2*n-m else m) s t = if s=t then d else f := by
    cases r <;> by_cases h : s=t <;>
      simp [sideDist,h,d,f,abs_of_nonneg (by omega : 0 ≤ (n:ℤ)-m),
        abs_of_nonpos (by omega : (n:ℤ)-(2*n-m)≤0)] <;> ring
  have norm : orbitRule po no pe ne (.N (.T B C)) (.C α I) ↔
      ((distRule d L M v z ∧ distRule f L M v (-z)) ∧
        (distRule d L M v (-spAct w z) ∧ distRule f L M v (- -spAct w z))) := by
    change (∀ _ r s t : Bool, distRule (sideDist n n (if r then 2*n-m else m) s t) L M
      (sideVec s v) (sideVec t (if r then -spAct w z else z))) ↔ _
    simp only [D,Bool.forall_bool,sideVec,Bool.false_eq_true,ite_true,ite_false,reduceCtorEq,neg_neg]
    have hv (u : Vec n) (k : ℤ) : distRule k L M (-v) u ↔ distRule k L M v (-u) := by
      simpa only [neg_neg] using dist_neg k L M v (-u)
    simp only [hv,neg_neg]
    tauto
  have second := cut_reflected w d f L M v z true (fix_anti row B C)
  change (distRule d L M v (-spAct w z) ∧ distRule f L M v (- -spAct w z)) ↔ _ at second
  rw [norm,second,and_self,cut_cap_piece L M d f (by omega) (by omega) (by dsimp [d,m]; omega)
    (by dsimp [f,m]; omega) v z (signed_anti _ _ _ _ _ _) (signed_items _ _ _ _ _),
    (cap_T_labels row B C I).1,(cap_T_labels row B C I).2]
  simp only [vadj,capV,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  change (d+M≤L ∧ _ ∨ (L:ℤ)+M≤d ∧ _) ↔ (β≤n-L ∧ _ ∨ n-L≤α.val ∧ _)
  have sub : d+M≤L ↔ n-L≤α.val := by dsimp only [d,m]; omega
  have dis : (L:ℤ)+M≤d ↔ β≤n-L := by dsimp only [d,m]; omega
  rw [sub,dis,or_comm]

private theorem far_rule {n} {d L M : ℤ} (v z : Vec n) (hL : 0<L) (hM : 0<M) (h : L+M≤d) :
    distRule d L M v z ↔ ldisj z v := by
  simp [distRule,h,show ¬d+M≤L by omega,show ¬d+L≤M by omega]

private theorem rule_capcap {po no pe ne : List ℕ} (row : RowParity po no pe ne)
    {α γ I J} (hx : L40VVQ.VVx.C α I ∈ nverts po no pe ne) (hz : L40VVQ.VVx.C γ J ∈ nverts po no pe ne)
    (neV : ¬(α=γ ∧ I=J)) :
    orbitRule po no pe ne (.C α I) (.C γ J) ↔ vadj po no pe ne (.C α I) (.C γ J) = true := by
  let n := rk po no pe ne
  let w := stdRep po no pe ne
  let β := L40VVQ.beta pe α.val I
  let δ := L40VVQ.beta pe γ.val J
  let L := (β-α.val)/2
  let M := (δ-γ.val)/2
  let x : ℤ := (α.val:ℤ)+L
  let y : ℤ := (γ.val:ℤ)+M
  let v := items po no pe ne I
  let z := items po no pe ne J
  let d := |x-y|
  let f : ℤ := 2*n-d
  let a := x+y
  let b : ℤ := 2*n-a
  have hL : 2≤L ∧ β=α.val+2*L ∧ β≤n := cap_numbers hx
  have hM : 2≤M ∧ δ=γ.val+2*M ∧ δ≤n := cap_numbers hz
  have cen : (L:ℤ)≤x ∧ x+L≤n ∧ (M:ℤ)≤y ∧ y+M≤n := by dsimp [x,y]; omega
  have D (r r' s t : Bool) :
      sideDist n (if r then 2*n-x else x) (if r' then 2*n-y else y) s t =
      if r=r' then (if s=t then d else f) else (if s=t then b else a) := by
    cases r <;> cases r' <;> by_cases h : s=t <;>
      simp [sideDist,d,f,a,b,h,abs_eq_max_neg] <;> omega
  have front (k : ℤ) (Y : Vec n) : distRule k L M (-v) Y ↔ distRule k L M v (-Y) := by
    simpa only [neg_neg] using dist_neg k L M v (-Y)
  have back (k : ℤ) (Y : Vec n) : distRule k L M (spAct w v) Y ↔ distRule k L M v (spAct w Y) := by
    have sqv : spAct w (spAct w v) = v := (fix_items row I).1
    simpa only [sqv] using (dist_sp w k L M (spAct w v) Y).symm
  have backNeg (k : ℤ) (Y : Vec n) : distRule k L M (-spAct w v) Y ↔ distRule k L M v (-spAct w Y) := by
    have h := dist_neg k L M (spAct w v) (-Y)
    rw [neg_neg] at h
    simpa only [sp_neg] using h.trans (back k (-Y))
  have norm : orbitRule po no pe ne (.C α I) (.C γ J) ↔ distRule d L M v z ∧ threeDisj w v z := by
    change (∀ r r' s t : Bool, distRule
        (sideDist n (if r then 2*n-x else x) (if r' then 2*n-y else y) s t) L M
        (sideVec s (if r then -spAct w v else v)) (sideVec t (if r' then -spAct w z else z))) ↔ _
    have sq : spAct w (spAct w z) = z := (fix_items row J).1
    have hf : (L:ℤ)+M ≤ f := by dsimp [d,f]; rw [abs_eq_max_neg]; omega
    have ha : (L:ℤ)+M ≤ a := by dsimp [a]; omega
    have hb : (L:ℤ)+M ≤ b := by dsimp [b,a]; omega
    simp only [D,Bool.forall_bool,sideVec,Bool.false_eq_true,ite_true,ite_false,reduceCtorEq,neg_neg,
      front,backNeg,back,sp_neg,sq,threeDisj,
      far_rule _ _ (by omega : 0 < (L:ℤ)) (by omega : 0 < (M:ℤ)) hf,
      far_rule _ _ (by omega : 0 < (L:ℤ)) (by omega : 0 < (M:ℤ)) ha,
      far_rule _ _ (by omega : 0 < (L:ℤ)) (by omega : 0 < (M:ℤ)) hb]
    tauto
  have small : d+M≤L ↔ α.val≤γ.val ∧ δ≤β := by dsimp [d,x,y]; rw [abs_eq_max_neg]; omega
  have large : d+L≤M ↔ γ.val≤α.val ∧ β≤δ := by dsimp [d,x,y]; rw [abs_eq_max_neg]; omega
  have apart : (L:ℤ)+M≤d ↔ β≤γ.val ∨ δ≤α.val := by dsimp [d,x,y]; rw [abs_eq_max_neg]; omega
  have labels := cap_pair_labels row I J
  have rev := (cap_pair_labels row J I).1
  have ifInc (h : lsub v z ∨ lsub z v) : threeDisj w v z := by
    apply labels.2.1.mpr
    rcases h with h|h
    · have e := labels.1.mp h
      simp only [L40VVQ.inclI,decide_eq_true_eq] at e
      exact fun k => (e k).imp_right Or.inr
    · have e := rev.mp h
      simp only [L40VVQ.inclI,decide_eq_true_eq] at e
      exact fun k => Or.inr ((e k).imp_right Eq.symm)
  have same (s' : d+M≤L) (l' : d+L≤M) : α=γ ∧ β=δ := by
    have := small.mp s'
    have := large.mp l'
    exact ⟨Fin.ext (by omega),by omega⟩
  rw [norm]
  simp only [vadj,L40VVQ.capcap,Bool.and_eq_true,Bool.not_eq_true',Bool.and_eq_false_imp,
    decide_eq_false_iff_not,decide_eq_true_eq,Bool.or_eq_true]
  simp only [or_assoc]
  change (distRule d L M v z ∧ threeDisj w v z) ↔
    (α.val=γ.val → β≠δ) ∧
    ((γ.val≤α.val ∧ β≤δ) ∧ L40VVQ.inclI I J = true ∨
     (α.val≤γ.val ∧ δ≤β) ∧ L40VVQ.inclI J I = true ∨
     (β≤γ.val ∨ δ≤α.val) ∧ L40VVQ.disjI I J = true)
  rw [←small,←large,←apart,←labels.1,←rev,←labels.2.2]
  constructor
  · rintro ⟨⟨geom,sub₁,sub₂,dis⟩,three⟩
    constructor
    · intro eq ends
      have s' := small.mpr ⟨eq.le,ends.ge⟩
      have l' := large.mpr ⟨eq.ge,ends.le⟩
      exact neV ⟨Fin.ext eq,items_inj row (lsub_antisymm (sub₂ l') (sub₁ s'))⟩
    · rcases geom with h|h|h
      · exact Or.inr (Or.inl ⟨h,sub₁ h⟩)
      · exact Or.inl ⟨h,sub₂ h⟩
      · exact Or.inr (Or.inr ⟨h,dis h,three⟩)
  · rintro ⟨diff,⟨h,sub⟩|⟨h,sub⟩|⟨h,dis,three⟩⟩
    · exact ⟨⟨Or.inr (Or.inl h),fun s' => False.elim (by
          obtain ⟨e,f⟩ := same s' h; exact diff (congrArg Fin.val e) f),fun _ => sub,
          fun bad => False.elim (by omega)⟩,ifInc (Or.inl sub)⟩
    · exact ⟨⟨Or.inl h,fun _ => sub,fun l' => False.elim (by
          obtain ⟨e,f⟩ := same h l'; exact diff (congrArg Fin.val e) f),
          fun bad => False.elim (by omega)⟩,ifInc (Or.inr sub)⟩
    · exact ⟨⟨Or.inr (Or.inr h),fun bad => False.elim (by omega),fun bad => False.elim (by omega),
        fun _ => dis⟩,three⟩

private theorem union_orbitRule (bij : BIJ) (pol : POLYS) (fz : FZD) (td : TRANSDIM)
    {po no pe ne : List ℕ} (row : RowParity po no pe ne) (hn : 4 ≤ rk po no pe ne)
    (par : rk po no pe ne % 2 = 0) (hw : IsEven (stdRep po no pe ne)) {x z}
    (hx : x ∈ nverts po no pe ne) (hz : z ∈ nverts po no pe ne) :
    IsFace _ ((vertexAtom po no pe ne x).val ∪ (vertexAtom po no pe ne z).val) ↔ orbitRule po no pe ne x z := by
  classical
  let n := rk po no pe ne
  let w := stdRep po no pe ne
  let V := nverts po no pe ne
  let S x := (vertexAtom po no pe ne x).val
  let E := pointElt po no pe ne
  let P := qpoint po no pe ne
  have chart {x} (hx : x ∈ V) (p) : p ∈ S x ↔ ∃ r : Bool, P x r = p := by
    have h := (orbit_points bij pol row hn par hx).1
    change p ∈ ({_,_} : Finset _) ↔ ∃ r : Bool, qpoint po no pe ne x r = p
    simp only [Finset.mem_insert,Finset.mem_singleton,Bool.exists_bool,h]
    simp only [Bool.false_eq_true,ite_false,ite_true]
    tauto
  have he {x} (hx : x ∈ V) (r) : E x r ∈ polyElems n := by
    have m := (gen_valid hn par hx).1
    cases r
    · exact m
    · exact ((pol bij n hn).1 Fold.SR _ m).1
  have face {x} (hx : x ∈ V) : IsFace n (S x) :=
    ((orbit_iff bij pol td hn hw _).mp (vertex_mem bij pol fz td row hn par hw hx)).1
  have elem_mem {x} (hx : x ∈ V) (r) : P x r ∈ S x := (chart hx _).mpr ⟨r,rfl⟩
  have chord (x r) : isChord (E x r) = true := by cases r <;> rfl
  have ch {x} (hx : x ∈ V) {p} (hp : p ∈ S x) : ∃ G ∈ polyElems n, isChord G = true ∧ Theta n G = p.1 := by
    obtain ⟨r,rfl⟩ := (chart hx _).mp hp
    exact ⟨_,he hx r,chord x r,rfl⟩
  have elems (x r) : E x r = .P (ppos (E x r)) (gen po no pe ne x).len := by
    cases r <;> rfl
  have pair (r r') : IsFace n {P x r,P z r'} ↔ ∀ s t, distRule
      (sideDist n (pointMid po no pe ne x r) (pointMid po no pe ne z r') s t)
      (gen po no pe ne x).len (gen po no pe ne z).len (sideVec s (pointVec po no pe ne x r))
      (sideVec t (pointVec po no pe ne z r')) := by
    have hx' := face_subset (face hx) (Finset.singleton_subset_iff.mpr (elem_mem hx r))
    have hz' := face_subset (face hz) (Finset.singleton_subset_iff.mpr (elem_mem hz r'))
    have h₁ := he hx r
    have h₂ := he hz r'
    change IsFace n {(Theta n (E x r),(2:ℤ) • pointVec po no pe ne x r)} at hx'
    change IsFace n {(Theta n (E z r'),(2:ℤ) • pointVec po no pe ne z r')} at hz'
    have m₁ := (orbit_points bij pol row hn par hx).2 r
    have m₂ := (orbit_points bij pol row hn par hz).2 r'
    change mid n (E x r) = _ at m₁
    change mid n (E z r') = _ at m₂
    rw [elems x r] at hx' h₁ m₁
    rw [elems z r'] at hz' h₂ m₂
    have e := face_distance bij pol fz hn h₁ h₂ hx' hz'
    dsimp only at e
    rw [m₁,m₂] at e
    change IsFace n {(Theta n (E x r),_),(Theta n (E z r'),_)} ↔ _
    rw [elems x r,elems z r']
    exact e
  rw [join_iff bij pol fz hn (face hx) (face hz) (fun p hp => (Finset.mem_union.mp hp).elim (ch hx) (ch hz))]
  constructor
  · exact fun h r r' => (pair r r').mp (h _ (elem_mem hx r) _ (elem_mem hz r'))
  · intro h p hp q hq
    obtain ⟨r,rfl⟩ := (chart hx _).mp hp
    obtain ⟨r',rfl⟩ := (chart hz _).mp hq
    exact (pair r r').mpr (h r r')

private theorem edge_table (bij : BIJ) (pol : POLYS) (fz : FZD) (td : TRANSDIM)
    {po no pe ne : List ℕ} (row : RowParity po no pe ne) (hn : 4 ≤ rk po no pe ne)
    (par : rk po no pe ne % 2 = 0) (hw : IsEven (stdRep po no pe ne)) {x z}
    (hx : x ∈ nverts po no pe ne) (hz : z ∈ nverts po no pe ne) (nd : x≠z) :
    IsFace _ ((vertexAtom po no pe ne x).val ∪ (vertexAtom po no pe ne z).val) ↔
      vadj po no pe ne x z = true := by
  have rel := union_orbitRule bij pol fz td row hn par hw hx hz
  have rev := union_orbitRule bij pol fz td row hn par hw hz hx
  rw [Finset.union_comm] at rev
  cases x with
  | N x =>
    cases x with
    | D => exact False.elim (gen_valid hn par hx).2.2
    | F A C =>
      cases z with
      | C => exact rel.trans (rule_Fcap row hx hz)
      | N z =>
        cases z with
        | D => exact False.elim (gen_valid hn par hz).2.2
        | F => exact rel.trans (rule_FF row hx hz (fun e => nd (congrArg _ e)))
        | T => exact rel.trans (rule_FT row hx hz)
    | T B C =>
      cases z with
      | C => exact rel.trans (rule_Tcap row hx hz)
      | N z =>
        cases z with
        | D => exact False.elim (gen_valid hn par hz).2.2
        | F => simpa only [vadj,nadj,Bool.or_comm] using rev.trans (rule_FT row hz hx)
        | T => exact rel.trans (rule_TT row hx hz (fun e => nd (congrArg _ e)))
  | C α I =>
    cases z with
    | C γ J => exact rel.trans (rule_capcap row hx hz (by rintro ⟨rfl,rfl⟩; exact nd rfl))
    | N z =>
      cases z with
      | D => exact False.elim (gen_valid hn par hz).2.2
      | F => exact rev.trans (rule_Fcap row hz hx)
      | T => exact rev.trans (rule_Tcap row hz hx)

private theorem same_root (bij : BIJ) {n : ℕ} (hn : 4 ≤ n) {t} (face : IsFace n t)
    {p q : Vec n × Vec n} (hp : p ∈ t) (hq : q ∈ t) (eq : p.1=q.1) : p=q := by
  obtain ⟨f,hf,_,u,_,rfl⟩ := face
  obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hq
  have same : E=D := (bij n hn).2.1 (hf hE) (hf hD) eq
  subst D
  rfl

private theorem canonical_point (bij : BIJ) (pol : POLYS) (td : TRANSDIM)
    {n : ℕ} (hn : 4 ≤ n) {w : SPerm n} (hw : IsEven w) {a : AtomC n}
    (atom : a ∈ atomsC n .SR w)
    (ch : ∀ p ∈ a.val, ∃ E ∈ polyElems n, isChord E = true ∧ Theta n E = p.1) :
    ∃ (v L : ℕ) (y : Vec n), let E := PE.P v L; let p := (Theta n E,y)
      E ∈ polyElems n ∧ (mid n E ≤ n ∨ mid n E = 2*n) ∧
      a.val = {p,gAct n .SR w p} ∧ gAct n .SR w (gAct n .SR w p) = p := by
  obtain ⟨_,p,eq,sq⟩ := (orbit_iff bij pol td hn hw a).mp atom
  have hp : p ∈ a.val := eq ▸ Finset.mem_insert_self _ _
  obtain ⟨E,hE,hch,root⟩ := ch p hp
  cases E with
  | D => exact Bool.noConfusion hch
  | P v L =>
    let E := PE.P v L
    have same : (Theta n E,p.2) = p := Prod.ext root rfl
    by_cases good : mid n E ≤ n ∨ mid n E = 2*n
    · exact ⟨v,L,p.2,hE,good,by rw [same,eq],by rw [same,sq]⟩
    · let R := Ref n .SR E
      let q := gAct n .SR w p
      have e := (pol bij n hn).1 Fold.SR E hE
      have rootQ : Theta n R = q.1 := e.2.1.symm.trans (congrArg (Fmap n .SR) root)
      have sameQ : (Theta n R,q.2) = q := Prod.ext rootQ rfl
      have mr := (reflect_midpoint pol bij hn hE (rfl : isChord E = true)).1
      change mid n R = (if mid n E = 2*n then 2*(n:ℤ) else 2*n-mid n E) at mr
      rw [if_neg (fun h => good (Or.inr h))] at mr
      have small : mid n R ≤ n := by have := not_or.mp good; omega
      refine ⟨_,L,q.2,e.1,Or.inl small,?_,?_⟩
      · change a.val = {(Theta n R,q.2),gAct n .SR w (Theta n R,q.2)}
        rw [sameQ,eq]
        change _ = {gAct n .SR w p,gAct n .SR w (gAct n .SR w p)}
        rw [sq,Finset.pair_comm]
      · change gAct n .SR w (gAct n .SR w (Theta n R,q.2)) = (Theta n R,q.2)
        rw [sameQ]
        exact congrArg (gAct n .SR w) sq

private theorem cancel_two {n : ℕ} {v w : Vec n} (h : (2:ℤ) • v = 2 • w) : v = w := by
  funext i
  have eq := congrFun h i
  change 2*v i = 2*w i at eq
  omega

private theorem chord_square (bij : BIJ) (pol : POLYS) {n : ℕ} (hn : 4 ≤ n)
    (w : SPerm n) {E : PE} (he : E ∈ polyElems n) (ch : isChord E = true)
    (v : Vec n) (period : gAct n .SR w (gAct n .SR w (Theta n E,(2:ℤ) • v)) =
      (Theta n E,(2:ℤ) • v)) : spAct w (spAct w v) = v := by
  have hr := ((pol bij n hn).1 Fold.SR E he).1
  rw [chord_action bij pol hn he,chord_action bij pol hn hr] at period
  have back := eps_back (reflect_twice pol bij hn he ch)
  have e : eps n .SR E * eps n .SR E = 1 := by unfold eps; split <;> decide
  have eq := cancel_two (congrArg Prod.snd period)
  rwa [back,sp_smul,smul_smul,e,one_smul] at eq

private theorem chordAt_recover {n v L : ℕ} (hv : v<n) :
    chordAt n (wrep n (.P v L)) L = .P v L := by
  have e : wrep n (.P v L) % n = (v:ℤ) % n := DNM1Aux.rep_mod n (.P v L)
  simp [chordAt,e,Int.emod_eq_of_lt (by omega : 0≤(v:ℤ)) (by omega : (v:ℤ)<n)]

private theorem decode_F {po no pe ne : List ℕ} (row : RowParity po no pe ne)
    {v L : ℕ} (he : PE.P v L ∈ polyElems (rk po no pe ne))
    (midF : mid (rk po no pe ne) (.P v L) = 2 * rk po no pe ne)
    {X : Vec (rk po no pe ne)} (fix : spAct (stdRep po no pe ne) X = X)
    (sign : ∀ i, signedEntry (X i)) (mass : wt X = L-1) :
    ∃ x ∈ nverts po no pe ne, (gen po no pe ne x).pt =
      (Theta _ (.P v L),(2:ℤ) • X) := by
  let n := rk po no pe ne
  let E := PE.P v L
  have negfix : spAct (stdRep po no pe ne) (-X) = -X := by
    have h : spAct (stdRep po no pe ne) (-X) = -(spAct (stdRep po no pe ne) X) :=
      funext fun _ => mul_neg _ _
    rw [h,fix]
  obtain ⟨A,C,ec⟩ := decode_stable row (fun i => signed_neg (sign i)) negfix
  have h := DNM1Aux.p_mem.mp he
  have hw := wt_stable po no pe ne A C
  change stable po no pe ne A C = -X at ec
  rw [ec,wt_neg,mass] at hw
  have lev : L40MS.levF po pe A C = L := by unfold L40MS.levF; omega
  change 2*wrep n E + (L:ℤ) - 2 = 2*n at midF
  have even : L%2=0 := by omega
  have first : (n:ℤ)+1-(L/2:ℕ) = wrep n E := by omega
  refine ⟨.N (.F A C),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
  · simp only [isNVx,qv,lev,Bool.and_eq_true,decide_eq_true_eq]
    omega
  · change (Theta n (chordAt n ((n:ℤ)+1-(L40MS.levF po pe A C/2:ℕ)) (L40MS.levF po pe A C)),
      (2:ℤ) • -stable po no pe ne A C) = _
    rw [lev,first,chordAt_recover h.1,ec,neg_neg]

private theorem decode_T {po no pe ne : List ℕ} (row : RowParity po no pe ne)
    {v L : ℕ} (he : PE.P v L ∈ polyElems (rk po no pe ne))
    (midT : mid (rk po no pe ne) (.P v L) = rk po no pe ne)
    {X : Vec (rk po no pe ne)} (fix : spAct (stdRep po no pe ne) X = -X)
    (sign : ∀ i, signedEntry (X i)) (mass : wt X = L-1) :
    ∃ x ∈ nverts po no pe ne, (gen po no pe ne x).pt =
      (Theta _ (.P v L),(2:ℤ) • X) := by
  let n := rk po no pe ne
  let E := PE.P v L
  obtain ⟨B,C,ec⟩ := decode_anti row sign fix
  have h := DNM1Aux.p_mem.mp he
  change v < n ∧ 2≤L ∧ L≤n-1 at h
  have hw := wt_anti po no pe ne B C
  rw [ec,mass] at hw
  have lev : L40MS.levT no pe B C = L := by unfold L40MS.levT; omega
  change 2*wrep n E + (L:ℤ) - 2 = n at midT
  have even : (n-L)%2=0 := by omega
  have first : (1:ℤ)+((n-L)/2:ℕ) = wrep n E := by omega
  refine ⟨.N (.T B C),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
  · simp only [isNVx,qv,lev,Bool.and_eq_true,decide_eq_true_eq]
    change (((n-L)%2=0 ∧ n-L≤n) ∧ 2≤L) ∧ L+1≤n
    omega
  · change (Theta n (chordAt n (1+((n-L40MS.levT no pe B C)/2:ℕ)) (L40MS.levT no pe B C)),
      (2:ℤ) • anti po no pe ne B C) = _
    rw [lev,first,chordAt_recover h.1,ec]

private theorem decode_C {po no pe ne : List ℕ} (row : RowParity po no pe ne)
    {v L : ℕ} (he : PE.P v L ∈ polyElems (rk po no pe ne))
    (lo : (L:ℤ) ≤ mid (rk po no pe ne) (.P v L))
    (hi : mid (rk po no pe ne) (.P v L) + L ≤ rk po no pe ne)
    {X : Vec (rk po no pe ne)} (sq : spAct (stdRep po no pe ne) (spAct (stdRep po no pe ne) X) = X)
    (free : ∀ i, X i=0 ∨ spAct (stdRep po no pe ne) X i=0)
    (sign : ∀ i, signedEntry (X i)) (mass : wt X = L-1) :
    ∃ x ∈ nverts po no pe ne, (gen po no pe ne x).pt =
      (Theta _ (.P v L),(2:ℤ) • X) := by
  let n := rk po no pe ne
  let E := PE.P v L
  obtain ⟨I,ec⟩ := decode_items row sign sq free
  have h := DNM1Aux.p_mem.mp he
  change 2*wrep n E + (L:ℤ) - 2 + L ≤ n at hi
  change (L:ℤ) ≤ 2*wrep n E + L - 2 at lo
  let α : Fin (n+1) := ⟨(2*wrep n E - 2).toNat,by omega⟩
  have atA : (α.val:ℤ) = 2*wrep n E-2 := by dsimp [α]; omega
  have hw := wt_items po no pe ne row.peEven I
  rw [ec,mass] at hw
  have beta : L40VVQ.beta pe α.val I = α.val + 2*L := by unfold L40VVQ.beta; omega
  have len : (L40VVQ.beta pe α.val I - α.val)/2 = L := by omega
  have first : (1:ℤ)+(α.val/2:ℕ) = wrep n E := by omega
  refine ⟨.C α I,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
  · have αeven : α.val%2=0 := by omega
    have end_le : α.val+2*L≤n := by omega
    simp only [isNVx,qv,Bool.and_eq_true,decide_eq_true_eq]
    rw [beta]
    change ((α.val % 2 = 0 ∧ α.val ≤ n) ∧ ((α.val+2*L)%2=0 ∧ α.val+2*L≤n)) ∧ _
    omega
  · change (Theta n (chordAt n (1+(α.val/2:ℕ)) ((L40VVQ.beta pe α.val I-α.val)/2)),
      (2:ℤ) • items po no pe ne I) = _
    rw [len,first,chordAt_recover h.1,ec]

private theorem vertex_surj (bij : BIJ) (pol : POLYS) (fz : FZD) (td : TRANSDIM)
    {po no pe ne : List ℕ} (row : RowParity po no pe ne) (hn : 4 ≤ rk po no pe ne) (hne : ne ≠ [])
    (hw : IsEven (stdRep po no pe ne)) {a : AtomC (rk po no pe ne)} (ha : a ∈ atomsC _ .SR (stdRep po no pe ne)) :
    ∃ x ∈ nverts po no pe ne, vertexAtom po no pe ne x = a := by
  classical
  let n := rk po no pe ne
  let w := stdRep po no pe ne
  have ch := no_diameter bij pol td po no pe ne row.noOdd row.neEven hne hw hn ha
  obtain ⟨v,L,y,he,canon,eq,sq⟩ := canonical_point bij pol td hn hw ha ch
  let E := PE.P v L
  let R := Ref n .SR E
  let p : Vec n × Vec n := (Theta n E,y)
  have face := ((orbit_iff bij pol td hn hw a).mp ha).1
  have hp : p ∈ a.val := eq ▸ Finset.mem_insert_self _ _
  have hgp : gAct n .SR w p ∈ a.val := by
    rw [eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have sing := face_subset face (Finset.singleton_subset_iff.mpr hp)
  obtain ⟨X,ex,signed,mass⟩ := halve_chord bij pol fz hn he rfl sing
  have pt : p = (Theta n E,(2:ℤ) • X) := Prod.ext rfl ex.symm
  change gAct n .SR w (gAct n .SR w p) = p at sq
  rw [pt] at sq
  have sqX := chord_square bij pol hn w he rfl X sq
  have fwd : gAct n .SR w p = (Theta n R,(2:ℤ) • (eps n .SR E • spAct w X)) :=
    (congrArg (gAct n .SR w) pt).trans (chord_action bij pol hn he w X)
  have mir := reflect_midpoint pol bij hn he (rfl : isChord E = true)
  have axis (r : Ref n .SR E = E) : eps n .SR E • spAct w X = X := by
    have same := same_root bij hn face hgp hp (by rw [fwd]; show Theta n (Ref n .SR E) = Theta n E; rw [r])
    exact cancel_two (congrArg Prod.snd (fwd.symm.trans (same.trans pt)))
  suffices genPt : ∃ x ∈ nverts po no pe ne, (gen po no pe ne x).pt = (Theta n E,(2:ℤ) • X) by
    obtain ⟨x,hx,ex'⟩ := genPt
    refine ⟨x,hx,?_⟩
    have peq := ex'.trans pt.symm
    have hv : (vertexAtom po no pe ne x).val = a.val := by
      change {(gen po no pe ne x).pt,gAct n .SR w (gen po no pe ne x).pt} = _
      rw [peq]; exact eq.symm
    cases a
    exact congrArg AtomC.mk hv
  change mid n E ≤ n ∨ mid n E = 2*n at canon
  by_cases midF : mid n E = 2*n
  · have r := mir.2.2 ((mir.1.trans (if_pos midF)).trans midF.symm)
    have h := axis r
    rw [mir.2.1.trans (if_pos midF),one_smul] at h
    exact decode_F row he midF h signed mass
  · have back : mid n R = 2*n-mid n E := mir.1.trans (if_neg midF)
    have ep : eps n .SR E = -1 := mir.2.1.trans (if_neg midF)
    by_cases midT : mid n E = n
    · have r := mir.2.2 (by change mid n R = mid n E; omega)
      have h := axis r
      rw [ep,neg_one_smul] at h
      exact decode_T row he midT (neg_eq_iff_eq_neg.mp h) signed mass
    · have mc : mid n E < n := by omega
      have diff : E ≠ R := by intro e; have hm := congrArg (mid n) e; omega
      have er := ((pol bij n hn).1 Fold.SR E he).1
      let Z := -spAct w X
      have fwd' : gAct n .SR w p = (Theta n R,(2:ℤ) • Z) := by rw [fwd,ep,neg_one_smul]
      have two : IsFace n {(Theta n E, (2:ℤ) • X),(Theta n R,(2:ℤ) • Z)} := by
        change a.val = {p,gAct n .SR w p} at eq
        rwa [eq,fwd',pt] at face
      have rSing := face_subset two (Finset.singleton_subset_iff.mpr (by simp :
        (Theta n R,(2:ℤ) • Z) ∈ ({(Theta n E,(2:ℤ) • X),(Theta n R,(2:ℤ) • Z)} : Finset _)))
      have tests := (two_chords bij pol fz hn he er rfl (rfl : isChord R = true)
        (pt ▸ sing) rSing).mp two
      let t : Finset PE := {E,R}
      have sub : t ⊆ polyElems n := by simpa [t,Finset.insert_subset_iff] using And.intro he er
      have chord : ∀ a ∈ t, isChord a = true := by simp [t,E,R,Ref,isChord]
      have comp : IsCompat n t := by
        intro G hG D hD nd
        simp only [t,Finset.mem_insert,Finset.mem_singleton] at hG hD
        rcases hG with rfl|rfl <;> rcases hD with rfl|rfl
        · exact (nd rfl).elim
        · exact (fz n hn _ he _ er diff).mpr (tests.2.1 diff).1
        · exact (fz n hn _ er _ he diff.symm).mpr (tests.2.1 diff).2
        · exact (nd rfl).elim
      have bounds := cap_bounds fz hn sub chord comp (show E ∈ t by simp [t])
        (show R ∈ t by simp [t]) mc
      have sep := cap_sides_disjoint hn (DNM1Aux.p_mem.mp he).2 bounds.1 bounds.2
      have free (i) : X i = 0 ∨ spAct w X i = 0 := by
        have ff := (tests.2.2.1 false false).2 (sep false false)
        have ft := (tests.2.2.1 true false).2 (sep true false)
        have x := signed i
        have z := sp_signed w signed i
        specialize ff i
        specialize ft i
        simp [lab,Z] at ff ft
        unfold signedEntry at x z
        omega
      exact decode_C row he bounds.1 bounds.2 sqX free signed mass

open Classical in
/-- Assemble the model from a bijection on vertices, the binary face tests,
and the exclusion of diameter vertices. -/
theorem assemble (bij : BIJ) (pol : POLYS) (fz : FZD) (td : TRANSDIM)
    (po no pe ne : List ℕ)
    (hn : 4 ≤ rk po no pe ne) (hw : IsEven (stdRep po no pe ne))
    (ψ : L40VVQ.VVx po.length no.length pe.length (rk po no pe ne + 1) → AtomC (rk po no pe ne))
    (onto : (nverts po no pe ne).image ψ = atomsC _ .SR (stdRep po no pe ne))
    (inj : Set.InjOn ψ ↑(nverts po no pe ne))
    (ch : ∀ a ∈ atomsC _ .SR (stdRep po no pe ne), ∀ p ∈ a.val,
      ∃ E ∈ polyElems (rk po no pe ne), isChord E = true ∧ Theta _ E = p.1)
    (edge : ∀ x ∈ nverts po no pe ne, ∀ z ∈ nverts po no pe ne, x ≠ z →
      (IsFace _ ((ψ x).val ∪ (ψ z).val) ↔ vadj po no pe ne x z = true)) :
    ∃ φ, (∀ a ∈ atomsC _ .SR (stdRep po no pe ne), φ a ∈ nverts po no pe ne ∧ ψ (φ a) = a) ∧
      (∀ x ∈ nverts po no pe ne, ψ x ∈ atomsC _ .SR (stdRep po no pe ne) ∧ φ (ψ x) = x) ∧
      ∀ As : Finset (AtomC (rk po no pe ne)), As ⊆ atomsC _ .SR (stdRep po no pe ne) →
        (As ∈ Kc _ .SR (stdRep po no pe ne) ↔ As.image φ ∈ QVN po no pe ne) := by
  classical
  let n := rk po no pe ne
  let w := stdRep po no pe ne
  let V := nverts po no pe ne
  let A := atomsC n .SR w
  let φ (a : AtomC n) := if h : ∃ x ∈ V, ψ x = a then h.choose else
    L40VVQ.VVx.N (L40MS.MVx.F (fun _ => none) (fun _ => none))
  have left (a) (ha : a ∈ A) : φ a ∈ V ∧ ψ (φ a) = a := by
    have ha' : a ∈ (nverts po no pe ne).image ψ := by rw [onto]; exact ha
    have h := Finset.mem_image.mp ha'
    simpa [φ,show ∃ x ∈ V, ψ x = a from h] using h.choose_spec
  have right (x) (hx : x ∈ V) : ψ x ∈ A ∧ φ (ψ x) = x := by
    have h : ψ x ∈ A := by
      change ψ x ∈ atomsC _ .SR _
      rw [←onto]
      exact Finset.mem_image_of_mem ψ hx
    exact ⟨h,inj (left _ h).1 hx (left _ h).2⟩
  refine ⟨φ,left,right,?_⟩
  intro As hs
  have cpf := (td bij pol n hn .SR w hw).1
  have vertex (a) (ha : a ∈ As) : IsFace n a.val :=
    (cpf _).mp (Finset.mem_filter.mp (mem_atoms.mp (hs ha))).1
  have sub : As.image φ ⊆ V := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    exact (left a (hs ha)).1
  change As ⊆ A at hs
  change (As ∈ A.powerset.filter _ ↔ As.image φ ∈ V.powerset.filter _)
  simp only [Finset.mem_filter, Finset.mem_powerset, hs, sub, true_and]
  rw [cpf]
  constructor
  · intro all x hx z hz ne'
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hz
    apply (edge _ (left _ (hs ha)).1 _ (left _ (hs hb)).1 ne').mp
    rw [(left _ (hs ha)).2,(left _ (hs hb)).2]
    exact face_subset all (Finset.union_subset (Finset.subset_biUnion_of_mem _ ha)
      (Finset.subset_biUnion_of_mem _ hb))
  · intro adj
    apply flag_chords bij pol fz hn
    · intro p hp
      obtain ⟨a,ha,hp⟩ := Finset.mem_biUnion.mp hp
      exact ch a (hs ha) p hp
    · intro p hp q hq
      obtain ⟨a,ha,hp⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨b,hb,hq⟩ := Finset.mem_biUnion.mp hq
      by_cases h : φ a = φ b
      · have e := (left _ (hs ha)).2.symm.trans ((congrArg ψ h).trans (left _ (hs hb)).2)
        subst b
        exact ⟨a.val,vertex a ha,hp,hq⟩
      · have good := (edge _ (left _ (hs ha)).1 _ (left _ (hs hb)).1 h).mpr
          (adj _ (Finset.mem_image_of_mem φ ha) _ (Finset.mem_image_of_mem φ hb) h)
        rw [(left _ (hs ha)).2,(left _ (hs hb)).2] at good
        exact ⟨_,good,Finset.mem_union_left _ hp,Finset.mem_union_right _ hq⟩

end DNM6CAux

theorem unitProof_VVNEMODEL : DNM6C.VVNEMODEL := by
  classical
  intro bij pol fz td po no pe ne hpo hno hpe hne hnonn hpar hsign hn
  let ψ := DNM6CAux.vertexAtom po no pe ne
  let V := L40VVNQ.nverts po no pe ne
  let w := DNM6C.stdRep po no pe ne
  let n := L40VVNQ.rk po no pe ne
  have hw := DNM6CAux.std_even po no pe ne hno hne hsign
  suffices chart :
      V.image ψ = DNM6C.atomsC n .SR w ∧ Set.InjOn ψ ↑V ∧
      ∀ x ∈ V, ∀ z ∈ V, x ≠ z →
        (DNM4A.IsFace n ((ψ x).val ∪ (ψ z).val) ↔ L40VVNQ.vadj po no pe ne x z = true) by
    obtain ⟨φ,left,right,faces⟩ := DNM6CAux.assemble bij pol fz td po no pe ne hn hw ψ
      chart.1 chart.2.1 (fun _ ha => DNM6CAux.no_diameter bij pol td po no pe ne hno hne hnonn hw hn ha)
      chart.2.2
    exact ⟨φ,ψ,left,right,faces⟩
  have row : DNM6CAux.RowParity po no pe ne := ⟨hpo,hno,hpe,hne⟩
  refine ⟨Finset.Subset.antisymm ?_ ?_,DNM6CAux.vertex_inj bij pol row hn hpar,?_⟩
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    exact DNM6CAux.vertex_mem bij pol fz td row hn hpar hw hx
  · intro a ha
    exact Finset.mem_image.mpr (DNM6CAux.vertex_surj bij pol fz td row hn hnonn hw ha)
  · exact fun x hx z hz => DNM6CAux.edge_table bij pol fz td row hn hpar hw hx hz
