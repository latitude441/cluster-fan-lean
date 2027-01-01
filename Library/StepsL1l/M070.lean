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
public import Library.StepsL1l.M069

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace DNM6AAux

open DNM1 DNM2 DNM4A DNM4B DNM5 DNM6A

set_option maxHeartbeats 2000000

/-- Coordinates before the block with index `k`. -/
private def blockStart (l : List ℕ) (k : ℕ) := (l.take k).sum

private theorem coord_at (l : List ℕ) (k t : ℕ) (ht : t < l.getD k 0) :
    cpos l (blockStart l k + t) = some (k,t) ∧ blockStart l k + t < l.sum := by
  induction l generalizing k with
  | nil => simp [List.getD] at ht
  | cons m l ih =>
    cases k with
    | zero =>
      have h : t < m := by simpa [List.getD] using ht
      simp [blockStart,cpos,h,List.sum_cons] <;> omega
    | succ k =>
      have h : t < l.getD k 0 := by simpa [List.getD] using ht
      obtain ⟨hc,hs⟩ := ih k h
      have e : blockStart (m::l) (k+1) = m + blockStart l k := by simp [blockStart]
      rw [e]
      have hn : ¬m + blockStart l k + t < m := by omega
      simp [cpos,hn,show m + blockStart l k + t - m = blockStart l k + t by omega,hc] <;> omega

private theorem coord_cover {l : List ℕ} {j : ℕ} (hj : j < l.sum) :
    ∃ k t, t < l.getD k 0 ∧ j = blockStart l k + t := by
  induction l generalizing j with
  | nil => simp at hj
  | cons m l ih =>
    by_cases h : j < m
    · exact ⟨0,j,by simpa [List.getD] using h,by simp [blockStart]⟩
    · have hj' : j-m < l.sum := by simp at hj; omega
      obtain ⟨k,t,ht,eq⟩ := ih hj'
      refine ⟨k+1,t,by simpa [List.getD] using ht,?_⟩
      have e : blockStart (m::l) (k+1) = m + blockStart l k := by simp [blockStart]
      omega

private theorem sum_cl (p b e : List ℕ) :
    (cl p b e).sum = L40MS.rk p b e := by simp [cl,L40MS.rk,Nat.add_assoc]

private theorem cpos_cover (p b e : List ℕ) (j : Fin (L40MS.rk p b e)) :
    ∃ k t, cpos (cl p b e) j = some (k,t) ∧ t < (cl p b e).getD k 0 ∧
      j.val = blockStart (cl p b e) k + t := by
  obtain ⟨k,t,ht,h⟩ := coord_cover (l := cl p b e) (j := j.val) (by simpa [sum_cl] using j.isLt)
  exact ⟨k,t,by rw [h]; exact (coord_at _ _ _ ht).1,ht,h⟩

def shift (m t : ℕ) := if t+1 < m then t+1 else 0

theorem shift_lt {m t : ℕ} (h : t < m) : shift m t < m := by
  unfold shift
  split <;> omega

theorem shift_inj {m s t : ℕ} (hs : s < m) (ht : t < m)
    (eq : shift m s = shift m t) : s = t := by
  unfold shift at eq
  split_ifs at eq <;> omega

private theorem nxt_at (p b e : List ℕ) (k t : ℕ) (h : t < (cl p b e).getD k 0) :
    nxt p b e (blockStart (cl p b e) k + t) =
      blockStart (cl p b e) k + shift ((cl p b e).getD k 0) t := by
  simp only [nxt,(coord_at _ _ _ h).1,shift]
  split <;> omega

theorem std_exists (p b e : List ℕ) :
    ∃ w : SPerm (L40MS.rk p b e), IsStd p b e w := by
  classical
  let l := cl p b e
  have nb (j : Fin (L40MS.rk p b e)) : nxt p b e j < L40MS.rk p b e := by
    obtain ⟨k,t,_,ht,eq⟩ := cpos_cover p b e j
    rw [eq,nxt_at _ _ _ _ _ ht,← sum_cl]
    exact (coord_at _ _ _ (shift_lt ht)).2
  let f (j : Fin (L40MS.rk p b e)) : Fin (L40MS.rk p b e) := ⟨_,nb j⟩
  have inj : Function.Injective f := by
    intro i j eq
    have h : nxt p b e i = nxt p b e j := congrArg Fin.val eq
    obtain ⟨a,s,_,hs,hi⟩ := cpos_cover p b e i
    obtain ⟨b',t,_,ht,hj⟩ := cpos_cover p b e j
    rw [hi,hj,nxt_at _ _ _ _ _ hs,nxt_at _ _ _ _ _ ht] at h
    have hc := congrArg (cpos l) h
    change cpos (cl p b e) _ = cpos (cl p b e) _ at hc
    rw [(coord_at _ _ _ (shift_lt hs)).1,(coord_at _ _ _ (shift_lt ht)).1] at hc
    obtain ⟨rfl,he⟩ := Prod.mk.inj (Option.some.inj hc)
    exact Fin.ext (by rw [hi,hj,shift_inj hs ht he])
  exact ⟨(Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),fun i => neg0 p b e i),
    fun _ => ⟨rfl,rfl⟩⟩

private theorem std_unique {p b e : List ℕ} {w v : SPerm (L40MS.rk p b e)}
    (hw : IsStd p b e w) (hv : IsStd p b e v) : w = v := by
  apply Prod.ext
  · exact Equiv.ext fun i => Fin.ext ((hw i).1.trans (hv i).1.symm)
  · exact funext fun i => (hw i).2.trans (hv i).2.symm

private theorem width_po (p b e : List ℕ) (k : Fin p.length) :
    (cl p b e).getD k 0 = p.get k := by
  simp [cl,List.getD,List.getElem?_append_left,k.isLt,
    show k.val < p.length + b.length by omega]

private theorem width_no (p b e : List ℕ) (k : Fin b.length) :
    (cl p b e).getD (p.length+k) 0 = b.get k := by
  simp [cl,List.getD,List.getElem?_append_left,List.getElem?_append_right,k.isLt,
    show p.length+k.val < p.length+b.length by omega]

private theorem width_pe (p b e : List ℕ) (k : Fin e.length) :
    (cl p b e).getD (p.length+b.length+k) 0 = e.get k := by
  simp [cl,List.append_assoc,Nat.add_assoc,List.getD,List.getElem?_append_right,k.isLt]

theorem std_even {p b e : List ℕ} (row : IsVVRowE0 p b e)
    {w : SPerm (L40MS.rk p b e)} (hw : IsStd p b e w) : IsEven w := by
  classical
  let K (i : Fin b.length) := p.length+i.val
  have pos (i : Fin b.length) : 0 < (cl p b e).getD (K i) 0 := by
    rw [show K i = p.length+i.val by rfl,width_no]
    have h := row.2.1 (b.get i) (List.get_mem b i)
    omega
  let j (i : Fin b.length) : Fin (L40MS.rk p b e) :=
    ⟨blockStart (cl p b e) (K i),by simpa [sum_cl] using (coord_at _ _ _ (pos i)).2⟩
  have coord (i : Fin b.length) : cpos (cl p b e) (j i) = some (K i,0) := by
    simpa only [Nat.add_zero,j] using (coord_at _ _ _ (pos i)).1
  have count : (Finset.univ : Finset (Fin b.length)).card =
      (Finset.univ.filter fun a => w.2 a = true).card := by
    apply Finset.card_bij (fun i _ => j i)
    · intro i _
      simp [ (hw _).2,neg0,coord,K,i.isLt]
    · intro a _ d _ eq
      have hh := congrArg (fun i : Fin (L40MS.rk p b e) => cpos (cl p b e) i.val) eq
      change cpos _ (j a) = cpos _ (j d) at hh
      simp only [coord,Option.some.injEq,Prod.mk.injEq,and_true] at hh
      exact Fin.ext (Nat.add_left_cancel hh)
    · intro a ha
      obtain ⟨k,t,hc,ht,he⟩ := cpos_cover p b e a
      have hh := (Finset.mem_filter.mp ha).2
      simp only [(hw a).2,neg0,hc,decide_eq_true_eq] at hh
      let i : Fin b.length := ⟨k-p.length,by omega⟩
      have hk : K i = k := by dsimp [i,K]; omega
      exact ⟨i,Finset.mem_univ _,Fin.ext (by change blockStart _ (K i) = a.val; rw [hk,he,hh.2.2,Nat.add_zero])⟩
  unfold IsEven
  rw [← count,Finset.card_univ,Fintype.card_fin]
  exact row.2.2.2.2.1

abbrev Cycle (p b e : List ℕ) :=
  Fin p.length ⊕ (Fin b.length ⊕ Fin e.length)

private def block {p b e} : Cycle p b e → ℕ
  | .inl i => i
  | .inr (.inl i) => p.length+i
  | .inr (.inr i) => p.length+b.length+i

private def width {p b e} : Cycle p b e → ℕ
  | .inl i => p.get i
  | .inr (.inl i) => b.get i
  | .inr (.inr i) => e.get i

def negative {p b e} : Cycle p b e → Bool
  | .inr (.inl _) => true
  | _ => false

private theorem block_width {p b e} (c : Cycle p b e) :
    (cl p b e).getD (block c) 0 = width c := by
  rcases c with i|i|i
  · exact width_po _ _ _ _
  · exact width_no _ _ _ _
  · exact width_pe _ _ _ _

private theorem widths {p b e} (row : IsVVRowE0 p b e) (c : Cycle p b e) :
    0 < width c ∧ width c % 2 = (match c with | .inr (.inr _) => 0 | _ => 1) := by
  rcases c with i|i|i
  · have h := row.1 _ (List.get_mem p i)
    exact ⟨by change 0 < p.get i; omega,h⟩
  · have h := row.2.1 _ (List.get_mem b i)
    exact ⟨by change 0 < b.get i; omega,h⟩
  · exact (row.2.2.1 _ (List.get_mem e i)).symm

def coord {p b e} (c : Cycle p b e) (t : ℕ) (h : t < width c) :
    Fin (L40MS.rk p b e) :=
  ⟨blockStart (cl p b e) (block c) + t,by
    rw [← sum_cl]
    exact (coord_at _ _ _ ((block_width c).symm ▸ h)).2⟩

private theorem pos_coord {p b e} (c : Cycle p b e) (t : ℕ) (h : t < width c) :
    cpos (cl p b e) (coord c t h) = some (block c,t) :=
  (coord_at _ _ _ ((block_width c).symm ▸ h)).1

private theorem coord_surj {p b e} (j : Fin (L40MS.rk p b e)) :
    ∃ c : Cycle p b e, ∃ t, ∃ h : t < width c, coord c t h = j := by
  obtain ⟨k,t,_,ht,eq⟩ := cpos_cover p b e j
  have hk : k < (cl p b e).length := by
    by_contra! h
    simp [List.getD,List.getElem?_eq_none h] at ht
  simp [cl] at hk
  have ex : ∃ c : Cycle p b e, block c = k := by
    by_cases ha : k < p.length
    · exact ⟨.inl ⟨k,ha⟩,rfl⟩
    by_cases hb : k < p.length+b.length
    · exact ⟨.inr (.inl ⟨k-p.length,by omega⟩),by simp [block]; omega⟩
    · exact ⟨.inr (.inr ⟨k-(p.length+b.length),by omega⟩),by simp [block]; omega⟩
  obtain ⟨c,rfl⟩ := ex
  rw [block_width] at ht
  exact ⟨c,t,ht,Fin.ext eq.symm⟩

private theorem perm_coord {p b e} {w : SPerm (L40MS.rk p b e)} (hw : IsStd p b e w)
    (c : Cycle p b e) (t : ℕ) (ht : t < width c) :
    w.1 (coord c t ht) = coord c (shift (width c) t) (shift_lt ht) := by
  apply Fin.ext
  rw [(hw _).1]
  exact (nxt_at p b e (block c) t ((block_width c).symm ▸ ht)).trans (by rw [block_width]; rfl)

theorem sign_coord {p b e} {w : SPerm (L40MS.rk p b e)} (hw : IsStd p b e w)
    (c : Cycle p b e) (t : ℕ) (ht : t < width c) :
    w.2 (coord c t ht) = (negative c && decide (t = 0)) := by
  rw [(hw _).2,neg0,pos_coord]
  rcases c with i|i|i
  · have h : ¬(p.length ≤ i.val ∧ i.val < p.length+b.length ∧ t=0) := by have := i.isLt; omega
    simp [block,negative,h]
  · have h₁ : p.length ≤ p.length+i.val := by omega
    have h₂ : p.length+i.val < p.length+b.length := by have := i.isLt; omega
    simp [block,negative,h₁,h₂,i.isLt]
  · have h : ¬(p.length ≤ p.length+b.length+i.val ∧
          p.length+b.length+i.val < p.length+b.length ∧ t=0) := by omega
    simp [block,negative,h]

private theorem act_coord {p b e} {w : SPerm (L40MS.rk p b e)} (hw : IsStd p b e w)
    (v : Vec (L40MS.rk p b e)) (c : Cycle p b e) (t : ℕ) (ht : t < width c) :
    spAct w v (coord c (shift (width c) t) (shift_lt ht)) =
      (if negative c && decide (shift (width c) t = 0) then -1 else 1) * v (coord c t ht) := by
  unfold spAct
  rw [sign_coord hw,← perm_coord hw c t ht,Equiv.symm_apply_apply]

private theorem action_ext {p b e} {w : SPerm (L40MS.rk p b e)} (hw : IsStd p b e w)
    {v u : Vec (L40MS.rk p b e)}
    (h : ∀ (c : Cycle p b e) t (ht : t < width c),
      (if negative c && decide (shift (width c) t = 0) then -1 else 1) * v (coord c t ht) =
        u (coord c (shift (width c) t) (shift_lt ht))) : spAct w v = u := by
  funext j
  obtain ⟨i,rfl⟩ := w.1.surjective j
  obtain ⟨c,t,ht,rfl⟩ := coord_surj i
  rw [perm_coord hw c t ht,act_coord hw v c t ht]
  exact h _ _ _

private def stableEntry {p b e : List ℕ} (A : Fin p.length → Option Bool)
    (B : Fin e.length → Option Bool) : Cycle p b e → ℤ
  | .inl i => sgnO (A i)
  | .inr (.inl _) => 0
  | .inr (.inr i) => sgnO (B i)

private def halfEntry {p b e : List ℕ} (A : Fin b.length → Option Bool)
    (B : Fin e.length → Option Bool) : Cycle p b e → ℤ
  | .inl _ => 0
  | .inr (.inl i) => sgnO (A i)
  | .inr (.inr i) => sgnO (B i)

private def wave (t : ℕ) : ℤ := if t % 2 = 0 then 1 else -1

private def itemEntry (a : Option (Bool × Bool)) (t : ℕ) : ℤ :=
  match a with
  | none => 0
  | some (o,h) => if (o == h) = decide (t%2 = 0) then (if o then -1 else 1) else 0

private def capEntry {p b e : List ℕ} (I : Fin e.length → Option (Bool × Bool))
    (c : Cycle p b e) (t : ℕ) : ℤ :=
  match c with
  | .inr (.inr i) => itemEntry (I i) t
  | _ => 0

private theorem add_sub_indices (a b i : ℕ) : a+b+i-a-b=i := by omega
private theorem add_sub_first (a b i : ℕ) : a+b+i-a=b+i := by omega

private theorem coord_flags {p b e} (c : Cycle p b e) :
    let k := block c
    let po := k < p.length
    let no := p.length ≤ k ∧ k-p.length < b.length
    let pe := p.length+b.length ≤ k ∧ k-p.length-b.length < e.length
    match c with
    | .inl _ => po ∧ ¬no ∧ ¬pe
    | .inr (.inl _) => ¬po ∧ no ∧ ¬pe
    | .inr (.inr _) => ¬po ∧ ¬no ∧ pe := by
  rcases c with i|i|i <;> have hi := i.isLt <;> dsimp [block] <;> omega

private theorem stab_coord {p b e} (c : Cycle p b e) (t : ℕ) (ht : t < width c) (A B) :
    stabVec p b e A B (coord c t ht) = stableEntry A B c := by
  simp only [stabVec,pos_coord]
  have flags := coord_flags c
  rcases c with i|i|i
  · rw [dif_pos flags.1] <;> rfl
  · rw [dif_neg flags.1,dif_neg flags.2.2] <;> rfl
  · rw [dif_neg flags.1,dif_pos flags.2.2]
    simp only [block,stableEntry,add_sub_indices]

private theorem anti_coord {p b e} (c : Cycle p b e) (t : ℕ) (ht : t < width c) (A B) :
    antiVec p b e A B (coord c t ht) = wave t * halfEntry A B c := by
  simp only [antiVec,pos_coord]
  have flags := coord_flags c
  rcases c with i|i|i
  · rw [dif_neg flags.2.1,dif_neg flags.2.2] <;> rfl
  · rw [dif_pos flags.2.1]
    simp only [block,Nat.add_sub_cancel_left,halfEntry,wave]
  · rw [dif_neg flags.2.1,dif_pos flags.2.2]
    simp only [block,add_sub_indices,halfEntry,wave]

private theorem item_coord {p b e} (c : Cycle p b e) (t : ℕ) (ht : t < width c) (I) :
    itemVec p b e I (coord c t ht) = capEntry I c t := by
  simp only [itemVec,pos_coord]
  have flags := coord_flags c
  rcases c with i|i|i
  · rw [dif_neg flags.2.2] <;> rfl
  · rw [dif_neg flags.2.2] <;> rfl
  · rw [dif_pos flags.2.2]
    simp only [block,add_sub_indices,capEntry,itemEntry,Fin.eta]
    try rfl

private theorem act_stab {p b e} {w : SPerm (L40MS.rk p b e)} (hw : IsStd p b e w) (A B) :
    spAct w (stabVec p b e A B) = stabVec p b e A B := by
  apply action_ext hw
  intro c t ht
  rw [stab_coord,stab_coord]
  rcases c with i|i|i <;> simp [negative,stableEntry]

private theorem act_anti {p b e} (row : IsVVRowE0 p b e) {w : SPerm (L40MS.rk p b e)}
    (hw : IsStd p b e w) (A B) : spAct w (antiVec p b e A B) = -antiVec p b e A B := by
  apply action_ext hw
  intro c t ht
  rw [Pi.neg_apply,anti_coord,anti_coord]
  have par := (widths row c).2
  rcases c with i|i|i
  · simp [halfEntry]
  all_goals
    simp only [negative,Bool.true_and,Bool.false_and,Bool.false_eq_true,ite_false,
      decide_eq_true_eq] at *
    unfold wave shift
    split_ifs <;> first | contradiction | omega | ring

private theorem parity_shift {m t : ℕ} (hm : m % 2 = 0) (h : t < m) :
    shift m t % 2 = 1 - t%2 := by
  unfold shift
  split <;> omega

private theorem cap_follow {p b e} (row : IsVVRowE0 p b e)
    {w : SPerm (L40MS.rk p b e)} (hw : IsStd p b e w) (I)
    (c : Cycle p b e) (t : ℕ) (ht : t < width c) :
    spAct w (itemVec p b e I) (coord c t ht) = capEntry I c (t+1) := by
  let i := w.1.symm (coord c t ht)
  obtain ⟨d,s,hs,he⟩ := coord_surj i
  have hn := congrArg w.1 he
  change w.1 (coord d s hs) = w.1 (w.1.symm (coord c t ht)) at hn
  rw [perm_coord hw d s hs,Equiv.apply_symm_apply] at hn
  rw [← hn,act_coord hw _ d s hs,item_coord]
  have key := congrArg (fun j : Fin (L40MS.rk p b e) => cpos (cl p b e) j) hn
  change cpos _ (coord d _ _) = cpos _ (coord c _ _) at key
  simp only [pos_coord,Option.some.injEq,Prod.mk.injEq] at key
  have dc : d = c := by
    rcases d with i|i|i <;> rcases c with j|j|j <;>
      simp only [block] at key <;> simp <;> first | apply Fin.ext; omega | omega
  subst d
  rcases c with j|j|j
  · simp [capEntry]
  · simp [capEntry]
  · have par := parity_shift (widths row (Sum.inr (Sum.inr j))).2 hs
    have hmod : s % 2 = (t+1)%2 := by omega
    simp [negative,capEntry,itemEntry,hmod]

private theorem act2_item {p b e} (row : IsVVRowE0 p b e) {w : SPerm (L40MS.rk p b e)}
    (hw : IsStd p b e w) (I) :
    spAct w (spAct w (itemVec p b e I)) = itemVec p b e I := by
  apply action_ext hw
  intro c t ht
  rw [cap_follow row hw,item_coord]
  rcases c with i|i|i
  · simp [capEntry]
  · simp [capEntry]
  · have par := parity_shift (widths row (Sum.inr (Sum.inr i))).2 ht
    have h : shift (width (p := p) (b := b) (.inr (.inr i))) t % 2 = (t+1)%2 := by omega
    simp [capEntry,itemEntry,negative,h]

private theorem block_inj {p b e} : Function.Injective (block (p := p) (b := b) (e := e)) := by
  intro c d h
  rcases c with i|i|i <;> rcases d with j|j|j <;>
    simp only [block] at h <;> simp <;> first | apply Fin.ext; omega | omega

noncomputable def coords (p b e : List ℕ) :
    ((c : Cycle p b e) × Fin (width c)) ≃ Fin (L40MS.rk p b e) := by
  let f (z : (c : Cycle p b e) × Fin (width c)) := coord z.1 z.2.val z.2.isLt
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨c,s⟩ ⟨d,t⟩ h
    have hh := congrArg (fun i : Fin (L40MS.rk p b e) => cpos (cl p b e) i) h
    change cpos _ (coord _ _ _) = cpos _ (coord _ _ _) at hh
    simp only [pos_coord,Option.some.injEq,Prod.mk.injEq] at hh
    obtain rfl := block_inj hh.1
    obtain rfl := Fin.ext hh.2
    rfl
  · intro i
    obtain ⟨c,t,h,e⟩ := coord_surj i
    exact ⟨⟨c,t,h⟩,e⟩

private theorem sum_coords {p b e : List ℕ} (v : Fin (L40MS.rk p b e) → ℕ) :
    ∑ i, v i = ∑ c : Cycle p b e, ∑ t : Fin (width c), v (coord c t t.isLt) := by
  classical
  rw [← (coords p b e).sum_comp v,Fintype.sum_sigma] <;> rfl

def nz {n : ℕ} (v : Vec n) := (Finset.univ.filter fun i => v i ≠ 0).card

private theorem count_test {α : Type*} [DecidableEq α] (s : Finset α) (P : α → Prop)
    [DecidablePred P] : (s.filter P).card = ∑ i ∈ s, if P i then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have nh : i ∉ s.filter P := fun hm => hi (Finset.mem_filter.mp hm).1
    by_cases h : P i <;>
      simp only [Finset.filter_insert,Finset.sum_insert hi,h,ite_true,ite_false,
        Finset.card_insert_of_notMem nh,← ih] <;> omega

private theorem nz_eq {n : ℕ} (v : Vec n) :
    nz v = ∑ i, if v i = 0 then 0 else 1 := by
  rw [nz,count_test]
  simp [ite_not]

private theorem sgn_zero (a : Option Bool) : sgnO a = 0 ↔ a = none := by
  rcases a with _|(_|_) <;> decide

private theorem block_mass (m : ℕ) (P : Prop) [Decidable P] :
    (∑ _ : Fin m, if P then (0:ℕ) else 1) = if P then 0 else m := by
  by_cases h : P <;> simp [h]

private theorem sign_mass (s : Option Bool) (m m' : ℕ)
    (d : Decidable (sgnO s = 0)) (d' : Decidable (s.isSome = true)) (eq : m = m') :
    @ite ℕ (sgnO s = 0) d 0 m = @ite ℕ (s.isSome = true) d' m' 0 := by
  subst m'
  rcases s with _|(_|_) <;> cases d <;> cases d' <;> first | rfl | simp_all [sgnO]
  exact Bool.noConfusion (show false = true from ‹(none : Option Bool).isSome = true›)

private theorem nz_stab {p b e : List ℕ} (A B) :
    nz (stabVec p b e A B) = L40MS.lsize p A + L40MS.lsize e B := by
  rw [nz_eq,sum_coords]
  simp only [stab_coord,block_mass]
  simp [Cycle,Fintype.sum_sum_type,stableEntry,width]
  unfold L40MS.lsize
  congr 1
  · apply Finset.sum_congr (by first | rfl | ext i <;> simp)
    intro i _
    apply sign_mass (A i) <;> first | rfl | simp
  · apply Finset.sum_congr (by first | rfl | ext i <;> simp)
    intro i _
    apply sign_mass (B i) <;> first | rfl | simp

private theorem nz_anti {p b e : List ℕ} (A B) :
    nz (antiVec p b e A B) = L40MS.lsize b A + L40MS.lsize e B := by
  rw [nz_eq,sum_coords]
  have w (t) : wave t ≠ 0 := by unfold wave; split <;> decide
  simp only [anti_coord,mul_eq_zero,or_iff_right (w _),block_mass]
  simp [Cycle,Fintype.sum_sum_type,halfEntry,width]
  unfold L40MS.lsize
  congr 1
  · apply Finset.sum_congr (by first | rfl | ext i <;> simp)
    intro i _
    apply sign_mass (A i) <;> first | rfl | simp
  · apply Finset.sum_congr (by first | rfl | ext i <;> simp)
    intro i _
    apply sign_mass (B i) <;> first | rfl | simp

private theorem item_alternates (a : Option (Bool × Bool)) (t : ℕ) :
    itemEntry a t = 0 ∨ itemEntry a (t+1) = 0 := by
  rcases a with _|⟨o,h⟩
  · exact Or.inl rfl
  · cases o <;> cases h <;> simp [itemEntry] <;> omega

private theorem item_block_mass (a : Option (Bool × Bool)) (m : ℕ) (hm : m % 2 = 0) :
    2*(∑ t : Fin m, if itemEntry a t = 0 then 0 else 1) = if a.isSome then m else 0 := by
  have hpair (k : ℕ) :
      (if itemEntry a (2*k) = 0 then 0 else 1) +
      (if itemEntry a (2*k+1) = 0 then 0 else 1) = (if a.isSome then 1 else 0) := by
    rcases a with _|⟨(_|_),(_|_)⟩ <;> simp [itemEntry,Nat.add_mod]
  rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => if itemEntry a t = 0 then 0 else 1)]
  have h (k : ℕ) : 2*(∑ t ∈ Finset.range (2*k), if itemEntry a t = 0 then 0 else 1) =
      if a.isSome then 2*k else 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,Nat.add_assoc,hpair]
      cases a <;> simp_all <;> omega
  simpa only [show 2*(m/2) = m by omega] using h (m/2)

private theorem nz_item {p b e} (row : IsVVRowE0 p b e) (I) :
    2*nz (itemVec p b e I) = L40VVQ.capU e I := by
  rw [nz_eq,sum_coords]
  simp only [item_coord]
  simp [Cycle,Fintype.sum_sum_type,capEntry,width,L40VVQ.capU]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => item_block_mass (I i) (e.get i) (row.2.2.1 _ (List.get_mem e i)).1

private theorem item_disjoint {p b e} (row : IsVVRowE0 p b e) {w : SPerm (L40MS.rk p b e)}
    (hw : IsStd p b e w) (I) (j) :
    itemVec p b e I j = 0 ∨ spAct w (itemVec p b e I) j = 0 := by
  obtain ⟨c,t,ht,rfl⟩ := coord_surj j
  rw [cap_follow row hw,item_coord]
  rcases c with i|i|i
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact item_alternates _ _

private theorem sgn_inj : Function.Injective sgnO := by
  intro a b
  rcases a with _|(_|_) <;> rcases b with _|(_|_) <;> decide

private theorem stab_inj {p b e} (row : IsVVRowE0 p b e) {A B A' B'}
    (h : stabVec p b e A B = stabVec p b e A' B') : A = A' ∧ B = B' := by
  have atZero (c : Cycle p b e) := congrFun h (coord c 0 (widths row c).1)
  simp only [stab_coord] at atZero
  exact ⟨funext fun i => sgn_inj (atZero (.inl i)),
    funext fun i => sgn_inj (atZero (.inr (.inr i)))⟩

private theorem anti_inj {p b e} (row : IsVVRowE0 p b e) {A B A' B'}
    (h : antiVec p b e A B = antiVec p b e A' B') : A = A' ∧ B = B' := by
  have atZero (c : Cycle p b e) := congrFun h (coord c 0 (widths row c).1)
  simp only [anti_coord,show wave 0 = 1 by rfl,one_mul] at atZero
  exact ⟨funext fun i => sgn_inj (atZero (.inr (.inl i))),
    funext fun i => sgn_inj (atZero (.inr (.inr i)))⟩

private theorem first_two_inj (a b : Option (Bool × Bool))
    (h₀ : itemEntry a 0 = itemEntry b 0) (h₁ : itemEntry a 1 = itemEntry b 1) : a = b := by
  rcases a with _|⟨(_|_),(_|_)⟩ <;> rcases b with _|⟨(_|_),(_|_)⟩ <;>
    simp_all [itemEntry]

private theorem item_inj {p b e} (row : IsVVRowE0 p b e) {I J}
    (h : itemVec p b e I = itemVec p b e J) : I = J := by
  funext i
  let c : Cycle p b e := .inr (.inr i)
  have w₀ := (widths row c).1
  have wpar : width c % 2 = 0 := (widths row c).2
  have ev (t) (ht : t < width c) := congrFun h (coord c t ht)
  simp only [item_coord] at ev
  exact first_two_inj _ _ (ev 0 w₀) (ev 1 (by omega))

private theorem sp_add {n} (w : SPerm n) (x y : Vec n) :
    spAct w (x+y) = spAct w x + spAct w y := by
  funext i
  simp [spAct,mul_add]

private theorem diam_label_inj {p b e} (row : IsVVRowE0 p b e) {w : SPerm (L40MS.rk p b e)}
    (hw : IsStd p b e w) {A B C D A' B' C' D'}
    (h : stabVec p b e A B + antiVec p b e C D = stabVec p b e A' B' + antiVec p b e C' D') :
    A = A' ∧ B = B' ∧ C = C' ∧ D = D' := by
  have g := congrArg (spAct w) h
  simp only [sp_add,act_stab hw,act_anti row hw] at g
  have eqs (i) := And.intro (congrFun h i) (congrFun g i)
  simp only [Pi.add_apply,Pi.neg_apply] at eqs
  have hP : stabVec p b e A B = stabVec p b e A' B' := funext fun i => by
    have := eqs i; omega
  have hQ : antiVec p b e C D = antiVec p b e C' D' := funext fun i => by
    have := eqs i; omega
  exact ⟨(stab_inj row hP).1,(stab_inj row hP).2,anti_inj row hQ⟩

private def headAt {p b e} (row : IsVVRowE0 p b e) (c : Cycle p b e) :=
  coord c 0 (widths row c).1

private theorem cyclic_pair {p b e} (row : IsVVRowE0 p b e) {w : SPerm (L40MS.rk p b e)}
    (hw : IsStd p b e w) {v : Vec (L40MS.rk p b e)} (sq : spAct w (spAct w v) = v)
    (c : Cycle p b e) (t : ℕ) (ht : t < width c) :
    let i := headAt row c
    (v (coord c t ht), spAct w v (coord c t ht)) =
      if t%2=0 then (v i,spAct w v i) else (spAct w v i,v i) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have lt : t < width c := by omega
    have step := act_coord hw v c t lt
    have step' := act_coord hw (spAct w v) c t lt
    have sh : shift (width c) t = t+1 := if_pos ht
    simp only [sq,sh,Nat.add_one_ne_zero,decide_false,Bool.and_false,Bool.false_eq_true,
      ite_false,one_mul] at step step'
    specialize ih lt
    dsimp only at ih ⊢
    by_cases ha : t%2=0
    · rw [if_pos ha] at ih
      rw [if_neg (by omega),step,step',(Prod.mk.inj ih).1,(Prod.mk.inj ih).2]
    · rw [if_neg ha] at ih
      rw [if_pos (by omega),step,step',(Prod.mk.inj ih).1,(Prod.mk.inj ih).2]

private theorem odd_wrap {p b e} (row : IsVVRowE0 p b e) {w : SPerm (L40MS.rk p b e)}
    (hw : IsStd p b e w) {v : Vec (L40MS.rk p b e)} (sq : spAct w (spAct w v) = v)
    (c : Cycle p b e) (hodd : width c%2=1) :
    spAct w v (headAt row c) = (if negative c then -1 else 1)*v (headAt row c) := by
  have pos := (widths row c).1
  let t := width c-1
  have ht : t < width c := by dsimp [t]; omega
  have par : t%2=0 := by dsimp [t]; omega
  have sh : shift (width c) t = 0 := by unfold shift; split <;> omega
  have pair := cyclic_pair row hw sq c t ht
  simp only [if_pos par,Prod.mk.injEq] at pair
  have eq := act_coord hw v c t ht
  simpa only [sh,decide_true,Bool.and_true,pair.1,headAt] using eq

private def ternary (a : ℤ) := a = 0 ∨ a = 1 ∨ a = -1

private def readSign (a : ℤ) : Option Bool :=
  if a = 0 then none else some (decide (a<0))

private theorem read_entry {a} (h : ternary a) : sgnO (readSign a) = a := by
  rcases h with rfl|rfl|rfl <;> decide

private theorem sp_neg {n} (w : SPerm n) (u : Vec n) : spAct w (-u) = -spAct w u := by
  funext i; simp [spAct]

private theorem read_stable {p b e} (row : IsVVRowE0 p b e) {w : SPerm (L40MS.rk p b e)}
    (hw : IsStd p b e w) {v : Vec (L40MS.rk p b e)} (fixed : spAct w v = v)
    (shape : ∀ i, ternary (v i)) : ∃ A B, v = stabVec p b e A B := by
  let a (c : Cycle p b e) := v (headAt row c)
  refine ⟨fun i => readSign (a (.inl i)),fun i => readSign (a (.inr (.inr i))),?_⟩
  have sq : spAct w (spAct w v) = v := by rw [fixed,fixed]
  funext j
  obtain ⟨c,t,ht,rfl⟩ := coord_surj j
  have eq := cyclic_pair row hw sq c t ht
  simp only [fixed,ite_self,Prod.mk.injEq,and_self] at eq
  rw [stab_coord,eq]
  rcases c with i|i|i
  · exact (read_entry (shape _)).symm
  · have hh := odd_wrap row hw sq (Sum.inr (Sum.inl i)) (widths row (Sum.inr (Sum.inl i))).2
    simp only [fixed,negative,ite_true,neg_one_mul] at hh
    change _ = 0; omega
  · exact (read_entry (shape _)).symm

private theorem read_half {p b e} (row : IsVVRowE0 p b e) {w : SPerm (L40MS.rk p b e)}
    (hw : IsStd p b e w) {v : Vec (L40MS.rk p b e)} (anti : spAct w v = -v)
    (shape : ∀ i, ternary (v i)) : ∃ A B, v = antiVec p b e A B := by
  let a (c : Cycle p b e) := v (headAt row c)
  refine ⟨fun i => readSign (a (.inr (.inl i))),fun i => readSign (a (.inr (.inr i))),?_⟩
  have sq : spAct w (spAct w v) = v := by rw [anti,sp_neg,anti,neg_neg]
  funext j
  obtain ⟨c,t,ht,rfl⟩ := coord_surj j
  have eq := congrArg Prod.fst (cyclic_pair row hw sq c t ht)
  rw [anti_coord]
  have ent : a c = halfEntry (fun i => readSign (a (.inr (.inl i))))
        (fun i => readSign (a (.inr (.inr i)))) c := by
    rcases c with i|i|i
    · have hh := odd_wrap row hw sq (Sum.inl i) (widths row (Sum.inl i)).2
      simp only [anti,Pi.neg_apply,negative,Bool.false_eq_true,ite_false,one_mul] at hh
      change v _ = 0; omega
    · exact (read_entry (shape _)).symm
    · exact (read_entry (shape _)).symm
  rw [← ent]
  by_cases parity : t%2=0 <;> simpa [a,anti,wave,parity] using eq

def readItem (a b : ℤ) : Option (Bool × Bool) :=
  if a ≠ 0 then some (decide (a<0),decide (a<0))
  else if b ≠ 0 then some (decide (b<0),decide (0<b))
  else none

private theorem read_item_entry {a b : ℤ} (ha : ternary a) (hb : ternary b) (disj : a=0 ∨ b=0)
    (t : ℕ) : itemEntry (readItem a b) t = if t%2=0 then a else b := by
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    by_cases h : t%2=0 <;> simp_all [itemEntry,readItem]

theorem read_cap {p b e} (row : IsVVRowE0 p b e) {w : SPerm (L40MS.rk p b e)}
    (hw : IsStd p b e w) {v : Vec (L40MS.rk p b e)} (sq : spAct w (spAct w v) = v)
    (shape : ∀ i, ternary (v i)) (disj : ∀ i, v i = 0 ∨ spAct w v i = 0) :
    ∃ I, v = itemVec p b e I := by
  let a (c : Cycle p b e) := v (headAt row c)
  let d (c : Cycle p b e) := spAct w v (headAt row c)
  have hd (i) : ternary (spAct w v i) := by
    have hh := shape (w.1.symm i)
    rcases hh with h|h|h <;> cases hs : w.2 i <;> simp [spAct,hs,h,ternary]
  refine ⟨fun i => readItem (a (.inr (.inr i))) (d (.inr (.inr i))),?_⟩
  funext j
  obtain ⟨c,t,ht,rfl⟩ := coord_surj j
  have value : v (coord c t ht) = (if t%2=0 then a c else d c) := by
    have eq := congrArg Prod.fst (cyclic_pair row hw sq c t ht)
    by_cases par : t%2=0 <;> simpa [a,d,par] using eq
  rw [value,item_coord]
  have zero (s : Cycle p b e) (h : width s%2=1) : a s = 0 ∧ d s = 0 := by
    have wrap := odd_wrap row hw sq s h
    have dis := disj (headAt row s)
    dsimp [a,d]
    cases neg : negative s <;> simp [neg] at wrap <;> omega
  rcases c with i|i|i
  · obtain ⟨z,z'⟩ := zero (.inl i) (widths row (.inl i)).2
    simp [z,z',capEntry]
  · obtain ⟨z,z'⟩ := zero (.inr (.inl i)) (widths row (.inr (.inl i))).2
    simp [z,z',capEntry]
  · exact (read_item_entry (shape _) (hd _) (disj _) t).symm

def full {n} (v : Vec n) := ∀ i, v i = 1 ∨ v i = -1

private def countEq {n} (v z : Vec n) := (Finset.univ.filter fun i => v i = z i).card

private theorem count_parts {α : Type*} [DecidableEq α] (s : Finset α) (P : α → Prop)
    [DecidablePred P] : (s.filter P).card + (s.filter fun i => ¬P i).card = s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hp : a ∉ s.filter P := fun h => ha (Finset.mem_filter.mp h).1
    have hq : a ∉ s.filter (fun i => ¬P i) := fun h => ha (Finset.mem_filter.mp h).1
    by_cases h : P a <;> simp [Finset.filter_insert,h,Finset.card_insert_of_notMem,ha,hp,hq] <;> omega

private theorem full_act {n} (w : SPerm n) {v : Vec n} (hv : full v) : full (spAct w v) := by
  intro i
  rcases hv (w.1.symm i) with eq|eq <;> cases h : w.2 i <;> simp [spAct,h,eq]

private theorem countEq_act {n} (w : SPerm n) (v z : Vec n) :
    countEq (spAct w v) (spAct w z) = countEq v z := by
  unfold countEq
  apply Finset.card_bij (fun i _ => w.1.symm i)
  · intro i hi
    have hh := (Finset.mem_filter.mp hi).2
    cases h : w.2 i <;> simpa [spAct,h] using hh
  · exact fun _ _ _ _ eq => w.1.symm.injective eq
  · intro i hi
    exact ⟨w.1 i,by simp [spAct,(Finset.mem_filter.mp hi).2],w.1.symm_apply_apply _⟩

private theorem diam_transport {n} {x y a b : Vec n} (hx : full x) (hy : full y)
    (ha : full a) (hb : full b) (size : countEq x y = countEq a b)
    (par : nneg a % 2 = nneg x % 2) :
    ∃ u : SPerm n, IsEven u ∧ a = spAct u x ∧ b = spAct u y := by
  classical
  have compl (v z : Vec n) : countEq v z + (Finset.univ.filter fun i => v i ≠ z i).card = n := by
    simpa [countEq] using count_parts Finset.univ (fun i => v i = z i)
  obtain ⟨π,hπ⟩ := DNM4AAux.matchFibers (fun i => decide (x i = y i)) (fun i => decide (a i = b i)) (by
    intro k; cases k
    · have h₁ := compl x y; have h₂ := compl a b
      simp only [decide_eq_false_iff_not]
      change (Finset.univ.filter fun i => x i ≠ y i).card =
        (Finset.univ.filter fun i => a i ≠ b i).card
      omega
    · simpa [countEq] using size)
  let u : SPerm n := (π,fun j => decide (a j ≠ x (π.symm j)))
  have eq (i) : a i = spAct u x i ∧ b i = spAct u y i := by
    have hh := hπ (π.symm i)
    simp only [Equiv.apply_symm_apply] at hh
    rcases ha i with A|A <;> rcases hb i with B|B <;> rcases hx (π.symm i) with X|X <;>
      rcases hy (π.symm i) with Y|Y <;> simp_all [u,spAct]
  have h₁ := funext fun i => (eq i).1
  exact ⟨u,(DNM4BAux.parity_iff u x hx).mp (h₁ ▸ par),h₁,funext fun i => (eq i).2⟩

private theorem diam_decompose {p b e} (row : IsVVRowE0 p b e) {w : SPerm (L40MS.rk p b e)}
    (hw : IsStd p b e w) {v : Vec (L40MS.rk p b e)} (sq : spAct w (spAct w v) = v)
    (hv : full v) :
    ∃ A B C D, (∀ i, (A i).isSome = true) ∧ (∀ i, (C i).isSome = true) ∧
      (∀ i, (B i).isSome ≠ (D i).isSome) ∧
      v = stabVec p b e A B + antiVec p b e C D ∧ countEq v (spAct w v) = L40MS.tau p e A B := by
  let a (c : Cycle p b e) := v (headAt row c)
  let d (c : Cycle p b e) := spAct w v (headAt row c)
  let pick (v : ℤ) : Option Bool := some (decide (v < 0))
  let A (i : Fin p.length) := pick (a (.inl i))
  let C (i : Fin b.length) := pick (a (.inr (.inl i)))
  let sel (i : Fin e.length) := a (.inr (.inr i)) = d (.inr (.inr i))
  let B (i : Fin e.length) := if sel i then pick (a (.inr (.inr i))) else none
  let D (i : Fin e.length) := if sel i then none else pick (a (.inr (.inr i)))
  have sign (c : Cycle p b e) : sgnO (pick (a c)) = a c := by
    rcases hv (headAt row c) with h|h <;> simp [a,pick,h,sgnO]
  have split (c : Cycle p b e) (ne : a c ≠ d c) : d c = -a c := by
    have h := hv (headAt row c)
    have h' := full_act w hv (headAt row c)
    dsimp [a,d] at *; omega
  refine ⟨A,B,C,D,fun _ => rfl,fun _ => rfl,fun i => by by_cases h : sel i <;> simp [B,D,pick,h],?_,?_⟩
  · funext j
    obtain ⟨c,t,ht,rfl⟩ := coord_surj j
    have value : v (coord c t ht) = (if t%2=0 then a c else d c) := by
      have eq := congrArg Prod.fst (cyclic_pair row hw sq c t ht)
      by_cases par : t%2=0 <;> simpa [a,d,par] using eq
    rw [value,Pi.add_apply,stab_coord,anti_coord]
    rcases c with i|i|i
    · have eq : d (.inl i) = a (.inl i) := by
        simpa [d,a,negative] using odd_wrap row hw sq (Sum.inl i) (widths row (Sum.inl i)).2
      simp [stableEntry,halfEntry,A,sign,eq]
    · have eq : d (.inr (.inl i)) = -a (.inr (.inl i)) := by
        simpa [d,a,negative] using odd_wrap row hw sq (Sum.inr (Sum.inl i)) (widths row (Sum.inr (Sum.inl i))).2
      by_cases par : t%2=0 <;> simp [stableEntry,halfEntry,C,wave,sign,eq,par]
    · by_cases hh : sel i
      · have eq : a (.inr (.inr i)) = d (.inr (.inr i)) := hh
        simp [stableEntry,halfEntry,B,D,hh,sign,show sgnO none = 0 by rfl,← eq]
      · have eq := split (.inr (.inr i)) hh
        by_cases par : t%2=0 <;>
          simp [stableEntry,halfEntry,B,D,hh,sign,show sgnO none = 0 by rfl,wave,par,eq]
  · change (Finset.univ.filter fun i => v i = spAct w v i).card = _
    rw [count_test,sum_coords]
    have val (c : Cycle p b e) (t : Fin (width c)) :
        v (coord c t t.isLt) = spAct w v (coord c t t.isLt) ↔ a c = d c := by
      have hh := cyclic_pair row hw sq c t t.isLt
      by_cases par : t.val%2=0 <;> simp [par,Prod.mk.injEq] at hh <;>
        simp [a,d,hh,eq_comm]
    have po (i : Fin p.length) : a (.inl i) = d (.inl i) := by
      simpa [d,a,negative] using (odd_wrap row hw sq (Sum.inl i) (widths row (Sum.inl i)).2).symm
    have no (i : Fin b.length) : a (.inr (.inl i)) ≠ d (.inr (.inl i)) := by
      have eq := odd_wrap row hw sq (Sum.inr (Sum.inl i)) (widths row (Sum.inr (Sum.inl i))).2
      have sign := hv (headAt row (.inr (.inl i)))
      simp [a,d,negative] at *; omega
    have inner (m : ℕ) (P : Prop) [Decidable P] :
        (∑ _ : Fin m, if P then (1:ℕ) else 0) = if P then m else 0 := by
      by_cases h : P <;> simp [h]
    simp only [val,inner]
    simp [Cycle,Fintype.sum_sum_type,L40MS.tau,L40MS.lsize,po,no,width,A,pick,B,sel,apply_ite]

theorem rep_of_bounds {n : ℕ} (hn : 4 ≤ n) (E : PE) (x : ℤ)
    (hmod : x ≡ (ppos E : ℤ) [ZMOD (n : ℤ)])
    (lo : 3 ≤ 2*x+plen n E) (hi : 2*x+plen n E ≤ 2*n+2) :
    wrep n E = x := by
  have h := hmod.sub_right (DNM1Aux.lower (plen n E))
  change (x-DNM1Aux.lower (plen n E)) % n =
    ((ppos E : ℤ)-DNM1Aux.lower (plen n E)) % n at h
  have bd : 0 ≤ x-DNM1Aux.lower (plen n E) ∧ x-DNM1Aux.lower (plen n E) < n := by
    dsimp [DNM1Aux.lower]; omega
  change DNM1Aux.lower (plen n E) + (_ % _) = x
  rw [← h,Int.emod_eq_of_lt bd.1 bd.2]
  ring

def phase (n : ℕ) (E : PE) : ℤ := 2*wrep n E+plen n E-2

private theorem phase_bounds {n : ℕ} (hn : 4 ≤ n) (E : PE) :
    1 ≤ phase n E ∧ phase n E ≤ 2*n := by
  have := DNM1Aux.rep_bounds hn E
  dsimp [phase]; omega

private theorem ref_len (n : ℕ) (E : PE) : plen n (Ref n .SR E) = plen n E := by
  cases E <;> rfl

private theorem ref_congr {n : ℕ} (hn : 4 ≤ n) (E : PE) :
    2-wrep n E-(plen n E : ℤ) ≡ (ppos (Ref n .SR E) : ℤ) [ZMOD (n : ℤ)] := by
  have h : wrep n E ≡ (ppos E : ℤ) [ZMOD (n : ℤ)] := DNM1Aux.rep_mod n E
  have eq := ((Int.ModEq.refl (2:ℤ)).sub h).sub_right (plen n E : ℤ)
  apply eq.trans
  cases E with
  | P v L =>
    change _ % _ = (((2-(v:ℤ)-L) % n).toNat : ℤ) % n
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),Int.emod_emod] <;> rfl
  | D v c =>
    change (2-(v:ℤ)-n) % n = (((2-(v:ℤ)) % n).toNat : ℤ) % n
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),Int.emod_emod]
    simp

private theorem ref_window {n : ℕ} (hn : 4 ≤ n) (E : PE) :
    wrep n (Ref n .SR E) = 2-wrep n E-plen n E +
      (if phase n E = 2*n then 2*(n:ℤ) else n) := by
  have hh := phase_bounds hn E
  have hm := ref_congr hn E
  apply rep_of_bounds hn
  · split <;> simpa [Int.ModEq,Int.add_emod] using hm
  all_goals rw [ref_len]; by_cases h : phase n E = 2*n <;> simp only [h,ite_true,ite_false] <;>
      dsimp [phase] at * <;> omega

private theorem phase_ref {n : ℕ} (hn : 4 ≤ n) (E : PE) :
    phase n (Ref n .SR E) =
      if phase n E = 2*n then 2*(n:ℤ) else 2*n-phase n E := by
  unfold phase
  rw [ref_window hn,ref_len]
  unfold phase
  split <;> omega

private theorem eps_phase {n : ℕ} (hn : 4 ≤ n) (E : PE) :
    eps n .SR E = if phase n E = 2*n then 1 else -1 := by
  unfold eps
  rw [ref_window hn]
  change (if (2-wrep n E-↑(plen n E) - _) % (2*(n:ℤ)) = 0 then (1:ℤ) else -1) = _
  by_cases h : phase n E = 2*n
  · simp [h]
  · have nz : (-(n:ℤ)) % (2*n) ≠ 0 := by
      intro hz
      have dvd : (2*(n:ℤ)) ∣ n := by simpa using (Int.dvd_of_emod_eq_zero hz)
      have := Int.le_of_dvd (show (0:ℤ)<n by omega) dvd
      omega
    simp [h,nz]

theorem sum_parity (l : List ℕ) (r : ℕ) (h : ∀ a ∈ l, a%2 = r) :
    l.sum % 2 = (l.length*r)%2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have eq := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have ha := h a List.mem_cons_self
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

private theorem rank_even {p b e} (row : IsVVRowE0 p b e) : L40MS.rk p b e % 2 = 0 := by
  have h₁ := sum_parity p 1 row.1
  have h₂ := sum_parity b 1 row.2.1
  have h₃ := sum_parity e 0 (fun a h => (row.2.2.1 a h).1)
  simp only [Nat.mul_one,Nat.mul_zero,Nat.zero_mod] at *
  obtain ⟨_,_,_,hp,hb,_⟩ := row
  unfold L40MS.rk
  omega

private theorem qverts_valid {p b e x} (h : x ∈ L40VVQ.qverts p b e) :
    L40VVQ.isVx p b e x = true := (Finset.mem_filter.mp h).2

private theorem face_single_valued {n : ℕ} (hn : 4 ≤ n) (hb : BIJ)
    {A : Finset (Vec n × Vec n)} (ha : IsFace n A) {a y z : Vec n}
    (hy : (a,y) ∈ A) (hz : (a,z) ∈ A) : y = z := by
  obtain ⟨f,hf,_,u,_,rfl⟩ := ha
  obtain ⟨E,he,ey⟩ := Finset.mem_image.mp hy
  obtain ⟨D,hd,ez⟩ := Finset.mem_image.mp hz
  obtain rfl : E = D := (hb n hn).2.1 (hf he) (hf hd)
    ((congrArg Prod.fst ey).trans (congrArg Prod.fst ez).symm)
  exact (congrArg Prod.snd ey).symm.trans (congrArg Prod.snd ez)

private theorem mod_pos (n x : ℕ) : (x : ℤ) ≡ (↑(x%n) : ℤ) [ZMOD (n:ℤ)] := by
  simp [Int.ModEq]

private theorem f_window {n L : ℕ} (hn : 4 ≤ n) (hL : 2 ≤ L ∧ L+1 ≤ n) (he : L%2=0) :
    wrep n (.P ((n+1-L/2)%n) L) = (n:ℤ)+1-L/2 := by
  apply rep_of_bounds hn
  · change _ ≡ (↑((n+1-L/2)%n) : ℤ) [ZMOD _]
    convert mod_pos n (n+1-L/2) using 1 <;> omega
  all_goals simp only [plen]; omega

private theorem t_window {n L : ℕ} (hn : 4 ≤ n) (hL : 2 ≤ L ∧ L+1 ≤ n)
    (he : (n-L)%2=0) :
    wrep n (.P ((2*n+1-(n+L)/2)%n) L) = 1+((n:ℤ)-L)/2 := by
  apply rep_of_bounds hn
  · have eq : (2*n+1-(n+L)/2 : ℕ) = n + (1+(n-L)/2) := by omega
    change _ ≡ (↑((2*n+1-(n+L)/2)%n) : ℤ) [ZMOD _]
    rw [eq,Nat.add_mod_left]
    convert mod_pos n (1+(n-L)/2) using 1 <;> omega
  all_goals simp only [plen]; omega

private theorem cap_window {n a L : ℕ} (hn : 4 ≤ n) (ha : a%2=0)
    (hL : 2 ≤ L) (hb : a+2*L ≤ n) :
    wrep n (.P ((1+a/2)%n) L) = 1+(a:ℤ)/2 := by
  apply rep_of_bounds hn
  · convert mod_pos n (1+a/2) using 1 <;> simp [ppos] <;> omega
  all_goals simp only [plen]; omega

private theorem d_window {n τ : ℕ} (hn : 4 ≤ n) (ht : τ ≤ n) (he : τ%2=0) (c : ℕ) :
    wrep n (.D ((1+τ/2)%n) c) = 1+(τ:ℤ)/2 := by
  apply rep_of_bounds hn
  · convert mod_pos n (1+τ/2) using 1 <;> simp [ppos] <;> omega
  all_goals simp only [plen]; omega

def canonical (n : ℕ) (E : PE) : Prop :=
  if isChord E then phase n E ≤ n ∨ phase n E = 2*n else n ≤ phase n E

private theorem canonical_ref {n : ℕ} (hn : 4 ≤ n) (even : n%2=0)
    {E : PE} (hE : E ∈ polyElems n) (h : canonical n E) (h' : canonical n (Ref n .SR E)) :
    Ref n .SR E = E := by
  have ch : isChord (Ref n .SR E) = isChord E := by cases E <;> rfl
  unfold canonical at h h'
  rw [ch,phase_ref hn] at h'
  have bounds := phase_bounds hn E
  have eq : phase n (Ref n .SR E) = phase n E := by
    rw [phase_ref hn]
    cases hc : isChord E <;> simp [hc] at h h' <;> split_ifs at * <;> omega
  simp only [phase,ref_len] at eq
  have hx : wrep n (Ref n .SR E) = wrep n E := by omega
  have hp : ppos E < n := by
    cases E with
    | P v L => exact (DNM1Aux.p_mem.mp hE).1
    | D v c => exact (DNM1Aux.d_mem.mp hE).1
  have bound (z : ℤ) : (z%(n:ℤ)).toNat < n := by
    have := Int.emod_lt_of_pos z (by omega : 0 < (n:ℤ)); omega
  have hp' : ppos (Ref n .SR E) < n := by cases E <;> exact bound _
  have he := DNM1Aux.same_pos hp' hp hx
  cases E with
  | P v L => exact congrArg (fun a => PE.P a L) he
  | D v c =>
    simpa [Ref,swapCol,even,ppos] using
      congrArg (fun a => PE.D a c) he

abbrev vertices (p b e : List ℕ) :=
  L40VVQ.VVx p.length b.length e.length (L40MS.rk p b e+1)

private def expectedPhase {p b e} : vertices p b e → ℤ
  | .N (.F _ _) => 2*(L40MS.rk p b e : ℤ)
  | .N (.T _ _) => L40MS.rk p b e
  | .N (.D A B _ _) => (L40MS.rk p b e : ℤ)+L40MS.tau p e A B
  | .C al I => (al.val : ℤ)+((L40VVQ.beta e al.val I - al.val)/2 : ℕ)

private theorem gen_position {p b e} (row : IsVVRowE0 p b e) {x : vertices p b e}
    (hx : x ∈ L40VVQ.qverts p b e) :
    (gen p b e x).1 ∈ polyElems (L40MS.rk p b e) ∧
      phase (L40MS.rk p b e) (gen p b e x).1 = expectedPhase x ∧
      canonical (L40MS.rk p b e) (gen p b e x).1 := by
  let n := L40MS.rk p b e
  have hn : 4 ≤ n := row.2.2.2.2.2
  have valid := qverts_valid hx
  cases x with
  | N v =>
    cases v with
    | F a d =>
      let L := L40MS.levF p e a d
      simp only [L40VVQ.isVx,L40VVQ.qv,Bool.and_eq_true,decide_eq_true_eq] at valid
      have par : L%2=0 := by dsimp only [L]; tauto
      have lo : 2 ≤ L := by dsimp only [L]; tauto
      have hi : L+1 ≤ n := by dsimp only [L,n]; tauto
      have ph : phase n (.P ((n+1-L/2)%n) L) = 2*n := by
        rw [phase,f_window hn ⟨lo,hi⟩ par]; simp only [plen]; omega
      exact ⟨DNM1Aux.p_mem.mpr ⟨Nat.mod_lt _ (by omega),lo,by omega⟩,ph,Or.inr ph⟩
    | T a d =>
      let L := L40MS.levT b e a d
      simp only [L40VVQ.isVx,L40VVQ.qv,Bool.and_eq_true,decide_eq_true_eq] at valid
      have par : (n-L)%2=0 := by dsimp only [n,L]; tauto
      have lo : 2 ≤ L := by dsimp only [L]; tauto
      have hi : L+1 ≤ n := by dsimp only [L,n]; tauto
      have ph : phase n (.P ((2*n+1-(n+L)/2)%n) L) = n := by
        rw [phase,t_window hn ⟨lo,hi⟩ par]; simp only [plen]; omega
      exact ⟨DNM1Aux.p_mem.mpr ⟨Nat.mod_lt _ (by omega),lo,by omega⟩,ph,Or.inl ph.le⟩
    | D a d u v =>
      let τ := L40MS.tau p e a d
      simp only [L40VVQ.isVx,L40VVQ.qv,Bool.and_eq_true,decide_eq_true_eq] at valid
      have hh : τ%2=0 ∧ τ ≤ n := by dsimp only [τ,n]; tauto
      let c := dcol (gen p b e (.N (.D a d u v))).1
      have hc : c < 2 := by dsimp [c,gen,dcol]; split <;> decide
      have ph : phase n (.D ((1+τ/2)%n) c) = (n:ℤ)+τ := by
        rw [phase,d_window hn hh.2 hh.1]; simp only [plen]; omega
      exact ⟨DNM1Aux.d_mem.mpr ⟨Nat.mod_lt _ (by omega),hc⟩,ph,by
        change (n:ℤ) ≤ phase n (.D _ c); rw [ph]; omega⟩
  | C al I =>
    let L := (L40VVQ.beta e al.val I - al.val)/2
    simp only [L40VVQ.isVx,L40VVQ.qv,Bool.and_eq_true,decide_eq_true_eq] at valid
    have ha : al.val%2=0 := by tauto
    have top : L40VVQ.beta e al.val I ≤ n := by dsimp only [n]; tauto
    have len : 2 ≤ L := by dsimp [L]; omega
    have bound : al.val+2*L ≤ n := by dsimp [L]; omega
    have ph : phase n (.P ((1+al.val/2)%n) L) = (al.val:ℤ)+L := by
      rw [phase,cap_window hn ha len bound]; simp only [plen]; omega
    exact ⟨DNM1Aux.p_mem.mpr ⟨Nat.mod_lt _ (by omega),len,by omega⟩,ph,
      Or.inl (by change phase n (.P ((1+al.val/2)%n) L) ≤ n; rw [ph]; omega)⟩

def kind {p b e} : vertices p b e → ℕ
  | .N (.F _ _) => 0
  | .N (.T _ _) => 1
  | .C _ _ => 2
  | .N (.D _ _ _ _) => 3

private def kindFrom (n : ℕ) (E : PE) : ℕ :=
  if isChord E then
    if phase n E = 2*n then 0 else if phase n E = n then 1 else 2
  else 3

private theorem gen_kind {p b e} (row : IsVVRowE0 p b e) {x : vertices p b e}
    (hx : x ∈ L40VVQ.qverts p b e) :
    kindFrom (L40MS.rk p b e) (gen p b e x).1 = kind x := by
  let n := L40MS.rk p b e
  have hn : 4 ≤ n := row.2.2.2.2.2
  have ph := (gen_position row hx).2.1
  unfold kindFrom
  rw [ph]
  cases x with
  | N v =>
    cases v with
    | F => simp [gen,isChord,expectedPhase,kind]
    | T =>
      change (if (n:ℤ) = 2*n then 0 else if (n:ℤ) = n then 1 else 2) = 1
      simp [show (n:ℤ) ≠ 2*n by omega]
    | D => rfl
  | C al I =>
    have valid := qverts_valid hx
    simp only [L40VVQ.isVx,L40VVQ.qv,Bool.and_eq_true,decide_eq_true_eq] at valid
    have bound : L40VVQ.beta e al.val I ≤ n := by dsimp only [n]; tauto
    have h : (al.val:ℤ) + ((L40VVQ.beta e al.val I-al.val)/2 : ℕ) < n := by omega
    let d : ℤ := (al.val:ℤ) + ((L40VVQ.beta e al.val I-al.val)/2 : ℕ)
    change d < n at h
    change (if d = 2*(n:ℤ) then 0 else if d = (n:ℤ) then 1 else 2) = 2
    split_ifs <;> omega

private theorem two_smul_inj {n} {u v : Vec n} (h : (2:ℤ) • u = (2:ℤ) • v) : u = v := by
  funext i
  have hh := congrFun h i
  simp only [Pi.smul_apply,smul_eq_mul] at hh
  omega

private theorem gen_inj {p b e} (row : IsVVRowE0 p b e) {w : SPerm (L40MS.rk p b e)}
    (hw : IsStd p b e w) {x y : vertices p b e}
    (hx : x ∈ L40VVQ.qverts p b e) (hy : y ∈ L40VVQ.qverts p b e)
    (h : gen p b e x = gen p b e y) : x = y := by
  have hk : kind x = kind y := (gen_kind row hx).symm.trans
    ((congrArg (fun z => kindFrom (L40MS.rk p b e) z.1) h).trans (gen_kind row hy))
  have he := congrArg Prod.fst h
  have hv := congrArg Prod.snd h
  have ph : expectedPhase x = expectedPhase y := (gen_position row hx).2.1.symm.trans
    ((congrArg (phase _) he).trans (gen_position row hy).2.1)
  cases x with
  | N u =>
    cases y with
    | C => cases u <;> simp [kind] at hk
    | N v =>
      cases u <;> cases v <;> simp [kind] at hk
      · obtain ⟨rfl,rfl⟩ := stab_inj row (two_smul_inj hv)
        rfl
      · obtain ⟨rfl,rfl⟩ := anti_inj row (two_smul_inj hv)
        rfl
      · obtain ⟨rfl,rfl,rfl,rfl⟩ := diam_label_inj row hw hv
        rfl
  | C a I =>
    rcases y with ⟨v⟩|⟨a',I'⟩
    · cases v <;> simp [kind] at hk
    obtain rfl := item_inj row (two_smul_inj hv)
    have len := congrArg (plen (L40MS.rk p b e)) he
    simp only [gen,plen] at len
    simp only [expectedPhase] at ph
    obtain rfl : a = a' := Fin.ext (by omega)
    rfl

private theorem inj_of_faces {p b e} (row : IsVVRowE0 p b e) (bij : BIJ) (pol : POLYS)
    {w : SPerm (L40MS.rk p b e)} (hw : IsStd p b e w)
    (faces : ∀ x ∈ L40VVQ.qverts p b e, IsFace (L40MS.rk p b e) (atomOf p b e w x)) :
    Set.InjOn (atomOf p b e w) ↑(L40VVQ.qverts p b e) := by
  intro x hx y hy eq
  let n := L40MS.rk p b e
  let E := (gen p b e x).1
  let D := (gen p b e y).1
  let z := (gen p b e x).2
  let t := (gen p b e y).2
  have hn : 4 ≤ n := row.2.2.2.2.2
  obtain ⟨hE,_,cE⟩ := gen_position row hx
  obtain ⟨hD,_,cD⟩ := gen_position row hy
  have pMem : (Theta n E,z) ∈ atomOf p b e w y := by rw [← eq]; exact Finset.mem_insert_self _ _
  have qMem : (Theta n D,t) ∈ atomOf p b e w y := Finset.mem_insert_self _ _
  have ED : E = D := by
    rcases Finset.mem_insert.mp pMem with a|a
    · exact (bij n hn).2.1 hE hD (congrArg Prod.fst a)
    · have v := congrArg Prod.fst (Finset.mem_singleton.mp a)
      change Theta n E = Fmap n .SR (Theta n D) at v
      obtain ⟨hm,eqF,_⟩ := (pol bij n hn).1 .SR D hD
      have er := (bij n hn).2.1 hE hm (v.trans eqF)
      exact er.trans (canonical_ref hn (rank_even row) hD cD (er ▸ cE))
  have vz : z = t := face_single_valued hn bij (faces y hy) (ED ▸ pMem) qMem
  exact gen_inj row hw hx hy (Prod.ext ED vz)

private theorem sp_scale {n} (w : SPerm n) (s : ℤ) (v : Vec n) :
    spAct w (s • v) = s • spAct w v := by
  funext i
  simp only [spAct,Pi.smul_apply,smul_eq_mul]
  ring

private theorem g_formula {n F w} (bij : BIJ) (pol : POLYS) (hn : 4 ≤ n) {E : PE}
    (hE : E ∈ polyElems n) (v : Vec n) :
    gAct n F w (Theta n E,v) = (Theta n (Ref n F E),eps n F E • spAct w v) := by
  obtain ⟨_,hf,hs⟩ := (pol bij n hn).1 F E hE
  simp [gAct,hf,hs]

private theorem nz_scale {n} (v : Vec n) (s : ℤ) (hs : s ≠ 0) : nz (s • v) = nz v := by
  simp [nz,Pi.smul_apply,smul_eq_mul,hs]

private theorem zero_count {n} (v : Vec n) :
    (Finset.univ.filter fun i => v i = 0).card + nz v = n := by
  simpa [nz] using count_parts Finset.univ (fun i => v i = 0)

private theorem ternary_stab {p b e} (A B) (i) : ternary (stabVec p b e A B i) := by
  obtain ⟨c,t,ht,rfl⟩ := coord_surj i
  rw [stab_coord]
  rcases c with i|i|i
  · rcases h : A i with _|(_|_) <;> simp [stableEntry,h,sgnO,ternary]
  · exact Or.inl rfl
  · rcases h : B i with _|(_|_) <;> simp [stableEntry,h,sgnO,ternary]

private theorem ternary_anti {p b e} (A B) (i) : ternary (antiVec p b e A B i) := by
  obtain ⟨c,t,ht,rfl⟩ := coord_surj i
  rw [anti_coord]
  rcases c with i|i|i
  · simp [halfEntry,ternary]
  · rcases h : A i with _|(_|_) <;> by_cases z : t%2=0 <;>
      simp [halfEntry,h,sgnO,ternary,wave,z]
  · rcases h : B i with _|(_|_) <;> by_cases z : t%2=0 <;>
      simp [halfEntry,h,sgnO,ternary,wave,z]

private theorem singleton_chord {n : ℕ} (hn : 4 ≤ n) {v L : ℕ} {y : Vec n}
    (hE : PE.P v L ∈ polyElems n) (hs : ∀ i, ternary (y i)) (hc : nz y = L-1) :
    IsFace n {(Theta n (.P v L),(2:ℤ) • y)} := by
  classical
  let E := PE.P v L
  let x := xtwo n E
  have short := DNM4AAux.short_of hE rfl
  obtain ⟨shape,count⟩ := DNM4AAux.frame_shape hn short rfl
  change nz x = L-1 at count
  let z := (2:ℤ) • y
  have count' : nz x = nz z := count.trans ((nz_scale y 2 (by decide)).trans hc).symm
  obtain ⟨π,hπ⟩ := DNM4AAux.matchFibers (fun i => decide (x i = 0)) (fun i => decide (z i = 0)) (by
    intro k
    cases k
    · simpa [nz] using count'
    · have h₁ := zero_count x
      have h₂ := zero_count z
      simp only [decide_eq_true_eq]; omega)
  let u : SPerm n := (π,fun j => decide (z j ≠ x (π.symm j)))
  have eq : z = spAct u x := by
    funext j
    have corr := hπ (π.symm j)
    simp only [Equiv.apply_symm_apply] at corr
    have hz : z j = 0 ∨ z j = 2 ∨ z j = -2 := by
      rcases hs j with h|h|h <;> simp [z,h]
    have hshape : x (π.symm j) = 0 ∨ x (π.symm j) = 2 ∨ x (π.symm j) = -2 := shape _
    rcases hshape with h|h|h <;> rcases hz with h'|h'|h' <;> simp_all [u,spAct]
  let f : Finset PE := {E}
  have hf (a) (ha : a ∈ f) : a = E := Finset.mem_singleton.mp ha
  let j : Fin n := ⟨n-1,by omega⟩
  have hj : x j = 0 := DNM4AAux.frame_zero hn short rfl
  obtain ⟨u',even,eq'⟩ := DNM4AAux.parity (f := f) (v := xtwo n) (y := fun _ => z) j
    (fun a h => (hf a h).symm ▸ hj) u (fun a h => (hf a h).symm ▸ eq)
  refine ⟨f,fun a ha => (hf a ha).symm ▸ hE,?_,u',even,?_⟩
  · intro a ha d hd ne
    exact (ne ((hf a ha).trans (hf d hd).symm)).elim
  · simpa [f,sigma,E,z] using eq' E (Finset.mem_singleton_self E)

private theorem diam_entries {p b e} (row : IsVVRowE0 p b e)
    {w : SPerm (L40MS.rk p b e)} (hw : IsStd p b e w)
    {A : Fin p.length → Option Bool} {B D : Fin e.length → Option Bool} {C : Fin b.length → Option Bool}
    (ha : ∀ i, (A i).isSome = true) (hc : ∀ i, (C i).isSome = true)
    (hbd : ∀ i, (B i).isSome ≠ (D i).isSome) :
    let z := stabVec p b e A B + antiVec p b e C D
    full z ∧ spAct w (spAct w z) = z ∧ countEq z (spAct w z) = L40MS.tau p e A B := by
  let P := stabVec p b e A B
  let Q := antiVec p b e C D
  have part (j) : (P j = 0 ↔ Q j ≠ 0) := by
    obtain ⟨c,t,ht,rfl⟩ := coord_surj j
    dsimp only [P,Q]
    rw [stab_coord,anti_coord]
    have wv : wave t ≠ 0 := by unfold wave; split <;> decide
    rcases c with i|i|i
    · have hh := ha i
      cases h : A i <;> simp_all [stableEntry,halfEntry,sgn_zero]
    · have hh := hc i
      cases h : C i <;> simp_all [stableEntry,halfEntry,sgn_zero]
    · have hh := hbd i
      cases h : B i <;> cases k : D i <;> simp_all [stableEntry,halfEntry,sgn_zero]
  have act : spAct w (P+Q) = P+(-Q) := by rw [sp_add,act_stab hw,act_anti row hw]
  refine ⟨?_,?_,?_⟩
  · intro i
    have hs : ternary (P i) := ternary_stab _ _ _
    have ht : ternary (Q i) := ternary_anti _ _ _
    have h := part i
    change P i + Q i = 1 ∨ P i + Q i = -1
    unfold ternary at *; omega
  · change spAct w (spAct w (P+Q)) = P+Q
    rw [act,sp_add,sp_neg,act_stab hw,act_anti row hw,neg_neg]
  · change countEq (P+Q) (spAct w (P+Q)) = _
    rw [act,← show nz P = L40MS.tau p e A B from nz_stab A B]
    unfold countEq nz
    congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Pi.add_apply,Pi.neg_apply]
    have := part i; omega

private theorem diam_parity_distinct {n : ℕ} (hn : 4 ≤ n) (v : ℕ) :
    nneg (xtwo n (.D v 1)) % 2 ≠ nneg (xtwo n (.D v 0)) % 2 := by
  classical
  let last : Fin n := ⟨n-1,by omega⟩
  let u : SPerm n := (Equiv.refl _,fun i => decide (i=last))
  have eq : spAct u (xtwo n (.D v 0)) = xtwo n (.D v 1) := by
    funext i
    obtain ⟨r,rfl⟩ := (DNM4BAux.idxPerm hn).surjective i
    change (if decide (DNM4BAux.idx hn r = last) then (-1:ℤ) else 1) *
      xtwo n (.D v 0) (DNM4BAux.idx hn r) = xtwo n (.D v 1) (DNM4BAux.idx hn r)
    rw [DNM4BAux.diameter_coord hn,DNM4BAux.diameter_coord hn]
    by_cases h : r.val=n-1
    · have idx : DNM4BAux.idx hn r = last := Fin.ext (by simp [DNM4BAux.idx,DNM4BAux.index,h,last])
      simp [h,idx,DNM4BAux.signAt,DNM1Aux.colorSign] <;> split <;> decide
    · have small := DNM4BAux.index_small hn (r := r.val) (by omega)
      have ne : DNM4BAux.idx hn r ≠ last := fun he => by
        have e := congrArg Fin.val he
        change DNM4BAux.index n r = n-1 at e
        omega
      simp [h,ne,DNM4BAux.signAt]
  intro same
  have even := (DNM4BAux.parity_iff u _ (DNM4BAux.diameter_full hn v 0)).mp (eq ▸ same)
  have one : (Finset.univ.filter fun i => u.2 i = true) = {last} := by ext; simp [u]
  unfold IsEven at even
  simp [one] at even

private theorem chosen_colour {n : ℕ} (hn : 4 ≤ n) (v : ℕ) (z : Vec n) :
    let c := if nneg z % 2 = nneg (xtwo n (.D v 0)) % 2 then 0 else 1
    nneg z % 2 = nneg (xtwo n (.D v c)) % 2 := by
  dsimp only
  split
  · assumption
  · have := diam_parity_distinct hn v; omega

private theorem colour_rec {n : ℕ} (hn : 4 ≤ n) (v c : ℕ) (hc : c<2) (z : Vec n)
    (par : nneg z % 2 = nneg (xtwo n (.D v c)) % 2) :
    (if nneg z % 2 = nneg (xtwo n (.D v 0)) % 2 then 0 else 1) = c := by
  interval_cases c
  · simp [par]
  · simp [par,diam_parity_distinct hn v]

private theorem eps_square (n : ℕ) (E : PE) : eps n .SR E * eps n .SR E = 1 := by
  unfold eps; split <;> decide

private theorem eps_ref {n : ℕ} (hn : 4 ≤ n) (E : PE) :
    eps n .SR (Ref n .SR E) = eps n .SR E := by
  rw [eps_phase hn,eps_phase hn,phase_ref hn]
  have h := phase_bounds hn E
  split_ifs <;> omega

private theorem ref_twice {n : ℕ} (hn : 4 ≤ n) (even : n%2=0) {E : PE}
    (he : E ∈ polyElems n) : Ref n .SR (Ref n .SR E) = E := by
  have hp (z : ℤ) : (z % (n:ℤ)).toNat < n := by
    have := Int.emod_lt_of_pos z (by omega : 0 < (n:ℤ)); omega
  have bound (D : PE) : ppos (Ref n .SR D) < n := by cases D <;> exact hp _
  have here : ppos E < n := by
    cases E with
    | P v L => exact (DNM1Aux.p_mem.mp he).1
    | D v c => exact (DNM1Aux.d_mem.mp he).1
  have hw : wrep n (Ref n .SR (Ref n .SR E)) = wrep n E := by
    rw [ref_window hn (Ref n .SR E),ref_len,ref_window hn E,phase_ref hn]
    have := phase_bounds hn E
    split_ifs <;> omega
  have eq := DNM1Aux.same_pos (bound (Ref n .SR E)) here hw
  cases E with
  | P v L => exact congrArg (fun a => PE.P a L) eq
  | D v c =>
    simpa [Ref,swapCol,even,ppos] using congrArg (fun a => PE.D a c) eq

private theorem diam_frame_count {n v c : ℕ} (hn : 4 ≤ n) (even : n%2=0)
    (he : PE.D v c ∈ polyElems n) (orient : n ≤ phase n (.D v c)) :
    let E := PE.D v c
    countEq (xtwo n E) (eps n .SR E • xtwo n (Ref n .SR E)) =
      (phase n E - n).toNat := by
  classical
  let E := PE.D v c
  let v' := ((2-(v:ℤ)) % n).toNat
  have ref : Ref n .SR E = .D v' c := by simp [E,Ref,cen,swapCol,even,v'] <;> rfl
  have lim := phase_bounds hn E
  change countEq (xtwo n E) (eps n .SR E • xtwo n (Ref n .SR E)) = _
  by_cases endpoint : phase n E = 2*n
  · have c₁ : canonical n E := by change (n:ℤ) ≤ phase n E; omega
    have c₂ : canonical n (Ref n .SR E) := by
      change (n:ℤ) ≤ phase n (Ref n .SR E)
      rw [phase_ref hn,if_pos endpoint]; omega
    rw [canonical_ref hn even he c₁ c₂,eps_phase hn,if_pos endpoint,one_smul]
    change countEq (xtwo n E) (xtwo n E) = (phase n E - n).toNat
    simp [countEq,endpoint] <;> omega
  have wx := ref_window hn E
  rw [if_neg endpoint,ref] at wx
  have h₁ := DNM4BAux.drep hn v c
  have h₂ := DNM4BAux.drep hn v' c
  have phaseE : phase n E = 2*wrep n (.D v c)+n-2 := rfl
  change wrep n (.D v' c) = 2-wrep n (.D v c)-(n:ℤ)+n at wx
  have order : DNM4BAux.delta n v' ≤ DNM4BAux.delta n v := by
    change (n:ℤ) ≤ phase n E at orient
    rw [phaseE] at orient; omega
  have hd := DNM4BAux.delta_lt hn v
  have len : DNM4BAux.delta n v - DNM4BAux.delta n v' = (phase n E - n).toNat := by
    rw [phaseE]; omega
  rw [← len,eps_phase hn,if_neg endpoint,ref,
    ← Nat.card_Ico (DNM4BAux.delta n v') (DNM4BAux.delta n v)]
  unfold countEq
  symm
  apply Finset.card_bij
    (fun r hr => DNM4BAux.idx hn ⟨r,lt_trans (Finset.mem_Ico.mp hr).2 hd⟩)
  · intro r hr
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hr
    simp only [E,Finset.mem_filter,Finset.mem_univ,true_and,Pi.smul_apply,smul_eq_mul,
      DNM4BAux.diameter_coord hn,hi,if_true,if_neg (not_lt.mpr lo)]
    ring
  · intro a ha b hb h
    exact congrArg Fin.val ((DNM4BAux.idxPerm hn).injective h)
  · intro j hj
    obtain ⟨r,rfl⟩ := (DNM4BAux.idxPerm hn).surjective j
    have eq := (Finset.mem_filter.mp hj).2
    change xtwo n (.D v c) (DNM4BAux.idx hn r) =
      (-1:ℤ)*xtwo n (.D v' c) (DNM4BAux.idx hn r) at eq
    have nonzero := DNM4BAux.diameter_full hn v c (DNM4BAux.idx hn r)
    rw [DNM4BAux.diameter_coord hn,DNM4BAux.diameter_coord hn] at eq
    rw [DNM4BAux.diameter_coord hn] at nonzero
    refine ⟨r.val,Finset.mem_Ico.mpr ?_,rfl⟩
    split_ifs at eq nonzero <;> simp only [one_mul,neg_one_mul,neg_neg] at eq nonzero <;> omega

private theorem pair_subset {α : Type*} [DecidableEq α] {a b : α} {s : Finset α}
    (ha : a ∈ s) (hb : b ∈ s) : ({a,b} : Finset α) ⊆ s := by
  intro q hq
  simp only [Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl|rfl
  · exact ha
  · exact hb

private theorem closed_of_fixed {n F w} {A : Finset (Vec n × Vec n)}
    (h : gImg n F w A = A) {p} (hp : p ∈ A) : gAct n F w p ∈ A := by
  rw [← h]
  exact Finset.mem_image_of_mem _ hp

private theorem pair_atom {n F w} (cpf : ∀ A, A ∈ cpfC n ↔ IsFace n A)
    (p : Vec n × Vec n) (hsq : gAct n F w (gAct n F w p) = p)
    (hface : IsFace n {p,gAct n F w p}) : {p,gAct n F w p} ∈ gAtoms n F w := by
  classical
  let g := gAct n F w
  change {p,g p} ∈ (cpfC n).filter _
  refine Finset.mem_filter.mpr ⟨(cpf _).mpr hface,⟨p,by simp⟩,?_,?_⟩
  · simpa [gImg,g,hsq] using (Finset.pair_comm (g p) p)
  · intro t _ sub nonempty fixed
    apply Finset.Subset.antisymm sub
    obtain ⟨q,hq⟩ := nonempty
    have qm := sub hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at qm
    have hp : p ∈ t := by
      rcases qm with rfl|rfl
      · exact hq
      · simpa only [g,hsq] using closed_of_fixed fixed hq
    exact pair_subset hp (closed_of_fixed fixed hp)

private theorem fixed_cut {n : ℕ} (hn : 4 ≤ n) (even : n%2=0) (bij : BIJ) (pol : POLYS)
    (tr : TRANSDIM) {w : SPerm n} (hw : IsEven w) {v L : ℕ} (hE : PE.P v L ∈ polyElems n)
    (z : Vec n) (shape : ∀ i, ternary (z i)) (card : nz z = L-1)
    (h : (phase n (.P v L) = 2*n ∧ spAct w z = z) ∨
          (phase n (.P v L) = n ∧ spAct w z = -z)) :
    let p := (Theta n (.P v L),(2:ℤ) • z)
    ({p,gAct n .SR w p} : Finset _) ∈ gAtoms n .SR w := by
  let E := PE.P v L
  have fixed : Ref n .SR E = E := by
    apply canonical_ref hn even hE
    · change phase n E ≤ n ∨ phase n E = 2*n
      rcases h with h|h
      · exact Or.inr h.1
      · exact Or.inl h.1.le
    · change phase n (Ref n .SR E) ≤ n ∨ phase n (Ref n .SR E) = 2*n
      rw [phase_ref hn]
      rcases h with h|h <;> have hh := h.1 <;> dsimp only [E] <;> split_ifs <;> omega
  let p := (Theta n E,(2:ℤ) • z)
  have pt : gAct n .SR w p = p := by
    change gAct n .SR w (Theta n E,_) = _
    rw [g_formula bij pol hn hE,sp_scale,eps_phase hn,fixed]
    rcases h with ⟨hh,hz⟩|⟨hh,hz⟩
    · simp [p,E,hh,hz]
    · have ne : phase n (.P v L) ≠ 2*n := by omega
      simp [p,E,ne,hz]
  apply pair_atom (tr bij pol n hn .SR w hw).1 p (by simp only [pt])
  rw [pt]
  simpa [p,E] using singleton_chord hn hE shape card

private theorem f_mem {p b e} (row : IsVVRowE0 p b e) (bij : BIJ) (pol : POLYS)
    (tr : TRANSDIM) {w : SPerm (L40MS.rk p b e)} (hw : IsStd p b e w) (A B)
    (hx : L40VVQ.VVx.N (.F A B) ∈ L40VVQ.qverts p b e) :
    atomOf p b e w (.N (.F A B)) ∈ gAtoms (L40MS.rk p b e) .SR w := by
  obtain ⟨hE,ph,_⟩ := gen_position row hx
  exact fixed_cut row.2.2.2.2.2 (rank_even row) bij pol tr (std_even row hw) hE _
    (ternary_stab A B) (by simpa [L40MS.levF] using (nz_stab (b := b) A B))
    (Or.inl ⟨ph,act_stab hw A B⟩)

private theorem t_mem {p b e} (row : IsVVRowE0 p b e) (bij : BIJ) (pol : POLYS)
    (tr : TRANSDIM) {w : SPerm (L40MS.rk p b e)} (hw : IsStd p b e w) (A B)
    (hx : L40VVQ.VVx.N (.T A B) ∈ L40VVQ.qverts p b e) :
    atomOf p b e w (.N (.T A B)) ∈ gAtoms (L40MS.rk p b e) .SR w := by
  obtain ⟨hE,ph,_⟩ := gen_position row hx
  exact fixed_cut row.2.2.2.2.2 (rank_even row) bij pol tr (std_even row hw) hE _
    (ternary_anti A B) (by simpa [L40MS.levT] using (nz_anti (p := p) A B))
    (Or.inr ⟨ph,act_anti row hw A B⟩)

theorem act_square {n : ℕ} (hn : 4 ≤ n) (even : n%2=0) (bij : BIJ) (pol : POLYS)
    {w : SPerm n} {E : PE} (he : E ∈ polyElems n) {z : Vec n} (sq : spAct w (spAct w z) = z) :
    gAct n .SR w (gAct n .SR w (Theta n E,z)) = (Theta n E,z) := by
  rw [g_formula bij pol hn he,g_formula bij pol hn ((pol bij n hn).1 .SR E he).1,
    sp_scale,sq,eps_ref hn,ref_twice hn even he,smul_smul,eps_square,one_smul]

private theorem transported_atom {n : ℕ} (hn : 4 ≤ n) (even : n%2=0) (bij : BIJ) (pol : POLYS)
    (tr : TRANSDIM) {w : SPerm n} (weven : IsEven w)
    {E : PE} (he : E ∈ polyElems n) {z : Vec n} (sq : spAct w (spAct w z) = z)
    (hc : IsCompat n {E,Ref n .SR E}) {u : SPerm n} (ueven : IsEven u)
    (hy : z = spAct u (xtwo n E)) (hy' : spAct w z = spAct u (eps n .SR E • xtwo n (Ref n .SR E))) :
    let p := (Theta n E,z)
    ({p,gAct n .SR w p} : Finset _) ∈ gAtoms n .SR w := by
  apply pair_atom (tr bij pol n hn .SR w weven).1 _ (act_square hn even bij pol he sq)
  let R := Ref n .SR E
  have hr := ((pol bij n hn).1 .SR E he).1
  refine ⟨{E,R},pair_subset he hr,hc,u,ueven,?_⟩
  rw [g_formula bij pol hn he,hy',sp_scale,smul_smul,eps_square,one_smul,hy]
  simp [sigma,R]

private theorem diam_mem {p b e} (row : IsVVRowE0 p b e) (bij : BIJ) (pol : POLYS) (fz : FZD)
    (tr : TRANSDIM) {w : SPerm (L40MS.rk p b e)} (hw : IsStd p b e w) (A B C D)
    (hx : L40VVQ.VVx.N (.D A B C D) ∈ L40VVQ.qverts p b e) :
    atomOf p b e w (.N (.D A B C D)) ∈ gAtoms (L40MS.rk p b e) .SR w := by
  let n := L40MS.rk p b e
  have hn : 4 ≤ n := row.2.2.2.2.2
  have even : n%2 = 0 := rank_even row
  let z := stabVec p b e A B + antiVec p b e C D
  let v := (1+L40MS.tau p e A B/2)%n
  let c := if nneg z%2 = nneg (xtwo n (.D v 0))%2 then 0 else 1
  let E := PE.D v c
  let v' := ((2-(v:ℤ))%n).toNat
  have ref : Ref n .SR E = .D v' c := by simp [E,v',Ref,cen,swapCol,even] <;> rfl
  obtain ⟨he,ph,_⟩ := gen_position row hx
  change E ∈ polyElems n at he
  change phase n E = (n:ℤ)+L40MS.tau p e A B at ph
  have valid := qverts_valid hx
  simp only [L40VVQ.isVx,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨hz,hsq,hs⟩ := diam_entries row hw (A := A) (B := B) (C := C) (D := D)
    (by tauto) (by tauto) (by tauto)
  have hx₁ : full (xtwo n E) := DNM4BAux.diameter_full hn v c
  have hx₂ : full (eps n .SR E • xtwo n (Ref n .SR E)) := by
    intro i
    have hh := DNM4BAux.diameter_full hn v' c i
    rw [eps_phase hn,ref,Pi.smul_apply,smul_eq_mul]
    split <;> rcases hh with h|h <;> simp [h]
  have size := diam_frame_count hn even he (by rw [ph]; omega)
  change countEq (xtwo n E) _ = (phase n E - n).toNat at size
  rw [ph] at size
  obtain ⟨u,ueven,hy,hy'⟩ := diam_transport hx₁ hx₂ hz (full_act w hz)
    (size.trans (by simpa using hs.symm)) (chosen_colour hn v z)
  apply transported_atom hn even bij pol tr (std_even row hw) he hsq _ ueven hy hy'
  rw [ref]
  intro a ha d hd ne
  have hr : PE.D v' c ∈ polyElems n := ref ▸ ((pol bij n hn).1 .SR E he).1
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hd
  rcases ha with rfl|rfl <;> rcases hd with rfl|rfl <;> try contradiction
  · apply (fz n hn _ he _ hr ne).mpr
    simp [E,polyCompat] at ne ⊢
    exact ne
  · apply (fz n hn _ hr _ he ne).mpr
    simp [E,polyCompat] at ne ⊢
    exact ne

private theorem chord_sub_eq {n v v' L : ℕ} (hn : 4 ≤ n)
    (he : PE.P v L ∈ polyElems n) (hd : PE.P v' L ∈ polyElems n) (s t : Bool)
    (hsub : far n (.P v' L) t ⊆ far n (.P v L) s) : v = v' ∧ s=t := by
  let E := PE.P v L
  let D := PE.P v' L
  have bx := (DNM4AAux.boxes hn (DNM4AAux.short_of he rfl) (DNM4AAux.short_of hd rfl) s t).1.mp hsub
  have eq : DNM4AAux.sideStart n E s = DNM4AAux.aligned n E D s t := by
    change DNM4AAux.sideStart n E s ≤ DNM4AAux.aligned n E D s t ∧
      DNM4AAux.aligned n E D s t+(L:ℤ) ≤ DNM4AAux.sideStart n E s+L at bx
    omega
  have modEq := congrArg (fun x : ℤ => x % n) eq
  have mm : (v:ℤ)%n = (v':ℤ)%n := by
    cases s <;> simpa [DNM4AAux.aligned,DNM4AAux.sideStart,Int.add_emod,DNM1Aux.rep_mod,E,D,ppos]
      using modEq
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (DNM1Aux.p_mem.mp he).1),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (DNM1Aux.p_mem.mp hd).1)] at mm
  obtain rfl : v = v' := by exact_mod_cast mm
  refine ⟨rfl,?_⟩
  cases s <;> cases t <;> simp_all [DNM4AAux.aligned,DNM4AAux.sideStart,DNM4AAux.off,
    DNM4AAux.offset,E,D] <;> omega

private theorem chord_disjoint {n v v' L} (hn : 4 ≤ n) (fz : FZD)
    (he : PE.P v L ∈ polyElems n) (hd : PE.P v' L ∈ polyElems n)
    (hc : IsCompat n {PE.P v L,PE.P v' L}) (ne : v ≠ v') (s t) :
    Disjoint (far n (.P v' L) t) (far n (.P v L) s) := by
  let E := PE.P v L
  let D := PE.P v' L
  have sub : ({E,D} : Finset _) ⊆ polyElems n :=
    pair_subset he hd
  have ch (a) (ha : a ∈ ({E,D} : Finset _)) : isChord a = true := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl <;> rfl
  rcases DNM4AAux.laminar fz hn sub ch hc (E := E) (F := D) (by simp) (by simp) s t with h|h|h
  · exact (ne (chord_sub_eq hn he hd s t h).1).elim
  · exact (ne (chord_sub_eq hn hd he t s h).1.symm).elim
  · exact h

private theorem emod' (a b : ℤ) : Int.emod a b = a%b := rfl

private theorem red_double (a n : ℤ) : (a%(2*n))%n = a%n := by
  have h : a%(2*n) ≡ a [ZMOD 2*n] := by simp [Int.ModEq]
  exact Int.modEq_iff_dvd.mpr ((show n ∣ 2*n from ⟨2,by ring⟩).trans (Int.modEq_iff_dvd.mp h))

private theorem no_cross {n v w L : ℕ} (hn : 4 ≤ n) (short : 2 ≤ L ∧ L+1 ≤ n)
    (x y : ℤ) (hx : x ≡ (v:ℤ) [ZMOD (n:ℤ)]) (hy : y ≡ (w:ℤ) [ZMOD (n:ℤ)])
    (gap : (L:ℤ) ≤ y-x ∧ y-x ≤ n-L) : polyCompat n (.P v L) (.P w L) = true := by
  have small : (y-x) % n = y-x := Int.emod_eq_of_lt (by omega) (by omega)
  have test (a b : ℤ) (ha : a ≡ (v:ℤ) [ZMOD (n:ℤ)]) (hb : b ≡ (w:ℤ) [ZMOD (n:ℤ)]) :
      cross n (a,a+L) (b,b+L) = false := by
    have base : (b-a)%(n:ℤ) = y-x := calc
      _ = (y-x)%n := (hb.sub ha).trans (hy.sub hx).symm
      _ = _ := small
    have bound (z : ℤ) (h : L ≤ z%(n:ℤ)) : (L:ℤ) ≤ z%(2*(n:ℤ)) := by
      have nn := Int.emod_nonneg z (show (2*(n:ℤ)) ≠ 0 by omega)
      have big := Int.emod_lt_of_pos z (show 0 < 2*(n:ℤ) by omega)
      have mod' := red_double z (n:ℤ)
      by_contra! hh
      rw [Int.emod_eq_of_lt nn (by omega : z%(2*(n:ℤ)) < n)] at mod'
      omega
    have bd := bound (b-a) (by rw [base]; omega)
    have modL : (L:ℤ)%(2*(n:ℤ)) = L := Int.emod_eq_of_lt (by omega) (by omega)
    have bin : inArc n a (a+L) b = false := by
      simp [inArc,emod',modL,not_lt.mpr bd]
    have mid : (b+L-a)%(n:ℤ) = (y-x+L)%n := by
      calc
        _ = ((b-a)%n+L)%n := by rw [show b+L-a=b-a+L by ring]; simp
        _ = _ := by rw [base]
    by_cases endpt : y-x+L = n
    · have zero : (b+L-a)%(n:ℤ)=0 := by rw [mid,endpt,Int.emod_self]
      have no : inArc n a (a+L) (b+L) = false := by
        have nn := Int.emod_nonneg (b+L-a) (show (2*(n:ℤ))≠0 by omega)
        have modulo := (red_double (b+L-a) (n:ℤ)).trans zero
        by_cases near : (b+L-a)%(2*(n:ℤ)) < L
        · rw [Int.emod_eq_of_lt nn (by omega : (b+L-a)%(2*(n:ℤ)) < n)] at modulo
          simp [inArc,emod',modulo]
        · simp [inArc,emod',modL,near]
      simp [cross,bin,no]
    · rw [Int.emod_eq_of_lt (by omega) (by omega : y-x+L < n)] at mid
      have bd' := bound (b+L-a) (by rw [mid]; omega)
      have no : inArc n a (a+L) (b+L) = false := by
        simp [inArc,emod',modL,not_lt.mpr bd']
      simp [cross,bin,no]
  simp only [polyCompat,chords,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,
    Bool.not_eq_true']
  exact ⟨⟨test _ _ (Int.ModEq.refl _) (Int.ModEq.refl _),test _ _ (Int.ModEq.refl _) (by simp [Int.ModEq])⟩,
    test _ _ (by simp [Int.ModEq]) (Int.ModEq.refl _),test _ _ (by simp [Int.ModEq]) (by simp [Int.ModEq])⟩

private theorem chord_pair_face {n v v' L} (hn : 4 ≤ n) (bij : BIJ) (pol : POLYS) (fz : FZD)
    (he : PE.P v L ∈ polyElems n) (hd : PE.P v' L ∈ polyElems n) (ne : v ≠ v')
    (hc : IsCompat n {PE.P v L,PE.P v' L}) {z z' : Vec n} (hs : ∀ i, ternary (z i))
    (hs' : ∀ i, ternary (z' i)) (hnz : nz z = L-1) (hnz' : nz z' = L-1)
    (dis : ∀ i, z i = 0 ∨ z' i = 0) :
    IsFace n {(Theta n (.P v L),(2:ℤ) • z),(Theta n (.P v' L),(2:ℤ) • z')} := by
  classical
  let E := PE.P v L
  let D := PE.P v' L
  let f : Finset PE := {E,D}
  let Y (a : PE) := if a=E then z else z'
  let y (a : PE) := (2:ℤ) • Y a
  have dne : D ≠ E := by simp [E,D,Ne.symm ne]
  have yE : Y E = z := if_pos rfl
  have yD : Y D = z' := if_neg dne
  have casesF {a} (ha : a ∈ f) : a = E ∨ a = D := by simpa [f] using ha
  have sub : f ⊆ polyElems n := pair_subset he hd
  have ch (a) (ha : a ∈ f) : isChord a = true := by rcases casesF ha with rfl|rfl <;> rfl
  have mem (a) (ha : a ∈ f) : a = .P (ppos a) L := by rcases casesF ha with rfl|rfl <;> rfl
  have vert (a) (ha : a ∈ f) : (∀ i, ternary (Y a i)) ∧ nz (Y a) = L-1 := by
    rcases casesF ha with rfl|rfl
    · simpa only [yE] using And.intro hs hnz
    · simpa only [yD] using And.intro hs' hnz'
  have eq : cfg n f y = {(Theta n E,(2:ℤ) • z),(Theta n D,(2:ℤ) • z')} := by
    simp [cfg,f,y,yE,yD]
  rw [← eq]
  apply (unitProof_VECC bij pol fz n hn f sub ch hc y).mpr
  constructor
  · intro a ha
    obtain ⟨s,k⟩ := vert a ha
    refine ⟨fun i => ?_,?_⟩
    · rcases s i with h|h|h <;> simp [y,h]
    · have hL : plen n a = L := by rcases casesF ha with rfl|rfl <;> rfl
      rw [hL]; exact (nz_scale _ _ (by decide : (2:ℤ)≠0)).trans k
  · intro a ha b hb s t
    have ha' := sub ha
    have hb' := sub hb
    obtain ⟨v₀,rfl⟩ : ∃ v₀, a = .P v₀ L := ⟨_,mem _ ha⟩
    obtain ⟨v₁,rfl⟩ : ∃ v₁, b = .P v₁ L := ⟨_,mem _ hb⟩
    constructor
    · intro inc
      obtain ⟨rfl,rfl⟩ := chord_sub_eq hn ha' hb' s t inc
      exact fun _ _ => rfl
    · intro ds i hi
      by_cases same : v₀ = v₁
      · subst v₁
        have diff : s ≠ t := by
          rintro rfl
          have hL := (DNM1Aux.p_mem.mp ha').2.1
          have nonempty : (far n (.P v₀ L) s).Nonempty := by
            exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_range.mpr
              (by change 0 < L; omega : 0 < plen n (.P v₀ L)))⟩
          obtain ⟨edge,mem⟩ := nonempty
          exact Finset.disjoint_left.mp ds mem mem
        cases s <;> cases t <;> simp only [Bool.false_eq_true,ite_false,ite_true,
          lab,one_mul,neg_one_mul] at hi ⊢ <;> first | contradiction | omega
      · have disj : Y (.P v₀ L) i=0 ∨ Y (.P v₁ L) i=0 := by
          have a := casesF ha
          have b := casesF hb
          simp only [E,D,PE.P.injEq,and_true] at a b
          rcases a with a|a <;> rcases b with b|b <;> rw [a,b] <;> first
            | exact (same (a.trans b.symm)).elim
            | change Y E i = 0 ∨ Y D i = 0; rw [yE,yD]; exact dis i
            | change Y D i = 0 ∨ Y E i = 0; rw [yD,yE]; exact (dis i).symm
        rcases disj with h|h
        · cases s <;> cases t <;>
            simp only [y,lab,Pi.smul_apply,smul_eq_mul,Bool.false_eq_true,ite_false,ite_true,
              one_mul,neg_one_mul] at hi ⊢ <;> rw [h] <;> omega
        · cases t <;> simp [y,lab,h,Pi.smul_apply] at hi

private theorem nz_act {n} (w : SPerm n) (z : Vec n) : nz (spAct w z) = nz z := by
  unfold nz
  apply Finset.card_bij (fun i _ => w.1.symm i)
  · intro i hi
    cases h : w.2 i <;> simpa [spAct,h] using hi
  · exact fun _ _ _ _ h => w.1.symm.injective h
  · intro i hi
    refine ⟨w.1 i,?_,w.1.symm_apply_apply _⟩
    cases h : w.2 (w.1 i) <;> simpa [spAct,h] using hi

theorem cap_mem {p b e} (row : IsVVRowE0 p b e) (bij : BIJ) (pol : POLYS) (fz : FZD)
    (tr : TRANSDIM) {w : SPerm (L40MS.rk p b e)} (hw : IsStd p b e w) (al I)
    (hx : L40VVQ.VVx.C al I ∈ L40VVQ.qverts p b e) :
    atomOf p b e w (.C al I) ∈ gAtoms (L40MS.rk p b e) .SR w := by
  let n := L40MS.rk p b e
  let L := (L40VVQ.beta e al.val I - al.val)/2
  let v := (1+al.val/2)%n
  let E := PE.P v L
  let v' := ((2-(v:ℤ)-L)%n).toNat
  let z := itemVec p b e I
  let y := (2:ℤ) • z
  have hn : 4 ≤ n := row.2.2.2.2.2
  have ref : Ref n .SR E = PE.P v' L := rfl
  obtain ⟨he,ph,_⟩ := gen_position row hx
  change E ∈ polyElems n at he
  change phase n E = (al.val:ℤ)+L at ph
  have hr := ((pol bij n hn).1 .SR E he).1
  have valid := qverts_valid hx
  simp only [L40VVQ.isVx,L40VVQ.qv,Bool.and_eq_true,decide_eq_true_eq] at valid
  have endb : L40VVQ.beta e al.val I ≤ n := by dsimp only [n]; tauto
  have bounds : 2 ≤ L ∧ al.val+2*L ≤ n := by dsimp [L]; omega
  have small : phase n E < n := by omega
  have rw' := ref_window hn E
  rw [if_neg (by omega : phase n E ≠ 2*n)] at rw'
  have hLen : plen n E = L := rfl
  have phaseDef : phase n E = 2*wrep n E+L-2 := rfl
  rw [hLen] at rw'
  have gap : (L:ℤ) ≤ wrep n (Ref n .SR E)-wrep n E ∧
      wrep n (Ref n .SR E)-wrep n E ≤ n-L := by omega
  have ne : v ≠ v' := by
    intro h
    have id : E = Ref n .SR E := congrArg (fun x => PE.P x L) h
    rw [← id] at gap; omega
  have hm : wrep n E ≡ (v:ℤ) [ZMOD (n:ℤ)] := DNM1Aux.rep_mod n E
  have hm' : wrep n (Ref n .SR E) ≡ (v':ℤ) [ZMOD (n:ℤ)] := DNM1Aux.rep_mod n (Ref n .SR E)
  have hc : IsCompat n {E,Ref n .SR E} := by
    intro a ha d hd ne'
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha hd
    rcases ha with rfl|rfl <;> rcases hd with rfl|rfl <;> try contradiction
    · exact (fz n hn _ he _ hr ne').mpr (no_cross hn ⟨bounds.1,by omega⟩ _ _ hm hm' gap)
    · apply (fz n hn _ hr _ he ne').mpr
      apply no_cross hn ⟨bounds.1,by omega⟩ (wrep n (Ref n .SR E)) (wrep n E+n) hm'
        (by simpa [Int.ModEq] using hm)
      omega
  have shape (i) : ternary (z i) := by
    obtain ⟨c,t,ht,rfl⟩ := coord_surj i
    dsimp [z]; rw [item_coord]
    rcases c with i|i|i
    · exact Or.inl rfl
    · exact Or.inl rfl
    · rcases h : I i with _|⟨(_|_),(_|_)⟩ <;> by_cases par : t%2=0 <;>
        simp [capEntry,itemEntry,ternary,h,par]
  have sq : spAct w (spAct w y) = y := by
    change spAct w (spAct w ((2:ℤ) • itemVec p b e I)) = _
    rw [sp_scale,sp_scale,act2_item row hw]
  apply pair_atom (tr bij pol n hn .SR w (std_even row hw)).1 (Theta n E,y)
    (act_square hn (rank_even row) bij pol he sq)
  rw [g_formula bij pol hn he,eps_phase hn,if_neg (by omega : phase n E ≠ 2*n),neg_one_smul]
  change IsFace n {(Theta n E,(2:ℤ) • z),(Theta n (Ref n .SR E),-spAct w ((2:ℤ) • z))}
  rw [sp_scale,← smul_neg]
  have mass := nz_item row I
  have sz : nz z = L-1 := by dsimp [z,L,L40VVQ.beta]; omega
  refine chord_pair_face hn bij pol fz he hr ne hc shape ?_ sz ?_ ?_
  · intro i
    rcases shape (w.1.symm i) with h|h|h <;> cases f : w.2 i <;> simp [ternary,spAct,f,h]
  · simpa [nz,Pi.neg_apply] using (nz_act w z).trans sz
  · intro i
    simpa only [Pi.neg_apply,neg_eq_zero] using item_disjoint row hw I i

private theorem orbit_of_atom {n : ℕ} (hn : 4 ≤ n) (bij : BIJ) (pol : POLYS)
    (tr : TRANSDIM) {F : Fold} {w : SPerm n} (hw : IsEven w)
    {A : Finset (Vec n × Vec n)} (hA : A ∈ gAtoms n F w) {p} (hp : p ∈ A) :
    A = {p,gAct n F w p} ∧ gAct n F w (gAct n F w p) = p := by
  classical
  obtain ⟨cpf,t1,t2,d1,d2⟩ := tr bij pol n hn F w hw
  obtain ⟨ha,_,fixed,minimal⟩ := Finset.mem_filter.mp hA
  obtain ⟨f,hf,hc,u,hu,rfl⟩ := (cpf _).mp ha
  let v (E : PE) := (Theta n E, fvec n u E)
  have transport (E : PE) (he : E ∈ f) :
      Ref n F E ∈ f ∧ gAct n F w (v E) = v (Ref n F E) := by
    have hv : v E ∈ sigma n f u := Finset.mem_image_of_mem _ he
    obtain ⟨D,hd,eq⟩ := Finset.mem_image.mp (closed_of_fixed fixed hv)
    have base := (t1 E (hf he) u false).1
    have hD : D = Ref n F E := (bij n hn).2.1 (hf hd) ((pol bij n hn).1 F E (hf he)).1
      ((congrArg Prod.fst eq).trans base)
    subst D
    exact ⟨hd,eq.symm⟩
  obtain ⟨E,he,rfl⟩ := Finset.mem_image.mp hp
  let g := gAct n F w
  have sq : g (g (v E)) = v E := by
    dsimp only [g]
    rw [(transport E he).2,(transport _ (transport E he).1).2,(d2 f hf hc u hu fixed).1 E he]
  refine ⟨?_,sq⟩
  let B : Finset (Vec n × Vec n) := {v E,g (v E)}
  have sub : B ⊆ sigma n f u :=
    pair_subset hp (closed_of_fixed fixed hp)
  have hb := (d1 _ ((cpf _).mp ha) fixed B).mpr ⟨sub,by
    intro q hq
    simp only [B,Finset.mem_insert,Finset.mem_singleton] at hq ⊢
    rcases hq with rfl|rfl
    · exact Or.inr rfl
    · exact Or.inl sq⟩
  exact (minimal B ((cpf _).mpr hb.1) sub ⟨v E,by simp [B]⟩ hb.2.2).symm

private theorem canon_either {n : ℕ} (hn : 4 ≤ n) (E : PE) :
    canonical n E ∨ canonical n (Ref n .SR E) := by
  have ch : isChord (Ref n .SR E) = isChord E := by cases E <;> rfl
  unfold canonical
  rw [ch,phase_ref hn]
  have h := phase_bounds hn E
  cases h' : isChord E <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> split_ifs <;> omega

private theorem sp_square_of_point {n} (bij : BIJ) (pol : POLYS) (hn : 4 ≤ n)
    {w : SPerm n} {E : PE} (he : E ∈ polyElems n) {y : Vec n}
    (h : gAct n .SR w (gAct n .SR w (Theta n E,y)) = (Theta n E,y)) : spAct w (spAct w y) = y := by
  rw [g_formula bij pol hn he,g_formula bij pol hn ((pol bij n hn).1 .SR E he).1,
    sp_scale,eps_ref hn,smul_smul,eps_square,one_smul] at h
  exact congrArg Prod.snd h

private theorem atom_data {n : ℕ} (hn : 4 ≤ n) (bij : BIJ) (pol : POLYS) (tr : TRANSDIM)
    {w : SPerm n} (hw : IsEven w) {A : Finset (Vec n × Vec n)} (ha : A ∈ gAtoms n .SR w) :
    ∃ (E : PE) (u : SPerm n), E ∈ polyElems n ∧ IsEven u ∧ canonical n E ∧
      IsCompat n {E,Ref n .SR E} ∧
      (let z := fvec n u E
       A = {(Theta n E,z),gAct n .SR w (Theta n E,z)} ∧ spAct w (spAct w z) = z ∧
        spAct w z = spAct u (eps n .SR E • xtwo n (Ref n .SR E))) := by
  obtain ⟨cpf,_,t2,_,_⟩ := tr bij pol n hn .SR w hw
  obtain ⟨hcpf,nonempty,fixed,_⟩ := Finset.mem_filter.mp ha
  obtain ⟨f,hf,hc,u,hu,fa⟩ := (cpf _).mp hcpf
  have eq := fa ▸ fixed
  have trans := (t2 f hf hc u hu).mp eq
  have refCl (E) (he : E ∈ f) : Ref n .SR E ∈ f := trans.1 ▸ Finset.mem_image_of_mem _ he
  obtain ⟨q,hq⟩ := nonempty
  obtain ⟨D,hd,_⟩ := Finset.mem_image.mp (fa ▸ hq)
  obtain ⟨E,he,can⟩ : ∃ E ∈ f, canonical n E := by
    rcases canon_either hn D with h|h
    · exact ⟨D,hd,h⟩
    · exact ⟨_,refCl D hd,h⟩
  have two : ({E,Ref n .SR E} : Finset _) ⊆ f := pair_subset he (refCl _ he)
  refine ⟨E,u,hf he,hu,can,fun a h d k => hc a (two h) d (two k),?_⟩
  let z := fvec n u E
  let R := Ref n .SR E
  have mem (D) (h : D ∈ f) : (Theta n D,fvec n u D) ∈ A := fa.symm ▸ Finset.mem_image_of_mem _ h
  obtain ⟨orbit,sq⟩ := orbit_of_atom hn bij pol tr hw ha (mem _ he)
  refine ⟨orbit,sp_square_of_point bij pol hn (hf he) sq,?_⟩
  have moved := closed_of_fixed fixed (mem _ he)
  rw [g_formula bij pol hn (hf he)] at moved
  have y := face_single_valued hn bij ((cpf _).mp hcpf) moved (mem _ (refCl E he))
  have e := congrArg (fun z' : Vec n => eps n .SR E • z') y
  simpa only [sp_scale,smul_smul,eps_square,one_smul,fvec] using e

theorem realize {p b e} {w : SPerm (L40MS.rk p b e)} {A} {E : PE} {z : Vec (L40MS.rk p b e)}
    (ha : A = {(Theta _ E,z),gAct _ .SR w (Theta _ E,z)}) (x : vertices p b e)
    (hx : L40VVQ.isVx p b e x = true) (eq : gen p b e x = (E,z)) :
    ∃ x ∈ L40VVQ.qverts p b e, atomOf p b e w x = A := by
  refine ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,?_⟩
  simp [atomOf,eq,ha]

private theorem diam_onto {p b e} (row : IsVVRowE0 p b e) {w : SPerm (L40MS.rk p b e)}
    (hw : IsStd p b e w) {v c} {u : SPerm (L40MS.rk p b e)} (hu : IsEven u)
    (he : PE.D v c ∈ polyElems (L40MS.rk p b e)) (can : canonical (L40MS.rk p b e) (.D v c))
    (A : Finset _) (data : let n := L40MS.rk p b e
        let E := PE.D v c
        let z := fvec n u E
        A = {(Theta n E,z),gAct n .SR w (Theta n E,z)} ∧ spAct w (spAct w z) = z ∧
          spAct w z = spAct u (eps n .SR E • xtwo n (Ref n .SR E))) :
    ∃ x ∈ L40VVQ.qverts p b e, atomOf p b e w x = A := by
  let n := L40MS.rk p b e
  let E := PE.D v c
  let z := fvec n u E
  have hn : 4 ≤ n := row.2.2.2.2.2
  have orient : n ≤ phase n E := can
  have lim := phase_bounds hn E
  obtain ⟨orbit,sq,act⟩ := data
  have shape : full z := full_act u (DNM4BAux.diameter_full hn v c)
  obtain ⟨P,B,C,D,hP,hC,hBD,eq,card⟩ := diam_decompose row hw sq shape
  let τ := L40MS.tau p e P B
  have geom := diam_frame_count hn (rank_even row) he orient
  have tt : τ = (phase n E-n).toNat := by
    calc
      τ = countEq z (spAct w z) := card.symm
      _ = countEq (xtwo n E) (eps n .SR E • xtwo n (Ref n .SR E)) := by
        change countEq (fvec n u E) (spAct w (fvec n u E)) = _
        rw [act]
        exact countEq_act u _ _
      _ = _ := geom
  have phaseE : phase n E = 2*wrep n E+n-2 := rfl
  have bounds : τ%2=0 ∧ τ ≤ n := by omega
  have vn : (1+τ/2)%n = v := by
    apply DNM1Aux.same_pos (E := .D ((1+τ/2)%n) c) (F := E)
      (Nat.mod_lt _ (by omega)) (DNM1Aux.d_mem.mp he).1
    rw [d_window hn bounds.2 bounds.1]
    omega
  have par := (DNM4BAux.parity_iff u _ (DNM4BAux.diameter_full hn v c)).mpr hu
  have col := colour_rec hn v c (DNM1Aux.d_mem.mp he).2 z par
  apply realize orbit (.N (.D P B C D))
  · simp only [L40VVQ.isVx,L40VVQ.qv,Bool.and_eq_true,decide_eq_true_eq]
    change τ%2=0 ∧ τ ≤ n at bounds
    dsimp only [τ,n] at bounds
    tauto
  · change (.D ((1+τ/2)%n) _,_) = (E,z)
    rw [vn,← eq]
    exact Prod.ext (congrArg (PE.D v) col) rfl

private theorem chord_onto {p b e} (row : IsVVRowE0 p b e) (bij : BIJ) (pol : POLYS) (fz : FZD)
    {w : SPerm (L40MS.rk p b e)} (hw : IsStd p b e w) {v L}
    {u : SPerm (L40MS.rk p b e)} (he : PE.P v L ∈ polyElems (L40MS.rk p b e))
    (can : canonical (L40MS.rk p b e) (.P v L))
    (hc : IsCompat (L40MS.rk p b e) {.P v L,Ref (L40MS.rk p b e) .SR (.P v L)})
    (A : Finset _) (data : let n := L40MS.rk p b e
        let E := PE.P v L
        let z := fvec n u E
        A = {(Theta n E,z),gAct n .SR w (Theta n E,z)} ∧ spAct w (spAct w z) = z ∧
          spAct w z = spAct u (eps n .SR E • xtwo n (Ref n .SR E))) :
    ∃ x ∈ L40VVQ.qverts p b e, atomOf p b e w x = A := by
  let n := L40MS.rk p b e
  let E := PE.P v L
  let R := Ref n .SR E
  let v' := ((2-(v:ℤ)-L)%n).toNat
  let z := spAct u (usum n E)
  let z' := spAct u (usum n R)
  let d := phase n E
  have hn : 4 ≤ n := row.2.2.2.2.2
  have even : n%2=0 := rank_even row
  have hE : E ∈ polyElems n := he
  have hR : R ∈ polyElems n := ((pol bij n hn).1 .SR E he).1
  have hpos := DNM1Aux.p_mem.mp he
  have bd : 2 ≤ L ∧ L+1 ≤ n := ⟨hpos.2.1,by omega⟩
  have fy : fvec n u E = (2:ℤ) • z := sp_scale u 2 _
  have r : fvec n u R = (2:ℤ) • z' := sp_scale u 2 _
  have ph : d = 2*wrep n E+L-2 := rfl
  have bound := phase_bounds hn E
  change 1 ≤ d ∧ d ≤ 2*n at bound
  obtain ⟨orbit,sq,act⟩ := data
  have orbit' : A = {(Theta n E,(2:ℤ) • z),gAct n .SR w (Theta n E,(2:ℤ) • z)} := fy ▸ orbit
  have sq' : spAct w (spAct w z) = z := by
    apply two_smul_inj
    change spAct w (spAct w (fvec n u E)) = fvec n u E at sq
    rwa [fy,sp_scale,sp_scale] at sq
  have tr : spAct w z = eps n .SR E • z' := by
    apply two_smul_inj
    change spAct w (fvec n u E) = spAct u (eps n .SR E • xtwo n R) at act
    rw [sp_scale u,← show fvec n u R = spAct u (xtwo n R) from rfl,r,fy,sp_scale] at act
    simpa only [smul_comm (eps n .SR E) (2:ℤ)] using act
  let f : Finset PE := {E,R}
  have sub : f ⊆ polyElems n := pair_subset hE hR
  have chord (a) (h : a ∈ f) : isChord a = true := by
    rcases Finset.mem_insert.mp h with rfl|h
    · rfl
    obtain rfl := Finset.mem_singleton.mp h
    rfl
  have good := DNM4AAux.transport (f := f) (v := xtwo n) (y := fvec n u) u (fun _ _ => rfl)
    (fun a ha => DNM4AAux.frame_shape hn (DNM4AAux.short_of (sub ha) (chord a ha)) (chord a ha))
    (DNM4AAux.frame_L2 hn sub chord)
  have ent := good.1 E (Finset.mem_insert_self _ _)
  rw [fy] at ent
  have sh (i) : ternary (z i) := by
    have hh := ent.1 i
    simp only [Pi.smul_apply,smul_eq_mul] at hh
    unfold ternary; omega
  have mass : nz z = L-1 := (nz_scale z 2 (by decide)).symm.trans ent.2
  have fix (tag : d=2*n ∨ d=n) : R = E := by
    apply canonical_ref hn even hE can
    change phase n (Ref n .SR E) ≤ n ∨ phase n (Ref n .SR E) = 2*n
    rw [phase_ref hn]
    change (if d=2*n then 2*(n:ℤ) else 2*n-d) ≤ n ∨ (if d=2*n then 2*(n:ℤ) else 2*n-d) = 2*n
    split_ifs <;> omega
  by_cases F : d=2*n
  · have same : z' = z := congrArg (fun a => spAct u (usum n a)) (fix (Or.inl F))
    have hF : phase n E = 2*n := F
    have wz : spAct w z = z := by simpa only [eps_phase hn,if_pos hF,same,one_smul] using tr
    obtain ⟨a,k,zEq⟩ := read_stable row hw wz sh
    have sz := nz_stab (b := b) a k
    rw [← zEq] at sz
    have len : L40MS.levF p e a k = L := by unfold L40MS.levF; omega
    have parity : L%2=0 := by omega
    have posEq : (n+1-L/2)%n = v := by
      apply DNM1Aux.same_pos (E := .P ((n+1-L/2)%n) L) (F := E) (Nat.mod_lt _ (by omega)) hpos.1
      rw [f_window hn bd parity]; omega
    apply realize orbit' (.N (.F a k))
    · simp only [L40VVQ.isVx,L40VVQ.qv,Bool.and_eq_true,decide_eq_true_eq,len]
      change ((L%2=0 ∧ L≤n) ∧ 2≤L) ∧ L+1≤n
      omega
    · change (PE.P ((n+1-L40MS.levF p e a k/2)%n) (L40MS.levF p e a k),
          (2:ℤ) • stabVec p b e a k) = (E,(2:ℤ) • z)
      rw [len,posEq,← zEq]
  have nF : phase n E ≠ 2*n := F
  by_cases T : d=n
  · have same : z' = z := congrArg (fun a => spAct u (usum n a)) (fix (Or.inr T))
    have wz : spAct w z = -z := by simpa only [eps_phase hn,if_neg nF,same,neg_one_smul] using tr
    obtain ⟨a,k,zEq⟩ := read_half row hw wz sh
    have sz := nz_anti (p := p) a k
    rw [← zEq] at sz
    have len : L40MS.levT b e a k = L := by unfold L40MS.levT; omega
    have parity : (n-L)%2=0 := by omega
    have posEq : (2*n+1-(n+L)/2)%n = v := by
      apply DNM1Aux.same_pos (E := .P ((2*n+1-(n+L)/2)%n) L) (F := E)
        (Nat.mod_lt _ (by omega)) hpos.1
      rw [t_window hn bd parity]; omega
    apply realize orbit' (.N (.T a k))
    · simp only [L40VVQ.isVx,L40VVQ.qv,Bool.and_eq_true,decide_eq_true_eq,len]
      change (((n-L)%2=0 ∧ n-L≤n) ∧ 2≤L) ∧ L+1≤n
      omega
    · change (PE.P ((2*n+1-(n+L40MS.levT b e a k)/2)%n) (L40MS.levT b e a k),
          (2:ℤ) • antiVec p b e a k) = (E,(2:ℤ) • z)
      rw [len,posEq,← zEq]
  have dc : d < n := by change d ≤ n ∨ d = 2*n at can; omega
  have mwin : wrep n R = 2-wrep n E-L+n := by
    change wrep n (Ref n .SR E) = _
    rw [ref_window hn E,if_neg nF,show plen n E = L from rfl]
  have ne : v ≠ v' := by
    intro eq
    have eq' : E = R := congrArg (fun a => PE.P a L) eq
    rw [← eq'] at mwin; omega
  have dis (s t : Bool) : Disjoint (far n R t) (far n E s) :=
    chord_disjoint hn fz hE hR hc ne s t
  have dgap (t : Bool) := (DNM4AAux.boxes hn (DNM4AAux.short_of hE rfl)
    (DNM4AAux.short_of hR rfl) false t).2.1.mp (dis false t)
  have center : ¬ DNM4AAux.center n R ≤ DNM4AAux.center n E := by
    change ¬2*wrep n R+(L:ℤ) ≤ 2*wrep n E+L; omega
  have ge := dgap true
  have le := dgap false
  simp only [DNM4AAux.aligned,DNM4AAux.sideStart,DNM4AAux.off,DNM4AAux.offset,
    center,Bool.false_eq_true,ite_false,ite_true,zero_add,add_zero,zero_mul,neg_one_mul] at ge le
  change wrep n R + -(n:ℤ)+L ≤ wrep n E ∨ wrep n E+L ≤ wrep n R + -(n:ℤ) at ge
  change wrep n R+L ≤ wrep n E ∨ wrep n E+L ≤ wrep n R at le
  have gaps : (L:ℤ) ≤ d ∧ d+L ≤ n := by omega
  have disVec (i) : z i=0 ∨ spAct w z i=0 := by
    have a := (good.2 E (by simp [f]) R (by simp [f]) false false).2 (dis false false)
    have b' := (good.2 E (by simp [f]) R (by simp [f]) false true).2 (dis false true)
    have tr' : spAct w z = -z' := by simpa only [eps_phase hn,if_neg nF,neg_one_smul] using tr
    rw [tr',Pi.neg_apply,neg_eq_zero]
    by_contra! h
    rw [fy,r] at a b'
    have s := sh i
    have sr := (good.1 R (by simp [f])).1 i
    rw [r,Pi.smul_apply,smul_eq_mul] at sr
    have h₁ := a i
    have h₂ := b' i
    simp [lab,Pi.smul_apply] at h₁ h₂
    unfold ternary at s
    omega
  obtain ⟨I,eqI⟩ := read_cap row hw sq' sh disVec
  have count := nz_item row I
  rw [← eqI,mass] at count
  let al : Fin (n+1) := ⟨(d-L).toNat,by omega⟩
  have defAl : (al.val:ℤ) = d-L := Int.toNat_of_nonneg (by omega)
  have beta : L40VVQ.beta e al.val I = al.val+2*L := by unfold L40VVQ.beta; omega
  have boundAl : al.val+2*L ≤ n := by omega
  have parAl : al.val%2=0 := by omega
  have len : (L40VVQ.beta e al.val I-al.val)/2 = L := by rw [beta]; omega
  have posEq : (1+al.val/2)%n = v := by
    apply DNM1Aux.same_pos (E := .P ((1+al.val/2)%n) L) (F := E)
      (Nat.mod_lt _ (by omega)) hpos.1
    rw [cap_window hn parAl bd.1 boundAl]; omega
  apply realize orbit' (.C al I)
  · simp only [L40VVQ.isVx,L40VVQ.qv,Bool.and_eq_true,decide_eq_true_eq,beta]
    omega
  · change (PE.P ((1+al.val/2)%n) ((L40VVQ.beta e al.val I-al.val)/2),
        (2:ℤ) • itemVec p b e I) = (E,(2:ℤ) • z)
    rw [len,posEq,← eqI]

theorem onto {p b e} (row : IsVVRowE0 p b e) (bij : BIJ) (pol : POLYS) (fz : FZD)
    (tr : TRANSDIM) {w : SPerm (L40MS.rk p b e)} (hw : IsStd p b e w)
    (A) (hA : A ∈ gAtoms (L40MS.rk p b e) .SR w) :
    ∃ x ∈ L40VVQ.qverts p b e, atomOf p b e w x = A := by
  obtain ⟨E,u,he,hu,can,hc,data⟩ := atom_data row.2.2.2.2.2 bij pol tr (std_even row hw) hA
  cases E with
  | D v c => exact diam_onto row hw hu he can A data
  | P v L => exact chord_onto row bij pol fz hw he can hc A data

end DNM6AAux

theorem unitProof_ATOMS : DNM6A.ATOMS := by
  intro bij pol fz tr p b e row
  refine ⟨DNM6AAux.std_exists p b e,?_⟩
  intro w hw
  have even := DNM6AAux.std_even row hw
  refine ⟨even,?_⟩
  let n := L40MS.rk p b e
  suffices h :
      (∀ a d s t, L40VVQ.VVx.N (.D a d s t) ∈ L40VVQ.qverts p b e →
        DNM6A.atomOf p b e w (.N (.D a d s t)) ∈ DNM5.gAtoms n .SR w) ∧
      (∀ a I, L40VVQ.VVx.C a I ∈ L40VVQ.qverts p b e →
        DNM6A.atomOf p b e w (.C a I) ∈ DNM5.gAtoms n .SR w) ∧
      (∀ A ∈ DNM5.gAtoms n .SR w, ∃ x ∈ L40VVQ.qverts p b e, DNM6A.atomOf p b e w x = A) by
    have mem : ∀ x ∈ L40VVQ.qverts p b e, DNM6A.atomOf p b e w x ∈ DNM5.gAtoms n .SR w := by
      intro x hx
      cases x with
      | N v =>
        cases v with
        | F a d => exact DNM6AAux.f_mem row bij pol tr hw a d hx
        | T a d => exact DNM6AAux.t_mem row bij pol tr hw a d hx
        | D a d s t => exact h.1 a d s t hx
      | C a I => exact h.2.1 a I hx
    exact ⟨mem,DNM6AAux.inj_of_faces row bij pol hw (fun x hx =>
      ((tr bij pol n row.2.2.2.2.2 .SR w even).1 _).mp (Finset.mem_filter.mp (mem x hx)).1),h.2.2⟩
  exact ⟨fun a d s t hx => DNM6AAux.diam_mem row bij pol fz tr hw a d s t hx,
    fun a I hx => DNM6AAux.cap_mem row bij pol fz tr hw a I hx,DNM6AAux.onto row bij pol fz tr hw⟩
