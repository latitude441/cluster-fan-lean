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
public import Library.StepsL1l.M086

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace DNM7MSRAux

open DNM1 DNM2 DNM4A DNM4B DNM5 DNM7MS

theorem rank_odd {p b e : List ℕ} (hp : ∀ x ∈ p, x % 2 = 1)
    (hb : ∀ x ∈ b, x % 2 = 1) (he : ∀ x ∈ e, x % 2 = 0 ∧ 0 < x)
    (ha : p.length % 2 = 1) (hd : b.length % 2 = 0) :
    L40MS.rk p b e % 2 = 1 := by
  have h₁ := BASEMSAux.sum_parity p 1 hp
  have h₂ := BASEMSAux.sum_parity b 1 hb
  have h₃ := BASEMSAux.sum_parity e 0 (fun x hx => (he x hx).1)
  simp only [one_ne_zero, if_false, if_true] at h₁ h₂ h₃
  unfold L40MS.rk
  omega

private theorem take_sum_lt {L : List ℕ} (pos : ∀ x ∈ L, 0 < x)
    {i j : ℕ} (hij : i < j) (hj : j ≤ L.length) :
    (L.take i).sum < (L.take j).sum := by
  induction L generalizing i j with
  | nil => simp at hj; omega
  | cons a L ih =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [List.length_cons] at hj
      cases i with
      | zero =>
        have := pos a (by simp)
        simp only [List.take_zero, List.sum_nil, List.take_succ_cons, List.sum_cons]
        omega
      | succ i =>
        simp only [List.take_succ_cons, List.sum_cons, Nat.add_lt_add_iff_left]
        exact ih (fun x hx => pos x (by simp [hx])) (by omega) (by omega)

theorem stdRep_even (p b e : List ℕ) (hb : ∀ x ∈ b, x % 2 = 1)
    (hl : b.length % 2 = 0) : IsEven (stdRep p b e) := by
  classical
  have pos (x) (hx : x ∈ b) : 0 < x := by have := hb x hx; omega
  let start (i : Fin b.length) : Fin (L40MS.rk p b e) :=
    ⟨p.sum + (b.take i.val).sum, by
      have h := take_sum_lt pos i.isLt (Nat.le_refl b.length)
      simp at h
      unfold L40MS.rk
      omega⟩
  have inj : Function.Injective start := by
    intro i j h
    have eq := congrArg Fin.val h
    change p.sum + (b.take i.val).sum = p.sum + (b.take j.val).sum at eq
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with lt|eq'|gt
    · have := take_sum_lt pos lt j.isLt.le
      omega
    · exact eq'
    · have := take_sum_lt pos gt i.isLt.le
      omega
  have signs : (Finset.univ.filter fun j => (stdRep p b e).2 j = true) =
      Finset.univ.image start := by
    ext j
    simp only [stdRep, stdSign, Finset.mem_filter, Finset.mem_univ, true_and,
      decide_eq_true_eq, Finset.mem_image]
    constructor
    · rintro ⟨k,h⟩
      exact ⟨k, Fin.ext h.symm⟩
    · rintro ⟨k,h⟩
      exact ⟨k, congrArg Fin.val h.symm⟩
  unfold IsEven
  rw [signs, Finset.card_image_of_injective _ inj]
  simpa using hl

/-- Coordinates of a selected block in an arbitrary concatenation of blocks. -/
def blockAt (m : ℕ) (post : List ℕ) :
    (pre : List ℕ) → Fin m → Fin (pre ++ m :: post).sum
  | [], i => (finCongr List.sum_cons.symm) (finSumFinEquiv (Sum.inl i))
  | a :: pre, i => (finCongr List.sum_cons.symm)
      (finSumFinEquiv (Sum.inr (blockAt m post pre i)))

theorem blockAt_val (m : ℕ) (post pre : List ℕ) (i : Fin m) :
    (blockAt m post pre i).val = pre.sum + i.val := by
  induction pre with
  | nil => first | (rw [List.sum_nil, Nat.zero_add]; rfl) | rw [List.sum_nil, Nat.zero_add] | simp [blockAt]
  | cons a pre ih =>
    change a + (blockAt m post pre i).val = (a + pre.sum) + i.val
    rw [ih, Nat.add_assoc]

theorem blockPerm_at (m : ℕ) (post pre : List ℕ) (i : Fin m) :
    blockPerm (pre ++ m :: post) (blockAt m post pre i) =
      blockAt m post pre (finRotate m i) := by
  induction pre with
  | nil =>
    change ((finCongr _).permCongr (finSumFinEquiv.permCongr _))
      ((finCongr _) (finSumFinEquiv (Sum.inl i))) = _
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl]
    rfl
  | cons a pre ih =>
    simp only [List.cons_append, blockAt, blockPerm, Equiv.permCongr_apply,
      Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr, ih]

theorem blockPerm_val {L pre post : List ℕ} {m : ℕ} (splitL : L = pre ++ m :: post)
    (i : Fin m) (j : Fin L.sum) (hj : j.val = pre.sum + i.val) :
    (blockPerm L j).val = pre.sum + (finRotate m i).val := by
  subst L
  have e : j = blockAt m post pre i := Fin.ext (hj.trans (blockAt_val _ _ _ _).symm)
  rw [e,blockPerm_at,blockAt_val]

theorem stdPerm_val {p b e pre post : List ℕ} {m : ℕ}
    (splitL : rowLens p b e = pre ++ m :: post)
    (i : Fin m) (j : Fin (L40MS.rk p b e)) (hj : j.val = pre.sum + i.val) :
    (stdPerm p b e j).val = pre.sum + (finRotate m i).val := by
  unfold stdPerm
  rw [Equiv.permCongr_apply]
  apply blockPerm_val splitL i _ hj

private theorem split_at_key (L : List ℕ) (k : Fin L.length) :
    L.take k.val ++ L[k.val] :: L.drop (k.val+1) = L := by
  induction L with
  | nil => exact Fin.elim0 k
  | cons a L ih =>
    refine Fin.cases ?_ (fun j => ?_) k
    · rfl
    · simpa [List.take_succ_cons,List.drop_succ_cons] using congrArg (a :: ·) (ih j)

private theorem next_start (L : List ℕ) (k : Fin L.length) :
    (L.take (k.val+1)).sum = (L.take k.val).sum + L[k.val] := by
  induction L with
  | nil => exact Fin.elim0 k
  | cons a L ih =>
    refine Fin.cases ?_ (fun j => ?_) k
    · simp
    · simpa [List.take_succ_cons,List.sum_cons,Nat.add_assoc] using congrArg (a + ·) (ih j)

theorem start_mono (L : List ℕ) {s t : ℕ} (h : s ≤ t) :
    (L.take s).sum ≤ (L.take t).sum := by
  induction L generalizing s t with
  | nil => simp
  | cons a L ih =>
    cases s with
    | zero => simp
    | succ s =>
      cases t with
      | zero => omega
      | succ t => simpa using ih (by omega : s≤t)

private theorem block_bound (L : List ℕ) (k : Fin L.length) :
    (L.take k.val).sum + L[k.val] ≤ L.sum := by
  have h := start_mono L (s := k.val+1) (t := L.length) (by omega)
  simpa only [next_start L k,List.take_length] using h

private theorem index_unique (L : List ℕ) {s t : Fin L.length} (v : ℕ)
    (hs : (L.take s.val).sum ≤ v ∧ v < (L.take s.val).sum + L[s.val])
    (ht : (L.take t.val).sum ≤ v ∧ v < (L.take t.val).sum + L[t.val]) : s=t := by
  apply Fin.ext
  rcases lt_trichotomy s.val t.val with h|h|h
  · have z := start_mono L (s := s.val+1) (t := t.val) h
    rw [next_start L s] at z
    omega
  · exact h
  · have z := start_mono L (s := t.val+1) (t := s.val) h
    rw [next_start L t] at z
    omega

private theorem index_cover (L : List ℕ) (v : ℕ) (hv : v < L.sum) :
    ∃ k : Fin L.length, (L.take k.val).sum ≤ v ∧ v < (L.take k.val).sum + L[k.val] := by
  induction L generalizing v with
  | nil => simp at hv
  | cons a L ih =>
    by_cases lt : v<a
    · exact ⟨0,by simpa using lt⟩
    · simp only [List.sum_cons] at hv
      obtain ⟨k,lo,hi⟩ := ih (v-a) (by omega)
      refine ⟨k.succ,?_⟩
      simp only [Fin.val_succ,List.take_succ_cons,List.sum_cons,List.getElem_cons_succ]
      omega

inductive Cycle (p b e : List ℕ) where
  | po (k : Fin p.length)
  | no (k : Fin b.length)
  | pe (k : Fin e.length)
  deriving DecidableEq, Fintype

namespace Cycle

variable {p b e : List ℕ}

def len : Cycle p b e → ℕ
  | .po k => p[k.val]
  | .no k => b[k.val]
  | .pe k => e[k.val]

def base : Cycle p b e → ℕ
  | .po k => (p.take k.val).sum
  | .no k => p.sum + (b.take k.val).sum
  | .pe k => p.sum + b.sum + (e.take k.val).sum

def negative : Cycle p b e → Bool
  | .no _ => true
  | _ => false

theorem bound (c : Cycle p b e) : c.base + c.len ≤ L40MS.rk p b e := by
  cases c with
  | po k => have := block_bound p k; dsimp [base,len,L40MS.rk]; omega
  | no k => have := block_bound b k; dsimp [base,len,L40MS.rk]; omega
  | pe k => have := block_bound e k; dsimp [base,len,L40MS.rk]; omega

def coord (c : Cycle p b e) (i : Fin c.len) : Fin (L40MS.rk p b e) :=
  ⟨c.base+i.val,by have := c.bound; have := i.isLt; omega⟩

theorem rotate (c : Cycle p b e) (i : Fin c.len) :
    stdPerm p b e (c.coord i) = c.coord (finRotate _ i) := by
  have general (pre post : List ℕ) (hs : rowLens p b e = pre ++ c.len :: post)
      (hb : c.base = pre.sum) : stdPerm p b e (c.coord i) = c.coord (finRotate _ i) := by
    apply Fin.ext
    simpa only [coord,hb] using stdPerm_val hs i (c.coord i) (by simp only [coord,hb])
  cases c with
  | po k =>
    apply general (p.take k.val) (p.drop (k.val+1) ++ b ++ e) _ rfl
    simpa only [rowLens,len,List.append_assoc,List.cons_append] using
      congrArg (fun t : List ℕ => t ++ b ++ e) (split_at_key p k).symm
  | no k =>
    apply general (p ++ b.take k.val) (b.drop (k.val+1) ++ e) _ (by simp [base])
    simpa only [rowLens,len,List.append_assoc,List.cons_append] using
      congrArg (fun t : List ℕ => p ++ t ++ e) (split_at_key b k).symm
  | pe k =>
    apply general (p ++ b ++ e.take k.val) (e.drop (k.val+1)) _ (by simp [base,Nat.add_assoc])
    simpa only [rowLens,len,List.append_assoc] using
      congrArg (fun t : List ℕ => p ++ b ++ t) (split_at_key e k).symm

theorem cover (j : Fin (L40MS.rk p b e)) : ∃ c : Cycle p b e, ∃ i : Fin c.len, c.coord i = j := by
  have build (c : Cycle p b e) (h : c.base ≤ j.val ∧ j.val < c.base+c.len) :
      ∃ c : Cycle p b e, ∃ i : Fin c.len, c.coord i = j :=
    ⟨c,⟨j.val-c.base,by omega⟩,Fin.ext (by dsimp [coord]; omega)⟩
  by_cases h : j.val < p.sum
  · obtain ⟨k,hk⟩ := index_cover p _ h
    exact build (.po k) hk
  by_cases h' : j.val < p.sum+b.sum
  · obtain ⟨k,lo,hi⟩ := index_cover b (j.val-p.sum) (by omega)
    apply build (.no k)
    dsimp [base,len]; omega
  · have hj := j.isLt
    unfold L40MS.rk at hj
    obtain ⟨k,lo,hi⟩ := index_cover e (j.val-(p.sum+b.sum)) (by omega)
    apply build (.pe k)
    dsimp [base,len]; omega

theorem unique {c d : Cycle p b e} {i : Fin c.len} {j : Fin d.len}
    (eq : c.coord i = d.coord j) : c=d := by
  have h := congrArg Fin.val eq
  change c.base+i.val = d.base+j.val at h
  have hi := i.isLt
  have hj := j.isLt
  cases c with
  | po k =>
    have bound := block_bound p k
    cases d with
    | po l =>
      dsimp [base,len] at hi hj h
      exact congrArg Cycle.po (index_unique p ((p.take k.val).sum+i.val)
        (by constructor <;> omega) (by constructor <;> omega))
    | no l => dsimp [base,len] at hi hj h; omega
    | pe l => dsimp [base,len] at hi hj h; omega
  | no k =>
    have bound := block_bound b k
    cases d with
    | po l => have := block_bound p l; dsimp [base,len] at hi hj h; omega
    | no l =>
      dsimp [base,len] at hi hj h
      exact congrArg Cycle.no (index_unique b ((b.take k.val).sum+i.val)
        (by constructor <;> omega) (by constructor <;> omega))
    | pe l => dsimp [base,len] at hi hj h; omega
  | pe k =>
    cases d with
    | po l => have := block_bound p l; dsimp [base,len] at hi hj h; omega
    | no l => have := block_bound b l; dsimp [base,len] at hi hj h; omega
    | pe l =>
      dsimp [base,len] at hi hj h
      exact congrArg Cycle.pe (index_unique e ((e.take k.val).sum+i.val)
        (by constructor <;> omega) (by constructor <;> omega))

noncomputable def layout : ((c : Cycle p b e) × Fin c.len) ≃ Fin (L40MS.rk p b e) :=
  Equiv.ofBijective (fun z => z.1.coord z.2) (by
    constructor
    · rintro ⟨c,i⟩ ⟨d,j⟩ eq
      obtain rfl := unique eq
      have h := congrArg Fin.val eq
      change c.base+i.val=c.base+j.val at h
      have ij : i=j := Fin.ext (by omega)
      cases ij
      rfl
    · intro j
      obtain ⟨c,i,hi⟩ := cover j
      exact ⟨⟨c,i⟩,hi⟩)

theorem sign_coord (hb : ∀ x ∈ b, x % 2 = 1) (c : Cycle p b e) (i : Fin c.len) :
    stdSign p b e (c.coord i) = (c.negative && decide (i.val = 0)) := by
  have pos (k : Fin b.length) : 0 < b[k.val] := by have := hb b[k.val] (List.getElem_mem ..); omega
  cases c with
  | po k =>
    simp only [stdSign,coord,base,negative,Bool.false_and]
    apply decide_eq_false
    rintro ⟨t,ht⟩
    have := block_bound p k
    have hi : i.val < p[k.val] := i.isLt
    omega
  | pe k =>
    simp only [stdSign,coord,base,negative,Bool.false_and]
    apply decide_eq_false
    rintro ⟨t,ht⟩
    have := block_bound b t
    have := pos t
    omega
  | no k =>
    simp only [stdSign,coord,base,negative,Bool.true_and]
    congr 1
    apply propext
    constructor
    · rintro ⟨t,ht⟩
      have hi : i.val < b[k.val] := i.isLt
      have z := index_unique b (s := k) (t := t) ((b.take t.val).sum)
        (by constructor <;> omega) ⟨le_rfl,by have := pos t; omega⟩
      subst t
      omega
    · intro hi; exact ⟨k,by rw [hi,Nat.add_zero]⟩

theorem action_next (hb : ∀ x ∈ b, x % 2 = 1) (c : Cycle p b e) (i : Fin c.len)
    (v : Vec (L40MS.rk p b e)) :
    spAct (stdRep p b e) v (c.coord (finRotate _ i)) =
      (if c.negative && decide ((finRotate _ i).val = 0) then -1 else 1) * v (c.coord i) := by
  change (if stdSign p b e _ then -1 else 1) * v ((stdPerm p b e).symm _) = _
  rw [sign_coord hb,← rotate,Equiv.symm_apply_apply]

end Cycle

def flipZ (a : Bool) (x : ℤ) := if a then -x else x

def phase (a : Bool) (k : ℕ) (x : ℤ) := flipZ (a && decide (k % 2 = 1)) x

private theorem phase_succ (a : Bool) (k : ℕ) (x : ℤ) :
    phase a (k+1) x = flipZ a (phase a k x) := by
  cases a <;> by_cases h : k%2=1 <;> simp [phase,flipZ,h,show (k+1)%2=1 ↔ k%2≠1 by omega]

private theorem flip_flip (a : Bool) (x : ℤ) : flipZ a (flipZ a x) = x := by
  cases a <;> simp [flipZ]

def value : Option Bool → ℤ
  | none => 0
  | some false => -1
  | some true => 1

private theorem value_injective : Function.Injective value := by
  rintro (_|(_|_)) (_|(_|_)) h <;> simp_all [value]

def signed {n : ℕ} (x : Vec n) := ∀ j, x j = 0 ∨ x j = -1 ∨ x j = 1

def supported {p b e : List ℕ} (anti : Bool) : Cycle p b e → Bool
  | .po _ => !anti
  | .no _ => anti
  | .pe _ => true

def eigen {p b e : List ℕ} (anti : Bool) (x : Vec (L40MS.rk p b e)) : Prop :=
  ∀ j, spAct (stdRep p b e) x j = flipZ anti (x j)

def blockLabels (p b e : List ℕ) (anti : Bool) :=
  {l : Cycle p b e → Option Bool // ∀ c, supported anti c = false → l c = none}

noncomputable def readLabels {p b e : List ℕ} (anti : Bool) (l : blockLabels p b e anti)
    (j : Fin (L40MS.rk p b e)) : ℤ :=
  let z := (Cycle.layout (p := p) (b := b) (e := e)).symm j
  phase anti z.2.val (value (l.val z.1))

private theorem read_at {p b e : List ℕ} {anti : Bool} (l : blockLabels p b e anti)
    (c : Cycle p b e) (i : Fin c.len) :
    readLabels anti l (c.coord i) = phase anti i.val (value (l.val c)) := by
  change (fun z : (c : Cycle p b e) × Fin c.len => phase anti z.2.val (value (l.val z.1)))
      (Cycle.layout.symm (Cycle.layout ⟨c,i⟩)) = _
  rw [Equiv.symm_apply_apply]

private theorem local_eigen_iff (a neg : Bool) (m : ℕ) (x : Fin (m+1) → ℤ) :
    (∀ i, flipZ (neg && decide ((finRotate (m+1) i).val = 0)) (x i) =
      flipZ a (x (finRotate _ i))) ↔
    (∀ i, x i = phase a i.val (x 0)) ∧ (x 0 = 0 ∨ neg = (a && decide ((m+1)%2=1))) := by
  have step (k : ℕ) (hk : k<m) : finRotate (m+1) ⟨k,by omega⟩ = ⟨k+1,by omega⟩ := by
    first | apply finRotate_of_lt; exact hk | simp [finRotate_apply,Fin.ext_iff,Fin.val_add]; omega
  have last : finRotate (m+1) (Fin.last m) = 0 := by simp
  constructor
  · intro h
    have chain (k : ℕ) (hk : k<m+1) : x ⟨k,hk⟩ = phase a k (x 0) := by
      induction k with
      | zero => simp [phase,flipZ]
      | succ k ih =>
        have hh := h ⟨k,by omega⟩
        rw [step k (by omega)] at hh
        simp only [Nat.succ_ne_zero,decide_false,Bool.and_false] at hh
        rw [phase_succ,← ih (by omega)]
        exact (flip_flip a _).symm.trans (congrArg (flipZ a) hh.symm)
    refine ⟨fun i => chain i.val i.isLt,?_⟩
    have close := h (Fin.last m)
    rw [last] at close
    have z := chain m (by omega)
    change x (Fin.last m) = _ at z
    rw [z] at close
    cases a <;> cases neg <;> by_cases hm : m%2=1 <;>
      simp [phase,flipZ,hm,show (m+1)%2=1 ↔ m%2≠1 by omega] at close ⊢ <;> omega
  · rintro ⟨chain,wrap⟩ i
    by_cases h : i.val < m
    · rw [step i.val h,chain i,chain ⟨i.val+1,by omega⟩]
      cases a <;> simp [phase_succ,flipZ]
    · have eq : i=Fin.last m := Fin.ext (by have := i.isLt; change i.val=m; omega)
      rw [eq,last,chain (Fin.last m)]
      cases a <;> cases neg <;> by_cases hm : m%2=1 <;>
        simp [phase,flipZ,hm,show (m+1)%2=1 ↔ m%2≠1 by omega] at wrap ⊢ <;> omega

private theorem cycle_pos {p b e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1)
    (he : ∀ x ∈ e, x%2=0 ∧ 0<x) (c : Cycle p b e) : 0 < c.len := by
  cases c with
  | po k => have := hp p[k.val] (List.getElem_mem ..); dsimp [Cycle.len]; omega
  | no k => have := hb b[k.val] (List.getElem_mem ..); dsimp [Cycle.len]; omega
  | pe k => exact (he e[k.val] (List.getElem_mem ..)).2

private theorem supported_iff {p b e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1)
    (he : ∀ x ∈ e, x%2=0 ∧ 0<x) (anti : Bool) (c : Cycle p b e) :
    supported anti c = true ↔ c.negative = (anti && decide (c.len%2=1)) := by
  cases c with
  | po i => cases anti <;> simp [supported,Cycle.len,Cycle.negative,hp _ (List.getElem_mem ..)]
  | no i => cases anti <;> simp [supported,Cycle.len,Cycle.negative,hb _ (List.getElem_mem ..)]
  | pe i => cases anti <;> simp [supported,Cycle.len,Cycle.negative,(he _ (List.getElem_mem ..)).1]

private theorem per_cycle {p b e : List ℕ} (hb : ∀ x ∈ b, x%2=1)
    (anti : Bool) (x : Vec (L40MS.rk p b e)) : eigen anti x ↔
      ∀ (c : Cycle p b e) (i : Fin c.len),
        flipZ (c.negative && decide ((finRotate _ i).val=0)) (x (c.coord i)) =
          flipZ anti (x (c.coord (finRotate _ i))) := by
  have act (c : Cycle p b e) (i : Fin c.len) : spAct (stdRep p b e) x (c.coord (finRotate _ i)) =
      flipZ (c.negative && decide ((finRotate _ i).val=0)) (x (c.coord i)) := by
    rw [Cycle.action_next hb]
    cases (c.negative && decide ((finRotate _ i).val=0)) <;> simp [flipZ]
  constructor
  · intro h c i
    rw [← act]
    exact h _
  · intro h j
    obtain ⟨c,i,rfl⟩ := Cycle.cover j
    obtain ⟨k,rfl⟩ := (finRotate c.len).surjective i
    rw [act,h]

private theorem positive_local {m : ℕ} (hm : 0 < m) (a neg : Bool) (x : Fin m → ℤ) :
    (∀ i, flipZ (neg && decide ((finRotate m i).val=0)) (x i) = flipZ a (x (finRotate _ i))) ↔
    (∀ i, x i = phase a i.val (x ⟨0,hm⟩)) ∧
      (x ⟨0,hm⟩ = 0 ∨ neg = (a && decide (m%2=1))) := by
  cases m with
  | zero => omega
  | succ m => exact local_eigen_iff a neg m x

/-- The signed stable and antistable vectors have unique cycle labels, including
the zero label on every excluded cycle. -/
theorem signed_eigen_labels {p b e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1)
    (he : ∀ x ∈ e, x%2=0 ∧ 0<x) (anti : Bool) (x : Vec (L40MS.rk p b e)) :
    signed x ∧ eigen anti x ↔ ∃! l : blockLabels p b e anti, readLabels anti l = x := by
  let start (c : Cycle p b e) : Fin c.len := ⟨0,cycle_pos hp hb he c⟩
  let arg (c : Cycle p b e) := x (c.coord (start c))
  have at_zero (l : blockLabels p b e anti) (c : Cycle p b e) :
      readLabels anti l (c.coord (start c)) = value (l.val c) := by simp [read_at,start,phase,flipZ]
  constructor
  · rintro ⟨hs,hw⟩
    have chain (c : Cycle p b e) := (positive_local (cycle_pos hp hb he c) anti c.negative
      (fun i => x (c.coord i))).mp ((per_cycle hb anti x).mp hw c)
    have labels (c : Cycle p b e) : ∃ a : Option Bool, value a = arg c := by
      rcases hs (c.coord (start c)) with h|h|h
      · exact ⟨none,h.symm⟩
      · exact ⟨some false,h.symm⟩
      · exact ⟨some true,h.symm⟩
    choose lab hl using labels
    have excluded c (h : supported anti c = false) : lab c = none := by
      apply value_injective
      rw [hl]
      rcases (chain c).2 with z|nz
      · exact z
      · have := (supported_iff hp hb he anti c).mpr nz
        simp_all
    let l : blockLabels p b e anti := ⟨lab,excluded⟩
    refine ⟨l,?_,?_⟩
    · funext j
      obtain ⟨c,i,rfl⟩ := Cycle.cover j
      rw [read_at]
      exact (congrArg (phase anti i.val) (hl c)).trans ((chain c).1 i).symm
    · intro m hm
      apply Subtype.ext
      funext c
      apply value_injective
      exact (at_zero m c).symm.trans ((congrFun hm _).trans (hl c).symm)
  · rintro ⟨l,rfl,_⟩
    constructor
    · intro j
      obtain ⟨c,i,rfl⟩ := Cycle.cover j
      rw [read_at]
      cases h : l.val c with
      | none => simp [phase,flipZ,value]
      | some w => cases w <;> cases anti <;> by_cases s : i.val%2=1 <;> simp [phase,flipZ,value,s]
    · apply (per_cycle hb anti _).mpr
      intro c
      apply (positive_local (cycle_pos hp hb he c) anti c.negative
        (fun i => readLabels anti l (c.coord i))).mpr
      constructor
      · intro i
        rw [read_at,show readLabels anti l (c.coord ⟨0,cycle_pos hp hb he c⟩) = _ from at_zero l c]
      · cases h : supported anti c with
        | false => left; exact (at_zero l c).trans (congrArg value (l.property c h))
        | true => right; exact (supported_iff hp hb he anti c).mp h

def stableLabel {p b e : List ℕ} (po : Fin p.length → Option Bool) (pe : Fin e.length → Option Bool) :
    blockLabels p b e false :=
  ⟨fun c => match c with | .po k => po k | .no _ => none | .pe k => pe k,by
    intro c h; cases c <;> simp_all [supported]⟩

def antiLabel {p b e : List ℕ} (no : Fin b.length → Option Bool) (pe : Fin e.length → Option Bool) :
    blockLabels p b e true :=
  ⟨fun c => match c with | .po _ => none | .no k => no k | .pe k => pe k,by
    intro c h; cases c <;> simp_all [supported]⟩

theorem stableLabel_eta {p b e : List ℕ} (l : blockLabels p b e false) :
    stableLabel (fun k => l.val (.po k)) (fun k => l.val (.pe k)) = l := by
  apply Subtype.ext
  funext c
  cases c with
  | po k => rfl
  | pe k => rfl
  | no k => exact (l.property (.no k) rfl).symm

theorem antiLabel_eta {p b e : List ℕ} (l : blockLabels p b e true) :
    antiLabel (fun k => l.val (.no k)) (fun k => l.val (.pe k)) = l := by
  apply Subtype.ext
  funext c
  cases c with
  | no k => rfl
  | pe k => rfl
  | po k => exact (l.property (.po k) rfl).symm

private def cycleKinds (p b e : List ℕ) :
    (Fin p.length ⊕ Fin b.length ⊕ Fin e.length) ≃ Cycle p b e where
  toFun
    | .inl k => .po k
    | .inr (.inl k) => .no k
    | .inr (.inr k) => .pe k
  invFun
    | .po k => .inl k
    | .no k => .inr (.inl k)
    | .pe k => .inr (.inr k)
  left_inv := by rintro (k|k|k) <;> rfl
  right_inv := by rintro (k|k|k) <;> rfl

def weight {n : ℕ} (x : Vec n) := (Finset.univ.filter fun i => x i ≠ 0).card

private theorem read_weight {p b e : List ℕ} (a : Bool) (l : blockLabels p b e a) :
    weight (readLabels a l) = ∑ c : Cycle p b e, if (l.val c).isSome then c.len else 0 := by
  classical
  let term (j : Fin (L40MS.rk p b e)) : ℕ := if readLabels a l j ≠ 0 then 1 else 0
  have h : weight (readLabels a l) = ∑ j, term j := by
    simp only [weight, term, Finset.sum_boole, Nat.cast_id]
  rw [h,← Cycle.layout.sum_comp term,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro c _
  change (∑ i : Fin c.len, if readLabels a l (c.coord i) ≠ 0 then 1 else 0) = _
  simp_rw [read_at]
  cases h : l.val c with
  | none => simp [phase,flipZ,value]
  | some o =>
    have nz (i : Fin c.len) : phase a i.val (value (some o)) ≠ 0 := by
      cases o <;> simp [phase,flipZ,value] <;> split <;> decide
    simp [nz]

theorem stable_weight {p b e : List ℕ} (po : Fin p.length → Option Bool)
    (pe : Fin e.length → Option Bool) :
    weight (readLabels false (stableLabel (b := b) po pe)) = L40MS.lsize p po + L40MS.lsize e pe := by
  rw [read_weight,← (cycleKinds p b e).sum_comp]
  simp [Fintype.sum_sum_type,cycleKinds,Cycle.len,stableLabel,L40MS.lsize] <;> rfl

theorem anti_weight {p b e : List ℕ} (no : Fin b.length → Option Bool)
    (pe : Fin e.length → Option Bool) :
    weight (readLabels true (antiLabel (p := p) no pe)) = L40MS.lsize b no + L40MS.lsize e pe := by
  rw [read_weight,← (cycleKinds p b e).sum_comp]
  simp [Fintype.sum_sum_type,cycleKinds,Cycle.len,antiLabel,L40MS.lsize] <;> rfl

def separated {n : ℕ} (x z : Vec n) := ∀ i, x i = 0 ∨ z i = 0

private theorem act_add {n : ℕ} (w : SPerm n) (x z : Vec n) :
    spAct w (x+z) = spAct w x + spAct w z := by funext i; simp [spAct,mul_add]

theorem act_sub {n : ℕ} (w : SPerm n) (x z : Vec n) :
    spAct w (x-z) = spAct w x - spAct w z := by funext i; simp [spAct,mul_sub]

private theorem act_signed {n : ℕ} (w : SPerm n) {x : Vec n} (s : signed x) : signed (spAct w x) := by
  intro j
  rcases s (w.1.symm j) with h|h|h <;> cases z : w.2 j <;> simp [spAct,z,h]

def meetLetters {n : ℕ} (x z : Vec n) : Vec n := fun i => if x i = z i then x i else 0

private theorem act_meet {n : ℕ} (w : SPerm n) (x z : Vec n) :
    spAct w (meetLetters x z) = meetLetters (spAct w x) (spAct w z) := by
  funext i; cases h : w.2 i <;> simp [spAct,meetLetters,h,apply_ite Neg.neg]

def sameSupport {n : ℕ} (x z : Vec n) := ∀ i, x i = 0 ↔ z i = 0

/-- Split a moving-orbit label into its orientation and its alternating half.
    The inverse is intersection of signed letter sets. -/
theorem item_split {n : ℕ} (w : SPerm n) (x : Vec n) (sx : signed x)
    (fixed : spAct w (spAct w x) = x) (dis : separated x (spAct w x)) :
    let o := x + spAct w x
    let h := x - spAct w x
    signed o ∧ signed h ∧ spAct w o = o ∧ spAct w h = -h ∧ sameSupport o h ∧ meetLetters o h = x := by
  dsimp only
  have sw := act_signed w sx
  have hs (i : Fin n) := dis i
  have stable : spAct w (x+spAct w x) = x+spAct w x := by rw [act_add,fixed,add_comm]
  have anti : spAct w (x-spAct w x) = -(x-spAct w x) := by rw [act_sub,fixed,neg_sub]
  refine ⟨?_,?_,stable,anti,?_,?_⟩
  · intro i
    rcases hs i with h|h
    · simpa [h] using sw i
    · simpa [h] using sx i
  · intro i
    rcases hs i with h|h
    · rcases sw i with hz|hz|hz <;> simp [h,hz]
    · simpa [h] using sx i
  · intro i
    rcases hs i with h|h <;> simp [h]
  · funext i
    rcases hs i with h|h
    · rcases sw i with hz|hz|hz <;> simp [meetLetters,h,hz]
    · simp [meetLetters,h]

theorem item_join {n : ℕ} (w : SPerm n) (o h : Vec n) (so : signed o) (sh : signed h)
    (stable : spAct w o=o) (anti : spAct w h= -h) (used : sameSupport o h) :
    let x := meetLetters o h
    signed x ∧ spAct w (spAct w x) = x ∧ separated x (spAct w x) ∧
      x+spAct w x = o ∧ x-spAct w x = h := by
  dsimp only
  have moved : spAct w (meetLetters o h) = meetLetters o (-h) := by rw [act_meet,stable,anti]
  have neg : spAct w (-h) = h := by
    funext i
    have e := congrFun anti i
    simp [spAct] at e ⊢
    omega
  rw [moved,act_meet,stable,neg]
  refine ⟨?_,rfl,?_,?_,?_⟩
  · intro i
    by_cases eq : o i=h i <;> simp [meetLetters,eq,sh i]
  · intro i
    rcases so i with ho|ho|ho <;> rcases sh i with h'|h'|h' <;> simp [meetLetters,ho,h']
  all_goals
    funext i
    have u := used i
    rcases so i with ho|ho|ho <;> rcases sh i with h'|h'|h' <;> simp_all [meetLetters]

abbrev Items (e : List ℕ) := Fin e.length → Option (Bool × Bool)

def orientation {p b e : List ℕ} (I : Items e) : blockLabels p b e false :=
  stableLabel (fun _ => none) (fun k => (I k).map Prod.fst)

def halfLabel {p b e : List ℕ} (I : Items e) : blockLabels p b e true :=
  antiLabel (fun _ => none) (fun k => (I k).map Prod.snd)

noncomputable def capLetters (p b : List ℕ) {e : List ℕ} (I : Items e) : Vec (L40MS.rk p b e) :=
  meetLetters (readLabels false (orientation I)) (readLabels true (halfLabel I))

private theorem items_support (p b : List ℕ) {e : List ℕ} (I : Items e) :
    sameSupport (readLabels false (orientation (p := p) (b := b) I)) (readLabels true (halfLabel I)) := by
  intro j
  obtain ⟨c,i,rfl⟩ := Cycle.cover j
  rw [read_at,read_at]
  cases c with
  | po k => simp [orientation,halfLabel,stableLabel,antiLabel,phase,flipZ,value]
  | no k => simp [orientation,halfLabel,stableLabel,antiLabel,phase,flipZ,value]
  | pe k =>
    cases h : I k with
    | none => simp [orientation,halfLabel,stableLabel,antiLabel,phase,flipZ,value,h]
    | some s =>
      obtain ⟨o,t⟩ := s
      cases o <;> cases t <;> by_cases hi : i.val%2=1 <;>
        simp [orientation,halfLabel,stableLabel,antiLabel,phase,flipZ,value,h,hi]

private theorem pair_subset {α : Type*} [DecidableEq α] {x y : α} {s : Finset α}
    (hx : x∈s) (hy : y∈s) : ({x,y} : Finset α) ⊆ s := by
  intro z hz
  rcases (show z=x ∨ z=y by simpa only [Finset.mem_insert,Finset.mem_singleton] using hz) with rfl|rfl <;> assumption

theorem mem_atomsC_iff {n : ℕ} {F : Fold} {w : SPerm n} {A : AtomC n} :
    A ∈ atomsC n F w ↔ A.val ∈ gAtoms n F w := by
  classical
  rw [atomsC, Finset.mem_map]
  change (∃ x ∈ gAtoms n F w, AtomC.mk x = A) ↔ A.val ∈ gAtoms n F w
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx
  · exact fun h => ⟨A.val,h,rfl⟩

theorem mem_Kc_iff {n : ℕ} {F : Fold} {w : SPerm n} {As : Finset (AtomC n)} :
    As ∈ Kc n F w ↔ As ⊆ atomsC n F w ∧ As.biUnion AtomC.val ∈ cpfC n := by
  classical
  simp [Kc, atomsC]

/-- A fixed concrete face is an atom exactly when its polygon set consists of one orbit. -/
theorem atom_iff_one_orbit (bij : BIJ) (polys : POLYS) (trans : TRANSDIM)
    {n : ℕ} (hn : 4 ≤ n) {F : Fold} {w : SPerm n} (hw : IsEven w)
    {f : Finset PE} (hf : f ⊆ polyElems n) (hc : IsCompat n f)
    {u : SPerm n} (hu : IsEven u) (fixed : gImg n F w (sigma n f u) = sigma n f u) :
    AtomC.mk (sigma n f u) ∈ atomsC n F w ↔ (fOrbits n F f).card = 1 := by
  classical
  have laws := trans bij polys n hn F w hw
  have hcpf := (laws.1 _).mpr ⟨f,hf,hc,u,hu,rfl⟩
  obtain ⟨A,hA,hU,hcard,unique⟩ := (laws.2.2.2.2 f hf hc u hu fixed).2
  constructor
  · intro ha
    have single : {AtomC.mk (sigma n f u)} ∈ Kc n F w :=
      mem_Kc_iff.mpr ⟨Finset.singleton_subset_iff.mpr ha, by simpa using hcpf⟩
    have eq := unique _ single (by simp)
    rw [← hcard, ← eq, Finset.card_singleton]
  · intro one
    obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp (hcard.trans one)
    have eq : a.val = sigma n f u := by simpa using hU
    have ha : a ∈ atomsC n F w := (mem_Kc_iff.mp hA).1 (by simp)
    cases a
    simpa [← eq] using ha

theorem atom_presentation (bij : BIJ) (polys : POLYS) (trans : TRANSDIM)
    {n : ℕ} (hn : 4 ≤ n) {F : Fold} {w : SPerm n} (hw : IsEven w)
    {A : AtomC n} (ha : A ∈ atomsC n F w) :
    ∃ f, f ⊆ polyElems n ∧ IsCompat n f ∧ ∃ u : SPerm n, IsEven u ∧
        A.val = sigma n f u ∧ transCond n F w f u ∧ (fOrbits n F f).card = 1 := by
  classical
  have ha' := mem_atomsC_iff.mp ha
  obtain ⟨hcpf,_,fixed,_⟩ := Finset.mem_filter.mp ha'
  have laws := trans bij polys n hn F w hw
  obtain ⟨f,hf,hc,u,hu,eq⟩ := (laws.1 _).mp hcpf
  rw [eq] at fixed
  refine ⟨f,hf,hc,u,hu,eq,(laws.2.2.1 f hf hc u hu).mp fixed,
    (atom_iff_one_orbit bij polys trans hn hw hf hc hu fixed).mp ?_⟩
  rwa [← eq]

theorem one_orbit_support {n : ℕ} {F : Fold} {f : Finset PE}
    (hstable : f.image (Ref n F) = f) (one : (fOrbits n F f).card = 1) :
    ∃ E ∈ f, f = {E,Ref n F E} := by
  classical
  obtain ⟨t,ht⟩ := Finset.card_eq_one.mp one
  have ht' : t ∈ fOrbits n F f := by simp [ht]
  obtain ⟨E,hE,eq⟩ := Finset.mem_image.mp ht'
  refine ⟨E,hE,?_⟩
  have hr := Finset.mem_image_of_mem (Ref n F) hE
  rw [hstable] at hr
  apply Finset.Subset.antisymm
  · intro D hD
    have hd : ({D,Ref n F D} : Finset PE) ∈ fOrbits n F f := Finset.mem_image_of_mem _ hD
    rw [ht,Finset.mem_singleton] at hd
    rw [eq,← hd]
    simp
  · intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl <;> assumption

private theorem config_fix (bij : BIJ) (polys : POLYS) {n : ℕ} (hn : 4 ≤ n)
    (F : Fold) (w : SPerm n) {f : Finset PE} (hf : f ⊆ polyElems n) (y : PE → Vec n) :
    gImg n F w (cfg n f y) = cfg n f y ↔
      f.image (Ref n F) = f ∧ ∀ E ∈ f, y (Ref n F E) = eps n F E • spAct w (y E) := by
  classical
  have rule (E) (hE : E ∈ f) : gAct n F w (Theta n E,y E) =
      (Theta n (Ref n F E),eps n F E • spAct w (y E)) := by
    have h := (polys bij n hn).1 F E (hf hE)
    simp [gAct,h.2.1,h.2.2]
  have rv E (hE : E ∈ f) := ((polys bij n hn).1 F E (hf hE)).1
  constructor
  · intro fixed
    have forward E (hE : E ∈ f) :
        Ref n F E ∈ f ∧ y (Ref n F E) = eps n F E • spAct w (y E) := by
      have h : gAct n F w (Theta n E,y E) ∈ gImg n F w (cfg n f y) :=
        Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hE)
      rw [fixed,rule E hE] at h
      obtain ⟨D,hD,eq⟩ := Finset.mem_image.mp h
      have same : D = Ref n F E := (bij n hn).2.1 (hf hD) (rv E hE) (congrArg Prod.fst eq)
      subst D
      exact ⟨hD,congrArg Prod.snd eq⟩
    refine ⟨Finset.Subset.antisymm ?_ ?_,fun E hE => (forward E hE).2⟩
    · rintro D hd
      obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp hd
      exact (forward E hE).1
    · intro D hD
      have h : (Theta n D,y D) ∈ cfg n f y := Finset.mem_image_of_mem _ hD
      rw [← fixed] at h
      obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp h
      obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp hu
      rw [rule E hE] at eq
      exact Finset.mem_image.mpr ⟨E,hE,(bij n hn).2.1 (rv E hE) (hf hD) (congrArg Prod.fst eq)⟩
  · rintro ⟨hf',hy⟩
    unfold gImg cfg
    rw [Finset.image_image]
    calc
      _ = f.image (fun E => (Theta n (Ref n F E),y (Ref n F E))) :=
        Finset.image_congr (fun E hE => by simpa [hy E hE] using rule E hE)
      _ = (f.image (Ref n F)).image (fun E => (Theta n E,y E)) := by
        rw [Finset.image_image]; try rfl
      _ = _ := by rw [hf']

theorem config_atom_iff (bij : BIJ) (polys : POLYS) (trans : TRANSDIM) {n : ℕ}
    (hn : 4 ≤ n) {F : Fold} {w : SPerm n} (hw : IsEven w)
    {f : Finset PE} (hf : f ⊆ polyElems n) (hc : IsCompat n f) (y : PE → Vec n) :
    AtomC.mk (cfg n f y) ∈ atomsC n F w ↔ IsFace n (cfg n f y) ∧
      (f.image (Ref n F) = f ∧ ∀ E ∈ f, y (Ref n F E) = eps n F E • spAct w (y E)) ∧
      (fOrbits n F f).card = 1 := by
  classical
  have cpf := (trans bij polys n hn F w hw).1
  have criterion (face : IsFace n (cfg n f y)) (fixed : gImg n F w (cfg n f y) = cfg n f y) :
      AtomC.mk (cfg n f y) ∈ atomsC n F w ↔ (fOrbits n F f).card = 1 := by
    obtain ⟨u,hu,hy⟩ := (DNM4AAux.faceOrb bij hn hf hc y).mp face
    have eq : cfg n f y = sigma n f u := Finset.image_congr (fun E hE => Prod.ext rfl (hy E hE))
    rw [eq] at fixed ⊢
    exact atom_iff_one_orbit bij polys trans hn hw hf hc hu fixed
  rw [← config_fix bij polys hn F w hf y]
  constructor
  · intro ha
    have ham := mem_atomsC_iff.mp ha
    obtain ⟨h,_,fix,_⟩ := Finset.mem_filter.mp ham
    have face := (cpf _).mp h
    exact ⟨face,fix,(criterion face fix).mp ha⟩
  · rintro ⟨face,fix,one⟩
    exact (criterion face fix).mpr one

private theorem ref_pos_fixed {n v : ℕ} (hn : 4 ≤ n) (odd : n % 2 = 1) (hv : v < n)
    (fixed : ((2 - (v : ℤ)) % (n : ℤ)).toNat = v) : v = 1 := by
  have hn' : (0 : ℤ) < n := by omega
  by_cases h : v ≤ 2
  · rw [Int.emod_eq_of_lt (by omega) (by omega)] at fixed
    omega
  · have e : (2 - (v : ℤ)) % n = (2 - (v : ℤ) + n) % n := by simp
    rw [e, Int.emod_eq_of_lt (by omega) (by omega)] at fixed
    omega

/-- The only diameter in a stable compatible set is the axis at position one,
    and the reflected diameter supplies its other colour. -/
theorem stable_diameter (fz : FZD) {n : ℕ} (hn : 4 ≤ n) (odd : n % 2 = 1)
    {f : Finset PE} (hf : f ⊆ polyElems n) (hc : IsCompat n f)
    (stable : f.image (Ref n .SR) = f) {v c : ℕ} (hd : PE.D v c ∈ f) :
    v = 1 ∧ PE.D 1 0 ∈ f ∧ PE.D 1 1 ∈ f := by
  have bounds := DNM1Aux.d_mem.mp (hf hd)
  let v' := ((2 - (v : ℤ)) % n).toNat
  have hr : PE.D v' (1-c) ∈ f := by
    have mem := Finset.mem_image_of_mem (Ref n .SR) hd
    rw [stable] at mem
    have normal (a b : ℤ) : Int.emod a b = a%b := rfl
    simpa [Ref,cen,swapCol,odd,v',normal] using mem
  have colors : c ≠ 1-c := by omega
  have ne : PE.D v c ≠ .D v' (1-c) := fun h => colors (PE.D.inj h).2
  have comp := (fz n hn _ (hf hd) _ (hf hr) ne).mp (hc _ hd _ hr ne)
  have eq : v = v' := by simpa [polyCompat, colors] using comp
  have axis := ref_pos_fixed hn odd bounds.1 eq.symm
  rw [← eq] at hr
  rw [axis] at hd hr ⊢
  rcases (show c=0 ∨ c=1 by omega) with rfl|rfl <;> simp_all

private theorem window_unique {n L : ℕ} {x z : ℤ} (hn : 0 < n)
    (hx : 3 ≤ 2*x+L ∧ 2*x+L ≤ 2*n+2) (hz : 3 ≤ 2*z+L ∧ 2*z+L ≤ 2*n+2)
    (h : x ≡ z [ZMOD (n : ℤ)]) : x=z := by
  have zero {a b : ℤ} (eq : a ≡ b [ZMOD (n : ℤ)]) : (a-b) % n = 0 := by
    change a % n = b % n at eq
    rw [Int.sub_emod,eq,sub_self,Int.zero_emod]
  rcases le_total x z with le|le
  · have h' := zero h.symm
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at h'
    omega
  · have h' := zero h
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at h'
    omega

private theorem reflected_mod (n : ℕ) (hn : 4 ≤ n) (v L : ℕ) :
    (ppos (Ref n .SR (.P v L)) : ℤ) ≡ 2 - (v : ℤ) - L [ZMOD (n : ℤ)] := by
  have h := Int.emod_nonneg (2-(v:ℤ)-L) (show (n:ℤ) ≠ 0 by omega)
  change (((((2-(v:ℤ)-L) % n).toNat : ℤ)) % n) = (2-(v:ℤ)-L) % n
  rw [Int.toNat_of_nonneg h, Int.emod_emod]

/-- The doubled centre, measured from the F-axis, is in the interval (0,2n]. -/
def doubleCenter (n : ℕ) (E : PE) : ℤ := 2*wrep n E + plen n E - 2

theorem reflected_window {n : ℕ} (hn : 4 ≤ n) (v L : ℕ) :
    wrep n (Ref n .SR (.P v L)) =
      2 - wrep n (.P v L) - L +
        (if doubleCenter n (.P v L) = 2*n then 2*(n:ℤ) else n) := by
  let E := PE.P v L
  have base := DNM1Aux.rep_bounds hn E
  have target := DNM1Aux.rep_bounds hn (Ref n .SR E)
  have e : (2:ℤ) - wrep n E - L ≡ 2 - (v:ℤ) - L [ZMOD (n:ℤ)] :=
    (((Int.ModEq.refl 2).sub (DNM1Aux.rep_mod n E)).sub_right (L:ℤ))
  apply window_unique (L := L) (by omega) target
  · change 3 ≤ 2*wrep n E+L ∧ 2*wrep n E+L ≤ 2*n+2 at base
    change 3 ≤ _ ∧ _ ≤ _
    split_ifs with h <;> dsimp [doubleCenter,plen] at h <;> dsimp [E] at base <;> omega
  · have h := (show wrep n (Ref n .SR E) ≡ (ppos (Ref n .SR E):ℤ) [ZMOD (n:ℤ)] from
        DNM1Aux.rep_mod _ _).trans ((reflected_mod n hn v L).trans e.symm)
    split_ifs <;> simpa [Int.ModEq,Int.add_emod,Int.mul_emod] using h

theorem chord_eq_of_window {n v v' L : ℕ} (hv : v<n) (hv' : v'<n)
    (h : wrep n (.P v L) = wrep n (.P v' L)) : v = v' := by
  have h₁ := DNM1Aux.rep_mod n (.P v L)
  have h₂ := DNM1Aux.rep_mod n (.P v' L)
  simp only [ppos,Int.emod_eq_of_lt (show 0 ≤ (v:ℤ) by omega) (by omega : (v:ℤ)<n)] at h₁
  simp only [ppos,Int.emod_eq_of_lt (show 0 ≤ (v':ℤ) by omega) (by omega : (v':ℤ)<n)] at h₂
  rw [h] at h₁
  omega

theorem fixed_chord_iff {n v L : ℕ} (hn : 4 ≤ n) (hv : v<n) :
    Ref n .SR (.P v L) = .P v L ↔
      doubleCenter n (.P v L) = 2*n ∨ doubleCenter n (.P v L) = n := by
  have hw := reflected_window hn v L
  have bounds : ((2-(v:ℤ)-L) % n).toNat < n := by
    have := Int.emod_lt_of_pos (2-(v:ℤ)-L) (by omega : (0:ℤ)<n)
    omega
  constructor
  · intro h
    rw [h] at hw
    split_ifs at hw with h
    · exact Or.inl h
    · right; dsimp [doubleCenter,plen]; omega
  · intro h
    change PE.P _ L = PE.P v L
    apply congrArg (fun a => PE.P a L)
    apply chord_eq_of_window bounds hv
    change wrep n (Ref n .SR (.P v L)) = _
    rw [hw]
    dsimp [doubleCenter,plen] at h ⊢
    split_ifs <;> omega

theorem chord_eps {n v L : ℕ} (hn : 4 ≤ n) :
    eps n .SR (.P v L) = if doubleCenter n (.P v L) = 2*n then 1 else -1 := by
  simp only [eps,reflected_window hn,cen,plen]
  by_cases h : doubleCenter n (.P v L) = 2*n
  · simp only [if_pos h]
    rw [show (2:ℤ)-wrep n (.P v L)-L-(2-wrep n (.P v L)-L+2*n) = -(2*(n:ℤ)) by ring]
    change (if (-(2*(n:ℤ)))%(2*n)=0 then _ else _) = _
    simp
  · simp only [if_neg h]
    rw [show (2:ℤ)-wrep n (.P v L)-L-(2-wrep n (.P v L)-L+n) = -(n:ℤ) by ring]
    have eq : (-(n:ℤ)) % (2*n) = n := by
      calc
        _ = (-(n:ℤ)+2*n) % (2*n) := by simp
        _ = n := by rw [show -(n:ℤ)+2*n=n by ring, Int.emod_eq_of_lt (by omega) (by omega)]
    change (if (-(n:ℤ))%(2*n)=0 then _ else _) = _
    rw [eq,if_neg (by omega)]

private theorem no_overlap {n v w L : ℕ} (hn : 4 ≤ n) (hL : 2 ≤ L ∧ L ≤ n-1)
    (ok : polyCompat n (.P v L) (.P w L) = true) {x z : ℤ}
    (hx : x ≡ v [ZMOD (n:ℤ)]) (hz : z ≡ w [ZMOD (n:ℤ)]) :
    x=z ∨ x+L ≤ z ∨ z+L ≤ x := by
  by_contra! no
  have cross' := DNM4AAux.partial_cross hn hL hL (a := x) (b := z) (by rcases lt_or_gt_of_ne no.1 with h|h <;> omega)
  obtain ⟨a,ha,ea⟩ := DNM4AAux.raw_side (L := L) hx
  obtain ⟨b,hb,eb⟩ := DNM4AAux.raw_side (L := L) hz
  have eq := DNM4AAux.cross_congr (L := L) (M := L) ea eb
  simp only [polyCompat,List.all_eq_true,Bool.not_eq_true'] at ok
  exact Bool.noConfusion ((ok _ ha _ hb).symm.trans (eq ▸ cross'))

/-- A chord of a moving compatible orbit or its reflection lies wholly in the closed
    first quarter. The first endpoint is allowed at the axis. -/
theorem cap_quarter {n v L : ℕ} (hn : 4 ≤ n) (hv : v < n) (hL : 2 ≤ L ∧ L ≤ n-1)
    (moving : Ref n .SR (.P v L) ≠ .P v L)
    (ok : polyCompat n (.P v L) (Ref n .SR (.P v L)) = true) :
    (1 ≤ wrep n (.P v L) ∧ 2*(wrep n (.P v L)+L-1) ≤ n) ∨
    (1 ≤ wrep n (Ref n .SR (.P v L)) ∧ 2*(wrep n (Ref n .SR (.P v L))+L-1) ≤ n) := by
  let x := wrep n (.P v L)
  have ex : x ≡ v [ZMOD (n:ℤ)] := DNM1Aux.rep_mod n _
  have ez : 2-x-L ≡ ppos (Ref n .SR (.P v L)) [ZMOD (n:ℤ)] :=
    (((Int.ModEq.refl 2).sub ex).sub_right (L:ℤ)).trans (reflected_mod n hn v L).symm
  have h := no_overlap hn hL ok ex ez
  have ez₁ : 2-x-L+n ≡ ppos (Ref n .SR (.P v L)) [ZMOD (n:ℤ)] := by simpa [Int.ModEq] using ez
  have ez₂ : 2-x-L+n+n ≡ ppos (Ref n .SR (.P v L)) [ZMOD (n:ℤ)] := by simpa [Int.ModEq] using ez
  have h₁ := no_overlap hn hL ok ex ez₁
  have h₂ := no_overlap hn hL ok ex ez₂
  have center := DNM1Aux.rep_bounds hn (.P v L)
  have nf := fun h => moving ((fixed_chord_iff hn hv).mpr h)
  have end_ne : doubleCenter n (.P v L) ≠ 2*n := fun h => nf (Or.inl h)
  have mid_ne : doubleCenter n (.P v L) ≠ n := fun h => nf (Or.inr h)
  rw [reflected_window hn,if_neg end_ne]
  change 2*x+L-2 ≠ 2*n at end_ne
  change 2*x+L-2 ≠ n at mid_ne
  change 3 ≤ 2*x+L ∧ 2*x+L ≤ 2*n+2 at center
  change (1 ≤ x ∧ 2*(x+L-1) ≤ n) ∨ (1 ≤ 2-x-L+n ∧ 2*((2-x-L+n)+L-1) ≤ n)
  omega

private theorem singleton_L2 {n v L : ℕ} (hn : 4 ≤ n) (hL : 2 ≤ L ∧ L ≤ n-1)
    (y : PE → Vec n) : L2 n {PE.P v L} y := by
  intro E hE D hD s t
  simp only [Finset.mem_singleton] at hE hD
  subst E; subst D
  let E := PE.P v L
  have nonempty (s : Bool) : (far n E s).Nonempty := by
    exact Finset.Nonempty.image (Finset.nonempty_range_iff.mpr (by change L≠0; omega)) _
  by_cases eq : s=t
  · subst t
    obtain ⟨i,hi⟩ := nonempty s
    exact ⟨fun _ j _ => rfl,fun d => (Finset.disjoint_left.mp d hi hi).elim⟩
  · have dis : Disjoint (far n E t) (far n E s) := by
      apply (DNM4AAux.boxes (E := E) (F := E) hn hL hL s t).2.1.mpr
      simp [DNM4AAux.aligned,DNM4AAux.off,DNM4AAux.offset,DNM4AAux.sideStart,eq,E,plen]
      omega
    constructor
    · intro sub
      obtain ⟨j,hj⟩ := nonempty t
      exact (Finset.disjoint_left.mp dis hj (sub hj)).elim
    · intro _ i nz
      cases s <;> cases t <;> simp_all [lab] <;> omega

private theorem same_length_sub {n v v' L : ℕ} (hn : 4 ≤ n) (hv : v<n) (hv' : v'<n)
    (hL : 2≤L ∧ L≤n-1) (s t : Bool) (sub : far n (.P v' L) t ⊆ far n (.P v L) s) :
    v=v' ∧ s=t := by
  let E := PE.P v L
  let D := PE.P v' L
  have bounds := (DNM4AAux.boxes (E := E) (F := D) hn hL hL s t).1.mp sub
  have exactStart : DNM4AAux.sideStart n E s = DNM4AAux.aligned n E D s t := by
    change _ ≤ _ ∧ _+(L:ℤ) ≤ _+(L:ℤ) at bounds
    omega
  have eq : wrep n E % n = wrep n D % n := by
    have both := congrArg (fun z : ℤ => z%(n:ℤ)) exactStart
    cases s <;> simpa [DNM4AAux.sideStart,DNM4AAux.aligned,Int.add_emod,Int.mul_emod] using both
  rw [DNM1Aux.rep_mod,DNM1Aux.rep_mod] at eq
  change (v:ℤ)%n = (v':ℤ)%n at eq
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at eq
  have vw : v=v' := by omega
  subst v'
  have de : D=E := rfl
  rw [de] at exactStart
  by_cases st : s=t
  · exact ⟨rfl,st⟩
  · simp [DNM4AAux.aligned,DNM4AAux.off,DNM4AAux.offset,DNM4AAux.sideStart,st] at exactStart
    omega

/-- In a compatible layer of a single chord length, different polygon elements
    have disjoint coordinate supports. This uses both antipodal sides. -/
theorem equal_length_face (bij : BIJ) (polys : POLYS) (fz : FZD) {n L : ℕ}
    (hn : 4≤n) (hL : 2≤L ∧ L≤n-1) (f : Finset PE) (hf : f ⊆ polyElems n)
    (layer : ∀ E ∈ f, ∃ v, E=.P v L) (hc : IsCompat n f) (y : PE → Vec n) :
    IsFace n (cfg n f y) ↔ L1 n f y ∧ ∀ E ∈ f, ∀ D ∈ f, E≠D → separated (y E) (y D) := by
  have ch E (hE : E∈f) : isChord E=true := by obtain ⟨v,rfl⟩ := layer E hE; rfl
  have incl {E D} (hE : E∈f) (hD : D∈f) {s t : Bool} (h : far n D t ⊆ far n E s) :
      E=D ∧ s=t := by
    obtain ⟨v,rfl⟩ := layer E hE
    obtain ⟨w,rfl⟩ := layer D hD
    obtain ⟨vw,st⟩ := same_length_sub hn (DNM1Aux.p_mem.mp (hf hE)).1 (DNM1Aux.p_mem.mp (hf hD)).1 hL s t h
    exact ⟨congrArg (fun k => PE.P k L) vw,st⟩
  have dis {E D} (hE : E∈f) (hD : D∈f) (diff : E≠D) (s t : Bool) :
      Disjoint (far n D t) (far n E s) := by
    rcases DNM4AAux.laminar fz hn hf ch hc hE hD s t with h|h|h
    · exact (diff (incl hE hD h).1).elim
    · exact (diff (incl hD hE h).1.symm).elim
    · exact h
  rw [unitProof_VECC bij polys fz n hn f hf ch hc y]
  constructor
  · rintro ⟨l1,l2⟩
    refine ⟨l1,?_⟩
    intro E hE D hD diff i
    have pp := (l2 E hE D hD false false).2 (dis hE hD diff _ _) i
    have pn := (l2 E hE D hD true false).2 (dis hE hD diff _ _) i
    rcases (l1 E hE).1 i with h|h|h <;> rcases (l1 D hD).1 i with h'|h'|h' <;>
      simp_all [lab]
  · rintro ⟨l1,pairs⟩
    refine ⟨l1,?_⟩
    intro E hE D hD s t
    constructor
    · intro sub
      obtain ⟨rfl,rfl⟩ := incl hE hD sub
      exact fun _ _ => rfl
    · intro separate
      by_cases diff : E=D
      · subst D
        obtain ⟨v,rfl⟩ := layer E hE
        exact (singleton_L2 hn hL y _ (Finset.mem_singleton_self _) _ (Finset.mem_singleton_self _) s t).2 separate
      · intro i nz eq
        rcases pairs E hE D hD diff i with z|z
        · apply nz
          rw [← eq]; simp [lab,z]
        · exact nz (by simp [lab,z])

/-- Single-chord atoms are described directly by the concrete vector and one signed
    eigenspace equation. -/
theorem cut_atom_iff (bij : BIJ) (polys : POLYS) (fz : FZD) (tr : TRANSDIM)
    {n v L : ℕ} (hn : 4 ≤ n) (he : PE.P v L ∈ polyElems n) {w : SPerm n} (hw : IsEven w)
    (y : Vec n) :
    AtomC.mk {(Theta n (.P v L), y)} ∈ atomsC n .SR w ↔
      ((∀ i, y i = 0 ∨ y i = 2 ∨ y i = -2) ∧
        (Finset.univ.filter fun i => y i ≠ 0).card = L-1) ∧
      Ref n .SR (.P v L) = .P v L ∧ y = eps n .SR (.P v L) • spAct w y := by
  classical
  let E := PE.P v L
  let Y := fun _ : PE => y
  have sub : ({E} : Finset PE) ⊆ polyElems n := Finset.singleton_subset_iff.mpr he
  have compat : IsCompat n {E} := by
    intro A ha B hb ne; simp_all
  have ch : ∀ D ∈ ({E} : Finset PE), isChord D = true := by simp [E,isChord]
  have eq : cfg n {E} Y = {(Theta n E,y)} := by simp [cfg,Y]
  change AtomC.mk {(Theta n E,y)} ∈ _ ↔ _
  rw [← eq,config_atom_iff bij polys tr hn hw sub compat Y,unitProof_VECC bij polys fz n hn _ sub ch compat Y]
  have ltwo := singleton_L2 (v := v) hn (DNM1Aux.p_mem.mp he).2 Y
  simp [L1,Y,E,plen,fOrbits,ltwo]

theorem ref_chord_involution {n v L : ℕ} (hn : 4 ≤ n) (hv : v < n) :
    Ref n .SR (Ref n .SR (.P v L)) = .P v L := by
  let v' := ((2 - (v:ℤ)-L)%n).toNat
  have m : (v':ℤ) ≡ 2-(v:ℤ)-L [ZMOD (n:ℤ)] := reflected_mod n hn v L
  have m' : (ppos (Ref n .SR (.P v' L)) : ℤ) ≡ (v:ℤ) [ZMOD (n:ℤ)] := by
    have h := (reflected_mod n hn v' L).trans (((Int.ModEq.refl 2).sub m).sub_right (L:ℤ))
    simpa only [show (2:ℤ)-(2-(v:ℤ)-L)-L=v by ring] using h
  let v'' := ((2 - (v':ℤ)-L)%n).toNat
  have hlt : v'' < n := by
    have := Int.emod_lt_of_pos (2-(v':ℤ)-L) (by omega : (0:ℤ)<n)
    dsimp [v'']; omega
  change ((v'':ℤ)%n) = ((v:ℤ)%n) at m'
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at m'
  exact congrArg (fun a => PE.P a L) (show v''=v by omega)

theorem orbit_pair {n : ℕ} {F : Fold} (E : PE) (h : Ref n F (Ref n F E) = E) :
    ({E,Ref n F E} : Finset PE).image (Ref n F) = {E,Ref n F E} ∧
    (fOrbits n F {E,Ref n F E}).card = 1 := by
  classical
  have sw : ({Ref n F E,E} : Finset PE) = {E,Ref n F E} := Finset.pair_comm _ _
  simp [fOrbits,h,sw]

theorem orbit_support_at {n : ℕ} {F : Fold} {f : Finset PE}
    (hstable : f.image (Ref n F) = f) (one : (fOrbits n F f).card = 1) {E : PE} (he : E ∈ f) :
    f = {E,Ref n F E} := by
  classical
  obtain ⟨D,hD,eq⟩ := one_orbit_support hstable one
  obtain ⟨t,ht⟩ := Finset.card_eq_one.mp one
  have allPairs (x : PE) (hx : x ∈ f) : ({x,Ref n F x} : Finset PE) = t := by
    have mem : ({x,Ref n F x} : Finset PE) ∈ fOrbits n F f := Finset.mem_image_of_mem _ hx
    simpa [ht] using mem
  exact eq.trans ((allPairs D hD).trans (allPairs E he).symm)

private def axisSet : Finset PE := {.D 1 0,.D 1 1}

private theorem axis_ref {n : ℕ} (hn : 4 ≤ n) (odd : n%2=1) (c : ℕ) :
    Ref n .SR (.D 1 c) = .D 1 (1-c) := by
  have normal (a b : ℤ) : Int.emod a b = a%b := rfl
  simp [Ref,cen,swapCol,odd,normal,Int.emod_eq_of_lt (a := 1) (by omega) (by omega : (1:ℤ)<n)]

theorem diameter_atom_support (fz : FZD) {n : ℕ} (hn : 4 ≤ n) (odd : n%2=1)
    {f : Finset PE} (hf : f ⊆ polyElems n) (hc : IsCompat n f) (stable : f.image (Ref n .SR) = f)
    (one : (fOrbits n .SR f).card=1) {v c : ℕ} (hd : PE.D v c ∈ f) : f = axisSet := by
  have axis := stable_diameter fz hn odd hf hc stable hd
  rw [orbit_support_at stable one axis.2.1,axis_ref hn odd]
  rfl

private theorem axis_window {n : ℕ} (hn : 4 ≤ n) (c : ℕ) : wrep n (.D 1 c) = 1 :=
  window_unique (L := n) (by omega) (DNM1Aux.rep_bounds hn (.D 1 c)) (by constructor <;> omega)
    (DNM1Aux.rep_mod n (.D 1 c))

private theorem axis_eps {n : ℕ} (hn : 4 ≤ n) (odd : n%2=1) (c : ℕ) :
    eps n .SR (.D 1 c) = -1 := by
  have e : (-(n:ℤ)) % (2*n) = n := by
    calc
      _ = (-(n:ℤ)+2*n) % (2*n) := by simp
      _ = n := by rw [show -(n:ℤ)+2*n=n by ring,Int.emod_eq_of_lt (by omega) (by omega)]
  simp only [eps,axis_ref hn odd,axis_window hn,plen,cen]
  change (if (2-1-(n:ℤ)-1)%(2*n)=0 then _ else _) = _
  rw [show 2-1-(n:ℤ)-1= -n by ring,e,if_neg (by omega)]

private theorem axis_subset {n : ℕ} (hn : 4 ≤ n) : axisSet ⊆ polyElems n := by
  intro E hE
  simp only [axisSet,Finset.mem_insert,Finset.mem_singleton] at hE
  rcases hE with rfl|rfl <;> apply DNM1Aux.d_mem.mpr <;> constructor <;> omega

private theorem axis_compat (fz : FZD) {n : ℕ} (hn : 4 ≤ n) : IsCompat n axisSet := by
  intro E hE D hD ne
  apply (fz n hn _ (axis_subset hn hE) _ (axis_subset hn hD) ne).mpr
  simp only [axisSet,Finset.mem_insert,Finset.mem_singleton] at hE hD
  rcases hE with rfl|rfl <;> rcases hD with rfl|rfl <;> first | contradiction | rfl

private theorem axis_no_chord {E : PE} (h : E ∈ axisSet) : isChord E = false := by
  simp only [axisSet,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl <;> rfl

/-- On the axis the sole joint face condition is one exceptional coordinate.
    Parity is tested once for each colour. -/
theorem axis_face (bij : BIJ) (polys : POLYS) (fz : FZD) {n : ℕ} (hn : 4 ≤ n) (y : PE → Vec n) :
    IsFace n (cfg n axisSet y) ↔
      (∀ E ∈ axisSet, ∀ i, y E i = 1 ∨ y E i = -1) ∧
      (∃ k, y (.D 1 0) k = -y (.D 1 1) k ∧ ∀ i, i ≠ k → y (.D 1 0) i = y (.D 1 1) i) ∧
      ∀ E ∈ axisSet, nneg (y E) % 2 = nneg (xtwo n E) % 2 := by
  classical
  rw [unitProof_VECD bij polys fz n hn axisSet (axis_subset hn) (axis_compat fz hn) y]
  have h₀ : PE.D 1 0 ∈ axisSet := by simp [axisSet]
  have h₁ : PE.D 1 1 ∈ axisSet := by simp [axisSet]
  have empty : axisSet.filter (fun E => isChord E = true) = ∅ := by decide
  have nocol : ¬oneCol axisSet := fun h => Nat.zero_ne_one (h.2 _ h₀ _ h₁ rfl rfl)
  constructor
  · rintro ⟨l1,_,_,_,B,l3⟩
    obtain ⟨s,k,opp,agree,_⟩ := B 1 h₀ h₁
    refine ⟨fun E h => l1.2 E h (axis_no_chord h),⟨k,?_,?_⟩,fun E h => l3 E h (axis_no_chord h)⟩
    · cases s <;> simp [labD] at opp <;> omega
    · intro i hi
      have h := agree i hi
      cases s <;> simpa [labD] using h
  · rintro ⟨full,⟨k,opp,agree⟩,parity⟩
    refine ⟨⟨?_,fun E h _ => full E h⟩,?_,fun h => (nocol h).elim,fun h => (nocol h).elim,?_,
      fun E h _ => parity E h⟩
    · rw [empty]
      simp [L1]
    · rw [empty]
      simp [L2]
    · intro v h _
      have eq : v=1 := by simpa [axisSet] using h
      subst v
      refine ⟨false,k,by simpa [labD] using opp,fun i hi => by simpa [labD] using agree i hi,?_⟩
      intro E hE ch
      rw [axis_no_chord hE] at ch
      contradiction

theorem axis_atom (bij : BIJ) (polys : POLYS) (fz : FZD) (tr : TRANSDIM)
    {n : ℕ} (hn : 4 ≤ n) (odd : n%2=1) {w : SPerm n} (hw : IsEven w) (y : PE → Vec n) :
    AtomC.mk (cfg n axisSet y) ∈ atomsC n .SR w ↔
      IsFace n (cfg n axisSet y) ∧ y (.D 1 1) = -spAct w (y (.D 1 0)) ∧
      y (.D 1 0) = -spAct w (y (.D 1 1)) := by
  have o := orbit_pair (n := n) (F := .SR) (.D 1 0) (by rw [axis_ref hn odd,axis_ref hn odd])
  rw [axis_ref hn odd] at o
  change axisSet.image (Ref n .SR) = axisSet ∧ (fOrbits n .SR axisSet).card=1 at o
  rw [config_atom_iff bij polys tr hn hw (axis_subset hn) (axis_compat fz hn) y]
  rw [o.1,o.2]
  simp [axisSet,axis_ref hn odd,axis_eps hn odd]

/-- Place a chord by its integer start in the window. -/
def placed (n L : ℕ) (x : ℤ) : PE := .P ((x%n).toNat) L

private theorem placed_pos {n : ℕ} (hn : 4 ≤ n) (x : ℤ) : (x%n).toNat < n := by
  have := Int.emod_lt_of_pos x (by omega : (0:ℤ)<n)
  omega

private theorem placed_valid {n L : ℕ} (hn : 4 ≤ n) (hL : 2 ≤ L ∧ L<n) (x : ℤ) :
    placed n L x ∈ polyElems n := DNM1Aux.p_mem.mpr ⟨placed_pos hn x,hL.1,by omega⟩

private theorem placed_window {n L : ℕ} (hn : 4 ≤ n) (x : ℤ)
    (h : 3 ≤ 2*x+L ∧ 2*x+L ≤ 2*n+2) : wrep n (placed n L x) = x := by
  apply window_unique (L := L) (by omega) (DNM1Aux.rep_bounds hn _) h
  have z := Int.emod_nonneg x (by omega : (n:ℤ)≠0)
  have e := DNM1Aux.rep_mod n (placed n L x)
  simpa [Int.ModEq,placed,ppos,Int.toNat_of_nonneg z] using e

private theorem cross_gap_le {n L M : ℕ} {a b : ℤ} (hL : 0 < L ∧ L ≤ n) (hM : 0 < M)
    (gap : a+L ≤ b) (endpt : b+M ≤ a+2*n) : cross n (a,a+L) (b,b+M) = false := by
  have arc {z : ℤ} (hz : a+L ≤ z) (hz' : z ≤ a+2*n) : inArc n a (a+L) z = false := by
    have normal (x m : ℤ) : Int.emod x m = x%m := rfl
    by_cases wrap : z-a = 2*n
    · simp [inArc,normal,wrap]
    · have e := Int.emod_eq_of_lt (by omega : 0 ≤ z-a) (by omega : z-a < 2*n)
      have len := Int.emod_eq_of_lt (by omega : 0 ≤ (L:ℤ)) (by omega : (L:ℤ)<2*n)
      simp [inArc,normal,show a+(L:ℤ)-a=L by ring,e,len,show ¬z-a<(L:ℤ) by omega]
  simp [cross,arc gap (by omega),arc (z := b+M) (by omega) endpt]

private theorem cross_gap {n L M : ℕ} {a b : ℤ} (hL : 0 < L ∧ L < n) (hM : 0 < M)
    (gap : a+L ≤ b) (endpt : b+M ≤ a+2*n) : cross n (a,a+L) (b,b+M) = false :=
  cross_gap_le ⟨hL.1,hL.2.le⟩ hM gap endpt

/-- With aligned centres, polygon crossing is exactly strict interlacing of
    the four lifted endpoints. Equal endpoints are permitted. -/
theorem cross_aligned {n L M : ℕ} {a b : ℤ} (hL : 2≤L ∧ L<n) (hM : 2≤M ∧ M<n)
    (aligned : -(2*(n:ℤ)) ≤ (2*b+M)-(2*a+L) ∧ (2*b+M)-(2*a+L) ≤ 2*n) :
    cross n (a,a+L) (b,b+M) = true ↔
      (a<b ∧ b<a+L ∧ a+L<b+M) ∨ (b<a ∧ a<b+M ∧ b+M<a+L) := by
  have test (z : ℤ) (bound : (L:ℤ)-2*n<z-a ∧ z-a<2*n) :
      (inArc n a (a+L) z=true ↔ a<z ∧ z<a+L) ∧
        (outArc n a (a+L) z=true ↔ z<a ∨ a+L<z) := by
    have len := Int.emod_eq_of_lt (by omega : 0≤(L:ℤ)) (by omega : (L:ℤ)<2*n)
    have normal : (a+(L:ℤ)-a)%(2*n)=L := by rw [show a+(L:ℤ)-a=L by ring,len]
    by_cases lt : z<a
    · have h : (z-a)%(2*n)=z-a+2*n := by
        calc
          _ = (z-a+2*n)%(2*n) := by simp
          _ = _ := Int.emod_eq_of_lt (by omega) (by omega)
      simp only [inArc,outArc,Bool.and_eq_true,decide_eq_true_eq]
      change ((0 < (z-a)%(2*n) ∧ (z-a)%(2*n) < (a+L-a)%(2*n)) ↔ _) ∧
        ((a+L-a)%(2*n)<(z-a)%(2*n) ↔ _)
      rw [normal,h]; omega
    · have h := Int.emod_eq_of_lt (by omega : 0≤z-a) bound.2
      simp only [inArc,outArc,Bool.and_eq_true,decide_eq_true_eq]
      change ((0 < (z-a)%(2*n) ∧ (z-a)%(2*n) < (a+L-a)%(2*n)) ↔ _) ∧
        ((a+L-a)%(2*n)<(z-a)%(2*n) ↔ _)
      rw [normal,h]; omega
  have first := test b (by constructor <;> omega)
  have last := test (b+M) (by constructor <;> omega)
  simp only [cross,Bool.or_eq_true,Bool.and_eq_true,first.1,first.2,last.1,last.2]
  omega

private theorem cap_geom {n L a : ℕ} (hn : 4≤n) (hL : 2≤L) (within : 2*(a+L)≤n) :
    let E := PE.P (1+a) L
    let D := PE.P (n+1-a-L) L
    E ∈ polyElems n ∧ D ∈ polyElems n ∧ E≠D ∧
      Ref n .SR E=D ∧ Ref n .SR D=E ∧ eps n .SR E= -1 ∧ eps n .SR D= -1 ∧
      polyCompat n E D=true ∧ polyCompat n D E=true := by
  dsimp only
  let v := 1+a
  let w := n+1-a-L
  have hv : v<n := by dsimp [v]; omega
  have hw : w<n := by dsimp [w]; omega
  have hpos : (w:ℤ)= (n:ℤ)+1-a-L := by dsimp [w]; omega
  have hpos' : (v:ℤ)=1+(a:ℤ) := by dsimp [v] <;> omega
  have ge {s t : ℕ} (st : (s:ℤ)+L≤t) (ts : (t:ℤ)+L≤(s:ℤ)+n) :
      polyCompat n (.P s L) (.P t L)=true ∧ polyCompat n (.P t L) (.P s L)=true := by
    have len : 0<L ∧ L<n := by omega
    have shifted (x z : ℤ) (b₁ : x+L≤z+2*n) (b₂ : z+2*n+L≤x+2*n) :
        cross n (x,x+L) (z,z+L)=false := by
      have eq := DNM4AAux.cross_congr (n := n) (L := L) (M := L) (a := x) (A := x)
        (b := z+2*n) (B := z) (Int.ModEq.refl _) (by simp [Int.ModEq])
      exact eq.symm.trans (cross_gap len len.1 b₁ b₂)
    constructor <;> simp only [polyCompat,chords,List.all_cons,List.all_nil,
      Bool.and_true,Bool.and_eq_true,Bool.not_eq_true'] <;>
      repeat' constructor
    all_goals first | exact cross_gap len len.1 (by omega) (by omega) | exact shifted _ _ (by omega) (by omega)
  have posMod : ((2-(v:ℤ)-L)%n).toNat = w := by
    have e : (2-(v:ℤ)-L)%n = (2-(v:ℤ)-L+n)%n := by simp
    rw [e,Int.emod_eq_of_lt (by omega) (by omega)]; omega
  have r₁ : Ref n .SR (.P v L) = .P w L := congrArg (fun z => PE.P z L) posMod
  have r₂ := ref_chord_involution (L := L) hn hv
  rw [r₁] at r₂
  have ne : PE.P v L ≠ PE.P w L := by intro h; have := (PE.P.inj h).1; omega
  have e₁ := chord_eps (v := v) (L := L) hn
  have e₂ := chord_eps (v := w) (L := L) hn
  have n₁ : doubleCenter n (.P v L) ≠ 2*n := fun h => ne (((fixed_chord_iff hn hv).mpr (Or.inl h)).symm.trans r₁)
  have n₂ : doubleCenter n (.P w L) ≠ 2*n := fun h => ne (r₂.symm.trans ((fixed_chord_iff hn hw).mpr (Or.inl h)))
  exact ⟨DNM1Aux.p_mem.mpr ⟨hv,hL,by omega⟩,DNM1Aux.p_mem.mpr ⟨hw,hL,by omega⟩,ne,r₁,r₂,
    e₁.trans (if_neg n₁),e₂.trans (if_neg n₂),ge (s := v) (t := w) (by omega) (by omega)⟩

private theorem read_eigen {p b e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1)
    (he : ∀ x ∈ e, x%2=0 ∧ 0<x) (a : Bool) (l : blockLabels p b e a) :
    signed (readLabels a l) ∧ eigen a (readLabels a l) := by
  apply (signed_eigen_labels hp hb he _ _).mpr
  refine ⟨l,rfl,?_⟩
  intro m eq
  apply Subtype.ext
  funext c
  have h := congrFun eq (c.coord ⟨0,cycle_pos hp hb he c⟩)
  apply value_injective
  simpa [read_at,phase,flipZ] using h

private theorem labels_injective {p b e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1)
    (he : ∀ x ∈ e, x%2=0 ∧ 0<x) (a : Bool) : Function.Injective (readLabels (p := p) (b := b) (e := e) a) := by
  intro l m eq
  apply Subtype.ext
  funext c
  have h := congrFun eq (c.coord ⟨0,cycle_pos hp hb he c⟩)
  apply value_injective
  simpa [read_at,phase,flipZ] using h

theorem cap_label_properties {p b e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1)
    (he : ∀ x ∈ e, x%2=0 ∧ 0<x) (I : Items e) :
    let x := capLetters p b I
    let w := stdRep p b e
    signed x ∧ spAct w (spAct w x)=x ∧ separated x (spAct w x) ∧
      x+spAct w x = readLabels false (orientation I) ∧
      x-spAct w x = readLabels true (halfLabel I) := by
  apply item_join
  · exact (read_eigen hp hb he false _).1
  · exact (read_eigen hp hb he true _).1
  · exact funext (read_eigen hp hb he false _).2
  · exact funext (read_eigen hp hb he true _).2
  · exact items_support p b I

private theorem act_weight {n : ℕ} (w : SPerm n) (x : Vec n) : weight (spAct w x)=weight x := by
  classical
  let nz := Finset.univ.filter fun i => x i≠0
  have eq : (Finset.univ.filter fun i => spAct w x i≠0) = nz.image w.1 := by
    ext j
    have has : j ∈ nz.image w.1 ↔ x (w.1.symm j) ≠ 0 := by
      constructor
      · intro h
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
        simpa [nz] using hi
      · intro h
        exact Finset.mem_image.mpr ⟨w.1.symm j,by simpa [nz] using h,w.1.apply_symm_apply _⟩
    rw [has]
    cases h : w.2 j <;> simp [spAct,h]
  unfold weight
  rw [eq,Finset.card_image_of_injective _ w.1.injective]

private theorem weight_of_sum {n : ℕ} {x z : Vec n} (dis : separated x z) :
    weight (x+z) = weight x + weight z := by
  classical
  let nz (v : Vec n) := Finset.univ.filter fun i => v i≠0
  have eq : nz (x+z) = nz x ∪ nz z := by
    ext i
    rcases dis i with h|h <;> simp [nz,h]
  have apart : Disjoint (nz x) (nz z) := by
    apply Finset.disjoint_left.mpr
    intro i hi hz
    rcases dis i with h|h
    · exact (Finset.mem_filter.mp hi).2 h
    · exact (Finset.mem_filter.mp hz).2 h
  change (nz (x+z)).card = _
  rw [eq,Finset.card_union_of_disjoint apart]; rfl

theorem cap_weight {p b e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1)
    (he : ∀ x ∈ e, x%2=0 ∧ 0<x) (I : Items e) : 2*weight (capLetters p b I) = L40MSQ.capU e I := by
  obtain ⟨_,_,dis,plus,_⟩ := cap_label_properties hp hb he I
  have h := congrArg weight plus
  rw [weight_of_sum dis,act_weight] at h
  change _ = weight (readLabels false (stableLabel (b := b) _ _)) at h
  rw [stable_weight] at h
  simpa [L40MSQ.capU,L40MS.lsize,two_mul] using h

theorem classify_item {p b e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1)
    (he : ∀ x ∈ e, x%2=0 ∧ 0<x) (x : Vec (L40MS.rk p b e)) (sx : signed x)
    (fixed : spAct (stdRep p b e) (spAct (stdRep p b e) x)=x) (sep : separated x (spAct (stdRep p b e) x)) :
    ∃! I : Items e, capLetters p b I = x := by
  let w := stdRep p b e
  obtain ⟨so,sh,wo,wh,support,meet⟩ := item_split w x sx fixed sep
  obtain ⟨o,eo,_⟩ := (signed_eigen_labels hp hb he false _).mp ⟨so,fun i => congrFun wo i⟩
  obtain ⟨h,eh,_⟩ := (signed_eigen_labels hp hb he true _).mp ⟨sh,fun i => congrFun wh i⟩
  have used (c : Cycle p b e) : o.val c = none ↔ h.val c = none := by
    have hv := support (c.coord ⟨0,cycle_pos hp hb he c⟩)
    rw [← eo,← eh,read_at,read_at] at hv
    cases oc : o.val c with
    | none => cases hc : h.val c with
      | none => simp
      | some s => cases s <;> simp_all [phase,flipZ,value]
    | some t => cases hc : h.val c with
      | none => cases t <;> simp_all [phase,flipZ,value]
      | some s => simp
  let I (k : Fin e.length) := (o.val (.pe k)).bind (fun a => (h.val (.pe k)).map (fun t => (a,t)))
  have fields (k) : (I k).map Prod.fst = o.val (.pe k) ∧ (I k).map Prod.snd = h.val (.pe k) := by
    have same := used (.pe k)
    cases oc : o.val (.pe k) <;> cases hc : h.val (.pe k) <;> simp_all [I]
  have lo : orientation I = o := by
    apply Subtype.ext
    funext c
    cases c with
    | po k => exact ((used _).mpr (h.property (.po k) rfl)).symm
    | no k => exact (o.property (.no k) rfl).symm
    | pe k => exact (fields k).1
  have lh : halfLabel I = h := by
    apply Subtype.ext
    funext c
    cases c with
    | po k => exact (h.property (.po k) rfl).symm
    | no k => exact ((used _).mp (o.property (.no k) rfl)).symm
    | pe k => exact (fields k).2
  refine ⟨I,by simpa [capLetters,lo,lh,eo,eh] using meet,?_⟩
  intro J eJ
  obtain ⟨_,_,_,e₁,e₂⟩ := cap_label_properties hp hb he J
  rw [eJ] at e₁ e₂
  have u := labels_injective hp hb he false (e₁.symm.trans eo.symm)
  have v := labels_injective hp hb he true (e₂.symm.trans eh.symm)
  funext k
  have first : (J k).map Prod.fst = (I k).map Prod.fst := by
    exact (congrArg (fun l : blockLabels p b e false => l.val (.pe k)) u).trans (fields k).1.symm
  have second : (J k).map Prod.snd = (I k).map Prod.snd := by
    exact (congrArg (fun l : blockLabels p b e true => l.val (.pe k)) v).trans (fields k).2.symm
  cases a : J k <;> cases b' : I k <;> simp_all [Prod.ext_iff]

private theorem scaled_cut {n L : ℕ} {X : Vec n} (sgn : ℤ) (hs : sgn=2 ∨ sgn= -2)
    (hx : signed X) (hw : weight X = L-1) :
    (∀ j, (sgn • X) j = 0 ∨ (sgn • X) j = 2 ∨ (sgn • X) j = -2) ∧
    (Finset.univ.filter fun j => (sgn • X) j ≠ 0).card = L-1 := by
  constructor
  · intro j
    rcases hx j with h|h|h <;> rcases hs with rfl|rfl <;> simp [Pi.smul_apply,h]
  · rcases hs with rfl|rfl <;> simpa [Pi.smul_apply,weight] using hw

private theorem act_smul {n : ℕ} (w : SPerm n) (s : ℤ) (x : Vec n) :
    spAct w (s • x) = s • spAct w x := by
  funext j; simp [spAct,Pi.smul_apply,mul_left_comm]

private theorem moving_atom_iff (bij : BIJ) (polys : POLYS) (fz : FZD) (tr : TRANSDIM)
    {n v v' L : ℕ} (hn : 4≤n) (w : SPerm n) (hw : IsEven w)
    (val₁ : PE.P v L ∈ polyElems n) (val₂ : PE.P v' L ∈ polyElems n)
    (ne : PE.P v L ≠ PE.P v' L) (r₁ : Ref n .SR (.P v L)=.P v' L) (r₂ : Ref n .SR (.P v' L)=.P v L)
    (e₁ : eps n .SR (.P v L)= -1) (e₂ : eps n .SR (.P v' L)= -1)
    (ok₁ : polyCompat n (.P v L) (.P v' L)=true) (ok₂ : polyCompat n (.P v' L) (.P v L)=true)
    (y : PE → Vec n) :
    AtomC.mk (cfg n {.P v L,.P v' L} y) ∈ atomsC n .SR w ↔
      L1 n {.P v L,.P v' L} y ∧ separated (y (.P v L)) (y (.P v' L)) ∧
        y (.P v' L)= -spAct w (y (.P v L)) ∧ y (.P v L)= -spAct w (y (.P v' L)) := by
  classical
  let E := PE.P v L
  let D := PE.P v' L
  let f : Finset PE := {E,D}
  have sub : f ⊆ polyElems n := by
    intro z hz
    rcases (show z=E ∨ z=D by simpa [f] using hz) with rfl|rfl <;> assumption
  have layer {A} (h : A ∈ f) : A=E ∨ A=D := by simpa [f] using h
  have hc : IsCompat n f := by
    intro A ha B hb diff
    apply (fz n hn _ (sub ha) _ (sub hb) diff).mpr
    rcases layer ha with rfl|rfl <;> rcases layer hb with rfl|rfl <;> first | contradiction | exact ok₁ | exact ok₂
  have len (A) (h : A ∈ f) : ∃ k, A=PE.P k L := by rcases layer h with rfl|rfl <;> exact ⟨_,rfl⟩
  have orb := orbit_pair (n := n) (F := .SR) E (by rw [r₁,r₂])
  rw [r₁] at orb
  rw [config_atom_iff bij polys tr hn hw sub hc y,equal_length_face bij polys fz hn (DNM1Aux.p_mem.mp val₁).2 f sub len hc]
  have pair : (∀ A ∈ f, ∀ B ∈ f, A≠B → separated (y A) (y B)) ↔ separated (y E) (y D) := by
    constructor
    · intro h; exact h E (by simp [f]) D (by simp [f]) ne
    · intro h A ha B hb diff
      rcases layer ha with rfl|rfl <;> rcases layer hb with rfl|rfl <;>
        first | contradiction | exact h | exact fun i => (h i).symm
  rw [pair]
  change (f.image (Ref n .SR) = f ∧ (fOrbits n .SR f).card = 1) at orb
  rw [orb.1,orb.2]
  simp [f,E,D,r₁,r₂,e₁,e₂,and_assoc]

noncomputable def capAtom (p b : List ℕ) {e : List ℕ} (al : ℕ) (I : Items e) :
    AtomC (L40MS.rk p b e) :=
  let n := L40MS.rk p b e
  let L := L40MSQ.capU e I / 2 + 1
  let a := al/2
  let E := PE.P (1+a) L
  let D := PE.P (n+1-a-L) L
  let x := capLetters p b I
  ⟨cfg n {E,D} (fun A => if A=E then (2:ℤ) • x else (-2:ℤ) • spAct (stdRep p b e) x)⟩

theorem cap_mem (bij : BIJ) (polys : POLYS) (fz : FZD) (tr : TRANSDIM)
    {p b e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x)
    (hn : 4≤L40MS.rk p b e) (hw : IsEven (stdRep p b e)) (al : Fin (L40MS.rk p b e+1)) (I : Items e)
    (cut : L40MSR.isRVx p b e (.C al I)=true) :
    capAtom p b al.val I ∈ atomsC _ .SR (stdRep p b e) := by
  classical
  let n := L40MS.rk p b e
  let w := stdRep p b e
  let a := al.val/2
  let L := L40MSQ.capU e I / 2+1
  let E := PE.P (1+a) L
  let D := PE.P (n+1-a-L) L
  let x := capLetters p b I
  let y (A : PE) := if A=E then (2:ℤ) • x else (-2:ℤ) • spAct w x
  obtain ⟨sx,ws,sep,_,_⟩ := cap_label_properties hp hb he I
  have size := cap_weight hp hb he I
  have h : ((al.val%2=0 ∧ al.val≤n) ∧ (al.val+L40MSQ.capU e I+2)%2=0 ∧ al.val+L40MSQ.capU e I+2≤n) ∧
      al.val+4≤al.val+L40MSQ.capU e I+2 := by
    simpa [n,L40MSR.isRVx,L40MSR.qvR,L40MSQ.beta,and_assoc] using cut
  have hl : 2≤L := by dsimp [L]; omega
  have bound : 2*(a+L)≤n := by dsimp [a,L]; omega
  obtain ⟨v₁,v₂,ne,r₁,r₂,e₁,e₂,ok₁,ok₂⟩ := cap_geom hn hl bound
  have yE : y E = (2:ℤ) • x := if_pos rfl
  have yD : y D = (-2:ℤ) • spAct w x := if_neg ne.symm
  change AtomC.mk (cfg n {E,D} y) ∈ _
  apply (moving_atom_iff bij polys fz tr hn w hw v₁ v₂ ne r₁ r₂ e₁ e₂ ok₁ ok₂ y).mpr
  have wt : weight x=L-1 := by dsimp [L,x]; omega
  refine ⟨?_,?_,?_,?_⟩
  · intro A hA
    change A∈({E,D}:Finset PE) at hA
    simp only [Finset.mem_insert,Finset.mem_singleton] at hA
    rcases hA with rfl|rfl
    · rw [yE]; exact scaled_cut _ (Or.inl rfl) sx wt
    · rw [yD]; exact scaled_cut _ (Or.inr rfl) (act_signed w sx) ((act_weight w x).trans wt)
  · change separated (y E) (y D)
    rw [yE,yD]
    intro i
    rcases sep i with z|z
    · exact Or.inl (by simp [Pi.smul_apply,x,z])
    · exact Or.inr (by simp [Pi.smul_apply,w,x,z])
  · change y D= -spAct w (y E)
    rw [yD,yE,act_smul]; simp
  · change y E= -spAct w (y D)
    rw [yE,yD,act_smul,show spAct w (spAct w x)=x from ws]; simp

private theorem moving_half {n L : ℕ} (w : SPerm n) (y z : Vec n)
    (shape : (∀ i, y i = 0 ∨ y i = 2 ∨ y i = -2) ∧ weight y = L-1) (sep : separated y z)
    (rz : z= -spAct w y) (ry : y= -spAct w z) :
    ∃ x : Vec n, signed x ∧ weight x=L-1 ∧ spAct w (spAct w x)=x ∧ separated x (spAct w x) ∧
      y=(2:ℤ) • x ∧ z=(-2:ℤ) • spAct w x := by
  let x : Vec n := fun i => y i/2
  have eq : y=(2:ℤ) • x := by
    funext i; rcases shape.1 i with h|h|h <;> simp [x,Pi.smul_apply,h]
  have eq' : z=(-2:ℤ) • spAct w x := by rw [rz,eq,act_smul]; simp
  refine ⟨x,?_,?_,?_,?_,eq,eq'⟩
  · intro i; rcases shape.1 i with h|h|h <;> simp [x,h]
  · rw [← shape.2]
    unfold weight; congr 1; ext i
    rcases shape.1 i with h|h|h <;> simp [x,h]
  · rw [eq,eq',act_smul] at ry
    funext i
    have h := congrFun ry i
    simp [Pi.smul_apply] at h
    omega
  · intro i; have h := sep i
    rw [eq,eq'] at h
    simpa [Pi.smul_apply] using h

theorem classify_quarter_cap (bij : BIJ) (polys : POLYS) (fz : FZD) (tr : TRANSDIM)
    {p b e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x)
    (hn : 4≤L40MS.rk p b e) (hw : IsEven (stdRep p b e)) {a L : ℕ} (hl : 2≤L)
    (within : 2*(a+L)≤L40MS.rk p b e) (y : PE → Vec (L40MS.rk p b e)) :
    let f : Finset PE := {.P (1+a) L,.P (L40MS.rk p b e+1-a-L) L}
    AtomC.mk (cfg _ f y) ∈ atomsC _ .SR (stdRep p b e) →
      ∃ I : Items e, L40MSR.isRVx p b e (.C ⟨2*a,by omega⟩ I) = true ∧
        capAtom p b (2*a) I = AtomC.mk (cfg _ f y) := by
  classical
  let n := L40MS.rk p b e
  let w := stdRep p b e
  let E := PE.P (1+a) L
  let D := PE.P (n+1-a-L) L
  let f : Finset PE := {E,D}
  dsimp only
  intro ha
  obtain ⟨v₁,v₂,ne,r₁,r₂,e₁,e₂,ok₁,ok₂⟩ := cap_geom hn hl within
  obtain ⟨l1,sep,rz,ry⟩ := (moving_atom_iff bij polys fz tr hn w hw v₁ v₂ ne r₁ r₂ e₁ e₂ ok₁ ok₂ y).mp ha
  obtain ⟨x,sx,size,ws,dis,eq,eq'⟩ := moving_half (L := L) w (y E) (y D)
    (l1 E (Finset.mem_insert_self _ _)) sep rz ry
  obtain ⟨I,encoded,_⟩ := classify_item hp hb he x sx ws dis
  have capU : L40MSQ.capU e I=2*(L-1) := by rw [← cap_weight hp hb he I,encoded,size]
  refine ⟨I,?_,?_⟩
  · simp only [L40MSR.isRVx,L40MSR.qvR,L40MSQ.beta,Bool.and_eq_true,decide_eq_true_eq,capU] <;> omega
  · have al : 2*a/2=a := by omega
    have len : L40MSQ.capU e I/2+1=L := by rw [capU]; omega
    have key : capAtom p b (2*a) I = AtomC.mk (cfg n {PE.P (1+2*a/2) (L40MSQ.capU e I/2+1),
        PE.P (n+1-2*a/2-(L40MSQ.capU e I/2+1)) (L40MSQ.capU e I/2+1)}
        (fun A => if A=PE.P (1+2*a/2) (L40MSQ.capU e I/2+1) then (2:ℤ) • capLetters p b I
          else (-2:ℤ) • spAct w (capLetters p b I))) := rfl
    rw [key,al,len]
    apply congrArg AtomC.mk
    apply Finset.image_congr
    intro A hA
    apply congrArg (Prod.mk (Theta n A))
    change (if A=E then (2:ℤ) • capLetters p b I else (-2:ℤ) • spAct w (capLetters p b I))=y A
    have h : A=E ∨ A=D := by simpa [E,D,n] using hA
    rcases h with rfl|rfl
    · simpa [encoded] using eq.symm
    · rw [if_neg (show D≠E from ne.symm)]
      simpa [encoded] using eq'.symm

theorem support_trichotomy (fz : FZD) {n : ℕ} (hn : 4≤n) (odd : n%2=1)
    {f : Finset PE} (hf : f ⊆ polyElems n) (hc : IsCompat n f) (stable : f.image (Ref n .SR) = f)
    (one : (fOrbits n .SR f).card=1) :
    (∃ v L, f={.P v L} ∧ Ref n .SR (.P v L)=.P v L) ∨
      (∃ a L, 2≤L ∧ 2*(a+L)≤n ∧ f={.P (1+a) L,.P (n+1-a-L) L}) ∨ f=axisSet := by
  classical
  obtain ⟨A,hA,_⟩ := one_orbit_support stable one
  have quarter {v L} (h : PE.P v L ∈ f)
      (within : 1 ≤ wrep n (.P v L) ∧ 2*(wrep n (.P v L)+L-1)≤n) :
      ∃ a L, 2≤L ∧ 2*(a+L)≤n ∧ f={.P (1+a) L,.P (n+1-a-L) L} := by
    obtain ⟨hv,hL,_⟩ := DNM1Aux.p_mem.mp (hf h)
    have m := DNM1Aux.rep_mod n (.P v L)
    change wrep n (.P v L)%n = (v:ℤ)%n at m
    rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at m
    have vv : v=1+(v-1) := by omega
    have bound : 2*(v-1+L)≤n := by omega
    have g := cap_geom hn hL bound
    refine ⟨v-1,L,hL,bound,?_⟩
    have eq := orbit_support_at stable one h
    conv at eq => rhs; rw [vv]
    exact eq.trans (by rw [g.2.2.2.1])
  cases A with
  | D v c => exact Or.inr (Or.inr (diameter_atom_support fz hn odd hf hc stable one hA))
  | P v L =>
    by_cases fix : Ref n .SR (.P v L) = .P v L
    · exact Or.inl ⟨v,L,by simpa [fix] using orbit_support_at stable one hA,fix⟩
    · have hD := Finset.mem_image_of_mem (Ref n .SR) hA
      rw [stable] at hD
      have ok := (fz n hn _ (hf hA) _ (hf hD) (Ne.symm fix)).mp (hc _ hA _ hD (Ne.symm fix))
      have b := DNM1Aux.p_mem.mp (hf hA)
      apply Or.inr ∘ Or.inl
      rcases cap_quarter hn b.1 b.2 fix ok with first|second
      · exact quarter hA first
      · exact quarter hD second

def fChord (n L : ℕ) := placed n L (1+(n:ℤ)-(L:ℤ)/2)
def tChord (n L : ℕ) := placed n L (1+((n:ℤ)-L)/2)

private theorem high_anti_M {p b e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (odd : p.length%2=1)
    (no : Fin b.length → Option Bool) (pe : Fin e.length → Option Bool)
    (high : L40MS.lsize b no + L40MS.lsize e pe + 1 = L40MS.rk p b e) :
    L40MSR.isM p b e no pe = true := by
  have bb := BASEMSAux.size_bound b no
  have be := BASEMSAux.size_bound e pe
  have length := BASEMSAux.length_bound p (fun x hx => by have := hp x hx; omega)
  have rank : p.sum + b.sum + e.sum = L40MS.rk p b e := rfl
  have el : p.length = 1 := by omega
  have es : p.sum = 1 := by omega
  have p1 : p = [1] := by
    cases p with
    | nil => simp at el
    | cons a t =>
      have et : t = [] := List.length_eq_zero_iff.mp (by simpa using el)
      subst t
      simpa using es
  simp [L40MSR.isM,p1,L40MS.levT,Nat.add_assoc] at high ⊢
  omega

private theorem axis_core {n : ℕ} (w : SPerm n) (x z : Vec n)
    (full : ∀ i, x i=1 ∨ x i= -1) (k : Fin n)
    (opp : x k = -z k) (agree : ∀ i, i≠k → x i=z i)
    (wx : z= -spAct w x) (wz : x= -spAct w z) :
    signed (meetLetters x z) ∧ spAct w (meetLetters x z) = -meetLetters x z ∧
      weight (meetLetters x z) + 1 = n := by
  classical
  have off : x k ≠ z k := by have := full k; omega
  have same (i) (hi : i ≠ k) : meetLetters x z i = x i := if_pos (agree i hi)
  have zero : meetLetters x z k = 0 := if_neg off
  refine ⟨?_,?_,?_⟩
  · intro i
    by_cases h : i=k
    · exact Or.inl (h ▸ zero)
    · rw [same i h]; rcases full i with a|a <;> simp [a]
  · rw [act_meet,show spAct w x= -z by rw [wx,neg_neg],show spAct w z= -x by rw [wz,neg_neg]]
    funext i
    by_cases h : x i=z i <;> simp [meetLetters,h,Ne.symm,eq_comm]
  · have eq : (Finset.univ.filter fun i => meetLetters x z i ≠ 0) = Finset.univ.erase k := by
      ext i
      by_cases hi : i=k
      · subst i; simp [zero]
      · have nz : x i≠0 := by have := full i; omega
        simp [hi,same i hi,nz]
    unfold weight
    rw [eq,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    have := k.isLt
    omega

theorem axis_has_M_label (bij : BIJ) (polys : POLYS) (fz : FZD) (tr : TRANSDIM)
    {p b e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x)
    (ha : p.length%2=1) (hd : b.length%2=0) (hn : 4 ≤ L40MS.rk p b e)
    (y : PE → Vec (L40MS.rk p b e)) (atom : AtomC.mk (cfg _ axisSet y) ∈ atomsC _ .SR (stdRep p b e)) :
    ∃ no pe, L40MSR.isM p b e no pe = true ∧
      readLabels true (antiLabel (p := p) no pe) = meetLetters (y (.D 1 0)) (y (.D 1 1)) := by
  obtain ⟨face,wx,wz⟩ := (axis_atom bij polys fz tr hn (rank_odd hp hb he ha hd) (stdRep_even p b e hb hd) y).mp atom
  obtain ⟨full,⟨k,opp,agree⟩,_⟩ := (axis_face bij polys fz hn y).mp face
  obtain ⟨hs,anti,wt⟩ := axis_core (stdRep p b e) _ _ (full _ (by simp [axisSet])) k opp agree wx wz
  obtain ⟨l,eq,_⟩ := (signed_eigen_labels hp hb he true _).mp ⟨hs,fun i => congrFun anti i⟩
  rw [← antiLabel_eta l] at eq
  rw [← eq,anti_weight] at wt
  exact ⟨_,_,high_anti_M hp ha _ _ wt,eq⟩

private theorem parity_diff {n : ℕ} {x z : Vec n} {k : Fin n} (full : x k=1 ∨ x k= -1)
    (opp : x k= -z k) (agree : ∀ i, i≠k → x i=z i) : nneg x % 2 ≠ nneg z % 2 := by
  classical
  let negs := fun v : Vec n => Finset.univ.filter fun i => v i<0
  have add (u v : Vec n) (hu : u k=1) (hv : v k= -1) (same : ∀ i, i≠k → u i=v i) :
      nneg v = nneg u + 1 := by
    have sets : negs v = insert k (negs u) := by
      ext i
      by_cases h : i=k
      · subst i; simp [negs,hv]
      · simp [negs,h,same i h]
    change (negs v).card = (negs u).card + 1
    rw [sets,Finset.card_insert_of_notMem (by simp [negs,hu])]
  rcases full with h|h
  · have := add x z h (by omega) agree
    omega
  · have := add z x (by omega) h (fun i hi => (agree i hi).symm)
    omega

private theorem axis_frame_parity (bij : BIJ) (polys : POLYS) (fz : FZD) {n : ℕ} (hn : 4≤n) :
    nneg (xtwo n (.D 1 0)) % 2 ≠ nneg (xtwo n (.D 1 1)) % 2 := by
  let u : SPerm n := (Equiv.refl _,fun _ => false)
  have hu : IsEven u := by simp [u,IsEven]
  have eq : cfg n axisSet (xtwo n) = sigma n axisSet u :=
    Finset.image_congr (fun E _ => by
      apply congrArg (Prod.mk (Theta n E))
      funext i
      simp [u,fvec,spAct])
  have face : IsFace n (cfg n axisSet (xtwo n)) :=
    ⟨axisSet,axis_subset hn,axis_compat fz hn,u,hu,eq⟩
  obtain ⟨full,⟨k,opp,agree⟩,_⟩ := (axis_face bij polys fz hn _).mp face
  exact parity_diff (full _ (by simp [axisSet]) k) opp agree

private theorem axis_complete (bij : BIJ) (polys : POLYS) (fz : FZD) (tr : TRANSDIM)
    {n : ℕ} (hn : 4≤n) (odd : n%2=1) {w : SPerm n} (hw : IsEven w) (H : Vec n)
    (k : Fin n) (hz : H k=0) (full : ∀ i, i≠k → H i=1 ∨ H i= -1)
    (hH : spAct w H= -H) (hK : spAct w (ev n k.val)=ev n k.val) :
    ∃ y : PE → Vec n, AtomC.mk (cfg n axisSet y) ∈ atomsC n .SR w ∧
      meetLetters (y (.D 1 0)) (y (.D 1 1)) = H := by
  let u := H + ev n k.val
  let v := H - ev n k.val
  have hu : u k=1 := by simp [u,ev,hz]
  have hv : v k= -1 := by simp [v,ev,hz]
  have away (i : Fin n) (hi : i≠k) : u i=H i ∧ v i=H i := by
    simp [u,v,ev,show i.val≠k.val from fun e => hi (Fin.ext e)]
  have wu : spAct w u= -v := by rw [show u=H+ev n k.val from rfl,act_add,hH,hK]; dsimp [v]; abel
  have wv : spAct w v= -u := by rw [show v=H-ev n k.val from rfl,act_sub,hH,hK]; dsimp [u]; abel
  have par := parity_diff (x := u) (z := v) (Or.inl hu) (by omega)
    (fun i hi => (away i hi).1.trans (away i hi).2.symm)
  have refpar := axis_frame_parity bij polys fz hn
  have build (x z : Vec n) (xx : x k=1 ∨ x k= -1) (xz : x k= -z k)
      (xx' : ∀ i, i≠k → x i=H i ∧ z i=H i) (wx : spAct w x= -z) (wz : spAct w z= -x)
      (px : nneg x % 2=nneg (xtwo n (.D 1 0))%2) (pz : nneg z%2=nneg (xtwo n (.D 1 1))%2) :
      ∃ y : PE → Vec n, AtomC.mk (cfg n axisSet y) ∈ atomsC n .SR w ∧
        meetLetters (y (.D 1 0)) (y (.D 1 1)) = H := by
    let y (E : PE) := if E=PE.D 1 0 then x else z
    have h₀ : y (.D 1 0)=x := if_pos rfl
    have h₁ : y (.D 1 1)=z := if_neg (by decide)
    refine ⟨y,(axis_atom bij polys fz tr hn odd hw y).mpr ⟨?_,?_,?_⟩,?_⟩
    · apply (axis_face bij polys fz hn y).mpr
      refine ⟨?_,⟨k,by rwa [h₀,h₁],fun i hi => by rw [h₀,h₁,(xx' i hi).1,(xx' i hi).2]⟩,?_⟩
      · intro E hE i
        simp only [axisSet,Finset.mem_insert,Finset.mem_singleton] at hE
        rcases hE with rfl|rfl
        · rw [h₀]
          by_cases h : i=k
          · exact h ▸ xx
          · rw [(xx' i h).1]; exact full i h
        · rw [h₁]
          by_cases h : i=k
          · subst i; omega
          · rw [(xx' i h).2]; exact full i h
      · intro E hE
        simp only [axisSet,Finset.mem_insert,Finset.mem_singleton] at hE
        rcases hE with rfl|rfl
        · simpa only [h₀] using px
        · simpa only [h₁] using pz
    · rw [h₀,h₁,wx,neg_neg]
    · rw [h₀,h₁,wz,neg_neg]
    · rw [h₀,h₁]
      funext i
      by_cases h : i=k
      · subst i; simp [meetLetters,show x k≠z k by omega,hz]
      · simp [meetLetters,(xx' i h).1,(xx' i h).2]
  by_cases p : nneg u%2 = nneg (xtwo n (.D 1 0))%2
  · exact build u v (Or.inl hu) (by omega) away wu wv p (by omega)
  · exact build v u (Or.inr hv) (by omega) (fun i hi => (away i hi).symm)
      wv wu (by omega) (by omega)

private theorem fixed_unit {n : ℕ} (w : SPerm n) (k : Fin n) (perm : w.1 k=k)
    (sign : w.2 k=false) : spAct w (ev n k.val) = ev n k.val := by
  funext i
  by_cases hi : i=k
  · subst i
    have inv : w.1.symm k=k := by rw [← perm,Equiv.symm_apply_apply,perm]
    simp [spAct,inv,sign,ev]
  · have diff : (w.1.symm i).val ≠ k.val := by
      intro e
      exact hi (((w.1.symm_apply_eq).mp (Fin.ext e)).trans perm)
    have diff' : i.val ≠ k.val := fun e => hi (Fin.ext e)
    simp [spAct,ev,diff,diff']

theorem M_has_axis_atom (bij : BIJ) (polys : POLYS) (fz : FZD) (tr : TRANSDIM)
    {p b e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x)
    (ha : p.length%2=1) (hd : b.length%2=0) (hn : 4 ≤ L40MS.rk p b e)
    (no : Fin b.length → Option Bool) (pe : Fin e.length → Option Bool) (M : L40MSR.isM p b e no pe=true) :
    ∃ y : PE → Vec (L40MS.rk p b e), AtomC.mk (cfg _ axisSet y) ∈ atomsC _ .SR (stdRep p b e) ∧
      meetLetters (y (.D 1 0)) (y (.D 1 1)) = readLabels true (antiLabel (p := p) no pe) := by
  classical
  have h : p=[1] ∧ L40MS.levT b e no pe=L40MS.rk p b e := by simpa [L40MSR.isM] using M
  obtain ⟨rfl,hL⟩ := h
  let c : Cycle [1] b e := .po 0
  let t : Fin c.len := ⟨0,by change 0<1; decide⟩
  let k := c.coord t
  let H := readLabels true (antiLabel (p := [1]) no pe)
  have hH := read_eigen hp hb he true (antiLabel no pe)
  have zero : H k=0 := by
    change readLabels true (antiLabel (p := [1]) no pe) (c.coord t)=0
    rw [read_at]
    rfl
  have wt : weight H + 1 = L40MS.rk [1] b e := by
    rw [show weight H = _ from anti_weight no pe]
    unfold L40MS.levT at hL; omega
  have full : ∀ i, i≠k → H i=1 ∨ H i= -1 := by
    let nz := Finset.univ.filter fun i => H i≠0
    have incl : nz ⊆ Finset.univ.erase k := by
      intro j hj
      apply Finset.mem_erase.mpr
      exact ⟨fun eq => (Finset.mem_filter.mp hj).2 (eq ▸ zero),Finset.mem_univ _⟩
    have eq : nz = Finset.univ.erase k := Finset.eq_of_subset_of_card_le incl (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
      change _ ≤ weight H; omega)
    intro j hj
    have mem : j ∈ nz := eq ▸ Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩
    have notzero := (Finset.mem_filter.mp mem).2
    rcases hH.1 j with z|z|z <;> first | exact (notzero z).elim | exact Or.inl z | exact Or.inr z
  have rt : finRotate c.len t=t := by apply Fin.ext; have h := (finRotate c.len t).isLt; change _<1 at h; change _=0; omega
  have perm : (stdRep [1] b e).1 k=k := (c.rotate t).trans (congrArg c.coord rt)
  have sign : (stdRep [1] b e).2 k=false := c.sign_coord hb t
  exact axis_complete bij polys fz tr hn (rank_odd hp hb he ha hd) (stdRep_even _ _ _ hb hd) H k
    zero full (funext hH.2) (fixed_unit _ k perm sign)

private theorem axis_face_unique (bij : BIJ) (polys : POLYS) (fz : FZD) {n : ℕ} (hn : 4≤n)
    (y z : PE → Vec n) (fy : IsFace n (cfg n axisSet y)) (fz' : IsFace n (cfg n axisSet z))
    (same : meetLetters (y (.D 1 0)) (y (.D 1 1)) = meetLetters (z (.D 1 0)) (z (.D 1 1))) :
    cfg n axisSet y = cfg n axisSet z := by
  have h₀ : PE.D 1 0 ∈ axisSet := by simp [axisSet]
  have read (u : PE → Vec n) (f : IsFace n (cfg n axisSet u)) :
      ∃ k : Fin n, (u (.D 1 0) k=1 ∨ u (.D 1 0) k= -1) ∧ u (.D 1 0) k= -u (.D 1 1) k ∧
        meetLetters (u (.D 1 0)) (u (.D 1 1)) k=0 ∧
        (∀ i, i≠k → (meetLetters (u (.D 1 0)) (u (.D 1 1)) i = u (.D 1 0) i ∧
          u (.D 1 0) i=u (.D 1 1) i ∧ u (.D 1 0) i≠0)) ∧
        nneg (u (.D 1 0))%2=nneg (xtwo n (.D 1 0))%2 := by
    obtain ⟨full,⟨k,opp,agree⟩,par⟩ := (axis_face bij polys fz hn u).mp f
    have atK := full _ h₀ k
    refine ⟨k,atK,opp,if_neg (by omega),?_,par _ h₀⟩
    intro i hi
    have h := full _ h₀ i
    exact ⟨if_pos (agree i hi),agree i hi,by omega⟩
  obtain ⟨k,fk,ok,zk,away,par⟩ := read y fy
  obtain ⟨j,fj,oj,zj,away',par'⟩ := read z fz'
  have jk : j=k := by
    by_contra ne
    have h := away j ne
    exact h.2.2 (h.1.symm.trans ((congrFun same j).trans zj))
  subst j
  have reg i (hi : i≠k) := (away i hi).1.symm.trans ((congrFun same i).trans (away' i hi).1)
  have head : y (.D 1 0) k=z (.D 1 0) k := by
    by_contra diff
    exact parity_diff fk (by omega) reg (par.trans par'.symm)
  apply Finset.image_congr
  intro E hE
  apply congrArg (Prod.mk (Theta n E))
  funext i
  have hE' : E = PE.D 1 0 ∨ E = PE.D 1 1 := by simpa [axisSet] using hE
  rcases hE' with rfl|rfl
  · by_cases eq : i=k
    · exact eq ▸ head
    · exact reg i eq
  · by_cases eq : i=k
    · subst i; omega
    · exact (away i eq).2.1.symm.trans ((reg i eq).trans (away' i eq).2.1)

private theorem fChord_data {n L : ℕ} (hn : 4 ≤ n) (hL : 2≤L ∧ L<n) (hpar : L%2=0) :
    fChord n L ∈ polyElems n ∧ Ref n .SR (fChord n L) = fChord n L ∧ eps n .SR (fChord n L) = 1 := by
  let x : ℤ := 1+n-(L:ℤ)/2
  have center : doubleCenter n (placed n L x) = 2*n := by
    dsimp only [doubleCenter]
    rw [placed_window hn x (by dsimp [x]; constructor <;> omega)]
    change 2*x+L-2=2*n
    dsimp [x]; omega
  refine ⟨placed_valid hn hL _,(fixed_chord_iff hn (placed_pos hn x)).mpr (Or.inl center),?_⟩
  exact (chord_eps (v := (x%n).toNat) (L := L) hn).trans (if_pos center)

private theorem tChord_data {n L : ℕ} (hn : 4 ≤ n) (hL : 2≤L ∧ L<n) (hpar : (n-L)%2=0) :
    tChord n L ∈ polyElems n ∧ Ref n .SR (tChord n L) = tChord n L ∧ eps n .SR (tChord n L) = -1 := by
  let x : ℤ := 1+((n:ℤ)-L)/2
  have center : doubleCenter n (placed n L x) = n := by
    dsimp only [doubleCenter]
    rw [placed_window hn x (by dsimp [x]; constructor <;> omega)]
    change 2*x+L-2=n
    dsimp [x]; omega
  refine ⟨placed_valid hn hL _,(fixed_chord_iff hn (placed_pos hn x)).mpr (Or.inr center),?_⟩
  apply (chord_eps (v := (x%n).toNat) (L := L) hn).trans
  exact if_neg (show doubleCenter n (placed n L x) ≠ 2*n by omega)

noncomputable def fCutAtom {p b e : List ℕ} (po : Fin p.length → Option Bool) (pe : Fin e.length → Option Bool) :
    AtomC (L40MS.rk p b e) :=
  ⟨{(Theta _ (fChord (L40MS.rk p b e) (L40MS.levF p e po pe)),
    (-2:ℤ) • readLabels false (stableLabel po pe))}⟩

noncomputable def tCutAtom {p b e : List ℕ} (no : Fin b.length → Option Bool) (pe : Fin e.length → Option Bool) :
    AtomC (L40MS.rk p b e) :=
  ⟨{(Theta _ (tChord (L40MS.rk p b e) (L40MS.levT b e no pe)),
    (2:ℤ) • readLabels true (antiLabel no pe))}⟩

theorem fCut_mem (bij : BIJ) (polys : POLYS) (fz : FZD) (tr : TRANSDIM)
    {p b e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x)
    (hn : 4 ≤ L40MS.rk p b e) (hw : IsEven (stdRep p b e))
    (po : Fin p.length → Option Bool) (pe : Fin e.length → Option Bool)
    (cut : L40MSR.isRVx p b e (.N (.F po pe)) = true) :
    fCutAtom po pe ∈ atomsC (L40MS.rk p b e) .SR (stdRep p b e) := by
  let L := L40MS.levF p e po pe
  have cond : (L % 2=0 ∧ L ≤ L40MS.rk p b e) ∧ 2≤L ∧ L+1≤L40MS.rk p b e := by
    simpa [L,L40MSR.isRVx,L40MSR.qvR,and_assoc] using cut
  obtain ⟨valid,fixed,eps'⟩ := fChord_data hn ⟨cond.2.1,cond.2.2⟩ cond.1.1
  have eig := read_eigen hp hb he false (stableLabel po pe)
  refine (cut_atom_iff bij polys fz tr hn valid hw _).mpr ⟨scaled_cut _ (Or.inr rfl) eig.1 ?_,fixed,?_⟩
  · rw [stable_weight] <;> dsimp [L,L40MS.levF] <;> omega
  · change _ = eps _ .SR (fChord _ L) • _
    rw [eps',one_smul,act_smul]
    exact congrArg (fun v => (-2:ℤ) • v) (funext eig.2).symm

theorem tCut_mem (bij : BIJ) (polys : POLYS) (fz : FZD) (tr : TRANSDIM)
    {p b e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x)
    (hn : 4 ≤ L40MS.rk p b e) (hw : IsEven (stdRep p b e))
    (no : Fin b.length → Option Bool) (pe : Fin e.length → Option Bool)
    (cut : L40MSR.isRVx p b e (.N (.T no pe)) = true) (ordinary : L40MSR.isM p b e no pe = false) :
    tCutAtom no pe ∈ atomsC (L40MS.rk p b e) .SR (stdRep p b e) := by
  let L := L40MS.levT b e no pe
  have cond : ((L40MS.rk p b e-L)%2=0 ∧ L40MS.rk p b e-L ≤ L40MS.rk p b e) ∧
      2≤L ∧ L+1≤L40MS.rk p b e := by
    simpa [L,L40MSR.isRVx,L40MSR.qvR,ordinary,and_assoc] using cut
  obtain ⟨valid,fixed,eps'⟩ := tChord_data hn ⟨cond.2.1,cond.2.2⟩ cond.1.1
  have eig := read_eigen hp hb he true (antiLabel no pe)
  refine (cut_atom_iff bij polys fz tr hn valid hw _).mpr ⟨scaled_cut _ (Or.inl rfl) eig.1 ?_,fixed,?_⟩
  · rw [anti_weight] <;> dsimp [L,L40MS.levT] <;> omega
  · change _ = eps _ .SR (tChord _ L) • _
    rw [eps',neg_one_smul,act_smul]
    have eq : spAct (stdRep p b e) (readLabels true (antiLabel no pe)) = -readLabels true (antiLabel no pe) :=
      funext eig.2
    simp [eq]

private theorem cut_half {n L : ℕ} (w : SPerm n) (anti : Bool) (y : Vec n)
    (shape : (∀ i, y i = 0 ∨ y i = 2 ∨ y i = -2) ∧ weight y = L-1)
    (fix : y = (if anti then (-1:ℤ) else 1) • spAct w y) :
    ∃ x : Vec n, signed x ∧ weight x = L-1 ∧ (∀ j, spAct w x j = flipZ anti (x j)) ∧
      y = (if anti then (2:ℤ) else -2) • x := by
  let x : Vec n := fun i => if anti then y i/2 else -(y i/2)
  have h (i) := shape.1 i
  have hv : y = (if anti then (2:ℤ) else -2) • x := by
    funext i
    rcases h i with hz|hz|hz <;> cases anti <;> simp [x,hz,Pi.smul_apply]
  refine ⟨x,?_,?_,?_,hv⟩
  · intro i
    rcases h i with hz|hz|hz <;> cases anti <;> simp [x,hz]
  · rw [← shape.2]
    unfold weight
    congr 1
    ext i
    rcases h i with hz|hz|hz <;> cases anti <;> simp [x,hz]
  · rw [hv,act_smul] at fix
    intro j
    have f := congrFun fix j
    cases anti <;> simp [flipZ,Pi.smul_apply] at f ⊢ <;> omega

private theorem fixed_start {n v L : ℕ} (hn : 4≤n) (hv : v<n)
    (hL : 2≤L ∧ L<n) :
    (doubleCenter n (.P v L) = 2*n → L%2=0 ∧ PE.P v L = fChord n L) ∧
    (doubleCenter n (.P v L) = n → (n-L)%2=0 ∧ PE.P v L = tChord n L) := by
  have step (x : ℤ) (eq : wrep n (.P v L) = x) : PE.P v L=placed n L x := by
    apply congrArg (fun k => PE.P k L)
    have h := DNM1Aux.rep_mod n (.P v L)
    rw [eq] at h
    change x%n = (v:ℤ)%n at h
    rw [Int.emod_eq_of_lt (a := (v:ℤ)) (by omega) (by omega)] at h
    exact (congrArg Int.toNat h).symm
  constructor <;> intro h <;> dsimp [doubleCenter,plen] at h
  · exact ⟨by omega,step _ (by omega)⟩
  · exact ⟨by omega,step _ (by omega)⟩

theorem classify_cut (bij : BIJ) (polys : POLYS) (fz : FZD) (tr : TRANSDIM)
    {p b e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x)
    (hn : 4≤L40MS.rk p b e) (hw : IsEven (stdRep p b e)) {v L : ℕ}
    (valid : PE.P v L ∈ polyElems (L40MS.rk p b e)) (y : Vec (L40MS.rk p b e))
    (atom : AtomC.mk {(Theta _ (.P v L),y)} ∈ atomsC _ .SR (stdRep p b e)) :
    (∃ po pe, L40MSR.isRVx p b e (.N (.F po pe)) = true ∧
      fCutAtom po pe = AtomC.mk {(Theta _ (.P v L),y)}) ∨
    (∃ no pe, L40MSR.isRVx p b e (.N (.T no pe)) = true ∧ L40MSR.isM p b e no pe = false ∧
      tCutAtom no pe = AtomC.mk {(Theta _ (.P v L),y)}) := by
  let n := L40MS.rk p b e
  obtain ⟨shape,fix,eq⟩ := (cut_atom_iff bij polys fz tr hn valid hw y).mp atom
  obtain ⟨hv,h₂,hl⟩ := DNM1Aux.p_mem.mp valid
  have hL : 2≤L ∧ L<n := ⟨h₂,by dsimp [n]; omega⟩
  have origin := fixed_start hn hv hL
  have sign := chord_eps (v := v) (L := L) hn
  rcases (fixed_chord_iff hn hv).mp fix with f|t
  · left
    rw [sign,if_pos f] at eq
    obtain ⟨x,sx,size,eig,yx⟩ := cut_half (L := L) (stdRep p b e) false y shape eq
    obtain ⟨l,labels,_⟩ := (signed_eigen_labels hp hb he false x).mp ⟨sx,eig⟩
    let po := fun i => l.val (.po i)
    let pe := fun i => l.val (.pe i)
    have xeq : readLabels false (stableLabel (b := b) po pe) = x := by
      rw [show stableLabel (b := b) po pe=l from stableLabel_eta l,labels]
    have elev : L40MS.levF p e po pe = L := by
      rw [← xeq,stable_weight] at size
      unfold L40MS.levF; omega
    obtain ⟨par,chord⟩ := origin.1 f
    refine ⟨po,pe,?_,?_⟩
    · simp [L40MSR.isRVx,L40MSR.qvR,elev,par,h₂] <;> omega
    · change AtomC.mk {(Theta _ (fChord _ _),(-2:ℤ) • readLabels false (stableLabel po pe))} = _
      rw [elev,← chord,xeq]
      exact congrArg (fun z => AtomC.mk {(Theta _ (.P v L),z)}) yx.symm
  · right
    have ne : doubleCenter n (.P v L) ≠ 2*n := by dsimp only [n]; omega
    rw [sign,if_neg ne] at eq
    obtain ⟨x,sx,size,eig,yx⟩ := cut_half (L := L) (stdRep p b e) true y shape eq
    obtain ⟨l,labels,_⟩ := (signed_eigen_labels hp hb he true x).mp ⟨sx,eig⟩
    let no := fun i => l.val (.no i)
    let pe := fun i => l.val (.pe i)
    have xeq : readLabels true (antiLabel (p := p) no pe) = x := by
      rw [show antiLabel (p := p) no pe=l from antiLabel_eta l,labels]
    have elev : L40MS.levT b e no pe = L := by
      rw [← xeq,anti_weight] at size
      unfold L40MS.levT; omega
    obtain ⟨par,chord⟩ := origin.2 t
    have m : L40MSR.isM p b e no pe=false := by simp [L40MSR.isM,elev] <;> omega
    refine ⟨no,pe,?_,m,?_⟩
    · simp [L40MSR.isRVx,L40MSR.qvR,m,elev,par,h₂] <;> omega
    · change AtomC.mk {(Theta _ (tChord _ _),(2:ℤ) • readLabels true (antiLabel no pe))} = _
      rw [elev,← chord,xeq]
      exact congrArg (fun z => AtomC.mk {(Theta _ (.P v L),z)}) yx.symm

private theorem face_sub {n : ℕ} {σ τ : Finset (Vec n × Vec n)}
    (hf : IsFace n σ) (hsub : τ ⊆ σ) : IsFace n τ := by
  classical
  obtain ⟨f,hf,hc,u,hu,rfl⟩ := hf
  let t := f.filter fun E => (Theta n E, fvec n u E) ∈ τ
  have sub : t ⊆ f := Finset.filter_subset _ _
  refine ⟨t,sub.trans hf,fun E h F h' => hc E (sub h) F (sub h'),u,hu,?_⟩
  ext p
  constructor
  · intro hp
    obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp (hsub hp)
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hE,hp⟩)
  · intro hp
    obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.mem_filter.mp hE).2

private theorem face_single_valued {n : ℕ} {σ : Finset (Vec n × Vec n)}
    (bij : BIJ) (hn : 4 ≤ n) (hf : IsFace n σ) {a y z : Vec n}
    (hy : (a,y) ∈ σ) (hz : (a,z) ∈ σ) : y = z := by
  obtain ⟨f,hs,_,u,_,rfl⟩ := hf
  obtain ⟨E,hE,ex⟩ := Finset.mem_image.mp hy
  obtain ⟨D,hD,dx⟩ := Finset.mem_image.mp hz
  have same : E = D := (bij n hn).2.1 (hs hE) (hs hD)
    ((congrArg Prod.fst ex).trans (congrArg Prod.fst dx).symm)
  subst D
  exact (congrArg Prod.snd ex).symm.trans (congrArg Prod.snd dx)

private theorem compat_of_cfg_face {n : ℕ} (bij : BIJ) (hn : 4 ≤ n)
    {f : Finset PE} (hf : f ⊆ polyElems n) {y : PE → Vec n}
    (face : IsFace n (cfg n f y)) : IsCompat n f := by
  classical
  obtain ⟨t,ht,hc,u,_,eq⟩ := face
  have sub : f ⊆ t := by
    intro E hE
    have p : (Theta n E, y E) ∈ cfg n f y := Finset.mem_image_of_mem _ hE
    rw [eq] at p
    obtain ⟨D,hD,hd⟩ := Finset.mem_image.mp p
    have same : D = E := (bij n hn).2.1 (ht hD) (hf hE) (congrArg Prod.fst hd)
    exact same ▸ hD
  exact fun E hE D hD => hc E (sub hE) D (sub hD)

/-- The exceptional coordinate of two opposite-colour diameter labels is intrinsic. -/
private theorem same_exception {n : ℕ} {x z : Vec n} {s t : Bool} {k j : Fin n}
    (full : ∀ i, x i = 1 ∨ x i = -1)
    (opp : labD x s k = -labD z s k)
    (agree : ∀ i, i ≠ j → labD x t i = labD z t i) : k = j := by
  by_contra ne
  have eq := agree k ne
  have hk := full k
  cases s <;> cases t <;> simp [labD] at eq opp <;> omega

/-- Local face rules glue on a union of reflected polygon sets in odd rank.
    The two diameter colours always occur together in one member. -/
private theorem glue_configs {ι : Type} [Fintype ι] {n : ℕ}
    (bij : BIJ) (polys : POLYS) (fz : FZD) (hn : 4 ≤ n) (odd : n % 2 = 1)
    (d : ι → Finset PE) (y : PE → Vec n) (valid : ∀ a, d a ⊆ polyElems n)
    (stable : ∀ a, (d a).image (Ref n .SR) = d a)
    (pairs : ∀ a b, IsFace n (cfg n (d a ∪ d b) y)) :
    IsFace n (cfg n (Finset.univ.biUnion d) y) := by
  classical
  let f := Finset.univ.biUnion d
  have mem {E} : E ∈ f ↔ ∃ a, E ∈ d a := by simp [f]
  have sub a b : d a ∪ d b ⊆ polyElems n := Finset.union_subset (valid a) (valid b)
  have hc a b := compat_of_cfg_face bij hn (sub a b) (pairs a b)
  have rules a b := (unitProof_VECD bij polys fz n hn _ (sub a b) (hc a b) y).mp (pairs a b)
  have hvalid : f ⊆ polyElems n := by
    intro E h; obtain ⟨a,ha⟩ := mem.mp h; exact valid a ha
  have hcomp : IsCompat n f := by
    intro E hE D hD
    obtain ⟨a,ha⟩ := mem.mp hE
    obtain ⟨b,hb⟩ := mem.mp hD
    exact hc a b E (Finset.mem_union_left _ ha) D (Finset.mem_union_right _ hb)
  have diam a {v c} (h : PE.D v c ∈ d a) : v=1 ∧ PE.D 1 0 ∈ d a ∧ PE.D 1 1 ∈ d a :=
    stable_diameter fz hn odd (valid a) (by simpa only [Finset.union_self] using hc a a)
      (stable a) h
  have notOne : ¬oneCol f := by
    rintro ⟨⟨E,hE,hd⟩,col⟩
    cases E with
    | P => contradiction
    | D v c =>
      obtain ⟨a,ha⟩ := mem.mp hE
      obtain ⟨_,h₀,h₁⟩ := diam a ha
      exact Nat.zero_ne_one (col _ (mem.mpr ⟨a,h₀⟩) _ (mem.mpr ⟨a,h₁⟩) rfl rfl)
  apply (unitProof_VECD bij polys fz n hn f hvalid hcomp y).mpr
  refine ⟨⟨?_,?_⟩,?_,fun h => (notOne h).elim,fun h => (notOne h).elim,?_,?_⟩
  · intro E hE
    obtain ⟨h,ch⟩ := Finset.mem_filter.mp hE
    obtain ⟨a,ha⟩ := mem.mp h
    exact (rules a a).1.1 E (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ ha,ch⟩)
  · intro E hE hd
    obtain ⟨a,ha⟩ := mem.mp hE
    exact (rules a a).1.2 E (Finset.mem_union_left _ ha) hd
  · intro E hE D hD
    obtain ⟨h,ch⟩ := Finset.mem_filter.mp hE
    obtain ⟨h',ch'⟩ := Finset.mem_filter.mp hD
    obtain ⟨a,ha⟩ := mem.mp h
    obtain ⟨b,hb⟩ := mem.mp h'
    exact (rules a b).2.1 E (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ ha,ch⟩)
      D (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hb,ch'⟩)
  · intro v h₀ _
    obtain ⟨a,ha⟩ := mem.mp h₀
    obtain ⟨rfl,h₀',h₁'⟩ := diam a ha
    have B a' := (rules a a').2.2.2.2.1 1 (Finset.mem_union_left _ h₀')
      (Finset.mem_union_left _ h₁')
    obtain ⟨s,k,opp,agree,_⟩ := B a
    refine ⟨s,k,opp,agree,?_⟩
    intro E hE ch
    obtain ⟨b,hb⟩ := mem.mp hE
    obtain ⟨t,j,_,agree',rule⟩ := B b
    have full := (rules a a).1.2 _ (Finset.mem_union_left _ h₀') rfl
    obtain rfl := same_exception full opp agree'
    exact rule E (Finset.mem_union_right _ hb) ch
  · intro E hE ch
    obtain ⟨a,ha⟩ := mem.mp hE
    exact (rules a a).2.2.2.2.2 E (Finset.mem_union_left _ ha) ch

theorem sr_flag {n : ℕ} (bij : BIJ) (polys : POLYS) (fz : FZD) (tr : TRANSDIM)
    (hn : 4 ≤ n) (odd : n % 2 = 1) {w : SPerm n} (hw : IsEven w)
    {As : Finset (AtomC n)} (sub : As ⊆ atomsC n .SR w) :
    As ∈ Kc n .SR w ↔ ∀ A ∈ As, ∀ B ∈ As, A ≠ B → IsFace n (A.val ∪ B.val) := by
  classical
  have cpf := (tr bij polys n hn .SR w hw).1
  rw [mem_Kc_iff, and_iff_right sub, cpf]
  constructor
  · intro h A hA B hB _
    exact face_sub h (Finset.union_subset (fun _ hp => Finset.mem_biUnion.mpr ⟨A,hA,hp⟩)
      (fun _ hp => Finset.mem_biUnion.mpr ⟨B,hB,hp⟩))
  · intro edges
    let ι := {A // A ∈ As}
    have pres (a : ι) := atom_presentation bij polys tr hn hw (sub a.property)
    choose d valid compat u even eq stable orbit using pres
    have pair (a b : ι) : IsFace n (a.val.val ∪ b.val.val) := by
      by_cases h : a.val = b.val
      · rw [h,Finset.union_self,eq b]
        exact ⟨d b,valid b,compat b,u b,even b,rfl⟩
      · exact edges _ a.property _ b.property h
    let y (E : PE) : Vec n := if h : ∃ a : ι, E ∈ d a then fvec n (u h.choose) E else 0
    have eval (a : ι) {E} (hE : E ∈ d a) : y E = fvec n (u a) E := by
      have has : ∃ b : ι, E ∈ d b := ⟨a,hE⟩
      dsimp only [y]
      rw [dif_pos has]
      apply face_single_valued bij hn (pair has.choose a) (a := Theta n E)
      · apply Finset.mem_union_left
        rw [eq]
        exact Finset.mem_image_of_mem _ has.choose_spec
      · apply Finset.mem_union_right
        rw [eq]
        exact Finset.mem_image_of_mem _ hE
    have configs (a : ι) : cfg n (d a) y = a.val.val := by
      rw [eq]
      exact Finset.image_congr (fun E hE => Prod.ext rfl (eval a hE))
    have pairs (a b : ι) : IsFace n (cfg n (d a ∪ d b) y) := by
      have joined : cfg n (d a ∪ d b) y = cfg n (d a) y ∪ cfg n (d b) y :=
        Finset.image_union _ _
      rw [joined,configs,configs]
      exact pair a b
    have whole := glue_configs bij polys fz hn odd d y valid (fun a => (stable a).1) pairs
    have eqU : cfg n (Finset.univ.biUnion d) y = As.biUnion AtomC.val := by
      ext p
      constructor
      · rintro hp
        obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp hE
        apply Finset.mem_biUnion.mpr
        refine ⟨a.val,a.property,?_⟩
        rw [← configs a]
        exact Finset.mem_image_of_mem _ ha
      · intro hp
        obtain ⟨A,hA,hp⟩ := Finset.mem_biUnion.mp hp
        let a : ι := ⟨A,hA⟩
        change p ∈ a.val.val at hp
        rw [← configs a] at hp
        obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hE⟩)
    rwa [← eqU]

abbrev Quarter (p b e : List ℕ) := L40MSQ.QVx p.length b.length e.length (L40MS.rk p b e + 1)

/-- A valid model vertex names its concrete atom. On the diameter orbit the common
    label together with the prescribed parity determines both colour vectors. -/
def names {p b e : List ℕ} (A : AtomC (L40MS.rk p b e)) : Quarter p b e → Prop
  | .N (.F po pe) => A=fCutAtom po pe
  | .N (.T no pe) =>
    if L40MSR.isM p b e no pe then
      ∃ y : PE → Vec (L40MS.rk p b e), A.val=cfg _ axisSet y ∧
        meetLetters (y (.D 1 0)) (y (.D 1 1))=readLabels true (antiLabel no pe)
    else A=tCutAtom no pe
  | .N (.D _ _ _ _) => False
  | .C al I => A=capAtom p b al.val I

private theorem atom_eq {n : ℕ} {A B : AtomC n} (h : A.val=B.val) : A=B := by cases A; cases B; cases h; rfl

private noncomputable def polygonSupport (n : ℕ) (σ : Finset (Vec n × Vec n)) : Finset PE :=
  (polyElems n).filter fun E => Theta n E ∈ σ.image Prod.fst

private theorem polygonSupport_cfg (bij : BIJ) {n : ℕ} (hn : 4≤n) {f : Finset PE}
    (hf : f ⊆ polyElems n) (y : PE → Vec n) : polygonSupport n (cfg n f y)=f := by
  classical
  ext E
  constructor
  · intro h; obtain ⟨p,h'⟩ := Finset.mem_filter.mp h
    obtain ⟨u,hu,eu⟩ := Finset.mem_image.mp h'
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hu
    exact ((bij n hn).2.1 (hf hD) p eu) ▸ hD
  · intro hE
    exact Finset.mem_filter.mpr ⟨hf hE,Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem _ hE,rfl⟩⟩

inductive Shape where
  | F (L : ℕ)
  | T (L : ℕ)
  | M
  | C (al L : ℕ)
  deriving DecidableEq

private def shapeOf (n : ℕ) (f : Finset PE) : Shape :=
  if ∃ E ∈ f, isChord E = false then .M else
    let L := f.sup (plen n)
    if f.card=1 then
      if ∃ E ∈ f, doubleCenter n E=2*n then .F L else .T L
    else .C (2*(n-f.sup (fun E => n-ppos E)-1)) L

private def vertexShape {p b e : List ℕ} : Quarter p b e → Shape
  | .N (.F po pe) => .F (L40MS.levF p e po pe)
  | .N (.T no pe) => if L40MSR.isM p b e no pe then .M else .T (L40MS.levT b e no pe)
  | .N (.D _ _ _ _) => .M
  | .C al I => .C al.val (L40MSQ.capU e I / 2+1)

private theorem read_shape (bij : BIJ)
    {p b e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x)
    (hn : 4≤L40MS.rk p b e) {A : AtomC (L40MS.rk p b e)} {q : Quarter p b e}
    (hq : q ∈ L40MSR.rverts p b e) (name : names A q) :
    shapeOf (L40MS.rk p b e) (polygonSupport _ A.val)=vertexShape q := by
  classical
  let n := L40MS.rk p b e
  have valid := (Finset.mem_filter.mp hq).2
  have single (E : PE) (v : Vec n) (hE : E∈polyElems n) :
      polygonSupport n {(Theta n E,v)}={E} := by
    simpa [cfg] using polygonSupport_cfg bij hn (Finset.singleton_subset_iff.mpr hE) (fun _ => v)
  cases q with
  | N j =>
    cases j with
    | D => contradiction
    | F po pe =>
      let L := L40MS.levF p e po pe
      have h : (L%2=0 ∧ L≤n) ∧ 2≤L ∧ L+1≤n := by
        simpa [L,n,L40MSR.isRVx,L40MSR.qvR,and_assoc] using valid
      have dat := fChord_data hn ⟨h.2.1,h.2.2⟩ h.1.1
      have center : doubleCenter n (fChord n L)=2*n := by
        change 2*wrep n (placed n L _) + (L:ℤ)-2 = _
        rw [placed_window hn _ (by constructor <;> omega)]; omega
      change A=fCutAtom po pe at name
      subst A
      change shapeOf n (polygonSupport n {(Theta n (fChord n L),_)})=_
      rw [single _ _ dat.1]
      have c : isChord (fChord (L40MS.rk p b e) (L40MS.levF p e po pe))=true := rfl
      have l : plen (L40MS.rk p b e) (fChord (L40MS.rk p b e) (L40MS.levF p e po pe))=L40MS.levF p e po pe := rfl
      have center' : doubleCenter (L40MS.rk p b e) (fChord (L40MS.rk p b e) (L40MS.levF p e po pe))=
          2*((L40MS.rk p b e : ℕ) : ℤ) := center
      simp [shapeOf,vertexShape,c,l,center',L,n]
    | T no pe =>
      let L := L40MS.levT b e no pe
      cases m : L40MSR.isM p b e no pe with
      | true =>
        obtain ⟨y,eq,_⟩ : ∃ y, A.val=cfg n axisSet y ∧ _ := by simpa [names,m] using name
        rw [eq,polygonSupport_cfg bij hn (axis_subset hn)]
        simp [shapeOf,vertexShape,m,axisSet,isChord]
      | false =>
        have h : ((n-L)%2=0 ∧ n-L≤n) ∧ 2≤L ∧ L+1≤n := by
          simpa [L,n,L40MSR.isRVx,L40MSR.qvR,and_assoc,m] using valid
        have dat := tChord_data hn ⟨h.2.1,h.2.2⟩ h.1.1
        have center : doubleCenter n (tChord n L)≠2*n := by
          change 2*wrep n (placed n L _) + (L:ℤ)-2 ≠ _
          rw [placed_window hn _ (by constructor <;> omega)]; omega
        have eq : A=tCutAtom no pe := by simpa [names,m] using name
        subst A
        change shapeOf n (polygonSupport n {(Theta n (tChord n L),_)})=_
        rw [single _ _ dat.1]
        have c : isChord (tChord (L40MS.rk p b e) (L40MS.levT b e no pe))=true := rfl
        have l : plen (L40MS.rk p b e) (tChord (L40MS.rk p b e) (L40MS.levT b e no pe))=L40MS.levT b e no pe := rfl
        have center' : doubleCenter (L40MS.rk p b e) (tChord (L40MS.rk p b e) (L40MS.levT b e no pe))≠
            2*((L40MS.rk p b e : ℕ) : ℤ) := center
        simp [shapeOf,vertexShape,m,c,l,center',L,n]
  | C al I =>
    let L := L40MSQ.capU e I/2+1
    let a := al.val/2
    have size := cap_weight hp hb he I
    have h : ((al.val%2=0 ∧ al.val≤n) ∧ (al.val+L40MSQ.capU e I+2)%2=0 ∧ al.val+L40MSQ.capU e I+2≤n) ∧
        al.val+4≤al.val+L40MSQ.capU e I+2 := by
      simpa [n,L40MSR.isRVx,L40MSR.qvR,L40MSQ.beta,and_assoc] using valid
    have hL : 2≤L := by dsimp [L]; omega
    have bound : 2*(a+L)≤n := by dsimp [a,L]; omega
    have dat := cap_geom hn hL bound
    let E := PE.P (1+a) L
    let D := PE.P (n+1-a-L) L
    have sub : ({E,D} : Finset PE) ⊆ polyElems n := by
      intro z hz
      rcases (show z=E ∨ z=D by simpa using hz) with rfl|rfl
      · exact dat.1
      · exact dat.2.1
    change A=capAtom p b al.val I at name
    subst A
    rw [show (capAtom p b al.val I).val = cfg n {E,D} _ from rfl,polygonSupport_cfg bij hn sub]
    have off : E≠D := dat.2.2.1
    have card : ({E,D}:Finset PE).card=2 := by simp [off]
    have minPos : n-(1+a) ≥ n-(n+1-a-L) := by omega
    have first : (n-(1+a)) ⊔ (n-(n+1-a-L)) = n-(1+a) := max_eq_left minPos
    simp [shapeOf,card,off,E,D,isChord,plen,ppos,vertexShape,first] <;>
      congr 1 <;> dsimp [a,L] at * <;> omega

theorem name_each_atom (bij : BIJ) (polys : POLYS) (fz : FZD) (tr : TRANSDIM)
    {p b e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x)
    (ha : p.length%2=1) (hd : b.length%2=0) (hn : 4≤L40MS.rk p b e)
    {A : AtomC (L40MS.rk p b e)} (ha' : A ∈ atomsC _ .SR (stdRep p b e)) :
    ∃ q ∈ L40MSR.rverts p b e, names A q := by
  let n := L40MS.rk p b e
  have hw := stdRep_even p b e hb hd
  obtain ⟨f,hf,hc,u,hu,eq,fixed,one⟩ := atom_presentation bij polys tr hn hw ha'
  let y := fvec n u
  have val : A = AtomC.mk (cfg n f y) := atom_eq eq
  have good {q : Quarter p b e} (v : L40MSR.isRVx p b e q=true) : q ∈ L40MSR.rverts p b e :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,v⟩
  rcases support_trichotomy fz hn (rank_odd hp hb he ha hd) hf hc fixed.1 one with cut|cap|diam
  · obtain ⟨v,L,rfl,_⟩ := cut
    have ev : PE.P v L ∈ polyElems n := hf (by simp)
    have atom := ha'
    rw [val] at atom
    simp only [cfg,Finset.image_singleton] at atom val
    rcases classify_cut bij polys fz tr hp hb he hn hw ev (y (.P v L)) atom with
      ⟨po,pe,hq,ea⟩|⟨no,pe,hq,m,ea⟩
    · exact ⟨.N (.F po pe),good hq,val.trans ea.symm⟩
    · exact ⟨.N (.T no pe),good hq,by simpa [names,m] using val.trans ea.symm⟩
  · obtain ⟨a,L,hl,bound,rfl⟩ := cap
    have atom := ha'
    rw [val] at atom
    obtain ⟨I,hq,eqA⟩ := classify_quarter_cap bij polys fz tr hp hb he hn hw hl bound y atom
    exact ⟨.C ⟨2*a,by omega⟩ I,good hq,val.trans eqA.symm⟩
  · subst f
    have atom := ha'
    rw [val] at atom
    obtain ⟨no,pe,hm,core⟩ := axis_has_M_label bij polys fz tr hp hb he ha hd hn y atom
    refine ⟨.N (.T no pe),good (by simp [L40MSR.isRVx,hm]),?_⟩
    simpa [names,hm] using (show ∃ z, A.val=cfg _ axisSet z ∧
      meetLetters (z (.D 1 0)) (z (.D 1 1))=readLabels true (antiLabel no pe)
      from ⟨y,congrArg AtomC.val val,core.symm⟩)

theorem realize_each_name (bij : BIJ) (polys : POLYS) (fz : FZD) (tr : TRANSDIM)
    {p b e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x)
    (ha : p.length%2=1) (hd : b.length%2=0) (hn : 4≤L40MS.rk p b e)
    {q : Quarter p b e} (hq : q ∈ L40MSR.rverts p b e) :
    ∃! a : ↥(atomsC (L40MS.rk p b e) .SR (stdRep p b e)), names a.val q := by
  classical
  have hw := stdRep_even p b e hb hd
  have valid := (Finset.mem_filter.mp hq).2
  cases q with
  | C al I =>
    exact ⟨⟨_,cap_mem bij polys fz tr hp hb he hn hw al I valid⟩,rfl,fun _ h => Subtype.ext h⟩
  | N m =>
    cases m with
    | F po pe =>
      exact ⟨⟨_,fCut_mem bij polys fz tr hp hb he hn hw po pe valid⟩,rfl,fun _ h => Subtype.ext h⟩
    | D _ _ _ _ => contradiction
    | T no pe =>
      cases h : L40MSR.isM p b e no pe with
      | false =>
        refine ⟨⟨_,tCut_mem bij polys fz tr hp hb he hn hw no pe valid h⟩,?_,?_⟩
        · simp [names,h]
        · intro v hv; apply Subtype.ext; simpa [names,h] using hv
      | true =>
        obtain ⟨y,atom,core⟩ := M_has_axis_atom bij polys fz tr hp hb he ha hd hn no pe h
        refine ⟨⟨_,atom⟩,?_,?_⟩
        · simpa [names,h] using (show ∃ z, cfg _ axisSet y=cfg _ axisSet z ∧
            meetLetters (z (.D 1 0)) (z (.D 1 1))=readLabels true (antiLabel (p := p) no pe)
            from ⟨y,rfl,core⟩)
        · rintro ⟨B,hB⟩ hb'
          obtain ⟨z,eq,common⟩ : ∃ z, B.val=cfg _ axisSet z ∧
              meetLetters (z (.D 1 0)) (z (.D 1 1))=readLabels true (antiLabel no pe) := by
            simpa [names,h] using hb'
          have valB : B=AtomC.mk (cfg _ axisSet z) := atom_eq eq
          rw [valB] at hB
          have test := axis_atom bij polys fz tr hn (rank_odd hp hb he ha hd) hw
          exact Subtype.ext (atom_eq (eq.trans (axis_face_unique bij polys fz hn z y
            ((test z).mp hB).1 ((test y).mp atom).1 (common.trans core.symm))))

private noncomputable def vectorAt {n : ℕ} (A : AtomC n) (E : PE) : Vec n := by
  classical
  exact if h : ∃ y : Vec n, (Theta n E,y)∈A.val then h.choose else 0

private theorem vectorAt_mem (bij : BIJ) {n : ℕ} (hn : 4≤n) (A : AtomC n) (face : IsFace n A.val)
    (E : PE) (y : Vec n) (mem : (Theta n E,y)∈A.val) : vectorAt A E=y := by
  have h : ∃ v : Vec n, (Theta n E,v)∈A.val := ⟨y,mem⟩
  classical
  rw [vectorAt,dif_pos h]
  exact face_single_valued bij hn face h.choose_spec mem

private noncomputable def shapeVector {n : ℕ} (A : AtomC n) : Shape → Vec n
  | .F L => fun j => -(vectorAt A (fChord n L) j / 2)
  | .T L => fun j => vectorAt A (tChord n L) j / 2
  | .M => meetLetters (vectorAt A (.D 1 0)) (vectorAt A (.D 1 1))
  | .C al L => fun j => vectorAt A (.P (1+al/2) L) j / 2

noncomputable def labelVector {p b e : List ℕ} : Quarter p b e → Vec (L40MS.rk p b e)
  | .N (.F po pe) => readLabels false (stableLabel po pe)
  | .N (.T no pe) => readLabels true (antiLabel no pe)
  | .N (.D _ _ _ _) => 0
  | .C _ I => capLetters p b I

private theorem read_vector (bij : BIJ) {p b e : List ℕ} (hn : 4≤L40MS.rk p b e)
    {A : AtomC (L40MS.rk p b e)} (face : IsFace _ A.val) {q : Quarter p b e} (name : names A q) :
    shapeVector A (vertexShape q)=labelVector q := by
  classical
  let n := L40MS.rk p b e
  have use E y (mem : (Theta n E,y)∈A.val) := vectorAt_mem bij hn A face E y mem
  cases q with
  | N v =>
    cases v with
    | D => contradiction
    | F po pe =>
      let E := fChord n (L40MS.levF p e po pe)
      let x := readLabels false (stableLabel (b := b) po pe)
      have mem : (Theta n E,(-2:ℤ) • x) ∈ A.val := by rw [show A=fCutAtom po pe from name]; exact Finset.mem_singleton_self _
      funext i
      change -(vectorAt A E i / 2)=x i
      rw [use _ _ mem]; simp [Pi.smul_apply]; omega
    | T no pe =>
      cases h : L40MSR.isM p b e no pe with
      | false =>
        let E := tChord n (L40MS.levT b e no pe)
        let x := readLabels true (antiLabel (p := p) no pe)
        have eq : A=tCutAtom no pe := by simpa [names,h] using name
        have mem : (Theta n E,(2:ℤ) • x) ∈ A.val := by rw [eq]; exact Finset.mem_singleton_self _
        simp only [vertexShape,h,Bool.false_eq_true,if_false]
        funext i
        change vectorAt A E i/2=x i
        rw [use _ _ mem]; simp [Pi.smul_apply]
      | true =>
        obtain ⟨y,eq,core⟩ : ∃ y, A.val=cfg n axisSet y ∧
            meetLetters (y (.D 1 0)) (y (.D 1 1))=readLabels true (antiLabel no pe) := by
          simpa [names,h] using name
        have vv E (hE : E∈axisSet) : vectorAt A E=y E := use _ _ (eq ▸ Finset.mem_image_of_mem _ hE)
        simpa [vertexShape,h,shapeVector,vv _ (show PE.D 1 0∈axisSet by simp [axisSet]),
          vv _ (show PE.D 1 1∈axisSet by simp [axisSet]),labelVector] using core
  | C al I =>
    let L := L40MSQ.capU e I / 2+1
    let E := PE.P (1+al.val/2) L
    let D := PE.P (n+1-al.val/2-L) L
    let x := capLetters p b I
    let y (P : PE) := if P=E then (2:ℤ) • x else (-2:ℤ) • spAct (stdRep p b e) x
    have eq : A=capAtom p b al.val I := name
    have mem : (Theta n E,(2:ℤ) • x)∈A.val := by
      rw [eq]
      change _ ∈ cfg n {E,D} y
      exact Finset.mem_image.mpr ⟨E,Finset.mem_insert_self _ _,by simp [y]⟩
    funext i
    change vectorAt A E i/2=x i
    rw [use _ _ mem]; simp [Pi.smul_apply]

private theorem cap_injective {p b e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1)
    (he : ∀ x ∈ e, x%2=0 ∧ 0<x) : Function.Injective (capLetters p b (e := e)) := by
  intro I J eq
  have h := cap_label_properties hp hb he I
  obtain ⟨K,_,unique⟩ := classify_item hp hb he _ h.1 h.2.1 h.2.2.1
  exact (unique I rfl).trans (unique J eq.symm).symm

private theorem same_name {p b e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1)
    (he : ∀ x ∈ e, x%2=0 ∧ 0<x) {q r : Quarter p b e} (vq : q ∈ L40MSR.rverts p b e)
    (vr : r ∈ L40MSR.rverts p b e) (hs : vertexShape q=vertexShape r) (hv : labelVector q=labelVector r) : q=r := by
  have valid := (Finset.mem_filter.mp vq).2
  have valid' := (Finset.mem_filter.mp vr).2
  cases q with
  | C al I =>
    cases r with
    | C al' J =>
      have e₁ := (Shape.C.inj hs).1
      have eq := cap_injective hp hb he hv
      rw [Fin.ext e₁,eq]
    | N v =>
      cases v with
      | F => contradiction
      | T no pe => cases h : L40MSR.isM p b e no pe <;> simp_all [vertexShape]
      | D => contradiction
  | N v =>
    cases v with
    | D => contradiction
    | F po pe =>
      cases r with
      | C => contradiction
      | N v' =>
        cases v' with
        | D => contradiction
        | T no pe' => cases h : L40MSR.isM p b e no pe' <;> simp_all [vertexShape]
        | F po' pe' =>
          have eq := labels_injective hp hb he false hv
          have fp := congrArg (fun u : blockLabels p b e false => fun k => u.val (.po k)) eq
          have fe := congrArg (fun u : blockLabels p b e false => fun k => u.val (.pe k)) eq
          change po=po' at fp
          change pe=pe' at fe
          rw [fp,fe]
    | T no pe =>
      cases r with
      | C => cases h : L40MSR.isM p b e no pe <;> simp_all [vertexShape]
      | N v' =>
        cases v' with
        | D => contradiction
        | F => cases h : L40MSR.isM p b e no pe <;> simp_all [vertexShape]
        | T no' pe' =>
          have eq := labels_injective hp hb he true hv
          have fp := congrArg (fun u : blockLabels p b e true => fun k => u.val (.no k)) eq
          have fe := congrArg (fun u : blockLabels p b e true => fun k => u.val (.pe k)) eq
          change no=no' at fp
          change pe=pe' at fe
          rw [fp,fe]

theorem vertex_dictionary (bij : BIJ) (polys : POLYS) (fz : FZD) (tr : TRANSDIM)
    {p b e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x)
    (ha : p.length%2=1) (hd : b.length%2=0) (hn : 4≤L40MS.rk p b e) :
    ∃ q : ↥(atomsC (L40MS.rk p b e) .SR (stdRep p b e)) ≃ ↥(L40MSR.rverts p b e),
      ∀ a, names a.val (q a).val := by
  classical
  let S := ↥(atomsC (L40MS.rk p b e) .SR (stdRep p b e))
  let V := ↥(L40MSR.rverts p b e)
  have forward (a : S) := name_each_atom bij polys fz tr hp hb he ha hd hn a.property
  choose q hq named using forward
  let f (a : S) : V := ⟨q a,hq a⟩
  have reverse (v : V) := realize_each_name bij polys fz tr hp hb he ha hd hn v.property
  choose g hg unique using reverse
  have gf (a : S) : g (f a)=a := (unique (f a) a (named a)).symm
  have fg (v : V) : f (g v)=v := by
    apply Subtype.ext
    have qr := read_shape bij hp hb he hn (f (g v)).property (named (g v))
    have vr := read_shape bij hp hb he hn v.property (hg v)
    have eq := qr.symm.trans vr
    have mem := mem_atomsC_iff.mp (g v).property
    have face := ((tr bij polys _ hn .SR _ (stdRep_even p b e hb hd)).1 _).mp (Finset.mem_filter.mp mem).1
    have vec := read_vector bij hn face (named (g v))
    have vec' := read_vector bij hn face (hg v)
    exact same_name hp hb he (f (g v)).property v.property eq (vec.symm.trans ((congrArg _ eq).trans vec'))
  exact ⟨⟨f,g,gf,fg⟩,named⟩

theorem labels_sub {p b e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1)
    (he : ∀ x ∈ e, x%2=0 ∧ 0<x) (a : Bool) (l m : blockLabels p b e a) :
    lsub (readLabels a l) (readLabels a m) ↔ ∀ c, l.val c=none ∨ l.val c=m.val c := by
  constructor
  · intro sub c
    by_cases missing : l.val c=none
    · exact Or.inl missing
    · right; apply value_injective
      have nz : value (l.val c)≠0 := by cases h : l.val c with
                                          | none => contradiction
                                          | some s => cases s <;> decide
      let i : Fin c.len := ⟨0,cycle_pos hp hb he c⟩
      have step := sub (c.coord i)
      simpa [read_at,i,phase,flipZ,nz,eq_comm] using step
  · intro inc j nz
    obtain ⟨c,i,rfl⟩ := Cycle.cover j
    rcases inc c with h|h
    · simp [read_at,h,value,phase,flipZ] at nz
    · simp only [read_at,h]

private theorem labels_separate {p b e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1)
    (he : ∀ x ∈ e, x%2=0 ∧ 0<x) {a a' : Bool} (l : blockLabels p b e a) (m : blockLabels p b e a') :
    separated (readLabels a l) (readLabels a' m) ↔ ∀ c, l.val c=none ∨ m.val c=none := by
  have none_iff (u : Option Bool) : value u=0 ↔ u=none := by cases u with
    | none => simp [value]
    | some s => cases s <;> simp [value]
  constructor
  · intro sep c
    let i : Fin c.len := ⟨0,cycle_pos hp hb he c⟩
    simpa [i,read_at,phase,flipZ,none_iff] using sep (c.coord i)
  · intro dis j
    obtain ⟨c,i,rfl⟩ := Cycle.cover j
    rcases dis c with h|h <;> simp [read_at,h,value,phase,flipZ]

private theorem act_subsets {n : ℕ} (w : SPerm n) {x z : Vec n} (sub : lsub x z) :
    lsub (spAct w x) (spAct w z) := by
  intro j nz
  have orig : x (w.1.symm j)≠0 := fun h => nz (by simp [spAct,h])
  simp [spAct,sub _ orig]

private theorem sum_in {n : ℕ} {x z t : Vec n} (sep : separated x z) :
    lsub (x+z) t ↔ lsub x t ∧ lsub z t := by
  constructor
  · intro h
    constructor
    · intro i hi
      have m := (sep i).resolve_left hi
      simpa [m] using h i (by simpa [m] using hi)
    · intro i hi
      have m := (sep i).resolve_right hi
      simpa [m] using h i (by simpa [m] using hi)
  · rintro ⟨hx,hz⟩ i nz
    rcases sep i with zero|zero
    · simpa [zero] using hz i (by simpa [zero] using nz)
    · simpa [zero] using hx i (by simpa [zero] using nz)

theorem cap_in_stable {p b e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1)
    (he : ∀ x ∈ e, x%2=0 ∧ 0<x) (I : Items e) (po : Fin p.length → Option Bool) (pe : Fin e.length → Option Bool) :
    lsub (capLetters p b I) (readLabels false (stableLabel po pe)) ↔ L40MSQ.orientIn I pe=true := by
  let x := capLetters p b I
  let w := stdRep p b e
  let t := readLabels false (stableLabel (b := b) po pe)
  have wt : spAct w t=t := funext (read_eigen hp hb he false (stableLabel po pe)).2
  have prop := cap_label_properties hp hb he I
  have den : lsub x t ↔ lsub (x+spAct w x) t := by
    rw [sum_in prop.2.2.1]
    exact ⟨fun h => ⟨h,wt ▸ act_subsets w h⟩,And.left⟩
  change lsub x t ↔ _
  rw [den,prop.2.2.2.1,labels_sub hp hb he]
  simp only [L40MSQ.orientIn,decide_eq_true_eq]
  constructor
  · intro h k
    have u := h (.pe k)
    change (I k).map Prod.fst = none ∨ (I k).map Prod.fst = pe k at u
    cases z : I k with
    | none => exact Or.inl rfl
    | some v =>
      right
      simpa [z] using (u.resolve_left (by simp [z])).symm
  · intro h c
    cases c with
    | po k => exact Or.inl rfl
    | no k => exact Or.inl rfl
    | pe k => rcases h k with none|eq
              · exact Or.inl (by simp [orientation,stableLabel,none])
              · exact Or.inr eq.symm

theorem cap_in_anti {p b e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1)
    (he : ∀ x ∈ e, x%2=0 ∧ 0<x) (I : Items e) (no : Fin b.length → Option Bool) (pe : Fin e.length → Option Bool) :
    lsub (capLetters p b I) (readLabels true (antiLabel no pe)) ↔ L40MSQ.halfIn I pe=true := by
  let x := capLetters p b I
  let w := stdRep p b e
  let t := readLabels true (antiLabel (p := p) no pe)
  have wt : spAct w t= -t := funext (read_eigen hp hb he true (antiLabel no pe)).2
  have prop := cap_label_properties hp hb he I
  have sep : separated x (-spAct w x) := by intro i; simpa using prop.2.2.1 i
  have den : lsub x t ↔ lsub (x-spAct w x) t := by
    rw [sub_eq_add_neg,sum_in sep]
    constructor
    · intro h
      refine ⟨h,?_⟩
      have moved := act_subsets w h
      rw [wt] at moved
      intro i nz
      have eq := moved i (by simpa using nz)
      change -t i = _ at eq
      change t i= -_
      omega
    · exact And.left
  change lsub x t ↔ _
  rw [den,prop.2.2.2.2,labels_sub hp hb he]
  simp only [L40MSQ.halfIn,decide_eq_true_eq]
  constructor
  · intro h k
    have u := h (.pe k)
    cases z : I k <;> simp_all [halfLabel,antiLabel,eq_comm]
  · intro h c
    cases c with
    | po k => exact Or.inl rfl
    | no k => exact Or.inl rfl
    | pe k => rcases h k with none|eq
              · exact Or.inl (by simp [halfLabel,antiLabel,none])
              · exact Or.inr eq.symm

private theorem meet_subsets {n : ℕ} {x y X Y : Vec n} (a : lsub x X) (b : lsub y Y) :
    lsub (meetLetters x y) (meetLetters X Y) := by
  intro i nz
  by_cases eq : x i=y i
  · have nonzero : x i≠0 := by simpa [meetLetters,eq] using nz
    have ax := a i nonzero
    have by' := b i (eq ▸ nonzero)
    simp [meetLetters,ax,by',eq]
  · simp [meetLetters,eq] at nz

private theorem sub_parts {n : ℕ} {x y X Y : Vec n} (a : lsub x X) (b : lsub y Y)
    (d : separated x y) (D : separated X Y) : lsub (x+y) (X+Y) ∧ lsub (x-y) (X-Y) := by
  constructor <;> intro i nz
  all_goals
    have fx := a i
    have fy := b i
    simp only [Pi.add_apply,Pi.sub_apply] at nz ⊢
    rcases d i with h|h <;> rcases D i with u|u <;> omega

theorem cap_in_cap {p b e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1)
    (he : ∀ x ∈ e, x%2=0 ∧ 0<x) (I J : Items e) :
    lsub (capLetters p b I) (capLetters p b J) ↔ L40MSQ.inclI I J=true := by
  have i := cap_label_properties hp hb he I
  have j := cap_label_properties hp hb he J
  simp only [L40MSQ.inclI,decide_eq_true_eq]
  constructor
  · intro incl k
    have ⟨ori,hal⟩ := sub_parts incl (act_subsets (stdRep p b e) incl) i.2.2.1 j.2.2.1
    rw [i.2.2.2.1,j.2.2.2.1,labels_sub hp hb he] at ori
    rw [i.2.2.2.2,j.2.2.2.2,labels_sub hp hb he] at hal
    have o := ori (.pe k)
    have h := hal (.pe k)
    cases a : I k <;> cases b' : J k <;> simp_all [orientation,halfLabel,stableLabel,antiLabel,Prod.ext_iff]
  · intro inc
    apply meet_subsets
    · apply (labels_sub hp hb he false _ _).mpr
      rintro (k|k|k)
      · exact Or.inl rfl
      · exact Or.inl rfl
      · rcases inc k with blank|eq
        · exact Or.inl (by simp [orientation,stableLabel,blank])
        · exact Or.inr (congrArg (Option.map Prod.fst) eq)
    · apply (labels_sub hp hb he true _ _).mpr
      rintro (k|k|k)
      · exact Or.inl rfl
      · exact Or.inl rfl
      · rcases inc k with blank|eq
        · exact Or.inl (by simp [halfLabel,antiLabel,blank])
        · exact Or.inr (congrArg (Option.map Prod.snd) eq)

private theorem support_orientation {p b e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1)
    (he : ∀ x ∈ e, x%2=0 ∧ 0<x) (I : Items e) {anti : Bool} (l : blockLabels p b e anti) :
    separated (capLetters p b I) (readLabels anti l) ↔
      separated (readLabels false (orientation I)) (readLabels anti l) := by
  let w := stdRep p b e
  let x := capLetters p b I
  let y := readLabels anti l
  have prop := cap_label_properties hp hb he I
  have wy (i) : spAct w y i=0 ↔ y i=0 := by
    rw [(read_eigen hp hb he anti l).2 i]
    cases anti <;> simp [flipZ,y]
  rw [← prop.2.2.2.1]
  constructor
  · intro sep i
    have both : separated (spAct w x) (spAct w y) := by
      intro j
      rcases sep (w.1.symm j) with h|h <;> simp_all [spAct,x,y]
    rcases sep i with xi|yi
    · have atI := both i
      rw [wy] at atI
      simpa [x,y,xi] using atI
    · exact Or.inr yi
  · intro sep i
    rcases sep i with z|z
    · left
      rcases prop.2.2.1 i with h|h
      · exact h
      · simpa only [Pi.add_apply,h,add_zero] using z
    · exact Or.inr z

theorem cap_avoids_stable {p b e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1)
    (he : ∀ x ∈ e, x%2=0 ∧ 0<x) (I : Items e) (po : Fin p.length → Option Bool) (pe : Fin e.length → Option Bool) :
    separated (capLetters p b I) (readLabels false (stableLabel po pe)) ↔ L40MSQ.avoids I pe=true := by
  rw [support_orientation hp hb he,labels_separate hp hb he]
  simp only [L40MSQ.avoids,decide_eq_true_eq]
  constructor
  · intro h k
    have hk := h (.pe k)
    simpa [orientation,stableLabel] using hk
  · intro h c
    cases c with
    | po k => exact Or.inl rfl
    | no k => exact Or.inl rfl
    | pe k => simpa [orientation,stableLabel] using h k

theorem cap_avoids_anti {p b e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1)
    (he : ∀ x ∈ e, x%2=0 ∧ 0<x) (I : Items e) (no : Fin b.length → Option Bool) (pe : Fin e.length → Option Bool) :
    separated (capLetters p b I) (readLabels true (antiLabel no pe)) ↔ L40MSQ.avoids I pe=true := by
  rw [support_orientation hp hb he,labels_separate hp hb he]
  simp only [L40MSQ.avoids,decide_eq_true_eq]
  constructor
  · intro h k
    have hk := h (.pe k)
    simpa [orientation,stableLabel,antiLabel] using hk
  · intro h c
    cases c with
    | po k => exact Or.inl rfl
    | no k => exact Or.inl rfl
    | pe k => simpa [orientation,stableLabel,antiLabel] using h k

theorem orientations_disjoint {p b e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1)
    (he : ∀ x ∈ e, x%2=0 ∧ 0<x) (I J : Items e) :
    separated (readLabels false (orientation (p := p) (b := b) I)) (readLabels false (orientation J)) ↔
    L40MSQ.disjI I J=true := by
  rw [labels_separate hp hb he]
  simp only [L40MSQ.disjI,decide_eq_true_eq]
  constructor
  · intro h k
    have hk := h (.pe k)
    simpa [orientation,stableLabel] using hk
  · intro h c
    cases c with
    | po k => exact Or.inl rfl
    | no k => exact Or.inl rfl
    | pe k => simpa [orientation,stableLabel] using h k

private theorem all_pairs_compat (bij : BIJ) (fz : FZD) {n : ℕ} (hn : 4≤n)
    {σ : Finset (Vec n × Vec n)} (face : IsFace n σ)
    {E D : PE} (hE : E∈polyElems n) (hD : D∈polyElems n) (diff : E≠D)
    {x z : Vec n} (hx : (Theta n E,x)∈σ) (hz : (Theta n D,z)∈σ) :
    polyCompat n E D = true := by
  obtain ⟨f,hf,hc,u,hu,rfl⟩ := face
  have contains (P : PE) (hp : P∈polyElems n) (v : Vec n) (h : (Theta n P,v)∈sigma n f u) : P∈f := by
    obtain ⟨Q,hQ,eq⟩ := Finset.mem_image.mp h
    exact ((bij n hn).2.1 (hf hQ) hp (congrArg Prod.fst eq)) ▸ hQ
  exact (fz n hn E hE D hD diff).mp (hc E (contains E hE x hx) D (contains D hD z hz) diff)

def sideRules (n : ℕ) (D E : PE) (z y : Vec n) : Prop :=
  ∀ s t : Bool,
    (far n D s ⊆ far n E t → lsub (lab z s) (lab y t)) ∧
    (Disjoint (far n D s) (far n E t) → ldisj (lab z s) (lab y t))

private theorem choose_side {n : ℕ} {x y : ℤ} (h : x ≡ y [ZMOD (n:ℤ)]) :
    ∃ s : Bool, x ≡ y+(if s then (n:ℤ) else 0) [ZMOD 2*(n:ℤ)] := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp h
  by_cases even : k%2=0
  · refine ⟨false,Int.modEq_iff_dvd.mpr ⟨k/2,?_⟩⟩
    simp only [Bool.false_eq_true,if_false,add_zero]
    calc
      _ = (n:ℤ)*k := hk
      _ = _ := by nth_rw 1 [show k=2*(k/2) by omega]; ring
  · refine ⟨true,Int.modEq_iff_dvd.mpr ⟨(k+1)/2,?_⟩⟩
    simp only [if_true]
    calc
      _ = (y-x)+n := by ring
      _ = (n:ℤ)*(k+1) := by rw [hk]; ring
      _ = _ := by
        have k' : k+1=2*((k+1)/2) := by omega
        calc
          (n:ℤ)*(k+1) = n*(2*((k+1)/2)) := congrArg (fun z : ℤ => (n:ℤ)*z) k'
          _ = _ := by ring

private theorem align_mod (n : ℕ) (E D : PE) (s t : Bool) :
    DNM4AAux.sideStart n D t ≡ DNM4AAux.aligned n E D s t [ZMOD 2*(n:ℤ)] := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨if s=t then 0 else if s then (if DNM4AAux.center n D ≤ DNM4AAux.center n E then 1 else 0)
    else (if DNM4AAux.center n D ≤ DNM4AAux.center n E then 0 else -1),?_⟩
  cases s <;> cases t <;> by_cases h : DNM4AAux.center n D ≤ DNM4AAux.center n E <;>
    simp [DNM4AAux.aligned,DNM4AAux.off,DNM4AAux.offset,DNM4AAux.sideStart,h] <;> ring

private theorem noncross_of_laminar {n v w L M : ℕ} (hn : 4≤n)
    (he : 2≤L ∧ L≤n-1) (hd : 2≤M ∧ M≤n-1)
    (nested : ∀ s t, far n (.P w M) t ⊆ far n (.P v L) s ∨ far n (.P v L) s ⊆ far n (.P w M) t ∨
      Disjoint (far n (.P w M) t) (far n (.P v L) s)) : polyCompat n (.P v L) (.P w M)=true := by
  let E := PE.P v L
  let D := PE.P w M
  have raw {v L : ℕ} {a : ℤ × ℤ} (mem : a∈chords n (.P v L)) :
      ∃ s : Bool, a.2=a.1+L ∧ a.1 ≡ DNM4AAux.sideStart n (.P v L) s [ZMOD 2*(n:ℤ)] := by
    have hm : a.1 ≡ (v:ℤ) [ZMOD (n:ℤ)] := by
      simp only [chords,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> simp [Int.ModEq]
    obtain ⟨s,hs⟩ := choose_side (hm.trans (show wrep n (.P v L) ≡ (v:ℤ) [ZMOD (n:ℤ)] from
      DNM1Aux.rep_mod n (.P v L)).symm)
    refine ⟨s,?_,hs⟩
    simp only [chords,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> rfl
  simp only [polyCompat,List.all_eq_true,Bool.not_eq_true']
  intro a haa b hbb
  obtain ⟨s,ea,hs⟩ := raw haa
  obtain ⟨t,eb,ht⟩ := raw hbb
  have congr := DNM4AAux.cross_congr (L := L) (M := M) hs (ht.trans (align_mod n E D s t))
  have boxes := DNM4AAux.boxes (E := E) (F := D) hn he hd s t
  have h := nested s t
  rw [boxes.1,boxes.2.1,boxes.2.2] at h
  have bound := DNM4AAux.placement hn E D s t
  have no : cross n (DNM4AAux.sideStart n E s,DNM4AAux.sideStart n E s+L)
      (DNM4AAux.aligned n E D s t,DNM4AAux.aligned n E D s t+M) ≠ true := by
    intro bad
    have z := (cross_aligned (a := DNM4AAux.sideStart n E s) (b := DNM4AAux.aligned n E D s t)
      (L := L) (M := M) ⟨he.1,by omega⟩ ⟨hd.1,by omega⟩ bound).mp bad
    change (_ ∧ _+(M:ℤ) ≤ _+L) ∨ (_ ∧ _+(L:ℤ) ≤ _+M) ∨ _+(M:ℤ) ≤ _ ∨ _+(L:ℤ) ≤ _ at h
    omega
  have ca : a = (a.1,a.1+L) := Prod.ext rfl ea
  have cb : b = (b.1,b.1+M) := Prod.ext rfl eb
  cases e : cross n a b
  · rfl
  · exfalso
    apply no
    exact congr ▸ (show cross n (a.1,a.1+L) (b.1,b.1+M)=true by simpa only [← ca,← cb] using e)

private theorem concentric_boxes {n v w L M : ℕ} (hn : 4≤n)
    (he : 2≤L ∧ L≤n-1) (hd : 2≤M ∧ M≤n-1)
    (same : doubleCenter n (.P v L) = doubleCenter n (.P w M)) (s t : Bool) :
    (far n (.P w M) t ⊆ far n (.P v L) s ↔ s=t ∧ M≤L) ∧
    (Disjoint (far n (.P w M) t) (far n (.P v L) s) ↔ s≠t) := by
  have pl : plen n (.P v L) = L := rfl
  have pl' : plen n (.P w M) = M := rfl
  have same' : 2*wrep n (.P v L) + (L:ℤ) = 2*wrep n (.P w M) + (M:ℤ) := by
    have h0 : 2*wrep n (.P v L) + ((plen n (.P v L) : ℕ):ℤ) - 2 =
        2*wrep n (.P w M) + ((plen n (.P w M) : ℕ):ℤ) - 2 := same
    rw [pl,pl'] at h0; omega
  have hc : DNM4AAux.center n (.P v L) = DNM4AAux.center n (.P w M) := by
    show 2*wrep n (.P v L) + ((plen n (.P v L) : ℕ):ℤ) = 2*wrep n (.P w M) + ((plen n (.P w M) : ℕ):ℤ)
    rw [pl,pl']; exact same'
  have key : DNM4AAux.aligned n (.P v L) (.P w M) s t =
      DNM4AAux.sideStart n (.P w M) s + (if s = t then 0 else (n:ℤ)) := by
    simp only [DNM4AAux.aligned,DNM4AAux.off,DNM4AAux.offset,hc,le_refl,if_true]
    cases s <;> cases t <;> simp
  have h := DNM4AAux.boxes (E := .P v L) (F := .P w M) hn he hd s t
  have h1 : far n (.P w M) t ⊆ far n (.P v L) s ↔
      DNM4AAux.sideStart n (.P v L) s ≤ DNM4AAux.aligned n (.P v L) (.P w M) s t ∧
        DNM4AAux.aligned n (.P v L) (.P w M) s t + (M:ℤ) ≤ DNM4AAux.sideStart n (.P v L) s + (L:ℤ) := h.1
  have h2 : Disjoint (far n (.P w M) t) (far n (.P v L) s) ↔
      DNM4AAux.aligned n (.P v L) (.P w M) s t + (M:ℤ) ≤ DNM4AAux.sideStart n (.P v L) s ∨
        DNM4AAux.sideStart n (.P v L) s + (L:ℤ) ≤ DNM4AAux.aligned n (.P v L) (.P w M) s t := h.2.1
  rw [h1,h2,key]
  simp only [DNM4AAux.sideStart]
  cases s <;> cases t <;> simp <;> first | omega | (constructor <;> intro hh <;> omega)

def chordPairRules (n : ℕ) (D E : PE) (z y : Vec n) : Prop :=
  (D=E → z=y) ∧
  (D≠E → polyCompat n D E=true ∧ polyCompat n E D=true) ∧
  sideRules n D E z y ∧ sideRules n E D y z

private theorem scaled_lab_sub {n : ℕ} (r : ℤ) (hr : r=2 ∨ r= -2) (x y : Vec n) (s : Bool) :
    lsub (lab (r • x) s) (lab (r • y) s) ↔ lsub x y := by
  rcases hr with rfl|rfl <;> cases s <;> simp [lsub,lab,Pi.smul_apply] <;>
    constructor <;> intro h i hi <;> specialize h i <;> omega

private theorem scaled_lab_opposite {n : ℕ} (r : ℤ) (hr : r=2 ∨ r= -2) (x y : Vec n)
    (cmp : lsub x y ∨ lsub y x) (s t : Bool) (opp : s≠t) :
    ldisj (lab (r • x) s) (lab (r • y) t) := by
  intro i nz eq
  have impossible : x i ≠ 0 → y i ≠ 0 → x i≠y i := by
    rcases hr with rfl|rfl <;> cases s <;> cases t <;> simp_all [lab,Pi.smul_apply] <;> omega
  have xx : x i≠0 := fun h => nz (by simp [lab,Pi.smul_apply,h])
  have yy : y i≠0 := fun h => nz (by rw [← eq]; simp [lab,Pi.smul_apply,h])
  rcases cmp with sub|sub
  · exact impossible xx yy (sub i xx).symm
  · exact impossible xx yy (sub i yy)

private theorem sub_weight {n : ℕ} {x y : Vec n} (sub : lsub x y) : weight x≤weight y := by
  apply Finset.card_le_card
  intro j h
  obtain ⟨_,nz⟩ := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [sub j nz]; exact nz⟩

theorem concentric_rules {n v w L M : ℕ} (hn : 4≤n) (hL : 2≤L ∧ L≤n-1)
    (hM : 2≤M ∧ M≤n-1) (c : doubleCenter n (.P v L)=doubleCenter n (.P w M)) (diff : L≠M)
    (r : ℤ) (hr : r=2 ∨ r= -2) (x y : Vec n) (wx : weight x=L-1) (wy : weight y=M-1) :
    chordPairRules n (.P v L) (.P w M) (r • x) (r • y) ↔ lsub x y ∨ lsub y x := by
  let E := PE.P v L
  let D := PE.P w M
  have fw s t := concentric_boxes hn hL hM c s t
  have bw s t := concentric_boxes hn hM hL c.symm s t
  have lam s t : far n D t ⊆ far n E s ∨ far n E s ⊆ far n D t ∨ Disjoint (far n D t) (far n E s) := by
    rw [(fw s t).1,(bw t s).1,(fw s t).2]
    by_cases h : s=t <;> simp_all <;> omega
  have ok₁ := noncross_of_laminar hn hL hM lam
  have ok₂ := noncross_of_laminar hn hM hL (fun s t => by
    rcases lam t s with h|h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h.symm))
  constructor
  · intro cond
    rcases le_total L M with le|le
    · exact Or.inl ((scaled_lab_sub r hr x y false).mp
        ((cond.2.2.1 false false).1 ((bw false false).1.mpr ⟨rfl,le⟩)))
    · exact Or.inr ((scaled_lab_sub r hr y x false).mp
        ((cond.2.2.2 false false).1 ((fw false false).1.mpr ⟨rfl,le⟩)))
  · intro cmp
    have order₁ (le : L≤M) : lsub x y := by
      rcases cmp with sub|sub
      · exact sub
      · have := sub_weight sub; omega
    have order₂ (le : M≤L) : lsub y x := by
      rcases cmp with sub|sub
      · have := sub_weight sub; omega
      · exact sub
    refine ⟨fun eq => (diff (PE.P.inj eq).2).elim,fun _ => ⟨ok₁,ok₂⟩,?_,?_⟩
    · intro s t
      constructor
      · intro inc
        obtain ⟨eq,le⟩ := (bw t s).1.mp inc
        subst t
        exact (scaled_lab_sub r hr x y s).mpr (order₁ le)
      · intro apart
        exact scaled_lab_opposite r hr x y cmp s t (Ne.symm ((bw t s).2.mp apart))
    · intro s t
      constructor
      · intro inc
        obtain ⟨eq,le⟩ := (fw t s).1.mp inc
        subst t
        exact (scaled_lab_sub r hr y x s).mpr (order₂ le)
      · intro apart
        exact scaled_lab_opposite r hr y x cmp.symm s t (Ne.symm ((fw t s).2.mp apart))

/-- For two concrete chord configurations all additional checks involve one
    element of each configuration, including agreement on a shared element. -/
theorem chord_union_iff (bij : BIJ) (polys : POLYS) (fz : FZD) {n : ℕ} (hn : 4≤n)
    {f g : Finset PE} (hf : f ⊆ polyElems n) (hg : g ⊆ polyElems n)
    (cf : ∀ E∈f, isChord E=true) (cg : ∀ D∈g, isChord D=true)
    (y z : PE → Vec n) (fy : IsFace n (cfg n f y)) (gz : IsFace n (cfg n g z)) :
    IsFace n (cfg n f y ∪ cfg n g z) ↔ ∀ E∈f, ∀ D∈g, chordPairRules n E D (y E) (z D) := by
  classical
  let h := f ∪ g
  let u (E : PE) := if E∈f then y E else z E
  have uf E (hE : E∈f) : u E=y E := if_pos hE
  have ug (agree : ∀ E∈f, E∈g → y E=z E) E (hE : E∈g) : u E=z E := by
    by_cases inF : E∈f
    · exact (uf E inF).trans (agree E inF hE)
    · exact if_neg inF
  have unionEq (agree : ∀ E∈f, E∈g → y E=z E) : cfg n h u=cfg n f y ∪ cfg n g z := by
    unfold cfg; rw [show h=f∪g from rfl,Finset.image_union]
    congr 1
    · exact Finset.image_congr (fun E hE => Prod.ext rfl (uf E hE))
    · exact Finset.image_congr (fun E hE => Prod.ext rfl (ug agree E hE))
  have sub : h ⊆ polyElems n := Finset.union_subset hf hg
  have chord E (hE : E∈h) : isChord E=true := (Finset.mem_union.mp hE).elim (cf E) (cg E)
  have compF := compat_of_cfg_face bij hn hf fy
  have compG := compat_of_cfg_face bij hn hg gz
  have leftRules := (unitProof_VECC bij polys fz n hn f hf cf compF y).mp fy
  have rightRules := (unitProof_VECC bij polys fz n hn g hg cg compG z).mp gz
  constructor
  · intro face
    have memF E (hE : E∈f) : (Theta n E,y E)∈cfg n f y ∪ cfg n g z :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hE)
    have memG E (hE : E∈g) : (Theta n E,z E)∈cfg n f y ∪ cfg n g z :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hE)
    have agree E (hE : E∈f) (hg' : E∈g) : y E=z E :=
      face_single_valued bij hn face (memF E hE) (memG E hg')
    have whole : IsFace n (cfg n h u) := (unionEq agree).symm ▸ face
    have comp := compat_of_cfg_face bij hn sub whole
    have rules := ((unitProof_VECC bij polys fz n hn h sub chord comp u).mp whole).2
    intro E hE D hD
    have fe : E∈h := Finset.mem_union_left _ hE
    have gd : D∈h := Finset.mem_union_right _ hD
    refine ⟨fun eq => by subst D; exact agree E hE hD,fun ne =>
      ⟨(fz n hn _ (hf hE) _ (hg hD) ne).mp (comp _ fe _ gd ne),
       (fz n hn _ (hg hD) _ (hf hE) ne.symm).mp (comp _ gd _ fe ne.symm)⟩,?_,?_⟩
    · intro s t; simpa [uf E hE,ug agree D hD] using rules _ gd _ fe t s
    · intro s t; simpa [uf E hE,ug agree D hD] using rules _ fe _ gd t s
  · intro crossRules
    have agree E (hE : E∈f) (hg' : E∈g) := (crossRules E hE E hg').1 rfl
    have comp : IsCompat n h := by
      intro E he D hd ne
      rcases Finset.mem_union.mp he with ef|eg <;> rcases Finset.mem_union.mp hd with df|dg
      · exact compF _ ef _ df ne
      · exact (fz n hn _ (hf ef) _ (hg dg) ne).mpr ((crossRules E ef D dg).2.1 ne).1
      · exact (fz n hn _ (hg eg) _ (hf df) ne).mpr ((crossRules D df E eg).2.1 ne.symm).2
      · exact compG _ eg _ dg ne
    rw [← unionEq agree]
    apply (unitProof_VECC bij polys fz n hn h sub chord comp u).mpr
    constructor
    · intro E he
      rcases Finset.mem_union.mp he with ef|eg
      · rw [uf E ef]; exact leftRules.1 E ef
      · rw [ug agree E eg]; exact rightRules.1 E eg
    · intro E he D hd s t
      rcases Finset.mem_union.mp he with ef|eg <;> rcases Finset.mem_union.mp hd with df|dg
      · rw [uf E ef,uf D df]; exact leftRules.2 E ef D df s t
      · rw [uf E ef,ug agree D dg]; exact (crossRules E ef D dg).2.2.2 t s
      · rw [ug agree E eg,uf D df]; exact (crossRules D df E eg).2.2.1 t s
      · rw [ug agree E eg,ug agree D dg]; exact rightRules.2 E eg D dg s t

theorem concentric_edge (bij : BIJ) (polys : POLYS) (fz : FZD) {n v w L M : ℕ} (hn : 4≤n)
    (hE : PE.P v L∈polyElems n) (hD : PE.P w M∈polyElems n)
    (c : doubleCenter n (.P v L)=doubleCenter n (.P w M)) (r : ℤ) (hr : r=2 ∨ r= -2)
    (x y : Vec n) (wx : weight x=L-1) (wy : weight y=M-1)
    (fx : IsFace n {(Theta n (.P v L),r • x)}) (fy : IsFace n {(Theta n (.P w M),r • y)})
    (ne : (Theta n (.P v L),r • x) ≠ (Theta n (.P w M),r • y)) :
    IsFace n ({(Theta n (.P v L),r • x)} ∪ {(Theta n (.P w M),r • y)}) ↔
      L≠M ∧ (lsub x y ∨ lsub y x) := by
  classical
  let E := PE.P v L
  let D := PE.P w M
  obtain ⟨hv,len⟩ := DNM1Aux.p_mem.mp hE
  obtain ⟨hw,len'⟩ := DNM1Aux.p_mem.mp hD
  by_cases eq : L=M
  · subst M
    have hrep : wrep n (.P v L)=wrep n (.P w L) := by dsimp [doubleCenter,plen] at c; omega
    have vw := chord_eq_of_window hv hw hrep
    subst w
    apply iff_of_false _ (by simp)
    intro face
    have vEq : r • x=r • y := face_single_valued bij hn face
      (Finset.mem_union_left _ (Finset.mem_singleton_self _)) (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    exact ne (Prod.ext rfl vEq)
  · rw [and_iff_right eq,← concentric_rules hn len len' c eq r hr x y wx wy]
    have sx : IsFace n (cfg n {E} (fun _ => r • x)) := by simpa [cfg,E] using fx
    have sy : IsFace n (cfg n {D} (fun _ => r • y)) := by simpa [cfg,D] using fy
    simpa [cfg,E,D] using
      (chord_union_iff bij polys fz hn (Finset.singleton_subset_iff.mpr hE)
        (Finset.singleton_subset_iff.mpr hD) (by simp [isChord]) (by simp [isChord]) _ _ sx sy)

private theorem stable_incl {p b e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1)
    (he : ∀ x ∈ e, x%2=0 ∧ 0<x) (po po' : Fin p.length → Option Bool) (pe pe' : Fin e.length → Option Bool) :
    lsub (readLabels false (stableLabel (b := b) po pe)) (readLabels false (stableLabel po' pe')) ↔
      L40MS.incl po po'=true ∧ L40MS.incl pe pe'=true := by
  rw [labels_sub hp hb he]
  simp only [L40MS.incl,decide_eq_true_eq]
  constructor
  · intro h; exact ⟨fun k => h (.po k),fun k => h (.pe k)⟩
  · rintro ⟨h₁,h₂⟩ (k|k|k)
    · exact h₁ k
    · exact Or.inl rfl
    · exact h₂ k

set_option maxHeartbeats 1400000 in
private theorem anti_incl {p b e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1)
    (he : ∀ x ∈ e, x%2=0 ∧ 0<x) (no no' : Fin b.length → Option Bool) (pe pe' : Fin e.length → Option Bool) :
    lsub (readLabels true (antiLabel (p := p) no pe)) (readLabels true (antiLabel no' pe')) ↔
      L40MS.incl no no'=true ∧ L40MS.incl pe pe'=true := by
  rw [labels_sub hp hb he]
  simp only [L40MS.incl,decide_eq_true_eq]
  constructor
  · intro h; exact ⟨fun k => h (.no k),fun k => h (.pe k)⟩
  · rintro ⟨h₁,h₂⟩ (k|k|k)
    · exact Or.inl rfl
    · exact h₁ k
    · exact h₂ k

private theorem rule_shape (L M : ℕ) (a b c d : Bool) :
    (L ≠ M ∧ ((a = true ∧ b = true) ∨ (c = true ∧ d = true))) ↔
      ((!decide (L = M) && ((a && b) || (c && d))) || (!decide (M = L) && ((c && d) || (a && b)))) = true := by
  by_cases h : L = M
  · subst h
    cases a <;> cases b <;> cases c <;> cases d <;> simp
  · have h' : ¬ M = L := fun e => h e.symm
    cases a <;> cases b <;> cases c <;> cases d <;> simp [h, h']

set_option maxHeartbeats 1400000 in
theorem F_F_edge (bij : BIJ) (polys : POLYS) (fz : FZD) {p b e : List ℕ}
    (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x)
    (hn : 4≤L40MS.rk p b e) {po po' : Fin p.length → Option Bool} {pe pe' : Fin e.length → Option Bool}
    (v₁ : L40MSR.isRVx p b e (.N (.F po pe))=true) (v₂ : L40MSR.isRVx p b e (.N (.F po' pe'))=true)
    {A B : AtomC (L40MS.rk p b e)} (ne : A≠B)
    (ha : names A (.N (.F po pe))) (hb' : names B (.N (.F po' pe')))
    (fa : IsFace _ A.val) (fb : IsFace _ B.val) :
    IsFace _ (A.val ∪ B.val) ↔ L40MSQ.qadj p b e (.N (.F po pe)) (.N (.F po' pe'))=true := by
  let n := L40MS.rk p b e
  have facts (a : Fin p.length → Option Bool) (z : Fin e.length → Option Bool)
      (h : L40MSR.isRVx p b e (.N (.F a z))=true) :
      fChord n (L40MS.levF p e a z)∈polyElems n ∧ doubleCenter n (fChord n (L40MS.levF p e a z))=2*n ∧
        weight (readLabels false (stableLabel (b := b) a z))=L40MS.levF p e a z-1 := by
    let L := L40MS.levF p e a z
    have bounds : (L%2=0 ∧ L≤n) ∧ 2≤L ∧ L+1≤n := by simpa [L,n,L40MSR.isRVx,L40MSR.qvR,and_assoc] using h
    refine ⟨(fChord_data hn ⟨bounds.2.1,bounds.2.2⟩ bounds.1.1).1,?_,?_⟩
    · change 2*wrep n (placed n L (1+(n:ℤ)-(L:ℤ)/2)) + (L:ℤ)-2=2*n
      rw [placed_window hn _ (by constructor <;> omega)]; omega
    · rw [stable_weight]; unfold L40MS.levF; omega
  obtain ⟨m₁,c₁,w₁⟩ := facts po pe v₁
  obtain ⟨m₂,c₂,w₂⟩ := facts po' pe' v₂
  obtain ⟨v,hv⟩ : ∃ v, fChord n (L40MS.levF p e po pe) = PE.P v (L40MS.levF p e po pe) := ⟨_,rfl⟩
  obtain ⟨v',hv'⟩ : ∃ v', fChord n (L40MS.levF p e po' pe') = PE.P v' (L40MS.levF p e po' pe') := ⟨_,rfl⟩
  rw [hv] at m₁ c₁
  rw [hv'] at m₂ c₂
  have vA : A.val = {(Theta n (PE.P v (L40MS.levF p e po pe)),
      (-2:ℤ) • readLabels false (stableLabel (b := b) po pe))} := by
    rw [← hv, show A=fCutAtom po pe from ha]
    try rfl
  have vB : B.val = {(Theta n (PE.P v' (L40MS.levF p e po' pe')),
      (-2:ℤ) • readLabels false (stableLabel (b := b) po' pe'))} := by
    rw [← hv', show B=fCutAtom po' pe' from hb']
    try rfl
  have fa' : IsFace n {(Theta n (PE.P v (L40MS.levF p e po pe)),
      (-2:ℤ) • readLabels false (stableLabel (b := b) po pe))} := by rw [← vA]; exact fa
  have fb' : IsFace n {(Theta n (PE.P v' (L40MS.levF p e po' pe')),
      (-2:ℤ) • readLabels false (stableLabel (b := b) po' pe'))} := by rw [← vB]; exact fb
  have diff : (Theta n (PE.P v (L40MS.levF p e po pe)),(-2:ℤ) • readLabels false (stableLabel (b := b) po pe)) ≠
      (Theta n (PE.P v' (L40MS.levF p e po' pe')),(-2:ℤ) • readLabels false (stableLabel (b := b) po' pe')) := by
    intro h; apply ne; apply atom_eq; rw [vA,vB,h]
  have eq := concentric_edge bij polys fz hn m₁ m₂ (c₁.trans c₂.symm) (-2) (Or.inr rfl) _ _ w₁ w₂ fa' fb' diff
  rw [vA,vB]
  refine eq.trans ((and_congr Iff.rfl (or_congr (stable_incl hp hb he po po' pe pe')
    (stable_incl hp hb he po' po pe' pe))).trans ?_)
  exact rule_shape _ _ _ _ _ _

set_option maxHeartbeats 1400000 in
theorem T_T_edge (bij : BIJ) (polys : POLYS) (fz : FZD) {p b e : List ℕ}
    (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x)
    (hn : 4≤L40MS.rk p b e) {no no' : Fin b.length → Option Bool} {pe pe' : Fin e.length → Option Bool}
    (v₁ : L40MSR.isRVx p b e (.N (.T no pe))=true) (v₂ : L40MSR.isRVx p b e (.N (.T no' pe'))=true)
    (m₁ : L40MSR.isM p b e no pe=false) (m₂ : L40MSR.isM p b e no' pe'=false)
    {A B : AtomC (L40MS.rk p b e)} (ne : A≠B)
    (ha : names A (.N (.T no pe))) (hb' : names B (.N (.T no' pe')))
    (fa : IsFace _ A.val) (fb : IsFace _ B.val) :
    IsFace _ (A.val ∪ B.val) ↔ L40MSQ.qadj p b e (.N (.T no pe)) (.N (.T no' pe'))=true := by
  let n := L40MS.rk p b e
  have facts (a : Fin b.length → Option Bool) (z : Fin e.length → Option Bool)
      (h : L40MSR.isRVx p b e (.N (.T a z))=true) (m : L40MSR.isM p b e a z=false) :
      tChord n (L40MS.levT b e a z)∈polyElems n ∧ doubleCenter n (tChord n (L40MS.levT b e a z))=n ∧
        weight (readLabels true (antiLabel (p := p) a z))=L40MS.levT b e a z-1 := by
    let L := L40MS.levT b e a z
    have bounds : ((n-L)%2=0 ∧ n-L≤n) ∧ 2≤L ∧ L+1≤n := by
      simpa [L,n,L40MSR.isRVx,L40MSR.qvR,and_assoc,m] using h
    refine ⟨(tChord_data hn ⟨bounds.2.1,bounds.2.2⟩ bounds.1.1).1,?_,?_⟩
    · change 2*wrep n (placed n L (1+((n:ℤ)-L)/2)) + (L:ℤ)-2=n
      rw [placed_window hn _ (by constructor <;> omega)]; omega
    · rw [anti_weight]; unfold L40MS.levT; omega
  obtain ⟨m₁',c₁,w₁⟩ := facts no pe v₁ m₁
  obtain ⟨m₂',c₂,w₂⟩ := facts no' pe' v₂ m₂
  have ea : A=tCutAtom no pe := by simpa [names,m₁] using ha
  have eb : B=tCutAtom no' pe' := by simpa [names,m₂] using hb'
  obtain ⟨v,hv⟩ : ∃ v, tChord n (L40MS.levT b e no pe) = PE.P v (L40MS.levT b e no pe) := ⟨_,rfl⟩
  obtain ⟨v',hv'⟩ : ∃ v', tChord n (L40MS.levT b e no' pe') = PE.P v' (L40MS.levT b e no' pe') := ⟨_,rfl⟩
  rw [hv] at m₁' c₁
  rw [hv'] at m₂' c₂
  have vA : A.val = {(Theta n (PE.P v (L40MS.levT b e no pe)),
      (2:ℤ) • readLabels true (antiLabel (p := p) no pe))} := by
    rw [← hv, ea]
    try rfl
  have vB : B.val = {(Theta n (PE.P v' (L40MS.levT b e no' pe')),
      (2:ℤ) • readLabels true (antiLabel (p := p) no' pe'))} := by
    rw [← hv', eb]
    try rfl
  have fa' : IsFace n {(Theta n (PE.P v (L40MS.levT b e no pe)),
      (2:ℤ) • readLabels true (antiLabel (p := p) no pe))} := by rw [← vA]; exact fa
  have fb' : IsFace n {(Theta n (PE.P v' (L40MS.levT b e no' pe')),
      (2:ℤ) • readLabels true (antiLabel (p := p) no' pe'))} := by rw [← vB]; exact fb
  have diff : (Theta n (PE.P v (L40MS.levT b e no pe)),(2:ℤ) • readLabels true (antiLabel (p := p) no pe)) ≠
      (Theta n (PE.P v' (L40MS.levT b e no' pe')),(2:ℤ) • readLabels true (antiLabel (p := p) no' pe')) := by
    intro h; apply ne; apply atom_eq; rw [vA,vB,h]
  have eq := concentric_edge bij polys fz hn m₁' m₂' (c₁.trans c₂.symm) 2 (Or.inl rfl) _ _ w₁ w₂ fa' fb' diff
  rw [vA,vB]
  refine eq.trans ((and_congr Iff.rfl (or_congr (anti_incl hp hb he no no' pe pe')
    (anti_incl hp hb he no' no pe' pe))).trans ?_)
  exact rule_shape _ _ _ _ _ _

private theorem transverse_boxes {n v w L M : ℕ} (hn : 4≤n) (hL : 2≤L ∧ L≤n-1)
    (hM : 2≤M ∧ M≤n-1) (c : doubleCenter n (.P v L)=2*n) (d : doubleCenter n (.P w M)=n) (s t : Bool) :
    ¬far n (.P w M) t ⊆ far n (.P v L) s ∧ ¬far n (.P v L) s ⊆ far n (.P w M) t ∧
      (Disjoint (far n (.P w M) t) (far n (.P v L) s) ↔ L+M≤n) := by
  let E := PE.P v L
  let D := PE.P w M
  have dir : DNM4AAux.center n D ≤ DNM4AAux.center n E := by
    dsimp [DNM4AAux.center,D,E,doubleCenter,plen] at c d ⊢; omega
  have h := DNM4AAux.boxes (E := E) (F := D) hn hL hM s t
  rw [h.1,h.2.2,h.2.1]
  simp only [DNM4AAux.aligned,DNM4AAux.off,DNM4AAux.offset,dir,if_true,DNM4AAux.sideStart]
  cases s <;> cases t <;> dsimp [E,D,plen,doubleCenter] at c d ⊢ <;> omega

private theorem transverse_rules (fz : FZD) {n v w L M : ℕ} (hn : 4≤n)
    (hv : PE.P v L∈polyElems n) (hw : PE.P w M∈polyElems n)
    (c : doubleCenter n (.P v L)=2*n) (d : doubleCenter n (.P w M)=n)
    (x y : Vec n) (sx : signed x) (sy : signed y) :
    chordPairRules n (.P v L) (.P w M) ((-2:ℤ) • x) ((2:ℤ) • y) ↔ L+M≤n ∧ separated x y := by
  classical
  let E := PE.P v L
  let D := PE.P w M
  have data s t := transverse_boxes hn (DNM1Aux.p_mem.mp hv).2 (DNM1Aux.p_mem.mp hw).2 c d s t
  have ne : E≠D := by
    intro h
    have h' := congrArg (doubleCenter n) h
    change doubleCenter n (.P v L)=doubleCenter n (.P w M) at h'
    omega
  constructor
  · intro rules
    have compat : IsCompat n {E,D} := by
      intro A ha B hb diff
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first
        | contradiction
        | exact (fz n hn _ hv _ hw ne).mpr ((rules.2.1 ne).1)
        | exact (fz n hn _ hw _ hv ne.symm).mpr ((rules.2.1 ne).2)
    have valid : ({E,D}:Finset PE) ⊆ polyElems n := pair_subset hv hw
    have chord : ∀ P∈({E,D}:Finset PE), isChord P=true := by simp [E,D,isChord]
    have lam := DNM4AAux.laminar fz hn valid chord compat (E := E) (F := D)
      (by simp) (by simp) false false
    have sum := (data false false).2.2.mp ((lam.resolve_left (data false false).1).resolve_left (data false false).2.1)
    refine ⟨sum,?_⟩
    intro i
    have dis (s t : Bool) := ((rules.2.2.2 t s).2 ((data s t).2.2.mpr sum)) i
    have pp := dis false false
    have pn := dis true false
    rcases sx i with z|z|z <;> rcases sy i with z'|z'|z' <;> simp_all [lab,Pi.smul_apply]
  · rintro ⟨sum,sep⟩
    have apart s t := (data s t).2.2.mpr sum
    have ok₁ := noncross_of_laminar hn (DNM1Aux.p_mem.mp hv).2 (DNM1Aux.p_mem.mp hw).2
      (fun s t => Or.inr (Or.inr (apart s t)))
    have ok₂ := noncross_of_laminar hn (DNM1Aux.p_mem.mp hw).2 (DNM1Aux.p_mem.mp hv).2
      (fun t s => Or.inr (Or.inr (apart s t).symm))
    refine ⟨fun h => (ne h).elim,fun _ => ⟨ok₁,ok₂⟩,?_,?_⟩
    · intro s t
      refine ⟨fun h => ((data s t).2.1 h).elim,?_⟩
      intro _ i nz eq
      rcases sep i with z|z
      · exact nz (by simp [lab,Pi.smul_apply,z])
      · exact nz (by rw [← eq]; simp [lab,Pi.smul_apply,z])
    · intro t s
      refine ⟨fun h => ((data s t).1 h).elim,?_⟩
      intro _ i nz eq
      rcases sep i with z|z
      · exact nz (by rw [← eq]; simp [lab,Pi.smul_apply,z])
      · exact nz (by simp [lab,Pi.smul_apply,z])

private theorem F_T_edge (bij : BIJ) (polys : POLYS) (fz : FZD) {p b e : List ℕ}
    (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x) (hn : 4≤L40MS.rk p b e)
    {po : Fin p.length → Option Bool} {no : Fin b.length → Option Bool} {pe pe' : Fin e.length → Option Bool}
    (vF : L40MSR.isRVx p b e (.N (.F po pe))=true) (vT : L40MSR.isRVx p b e (.N (.T no pe'))=true)
    (m : L40MSR.isM p b e no pe'=false) {A B : AtomC (L40MS.rk p b e)}
    (ha : names A (.N (.F po pe))) (hb' : names B (.N (.T no pe'))) (fa : IsFace _ A.val) (fb : IsFace _ B.val) :
    IsFace _ (A.val ∪ B.val) ↔ L40MSQ.qadj p b e (.N (.F po pe)) (.N (.T no pe'))=true := by
  let n := L40MS.rk p b e
  let L := L40MS.levF p e po pe
  let M := L40MS.levT b e no pe'
  let E := fChord n L
  let D := tChord n M
  let x := readLabels false (stableLabel (b := b) po pe)
  let y := readLabels true (antiLabel (p := p) no pe')
  have fl : (L%2=0 ∧ L≤n) ∧ 2≤L ∧ L+1≤n := by
    simpa [L,n,L40MSR.isRVx,L40MSR.qvR,and_assoc] using vF
  have tl : ((n-M)%2=0 ∧ n-M≤n) ∧ 2≤M ∧ M+1≤n := by
    simpa [M,n,L40MSR.isRVx,L40MSR.qvR,m,and_assoc] using vT
  have validF := (fChord_data hn ⟨fl.2.1,fl.2.2⟩ fl.1.1).1
  have validT := (tChord_data hn ⟨tl.2.1,tl.2.2⟩ tl.1.1).1
  have c : doubleCenter n E=2*n := by
    change 2*wrep n (placed n L (1+(n:ℤ)-(L:ℤ)/2))+(L:ℤ)-2=2*n
    rw [placed_window hn _ (by constructor <;> omega)]; omega
  have d : doubleCenter n D=n := by
    change 2*wrep n (placed n M (1+((n:ℤ)-M)/2))+(M:ℤ)-2=n
    rw [placed_window hn _ (by constructor <;> omega)]; omega
  have ea : A=fCutAtom po pe := ha
  have eb : B=tCutAtom no pe' := by simpa [names,m] using hb'
  have f : IsFace n (cfg n {E} (fun _ => (-2:ℤ) • x)) := by simpa [cfg,ea,fCutAtom,E,L,x,n] using fa
  have g : IsFace n (cfg n {D} (fun _ => (2:ℤ) • y)) := by simpa [cfg,eb,tCutAtom,D,M,y,n] using fb
  have pair := chord_union_iff bij polys fz hn (Finset.singleton_subset_iff.mpr validF) (Finset.singleton_subset_iff.mpr validT)
    (by simp [fChord,placed,isChord]) (by simp [tChord,placed,isChord]) _ _ f g
  have rules := transverse_rules fz hn validF validT c d x y (read_eigen hp hb he false _).1 (read_eigen hp hb he true _).1
  have dis : separated x y ↔ L40MS.disj pe pe'=true := by
    rw [labels_separate hp hb he]; simp only [L40MS.disj,decide_eq_true_eq]
    constructor
    · intro h k; exact h (.pe k)
    · rintro h (k|k|k)
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact h k
  rw [dis] at rules
  have edge : IsFace n (A.val ∪ B.val) ↔ chordPairRules n E D ((-2:ℤ) • x) ((2:ℤ) • y) := by
    simpa [ea,eb,fCutAtom,tCutAtom,cfg,x,y,E,D,L,M,n] using pair
  simpa [L40MSQ.qadj,L40MS.adj,L40MS.rule,n,L,M] using edge.trans rules

theorem axis_chord_union (bij : BIJ) (polys : POLYS) (fz : FZD) {n : ℕ} (hn : 4≤n)
    {f : Finset PE} (hf : f⊆polyElems n) (only : ∀ E∈f, isChord E=true)
    (y : PE → Vec n) (faceA : IsFace n (cfg n axisSet y)) (faceF : IsFace n (cfg n f y))
    (compat : IsCompat n (axisSet ∪ f)) :
    IsFace n (cfg n (axisSet ∪ f) y) ↔
      ∀ E∈f, ∀ s t, far n E s ⊆ far n (.D 1 0) t →
        lsub (lab (y E) s) (labD (meetLetters (y (.D 1 0)) (y (.D 1 1))) t) := by
  classical
  let U := axisSet ∪ f
  let H := meetLetters (y (.D 1 0)) (y (.D 1 1))
  have sub : U⊆polyElems n := Finset.union_subset (axis_subset hn) hf
  have first : PE.D 1 0∈axisSet := by simp [axisSet]
  have second : PE.D 1 1∈axisSet := by simp [axisSet]
  have u₀ : PE.D 1 0∈U := Finset.mem_union_left _ first
  have u₁ : PE.D 1 1∈U := Finset.mem_union_left _ second
  have nocol : ¬oneCol U := fun h => Nat.zero_ne_one (h.2 _ u₀ _ u₁ rfl rfl)
  have diam {E} (hE : E∈U) (hd : isChord E=false) : E∈axisSet := by
    rcases Finset.mem_union.mp hE with a|b
    · exact a
    · rw [only E b] at hd; contradiction
  have chords {E} (hE : E∈U) (ch : isChord E=true) : E∈f := by
    rcases Finset.mem_union.mp hE with a|b
    · rw [axis_no_chord a] at ch; contradiction
    · exact b
  have cf : U.filter (fun E => isChord E=true)=f := by
    ext E
    exact ⟨fun h => chords (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨Finset.mem_union_right _ h,only E h⟩⟩
  obtain ⟨dfull,⟨k,opp,agree⟩,par⟩ := (axis_face bij polys fz hn y).mp faceA
  have nz (i : Fin n) : y (.D 1 0) i≠0 := by have := dfull _ first i; omega
  have hk : H k=0 := if_neg (by have := nz k; omega)
  have hi (i) (ne : i≠k) : H i=y (.D 1 0) i := if_pos (agree i ne)
  have rc := (unitProof_VECC bij polys fz n hn f hf only (compat_of_cfg_face bij hn hf faceF) y).mp faceF
  rw [unitProof_VECD bij polys fz n hn U sub compat y]
  constructor
  · rintro ⟨_,_,_,_,B,_⟩
    obtain ⟨t,j,op,ag,inside⟩ := B 1 u₀ u₁
    have same : k=j := same_exception (dfull _ first) (s := false) (t := t) (by simpa [labD] using opp) ag
    subst j
    intro E hE s t sub' i notzero
    have data := inside E (Finset.mem_union_right _ hE) (only _ hE) s t sub' i notzero
    change (if t then (-1:ℤ) else 1)*H i=lab (y E) s i
    rw [hi i data.1]
    exact data.2.symm
  · intro inside
    refine ⟨⟨cf.symm ▸ rc.1,fun E h hd => dfull E (diam h hd)⟩,cf.symm ▸ rc.2,
      fun h => (nocol h).elim,fun h => (nocol h).elim,?_,fun E h hd => par E (diam h hd)⟩
    intro v h _
    have v1 : v=1 := by simpa [axisSet] using diam h rfl
    subst v
    refine ⟨false,k,by simpa [labD] using opp,fun i ne => by simpa [labD] using agree i ne,?_⟩
    intro E hE ch s t sub' i notzero
    have data := inside E (chords hE ch) s t sub' i notzero
    change (if t then (-1:ℤ) else 1)*H i=lab (y E) s i at data
    have notk : i≠k := by
      intro eq; subst i
      rw [hk,mul_zero] at data
      exact notzero data.symm
    exact ⟨notk,by rw [hi i notk] at data; exact data.symm⟩

private theorem contained_sides {n v L : ℕ} (hn : 4≤n) (hL : 0<L)
    (lower : 1≤wrep n (.P v L)) (upper : wrep n (.P v L)+L≤1+n) (s t : Bool) :
    far n (.P v L) s ⊆ far n (.D 1 0) t ↔ s=t := by
  let x := wrep n (.P v L)
  let off (s : Bool) : ℤ := if s then n else 0
  have shared (s : Bool) : far n (.P v L) s ⊆ far n (.D 1 0) s := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
    have hk' : k<L := Finset.mem_range.mp hk
    change DNM4AAux.edge n (x+off s+k) ∈ DNM4AAux.arc n (wrep n (.D 1 0)+off s) n
    rw [axis_window hn]
    apply DNM4AAux.mem_arc <;> dsimp [x] <;> omega
  constructor
  · intro sub
    by_contra diff
    have z : DNM4AAux.edge n (x+off s) ∈ far n (.P v L) s := by
      apply Finset.mem_image.mpr
      exact ⟨0,Finset.mem_range.mpr hL,by simp [DNM4AAux.edge,x,off] <;> rfl⟩
    have inside := (DNM4BAux.far_mod hn (.D 1 0) t (x+off s) (by rfl)).mp (sub z)
    simp only [DNM4AAux.sideStart,axis_window hn,plen] at inside
    change (x+off s-(1+off t))%(2*n)<n at inside
    have bounds : 1≤x ∧ x<1+n := by dsimp [x]; omega
    cases s <;> cases t <;> try contradiction
    · change (x+0-(1+n))%(2*n)<n at inside
      have eq : (x+0-(1+n))%(2*n)=(x+0-(1+n)+2*n)%(2*n) := by simp
      rw [eq,Int.emod_eq_of_lt (by omega) (by omega)] at inside
      omega
    · change (x+n-(1+0))%(2*n)<n at inside
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at inside
      omega
  · rintro rfl
    exact shared _

private theorem cross_nested {n L M : ℕ} (hlen : 0<L ∧ L≤n) (hM : 0<M ∧ M≤n)
    {a b : ℤ} (lo : a≤b) (hi : b+M≤a+L) :
    cross n (a,a+L) (b,b+M)=false ∧ cross n (b,b+M) (a,a+L)=false := by
  have normal : ∀ a b : ℤ, Int.emod a b = a%b := fun _ _ => rfl
  have lenL := Int.emod_eq_of_lt (a := (L:ℤ)) (by omega) (by omega : (L:ℤ)<2*n)
  have lenM := Int.emod_eq_of_lt (a := (M:ℤ)) (by omega) (by omega : (M:ℤ)<2*n)
  have e₁ := Int.emod_eq_of_lt (by omega : 0≤b-a) (by omega : b-a<2*n)
  have e₂ := Int.emod_eq_of_lt (by omega : 0≤b+M-a) (by omega : b+M-a<2*n)
  have e₃ := Int.emod_eq_of_lt (by omega : 0≤a+L-b) (by omega : a+L-b<2*n)
  have e₄ : (a-b)%(2*n)=if a=b then 0 else a-b+2*n := by
    split_ifs with h
    · rw [h,sub_self,Int.zero_emod]
    · calc
        _ = (a-b+2*n)%(2*n) := by simp
        _ = _ := Int.emod_eq_of_lt (by omega) (by omega)
  simp only [cross,inArc,outArc,normal,add_sub_cancel_left,lenL,lenM,e₁,e₂,e₃,e₄,
    Bool.or_eq_false_iff,Bool.and_eq_false_imp,decide_eq_true_eq,decide_eq_false_iff_not]
  split_ifs <;> simp_all <;> omega

private theorem half_axis_compat {n v c L : ℕ} (hn : 4≤n) (hL : 2≤L ∧ L<n)
    (lower : 1≤wrep n (.P v L)) (upper : wrep n (.P v L)+L≤1+n) :
    polyCompat n (.P v L) (.D 1 c)=true ∧ polyCompat n (.D 1 c) (.P v L)=true := by
  let x := wrep n (.P v L)
  have bounds : 1≤x ∧ x+(L:ℤ)≤1+n := ⟨lower,upper⟩
  have nest := cross_nested (n := n) (L := n) (M := L) ⟨by omega,le_rfl⟩ ⟨by omega,hL.2.le⟩ bounds.1 bounds.2
  have gap₁ : cross n (1,1+n) (x+n,x+n+L)=false := cross_gap_le (L := n) (M := L) (by
      constructor <;> omega) (by omega) (by omega) (by omega)
  have gap₂ : cross n (x+n,x+n+L) (1,1+n)=false := by
    have norm := DNM4AAux.cross_congr (n := n) (L := L) (M := n)
      (Int.ModEq.refl (x+n)) (a := x+n) (b := 1+(2*(n:ℤ))) (B := 1) (by simp [Int.ModEq])
    exact norm.symm.trans (cross_gap ⟨by omega,hL.2⟩ (by omega) (by omega) (by omega))
  have all (raw : ℤ × ℤ) (h : raw∈chords n (.P v L)) :
      cross n raw (1,1+n)=false ∧ cross n (1,1+n) raw=false := by
    have len : raw.2=raw.1+L := by
      simp only [chords,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl <;> rfl
    have origin : raw.1 ≡ (v:ℤ) [ZMOD (n:ℤ)] := by
      simp only [chords,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl <;> simp [Int.ModEq]
    obtain ⟨s,hs⟩ := choose_side (origin.trans (show x ≡ (v:ℤ) [ZMOD (n:ℤ)] from DNM1Aux.rep_mod _ _).symm)
    have sub : raw=(raw.1,raw.1+L) := Prod.ext rfl len
    have a := DNM4AAux.cross_congr (n := n) (L := L) (M := n) hs (Int.ModEq.refl (1:ℤ))
    have b := DNM4AAux.cross_congr (n := n) (L := n) (M := L) (Int.ModEq.refl (1:ℤ)) hs
    cases s
    · simp only [Bool.false_eq_true,if_false,add_zero] at a b
      exact ⟨(congrArg (fun g => cross n g (1,1+n)) sub).trans (a.trans nest.2),
        (congrArg (cross n (1,1+n)) sub).trans (b.trans nest.1)⟩
    · exact ⟨(congrArg (fun g => cross n g (1,1+n)) sub).trans (a.trans gap₂),
        (congrArg (cross n (1,1+n)) sub).trans (b.trans gap₁)⟩
  constructor
  · simp only [polyCompat,List.all_eq_true,Bool.not_eq_true']
    intro raw h side hd
    have eq : side=(1,1+(n:ℤ)) := by simpa [chords] using hd
    rw [eq]
    exact (all raw h).1
  · simp only [polyCompat,List.all_eq_true,Bool.not_eq_true']
    intro side hd raw h
    have eq : side=(1,1+(n:ℤ)) := by simpa [chords] using hd
    rw [eq]
    exact (all raw h).2

private theorem half_union (bij : BIJ) (polys : POLYS) (fz : FZD) {n : ℕ} (hn : 4≤n)
    (y z : PE → Vec n) {f : Finset PE} (hf : f⊆polyElems n)
    (half : ∀ E∈f, ∃ v L, E=.P v L ∧ 1≤wrep n E ∧ wrep n E+L≤1+n)
    (fy : IsFace n (cfg n axisSet y)) (fz' : IsFace n (cfg n f z)) :
    IsFace n (cfg n axisSet y ∪ cfg n f z) ↔
      ∀ E∈f, lsub (lab (z E) false) (meetLetters (y (.D 1 0)) (y (.D 1 1))) := by
  classical
  let u (E : PE) := if isChord E then z E else y E
  have chord E (hE : E∈f) : isChord E=true := by obtain ⟨v,L,rfl,_⟩ := half E hE; rfl
  have uy E (hE : E∈axisSet) : u E=y E := by simp [u,axis_no_chord hE]
  have uz E (hE : E∈f) : u E=z E := by simp [u,chord E hE]
  have aeq : cfg n axisSet u=cfg n axisSet y := Finset.image_congr (fun E hE => Prod.ext rfl (uy E hE))
  have feq : cfg n f u=cfg n f z := Finset.image_congr (fun E hE => Prod.ext rfl (uz E hE))
  have join : cfg n (axisSet∪f) u=cfg n axisSet y ∪ cfg n f z := by
    change (axisSet∪f).image _ = _
    rw [Finset.image_union,← aeq,← feq]; rfl
  have ok {E D} (hE : E∈f) (hD : D∈axisSet) : polyCompat n E D=true ∧ polyCompat n D E=true := by
    obtain ⟨v,L,rfl,lo,hi⟩ := half E hE
    have b := DNM1Aux.p_mem.mp (hf hE)
    have law (c : ℕ) := half_axis_compat (c := c) hn ⟨b.2.1,by omega⟩ lo hi
    simp only [axisSet,Finset.mem_insert,Finset.mem_singleton] at hD
    rcases hD with rfl|rfl <;> exact law _
  have compatible : IsCompat n (axisSet∪f) := by
    intro E he D hd ne
    rcases Finset.mem_union.mp he with ea|ec <;> rcases Finset.mem_union.mp hd with da|dc
    · exact axis_compat fz hn E ea D da ne
    · exact (fz n hn _ (axis_subset hn ea) _ (hf dc) ne).mpr (ok dc ea).2
    · exact (fz n hn _ (hf ec) _ (axis_subset hn da) ne).mpr (ok ec da).1
    · exact compat_of_cfg_face bij hn hf fz' E ec D dc ne
  have dia c (hc : c<2) : u (.D 1 c)=y (.D 1 c) := by simp [u,isChord]
  have side E (hE : E∈f) s t : far n E s⊆far n (.D 1 0) t ↔ s=t := by
    obtain ⟨v,L,rfl,lo,hi⟩ := half E hE
    have b := DNM1Aux.p_mem.mp (hf hE)
    exact contained_sides hn (by omega) lo hi s t
  rw [← join,axis_chord_union bij polys fz hn hf chord u (aeq.symm ▸ fy) (feq.symm ▸ fz') compatible,
    dia 0 (by decide),dia 1 (by decide)]
  constructor
  · intro cond E hE
    have d := cond E hE false false ((side E hE false false).mpr rfl)
    rw [uz E hE] at d
    have idD (v : Vec n) : labD v false = v := by funext i; simp [labD]
    rwa [idD] at d
  · intro cond E hE s t inc
    obtain rfl := (side E hE s t).mp inc
    rw [uz E hE]
    cases s <;> simpa [lab,labD,lsub] using cond E hE

set_option maxHeartbeats 1400000 in
theorem M_T_edge (bij : BIJ) (polys : POLYS) (fz : FZD) {p b e : List ℕ}
    (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x)
    (hn : 4≤L40MS.rk p b e) {no no' : Fin b.length → Option Bool} {pe pe' : Fin e.length → Option Bool}
    (m : L40MSR.isM p b e no pe=true) (m' : L40MSR.isM p b e no' pe'=false)
    (vT : L40MSR.isRVx p b e (.N (.T no' pe'))=true) {A B : AtomC (L40MS.rk p b e)}
    (ha : names A (.N (.T no pe))) (hb' : names B (.N (.T no' pe')))
    (fa : IsFace _ A.val) (fb : IsFace _ B.val) :
    IsFace _ (A.val ∪ B.val) ↔ L40MSQ.qadj p b e (.N (.T no pe)) (.N (.T no' pe'))=true := by
  let n := L40MS.rk p b e
  let L := L40MS.levT b e no' pe'
  let E := tChord n L
  let X := readLabels true (antiLabel (p := p) no' pe')
  let H := readLabels true (antiLabel (p := p) no pe)
  have hm : p=[1] ∧ L40MS.levT b e no pe=n := by simpa [L40MSR.isM] using m
  have len := hm.2
  have tl : ((n-L)%2=0 ∧ n-L≤n) ∧ 2≤L ∧ L+1≤n := by
    simpa [L,n,L40MSR.isRVx,L40MSR.qvR,m',and_assoc] using vT
  have hv := (tChord_data hn ⟨tl.2.1,tl.2.2⟩ tl.1.1).1
  obtain ⟨y,eqA,core⟩ : ∃ y, A.val=cfg n axisSet y ∧ meetLetters (y (.D 1 0)) (y (.D 1 1))=H := by
    simpa [names,m] using ha
  have eqT : B=tCutAtom no' pe' := by simpa [names,m'] using hb'
  have eqB : B.val=cfg n {E} (fun _ => (2:ℤ) • X) := by simp [eqT,cfg,tCutAtom,E,L,X,n]
  have rep : wrep n E=1+((n:ℤ)-L)/2 := placed_window hn _ (by constructor <;> omega)
  have half : ∀ D∈({E}:Finset PE), ∃ v M, D=.P v M ∧ 1≤wrep n D ∧ wrep n D+M≤1+n := by
    intro D hd; obtain rfl := Finset.mem_singleton.mp hd
    exact ⟨_,L,rfl,by omega,by omega⟩
  have join := half_union bij polys fz hn y (fun _ => (2:ℤ) • X) (Finset.singleton_subset_iff.mpr hv)
    half (eqA ▸ fa) (eqB ▸ fb)
  have subset : IsFace n (A.val∪B.val) ↔ lsub X H := by
    have lbl : lab ((2:ℤ) • X) false = X := by funext i; simp [lab,Pi.smul_apply]
    rw [eqA,eqB,join,core]
    simp only [Finset.mem_singleton,forall_eq,lbl]
  have reverse : ¬lsub H X := by
    intro incl
    have bound := sub_weight incl
    change weight (readLabels true (antiLabel (p := p) no pe)) ≤
      weight (readLabels true (antiLabel no' pe')) at bound
    rw [anti_weight,anti_weight] at bound
    dsimp [L,L40MS.levT] at len tl
    omega
  have both := anti_incl hp hb he no no' pe pe'
  change lsub H X ↔ _ at both
  have exclude := fun h => reverse (both.mpr h)
  have order : L40MS.levT b e no' pe'<L40MS.levT b e no pe := by change L<_; omega
  rw [subset,anti_incl hp hb he]
  have n1 : ¬ L40MS.levT b e no pe = L40MS.levT b e no' pe' := by omega
  have n2 : ¬ L40MS.levT b e no' pe' = L40MS.levT b e no pe := by omega
  simp only [L40MSQ.qadj,L40MS.adj,L40MS.rule,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not]
  tauto

theorem M_cap_edge (bij : BIJ) (polys : POLYS) (fz : FZD) {p b e : List ℕ}
    (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x)
    (hn : 4≤L40MS.rk p b e) {no : Fin b.length → Option Bool} {pe : Fin e.length → Option Bool}
    {al : Fin (L40MS.rk p b e+1)} {I : Items e} (m : L40MSR.isM p b e no pe=true)
    (vc : L40MSR.isRVx p b e (.C al I)=true) {A B : AtomC (L40MS.rk p b e)}
    (ha : names A (.N (.T no pe))) (hb' : names B (.C al I)) (fa : IsFace _ A.val) (fb : IsFace _ B.val) :
    IsFace _ (A.val ∪ B.val) ↔ L40MSQ.qadj p b e (.N (.T no pe)) (.C al I)=true := by
  classical
  let n := L40MS.rk p b e
  let w := stdRep p b e
  let H := readLabels true (antiLabel (p := p) no pe)
  let X := capLetters p b I
  let a := al.val/2
  let L := L40MSQ.capU e I/2+1
  let E := PE.P (1+a) L
  let D := PE.P (n+1-a-L) L
  let z (P : PE) := if P=E then (2:ℤ) • X else (-2:ℤ) • spAct w X
  have valid : ((al.val%2=0 ∧ al.val≤n) ∧ (al.val+L40MSQ.capU e I+2)%2=0 ∧ al.val+L40MSQ.capU e I+2≤n) ∧
      al.val+4≤al.val+L40MSQ.capU e I+2 := by
    simpa [n,L40MSR.isRVx,L40MSR.qvR,L40MSQ.beta,and_assoc] using vc
  have size := cap_weight hp hb he I
  have hl : 2≤L := by dsimp [L]; omega
  have within : 2*(a+L)≤n := by dsimp [a,L]; omega
  have dat := cap_geom hn hl within
  have sub : ({E,D}:Finset PE) ⊆ polyElems n := pair_subset dat.1 dat.2.1
  have half : ∀ P∈({E,D}:Finset PE), ∃ v l, P=.P v l ∧ 1≤wrep n P ∧ wrep n P+l≤1+n := by
    have inside (v : ℕ) (lo : 1≤v) (hi : v+L≤1+n) :
        1≤wrep n (.P v L) ∧ wrep n (.P v L)+L≤1+n := by
      have start : wrep n (.P v L)=(v:ℤ) := window_unique (L := L) (by omega)
        (DNM1Aux.rep_bounds hn (.P v L)) (by constructor <;> omega) (DNM1Aux.rep_mod _ _)
      rw [start]; omega
    intro P hP
    simp only [Finset.mem_insert,Finset.mem_singleton] at hP
    rcases hP with rfl|rfl
    · exact ⟨1+a,L,rfl,inside _ (by omega) (by omega)⟩
    · exact ⟨n+1-a-L,L,rfl,inside _ (by omega) (by omega)⟩
  obtain ⟨y,eqA,core⟩ : ∃ y, A.val=cfg n axisSet y ∧ meetLetters (y (.D 1 0)) (y (.D 1 1))=H := by
    simpa [names,m] using ha
  have eqB : B.val=cfg n {E,D} z := congrArg AtomC.val hb'
  have join := half_union bij polys fz hn y z sub half (eqA ▸ fa) (eqB ▸ fb)
  have first : lab (z E) false=X := by funext i; simp [z,lab,Pi.smul_apply]
  have second : lab (z D) false= -spAct w X := by
    have ne : D≠E := dat.2.2.1.symm
    funext i; simp [z,ne,lab,Pi.smul_apply]; omega
  have wt : spAct w H= -H := funext (read_eigen hp hb he true (antiLabel no pe)).2
  have both (inc : lsub X H) : lsub (-spAct w X) H := by
    have move := act_subsets w inc
    rw [wt] at move
    intro i nz
    have data := move i (by simpa using nz)
    change -H i = spAct w X i at data
    change H i = -spAct w X i
    omega
  have rule : IsFace n (A.val∪B.val) ↔ lsub X H := by
    rw [eqA,eqB,join,core]
    simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq,first,second]
    exact and_iff_left_of_imp both
  have hm : p=[1] ∧ L40MS.levT b e no pe=n := by simpa [L40MSR.isM] using m
  have len := hm.2
  rw [rule,cap_in_anti hp hb he]
  simp [L40MSQ.qadj,L40MSQ.capN,len,n,L40MSQ.beta]

/-- Interval tests against a cap, including the reflected member of its chord
    orbit. Positions are doubled. The cut straddles its axis, so it cannot
    itself be contained in a cap. -/
theorem F_cap_boxes {n v w L M a : ℕ} (hn : 4≤n) (hL : 2≤L ∧ L<n) (hM : 2≤M)
    (within : 2*(a+M)≤n) (faxis : doubleCenter n (.P v L)=2*n) (reflected s t : Bool)
    (origin : wrep n (.P w M) = if reflected then 1+(n:ℤ)-a-M else 1+(a:ℤ)) :
    let near := if reflected then s=t else s≠t
    (far n (.P w M) t ⊆ far n (.P v L) s ↔ near ∧ 2*(a+M)≤L) ∧
    ¬far n (.P v L) s ⊆ far n (.P w M) t ∧
    (Disjoint (far n (.P w M) t) (far n (.P v L) s) ↔ ¬near ∨ L≤2*a) := by
  let F := PE.P v L
  let C := PE.P w M
  have dir : DNM4AAux.center n C ≤ DNM4AAux.center n F := by
    dsimp [DNM4AAux.center,F,C,doubleCenter,plen] at faxis ⊢
    cases reflected <;> simp_all <;> omega
  have boxes := DNM4AAux.boxes (E := F) (F := C) hn ⟨hL.1,by dsimp [F,plen]; omega⟩
    ⟨hM,by dsimp [C,plen]; omega⟩ s t
  rw [boxes.1,boxes.2.2,boxes.2.1]
  simp only [DNM4AAux.aligned,DNM4AAux.off,DNM4AAux.offset,dir,if_true,DNM4AAux.sideStart,F,C,plen,origin]
  dsimp only [doubleCenter,plen] at faxis
  cases reflected <;> cases s <;> cases t <;> simp <;> omega

theorem T_cap_boxes {n v w L M a : ℕ} (hn : 4≤n) (hL : 2≤L ∧ L<n) (hM : 2≤M)
    (within : 2*(a+M)≤n) (taxis : doubleCenter n (.P v L)=n) (reflected s t : Bool)
    (origin : wrep n (.P w M) = if reflected then 1+(n:ℤ)-a-M else 1+(a:ℤ)) :
    (far n (.P w M) t ⊆ far n (.P v L) s ↔ s=t ∧ n-L≤2*a) ∧
    ¬far n (.P v L) s ⊆ far n (.P w M) t ∧
    (Disjoint (far n (.P w M) t) (far n (.P v L) s) ↔ s≠t ∨ 2*(a+M)≤n-L) := by
  let T := PE.P v L
  let C := PE.P w M
  have dir : DNM4AAux.center n C ≤ DNM4AAux.center n T ↔ reflected=false := by
    dsimp [DNM4AAux.center,T,C,doubleCenter,plen] at taxis ⊢
    cases reflected <;> simp_all <;> omega
  have boxes := DNM4AAux.boxes (E := T) (F := C) hn ⟨hL.1,by dsimp [T,plen]; omega⟩
    ⟨hM,by dsimp [C,plen]; omega⟩ s t
  rw [boxes.1,boxes.2.2,boxes.2.1]
  simp only [DNM4AAux.aligned,DNM4AAux.off,DNM4AAux.offset,dir,DNM4AAux.sideStart,T,C,plen,origin]
  dsimp only [doubleCenter,plen] at taxis
  cases reflected <;> cases s <;> cases t <;> simp <;> omega

theorem cap_cap_boxes {n v w L M a b : ℕ} (hn : 4≤n) (hL : 2≤L) (hM : 2≤M)
    (u : 2*(a+L)≤n) (u' : 2*(b+M)≤n) (r r' s t : Bool)
    (x : wrep n (.P v L) = if r then 1+(n:ℤ)-a-L else 1+(a:ℤ))
    (z : wrep n (.P w M) = if r' then 1+(n:ℤ)-b-M else 1+(b:ℤ)) :
    (far n (.P w M) t ⊆ far n (.P v L) s ↔ r=r' ∧ s=t ∧ a≤b ∧ b+M≤a+L) ∧
    (Disjoint (far n (.P w M) t) (far n (.P v L) s) ↔ r≠r' ∨ s≠t ∨ a+L≤b ∨ b+M≤a) := by
  have boxes := DNM4AAux.boxes (E := .P v L) (F := .P w M) hn ⟨hL,by change L≤n-1; omega⟩
    ⟨hM,by change M≤n-1; omega⟩ s t
  rw [boxes.1,boxes.2.1]
  simp only [DNM4AAux.aligned,DNM4AAux.off,DNM4AAux.offset,DNM4AAux.center,DNM4AAux.sideStart,plen,x,z]
  cases r <;> cases r' <;> cases s <;> cases t <;> simp <;> (try split_ifs) <;> omega

/-- Far-side label of a cap in each of the four quarters. -/
def capSide {n : ℕ} (w : SPerm n) (x : Vec n) (r s : Bool) : Vec n :=
  let v := if r then -spAct w x else x
  if s then -v else v

private theorem neg_subsets {n : ℕ} {x y : Vec n} (h : lsub x y) : lsub (-x) (-y) := by
  intro i nz
  simpa using congrArg Neg.neg (h i (by simpa using nz))

private theorem capSide_sub {n : ℕ} (w : SPerm n) {x y : Vec n} (sub : lsub x y) (r s : Bool) :
    lsub (capSide w x r s) (capSide w y r s) := by
  cases r <;> cases s <;> simp only [capSide,Bool.false_eq_true,if_false,if_true,neg_neg]
  · exact sub
  · exact neg_subsets sub
  · exact neg_subsets (act_subsets w sub)
  · exact act_subsets w sub

private theorem capSide_disjoint {n : ℕ} (w : SPerm n) {x : Vec n} (sep : separated x (spAct w x))
    {r s r' t : Bool} (diff : r≠r' ∨ s≠t) : ldisj (capSide w x r s) (capSide w x r' t) := by
  intro i nz eq
  have dis := sep i
  cases r <;> cases r' <;> cases s <;> cases t <;>
    simp only [capSide,Bool.false_eq_true,if_false,if_true,Pi.neg_apply,neg_neg] at nz eq <;>
    simp at diff <;> omega

private theorem disjoint_of_sub_left {n : ℕ} {x y z : Vec n} (sub : lsub x y) (dis : ldisj y z) :
    ldisj x z := by
  intro i nz eq
  have h := sub i nz
  exact dis i (h ▸ nz) (eq.trans h.symm)

theorem nested_cap_sides {p b e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1)
    (he : ∀ x ∈ e, x%2=0 ∧ 0<x) {I J : Items e} (inc : L40MSQ.inclI I J=true) (r r' s t : Bool) :
    let w := stdRep p b e
    let x := capLetters p b I
    let y := capLetters p b J
    (r=r' → s=t → lsub (capSide w x r s) (capSide w y r' t)) ∧
    (r≠r' ∨ s≠t → ldisj (capSide w x r s) (capSide w y r' t)) := by
  let w := stdRep p b e
  have sub := capSide_sub w ((cap_in_cap hp hb he I J).mpr inc) r s
  have prop := cap_label_properties hp hb he J
  exact ⟨fun er es => er ▸ es ▸ sub,fun diff => disjoint_of_sub_left sub (capSide_disjoint w prop.2.2.1 diff)⟩

private theorem four_supports {n : ℕ} {x x' y y' : Vec n} (d : separated x x') (d' : separated y y') :
    separated (x+x') (y+y') ↔ separated x y ∧ separated x y' ∧ separated x' y ∧ separated x' y' := by
  have zero {v w : Vec n} (h : separated v w) (i : Fin n) : (v+w) i=0 ↔ v i=0 ∧ w i=0 := by
    rcases h i with e|e <;> simp [e]
  constructor
  · intro all
    have one i := all i
    simp only [zero d,zero d'] at one
    exact ⟨fun i => by have := one i; tauto,fun i => by have := one i; tauto,
      fun i => by have := one i; tauto,fun i => by have := one i; tauto⟩
  · rintro ⟨h₀,h₁,h₂,h₃⟩ i
    rw [zero d,zero d']
    have a := h₀ i
    have b := h₁ i
    have c := h₂ i
    have e := h₃ i
    tauto

theorem separate_cap_sides {p b e : List ℕ} (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1)
    (he : ∀ x ∈ e, x%2=0 ∧ 0<x) (I J : Items e) :
    (∀ r s r' t : Bool, ldisj (capSide (stdRep p b e) (capLetters p b I) r s)
      (capSide (stdRep p b e) (capLetters p b J) r' t)) ↔ L40MSQ.disjI I J=true := by
  let x := capLetters p b I
  let y := capLetters p b J
  let w := stdRep p b e
  have ix := cap_label_properties hp hb he I
  have jy := cap_label_properties hp hb he J
  rw [← orientations_disjoint hp hb he,← ix.2.2.2.1,← jy.2.2.2.1,four_supports ix.2.2.1 jy.2.2.1]
  have unsigned {u v : Vec (L40MS.rk p b e)} (su : signed u) (sv : signed v)
      (d : ldisj u v) (dn : ldisj u (-v)) : separated u v := by
    intro i
    rcases su i with h|h|h <;> rcases sv i with k|k|k <;> have f := d i <;> have g := dn i <;> simp_all
  constructor
  · intro all
    refine ⟨unsigned ix.1 jy.1 (all false false false false) (all false false false true),?_,?_,?_⟩
    · exact unsigned ix.1 (act_signed w jy.1) (by simpa [capSide] using all false false true true)
        (all false false true false)
    · exact unsigned (act_signed w ix.1) jy.1 (by simpa [capSide] using all true true false false)
        (by simpa [capSide] using all true true false true)
    · exact unsigned (act_signed w ix.1) (act_signed w jy.1) (by simpa [capSide] using all true true true true)
        (by simpa [capSide] using all true true true false)
  · rintro ⟨h₀,h₁,h₂,h₃⟩ r s r' t i nz eq
    have a := h₀ i
    have b := h₁ i
    have c := h₂ i
    have d := h₃ i
    cases r <;> cases s <;> cases r' <;> cases t <;> simp [capSide] at eq nz <;> omega

private theorem signed_disjoint_symm {n : ℕ} {x y : Vec n} (h : ldisj x y) : ldisj y x := by
  intro i nz eq
  exact h i (eq ▸ nz) eq.symm

private theorem opposite_disjoint {n : ℕ} {x y : Vec n} (h : lsub x y) : ldisj x (-y) := by
  intro i nz eq
  have same := h i nz
  change -y i=x i at eq
  omega

private theorem scaled_label (n : ℕ) (x : Vec n) (s : Bool) :
    lab ((2:ℤ) • x) s = if s then -x else x := by
  funext i; cases s <;> simp [lab,Pi.smul_apply]

/-- One chord fits into the appropriate side of a longer orbit member, or is
    exterior to both sides. This leaves a signed inclusion in the former case
    and disjoint unsigned supports in the latter case. -/
theorem cut_cap_pair_rules (fz : FZD) {n v w L M : ℕ} (hn : 4≤n)
    (hE : PE.P v L∈polyElems n) (hD : PE.P w M∈polyElems n) (ne : PE.P v L≠.P w M)
    (x y : Vec n) (sx : signed x) (sy : signed y) (near : Bool) (inside outside : Prop)
    (sub : ∀ s t : Bool, far n (.P v L) s ⊆ far n (.P w M) t ↔
      t=(if s then !near else near) ∧ inside)
    (norev : ∀ s t : Bool, ¬far n (.P w M) t ⊆ far n (.P v L) s)
    (apart : ∀ s t : Bool, Disjoint (far n (.P v L) s) (far n (.P w M) t) ↔
      t≠(if s then !near else near) ∨ outside) :
    chordPairRules n (.P v L) (.P w M) ((2:ℤ) • x) ((2:ℤ) • y) ↔
      (inside ∧ lsub x (if near then -y else y)) ∨ (outside ∧ separated x y) := by
  classical
  let E := PE.P v L
  let D := PE.P w M
  have sh (s t : Bool) : lsub (lab ((2:ℤ) • x) s) (lab ((2:ℤ) • y) t) ↔
      lsub (if s then -x else x) (if t then -y else y) := by rw [scaled_label,scaled_label]
  constructor
  · intro rules
    by_cases in' : inside
    · left
      refine ⟨in',?_⟩
      exact (sh false near).mp ((rules.2.2.1 false near).1 ((sub false near).mpr ⟨rfl,in'⟩))
    · have comp : IsCompat n {E,D} := by
        intro A ha B hb diff
        simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
        rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first
          | contradiction
          | exact (fz n hn _ hE _ hD ne).mpr ((rules.2.1 ne).1)
          | exact (fz n hn _ hD _ hE ne.symm).mpr ((rules.2.1 ne).2)
      have valid : ({E,D}:Finset PE) ⊆ polyElems n := pair_subset hE hD
      have chord : ∀ P∈({E,D}:Finset PE), isChord P=true := by simp [E,D,isChord]
      have lam := DNM4AAux.laminar fz hn valid chord comp (E := D) (F := E) (by simp) (by simp) near false
      have dis : Disjoint (far n E false) (far n D near) := by
        rcases lam with h|h|h
        · exact (in' ((sub false near).mp h).2).elim
        · exact (norev false near h).elim
        · exact h
      have ext' := ((apart false near).mp dis).resolve_left (by simp)
      right
      refine ⟨ext',?_⟩
      intro i
      have q (s t : Bool) := (rules.2.2.1 s t).2 ((apart s t).mpr (Or.inr ext')) i
      have a := q false false
      have b := q false true
      rcases sx i with h|h|h <;> rcases sy i with h'|h'|h' <;> simp_all [lab,Pi.smul_apply]
  · intro condition
    have lam (s t : Bool) : far n E s ⊆ far n D t ∨ Disjoint (far n E s) (far n D t) := by
      rcases condition with ⟨in',_⟩|⟨out',_⟩
      · by_cases same : t=(if s then !near else near)
        · exact Or.inl ((sub s t).mpr ⟨same,in'⟩)
        · exact Or.inr ((apart s t).mpr (Or.inl same))
      · exact Or.inr ((apart s t).mpr (Or.inr out'))
    have okED := noncross_of_laminar hn (DNM1Aux.p_mem.mp hE).2 (DNM1Aux.p_mem.mp hD).2
      (fun s t => (lam s t).elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h.symm)))
    have okDE := noncross_of_laminar hn (DNM1Aux.p_mem.mp hD).2 (DNM1Aux.p_mem.mp hE).2
      (fun t s => (lam s t).elim Or.inl (fun h => Or.inr (Or.inr h)))
    have labels (s t : Bool) :
        (far n E s⊆far n D t → lsub (lab ((2:ℤ) • x) s) (lab ((2:ℤ) • y) t)) ∧
        (Disjoint (far n E s) (far n D t) → ldisj (lab ((2:ℤ) • x) s) (lab ((2:ℤ) • y) t)) := by
      have nonempty : (far n E s).Nonempty := by
        have len := (DNM1Aux.p_mem.mp hE).2.1
        exact Finset.Nonempty.image (Finset.nonempty_range_iff.mpr (by change L≠0; omega)) _
      have exclusive (ss : far n E s⊆far n D t) (dd : Disjoint (far n E s) (far n D t)) : False := by
        obtain ⟨k,h⟩ := nonempty
        exact Finset.disjoint_left.mp dd h (ss h)
      constructor
      · intro ss
        rcases condition with ⟨_,inc⟩|⟨out',_⟩
        · obtain ⟨rfl,_⟩ := (sub s t).mp ss
          rw [sh]
          cases s <;> cases near <;> first | exact inc | exact neg_subsets inc | simpa using neg_subsets inc
        · exact (exclusive ss ((apart s t).mpr (Or.inr out'))).elim
      · intro dd
        rcases condition with ⟨in',inc⟩|⟨_,sep⟩
        · have diff : t≠(if s then !near else near) := fun eq => exclusive ((sub s t).mpr ⟨eq,in'⟩) dd
          rw [scaled_label,scaled_label]
          cases s <;> cases near <;> cases t <;> try contradiction
          all_goals first | exact opposite_disjoint inc | simpa using opposite_disjoint inc
                          | simpa using opposite_disjoint (neg_subsets inc)
        · intro i nz eq
          rcases sep i with hx|hy
          · exact nz (by simp [lab,Pi.smul_apply,hx])
          · exact nz (by rw [← eq]; simp [lab,Pi.smul_apply,hy])
    exact ⟨fun eq => (ne eq).elim,fun _ => ⟨okED,okDE⟩,labels,
      fun t s => ⟨fun h => (norev s t h).elim,fun h => signed_disjoint_symm ((labels s t).2 h.symm)⟩⟩

private theorem act_neg {n : ℕ} (w : SPerm n) (x : Vec n) : spAct w (-x)= -spAct w x := by
  funext i; simp [spAct]

private theorem preserve_separation {n : ℕ} (w : SPerm n) {x y : Vec n} (d : separated x y) :
    separated (spAct w x) (spAct w y) := by
  intro j
  rcases d (w.1.symm j) with h|h <;> simp [spAct,h]

private theorem half_window {n v M : ℕ} (hn : 4≤n) (hM : 2≤M) (lo : 1≤v) (hi : v+M≤1+n) :
    wrep n (.P v M)=(v:ℤ) :=
  window_unique (L := M) (by omega) (DNM1Aux.rep_bounds hn _) (by constructor <;> omega) (DNM1Aux.rep_mod _ _)

theorem F_cap_edge (bij : BIJ) (polys : POLYS) (fz : FZD) {p b e : List ℕ}
    (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x)
    (hn : 4≤L40MS.rk p b e) {po : Fin p.length → Option Bool} {pe : Fin e.length → Option Bool}
    {al : Fin (L40MS.rk p b e+1)} {I : Items e} (vf : L40MSR.isRVx p b e (.N (.F po pe))=true)
    (vc : L40MSR.isRVx p b e (.C al I)=true) {A B : AtomC (L40MS.rk p b e)}
    (ha : names A (.C al I)) (hb' : names B (.N (.F po pe))) (fa : IsFace _ A.val) (fb : IsFace _ B.val) :
    IsFace _ (A.val ∪ B.val) ↔ L40MSQ.qadj p b e (.C al I) (.N (.F po pe))=true := by
  classical
  let n := L40MS.rk p b e
  let w := stdRep p b e
  let L := L40MS.levF p e po pe
  let a := al.val/2
  let M := L40MSQ.capU e I/2+1
  let pos (r : Bool) := if r then n+1-a-M else 1+a
  let P (r : Bool) := PE.P (pos r) M
  let E := fChord n L
  let X := capLetters p b I
  let Y := readLabels false (stableLabel (b := b) po pe)
  let val (r : Bool) := if r then -spAct w X else X
  let y (D : PE) := if D=P false then (2:ℤ) • X else (-2:ℤ) • spAct w X
  have fl : (L%2=0 ∧ L≤n) ∧ 2≤L ∧ L+1≤n := by simpa [L,n,L40MSR.isRVx,L40MSR.qvR,and_assoc] using vf
  have cap : ((al.val%2=0 ∧ al.val≤n) ∧ (al.val+L40MSQ.capU e I+2)%2=0 ∧ al.val+L40MSQ.capU e I+2≤n) ∧
      al.val+4≤al.val+L40MSQ.capU e I+2 := by simpa [n,L40MSR.isRVx,L40MSR.qvR,L40MSQ.beta,and_assoc] using vc
  have size := cap_weight hp hb he I
  have hM : 2≤M := by dsimp [M]; omega
  have bound : 2*(a+M)≤n := by dsimp [M,a]; omega
  have alpha : 2*a=al.val := by dsimp [a]; omega
  have beta : 2*(a+M)=L40MSQ.beta e al.val I := by dsimp [M,L40MSQ.beta]; omega
  have geom := cap_geom hn hM bound
  have legal (r : Bool) : P r∈polyElems n := by cases r; exact geom.1; exact geom.2.1
  have liftX (r : Bool) : y (P r)=(2:ℤ) • val r := by
    cases r
    · simp [y,val]
    · have ne : P true≠P false := geom.2.2.1.symm
      simp [y,ne,val]
  have WX := (read_eigen hp hb he false (stableLabel po pe))
  have WY : spAct w Y=Y := funext WX.2
  have sx : signed X := (cap_label_properties hp hb he I).1
  have signedNeg {u : Vec n} (s : signed u) : signed (-u) := by
    intro i; rcases s i with h|h|h <;> simp [h]
  have sy (r : Bool) : signed (val r) := by cases r; exact sx; exact signedNeg (act_signed w sx)
  have origin (r : Bool) : wrep n (P r)=if r then 1+(n:ℤ)-a-M else 1+(a:ℤ) := by
    have atPos : wrep n (P r)=(pos r:ℤ) :=
      half_window hn hM (by cases r <;> simp [pos] <;> omega) (by cases r <;> simp [pos] <;> omega)
    rw [atPos]; cases r <;> simp [pos] <;> omega
  have validE := (fChord_data hn ⟨fl.2.1,fl.2.2⟩ fl.1.1).1
  have center : doubleCenter n E=2*n := by
    change 2*wrep n (placed n L (1+(n:ℤ)-(L:ℤ)/2))+(L:ℤ)-2=2*n
    rw [placed_window hn _ (by constructor <;> omega)]; omega
  have rules (r : Bool) :
      chordPairRules n (P r) E (y (P r)) ((-2:ℤ) • Y) ↔
        (L40MSQ.beta e al.val I≤L ∧ lsub (val r) (if r then -Y else Y)) ∨
        (L≤al.val ∧ separated (val r) Y) := by
    have data (s t : Bool) := F_cap_boxes hn ⟨fl.2.1,fl.2.2⟩ hM bound center r t s (origin r)
    have diff : P r≠E := by
      intro eq
      apply (data false false).2.1
      change far n E false ⊆ far n (P r) false
      rw [eq]
    have gap : chordPairRules n (P r) E ((2:ℤ) • val r) ((2:ℤ) • (-Y)) ↔
        (2*(a+M)≤L ∧ lsub (val r) (if (!r) then -(-Y) else -Y)) ∨ (L≤2*a ∧ separated (val r) (-Y)) :=
      cut_cap_pair_rules fz hn (legal r) validE diff (val r) (-Y) (sy r) (signedNeg WX.1)
        (!r) (2*(a+M)≤L) (L≤2*a)
        (fun s t => by have h := (data s t).1; cases s <;> cases r <;> cases t <;> simpa using h)
        (fun s t => (data s t).2.1)
        (fun s t => by have h := (data s t).2.2; cases s <;> cases r <;> cases t <;> simpa using h)
    have sepNeg : separated (val r) (-Y) ↔ separated (val r) Y := by simp [separated]
    rw [liftX,show (-2:ℤ) • Y=(2:ℤ) • (-Y) by simp,gap,sepNeg,← beta,← alpha]
    cases r <;> simp
  have sub : ({P false,P true}:Finset PE)⊆polyElems n := pair_subset (legal false) (legal true)
  have ch : ∀ D∈({P false,P true}:Finset PE), isChord D=true := by simp [P,isChord]
  have eqA : A.val=cfg n {P false,P true} y := congrArg AtomC.val ha
  have eqB : B.val=cfg n {E} (fun _ => (-2:ℤ) • Y) := by rw [show B=fCutAtom po pe from hb']; simp [cfg,fCutAtom,E,L,n,Y]
  have pair := chord_union_iff bij polys fz hn sub (Finset.singleton_subset_iff.mpr validE) ch
    (by simp [fChord,placed,isChord]) y (fun _ => (-2:ℤ) • Y) (eqA ▸ fa) (eqB ▸ fb)
  rw [eqA,eqB]
  have expand : (∀ D∈({P false,P true}:Finset PE), ∀ D'∈({E}:Finset PE),
      chordPairRules n D D' (y D) ((-2:ℤ) • Y)) ↔
      chordPairRules n (P false) E (y (P false)) ((-2:ℤ) • Y) ∧
        chordPairRules n (P true) E (y (P true)) ((-2:ℤ) • Y) := by
    constructor
    · intro h
      exact ⟨h _ (by simp) _ (Finset.mem_singleton_self _),h _ (by simp) _ (Finset.mem_singleton_self _)⟩
    · rintro ⟨h0,h1⟩ D hD D' hD'
      rw [Finset.mem_singleton.mp hD']
      simp only [Finset.mem_insert,Finset.mem_singleton] at hD
      rcases hD with rfl|rfl
      · exact h0
      · exact h1
  refine pair.trans (expand.trans ((and_congr (rules false) (rules true)).trans ?_))
  have second : ((L40MSQ.beta e al.val I≤L ∧ lsub (val false) (if false then -Y else Y)) ∨
      (L≤al.val ∧ separated (val false) Y)) →
      ((L40MSQ.beta e al.val I≤L ∧ lsub (val true) (if true then -Y else Y)) ∨
        (L≤al.val ∧ separated (val true) Y)) := by
    rintro (⟨in',sub'⟩|⟨out',sep⟩)
    · have sub'' : lsub X Y := sub'
      have inc := act_subsets w sub''
      rw [WY] at inc
      exact Or.inl ⟨in',neg_subsets inc⟩
    · have sep' : separated X Y := sep
      have apart := preserve_separation w sep'
      rw [WY] at apart
      exact Or.inr ⟨out',fun j => by simpa [val] using apart j⟩
  refine (and_iff_left_of_imp second).trans ?_
  have q : L40MSQ.qadj p b e (.C al I) (.N (.F po pe))=true ↔
      ((decide (L≤al.val) && L40MSQ.avoids I pe) ||
        (decide (L40MSQ.beta e al.val I≤L) && L40MSQ.orientIn I pe))=true := Iff.rfl
  have i1 : lsub (val false) (if false then -Y else Y) ↔ L40MSQ.orientIn I pe=true := cap_in_stable hp hb he I po pe
  have i2 : separated (val false) Y ↔ L40MSQ.avoids I pe=true := cap_avoids_stable hp hb he I po pe
  rw [q]
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro (⟨h1,h2⟩|⟨h1,h2⟩)
    · exact Or.inr ⟨h1,i1.mp h2⟩
    · exact Or.inl ⟨h1,i2.mp h2⟩
  · rintro (⟨h1,h2⟩|⟨h1,h2⟩)
    · exact Or.inr ⟨h1,i2.mpr h2⟩
    · exact Or.inl ⟨h1,i1.mpr h2⟩

theorem T_cap_edge (bij : BIJ) (polys : POLYS) (fz : FZD) {p b e : List ℕ}
    (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x)
    (hn : 4≤L40MS.rk p b e) {no : Fin b.length → Option Bool} {pe : Fin e.length → Option Bool}
    {al : Fin (L40MS.rk p b e+1)} {I : Items e} (vf : L40MSR.isRVx p b e (.N (.T no pe))=true)
    (ord : L40MSR.isM p b e no pe=false) (vc : L40MSR.isRVx p b e (.C al I)=true) {A B : AtomC (L40MS.rk p b e)}
    (ha : names A (.C al I)) (hb' : names B (.N (.T no pe))) (fa : IsFace _ A.val) (fb : IsFace _ B.val) :
    IsFace _ (A.val ∪ B.val) ↔ L40MSQ.qadj p b e (.C al I) (.N (.T no pe))=true := by
  classical
  let n := L40MS.rk p b e
  let w := stdRep p b e
  let L := L40MS.levT b e no pe
  let a := al.val/2
  let M := L40MSQ.capU e I/2+1
  let pos (r : Bool) := if r then n+1-a-M else 1+a
  let P (r : Bool) := PE.P (pos r) M
  let E := tChord n L
  let X := capLetters p b I
  let Y := readLabels true (antiLabel (p := p) no pe)
  let val (r : Bool) := if r then -spAct w X else X
  let y (D : PE) := if D=P false then (2:ℤ) • X else (-2:ℤ) • spAct w X
  have fl : ((n-L)%2=0 ∧ n-L≤n) ∧ 2≤L ∧ L+1≤n := by simpa [L,n,L40MSR.isRVx,L40MSR.qvR,ord,and_assoc] using vf
  have cap : ((al.val%2=0 ∧ al.val≤n) ∧ (al.val+L40MSQ.capU e I+2)%2=0 ∧ al.val+L40MSQ.capU e I+2≤n) ∧
      al.val+4≤al.val+L40MSQ.capU e I+2 := by simpa [n,L40MSR.isRVx,L40MSR.qvR,L40MSQ.beta,and_assoc] using vc
  have size := cap_weight hp hb he I
  have hM : 2≤M := by dsimp [M]; omega
  have bound : 2*(a+M)≤n := by dsimp [M,a]; omega
  have alpha : 2*a=al.val := by dsimp [a]; omega
  have beta : 2*(a+M)=L40MSQ.beta e al.val I := by dsimp [M,L40MSQ.beta]; omega
  have geom := cap_geom hn hM bound
  have legal (r : Bool) : P r∈polyElems n := by cases r; exact geom.1; exact geom.2.1
  have liftX (r : Bool) : y (P r)=(2:ℤ) • val r := by
    cases r
    · simp [y,val]
    · have ne : P true≠P false := geom.2.2.1.symm
      simp [y,ne,val]
  have WX := (read_eigen hp hb he true (antiLabel no pe))
  have WY : spAct w Y= -Y := funext WX.2
  have sx : signed X := (cap_label_properties hp hb he I).1
  have signedNeg {u : Vec n} (s : signed u) : signed (-u) := by
    intro i; rcases s i with h|h|h <;> simp [h]
  have sy (r : Bool) : signed (val r) := by cases r; exact sx; exact signedNeg (act_signed w sx)
  have origin (r : Bool) : wrep n (P r)=if r then 1+(n:ℤ)-a-M else 1+(a:ℤ) := by
    have atPos : wrep n (P r)=(pos r:ℤ) :=
      half_window hn hM (by cases r <;> simp [pos] <;> omega) (by cases r <;> simp [pos] <;> omega)
    rw [atPos]; cases r <;> simp [pos] <;> omega
  have validE := (tChord_data hn ⟨fl.2.1,fl.2.2⟩ fl.1.1).1
  have center : doubleCenter n E=n := by
    change 2*wrep n (placed n L (1+((n:ℤ)-L)/2))+(L:ℤ)-2=n
    rw [placed_window hn _ (by constructor <;> omega)]; omega
  have rules (r : Bool) :
      chordPairRules n (P r) E (y (P r)) ((2:ℤ) • Y) ↔
        (n-L≤al.val ∧ lsub (val r) Y) ∨
        (L40MSQ.beta e al.val I≤n-L ∧ separated (val r) Y) := by
    have data (s t : Bool) := T_cap_boxes hn ⟨fl.2.1,fl.2.2⟩ hM bound center r t s (origin r)
    have diff : P r≠E := by
      intro eq
      apply (data false false).2.1
      change far n E false ⊆ far n (P r) false
      rw [eq]
    have gap : chordPairRules n (P r) E ((2:ℤ) • val r) ((2:ℤ) • Y) ↔
        (n-L≤2*a ∧ lsub (val r) (if false then -Y else Y)) ∨ (2*(a+M)≤n-L ∧ separated (val r) Y) :=
      cut_cap_pair_rules fz hn (legal r) validE diff (val r) Y (sy r) WX.1
        false (n-L≤2*a) (2*(a+M)≤n-L)
        (fun s t => by have h := (data s t).1; cases s <;> cases r <;> cases t <;> simpa using h)
        (fun s t => (data s t).2.1)
        (fun s t => by have h := (data s t).2.2; cases s <;> cases r <;> cases t <;> simpa using h)
    rw [liftX,gap,← beta,← alpha]
    try exact Iff.rfl
  have sub : ({P false,P true}:Finset PE)⊆polyElems n := pair_subset (legal false) (legal true)
  have ch : ∀ D∈({P false,P true}:Finset PE), isChord D=true := by simp [P,isChord]
  have eqA : A.val=cfg n {P false,P true} y := congrArg AtomC.val ha
  have eqB : B.val=cfg n {E} (fun _ => (2:ℤ) • Y) := by rw [show B=tCutAtom no pe from (by simpa [names,ord] using hb')]; simp [cfg,tCutAtom,E,L,n,Y]
  have pair := chord_union_iff bij polys fz hn sub (Finset.singleton_subset_iff.mpr validE) ch
    (by simp [tChord,placed,isChord]) y (fun _ => (2:ℤ) • Y) (eqA ▸ fa) (eqB ▸ fb)
  rw [eqA,eqB]
  have expand : (∀ D∈({P false,P true}:Finset PE), ∀ D'∈({E}:Finset PE),
      chordPairRules n D D' (y D) ((2:ℤ) • Y)) ↔
      chordPairRules n (P false) E (y (P false)) ((2:ℤ) • Y) ∧
        chordPairRules n (P true) E (y (P true)) ((2:ℤ) • Y) := by
    constructor
    · intro h
      exact ⟨h _ (by simp) _ (Finset.mem_singleton_self _),h _ (by simp) _ (Finset.mem_singleton_self _)⟩
    · rintro ⟨h0,h1⟩ D hD D' hD'
      rw [Finset.mem_singleton.mp hD']
      simp only [Finset.mem_insert,Finset.mem_singleton] at hD
      rcases hD with rfl|rfl
      · exact h0
      · exact h1
  refine pair.trans (expand.trans ((and_congr (rules false) (rules true)).trans ?_))
  have second : ((n-L≤al.val ∧ lsub (val false) Y) ∨ (L40MSQ.beta e al.val I≤n-L ∧ separated (val false) Y)) →
      ((n-L≤al.val ∧ lsub (val true) Y) ∨ (L40MSQ.beta e al.val I≤n-L ∧ separated (val true) Y)) := by
    rintro (⟨in',sub'⟩|⟨out',sep⟩)
    · have sub'' : lsub X Y := sub'
      have inc := act_subsets w sub''
      rw [WY] at inc
      exact Or.inl ⟨in',by simpa [val] using neg_subsets inc⟩
    · have sep' : separated X Y := sep
      have apart := preserve_separation w sep'
      rw [WY] at apart
      exact Or.inr ⟨out',fun j => by simpa [val] using apart j⟩
  refine (and_iff_left_of_imp second).trans ?_
  have q : L40MSQ.qadj p b e (.C al I) (.N (.T no pe))=true ↔
      ((decide (L40MSQ.beta e al.val I≤n-L) && L40MSQ.avoids I pe) ||
        (decide (n-L≤al.val) && L40MSQ.halfIn I pe))=true := Iff.rfl
  have i1 : lsub (val false) Y ↔ L40MSQ.halfIn I pe=true := cap_in_anti hp hb he I no pe
  have i2 : separated (val false) Y ↔ L40MSQ.avoids I pe=true := cap_avoids_anti hp hb he I no pe
  rw [q]
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro (⟨h1,h2⟩|⟨h1,h2⟩)
    · exact Or.inr ⟨h1,i1.mp h2⟩
    · exact Or.inl ⟨h1,i2.mp h2⟩
  · rintro (⟨h1,h2⟩|⟨h1,h2⟩)
    · exact Or.inr ⟨h1,i2.mpr h2⟩
    · exact Or.inl ⟨h1,i1.mpr h2⟩

theorem M_M_edge (bij : BIJ) {p b e : List ℕ} (hn : 4≤L40MS.rk p b e)
    {A B : AtomC (L40MS.rk p b e)} (ne : A≠B)
    {no no' : Fin b.length → Option Bool} {pe pe' : Fin e.length → Option Bool}
    (m : L40MSR.isM p b e no pe=true) (m' : L40MSR.isM p b e no' pe'=true)
    (ha : names A (.N (.T no pe))) (hb : names B (.N (.T no' pe'))) :
    IsFace _ (A.val ∪ B.val) ↔ L40MSQ.qadj p b e (.N (.T no pe)) (.N (.T no' pe'))=true := by
  obtain ⟨y,ey,_⟩ : ∃ y, A.val=cfg _ axisSet y ∧ meetLetters (y (.D 1 0)) (y (.D 1 1))=
      readLabels true (antiLabel no pe) := by simpa [names,m] using ha
  obtain ⟨z,ez,_⟩ : ∃ z, B.val=cfg _ axisSet z ∧ meetLetters (z (.D 1 0)) (z (.D 1 1))=
      readLabels true (antiLabel no' pe') := by simpa [names,m'] using hb
  have lev : L40MS.levT b e no pe = L40MS.rk p b e :=
    (show p=[1] ∧ L40MS.levT b e no pe = L40MS.rk p b e by simpa [L40MSR.isM] using m).2
  have lev' : L40MS.levT b e no' pe' = L40MS.rk p b e :=
    (show p=[1] ∧ L40MS.levT b e no' pe' = L40MS.rk p b e by simpa [L40MSR.isM] using m').2
  have eqL := lev.trans lev'.symm
  have noEdge (h : IsFace _ (A.val ∪ B.val)) : False := by
    apply ne
    apply atom_eq
    rw [ey,ez]
    apply Finset.image_congr
    intro E hE
    show (Theta _ E,y E)=(Theta _ E,z E)
    congr 1
    apply face_single_valued bij hn h (a := Theta _ E)
    · apply Finset.mem_union_left; rw [ey]; exact Finset.mem_image_of_mem _ hE
    · apply Finset.mem_union_right; rw [ez]; exact Finset.mem_image_of_mem _ hE
  have rl : L40MSQ.qadj p b e (.N (.T no pe)) (.N (.T no' pe'))=false := by
    simp [L40MSQ.qadj,L40MS.adj,L40MS.rule,eqL]
  rw [rl]
  exact ⟨fun h => (noEdge h).elim,fun h => absurd h (by decide)⟩

private theorem f_axis_cross {n L : ℕ} (hn : 4≤n) (hL : 2≤L ∧ L<n) (par : L%2=0) :
    polyCompat n (fChord n L) (.D 1 0)=false := by
  let x := 1+(n:ℤ)-(L:ℤ)/2
  let v := ((x%n).toNat)
  have modx : x ≡ (v:ℤ) [ZMOD (n:ℤ)] := by
    have z := Int.emod_nonneg x (by omega : (n:ℤ)≠0)
    simp [v,Int.ModEq,Int.toNat_of_nonneg z]
  obtain ⟨a,ha,eq⟩ := DNM4AAux.raw_side (L := L) modx
  have h : cross n (x,x+L) (1,1+n)=true := by
    have e₁ : (1-x)%(2*n)=1-x+2*n := by
      calc
        _ = (1-x+2*n)%(2*n) := by simp
        _ = _ := Int.emod_eq_of_lt (by dsimp [x]; omega) (by dsimp [x]; omega)
    have e₂ := Int.emod_eq_of_lt (by dsimp [x]; omega : 0≤1+(n:ℤ)-x) (by dsimp [x]; omega : 1+(n:ℤ)-x<2*n)
    have len := Int.emod_eq_of_lt (by omega : 0≤(L:ℤ)) (by omega : (L:ℤ)<2*n)
    have norm : ∀ a b : ℤ, Int.emod a b = a%b := fun _ _ => rfl
    simp [cross,inArc,outArc,norm,e₁,e₂,len,show x+(L:ℤ)-x=L by ring] <;> dsimp [x] at * <;> omega
  have congr := DNM4AAux.cross_congr (n := n) (L := L) (M := n) eq (Int.ModEq.refl (1:ℤ))
  have impossible (ok : polyCompat n (fChord n L) (.D 1 0)=true) : False := by
    change polyCompat n (.P v L) (.D 1 0)=true at ok
    simp only [polyCompat,List.all_eq_true,Bool.not_eq_true'] at ok
    have no := ok _ ha (1,1+n) (by simp [chords])
    exact Bool.noConfusion (no.symm.trans (congr ▸ h))
  cases eq : polyCompat n (fChord n L) (.D 1 0) <;> simp_all

theorem F_M_edge (bij : BIJ) (fz : FZD) {p b e : List ℕ} (hn : 4≤L40MS.rk p b e)
    {A B : AtomC (L40MS.rk p b e)} {po : Fin p.length → Option Bool} {no : Fin b.length → Option Bool}
    {pe pe' : Fin e.length → Option Bool} (vF : L40MSR.isRVx p b e (.N (.F po pe))=true)
    (m : L40MSR.isM p b e no pe'=true) (ha : names A (.N (.F po pe))) (hb : names B (.N (.T no pe'))) :
    IsFace _ (A.val ∪ B.val) ↔ L40MSQ.qadj p b e (.N (.F po pe)) (.N (.T no pe'))=true := by
  let n := L40MS.rk p b e
  let L := L40MS.levF p e po pe
  have hL : (L%2=0 ∧ L≤n) ∧ 2≤L ∧ L+1≤n := by
    simpa [L,n,L40MSR.isRVx,L40MSR.qvR,and_assoc] using vF
  obtain ⟨z,ez,_⟩ : ∃ z, B.val=cfg _ axisSet z ∧ meetLetters (z (.D 1 0)) (z (.D 1 1))=
      readLabels true (antiLabel no pe') := by simpa [names,m] using hb
  have len : L40MS.levT b e no pe'=L40MS.rk p b e :=
    (show p=[1] ∧ L40MS.levT b e no pe'=L40MS.rk p b e by simpa [L40MSR.isM] using m).2
  have noEdge (h : IsFace _ (A.val ∪ B.val)) : False := by
    have inA : (Theta n (fChord n L),(-2:ℤ) • readLabels false (stableLabel (b := b) po pe)) ∈ A.val := by
      rw [show A=fCutAtom po pe from ha]; exact Finset.mem_singleton_self _
    have inB : (Theta n (.D 1 0),z (.D 1 0)) ∈ B.val := by
      rw [ez]; exact Finset.mem_image_of_mem _ (by simp [axisSet])
    have good := (fChord_data hn ⟨hL.2.1,hL.2.2⟩ hL.1.1).1
    have ok := all_pairs_compat bij fz hn h good (axis_subset hn (show PE.D 1 0 ∈ axisSet by simp [axisSet]))
      (by intro eq; cases eq) (Finset.mem_union_left _ inA) (Finset.mem_union_right _ inB)
    rw [f_axis_cross hn ⟨hL.2.1,hL.2.2⟩ hL.1.1] at ok
    contradiction
  have two : 2≤L40MS.levF p e po pe := hL.2.1
  have sum : ¬ L40MS.levF p e po pe+L40MS.levT b e no pe'≤L40MS.rk p b e := by rw [len]; omega
  have rl : L40MSQ.qadj p b e (.N (.F po pe)) (.N (.T no pe'))=false := by
    simp [L40MSQ.qadj,L40MS.adj,L40MS.rule,sum]
  rw [rl]
  exact ⟨fun h => (noEdge h).elim,fun h => absurd h (by decide)⟩

private theorem capcap_bool (b1 b2 b3 b4 b5 b6 b7 b8 i j d : Bool) :
    (!(b1 && b2) && ((b3 && b4 && i) || (b5 && b6 && j) || ((b7 || b8) && d))) = true ↔
      ¬(b1 = true ∧ b2 = true) ∧ ((b3 = true ∧ b4 = true ∧ i = true) ∨ (b5 = true ∧ b6 = true ∧ j = true) ∨
        ((b7 = true ∨ b8 = true) ∧ d = true)) := by
  cases i <;> cases j <;> cases d <;> cases b1 <;> cases b2 <;> simp <;> tauto

set_option maxHeartbeats 1000000 in
/-- two cap atoms span a face iff their caps are adjacent in Q(SR, w). -/
theorem cap_cap_edge (bij : BIJ) (polys : POLYS) (fz : FZD) {p b e : List ℕ}
    (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x)
    (hn : 4≤L40MS.rk p b e) {al al' : Fin (L40MS.rk p b e+1)} {I J : Items e}
    (vc : L40MSR.isRVx p b e (.C al I)=true) (vc' : L40MSR.isRVx p b e (.C al' J)=true)
    {A B : AtomC (L40MS.rk p b e)} (ne : A≠B)
    (ha : names A (.C al I)) (hb' : names B (.C al' J)) (fa : IsFace _ A.val) (fb : IsFace _ B.val) :
    IsFace _ (A.val ∪ B.val) ↔ L40MSQ.capcap e al.val I al'.val J=true := by
  classical
  let n := L40MS.rk p b e
  let w := stdRep p b e
  let a := al.val/2
  let M := L40MSQ.capU e I/2+1
  let c := al'.val/2
  let M' := L40MSQ.capU e J/2+1
  let pos (r : Bool) := if r then n+1-a-M else 1+a
  let pos' (r : Bool) := if r then n+1-c-M' else 1+c
  let P (r : Bool) := PE.P (pos r) M
  let Q (r : Bool) := PE.P (pos' r) M'
  let X := capLetters p b I
  let Y := capLetters p b J
  let y (D : PE) := if D=P false then (2:ℤ) • X else (-2:ℤ) • spAct w X
  let z (D : PE) := if D=Q false then (2:ℤ) • Y else (-2:ℤ) • spAct w Y
  have cap : ((al.val%2=0 ∧ al.val≤n) ∧ (al.val+L40MSQ.capU e I+2)%2=0 ∧ al.val+L40MSQ.capU e I+2≤n) ∧
      al.val+4≤al.val+L40MSQ.capU e I+2 := by simpa [n,L40MSR.isRVx,L40MSR.qvR,L40MSQ.beta,and_assoc] using vc
  have cap' : ((al'.val%2=0 ∧ al'.val≤n) ∧ (al'.val+L40MSQ.capU e J+2)%2=0 ∧ al'.val+L40MSQ.capU e J+2≤n) ∧
      al'.val+4≤al'.val+L40MSQ.capU e J+2 := by simpa [n,L40MSR.isRVx,L40MSR.qvR,L40MSQ.beta,and_assoc] using vc'
  have hM : 2≤M := by dsimp [M]; omega
  have hM' : 2≤M' := by dsimp [M']; omega
  have bound : 2*(a+M)≤n := by dsimp [M,a]; omega
  have bound' : 2*(c+M')≤n := by dsimp [M',c]; omega
  have alpha : 2*a=al.val := by dsimp [a]; omega
  have alpha' : 2*c=al'.val := by dsimp [c]; omega
  have beta : 2*(a+M)=L40MSQ.beta e al.val I := by dsimp [M,L40MSQ.beta]; omega
  have beta' : 2*(c+M')=L40MSQ.beta e al'.val J := by dsimp [M',L40MSQ.beta]; omega
  have geom := cap_geom hn hM bound
  have geom' := cap_geom hn hM' bound'
  have legal (r : Bool) : P r∈polyElems n := by cases r; exact geom.1; exact geom.2.1
  have legal' (r : Bool) : Q r∈polyElems n := by cases r; exact geom'.1; exact geom'.2.1
  have origin (r : Bool) : wrep n (P r)=if r then 1+(n:ℤ)-a-M else 1+(a:ℤ) := by
    have atPos : wrep n (P r)=(pos r:ℤ) :=
      half_window hn hM (by cases r <;> simp [pos] <;> omega) (by cases r <;> simp [pos] <;> omega)
    rw [atPos]; cases r <;> simp [pos] <;> omega
  have origin' (r : Bool) : wrep n (Q r)=if r then 1+(n:ℤ)-c-M' else 1+(c:ℤ) := by
    have atPos : wrep n (Q r)=(pos' r:ℤ) :=
      half_window hn hM' (by cases r <;> simp [pos'] <;> omega) (by cases r <;> simp [pos'] <;> omega)
    rw [atPos]; cases r <;> simp [pos'] <;> omega
  have liftX (r : Bool) : y (P r)=(2:ℤ) • capSide w X r false := by
    cases r
    · simp [y,capSide]
    · have ne' : P true≠P false := geom.2.2.1.symm
      simp [y,ne',capSide]
  have liftY (r : Bool) : z (Q r)=(2:ℤ) • capSide w Y r false := by
    cases r
    · simp [z,capSide]
    · have ne' : Q true≠Q false := geom'.2.2.1.symm
      simp [z,ne',capSide]
  have labSide (x : Vec n) (r s : Bool) : lab ((2:ℤ) • capSide w x r false) s = capSide w x r s := by
    rw [scaled_label]; cases r <;> cases s <;> simp [capSide]
  have bx (r r' s t : Bool) := cap_cap_boxes hn hM hM' bound bound' r r' s t (origin r) (origin' r')
  have bx' (r r' s t : Bool) := cap_cap_boxes hn hM' hM bound' bound r' r t s (origin' r') (origin r)
  have sub : ({P false,P true}:Finset PE)⊆polyElems n := pair_subset (legal false) (legal true)
  have sub' : ({Q false,Q true}:Finset PE)⊆polyElems n := pair_subset (legal' false) (legal' true)
  have ch : ∀ D∈({P false,P true}:Finset PE), isChord D=true := by simp [P,isChord]
  have ch' : ∀ D∈({Q false,Q true}:Finset PE), isChord D=true := by simp [Q,isChord]
  have eqA : A.val=cfg n {P false,P true} y := congrArg AtomC.val ha
  have eqB : B.val=cfg n {Q false,Q true} z := congrArg AtomC.val hb'
  have pair := chord_union_iff bij polys fz hn sub sub' ch ch' y z (eqA ▸ fa) (eqB ▸ fb)
  have expand : (∀ E∈({P false,P true}:Finset PE), ∀ D∈({Q false,Q true}:Finset PE),
      chordPairRules n E D (y E) (z D)) ↔ ∀ r r' : Bool, chordPairRules n (P r) (Q r') (y (P r)) (z (Q r')) := by
    constructor
    · intro h r r'
      exact h _ (by cases r <;> simp) _ (by cases r' <;> simp)
    · intro h E hE D hD
      simp only [Finset.mem_insert,Finset.mem_singleton] at hE hD
      rcases hE with rfl|rfl <;> rcases hD with rfl|rfl
      · exact h false false
      · exact h false true
      · exact h true false
      · exact h true true
  have cc : L40MSQ.capcap e al.val I al'.val J = true ↔
      ¬(2*a=2*c ∧ 2*(a+M)=2*(c+M')) ∧ ((2*c≤2*a ∧ 2*(a+M)≤2*(c+M') ∧ L40MSQ.inclI I J=true) ∨
        (2*a≤2*c ∧ 2*(c+M')≤2*(a+M) ∧ L40MSQ.inclI J I=true) ∨
        ((2*(a+M)≤2*c ∨ 2*(c+M')≤2*a) ∧ L40MSQ.disjI I J=true)) := by
    rw [alpha,alpha',beta,beta']
    unfold L40MSQ.capcap
    rw [capcap_bool]
    simp only [decide_eq_true_eq]
  rw [eqA,eqB]
  refine pair.trans (expand.trans ?_)
  rw [cc]
  constructor
  · intro h
    by_cases hE : a=c ∧ M=M'
    · exfalso
      obtain ⟨h1,h2⟩ := hE
      have same : P false = Q false := by
        show PE.P (1+a) M = PE.P (1+c) M'
        rw [h1,h2]
      have labEq := (h false false).1 same
      have hy : y (P false) = (2:ℤ) • X := if_pos rfl
      have hz : z (Q false) = (2:ℤ) • Y := if_pos rfl
      have XY : X = Y := by
        have e2 := hy.symm.trans (labEq.trans hz)
        funext i
        have := congrFun e2 i
        simp only [Pi.smul_apply,smul_eq_mul] at this
        omega
      have IJ : I = J := cap_injective hp hb he XY
      have alEq : al = al' := Fin.ext (by omega)
      apply ne
      rw [show A = capAtom p b al.val I from ha,show B = capAtom p b al'.val J from hb',alEq,IJ]
    by_cases hN1 : c≤a ∧ a+M≤c+M'
    · have sub0 : far n (P false) false ⊆ far n (Q false) false :=
        ((bx' false false false false).1).mpr ⟨rfl,rfl,hN1.1,hN1.2⟩
      have l0 := ((h false false).2.2.1 false false).1 sub0
      rw [liftX false,liftY false,labSide,labSide] at l0
      have incl : L40MSQ.inclI I J = true := (cap_in_cap hp hb he I J).mp l0
      exact ⟨fun ⟨k1,k2⟩ => hE ⟨by omega,by omega⟩,Or.inl ⟨by omega,by omega,incl⟩⟩
    by_cases hN2 : a≤c ∧ c+M'≤a+M
    · have sub0 : far n (Q false) false ⊆ far n (P false) false :=
        ((bx false false false false).1).mpr ⟨rfl,rfl,hN2.1,hN2.2⟩
      have l0 := ((h false false).2.2.2 false false).1 sub0
      rw [liftX false,liftY false,labSide,labSide] at l0
      have incl : L40MSQ.inclI J I = true := (cap_in_cap hp hb he J I).mp l0
      exact ⟨fun ⟨k1,k2⟩ => hE ⟨by omega,by omega⟩,Or.inr (Or.inl ⟨by omega,by omega,incl⟩)⟩
    by_cases hD : a+M≤c ∨ c+M'≤a
    · have all : ∀ r s r' t : Bool, ldisj (capSide w X r s) (capSide w Y r' t) := by
        intro r s r' t
        have d := ((bx' r r' s t).2).mpr (Or.inr (Or.inr (by omega)))
        have l := ((h r r').2.2.1 s t).2 d
        rw [liftX r,liftY r',labSide,labSide] at l
        exact l
      have dj := (separate_cap_sides hp hb he I J).mp all
      exact ⟨fun ⟨k1,k2⟩ => by omega,Or.inr (Or.inr ⟨by omega,dj⟩)⟩
    · exfalso
      have neq : P false ≠ Q false := by
        intro eq
        have eq' : PE.P (1+a) M = PE.P (1+c) M' := eq
        obtain ⟨e1,e2⟩ := PE.P.inj eq'
        exact hE ⟨by omega,e2⟩
      have pc := (h false false).2.1 neq
      have valid : ({P false,Q false}:Finset PE) ⊆ polyElems n := pair_subset (legal false) (legal' false)
      have chord : ∀ D∈({P false,Q false}:Finset PE), isChord D=true := by simp [P,Q,isChord]
      have comp : IsCompat n {P false,Q false} := by
        intro A' hA' B' hB' diff
        simp only [Finset.mem_insert,Finset.mem_singleton] at hA' hB'
        rcases hA' with rfl|rfl <;> rcases hB' with rfl|rfl
        · exact absurd rfl diff
        · exact (fz n hn _ (legal false) _ (legal' false) diff).mpr pc.1
        · exact (fz n hn _ (legal' false) _ (legal false) diff).mpr pc.2
        · exact absurd rfl diff
      have lam := DNM4AAux.laminar fz hn valid chord comp (E := P false) (F := Q false) (by simp) (by simp)
        false false
      rcases lam with k|k|k
      · obtain ⟨-,-,k1,k2⟩ := ((bx false false false false).1).mp k
        exact hN2 ⟨k1,k2⟩
      · obtain ⟨-,-,k1,k2⟩ := ((bx' false false false false).1).mp k
        exact hN1 ⟨k1,k2⟩
      · rcases ((bx false false false false).2).mp k with k|k|k|k
        · exact k rfl
        · exact k rfl
        · exact hD (Or.inl k)
        · exact hD (Or.inr k)
  · rintro ⟨hne,hcase⟩ r r'
    have nestedPQ (s t : Bool) : far n (Q r') t ⊆ far n (P r) s ∨ far n (P r) s ⊆ far n (Q r') t ∨
        Disjoint (far n (Q r') t) (far n (P r) s) := by
      by_cases same : r = r' ∧ s = t
      · obtain ⟨hr,hs⟩ := same
        subst hr; subst hs
        rcases hcase with ⟨h1,h2,_⟩|⟨h1,h2,_⟩|⟨h1,_⟩
        · exact Or.inr (Or.inl (((bx' r r s s).1).mpr ⟨rfl,rfl,by omega,by omega⟩))
        · exact Or.inl (((bx r r s s).1).mpr ⟨rfl,rfl,by omega,by omega⟩)
        · exact Or.inr (Or.inr (((bx r r s s).2).mpr (Or.inr (Or.inr (by omega)))))
      · refine Or.inr (Or.inr (((bx r r' s t).2).mpr ?_))
        by_cases hr : r = r'
        · exact Or.inr (Or.inl (fun hs => same ⟨hr,hs⟩))
        · exact Or.inl hr
    have nestedQP (t s : Bool) : far n (P r) s ⊆ far n (Q r') t ∨ far n (Q r') t ⊆ far n (P r) s ∨
        Disjoint (far n (P r) s) (far n (Q r') t) := by
      rcases nestedPQ s t with k|k|k
      · exact Or.inr (Or.inl k)
      · exact Or.inl k
      · exact Or.inr (Or.inr k.symm)
    have notSame (s t : Bool) (h : ¬(r = r' ∧ s = t)) : r ≠ r' ∨ s ≠ t := by
      by_cases hr : r = r'
      · exact Or.inr (fun hs => h ⟨hr,hs⟩)
      · exact Or.inl hr
    have notSame' (s t : Bool) (h : ¬(r = r' ∧ s = t)) : r' ≠ r ∨ t ≠ s := by
      rcases notSame s t h with k|k
      · exact Or.inl (fun e => k e.symm)
      · exact Or.inr (fun e => k e.symm)
    refine ⟨fun eq => ?_,fun _ => ⟨noncross_of_laminar hn ⟨hM,by omega⟩ ⟨hM',by omega⟩ nestedPQ,
      noncross_of_laminar hn ⟨hM',by omega⟩ ⟨hM,by omega⟩ nestedQP⟩,?_,?_⟩
    · exfalso
      have eq' : PE.P (pos r) M = PE.P (pos' r') M' := eq
      obtain ⟨e1,e2⟩ := PE.P.inj eq'
      apply hne
      cases r <;> cases r' <;> simp [pos,pos'] at e1 <;> omega
    · intro s t
      rw [liftX r,liftY r',labSide,labSide]
      constructor
      · intro hs
        obtain ⟨hr,hst,h1,h2⟩ := ((bx' r r' s t).1).mp hs
        rcases hcase with ⟨_,_,inc⟩|⟨k1,k2,_⟩|⟨k1,_⟩
        · exact (nested_cap_sides hp hb he inc r r' s t).1 hr.symm hst.symm
        · exact (hne ⟨by omega,by omega⟩).elim
        · exfalso; omega
      · intro hd
        rcases hcase with ⟨k1,k2,inc⟩|⟨k1,k2,inc⟩|⟨_,dj⟩
        · by_cases same : r = r' ∧ s = t
          · exfalso
            obtain ⟨hr,hs⟩ := same
            subst hr; subst hs
            rcases ((bx' r r s s).2).mp hd with k|k|k|k
            · exact k rfl
            · exact k rfl
            · omega
            · omega
          · exact (nested_cap_sides hp hb he inc r r' s t).2 (notSame s t same)
        · by_cases same : r = r' ∧ s = t
          · exfalso
            obtain ⟨hr,hs⟩ := same
            subst hr; subst hs
            rcases ((bx' r r s s).2).mp hd with k|k|k|k
            · exact k rfl
            · exact k rfl
            · omega
            · omega
          · exact signed_disjoint_symm ((nested_cap_sides hp hb he inc r' r t s).2 (notSame' s t same))
        · exact (separate_cap_sides hp hb he I J).mpr dj r s r' t
    · intro t s
      rw [liftX r,liftY r',labSide,labSide]
      constructor
      · intro hs
        obtain ⟨hr,hst,h1,h2⟩ := ((bx r r' s t).1).mp hs
        rcases hcase with ⟨k1,k2,_⟩|⟨_,_,inc⟩|⟨k1,_⟩
        · exact (hne ⟨by omega,by omega⟩).elim
        · exact (nested_cap_sides hp hb he inc r' r t s).1 hr.symm hst.symm
        · exfalso; omega
      · intro hd
        rcases hcase with ⟨k1,k2,inc⟩|⟨k1,k2,inc⟩|⟨_,dj⟩
        · by_cases same : r = r' ∧ s = t
          · exfalso
            obtain ⟨hr,hs⟩ := same
            subst hr; subst hs
            rcases ((bx r r s s).2).mp hd with k|k|k|k
            · exact k rfl
            · exact k rfl
            · omega
            · omega
          · exact signed_disjoint_symm ((nested_cap_sides hp hb he inc r r' s t).2 (notSame s t same))
        · by_cases same : r = r' ∧ s = t
          · exfalso
            obtain ⟨hr,hs⟩ := same
            subst hr; subst hs
            rcases ((bx r r s s).2).mp hd with k|k|k|k
            · exact k rfl
            · exact k rfl
            · omega
            · omega
          · exact (nested_cap_sides hp hb he inc r' r t s).2 (notSame' s t same)
        · exact signed_disjoint_symm ((separate_cap_sides hp hb he I J).mpr dj r s r' t)

theorem named_edge_cases (bij : BIJ) (polys : POLYS) (fz : FZD) {p b e : List ℕ}
    (hp : ∀ x ∈ p, x%2=1) (hb : ∀ x ∈ b, x%2=1) (he : ∀ x ∈ e, x%2=0 ∧ 0<x) (hn : 4≤L40MS.rk p b e)
    {A B : AtomC (L40MS.rk p b e)} {v v' : Quarter p b e} (ne : A≠B)
    (va : v ∈ L40MSR.rverts p b e) (vb : v' ∈ L40MSR.rverts p b e) (ha : names A v) (hb' : names B v')
    (fa : IsFace _ A.val) (fb : IsFace _ B.val)
    (rest : ∀ al I al' J, v=.C al I → v'=.C al' J →
      (IsFace _ (A.val ∪ B.val) ↔ L40MSQ.capcap e al.val I al'.val J=true)) :
    IsFace _ (A.val ∪ B.val) ↔ L40MSQ.qadj p b e v v'=true := by
  have hv := (Finset.mem_filter.mp va).2
  have hv' := (Finset.mem_filter.mp vb).2
  have swap (x y : L40MS.MVx p.length b.length e.length)
      (edge : IsFace _ (B.val ∪ A.val) ↔ L40MSQ.qadj p b e (.N y) (.N x)=true) :
      IsFace _ (A.val ∪ B.val) ↔ L40MSQ.qadj p b e (.N x) (.N y)=true := by
    rw [Finset.union_comm]
    exact edge.trans (by simp only [L40MSQ.qadj,L40MS.adj,Bool.or_comm (L40MS.rule p b e y x)])
  cases v with
  | C al I =>
    cases v' with
    | C al' J => exact rest al I al' J rfl rfl
    | N y =>
      cases y with
      | F => exact F_cap_edge bij polys fz hp hb he hn hv' hv ha hb' fa fb
      | D => contradiction
      | T no pe =>
        cases m : L40MSR.isM p b e no pe with
        | false => exact T_cap_edge bij polys fz hp hb he hn hv' m hv ha hb' fa fb
        | true =>
          rw [Finset.union_comm]
          exact M_cap_edge bij polys fz hp hb he hn m hv hb' ha fb fa
  | N x =>
    cases v' with
    | C al I =>
      cases x with
      | F =>
        rw [Finset.union_comm]
        exact F_cap_edge bij polys fz hp hb he hn hv hv' hb' ha fb fa
      | D => contradiction
      | T no pe =>
        cases m : L40MSR.isM p b e no pe with
        | false =>
          rw [Finset.union_comm]
          exact T_cap_edge bij polys fz hp hb he hn hv m hv' hb' ha fb fa
        | true => exact M_cap_edge bij polys fz hp hb he hn m hv' ha hb' fa fb
    | N x' =>
      cases x with
      | D => contradiction
      | F po pe =>
        cases x' with
        | D => contradiction
        | F => exact F_F_edge bij polys fz hp hb he hn hv hv' ne ha hb' fa fb
        | T no pe' =>
          cases m : L40MSR.isM p b e no pe' with
          | true => exact F_M_edge bij fz hn hv m ha hb'
          | false => exact F_T_edge bij polys fz hp hb he hn hv hv' m ha hb' fa fb
      | T no pe =>
        cases x' with
        | D => contradiction
        | F po pe' =>
          apply swap
          cases m : L40MSR.isM p b e no pe with
          | true => exact F_M_edge bij fz hn hv' m hb' ha
          | false => exact F_T_edge bij polys fz hp hb he hn hv' hv m hb' ha fb fa
        | T no' pe' =>
          cases m : L40MSR.isM p b e no pe <;> cases m' : L40MSR.isM p b e no' pe'
          · exact T_T_edge bij polys fz hp hb he hn hv hv' m m' ne ha hb' fa fb
          · apply swap
            exact M_T_edge bij polys fz hp hb he hn m' m hv hb' ha fb fa
          · exact M_T_edge bij polys fz hp hb he hn m m' hv' ha hb' fa fb
          · exact M_M_edge bij hn ne m m' ha hb'

/-- It suffices to identify the graph on actual atoms. This also handles empty vertex sets. -/
theorem assemble {p b e : List ℕ} (bij : BIJ) (polys : POLYS) (fz : FZD) (tr : TRANSDIM)
    (hn : 4 ≤ L40MS.rk p b e) (odd : L40MS.rk p b e % 2 = 1) (hw : IsEven (stdRep p b e))
    (q : ↥(atomsC (L40MS.rk p b e) .SR (stdRep p b e)) ≃ ↥(L40MSR.rverts p b e))
    (edges : ∀ a b' : ↥(atomsC (L40MS.rk p b e) .SR (stdRep p b e)), a ≠ b' →
      (IsFace (L40MS.rk p b e) (a.val.val ∪ b'.val.val) ↔
        L40MSQ.qadj p b e (q a).val (q b').val = true)) :
    ∃ φ : AtomC (L40MS.rk p b e) → Quarter p b e, ∃ ψ : Quarter p b e → AtomC (L40MS.rk p b e),
      (∀ A ∈ atomsC (L40MS.rk p b e) .SR (stdRep p b e), φ A ∈ L40MSR.rverts p b e ∧ ψ (φ A) = A) ∧
      (∀ x ∈ L40MSR.rverts p b e, ψ x ∈ atomsC (L40MS.rk p b e) .SR (stdRep p b e) ∧ φ (ψ x) = x) ∧
      ∀ As : Finset (AtomC (L40MS.rk p b e)), As ⊆ atomsC (L40MS.rk p b e) .SR (stdRep p b e) →
        (As ∈ Kc (L40MS.rk p b e) .SR (stdRep p b e) ↔ As.image φ ∈ L40MSR.QMSR p b e) := by
  classical
  let φ (A : AtomC (L40MS.rk p b e)) : Quarter p b e :=
    if h : A ∈ atomsC _ .SR (stdRep p b e) then (q ⟨A,h⟩).val else .N (.F (fun _ => none) (fun _ => none))
  let ψ (x : Quarter p b e) : AtomC (L40MS.rk p b e) :=
    if h : x ∈ L40MSR.rverts p b e then (q.symm ⟨x,h⟩).val else ⟨∅⟩
  have atAtom A (h : A ∈ atomsC _ .SR (stdRep p b e)) : φ A = (q ⟨A,h⟩).val := dif_pos h
  have atQuarter x (h : x ∈ L40MSR.rverts p b e) : ψ x = (q.symm ⟨x,h⟩).val := dif_pos h
  refine ⟨φ,ψ,?_,?_,?_⟩
  · intro A h
    rw [atAtom A h]
    exact ⟨(q ⟨A,h⟩).property, (atQuarter _ (q ⟨A,h⟩).property).trans
      (congrArg Subtype.val (q.symm_apply_apply ⟨A,h⟩))⟩
  · intro x h
    rw [atQuarter x h]
    exact ⟨(q.symm ⟨x,h⟩).property,(atAtom _ (q.symm ⟨x,h⟩).property).trans
      (congrArg Subtype.val (q.apply_symm_apply ⟨x,h⟩))⟩
  · intro As hs
    have into : As.image φ ⊆ L40MSR.rverts p b e := by
      intro x hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      rw [atAtom a (hs ha)]
      exact (q ⟨a,hs ha⟩).property
    have edge {a b' : AtomC (L40MS.rk p b e)} (ha : a ∈ As) (hb : b' ∈ As) (ne : a ≠ b') :
        IsFace (L40MS.rk p b e) (a.val ∪ b'.val) ↔ L40MSQ.qadj p b e (φ a) (φ b') = true := by
      rw [atAtom _ (hs ha),atAtom _ (hs hb)]
      exact edges ⟨a,hs ha⟩ ⟨b',hs hb⟩ (fun h => ne (congrArg Subtype.val h))
    rw [sr_flag bij polys fz tr hn odd hw hs]
    change _ ↔ _ ∈ (L40MSR.rverts p b e).powerset.filter _
    rw [Finset.mem_filter, Finset.mem_powerset, and_iff_right into]
    constructor
    · intro h x hx x' hx' diff
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b',hb,rfl⟩ := Finset.mem_image.mp hx'
      have ne : a ≠ b' := fun eq => diff (congrArg φ eq)
      exact (edge ha hb ne).mp (h a ha b' hb ne)
    · intro h a ha b' hb ne
      apply (edge ha hb ne).mpr
      apply h _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb)
      rw [atAtom _ (hs ha),atAtom _ (hs hb)]
      exact fun e => ne (congrArg Subtype.val (q.injective (Subtype.ext e)))

end DNM7MSRAux

theorem unitProof_MSRMODEL : DNM7MSR.MSRMODEL := by
  intro bij polys fz tr p b e hp hb he ha hd hn
  obtain ⟨q,named⟩ := DNM7MSRAux.vertex_dictionary bij polys fz tr hp hb he ha hd hn
  apply DNM7MSRAux.assemble bij polys fz tr hn (DNM7MSRAux.rank_odd hp hb he ha hd)
    (DNM7MSRAux.stdRep_even p b e hb hd) q
  intro a a' ne
  have face (z : ↥(DNM7MS.atomsC (L40MS.rk p b e) .SR (DNM7MS.stdRep p b e))) :
      DNM4A.IsFace _ z.val.val :=
    ((tr bij polys _ hn .SR _ (DNM7MSRAux.stdRep_even p b e hb hd)).1 _).mp
      (Finset.mem_filter.mp (DNM7MSRAux.mem_atomsC_iff.mp z.property)).1
  apply DNM7MSRAux.named_edge_cases bij polys fz hp hb he hn (fun eq => ne (Subtype.ext eq))
    (q a).property (q a').property (named a) (named a') (face a) (face a')
  intro al I al' J leftCap rightCap
  have va := (q a).property
  have vb := (q a').property
  have na := named a
  have nb := named a'
  rw [leftCap] at va na
  rw [rightCap] at vb nb
  exact DNM7MSRAux.cap_cap_edge bij polys fz hp hb he hn (Finset.mem_filter.mp va).2 (Finset.mem_filter.mp vb).2
    (fun eq => ne (Subtype.ext eq)) na nb (face a) (face a')
