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
public import Library.StepsL1l.M084

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace DNM7MSAux

open DNM1 DNM2 DNM4A DNM5 DNM7MS
open Classical

private theorem prefix_bounds (L : List ℕ) (pos : ∀ x ∈ L, 0 < x) :
    (∀ k : Fin L.length, (L.take k.val).sum < L.sum) ∧
      StrictMono (fun k : Fin L.length => (L.take k.val).sum) := by
  induction L with
  | nil => exact ⟨fun k => Fin.elim0 k, fun {k} => Fin.elim0 k⟩
  | cons x xs ih =>
    obtain ⟨hlt, hmono⟩ := ih (fun y hy => pos y (List.mem_cons_of_mem _ hy))
    have hx := pos x (List.mem_cons_self ..)
    constructor
    · intro k
      refine Fin.cases ?_ (fun k => ?_) k
      · simpa using (show 0 < x + xs.sum by omega)
      · simpa [List.take_succ_cons] using Nat.add_lt_add_left (hlt k) x
    · intro i j hij
      revert hij
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases (by simp) (fun j _ => ?_) j
        simpa [List.take_succ_cons] using (show 0 < x + (xs.take j.val).sum by omega)
      · refine Fin.cases (by simp) (fun j h => ?_) j
        simpa [List.take_succ_cons] using Nat.add_lt_add_left (hmono (Fin.succ_lt_succ_iff.mp h)) x

theorem stdRep_even {po no pe : List ℕ} (row : L40MS.IsMSRow po no pe) :
    IsEven (stdRep po no pe) := by
  classical
  have hpos (x) (hx : x ∈ no) : 0 < x := by have := row.2.1 x hx; omega
  obtain ⟨hlt, hmono⟩ := prefix_bounds no hpos
  let start (k : Fin no.length) : Fin (L40MS.rk po no pe) :=
    ⟨po.sum + (no.take k.val).sum, by
      have := hlt k
      unfold L40MS.rk
      omega⟩
  have hinj : Function.Injective start := by
    intro i j h
    apply hmono.injective
    exact Nat.add_left_cancel (congrArg Fin.val h)
  have heq : (Finset.univ.filter fun j => (stdRep po no pe).2 j = true) =
      Finset.univ.image start := by
    ext j
    simp only [stdRep, stdSign, Finset.mem_filter, Finset.mem_univ, true_and,
      decide_eq_true_eq, Finset.mem_image]
    constructor
    · rintro ⟨k,h⟩
      exact ⟨k, Fin.ext h.symm⟩
    · rintro ⟨k,rfl⟩
      exact ⟨k,rfl⟩
  unfold IsEven
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  exact row.2.2.2.2.1

private def consEquiv (l : ℕ) (L : List ℕ) :
    Fin l ⊕ Fin L.sum ≃ Fin (l :: L).sum :=
  finSumFinEquiv.trans (finCongr List.sum_cons.symm)

private theorem perm_congr_on_image {α β : Type*} (e : α ≃ β)
    (p : Equiv.Perm α) (x : α) : (e.permCongr p) (e x) = e (p x) := by
  change e (p (e.symm (e x))) = e (p x)
  rw [e.symm_apply_apply]

private theorem blockPerm_left (l : ℕ) (L : List ℕ) (i : Fin l) :
    blockPerm (l :: L) (consEquiv l L (.inl i)) =
      consEquiv l L (.inl (finRotate l i)) := by
  rw [blockPerm]
  simp only [consEquiv, Equiv.trans_apply, perm_congr_on_image] <;> rfl

private theorem blockPerm_right (l : ℕ) (L : List ℕ) (i : Fin L.sum) :
    blockPerm (l :: L) (consEquiv l L (.inr i)) =
      consEquiv l L (.inr (blockPerm L i)) := by
  rw [blockPerm]
  simp only [consEquiv, Equiv.trans_apply, perm_congr_on_image] <;> rfl

private def blockCoord : (pre : List ℕ) → (l : ℕ) → (post : List ℕ) →
    Fin l → Fin (pre ++ l :: post).sum
  | [], l, post, i => consEquiv l post (.inl i)
  | a :: pre, l, post, i => consEquiv a _ (.inr (blockCoord pre l post i))

private theorem blockCoord_val (pre : List ℕ) (l : ℕ) (post : List ℕ) (i : Fin l) :
    (blockCoord pre l post i).val = pre.sum + i.val := by
  induction pre with
  | nil =>
    change i.val = 0 + i.val
    omega
  | cons a pre ih =>
    change a + (blockCoord pre l post i).val = (a + pre.sum) + i.val
    rw [ih, Nat.add_assoc]

private theorem blockPerm_coord (pre : List ℕ) (l : ℕ) (post : List ℕ) (i : Fin l) :
    blockPerm _ (blockCoord pre l post i) = blockCoord pre l post (finRotate l i) := by
  induction pre with
  | nil => exact blockPerm_left _ _ _
  | cons a pre ih =>
    exact (blockPerm_right a (pre ++ l :: post) (blockCoord pre l post i)).trans
      (congrArg (fun j => consEquiv a (pre ++ l :: post) (.inr j)) ih)

theorem stdPerm_coord {po no pe pre post : List ℕ} {l : ℕ}
    (blocks : rowLens po no pe = pre ++ l :: post) (i : Fin l)
    (j : Fin (L40MS.rk po no pe)) (hj : j.val = pre.sum + i.val) :
    (stdPerm po no pe j).val = pre.sum + (finRotate l i).val := by
  unfold stdPerm
  simp only [Equiv.permCongr_apply, finCongr_apply]
  have coord {L : List ℕ} (h : L = pre ++ l :: post) (k : Fin L.sum)
      (hk : k.val = pre.sum + i.val) :
      (blockPerm L k).val = pre.sum + (finRotate l i).val := by
    subst L
    have he : k = blockCoord pre l post i := Fin.ext (hk.trans (blockCoord_val ..).symm)
    rw [he, blockPerm_coord, blockCoord_val]
  apply coord blocks
  exact hj

/-- Alternating signs along the interior of an antistable block. -/
def phase (anti : Bool) (i : ℕ) : ℤ := if anti = true ∧ i % 2 = 1 then -1 else 1

private theorem phase_succ (anti : Bool) (k : ℕ) :
    phase anti (k+1) = phase anti 1 * phase anti k := by
  cases anti <;> simp [phase] <;> split_ifs <;> omega

/-- Interior and closing equations, with the signed wrap at coordinate zero. -/
def cycleLaw {m : ℕ} (neg anti : Bool) (X : Fin (m+1) → ℤ) : Prop :=
  (∀ i : Fin m, X i.succ = phase anti 1 * X i.castSucc) ∧
    X 0 = phase neg 1 * phase anti 1 * X (Fin.last m)

theorem cycleLaw_iff {m : ℕ} (neg anti : Bool) (X : Fin (m+1) → ℤ) :
    cycleLaw neg anti X ↔
      (∀ i, X i = phase anti i.val * X 0) ∧
        (X 0 = 0 ∨ neg = (anti && decide ((m+1) % 2 = 1))) := by
  have close (a : ℤ) : a = phase neg 1 * phase anti (m+1) * a ↔
      a = 0 ∨ neg = (anti && decide ((m+1) % 2 = 1)) := by
    cases neg <;> cases anti <;> by_cases h : (m+1)%2=1 <;> simp [phase,h] <;> omega
  constructor
  · intro h
    have law (i : Fin (m+1)) : X i = phase anti i.val * X 0 := by
      induction i using Fin.induction with
      | zero => simp [phase]
      | succ i ih =>
        calc
          X i.succ = phase anti 1 * X i.castSucc := h.1 i
          _ = phase anti 1 * (phase anti i.val * X 0) := congrArg _ ih
          _ = phase anti (i.val + 1) * X 0 := by rw [phase_succ anti i.val, mul_assoc]
    refine ⟨law, (close _).mp ?_⟩
    calc
      X 0 = phase neg 1 * phase anti 1 * X (Fin.last m) := h.2
      _ = phase neg 1 * phase anti (m+1) * X 0 := by
        rw [law (Fin.last m), Fin.val_last, phase_succ anti m]
        ring
  · rintro ⟨law,h⟩
    constructor
    · intro i
      calc
        X i.succ = phase anti (i.val+1) * X 0 := law i.succ
        _ = phase anti 1 * (phase anti i.val * X 0) := by rw [phase_succ anti i.val, mul_assoc]
        _ = phase anti 1 * X i.castSucc := congrArg _ (law i.castSucc).symm
    · have hh := (close _).mpr h
      calc
        X 0 = phase neg 1 * phase anti (m+1) * X 0 := hh
        _ = phase neg 1 * phase anti 1 * X (Fin.last m) := by
          rw [law (Fin.last m), Fin.val_last, phase_succ anti m]
          ring

private theorem split_at_block : ∀ (L : List ℕ) (k : Fin L.length),
    L = L.take k.val ++ L.get k :: L.drop (k.val+1)
  | [], k => Fin.elim0 k
  | a :: L, k => by
    refine Fin.cases ?_ (fun k => ?_) k
    · simp
    · simpa using congrArg (List.cons a) (split_at_block L k)

private def listCell : (L : List ℕ) → (k : Fin L.length) → Fin (L.get k) → Fin L.sum
  | [], k => Fin.elim0 k
  | a :: L, k => Fin.cases (fun j => consEquiv a L (.inl j))
      (fun k j => consEquiv a L (.inr (listCell L k j))) k

private theorem listCell_val (L : List ℕ) (k : Fin L.length) (i : Fin (L.get k)) :
    (listCell L k i).val = (L.take k.val).sum + i.val := by
  induction L with
  | nil => exact Fin.elim0 k
  | cons a L ih =>
    revert i
    refine Fin.cases ?_ (fun k => ?_) k
    · intro i
      change i.val = 0 + i.val
      omega
    · intro i
      change a + (listCell L k i).val = (a + (L.take k.val).sum) + i.val
      rw [ih, Nat.add_assoc]

private theorem listCell_cover (L : List ℕ) (i : Fin L.sum) :
    ∃ (k : Fin L.length) (j : Fin (L.get k)), listCell L k j = i := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons a L ih =>
    obtain ⟨x,rfl⟩ := (consEquiv a L).surjective i
    cases x with
    | inl x => exact ⟨0,x,rfl⟩
    | inr x =>
      obtain ⟨k,j,rfl⟩ := ih x
      exact ⟨k.succ,j,rfl⟩

private theorem listCell_unique (L : List ℕ) {k k' : Fin L.length}
    {i : Fin (L.get k)} {j : Fin (L.get k')} (h : listCell L k i = listCell L k' j) :
    k = k' ∧ i.val = j.val := by
  induction L with
  | nil => exact Fin.elim0 k
  | cons a L ih =>
    cases k using Fin.cases <;> cases k' using Fin.cases
    ·
      have e := (consEquiv a L).injective h
      exact ⟨rfl,congrArg Fin.val (Sum.inl.inj e)⟩
    · have e := (consEquiv a L).injective h
      cases e
    · have e := (consEquiv a L).injective h
      cases e
    ·
      obtain ⟨hk,hj⟩ := ih (Sum.inr.inj ((consEquiv a L).injective h))
      exact ⟨congrArg Fin.succ hk,hj⟩

private def rowEquiv (po no pe : List ℕ) :
    (Fin po.sum ⊕ Fin no.sum) ⊕ Fin pe.sum ≃ Fin (L40MS.rk po no pe) :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv

private def poCell (p n e : List ℕ) (k : Fin p.length) (i : Fin (p.get k)) :=
  rowEquiv p n e (.inl (.inl (listCell p k i)))

private def noCell (p n e : List ℕ) (k : Fin n.length) (i : Fin (n.get k)) :=
  rowEquiv p n e (.inl (.inr (listCell n k i)))

private def peCell (p n e : List ℕ) (k : Fin e.length) (i : Fin (e.get k)) :=
  rowEquiv p n e (.inr (listCell e k i))

private theorem every_row_cell (p n e : List ℕ) (j : Fin (L40MS.rk p n e)) :
    (∃ k i, j = poCell p n e k i) ∨
      (∃ k i, j = noCell p n e k i) ∨ (∃ k i, j = peCell p n e k i) := by
  obtain ⟨x,rfl⟩ := (rowEquiv p n e).surjective j
  rcases x with (x|x)|x
  · obtain ⟨k,i,rfl⟩ := listCell_cover p x
    exact Or.inl ⟨k,i,rfl⟩
  · obtain ⟨k,i,rfl⟩ := listCell_cover n x
    exact Or.inr (Or.inl ⟨k,i,rfl⟩)
  · obtain ⟨k,i,rfl⟩ := listCell_cover e x
    exact Or.inr (Or.inr ⟨k,i,rfl⟩)

private theorem poCell_val (p n e : List ℕ) (k : Fin p.length) (i : Fin (p.get k)) :
    (poCell p n e k i).val = (p.take k.val).sum + i.val := by
  exact listCell_val p k i

private theorem noCell_val (p n e : List ℕ) (k : Fin n.length) (i : Fin (n.get k)) :
    (noCell p n e k i).val = p.sum + (n.take k.val).sum + i.val := by
  change p.sum + (listCell n k i).val = _
  rw [listCell_val, Nat.add_assoc]

private theorem peCell_val (p n e : List ℕ) (k : Fin e.length) (i : Fin (e.get k)) :
    (peCell p n e k i).val = p.sum + n.sum + (e.take k.val).sum + i.val := by
  change (p.sum + n.sum) + (listCell e k i).val = _
  rw [listCell_val, Nat.add_assoc (p.sum + n.sum)]

private theorem perm_poCell (p n e : List ℕ) (k : Fin p.length) (i : Fin (p.get k)) :
    stdPerm p n e (poCell p n e k i) = poCell p n e k (finRotate _ i) := by
  have blocks : rowLens p n e = p.take k.val ++ p.get k :: (p.drop (k.val+1) ++ n ++ e) := by
    simpa only [rowLens, List.append_assoc, List.cons_append] using
      congrArg (fun P => P ++ n ++ e) (split_at_block p k)
  exact Fin.ext ((stdPerm_coord blocks i _ (poCell_val ..)).trans (poCell_val ..).symm)

private theorem perm_noCell (p n e : List ℕ) (k : Fin n.length) (i : Fin (n.get k)) :
    stdPerm p n e (noCell p n e k i) = noCell p n e k (finRotate _ i) := by
  have blocks : rowLens p n e = (p ++ n.take k.val) ++ n.get k :: (n.drop (k.val+1) ++ e) := by
    simpa only [rowLens, List.append_assoc, List.cons_append] using
      congrArg (fun N => p ++ N ++ e) (split_at_block n k)
  apply Fin.ext
  rw [noCell_val]
  simpa only [List.sum_append] using stdPerm_coord blocks i (noCell p n e k i)
    (by simp [List.sum_append,noCell_val])

private theorem perm_peCell (p n e : List ℕ) (k : Fin e.length) (i : Fin (e.get k)) :
    stdPerm p n e (peCell p n e k i) = peCell p n e k (finRotate _ i) := by
  have blocks : rowLens p n e = (p ++ n ++ e.take k.val) ++ e.get k :: e.drop (k.val+1) := by
    unfold rowLens
    conv_lhs => rw [split_at_block e k]
    simp [List.append_assoc]
  apply Fin.ext
  rw [peCell_val]
  simpa only [List.sum_append] using stdPerm_coord blocks i (peCell p n e k i)
    (by simp [List.sum_append,peCell_val,Nat.add_assoc])

private theorem sign_iff_noCell {p n e : List ℕ} (row : L40MS.IsMSRow p n e)
    (j : Fin (L40MS.rk p n e)) :
    stdSign p n e j = true ↔ ∃ k i, j = noCell p n e k i ∧ i.val = 0 := by
  simp only [stdSign, decide_eq_true_eq]
  constructor
  · rintro ⟨k,hk⟩
    have ho := row.2.1 (n.get k) (List.get_mem ..)
    let i : Fin (n.get k) := ⟨0,by omega⟩
    exact ⟨k,i,Fin.ext (by rw [noCell_val,hk]; exact (Nat.add_zero _).symm),rfl⟩
  · rintro ⟨k,i,rfl,hi⟩
    exact ⟨k,by simp [noCell_val,hi]⟩

private theorem sign_poCell {p n e : List ℕ} (row : L40MS.IsMSRow p n e)
    (k : Fin p.length) (i : Fin (p.get k)) : stdSign p n e (poCell p n e k i) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨k',i',eq,_⟩ := (sign_iff_noCell row _).mp h
  have bad := (rowEquiv p n e).injective eq
  simp at bad

private theorem sign_peCell {p n e : List ℕ} (row : L40MS.IsMSRow p n e)
    (k : Fin e.length) (i : Fin (e.get k)) : stdSign p n e (peCell p n e k i) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨k',i',eq,_⟩ := (sign_iff_noCell row _).mp h
  have bad := (rowEquiv p n e).injective eq
  simp at bad

private theorem sign_noCell {p n e : List ℕ} (row : L40MS.IsMSRow p n e)
    (k : Fin n.length) (i : Fin (n.get k)) :
    stdSign p n e (noCell p n e k i) = decide (i.val = 0) := by
  apply Bool.eq_iff_iff.mpr
  rw [sign_iff_noCell row,decide_eq_true_eq]
  constructor
  · rintro ⟨k',i',eq,h⟩
    have heq := Sum.inr.inj (Sum.inl.inj ((rowEquiv p n e).injective eq))
    exact (listCell_unique n heq).2.trans h
  · exact fun h => ⟨k,i,rfl,h⟩

private noncomputable def cellEquiv (L : List ℕ) :
    (Σ k : Fin L.length, Fin (L.get k)) ≃ Fin L.sum :=
  Equiv.ofBijective (fun q => listCell L q.1 q.2) (by
    constructor
    · rintro ⟨k,i⟩ ⟨k',j⟩ h
      obtain ⟨rfl,hj⟩ := listCell_unique L h
      cases Fin.ext hj
      rfl
    · intro x
      obtain ⟨k,i,h⟩ := listCell_cover L x
      exact ⟨⟨k,i⟩,h⟩)

private noncomputable def joinList (L : List ℕ) (v : (k : Fin L.length) → Fin (L.get k) → ℤ)
    (i : Fin L.sum) : ℤ :=
  let q := (cellEquiv L).symm i
  v q.1 q.2

private theorem joinList_cell (L : List ℕ) (v : (k : Fin L.length) → Fin (L.get k) → ℤ)
    (k : Fin L.length) (i : Fin (L.get k)) : joinList L v (listCell L k i) = v k i := by
  change (fun q : Σ k : Fin L.length, Fin (L.get k) => v q.1 q.2)
    ((cellEquiv L).symm ((cellEquiv L) ⟨k,i⟩)) = _
  rw [Equiv.symm_apply_apply]

private noncomputable def joinRow (p n e : List ℕ)
    (P : (k : Fin p.length) → Fin (p.get k) → ℤ)
    (N : (k : Fin n.length) → Fin (n.get k) → ℤ)
    (E : (k : Fin e.length) → Fin (e.get k) → ℤ) : Vec (L40MS.rk p n e) :=
  fun j => Sum.elim (Sum.elim (joinList p P) (joinList n N)) (joinList e E) ((rowEquiv p n e).symm j)

private theorem joinRow_po (p n e : List ℕ) (P N E) (k i) :
    joinRow p n e P N E (poCell p n e k i) = P k i := by simp [joinRow,poCell,joinList_cell]
private theorem joinRow_no (p n e : List ℕ) (P N E) (k i) :
    joinRow p n e P N E (noCell p n e k i) = N k i := by simp [joinRow,noCell,joinList_cell]
private theorem joinRow_pe (p n e : List ℕ) (P N E) (k i) :
    joinRow p n e P N E (peCell p n e k i) = E k i := by simp [joinRow,peCell,joinList_cell]

private def blockLaw {m : ℕ} (neg anti : Bool) (X : Fin m → ℤ) : Prop :=
  ∀ i, X (finRotate m i) =
    (if neg = true ∧ (finRotate m i).val = 0 then -1 else 1) * phase anti 1 * X i

private theorem rotate_inside {m : ℕ} (i : Fin m) : finRotate (m+1) i.castSucc = i.succ := by
  first
  | exact finRotate_of_lt (by omega)
  | exact finRotate_of_lt _ (by omega)
  | apply Fin.ext
    simp [finRotate_apply, Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt (show 1 < m+1 by omega),
      Nat.mod_eq_of_lt (show i.val+1 < m+1 by omega)]

private theorem blockLaw_succ {m : ℕ} (neg anti : Bool) (X : Fin (m+1) → ℤ) :
    blockLaw neg anti X ↔ cycleLaw neg anti X := by
  have wrap : finRotate (m+1) (Fin.last m) = 0 := by simp
  constructor
  · intro h
    constructor
    · intro i
      simpa [rotate_inside] using h i.castSucc
    · simpa [wrap,phase] using h (Fin.last m)
  · rintro ⟨inside,last⟩ i
    induction i using Fin.lastCases with
    | last => simpa [wrap,phase] using last
    | cast i => simpa [rotate_inside] using inside i

private theorem blockLaw_description {m : ℕ} (hm : 0 < m) (neg anti : Bool) (X : Fin m → ℤ) :
    blockLaw neg anti X ↔
      (∀ i, X i = phase anti i.val * X ⟨0,hm⟩) ∧
        (X ⟨0,hm⟩ = 0 ∨ neg = (anti && decide (m % 2 = 1))) := by
  cases m with
  | zero => omega
  | succ m => exact (blockLaw_succ ..).trans (cycleLaw_iff ..)

private theorem signed_eigen_test {n : ℕ} (w : SPerm n) (anti : Bool) (X : Vec n) :
    spAct w X = phase anti 1 • X ↔
      ∀ i, X (w.1 i) = (if w.2 (w.1 i) then -1 else 1) * phase anti 1 * X i := by
  constructor
  · intro h i
    have hi := congrFun h (w.1 i)
    simp only [spAct,Equiv.symm_apply_apply,Pi.smul_apply,zsmul_eq_mul] at hi
    cases anti <;> cases s : w.2 (w.1 i) <;> simp [s,phase] at hi ⊢ <;> omega
  · intro h
    funext j
    obtain ⟨i,rfl⟩ := w.1.surjective j
    have hi := h i
    simp only [spAct,Equiv.symm_apply_apply,Pi.smul_apply,zsmul_eq_mul]
    cases anti <;> cases s : w.2 (w.1 i) <;> simp [s,phase] at hi ⊢ <;> omega

private theorem row_eigen_iff {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (anti : Bool)
    (X : Vec (L40MS.rk p n e)) :
    spAct (stdRep p n e) X = phase anti 1 • X ↔
      (∀ k, blockLaw false anti (fun i => X (poCell p n e k i))) ∧
      (∀ k, blockLaw true anti (fun i => X (noCell p n e k i))) ∧
      (∀ k, blockLaw false anti (fun i => X (peCell p n e k i))) := by
  rw [signed_eigen_test]
  simp only [stdRep,blockLaw]
  constructor
  · intro h
    exact ⟨fun k i => by simpa [perm_poCell,sign_poCell row] using h (poCell p n e k i),
      fun k i => by simpa [perm_noCell,sign_noCell row] using h (noCell p n e k i),
      fun k i => by simpa [perm_peCell,sign_peCell row] using h (peCell p n e k i)⟩
  · rintro ⟨hp,hn,he⟩ j
    rcases every_row_cell p n e j with ⟨k,i,rfl⟩ | ⟨k,i,rfl⟩ | ⟨k,i,rfl⟩
    · simpa [perm_poCell,sign_poCell row] using hp k i
    · simpa [perm_noCell,sign_noCell row] using hn k i
    · simpa [perm_peCell,sign_peCell row] using he k i

private def digit : Option Bool → ℤ
  | none => 0
  | some false => -1
  | some true => 1

private def readDigit (x : ℤ) : Option Bool :=
  if x = 1 then some true else if x = -1 then some false else none

private theorem read_digit (d : Option Bool) : readDigit (digit d) = d := by
  rcases d with _|(_|_) <;> decide +revert

private theorem digit_read {x : ℤ} (h : x = 0 ∨ x = 1 ∨ x = -1) : digit (readDigit x) = x := by
  rcases h with rfl|rfl|rfl <;> decide

def Signed {m : ℕ} (X : Vec m) : Prop := ∀ j, X j = 0 ∨ X j = 1 ∨ X j = -1

noncomputable def stableVector (p n e : List ℕ) (P : Fin p.length → Option Bool)
    (E : Fin e.length → Option Bool) : Vec (L40MS.rk p n e) :=
  joinRow p n e (fun k _ => digit (P k)) (fun _ _ => 0) (fun k _ => digit (E k))

noncomputable def antiVector (p n e : List ℕ) (N : Fin n.length → Option Bool)
    (E : Fin e.length → Option Bool) : Vec (L40MS.rk p n e) :=
  joinRow p n e (fun _ _ => 0) (fun k i => phase true i.val * digit (N k))
    (fun k i => phase true i.val * digit (E k))

private theorem digit_signed (d : Option Bool) : digit d = 0 ∨ digit d = 1 ∨ digit d = -1 := by
  rcases d with _|(_|_) <;> decide

private theorem phase_signed (a : Bool) (i : ℕ) (d : Option Bool) :
    phase a i * digit d = 0 ∨ phase a i * digit d = 1 ∨ phase a i * digit d = -1 := by
  unfold phase
  rcases digit_signed d with h|h|h <;> split <;> simp [h]

private theorem stableVector_signed (p n e : List ℕ) (P E) :
    Signed (stableVector p n e P E) := by
  intro j
  rcases every_row_cell p n e j with ⟨k,i,rfl⟩ | ⟨k,i,rfl⟩ | ⟨k,i,rfl⟩
  · simpa only [stableVector,joinRow_po] using digit_signed (P k)
  · simp [stableVector,joinRow_no]
  · simpa only [stableVector,joinRow_pe] using digit_signed (E k)

private theorem antiVector_signed (p n e : List ℕ) (N E) :
    Signed (antiVector p n e N E) := by
  intro j
  rcases every_row_cell p n e j with ⟨k,i,rfl⟩ | ⟨k,i,rfl⟩ | ⟨k,i,rfl⟩
  · simp [antiVector,joinRow_po]
  · simpa only [antiVector,joinRow_no] using phase_signed true i.val (N k)
  · simpa only [antiVector,joinRow_pe] using phase_signed true i.val (E k)

private theorem block_const {m : ℕ} (hm : 0 < m) (neg : Bool) (x : ℤ) (ok : x = 0 ∨ neg = false) :
    blockLaw neg false (fun _ : Fin m => x) := by
  apply (blockLaw_description hm ..).mpr
  simpa [phase] using ok

private theorem block_alternate {m : ℕ} (hm : 0 < m) (neg : Bool) (x : ℤ)
    (ok : x = 0 ∨ neg = decide (m % 2 = 1)) :
    blockLaw neg true (fun i : Fin m => phase true i.val * x) := by
  apply (blockLaw_description hm ..).mpr
  simpa [phase] using ok

theorem stableVector_fixed {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (P E) :
    spAct (stdRep p n e) (stableVector p n e P E) = stableVector p n e P E := by
  have law := row_eigen_iff row false (stableVector p n e P E)
  simp only [phase, Bool.false_eq_true, false_and, if_false, one_smul] at law
  apply law.mpr
  simp only [stableVector,joinRow_po,joinRow_no,joinRow_pe]
  refine ⟨fun k => block_const ?_ _ _ (Or.inr rfl), fun k => block_const ?_ _ _ (Or.inl rfl),
    fun k => block_const (row.2.2.1 _ (List.get_mem ..)).2 _ _ (Or.inr rfl)⟩
  · have := row.1 _ (List.get_mem p k); omega
  · have := row.2.1 _ (List.get_mem n k); omega

theorem antiVector_negated {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (N E) :
    spAct (stdRep p n e) (antiVector p n e N E) = -antiVector p n e N E := by
  have law := row_eigen_iff row true (antiVector p n e N E)
  have he : phase true 1 = -1 := rfl
  rw [he, neg_one_smul] at law
  apply law.mpr
  simp only [antiVector,joinRow_po,joinRow_no,joinRow_pe]
  constructor
  · intro k i
    simp
  constructor
  · intro k
    have ho := row.2.1 _ (List.get_mem n k)
    exact block_alternate (m := n.get k) (by omega) _ _ (Or.inr (by rw [ho] <;> decide))
  · intro k
    obtain ⟨he,hp⟩ := row.2.2.1 _ (List.get_mem e k)
    exact block_alternate (m := e.get k) hp _ _ (Or.inr (by rw [he] <;> decide))

private theorem po_pos {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (k : Fin p.length) :
    0 < p.get k := by have := row.1 _ (List.get_mem p k); omega
private theorem no_pos {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (k : Fin n.length) :
    0 < n.get k := by have := row.2.1 _ (List.get_mem n k); omega
private theorem pe_pos {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (k : Fin e.length) :
    0 < e.get k := (row.2.2.1 _ (List.get_mem e k)).2

private def poHead {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (k : Fin p.length) :=
  poCell p n e k ⟨0,po_pos row k⟩
private def noHead {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (k : Fin n.length) :=
  noCell p n e k ⟨0,no_pos row k⟩
private def peHead {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (k : Fin e.length) :=
  peCell p n e k ⟨0,pe_pos row k⟩

theorem stable_dictionary {p n e : List ℕ} (row : L40MS.IsMSRow p n e)
    (X : Vec (L40MS.rk p n e)) :
    Signed X ∧ spAct (stdRep p n e) X = X ↔
      ∃! d : (Fin p.length → Option Bool) × (Fin e.length → Option Bool),
        stableVector p n e d.1 d.2 = X := by
  constructor
  · rintro ⟨hs,hx⟩
    have law := (row_eigen_iff row false X).mp (by simpa [phase] using hx)
    let P k := readDigit (X (poHead row k))
    let E k := readDigit (X (peHead row k))
    refine ⟨⟨P,E⟩,?_,?_⟩
    · funext j
      rcases every_row_cell p n e j with ⟨k,i,rfl⟩ | ⟨k,i,rfl⟩ | ⟨k,i,rfl⟩
      · have hh := ((blockLaw_description (po_pos row k) ..).mp (law.1 k)).1 i
        simpa [stableVector,joinRow_po,P,poHead,digit_read (hs _),phase] using hh.symm
      · obtain ⟨v,hv⟩ := (blockLaw_description (no_pos row k) ..).mp (law.2.1 k)
        simp only [Bool.false_and,Bool.true_eq_false,or_false] at hv
        simpa [stableVector,joinRow_no,hv,phase] using (v i).symm
      · have hh := ((blockLaw_description (pe_pos row k) ..).mp (law.2.2 k)).1 i
        simpa [stableVector,joinRow_pe,E,peHead,digit_read (hs _),phase] using hh.symm
    · rintro ⟨P',E'⟩ heq
      apply Prod.ext
      · funext k
        have h := congrArg readDigit (congrFun heq (poHead row k))
        simpa [P,poHead,stableVector,joinRow_po,read_digit] using h
      · funext k
        have h := congrArg readDigit (congrFun heq (peHead row k))
        simpa [E,peHead,stableVector,joinRow_pe,read_digit] using h
  · rintro ⟨⟨P,E⟩,rfl,_⟩
    exact ⟨stableVector_signed p n e P E, stableVector_fixed row P E⟩

theorem anti_dictionary {p n e : List ℕ} (row : L40MS.IsMSRow p n e)
    (X : Vec (L40MS.rk p n e)) :
    Signed X ∧ spAct (stdRep p n e) X = -X ↔
      ∃! d : (Fin n.length → Option Bool) × (Fin e.length → Option Bool),
        antiVector p n e d.1 d.2 = X := by
  constructor
  · rintro ⟨hs,hx⟩
    have law := (row_eigen_iff row true X).mp (by simpa [phase] using hx)
    let N k := readDigit (X (noHead row k))
    let E k := readDigit (X (peHead row k))
    refine ⟨⟨N,E⟩,?_,?_⟩
    · funext j
      rcases every_row_cell p n e j with ⟨k,i,rfl⟩ | ⟨k,i,rfl⟩ | ⟨k,i,rfl⟩
      · obtain ⟨v,hv⟩ := (blockLaw_description (po_pos row k) ..).mp (law.1 k)
        have odd := row.1 _ (List.get_mem p k)
        have hz : X (poHead row k) = 0 := hv.resolve_right (by rw [odd] <;> decide)
        have h := v i
        change X (poCell p n e k i) = phase true i.val * X (poHead row k) at h
        simpa only [antiVector,joinRow_po,hz,mul_zero] using h.symm
      · have hh := ((blockLaw_description (no_pos row k) ..).mp (law.2.1 k)).1 i
        simpa [antiVector,joinRow_no,N,noHead,digit_read (hs _)] using hh.symm
      · have hh := ((blockLaw_description (pe_pos row k) ..).mp (law.2.2 k)).1 i
        simpa [antiVector,joinRow_pe,E,peHead,digit_read (hs _)] using hh.symm
    · rintro ⟨N',E'⟩ heq
      apply Prod.ext
      · funext k
        have h := congrArg readDigit (congrFun heq (noHead row k))
        simpa [N,noHead,antiVector,joinRow_no,phase,read_digit] using h
      · funext k
        have h := congrArg readDigit (congrFun heq (peHead row k))
        simpa [E,peHead,antiVector,joinRow_pe,phase,read_digit] using h
  · rintro ⟨⟨N,E⟩,rfl,_⟩
    exact ⟨antiVector_signed p n e N E, antiVector_negated row N E⟩

private theorem list_sum_cells (L : List ℕ) (f : Fin L.sum → ℕ) :
    (∑ i, f i) = ∑ k : Fin L.length, ∑ j : Fin (L.get k), f (listCell L k j) := by
  rw [← (cellEquiv L).sum_comp f, Fintype.sum_sigma]
  rfl

private theorem row_sum_cells (p n e : List ℕ) (f : Fin (L40MS.rk p n e) → ℕ) :
    (∑ j, f j) =
      (∑ k : Fin p.length, ∑ j : Fin (p.get k), f (poCell p n e k j)) +
      (∑ k : Fin n.length, ∑ j : Fin (n.get k), f (noCell p n e k j)) +
      (∑ k : Fin e.length, ∑ j : Fin (e.get k), f (peCell p n e k j)) := by
  rw [← (rowEquiv p n e).sum_comp f, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rw [list_sum_cells p, list_sum_cells n, list_sum_cells e] <;> rfl

def supportSize {m : ℕ} (X : Vec m) := (Finset.univ.filter fun j => X j ≠ 0).card

private theorem supportSize_sum {m : ℕ} (X : Vec m) :
    supportSize X = ∑ j, if X j ≠ 0 then 1 else 0 := by
  simp only [supportSize, Finset.sum_boole, Nat.cast_id]

private theorem digit_indicator (d : Option Bool) (m : ℕ) :
    (∑ _ : Fin m, if digit d ≠ 0 then 1 else 0 : ℕ) = (if d.isSome then m else 0) := by
  rcases d with _|(_|_) <;> simp [digit]

private theorem phase_digit_zero (a : Bool) (i : ℕ) (d : Option Bool) :
    phase a i * digit d = 0 ↔ digit d = 0 := by unfold phase; split <;> simp

theorem stable_size (p n e : List ℕ) (P E) :
    supportSize (stableVector p n e P E) = L40MS.lsize p P + L40MS.lsize e E := by
  rw [supportSize_sum, row_sum_cells]
  simp only [stableVector,joinRow_po,joinRow_no,joinRow_pe,digit_indicator,L40MS.lsize] <;> simp

theorem anti_size (p n e : List ℕ) (N E) :
    supportSize (antiVector p n e N E) = L40MS.lsize n N + L40MS.lsize e E := by
  rw [supportSize_sum, row_sum_cells]
  simp only [antiVector,joinRow_po,joinRow_no,joinRow_pe,ne_eq,phase_digit_zero,digit_indicator,L40MS.lsize] <;> simp

private theorem act_add {n : ℕ} (w : SPerm n) (X Y : Vec n) :
    spAct w (X+Y) = spAct w X + spAct w Y := by funext j; simp [spAct,mul_add]
theorem act_sub {n : ℕ} (w : SPerm n) (X Y : Vec n) :
    spAct w (X-Y) = spAct w X - spAct w Y := by funext j; simp [spAct,mul_sub]
private theorem act_signed {n : ℕ} (w : SPerm n) {X : Vec n} (hs : Signed X) :
    Signed (spAct w X) := by
  intro j
  rcases hs (w.1.symm j) with h|h|h <;> cases s : w.2 j <;> simp [spAct,s,h]

private def itemEntry (d : Option (Bool × Bool)) (i : ℕ) : ℤ :=
  if digit (d.map Prod.fst) = phase true i * digit (d.map Prod.snd) then digit (d.map Prod.fst) else 0

noncomputable def capVector (p n e : List ℕ) (I : Fin e.length → Option (Bool × Bool)) :
    Vec (L40MS.rk p n e) :=
  joinRow p n e (fun _ _ => 0) (fun _ _ => 0) (fun k i => itemEntry (I k) i.val)

private theorem cap_component (x y : ℤ) (h : x = 0 ∨ y = 0) :
    (if x+y=x-y then x+y else 0) = x := by split <;> omega

theorem cap_labels {p n e : List ℕ} (row : L40MS.IsMSRow p n e)
    (X : Vec (L40MS.rk p n e)) (hs : Signed X)
    (ht : spAct (stdRep p n e) (spAct (stdRep p n e) X) = X)
    (hd : ∀ i, X i = 0 ∨ spAct (stdRep p n e) X i = 0) :
    ∃ I, capVector p n e I = X := by
  let w := stdRep p n e
  let Y := spAct w X
  have sy : Signed Y := act_signed w hs
  have hd' (i) : X i = 0 ∨ Y i = 0 := hd i
  have splus : Signed (X+Y) := by
    intro j
    rcases hd' j with h|h
    · simpa [h] using sy j
    · simpa [h] using hs j
  have sminus : Signed (X-Y) := by
    intro j
    rcases hd' j with h|h
    · rcases sy j with h'|h'|h' <;> simp [h,h']
    · simpa [h] using hs j
  have hplus : spAct w (X+Y) = X+Y := by rw [act_add,show spAct w Y = X from ht,add_comm]
  have hminus : spAct w (X-Y) = -(X-Y) := by rw [act_sub,show spAct w Y = X from ht,neg_sub]
  obtain ⟨⟨P,E⟩,ha,_⟩ := (stable_dictionary row _).mp ⟨splus,hplus⟩
  obtain ⟨⟨N,H⟩,hb,_⟩ := (anti_dictionary row _).mp ⟨sminus,hminus⟩
  have recover (j) :
      (if stableVector p n e P E j = antiVector p n e N H j then stableVector p n e P E j else 0) = X j := by
    rw [ha,hb]
    exact cap_component _ _ (hd' j)
  have supp (k : Fin e.length) : (E k).isSome = (H k).isSome := by
    have he := congrFun ha (peHead row k)
    have hh := congrFun hb (peHead row k)
    simp only [stableVector,peHead,joinRow_pe,antiVector,Fin.val_mk] at he hh
    have hd0 := hd' (peHead row k)
    change digit (E k) = X (peHead row k) + Y (peHead row k) at he
    change phase true 0 * digit (H k) = X (peHead row k) - Y (peHead row k) at hh
    rcases hE : E k with _|(_|_) <;> rcases hH : H k with _|(_|_) <;>
      simp_all [digit,phase] <;> omega
  let I (k : Fin e.length) := (E k).bind (fun o => (H k).map (fun h => (o,h)))
  refine ⟨I,?_⟩
  funext j
  rcases every_row_cell p n e j with ⟨k,i,rfl⟩ | ⟨k,i,rfl⟩ | ⟨k,i,rfl⟩
  · have h := recover (poCell p n e k i)
    simp [stableVector,antiVector,joinRow_po] at h
    by_cases hx : digit (P k) = 0 <;> simpa [capVector,joinRow_po,hx] using h
  · have h := recover (noCell p n e k i)
    simpa [stableVector,antiVector,capVector,joinRow_no] using h
  · have h := recover (peCell p n e k i)
    have eq := supp k
    have projs : (I k).map Prod.fst = E k ∧ (I k).map Prod.snd = H k := by
      rcases hE : E k with _|o <;> rcases hH : H k with _|b <;>
        simp [I,hE,hH] at eq ⊢
    simpa only [stableVector,antiVector,capVector,joinRow_pe,itemEntry,projs.1,projs.2] using h

private noncomputable def capStable (p n e : List ℕ) (I : Fin e.length → Option (Bool × Bool)) :=
  stableVector p n e (fun _ => none) (fun k => (I k).map Prod.fst)
private noncomputable def capAnti (p n e : List ℕ) (I : Fin e.length → Option (Bool × Bool)) :=
  antiVector p n e (fun _ => none) (fun k => (I k).map Prod.snd)

private theorem item_twice (d : Option (Bool × Bool)) (i : ℕ) :
    2 * itemEntry d i = digit (d.map Prod.fst) + phase true i * digit (d.map Prod.snd) := by
  rcases d with _|⟨(_|_),(_|_)⟩ <;> by_cases h : i%2=1 <;> simp [itemEntry,phase,digit,h]

private theorem cap_twice (p n e : List ℕ) (I : Fin e.length → Option (Bool × Bool)) :
    (2 : ℤ) • capVector p n e I = capStable p n e I + capAnti p n e I := by
  funext j
  rcases every_row_cell p n e j with ⟨k,i,rfl⟩ | ⟨k,i,rfl⟩ | ⟨k,i,rfl⟩ <;>
    simp [capVector,capStable,capAnti,stableVector,antiVector,joinRow_po,joinRow_no,joinRow_pe,digit,item_twice]

private theorem act_scale {n : ℕ} (w : SPerm n) (c : ℤ) (X : Vec n) :
    spAct w (c • X) = c • spAct w X := by funext j; simp [spAct,mul_left_comm]

private theorem cap_fixed_proj {p n e : List ℕ} (row : L40MS.IsMSRow p n e)
    (I : Fin e.length → Option (Bool × Bool)) :
    let X := capVector p n e I
    let Y := spAct (stdRep p n e) X
    X + Y = capStable p n e I ∧ X - Y = capAnti p n e I ∧ spAct (stdRep p n e) Y = X := by
  let X := capVector p n e I
  let w := stdRep p n e
  let A := capStable p n e I
  let B := capAnti p n e I
  have H : (2 : ℤ) • X = A+B := cap_twice p n e I
  have st : spAct w A = A := stableVector_fixed row ..
  have an : spAct w B = -B := antiVector_negated row ..
  have H' := congrArg (spAct w) H
  rw [act_scale,act_add,st,an] at H'
  have H'' := congrArg (spAct w) H'
  have negB : spAct w (-B) = B := by
    funext j
    have eq := congrFun an j
    change _ * -B _ = B j
    rw [mul_neg]
    change -spAct w B j = _
    simp [eq]
  rw [act_scale,act_add,st,negB] at H''
  have twice (Z : Vec (L40MS.rk p n e)) : (2:ℤ) • Z = Z + Z := by
    change ((1:ℤ) + 1) • Z = Z + Z
    rw [add_smul,one_smul]
  have pair (j : Fin (L40MS.rk p n e)) :
      X j + X j = A j + B j ∧ spAct w X j + spAct w X j = A j + -B j :=
    ⟨congrFun ((twice X).symm.trans H) j, congrFun ((twice _).symm.trans H') j⟩
  change X + spAct w X = A ∧ X - spAct w X = B ∧ spAct w (spAct w X) = X
  constructor
  · funext j
    obtain ⟨h,h'⟩ := pair j
    change X j + spAct w X j = A j
    omega
  constructor
  · funext j
    obtain ⟨h,h'⟩ := pair j
    change X j - spAct w X j = B j
    omega
  · funext j
    have eq := congrFun (H''.trans H.symm) j
    simpa [Pi.smul_apply] using eq

private theorem cap_signed (p n e : List ℕ) (I : Fin e.length → Option (Bool × Bool)) :
    Signed (capVector p n e I) := by
  intro j
  rcases every_row_cell p n e j with ⟨k,i,rfl⟩ | ⟨k,i,rfl⟩ | ⟨k,i,rfl⟩
  · simp [capVector,joinRow_po]
  · simp [capVector,joinRow_no]
  · simp only [capVector,joinRow_pe,itemEntry]
    split
    · exact digit_signed _
    · simp

private theorem cap_disjoint {p n e : List ℕ} (row : L40MS.IsMSRow p n e)
    (I : Fin e.length → Option (Bool × Bool)) (j : Fin (L40MS.rk p n e)) :
    capVector p n e I j = 0 ∨ spAct (stdRep p n e) (capVector p n e I) j = 0 := by
  have h := cap_fixed_proj row I
  have hab : capStable p n e I j = capAnti p n e I j ∨ capStable p n e I j = -capAnti p n e I j := by
    rcases every_row_cell p n e j with ⟨k,i,rfl⟩ | ⟨k,i,rfl⟩ | ⟨k,i,rfl⟩
    · simp [capStable,capAnti,stableVector,antiVector,joinRow_po,digit]
    · simp [capStable,capAnti,stableVector,antiVector,joinRow_no,digit]
    · rcases eq : I k with _|⟨(_|_),(_|_)⟩ <;> by_cases odd : i.val%2=1 <;>
        simp [capStable,capAnti,stableVector,antiVector,joinRow_pe,digit,phase,eq,odd]
  rw [← h.1, ← h.2.1] at hab
  simp only [Pi.add_apply,Pi.sub_apply] at hab
  omega

private theorem supportSize_act {n : ℕ} (w : SPerm n) (X : Vec n) :
    supportSize (spAct w X) = supportSize X := by
  have eq : (Finset.univ.filter fun j => spAct w X j ≠ 0) =
      (Finset.univ.filter fun i => X i ≠ 0).map w.1.toEmbedding := by
    ext j; cases h : w.2 j <;> simp [spAct,h,Finset.mem_map_equiv]
  unfold supportSize
  rw [eq,Finset.card_map]

theorem cap_size {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (I : Fin e.length → Option (Bool × Bool)) :
    2 * supportSize (capVector p n e I) = L40MSQ.capU e I := by
  let X := capVector p n e I
  let Y := spAct (stdRep p n e) X
  have eq1 : supportSize (X+Y) = supportSize X + supportSize Y := by
    rw [supportSize_sum, supportSize_sum X, supportSize_sum Y, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have dis : X j = 0 ∨ Y j = 0 := cap_disjoint row I j
    rcases dis with h|h <;> simp [h]
  have eq2 : supportSize (X+Y) = L40MSQ.capU e I := by
    rw [show X+Y = capStable p n e I from (cap_fixed_proj row I).1,capStable,stable_size]
    simp [L40MS.lsize,L40MSQ.capU]
  rw [show supportSize Y = supportSize X from supportSize_act ..] at eq1
  change 2*supportSize X = _
  omega

private theorem cap_injective {p n e : List ℕ} (row : L40MS.IsMSRow p n e) :
    Function.Injective (capVector p n e) := by
  intro I J eq
  have a := (cap_fixed_proj row I).1.symm
  have b := (cap_fixed_proj row I).2.1.symm
  rw [eq,(cap_fixed_proj row J).1] at a
  rw [eq,(cap_fixed_proj row J).2.1] at b
  funext k
  have o := congrArg readDigit (congrFun a (peHead row k))
  have h := congrArg readDigit (congrFun b (peHead row k))
  simp [capStable,capAnti,peHead,stableVector,antiVector,joinRow_pe,phase,read_digit] at o h
  cases ei : I k <;> cases ej : J k <;> simp_all [Prod.ext_iff]

theorem mem_atoms_iff {n : ℕ} {F : Fold} {w : SPerm n} {a : AtomC n} :
    a ∈ atomsC n F w ↔ a.val ∈ gAtoms n F w := by
  classical
  constructor
  · intro h
    obtain ⟨s,hs,eq⟩ := Finset.mem_map.mp h
    have he : s = a.val := congrArg AtomC.val eq
    simpa only [← he] using hs
  · intro h
    exact Finset.mem_map.mpr ⟨a.val,h,by cases a; rfl⟩

theorem mem_Kc_iff {n : ℕ} {F : Fold} {w : SPerm n} {A : Finset (AtomC n)} :
    A ∈ Kc n F w ↔ A ⊆ atomsC n F w ∧ A.biUnion AtomC.val ∈ cpfC n := by
  classical
  exact Finset.mem_filter.trans (and_congr_left fun _ => Finset.mem_powerset)

theorem singleton_Kc_iff {n : ℕ} {F : Fold} {w : SPerm n} (s : Finset (Vec n × Vec n)) :
    {AtomC.mk s} ∈ Kc n F w ↔ s ∈ gAtoms n F w := by
  classical
  rw [mem_Kc_iff, Finset.singleton_subset_iff, mem_atoms_iff, Finset.singleton_biUnion]
  exact ⟨And.left, fun h => ⟨h, (Finset.mem_filter.mp h).1⟩⟩

theorem atom_iff_one_orbit (hb : BIJ) (hp : POLYS) (ht : TRANSDIM)
    {n : ℕ} (hn : 4 ≤ n) (F : Fold) (w : SPerm n) (hw : IsEven w)
    {f : Finset PE} (hf : f ⊆ polyElems n) (hc : IsCompat n f)
    (u : SPerm n) (hu : IsEven u) (hfix : gImg n F w (sigma n f u) = sigma n f u) :
    sigma n f u ∈ gAtoms n F w ↔ (fOrbits n F f).card = 1 := by
  classical
  obtain ⟨_, A, ha, hU, hcard, uniq⟩ :=
    (ht hb hp n hn F w hw).2.2.2.2 f hf hc u hu hfix
  constructor
  · intro h
    have eq := uniq {AtomC.mk (sigma n f u)} ((singleton_Kc_iff _).mpr h) (by simp)
    rw [← hcard, ← eq, Finset.card_singleton]
  · intro h
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (hcard.trans h)
    have ha' := (mem_Kc_iff.mp ha).1 (Finset.mem_singleton_self a)
    simp only [Finset.singleton_biUnion] at hU
    rw [← hU]
    exact mem_atoms_iff.mp ha'

theorem orbit_card_one_iff {n : ℕ} {F : Fold} {f : Finset PE}
    (closed : ∀ E ∈ f, Ref n F E ∈ f)
    (invol : ∀ E ∈ f, Ref n F (Ref n F E) = E) :
    (fOrbits n F f).card = 1 ↔ ∃ E ∈ f, f = {E, Ref n F E} := by
  classical
  constructor
  · intro h
    obtain ⟨o, ho⟩ := Finset.card_eq_one.mp h
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp (show o ∈ fOrbits n F f by simp [ho])
    refine ⟨E, hE, Finset.Subset.antisymm ?_ ?_⟩
    · intro x hx
      have horb : ({x, Ref n F x} : Finset PE) ∈ fOrbits n F f := Finset.mem_image_of_mem _ hx
      rw [ho, Finset.mem_singleton] at horb
      rw [← horb]
      exact Finset.mem_insert_self ..
    · simpa [Finset.insert_subset_iff, hE] using closed E hE
  · rintro ⟨E,hE,he⟩
    have hi := invol E hE
    rw [fOrbits, he]
    simp [hi, Finset.pair_comm]

theorem atom_presentation (hb : BIJ) (hp : POLYS) (ht : TRANSDIM)
    {n : ℕ} (hn : 4 ≤ n) (F : Fold) (w : SPerm n) (hw : IsEven w) (a : AtomC n) :
    a ∈ atomsC n F w ↔ ∃ (E : PE) (u : SPerm n),
      let f : Finset PE := {E, Ref n F E}
      f ⊆ polyElems n ∧ IsCompat n f ∧ IsEven u ∧ transCond n F w f u ∧ a.val = sigma n f u := by
  classical
  have tr := ht hb hp n hn F w hw
  constructor
  · intro ha
    have hm := Finset.mem_filter.mp (mem_atoms_iff.mp ha)
    obtain ⟨f,hf,hc,u,hu,he⟩ := (tr.1 a.val).mp hm.1
    have fix := hm.2.2.1
    rw [he] at fix
    have ht₂ := (tr.2.2.1 f hf hc u hu).mp fix
    have hc₁ := (atom_iff_one_orbit hb hp ht hn F w hw hf hc u hu fix).mp (he ▸ mem_atoms_iff.mp ha)
    have cl (E) (hE : E ∈ f) : Ref n F E ∈ f := by
      rw [← ht₂.1]
      exact Finset.mem_image_of_mem _ hE
    obtain ⟨E,_,hE⟩ := (orbit_card_one_iff cl (tr.2.2.2.2 f hf hc u hu fix).1).mp hc₁
    exact ⟨E,u,hE ▸ hf,hE ▸ hc,hu,hE ▸ ht₂,hE ▸ he⟩
  · rintro ⟨E,u,hf,hc,hu,ht₂,he⟩
    let f : Finset PE := {E, Ref n F E}
    have fix := (tr.2.2.1 f hf hc u hu).mpr ht₂
    have cl (x) (hx : x ∈ f) : Ref n F x ∈ f := by
      change Ref n F x ∈ ({E, Ref n F E} : Finset PE)
      rw [← ht₂.1]
      exact Finset.mem_image_of_mem _ hx
    rw [mem_atoms_iff, he]
    exact (atom_iff_one_orbit hb hp ht hn F w hw hf hc u hu fix).mpr
      ((orbit_card_one_iff cl (tr.2.2.2.2 f hf hc u hu fix).1).mpr ⟨E,by simp [f],rfl⟩)

theorem orbit_pair_atom (hb : BIJ) (hp : POLYS) (ht : TRANSDIM)
    {n : ℕ} (hn : 4 ≤ n) (F : Fold) (w : SPerm n) (hw : IsEven w)
    (p : Vec n × Vec n) (order : gAct n F w (gAct n F w p) = p) :
    ({p,gAct n F w p} : Finset _) ∈ gAtoms n F w ↔ IsFace n {p,gAct n F w p} := by
  classical
  have cpf := (ht hb hp n hn F w hw).1
  constructor
  · intro h
    exact (cpf _).mp (Finset.mem_filter.mp h).1
  · intro h
    refine Finset.mem_filter.mpr ⟨(cpf _).mpr h,⟨p,by simp⟩,?_,?_⟩
    · simp [gImg,order,Finset.pair_comm]
    · rintro t _ hsub ⟨z,hz⟩ hfix
      have step (z) (hz : z ∈ t) : gAct n F w z ∈ t := by
        rw [← hfix]
        exact Finset.mem_image_of_mem _ hz
      have hp' : p ∈ t := by
        rcases Finset.mem_insert.mp (hsub hz) with eq | eq
        · exact eq ▸ hz
        · rw [Finset.mem_singleton] at eq
          subst z
          simpa [order] using step _ hz
      exact Finset.Subset.antisymm hsub (by simp [Finset.insert_subset_iff,hp',step _ hp'])

theorem g_vertex_orbit (hb : BIJ) (hp : POLYS) (ht : TRANSDIM)
    {n : ℕ} (hn : 4 ≤ n) (F : Fold) (w : SPerm n) (hw : IsEven w)
    (a : AtomC n) (ha : a ∈ atomsC n F w) (p : Vec n × Vec n) (hm : p ∈ a.val) :
    a.val = {p,gAct n F w p} ∧ gAct n F w (gAct n F w p) = p := by
  classical
  obtain ⟨E,u,hf,hc,hu,htr,he⟩ := (atom_presentation hb hp ht hn F w hw a).mp ha
  have hcard : a.val.card ≤ 2 := by
    rw [he]
    exact (Finset.card_image_le).trans (Finset.card_le_two)
  have hfix := (Finset.mem_filter.mp (mem_atoms_iff.mp ha)).2.2.1
  let g := gAct n F w
  have step (z) (hz : z ∈ a.val) : g z ∈ a.val := by
    rw [← hfix]
    exact Finset.mem_image_of_mem _ hz
  by_cases h : g p = p
  · have val := (Finset.mem_filter.mp (mem_atoms_iff.mp ha)).2.2.2
    have d1 := (ht hb hp n hn F w hw).2.2.2.1 a.val
      (⟨_,hf,hc,u,hu,he⟩ : IsFace n a.val) hfix {p}
    have fix := d1.mpr ⟨by simpa using hm,by simpa [g] using (show g p = p from h)⟩
    have cpf := (ht hb hp n hn F w hw).1
    change a.val = {p,g p} ∧ g (g p) = p
    simpa [h] using (val {p} ((cpf _).mpr fix.1) fix.2.1 (by simp) fix.2.2).symm
  · have sub : ({p,g p} : Finset _) ⊆ a.val := by simp [Finset.insert_subset_iff,hm,step _ hm]
    have eq : a.val = {p,g p} := (Finset.eq_of_subset_of_card_le sub
      (by simpa [Finset.card_insert_of_notMem,h,Ne.symm h] using hcard)).symm
    have H : p ∈ gImg n F w a.val := by simpa only [hfix] using hm
    obtain ⟨q,hq,hqp⟩ := Finset.mem_image.mp H
    rw [eq] at hq
    rcases Finset.mem_insert.mp hq with rfl|hq
    · exact (h hqp).elim
    · rw [Finset.mem_singleton] at hq
      subst q
      exact ⟨eq,hqp⟩

theorem face_subset {n : ℕ} {σ τ : Finset (Vec n × Vec n)} (h : IsFace n σ) (sub : τ ⊆ σ) :
    IsFace n τ := by
  classical
  obtain ⟨f,hf,hc,u,hu,rfl⟩ := h
  let p (E : PE) := (Theta n E, fvec n u E)
  let f' := f.filter fun E => p E ∈ τ
  have inc : f' ⊆ f := Finset.filter_subset _ _
  refine ⟨f', inc.trans hf, fun E hE F hF => hc E (inc hE) F (inc hF), u, hu, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp (sub hx)
    exact Finset.mem_image.mpr ⟨E,Finset.mem_filter.mpr ⟨hE,hx⟩,rfl⟩
  · intro hx
    obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hE).2

private theorem compatible_of_face (hb : BIJ) {n : ℕ} (hn : 4 ≤ n) {f : Finset PE}
    (hf : f ⊆ polyElems n) (y : PE → Vec n) (face : IsFace n (cfg n f y)) : IsCompat n f := by
  obtain ⟨t,ht,hc,u,_,he⟩ := face
  have sub : f ⊆ t := by
    intro E hE
    have hm : (Theta n E,y E) ∈ cfg n f y := Finset.mem_image_of_mem _ hE
    rw [he] at hm
    obtain ⟨F,hF,eq⟩ := Finset.mem_image.mp hm
    have e : F = E := (hb n hn).2.1 (ht hF) (hf hE) (congrArg Prod.fst eq)
    exact e ▸ hF
  exact fun E hE F hF => hc E (sub hE) F (sub hF)

theorem chord_cfg_flag (hb : BIJ) (hp : POLYS) (hz : FZD) {n : ℕ} (hn : 4 ≤ n)
    (f : Finset PE) (hf : f ⊆ polyElems n) (ch : ∀ E ∈ f, isChord E = true) (y : PE → Vec n) :
    IsFace n (cfg n f y) ↔ ∀ E ∈ f, ∀ G ∈ f, IsFace n (cfg n {E,G} y) := by
  classical
  have sub (E) (hE : E ∈ f) (G) (hG : G ∈ f) : ({E,G} : Finset PE) ⊆ f := by
    simp [Finset.insert_subset_iff,hE,hG]
  constructor
  · intro h E hE G hG
    exact face_subset h (Finset.image_subset_image (sub E hE G hG))
  · intro h
    have comp (E) (hE : E ∈ f) (G) (hG : G ∈ f) : IsCompat n {E,G} :=
      compatible_of_face hb hn ((sub E hE G hG).trans hf) y (h E hE G hG)
    have hc : IsCompat n f := fun E hE G hG => comp E hE G hG E (by simp) G (by simp)
    have loc (E) (hE : E ∈ f) (G) (hG : G ∈ f) := (unitProof_VECC hb hp hz n hn {E,G}
      ((sub E hE G hG).trans hf) (fun x hx => ch x (sub E hE G hG hx)) (comp E hE G hG) y).mp (h E hE G hG)
    exact (unitProof_VECC hb hp hz n hn f hf ch hc y).mpr
      ⟨fun E hE => (loc E hE E hE).1 E (by simp),
       fun E hE G hG => (loc E hE G hG).2 E (by simp) G (by simp)⟩

theorem row_rank_odd {p n e : List ℕ} (h : L40MS.IsMSRow p n e) :
    L40MS.rk p n e % 2 = 1 := by
  obtain ⟨po,no,pe,pa,nb,_⟩ := h
  have ho := BASEMSAux.sum_parity p 1 po
  have hn := BASEMSAux.sum_parity n 1 no
  have he := BASEMSAux.sum_parity e 0 (fun x hx => (pe x hx).1)
  simp only [if_false, one_ne_zero, if_true] at ho hn he
  unfold L40MS.rk
  omega

/-- Boundary positions modulo the antipodal identification. -/
private def boundaryPos (n : ℕ) (x : ℤ) : ℕ := (x % (n : ℤ)).toNat

private theorem boundaryPos_cast {n : ℕ} (hn : 4 ≤ n) (x : ℤ) :
    (boundaryPos n x : ℤ) = x % (n : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

private theorem boundaryPos_mod {n : ℕ} (hn : 4 ≤ n) (x : ℤ) :
    (boundaryPos n x : ℤ) ≡ x [ZMOD (n : ℤ)] := by
  change _ % _ = x % _
  rw [boundaryPos_cast hn, Int.emod_emod]

private theorem window_unique {n : ℕ} (hn : 4 ≤ n) (E : PE) (s : ℤ)
    (hs : (ppos E : ℤ) ≡ s [ZMOD (n : ℤ)])
    (lo : 3 ≤ 2*s + plen n E) (hi : 2*s + plen n E ≤ 2*(n : ℤ)+2) :
    wrep n E = s := by
  let k : ℤ := 2 - (((plen n E + 1)/2 : ℕ) : ℤ)
  change k + (((ppos E : ℤ) - k) % n) = s
  rw [show ((ppos E : ℤ) - k) % n = (s-k) % n from hs.sub_right k]
  dsimp [k]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

private def chordAt (n L : ℕ) (s : ℤ) := PE.P (boundaryPos n s) L

private theorem reflect_chordAt {n L : ℕ} (hn : 4 ≤ n) (s : ℤ) :
    Ref n .S (chordAt n L s) = chordAt n L (3-s-L) := by
  change PE.P _ _ = PE.P _ _
  congr 1
  apply congrArg Int.toNat
  exact ((Int.ModEq.refl (3 : ℤ)).sub (boundaryPos_mod hn s)).sub_right (L : ℤ)

private theorem chordAt_shift (n L : ℕ) (s : ℤ) :
    chordAt n L (s+n) = chordAt n L s := by simp [chordAt,boundaryPos]

private theorem chordAt_wrep {n L : ℕ} (hn : 4 ≤ n) (s : ℤ)
    (lo : 3 ≤ 2*s + L) (hi : 2*s + L ≤ 2*(n : ℤ)+2) :
    wrep n (chordAt n L s) = s :=
  window_unique hn _ _ (boundaryPos_mod hn s) lo hi

/-- In the representative window, zero is the F-axis and n is the T-axis. -/
private def chordMid (n v L : ℕ) := 2*wrep n (.P v L) + L - 3

private theorem chordAt_of_wrep {n v L : ℕ} (hn : 4 ≤ n) (hv : v < n) :
    chordAt n L (wrep n (.P v L)) = .P v L := by
  change PE.P _ _ = PE.P _ _
  congr 1
  unfold boundaryPos
  rw [DNM1Aux.rep_mod]
  change ((v : ℤ) % n).toNat = v
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

theorem reflected_window {n v L : ℕ} (hn : 4 ≤ n) (hv : v < n) :
    wrep n (Ref n .S (.P v L)) =
      3 - wrep n (.P v L) - L + (if chordMid n v L = 0 then 0 else (n : ℤ)) := by
  let s := wrep n (.P v L)
  have bounds := DNM1Aux.rep_bounds hn (.P v L)
  change 3 ≤ 2*s+L ∧ 2*s+L ≤ 2*(n : ℤ)+2 at bounds
  have he := chordAt_of_wrep (L := L) hn hv
  change chordAt n L s = _ at he
  change wrep n (Ref n .S (.P v L)) = 3-s-L+(if 2*s+L-3 = 0 then 0 else (n : ℤ))
  conv_lhs => rw [← he,reflect_chordAt hn]
  split
  · rw [add_zero]
    apply chordAt_wrep hn <;> omega
  · rw [← chordAt_shift n L (3-s-L)]
    apply chordAt_wrep hn <;> omega

theorem fixed_chord_iff {n v L : ℕ} (hn : 4 ≤ n) (hv : v < n) :
    Ref n .S (.P v L) = .P v L ↔ chordMid n v L = 0 ∨ chordMid n v L = n := by
  let s := wrep n (.P v L)
  have he := chordAt_of_wrep (L := L) hn hv
  have hr := reflected_window (L := L) hn hv
  change wrep n (Ref n .S (.P v L)) = 3-s-L+(if 2*s+L-3=0 then 0 else (n : ℤ)) at hr
  change _ ↔ 2*s+L-3=0 ∨ 2*s+L-3=n
  constructor
  · intro h
    rw [h] at hr
    change s = _ at hr
    split at hr <;> omega
  · intro h
    change chordAt n L s = _ at he
    rw [← he, reflect_chordAt hn]
    rcases h with h | h
    · rw [show 3-s-L = s by omega]
    · rw [← chordAt_shift n L (3-s-L), show 3-s-L+n = s by omega]

theorem chord_ref_sign {n v L : ℕ} (hn : 4 ≤ n) (hv : v < n) :
    eps n .S (.P v L) = (if chordMid n v L = 0 then 1 else -1) := by
  unfold eps
  rw [reflected_window hn hv]
  simp only [cen,plen]
  by_cases h : chordMid n v L = 0
  · simp [h] <;> exact Int.zero_emod _
  · simp only [h, if_false]
    have hm : (-(n : ℤ)) % (2*(n : ℤ)) = n := by
      calc
        _ = (-(n : ℤ)+2*n)%(2*(n : ℤ)) := by simp
        _ = n := by rw [show -(n : ℤ)+2*n = n by ring, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [show 3-wrep n (.P v L)-L-(3-wrep n (.P v L)-L+n) = -(n : ℤ) by ring]
    change (if (-(n : ℤ)) % (2*(n : ℤ)) = 0 then _ else _) = _
    rw [hm, if_neg (by omega)]

theorem chordMid_ref {n v L : ℕ} (hn : 4 ≤ n) (hv : v < n) :
    chordMid n (ppos (Ref n .S (.P v L))) L =
      if chordMid n v L = 0 then 0 else 2*(n : ℤ) - chordMid n v L := by
  have h := reflected_window (L := L) hn hv
  change 2 * wrep n (Ref n .S (.P v L)) + L - 3 = _
  rw [h]
  unfold chordMid
  split <;> omega

private theorem no_chord_cross {n v L w M : ℕ} {a b : ℤ}
    (ha : a ≡ v [ZMOD (n : ℤ)]) (hb : b ≡ w [ZMOD (n : ℤ)])
    (hp : polyCompat n (.P v L) (.P w M) = true) :
    cross n (a,a+L) (b,b+M) = false := by
  obtain ⟨A,hA,eA⟩ := DNM4AAux.raw_side (L := L) ha
  obtain ⟨B,hB,eB⟩ := DNM4AAux.raw_side (L := M) hb
  rw [DNM4AAux.cross_congr eA eB]
  simp only [polyCompat, List.all_eq_true, Bool.not_eq_true'] at hp
  exact hp _ hA _ hB

/-- A nonfixed compatible chord, in the half of the window nearest the
quarter, fits between both axes. Its doubled endpoints are mid ± L. -/
theorem cap_bounds {n v L : ℕ} (hn : 4 ≤ n) (hv : v < n)
    (hL : 2 ≤ L ∧ L ≤ n-1) (hF : 0 < chordMid n v L) (hT : chordMid n v L < n)
    (hp : polyCompat n (.P v L) (Ref n .S (.P v L)) = true) :
    1 ≤ chordMid n v L - L ∧ chordMid n v L + L ≤ n := by
  let s := wrep n (.P v L)
  let b := 3-s-L
  have hs : s ≡ v [ZMOD (n : ℤ)] := DNM1Aux.rep_mod n (.P v L)
  let w := ppos (Ref n .S (.P v L))
  have hc : b ≡ w [ZMOD (n : ℤ)] := by
    change 3-s-L ≡ (boundaryPos n (3-(v : ℤ)-L) : ℤ) [ZMOD (n : ℤ)]
    exact (((Int.ModEq.refl (3 : ℤ)).sub hs).sub_right (L : ℤ)).trans (boundaryPos_mod hn _).symm
  have hc' : b+n ≡ w [ZMOD (n : ℤ)] := by simpa [Int.ModEq] using hc
  change polyCompat n (.P v L) (.P w L) = true at hp
  have nc := no_chord_cross hs hc hp
  have nc' := no_chord_cross hs hc' hp
  change 0 < 2*s+L-3 at hF
  change 2*s+L-3 < n at hT
  change 1 ≤ 2*s+L-3-L ∧ 2*s+L-3+L ≤ n
  constructor
  · by_contra! bad
    have eq := DNM4AAux.partial_cross hn hL hL (a := s) (b := b)
      (Or.inr (by dsimp [b]; omega))
    rw [nc] at eq
    contradiction
  · by_contra! bad
    have eq := DNM4AAux.partial_cross hn hL hL (a := s) (b := b+n)
      (Or.inl (by dsimp [b]; omega))
    rw [nc'] at eq
    contradiction

private theorem singleton_L2 {n v L : ℕ} (hn : 4 ≤ n) (hL : 2 ≤ L ∧ L ≤ n-1)
    (y : PE → Vec n) : L2 n {PE.P v L} y := by
  intro E hE G hG s t
  obtain rfl := Finset.mem_singleton.mp hE
  obtain rfl := Finset.mem_singleton.mp hG
  have box := DNM4AAux.boxes (E := PE.P v L) (F := PE.P v L) hn hL hL s t
  constructor
  · intro inc
    have h := box.1.mp inc
    have eq : s = t := by
      cases s <;> cases t <;> simp [DNM4AAux.aligned,DNM4AAux.sideStart,DNM4AAux.off,
        DNM4AAux.offset,plen] at h ⊢ <;> omega
    subst t
    exact fun _ _ => rfl
  · intro dis i hi
    have h := box.2.1.mp dis
    cases s <;> cases t <;> simp [DNM4AAux.aligned,DNM4AAux.sideStart,DNM4AAux.off,
      DNM4AAux.offset,plen] at h <;> simp [lab] at hi ⊢ <;> omega

private theorem side_residue (n : ℕ) (E : PE) (s : Bool) :
    DNM4AAux.sideStart n E s ≡ ppos E [ZMOD (n : ℤ)] := by
  cases s <;> simpa [DNM4AAux.sideStart,Int.ModEq] using DNM1Aux.rep_mod n E

private theorem equal_length_no_inclusion {n v u L : ℕ} (hn : 4 ≤ n) (hv : v < n) (hu : u < n)
    (ne : v ≠ u) (hL : 2 ≤ L ∧ L ≤ n-1) (s t : Bool) :
    ¬ far n (.P u L) t ⊆ far n (.P v L) s := by
  intro h
  let E := PE.P v L
  let G := PE.P u L
  have hs := (DNM4AAux.boxes (E:=E) (F:=G) hn hL hL s t).1.mp h
  change _ ≤ _ ∧ _+(L:ℤ) ≤ _+(L:ℤ) at hs
  have eq : DNM4AAux.sideStart n E s = DNM4AAux.aligned n E G s t := by omega
  have left := side_residue n E s
  have right : DNM4AAux.aligned n E G s t ≡ u [ZMOD (n:ℤ)] := by
    simpa [DNM4AAux.aligned,Int.ModEq,G,ppos] using side_residue n G s
  have cong := (left.symm.trans (eq ▸ right) : (v:ℤ) ≡ u [ZMOD (n:ℤ)])
  change (v:ℤ)%n=(u:ℤ)%n at cong
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at cong
  omega

private theorem two_chord_L2 {n v u L : ℕ} (hn : 4 ≤ n) (hv : v<n) (hu : u<n) (ne : v ≠ u)
    (hL : 2 ≤ L ∧ L ≤ n-1) (y : PE → Vec n)
    (dis : ∀ i, y (.P v L) i = 0 ∨ y (.P u L) i = 0) : L2 n {.P v L,.P u L} y := by
  classical
  intro E hm G hg s t
  have different (a b : ℕ) (ha : a<n) (hb : b<n) (neq : a ≠ b)
      (dd : ∀ i, y (.P a L) i = 0 ∨ y (.P b L) i = 0) :
      (far n (.P b L) t ⊆ far n (.P a L) s → lsub (lab (y (.P b L)) t) (lab (y (.P a L)) s)) ∧
        (Disjoint (far n (.P b L) t) (far n (.P a L) s) → ldisj (lab (y (.P b L)) t) (lab (y (.P a L)) s)) := by
    refine ⟨fun h => (equal_length_no_inclusion hn ha hb neq hL s t h).elim,?_⟩
    intro _ i hi
    rcases dd i with h|h
    · have hz : lab (y (.P a L)) s i = 0 := by simp [lab,h]
      rw [hz]
      exact Ne.symm hi
    · exact (hi (by simp [lab,h])).elim
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm hg
  rcases hm with rfl|rfl <;> rcases hg with rfl|rfl
  · exact singleton_L2 (v := v) hn hL y _ (by simp) _ (by simp) s t
  · exact different _ _ hv hu ne dis
  · exact different _ _ hu hv ne.symm fun i => (dis i).symm
  · exact singleton_L2 (v := u) hn hL y _ (by simp) _ (by simp) s t

private theorem cross_gap {n L : ℕ} (a b : ℤ) (hL : 0<L) (hn : L<n)
    (lo : (L:ℤ) ≤ b-a) (hi : b-a+L ≤ 2*(n:ℤ)) :
    cross n (a,a+L) (b,b+L) = false := by
  have modL : (L:ℤ)%(2*(n:ℤ)) = L := Int.emod_eq_of_lt (by omega) (by omega)
  have modb : (b-a)%(2*(n:ℤ)) = b-a := Int.emod_eq_of_lt (by omega) (by omega)
  have modz : (b+L-a)%(2*(n:ℤ)) = if b+L-a=2*n then 0 else b+L-a := by
    split
    next h => rw [h,Int.emod_self]
    next h => exact Int.emod_eq_of_lt (by omega) (by omega)
  have form (a b : ℤ) : Int.emod a b = a%b := rfl
  simp only [cross,inArc,outArc,form,add_sub_cancel_left,modL,modb,modz]
  split_ifs <;> simp_all <;> omega

private theorem spaced_chords_compat {n v u L : ℕ} (hL : 0<L) (lo : v+L ≤ u) (hi : u+L ≤ v+n) :
    polyCompat n (.P v L) (.P u L) = true ∧ polyCompat n (.P u L) (.P v L) = true := by
  have Lsmall : L<n := by omega
  have C (a b : ℤ) (h : (L:ℤ) ≤ b-a ∧ b-a+L ≤ 2*(n:ℤ)) := cross_gap a b hL Lsmall h.1 h.2
  have C' (a b : ℤ) (h : (L:ℤ) ≤ b+2*n-a ∧ b+2*n-a+L ≤ 2*(n:ℤ)) :
      cross n (a,a+L) (b,b+L) = false := by
    have eq : b ≡ b+2*n [ZMOD 2*(n:ℤ)] := by simp [Int.ModEq]
    rw [DNM4AAux.cross_congr (L:=L) (M:=L) (Int.ModEq.refl a) eq]
    exact C _ _ h
  constructor
  · simp [polyCompat,chords,C (v:ℤ) u (by omega),C (v:ℤ) (u+n) (by omega),
      C' ((v:ℤ)+n) u (by omega), C ((v:ℤ)+n) (u+n) (by omega)]
  · simp [polyCompat,chords,C' (u:ℤ) v (by omega),C (u:ℤ) (v+n) (by omega),
      C' ((u:ℤ)+n) v (by omega),C' ((u:ℤ)+n) (v+n) (by omega)]

theorem two_chord_face (hb : BIJ) (hp : POLYS) (hz : FZD) {n v u L : ℕ}
    (hn : 4 ≤ n) (hv : v<n) (hu : u<n) (ne : v ≠ u) (hL : 2 ≤ L ∧ L ≤ n-1)
    (compat : IsCompat n {.P v L,.P u L}) (X Y : Vec n)
    (sx : Signed X) (sy : Signed Y) (cx : supportSize X = L-1) (cy : supportSize Y = L-1)
    (dis : ∀ i, X i=0 ∨ Y i=0) :
    IsFace n {(Theta n (.P v L),(2:ℤ) • X),(Theta n (.P u L),(2:ℤ) • Y)} := by
  let E := PE.P v L
  let G := PE.P u L
  have diff : G ≠ E := fun h => ne (congrArg ppos h).symm
  let y (D : PE) := if D=E then (2:ℤ) • X else (2:ℤ) • Y
  have sub : ({E,G} : Finset PE) ⊆ polyElems n :=
    Finset.insert_subset_iff.mpr ⟨DNM1Aux.p_mem.mpr ⟨hv,hL⟩,
      Finset.singleton_subset_iff.mpr (DNM1Aux.p_mem.mpr ⟨hu,hL⟩)⟩
  have ch : ∀ z ∈ ({E,G} : Finset PE), isChord z=true := by simp [E,G,isChord]
  have shape (Z : Vec n) (hs : Signed Z) (sz : supportSize Z = L-1) :
      (∀ i, ((2:ℤ) • Z) i = 0 ∨ ((2:ℤ) • Z) i = 2 ∨ ((2:ℤ) • Z) i = -2) ∧
        (Finset.univ.filter fun i => ((2:ℤ) • Z) i ≠ 0).card = L-1 := by
    constructor
    · intro i
      rcases hs i with h|h|h <;> simp [h]
    · simpa [supportSize] using sz
  have face : IsFace n (cfg n {E,G} y) := by
    apply (unitProof_VECC hb hp hz n hn _ sub ch compat y).mpr
    constructor
    · intro D hm
      simp only [Finset.mem_insert,Finset.mem_singleton] at hm
      rcases hm with rfl|rfl
      · simpa [y,E,plen] using shape X sx cx
      · simpa [y,diff,G,plen] using shape Y sy cy
    · apply two_chord_L2 hn hv hu ne hL y
      intro i
      change y E i = 0 ∨ y G i = 0
      simpa [y,diff] using dis i
  simpa [cfg,y,diff,E,G,ne.symm] using face

private theorem two_chord_face_data (hb : BIJ) (hp : POLYS) (hz : FZD) {n v u L : ℕ}
    (hn : 4 ≤ n) (hv : v<n) (hu : u<n) (ne : v ≠ u) (hL : 2 ≤ L ∧ L ≤ n-1)
    (X Y : Vec n) (face : IsFace n {(Theta n (.P v L),(2:ℤ) • X),(Theta n (.P u L),(2:ℤ) • Y)}) :
    polyCompat n (.P v L) (.P u L) = true ∧ Signed X ∧ supportSize X = L-1 ∧
      ∀ i, X i=0 ∨ Y i=0 := by
  let E := PE.P v L
  let G := PE.P u L
  let f : Finset PE := {E,G}
  have diff : G ≠ E := fun h => ne (congrArg ppos h).symm
  let y (D : PE) := if D=E then (2:ℤ) • X else (2:ℤ) • Y
  have sub : f ⊆ polyElems n :=
    Finset.insert_subset_iff.mpr ⟨DNM1Aux.p_mem.mpr ⟨hv,hL⟩,
      Finset.singleton_subset_iff.mpr (DNM1Aux.p_mem.mpr ⟨hu,hL⟩)⟩
  have ch : ∀ z ∈ f, isChord z=true := by simp [f,E,G,isChord]
  have hf : IsFace n (cfg n f y) := by simpa [cfg,y,f,diff,E,G,ne.symm] using face
  have hc := compatible_of_face hb hn sub y hf
  have hE : E ∈ f := by simp [f]
  have hG : G ∈ f := by simp [f]
  have H := (unitProof_VECC hb hp hz n hn f sub ch hc y).mp hf
  have shape (D) (hd : D ∈ f) : ∀ i, (y D) i = 0 ∨ (y D) i = 2 ∨ (y D) i = -2 := (H.1 D hd).1
  have sx (i) := shape E hE i
  have sy (i) := shape G hG i
  simp [y,diff] at sx sy
  refine ⟨(hz n hn E (sub hE) G (sub hG) diff.symm).mp (hc E hE G hG diff.symm),
    fun i => by have := sx i; omega,?_,?_⟩
  · simpa [supportSize,y,E,plen] using (H.1 E hE).2
  · intro i
    have dd (s t : Bool) : Disjoint (far n G t) (far n E s) :=
      ((DNM4AAux.laminar hz hn sub ch hc hE hG s t).resolve_left
        (equal_length_no_inclusion hn hv hu ne hL s t)).resolve_left
        (equal_length_no_inclusion hn hu hv ne.symm hL t s)
    have hh (s t : Bool) := (H.2 E hE G hG s t).2 (dd s t) i
    have h1 := hh false false
    have h2 := hh true false
    simp [lab,y,diff] at h1 h2
    have := sx i
    have := sy i
    omega

theorem single_chord_face (hb : BIJ) (hp : POLYS) (hz : FZD) {n v L : ℕ} (hn : 4 ≤ n)
    (hE : PE.P v L ∈ polyElems n) (X : Vec n) :
    IsFace n {(Theta n (.P v L),(2 : ℤ) • X)} ↔ Signed X ∧ supportSize X = L-1 := by
  let E := PE.P v L
  let y : PE → Vec n := fun _ => (2 : ℤ) • X
  have hh := unitProof_VECC hb hp hz n hn {E} (by simpa using hE)
    (by simp [E,isChord]) (by intro x hx z hz hne; simp_all) y
  have hcfg : cfg n {E} y = {(Theta n E,(2 : ℤ) • X)} := by simp [cfg,y]
  rw [hcfg] at hh
  rw [hh, and_iff_left (singleton_L2 hn (DNM1Aux.p_mem.mp hE).2 y)]
  have twice (i : Fin n) : ((2 : ℤ) • X) i = 2 * X i := by
    change (2 : ℤ) • X i = 2 * X i
    simp
  simp only [L1,Finset.mem_singleton,forall_eq,y,twice,E,plen,supportSize,
    mul_ne_zero_iff, show (2:ℤ) ≠ 0 by decide,true_and]
  constructor
  · rintro ⟨h,c⟩
    exact ⟨fun i => by have := h i; omega,c⟩
  · rintro ⟨h,c⟩
    exact ⟨fun i => by have := h i; omega,c⟩

theorem fixed_chord_atom (hb : BIJ) (hp : POLYS) (hz : FZD) (ht : TRANSDIM)
    {n v L : ℕ} (hn : 4 ≤ n) (w : SPerm n) (hw : IsEven w)
    (hE : PE.P v L ∈ polyElems n) (hfix : Ref n .S (.P v L) = .P v L) (X : Vec n) :
    ({(Theta n (.P v L),(2 : ℤ) • X)} : Finset _) ∈ gAtoms n .S w ↔
      Signed X ∧ supportSize X = L-1 ∧
        spAct w X = (if chordMid n v L = 0 then X else -X) := by
  let E := PE.P v L
  let p := (Theta n E,(2 : ℤ) • X)
  have ht₁ := (hp hb n hn).1 Fold.S E hE
  have root : Fmap n .S (Theta n E) = Theta n E := by rw [ht₁.2.1,hfix]
  have sign : sF n .S (Theta n E) = (if chordMid n v L = 0 then 1 else -1) :=
    ht₁.2.2.trans (chord_ref_sign hn (DNM1Aux.p_mem.mp hE).1)
  have eq : gAct n .S w p = p ↔ spAct w X = (if chordMid n v L = 0 then X else -X) := by
    constructor
    · intro h
      funext j
      have e := congrFun (congrArg Prod.snd h) j
      change (sF n .S (Theta n E) • spAct w ((2 : ℤ) • X)) j = ((2 : ℤ) • X) j at e
      rw [sign,act_scale] at e
      change (if chordMid n v L = 0 then (1:ℤ) else -1) • ((2:ℤ) • (spAct w X j)) = (2:ℤ) • X j at e
      by_cases mid : chordMid n v L = 0 <;> simp [mid] at e ⊢ <;> linarith
    · intro h
      apply Prod.ext root
      change sF n .S (Theta n E) • spAct w ((2 : ℤ) • X) = (2 : ℤ) • X
      rw [sign,act_scale,h]
      split_ifs <;> simp
  have cpf := (ht hb hp n hn Fold.S w hw).1
  constructor
  · intro ha
    have hm := Finset.mem_filter.mp ha
    obtain ⟨hs,hc⟩ := (single_chord_face hb hp hz hn hE X).mp ((cpf _).mp hm.1)
    refine ⟨hs,hc,eq.mp ?_⟩
    simpa [gImg,p,E] using hm.2.2.1
  · rintro ⟨hs,hc,h⟩
    have fixed := eq.mpr h
    have orbit := orbit_pair_atom hb hp ht hn Fold.S w hw p (by rw [fixed,fixed])
    have pair_eq : ({p, gAct n .S w p} : Finset _) = {p} := by simp [fixed]
    rw [pair_eq] at orbit
    exact orbit.mpr ((single_chord_face hb hp hz hn hE X).mpr ⟨hs,hc⟩)

theorem diameter_level_bound {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (P E) :
    L40MS.tau p e P E + 2 ≤ L40MS.rk p n e := by
  have len (L : List ℕ) (pos : ∀ x ∈ L, 0 < x) : L.length ≤ L.sum := by
    induction L with
    | nil => simp
    | cons a L ih =>
      have := pos a (by simp)
      have := ih (fun x hx => pos x (by simp [hx]))
      simp only [List.length_cons,List.sum_cons]
      omega
  have h := len n (fun x hx => by have := row.2.1 x hx; omega)
  have := row.2.2.2.2.2
  have := BASEMSAux.size_bound p P
  have := BASEMSAux.size_bound e E
  unfold L40MS.rk L40MS.tau
  omega

private def differences {n : ℕ} (v w : Vec n) : Finset (Fin n) :=
  Finset.univ.filter fun i => v i ≠ w i

private theorem differences_act {n : ℕ} (u : SPerm n) (a b : Vec n) :
    differences (spAct u a) (spAct u b) = (differences a b).map u.1.toEmbedding := by
  ext i
  cases s : u.2 i <;> simp [differences,spAct,Finset.mem_map_equiv,s]

private def fullSigns {n : ℕ} (a : Vec n) := ∀ i, a i = 1 ∨ a i = -1

/-- Two full sign vectors are determined, up to one even signed permutation,
by their distance and the parity of the first vector. -/
theorem full_pair_transport {n : ℕ} {a b c d : Vec n} (ha : fullSigns a) (hb : fullSigns b)
    (hc : fullSigns c) (hd : fullSigns d) :
    (∃ u : SPerm n, IsEven u ∧ spAct u a = c ∧ spAct u b = d) ↔
      (differences a b).card = (differences c d).card ∧ DNM4B.nneg a % 2 = DNM4B.nneg c % 2 := by
  classical
  constructor
  · rintro ⟨u,hu,rfl,rfl⟩
    exact ⟨by rw [differences_act,Finset.card_map], ((DNM4BAux.parity_iff u a ha).mpr hu).symm⟩
  · rintro ⟨hcard,hpar⟩
    let key (v w : Vec n) (i : Fin n) := decide (v i ≠ w i)
    have counts (s : Bool) :
        (Finset.univ.filter fun i => key a b i = s).card =
        (Finset.univ.filter fun i => key c d i = s).card := by
      cases s with
      | true => simpa [key,differences] using hcard
      | false =>
        have x := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun i => a i ≠ b i)
        have y := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun i => c i ≠ d i)
        simp [key,differences] at *
        omega
    obtain ⟨π,hπ⟩ := DNM4AAux.matchFibers _ _ counts
    let u : SPerm n := (π,fun j => decide (a (π.symm j) ≠ c j))
    have pair (j : Fin n) : spAct u a j = c j ∧ spAct u b j = d j := by
      have hh := hπ (π.symm j)
      rw [Equiv.apply_symm_apply] at hh
      rcases ha (π.symm j) with h1|h1 <;> rcases hb (π.symm j) with h2|h2 <;>
        rcases hc j with h3|h3 <;> rcases hd j with h4|h4 <;>
        simp [key,u,spAct,h1,h2,h3,h4] at hh ⊢
    have ca := funext fun j => (pair j).1
    refine ⟨u,(DNM4BAux.parity_iff u a ha).mp ?_,ca,funext fun j => (pair j).2⟩
    rw [ca,hpar]

private theorem count_band {n b : ℕ} (a : ℕ) (hb : b ≤ n) :
    (Finset.univ.filter fun i : Fin n => a ≤ i.val ∧ i.val < b).card = b-a := by
  calc
    _ = (Finset.range (b-a)).card := by
      apply Finset.card_bij (fun i _ => i.val-a)
      · intro i hi
        have := (Finset.mem_filter.mp hi).2
        exact Finset.mem_range.mpr (by omega)
      · intro i hi j hj eq
        have := (Finset.mem_filter.mp hi).2
        have := (Finset.mem_filter.mp hj).2
        exact Fin.ext (by omega)
      · intro k hk
        have := Finset.mem_range.mp hk
        exact ⟨⟨a+k,by omega⟩,by simp; omega,by simp⟩
    _ = _ := Finset.card_range _

theorem diameter_distance {n : ℕ} (hn : 4 ≤ n) (v w c : ℕ)
    (le : DNM4BAux.delta n v ≤ DNM4BAux.delta n w) :
    (differences (xtwo n (.D v c)) (xtwo n (.D w c))).card =
      DNM4BAux.delta n w - DNM4BAux.delta n v := by
  let band := Finset.univ.filter fun i : Fin n => DNM4BAux.delta n v ≤ i.val ∧ i.val < DNM4BAux.delta n w
  have eq : differences (xtwo n (.D v c)) (xtwo n (.D w c)) =
      band.map (DNM4BAux.idxPerm hn).toEmbedding := by
    ext j
    obtain ⟨r,rfl⟩ := (DNM4BAux.idxPerm hn).surjective j
    rw [Finset.mem_map_equiv,Equiv.symm_apply_apply]
    change DNM4BAux.idx hn r ∈ differences _ _ ↔ r ∈ band
    simp only [differences,band,Finset.mem_filter,Finset.mem_univ,true_and,DNM4BAux.diameter_coord hn]
    have nz : DNM4BAux.signAt n c r ≠ 0 := by
      simp only [DNM4BAux.signAt,DNM1Aux.colorSign]
      split_ifs <;> decide
    split_ifs <;> simp_all <;> omega
  rw [eq,Finset.card_map]
  exact count_band _ (DNM4BAux.delta_lt hn w).le

/-- Equality in the Hamming triangle inequality forbids changing a coordinate twice. -/
private theorem no_double_change {n : ℕ} {a b c : Vec n}
    (h : (differences a b).card + (differences b c).card = (differences a c).card) :
    differences a b ⊆ differences a c := by
  classical
  let d (x y : ℤ) : ℕ := if x ≠ y then 1 else 0
  have sumD (v w : Vec n) : (differences v w).card = ∑ j, d (v j) (w j) := by
    simp only [differences,d,Finset.sum_boole,Nat.cast_id]
  rw [sumD,sumD,sumD,← Finset.sum_add_distrib] at h
  intro j hj
  by_contra bad
  have h1 : a j ≠ b j := (Finset.mem_filter.mp hj).2
  have h2 : a j = c j := by simpa [differences] using bad
  have le (i : Fin n) (_ : i ∈ (Finset.univ : Finset _)) :
      d (a i) (c i) ≤ d (a i) (b i) + d (b i) (c i) := by
    dsimp [d]; split_ifs <;> omega
  have lt : d (a j) (c j) < d (a j) (b j) + d (b j) (c j) := by
    have hbc : b j ≠ c j := h2 ▸ Ne.symm h1
    simp only [d,if_neg (not_not_intro h2),if_pos h1,if_pos hbc] <;> decide
  exact (Finset.sum_lt_sum le ⟨j,Finset.mem_univ _,lt⟩).ne h.symm

private theorem chain_perm {α β : Type} [Fintype α] [Fintype β] (t : β → ℕ) (A B : β → Finset α)
    (ma : ∀ j k, t j ≤ t k → A j ⊆ A k) (mb : ∀ j k, t j ≤ t k → B j ⊆ B k)
    (sizes : ∀ j, (A j).card = (B j).card) :
    ∃ π : Equiv.Perm α, ∀ j i, π i ∈ B j ↔ i ∈ A j := by
  classical
  let tag (C : β → Finset α) (i : α) := Finset.univ.filter fun j => i ∈ C j
  have positive (P : Finset β) :
      (DNM4AAux.mass A P ∅).card = (DNM4AAux.mass B P ∅).card := by
    by_cases non : P.Nonempty
    · obtain ⟨j,hj,minj⟩ := P.exists_min_image t non
      have eq (C : β → Finset α) (mono : ∀ j k, t j ≤ t k → C j ⊆ C k) :
          DNM4AAux.mass C P ∅ = C j := by
        ext i
        simp only [DNM4AAux.mass,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,
          IsEmpty.forall_iff,implies_true,and_true]
        exact ⟨fun h => h j hj,fun h k hk => mono j k (minj k hk) h⟩
      rw [eq A ma,eq B mb,sizes]
    · have emp := Finset.not_nonempty_iff_eq_empty.mp non
      simp [DNM4AAux.mass,emp]
  have partition (C : β → Finset α) (P : Finset β) :
      (Finset.univ.filter fun i => tag C i = P) = DNM4AAux.mass C P (Finset.univ \ P) := by
    ext i
    simp only [DNM4AAux.mass,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff]
    constructor
    · intro eq
      have mem (j) : j ∈ P ↔ i ∈ C j := by rw [← eq]; simp [tag]
      exact ⟨fun j h => (mem j).mp h,fun j h => fun hij => h ((mem j).mpr hij)⟩
    · rintro ⟨pos,neg⟩
      ext j
      simp only [tag,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨fun hij => by by_contra h; exact neg j h hij,pos j⟩
  obtain ⟨π,hπ⟩ := DNM4AAux.matchFibers (tag A) (tag B) (fun P => by
    rw [partition,partition]; exact DNM4AAux.mass_eq A B positive _ _)
  exact ⟨π,fun j i => by simpa [tag] using (Finset.ext_iff.mp (hπ i) j)⟩

/-- On a single diameter colour, all coordinates flip in order along the window.
An isometry on a subset of those sign vectors extends to one signed permutation. -/
private theorem diameter_chain_transport {n : ℕ} (hn : 4 ≤ n) (c : ℕ) (V : Finset ℕ)
    (non : V.Nonempty) (Y : ℕ → Vec n)
    (pair : ∀ v ∈ V, ∀ w ∈ V, ∃ u : SPerm n, IsEven u ∧
      spAct u (xtwo n (.D v c)) = Y v ∧ spAct u (xtwo n (.D w c)) = Y w) :
    ∃ u : SPerm n, IsEven u ∧ ∀ v ∈ V, spAct u (xtwo n (.D v c)) = Y v := by
  classical
  let X v := xtwo n (.D v c)
  let t v := DNM4BAux.delta n v
  obtain ⟨v₀,h₀,min₀⟩ := V.exists_min_image t non
  have fullX (v) : fullSigns (X v) := DNM4BAux.diameter_full hn v c
  have fullY (v) (hv : v ∈ V) : fullSigns (Y v) := by
    obtain ⟨u,_,eq,_⟩ := pair v hv v hv
    intro j
    rw [← eq]
    rcases fullX v (u.1.symm j) with h|h <;> cases s : u.2 j <;> simp [spAct,s,h,X] at *
  have counts (v) (hv : v ∈ V) (w) (hw : w ∈ V) :
      (differences (X v) (X w)).card = (differences (Y v) (Y w)).card := by
    obtain ⟨u,_,h,h'⟩ := pair v hv w hw
    rw [← h,← h',differences_act,Finset.card_map]
  have addX (v : ↥V) (w : ↥V) (h : t v ≤ t w) :
      (differences (X v₀) (X v)).card + (differences (X v) (X w)).card =
        (differences (X v₀) (X w)).card := by
    rw [diameter_distance hn v₀ v c (min₀ v v.property),diameter_distance hn v w c h,
      diameter_distance hn v₀ w c (min₀ w w.property)]
    have := min₀ v v.property
    change DNM4BAux.delta n v₀ ≤ DNM4BAux.delta n v at this
    change DNM4BAux.delta n v ≤ DNM4BAux.delta n w at h
    omega
  let A (v : ↥V) := differences (X v₀) (X v)
  let B (v : ↥V) := differences (Y v₀) (Y v)
  obtain ⟨π,hπ⟩ := chain_perm (fun v : ↥V => t v) A B
    (fun j k h => no_double_change (addX j k h))
    (fun j k h => no_double_change (by
      rw [← counts v₀ h₀ j j.property,← counts j j.property k k.property,← counts v₀ h₀ k k.property]
      exact addX j k h))
    (fun j => counts v₀ h₀ j j.property)
  let u : SPerm n := (π,fun i => decide (X v₀ (π.symm i) ≠ Y v₀ i))
  have act (v) (hv : v ∈ V) : spAct u (X v) = Y v := by
    funext j
    have hh := hπ ⟨v,hv⟩ (π.symm j)
    rw [Equiv.apply_symm_apply] at hh
    rcases fullX v₀ (π.symm j) with x|x <;> rcases fullX v (π.symm j) with x'|x' <;>
      rcases fullY v₀ h₀ j with y|y <;> rcases fullY v hv j with y'|y' <;>
      simp [A,B,differences,u,spAct,x,x',y,y'] at hh ⊢
  obtain ⟨u₀,ev,h,_⟩ := pair v₀ h₀ v₀ h₀
  refine ⟨u,(DNM4BAux.parity_iff u _ (fullX v₀)).mp ?_,act⟩
  rw [act v₀ h₀,← h]
  exact (DNM4BAux.parity_iff u₀ _ (fullX v₀)).mpr ev

open DNM4B

private theorem chord_in_diameter {n v c : ℕ} (hn : 4 ≤ n) (u : SPerm n)
    (E : PE) (he : E ∈ polyElems n) (ch : isChord E = true) (s t : Bool)
    (sub : far n E s ⊆ far n (.D v c) t) (i : Fin n) (hi : lab (spAct u (xtwo n E)) s i ≠ 0) :
    lab (spAct u (xtwo n E)) s i = labD (spAct u (xtwo n (.D v c))) t i := by
  have sh := DNM4AAux.short_of he ch
  let m : ℤ := if u.2 i then -1 else 1
  have a : lab (spAct u (xtwo n E)) s i = m * lab (xtwo n E) s (u.1.symm i) := by
    rcases (DNM4AAux.frame_shape hn sh ch).1 (u.1.symm i) with eq|eq|eq <;>
      cases h : u.2 i <;> cases s <;> simp [lab,spAct,eq,h,m]
  have b : labD (spAct u (xtwo n (.D v c))) t i = m * labD (xtwo n (.D v c)) t (u.1.symm i) := by
    cases t <;> cases h : u.2 i <;> simp [labD,spAct,m,h]
  rw [a] at hi
  rw [a,b,(DNM4BAux.frame_sub_diam hn sh ch t s sub _ (right_ne_zero_of_mul hi)).2]

private theorem chain_sectors {n : ℕ} (hn : 4 ≤ n) {f : Finset PE} (hf : f ⊆ polyElems n)
    (y : PE → Vec n)
    (pair : ∀ E ∈ f, ∀ G ∈ f, ∃ u : SPerm n, IsEven u ∧ spAct u (xtwo n E) = y E ∧ spAct u (xtwo n G) = y G) :
    condS n f y := by
  classical
  intro single j hj
  obtain ⟨E,hE,hD⟩ := single.1
  let c := dcol E
  let V := (f.filter fun G => isChord G = false).image ppos
  have pos (G) (hg : G ∈ f) (hd : isChord G = false) : ppos G ∈ V :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hg,hd⟩)
  have diam (G) (hg : G ∈ f) (hd : isChord G = false) : G = .D (ppos G) c := by
    have eq := single.2 G hg E hE hd hD
    cases G with
    | D v d => exact congrArg (PE.D v) eq
    | P => contradiction
  have mem (v) (hv : v ∈ V) : PE.D v c ∈ f := by
    obtain ⟨G,hG,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hg,hd⟩ := Finset.mem_filter.mp hG
    rwa [← diam G hg hd]
  obtain ⟨u,_,hy⟩ := diameter_chain_transport hn c V ⟨_,pos E hE hD⟩
    (fun v => y (.D v c)) (fun v hv w hw => pair _ (mem v hv) _ (mem w hw))
  let z G := spAct u (xtwo n G)
  have hgood := DNM4BAux.transport_good (f := f) u (y := z) (fun _ _ => rfl) (DNM4BAux.frame_good hn hf)
  have hs := hgood.2.2.1 single j hj
  have hsec : secLab n f z j = secLab n f y j := by
    ext l
    simp only [secLab,Finset.mem_filter,Finset.mem_univ,true_and]
    apply forall_congr'; intro G
    apply forall_congr'; intro hg
    apply forall_congr'; intro hd
    have eq : z G = y G := by
      have h := hy (ppos G) (pos G hg hd)
      rwa [← diam G hg hd] at h
    rw [eq]
  rwa [← hsec]

theorem cfg_flag (hb : BIJ) (hp : POLYS) (hz : FZD) {n : ℕ} (hn : 4 ≤ n)
    (f : Finset PE) (hf : f ⊆ polyElems n) (y : PE → Vec n) :
    IsFace n (cfg n f y) ↔ ∀ E ∈ f, ∀ G ∈ f, IsFace n (cfg n {E,G} y) := by
  classical
  have sub (E) (hE : E ∈ f) (G) (hG : G ∈ f) : ({E,G} : Finset PE) ⊆ f :=
    Finset.insert_subset_iff.mpr ⟨hE,Finset.singleton_subset_iff.mpr hG⟩
  constructor
  · intro h E hE G hG
    exact face_subset h (Finset.image_subset_image (sub E hE G hG))
  · intro h
    have comp (E) (hE : E ∈ f) (G) (hG : G ∈ f) :=
      compatible_of_face hb hn ((sub E hE G hG).trans hf) y (h E hE G hG)
    have hc : IsCompat n f := fun E hE G hG => comp E hE G hG E (by simp) G (by simp)
    have loc (E) (hE : E ∈ f) (G) (hG : G ∈ f) := (unitProof_VECD hb hp hz n hn {E,G}
      ((sub E hE G hG).trans hf) (comp E hE G hG) y).mp (h E hE G hG)
    have pair (E) (hE : E ∈ f) (G) (hG : G ∈ f) :
        ∃ u : SPerm n, IsEven u ∧ spAct u (xtwo n E) = y E ∧ spAct u (xtwo n G) = y G := by
      obtain ⟨u,hu,he⟩ := (DNM4AAux.faceOrb hb hn ((sub E hE G hG).trans hf) (comp E hE G hG) y).mp (h E hE G hG)
      exact ⟨u,hu,(he E (by simp)).symm,(he G (by simp)).symm⟩
    have inside {v c : ℕ} (G) (hG : G ∈ f) (hcG : isChord G = true) (hd : PE.D v c ∈ f)
        (s t : Bool) (inc : far n G s ⊆ far n (.D v c) t) (i) (hi : lab (y G) s i ≠ 0) :
        lab (y G) s i = labD (y (.D v c)) t i := by
      obtain ⟨u,_,hy,hz'⟩ := pair G hG _ hd
      rw [← hy] at hi
      rw [← hy,← hz']
      exact chord_in_diameter hn u G (hf hG) hcG s t inc i hi
    apply (unitProof_VECD hb hp hz n hn f hf hc y).mpr
    refine ⟨⟨?_,?_⟩,?_,chain_sectors hn hf y pair,?_,?_,?_⟩
    · intro E hE
      obtain ⟨hm,ch⟩ := Finset.mem_filter.mp hE
      exact (loc E hm E hm).1.1 E (by simp [ch])
    · intro E hm ch
      exact (loc E hm E hm).1.2 E (by simp) ch
    · intro E hE G hG
      obtain ⟨hm,ch⟩ := Finset.mem_filter.mp hE
      obtain ⟨hn',ch'⟩ := Finset.mem_filter.mp hG
      exact (loc E hm G hn').2.1 E (by simp [ch]) G (by simp [ch'])
    · intro _ j _ E hE ch s inc i hi G hG hd t hj
      cases G with
      | P => contradiction
      | D v c =>
        apply (inside E hE ch hG s t ?_ i hi).symm
        intro z hz'
        exact ((Finset.mem_filter.mp (inc hz')).2 _ hG hd t).mp hj
    · intro v h₀ h₁
      obtain ⟨s,k,op,agree,_⟩ := (loc _ h₀ _ h₁).2.2.2.2.1 v (by simp) (by simp)
      refine ⟨s,k,op,agree,?_⟩
      intro E hE ch s' t inc i hi
      have h0 := inside E hE ch h₀ s' t inc i hi
      have h1 := inside E hE ch h₁ s' t inc i hi
      refine ⟨?_,h0⟩
      rintro rfl
      cases s <;> cases t <;> simp [labD] at h0 h1 op <;> omega
    · intro E hm ch
      exact (loc E hm E hm).2.2.2.2.2 E (by simp) ch

theorem concrete_flag (hb : BIJ) (hp : POLYS) (hz : FZD) {n : ℕ} (hn : 4 ≤ n)
    (s : Finset (Vec n × Vec n)) :
    IsFace n s ↔ ∀ x ∈ s, ∀ z ∈ s, IsFace n {x,z} := by
  classical
  constructor
  · intro h x hx z hz'
    exact face_subset h (Finset.insert_subset_iff.mpr ⟨hx,Finset.singleton_subset_iff.mpr hz'⟩)
  · intro pairs
    have single (x) (hx : x ∈ s) : ∃ E ∈ polyElems n, Theta n E = x.1 := by
      obtain ⟨f,hf,_,u,_,he⟩ := pairs x hx x hx
      have hm : x ∈ sigma n f u := he ▸ (Finset.mem_insert_self x {x})
      obtain ⟨E,hE,e⟩ := Finset.mem_image.mp hm
      exact ⟨E,hf hE,congrArg Prod.fst e⟩
    have uniq {a v w : Vec n} (hv : (a,v) ∈ s) (hw : (a,w) ∈ s) : v = w := by
      obtain ⟨f,hf,_,u,_,he⟩ := pairs _ hv _ hw
      obtain ⟨E,hE,eq⟩ := Finset.mem_image.mp (show (a,v) ∈ sigma n f u by rw [← he]; simp)
      obtain ⟨G,hG,eq'⟩ := Finset.mem_image.mp (show (a,w) ∈ sigma n f u by rw [← he]; simp)
      have same : E = G := (hb n hn).2.1 (hf hE) (hf hG) ((congrArg Prod.fst eq).trans (congrArg Prod.fst eq').symm)
      subst G
      exact (congrArg Prod.snd eq).symm.trans (congrArg Prod.snd eq')
    let f := (polyElems n).filter (fun E => ∃ v : Vec n, (Theta n E,v) ∈ s)
    let y (E : PE) := if h : ∃ v : Vec n, (Theta n E,v) ∈ s then h.choose else 0
    have hf : f ⊆ polyElems n := Finset.filter_subset _ _
    have hy (E) (hE : E ∈ f) : (Theta n E,y E) ∈ s := by
      have h := (Finset.mem_filter.mp hE).2
      simpa only [y,dif_pos h] using h.choose_spec
    have eq : cfg n f y = s := by
      ext x
      constructor
      · intro hx
        obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp hx
        exact hy E hE
      · intro hx
        obtain ⟨E,hE,hr⟩ := single x hx
        have hm : (Theta n E,x.2) ∈ s := by simpa [hr] using hx
        have hE' : E ∈ f := Finset.mem_filter.mpr ⟨hE,_,hm⟩
        exact Finset.mem_image.mpr ⟨E,hE',Prod.ext hr (uniq (hy E hE') hm)⟩
    rw [← eq]
    apply (cfg_flag hb hp hz hn f hf y).mpr
    intro E hE G hG
    simpa [cfg] using pairs _ (hy E hE) _ (hy G hG)

theorem orbit_flag (hb : BIJ) (hp : POLYS) (hz : FZD) (ht : TRANSDIM)
    {n : ℕ} (hn : 4 ≤ n) (F : Fold) (w : SPerm n) (hw : IsEven w)
    (A : Finset (AtomC n)) (sub : A ⊆ atomsC n F w) :
    A ∈ Kc n F w ↔ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → {a,b} ∈ Kc n F w := by
  classical
  have cpf := (ht hb hp n hn F w hw).1
  have pairSub (a) (ha : a ∈ A) (b) (hb' : b ∈ A) : ({a,b} : Finset _) ⊆ A :=
    Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb'⟩
  constructor
  · intro h a ha b hb' _
    have hs := pairSub a ha b hb'
    apply mem_Kc_iff.mpr
    refine ⟨hs.trans sub,(cpf _).mpr (face_subset ((cpf _).mp (mem_Kc_iff.mp h).2) ?_)⟩
    intro x hx
    obtain ⟨d,hd,hm⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨d,hs hd,hm⟩
  · intro h
    apply mem_Kc_iff.mpr
    refine ⟨sub,(cpf _).mpr ((concrete_flag hb hp hz hn _).mpr ?_)⟩
    intro x hx z hz'
    obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨b,hb',hz'⟩ := Finset.mem_biUnion.mp hz'
    by_cases eq : a=b
    · subst b
      have hm := (Finset.mem_filter.mp (mem_atoms_iff.mp (sub ha))).1
      exact face_subset ((cpf _).mp hm) (Finset.insert_subset_iff.mpr ⟨hx,Finset.singleton_subset_iff.mpr hz'⟩)
    · have pair := (cpf _).mp (mem_Kc_iff.mp (h a ha b hb' eq)).2
      exact face_subset pair (Finset.insert_subset_iff.mpr
        ⟨Finset.mem_biUnion.mpr ⟨a,by simp,hx⟩,Finset.singleton_subset_iff.mpr
          (Finset.mem_biUnion.mpr ⟨b,by simp,hz'⟩)⟩)

theorem parity_colour {n : ℕ} (hn : 4 ≤ n) (v : ℕ) (Y : Vec n) :
    ∃! c : Fin 2, DNM4B.nneg (xtwo n (.D v c.val)) % 2 = DNM4B.nneg Y % 2 := by
  let last : Fin n := ⟨n-1,by omega⟩
  let j0 := DNM4BAux.idx hn last
  let u : SPerm n := (Equiv.refl _,fun j => decide (j=j0))
  have odd : ¬IsEven u := by
    have one : (Finset.univ.filter fun j => u.2 j = true) = {j0} := by
      ext j
      simp [u]
    simp [IsEven,one]
  have act : spAct u (xtwo n (.D v 0)) = xtwo n (.D v 1) := by
    funext j
    obtain ⟨r,rfl⟩ := (DNM4BAux.idxPerm hn).surjective j
    change (if decide (DNM4BAux.idx hn r = j0) then (-1 : ℤ) else 1) * xtwo n (.D v 0) (DNM4BAux.idx hn r) = _
    change _ = xtwo n (.D v 1) (DNM4BAux.idx hn r)
    by_cases eq : r = last
    · subst r
      have hlt := DNM4BAux.delta_lt hn v
      simp [j0,DNM4BAux.diameter_coord hn,DNM4BAux.signAt,DNM1Aux.colorSign,last,
        show ¬n-1 < DNM4BAux.delta n v by omega]
    · have neq : DNM4BAux.idx hn r ≠ j0 := fun h => eq ((DNM4BAux.idxPerm hn).injective h)
      have hr : r.val ≠ n-1 := fun h => eq (Fin.ext h)
      simp [neq,DNM4BAux.diameter_coord hn,DNM4BAux.signAt,hr]
  have dif : DNM4B.nneg (xtwo n (.D v 1)) % 2 ≠ DNM4B.nneg (xtwo n (.D v 0)) % 2 := by
    rw [← act]
    exact fun h => odd ((DNM4BAux.parity_iff u _ (DNM4BAux.diameter_full hn v 0)).mp h)
  by_cases h : DNM4B.nneg (xtwo n (.D v 0)) % 2 = DNM4B.nneg Y % 2
  · exact ⟨0,h,by intro c hc; fin_cases c <;> simp_all⟩
  · exact ⟨1,by change DNM4B.nneg (xtwo n (.D v 1)) % 2 = _; omega,
      by intro c hc; fin_cases c <;> simp_all⟩

private def diamAt (n c : ℕ) (t : ℤ) := PE.D (boundaryPos n ((t+3)/2)) c

private theorem diamAt_mem {n c : ℕ} (hn : 4 ≤ n) (hc : c < 2) (t : ℤ) :
    diamAt n c t ∈ polyElems n := by
  apply DNM1Aux.d_mem.mpr
  refine ⟨?_,hc⟩
  have := boundaryPos_cast hn ((t+3)/2)
  have := Int.emod_lt_of_pos ((t+3)/2) (by omega : 0 < (n : ℤ))
  omega

private theorem diamAt_rep {n c : ℕ} (hn : 4 ≤ n) (t : ℤ) (odd : t%2=1)
    (lo : -(n : ℤ) ≤ t) (hi : t < n) :
    wrep n (diamAt n c t) = (t+3)/2 :=
  window_unique hn _ _ (boundaryPos_mod hn _) (by change 3 ≤ 2*((t+3)/2)+n; omega)
    (by change 2*((t+3)/2)+n ≤ 2*(n : ℤ)+2; omega)

private theorem diamAt_ref {n c : ℕ} (hn : 4 ≤ n) (hnodd : n%2=1) (t : ℤ) (odd : t%2=1) :
    Ref n .S (diamAt n c t) = diamAt n c (-t) := by
  have hcol : swapCol n .S = false := by simp [swapCol,hnodd]
  simp only [diamAt,Ref,cen,hcol,Bool.false_eq_true,if_false]
  congr 1
  apply congrArg Int.toNat
  have hx := (Int.ModEq.refl (3:ℤ)).sub (boundaryPos_mod hn ((t+3)/2))
  rwa [show 3-(t+3)/2 = (-t+3)/2 by omega] at hx

private theorem diamAt_eps {n c : ℕ} (hn : 4 ≤ n) (hnodd : n%2=1) (t : ℤ) (odd : t%2=1)
    (lo : -(n : ℤ) < t) (hi : t < n) : eps n .S (diamAt n c t) = -1 := by
  have hn' : 0 < (n : ℤ) := by omega
  unfold eps
  rw [diamAt_ref hn hnodd t odd,diamAt_rep hn t odd lo.le hi,
    diamAt_rep hn (-t) (by omega) (by omega) (by omega)]
  change (if (3-(t+3)/2-n-(-t+3)/2) % (2*(n : ℤ)) = 0 then 1 else -1) = _
  rw [show 3-(t+3)/2-n-(-t+3)/2 = -(n : ℤ) by omega]
  have hm : (-(n : ℤ))%(2*(n : ℤ)) = n := by
    calc
      _ = (-(n : ℤ)+2*n)%(2*(n : ℤ)) := by simp
      _ = _ := by rw [show -(n : ℤ)+2*n = n by ring,Int.emod_eq_of_lt (by omega) (by omega)]
  rw [hm,if_neg (by omega)]

def complementary {n : ℕ} (P Q : Vec n) :=
  ∀ i, ((P i = 1 ∨ P i = -1) ∧ Q i = 0) ∨ (P i = 0 ∧ (Q i = 1 ∨ Q i = -1))

private theorem complementary_data {n : ℕ} {P Q : Vec n} (h : complementary P Q) :
    fullSigns (Q-P) ∧ fullSigns (Q+P) ∧ (differences (Q-P) (Q+P)).card = supportSize P := by
  have diff : differences (Q-P) (Q+P) = Finset.univ.filter fun i => P i ≠ 0 := by
    ext i
    simp [differences]
    omega
  refine ⟨?_,?_,congrArg Finset.card diff⟩ <;> intro i <;>
    rcases h i with ⟨h1|h1,h2⟩ | ⟨h1,h2|h2⟩ <;> simp [h1,h2]

theorem diameter_realization (hb : BIJ) (hp : POLYS) (hz : FZD) (ht : TRANSDIM)
    {n : ℕ} (hn : 4 ≤ n) (hnodd : n%2=1) (w : SPerm n) (hw : IsEven w) (P Q : Vec n)
    (stable : spAct w P = P) (anti : spAct w Q = -Q) (part : complementary P Q)
    (t : ℕ) (odd : t%2=1) (lt : t<n) (size : supportSize P = t) :
    ∃ c : Fin 2, DNM4B.nneg (xtwo n (diamAt n c t)) % 2 = DNM4B.nneg (Q-P) % 2 ∧
      ({(Theta n (diamAt n c t),Q-P),(Theta n (diamAt n c (-(t:ℤ))),Q+P)} : Finset _) ∈ gAtoms n .S w := by
  classical
  let v := boundaryPos n (((t:ℤ)+3)/2)
  let v' := boundaryPos n ((-(t:ℤ)+3)/2)
  obtain ⟨c,hcol,_⟩ := parity_colour hn v (Q-P)
  let E := diamAt n c t
  let G := diamAt n c (-(t:ℤ))
  have odd' : (t:ℤ)%2=1 := by omega
  have posit : 0 < t := by omega
  have hE := diamAt_mem hn c.isLt (t:ℤ)
  have hG := diamAt_mem hn c.isLt (-(t:ℤ))
  have repE := diamAt_rep (c := c.val) hn (t:ℤ) odd' (by omega) (by omega)
  have repG := diamAt_rep (c := c.val) hn (-(t:ℤ)) (by omega) (by omega) (by omega)
  have len : DNM4BAux.delta n v = DNM4BAux.delta n v' + t := by
    change wrep n (.D v c) = _ at repE
    change wrep n (.D v' c) = _ at repG
    rw [DNM4BAux.drep hn] at repE repG
    omega
  have dv : v ≠ v' := by intro eq; rw [eq] at len; omega
  have hpart := complementary_data part
  have dist := diameter_distance hn v' v c (by omega : DNM4BAux.delta n v' ≤ DNM4BAux.delta n v)
  have sym : differences (xtwo n E) (xtwo n G) = differences (xtwo n G) (xtwo n E) := by
    ext i; simp [differences,ne_comm]
  have dist' : (differences (xtwo n E) (xtwo n G)).card = (differences (Q-P) (Q+P)).card := by
    rw [sym,hpart.2.2,size]
    change (differences (xtwo n (.D v' c)) (xtwo n (.D v c))).card = _
    rw [dist,len]; omega
  obtain ⟨u,hu,hy,hz'⟩ := (full_pair_transport (DNM4BAux.diameter_full hn v c)
    (DNM4BAux.diameter_full hn v' c) hpart.1 hpart.2.1).mpr ⟨dist',hcol⟩
  let p := (Theta n E,Q-P)
  let q := (Theta n G,Q+P)
  have hpc : polyCompat n E G = true := by change polyCompat n (.D v c) (.D v' c) = _; simp [polyCompat,dv]
  have hgc : polyCompat n G E = true := by change polyCompat n (.D v' c) (.D v c) = _; simp [polyCompat,Ne.symm dv]
  have sub : ({E,G} : Finset PE) ⊆ polyElems n :=
    Finset.insert_subset_iff.mpr ⟨hE,Finset.singleton_subset_iff.mpr hG⟩
  have face : IsFace n {p,q} := by
    refine ⟨{E,G},sub,?_,u,hu,?_⟩
    · intro x hx z hzx ne
      apply (hz n hn x (sub hx) z (sub hzx) ne).mpr
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx hzx
      rcases hx with rfl|rfl <;> rcases hzx with rfl|rfl <;> first | contradiction | assumption
    · change spAct u (xtwo n E) = Q-P at hy
      change spAct u (xtwo n G) = Q+P at hz'
      simp [sigma,p,q,hy,hz']
  have refE : Ref n .S E = G := diamAt_ref hn hnodd _ odd'
  have refG : Ref n .S G = E := by simpa [E,G] using diamAt_ref (c:=c.val) hn hnodd (-(t:ℤ)) (by omega)
  have epE : eps n .S E = -1 := diamAt_eps hn hnodd _ odd' (by omega) (by omega)
  have epG : eps n .S G = -1 := diamAt_eps hn hnodd _ (by omega) (by omega) (by omega)
  have gE : gAct n .S w p = q := by
    have he := (hp hb n hn).1 Fold.S E hE
    apply Prod.ext (he.2.1.trans (congrArg (Theta n) refE))
    change sF n .S (Theta n E) • spAct w (Q-P) = Q+P
    rw [he.2.2,epE,act_sub,stable,anti,neg_one_smul]
    abel
  have gG : gAct n .S w q = p := by
    have he := (hp hb n hn).1 Fold.S G hG
    apply Prod.ext (he.2.1.trans (congrArg (Theta n) refG))
    change sF n .S (Theta n G) • spAct w (Q+P) = Q-P
    rw [he.2.2,epG,act_add,stable,anti,neg_one_smul]
    abel
  refine ⟨c,hcol,?_⟩
  have iff := orbit_pair_atom hb hp ht hn Fold.S w hw p (by rw [gE,gG])
  rw [gE] at iff
  exact iff.mpr face

private def axisChord (n L : ℕ) (t : ℤ) := chordAt n L ((3+t-L)/2)

private theorem axisChord_data {n L : ℕ} (hn : 4 ≤ n) (t : ℤ) (axis : t = 0 ∨ t = n)
    (par : (3+t-L)%2=0) (hL : 2 ≤ L ∧ L ≤ n-1) :
    let E := axisChord n L t
    E ∈ polyElems n ∧ Ref n .S E = E ∧ chordMid n (ppos E) L = t := by
  let s : ℤ := (3+t-L)/2
  have bnd := Int.emod_lt_of_pos s (by omega : (0:ℤ)<n)
  have bc := boundaryPos_cast hn s
  have hv : boundaryPos n s < n := by omega
  have win := chordAt_wrep (n:=n) (L:=L) hn s (by dsimp [s]; omega) (by dsimp [s]; omega)
  have mid : chordMid n (boundaryPos n s) L = t := by
    change 2*wrep n (chordAt n L s)+L-3 = t
    rw [win]; dsimp [s]; omega
  exact ⟨DNM1Aux.p_mem.mpr ⟨hv,hL⟩,(fixed_chord_iff hn hv).mpr (mid ▸ axis),mid⟩

private def rowColour (n : ℕ) (t : ℕ) (Y : Vec n) : ℕ :=
  if DNM4B.nneg (xtwo n (diamAt n 0 t)) % 2 = DNM4B.nneg Y % 2 then 0 else 1

private def capChord (n al L : ℕ) := chordAt n L (((al:ℤ)+3)/2)

private theorem cap_positions {n a L : ℕ} (hn : 4 ≤ n) (ha : a%2=1) (hL : 2≤L) (hi : a+2*L ≤ n) :
    ∃ v u : ℕ, capChord n a L = .P v L ∧ Ref n .S (.P v L) = .P u L ∧
      v<n ∧ u<n ∧ v+L≤u ∧ u+L≤v+n := by
  let v := (a+3)/2
  let u := n+3-v-L
  have V : (v:ℤ) = ((a:ℤ)+3)/2 := by dsimp [v] <;> omega
  have U : (u:ℤ) = (3-(v:ℤ)-L)+n := by dsimp [u,v]; omega
  have hv : v<n := by dsimp [v]; omega
  have hu : u<n := by dsimp [u,v]; omega
  refine ⟨v,u,?_,?_,hv,hu,by dsimp [u,v]; omega,by dsimp [u,v]; omega⟩
  · change PE.P _ L = .P v L
    rw [← V]
    congr 1
    simp [boundaryPos,Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ v) (by omega : (v:ℤ)<n)]
  · change PE.P ((3-(v:ℤ)-L)%(n:ℤ)).toNat L = .P u L
    have z : ((3-(v:ℤ)-L)%(n:ℤ)) = u := by
      calc
        _ = ((3-(v:ℤ)-L+n)%n) := by simp
        _ = _ := by rw [← U,Int.emod_eq_of_lt (by omega) (by omega)]
    rw [z,Int.toNat_natCast]

private theorem ref_chord_invol {n v L : ℕ} (hn : 4 ≤ n) (hv : v<n) :
    Ref n .S (Ref n .S (.P v L)) = .P v L := by
  let s := wrep n (.P v L)
  have e : chordAt n L s = .P v L := chordAt_of_wrep hn hv
  rw [← e,reflect_chordAt hn,reflect_chordAt hn,show 3-(3-s-L)-L=s by ring]

noncomputable def realize (p n e : List ℕ) : MSQAux.Vertex p n e → AtomC (L40MS.rk p n e)
  | .N (.F P E) =>
    let r := L40MS.rk p n e
    ⟨{(Theta r (axisChord r (L40MS.levF p e P E) 0),(2:ℤ) • stableVector p n e P E)}⟩
  | .N (.T N E) =>
    let r := L40MS.rk p n e
    ⟨{(Theta r (axisChord r (L40MS.levT n e N E) r),(2:ℤ) • antiVector p n e N E)}⟩
  | .N (.D P E N H) =>
    let r := L40MS.rk p n e
    let t := L40MS.tau p e P E
    let A := stableVector p n e P E
    let B := antiVector p n e N H
    let c := rowColour r t (B-A)
    ⟨{(Theta r (diamAt r c t),B-A),(Theta r (diamAt r c (-(t:ℤ))),B+A)}⟩
  | .C al I =>
    let r := L40MS.rk p n e
    let L := (L40MSQ.beta e al.val I - al.val)/2
    let x := (Theta r (capChord r al.val L),(2:ℤ) • capVector p n e I)
    ⟨{x,gAct r .S (stdRep p n e) x}⟩

theorem realize_F (hb : BIJ) (hp : POLYS) (hz : FZD) (ht : TRANSDIM)
    {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (hn : 4 ≤ L40MS.rk p n e) (P E)
    (valid : L40MS.isVx p n e (.F P E) = true) :
    realize p n e (.N (.F P E)) ∈ atomsC _ Fold.S (stdRep p n e) := by
  let r := L40MS.rk p n e
  let L := L40MS.levF p e P E
  have hv : (L%2=1 ∧ L≤r) ∧ 2 ≤ L ∧ L+1 ≤ r := by
    simpa [L,r,L40MS.isVx,L40MS.qv,and_assoc] using valid
  obtain ⟨he,hfix,hm⟩ := axisChord_data (L:=L) hn 0 (Or.inl rfl) (by omega) (by omega)
  rw [mem_atoms_iff]
  apply (fixed_chord_atom hb hp hz ht hn _ (stdRep_even row) he hfix _).mpr
  refine ⟨stableVector_signed p n e P E,?_,?_⟩
  · rw [stable_size]
    simp [L,L40MS.levF]
  · change spAct (stdRep p n e) _ = if chordMid r (ppos (axisChord r L 0)) L = 0 then _ else _
    rw [hm,if_pos rfl]
    exact stableVector_fixed row P E

theorem realize_T (hb : BIJ) (hp : POLYS) (hz : FZD) (ht : TRANSDIM)
    {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (hn : 4 ≤ L40MS.rk p n e) (N E)
    (valid : L40MS.isVx p n e (.T N E) = true) :
    realize p n e (.N (.T N E)) ∈ atomsC _ Fold.S (stdRep p n e) := by
  let r := L40MS.rk p n e
  let L := L40MS.levT n e N E
  have hv : ((r-L)%2=1 ∧ r-L≤r) ∧ 2 ≤ L ∧ L+1 ≤ r := by
    simpa [L,r,L40MS.isVx,L40MS.qv,and_assoc] using valid
  obtain ⟨he,hfix,hm⟩ := axisChord_data (L:=L) hn r (Or.inr rfl) (by omega) (by omega)
  rw [mem_atoms_iff]
  apply (fixed_chord_atom hb hp hz ht hn _ (stdRep_even row) he hfix _).mpr
  refine ⟨antiVector_signed p n e N E,?_,?_⟩
  · rw [anti_size]
    simp [L,L40MS.levT]
  · change spAct (stdRep p n e) _ = if chordMid r (ppos (axisChord r L r)) L = 0 then _ else _
    rw [hm,if_neg (by dsimp [r]; omega)]
    exact antiVector_negated row N E

private theorem D_partition {p n e : List ℕ} (P E N H)
    (po : ∀ k, (P k : Option Bool).isSome = true)
    (no : ∀ k, (N k : Option Bool).isSome = true)
    (pe : ∀ k, (E k : Option Bool).isSome ≠ (H k : Option Bool).isSome) :
    complementary (stableVector p n e P E) (antiVector p n e N H) := by
  intro j
  rcases every_row_cell p n e j with ⟨k,i,rfl⟩ | ⟨k,i,rfl⟩ | ⟨k,i,rfl⟩
  · have hs := po k
    rcases h : P k with _|(_|_) <;> simp_all [stableVector,antiVector,joinRow_po,digit]
  · have hs := no k
    rcases h : N k with _|(_|_) <;> by_cases even : i.val%2=1 <;>
      simp_all [stableVector,antiVector,joinRow_no,digit,phase]
  · have hs := pe k
    rcases h : E k with _|(_|_) <;> rcases h' : H k with _|(_|_) <;> by_cases even : i.val%2=1 <;>
      simp_all [stableVector,antiVector,joinRow_pe,digit,phase]

theorem realize_D (hb : BIJ) (hp : POLYS) (hz : FZD) (ht : TRANSDIM)
    {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (hn : 4 ≤ L40MS.rk p n e) (P E N H)
    (valid : L40MS.isVx p n e (.D P E N H) = true) :
    realize p n e (.N (.D P E N H)) ∈ atomsC _ Fold.S (stdRep p n e) := by
  let r := L40MS.rk p n e
  let t := L40MS.tau p e P E
  let A := stableVector p n e P E
  let B := antiVector p n e N H
  simp only [L40MS.isVx,L40MS.qv,Bool.and_eq_true,decide_eq_true_eq] at valid
  have part : complementary A B := D_partition P E N H valid.1.1.1 valid.1.1.2 valid.1.2
  have ht' := diameter_level_bound row P E
  obtain ⟨c,hc,face⟩ := diameter_realization hb hp hz ht hn (row_rank_odd row) (stdRep p n e)
    (stdRep_even row) A B (stableVector_fixed row P E) (antiVector_negated row N H) part t
    valid.2.1 (by dsimp [t]; omega) (stable_size p n e P E)
  have eq : rowColour r t (B-A) = c.val := by
    unfold rowColour
    split
    next h =>
      obtain ⟨a,_,uniq⟩ := parity_colour hn (ppos (diamAt r 0 t)) (B-A)
      exact congrArg Fin.val ((uniq 0 h).trans (uniq c hc).symm)
    next h =>
      have ne : c.val ≠ 0 := by intro h'; apply h; simpa only [h'] using hc
      omega
  rw [mem_atoms_iff]
  change {(Theta r (diamAt r (rowColour r t (B-A)) t),B-A),
      (Theta r (diamAt r (rowColour r t (B-A)) (-(t:ℤ))),B+A)} ∈ _
  rw [eq]
  exact face

theorem realize_C (hb : BIJ) (hp : POLYS) (hz : FZD) (ht : TRANSDIM)
    {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (hn : 4 ≤ L40MS.rk p n e) (a I)
    (valid : L40MSQ.isQVx p n e (.C a I) = true) :
    realize p n e (.C a I) ∈ atomsC _ Fold.S (stdRep p n e) := by
  let r := L40MS.rk p n e
  let w := stdRep p n e
  let β := L40MSQ.beta e a.val I
  let L := (β-a.val)/2
  let X := capVector p n e I
  let Y := -spAct w X
  have vv : (a.val%2=1 ∧ a.val≤r) ∧ (β%2=1 ∧ β≤r) ∧ a.val+4≤β := by
    simpa [β,r,L40MSQ.isQVx,L40MS.qv,and_assoc] using valid
  have len : a.val+2*L = β := by dsimp [L]; omega
  have hL : 2≤L := by omega
  obtain ⟨v,u,ev,eg,hv,hu,lo,hi⟩ := cap_positions hn vv.1.1 hL (len ▸ vv.2.1.2)
  have ne : v ≠ u := by omega
  let E := PE.P v L
  let G := PE.P u L
  have back : Ref r .S G = E := by
    change Ref r .S (.P u L) = .P v L
    rw [← eg]
    exact ref_chord_invol (L:=L) hn hv
  have hlen : 2 ≤ L ∧ L ≤ r-1 := by omega
  have eE : E ∈ polyElems r := DNM1Aux.p_mem.mpr ⟨hv,hlen⟩
  have eG : G ∈ polyElems r := DNM1Aux.p_mem.mpr ⟨hu,hlen⟩
  have nef : E ≠ G := fun h => ne (congrArg ppos h)
  have mE : chordMid r v L ≠ 0 := by
    intro h
    have h' := (fixed_chord_iff hn hv).mpr (Or.inl h)
    exact nef (h'.symm.trans eg)
  have mG : chordMid r u L ≠ 0 := by
    intro h
    have h' := (fixed_chord_iff hn hu).mpr (Or.inl h)
    exact nef (back.symm.trans h')
  have ep (v) (hv : v<r) (hm : chordMid r v L ≠ 0) :
      sF r .S (Theta r (.P v L)) = -1 := by
    rw [((hp hb r hn).1 .S _ (DNM1Aux.p_mem.mpr ⟨hv,hlen⟩)).2.2,chord_ref_sign hn hv,if_neg hm]
  have fold (D) (hD : D ∈ polyElems r) := ((hp hb r hn).1 Fold.S D hD).2.1
  let x := (Theta r E,(2:ℤ) • X)
  let y := (Theta r G,(2:ℤ) • Y)
  have negAct : ∀ Z : Vec r, spAct w (-Z) = -spAct w Z := by
    intro Z; funext j; simp [spAct]
  have gx : gAct r .S w x = y := by
    apply Prod.ext ((fold _ eE).trans (congrArg (Theta r) eg))
    change sF r .S (Theta r E) • spAct w ((2:ℤ) • X) = (2:ℤ) • (-spAct w X)
    rw [ep v hv mE,act_scale,neg_one_smul,smul_neg]
  have gy : gAct r .S w y = x := by
    apply Prod.ext ((fold _ eG).trans (congrArg (Theta r) back))
    change sF r .S (Theta r G) • spAct w ((2:ℤ) • (-spAct w X)) = (2:ℤ) • X
    rw [ep u hu mG,act_scale,negAct,(cap_fixed_proj row I).2.2,smul_neg,neg_one_smul,neg_neg]
  have both := spaced_chords_compat (by omega : 0<L) lo hi
  have compat : IsCompat r {E,G} := by
    intro D hD F hF hne
    have inc : ({E,G}:Finset _) ⊆ polyElems r := Finset.insert_subset_iff.mpr ⟨eE,Finset.singleton_subset_iff.mpr eG⟩
    apply (hz r hn D (inc hD) F (inc hF) hne).mpr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hD hF
    rcases hD with rfl|rfl <;> rcases hF with rfl|rfl <;> first | contradiction | exact both.1 | exact both.2
  have sx := cap_signed p n e I
  have sy : Signed Y := by
    intro j
    rcases act_signed w sx j with h|h|h <;> simp [Y,X,h] at *
  have cx : supportSize X = L-1 := by
    have cc := cap_size row I
    change 2*supportSize X = _ at cc
    dsimp [β,L,L40MSQ.beta] at *
    omega
  have cy : supportSize Y = L-1 := by
    have eq : supportSize Y = supportSize (spAct w X) := by simp [Y,supportSize]
    rw [eq,supportSize_act,cx]
  have face := two_chord_face hb hp hz hn hv hu ne hlen compat X Y sx sy cx cy (fun i => by
    simpa [X,Y] using cap_disjoint row I i)
  have iff := orbit_pair_atom hb hp ht hn Fold.S w (stdRep_even row) x (by rw [gx,gy])
  rw [gx] at iff
  rw [mem_atoms_iff]
  change {(_, (2:ℤ) • X),gAct r .S w (Theta r (capChord r a.val L),(2:ℤ) • X)} ∈ _
  rw [ev]
  change {x,gAct r .S w x} ∈ _
  rw [gx]
  exact iff.mpr face

theorem realize_mem (hb : BIJ) (hp : POLYS) (hz : FZD) (ht : TRANSDIM)
    {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (hn : 4 ≤ L40MS.rk p n e)
    (x : MSQAux.Vertex p n e) (valid : x ∈ L40MSQ.qverts p n e) :
    realize p n e x ∈ atomsC _ Fold.S (stdRep p n e) := by
  have vx := MSQAux.mem_qv.mp valid
  rcases x with (⟨P,E⟩|⟨N,E⟩|⟨P,E,N,H⟩)|⟨a,I⟩
  · exact realize_F hb hp hz ht row hn _ _ vx
  · exact realize_T hb hp hz ht row hn _ _ vx
  · exact realize_D hb hp hz ht row hn _ _ _ _ vx
  · exact realize_C hb hp hz ht row hn _ _ vx

private theorem axisChord_of_mid {n v L : ℕ} (hn : 4 ≤ n) (hv : v<n) :
    axisChord n L (chordMid n v L) = .P v L := by
  unfold axisChord chordMid
  rw [show (3+(2*wrep n (.P v L)+L-3)-L)/2 = wrep n (.P v L) by omega]
  exact chordAt_of_wrep hn hv

theorem recover_fixed_chord (hb : BIJ) (hp : POLYS) (hz : FZD) (ht : TRANSDIM)
    {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (hn : 4 ≤ L40MS.rk p n e)
    (v L : ℕ) (he : PE.P v L ∈ polyElems (L40MS.rk p n e))
    (fix : Ref (L40MS.rk p n e) .S (.P v L) = .P v L) (X : Vec (L40MS.rk p n e))
    (ha : ({(Theta _ (.P v L),(2:ℤ) • X)} : Finset _) ∈ gAtoms _ Fold.S (stdRep p n e)) :
    ∃ q ∈ L40MSQ.qverts p n e, (realize p n e q).val = {(Theta _ (.P v L),(2:ℤ) • X)} := by
  let r := L40MS.rk p n e
  obtain ⟨hv,hlo,hhi⟩ := DNM1Aux.p_mem.mp he
  obtain ⟨hs,hm,hx⟩ := (fixed_chord_atom hb hp hz ht hn _ (stdRep_even row) he fix X).mp ha
  have geom := axisChord_of_mid (L:=L) hn hv
  rcases (fixed_chord_iff hn hv).mp fix with mid|mid
  · rw [if_pos mid] at hx
    obtain ⟨⟨P,E⟩,hX,_⟩ := (stable_dictionary row X).mp ⟨hs,hx⟩
    have hsize := stable_size p n e P E
    rw [hX,hm] at hsize
    have lv : L40MS.levF p e P E = L := by unfold L40MS.levF; omega
    have parity : L%2=1 := by unfold chordMid at mid; omega
    refine ⟨.N (.F P E),MSQAux.mem_qv.mpr ?_,?_⟩
    · simp [L40MSQ.isQVx,L40MS.isVx,lv,L40MS.qv,parity]
      omega
    · rw [mid] at geom
      simp only [realize,lv,geom,hX]

  · have nz : chordMid r v L ≠ 0 := by change chordMid _ v L = _ at mid; dsimp [r]; omega
    rw [if_neg nz] at hx
    obtain ⟨⟨N,E⟩,hX,_⟩ := (anti_dictionary row X).mp ⟨hs,hx⟩
    have hsize := anti_size p n e N E
    rw [hX,hm] at hsize
    have lv : L40MS.levT n e N E = L := by unfold L40MS.levT; omega
    have parity : (r-L)%2=1 := by unfold chordMid at mid; dsimp [r]; omega
    refine ⟨.N (.T N E),MSQAux.mem_qv.mpr ?_,?_⟩
    · simp [L40MSQ.isQVx,L40MS.isVx,lv,L40MS.qv,show (L40MS.rk p n e-L)%2=1 from parity]
      omega
    · rw [mid] at geom
      simp only [realize,lv,geom,hX]

theorem recover_cap (hb : BIJ) (hp : POLYS) (hz : FZD)
    {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (hn : 4 ≤ L40MS.rk p n e)
    (v L : ℕ) (he : PE.P v L ∈ polyElems (L40MS.rk p n e))
    (hF : 0 < chordMid (L40MS.rk p n e) v L)
    (hT : chordMid (L40MS.rk p n e) v L < L40MS.rk p n e)
    (X : Vec (L40MS.rk p n e)) :
    let r := L40MS.rk p n e
    let g := gAct r .S (stdRep p n e)
    let x := (Theta r (.P v L),(2:ℤ) • X)
    IsFace r {x,g x} → g (g x) = x →
      ∃ q ∈ L40MSQ.qverts p n e, (realize p n e q).val = {x,g x} := by
  let r := L40MS.rk p n e
  let w := stdRep p n e
  let E := PE.P v L
  let u := ppos (Ref r .S E)
  let G := PE.P u L
  let x := (Theta r E,(2:ℤ) • X)
  let Y := -spAct w X
  let z := (Theta r G,(2:ℤ) • Y)
  dsimp only
  intro face order
  change IsFace r {x,gAct r .S w x} at face
  change gAct r .S w (gAct r .S w x) = x at order
  obtain ⟨hv,hL⟩ := DNM1Aux.p_mem.mp he
  have hE := (hp hb r hn).1 Fold.S E he
  have hGmem : G ∈ polyElems r := hE.1
  have hu := (DNM1Aux.p_mem.mp hGmem).1
  have ne : v ≠ u := by
    intro eq
    have fix : Ref r .S E = E := congrArg (fun j => PE.P j L) eq.symm
    rcases (fixed_chord_iff hn hv).mp fix with h|h <;> omega
  have back : Ref r .S G = E := ref_chord_invol hn hv
  have hG := (hp hb r hn).1 Fold.S G hGmem
  have mG : chordMid r u L ≠ 0 := by
    intro h
    have eq := back.symm.trans ((fixed_chord_iff hn hu).mpr (Or.inl h))
    exact ne (congrArg ppos eq)
  have epsE : sF r .S (Theta r E) = -1 := hE.2.2.trans (by rw [chord_ref_sign hn hv,if_neg (by omega)])
  have epsG : sF r .S (Theta r G) = -1 := hG.2.2.trans (by rw [chord_ref_sign hn hu,if_neg mG])
  have gx : gAct r .S w x = z := by
    apply Prod.ext hE.2.1
    change sF r .S (Theta r E) • spAct w ((2:ℤ) • X) = (2:ℤ) • (-spAct w X)
    rw [epsE,act_scale,neg_one_smul,smul_neg]
  rw [gx] at face order
  obtain ⟨pc,sx,sz,dis⟩ := two_chord_face_data hb hp hz hn hv hu ne hL X Y face
  have w₂ : spAct w (spAct w X) = X := by
    have neg : spAct w Y = -spAct w (spAct w X) := by funext j; simp [Y,spAct]
    have hh := congrArg Prod.snd order
    change sF r .S (Theta r G) • spAct w ((2:ℤ) • Y) = (2:ℤ) • X at hh
    rw [epsG,act_scale,neg,smul_neg,neg_one_smul,neg_neg] at hh
    funext j
    have h := congrFun hh j
    simpa using h
  obtain ⟨I,hI⟩ := cap_labels row X sx w₂ (fun i => by simpa [Y] using dis i)
  have size := cap_size row I
  rw [hI,sz] at size
  let t := chordMid r v L
  have bound : 1 ≤ t-L ∧ t+L ≤ (r:ℤ) := cap_bounds hn hv hL hF hT pc
  let a : Fin (r+1) := ⟨(t-L).toNat,by change (t-L).toNat < r+1; omega⟩
  have aVal : (a.val:ℤ) = t-L := Int.toNat_of_nonneg (by omega)
  have aOdd : a.val%2=1 := by dsimp [t,chordMid] at aVal; omega
  have b : (L40MSQ.beta e a.val I : ℤ) = t+L := by unfold L40MSQ.beta; omega
  have az : ((a.val:ℤ)+3)/2 = wrep r E := by dsimp [t,chordMid] at aVal; dsimp [E]; omega
  have eqL : (L40MSQ.beta e a.val I - a.val)/2 = L := by omega
  have edge : capChord r a.val L = E := by
    unfold capChord
    rw [az]
    exact chordAt_of_wrep hn hv
  refine ⟨.C a I,MSQAux.mem_qv.mpr ?_,?_⟩
  · simp only [L40MSQ.isQVx,L40MS.qv,Bool.and_eq_true,decide_eq_true_eq]
    change ((a.val%2=1 ∧ a.val≤r) ∧ (L40MSQ.beta e a.val I%2=1 ∧ L40MSQ.beta e a.val I≤r)) ∧ _
    dsimp [t] at b aVal
    omega
  · simp only [realize,eqL,hI]
    exact congrArg (fun D : PE => ({(Theta r D,(2:ℤ) • X),
      gAct r .S w (Theta r D,(2:ℤ) • X)} : Finset _)) edge

private theorem diam_split {r : ℕ} (w : SPerm r) (Y Z : Vec r) (fy : fullSigns Y) (fz : fullSigns Z)
    (wy : spAct w Y = -Z) (wz : spAct w Z = -Y) :
    ∃ P Q : Vec r, complementary P Q ∧ spAct w P = P ∧ spAct w Q = -Q ∧ Y = Q-P ∧ Z = Q+P := by
  let P : Vec r := fun i => if Y i = Z i then 0 else Z i
  let Q : Vec r := fun i => if Y i = Z i then Y i else 0
  have part : complementary P Q := by
    intro i
    rcases fy i with h|h <;> rcases fz i with h'|h' <;> simp [P,Q,h,h']
  have diff : Y = Q-P := by
    funext i
    rcases fy i with h|h <;> rcases fz i with h'|h' <;> simp [P,Q,h,h']
  have add : Z = Q+P := by
    funext i
    rcases fy i with h|h <;> rcases fz i with h'|h' <;> simp [P,Q,h,h']
  rw [diff,act_sub,add] at wy
  rw [add,act_add,diff] at wz
  refine ⟨P,Q,part,?_,?_,diff,add⟩ <;> funext i <;>
    have y := congrFun wy i <;> have z := congrFun wz i <;>
    simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply] at * <;> omega

private theorem complementary_dictionary {p n e : List ℕ} (row : L40MS.IsMSRow p n e)
    (P Q : Vec (L40MS.rk p n e)) (part : complementary P Q)
    (fix : spAct (stdRep p n e) P = P) (anti : spAct (stdRep p n e) Q = -Q)
    (odd : supportSize P % 2 = 1) :
    ∃ A E N H,
      L40MS.isVx p n e (.D A E N H) = true ∧ stableVector p n e A E = P ∧
      antiVector p n e N H = Q ∧ L40MS.tau p e A E = supportSize P := by
  have sp : Signed P := by intro i; rcases part i with h|h <;> tauto
  have sq : Signed Q := by intro i; rcases part i with h|h <;> tauto
  obtain ⟨⟨A,E⟩,hp,_⟩ := (stable_dictionary row P).mp ⟨sp,fix⟩
  obtain ⟨⟨N,H⟩,hq,_⟩ := (anti_dictionary row Q).mp ⟨sq,anti⟩
  have τ : L40MS.tau p e A E = supportSize P := by rw [← hp]; exact (stable_size ..).symm
  have po (k) : (A k).isSome = true := by
    have hh := part (poHead row k)
    rw [← hp,← hq] at hh
    cases h : A k <;> simp [poHead,stableVector,antiVector,joinRow_po,digit,h] at hh ⊢
  have no (k) : (N k).isSome = true := by
    have hh := part (noHead row k)
    rw [← hp,← hq] at hh
    cases h : N k <;> simp [noHead,stableVector,antiVector,joinRow_no,digit,phase,h] at hh ⊢
  have pe (k) : (E k).isSome ≠ (H k).isSome := by
    have hh := part (peHead row k)
    rw [← hp,← hq] at hh
    rcases h : E k with _|(_|_) <;> rcases h' : H k with _|(_|_) <;>
      simp [peHead,stableVector,antiVector,joinRow_pe,digit,phase,h,h'] at hh ⊢
  have bound := diameter_level_bound row A E
  refine ⟨A,E,N,H,?_,hp,hq,τ⟩
  simp only [L40MS.isVx,L40MS.qv,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨po,no⟩,pe⟩,by rwa [τ],by omega⟩

theorem recover_diameter (hb : BIJ) (hp : POLYS)
    {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (hn : 4 ≤ L40MS.rk p n e)
    (t : ℕ) (odd : t%2=1) (lt : t < L40MS.rk p n e) (c : Fin 2) (Y Z : Vec (L40MS.rk p n e)) :
    let r := L40MS.rk p n e
    let x := (Theta r (diamAt r c t),Y)
    let z := (Theta r (diamAt r c (-(t:ℤ))),Z)
    IsFace r {x,z} → gAct r .S (stdRep p n e) x = z → gAct r .S (stdRep p n e) z = x →
      ∃ q ∈ L40MSQ.qverts p n e, (realize p n e q).val = {x,z} := by
  let r := L40MS.rk p n e
  let w := stdRep p n e
  let E := diamAt r c t
  let G := diamAt r c (-(t:ℤ))
  let v := ppos E
  let u := ppos G
  have odd' : (t:ℤ)%2=1 := by omega
  have hE : E ∈ polyElems r := diamAt_mem hn c.isLt _
  have hG : G ∈ polyElems r := diamAt_mem hn c.isLt _
  have rE := diamAt_rep (c:=c.val) hn (t:ℤ) odd' (by omega) (by omega)
  have rG := diamAt_rep (c:=c.val) hn (-(t:ℤ)) (by omega) (by omega) (by omega)
  change wrep r (.D v c) = _ at rE
  change wrep r (.D u c) = _ at rG
  rw [DNM4BAux.drep hn] at rE rG
  change DNM4BAux.start r + (DNM4BAux.delta r v : ℤ) = ((t:ℤ)+3)/2 at rE
  change DNM4BAux.start r + (DNM4BAux.delta r u : ℤ) = (-(t:ℤ)+3)/2 at rG
  have lens : DNM4BAux.delta r v = DNM4BAux.delta r u + t := by omega
  dsimp only
  intro face gx gz
  obtain ⟨f,hf,_,σ,even,hface⟩ := face
  have take (D) (hd : D ∈ polyElems r) (B : Vec r)
      (h : (Theta r D,B) ∈ sigma r f σ) : spAct σ (xtwo r D) = B := by
    obtain ⟨F,hF,eq⟩ := Finset.mem_image.mp h
    have same : F=D := (hb r hn).2.1 (hf hF) hd (congrArg Prod.fst eq)
    subst F
    exact congrArg Prod.snd eq
  have eqY := take E hE Y (by rw [← hface]; exact Finset.mem_insert_self ..)
  have eqZ := take G hG Z (by rw [← hface]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have full (D : PE) (z : Vec r) (s : ℕ) (hs : D = .D s c) (eq : spAct σ (xtwo r D) = z) : fullSigns z := by
    intro i
    rw [← eq,hs]
    have frame : fullSigns (xtwo r (.D s c)) := DNM4BAux.diameter_full hn s c
    rcases frame (σ.1.symm i) with h|h <;>
      cases sign : σ.2 i <;> simp [spAct,sign,h]
  have wy : spAct w Y = -Z := by
    have eq := congrArg Prod.snd gx
    change sF r .S (Theta r E) • spAct w Y = Z at eq
    rw [((hp hb r hn).1 .S _ hE).2.2,diamAt_eps hn (row_rank_odd row) _ odd' (by omega) (by omega),
      neg_one_smul] at eq
    rw [← eq,neg_neg]
  have wz : spAct w Z = -Y := by
    have eq := congrArg Prod.snd gz
    change sF r .S (Theta r G) • spAct w Z = Y at eq
    rw [((hp hb r hn).1 .S _ hG).2.2,diamAt_eps hn (row_rank_odd row) _ (by omega) (by omega) (by omega),
      neg_one_smul] at eq
    rw [← eq,neg_neg]
  obtain ⟨P,Q,part,stable,anti,hY,hZ⟩ := diam_split w Y Z (full E Y v rfl eqY) (full G Z u rfl eqZ) wy wz
  have size : supportSize P = t := by
    rw [← (complementary_data part).2.2,← hY,← hZ,← eqY,← eqZ,differences_act,Finset.card_map]
    have sym : differences (xtwo r E) (xtwo r G) = differences (xtwo r G) (xtwo r E) := by
      ext i; simp [differences,ne_comm]
    rw [sym]
    change (differences (xtwo r (.D u c)) (xtwo r (.D v c))).card = t
    have hnr : 4 ≤ r := hn
    rw [diameter_distance hnr u v c (by omega : DNM4BAux.delta r u ≤ DNM4BAux.delta r v),lens]
    omega
  obtain ⟨A,B,N,H,valid,hP,hQ,τ⟩ := complementary_dictionary row P Q part stable anti (size ▸ odd)
  have eqτ := τ.trans size
  have col : rowColour r t Y = c.val := by
    have par : DNM4B.nneg (spAct σ (xtwo r E)) % 2 = DNM4B.nneg (xtwo r E) % 2 :=
      (DNM4BAux.parity_iff σ _ (DNM4BAux.diameter_full hn v c)).mpr even
    rw [eqY] at par
    unfold rowColour
    split
    next h =>
      obtain ⟨C,_,uniq⟩ := parity_colour hn v Y
      exact congrArg Fin.val ((uniq 0 h).trans (uniq c par.symm).symm)
    next h =>
      have ne : c.val ≠ 0 := by intro eq; apply h; simpa [E,diamAt,eq] using par.symm
      omega
  have colour : rowColour (L40MS.rk p n e) t Y = c.val := col
  exact ⟨.N (.D A B N H),MSQAux.mem_qv.mpr valid,by simp only [realize,eqτ,hP,hQ,← hY,← hZ,colour]⟩

private theorem face_singlevalued (hb : BIJ) {r : ℕ} (hn : 4 ≤ r) (s : Finset (Vec r × Vec r))
    (face : IsFace r s) {x y : Vec r × Vec r} (hx : x∈s) (hy : y∈s) (eq : x.1=y.1) : x=y := by
  obtain ⟨f,hf,_,u,_,rfl⟩ := face
  obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp hy
  have same : D=E := (hb r hn).2.1 (hf hD) (hf hE) eq
  rw [same]

private theorem full_not_stable {p n e : List ℕ} (row : L40MS.IsMSRow p n e)
    {X : Vec (L40MS.rk p n e)} (full : fullSigns X) : spAct (stdRep p n e) X ≠ X := by
  intro h
  obtain ⟨⟨P,E⟩,eq,_⟩ := (stable_dictionary row X).mp ⟨fun i => Or.inr (full i),h⟩
  let k : Fin n.length := ⟨0,by have := row.2.2.2.2.2; omega⟩
  have hh := full (noHead row k)
  rw [← eq] at hh
  simp [noHead,stableVector,joinRow_no] at hh

private theorem diamAt_of_window {r v c : ℕ} (hn : 4≤r) (hv : v<r) :
    diamAt r c (2*wrep r (.D v c)-3) = .D v c := by
  unfold diamAt
  rw [show (2*wrep r (.D v c)-3+3)/2 = wrep r (.D v c) by omega]
  congr 1
  unfold boundaryPos
  rw [DNM1Aux.rep_mod]
  change ((v:ℤ)%r).toNat = v
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.toNat_natCast]

theorem realize_onto (hb : BIJ) (hp : POLYS) (hz : FZD) (ht : TRANSDIM)
    {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (hn : 4 ≤ L40MS.rk p n e)
    (a : AtomC (L40MS.rk p n e)) (ha : a ∈ atomsC _ .S (stdRep p n e)) :
    ∃ q ∈ L40MSQ.qverts p n e, realize p n e q = a := by
  classical
  let r := L40MS.rk p n e
  let w := stdRep p n e
  have hw := stdRep_even row
  obtain ⟨E,u,hf,hc,hu,_,heq⟩ := (atom_presentation hb hp ht hn .S w hw a).mp ha
  let f : Finset PE := {E,Ref r .S E}
  let point (D : PE) := (Theta r D,fvec r u D)
  have mem (D) (hd : D∈f) : point D ∈ a.val := heq ▸ Finset.mem_image_of_mem _ hd
  have face : IsFace r a.val := ⟨f,hf,hc,u,hu,heq⟩
  have orb (D) (hd : D∈f) := g_vertex_orbit hb hp ht hn .S w hw a ha _ (mem D hd)
  have fix := (Finset.mem_filter.mp (mem_atoms_iff.mp ha)).2.2.1
  have next (x) (hx : x∈a.val) : gAct r .S w x ∈ a.val := by
    rw [← fix]
    exact Finset.mem_image_of_mem _ hx
  have fromVal {q} (eq : (realize p n e q).val = a.val) : realize p n e q = a := by
    cases a; cases qq : realize p n e q; rw [qq] at eq; exact congrArg AtomC.mk eq
  have closed (D) (hd : D ∈ f) : Ref r .S D ∈ f := by
    have tr := (ht hb hp r hn .S w hw).2.2.1 f hf hc u hu
    rw [heq] at fix
    have htr := (tr.mp fix).1
    rw [← htr]
    exact Finset.mem_image_of_mem _ hd
  have chord (v L) (hd : PE.P v L ∈ f) (bound : chordMid r v L ≤ r) :
      ∃ q ∈ L40MSQ.qverts p n e, realize p n e q = a := by
    let D := PE.P v L
    let X := spAct u (usum r D)
    let x := (Theta r D,(2:ℤ) • X)
    have px : point D = x := Prod.ext rfl (act_scale u 2 (usum r D))
    obtain ⟨val,order⟩ := orb D hd
    rw [px] at val order
    change a.val = {x,gAct r .S w x} at val
    have hD : D ∈ polyElems r := hf hd
    have hv : v < r := (DNM1Aux.p_mem.mp hD).1
    have lo : 3 ≤ 2*wrep r (.P v L)+L := (DNM1Aux.rep_bounds hn D).1
    have zero : 0 ≤ chordMid r v L := by unfold chordMid; omega
    by_cases fixed : Ref r .S D = D
    · have same : gAct r .S w x = x := by
        have xm := px ▸ mem D hd
        exact face_singlevalued hb hn a.val face (next x xm) xm
          (((hp hb r hn).1 .S D hD).2.1.trans (congrArg (Theta r) fixed))
      simp only [same,Finset.insert_eq_of_mem,Finset.mem_singleton_self] at val
      have hat := mem_atoms_iff.mp ha
      rw [val] at hat
      obtain ⟨q,hq,eq⟩ := recover_fixed_chord hb hp hz ht row hn v L hD fixed X hat
      exact ⟨q,hq,fromVal (eq.trans val.symm)⟩
    · have axes : ¬(chordMid r v L = 0 ∨ chordMid r v L = r) :=
        fun ax => fixed ((fixed_chord_iff hn hv).mpr ax)
      have h₀ : 0 < chordMid r v L := by omega
      have h₁ : chordMid r v L < r := by omega
      obtain ⟨q,hq,eq⟩ := recover_cap hb hp hz row hn v L hD h₀ h₁ X (val ▸ face) order
      exact ⟨q,hq,fromVal (eq.trans val.symm)⟩
  have hdE : E ∈ f := by simp [f]
  cases E with
  | P v L =>
    by_cases bound : chordMid r v L ≤ r
    · exact chord v L hdE bound
    · let u' := ppos (Ref r .S (.P v L))
      have hh : PE.P u' L ∈ f := closed _ hdE
      have hv := (DNM1Aux.p_mem.mp (hf hdE)).1
      apply chord u' L hh
      change chordMid r (ppos (Ref r .S (.P v L))) L ≤ r
      have hnr : 4 ≤ r := hn
      have pos : chordMid r v L ≠ 0 := by omega
      rw [chordMid_ref hnr hv,if_neg pos]
      omega
  | D v c =>
    obtain ⟨hv,hc'⟩ := DNM1Aux.d_mem.mp (hf hdE)
    let t := 2*wrep r (.D v c)-3
    let C : Fin 2 := ⟨c,hc'⟩
    have bounds := DNM1Aux.rep_bounds hn (.D v c)
    change 3 ≤ 2*wrep r (.D v c)+r ∧ 2*wrep r (.D v c)+r ≤ 2*(r:ℤ)+2 at bounds
    have bnd : -(r:ℤ) ≤ t ∧ t<r := by dsimp [t]; omega
    have odd : t%2=1 := by dsimp [t]; omega
    have rep : diamAt r c t = .D v c := diamAt_of_window hn hv
    let x := point (.D v c)
    let z := gAct r .S w x
    obtain ⟨val,order⟩ := orb _ hdE
    change a.val = {x,z} at val
    change gAct r .S w z = x at order
    have hd := (hp hb r hn).1 Fold.S (.D v c) (hf hdE)
    have rg : Ref r .S (.D v c) = diamAt r c (-t) := by
      rw [← rep,diamAt_ref hn (row_rank_odd row) t odd]
    have xe : x = (Theta r (diamAt r c t),x.2) := by rw [rep]
    have ze : z = (Theta r (diamAt r c (-t)),z.2) :=
      Prod.ext (hd.2.1.trans (congrArg (Theta r) rg)) rfl
    by_cases endpoint : t = -(r:ℤ)
    · have eqD : diamAt r c (-t) = diamAt r c t := by
        change PE.D _ c = PE.D _ c
        congr 1
        unfold boundaryPos
        rw [show (-t+3)/2 = (t+3)/2+r by omega] <;> simp
      have zp : z=x := face_singlevalued hb hn a.val face (next x (mem _ hdE)) (mem _ hdE)
        (hd.2.1.trans (congrArg (Theta r) (rg.trans (eqD.trans rep))))
      have ep : eps r .S (.D v c) = 1 := by
        unfold eps
        rw [rg,eqD,rep]
        change (if (3-wrep r (.D v c)-r-wrep r (.D v c))%(2*r)=0 then 1 else -1) = _
        have zero : 3-wrep r (.D v c)-r-wrep r (.D v c)=0 := by dsimp [t] at endpoint; omega
        simp [zero]
      have fixY := congrArg Prod.snd zp
      change sF r .S (Theta r (.D v c)) • spAct w (fvec r u (.D v c)) = fvec r u (.D v c) at fixY
      rw [hd.2.2,ep,one_smul] at fixY
      apply False.elim
      apply full_not_stable row (X:=fvec r u (.D v c)) _ fixY
      intro i
      have full : fullSigns (xtwo r (.D v c)) := DNM4BAux.diameter_full hn v c
      rcases full (u.1.symm i) with h|h <;>
        cases sign : u.2 i <;> simp [fvec,spAct,h,sign]
    · by_cases pos : 0 < t
      · let τ := t.toNat
        have cast : (τ : ℤ) = t := Int.toNat_of_nonneg (by omega)
        have eqx : (Theta r (diamAt r C τ),x.2) = x := by rw [cast]; exact xe.symm
        have eqz : (Theta r (diamAt r C (-(τ:ℤ))),z.2) = z := by rw [cast]; exact ze.symm
        obtain ⟨q,hq,eq⟩ := recover_diameter hb hp row hn τ (by omega) (by omega) C x.2 z.2
          (by rw [eqx,eqz,← val]; exact face) (by rw [eqx,eqz]) (by rw [eqx,eqz]; exact order)
        rw [eqx,eqz,← val] at eq
        exact ⟨q,hq,fromVal eq⟩
      · let τ := (-t).toNat
        have cast : (τ:ℤ) = -t := Int.toNat_of_nonneg (by omega)
        have eqz : (Theta r (diamAt r C τ),z.2) = z := by rw [cast]; exact ze.symm
        have eqx : (Theta r (diamAt r C (-(τ:ℤ))),x.2) = x := by rw [cast,neg_neg]; exact xe.symm
        obtain ⟨q,hq,eq⟩ := recover_diameter hb hp row hn τ (by omega) (by omega) C z.2 x.2
          (by rw [eqz,eqx,Finset.pair_comm,← val]; exact face) (by rw [eqz,eqx]; exact order)
          (by rw [eqz,eqx])
        rw [eqz,eqx,Finset.pair_comm,← val] at eq
        exact ⟨q,hq,fromVal eq⟩

noncomputable def seed (p n e : List ℕ) : MSQAux.Vertex p n e → PE × Vec (L40MS.rk p n e)
  | .N (.F P E) => (axisChord (L40MS.rk p n e) (L40MS.levF p e P E) 0,(2:ℤ) • stableVector p n e P E)
  | .N (.T N E) => (axisChord (L40MS.rk p n e) (L40MS.levT n e N E) (L40MS.rk p n e),(2:ℤ) • antiVector p n e N E)
  | .N (.D P E N H) =>
    let A := stableVector p n e P E
    let B := antiVector p n e N H
    let t := L40MS.tau p e P E
    (diamAt (L40MS.rk p n e) (rowColour _ t (B-A)) t,B-A)
  | .C al I => (capChord (L40MS.rk p n e) al.val ((L40MSQ.beta e al.val I-al.val)/2),(2:ℤ) • capVector p n e I)

def kind {p n e : List ℕ} : MSQAux.Vertex p n e → ℕ
  | .N (.F ..) => 0 | .N (.T ..) => 1 | .C .. => 2 | .N (.D ..) => 3

private def geomKind (r : ℕ) : PE → ℕ
  | .P v L => if chordMid r v L=0 then 0 else if chordMid r v L=r then 1 else 2
  | .D .. => 3

private def primary (r : ℕ) : PE → Prop
  | .P v L => chordMid r v L ≤ r
  | .D v c => 0 < 2*wrep r (.D v c)-3

private theorem cap_read {r : ℕ} (hn : 4≤r) (a L : ℕ) (odd : a%2=1) (hL : 2≤L) (bound : a+2*L≤r) :
    let E := capChord r a L
    E ∈ polyElems r ∧ 2*wrep r E-3 = a ∧ chordMid r (ppos E) L = (a:ℤ)+L := by
  have win : wrep r (capChord r a L) = ((a:ℤ)+3)/2 :=
    chordAt_wrep hn _ (by omega) (by omega)
  obtain ⟨v,u,he,_,hv,_,_,_⟩ := cap_positions hn odd hL bound
  refine ⟨he ▸ DNM1Aux.p_mem.mpr ⟨hv,hL,by omega⟩,by rw [win]; omega,?_⟩
  change 2*wrep r (capChord r a L)+L-3 = _
  rw [win]; omega

private theorem seed_properties {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (hn : 4≤L40MS.rk p n e)
    (x : MSQAux.Vertex p n e) (vx : x ∈ L40MSQ.qverts p n e) :
    let r := L40MS.rk p n e
    let (D,Y) := seed p n e x
    D ∈ polyElems r ∧ (Theta r D,Y) ∈ (realize p n e x).val ∧ primary r D ∧ geomKind r D = kind x := by
  let r := L40MS.rk p n e
  have H := MSQAux.mem_qv.mp vx
  rcases x with (⟨P,E⟩|⟨N,E⟩|⟨P,E,N,H'⟩)|⟨a,I⟩
  · let L := L40MS.levF p e P E
    change L40MS.isVx p n e (.F P E) = true at H
    simp only [L40MS.isVx,L40MS.qv,Bool.and_eq_true,decide_eq_true_eq] at H
    have data := axisChord_data (L:=L) hn 0 (Or.inl rfl) (by dsimp [L]; omega) (by dsimp [L]; omega)
    refine ⟨data.1,Finset.mem_singleton_self _,?_,?_⟩
    · change chordMid r (ppos (axisChord r L 0)) L ≤ r; rw [data.2.2]; omega
    · change (if chordMid r (ppos (axisChord r L 0)) L=0 then 0 else _) = 0
      rw [if_pos data.2.2]
  · let L := L40MS.levT n e N E
    change L40MS.isVx p n e (.T N E) = true at H
    simp only [L40MS.isVx,L40MS.qv,Bool.and_eq_true,decide_eq_true_eq] at H
    have data := axisChord_data (L:=L) hn r (Or.inr rfl) (by dsimp [L,r]; omega) (by dsimp [L]; omega)
    refine ⟨data.1,Finset.mem_singleton_self _,?_,?_⟩
    · change chordMid r (ppos (axisChord r L r)) L ≤ r; rw [data.2.2]
    · change (if chordMid r (ppos (axisChord r L r)) L=0 then 0 else
        if chordMid r (ppos (axisChord r L r)) L=(r:ℤ) then 1 else 2) = 1
      rw [data.2.2]
      simp [show r ≠ 0 by dsimp [r]; omega]
  · let t := L40MS.tau p e P E
    let c := rowColour r t (antiVector p n e N H'-stableVector p n e P E)
    have hc : c<2 := by dsimp [c,rowColour]; split <;> decide
    change L40MS.isVx p n e (.D P E N H') = true at H
    simp only [L40MS.isVx,L40MS.qv,Bool.and_eq_true,decide_eq_true_eq] at H
    have lim := diameter_level_bound row P E
    have odd : t%2=1 := H.2.1
    refine ⟨diamAt_mem hn hc _,Finset.mem_insert_self ..,?_,rfl⟩
    change 0 < 2*wrep r (diamAt r c t)-3
    rw [diamAt_rep hn _ (by omega) (by omega) (by dsimp [t]; omega)]
    omega
  · let β := L40MSQ.beta e a.val I
    let L := (β-a.val)/2
    simp only [L40MSQ.isQVx,L40MS.qv,Bool.and_eq_true,decide_eq_true_eq] at H
    have len : a.val+2*L=β := by dsimp [L,β]; omega
    have data := cap_read hn a.val L H.1.1.1 (by dsimp [L,β]; omega) (by dsimp [β] at len; omega)
    refine ⟨data.1,Finset.mem_insert_self ..,?_,?_⟩
    · change chordMid r (ppos (capChord r a.val L)) L ≤ r
      rw [data.2.2]; dsimp [r,β] at *; omega
    · change (if chordMid r (ppos (capChord r a.val L)) L=0 then 0 else
        if chordMid r (ppos (capChord r a.val L)) L=(r:ℤ) then 1 else 2) = 2
      rw [data.2.2]; split_ifs <;> dsimp [r,β,L] at * <;> omega

private theorem primary_ref {r : ℕ} (hn : 4≤r) (odd : r%2=1) (E : PE) (hE : E ∈ polyElems r)
    (h : primary r E) (h' : primary r (Ref r .S E)) : Ref r .S E = E := by
  cases E with
  | P v L =>
    have hv := (DNM1Aux.p_mem.mp hE).1
    change chordMid r v L ≤ r at h
    change chordMid r (ppos (Ref r .S (.P v L))) L ≤ r at h'
    rw [chordMid_ref hn hv] at h'
    apply (fixed_chord_iff hn hv).mpr
    split at h' <;> omega
  | D v c =>
    have hv := (DNM1Aux.d_mem.mp hE).1
    let t := 2*wrep r (.D v c)-3
    have rep : diamAt r c t = .D v c := diamAt_of_window hn hv
    have bnd := DNM1Aux.rep_bounds hn (.D v c)
    change _ ∧ 2*wrep r (.D v c)+r ≤ 2*(r:ℤ)+2 at bnd
    have odd' : t%2=1 := by dsimp [t]; omega
    change 0<t at h
    have hi : t<r := by dsimp [t]; omega
    rw [← rep,diamAt_ref hn odd _ odd'] at h'
    change 0 < 2*wrep r (diamAt r c (-t))-3 at h'
    rw [diamAt_rep hn _ (by omega) (by omega) (by omega)] at h'
    omega

private theorem same_seed (hb : BIJ) (hp : POLYS) (hz : FZD) (ht : TRANSDIM)
    {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (hn : 4 ≤ L40MS.rk p n e)
    {x y : MSQAux.Vertex p n e} (hx : x ∈ L40MSQ.qverts p n e) (hy : y ∈ L40MSQ.qverts p n e)
    (eq : realize p n e x = realize p n e y) : seed p n e x = seed p n e y := by
  let r := L40MS.rk p n e
  let w := stdRep p n e
  obtain ⟨he,mx,prim,_⟩ := seed_properties row hn x hx
  obtain ⟨hf,my,prim',_⟩ := seed_properties row hn y hy
  let E := (seed p n e x).1
  let F := (seed p n e y).1
  let X := (Theta r E,(seed p n e x).2)
  let Y := (Theta r F,(seed p n e y).2)
  change X ∈ (realize p n e x).val at mx
  change Y ∈ (realize p n e y).val at my
  rw [eq] at mx
  have ha := realize_mem hb hp hz ht row hn y hy
  have val := (g_vertex_orbit hb hp ht hn .S w (stdRep_even row) _ ha Y my).1
  have H : X ∈ ({Y,gAct r .S w Y} : Finset _) := val ▸ mx
  have root : E=F := by
    rcases Finset.mem_insert.mp H with e1|e1
    · exact (hb r hn).2.1 he hf (congrArg Prod.fst e1)
    · have e2 := Finset.mem_singleton.mp e1
      have pol := (hp hb r hn).1 Fold.S F hf
      have e3 : E = Ref r .S F := (hb r hn).2.1 he pol.1 ((congrArg Prod.fst e2).trans pol.2.1)
      exact e3.trans (primary_ref hn (row_rank_odd row) F hf prim' (e3 ▸ prim))
  have cpf := (ht hb hp r hn .S w (stdRep_even row)).1
  have face := (cpf _).mp (Finset.mem_filter.mp (mem_atoms_iff.mp ha)).1
  have e2 := face_singlevalued hb hn _ face mx my (congrArg (Theta r) root)
  have snd_eq : X.2 = Y.2 := congrArg Prod.snd e2
  exact Prod.ext root snd_eq

private theorem stable_inj {p n e : List ℕ} (row : L40MS.IsMSRow p n e) {A B C D}
    (h : stableVector p n e A B = stableVector p n e C D) : A=C ∧ B=D := by
  constructor <;> funext k
  · simpa [poHead,stableVector,joinRow_po,read_digit] using congrArg readDigit (congrFun h (poHead row k))
  · simpa [peHead,stableVector,joinRow_pe,read_digit] using congrArg readDigit (congrFun h (peHead row k))

private theorem anti_inj {p n e : List ℕ} (row : L40MS.IsMSRow p n e) {A B C D}
    (h : antiVector p n e A B = antiVector p n e C D) : A=C ∧ B=D := by
  constructor <;> funext k
  · simpa [noHead,antiVector,joinRow_no,phase,read_digit] using congrArg readDigit (congrFun h (noHead row k))
  · simpa [peHead,antiVector,joinRow_pe,phase,read_digit] using congrArg readDigit (congrFun h (peHead row k))

private theorem scale_inj {r : ℕ} {X Y : Vec r} (h : (2:ℤ) • X = (2:ℤ) • Y) : X=Y := by
  funext i
  simpa using congrFun h i

private theorem seed_F_inj {p n e : List ℕ} (row : L40MS.IsMSRow p n e) {P E P' E'}
    (h : seed p n e (.N (.F P E)) = seed p n e (.N (.F P' E'))) :
    (.N (.F P E) : MSQAux.Vertex p n e) = .N (.F P' E') := by
  obtain ⟨rfl,rfl⟩ := stable_inj row (scale_inj (congrArg Prod.snd h))
  rfl

private theorem seed_T_inj {p n e : List ℕ} (row : L40MS.IsMSRow p n e) {N E N' E'}
    (h : seed p n e (.N (.T N E)) = seed p n e (.N (.T N' E'))) :
    (.N (.T N E) : MSQAux.Vertex p n e) = .N (.T N' E') := by
  obtain ⟨rfl,rfl⟩ := anti_inj row (scale_inj (congrArg Prod.snd h))
  rfl

private theorem seed_D_inj {p n e : List ℕ} (row : L40MS.IsMSRow p n e) {P E N H P' E' N' H'}
    (h : seed p n e (.N (.D P E N H)) = seed p n e (.N (.D P' E' N' H'))) :
    (.N (.D P E N H) : MSQAux.Vertex p n e) = .N (.D P' E' N' H') := by
  let A := stableVector p n e P E
  let B := antiVector p n e N H
  let A' := stableVector p n e P' E'
  let B' := antiVector p n e N' H'
  have eq : B-A = B'-A' := congrArg Prod.snd h
  have eq' := congrArg (spAct (stdRep p n e)) eq
  rw [act_sub,act_sub,stableVector_fixed row P E,stableVector_fixed row P' E',
    antiVector_negated row N H,antiVector_negated row N' H'] at eq'
  change -B-A = -B'-A' at eq'
  have coord (i) : A i = A' i ∧ B i = B' i := by
    have h1 := congrFun eq i
    have h2 := congrFun eq' i
    simp only [Pi.sub_apply,Pi.neg_apply] at h1 h2
    omega
  obtain ⟨rfl,rfl⟩ := stable_inj row (funext fun i => (coord i).1)
  obtain ⟨rfl,rfl⟩ := anti_inj row (funext fun i => (coord i).2)
  rfl

private theorem seed_C_inj {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (hn : 4≤L40MS.rk p n e)
    {a I b J} (ha : .C a I ∈ L40MSQ.qverts p n e) (hb : .C b J ∈ L40MSQ.qverts p n e)
    (h : seed p n e (.C a I) = seed p n e (.C b J)) : (.C a I : MSQAux.Vertex p n e) = .C b J := by
  let r := L40MS.rk p n e
  have pos {z K} (hz : .C z K ∈ L40MSQ.qverts p n e) :
      2*wrep r (seed p n e (.C z K)).1-3 = z.val := by
    let L := (L40MSQ.beta e z.val K-z.val)/2
    have hv := MSQAux.mem_qv.mp hz
    simp only [L40MSQ.isQVx,L40MS.qv,Bool.and_eq_true,decide_eq_true_eq] at hv
    exact (cap_read hn z.val L hv.1.1.1 (by dsimp [L]; omega) (by dsimp [L]; omega)).2.1
  have e1 : a=b := Fin.ext (by
    have z : (a.val:ℤ) = b.val := by rw [← pos ha,← pos hb,h]
    omega)
  have e2 := cap_injective row (scale_inj (congrArg Prod.snd h))
  cases e1; cases e2; rfl

private theorem recover_seed_F {p n e : List ℕ} (row : L40MS.IsMSRow p n e)
    (P E) (y : MSQAux.Vertex p n e)
    (tags : 0 = kind y) (h : seed p n e (.N (.F P E)) = seed p n e y) : (.N (.F P E)) = y := by
  rcases y with (⟨_,_⟩|⟨_,_⟩|⟨_,_,_,_⟩)|⟨_,_⟩
  · exact seed_F_inj row h
  · exact ((by decide : (0 : ℕ) ≠ 1) tags).elim
  · exact ((by decide : (0 : ℕ) ≠ 3) tags).elim
  · exact ((by decide : (0 : ℕ) ≠ 2) tags).elim

private theorem recover_seed_T {p n e : List ℕ} (row : L40MS.IsMSRow p n e)
    (N E) (y : MSQAux.Vertex p n e)
    (tags : 1 = kind y) (h : seed p n e (.N (.T N E)) = seed p n e y) : (.N (.T N E)) = y := by
  rcases y with (⟨_,_⟩|⟨_,_⟩|⟨_,_,_,_⟩)|⟨_,_⟩
  · exact ((by decide : (1 : ℕ) ≠ 0) tags).elim
  · exact seed_T_inj row h
  · exact ((by decide : (1 : ℕ) ≠ 3) tags).elim
  · exact ((by decide : (1 : ℕ) ≠ 2) tags).elim

private theorem recover_seed_D {p n e : List ℕ} (row : L40MS.IsMSRow p n e)
    (P E N H) (y : MSQAux.Vertex p n e)
    (tags : 3 = kind y) (h : seed p n e (.N (.D P E N H)) = seed p n e y) : (.N (.D P E N H)) = y := by
  rcases y with (⟨_,_⟩|⟨_,_⟩|⟨_,_,_,_⟩)|⟨_,_⟩
  · exact ((by decide : (3 : ℕ) ≠ 0) tags).elim
  · exact ((by decide : (3 : ℕ) ≠ 1) tags).elim
  · exact seed_D_inj row h
  · exact ((by decide : (3 : ℕ) ≠ 2) tags).elim

private theorem recover_seed_C {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (hn : 4 ≤ L40MS.rk p n e)
    (a I) (y : MSQAux.Vertex p n e) (hx : .C a I ∈ L40MSQ.qverts p n e) (hy : y ∈ L40MSQ.qverts p n e)
    (tags : 2 = kind y) (h : seed p n e (.C a I) = seed p n e y) : (.C a I) = y := by
  rcases y with (⟨_,_⟩|⟨_,_⟩|⟨_,_,_,_⟩)|⟨_,_⟩
  · exact ((by decide : (2 : ℕ) ≠ 0) tags).elim
  · exact ((by decide : (2 : ℕ) ≠ 1) tags).elim
  · exact ((by decide : (2 : ℕ) ≠ 3) tags).elim
  · exact seed_C_inj row hn hx hy h

private theorem recover_seed {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (hn : 4 ≤ L40MS.rk p n e)
    (x y : MSQAux.Vertex p n e) (hx : x ∈ L40MSQ.qverts p n e) (hy : y ∈ L40MSQ.qverts p n e)
    (tags : kind x = kind y) (h : seed p n e x = seed p n e y) : x = y := by
  rcases x with (⟨P,E⟩|⟨N,E⟩|⟨P,E,N,H⟩)|⟨a,I⟩
  · exact recover_seed_F row P E y tags h
  · exact recover_seed_T row N E y tags h
  · exact recover_seed_D row P E N H y tags h
  · exact recover_seed_C row hn a I y hx hy tags h

theorem realize_inj (hb : BIJ) (hp : POLYS) (hz : FZD) (ht : TRANSDIM)
    {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (hn : 4 ≤ L40MS.rk p n e) :
    Set.InjOn (realize p n e) ↑(L40MSQ.qverts p n e) := by
  intro x hx y hy eq
  have h := same_seed hb hp hz ht row hn hx hy eq
  have kinds : kind x = kind y := by
    let r := L40MS.rk p n e
    have same : geomKind r (seed p n e x).1 = geomKind r (seed p n e y).1 :=
      congrArg (fun q : PE × Vec r => geomKind r q.1) h
    exact (seed_properties row hn x hx).2.2.2.symm.trans
      (same.trans (seed_properties row hn y hy).2.2.2)
  exact recover_seed row hn x y hx hy kinds h

private theorem uncrossed_linear {n L M : ℕ} (hn : 4 ≤ n) (hL : 2≤L ∧ L≤n-1)
    (hM : 2≤M ∧ M≤n-1) (a b : ℤ)
    (bound : -(2*(n:ℤ)) ≤ (2*b+M)-(2*a+L) ∧ (2*b+M)-(2*a+L) ≤ 2*n) :
    cross n (a,a+L) (b,b+M) = false ↔
      (a ≤ b ∧ b+M ≤ a+L) ∨ (b ≤ a ∧ a+L ≤ b+M) ∨ b+M ≤ a ∨ a+L ≤ b := by
  have red (z : ℤ) (lo : (L:ℤ)-2*n < z) (hi : z < 2*n) :
      z%(2*(n:ℤ)) = if z<0 then z+2*n else z := by
    split
    next h =>
      calc
        _ = (z+2*n)%(2*(n:ℤ)) := by simp
        _ = _ := Int.emod_eq_of_lt (by omega) (by omega)
    next h => exact Int.emod_eq_of_lt (by omega) hi
  have d := red (b-a) (by omega) (by omega)
  have e := red (b+M-a) (by omega) (by omega)
  have len : (L:ℤ)%(2*(n:ℤ)) = L := Int.emod_eq_of_lt (by omega) (by omega)
  have form (a b : ℤ) : Int.emod a b = a%b := rfl
  simp only [cross,inArc,outArc,form,add_sub_cancel_left,len,d,e]
  split_ifs <;> simp <;> omega

private theorem aligned_mod (n : ℕ) (E G : PE) (s t : Bool) :
    DNM4AAux.aligned n E G s t ≡ DNM4AAux.sideStart n G t [ZMOD 2*(n:ℤ)] := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨if s=t then 0 else if s then
    (if DNM4AAux.center n G ≤ DNM4AAux.center n E then -1 else 0) else
    (if DNM4AAux.center n G ≤ DNM4AAux.center n E then 0 else 1),?_⟩
  cases s <;> cases t <;> by_cases h : DNM4AAux.center n G ≤ DNM4AAux.center n E <;>
    simp [DNM4AAux.aligned,DNM4AAux.sideStart,DNM4AAux.off,DNM4AAux.offset,h] <;> ring

private theorem lift_side {n : ℕ} (E : PE) (a : ℤ) (h : wrep n E ≡ a [ZMOD (n:ℤ)]) :
    ∃ s : Bool, DNM4AAux.sideStart n E s ≡ a [ZMOD 2*(n:ℤ)] := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp h
  by_cases even : k%2=0
  · refine ⟨false,Int.modEq_iff_dvd.mpr ⟨k/2,?_⟩⟩
    change a-(wrep n E+0) = _
    rw [add_zero,hk]
    nth_rw 1 [show k=2*(k/2) by omega]
    ring
  · refine ⟨true,Int.modEq_iff_dvd.mpr ⟨k/2,?_⟩⟩
    change a-(wrep n E+n) = _
    calc
      _ = (a-wrep n E)-n := by ring
      _ = (n:ℤ)*k-n := by rw [hk]
      _ = _ := by nth_rw 1 [show k=2*(k/2)+1 by omega]; ring

private theorem raw_chord_lift {n v L : ℕ} {g : ℤ × ℤ} (h : g ∈ chords n (.P v L)) :
    ∃ a : ℤ, ∃ s : Bool, g = (a,a+L) ∧ DNM4AAux.sideStart n (.P v L) s ≡ a [ZMOD 2*(n:ℤ)] := by
  have eq := DNM1Aux.rep_mod n (.P v L)
  change wrep n (.P v L)%n = (v:ℤ)%n at eq
  simp only [chords,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · obtain ⟨s,hs⟩ := lift_side (.P v L) v eq
    exact ⟨_,s,rfl,hs⟩
  · obtain ⟨s,hs⟩ := lift_side (n:=n) (.P v L) ((v:ℤ)+n) (by simpa [Int.ModEq] using eq)
    exact ⟨_,s,rfl,hs⟩

private def NestedOrDisjoint {n : ℕ} (E G : PE) := ∀ s t : Bool,
  far n G t ⊆ far n E s ∨ far n E s ⊆ far n G t ∨ Disjoint (far n G t) (far n E s)

private theorem nested_compatible {n v u L M : ℕ} (hn : 4 ≤ n) (hL : 2≤L ∧ L≤n-1)
    (hM : 2≤M ∧ M≤n-1) (lam : NestedOrDisjoint (n:=n) (.P v L) (.P u M)) :
    polyCompat n (.P v L) (.P u M) = true := by
  let E := PE.P v L
  let G := PE.P u M
  simp only [polyCompat,List.all_eq_true,Bool.not_eq_true']
  intro g hg z hz
  obtain ⟨a,s,rfl,hs⟩ := raw_chord_lift hg
  obtain ⟨b,t,rfl,ht⟩ := raw_chord_lift hz
  have boxes := DNM4AAux.boxes (E:=E) (F:=G) hn hL hM s t
  have h := lam s t
  rw [boxes.1,boxes.2.1,boxes.2.2] at h
  rw [← DNM4AAux.cross_congr (L:=L) (M:=M) hs ((aligned_mod n E G s t).trans ht)]
  exact (uncrossed_linear hn hL hM _ _ (DNM4AAux.placement hn E G s t)).mpr h

private theorem ldisj_comm {r : ℕ} {A B : Vec r} : ldisj A B ↔ ldisj B A := by
  suffices h : ∀ X Y : Vec r, ldisj X Y → ldisj Y X from ⟨h A B,h B A⟩
  intro X Y hx i hi eq
  exact hx i (eq ▸ hi) eq.symm

def side {r : ℕ} (s : Bool) (X : Vec r) := lab ((2:ℤ) • X) s

private theorem side_false {r : ℕ} (X : Vec r) : side false X = X := by
  funext i
  simp [side,lab]

private theorem side_true {r : ℕ} (X : Vec r) : side true X = -X := by
  funext i
  simp [side,lab]

private def chordTests {r : ℕ} (E G : PE) (X Y : Vec r) :=
  ∀ s t : Bool,
    (far r E s ⊆ far r G t → lsub (side s X) (side t Y)) ∧
    (far r G t ⊆ far r E s → lsub (side t Y) (side s X)) ∧
    (Disjoint (far r E s) (far r G t) → ldisj (side s X) (side t Y))

private theorem chord_pair_face_iff (hb : BIJ) (hp : POLYS) (hz : FZD) {r v u L M : ℕ}
    (hn : 4≤r) (hE : PE.P v L ∈ polyElems r) (hG : PE.P u M ∈ polyElems r) (diff : PE.P v L ≠ .P u M)
    (X Y : Vec r) (sx : Signed X) (sy : Signed Y) (cx : supportSize X = L-1) (cy : supportSize Y = M-1) :
    IsFace r {(Theta r (.P v L),(2:ℤ) • X),(Theta r (.P u M),(2:ℤ) • Y)} ↔
      NestedOrDisjoint (n:=r) (.P v L) (.P u M) ∧ chordTests (.P v L) (.P u M) X Y := by
  let E := PE.P v L
  let G := PE.P u M
  let f : Finset PE := {E,G}
  let y (D : PE) := if D=E then (2:ℤ) • X else (2:ℤ) • Y
  have eh : E ∈ f := by simp [f]
  have gh : G ∈ f := by simp [f]
  have sub : f ⊆ polyElems r := Finset.insert_subset_iff.mpr ⟨hE,Finset.singleton_subset_iff.mpr hG⟩
  have ch : ∀ z ∈ f, isChord z=true := by simp [f,E,G,isChord]
  have yE : y E = (2:ℤ) • X := if_pos rfl
  have yG : y G = (2:ℤ) • Y := if_neg diff.symm
  have cfgEq : cfg r f y = {(Theta r E,(2:ℤ) • X),(Theta r G,(2:ℤ) • Y)} := by simp [cfg,f,yE,yG]
  rw [← cfgEq]
  constructor
  · intro face
    have comp := compatible_of_face hb hn sub y face
    have H := ((unitProof_VECC hb hp hz r hn f sub ch comp y).mp face).2
    refine ⟨fun s t => DNM4AAux.laminar hz hn sub ch comp eh gh s t,?_⟩
    intro s t
    have h1 := H E eh G gh s t
    have h2 := H G gh E eh t s
    rw [yE,yG] at h1 h2
    exact ⟨h2.1,h1.1,h2.2⟩
  · rintro ⟨lam,test⟩
    have comp : IsCompat r f := by
      intro D hm F hF ne
      apply (hz r hn D (sub hm) F (sub hF) ne).mpr
      simp only [f,Finset.mem_insert,Finset.mem_singleton] at hm hF
      rcases hm with rfl|rfl <;> rcases hF with rfl|rfl
      · contradiction
      · exact nested_compatible hn (DNM1Aux.p_mem.mp hE).2 (DNM1Aux.p_mem.mp hG).2 lam
      · apply nested_compatible hn (DNM1Aux.p_mem.mp hG).2 (DNM1Aux.p_mem.mp hE).2
        intro s t
        rcases lam t s with h|h|h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h.symm)
      · contradiction
    apply (unitProof_VECC hb hp hz r hn f sub ch comp y).mpr
    constructor
    · intro D hm
      simp only [f,Finset.mem_insert,Finset.mem_singleton] at hm
      rcases hm with rfl|rfl
      · rw [yE]
        refine ⟨fun i => ?_,by simpa [supportSize,E,plen] using cx⟩
        rcases sx i with h|h|h <;> simp [h]
      · rw [yG]
        refine ⟨fun i => ?_,by simpa [supportSize,G,plen] using cy⟩
        rcases sy i with h|h|h <;> simp [h]
    · intro D hm F hF s t
      simp only [f,Finset.mem_insert,Finset.mem_singleton] at hm hF
      rcases hm with rfl|rfl <;> rcases hF with rfl|rfl
      · exact singleton_L2 (v:=v) hn (DNM1Aux.p_mem.mp hE).2 y E (Finset.mem_singleton_self _) E (Finset.mem_singleton_self _) s t
      · rw [yE,yG]
        exact ⟨(test s t).2.1,fun h => ldisj_comm.mp ((test s t).2.2 h.symm)⟩
      · rw [yE,yG]
        exact ⟨(test t s).1,(test t s).2.2⟩
      · exact singleton_L2 (v:=u) hn (DNM1Aux.p_mem.mp hG).2 y G (Finset.mem_singleton_self _) G (Finset.mem_singleton_self _) s t

private theorem concentric_relations {r v u L M : ℕ} (hn : 4 ≤ r)
    (hL : 2≤L ∧ L≤r-1) (hM : 2≤M ∧ M≤r-1) (smaller : L<M)
    (center : DNM4AAux.center r (.P v L) = DNM4AAux.center r (.P u M)) (s t : Bool) :
    let E := PE.P v L
    let G := PE.P u M
    (far r E s ⊆ far r G t ↔ s=t) ∧ ¬far r G t ⊆ far r E s ∧
      (Disjoint (far r E s) (far r G t) ↔ s≠t) := by
  let E := PE.P v L
  let G := PE.P u M
  have box := DNM4AAux.boxes (E:=E) (F:=G) hn hL hM s t
  have ce : 2*wrep r E+L = 2*wrep r G+M := center
  change (far r E s ⊆ far r G t ↔ s=t) ∧ _ ∧ (Disjoint (far r E s) (far r G t) ↔ _)
  rw [box.2.2,box.1,disjoint_comm,box.2.1]
  change DNM4AAux.center r E = DNM4AAux.center r G at center
  cases s <;> cases t <;>
    simp [DNM4AAux.aligned,DNM4AAux.off,DNM4AAux.offset,DNM4AAux.sideStart,center,E,G,plen] at * <;> omega

private theorem concentric_face (hb : BIJ) (hp : POLYS) (hz : FZD) {r v u L M : ℕ} (hn : 4≤r)
    (hE : PE.P v L ∈ polyElems r) (hG : PE.P u M ∈ polyElems r) (smaller : L<M)
    (center : DNM4AAux.center r (.P v L) = DNM4AAux.center r (.P u M))
    (X Y : Vec r) (sx : Signed X) (sy : Signed Y) (cx : supportSize X = L-1) (cy : supportSize Y = M-1) :
    IsFace r {(Theta r (.P v L),(2:ℤ) • X),(Theta r (.P u M),(2:ℤ) • Y)} ↔ lsub X Y := by
  have diff : PE.P v L ≠ .P u M := by intro eq; cases eq; omega
  have boxes := concentric_relations hn (DNM1Aux.p_mem.mp hE).2 (DNM1Aux.p_mem.mp hG).2 smaller center
  rw [chord_pair_face_iff hb hp hz hn hE hG diff X Y sx sy cx cy]
  constructor
  · rintro ⟨_,test⟩
    have h := (test false false).1 ((boxes false false).1.mpr rfl)
    simpa only [side_false] using h
  · intro h
    constructor
    · intro s t
      by_cases eq : s=t
      · exact Or.inr (Or.inl ((boxes s t).1.mpr eq))
      · exact Or.inr (Or.inr (((boxes s t).2.2.mpr eq).symm))
    · intro s t
      refine ⟨?_,fun sub => ((boxes s t).2.1 sub).elim,?_⟩
      · intro sub i hi
        obtain rfl := (boxes s t).1.mp sub
        cases s <;> simp [side,lab] at hi ⊢ <;> exact h i hi
      · intro dis i hi
        have ne := (boxes s t).2.2.mp dis
        cases s <;> cases t <;> simp_all [side,lab] <;>
          have := h i (by assumption) <;> omega

private theorem supportSize_mono {r} {X Y : Vec r} (h : lsub X Y) : supportSize X ≤ supportSize Y := by
  apply Finset.card_le_card
  intro j hj
  have nz := (Finset.mem_filter.mp hj).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(h j nz).symm ▸ nz⟩

private theorem digit_incl (d e : Option Bool) : (digit d ≠ 0 → digit e = digit d) ↔ d=none ∨ d=e := by
  rcases d with _|(_|_) <;> rcases e with _|(_|_) <;> decide

private theorem stable_incl {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (P E P' E') :
    lsub (stableVector p n e P E) (stableVector p n e P' E') ↔
      L40MS.incl P P' = true ∧ L40MS.incl E E' = true := by
  simp only [L40MS.incl,decide_eq_true_eq]
  constructor
  · intro h
    constructor
    · intro k; apply (digit_incl ..).mp; simpa [poHead,stableVector,joinRow_po] using h (poHead row k)
    · intro k; apply (digit_incl ..).mp; simpa [peHead,stableVector,joinRow_pe] using h (peHead row k)
  · rintro ⟨po,pe⟩ j
    rcases every_row_cell p n e j with ⟨k,i,rfl⟩ | ⟨k,i,rfl⟩ | ⟨k,i,rfl⟩
    · simpa [stableVector,joinRow_po] using (digit_incl ..).mpr (po k)
    · simp [stableVector,joinRow_no]
    · simpa [stableVector,joinRow_pe] using (digit_incl ..).mpr (pe k)

private theorem anti_incl {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (N E N' E') :
    lsub (antiVector p n e N E) (antiVector p n e N' E') ↔
      L40MS.incl N N' = true ∧ L40MS.incl E E' = true := by
  simp only [L40MS.incl,decide_eq_true_eq]
  constructor
  · intro h
    constructor
    · intro k; apply (digit_incl ..).mp; simpa [noHead,antiVector,joinRow_no,phase] using h (noHead row k)
    · intro k; apply (digit_incl ..).mp; simpa [peHead,antiVector,joinRow_pe,phase] using h (peHead row k)
  · rintro ⟨no,pe⟩ j
    rcases every_row_cell p n e j with ⟨k,i,rfl⟩ | ⟨k,i,rfl⟩ | ⟨k,i,rfl⟩
    · simp [antiVector,joinRow_po]
    · by_cases odd : i.val%2=1 <;>
        simpa [antiVector,joinRow_no,phase,odd] using (digit_incl ..).mpr (no k)
    · by_cases odd : i.val%2=1 <;>
        simpa [antiVector,joinRow_pe,phase,odd] using (digit_incl ..).mpr (pe k)

private theorem same_axis_face (hb : BIJ) (hp : POLYS) (hz : FZD) {r L M : ℕ} (hn : 4≤r) (t : ℤ)
    (axis : t=0 ∨ t=r) (hL : 2≤L ∧ L≤r-1) (hM : 2≤M ∧ M≤r-1)
    (pL : (3+t-L)%2=0) (pM : (3+t-M)%2=0)
    (X Y : Vec r) (sx : Signed X) (sy : Signed Y) (cx : supportSize X=L-1) (cy : supportSize Y=M-1)
    (di : L=M → X≠Y) :
    IsFace r {(Theta r (axisChord r L t),(2:ℤ) • X),(Theta r (axisChord r M t),(2:ℤ) • Y)} ↔
      L≠M ∧ (lsub X Y ∨ lsub Y X) := by
  obtain ⟨he,_,mE⟩ := axisChord_data hn t axis pL hL
  obtain ⟨hg,_,mG⟩ := axisChord_data hn t axis pM hM
  let v := ppos (axisChord r L t)
  let u := ppos (axisChord r M t)
  have ce : DNM4AAux.center r (.P v L) = DNM4AAux.center r (.P u M) := by
    change DNM4AAux.center r (axisChord r L t) = DNM4AAux.center r (axisChord r M t)
    change 2*wrep r (axisChord r L t)+L-3 = t at mE
    change 2*wrep r (axisChord r M t)+M-3 = t at mG
    change 2*wrep r (axisChord r L t)+L = 2*wrep r (axisChord r M t)+M
    omega
  rcases lt_trichotomy L M with less|rfl|greater
  · refine (concentric_face hb hp hz hn he hg less ce X Y sx sy cx cy).trans ?_
    have no : ¬ lsub Y X := fun h => by have := supportSize_mono h; omega
    simp [less.ne,no]
  · simp only [ne_eq,not_true_eq_false,false_and,iff_false]
    intro h
    have eq := face_singlevalued hb hn _ h (Finset.mem_insert_self ..)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) rfl
    exact di rfl (scale_inj (congrArg Prod.snd eq))
  · rw [Finset.pair_comm]
    refine (concentric_face hb hp hz hn hg he greater ce.symm Y X sy sx cy cx).trans ?_
    have no : ¬ lsub X Y := fun h => by have := supportSize_mono h; omega
    simp [greater.ne.symm,no]

private theorem realized_edge_iff (hb : BIJ) (hp : POLYS) (hz : FZD) (ht : TRANSDIM)
    {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (hn : 4≤L40MS.rk p n e)
    {x y : MSQAux.Vertex p n e} (hx : x∈L40MSQ.qverts p n e) (hy : y∈L40MSQ.qverts p n e) :
    {realize p n e x,realize p n e y} ∈ Kc _ Fold.S (stdRep p n e) ↔
      IsFace _ ((realize p n e x).val ∪ (realize p n e y).val) := by
  classical
  have ax := realize_mem hb hp hz ht row hn x hx
  have ay := realize_mem hb hp hz ht row hn y hy
  have cpf := (ht hb hp _ hn Fold.S _ (stdRep_even row)).1
  rw [mem_Kc_iff,cpf]
  simp [Finset.insert_subset_iff,ax,ay]

private theorem FF_edge (hb : BIJ) (hp : POLYS) (hz : FZD) (ht : TRANSDIM)
    {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (hn : 4≤L40MS.rk p n e) (P E P' E')
    (hx : .N (.F P E) ∈ L40MSQ.qverts p n e) (hy : .N (.F P' E') ∈ L40MSQ.qverts p n e)
    (ne : (.N (.F P E) : MSQAux.Vertex p n e) ≠ .N (.F P' E')) :
    {realize p n e (.N (.F P E)),realize p n e (.N (.F P' E'))} ∈ Kc _ Fold.S (stdRep p n e) ↔
      L40MSQ.qadj p n e (.N (.F P E)) (.N (.F P' E')) = true := by
  rw [realized_edge_iff hb hp hz ht row hn hx hy]
  let r := L40MS.rk p n e
  have good {A B} (h : .N (.F A B) ∈ L40MSQ.qverts p n e) :
      let L := L40MS.levF p e A B
      (2≤L ∧ L≤r-1) ∧ (3+(0:ℤ)-L)%2=0 ∧ supportSize (stableVector p n e A B) = L-1 := by
    have v := MSQAux.mem_qv.mp h
    simp only [L40MSQ.isQVx,L40MS.isVx,L40MS.qv,Bool.and_eq_true,decide_eq_true_eq] at v
    exact ⟨⟨by omega,by dsimp [r]; omega⟩,by omega,by simp [L40MS.levF,stable_size]⟩
  have a := good hx
  have b := good hy
  have di (h : L40MS.levF p e P E = L40MS.levF p e P' E') : stableVector p n e P E ≠ stableVector p n e P' E' := by
    intro eq
    obtain ⟨rfl,rfl⟩ := stable_inj row eq
    exact ne rfl
  simp only [realize,Finset.singleton_union]
  rw [same_axis_face hb hp hz hn 0 (Or.inl rfl) a.1 b.1 a.2.1 b.2.1 _ _
    (stableVector_signed p n e P E) (stableVector_signed p n e P' E') a.2.2 b.2.2 di,stable_incl row,stable_incl row]
  have flip : L40MS.levF p e P' E' ≠ L40MS.levF p e P E ↔
      L40MS.levF p e P E ≠ L40MS.levF p e P' E' := ne_comm
  simp only [L40MSQ.qadj,L40MS.adj,L40MS.rule,Bool.or_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',decide_eq_false_iff_not,flip]
  tauto

private theorem TT_edge (hb : BIJ) (hp : POLYS) (hz : FZD) (ht : TRANSDIM)
    {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (hn : 4≤L40MS.rk p n e) (N E N' E')
    (hx : .N (.T N E) ∈ L40MSQ.qverts p n e) (hy : .N (.T N' E') ∈ L40MSQ.qverts p n e)
    (ne : (.N (.T N E) : MSQAux.Vertex p n e) ≠ .N (.T N' E')) :
    {realize p n e (.N (.T N E)),realize p n e (.N (.T N' E'))} ∈ Kc _ Fold.S (stdRep p n e) ↔
      L40MSQ.qadj p n e (.N (.T N E)) (.N (.T N' E')) = true := by
  rw [realized_edge_iff hb hp hz ht row hn hx hy]
  let r := L40MS.rk p n e
  have good {A B} (h : .N (.T A B) ∈ L40MSQ.qverts p n e) :
      let L := L40MS.levT n e A B
      (2≤L ∧ L≤r-1) ∧ (3+(r:ℤ)-L)%2=0 ∧ supportSize (antiVector p n e A B) = L-1 := by
    have v := MSQAux.mem_qv.mp h
    simp only [L40MSQ.isQVx,L40MS.isVx,L40MS.qv,Bool.and_eq_true,decide_eq_true_eq] at v
    exact ⟨⟨by omega,by dsimp [r]; omega⟩,by dsimp [r]; omega,by simp [L40MS.levT,anti_size]⟩
  have a := good hx
  have b := good hy
  have di (h : L40MS.levT n e N E = L40MS.levT n e N' E') : antiVector p n e N E ≠ antiVector p n e N' E' := by
    intro eq
    obtain ⟨rfl,rfl⟩ := anti_inj row eq
    exact ne rfl
  simp only [realize,Finset.singleton_union]
  rw [same_axis_face hb hp hz hn r (Or.inr rfl) a.1 b.1 a.2.1 b.2.1 _ _
    (antiVector_signed p n e N E) (antiVector_signed p n e N' E') a.2.2 b.2.2 di,anti_incl row,anti_incl row]
  have flip : L40MS.levT n e N' E' ≠ L40MS.levT n e N E ↔
      L40MS.levT n e N E ≠ L40MS.levT n e N' E' := ne_comm
  simp only [L40MSQ.qadj,L40MS.adj,L40MS.rule,Bool.or_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',decide_eq_false_iff_not,flip]
  tauto

private theorem axis_relations {r v u L M : ℕ} (hn : 4 ≤ r)
    (hL : 2≤L ∧ L≤r-1) (hM : 2≤M ∧ M≤r-1)
    (center : DNM4AAux.center r (.P u M) = DNM4AAux.center r (.P v L) + r) (s t : Bool) :
    let E := PE.P v L
    let G := PE.P u M
    ¬far r E s ⊆ far r G t ∧ ¬far r G t ⊆ far r E s ∧
      (Disjoint (far r E s) (far r G t) ↔ L+M≤r) := by
  let E := PE.P v L
  let G := PE.P u M
  have box := DNM4AAux.boxes (E:=E) (F:=G) hn hL hM s t
  have ce : 2*wrep r G+M = 2*wrep r E+L+r := center
  change DNM4AAux.center r G = DNM4AAux.center r E + r at center
  have nle : ¬ DNM4AAux.center r G ≤ DNM4AAux.center r E := by omega
  change (¬far r E s ⊆ far r G t) ∧ _ ∧ (Disjoint (far r E s) (far r G t) ↔ _)
  rw [box.2.2,box.1,disjoint_comm,box.2.1]
  cases s <;> cases t <;>
    simp [DNM4AAux.aligned,DNM4AAux.off,DNM4AAux.offset,DNM4AAux.sideStart,nle] <;>
    change _ at ce <;> dsimp [E,G,plen] at * <;> omega

private theorem side_disj_iff {r : ℕ} (X Y : Vec r) (sx : Signed X) (sy : Signed Y) :
    (∀ s t : Bool, ldisj (side s X) (side t Y)) ↔ ∀ i, X i=0 ∨ Y i=0 := by
  constructor
  · intro h i
    have a := h false false i
    have b := h false true i
    simp [side,lab] at a b
    have := sx i
    have := sy i
    omega
  · intro h s t i hi
    rcases h i with eq|eq <;> cases s <;> cases t <;>
      simp_all [side,lab,ne_comm]

private theorem mixed_disj {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (A P B Q) :
    (∀ i, stableVector p n e A P i = 0 ∨ antiVector p n e B Q i = 0) ↔ L40MS.disj P Q = true := by
  simp only [L40MS.disj,decide_eq_true_eq]
  constructor
  · intro h k
    have hh := h (peHead row k)
    rcases a : P k with _|(_|_) <;> rcases b : Q k with _|(_|_) <;>
      simp_all [peHead,stableVector,antiVector,joinRow_pe,digit,phase]
  · intro h j
    rcases every_row_cell p n e j with ⟨k,i,rfl⟩ | ⟨k,i,rfl⟩ | ⟨k,i,rfl⟩
    · simp [antiVector,joinRow_po]
    · simp [stableVector,joinRow_no]
    · rcases h k with eq|eq <;> simp [stableVector,antiVector,joinRow_pe,eq,digit]

private theorem FT_edge (hb : BIJ) (hp : POLYS) (hz : FZD) (ht : TRANSDIM)
    {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (hn : 4≤L40MS.rk p n e) (P E N H)
    (hx : .N (.F P E) ∈ L40MSQ.qverts p n e) (hy : .N (.T N H) ∈ L40MSQ.qverts p n e) :
    {realize p n e (.N (.F P E)),realize p n e (.N (.T N H))} ∈ Kc _ Fold.S (stdRep p n e) ↔
      L40MSQ.qadj p n e (.N (.F P E)) (.N (.T N H)) = true := by
  let r := L40MS.rk p n e
  let L := L40MS.levF p e P E
  let M := L40MS.levT n e N H
  let D := axisChord r L 0
  let G := axisChord r M r
  let X := stableVector p n e P E
  let Y := antiVector p n e N H
  have vx := MSQAux.mem_qv.mp hx
  have vy := MSQAux.mem_qv.mp hy
  simp only [L40MSQ.isQVx,L40MS.isVx,L40MS.qv,Bool.and_eq_true,decide_eq_true_eq] at vx vy
  have hL : 2≤L ∧ L≤r-1 := by dsimp [L,r]; omega
  have hM : 2≤M ∧ M≤r-1 := by dsimp [M,r]; omega
  obtain ⟨he,_,mE⟩ := axisChord_data hn (0:ℤ) (Or.inl rfl) (L:=L) (by dsimp [L]; omega) hL
  obtain ⟨hg,_,mG⟩ := axisChord_data hn (r:ℤ) (Or.inr rfl) (L:=M) (by dsimp [M,r]; omega) hM
  change 2*wrep r D+L-3=0 at mE
  change 2*wrep r G+M-3=r at mG
  have center : DNM4AAux.center r G = DNM4AAux.center r D + r := by
    change 2*wrep r G+M = 2*wrep r D+L+r; omega
  have diff : D ≠ G := by
    intro eq
    rw [eq] at center
    have pos : 0<r := by dsimp [r]; omega
    omega
  have b := axis_relations (v:=ppos D) (u:=ppos G) hn hL hM center
  have sx := stableVector_signed p n e P E
  have sy := antiVector_signed p n e N H
  have szX : supportSize X = L-1 := by simp [X,L,L40MS.levF,stable_size]
  have szY : supportSize Y = M-1 := by simp [Y,M,L40MS.levT,anti_size]
  rw [realized_edge_iff hb hp hz ht row hn hx hy]
  simp only [realize,Finset.singleton_union]
  refine (chord_pair_face_iff hb hp hz hn he hg diff X Y sx sy szX szY).trans ?_
  simp only [L40MSQ.qadj,L40MS.adj,L40MS.rule,Bool.or_false,Bool.and_eq_true,decide_eq_true_eq]
  change (NestedOrDisjoint (n:=r) D G ∧ chordTests D G X Y) ↔ L+M≤r ∧ L40MS.disj E H = true
  constructor
  · rintro ⟨lam,test⟩
    have one := b false false
    have dis := ((lam false false).resolve_left one.2.1).resolve_left one.1
    have le := one.2.2.mp dis.symm
    refine ⟨le,(mixed_disj row P E N H).mp ?_⟩
    exact (side_disj_iff X Y sx sy).mp fun s t => (test s t).2.2 ((b s t).2.2.mpr le)
  · rintro ⟨le,dj⟩
    have four := (side_disj_iff X Y sx sy).mpr ((mixed_disj row P E N H).mpr dj)
    exact ⟨fun s t => Or.inr (Or.inr (((b s t).2.2.mpr le).symm)),
      fun s t => ⟨fun h => ((b s t).1 h).elim,fun h => ((b s t).2.1 h).elim,fun _ => four s t⟩⟩

private theorem point_pair_iff (hb : BIJ) {r : ℕ} (hn : 4≤r) (E G : PE) (hE : E∈polyElems r)
    (hG : G∈polyElems r) (X Y : Vec r) :
    IsFace r {(Theta r E,X),(Theta r G,Y)} ↔ IsCompat r {E,G} ∧
      ∃ u : SPerm r, IsEven u ∧ spAct u (xtwo r E) = X ∧ spAct u (xtwo r G) = Y := by
  constructor
  · rintro ⟨f,hf,hc,u,hu,eq⟩
    have read (D : PE) (Z : Vec r) (hd : D∈polyElems r) (hm : (Theta r D,Z) ∈ sigma r f u) :
        D∈f ∧ spAct u (xtwo r D) = Z := by
      obtain ⟨D',hD',h⟩ := Finset.mem_image.mp hm
      have same : D'=D := (hb r hn).2.1 (hf hD') hd (congrArg Prod.fst h)
      subst D'
      exact ⟨hD',congrArg Prod.snd h⟩
    have h1 := read E X hE (by rw [← eq]; simp)
    have h2 := read G Y hG (by rw [← eq]; simp)
    have sub : ({E,G}:Finset PE) ⊆ f := Finset.insert_subset_iff.mpr ⟨h1.1,Finset.singleton_subset_iff.mpr h2.1⟩
    exact ⟨fun D hm F hF => hc D (sub hm) F (sub hF),u,hu,h1.2,h2.2⟩
  · rintro ⟨hc,u,hu,h₁,h₂⟩
    exact ⟨{E,G},Finset.insert_subset_iff.mpr ⟨hE,Finset.singleton_subset_iff.mpr hG⟩,hc,u,hu,
      by simp [sigma,h₁,h₂]⟩

private theorem edge_point_tests (hb : BIJ) (hp : POLYS) (hz : FZD) (ht : TRANSDIM)
    {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (hn : 4≤L40MS.rk p n e)
    {x y : MSQAux.Vertex p n e} (hx : x∈L40MSQ.qverts p n e) (hy : y∈L40MSQ.qverts p n e) :
    {realize p n e x,realize p n e y} ∈ Kc _ Fold.S (stdRep p n e) ↔
      ∀ a ∈ (realize p n e x).val, ∀ b ∈ (realize p n e y).val, IsFace _ {a,b} := by
  rw [realized_edge_iff hb hp hz ht row hn hx hy]
  have cpf := (ht hb hp _ hn Fold.S _ (stdRep_even row)).1
  have face (q) (hq : q∈L40MSQ.qverts p n e) := (cpf _).mp
    (Finset.mem_filter.mp (mem_atoms_iff.mp (realize_mem hb hp hz ht row hn q hq))).1
  constructor
  · intro f a ha b hB
    exact (concrete_flag hb hp hz hn _).mp f a (Finset.mem_union_left _ ha) b (Finset.mem_union_right _ hB)
  · intro tests
    apply (concrete_flag hb hp hz hn _).mpr
    intro a ha b hB
    rcases Finset.mem_union.mp ha with ha|ha <;> rcases Finset.mem_union.mp hB with hB|hB
    · exact (concrete_flag hb hp hz hn _).mp (face x hx) a ha b hB
    · exact tests a ha b hB
    · rw [Finset.pair_comm]; exact tests b hB a ha
    · exact (concrete_flag hb hp hz hn _).mp (face y hy) a ha b hB

private theorem full_partial_transport {r : ℕ} (a b A B : Vec r) (ha : fullSigns a) (hA : fullSigns A) :
    (∃ u : SPerm r, IsEven u ∧ spAct u a = A ∧ spAct u b = B) ↔
      nneg a % 2 = nneg A % 2 ∧ ∀ k : ℤ,
        (Finset.univ.filter fun i => a i * b i = k).card = (Finset.univ.filter fun i => A i * B i = k).card := by
  classical
  constructor
  · rintro ⟨u,hu,rfl,rfl⟩
    refine ⟨((DNM4BAux.parity_iff u _ ha).mpr hu).symm,?_⟩
    intro k
    have eq : (Finset.univ.filter fun i => spAct u a i * spAct u b i = k) =
        (Finset.univ.filter fun i => a i * b i = k).map u.1.toEmbedding := by
      ext j
      cases h : u.2 j <;> simp [spAct,h,Finset.mem_map_equiv]
    rw [eq,Finset.card_map]
  · rintro ⟨par,counts⟩
    obtain ⟨π,hπ⟩ := DNM4AAux.matchFibers (fun i => a i * b i) (fun i => A i * B i) counts
    let u : SPerm r := (π,fun i => decide (a (π.symm i) ≠ A i))
    have pair (j : Fin r) : spAct u a j = A j ∧ spAct u b j = B j := by
      have eq := hπ (π.symm j)
      rw [Equiv.apply_symm_apply] at eq
      rcases ha (π.symm j) with h|h <;> rcases hA j with hg|hg <;>
        simp [u,spAct,h,hg] at eq ⊢ <;> omega
    have first := funext fun j => (pair j).1
    refine ⟨u,(DNM4BAux.parity_iff u a ha).mp ?_,first,funext fun j => (pair j).2⟩
    rw [first,par]

private theorem diameter_points_iff (hb : BIJ) (hz : FZD) {r v z c d : ℕ} (hn : 4≤r)
    (he : PE.D v c ∈ polyElems r) (hg : PE.D z d ∈ polyElems r) (X Y : Vec r)
    (sx : fullSigns X) (sy : fullSigns Y) (px : nneg (xtwo r (.D v c))%2=nneg X%2) :
    IsFace r {(Theta r (.D v c),X),(Theta r (.D z d),Y)} ↔
      (v=z ∨ c=d) ∧ (differences (xtwo r (.D v c)) (xtwo r (.D z d))).card = (differences X Y).card := by
  let E := PE.D v c
  let G := PE.D z d
  have comp : IsCompat r {E,G} ↔ v=z ∨ c=d := by
    constructor
    · intro h
      by_cases ev : v=z
      · exact Or.inl ev
      · have diff : E≠G := fun eq => ev (congrArg ppos eq)
        have pc := (hz r hn E he G hg diff).mp (h E (by simp) G (by simp) diff)
        simpa [E,G,polyCompat,ev] using pc
    · rintro same D hd F hf ne
      have sub : ({E,G}:Finset PE) ⊆ polyElems r := Finset.insert_subset_iff.mpr
        ⟨he,Finset.singleton_subset_iff.mpr hg⟩
      apply (hz r hn _ (sub hd) _ (sub hf) ne).mpr
      simp only [Finset.mem_insert,Finset.mem_singleton] at hd hf
      rcases hd with rfl|rfl <;> rcases hf with rfl|rfl <;> try contradiction
      all_goals
        rcases same with eq|eq <;> subst_vars <;> simp_all [E,G,polyCompat]
  rw [point_pair_iff hb hn _ _ he hg,comp,full_pair_transport (DNM4BAux.diameter_full hn v c)
    (DNM4BAux.diameter_full hn z d) sx sy,and_iff_left px]

def endpoint {r : ℕ} (P Q : Vec r) (s : Bool) := if s then Q+P else Q-P
private def offsetD (t : ℕ) (s : Bool) : ℤ := if s then -(t:ℤ) else t

private theorem endpoint_full {r : ℕ} {P Q : Vec r} (part : complementary P Q) (s : Bool) :
    fullSigns (endpoint P Q s) := by
  cases s <;> first | exact (complementary_data part).1 | exact (complementary_data part).2.1

private theorem endpoint_act {r : ℕ} (w : SPerm r) {P Q : Vec r}
    (st : spAct w P=P) (an : spAct w Q= -Q) (s : Bool) :
    spAct w (endpoint P Q s) = -endpoint P Q (!s) := by
  cases s <;> simp [endpoint,act_sub,act_add,st,an] <;> abel

private def hamming {r : ℕ} (X Y : Vec r) := (differences X Y).card

private theorem hamming_symm {r : ℕ} (X Y : Vec r) : hamming X Y = hamming Y X := by
  simp [hamming,differences,ne_comm]

private theorem hamming_sum {r : ℕ} (X Y : Vec r) :
    hamming X Y = ∑ i, if X i ≠ Y i then 1 else 0 := by
  simp only [hamming,differences,Finset.sum_boole,Nat.cast_id]

private theorem nested_distances {r : ℕ} (w : SPerm r) (P Q P' Q' : Vec r)
    (part : complementary P Q) (part' : complementary P' Q')
    (st : spAct w P=P) (an : spAct w Q= -Q) (st' : spAct w P'=P') (an' : spAct w Q'= -Q')
    (pin : lsub P P') (qin : lsub Q' Q) (s t : Bool) :
    2*hamming (endpoint P Q s) (endpoint P' Q' t) =
      if s=t then supportSize P'-supportSize P else supportSize P'+supportSize P := by
  let A := endpoint P Q
  let B := endpoint P' Q'
  have mirror (s t : Bool) : hamming (A s) (B t) = hamming (A (!s)) (B (!t)) := by
    have h := congrArg Finset.card (differences_act w (A s) (B t))
    rw [Finset.card_map,endpoint_act w st an,endpoint_act w st' an'] at h
    simpa [A,B,hamming,differences] using h.symm
  have total : supportSize P + hamming (A false) (B false) + hamming (A true) (B true) = supportSize P' := by
    rw [supportSize_sum,supportSize_sum P',hamming_sum,hamming_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have h := pin i
    have h' := qin i
    rcases part i with ⟨a|a,b⟩|⟨a,b|b⟩ <;> rcases part' i with ⟨c|c,d⟩|⟨c,d|d⟩ <;>
      simp [A,B,endpoint,a,b,c,d] at h h' ⊢
  have outer : hamming (A false) (B true) = supportSize P + hamming (A true) (B true) := by
    rw [hamming_sum,supportSize_sum,hamming_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have h := pin i
    have h' := qin i
    rcases part i with ⟨a|a,b⟩|⟨a,b|b⟩ <;> rcases part' i with ⟨c|c,d⟩|⟨c,d|d⟩ <;>
      simp [A,B,endpoint,a,b,c,d] at h h' ⊢
  have h1 := mirror false false
  have h2 := mirror false true
  simp only [Bool.not_false,Bool.not_true] at h1 h2
  change 2*hamming (A s) (B t) = _
  cases s <;> cases t <;> simp <;> omega

private theorem inclusions_of_distances {r : ℕ} (P Q P' Q' : Vec r)
    (part : complementary P Q) (part' : complementary P' Q') (small : supportSize P ≤ supportSize P')
    (dist : ∀ s t : Bool, 2*hamming (endpoint P Q s) (endpoint P' Q' t) =
      if s=t then supportSize P'-supportSize P else supportSize P'+supportSize P) : lsub P P' ∧ lsub Q' Q := by
  let A := endpoint P Q
  let B := endpoint P' Q'
  have d0 := dist false false
  have d1 := dist false true
  have d2 := dist true false
  have d3 := dist true true
  simp only [Bool.false_eq_true,Bool.true_eq_false,if_false,if_true] at d0 d1 d2 d3
  have selfA : hamming (A false) (A true) = supportSize P := (complementary_data part).2.2
  have selfB : hamming (B false) (B true) = supportSize P' := (complementary_data part').2.2
  have f1 : differences (A false) (A true) ⊆ differences (A false) (B true) := by
    apply no_double_change
    change hamming (A false) (A true)+hamming (A true) (B true) = hamming (A false) (B true)
    dsimp [A,B] at *; omega
  have f2 : differences (A true) (A false) ⊆ differences (A true) (B false) := by
    apply no_double_change
    change hamming (A true) (A false)+hamming (A false) (B false) = hamming (A true) (B false)
    rw [hamming_symm (A true)]
    dsimp [A,B] at *; omega
  have g1 : differences (B false) (A false) ⊆ differences (B false) (B true) := by
    apply no_double_change
    change hamming (B false) (A false)+hamming (A false) (B true) = hamming (B false) (B true)
    rw [hamming_symm (B false) (A false)]
    dsimp [A,B] at *; omega
  have g2 : differences (B false) (A true) ⊆ differences (B false) (B true) := by
    apply no_double_change
    change hamming (B false) (A true)+hamming (A true) (B true) = hamming (B false) (B true)
    rw [hamming_symm (B false) (A true)]
    dsimp [A,B] at *; omega
  have coord {a b c : Vec r} (inc : differences a b ⊆ differences a c) (i : Fin r) :
      a i ≠ b i → a i ≠ c i := fun h => (Finset.mem_filter.mp (inc (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))).2
  constructor <;> intro i h
  all_goals
    have a1 := coord f1 i
    have a2 := coord f2 i
    have b1 := coord g1 i
    have b2 := coord g2 i
    rcases part i with ⟨a|a,b⟩|⟨a,b|b⟩ <;> rcases part' i with ⟨c|c,d⟩|⟨c,d|d⟩ <;>
      simp [A,B,endpoint,a,b,c,d] at a1 a2 b1 b2 h ⊢

private theorem same_colour_distance {r : ℕ} (hn : 4≤r) {t u : ℤ} (ht : t%2=1) (hu : u%2=1)
    (tr : -(r:ℤ)≤t ∧ t<r) (ur : -(r:ℤ)≤u ∧ u<r) (c : ℕ) :
    2*(hamming (xtwo r (diamAt r c t)) (xtwo r (diamAt r c u)) : ℤ) = |t-u| := by
  let v := ppos (diamAt r c t)
  let w := ppos (diamAt r c u)
  have A := diamAt_rep (c:=c) hn t ht tr.1 tr.2
  have B := diamAt_rep (c:=c) hn u hu ur.1 ur.2
  change wrep r (.D v c) = _ at A
  change wrep r (.D w c) = _ at B
  rw [DNM4BAux.drep hn] at A B
  change 2*(hamming (xtwo r (.D v c)) (xtwo r (.D w c)) : ℤ) = _
  rcases le_total t u with le|le
  · rw [abs_of_nonpos (by omega),hamming,diameter_distance hn v w c (by omega)]
    omega
  · rw [abs_of_nonneg (by omega),hamming_symm,hamming,diameter_distance hn w v c (by omega)]
    omega

private theorem offset_odd (t : ℕ) (odd : t%2=1) (s : Bool) : offsetD t s%2=1 := by
  cases s <;> simp only [offsetD,if_true,if_false,Bool.false_eq_true] <;> omega

private theorem offset_bounds_D {r t : ℕ} (lt : t<r) (s : Bool) :
    -(r:ℤ) ≤ offsetD t s ∧ offsetD t s < r := by
  cases s <;> simp only [offsetD,if_true,if_false,Bool.false_eq_true] <;> omega

private theorem dd_frame_dist {r t u : ℕ} (hn : 4≤r) (ht : t%2=1) (hu : u%2=1)
    (tr : t<r) (ur : u<r) (sm : t≤u) (c : ℕ) (s b : Bool) :
    2*hamming (xtwo r (diamAt r c (offsetD t s))) (xtwo r (diamAt r c (offsetD u b))) =
      if s=b then u-t else u+t := by
  have h := same_colour_distance hn (offset_odd t ht s) (offset_odd u hu b)
    (offset_bounds_D tr s) (offset_bounds_D ur b) c
  cases s <;> cases b <;>
    simp only [offsetD,Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true] at h ⊢
  all_goals first | rw [abs_of_nonneg (by omega)] at h | rw [abs_of_nonpos (by omega)] at h
  all_goals omega

private theorem rowColour_good {r : ℕ} (hn : 4≤r) (t : ℕ) (Y : Vec r) :
    let c := rowColour r t Y
    c<2 ∧ nneg (xtwo r (diamAt r c t))%2=nneg Y%2 := by
  unfold rowColour
  split
  next h => exact ⟨by decide,h⟩
  next h =>
    obtain ⟨c,hc,_⟩ := parity_colour hn (ppos (diamAt r 0 t)) Y
    have ne : c.val ≠ 0 := fun eq => h (by simpa [diamAt,ppos,eq] using hc)
    have eq : c.val=1 := by omega
    exact ⟨by decide,by simpa [eq,diamAt,ppos] using hc⟩

private theorem colour_of_parity {r t c : ℕ} (hn : 4≤r) (hc : c<2) (Y : Vec r)
    (h : nneg (xtwo r (diamAt r c t))%2=nneg Y%2) : rowColour r t Y = c := by
  have good := rowColour_good hn t Y
  obtain ⟨b,_,uniq⟩ := parity_colour hn (ppos (diamAt r c t)) Y
  exact congrArg Fin.val ((uniq ⟨_,good.1⟩ good.2).trans (uniq ⟨c,hc⟩ h).symm)

private def dPoint (r t c : ℕ) (P Q : Vec r) (s : Bool) :=
  (Theta r (diamAt r c (offsetD t s)),endpoint P Q s)

private theorem D_mem_points {p n e : List ℕ} (P E N H) (x : Vec (L40MS.rk p n e) × Vec (L40MS.rk p n e)) :
    let A := stableVector p n e P E
    let B := antiVector p n e N H
    let t := L40MS.tau p e P E
    let c := rowColour _ t (B-A)
    x ∈ (realize p n e (.N (.D P E N H))).val ↔ ∃ s, x = dPoint _ t c A B s := by
  simp [realize,dPoint,offsetD,endpoint,Bool.exists_bool]

private theorem D_point_parity (hb : BIJ) (hp : POLYS) (hz : FZD) (ht : TRANSDIM)
    {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (hn : 4≤L40MS.rk p n e) (P E N H)
    (valid : .N (.D P E N H)∈L40MSQ.qverts p n e) (s : Bool) :
    let r := L40MS.rk p n e
    let A := stableVector p n e P E
    let B := antiVector p n e N H
    let t := L40MS.tau p e P E
    let c := rowColour r t (B-A)
    nneg (xtwo r (diamAt r c (offsetD t s)))%2 = nneg (endpoint A B s)%2 := by
  let a := realize p n e (.N (.D P E N H))
  let A := stableVector p n e P E
  let B := antiVector p n e N H
  let t := L40MS.tau p e P E
  let c := rowColour _ t (B-A)
  let C := diamAt (L40MS.rk p n e) c (offsetD t s)
  have hC := diamAt_mem hn (rowColour_good hn t (B-A)).1 (offsetD t s)
  have am := realize_mem hb hp hz ht row hn _ valid
  have cpf := (ht hb hp _ hn Fold.S _ (stdRep_even row)).1
  have face := (cpf _).mp (Finset.mem_filter.mp (mem_atoms_iff.mp am)).1
  have pt : dPoint _ t c A B s ∈ a.val := (D_mem_points P E N H _).mpr ⟨s,rfl⟩
  have one := (concrete_flag hb hp hz hn a.val).mp face _ pt _ pt
  obtain ⟨_,u,ev,eq,_⟩ := (point_pair_iff hb hn C C hC hC _ _).mp one
  have full : fullSigns (xtwo _ C) := DNM4BAux.diameter_full hn (ppos C) c
  have h := (DNM4BAux.parity_iff u (xtwo _ C) full).mpr ev
  rw [eq] at h
  exact h.symm

private theorem dd_points_nested {r t u c d : ℕ} (hb : BIJ) (hz : FZD) (hn : 4≤r) (w : SPerm r)
    (ht : t%2=1) (hu : u%2=1) (tr : t<r) (ur : u<r) (less : t<u) (cok : c<2) (dok : d<2)
    (P Q P' Q' : Vec r) (part : complementary P Q) (part' : complementary P' Q')
    (st : spAct w P=P) (an : spAct w Q= -Q) (st' : spAct w P'=P') (an' : spAct w Q'= -Q')
    (sz : supportSize P=t) (sz' : supportSize P'=u)
    (par : ∀ s, nneg (xtwo r (diamAt r c (offsetD t s)))%2 = nneg (endpoint P Q s)%2)
    (par' : nneg (xtwo r (diamAt r d u))%2 = nneg (endpoint P' Q' false)%2) :
    (∀ s b, IsFace r {dPoint r t c P Q s,dPoint r u d P' Q' b}) ↔ lsub P P' ∧ lsub Q' Q := by
  have posNe : ppos (diamAt r c t) ≠ ppos (diamAt r d u) := by
    intro eq
    have eqr : wrep r (diamAt r c t) = wrep r (diamAt r d u) := by
      exact congrArg (fun j => wrep r (.D j 0)) eq
    rw [diamAt_rep hn _ (by omega) (by omega) (by omega),diamAt_rep hn _ (by omega) (by omega) (by omega)] at eqr
    omega
  have crit (s b : Bool) := diameter_points_iff hb hz hn
    (diamAt_mem hn cok (offsetD t s)) (diamAt_mem hn dok (offsetD u b))
    _ _ (endpoint_full part s) (endpoint_full part' b) (par s)
  constructor
  · intro faces
    have col : c=d := ((crit false false).mp (faces false false)).1.resolve_left posNe
    subst d
    apply inclusions_of_distances P Q P' Q' part part' (by omega)
    intro s b
    have eq := ((crit s b).mp (faces s b)).2
    have dist := dd_frame_dist hn ht hu tr ur less.le c s b
    rw [sz,sz',← dist]
    exact congrArg (2*·) eq.symm
  · rintro ⟨subP,subQ⟩
    have dist (s b) : hamming (xtwo r (diamAt r c (offsetD t s))) (xtwo r (diamAt r c (offsetD u b))) =
        hamming (endpoint P Q s) (endpoint P' Q' b) := by
      have h := nested_distances w P Q P' Q' part part' st an st' an' subP subQ s b
      have h' := dd_frame_dist hn ht hu tr ur less.le c s b
      rw [sz,sz'] at h
      omega
    have transport := (full_pair_transport (DNM4BAux.diameter_full hn (ppos (diamAt r c t)) c)
      (DNM4BAux.diameter_full hn (ppos (diamAt r c u)) c) (endpoint_full part false) (endpoint_full part' false)).mpr
      ⟨dist false false,par false⟩
    obtain ⟨σ,even,_,hy⟩ := transport
    have full : fullSigns (xtwo r (diamAt r c u)) := DNM4BAux.diameter_full hn (ppos (diamAt r c u)) c
    have pcol := (DNM4BAux.parity_iff σ (xtwo r (diamAt r c u)) full).mpr even
    change spAct σ (xtwo r (diamAt r c u)) = endpoint P' Q' false at hy
    rw [hy] at pcol
    have col := (colour_of_parity hn cok _ pcol.symm).symm.trans (colour_of_parity hn dok _ par')
    subst d
    exact fun s b => (crit s b).mpr ⟨Or.inr rfl,dist s b⟩

private theorem dd_point_rule {r t u c d : ℕ} (hb : BIJ) (hz : FZD) (hn : 4≤r) (w : SPerm r)
    (odd : t%2=1) (odd' : u%2=1) (tr : t<r) (ur : u<r) (coke : c<2) (doke : d<2)
    (A B A' B' : Vec r) (part : complementary A B) (part' : complementary A' B')
    (st : spAct w A=A) (an : spAct w B= -B) (st' : spAct w A'=A') (an' : spAct w B'= -B')
    (sz : supportSize A=t) (sz' : supportSize A'=u)
    (par : ∀ s, nneg (xtwo r (diamAt r c (offsetD t s)))%2=nneg (endpoint A B s)%2)
    (par' : ∀ s, nneg (xtwo r (diamAt r d (offsetD u s)))%2=nneg (endpoint A' B' s)%2)
    (ne : (diamAt r c t,endpoint A B false) ≠ (diamAt r d u,endpoint A' B' false)) :
    (∀ s b, IsFace r {dPoint r t c A B s,dPoint r u d A' B' b}) ↔
      (t<u ∧ lsub A A' ∧ lsub B' B) ∨ (u<t ∧ lsub A' A ∧ lsub B B') := by
  rcases lt_trichotomy t u with less|eq|more
  · simp only [less,less.not_gt,false_and,true_and,or_false]
    exact dd_points_nested hb hz hn w odd odd' tr ur less coke doke A B A' B' part part'
      st an st' an' sz sz' par (par' false)
  · have small : ¬ t<u := by omega
    have large : ¬ u<t := by omega
    simp only [small,large,false_and,or_self,iff_false]
    intro faces
    have cond := (diameter_points_iff hb hz hn (diamAt_mem hn coke (offsetD t false))
      (diamAt_mem hn doke (offsetD u true)) _ _ (endpoint_full part false) (endpoint_full part' true) (par false)).mp
      (faces false true)
    have opp : ppos (diamAt r c t) ≠ ppos (diamAt r d (-(u:ℤ))) := by
      intro pos
      have h : wrep r (diamAt r c t) = wrep r (diamAt r d (-(u:ℤ))) := by
        exact congrArg (fun j => wrep r (.D j 0)) pos
      rw [diamAt_rep hn (t:ℤ) (by omega) (by omega) (by omega),diamAt_rep hn (-(u:ℤ)) (by omega) (by omega) (by omega)] at h
      omega
    have col : c=d := cond.1.resolve_left opp
    have hroot : diamAt r c t = diamAt r d u := by rw [col,eq]
    have equal := face_singlevalued hb hn _ (faces false false) (Finset.mem_insert_self ..)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (congrArg (Theta r) hroot)
    have label : endpoint A B false = endpoint A' B' false := congrArg Prod.snd equal
    exact ne (Prod.ext hroot label)
  · simp only [more,more.not_gt,false_and,true_and,false_or]
    have swap : (∀ s b, IsFace r {dPoint r t c A B s,dPoint r u d A' B' b}) ↔
        ∀ s b, IsFace r {dPoint r u d A' B' s,dPoint r t c A B b} :=
      ⟨fun h s b => by rw [Finset.pair_comm]; exact h b s,fun h s b => by rw [Finset.pair_comm]; exact h b s⟩
    rw [swap]
    exact dd_points_nested hb hz hn w odd' odd ur tr more doke coke A' B' A B part' part
      st' an' st an sz' sz par' (par false)

private theorem dd_row_rule {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (P E N H P' E' N' H')
    (tr : L40MS.tau p e P E < L40MS.rk p n e) (ur : L40MS.tau p e P' E' < L40MS.rk p n e) :
    L40MSQ.qadj p n e (.N (.D P E N H)) (.N (.D P' E' N' H')) = true ↔
      (L40MS.tau p e P E<L40MS.tau p e P' E' ∧ lsub (stableVector p n e P E) (stableVector p n e P' E') ∧
        lsub (antiVector p n e N' H') (antiVector p n e N H)) ∨
      (L40MS.tau p e P' E'<L40MS.tau p e P E ∧ lsub (stableVector p n e P' E') (stableVector p n e P E) ∧
        lsub (antiVector p n e N H) (antiVector p n e N' H')) := by
  have nt : decide (L40MS.tau p e P E = L40MS.rk p n e) = false := decide_eq_false_iff_not.mpr tr.ne
  have nu : decide (L40MS.tau p e P' E' = L40MS.rk p n e) = false := decide_eq_false_iff_not.mpr ur.ne
  simp only [L40MSQ.qadj,L40MS.adj,L40MS.rule,nt,nu,Bool.false_and,Bool.or_false,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq,stable_incl row,anti_incl row]
  tauto

private theorem DD_edge (hb : BIJ) (hp : POLYS) (hz : FZD) (ht : TRANSDIM)
    {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (hn : 4≤L40MS.rk p n e)
    {P E N H P' E' N' H'} (hx : .N (.D P E N H)∈L40MSQ.qverts p n e)
    (hy : .N (.D P' E' N' H')∈L40MSQ.qverts p n e)
    (ne : (.N (.D P E N H) : MSQAux.Vertex p n e) ≠ .N (.D P' E' N' H')) :
    {realize p n e (.N (.D P E N H)),realize p n e (.N (.D P' E' N' H'))} ∈ Kc _ Fold.S (stdRep p n e) ↔
      L40MSQ.qadj p n e (.N (.D P E N H)) (.N (.D P' E' N' H')) = true := by
  let r := L40MS.rk p n e
  let A := stableVector p n e P E
  let B := antiVector p n e N H
  let A' := stableVector p n e P' E'
  let B' := antiVector p n e N' H'
  let t := L40MS.tau p e P E
  let u := L40MS.tau p e P' E'
  let c := rowColour r t (B-A)
  let d := rowColour r u (B'-A')
  have data {J K Z W} (h : .N (.D J K Z W)∈L40MSQ.qverts p n e) :
      complementary (stableVector p n e J K) (antiVector p n e Z W) ∧
      L40MS.tau p e J K%2=1 ∧ L40MS.tau p e J K<r := by
    have vx := MSQAux.mem_qv.mp h
    simp only [L40MSQ.isQVx,L40MS.isVx,L40MS.qv,Bool.and_eq_true,decide_eq_true_eq] at vx
    have lim := diameter_level_bound row J K
    exact ⟨D_partition _ _ _ _ vx.1.1.1 vx.1.1.2 vx.1.2,vx.2.1,by dsimp [r]; omega⟩
  obtain ⟨part,odd,tr⟩ := data hx
  obtain ⟨part',odd',ur⟩ := data hy
  have coke := (rowColour_good hn t (B-A)).1
  have doke := (rowColour_good hn u (B'-A')).1
  have par := D_point_parity hb hp hz ht row hn P E N H hx
  have par' := D_point_parity hb hp hz ht row hn P' E' N' H' hy
  have pts : ({realize p n e (.N (.D P E N H)),realize p n e (.N (.D P' E' N' H'))} ∈ Kc _ Fold.S (stdRep p n e)) ↔
      ∀ s b, IsFace r {dPoint r t c A B s,dPoint r u d A' B' b} := by
    rw [edge_point_tests hb hp hz ht row hn hx hy]
    constructor
    · intro tests s b
      exact tests _ ((D_mem_points _ _ _ _ _).mpr ⟨s,rfl⟩) _ ((D_mem_points _ _ _ _ _).mpr ⟨b,rfl⟩)
    · intro tests a h₁ b h₂
      obtain ⟨s,rfl⟩ := (D_mem_points _ _ _ _ _).mp h₁
      obtain ⟨s',rfl⟩ := (D_mem_points _ _ _ _ _).mp h₂
      exact tests s s'
  refine pts.trans ((dd_point_rule hb hz hn (stdRep p n e) odd odd' tr ur coke doke A B A' B' part part'
    (stableVector_fixed row P E) (antiVector_negated row N H) (stableVector_fixed row P' E')
    (antiVector_negated row N' H') (stable_size p n e P E) (stable_size p n e P' E') par par'
    (fun h => ne (seed_D_inj row h))).trans (dd_row_rule row P E N H P' E' N' H' tr ur).symm)

private theorem match_support {r : ℕ} (X Y : Vec r) (sz : supportSize X=supportSize Y) :
    ∃ π : Equiv.Perm (Fin r), ∀ i, (Y (π i)=0 ↔ X i=0) := by
  let key (v : Vec r) i := decide (v i ≠ 0)
  have counts (k : Bool) : (Finset.univ.filter fun i => key X i=k).card =
      (Finset.univ.filter fun i => key Y i=k).card := by
    cases k with
    | true => simpa [key,supportSize] using sz
    | false =>
      have a := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i => X i ≠ 0)
      have b := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i => Y i ≠ 0)
      simp [key,supportSize] at *
      omega
  obtain ⟨π,hπ⟩ := DNM4AAux.matchFibers (key X) (key Y) counts
  refine ⟨π,fun i => ?_⟩
  have h := hπ i
  by_cases a : X i=0 <;> by_cases b : Y (π i)=0 <;> simp [key,a,b] at h ⊢

private theorem chord_diam_face (hb : BIJ) {r v u L c : ℕ} (hn : 4≤r)
    (hE : PE.P v L∈polyElems r) (hD : PE.D u c∈polyElems r) (X Y : Vec r) (sx : Signed X)
    (fy : fullSigns Y) (sz : supportSize X=L-1) (py : nneg (xtwo r (.D u c))%2=nneg Y%2)
    (comp : IsCompat r {.D u c,.P v L}) (s : Bool) (inc : far r (.P v L) false ⊆ far r (.D u c) s) :
    IsFace r {(Theta r (.D u c),Y),(Theta r (.P v L),(2:ℤ) • X)} ↔ lsub X (labD Y s) := by
  let E := PE.P v L
  let D := PE.D u c
  let V := xtwo r D
  let Z := usum r E
  have shape := DNM4AAux.frame_shape hn (DNM1Aux.p_mem.mp hE).2 (E:=E) (by rfl)
  have sh : Signed Z := by
    intro i
    have h := shape.1 i
    rw [DNM4AAux.frame_scale (E:=E) rfl] at h
    change Z i = 0 ∨ Z i = 1 ∨ Z i = -1
    change 2*Z i = 0 ∨ 2*Z i = 2 ∨ 2*Z i = -2 at h
    omega
  have mass : supportSize Z = L-1 := by
    have h := shape.2
    simpa [supportSize,Z,E,plen,DNM4AAux.frame_scale (E:=PE.P v L) rfl] using h
  have init : lsub Z (labD V s) := by
    intro i hi
    have nz : lab (xtwo r E) false i ≠ 0 := by simpa [DNM4AAux.frame_lab (E:=E) rfl,DNM4AAux.sgn,Z] using hi
    have h := (DNM4BAux.frame_sub_diam hn (DNM1Aux.p_mem.mp hE).2 (F:=E) (by rfl) s false inc i nz).2
    simpa [DNM4AAux.frame_lab (E:=E) rfl,DNM4AAux.sgn,Z,V,D] using h.symm
  rw [point_pair_iff hb hn D E hD hE,and_iff_right comp]
  constructor
  · rintro ⟨σ,_,h1,h2⟩ i hi
    have sub := chord_in_diameter hn σ E hE (by rfl) false s inc i
    rw [h1,h2] at sub
    simpa [lab] using (sub (by simpa [lab] using hi)).symm
  · intro labY
    obtain ⟨π,hπ⟩ := match_support Z X (mass.trans sz.symm)
    let σ : SPerm r := (π,fun i => decide (V (π.symm i) ≠ Y i))
    have full : fullSigns V := DNM4BAux.diameter_full hn u c
    have imageV : spAct σ V=Y := by
      funext j
      rcases full (π.symm j) with a|a <;> rcases fy j with b|b <;> simp [spAct,σ,a,b]
    have imageZ : spAct σ Z=X := by
      funext j
      have perm := hπ (π.symm j)
      rw [Equiv.apply_symm_apply] at perm
      by_cases zero : X j=0
      · simp [spAct,σ,perm.mp zero,zero]
      · have a := labY j zero
        have b := init (π.symm j) (mt perm.mpr zero)
        have cv := congrFun imageV j
        cases s <;> cases h : σ.2 j <;>
          change (if σ.2 j then (-1:ℤ) else 1)*Z (π.symm j) = X j <;>
          simp [labD] at a b <;>
          change (if σ.2 j then (-1:ℤ) else 1)*V (π.symm j) = Y j at cv <;>
          simp [h] at cv ⊢ <;> omega
    refine ⟨σ,(DNM4BAux.parity_iff σ V full).mp (by rw [imageV]; exact py.symm),imageV,?_⟩
    change spAct σ ((2:ℤ) • Z) = _
    rw [act_scale,imageZ]

private theorem diameter_containment {r u c v L : ℕ} (hn : 4≤r) (hL : 2≤L ∧ L≤r-1) (s t : Bool) :
    let D := PE.D u c
    let E := PE.P v L
    let a := DNM4AAux.sideStart r D s
    let b := DNM4AAux.aligned r D E s t
    far r E t ⊆ far r D s ↔ a≤b ∧ b+L≤a+r := by
  let D := PE.D u c
  let E := PE.P v L
  constructor
  · exact DNM4BAux.d_includes (F:=E) (v:=u) (c:=c) hn hL s t
  · rintro ⟨lo,hi⟩
    let a := DNM4AAux.sideStart r D s
    let b := DNM4AAux.aligned r D E s t
    change far r E t ⊆ DNM4AAux.arc r a r
    rw [DNM4AAux.far_align r E s t (DNM4AAux.center r D) (DNM4AAux.center r E)]
    change DNM4AAux.arc r b L ⊆ DNM4AAux.arc r a r
    intro j hj
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
    have := Finset.mem_range.mp hk
    change a≤b at lo
    change b+L≤a+r at hi
    exact DNM4AAux.mem_arc (by omega) (by omega)

private theorem diam_uncrossed {r L : ℕ} (hn : 4≤r) (hL : 2≤L ∧ L≤r-1) (a b : ℤ)
    (inside : (b-a)%(r:ℤ)+L ≤ r) :
    cross r (a,a+r) (b,b+L) = false ∧ cross r (b,b+L) (a,a+r) = false := by
  let z := (b-a)%(2*(r:ℤ))
  have lo : 0≤z := Int.emod_nonneg _ (by omega)
  have hi : z<2*r := Int.emod_lt_of_pos _ (by omega)
  have eq : z ≡ b-a [ZMOD 2*(r:ℤ)] := Int.emod_emod _ _
  have eq' : z ≡ b-a [ZMOD (r:ℤ)] := Int.modEq_iff_dvd.mpr
    (dvd_trans (show (r:ℤ) ∣ 2*r from ⟨2,by ring⟩) (Int.modEq_iff_dvd.mp eq))
  have shift : a+z ≡ b [ZMOD 2*(r:ℤ)] := by simpa using eq.add_left a
  rw [← DNM4AAux.cross_congr (L:=r) (M:=L) (Int.ModEq.refl a) shift,
    ← DNM4AAux.cross_congr (L:=L) (M:=r) shift (Int.ModEq.refl a)]
  have either : z+L≤r ∨ ((r:ℤ)≤z ∧ z+L≤2*r) := by
    change z%r=(b-a)%r at eq'
    rw [← eq'] at inside
    by_cases hz : z<r
    · rw [Int.emod_eq_of_lt lo hz] at inside; exact Or.inl inside
    · have mod' : z%r=z-r := by
        calc
          _ = (z-r)%r := by simp
          _ = _ := Int.emod_eq_of_lt (by omega) (by omega)
      rw [mod'] at inside
      exact Or.inr ⟨by omega,by omega⟩
  have red (x : ℤ) (lo : -(2*(r:ℤ)) < x) (hi : x < 2*r) :
      x%(2*(r:ℤ)) = if x<0 then x+2*r else x := by
    split
    next h =>
      calc
        _ = (x+2*r)%(2*(r:ℤ)) := by simp
        _ = _ := Int.emod_eq_of_lt (by omega) (by omega)
    next h => exact Int.emod_eq_of_lt (by omega) hi
  have endmod : (z+L)%(2*(r:ℤ)) = if z+L=2*r then 0 else z+L := by
    split
    next h => rw [h,Int.emod_self]
    next h => exact Int.emod_eq_of_lt (by omega) (by omega)
  have form (a b : ℤ) : Int.emod a b = a%b := rfl
  simp only [cross,inArc,outArc,form,add_sub_cancel_left,show a+z+L-a=z+L by ring,
    show a-(a+z) = -z by ring,show a+(r:ℤ)-(a+z)=r-z by ring,endmod,
    Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ r) (by omega : (r:ℤ)<2*r),
    Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ L) (by omega : (L:ℤ)<2*r),
    Int.emod_eq_of_lt lo hi,red (-z) (by omega) (by omega),red (r-z) (by omega) (by omega)]
  split_ifs <;> simp <;> omega

private theorem compat_of_diam_containment (hz : FZD) {r u v L c : ℕ} (hn : 4≤r) (hL : 2≤L ∧ L≤r-1)
    (he : PE.P v L∈polyElems r) (hd : PE.D u c∈polyElems r) (s : Bool)
    (sub : far r (.P v L) false ⊆ far r (.D u c) s) : IsCompat r {.D u c,.P v L} := by
  let a := DNM4AAux.sideStart r (.D u c) s
  let b := DNM4AAux.aligned r (.D u c) (.P v L) s false
  have bound := (diameter_containment hn hL (u:=u) (v:=v) (c:=c) s false).mp sub
  change a≤b ∧ b+L≤a+r at bound
  have A : a ≡ u [ZMOD (r:ℤ)] := side_residue r (.D u c) s
  have B : b ≡ v [ZMOD (r:ℤ)] := by
    simpa [b,DNM4AAux.aligned,Int.ModEq,ppos] using side_residue r (.P v L) s
  have eq := B.sub A
  change (b-a)%r=((v:ℤ)-u)%r at eq
  have margin : ((v:ℤ)-u)%r+L≤r := by
    rw [← eq,Int.emod_eq_of_lt (by omega) (by omega)]; omega
  have first := diam_uncrossed hn hL (u:ℤ) (v:ℤ) margin
  have second := diam_uncrossed hn hL (u:ℤ) ((v:ℤ)+r) (by
    simpa [show (v:ℤ)+r-u=(v:ℤ)-u+r by ring] using margin)
  intro E hE G hG ne
  have inc : ({PE.D u c,.P v L}:Finset PE) ⊆ polyElems r := Finset.insert_subset_iff.mpr
    ⟨hd,Finset.singleton_subset_iff.mpr he⟩
  apply (hz r hn E (inc hE) G (inc hG) ne).mpr
  simp only [Finset.mem_insert,Finset.mem_singleton] at hE hG
  rcases hE with rfl|rfl <;> rcases hG with rfl|rfl <;>
    first | contradiction | simp [polyCompat,chords,first.1,first.2,second.1,second.2]

private theorem mixed_point_iff (hb : BIJ) (hz : FZD) {r v u L c : ℕ} (hn : 4≤r)
    (hE : PE.P v L∈polyElems r) (hD : PE.D u c∈polyElems r) (X Y : Vec r) (sx : Signed X)
    (fy : fullSigns Y) (sz : supportSize X=L-1) (py : nneg (xtwo r (.D u c))%2=nneg Y%2) :
    IsFace r {(Theta r (.D u c),Y),(Theta r (.P v L),(2:ℤ) • X)} ↔
      ∃ s, far r (.P v L) false ⊆ far r (.D u c) s ∧ lsub X (labD Y s) := by
  constructor
  · intro face
    have comp := ((point_pair_iff hb hn _ _ hD hE Y _).mp face).1
    have pc := (hz r hn _ hD _ hE (by intro h; cases h)).mp
      (comp _ (by simp) _ (by simp) (by intro h; cases h))
    obtain ⟨s,inc⟩ := DNM4BAux.chord_side hn hE pc false
    exact ⟨s,inc,(chord_diam_face hb hn hE hD X Y sx fy sz py comp s inc).mp face⟩
  · rintro ⟨s,inc,h⟩
    exact (chord_diam_face hb hn hE hD X Y sx fy sz py
      (compat_of_diam_containment hz hn (DNM1Aux.p_mem.mp hE).2 hE hD s inc) s inc).mpr h

def covers (r : ℕ) (a b d : ℤ) (s : Bool) :=
  if s then (d-2*r≤a ∧ b≤d) ∨ (d+2*r≤a ∧ b≤d+4*r) else d≤a ∧ b≤d+2*r

private theorem covers_iff {r u c v L : ℕ} (hn : 4≤r) (hL : 2≤L ∧ L≤r-1)
    (a b d : ℤ) (left : 2*wrep r (.P v L)-3=a) (right : a+2*L=b) (origin : 2*wrep r (.D u c)-3=d) (s : Bool) :
    far r (.P v L) false ⊆ far r (.D u c) s ↔ covers r a b d s := by
  refine (diameter_containment (v:=v) (u:=u) (c:=c) hn hL s false).trans ?_
  cases s <;> simp [DNM4AAux.aligned,DNM4AAux.sideStart,DNM4AAux.off,DNM4AAux.offset,
    DNM4AAux.center,plen,covers] <;>
    by_cases side : 2*wrep r (.P v L)+(L:ℤ) ≤ 2*wrep r (.D u c)+(r:ℤ) <;> (try simp [side]) <;> omega

private theorem joint_labels {r : ℕ} (X P Q : Vec r) (part : complementary P Q) :
    (lsub X (labD (endpoint P Q false) true) ∧ lsub X (labD (endpoint P Q true) false) ↔ lsub X P) ∧
    (lsub X (labD (endpoint P Q false) false) ∧ lsub X (labD (endpoint P Q true) false) ↔ lsub X Q) := by
  constructor <;> constructor
  · rintro ⟨h,g⟩ i hi
    have h1 := h i hi
    have h2 := g i hi
    rcases part i with ⟨a|a,b⟩|⟨a,b|b⟩ <;> simp [labD,endpoint,a,b] at * <;> omega
  · intro sub
    constructor <;> intro i hi <;> have h := sub i hi <;>
      rcases part i with ⟨a|a,b⟩|⟨a,b|b⟩ <;> simp [labD,endpoint,a,b] at * <;> omega
  · rintro ⟨h,g⟩ i hi
    have h1 := h i hi
    have h2 := g i hi
    rcases part i with ⟨a|a,b⟩|⟨a,b|b⟩ <;> simp [labD,endpoint,a,b] at * <;> omega
  · intro sub
    constructor <;> intro i hi <;> have h := sub i hi <;>
      rcases part i with ⟨a|a,b⟩|⟨a,b|b⟩ <;> simp [labD,endpoint,a,b] at * <;> omega

private def diamTest {r : ℕ} (a b : ℤ) (t : ℕ) (X P Q : Vec r) :=
  ∀ s : Bool, ∃ z : Bool, covers r a b (offsetD t s) z ∧ lsub X (labD (endpoint P Q s) z)

private theorem cut_diamTest {r t L : ℕ} (tr : 0<t ∧ t<r) (hL : 2≤L ∧ L<r) (X P Q : Vec r)
    (part : complementary P Q) :
    (diamTest (-(L:ℤ)) L t X P Q ↔ L≤t ∧ lsub X P) ∧
    (diamTest ((r:ℤ)-L) (r+L) t X P Q ↔ t+L≤r ∧ lsub X Q) := by
  have f (s z : Bool) : covers r (-(L:ℤ)) L (offsetD t s) z ↔ L≤t ∧ z=(!s) := by
    cases s <;> cases z <;> simp [covers,offsetD] <;> omega
  have g (s z : Bool) : covers r ((r:ℤ)-L) (r+L) (offsetD t s) z ↔ t+L≤r ∧ z=false := by
    cases s <;> cases z <;> simp [covers,offsetD] <;> omega
  constructor
  · simp only [diamTest,Bool.forall_bool,Bool.exists_bool,f]
    have h := (joint_labels X P Q part).1
    simp at * <;> tauto
  · simp only [diamTest,Bool.forall_bool,Bool.exists_bool,g]
    have h := (joint_labels X P Q part).2
    simp at * <;> tauto

private theorem cap_diamTest {r t : ℕ} {a b : ℤ} (tr : 0<t ∧ t<r) (ab : 0<a ∧ a<b ∧ b≤r)
    (X P Q : Vec r) (part : complementary P Q) :
    diamTest a b t X P Q ↔ (b≤t ∧ lsub X P) ∨ ((t:ℤ)≤a ∧ lsub X Q) := by
  have f (s z : Bool) : covers r a b (offsetD t s) z ↔
      (s=true ∧ z=false) ∨ (s=false ∧ ((b≤t ∧ z=true) ∨ ((t:ℤ)≤a ∧ z=false))) := by
    cases s <;> cases z <;> simp [covers,offsetD] <;> omega
  simp only [diamTest,Bool.forall_bool,Bool.exists_bool,f]
  have ⟨h,g⟩ := joint_labels X P Q part
  simp at * <;> tauto

private theorem one_chord_D_tests (hb : BIJ) (hz : FZD) {r t c v L : ℕ} (hn : 4≤r)
    (ht : t%2=1) (tr : t<r) (hc : c<2) (Eok : PE.P v L ∈ polyElems r)
    (P Q X : Vec r) (part : complementary P Q) (sx : Signed X) (sz : supportSize X=L-1)
    (par : ∀ s, nneg (xtwo r (diamAt r c (offsetD t s)))%2=nneg (endpoint P Q s)%2)
    (a b : ℤ) (left : 2*wrep r (.P v L)-3=a) (right : a+2*L=b) :
    (∀ s, IsFace r {dPoint r t c P Q s,(Theta r (.P v L),(2:ℤ) • X)}) ↔ diamTest a b t X P Q := by
  apply forall_congr'; intro s
  let z := offsetD t s
  have bounds := offset_bounds_D tr s
  have odd := offset_odd t ht s
  have rep := diamAt_rep (c:=c) hn z odd bounds.1 bounds.2
  change IsFace r {(Theta r (diamAt r c z),endpoint P Q s),_} ↔ _
  refine (mixed_point_iff hb hz hn Eok (diamAt_mem hn hc z) X _ sx (endpoint_full part s) sz (par s)).trans ?_
  apply exists_congr; intro i
  exact and_congr (covers_iff (v:=v) (u:=ppos (diamAt r c z)) (c:=c) hn (DNM1Aux.p_mem.mp Eok).2 a b z left right (by
    change 2*wrep r (diamAt r c z)-3=z; rw [rep]; omega) i) Iff.rfl

private theorem fixed_cut_tests (hb : BIJ) (hp : POLYS) (hz : FZD) (ht : TRANSDIM)
    {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (hn : 4≤L40MS.rk p n e)
    {P E N H} (hx : .N (.D P E N H)∈L40MSQ.qverts p n e) (q : MSQAux.Vertex p n e)
    (hq : q∈L40MSQ.qverts p n e) {v L : ℕ} (hE : PE.P v L∈polyElems (L40MS.rk p n e))
    (X : Vec (L40MS.rk p n e)) (single : (realize p n e q).val = {(Theta _ (.P v L),(2:ℤ) • X)})
    (sx : Signed X) (sz : supportSize X=L-1) (a b : ℤ) (left : 2*wrep (L40MS.rk p n e) (.P v L)-3=a)
    (right : a+2*L=b) :
    let P₀ := stableVector p n e P E
    let Q₀ := antiVector p n e N H
    let t := L40MS.tau p e P E
    {realize p n e (.N (.D P E N H)),realize p n e q} ∈ Kc _ Fold.S (stdRep p n e) ↔ diamTest a b t X P₀ Q₀ := by
  let r := L40MS.rk p n e
  let A := stableVector p n e P E
  let B := antiVector p n e N H
  let t := L40MS.tau p e P E
  let c := rowColour r t (B-A)
  have h := MSQAux.mem_qv.mp hx
  simp only [L40MSQ.isQVx,L40MS.isVx,L40MS.qv,Bool.and_eq_true,decide_eq_true_eq] at h
  have part := D_partition _ _ _ _ h.1.1.1 h.1.1.2 h.1.2
  have bound := diameter_level_bound row P E
  have tr : t<r := by dsimp [r,t]; omega
  rw [edge_point_tests hb hp hz ht row hn hx hq,single]
  simp only [Finset.mem_singleton,forall_eq]
  rw [← one_chord_D_tests hb hz hn h.2.1 tr (rowColour_good hn t (B-A)).1 hE A B X part sx sz
    (D_point_parity hb hp hz ht row hn P E N H hx) a b left right]
  refine ⟨fun f s => f _ ((D_mem_points P E N H _).mpr ⟨s,rfl⟩),?_⟩
  intro f z hz'
  obtain ⟨s,rfl⟩ := (D_mem_points P E N H _).mp hz'
  exact f s

private theorem DF_edge (hb : BIJ) (hp : POLYS) (hz : FZD) (ht : TRANSDIM)
    {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (hn : 4≤L40MS.rk p n e)
    {P E N H A B} (hx : .N (.D P E N H)∈L40MSQ.qverts p n e) (hq : .N (.F A B)∈L40MSQ.qverts p n e) :
    {realize p n e (.N (.D P E N H)),realize p n e (.N (.F A B))} ∈ Kc _ Fold.S (stdRep p n e) ↔
      L40MSQ.qadj p n e (.N (.D P E N H)) (.N (.F A B)) = true := by
  let r := L40MS.rk p n e
  let t := L40MS.tau p e P E
  let L := L40MS.levF p e A B
  let D := axisChord r L 0
  have hd := MSQAux.mem_qv.mp hx
  have hf := MSQAux.mem_qv.mp hq
  simp only [L40MSQ.isQVx,L40MS.isVx,L40MS.qv,Bool.and_eq_true,decide_eq_true_eq] at hd hf
  have hL : 2≤L ∧ L≤r-1 := by dsimp [L,r]; omega
  obtain ⟨he,_,mid⟩ := axisChord_data hn 0 (Or.inl rfl) (L:=L) (by dsimp [L]; omega) hL
  change 2*wrep r D+L-3=0 at mid
  have sz : supportSize (stableVector p n e A B)=L-1 := by simp [stable_size,L,L40MS.levF]
  have lim := diameter_level_bound row P E
  have tr : 0<t ∧ t<r := by dsimp [t,r]; omega
  have part := D_partition P E N H hd.1.1.1 hd.1.1.2 hd.1.2
  refine (fixed_cut_tests hb hp hz ht row hn hx _ hq (v:=ppos D) he _ rfl (stableVector_signed p n e A B) sz
    (-(L:ℤ)) L (by change 2*wrep r D-3=_; omega) (by omega)).trans
    ((cut_diamTest tr (show 2≤L ∧ L<r by omega) _ _ _ part).1.trans ?_)
  rw [stable_incl row]
  simp [L40MSQ.qadj,L40MS.adj,L40MS.rule,L,t,and_assoc]

private theorem DT_edge (hb : BIJ) (hp : POLYS) (hz : FZD) (ht : TRANSDIM)
    {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (hn : 4≤L40MS.rk p n e)
    {P E N H A B} (hx : .N (.D P E N H)∈L40MSQ.qverts p n e) (hq : .N (.T A B)∈L40MSQ.qverts p n e) :
    {realize p n e (.N (.D P E N H)),realize p n e (.N (.T A B))} ∈ Kc _ Fold.S (stdRep p n e) ↔
      L40MSQ.qadj p n e (.N (.D P E N H)) (.N (.T A B)) = true := by
  let r := L40MS.rk p n e
  let t := L40MS.tau p e P E
  let L := L40MS.levT n e A B
  let D := axisChord r L r
  have hd := MSQAux.mem_qv.mp hx
  have hf := MSQAux.mem_qv.mp hq
  simp only [L40MSQ.isQVx,L40MS.isVx,L40MS.qv,Bool.and_eq_true,decide_eq_true_eq] at hd hf
  have hL : 2≤L ∧ L≤r-1 := by dsimp [L,r]; omega
  obtain ⟨he,_,mid⟩ := axisChord_data hn r (Or.inr rfl) (L:=L) (by dsimp [L,r]; omega) hL
  change 2*wrep r D+L-3=r at mid
  have sz : supportSize (antiVector p n e A B)=L-1 := by simp [anti_size,L,L40MS.levT]
  have lim := diameter_level_bound row P E
  have tr : 0<t ∧ t<r := by dsimp [t,r]; omega
  have part := D_partition P E N H hd.1.1.1 hd.1.1.2 hd.1.2
  refine (fixed_cut_tests hb hp hz ht row hn hx _ hq (v:=ppos D) he _ rfl (antiVector_signed p n e A B) sz
    ((r:ℤ)-L) (r+L) (by change 2*wrep r D-3=_; omega) (by omega)).trans
    ((cut_diamTest tr (show 2≤L ∧ L<r by omega) _ _ _ part).2.trans ?_)
  rw [anti_incl row]
  have bound : t+L≤r ↔ t≤r-L := by omega
  simp [L40MSQ.qadj,L40MS.adj,L40MS.rule,bound,L,t,r,and_assoc]

private theorem item_orient {m : ℕ} (hm : 2≤m) (d : Option (Bool×Bool)) (v : Option Bool) :
    (∀ i : Fin m, itemEntry d i.val ≠ 0 → digit v = itemEntry d i.val) ↔ d=none ∨ v=d.map Prod.fst := by
  constructor
  · intro f
    have a := f ⟨0,by omega⟩
    have b := f ⟨1,by omega⟩
    rcases d with _|⟨(_|_),(_|_)⟩ <;> rcases v with _|(_|_) <;> simp [itemEntry,phase,digit] at a b ⊢
  · intro h i
    rcases d with _|⟨(_|_),(_|_)⟩ <;> rcases v with _|(_|_) <;>
      by_cases odd : i.val%2=1 <;> simp [itemEntry,phase,digit,odd] at h ⊢

private theorem item_half {m : ℕ} (hm : 2≤m) (d : Option (Bool×Bool)) (v : Option Bool) :
    (∀ i : Fin m, itemEntry d i.val ≠ 0 → phase true i.val*digit v = itemEntry d i.val) ↔
      d=none ∨ v=d.map Prod.snd := by
  constructor
  · intro f
    have a := f ⟨0,by omega⟩
    have b := f ⟨1,by omega⟩
    rcases d with _|⟨(_|_),(_|_)⟩ <;> rcases v with _|(_|_) <;> simp [itemEntry,phase,digit] at a b ⊢
  · intro h i
    rcases d with _|⟨(_|_),(_|_)⟩ <;> rcases v with _|(_|_) <;>
      by_cases odd : i.val%2=1 <;> simp [itemEntry,phase,digit,odd] at h ⊢

private theorem pe_two {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (k : Fin e.length) : 2≤e.get k := by
  obtain ⟨even,pos⟩ := row.2.2.1 _ (List.get_mem e k)
  omega

private theorem cap_orient {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (I A B) :
    lsub (capVector p n e I) (stableVector p n e A B) ↔ L40MSQ.orientIn I B = true := by
  simp only [L40MSQ.orientIn,decide_eq_true_eq]
  constructor
  · intro f k
    apply (item_orient (pe_two row k) ..).mp
    intro i
    simpa only [capVector,stableVector,joinRow_pe] using f (peCell p n e k i)
  · intro f j
    rcases every_row_cell p n e j with ⟨k,i,rfl⟩ | ⟨k,i,rfl⟩ | ⟨k,i,rfl⟩
    · simp [capVector,joinRow_po]
    · simp [capVector,joinRow_no]
    · simpa only [capVector,stableVector,joinRow_pe] using (item_orient (pe_two row k) ..).mpr (f k) i

private theorem cap_half {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (I A B) :
    lsub (capVector p n e I) (antiVector p n e A B) ↔ L40MSQ.halfIn I B = true := by
  simp only [L40MSQ.halfIn,decide_eq_true_eq]
  constructor
  · intro f k
    apply (item_half (pe_two row k) ..).mp
    intro i
    simpa only [capVector,antiVector,joinRow_pe] using f (peCell p n e k i)
  · intro f j
    rcases every_row_cell p n e j with ⟨k,i,rfl⟩ | ⟨k,i,rfl⟩ | ⟨k,i,rfl⟩
    · simp [capVector,joinRow_po]
    · simp [capVector,joinRow_no]
    · simpa only [capVector,antiVector,joinRow_pe] using (item_half (pe_two row k) ..).mpr (f k) i

private theorem lsub_neg {r : ℕ} (X Y : Vec r) : lsub (-X) (-Y) ↔ lsub X Y := by simp [lsub]

private theorem lsub_act {r : ℕ} (w : SPerm r) (X Y : Vec r) :
    lsub (spAct w X) (spAct w Y) ↔ lsub X Y := by
  constructor
  · intro h i
    have hh := h (w.1 i)
    cases b : w.2 (w.1 i) <;> simpa [spAct,b] using hh
  · intro h i
    cases b : w.2 i <;> simpa [spAct,b] using h (w.1.symm i)

private def capLen (e : List ℕ) (a : ℕ) (I : Fin e.length → Option (Bool × Bool)) :=
  (L40MSQ.beta e a I-a)/2
private def capRoot (r a L : ℕ) (s : Bool) :=
  if s then Ref r .S (capChord r a L) else capChord r a L
private def capLabel {r : ℕ} (w : SPerm r) (X : Vec r) (s : Bool) :=
  if s then -spAct w X else X
private def capLeft (r : ℕ) (a b : ℕ) (s : Bool) : ℤ := if s then 2*(r:ℤ)-b else a
private def capRight (r : ℕ) (a b : ℕ) (s : Bool) : ℤ := if s then 2*(r:ℤ)-a else b

private structure CapFacts (p n e : List ℕ) (a : Fin (L40MS.rk p n e+1)) (I : Fin e.length → Option (Bool × Bool)) : Prop where
  bounds : 0<a.val ∧ a.val<L40MSQ.beta e a.val I ∧ L40MSQ.beta e a.val I ≤ L40MS.rk p n e
  length_eq : a.val+2*capLen e a.val I=L40MSQ.beta e a.val I
  valid : ∀ s, capRoot (L40MS.rk p n e) a.val (capLen e a.val I) s ∈ polyElems (L40MS.rk p n e)
  signed : ∀ s, Signed (capLabel (stdRep p n e) (capVector p n e I) s)
  weight : ∀ s, supportSize (capLabel (stdRep p n e) (capVector p n e I) s) = capLen e a.val I-1
  left : ∀ s, 2*wrep (L40MS.rk p n e) (capRoot (L40MS.rk p n e) a.val (capLen e a.val I) s)-3 =
    capLeft (L40MS.rk p n e) a.val (L40MSQ.beta e a.val I) s
  right : ∀ s, capLeft (L40MS.rk p n e) a.val (L40MSQ.beta e a.val I) s+2*(capLen e a.val I:ℤ) =
    capRight (L40MS.rk p n e) a.val (L40MSQ.beta e a.val I) s
  pts : ∀ x, x ∈ (realize p n e (.C a I)).val ↔ ∃ s, x =
    (Theta _ (capRoot (L40MS.rk p n e) a.val (capLen e a.val I) s),(2:ℤ) • capLabel (stdRep p n e) (capVector p n e I) s)

theorem cap_facts (hb : BIJ) (hp : POLYS) {p n e : List ℕ} (row : L40MS.IsMSRow p n e)
    (hn : 4 ≤ L40MS.rk p n e) {a I} (hq : .C a I ∈ L40MSQ.qverts p n e) : CapFacts p n e a I := by
  let r := L40MS.rk p n e
  let β := L40MSQ.beta e a.val I
  let L := capLen e a.val I
  let E := capChord r a.val L
  let X := capVector p n e I
  let w := stdRep p n e
  have hv := MSQAux.mem_qv.mp hq
  simp only [L40MSQ.isQVx,L40MS.qv,Bool.and_eq_true,decide_eq_true_eq] at hv
  have len : a.val+2*L=β := by dsimp [L,capLen,β]; omega
  have hL : 2≤L := by dsimp [L,capLen]; omega
  have read := cap_read hn a.val L hv.1.1.1 hL (by dsimp [β] at len; omega)
  have V : E ∈ polyElems r := read.1
  have pol := (hp hb r hn).1 Fold.S E V
  have left : 2*wrep r E-3=a.val := read.2.1
  have mid : 0 < chordMid r (ppos E) L := by rw [read.2.2]; omega
  have he : PE.P (ppos E) L = E := rfl
  have nv : ppos E < r := (DNM1Aux.p_mem.mp V).1
  have epsE : sF r .S (Theta r E) = -1 := by
    rw [pol.2.2,← he,chord_ref_sign hn nv,if_neg mid.ne']
  have gx : gAct r .S w (Theta r E,(2:ℤ) • X) = (Theta r (Ref r .S E),(2:ℤ) • (-spAct w X)) := by
    apply Prod.ext pol.2.1
    change sF r .S (Theta r E) • spAct w ((2:ℤ) • X) = _
    rw [epsE,act_scale,neg_one_smul,smul_neg]
  have size := cap_size row I
  have sz : supportSize X=L-1 := by
    change 2*supportSize X = _ at size
    dsimp [β,L40MSQ.beta] at len
    omega
  refine ⟨⟨by omega,by change a.val<β; omega,hv.1.2.2⟩,len,?_,?_,?_,?_,?_,?_⟩
  · intro s; cases s <;> first | exact V | exact pol.1
  · intro s
    cases s with
    | false => exact cap_signed p n e I
    | true =>
      intro j
      have hh := act_signed w (cap_signed p n e I) j
      rcases hh with h|h|h <;> simp [capLabel,w,X,h]
  · intro s
    cases s with
    | false => exact sz
    | true =>
      change supportSize (-spAct w X)=L-1
      have neg : supportSize (-spAct w X)=supportSize (spAct w X) := by simp [supportSize]
      rw [neg,supportSize_act w X]
      exact sz
  · intro s
    cases s with
    | false => exact left
    | true =>
      have ref := reflected_window (n:=r) (L:=L) hn nv
      rw [if_neg mid.ne',he] at ref
      have dist : (a.val:ℤ)+2*(L:ℤ)=(β:ℤ) := by exact_mod_cast len
      change 2*wrep r (Ref r .S E)-3=2*(r:ℤ)-β
      omega
  · intro s; cases s <;> simp [capLeft,capRight] <;> dsimp [β,L] at len <;> omega
  · intro x
    change x∈{(Theta r E,(2:ℤ) • X),gAct r .S w (Theta r E,(2:ℤ) • X)} ↔ _
    rw [gx]
    simp [Bool.exists_bool,capRoot,capLabel,E,w,X,L,r]

private theorem mirror_diamTest {r t : ℕ} {a b : ℤ} (tr : 0<t ∧ t<r) (ab : 0<a ∧ a<b ∧ b≤r)
    (X P Q : Vec r) (part : complementary P Q) :
    diamTest (2*(r:ℤ)-b) (2*(r:ℤ)-a) t X P Q ↔
      (b≤t ∧ lsub X (-P)) ∨ ((t:ℤ)≤a ∧ lsub X Q) := by
  have f (s z : Bool) : covers r (2*(r:ℤ)-b) (2*(r:ℤ)-a) (offsetD t s) z ↔
      (s=false ∧ z=false) ∨ (s=true ∧ ((b≤t ∧ z=true) ∨ ((t:ℤ)≤a ∧ z=false))) := by
    cases s <;> cases z <;> simp [covers,offsetD] <;> omega
  have part' : complementary (-P) Q := by
    intro i; rcases part i with ⟨a|a,b⟩|⟨a,b|b⟩ <;> simp [a,b]
  have hj := (joint_labels X (-P) Q part').1
  have hk := (joint_labels X P Q part).2
  simp only [diamTest,Bool.forall_bool,Bool.exists_bool,f]
  simp [endpoint] at * <;> tauto

private theorem DC_edge (hb : BIJ) (hp : POLYS) (hz : FZD) (ht : TRANSDIM)
    {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (hn : 4≤L40MS.rk p n e)
    {P E N H a I} (hx : .N (.D P E N H)∈L40MSQ.qverts p n e) (hq : .C a I∈L40MSQ.qverts p n e) :
    {realize p n e (.N (.D P E N H)),realize p n e (.C a I)} ∈ Kc _ Fold.S (stdRep p n e) ↔
      L40MSQ.qadj p n e (.N (.D P E N H)) (.C a I) = true := by
  let r := L40MS.rk p n e
  let w := stdRep p n e
  let t := L40MS.tau p e P E
  let A := stableVector p n e P E
  let B := antiVector p n e N H
  let c := rowColour r t (B-A)
  let X := capVector p n e I
  let L := capLen e a.val I
  let β := L40MSQ.beta e a.val I
  have facts := cap_facts hb hp row hn hq
  have hd := MSQAux.mem_qv.mp hx
  simp only [L40MSQ.isQVx,L40MS.isVx,L40MS.qv,Bool.and_eq_true,decide_eq_true_eq] at hd
  have part : complementary A B := D_partition P E N H hd.1.1.1 hd.1.1.2 hd.1.2
  have lim := diameter_level_bound row P E
  have tr : 0<t ∧ t<r := by dsimp [r,t]; omega
  have ab : 0<(a.val:ℤ) ∧ (a.val:ℤ)<β ∧ (β:ℤ)≤r := by exact_mod_cast facts.bounds
  have xyz (s : Bool) : PE.P (ppos (capRoot r a.val L s)) L = capRoot r a.val L s := by cases s <;> rfl
  have criterion (s : Bool) :
      (∀ b, IsFace r {dPoint r t c A B b,(Theta r (capRoot r a.val L s),(2:ℤ) • capLabel w X s)}) ↔
      diamTest (capLeft r a.val β s) (capRight r a.val β s) t (capLabel w X s) A B := by
    have h := one_chord_D_tests (r:=r) (L:=L) hb hz hn hd.2.1 tr.2 (rowColour_good hn t (B-A)).1
      (v:=ppos (capRoot r a.val L s)) ((xyz s).symm ▸ facts.valid s) A B (capLabel w X s) part
      (facts.signed s) (facts.weight s) (D_point_parity hb hp hz ht row hn P E N H hx)
      _ _ ((xyz s).symm ▸ facts.left s) (facts.right s)
    simpa only [xyz s] using h
  have eq : ({realize p n e (.N (.D P E N H)),realize p n e (.C a I)} ∈ Kc _ Fold.S w) ↔
      ∀ s, diamTest (capLeft r a.val β s) (capRight r a.val β s) t (capLabel w X s) A B := by
    rw [edge_point_tests hb hp hz ht row hn hx hq]
    constructor
    · intro h s
      exact (criterion s).mp fun b => h _ ((D_mem_points P E N H _).mpr ⟨b,rfl⟩) _ ((facts.pts _).mpr ⟨s,rfl⟩)
    · intro h z hm z' hm'
      obtain ⟨b,rfl⟩ := (D_mem_points P E N H _).mp hm
      obtain ⟨s,rfl⟩ := (facts.pts _).mp hm'
      exact (criterion s).mpr (h s) b
  rw [eq]
  simp only [Bool.forall_bool,capLeft,capRight,capLabel,Bool.false_eq_true,if_false,if_true]
  rw [cap_diamTest tr ab X A B part,mirror_diamTest tr ab (-spAct w X) A B part]
  have m₁ : lsub (-spAct w X) (-A) ↔ lsub X A := by
    rw [lsub_neg]
    simpa only [show spAct w A=A from stableVector_fixed row ..] using lsub_act w X A
  have m₂ : lsub (-spAct w X) B ↔ lsub X B := by
    have eq : B= -spAct w B := by rw [show spAct w B= -B from antiVector_negated row ..,neg_neg]
    conv_lhs => rw [eq,lsub_neg]
    exact lsub_act w X B
  rw [m₁,m₂,and_self,cap_orient row,cap_half row]
  simp [L40MSQ.qadj,L40MSQ.capN,t,β]

private def intervalConditions {r : ℕ} (a b c d : ℤ) (X Y : Vec r) : Prop :=
  ((a ≤ c ∧ d ≤ b) ∨ (c ≤ a ∧ b ≤ d) ∨ d ≤ a ∨ b ≤ c) ∧
  ((a ≤ c ∧ d ≤ b) → lsub Y X) ∧ ((c ≤ a ∧ b ≤ d) → lsub X Y) ∧
  ((d ≤ a ∨ b ≤ c) → ldisj X Y)

private theorem interval_neg {r : ℕ} (a b c d : ℤ) (X Y : Vec r) :
    intervalConditions a b c d (-X) (-Y) ↔ intervalConditions a b c d X Y := by
  simp only [intervalConditions,lsub_neg]
  have h : ldisj (-X) (-Y) ↔ ldisj X Y := by simp [ldisj]
  rw [h]

private def oppositeShift (r : ℕ) (a b c d : ℤ) : ℤ :=
  if c+d ≤ a+b then 2*(r:ℤ) else -(2*(r:ℤ))

private theorem interval_chord_face (hb : BIJ) (hp : POLYS) (hz : FZD) {r v u L M : ℕ}
    (hn : 4≤r) (hE : PE.P v L ∈ polyElems r) (hG : PE.P u M ∈ polyElems r) (diff : PE.P v L ≠ .P u M)
    (X Y : Vec r) (sx : Signed X) (sy : Signed Y) (cx : supportSize X = L-1) (cy : supportSize Y = M-1)
    (a b c d : ℤ) (aE : 2*wrep r (.P v L)-3=a) (bE : a+2*L=b)
    (cG : 2*wrep r (.P u M)-3=c) (dG : c+2*M=d) :
    IsFace r {(Theta r (.P v L),(2:ℤ) • X),(Theta r (.P u M),(2:ℤ) • Y)} ↔
      intervalConditions a b c d X Y ∧ intervalConditions a b (c+oppositeShift r a b c d)
        (d+oppositeShift r a b c d) X (-Y) := by
  let E := PE.P v L
  let G := PE.P u M
  let H (s t : Bool) := if s=t then (0:ℤ) else oppositeShift r a b c d
  have shift (s t : Bool) : 2*(DNM4AAux.aligned r E G s t-DNM4AAux.sideStart r E s) =
      c-a+H s t := by
    have ord : DNM4AAux.center r G ≤ DNM4AAux.center r E ↔ c+d ≤ a+b := by
      change 2*wrep r (.P u M)+M ≤ 2*wrep r (.P v L)+L ↔ _
      omega
    dsimp [DNM4AAux.aligned,DNM4AAux.sideStart,DNM4AAux.off,DNM4AAux.offset,H,oppositeShift]
    simp only [ord]
    cases s <;> cases t <;> by_cases le : c+d≤a+b <;>
      simp [le,E,G] <;> omega
  have boxes (s t : Bool) :
      (far r G t ⊆ far r E s ↔ a ≤ c+H s t ∧ d+H s t ≤ b) ∧
      (far r E s ⊆ far r G t ↔ c+H s t ≤ a ∧ b ≤ d+H s t) ∧
      (Disjoint (far r E s) (far r G t) ↔ d+H s t ≤ a ∨ b ≤ c+H s t) := by
    have z := DNM4AAux.boxes (E:=E) (F:=G) hn (DNM1Aux.p_mem.mp hE).2 (DNM1Aux.p_mem.mp hG).2 s t
    rw [z.1,z.2.2,disjoint_comm,z.2.1]
    have eq := shift s t
    change (_ ∧ _ + (M:ℤ) ≤ _ + L ↔ _) ∧ (_ ∧ _ + (L:ℤ) ≤ _ + M ↔ _) ∧
      (_ + (M:ℤ) ≤ _ ∨ _ + (L:ℤ) ≤ _ ↔ _)
    omega
  have four : (NestedOrDisjoint (n:=r) E G ∧ chordTests E G X Y) ↔ ∀ s t,
      intervalConditions a b (c+H s t) (d+H s t) (side s X) (side t Y) := by
    constructor
    · rintro ⟨lam,test⟩ s t
      have l := lam s t
      have z := test s t
      rcases boxes s t with ⟨sub,rev,dis⟩
      have opposite : Disjoint (far r G t) (far r E s) ↔ _ := disjoint_comm.trans dis
      rw [sub,rev,opposite] at l
      rw [rev,sub,dis] at z
      exact ⟨l,z.2.1,z.1,z.2.2⟩
    · intro f
      constructor
      · intro s t
        rcases boxes s t with ⟨sub,rev,dis⟩
        have opposite : Disjoint (far r G t) (far r E s) ↔ _ := disjoint_comm.trans dis
        rw [sub,rev,opposite]
        exact (f s t).1
      · intro s t
        rcases boxes s t with ⟨sub,rev,dis⟩
        rw [rev,sub,dis]
        exact ⟨(f s t).2.2.1,(f s t).2.1,(f s t).2.2.2⟩
  refine (chord_pair_face_iff hb hp hz hn hE hG diff X Y sx sy cx cy).trans (four.trans ?_)
  simp only [Bool.forall_bool,H,Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true,
    add_zero,side_false,side_true]
  have mirror := interval_neg a b (c+oppositeShift r a b c d) (d+oppositeShift r a b c d) X (-Y)
  simp only [neg_neg] at mirror
  rw [interval_neg,mirror]
  tauto

private def separateSupport {r : ℕ} (X Y : Vec r) := ∀ i, X i=0 ∨ Y i=0

private theorem separateSupport_neg {r : ℕ} (X Y : Vec r) : separateSupport X (-Y) ↔ separateSupport X Y := by
  simp [separateSupport]

private theorem separateSupport_iff {r : ℕ} {X Y : Vec r} (sx : Signed X) (sy : Signed Y) :
    separateSupport X Y ↔ ldisj X Y ∧ ldisj X (-Y) := by
  constructor
  · intro h
    constructor <;> intro i hi <;> have hz := (h i).resolve_left hi <;> simp [hz,Ne.symm hi]
  · rintro ⟨pos,neg⟩ i
    by_cases h : X i=0
    · exact Or.inl h
    · have p := pos i h
      have q : -(Y i) ≠ X i := neg i h
      have a := sx i
      have b := sy i
      exact Or.inr (by omega)

private theorem incl_no_opposite {r : ℕ} {X Y : Vec r} (h : lsub Y X ∨ lsub X Y) :
    ldisj X (-Y) := by
  intro i hi eq
  change -(Y i) = X i at eq
  rcases h with H|H
  · have p := H i (by omega)
    omega
  · have p := H i hi
    omega

private theorem interval_separated {r : ℕ} {a b c d : ℤ} (ap : a<b) (cp : c<d)
    (sep : d≤a ∨ b≤c) (X Y : Vec r) : intervalConditions a b c d X Y ↔ ldisj X Y := by
  have h : ¬(a≤c ∧ d≤b) := by omega
  have g : ¬(c≤a ∧ b≤d) := by omega
  simp [intervalConditions,h,g,sep]

private theorem interval_main {r : ℕ} {a b c d : ℤ} (ap : a<b) (cp : c<d)
    (ne : a≠c ∨ b≠d) (X Y : Vec r) (sx : Signed X) (sy : Signed Y) :
    intervalConditions a b c d X Y ∧ ldisj X (-Y) ↔
      ((a≤c ∧ d≤b) ∧ lsub Y X) ∨ ((c≤a ∧ b≤d) ∧ lsub X Y) ∨ ((d≤a ∨ b≤c) ∧ separateSupport X Y) := by
  by_cases inside : a≤c ∧ d≤b
  · have outside : ¬ (c≤a ∧ b≤d) := by omega
    have sep : ¬ (d≤a ∨ b≤c) := by omega
    simp only [intervalConditions,inside,outside,sep,true_or,true_implies,false_implies,
      and_true,true_and,false_and,or_false,false_or]
    exact ⟨And.left,fun h => ⟨h,incl_no_opposite (Or.inl h)⟩⟩
  by_cases outside : c≤a ∧ b≤d
  · have sep : ¬ (d≤a ∨ b≤c) := by omega
    simp only [intervalConditions,inside,outside,sep,true_or,true_implies,false_implies,
      and_true,true_and,false_and,or_false,false_or]
    exact ⟨And.left,fun h => ⟨h,incl_no_opposite (Or.inr h)⟩⟩
  by_cases sep : d≤a ∨ b≤c
  · rw [interval_separated ap cp sep]
    simpa only [inside,outside,sep,false_and,true_and,false_or] using (separateSupport_iff sx sy).symm
  · simp [intervalConditions,inside,outside,sep]

private theorem item_zero_iff {m : ℕ} (hm : 2≤m) (d : Option (Bool×Bool)) :
    (∀ i : Fin m, itemEntry d i.val = 0) ↔ d=none := by
  constructor
  · intro h
    have a := h ⟨0,by omega⟩
    have b := h ⟨1,by omega⟩
    rcases d with _|⟨(_|_),(_|_)⟩ <;> simp [itemEntry,digit,phase] at a b ⊢
  · rintro rfl i
    simp [itemEntry,digit]

private theorem cap_avoids {p n e : List ℕ} (row : L40MS.IsMSRow p n e)
    (I : Fin e.length → Option (Bool × Bool)) (V : Vec (L40MS.rk p n e)) (σ : Fin e.length → Option Bool)
    (pe : ∀ k i, V (peCell p n e k i)=0 ↔ σ k=none) :
    separateSupport (capVector p n e I) V ↔ L40MSQ.avoids I σ=true := by
  simp only [L40MSQ.avoids,decide_eq_true_eq]
  constructor
  · intro h k
    by_cases z : σ k=none
    · exact Or.inr z
    · apply Or.inl
      apply (item_zero_iff (pe_two row k) _).mp
      intro i
      have atCell := (h (peCell p n e k i)).resolve_right (fun v => z ((pe k i).mp v))
      simpa only [capVector,joinRow_pe] using atCell
  · intro h j
    rcases every_row_cell p n e j with ⟨k,i,rfl⟩|⟨k,i,rfl⟩|⟨k,i,rfl⟩
    · simp [capVector,joinRow_po]
    · simp [capVector,joinRow_no]
    · rcases h k with v|v
      · left
        simpa only [capVector,joinRow_pe] using (item_zero_iff (pe_two row k) _).mpr v i
      · exact Or.inr ((pe k i).mpr v)

private theorem item_incl_iff {m : ℕ} (hm : 2≤m) (d e : Option (Bool×Bool)) :
    (∀ i : Fin m, itemEntry d i.val ≠ 0 → itemEntry e i.val = itemEntry d i.val) ↔ d=none ∨ d=e := by
  constructor
  · intro h
    have a := h ⟨0,by omega⟩
    have b := h ⟨1,by omega⟩
    rcases d with _|⟨(_|_),(_|_)⟩ <;> rcases e with _|⟨(_|_),(_|_)⟩ <;>
      simp [itemEntry,digit,phase] at a b ⊢
  · rintro (rfl|rfl) i <;> simp [itemEntry,digit]

private theorem cap_incl_items {p n e : List ℕ} (row : L40MS.IsMSRow p n e)
    (I J : Fin e.length → Option (Bool × Bool)) :
    lsub (capVector p n e I) (capVector p n e J) ↔ L40MSQ.inclI I J = true := by
  simp only [L40MSQ.inclI,decide_eq_true_eq]
  constructor
  · intro h k
    apply (item_incl_iff (pe_two row k) ..).mp
    intro i
    simpa only [capVector,joinRow_pe] using h (peCell p n e k i)
  · intro h j
    rcases every_row_cell p n e j with ⟨k,i,rfl⟩|⟨k,i,rfl⟩|⟨k,i,rfl⟩
    · simp [capVector,joinRow_po]
    · simp [capVector,joinRow_no]
    · simpa only [capVector,joinRow_pe] using (item_incl_iff (pe_two row k) ..).mpr (h k) i

private theorem cap_disj_items {p n e : List ℕ} (row : L40MS.IsMSRow p n e)
    (I J : Fin e.length → Option (Bool × Bool)) :
    let X := capVector p n e I
    let Y := capVector p n e J
    (separateSupport X Y ∧ separateSupport X (spAct (stdRep p n e) Y)) ↔ L40MSQ.disjI I J = true := by
  let X := capVector p n e I
  let Y := capVector p n e J
  let Z := spAct (stdRep p n e) Y
  have combine : (separateSupport X Y ∧ separateSupport X Z) ↔ separateSupport X (Y+Z) := by
    constructor
    · rintro ⟨h,g⟩ i
      have hh := h i
      have gg := g i
      change X i = 0 ∨ Y i + Z i = 0
      omega
    · intro h
      constructor <;> intro i <;> have hh := h i <;>
        have gg : Y i=0 ∨ Z i=0 := cap_disjoint row J i <;>
        change X i=0 ∨ Y i + Z i = 0 at hh <;> omega
  have a : Y+Z = capStable p n e J := (cap_fixed_proj row J).1
  have pe (k i) : capStable p n e J (peCell p n e k i)=0 ↔ (J k).map Prod.fst = none := by
    cases v : J k with
    | none => simp [capStable,stableVector,joinRow_pe,v,digit]
    | some d => rcases d with ⟨(_|_),_⟩ <;> simp [capStable,stableVector,joinRow_pe,v,digit]
  change (separateSupport X Y ∧ separateSupport X Z) ↔ _
  rw [combine,a]
  refine (cap_avoids row I _ _ pe).trans ?_
  simp [L40MSQ.avoids,L40MSQ.disjI]

private theorem cut_conditions_normal {r : ℕ} {a b c d c' d' : ℤ} {inside outside : Prop}
    (ap : a<b) (cp : c<d) (cp' : c'<d') (far : d'≤a ∨ b≤c') (notRev : ¬(c≤a ∧ b≤d))
    (inc : a≤c ∧ d≤b ↔ inside) (dis : d≤a ∨ b≤c ↔ outside)
    (X Y : Vec r) (sx : Signed X) (sy : Signed Y) :
    intervalConditions a b c d X Y ∧ intervalConditions a b c' d' X (-Y) ↔
      (outside ∧ separateSupport X Y) ∨ (inside ∧ lsub Y X) := by
  rw [interval_separated ap cp' far,interval_main ap cp (by omega) X Y sx sy]
  rw [inc,dis]
  simp [notRev,or_comm]

private theorem cut_cap_conditions {r : ℕ} (L a b : ℤ) (wide : 0<L ∧ L<r)
    (ab : 0<a ∧ a<b ∧ b≤r) (T mirror : Bool) (X Y : Vec r) (sx : Signed X) (sy : Signed Y) :
    let l := (if T then (r:ℤ) else 0)-L
    let h := (if T then (r:ℤ) else 0)+L
    let c := if mirror then 2*(r:ℤ)-b else a
    let d := if mirror then 2*(r:ℤ)-a else b
    let shift := oppositeShift r l h c d
    let Z := if (!T && mirror) then -Y else Y
    intervalConditions l h c d X Y ∧ intervalConditions l h (c+shift) (d+shift) X (-Y) ↔
      ((if T then b≤(r:ℤ)-L else L≤a) ∧ separateSupport X Z) ∨
      ((if T then (r:ℤ)-L≤a else b≤L) ∧ lsub Z X) := by
  have neg : Signed (-Y) := by intro i; have h := sy i; change (-Y i=0 ∨ -Y i=1 ∨ -Y i= -1); omega
  cases T <;> cases mirror <;> simp only [Bool.not_false,Bool.not_true,Bool.true_and,
    Bool.false_and,Bool.false_eq_true,eq_self,ite_true,ite_false,zero_sub,zero_add]
  · have sh : oppositeShift r (-L) L a b = -(2*(r:ℤ)) := if_neg (by omega)
    rw [sh]
    apply cut_conditions_normal (X:=X) (Y:=Y) <;> first | assumption | omega
  · have sh : oppositeShift r (-L) L (2*(r:ℤ)-b) (2*(r:ℤ)-a) = -(2*(r:ℤ)) := if_neg (by omega)
    rw [sh,and_comm]
    conv_lhs => rhs; rw [← neg_neg Y]
    apply cut_conditions_normal (X:=X) (Y:=-Y) <;> first | assumption | omega
  · have sh : oppositeShift r ((r:ℤ)-L) (r+L) a b = 2*(r:ℤ) := if_pos (by omega)
    rw [sh]
    apply cut_conditions_normal (X:=X) (Y:=Y) <;> first | assumption | omega
  · have sh : oppositeShift r ((r:ℤ)-L) (r+L) (2*(r:ℤ)-b) (2*(r:ℤ)-a) = -(2*(r:ℤ)) := if_neg (by omega)
    rw [sh]
    apply cut_conditions_normal (X:=X) (Y:=Y) <;> first | assumption | omega

private theorem separateSupport_act {r : ℕ} (w : SPerm r) (X Y : Vec r) :
    separateSupport (spAct w X) (spAct w Y) ↔ separateSupport X Y := by
  constructor
  · intro h i
    have H := h (w.1 i)
    cases b : w.2 (w.1 i) <;> simpa [spAct,b] using H
  · intro h i
    cases b : w.2 i <;> simpa [spAct,b] using h (w.1.symm i)

private theorem separateSupport_comm {r : ℕ} (X Y : Vec r) : separateSupport X Y ↔ separateSupport Y X := by
  simp only [separateSupport,or_comm]

private theorem fixed_cap_edge (hb : BIJ) (hp : POLYS) (hz : FZD) (ht : TRANSDIM)
    {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (hn : 4≤L40MS.rk p n e)
    {q : MSQAux.Vertex p n e} (hq : q ∈ L40MSQ.qverts p n e) {a I} (hi : .C a I ∈ L40MSQ.qverts p n e)
    (T : Bool) (v L : ℕ) (A : Vec (L40MS.rk p n e)) (sv : Signed A) (sz : supportSize A=L-1)
    (hE : PE.P v L ∈ polyElems (L40MS.rk p n e))
    (single : (realize p n e q).val = {(Theta _ (.P v L),(2:ℤ) • A)})
    (fixed : spAct (stdRep p n e) A = if T then -A else A)
    (mid : 2*wrep (L40MS.rk p n e) (.P v L) + L-3 = if T then (L40MS.rk p n e:ℤ) else 0) :
    let r := L40MS.rk p n e
    let β := L40MSQ.beta e a.val I
    let X := capVector p n e I
    {realize p n e q,realize p n e (.C a I)} ∈ Kc r Fold.S (stdRep p n e) ↔
      ((if T then (β:ℤ)≤(r:ℤ)-L else (L:ℤ)≤a.val) ∧ separateSupport A X) ∨
      ((if T then (r:ℤ)-L≤a.val else (β:ℤ)≤L) ∧ lsub X A) := by
  let r := L40MS.rk p n e
  let β := L40MSQ.beta e a.val I
  let M := capLen e a.val I
  let G := capRoot r a.val M
  let w := stdRep p n e
  let X := capVector p n e I
  let Y := capLabel w X
  let o : ℤ := if T then (r:ℤ) else 0
  have facts := cap_facts hb hp row hn hi
  have xy (s : Bool) : PE.P (ppos (G s)) M = G s := by cases s <;> rfl
  have ab : 0<(a.val:ℤ) ∧ (a.val:ℤ)<β ∧ (β:ℤ)≤r := by exact_mod_cast facts.bounds
  have lim := (DNM1Aux.p_mem.mp hE).2
  have wide : 0<(L:ℤ) ∧ (L:ℤ)<r := by dsimp [r]; omega
  change 2*wrep r (.P v L)+L-3=o at mid
  have rep (s : Bool) :
      IsFace r {(Theta r (.P v L),(2:ℤ) • A),(Theta r (G s),(2:ℤ) • Y s)} ↔
        ((if T then (β:ℤ)≤(r:ℤ)-L else (L:ℤ)≤a.val) ∧ separateSupport A (if !T && s then -Y s else Y s)) ∨
        ((if T then (r:ℤ)-L≤a.val else (β:ℤ)≤L) ∧ lsub (if !T && s then -Y s else Y s) A) := by
    let c := capLeft r a.val β s
    let d := capRight r a.val β s
    have gl : 2*wrep r (.P (ppos (G s)) M)-3=c := (xy s).symm ▸ facts.left s
    have gr : c+2*(M:ℤ)=d := facts.right s
    have ne : PE.P v L ≠ .P (ppos (G s)) M := by
      intro eq
      have this := congrArg (wrep r) eq
      have lens : L=M := congrArg (plen r) eq
      cases s <;> cases T <;> simp [c,d,o,capLeft,capRight] at gl gr mid <;> omega
    rw [← xy s]
    refine (interval_chord_face (r:=r) hb hp hz hn hE ((xy s).symm ▸ facts.valid s) ne A (Y s) sv
      (facts.signed s) sz (facts.weight s) (o-L) (o+L) c d (by omega) (by omega) gl gr).trans ?_
    exact cut_cap_conditions L a.val β wide ab T s A (Y s) sv (facts.signed s)
  have check := edge_point_tests hb hp hz ht row hn hq hi
  rw [single] at check
  simp only [Finset.mem_singleton,forall_eq] at check
  have reps : ({realize p n e q,realize p n e (.C a I)} ∈ Kc r Fold.S w) ↔
      ∀ s, IsFace r {(Theta r (.P v L),(2:ℤ) • A),(Theta r (G s),(2:ℤ) • Y s)} := by
    refine check.trans ⟨fun h s => h _ ((facts.pts _).mpr ⟨s,rfl⟩),?_⟩
    intro h b hb'
    obtain ⟨s,rfl⟩ := (facts.pts b).mp hb'
    exact h s
  refine reps.trans ((forall_congr' rep).trans ?_)
  have actSep : separateSupport A (spAct w X) ↔ separateSupport A X := by
    have h := separateSupport_act (stdRep p n e) A X
    cases T <;> simp only [Bool.false_eq_true,ite_true,ite_false] at fixed <;> rw [fixed] at h
    · exact h
    · simpa [separateSupport] using h
  have actInc := lsub_act w X A
  change lsub (spAct (stdRep p n e) X) (spAct (stdRep p n e) A) ↔ lsub X A at actInc
  rw [fixed] at actInc
  cases T <;> simp only [Bool.forall_bool,Y,capLabel,Bool.true_and,Bool.false_and,
    Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,neg_neg] at actInc ⊢
  · rw [actSep,actInc,and_self]
  · have inc : lsub (-spAct w X) A ↔ lsub X A := by
      simpa only [neg_neg] using (lsub_neg (spAct w X) (-A)).trans actInc
    rw [separateSupport_neg,actSep,inc,and_self]

private theorem FC_edge (hb : BIJ) (hp : POLYS) (hz : FZD) (ht : TRANSDIM)
    {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (hn : 4≤L40MS.rk p n e)
    {P E a I} (hx : .N (.F P E) ∈ L40MSQ.qverts p n e) (hy : .C a I ∈ L40MSQ.qverts p n e) :
    {realize p n e (.N (.F P E)),realize p n e (.C a I)} ∈ Kc _ Fold.S (stdRep p n e) ↔
      L40MSQ.qadj p n e (.N (.F P E)) (.C a I) = true := by
  let r := L40MS.rk p n e
  let L := L40MS.levF p e P E
  let A := stableVector p n e P E
  let D := axisChord r L 0
  have v := MSQAux.mem_qv.mp hx
  simp only [L40MSQ.isQVx,L40MS.isVx,L40MS.qv,Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨he,_,mid⟩ := axisChord_data hn (0:ℤ) (Or.inl rfl) (L:=L) (by dsimp [L]; omega)
    (by dsimp [L,r]; omega)
  have sz : supportSize A=L-1 := by simp [A,L,stable_size,L40MS.levF]
  have pe (k i) : A (peCell p n e k i)=0 ↔ E k=none := by
    rcases h : E k with _|(_|_) <;> simp [A,stableVector,joinRow_pe,h,digit]
  refine (fixed_cap_edge hb hp hz ht row hn hx hy false (ppos D) L A (stableVector_signed p n e P E)
    sz he rfl (stableVector_fixed row P E) mid).trans ?_
  simp only [Bool.false_eq_true,ite_false]
  rw [separateSupport_comm,cap_avoids row I A E pe,cap_orient row]
  simp [L40MSQ.qadj,L40MSQ.capN,L]

private theorem TC_edge (hb : BIJ) (hp : POLYS) (hz : FZD) (ht : TRANSDIM)
    {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (hn : 4≤L40MS.rk p n e)
    {N E a I} (hx : .N (.T N E) ∈ L40MSQ.qverts p n e) (hy : .C a I ∈ L40MSQ.qverts p n e) :
    {realize p n e (.N (.T N E)),realize p n e (.C a I)} ∈ Kc _ Fold.S (stdRep p n e) ↔
      L40MSQ.qadj p n e (.N (.T N E)) (.C a I) = true := by
  let r := L40MS.rk p n e
  let L := L40MS.levT n e N E
  let A := antiVector p n e N E
  let D := axisChord r L r
  have v := MSQAux.mem_qv.mp hx
  simp only [L40MSQ.isQVx,L40MS.isVx,L40MS.qv,Bool.and_eq_true,decide_eq_true_eq] at v
  have hL : 2≤L ∧ L≤r-1 := by dsimp [L,r]; omega
  obtain ⟨he,_,mid⟩ := axisChord_data hn (r:ℤ) (Or.inr rfl) (L:=L) (by dsimp [L,r]; omega) hL
  have sz : supportSize A=L-1 := by simp [A,L,anti_size,L40MS.levT]
  have pe (k i) : A (peCell p n e k i)=0 ↔ E k=none := by
    rcases h : E k with _|(_|_) <;> by_cases odd : i.val%2=1 <;>
      simp [A,antiVector,joinRow_pe,h,digit,phase,odd]
  refine (fixed_cap_edge hb hp hz ht row hn hx hy true (ppos D) L A (antiVector_signed p n e N E)
    sz he rfl (antiVector_negated row N E) mid).trans ?_
  simp only [ite_true]
  rw [separateSupport_comm,cap_avoids row I A E pe,cap_half row]
  have f : (L40MSQ.beta e a.val I:ℤ)≤(r:ℤ)-L ↔ L40MSQ.beta e a.val I≤r-L := by omega
  have g : (r:ℤ)-L≤a.val ↔ r-L≤a.val := by omega
  rw [f,g]
  simp [L40MSQ.qadj,L40MSQ.capN,r,L]

private def capIntervalAdj {r : ℕ} (a b c d : ℤ) (X Y : Vec r) :=
  ((a≤c ∧ d≤b) ∧ lsub Y X) ∨ ((c≤a ∧ b≤d) ∧ lsub X Y) ∨
    ((d≤a ∨ b≤c) ∧ separateSupport X Y)

private theorem cap_pair_conditions {r : ℕ} (a b c d : ℤ) (ab : 0<a ∧ a<b ∧ b≤r)
    (cd : 0<c ∧ c<d ∧ d≤r) (ne : a≠c ∨ b≠d) (s t : Bool)
    (X Y : Vec r) (sx : Signed X) (sy : Signed Y) :
    let l := if s then 2*(r:ℤ)-b else a
    let h := if s then 2*(r:ℤ)-a else b
    let z := if t then 2*(r:ℤ)-d else c
    let w := if t then 2*(r:ℤ)-c else d
    let sh := oppositeShift r l h z w
    intervalConditions l h z w X Y ∧ intervalConditions l h (z+sh) (w+sh) X (-Y) ↔
      if s=t then capIntervalAdj a b c d X Y else separateSupport X Y := by
  cases s <;> cases t <;> simp only [Bool.true_eq_false,Bool.false_eq_true,ite_false,ite_true]
  · have sep : d+oppositeShift r a b c d ≤ a ∨ b ≤ c+oppositeShift r a b c d := by
      unfold oppositeShift; split <;> omega
    rw [interval_separated (by omega) (by omega) sep,interval_main ab.2.1 cd.2.1 ne X Y sx sy]
    rfl
  · have z : oppositeShift r a b (2*(r:ℤ)-d) (2*(r:ℤ)-c) = -(2*(r:ℤ)) := if_neg (by omega)
    rw [z,interval_separated ab.2.1 (by omega) (Or.inr (by omega)),
      interval_separated ab.2.1 (by omega) (Or.inl (by omega))]
    exact (separateSupport_iff sx sy).symm
  · have z : oppositeShift r (2*(r:ℤ)-b) (2*(r:ℤ)-a) c d = 2*(r:ℤ) := if_pos (by omega)
    rw [z,interval_separated (by omega) cd.2.1 (Or.inl (by omega)),
      interval_separated (by omega) (by omega) (Or.inr (by omega))]
    exact (separateSupport_iff sx sy).symm
  · let x := 2*(r:ℤ)
    let k := oppositeShift r (x-b) (x-a) (x-d) (x-c)
    have sep : x-c+k ≤ x-b ∨ x-a ≤ x-d+k := by
      dsimp [k,x,oppositeShift]; split <;> omega
    change intervalConditions (x-b) (x-a) (x-d) (x-c) X Y ∧
        intervalConditions (x-b) (x-a) (x-d+k) (x-c+k) X (-Y) ↔ _
    rw [interval_separated (by omega) (by omega) sep,interval_main (by omega) (by omega) (by omega) X Y sx sy]
    have p : (x-b≤x-d ∧ x-c≤x-a) ↔ a≤c ∧ d≤b := by omega
    have q : (x-d≤x-b ∧ x-a≤x-c) ↔ c≤a ∧ b≤d := by omega
    have z : (x-c≤x-b ∨ x-a≤x-d) ↔ d≤a ∨ b≤c := by omega
    rw [p,q,z]
    rfl

private theorem cap_label_tests {p n e : List ℕ} (row : L40MS.IsMSRow p n e)
    (I J : Fin e.length → Option (Bool×Bool)) (a b c d : ℤ) :
    let w := stdRep p n e
    let X := capVector p n e I
    let Y := capVector p n e J
    (∀ s t : Bool, if s=t then capIntervalAdj a b c d (capLabel w X s) (capLabel w Y t)
      else separateSupport (capLabel w X s) (capLabel w Y t)) ↔
    ((a≤c ∧ d≤b) ∧ L40MSQ.inclI J I = true) ∨ ((c≤a ∧ b≤d) ∧ L40MSQ.inclI I J = true) ∨
      ((d≤a ∨ b≤c) ∧ L40MSQ.disjI I J = true) := by
  let w := stdRep p n e
  let X := capVector p n e I
  let Y := capVector p n e J
  have eqY : spAct w (spAct w Y)=Y := (cap_fixed_proj row J).2.2
  have dX : separateSupport X (spAct w X) := cap_disjoint row I
  have dY : separateSupport Y (spAct w Y) := cap_disjoint row J
  have cross : separateSupport (spAct w X) Y ↔ separateSupport X (spAct w Y) := by
    simpa only [eqY] using separateSupport_act w X (spAct w Y)
  have reduced : (∀ s t : Bool, if s=t then capIntervalAdj a b c d (capLabel w X s) (capLabel w Y t)
      else separateSupport (capLabel w X s) (capLabel w Y t)) ↔
      capIntervalAdj a b c d X Y ∧ separateSupport X (spAct w Y) := by
    have negL (U V : Vec (L40MS.rk p n e)) : separateSupport (-U) V ↔ separateSupport U V := by simp [separateSupport]
    simp only [Bool.forall_bool,Bool.true_eq_false,Bool.false_eq_true,capLabel,ite_true,ite_false,capIntervalAdj,
      lsub_neg,lsub_act,separateSupport_neg,negL,separateSupport_act,cross]
    tauto
  have force (h : lsub Y X ∨ lsub X Y) : separateSupport X (spAct w Y) := by
    intro i
    rcases h with h|h
    · have hw := (lsub_act w Y X).mpr h
      rcases dX i with z|z
      · exact Or.inl z
      · right; by_contra hn; exact hn ((hw i hn).symm.trans z)
    · rcases dY i with z|z
      · left; by_contra hn; exact hn ((h i hn).symm.trans z)
      · exact Or.inr z
  refine reduced.trans ?_
  have dis : separateSupport X Y ∧ separateSupport X (spAct w Y) ↔ L40MSQ.disjI I J = true := cap_disj_items row I J
  rw [← cap_incl_items row J I,← cap_incl_items row I J,← dis]
  change capIntervalAdj a b c d X Y ∧ separateSupport X (spAct w Y) ↔ _
  unfold capIntervalAdj
  constructor
  · rintro ⟨h,sep⟩
    rcases h with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h.1,h.2,sep⟩)
  · rintro (h|h|h)
    · exact ⟨Or.inl h,force (Or.inl h.2)⟩
    · exact ⟨Or.inr (Or.inl h),force (Or.inr h.2)⟩
    · exact ⟨Or.inr (Or.inr ⟨h.1,h.2.1⟩),h.2.2⟩

private theorem cap_same_labels (hb : BIJ) {r : ℕ} (hn : 4≤r) {E G : PE} {X Y : Vec r}
    (roots : E=G) (face : IsFace r {(Theta r E,(2:ℤ) • X),(Theta r G,(2:ℤ) • Y)}) : X=Y := by
  have eq := face_singlevalued hb hn _ face (x := (Theta r E,(2:ℤ) • X)) (y := (Theta r G,(2:ℤ) • Y))
    (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (congrArg (Theta r) roots)
  exact scale_inj (congrArg Prod.snd eq)

private theorem CC_equal (hb : BIJ) (hp : POLYS) (hz : FZD) (ht : TRANSDIM)
    {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (hn : 4≤L40MS.rk p n e)
    {a I c J} (hx : .C a I∈L40MSQ.qverts p n e) (hy : .C c J∈L40MSQ.qverts p n e)
    (ne : (.C a I : MSQAux.Vertex p n e) ≠ .C c J) (coincide : (a.val=c.val ∧ L40MSQ.beta e a.val I=L40MSQ.beta e c.val J)) :
    {realize p n e (.C a I),realize p n e (.C c J)} ∈ Kc _ Fold.S (stdRep p n e) ↔
      L40MSQ.qadj p n e (.C a I) (.C c J) = true := by
  let r := L40MS.rk p n e
  let w := stdRep p n e
  let b := L40MSQ.beta e a.val I
  let d := L40MSQ.beta e c.val J
  let L := capLen e a.val I
  let M := capLen e c.val J
  let E := capRoot r a.val L
  let G := capRoot r c.val M
  let X := capVector p n e I
  let Y := capVector p n e J
  have f := cap_facts hb hp row hn hx
  have g := cap_facts hb hp row hn hy
  have point := edge_point_tests hb hp hz ht row hn hx hy
  have ac := Fin.ext coincide.1
  have len : L=M := by change (b-a.val)/2=(d-c.val)/2; rw [coincide.1,show b=d from coincide.2]
  have roots : E false=G false := by change capChord r a.val L=capChord r c.val M; rw [ac,len]
  have nq : ¬(L40MSQ.qadj p n e (.C a I) (.C c J) = true) := by
    simp only [L40MSQ.qadj,L40MSQ.capcap,decide_eq_true coincide.1,decide_eq_true coincide.2,
      Bool.true_and,Bool.not_true,Bool.false_and,Bool.false_eq_true,not_false_eq_true]
  rw [iff_false_intro nq,iff_false]
  intro h
  let x := (Theta r (E false),(2:ℤ) • X)
  let y := (Theta r (G false),(2:ℤ) • Y)
  have face : IsFace r {x,y} := point.mp h x ((f.pts x).mpr ⟨false,rfl⟩) y ((g.pts y).mpr ⟨false,rfl⟩)
  have ij : I=J := cap_injective row (cap_same_labels hb hn roots face)
  exact ne (by rw [ac,ij])

private theorem cap_point_pair (hb : BIJ) (hp : POLYS) (hz : FZD) {r : ℕ} (hn : 4≤r)
    {a b c d v u L M : ℕ} (s t : Bool) (E G : PE) (eqE : PE.P v L=E) (eqG : PE.P u M=G)
    (X Y : Vec r) (ve : E ∈ polyElems r) (vg : G ∈ polyElems r) (sx : Signed X) (sy : Signed Y)
    (cx : supportSize X=L-1) (cy : supportSize Y=M-1)
    (ab : 0<(a:ℤ) ∧ (a:ℤ)<b ∧ (b:ℤ)≤r) (cd : 0<(c:ℤ) ∧ (c:ℤ)<d ∧ (d:ℤ)≤r)
    (ne : (a:ℤ)≠c ∨ (b:ℤ)≠d)
    (leftE : 2*wrep r E-3=capLeft r a b s) (rightE : capLeft r a b s+2*(L:ℤ)=capRight r a b s)
    (leftG : 2*wrep r G-3=capLeft r c d t) (rightG : capLeft r c d t+2*(M:ℤ)=capRight r c d t) :
    IsFace r {(Theta r E,(2:ℤ) • X),(Theta r G,(2:ℤ) • Y)} ↔
      if s=t then capIntervalAdj a b c d X Y else separateSupport X Y := by
  subst E
  subst G
  have di : PE.P v L ≠ .P u M := by
    intro eq
    have eqL : L=M := congrArg (plen r) eq
    have wl := congrArg (wrep r) eq
    have hl := leftE.symm.trans ((congrArg (fun z:ℤ => 2*z-3) wl).trans leftG)
    have hr : capRight r a b s=capRight r c d t := by rw [← rightE,← rightG,hl,eqL]
    cases s <;> cases t <;> simp [capLeft,capRight] at hl hr <;> omega
  refine (interval_chord_face (r:=r) hb hp hz hn ve vg di X Y sx sy cx cy _ _ _ _ leftE rightE leftG rightG).trans ?_
  exact cap_pair_conditions a b c d ab cd ne s t X Y sx sy

private theorem cap_distinct_rule (e : List ℕ) (a c : ℕ) (I J : Fin e.length → Option (Bool×Bool))
    (ne : ¬(a=c ∧ L40MSQ.beta e a I=L40MSQ.beta e c J)) :
    ((a≤c ∧ L40MSQ.beta e c J≤L40MSQ.beta e a I) ∧ L40MSQ.inclI J I=true) ∨
    ((c≤a ∧ L40MSQ.beta e a I≤L40MSQ.beta e c J) ∧ L40MSQ.inclI I J=true) ∨
    ((L40MSQ.beta e c J≤a ∨ L40MSQ.beta e a I≤c) ∧ L40MSQ.disjI I J=true) ↔
      L40MSQ.capcap e a I c J=true := by
  simp only [L40MSQ.capcap,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    Bool.and_eq_false_iff,decide_eq_true_eq,decide_eq_false_iff_not]
  tauto

private theorem CC_edge (hb : BIJ) (hp : POLYS) (hz : FZD) (ht : TRANSDIM)
    {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (hn : 4≤L40MS.rk p n e)
    {a I c J} (hx : .C a I∈L40MSQ.qverts p n e) (hy : .C c J∈L40MSQ.qverts p n e)
    (ne : (.C a I : MSQAux.Vertex p n e) ≠ .C c J) :
    {realize p n e (.C a I),realize p n e (.C c J)} ∈ Kc _ Fold.S (stdRep p n e) ↔
      L40MSQ.qadj p n e (.C a I) (.C c J) = true := by
  let r := L40MS.rk p n e
  let w := stdRep p n e
  let b := L40MSQ.beta e a.val I
  let d := L40MSQ.beta e c.val J
  let L := capLen e a.val I
  let M := capLen e c.val J
  let E := capRoot r a.val L
  let G := capRoot r c.val M
  let X := capVector p n e I
  let Y := capVector p n e J
  have f := cap_facts hb hp row hn hx
  have g := cap_facts hb hp row hn hy
  have Eeq (s : Bool) : PE.P (ppos (E s)) L = E s := by cases s <;> rfl
  have Geq (s : Bool) : PE.P (ppos (G s)) M = G s := by cases s <;> rfl
  have point := edge_point_tests hb hp hz ht row hn hx hy
  by_cases coincide : a.val=c.val ∧ b=d
  · exact CC_equal hb hp hz ht row hn hx hy ne coincide
  have ab : 0<(a.val:ℤ) ∧ (a.val:ℤ)<b ∧ (b:ℤ)≤r := by exact_mod_cast f.bounds
  have cd : 0<(c.val:ℤ) ∧ (c.val:ℤ)<d ∧ (d:ℤ)≤r := by exact_mod_cast g.bounds
  have distinct : (a.val:ℤ)≠c.val ∨ (b:ℤ)≠d := by omega
  have pts : ({realize p n e (.C a I),realize p n e (.C c J)} ∈ Kc r Fold.S w) ↔
      ∀ s t, IsFace r {(Theta r (E s),(2:ℤ) • capLabel w X s),(Theta r (G t),(2:ℤ) • capLabel w Y t)} := by
    refine point.trans ⟨fun h s t => h _ ((f.pts _).mpr ⟨s,rfl⟩) _ ((g.pts _).mpr ⟨t,rfl⟩),?_⟩
    intro h x hm y hm'
    obtain ⟨s,rfl⟩ := (f.pts _).mp hm
    obtain ⟨t,rfl⟩ := (g.pts _).mp hm'
    exact h s t
  have convertOne (s t : Bool) :
      IsFace r {(Theta r (E s),(2:ℤ) • capLabel w X s),(Theta r (G t),(2:ℤ) • capLabel w Y t)} ↔
      if s=t then capIntervalAdj a.val b c.val d (capLabel w X s) (capLabel w Y t)
      else separateSupport (capLabel w X s) (capLabel w Y t) := by
    exact cap_point_pair (r:=r) (a:=a.val) (b:=b) (c:=c.val) (d:=d) (L:=L) (M:=M)
      hb hp hz hn s t (E s) (G t) (Eeq s) (Geq t) (capLabel w X s) (capLabel w Y t)
      (f.valid s) (g.valid t) (f.signed s) (g.signed t) (f.weight s) (g.weight t)
      ab cd distinct (f.left s) (f.right s) (g.left t) (g.right t)
  refine (pts.trans ((forall_congr' fun s => forall_congr' (convertOne s)).trans (cap_label_tests row I J a.val b c.val d))).trans ?_
  simpa only [Nat.cast_le,L40MSQ.qadj,b,d] using cap_distinct_rule e a.val c.val I J coincide

private def sameEdge {p n e : List ℕ} (x y : MSQAux.Vertex p n e) : Prop :=
  {realize p n e x,realize p n e y} ∈ Kc _ Fold.S (stdRep p n e) ↔ L40MSQ.qadj p n e x y = true

private theorem sameEdge_swap {p n e : List ℕ} {x y : MSQAux.Vertex p n e} (h : sameEdge y x) : sameEdge x y := by
  unfold sameEdge at h ⊢
  rw [Finset.pair_comm]
  exact h.trans (MSQAux.qadj_swap y x)

private theorem edges_F (hb : BIJ) (hp : POLYS) (hz : FZD) (ht : TRANSDIM)
    {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (hn : 4≤L40MS.rk p n e) (P E) (y : MSQAux.Vertex p n e)
    (hx : (.N (.F P E)) ∈ L40MSQ.qverts p n e) (hy : y ∈ L40MSQ.qverts p n e) (ne : (.N (.F P E)) ≠ y) :
    sameEdge (.N (.F P E)) y := by
  rcases y with (⟨U,V⟩|⟨U,V⟩|⟨U,V,W,Z⟩)|⟨u,J⟩
  · exact FF_edge hb hp hz ht row hn P E U V hx hy ne
  · exact FT_edge hb hp hz ht row hn P E U V hx hy
  · exact sameEdge_swap (DF_edge hb hp hz ht row hn hy hx)
  · exact FC_edge hb hp hz ht row hn hx hy

private theorem edges_T (hb : BIJ) (hp : POLYS) (hz : FZD) (ht : TRANSDIM)
    {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (hn : 4≤L40MS.rk p n e) (N E) (y : MSQAux.Vertex p n e)
    (hx : (.N (.T N E)) ∈ L40MSQ.qverts p n e) (hy : y ∈ L40MSQ.qverts p n e) (ne : (.N (.T N E)) ≠ y) :
    sameEdge (.N (.T N E)) y := by
  rcases y with (⟨U,V⟩|⟨U,V⟩|⟨U,V,W,Z⟩)|⟨u,J⟩
  · exact sameEdge_swap (FT_edge hb hp hz ht row hn U V N E hy hx)
  · exact TT_edge hb hp hz ht row hn N E U V hx hy ne
  · exact sameEdge_swap (DT_edge hb hp hz ht row hn hy hx)
  · exact TC_edge hb hp hz ht row hn hx hy

private theorem edges_D (hb : BIJ) (hp : POLYS) (hz : FZD) (ht : TRANSDIM)
    {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (hn : 4≤L40MS.rk p n e) (P E N H) (y : MSQAux.Vertex p n e)
    (hx : (.N (.D P E N H)) ∈ L40MSQ.qverts p n e) (hy : y ∈ L40MSQ.qverts p n e) (ne : (.N (.D P E N H)) ≠ y) :
    sameEdge (.N (.D P E N H)) y := by
  rcases y with (⟨U,V⟩|⟨U,V⟩|⟨U,V,W,Z⟩)|⟨u,J⟩
  · exact DF_edge hb hp hz ht row hn hx hy
  · exact DT_edge hb hp hz ht row hn hx hy
  · exact DD_edge hb hp hz ht row hn hx hy ne
  · exact DC_edge hb hp hz ht row hn hx hy

private theorem edges_C (hb : BIJ) (hp : POLYS) (hz : FZD) (ht : TRANSDIM)
    {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (hn : 4≤L40MS.rk p n e) (a I) (y : MSQAux.Vertex p n e)
    (hx : (.C a I) ∈ L40MSQ.qverts p n e) (hy : y ∈ L40MSQ.qverts p n e) (ne : (.C a I) ≠ y) :
    sameEdge (.C a I) y := by
  rcases y with (⟨U,V⟩|⟨U,V⟩|⟨U,V,W,Z⟩)|⟨u,J⟩
  · exact sameEdge_swap (FC_edge hb hp hz ht row hn hy hx)
  · exact sameEdge_swap (TC_edge hb hp hz ht row hn hy hx)
  · exact sameEdge_swap (DC_edge hb hp hz ht row hn hy hx)
  · exact CC_edge hb hp hz ht row hn hx hy ne

theorem realize_edges (hb : BIJ) (hp : POLYS) (hz : FZD) (ht : TRANSDIM)
    {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (hn : 4≤L40MS.rk p n e) (x y : MSQAux.Vertex p n e)
    (hx : x ∈ L40MSQ.qverts p n e) (hy : y ∈ L40MSQ.qverts p n e) (ne : x≠y) : sameEdge x y := by
  rcases x with (⟨P,E⟩|⟨N,E⟩|⟨P,E,N,H⟩)|⟨a,I⟩
  · exact edges_F hb hp hz ht row hn P E y hx hy ne
  · exact edges_T hb hp hz ht row hn N E y hx hy ne
  · exact edges_D hb hp hz ht row hn P E N H y hx hy ne
  · exact edges_C hb hp hz ht row hn a I y hx hy ne

theorem faces_of_edge_flag {p n e : List ℕ}
    (φ : AtomC (L40MS.rk p n e) → MSQAux.Vertex p n e)
    (verts : ∀ a ∈ atomsC (L40MS.rk p n e) Fold.S (stdRep p n e), φ a ∈ L40MSQ.qverts p n e)
    (inj : Set.InjOn φ ↑(atomsC (L40MS.rk p n e) Fold.S (stdRep p n e)))
    (edge : ∀ a ∈ atomsC (L40MS.rk p n e) Fold.S (stdRep p n e),
      ∀ b ∈ atomsC (L40MS.rk p n e) Fold.S (stdRep p n e), a ≠ b →
        ({a,b} ∈ Kc _ Fold.S (stdRep p n e) ↔ L40MSQ.qadj p n e (φ a) (φ b) = true))
    (flag : ∀ A : Finset (AtomC (L40MS.rk p n e)),
      A ⊆ atomsC _ Fold.S (stdRep p n e) →
      (A ∈ Kc _ Fold.S (stdRep p n e) ↔
        ∀ a ∈ A, ∀ b ∈ A, a ≠ b → {a,b} ∈ Kc _ Fold.S (stdRep p n e)))
    (A : Finset (AtomC (L40MS.rk p n e))) (hA : A ⊆ atomsC _ Fold.S (stdRep p n e)) :
    A ∈ Kc _ Fold.S (stdRep p n e) ↔ A.image φ ∈ L40MSQ.QMS p n e := by
  classical
  rw [flag A hA, L40MSQ.QMS, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · intro pairs
    constructor
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      exact verts a (hA ha)
    · intro x hx y hy hne
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
      have h : a ≠ b := fun eq => hne (congrArg φ eq)
      exact (edge a (hA ha) b (hA hb) h).mp (pairs a ha b hb h)
  · rintro ⟨_,pairs⟩ a ha b hb h
    exact (edge a (hA ha) b (hA hb) h).mpr
      (pairs _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb)
        (fun eq => h (inj (hA ha) (hA hb) eq)))

private noncomputable abbrev atomVerts (p n e : List ℕ) :=
  atomsC (L40MS.rk p n e) Fold.S (stdRep p n e)

private noncomputable abbrev orbitFaces (p n e : List ℕ) := Kc (L40MS.rk p n e) Fold.S (stdRep p n e)

abbrev vertexEquiv (p n e : List ℕ) :=
  ↥(atomVerts p n e) ≃ ↥(L40MSQ.qverts p n e)

private noncomputable def realizationEquiv (hb : BIJ) (hp : POLYS) (hz : FZD) (ht : TRANSDIM)
    {p n e : List ℕ} (row : L40MS.IsMSRow p n e) (hn : 4 ≤ L40MS.rk p n e) :
    ↥(L40MSQ.qverts p n e) ≃ ↥(atomVerts p n e) :=
  Equiv.ofBijective (fun x => ⟨realize p n e x.val,realize_mem hb hp hz ht row hn _ x.property⟩) (by
    constructor
    · intro x y h
      exact Subtype.ext (realize_inj hb hp hz ht row hn x.property y.property (congrArg Subtype.val h))
    · rintro ⟨a,ha⟩
      obtain ⟨x,hx,eq⟩ := realize_onto hb hp hz ht row hn a ha
      exact ⟨⟨x,hx⟩,Subtype.ext eq⟩)

noncomputable def forward {p n e : List ℕ} (b : vertexEquiv p n e) (a : AtomC (L40MS.rk p n e)) :
    MSQAux.Vertex p n e :=
  if h : a ∈ atomVerts p n e then (b ⟨a,h⟩).val else .N (.F (fun _ => none) (fun _ => none))

noncomputable def backward {p n e : List ℕ} (b : vertexEquiv p n e) (x : MSQAux.Vertex p n e) :
    AtomC (L40MS.rk p n e) :=
  if h : x ∈ L40MSQ.qverts p n e then (b.symm ⟨x,h⟩).val else ⟨∅⟩

theorem assemble {p n e : List ℕ} (b : vertexEquiv p n e)
    (edges : ∀ a d : ↥(atomVerts p n e), a ≠ d →
      ({a.val,d.val} ∈ orbitFaces p n e ↔ L40MSQ.qadj p n e (b a).val (b d).val = true))
    (flag : ∀ A : Finset (AtomC (L40MS.rk p n e)), A ⊆ atomVerts p n e →
      (A ∈ orbitFaces p n e ↔ ∀ a ∈ A, ∀ d ∈ A, a ≠ d → {a,d} ∈ orbitFaces p n e)) :
    (∀ a ∈ atomVerts p n e, forward b a ∈ L40MSQ.qverts p n e ∧ backward b (forward b a) = a) ∧
    (∀ x ∈ L40MSQ.qverts p n e, backward b x ∈ atomVerts p n e ∧ forward b (backward b x) = x) ∧
    ∀ A : Finset (AtomC (L40MS.rk p n e)), A ⊆ atomVerts p n e →
      (A ∈ orbitFaces p n e ↔ A.image (forward b) ∈ L40MSQ.QMS p n e) := by
  classical
  have fw (a) (ha : a ∈ atomVerts p n e) : forward b a = (b ⟨a,ha⟩).val := dif_pos ha
  have bw (x) (hx : x ∈ L40MSQ.qverts p n e) : backward b x = (b.symm ⟨x,hx⟩).val := dif_pos hx
  have left (a) (ha : a ∈ atomVerts p n e) : backward b (forward b a) = a := by
    rw [fw a ha,bw _ (b ⟨a,ha⟩).property]
    exact congrArg Subtype.val (b.symm_apply_apply ⟨a,ha⟩)
  refine ⟨fun a ha => ⟨fw a ha ▸ (b ⟨a,ha⟩).property,left a ha⟩,?_,?_⟩
  · intro x hx
    rw [bw x hx]
    refine ⟨(b.symm ⟨x,hx⟩).property,?_⟩
    rw [fw _ (b.symm ⟨x,hx⟩).property]
    exact congrArg Subtype.val (b.apply_symm_apply ⟨x,hx⟩)
  · apply faces_of_edge_flag
    · intro a ha
      rw [fw a ha]
      exact (b ⟨a,ha⟩).property
    · intro a ha d hd eq
      rw [← left a ha, ← left d hd,eq]
    · intro a ha d hd hne
      rw [fw a ha,fw d hd]
      exact edges ⟨a,ha⟩ ⟨d,hd⟩ (fun h => hne (congrArg Subtype.val h))
    · exact flag

end DNM7MSAux

theorem unitProof_MSMODEL : DNM7MS.MSMODEL := by
  classical
  intro hb hp hz ht p n e row hn
  let iso := DNM7MSAux.realizationEquiv hb hp hz ht row hn
  refine ⟨DNM7MSAux.forward iso.symm, DNM7MSAux.backward iso.symm, DNM7MSAux.assemble iso.symm ?_
    (DNM7MSAux.orbit_flag hb hp hz ht hn .S _ (DNM7MSAux.stdRep_even row))⟩
  intro a d had
  obtain ⟨x,rfl⟩ := iso.surjective a
  obtain ⟨y,rfl⟩ := iso.surjective d
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  change {DNM7MSAux.realize p n e x.val,DNM7MSAux.realize p n e y.val} ∈
      DNM5.Kc _ .S (DNM7MS.stdRep p n e) ↔ L40MSQ.qadj p n e x.val y.val = true
  exact DNM7MSAux.realize_edges hb hp hz ht row hn x.val y.val x.property y.property
    (fun eq => had (congrArg iso (Subtype.ext eq)))
