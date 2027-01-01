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
public import Library.Base031.PureGlue
public import Library.StepsL1l.M007
public import Library.StepsL1l.M024

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace MSRAux

open L40MS L40MSQ L40MSR CMADMAux MSQAux

/-- Row data retained by deletion, including the empty list of even cycles.
The minimum residual rank rules out the zero-label M at rank one. -/
structure Row (p n e : List ℕ) : Prop where
  po : ∀ x ∈ p, x % 2 = 1
  no : ∀ x ∈ n, x % 2 = 1
  pe : ∀ x ∈ e, x % 2 = 0 ∧ 0 < x
  aOdd : p.length % 2 = 1
  bEven : n.length % 2 = 0
  rankMin : 3 ≤ rk p n e

theorem poSumPos {p n e} (row : Row p n e) : 0 < p.sum := by
  have par := BASEMSAux.sum_parity p 1 row.po
  simp at par
  have := row.aOdd
  omega

theorem rankOdd {p n e} (row : Row p n e) : rk p n e % 2 = 1 := by
  have hp := BASEMSAux.sum_parity p 1 row.po
  have hn := BASEMSAux.sum_parity n 1 row.no
  have he := BASEMSAux.sum_parity e 0 (fun x hx => (row.pe x hx).1)
  simp at hp hn he
  have := row.aOdd
  have := row.bEven
  unfold rk
  omega

theorem rowOfMSR {p n e} (h : IsMSRRow p n e) : Row p n e := by
  obtain ⟨hp,hn,he,ha,hb,hc⟩ := h
  refine ⟨hp,hn,he,ha,hb,?_⟩
  have hpo := BASEMSAux.sum_parity p 1 hp
  simp at hpo
  cases e with
  | nil => simp at hc
  | cons x es =>
    have hx := he x (by simp)
    simp only [rk,List.sum_cons]
    omega

private theorem massRow {p n e} (row : Row p n e) : IsMSRow [1] [1,1] e := by
  exact ⟨by simp,by simp,row.pe,by decide,by decide,by decide⟩

abbrev targetDim (p n e : List ℕ) : ℤ := MSQAux.rowDim p n e - 1

def cutVerts (p n e) := (rverts p n e).filter (isBase (p := p) (n := n) (e := e) · = true)

theorem mem_cut {p n e} {v : Vertex p n e} :
    v ∈ cutVerts p n e ↔ v ∈ rverts p n e ∧ isBase v = true := Finset.mem_filter

theorem mem_rv {p n e} {v : Vertex p n e} :
    v ∈ rverts p n e ↔ isRVx p n e v = true := by
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

theorem flag_qmsr (p n e) : flag (rverts p n e) (qadj p n e) = QMSR p n e := by
  ext C
  rw [mem_flag,QMSR,Finset.mem_filter,Finset.mem_powerset]

/-- Restricting the quarter complex to its non-cap vertices gives the cut flag complex. -/
theorem cutInduced (p n e : List ℕ) :
    F1.induced (QMSR p n e) (cutVerts p n e) = flag (cutVerts p n e) (qadj p n e) := by
  ext C
  rw [← flag_qmsr]
  simp only [F1.induced,Finset.mem_filter,mem_flag]
  have sub : cutVerts p n e ⊆ rverts p n e := Finset.filter_subset ..
  constructor
  · exact fun ⟨⟨_,ed⟩,hs⟩ => ⟨hs,ed⟩
  · exact fun ⟨hs,ed⟩ => ⟨⟨hs.trans sub,ed⟩,hs⟩

theorem capFacts {p n e : List ℕ} {a : Fin (rk p n e + 1)} {I : Items e} :
    QVx.C a I ∈ rverts p n e ↔ a.val % 2 = 0 ∧ a.val ≤ rk p n e ∧
      beta e a I % 2 = 0 ∧ beta e a I ≤ rk p n e ∧ 2 ≤ capU e I := by
  have oq (x : ℕ) : qvR p n e x = true ↔ x % 2 = 0 ∧ x ≤ rk p n e :=
    ⟨of_decide_eq_true,decide_eq_true⟩
  have diff : decide (a.val + 4 ≤ beta e a I) = true ↔ 2 ≤ capU e I := by
    constructor
    · intro h
      have z : a.val+4 ≤ beta e a I := of_decide_eq_true h
      unfold beta at z
      omega
    · intro h
      apply decide_eq_true
      unfold beta
      omega
  rw [mem_rv]
  simp only [isRVx,Bool.and_eq_true,oq,diff]
  tauto

private theorem widthBound {p n e} {a : Fin (rk p n e + 1)} {I : Items e}
    (h : QVx.C a I ∈ rverts p n e) : capU e I ≤ rk p n e := by
  have bound := (capFacts.mp h).2.2.2.1
  unfold beta at bound
  omega

private theorem rankTies (p n e : List ℕ) :
    ∀ v ∈ rverts p n e, v ∉ cutVerts p n e → ∀ u ∈ rverts p n e, u ∉ cutVerts p n e →
      u ≠ v → capRank u = capRank v → qadj p n e v u ≠ true := by
  intro v hv vb u hu ub _ eq
  cases v with
  | N => exact (vb (Finset.mem_filter.mpr ⟨hv,rfl⟩)).elim
  | C a I =>
    cases u with
    | N => exact (ub (Finset.mem_filter.mpr ⟨hu,rfl⟩)).elim
    | C b J =>
      have wa := widthBound hv
      have wb := widthBound hu
      change (rk p n e + 1) * b.val + capU e J =
        (rk p n e + 1) * a.val + capU e I at eq
      have al : a.val = b.val := by
        rcases lt_trichotomy a.val b.val with h | h | h
        · exact False.elim ((ne_of_lt (width_key_lt (v := capU e J) h wa)) eq.symm)
        · exact h
        · exact False.elim ((ne_of_lt (width_key_lt (v := capU e I) h wb)) eq)
      have wt : capU e J = capU e I := by rw [al] at eq; omega
      simp [qadj,capcap,al,wt,beta]

noncomputable def previousNeighbours {p n e} (a : Fin (rk p n e + 1)) (I : Items e) :=
  neighbours (past (cutVerts p n e) (rverts p n e) capRank (.C a I)) (qadj p n e) (.C a I)

noncomputable def innerCaps {p n e} (a : Fin (rk p n e + 1)) (I : Items e) : Finset (Vertex p n e) := by
  classical
  exact (previousNeighbours a I).filter (insideV a.val I)

noncomputable def outerNeighbours {p n e} (a : Fin (rk p n e + 1)) (I : Items e) : Finset (Vertex p n e) := by
  classical
  exact (previousNeighbours a I).filter (fun x => ¬ insideV a.val I x)

variable {p n e : List ℕ}

theorem supportNonempty {a : Fin (rk p n e + 1)} {I : Items e} (hv : QVx.C a I ∈ rverts p n e) :
    (support I).Nonempty := by
  apply Finset.nonempty_iff_ne_empty.mpr
  intro h
  have w := (capFacts.mp hv).2.2.2.2
  simp [capU_mass,h,mass] at w

theorem rankLt {a b : Fin (rk p n e + 1)} {I J : Items e}
    (ha : QVx.C a I ∈ rverts p n e) (hb : QVx.C b J ∈ rverts p n e) :
    capRank (p := p) (n := n) (e := e) (.C a I) < capRank (.C b J) ↔
      a.val < b.val ∨ (a.val = b.val ∧ capU e I < capU e J) := by
  change _ * a.val + _ < _ * b.val + _ ↔ _
  have wa := widthBound ha
  have wb := widthBound hb
  rcases lt_trichotomy a.val b.val with h | h | h
  · simp [h,width_key_lt (v := capU e J) h wa]
  · simp [h]
  · have l := width_key_lt (v := capU e I) h wb
    simp [h.ne',h.not_gt,l.not_gt]

theorem memPrevious {a : Fin (rk p n e + 1)} {I : Items e} {x : Vertex p n e} :
    x ∈ previousNeighbours a I ↔ x ∈ rverts p n e ∧
      (x ∈ cutVerts p n e ∨ capRank x < capRank (p := p) (n := n) (e := e) (.C a I)) ∧
      x ≠ .C a I ∧ qadj p n e (.C a I) x = true := by
  rw [previousNeighbours,mem_neighbours,mem_past]
  have eq := qadj_swap (p := p) (n := n) (e := e) (.C a I) x
  tauto

theorem innerShape {a b : Fin (rk p n e + 1)} {I J : Items e}
    (ha : QVx.C a I ∈ rverts p n e) :
    QVx.C b J ∈ innerCaps a I ↔
      QVx.C b J ∈ rverts p n e ∧ b = a ∧ capU e J < capU e I ∧ inclI J I = true := by
  classical
  rw [innerCaps,Finset.mem_filter,memPrevious]
  constructor
  · rintro ⟨⟨hb,base | prev,_,_⟩,inside⟩
    · exact Bool.noConfusion (mem_cut.mp base).2
    · obtain ⟨left,_,_,inc⟩ := inside
      rcases (rankLt hb ha).mp prev with early | ⟨eq,smaller⟩
      · omega
      · exact ⟨hb,Fin.ext eq,smaller,inc⟩
  · rintro ⟨hb,rfl,w,inc⟩
    have ins : Inside b.val I b.val J := ⟨le_rfl,by unfold beta; omega,Or.inr (by unfold beta; omega),inc⟩
    have prev := (rankLt hb ha).mpr (Or.inr ⟨rfl,w⟩)
    exact ⟨⟨hb,Or.inr prev,fun eq => (lt_irrefl _) (eq ▸ prev),(capcap_iff ..).mpr (Or.inl ins)⟩,ins⟩

theorem innerDecode {a : Fin (rk p n e + 1)} {I : Items e} (ha : QVx.C a I ∈ rverts p n e)
    {x : Vertex p n e} (hx : x ∈ innerCaps a I) :
    vSupport x ∈ properSupport (support I) ∧ x = .C a (restrictI I (vSupport x)) := by
  classical
  cases x with
  | N v => exact False.elim ((Finset.mem_filter.mp hx).2 : insideV a.val I (.N v))
  | C b J =>
    obtain ⟨hb,rfl,wt,inc⟩ := (innerShape ha).mp hx
    have eq := restrict_self inc
    have sub : support J ⊆ support I := by
      intro u hu
      have ne := support_iff.mp hu
      exact support_iff.mpr (((of_decide_eq_true inc : ∀ i, J i = none ∨ J i = I i) u).resolve_left ne ▸ ne)
    refine ⟨mem_proper.mpr ⟨supportNonempty hb,Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩⟩,?_⟩
    · intro same
      change support J = support I at same
      rw [capU_mass J,capU_mass I,same] at wt
      omega
    · exact congrArg (QVx.C b) eq.symm

theorem innerEncode (row : Row p n e) {a : Fin (rk p n e + 1)} {I : Items e}
    (ha : QVx.C a I ∈ rverts p n e) {S : Finset (Fin e.length)} (hs : S ∈ properSupport (support I)) :
    QVx.C a (restrictI I S) ∈ innerCaps a I := by
  obtain ⟨non,ss⟩ := mem_proper.mp hs
  have m := mass_strict (massRow row) ss
  have sm := width_restrict ss.le
  have wm := capU_mass I
  have even := mass_even (massRow row) S
  have positive := mass_strict (massRow row) (Finset.empty_ssubset.mpr non)
  have emp : mass e ∅ = 0 := by simp [mass]
  have w : capU e (restrictI I S) < capU e I := by omega
  obtain ⟨odd,bound,_,endBound,_⟩ := capFacts.mp ha
  apply (innerShape ha).mpr
  refine ⟨capFacts.mpr ?_, rfl,w,?_⟩
  · unfold beta at *
    exact ⟨odd,bound,by omega,by omega,by omega⟩
  · apply decide_eq_true
    intro u
    by_cases h : u ∈ S <;> simp [restrictI,h]

theorem innerCM (row : Row p n e) {a : Fin (rk p n e + 1)} {I : Items e}
    (ha : QVx.C a I ∈ rverts p n e) :
    CMdim (flag (innerCaps a I) (qadj p n e)) ((support I).card - 2 : ℤ) := by
  let g (S) : Vertex p n e := .C a (restrictI I S)
  apply @flag_chart _ _ _ _ (CMADMAux.enumOrder _) _ _ (properSupport (support I)) _ compSupport
    vSupport g _ _ _ _ _ _ (boolean_cm _ (supportNonempty ha))
  · exact fun x hx => (innerDecode ha hx).1
  · exact fun S hs => innerEncode row ha hs
  · exact fun x hx => (innerDecode ha hx).2.symm
  · exact fun S hs => support_restrict (mem_proper.mp hs).2.le
  · intro x hx y hy ne
    obtain ⟨sx,ex⟩ := innerDecode ha hx
    obtain ⟨sy,ey⟩ := innerDecode ha hy
    have ns : vSupport x ≠ vSupport y := fun eq => ne (ex.trans ((congrArg g eq).trans ey.symm))
    conv_lhs => rw [ex,ey]
    exact (common_start (massRow row) (mem_proper.mp sx).2.le (mem_proper.mp sy).2.le ns).trans
      ⟨decide_eq_true,of_decide_eq_true⟩

theorem stageFromFactors {p n e} (base : CMdim (flag (cutVerts p n e) (qadj p n e)) (targetDim p n e))
    (factors : ∀ (a : Fin (rk p n e + 1)) (I : Items e), QVx.C a I ∈ rverts p n e →
      CMdim (flag (innerCaps a I) (qadj p n e)) ((support I).card - 2 : ℤ) ∧
      CMdim (flag (outerNeighbours a I) (qadj p n e)) (targetDim p n e - (support I).card))
    (S : Finset (Vertex p n e)) (hs : Initial (cutVerts p n e) (rverts p n e) capRank S) :
    CMdim (flag S (qadj p n e)) (targetDim p n e) := by
  classical
  apply sweep base (rankTies p n e) _ S hs
  intro v hv hnb
  cases v with
  | N x => exact (hnb (Finset.mem_filter.mpr ⟨hv,rfl⟩)).elim
  | C a I =>
    obtain ⟨l,r⟩ := factors a I hv
    have cross : ∀ x ∈ previousNeighbours a I, insideV a.val I x →
        ∀ y ∈ previousNeighbours a I, ¬ insideV a.val I y →
        qadj p n e x y = true ∧ qadj p n e y x = true :=
      fun _ _ hi _ hy ho => window_cross hi ho (memPrevious.mp hy).2.2.2
    have cm := flag_split (insideV a.val I) cross l r
    rw [show ((support I).card - 2 : ℤ) + (targetDim p n e - (support I).card) + 1 =
      targetDim p n e - 1 by omega] at cm
    exact cm

def RowStages (p n e : List ℕ) : Prop :=
  ∀ S, Initial (cutVerts p n e) (rverts p n e) capRank S →
    CMdim (flag S (qadj p n e)) (targetDim p n e)

def rowPrefix (p n e : List ℕ) (a : ℕ) := (rverts p n e).filter (fun x => before a x = true)

theorem memPrefix {a} {x : Vertex p n e} :
    x ∈ rowPrefix p n e a ↔ x ∈ rverts p n e ∧ before a x = true := Finset.mem_filter

theorem prefixInitial (p n e : List ℕ) (a : ℕ) :
    Initial (cutVerts p n e) (rverts p n e) capRank (rowPrefix p n e a) := by
  refine ⟨?_,fun _ h => (memPrefix.mp h).1,?_⟩
  · intro x hx
    obtain ⟨valid,base⟩ := mem_cut.mp hx
    refine memPrefix.mpr ⟨valid,?_⟩
    cases x with
    | N => rfl
    | C => contradiction
  · intro x hx xb y hy lt
    obtain ⟨xv,past⟩ := memPrefix.mp hx
    apply memPrefix.mpr
    refine ⟨hy,?_⟩
    cases y with
    | N => rfl
    | C b J =>
      cases x with
      | N => exact (xb (mem_cut.mpr ⟨xv,rfl⟩)).elim
      | C c H =>
        have hc : c.val < a := of_decide_eq_true past
        have h := (rankLt hy xv).mp lt
        exact decide_eq_true (by omega : b.val < a)

theorem memOuter {a : Fin (rk p n e+1)} {I : Items e} {x : Vertex p n e} :
    x ∈ outerNeighbours a I ↔ x ∈ previousNeighbours a I ∧ ¬ insideV a.val I x := by
  classical
  exact Finset.mem_filter

theorem outerN {a : Fin (rk p n e+1)} {I : Items e} {x : MVx p.length n.length e.length} :
    QVx.N x ∈ outerNeighbours a I ↔ isRVx p n e (.N x) = true ∧ capN p n e a I x = true := by
  rw [memOuter,memPrevious]
  constructor
  · exact fun h => ⟨mem_rv.mp h.1.1,h.1.2.2.2⟩
  · intro ⟨valid,edge⟩
    have hv : QVx.N x ∈ rverts p n e := mem_rv.mpr valid
    exact ⟨⟨hv,Or.inl (mem_cut.mpr ⟨hv,rfl⟩),by simp,edge⟩,id⟩

theorem outerC {a b : Fin (rk p n e+1)} {I J : Items e} (ha : QVx.C a I ∈ rverts p n e)
    (D : Deletion e I) :
    QVx.C b J ∈ outerNeighbours a I ↔ QVx.C b J ∈ rverts p n e ∧ b.val < a.val ∧
      ∃ side : Bool, sideCondition a.val (capU e I) (beta e b J) side ∧
        expandItems D side (D.read J) = J := by
  rw [memOuter,memPrevious]
  constructor
  · rintro ⟨⟨hb,base | rank,_,edge⟩,outside⟩
    · exact Bool.noConfusion (mem_cut.mp base).2
    obtain early | same := (rankLt hb ha).mp rank
    · refine ⟨hb,early,?_⟩
      rcases (capcap_iff ..).mp edge with inside | contains | dis
      · exact (outside inside).elim
      · exact ⟨true,contains.2.1,(MSQAux.item_agrees D J true).mpr contains.2.2.2⟩
      · obtain ⟨bounds,items⟩ := dis
        have bg : a.val < beta e a I := by unfold beta; omega
        exact ⟨false,by change beta e b J ≤ a.val; omega,(MSQAux.item_agrees D J false).mpr items⟩
    · rcases (capcap_iff ..).mp edge with inside | contains | dis
      · exact (outside inside).elim
      · have ending := contains.2.1
        unfold beta at ending
        omega
      · have bounds := dis.1
        unfold beta at bounds
        omega
  · rintro ⟨hb,early,side,sc,agree⟩
    have prev := (rankLt hb ha).mpr (Or.inl early)
    refine ⟨⟨hb,Or.inr prev,fun eq => (lt_irrefl _) (eq ▸ prev),?_⟩,fun h => early.not_ge h.1⟩
    apply (capcap_iff ..).mpr
    cases side with
    | false => exact Or.inr (Or.inr ⟨Or.inr sc,(MSQAux.item_agrees D J false).mp agree⟩)
    | true => exact Or.inr (Or.inl ⟨early.le,sc,Or.inl early,(MSQAux.item_agrees D J true).mp agree⟩)

theorem deleteRow {I : Items e} (row : Row p n e) (D : Deletion e I)
    {a : Fin (rk p n e+1)} (ha : QVx.C a I ∈ rverts p n e) : Row p n D.lengths := by
  have pos := (capFacts.mp ha).2.2.2.1
  have parity := (capFacts.mp ha).2.2.1
  have nr := MSQAux.rank_delete (p := p) (n := n) D
  have odd := rankOdd row
  refine ⟨row.po,row.no,?_,row.aOdd,row.bEven,?_⟩
  · intro x hx
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hx
    rw [D.weight]
    exact row.pe _ (List.get_mem ..)
  · unfold beta at pos parity
    omega

theorem levT_le {e : List ℕ} (hp : 0 < p.sum) (t : Fin n.length → Option Bool)
    (v : Fin e.length → Option Bool) : levT n e t v ≤ rk p n e := by
  have ht := BASEMSAux.size_bound n t
  have hv := BASEMSAux.size_bound e v
  unfold levT rk
  omega

theorem expandPosition {I : Items e} (row : Row p n e) (D : Deletion e I) (b : Bool)
    (x : MVx p.length n.length D.lengths.length) :
    pos p n e (expandN D b x) = pos p n D.lengths x + (if b then capU e I else 0) := by
  have nr := MSQAux.rank_delete (p := p) (n := n) D
  cases x with
  | F s u =>
    simp only [expandN,pos,levF,expand_size]; omega
  | T t v =>
    have sp := poSumPos row
    have bt := BASEMSAux.size_bound n t
    have bv := BASEMSAux.size_bound D.lengths v
    have sumEq := D.total
    cases b <;> simp [expandN,pos,levT,expand_size,rk] <;> omega
  | D s u t v =>
    simp only [expandN,pos,tau,expand_size]; omega

theorem inflatePosition {I : Items e} (row : Row p n e) (D : Deletion e I) (a : ℕ)
    (x : MVx p.length n.length D.lengths.length) :
    pos p n e (inflateN D a x) = inflatePos a (capU e I) (pos p n D.lengths x) := by
  rw [inflateN,expandPosition row]
  by_cases h : pos p n D.lengths x ≤ a
  · simp [inflatePos,h,h.not_gt]
  · simp [inflatePos,h,Nat.lt_of_not_ge h]

abbrev RValid (p n e : List ℕ) (x : MVx p.length n.length e.length) :=
  isRVx p n e (.N x) = true

private def atPosition (p : List ℕ) (r q : ℕ) {i j k} : MVx i j k → Prop
  | .F .. => q % 2 = 0 ∧ 2 ≤ q ∧ q+1 ≤ r
  | .T .. => q % 2 = 0 ∧ ((0 < q ∧ q+2 ≤ r) ∨ (p = [1] ∧ q = 0))
  | .D .. => False

private theorem validAt (row : Row p n e) (x : MVx p.length n.length e.length) :
    RValid p n e x ↔ atPosition p (rk p n e) (pos p n e x) x := by
  cases x with
  | F s u =>
    simp only [RValid,isRVx,qvR,Bool.and_eq_true,bool_decision,atPosition,pos]
    omega
  | T t v =>
    have := levT_le (poSumPos row) t v
    simp only [RValid,isRVx,qvR,isM,Bool.or_eq_true,Bool.and_eq_true,bool_decision,atPosition,pos]
    generalize rk p n e = N at *
    generalize levT n e t v = L at *
    by_cases h : p = [1] <;> simp only [h, true_and, false_and, or_false] <;> omega
  | D => simp [RValid,isRVx,atPosition]

theorem positionEven (row : Row p n e) {x : MVx p.length n.length e.length}
    (h : RValid p n e x) : pos p n e x % 2 = 0 := by
  have hv := (validAt row x).mp h
  cases x <;> simp only [atPosition] at hv <;> tauto

theorem inflateValidIff {I : Items e} (row : Row p n e) (D : Deletion e I)
    {a : Fin (rk p n e+1)} (ha : QVx.C a I ∈ rverts p n e) (x : MVx p.length n.length D.lengths.length) :
    RValid p n e (inflateN D a.val x) ↔ RValid p n D.lengths x := by
  have nr := MSQAux.rank_delete (p := p) (n := n) D
  have bound := (capFacts.mp ha).2.2.2.1
  unfold beta at bound
  have even : capU e I % 2 = 0 := by rw [capU_mass]; exact mass_even (massRow row) _
  rw [validAt row,validAt (deleteRow row D ha),inflatePosition row]
  have T (N q w u : ℕ) (M : Prop) (bound : u+2 ≤ N) (even : w%2=0) :
      (inflatePos u w q % 2 = 0 ∧ ((0 < inflatePos u w q ∧ inflatePos u w q+2 ≤ N+w) ∨
        M ∧ inflatePos u w q = 0)) ↔ (q%2=0 ∧ ((0<q ∧ q+2≤N) ∨ M ∧ q=0)) := by
    have zp : inflatePos u w 0 = 0 := if_pos (Nat.zero_le _)
    have eq := inflate_eq u w q 0
    have lt := inflate_lt u w 0 q
    rw [zp] at eq lt
    have par : inflatePos u w q % 2 = q%2 := by
      unfold inflatePos; split <;> omega
    have limit : inflatePos u w q + 2 ≤ N+w ↔ q+2 ≤ N := by
      unfold inflatePos; split <;> omega
    rw [eq,lt,par,limit]
  cases x with
  | F s v =>
    simp only [inflateN,expandN,atPosition]
    unfold inflatePos
    split <;> omega
  | T t v =>
    simp only [inflateN,expandN,atPosition]
    simpa only [← nr] using T (rk p n D.lengths) (pos p n D.lengths (.T t v)) (capU e I)
      a.val (p = [1]) (by omega) even
  | D => rfl

theorem capChart {I : Items e} (row : Row p n e) (D : Deletion e I) (a : ℕ)
    (x : MVx p.length n.length e.length) (valid : RValid p n e x) :
    capN p n e a I x = true ↔ ∃ b : Bool, sideCondition a (capU e I) (pos p n e x) b ∧
        expandN D b (readN D x) = x := by

  rw [capN_lr]
  cases x with
  | F s u =>
    simp only [leftOK,rightOK,decide_eq_true_eq,avoids,orientIn,
      Bool.exists_bool,sideCondition,pos,beta,readN,expandN,MVx.F.injEq,agrees]
    simp
  | T t v =>
    simp only [leftOK,rightOK,decide_eq_true_eq,avoids,halfIn,
      Bool.exists_bool,sideCondition,pos,beta,readN,expandN,MVx.T.injEq,agrees]
    simp [or_comm]
  | D => contradiction

theorem noncapPreimage {I : Items e} (row : Row p n e) (D : Deletion e I)
    {a : Fin (rk p n e+1)} (ha : QVx.C a I ∈ rverts p n e)
    (x : MVx p.length n.length e.length) (valid : RValid p n e x)
    (edge : capN p n e a.val I x = true) :
    RValid p n D.lengths (readN D x) ∧ inflateN D a.val (readN D x) = x := by
  obtain ⟨b,sc,eq⟩ := (capChart row D a.val x valid).mp edge
  have wt := expandPosition row D b (readN D x)
  rw [eq] at wt
  have side : decide (a.val < pos p n D.lengths (readN D x)) = b := by
    cases b <;> simp [sideCondition] at wt sc ⊢ <;> omega
  have back : inflateN D a.val (readN D x) = x := by simpa only [inflateN,side] using eq
  exact ⟨(inflateValidIff row D ha _).mp (by rwa [back]),back⟩

theorem noncapImage {I : Items e} (row : Row p n e) (D : Deletion e I)
    {a : Fin (rk p n e + 1)} (ha : QVx.C a I ∈ rverts p n e) (y : MVx p.length n.length D.lengths.length)
    (hy : RValid p n D.lengths y) : capN p n e a I (inflateN D a y) = true := by
  apply (capChart row D a _ ((inflateValidIff row D ha y).mpr hy)).mpr
  refine ⟨decide (a.val < pos p n D.lengths y),?_,by rw [read_inflate]⟩
  rw [inflatePosition row]
  have odd := positionEven (deleteRow row D ha) hy
  have ao := (capFacts.mp ha).1
  by_cases left : pos p n D.lengths y ≤ a.val
  · simp [sideCondition,inflatePos,left,left.not_gt]
  · have right : a.val < pos p n D.lengths y := by omega
    simp [sideCondition,inflatePos,left,right]; omega

theorem liftMemOuter {I : Items e} (row : Row p n e) (D : Deletion e I)
    {a : Fin (rk p n e+1)} (ha : QVx.C a I ∈ rverts p n e)
    {x : Vertex p n D.lengths} (hx : x ∈ rowPrefix p n D.lengths a) :
    liftVertex D a x ∈ outerNeighbours a I := by
  obtain ⟨small,earlier⟩ := memPrefix.mp hx
  cases x with
  | N v => exact outerN.mpr ⟨(inflateValidIff row D ha v).mpr (mem_rv.mp small),noncapImage row D ha v (mem_rv.mp small)⟩
  | C b J =>
    have ba : b.val < a.val := of_decide_eq_true earlier
    have rank := MSQAux.rank_delete (p := p) (n := n) D
    obtain ⟨bo,bb,eo,eb,wide⟩ := capFacts.mp small
    obtain ⟨ao,_,_,_,_⟩ := capFacts.mp ha
    have ev : capU e I % 2 = 0 := by rw [capU_mass]; exact mass_even (massRow row) _
    change QVx.C (upStart D b) (upItems D a b.val J) ∈ outerNeighbours a I
    rw [outerC ha D]
    change (_ ∧ b.val < a.val ∧ _)
    let side := decide (a.val < beta D.lengths b.val J)
    have ending := end_expand D a.val b.val J
    refine ⟨capFacts.mpr ?_,ba,side,?_,?_⟩
    · change b.val % 2 = 0 ∧ b.val ≤ _ ∧ beta e b.val _ % 2 = 0 ∧ beta e b.val _ ≤ _ ∧ 2 ≤ _
      rw [ending,upItems,capU_expand]
      unfold inflatePos
      split <;> split_ifs <;> omega
    · change sideCondition a.val (capU e I) (beta e b.val (upItems D a b.val J)) side
      rw [ending]
      by_cases right : a.val < beta D.lengths b.val J
      · have sd : side = true := decide_eq_true right
        rw [sd]
        change a.val + capU e I + 2 ≤ (if beta D.lengths b.val J ≤ a.val then _ else _)
        rw [if_neg right.not_ge]
        omega
      · have sd : side = false := decide_eq_false right
        have left : beta D.lengths b.val J ≤ a.val := Nat.le_of_not_gt right
        rw [sd]
        change (if beta D.lengths b.val J ≤ a.val then _ else _) ≤ a.val
        rwa [if_pos left]
    · change expandItems D side (D.read (expandItems D side J)) = expandItems D side J
      simp [expandItems]

theorem capPreimage {I : Items e} (row : Row p n e) (D : Deletion e I)
    {a b : Fin (rk p n e+1)} (ha : QVx.C a I ∈ rverts p n e) {J : Items e}
    (hx : QVx.C b J ∈ outerNeighbours a I) : ∃ x ∈ rowPrefix p n D.lengths a.val, liftVertex D a.val x = .C b J := by
  obtain ⟨hb,early,side,sc,agree⟩ := (outerC ha D).mp hx
  have weight := capU_expand D side (D.read J)
  rw [agree] at weight
  have rank := MSQAux.rank_delete (p := p) (n := n) D
  obtain ⟨ao,_,_,ae,_⟩ := capFacts.mp ha
  obtain ⟨bo,_,eo,be,wide⟩ := capFacts.mp hb
  have ev : capU e I % 2 = 0 := by rw [capU_mass]; exact mass_even (massRow row) _
  have shr : a.val+2 ≤ rk p n D.lengths := by unfold beta at ae; omega
  let k : Fin (rk p n D.lengths+1) := ⟨b.val,by omega⟩
  have decideSide : decide (a.val < beta D.lengths b.val (D.read J)) = side := by
    cases side with
    | false =>
      change b.val + capU e J + 2 ≤ a.val at sc
      change capU e J = capU D.lengths (D.read J) + 0 at weight
      apply decide_eq_false
      change ¬ a.val < b.val + capU D.lengths (D.read J) + 2
      omega
    | true =>
      change a.val + capU e I + 2 ≤ b.val + capU e J + 2 at sc
      change capU e J = capU D.lengths (D.read J) + capU e I at weight
      apply decide_eq_true
      change a.val < b.val + capU D.lengths (D.read J) + 2
      omega
  refine ⟨.C k (D.read J),memPrefix.mpr ⟨capFacts.mpr ?_,decide_eq_true early⟩,?_⟩
  · change b.val % 2 = 0 ∧ b.val ≤ _ ∧ beta D.lengths b.val (D.read J) % 2 = 0 ∧
      beta D.lengths b.val (D.read J) ≤ _ ∧ 2 ≤ _
    cases side <;> simp only [sideCondition,beta,Bool.false_eq_true,if_false,if_true] at *
    all_goals omega
  · change QVx.C b (expandItems D (decide (a.val < beta D.lengths b.val (D.read J))) (D.read J)) = _
    rw [decideSide,agree]

theorem capNLift {I : Items e} (row : Row p n e) (D : Deletion e I) {a b : ℕ} (ba : b < a)
    (J : Items D.lengths) (x : MVx p.length n.length D.lengths.length) :
    capN p n e b (upItems D a b J) (inflateN D a x) = true ↔ capN p n D.lengths b J x = true := by
  have fixed : inflatePos a (capU e I) b = b := if_pos ba.le
  have leB (q : ℕ) : inflatePos a (capU e I) q ≤ b ↔ q ≤ b := by
    simpa only [fixed] using inflate_le a (capU e I) q b
  rw [capN_lr,capN_lr,inflatePosition row,end_expand,leB,inflate_le]
  apply or_congr
  · apply and_congr_right
    intro le
    have lr : decide (a < pos p n D.lengths x) = false := decide_eq_false (by omega)
    cases x <;> simp only [inflateN,expandN,upItems,leftOK,lr,Bool.not_false]
    all_goals first | rw [avoids_pad D _ _ _ _ _ (by simp)] | rw [half_pad D _ _ _ _ (by simp)]
  · apply and_congr_right
    intro le
    have sb : decide (a < beta D.lengths b J) = true →
        decide (a < pos p n D.lengths x) = true := by simp only [bool_decision]; omega
    have sd : ¬ (decide (a < beta D.lengths b J) = true ∧ (!decide (a < pos p n D.lengths x)) = true) := by
      intro h
      simpa [sb h.1] using h.2
    cases x <;> simp only [inflateN,expandN,upItems,rightOK]
    all_goals first | rw [orient_pad D _ _ _ _ sb] | rw [avoids_pad D _ _ _ _ _ sd]

private theorem nestedPad {I : Items e} (D : Deletion e I) (b c : Bool)
    (s t : Fin D.lengths.length → Option Bool) (f : Bool × Bool → Bool) :
    incl (D.extend s (pad I f b)) (D.extend t (pad I f c)) = true →
      incl s t = true := by
  intro h
  apply decide_eq_true
  intro j
  simpa only [D.extend_kept] using (of_decide_eq_true h (D.keep j))

private theorem nestedPadOf {I : Items e} (D : Deletion e I) (b c : Bool)
    (s t : Fin D.lengths.length → Option Bool) (f : Bool × Bool → Bool)
    (hbc : b = true → c = true) (h : incl s t = true) :
    incl (D.extend s (pad I f b)) (D.extend t (pad I f c)) = true := by
  apply decide_eq_true
  apply (D.forall_coords (fun i => D.extend s (pad I f b) i = none ∨
    D.extend s (pad I f b) i = D.extend t (pad I f c) i)).mpr
  refine ⟨fun j => ?_,fun i hi => ?_⟩
  · simpa only [D.extend_kept] using (of_decide_eq_true h j)
  · rw [D.extend_removed _ _ hi,D.extend_removed _ _ hi]
    cases b <;> cases c <;> simp_all [pad]

private theorem apartPad {I : Items e} (D : Deletion e I) (b c : Bool)
    (s t : Fin D.lengths.length → Option Bool) (hbc : ¬ (b = true ∧ c = true)) :
    disj (D.extend s (pad I Prod.fst b)) (D.extend t (pad I Prod.snd c)) = true ↔ disj s t = true := by
  simp only [disj,bool_decision,D.forall_coords (fun i => D.extend s (pad I Prod.fst b) i = none ∨
    D.extend t (pad I Prod.snd c) i = none),D.extend_kept]
  apply and_iff_left
  intro i hi
  rw [D.extend_removed _ _ hi,D.extend_removed _ _ hi]
  cases b <;> cases c <;> simp_all [pad]

private theorem incLevel {l k : List ℕ} (hl : BASEMSAux.Pos l) (hk : BASEMSAux.Pos k)
    {s t : Fin l.length → Option Bool} {u v : Fin k.length → Option Bool}
    (hst : incl s t = true) (huv : incl u v = true) :
    lsize l s + lsize k u + 1 ≤ lsize l t + lsize k v + 1 := by
  have h := (BASEMSAux.size_inc l hl s t (of_decide_eq_true hst)).1
  have g := (BASEMSAux.size_inc k hk u v (of_decide_eq_true huv)).1
  omega

private theorem nestedInflation {l : List ℕ} {I : Items e} (D : Deletion e I)
    (f : Bool × Bool → Bool) (side : ℕ → Bool) (mono : ∀ x y, x ≤ y → side x = true → side y = true)
    (hl : BASEMSAux.Pos l) (hk : BASEMSAux.Pos D.lengths)
    (s t : Fin l.length → Option Bool) (u v : Fin D.lengths.length → Option Bool) :
    (incl s t = true ∧ incl
      (D.extend u (pad I f (side (lsize l s + lsize D.lengths u + 1))))
      (D.extend v (pad I f (side (lsize l t + lsize D.lengths v + 1)))) = true) ↔
      incl s t = true ∧ incl u v = true := by
  constructor
  · rintro ⟨h,k⟩
    exact ⟨h,nestedPad D _ _ _ _ _ k⟩
  · rintro ⟨h,k⟩
    exact ⟨h,nestedPadOf D _ _ _ _ _ (mono _ _ (incLevel hl hk h k)) k⟩

private theorem falseDecision (P : Prop) (d : Decidable P) : @decide P d = false ↔ ¬P :=
  @decide_eq_false_iff_not P d

private theorem inflateEdgeFF {I : Items e} (row : Row p n e) (D : Deletion e I)
    {a : Fin (rk p n e+1)} (ha : QVx.C a I ∈ rverts p n e)
    (s t : Fin p.length → Option Bool) (u v : Fin D.lengths.length → Option Bool) :
    adj p n e (inflateN D a.val (.F s u)) (inflateN D a.val (.F t v)) = true ↔
      adj p n D.lengths (.F s u) (.F t v) = true := by
  let small := deleteRow row D ha
  have nested := nestedInflation D Prod.fst (fun q => decide (a.val < q))
    (fun x y h k => decide_eq_true ((of_decide_eq_true k).trans_le h))
    (l := p) (fun x hx => by have := row.po x hx; omega) (fun x hx => (small.pe x hx).2)
  have w (s : Fin p.length → Option Bool) (u : Fin D.lengths.length → Option Bool) :=
    inflatePosition row D a.val (MVx.F s u)
  simp only [inflateN,expandN,pos] at w ⊢
  simp only [adj,rule,Bool.or_self,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',falseDecision,w,inflate_eq]
  apply or_congr <;> apply and_congr_right <;> intro _
  · exact or_congr (nested s t u v) (nested t s v u)
  · exact or_congr (nested t s v u) (nested s t u v)

private theorem inflateEdgeTT {I : Items e} (row : Row p n e) (D : Deletion e I)
    {a : Fin (rk p n e+1)} (ha : QVx.C a I ∈ rverts p n e)
    (s t : Fin n.length → Option Bool) (u v : Fin D.lengths.length → Option Bool) :
    adj p n e (inflateN D a.val (.T s u)) (inflateN D a.val (.T t v)) = true ↔
      adj p n D.lengths (.T s u) (.T t v) = true := by
  let small := deleteRow row D ha
  let side (q : ℕ) := !decide (a.val < rk p n D.lengths - q)
  have mono (x y : ℕ) (h : x ≤ y) : side x = true → side y = true := by
    simp [side]; omega
  have nested := nestedInflation D Prod.snd side mono (l := n)
    (fun x hx => by have := row.no x hx; omega) (fun x hx => (small.pe x hx).2)
  let lift (t : Fin n.length → Option Bool) (v : Fin D.lengths.length → Option Bool) :=
    D.extend v (pad I Prod.snd (side (levT n D.lengths t v)))
  have w (s : Fin n.length → Option Bool) (u : Fin D.lengths.length → Option Bool) :
      rk p n e - levT n e s (lift s u) = inflatePos a.val (capU e I) (rk p n D.lengths - levT n D.lengths s u) :=
    inflatePosition row D a.val (.T s u)
  have bigEq : levT n e s (lift s u) = levT n e t (lift t v) ↔ levT n D.lengths s u = levT n D.lengths t v := by
    have h := inflate_eq a.val (capU e I) (rk p n D.lengths - levT n D.lengths s u)
      (rk p n D.lengths - levT n D.lengths t v)
    rw [← w,← w] at h
    have := levT_le (poSumPos row) s (lift s u)
    have := levT_le (poSumPos row) t (lift t v)
    have := levT_le (poSumPos row) s u
    have := levT_le (poSumPos row) t v
    omega
  change adj p n e (.T s (lift s u)) (.T t (lift t v)) = true ↔ _
  have revEq : levT n e t (lift t v) = levT n e s (lift s u) ↔ levT n D.lengths t v = levT n D.lengths s u :=
    eq_comm.trans (bigEq.trans eq_comm)
  simp only [adj,rule,Bool.or_self,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',falseDecision,bigEq,revEq]
  simpa only [lift,levT,nested s t u v,nested t s v u]

private theorem inflateEdgeFT {I : Items e} (row : Row p n e) (D : Deletion e I) (a : ℕ)
    (s : Fin p.length → Option Bool) (t : Fin n.length → Option Bool)
    (u v : Fin D.lengths.length → Option Bool) :
    adj p n e (inflateN D a (.F s u)) (inflateN D a (.T t v)) = true ↔
      adj p n D.lengths (.F s u) (.T t v) = true := by
  let L := levF p D.lengths s u
  let R := rk p n D.lengths - levT n D.lengths t v
  let u' := D.extend u (pad I Prod.fst (decide (a < L)))
  let v' := D.extend v (pad I Prod.snd (!decide (a < R)))
  have hf : levF p e s u' = inflatePos a (capU e I) L := inflatePosition row D a (.F s u)
  have ht : rk p n e - levT n e t v' = inflatePos a (capU e I) R := inflatePosition row D a (.T t v)
  have order : levF p e s u' + levT n e t v' ≤ rk p n e ↔ L ≤ R := by
    have same := inflate_le a (capU e I) L R
    rw [← hf,← ht] at same
    have := levT_le (poSumPos row) t v'
    omega
  have small : levF p D.lengths s u + levT n D.lengths t v ≤ rk p n D.lengths ↔ L ≤ R := by
    have := levT_le (poSumPos row) t v
    dsimp [L,R]; omega
  change adj p n e (.F s u') (.T t v') = true ↔ _
  simp only [adj,rule,Bool.or_false,Bool.and_eq_true,bool_decision,order,small]
  apply and_congr_right
  intro le
  exact apartPad D _ _ u v (by simp; omega)

theorem inflateEdge {I : Items e} (row : Row p n e) (D : Deletion e I)
    {a : Fin (rk p n e+1)} (ha : QVx.C a I ∈ rverts p n e)
    {x y : MVx p.length n.length D.lengths.length} (hx : RValid p n D.lengths x)
    (hy : RValid p n D.lengths y) (_ : x ≠ y) :
    adj p n e (inflateN D a.val x) (inflateN D a.val y) = true ↔ adj p n D.lengths x y = true := by
  cases x <;> cases y <;> try contradiction
  · exact inflateEdgeFF row D ha ..
  · exact inflateEdgeFT row D a ..
  · simpa only [adj,Bool.or_comm] using inflateEdgeFT row D a _ _ _ _
  · exact inflateEdgeTT row D ha ..

theorem liftEdge {I : Items e} (row : Row p n e) (D : Deletion e I)
    {a : Fin (rk p n e+1)} (ha : QVx.C a I ∈ rverts p n e)
    {x y : Vertex p n D.lengths} (hx : x ∈ rowPrefix p n D.lengths a.val)
    (hy : y ∈ rowPrefix p n D.lengths a.val) (ne : x ≠ y) :
    qadj p n e (liftVertex D a.val x) (liftVertex D a.val y) = true ↔ qadj p n D.lengths x y = true := by
  obtain ⟨xv,xb⟩ := memPrefix.mp hx
  obtain ⟨yv,yb⟩ := memPrefix.mp hy
  cases x <;> cases y
  case N.N => exact inflateEdge row D ha (mem_rv.mp xv) (mem_rv.mp yv) (fun h => ne (congrArg QVx.N h))
  case N.C => exact capNLift row D (of_decide_eq_true yb) _ _
  case C.N => exact capNLift row D (of_decide_eq_true xb) _ _
  case C.C => exact capcap_lift D (of_decide_eq_true xb) (of_decide_eq_true yb) _ _

theorem outerCollapse {p n e} (row : Row p n e)
    (ih : ∀ t : List ℕ, t.length < e.length → Row p n t → RowStages p n t)
    {a : Fin (rk p n e + 1)} {I : Items e} (ha : QVx.C a I ∈ rverts p n e) :
    CMdim (flag (outerNeighbours a I) (qadj p n e)) (targetDim p n e - (support I).card) := by
  classical
  let D := deleteSupport I
  let U := outerNeighbours a I
  let T := rowPrefix p n D.lengths a.val
  let g := liftVertex (p := p) (n := n) D a.val
  have surj : ∀ x ∈ U, ∃ y ∈ T, g y = x := by
    intro x hx
    cases x with
    | N x =>
      obtain ⟨xv,adj⟩ := outerN.mp hx
      obtain ⟨sv,eq⟩ := noncapPreimage row D ha x xv adj
      exact ⟨.N (readN D x),memPrefix.mpr ⟨mem_rv.mpr sv,rfl⟩,congrArg QVx.N eq⟩
    | C b J => exact capPreimage row D ha hx
  let f (x : Vertex p n e) : Vertex p n D.lengths :=
    if h : x ∈ U then (surj x h).choose else .N (.F (fun _ => none) (fun _ => none))
  have fg {x} (h : x ∈ U) : f x ∈ T ∧ g (f x) = x := by simpa [f,h] using (surj x h).choose_spec
  have back (x) (h : x ∈ T) : g x ∈ U := liftMemOuter row D ha h
  have card := D.card
  have non := Finset.card_pos.mpr (supportNonempty ha)
  have cm := ih D.lengths (by omega) (deleteRow row D ha) T (prefixInitial ..)
  have dimEq : targetDim p n e - (support I).card = targetDim p n D.lengths := by unfold targetDim MSQAux.rowDim; omega
  rw [dimEq]
  apply flag_chart f g (fun _ h => (fg h).1) back (fun _ h => (fg h).2)
    (fun x hx => lift_inj D a.val ((fg (back x hx)).2)) _ cm
  intro x hx y hy ne
  have xn := fg hx
  have yn := fg hy
  have nq : f x ≠ f y := fun eq => ne (xn.2.symm.trans ((congrArg g eq).trans yn.2))
  have edges : qadj p n e (g (f x)) (g (f y)) = true ↔ qadj p n D.lengths (f x) (f y) = true :=
    liftEdge row D ha xn.1 yn.1 nq
  rwa [xn.2,yn.2] at edges

/-- All cap stages follow from the open-cut base on rows of residual rank at least three. -/
theorem allStages (base : ∀ p n e, Row p n e →
    CMdim (flag (cutVerts p n e) (qadj p n e)) (targetDim p n e))
    {p n e} (row : Row p n e) : RowStages p n e := by
  intro S hs
  apply stageFromFactors (base p n e row) _ S hs
  intro a I ha
  exact ⟨innerCM row ha, outerCollapse row (fun t ht row' => allStages base row') ha⟩
termination_by e.length

theorem fullOfBase (base : ∀ p n e, Row p n e →
    CMdim (flag (cutVerts p n e) (qadj p n e)) (targetDim p n e)) : MSRQ := by
  intro p n e h
  rw [← flag_qmsr]
  exact allStages base (rowOfMSR h) _ ⟨Finset.filter_subset ..,Finset.Subset.rfl,fun _ _ _ _ h _ => h⟩

/-- The open cuts use signed supports only. A T-cut may use every NO and PE
coordinate because the odd PO family is nonempty. -/
abbrev Lab (k : ℕ) := Fin k → Option Bool

def Total {k} (s : Lab k) := ∀ i, (s i).isSome = true
def JointTotal {k} (s t : Lab k) := ∀ i, (s i).isSome = true ∨ (t i).isSome = true

def cutOK {a b c} : MVx a b c → Prop
  | .F s u => BASEMSAux.count s % 2 = 1 ∧ ¬ (Total s ∧ b = 0 ∧ Total u)
  | .T t v => BASEMSAux.count t % 2 = 0 ∧ ¬ ((∀ i, t i = none) ∧ (∀ i, v i = none))
  | .D .. => False

def mixedOK {a b c} (s : Lab a) (t : Lab b) (u v : Lab c) : Prop :=
  disj u v = true ∧ ¬ (Total s ∧ Total t ∧ JointTotal u v)

noncomputable def cutEdge {a b c} : MVx a b c → MVx a b c → Bool := by
  classical
  exact fun x y => match x,y with
  | .F s u,.F t v => (incl s t && incl u v) || (incl t s && incl v u)
  | .T s u,.T t v => (incl s t && incl u v) || (incl t s && incl v u)
  | .F s u,.T t v | .T t v,.F s u => decide (mixedOK s t u v)
  | _,_ => false

noncomputable def cutLabels (a b c : ℕ) : Finset (MVx a b c) := by
  classical
  exact Finset.univ.filter cutOK

noncomputable def openCuts (a b c : ℕ) := flag (cutLabels a b c) cutEdge

theorem total_iff_weight (l : List ℕ) (hl : BASEMSAux.Pos l) (s : Lab l.length) :
    Total s ↔ lsize l s = l.sum := by
  refine ⟨BASEMSAux.total_size l s,fun eq => ?_⟩
  let t (i : Fin l.length) := some ((s i).getD false)
  have ht : BASEMSAux.Total t := fun _ => rfl
  have inc : BASEMSAux.Inc s t := by
    intro i
    cases h : s i <;> simp [t,h]
  have st := (BASEMSAux.size_inc l hl s t inc).2 (eq.trans (BASEMSAux.total_size l t ht).symm)
  exact st ▸ ht

private theorem joint_iff_weight (l : List ℕ) (hl : BASEMSAux.Pos l) (s t : Lab l.length)
    (dis : BASEMSAux.Apart s t) :
    JointTotal s t ↔ lsize l s + lsize l t = l.sum := by
  induction l with
  | nil => simp [JointTotal,lsize]
  | cons x l ih =>
    have hx := hl x (by simp)
    have ie := ih (fun y hy => hl y (by simp [hy])) (fun i => s i.succ) (fun i => t i.succ)
      (fun i => dis i.succ)
    have le := BASEMSAux.size_apart l (fun i => s i.succ) (fun i => t i.succ) (fun i => dis i.succ)
    change (∀ i : Fin (l.length+1), (s i).isSome = true ∨ (t i).isSome = true) ↔ _
    rw [Fin.forall_fin_succ,BASEMSAux.size_cons,BASEMSAux.size_cons,List.sum_cons]
    change ((_ ∨ _) ∧ JointTotal (fun i : Fin l.length => s i.succ) (fun i => t i.succ)) ↔ _
    rw [ie]
    have d := dis 0
    cases hs : s 0 <;> cases ht : t 0 <;> simp [hs,ht] at d ⊢ <;> omega

private theorem sum_one_single (l : List ℕ) (hl : BASEMSAux.Pos l) (hs : l.sum = 1) : l = [1] := by
  have bound := BASEMSAux.length_bound l hl
  cases l with
  | nil => simp at hs
  | cons x l =>
    cases l with
    | nil => simp_all
    | cons => simp at bound hs; omega

theorem noLengths {l : List ℕ} (h : BASEMSAux.Pos l) : l.length = 0 ↔ l.sum = 0 := by
  have le := BASEMSAux.length_bound l h
  constructor
  · intro len
    cases l <;> simp_all
  · omega

theorem validLabels (row : Row p n e) (x : MVx p.length n.length e.length) :
    RValid p n e x ↔ cutOK x := by
  have pp : BASEMSAux.Pos p := fun i hi => by have := row.po i hi; omega
  have pn : BASEMSAux.Pos n := fun i hi => by have := row.no i hi; omega
  have pe : BASEMSAux.Pos e := fun i hi => (row.pe i hi).2
  have odd := rankOdd row
  have wp (s) : lsize p s % 2 = BASEMSAux.count s % 2 := by
    simpa using BASEMSAux.size_parity p 1 row.po s
  have wn (t) : lsize n t % 2 = BASEMSAux.count t % 2 := by
    simpa using BASEMSAux.size_parity n 1 row.no t
  have we (u) : lsize e u % 2 = 0 := by
    simpa using BASEMSAux.size_parity e 0 (fun i hi => (row.pe i hi).1) u
  cases x with
  | F s u =>
    have pr : levF p e s u % 2 = 0 ↔ BASEMSAux.count s % 2 = 1 := by
      have h := wp s
      have k := we u
      unfold levF
      omega
    have full : lsize p s = p.sum ∧ n.sum = 0 ∧ lsize e u = e.sum ↔
        levF p e s u = rk p n e + 1 := by
      have h := BASEMSAux.size_bound p s
      have k := BASEMSAux.size_bound e u
      unfold levF rk; omega
    have up : levF p e s u ≤ rk p n e + 1 := by
      have h := BASEMSAux.size_bound p s
      have k := BASEMSAux.size_bound e u
      unfold levF rk; omega
    have lo : 0 < levF p e s u := Nat.zero_lt_succ _
    simp only [RValid,isRVx,qvR,Bool.and_eq_true,bool_decision,cutOK,total_iff_weight p pp,
      total_iff_weight e pe,noLengths pn,full,← pr]
    generalize levF p e s u = L at *
    generalize rk p n e = N at *
    omega
  | T t v =>
    have := wn t
    have := we v
    have bound := levT_le (poSumPos row) t v
    have ns := BASEMSAux.size_bound n t
    have es := BASEMSAux.size_bound e v
    have spec : levT n e t v = rk p n e → p = [1] := by
      intro he
      apply sum_one_single p pp
      have hp := poSumPos row
      unfold levT rk at he
      omega
    have large := row.rankMin
    simp only [RValid,isRVx,qvR,isM,Bool.or_eq_true,Bool.and_eq_true,bool_decision,cutOK,
      ← BASEMSAux.size_zero n pn,← BASEMSAux.size_zero e pe]
    by_cases top : levT n e t v = rk p n e
    · have h := spec top
      have topR : BASEMSAux.count t % 2 = 0 ∧ ¬(lsize n t = 0 ∧ lsize e v = 0) := by
        have ht := wn t
        have hv := we v
        unfold levT at top
        omega
      exact iff_of_true (Or.inr ⟨h,top⟩) topR
    · unfold levT at *
      omega
  | D => simp [RValid,isRVx,cutOK]

private theorem crossEdge (row : Row p n e) (s : Lab p.length) (t : Lab n.length)
    (u v : Lab e.length) (f : cutOK (MVx.F (b := n.length) s u)) (g : cutOK (MVx.T (a := p.length) t v)) :
    adj p n e (.F s u) (.T t v) = true ↔ mixedOK s t u v := by
  have pp : BASEMSAux.Pos p := fun i hi => by have := row.po i hi; omega
  have pn : BASEMSAux.Pos n := fun i hi => by have := row.no i hi; omega
  have pe : BASEMSAux.Pos e := fun i hi => (row.pe i hi).2
  simp only [adj,rule,Bool.or_false,Bool.and_eq_true,bool_decision,mixedOK,and_comm (a := _ ≤ _)]
  apply and_congr_right
  intro dis
  have sep : BASEMSAux.Apart u v := of_decide_eq_true dis
  rw [total_iff_weight p pp,total_iff_weight n pn,joint_iff_weight e pe _ _ sep]
  have odd := rankOdd row
  have := BASEMSAux.size_bound p s
  have := BASEMSAux.size_bound n t
  have := BASEMSAux.size_apart e u v sep
  have sp : lsize p s % 2 = 1 := by simpa [f.1] using BASEMSAux.size_parity p 1 row.po s
  have st : lsize n t % 2 = 0 := by simpa [g.1] using BASEMSAux.size_parity n 1 row.no t
  have eu : lsize e u % 2 = 0 := by simpa using BASEMSAux.size_parity e 0 (fun i hi => (row.pe i hi).1) u
  have ev : lsize e v % 2 = 0 := by simpa using BASEMSAux.size_parity e 0 (fun i hi => (row.pe i hi).1) v
  unfold levF levT rk at *
  omega

private theorem comparableLevels (l k : List ℕ) (hl : BASEMSAux.Pos l) (hk : BASEMSAux.Pos k)
    (s t : Lab l.length) (u v : Lab k.length) (diff : ¬ (s = t ∧ u = v)) :
    ((incl s t && incl u v) || (incl t s && incl v u)) = true →
      lsize l s + lsize k u + 1 ≠ lsize l t + lsize k v + 1 := by
  simp only [Bool.or_eq_true,Bool.and_eq_true,incl,bool_decision]
  rintro (⟨h,i⟩ | ⟨h,i⟩)
  · exact BASEMSAux.nested_ne hl hk diff h i
  · exact Ne.symm (BASEMSAux.nested_ne hl hk (fun ⟨j,k⟩ => diff ⟨j.symm,k.symm⟩) h i)

theorem cutEdges (row : Row p n e) {x y : MVx p.length n.length e.length}
    (hx : cutOK x) (hy : cutOK y) (ne : x ≠ y) :
    adj p n e x y = true ↔ cutEdge x y = true := by
  have pp : BASEMSAux.Pos p := fun i hi => by have := row.po i hi; omega
  have pn : BASEMSAux.Pos n := fun i hi => by have := row.no i hi; omega
  have pe : BASEMSAux.Pos e := fun i hi => (row.pe i hi).2
  cases x <;> cases y <;> try contradiction
  case F.F s u t v =>
    have h := comparableLevels p e pp pe s t u v (fun ⟨h,k⟩ => ne (h ▸ k ▸ rfl))
    simp only [adj,rule,cutEdge,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',falseDecision,levF] at *
    constructor
    · tauto
    · exact fun ed => Or.inl ⟨decide_eq_false (h ed),ed⟩
  case T.T s u t v =>
    have h := comparableLevels n e pn pe s t u v (fun ⟨h,k⟩ => ne (h ▸ k ▸ rfl))
    simp only [adj,rule,cutEdge,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',falseDecision,levT] at *
    constructor
    · tauto
    · exact fun ed => Or.inl ⟨decide_eq_false (h ed),ed⟩
  case F.T => simpa [cutEdge] using crossEdge row _ _ _ _ hx hy
  case T.F => simpa [cutEdge,adj,rule,Bool.or_comm] using crossEdge row _ _ _ _ hy hx

theorem baseOfOpen (row : Row p n e)
    (h : CMdim (openCuts p.length n.length e.length) (targetDim p n e)) :
    CMdim (flag (cutVerts p n e) (qadj p n e)) (targetDim p n e) := by
  classical
  let f : Vertex p n e → MVx p.length n.length e.length
    | .N x => x
    | .C .. => .F (fun _ => none) (fun _ => none)
  have vertices {x : MVx p.length n.length e.length} : .N x ∈ cutVerts p n e ↔ cutOK x := by
    rw [mem_cut,mem_rv]
    exact (and_iff_left rfl).trans (validLabels row x)
  have labels {x : MVx p.length n.length e.length} : x ∈ cutLabels _ _ _ ↔ cutOK x := by
    simp [cutLabels]
  apply flag_chart (T := cutLabels ..) (R := cutEdge) f QVx.N _ _ _ _ _ h
  · intro x hx
    cases x with
    | N => exact labels.mpr (vertices.mp hx)
    | C => exact Bool.noConfusion (mem_cut.mp hx).2
  · exact fun x hx => vertices.mpr (labels.mp hx)
  · intro x hx
    cases x <;> first | rfl | exact Bool.noConfusion (mem_cut.mp hx).2
  · intros; rfl
  · intro x hx y hy ne
    cases x with
    | C => exact Bool.noConfusion (mem_cut.mp hx).2
    | N x =>
      cases y with
      | C => exact Bool.noConfusion (mem_cut.mp hy).2
      | N y => exact cutEdges row (vertices.mp hx) (vertices.mp hy) (fun eq => ne (congrArg QVx.N eq))

theorem fullOfOpen (godd : ∀ a b c : ℕ, a % 2 = 1 → b % 2 = 0 →
    CMdim (openCuts a b c) ((((a-1)/2 : ℕ) : ℤ) + ((b/2 : ℕ) : ℤ) + c - 1)) : MSRQ :=
  fullOfBase fun _ _ _ row => baseOfOpen row (godd _ _ _ row.aOdd row.bEven)

section SignedRanks

open CMADMAux.Residual

def used {k} (s : Lab k) := Finset.univ.filter (fun i => (s i).isSome)
private theorem usedCard {k} (s : Lab k) : (used s).card = BASEMSAux.count s := by
  simpa only [used,Option.isSome_iff_ne_none] using BASEMSAux.support_count s

def permitted {k} (X : Signs k) (s : Lab k) := ∀ i b, s i = some b → b ∈ X i
private def labComp {k} (s t : Lab k) := incl s t || incl t s

private noncomputable def signedRanks {k} (X : Signs k) (p bound : ℕ) : Finset (Lab k) := by
  classical
  exact Finset.univ.filter fun s =>
    permitted X s ∧ 0 < (used s).card ∧ (used s).card % 2 = p ∧ (used s).card ≤ bound

private theorem memSigned {k p bound} {X : Signs k} {s : Lab k} :
    s ∈ signedRanks X p bound ↔ permitted X s ∧ 0 < (used s).card ∧
      (used s).card % 2 = p ∧ (used s).card ≤ bound := by
  classical
  simp [signedRanks]

private def rankBox {k} (W : Finset (Fin k)) (p bound : ℕ) (hp : p ≤ 1) : RankSelection (Fin k) where
  Ω := W
  X := ∅
  P := W
  rs := List.range' (2-p) ((min W.card bound+p)/2) 2
  sub := Finset.empty_subset _
  extra := by simp
  sorted := by apply List.pairwise_lt_range' <;> decide
  bounds := by
    intro r hr
    obtain ⟨i,hi,he⟩ := List.mem_range'.mp hr
    simp
    omega

private theorem memRankBox {k} {W S : Finset (Fin k)} {p bound : ℕ} {hp : p ≤ 1} :
    S ∈ (rankBox W p bound hp).carrier ↔ S ⊆ W ∧ 0 < S.card ∧ S.card % 2 = p ∧ S.card ≤ bound := by
  rw [RankSelection.mem_carrier]
  simp only [rankBox,Finset.empty_subset,true_and,List.mem_range']
  constructor
  · rintro ⟨sub,⟨i,hi,he⟩,j,hj,_⟩
    exact ⟨sub,Finset.card_pos.mpr ⟨j,hj⟩,by omega,by omega⟩
  · rintro ⟨sub,pos,par,le⟩
    have card := Finset.card_le_card sub
    obtain ⟨j,hj⟩ := Finset.card_pos.mp pos
    exact ⟨sub,⟨(S.card+p)/2-1,by omega,by omega⟩,j,hj,sub hj⟩

private theorem rankBoxCM {k} (W : Finset (Fin k)) (p bound : ℕ) (hp : p ≤ 1) :
    @CMdim _ (enumOrder _) (@flag _ (enumOrder _) _ (rankBox W p bound hp).carrier compSupport)
      ((((min W.card bound+p)/2 : ℕ) : ℤ)-1) := by
  let Z := rankBox W p bound hp
  have eq : @flag _ (enumOrder _) _ Z.carrier compSupport = orderComplex Z.carrier := by
    ext C
    rw [@mem_flag _ (enumOrder _) _,mem_orderComplex]
    apply and_congr_right
    intro sub
    constructor
    · intro h x hx y hy
      by_cases he : x = y
      · exact Or.inl he.le
      · exact of_decide_eq_true (h x hx y hy he)
    · exact fun h x hx y hy _ => decide_eq_true (h x hx y hy)
  rw [eq]
  by_cases non : W.Nonempty
  · have h := Z.pure_dim (enumOrder _) non
    exact ⟨h.1,Z.cm _,by simpa [Z,rankBox] using h.2⟩
  · apply @CMdim_of_sized _ (enumOrder _) _ _ (Z.cm _)
    have we := Finset.not_nonempty_iff_eq_empty.mp non
    intro C h
    have ce : C = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      have z := memRankBox.mp ((mem_orderComplex.mp h).1 hq)
      have := Finset.card_le_card z.1
      rw [we,Finset.card_empty] at this
      exact (not_lt_of_ge this) z.2.1
    refine ⟨C,h,Finset.Subset.rfl,?_⟩
    simp [ce,we]; omega

private def signLabel {k} (X : Signs k) (S : Finset (Fin k)) : Lab k :=
  fun i => if i ∈ S then some (chooseSign X i) else none

private theorem usedLabel {k} (X : Signs k) (S : Finset (Fin k)) : used (signLabel X S) = S := by
  ext i; by_cases h : i ∈ S <;> simp [used,signLabel,h]

private theorem signInc {k} (X : Signs k) (S T : Finset (Fin k)) :
    incl (signLabel X S) (signLabel X T) = true ↔ S ⊆ T := by
  simp only [incl,bool_decision]
  constructor
  · intro h i hi
    by_contra hn
    simpa [signLabel,hi,hn] using h i
  · intro sub i
    by_cases h : i ∈ S
    · simp [signLabel,h,sub h]
    · simp [signLabel,h]

private theorem permittedUsed {k} {X : Signs k} {s : Lab k} (h : permitted X s) : used s ⊆ supportSigns X := by
  intro i hi
  have live := (Finset.mem_filter.mp hi).2
  cases hs : s i with
  | none => simp [hs] at live
  | some b => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨b,h i b hs⟩⟩

private abbrev signDim {k} (X : Signs k) (p bound : ℕ) : ℤ :=
  (((min (supportSigns X).card bound+p)/2 : ℕ) : ℤ) - 1

private theorem fixedSigned {k} (X : Signs k) (p bound : ℕ) (hp : p ≤ 1) (fixed : freeSigns X = ∅) :
    @CMdim _ (enumOrder _) (@flag _ (enumOrder _) _ (signedRanks X p bound) labComp) (signDim X p bound) := by
  classical
  let Z := rankBox (supportSigns X) p bound hp
  have back {s : Lab k} (h : permitted X s) : signLabel X (used s) = s := by
    funext i
    cases hsi : s i with
    | none => simp [signLabel,used,hsi]
    | some b => simp [signLabel,used,hsi,only_sign fixed (h i b hsi)]
  apply @flag_chart _ (enumOrder _) _ _ (enumOrder _) _ _ Z.carrier _ compSupport
    used (signLabel X) _ _ _ _ _ _ (rankBoxCM _ _ _ hp)
  · intro s hs
    obtain ⟨pm,lo,par,hi⟩ := memSigned.mp hs
    exact memRankBox.mpr ⟨permittedUsed pm,lo,par,hi⟩
  · intro S hS
    obtain ⟨sub,lo,par,hi⟩ := memRankBox.mp hS
    apply memSigned.mpr
    rw [usedLabel]
    refine ⟨?_,lo,par,hi⟩
    intro i b hb
    by_cases h : i ∈ S
    · simp [signLabel,h] at hb
      exact hb ▸ chosen_sign (sub h)
    · simp [signLabel,h] at hb
  · exact fun s hs => back (memSigned.mp hs).1
  · exact fun S _ => usedLabel X S
  · intro s hs t ht _
    conv_lhs => rw [← back (memSigned.mp hs).1,← back (memSigned.mp ht).1]
    simp only [labComp,Bool.or_eq_true,signInc,compSupport,bool_decision]

/-- Glue a graph flag complex along two choices for a coordinate. Every flag
uses at most one of the exclusive choices. -/
private theorem binaryGlue {V : Type} [LinearOrder V] [Fintype V]
    (S L R B : Finset V) (E : V → V → Bool) (cover : S = L ∪ R) (inter : B = L ∩ R)
    (apart : ∀ x ∈ L, x ∉ R → ∀ y ∈ R, y ∉ L → E x y ≠ true) {d t : ℤ}
    (hl : CMdim (flag L E) d) (hr : CMdim (flag R E) d) (hb : CMdim (flag B E) t) (ht : d-1 ≤ t) :
    CMdim (flag S E) d := by
  classical
  have un : flag S E = flag L E ∪ flag R E := by
    ext C
    simp only [mem_flag,Finset.mem_union]
    constructor
    · rintro ⟨sub,edge⟩
      by_cases ls : C ⊆ L
      · exact Or.inl ⟨ls,edge⟩
      · obtain ⟨y,hy,yL⟩ := Finset.not_subset.mp ls
        have yR : y ∈ R := (Finset.mem_union.mp (cover ▸ sub hy)).resolve_left yL
        refine Or.inr ⟨?_,edge⟩
        intro x hx
        by_contra xR
        have xL := (Finset.mem_union.mp (cover ▸ sub hx)).resolve_right xR
        exact apart _ xL xR _ yR yL (edge x hx y hy (fun eq => xR (eq ▸ yR)))
    · rintro (⟨sub,edge⟩ | ⟨sub,edge⟩)
      · exact ⟨cover ▸ sub.trans Finset.subset_union_left,edge⟩
      · exact ⟨cover ▸ sub.trans Finset.subset_union_right,edge⟩
  have meet : flag L E ∩ flag R E = flag B E := by
    ext C
    simp only [Finset.mem_inter,mem_flag,inter,Finset.subset_inter_iff]
    tauto
  rw [un]
  exact cm_glue_ge hl hr (meet ▸ hb) ht

private theorem permittedPart {k} {X : Signs k} {u : Fin k} (uf : u ∈ freeSigns X)
    (z : Option Bool) (s : Lab k) :
    permitted (partSign X u z) s ↔ permitted X s ∧ (s u = none ∨ s u = z) := by
  have all := (Finset.mem_filter.mp uf).2
  constructor
  · intro h
    constructor
    · intro i b hi
      by_cases eq : i = u
      · subst i; rw [all]; simp
      · simpa [partSign,eq] using h i b hi
    · cases hu : s u with
      | none => exact Or.inl rfl
      | some b =>
        have hb := h u b hu
        cases z <;> simp_all [partSign]
  · rintro ⟨h,hu⟩ i b hi
    by_cases eq : i = u
    · subst i
      rcases hu with hu | hu
      · simp [hu] at hi
      · rw [hi] at hu; simp [partSign,← hu]
    · simpa [partSign,eq] using h i b hi

set_option maxHeartbeats 2000000 in
theorem signedRanksCM {k} (X : Signs k) (p bound : ℕ) (hp : p ≤ 1) :
    @CMdim _ (enumOrder _) (@flag _ (enumOrder _) _ (signedRanks X p bound) labComp) (signDim X p bound) := by
  classical
  letI : DecidableEq (Lab k) := (enumOrder (Lab k)).toDecidableEq
  rcases (freeSigns X).eq_empty_or_nonempty with fixed | ⟨u,uf⟩
  · exact fixedSigned X p bound hp fixed
  let A (z : Option Bool) := signedRanks (partSign X u z) p bound
  have spec (z s) : s ∈ A z ↔ s ∈ signedRanks X p bound ∧ (s u = none ∨ s u = z) := by
    simp only [A,memSigned,permittedPart uf]; tauto
  have split : signedRanks X p bound = A (some true) ∪ A (some false) := by
    ext s
    simp only [Finset.mem_union,spec]
    cases su : s u with
    | none => simp
    | some b => cases b <;> simp
  have meet : A none = A (some true) ∩ A (some false) := by
    ext s
    simp only [Finset.mem_inter,spec]
    cases su : s u with
    | none => simp
    | some b => cases b <;> simp
  have sub (z) := signedRanksCM (partSign X u z) p bound hp
  have one (v : Bool) : signDim (partSign X u (some v)) p bound = signDim X p bound := by
    simp [signDim,cut_support uf]
  have bothD : signDim X p bound - 1 ≤ signDim (partSign X u none) p bound := by
    have member : u ∈ supportSigns X := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,by rw [(Finset.mem_filter.mp uf).2]; exact Finset.univ_nonempty⟩
    have sz := Finset.card_erase_add_one member
    simp only [signDim,cut_support uf,Option.isSome_none,Bool.false_eq_true,ite_false]
    omega
  have single (v : Bool) : @CMdim _ (enumOrder _) (@flag _ (enumOrder _) _ (A (some v)) labComp) (signDim X p bound) := by
    rw [← one v]
    exact sub (some v)
  apply @binaryGlue _ (enumOrder _) _ _ _ _ _ labComp split meet _ _ _
    (single true) (single false) (sub none) bothD
  intro s hs ht t hu hv ed
  obtain ⟨sA,ss⟩ := (spec _ _).mp hs
  obtain ⟨tA,tt⟩ := (spec _ _).mp hu
  have sv : s u = some true := ss.resolve_left (fun sn => ht ((spec _ _).mpr ⟨sA,Or.inl sn⟩))
  have tv : t u = some false := tt.resolve_left (fun tn => hv ((spec _ _).mpr ⟨tA,Or.inl tn⟩))
  simp only [labComp,Bool.or_eq_true] at ed
  rcases ed with ed | ed
  · have z := of_decide_eq_true ed u
    simp [sv,tv] at z
  · have z := of_decide_eq_true ed u
    simp [sv,tv] at z
termination_by (freeSigns X).card
decreasing_by rw [cut_free uf]; exact Finset.card_erase_lt_of_mem uf

end SignedRanks

section NoEvenCycles

open CMADMAux.Residual

private def zeroLab : Lab 0 := fun i => i.elim0
private theorem zeroEq (u : Lab 0) : u = zeroLab := funext (fun i => i.elim0)
private theorem inclZero : incl zeroLab zeroLab = true := decide_eq_true (fun _ => Or.inr rfl)
private theorem totalZero : Total zeroLab := fun i => i.elim0
private theorem jointZero : JointTotal zeroLab zeroLab := fun i => i.elim0
private theorem disjZero : disj zeroLab zeroLab = true := decide_eq_true (fun i => i.elim0)

private theorem totalUsed {k} (s : Lab k) : Total s ↔ (used s).card = k := by
  have h : Total s ↔ used s = Finset.univ := by
    simp [Total,used,Finset.eq_univ_iff_forall]
  rw [h]
  constructor
  · intro eq; simp [eq]
  · intro card
    exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [card])

private theorem posUsed {k} (s : Lab k) : 0 < (used s).card ↔ ¬ ∀ j, s j = none := by
  simp [Finset.card_pos,used,Finset.Nonempty,Option.isSome_iff_ne_none]

private def allSigns (k : ℕ) : Signs k := fun _ => Finset.univ
private theorem fullRanks {k} (s : Lab k) (par lim : ℕ) :
    s ∈ signedRanks (allSigns k) par lim ↔
    0 < (used s).card ∧ (used s).card % 2 = par ∧ (used s).card ≤ lim := by
  rw [memSigned]
  exact and_iff_right (fun _ _ _ => Finset.mem_univ _)

private def isF0 {a b} : MVx a b 0 → Prop
  | .F .. => True
  | _ => False

private noncomputable def rect (a b f t : ℕ) : Finset (MVx a b 0) := by
  classical
  exact ((signedRanks (allSigns a) 1 f).image (fun s => MVx.F s zeroLab)) ∪
    ((signedRanks (allSigns b) 0 t).image (fun s => MVx.T s zeroLab))

private theorem rectF {a b f t} (s : Lab a) (u : Lab 0) :
    MVx.F s u ∈ rect a b f t ↔ s ∈ signedRanks (allSigns a) 1 f := by simp [rect,zeroEq u]
private theorem rectT {a b f t} (s : Lab b) (u : Lab 0) :
    MVx.T s u ∈ rect a b f t ↔ s ∈ signedRanks (allSigns b) 0 t := by simp [rect,zeroEq u]
private theorem rectD {a b f t} {s u v w} : MVx.D s u v w ∉ rect a b f t := by simp [rect]

theorem sameF {a b} (s t : Lab a) :
    cutEdge (MVx.F (b := b) s zeroLab) (.F t zeroLab) = labComp s t := by simp [cutEdge,labComp,inclZero]
private theorem sameT {a b} (s t : Lab b) :
    cutEdge (MVx.T (a := a) s zeroLab) (.T t zeroLab) = labComp s t := by simp [cutEdge,labComp,inclZero]

private theorem rectCM (a b f t : ℕ) (miss : f < a ∨ t < b ∨ t = 0) :
    CMdim (flag (rect a b f t) cutEdge) (((((min a f+1)/2 : ℕ) : ℤ)) + (((min b t)/2 : ℕ) : ℤ) - 1) := by
  classical
  let S := rect a b f t
  have cs {k} (p bound : ℕ) (hp : p ≤ 1) :
      @CMdim _ (enumOrder _) (@flag _ (enumOrder _) _ (signedRanks (allSigns k) p bound) labComp)
        ((((min k bound+p)/2 : ℕ) : ℤ)-1) := by
    simpa [signDim,supportSigns,allSigns] using signedRanksCM (allSigns k) p bound hp
  have left : CMdim (flag (S.filter isF0) cutEdge) ((((min a f+1)/2 : ℕ) : ℤ)-1) := by
    let readF : MVx a b 0 → Lab a
      | .F s _ => s
      | _ => fun _ => none
    apply @flag_chart _ _ _ _ (enumOrder _) _ _ _ _ labComp readF (fun s => .F s zeroLab) _ _ _ _ _ _ (cs 1 f (by decide))
    · intro x hx
      obtain ⟨hv,ff⟩ := Finset.mem_filter.mp hx
      cases x <;> first | exact rectF _ _ | exact (rectF ..).mp hv | contradiction
    · exact fun y hy => Finset.mem_filter.mpr ⟨(rectF ..).mpr hy,trivial⟩
    · intro x hx; obtain ⟨_,hf⟩ := Finset.mem_filter.mp hx
      cases x with
      | F s u => exact congrArg (MVx.F s) (zeroEq u).symm
      | T => contradiction
      | D => contradiction
    · intros; rfl
    · intro x hx y hy _
      have fx := (Finset.mem_filter.mp hx).2
      have fy := (Finset.mem_filter.mp hy).2
      cases x with
      | F s u =>
        cases y with
        | F s' u' => simp only [readF,zeroEq u,zeroEq u',sameF]
        | T => contradiction
        | D => contradiction
      | T => contradiction
      | D => contradiction
  have right : CMdim (flag (S.filter (fun x => ¬ isF0 x)) cutEdge) ((((min b t)/2 : ℕ) : ℤ)-1) := by
    let readT : MVx a b 0 → Lab b
      | .T s _ => s
      | _ => fun _ => none
    have shape {x : MVx a b 0} (hx : x ∈ S.filter (fun x => ¬ isF0 x)) :
        ∃ s ∈ signedRanks (allSigns b) 0 t, x = .T s zeroLab := by
      obtain ⟨hv,ff⟩ := Finset.mem_filter.mp hx
      cases x with
      | F => exact (ff trivial).elim
      | T s u => exact ⟨s,(rectT ..).mp hv,congrArg (MVx.T s) (zeroEq u)⟩
      | D => exact (rectD hv).elim
    apply @flag_chart _ _ _ _ (enumOrder _) _ _ _ _ labComp readT (fun s => .T s zeroLab) _ _ _ _ _ _ (cs 0 t (by decide))
    · intro x hx; obtain ⟨s,hs,rfl⟩ := shape hx; exact hs
    · exact fun y hy => Finset.mem_filter.mpr ⟨(rectT ..).mpr hy,id⟩
    · intro x hx; obtain ⟨s,hs,rfl⟩ := shape hx; rfl
    · intros; rfl
    · intro x hx y hy _
      obtain ⟨s,_,rfl⟩ := shape hx
      obtain ⟨t,_,rfl⟩ := shape hy
      simp only [readT,sameT]
  have cross : ∀ x ∈ S, isF0 x → ∀ y ∈ S, ¬ isF0 y →
      cutEdge x y = true ∧ cutEdge y x = true := by
    intro x hx fx y hy fy
    cases x <;> try contradiction
    cases y with
    | F => exact (fy trivial).elim
    | D => exact (rectD hy).elim
    | T s u =>
      rename_i r v
      obtain ⟨_,_,rf⟩ := (fullRanks ..).mp ((rectF ..).mp hx)
      obtain ⟨sp,_,st⟩ := (fullRanks ..).mp ((rectT ..).mp hy)
      simp only [zeroEq u,zeroEq v,cutEdge,bool_decision,mixedOK,disjZero,jointZero,
        totalUsed,true_and,and_true,and_self]
      omega
  have h := flag_split isF0 cross left right
  convert h using 1 <;> omega

private theorem noPEVertices (a b : ℕ) (ha : a % 2 = 1) :
    cutLabels a b 0 = rect a b (if b = 0 then a-1 else a) b := by
  classical
  ext x
  simp only [cutLabels,Finset.mem_filter,Finset.mem_univ,true_and]
  cases x with
  | F s u =>
    have h := Finset.card_le_univ (used s)
    simp only [Fintype.card_fin] at h
    rw [rectF,fullRanks,cutOK,← usedCard,totalUsed,zeroEq u]
    simp only [totalZero,and_true]
    split_ifs <;> omega
  | T s u =>
    have h := Finset.card_le_univ (used s)
    simp only [Fintype.card_fin] at h
    rw [rectT,fullRanks,cutOK,← usedCard,zeroEq u]
    have zu : ∀ i, zeroLab i = none := fun i => i.elim0
    simp only [zu,and_true,posUsed]
    tauto
  | D => exact iff_of_false id rectD

set_option maxHeartbeats 1500000 in
/-- The open-cut theorem when all PE cycles have been deleted. -/
theorem openCutsZero (a b : ℕ) (ha : a % 2 = 1) (hb : b % 2 = 0) :
    CMdim (openCuts a b 0) (((((a-1)/2 : ℕ) : ℤ)) + ((b/2 : ℕ) : ℤ) - 1) := by
  classical
  letI : DecidableEq (MVx a b 0) := (inferInstance : LinearOrder (MVx a b 0)).toDecidableEq
  unfold openCuts
  rw [noPEVertices a b ha]
  by_cases bz : b = 0
  · subst b
    simp only [ite_true]
    convert rectCM a 0 (a-1) 0 (Or.inr (Or.inr rfl)) using 1 <;> omega
  rw [if_neg bz]
  let L := rect a b (a-1) b
  let R := rect a b a (b-1)
  let B := rect a b (a-1) (b-1)
  have cover : rect a b a b = L ∪ R := by
    ext x
    cases x with
    | F => simp only [L,R,Finset.mem_union,rectF,fullRanks]; omega
    | T => simp only [L,R,Finset.mem_union,rectT,fullRanks]; omega
    | D => simp [L,R,rect]
  have inter : B = L ∩ R := by
    ext x
    cases x with
    | F => simp only [B,L,R,Finset.mem_inter,rectF,fullRanks]; omega
    | T => simp only [B,L,R,Finset.mem_inter,rectT,fullRanks]; omega
    | D => simp [L,R,B,rect]
  have apart : ∀ x ∈ L, x ∉ R → ∀ y ∈ R, y ∉ L → cutEdge x y ≠ true := by
    intro x hx nx y hy ny he
    cases x with
    | F s u => simp only [L,R,rectF,fullRanks] at hx nx; omega
    | D => exact rectD hx
    | T s u =>
      cases y with
      | D => exact rectD hy
      | T t v => simp only [L,R,rectT,fullRanks] at hy ny; omega
      | F t v =>
        have m : mixedOK t s v u := of_decide_eq_true he
        apply m.2
        simp only [L,R,rectF,rectT,fullRanks] at hx nx hy ny
        exact ⟨(totalUsed _).mpr (by omega),(totalUsed _).mpr (by omega),fun i => i.elim0⟩
  have l := rectCM a b (a-1) b (Or.inl (by omega))
  have r := rectCM a b a (b-1) (Or.inr (Or.inl (by omega)))
  have meet := rectCM a b (a-1) (b-1) (Or.inl (by omega))
  apply binaryGlue _ L R B _ cover inter apart (t := _)
  · convert l using 1 <;> omega
  · convert r using 1 <;> omega
  · exact meet
  · omega

end NoEvenCycles

section Dimension

private theorem used_le {k} (s : Lab k) : (used s).card ≤ k := by simpa using Finset.card_le_univ (used s)

private theorem usedInc {k} {s t : Lab k} (inc : incl s t = true) : used s ⊆ used t := by
  intro i hi
  have si : s i ≠ none := Option.isSome_iff_ne_none.mp (Finset.mem_filter.mp hi).2
  have eq := (of_decide_eq_true inc i).resolve_left si
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Option.isSome_iff_ne_none.mpr (eq ▸ si)⟩

private theorem eqUsedInc {k} {s t : Lab k} (inc : incl s t = true)
    (sz : (used s).card = (used t).card) : s = t := by
  have sets := Finset.eq_of_subset_of_card_le (usedInc inc) sz.ge
  funext i
  rcases of_decide_eq_true inc i with z | eq
  · have h : i ∉ used s := by simp [used,z]
    rw [sets] at h
    have tz : t i = none := by simpa [used,Option.isSome_iff_ne_none] using h
    exact z.trans tz.symm
  · exact eq

private theorem splitSize {k} {u v : Lab k} (dis : disj u v = true) :
    (used u).card + (used v).card ≤ k ∧ ((used u).card + (used v).card = k ↔ JointTotal u v) := by
  have apart : Disjoint (used u) (used v) := by
    apply Finset.disjoint_left.mpr
    intro i hi gi
    obtain hu | hv := of_decide_eq_true dis i
    · simp [used,hu] at hi
    · simp [used,hv] at gi
  rw [← Finset.card_union_of_disjoint apart]
  refine ⟨by simpa using Finset.card_le_univ (used u ∪ used v),?_⟩
  have cov : (used u ∪ used v) = Finset.univ ↔ JointTotal u v := by
    simp [JointTotal,used,Finset.eq_univ_iff_forall]
  rw [← cov]
  constructor
  · exact fun h => Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [h])
  · intro h; simp [h]

private def numLevels (a b c : ℕ) := (a-1)/2 + b/2 + c

private def cutColor {a b c} : MVx a b c → ℕ
  | .F s u => ((used s).card+1)/2 + (used u).card
  | .T t v => numLevels a b c + 1 - ((used t).card/2 + (used v).card)
  | .D .. => 0

private theorem colorRange {a b c} (ha : a%2=1) (hb : b%2=0)
    {x : MVx a b c} (h : cutOK x) : 0 < cutColor x ∧ cutColor x ≤ numLevels a b c := by
  cases x with
  | F s u =>
    have hs := used_le s
    have hu := used_le u
    simp only [cutOK,← usedCard,totalUsed] at h
    simp only [cutColor,numLevels]
    omega
  | T t v =>
    have ht := used_le t
    have hv := used_le v
    have pt := posUsed t
    have pv := posUsed v
    simp only [cutOK,← usedCard] at h
    have non : 0 < (used t).card ∨ 0 < (used v).card := by
      rw [pt,pv]
      tauto
    simp only [cutColor,numLevels]
    omega
  | D => contradiction

private theorem splitColor {a b c} (ha : a%2=1) (hb : b%2=0) (s : Lab a) (t : Lab b) (u v : Lab c)
    (hf : cutOK (MVx.F (b := b) s u)) (ht : cutOK (MVx.T (a := a) t v)) (mix : mixedOK s t u v) :
    cutColor (MVx.F (b := b) s u) < cutColor (MVx.T (a := a) t v) := by
  obtain ⟨dis,nc⟩ := mix
  have sz := splitSize dis
  have hs := used_le s
  have hn := used_le t
  have ps := hf.1
  have pn := ht.1
  rw [← usedCard] at ps pn
  simp only [totalUsed,← sz.2] at nc
  simp only [cutColor,numLevels]
  omega

private theorem equalRank {a c} {s t : Lab a} {u v : Lab c} (p : ℕ)
    (hs : (used s).card%2=p) (ht : (used t).card%2=p) (i : incl s t = true) (j : incl u v = true)
    (offset : ℕ) (eq : ((used s).card+offset)/2 + (used u).card = ((used t).card+offset)/2 + (used v).card) :
    s = t ∧ u = v := by
  have e₁ := Finset.card_le_card (usedInc i)
  have e₂ := Finset.card_le_card (usedInc j)
  exact ⟨eqUsedInc i (by omega),eqUsedInc j (by omega)⟩

private theorem colorDiff {a b c} (ha : a%2=1) (hb : b%2=0) {x y : MVx a b c}
    (hx : cutOK x) (hy : cutOK y) (ne : x ≠ y) (edge : cutEdge x y = true) : cutColor x ≠ cutColor y := by
  classical
  intro eq
  cases x <;> cases y <;> try contradiction
  case F.F s u t v =>
    have hp := hx.1; have hq := hy.1
    rw [← usedCard] at hp hq
    simp only [cutEdge,Bool.or_eq_true,Bool.and_eq_true] at edge
    rcases edge with ⟨i,j⟩ | ⟨i,j⟩
    · obtain ⟨rfl,rfl⟩ := equalRank 1 hp hq i j 1 eq
      exact ne rfl
    · obtain ⟨rfl,rfl⟩ := equalRank 1 hq hp i j 1 eq.symm
      exact ne rfl
  case T.T s u t v =>
    have hp := hx.1; have hq := hy.1
    rw [← usedCard] at hp hq
    have hs := used_le s; have ht := used_le t; have hu := used_le u; have hv := used_le v
    simp only [cutColor,numLevels] at eq
    have ee : ((used s).card+0)/2+(used u).card = ((used t).card+0)/2+(used v).card := by omega
    simp only [cutEdge,Bool.or_eq_true,Bool.and_eq_true] at edge
    rcases edge with ⟨i,j⟩ | ⟨i,j⟩
    · obtain ⟨rfl,rfl⟩ := equalRank 0 hp hq i j 0 ee
      exact ne rfl
    · obtain ⟨rfl,rfl⟩ := equalRank 0 hq hp i j 0 ee.symm
      exact ne rfl
  case F.T => exact (splitColor ha hb _ _ _ _ hx hy (of_decide_eq_true edge)).ne eq
  case T.F => exact (splitColor ha hb _ _ _ _ hy hx (of_decide_eq_true edge)).ne eq.symm

theorem cutDimUpper (a b c : ℕ) (ha : a%2=1) (hb : b%2=0) :
    F1.dim (openCuts a b c) ≤ (numLevels a b c : ℤ)-1 := by
  classical
  have bound (C : Finset (MVx a b c)) (h : C ∈ openCuts a b c) : C.card ≤ numLevels a b c := by
    obtain ⟨hs,ed⟩ := mem_flag.mp h
    have live {x} (m : x ∈ C) : cutOK x := (Finset.mem_filter.mp (hs m)).2
    have inj : Set.InjOn (@cutColor a b c) (↑C : Set (MVx a b c)) := by
      intro x hx y hy eq
      by_contra ne
      exact colorDiff ha hb (live hx) (live hy) ne (ed x hx y hy ne) eq
    have sub : C.image cutColor ⊆ Finset.Icc 1 (numLevels a b c) := by
      intro r hr
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_Icc.mpr (colorRange ha hb (live hx))
    have card := Finset.card_le_card sub
    simpa [Finset.card_image_of_injOn inj,Nat.card_Icc] using card
  have bound' := Finset.sup_le bound
  unfold F1.dim
  omega

private def prefixLabel (k q : ℕ) : Lab k := fun i => if i.val < q then some false else none

private theorem prefixCard (k q : ℕ) : (used (prefixLabel k q)).card = min k q := by
  rw [usedCard]
  induction k generalizing q with
  | zero => simp [BASEMSAux.count]
  | succ k ih =>
    rw [BASEMSAux.count_cons]
    cases q with
    | zero => simp [prefixLabel,BASEMSAux.count]
    | succ q =>
      have shift : (fun i : Fin k => prefixLabel (k+1) (q+1) i.succ) = prefixLabel k q := by
        funext i; simp [prefixLabel]
      rw [shift,ih]
      simp [prefixLabel]; omega

private theorem prefixIncl (k : ℕ) {i j : ℕ} (h : i ≤ j) : incl (prefixLabel k i) (prefixLabel k j) = true := by
  apply decide_eq_true
  intro z
  by_cases zi : z.val < i
  · simp [prefixLabel,zi,zi.trans_le h]
  · simp [prefixLabel,zi]

private def firstF (a b c j : ℕ) : MVx a b c :=
  .F (prefixLabel a (2*j+1)) (prefixLabel c 0)

private def nextT (a b c j : ℕ) : MVx a b c :=
  .T (prefixLabel b (2*j)) (prefixLabel c (j-b/2))

private theorem firstLive {a b c j} (hj : j < (a-1)/2) : cutOK (firstF a b c j) := by
  simp only [firstF,cutOK,← usedCard,totalUsed,prefixCard]
  omega

private theorem nextLive {a b c j} (hb : b%2=0) (lo : 0<j) (hi : j≤b/2+c) : cutOK (nextT a b c j) := by
  simp only [nextT,cutOK,← usedCard]
  have positive : 0 < (used (prefixLabel b (2*j))).card ∨ 0 < (used (prefixLabel c (j-b/2))).card := by
    simp only [prefixCard]; omega
  have pair : ¬ ((∀ i, prefixLabel b (2*j) i = none) ∧ (∀ i, prefixLabel c (j-b/2) i = none)) := by
    rw [posUsed,posUsed] at positive; tauto
  exact ⟨by rw [prefixCard]; omega,pair⟩

private theorem ffEdge {a b c i j} (h : i≤j) : cutEdge (firstF a b c i) (firstF a b c j) = true := by
  simp only [firstF,cutEdge,Bool.or_eq_true,Bool.and_eq_true]
  exact Or.inl ⟨prefixIncl _ (by omega),prefixIncl _ le_rfl⟩

private theorem ttEdge {a b c i j} (h : i≤j) : cutEdge (nextT a b c i) (nextT a b c j) = true := by
  simp only [nextT,cutEdge,Bool.or_eq_true,Bool.and_eq_true]
  exact Or.inl ⟨prefixIncl _ (by omega),prefixIncl _ (by omega)⟩

private theorem ftEdge {a b c i j} (h : i < (a-1)/2) :
    cutEdge (firstF a b c i) (nextT a b c j) = true := by
  classical
  apply decide_eq_true
  refine ⟨decide_eq_true (fun z => Or.inl (by simp [prefixLabel])),?_⟩
  intro cover
  have all := (totalUsed _).mp cover.1
  rw [prefixCard] at all
  omega

private theorem cutEdgeSwap {a b c} (x y : MVx a b c) : cutEdge x y = cutEdge y x := by
  cases x <;> cases y <;> simp only [cutEdge,Bool.or_comm]

private theorem cutDimLower (a b c : ℕ) (ha : a%2=1) (hb : b%2=0) :
    (numLevels a b c : ℤ)-1 ≤ F1.dim (openCuts a b c) := by
  classical
  let k := (a-1)/2
  let N := numLevels a b c
  let v (i : Fin N) : MVx a b c := if i.val < k then firstF a b c i.val else nextT a b c (N-i.val)
  let C := Finset.univ.image v
  have card (i : Fin N) : cutColor (v i) = i.val+1 := by
    have hi := i.isLt
    dsimp [v]
    split
    · simp only [firstF,cutColor,prefixCard]
      dsimp [k] at *; omega
    · simp only [nextT,cutColor,prefixCard]
      dsimp [N,k,numLevels] at *; omega
  have inj : Function.Injective v := by
    intro i j eq
    apply Fin.ext
    have key := congrArg cutColor eq
    rw [card,card] at key
    omega
  have vertex (i : Fin N) : cutOK (v i) := by
    have hi := i.isLt
    dsimp [v]
    split
    · apply firstLive; assumption
    · apply nextLive hb <;> dsimp [N,numLevels,k] at * <;> omega
  have edges (i j : Fin N) (le : i.val ≤ j.val) : cutEdge (v i) (v j) = true := by
    by_cases lo : i.val < k <;> by_cases lj : j.val < k
    · simp only [v,lo,lj,ite_true]; exact ffEdge le
    · simp only [v,lo,lj,ite_true,ite_false]; exact ftEdge lo
    · omega
    · simp only [v,lo,lj,ite_false]
      rw [cutEdgeSwap]
      exact ttEdge (by omega)
  have face : C ∈ openCuts a b c := by
    apply mem_flag.mpr
    constructor
    · intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,vertex i⟩
    · intro x hx y hy _
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
      rcases le_total i.val j.val with h | h
      · exact edges i j h
      · rw [cutEdgeSwap]; exact edges j i h
  have nC : C.card = N := by simp [C,Finset.card_image_of_injective _ inj]
  have bd := Finset.le_sup (f := Finset.card) face
  unfold F1.dim
  rw [nC] at bd
  omega

theorem openCutsDim (a b c : ℕ) (ha : a%2=1) (hb : b%2=0) :
    F1.dim (openCuts a b c) = (((a-1)/2 : ℕ) : ℤ) + ((b/2 : ℕ) : ℤ) + c - 1 := by
  have eq := le_antisymm (cutDimUpper a b c ha hb) (cutDimLower a b c ha hb)
  simpa only [numLevels,Nat.cast_add] using eq

end Dimension

section Retraction

private abbrev VanishesBelow {V : Type} [LinearOrder V] (K : Finset (Finset V)) (d : ℤ) :=
  ∀ i < d, Subsingleton (F1.homology K i)

private theorem flagCone {V : Type} [LinearOrder V] [Fintype V] {S : Finset V} {E : V → V → Bool}
    (z : V) (hz : z ∈ S) (apex : ∀ y ∈ S, y ≠ z → E z y = true ∧ E y z = true)
    (i : ℤ) : Subsingleton (F1.homology (flag S E) i) := by
  have hk := flag_complex S E
  have add (C) (hc : C ∈ flag S E) : insert z C ∈ flag S E := by
    obtain ⟨sub,pairs⟩ := mem_flag.mp hc
    refine mem_flag.mpr ⟨Finset.insert_subset hz sub,?_⟩
    intro x hx y hy ne
    by_cases xx : x = z
    · subst x
      exact (apex _ (sub ((Finset.mem_insert.mp hy).resolve_left ne.symm)) ne.symm).1
    have xc := (Finset.mem_insert.mp hx).resolve_left xx
    by_cases yy : y = z
    · subst y; exact (apex _ (sub xc) xx).2
    exact pairs _ xc _ ((Finset.mem_insert.mp hy).resolve_left yy) ne
  exact F10.Glueing.cone_acyclic _ hk z (add ∅ hk.1) add i

private theorem dominatedFlag {V : Type} [LinearOrder V] [Fintype V] (S : Finset V) (E : V → V → Bool)
    {v : V} (hv : v ∈ S) {d : ℤ} (old : VanishesBelow (flag (S.erase v) E) d)
    (z : V) (hz : z ∈ neighbours S E v)
    (apex : ∀ y ∈ neighbours S E v, y ≠ z → E z y = true ∧ E y z = true) :
    VanishesBelow (flag S E) d := by
  classical
  let K := flag S E
  let B := flag (S.erase v) E
  have ck := flag_complex S E
  have cv : {v} ∈ K := mem_flag.mpr ⟨Finset.singleton_subset_iff.mpr hv,by simp⟩
  have del : B = K.filter (fun T => v ∉ T) := by
    ext C
    simp only [B,K,Finset.mem_filter,mem_flag,Finset.subset_erase]
    tauto
  have cover : closedStar K v ∪ B = K := by
    ext C
    simp only [closedStar,del,Finset.mem_union,Finset.mem_filter]
    constructor
    · tauto
    · intro hc
      by_cases h : v ∈ C
      · exact Or.inl ⟨hc,by simpa [Finset.insert_eq_of_mem h] using hc⟩
      · exact Or.inr ⟨hc,h⟩
  have meet : closedStar K v ∩ B = flag (neighbours S E v) E := by
    rw [← flag_link E hv,del]
    ext C
    simp only [closedStar,K,F1.link,Finset.mem_inter,Finset.mem_filter,Finset.disjoint_singleton_right,
      Finset.union_singleton]
    tauto
  have star := CMADMAux.star_complex ck cv
  have add (C) (hc : C ∈ closedStar K v) := CMADMAux.star_add ck hc
  intro i hi
  change Subsingleton (F1.homology K i)
  rw [← cover]
  apply homology_union_zero star (flag_complex ..) i
  · exact F10.Glueing.cone_acyclic _ star v (add ∅ star.1) add i
  · exact old i hi
  · rw [meet]; exact flagCone z hz apex _

private def bare {a b c} : MVx a b c → Prop
  | .F _ u => ∀ i, u i = none
  | _ => True

noncomputable def noFPE (a b c : ℕ) : Finset (MVx a b c) := by
  classical
  exact (cutLabels a b c).filter bare

private theorem zeroIncl {k} (t : Lab k) : incl (fun _ => none) t = true :=
  decide_eq_true (fun _ => Or.inl rfl)

private theorem purePOValid {a b c} (s : Lab a) (u : Lab c) (h : cutOK (MVx.F (b := b) s u)) :
    cutOK (MVx.F (b := b) s (fun _ : Fin c => none)) := by
  refine ⟨h.1,?_⟩
  rintro ⟨st,bz,ut⟩
  apply h.2 ⟨st,bz,?_⟩
  intro i
  exact Bool.noConfusion (ut i)

private theorem purePOMixed {a b c} (s : Lab a) (t : Lab b) (u v : Lab c) (h : mixedOK s t u v) :
    mixedOK s t (fun _ : Fin c => none) v := by
  refine ⟨decide_eq_true (fun _ => Or.inl rfl),?_⟩
  rintro ⟨st,tt,uv⟩
  apply h.2 ⟨st,tt,?_⟩
  intro i
  exact Or.inr ((uv i).resolve_left (by simp))

set_option maxHeartbeats 450000 in
/-- Remove F-cuts carrying PE cycles in increasing F-rank. At each deletion,
the projected PO label is a cone vertex of the link. -/
theorem retractGlobal (a b c : ℕ) (ha : a%2=1) (hb : b%2=0) (d : ℤ)
    (base : VanishesBelow (flag (noFPE a b c) cutEdge) d) : VanishesBelow (openCuts a b c) d := by
  classical
  letI : DecidableEq (MVx a b c) := (inferInstance : LinearOrder (MVx a b c)).toDecidableEq
  let B := noFPE a b c
  let A := cutLabels a b c
  have sub : B ⊆ A := Finset.filter_subset ..
  have red (S : Finset (MVx a b c)) (lo : B ⊆ S) (up : S ⊆ A) : VanishesBelow (flag S cutEdge) d := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      rcases (S \ B).eq_empty_or_nonempty with emp | more
      · have eq := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp emp) lo
        exact eq ▸ base
      obtain ⟨x,hx,small⟩ := (S \ B).exists_min_image cutColor more
      obtain ⟨xs,xb⟩ := Finset.mem_sdiff.mp hx
      have xvalid : cutOK x := (Finset.mem_filter.mp (up xs)).2
      have hot : ¬ bare x := fun h => xb (Finset.mem_filter.mpr ⟨up xs,h⟩)
      have old := ih (S.erase x) (Finset.erase_ssubset xs)
        (fun y hy => Finset.mem_erase.mpr ⟨fun eq => xb (eq ▸ hy),lo hy⟩)
        ((Finset.erase_subset ..).trans up)
      cases x with
      | T => exact (hot trivial).elim
      | D => contradiction
      | F s u =>
        let z : MVx a b c := .F s (fun _ => none)
        have zB : z ∈ B := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,purePOValid s u xvalid⟩,fun _ => rfl⟩
        have ne : z ≠ .F s u := fun h => xb (h ▸ zB)
        have refl : incl s s = true := decide_eq_true (fun _ => Or.inr rfl)
        have zx : cutEdge z (.F s u) = true := by
          simp only [z,cutEdge,Bool.or_eq_true,Bool.and_eq_true]
          exact Or.inl ⟨refl,zeroIncl _⟩
        apply dominatedFlag S cutEdge (v := .F s u) (d := d) xs old z
        · exact mem_neighbours.mpr ⟨lo zB,ne,(cutEdgeSwap (.F s u) z).trans zx,zx⟩
        intro y hy ny
        obtain ⟨ys,yx,xy,e⟩ := mem_neighbours.mp hy
        suffices h : cutEdge z y = true from ⟨h,(cutEdgeSwap y z).trans h⟩
        cases y with
        | D s₀ u₀ t₀ v₀ => exact False.elim (show cutOK (MVx.D s₀ u₀ t₀ v₀) from (Finset.mem_filter.mp (up ys)).2)
        | T t v => exact decide_eq_true (purePOMixed s t u v (of_decide_eq_true xy))
        | F t v =>
          have live : cutOK (MVx.F (b := b) t v) := (Finset.mem_filter.mp (up ys)).2
          simp only [cutEdge,Bool.or_eq_true,Bool.and_eq_true] at xy
          simp only [z,cutEdge,Bool.or_eq_true,Bool.and_eq_true,zeroIncl]
          rcases xy with ⟨st,_⟩ | ⟨ts,vu⟩
          · exact Or.inl ⟨st,trivial⟩
          · have vbare : bare (MVx.F (b := b) t v) := by
              by_contra nh
              have yhot : MVx.F (b := b) t v ∉ B := fun h => nh (Finset.mem_filter.mp h).2
              have low := small _ (Finset.mem_sdiff.mpr ⟨ys,yhot⟩)
              have lt := colorDiff ha hb live xvalid yx e
              have mono₁ := Finset.card_le_card (usedInc ts)
              have mono₂ := Finset.card_le_card (usedInc vu)
              simp only [cutColor] at low lt
              omega
            exact Or.inr ⟨ts,decide_eq_true (fun j => Or.inl (vbare j))⟩
  exact red A sub Finset.Subset.rfl

end Retraction

section CutLinks

private theorem inclTrans {k} {s t v : Lab k} (h : incl s t = true) (g : incl t v = true) :
    incl s v = true := by
  apply decide_eq_true
  intro i
  rcases of_decide_eq_true h i with hs | hs
  · exact Or.inl hs
  · rw [hs]; exact of_decide_eq_true g i

private theorem reduceMixed {a b c} {s s' : Lab a} {t t' : Lab b} {u u' v v' : Lab c}
    (ss : incl s' s = true) (tt : incl t' t = true) (uu : incl u' u = true) (vv : incl v' v = true)
    (good : mixedOK s t u v) : mixedOK s' t' u' v' := by
  have act {k} {x y : Lab k} (h : incl x y = true) {i : Fin k} (hi : (x i).isSome = true) :
      (y i).isSome = true := by
    have inc := of_decide_eq_true h i
    rwa [← inc.resolve_left (Option.isSome_iff_ne_none.mp hi)]
  constructor
  · apply decide_eq_true
    intro i
    rcases of_decide_eq_true good.1 i with h | h
    · have inc := of_decide_eq_true uu i
      exact Or.inl (inc.elim id (fun e => e.trans h))
    · have inc := of_decide_eq_true vv i
      exact Or.inr (inc.elim id (fun e => e.trans h))
  · rintro ⟨allS,allT,allPE⟩
    exact good.2 ⟨fun i => act ss (allS i),fun i => act tt (allT i),
      fun i => (allPE i).imp (fun h => act uu h) (fun h => act vv h)⟩

/-- Strictly smaller labels of the same cut type inside a vertex link.
The link already excludes the centre. -/
private def lowerCut {a b c} : MVx a b c → MVx a b c → Prop
  | .F s u, .F t v => incl t s = true ∧ incl v u = true
  | .T s u, .T t v => incl t s = true ∧ incl v u = true
  | _,_ => False

noncomputable def cutParts {a b c} (x : MVx a b c) (lower : Bool) : Finset (MVx a b c) := by
  classical
  exact (neighbours (cutLabels a b c) cutEdge x).filter (fun y => decide (lowerCut x y) = lower)

private theorem crossLink {a b c} {x y z : MVx a b c}
    (inner : lowerCut x y) (outer : ¬lowerCut x z) (xz : cutEdge x z = true) :
    cutEdge y z = true := by
  have self {k} (s : Lab k) : incl s s = true := decide_eq_true (fun _ => Or.inr rfl)
  cases x <;> cases y <;> cases z <;>
    simp only [lowerCut,cutEdge,Bool.or_eq_true,Bool.and_eq_true,bool_decision,Bool.false_eq_true] at *
  all_goals try contradiction
  · rcases xz with bigger | smaller
    · exact Or.inl ⟨inclTrans inner.1 bigger.1,inclTrans inner.2 bigger.2⟩
    · exact (outer smaller).elim
  · exact reduceMixed inner.1 (self _) inner.2 (self _) xz
  · exact reduceMixed (self _) inner.1 (self _) inner.2 xz
  · rcases xz with bigger | smaller
    · exact Or.inl ⟨inclTrans inner.1 bigger.1,inclTrans inner.2 bigger.2⟩
    · exact (outer smaller).elim

theorem cutLinkJoin {a b c : ℕ} {x : MVx a b c} (valid : x ∈ cutLabels a b c) {l r : ℤ}
    (hl : CMdim (flag (cutParts x true) cutEdge) l) (hr : CMdim (flag (cutParts x false) cutEdge) r) :
    CMdim (F1.link (openCuts a b c) {x}) (l+r+1) := by
  classical
  unfold openCuts
  rw [flag_link cutEdge valid]
  apply flag_split (lowerCut x)
  · intro y _ inside z hz outside
    have yz := crossLink inside outside (mem_neighbours.mp hz).2.2.1
    exact ⟨yz,(cutEdgeSwap ..).trans yz⟩
  · simpa only [cutParts,decide_eq_true_eq] using hl
  · simpa only [cutParts,decide_eq_false_iff_not] using hr

theorem openCMOfParts (a b c : ℕ) (ha : a%2=1) (hb : b%2=0)
    (global : VanishesBelow (flag (noFPE a b c) cutEdge) (F1.dim (openCuts a b c)))
    (localParts : ∀ x ∈ cutLabels a b c, ∃ l r : ℤ,
      CMdim (flag (cutParts x true) cutEdge) l ∧ CMdim (flag (cutParts x false) cutEdge) r) :
    F1.IsCM (openCuts a b c) := by
  apply cm_of_vertex_links (flag_complex ..) (retractGlobal a b c ha hb _ global)
  intro x hx
  have valid := (mem_flag.mp hx).1 (Finset.mem_singleton_self x)
  obtain ⟨_,_,hl,hr⟩ := localParts x valid
  exact (cutLinkJoin valid hl hr).2.1

end CutLinks

section LowerIntervals

open L40ADM CMADMAux.Residual

private theorem pureFromCM {V : Type} [LinearOrder V] [Fintype V] {K : Finset (Finset V)}
    (h : F1.IsCM K) : F1.IsPure K :=
  F31.PureGlue.isPure_of_isCM _ h

/-- In particular an upper interval at a T-label is available
for the bounded lower factor at a cut. -/
theorem admissibleRanges (a b c p q : ℕ) (κ : Bool) (adm : Admissible a b p q κ) :
    RangeCM a b c p q κ := by
  have all (m : ℕ) : SmallerCM m := by
    induction m with
    | zero => intro a b c p q κ lt; omega
    | succ m prev =>
      intro a b c p q κ lt h
      have ih : SmallerCM (a+b+c) := fun a' b' c' p' q' κ' ht => prev _ _ _ p' q' κ' (by omega)
      apply CMADMAux.Residual.all_ranges h ih
      intro lo hi _ core
      dsimp only
      intro pos
      cases core with
      | whole =>
        have eq : coordRange (famP a b c p q κ) none none = famP a b c p q κ := by
          ext; simp [coordRange,mem_openRange]
        have v := whole_lower (c := c) h
        rw [deltaP_orderComplex] at v
        rw [eq]
        exact v
      | belowF x hx => exact below_F_lower h hx ih pos
      | aboveT x hx => exact above_T_lower h hx ih pos
      | belowD x hx => exact CMADMAux.Residual.D_half_lower false h ih hx
      | aboveD x hx => exact CMADMAux.Residual.D_half_lower true h ih hx
  exact all (a+b+c+1) a b c p q κ (by omega) adm

open BASEMSAux

private abbrev PairLab (k c : ℕ) := MSRAux.Lab k × MSRAux.Lab c

private def pairIncl {k c} (x y : PairLab k c) : Prop :=
  incl x.1 y.1 = true ∧ incl x.2 y.2 = true

private def pairLive {k c} (par : ℕ) (x : PairLab k c) : Prop :=
  (used x.1).card%2=par ∧ ¬((∀ j, x.1 j = none) ∧ (∀ j, x.2 j = none))

private noncomputable def lowerLabels {k c} (par : ℕ) (z : PairLab k c) : Finset (PairLab k c) := by
  classical
  exact Finset.univ.filter (fun x => pairLive par x ∧ pairIncl x z ∧ x ≠ z)

private theorem lowerMem {k c par} {x z : PairLab k c} :
    x ∈ lowerLabels par z ↔ pairLive par x ∧ pairIncl x z ∧ x ≠ z := by
  classical
  simp [lowerLabels]

noncomputable def pairComp {k c} (x y : PairLab k c) : Bool := by
  classical
  exact decide (pairIncl x y ∨ pairIncl y x)

def padded {k} (s : MSRAux.Lab k) : MSRAux.Lab (k+1) := Fin.cons none s
private def topLabel {k c} (x : PairLab k c) : El 1 (k+1) c := phi (.T (padded x.1) x.2)

private theorem paddedCount {k} (s : MSRAux.Lab k) : count (padded s) = count s := by simp [count_cons,padded]
private theorem paddedEmpty {k} (s : MSRAux.Lab k) : (∀ i, padded s i = none) ↔ ∀ i, s i = none := by
  rw [Fin.forall_fin_succ]; simp [padded]

private theorem topLive {k c} (p : ℕ) (x : PairLab k c) : isT p (topLabel x) = true ↔ pairLive p x := by
  classical
  have range : ∀ z, z = none ∨ te z = .h false ∨ te z = .h true := by decide
  simp [topLabel,pairLive,phi,isT,tn_range,tn_top,te_top,support_count,range,paddedCount,
    paddedEmpty,usedCard,not_and_or]
  simp only [← not_forall]
  tauto

private theorem topLe {k c} (x y : PairLab k c) : pLe (topLabel x) (topLabel y) = true ↔ pairIncl y x := by
  change Rel (.T (a := 1) (padded x.1) x.2) (.T (padded y.1) y.2) ↔ _
  rw [relTT]
  have strip (s t : MSRAux.Lab k) : Inc (padded s) (padded t) ↔ Inc s t := by
    unfold Inc
    rw [Fin.forall_fin_succ]
    simp [padded]
  simp only [strip,pairIncl,incl,bool_decision,Inc]

private def unTop {k c} : El 1 (k+1) c → PairLab k c
  | .mk _ n e => (fun j => readW (n j.succ), fun i => BASEMSAux.readH (e i))

private theorem unTop_top {k c} (x : PairLab k c) : unTop (topLabel x) = x := by
  have r : ∀ s, readW (tn s) = s := by decide
  have t : ∀ s, BASEMSAux.readH (te s) = s := by decide
  simp [unTop,topLabel,phi,padded,r,t]

private theorem top_unTop {k c p} (x : PairLab k c) {w : El 1 (k+1) c} (hw : isT p w = true)
    (le : pLe (topLabel x) w = true) : topLabel (unTop w) = w := by
  obtain ⟨P,N,E⟩ := w
  simp only [isT,Bool.and_eq_true,decide_eq_true_eq] at hw
  have R : ∀ w, w ≠ .z → tn (readW w) = w := by decide
  have T : ∀ w, (w = .top ∨ ∃ s, w = .h s) → te (BASEMSAux.readH w) = w := by decide
  have z := (pLe_mk.mp le).2.1 0
  have eq0 : N 0 = .T := by
    have tab : ∀ w : WO, WO.T.le w = true → w = .T := by decide
    apply tab; simpa [topLabel,phi,padded,tn] using z
  apply BASEMSAux.mkEq
  · exact funext (fun j => (hw.1.1.1.1 j).symm)
  · apply funext
    exact Fin.cases (by simpa [unTop,topLabel,padded,tn] using eq0.symm)
      (fun j => by simpa [unTop,topLabel,padded] using R _ (hw.1.1.1.2 j.succ))
  · exact funext (fun j => T _ (hw.1.2 j))

/-- A lower cut interval is the reversed upper interval of a T-label in
an admissible family with one unused NO coordinate. -/
theorem lowerLabelsSized {k c par} (z : PairLab k c) (hk : k%2=par) (hz : pairLive par z) :
    @CMdim _ (enumOrder _) (@flag _ (enumOrder _) _ (lowerLabels par z) pairComp)
      (((((used z.1).card+1)/2 + (used z.2).card : ℕ) : ℤ)-2) := by
  classical
  let A := famP 1 (k+1) c 0 par false
  let P := coordRange A (some (topLabel z)) none
  let K := coordComplex P
  have adm : Admissible 1 (k+1) 0 par false := by simp [Admissible]; omega
  have zz : HasKind 0 par false (topLabel z) 3 := (topLive ..).mpr hz
  have zA : topLabel z ∈ A := mem_famP_iff.mpr ⟨3,zz⟩
  have cm : F1.IsCM K := admissibleRanges _ _ c _ _ _ adm (some (topLabel z)) none
    (by simpa [coordinateBounds,properBounds] using zA)
  have pu : F1.IsPure K := pureFromCM cm
  let cmp (v w : El 1 (k+1) c) := pLe v w || pLe w v
  have eq : flag P cmp = K := by
    ext C
    rw [mem_flag,@mem_orderComplex _ (coordinateOrder 1 (k+1) c) P C]
    apply and_congr_right
    intro _
    constructor
    · intro ed x hx y hy
      by_cases h : x = y
      · exact Or.inl (show (coordinateOrder ..).le x y from h ▸ (coordinateOrder ..).le_refl x)
      · change pLe x y = true ∨ pLe y x = true
        simpa only [cmp,Bool.or_eq_true] using ed x hx y hy h
    · intro ed x hx y hy _
      change (pLe x y || pLe y x) = true
      have xy : pLe x y = true ∨ pLe y x = true := ed x hx y hy
      simpa only [Bool.or_eq_true] using xy
  have memP {w : El 1 (k+1) c} : w ∈ P ↔ w ∈ A ∧ pLe (topLabel z) w = true ∧ topLabel z ≠ w := by
    simp [P,coordRange,mem_openRange,CMADMAux.Residual.c_lt_iff]
  have member {x : PairLab k c} : x ∈ lowerLabels par z ↔ pairLive par x ∧ pairIncl x z ∧ x ≠ z := by
    simp [lowerLabels]
  have image {w : El 1 (k+1) c} (hw : w ∈ P) :
      unTop w ∈ lowerLabels par z ∧ topLabel (unTop w) = w := by
    obtain ⟨wA,le,ne⟩ := memP.mp hw
    obtain ⟨j,hj⟩ := mem_famP_iff.mp wA
    have tag := kinds_mono adm zz hj le
    have same : j = 3 := Fin.ext (by omega)
    subst j
    have idw := top_unTop z hj le
    refine ⟨member.mpr ⟨(topLive ..).mp (by rwa [idw]),(topLe ..).mp (by rwa [idw]),?_⟩,idw⟩
    exact fun eq => ne ((congrArg topLabel eq.symm).trans idw)
  have grade := (coordinate_range_grade (c := c) adm (lo := some (topLabel z)) (hi := none)
    (by simpa [coordinateBounds,properBounds] using zA)).2
  have kn := (unique_kind adm zA).unique (kindOf_spec zA) zz
  have nn : (noSet (topLabel z)).card = (used z.1).card := by
    simp [noSet,noCoord,topLabel,phi,tn_top,BASEMSAux.support_count,paddedCount,usedCard]
  have ee : peSet 3 (topLabel z) = Finset.univ \ used z.2 := by
    ext i
    change i ∈ Finset.univ.filter (fun j => decide (te (z.2 j) = WE.top)) ↔ _
    simp [te_top,used,Option.isSome_iff_ne_none]
  have er : (peSet 3 (topLabel z)).card = c - (used z.2).card := by
    rw [ee,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  have coord : rankOf 0 par false (topLabel z) = (k+1)/2-((used z.1).card+1)/2+2+
      (c-(used z.2).card) := by
    simp only [rankOf,kn,familyRank,nn,er]
    change 0+_+2+_ = _
    omega
  have kdim : F1.dim K = (((((used z.1).card+1)/2 + (used z.2).card : ℕ) : ℤ)-2) := by
    change F1.dim K = ((1/2+(k+1)/2+c+2 : ℕ) : ℤ) - (rankOf 0 par false (topLabel z) : ℤ)-2 at grade
    rw [coord] at grade
    have := used_le z.1
    have := used_le z.2
    omega
  have chartCM : CMdim (flag P cmp) (((((used z.1).card+1)/2 + (used z.2).card : ℕ) : ℤ)-2) := by
    rw [eq]; exact ⟨pu,cm,kdim⟩
  apply @flag_chart _ (enumOrder _) _ _ _ _ _ P _ cmp topLabel unTop _ _ _ _ _ _ chartCM
  · intro x hx
    obtain ⟨h,i,ne⟩ := member.mp hx
    exact memP.mpr ⟨mem_famP_iff.mpr ⟨3,(topLive ..).mpr h⟩,(topLe ..).mpr i,
      fun e => ne (by simpa only [unTop_top] using congrArg unTop e.symm)⟩
  · exact fun _ hw => (image hw).1
  · exact fun x _ => unTop_top x
  · exact fun _ hw => (image hw).2
  · intro x _ y _ _
    simp only [cmp,pairComp,bool_decision,Bool.or_eq_true,topLe,or_comm]

theorem lowerLabelsCM {k c par} (z : PairLab k c) (hk : k%2=par) (hz : pairLive par z) :
    ∃ d : ℤ, @CMdim _ (enumOrder _) (@flag _ (enumOrder _) _ (lowerLabels par z) pairComp) d :=
  ⟨_,lowerLabelsSized z hk hz⟩

private theorem cutPartLeft {a b c} {x y : MVx a b c} :
    y ∈ cutParts x true ↔ cutOK y ∧ y ≠ x ∧ cutEdge x y = true ∧ lowerCut x y := by
  classical
  simp only [cutParts,Finset.mem_filter,mem_neighbours,cutLabels,Finset.mem_univ,true_and,bool_decision]
  rw [cutEdgeSwap y x]
  tauto

private theorem properF {a b c} (s : MSRAux.Lab a) (u : MSRAux.Lab c) (live : cutOK (MVx.F (b := b) s u))
    (t : MSRAux.Lab a) (v : MSRAux.Lab c) :
    MVx.F t v ∈ cutParts (MVx.F (b := b) s u) true ↔ (t,v) ∈ lowerLabels 1 (s,u) := by
  classical
  rw [cutPartLeft,lowerMem]
  simp only [cutEdge,lowerCut,Bool.or_eq_true,Bool.and_eq_true,
    cutOK,← usedCard,pairIncl,pairLive,ne_eq,Prod.mk.injEq,MVx.F.injEq] at *
  constructor
  · rintro ⟨⟨odd,_⟩,ne,_,inc⟩
    have non := (posUsed t).mp (by omega)
    tauto
  · rintro ⟨⟨odd,_⟩,inc,ne⟩
    have ex (d : MSRAux.Lab a) : Total d ↔ (used d).card = a := totalUsed d
    have su := Finset.card_le_card (usedInc inc.1)
    have uv := Finset.card_le_card (usedInc inc.2)
    have bd := used_le s
    have bv := used_le u
    refine ⟨⟨odd,?_⟩,ne,Or.inr inc,inc⟩
    rintro ⟨tc,bz,vc⟩
    apply live.2 ⟨(totalUsed _).mpr ?_,bz,(totalUsed _).mpr ?_⟩
    · have := (ex t).mp tc; omega
    · have := (totalUsed v).mp vc; omega

private theorem properT {a b c} (s : MSRAux.Lab b) (u : MSRAux.Lab c)
    (t : MSRAux.Lab b) (v : MSRAux.Lab c) :
    MVx.T t v ∈ cutParts (MVx.T (a := a) s u) true ↔ (t,v) ∈ lowerLabels 0 (s,u) := by
  classical
  rw [cutPartLeft,lowerMem]
  simp only [cutEdge,lowerCut,Bool.or_eq_true,Bool.and_eq_true,
    cutOK,← usedCard,pairIncl,pairLive,ne_eq,Prod.mk.injEq,MVx.T.injEq]
  tauto

theorem lowerCutCM {a b c : ℕ} (ha : a%2=1) (hb : b%2=0) (x : MVx a b c) (hx : x ∈ cutLabels a b c) :
    ∃ d : ℤ, CMdim (flag (cutParts x true) cutEdge) d := by
  classical
  have live : cutOK x := (Finset.mem_filter.mp hx).2
  cases x with
  | D => contradiction
  | F s u =>
    have par : (used s).card%2=1 := by simpa only [usedCard] using live.1
    have ok : pairLive 1 (s,u) := ⟨par,fun h => (posUsed s).mp (by omega) h.1⟩
    obtain ⟨d,cm⟩ := lowerLabelsCM (s,u) ha ok
    let f : MVx a b c → PairLab a c
      | .F t v => (t,v)
      | _ => (s,u)
    let g (z : PairLab a c) : MVx a b c := .F z.1 z.2
    have form {y : MVx a b c} (hy : y ∈ cutParts (.F s u) true) :
        f y ∈ lowerLabels 1 (s,u) ∧ g (f y) = y := by
      have l := (cutPartLeft.mp hy).2.2.2
      cases y with
      | F t v => exact ⟨(properF s u live t v).mp hy,rfl⟩
      | T => contradiction
      | D => contradiction
    refine ⟨d,?_⟩
    apply @flag_chart _ _ _ _ (enumOrder _) _ _ _ _ pairComp f g (fun _ h => (form h).1)
      (fun z hz => (properF s u live z.1 z.2).mpr hz) (fun _ h => (form h).2) (fun _ _ => rfl) _ _ cm
    intro v hv w hw _
    conv_lhs => rw [← (form hv).2,← (form hw).2]
    simp only [g,cutEdge,Bool.or_eq_true,Bool.and_eq_true,pairComp,pairIncl]
    exact (bool_decision _ _).symm
  | T s u =>
    have ok : pairLive 0 (s,u) := by simpa only [pairLive,usedCard,cutOK] using live
    obtain ⟨d,cm⟩ := lowerLabelsCM (s,u) hb ok
    let f : MVx a b c → PairLab b c
      | .T t v => (t,v)
      | _ => (s,u)
    let g (z : PairLab b c) : MVx a b c := .T z.1 z.2
    have form {y : MVx a b c} (hy : y ∈ cutParts (.T s u) true) :
        f y ∈ lowerLabels 0 (s,u) ∧ g (f y) = y := by
      have l := (cutPartLeft.mp hy).2.2.2
      cases y with
      | T t v => exact ⟨(properT s u t v).mp hy,rfl⟩
      | F => contradiction
      | D => contradiction
    refine ⟨d,?_⟩
    apply @flag_chart _ _ _ _ (enumOrder _) _ _ _ _ pairComp f g (fun _ h => (form h).1)
      (fun z hz => (properT s u z.1 z.2).mpr hz) (fun _ h => (form h).2) (fun _ _ => rfl) _ _ cm
    intro v hv w hw _
    conv_lhs => rw [← (form hv).2,← (form hw).2]
    simp only [g,cutEdge,Bool.or_eq_true,Bool.and_eq_true,pairComp,pairIncl]
    exact (bool_decision _ _).symm

end LowerIntervals

/-- The local obligations that remain after the bounded intervals have been
identified are the complexes of strict extensions on the unused cycles. -/
theorem positiveCMOfOuter (a b c : ℕ) (ha : a%2=1) (hb : b%2=0)
    (global : VanishesBelow (flag (noFPE a b c) cutEdge) (F1.dim (openCuts a b c)))
    (outer : ∀ x ∈ cutLabels a b c, ∃ d : ℤ, CMdim (flag (cutParts x false) cutEdge) d) :
    F1.IsCM (openCuts a b c) := by
  apply openCMOfParts a b c ha hb global
  intro x hx
  obtain ⟨l,hl⟩ := lowerCutCM ha hb x hx
  obtain ⟨r,hr⟩ := outer x hx
  exact ⟨l,r,hl,hr⟩

section EvenSide

open CMADMAux.Residual

private noncomputable abbrev sideOrd {k c : ℕ} : LinearOrder (PairLab k c) := enumOrder _
attribute [local instance] sideOrd

def blank (k : ℕ) : Lab k := fun _ => none

private theorem usedBlank (k : ℕ) : used (blank k) = ∅ := by simp [used,blank]

private theorem emptyLab {k} {s : Lab k} : used s = ∅ ↔ s = blank k := by
  rw [Finset.eq_empty_iff_forall_notMem]
  simp [used,Option.isSome_iff_ne_none,funext_iff,blank]

private def sideRank {k c} (z : PairLab k c) : ℕ := (used z.1).card/2+(used z.2).card
def sideSize {k c} (W : Finset (Fin k)) (U : Finset (Fin c)) := W.card/2+U.card
private def evenPair {k c} (z : PairLab k c) := (used z.1).card%2=0

private theorem evenLive {k c} {z : PairLab k c} (ev : evenPair z) :
    pairLive 0 z ↔ 0 < sideRank z := by
  have h₁ := posUsed z.1
  have h₂ := posUsed z.2
  simp only [pairLive,sideRank]
  change (used z.1).card%2=0 at ev
  constructor
  · rintro ⟨_,h⟩
    by_contra! bad
    exact h ⟨by by_contra q; have := h₁.mpr q; omega,by by_contra q; have := h₂.mpr q; omega⟩
  · intro h; refine ⟨ev,?_⟩
    rintro ⟨p,q⟩
    by_cases s : 0 < (used z.1).card
    · exact h₁.mp s p
    · exact h₂.mp (by omega) q

private theorem pinRefl {k c} (x : PairLab k c) : pairIncl x x :=
  ⟨decide_eq_true (fun _ => Or.inr rfl),decide_eq_true (fun _ => Or.inr rfl)⟩

private theorem pinTrans {k c} {x y z : PairLab k c} (h : pairIncl x y) (g : pairIncl y z) : pairIncl x z :=
  ⟨inclTrans h.1 g.1,inclTrans h.2 g.2⟩

private theorem pinRank {k c} {x y : PairLab k c} (g : pairIncl x y) : sideRank x ≤ sideRank y := by
  have := Finset.card_le_card (usedInc g.1)
  have := Finset.card_le_card (usedInc g.2)
  dsimp [sideRank]; omega

private theorem pinAntisymm {k c} {x y : PairLab k c} (g : pairIncl x y) (h : pairIncl y x) : x = y :=
  Prod.ext (eqUsedInc g.1 (le_antisymm (Finset.card_le_card (usedInc g.1)) (Finset.card_le_card (usedInc h.1))))
    (eqUsedInc g.2 (le_antisymm (Finset.card_le_card (usedInc g.2)) (Finset.card_le_card (usedInc h.2))))

private theorem pinStrict {k c} {x y : PairLab k c} (a : evenPair x) (b : evenPair y)
    (le : pairIncl x y) (ne : x ≠ y) : sideRank x < sideRank y := by
  apply lt_of_le_of_ne (pinRank le)
  intro eq
  have g := equalRank 0 a b le.1 le.2 0 (by simpa [sideRank] using eq)
  exact ne (Prod.ext g.1 g.2)

private def pairOrder (k c : ℕ) : PartialOrder (PairLab k c) where
  le := pairIncl
  lt := fun x y => pairIncl x y ∧ ¬ pairIncl y x
  le_refl := pinRefl
  le_trans := fun _ _ _ => pinTrans
  le_antisymm := fun _ _ => pinAntisymm

private theorem pairOC {k c} (S : Finset (PairLab k c)) :
    flag S pairComp = @orderComplex _ (pairOrder k c) S := by
  classical
  ext C
  rw [mem_flag,@mem_orderComplex _ (pairOrder k c) S C]
  apply and_congr_right
  intro _
  constructor
  · intro edge x hx y hy
    change pairIncl x y ∨ pairIncl y x
    by_cases eq : x=y
    · exact Or.inl (eq ▸ pinRefl x)
    · exact of_decide_eq_true (edge x hx y hy eq)
  · intro edge x hx y hy _
    change decide _ = true
    exact decide_eq_true (edge x hx y hy)

private theorem pairEdge {k c} (x y : PairLab k c) : pairComp x y = true ↔ pairIncl x y ∨ pairIncl y x :=
  bool_decision _ _

private noncomputable def sideSet {k c} (W : Finset (Fin k)) (U : Finset (Fin c)) (h : ℕ) : Finset (PairLab k c) := by
  classical
  exact Finset.univ.filter fun z => used z.1 ⊆ W ∧ used z.2 ⊆ U ∧ evenPair z ∧ 0 < sideRank z ∧ sideRank z ≤ h

private theorem sideMem {k c h} {W : Finset (Fin k)} {U : Finset (Fin c)} {z : PairLab k c} :
    z ∈ sideSet W U h ↔ used z.1 ⊆ W ∧ used z.2 ⊆ U ∧ evenPair z ∧ 0 < sideRank z ∧ sideRank z ≤ h := by
  classical
  simp [sideSet]

private theorem rankBound {k c} {W : Finset (Fin k)} {U : Finset (Fin c)} {z : PairLab k c}
    (a : used z.1 ⊆ W) (b : used z.2 ⊆ U) : sideRank z ≤ sideSize W U := by
  have := Finset.card_le_card a
  have := Finset.card_le_card b
  dsimp [sideRank,sideSize]; omega

private theorem sideDimUpper {k c} (W : Finset (Fin k)) (U : Finset (Fin c)) (h : ℕ) :
    F1.dim (flag (sideSet W U h) pairComp) ≤ (min h (sideSize W U) : ℕ) - (1 : ℤ) := by
  classical
  have bd (C) (hc : C ∈ flag (sideSet W U h) pairComp) : C.card ≤ min h (sideSize W U) := by
    obtain ⟨sub,ed⟩ := mem_flag.mp hc
    have vc {v} (hv : v ∈ C) := sideMem.mp (sub hv)
    have inj : Set.InjOn (@sideRank k c) (↑C : Set (PairLab k c)) := by
      intro x hx y hy eq
      by_contra ne
      rcases (pairEdge ..).mp (ed x hx y hy ne) with g|g
      · have := pinStrict (vc hx).2.2.1 (vc hy).2.2.1 g ne; omega
      · have := pinStrict (vc hy).2.2.1 (vc hx).2.2.1 g (fun e => ne e.symm); omega
    have ss : C.image sideRank ⊆ Finset.Ioc 0 (min h (sideSize W U)) := by
      rintro _ q
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp q
      obtain ⟨w,u,_,lo,hi⟩ := vc hv
      exact Finset.mem_Ioc.mpr ⟨lo,le_min hi (rankBound w u)⟩
    have := Finset.card_le_card ss
    simpa [Finset.card_image_of_injOn inj] using this
  have := Finset.sup_le bd
  unfold F1.dim
  omega

private def maskSigns {k} (W : Finset (Fin k)) : Signs k := fun i => if i ∈ W then Finset.univ else ∅

private theorem maskPermits {k} (W : Finset (Fin k)) (s : Lab k) :
    permitted (maskSigns W) s ↔ used s ⊆ W := by
  constructor
  · intro h i hi
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hi).2
    by_contra ni
    simpa [maskSigns,ni] using h i b hb
  · intro h i b hb
    have hi := h (show i ∈ used s by simp [used,hb])
    simp [maskSigns,hi]

private theorem sideNoPE {k c} (W : Finset (Fin k)) (h : ℕ) :
    CMdim (flag (sideSet W (∅ : Finset (Fin c)) h) pairComp) ((min h (W.card/2) : ℕ) - (1 : ℤ)) := by
  classical
  have cm := signedRanksCM (maskSigns W) 0 (2*h) (by decide)
  have sup : supportSigns (maskSigns W) = W := by
    ext i
    change i ∈ Finset.univ.filter (fun j => (maskSigns W j).Nonempty) ↔ i ∈ W
    rw [Finset.mem_filter]
    by_cases g : i ∈ W <;> simp [maskSigns,g]
  have val {s : Lab k} {v : Lab c} :
      (s,v) ∈ sideSet W ∅ h ↔ s ∈ signedRanks (maskSigns W) 0 (2*h) ∧ v = blank c := by
    rw [sideMem,memSigned,maskPermits]
    simp only [Finset.subset_empty,emptyLab]
    constructor
    · rintro ⟨sw,rfl,ev,lo,hi⟩
      simp only [evenPair,sideRank,usedBlank,Finset.card_empty,Nat.add_zero] at ev lo hi
      exact ⟨⟨sw,by omega,ev,by omega⟩,rfl⟩
    · rintro ⟨⟨sw,lo,ev,hi⟩,rfl⟩
      simp only [evenPair,sideRank,usedBlank,Finset.card_empty,Nat.add_zero]
      exact ⟨sw,trivial,ev,by omega,by omega⟩
  have edge (s t : Lab k) : pairComp (s,blank c) (t,blank c) = true ↔ labComp s t = true := by
    rw [pairEdge]
    have bb : incl (blank c) (blank c) = true := zeroIncl _
    simp only [labComp,pairIncl,bb,Bool.or_eq_true,and_true]
  have sr : signDim (maskSigns W) 0 (2*h) = ((min h (W.card/2) : ℕ) - (1 : ℤ)) := by
    simp only [signDim,sup]; omega
  rw [← sr]
  apply @flag_chart _ _ _ _ (enumOrder _) _ _ _ _ _ Prod.fst (fun s => (s,blank c)) _ _ _ _ _ _ cm
  · intro ⟨s,v⟩ hv; exact (val.mp hv).1
  · intro s hs; exact val.mpr ⟨hs,rfl⟩
  · intro ⟨s,v⟩ hv; simp [(val.mp hv).2]
  · intros; rfl
  · intro ⟨s,v⟩ hs ⟨t,u⟩ ht _; simpa only [(val.mp hs).2,(val.mp ht).2] using edge s t

private theorem flagCover {V : Type} [LinearOrder V] [Fintype V]
    (S L R B : Finset V) (E : V → V → Bool) (cover : S = L ∪ R) (inter : B = L ∩ R)
    (apart : ∀ x ∈ L, x ∉ R → ∀ y ∈ R, y ∉ L → E x y ≠ true) :
    flag S E = flag L E ∪ flag R E ∧ flag L E ∩ flag R E = flag B E := by
  classical
  have un : flag S E = flag L E ∪ flag R E := by
    ext C
    simp only [mem_flag,Finset.mem_union]
    constructor
    · rintro ⟨sub,edge⟩
      by_cases ls : C ⊆ L
      · exact Or.inl ⟨ls,edge⟩
      · obtain ⟨y,hy,yL⟩ := Finset.not_subset.mp ls
        have yR : y ∈ R := (Finset.mem_union.mp (cover ▸ sub hy)).resolve_left yL
        refine Or.inr ⟨?_,edge⟩
        intro x hx
        by_contra xR
        have xL := (Finset.mem_union.mp (cover ▸ sub hx)).resolve_right xR
        exact apart _ xL xR _ yR yL (edge x hx y hy (fun eq => xR (eq ▸ yR)))
    · rintro (⟨sub,edge⟩ | ⟨sub,edge⟩)
      · exact ⟨cover ▸ sub.trans Finset.subset_union_left,edge⟩
      · exact ⟨cover ▸ sub.trans Finset.subset_union_right,edge⟩
  have meet : flag L E ∩ flag R E = flag B E := by
    ext C
    simp only [Finset.mem_inter,mem_flag,inter,Finset.subset_inter_iff]
    tauto
  exact ⟨un,meet⟩

private theorem cmBelow {V : Type} [LinearOrder V] {K : Finset (Finset V)} {d : ℤ} (cm : CMdim K d) :
    VanishesBelow K d := by
  rw [← cm.2.2]
  exact CMADMAux.lower_from_cm cm.2.1

def changed {k} (s : Lab k) (j : Fin k) (v : Option Bool) : Lab k :=
  Function.update s j v

private theorem changedAt {k} (s : Lab k) (j : Fin k) (v : Option Bool) :
    changed s j v j = v := Function.update_self ..
private theorem changedOff {k} (s : Lab k) {i j : Fin k} (ne : i ≠ j) (v : Option Bool) :
    changed s j v i = s i := Function.update_of_ne ne ..
private theorem changedId {k} (s : Lab k) (j : Fin k) (v : Option Bool) (he : s j = v) :
    changed s j v = s := by
  funext i; by_cases eq : i=j
  · subst i; rw [changedAt,he]
  · exact changedOff _ eq _
private theorem usedAt {k} (s : Lab k) (i : Fin k) : i ∈ used s ↔ s i ≠ none := by
  simp [used,Option.isSome_iff_ne_none]

private theorem closedHalf {k c} (W : Finset (Fin k)) (U : Finset (Fin c)) (j : Fin c) (hj : j ∈ U) (b : Bool)
    (i : ℤ) : Subsingleton (F1.homology (flag ((sideSet W U (sideSize W U)).filter
      (fun z => z.2 j = none ∨ z.2 j = some b)) pairComp) i) := by
  classical
  let S := (sideSet W U (sideSize W U)).filter (fun z => z.2 j = none ∨ z.2 j = some b)
  let f (z : PairLab k c) : PairLab k c := (z.1,changed z.2 j (some b))
  let p : PairLab k c := f (blank _,blank _)
  have elem {z : PairLab k c} : z ∈ S ↔ used z.1 ⊆ W ∧ used z.2 ⊆ U ∧ evenPair z ∧ 0 < sideRank z ∧
      (z.2 j = none ∨ z.2 j = some b) := by
    simp only [S,Finset.mem_filter,sideMem]
    constructor
    · rintro ⟨⟨w,u,e,l,_⟩,ok⟩; exact ⟨w,u,e,l,ok⟩
    · rintro ⟨w,u,e,l,ok⟩; exact ⟨⟨w,u,e,l,rankBound w u⟩,ok⟩
  have fit (z : PairLab k c) (hz : used z.2 ⊆ U) : used (f z).2 ⊆ U := by
    intro t ht; by_cases eq : t=j
    · exact eq ▸ hj
    · exact hz ((usedAt ..).mpr (by simpa only [usedAt,f,changedOff _ eq] using ht))
  have pos (z : PairLab k c) : 0 < sideRank (f z) := by
    have mem : j ∈ used (f z).2 := (usedAt ..).mpr (by simp [f,changedAt])
    have := Finset.card_pos.mpr ⟨_,mem⟩
    dsimp only [sideRank]; omega
  rw [pairOC]
  apply @homology_of_closure _ (pairOrder k c) _ (enumOrder _) S f p
  · intro z hz
    obtain ⟨w,u,e,_,_⟩ := elem.mp hz
    exact elem.mpr ⟨w,fit z u,e,pos z,Or.inr (changedAt ..)⟩
  · intro z hz
    refine ⟨(pinRefl z).1,decide_eq_true fun t => ?_⟩
    by_cases eq : t=j
    · subst t; simpa only [f,changedAt] using (elem.mp hz).2.2.2.2
    · exact Or.inr (changedOff _ eq _).symm
  · intro z _; exact Prod.ext rfl (changedId _ _ _ (changedAt ..))
  · intro x _ y _ h
    change pairIncl x y at h
    refine ⟨h.1,decide_eq_true fun t => ?_⟩
    by_cases eq : t=j
    · subst t; simp [f,changedAt]
    · simpa only [f,changedOff _ eq] using of_decide_eq_true h.2 t
  · apply elem.mpr
    refine ⟨by simp [p,f,usedBlank],fit _ (by simp [usedBlank]),by simp [p,f,evenPair,usedBlank],
      pos _,Or.inr (changedAt ..)⟩
  · exact Prod.ext rfl (changedId _ _ _ (changedAt ..))
  · intro x _ eq
    have v : changed x.2 j (some b) = x.2 := congrArg Prod.snd eq
    refine ⟨zeroIncl _,decide_eq_true fun t => ?_⟩
    by_cases e : t=j
    · subst t; exact Or.inr ((changedAt ..).trans (by rw [← v,changedAt]))
    · exact Or.inl (changedOff _ e _)

private theorem sideClosedGlobal {k c} (W : Finset (Fin k)) (U : Finset (Fin c)) :
    VanishesBelow (flag (sideSet W U (sideSize W U)) pairComp) ((sideSize W U : ℤ)-1) := by
  classical
  letI : DecidableEq (PairLab k c) := (sideOrd (k := k) (c := c)).toDecidableEq
  induction U using Finset.induction_on with
  | empty => simpa [sideSize] using cmBelow (sideNoPE (c := c) W (W.card/2))
  | @insert j U hj ih =>
    let A := sideSet W (insert j U) (sideSize W (insert j U))
    let B (v : Bool) := A.filter fun z => z.2 j = none ∨ z.2 j = some v
    let D := sideSet W U (sideSize W U)
    have part (z v) : z ∈ B v ↔ z ∈ A ∧ (z.2 j = none ∨ z.2 j = some v) := Finset.mem_filter
    have cover : A = B true ∪ B false := by
      ext z; simp only [Finset.mem_union,part]
      cases e : z.2 j with | none => simp | some v => cases v <;> simp
    have memb (z : PairLab k c) : z ∈ D ↔ z ∈ A ∧ z.2 j = none := by
      simp only [D,A,sideMem]
      constructor
      · rintro ⟨w,u,e,lo,_⟩
        have us := u.trans (Finset.subset_insert j U)
        exact ⟨⟨w,us,e,lo,rankBound w us⟩,by by_contra hn; exact hj (u ((usedAt ..).mpr hn))⟩
      · rintro ⟨⟨w,u,e,lo,_⟩,zj⟩
        have us : used z.2 ⊆ U := by
          intro t ht; exact (Finset.mem_insert.mp (u ht)).resolve_left
            (fun he => (usedAt ..).mp ht (he ▸ zj))
        exact ⟨w,us,e,lo,rankBound w us⟩
    have inter : D = B true ∩ B false := by
      ext z; simp only [Finset.mem_inter,memb,part]
      cases e : z.2 j with | none => simp | some v => cases v <;> simp
    have apart : ∀ x ∈ B true, x ∉ B false → ∀ y ∈ B false, y ∉ B true → pairComp x y ≠ true := by
      intro x hx nx y hy ny edge
      have he : x.2 j = some true := (part .. |>.mp hx).2.resolve_left (fun e => nx ((part ..).mpr ⟨(part .. |>.mp hx).1,Or.inl e⟩))
      have ge : y.2 j = some false := (part .. |>.mp hy).2.resolve_left (fun e => ny ((part ..).mpr ⟨(part .. |>.mp hy).1,Or.inl e⟩))
      rcases (pairEdge ..).mp edge with h|h <;> have := of_decide_eq_true h.2 j <;> simp [he,ge] at this
    obtain ⟨un,meet⟩ := @flagCover _ (enumOrder (PairLab k c)) _ A (B true) (B false) D pairComp cover inter apart
    intro i hi
    change Subsingleton (F1.homology (flag A pairComp) i)
    rw [un]
    apply homology_union_zero (flag_complex ..) (flag_complex ..) i
      (closedHalf W _ _ (Finset.mem_insert_self ..) true i) (closedHalf W _ _ (Finset.mem_insert_self ..) false i)
    rw [meet]
    apply ih
    simp [sideSize,Finset.card_insert_of_notMem hj] at hi ⊢
    omega

private def plusLab {k} (s t : Lab k) : Lab k := fun i => if s i = none then t i else s i
private def restLab {k} (s t : Lab k) : Lab k := fun i => if s i = none then t i else none

private theorem usedPlus {k} (s t : Lab k) : used (plusLab s t) = used s ∪ used t := by
  ext i; by_cases e : s i=none <;> simp [usedAt,plusLab,e]
private theorem usedRest {k} (s t : Lab k) : used (restLab s t) = used t \ used s := by
  ext i; by_cases e : s i=none <;> simp [usedAt,restLab,e]

private theorem basePlus {k} (s t : Lab k) : incl s (plusLab s t) = true := by
  apply decide_eq_true; intro i; by_cases e : s i=none <;> simp [plusLab,e]
private theorem plusRest {k} {s t : Lab k} (h : incl s t = true) : plusLab s (restLab s t) = t := by
  funext i; by_cases e : s i=none
  · simp [plusLab,restLab,e]
  · simpa [plusLab,e] using (of_decide_eq_true h i).resolve_left e
private theorem restPlus {k} {s t : Lab k} (h : Disjoint (used s) (used t)) : restLab s (plusLab s t) = t := by
  funext i; by_cases e : s i=none
  · simp [plusLab,restLab,e]
  · have g : t i=none := by
      by_contra q; exact Finset.disjoint_left.mp h ((usedAt ..).mpr e) ((usedAt ..).mpr q)
    simp [restLab,e,g]

private theorem incRest {k} (s : Lab k) {x y : Lab k} (g : incl x y = true) :
    incl (restLab s x) (restLab s y) = true := by
  apply decide_eq_true; intro i; by_cases e : s i=none <;> simp [restLab,e,of_decide_eq_true g i]
private theorem incPlus {k} (s : Lab k) {x y : Lab k} (g : incl x y = true) :
    incl (plusLab s x) (plusLab s y) = true := by
  apply decide_eq_true; intro i; by_cases e : s i=none <;> simp [plusLab,e,of_decide_eq_true g i]

private def pPlus {k c} (x y : PairLab k c) : PairLab k c := (plusLab x.1 y.1,plusLab x.2 y.2)
private def pRest {k c} (x y : PairLab k c) : PairLab k c := (restLab x.1 y.1,restLab x.2 y.2)

private theorem pInclPlus {k c} (x y : PairLab k c) : pairIncl x (pPlus x y) := ⟨basePlus ..,basePlus ..⟩
private theorem pPlusRest {k c} {x y : PairLab k c} (h : pairIncl x y) : pPlus x (pRest x y) = y :=
  Prod.ext (plusRest h.1) (plusRest h.2)
private theorem pRestPlus {k c} {x y : PairLab k c}
    (hs : Disjoint (used x.1) (used y.1)) (hu : Disjoint (used x.2) (used y.2)) : pRest x (pPlus x y) = y :=
  Prod.ext (restPlus hs) (restPlus hu)
private theorem pPlusMono {k c} (x : PairLab k c) {y z} (h : pairIncl y z) : pairIncl (pPlus x y) (pPlus x z) :=
  ⟨incPlus _ h.1,incPlus _ h.2⟩
private theorem pRestMono {k c} (x : PairLab k c) {y z} (h : pairIncl y z) : pairIncl (pRest x y) (pRest x z) :=
  ⟨incRest _ h.1,incRest _ h.2⟩

private theorem restRank {k c} {x y : PairLab k c} (ex : evenPair x) (ey : evenPair y) (le : pairIncl x y) :
    evenPair (pRest x y) ∧ sideRank (pRest x y) + sideRank x = sideRank y := by
  have a := Finset.card_le_card (usedInc le.1)
  have b := Finset.card_le_card (usedInc le.2)
  simp only [pRest,evenPair,sideRank,usedRest,Finset.card_sdiff_of_subset (usedInc le.1),
    Finset.card_sdiff_of_subset (usedInc le.2)] at *
  omega

private theorem sdiffDisj {α} [DecidableEq α] {A S R : Finset α} (g : R ⊆ A \ S) : Disjoint S R :=
  Finset.disjoint_left.mpr (fun _ hs hr => (Finset.mem_sdiff.mp (g hr)).2 hs)

private theorem plusRank {k c} {x y : PairLab k c} (ex : evenPair x) (ey : evenPair y)
    (ds : Disjoint (used x.1) (used y.1)) (du : Disjoint (used x.2) (used y.2)) :
    evenPair (pPlus x y) ∧ sideRank (pPlus x y) = sideRank x + sideRank y := by
  simp only [evenPair,sideRank,pPlus,usedPlus,Finset.card_union_of_disjoint ds,Finset.card_union_of_disjoint du] at *
  omega

private theorem addFree {α} [DecidableEq α] {A S R : Finset α} (s : S ⊆ A) (r : R ⊆ A \ S) : S ∪ R ⊆ A :=
  Finset.union_subset s (r.trans Finset.sdiff_subset)

private theorem aboveParts {k c h} {W : Finset (Fin k)} {U : Finset (Fin c)}
    {x : PairLab k c} (hx : x ∈ sideSet W U h) (y : PairLab k c) :
    (y ∈ sideSet W U h ∧ pairIncl x y ∧ x ≠ y) ↔
      pRest x y ∈ sideSet (W \ used x.1) (U \ used x.2) (h-sideRank x) ∧ pPlus x (pRest x y) = y := by
  obtain ⟨w,u,ex,lo,hi⟩ := sideMem.mp hx
  constructor
  · rintro ⟨hy,le,ne⟩
    obtain ⟨wy,uy,ey,_,hy⟩ := sideMem.mp hy
    have ⟨er,eq⟩ := restRank ex ey le
    have lt := pinStrict ex ey le ne
    refine ⟨sideMem.mpr ⟨?_,?_,er,by omega,by omega⟩,pPlusRest le⟩
    · simpa only [pRest,usedRest] using Finset.sdiff_subset_sdiff_left (used x.1) wy
    · simpa only [pRest,usedRest] using Finset.sdiff_subset_sdiff_left (used x.2) uy
  · rintro ⟨mem,eq⟩
    obtain ⟨wr,ur,er,pr,hr⟩ := sideMem.mp mem
    have ⟨ey,ry⟩ := plusRank ex er (sdiffDisj wr) (sdiffDisj ur)
    rw [eq] at ey ry
    refine ⟨sideMem.mpr ⟨?_,?_,ey,by omega,by omega⟩,by rw [← eq]; exact pInclPlus ..,?_⟩
    · conv_lhs => rw [← eq]
      simpa only [pPlus,usedPlus] using addFree w wr
    · conv_lhs => rw [← eq]
      simpa only [pPlus,usedPlus] using addFree u ur
    · intro e
      have same := congrArg sideRank e
      omega

private theorem aboveAdd {k c h} {W : Finset (Fin k)} {U : Finset (Fin c)} {x y : PairLab k c}
    (hx : x ∈ sideSet W U h) (hy : y ∈ sideSet (W \ used x.1) (U \ used x.2) (h-sideRank x)) :
    (pPlus x y ∈ sideSet W U h ∧ pairIncl x (pPlus x y) ∧ x ≠ pPlus x y) ∧ pRest x (pPlus x y) = y := by
  have d := sideMem.mp hy
  have eq := pRestPlus (sdiffDisj d.1) (sdiffDisj d.2.1)
  exact ⟨(aboveParts hx _).mpr ⟨by rw [eq]; exact hy,by rw [eq]⟩,eq⟩

private theorem fullLower {k c h} {W : Finset (Fin k)} {U : Finset (Fin c)} {x y : PairLab k c}
    (hx : x ∈ sideSet W U h) :
    (y ∈ sideSet W U h ∧ pairIncl y x ∧ y ≠ x) ↔ y ∈ lowerLabels 0 x := by
  obtain ⟨w,u,_,_,hi⟩ := sideMem.mp hx
  rw [lowerMem]
  constructor
  · rintro ⟨hy,le,ne⟩
    obtain ⟨_,_,e,p,_⟩ := sideMem.mp hy
    exact ⟨(evenLive e).mpr p,le,ne⟩
  · rintro ⟨l,le,ne⟩
    exact ⟨sideMem.mpr ⟨(usedInc le.1).trans w,(usedInc le.2).trans u,l.1,(evenLive l.1).mp l,(pinRank le).trans hi⟩,le,ne⟩

private theorem lowerEven {k c} (hk : k%2=0) {x : PairLab k c} (e : evenPair x) (p : 0<sideRank x) :
    CMdim (flag (lowerLabels 0 x) pairComp) ((sideRank x : ℤ)-2) := by
  have l := lowerLabelsSized x hk ((evenLive e).mpr p)
  have ar : ((used x.1).card+1)/2 = (used x.1).card/2 := by dsimp [evenPair] at e; omega
  simpa only [ar,sideRank] using l

private theorem sideLink {k c h} {W : Finset (Fin k)} {U : Finset (Fin c)} {x : PairLab k c}
    (hk : k%2=0) (hx : x ∈ sideSet W U h) {d : ℤ}
    (upper : CMdim (flag (sideSet (W \ used x.1) (U \ used x.2) (h-sideRank x)) pairComp) d) :
    F1.IsCM (F1.link (flag (sideSet W U h) pairComp) {x}) := by
  classical
  let S := neighbours (sideSet W U h) pairComp x
  let P (y : PairLab k c) := pairIncl y x
  have sp {y} : y ∈ S ↔ y ∈ sideSet W U h ∧ y ≠ x ∧ (pairIncl x y ∨ pairIncl y x) := by
    simp only [S,mem_neighbours,pairEdge]; tauto
  have inner : S.filter P = lowerLabels 0 x := by
    ext y; rw [← fullLower hx,Finset.mem_filter,sp]; dsimp [P]; tauto
  have outside {y} : y ∈ S.filter (fun y => ¬ P y) ↔ y ∈ sideSet W U h ∧ pairIncl x y ∧ x ≠ y := by
    simp only [Finset.mem_filter,sp,P]
    constructor
    · rintro ⟨⟨hy,ne,ed⟩,out⟩; exact ⟨hy,ed.resolve_right out,ne.symm⟩
    · rintro ⟨hy,ed,ne⟩; exact ⟨⟨hy,ne.symm,Or.inl ed⟩,fun h => ne (pinAntisymm ed h)⟩
  have up : CMdim (flag (S.filter (fun y => ¬P y)) pairComp) d := by
    apply flag_chart (pRest x) (pPlus x) _ _ _ _ _ upper
    · intro y hy; exact ((aboveParts hx y).mp (outside.mp hy)).1
    · intro y hy; exact outside.mpr (aboveAdd hx hy).1
    · intro y hy; exact ((aboveParts hx y).mp (outside.mp hy)).2
    · intro y hy; exact (aboveAdd hx hy).2
    · intro y hy z hz _
      rw [pairEdge,pairEdge]
      have iy := ((aboveParts hx y).mp (outside.mp hy)).2
      have iz := ((aboveParts hx z).mp (outside.mp hz)).2
      constructor
      · exact Or.imp (pRestMono x) (pRestMono x)
      · intro g; simpa only [iy,iz] using g.imp (pPlusMono x) (pPlusMono x)
  have live := sideMem.mp hx
  have low : CMdim (flag (S.filter P) pairComp) ((sideRank x : ℤ)-2) := by
    rw [inner]; exact lowerEven hk live.2.2.1 live.2.2.2.1
  have cross : ∀ y ∈ S, P y → ∀ z ∈ S, ¬ P z → pairComp y z = true ∧ pairComp z y = true := by
    intro y _ yl z hz zn
    have yz := pinTrans yl ((sp.mp hz).2.2.resolve_right zn)
    exact ⟨(pairEdge ..).mpr (Or.inl yz),(pairEdge ..).mpr (Or.inr yz)⟩
  rw [flag_link _ hx]
  exact (flag_split P cross low up).2.1

private def subsetLab {k} (W : Finset (Fin k)) : Lab k := fun i => if i ∈ W then some false else none
private theorem usedSubset {k} (W : Finset (Fin k)) : used (subsetLab W) = W := by
  ext i; by_cases e : i ∈ W <;> simp [usedAt,subsetLab,e]

private theorem sideDim {k c} (hk : k%2=0) (W : Finset (Fin k)) (U : Finset (Fin c)) (h : ℕ) :
    F1.dim (flag (sideSet W U h) pairComp) = (min h (sideSize W U) : ℕ) - (1 : ℤ) := by
  classical
  let m := min h (sideSize W U)
  apply le_antisymm (sideDimUpper ..)
  by_cases pos : 0 < m
  · let w := min (W.card/2) m
    have ws : 2*w≤W.card := by dsimp [w]; omega
    have us : m-w≤U.card := by dsimp [w,m,sideSize]; omega
    obtain ⟨A,subA,cA⟩ := Finset.exists_subset_card_eq ws
    obtain ⟨B,subB,cB⟩ := Finset.exists_subset_card_eq us
    let x : PairLab k c := (subsetLab A,subsetLab B)
    have e : evenPair x := by simp [x,evenPair,usedSubset,cA]
    have rx : sideRank x = m := by simp [x,sideRank,usedSubset,cA,cB,w]
    have hx : x ∈ sideSet W U h := sideMem.mpr ⟨by simpa only [x,usedSubset] using subA,
      by simpa only [x,usedSubset] using subB,e,rx ▸ pos,rx ▸ min_le_left ..⟩
    have l := lowerEven hk e (rx ▸ pos)
    obtain ⟨C,hC,_,sz⟩ := CMADMAux.sized_of_CMdim l ∅ (flag_complex ..).1
    obtain ⟨sub,ed⟩ := mem_flag.mp hC
    have vc {v} (hv : v ∈ C) := (fullLower hx).mpr (sub hv)
    have n : x ∉ C := fun h => (vc h).2.2 rfl
    have ins : insert x C ∈ flag (sideSet W U h) pairComp := by
      refine mem_flag.mpr ⟨Finset.insert_subset hx (fun y hy => (vc hy).1),?_⟩
      intro y hy z hz ne
      rcases Finset.mem_insert.mp hy with rfl|hy
      · have h' := (Finset.mem_insert.mp hz).resolve_left ne.symm
        exact (pairEdge ..).mpr (Or.inr (vc h').2.1)
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact (pairEdge ..).mpr (Or.inl (vc hy).2.1)
      exact ed y hy z hz ne
    have bd := Finset.le_sup (f := Finset.card) ins
    rw [Finset.card_insert_of_notMem n] at bd
    change (C.card : ℤ)-1=(sideRank x : ℤ)-2 at sz
    rw [rx] at sz
    change (m : ℤ)-1 ≤ _
    unfold F1.dim
    omega
  · change (m : ℤ)-1 ≤ _
    unfold F1.dim
    omega

private theorem sideCMOfGlobal {k c} (hk : k%2=0)
    (global : ∀ (W : Finset (Fin k)) (U : Finset (Fin c)) (h : ℕ),
      VanishesBelow (flag (sideSet W U h) pairComp) ((min h (sideSize W U) : ℕ)-(1 : ℤ)))
    (W : Finset (Fin k)) (U : Finset (Fin c)) (h : ℕ) :
    CMdim (flag (sideSet W U h) pairComp) ((min h (sideSize W U) : ℕ)-(1 : ℤ)) := by
  have dim := sideDim hk W U h
  have cm : F1.IsCM (flag (sideSet W U h) pairComp) := by
    apply cm_of_vertex_links (flag_complex ..) (dim ▸ global W U h)
    intro x sing
    have hx := (mem_flag.mp sing).1 (Finset.mem_singleton_self _)
    exact sideLink hk hx (sideCMOfGlobal hk global (W \ used x.1) (U \ used x.2) (h-sideRank x))
  exact ⟨pureFromCM cm,cm,dim⟩
termination_by h
decreasing_by
  have p := (sideMem.mp hx).2.2.2.1
  have q := (sideMem.mp hx).2.2.2.2
  omega

private theorem deleteLower {V : Type} [LinearOrder V] [Fintype V] (T : Finset V) (E : V → V → Bool)
    (v : V) (abs : v ∉ T) (d : ℤ)
    (ambient : VanishesBelow (flag (insert v T) E) d)
    (lk : VanishesBelow (flag (neighbours (insert v T) E v) E) d) :
    VanishesBelow (flag T E) d := by
  classical
  let K := flag (insert v T) E
  let B := flag T E
  let A := closedStar K v
  let L := F1.link K {v}
  have ck : F1.IsComplex K := flag_complex ..
  have cv : {v} ∈ K := mem_flag.mpr (by simp)
  have ca : F1.IsComplex A := star_complex ck cv
  have cb : F1.IsComplex B := flag_complex ..
  have cl : F1.IsComplex L := link_complex ck cv
  have bk : B ⊆ K := fun C hc => mem_flag.mpr ⟨(mem_flag.mp hc).1.trans (Finset.subset_insert ..),(mem_flag.mp hc).2⟩
  have la : L ⊆ A := by
    intro C hc; obtain ⟨g,_,u⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨g,by simpa only [Finset.union_singleton] using u⟩
  have exc : K \ B = A \ L := by
    ext C
    have memB : C ∈ B ↔ C ∈ K ∧ v ∉ C := by
      constructor
      · intro hc; exact ⟨bk hc,fun hv => abs ((mem_flag.mp hc).1 hv)⟩
      · rintro ⟨hc,hv⟩
        exact mem_flag.mpr ⟨fun y hy => (Finset.mem_insert.mp ((mem_flag.mp hc).1 hy)).resolve_left
          (fun eq => hv (eq ▸ hy)),(mem_flag.mp hc).2⟩
    rw [Finset.mem_sdiff,Finset.mem_sdiff,memB]
    simp only [A,L,closedStar,F1.link,Finset.mem_filter,Finset.disjoint_singleton_right,Finset.union_singleton]
    by_cases hv : v ∈ C <;> simp [hv,Finset.insert_eq_of_mem]
  have zero (i : ℤ) : Subsingleton (F1.homology A i) :=
    F10.Glueing.cone_acyclic _ ca v (star_add ck ca.1) (fun _ => star_add ck) i
  intro i hi
  let maps := F6.LesMaps.lesMapFacts_of (V := V) F6.RelChain.bdBd F6.RelChain.sesFacts
  have e := F6.LesExact.exactRel_of F6.RelChain.bdBd F6.RelChain.sesFacts maps L A cl ca la (i+1)
  have vL : Subsingleton (F1.homology L (i+1-1)) := by
    simp only [L,K,flag_link E (Finset.mem_insert_self v T),add_sub_cancel_right]
    exact lk i hi
  letI := zero (i+1)
  letI := vL
  have rel := CMADMAux.middle_zero (F10.relProjHom A L (i+1)) (F10.connHom A L (i+1) (i+1-1)) e
  have vr : Subsingleton (F10.relHomology K B (i+1)) := by
    change Subsingleton (F1.homology (K \ B) (i+1))
    rw [exc]; exact rel
  letI := vr
  letI := ambient i hi
  apply CMADMAux.middle_zero (F10.connHom K B (i+1) i) (F10.inclHom B K i)
  exact F6.LesExact.exactBase_of F6.RelChain.bdBd F6.RelChain.sesFacts maps B K cb ck bk i

private theorem sideStepDown {k c} (hk : k%2=0) (W : Finset (Fin k)) (U : Finset (Fin c)) (m : ℕ)
    (high : VanishesBelow (flag (sideSet W U (m+1)) pairComp) ((min (m+1) (sideSize W U) : ℕ)-(1 : ℤ))) :
    VanishesBelow (flag (sideSet W U m) pairComp) ((min m (sideSize W U) : ℕ)-(1 : ℤ)) := by
  classical
  letI : DecidableEq (PairLab k c) := (sideOrd (k := k) (c := c)).toDecidableEq
  let T := sideSet W U m
  let H := sideSet W U (m+1)
  let d : ℤ := (min m (sideSize W U) : ℕ)-(1 : ℤ)
  have th : T ⊆ H := by
    intro x hx
    obtain ⟨w,u,e,p,h⟩ := sideMem.mp hx
    exact sideMem.mpr ⟨w,u,e,p,by omega⟩
  have peel (J : Finset (PairLab k c)) (sub : J ⊆ H \ T) (big : VanishesBelow (flag (T ∪ J) pairComp) d) :
      VanishesBelow (flag T pairComp) d := by
    induction J using Finset.induction_on with
    | empty => simpa only [Finset.union_empty] using big
    | @insert v J nv ih =>
      have ⟨vh,vt⟩ := Finset.mem_sdiff.mp (sub (Finset.mem_insert_self ..))
      have ⟨vw,vu,ve,vp,vi⟩ := sideMem.mp vh
      have r : sideRank v = m+1 := by
        by_contra! bad; exact vt (sideMem.mpr ⟨vw,vu,ve,vp,by omega⟩)
      have js : J ⊆ H \ T := (Finset.subset_insert ..).trans sub
      apply ih js
      have abs : v ∉ T ∪ J := by simp [vt,nv]
      apply deleteLower (T ∪ J) pairComp v abs d
      · simpa only [Finset.union_insert] using big
      have nEq : neighbours (insert v (T ∪ J)) pairComp v = lowerLabels 0 v := by
        ext y
        rw [mem_neighbours,← fullLower vh,pairEdge,pairEdge]
        constructor
        · rintro ⟨mem,ne,ed,_⟩
          have yh : y ∈ H := by
            rcases Finset.mem_insert.mp mem with rfl|mem
            · exact vh
            rcases Finset.mem_union.mp mem with mem|mem
            · exact th mem
            · exact (Finset.mem_sdiff.mp (js mem)).1
          refine ⟨yh,ed.resolve_left (fun g => ?_),ne⟩
          have l := pinStrict ve (sideMem.mp yh).2.2.1 g ne.symm
          have u := (sideMem.mp yh).2.2.2.2
          omega
        · rintro ⟨yh,le,ne⟩
          obtain ⟨w,u,ey,p,_⟩ := sideMem.mp yh
          have l := pinStrict ey ve le ne
          have yt : y ∈ T := sideMem.mpr ⟨w,u,ey,p,by omega⟩
          exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ yt),ne,Or.inr le,Or.inl le⟩
      rw [nEq]
      intro i hi
      apply cmBelow (lowerEven hk ve vp) i
      dsimp [d] at hi; omega
  apply peel (H \ T) Finset.Subset.rfl
  have eq : T ∪ (H \ T) = H := by ext x; simp only [Finset.mem_union,Finset.mem_sdiff]; exact ⟨by tauto,by tauto⟩
  rw [eq]
  intro i hi
  apply high i
  dsimp [d] at hi; omega

private theorem sideGlobal {k c} (hk : k%2=0) (W : Finset (Fin k)) (U : Finset (Fin c)) (h : ℕ) :
    VanishesBelow (flag (sideSet W U h) pairComp) ((min h (sideSize W U) : ℕ)-(1 : ℤ)) := by
  by_cases big : sideSize W U ≤ h
  · have eq : sideSet W U h = sideSet W U (sideSize W U) := by
      ext x; rw [sideMem,sideMem]
      constructor
      · rintro ⟨w,u,e,p,_⟩; exact ⟨w,u,e,p,rankBound w u⟩
      · rintro ⟨w,u,e,p,l⟩; exact ⟨w,u,e,p,l.trans big⟩
    rw [eq,min_eq_right big]
    exact sideClosedGlobal W U
  · exact sideStepDown hk W U h (sideGlobal hk W U (h+1))
termination_by sideSize W U-h

theorem evenSideCM {k c} (hk : k%2=0) (W : Finset (Fin k)) (U : Finset (Fin c)) (h : ℕ) :
    CMdim (flag (sideSet W U h) pairComp) ((min h (sideSize W U) : ℕ)-(1 : ℤ)) :=
  sideCMOfGlobal hk (sideGlobal hk) W U h

end EvenSide

section ReducedBase

open CMADMAux.Residual
attribute [local instance] sideOrd

private def fTag {a b c} : MVx a b c → Prop
  | .F .. => True
  | _ => False

private noncomputable def reducedRect (a b c f h : ℕ) : Finset (MVx a b c) := by
  classical
  exact Finset.univ.filter fun x => match x with
    | .F s u => s ∈ signedRanks (allSigns a) 1 f ∧ u = blank c
    | .T t v => (t,v) ∈ sideSet Finset.univ Finset.univ h
    | .D .. => False

private theorem rrF {a b c f h} (s u) : MVx.F s u ∈ reducedRect a b c f h ↔
    s ∈ signedRanks (allSigns a) 1 f ∧ u = blank c := by simp [reducedRect]
private theorem rrT {a b c f h} (s u) : MVx.T s u ∈ reducedRect a b c f h ↔
    (s,u) ∈ sideSet Finset.univ Finset.univ h := by simp [reducedRect]
private theorem rrD {a b c f h s u t v} : MVx.D s u t v ∉ reducedRect a b c f h := by simp [reducedRect]
private theorem rrT' {a b c f h} (t v) : MVx.T t v ∈ reducedRect a b c f h ↔
    pairLive 0 (t,v) ∧ sideRank (t,v) ≤ h := by
  rw [rrT,sideMem]
  simp only [Finset.subset_univ,true_and]
  constructor
  · rintro ⟨e,pos,g⟩; exact ⟨(evenLive e).mpr pos,g⟩
  · rintro ⟨l,g⟩; exact ⟨l.1,(evenLive l.1).mp l,g⟩

private theorem blankMix {a b c} (s : Lab a) (t : Lab b) (v : Lab c) :
    mixedOK s t (blank c) v ↔ ¬(Total s ∧ Total t ∧ Total v) := by
  simp [mixedOK,disj,blank,JointTotal,Total]

private theorem rectFactors (a b c f h : ℕ) (hb : b%2=0) (miss : f<a ∨ h<b/2+c)
    (side : CMdim (flag (sideSet (Finset.univ : Finset (Fin b)) (Finset.univ : Finset (Fin c)) h) pairComp)
      ((min h (b/2+c) : ℕ) - (1 : ℤ))) :
    CMdim (flag (reducedRect a b c f h) cutEdge)
      (((((min a f+1)/2 : ℕ) : ℤ)) + ((min h (b/2+c) : ℕ) : ℤ) - 1) := by
  classical
  let S := reducedRect a b c f h
  let readF : MVx a b c → Lab a
    | .F s _ => s
    | _ => blank a
  let readT : MVx a b c → PairLab b c
    | .T t v => (t,v)
    | _ => (blank b,blank c)
  have fShape {x : MVx a b c} (hx : x ∈ S.filter fTag) :
      ∃ s ∈ signedRanks (allSigns a) 1 f, x = .F s (blank c) := by
    obtain ⟨hv,ff⟩ := Finset.mem_filter.mp hx
    cases x with
    | F s u => obtain ⟨hs,rfl⟩ := (rrF ..).mp hv; exact ⟨s,hs,rfl⟩
    | T => contradiction
    | D => contradiction
  have tShape {x : MVx a b c} (hx : x ∈ S.filter (fun x => ¬ fTag x)) :
      ∃ z ∈ sideSet (Finset.univ : Finset (Fin b)) (Finset.univ : Finset (Fin c)) h, x = .T z.1 z.2 := by
    obtain ⟨hv,ff⟩ := Finset.mem_filter.mp hx
    cases x with
    | F => exact (ff trivial).elim
    | T t v => exact ⟨(t,v),(rrT ..).mp hv,rfl⟩
    | D => exact (rrD hv).elim
  have odd := signedRanksCM (allSigns a) 1 f (by decide)
  have left : CMdim (flag (S.filter fTag) cutEdge) (signDim (allSigns a) 1 f) := by
    apply @flag_chart _ _ _ _ (enumOrder _) _ _ _ _ _ readF (fun s => .F s (blank c)) _ _ _ _ _ _ odd
    · intro x hx; obtain ⟨s,hs,rfl⟩ := fShape hx; exact hs
    · intro s hs; exact Finset.mem_filter.mpr ⟨(rrF ..).mpr ⟨hs,rfl⟩,trivial⟩
    · intro x hx; obtain ⟨s,_,rfl⟩ := fShape hx; rfl
    · intros; rfl
    · intro x hx y hy _; obtain ⟨s,_,rfl⟩ := fShape hx; obtain ⟨t,_,rfl⟩ := fShape hy
      have bb : incl (blank c) (blank c) = true := zeroIncl _
      simp only [readF,cutEdge,labComp,bb,Bool.and_true]
  have right : CMdim (flag (S.filter (fun x => ¬ fTag x)) cutEdge) ((min h (b/2+c) : ℕ) - (1 : ℤ)) := by
    apply @flag_chart _ _ _ _ (enumOrder _) _ _ _ _ _ readT (fun z => .T z.1 z.2) _ _ _ _ _ _ side
    · intro x hx; obtain ⟨z,hs,rfl⟩ := tShape hx; exact hs
    · intro s hs; exact Finset.mem_filter.mpr ⟨(rrT ..).mpr hs,id⟩
    · intro x hx; obtain ⟨z,_,rfl⟩ := tShape hx; rfl
    · intros; rfl
    · intro x hx y hy _; obtain ⟨z,_,rfl⟩ := tShape hx; obtain ⟨w,_,rfl⟩ := tShape hy
      rw [pairEdge]; simp only [readT,cutEdge,Bool.or_eq_true,Bool.and_eq_true,pairIncl]
  have cross : ∀ x ∈ S, fTag x → ∀ y ∈ S, ¬ fTag y → cutEdge x y = true ∧ cutEdge y x = true := by
    intro x hx fx y hy fy
    obtain ⟨s,hs,rfl⟩ := fShape (Finset.mem_filter.mpr ⟨hx,fx⟩)
    obtain ⟨⟨t,v⟩,hz,rfl⟩ := tShape (Finset.mem_filter.mpr ⟨hy,fy⟩)
    have ok : mixedOK s t (blank c) v := by
      apply (blankMix ..).mpr
      rintro ⟨sa,tb,vc⟩
      have sf := (fullRanks ..).mp hs
      have bh := (sideMem.mp hz).2.2.2.2
      rw [totalUsed] at sa tb vc
      simp only [sideRank,tb,vc] at bh
      omega
    exact ⟨decide_eq_true ok,decide_eq_true ok⟩
  have cm := flag_split fTag cross left right
  simp [signDim,supportSigns,allSigns] at cm
  convert cm using 1 <;> omega

private theorem rectBase {a b c : ℕ} (hc : 0<c) :
    noFPE a b c = reducedRect a b c a (b/2+c) := by
  classical
  ext x
  simp only [noFPE,cutLabels,Finset.mem_filter,Finset.mem_univ,true_and]
  cases x with
  | F s u =>
    rw [rrF,fullRanks]
    have le := used_le s
    have nt : ¬ Total (blank c) := by
      intro h; exact Bool.noConfusion (h ⟨0,hc⟩)
    simp only [cutOK,← usedCard,bare,funext_iff,blank] at *
    constructor
    · rintro ⟨⟨p,_⟩,u0⟩; exact ⟨⟨by omega,p,le⟩,u0⟩
    · rintro ⟨⟨_,p,_⟩,u0⟩
      exact ⟨⟨p,fun h => by have hi := h.2.2 ⟨0,hc⟩; simp [u0] at hi⟩,u0⟩
  | T t v =>
    rw [rrT']
    have bd : sideRank (t,v) ≤ b/2+c := by
      have := used_le t; have := used_le v; dsimp [sideRank]; omega
    simp [cutOK,bare,pairLive,usedCard,bd]
  | D => exact iff_of_false (fun h => h.1) rrD

theorem noFPEOfEvenSide {a b c : ℕ} (ha : a%2=1) (hb : b%2=0) (hc : 0<c)
    (side : ∀ h, CMdim (flag (sideSet (Finset.univ : Finset (Fin b)) (Finset.univ : Finset (Fin c)) h) pairComp)
      ((min h (b/2+c) : ℕ) - (1 : ℤ))) :
    VanishesBelow (flag (noFPE a b c) cutEdge) (F1.dim (openCuts a b c)) := by
  classical
  letI : DecidableEq (MVx a b c) := (inferInstance : LinearOrder (MVx a b c)).toDecidableEq
  rw [rectBase hc,openCutsDim a b c ha hb]
  let H := b/2+c
  let L := reducedRect a b c (a-1) H
  let R := reducedRect a b c a (H-1)
  let B := reducedRect a b c (a-1) (H-1)
  have cover : reducedRect a b c a H = L ∪ R := by
    ext x; cases x with
    | F s u => simp only [L,R,Finset.mem_union,rrF,fullRanks]; have := Nat.sub_le a 1; grind
    | T s u => simp only [L,R,Finset.mem_union,rrT']; have := Nat.sub_le H 1; grind
    | D => simp [L,R,reducedRect]
  have inter : B = L ∩ R := by
    ext x; cases x with
    | F => simp only [B,L,R,Finset.mem_inter,rrF,fullRanks]; have := Nat.sub_le a 1; grind
    | T => simp only [B,L,R,Finset.mem_inter,rrT']; have := Nat.sub_le H 1; grind
    | D => simp [B,L,R,reducedRect]
  have apart : ∀ x ∈ L, x ∉ R → ∀ y ∈ R, y ∉ L → cutEdge x y ≠ true := by
    intro x hx nx y hy ny ed
    cases x with
    | D => exact rrD hx
    | F s u => simp only [L,R,rrF,fullRanks] at hx nx; exact nx ⟨⟨hx.1.1,hx.1.2.1,hx.1.2.2.trans (Nat.sub_le ..)⟩,hx.2⟩
    | T t v =>
      cases y with
      | D => exact rrD hy
      | T => simp only [L,R,rrT'] at hy ny; exact ny ⟨hy.1,hy.2.trans (Nat.sub_le ..)⟩
      | F s u =>
        obtain ⟨_,rfl⟩ := (rrF ..).mp hy
        have bad := (blankMix ..).mp (of_decide_eq_true ed)
        simp only [L,R,rrF,rrT',fullRanks,sideRank,H] at hx nx hy ny
        have h₁ := used_le s; have h₂ := used_le t; have h₃ := used_le v
        have ev := hx.1.1
        change (used t).card % 2 = 0 at ev
        have closeF : ¬(used s).card ≤ a-1 := fun le => ny ⟨⟨hy.1.1,hy.1.2.1,le⟩,hy.2⟩
        have closeT : ¬ (used t).card/2+(used v).card ≤ b/2+c-1 := fun le => nx ⟨hx.1,le⟩
        apply bad
        simp only [totalUsed]
        exact ⟨by omega,by omega,by omega⟩
  have l := rectFactors a b c (a-1) H hb (Or.inl (by omega)) (side H)
  have r := rectFactors a b c a (H-1) hb (Or.inr (by dsimp [H]; omega)) (side (H-1))
  have m := rectFactors a b c (a-1) (H-1) hb (Or.inl (by omega)) (side (H-1))
  apply cmBelow
  apply binaryGlue _ L R B _ cover inter apart (t := _)
  · dsimp [L,H] at *; convert l using 1 <;> omega
  · dsimp [R,H] at *; convert r using 1 <;> omega
  · exact m
  · dsimp [H]; omega

theorem noFPEGlobal {a b c : ℕ} (ha : a%2=1) (hb : b%2=0) (hc : 0<c) :
    VanishesBelow (flag (noFPE a b c) cutEdge) (F1.dim (openCuts a b c)) := by
  apply noFPEOfEvenSide ha hb hc
  intro h
  simpa [sideSize] using evenSideCM (c := c) hb Finset.univ Finset.univ h

end ReducedBase

section SupportCharts

attribute [local instance] sideOrd

private noncomputable def indexSet {k} (W : Finset (Fin k)) : Fin W.card ≃ ↥W :=
  ((Fintype.equivFin (↥W)).trans (finCongr (Fintype.card_coe W))).symm

private noncomputable def readSet {k} (W : Finset (Fin k)) (s : Lab k) : Lab W.card :=
  fun j => s (indexSet W j).val

private noncomputable def putSet {k} (W : Finset (Fin k)) (t : Lab W.card) : Lab k :=
  fun i => if h : i∈W then t ((indexSet W).symm ⟨i,h⟩) else none

private theorem readPut {k} (W : Finset (Fin k)) (t : Lab W.card) : readSet W (putSet W t) = t := by
  funext j; simp [readSet,putSet,(indexSet W j).property]
private theorem putRead {k} (W : Finset (Fin k)) {s : Lab k} (g : used s ⊆ W) : putSet W (readSet W s) = s := by
  funext i; by_cases h : i∈W
  · simp [putSet,readSet,h]
  · have e : s i = none := by by_contra ne; exact h (g ((usedAt ..).mpr ne))
    simp [putSet,h,e]

private theorem memPut {k} (W : Finset (Fin k)) (t : Lab W.card) : used (putSet W t) ⊆ W := by
  intro i hi; by_contra q; exact (usedAt ..).mp hi (by simp [putSet,q])

private theorem putCard {k} (W : Finset (Fin k)) (t : Lab W.card) : (used (putSet W t)).card = (used t).card := by
  let f := (indexSet W).toEmbedding.trans (Function.Embedding.subtype (· ∈ W))
  have eq : used (putSet W t) = (used t).map f := by
    ext i
    constructor
    · intro h
      have mem := memPut W t h
      refine Finset.mem_map.mpr ⟨(indexSet W).symm ⟨i,mem⟩,?_,?_⟩
      · simpa only [usedAt,putSet,dif_pos mem] using h
      · simp [f]
    · intro h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp h
      simpa [f,usedAt,putSet,(indexSet W j).property] using hj
  rw [eq,Finset.card_map]

private theorem putIncl {k} (W : Finset (Fin k)) (s t : Lab W.card) :
    incl (putSet W s) (putSet W t) = true ↔ incl s t = true := by
  constructor
  · intro h; apply decide_eq_true; intro j
    simpa [putSet,(indexSet W j).property] using of_decide_eq_true h (indexSet W j).val
  · intro h; apply decide_eq_true; intro i
    by_cases m : i ∈ W
    · simpa [putSet,m] using of_decide_eq_true h ((indexSet W).symm ⟨i,m⟩)
    · simp [putSet,m]

private theorem putDisj {k} (W : Finset (Fin k)) (s t : Lab W.card) :
    disj (putSet W s) (putSet W t) = true ↔ disj s t = true := by
  constructor
  · intro h; apply decide_eq_true; intro j
    simpa [putSet,(indexSet W j).property] using of_decide_eq_true h (indexSet W j).val
  · intro h; apply decide_eq_true; intro i
    by_cases m : i ∈ W
    · simpa [putSet,m] using of_decide_eq_true h ((indexSet W).symm ⟨i,m⟩)
    · simp [putSet,m]

private theorem evenMasked {k c} (W : Finset (Fin k)) (U : Finset (Fin c)) (hw : W.card%2=0) (h : ℕ) :
    CMdim (flag (sideSet W U h) pairComp) ((min h (sideSize W U) : ℕ)-(1 : ℤ)) := by
  classical
  let R (z : PairLab k c) : PairLab W.card c := (readSet W z.1,z.2)
  let G (z : PairLab W.card c) : PairLab k c := (putSet W z.1,z.2)
  have back (z : PairLab W.card c) : G z ∈ sideSet W U h ↔ z ∈ sideSet Finset.univ U h := by
    simp only [sideMem,G,Finset.subset_univ,memPut,true_and,sideRank,evenPair,putCard]
  have idG (z) (hz : z ∈ sideSet W U h) : G (R z) = z := Prod.ext (putRead W (sideMem.mp hz).1) rfl
  have cm := evenSideCM hw (Finset.univ : Finset (Fin W.card)) U h
  simp only [sideSize,Finset.card_univ,Fintype.card_fin] at cm ⊢
  apply flag_chart R G _ (fun z hz => (back z).mpr hz) idG (fun z _ => Prod.ext (readPut ..) rfl) _ cm
  · intro z hz; exact (back _).mp (by rwa [idG z hz])
  · intro x hx y hy _
    conv_lhs => rw [← idG x hx,← idG y hy]
    simp only [pairEdge,pairIncl,G,putIncl]

end SupportCharts

section EvenEven

attribute [local instance] sideOrd

private noncomputable def eeSet {a b c} (W : Finset (Fin a)) (V : Finset (Fin b))
    (U J : Finset (Fin c)) (f h : ℕ) : Finset (MVx a b c) := by
  classical
  exact Finset.univ.filter fun x => match x with
    | .F s u => (s,u) ∈ sideSet W U f
    | .T t v => (t,v) ∈ sideSet V J h
    | .D .. => False

private theorem eeF {a b c W V U J f h} (s u) :
    MVx.F s u ∈ @eeSet a b c W V U J f h ↔ (s,u) ∈ sideSet W U f := by simp [eeSet]
private theorem eeT {a b c W V U J f h} (s u) :
    MVx.T s u ∈ @eeSet a b c W V U J f h ↔ (s,u) ∈ sideSet V J h := by simp [eeSet]
private theorem eeD {a b c W V U J f h s t u v} : MVx.D s t u v ∉ @eeSet a b c W V U J f h := by simp [eeSet]

private noncomputable def eeEdge {a b c} (m : ℕ) (x y : MVx a b c) : Bool := by
  classical
  exact match x,y with
  | .F s u,.F t v | .T s u,.T t v => pairComp (s,u) (t,v)
  | .F s u,.T t v | .T t v,.F s u => decide (disj u v = true ∧ sideRank (s,u)+sideRank (t,v)≤m)
  | _,_ => false

private theorem disjUsed {k} (x y : Lab k) : disj x y = true ↔ Disjoint (used x) (used y) := by
  classical
  simp only [disj,bool_decision,Finset.disjoint_left,usedAt]
  constructor
  · intro h i hx hy; exact (h i).elim hx hy
  · intro h i; by_cases m : x i=none; exact Or.inl m
    exact Or.inr (by by_contra n; exact h m n)

private theorem eeRectCM {a b c} (W : Finset (Fin a)) (V : Finset (Fin b)) (U J : Finset (Fin c))
    (hw : W.card%2=0) (hv : V.card%2=0) (dis : Disjoint U J) (f h m : ℕ)
    (bound : min f (sideSize W U)+min h (sideSize V J)≤m) :
    CMdim (flag (eeSet W V U J f h) (eeEdge m))
      (((min f (sideSize W U)+min h (sideSize V J) : ℕ) : ℤ)-1) := by
  classical
  let S := eeSet W V U J f h
  let readF : MVx a b c → PairLab a c
    | .F s u => (s,u)
    | _ => (blank a,blank c)
  let readT : MVx a b c → PairLab b c
    | .T s u => (s,u)
    | _ => (blank b,blank c)
  have left {x : MVx a b c} (hx : x ∈ S.filter fTag) : ∃ z ∈ sideSet W U f, x = .F z.1 z.2 := by
    obtain ⟨mem,tag⟩ := Finset.mem_filter.mp hx
    cases x with
    | F s u => exact ⟨(s,u),(eeF ..).mp mem,rfl⟩
    | T => contradiction
    | D => contradiction
  have right {x : MVx a b c} (hx : x ∈ S.filter (fun z => ¬ fTag z)) : ∃ z ∈ sideSet V J h, x = .T z.1 z.2 := by
    obtain ⟨mem,tag⟩ := Finset.mem_filter.mp hx
    cases x with
    | F => exact (tag trivial).elim
    | T s u => exact ⟨(s,u),(eeT ..).mp mem,rfl⟩
    | D => exact (eeD mem).elim
  have l : CMdim (flag (S.filter fTag) (eeEdge m)) ((min f (sideSize W U) : ℕ)-(1 : ℤ)) := by
    apply flag_chart readF (fun z => .F z.1 z.2) _ _ _ _ _ (evenMasked W U hw f)
    · intro x hx; obtain ⟨z,hz,rfl⟩ := left hx; exact hz
    · intro z hz; exact Finset.mem_filter.mpr ⟨(eeF ..).mpr hz,trivial⟩
    · intro x hx; obtain ⟨z,_,rfl⟩ := left hx; rfl
    · intros; rfl
    · intro x hx y hy _; obtain ⟨z,_,rfl⟩ := left hx; obtain ⟨w,_,rfl⟩ := left hy; rfl
  have r : CMdim (flag (S.filter (fun z => ¬ fTag z)) (eeEdge m)) ((min h (sideSize V J) : ℕ)-(1 : ℤ)) := by
    apply flag_chart readT (fun z => .T z.1 z.2) _ _ _ _ _ (evenMasked V J hv h)
    · intro x hx; obtain ⟨z,hz,rfl⟩ := right hx; exact hz
    · intro z hz; exact Finset.mem_filter.mpr ⟨(eeT ..).mpr hz,id⟩
    · intro x hx; obtain ⟨z,_,rfl⟩ := right hx; rfl
    · intros; rfl
    · intro x hx y hy _; obtain ⟨z,_,rfl⟩ := right hx; obtain ⟨w,_,rfl⟩ := right hy; rfl
  have cross : ∀ x ∈ S, fTag x → ∀ y ∈ S, ¬ fTag y → eeEdge m x y = true ∧ eeEdge m y x = true := by
    intro x hx fx y hy fy
    obtain ⟨z,mem,rfl⟩ := left (Finset.mem_filter.mpr ⟨hx,fx⟩)
    obtain ⟨q,mem',rfl⟩ := right (Finset.mem_filter.mpr ⟨hy,fy⟩)
    obtain ⟨zw,zu,_,_,zr⟩ := sideMem.mp mem
    obtain ⟨qv,qj,_,_,qr⟩ := sideMem.mp mem'
    have size := Nat.add_le_add (le_min zr (rankBound zw zu)) (le_min qr (rankBound qv qj))
    have ok := And.intro ((disjUsed ..).mpr (dis.mono zu qj)) (size.trans bound)
    exact ⟨decide_eq_true ok,decide_eq_true ok⟩
  have cm := flag_split fTag cross l r
  convert cm using 1 <;> omega

private def eeSize {a b c} (W : Finset (Fin a)) (V : Finset (Fin b)) (U J : Finset (Fin c)) :=
  W.card/2 + V.card/2 + (U ∪ J).card

private theorem sideMono {k c h h'} {W : Finset (Fin k)} {U : Finset (Fin c)} (le : h≤h') :
    sideSet W U h ⊆ sideSet W U h' := by
  intro z hz; obtain ⟨w,u,e,p,hi⟩ := sideMem.mp hz; exact sideMem.mpr ⟨w,u,e,p,hi.trans le⟩
private theorem sideFullAt {k c} (W : Finset (Fin k)) (U : Finset (Fin c)) {m} (g : sideSize W U≤m) :
    sideSet W U m = sideSet W U (sideSize W U) := by
  apply Finset.Subset.antisymm _ (sideMono g)
  intro z hz; obtain ⟨w,u,e,p,_⟩ := sideMem.mp hz; exact sideMem.mpr ⟨w,u,e,p,rankBound w u⟩
private theorem sideAtTop {k c h} {W : Finset (Fin k)} {U : Finset (Fin c)} {z : PairLab k c}
    (p : z ∈ sideSet W U h) (n : z ∉ sideSet W U (h-1)) : sideRank z=h := by
  obtain ⟨w,u,e,lo,hi⟩ := sideMem.mp p
  have b : ¬ sideRank z≤h-1 := fun le => n (sideMem.mpr ⟨w,u,e,lo,le⟩)
  omega

private theorem eeIndependent {a b c} (W : Finset (Fin a)) (V : Finset (Fin b)) (U J : Finset (Fin c))
    (hw : W.card%2=0) (hv : V.card%2=0) (dis : Disjoint U J) (m : ℕ) (hm : eeSize W V U J ≤ m+1) :
    CMdim (flag (eeSet W V U J m m) (eeEdge m)) ((min m (eeSize W V U J) : ℕ)-(1 : ℤ)) := by
  classical
  letI : DecidableEq (MVx a b c) := (inferInstance : LinearOrder (MVx a b c)).toDecidableEq
  let F := sideSize W U
  let T := sideSize V J
  have D : eeSize W V U J = F+T := by simp [eeSize,F,T,sideSize,Finset.card_union_of_disjoint dis]; omega
  rw [D] at hm ⊢
  by_cases direct : min m F + min m T ≤ m
  · have cm := eeRectCM W V U J hw hv dis m m m direct
    change CMdim _ (((min m F + min m T : ℕ) : ℤ)-1) at cm
    convert cm using 1 <;> omega
  have fpos : 0<F := by omega
  have tpos : 0<T := by omega
  have high : F+T=m+1 := by omega
  let L := eeSet W V U J (F-1) T
  let R := eeSet W V U J F (T-1)
  let B := eeSet W V U J (F-1) (T-1)
  have fFull : sideSet W U m = sideSet W U F := sideFullAt W U (show F≤m by omega)
  have tFull : sideSet V J m = sideSet V J T := sideFullAt V J (show T≤m by omega)
  have fm : sideSet W U (F-1) ⊆ sideSet W U F := sideMono (Nat.sub_le ..)
  have tm : sideSet V J (T-1) ⊆ sideSet V J T := sideMono (Nat.sub_le ..)
  have cover : eeSet W V U J m m = L ∪ R := by
    ext x; cases x with
    | F s u =>
      simp only [L,R,Finset.mem_union,eeF,fFull]
      exact ⟨Or.inr,fun g => g.elim (fun h => fm h) id⟩
    | T s u =>
      simp only [L,R,Finset.mem_union,eeT,tFull]
      exact ⟨Or.inl,fun g => g.elim id (fun h => tm h)⟩
    | D => simp [L,R,eeSet]
  have meet : B=L∩R := by
    ext x; cases x with
    | F => simp only [B,L,R,Finset.mem_inter,eeF]; exact ⟨fun g => ⟨g,fm g⟩,And.left⟩
    | T => simp only [B,L,R,Finset.mem_inter,eeT]; exact ⟨fun g => ⟨tm g,g⟩,And.right⟩
    | D => simp [B,L,R,eeSet]
  have apart : ∀ x ∈ L, x ∉ R → ∀ y ∈ R, y ∉ L → eeEdge m x y ≠ true := by
    intro x hx nx y hy ny he
    cases x with
    | D => exact eeD hx
    | F => exact nx ((eeF ..).mpr (fm ((eeF ..).mp hx)))
    | T s u =>
      cases y with
      | D => exact eeD hy
      | T => exact ny ((eeT ..).mpr (tm ((eeT ..).mp hy)))
      | F p q =>
        have g : disj q u = true ∧ sideRank (p,q)+sideRank (s,u)≤m := of_decide_eq_true he
        simp only [L,R,eeF,eeT] at hx nx hy ny
        have xf := sideAtTop hy ny
        have yt := sideAtTop hx nx
        omega
  have l := eeRectCM W V U J hw hv dis (F-1) T m (by change min (F-1) F + min T T ≤ m; omega)
  have r := eeRectCM W V U J hw hv dis F (T-1) m (by change min F F + min (T-1) T ≤ m; omega)
  have b := eeRectCM W V U J hw hv dis (F-1) (T-1) m (by change min (F-1) F + min (T-1) T ≤ m; omega)
  change CMdim (flag L (eeEdge m)) (((min (F-1) F+min T T : ℕ) : ℤ)-1) at l
  change CMdim (flag R (eeEdge m)) (((min F F+min (T-1) T : ℕ) : ℤ)-1) at r
  change CMdim (flag B (eeEdge m)) (((min (F-1) F+min (T-1) T : ℕ) : ℤ)-1) at b
  apply binaryGlue _ L R B _ cover meet apart (t := _)
  · convert l using 1 <;> omega
  · convert r using 1 <;> omega
  · exact b
  · omega

private theorem maskErase {α} [DecidableEq α] (S W : Finset α) (j : α) :
    S ⊆ W.erase j ↔ S ⊆ W ∧ j ∉ S := by
  constructor
  · intro h; exact ⟨h.trans (Finset.erase_subset ..),fun q => Finset.notMem_erase _ _ (h q)⟩
  · rintro ⟨h,n⟩ x hx; exact Finset.mem_erase.mpr ⟨fun e => n (e ▸ hx),h hx⟩

private theorem sideEraseMem {k c h} {W : Finset (Fin k)} {U : Finset (Fin c)} {z : PairLab k c} (j : Fin c) :
    z ∈ sideSet W (U.erase j) h ↔ z ∈ sideSet W U h ∧ j ∉ used z.2 := by
  rw [sideMem,sideMem,maskErase]; tauto

private theorem eePeelGlue {a b c} (W : Finset (Fin a)) (V : Finset (Fin b)) (U J : Finset (Fin c))
    (m : ℕ) (j : Fin c) {d e : ℤ}
    (l : CMdim (flag (eeSet W V (U.erase j) J m m) (eeEdge m)) d)
    (r : CMdim (flag (eeSet W V U (J.erase j) m m) (eeEdge m)) d)
    (both : CMdim (flag (eeSet W V (U.erase j) (J.erase j) m m) (eeEdge m)) e) (ge : d-1≤e) :
    CMdim (flag (eeSet W V U J m m) (eeEdge m)) d := by
  classical
  letI : DecidableEq (MVx a b c) := (inferInstance : LinearOrder (MVx a b c)).toDecidableEq
  let L := eeSet W V (U.erase j) J m m
  let R := eeSet W V U (J.erase j) m m
  let B := eeSet W V (U.erase j) (J.erase j) m m
  have cover : eeSet W V U J m m = L ∪ R := by
    ext x; cases x with
    | F => simp only [L,R,eeF,Finset.mem_union,sideEraseMem]; tauto
    | T => simp only [L,R,eeT,Finset.mem_union,sideEraseMem]; tauto
    | D => simp [L,R,eeSet]
  have meet : B = L ∩ R := by
    ext x; cases x with
    | F => simp only [B,L,R,eeF,Finset.mem_inter,sideEraseMem]; tauto
    | T => simp only [B,L,R,eeT,Finset.mem_inter,sideEraseMem]; tauto
    | D => simp [B,L,R,eeSet]
  have apart : ∀ x ∈ L, x ∉ R → ∀ y ∈ R, y ∉ L → eeEdge m x y ≠ true := by
    intro x hx nx y hy ny he
    cases x with
    | D => exact eeD hx
    | F => exact nx ((eeF ..).mpr ((sideEraseMem j).mp ((eeF ..).mp hx)).1)
    | T s u =>
      cases y with
      | D => exact eeD hy
      | T => exact ny ((eeT ..).mpr ((sideEraseMem j).mp ((eeT ..).mp hy)).1)
      | F p q =>
        have bad : disj q u = true ∧ sideRank (p,q)+sideRank (s,u) ≤ m := of_decide_eq_true he
        simp only [L,R,eeF,eeT,sideEraseMem] at hx nx hy ny
        exact Finset.disjoint_left.mp ((disjUsed ..).mp bad.1) (show j ∈ used q by tauto) (show j ∈ used u by tauto)
  exact binaryGlue _ L R B (eeEdge m) cover meet apart l r both ge

theorem evenEvenCM {a b c} (W : Finset (Fin a)) (V : Finset (Fin b)) (U J : Finset (Fin c))
    (hw : W.card%2=0) (hv : V.card%2=0) (m : ℕ) (hm : eeSize W V U J≤m+1) :
    CMdim (flag (eeSet W V U J m m) (eeEdge m)) ((min m (eeSize W V U J) : ℕ)-(1 : ℤ)) := by
  classical
  letI : DecidableEq (MVx a b c) := (inferInstance : LinearOrder (MVx a b c)).toDecidableEq
  by_cases dis : Disjoint U J
  · exact eeIndependent W V U J hw hv dis m hm
  obtain ⟨j,ju,jv⟩ := Finset.not_disjoint_iff.mp dis
  have leq : U.erase j ∪ J = U ∪ J := by ext x; by_cases e : x=j <;> simp [e,jv]
  have req : U ∪ J.erase j = U ∪ J := by ext x; by_cases e : x=j <;> simp [e,ju]
  have beq : U.erase j ∪ J.erase j = (U ∪ J).erase j := by ext x; simp; tauto
  have lD : eeSize W V (U.erase j) J = eeSize W V U J := by simp only [eeSize,leq]
  have rD : eeSize W V U (J.erase j) = eeSize W V U J := by simp only [eeSize,req]
  have bD : eeSize W V (U.erase j) (J.erase j)+1 = eeSize W V U J := by
    have p := Finset.card_pos.mpr (show (U∪J).Nonempty from ⟨j,Finset.mem_union_left _ ju⟩)
    simp [eeSize,beq,Finset.card_erase_of_mem (Finset.mem_union_left J ju)]; omega
  have l := evenEvenCM W V (U.erase j) J hw hv m (lD ▸ hm)
  have r := evenEvenCM W V U (J.erase j) hw hv m (rD ▸ hm)
  have b := evenEvenCM W V (U.erase j) (J.erase j) hw hv m (by omega)
  apply eePeelGlue W V U J m j (e := _)
  · rwa [lD] at l
  · rwa [rD] at r
  · exact b
  · omega
termination_by U.card+J.card
decreasing_by all_goals first | have := Finset.card_erase_lt_of_mem ju; have := Finset.card_erase_lt_of_mem jv; omega

end EvenEven

section OuterCharts

attribute [local instance] sideOrd

private def oddPair {k c} (z : PairLab k c) := (used z.1).card%2=1
private def oddRank {k c} (z : PairLab k c) := ((used z.1).card+1)/2+(used z.2).card
private def totalRank (a b c : ℕ) := (a+1)/2+b/2+c

private theorem validOdd {a b c} (ha : a%2=1) (hb : b%2=0) (s : Lab a) (u : Lab c) :
    cutOK (MVx.F (b := b) s u) ↔ oddPair (s,u) ∧ oddRank (s,u)<totalRank a b c := by
  have x := used_le s; have y := used_le u
  simp only [cutOK,oddPair,oddRank,totalRank,totalUsed,← usedCard]
  omega
private theorem validEven {a b c} (t : Lab b) (v : Lab c) :
    cutOK (MVx.T (a := a) t v) ↔ evenPair (t,v) ∧ 0<sideRank (t,v) := by
  simp only [cutOK,← usedCard]
  change pairLive 0 (t,v) ↔ _
  constructor
  · intro l; exact ⟨l.1,(evenLive l.1).mp l⟩
  · rintro ⟨e,p⟩; exact (evenLive e).mpr p

private theorem oddMixed {a b c} (ha : a%2=1) (hb : b%2=0) (s : Lab a) (u : Lab c) (t : Lab b) (v : Lab c)
    (o : oddPair (s,u)) (e : evenPair (t,v)) :
    mixedOK s t u v ↔ disj u v = true ∧ oddRank (s,u)+sideRank (t,v)<totalRank a b c := by
  unfold mixedOK
  apply and_congr_right; intro dis
  obtain ⟨le,eq⟩ := splitSize dis
  have x := used_le s; have y := used_le t
  rw [← eq,totalUsed,totalUsed]
  dsimp [oddPair,evenPair,oddRank,sideRank,totalRank] at *
  omega

private theorem validFPair {a b c} (ha : a%2=1) (hb : b%2=0) (x : PairLab a c) :
    cutOK (MVx.F (b := b) x.1 x.2) ↔ oddPair x ∧ oddRank x<totalRank a b c := validOdd ha hb x.1 x.2
private theorem validTPair {a b c} (x : PairLab b c) :
    cutOK (MVx.T (a := a) x.1 x.2) ↔ evenPair x ∧ 0<sideRank x := validEven x.1 x.2
private theorem mixPair {a b c} (ha : a%2=1) (hb : b%2=0) (x : PairLab a c) (y : PairLab b c)
    (o : oddPair x) (e : evenPair y) :
    mixedOK x.1 y.1 x.2 y.2 ↔ disj x.2 y.2=true ∧ oddRank x+sideRank y<totalRank a b c :=
  oddMixed ha hb x.1 x.2 y.1 y.2 o e

private theorem oddRest {k c} {x y : PairLab k c} (ex : oddPair x) (ey : oddPair y) (le : pairIncl x y) :
    evenPair (pRest x y) ∧ sideRank (pRest x y) + oddRank x = oddRank y := by
  have a := Finset.card_le_card (usedInc le.1)
  have b := Finset.card_le_card (usedInc le.2)
  simp only [pRest,evenPair,oddPair,sideRank,oddRank,usedRest,Finset.card_sdiff_of_subset (usedInc le.1),
    Finset.card_sdiff_of_subset (usedInc le.2)] at *
  omega
private theorem oddPlus {k c} {x y : PairLab k c} (ex : oddPair x) (ey : evenPair y)
    (ds : Disjoint (used x.1) (used y.1)) (du : Disjoint (used x.2) (used y.2)) :
    oddPair (pPlus x y) ∧ oddRank (pPlus x y) = oddRank x + sideRank y := by
  simp only [evenPair,oddPair,sideRank,oddRank,pPlus,usedPlus,Finset.card_union_of_disjoint ds,Finset.card_union_of_disjoint du] at *
  omega

private theorem restPos {k c} {x y : PairLab k c} (ep : evenPair (pRest x y)) (le : pairIncl x y) :
    0<sideRank (pRest x y) ↔ x ≠ y := by
  rw [← evenLive ep]
  constructor
  · rintro ⟨_,g⟩ rfl; apply g
    constructor <;> intro i <;> simp [pRest,restLab]
  · intro ne
    refine ⟨ep,?_⟩
    rintro ⟨w,u⟩
    apply ne
    rw [← pPlusRest le]
    apply Prod.ext <;> apply funext <;> intro i
    · change x.1 i = if x.1 i=none then (pRest x y).1 i else x.1 i
      split <;> simp_all
    · change x.2 i = if x.2 i=none then (pRest x y).2 i else x.2 i
      split <;> simp_all

private theorem compFF {a b c} (s t : PairLab a c) :
    cutEdge (MVx.F (b := b) s.1 s.2) (.F t.1 t.2) = true ↔ pairComp s t = true := by
  rw [pairEdge]; simp only [cutEdge,Bool.or_eq_true,Bool.and_eq_true,pairIncl]
private theorem compTT {a b c} (s t : PairLab b c) :
    cutEdge (MVx.T (a := a) s.1 s.2) (.T t.1 t.2) = true ↔ pairComp s t = true := by
  rw [pairEdge]; simp only [cutEdge,Bool.or_eq_true,Bool.and_eq_true,pairIncl]

private theorem outsideRaw {a b c} {x y : MVx a b c} :
    y ∈ cutParts x false ↔ cutOK y ∧ y ≠ x ∧ cutEdge x y = true ∧ ¬lowerCut x y := by
  classical
  simp only [cutParts,Finset.mem_filter,mem_neighbours,cutLabels,Finset.mem_univ,true_and,decide_eq_false_iff_not]
  rw [cutEdgeSwap y x]; tauto

private theorem outFF {a b c} (s t : PairLab a c) :
    MVx.F t.1 t.2 ∈ cutParts (MVx.F (b := b) s.1 s.2) false ↔ cutOK (MVx.F (b := b) t.1 t.2) ∧ pairIncl s t ∧ s ≠ t := by
  rw [outsideRaw,compFF,pairEdge]
  change _ ∧ _ ∧ _ ∧ ¬ pairIncl t s ↔ _
  constructor
  · rintro ⟨v,n,or',not'⟩
    exact ⟨v,or'.resolve_right not',fun eq => n (eq ▸ rfl)⟩
  · rintro ⟨v,le,ne⟩
    exact ⟨v,fun g => ne (Prod.ext (MVx.F.inj g).1.symm (MVx.F.inj g).2.symm),Or.inl le,fun g => ne (pinAntisymm le g)⟩
private theorem outTT {a b c} (s t : PairLab b c) :
    MVx.T t.1 t.2 ∈ cutParts (MVx.T (a := a) s.1 s.2) false ↔ cutOK (MVx.T (a := a) t.1 t.2) ∧ pairIncl s t ∧ s ≠ t := by
  rw [outsideRaw,compTT,pairEdge]
  change _ ∧ _ ∧ _ ∧ ¬ pairIncl t s ↔ _
  constructor
  · rintro ⟨v,n,or',not'⟩
    exact ⟨v,or'.resolve_right not',fun eq => n (eq ▸ rfl)⟩
  · rintro ⟨v,le,ne⟩
    exact ⟨v,fun g => ne (Prod.ext (MVx.T.inj g).1.symm (MVx.T.inj g).2.symm),Or.inl le,fun g => ne (pinAntisymm le g)⟩
private theorem outFT {a b c} (s : PairLab a c) (t : PairLab b c) :
    MVx.T t.1 t.2 ∈ cutParts (MVx.F s.1 s.2) false ↔ cutOK (MVx.T (a := a) t.1 t.2) ∧ mixedOK s.1 t.1 s.2 t.2 := by
  rw [outsideRaw]; simp [lowerCut,cutEdge]
private theorem outTF {a b c} (s : PairLab a c) (t : PairLab b c) :
    MVx.F s.1 s.2 ∈ cutParts (MVx.T t.1 t.2) false ↔ cutOK (MVx.F (b := b) s.1 s.2) ∧ mixedOK s.1 t.1 s.2 t.2 := by
  rw [outsideRaw]; simp [lowerCut,cutEdge]
private theorem outD {a b c} {x : MVx a b c} {s u t v} : MVx.D s u t v ∉ cutParts x false :=
  fun h => (outsideRaw.mp h).1

private theorem expandChart {V Y : Type} [LinearOrder V] [Fintype V] [LinearOrder Y] [Fintype Y]
    {S : Finset V} {T : Finset Y} {A : V → V → Bool} {B : Y → Y → Bool} (f : V → Y) (g : Y → V)
    (source : ∀ x ∈ S, f x ∈ T ∧ g (f x)=x) (target : ∀ z ∈ T, g z ∈ S ∧ f (g z)=z)
    (rel : ∀ x ∈ T, ∀ y ∈ T, (A (g x) (g y) = true ↔ B x y = true)) {d : ℤ}
    (cm : CMdim (flag T B) d) : CMdim (flag S A) d := by
  apply flag_chart f g (fun _ h => (source _ h).1) (fun _ h => (target _ h).1)
    (fun _ h => (source _ h).2) (fun _ h => (target _ h).2) _ cm
  intro x hx y hy _
  simpa only [(source _ hx).2,(source _ hy).2] using rel _ (source _ hx).1 _ (source _ hy).1

private theorem avoidCompl {k} {x y : Lab k} : used y ⊆ (used x)ᶜ ↔ disj x y = true := by
  rw [disjUsed,Finset.disjoint_left]; simp only [Finset.subset_iff,Finset.mem_compl]; tauto

private theorem compPlus {k c} (s : PairLab k c) {x y : PairLab k c}
    (ex : pRest s (pPlus s x)=x) (ey : pRest s (pPlus s y)=y) :
    pairComp (pPlus s x) (pPlus s y)=true ↔ pairComp x y=true := by
  rw [pairEdge,pairEdge]
  constructor
  · intro h; simpa only [ex,ey] using h.imp (pRestMono s) (pRestMono s)
  · exact Or.imp (pPlusMono s) (pPlusMono s)

private theorem disPlus {k} (s t v : Lab k) (dis : disj s v = true) :
    disj (plusLab s t) v = true ↔ disj t v = true := by
  rw [disjUsed,disjUsed,usedPlus,Finset.disjoint_union_left]
  exact and_iff_right ((disjUsed ..).mp dis)

private theorem openBudget (D r s q t : ℕ) (p : 0<D) (eq : D+r=t) :
    (r+s)+q<t ↔ s+q≤D-1 := by omega

private theorem dropBudget (D r s q t : ℕ) (eq : D+r=t) :
    s+(r+q)<t ↔ s+q<D := by omega

theorem outerOddCut {a b c} (ha : a%2=1) (hb : b%2=0) (x : PairLab a c) (ox : cutOK (MVx.F (b := b) x.1 x.2)) :
    ∃ d : ℤ, CMdim (flag (cutParts (MVx.F (b := b) x.1 x.2) false) cutEdge) d := by
  classical
  let W := (used x.1)ᶜ
  let U := (used x.2)ᶜ
  let V : Finset (Fin b) := Finset.univ
  let D := eeSize W V U U
  let B := D-1
  let S := eeSet W V U U B B
  obtain ⟨odd,space⟩ := (validFPair ha hb x).mp ox
  have sx := used_le x.1; have su := used_le x.2
  have wc : W.card = a-(used x.1).card := by simp [W,Finset.card_compl]
  have uc : U.card = c-(used x.2).card := by simp [U,Finset.card_compl]
  have wpar : W.card%2=0 := by dsimp [oddPair] at odd; omega
  have vpar : V.card%2=0 := by simpa [V] using hb
  have shift : D + oddRank x = totalRank a b c := by
    simp only [D,eeSize,Finset.union_idempotent,wc,uc,V,Finset.card_univ,Fintype.card_fin]
    dsimp [oddRank,oddPair,totalRank] at *; omega
  have pos : 0<D := by omega
  let read : MVx a b c → MVx a b c
    | .F s u => .F (restLab x.1 s) (restLab x.2 u)
    | y => y
  let grow : MVx a b c → MVx a b c
    | .F s u => .F (plusLab x.1 s) (plusLab x.2 u)
    | y => y
  have forbid {k} {s t : Lab k} (g : used t ⊆ (used s)ᶜ) := (disjUsed ..).mp (avoidCompl.mp g)
  have srcF (z : PairLab a c) (hz : MVx.F z.1 z.2 ∈ cutParts (MVx.F (b := b) x.1 x.2) false) :
      pRest x z ∈ sideSet W U B ∧ pPlus x (pRest x z)=z := by
    obtain ⟨ok,le,ne⟩ := (outFF ..).mp hz
    obtain ⟨oz,sz⟩ := (validFPair ha hb z).mp ok
    obtain ⟨er,rr⟩ := oddRest odd oz le
    refine ⟨sideMem.mpr ⟨?_,?_,er,(restPos er le).mpr ne,by dsimp [B]; omega⟩,pPlusRest le⟩
    · intro i hi; exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp (usedRest .. ▸ hi)).2
    · intro i hi; exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp (usedRest .. ▸ hi)).2
  have tgtF (z : PairLab a c) (hz : z ∈ sideSet W U B) :
      MVx.F (pPlus x z).1 (pPlus x z).2 ∈ cutParts (MVx.F (b := b) x.1 x.2) false ∧ pRest x (pPlus x z)=z := by
    obtain ⟨w,u,ez,p,h⟩ := sideMem.mp hz
    have id' := pRestPlus (forbid w) (forbid u)
    obtain ⟨oz,sz⟩ := oddPlus odd ez (forbid w) (forbid u)
    apply And.intro _ id'
    apply (outFF ..).mpr
    refine ⟨(validFPair ha hb (pPlus x z)).mpr ⟨oz,by change sideRank z≤D-1 at h; omega⟩,pInclPlus x z,?_⟩
    intro eq; have := congrArg oddRank eq; omega
  have memT (z : PairLab b c) : MVx.T z.1 z.2 ∈ cutParts (MVx.F x.1 x.2) false ↔ z ∈ sideSet V U B := by
    rw [outFT,validTPair z,sideMem]
    constructor
    · rintro ⟨⟨ez,p⟩,mix⟩
      obtain ⟨dis,sz⟩ := (mixPair ha hb x z odd ez).mp mix
      exact ⟨Finset.subset_univ _,avoidCompl.mpr dis,ez,p,by dsimp [B]; omega⟩
    · rintro ⟨_,u,ez,p,h⟩
      exact ⟨⟨ez,p⟩,(mixPair ha hb x z odd ez).mpr ⟨avoidCompl.mp u,by change sideRank z≤D-1 at h; omega⟩⟩
  have mixed (z : PairLab a c) (q : PairLab b c) (hz : z∈sideSet W U B) (hq : q∈sideSet V U B) :
      mixedOK (pPlus x z).1 q.1 (pPlus x z).2 q.2 ↔ disj z.2 q.2=true ∧ sideRank z+sideRank q≤B := by
    obtain ⟨w,u,ez,_,_⟩ := sideMem.mp hz
    obtain ⟨_,v,eq',_,_⟩ := sideMem.mp hq
    obtain ⟨oz,sz⟩ := oddPlus odd ez (forbid w) (forbid u)
    have rankTest : oddRank (pPlus x z)+sideRank q<totalRank a b c ↔ sideRank z+sideRank q≤B := by
      rw [sz]
      exact openBudget D (oddRank x) (sideRank z) (sideRank q) _ pos shift
    exact (mixPair ha hb (pPlus x z) q oz eq').trans
      (and_congr (disPlus x.2 z.2 q.2 (avoidCompl.mp v)) rankTest)
  have cm := evenEvenCM W V U U wpar vpar B (by change D≤D-1+1; omega)
  refine ⟨((min B D : ℕ) : ℤ)-1,?_⟩
  apply expandChart (S := cutParts (MVx.F (b := b) x.1 x.2) false) (T := S) (A := cutEdge) (B := eeEdge B) read grow _ _ _ cm
  · intro y hy
    cases y with
    | D => exact (outD hy).elim
    | T s u => exact ⟨(eeT ..).mpr ((memT (s,u)).mp hy),rfl⟩
    | F s u =>
      obtain ⟨mem,eq⟩ := srcF (s,u) hy
      exact ⟨(eeF ..).mpr mem,congrArg (fun q : PairLab a c => MVx.F (b := b) q.1 q.2) eq⟩
  · intro y hy
    cases y with
    | D => exact (eeD hy).elim
    | T s u => exact ⟨(memT (s,u)).mpr ((eeT ..).mp hy),rfl⟩
    | F s u =>
      obtain ⟨mem,eq⟩ := tgtF (s,u) ((eeF ..).mp hy)
      exact ⟨mem,congrArg (fun q : PairLab a c => MVx.F (b := b) q.1 q.2) eq⟩
  · intro y hy z hz; cases y with
    | D => exact (eeD hy).elim
    | F s u =>
      have ys := (eeF ..).mp hy
      cases z with
      | D => exact (eeD hz).elim
      | F t v =>
        have zs := (eeF ..).mp hz
        exact (compFF (b := b) (pPlus x (s,u)) (pPlus x (t,v))).trans (compPlus x (tgtF (s,u) ys).2 (tgtF (t,v) zs).2)
      | T t v => simpa only [grow,cutEdge,eeEdge,bool_decision,pPlus] using mixed (s,u) (t,v) ys ((eeT ..).mp hz)
    | T s u =>
      have ys := (eeT ..).mp hy
      cases z with
      | D => exact (eeD hz).elim
      | T t v => exact compTT (s,u) (t,v)
      | F t v => simpa only [grow,cutEdge,eeEdge,bool_decision,pPlus] using mixed (t,v) (s,u) ((eeF ..).mp hz) ys

private theorem disPlusRight {k} (s t v : Lab k) (dis : disj v s=true) :
    disj v (plusLab s t)=true ↔ disj v t=true := by
  rw [disjUsed,disjUsed,usedPlus,Finset.disjoint_union_right]
  exact and_iff_right ((disjUsed ..).mp dis)

theorem outerEvenCut {a b c} (ha : a%2=1) (hb : b%2=0) (x : PairLab b c) (ok : cutOK (MVx.T (a := a) x.1 x.2))
    (ih : ∀ b' c', b'+c'<b+c → b'%2=0 → F1.IsCM (openCuts a b' c')) :
    ∃ d : ℤ, CMdim (flag (cutParts (MVx.T (a := a) x.1 x.2) false) cutEdge) d := by
  classical
  let W := (used x.1)ᶜ
  let U := (used x.2)ᶜ
  let R := totalRank a W.card U.card
  have sx := used_le x.1; have su := used_le x.2
  obtain ⟨ex,px⟩ := (validTPair x).mp ok
  have wc : W.card = b-(used x.1).card := by simp [W,Finset.card_compl]
  have uc : U.card = c-(used x.2).card := by simp [U,Finset.card_compl]
  have wp : W.card%2=0 := by dsimp [evenPair] at ex; omega
  have small : W.card+U.card < b+c := by dsimp [sideRank] at px; omega
  have shift : R+sideRank x = totalRank a b c := by
    dsimp only [R,totalRank,sideRank,evenPair] at *; omega
  let Q := MVx a W.card U.card
  let top (q : PairLab W.card U.card) : PairLab b c := (putSet W q.1,putSet U q.2)
  let low (q : PairLab b c) : PairLab W.card U.card := (readSet W q.1,readSet U q.2)
  have inverse (q : PairLab W.card U.card) : low (top q)=q := Prod.ext (readPut ..) (readPut ..)
  have raised (q : PairLab W.card U.card) : pRest x (pPlus x (top q))=top q :=
    pRestPlus ((disjUsed ..).mp (avoidCompl.mp (memPut W q.1))) ((disjUsed ..).mp (avoidCompl.mp (memPut U q.2)))
  have flat (q : PairLab W.card U.card) : evenPair (top q) ↔ evenPair q := by simp [top,evenPair,putCard]
  have flatRank (q : PairLab W.card U.card) : sideRank (top q) = sideRank q := by simp [top,sideRank,putCard]
  have tall (q : PairLab W.card U.card) (eq : evenPair q) :
      evenPair (pPlus x (top q)) ∧ sideRank (pPlus x (top q))=sideRank x+sideRank q := by
    simpa only [flatRank] using plusRank ex ((flat q).mpr eq)
      ((disjUsed ..).mp (avoidCompl.mp (memPut W q.1))) ((disjUsed ..).mp (avoidCompl.mp (memPut U q.2)))
  let grow : Q → MVx a b c
    | .F s u => .F s (putSet U u)
    | .T t v => .T (plusLab x.1 (putSet W t)) (plusLab x.2 (putSet U v))
    | .D .. => .T x.1 x.2
  let read : MVx a b c → Q
    | .F s u => .F s (readSet U u)
    | .T t v => .T (readSet W (restLab x.1 t)) (readSet U (restLab x.2 v))
    | .D .. => .T (blank _) (blank _)
  have fvalid (s : Lab a) (u : Lab U.card) :
      grow (.F s u) ∈ cutParts (MVx.T x.1 x.2) false ↔ cutOK (MVx.F (b := W.card) s u) := by
    rw [show grow (.F s u)=.F s (putSet U u) from rfl,outTF (s,putSet U u) x,validOdd ha hb,validOdd ha wp]
    have of' : oddPair (s,putSet U u) ↔ oddPair (s,u) := Iff.rfl
    have rank : oddRank (s,putSet U u) = oddRank (s,u) := by simp [oddRank,putCard]
    have dis : disj (putSet U u) x.2 = true :=
      (disjUsed ..).mpr ((disjUsed ..).mp (avoidCompl.mp (memPut U u))).symm
    constructor
    · rintro ⟨⟨o,_⟩,mix⟩
      have g := ((mixPair ha hb (s,putSet U u) x o ex).mp mix).2
      rw [rank] at g
      exact ⟨of'.mp o,show oddRank (s,u)<R by omega⟩
    · rintro ⟨o,h⟩
      change oddRank (s,u)<R at h
      exact ⟨⟨of'.mpr o,by rw [rank]; omega⟩,(mixPair ha hb (s,putSet U u) x (of'.mpr o) ex).mpr ⟨dis,by rw [rank]; omega⟩⟩
  have tvalid (q : PairLab W.card U.card) (v : cutOK (MVx.T (a := a) q.1 q.2)) :
      grow (.T q.1 q.2) ∈ cutParts (MVx.T x.1 x.2) false := by
    obtain ⟨eq,p⟩ := (validTPair q).mp v
    obtain ⟨e,r⟩ := tall q eq
    apply (outTT x (pPlus x (top q))).mpr
    exact ⟨(validTPair (pPlus x (top q))).mpr ⟨e,by omega⟩,pInclPlus ..,fun same => by have := congrArg sideRank same; omega⟩
  have srcT (q : PairLab b c) (hq : MVx.T q.1 q.2 ∈ cutParts (MVx.T (a := a) x.1 x.2) false) :
      let z := low (pRest x q)
      cutOK (MVx.T (a := a) z.1 z.2) ∧ pPlus x (top z)=q := by
    obtain ⟨v,le,ne⟩ := (outTT ..).mp hq
    have eq := (validTPair q).mp v
    have ⟨er,_⟩ := restRank ex eq.1 le
    have p := (restPos er le).mpr ne
    have un {k} (s t : Lab k) : used (restLab s t) ⊆ (used s)ᶜ := by
      intro i hi; rw [usedRest] at hi; exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
    have id' : top (low (pRest x q)) = pRest x q :=
      Prod.ext (putRead W (un ..)) (putRead U (un ..))
    exact ⟨(validTPair (low (pRest x q))).mpr ⟨(flat _).mp (by rw [id']; exact er),by rwa [← flatRank,id']⟩,by rw [id',pPlusRest le]⟩
  have mixed (s : Lab a) (u : Lab U.card) (q : PairLab W.card U.card)
      (f : cutOK (MVx.F (b := W.card) s u)) (t : cutOK (MVx.T (a := a) q.1 q.2)) :
      mixedOK s (pPlus x (top q)).1 (putSet U u) (pPlus x (top q)).2 ↔ mixedOK s q.1 u q.2 := by
    obtain ⟨o,_⟩ := (validOdd ha wp ..).mp f
    obtain ⟨e,_⟩ := (validTPair q).mp t
    obtain ⟨ep,r⟩ := tall q e
    have op : oddPair (s,putSet U u) := o
    have dis := (disjUsed ..).mpr ((disjUsed ..).mp (avoidCompl.mp (memPut U u))).symm
    have g : oddRank (s,putSet U u)=oddRank (s,u) := by simp [oddRank,putCard]
    have rankTest : oddRank (s,putSet U u)+sideRank (pPlus x (top q))<totalRank a b c ↔ oddRank (s,u)+sideRank q<R := by
      rw [r,g]; exact dropBudget R (sideRank x) (oddRank (s,u)) (sideRank q) _ shift
    have matching := (disPlusRight x.2 (putSet U q.2) (putSet U u) dis).trans (putDisj U u q.2)
    exact ((mixPair ha hb (s,putSet U u) (pPlus x (top q)) op ep).trans (and_congr matching rankTest)).trans
      (mixPair ha wp (s,u) q o e).symm
  have cm := ih W.card U.card small wp
  refine ⟨F1.dim (openCuts a W.card U.card),?_⟩
  apply expandChart read grow _ _ _ (show CMdim (openCuts a W.card U.card) _ from ⟨pureFromCM cm,cm,rfl⟩)
  · intro y hy
    cases y with
    | D => exact (outD hy).elim
    | F s u =>
      have mix := ((outTF (s,u) x).mp hy).2.1
      have sub := avoidCompl.mpr ((disjUsed ..).mpr ((disjUsed ..).mp mix).symm)
      have id' := putRead U sub
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(fvalid s _).mp (by simpa only [grow,id'] using hy)⟩,
        congrArg (MVx.F s) id'⟩
    | T s u =>
      obtain ⟨mem,eq⟩ := srcT (s,u) hy
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem⟩,congrArg (fun p : PairLab b c => MVx.T (a := a) p.1 p.2) eq⟩
  · intro y hy
    have v : cutOK y := (Finset.mem_filter.mp hy).2
    cases y with
    | D => contradiction
    | F s u => exact ⟨(fvalid s u).mpr v,congrArg (MVx.F s) (readPut U u)⟩
    | T s u =>
      have id' := (congrArg low (raised (s,u))).trans (inverse (s,u))
      exact ⟨tvalid (s,u) v,congrArg (fun p : PairLab W.card U.card => MVx.T (a := a) p.1 p.2) id'⟩
  · intro y hy z hz
    have vy : cutOK y := (Finset.mem_filter.mp hy).2
    have vz : cutOK z := (Finset.mem_filter.mp hz).2
    cases y with
    | D => contradiction
    | F s u =>
      cases z with
      | D => contradiction
      | F t v => simp only [grow,cutEdge,Bool.or_eq_true,Bool.and_eq_true,putIncl]
      | T t v => simpa only [grow,cutEdge,bool_decision,pPlus,top] using mixed s u (t,v) vy vz
    | T s u =>
      cases z with
      | D => contradiction
      | F t v => simpa only [grow,cutEdge,bool_decision,pPlus,top] using mixed t v (s,u) vz vy
      | T t v =>
        have eq := (compTT (a := a) (pPlus x (top (s,u))) (pPlus x (top (t,v)))).trans
          (compPlus x (raised (s,u)) (raised (t,v)))
        apply eq.trans
        rw [compTT (s,u) (t,v),pairEdge,pairEdge]
        simp only [top,pairIncl,putIncl]

end OuterCharts

theorem openCutsCM (a b c : ℕ) (ha : a%2=1) (hb : b%2=0) : F1.IsCM (openCuts a b c) := by
  classical
  by_cases z : c=0
  · subst c; exact (openCutsZero a b ha hb).2.1
  apply positiveCMOfOuter a b c ha hb (noFPEGlobal ha hb (by omega))
  intro x hx
  have v : cutOK x := (Finset.mem_filter.mp hx).2
  cases x with
  | D => contradiction
  | F s u => exact outerOddCut ha hb (s,u) v
  | T t v' => exact outerEvenCut ha hb (t,v') v (fun b' c' _ h => openCutsCM a b' c' ha h)
termination_by b+c

theorem fullOfPositiveCM (positive : ∀ a b c, a%2=1 → b%2=0 → F1.IsCM (openCuts a b (c+1))) :
    MSRQ := by
  apply fullOfOpen
  intro a b c ha hb
  cases c with
  | zero => simpa using openCutsZero a b ha hb
  | succ c =>
    have cm := positive a b c ha hb
    exact ⟨pureFromCM cm,cm,openCutsDim a b (c+1) ha hb⟩

end MSRAux

theorem unitProof_MSRQ : L40MSR.MSRQ := by
  exact MSRAux.fullOfPositiveCM fun a b c ha hb => MSRAux.openCutsCM a b (c+1) ha hb
