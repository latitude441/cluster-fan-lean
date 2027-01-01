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
public import Library.Base010.Main
public import Library.Base010.Links
public import Library.StepsL1l.M010
public import Library.StepsL1l.M047

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace VVQ0Aux

open L40MS L40ADM
open BASEMSAux VVQAux
open scoped BigOperators

variable {p n e : List ℕ} {a b c : ℕ}

/-- Facts common to the original row and every PE deletion. -/
structure Row (p n e : List ℕ) : Prop where
  po : ∀ x ∈ p, x % 2 = 1
  no : n = []
  ev : ∀ x ∈ e, x % 2 = 0 ∧ 0 < x
  even : p.length % 2 = 0
  two : 2 ≤ p.length

theorem padded (h : Row p n e) : VVQAux.RowFacts p [1,1] e :=
  VVQAux.rowFacts ⟨h.po, by simp, h.ev, h.even, h.two, by decide, by decide⟩

theorem preserves {I : Item e.length} (D : Deletion.Row e I) (row : Row p n e) :
    Row p n D.rest := by
  refine ⟨row.po,row.no,?_,row.even,row.two⟩
  intro u hu
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hu
  rw [D.length_eq]
  exact row.ev _ (List.get_mem ..)

private theorem no_T (h : Row p n e) (s : Lab n.length) (t : Lab e.length) :
    ¬ VVQAux.Valid p n e (.T s t) := by
  rcases h.no with rfl
  intro hv
  simp only [VVQAux.Valid,L40VVQ.isVx,L40VVQ.qv,Bool.and_eq_true,decide_eq_true_eq] at hv
  have z : lsize [] s = 0 := by simp [lsize]
  have := (padded h).wev t
  have := (padded h).sp
  have := (padded h).se
  simp only [rk,levT,z,List.sum_nil,Nat.add_zero,Nat.zero_add] at hv
  omega

private theorem validF0 (h : Row p n e) (s : Lab p.length) (u : Lab e.length) :
    VVQAux.Valid p n e (.F s u) ↔ count s % 2 = 1 ∧ levF p e s u + 1 ≤ rk p n e := by
  simp only [VVQAux.Valid,L40VVQ.isVx,L40VVQ.qv,Bool.and_eq_true,decide_eq_true_eq]
  have := (padded h).wp s
  have := (padded h).wev u
  unfold levF
  omega

private theorem validD0 (h : Row p n e) (s : Lab p.length) (u : Lab e.length)
    (t : Lab n.length) (v : Lab e.length) :
    VVQAux.Valid p n e (.D s u t v) ↔ Total s ∧ Total t ∧ Split u v := by
  simp only [VVQAux.Valid,L40VVQ.isVx,L40VVQ.qv,Bool.and_eq_true,decide_eq_true_eq]
  unfold rk tau
  constructor
  · tauto
  · rintro ⟨hs,ht,hu⟩
    refine ⟨⟨⟨hs,ht⟩,hu⟩,?_⟩
    rw [total_size _ _ hs]
    have := (padded h).wev u
    have := (padded h).sp
    have := size_bound e u
    omega

private theorem adm0 (h : Row p n e) : Admissible p.length n.length 1 1 true := by
  simp [Admissible,h.no,h.even,Nat.add_mod]

private theorem cap_fit0 (h : Row p n e) (a : Fin (rk p n e+1)) (I : Item e.length) :
    L40VVQ.isVx p n e (.C a I) = true ↔
    a.val % 2 = 0 ∧ L40VVQ.beta e a.val I ≤ rk p n e ∧ ∃ i, I i ≠ none := by
  rw [cap_positive (padded h)]
  have wa := (padded h).wev (ori I)
  rw [← weight] at wa
  have ab := a.isLt
  simp only [L40VVQ.isVx,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨qa,qb⟩,sz⟩
    have sa := of_decide_eq_true sz
    unfold L40VVQ.beta at sa
    exact ⟨(of_decide_eq_true qa).1,(of_decide_eq_true qb).2,by omega⟩
  · rintro ⟨par,le,sz⟩
    refine ⟨⟨decide_eq_true ⟨par,by omega⟩,decide_eq_true ⟨?_,le⟩⟩,decide_eq_true ?_⟩
    all_goals unfold L40VVQ.beta; omega

private theorem qadj_symm0 (h : Row p n e) (v w : V p n e) :
    L40VVQ.qadj p n e v w = L40VVQ.qadj p n e w v := by
  cases v <;> cases w
  · exact Bool.or_comm ..
  · rfl
  · rfl
  · apply Bool.eq_iff_iff.mpr
    simp only [L40VVQ.qadj,capcap_iff (padded h)]
    tauto

section
attribute [local instance 2000] LinearOrder.toDecidableEq

private theorem neighbor_parts0 (h : Row p n e) (l : Fin (rk p n e+1)) (I : Item e.length)
    (ln : l.val ≠ 0) :
    neighbors (baseVerts p n e ∪ (laterVerts p n e).filter (fun x => keyV p n e x < sortKey e l.val I))
      (L40VVQ.qadj p n e) (.C l I) =
      selectV p n e (insideV l.val I) ∪ selectV p n e (outerV l.val I) := by
  classical
  ext x
  simp only [neighbors,Finset.mem_filter,Finset.mem_union,memBaseV,memLater,memSelect,BaseValid]
  rw [qadj_symm0 h (.C l I) x]
  simp only [and_self]
  cases x with
  | N x => simp [insideV,outerV,L40VVQ.qadj,atBase]
  | C t J =>
    simp only [L40VVQ.qadj,capcap_iff (padded h),atBase,insideV,outerV,keyV]
    have e₁ := @cin_order _ _ _ (padded h) t.val l.val J I
    have e₂ := @cin_order _ _ _ (padded h) l.val t.val I J
    have f₁ := @cleft_order e t.val l.val J I
    have f₂ := @cleft_order e l.val t.val I J
    have right : cleft e l.val I t.val J → t.val ≠ 0 := by
      intro hh
      have less := hh.1
      unfold L40VVQ.beta at less
      omega
    have dist : L40VVQ.VVx.C t J = (L40VVQ.VVx.C l I : V p n e) → sortKey e t.val J = sortKey e l.val I :=
      congrArg (keyV p n e)
    grind

end

private theorem tied_false0 (h : Row p n e) {x y : V p n e} (hx : x ∈ laterVerts p n e)
    (hy : y ∈ laterVerts p n e) (eq : keyV p n e x = keyV p n e y) :
    L40VVQ.qadj p n e x y = false := by
  cases x with
  | N x => exact ((memLater.mp hx).2 trivial).elim
  | C l I =>
    cases y with
    | N y => exact ((memLater.mp hy).2 trivial).elim
    | C t J =>
      apply Bool.eq_false_iff.mpr
      intro adj
      obtain a := (capcap_iff (padded h) ..).mp adj
      change sortKey e l.val I = sortKey e t.val J at eq
      rcases a with a | a | a | a
      · exact (cin_order (padded h) a).ne eq
      · exact (cin_order (padded h) a).ne eq.symm
      · exact (cleft_order a).ne eq
      · exact (cleft_order a).ne eq.symm

private theorem parts_cross0 (h : Row p n e) (l : ℕ) (I : Item e.length) {x y : V p n e}
    (hx : insideV l I x) (hy : outerV l I y) :
    L40VVQ.qadj p n e x y = true ∧ L40VVQ.qadj p n e y x = true := by
  rw [qadj_symm0 h y x,and_self]
  cases x with
  | N x => exact hx.elim
  | C t J =>
    cases y with
    | N y => exact drop_capN hx y hy
    | C k K =>
      apply (capcap_iff (padded h) ..).mpr
      rcases hy with left | ⟨_,contain⟩
      · refine Or.inr (Or.inr (Or.inr ⟨left.1.trans hx.1,?_⟩))
        intro i
        rcases hx.2.2.1 i with z | z
        · exact Or.inr z
        · simpa only [z] using left.2 i
      · refine Or.inl ⟨contain.1.trans hx.1,hx.2.1.trans contain.2.1,
          extends_trans hx.2.2.1 contain.2.2.1,?_⟩
        intro eq
        exact hx.2.2.2 (extends_anti hx.2.2.1 (eq ▸ contain.2.2.1))

private theorem parts_disjoint0 (h : Row p n e) (l : ℕ) (I : Item e.length) :
    Disjoint (selectV p n e (insideV l I)) (selectV p n e (outerV l I)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have inX := (memSelect.mp hx).2
  have out := (memSelect.mp hy).2
  cases x with
  | N x => exact inX
  | C t J =>
    rcases out with left | ⟨_,inv⟩
    · have le := left.1
      have lo := inX.1
      unfold L40VVQ.beta at le
      omega
    · exact (cin_order (padded h) inX).asymm (cin_order (padded h) inv)

private theorem weight_half0 (row : Row p n e) (I : Item e.length) :
    L40VVQ.capU e I = 2 * Inner.mass (halfLen e) (Deletion.support I) := by
  rw [Deletion.capU_support]
  unfold Inner.mass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have := (row.ev _ (List.get_mem e i)).1
  unfold halfLen
  omega

set_option maxHeartbeats 900000 in
private theorem inside_cm0 (row : Row p n e) (l : Fin (rk p n e+1)) (I : Item e.length)
    (valid : L40VVQ.isVx p n e (.C l I) = true) :
    CMADMAux.CMdim (flag (selectV p n e (insideV l.val I)) (L40VVQ.qadj p n e))
      (((Deletion.support I).card : ℤ) - 2) := by
  classical
  let m := halfLen e
  let W := Deletion.support I
  let M := rk p n e
  let h := row
  obtain ⟨lev,upper,non⟩ := (cap_fit0 h l I).mp valid
  have massI := weight_half0 row I
  change L40VVQ.capU e I = 2 * Inner.mass m W at massI
  have up : l.val + 2 * Inner.mass m W + 2 ≤ M := by rwa [L40VVQ.beta,massI] at upper
  have wn : W.Nonempty := by obtain ⟨i,hi⟩ := non; exact ⟨i,mem_support.mpr hi⟩
  let f (x : Inner.Cap e.length M) : V p n e := .C (Inner.put M (l.val + 2*x.start.val)) (portion I x.supp)
  have submass {S : Finset (Fin e.length)} (ss : S ⊆ W) :
      L40VVQ.capU e (portion I S) = 2 * Inner.mass m S := by
    rw [weight_half0 row, support_portion I S ss]
  have start {x : Inner.Cap e.length M} (hx : Inner.fits m W x) :
      (Inner.put M (l.val+2*x.start.val)).val = l.val+2*x.start.val := by
    apply Inner.put_val
    have b := hx.2.2
    unfold Inner.finish at b
    omega
  have finish {x : Inner.Cap e.length M} (hx : Inner.fits m W x) :
      L40VVQ.beta e (Inner.put M (l.val+2*x.start.val)).val (portion I x.supp) = l.val+2*Inner.finish m x := by
    rw [L40VVQ.beta,start hx,submass hx.2.1.le,Inner.finish]
    omega
  have scale (a b : ℕ) : 2*a ≤ 2*b ↔ a ≤ b := by omega
  have nest {x y : Inner.Cap e.length M} (hx : Inner.fits m W x) (hy : Inner.fits m W y) :
      cin e (Inner.put M (l.val+2*x.start.val)).val (portion I x.supp)
        (Inner.put M (l.val+2*y.start.val)).val (portion I y.supp) ↔ Inner.inside m x y := by
    unfold cin Inner.inside
    rw [finish hx,finish hy,start hx,start hy,portion_extends I hx.2.1.le,portion_ne I hx.2.1.le hy.2.1.le,
      Finset.ssubset_iff_subset_ne, Fin.le_def]
    simp only [Nat.add_le_add_iff_left,scale]
  have left {x y : Inner.Cap e.length M} (hx : Inner.fits m W x) (hy : Inner.fits m W y) :
      cleft e (Inner.put M (l.val+2*x.start.val)).val (portion I x.supp)
        (Inner.put M (l.val+2*y.start.val)).val (portion I y.supp) ↔ Inner.before m x y := by
    unfold cleft Inner.before
    rw [finish hx,start hy,portion_sep I hx.2.1.le]
    simp only [Nat.add_le_add_iff_left,scale]
  apply flag_chart (B := Inner.vertices (M := M) m W) (s := Inner.adj m) f
  · intro x
    rw [memSelect]
    cases x with
    | N x =>
      constructor
      · exact fun h => h.2.elim
      · rintro ⟨_,_,eq⟩; cases eq
    | C t J =>
      constructor
      · rintro ⟨tv,lo,hi,ext,ne⟩
        obtain ⟨tev,_,jn⟩ := (cap_fit0 h t J).mp tv
        obtain ⟨sub,eq⟩ := portion_of_ext ext
        have proper : Deletion.support J ⊂ W := Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun same =>
          ne (by rw [← eq,same]; exact portion_all I)⟩
        let z : Inner.Cap e.length M := ⟨Inner.put M ((t.val-l.val)/2),Deletion.support J⟩
        have zv : z.start.val = (t.val-l.val)/2 := Inner.put_val (by have := t.isLt; dsimp [M]; omega)
        have loc : l.val+2*z.start.val = t.val := by rw [zv]; omega
        have endZ : l.val+2*Inner.finish m z = L40VVQ.beta e t.val J := by
          change l.val + 2 * (z.start.val + Inner.mass m (Deletion.support J) + 1) =
            t.val + L40VVQ.capU e J + 2
          have wj : L40VVQ.capU e J = 2 * Inner.mass m (Deletion.support J) := weight_half0 row J
          omega
        have fit : Inner.fits m W z := by
          refine ⟨?_,proper,?_⟩
          · obtain ⟨i,hi⟩ := jn; exact ⟨i, mem_support.mpr hi⟩
          · have endI : L40VVQ.beta e l.val I = l.val + 2 * Inner.mass m W + 2 := by
              rw [L40VVQ.beta,massI]
            rw [← endZ,endI] at hi
            omega
        exact ⟨z,Inner.mem_vertices.mpr fit,congrArg₂ L40VVQ.VVx.C (Fin.ext ((start fit).trans loc)) eq⟩
      · rintro ⟨z,hz,eq⟩
        obtain ⟨rfl,rfl⟩ := L40VVQ.VVx.C.inj eq
        have zv := Inner.mem_vertices.mp hz
        have ss := zv.2.1.le
        have ext := (portion_extends I (T := W) ss).mpr ss
        have ne := (portion_ne I ss (Finset.Subset.rfl (s := W))).mpr zv.2.1.ne
        rw [portion_all] at ext ne
        obtain ⟨i,hi⟩ := zv.1
        have endB := finish zv
        have loc := start zv
        have cap : L40VVQ.beta e (Inner.put M (l.val+2*z.start.val)).val (portion I z.supp) ≤ L40VVQ.beta e l.val I := by
          rw [endB,L40VVQ.beta,massI]; have := zv.2.2; omega
        exact ⟨(cap_fit0 h ..).mpr ⟨by omega,cap.trans upper,⟨i,by simp [portion,hi,mem_support.mp (ss hi)]⟩⟩,
          by change l.val ≤ _; omega,cap,ext,ne⟩
  · intro x hx y hy eq
    obtain ⟨sa,su⟩ := L40VVQ.VVx.C.inj eq
    have lxy := congrArg Fin.val sa
    rw [start (Inner.mem_vertices.mp hx),start (Inner.mem_vertices.mp hy)] at lxy
    apply Inner.Cap.ext (Fin.ext (by omega))
    rw [← support_portion I x.supp (Inner.mem_vertices.mp hx).2.1.le,
      ← support_portion I y.supp (Inner.mem_vertices.mp hy).2.1.le,su]
  · intro x hx y hy _
    have a := Inner.mem_vertices.mp hx
    have b := Inner.mem_vertices.mp hy
    simp only [f,L40VVQ.qadj,capcap_iff (padded h),Inner.adj,decide_eq_true_eq,nest a b,nest b a,left a b,left b a]
  · apply Inner.full_cm m _ W wn (by omega)
    intro i
    have ev : e.get i % 2 = 0 ∧ 0 < e.get i := row.ev _ (List.get_mem e i)
    change 0 < e.get i / 2
    omega

namespace Collapse

open VVQAux.Expansion VVQAux.Deletion

variable {I : Item e.length} (D : Deletion.Row e I)

private theorem valid_expandN0 (h : Row p n e) (hs : Row p n D.rest) (l : ℕ)
    {x : MVx p.length n.length D.rest.length} (hx : VVQAux.Valid p n D.rest x) :
    VVQAux.Valid p n e (expandN D l x) := by
  classical
  cases x with
  | F s u =>
    obtain ⟨odd,b⟩ := (validF0 hs ..).mp hx
    apply (validF0 h ..).mpr ⟨odd,?_⟩
    rw [F_pos,rank D]
    unfold shift
    split_ifs <;> omega
  | T t v => exact (no_T hs _ _ hx).elim
  | D s u t v =>
    obtain ⟨st,tt,sp⟩ := (validD0 hs ..).mp hx
    apply (validD0 h ..).mpr ⟨st,tt,?_⟩
    refine (forall_split D (fun i => (liftOpt D Prod.fst (l < tau p D.rest s u) u i).isSome ≠
      (liftOpt D Prod.snd (tau p D.rest s u ≤ l) v i).isSome)).mpr ?_
    constructor
    · intro j
      change (keep D (liftOpt D _ _ _) j).isSome ≠ (keep D (liftOpt D _ _ _) j).isSome
      rw [keep_lift,keep_lift]
      exact sp j
    · intro i hi
      rw [on_mark D _ _ _ hi,on_mark D _ _ _ hi]
      by_cases s₁ : l < tau p D.rest s u
      · simp [s₁,not_le.mpr s₁,Option.isSome_iff_ne_none,hi]
      · simp [s₁,le_of_not_gt s₁,Option.isSome_iff_ne_none,hi]

private theorem incl_level (h : Row p n e) {s t : Lab p.length} {u v : Lab e.length}
    (hs : incl s t = true) (hu : incl u v = true) :
    levF p e s u ≤ levF p e t v := by
  have := (size_inc p (padded h).pp _ _ (of_decide_eq_true hs)).1
  have := (size_inc e (padded h).pe _ _ (of_decide_eq_true hu)).1
  unfold levF
  omega

private theorem lift_eq {A : Type} (g : Bool × Bool → A) (q : Prop)
    (u v : Fin D.rest.length → Option A) :
    liftOpt D g q u = liftOpt D g q v ↔ u = v := by
  constructor
  · intro z
    simpa only [keep_lift] using congrArg (keep D) z
  · exact congrArg _

private theorem rule_expand (h : Row p n D.rest) (l : ℕ)
    (lb : l < rk p n D.rest) (nz : ∃ i, I i ≠ none)
    {x y : MVx p.length n.length D.rest.length}
    (hx : VVQAux.Valid p n D.rest x) (hy : VVQAux.Valid p n D.rest y) :
    L40VVQ.rule p n e (expandN D l x) (expandN D l y) = true ↔
      L40VVQ.rule p n D.rest x y = true := by
  classical
  have endEq (t : ℕ) : shift l (L40VVQ.capU e I) t = rk p n e ↔ t = rk p n D.rest := by
    convert shift_eq l (L40VVQ.capU e I) t (rk p n D.rest) using 2
    rw [rank D]
    simp [shift,lb]
  cases x with
  | T t v => exact (no_T h _ _ hx).elim
  | F s u =>
    cases y with
    | T t v => exact (no_T h _ _ hy).elim
    | D => rfl
    | F s' u' =>
      have ff := @incl_level p n D.rest h s s' u u'
      have gg := @incl_level p n D.rest h s' s u' u
      simp only [expandN,L40VVQ.rule,F_pos,shift_eq,Bool.and_eq_true,Bool.or_eq_true,
        Bool.not_eq_true',decide_eq_false_iff_not,inclBool D nz]
      grind only
  | D s u t v =>
    cases y with
    | T t' v' => exact (no_T h _ _ hy).elim
    | F s' u' =>
      simp only [expandN,L40VVQ.rule,F_pos,D_pos,shift_le,Bool.and_eq_true,decide_eq_true_eq,inclBool D nz]
      grind only
    | D s' u' t' v' =>
      have nzT : 0 < tau p D.rest s u := by
        unfold tau
        rw [total_size p s ((validD0 h ..).mp hx).1]
        have := (padded h).bp
        omega
      have nzB : shift l (L40VVQ.capU e I) (tau p D.rest s u) ≠ 0 := by
        unfold shift; omega
      simp only [expandN,L40VVQ.rule,D_pos,nzT.ne',nzB,decide_false,Bool.false_and,Bool.or_false,
        Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,shift_lt,endEq,inclBool D nz]
      by_cases a : tau p D.rest s u = rk p n D.rest
      · by_cases b : tau p D.rest s' u' = rk p n D.rest
        · simp only [a,b,lift_eq,lt_irrefl,false_and,false_or,true_and]
        · simp only [a,b,false_and,and_false,or_false,true_and]
          grind only
      · simp only [a,false_and,or_false]
        grind only

private theorem project_valid0 (h : Row p n e) (hs : Row p n D.rest) (l : ℕ)
    (lb : l + 2 ≤ rk p n D.rest) {x : MVx p.length n.length e.length}
    (hx : VVQAux.Valid p n e x) (out : L40VVQ.capN p n e l I x = true) :
    VVQAux.Valid p n D.rest (projectN D x) := by
  cases x with
  | T t v => exact (no_T h _ _ hx).elim
  | D s u t v =>
    obtain ⟨st,tt,sp⟩ := (validD0 h ..).mp hx
    exact (validD0 hs ..).mpr ⟨st,tt,fun j => sp (D.idx j).val⟩
  | F s u =>
    obtain ⟨odd,b⟩ := (validF0 h ..).mp hx
    apply (validF0 hs ..).mpr ⟨odd,?_⟩
    have R := rank (p := p) (n := n) D
    simp only [L40VVQ.capN,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,avoids_iff,ori_iff] at out
    rcases out with ⟨le,empty⟩ | ⟨le,full⟩
    · have eq := recover_size (q := False) D Prod.fst (u := u) (by simpa using empty)
      simp only [if_false,add_zero] at eq
      unfold levF at *
      omega
    · have eq := recover_size (q := True) D Prod.fst (u := u) (by simpa using full)
      simp only [if_true] at eq
      unfold levF at *
      omega

private theorem C_N_edge0 (hs : Row p n D.rest) (nz : ∃ i, I i ≠ none) (l : ℕ)
    (k : Fin (rk p n D.rest+1)) (J : Item D.rest.length) (hk : k.val ≤ l)
    (x : MVx p.length n.length D.rest.length) (hx : VVQAux.Valid p n D.rest x) :
    L40VVQ.qadj p n e (expand D l (.C k J)) (expand D l (.N x)) = true ↔
    L40VVQ.capN p n D.rest k.val J x = true := by
  classical
  let hot := l < L40VVQ.beta D.rest k.val J
  have inclO (hot q : Prop) (u : Lab D.rest.length) :
      L40VVQ.orientIn (liftOpt D id hot J) (liftOpt D Prod.fst q u) = true ↔
        L40VVQ.orientIn J u = true ∧ (hot → q) := by
    simpa only [L40VVQ.orientIn,decide_eq_true_eq,InclBy] using
      incl_by D nz Prod.fst id Prod.fst (fun _ => rfl) hot q J u
  have inclH (hot q : Prop) (u : Lab D.rest.length) :
      L40VVQ.halfIn (liftOpt D id hot J) (liftOpt D Prod.snd q u) = true ↔
        L40VVQ.halfIn J u = true ∧ (hot → q) := by
    simpa only [L40VVQ.halfIn,decide_eq_true_eq,InclBy] using
      incl_by D nz Prod.snd id Prod.snd (fun _ => rfl) hot q J u
  have away (g : Bool × Bool → Bool) (hot q : Prop) (u : Lab D.rest.length) :
      L40VVQ.avoids (liftOpt D id hot J) (liftOpt D g q u) = true ↔
        L40VVQ.avoids J u = true ∧ ¬ (hot ∧ q) := by
    simpa only [L40VVQ.avoids,decide_eq_true_eq,DisjLab] using disj_lab D nz id g hot q J u
  cases x with
  | F s u =>
    simp only [expand,expandN,L40VVQ.qadj,L40VVQ.capN,start_eq,C_pos,F_pos,
      Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,shift_before hk,shift_le,away,inclO]
    grind only
  | T t v => exact (no_T hs _ _ hx).elim
  | D s u t v =>
    simp only [expand,expandN,L40VVQ.qadj,L40VVQ.capN,start_eq,C_pos,D_pos,
      Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,shift_before hk,shift_le,inclO,inclH]
    grind only

private theorem expand_edge0 (h : Row p n e) (hs : Row p n D.rest) (nz : ∃ i, I i ≠ none)
    (l : ℕ) (lb : l < rk p n D.rest) (x : V p n D.rest) (hx : x ∈ cutoffV p n D.rest l)
    (y : V p n D.rest) (hy : y ∈ cutoffV p n D.rest l) (ne : x ≠ y) :
    L40VVQ.qadj p n e (expand D l x) (expand D l y) = true ↔ L40VVQ.qadj p n D.rest x y = true := by
  cases x with
  | N x =>
    cases y with
    | N y =>
      simp only [expand,L40VVQ.qadj,Bool.or_eq_true]
      exact or_congr (rule_expand D hs l lb nz (memCut.mp hx).1 (memCut.mp hy).1)
        (rule_expand D hs l lb nz (memCut.mp hy).1 (memCut.mp hx).1)
    | C k K => exact C_N_edge0 D hs nz l k K (cut_start D hy) x (memCut.mp hx).1
  | C j J =>
    cases y with
    | N y => exact C_N_edge0 D hs nz l j J (cut_start D hx) y (memCut.mp hy).1
    | C k K => exact C_C_edge D nz l j k J K (cut_start D hx) (cut_start D hy)

private theorem parity0 {x : MVx p.length n.length e.length} (hx : VVQAux.Valid p n e x) :
    position p n e x % 2 = 0 := by
  cases x with
  | F s u =>
    simp only [VVQAux.Valid,L40VVQ.isVx,Bool.and_eq_true] at hx
    exact (of_decide_eq_true hx.1.1).1
  | T t v =>
    simp only [VVQAux.Valid,L40VVQ.isVx,Bool.and_eq_true] at hx
    exact (of_decide_eq_true hx.1.1).1
  | D s u t v =>
    simp only [VVQAux.Valid,L40VVQ.isVx,Bool.and_eq_true] at hx
    exact (of_decide_eq_true hx.2).1

private theorem expandN_out0 (hs : Row p n D.rest) {l : ℕ} (lp : l%2 = 0)
    {x : MVx p.length n.length D.rest.length} (hx : VVQAux.Valid p n D.rest x) :
    L40VVQ.capN p n e l I (expandN D l x) = true := by
  classical
  have sides := window_side (w := L40VVQ.capU e I) lp (parity0 hx)
  cases x with
  | F s u =>
    change _ ∧ _ at sides
    simp only [position] at sides
    simp only [expandN,L40VVQ.capN,F_pos,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      avoids_iff,ori_iff,L40VVQ.beta]
    by_cases late : l < levF p D.rest s u
    · exact Or.inr ⟨sides.2 late,fun i hi => by simp [on_mark D _ _ _ hi,late]⟩
    · exact Or.inl ⟨sides.1 (le_of_not_gt late),fun i hi => by simp [on_mark D _ _ _ hi,late]⟩
  | T t v => exact (no_T hs _ _ hx).elim
  | D s u t v =>
    simp only [position] at sides
    simp only [expandN,L40VVQ.capN,D_pos,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      ori_iff,half_iff,L40VVQ.beta]
    by_cases late : l < tau p D.rest s u
    · exact Or.inl ⟨sides.2 late,fun i hi => by simp [on_mark D _ _ _ hi,late]⟩
    · exact Or.inr ⟨sides.1 (le_of_not_gt late),fun i hi => by simp [on_mark D _ _ _ hi,le_of_not_gt late]⟩

private theorem project_inv0 (h : Row p n e) (hs : Row p n D.rest) (l : ℕ)
    {x : MVx p.length n.length e.length} (hx : VVQAux.Valid p n e x) (out : L40VVQ.capN p n e l I x = true) :
    expandN D l (projectN D x) = x := by
  classical
  cases x with
  | F s u =>
    simp only [L40VVQ.capN,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,avoids_iff,ori_iff] at out
    apply congrArg (MVx.F s)
    change liftOpt D Prod.fst (l < levF p D.rest s (keep D u)) (keep D u) = u
    apply reconstruct
    rcases out with ⟨le,empty⟩ | ⟨le,full⟩
    · have sz := recover_size (q := False) D Prod.fst (u := u) (by simpa using empty)
      have early : ¬l < levF p D.rest s (keep D u) := by simp only [if_false,add_zero] at sz; unfold levF at *; omega
      simpa [early] using empty
    · have sz := recover_size (q := True) D Prod.fst (u := u) (by simpa using full)
      have late : l < levF p D.rest s (keep D u) := by simp only [if_true] at sz; unfold levF L40VVQ.beta at *; omega
      simpa [late] using full
  | T t v => exact (no_T h _ _ hx).elim
  | D s u t v =>
    have split := ((validD0 h ..).mp hx).2.2
    simp only [L40VVQ.capN,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,ori_iff,half_iff] at out
    let p' := tau p D.rest s (keep D u)
    change MVx.D s (liftOpt D Prod.fst (l < p') (keep D u)) t (liftOpt D Prod.snd (p' ≤ l) (keep D v)) = _
    rcases out with ⟨le,full⟩ | ⟨le,full⟩
    · have sz := recover_size (q := True) D Prod.fst (u := u) (by simpa using full)
      have late : l < p' := by simp only [if_true] at sz; unfold p' tau L40VVQ.beta at *; omega
      have empty (i) (hi : I i ≠ none) : v i = none := by
        have hh := split i
        rw [full i hi] at hh
        have is : (I i).isSome = true := Option.isSome_iff_ne_none.mpr hi
        simp only [Option.isSome_map,is] at hh
        cases he : v i <;> simp_all
      rw [reconstruct D _ (l < p') u (by simpa [late] using full),
        reconstruct D _ (p' ≤ l) v (by simpa [not_le.mpr late] using empty)]
    · have empty (i) (hi : I i ≠ none) : u i = none := by
        have hh := split i
        rw [full i hi] at hh
        have is : (I i).isSome = true := Option.isSome_iff_ne_none.mpr hi
        simp only [Option.isSome_map,is] at hh
        cases he : u i <;> simp_all
      have sz := recover_size (q := False) D Prod.fst (u := u) (by simpa using empty)
      have early : p' ≤ l := by simp only [if_false,add_zero] at sz; unfold p' tau at *; omega
      rw [reconstruct D _ (l < p') u (by simpa [not_lt.mpr early] using empty),
        reconstruct D _ (p' ≤ l) v (by simpa [early] using full)]

private theorem cap_image0 (h : Row p n e) (hs : Row p n D.rest)
    (l : Fin (rk p n e+1)) (lv : L40VVQ.isVx p n e (.C l I) = true)
    (k : Fin (rk p n D.rest+1)) (J : Item D.rest.length) (mem : L40VVQ.VVx.C k J ∈ cutoffV p n D.rest l.val) :
    expand D l.val (.C k J) ∈ selectV p n e (outerV l.val I) := by
  classical
  obtain ⟨lp,vb,ni⟩ := (cap_fit0 h ..).mp lv
  obtain ⟨kv,whereK⟩ := memCut.mp mem
  obtain ⟨kp,kb,nj⟩ := (cap_fit0 hs ..).mp kv
  let b := L40VVQ.beta D.rest k.val J
  let hot := l.val < b
  let K := liftOpt D id hot J
  have kp' := start_eq D k
  have bp := C_pos D l.val k.val J
  change L40VVQ.beta e k.val K = shift l.val (L40VVQ.capU e I) b at bp
  have even : b % 2 = 0 := by
    have eq := kv
    simp only [L40VVQ.isVx,Bool.and_eq_true] at eq
    exact (of_decide_eq_true eq.1.2).1
  have sides := window_side (w := L40VVQ.capU e I) lp even
  have cap : L40VVQ.isVx p n e (.C (Inner.put (rk p n e) k.val) K) = true := by
    apply (cap_fit0 h ..).mpr
    rw [kp',bp]
    refine ⟨kp,?_,?_⟩
    · have rr := rank (p := p) (n := n) D
      change b ≤ rk p n D.rest at kb
      unfold shift; split_ifs <;> omega
    · obtain ⟨j,hj⟩ := nj
      exact ⟨(D.idx j).val,fun z => hj ((congrFun (keep_lift D id hot J) j).symm.trans z)⟩
  refine memSelect.mpr ⟨cap,?_⟩
  change cleft e (Inner.put (rk p n e) k.val).val K l.val I ∨
    ((Inner.put (rk p n e) k.val).val = 0 ∧ cin e l.val I (Inner.put (rk p n e) k.val).val K)
  rw [kp']
  by_cases act : l.val < b
  · have zero : k.val = 0 := whereK.resolve_right (not_le.mpr act)
    refine Or.inr ⟨zero,by rw [zero]; omega,?_,extension_on.mpr ?_,extra_item D J nj⟩
    · rw [bp]; exact sides.2 act
    · intro i hi; simp [K,on_mark D _ _ _ hi, hot,act]
  · exact Or.inl ⟨by rw [bp]; exact sides.1 (le_of_not_gt act),
      disjoint_on.mpr (fun i hi => by simp [K,on_mark D _ _ _ hi,hot,act])⟩

private theorem cap_preimage0 (h : Row p n e) (hs : Row p n D.rest)
    (l : Fin (rk p n e+1)) (lv : L40VVQ.isVx p n e (.C l I) = true)
    (t : Fin (rk p n e+1)) (J : Item e.length) (hm : L40VVQ.VVx.C t J ∈ selectV p n e (outerV l.val I)) :
    ∃ y ∈ cutoffV p n D.rest l.val, expand D l.val y = .C t J := by
  classical
  obtain ⟨vvalid,vouter⟩ := memSelect.mp hm
  obtain ⟨tp,tb,nj⟩ := (cap_fit0 h ..).mp vvalid
  obtain ⟨lp,lb,ni⟩ := (cap_fit0 h ..).mp lv
  have rkEq := rank (p := p) (n := n) D
  have lbound : l.val + 2 ≤ rk p n D.rest := by unfold L40VVQ.beta at lb; omega
  have tbound : t.val ≤ rk p n D.rest := by
    rcases vouter with left | ⟨zero,_⟩
    · have a := left.1; unfold L40VVQ.beta at a; omega
    · omega
  let k : Fin (rk p n D.rest+1) := ⟨t.val,by omega⟩
  let K := keep D J
  let b := L40VVQ.beta D.rest t.val K
  have idx : Inner.put (rk p n e) k.val = t := Fin.ext (start_eq D k)
  have get (q : Prop) [Decidable q] (agree : ∀ i, I i ≠ none → J i = if q then (I i).map id else none) :
      L40VVQ.beta e t.val J = b + (if q then L40VVQ.capU e I else 0) := by
    have ww := weight_lift D id q (keep D J)
    rw [reconstruct D id q J agree] at ww
    change L40VVQ.capU e J = L40VVQ.capU D.rest K + _ at ww
    dsimp only [b,L40VVQ.beta]; omega
  have assemble (nz : ∃ j, K j ≠ none) (ub : b ≤ rk p n D.rest) (stage : k.val = 0 ∨ b ≤ l.val)
      (ag : ∀ i, I i ≠ none → J i = if l.val < b then (I i).map id else none) :
      ∃ y ∈ cutoffV p n D.rest l.val, expand D l.val y = .C t J :=
    ⟨.C k K,memCut.mpr ⟨(cap_fit0 hs ..).mpr ⟨tp,ub,nz⟩,stage⟩,
      congrArg₂ L40VVQ.VVx.C idx (reconstruct D id _ J ag)⟩
  rcases vouter with ⟨left,sep⟩ | ⟨zt,lo,hi,ij,ne⟩
  · have clear := disjoint_on.mp sep
    have small := get False (by simpa using clear)
    simp only [if_false,add_zero] at small
    have nz : ∃ j, K j ≠ none := by
      obtain ⟨i,hi⟩ := nj
      have keepI : I i = none := (sep i).resolve_left hi
      exact ⟨D.idx.symm ⟨i,keepI⟩,by simpa [K,keep] using hi⟩
    have early : b ≤ l.val := small ▸ left
    exact assemble nz (by omega) (Or.inr early) (by simpa [not_lt.mpr early] using clear)
  · have agree := extension_on.mp ij
    have large := get True (by simpa using agree)
    simp only [if_true] at large
    have late : l.val < b := by
      change l.val + L40VVQ.capU e I + 2 ≤ L40VVQ.beta e t.val J at hi
      omega
    exact assemble (survives D ne ij) (by omega) (Or.inl zt) (by simpa [late] using agree)

private theorem outer_CM0 (row : Row p n e) (l : Fin (rk p n e+1))
    (lv : L40VVQ.isVx p n e (.C l I) = true) {d : ℤ}
    (ih : CMADMAux.CMdim (flag (cutoffV p n D.rest l.val) (L40VVQ.qadj p n D.rest)) d) :
    CMADMAux.CMdim (flag (selectV p n e (outerV l.val I)) (L40VVQ.qadj p n e)) d := by
  classical
  let h := row
  let hs := VVQ0Aux.preserves D row
  obtain ⟨lp,lb,ni⟩ := (cap_fit0 h ..).mp lv
  have r := rank (p := p) (n := n) D
  have b : l.val + 2 ≤ rk p n D.rest := by unfold L40VVQ.beta at lb; omega
  letI : Nonempty (V p n D.rest) := ⟨.N (.F (fun _ => none) (fun _ => none))⟩
  refine flag_chart (A := selectV p n e (outerV l.val I)) (B := cutoffV p n D.rest l.val)
    (r := L40VVQ.qadj p n e) (s := L40VVQ.qadj p n D.rest) (expand D l.val) ?_
    (fun x _ y _ => expand_inj D _ x y) (expand_edge0 D h hs ni l.val (by omega)) ih
  intro x
  constructor
  · intro hx
    cases x with
    | C t J => exact cap_preimage0 D h hs l lv t J hx
    | N x =>
      obtain ⟨vv,adj⟩ := memSelect.mp hx
      exact ⟨.N (projectN D x),memCut.mpr ⟨project_valid0 D h hs l.val b vv adj,trivial⟩,
        congrArg L40VVQ.VVx.N (project_inv0 D h hs l.val vv adj)⟩
  · rintro ⟨y,hy,rfl⟩
    cases y with
    | C k J => exact cap_image0 D h hs l lv k J hy
    | N x =>
      have vv := (memCut.mp hy).1
      exact memSelect.mpr ⟨valid_expandN0 D h hs l.val vv,expandN_out0 D hs lp vv⟩

end Collapse

theorem stages_of_base (baseCM : ∀ p n e, Row p n e → CMADMAux.CMdim (VVQAux.base p n e)
    (((p.length/2 : ℕ) : ℤ) + ((n.length/2 : ℕ) : ℤ) + (e.length : ℤ)))
    (p n e : List ℕ) (row : Row p n e) (S : Finset (V p n e))
    (init : Initial (baseVerts p n e) (laterVerts p n e) (keyV p n e) S) :
    CMADMAux.CMdim (flag S (L40VVQ.qadj p n e))
      (((p.length/2 : ℕ) : ℤ) + ((n.length/2 : ℕ) : ℤ) + (e.length : ℤ)) := by
  classical
  let h := row
  refine stage_induction (B := baseVerts p n e) (T := laterVerts p n e) (key := keyV p n e)
    (r := L40VVQ.qadj p n e) (baseCM p n e row) (fun _ hx _ hy _ eq => tied_false0 h hx hy eq) ?_ S init
  intro v hv nb
  obtain ⟨valid,later⟩ := memLater.mp hv
  cases v with
  | N x => exact (later trivial).elim
  | C l I =>
    let D := Deletion.row e I
    have small := stages_of_base baseCM p n D.rest (preserves D row) (cutoffV p n D.rest l.val) (cut_init _)
    have ip := inside_cm0 row l I valid
    have op := Collapse.outer_CM0 D row l valid small
    have cm := flag_split (parts_disjoint0 h l.val I)
      (fun _ hx _ hy => parts_cross0 h _ I (memSelect.mp hx).2 (memSelect.mp hy).2) ip op
    have cnt := Deletion.card_rest D
    rw [show keyV p n e (.C l I) = sortKey e l.val I from rfl,neighbor_parts0 h l I later]
    convert cm using 1 <;> omega
termination_by e.length
decreasing_by
  exact deletion_shortens (Deletion.row e I) (((cap_fit0 h l I).mp valid).2.2)

/-- Use every odd F-label, including the labels at the midpoint of a top edge. -/
private def wideN : MVx a b c → Prop
  | .F s _ => count s % 2 = 1
  | .T s _ => count s % 2 = 1
  | .D s u t v => Total s ∧ Total t ∧ Split u v

private def wideV {M : ℕ} : L40VVQ.VVx a b c M → Prop
  | .N x => wideN x
  | .C _ I => ∃ i, I i ≠ none

private abbrev Wide (p n e : List ℕ) (x : V p n e) := wideV x ∧ atBase x

private noncomputable def wideVerts (p n e : List ℕ) : Finset (V p n e) := by
  classical exact Finset.univ.filter (Wide p n e)

private noncomputable def compV {M : ℕ} (x y : L40VVQ.VVx a b c M) : Bool :=
  pLe (baseMap x) (baseMap y) || pLe (baseMap y) (baseMap x)

private theorem wideF (h : Row p n e) (t : Lab p.length) (v : Lab e.length) :
    wideN (.F (b := n.length) t v) ↔ isF 1 (phi (.F (b := n.length) t v)) = true := by
  change count t % 2 = 1 ↔ _
  have nonempty : count t % 2 = 1 → (∀ i, t i = none) → False := by
    intro odd empty
    simp [count, empty] at odd
  have range : ∀ z, z = none ∨ fe z = .o false ∨ fe z = .o true := by decide
  simp [phi, isF, fo_range, fo_zero, fe_bot, support_count, range]
  intro odd
  exact Or.inl (Classical.not_forall.mp (nonempty odd))

private theorem wideT (h : Row p n e) (t : Lab n.length) (v : Lab e.length) :
    wideN (.T (a := p.length) t v) ↔ isT 1 (phi (.T (a := p.length) t v)) = true := by
  change count t % 2 = 1 ↔ _
  have nonempty : count t % 2 = 1 → (∀ i, t i = none) → False := by
    intro odd empty
    simp [count, empty] at odd
  have range : ∀ z, z = none ∨ te z = .h false ∨ te z = .h true := by decide
  simp [phi, isT, tn_range, tn_top, te_top, support_count, range]
  intro odd
  exact Or.inl (Classical.not_forall.mp (nonempty odd))

private theorem kindW {x : MVx p.length n.length e.length} (h : Row p n e)
    (hx : wideN x) : CMADMAux.HasKind 1 1 true (phi x) (tag x) := by
  cases x with
  | F s u => exact (wideF h s u).mp hx
  | T t v => exact (wideT h t v).mp hx
  | D s u t v =>
    obtain ⟨hs,ht,_⟩ := hx
    exact labelD hs ht

private theorem wide_tag_le {x y : MVx p.length n.length e.length} (h : Row p n e)
    (hx : wideN x) (hy : wideN y) (hl : pLe (phi x) (phi y) = true) :
    tag x ≤ tag y := CMADMAux.kinds_mono (adm0 h) (kindW h hx) (kindW h hy) hl

private theorem recover_wide (h : Row p n e) {x : MVx p.length n.length e.length}
    (hx : wideN x) : recover (tag x) (phi x) = x := by
  have po : ∀ s, readW (fo s) = s := by decide
  have no : ∀ s, readW (tn s) = s := by decide
  have ev : ∀ s, readO (fe s) = s := by decide
  have eh : ∀ s, readH (te s) = s := by decide
  have d₁ : ∀ s t : Option Bool, s.isSome ≠ t.isSome → readO (de s t) = s := by decide
  have d₂ : ∀ s t : Option Bool, s.isSome ≠ t.isSome → readH (de s t) = t := by decide
  cases x with
  | F s u => simp [recover, tag, phi, po, ev]
  | T t v => simp [recover, tag, phi, no, eh]
  | D s u t v =>
    have hs : Split u v := hx.2.2
    simp [recover, tag, phi, po, no, fun i => d₁ _ _ (hs i), fun i => d₂ _ _ (hs i)]

private theorem wide_phi_inj (h : Row p n e) {x y : MVx p.length n.length e.length}
    (hx : wideN x) (hy : wideN y) (eq : phi x = phi y) : x = y := by
  have refl := (CMADMAux.coordinateOrder ..).le_refl (phi x)
  have tl := wide_tag_le h hx hy (by rwa [← eq])
  have tr := wide_tag_le h hy hx (by rwa [← eq])
  rw [← recover_wide h hx, ← recover_wide h hy, le_antisymm tl tr, eq]

private theorem wide_kind (h : Row p n e) {x : V p n e} (hx : Wide p n e x) :
    CMADMAux.HasKind 1 1 true (baseMap x) (baseKind x) := by
  cases x with
  | N x => exact kindW h hx.1
  | C al I =>
    have eq : al = 0 := Fin.ext hx.2
    subst al
    exact ⟨rfl, (cap_label I).mpr hx.1⟩

private theorem wide_inj (h : Row p n e) {x y : V p n e} (hx : Wide p n e x)
    (hy : Wide p n e y) (eq : baseMap x = baseMap y) : x = y := by
  have k : baseKind x = baseKind y := by
    have r := (CMADMAux.coordinateOrder ..).le_refl (baseMap x)
    apply le_antisymm
    · exact CMADMAux.kinds_mono (adm0 h) (wide_kind h hx) (wide_kind h hy) (by rwa [← eq])
    · exact CMADMAux.kinds_mono (adm0 h) (wide_kind h hy) (wide_kind h hx) (by rwa [← eq])
  cases x with
  | N x =>
    cases y with
    | N y => exact congrArg _ (wide_phi_inj h hx.1 hy.1 eq)
    | C al I => cases x <;> norm_num [baseKind, BASEMSAux.tag] at k
  | C al I =>
    cases y with
    | N y => cases y <;> norm_num [baseKind, BASEMSAux.tag] at k
    | C al' J =>
      have eqal : al = al' := Fin.ext (hx.2.trans hy.2.symm)
      have f : (fun i => itemCoord (I i)) = (fun i => itemCoord (J i)) := (El.mk.inj eq).2.2
      have read : ∀ s, readItem (itemCoord s) = s := by decide
      have ij : I = J := funext fun i => by simpa only [read] using congrArg readItem (congrFun f i)
      cases eqal
      cases ij
      rfl

private theorem wide_onto (h : Row p n e) {y : El p.length n.length e.length}
    (hy : y ∈ famP _ _ _ 1 1 true) :
    ∃ x, Wide p n e x ∧ baseMap x = y := by
  cases y with
  | mk po no pe =>
    simp only [famP, Finset.mem_filter, Finset.mem_univ, true_and, Bool.true_and, Bool.or_eq_true] at hy
    rcases hy with ((hf | hc) | hd) | ht
    · let x : MVx p.length n.length e.length := .F (fun i => readW (po i)) (fun i => readO (pe i))
      have raw := hf
      simp only [isF, Bool.and_eq_true, decide_eq_true_eq] at raw
      have r₁ : ∀ w, w ≠ .T → fo (readW w) = w := by decide
      have r₂ : ∀ w, (w = .bot ∨ ∃ b, w = .o b) → fe (readO w) = w := by decide
      have eq : phi x = .mk po no pe := by
        apply mkEq
        · exact funext fun i => r₁ _ (raw.1.1.1.1 i)
        · exact funext fun i => (raw.1.1.2 i).symm
        · exact funext fun i => r₂ _ (raw.1.2 i)
      exact ⟨.N x, ⟨(wideF h ..).mpr (eq.symm ▸ hf), trivial⟩, eq⟩
    · have raw := hc
      simp only [isCap, Bool.and_eq_true, decide_eq_true_eq] at raw
      let I : Item e.length := fun i => readItem (pe i)
      have read : ∀ w, (w = .bot ∨ ∃ x y, w = .i x y) → itemCoord (readItem w) = w := by decide
      have eq : capMap I = .mk po no pe := mkEq
        (funext fun i => (raw.1.1.1 i).symm) (funext fun i => (raw.1.1.2 i).symm)
        (funext fun i => read _ (raw.1.2 i))
      exact ⟨.C 0 I, ⟨(cap_label I).mp (eq.symm ▸ hc), rfl⟩, eq⟩
    · simp only [isD, Bool.and_eq_true, decide_eq_true_eq] at hd
      have r₁ : ∀ w, (∃ b, w = .s b) → fo (readW w) = w := by decide
      have r₂ : ∀ w, (∃ b, w = .s b) → tn (readW w) = w := by decide
      have r₃ : ∀ w, (∃ b, w = .h b ∨ w = .o b) → de (readO w) (readH w) = w := by decide
      have sign : ∀ w, (∃ b, w = .s b) → (readW w).isSome = true := by decide
      have sides : ∀ w, (∃ b, w = .h b ∨ w = .o b) → (readO w).isSome ≠ (readH w).isSome := by decide
      refine ⟨.N (.D (fun i => readW (po i)) (fun i => readO (pe i))
        (fun i => readW (no i)) (fun i => readH (pe i))), ⟨?_, trivial⟩, ?_⟩
      · exact ⟨fun i => sign _ (hd.1.1 i), fun i => sign _ (hd.1.2 i), fun i => sides _ (hd.2 i)⟩
      · exact mkEq (funext fun i => r₁ _ (hd.1.1 i))
          (funext fun i => r₂ _ (hd.1.2 i)) (funext fun i => r₃ _ (hd.2 i))
    · let x : MVx p.length n.length e.length := .T (fun i => readW (no i)) (fun i => readH (pe i))
      have raw := ht
      simp only [isT, Bool.and_eq_true, decide_eq_true_eq] at raw
      have r₁ : ∀ w, w ≠ .z → tn (readW w) = w := by decide
      have r₂ : ∀ w, (w = .top ∨ ∃ b, w = .h b) → te (readH w) = w := by decide
      have eq : phi x = .mk po no pe := by
        apply mkEq
        · exact funext fun i => (raw.1.1.1.1 i).symm
        · exact funext fun i => r₁ _ (raw.1.1.1.2 i)
        · exact funext fun i => r₂ _ (raw.1.2 i)
      exact ⟨.N x, ⟨(wideT h ..).mpr (eq.symm ▸ ht), trivial⟩, eq⟩

private theorem full_model (h : Row p n e) :
    CMADMAux.CMdim (flag (wideVerts p n e) compV)
      (((p.length/2 : ℕ) : ℤ) + ((n.length/2 : ℕ) : ℤ) + (e.length : ℤ)) := by
  classical
  have mem {x : V p n e} : x ∈ wideVerts p n e ↔ Wide p n e x := by simp [wideVerts]
  let P := famP p.length n.length e.length 1 1 true
  let f (y : El p.length n.length e.length) : V p n e :=
    if hy : y ∈ P then (wide_onto h hy).choose else .N (.F (fun _ => none) (fun _ => none))
  have inv {y} (hy : y ∈ P) : Wide p n e (f y) ∧ baseMap (f y) = y := by
    simpa only [f,dif_pos hy] using (wide_onto h hy).choose_spec
  let r (v w : El p.length n.length e.length) := pLe v w || pLe w v
  have eq : flag P r = DeltaP p.length n.length e.length 1 1 true := by
    ext C
    rw [mem_flag,VVQAux.memDelta]
    constructor
    · rintro ⟨sub,cl⟩
      refine ⟨fun x hx => sub hx,fun x hx y hy => ?_⟩
      by_cases z : x = y
      · subst y; exact Or.inl ((CMADMAux.coordinateOrder ..).le_refl _)
      · simpa only [r,Bool.or_eq_true] using cl x hx y hy z
    · rintro ⟨sub,cl⟩
      refine ⟨fun x hx => sub x hx,fun x hx y hy _ => ?_⟩
      simpa only [r,Bool.or_eq_true] using cl x hx y hy
  letI : Nonempty (El p.length n.length e.length) := ⟨.mk (fun _ => .z) (fun _ => .z) (fun _ => .bot)⟩
  apply flag_chart (B := P) (s := r) f
  · intro x
    rw [mem]
    constructor
    · intro hx
      have m : baseMap x ∈ P := CMADMAux.mem_famP_iff.mpr ⟨_,wide_kind h hx⟩
      exact ⟨_,m,wide_inj h (inv m).1 hx (inv m).2⟩
    · rintro ⟨y,hy,rfl⟩
      exact (inv hy).1
  · intro y hy z hz he
    rw [← (inv hy).2,← (inv hz).2,he]
  · intro y hy z hz _
    simp only [compV,(inv hy).2,(inv hz).2,r]
  · rw [eq]
    exact unitProof_CMADM _ _ _ _ _ _ (adm0 h)

section Subdivision

open F1 F10 Finset

variable {X : Type} [LinearOrder X] [Fintype X] {K : Finset (Finset X)}
variable {τ : Finset X} {y : X}

private theorem mem_with_center (ck : IsComplex K) (ht : τ ∈ K)
    (fresh : ∀ S ∈ K, y ∉ S) {C : Finset X} (yc : y ∈ C) :
    C ∈ stellar K τ y ↔ C.erase y ∪ τ ∈ K ∧ ¬ τ ⊆ C.erase y := by
  classical
  have yt := fresh τ ht
  rw [mem_stellar]
  constructor
  · rintro (⟨hc,_⟩ | ⟨a,ha,b,hb,rfl⟩)
    · exact (fresh _ hc yc).elim
    · obtain ⟨bk,dis,un⟩ := (F1.Sphere.mem_link ..).mp hb
      have yb := fresh b bk
      have ya : y ∉ a := fun z => yt (ha.1 z)
      have er : (insert y (a ∪ b)).erase y = a ∪ b := by simp [ya,yb]
      rw [er]
      constructor
      · have eq : a ∪ b ∪ τ = b ∪ τ := by
          ext i
          simp only [mem_union]
          have inc := @ha.1 i
          tauto
        rwa [eq]
      · intro sub
        apply ha.2
        intro i hi
        exact (mem_union.mp (sub hi)).resolve_right (fun h => disjoint_left.mp dis h hi)
  · rintro ⟨hu,nt⟩
    let a := C.erase y ∩ τ
    let b := C.erase y \ τ
    have proper : a ⊂ τ := by
      refine ⟨inter_subset_right,?_⟩
      exact fun z => nt (z.trans inter_subset_left)
    have eq : b ∪ τ = C.erase y ∪ τ := sdiff_union_self_eq_union
    have hb : b ∈ link K τ := (F1.Sphere.mem_link ..).mpr
      ⟨ck.2 _ hu _ (sdiff_subset.trans subset_union_left),sdiff_disjoint,eq ▸ hu⟩
    have ab : a ∪ b = C.erase y := by
      ext x
      simp only [a,b,mem_union,mem_inter,mem_sdiff]
      tauto
    exact Or.inr ⟨a,proper,b,hb,by rw [ab,Finset.insert_erase yc]⟩

private theorem replace_face (ck : IsComplex K) (ht : τ ∈ K) (fresh : ∀ S ∈ K, y ∉ S)
    {C : Finset X} (hc : C ∈ K) (sub : τ ⊆ C) {v : X} (hv : v ∈ τ) :
    insert y (C.erase v) ∈ stellar K τ y := by
  have yc := fresh C hc
  have ne : y ∉ C.erase v := fun h => yc (mem_of_mem_erase h)
  rw [mem_with_center ck ht fresh (mem_insert_self ..)]
  simp only [erase_insert ne]
  refine ⟨ck.2 _ hc _ (union_subset (erase_subset ..) sub),fun h => (mem_erase.mp (h hv)).1 rfl⟩

private theorem dim_stellar (ck : IsComplex K) (ht : τ ∈ K) (htn : τ.Nonempty)
    (fresh : ∀ S ∈ K, y ∉ S) : dim (stellar K τ y) = dim K := by
  classical
  suffices z : (stellar K τ y).sup card = K.sup card by simp only [dim,z]
  apply le_antisymm <;> apply Finset.sup_le
  · intro C hc
    by_cases yc : y ∈ C
    · obtain ⟨un,hole⟩ := (mem_with_center ck ht fresh yc).mp hc
      obtain ⟨v,vt,nv⟩ := not_subset.mp hole
      have ss : insert v (C.erase y) ⊆ C.erase y ∪ τ :=
        insert_subset (mem_union_right _ vt) subset_union_left
      have co := card_le_card ss
      rw [card_insert_of_notMem nv,card_erase_of_mem yc] at co
      have cp := card_pos.mpr (show C.Nonempty from ⟨y,yc⟩)
      exact (show C.card ≤ (C.erase y ∪ τ).card by omega).trans (Finset.le_sup un)
    · exact Finset.le_sup ((F10.Links.mem_stellar_of_not_mem (fun _ _ => F10.mem_stellar) K τ y C yc).mp hc).1
  · intro C hc
    by_cases sub : τ ⊆ C
    · obtain ⟨v,hv⟩ := htn
      have f := replace_face ck ht fresh hc sub hv
      have ne : y ∉ C.erase v := fun h => fresh C hc (mem_of_mem_erase h)
      have sz : (insert y (C.erase v)).card = C.card := by
        rw [card_insert_of_notMem ne,card_erase_of_mem (sub hv)]
        have cp := card_pos.mpr (show C.Nonempty from ⟨v,sub hv⟩)
        omega
      exact sz ▸ (Finset.le_sup (f := card) f)
    · exact Finset.le_sup ((mem_stellar ..).mpr (Or.inl ⟨hc,sub⟩))

private theorem link_replaced (ck : IsComplex K) (ht : τ ∈ K)
    (fresh : ∀ S ∈ K, y ∉ S) {C : Finset X} (hc : C ∈ K) (sub : τ ⊆ C)
    {v : X} (hv : v ∈ τ) :
    link (stellar K τ y) (insert y (C.erase v)) = link K C := by
  classical
  have vc := sub hv
  have yc := fresh C hc
  have vy : v ≠ y := fun z => yc (z ▸ vc)
  have add (T : Finset X) (yt : y ∉ T) :
      (T ∪ insert y (C.erase v)).erase y = T ∪ C.erase v := by
    rw [union_insert]
    exact erase_insert (by simp [yt,yc])
  have un (T : Finset X) : T ∪ C.erase v ∪ τ = T ∪ C := by
    ext x
    simp only [mem_union,mem_erase]
    have imp := @sub x
    by_cases z : x = v
    · subst x; simp [hv,vc]
    · tauto
  ext T
  rw [F1.Sphere.mem_link,F1.Sphere.mem_link]
  constructor
  · rintro ⟨ts,ds,hu⟩
    have yt : y ∉ T := fun hh => disjoint_left.mp ds hh (mem_insert_self ..)
    obtain ⟨big,miss⟩ := (mem_with_center ck ht fresh (mem_union_right T (mem_insert_self ..))).mp hu
    rw [add T yt,un] at big
    rw [add T yt] at miss
    have vt : v ∉ T := by
      intro z
      apply miss
      intro x hx
      by_cases a : x = v
      · exact mem_union_left _ (a ▸ z)
      · exact mem_union_right _ (mem_erase.mpr ⟨a,sub hx⟩)
    refine ⟨ck.2 _ big _ subset_union_left,disjoint_left.mpr ?_, big⟩
    intro x hx c
    have nv : x ≠ v := fun z => vt (z ▸ hx)
    exact disjoint_left.mp ds hx (mem_insert_of_mem (mem_erase.mpr ⟨nv,c⟩))
  · rintro ⟨tk,ds,hu⟩
    have yt := fresh T tk
    have vt : v ∉ T := fun z => disjoint_left.mp ds z vc
    have miss : ¬ τ ⊆ T := fun z => vt (z hv)
    refine ⟨(mem_stellar ..).mpr (Or.inl ⟨tk,miss⟩),disjoint_left.mpr ?_,?_⟩
    · intro x hx hi
      rcases mem_insert.mp hi with rfl | he
      · exact yt hx
      · exact disjoint_left.mp ds hx (mem_of_mem_erase he)
    · rw [mem_with_center ck ht fresh (mem_union_right T (mem_insert_self ..)),add T yt,un]
      exact ⟨hu,fun z => by simpa [vt] using z hv⟩

/-- Reverse stellar subdivision for CM over the integers, including the dimension. -/
theorem unsubdivide (ck : IsComplex K) (ht : τ ∈ K) (htn : τ.Nonempty)
    (fresh : ∀ S ∈ K, y ∉ S) {d : ℤ} (cm : CMADMAux.CMdim (stellar K τ y) d) :
    CMADMAux.CMdim K d := by
  classical
  have iscm : IsCM K := by
    refine ⟨ck,?_⟩
    intro C hc i hi
    by_cases sub : τ ⊆ C
    · obtain ⟨v,hv⟩ := htn
      have cc := replace_face ck ht fresh hc sub hv
      have eq := link_replaced ck ht fresh hc sub hv
      exact eq ▸ cm.2.1.2 _ cc i (eq.symm ▸ hi)
    · have co := (mem_stellar K τ y C).mpr (Or.inl ⟨hc,sub⟩)
      have old := F10.Links.linkOld_of (fun _ _ => F10.mem_stellar) X K τ y ck ht htn fresh C co (fresh C hc)
      by_cases hface : C ∪ τ ∈ K
      · obtain ⟨eq,ft,ne,fr⟩ := old.2.2.2 hface
        have lc := CMADMAux.link_complex ck hc
        have hd := dim_stellar lc ft ne fr
        obtain ⟨iso⟩ := F10.Glueing.stellarHomology_of_mem (fun _ => F10.mem_stellar ..) lc ft ne fr i
        have van := cm.2.1.2 C co i (by rwa [eq,hd])
        rw [eq] at van
        letI := van
        exact iso.symm.injective.subsingleton
      · have eq := old.2.2.1 hface
        exact eq ▸ cm.2.1.2 C co i (eq.symm ▸ hi)
  exact ⟨F10.PureConn.isPure_of_isCM' F10.Stellar.pushFacts _ iscm,iscm,
    (dim_stellar ck ht htn fresh).symm.trans cm.2.2⟩

end Subdivision

private theorem impossible_wideT (h : Row p n e) (t : Lab n.length) (v : Lab e.length) :
    ¬wideN (.T (a := p.length) t v) := by
  rcases h.no with rfl
  simp [wideN,count]

private theorem cap0 (h : Row p n e) (I : Item e.length) :
    L40VVQ.isVx p n e (.C 0 I) = true ↔ ∃ i, I i ≠ none := by
  rw [cap_fit0 h]
  have := size_bound e (ori I)
  have := (padded h).bp
  change (0 % 2 = 0 ∧ 0 + L40VVQ.capU e I + 2 ≤ rk p n e ∧ ∃ i, I i ≠ none) ↔ _
  rw [weight]
  have le : 0 + lsize e (ori I) + 2 ≤ rk p n e := by unfold rk; omega
  exact ⟨fun h => h.2.2,fun ex => ⟨rfl,le,ex⟩⟩

private theorem old_wide (h : Row p n e) {x : V p n e} (hx : BaseValid p n e x) : Wide p n e x := by
  refine ⟨?_,hx.2⟩
  cases x with
  | C l I =>
    have eq : l = 0 := Fin.ext hx.2
    subst l
    exact (cap0 h I).mp hx.1
  | N x =>
    cases x with
    | F s u => exact ((validF0 h ..).mp hx.1).1
    | T t v => exact (no_T h _ _ hx.1).elim
    | D s u t v => exact (validD0 h ..).mp hx.1

private def topN (p n e : List ℕ) :
    MVx p.length n.length e.length → MVx p.length n.length e.length → Prop
  | .D s u t v, .D s' u' t' v' =>
      tau p e s u = rk p n e ∧ tau p e s' u' = rk p n e ∧
      (∃ k, p.get k = 1 ∧ s k ≠ s' k ∧ ∀ j, j ≠ k → s j = s' j) ∧ u = u' ∧ t = t' ∧ v = v'
  | _, _ => False

private def topV (p n e : List ℕ) : V p n e → V p n e → Prop
  | .N x,.N y => topN p n e x y
  | _,_ => False

theorem top_symm {x y : MVx p.length n.length e.length}
    (ht : topN p n e x y) : topN p n e y x := by
  cases x <;> cases y <;> try exact ht.elim
  obtain ⟨a,b,⟨k,sk,diff,rest⟩,u,t,v⟩ := ht
  exact ⟨b,a,⟨k,sk,diff.symm,fun j ne => (rest j ne).symm⟩,u.symm,t.symm,v.symm⟩

private theorem ruleDD0 (h : Row p n e)
    {s s' : Lab p.length} {t t' : Lab n.length} {u u' v v' : Lab e.length}
    (hx : wideN (.D s u t v)) (hy : wideN (.D s' u' t' v'))
    (ne : MVx.D s u t v ≠ .D s' u' t' v') :
    L40VVQ.rule p n e (.D s u t v) (.D s' u' t' v') = true ↔ Rel (.D s u t v) (.D s' u' t' v') ∨ topN p n e (.D s u t v) (.D s' u' t' v') := by
  have sp := hx.2.2
  have sp' := hy.2.2
  have ht' := hy.2.1
  have positive : tau p e s u ≠ 0 := by
    unfold tau
    rw [total_size _ _ hx.1]
    have := (padded h).bp
    omega
  rw [relDD _ _ _ _ _ _ _ _ sp sp']
  simp only [L40VVQ.rule,positive,decide_false,Bool.false_and,Bool.or_false,Bool.or_eq_true,
    Bool.and_eq_true,incl,decide_eq_true_eq,topN]
  apply or_congr _ (by tauto)
  constructor
  · tauto
  · rintro ⟨⟨ps,pu⟩,nt,nv⟩
    refine ⟨⟨⟨⟨?_,ps⟩,pu⟩,nt⟩,nv⟩
    obtain ⟨pLeq,pEq⟩ := size_inc p (padded h).pp _ _ ps
    obtain ⟨eLeq,eEq⟩ := size_inc e (padded h).pe _ _ pu
    unfold tau
    by_contra! rev
    have eqs := pEq (by omega)
    have equ := eEq (by omega)
    have totalInc : ∀ x y : Option Bool, y.isSome → (y = none ∨ y = x) → x = y := by decide
    have sideInc : ∀ f x y : Option Bool, f.isSome ≠ x.isSome → f.isSome ≠ y.isSome →
        (y = none ∨ y = x) → x = y := by decide
    have eqt : t = t' := funext fun i => totalInc _ _ (ht' i) (nt i)
    have eqv : v = v' := funext fun i => sideInc _ _ _ (sp i) (equ.symm ▸ sp' i) (nv i)
    exact ne (by rw [eqs,equ,eqt,eqv])

private theorem edgeFF0 (h : Row p n e) (s s' : Lab p.length) (u u' : Lab e.length)
    (ne : MVx.F (b := n.length) s u ≠ .F s' u') :
    VVQAux.nadj p n e (.F s u) (.F s' u') = true ↔ Comp (.F (b := n.length) s u) (.F s' u') := by
  have nf : ¬ (s = s' ∧ u = u') := fun ⟨a,b⟩ => ne (a ▸ b ▸ rfl)
  have nr : ¬ (s' = s ∧ u' = u) := fun ⟨a,b⟩ => nf ⟨a.symm,b.symm⟩
  have hf := @nested_ne p e (padded h).pp (padded h).pe s s' u u' nf
  have hr := @nested_ne p e (padded h).pp (padded h).pe s' s u' u nr
  simp only [Comp, relFF, VVQAux.nadj, L40VVQ.rule, incl, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, levF, Inc] at *
  grind

private theorem edgeFD0 (h : Row p n e) {a s : Lab p.length} {u f g : Lab e.length} {t : Lab n.length}
    (hx : wideN (.F (b := n.length) a u)) (hy : wideN (.D s f t g)) :
    VVQAux.nadj p n e (.F a u) (.D s f t g) = true ↔ Comp (.F a u) (.D s f t g) := by
  rw [show Comp (.F a u) (.D s f t g) ↔ Rel (.F a u) (.D s f t g) from or_iff_left (fun rev => by have z := wide_tag_le h hy hx rev; norm_num [BASEMSAux.tag] at z), relFD]
  simp only [VVQAux.nadj, L40VVQ.rule, Bool.false_or, Bool.and_eq_true, incl, decide_eq_true_eq]
  unfold levF tau
  constructor
  · tauto
  · rintro ⟨hp,he⟩
    refine ⟨⟨?_,hp⟩,he⟩
    have := (size_inc p (padded h).pp _ _ hp).1
    have := (size_inc e (padded h).pe _ _ he).1
    have := total_size p s hy.1
    have := (padded h).sp
    have := (padded h).wp a
    have : count a % 2 = 1 := hx
    omega

private theorem capN_rel0 (h : Row p n e) (I : Item e.length) {x : MVx p.length n.length e.length}
    (hx : wideN x) :
    L40VVQ.capN p n e 0 I x = true ↔ pLe (capMap I) (phi x) = true := by
  cases x with
  | F s u =>
    have pe : ∀ i t, (itemCoord i).le (fe t) = true ↔ i = none ∨ t = i.map Prod.fst := by decide
    have eq : pLe (capMap I) (phi (.F (b := n.length) s u)) = true ↔ L40VVQ.orientIn I u = true := by
      simp [capMap, phi, CMADMAux.pLe_mk, z_le, pe, L40VVQ.orientIn]
    rw [eq]
    have odds : count s % 2 = 1 := hx
    have := (padded h).wp s
    have bound := orient_size (padded h) I u
    have impossible : ¬ levF p e s u ≤ 0 := by unfold levF; omega
    have no : decide (levF p e s u ≤ 0) = false := decide_eq_false impossible
    simp only [L40VVQ.capN, no, Bool.false_and, Bool.false_or, Bool.or_false,
      L40VVQ.beta, zero_add, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · exact And.right
    · intro ho
      refine ⟨?_,ho⟩
      have := bound ho
      unfold levF
      omega
  | T t v => exact (impossible_wideT h _ _ hx).elim
  | D s u t v =>
    have pe : ∀ i f g, (itemCoord i).le (de f g) = true ↔ i = none ∨ f = i.map Prod.fst := by decide
    have eq : pLe (capMap I) (phi (.D s u t v)) = true ↔ L40VVQ.orientIn I u = true := by
      simp [capMap, phi, CMADMAux.pLe_mk, z_le, pe, L40VVQ.orientIn]
    rw [eq]
    have := total_size _ _ hx.1
    have := (padded h).bp
    have impossible : ¬ tau p e s u ≤ 0 := by unfold tau; omega
    have no : decide (tau p e s u ≤ 0) = false := decide_eq_false impossible
    simp only [L40VVQ.capN, no, Bool.false_and, Bool.false_or, Bool.or_false,
      L40VVQ.beta, zero_add, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · exact And.right
    · intro ho
      refine ⟨?_,ho⟩
      have := orient_size (padded h) I u ho
      unfold tau
      omega

private theorem base_relation (h : Row p n e) {x y : V p n e} (hx : Wide p n e x) (hy : Wide p n e y)
    (ne : x ≠ y) : L40VVQ.qadj p n e x y = true ↔ compV x y = true ∨ topV p n e x y := by
  have cap (I : Item e.length) (z : MVx p.length n.length e.length)
      (hc : Wide p n e (.C 0 I)) (hz : wideN z) :
      L40VVQ.capN p n e 0 I z = true ↔
      pLe (capMap I) (phi z) = true ∨ pLe (phi z) (capMap I) = true := by
    rw [capN_rel0 h I hz,or_iff_left]
    intro rev
    have le := CMADMAux.kinds_mono (adm0 h) (kindW h hz) (wide_kind h hc) rev
    cases z <;> norm_num [baseKind,BASEMSAux.tag] at le
  cases x with
  | C l I =>
    have z : l = 0 := Fin.ext hx.2
    subst l
    cases y with
    | N y => simpa [compV,baseMap,topV,L40VVQ.qadj] using cap I y hx hy.1
    | C k J =>
      have z : k = 0 := Fin.ext hy.2
      subst k
      have z := VVQAux.capcap_rel (padded h) I J (fun eq => ne (congrArg _ eq))
      simpa [compV,topV,baseMap,L40VVQ.qadj,capMap,CMADMAux.pLe_mk,z_le] using z
  | N x =>
    cases y with
    | C l I =>
      have z : l = 0 := Fin.ext hy.2
      subst l
      simpa [compV,baseMap,topV,L40VVQ.qadj,or_comm] using cap I x hy hx.1
    | N y =>
      have nx : x ≠ y := fun eq => ne (congrArg _ eq)
      have xx := hx.1
      have yy := hy.1
      change wideN x at xx
      change wideN y at yy
      simp only [compV,Bool.or_eq_true] at ⊢
      change VVQAux.nadj p n e x y = true ↔ Comp x y ∨ topN p n e x y
      cases x <;> cases y
      · exact by simpa only [topN,or_false] using edgeFF0 h _ _ _ _ nx
      · exact (impossible_wideT h _ _ yy).elim
      · exact by simpa only [topN,or_false] using edgeFD0 h xx yy
      · exact (impossible_wideT h _ _ xx).elim
      · exact (impossible_wideT h _ _ xx).elim
      · exact (impossible_wideT h _ _ xx).elim
      · exact by simpa only [topN,or_false] using VVQAux.edge_flip (edgeFD0 h yy xx)
      · exact (impossible_wideT h _ _ yy).elim
      · simp only [VVQAux.nadj,Bool.or_eq_true,Comp,ruleDD0 h xx yy nx,ruleDD0 h yy xx nx.symm]
        exact ⟨fun h => h.elim (fun a => a.elim (Or.inl ∘ Or.inl) Or.inr)
          (fun a => a.elim (Or.inl ∘ Or.inr) (Or.inr ∘ top_symm)),
          fun h => h.elim (fun a => a.elim (Or.inl ∘ Or.inl) (Or.inr ∘ Or.inl)) (Or.inl ∘ Or.inr)⟩

section IndependentSubdivisions

open F1 F10 Finset

variable {X : Type} [LinearOrder X] [Fintype X]

/-- Face description after subdividing a collection of pairwise non-cofacial edges. -/
private noncomputable def divided (K : Finset (Finset X)) (E : X → Finset X) (S : Finset X) :
    Finset (Finset X) := by
  classical exact univ.filter (fun C =>
    (C ∈ K ∧ ∀ m ∈ S, ¬E m ⊆ C) ∨
    ∃ m ∈ S, m ∈ C ∧ C.erase m ∪ E m ∈ K ∧ ¬E m ⊆ C.erase m)

private theorem mem_divided {K : Finset (Finset X)} {E : X → Finset X} {S : Finset X} {C : Finset X} :
    C ∈ divided K E S ↔ (C ∈ K ∧ ∀ m ∈ S, ¬E m ⊆ C) ∨
    ∃ m ∈ S, m ∈ C ∧ C.erase m ∪ E m ∈ K ∧ ¬E m ⊆ C.erase m := by
  classical simp [divided]

private theorem divided_empty (K : Finset (Finset X)) (E : X → Finset X) :
    divided K E ∅ = K := by ext C; simp [mem_divided]

variable {K : Finset (Finset X)} {E : X → Finset X} {Y : Finset X}

private structure Centers (K : Finset (Finset X)) (E : X → Finset X) (Y : Finset X) : Prop where
  ck : IsComplex K
  face : ∀ m ∈ Y, E m ∈ K
  nonempty : ∀ m ∈ Y, (E m).Nonempty
  fresh : ∀ m ∈ Y, ∀ C ∈ K, m ∉ C
  separate : ∀ m ∈ Y, ∀ z ∈ Y, ∀ C ∈ K, E m ⊆ C → E z ⊆ C → m = z

private theorem divided_fresh (H : Centers K E Y) {S : Finset X} (ss : S ⊆ Y)
    {m : X} (hm : m ∈ Y) (ms : m ∉ S) {C : Finset X} (hc : C ∈ divided K E S) : m ∉ C := by
  rcases mem_divided.mp hc with ⟨kc,_⟩ | ⟨z,zs,_,kc,_⟩
  · exact H.fresh m hm C kc
  · intro mc
    have mz : m ≠ z := fun eq => ms (eq ▸ zs)
    exact H.fresh m hm _ kc (mem_union_left _ (mem_erase.mpr ⟨mz,mc⟩))

private theorem divided_coface (H : Centers K E Y) {S : Finset X} (ss : S ⊆ Y)
    {m : X} (hm : m ∈ Y) (ms : m ∉ S) {C : Finset X} (sub : E m ⊆ C) :
    C ∈ divided K E S ↔ C ∈ K := by
  constructor
  · intro hc
    rcases mem_divided.mp hc with ⟨kc,_⟩ | ⟨z,zs,_,kc,_⟩
    · exact kc
    · have ze := H.fresh z (ss zs) _ (H.face m hm)
      have sm : E m ⊆ C.erase z ∪ E z := fun x hx =>
        mem_union_left _ (mem_erase.mpr ⟨fun eq => ze (eq ▸ hx),sub hx⟩)
      exact (ms ((H.separate m hm z (ss zs) _ kc sm subset_union_right) ▸ zs)).elim
  · intro kc
    exact mem_divided.mpr (Or.inl ⟨kc,fun z zs ze =>
      ms ((H.separate m hm z (ss zs) _ kc sub ze) ▸ zs)⟩)

private theorem divided_insert (H : Centers K E Y) {S : Finset X} (ss : S ⊆ Y)
    {m : X} (hm : m ∈ Y) (ms : m ∉ S) (ck : IsComplex (divided K E S)) :
    divided K E (insert m S) = stellar (divided K E S) (E m) m := by
  classical
  have main := @divided_coface X _ _ K E Y H S ss m hm ms
  have ef := (main (C := E m) Finset.Subset.rfl).mpr (H.face m hm)
  have fr : ∀ C ∈ divided K E S, m ∉ C := fun _ hc => divided_fresh H ss hm ms hc
  ext C
  by_cases mc : m ∈ C
  · rw [mem_divided,mem_with_center ck ef fr mc,main subset_union_right]
    constructor
    · rintro (⟨kc,_⟩ | ⟨z,zs,zc,kc,miss⟩)
      · exact (H.fresh m hm C kc mc).elim
      · rcases mem_insert.mp zs with rfl | zs
        · exact ⟨kc,miss⟩
        · exact (fr C (mem_divided.mpr (Or.inr ⟨z,zs,zc,kc,miss⟩)) mc).elim
    · exact fun ⟨kc,miss⟩ => Or.inr ⟨m,mem_insert_self ..,mc,kc,miss⟩
  · rw [F10.Links.mem_stellar_of_not_mem (fun _ _ => F10.mem_stellar) _ _ _ _ mc,mem_divided,mem_divided]
    simp only [forall_mem_insert,exists_mem_insert,mc,false_and,false_or]
    constructor
    · rintro (⟨kc,miss,old⟩ | ⟨z,zs,zc,kc,miss⟩)
      · exact ⟨Or.inl ⟨kc,old⟩,miss⟩
      · have div := (mem_divided (K := K) (E := E) (S := S)).mpr (Or.inr ⟨z,zs,zc,kc,miss⟩)
        have nold : C ∉ K := fun old => H.fresh z (ss zs) C old zc
        exact ⟨Or.inr ⟨z,zs,zc,kc,miss⟩,fun sub => nold ((main sub).mp div)⟩
    · rintro ⟨(⟨kc,old⟩ | ⟨z,zs,zc,kc,miss⟩),om⟩
      · exact Or.inl ⟨kc,om,old⟩
      · exact Or.inr ⟨z,zs,zc,kc,miss⟩

private theorem divided_complex (H : Centers K E Y) (S : Finset X) (ss : S ⊆ Y) :
    IsComplex (divided K E S) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [divided_empty] using H.ck
  | @insert m S ms ih =>
    have sy := (insert_subset_iff.mp ss).2
    have hm := (insert_subset_iff.mp ss).1
    have ck := ih sy
    rw [divided_insert H sy hm ms ck]
    exact stellar_isComplex _ _ _ ck ((divided_coface H sy hm ms Finset.Subset.rfl).mpr (H.face m hm))
      (H.nonempty m hm) (fun _ hc => divided_fresh H sy hm ms hc)

private theorem weld_all (H : Centers K E Y) (S : Finset X) (ss : S ⊆ Y) {d : ℤ}
    (cm : CMADMAux.CMdim (divided K E S) d) : CMADMAux.CMdim K d := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [divided_empty] using cm
  | @insert m S ms ih =>
    obtain ⟨hm,sy⟩ := insert_subset_iff.mp ss
    have ck := divided_complex H S sy
    rw [divided_insert H sy hm ms ck] at cm
    exact ih sy (unsubdivide ck ((divided_coface H sy hm ms Finset.Subset.rfl).mpr (H.face m hm))
      (H.nonempty m hm) (fun _ hc => divided_fresh H sy hm ms hc) cm)

end IndependentSubdivisions

attribute [local instance 2000] LinearOrder.toDecidableEq

section TopLabels

open Finset

private def completeLabel {a : ℕ} (s : Lab a) (b : Bool) : Lab a :=
  fun i => some ((s i).getD b)

private theorem complete_inc {a : ℕ} (s : Lab a) (b : Bool) : Inc s (completeLabel s b) := by
  intro i
  cases eq : s i <;> simp [completeLabel,eq]

private theorem total_iff (h : Pos p) (s : Lab p.length) : Total s ↔ lsize p s = p.sum := by
  refine ⟨total_size p s,?_⟩
  intro eq
  have ct : Total (completeLabel s false) := fun _ => rfl
  have se := (size_inc p h s _ (complete_inc s false)).2 (eq.trans (total_size p _ ct).symm)
  rwa [se]

private theorem size_at_hole (s : Lab p.length) {k : Fin p.length} (hk : s k = none) (b : Bool) :
    lsize p (Function.update s k (some b)) = p.get k + lsize p s := by
  classical
  unfold lsize
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k),← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
  have eq : (∑ j ∈ univ.erase k, if ((Function.update s k (some b)) j).isSome then p.get j else 0) =
      ∑ j ∈ univ.erase k, if (s j).isSome then p.get j else 0 := by
    apply sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (ne_of_mem_erase hi)]
  simp [eq,Function.update_self,hk,Nat.add_comm] <;> simpa only [List.get_eq_getElem] using eq

private def Hole (p : List ℕ) (s : Lab p.length) (k : Fin p.length) :=
  p.get k = 1 ∧ s k = none ∧ ∀ i, i ≠ k → (s i).isSome = true

private theorem hole_iff (hp : Pos p) (s : Lab p.length) :
    (∃ k, Hole p s k) ↔ lsize p s + 1 = p.sum := by
  classical
  constructor
  · rintro ⟨k,one,sk,rest⟩
    have total : Total (Function.update s k (some false)) := by
      intro i; by_cases e : i = k <;> simp [e,rest]
    have := total_size p _ total
    rw [size_at_hole s sk,one] at this
    omega
  · intro eq
    have nt : ¬Total s := by intro t; have := total_size p s t; omega
    obtain ⟨k,hk⟩ := Classical.not_forall.mp nt
    have sk : s k = none := by cases z : s k <;> simp_all
    have pos := hp _ (List.get_mem p k)
    have ub := size_bound p (Function.update s k (some false))
    rw [size_at_hole s sk] at ub
    have one : p.get k = 1 := by omega
    have total := (total_iff hp (Function.update s k (some false))).mpr (by rw [size_at_hole s sk,one]; omega)
    exact ⟨k,one,sk,fun i hi => by simpa [Function.update_of_ne hi] using total i⟩

private noncomputable def centers (p n e : List ℕ) := wideVerts p n e \ baseVerts p n e

private theorem center_iff (h : Row p n e) {x : V p n e} :
    x ∈ centers p n e ↔ ∃ s u, x = .N (.F s u) ∧ Total u ∧ ∃ k, Hole p s k := by
  classical
  simp only [centers,mem_sdiff,wideVerts,mem_filter,mem_univ,true_and,memBaseV]
  cases x with
  | C l I =>
    constructor
    · rintro ⟨w,nv⟩
      have eq : l = 0 := Fin.ext w.2
      subst l
      exact (nv ⟨(cap0 h I).mpr w.1,rfl⟩).elim
    · rintro ⟨_,_,eq,_⟩; cases eq
  | N v =>
    cases v with
    | T t v =>
      constructor
      · exact fun hw => (impossible_wideT h t v hw.1.1).elim
      · rintro ⟨_,_,eq,_⟩; cases eq
    | D s u t v =>
      constructor
      · exact fun hw => (hw.2 ⟨(validD0 h ..).mpr hw.1.1,trivial⟩).elim
      · rintro ⟨_,_,eq,_⟩; cases eq
    | F s u =>
      have hp := (padded h).pp
      have he := (padded h).pe
      have sp := (padded h).sp
      have se := (padded h).se
      have wp := (padded h).wp s
      have we := (padded h).wev u
      have bound := size_bound p s
      have eb := size_bound e u
      have rank : rk p n e = p.sum + e.sum := by simp [rk,h.no]
      simp only [L40VVQ.VVx.N.injEq,MVx.F.injEq]
      constructor
      · rintro ⟨w,nv⟩
        have odd : count s % 2 = 1 := w.1
        have bad : ¬levF p e s u + 1 ≤ rk p n e := fun b =>
          nv ⟨(validF0 h ..).mpr ⟨odd,b⟩,trivial⟩
        unfold levF at bad
        exact ⟨s,u,⟨rfl,rfl⟩,(total_iff he _).mpr (by omega),(hole_iff hp _).mpr (by omega)⟩
      · rintro ⟨_,_,⟨rfl,rfl⟩,ut,miss⟩
        have := (hole_iff hp _).mp miss
        have := total_size e u ut
        refine ⟨⟨show count s % 2 = 1 by omega,trivial⟩,fun hx => ?_⟩
        have b := ((validF0 h ..).mp hx.1).2
        unfold levF at b
        omega

private def endV (p n e : List ℕ) (s : Lab p.length) (u : Lab e.length) (b : Bool) : V p n e :=
  .N (.D (completeLabel s b) u (fun _ => none) (fun _ => none))

noncomputable def ends (p n e : List ℕ) : V p n e → Finset (V p n e)
  | .N (.F s u) => {endV p n e s u false, endV p n e s u true}
  | _ => ∅

private theorem end_base (h : Row p n e) (s : Lab p.length) (u : Lab e.length) (ut : Total u) (b : Bool) :
    endV p n e s u b ∈ baseVerts p n e := by
  apply memBaseV.mpr ⟨(validD0 h ..).mpr ⟨fun _ => rfl,?_,fun i => by simp [ut i]⟩,trivial⟩
  have z := h.no
  subst n
  exact Fin.elim0

private theorem ends_top (h : Row p n e) (s : Lab p.length) (u : Lab e.length)
    (ut : Total u) {k : Fin p.length} (hk : Hole p s k) :
    topV p n e (endV p n e s u false) (endV p n e s u true) := by
  have eq (b : Bool) : tau p e (completeLabel s b) u = rk p n e := by
    simp [tau,rk,h.no,total_size p _ (show Total (completeLabel s b) from fun _ => rfl),total_size e u ut]
  refine ⟨eq false,eq true,⟨k,hk.1,by simp [completeLabel,hk.2.1],?_⟩,rfl,rfl,rfl⟩
  intro i ne
  have hh := hk.2.2 i ne
  cases z : s i <;> simp_all [completeLabel]

end TopLabels

section Incidence

open Finset

private abbrev LEv {a b c M : ℕ} (x y : L40VVQ.VVx a b c M) := pLe (baseMap x) (baseMap y) = true

private theorem compV_iff {M : ℕ} (x y : L40VVQ.VVx a b c M) :
    compV x y = true ↔ LEv x y ∨ LEv y x := by simp [compV,LEv]

private theorem reflV (x : V p n e) : LEv x x := (CMADMAux.coordinateOrder ..).le_refl _
private theorem transV {x y z : V p n e} (xy : LEv x y) (yz : LEv y z) : LEv x z :=
  (CMADMAux.coordinateOrder ..).le_trans _ _ _ xy yz
private theorem antiV (h : Row p n e) {x y : V p n e} (hx : Wide p n e x) (hy : Wide p n e y)
    (xy : LEv x y) (yx : LEv y x) : x = y :=
  wide_inj h hx hy ((CMADMAux.coordinateOrder ..).le_antisymm _ _ xy yx)

private theorem inc_total {k : ℕ} {s t : Lab k} (st : Total s) (le : Inc s t) : s = t := by
  funext i
  exact (le i).resolve_left (Option.isSome_iff_ne_none.mp (st i))

private theorem split_none {k : ℕ} {u v : Lab k} (ut : Total u) (sp : Split u v) :
    v = fun _ => none := by
  funext i
  have z := sp i
  cases eq : v i <;> simp_all [ut i]

private theorem full_at_hole {s t : Lab p.length} {k : Fin p.length} (hk : Hole p s k)
    (le : Inc s t) (tt : Total t) : t = completeLabel s ((t k).getD false) := by
  funext i
  by_cases z : i = k
  · subst i; have := tt k; cases eq : t k <;> simp_all [completeLabel,hk.2.1]
  · have eq := (le i).resolve_left (Option.isSome_iff_ne_none.mp (hk.2.2 i z))
    have selected : ∀ (q : Option Bool) (b : Bool), q.isSome = true → q = some (q.getD b) := by decide
    exact eq.symm.trans (selected _ _ (hk.2.2 i z))

theorem end_ne {s : Lab p.length} {u : Lab e.length} {k : Fin p.length} (hk : Hole p s k) :
    endV p [] e s u false ≠ endV p [] e s u true := by
  intro eq
  have same := congrFun (MVx.D.inj (L40VVQ.VVx.N.inj eq)).1 k
  simp [completeLabel,hk.2.1] at same

private theorem center_wide {m : V p n e} (hm : m ∈ centers p n e) : Wide p n e m := by
  classical exact (mem_filter.mp (mem_sdiff.mp hm).1).2

private theorem end_meet (s : Lab p.length) (u : Lab e.length) (ut : Total u) (x : V p [] e) :
    LEv x (.N (.F s u)) ↔ LEv x (endV p [] e s u false) ∧ LEv x (endV p [] e s u true) := by
  unfold LEv
  cases he : baseMap x with
  | mk a b c =>
    have loc : ∀ (w : WO) (s : Option Bool), w.le (fo s) = true ↔
        w.le (fo (some (s.getD false))) = true ∧ w.le (fo (some (s.getD true))) = true := by decide
    have pe : ∀ i, de (u i) none = fe (u i) := by
      intro i; have := ut i; cases eq : u i <;> simp_all [de,fe]
    change pLe (El.mk a b c) (phi (.F (b := 0) s u)) = true ↔ _
    simp only [endV,baseMap,phi,CMADMAux.pLe_mk,completeLabel,pe,List.length_nil,Fin.forall_fin_zero,true_and,and_true]
    constructor
    · rintro ⟨ha,hc⟩
      exact ⟨⟨fun i => ((loc ..).mp (ha i)).1,hc⟩,⟨fun i => ((loc ..).mp (ha i)).2,hc⟩⟩
    · rintro ⟨⟨ha,hc⟩,hb,_⟩
      exact ⟨fun i => (loc ..).mpr ⟨ha i,hb i⟩,hc⟩

private theorem end_upper (h : Row p [] e) {s : Lab p.length} {u : Lab e.length} (ut : Total u)
    {k : Fin p.length} (hk : Hole p s k) {x : V p [] e} (hx : Wide p [] e x)
    (le : LEv (.N (.F s u) : V p [] e) x) :
    x = .N (.F s u) ∨ ∃ b, x = endV p [] e s u b := by
  have wm := center_wide ((center_iff h).mpr ⟨s,u,rfl,ut,k,hk⟩)
  have tg := CMADMAux.kinds_mono (adm0 h) (wide_kind h wm) (wide_kind h hx) le
  cases x with
  | C l I => norm_num [baseKind,BASEMSAux.tag] at tg
  | N x =>
    cases x with
    | T t v => exact (impossible_wideT h t v hx.1).elim
    | F a f =>
      obtain ⟨sa,uf⟩ := (relFF ..).mp le
      obtain rfl := inc_total ut uf
      have odd : count a % 2 = 1 := hx.1
      have ak : a k = none := by
        by_contra z
        have tot : Total a := by
          intro i
          by_cases eq : i = k
          · subst i; exact Option.isSome_iff_ne_none.mpr z
          · have nz := Option.isSome_iff_ne_none.mp (hk.2.2 i eq)
            rw [← (sa i).resolve_left nz]
            exact hk.2.2 i eq
        have := total_size p a tot
        have := (padded h).wp a
        have := (padded h).sp
        omega
      left
      have eq : s = a := funext fun i => by
        by_cases ik : i = k
        · subst i; rw [hk.2.1,ak]
        · exact (sa i).resolve_left (Option.isSome_iff_ne_none.mp (hk.2.2 i ik))
      rw [eq]
    | D a f t v =>
      obtain ⟨sa,uf⟩ := (relFD ..).mp le
      have wa : Total a ∧ Total t ∧ Split f v := hx.1
      obtain rfl := inc_total ut uf
      have tz : t = fun _ => none := funext fun i => Fin.elim0 i
      refine Or.inr ⟨(a k).getD false,?_⟩
      unfold endV
      rw [split_none ut wa.2.2,tz]
      exact congrArg (fun q => L40VVQ.VVx.N (.D q u (fun _ => none) (fun _ => none)))
        (full_at_hole hk sa wa.1)

private theorem end_max (h : Row p [] e) {s : Lab p.length} {u : Lab e.length} (ut : Total u)
    (b : Bool) {x : V p [] e} (hx : Wide p [] e x) (le : LEv (endV p [] e s u b) x) :
    x = endV p [] e s u b := by
  have w := old_wide h (memBaseV.mp (end_base h s u ut b))
  have tg := CMADMAux.kinds_mono (adm0 h) (wide_kind h w) (wide_kind h hx) le
  cases x with
  | C l I => norm_num [endV,baseKind,BASEMSAux.tag] at tg
  | N x =>
    cases x with
    | F a f => norm_num [endV,baseKind,BASEMSAux.tag] at tg
    | T t v => exact (impossible_wideT h t v hx.1).elim
    | D a f t v =>
      have wa : Total a ∧ Total t ∧ Split f v := hx.1
      obtain ⟨⟨sa,uf⟩,_,_⟩ := (relDD _ _ _ _ _ _ _ _ (fun i => by simp [ut i]) wa.2.2).mp le
      obtain rfl := inc_total ut uf
      have eq := inc_total (show Total (completeLabel s b) from fun _ => rfl) sa
      have tz : t = fun _ => none := funext fun i => Fin.elim0 i
      rw [← eq,split_none ut wa.2.2,tz] <;> rfl

private theorem top_irrefl (x : V p n e) : ¬topV p n e x x := by
  cases x with
  | C => exact id
  | N x => cases x <;> simp [topV,topN]

private theorem top_flip {x y : V p n e} (ht : topV p n e x y) : topV p n e y x := by
  cases x <;> cases y <;> first | exact top_symm ht | exact ht.elim

private theorem top_rep (h : Row p [] e) {x y : V p [] e} (hx : Wide p [] e x) (hy : Wide p [] e y)
    (ht : topV p [] e x y) : ∃ m ∈ centers p [] e, ends p [] e m = {x,y} := by
  cases x with
  | C => exact ht.elim
  | N x =>
    cases y with
    | C => exact ht.elim
    | N y =>
      cases x with
      | F => cases y <;> exact ht.elim
      | T => cases y <;> exact ht.elim
      | D a u t v =>
        cases y with
        | F => exact ht.elim
        | T => exact ht.elim
        | D a' u' t' v' =>
          obtain ⟨ta,_,⟨k,one,diff,rest⟩,rfl,rfl,rfl⟩ := ht
          have dx : Total a ∧ Total t ∧ Split u v := hx.1
          have dy : Total a' := hy.1.1
          have ut : Total u := (total_iff (padded h).pe u).mpr (by
            simpa [tau,rk,total_size p a dx.1] using ta)
          have tz : t = fun _ => none := funext fun i => Fin.elim0 i
          have vz := split_none ut dx.2.2
          let s := Function.update a k none
          have hk : Hole p s k := ⟨one,by simp [s],fun i ne => by simp [s,ne,dx.1 i]⟩
          have inc : Inc s a := by intro i; by_cases z : i = k <;> simp [s,z]
          have inc' : Inc s a' := by intro i; by_cases z : i = k <;> simp [s,z,rest i]
          let m : V p [] e := .N (.F s u)
          refine ⟨m,(center_iff h).mpr ⟨s,u,rfl,ut,k,hk⟩,?_⟩
          have eq := full_at_hole hk inc dx.1
          have eq' := full_at_hole hk inc' dy
          have bits : ∀ (q r : Option Bool), q.isSome → r.isSome → q ≠ r → q.getD false ≠ r.getD false := by decide
          have bi := bits _ _ (dx.1 k) (dy k) diff
          have vertex (l : Lab p.length) (b : Bool) (hl : l = completeLabel s b) :
              (L40VVQ.VVx.N (.D l u t v) : V p [] e) = endV p [] e s u b := by
            rw [hl,tz,vz] <;> rfl
          change {endV p [] e s u false,endV p [] e s u true} = _
          rw [vertex _ _ eq,vertex _ _ eq']
          generalize (a k).getD false = b₁ at bi ⊢
          generalize (a' k).getD false = b₂ at bi ⊢
          cases b₁ <;> cases b₂ <;> first | exact (bi rfl).elim | rfl | exact Finset.pair_comm ..

private theorem no_triangle {x y z : V p [] e}
    (hx : Wide p [] e x) (hy : Wide p [] e y) (hz : Wide p [] e z)
    (xy : topV p [] e x y) (xz : topV p [] e x z) (yz : topV p [] e y z) : False := by
  have extract {a b : V p [] e} (ab : topV p [] e a b) :
      ∃ s u t v, a = .N (.D s u t v) := by
    cases a with
    | C => exact ab.elim
    | N a => cases b with
      | C => exact ab.elim
      | N b => cases a <;> cases b <;> first | exact ab.elim | exact ⟨_,_,_,_,rfl⟩
  obtain ⟨a,u,t,v,rfl⟩ := extract xy
  obtain ⟨b,u',t',v',rfl⟩ := extract yz
  obtain ⟨c,u'',t'',v'',rfl⟩ := extract (top_flip xz)
  obtain ⟨_,_,⟨i,_,ab,restAB⟩,_⟩ := xy
  obtain ⟨_,_,⟨j,_,ac,restAC⟩,_⟩ := xz
  obtain ⟨_,_,⟨k,_,bc,restBC⟩,_⟩ := yz
  by_cases ij : i = j
  · subst j
    have ki : k = i := by by_contra ne; exact bc ((restAB k ne).symm.trans (restAC k ne))
    subst k
    have A : (a i).isSome = true := hx.1.1 i
    have B : (b i).isSome = true := hy.1.1 i
    have C : (c i).isSome = true := hz.1.1 i
    have localRule : ∀ q r t : Option Bool, q.isSome → r.isSome → t.isSome → q ≠ r → q ≠ t → r = t := by decide
    exact bc (localRule _ _ _ A B C ab ac)
  · have bi : b i ≠ c i := fun eq => ab ((restAC i ij).trans eq.symm)
    have bj : b j ≠ c j := fun eq => ac ((restAB j (Ne.symm ij)).trans eq)
    by_cases ik : i = k
    · exact bj (restBC j (by grind))
    · exact bi (restBC i ik)

end Incidence

section Model

open Finset

abbrev Vertex (p e : List ℕ) := V p [] e
private abbrev Maximal (x : Vertex p e) := ∀ y : Vertex p e, Wide p [] e y → LEv x y → y = x

structure EndData (m : Vertex p e) (a b : Vertex p e) : Prop where
  endpoints : ends p [] e m = {a,b}
  distinct : a ≠ b
  aOld : a ∈ baseVerts p [] e
  bOld : b ∈ baseVerts p [] e
  adjacent : topV p [] e a b
  maxA : Maximal a
  maxB : Maximal b
  upper : ∀ x : Vertex p e, Wide p [] e x → LEv m x → x = m ∨ x = a ∨ x = b
  lower : ∀ x : Vertex p e, LEv x m ↔ LEv x a ∧ LEv x b

theorem describe (h : Row p [] e) {m : Vertex p e} (hm : m ∈ centers p [] e) :
    ∃ a b, EndData m a b := by
  obtain ⟨s,u,rfl,ut,k,hk⟩ := (center_iff h).mp hm
  refine ⟨_,_,⟨rfl,end_ne hk,end_base h s u ut false,end_base h s u ut true,ends_top h s u ut hk,
    fun _ => end_max h ut false,fun _ => end_max h ut true,?_,end_meet s u ut⟩⟩
  intro x hx le
  rcases end_upper h ut hk hx le with z | ⟨b,eq⟩
  · exact Or.inl z
  · cases b <;> tauto

private theorem top_maximal (h : Row p [] e) {x y : Vertex p e}
    (hx : Wide p [] e x) (hy : Wide p [] e y) (top : topV p [] e x y) : Maximal x := by
  obtain ⟨m,hm,eq⟩ := top_rep h hx hy top
  obtain ⟨a,b,d⟩ := describe h hm
  have mem : x ∈ ({a,b} : Finset _) := by rw [← d.endpoints,eq]; simp
  rcases mem_insert.mp mem with rfl | hh
  · exact d.maxA
  · exact (mem_singleton.mp hh) ▸ d.maxB

private theorem compare_max {x y : Vertex p e} (hx : Wide p [] e x) (hy : Wide p [] e y)
    (mx : Maximal x) (my : Maximal y) (ne : x ≠ y) : compV x y ≠ true := by
  intro hc
  rcases (compV_iff x y).mp hc with le | le
  · exact ne (mx y hy le).symm
  · exact ne (my x hx le)

private theorem endpoint_face (h : Row p [] e) {m a b : Vertex p e} (d : EndData m a b) :
    ends p [] e m ∈ base p [] e := by
  rw [d.endpoints]
  have aw := old_wide h (memBaseV.mp d.aOld)
  have bw := old_wide h (memBaseV.mp d.bOld)
  apply mem_flag.mpr
  refine ⟨insert_subset d.aOld (singleton_subset_iff.mpr d.bOld),?_⟩
  intro x hx y hy ne
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first
    | exact (ne rfl).elim
    | exact (base_relation h aw bw ne).mpr (Or.inr d.adjacent)
    | exact (base_relation h bw aw ne).mpr (Or.inr (top_flip d.adjacent))

private theorem common_lower (h : Row p [] e) {m a b : Vertex p e} (d : EndData m a b)
    {C : Finset (Vertex p e)} (hc : C ∈ base p [] e) (sub : ends p [] e m ⊆ C)
    {x : Vertex p e} (hx : x ∈ C) (xa : x ≠ a) (xb : x ≠ b) : LEv x m := by
  obtain ⟨old,cl⟩ := mem_flag.mp hc
  have xw := old_wide h (memBaseV.mp (old hx))
  have aw := old_wide h (memBaseV.mp d.aOld)
  have bw := old_wide h (memBaseV.mp d.bOld)
  rw [d.endpoints] at sub
  have A := (base_relation h xw aw xa).mp (cl x hx a (sub (by simp)) xa)
  have B := (base_relation h xw bw xb).mp (cl x hx b (sub (by simp)) xb)
  have low {z : Vertex p e} (mz : Maximal z) (xz : x ≠ z) (c : compV x z = true) : LEv x z :=
    ((compV_iff x z).mp c).resolve_right (fun r => xz (mz x xw r))
  rcases A with ac | atp
  · rcases B with bc | btp
    · exact (d.lower x).mpr ⟨low d.maxA xa ac,low d.maxB xb bc⟩
    · exact (compare_max xw aw (top_maximal h xw bw btp) d.maxA xa ac).elim
  · rcases B with bc | btp
    · exact (compare_max xw bw (top_maximal h xw aw atp) d.maxB xb bc).elim
    · exact (no_triangle xw aw bw atp btp d.adjacent).elim

private theorem centers_data (h : Row p [] e) :
    Centers (base p [] e) (ends p [] e) (centers p [] e) := by
  refine ⟨flag_complex ..,?_,?_,?_,?_⟩
  · intro m hm
    obtain ⟨a,b,d⟩ := describe h hm
    exact endpoint_face h d
  · intro m hm
    obtain ⟨a,b,d⟩ := describe h hm
    rw [d.endpoints]
    exact insert_nonempty ..
  · intro m hm C hc mc
    exact (mem_sdiff.mp hm).2 ((mem_flag.mp hc).1 mc)
  · intro m hm z hz C hc sm sz
    obtain ⟨a,b,d⟩ := describe h hm
    obtain ⟨a',b',dz⟩ := describe h hz
    have bound {m z a b a' b' : Vertex p e} (hm : m ∈ centers p [] e) (hz : z ∈ centers p [] e)
        (d : EndData m a b) (dz : EndData z a' b') (sm : ends p [] e m ⊆ C) (sz : ends p [] e z ⊆ C) :
        LEv z m := by
      have edgeOld (x) (xm : x ∈ ends p [] e z) (mx : Maximal x) : x = a ∨ x = b := by
        by_contra! ne
        have low := common_lower h d hc sm (sz xm) ne.1 ne.2
        have eq := mx m (center_wide hm) low
        exact (mem_sdiff.mp hm).2 (eq ▸ (mem_flag.mp hc).1 (sz xm))
      have ae := edgeOld a' (by rw [dz.endpoints]; simp) dz.maxA
      have be := edgeOld b' (by rw [dz.endpoints]; simp) dz.maxB
      have zl := (dz.lower z).mp (reflV z)
      apply (d.lower z).mpr
      rcases ae with rfl | rfl <;> rcases be with rfl | rfl <;> first
        | exact (dz.distinct rfl).elim
        | exact zl
        | exact ⟨zl.2,zl.1⟩
    exact antiV h (center_wide hm) (center_wide hz) (bound hz hm dz d sz sm) (bound hm hz d dz sm sz)

private theorem old_chain (h : Row p [] e) {C : Finset (Vertex p e)} (old : C ⊆ baseVerts p [] e) :
    C ∈ flag (wideVerts p [] e) compV ↔ C ∈ base p [] e ∧ ∀ m ∈ centers p [] e, ¬ends p [] e m ⊆ C := by
  classical
  have w {x} (hx : x ∈ C) := old_wide h (memBaseV.mp (old hx))
  constructor
  · intro chain
    have cl := (mem_flag.mp chain).2
    refine ⟨mem_flag.mpr ⟨old,fun x hx y hy ne => (base_relation h (w hx) (w hy) ne).mpr
      (Or.inl (cl x hx y hy ne))⟩,?_⟩
    intro m hm sub
    obtain ⟨a,b,d⟩ := describe h hm
    rw [d.endpoints] at sub
    have ac : a ∈ C := sub (by simp)
    have bc : b ∈ C := sub (by simp)
    exact compare_max (w ac) (w bc) d.maxA d.maxB d.distinct (cl _ ac _ bc d.distinct)
  · rintro ⟨hc,miss⟩
    apply mem_flag.mpr
    refine ⟨fun x hx => mem_filter.mpr ⟨mem_univ _,w hx⟩,?_⟩
    intro x hx y hy ne
    rcases (base_relation h (w hx) (w hy) ne).mp ((mem_flag.mp hc).2 _ hx _ hy ne) with co | top
    · exact co
    · obtain ⟨m,hm,eq⟩ := top_rep h (w hx) (w hy) top
      exact (miss m hm (by rw [eq]; exact insert_subset hx (singleton_subset_iff.mpr hy))).elim

private theorem model0 (h : Row p [] e) :
    divided (base p [] e) (ends p [] e) (centers p [] e) = flag (wideVerts p [] e) compV := by
  classical
  have H := centers_data h
  ext C
  rw [mem_divided]
  constructor
  · rintro (⟨kc,miss⟩ | ⟨m,hm,mc,kc,miss⟩)
    · exact (old_chain h (mem_flag.mp kc).1).mpr ⟨kc,miss⟩
    · obtain ⟨a,b,d⟩ := describe h hm
      let B := C.erase m
      have sub : B ⊆ B ∪ ends p [] e m := subset_union_left
      have kb := H.ck.2 _ kc _ sub
      have bc := (old_chain h (mem_flag.mp kb).1).mpr ⟨kb,fun z hz sz => by
        have eq := H.separate m hm z hz _ kc subset_union_right (sz.trans sub)
        subst z
        exact miss sz⟩
      have add {x : Vertex p e} (hx : x ∈ B) : LEv x m ∨ LEv m x := by
        have up := (d.lower m).mp (reflV m)
        by_cases xa : x = a
        · exact Or.inr (xa ▸ up.1)
        by_cases xb : x = b
        · exact Or.inr (xb ▸ up.2)
        exact Or.inl (common_lower h d kc subset_union_right (sub hx) xa xb)
      obtain ⟨bs,br⟩ := mem_flag.mp bc
      apply mem_flag.mpr
      refine ⟨?_,?_⟩
      · intro x hx
        by_cases z : x = m
        · exact z ▸ (mem_sdiff.mp hm).1
        · exact bs (mem_erase.mpr ⟨z,hx⟩)
      · intro x hx y hy ne
        by_cases xm : x = m
        · subst x
          exact (compV_iff _ _).mpr ((add (mem_erase.mpr ⟨ne.symm,hy⟩)).symm)
        by_cases ym : y = m
        · subst y; exact (compV_iff _ _).mpr (add (mem_erase.mpr ⟨xm,hx⟩))
        exact br x (mem_erase.mpr ⟨xm,hx⟩) y (mem_erase.mpr ⟨ym,hy⟩) ne
  · intro chain
    obtain ⟨ws,cl⟩ := mem_flag.mp chain
    by_cases old : C ⊆ baseVerts p [] e
    · exact Or.inl ((old_chain h old).mp chain)
    obtain ⟨m,mc,mn⟩ := not_subset.mp old
    have hm : m ∈ centers p [] e := mem_sdiff.mpr ⟨ws mc,mn⟩
    obtain ⟨a,b,d⟩ := describe h hm
    let B := C.erase m
    have wm := center_wide hm
    have co {x : Vertex p e} (hx : x ∈ B) := (compV_iff x m).mp
      (cl x (mem_of_mem_erase hx) m mc (ne_of_mem_erase hx))
    have compare {x : Vertex p e} (hx : x ∈ B) : LEv x m ∨ x = a ∨ x = b :=
      (co hx).elim Or.inl (fun up => Or.inr ((d.upper x (mem_filter.mp (ws (mem_of_mem_erase hx))).2 up).resolve_left
        (ne_of_mem_erase hx)))
    have bo : B ⊆ baseVerts p [] e := by
      intro x hx
      by_contra nx
      have xz : x ∈ centers p [] e := mem_sdiff.mpr ⟨ws (mem_of_mem_erase hx),nx⟩
      obtain ⟨a',b',dz⟩ := describe h xz
      rcases compare hx with low | rfl | rfl
      · rcases dz.upper m wm low with eq | eq | eq
        · exact ne_of_mem_erase hx eq.symm
        · exact mn (eq ▸ dz.aOld)
        · exact mn (eq ▸ dz.bOld)
      · exact nx d.aOld
      · exact nx d.bOld
    have bc := (flag_complex (wideVerts p [] e) compV).2 C chain B (erase_subset ..)
    obtain ⟨bk,miss⟩ := (old_chain h bo).mp bc
    have pair := endpoint_face h d
    have cross {x y : Vertex p e} (hx : x ∈ B) (hy : y ∈ ends p [] e m) (ne : x ≠ y) :
        L40VVQ.qadj p [] e x y = true := by
      rcases compare hx with low | xa | xb
      · have up := (d.lower m).mp (reflV m)
        have ym : LEv m y := by
          rw [d.endpoints,mem_insert,mem_singleton] at hy
          rcases hy with rfl | rfl <;> tauto
        exact (base_relation h (old_wide h (memBaseV.mp (bo hx)))
          (old_wide h (memBaseV.mp ((mem_flag.mp pair).1 hy))) ne).mpr
          (Or.inl ((compV_iff _ _).mpr (Or.inl (transV low ym))))
      · exact (mem_flag.mp pair).2 x (by simp [d.endpoints,xa]) y hy ne
      · exact (mem_flag.mp pair).2 x (by simp [d.endpoints,xb]) y hy ne
    refine Or.inr ⟨m,hm,mc,mem_flag.mpr ⟨union_subset bo (mem_flag.mp pair).1,?_⟩,miss m hm⟩
    intro x hx y hy ne
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact (mem_flag.mp bk).2 x hx y hy ne
    · exact cross hx hy ne
    · rw [qadj_symm0 h]; exact cross hy hx ne.symm
    · exact (mem_flag.mp pair).2 x hx y hy ne

theorem base0 (p n e : List ℕ) (h : Row p n e) :
    CMADMAux.CMdim (base p n e)
      (((p.length/2 : ℕ) : ℤ) + ((n.length/2 : ℕ) : ℤ) + (e.length : ℤ)) := by
  rcases h.no with rfl
  exact weld_all (centers_data h) _ Finset.Subset.rfl ((model0 h).symm ▸ full_model h)

end Model

end VVQ0Aux

theorem unitProof_VVQ0 : L40VV0.VVQ0 := by
  intro p e row
  rw [VVQAux.Q_eq_flag]
  have h : VVQ0Aux.Row p [] e := ⟨row.1,rfl,row.2.1,row.2.2.1,row.2.2.2⟩
  simpa [CMADMAux.CMdim] using VVQ0Aux.stages_of_base VVQ0Aux.base0 p [] e h _ VVQAux.all_init
