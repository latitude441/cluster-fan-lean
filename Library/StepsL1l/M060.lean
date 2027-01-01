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
public import Library.StepsL1l.M010
public import Library.StepsL1l.M059

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace VVQ00Aux

open L40MS L40VVQ VVQAux

abbrev V (e : List ℕ) := VVx 0 0 e.length (rk [] [] e + 1)
abbrev Lab (c : ℕ) := Fin c → Option Bool
abbrev Item (c : ℕ) := Fin c → Option (Bool × Bool)
private abbrev EvenRow (e : List ℕ) := ∀ x ∈ e, x % 2 = 0 ∧ 0 < x

private theorem even_size {e : List ℕ} (h : EvenRow e) (u : Lab e.length) :
    lsize e u % 2 = 0 := by
  simpa using BASEMSAux.size_parity e 0 (fun x hx => (h x hx).1) u

private theorem even_sum {e : List ℕ} (h : EvenRow e) : e.sum % 2 = 0 := by
  simpa using BASEMSAux.sum_parity e 0 (fun x hx => (h x hx).1)

theorem modelF {e : List ℕ} (h : EvenRow e) (s : Lab 0) (u : Lab e.length) :
    L40VVQ.isVx [] [] e (.N (.F s u)) = false := by
  have he := even_size h u
  have z : lsize [] s = 0 := by simp [lsize]
  have odd : (lsize e u + 1) % 2 ≠ 0 := by omega
  simp [L40VVQ.isVx,L40VVQ.qv,levF,z,odd]

theorem modelT {e : List ℕ} (h : EvenRow e) (s : Lab 0) (u : Lab e.length) :
    L40VVQ.isVx [] [] e (.N (.T s u)) = false := by
  have he := even_size h u
  have hn := even_sum h
  have z : lsize [] s = 0 := by simp [lsize]
  simp only [L40VVQ.isVx,L40VVQ.qv,levT,z,zero_add,rk,List.sum_nil]
  by_cases le : lsize e u + 1 + 1 ≤ e.sum
  · have odd : (e.sum - (lsize e u + 1)) % 2 ≠ 0 := by omega
    simp [odd]
  · simp [le]

theorem modelD {e : List ℕ} (h : EvenRow e) (s t : Lab 0) (p q : Lab e.length) :
    L40VVQ.isVx [] [] e (.N (.D s p t q)) = true ↔ ∀ i, (p i).isSome ≠ (q i).isSome := by
  have z : lsize [] s = 0 := by simp [lsize]
  simp [L40VVQ.isVx,L40VVQ.qv,tau,z,rk,even_size h,BASEMSAux.size_bound]

theorem modelDD {e : List ℕ} (s t s' t' : Lab 0) (p q p' q' : Lab e.length) :
    L40VVQ.rule [] [] e (.D s p t q) (.D s' p' t' q') =
      (decide (lsize e p < lsize e p') && incl p p' && incl q' q) := by
  have z (a : Lab 0) : lsize [] a = 0 := by simp [lsize]
  simp [L40VVQ.rule,tau,z,incl,Bool.and_assoc]

private theorem size_item (e : List ℕ) (I : Item e.length) :
    capU e I = lsize e (fun i => (I i).map Prod.fst) := by
  apply Finset.sum_congr rfl
  intro i _
  cases hi : I i <;> simp [hi]

theorem modelCap {e : List ℕ} (h : EvenRow e) (l : Fin (rk [] [] e+1)) (I : Item e.length) :
    L40VVQ.isVx [] [] e (.C l I) = true ↔
      l.val % 2 = 0 ∧ l.val + capU e I + 2 ≤ e.sum ∧ ∃ i, I i ≠ none := by
  let u : Lab e.length := fun i => (I i).map Prod.fst
  have w : capU e I = lsize e u := size_item e I
  have ev := even_size h u
  have zero := BASEMSAux.size_zero e (fun x hx => (h x hx).2) u
  have used : capU e I ≠ 0 ↔ ∃ i, I i ≠ none := by
    rw [w,ne_eq,zero]
    simp [u]
  rw [← used]
  have parity : capU e I % 2 = 0 := w ▸ ev
  have rank : rk [] [] e = e.sum := by simp [rk]
  simp only [L40VVQ.isVx,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨qa,qb⟩,sz⟩
    have sa := of_decide_eq_true sz
    have upper := (of_decide_eq_true qb).2
    unfold beta at sa upper
    exact ⟨(of_decide_eq_true qa).1,by omega,by omega⟩
  · rintro ⟨par,le,nz⟩
    refine ⟨⟨decide_eq_true ⟨par,by omega⟩,decide_eq_true ⟨?_,?_⟩⟩,decide_eq_true ?_⟩
    all_goals unfold beta; omega

def dot (l : ℕ) (side sign : Bool) : V [l] :=
  .N (.D (fun _ => none) (fun _ => if side then some sign else none)
    (fun _ => none) (fun _ => if side then none else some sign))

private theorem one_vertex (l : ℕ) (h : EvenRow [l]) (x : V [l]) :
    x ∈ qverts [] [] [l] ↔ ∃ y : Bool × Bool, dot l y.1 y.2 = x := by
  simp only [qverts,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · cases x with
    | C a I =>
      intro hv
      obtain ⟨_,bd,i,hi⟩ := (modelCap h a I).mp hv
      have eq : i = 0 := (Subsingleton.elim (α := Fin 1) i 0)
      subst i
      have mass : capU [l] I = l := by
        simp [capU,Fin.sum_univ_succ,Option.isSome_iff_ne_none,hi]
      simp [mass] at bd; omega
    | N x =>
      cases x with
      | F s u => simp [modelF h]
      | T s u => simp [modelT h]
      | D s p t q =>
        intro hv
        have split := (modelD h s t p q).mp hv 0
        have constant (f : Lab [l].length) : f = fun _ => f 0 :=
          funext (fun i => congrArg f (Subsingleton.elim (α := Fin 1) i 0))
        have emp (f : Lab 0) : f = fun _ => none := Subsingleton.elim _ _
        rw [constant p,constant q,emp s,emp t]
        cases hp : p 0 <;> cases hq : q 0 <;>
          first | exact ⟨(true,_),rfl⟩ | exact ⟨(false,_),rfl⟩ | simp [hp,hq] at split
  · rintro ⟨⟨b,s⟩,rfl⟩
    cases b <;> apply (modelD h ..).mpr <;> simp

private theorem dot_edge (l : ℕ) (hl : 0 < l) (y z : Bool × Bool) :
    qadj [] [] [l] (dot l y.1 y.2) (dot l z.1 z.2) = true ↔ y.1 ≠ z.1 := by
  obtain ⟨a,s⟩ := y
  obtain ⟨b,t⟩ := z
  cases a <;> cases b <;>
    simp [dot,qadj,modelDD,lsize,Fin.sum_univ_succ,incl,hl]

private theorem discrete_CM {X : Type} [LinearOrder X] [Fintype X] {A : Finset X}
    {r : X → X → Bool} (hn : A.Nonempty) (no : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → r x y = false) :
    CMADMAux.CMdim (flag A r) 0 := by
  classical
  apply CMADMAux.CMdim_zero (flag_complex ..)
  obtain ⟨v,hv⟩ := hn
  have single : {v} ∈ flag A r := mem_flag.mpr ⟨by simpa, by simp⟩
  have lo := Finset.le_sup (f := Finset.card) single
  have hi : (flag A r).sup Finset.card ≤ 1 := by
    apply Finset.sup_le
    intro C hc
    obtain ⟨sub,cl⟩ := mem_flag.mp hc
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra ne
    simpa [no x (sub hx) y (sub hy) ne] using cl x hx y hy ne
  simp only [Finset.card_singleton] at lo
  unfold F1.dim
  omega

/-- The row with a single PE cycle, of arbitrary positive even length. -/
theorem singleton (l : ℕ) (h : EvenRow [l]) :
    CMADMAux.CMdim (QVV [] [] [l]) 1 := by
  classical
  letI : LinearOrder (Bool × Bool) := CMADMAux.enumOrder _
  letI : DecidableEq (Bool × Bool) := (inferInstance : LinearOrder (Bool × Bool)).toDecidableEq
  let part (b : Bool) : Finset (Bool × Bool) := Finset.univ.filter (fun y => y.1 = b)
  let edge (y z : Bool × Bool) := decide (y.1 ≠ z.1)
  have mp (y : Bool × Bool) (b : Bool) : y ∈ part b ↔ y.1 = b := by simp [part]
  have hd (b : Bool) : CMADMAux.CMdim (flag (part b) edge) 0 := by
    apply discrete_CM ⟨(b,false),(mp ..).mpr rfl⟩
    intro x hx y hy _
    simp [edge,(mp ..).mp hx,(mp ..).mp hy]
  have dis : Disjoint (part false) (part true) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have a := (mp ..).mp hx
    have b := (mp ..).mp hy
    simp_all
  have both := flag_split dis (r := edge) (fun x hx y hy => by simp [edge,(mp ..).mp hx,(mp ..).mp hy])
    (hd false) (hd true)
  have all : part false ∪ part true = Finset.univ := by ext ⟨b,s⟩; cases b <;> simp [part]
  rw [all] at both
  rw [VVQAux.Q_eq_flag]
  apply flag_chart (fun y : Bool × Bool => dot l y.1 y.2) _ _ _ both
  · intro x
    simpa using one_vertex l h x
  · rintro ⟨a,s⟩ _ ⟨b,t⟩ _ eq
    cases a <;> cases b <;> cases s <;> cases t <;>
      first | rfl | simp [dot,funext_iff,Fin.forall_fin_succ] at eq
  · intro y _ z _ _
    simpa only [edge,decide_eq_true_eq] using dot_edge l (h l (by simp)).2 y z

/- With the item labels fixed, a diameter records just its oriented subset.
   L bounds only the ends of caps, so the smaller outside complex at a cap
   can use its left endpoint as L while retaining all its diameters. -/
namespace Fixed

open VVQAux.Inner
open scoped BigOperators
variable {c M : ℕ}
private abbrev Sub (c : ℕ) := Finset (Fin c)
abbrev X (c M : ℕ) := Sum (Sub c) (Cap c M)
private noncomputable instance : LinearOrder (X c M) := CMADMAux.enumOrder _
private noncomputable instance (priority := 2100) : DecidableEq (X c M) := (inferInstance : LinearOrder (X c M)).toDecidableEq
attribute [local instance 5] Classical.propDecidable
set_option maxHeartbeats 1600000

private def diameterOK (rb : Bool) (W S : Sub c) := S ⊆ W ∧ (rb = true → S.Nonempty)
private def capOK (m : Fin c → ℕ) (W : Sub c) (L : ℕ) (v : Cap c M) :=
  v.supp.Nonempty ∧ v.supp ⊆ W ∧ finish m v ≤ L
private def leftD (m : Fin c → ℕ) (a : ℕ) (S : Sub c) (v : Cap c M) :=
  (finish m v ≤ a + mass m S ∧ v.supp ⊆ S) ∨
  (a + mass m S ≤ v.start.val ∧ Disjoint S v.supp)
noncomputable def edge (m : Fin c → ℕ) (a : ℕ) : X c M → X c M → Bool
  | .inl S,.inl T => decide (S ⊆ T ∨ T ⊆ S)
  | .inl S,.inr v | .inr v,.inl S => decide (leftD m a S v)
  | .inr u,.inr v => adj m u v
noncomputable def pick (P : X c M → Prop) : Finset (X c M) := by
  classical exact Finset.univ.filter P
private theorem mpick (P : X c M → Prop) (x : X c M) : x ∈ pick P ↔ P x := by classical simp [pick]
noncomputable def ds (W : Sub c) (rb : Bool) : Finset (X c M) :=
  pick fun x => match x with | .inl S => diameterOK rb W S | .inr _ => False
noncomputable def cs (m : Fin c → ℕ) (W : Sub c) (L : ℕ) : Finset (X c M) :=
  pick fun x => match x with | .inl _ => False | .inr v => capOK m W L v
def weight (m : Fin c → ℕ) : X c M → ℕ
  | .inl _ => 0 | .inr v => key m v
def degree (W : Sub c) (rb : Bool) : ℤ := W.card - (if rb then 1 else 0 : ℤ)

private theorem cmEmpty {T : Type} [LinearOrder T] [Fintype T] (r : T → T → Bool) :
    CMADMAux.CMdim (flag ∅ r) (-1) := by
  classical
  have eq : flag ∅ r = {∅} := by ext C; by_cases h : C = ∅ <;> simp [mem_flag,h]
  have hK := flag_complex (∅ : Finset T) r
  rw [eq] at hK ⊢
  have hd : F1.dim ({∅} : Finset (Finset T)) = -1 := by simp [F1.dim]
  refine ⟨?_,CMADMAux.cm_small hK (by omega),hd⟩
  intro C hc
  simp only [F1.facets,Finset.mem_filter,Finset.mem_singleton] at hc
  have z : C = ∅ := hc.1
  simp [z,hd,F1.dim]

theorem base (m : Fin c → ℕ) (a : ℕ) (W : Sub c) (rb : Bool) :
    CMADMAux.CMdim (flag (ds (M := M) W rb) (edge m a)) (degree W rb) := by
  classical
  let B := (CMADMAux.supportSelection W W.card le_rfl).carrier
  have mb (S : Sub c) : S ∈ B ↔ S.Nonempty ∧ S ⊆ W := by
    rw [CMADMAux.mem_supportSelection]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,Finset.card_le_card h.2⟩⟩
  let A := if rb then B else insert ∅ B
  have ma (S : Sub c) : S ∈ A ↔ diameterOK rb W S := by
    cases rb <;> by_cases z : S = ∅
    all_goals first | subst S; simp [A,mb,diameterOK] |
      simp [A,mb,diameterOK,z,Finset.nonempty_iff_ne_empty]
  by_cases wn : W.Nonempty
  · have hB := CMADMAux.CMdim_supportSelection W W.card le_rfl wn
    have hA : @CMADMAux.CMdim _ (CMADMAux.enumOrder _) (CMADMAux.orderComplex A) (degree W rb) := by
      cases rb
      · have h := CMADMAux.CMdim_adjoin_min (CMADMAux.enumOrder _) (A := B) ∅
          (fun S hS => Finset.empty_ssubset.mpr ((mb S).mp hS).1) hB
        simpa [A,degree] using h
      · simpa [A,B,degree] using hB
    let cmp (S T : Sub c) := decide (S ⊆ T ∨ T ⊆ S)
    have eq : flag A cmp = CMADMAux.orderComplex A := by
      ext C
      rw [mem_flag,CMADMAux.mem_orderComplex]
      simp only [cmp,decide_eq_true_eq]
      constructor
      · rintro ⟨sub,cl⟩
        refine ⟨sub,fun S hS T hT => ?_⟩
        by_cases st : S = T
        · subst T; exact Or.inl le_rfl
        · exact cl S hS T hT st
      · exact fun ⟨sub,cl⟩ => ⟨sub,fun S hS T hT _ => cl S hS T hT⟩
    apply @flag_chart _ _ _ (CMADMAux.enumOrder _) _ _ A _ cmp Sum.inl
    · intro x
      cases x <;> simp [ds,mpick,ma]
    · exact fun _ _ _ _ eq => Sum.inl.inj eq
    · intros; rfl
    · rw [eq]; exact hA
  · have we := Finset.not_nonempty_iff_eq_empty.mp wn
    subst W
    cases rb
    · have eq : ds (M := M) (∅ : Sub c) false = {Sum.inl ∅} := by
        ext x; cases x <;> simp [ds,mpick,diameterOK]
      rw [eq]
      apply discrete_CM (Finset.singleton_nonempty _)
      simp
    · have eq : ds (M := M) (∅ : Sub c) true = ∅ := by
        ext x; cases x <;> simp [ds,mpick,diameterOK]
      rw [eq]
      simpa [degree] using cmEmpty (edge (M := M) m a)

noncomputable def ins (m : Fin c → ℕ) (v : Cap c M) : Finset (X c M) :=
  pick fun x => match x with
    | .inl _ => False
    | .inr u => u.supp.Nonempty ∧ inside m u v
noncomputable def out (m : Fin c → ℕ) (a : ℕ) (W : Sub c) (rb : Bool)
    (v : Cap c M) : Finset (X c M) :=
  pick fun x => match x with
    | .inl S => diameterOK rb W S ∧ leftD m a S v
    | .inr u => u.supp.Nonempty ∧ u.supp ⊆ W ∧ before m u v

theorem parts (m : Fin c → ℕ) (pos : ∀ i, 0 < m i) (a L : ℕ) (W : Sub c)
    (rb : Bool) {v : Cap c M} (hv : capOK m W L v) :
    neighbors (ds W rb ∪ (cs m W L).filter (fun x => weight m x < key m v)) (edge m a) (.inr v) =
      ins m v ∪ out m a W rb v := by
  classical
  ext x
  cases x with
  | inl S => simp [neighbors,ds,cs,ins,out,mpick,edge]
  | inr u =>
    have i := @inside_lt c M m pos u v
    have j := @inside_lt c M m pos v u
    have k := @before_lt c M m u v
    have l := @before_lt c M m v u
    have inc : inside m u v → u.supp ⊆ W ∧ finish m u ≤ L :=
      fun h => ⟨h.2.2.le.trans hv.2.1,h.2.1.trans hv.2.2⟩
    have bef : before m u v → finish m u ≤ L := by
      intro h; have := h.1; have := hv.2.2; unfold finish at *; omega
    rw [neighbors,Finset.mem_filter,Finset.mem_union,Finset.mem_filter,Finset.mem_union]
    simp only [cs,ds,mpick,weight,edge,ins,out,Inner.adj,decide_eq_true_eq,capOK,Sum.inr.injEq,false_or]
    have kn : key m u < key m v → u ≠ v := fun lt eq => lt.ne (congrArg (key m) eq)
    grind

theorem innerCM (m : Fin c → ℕ) (pos : ∀ i, 0 < m i) (a : ℕ) {v : Cap c M}
    (vn : v.supp.Nonempty) (bd : finish m v ≤ M) :
    CMADMAux.CMdim (flag (ins m v) (edge m a)) ((v.supp.card : ℤ)-2) := by
  classical
  have lim : mass m v.supp + 1 ≤ M := by unfold finish at bd; omega
  have cm := full_cm m pos v.supp vn lim
  have val {u : Cap c M} (h : fits m v.supp u) :
      (translate v.start.val u).start.val = v.start.val + u.start.val := by
    apply put_val
    have := h.2.2
    unfold finish at bd this
    omega
  have fin {u : Cap c M} (h : fits m v.supp u) :
      finish m (translate v.start.val u) = v.start.val + finish m u := by
    simp only [finish,val h,Nat.add_assoc]; rfl
  apply flag_chart (fun u => Sum.inr (translate v.start.val u)) _ _ _ cm
  · intro x
    cases x with
    | inl => simp [ins,mpick]
    | inr u =>
      simp only [ins,mpick,Sum.inr.injEq,mem_vertices]
      constructor
      · rintro ⟨un,lo,hi,sub⟩
        let w : Cap c M := ⟨put M (u.start.val-v.start.val),u.supp⟩
        have sw : w.start.val = u.start.val-v.start.val := put_val (by have := u.start.isLt; omega)
        have fit : fits m v.supp w := by
          refine ⟨un,sub,?_⟩
          change w.start.val + mass m u.supp + 1 ≤ _
          rw [sw]
          change v.start.val ≤ u.start.val at lo
          unfold finish at hi
          omega
        exact ⟨w,fit,Cap.ext (Fin.ext (by rw [val fit,sw]; change v.start.val ≤ u.start.val at lo; omega)) rfl⟩
      · rintro ⟨w,fit,rfl⟩
        refine ⟨fit.1,?_,?_,fit.2.1⟩
        · change v.start.val ≤ _; rw [val fit]; omega
        · rw [fin fit]; have le := fit.2.2; change v.start.val + finish m w ≤ v.start.val + mass m v.supp + 1; omega
  · intro u hu w hw eq
    have eq' := Sum.inr.inj eq
    have s := congrArg (fun t : Cap c M => t.start.val) eq'
    rw [val (mem_vertices.mp hu),val (mem_vertices.mp hw)] at s
    have same := congrArg Cap.supp eq'
    exact Cap.ext (Fin.ext (by omega)) same
  · intro u hu w hw _
    have h := mem_vertices.mp hu
    have k := mem_vertices.mp hw
    change adj m (translate _ u) (translate _ w) = true ↔ adj m u w = true
    simp only [Inner.adj,inside,before,Fin.le_def,val h,val k,fin h,fin k,decide_eq_true_eq,
      Nat.add_le_add_iff_left]
    rfl

private def liftS (m : Fin c → ℕ) (a : ℕ) (v : Cap c M) (S : Sub c) :=
  if a + mass m S ≤ v.start.val then S else S ∪ v.supp
def liftV (m : Fin c → ℕ) (a : ℕ) (v : Cap c M) : X c M → X c M
  | .inl S => .inl (liftS m a v S)
  | .inr u => .inr u
private theorem outerCM (m : Fin c → ℕ) (a : ℕ) (W : Sub c) (rb : Bool)
    (rb0 : rb = true → a = 0) {v : Cap c M} (vw : v.supp ⊆ W) (vn : v.supp.Nonempty)
    {d : ℤ} (ih : CMADMAux.CMdim (flag (ds (W \ v.supp) rb ∪ cs m (W \ v.supp) v.start.val)
        (edge (M := M) m a)) d) :
    CMADMAux.CMdim (flag (out m a W rb v) (edge m a)) d := by
  classical
  let R := W \ v.supp
  have liftlate (S : Sub c) (hs : S ⊆ R) (hlt : ¬a + mass m S ≤ v.start.val) :
      liftS m a v S = S ∪ v.supp ∧ mass m (liftS m a v S) = mass m S + mass m v.supp := by
    rw [liftS,if_neg hlt]
    exact ⟨rfl,Finset.sum_union (rem_sub hs).2⟩
  have rem (S : Sub c) (hs : S ⊆ R) : liftS m a v S \ v.supp = S := by
    unfold liftS
    split
    · exact Finset.sdiff_eq_self_iff_disjoint.mpr (rem_sub hs).2
    · ext i
      have dn : i ∈ S → i ∉ v.supp := fun hi => Finset.disjoint_left.mp (rem_sub hs).2 hi
      simp only [Finset.mem_sdiff,Finset.mem_union]
      tauto
  have lm (S T : Sub c) (hs : S ⊆ R) (ht : T ⊆ R) :
      liftS m a v S ⊆ liftS m a v T ↔ S ⊆ T := by
    refine ⟨fun le => ?_,?_⟩
    · rw [← rem S hs,← rem T ht]; exact fun i hi => Finset.mem_sdiff.mpr ⟨le (Finset.mem_sdiff.mp hi).1,(Finset.mem_sdiff.mp hi).2⟩
    · intro le
      have w := mass_mono m le
      unfold liftS
      split_ifs <;> first | assumption | exact le.trans Finset.subset_union_left |
        exact Finset.union_subset_union le (Finset.Subset.refl _) | omega
  have incD (S : Sub c) (hs : diameterOK rb R S) :
      diameterOK rb W (liftS m a v S) ∧ leftD m a (liftS m a v S) v := by
    by_cases h : a + mass m S ≤ v.start.val
    · rw [liftS,if_pos h]
      exact ⟨⟨(rem_sub hs.1).1,hs.2⟩,Or.inr ⟨h,(rem_sub hs.1).2⟩⟩
    · obtain ⟨su,w⟩ := liftlate S hs.1 h
      refine ⟨⟨su ▸ Finset.union_subset (rem_sub hs.1).1 vw,fun _ => su ▸ vn.mono Finset.subset_union_right⟩,
        Or.inl ⟨?_,su ▸ Finset.subset_union_right⟩⟩
      rw [w]; unfold finish; omega
  have dlookup (S : Sub c) (hs : diameterOK rb W S) (hl : leftD m a S v) :
      ∃ T, diameterOK rb R T ∧ liftS m a v T = S := by
    rcases hl with ⟨fin,inc⟩ | ⟨le,dis⟩
    · let T := S \ v.supp
      have sub : T ⊆ R := fun i hi => Finset.mem_sdiff.mpr ⟨hs.1 (Finset.mem_sdiff.mp hi).1,(Finset.mem_sdiff.mp hi).2⟩
      have w := mass_diff m inc
      have late : ¬a + mass m T ≤ v.start.val := by dsimp [T]; unfold finish at fin; omega
      have nz : rb = true → T.Nonempty := by
        intro b
        by_contra! eq
        simp [eq,mass,rb0 b] at late
      exact ⟨T,⟨sub,nz⟩,(liftlate T sub late).1.trans (Finset.sdiff_union_of_subset inc)⟩
    · exact ⟨S,⟨fun i hi => Finset.mem_sdiff.mpr ⟨hs.1 hi,Finset.disjoint_left.mp dis hi⟩,hs.2⟩,
        if_pos le⟩
  have inter (S : Sub c) (u : Cap c M) (hs : S ⊆ R) (hu : capOK m R v.start.val u) :
      leftD m a (liftS m a v S) u ↔ leftD m a S u := by
    by_cases early : a + mass m S ≤ v.start.val
    · rw [liftS,if_pos early]
    · obtain ⟨su,w⟩ := liftlate S hs early
      have en := hu.2.2
      have us : u.start.val < finish m u := by unfold finish; omega
      unfold leftD; rw [w,su,sub_remove (rem_sub hu.2.1).2]
      constructor <;> rintro (⟨_,h⟩ | ⟨_,_⟩) <;> first | exact Or.inl ⟨by omega,h⟩ | omega
  apply flag_chart (liftV m a v) _ _ _ ih
  · intro x
    simp only [out,mpick,Finset.mem_union]
    cases x with
    | inl S =>
      constructor
      · rintro ⟨ds',hl⟩
        obtain ⟨T,ht,eq⟩ := dlookup S ds' hl
        exact ⟨.inl T,Or.inl ((mpick ..).mpr ht),congrArg Sum.inl eq⟩
      · rintro ⟨y,hy,he⟩
        cases y with
        | inl T =>
          simp only [ds,cs,mpick,or_false] at hy
          cases Sum.inl.inj he; exact incD T hy
        | inr u => contradiction
    | inr u =>
      constructor
      · rintro ⟨un,uw,le,dis⟩
        exact ⟨.inr u,Or.inr ((mpick ..).mpr ⟨un,fun i hi =>
          Finset.mem_sdiff.mpr ⟨uw hi,Finset.disjoint_left.mp dis hi⟩,le⟩),rfl⟩
      · rintro ⟨y,hy,he⟩
        cases y with
        | inl S => contradiction
        | inr w =>
          cases Sum.inr.inj he
          simp only [ds,cs,mpick,false_or] at hy
          exact ⟨hy.1,(rem_sub hy.2.1).1,hy.2.2,(rem_sub hy.2.1).2⟩
  · intro x hx y hy eq
    cases x <;> cases y <;> simp only [liftV,Sum.inl.injEq,Sum.inr.injEq] at eq ⊢
    all_goals try first | contradiction | assumption
    next S T =>
      simp only [ds,cs,Finset.mem_union,mpick,or_false] at hx hy
      rw [← rem S hx.1,← rem T hy.1,eq]
  · intro x hx y hy _
    cases x <;> cases y <;>
      simp only [ds,cs,Finset.mem_union,mpick,or_false,false_or] at hx hy <;>
      simp only [liftV,edge,decide_eq_true_eq]
    · rw [lm _ _ hx.1 hy.1,lm _ _ hy.1 hx.1]
    · exact inter _ _ hx.1 hy
    · exact inter _ _ hy.1 hx

theorem core (m : Fin c → ℕ) (pos : ∀ i, 0 < m i) (a L : ℕ) (W : Sub c)
    (rb : Bool) (rb0 : rb = true → a = 0) (bd : L ≤ M) :
    CMADMAux.CMdim (flag (ds W rb ∪ cs m W L) (edge (M := M) m a)) (degree W rb) := by
  classical
  generalize kEq : W.card = k
  induction k using Nat.strong_induction_on generalizing W L with
  | h k rec =>
    have init : Initial (ds (M := M) W rb) (cs m W L) (weight m) (ds W rb ∪ cs m W L) :=
      ⟨Finset.subset_union_left,fun _ hx => hx,fun _ _ _ _ hy _ => Finset.mem_union_right _ hy⟩
    refine stage_induction (base m a W rb) ?_ ?_ _ init
    · intro x hx y hy _ eq
      cases x <;> cases y <;> simp only [cs,mpick] at hx hy
      all_goals first | contradiction | exact ties pos eq
    · intro x hx _
      cases x with
      | inl S => exact ((mpick ..).mp hx : False).elim
      | inr v =>
        have hv : capOK m W L v := (mpick ..).mp hx
        have smaller : (W \ v.supp).card < k := by
          have := Finset.card_sdiff_add_card_eq_card hv.2.1
          have := Finset.card_pos.mpr hv.1
          omega
        have ih : CMADMAux.CMdim (flag (ds (W \ v.supp) rb ∪ cs m (W \ v.supp) v.start.val)
            (edge (M := M) m a)) (degree (W \ v.supp) rb) := by
          apply rec _ smaller (W := W \ v.supp) (L := v.start.val) <;> first | rfl | exact Nat.le_of_lt_succ v.start.isLt
        have inner := innerCM m pos a hv.1 (hv.2.2.trans bd)
        have outer := outerCM m a W rb rb0 hv.2.1 hv.1 ih
        have dis : Disjoint (ins m v) (out m a W rb v) := by
          apply Finset.disjoint_left.mpr
          intro x hx hy
          cases x with
          | inl S => exact (mpick ..).mp hx
          | inr u =>
            have hi : inside m u v := ((mpick ..).mp hx).2
            have ho : before m u v := ((mpick ..).mp hy).2.2
            have s : v.start.val ≤ u.start.val := hi.1
            have f := ho.1; unfold finish at f; omega
        have cross : ∀ x ∈ ins m v, ∀ y ∈ out m a W rb v,
            edge m a x y = true ∧ edge m a y x = true := by
          intro x hx y hy
          cases x with
          | inl => exact ((mpick ..).mp hx : False).elim
          | inr u =>
            have hu : inside m u v := ((mpick ..).mp hx).2
            cases y with
            | inl S =>
              have hd : leftD m a S v := ((mpick ..).mp hy).2
              have small : leftD m a S u := hd.elim
                (fun h => Or.inl ⟨hu.2.1.trans h.1,hu.2.2.le.trans h.2⟩)
                (fun h => Or.inr ⟨h.1.trans hu.1,h.2.mono_right hu.2.2.le⟩)
              exact ⟨decide_eq_true small,decide_eq_true small⟩
            | inr w =>
              exact inside_outer_cross hu (Or.inl (((mpick ..).mp hy).2.2 : before m w v))
        have h := flag_split dis cross inner outer
        have cnt := Finset.card_sdiff_add_card_eq_card hv.2.1
        have de : (v.supp.card : ℤ)-2 + degree (W \ v.supp) rb + 1 = degree W rb - 1 := by
          unfold degree; split_ifs <;> omega
        rw [de] at h
        exact Eq.mpr (congrArg (fun Z : Finset (X c M) => CMADMAux.CMdim (flag Z (edge m a)) (degree W rb-1))
          (parts m pos a L W rb hv)) h

end Fixed

namespace Labels

open scoped BigOperators
set_option maxHeartbeats 1200000
abbrev Slot (c : ℕ) := Bool × Fin c
private abbrev Mask (c : ℕ) := Slot c → Finset Bool
variable {e : List ℕ} {c : ℕ}

private def useAt (x : V e) (j : Slot e.length) : Option Bool :=
  match x with
  | .N (.D _ p _ q) => if j.1 then p j.2 else q j.2
  | .C _ I => (I j.2).map (fun t => if j.1 then t.1 else t.2)
  | _ => none
def allowed (A : Mask e.length) (x : V e) :=
  ∀ j b, useAt x j = some b → b ∈ A j
noncomputable def vertices (e : List ℕ) (A : Mask e.length) :=
  (qverts [] [] e).filter (fun x => @decide (allowed A x) (Classical.propDecidable _))
private theorem mvtx (A : Mask e.length) (x : V e) :
    x ∈ vertices e A ↔ L40VVQ.isVx [] [] e x = true ∧ allowed A x := by
  classical simp [vertices,qverts]

private def clash (x y : V e) (j : Slot e.length) :=
  useAt x j = some true ∧ useAt y j = some false

theorem consistent {x y : V e} (hx : L40VVQ.isVx [] [] e x = true)
    (hy : L40VVQ.isVx [] [] e y = true) (ed : qadj [] [] e x y = true) (j : Slot e.length) :
    ¬clash x y j := by
  obtain ⟨b,i⟩ := j
  have dd (s t s' t' : Lab 0) (p q p' q' : Lab e.length)
      (h : L40VVQ.rule [] [] e (.D s p t q) (.D s' p' t' q') = true) :
      (p i = none ∨ p i = p' i) ∧ (q' i = none ∨ q' i = q i) := by
    rw [modelDD] at h
    simp only [incl,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1.2 i,h.2 i⟩
  have dc (l : ℕ) (I : Item e.length) (s t : Lab 0) (p q : Lab e.length)
      (vv : L40VVQ.isVx [] [] e (.N (.D s p t q)) = true)
      (h : capN [] [] e l I (.D s p t q) = true) :
      ∀ o k, I i = some (o,k) → (p i = some o ∧ q i = none) ∨ (p i = none ∧ q i = some k) := by
    intro o k use
    simp only [L40VVQ.isVx,Bool.and_eq_true,decide_eq_true_eq] at vv
    have sp := vv.1.2 i
    simp only [capN,Bool.or_eq_true,Bool.and_eq_true,orientIn,halfIn,decide_eq_true_eq] at h
    rcases h with h | h
    · have := h.2 i
      cases ep : p i <;> cases eq : q i <;> simp_all
    · have := h.2 i
      cases ep : p i <;> cases eq : q i <;> simp_all
  have cc (l t : ℕ) (I J : Item e.length) (h : capcap e l I t J = true) :
      I i = none ∨ J i = none ∨ I i = J i := by
    simp only [capcap,Bool.and_eq_true,Bool.or_eq_true,inclI,disjI,decide_eq_true_eq] at h
    rcases h.2 with (h|h)|h
    · rcases h.2 i with z|z <;> tauto
    · rcases h.2 i with z|z <;> grind
    · rcases h.2 i with z|z <;> tauto
  cases x with
  | N x =>
    cases x with
    | F | T => simp [clash,useAt]
    | D s p t q =>
      cases y with
      | N y =>
        cases y with
        | F | T => simp [clash,useAt]
        | D s' p' t' q' =>
          change (_ || _) = true at ed
          simp only [Bool.or_eq_true] at ed
          rcases ed with h|h
          all_goals obtain ⟨hp,hq⟩ := dd _ _ _ _ _ _ _ _ h
          all_goals cases b <;> simp [clash,useAt] <;> grind
      | C l I =>
        have h := dc _ _ _ _ _ _ hx ed
        cases z : I i with
        | none => simp [clash,useAt,z]
        | some z' =>
          obtain ⟨o,k⟩ := z'
          rcases h o k z with ⟨hp,hq⟩|⟨hp,hq⟩ <;> cases b <;> simp [clash,useAt,hp,hq,z]
  | C l I =>
    cases y with
    | N y =>
      cases y with
      | F | T => simp [clash,useAt]
      | D s p t q =>
        have h := dc _ _ _ _ _ _ hy ed
        cases z : I i with
        | none => simp [clash,useAt,z]
        | some z' =>
          obtain ⟨o,k⟩ := z'
          rcases h o k z with ⟨hp,hq⟩|⟨hp,hq⟩ <;> cases b <;> simp [clash,useAt,hp,hq,z]
    | C t J =>
      rcases cc _ _ _ _ ed with z|z|z <;> simp [clash,useAt,z] <;> grind

noncomputable abbrev complex (e : List ℕ) (A : Mask e.length) := flag (vertices e A) (qadj [] [] e)
def replace (A : Mask c) (j : Slot c) (B : Finset Bool) : Mask c :=
  Function.update A j B
noncomputable def active (A : Mask c) : Finset (Fin c) := Finset.univ.filter
  fun i => (A (true,i)).Nonempty ∧ (A (false,i)).Nonempty
def gap (A : Mask c) := ∃ i, A (true,i) = ∅ ∧ A (false,i) = ∅
private noncomputable def dimMask (A : Mask c) : ℤ := by
  classical exact (active A).card - (if gap A then 1 else 0 : ℤ)
private theorem restrict_mem (A : Mask e.length) (j : Slot e.length) (B : Finset Bool) (sub : B ⊆ A j)
    (x : V e) :
    x ∈ vertices e (replace A j B) ↔ x ∈ vertices e A ∧ ∀ b, useAt x j = some b → b ∈ B := by
  simp only [mvtx]
  unfold allowed
  constructor
  · rintro ⟨v,h⟩
    have hj : ∀ b, useAt x j = some b → b ∈ B := by simpa [replace] using h j
    refine ⟨⟨v,fun i b eq => ?_⟩,hj⟩
    by_cases ix : i = j
    · subst i; exact sub (hj b eq)
    · simpa [replace,Function.update_of_ne ix] using h i b eq
  · rintro ⟨⟨v,h⟩,extra⟩
    refine ⟨v,fun i b eq => ?_⟩
    by_cases ix : i = j
    · subst i; simpa [replace] using extra b eq
    · simpa [replace,Function.update_of_ne ix] using h i b eq

section Gluing
attribute [local instance 2000] LinearOrder.toDecidableEq

theorem cover (A : Mask e.length) (j : Slot e.length) (full : A j = Finset.univ) :
    complex e A = complex e (replace A j {true}) ∪ complex e (replace A j {false}) ∧
    complex e (replace A j {true}) ∩ complex e (replace A j {false}) = complex e (replace A j ∅) := by
  classical
  have m (B : Finset Bool) := restrict_mem A j B (by rw [full]; exact Finset.subset_univ _)
  have coverFace {C : Finset (V e)} (hc : C ∈ complex e A) :
      (∀ x ∈ C, useAt x j ≠ some true) ∨ (∀ x ∈ C, useAt x j ≠ some false) := by
    by_cases h : ∀ x ∈ C, useAt x j ≠ some true
    · exact Or.inl h
    · push_neg at h
      obtain ⟨x,hx,xt⟩ := h
      obtain ⟨sub,cl⟩ := mem_flag.mp hc
      refine Or.inr (fun y hy yf => ?_)
      by_cases ne : x = y
      · subst y; simp_all
      · exact consistent ((mvtx ..).mp (sub hx)).1 ((mvtx ..).mp (sub hy)).1 (cl x hx y hy ne) j ⟨xt,yf⟩
  have restrict (C : Finset (V e)) (B : Finset Bool) :
      C ∈ complex e (replace A j B) ↔ C ∈ complex e A ∧ ∀ x ∈ C, ∀ b, useAt x j = some b → b ∈ B := by
    simp only [complex,mem_flag]
    constructor
    · rintro ⟨vs,ed⟩
      exact ⟨⟨fun x hx => ((m B x).mp (vs hx)).1,ed⟩,fun x hx => ((m B x).mp (vs hx)).2⟩
    · rintro ⟨⟨vs,ed⟩,ex⟩
      exact ⟨fun x hx => (m B x).mpr ⟨vs hx,ex x hx⟩,ed⟩
  constructor
  · ext C
    simp only [Finset.mem_union,restrict,Finset.mem_singleton]
    constructor
    · intro hc
      rcases coverFace hc with h|h
      · exact Or.inr ⟨hc,fun x hx b eq => by cases b <;> simp_all⟩
      · exact Or.inl ⟨hc,fun x hx b eq => by cases b <;> simp_all⟩
    · tauto
  · ext C
    simp only [Finset.mem_inter,restrict,Finset.mem_singleton,Finset.notMem_empty]
    grind

end Gluing

private theorem split_dims (A : Mask c) (j : Slot c) (full : A j = Finset.univ) :
    (∀ b, dimMask (replace A j {b}) = dimMask A) ∧
    dimMask A - 1 ≤ dimMask (replace A j ∅) := by
  classical
  have all : (A j).Nonempty := by rw [full]; exact Finset.univ_nonempty
  have act {P : Mask c} {i} : i ∈ active P ↔ (P (true,i)).Nonempty ∧ (P (false,i)).Nonempty := by
    simp [active]
  have gap' {P : Mask c} : gap P ↔ ∃ i, ¬(P (true,i)).Nonempty ∧ ¬(P (false,i)).Nonempty := by
    simp [gap,Finset.not_nonempty_iff_eq_empty]
  have keep (b : Bool) (k : Slot c) : ((replace A j {b}) k).Nonempty ↔ (A k).Nonempty := by
    by_cases h : k = j
    · subst k; simp [replace,all]
    · simp [replace,Function.update_of_ne h]
  have drop (k : Slot c) : ((replace A j ∅) k).Nonempty ↔ k ≠ j ∧ (A k).Nonempty := by
    by_cases h : k = j
    · subst k; simp [replace]
    · simp [replace,Function.update_of_ne h,h]
  have erase : active (replace A j ∅) = (active A).erase j.2 := by
    ext i
    simp only [act,drop,Finset.mem_erase]
    rcases j with ⟨b,k⟩; cases b <;> simp <;> tauto
  constructor
  · intro b
    have eq : active (replace A j {b}) = active A := by ext i; simp [act,keep]
    have gp : gap (replace A j {b}) ↔ gap A := by simp only [gap',keep]
    simp [dimMask,eq,gp]
  · by_cases h : j.2 ∈ active A
    · have gp : gap (replace A j ∅) ↔ gap A := by
        obtain ⟨h₁,h₂⟩ := act.mp h
        simp only [gap',drop]
        constructor
        · rintro ⟨i,p,q⟩
          rcases j with ⟨b,k⟩
          by_cases ik : i = k
          · subst i; cases b <;> simp_all
          · exact ⟨i,fun hi => p ⟨fun eq => ik (congrArg Prod.snd eq),hi⟩,
                fun hi => q ⟨fun eq => ik (congrArg Prod.snd eq),hi⟩⟩
        · rintro ⟨i,p,q⟩
          exact ⟨i,fun h => p h.2,fun h => q h.2⟩
      have hh := Finset.card_erase_add_one h
      simp only [dimMask,erase,gp]; omega
    · simp only [dimMask,erase,Finset.erase_eq_of_notMem h]
      split_ifs <;> omega

private def doubleSlots (A : Mask c) := Finset.univ.filter (fun i => A i = Finset.univ)
section Gluing
attribute [local instance 2000] LinearOrder.toDecidableEq

private theorem inductionMask (e : List ℕ)
    (fixed : ∀ A : Mask e.length, (∀ j, A j ≠ Finset.univ) → CMADMAux.CMdim (complex e A) (dimMask A))
    (A : Mask e.length) : CMADMAux.CMdim (complex e A) (dimMask A) := by
  classical
  generalize kEq : (doubleSlots A).card = k
  induction k using Nat.strong_induction_on generalizing A with
  | h k rec =>
    by_cases base : ∀ j, A j ≠ Finset.univ
    · exact fixed A base
    push_neg at base
    obtain ⟨j,hj⟩ := base
    have shorter (B : Finset Bool) (hB : B ≠ Finset.univ) :
        (doubleSlots (replace A j B)).card < (doubleSlots A).card := by
      have md (P : Mask e.length) (k : Slot e.length) : k ∈ doubleSlots P ↔ P k = Finset.univ := by
        simp only [doubleSlots,Finset.mem_filter,Finset.mem_univ,true_and]
      have eq : doubleSlots (replace A j B) = (doubleSlots A).erase j := by
        ext k
        simp only [md,Finset.mem_erase]
        by_cases h : k = j
        · subst k; simpa only [replace,Function.update_self,ne_self_iff_false,false_and,iff_false] using hB
        · simp only [replace,Function.update_of_ne h]; exact ⟨fun z => ⟨h,z⟩,And.right⟩
      rw [eq]; exact Finset.card_erase_lt_of_mem ((md A j).mpr hj)
    have ih (B : Finset Bool) (ne : B ≠ Finset.univ) : CMADMAux.CMdim (complex e (replace A j B)) (dimMask (replace A j B)) := by
      apply rec _ (kEq ▸ shorter B ne) (A := replace A j B) rfl
    obtain ⟨sd,md⟩ := split_dims A j hj
    obtain ⟨cu,ci⟩ := cover A j hj
    rw [cu]
    refine CMADMAux.cm_glue_ge (A := complex e (replace A j {true})) (B := complex e (replace A j {false}))
      (n := dimMask A) (k := dimMask (replace A j ∅)) ?_ ?_ ?_ md
    · rw [← sd true]; exact ih {true} (by decide)
    · rw [← sd false]; exact ih {false} (by decide)
    · rw [ci]; exact ih ∅ (by decide)

end Gluing

theorem assemble (e : List ℕ) (fixed : ∀ A : Mask e.length, (∀ j, A j ≠ Finset.univ) →
    CMADMAux.CMdim (complex e A) (dimMask A)) : CMADMAux.CMdim (QVV [] [] e) (e.length : ℤ) := by
  classical
  let A : Mask e.length := fun _ => Finset.univ
  have act : active A = Finset.univ := by ext; simp [active,A]
  have g : ¬gap A := by simp [gap,A]
  have v : vertices e A = qverts [] [] e := by ext; simp [mvtx,qverts,allowed,A]
  simpa only [VVQAux.Q_eq_flag,complex,v,dimMask,act,Finset.card_univ,Fintype.card_fin,
    if_neg g,sub_zero] using inductionMask e fixed A

open VVQAux.Inner
private abbrev Sub (c : ℕ) := Finset (Fin c)
abbrev Signs (c : ℕ) := Slot c → Bool
def mask {Z : Type} (f : Fin c → Z) (S : Sub c) (i : Fin c) : Option Z :=
  if i ∈ S then some (f i) else none
def m (e : List ℕ) (i : Fin e.length) := e.get i / 2
private theorem posM (h : EvenRow e) (i : Fin e.length) : 0 < m e i := by
  obtain ⟨even,pos⟩ := h _ (e.get_mem i); unfold m; omega
def diam (e : List ℕ) (f : Signs e.length) (S : Sub e.length) : V e :=
  .N (.D (fun _ => none) (mask (fun i => f (true,i)) S) (fun _ => none)
    (mask (fun i => f (false,i)) (Finset.univ \ S)))
def items (f : Signs c) := mask (fun i => (f (true,i), f (false,i)))
def cap (e : List ℕ) (f : Signs e.length) (s : ℕ) (S : Sub e.length) : V e :=
  .C (put (rk [] [] e) (2*s)) (items f S)
private theorem maskedWeight {Z : Type} (f : Fin e.length → Z) (S : Sub e.length) (h : EvenRow e) :
    (∑ i, if (mask f S i).isSome then e.get i else 0) = 2 * mass (m e) S := by
  classical
  have block (i) : (if (mask f S i).isSome then e.get i else 0) = if i ∈ S then e.get i else 0 := by
    by_cases hi : i ∈ S <;> simp [mask,hi]
  simp_rw [block]
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
  unfold mass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  have := (h _ (e.get_mem i)).1; unfold m; omega
theorem mx (f : Signs e.length) (s : ℕ) (S : Sub e.length) (h : EvenRow e) :
    beta e (2*s) (items f S) = 2*(s+mass (m e) S+1) := by
  unfold beta; rw [show capU e (items f S) = _ from maskedWeight _ S h]; omega
private theorem rk0 (e : List ℕ) : rk [] [] e = e.sum := by simp [rk]
private theorem start2 {s : ℕ} (hs : 2*s ≤ e.sum) :
    (put (rk [] [] e) (2*s)).val = 2*s := put_val (by rwa [rk0])
private theorem inc_mask {Z : Type} (f : Fin c → Z) (S T : Sub c) :
    (∀ i, mask f S i = none ∨ mask f S i = mask f T i) ↔ S ⊆ T := by
  constructor
  · intro h i hi; by_contra hn; simpa [mask,hi,hn] using h i
  · intro h i; by_cases hi : i ∈ S
    · simp [mask,hi,h hi]
    · simp [mask,hi]
private theorem eq_mask {Z : Type} {f : Fin c → Z} {S T : Sub c} (eq : mask f S = mask f T) :
    S = T := le_antisymm ((inc_mask f S T).mp (fun i => Or.inr (congrFun eq i)))
      ((inc_mask f T S).mp (fun i => Or.inr (congrFun eq.symm i)))
private theorem inc_label {Z B : Type} (f : Fin c → Z) (g : Z → B) (S T : Sub c) :
    (∀ i, mask f S i = none ∨ mask (fun i => g (f i)) T i = (mask f S i).map g) ↔ S ⊆ T := by
  constructor
  · intro h i hi; by_contra hn; simpa [mask,hi,hn] using h i
  · intro h i; by_cases hi : i ∈ S
    · simp [mask,hi,h hi]
    · simp [mask,hi]
private theorem di_mask {Z : Type} (f : Fin c → Z) (S T : Sub c) :
    (∀ i, mask f S i = none ∨ mask f T i = none) ↔ Disjoint S T := by
  simp only [Finset.disjoint_left,mask,ite_eq_right_iff,reduceCtorEq,imp_false]
  grind
private theorem comp_sub (S T : Sub c) :
    Finset.univ \ T ⊆ Finset.univ \ S ↔ S ⊆ T := by
  simp only [Finset.subset_iff,Finset.mem_sdiff,Finset.mem_univ,true_and]; grind
private theorem comp_dis (S T : Sub c) : T ⊆ Finset.univ \ S ↔ Disjoint S T := by
  simp only [Finset.subset_iff,Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.disjoint_left]; tauto
private theorem ruleDiam (f : Signs e.length) (h : EvenRow e) (S T : Sub e.length)
    (ne : S ≠ T) :
    qadj [] [] e (diam e f S) (diam e f T) = true ↔ S ⊆ T ∨ T ⊆ S := by
  simp only [diam,qadj,modelDD,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,incl,
    inc_mask,comp_sub,lsize,maskedWeight _ _ h]
  have one {A B : Sub e.length} (n : A ≠ B) (i : A ⊆ B) :=
    mass_strict (posM h) (Finset.ssubset_iff_subset_ne.mpr ⟨i,n⟩)
  have a := one ne; have b := one ne.symm
  grind
private theorem capDiam (f : Signs e.length) (h : EvenRow e) (s : ℕ) (U S : Sub e.length)
    (hs : 2*s ≤ e.sum) :
    qadj [] [] e (cap e f s U) (diam e f S) = true ↔
      (s+mass (m e) U+1 ≤ mass (m e) S ∧ U ⊆ S) ∨
      (mass (m e) S ≤ s ∧ Disjoint S U) := by
  have w : tau [] e (fun _ => none) (mask (fun i => f (true,i)) S) = 2*mass (m e) S := by
    have z : lsize [] (fun _ => none) = 0 := by simp [lsize]
    rw [tau,z,zero_add]; exact maskedWeight (fun i => f (true,i)) S h
  have ori : orientIn (items f U) (mask (fun i => f (true,i)) S) = true ↔ U ⊆ S := by
    have spec := inc_label (fun i => (f (true,i),f (false,i))) Prod.fst U S
    exact ⟨fun z => spec.mp (of_decide_eq_true z),fun z => decide_eq_true (spec.mpr z)⟩
  have half : halfIn (items f U) (mask (fun i => f (false,i)) (Finset.univ \ S)) = true ↔ Disjoint S U := by
    rw [← comp_dis]
    have spec := inc_label (fun i => (f (true,i),f (false,i))) Prod.snd U (Finset.univ \ S)
    exact ⟨fun z => spec.mp (of_decide_eq_true z),fun z => decide_eq_true (spec.mpr z)⟩
  simp only [cap,diam,qadj,capN,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  rw [start2 hs,mx f s U h,ori,half]
  let k := tau [] e (fun _ => none) (mask (fun i => f (true,i)) S)
  have kw : k = 2 * mass (m e) S := w
  change ((2 * (s+mass (m e) U+1) ≤ k ∧ U ⊆ S) ∨ (k ≤ 2*s ∧ Disjoint S U)) ↔ _
  rw [kw]
  constructor <;> rintro (⟨le,z⟩|⟨le,z⟩) <;> first | exact Or.inl ⟨by omega,z⟩ | exact Or.inr ⟨by omega,z⟩
theorem capCap {M : ℕ} (f : Signs e.length) (h : EvenRow e) (u v : Cap e.length M)
    (hu : 2*u.start.val ≤ e.sum) (hv : 2*v.start.val ≤ e.sum) :
    qadj [] [] e (cap e f u.start.val u.supp) (cap e f v.start.val v.supp) = true ↔
    adj (m e) u v = true := by
  classical
  have nest (x y : Cap e.length M) (lo : y.start.val ≤ x.start.val)
      (hi : finish (m e) x ≤ finish (m e) y) (sub : x.supp ⊆ y.supp) :
      (¬(x.start.val = y.start.val ∧ finish (m e) x = finish (m e) y)) ↔ x.supp ⊂ y.supp := by
    rw [Finset.ssubset_iff_subset_ne,and_iff_right sub]
    constructor
    · intro neq eq; apply neq; unfold finish at hi ⊢; rw [eq] at hi ⊢; constructor <;> omega
    · intro ne ⟨st,fin⟩
      have := mass_strict (posM h) (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)
      unfold finish at fin; omega
  have z₁ := nest u v
  have z₂ := nest v u
  have pu : u.start.val < finish (m e) u := by unfold finish; omega
  have pv : v.start.val < finish (m e) v := by unfold finish; omega
  simp only [cap,qadj,capcap,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_false_imp,
    decide_eq_true_eq,decide_eq_false_iff_not]
  rw [start2 hu,start2 hv,mx f _ _ h,mx f _ _ h]
  have ci (A B : Sub e.length) : inclI (items f A) (items f B) = true ↔ A ⊆ B := by
    have spec := inc_mask (fun i => (f (true,i),f (false,i))) A B
    exact ⟨fun z => spec.mp (of_decide_eq_true z),fun z => decide_eq_true (spec.mpr z)⟩
  have di (A B : Sub e.length) : disjI (items f A) (items f B) = true ↔ Disjoint A B := by
    have spec := di_mask (fun i => (f (true,i),f (false,i))) A B
    exact ⟨fun z => spec.mp (of_decide_eq_true z),fun z => decide_eq_true (spec.mpr z)⟩
  have cadj : Inner.adj (m e) u v = true ↔ inside (m e) u v ∨ inside (m e) v u ∨
      before (m e) u v ∨ before (m e) v u := ⟨of_decide_eq_true,decide_eq_true⟩
  simp only [ci,di,cadj,inside,before,Fin.le_def]
  change _ ↔ (v.start.val ≤ u.start.val ∧ finish (m e) u ≤ finish (m e) v ∧ u.supp ⊂ v.supp) ∨
    (u.start.val ≤ v.start.val ∧ finish (m e) v ≤ finish (m e) u ∧ v.supp ⊂ u.supp) ∨
    (finish (m e) u ≤ v.start.val ∧ Disjoint u.supp v.supp) ∨
    (finish (m e) v ≤ u.start.val ∧ Disjoint v.supp u.supp)
  have le2 (x y : ℕ) : 2*x ≤ 2*y ↔ x ≤ y := by omega
  have eq2 (x y : ℕ) : 2*x = 2*y ↔ x = y := by omega
  simp only [le2,eq2]
  constructor
  · rintro ⟨ne,((⟨⟨lo,hi⟩,su⟩|⟨⟨lo,hi⟩,su⟩)|⟨(le|le),dis⟩)⟩
    · exact Or.inl ⟨lo,hi,(z₁ lo hi su).mp (fun ⟨st,en⟩ => ne st en)⟩
    · exact Or.inr (Or.inl ⟨lo,hi,(z₂ lo hi su).mp (fun ⟨st,en⟩ => ne st.symm en.symm)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨le,dis⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨le,dis.symm⟩))
  · rintro (⟨lo,hi,su⟩|⟨lo,hi,su⟩|⟨le,dis⟩|⟨le,dis⟩)
    · exact ⟨fun st en => (z₁ lo hi su.le).mpr su ⟨st,en⟩,Or.inl (Or.inl ⟨⟨lo,hi⟩,su.le⟩)⟩
    · exact ⟨fun st en => (z₂ lo hi su.le).mpr su ⟨st.symm,en.symm⟩,Or.inl (Or.inr ⟨⟨lo,hi⟩,su.le⟩)⟩
    · exact ⟨fun st _ => (lt_of_lt_of_le pu le).ne st,Or.inr ⟨Or.inl le,dis⟩⟩
    · exact ⟨fun st _ => (lt_of_lt_of_le pv le).ne st.symm,Or.inr ⟨Or.inr le,dis.symm⟩⟩

noncomputable def signs (A : Mask c) (j : Slot c) : Bool :=
  if true ∈ A j then true else false
private theorem sign_mem {A : Mask c} {j : Slot c} (hn : (A j).Nonempty) : signs A j ∈ A j := by
  by_cases ht : true ∈ A j
  · simpa only [signs,if_pos ht] using ht
  · obtain ⟨b,hb⟩ := hn; cases b
    · simpa only [signs,if_neg ht] using hb
    · exact (ht hb).elim
private theorem uniqueSign (A : Mask c) (lim : ∀ j, A j ≠ Finset.univ) (j : Slot c) (b : Bool)
    (hb : b ∈ A j) : b = signs A j := by
  cases b
  · have no : true ∉ A j := by
      intro yes; apply lim j; ext k; cases k <;> simp [yes,hb]
    simp [signs,no]
  · simp [signs,hb]
def good (A : Mask c) (S : Sub c) :=
  (∀ i ∈ S, (A (true,i)).Nonempty) ∧ (∀ i, i ∉ S → (A (false,i)).Nonempty)
private theorem allowedD (A : Mask e.length) (S : Sub e.length) :
    allowed A (diam e (signs A) S) ↔ good A S := by
  constructor
  · intro ad
    constructor
    · intro i hi; exact ⟨_,ad (true,i) (signs A (true,i)) (by simp [useAt,diam,mask,hi])⟩
    · intro i hi; exact ⟨_,ad (false,i) (signs A (false,i)) (by simp [useAt,diam,mask,hi])⟩
  · rintro ⟨hp,hq⟩ ⟨b,i⟩ k eq
    cases b <;> by_cases hi : i ∈ S <;> simp [useAt,diam,mask,hi] at eq
    all_goals subst k; first | exact sign_mem (hp i hi) | exact sign_mem (hq i hi)
private theorem allowedC (A : Mask e.length) (s : ℕ) (S : Sub e.length) :
    allowed A (cap e (signs A) s S) ↔ S ⊆ active A := by
  constructor
  · intro ad i hi
    simp only [active,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨⟨_,ad (true,i) (signs A (true,i)) (by simp [useAt,cap,items,mask,hi])⟩,
      ⟨_,ad (false,i) (signs A (false,i)) (by simp [useAt,cap,items,mask,hi])⟩⟩
  · rintro sub ⟨b,i⟩ k eq
    by_cases hi : i ∈ S
    · have both := (Finset.mem_filter.mp (sub hi)).2
      cases b <;> simp [useAt,cap,items,mask,hi] at eq <;> subst k
      · exact sign_mem both.2
      · exact sign_mem both.1
    · simp [useAt,cap,items,mask,hi] at eq

private theorem vertexNormal (A : Mask e.length) (lim : ∀ j, A j ≠ Finset.univ) (h : EvenRow e) (x : V e) :
    x ∈ vertices e A ↔ (∃ S, good A S ∧ diam e (signs A) S = x) ∨
      ∃ s S, S.Nonempty ∧ S ⊆ active A ∧ s+mass (m e) S+1 ≤ e.sum/2 ∧ cap e (signs A) s S = x := by
  classical
  rw [mvtx]
  constructor
  · rintro ⟨v,ad⟩
    cases x with
    | N x =>
      cases x with
      | F => simp [modelF h] at v
      | T => simp [modelT h] at v
      | D s p t q =>
        let S := Finset.univ.filter (fun i => p i ≠ none)
        have ms (i) : i ∈ S ↔ p i ≠ none := by simp [S]
        have sp := (modelD h ..).mp v
        have eq : diam e (signs A) S = .N (.D s p t q) := by
          have hs : s = fun _ => none := Subsingleton.elim _ _
          have ht : t = fun _ => none := Subsingleton.elim _ _
          simp only [diam,VVx.N.injEq,MVx.D.injEq,hs,ht,true_and]
          constructor
          · funext i
            cases z : p i with
            | none => simp [mask,ms,z]
            | some b =>
              have sig := uniqueSign A lim (true,i) b (ad (true,i) b (by simpa [useAt] using z))
              simp [mask,ms,z,sig]
          · funext i
            have ex := sp i
            cases ep : p i <;> cases eq : q i <;> simp [ep,eq] at ex
            all_goals simp [mask,ms,ep]
            next b => exact (uniqueSign A lim (false,i) b (ad (false,i) b (by simpa [useAt] using eq))).symm
        exact Or.inl ⟨S,(allowedD A S).mp (eq ▸ ad),eq⟩
    | C l I =>
      obtain ⟨lp,bd,i,nz⟩ := (modelCap h ..).mp v
      let S := Finset.univ.filter (fun i => I i ≠ none)
      have ms (i) : i ∈ S ↔ I i ≠ none := by simp [S]
      have it : items (signs A) S = I := by
        funext k
        cases z : I k with
        | none => simp [items,mask,ms,z]
        | some pair =>
          obtain ⟨o,b⟩ := pair
          have so := uniqueSign A lim (true,k) o (ad (true,k) o (by simp [useAt,z]))
          have sb := uniqueSign A lim (false,k) b (ad (false,k) b (by simp [useAt,z]))
          simp [items,mask,ms,z,so,sb]
      have ww : capU e I = 2*mass (m e) S := it ▸ maskedWeight _ S h
      have idx : put (rk [] [] e) (2*(l.val/2)) = l := by
        apply Fin.ext; rw [start2 (by omega)]; omega
      have eq : cap e (signs A) (l.val/2) S = .C l I := congrArg₂ VVx.C idx it
      exact Or.inr ⟨_,S,⟨i,(ms i).mpr nz⟩,(allowedC ..).mp (eq ▸ ad),by omega,eq⟩
  · rintro (⟨S,hs,rfl⟩|⟨s,S,sn,sub,bd,rfl⟩)
    · refine ⟨(modelD h ..).mpr ?_,(allowedD ..).mpr hs⟩
      intro i; by_cases hi : i ∈ S <;> simp [mask,hi]
    · refine ⟨(modelCap h ..).mpr ?_,(allowedC ..).mpr sub⟩
      rw [start2 (by omega)]
      have ww : capU e (items (signs A) S) = 2*mass (m e) S := maskedWeight _ S h
      obtain ⟨i,hi⟩ := sn
      exact ⟨by omega,by omega,i,by simp [items,mask,hi]⟩

private theorem cap_eq (f : Signs e.length) {s t : ℕ} (hs : 2*s ≤ e.sum) (ht : 2*t ≤ e.sum)
    (U T : Sub e.length) :
    cap e f s U = cap e f t T ↔ s = t ∧ U = T := by
  simp only [cap,VVx.C.injEq]
  constructor
  · rintro ⟨pos,it⟩
    have v := congrArg Fin.val pos
    rw [start2 hs,start2 ht] at v
    exact ⟨by omega,eq_mask it⟩
  · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩
private theorem diam_eq (f : Signs e.length) {S T : Sub e.length} (h : diam e f S = diam e f T) :
    S = T := by
  simp only [diam,VVx.N.injEq,MVx.D.injEq,true_and] at h
  exact eq_mask h.1
noncomputable def forced (A : Mask c) := Finset.univ.filter
  fun i => (A (true,i)).Nonempty ∧ ¬(A (false,i)).Nonempty
private theorem forced_dis (A : Mask c) : Disjoint (active A) (forced A) := by
  apply Finset.disjoint_left.mpr
  intro i h k
  exact (Finset.mem_filter.mp k).2.2 (Finset.mem_filter.mp h).2.2
private theorem good_iff (A : Mask c) (ng : ¬gap A) (S : Sub c) :
    good A S ↔ ∃ T ⊆ active A, T ∪ forced A = S := by
  classical
  have avail (i : Fin c) : (A (true,i)).Nonempty ∨ (A (false,i)).Nonempty := by
    by_contra! n; exact ng ⟨i,n.1,n.2⟩
  simp only [good]
  constructor
  · rintro ⟨hp,hq⟩
    refine ⟨S ∩ active A,Finset.inter_subset_right,?_⟩
    ext i
    have := avail i
    simp only [Finset.mem_union,Finset.mem_inter,active,forced,Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases hi : i ∈ S
    · have := hp i hi; tauto
    · have := hq i hi; tauto
  · rintro ⟨T,sub,rfl⟩
    constructor
    · intro i hi
      rcases Finset.mem_union.mp hi with ht|hf
      · exact (Finset.mem_filter.mp (sub ht)).2.1
      · exact (Finset.mem_filter.mp hf).2.1
    · intro i hn
      have nf : i ∉ forced A := fun f => hn (Finset.mem_union_right _ f)
      simp only [forced,Finset.mem_filter,Finset.mem_univ,true_and] at nf
      have := avail i; tauto

abbrev X (e : List ℕ) := Fixed.X e.length e.sum
private noncomputable def liftFree (e : List ℕ) (A : Mask e.length) : X e → V e
  | .inl S => diam e (signs A) (S ∪ forced A)
  | .inr v => cap e (signs A) v.start.val v.supp
theorem ordinary (A : Mask e.length) (lim : ∀ j, A j ≠ Finset.univ) (h : EvenRow e) (ng : ¬gap A) :
    CMADMAux.CMdim (complex e A) (dimMask A) := by
  classical
  let W := active A
  let F := forced A
  let a := mass (m e) F
  let L := e.sum/2
  have model := Fixed.core (m e) (M := e.sum) (posM h) a L W false (by simp) (by dsimp [L]; omega)
  have dis {S : Sub e.length} (hs : S ⊆ W) : Disjoint S F := (forced_dis A).mono_left hs
  have fr {S : Sub e.length} (hs : S ⊆ W) :
      mass (m e) (S ∪ F) = a + mass (m e) S := (Finset.sum_union (dis hs)).trans (Nat.add_comm ..)
  have inclF {S T : Sub e.length} (hs : S ⊆ W) : S ∪ F ⊆ T ∪ F ↔ S ⊆ T := by
    simp only [Finset.union_subset_iff,Finset.subset_union_right,and_true,sub_remove (dis hs)]
  have bnd {v : Cap e.length e.sum} (hv : Fixed.capOK (m e) W L v) : 2*v.start.val ≤ e.sum := by
    have p := hv.2.2; unfold finish at p; dsimp [L] at p; omega
  have capD {u : Cap e.length e.sum} {S : Sub e.length} (hu : Fixed.capOK (m e) W L u) (hs : S ⊆ W) :
      qadj [] [] e (liftFree e A (.inr u)) (liftFree e A (.inl S)) = true ↔
        Fixed.leftD (m e) a S u := by
    rw [liftFree,liftFree,capDiam _ h _ _ _ (bnd hu)]
    change (_ ∧ u.supp ⊆ S ∪ F) ∨ (_ ∧ Disjoint (S ∪ F) u.supp) ↔ _
    rw [fr hs,sub_remove (dis hu.2.1),Finset.disjoint_union_left]
    simp [Fixed.leftD,finish,(dis hu.2.1).symm]
  have eqdim : dimMask A = Fixed.degree W false := by simp [dimMask,Fixed.degree,ng,W]
  rw [eqdim]
  apply flag_chart (liftFree e A) _ _ _ model
  · intro x
    rw [vertexNormal A lim h]
    simp only [Fixed.ds,Fixed.cs,Finset.mem_union,Fixed.mpick]
    constructor
    · rintro (⟨S,gs,eq⟩|⟨s,U,un,uw,fit,eq⟩)
      · obtain ⟨T,sub,rfl⟩ := (good_iff A ng S).mp gs
        exact ⟨.inl T,Or.inl ⟨sub,by simp⟩,eq⟩
      · let v : Cap e.length e.sum := ⟨put e.sum s,U⟩
        have sv : v.start.val = s := put_val (by omega)
        refine ⟨.inr v,Or.inr ⟨un,uw,?_⟩,?_⟩
        · change v.start.val + mass (m e) U + 1 ≤ L; rwa [sv]
        · change cap e _ v.start.val U = _; rwa [sv]
    · rintro ⟨z,hz,rfl⟩
      cases z with
      | inl S =>
        exact Or.inl ⟨_,(good_iff A ng _).mpr ⟨S,(hz.resolve_right id).1,rfl⟩,rfl⟩
      | inr u =>
        obtain ⟨hn,sub,bd⟩ := hz.resolve_left id
        exact Or.inr ⟨_,_,hn,sub,bd,rfl⟩
  · intro x hx y hy eq
    cases x with
    | inl S =>
      cases y with
      | inl T =>
        simp only [Fixed.ds,Fixed.cs,Fixed.mpick,Finset.mem_union,or_false] at hx hy
        have t := diam_eq _ eq
        exact congrArg Sum.inl (le_antisymm ((inclF hx.1).mp t.le) ((inclF hy.1).mp t.ge))
      | inr v => contradiction
    | inr u =>
      cases y with
      | inl T => contradiction
      | inr v =>
        simp only [Fixed.ds,Fixed.cs,Fixed.mpick,Finset.mem_union,false_or] at hx hy
        have z := (cap_eq _ (bnd hx) (bnd hy) _ _).mp eq
        exact congrArg Sum.inr (Cap.ext (Fin.ext z.1) z.2)
  · intro x hx y hy ne
    cases x with
    | inl S =>
      cases y with
      | inl T =>
        simp only [Fixed.ds,Fixed.cs,Fixed.mpick,Finset.mem_union,or_false] at hx hy
        have n : S ∪ F ≠ T ∪ F := fun eq => ne (congrArg Sum.inl (le_antisymm
          ((inclF hx.1).mp eq.le) ((inclF hy.1).mp eq.ge)))
        simpa [liftFree,Fixed.edge,inclF hx.1,inclF hy.1,F] using ruleDiam (signs A) h _ _ n
      | inr v =>
        simp only [Fixed.ds,Fixed.cs,Fixed.mpick,Finset.mem_union,false_or,or_false] at hx hy
        have z := capD hy hx.1
        simpa only [liftFree,diam,cap,qadj,Fixed.edge,decide_eq_true_eq] using z
    | inr u =>
      cases y with
      | inl T =>
        simp only [Fixed.ds,Fixed.cs,Fixed.mpick,Finset.mem_union,false_or,or_false] at hx hy
        simpa only [Fixed.edge,decide_eq_true_eq] using capD hx hy.1
      | inr v =>
        simp only [Fixed.ds,Fixed.cs,Fixed.mpick,Finset.mem_union,false_or] at hx hy
        exact capCap _ h u v (bnd hx) (bnd hy)

private noncomputable def liftGap (e : List ℕ) (A : Mask e.length) : X e → V e
  | .inl S => cap e (signs A) 0 S
  | .inr u => cap e (signs A) (u.start.val+1) u.supp

private theorem capOnly (A : Mask e.length) (lim : ∀ j, A j ≠ Finset.univ) (h : EvenRow e) (gp : gap A) :
    CMADMAux.CMdim (complex e A) (dimMask A) := by
  classical
  let W := active A
  let L := e.sum/2 - 1
  let model := Fixed.core (m e) (M := e.sum) (posM h) 0 L W true (fun _ => rfl) (by dsimp [L]; omega)
  have no (S : Sub e.length) : ¬good A S := by
    obtain ⟨i,ho,hh⟩ := gp
    rintro ⟨hp,hq⟩
    by_cases j : i ∈ S
    · simpa [ho] using hp i j
    · simpa [hh] using hq i j
  have slack : mass (m e) W < e.sum / 2 := by
    have proper : W ⊂ Finset.univ := by
      obtain ⟨i,ho,_⟩ := gp
      apply Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,?_⟩
      intro eq
      have hi : i ∈ W := eq ▸ Finset.mem_univ i
      simpa [ho] using (Finset.mem_filter.mp hi).2.1
    have sm := mass_strict (posM h) proper
    let f (_ : Fin e.length) := true
    have eq := maskedWeight f Finset.univ h
    have all := BASEMSAux.total_size e (mask f Finset.univ) (fun i => by simp [mask])
    change lsize e (mask f Finset.univ) = _ at eq
    omega
  have bd {u : Cap e.length e.sum} (hu : Fixed.capOK (m e) W L u) : 2*(u.start.val+1) ≤ e.sum := by
    have f := hu.2.2; unfold finish at f; dsimp [L] at f; omega
  let zero (S : Sub e.length) : Cap e.length e.sum := ⟨0,S⟩
  let shift (v : Cap e.length e.sum) : Cap e.length e.sum := ⟨put e.sum (v.start.val+1),v.supp⟩
  have sh {u : Cap e.length e.sum} (hu : Fixed.capOK (m e) W L u) :
      (shift u).start.val = u.start.val + 1 := put_val (by have := bd hu; omega)
  have shiftEq {u : Cap e.length e.sum} (hu : Fixed.capOK (m e) W L u) :
      finish (m e) (shift u) = finish (m e) u + 1 := by
    simp only [finish,sh hu]; change _ + mass (m e) u.supp + 1 = _; omega
  have dc {S : Sub e.length} {u : Cap e.length e.sum} (hu : Fixed.capOK (m e) W L u) :
      adj (m e) (zero S) (shift u) = true ↔ Fixed.leftD (m e) 0 S u := by
    simp only [Inner.adj,decide_eq_true_eq,inside,before,Fixed.leftD,zero_add,Fin.le_def,sh hu,shiftEq hu]
    change ((u.start.val+1 ≤ 0 ∧ _) ∨
      (0 ≤ u.start.val+1 ∧ finish (m e) u+1 ≤ 0+mass (m e) S+1 ∧ u.supp ⊂ S) ∨
      (0+mass (m e) S+1 ≤ u.start.val+1 ∧ Disjoint S u.supp) ∨
      (finish (m e) u+1 ≤ 0 ∧ _)) ↔ _
    have pr : finish (m e) u ≤ mass (m e) S → u.supp ⊆ S → u.supp ⊂ S := by
      intro le sub; apply Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩
      intro eq; unfold finish at le; rw [eq] at le; omega
    have le : u.supp ⊂ S → u.supp ⊆ S := fun s => s.le
    grind
  rw [show dimMask A = Fixed.degree W true by simp [dimMask,Fixed.degree,gp,W]]
  apply flag_chart (liftGap e A) _ _ _ model
  · intro x
    rw [vertexNormal A lim h]
    simp only [no,false_and,exists_false, false_or,Fixed.ds,Fixed.cs,Fixed.mpick,Finset.mem_union]
    constructor
    · rintro ⟨s,S,ne,sub,fit,eq⟩
      cases s with
      | zero => exact ⟨.inl S,Or.inl ⟨sub,fun _ => ne⟩,eq⟩
      | succ s =>
        let u : Cap e.length e.sum := ⟨put e.sum s,S⟩
        have ps : u.start.val = s := put_val (by omega)
        refine ⟨.inr u,Or.inr ⟨ne,sub,?_⟩,?_⟩
        · change u.start.val+mass (m e) S+1 ≤ e.sum/2-1; rw [ps]; omega
        · change cap e _ (u.start.val+1) S = x; rwa [ps]
    · rintro ⟨z,hz,rfl⟩
      cases z with
      | inl S =>
        obtain ⟨sub,non⟩ := hz.resolve_right id
        have := mass_mono (m e) sub
        exact ⟨0,S,non rfl,sub,by omega,rfl⟩
      | inr u =>
        obtain ⟨un,sub,fit⟩ := hz.resolve_left id
        unfold finish at fit; dsimp [L] at fit
        exact ⟨u.start.val+1,u.supp,un,sub,by omega,rfl⟩
  · intro x hx y hy eq
    cases x <;> cases y <;>
      simp only [Fixed.ds,Fixed.cs,Fixed.mpick,Finset.mem_union,false_or,or_false] at hx hy
    · exact congrArg Sum.inl ((cap_eq _ (by simp) (by simp) _ _).mp eq).2
    · have hh := ((cap_eq _ (by simp) (bd hy) _ _).mp eq).1; omega
    · have hh := ((cap_eq _ (bd hx) (by simp) _ _).mp eq).1; omega
    · have hh := (cap_eq _ (bd hx) (bd hy) _ _).mp eq
      exact congrArg Sum.inr (Cap.ext (Fin.ext (by have := hh.1; omega)) hh.2)
  · intro x hx y hy ne
    cases x with
    | inl S =>
      cases y with
      | inl T =>
        have st : S ≠ T := fun eq => ne (congrArg Sum.inl eq)
        have rule := capCap (signs A) h (zero S) (zero T) (by simp [zero]) (by simp [zero])
        change _ ↔ decide (S ⊆ T ∨ T ⊆ S) = true
        rw [decide_eq_true_eq]
        refine rule.trans ?_
        simp only [Inner.adj,inside,before,decide_eq_true_eq,zero,finish,Fin.val_zero,zero_add,le_refl,
          true_and,Nat.add_le_add_iff_right,Nat.not_succ_le_zero,false_and,or_false,
          Finset.ssubset_iff_subset_ne,st,st.symm,not_false_eq_true,and_true]
        have m₁ := mass_mono (m e) (S := S) (T := T)
        have m₂ := mass_mono (m e) (S := T) (T := S)
        tauto
      | inr u =>
        simp only [Fixed.cs,Fixed.ds,Fixed.mpick,Finset.mem_union,false_or] at hy
        have rule := capCap (signs A) h (zero S) (shift u) (by simp [zero]) (sh hy ▸ bd hy)
        rw [sh hy] at rule
        simpa only [Fixed.edge,decide_eq_true_eq,liftGap,zero,shift,Fin.val_zero] using rule.trans (dc hy)
    | inr u =>
      simp only [Fixed.cs,Fixed.ds,Fixed.mpick,Finset.mem_union,false_or] at hx
      cases y with
      | inl S =>
        have rule := capCap (signs A) h (shift u) (zero S) (sh hx ▸ bd hx) (by simp [zero])
        rw [sh hx,adj_symm _ (shift u)] at rule
        simpa only [Fixed.edge,decide_eq_true_eq,liftGap,zero,shift,Fin.val_zero] using rule.trans (dc hx)
      | inr v =>
        simp only [Fixed.cs,Fixed.ds,Fixed.mpick,Finset.mem_union,false_or] at hy
        have rule := capCap (signs A) h (shift u) (shift v) (sh hx ▸ bd hx) (sh hy ▸ bd hy)
        rw [sh hx,sh hy] at rule
        refine rule.trans ?_
        simp only [Fixed.edge,Inner.adj,decide_eq_true_eq,inside,before,Fin.le_def,sh hx,sh hy,
          shiftEq hx,shiftEq hy,Nat.add_le_add_iff_right]
        rfl

theorem allRows (e : List ℕ) (h : EvenRow e) : CMADMAux.CMdim (QVV [] [] e) (e.length : ℤ) := by
  apply assemble
  intro A lim
  by_cases gp : gap A
  · exact capOnly A lim h gp
  · exact ordinary A lim h gp

end Labels

end VVQ00Aux

theorem unitProof_VVQ00 : L40VV00.VVQ00 := by
  intro e h
  exact VVQ00Aux.Labels.allRows e h.1
