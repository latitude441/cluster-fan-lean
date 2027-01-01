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
public import Library.StepsL1l.M048
public import Library.StepsL1l.M077

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace VVQEAux

open L40MS L40ADM BASEMSAux VVQAux

variable {p n e g : List ℕ}

/-- Conditions that survive deleting any set of positive even cycles. -/
structure Row (p n e g : List ℕ) : Prop where
  po : ∀ x ∈ p, x % 2 = 1
  no : ∀ x ∈ n, x % 2 = 1
  ev : ∀ x ∈ e, x % 2 = 0 ∧ 0 < x
  reserve : 2 ≤ g.sum
  evenRank : L40VVNQ.rk p n e g % 2 = 0

theorem row_of_frozen (h : L40VVE.IsVVERow p n e g) : Row p n e g := by
  obtain ⟨po,no,ev,neg,par,_,ne,_⟩ := h
  refine ⟨po,no,ev,?_,par⟩
  cases g with
  | nil => simp at ne
  | cons x xs =>
    have := neg x (List.mem_cons_self ..)
    simp only [List.sum_cons]
    omega

abbrev Vertex (p n e g : List ℕ) := L40VVQ.VVx p.length n.length e.length (L40VVNQ.rk p n e g + 1)

theorem valid_F (h : Row p n e g) (s : Lab p.length) (u : Lab e.length) :
    L40VVNQ.isNVx p n e g (.N (.F s u)) = true ↔ count s % 2 = 1 := by
  have odd : lsize p s % 2 = count s % 2 := by simpa using size_parity p 1 h.po s
  have even : lsize e u % 2 = 0 := by simpa using size_parity e 0 (fun x hx => (h.ev x hx).1) u
  have := size_bound p s
  have := size_bound e u
  have := h.reserve
  simp only [L40VVNQ.isNVx,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨q,_⟩,_⟩
    have parity := (of_decide_eq_true q).1
    simp only [levF] at parity
    omega
  · intro hc
    refine ⟨⟨decide_eq_true ⟨?_,?_⟩,decide_eq_true ?_⟩,decide_eq_true ?_⟩
    all_goals simp only [levF,L40VVNQ.rk] <;> omega

theorem valid_T (h : Row p n e g) (t : Lab n.length) (v : Lab e.length) :
    L40VVNQ.isNVx p n e g (.N (.T t v)) = true ↔ count t % 2 = 1 := by
  have odd : lsize n t % 2 = count t % 2 := by simpa using size_parity n 1 h.no t
  have even : lsize e v % 2 = 0 := by simpa using size_parity e 0 (fun x hx => (h.ev x hx).1) v
  have := size_bound n t
  have := size_bound e v
  have := h.reserve
  have par := h.evenRank
  simp only [L40VVNQ.rk] at par
  simp only [L40VVNQ.isNVx,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨q,_⟩,_⟩
    have parity := (of_decide_eq_true q).1
    simp only [levT,L40VVNQ.rk] at parity
    omega
  · intro hc
    refine ⟨⟨decide_eq_true ⟨?_,?_⟩,decide_eq_true ?_⟩,decide_eq_true ?_⟩
    all_goals simp only [levT,L40VVNQ.rk] <;> omega

theorem no_D (s : Lab p.length) (t : Lab n.length) (u v : Lab e.length) :
    L40VVNQ.isNVx p n e g (.N (.D s u t v)) = false := rfl

theorem closed_FT (h : Row p n e g) (s : Lab p.length) (t : Lab n.length) (u v : Lab e.length) :
    L40VVNQ.nadj p n e g (.F s u) (.T t v) = true ↔ L40MS.disj u v = true := by
  simp only [L40VVNQ.nadj,L40VVNQ.nrule,Bool.or_false,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨And.right,fun sep => ⟨?_,sep⟩⟩
  have := size_apart e u v (of_decide_eq_true sep)
  have := size_bound p s
  have := size_bound n t
  have := h.reserve
  unfold levF levT L40VVNQ.rk
  omega

private theorem peFacts (h : Row p n e g) : VVQAux.RowFacts [1,1] [1,1] e :=
  VVQAux.rowFacts ⟨by simp,by simp,h.ev,by decide,by decide,by decide,by decide⟩

theorem valid_cap (h : Row p n e g) (a : Fin (L40VVNQ.rk p n e g + 1)) (I : Item e.length) :
    L40VVNQ.isNVx p n e g (.C a I) = true ↔
      a.val % 2 = 0 ∧ L40VVQ.beta e a.val I ≤ L40VVNQ.rk p n e g ∧ ∃ i, I i ≠ none := by
  rw [cap_positive (peFacts h)]
  have wa := (peFacts h).wev (ori I)
  rw [← weight] at wa
  have bound := a.isLt
  simp only [L40VVNQ.isNVx,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨qa,qb⟩,sz⟩
    have sa := of_decide_eq_true sz
    unfold L40VVQ.beta at sa
    exact ⟨(of_decide_eq_true qa).1,(of_decide_eq_true qb).2,by omega⟩
  · rintro ⟨par,le,sz⟩
    refine ⟨⟨decide_eq_true ⟨par,by omega⟩,decide_eq_true ⟨?_,le⟩⟩,decide_eq_true ?_⟩
    all_goals unfold L40VVQ.beta <;> omega

open scoped BigOperators

theorem preserves {I : Item e.length} (D : Deletion.Row e I) (h : Row p n e g) :
    Row p n D.rest g := by
  have ev : ∀ x ∈ D.rest, x % 2 = 0 ∧ 0 < x := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
    rw [D.length_eq]
    exact h.ev _ (List.get_mem ..)
  refine ⟨h.po,h.no,ev,h.reserve,?_⟩
  have w := (peFacts h).wev (ori I)
  rw [← weight] at w
  have R := h.evenRank
  unfold L40VVNQ.rk at R ⊢
  rw [Deletion.total D] at R
  omega

private theorem peRow (h : Row p n e g) : L40VVQ.IsVVRow [1,1] [1,1] e :=
  ⟨by simp,by simp,h.ev,by decide,by decide,by decide,by decide⟩

private abbrev ValidE (p n e g : List ℕ) (x : MVx p.length n.length e.length) :=
  L40VVNQ.isNVx p n e g (.N x) = true
private abbrev BaseValidE (p n e g : List ℕ) (x : Vertex p n e g) :=
  L40VVNQ.isNVx p n e g x = true ∧ atBase x

private noncomputable def baseVertsE (p n e g : List ℕ) : Finset (Vertex p n e g) := by
  classical
  exact (L40VVNQ.nverts p n e g).filter atBase

private noncomputable def baseE (p n e g : List ℕ) :=
  flag (baseVertsE p n e g) (L40VVNQ.vadj p n e g)

private def keyVE (p n e g : List ℕ) : Vertex p n e g → ℕ
  | .N _ => 0
  | .C l I => sortKey e l.val I

private noncomputable def laterVertsE (p n e g : List ℕ) : Finset (Vertex p n e g) := by
  classical exact (L40VVNQ.nverts p n e g).filter (fun x => ¬atBase x)

private def atCutE (t : ℕ) : Vertex p n e g → Prop
  | .N _ => True
  | .C l I => l.val = 0 ∨ L40VVQ.beta e l.val I ≤ t

private noncomputable def cutoffVE (p n e g : List ℕ) (t : ℕ) : Finset (Vertex p n e g) := by
  classical exact (L40VVNQ.nverts p n e g).filter (atCutE t)

private theorem memBaseVE {x : Vertex p n e g} : x ∈ baseVertsE p n e g ↔ BaseValidE p n e g x := by
  classical simp [baseVertsE,L40VVNQ.nverts,BaseValidE]

private theorem memLaterE {x : Vertex p n e g} : x ∈ laterVertsE p n e g ↔ L40VVNQ.isNVx p n e g x = true ∧ ¬atBase x := by
  classical simp [laterVertsE,L40VVNQ.nverts]

private theorem memCutE {x : Vertex p n e g} {t : ℕ} :
    x ∈ cutoffVE p n e g t ↔ L40VVNQ.isNVx p n e g x = true ∧ atCutE t x := by
  classical simp [cutoffVE,L40VVNQ.nverts]

theorem all_initE :
    Initial (baseVertsE p n e g) (laterVertsE p n e g) (keyVE p n e g) (L40VVNQ.nverts p n e g) := by
  classical
  letI : DecidableEq (Vertex p n e g) := (inferInstance : LinearOrder (Vertex p n e g)).toDecidableEq
  refine ⟨Finset.filter_subset ..,fun x hx => ?_,fun _ _ _ _ hy _ => (Finset.mem_filter.mp hy).1⟩
  by_cases b : atBase x
  · apply Finset.mem_union.mpr
    exact Or.inl (Finset.mem_filter.mpr ⟨hx,b⟩)
  · apply Finset.mem_union.mpr
    exact Or.inr (Finset.mem_filter.mpr ⟨hx,b⟩)

private theorem cut_initE (t : ℕ) :
    Initial (baseVertsE p n e g) (laterVertsE p n e g) (keyVE p n e g) (cutoffVE p n e g t) := by
  classical
  refine ⟨?_,(Finset.filter_subset ..).trans all_initE.2.1,?_⟩
  · intro x hx
    have hh := memBaseVE.mp hx
    exact memCutE.mpr ⟨hh.1,by cases x with
                              | N => trivial
                              | C l I => exact Or.inl hh.2⟩
  · intro x hx xb y hy lt
    obtain ⟨vv,cut⟩ := memCutE.mp hx
    have out := fun h => xb (memBaseVE.mpr ⟨vv,h⟩)
    obtain ⟨vy,ny⟩ := memLaterE.mp hy
    apply memCutE.mpr ⟨vy,?_⟩
    cases x with
    | N x => exact (out trivial).elim
    | C l I =>
      have le := cut.resolve_left out
      cases y with
      | N y => trivial
      | C j J =>
        apply Or.inr
        by_contra! bad
        exact lt.asymm (order_cap (Or.inl (lt_of_le_of_lt le bad)))

private def insideVE (l : ℕ) (I : Item e.length) : Vertex p n e g → Prop
  | .N _ => False
  | .C t J => cin e t.val J l I

private def outerVE (l : ℕ) (I : Item e.length) : Vertex p n e g → Prop
  | .N x => L40VVNQ.capV p n e g l I x = true
  | .C t J => cleft e t.val J l I ∨ (t.val = 0 ∧ cin e l I t.val J)

private noncomputable def selectVE (p n e g : List ℕ) (P : Vertex p n e g → Prop) : Finset (Vertex p n e g) := by
  classical exact (L40VVNQ.nverts p n e g).filter P

private theorem memSelectE {P : Vertex p n e g → Prop} {x : Vertex p n e g} : x ∈ selectVE p n e g P ↔
    L40VVNQ.isNVx p n e g x = true ∧ P x := by classical simp [selectVE,L40VVNQ.nverts]

private theorem qadj_symmE (h : Row p n e g) (v w : Vertex p n e g) :
    L40VVNQ.vadj p n e g v w = L40VVNQ.vadj p n e g w v := by
  cases v <;> cases w
  · exact Bool.or_comm ..
  · rfl
  · rfl
  · apply Bool.eq_iff_iff.mpr
    simp only [L40VVNQ.vadj,capcap_iff (peFacts h)]
    tauto

section
attribute [local instance 2000] LinearOrder.toDecidableEq

private theorem neighbor_partsE (h : Row p n e g) (l : Fin (L40VVNQ.rk p n e g+1)) (I : Item e.length)
    (ln : l.val ≠ 0) :
    neighbors (baseVertsE p n e g ∪ (laterVertsE p n e g).filter (fun x => keyVE p n e g x < sortKey e l.val I))
      (L40VVNQ.vadj p n e g) (.C l I) =
      selectVE p n e g (insideVE l.val I) ∪ selectVE p n e g (outerVE l.val I) := by
  classical
  ext x
  simp only [neighbors,Finset.mem_filter,Finset.mem_union,memBaseVE,memLaterE,memSelectE,BaseValidE]
  rw [qadj_symmE h (.C l I) x]
  simp only [and_self]
  cases x with
  | N x => simp [insideVE,outerVE,L40VVNQ.vadj,atBase]
  | C t J =>
    simp only [L40VVNQ.vadj,capcap_iff (peFacts h),atBase,insideVE,outerVE,keyVE]
    have e₁ := @cin_order _ _ _ (peFacts h) t.val l.val J I
    have e₂ := @cin_order _ _ _ (peFacts h) l.val t.val I J
    have f₁ := @cleft_order e t.val l.val J I
    have f₂ := @cleft_order e l.val t.val I J
    have right : cleft e l.val I t.val J → t.val ≠ 0 := by
      intro hh
      have less := hh.1
      unfold L40VVQ.beta at less
      omega
    have dist : L40VVQ.VVx.C t J = (L40VVQ.VVx.C l I : Vertex p n e g) → sortKey e t.val J = sortKey e l.val I :=
      congrArg (keyVE p n e g)
    grind

end

private theorem tied_falseE (h : Row p n e g) {x y : Vertex p n e g} (hx : x ∈ laterVertsE p n e g)
    (hy : y ∈ laterVertsE p n e g) (eq : keyVE p n e g x = keyVE p n e g y) :
    L40VVNQ.vadj p n e g x y = false := by
  cases x with
  | N x => exact ((memLaterE.mp hx).2 trivial).elim
  | C l I =>
    cases y with
    | N y => exact ((memLaterE.mp hy).2 trivial).elim
    | C t J =>
      apply Bool.eq_false_iff.mpr
      intro adj
      obtain a := (capcap_iff (peFacts h) ..).mp adj
      change sortKey e l.val I = sortKey e t.val J at eq
      rcases a with a | a | a | a
      · exact (cin_order (peFacts h) a).ne eq
      · exact (cin_order (peFacts h) a).ne eq.symm
      · exact (cleft_order a).ne eq
      · exact (cleft_order a).ne eq.symm

private theorem drop_capNE {l t : ℕ} {I J : Item e.length} (inJ : cin e t J l I)
    (x : MVx p.length n.length e.length) (hx : L40VVNQ.capV p n e g l I x = true) :
    L40VVNQ.capV p n e g t J x = true := by
  obtain ⟨lo,hi,ij,ne⟩ := inJ
  cases x with
  | F s u =>
    have ⟨da,do',_⟩ := drop_label (σ := u) ij
    simp only [L40VVNQ.capV,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hx ⊢
    rcases hx with ⟨p,h⟩ | ⟨p,h⟩
    · exact Or.inl ⟨p.trans lo,da h⟩
    · exact Or.inr ⟨hi.trans p,do' h⟩
  | T s u =>
    have ⟨da,_,dh⟩ := drop_label (σ := u) ij
    simp only [L40VVNQ.capV,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hx ⊢
    rcases hx with ⟨p,h⟩ | ⟨p,h⟩
    · exact Or.inl ⟨hi.trans p,da h⟩
    · exact Or.inr ⟨p.trans lo,dh h⟩
  | D s u b z =>
    exact Bool.noConfusion hx

private theorem parts_crossE (h : Row p n e g) (l : ℕ) (I : Item e.length) {x y : Vertex p n e g}
    (hx : insideVE l I x) (hy : outerVE l I y) :
    L40VVNQ.vadj p n e g x y = true ∧ L40VVNQ.vadj p n e g y x = true := by
  rw [qadj_symmE h y x,and_self]
  cases x with
  | N x => exact hx.elim
  | C t J =>
    cases y with
    | N y => exact drop_capNE hx y hy
    | C k K =>
      apply (capcap_iff (peFacts h) ..).mpr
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

private theorem parts_disjointE (h : Row p n e g) (l : ℕ) (I : Item e.length) :
    Disjoint (selectVE p n e g (insideVE l I)) (selectVE p n e g (outerVE l I)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have inX := (memSelectE.mp hx).2
  have out := (memSelectE.mp hy).2
  cases x with
  | N x => exact inX
  | C t J =>
    rcases out with left | ⟨_,inv⟩
    · have le := left.1
      have lo := inX.1
      unfold L40VVQ.beta at le
      omega
    · exact (cin_order (peFacts h) inX).asymm (cin_order (peFacts h) inv)

set_option maxHeartbeats 900000 in
private theorem inside_cmE (row : Row p n e g) (l : Fin (L40VVNQ.rk p n e g+1)) (I : Item e.length)
    (valid : L40VVNQ.isNVx p n e g (.C l I) = true) :
    CMADMAux.CMdim (flag (selectVE p n e g (insideVE l.val I)) (L40VVNQ.vadj p n e g))
      (((Deletion.support I).card : ℤ) - 2) := by
  classical
  let m := halfLen e
  let W := Deletion.support I
  let M := L40VVNQ.rk p n e g
  let h := row
  obtain ⟨lev,upper,non⟩ := (valid_cap h l I).mp valid
  have massI := weight_half (peRow row) I
  change L40VVQ.capU e I = 2 * Inner.mass m W at massI
  have up : l.val + 2 * Inner.mass m W + 2 ≤ M := by rwa [L40VVQ.beta,massI] at upper
  have wn : W.Nonempty := by obtain ⟨i,hi⟩ := non; exact ⟨i,mem_support.mpr hi⟩
  let f (x : Inner.Cap e.length M) : Vertex p n e g := .C (Inner.put M (l.val + 2*x.start.val)) (portion I x.supp)
  have submass {S : Finset (Fin e.length)} (ss : S ⊆ W) :
      L40VVQ.capU e (portion I S) = 2 * Inner.mass m S := by
    rw [weight_half (peRow row), support_portion I S ss]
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
    rw [memSelectE]
    cases x with
    | N x =>
      constructor
      · exact fun h => h.2.elim
      · rintro ⟨_,_,eq⟩; cases eq
    | C t J =>
      constructor
      · rintro ⟨tv,lo,hi,ext,ne⟩
        obtain ⟨tev,_,jn⟩ := (valid_cap h t J).mp tv
        obtain ⟨sub,eq⟩ := portion_of_ext ext
        have proper : Deletion.support J ⊂ W := Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun same =>
          ne (by rw [← eq,same]; exact portion_all I)⟩
        let z : Inner.Cap e.length M := ⟨Inner.put M ((t.val-l.val)/2),Deletion.support J⟩
        have zv : z.start.val = (t.val-l.val)/2 := Inner.put_val (by have := t.isLt; dsimp [M]; omega)
        have loc : l.val+2*z.start.val = t.val := by rw [zv]; omega
        have endZ : l.val+2*Inner.finish m z = L40VVQ.beta e t.val J := by
          change l.val + 2 * (z.start.val + Inner.mass m (Deletion.support J) + 1) =
            t.val + L40VVQ.capU e J + 2
          have wj : L40VVQ.capU e J = 2 * Inner.mass m (Deletion.support J) := weight_half (peRow row) J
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
        exact ⟨(valid_cap h ..).mpr ⟨by omega,cap.trans upper,⟨i,by simp [portion,hi,mem_support.mp (ss hi)]⟩⟩,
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
    simp only [f,L40VVNQ.vadj,capcap_iff (peFacts h),Inner.adj,decide_eq_true_eq,nest a b,nest b a,left a b,left b a]
  · apply Inner.full_cm m _ W wn (by omega)
    intro i
    have ev : e.get i % 2 = 0 ∧ 0 < e.get i := row.ev _ (List.get_mem e i)
    change 0 < e.get i / 2
    omega

namespace Window
open VVQAux.Expansion VVQAux.Deletion

variable {I : Item e.length} (D : Deletion.Row e I)

private theorem rankE : L40VVNQ.rk p n e g = L40VVNQ.rk p n D.rest g + L40VVQ.capU e I := by
  unfold L40VVNQ.rk
  rw [Deletion.total D]
  omega

private abbrev posTE (p n e g : List ℕ) (t : Lab n.length) (v : Lab e.length) := L40VVNQ.rk p n e g - levT n e t v

private noncomputable def expandNE (l : ℕ) : MVx p.length n.length D.rest.length → MVx p.length n.length e.length
  | .F s u => .F s (liftOpt D Prod.fst (l < levF p D.rest s u) u)
  | .T t v => .T t (liftOpt D Prod.snd (posTE p n D.rest g t v ≤ l) v)
  | .D s u t v => .D s (liftOpt D Prod.fst (l < tau p D.rest s u) u)
      t (liftOpt D Prod.snd (tau p D.rest s u ≤ l) v)

private noncomputable def expandE (l : ℕ) : Vertex p n D.rest g → Vertex p n e g
  | .N v => .N (expandNE (g := g) D l v)
  | .C j J => .C (Inner.put (L40VVNQ.rk p n e g) j.val) (liftOpt D id (l < L40VVQ.beta D.rest j.val J) J)

private theorem start_eqE (j : Fin (L40VVNQ.rk p n D.rest g+1)) :
    (Inner.put (L40VVNQ.rk p n e g) j.val).val = j.val := Inner.put_val (by have := j.isLt; rw [rankE D]; omega)

private theorem T_posE (hs : VVQEAux.Row p n D.rest g) (l : ℕ) (t : Lab n.length) (v : Lab D.rest.length) :
    posTE p n e g t (liftOpt D Prod.snd (posTE p n D.rest g t v ≤ l) v) =
      shift l (L40VVQ.capU e I) (posTE p n D.rest g t v) := by
  classical
  have w := weight_lift D Prod.snd (posTE p n D.rest g t v ≤ l) v
  change lsize e _ = lsize D.rest _ + _ at w
  change L40VVNQ.rk p n e g - (lsize n t + lsize e _ + 1) = _
  rw [rankE D,w]
  unfold shift
  have ble : levT n D.rest t v ≤ L40VVNQ.rk p n D.rest g := by
    have := size_bound n t
    have := size_bound D.rest v
    have := hs.reserve
    unfold levT L40VVNQ.rk
    omega
  by_cases early : posTE p n D.rest g t v ≤ l
  · simp only [if_pos early,if_neg (not_lt.mpr early),add_zero]
    unfold posTE levT at *
    omega
  · simp only [if_neg early,if_pos (lt_of_not_ge early),add_zero]
    unfold posTE levT at *
    omega

private def positionE (p n e g : List ℕ) : MVx p.length n.length e.length → ℕ
  | .F s u => levF p e s u
  | .T t v => posTE p n e g t v
  | .D s u _ _ => tau p e s u

private theorem boundT (h : VVQEAux.Row p n e g) (t : Lab n.length) (v : Lab e.length) : levT n e t v ≤ L40VVNQ.rk p n e g := by
  have := h.reserve
  have := size_bound n t
  have := size_bound e v
  unfold levT L40VVNQ.rk
  omega

private theorem nestedLevel {k f : List ℕ} (hp : Pos k) (hf : Pos f) {s t : Lab k.length} {u v : Lab f.length}
    (a : incl s t = true) (b : incl u v = true) : levF k f s u ≤ levF k f t v := by
  have := (size_inc k hp s t (of_decide_eq_true a)).1
  have := (size_inc f hf u v (of_decide_eq_true b)).1
  unfold levF
  omega

private theorem rule_lift (h : VVQEAux.Row p n e g) (hs : VVQEAux.Row p n D.rest g) (nz : ∃ i, I i ≠ none)
    (l : ℕ) {x y : MVx p.length n.length D.rest.length}
    (hx : ValidE p n D.rest g x) (hy : ValidE p n D.rest g y) :
    L40VVNQ.nrule p n e g (expandNE (g := g) D l x) (expandNE (g := g) D l y) = true ↔ L40VVNQ.nrule p n D.rest g x y = true := by
  classical
  have pp : Pos p := fun x hx => by have := hs.po x hx; omega
  have pn : Pos n := fun x hx => by have := hs.no x hx; omega
  have pe : Pos D.rest := fun x hx => (hs.ev x hx).2
  cases x with
  | D => cases hx
  | F s u =>
    cases y with
    | D => cases hy
    | F t v =>
      have inc := @nestedLevel p D.rest pp pe s t u v
      have rev := @nestedLevel p D.rest pp pe t s v u
      simp only [expandNE,L40VVNQ.nrule,F_pos,shift_eq,Bool.and_eq_true,Bool.or_eq_true,
        Bool.not_eq_true',decide_eq_false_iff_not,inclBool D nz]
      grind only
    | T t v =>
      have ft {f : List ℕ} (hh : VVQEAux.Row p n f g) (i j : Lab f.length) :
          L40VVNQ.nrule p n f g (.F s i) (.T t j) = true ↔ disj i j = true := by
        simpa only [L40VVNQ.nadj,L40VVNQ.nrule,Bool.or_false] using closed_FT hh s t i j
      simp only [expandNE,ft h,ft hs]
      have dis := disj_lab D nz Prod.fst Prod.snd (l < levF p D.rest s u) (posTE p n D.rest g t v ≤ l) u v
      simp only [disj,decide_eq_true_eq]
      apply dis.trans
      apply and_iff_left_of_imp
      intro apart
      have := size_apart D.rest u v apart
      have := size_bound p s
      have := size_bound n t
      have := hs.reserve
      unfold posTE levF levT L40VVNQ.rk
      omega
  | T t v =>
    cases y with
    | D => cases hy
    | F => rfl
    | T t' v' =>
      have anti (a b : Lab n.length) (i j : Lab D.rest.length) (aa : incl a b = true)
          (ii : incl i j = true) : posTE p n D.rest g b j ≤ posTE p n D.rest g a i :=
        Nat.sub_le_sub_left (nestedLevel pn pe aa ii) _
      have fwd := anti t t' v v'
      have rev := anti t' t v' v
      have eqpos {f : List ℕ} (hh : VVQEAux.Row p n f g) (a b : Lab n.length) (i j : Lab f.length) :
          levT n f a i = levT n f b j ↔ posTE p n f g a i = posTE p n f g b j := by
        have := boundT hh a i
        have := boundT hh b j
        unfold posTE
        omega
      simp only [expandNE,L40VVNQ.nrule,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
        eqpos h,eqpos hs,T_posE D hs,shift_eq,inclBool D nz]
      grind only

private theorem valid_expandNE (h : VVQEAux.Row p n e g) (hs : VVQEAux.Row p n D.rest g) (l : ℕ)
    {x : MVx p.length n.length D.rest.length} (hx : ValidE p n D.rest g x) : ValidE p n e g (expandNE (g := g) D l x) := by
  classical
  cases x with
  | F s u => exact (valid_F h ..).mpr ((valid_F hs ..).mp hx)
  | T t v => exact (valid_T h ..).mpr ((valid_T hs ..).mp hx)
  | D => cases hx

private theorem cut_startE {l : ℕ} {k : Fin (L40VVNQ.rk p n D.rest g+1)} {J : Item D.rest.length}
    (hk : L40VVQ.VVx.C k J ∈ cutoffVE p n D.rest g l) : k.val ≤ l := by
  obtain z | endK := (memCutE.mp hk).2
  · omega
  · unfold L40VVQ.beta at endK
    omega

private theorem cap_TE (p n e g : List ℕ) (j : ℕ) (J : Item e.length) (t : Lab n.length) (v : Lab e.length) :
    L40VVNQ.capV p n e g j J (.T t v) = true ↔
    (L40VVQ.beta e j J ≤ posTE p n e g t v ∧ L40VVQ.avoids J v = true) ∨
    (posTE p n e g t v ≤ j ∧ L40VVQ.halfIn J v = true) := by
  simp only [L40VVNQ.capV,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,posTE]

private theorem C_N_edgeE (hs : VVQEAux.Row p n D.rest g) (nz : ∃ i, I i ≠ none) (l : ℕ)
    (k : Fin (L40VVNQ.rk p n D.rest g+1)) (J : Item D.rest.length) (hk : k.val ≤ l)
    (x : MVx p.length n.length D.rest.length) :
    L40VVNQ.vadj p n e g (expandE D l (.C k J)) (expandE D l (.N x)) = true ↔
    L40VVNQ.capV p n D.rest g k.val J x = true := by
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
    simp only [expandE,expandNE,L40VVNQ.vadj,L40VVNQ.capV,start_eqE,C_pos,F_pos,
      Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,shift_before hk,shift_le,away,inclO]
    grind only
  | T t v =>
    change L40VVNQ.capV p n e g (Inner.put (L40VVNQ.rk p n e g) k.val).val (liftOpt D id hot J)
      (.T t (liftOpt D Prod.snd (posTE p n D.rest g t v ≤ l) v)) = true ↔ _
    dsimp only [hot]
    simp only [cap_TE,start_eqE,C_pos,T_posE D hs,
      Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,shift_before hk,shift_le,away,inclH]
    grind only
  | D => rfl

private theorem C_C_edgeE (nz : ∃ i, I i ≠ none) (l : ℕ) (j k : Fin (L40VVNQ.rk p n D.rest g+1))
    (J K : Item D.rest.length) (hj : j.val ≤ l) (hk : k.val ≤ l) :
    L40VVNQ.vadj p n e g (expandE D l (.C j J)) (expandE D l (.C k K)) = true ↔
    L40VVQ.capcap D.rest j.val J k.val K = true := by
  classical
  have apart (q r : Prop) (u v : Item D.rest.length) :
      L40VVQ.disjI (liftOpt D id q u) (liftOpt D id r v) = true ↔ L40VVQ.disjI u v = true ∧ ¬(q ∧ r) := by
    simpa only [L40VVQ.disjI,decide_eq_true_eq,DisjLab] using disj_lab D nz id id q r u v
  simp only [expandE,L40VVNQ.vadj,L40VVQ.capcap,start_eqE,C_pos,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',Bool.and_eq_false_imp,decide_eq_true_eq,decide_eq_false_iff_not,
    shift_eq,shift_le,shift_before hj,shift_before hk,inclItem D nz,apart]
  grind only

private theorem project_validE (h : VVQEAux.Row p n e g) (hs : VVQEAux.Row p n D.rest g) {x : MVx p.length n.length e.length}
    (hx : ValidE p n e g x) : ValidE p n D.rest g (projectN D x) := by
  cases x with
  | F s u => exact (valid_F hs ..).mpr ((valid_F h ..).mp hx)
  | T t v => exact (valid_T hs ..).mpr ((valid_T h ..).mp hx)
  | D => cases hx

private theorem expand_injE (l : ℕ) (x y : Vertex p n D.rest g) (eq : expandE D l x = expandE D l y) : x = y := by
  have inv (a : MVx p.length n.length D.rest.length) : projectN D (expandNE (g := g) D l a) = a := by
    cases a <;> simp [projectN,expandNE,keep_lift]
  cases x with
  | N x =>
    cases y with
    | N y =>
      have h := congrArg (projectN D) (L40VVQ.VVx.N.inj eq)
      rw [inv,inv] at h
      exact congrArg _ h
    | C k J => cases eq
  | C j J =>
    cases y with
    | N y => cases eq
    | C k K =>
      obtain ⟨sa,su⟩ := L40VVQ.VVx.C.inj eq
      have same := congrArg Fin.val sa
      rw [start_eqE D,start_eqE D] at same
      have lab := congrArg (keep D) su
      rw [keep_lift,keep_lift] at lab
      exact congrArg₂ L40VVQ.VVx.C (Fin.ext same) lab

private theorem expand_edgeE (h : VVQEAux.Row p n e g) (hs : VVQEAux.Row p n D.rest g) (nz : ∃ i, I i ≠ none)
    (l : ℕ) (x : Vertex p n D.rest g) (hx : x ∈ cutoffVE p n D.rest g l)
    (y : Vertex p n D.rest g) (hy : y ∈ cutoffVE p n D.rest g l) (ne : x ≠ y) :
    L40VVNQ.vadj p n e g (expandE D l x) (expandE D l y) = true ↔ L40VVNQ.vadj p n D.rest g x y = true := by
  cases x with
  | N x =>
    cases y with
    | N y =>
      simp only [expandE,L40VVNQ.vadj,L40VVNQ.nadj,Bool.or_eq_true]
      exact or_congr (rule_lift D h hs nz l (memCutE.mp hx).1 (memCutE.mp hy).1)
        (rule_lift D h hs nz l (memCutE.mp hy).1 (memCutE.mp hx).1)
    | C k K => exact C_N_edgeE D hs nz l k K (cut_startE D hy) x
  | C j J =>
    cases y with
    | N y => exact C_N_edgeE D hs nz l j J (cut_startE D hx) y
    | C k K => exact C_C_edgeE D nz l j k J K (cut_startE D hx) (cut_startE D hy)

private theorem parityE (h : VVQEAux.Row p n e g) {x : MVx p.length n.length e.length} (hx : ValidE p n e g x) :
    positionE p n e g x % 2 = 0 := by
  cases x with
  | F s u =>
    simp only [ValidE,L40VVNQ.isNVx,Bool.and_eq_true] at hx
    exact (of_decide_eq_true hx.1.1).1
  | T t v =>
    simp only [ValidE,L40VVNQ.isNVx,Bool.and_eq_true] at hx
    exact (of_decide_eq_true hx.1.1).1
  | D => cases hx

private theorem expandN_outE (hs : VVQEAux.Row p n D.rest g) {l : ℕ} (lp : l%2 = 0)
    {x : MVx p.length n.length D.rest.length} (hx : ValidE p n D.rest g x) :
    L40VVNQ.capV p n e g l I (expandNE (g := g) D l x) = true := by
  classical
  have sides := window_side (w := L40VVQ.capU e I) lp (parityE hs hx)
  cases x with
  | F s u =>
    change _ ∧ _ at sides
    simp only [positionE] at sides
    simp only [expandNE,L40VVNQ.capV,F_pos,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      avoids_iff,ori_iff,L40VVQ.beta]
    by_cases late : l < levF p D.rest s u
    · exact Or.inr ⟨sides.2 late,fun i hi => by simp [on_mark D _ _ _ hi,late]⟩
    · exact Or.inl ⟨sides.1 (le_of_not_gt late),fun i hi => by simp [on_mark D _ _ _ hi,late]⟩
  | T t v =>
    simp only [positionE] at sides
    simp only [expandNE,cap_TE,T_posE D hs,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      avoids_iff,half_iff,L40VVQ.beta]
    by_cases early : posTE p n D.rest g t v ≤ l
    · exact Or.inr ⟨sides.1 early,fun i hi => by simp [on_mark D _ _ _ hi,early]⟩
    · exact Or.inl ⟨sides.2 (lt_of_not_ge early),fun i hi => by simp [on_mark D _ _ _ hi,early]⟩
  | D => cases hx

private theorem project_invE (h : VVQEAux.Row p n e g) (hs : VVQEAux.Row p n D.rest g) (l : ℕ)
    {x : MVx p.length n.length e.length} (hx : ValidE p n e g x) (out : L40VVNQ.capV p n e g l I x = true) :
    expandNE (g := g) D l (projectN D x) = x := by
  classical
  cases x with
  | F s u =>
    simp only [L40VVNQ.capV,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,avoids_iff,ori_iff] at out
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
  | T t v =>
    simp only [L40VVNQ.capV,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,avoids_iff,half_iff] at out
    apply congrArg (MVx.T t)
    apply reconstruct
    have rke := rankE (g := g) (p := p) (n := n) D
    have ble : levT n D.rest t (keep D v) ≤ L40VVNQ.rk p n D.rest g := by
      have := size_bound n t; have := size_bound D.rest (keep D v); have := hs.reserve
      unfold levT L40VVNQ.rk; omega
    rcases out with ⟨le,empty⟩ | ⟨le,full⟩
    · have sz := recover_size (q := False) D Prod.snd (u := v) (by simpa using empty)
      have late : ¬posTE p n D.rest g t (keep D v) ≤ l := by
        simp only [if_false,add_zero] at sz; unfold posTE levT L40VVQ.beta at *; omega
      simpa [late] using empty
    · have sz := recover_size (q := True) D Prod.snd (u := v) (by simpa using full)
      have early : posTE p n D.rest g t (keep D v) ≤ l := by
        simp only [if_true] at sz; unfold posTE levT at *; omega
      simpa [early] using full
  | D => cases hx

private theorem cap_imageE (h : VVQEAux.Row p n e g) (hs : VVQEAux.Row p n D.rest g)
    (l : Fin (L40VVNQ.rk p n e g+1)) (lv : L40VVNQ.isNVx p n e g (.C l I) = true)
    (k : Fin (L40VVNQ.rk p n D.rest g+1)) (J : Item D.rest.length) (mem : L40VVQ.VVx.C k J ∈ cutoffVE p n D.rest g l.val) :
    expandE D l.val (.C k J) ∈ selectVE p n e g (outerVE l.val I) := by
  classical
  obtain ⟨lp,vb,ni⟩ := (valid_cap h ..).mp lv
  obtain ⟨kv,whereK⟩ := memCutE.mp mem
  obtain ⟨kp,kb,nj⟩ := (valid_cap hs ..).mp kv
  let b := L40VVQ.beta D.rest k.val J
  let hot := l.val < b
  let K := liftOpt D id hot J
  have kp' := start_eqE D k
  have bp := C_pos D l.val k.val J
  change L40VVQ.beta e k.val K = shift l.val (L40VVQ.capU e I) b at bp
  have even : b % 2 = 0 := by
    have eq := kv
    simp only [L40VVNQ.isNVx,Bool.and_eq_true] at eq
    exact (of_decide_eq_true eq.1.2).1
  have sides := window_side (w := L40VVQ.capU e I) lp even
  have cap : L40VVNQ.isNVx p n e g (.C (Inner.put (L40VVNQ.rk p n e g) k.val) K) = true := by
    apply (valid_cap h ..).mpr
    rw [kp',bp]
    refine ⟨kp,?_,?_⟩
    · have rr := rankE (g := g) (p := p) (n := n) D
      change b ≤ L40VVNQ.rk p n D.rest g at kb
      unfold shift; split_ifs <;> omega
    · obtain ⟨j,hj⟩ := nj
      exact ⟨(D.idx j).val,fun z => hj ((congrFun (keep_lift D id hot J) j).symm.trans z)⟩
  refine memSelectE.mpr ⟨cap,?_⟩
  change cleft e (Inner.put (L40VVNQ.rk p n e g) k.val).val K l.val I ∨
    ((Inner.put (L40VVNQ.rk p n e g) k.val).val = 0 ∧ cin e l.val I (Inner.put (L40VVNQ.rk p n e g) k.val).val K)
  rw [kp']
  by_cases act : l.val < b
  · have zero : k.val = 0 := whereK.resolve_right (not_le.mpr act)
    refine Or.inr ⟨zero,by rw [zero]; omega,?_,extension_on.mpr ?_,extra_item D J nj⟩
    · rw [bp]; exact sides.2 act
    · intro i hi; simp [K,on_mark D _ _ _ hi, hot,act]
  · exact Or.inl ⟨by rw [bp]; exact sides.1 (le_of_not_gt act),
      disjoint_on.mpr (fun i hi => by simp [K,on_mark D _ _ _ hi,hot,act])⟩

private theorem cap_preimageE (h : VVQEAux.Row p n e g) (hs : VVQEAux.Row p n D.rest g)
    (l : Fin (L40VVNQ.rk p n e g+1)) (lv : L40VVNQ.isNVx p n e g (.C l I) = true)
    (t : Fin (L40VVNQ.rk p n e g+1)) (J : Item e.length) (hm : L40VVQ.VVx.C t J ∈ selectVE p n e g (outerVE l.val I)) :
    ∃ y ∈ cutoffVE p n D.rest g l.val, expandE D l.val y = .C t J := by
  classical
  obtain ⟨vvalid,vouter⟩ := memSelectE.mp hm
  obtain ⟨tp,tb,nj⟩ := (valid_cap h ..).mp vvalid
  obtain ⟨lp,lb,ni⟩ := (valid_cap h ..).mp lv
  have rkEq := rankE (g := g) (p := p) (n := n) D
  have lbound : l.val + 2 ≤ L40VVNQ.rk p n D.rest g := by unfold L40VVQ.beta at lb; omega
  have tbound : t.val ≤ L40VVNQ.rk p n D.rest g := by
    rcases vouter with left | ⟨zero,_⟩
    · have a := left.1; unfold L40VVQ.beta at a; omega
    · omega
  let k : Fin (L40VVNQ.rk p n D.rest g+1) := ⟨t.val,by omega⟩
  let K := keep D J
  let b := L40VVQ.beta D.rest t.val K
  have idx : Inner.put (L40VVNQ.rk p n e g) k.val = t := Fin.ext (start_eqE D k)
  have get (q : Prop) [Decidable q] (agree : ∀ i, I i ≠ none → J i = if q then (I i).map id else none) :
      L40VVQ.beta e t.val J = b + (if q then L40VVQ.capU e I else 0) := by
    have ww := weight_lift D id q (keep D J)
    rw [reconstruct D id q J agree] at ww
    change L40VVQ.capU e J = L40VVQ.capU D.rest K + _ at ww
    dsimp only [b,L40VVQ.beta]; omega
  have assemble (nz : ∃ j, K j ≠ none) (ub : b ≤ L40VVNQ.rk p n D.rest g) (stage : k.val = 0 ∨ b ≤ l.val)
      (ag : ∀ i, I i ≠ none → J i = if l.val < b then (I i).map id else none) :
      ∃ y ∈ cutoffVE p n D.rest g l.val, expandE D l.val y = .C t J :=
    ⟨.C k K,memCutE.mpr ⟨(valid_cap hs ..).mpr ⟨tp,ub,nz⟩,stage⟩,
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

private theorem outer_CME (row : VVQEAux.Row p n e g) (l : Fin (L40VVNQ.rk p n e g+1))
    (lv : L40VVNQ.isNVx p n e g (.C l I) = true) {d : ℤ}
    (ih : CMADMAux.CMdim (flag (cutoffVE p n D.rest g l.val) (L40VVNQ.vadj p n D.rest g)) d) :
    CMADMAux.CMdim (flag (selectVE p n e g (outerVE l.val I)) (L40VVNQ.vadj p n e g)) d := by
  classical
  let h := row
  let hs := VVQEAux.preserves D row
  obtain ⟨lp,lb,ni⟩ := (valid_cap h ..).mp lv
  letI : Nonempty (Vertex p n D.rest g) := ⟨.N (.F (fun _ => none) (fun _ => none))⟩
  refine flag_chart (A := selectVE p n e g (outerVE l.val I)) (B := cutoffVE p n D.rest g l.val)
    (r := L40VVNQ.vadj p n e g) (s := L40VVNQ.vadj p n D.rest g) (expandE D l.val) ?_
    (fun x _ y _ => expand_injE D _ x y) (expand_edgeE D h hs ni l.val) ih
  intro x
  constructor
  · intro hx
    cases x with
    | C t J => exact cap_preimageE D h hs l lv t J hx
    | N x =>
      obtain ⟨vv,adj⟩ := memSelectE.mp hx
      exact ⟨.N (projectN D x),memCutE.mpr ⟨project_validE D h hs vv,trivial⟩,
        congrArg L40VVQ.VVx.N (project_invE D h hs l.val vv adj)⟩
  · rintro ⟨y,hy,rfl⟩
    cases y with
    | C k J => exact cap_imageE D h hs l lv k J hy
    | N x =>
      have vv := (memCutE.mp hy).1
      exact memSelectE.mpr ⟨valid_expandNE (g := g) D h hs l.val vv,expandN_outE D hs lp vv⟩

end Window

/-- Every stage follows from the base theorem on the deletion-closed row family. -/
theorem stages_of_base (baseCM : ∀ p n e g, Row p n e g → CMADMAux.CMdim (baseE p n e g)
    ((((p.length+1)/2 : ℕ) : ℤ) + (((n.length+1)/2 : ℕ) : ℤ) + (e.length : ℤ) - 1))
    (p n e g : List ℕ) (row : Row p n e g) (S : Finset (Vertex p n e g))
    (init : Initial (baseVertsE p n e g) (laterVertsE p n e g) (keyVE p n e g) S) :
    CMADMAux.CMdim (flag S (L40VVNQ.vadj p n e g))
      ((((p.length+1)/2 : ℕ) : ℤ) + (((n.length+1)/2 : ℕ) : ℤ) + (e.length : ℤ) - 1) := by
  classical
  refine stage_induction (B := baseVertsE p n e g) (T := laterVertsE p n e g) (key := keyVE p n e g)
    (r := L40VVNQ.vadj p n e g) (baseCM p n e g row) (fun _ hx _ hy _ eq => tied_falseE row hx hy eq) ?_ S init
  intro v hv nb
  obtain ⟨valid,later⟩ := memLaterE.mp hv
  cases v with
  | N x => exact (later trivial).elim
  | C l I =>
    let D := Deletion.row e I
    have small := stages_of_base baseCM p n D.rest g (preserves D row) (cutoffVE p n D.rest g l.val) (cut_initE _)
    have ip := inside_cmE row l I valid
    have op := Window.outer_CME D row l valid small
    have cm := flag_split (parts_disjointE row l.val I)
      (fun _ hx _ hy => parts_crossE row _ I (memSelectE.mp hx).2 (memSelectE.mp hy).2) ip op
    have cnt := Deletion.card_rest D
    rw [show keyVE p n e g (.C l I) = sortKey e l.val I from rfl,neighbor_partsE row l I later]
    convert cm using 1 <;> omega
termination_by e.length
decreasing_by
  exact deletion_shortens (Deletion.row e I) (((valid_cap row l I).mp valid).2.2)

theorem of_base (baseCM : ∀ p n e g, Row p n e g → CMADMAux.CMdim (baseE p n e g)
    ((((p.length+1)/2 : ℕ) : ℤ) + (((n.length+1)/2 : ℕ) : ℤ) + (e.length : ℤ) - 1)) : L40VVE.VVQE := by
  intro p n e g row
  have eq : L40VVNQ.QVN p n e g = flag (L40VVNQ.nverts p n e g) (L40VVNQ.vadj p n e g) := by
    classical
    ext C
    simp [L40VVNQ.QVN,mem_flag]
  rw [eq]
  exact stages_of_base baseCM p n e g (row_of_frozen row) _ all_initE

namespace Base

/-- The zero-endpoint base depends on cycle counts alone. -/
inductive Label (a b c : ℕ)
  | cap (I : Item c)
  | front (s : Lab a) (u : Lab c)
  | rear (t : Lab b) (v : Lab c)
  deriving DecidableEq, Fintype

noncomputable instance (a b c : ℕ) : LinearOrder (Label a b c) :=
  LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective

variable {a b c : ℕ}

def live : Label a b c → Prop
  | .cap I => ∃ i, I i ≠ none
  | .front s _ => count s % 2 = 1
  | .rear t _ => count t % 2 = 1

def precedes : Label a b c → Label a b c → Bool
  | .cap I,.cap J => L40VVQ.inclI I J
  | .cap I,.front _ u => L40VVQ.orientIn I u
  | .cap I,.rear _ v => L40VVQ.avoids I v
  | .front s u,.front t v => incl s t && incl u v
  | .front _ u,.rear _ v => disj u v
  | .rear s u,.rear t v => incl t s && incl v u
  | _,_ => false

def adjacent (x y : Label a b c) := precedes x y || precedes y x

noncomputable def labels (a b c : ℕ) : Finset (Label a b c) := by
  classical exact Finset.univ.filter live

noncomputable def complex (a b c : ℕ) := flag (labels a b c) adjacent

def embed (p n e g : List ℕ) : Label p.length n.length e.length → Vertex p n e g
  | .cap I => .C 0 I
  | .front s u => .N (.F s u)
  | .rear t v => .N (.T t v)

private theorem embed_inj : Function.Injective (embed p n e g) := by
  intro x y h
  cases x <;> cases y <;> simp_all [embed]

private theorem cap0 (h : Row p n e g) (I : Item e.length) :
    L40VVNQ.isNVx p n e g (.C 0 I) = true ↔ ∃ i, I i ≠ none := by
  have w := @size_bound e (ori I)
  rw [← weight] at w
  have := h.reserve
  rw [valid_cap h]
  simp only [Fin.val_zero,Nat.zero_mod,L40VVQ.beta,Nat.zero_add,true_and,L40VVNQ.rk]
  exact and_iff_right (by omega)

private theorem embed_mem (h : Row p n e g) (x : Label p.length n.length e.length) :
    embed p n e g x ∈ baseVertsE p n e g ↔ x ∈ labels _ _ _ := by
  classical
  rw [memBaseVE]
  simp only [labels,Finset.mem_filter,Finset.mem_univ,true_and]
  cases x with
  | front s u => exact (and_iff_left trivial).trans (valid_F h s u)
  | rear t v => exact (and_iff_left trivial).trans (valid_T h t v)
  | cap I => exact (and_iff_left rfl).trans (cap0 h I)

private theorem cap_front (h : Row p n e g) (I : Item e.length)
    (s : Lab p.length) (u : Lab e.length) (odd : count s % 2 = 1) :
    L40VVNQ.capV p n e g 0 I (.F s u) = true ↔ L40VVQ.orientIn I u = true := by
  have pos := size_parity p 1 h.po s
  simp only [one_ne_zero,if_false,odd] at pos
  have nonzero : ¬levF p e s u ≤ 0 := by unfold levF; omega
  simp only [L40VVNQ.capV,decide_eq_false nonzero,Bool.false_and,Bool.false_or,
    Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨And.right,fun incl => ⟨?_,incl⟩⟩
  have := orient_size (peFacts h) I u incl
  unfold levF L40VVQ.beta
  omega

private theorem cap_rear (h : Row p n e g) (I : Item e.length)
    (t : Lab n.length) (v : Lab e.length) (odd : count t % 2 = 1) :
    L40VVNQ.capV p n e g 0 I (.T t v) = true ↔ L40VVQ.avoids I v = true := by
  have k := h.reserve
  have nr := h.evenRank
  have w := (peFacts h).wev (ori I)
  rw [← weight] at w
  have vpar := (peFacts h).wev v
  have tpar : lsize n t % 2 = 1 := by simpa [odd] using size_parity n 1 h.no t
  have st := size_bound n t
  have sv := size_bound e v
  have nonzero : ¬L40VVNQ.rk p n e g - levT n e t v ≤ 0 := by unfold L40VVNQ.rk levT; omega
  simp only [L40VVNQ.capV,decide_eq_false nonzero,Bool.false_and,Bool.or_false,
    Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨And.right,fun sep => ⟨?_,sep⟩⟩
  have := avoids_size I v sep
  unfold L40VVNQ.rk at nr ⊢
  unfold L40VVQ.beta levT
  omega

private theorem cap_pair (h : Row p n e g) (I J : Item e.length) (ne : I ≠ J) :
    L40VVQ.capcap e 0 I 0 J = true ↔ L40VVQ.inclI I J = true ∨ L40VVQ.inclI J I = true := by
  have pe : ∀ x y, (itemCoord x).le (itemCoord y) = true ↔ x = none ∨ x = y := by decide
  have rel (A B : Item e.length) : pLe (capMap (a := 2) (b := 2) A) (capMap B) = true ↔
      L40VVQ.inclI A B = true := by simp [capMap, CMADMAux.pLe_mk, pe, z_le, L40VVQ.inclI]
  exact (capcap_rel (peFacts h) I J ne).trans (or_congr (rel I J) (rel J I))

private theorem edge_same {k : List ℕ} (hp : Pos k) (he : Pos e)
    (s t : Lab k.length) (u v : Lab e.length) (ne : ¬(s = t ∧ u = v)) :
    ((!(decide (levF k e s u = levF k e t v)) && ((incl s t && incl u v) || (incl t s && incl v u))) ||
     (!(decide (levF k e t v = levF k e s u)) && ((incl t s && incl v u) || (incl s t && incl u v)))) = true ↔
      ((incl s t && incl u v) || (incl t s && incl v u)) = true := by
  have f := @nested_ne k e hp he s t u v ne
  have r := @nested_ne k e hp he t s v u (fun ⟨a,b⟩ => ne ⟨a.symm,b.symm⟩)
  simp only [levF,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,incl,
    decide_eq_true_eq,Inc] at *
  grind

private theorem either_true {u v : Bool} : (u || v) = true ↔ u = true ∨ v = true := by
  cases u <;> cases v <;> decide

theorem embed_edge (h : Row p n e g) (x : Label p.length n.length e.length) (hx : x ∈ labels _ _ _)
    (y : Label p.length n.length e.length) (hy : y ∈ labels _ _ _) (ne : x ≠ y) :
    L40VVNQ.vadj p n e g (embed p n e g x) (embed p n e g y) = true ↔ adjacent x y = true := by
  classical
  have pp : Pos p := fun x hx => by have := h.po x hx; omega
  have pn : Pos n := fun x hx => by have := h.no x hx; omega
  have he : Pos e := fun x hx => (h.ev x hx).2
  simp only [labels,Finset.mem_filter,Finset.mem_univ,true_and] at hx hy
  cases x with
  | cap I =>
    cases y with
    | cap J =>
      change L40VVQ.capcap e 0 I 0 J = true ↔ (L40VVQ.inclI I J || L40VVQ.inclI J I) = true
      exact (cap_pair h I J (fun eq => ne (eq ▸ rfl))).trans either_true.symm
    | front s u => simpa only [embed,L40VVNQ.vadj,Fin.val_zero,adjacent,precedes,Bool.or_false] using cap_front h I s u hy
    | rear t v => simpa only [embed,L40VVNQ.vadj,Fin.val_zero,adjacent,precedes,Bool.or_false] using cap_rear h I t v hy
  | front s u =>
    cases y with
    | cap J => simpa only [embed,L40VVNQ.vadj,Fin.val_zero,adjacent,precedes,Bool.false_or] using cap_front h J s u hx
    | front t v => exact edge_same pp he s t u v (fun ⟨a,b⟩ => ne (a ▸ b ▸ rfl))
    | rear t v => simpa only [embed,L40VVNQ.vadj,Fin.val_zero,adjacent,precedes,Bool.or_false] using closed_FT h s t u v
  | rear t v =>
    cases y with
    | cap J => simpa only [embed,L40VVNQ.vadj,Fin.val_zero,adjacent,precedes,Bool.false_or] using cap_rear h J t v hx
    | front s u =>
      rw [qadj_symmE h]
      simpa only [embed,L40VVNQ.vadj,Fin.val_zero,adjacent,precedes,Bool.false_or] using closed_FT h s t u v
    | rear t' v' =>
      change L40VVNQ.nadj p n e g (.T t v) (.T t' v') = true ↔
        ((incl t' t && incl v' v) || (incl t t' && incl v v')) = true
      rw [Bool.or_comm (incl t' t && incl v' v)]
      exact edge_same pn he t t' v v' (fun ⟨a,b⟩ => ne (a ▸ b ▸ rfl))

theorem transfer (h : Row p n e g) {d : ℤ} (hc : CMADMAux.CMdim (complex p.length n.length e.length) d) :
    CMADMAux.CMdim (baseE p n e g) d := by
  classical
  letI : Nonempty (Label p.length n.length e.length) := ⟨.cap (fun _ => none)⟩
  apply flag_chart (B := labels _ _ _) (s := adjacent) (embed p n e g) _ (fun _ _ _ _ eq => embed_inj (p := p) (n := n) (e := e) (g := g) eq) (embed_edge h) hc
  intro v
  constructor
  · intro hv
    have valid := (memBaseVE.mp hv).1
    cases v with
    | N x =>
      cases x with
      | D => cases valid
      | F s u => exact ⟨.front s u,(embed_mem h _).mp hv,rfl⟩
      | T t v => exact ⟨.rear t v,(embed_mem h _).mp hv,rfl⟩
    | C al I =>
      have zero : al = 0 := Fin.ext (memBaseVE.mp hv).2
      subst al
      exact ⟨.cap I,(embed_mem h _).mp hv,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact (embed_mem h x).mpr hx

end Base

namespace Base

/-- A certificate built from simplices and unions with an intersection of
codimension at most one. The index counts vertices in a facet. -/
inductive Assembly {V : Type} [DecidableEq V] : Finset (Finset V) → ℕ → Prop
  | simplex (S : Finset V) : Assembly S.powerset S.card
  | glue {A B : Finset (Finset V)} {k j : ℕ} :
      Assembly A k → Assembly B k → Assembly (A ∩ B) j → k ≤ j + 1 → Assembly (A ∪ B) k

private theorem simplex_CM {V : Type} [LinearOrder V] [Fintype V] (s : Finset V) :
    CMADMAux.CMdim s.powerset ((s.card : ℤ)-1) := by
  classical
  have cx (t : Finset V) : F1.IsComplex t.powerset :=
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),fun _ hc _ sub => Finset.mem_powerset.mpr
      (sub.trans (Finset.mem_powerset.mp hc))⟩
  induction s using Finset.induction_on with
  | empty =>
    have hd : F1.dim (∅ : Finset V).powerset = -1 := by simp [F1.dim]
    apply CMADMAux.CMdim_of_sized (CMADMAux.cm_small (cx _) (by omega))
    intro C hc
    refine ⟨∅,by simp,Finset.mem_powerset.mp hc,by simp⟩
  | @insert v s hv ih =>
    let S := insert v s
    have hvS : v ∈ S := Finset.mem_insert_self ..
    have lk : F1.link S.powerset {v} = s.powerset := by
      ext C
      simp only [F1.link,Finset.mem_filter,Finset.mem_powerset,Finset.disjoint_singleton_right,
        Finset.union_subset_iff,Finset.singleton_subset_iff,hvS,and_true]
      constructor
      · rintro ⟨sub,no,_⟩ x hx
        exact (Finset.mem_insert.mp (sub hx)).resolve_left (fun eq => no (eq ▸ hx))
      · intro sub
        exact ⟨sub.trans (Finset.subset_insert ..),fun h => hv (sub h),sub.trans (Finset.subset_insert ..)⟩
    have star : CMADMAux.closedStar S.powerset v = S.powerset := by
      ext C
      simp [CMADMAux.closedStar,Finset.insert_subset_iff,hvS]
    have cm := CMADMAux.CMdim_closedStar (cx S) (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hvS))
      (lk ▸ ih)
    rw [star] at cm
    simpa [S,Finset.card_insert_of_notMem hv] using cm

theorem Assembly.cm {V : Type} [LinearOrder V] [Fintype V] {A : Finset (Finset V)} {k : ℕ}
    (cert : Assembly A k) : CMADMAux.CMdim A ((k : ℤ)-1) := by
  induction cert with
  | simplex S => exact simplex_CM S
  | glue _ _ _ bound ha hb hc => exact CMADMAux.cm_glue_ge ha hb hc (by omega)

theorem Assembly.cm_of_decEq {V : Type} [LinearOrder V] [Fintype V] {D : DecidableEq V}
    {A : Finset (Finset V)} {k : ℕ} (cert : @Assembly V D A k) :
    CMADMAux.CMdim A ((k : ℤ)-1) := by
  have same : D = (fun a b => LinearOrder.toDecidableEq a b) := Subsingleton.elim _ _
  subst same
  exact cert.cm

theorem Assembly.closed {V : Type} [DecidableEq V] {K : Finset (Finset V)} {k : ℕ}
    (cert : Assembly K k) : ∀ C ∈ K, ∀ D ⊆ C, D ∈ K := by
  induction cert with
  | simplex S => exact fun _ hc _ sub => Finset.mem_powerset.mpr (sub.trans (Finset.mem_powerset.mp hc))
  | glue _ _ _ _ ha hb _ =>
    intro C hc D sub
    exact Finset.mem_union.mpr ((Finset.mem_union.mp hc).imp (fun h => ha C h D sub) (fun h => hb C h D sub))

/-- A construction can be checked «over» each individual simplex when its restrictions
preserve unions and intersections. -/
private theorem assemble_over {V W : Type} [DecidableEq V] [DecidableEq W]
    {K : Finset (Finset V)} {k : ℕ} (cert : Assembly K k)
    (P : Finset (Finset V) → Finset (Finset W)) (r : ℕ → ℕ)
    (increment : ∀ a b, a ≤ b+1 → r a ≤ r b+1)
    (unionEq : ∀ A B, P (A ∪ B) = P A ∪ P B)
    (interEq : ∀ A B, P (A ∩ B) = P A ∩ P B)
    (simplex : ∀ S ∈ K, Assembly (P S.powerset) (r S.card)) :
    Assembly (P K) (r k) := by
  induction cert with
  | simplex S => exact simplex S (Finset.mem_powerset.mpr Finset.Subset.rfl)
  | @glue A B k j ca cb cc le ia ib ic =>
    rw [unionEq]
    apply Assembly.glue (ia (fun S hs => simplex S (Finset.mem_union_left _ hs)))
      (ib (fun S hs => simplex S (Finset.mem_union_right _ hs)))
    · rw [← interEq]
      exact ic (fun S hs => simplex S (Finset.mem_union_left _ (Finset.mem_inter.mp hs).1))
    · exact increment k j le

end Base

namespace Base
section Certificates

variable {V W : Type} [DecidableEq V] [DecidableEq W]

private noncomputable def «over» (A : Finset (Finset W)) (π : Finset W → Finset V) (K : Finset (Finset V)) :=
  A.filter (fun C => π C ∈ K)

private theorem assemble_fibres {K : Finset (Finset V)} {k : ℕ} (cert : Assembly K k)
    (A : Finset (Finset W)) (π : Finset W → Finset V) (r : ℕ → ℕ)
    (inc : ∀ a b, a ≤ b+1 → r a ≤ r b+1)
    (fib : ∀ s ∈ K, Assembly («over» A π s.powerset) (r s.card)) :
    Assembly («over» A π K) (r k) := by
  apply assemble_over cert («over» A π) r inc _ _ fib
  · intro X Y
    ext C
    simp only [«over»,Finset.mem_filter,Finset.mem_union]
    tauto
  · intro X Y
    ext C
    simp only [«over»,Finset.mem_filter,Finset.mem_inter]
    tauto

noncomputable def cone [Fintype V] (v : V) (K : Finset (Finset V)) :=
  «over» Finset.univ (fun C => C.erase v) K

private theorem mem_cone [Fintype V] {v : V} {K : Finset (Finset V)} {C : Finset V} :
    C ∈ cone v K ↔ C.erase v ∈ K := by simp [cone,«over»]

private theorem cone_simplex [Fintype V] (v : V) (S : Finset V) :
    cone v S.powerset = (insert v S).powerset := by
  ext C
  rw [mem_cone,Finset.mem_powerset,Finset.mem_powerset]
  constructor
  · intro sub x hx
    by_cases eq : x = v
    · exact Finset.mem_insert.mpr (Or.inl eq)
    · exact Finset.mem_insert_of_mem (sub (Finset.mem_erase.mpr ⟨eq,hx⟩))
  · intro sub x hx
    obtain ⟨ne,h⟩ := Finset.mem_erase.mp hx
    exact (Finset.mem_insert.mp (sub h)).resolve_left ne

theorem Assembly.cone [Fintype V] {K : Finset (Finset V)} {k : ℕ}
    (cert : Assembly K k) (v : V) (fresh : ∀ s ∈ K, v ∉ s) : Assembly (Base.cone v K) (k+1) := by
  apply assemble_fibres cert Finset.univ (fun C => C.erase v) (·+1) (by omega)
  intro s hs
  change Assembly (Base.cone v s.powerset) _
  rw [cone_simplex,← Finset.card_insert_of_notMem (fresh s hs)]
  exact .simplex _

noncomputable def walls (S T : Finset V) := S.powerset.filter (fun C => ∃ v ∈ T, v ∉ C)

private theorem mem_walls {C S T : Finset V} : C ∈ walls S T ↔ C ⊆ S ∧ ∃ v ∈ T, v ∉ C := by
  simp [walls]

private theorem walls_build (S T : Finset V) (sub : T ⊆ S) (pos : T.Nonempty) :
    Assembly (walls S T) (S.card-1) := by
  classical
  induction T using Finset.induction_on generalizing S with
  | empty => simp at pos
  | @insert v T vn ih =>
    have vs := sub (Finset.mem_insert_self ..)
    have after : T ⊆ S.erase v := fun x hx => Finset.mem_erase.mpr
      ⟨fun eq => vn (eq ▸ hx),sub (Finset.mem_insert_of_mem hx)⟩
    have join : walls S (insert v T) = (S.erase v).powerset ∪ walls S T := by
      ext C
      have erase : C ⊆ S.erase v ↔ C ⊆ S ∧ v ∉ C := by
        constructor
        · intro h
          exact ⟨h.trans (Finset.erase_subset ..),fun hv => Finset.notMem_erase v S (h hv)⟩
        · rintro ⟨sub,miss⟩ j hj
          exact Finset.mem_erase.mpr ⟨fun eq => miss (eq ▸ hj),sub hj⟩
      simp only [mem_walls,Finset.mem_union,Finset.mem_powerset,erase,
        Finset.exists_mem_insert]
      tauto
    have meet : (S.erase v).powerset ∩ walls S T = walls (S.erase v) T := by
      ext C
      simp only [Finset.mem_inter,mem_walls,Finset.mem_powerset]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.1.trans (Finset.erase_subset ..),h.2⟩⟩
    rw [join]
    have h := Assembly.simplex (S.erase v)
    rw [Finset.card_erase_of_mem vs] at h
    rcases T.eq_empty_or_nonempty with rfl | hn
    · simpa [walls] using h
    · apply Assembly.glue h (ih S ((Finset.subset_insert ..).trans sub) hn)
      · rw [meet]; exact ih (S.erase v) after hn
      · have := Finset.card_erase_add_one vs
        omega

end Certificates

end Base

namespace Base

section SignedChains

variable {V : Type} [Fintype V] [DecidableEq V]

private noncomputable def oddChains (K : Finset (Finset V)) :=
  «over» (CMADMAux.orderComplex ((Finset.univ : Finset (Finset V)).filter (fun s => s.card % 2 = 1)))
    (fun C => C.biUnion id) K

private theorem mem_oddChains {K : Finset (Finset V)} {C : Finset (Finset V)} :
    C ∈ oddChains K ↔ (∀ t ∈ C, t.card % 2 = 1) ∧
      (∀ s ∈ C, ∀ t ∈ C, s ⊆ t ∨ t ⊆ s) ∧ C.biUnion id ∈ K := by
  classical
  simp [oddChains,«over»,CMADMAux.mem_orderComplex,Finset.subset_iff,and_assoc]

private theorem into_union {T : Finset (Finset V)} {s : Finset V} (hs : s ∈ T) : s ⊆ T.biUnion id :=
  fun _ hx => Finset.mem_biUnion.mpr ⟨s,hs,hx⟩

private theorem cover_union {C : Finset (Finset V)} {S : Finset V}
    (non : C.Nonempty) (cmp : ∀ x ∈ C, ∀ y ∈ C, x ⊆ y ∨ y ⊆ x) (e : C.biUnion id = S) : S ∈ C := by
  obtain ⟨m,hm,top⟩ := CMADMAux.chain_greatest non cmp
  have eq : C.biUnion id = m := by
    apply Finset.Subset.antisymm
    · exact Finset.biUnion_subset.mpr (fun x hx => top x hx)
    · exact into_union hm
  rw [← e,eq]
  exact hm

private theorem odd_simplex (S : Finset V) : Assembly (oddChains S.powerset) ((S.card+1)/2) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hn
    · have e : oddChains ((∅ : Finset V).powerset) = (∅ : Finset (Finset V)).powerset := by
        ext C
        rw [mem_oddChains,Finset.mem_powerset,Finset.mem_powerset]
        constructor
        · rintro ⟨odd,_,sub⟩ t ht
          have tz := Finset.subset_empty.mp ((into_union ht).trans sub)
          simpa [tz] using odd t ht
        · intro h
          obtain rfl := Finset.subset_empty.mp h
          simp
      rw [e]; simpa using Assembly.simplex (∅ : Finset (Finset V))
    · let W := walls S S
      have w := walls_build S S Finset.Subset.rfl hn
      have hW : Assembly (oddChains W) (((S.card-1)+1)/2) := by
        apply assemble_fibres w _ _ (fun k => (k+1)/2) (by omega)
        intro t ht
        obtain ⟨sub,y,hy,miss⟩ := mem_walls.mp ht
        exact ih t (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => miss (eq ▸ hy)⟩)
      have inW {t : Finset V} : t ∈ W ↔ t ⊆ S ∧ t ≠ S := by
        rw [mem_walls]
        constructor
        · rintro ⟨sub,x,hx,miss⟩; exact ⟨sub,fun eq => miss (eq ▸ hx)⟩
        · rintro ⟨sub,ne⟩; exact ⟨sub,Finset.not_subset.mp (fun rev => ne (sub.antisymm rev))⟩
      have split {C : Finset (Finset V)} (hc : C ∈ oddChains S.powerset) (ns : S ∉ C) : C ∈ oddChains W := by
        obtain ⟨odd,cmp,hall⟩ := mem_oddChains.mp hc
        apply mem_oddChains.mpr ⟨odd,cmp,inW.mpr ⟨Finset.mem_powerset.mp hall,?_⟩⟩
        intro eq
        rcases C.eq_empty_or_nonempty with rfl | non
        · exact hn.ne_empty (by simpa using eq.symm)
        · exact ns (cover_union non cmp eq)
      have back {C : Finset (Finset V)} (hc : C ∈ oddChains W) : C ∈ oddChains S.powerset :=
        mem_oddChains.mpr ⟨(mem_oddChains.mp hc).1,(mem_oddChains.mp hc).2.1,
          Finset.mem_powerset.mpr (inW.mp (mem_oddChains.mp hc).2.2).1⟩
      have pos := Finset.card_pos.mpr hn
      by_cases isodd : S.card % 2 = 1
      · have fresh (C) (hc : C ∈ oddChains W) : S ∉ C := by
          intro h
          obtain ⟨sub,ne⟩ := inW.mp (mem_oddChains.mp hc).2.2
          exact ne (sub.antisymm (into_union h))
        have eq : oddChains S.powerset = cone S (oddChains W) := by
          ext C
          rw [mem_cone]
          constructor
          · intro hc
            apply split (C := C.erase S) _ (Finset.notMem_erase S C)
            obtain ⟨odd,cmp,sub⟩ := mem_oddChains.mp hc
            have le := Finset.erase_subset S C
            exact mem_oddChains.mpr ⟨fun _ h => odd _ (le h),fun _ h _ h' => cmp _ (le h) _ (le h'),
              Finset.mem_powerset.mpr (fun x hx => (Finset.mem_powerset.mp sub) (by
                obtain ⟨t,ht,hx⟩ := Finset.mem_biUnion.mp hx
                exact Finset.mem_biUnion.mpr ⟨t,le ht,hx⟩))⟩
          · intro hc
            by_cases present : S ∈ C
            · obtain ⟨odd,cmp,un⟩ := mem_oddChains.mp (back hc)
              let A := C.erase S
              have sub (t) (ht : t ∈ A) : t ⊆ S := (into_union ht).trans
                (Finset.mem_powerset.mp un)
              have restore : C = insert S A := (Finset.insert_erase present).symm
              rw [restore,mem_oddChains]
              simp only [Finset.forall_mem_insert,Finset.biUnion_insert,Finset.mem_powerset]
              exact ⟨⟨isodd,odd⟩,⟨⟨Or.inl Finset.Subset.rfl,fun t ht => Or.inr (sub t ht)⟩,
                fun t ht => ⟨Or.inl (sub t ht),cmp t ht⟩⟩,Finset.union_subset Finset.Subset.rfl (Finset.mem_powerset.mp un)⟩
            · rw [Finset.erase_eq_of_notMem present] at hc
              exact back hc
        rw [eq,show (S.card+1)/2 = ((S.card-1)+1)/2+1 by omega]
        exact hW.cone S fresh
      · have eq : oddChains S.powerset = oddChains W := by
          ext C
          exact ⟨fun hc => split hc (fun hs => isodd ((mem_oddChains.mp hc).1 S hs)),back⟩
        rw [eq,show (S.card+1)/2 = ((S.card-1)+1)/2 by omega]
        exact hW

private theorem odd_build {K : Finset (Finset V)} {k : ℕ} (cert : Assembly K k) :
    Assembly (oddChains K) ((k+1)/2) :=
  assemble_fibres cert _ _ (fun i => (i+1)/2) (by omega) (fun S _ => odd_simplex S)

end SignedChains
end Base

namespace Base
section Signs

variable {A : Type} [Fintype A] [DecidableEq A]

noncomputable def cross (S : Finset A) : Finset (Finset (A × Bool)) :=
  Finset.univ.filter (fun F => (∀ x ∈ F, x.1 ∈ S) ∧ (∀ i, (i,false) ∈ F → (i,true) ∉ F))

private theorem mem_cross {S : Finset A} {F : Finset (A × Bool)} :
    F ∈ cross S ↔ (∀ x ∈ F, x.1 ∈ S) ∧ (∀ i, (i,false) ∈ F → (i,true) ∉ F) := by
  classical simp [cross]

private theorem signed_build (S : Finset A) : Assembly (cross S) S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have eq : cross (∅ : Finset A) = (∅ : Finset (A × Bool)).powerset := by
      ext F
      rw [mem_cross,Finset.mem_powerset]
      constructor
      · exact fun h x hx => (Finset.notMem_empty _ (h.1 x hx)).elim
      · intro h; obtain rfl := Finset.subset_empty.mp h; simp
    rw [eq]; exact .simplex _
  | @insert i S ni ih =>
    let B (b : Bool) := cone (i,b) (cross S)
    have freshSign (b : Bool) (F) (h : F ∈ cross S) : (i,b) ∉ F := fun hi => ni ((mem_cross.mp h).1 _ hi)
    have describe {F} (b : Bool) : F ∈ B b ↔ F ∈ cross (insert i S) ∧ (i,!b) ∉ F := by
      rw [show F ∈ B b ↔ F.erase (i,b) ∈ cross S from mem_cone,mem_cross,mem_cross]
      simp only [Finset.mem_erase,Finset.mem_insert]
      constructor
      · rintro ⟨h,no⟩
        have missing : (i,!b) ∉ F := fun hin => ni (h _ ⟨by cases b <;> simp,hin⟩)
        refine ⟨⟨fun x hx => ?_,fun j hj hj' => ?_⟩,missing⟩
        · by_cases e : x = (i,b)
          · exact Or.inl (congrArg Prod.fst e)
          · exact Or.inr (h x ⟨e,hx⟩)
        · by_cases eq : j = i
          · subst j; cases b <;> simp_all
          · exact no j ⟨fun e => eq (congrArg Prod.fst e),hj⟩ ⟨fun e => eq (congrArg Prod.fst e),hj'⟩
      · rintro ⟨⟨h,no⟩,miss⟩
        refine ⟨?_,fun j hj hj' => no j hj.2 hj'.2⟩
        rintro ⟨k,c⟩ ⟨ne,hc⟩
        rcases h _ hc with eq | hs
        · change k = i at eq
          subst k
          cases b <;> cases c <;> simp_all
        · exact hs
    have join : cross (insert i S) = B false ∪ B true := by
      ext F
      rw [Finset.mem_union,describe,describe]
      constructor <;> intro h
      · have := (mem_cross.mp h).2 i
        simp only [Bool.not_false,Bool.not_true]
        tauto
      · tauto
    have meet : B false ∩ B true = cross S := by
      ext F
      rw [Finset.mem_inter,describe,describe]
      simp only [Bool.not_false,Bool.not_true]
      constructor
      · rintro ⟨⟨h,n₁⟩,_,n₀⟩
        refine mem_cross.mpr ⟨?_,(mem_cross.mp h).2⟩
        rintro ⟨j,b⟩ hj
        rcases Finset.mem_insert.mp ((mem_cross.mp h).1 _ hj) with e | hs
        · change j = i at e
          subst j
          cases b <;> contradiction
        · exact hs
      · intro h
        have big : F ∈ cross (insert i S) :=
          mem_cross.mpr ⟨fun x hx => Finset.mem_insert_of_mem ((mem_cross.mp h).1 x hx),(mem_cross.mp h).2⟩
        exact ⟨⟨big,freshSign true _ h⟩,big,freshSign false _ h⟩
    rw [join,Finset.card_insert_of_notMem ni]
    exact Assembly.glue (ih.cone _ (freshSign false)) (ih.cone _ (freshSign true)) (meet ▸ ih) (by omega)

end Signs
end Base

namespace Base

section Images
variable {V W : Type} [DecidableEq V] [DecidableEq W]

private noncomputable def push (f : V → W) (K : Finset (Finset V)) := K.image (fun s => s.image f)

private theorem Assembly.push {K : Finset (Finset V)} {k : ℕ} (cert : Assembly K k) (f : V → W) (U : Finset V)
    (inj : Set.InjOn f (U : Set V)) (sub : ∀ s ∈ K, s ⊆ U) : Assembly (Base.push f K) k := by
  classical
  induction cert with
  | simplex S =>
    have hs := sub S (Finset.mem_powerset.mpr Finset.Subset.rfl)
    have eq : Base.push f S.powerset = (S.image f).powerset := by
      ext C
      simp only [Base.push,Finset.mem_image,Finset.mem_powerset]
      constructor
      · rintro ⟨s,le,rfl⟩; exact Finset.image_subset_image le
      · intro le
        let s := S.filter (fun v => f v ∈ C)
        refine ⟨s,Finset.filter_subset ..,?_⟩
        ext w
        constructor
        · rintro h
          obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
          exact (Finset.mem_filter.mp hv).2
        · intro hw
          obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (le hw)
          exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,hw⟩,rfl⟩
    rw [eq,← Finset.card_image_of_injOn (inj.mono hs)]
    exact .simplex _
  | @glue A B k j ca cb cc h ia ib ic =>
    have a := fun s (hs : s ∈ A) => sub s (Finset.mem_union_left _ hs)
    have b := fun s (hs : s ∈ B) => sub s (Finset.mem_union_right _ hs)
    have eq : Base.push f (A ∩ B) = Base.push f A ∩ Base.push f B := by
      ext C
      simp only [Base.push,Finset.mem_image,Finset.mem_inter]
      constructor
      · rintro ⟨s,⟨ha,hb⟩,rfl⟩; exact ⟨⟨s,ha,rfl⟩,s,hb,rfl⟩
      · rintro ⟨⟨s,hs,rfl⟩,t,ht,e⟩
        have same : t = s := by
          ext x
          constructor
          · intro hx
            have w := Finset.mem_image_of_mem f hx
            rw [e] at w
            obtain ⟨y,hy,he⟩ := Finset.mem_image.mp w
            exact inj (a _ hs hy) (b _ ht hx) he ▸ hy
          · intro hx
            have w := Finset.mem_image_of_mem f hx
            rw [← e] at w
            obtain ⟨y,hy,he⟩ := Finset.mem_image.mp w
            exact inj (b _ ht hy) (a _ hs hx) he ▸ hy
        exact ⟨s,⟨hs,same ▸ ht⟩,rfl⟩
    change Assembly ((A ∪ B).image _) _
    rw [Finset.image_union]
    exact Assembly.glue (ia a) (ib b) (eq ▸ ic (fun s hs => a s (Finset.mem_inter.mp hs).1)) h

noncomputable def unions (A B : Finset (Finset V)) := A.biUnion (fun s => B.image (s ∪ ·))

private theorem mem_unions {A B : Finset (Finset V)} {s : Finset V} :
    s ∈ unions A B ↔ ∃ u ∈ A, ∃ v ∈ B, u ∪ v = s := by simp [unions]

private theorem join_build {K L : Finset (Finset V)} {k j : ℕ} (a : Assembly K k) (b : Assembly L j)
    (U : Finset V) (hK : ∀ s ∈ K, s ⊆ U) (hL : ∀ t ∈ L, Disjoint t U) :
    Assembly (unions K L) (k+j) := by
  classical
  let F (A B : Finset (Finset V)) := (unions K L).filter (fun s => s ∩ U ∈ A ∧ s \ U ∈ B)
  have parts {u v : Finset V} (hu : u ⊆ U) (hv : Disjoint v U) :
      (u ∪ v) ∩ U = u ∧ (u ∪ v) \ U = v := by
    have h := Finset.disjoint_left.mp hv
    constructor <;> ext x <;> simp only [Finset.mem_inter,Finset.mem_union,Finset.mem_sdiff] <;> grind
  have fiber {u v} (hu : u ∈ K) (hv : v ∈ L) : F u.powerset v.powerset = (u ∪ v).powerset := by
    ext s
    simp only [F,Finset.mem_filter,Finset.mem_powerset]
    constructor
    · rintro ⟨_,i,d⟩ x hx
      by_cases xu : x ∈ U
      · exact Finset.mem_union_left _ (i (Finset.mem_inter.mpr ⟨hx,xu⟩))
      · exact Finset.mem_union_right _ (d (Finset.mem_sdiff.mpr ⟨hx,xu⟩))
    · intro hs
      have i : s ∩ U ⊆ u := fun x hx => (Finset.mem_union.mp (hs (Finset.mem_inter.mp hx).1)).resolve_right
        (fun h => Finset.disjoint_left.mp (hL _ hv) h (Finset.mem_inter.mp hx).2)
      have d : s \ U ⊆ v := fun x hx => (Finset.mem_union.mp (hs (Finset.mem_sdiff.mp hx).1)).resolve_left
        (fun h => (Finset.mem_sdiff.mp hx).2 (hK _ hu h))
      exact ⟨mem_unions.mpr ⟨_,a.closed _ hu _ i,_,b.closed _ hv _ d,by ext; simp; tauto⟩,i,d⟩
  have total : unions K L = F K L := by
    ext s
    constructor
    · intro hs
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_unions.mp hs
      have e := parts (hK _ hu) (hL _ hv)
      exact Finset.mem_filter.mpr ⟨hs,by rwa [e.1],by rwa [e.2]⟩
    · exact fun h => (Finset.mem_filter.mp h).1
  rw [total]
  apply assemble_over a (fun A => F A L) (·+j) (by omega)
  · intro A B; ext; simp [F]; tauto
  · intro A B; ext; simp [F]; tauto
  · intro u hu
    apply assemble_over b (F u.powerset) (u.card+·) (by omega)
    · intro A B; ext; simp [F]; tauto
    · intro A B; ext; simp [F]; tauto
    · intro v hv
      have dis : Disjoint u v := (hL _ hv).symm.mono_left (hK _ hu)
      rw [fiber hu hv,← Finset.card_union_of_disjoint dis]
      exact .simplex _

end Images
end Base

namespace Base
section OddLabels

def graph {k : ℕ} (s : Lab k) : Finset (Fin k × Bool) :=
  Finset.univ.filter (fun u => s u.1 = some u.2)

private theorem mem_graph {k : ℕ} (s : Lab k) (i : Fin k) (b : Bool) :
    (i,b) ∈ graph s ↔ s i = some b := by simp [graph]

private def readGraph {k : ℕ} (S : Finset (Fin k × Bool)) : Lab k := fun i =>
  if (i,true) ∈ S then some true else if (i,false) ∈ S then some false else none

private theorem read_graph {k : ℕ} (s : Lab k) : readGraph (graph s) = s := by
  funext i
  cases h : s i with
  | none => simp [readGraph,mem_graph,h]
  | some b => cases b <;> simp [readGraph,mem_graph,h]

private theorem graph_read {k : ℕ} {S : Finset (Fin k × Bool)} (hs : S ∈ cross Finset.univ) :
    graph (readGraph S) = S := by
  ext ⟨i,b⟩
  have no := (mem_cross.mp hs).2 i
  by_cases t : (i,true) ∈ S <;> by_cases f : (i,false) ∈ S <;>
    cases b <;> simp_all [mem_graph,readGraph]

private theorem graph_incl {k : ℕ} (s t : Lab k) : graph s ⊆ graph t ↔ incl s t = true := by
  simp only [incl,decide_eq_true_eq]
  constructor
  · intro sub i
    cases h : s i with
    | none => exact Or.inl rfl
    | some b => exact Or.inr ((mem_graph t i b).mp (sub ((mem_graph s i b).mpr h))).symm
  · intro inc
    rintro ⟨i,b⟩ hi
    have val := (mem_graph s i b).mp hi
    exact (mem_graph ..).mpr (((inc i).resolve_left (by simp [val])).symm.trans val)

private theorem graph_card {k : ℕ} (s : Lab k) : (graph s).card = count s := by
  classical
  rw [← support_count]
  apply Finset.card_bij (fun x _ => x.1)
  · rintro ⟨i,b⟩ h
    simp [(mem_graph s i b).mp h]
  · rintro ⟨i,b⟩ hb ⟨j,c⟩ hc eq
    change i = j at eq
    subst j
    have := ((mem_graph s i b).mp hb).symm.trans ((mem_graph s i c).mp hc)
    rw [Option.some.inj this]
  · intro i hi
    have hn : s i ≠ none := (Finset.mem_filter.mp hi).2
    obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp hn
    exact ⟨(i,b),(mem_graph ..).mpr hb,rfl⟩

private noncomputable def signedFlags (k : ℕ) : Finset (Finset (Lab k)) :=
  push readGraph (oddChains (cross (Finset.univ : Finset (Fin k))))

private theorem signedFlags_build (k : ℕ) : Assembly (signedFlags k) ((k+1)/2) := by
  classical
  have cert := odd_build (signed_build (Finset.univ : Finset (Fin k)))
  simp only [Finset.card_univ,Fintype.card_fin] at cert
  apply cert.push readGraph (cross (Finset.univ : Finset (Fin k)))
  · intro s hs t ht eq
    exact (graph_read hs).symm.trans ((congrArg graph eq).trans (graph_read ht))
  · intro C hc t ht
    have sub := into_union ht
    refine mem_cross.mpr ⟨by simp,fun i h₀ h₁ => ?_⟩
    exact (mem_cross.mp (mem_oddChains.mp hc).2.2).2 i (sub h₀) (sub h₁)

private theorem mem_signedFlags {k : ℕ} {C : Finset (Lab k)} :
    C ∈ signedFlags k ↔ (∀ s ∈ C, count s % 2 = 1) ∧
      ∀ s ∈ C, ∀ t ∈ C, incl s t = true ∨ incl t s = true := by
  classical
  have valid {T : Finset (Finset (Fin k × Bool))} (ht : T ∈ oddChains (cross Finset.univ))
      {s : Finset (Fin k × Bool)} (hs : s ∈ T) : s ∈ cross Finset.univ := by
    have sub := into_union hs
    refine mem_cross.mpr ⟨by simp,fun i h₀ h₁ => ?_⟩
    exact (mem_cross.mp (mem_oddChains.mp ht).2.2).2 i (sub h₀) (sub h₁)
  constructor
  · rintro h
    obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨odd,chain,_⟩ := mem_oddChains.mp ht
    constructor
    · intro s hs
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hs
      rw [← graph_card,graph_read (valid ht hz)]
      exact odd z hz
    · intro s hs t hT
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hT
      simpa only [← graph_incl,graph_read (valid ht hz),graph_read (valid ht hw)] using chain z hz w hw
  · rintro ⟨odd,chain⟩
    refine Finset.mem_image.mpr ⟨C.image graph,mem_oddChains.mpr ⟨?_,?_,?_⟩,?_⟩
    · intro z hz
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hz
      rw [graph_card]
      exact odd s hs
    · intro z hz w hw
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hw
      exact (chain s hs t ht).imp (graph_incl ..).mpr (graph_incl ..).mpr
    · refine mem_cross.mpr ⟨by simp,?_⟩
      intro i h₀ h₁
      obtain ⟨z,hz,h₀⟩ := Finset.mem_biUnion.mp h₀
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨w,hw,h₁⟩ := Finset.mem_biUnion.mp h₁
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hw
      rcases chain s hs t ht with le | le
      · exact Bool.noConfusion (Option.some.inj (((mem_graph t i false).mp ((graph_incl ..).mpr le h₀)).symm.trans ((mem_graph t i true).mp h₁)))
      · exact Bool.noConfusion (Option.some.inj (((mem_graph s i false).mp h₀).symm.trans ((mem_graph s i true).mp ((graph_incl ..).mpr le h₁))))
    · simp [Finset.image_image,Function.comp_def,read_graph]

end OddLabels
end Base

namespace Base

def noPE : Lab 0 := fun i => i.elim0

private def front0 {a : ℕ} (b : ℕ) (s : Lab a) : Label a b 0 := .front s noPE
private def rear0 (a : ℕ) {b : ℕ} (t : Lab b) : Label a b 0 := .rear t noPE

private theorem only0 {A : Type} (f g : Fin 0 → A) : f = g := funext fun i => i.elim0

private theorem zero_faces (a b : ℕ) :
    complex a b 0 = unions (push (front0 b) (signedFlags a)) (push (rear0 a) (signedFlags b)) := by
  classical
  have ff (s t : Lab a) : adjacent (front0 b s) (front0 b t) = true ↔ incl s t = true ∨ incl t s = true := by
    simp [adjacent,front0,precedes,incl,noPE]
  have rr (s t : Lab b) : adjacent (rear0 a s) (rear0 a t) = true ↔ incl s t = true ∨ incl t s = true := by
    simp [adjacent,rear0,precedes,incl,noPE,or_comm]
  have fr (s : Lab a) (t : Lab b) : adjacent (front0 b s) (rear0 a t) = true ∧ adjacent (rear0 a t) (front0 b s) = true := by
    simp [adjacent,front0,rear0,precedes,disj,noPE]
  have memL (x : Label a b 0) : x ∈ labels a b 0 ↔ live x := by simp [labels]
  ext S
  rw [complex,mem_flag,mem_unions]
  constructor
  · rintro ⟨vs,edges⟩
    let A := Finset.univ.filter (fun s => front0 b s ∈ S)
    let B := Finset.univ.filter (fun t => rear0 a t ∈ S)
    have ma (s) : s ∈ A ↔ front0 b s ∈ S := by simp [A]
    have mb (t) : t ∈ B ↔ rear0 a t ∈ S := by simp [B]
    have hA : A ∈ signedFlags a := by
      apply mem_signedFlags.mpr
      refine ⟨fun s hs => (memL _).mp (vs ((ma _).mp hs)),?_⟩
      intro s hs t ht
      by_cases eq : front0 b s = front0 b t
      · have := (Label.front.inj eq).1; subst t; simp [incl]
      · exact (ff s t).mp (edges _ ((ma _).mp hs) _ ((ma _).mp ht) eq)
    have hB : B ∈ signedFlags b := by
      apply mem_signedFlags.mpr
      refine ⟨fun t ht => (memL _).mp (vs ((mb _).mp ht)),?_⟩
      intro s hs t ht
      by_cases eq : rear0 a s = rear0 a t
      · have := (Label.rear.inj eq).1; subst t; simp [incl]
      · exact (rr s t).mp (edges _ ((mb _).mp hs) _ ((mb _).mp ht) eq)
    refine ⟨_,Finset.mem_image.mpr ⟨A,hA,rfl⟩,_,Finset.mem_image.mpr ⟨B,hB,rfl⟩,?_⟩
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hx; exact (ma _).mp hs
      · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hx; exact (mb _).mp hs
    · intro hx
      cases x with
      | cap I =>
        obtain ⟨i,_⟩ := (memL _).mp (vs hx)
        exact i.elim0
      | front s u => cases only0 u noPE; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ((ma _).mpr hx))
      | rear t v => cases only0 v noPE; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ((mb _).mpr hx))
  · rintro ⟨X,hX,Y,hY,rfl⟩
    obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨B,hb,rfl⟩ := Finset.mem_image.mp hY
    obtain ⟨oa,ca⟩ := mem_signedFlags.mp ha
    obtain ⟨ob,cb⟩ := mem_signedFlags.mp hb
    constructor
    · intro x hx
      apply (memL _).mpr
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hx; exact oa s hs
      · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx; exact ob t ht
    · intro x hx y hy _
      rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
      all_goals obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hx
      all_goals obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
      · exact (ff s t).mpr (ca s hs t ht)
      · exact (fr s t).1
      · exact (fr t s).2
      · exact (rr s t).mpr (cb s hs t ht)

theorem zero_build (a b : ℕ) : Assembly (complex a b 0) ((a+1)/2 + (b+1)/2) := by
  classical
  rw [zero_faces]
  let U := Finset.univ.image (front0 (a := a) b)
  refine join_build ?_ ?_ U ?_ ?_
  · exact (signedFlags_build a).push (front0 b) Finset.univ
      (fun _ _ _ _ e => (Label.front.inj e).1) (by simp)
  · exact (signedFlags_build b).push (rear0 a) Finset.univ
      (fun _ _ _ _ e => (Label.rear.inj e).1) (by simp)
  · intro F hF
    obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp hF
    exact Finset.image_subset_image (Finset.subset_univ _)
  · intro F hF
    obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp hF
    apply Finset.disjoint_left.mpr
    intro x hx hu
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨t,_,e⟩ := Finset.mem_image.mp hu
    cases e

end Base

namespace Base

/-- Attach a vertex whose earlier neighbors form one complete face. -/
private theorem simplicial_step {V : Type} [DecidableEq V] (P N : Finset V) (v : V) (r : V → V → Bool)
    (fresh : v ∉ P) (sub : N ⊆ P) (symm : ∀ x y, r x y = r y x)
    (nb : ∀ y ∈ P, (r v y = true ↔ y ∈ N))
    (clique : ∀ x ∈ N, ∀ y ∈ N, x ≠ y → r x y = true) :
    flag (insert v P) r = flag P r ∪ (insert v N).powerset ∧
      flag P r ∩ (insert v N).powerset = N.powerset := by
  classical
  constructor
  · ext C
    rw [mem_flag,Finset.mem_union,mem_flag,Finset.mem_powerset]
    constructor
    · rintro ⟨s,edges⟩
      by_cases hv : v ∈ C
      · right
        intro x hx
        rcases Finset.mem_insert.mp (s hx) with e | h
        · exact Finset.mem_insert.mpr (Or.inl e)
        · exact Finset.mem_insert_of_mem ((nb x h).mp (edges v hv x hx (fun e => fresh (e ▸ h))))
      · exact Or.inl ⟨fun x hx => (Finset.mem_insert.mp (s hx)).resolve_left (fun e => hv (e ▸ hx)),edges⟩
    · rintro (⟨s,edges⟩ | s)
      · exact ⟨s.trans (Finset.subset_insert ..),edges⟩
      · refine ⟨s.trans (Finset.insert_subset_insert v sub),?_⟩
        intro x hx y hy ne
        rcases Finset.mem_insert.mp (s hx) with rfl | xx <;> rcases Finset.mem_insert.mp (s hy) with rfl | yy
        · exact (ne rfl).elim
        · exact (nb _ (sub yy)).mpr yy
        · rw [symm]; exact (nb _ (sub xx)).mpr xx
        · exact clique _ xx _ yy ne
  · ext C
    simp only [Finset.mem_inter,mem_flag,Finset.mem_powerset]
    constructor
    · rintro ⟨⟨s,_⟩,t⟩ x hx
      exact (Finset.mem_insert.mp (t hx)).resolve_left (fun eq => fresh (eq ▸ s hx))
    · intro hs
      exact ⟨⟨hs.trans sub,fun x hx y hy => clique x (hs hx) y (hs hy)⟩,hs.trans (Finset.subset_insert ..)⟩

private theorem build_over_simplex {V : Type} [DecidableEq V] (P E : Finset V) (r : V → V → Bool) (key : V → ℤ)
    (symm : ∀ x y, r x y = r y x) (apart : Disjoint P E) (non : E.Nonempty)
    (old : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → r x y = true)
    (links : ∀ x ∈ E, ∃ N : Finset V, N.card = P.card ∧ N ⊆ P ∪ E.filter (fun y => key y < key x) ∧
      (∀ y ∈ P ∪ E, y ≠ x → (y ∈ P ∨ key y ≤ key x) → (r x y = true ↔ y ∈ N)) ∧
      ∀ v ∈ N, ∀ w ∈ N, v ≠ w → r v w = true) :
    Assembly (flag (P ∪ E) r) (P.card+1) := by
  classical
  suffices go : ∀ S ⊆ E, S.Nonempty → (∀ x ∈ S, ∀ y ∈ E, key y < key x → y ∈ S) →
      Assembly (flag (P ∪ S) r) (P.card+1) from go E Finset.Subset.rfl non (fun _ _ _ h _ => h)
  intro S
  induction S using Finset.strongInductionOn
  case _ S ih =>
    intro sub sn init
    obtain ⟨v,hv,top⟩ := S.exists_max_image key sn
    obtain ⟨N,card,before,neighbors,clique⟩ := links v (sub hv)
    let A := P ∪ S.erase v
    have vp : v ∉ P := fun hn => Finset.disjoint_left.mp apart hn (sub hv)
    have fresh : v ∉ A := by simp [A,vp]
    have oldSub : N ⊆ A := by
      intro y hy
      rcases Finset.mem_union.mp (before hy) with h | h
      · exact Finset.mem_union_left _ h
      · obtain ⟨hey,lt⟩ := Finset.mem_filter.mp h
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun e => lt.ne (congrArg key e),init v hv y hey lt⟩)
    have eq : P ∪ S = insert v A := by
      ext y; simp only [A,Finset.mem_insert,Finset.mem_union,Finset.mem_erase]; grind
    have nb (y) (hy : y ∈ A) : r v y = true ↔ y ∈ N := by
      have ne : y ≠ v := fun e => fresh (e ▸ hy)
      rcases Finset.mem_union.mp hy with yp | yy
      · exact neighbors y (Finset.mem_union_left _ yp) ne (Or.inl yp)
      · have ys := Finset.mem_of_mem_erase yy
        exact neighbors y (Finset.mem_union_right _ (sub ys)) ne (Or.inr (top _ ys))
    obtain ⟨join,meet⟩ := simplicial_step A N v r fresh oldSub symm nb clique
    have vn : v ∉ N := fun hvN => fresh (oldSub hvN)
    have next := Assembly.simplex (insert v N)
    rw [Finset.card_insert_of_notMem vn,card] at next
    rw [eq,join]
    rcases (S.erase v).eq_empty_or_nonempty with empty | earlier
    · have ae : A = P := by simp [A,empty]
      have np : N = P := Finset.eq_of_subset_of_card_le (ae ▸ oldSub) card.ge
      have subcone : flag A r ⊆ (insert v N).powerset := fun C h => Finset.mem_powerset.mpr
        ((mem_flag.mp h).1.trans (by rw [ae,np]; exact Finset.subset_insert ..))
      rwa [Finset.union_eq_right.mpr subcone]
    · have prev := ih (S.erase v) (Finset.erase_ssubset hv) ((Finset.erase_subset ..).trans sub) earlier (by
        intro x hx y hy lt
        have xs := Finset.mem_of_mem_erase hx
        refine Finset.mem_erase.mpr ⟨?_,init x xs y hy lt⟩
        intro e; subst y; exact lt.not_ge (top x xs))
      apply Assembly.glue prev next
      · rw [meet]; exact Assembly.simplex N
      · omega

end Base

namespace Base

def supp {k : ℕ} {X : Type} (f : Fin k → Option X) : Finset (Fin k) :=
  Finset.univ.filter (fun i => (f i).isSome)

private theorem size_le {k : ℕ} {X : Type} (u : Fin k → Option X) : (supp u).card ≤ k := by
  simpa using Finset.card_le_univ (supp u)

private theorem size_mono {k : ℕ} {X : Type} {f h : Fin k → Option X}
    (le : ∀ i, f i = none ∨ f i = h i) :
    (supp f).card ≤ (supp h).card ∧ ((supp f).card = (supp h).card → f = h) := by
  classical
  have sub : supp f ⊆ supp h := by
    intro i hi
    have n := Option.isSome_iff_ne_none.mp (Finset.mem_filter.mp hi).2
    have eq := (le i).resolve_left n
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq ▸ (Finset.mem_filter.mp hi).2⟩
  refine ⟨Finset.card_le_card sub,fun eq => ?_⟩
  have same := Finset.eq_of_subset_of_card_le sub eq.ge
  funext i
  rcases le i with z | done
  · by_contra bad
    have hn : h i ≠ none := fun q => bad (z.trans q.symm)
    have mem : i ∈ supp h := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Option.isSome_iff_ne_none.mpr hn⟩
    rw [← same] at mem
    exact Option.isSome_iff_ne_none.mp (Finset.mem_filter.mp mem).2 z
  · exact done

def kind {a b c} : Label a b c → Fin 3
  | .cap _ => 0
  | .front .. => 1
  | .rear .. => 2

private def height {a b c} : Label a b c → ℤ
  | .cap I => (supp I).card
  | .front s u => (c : ℤ) + 1 + (supp s).card + (supp u).card
  | .rear t v => (2 : ℤ)*c + a + 2 + b + c - (supp t).card - (supp v).card

private theorem height_order {a b c} {x y : Label a b c} (rel : precedes x y = true) :
    height x ≤ height y ∧ (height x = height y → x = y) ∧ kind x ≤ kind y := by
  cases x with
  | cap I =>
    cases y with
    | cap J =>
      obtain ⟨le,eq⟩ := size_mono (of_decide_eq_true rel : ∀ i, I i = none ∨ I i = J i)
      exact ⟨by simpa [height] using le,fun h => congrArg _ (eq (by simpa [height] using h)),by simp only [kind] <;> decide⟩
    | front s u =>
      have := size_le I
      simp only [height]
      exact ⟨by omega,by omega,by simp only [kind] <;> decide⟩
    | rear t v =>
      have := size_le I; have := size_le t; have := size_le v
      simp only [height]
      exact ⟨by omega,by omega,by simp only [kind] <;> decide⟩
  | front s u =>
    cases y with
    | cap => cases rel
    | front t v =>
      obtain ⟨ss,uu⟩ := Bool.and_eq_true_iff.mp rel
      obtain ⟨sl,sr⟩ := size_mono (of_decide_eq_true ss : ∀ i, s i = none ∨ s i = t i)
      obtain ⟨ul,ur⟩ := size_mono (of_decide_eq_true uu : ∀ i, u i = none ∨ u i = v i)
      simp only [height]
      exact ⟨by omega,fun eq => congrArg₂ Label.front (sr (by omega)) (ur (by omega)),by simp only [kind] <;> decide⟩
    | rear t v =>
      have := size_le s; have := size_le u; have := size_le t; have := size_le v
      simp only [height]
      exact ⟨by omega,by omega,by simp only [kind] <;> decide⟩
  | rear s u =>
    cases y with
    | cap => cases rel
    | front => cases rel
    | rear t v =>
      obtain ⟨ss,uu⟩ := Bool.and_eq_true_iff.mp rel
      obtain ⟨sl,sr⟩ := size_mono (of_decide_eq_true ss : ∀ i, t i = none ∨ t i = s i)
      obtain ⟨ul,ur⟩ := size_mono (of_decide_eq_true uu : ∀ i, v i = none ∨ v i = u i)
      simp only [height]
      exact ⟨by omega,fun eq => congrArg₂ Label.rear (sr (by omega)).symm (ur (by omega)).symm,by simp only [kind] <;> decide⟩

private theorem pre_refl {a b c} (x : Label a b c) : precedes x x = true := by
  cases x <;> simp [precedes,incl,L40VVQ.inclI]

private def emptyCap (a b c : ℕ) : Label a b c := .cap (fun _ => none)

private theorem empty_le {a b c} (x : Label a b c) : precedes (emptyCap a b c) x = true := by
  cases x <;> simp [precedes,emptyCap,L40VVQ.inclI,L40VVQ.orientIn,L40VVQ.avoids]

private theorem in_chain {a b c} {S : Finset (Label a b c)} (hs : S ∈ complex a b c)
    {x y : Label a b c} (hx : x ∈ insert (emptyCap a b c) S) (hy : y ∈ insert (emptyCap a b c) S) :
    (precedes x y = true ↔ height x ≤ height y) ∧ (height x = height y → x = y) := by
  have comp : precedes x y = true ∨ precedes y x = true := by
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact Or.inl (empty_le _)
    rcases Finset.mem_insert.mp hy with rfl | h'
    · exact Or.inr (empty_le _)
    by_cases e : x = y
    · exact Or.inl (e ▸ pre_refl _)
    · exact either_true.mp ((mem_flag.mp hs).2 _ h _ h' e)
  rcases comp with xy | yx
  · exact ⟨iff_of_true xy (height_order xy).1,(height_order xy).2.1⟩
  · obtain ⟨le,eq,_⟩ := height_order yx
    refine ⟨⟨fun h => (height_order h).1,fun rev => ?_⟩,fun e => (eq e.symm).symm⟩
    exact eq (le_antisymm le rev) ▸ pre_refl _

/-- One PE coordinate of a cap, front cut, or rear cut. -/
private inductive Head
  | cap (i : Option (Bool × Bool))
  | front (o : Option Bool)
  | rear (h : Option Bool)
  deriving DecidableEq, Fintype

def Head.tag : Head → Fin 3
  | .cap _ => 0
  | .front _ => 1
  | .rear _ => 2

def Head.coord : Head → WE
  | .cap i => itemCoord i
  | .front o => fe o
  | .rear h => te h

def Head.marked : Head → Bool
  | .cap i => i.isSome
  | .front o => o.isSome
  | .rear h => h.isSome

def Head.item : Head → Bool × Bool
  | .cap i => i.getD (false,false)
  | .front o => (o.getD false,false)
  | .rear h => (false,h.getD false)

def cell (k : Fin 3) (q : Option (Bool × Bool)) : Head :=
  if k = 0 then .cap q else if k = 1 then .front (q.map Prod.fst) else .rear (q.map Prod.snd)

private def cutHead {a b c} : Label a b (c+1) → Head
  | .cap I => .cap (I 0)
  | .front _ u => .front (u 0)
  | .rear _ v => .rear (v 0)

private def tailLabel {a b c} : Label a b (c+1) → Label a b c
  | .cap I => .cap (fun j => I j.succ)
  | .front s u => .front s (fun j => u j.succ)
  | .rear t v => .rear t (fun j => v j.succ)

def extend {a b c} (q : Option (Bool × Bool)) : Label a b c → Label a b (c+1)
  | .cap I => .cap (Fin.cases q I)
  | .front s u => .front s (Fin.cases (q.map Prod.fst) u)
  | .rear s u => .rear s (Fin.cases (q.map Prod.snd) u)

private theorem head_tag {a b c} (x : Label a b (c+1)) : (cutHead x).tag = kind (tailLabel x) := by cases x <;> rfl

private theorem tail_extend {a b c} (q) (x : Label a b c) : tailLabel (extend q x) = x := by
  cases x <;> rfl

private theorem head_extend {a b c} (q) (x : Label a b c) : cutHead (extend q x) = cell (kind x) q := by
  cases x <;> rfl

private theorem head_ext {a b c} {x y : Label a b (c+1)}
    (t : tailLabel x = tailLabel y) (h : cutHead x = cutHead y) : x = y := by
  have inj {Z : Type} (f g : Fin (c+1) → Z) (h₀ : f 0 = g 0) (hs : (fun i : Fin c => f i.succ) = fun i => g i.succ) :
      f = g := funext (Fin.cases h₀ (congrFun hs))
  cases x with
  | cap I =>
    cases y with
    | cap J => exact congrArg Label.cap (inj _ _ (Head.cap.inj h) (Label.cap.inj t))
    | front => cases t
    | rear => cases t
  | front s u =>
    cases y with
    | cap => cases t
    | rear => cases t
    | front s' v => exact congrArg₂ Label.front (Label.front.inj t).1 (inj _ _ (Head.front.inj h) (Label.front.inj t).2)
  | rear s u =>
    cases y with
    | cap => cases t
    | front => cases t
    | rear s' v => exact congrArg₂ Label.rear (Label.rear.inj t).1 (inj _ _ (Head.rear.inj h) (Label.rear.inj t).2)

private theorem head_order {a b c} (x y : Label a b (c+1)) :
    precedes x y = true ↔ precedes (tailLabel x) (tailLabel y) = true ∧
      (cutHead x).coord.le (cutHead y).coord = true := by
  have ci : ∀ i j, (itemCoord i).le (itemCoord j) = true ↔ i = none ∨ i = j := by decide
  have cf : ∀ i j, (itemCoord i).le (fe j) = true ↔ i = none ∨ j = i.map Prod.fst := by decide
  have ct : ∀ i j, (itemCoord i).le (te j) = true ↔ i = none ∨ j = none := by decide
  have ft : ∀ i j, (fe i).le (te j) = true ↔ i = none ∨ j = none := by decide
  cases x <;> cases y <;> simp only [precedes,tailLabel,cutHead,Head.coord,
    incl,L40VVQ.inclI,L40VVQ.orientIn,L40VVQ.avoids,disj,Bool.and_eq_true,decide_eq_true_eq,
    ci,cf,ct,ft,fe_le,te_le,Bool.false_eq_true,false_and]
  all_goals try rw [Fin.forall_fin_succ (n := c)]
  all_goals tauto

end Base

namespace Base

def ix (a b : ℤ) : Fin 3 := if a < b then 0 else if a = b then 1 else 2

private theorem ix_le (a b : ℤ) : ix a b ≤ 1 ↔ a ≤ b := by unfold ix; split_ifs <;> omega
private theorem ix_ge (a b : ℤ) : 1 ≤ ix a b ↔ b ≤ a := by unfold ix; split_ifs <;> omega
private theorem ix_eq (a b : ℤ) : ix a b = 1 ↔ a = b := by unfold ix; split_ifs <;> omega

private def coherent (i j d : Fin 3) : Prop := (d ≤ 1 → i ≤ j) ∧ (1 ≤ d → j ≤ i)
private def meetHead (x y : Head) (d : Fin 3) : Prop :=
  (d ≤ 1 ∧ x.coord.le y.coord = true) ∨ (1 ≤ d ∧ y.coord.le x.coord = true)

private def chooseMark (h : Head) (k d : Fin 3) : Option (Bool × Bool) :=
  if (h.tag = 2 ∧ k = 2 ∧ d = 2) ∨ (h.tag ≠ 2 ∧ k ≠ 2 ∧ d = 0) then some h.item else none

private theorem cell_tag : ∀ k q, (cell k q).tag = k := by decide
private theorem cell_active : ∀ k q, (cell k q).marked = q.isSome := by decide
private theorem unmarked_head : ∀ h : Head, h.marked = false → cell h.tag none = h := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem cell_neighbors : ∀ (h y : Head) (d : Fin 3), h.marked = true →
    coherent h.tag y.tag d → (d = 1 → h ≠ y) →
    (y.marked = true → (h.tag = 2 ↔ y.tag = 2) → (if h.tag = 2 then 1 ≤ d else d ≤ 1)) →
    (meetHead h y d ↔ y = cell y.tag (chooseMark h y.tag d)) := by
  unfold coherent meetHead
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem cell_chain : ∀ (h : Head) (j k d e : Fin 3), j ≤ k → e ≤ d →
    coherent h.tag j d → coherent h.tag k e →
    (cell j (chooseMark h j d)).coord.le (cell k (chooseMark h k e)).coord = true := by
  unfold coherent
  decide

def priority {a b c} (x : Label a b c) : ℤ :=
  if kind x = 2 then height x else -height x

private theorem choose_earlier {a b c} (h : Head) (x y : Label a b c) (tag : h.tag = kind x)
    (hs : (chooseMark h (kind y) (ix (height x) (height y))).isSome = true) :
    priority y < priority x := by
  unfold chooseMark at hs
  split at hs
  next picked =>
    unfold priority
    rcases picked with ⟨a,b,d⟩ | ⟨a,b,d⟩
    · rw [← tag,if_pos a,if_pos b]
      unfold ix at d; split_ifs at d <;> omega
    · rw [← tag,if_neg a,if_neg b]
      unfold ix at d; split_ifs at d <;> omega
  next => contradiction

def representative {a b c} (v : Label a b (c+1)) (y : Label a b c) : Label a b (c+1) :=
  extend (chooseMark (cutHead v) (kind y) (ix (height (tailLabel v)) (height y))) y

private theorem rep_tail {a b c} (v : Label a b (c+1)) (y) : tailLabel (representative v y) = y :=
  tail_extend ..

private theorem rep_head {a b c} (v : Label a b (c+1)) (y) :
    cutHead (representative v y) = cell (kind y) (chooseMark (cutHead v) (kind y) (ix (height (tailLabel v)) (height y))) :=
  head_extend ..

private theorem grade_compatible {a b c} {S : Finset (Label a b c)} (hs : S ∈ complex a b c)
    {x y : Label a b c} (hx : x ∈ insert (emptyCap a b c) S) (hy : y ∈ insert (emptyCap a b c) S) :
    coherent (kind x) (kind y) (ix (height x) (height y)) :=
  ⟨fun h => (height_order ((in_chain hs hx hy).1.mpr ((ix_le ..).mp h))).2.2,
   fun h => (height_order ((in_chain hs hy hx).1.mpr ((ix_ge ..).mp h))).2.2⟩

private theorem head_edge {a b c} {S : Finset (Label a b c)} (hs : S ∈ complex a b c)
    {x y : Label a b (c+1)} (hx : tailLabel x ∈ insert (emptyCap a b c) S)
    (hy : tailLabel y ∈ insert (emptyCap a b c) S) :
    adjacent x y = true ↔ meetHead (cutHead x) (cutHead y) (ix (height (tailLabel x)) (height (tailLabel y))) := by
  simp only [adjacent,Bool.or_eq_true,head_order,(in_chain hs hx hy).1,(in_chain hs hy hx).1,meetHead,ix_le,ix_ge]

private theorem neighbor_chart {a b c} {S : Finset (Label a b c)} (hs : S ∈ complex a b c)
    {x y : Label a b (c+1)} (hx : tailLabel x ∈ insert (emptyCap a b c) S)
    (hy : tailLabel y ∈ insert (emptyCap a b c) S) (mx : (cutHead x).marked = true) (ne : y ≠ x)
    (before : (cutHead y).marked = true → priority (tailLabel y) ≤ priority (tailLabel x)) :
    adjacent x y = true ↔ y = representative x (tailLabel y) := by
  let d := ix (height (tailLabel x)) (height (tailLabel y))
  have coh := grade_compatible hs hx hy
  rw [← head_tag x,← head_tag y] at coh
  have dif (e : d = 1) (hh : cutHead x = cutHead y) : False :=
    ne (head_ext ((in_chain hs hx hy).2 ((ix_eq ..).mp e)) hh).symm
  have pr (my : (cutHead y).marked = true) (side : (cutHead x).tag = 2 ↔ (cutHead y).tag = 2) :
      if (cutHead x).tag = 2 then 1 ≤ d else d ≤ 1 := by
    have le := before my
    unfold priority at le
    rw [← head_tag x,← head_tag y] at le
    by_cases a : (cutHead x).tag = 2
    · rw [if_pos a]
      exact (ix_ge ..).mpr (by simpa only [if_pos a,if_pos (side.mp a)] using le)
    · rw [if_neg a]
      exact (ix_le ..).mpr (by simpa only [if_neg a,if_neg (fun z => a (side.mpr z)),neg_le_neg_iff] using le)
  rw [head_edge hs hx hy,cell_neighbors _ _ _ mx coh dif pr]
  rw [head_tag y]
  constructor
  · intro eq; exact head_ext (rep_tail x _).symm (eq.trans (rep_head x _).symm)
  · intro eq
    exact (congrArg cutHead eq).trans (rep_head x _)

private theorem rep_clique {a b c} {S : Finset (Label a b c)} (hs : S ∈ complex a b c)
    {v : Label a b (c+1)} (hv : tailLabel v ∈ insert (emptyCap a b c) S)
    {x y : Label a b c} (hx : x ∈ S) (hy : y ∈ S) : adjacent (representative v x) (representative v y) = true := by
  have ordered {i j} (hi : i ∈ S) (hj : j ∈ S) (le : height i ≤ height j) :
      precedes (representative v i) (representative v j) = true := by
    have ki : i ∈ insert (emptyCap a b c) S := Finset.mem_insert_of_mem hi
    have kj : j ∈ insert (emptyCap a b c) S := Finset.mem_insert_of_mem hj
    have ij := (in_chain hs ki kj).1.mpr le
    rw [head_order,rep_tail,rep_tail,rep_head,rep_head]
    refine ⟨ij,cell_chain _ _ _ _ _ (height_order ij).2.2 ?_ ?_ ?_⟩
    · unfold ix; split_ifs <;> omega
    · rw [head_tag]; exact grade_compatible hs hv ki
    · rw [head_tag]; exact grade_compatible hs hv kj
  exact either_true.mpr ((le_total (height x) (height y)).imp (ordered hx hy) (ordered hy hx))

end Base

namespace Base

private theorem empty_dead {a b c} : ¬live (emptyCap a b c) := by simp [live,emptyCap]

private theorem live_drop {a b c} (x : Label a b (c+1)) :
    live x ↔ live (tailLabel x) ∨ (tailLabel x = emptyCap a b c ∧ (cutHead x).marked = true) := by
  cases x with
  | front s u => simp [live,tailLabel,emptyCap]
  | rear t v => simp [live,tailLabel,emptyCap]
  | cap I =>
    simp only [live,tailLabel,emptyCap,cutHead,Head.marked,Label.cap.injEq,Option.isSome_iff_ne_none,Fin.exists_fin_succ]
    by_cases ex : ∃ i : Fin c, I i.succ ≠ none
    · simp [ex]
    · have z : (fun j : Fin c => I j.succ) = (fun _ => none) := funext fun j => Classical.not_not.mp (fun n => ex ⟨j,n⟩)
      simp [z,ex]

def projection {a b c} (C : Finset (Label a b (c+1))) :=
  (C.image tailLabel).erase (emptyCap a b c)

private theorem proj_mem {a b c} {C : Finset (Label a b (c+1))} {v : Label a b c} :
    v ∈ projection C ↔ v ≠ emptyCap a b c ∧ ∃ x ∈ C, tailLabel x = v := by
  simp [projection]

private theorem live_in_face {a b c} {S : Finset (Label a b c)} (hs : S ∈ complex a b c) {x} (hx : x ∈ S) : live x := by
  classical
  exact (Finset.mem_filter.mp ((mem_flag.mp hs).1 hx)).2

private theorem projected_face {a b c} {C : Finset (Label a b (c+1))} (hc : C ∈ complex a b (c+1)) :
    projection C ∈ complex a b c := by
  classical
  apply mem_flag.mpr
  constructor
  · intro v hv
    obtain ⟨ne,x,hx,rfl⟩ := proj_mem.mp hv
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    exact ((live_drop x).mp (live_in_face hc hx)).resolve_right (fun h => ne h.1)
  · intro v hv w hw ne
    obtain ⟨_,x,hx,rfl⟩ := proj_mem.mp hv
    obtain ⟨_,y,hy,rfl⟩ := proj_mem.mp hw
    have h := either_true.mp ((mem_flag.mp hc).2 x hx y hy (fun e => ne (congrArg tailLabel e)))
    exact either_true.mpr (h.imp (fun e => ((head_order x y).mp e).1) (fun e => ((head_order y x).mp e).1))

private noncomputable def fiberVerts {a b c} (S : Finset (Label a b c)) :=
  (labels a b (c+1)).filter (fun x => tailLabel x ∈ insert (emptyCap a b c) S)

private theorem mem_fiberVerts {a b c} {S : Finset (Label a b c)} {x} :
    x ∈ fiberVerts S ↔ live x ∧ tailLabel x ∈ insert (emptyCap a b c) S := by
  classical simp [fiberVerts,labels]

private theorem fiber_flag {a b c} (S : Finset (Label a b c)) :
    «over» (complex a b (c+1)) projection S.powerset = flag (fiberVerts S) adjacent := by
  classical
  ext C
  simp only [«over»,Finset.mem_filter,complex,mem_flag,Finset.mem_powerset]
  constructor
  · rintro ⟨⟨vs,adj⟩,sub⟩
    refine ⟨fun x hx => Finset.mem_filter.mpr ⟨vs hx,?_⟩,adj⟩
    by_cases e : tailLabel x = emptyCap a b c
    · exact Finset.mem_insert.mpr (Or.inl e)
    · exact Finset.mem_insert_of_mem (sub (proj_mem.mpr ⟨e,x,hx,rfl⟩))
  · rintro ⟨vs,adj⟩
    refine ⟨⟨fun x hx => (Finset.mem_filter.mp (vs hx)).1,adj⟩,?_⟩
    intro v hv
    obtain ⟨ne,x,hx,rfl⟩ := proj_mem.mp hv
    exact (Finset.mem_insert.mp (mem_fiberVerts.mp (vs hx)).2).resolve_left ne

private theorem nonnegative {a b c} (x : Label a b c) : 0 ≤ height x := by
  cases x with
  | cap => simp [height]
  | front => simp only [height]; omega
  | rear t v => have := size_le t; have := size_le v; simp only [height]; omega

private theorem fiber_build {a b c} (S : Finset (Label a b c)) (hs : S ∈ complex a b c) :
    Assembly (flag (fiberVerts S) adjacent) (S.card+1) := by
  classical
  let P := S.image (extend none)
  let E := (fiberVerts S).filter (fun x => (cutHead x).marked = true)
  let N (v : Label a b (c+1)) := S.image (representative v)
  have pcard : P.card = S.card := Finset.card_image_of_injective S
    (fun x y h => by simpa only [tail_extend] using congrArg tailLabel h)
  have mark (x : Label a b (c+1)) : x ∈ E ↔ x ∈ fiberVerts S ∧ (cutHead x).marked = true := Finset.mem_filter
  have clear (x : Label a b (c+1)) : x ∈ P ↔ x ∈ fiberVerts S ∧ (cutHead x).marked = false := by
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      refine ⟨mem_fiberVerts.mpr ⟨(live_drop _).mpr (Or.inl (by rw [tail_extend]; exact live_in_face hs hy)),?_⟩,?_⟩
      · rw [tail_extend]; exact Finset.mem_insert_of_mem hy
      · rw [head_extend,cell_active]; rfl
    · rintro ⟨hf,m⟩
      obtain ⟨lv,t⟩ := mem_fiberVerts.mp hf
      have lt := ((live_drop x).mp lv).resolve_right (fun h => by simp [m] at h)
      have ts := (Finset.mem_insert.mp t).resolve_left (fun e => empty_dead (e ▸ lt))
      refine Finset.mem_image.mpr ⟨tailLabel x,ts,head_ext (tail_extend ..) ?_⟩
      rw [head_extend,← head_tag,unmarked_head (cutHead x) m]
  have un : fiberVerts S = P ∪ E := by
    ext x
    rw [Finset.mem_union,mark,clear]
    cases h : (cutHead x).marked <;> simp [h]
  have sym (x y : Label a b (c+1)) : adjacent x y = adjacent y x := Bool.or_comm ..
  let prior (x : Label a b (c+1)) := priority (tailLabel x)
  rw [un,← pcard]
  apply build_over_simplex P E adjacent prior sym
  · apply Finset.disjoint_left.mpr
    intro x hp he
    -- Both memberships prescribe the value of the same mark.
    exact Bool.noConfusion (((clear x).mp hp).2.symm.trans ((mark x).mp he).2)
  · let v := extend (some (false,false)) (emptyCap a b c)
    have t : tailLabel v = emptyCap a b c := tail_extend ..
    have m : (cutHead v).marked = true := rfl
    exact ⟨v,(mark v).mpr ⟨mem_fiberVerts.mpr ⟨(live_drop v).mpr (Or.inr ⟨t,m⟩),t ▸ Finset.mem_insert_self ..⟩,m⟩⟩
  · intro x hx y hy ne
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    have ch := either_true.mp ((mem_flag.mp hs).2 i hi j hj (fun e => ne (congrArg _ e)))
    have f {u w : Label a b c} (h : precedes u w = true) : precedes (extend none u) (extend none w) = true := by
      rw [head_order,tail_extend,tail_extend,head_extend,head_extend]
      exact ⟨h,(by decide : ∀ i j : Fin 3, i ≤ j → (cell i none).coord.le (cell j none).coord = true) _ _ (height_order h).2.2⟩
    exact either_true.mpr (ch.imp f f)
  · intro x hx
    obtain ⟨hf,mx⟩ := (mark x).mp hx
    have tx := (mem_fiberVerts.mp hf).2
    refine ⟨N x,?_,?_,?_,?_⟩
    · rw [pcard]
      exact Finset.card_image_of_injective S (fun u v e => by simpa only [rep_tail] using congrArg tailLabel e)
    · intro z hz
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
      let q := chooseMark (cutHead x) (kind y) (ix (height (tailLabel x)) (height y))
      have rf : representative x y ∈ fiberVerts S := mem_fiberVerts.mpr
        ⟨(live_drop _).mpr (Or.inl (by rw [rep_tail]; exact live_in_face hs hy)),by rw [rep_tail]; exact Finset.mem_insert_of_mem hy⟩
      have mq : (cutHead (representative x y)).marked = q.isSome := by rw [rep_head,cell_active]
      cases e : q.isSome with
      | false => exact Finset.mem_union_left _ ((clear _).mpr ⟨rf,mq.trans e⟩)
      | true =>
        apply Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(mark _).mpr ⟨rf,mq.trans e⟩,?_⟩)
        change priority (tailLabel (representative x y)) < priority (tailLabel x)
        rw [rep_tail]
        exact choose_earlier _ _ _ (head_tag x) e
    · intro y hy ne earlier
      have yvalid : y ∈ fiberVerts S := by rwa [un]
      have ty := (mem_fiberVerts.mp yvalid).2
      have pr (my : (cutHead y).marked = true) : prior y ≤ prior x := by
        rcases earlier with h | h
        · have f := ((clear _).mp h).2; simp [my] at f
        · exact h
      rw [neighbor_chart hs tx ty mx ne pr]
      constructor
      · intro eq
        have liveY := (mem_fiberVerts.mp yvalid).1
        have ls : tailLabel y ∈ S := (Finset.mem_insert.mp ty).resolve_left (by
          intro sentinel
          have zero : height (emptyCap a b c) = 0 := by simp [height,emptyCap,supp]
          have choice : chooseMark (cutHead x) (kind (emptyCap a b c))
              (ix (height (tailLabel x)) (height (emptyCap a b c))) = none := by
            have nz : ix (height (tailLabel x)) (height (emptyCap a b c)) ≠ 0 := by
              have nn := nonnegative (tailLabel x)
              rw [zero]
              unfold ix
              split_ifs <;> omega
            change chooseMark (cutHead x) 0 _ = none
            simp [chooseMark,nz]
          have same : (cutHead y).marked = false := by
            have hh := congrArg cutHead eq
            rw [rep_head,sentinel,choice] at hh
            rw [hh,cell_active]; rfl
          rcases (live_drop y).mp liveY with old | m
          · exact empty_dead (sentinel ▸ old)
          · simp [same] at m)
        exact Finset.mem_image.mpr ⟨_,ls,eq.symm⟩
      · intro mem
        obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp mem
        rw [rep_tail]
    · intro v hv w hw _
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hw
      exact rep_clique hs tx hi hj

theorem base_build (a b c : ℕ) : Assembly (complex a b c) ((a+1)/2 + (b+1)/2 + c) := by
  induction c with
  | zero => exact zero_build a b
  | succ c ih =>
    have eq : «over» (complex a b (c+1)) projection (complex a b c) = complex a b (c+1) := by
      ext C
      exact Finset.mem_filter.trans (and_iff_left_of_imp projected_face)
    rw [← eq]
    apply assemble_fibres ih _ _ (·+1) (by omega)
    intro S hs
    rw [fiber_flag]
    exact fiber_build S hs

end Base

end VVQEAux

theorem unitProof_VVQE : L40VVE.VVQE := by
  apply VVQEAux.of_base
  intro p n e g row
  apply VVQEAux.Base.transfer row
  simpa only [Nat.cast_add] using (VVQEAux.Base.base_build p.length n.length e.length).cm_of_decEq
