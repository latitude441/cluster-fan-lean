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
public import Library.StepsL1l.M088

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace VVQCAux
open L40MS BASEMSAux VVQAux
open scoped BigOperators

variable {e t : List ℕ} {c M : ℕ}

private abbrev EvenPos (p : List ℕ) := ∀ x ∈ p, x % 2 = 0 ∧ 0 < x
abbrev N (e t : List ℕ) := L40VVNQ.rk [] [] e t
abbrev Vertex (e t : List ℕ) := L40VVQ.VVx 0 0 e.length (N e t + 1)

theorem pad (he : EvenPos e) : L40VVQ.IsVVRow [1,1] [1,1] e :=
  ⟨by simp, by simp, he, by decide, by decide, by decide, by decide⟩

private theorem no_cut (he : EvenPos e) (ht : EvenPos t) (x : L40MS.MVx 0 0 e.length) :
    L40VVNQ.isNVx [] [] e t (.N x) = false := by
  have re : N e t % 2 = 0 := by
    have a := (rowFacts (pad he)).se
    have b := (rowFacts (pad ht)).se
    simp only [N,L40VVNQ.rk,List.sum_nil,Nat.zero_add]
    omega
  cases x with
  | F s u =>
    have h := (rowFacts (pad he)).wev u
    have z : lsize [] s = 0 := by simp [lsize]
    simp only [L40VVNQ.isNVx,L40VVNQ.qv,levF,z,Nat.zero_add,Bool.and_eq_false_imp,Bool.and_eq_true,
      decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  | T s u =>
    have h := (rowFacts (pad he)).wev u
    have z : lsize [] s = 0 := by simp [lsize]
    change L40VVNQ.rk [] [] e t % 2 = 0 at re
    simp only [L40VVNQ.isNVx,L40VVNQ.qv,levT,z,Nat.zero_add,Bool.and_eq_false_imp,Bool.and_eq_true,
      decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  | D => rfl

theorem cap_valid (he : EvenPos e) (a : Fin (N e t+1)) (I : Item e.length) :
    L40VVNQ.isNVx [] [] e t (.C a I) = true ↔
    a.val % 2 = 0 ∧ L40VVQ.beta e a.val I ≤ N e t ∧ ∃ i, I i ≠ none := by
  have h := rowFacts (pad he)
  rw [cap_positive h]
  have ev := h.wev (ori I)
  rw [← weight] at ev
  have ab := a.isLt
  simp only [L40VVNQ.isNVx,L40VVNQ.qv,Bool.and_eq_true,decide_eq_true_eq]
  change ((_ ∧ _ ≤ N e t) ∧ _ ∧ _ ≤ N e t) ∧ _ ↔ _
  unfold L40VVQ.beta
  omega

private theorem model_flag (e t : List ℕ) :
    L40VVNQ.QVN [] [] e t = flag (L40VVNQ.nverts [] [] e t) (L40VVNQ.vadj [] [] e t) := by
  classical
  ext C
  simp [L40VVNQ.QVN,mem_flag]

namespace Fixed

open VVQAux.Inner

attribute [local instance 5] Classical.propDecidable
set_option maxHeartbeats 900000
variable {k : ℕ}

private def lineFits (k : ℕ) (m : Fin c → ℕ) (W : Finset (Fin c)) (x : Cap c M) : Prop :=
  x.supp.Nonempty ∧ x.supp ⊆ W ∧ finish m x ≤ mass m W + 1 + k

private noncomputable def lineVerts (k : ℕ) (m : Fin c → ℕ) (W : Finset (Fin c)) : Finset (Cap c M) :=
  Finset.univ.filter (lineFits k m W)

private noncomputable def lineBase (k : ℕ) (m : Fin c → ℕ) (W : Finset (Fin c)) : Finset (Cap c M) :=
  (lineVerts k m W).filter (fun x => x.start.val = 0)

private theorem mem_lineVerts {m : Fin c → ℕ} {W : Finset (Fin c)} {x : Cap c M} :
    x ∈ lineVerts k m W ↔ lineFits k m W x := by classical simp [lineVerts]

private theorem mem_lineBase {m : Fin c → ℕ} {W : Finset (Fin c)} {x : Cap c M} :
    x ∈ lineBase k m W ↔ lineFits k m W x ∧ x.start.val = 0 := by classical simp [lineBase,mem_lineVerts]

private theorem empty_cm {X : Type} [LinearOrder X] [Nonempty X] (r : X → X → Bool) :
    CMADMAux.CMdim (flag ∅ r) (-1) := by
  classical
  let m : Fin 1 → ℕ := fun _ => 1
  let W : Finset (Fin 1) := {0}
  have h := Inner.full_cm (M := 2) m (by simp [m]) W (by simp [W]) (by simp [mass,m,W])
  have nil : Inner.vertices (M := 2) m W = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨nz,ss,_⟩ := Inner.mem_vertices.mp hx
    have := Finset.card_lt_card ss
    have := Finset.card_pos.mpr nz
    simp only [W,Finset.card_singleton] at * <;> omega
  rw [nil] at h
  apply flag_chart (fun _ : Cap 1 2 => Classical.arbitrary X) (by simp) (by simp) (by simp)
    (show CMADMAux.CMdim (flag (∅ : Finset (Cap 1 2)) (adj m)) (-1) from by simpa [W] using h)

theorem base_cm (m : Fin c → ℕ) (W : Finset (Fin c)) (wn : W.Nonempty) :
    CMADMAux.CMdim (flag (lineBase (M := M) k m W) (adj m)) ((W.card : ℤ)-1) := by
  classical
  letI : DecidableEq (Finset (Fin c)) := (CMADMAux.enumOrder _).toDecidableEq
  let B := (CMADMAux.supportSelection W W.card le_rfl).carrier
  have memB {S} : S ∈ B ↔ S.Nonempty ∧ S ⊆ W := by
    rw [CMADMAux.mem_supportSelection]
    exact ⟨fun ⟨hn,sub,_⟩ => ⟨hn,sub⟩,fun ⟨hn,sub⟩ => ⟨hn,sub,Finset.card_le_card sub⟩⟩
  let cmp (s t : Finset (Fin c)) := decide (s ⊆ t ∨ t ⊆ s)
  have eq : flag B cmp = CMADMAux.orderComplex B := by
    ext C
    rw [mem_flag, CMADMAux.mem_orderComplex]
    simp only [cmp,decide_eq_true_eq]
    constructor
    · rintro ⟨sub,cl⟩
      refine ⟨sub, fun x hx y hy => ?_⟩
      by_cases e : x = y
      · subst y; exact Or.inl le_rfl
      · exact cl x hx y hy e
    · exact fun ⟨sub,cl⟩ => ⟨sub, fun x hx y hy _ => cl x hx y hy⟩
  have dimB := CMADMAux.CMdim_supportSelection W W.card le_rfl wn
  let f (s : Finset (Fin c)) : Cap c M := ⟨0,s⟩
  apply @flag_chart _ _ _ (CMADMAux.enumOrder _) _ _ B _ cmp f
  · intro x
    rw [mem_lineBase]
    constructor
    · rintro ⟨⟨hn,sub,_⟩,z⟩
      refine ⟨_,memB.mpr ⟨hn,sub⟩,?_⟩
      apply Cap.ext
      · exact Fin.ext z.symm
      · rfl
    · rintro ⟨s,hs,rfl⟩
      obtain ⟨hn,sub⟩ := memB.mp hs
      exact ⟨⟨hn,sub,by have h := mass_mono m sub; change 0 + mass m s + 1 ≤ mass m W + 1 + k; omega⟩,rfl⟩
  · exact fun _ _ _ _ h => congrArg Cap.supp h
  · intro s hs t ht ne
    have iff (x y : Finset (Fin c)) (hne : x ≠ y) : inside m (f x) (f y) ↔ x ⊆ y := by
      constructor
      · exact fun h => h.2.2.le
      · intro inc
        exact ⟨le_rfl,by simpa [f,finish] using mass_mono m inc,Finset.ssubset_iff_subset_ne.mpr ⟨inc,hne⟩⟩
    have no (x y : Finset (Fin c)) : ¬before m (f x) (f y) := by simp [before,f,finish]
    simpa [Inner.adj,cmp,no,iff s t ne,iff t s ne.symm]
  · rw [eq]
    have := Finset.card_pos.mpr wn
    convert dimB using 1 <;> omega

private theorem line_neighbors {m : Fin c → ℕ} (pos : ∀ i, 0 < m i) {W : Finset (Fin c)}
    {v x : Cap c M} (vn : v.start.val ≠ 0) :
    x ∈ neighbors (lineBase k m W ∪ (lineVerts k m W).filter (fun y => key m y < key m v)) (adj m) v ↔
      lineFits k m W x ∧ (inside m x v ∨ outer m x v) := by
  classical
  simp only [neighbors, Finset.mem_filter, Finset.mem_union, mem_lineBase, mem_lineVerts]
  rw [adj_symm m v x]
  simp only [and_self,Inner.adj,decide_eq_true_eq]
  have lt₁ := @inside_lt _ _ m pos x v
  have lt₂ := @inside_lt _ _ m pos v x
  have lt₃ := @before_lt _ _ m x v
  have lt₄ := @before_lt _ _ m v x
  have right : before m v x → x.start.val ≠ 0 := by
    rintro ⟨hl,_⟩
    unfold finish at hl
    omega
  unfold outer
  constructor
  · rintro ⟨sel,ne,adjacent⟩
    obtain ⟨valid,when⟩ : lineFits k m W x ∧ (x.start.val = 0 ∨ key m x < key m v) := by tauto
    exact ⟨valid,by rcases adjacent with h | h | h | h <;> first | tauto | grind⟩
  · rintro ⟨valid,h | h | ⟨zero,h⟩⟩
    · exact ⟨Or.inr ⟨valid,lt₁ h⟩,fun eq => (lt₁ h).ne (congrArg _ eq),Or.inl h⟩
    · exact ⟨Or.inr ⟨valid,lt₃ h⟩,fun eq => (lt₃ h).ne (congrArg _ eq),Or.inr (Or.inr (Or.inl h))⟩
    · exact ⟨Or.inl ⟨valid,zero⟩,fun eq => vn (eq ▸ zero),Or.inr (Or.inl h)⟩

private theorem line_inside {m : Fin c → ℕ} {W : Finset (Fin c)} {v : Cap c M}
    (vm : lineFits k m W v) (bound : mass m W + 1 + k ≤ M) {d : ℤ}
    (ih : CMADMAux.CMdim (flag (vertices (M := M) m v.supp) (adj m)) d) :
    CMADMAux.CMdim (flag ((lineVerts k m W).filter (fun x => decide (inside m x v))) (adj m)) d := by
  classical
  have val {x : Cap c M} (hm : fits m v.supp x) :
      (translate v.start.val x).start.val = v.start.val + x.start.val := by
    apply put_val
    have := vm.2.2
    have := hm.2.2
    unfold finish at *
    omega
  have endval {x : Cap c M} (hm : fits m v.supp x) :
      finish m (translate v.start.val x) = v.start.val + finish m x := by
    unfold finish
    rw [val hm]
    change _ + mass m x.supp + 1 = _
    omega
  apply flag_chart (translate v.start.val) _ _ _ ih
  · intro x
    simp only [Finset.mem_filter, mem_lineVerts, mem_vertices, decide_eq_true_eq]
    constructor
    · rintro ⟨xw,lo,hi,ss⟩
      let y : Cap c M := ⟨put M (x.start.val - v.start.val),x.supp⟩
      have low : v.start.val ≤ x.start.val := lo
      have yv : y.start.val = x.start.val - v.start.val := put_val (by have := x.start.isLt; omega)
      have insideY : fits m v.supp y := by
        refine ⟨xw.1,ss,?_⟩
        unfold finish at hi ⊢
        rw [yv]
        change _ + mass m x.supp + 1 ≤ _
        omega
      refine ⟨y,insideY,?_⟩
      have z := val insideY
      apply Cap.ext
      · apply Fin.ext
        rw [z,yv]; omega
      · rfl
    · rintro ⟨y,yv,rfl⟩
      have z := val yv
      have f := endval yv
      have b := yv.2.2
      have e := vm.2.2
      have le : finish m (translate v.start.val y) ≤ finish m v := by unfold finish at f b e ⊢; omega
      exact ⟨⟨yv.1,yv.2.1.le.trans vm.2.1,le.trans vm.2.2⟩,by change v.start.val ≤ _; omega,
        le,yv.2.1⟩
  · intro x hx y hy eq
    have := congrArg (fun z : Cap c M => z.start.val) eq
    simp only [val (mem_vertices.mp hx),val (mem_vertices.mp hy)] at this
    apply Cap.ext (Fin.ext (by omega))
    have same := congrArg (fun t : Cap c M => t.supp) eq
    exact same
  · intro x hx y hy _
    have inside_iff (u w : Cap c M) (hu : fits m v.supp u) (hw : fits m v.supp w) :
        inside m (translate v.start.val u) (translate v.start.val w) ↔ inside m u w := by
      change (_ ≤ _ ∧ _ ≤ _ ∧ u.supp ⊂ w.supp) ↔ _
      simp only [inside,Fin.le_def,val hu,val hw,endval hu,endval hw,Nat.add_le_add_iff_left]
    have before_iff (u w : Cap c M) (hu : fits m v.supp u) (hw : fits m v.supp w) :
        before m (translate v.start.val u) (translate v.start.val w) ↔ before m u w := by
      simp only [before,val hw,endval hu,Nat.add_le_add_iff_left]
      rfl
    have h₁ := mem_vertices.mp hx
    have h₂ := mem_vertices.mp hy
    simp only [Inner.adj,decide_eq_true_eq, inside_iff x y h₁ h₂,inside_iff y x h₂ h₁,
      before_iff x y h₁ h₂,before_iff y x h₂ h₁]

private noncomputable def lineCut (k : ℕ) (m : Fin c → ℕ) (W : Finset (Fin c)) (t : ℕ) :
    Finset (Cap c M) := by
  classical
  exact (lineVerts k m W).filter (fun x => x.start.val = 0 ∨ finish m x ≤ t)

private theorem mem_lineCut {m : Fin c → ℕ} {W : Finset (Fin c)} {x : Cap c M} {t : ℕ} :
    x ∈ lineCut k m W t ↔ lineFits k m W x ∧ (x.start.val = 0 ∨ finish m x ≤ t) := by
  classical simp [lineCut,mem_lineVerts]

private theorem lineCut_initial (m : Fin c → ℕ) (W : Finset (Fin c)) (t : ℕ) :
    Initial (lineBase (M := M) k m W) (lineVerts k m W) (key m) (lineCut k m W t) := by
  classical
  refine ⟨fun x hx => mem_lineCut.mpr ⟨(mem_lineBase.mp hx).1,Or.inl (mem_lineBase.mp hx).2⟩,
    fun x hx => Finset.mem_union_right _ (mem_lineVerts.mpr (mem_lineCut.mp hx).1),?_⟩
  intro x hx xb y hy lt
  obtain ⟨valid, z | endX⟩ := mem_lineCut.mp hx
  · exact (xb (mem_lineBase.mpr ⟨valid,z⟩)).elim
  · refine mem_lineCut.mpr ⟨mem_lineVerts.mp hy,Or.inr ?_⟩
    by_contra! bad
    exact lt.asymm (key_lt (Or.inl (by omega)))

private theorem line_inflate_edge {m : Fin c → ℕ} {v x y : Cap c M} {W : Finset (Fin c)}
    (vn : v.supp.Nonempty) (hx : x ∈ lineCut k m (W \ v.supp) v.start.val)
    (hy : y ∈ lineCut k m (W \ v.supp) v.start.val) :
    adj m (inflate m v x) (inflate m v y) = adj m x y := by
  classical
  obtain ⟨xv,stageX⟩ := mem_lineCut.mp hx
  obtain ⟨yv,stageY⟩ := mem_lineCut.mp hy
  have dx := (rem_sub xv.2.1).2
  have dy := (rem_sub yv.2.1).2
  have mixed (a b : Cap c M) (ea : finish m a ≤ v.start.val) (eb : v.start.val < finish m b)
      (zb : b.start.val = 0) (da : Disjoint a.supp v.supp) (db : Disjoint b.supp v.supp) :
      adj m a (inflate m v b) = adj m a b := by
    have ⟨su,fin⟩ := inflate_late eb db
    have starts : (inflate m v b).start = b.start := rfl
    have sep : a.start.val < finish m a := by unfold finish; omega
    have ne : a.supp ≠ b.supp := by
      intro eq
      unfold finish at ea eb
      rw [eq] at ea
      omega
    have cmp : (a.supp ⊂ (inflate m v b).supp) ↔ a.supp ⊂ b.supp := by
      rw [su,extend_strict da vn,Finset.ssubset_iff_subset_ne]
      simp [ne]
    simp only [Inner.adj,inside,before,starts,Fin.le_def,fin,cmp]
    congr 1
    have p : finish m a ≠ 0 := by omega
    grind
  by_cases earlyX : finish m x ≤ v.start.val <;> by_cases earlyY : finish m y ≤ v.start.val
  · rw [inflate_early earlyX,inflate_early earlyY]
  · rw [inflate_early earlyX]
    exact mixed x y earlyX (lt_of_not_ge earlyY) (stageY.resolve_right earlyY) dx dy
  · rw [adj_symm m (inflate m v x),adj_symm m x,inflate_early earlyY]
    exact mixed y x earlyY (lt_of_not_ge earlyX) (stageX.resolve_right earlyX) dy dx
  · have ⟨sx,fx⟩ := inflate_late (lt_of_not_ge earlyX) dx
    have ⟨sy,fy⟩ := inflate_late (lt_of_not_ge earlyY) dy
    have zx := stageX.resolve_right earlyX
    have zy := stageY.resolve_right earlyY
    have fx0 : 0 < finish m x := by unfold finish; omega
    have fy0 : 0 < finish m y := by unfold finish; omega
    have start (a : Cap c M) : (inflate m v a).start = a.start := rfl
    simp [Inner.adj,inside,before,start,Fin.le_def,sx,sy,fx,fy,zx,zy,union_strict dx dy,union_strict dy dx,
      Nat.ne_of_gt fx0,Nat.ne_of_gt fy0]

private theorem line_outer {m : Fin c → ℕ} {W : Finset (Fin c)} {v : Cap c M} (vm : lineFits k m W v)
    (vn : v.start.val ≠ 0) {d : ℤ}
    (ih : CMADMAux.CMdim (flag (lineCut (M := M) k m (W \ v.supp) v.start.val) (adj m)) d) :
    CMADMAux.CMdim (flag ((lineVerts k m W).filter (fun x => decide (outer m x v))) (adj m)) d := by
  classical
  have md := mass_diff m vm.2.1
  have bound : v.start.val ≤ mass m (W \ v.supp) + k := by
    have h := vm.2.2
    unfold finish at h
    omega
  have erase (z : Cap c M) (hz : z ∈ lineCut k m (W \ v.supp) v.start.val) :
      (inflate m v z).supp \ v.supp = z.supp := by
    have ds := (rem_sub (mem_lineCut.mp hz).1.2.1).2
    by_cases le : finish m z ≤ v.start.val
    · rw [inflate_early le,Finset.sdiff_eq_self_iff_disjoint.mpr ds]
    · rw [(inflate_late (lt_of_not_ge le) ds).1]
      ext i
      simp only [Finset.mem_sdiff,Finset.mem_union]
      have : i ∈ z.supp → i ∉ v.supp := fun h => Finset.disjoint_left.mp ds h
      tauto
  apply flag_chart (inflate m v) _ _ _ ih
  · intro x
    simp only [Finset.mem_filter,mem_lineVerts,decide_eq_true_eq]
    constructor
    · rintro ⟨xv,left | ⟨zero,container⟩⟩
      · have sub : x.supp ⊆ W \ v.supp := fun i hi =>
          Finset.mem_sdiff.mpr ⟨xv.2.1 hi, Finset.disjoint_left.mp left.2 hi⟩
        exact ⟨x,mem_lineCut.mpr ⟨⟨xv.1,sub,
          by have := left.1; omega⟩,Or.inr left.1⟩,inflate_early left.1⟩
      · let z : Cap c M := ⟨x.start,x.supp \ v.supp⟩
        have uz : z.supp ∪ v.supp = x.supp := Finset.sdiff_union_of_subset container.2.2.le
        have ms := mass_diff m container.2.2.le
        have fs : finish m z + mass m v.supp = finish m x := by
          change x.start.val + mass m (x.supp \ v.supp) + 1 + _ = _
          unfold finish
          omega
        have late : v.start.val < finish m z := by
          have le := container.2.1
          unfold finish at le fs
          change _ < z.start.val + mass m z.supp + 1
          omega
        have sub : z.supp ⊆ W \ v.supp := fun _ hi => Finset.mem_sdiff.mpr
          ⟨xv.2.1 (Finset.mem_sdiff.mp hi).1,(Finset.mem_sdiff.mp hi).2⟩
        have zn : z.supp.Nonempty := Finset.sdiff_nonempty.mpr (not_le_of_gt container.2.2)
        have fit : lineFits k m (W \ v.supp) z := ⟨zn,sub,
          by have := xv.2.2; omega⟩
        exact ⟨z,mem_lineCut.mpr ⟨fit,Or.inl zero⟩,Cap.ext rfl
          ((inflate_late late (rem_sub sub).2).1.trans uz)⟩
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨zv,st⟩ := mem_lineCut.mp hz
      have ⟨sub,ds⟩ := rem_sub zv.2.1
      by_cases le : finish m z ≤ v.start.val
      · rw [inflate_early le]
        exact ⟨⟨zv.1,zv.2.1.trans (Finset.sdiff_subset ..),by have := vm.2.2; unfold finish at this; omega⟩,
          Or.inl ⟨le,ds⟩⟩
      · obtain ⟨su,fin⟩ := inflate_late (lt_of_not_ge le) ds
        have sup : v.supp ⊂ (inflate m v z).supp := by
          rw [su]
          apply Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right,?_⟩
          obtain ⟨i,hi⟩ := zv.1
          exact fun eq => Finset.disjoint_left.mp ds hi (eq ▸ Finset.mem_union_left v.supp hi)
        refine ⟨⟨vm.1.mono sup.le, su ▸ Finset.union_subset sub vm.2.1,
          by have := zv.2.2; omega⟩,Or.inr ⟨st.resolve_right le,?_,?_,sup⟩⟩
        · change z.start.val ≤ v.start.val
          rw [st.resolve_right le]; omega
        · unfold finish at fin ⊢
          change _ ≤ (inflate m v z).start.val + mass m (inflate m v z).supp + 1
          unfold finish at le
          omega
  · intro x hx y hy eq
    apply Cap.ext
    · have same := congrArg (fun t : Cap c M => t.start) eq
      exact same
    · rw [← erase x hx,← erase y hy,eq]
  · exact fun x hx y hy _ => by rw [line_inflate_edge vm.1 hx hy]

theorem line_stages (m : Fin c → ℕ) (pos : ∀ i, 0 < m i) (W : Finset (Fin c))
    (bound : mass m W + 1 + k ≤ M) (S : Finset (Cap c M))
    (init : Initial (lineBase k m W) (lineVerts k m W) (key m) S) :
    CMADMAux.CMdim (flag S (adj m)) ((W.card : ℤ)-1) := by
  classical
  by_cases wn : W.Nonempty
  swap
  · have wz := Finset.not_nonempty_iff_eq_empty.mp wn
    have vz : lineVerts (M := M) k m W = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨nz,sub,_⟩ := mem_lineVerts.mp hx
      exact wn (nz.mono sub)
    have bz : lineBase (M := M) k m W = ∅ := by simp [lineBase,vz]
    have sz := init.2.1
    simp [bz,vz] at sz
    simpa [sz,wz] using empty_cm (X := Cap c M) (adj m)
  apply stage_induction (base_cm (k := k) m W wn) (fun _ _ _ _ _ eq => ties pos eq) _ S init
  intro v hv nonbase
  have vm := mem_lineVerts.mp hv
  have vn : v.start.val ≠ 0 := fun z => nonbase (mem_lineBase.mpr ⟨vm,z⟩)
  let L := (lineVerts k m W).filter (fun x => decide (inside m x v))
  let R := (lineVerts k m W).filter (fun x => decide (outer m x v))
  have eq : neighbors (lineBase k m W ∪ (lineVerts k m W).filter (fun y => key m y < key m v)) (adj m) v
      = L ∪ R := by
    ext x
    rw [line_neighbors pos vn]
    simp only [L,R,Finset.mem_union,Finset.mem_filter,mem_lineVerts,decide_eq_true_eq]
    tauto
  have dis : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro x hl hr
    have lo := of_decide_eq_true (Finset.mem_filter.mp hl).2
    have hi := of_decide_eq_true (Finset.mem_filter.mp hr).2
    have a := inside_lt pos lo
    rcases hi with bef | ⟨_,contains⟩
    · have left := bef.1
      have right := lo.1
      change v.start.val ≤ x.start.val at right
      unfold finish at left
      omega
    · exact a.asymm (inside_lt pos contains)
  have cross : ∀ x ∈ L, ∀ y ∈ R, adj m x y = true ∧ adj m y x = true := by
    intro x hx y hy
    exact inside_outer_cross (of_decide_eq_true (Finset.mem_filter.mp hx).2)
      (of_decide_eq_true (Finset.mem_filter.mp hy).2)
  have md := mass_diff m vm.2.1
  have small := Inner.full_cm (M := M) m pos v.supp vm.1 (by omega)
  have rest := line_stages m pos (W \ v.supp) (by omega) (lineCut k m (W \ v.supp) v.start.val)
    (lineCut_initial ..)
  have split := flag_split dis cross (line_inside vm bound small) (line_outer vm vn rest)
  have cd := Finset.card_sdiff_add_card_eq_card vm.2.1
  rw [eq]
  convert split using 1 <;> omega
termination_by W.card
decreasing_by
  have := Finset.card_sdiff_add_card_eq_card vm.2.1
  have := Finset.card_pos.mpr vm.1
  omega

end Fixed

private abbrev Colour := Bool × Bool
abbrev Palette (c : ℕ) := Fin c → Finset Colour

def allowed (P : Palette c) (J : Item c) :=
  ∀ i u, J i = some u → u ∈ P i

noncomputable def active (P : Palette c) : Finset (Fin c) := by
  classical exact Finset.univ.filter (fun i => (P i).Nonempty)

theorem mem_active {P : Palette c} {i : Fin c} : i ∈ active P ↔ (P i).Nonempty := by
  classical simp [active]

def items {e t : List ℕ} : Vertex e t → Item e.length
  | .C _ J => J
  | .N _ => fun _ => none

noncomputable def chosen (e t : List ℕ) (P : Palette e.length) : Finset (Vertex e t) := by
  classical exact (L40VVNQ.nverts [] [] e t).filter (fun x => allowed P (items x))

noncomputable def coloured (e t : List ℕ) (P : Palette e.length) :=
  flag (chosen e t P) (L40VVNQ.vadj [] [] e t)

private theorem mem_chosen {P : Palette e.length} {x : Vertex e t} :
    x ∈ chosen e t P ↔ L40VVNQ.isNVx [] [] e t x = true ∧ allowed P (items x) := by
  classical simp [chosen,L40VVNQ.nverts]

private theorem mem_coloured {P : Palette e.length} {C : Finset (Vertex e t)} :
    C ∈ coloured e t P ↔ C ∈ L40VVNQ.QVN [] [] e t ∧ ∀ x ∈ C, allowed P (items x) := by
  classical
  rw [coloured,model_flag,mem_flag,mem_flag]
  unfold chosen
  constructor
  · exact fun ⟨sub,cl⟩ => ⟨⟨fun x hx => (Finset.mem_filter.mp (sub hx)).1,cl⟩,
      fun x hx => (Finset.mem_filter.mp (sub hx)).2⟩
  · exact fun ⟨⟨sub,cl⟩,a⟩ => ⟨fun x hx => Finset.mem_filter.mpr ⟨sub hx,a x hx⟩,cl⟩

set_option maxHeartbeats 900000 in
private theorem fixed_colours (he : EvenPos e) (ht : EvenPos t) (room : 2 ≤ t.sum)
    (P : Palette e.length) (I : Item e.length)
    (mono : ∀ i u, u ∈ P i ↔ I i = some u) :
    CMADMAux.CMdim (coloured e t P) (((active P).card : ℤ)-1) := by
  classical
  let W := Deletion.support I
  have sw : active P = W := by
    ext i
    rw [mem_active,mem_support]
    cases h : I i with
    | none => exact ⟨fun ⟨u,hu⟩ => by simpa [h] using (mono i u).mp hu,fun f => (f rfl).elim⟩
    | some u => exact ⟨fun _ => by simp [h],fun _ => ⟨u,(mono i u).mpr h⟩⟩
  have ok (J : Item e.length) : allowed P J ↔ Extends J I := by
    constructor
    · intro a i
      cases h : J i with
      | none => exact Or.inl rfl
      | some u => exact Or.inr ((mono i u).mp (a i u h)).symm
    · intro ext i u hi
      apply (mono i u).mpr
      rcases ext i with z | eq
      · simp_all
      · exact eq ▸ hi
  let m := halfLen e
  let D := N e t
  let k := D/2 - (Inner.mass m W + 1)
  have wmass (J : Item e.length) :
      L40VVQ.capU e J = 2 * Inner.mass m (Deletion.support J) := weight_half (pad he) J
  have space : Inner.mass m W + 1 + k = D/2 := by
    have wm : L40VVQ.capU e I = 2 * Inner.mass m W := wmass I
    have b := size_bound e (ori I)
    rw [← weight] at b
    have dn : D = e.sum + t.sum := by simp [D,N,L40VVNQ.rk]
    dsimp [k]
    omega
  have fitsEnd {x : Inner.Cap e.length D} (hx : Fixed.lineFits k m W x) : 2*Inner.finish m x ≤ D := by
    have b := hx.2.2
    rw [space] at b
    omega
  let f (x : Inner.Cap e.length D) : Vertex e t :=
    .C (Inner.put D (2*x.start.val)) (portion I x.supp)
  have start {x : Inner.Cap e.length D} (hx : Fixed.lineFits k m W x) :
      (Inner.put D (2*x.start.val)).val = 2*x.start.val := by
    apply Inner.put_val
    have b := fitsEnd hx
    unfold Inner.finish at b
    omega
  have finish {x : Inner.Cap e.length D} (hx : Fixed.lineFits k m W x) :
      L40VVQ.beta e (Inner.put D (2*x.start.val)).val (portion I x.supp) = 2*Inner.finish m x := by
    rw [L40VVQ.beta,start hx,wmass,support_portion I x.supp hx.2.1,Inner.finish]
    omega
  have scale (a b : ℕ) : 2*a ≤ 2*b ↔ a ≤ b := by omega
  have nest {x y : Inner.Cap e.length D} (hx : Fixed.lineFits k m W x) (hy : Fixed.lineFits k m W y) :
      cin e (Inner.put D (2*x.start.val)).val (portion I x.supp)
        (Inner.put D (2*y.start.val)).val (portion I y.supp) ↔ Inner.inside m x y := by
    unfold cin Inner.inside
    rw [finish hx,finish hy,start hx,start hy,portion_extends I hx.2.1,portion_ne I hx.2.1 hy.2.1,
      Finset.ssubset_iff_subset_ne, Fin.le_def,scale,scale]
  have left {x y : Inner.Cap e.length D} (hx : Fixed.lineFits k m W x) (hy : Fixed.lineFits k m W y) :
      cleft e (Inner.put D (2*x.start.val)).val (portion I x.supp)
        (Inner.put D (2*y.start.val)).val (portion I y.supp) ↔ Inner.before m x y := by
    unfold cleft Inner.before
    rw [finish hx,start hy,portion_sep I hx.2.1,scale]
  rw [coloured,sw]
  apply flag_chart (B := Fixed.lineVerts (M := D) k m W) (s := Inner.adj m) f
  · intro x
    rw [mem_chosen]
    cases x with
    | N x =>
      rw [no_cut he ht]
      constructor
      · simp
      · rintro ⟨_,_,eq⟩; cases eq
    | C a J =>
      change (_ ∧ allowed P J) ↔ _
      rw [ok, cap_valid he]
      constructor
      · rintro ⟨⟨ev,bnd,⟨i,used⟩⟩,ex⟩
        obtain ⟨sub,eq⟩ := portion_of_ext ex
        let z : Inner.Cap e.length D := ⟨Inner.put D (a.val/2),Deletion.support J⟩
        have zv : z.start.val = a.val/2 := Inner.put_val (by have := a.isLt; change a.val < D+1 at this; omega)
        have bz : 2*Inner.finish m z = L40VVQ.beta e a.val J := by
          change 2*(z.start.val + Inner.mass m (Deletion.support J) + 1) = a.val + L40VVQ.capU e J + 2
          rw [zv,wmass]; omega
        have fit : Fixed.lineFits k m W z := by
          refine ⟨⟨i,mem_support.mpr used⟩,sub,?_⟩
          rw [space]
          change L40VVQ.beta e a.val J ≤ D at bnd
          omega
        exact ⟨z,Fixed.mem_lineVerts.mpr fit,congrArg₂ L40VVQ.VVx.C (Fin.ext (by rw [start fit,zv]; omega)) eq⟩
      · rintro ⟨z,hz,eq⟩
        obtain ⟨rfl,rfl⟩ := L40VVQ.VVx.C.inj eq
        have fit := Fixed.mem_lineVerts.mp hz
        have ex := (portion_extends I (T := W) fit.2.1).mpr fit.2.1
        rw [portion_all] at ex
        obtain ⟨i,hi⟩ := fit.1
        refine ⟨⟨by rw [start fit]; omega,by rw [finish fit]; exact fitsEnd fit,⟨i,?_⟩⟩,ex⟩
        simp [portion,hi,mem_support.mp (fit.2.1 hi)]
  · intro x hx y hy eq
    obtain ⟨sa,su⟩ := L40VVQ.VVx.C.inj eq
    have lxy := congrArg Fin.val sa
    rw [start (Fixed.mem_lineVerts.mp hx),start (Fixed.mem_lineVerts.mp hy)] at lxy
    apply Inner.Cap.ext (Fin.ext (by omega))
    rw [← support_portion I x.supp (Fixed.mem_lineVerts.mp hx).2.1,
      ← support_portion I y.supp (Fixed.mem_lineVerts.mp hy).2.1,su]
  · intro x hx y hy _
    have a := Fixed.mem_lineVerts.mp hx
    have b := Fixed.mem_lineVerts.mp hy
    simp only [f,L40VVNQ.vadj,capcap_iff (rowFacts (pad he)),Inner.adj,decide_eq_true_eq,
      nest a b,nest b a,left a b,left b a]
  · have pos : ∀ i, 0 < m i := by
      intro i
      have ev := he _ (List.get_mem e i)
      change 0 < e.get i / 2
      omega
    exact Fixed.line_stages (M := D) (k := k) m pos W (by rw [space]; omega) _
      ⟨fun _ hx => Fixed.mem_lineVerts.mpr (Fixed.mem_lineBase.mp hx).1,
        Finset.subset_union_right,fun _ _ _ _ hy _ => hy⟩

theorem agree {C : Finset (Vertex e t)} (he : EvenPos e) (hc : C ∈ L40VVNQ.QVN [] [] e t)
    {x y : Vertex e t} (hx : x ∈ C) (hy : y ∈ C) {i : Fin e.length} {u v : Colour}
    (hu : items x i = some u) (hv : items y i = some v) : u = v := by
  by_cases eq : x = y
  · cases eq; exact Option.some.inj (hu.symm.trans hv)
  rw [model_flag] at hc
  have edge := (mem_flag.mp hc).2 x hx y hy eq
  cases x with
  | N _ => cases hu
  | C a I =>
    cases y with
    | N _ => cases hv
    | C b J =>
      change I i = some u at hu
      change J i = some v at hv
      rcases (capcap_iff (rowFacts (pad he)) ..).mp edge with h | h | h | h
      · rcases h.2.2.1 i with z | z <;> simp_all
      · rcases h.2.2.1 i with z | z <;> simp_all
      · rcases h.2 i with z | z <;> simp_all
      · rcases h.2 i with z | z <;> simp_all

private abbrev alter (P : Palette c) (i : Fin c) (B : Finset Colour) :=
  Function.update P i B

private theorem allow_alter {P : Palette c} {J : Item c} {i : Fin c} {B : Finset Colour} :
    allowed (alter P i B) J ↔
      (∀ j, j ≠ i → ∀ u, J j = some u → u ∈ P j) ∧ (∀ u, J i = some u → u ∈ B) := by
  constructor
  · intro h
    exact ⟨fun j ne u hu => by simpa [alter,ne] using h j u hu,
      fun u hu => by simpa [alter] using h i u hu⟩
  · rintro ⟨h,g⟩ j u hu
    by_cases eq : j = i
    · subst j; simpa [alter] using g u hu
    · simpa [alter,eq] using h j eq u hu

private theorem allow_mono {P : Palette c} {J : Item c} {i : Fin c} {B : Finset Colour}
    (sub : B ⊆ P i) (h : allowed (alter P i B) J) : allowed P J := by
  obtain ⟨g,b⟩ := allow_alter.mp h
  intro j u hu
  by_cases eq : j = i
  · subst j; exact sub (b u hu)
  · exact g j eq u hu

private theorem colour_union (he : EvenPos e) (t : List ℕ) (P : Palette e.length) (i : Fin e.length)
    (u : Colour) (hu : u ∈ P i) :
    coloured e t (alter P i {u}) ∪ coloured e t (alter P i ((P i).erase u)) = coloured e t P := by
  classical
  ext C
  simp only [Finset.mem_union,mem_coloured]
  constructor
  · rintro (⟨hc,h⟩ | ⟨hc,h⟩)
    · exact ⟨hc,fun x hx => allow_mono (Finset.singleton_subset_iff.mpr hu) (h x hx)⟩
    · exact ⟨hc,fun x hx => allow_mono (Finset.erase_subset ..) (h x hx)⟩
  · rintro ⟨hc,h⟩
    by_cases occ : ∃ x ∈ C, items x i = some u
    · obtain ⟨x,hx,used⟩ := occ
      exact Or.inl ⟨hc,fun y hy => allow_alter.mpr ⟨fun j _ => h y hy j,
        fun v hv => Finset.mem_singleton.mpr (agree he hc hy hx hv used)⟩⟩
    · exact Or.inr ⟨hc,fun x hx => allow_alter.mpr ⟨fun j _ => h x hx j,fun v hv =>
        Finset.mem_erase.mpr ⟨fun eq => occ ⟨x,hx,eq ▸ hv⟩,h x hx i v hv⟩⟩⟩

private theorem colour_inter (e t : List ℕ) (P : Palette e.length) (i : Fin e.length) (u : Colour) :
    coloured e t (alter P i {u}) ∩ coloured e t (alter P i ((P i).erase u)) =
    coloured e t (alter P i ∅) := by
  classical
  ext C
  simp only [Finset.mem_inter,mem_coloured]
  constructor
  · rintro ⟨⟨hc,a⟩,⟨_,b⟩⟩
    refine ⟨hc,fun x hx => allow_alter.mpr ⟨(allow_alter.mp (a x hx)).1,fun v hv => ?_⟩⟩
    have eq := Finset.mem_singleton.mp ((allow_alter.mp (a x hx)).2 v hv)
    exact ((Finset.mem_erase.mp ((allow_alter.mp (b x hx)).2 v hv)).1 eq).elim
  · rintro ⟨hc,h⟩
    have any (B : Finset Colour) (x) (hx : x ∈ C) : allowed (alter P i B) (items x) := by
      obtain ⟨g,empty⟩ := allow_alter.mp (h x hx)
      exact allow_alter.mpr ⟨g,fun v hv => (Finset.notMem_empty v (empty v hv)).elim⟩
    exact ⟨⟨hc,any _⟩,hc,any _⟩

private theorem active_set (P : Palette c) (i : Fin c) (hi : (P i).Nonempty) {B : Finset Colour}
    (hb : B.Nonempty) : active (alter P i B) = active P := by
  ext j
  by_cases eq : j = i
  · subst j; simp [mem_active,alter,hb,hi]
  · simp [mem_active,alter,eq]

private theorem active_clear (P : Palette c) (i : Fin c) :
    active (alter P i ∅) = (active P).erase i := by
  ext j
  by_cases eq : j = i
  · subst j; simp [mem_active,alter]
  · simp [mem_active,alter,eq]

def total (P : Palette c) := ∑ i, (P i).card

theorem smaller {P : Palette c} {i : Fin c} {B : Finset Colour} (lt : B.card < (P i).card) :
    total (alter P i B) < total P := by
  classical
  unfold total
  apply Finset.sum_lt_sum
  · intro j _
    by_cases eq : j = i
    · subst j; simpa [alter] using lt.le
    · simp [alter,eq]
  · exact ⟨i,Finset.mem_univ _,by simpa [alter] using lt⟩

private theorem colour_union_any {inst : DecidableEq (Finset (Vertex e t))} (he : EvenPos e)
    (P : Palette e.length) (i : Fin e.length) (u : Colour) (hu : u ∈ P i) :
    @Union.union _ (@Finset.instUnion _ inst) (coloured e t (alter P i {u}))
      (coloured e t (alter P i ((P i).erase u))) = coloured e t P := by
  convert colour_union he t P i u hu using 2
  exact congrArg (@Finset.instUnion _) (Subsingleton.elim _ _)

private theorem colour_inter_any {inst : DecidableEq (Finset (Vertex e t))}
    (P : Palette e.length) (i : Fin e.length) (u : Colour) :
    @Inter.inter _ (@Finset.instInter _ inst) (coloured e t (alter P i {u}))
      (coloured e t (alter P i ((P i).erase u))) = coloured e t (alter P i ∅) := by
  convert colour_inter e t P i u using 2
  exact congrArg (@Finset.instInter _) (Subsingleton.elim _ _)

theorem glue_step (he : EvenPos e) (P : Palette e.length) (i : Fin e.length) (u : Colour)
    (hu : u ∈ P i) (rn : ((P i).erase u).Nonempty)
    (a : CMADMAux.CMdim (coloured e t (alter P i {u})) (((active (alter P i {u})).card : ℤ)-1))
    (b : CMADMAux.CMdim (coloured e t (alter P i ((P i).erase u)))
      (((active (alter P i ((P i).erase u))).card : ℤ)-1))
    (z : CMADMAux.CMdim (coloured e t (alter P i ∅)) (((active (alter P i ∅)).card : ℤ)-1)) :
    CMADMAux.CMdim (coloured e t P) (((active P).card : ℤ)-1) := by
  rw [active_set P i ⟨u,hu⟩ (Finset.singleton_nonempty u)] at a
  rw [active_set P i ⟨u,hu⟩ rn] at b
  rw [active_clear] at z
  have hi : i ∈ active P := mem_active.mpr ⟨u,hu⟩
  have count := Finset.card_erase_of_mem hi
  have pos := Finset.card_pos.mpr (show (active P).Nonempty from ⟨i,hi⟩)
  have hd : ((((active P).erase i).card : ℤ) - 1) = ((active P).card : ℤ) - 1 - 1 := by omega
  rw [hd] at z
  have g := CMADMAux.cm_glue a b (by rw [colour_inter_any]; exact z)
  rwa [colour_union_any he P i u hu] at g

private theorem single_case (he : EvenPos e) (ht : EvenPos t) (room : 2 ≤ t.sum) (P : Palette e.length)
    (multi : ¬ ∃ i, 1 < (P i).card) :
    CMADMAux.CMdim (coloured e t P) (((active P).card : ℤ)-1) := by
  classical
  let I : Item e.length := fun i => if h : (P i).Nonempty then some h.choose else none
  apply fixed_colours he ht room P I
  intro i u
  by_cases h : (P i).Nonempty
  · have mem := h.choose_spec
    have card : (P i).card ≤ 1 := by
      by_contra bad
      exact multi ⟨i,by omega⟩
    have hI : I i = some h.choose := dif_pos h
    rw [hI, Option.some.injEq]
    exact ⟨fun hu => Finset.card_le_one.mp card _ mem _ hu,fun eq => eq ▸ mem⟩
  · have hI : I i = none := dif_neg h
    rw [hI]
    exact ⟨fun hu => (h ⟨u,hu⟩).elim,fun eq => by cases eq⟩

private theorem colours_below (he : EvenPos e) (ht : EvenPos t) (room : 2 ≤ t.sum) (n : ℕ) :
    ∀ P : Palette e.length, total P < n → CMADMAux.CMdim (coloured e t P) (((active P).card : ℤ)-1) := by
  induction n with
  | zero => intro P h; omega
  | succ n ih =>
    intro P hP
    classical
    by_cases multi : ∃ i, 1 < (P i).card
    · obtain ⟨i,large⟩ := multi
      obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < (P i).card by omega)
      have rem := Finset.card_erase_of_mem hu
      have rn : ((P i).erase u).Nonempty := Finset.card_pos.mp (by omega)
      have s1 : total (alter P i {u}) < total P := smaller (by rw [Finset.card_singleton]; omega)
      have s2 : total (alter P i ((P i).erase u)) < total P := smaller (by omega)
      have s3 : total (alter P i ∅) < total P := smaller (by rw [Finset.card_empty]; omega)
      exact glue_step he P i u hu rn (ih (alter P i {u}) (by omega))
        (ih (alter P i ((P i).erase u)) (by omega)) (ih (alter P i ∅) (by omega))
    · exact single_case he ht room P multi

private theorem all_colours (he : EvenPos e) (ht : EvenPos t) (room : 2 ≤ t.sum) (P : Palette e.length) :
    CMADMAux.CMdim (coloured e t P) (((active P).card : ℤ)-1) :=
  colours_below he ht room (total P + 1) P (by omega)

theorem core (he : EvenPos e) (ht : EvenPos t) (room : 2 ≤ t.sum) :
    CMADMAux.CMdim (L40VVNQ.QVN [] [] e t) ((e.length : ℤ)-1) := by
  classical
  let P : Palette e.length := fun _ => Finset.univ
  have eq : coloured e t P = L40VVNQ.QVN [] [] e t := by
    ext C; simp [mem_coloured,allowed,P]
  have all : active P = Finset.univ := by ext i; simp [mem_active,P]
  simpa [eq,all] using all_colours he ht room P

end VVQCAux

theorem unitProof_VVQC : L40VVC.VVQC := by
  intro e t row
  exact VVQCAux.core row.1 row.2.1 (row.2.2.2.1.trans (BASEMSAux.length_bound t (fun x hx => (row.2.1 x hx).2)))
