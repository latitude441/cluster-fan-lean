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
public import Library.StepsL1l.M027
public import Library.StepsL1l.M116

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace ROWSMSAux

open L40MS (MVx levF levT lsize incl disj)
open L40MSQ (QVx capU beta avoids orientIn halfIn inclI disjI capcap)
open L40EEQ (capE eadj nadj)
open L40ONQ (overts isOVx QON)
open EEQAux (Vertex window_cross qadj_swap insideV isBase capRank vSupport pos inflateN read_inflate before upStart liftVertex lift_inj cutRel incl_extend disj_extend item_agrees rank_delete)
variable {par : ℕ}
open CMADMAux (CMdim)
open MSQAux (Items Inside ApartWin capcap_iff inside_trans inside_apart apart_symm
  flag mem_flag flag_chart flag_split sweep Initial neighbours mem_neighbours past mem_past
  width_key_lt support mass capU_mass mass_mono width_restrict restrictI support_restrict
  restrict_self support_iff properSupport mem_proper incl_restrict compSupport boolean_cm)

def Row (p n e z : List ℕ) : Prop :=
  (∀ x ∈ p, x % 2 = 1) ∧ (∀ x ∈ n, x % 2 = 1) ∧ (∀ x ∈ e, x % 2 = 0 ∧ 0 < x) ∧
  (∀ x ∈ z, x % 2 = 0 ∧ 0 < x) ∧ L40EEQ.rk p n e z % 2 = 1 ∧ z ≠ []

abbrev rowDim (par : ℕ) (p n e z : List ℕ) : ℤ :=
  (((p.length + (1-par))/2 : ℕ) : ℤ) + (((n.length + par)/2 : ℕ) : ℤ) + (e.length : ℤ) - 1

def baseVerts (par : ℕ) (p n e z) := (overts par p n e z).filter (isBase (p := p) (n := n) (z := z) (e := e) · = true)

theorem mem_base {p n e z} {v : Vertex p n e z} :
    v ∈ baseVerts par p n e z ↔ v ∈ overts par p n e z ∧ isBase v = true := Finset.mem_filter

theorem mem_qv {p n e z} {v : Vertex p n e z} :
    v ∈ overts par p n e z ↔ isOVx par p n e z v = true := by
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

def cutValid (par : ℕ) (p n e z : List ℕ) (v : MVx p.length n.length e.length) :=
  isOVx par p n e z (.N v)

def cutVerts (par : ℕ) (p n e z : List ℕ) := Finset.univ.filter (fun v => cutValid par p n e z v = true)

theorem mem_cut {p n e z} {v : MVx p.length n.length e.length} :
    v ∈ cutVerts par p n e z ↔ cutValid par p n e z v = true :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

theorem flag_qms (p n e z) : flag (overts par p n e z) (eadj p n e z) = QON par p n e z := by
  ext C
  rw [mem_flag,QON,Finset.mem_filter,Finset.mem_powerset]

def CutOdd (par : ℕ) (p n e z : List ℕ) := CMdim (flag (cutVerts par p n e z) (nadj p n e z)) (rowDim par p n e z)

theorem base_cm {p n e z : List ℕ} (h : CutOdd par p n e z) :
    CMdim (flag (baseVerts par p n e z) (eadj p n e z)) (rowDim par p n e z) := by
  let f : Vertex p n e z → MVx p.length n.length e.length
    | .N v => v
    | .C _ _ => .F (fun _ => none) (fun _ => none)
  apply flag_chart (T := cutVerts par p n e z) (R := nadj p n e z) f QVx.N
  · intro x hx
    rcases mem_base.mp hx with ⟨h',base⟩
    cases x with
    | N => exact mem_cut.mpr (mem_qv.mp h')
    | C => contradiction
  · intro x hx
    exact mem_base.mpr ⟨mem_qv.mpr (mem_cut.mp hx),rfl⟩
  · intro x hx
    cases x with
    | N => rfl
    | C => exact Bool.noConfusion (mem_base.mp hx).2
  · intros; rfl
  · intro x hx y hy ne
    cases x <;> cases y <;> first | rfl | exact Bool.noConfusion (mem_base.mp hx).2
                                   | exact Bool.noConfusion (mem_base.mp hy).2
  · exact h
theorem cap_facts {p n e z : List ℕ} {a : Fin (L40EEQ.rk p n e z + 1)} {I : Items e} :
    QVx.C a I ∈ overts par p n e z ↔ a.val % 2 = par ∧ a.val ≤ L40EEQ.rk p n e z ∧
      beta e a I % 2 = par ∧ beta e a I ≤ L40EEQ.rk p n e z ∧ 2 ≤ capU e I := by
  have oq (x : ℕ) : L40ONQ.qv par p n e z x = true ↔ x % 2 = par ∧ x ≤ L40EEQ.rk p n e z :=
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
  rw [mem_qv]
  simp only [isOVx,Bool.and_eq_true,oq,diff]
  tauto

private theorem valid_width {p n e z} {a : Fin (L40EEQ.rk p n e z + 1)} {I : Items e}
    (h : QVx.C a I ∈ overts par p n e z) : capU e I ≤ L40EEQ.rk p n e z := by
  have bound := (cap_facts.mp h).2.2.2.1
  unfold beta at bound
  omega

theorem rank_ties (p n e z : List ℕ) :
    ∀ v ∈ overts par p n e z, v ∉ baseVerts par p n e z → ∀ u ∈ overts par p n e z, u ∉ baseVerts par p n e z →
      u ≠ v → capRank u = capRank v → eadj p n e z v u ≠ true := by
  intro v hv vb u hu ub _ eq
  cases v with
  | N => exact (vb (Finset.mem_filter.mpr ⟨hv,rfl⟩)).elim
  | C a I =>
    cases u with
    | N => exact (ub (Finset.mem_filter.mpr ⟨hu,rfl⟩)).elim
    | C b J =>
      have wa := valid_width hv
      have wb := valid_width hu
      change (L40EEQ.rk p n e z + 1) * b.val + capU e J =
        (L40EEQ.rk p n e z + 1) * a.val + capU e I at eq
      have al : a.val = b.val := by
        rcases lt_trichotomy a.val b.val with h | h | h
        · exact False.elim ((ne_of_lt (width_key_lt (v := capU e J) h wa)) eq.symm)
        · exact h
        · exact False.elim ((ne_of_lt (width_key_lt (v := capU e I) h wb)) eq)
      have wt : capU e J = capU e I := by rw [al] at eq; omega
      simp [eadj,capcap,al,wt,beta]

noncomputable def preNeighbours (par : ℕ) {p n e z} (a : Fin (L40EEQ.rk p n e z + 1)) (I : Items e) :=
  neighbours (past (baseVerts par p n e z) (overts par p n e z) capRank (.C a I)) (eadj p n e z) (.C a I)

noncomputable def innerVerts (par : ℕ) {p n e z} (a : Fin (L40EEQ.rk p n e z + 1)) (I : Items e) : Finset (Vertex p n e z) := by
  classical
  exact (preNeighbours par a I).filter (insideV a.val I)

noncomputable def outerVerts (par : ℕ) {p n e z} (a : Fin (L40EEQ.rk p n e z + 1)) (I : Items e) : Finset (Vertex p n e z) := by
  classical
  exact (preNeighbours par a I).filter (fun x => ¬ insideV a.val I x)

section BooleanInside

variable {p n e z : List ℕ}

theorem mass_strict (row : Row p n e z) {S T : Finset (Fin e.length)} (h : S ⊂ T) :
    mass e S < mass e T := by
  obtain ⟨u,ut,us⟩ := Finset.exists_of_ssubset h
  have pos := (row.2.2.1 (e.get u) (List.get_mem ..)).2
  have m := mass_mono (Finset.insert_subset ut h.le)
  change (∑ i ∈ insert u S, e.get i) ≤ _ at m
  rw [Finset.sum_insert us] at m
  unfold mass at m ⊢
  omega

theorem mass_even (row : Row p n e z) (S : Finset (Fin e.length)) : mass e S % 2 = 0 := by
  induction S using Finset.induction_on with
  | empty => simp [mass]
  | @insert i S hi ih =>
    have even := (row.2.2.1 (e.get i) (List.get_mem ..)).1
    unfold mass at ih ⊢
    rw [Finset.sum_insert hi]
    omega

theorem cap_support_nonempty {a : Fin (L40EEQ.rk p n e z + 1)} {I : Items e} (hv : QVx.C a I ∈ overts par p n e z) :
    (support I).Nonempty := by
  apply Finset.nonempty_iff_ne_empty.mpr
  intro h
  have w := (cap_facts.mp hv).2.2.2.2
  simp [capU_mass,h,mass] at w

theorem capRank_lt_iff {a b : Fin (L40EEQ.rk p n e z + 1)} {I J : Items e}
    (ha : QVx.C a I ∈ overts par p n e z) (hb : QVx.C b J ∈ overts par p n e z) :
    capRank (p := p) (n := n) (z := z) (e := e) (.C a I) < capRank (.C b J) ↔
      a.val < b.val ∨ (a.val = b.val ∧ capU e I < capU e J) := by
  change _ * a.val + _ < _ * b.val + _ ↔ _
  have wa := valid_width ha
  have wb := valid_width hb
  rcases lt_trichotomy a.val b.val with h | h | h
  · simp [h,width_key_lt (v := capU e J) h wa]
  · simp [h]
  · have l := width_key_lt (v := capU e I) h wb
    simp [h.ne',h.not_gt,l.not_gt]

theorem mem_preN {a : Fin (L40EEQ.rk p n e z + 1)} {I : Items e} {x : Vertex p n e z} :
    x ∈ preNeighbours par a I ↔ x ∈ overts par p n e z ∧
      (x ∈ baseVerts par p n e z ∨ capRank x < capRank (p := p) (n := n) (z := z) (e := e) (.C a I)) ∧
      x ≠ .C a I ∧ eadj p n e z (.C a I) x = true := by
  rw [preNeighbours,mem_neighbours,mem_past]
  have eq := qadj_swap (p := p) (n := n) (z := z) (e := e) (.C a I) x
  tauto

theorem inner_shape {a b : Fin (L40EEQ.rk p n e z + 1)} {I J : Items e}
    (ha : QVx.C a I ∈ overts par p n e z) :
    QVx.C b J ∈ innerVerts par a I ↔
      QVx.C b J ∈ overts par p n e z ∧ b = a ∧ capU e J < capU e I ∧ inclI J I = true := by
  classical
  rw [innerVerts,Finset.mem_filter,mem_preN]
  constructor
  · rintro ⟨⟨hb,base | prev,_,_⟩,inside⟩
    · exact Bool.noConfusion (mem_base.mp base).2
    · obtain ⟨left,_,_,inc⟩ := inside
      rcases (capRank_lt_iff hb ha).mp prev with early | ⟨eq,smaller⟩
      · omega
      · exact ⟨hb,Fin.ext eq,smaller,inc⟩
  · rintro ⟨hb,rfl,w,inc⟩
    have ins : Inside b.val I b.val J := ⟨le_rfl,by unfold beta; omega,Or.inr (by unfold beta; omega),inc⟩
    have prev := (capRank_lt_iff hb ha).mpr (Or.inr ⟨rfl,w⟩)
    exact ⟨⟨hb,Or.inr prev,fun eq => (lt_irrefl _) (eq ▸ prev),(capcap_iff ..).mpr (Or.inl ins)⟩,ins⟩

def vSupport : Vertex p n e z → Finset (Fin e.length)
  | .C _ J => support J
  | .N _ => ∅

theorem inner_decode {a : Fin (L40EEQ.rk p n e z + 1)} {I : Items e} (ha : QVx.C a I ∈ overts par p n e z)
    {x : Vertex p n e z} (hx : x ∈ innerVerts par a I) :
    vSupport x ∈ properSupport (support I) ∧ x = .C a (restrictI I (vSupport x)) := by
  classical
  cases x with
  | N v => exact False.elim ((Finset.mem_filter.mp hx).2 : insideV a.val I (.N v))
  | C b J =>
    obtain ⟨hb,rfl,wt,inc⟩ := (inner_shape ha).mp hx
    have eq := restrict_self inc
    have sub : support J ⊆ support I := by
      intro u hu
      have ne := support_iff.mp hu
      exact support_iff.mpr (((of_decide_eq_true inc : ∀ i, J i = none ∨ J i = I i) u).resolve_left ne ▸ ne)
    refine ⟨mem_proper.mpr ⟨cap_support_nonempty hb,Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩⟩,?_⟩
    · intro same
      change support J = support I at same
      rw [capU_mass J,capU_mass I,same] at wt
      omega
    · exact congrArg (QVx.C b) eq.symm

theorem inner_encode (row : Row p n e z) {a : Fin (L40EEQ.rk p n e z + 1)} {I : Items e}
    (ha : QVx.C a I ∈ overts par p n e z) {S : Finset (Fin e.length)} (hs : S ∈ properSupport (support I)) :
    QVx.C a (restrictI I S) ∈ innerVerts par a I := by
  obtain ⟨non,ss⟩ := mem_proper.mp hs
  have m := mass_strict row ss
  have sm := width_restrict ss.le
  have wm := capU_mass I
  have even := mass_even row S
  have positive := mass_strict row (Finset.empty_ssubset.mpr non)
  have emp : mass e ∅ = 0 := by simp [mass]
  have w : capU e (restrictI I S) < capU e I := by omega
  obtain ⟨odd,bound,_,endBound,_⟩ := cap_facts.mp ha
  apply (inner_shape ha).mpr
  refine ⟨cap_facts.mpr ?_, rfl,w,?_⟩
  · unfold beta at *
    exact ⟨odd,bound,by omega,by omega,by omega⟩
  · apply decide_eq_true
    intro u
    by_cases h : u ∈ S <;> simp [restrictI,h]

theorem common_start {a : ℕ} {I : Items e} {S T : Finset (Fin e.length)} (row : Row p n e z)
    (hs : S ⊆ support I) (ht : T ⊆ support I) (ne : S ≠ T) :
    capcap e a (restrictI I S) a (restrictI I T) = true ↔ S ⊆ T ∨ T ⊆ S := by
  rw [capcap_iff]
  simp only [Inside,ApartWin,incl_restrict hs,incl_restrict ht,beta,width_restrict hs,width_restrict ht]
  constructor
  · rintro (⟨_,_,_,h⟩ | ⟨_,_,_,h⟩ | ⟨h,_⟩)
    · exact Or.inr h
    · exact Or.inl h
    · omega
  · rintro (h | h)
    · have m := mass_strict row (Finset.ssubset_iff_subset_ne.mpr ⟨h,ne⟩)
      exact Or.inr (Or.inl ⟨le_rfl,by omega,Or.inr (by omega),h⟩)
    · have m := mass_strict row (Finset.ssubset_iff_subset_ne.mpr ⟨h,ne.symm⟩)
      exact Or.inl ⟨le_rfl,by omega,Or.inr (by omega),h⟩

theorem inner_cm (row : Row p n e z) {a : Fin (L40EEQ.rk p n e z + 1)} {I : Items e}
    (ha : QVx.C a I ∈ overts par p n e z) :
    CMdim (flag (innerVerts par a I) (eadj p n e z)) ((support I).card - 2 : ℤ) := by
  let g (S) : Vertex p n e z := .C a (restrictI I S)
  apply @flag_chart _ _ _ _ (CMADMAux.enumOrder _) _ _ (properSupport (support I)) _ compSupport
    vSupport g _ _ _ _ _ _ (boolean_cm _ (cap_support_nonempty ha))
  · exact fun x hx => (inner_decode ha hx).1
  · exact fun S hs => inner_encode row ha hs
  · exact fun x hx => (inner_decode ha hx).2.symm
  · exact fun S hs => support_restrict (mem_proper.mp hs).2.le
  · intro x hx y hy ne
    obtain ⟨sx,ex⟩ := inner_decode ha hx
    obtain ⟨sy,ey⟩ := inner_decode ha hy
    have ns : vSupport x ≠ vSupport y := fun eq => ne (ex.trans ((congrArg g eq).trans ey.symm))
    conv_lhs => rw [ex,ey]
    exact (common_start row (mem_proper.mp sx).2.le (mem_proper.mp sy).2.le ns).trans
      ⟨decide_eq_true,of_decide_eq_true⟩

end BooleanInside

theorem stage_of_factors {p n e z} (base : CutOdd par p n e z)
    (factors : ∀ (a : Fin (L40EEQ.rk p n e z + 1)) (I : Items e), QVx.C a I ∈ overts par p n e z →
      CMdim (flag (innerVerts par a I) (eadj p n e z)) ((support I).card - 2 : ℤ) ∧
      CMdim (flag (outerVerts par a I) (eadj p n e z)) (rowDim par p n e z - (support I).card))
    (S : Finset (Vertex p n e z)) (hs : Initial (baseVerts par p n e z) (overts par p n e z) capRank S) :
    CMdim (flag S (eadj p n e z)) (rowDim par p n e z) := by
  classical
  apply sweep (base_cm base) (rank_ties (par := par) p n e z) _ S hs
  intro v hv hnb
  cases v with
  | N x => exact (hnb (Finset.mem_filter.mpr ⟨hv,rfl⟩)).elim
  | C a I =>
    obtain ⟨l,r⟩ := factors a I hv
    have cross : ∀ x ∈ preNeighbours par a I, insideV a.val I x →
        ∀ y ∈ preNeighbours par a I, ¬ insideV a.val I y →
        eadj p n e z x y = true ∧ eadj p n e z y x = true :=
      fun _ _ hi _ hy ho => window_cross hi ho (mem_preN.mp hy).2.2.2
    have cm := flag_split (insideV a.val I) cross l r
    rw [show ((support I).card - 2 : ℤ) + (rowDim par p n e z - (support I).card) + 1 =
      rowDim par p n e z - 1 by omega] at cm
    exact cm

def Stages (par : ℕ) (p n e z : List ℕ) : Prop :=
  ∀ S, Initial (baseVerts par p n e z) (overts par p n e z) capRank S →
    CMdim (flag S (eadj p n e z)) (rowDim par p n e z)

open MSQAux (Deletion deleteSupport expandN readN pad expand_size inflatePos inflate_le inflate_lt
  inflate_eq agrees sideCondition leftOK rightOK expandItems capU_expand upItems end_expand capcap_lift
  bool_decision avoids_pad half_pad orient_pad)
section Collapse
variable {p n e z : List ℕ}
private theorem row_delete {I : Items e} (row : Row p n e z) (D : Deletion e I)
    {a : Fin (L40EEQ.rk p n e z + 1)} (ha : QVx.C a I ∈ overts par p n e z) : Row p n D.lengths z := by
  have ev := mass_even row (support I)
  rw [← capU_mass] at ev
  obtain ⟨podd,nodd,even,zEven,rank,non⟩ := row
  have shift := rank_delete (p := p) (n := n) (z := z) D
  have endB := (cap_facts.mp ha).2.2.2.1
  unfold beta at endB
  refine ⟨podd,nodd,?_,zEven,by omega,non⟩
  intro x hx
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hx
  rw [D.weight]
  exact even _ (List.get_mem ..)

private theorem cutNums (p n e z : List ℕ) (x L : ℕ) :
    (L40ONQ.qv par p n e z x && decide (2 ≤ L) && decide (L + 1 ≤ L40EEQ.rk p n e z)) = true ↔
      ((x % 2 = par ∧ x ≤ L40EEQ.rk p n e z) ∧ 2 ≤ L) ∧ L + 1 ≤ L40EEQ.rk p n e z := by
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact and_congr (and_congr ⟨of_decide_eq_true,decide_eq_true⟩ ⟨of_decide_eq_true,decide_eq_true⟩)
    ⟨of_decide_eq_true,decide_eq_true⟩

private theorem numsF (p n e z : List ℕ) (s u) : cutValid par p n e z (.F s u) = true ↔
    ((levF p e s u % 2 = par ∧ levF p e s u ≤ L40EEQ.rk p n e z) ∧ 2 ≤ levF p e s u) ∧
      levF p e s u + 1 ≤ L40EEQ.rk p n e z := cutNums (par := par) p n e z _ _

private theorem numsT (p n e z : List ℕ) (s u) : cutValid par p n e z (.T s u) = true ↔
    (((L40EEQ.rk p n e z - levT n e s u) % 2 = par ∧ (L40EEQ.rk p n e z - levT n e s u) ≤ L40EEQ.rk p n e z) ∧
      2 ≤ levT n e s u) ∧ levT n e s u + 1 ≤ L40EEQ.rk p n e z := cutNums (par := par) p n e z _ _

theorem pos_expand {I : Items e} (D : Deletion e I) (b : Bool)
    (x : MVx p.length n.length D.lengths.length) (valid : cutValid par p n D.lengths z x = true) :
    pos p n e z (expandN D b x) = pos p n D.lengths z x + (if b then capU e I else 0) := by
  have nr := rank_delete (p := p) (n := n) (z := z) D
  cases x with
  | F s u => simp only [expandN,pos,levF,expand_size]; omega
  | T t v =>
    have gap := ((numsT ..).mp valid).2
    unfold levT at gap
    cases b <;> simp [expandN,pos,levT,expand_size] <;> try omega
  | D => contradiction

theorem pos_inflate {I : Items e} (D : Deletion e I) (a : ℕ)
    (x : MVx p.length n.length D.lengths.length) (valid : cutValid par p n D.lengths z x = true) :
    pos p n e z (inflateN (z := z) D a x) = inflatePos a (capU e I) (pos p n D.lengths z x) := by
  rw [inflateN,pos_expand D _ x valid]
  by_cases h : pos p n D.lengths z x ≤ a
  · simp [inflatePos,h,h.not_gt]
  · simp [inflatePos,h,Nat.lt_of_not_ge h]

theorem pos_odd {x : MVx p.length n.length e.length} (hx : cutValid par p n e z x = true) :
    pos p n e z x % 2 = par ∧ pos p n e z x ≤ L40EEQ.rk p n e z := by
  cases x <;> simp only [cutValid,isOVx,Bool.and_eq_true,L40ONQ.qv,decide_eq_true_eq,pos] at * <;> first | omega | contradiction

theorem cap_even (row : Row p n e z) (I : Items e) : capU e I % 2 = 0 := by
  rw [capU_mass]
  exact mass_even row _

theorem valid_inflate {I : Items e} (row : Row p n e z) (D : Deletion e I)
    {a : Fin (L40EEQ.rk p n e z + 1)} (ha : QVx.C a I ∈ overts par p n e z)
    (x : MVx p.length n.length D.lengths.length) (hx : cutValid par p n D.lengths z x = true) :
    cutValid par p n e z (inflateN (z := z) D a.val x) = true := by
  have rank := rank_delete (p := p) (n := n) (z := z) D
  have ev := cap_even row I
  cases x with
  | D => contradiction
  | F s u =>
    cases h : decide (a.val < pos p n D.lengths z (.F s u)) <;>
      simp only [inflateN,expandN,h,numsF,levF,expand_size,Bool.false_eq_true,if_false,if_true] at hx ⊢ <;> obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := hx <;> refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩ <;> try omega
  | T t v =>
    cases h : decide (a.val < pos p n D.lengths z (.T t v)) <;>
      simp only [inflateN,expandN,h,numsT,levT,expand_size,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true] at hx ⊢ <;> obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := hx <;> refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩ <;> try omega

theorem capN_lr (a : ℕ) (I : Items e) (x : MVx p.length n.length e.length)
    (valid : cutValid par p n e z x = true) :
    capE p n e z a I x = true ↔
      (pos p n e z x ≤ a ∧ leftOK I x = true) ∨ (beta e a I ≤ pos p n e z x ∧ rightOK I x = true) := by
  cases x <;> first | contradiction | (simp only [capE,pos,leftOK,rightOK,Bool.or_eq_true,Bool.and_eq_true,bool_decision] <;> tauto)

theorem capN_chart {I : Items e} (row : Row p n e z) (D : Deletion e I) (a : ℕ)
    (x : MVx p.length n.length e.length) (valid : cutValid par p n e z x = true) :
    capE p n e z a I x = true ↔ ∃ b : Bool, sideCondition a (capU e I) (pos p n e z x) b ∧
        expandN D b (readN D x) = x := by
  rw [capN_lr _ _ _ valid]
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

theorem read_valid_of_chart {I : Items e} (row : Row p n e z) (D : Deletion e I)
    {a : Fin (L40EEQ.rk p n e z + 1)} (ha : QVx.C a I ∈ overts par p n e z)
    {b} {x : MVx p.length n.length e.length} (valid : cutValid par p n e z x = true)
    (side : sideCondition a.val (capU e I) (pos p n e z x) b) (eq : expandN D b (readN D x) = x) :
    cutValid par p n D.lengths z (readN D x) = true := by
  have rank := rank_delete (p := p) (n := n) (z := z) D
  have ev := cap_even row I
  obtain ⟨ao,_,_,be,_⟩ := cap_facts.mp ha
  unfold beta at be
  cases x with
  | D => contradiction
  | F s u =>
    have h := congrArg (lsize e) (MVx.F.inj eq).2
    change lsize e (D.extend (D.read u) (pad I Prod.fst b)) = lsize e u at h
    rw [expand_size] at h
    cases b <;> simp only [numsF,pos,levF,readN,sideCondition,Bool.false_eq_true,if_false,if_true] at valid side h ⊢ <;> obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := valid <;> refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩ <;> try omega
  | T t v =>
    have h := congrArg (lsize e) (MVx.T.inj eq).2
    change lsize e (D.extend (D.read v) (pad I Prod.snd (!b))) = lsize e v at h
    rw [expand_size] at h
    cases b <;> simp only [numsT,pos,levT,readN,sideCondition,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true] at valid side h ⊢ <;> obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := valid <;> refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩ <;> try omega

theorem noncap_preimage {I : Items e} (row : Row p n e z) (D : Deletion e I)
    {a : Fin (L40EEQ.rk p n e z + 1)} (ha : QVx.C a I ∈ overts par p n e z) (x : MVx p.length n.length e.length) (valid : cutValid par p n e z x = true)
    (edge : capE p n e z a I x = true) :
    cutValid par p n D.lengths z (readN D x) = true ∧ inflateN (z := z) D a (readN D x) = x := by
  obtain ⟨b,sc,eq⟩ := (capN_chart row D a x valid).mp edge
  have small := read_valid_of_chart row D ha valid sc eq
  refine ⟨small,?_⟩
  have wt := pos_expand D b (readN D x) small
  rw [eq] at wt
  have side : decide (a.val < pos p n D.lengths z (readN D x)) = b := by
    cases b <;> simp [sideCondition] at wt sc ⊢ <;> omega
  simpa only [inflateN,side] using eq

theorem noncap_image {I : Items e} (row : Row p n e z) (D : Deletion e I)
    {a : Fin (L40EEQ.rk p n e z + 1)} (ha : QVx.C a I ∈ overts par p n e z) (y : MVx p.length n.length D.lengths.length)
    (hy : cutValid par p n D.lengths z y = true) : capE p n e z a I (inflateN (z := z) D a y) = true := by
  apply (capN_chart row D a _ (valid_inflate row D ha y hy)).mpr
  refine ⟨decide (a.val < pos p n D.lengths z y),?_,by rw [read_inflate]⟩
  rw [pos_inflate D _ y hy]
  have odd := (pos_odd hy).1
  have ao := (cap_facts.mp ha).1
  by_cases left : pos p n D.lengths z y ≤ a.val
  · simp [sideCondition,inflatePos,left,left.not_gt]
  · have right : a.val < pos p n D.lengths z y := by omega
    simp [sideCondition,inflatePos,left,right]; omega

def prefixVerts (par : ℕ) (p n e z : List ℕ) (a : ℕ) := (overts par p n e z).filter (fun x => before a x = true)

theorem mem_prefix {a} {x : Vertex p n e z} :
    x ∈ prefixVerts par p n e z a ↔ x ∈ overts par p n e z ∧ before a x = true := Finset.mem_filter

theorem prefix_initial (p n e z : List ℕ) (a : ℕ) :
    Initial (baseVerts par p n e z) (overts par p n e z) capRank (prefixVerts par p n e z a) := by
  refine ⟨?_,fun _ h => (mem_prefix.mp h).1,?_⟩
  · intro x hx
    obtain ⟨valid,base⟩ := mem_base.mp hx
    refine mem_prefix.mpr ⟨valid,?_⟩
    cases x with
    | N => rfl
    | C => contradiction
  · intro x hx xb y hy lt
    obtain ⟨xv,past⟩ := mem_prefix.mp hx
    apply mem_prefix.mpr
    refine ⟨hy,?_⟩
    cases y with
    | N => rfl
    | C b J =>
      cases x with
      | N => exact (xb (mem_base.mpr ⟨xv,rfl⟩)).elim
      | C c H =>
        have hc : c.val < a := of_decide_eq_true past
        have h := (capRank_lt_iff hy xv).mp lt
        exact decide_eq_true (by omega : b.val < a)

theorem mem_outer {a : Fin (L40EEQ.rk p n e z+1)} {I : Items e} {x : Vertex p n e z} :
    x ∈ outerVerts par a I ↔ x ∈ preNeighbours par a I ∧ ¬ insideV a.val I x := by
  classical
  exact Finset.mem_filter

theorem outer_N {a : Fin (L40EEQ.rk p n e z+1)} {I : Items e} {x : MVx p.length n.length e.length} :
    QVx.N x ∈ outerVerts par a I ↔ cutValid par p n e z x = true ∧ capE p n e z a I x = true := by
  rw [mem_outer,mem_preN]
  constructor
  · exact fun h => ⟨mem_qv.mp h.1.1,h.1.2.2.2⟩
  · intro ⟨valid,edge⟩
    have hv : QVx.N x ∈ overts par p n e z := mem_qv.mpr valid
    exact ⟨⟨hv,Or.inl (mem_base.mpr ⟨hv,rfl⟩),by simp,edge⟩,id⟩

theorem outer_C {a b : Fin (L40EEQ.rk p n e z+1)} {I J : Items e} (ha : QVx.C a I ∈ overts par p n e z)
    (D : Deletion e I) :
    QVx.C b J ∈ outerVerts par a I ↔ QVx.C b J ∈ overts par p n e z ∧ b.val < a.val ∧
      ∃ side : Bool, sideCondition a.val (capU e I) (beta e b J) side ∧
        expandItems D side (D.read J) = J := by
  rw [mem_outer,mem_preN]
  constructor
  · rintro ⟨⟨hb,base | rank,_,edge⟩,outside⟩
    · exact Bool.noConfusion (mem_base.mp base).2
    obtain early | same := (capRank_lt_iff hb ha).mp rank
    · refine ⟨hb,early,?_⟩
      rcases (capcap_iff ..).mp edge with inside | contains | dis
      · exact (outside inside).elim
      · exact ⟨true,contains.2.1,(item_agrees D J true).mpr contains.2.2.2⟩
      · obtain ⟨bounds,items⟩ := dis
        have bg : a.val < beta e a I := by unfold beta; omega
        exact ⟨false,by change beta e b J ≤ a.val; omega,(item_agrees D J false).mpr items⟩
    · rcases (capcap_iff ..).mp edge with inside | contains | dis
      · exact (outside inside).elim
      · have ending := contains.2.1
        unfold beta at ending
        omega
      · have bounds := dis.1
        unfold beta at bounds
        omega
  · rintro ⟨hb,early,side,sc,agree⟩
    have prev := (capRank_lt_iff hb ha).mpr (Or.inl early)
    refine ⟨⟨hb,Or.inr prev,fun eq => (lt_irrefl _) (eq ▸ prev),?_⟩,fun h => early.not_ge h.1⟩
    apply (capcap_iff ..).mpr
    cases side with
    | false => exact Or.inr (Or.inr ⟨Or.inr sc,(item_agrees D J false).mp agree⟩)
    | true => exact Or.inr (Or.inl ⟨early.le,sc,Or.inl early,(item_agrees D J true).mp agree⟩)

theorem lift_mem_outer {I : Items e} (row : Row p n e z) (D : Deletion e I)
    {a : Fin (L40EEQ.rk p n e z+1)} (ha : QVx.C a I ∈ overts par p n e z)
    {x : Vertex p n D.lengths z} (hx : x ∈ prefixVerts par p n D.lengths z a) :
    liftVertex D a x ∈ outerVerts par a I := by
  obtain ⟨small,earlier⟩ := mem_prefix.mp hx
  cases x with
  | N v => exact outer_N.mpr ⟨valid_inflate row D ha v (mem_qv.mp small),noncap_image row D ha v (mem_qv.mp small)⟩
  | C b J =>
    have ba : b.val < a.val := of_decide_eq_true earlier
    have rank := rank_delete (p := p) (n := n) (z := z) D
    obtain ⟨bo,bb,eo,eb,wide⟩ := cap_facts.mp small
    obtain ⟨ao,_,_,_,_⟩ := cap_facts.mp ha
    have ev : capU e I % 2 = 0 := by rw [capU_mass]; exact mass_even row _
    change QVx.C (upStart D b) (upItems D a b.val J) ∈ outerVerts par a I
    rw [outer_C ha D]
    change (_ ∧ b.val < a.val ∧ _)
    let side := decide (a.val < beta D.lengths b.val J)
    have ending := end_expand D a.val b.val J
    refine ⟨cap_facts.mpr ?_,ba,side,?_,?_⟩
    · change b.val % 2 = par ∧ b.val ≤ _ ∧ beta e b.val _ % 2 = par ∧ beta e b.val _ ≤ _ ∧ 2 ≤ _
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

theorem cap_preimage {I : Items e} (row : Row p n e z) (D : Deletion e I)
    {a b : Fin (L40EEQ.rk p n e z+1)} (ha : QVx.C a I ∈ overts par p n e z) {J : Items e}
    (hx : QVx.C b J ∈ outerVerts par a I) : ∃ x ∈ prefixVerts par p n D.lengths z a.val, liftVertex D a.val x = .C b J := by
  obtain ⟨hb,early,side,sc,agree⟩ := (outer_C ha D).mp hx
  have weight := capU_expand D side (D.read J)
  rw [agree] at weight
  have rank := rank_delete (p := p) (n := n) (z := z) D
  obtain ⟨ao,_,_,ae,_⟩ := cap_facts.mp ha
  obtain ⟨bo,_,eo,be,wide⟩ := cap_facts.mp hb
  have ev : capU e I % 2 = 0 := by rw [capU_mass]; exact mass_even row _
  have shr : a.val+2 ≤ L40EEQ.rk p n D.lengths z := by unfold beta at ae; omega
  let k : Fin (L40EEQ.rk p n D.lengths z+1) := ⟨b.val,by omega⟩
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
  refine ⟨.C k (D.read J),mem_prefix.mpr ⟨cap_facts.mpr ?_,decide_eq_true early⟩,?_⟩
  · have evenRead := cap_even (row_delete row D ha) (D.read J)
    change b.val % 2 = par ∧ b.val ≤ _ ∧ beta D.lengths b.val (D.read J) % 2 = par ∧
      beta D.lengths b.val (D.read J) ≤ _ ∧ 2 ≤ _
    cases side <;> simp only [sideCondition,beta,Bool.false_eq_true,if_false,if_true] at *
    all_goals omega
  · change QVx.C b (expandItems D (decide (a.val < beta D.lengths b.val (D.read J))) (D.read J)) = _
    rw [decideSide,agree]

theorem edge_iff (row : Row p n e z) {x y : MVx p.length n.length e.length}
    (hx : cutValid par p n e z x = true) (hy : cutValid par p n e z y = true) :
    nadj p n e z x y = true ↔ cutRel p n e z x y ∨ cutRel p n e z y x := by
  have pp : BASEMSAux.Pos p := fun l hl => by have := row.1 l hl; omega
  have pn : BASEMSAux.Pos n := fun l hl => by have := row.2.1 l hl; omega
  have pe : BASEMSAux.Pos e := fun l hl => (row.2.2.1 l hl).2
  have mono {l : List ℕ} (hp : BASEMSAux.Pos l) (s t : Fin l.length → Option Bool)
      (u v : Fin e.length → Option Bool) (st : incl s t = true ∧ incl u v = true) :
      lsize l s + lsize e u + 1 ≤ lsize l t + lsize e v + 1 :=
    Nat.add_le_add_right (Nat.add_le_add (BASEMSAux.size_inc l hp s t (of_decide_eq_true st.1)).1
      (BASEMSAux.size_inc e pe u v (of_decide_eq_true st.2)).1) 1
  cases x <;> cases y <;> try contradiction
  all_goals simp only [cutValid,isOVx,Bool.and_eq_true,decide_eq_true_eq] at hx hy
  all_goals simp only [nadj,L40EEQ.nrule,cutRel,pos,Bool.or_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,Bool.false_eq_true,false_or,or_false]
  case F.F s u t v =>
    have h := mono pp s t u v
    have k := mono pp t s v u
    unfold levF
    grind
  case T.T s u t v =>
    have h := mono pn s t u v
    have k := mono pn t s v u
    unfold levT at *
    grind
  all_goals constructor <;> rintro ⟨h,d⟩ <;> exact ⟨by omega,d⟩

theorem rel_inflate {I : Items e} (D : Deletion e I) (a : ℕ)
    {x y : MVx p.length n.length D.lengths.length}
    (hx : cutValid par p n D.lengths z x = true) (hy : cutValid par p n D.lengths z y = true) :
    cutRel p n e z (inflateN (z := z) D a x) (inflateN (z := z) D a y) ↔ cutRel p n D.lengths z x y := by
  have xx := pos_inflate D a x hx
  have yy := pos_inflate D a y hy
  have lt := inflate_lt a (capU e I) (pos p n D.lengths z x) (pos p n D.lengths z y)
  have le := inflate_le a (capU e I) (pos p n D.lengths z x) (pos p n D.lengths z y)
  rw [← xx,← yy] at lt le
  cases x <;> cases y <;> try contradiction
  case F.F s u t v =>
    simp only [inflateN,expandN,cutRel] at lt ⊢
    rw [lt]
    apply and_congr_right
    intro h
    apply and_congr_right
    intro _
    exact incl_extend D u v Prod.fst _ _ (by simp only [bool_decision]; omega)
  case T.T s u t v =>
    simp only [inflateN,expandN,cutRel] at lt ⊢
    rw [lt]
    apply and_congr_right
    intro h
    apply and_congr_right
    intro _
    exact incl_extend D v u Prod.snd _ _ (by simp; omega)
  case F.T s u t v =>
    simp only [inflateN,expandN,cutRel] at le ⊢
    rw [le]
    apply and_congr_right
    intro h
    exact disj_extend D u v _ _ (by simp; omega)
  case T.F => rfl

theorem edge_inflate {I : Items e} (row : Row p n e z) (D : Deletion e I)
    {a : Fin (L40EEQ.rk p n e z + 1)} (ha : QVx.C a I ∈ overts par p n e z)
    {x y : MVx p.length n.length D.lengths.length} (hx : cutValid par p n D.lengths z x = true)
    (hy : cutValid par p n D.lengths z y = true) :
    nadj p n e z (inflateN (z := z) D a.val x) (inflateN (z := z) D a.val y) = true ↔
      nadj p n D.lengths z x y = true := by
  rw [edge_iff row (valid_inflate row D ha x hx) (valid_inflate row D ha y hy),
    edge_iff (row_delete row D ha) hx hy,rel_inflate D a.val hx hy,rel_inflate D a.val hy hx]

theorem capN_lift {I : Items e} (row : Row p n e z) (D : Deletion e I) {a b : ℕ} (ba : b < a)
    (J : Items D.lengths) (x : MVx p.length n.length D.lengths.length)
    (valid : cutValid par p n D.lengths z x = true) (big : cutValid par p n e z (inflateN (z := z) D a x) = true) :
    capE p n e z b (upItems D a b J) (inflateN (z := z) D a x) = true ↔ capE p n D.lengths z b J x = true := by
  have fixed : inflatePos a (capU e I) b = b := if_pos ba.le
  have leB (q : ℕ) : inflatePos a (capU e I) q ≤ b ↔ q ≤ b := by
    simpa only [fixed] using inflate_le a (capU e I) q b
  rw [capN_lr _ _ _ big,capN_lr _ _ _ valid,pos_inflate D a x valid,end_expand,leB,inflate_le]
  apply or_congr
  · apply and_congr_right
    intro le
    have lr : decide (a < pos p n D.lengths z x) = false := decide_eq_false (by omega)
    cases x <;> simp only [inflateN,expandN,upItems,leftOK,lr,Bool.not_false]
    all_goals first | rw [avoids_pad D _ _ _ _ _ (by simp)] | rw [half_pad D _ _ _ _ (by simp)]
  · apply and_congr_right
    intro le
    have sb : decide (a < beta D.lengths b J) = true →
        decide (a < pos p n D.lengths z x) = true := by simp only [bool_decision]; omega
    have sd : ¬ (decide (a < beta D.lengths b J) = true ∧ (!decide (a < pos p n D.lengths z x)) = true) := by
      intro h
      simpa [sb h.1] using h.2
    cases x <;> simp only [inflateN,expandN,upItems,rightOK]
    all_goals first | rw [orient_pad D _ _ _ _ sb] | rw [avoids_pad D _ _ _ _ _ sd]

theorem lift_edge {I : Items e} (row : Row p n e z) (D : Deletion e I)
    {a : Fin (L40EEQ.rk p n e z+1)} (ha : QVx.C a I ∈ overts par p n e z)
    {x y : Vertex p n D.lengths z} (hx : x ∈ prefixVerts par p n D.lengths z a.val)
    (hy : y ∈ prefixVerts par p n D.lengths z a.val) (ne : x ≠ y) :
    eadj p n e z (liftVertex D a.val x) (liftVertex D a.val y) = true ↔ eadj p n D.lengths z x y = true := by
  obtain ⟨xv,xb⟩ := mem_prefix.mp hx
  obtain ⟨yv,yb⟩ := mem_prefix.mp hy
  cases x <;> cases y
  case N.N => exact edge_inflate row D ha (mem_qv.mp xv) (mem_qv.mp yv)
  case N.C => exact capN_lift row D (of_decide_eq_true yb) _ _ (mem_qv.mp xv) (valid_inflate row D ha _ (mem_qv.mp xv))
  case C.N => exact capN_lift row D (of_decide_eq_true xb) _ _ (mem_qv.mp yv) (valid_inflate row D ha _ (mem_qv.mp yv))
  case C.C => exact capcap_lift D (of_decide_eq_true xb) (of_decide_eq_true yb) _ _
end Collapse

theorem outer_collapse {p n e z} (row : Row p n e z)
    (ih : ∀ t : List ℕ, t.length < e.length → Row p n t z → Stages par p n t z)
    {a : Fin (L40EEQ.rk p n e z + 1)} {I : Items e} (ha : QVx.C a I ∈ overts par p n e z) :
    CMdim (flag (outerVerts par a I) (eadj p n e z)) (rowDim par p n e z - (support I).card) := by
  classical
  let D := deleteSupport I
  let U := outerVerts par a I
  let T := prefixVerts par p n D.lengths z a.val
  let g := liftVertex (p := p) (n := n) (z := z) D a.val
  have surj : ∀ x ∈ U, ∃ y ∈ T, g y = x := by
    intro x hx
    cases x with
    | N x =>
      obtain ⟨xv,nadj⟩ := outer_N.mp hx
      obtain ⟨sv,eq⟩ := noncap_preimage row D ha x xv nadj
      exact ⟨.N (readN D x),mem_prefix.mpr ⟨mem_qv.mpr sv,rfl⟩,congrArg QVx.N eq⟩
    | C b J => exact cap_preimage row D ha hx
  let f (x : Vertex p n e z) : Vertex p n D.lengths z :=
    if h : x ∈ U then (surj x h).choose else .N (.F (fun _ => none) (fun _ => none))
  have fg {x} (h : x ∈ U) : f x ∈ T ∧ g (f x) = x := by simpa [f,h] using (surj x h).choose_spec
  have back (x) (h : x ∈ T) : g x ∈ U := lift_mem_outer row D ha h
  have card := D.card
  have non := Finset.card_pos.mpr (cap_support_nonempty ha)
  have cm := ih D.lengths (by omega) (row_delete row D ha) T (prefix_initial ..)
  have dimEq : rowDim par p n e z - (support I).card = rowDim par p n D.lengths z := by unfold rowDim; omega
  rw [dimEq]
  apply flag_chart f g (fun _ h => (fg h).1) back (fun _ h => (fg h).2)
    (fun x hx => lift_inj D a.val ((fg (back x hx)).2)) _ cm
  intro x hx y hy ne
  have xn := fg hx
  have yn := fg hy
  have nq : f x ≠ f y := fun eq => ne (xn.2.symm.trans ((congrArg g eq).trans yn.2))
  have edges : eadj p n e z (g (f x)) (g (f y)) = true ↔ eadj p n D.lengths z (f x) (f y) = true :=
    lift_edge row D ha xn.1 yn.1 nq
  rwa [xn.2,yn.2] at edges

theorem stages (cut : ∀ p n e z, Row p n e z → CutOdd par p n e z) {p n e z} (row : Row p n e z) : Stages par p n e z := by
  intro S hs
  apply stage_of_factors (cut _ _ _ _ row) _ S hs
  intro a I ha
  exact ⟨inner_cm row ha, outer_collapse row (fun t ht row' => stages cut row') ha⟩
termination_by e.length

theorem full (cut : ∀ p n e z, Row p n e z → CutOdd par p n e z) {p n e z} (row : Row p n e z) : CMdim (QON par p n e z) (rowDim par p n e z) := by
  rw [← flag_qms]
  exact stages cut row _ ⟨Finset.filter_subset ..,Finset.Subset.rfl,fun _ _ _ _ h _ => h⟩

theorem of_cut (cut : ∀ (par : ℕ), par ≤ 1 → ∀ p n e z, Row p n e z → CutOdd par p n e z) :
    L40ONC.ROWSMS := by
  intro par hpar p n e z h
  obtain ⟨po,no,pe,ne,nz,odd,_,_⟩ := h
  have row : Row p n e z := ⟨po,no,pe,ne,odd,nz⟩
  have hcm := full (cut par hpar) row
  rcases (show par = 0 ∨ par = 1 by omega) with rfl | rfl <;>
    simpa [CMdim,rowDim,L40ONC.onDim] using hcm

section ClosedCuts

open EEQAux (Cell Key Palette Tint active foK toK peK atKey atKey_smaller paletteSize
  permitsOdd allTints tint allowed allowed_F allowed_T readLab writeLab fitsLab
  enc dec enc_dec dec_enc write_inc read_write write_fits write_live live capF capT
  pe_slots odd_slots box mixedEdge box_cm cellPos positive_cell pull_chart graded_cover glue_chart_sets)
open CMADMAux (enumOrder orderComplex)
open BASEMSAux (Lab)

def cutEdge {a b c} : MVx a b c → MVx a b c → Bool
  | .F s u, .F t v | .T s u, .T t v =>
      (incl s t && incl u v) || (incl t s && incl v u)
  | .F _ u, .T _ v | .T _ v, .F _ u => disj u v
  | _, _ => false

def form {a b c} (I : Finset (Fin a)) : MVx a b c → Prop
  | .F s _ => I ⊆ readLab s ∧ (readLab s).card % 2 = 1
  | .T t v => (readLab t).card % 2 = 0 ∧ live t v
  | .D .. => False

noncomputable def nodes {a b c} (P : Palette a b c) (I : Finset (Fin a)) : Finset (MVx a b c) := by
  classical exact Finset.univ.filter (fun x : MVx a b c => form I x ∧ allowed P x)

private noncomputable abbrev chartK {a b c} (P : Palette a b c) (I : Finset (Fin a)) :=
  flag (nodes P I) cutEdge

private theorem node_iff {a b c} {P : Palette a b c} {I} {x} :
    x ∈ nodes P I ↔ form I x ∧ allowed P x := by classical simp [nodes]

def fr (r k : ℕ) := (r-k + (1-k%2))/2 + k%2
def degree {a b c} (P : Palette a b c) (I : Finset (Fin a)) : ℤ :=
  (fr (active P foK).card I.card : ℤ) + (((active P toK).card/2 : ℕ) : ℤ) +
    ((active P peK).card : ℤ) - 1

private theorem agree_tint {a b c} {x y : MVx a b c} (edge : cutEdge x y = true)
    (i : Key a b c) {k l : Tint} (hk : tint x i = some k) (hl : tint y i = some l) : k = l := by
  have same {m : ℕ} (s t : Lab m) (j : Fin m) (f : Bool → Tint)
      (hi : incl s t = true ∨ incl t s = true) (h : (s j).map f = some k) (h' : (t j).map f = some l) : k = l := by
    rcases hi with hi | hi
    all_goals rcases (of_decide_eq_true hi : ∀ _, _) j with a | a
    all_goals first | (rw [a] at h; contradiction) | (rw [a] at h'; contradiction)
                    | (rw [a] at h; exact Option.some.inj (h.symm.trans h')) | (rw [a] at h'; exact Option.some.inj (h.symm.trans h'))
  cases x <;> cases y <;> simp only [cutEdge,Bool.or_eq_true,Bool.and_eq_true,Bool.false_eq_true] at edge
  all_goals cases i with
    | inl j =>
      simp only [tint,reduceCtorEq] at hk hl
      all_goals apply same _ _ j _ _ hk hl; tauto
    | inr j =>
      cases j with
      | inl j =>
        simp only [tint,reduceCtorEq] at hk hl
        all_goals apply same _ _ j _ _ hk hl; tauto
      | inr j =>
        simp only [tint,reduceCtorEq] at hk hl
        all_goals first
        | (apply same _ _ j _ _ hk hl; tauto)
        | (rcases (of_decide_eq_true edge : ∀ _, _) j with h | h <;> simp_all)

private theorem chart_mem {a b c} {P : Palette a b c} {I C} :
    C ∈ chartK P I ↔ (∀ x ∈ C, form I x) ∧
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → cutEdge x y = true) ∧ ∀ x ∈ C, allowed P x := by
  rw [mem_flag]
  simp only [Finset.subset_iff,node_iff]
  grind

private theorem splitK {a b c} (P : Palette a b c) (I) (i) (k : Tint) (hk : k ∈ P i) :
    chartK P I = chartK (atKey P i {k}) I ∪ chartK (atKey P i ((P i).erase k)) I := by
  ext C
  simp only [Finset.mem_union,chart_mem]
  constructor
  · rintro ⟨forms,edges,ok⟩
    by_cases hit : ∃ x ∈ C, tint x i = some k
    · obtain ⟨x,hx,hk'⟩ := hit
      refine Or.inl ⟨forms,edges,?_⟩
      intro y hy j l h
      by_cases eq : j = i
      · subst j
        have hl : k = l := by
          by_cases he : x = y
          · subst y; exact Option.some.inj (hk'.symm.trans h)
          · exact agree_tint (edges _ hx _ hy he) i hk' h
        simp [atKey,hl]
      · simpa [atKey,eq] using ok y hy j l h
    · refine Or.inr ⟨forms,edges,?_⟩
      intro y hy j l h
      by_cases eq : j = i
      · subst j
        simp only [atKey,ite_true,Finset.mem_erase]
        exact ⟨fun e => hit ⟨y,hy,by simpa [e] using h⟩,ok y hy i l h⟩
      · simpa [atKey,eq] using ok y hy j l h
  · rintro (⟨forms,edges,ok⟩ | ⟨forms,edges,ok⟩)
    all_goals refine ⟨forms,edges,fun x hx j l h => ?_⟩
    all_goals have v := ok x hx j l h
    all_goals by_cases eq : j = i
    all_goals first | (simpa [atKey,eq] using v) | (subst j; simp [atKey] at v; simp_all)

private theorem meetK {a b c} (P : Palette a b c) (I) (i) (k : Tint) :
    chartK (atKey P i {k}) I ∩ chartK (atKey P i ((P i).erase k)) I = chartK (atKey P i ∅) I := by
  ext C
  simp only [Finset.mem_inter,chart_mem]
  have both x : allowed (atKey P i {k}) x ∧ allowed (atKey P i ((P i).erase k)) x ↔ allowed (atKey P i ∅) x := by
    unfold allowed
    constructor
    · rintro ⟨l,r⟩ j v h
      have hl := l j v h
      have hr := r j v h
      by_cases eq : j = i <;> simp_all [atKey]
    · intro old
      constructor <;> intro j v h <;> have hl := old j v h
      all_goals by_cases eq : j = i <;> simp_all [atKey]
  grind

private theorem active_erase {a b c m} (P : Palette a b c) (f : Fin m → Key a b c)
    (hf : Function.Injective f) (j : Fin m) :
    active (atKey P (f j) ∅) f = (active P f).erase j := by
  ext k
  by_cases eq : k = j <;> simp [active,atKey,eq,hf.eq_iff]

private theorem degree_blank {a b c} (P : Palette a b c) (I) (i : Key a b c) :
    degree P I - 1 ≤ degree (atKey P i ∅) I := by
  unfold degree fr
  have other {m : ℕ} (f : Fin m → Key a b c) (h : ∀ j, f j ≠ i) :
      active (atKey P i ∅) f = active P f := by simp [active,atKey,h]
  have low {m : ℕ} (S : Finset (Fin m)) (j) : S.card ≤ (S.erase j).card+1 := by
    by_cases h : j ∈ S
    · exact (Finset.card_erase_add_one h).ge
    · simp [Finset.erase_eq_of_notMem h]
  cases i with
  | inl j =>
    rw [active_erase P foK Sum.inl_injective j,other toK (by simp [toK]),other peK (by simp [peK])]
    have := low (active P foK) j
    omega
  | inr k =>
    cases k with
    | inl j =>
      rw [active_erase P toK (Sum.inr_injective.comp Sum.inl_injective) j,other foK (by simp [foK]),other peK (by simp [peK])]
      have := low (active P toK) j
      omega
    | inr j =>
      rw [active_erase P peK (Sum.inr_injective.comp Sum.inr_injective) j,other foK (by simp [foK]),other toK (by simp [toK])]
      have := low (active P peK) j
      omega

private theorem thin_palette {a b c} (I : Finset (Fin a)) (eligible : Key a b c → Prop)
    (H : Palette a b c → Prop)
    (closed : ∀ P, H P → ∀ i, eligible i → 1 < (P i).card → ∀ s ⊆ P i, H (atKey P i s))
    (fixed : ∀ P, H P → (∀ i, eligible i → (P i).card ≤ 1) → CMdim (chartK P I) (degree P I))
    (P : Palette a b c) (legal : H P) : CMdim (chartK P I) (degree P I) := by
  classical
  by_cases done : ∀ i, eligible i → (P i).card ≤ 1
  · exact fixed P legal done
  push_neg at done
  obtain ⟨i,eli,hi⟩ := done
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (by omega : 0 < (P i).card)
  have singleton : {k} ⊂ P i := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.singleton_subset_iff.mpr hk,fun eq => by rw [← eq,Finset.card_singleton] at hi; omega⟩
  have er := Finset.erase_ssubset hk
  have left : ((P i).erase k).Nonempty := Finset.card_pos.mp (by have := Finset.card_erase_add_one hk; omega)
  have smaller (s : Finset Tint) (h : s ⊂ P i) : CMdim (chartK (atKey P i s) I) (degree (atKey P i s) I) :=
    thin_palette I eligible H closed fixed _ (closed P legal i eli hi s h.le)
  have size (s : Finset Tint) (h : s.Nonempty) : degree (atKey P i s) I = degree P I := by
    have eq (j) : (atKey P i s j).Nonempty ↔ (P j).Nonempty := by
      by_cases ji : j = i <;> simp [atKey,ji,h,show (P i).Nonempty from ⟨k,hk⟩]
    simp only [degree,active,eq]
  have l := smaller {k} singleton
  have r := smaller ((P i).erase k) er
  rw [size _ (Finset.singleton_nonempty _)] at l
  rw [size _ left] at r
  exact glue_chart_sets inferInstance _ _ _ _ _ _ (splitK P I i k hk) (meetK P I i k)
    l r (smaller ∅ (Finset.empty_ssubset.mpr ⟨k,hk⟩)) (degree_blank P I i)
termination_by paletteSize P
decreasing_by exact atKey_smaller P i s h

def fibre {a c} (A : Cell a c) (I : Finset (Fin a)) :=
  Finset.univ.filter fun t : Cell a c => t ≤ A ∧ I ⊆ t.1 ∧ t.1.card % 2 = 1

private theorem fibre_odd {a c} (A : Cell a c) (I : Finset (Fin a))
    (sub : I ⊆ A.1) (odd : I.card % 2 = 1) :
    @CMdim _ (enumOrder _) (orderComplex (fibre A I))
      ((((A.1.card-I.card)/2 : ℕ) : ℤ) + (A.2.card : ℤ)) := by
  classical
  let R : Cell a c := (A.1 \ I,A.2)
  let Z : Cell a c := (∅,∅)
  let K := insert Z (cellPos R)
  have rep (t : Cell a c) : t ∈ K ↔ t ≤ R ∧ t.1.card % 2 = 0 := by
    simp only [K,Finset.mem_insert,cellPos,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro (rfl|⟨le,ev,_⟩)
      · exact ⟨⟨Finset.empty_subset _,Finset.empty_subset _⟩,rfl⟩
      · exact ⟨le,ev⟩
    · rintro ⟨le,ev⟩
      by_cases h : t.1.Nonempty ∨ t.2.Nonempty
      · exact Or.inr ⟨le,ev,h⟩
      · simp only [Finset.nonempty_iff_ne_empty,not_or,not_not] at h
        exact Or.inl (Prod.ext h.1 h.2)
  have cc := CMADMAux.CMdim_adjoin_min (enumOrder _) (A := cellPos R) Z (by
    intro x hx
    apply lt_of_le_of_ne (show Z ≤ x from ⟨Finset.empty_subset _,Finset.empty_subset _⟩)
    intro eq
    obtain ⟨_,_,non⟩ := (Finset.mem_filter.mp hx).2
    rw [← eq] at non
    simp [Z] at non) (positive_cell R (enumOrder _))
  have cm : @CMdim _ (enumOrder _) (orderComplex K)
      ((((A.1.card-I.card)/2 : ℕ) : ℤ) + (A.2.card : ℤ)) := by
    convert cc using 1 <;> dsimp [R] <;> rw [Finset.card_sdiff_of_subset sub] <;> omega
  let down (t : Cell a c) : Cell a c := (t.1 \ I,t.2)
  have elem (x : Cell a c) (h : x ∈ fibre A I) := (Finset.mem_filter.mp h).2
  apply pull_chart (enumOrder _) (enumOrder _) _ K down _ _ _ cm
  · intro x hx
    obtain ⟨le,contains,par⟩ := elem x hx
    apply (rep _).mpr
    exact ⟨⟨Finset.sdiff_subset_sdiff le.1 (Finset.Subset.rfl),le.2⟩,by
      change (x.1 \ I).card % 2 = 0; rw [Finset.card_sdiff_of_subset contains]
      have := Finset.card_le_card contains; omega⟩
  · intro y hy
    obtain ⟨le,ev⟩ := (rep y).mp hy
    have sep : Disjoint y.1 I := Finset.disjoint_left.mpr fun i hi => (Finset.mem_sdiff.mp (le.1 hi)).2
    have card := Finset.card_union_of_disjoint sep
    refine ⟨(y.1 ∪ I,y.2),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,Finset.subset_union_right,?_⟩,?_⟩
    · exact ⟨Finset.union_subset (le.1.trans Finset.sdiff_subset) sub,le.2⟩
    · change (y.1 ∪ I).card % 2 = 1; omega
    · refine Prod.ext ?_ rfl
      change (y.1 ∪ I) \ I = y.1
      ext i
      have hh : i ∈ y.1 → i ∉ I := fun hi => Finset.disjoint_left.mp sep hi
      simp only [Finset.mem_sdiff,Finset.mem_union]; tauto
  · intro x hx y hy
    have inc := (elem y hy).2.1
    change ((x.1 \ I) ⊆ (y.1 \ I) ∧ x.2 ⊆ y.2) ↔ x.1 ⊆ y.1 ∧ x.2 ⊆ y.2
    apply and_congr_left
    intro _
    constructor
    · intro h i hi
      by_cases v : i ∈ I
      · exact inc v
      · exact (Finset.mem_sdiff.mp (h (Finset.mem_sdiff.mpr ⟨hi,v⟩))).1
    · intro h; exact Finset.sdiff_subset_sdiff h Finset.Subset.rfl

private theorem rect_mem {a b c} (P : Palette a b c) (I : Finset (Fin a))
    (bd : ∀ i, (P i).card ≤ 1) (x : EEQAux.PairV a b c) :
    enc P x ∈ nodes P I ↔ x ∈ box (fibre (capF P) I) (cellPos (capT P)) := by
  rw [node_iff]
  cases x with
  | inl s =>
    simp only [enc,form,read_write,allowed_F,write_fits bd,box,Finset.inl_mem_disjSum,
      fibre,Finset.mem_filter,Finset.mem_univ,true_and]
    change _ ↔ (s.1 ⊆ _ ∧ s.2 ⊆ _) ∧ _; tauto
  | inr t =>
    simp only [enc,form,read_write,write_live,allowed_T,write_fits bd,box,Finset.inr_mem_disjSum,
      cellPos,Finset.mem_filter,Finset.mem_univ,true_and]
    change _ ↔ (t.1 ⊆ _ ∧ t.2 ⊆ _) ∧ _; tauto

private theorem rect_edge {a b c} (P : Palette a b c) (I : Finset (Fin a))
    (bd : ∀ i, (P i).card ≤ 1) (x y : EEQAux.PairV a b c)
    (hx : enc P x ∈ nodes P I) (hy : enc P y ∈ nodes P I) :
    cutEdge (enc P x) (enc P y) = true ↔ mixedEdge (capF P) (capT P) False x y = true := by
  have mix (s : Cell a c) (t : Cell b c) (hs : enc P (.inl s) ∈ nodes P I)
      (ht : enc P (.inr t) ∈ nodes P I) :
      disj (writeLab P peK s.2) (writeLab P peK t.2) = true := by
    have lu := (write_fits bd ..).mp ((allowed_F ..).mp (node_iff.mp hs).2).2
    have lv := (write_fits bd ..).mp ((allowed_T ..).mp (node_iff.mp ht).2).2
    apply decide_eq_true
    intro j
    by_cases use : j ∈ s.2
    · have no : j ∉ t.2 := fun h => Finset.disjoint_left.mp (pe_slots bd).1 (lu use) (lv h)
      simp [writeLab,no]
    · simp [writeLab,use]
  cases x <;> cases y
  case inl.inl s t =>
    simp only [enc,mixedEdge,cutEdge,EEQAux.cellComp,Bool.or_eq_true,Bool.and_eq_true,write_inc,decide_eq_true_eq]
    rfl
  case inr.inr s t =>
    simp only [enc,mixedEdge,cutEdge,EEQAux.cellComp,Bool.or_eq_true,Bool.and_eq_true,write_inc,decide_eq_true_eq]
    rfl
  case inl.inr s t => simp [enc,mixedEdge,cutEdge,mix s t hx hy]
  case inr.inl t s => simp [enc,mixedEdge,cutEdge,mix s t hy hx]

private def rearOnly {a b c} (P : Palette a b c) :=
  ∀ j v, v ∈ P (peK j) → v.1 = true

private theorem fixed_leaf {a b c} (P : Palette a b c) (I : Finset (Fin a))
    (legal : permitsOdd P) (bd : ∀ i, (P i).card ≤ 1) (sub : I ⊆ active P foK)
    (mode : I.card % 2 = 1 ∨ (I = active P foK ∧ rearOnly P)) :
    CMdim (chartK P I) (degree P I) := by
  classical
  let A := capF P
  let B := capT P
  have aa : A.1 = active P foK := (odd_slots legal).1
  have bb : B.1 = active P toK := (odd_slots legal).2
  have lc : @CMdim _ (enumOrder _) (orderComplex (fibre A I))
      ((fr (active P foK).card I.card : ℤ) + (A.2.card : ℤ) - 1) := by
    by_cases odd : I.card % 2 = 1
    · have sc : I ⊆ A.1 := aa ▸ sub
      have cm := fibre_odd A I sc odd
      convert cm using 1 <;> simp only [fr,odd,aa] <;> omega
    · obtain ⟨eq,rear⟩ := mode.resolve_left odd
      have emp : fibre A I = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro t ht
        obtain ⟨le,contains,parity⟩ := (Finset.mem_filter.mp ht).2
        have same := Finset.Subset.antisymm (le.1.trans (aa.trans eq.symm).le) contains
        exact odd (by rwa [← same])
      have pe : A.2 = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        rintro i h
        obtain ⟨v,hv⟩ := (Finset.mem_filter.mp h).2
        exact Bool.noConfusion (rear i (false,v) hv)
      have cm := positive_cell ((∅,∅) : Cell a c) (enumOrder _)
      have emp' : cellPos ((∅,∅) : Cell a c) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro t ht
        obtain ⟨le,_,h|h⟩ := (Finset.mem_filter.mp ht).2
        · exact (h.mono le.1).ne_empty rfl
        · exact (h.mono le.2).ne_empty rfl
      rw [emp,pe,← eq]
      rw [emp'] at cm
      convert cm using 1 <;> simp [fr] <;> omega
  have rc := positive_cell B (enumOrder _)
  have cm := box_cm A B False (fibre A I) (cellPos B) (by simp) lc rc
  have re (x) (hx : x ∈ nodes P I) : enc P (dec x) = x := by
    apply enc_dec bd (node_iff.mp hx).2
    rintro s u t v rfl; exact (node_iff.mp hx).1
  have toM (x) (hx : x ∈ nodes P I) := (rect_mem P I bd (dec x)).mp (by rwa [re x hx])
  have sizes : A.2.card + B.2.card = (active P peK).card := by
    have h := Finset.card_union_of_disjoint (pe_slots bd).1
    rw [(pe_slots bd).2] at h
    exact h.symm
  have dim : degree P I = (fr (active P foK).card I.card + (A.2.card : ℤ) - 1) +
      (((B.1.card/2 : ℕ) : ℤ) + (B.2.card : ℤ) - 1) + 1 := by
    rw [bb]; unfold degree; omega
  rw [dim]
  apply @flag_chart _ _ _ _ (enumOrder _) _ _ _ _ _ dec (enc P) toM
    (fun y hy => (rect_mem P I bd y).mpr hy) re (fun x _ => dec_enc P x) _ _ cm
  intro x hx y hy _
  have ed := rect_edge P I bd (dec x) (dec y) (by rwa [re x hx]) (by rwa [re y hy])
  rwa [re x hx,re y hy] at ed

private theorem restrict_legal {a b c} {P : Palette a b c} (legal : permitsOdd P)
    (i) {s : Finset Tint} (sub : s ⊆ P i) : permitsOdd (atKey P i s) := by
  have mono j : atKey P i s j ⊆ P j := by by_cases eq : j = i <;> simp [atKey,eq,sub]
  exact ⟨fun j v h => legal.1 _ _ (mono _ h),fun j v h => legal.2 _ _ (mono _ h)⟩

theorem leaf {a b c} (P : Palette a b c) (I : Finset (Fin a))
    (legal : permitsOdd P) (single : ∀ j, (P (foK j)).card ≤ 1)
    (sub : I ⊆ active P foK) (mode : I.card % 2 = 1 ∨ (I = active P foK ∧ rearOnly P)) :
    CMdim (chartK P I) (degree P I) := by
  let H (Q : Palette a b c) := permitsOdd Q ∧ (∀ j, Q (foK j) = P (foK j)) ∧
    (rearOnly P → rearOnly Q)
  apply thin_palette I (fun _ => True) H _ _ P ⟨legal,fun _ => rfl,id⟩
  · intro Q h i _ big s ss
    have neq (j) : foK j ≠ i := by rintro rfl; have v := single j; rw [← h.2.1 j] at v; omega
    refine ⟨restrict_legal h.1 i ss,fun j => by simpa [atKey,neq j] using h.2.1 j,?_⟩
    intro hr j v hv
    apply h.2.2 hr j v
    by_cases eq : peK j = i
    · rw [eq]; exact ss (by simpa [atKey,eq] using hv)
    · simpa [atKey,eq] using hv
  · intro Q h bd
    have eq : active Q foK = active P foK := by simp only [active,h.2.1]
    exact fixed_leaf Q I h.1 (fun i => bd i trivial) (eq ▸ sub) (mode.imp_right
      fun hm => ⟨hm.1.trans eq.symm,h.2.2 hm.2⟩)

private theorem support_incl {k} {s t : Lab k} (h : incl s t = true) : readLab s ⊆ readLab t := by
  intro j hj
  have ne := (Finset.mem_filter.mp hj).2
  have eq := ((of_decide_eq_true h : ∀ i, s i = none ∨ s i = t i) j).resolve_left ne
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq ▸ ne⟩

private theorem allowed_support {a b c} {P : Palette a b c} {s u} (ok : allowed P (.F s u)) :
    readLab s ⊆ active P foK := by
  intro j hj
  obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp (Finset.mem_filter.mp hj).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,_,((allowed_F ..).mp ok).1 _ _ hv⟩

private def onlyRear {a b c} (P : Palette a b c) : Palette a b c
  | .inl j => P (foK j)
  | .inr (.inl j) => P (toK j)
  | .inr (.inr j) => (P (peK j)).filter (fun v => v.1 = true)

theorem exhausted {a b c} (P : Palette a b c) (I : Finset (Fin a))
    (legal : permitsOdd P) (single : ∀ j, (P (foK j)).card ≤ 1)
    (pe : ∀ j, P (peK j) = Finset.univ) (eq : I = active P foK) (even : I.card % 2 = 0) :
    CMdim (chartK P I) (degree P I) := by
  have sameF : active (onlyRear P) foK = active P foK := rfl
  have rear : rearOnly (onlyRear P) := fun _ _ h => (Finset.mem_filter.mp h).2
  have cm := leaf (onlyRear P) I legal single (eq.trans sameF.symm).le (Or.inr ⟨eq.trans sameF.symm,rear⟩)
  have on (j) : ((onlyRear P) (peK j)).Nonempty :=
    ⟨(true,false),Finset.mem_filter.mpr ⟨pe j ▸ Finset.mem_univ _,rfl⟩⟩
  have act : active (onlyRear P) peK = active P peK := by
    ext j; simp [active,on,pe]
  have d : degree (onlyRear P) I = degree P I := by unfold degree; rw [act]; rfl
  have carr : nodes (onlyRear P) I = nodes P I := by
    ext x
    rw [node_iff,node_iff]
    apply and_congr_right
    intro f
    cases x with
    | D => exact f.elim
    | F s u =>
      have impossible {Q : Palette a b c} (eQ : active Q foK = active P foK) (h : allowed Q (.F s u)) : False := by
        have e := Finset.Subset.antisymm ((allowed_support h).trans (eQ.trans eq.symm).le) f.1
        have h' := f.2
        rw [e] at h'; omega
      exact ⟨fun h => (impossible sameF h).elim,fun h => (impossible rfl h).elim⟩
    | T t v =>
      rw [allowed_T,allowed_T]
      apply and_congr_right
      intro _
      simp [fitsLab,onlyRear,peK]
  simpa only [chartK,carr,d] using cm

private def fSites {a b c} : MVx a b c → Finset (Fin a)
  | .F s _ => readLab s
  | _ => ∅

def front {a b c} : MVx a b c → Bool
  | .F .. => true
  | _ => false

private theorem forced_cover {a b c} (P : Palette a b c) (I : Finset (Fin a))
    (even : I.card % 2 = 0) (W : Finset (Fin a)) (ww : W = active P foK \ I) (wn : W.Nonempty) :
    W.biUnion (fun i => chartK P (I ∪ {i})) = chartK P I := by
  classical
  ext C
  rw [Finset.mem_biUnion,chart_mem]
  constructor
  · rintro ⟨i,_,hc⟩
    obtain ⟨forms,edges,ok⟩ := chart_mem.mp hc
    refine ⟨?_,edges,ok⟩
    intro x hx
    have h := forms x hx
    cases x with
    | F s u => exact ⟨Finset.subset_union_left.trans h.1,h.2⟩
    | T => exact h
    | D => exact h
  · rintro ⟨forms,edges,ok⟩
    let F := C.filter (fun x => front x = true)
    suffices hit : ∃ j ∈ W, ∀ x ∈ F, j ∈ fSites x by
      obtain ⟨j,hj,all⟩ := hit
      refine ⟨j,hj,chart_mem.mpr ⟨?_,edges,ok⟩⟩
      intro x hx
      have h := forms x hx
      cases x with
      | F s u => exact ⟨Finset.union_subset h.1 (Finset.singleton_subset_iff.mpr (all _ (Finset.mem_filter.mpr ⟨hx,rfl⟩))),h.2⟩
      | T => exact h
      | D => exact h
    by_cases fn : F.Nonempty
    · obtain ⟨x,hx,least⟩ := F.exists_min_image (fun x => (fSites x).card) fn
      obtain ⟨xc,xf⟩ := Finset.mem_filter.mp hx
      cases x with
      | T | D => contradiction
      | F s u =>
        have h := forms _ xc
        have neq : I ≠ readLab s := by intro e; have ov := h.2; rw [← e] at ov; omega
        obtain ⟨j,js,ji⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨h.1,neq⟩)
        refine ⟨j,ww ▸ Finset.mem_sdiff.mpr ⟨allowed_support (ok _ xc) js,ji⟩,?_⟩
        intro y hy
        obtain ⟨yc,yf⟩ := Finset.mem_filter.mp hy
        by_cases eq : MVx.F s u = y
        · exact eq ▸ js
        have ed := edges _ xc _ yc eq
        cases y with
        | T | D => contradiction
        | F t v =>
          change ((incl s t && incl u v) || (incl t s && incl v u)) = true at ed
          simp only [Bool.or_eq_true,Bool.and_eq_true] at ed
          rcases ed with inc | inc
          · exact support_incl inc.1 js
          · have eq' := Finset.eq_of_subset_of_card_le (support_incl inc.1) (least _ hy)
            change j ∈ readLab t
            rwa [eq']
    · exact ⟨wn.choose,wn.choose_spec,fun x hx => (fn ⟨x,hx⟩).elim⟩

private theorem cover_charts {V ι : Type} [ord : LinearOrder V] [DecidableEq ι]
    (de : DecidableEq (Finset V)) (S : Finset ι) (hn : S.Nonempty)
    (F : Finset ι → Finset (Finset V)) (d : ℕ → ℤ)
    (meet : ∀ I J, F (I ∪ J) = (letI := de; F I ∩ F J))
    (ranks : ∀ I ⊆ S, I.Nonempty → CMdim (F I) (d I.card))
    (slope : ∀ i, d i - 1 ≤ d (i+1)) :
    CMdim (letI := de; S.biUnion (fun i => F {i})) (d 1) := by
  have eq : de = @Finset.decidableEq V ord.toDecidableEq := Subsingleton.elim _ _
  subst de
  exact graded_cover S hn F d meet ranks slope

private theorem force_cm {a b c} (P : Palette a b c) (I : Finset (Fin a))
    (legal : permitsOdd P) (single : ∀ j, (P (foK j)).card ≤ 1)
    (pe : ∀ j, P (peK j) = Finset.univ) (sub : I ⊆ active P foK) :
    CMdim (chartK P I) (degree P I) := by
  classical
  by_cases odd : I.card % 2 = 1
  · exact leaf P I legal single sub (Or.inl odd)
  have even : I.card % 2 = 0 := by omega
  let W := active P foK \ I
  by_cases wn : W.Nonempty
  · let F (J : Finset (Fin a)) := chartK P (I ∪ J)
    let d (j : ℕ) : ℤ := (fr (active P foK).card (I.card+j) : ℤ) +
      (((active P toK).card/2 : ℕ) : ℤ) + ((active P peK).card : ℤ) - 1
    have meet (J K) : F (J ∪ K) = F J ∩ F K := by
      ext C
      simp only [F,chart_mem,Finset.mem_inter]
      have law (x : MVx a b c) : form (I ∪ (J ∪ K)) x ↔ form (I ∪ J) x ∧ form (I ∪ K) x := by
        cases x <;> simp [form,Finset.union_subset_iff] <;> tauto
      simp only [law]; grind
    have ranks (J : Finset (Fin a)) (js : J ⊆ W) (jn : J.Nonempty) :
        CMdim (F J) (d J.card) := by
      have dis : Disjoint I J := Finset.disjoint_left.mpr fun i hi hj => (Finset.mem_sdiff.mp (js hj)).2 hi
      have card := Finset.card_union_of_disjoint dis
      have small := Finset.card_pos.mpr jn
      have ss : I ∪ J ⊆ active P foK := Finset.union_subset sub (js.trans Finset.sdiff_subset)
      have cm := force_cm P (I ∪ J) legal single pe ss
      simpa only [F,d,degree,card] using cm
    have cm := cover_charts (V := MVx a b c) inferInstance W wn F d meet ranks
      (by intro i; dsimp [d,fr]; omega)
    change CMdim (W.biUnion (fun i => chartK P (I ∪ {i}))) (d 1) at cm
    rw [forced_cover P I even W rfl wn] at cm
    have small := Finset.card_pos.mpr wn
    change 0 < (active P foK \ I).card at small
    rw [Finset.card_sdiff_of_subset sub] at small
    convert cm using 1 <;> dsimp [degree,d,fr] <;> omega
  · have eq : I = active P foK := by
      apply Finset.Subset.antisymm sub
      intro j hj
      by_contra hn
      exact wn ⟨j,Finset.mem_sdiff.mpr ⟨hj,hn⟩⟩
    exact exhausted P I legal single pe eq even
termination_by (active P foK).card - I.card
decreasing_by have := Finset.card_le_card ss; omega

private theorem odd_model (a b c : ℕ) :
    CMdim (chartK (@allTints a b c) ∅)
      ((((a+1)/2 : ℕ) : ℤ) + ((b/2 : ℕ) : ℤ) + (c : ℤ) - 1) := by
  let P := @allTints a b c
  have all (i : Key a b c) : (P i).Nonempty := by
    refine ⟨(false,false),?_⟩
    cases i with
    | inl => simp [P,allTints]
    | inr j => cases j <;> simp [P,allTints]
  let H (Q : Palette a b c) := permitsOdd Q ∧ ∀ j, Q (peK j) = Finset.univ
  change CMdim (chartK P ∅) _
  have cm : CMdim (chartK P ∅) (degree P ∅) := by
    apply thin_palette ∅ (fun i => ∃ j, i = foK j) H
    · intro Q h i eli _ s ss
      obtain ⟨u,rfl⟩ := eli
      exact ⟨restrict_legal h.1 _ ss,fun j => by simpa [atKey,foK,peK] using h.2 j⟩
    · intro Q h bd
      exact force_cm Q ∅ h.1 (fun j => bd _ ⟨j,rfl⟩) h.2 (Finset.empty_subset _)
    · exact ⟨⟨fun i v hv => (Finset.mem_filter.mp hv).2,fun i v hv => (Finset.mem_filter.mp hv).2⟩,fun _ => rfl⟩
  simpa [degree,fr,active,all] using cm

theorem permitted {a b c} (x : MVx a b c) : allowed allTints x := by
  intro i v
  cases i with
  | inl j => cases x <;> simp [tint,allTints] <;> grind
  | inr j => cases j <;> cases x <;> simp [tint,allTints] <;> grind

private theorem nontrivial_label {k m} {s : Lab k} {u : Lab m} (h : (readLab s).card % 2 = 1) :
    live s u := by
  have ne := Finset.card_pos.mp (by omega : 0 < (readLab s).card)
  obtain ⟨j,hj⟩ := ne
  exact Or.inl ⟨j,(Finset.mem_filter.mp hj).2⟩

theorem reserve {p n e z} (row : Row p n e z) : 2 ≤ z.sum := by
  cases z with
  | nil => exact (row.2.2.2.2.2 rfl).elim
  | cons k ks =>
    have h := row.2.2.2.1 k (List.mem_cons_self ..)
    simp only [List.sum_cons]; omega

theorem validF {p n e z} (row : Row p n e z) (hp : par ≤ 1)
    (s : Lab p.length) (u : Lab e.length) :
    cutValid par p n e z (.F s u) = true ↔ (readLab s).card % 2 = 1-par ∧ live s u := by
  have h := EEQAux.size_rank p row.1 s
  change lsize p s % 2 = (readLab s).card % 2 at h
  have eu : lsize e u % 2 = 0 := by simpa using BASEMSAux.size_parity e 0 (fun x hx => (row.2.2.1 x hx).1) u
  have l := EEQAux.live_weight p e (fun x hx => by have := row.1 x hx; omega) (fun x hx => (row.2.2.1 x hx).2) s u
  have ps := BASEMSAux.size_bound p s
  have es := BASEMSAux.size_bound e u
  have rz := reserve row
  rw [numsF,← l]; unfold levF L40EEQ.rk; omega

theorem validT {p n e z} (row : Row p n e z) (hp : par ≤ 1)
    (t : Lab n.length) (v : Lab e.length) :
    cutValid par p n e z (.T t v) = true ↔ (readLab t).card % 2 = par ∧ live t v := by
  have h := EEQAux.size_rank n row.2.1 t
  change lsize n t % 2 = (readLab t).card % 2 at h
  have ev : lsize e v % 2 = 0 := by simpa using BASEMSAux.size_parity e 0 (fun x hx => (row.2.2.1 x hx).1) v
  have l := EEQAux.live_weight n e (fun x hx => by have := row.2.1 x hx; omega) (fun x hx => (row.2.2.1 x hx).2) t v
  have ns := BASEMSAux.size_bound n t
  have es := BASEMSAux.size_bound e v
  have rz := reserve row
  have odd := row.2.2.2.2.1
  rw [numsT,← l]; unfold levT L40EEQ.rk at *; omega

private theorem side_edge {l e} (pl : BASEMSAux.Pos l) (pe : BASEMSAux.Pos e)
    {s t : Lab l.length} {u v : Lab e.length} (ne : ¬ (s = t ∧ u = v)) :
    ((incl s t && incl u v) || (incl t s && incl v u)) = true →
    lsize l s + lsize e u + 1 ≠ lsize l t + lsize e v + 1 := by
  simp only [Bool.or_eq_true,Bool.and_eq_true]
  rintro (⟨h,k⟩|⟨h,k⟩)
  · exact BASEMSAux.nested_ne pl pe ne (of_decide_eq_true h) (of_decide_eq_true k)
  · exact Ne.symm (BASEMSAux.nested_ne pl pe (fun ⟨hs,hu⟩ => ne ⟨hs.symm,hu.symm⟩)
      (of_decide_eq_true h) (of_decide_eq_true k))

private theorem physical_edge {p n e z} (row : Row p n e z) (x y : MVx p.length n.length e.length)
    (ne : x ≠ y) : nadj p n e z x y = true ↔ cutEdge x y = true := by
  have pe : BASEMSAux.Pos e := fun i hi => (row.2.2.1 i hi).2
  have pp : BASEMSAux.Pos p := fun i hi => by have := row.1 i hi; omega
  have pn : BASEMSAux.Pos n := fun i hi => by have := row.2.1 i hi; omega
  have mix (s : Lab p.length) (t : Lab n.length) (u v : Lab e.length) (d : disj u v = true) :
      levF p e s u + levT n e t v ≤ L40EEQ.rk p n e z := by
    have h := BASEMSAux.size_apart e u v (of_decide_eq_true d)
    have h' := reserve row
    have := BASEMSAux.size_bound p s
    have := BASEMSAux.size_bound n t
    unfold levF levT L40EEQ.rk; omega
  cases x <;> cases y
  case F.F s u t v =>
    have h := @side_edge p e pp pe s t u v (fun ⟨h,k⟩ => ne (h ▸ k ▸ rfl))
    simp only [nadj,L40EEQ.nrule,cutEdge,levF,Bool.or_eq_true,Bool.and_eq_true,
      Bool.not_eq_true',decide_eq_false_iff_not] at *
    grind
  case T.T s u t v =>
    have h := @side_edge n e pn pe s t u v (fun ⟨h,k⟩ => ne (h ▸ k ▸ rfl))
    simp only [nadj,L40EEQ.nrule,cutEdge,levT,Bool.or_eq_true,Bool.and_eq_true,
      Bool.not_eq_true',decide_eq_false_iff_not] at *
    grind
  all_goals simp [nadj,L40EEQ.nrule,cutEdge] <;> exact fun h => mix _ _ _ _ h

def swap {a b c} : MVx a b c → MVx b a c
  | .F s u => .T s u
  | .T t v => .F t v
  | .D s u t v => .D t v s u

private theorem swap_swap {a b c} (x : MVx a b c) : swap (swap x) = x := by cases x <;> rfl

private theorem swap_edge {a b c} (x y : MVx a b c) :
    cutEdge (swap x) (swap y) = true ↔ cutEdge x y = true := by
  cases x <;> cases y <;> first | rfl | (simp [swap,cutEdge,disj,or_comm])

theorem cut_odd (par : ℕ) (hp : par ≤ 1) (p n e z : List ℕ) (row : Row p n e z) : CutOdd par p n e z := by
  rcases (show par = 0 ∨ par = 1 by omega) with rfl | rfl
  · have mem (x : MVx p.length n.length e.length) : x ∈ cutVerts 0 p n e z ↔ x ∈ nodes allTints ∅ := by
      rw [mem_cut,node_iff,and_iff_left (permitted x)]
      cases x with
      | D => simp [cutValid,isOVx,form,swap]
      | F s u =>
        rw [validF row hp]
        simp only [form,Finset.empty_subset,true_and,Nat.sub_zero]
        exact ⟨And.left,fun h => ⟨h,nontrivial_label h⟩⟩
      | T t v => exact validT row hp t v
    apply flag_chart (T := nodes allTints ∅) (R := cutEdge) id id (fun x h => (mem x).mp h)
      (fun x h => (mem x).mpr h) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun x _ y _ ne => physical_edge row x y ne)
    simpa [chartK,rowDim] using odd_model p.length n.length e.length
  · have mem (x : MVx p.length n.length e.length) : x ∈ cutVerts 1 p n e z ↔ swap x ∈ nodes allTints ∅ := by
      rw [mem_cut,node_iff,and_iff_left (permitted (swap x))]
      cases x with
      | D => simp [cutValid,isOVx,form,swap]
      | F s u => exact validF row hp s u
      | T t v =>
        rw [validT row hp]
        simp only [swap,form,Finset.empty_subset,true_and]
        exact ⟨And.left,fun h => ⟨h,nontrivial_label h⟩⟩
    apply flag_chart (T := nodes allTints ∅) (R := cutEdge) swap swap (fun x h => (mem x).mp h)
      (fun x h => (mem _).mpr (by rwa [swap_swap])) (fun x _ => swap_swap x) (fun x _ => swap_swap x)
      (fun x _ y _ ne => (physical_edge row x y ne).trans (swap_edge x y).symm)
    simpa [chartK,rowDim,add_comm,add_left_comm,add_assoc] using odd_model n.length p.length e.length

end ClosedCuts

end ROWSMSAux

theorem unitProof_ROWSMS : L40ONC.ROWSMS := by
  exact ROWSMSAux.of_cut ROWSMSAux.cut_odd
