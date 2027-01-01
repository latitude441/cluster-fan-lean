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
public import Library.StepsL1l.M007
public import Library.StepsL1l.M026

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace EEQAux

open L40MS (MVx levF levT lsize incl disj)
open L40MSQ (QVx capU beta avoids orientIn halfIn inclI disjI capcap)
open L40EEQ (capE eadj nadj everts isEVx QEE)
open CMADMAux (CMdim)
open MSQAux (Items Inside ApartWin capcap_iff inside_trans inside_apart apart_symm
  flag mem_flag flag_chart flag_split sweep Initial neighbours mem_neighbours past mem_past
  width_key_lt support mass capU_mass mass_mono width_restrict restrictI support_restrict
  restrict_self support_iff properSupport mem_proper incl_restrict compSupport boolean_cm)

def Row (p n e z : List ℕ) : Prop :=
  (∀ x ∈ p, x % 2 = 1) ∧ (∀ x ∈ n, x % 2 = 1) ∧ (∀ x ∈ e, x % 2 = 0 ∧ 0 < x) ∧
  (∀ x ∈ z, x % 2 = 0 ∧ 0 < x) ∧ L40EEQ.rk p n e z % 2 = 0 ∧
  (n.length + z.length) % 2 = 0 ∧ 2 ≤ L40EEQ.rk p n e z

abbrev Vertex (p n e z : List ℕ) := QVx p.length n.length e.length (L40EEQ.rk p n e z + 1)

abbrev rowDim (p n e z : List ℕ) : ℤ :=
  ((p.length / 2 : ℕ) : ℤ) + ((n.length / 2 : ℕ) : ℤ) + (e.length : ℤ) - 2 + (if z = [] then 0 else 1)

section Windows
variable {e : List ℕ}
theorem restrict_capN {p n z : List ℕ} {a b : ℕ} {I J : Items e}
    (inside : Inside a I b J) (v : MVx p.length n.length e.length)
    (h : capE p n e z a I v = true) : capE p n e z b J v = true := by
  obtain ⟨left,right,_,inc⟩ := inside
  have lift (f : Option (Bool × Bool) → Option Bool → Prop) (s : Fin e.length → Option Bool)
      (ht : ∀ u, I u = none ∨ f (I u) (s u)) : ∀ u, J u = none ∨ f (J u) (s u) := by
    intro u
    rcases (of_decide_eq_true inc : ∀ i, J i = none ∨ J i = I i) u with hj | hj
    · exact Or.inl hj
    · simpa only [hj] using ht u
  have av (s) : avoids I s = true → avoids J s = true :=
    fun h => decide_eq_true (lift (fun _ z => z = none) s (of_decide_eq_true h))
  have ori (s) : orientIn I s = true → orientIn J s = true :=
    fun h => decide_eq_true (lift (fun i z => z = i.map Prod.fst) s (of_decide_eq_true h))
  have half (s) : halfIn I s = true → halfIn J s = true :=
    fun h => decide_eq_true (lift (fun i z => z = i.map Prod.snd) s (of_decide_eq_true h))
  cases v <;> simp only [capE,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  all_goals try contradiction
  all_goals rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  all_goals first | exact Or.inl ⟨by omega, av _ h₂⟩ | exact Or.inr ⟨by omega,ori _ h₂⟩
                  | exact Or.inr ⟨by omega,half _ h₂⟩ | exact Or.inl ⟨by omega,ori _ h₂⟩

theorem qadj_swap {p n e z} (x y : Vertex p n e z) :
    eadj p n e z x y = true ↔ eadj p n e z y x = true := by
  cases x <;> cases y
  · simp only [eadj,nadj,Bool.or_eq_true,or_comm]
  · rfl
  · rfl
  · simp only [eadj,capcap_iff]
    constructor <;> rintro (h | h | h)
    all_goals first | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr (apart_symm h))

def insideV {p n e z} (a : ℕ) (I : Items e) : Vertex p n e z → Prop
  | .N _ => False
  | .C b J => Inside a I b.val J

theorem window_cross {p n e z} {a : Fin (L40EEQ.rk p n e z + 1)} {I : Items e} {x y : Vertex p n e z}
    (inner : insideV a.val I x) (outer : ¬ insideV a.val I y)
    (edge : eadj p n e z (.C a I) y = true) : eadj p n e z x y = true ∧ eadj p n e z y x = true := by
  suffices h : eadj p n e z x y = true from ⟨h,(qadj_swap x y).mp h⟩
  cases x with
  | N => exact inner.elim
  | C b J =>
    cases y with
    | N v => exact restrict_capN inner v edge
    | C c H =>
      apply (capcap_iff ..).mpr
      rcases (capcap_iff ..).mp edge with inside | contains | dis
      · exact (outer inside).elim
      · exact Or.inr (Or.inl (inside_trans contains inner))
      · exact Or.inr (Or.inr (inside_apart inner dis))

end Windows

def isBase {p n e z} : Vertex p n e z → Bool
  | .N _ => true
  | .C _ _ => false

def baseVerts (p n e z) := (everts p n e z).filter (isBase (p := p) (n := n) (z := z) (e := e) · = true)

theorem mem_base {p n e z} {v : Vertex p n e z} :
    v ∈ baseVerts p n e z ↔ v ∈ everts p n e z ∧ isBase v = true := Finset.mem_filter

theorem mem_qv {p n e z} {v : Vertex p n e z} :
    v ∈ everts p n e z ↔ isEVx p n e z v = true := by
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

def cutValid (p n e z : List ℕ) (v : MVx p.length n.length e.length) :=
  isEVx p n e z (.N v)

def cutVerts (p n e z : List ℕ) := Finset.univ.filter (fun v => cutValid p n e z v = true)

theorem mem_cut {p n e z} {v : MVx p.length n.length e.length} :
    v ∈ cutVerts p n e z ↔ cutValid p n e z v = true :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

theorem flag_qms (p n e z) : flag (everts p n e z) (eadj p n e z) = QEE p n e z := by
  ext C
  rw [mem_flag,QEE,Finset.mem_filter,Finset.mem_powerset]

def CutEE (p n e z : List ℕ) := CMdim (flag (cutVerts p n e z) (nadj p n e z)) (rowDim p n e z)

theorem base_cm {p n e z : List ℕ} (h : CutEE p n e z) :
    CMdim (flag (baseVerts p n e z) (eadj p n e z)) (rowDim p n e z) := by
  let f : Vertex p n e z → MVx p.length n.length e.length
    | .N v => v
    | .C _ _ => .F (fun _ => none) (fun _ => none)
  apply flag_chart (T := cutVerts p n e z) (R := nadj p n e z) f QVx.N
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
/-- Sweep by the left endpoint first. Earlier strictly contained caps then share the
left endpoint, so their faces are chains in a proper Boolean interval. -/
def capRank {p n e z} : Vertex p n e z → ℕ
  | .N _ => 0
  | .C a I => (L40EEQ.rk p n e z + 1) * a.val + capU e I

theorem cap_facts {p n e z : List ℕ} {a : Fin (L40EEQ.rk p n e z + 1)} {I : Items e} :
    QVx.C a I ∈ everts p n e z ↔ a.val % 2 = 1 ∧ a.val + 1 ≤ L40EEQ.rk p n e z ∧
      beta e a I % 2 = 1 ∧ beta e a I + 1 ≤ L40EEQ.rk p n e z ∧ 2 ≤ capU e I := by
  have oq (x : ℕ) : L40EEQ.qv p n e z x = true ↔ x % 2 = 1 ∧ x + 1 ≤ L40EEQ.rk p n e z :=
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
  simp only [isEVx,Bool.and_eq_true,oq,diff]
  tauto

private theorem valid_width {p n e z} {a : Fin (L40EEQ.rk p n e z + 1)} {I : Items e}
    (h : QVx.C a I ∈ everts p n e z) : capU e I ≤ L40EEQ.rk p n e z := by
  have bound := (cap_facts.mp h).2.2.2.1
  unfold beta at bound
  omega

theorem rank_ties (p n e z : List ℕ) :
    ∀ v ∈ everts p n e z, v ∉ baseVerts p n e z → ∀ u ∈ everts p n e z, u ∉ baseVerts p n e z →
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

noncomputable def preNeighbours {p n e z} (a : Fin (L40EEQ.rk p n e z + 1)) (I : Items e) :=
  neighbours (past (baseVerts p n e z) (everts p n e z) capRank (.C a I)) (eadj p n e z) (.C a I)

noncomputable def innerVerts {p n e z} (a : Fin (L40EEQ.rk p n e z + 1)) (I : Items e) : Finset (Vertex p n e z) := by
  classical
  exact (preNeighbours a I).filter (insideV a.val I)

noncomputable def outerVerts {p n e z} (a : Fin (L40EEQ.rk p n e z + 1)) (I : Items e) : Finset (Vertex p n e z) := by
  classical
  exact (preNeighbours a I).filter (fun x => ¬ insideV a.val I x)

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

theorem cap_support_nonempty {a : Fin (L40EEQ.rk p n e z + 1)} {I : Items e} (hv : QVx.C a I ∈ everts p n e z) :
    (support I).Nonempty := by
  apply Finset.nonempty_iff_ne_empty.mpr
  intro h
  have w := (cap_facts.mp hv).2.2.2.2
  simp [capU_mass,h,mass] at w

theorem capRank_lt_iff {a b : Fin (L40EEQ.rk p n e z + 1)} {I J : Items e}
    (ha : QVx.C a I ∈ everts p n e z) (hb : QVx.C b J ∈ everts p n e z) :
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
    x ∈ preNeighbours a I ↔ x ∈ everts p n e z ∧
      (x ∈ baseVerts p n e z ∨ capRank x < capRank (p := p) (n := n) (z := z) (e := e) (.C a I)) ∧
      x ≠ .C a I ∧ eadj p n e z (.C a I) x = true := by
  rw [preNeighbours,mem_neighbours,mem_past]
  have eq := qadj_swap (p := p) (n := n) (z := z) (e := e) (.C a I) x
  tauto

theorem inner_shape {a b : Fin (L40EEQ.rk p n e z + 1)} {I J : Items e}
    (ha : QVx.C a I ∈ everts p n e z) :
    QVx.C b J ∈ innerVerts a I ↔
      QVx.C b J ∈ everts p n e z ∧ b = a ∧ capU e J < capU e I ∧ inclI J I = true := by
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

theorem inner_decode {a : Fin (L40EEQ.rk p n e z + 1)} {I : Items e} (ha : QVx.C a I ∈ everts p n e z)
    {x : Vertex p n e z} (hx : x ∈ innerVerts a I) :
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
    (ha : QVx.C a I ∈ everts p n e z) {S : Finset (Fin e.length)} (hs : S ∈ properSupport (support I)) :
    QVx.C a (restrictI I S) ∈ innerVerts a I := by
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
    (ha : QVx.C a I ∈ everts p n e z) :
    CMdim (flag (innerVerts a I) (eadj p n e z)) ((support I).card - 2 : ℤ) := by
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

theorem stage_of_factors {p n e z} (base : CutEE p n e z)
    (factors : ∀ (a : Fin (L40EEQ.rk p n e z + 1)) (I : Items e), QVx.C a I ∈ everts p n e z →
      CMdim (flag (innerVerts a I) (eadj p n e z)) ((support I).card - 2 : ℤ) ∧
      CMdim (flag (outerVerts a I) (eadj p n e z)) (rowDim p n e z - (support I).card))
    (S : Finset (Vertex p n e z)) (hs : Initial (baseVerts p n e z) (everts p n e z) capRank S) :
    CMdim (flag S (eadj p n e z)) (rowDim p n e z) := by
  classical
  apply sweep (base_cm base) (rank_ties p n e z) _ S hs
  intro v hv hnb
  cases v with
  | N x => exact (hnb (Finset.mem_filter.mpr ⟨hv,rfl⟩)).elim
  | C a I =>
    obtain ⟨l,r⟩ := factors a I hv
    have cross : ∀ x ∈ preNeighbours a I, insideV a.val I x →
        ∀ y ∈ preNeighbours a I, ¬ insideV a.val I y →
        eadj p n e z x y = true ∧ eadj p n e z y x = true :=
      fun _ _ hi _ hy ho => window_cross hi ho (mem_preN.mp hy).2.2.2
    have cm := flag_split (insideV a.val I) cross l r
    rw [show ((support I).card - 2 : ℤ) + (rowDim p n e z - (support I).card) + 1 =
      rowDim p n e z - 1 by omega] at cm
    exact cm

def Stages (p n e z : List ℕ) : Prop :=
  ∀ S, Initial (baseVerts p n e z) (everts p n e z) capRank S →
    CMdim (flag S (eadj p n e z)) (rowDim p n e z)

open MSQAux (Deletion deleteSupport expandN readN pad expand_size inflatePos inflate_le inflate_lt
  inflate_eq agrees sideCondition leftOK rightOK expandItems capU_expand upItems end_expand capcap_lift
  bool_decision avoids_pad half_pad orient_pad)
section Collapse
variable {p n e z : List ℕ}
def pos (p n e z : List ℕ) : MVx p.length n.length e.length → ℕ
  | .F A B => levF p e A B
  | .T A B => L40EEQ.rk p n e z - levT n e A B
  | .D _ _ _ _ => 0

abbrev inflateN {p n e z : List ℕ} {I : Items e} (D : Deletion e I) (a : ℕ)
    (x : MVx p.length n.length D.lengths.length) :=
  expandN D (decide (a < pos p n D.lengths z x)) x

theorem read_inflate {I : Items e} (D : Deletion e I) (a : ℕ) (x : MVx p.length n.length D.lengths.length) :
    readN D (inflateN (z := z) D a x) = x := by cases x <;> simp [readN,inflateN,expandN]

theorem rank_delete {I : Items e} (D : Deletion e I) :
    L40EEQ.rk p n e z = L40EEQ.rk p n D.lengths z + capU e I := by unfold L40EEQ.rk; rw [D.total]; omega

private theorem row_delete {I : Items e} (row : Row p n e z) (D : Deletion e I)
    {a : Fin (L40EEQ.rk p n e z + 1)} (ha : QVx.C a I ∈ everts p n e z) : Row p n D.lengths z := by
  have ev := mass_even row (support I)
  rw [← capU_mass] at ev
  obtain ⟨podd,nodd,even,zEven,rank,par,_⟩ := row
  have shift := rank_delete (p := p) (n := n) (z := z) D
  have endB := (cap_facts.mp ha).2.2.2.1
  unfold beta at endB
  refine ⟨podd,nodd,?_,zEven,by omega,par,by omega⟩
  intro x hx
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hx
  rw [D.weight]
  exact even _ (List.get_mem ..)

private theorem cutNums (p n e z : List ℕ) (x L : ℕ) :
    (L40EEQ.qv p n e z x && decide (2 ≤ L) && decide (L + 1 ≤ L40EEQ.rk p n e z)) = true ↔
      ((x % 2 = 1 ∧ x + 1 ≤ L40EEQ.rk p n e z) ∧ 2 ≤ L) ∧ L + 1 ≤ L40EEQ.rk p n e z := by
  rw [Bool.and_eq_true,Bool.and_eq_true]
  exact and_congr (and_congr ⟨of_decide_eq_true,decide_eq_true⟩ ⟨of_decide_eq_true,decide_eq_true⟩)
    ⟨of_decide_eq_true,decide_eq_true⟩

private theorem numsF (p n e z : List ℕ) (s u) : cutValid p n e z (.F s u) = true ↔
    ((levF p e s u % 2 = 1 ∧ levF p e s u + 1 ≤ L40EEQ.rk p n e z) ∧ 2 ≤ levF p e s u) ∧
      levF p e s u + 1 ≤ L40EEQ.rk p n e z := cutNums p n e z _ _

private theorem numsT (p n e z : List ℕ) (s u) : cutValid p n e z (.T s u) = true ↔
    (((L40EEQ.rk p n e z - levT n e s u) % 2 = 1 ∧ (L40EEQ.rk p n e z - levT n e s u) + 1 ≤ L40EEQ.rk p n e z) ∧
      2 ≤ levT n e s u) ∧ levT n e s u + 1 ≤ L40EEQ.rk p n e z := cutNums p n e z _ _

theorem pos_expand {I : Items e} (D : Deletion e I) (b : Bool)
    (x : MVx p.length n.length D.lengths.length) (valid : cutValid p n D.lengths z x = true) :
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
    (x : MVx p.length n.length D.lengths.length) (valid : cutValid p n D.lengths z x = true) :
    pos p n e z (inflateN (z := z) D a x) = inflatePos a (capU e I) (pos p n D.lengths z x) := by
  rw [inflateN,pos_expand D _ x valid]
  by_cases h : pos p n D.lengths z x ≤ a
  · simp [inflatePos,h,h.not_gt]
  · simp [inflatePos,h,Nat.lt_of_not_ge h]

theorem pos_odd {x : MVx p.length n.length e.length} (hx : cutValid p n e z x = true) :
    pos p n e z x % 2 = 1 ∧ pos p n e z x ≤ L40EEQ.rk p n e z := by
  cases x <;> simp only [cutValid,isEVx,Bool.and_eq_true,L40EEQ.qv,decide_eq_true_eq,pos] at * <;> first | omega | contradiction

theorem cap_even (row : Row p n e z) (I : Items e) : capU e I % 2 = 0 := by
  rw [capU_mass]
  exact mass_even row _

theorem valid_inflate {I : Items e} (row : Row p n e z) (D : Deletion e I)
    {a : Fin (L40EEQ.rk p n e z + 1)} (ha : QVx.C a I ∈ everts p n e z)
    (x : MVx p.length n.length D.lengths.length) (hx : cutValid p n D.lengths z x = true) :
    cutValid p n e z (inflateN (z := z) D a.val x) = true := by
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
    (valid : cutValid p n e z x = true) :
    capE p n e z a I x = true ↔
      (pos p n e z x ≤ a ∧ leftOK I x = true) ∨ (beta e a I ≤ pos p n e z x ∧ rightOK I x = true) := by
  cases x <;> first | contradiction | (simp only [capE,pos,leftOK,rightOK,Bool.or_eq_true,Bool.and_eq_true,bool_decision] <;> tauto)

theorem capN_chart {I : Items e} (row : Row p n e z) (D : Deletion e I) (a : ℕ)
    (x : MVx p.length n.length e.length) (valid : cutValid p n e z x = true) :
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
    {a : Fin (L40EEQ.rk p n e z + 1)} (ha : QVx.C a I ∈ everts p n e z)
    {b} {x : MVx p.length n.length e.length} (valid : cutValid p n e z x = true)
    (side : sideCondition a.val (capU e I) (pos p n e z x) b) (eq : expandN D b (readN D x) = x) :
    cutValid p n D.lengths z (readN D x) = true := by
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
    {a : Fin (L40EEQ.rk p n e z + 1)} (ha : QVx.C a I ∈ everts p n e z) (x : MVx p.length n.length e.length) (valid : cutValid p n e z x = true)
    (edge : capE p n e z a I x = true) :
    cutValid p n D.lengths z (readN D x) = true ∧ inflateN (z := z) D a (readN D x) = x := by
  obtain ⟨b,sc,eq⟩ := (capN_chart row D a x valid).mp edge
  have small := read_valid_of_chart row D ha valid sc eq
  refine ⟨small,?_⟩
  have wt := pos_expand D b (readN D x) small
  rw [eq] at wt
  have side : decide (a.val < pos p n D.lengths z (readN D x)) = b := by
    cases b <;> simp [sideCondition] at wt sc ⊢ <;> omega
  simpa only [inflateN,side] using eq

theorem noncap_image {I : Items e} (row : Row p n e z) (D : Deletion e I)
    {a : Fin (L40EEQ.rk p n e z + 1)} (ha : QVx.C a I ∈ everts p n e z) (y : MVx p.length n.length D.lengths.length)
    (hy : cutValid p n D.lengths z y = true) : capE p n e z a I (inflateN (z := z) D a y) = true := by
  apply (capN_chart row D a _ (valid_inflate row D ha y hy)).mpr
  refine ⟨decide (a.val < pos p n D.lengths z y),?_,by rw [read_inflate]⟩
  rw [pos_inflate D _ y hy]
  have odd := (pos_odd hy).1
  have ao := (cap_facts.mp ha).1
  by_cases left : pos p n D.lengths z y ≤ a.val
  · simp [sideCondition,inflatePos,left,left.not_gt]
  · have right : a.val < pos p n D.lengths z y := by omega
    simp [sideCondition,inflatePos,left,right]; omega

def before {p n e z} (a : ℕ) : Vertex p n e z → Bool
  | .N _ => true
  | .C b _ => decide (b.val < a)

def prefixVerts (p n e z : List ℕ) (a : ℕ) := (everts p n e z).filter (fun x => before a x = true)

theorem mem_prefix {a} {x : Vertex p n e z} :
    x ∈ prefixVerts p n e z a ↔ x ∈ everts p n e z ∧ before a x = true := Finset.mem_filter

theorem prefix_initial (p n e z : List ℕ) (a : ℕ) :
    Initial (baseVerts p n e z) (everts p n e z) capRank (prefixVerts p n e z a) := by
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
    x ∈ outerVerts a I ↔ x ∈ preNeighbours a I ∧ ¬ insideV a.val I x := by
  classical
  exact Finset.mem_filter

theorem outer_N {a : Fin (L40EEQ.rk p n e z+1)} {I : Items e} {x : MVx p.length n.length e.length} :
    QVx.N x ∈ outerVerts a I ↔ cutValid p n e z x = true ∧ capE p n e z a I x = true := by
  rw [mem_outer,mem_preN]
  constructor
  · exact fun h => ⟨mem_qv.mp h.1.1,h.1.2.2.2⟩
  · intro ⟨valid,edge⟩
    have hv : QVx.N x ∈ everts p n e z := mem_qv.mpr valid
    exact ⟨⟨hv,Or.inl (mem_base.mpr ⟨hv,rfl⟩),by simp,edge⟩,id⟩

theorem item_agrees {I : Items e} (D : Deletion e I) (J : Items e) (b : Bool) :
    expandItems D b (D.read J) = J ↔ if b then inclI I J = true else disjI I J = true := by
  rw [expandItems,agrees]
  cases b <;> simp [inclI,disjI,bool_decision,eq_comm]

theorem outer_C {a b : Fin (L40EEQ.rk p n e z+1)} {I J : Items e} (ha : QVx.C a I ∈ everts p n e z)
    (D : Deletion e I) :
    QVx.C b J ∈ outerVerts a I ↔ QVx.C b J ∈ everts p n e z ∧ b.val < a.val ∧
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

def upStart {I : Items e} (D : Deletion e I) (b : Fin (L40EEQ.rk p n D.lengths z+1)) : Fin (L40EEQ.rk p n e z+1) :=
  ⟨b.val,by have := rank_delete (p := p) (n := n) (z := z) D; have := b.isLt; omega⟩

def liftVertex {I : Items e} (D : Deletion e I) (a : ℕ) : Vertex p n D.lengths z → Vertex p n e z
  | .N x => .N (inflateN (z := z) D a x)
  | .C b J => .C (upStart D b) (upItems D a b.val J)

theorem lift_mem_outer {I : Items e} (row : Row p n e z) (D : Deletion e I)
    {a : Fin (L40EEQ.rk p n e z+1)} (ha : QVx.C a I ∈ everts p n e z)
    {x : Vertex p n D.lengths z} (hx : x ∈ prefixVerts p n D.lengths z a) :
    liftVertex D a x ∈ outerVerts a I := by
  obtain ⟨small,earlier⟩ := mem_prefix.mp hx
  cases x with
  | N v => exact outer_N.mpr ⟨valid_inflate row D ha v (mem_qv.mp small),noncap_image row D ha v (mem_qv.mp small)⟩
  | C b J =>
    have ba : b.val < a.val := of_decide_eq_true earlier
    have rank := rank_delete (p := p) (n := n) (z := z) D
    obtain ⟨bo,bb,eo,eb,wide⟩ := cap_facts.mp small
    obtain ⟨ao,_,_,_,_⟩ := cap_facts.mp ha
    have ev : capU e I % 2 = 0 := by rw [capU_mass]; exact mass_even row _
    change QVx.C (upStart D b) (upItems D a b.val J) ∈ outerVerts a I
    rw [outer_C ha D]
    change (_ ∧ b.val < a.val ∧ _)
    let side := decide (a.val < beta D.lengths b.val J)
    have ending := end_expand D a.val b.val J
    refine ⟨cap_facts.mpr ?_,ba,side,?_,?_⟩
    · change b.val % 2 = 1 ∧ b.val + 1 ≤ _ ∧ beta e b.val _ % 2 = 1 ∧ beta e b.val _ + 1 ≤ _ ∧ 2 ≤ _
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
    {a b : Fin (L40EEQ.rk p n e z+1)} (ha : QVx.C a I ∈ everts p n e z) {J : Items e}
    (hx : QVx.C b J ∈ outerVerts a I) : ∃ x ∈ prefixVerts p n D.lengths z a.val, liftVertex D a.val x = .C b J := by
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
  · change b.val % 2 = 1 ∧ b.val + 1 ≤ _ ∧ beta D.lengths b.val (D.read J) % 2 = 1 ∧
      beta D.lengths b.val (D.read J) + 1 ≤ _ ∧ 2 ≤ _
    cases side <;> simp only [sideCondition,beta,Bool.false_eq_true,if_false,if_true] at *
    all_goals omega
  · change QVx.C b (expandItems D (decide (a.val < beta D.lengths b.val (D.read J))) (D.read J)) = _
    rw [decideSide,agree]

private theorem extend_pair {I : Items e} (D : Deletion e I) (u v : Fin D.lengths.length → Option Bool)
    (f g : Bool × Bool → Bool) (b c : Bool) (R : Option Bool → Option Bool → Prop)
    (extra : ∀ i : Bool × Bool, R (if b then some (f i) else none) (if c then some (g i) else none)) :
    (∀ i, R (D.extend u (pad I f b) i) (D.extend v (pad I g c) i)) ↔ ∀ j, R (u j) (v j) := by
  rw [D.forall_coords]
  simp only [D.extend_kept]
  apply and_iff_left
  intro i hi
  obtain ⟨w,hw⟩ := Option.ne_none_iff_exists'.mp hi
  simpa only [D.extend_removed _ _ hi,pad,hw,Option.map_some] using extra w

theorem incl_extend {I : Items e} (D : Deletion e I) (u v : Fin D.lengths.length → Option Bool)
    (f : Bool × Bool → Bool) (b c : Bool) (bc : b = true → c = true) :
    incl (D.extend u (pad I f b)) (D.extend v (pad I f c)) = true ↔ incl u v = true := by
  simp only [incl,bool_decision]
  apply extend_pair D u v f f b c (fun x y => x = none ∨ x = y)
  cases b <;> cases c <;> simp_all

theorem disj_extend {I : Items e} (D : Deletion e I) (u v : Fin D.lengths.length → Option Bool)
    (b c : Bool) (bc : ¬ (b = true ∧ c = true)) :
    disj (D.extend u (pad I Prod.fst b)) (D.extend v (pad I Prod.snd c)) = true ↔ disj u v = true := by
  simp only [disj,bool_decision]
  apply extend_pair D u v Prod.fst Prod.snd b c (fun x y => x = none ∨ y = none)
  cases b <;> cases c <;> simp_all

def cutRel (p n e z : List ℕ) (x y : MVx p.length n.length e.length) : Prop :=
  match x, y with
  | .F s u, .F t v => pos p n e z x < pos p n e z y ∧ incl s t = true ∧ incl u v = true
  | .T s u, .T t v => pos p n e z x < pos p n e z y ∧ incl t s = true ∧ incl v u = true
  | .F _ u, .T _ v => pos p n e z x ≤ pos p n e z y ∧ disj u v = true
  | _, _ => False

theorem edge_iff (row : Row p n e z) {x y : MVx p.length n.length e.length}
    (hx : cutValid p n e z x = true) (hy : cutValid p n e z y = true) :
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
  all_goals simp only [cutValid,isEVx,Bool.and_eq_true,decide_eq_true_eq] at hx hy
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
    (hx : cutValid p n D.lengths z x = true) (hy : cutValid p n D.lengths z y = true) :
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
    {a : Fin (L40EEQ.rk p n e z + 1)} (ha : QVx.C a I ∈ everts p n e z)
    {x y : MVx p.length n.length D.lengths.length} (hx : cutValid p n D.lengths z x = true)
    (hy : cutValid p n D.lengths z y = true) :
    nadj p n e z (inflateN (z := z) D a.val x) (inflateN (z := z) D a.val y) = true ↔
      nadj p n D.lengths z x y = true := by
  rw [edge_iff row (valid_inflate row D ha x hx) (valid_inflate row D ha y hy),
    edge_iff (row_delete row D ha) hx hy,rel_inflate D a.val hx hy,rel_inflate D a.val hy hx]

theorem capN_lift {I : Items e} (row : Row p n e z) (D : Deletion e I) {a b : ℕ} (ba : b < a)
    (J : Items D.lengths) (x : MVx p.length n.length D.lengths.length)
    (valid : cutValid p n D.lengths z x = true) (big : cutValid p n e z (inflateN (z := z) D a x) = true) :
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

theorem lift_inj {I : Items e} (D : Deletion e I) (a : ℕ) :
    Function.Injective (liftVertex (p := p) (n := n) (z := z) D a) := by
  intro x y eq
  cases x <;> cases y
  case N.N x y =>
    have h := congrArg (readN D) (QVx.N.inj eq)
    exact congrArg QVx.N (by simpa only [read_inflate] using h)
  case N.C => cases eq
  case C.N => cases eq
  case C.C b J c H =>
    obtain ⟨start,labels⟩ := QVx.C.inj eq
    have vals := congrArg (fun i : Fin (L40EEQ.rk p n e z + 1) => i.val) start
    have bc : b = c := Fin.ext vals
    have jh := congrArg D.read labels
    simp only [upItems,expandItems,D.read_extend] at jh
    rw [bc,jh]

theorem lift_edge {I : Items e} (row : Row p n e z) (D : Deletion e I)
    {a : Fin (L40EEQ.rk p n e z+1)} (ha : QVx.C a I ∈ everts p n e z)
    {x y : Vertex p n D.lengths z} (hx : x ∈ prefixVerts p n D.lengths z a.val)
    (hy : y ∈ prefixVerts p n D.lengths z a.val) (ne : x ≠ y) :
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
    (ih : ∀ t : List ℕ, t.length < e.length → Row p n t z → Stages p n t z)
    {a : Fin (L40EEQ.rk p n e z + 1)} {I : Items e} (ha : QVx.C a I ∈ everts p n e z) :
    CMdim (flag (outerVerts a I) (eadj p n e z)) (rowDim p n e z - (support I).card) := by
  classical
  let D := deleteSupport I
  let U := outerVerts a I
  let T := prefixVerts p n D.lengths z a.val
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
  have dimEq : rowDim p n e z - (support I).card = rowDim p n D.lengths z := by unfold rowDim; omega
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

theorem stages (cut : ∀ p n e z, Row p n e z → CutEE p n e z) {p n e z} (row : Row p n e z) : Stages p n e z := by
  intro S hs
  apply stage_of_factors (cut _ _ _ _ row) _ S hs
  intro a I ha
  exact ⟨inner_cm row ha, outer_collapse row (fun t ht row' => stages cut row') ha⟩
termination_by e.length

theorem full (cut : ∀ p n e z, Row p n e z → CutEE p n e z) {p n e z} (row : Row p n e z) : CMdim (QEE p n e z) (rowDim p n e z) := by
  rw [← flag_qms]
  exact stages cut row _ ⟨Finset.filter_subset ..,Finset.Subset.rfl,fun _ _ _ _ h _ => h⟩

theorem row_of_ee {p n e z : List ℕ} (h : L40EEQ.IsEERow p n e z) : Row p n e z := by
  obtain ⟨po,no,pe,ne,even,par,non⟩ := h
  refine ⟨po,no,pe,ne,even,par,?_⟩
  cases e with
  | nil => simp at non
  | cons x xs =>
    have hx := pe x (List.mem_cons_self ..)
    simp only [L40EEQ.rk,List.sum_cons]
    omega

theorem of_cut (cut : ∀ p n e z, Row p n e z → CutEE p n e z) : L40EEQ.EEQ :=
  fun _ _ _ _ row => full cut (row_of_ee row)

section Cells
open L40ADM CMADMAux CMADMAux.Residual

private theorem admissible_ranges {a b c u v : ℕ} {k : Bool} (adm : Admissible a b u v k) :
    RangeCM a b c u v k := by
  suffices all : ∀ N, SmallerCM N from all (a+b+c+1) _ _ _ _ _ _ (by omega) adm
  intro N
  induction N with
  | zero => intro a b c u v k h; omega
  | succ N ih =>
    intro a b c u v k h adm
    have sub : SmallerCM (a+b+c) := fun a' b' c' u' v' k' lt => ih _ _ _ u' v' k' (by omega)
    apply all_ranges adm sub
    intro lo hi ends core
    dsimp only
    intro pos
    cases core with
    | whole =>
      have eq : coordRange (famP a b c u v k) none none = famP a b c u v k := by
        ext; simp [coordRange,mem_openRange]
      have h := whole_lower (c := c) adm
      rwa [deltaP_orderComplex,← eq] at h
    | belowF x hf => exact below_F_lower adm hf sub pos
    | belowD x hd => exact D_half_lower false adm sub hd
    | aboveT x ht => exact above_T_lower adm ht sub pos
    | aboveD x hd => exact D_half_lower true adm sub hd

abbrev Cell (a c : ℕ) := Finset (Fin a) × Finset (Fin c)

private def cellPoint {a c : ℕ} (s : Cell a c) : El a 1 c :=
  .mk (fun i => if i ∈ s.1 then .s true else .z) (fun _ => .z)
    (fun i => if i ∈ s.2 then .o true else .bot)

private theorem cell_le {a c : ℕ} (s t : Cell a c) : pLe (cellPoint s) (cellPoint t) = true ↔ s ≤ t := by
  rw [pLe_mk]
  change _ ↔ s.1 ⊆ t.1 ∧ s.2 ⊆ t.2
  have po (i : Fin a) : (if i ∈ s.1 then WO.s true else .z).le (if i ∈ t.1 then .s true else .z) = true ↔
      (i ∈ s.1 → i ∈ t.1) := by split <;> split <;> simp_all [WO.le]
  have pe (i : Fin c) : (if i ∈ s.2 then WE.o true else .bot).le (if i ∈ t.2 then .o true else .bot) = true ↔
      (i ∈ s.2 → i ∈ t.2) := by split <;> split <;> simp_all [WE.le]
  unfold cellPoint
  simp only [po,pe,show WO.z.le .z = true from rfl,true_and,and_true,implies_true]
  rfl

private theorem cell_inj {a c : ℕ} : Function.Injective (@cellPoint a c) := by
  intro x y h
  apply le_antisymm
  · exact (cell_le x y).mp (h ▸ (coordinateOrder ..).le_refl _)
  · exact (cell_le y x).mp (h ▸ (coordinateOrder ..).le_refl _)

private theorem cell_f {a c : ℕ} (s : Cell a c) :
    isF 0 (cellPoint s) = true ↔ s.1.card % 2 = 0 ∧ (s.1.Nonempty ∨ s.2.Nonempty) := by
  classical
  have po : (Finset.univ.filter fun i : Fin a => (if i ∈ s.1 then WO.s true else .z) ≠ .z) = s.1 := by
    ext i; by_cases hi : i ∈ s.1 <;> simp [hi]
  have pok (i : Fin a) : (if i ∈ s.1 then WO.s true else .z) ≠ .T := by split <;> decide
  have pek (i : Fin c) : (if i ∈ s.2 then WE.o true else .bot) = .bot ∨
      ∃ t, (if i ∈ s.2 then WE.o true else .bot) = .o t := by split <;> simp
  simp [cellPoint,isF,po,pok,pek,Finset.Nonempty] <;> grind

private noncomputable def subcells {a c : ℕ} (s : Cell a c) : Finset (Cell a c) := by
  classical
  exact Finset.univ.filter fun t => t < s ∧ t.1.card % 2 = 0 ∧ (t.1.Nonempty ∨ t.2.Nonempty)

private theorem below_point {a c : ℕ} {s : Cell a c} {x : El a 1 c} (hx : isF 0 x = true) (le : pLe x (cellPoint s) = true) :
    ∃ t : Cell a c, x = cellPoint t := by
  classical
  cases x with
  | mk p n e =>
    let t : Cell a c := (Finset.univ.filter (fun i => p i = .s true),
      Finset.univ.filter (fun i => e i = .o true))
    refine ⟨t,BASEMSAux.mkEq ?_ ?_ ?_⟩
    · funext i
      have h := (pLe_mk.mp le).1 i
      change (p i).le (if i ∈ s.1 then .s true else .z) = true at h
      change p i = if i ∈ t.1 then .s true else .z
      have fact : ∀ w : WO, ∀ b : Bool, w.le (if b then .s true else .z) = true →
          w = (if w = .s true then .s true else .z) := by decide
      simpa [t] using fact (p i) (decide (i ∈ s.1)) (by simpa using h)
    · funext i
      have h := (pLe_mk.mp le).2.1 i
      change (n i).le .z = true at h
      cases hn : n i <;> simp_all [WO.le]
    · funext i
      have h := (pLe_mk.mp le).2.2 i
      change (e i).le (if i ∈ s.2 then .o true else .bot) = true at h
      have shape := hx
      simp only [isF,Bool.and_eq_true,decide_eq_true_eq] at shape
      change e i = if i ∈ t.2 then .o true else .bot
      rcases shape.1.2 i with hi | ⟨b,hi⟩
      · simp [t,hi]
      · cases b <;> split at h <;> simp_all [WE.le,t]

theorem pull_chart {V U : Type} [PartialOrder V] [PartialOrder U] [Nonempty V] [Nonempty U]
    (ov : LinearOrder V) (ou : LinearOrder U) (A : Finset V) (B : Finset U) (f : V → U)
    (maps : ∀ x ∈ A, f x ∈ B) (onto : ∀ y ∈ B, ∃ x ∈ A, f x = y)
    (ord : ∀ x ∈ A, ∀ y ∈ A, f x ≤ f y ↔ x ≤ y) {d : ℤ}
    (cm : @CMdim U ou (orderComplex B) d) : @CMdim V ov (orderComplex A) d := by
  classical
  let g (y : U) := if h : y ∈ B then (onto y h).choose else Classical.ofNonempty
  have right {y} (h : y ∈ B) : g y ∈ A ∧ f (g y) = y := by simpa [g,h] using (onto y h).choose_spec
  have left {x} (h : x ∈ A) : g (f x) = x := by
    obtain ⟨mem,eq⟩ := right (maps x h)
    exact le_antisymm ((ord _ mem _ h).mp eq.le) ((ord _ h _ mem).mp eq.ge)
  apply CMdim_order_chart ov ou A B g _ _ cm
  · exact fun x => ⟨fun h => ⟨f x,maps x h,(left h).symm⟩, fun ⟨y,hy,eq⟩ => eq ▸ (right hy).1⟩
  · intro x hx y hy
    have cmp := ord _ (right hx).1 _ (right hy).1
    rw [(right hx).2,(right hy).2] at cmp
    exact cmp.symm

theorem proper_cell {a c : ℕ} (ha : a % 2 = 1) (s : Cell a c) (ev : s.1.card % 2 = 0)
    (non : s.1.Nonempty ∨ s.2.Nonempty) (o : LinearOrder (Cell a c)) :
    @CMdim _ o (orderComplex (subcells s)) (((s.1.card / 2 : ℕ) : ℤ) + (s.2.card : ℤ) - 2) := by
  classical
  let top := cellPoint s
  let A := famP a 1 c 0 0 false
  let B := coordRange A none (some top)
  have adm : Admissible a 1 0 0 false := by simp [Admissible,ha]
  have hf : isF 0 top = true := (cell_f s).mpr ⟨ev,non⟩
  have tag : HasKind 0 0 false top 1 := hf
  have tm : top ∈ A := mem_famP_iff.mpr ⟨1,tag⟩
  have ends : coordinateBounds A none (some top) := by simp [coordinateBounds,properBounds,tm]
  have grd := coordinate_range_grade adm ends
  have hcm := admissible_ranges adm none (some top) ends
  have oddSet : poSet top = s.1 := by ext i; by_cases hi : i ∈ s.1 <;> simp [top,cellPoint,poSet,poCoord,hi]
  have evenSet : peSet 1 top = s.2 := by
    ext i; by_cases hi : i ∈ s.2 <;> simp [top,cellPoint,peSet,peMark,peCoord,hi]
  have rt : rankOf 0 0 false top = (s.1.card+1)/2+s.2.card := by
    unfold rankOf
    have kind : kindOf 0 0 false top = 1 := knownKind adm tag
    rw [kind,familyRank,oddSet,evenSet]
    rfl
  have dim := grd.2
  simp only [Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,rt,Nat.cast_zero,sub_zero] at dim
  have cb : CMdim (coordComplex B) (((s.1.card/2 : ℕ) : ℤ)+(s.2.card : ℤ)-2) :=
    ⟨grd.1,hcm,by change F1.dim (coordComplex B) = _ at dim ⊢; omega⟩
  have mb (y) : y ∈ B ↔ y ∈ A ∧ pLe y top = true ∧ y ≠ top := by
    simp [B,coordRange,mem_openRange,c_lt_iff,ne_comm]
  have repr (t : Cell a c) : t ∈ subcells s ↔ cellPoint t ∈ B := by
    rw [mb,subcells,Finset.mem_filter]
    simp only [Finset.mem_univ,true_and]
    constructor
    · rintro ⟨lt,he,hn⟩
      exact ⟨mem_famP_iff.mpr ⟨1,(cell_f t).mpr ⟨he,hn⟩⟩,(cell_le _ _).mpr lt.le,fun e => lt.ne (cell_inj e)⟩
    · rintro ⟨m,le,ne⟩
      obtain ⟨k,hk⟩ := mem_famP_iff.mp m
      have bound := kinds_mono adm hk tag le
      have k1 : k = 1 := by
        fin_cases k <;> first | rfl | (exact False.elim ((by decide : ¬(2 : Fin 4) ≤ 1) bound)) | (exact False.elim ((by decide : ¬(3 : Fin 4) ≤ 1) bound)) | (simp [HasKind] at hk)
      subst k
      exact ⟨lt_of_le_of_ne ((cell_le _ _).mp le) (fun h => ne (congrArg cellPoint h)),(cell_f t).mp hk⟩
  letI : Nonempty (El a 1 c) := ⟨top⟩
  apply @pull_chart (Cell a c) (El a 1 c) _ (coordinateOrder ..) _ _ o _ (subcells s) B cellPoint
    (fun t h => (repr t).mp h) _ (fun x _ y _ => cell_le x y) _ cb
  intro y hy
  obtain ⟨m,le,_⟩ := (mb y).mp hy
  obtain ⟨k,hk⟩ := mem_famP_iff.mp m
  have bound := kinds_mono adm hk tag le
  have k1 : k = 1 := by
    fin_cases k <;> first | rfl | (exact False.elim ((by decide : ¬(2 : Fin 4) ≤ 1) bound)) | (exact False.elim ((by decide : ¬(3 : Fin 4) ≤ 1) bound)) | (simp [HasKind] at hk)
  subst k
  obtain ⟨t,rfl⟩ := below_point hk le
  exact ⟨t,(repr t).mpr hy,rfl⟩

end Cells

section CutCoordinates
open BASEMSAux (Lab Pos size_cons size_bound size_zero size_parity count size_inc size_apart sum_parity)
variable {p n e z : List ℕ}

private def noLabel (k : ℕ) : Lab k := fun _ => none

private theorem size_noLabel (l : List ℕ) : lsize l (noLabel l.length) = 0 := by simp [lsize,noLabel]

def gap {a b c : ℕ} (z : List ℕ) (s : Lab a) (t : Lab b) (u v : Lab c) : Prop :=
  z ≠ [] ∨ (∃ i, s i = none) ∨ (∃ j, t j = none) ∨ (∃ k, u k = none ∧ v k = none)

private theorem fill_sum (l : List ℕ) (hp : Pos l) (u v : Lab l.length) (dis : BASEMSAux.Apart u v) :
    lsize l u + lsize l v = l.sum ↔ ∀ i, u i ≠ none ∨ v i ≠ none := by
  induction l with
  | nil => simp [lsize]
  | cons x l ih =>
    have xPos := hp x (by simp)
    have tail := ih (fun a ha => hp a (by simp [ha])) (fun i => u i.succ) (fun i => v i.succ) (fun i => dis i.succ)
    have bound := size_apart l (fun i => u i.succ) (fun i => v i.succ) (fun i => dis i.succ)
    let w (o : Option Bool) := if o.isSome then x else 0
    have oneBound : w (u 0) + w (v 0) ≤ x := by
      rcases dis 0 with hu | hv
      · rw [hu]; cases v 0 <;> simp [w]
      · rw [hv]; cases u 0 <;> simp [w]
    have oneFull : w (u 0) + w (v 0) = x ↔ u 0 ≠ none ∨ v 0 ≠ none := by
      rcases dis 0 with hu | hv
      · rw [hu]; cases v 0 <;> simp [w,Nat.ne_of_lt xPos]
      · rw [hv]; cases u 0 <;> simp [w,Nat.ne_of_lt xPos]
    rw [size_cons,size_cons,List.sum_cons]
    change _ ↔ ∀ i : Fin (l.length+1), u i ≠ none ∨ v i ≠ none
    rw [Fin.forall_fin_succ,← tail,← oneFull]
    change w (u 0) + lsize l (fun i => u i.succ) + (w (v 0) + lsize l (fun i => v i.succ)) = _ ↔ _
    omega

private theorem full_sum (l : List ℕ) (hp : Pos l) (s : Lab l.length) :
    lsize l s = l.sum ↔ ∀ i, s i ≠ none := by
  simpa [size_noLabel,noLabel] using fill_sum l hp s (noLabel l.length) (fun _ => Or.inr rfl)

private theorem length_gap (row : Row p n e z) (s : Lab p.length) (t : Lab n.length) (u v : Lab e.length)
    (dis : BASEMSAux.Apart u v) :
    lsize p s + lsize n t + (lsize e u + lsize e v) < L40EEQ.rk p n e z ↔ gap z s t u v := by
  have pp : Pos p := fun x hx => by have := row.1 x hx; omega
  have pn : Pos n := fun x hx => by have := row.2.1 x hx; omega
  have pe : Pos e := fun x hx => (row.2.2.1 x hx).2
  have hz : z.sum = 0 ↔ z = [] := by
    cases z with
    | nil => simp
    | cons x xs =>
      have hx := (row.2.2.2.1 x (List.mem_cons_self ..)).2
      simp [Nat.ne_of_gt hx]
  have ps := size_bound p s
  have ns := size_bound n t
  have es := size_apart e u v dis
  have ifFull : lsize p s + lsize n t + (lsize e u + lsize e v) = L40EEQ.rk p n e z ↔
      z = [] ∧ (∀ i, s i ≠ none) ∧ (∀ j, t j ≠ none) ∧ (∀ k, u k ≠ none ∨ v k ≠ none) := by
    rw [← full_sum p pp,← full_sum n pn,← fill_sum e pe u v dis,← hz]
    unfold L40EEQ.rk
    omega
  have upper : lsize p s + lsize n t + (lsize e u + lsize e v) ≤ L40EEQ.rk p n e z := by
    unfold L40EEQ.rk
    omega
  rw [lt_iff_le_and_ne,and_iff_right upper,ne_eq,ifFull]
  unfold gap
  simp only [not_and_or,not_forall,not_ne_iff,not_or]

theorem size_rank (l : List ℕ) (h : ∀ x ∈ l, x % 2 = 1) (s : Lab l.length) :
    lsize l s % 2 = (Finset.univ.filter (fun i => s i ≠ none)).card % 2 := by
  rw [BASEMSAux.support_count]
  simpa using size_parity l 1 h s

private theorem ev_size (row : Row p n e z) (u : Lab e.length) : lsize e u % 2 = 0 := by
  simpa using size_parity e 0 (fun x hx => (row.2.2.1 x hx).1) u

def live {a c} (s : Lab a) (u : Lab c) := (∃ i, s i ≠ none) ∨ (∃ j, u j ≠ none)

theorem live_weight (l m : List ℕ) (pl : Pos l) (pm : Pos m) (s : Lab l.length) (u : Lab m.length) :
    2 ≤ lsize l s + lsize m u + 1 ↔ live s u := by
  have sz := size_zero l pl s
  have uz := size_zero m pm u
  unfold live
  rw [show 2 ≤ lsize l s + lsize m u + 1 ↔ ¬ (lsize l s = 0 ∧ lsize m u = 0) by omega,sz,uz]
  simp only [not_and_or,not_forall,not_ne_iff,not_or]

theorem valid_F (row : Row p n e z) (s : Lab p.length) (u : Lab e.length) :
    cutValid p n e z (.F s u) = true ↔
      (Finset.univ.filter (fun i => s i ≠ none)).card % 2 = 0 ∧ live s u ∧
        gap z s (noLabel n.length) u (noLabel e.length) := by
  have pp : Pos p := fun x hx => by have := row.1 x hx; omega
  have liveEq := live_weight p e pp (fun x hx => (row.2.2.1 x hx).2) s u
  have room := length_gap row s (noLabel n.length) u (noLabel e.length) (fun _ => Or.inr rfl)
  simp only [size_noLabel,add_zero] at room
  have ps := size_rank p row.1 s
  have eu := ev_size row u
  have even := row.2.2.2.2.1
  rw [numsF]
  simp only [levF]
  rw [← liveEq,← room]
  omega

theorem valid_T (row : Row p n e z) (t : Lab n.length) (v : Lab e.length) :
    cutValid p n e z (.T t v) = true ↔
      (Finset.univ.filter (fun i => t i ≠ none)).card % 2 = 0 ∧ live t v ∧
        gap z (noLabel p.length) t (noLabel e.length) v := by
  have pn : Pos n := fun x hx => by have := row.2.1 x hx; omega
  have liveEq := live_weight n e pn (fun x hx => (row.2.2.1 x hx).2) t v
  have room := length_gap row (noLabel p.length) t (noLabel e.length) v (fun _ => Or.inl rfl)
  simp only [size_noLabel,zero_add] at room
  have nt := size_rank n row.2.1 t
  have eu := ev_size row v
  have even := row.2.2.2.2.1
  rw [numsT]
  simp only [levT]
  rw [← liveEq,← room]
  omega

theorem edge_FT (row : Row p n e z) (s : Lab p.length) (t : Lab n.length) (u v : Lab e.length)
    (hs : cutValid p n e z (.F s u) = true) (ht : cutValid p n e z (.T t v) = true) :
    nadj p n e z (.F s u) (.T t v) = true ↔ disj u v = true ∧ gap z s t u v := by
  have ps := (valid_F row s u).mp hs |>.1
  have nt := (valid_T row t v).mp ht |>.1
  rw [← size_rank p row.1] at ps
  rw [← size_rank n row.2.1] at nt
  have eu := ev_size row u
  have ev := ev_size row v
  have even := row.2.2.2.2.1
  change (decide (levF p e s u + levT n e t v ≤ L40EEQ.rk p n e z) && disj u v || false) = true ↔ _
  rw [Bool.or_false,Bool.and_eq_true]
  have test : decide (levF p e s u + levT n e t v ≤ L40EEQ.rk p n e z) = true ↔
      lsize p s + lsize e u + 1 + (lsize n t + lsize e v + 1) ≤ L40EEQ.rk p n e z :=
    ⟨of_decide_eq_true,decide_eq_true⟩
  rw [test]
  constructor
  · rintro ⟨b,h⟩
    exact ⟨h,(length_gap row s t u v (of_decide_eq_true h)).mp (by omega)⟩
  · rintro ⟨h,g⟩
    have w := (length_gap row s t u v (of_decide_eq_true h)).mpr g
    exact ⟨by omega,h⟩

end CutCoordinates

section FullCells
open CMADMAux

theorem graded_cover {V ι : Type} [LinearOrder V] [DecidableEq ι]
    (S : Finset ι) (non : S.Nonempty) (F : Finset ι → Finset (Finset V)) (d : ℕ → ℤ)
    (meet : ∀ I J, F (I ∪ J) = F I ∩ F J)
    (ranks : ∀ I ⊆ S, I.Nonempty → CMdim (F I) (d I.card))
    (slope : ∀ i, d i - 1 ≤ d (i+1)) :
    CMdim (S.biUnion (fun i => F {i})) (d 1) := by
  classical
  induction S using Finset.induction_on generalizing F d with
  | empty => exact (Finset.not_nonempty_empty non).elim
  | @insert i S hi ih =>
    have ci := ranks {i} (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..)) (Finset.singleton_nonempty _)
    simp only [Finset.card_singleton] at ci
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simpa using ci
    · have old := ih hs F d meet (fun I h hn => ranks I (h.trans (Finset.subset_insert ..)) hn) slope
      let G (I : Finset ι) := F (insert i I)
      have meet' (I J : Finset ι) : G (I ∪ J) = G I ∩ G J := by
        simpa [G,Finset.insert_union,Finset.union_insert] using meet (insert i I) (insert i J)
      have inside := ih hs G (fun j => d (j+1)) meet' (by
        intro I sub hn
        have h := ranks (insert i I) (Finset.insert_subset_insert _ sub) (Finset.insert_nonempty ..)
        simpa [G,Finset.card_insert_of_notMem (fun h => hi (sub h))] using h)
        (fun j => slope (j+1))
      have joint : F {i} ∩ S.biUnion (fun j => F {j}) = S.biUnion (fun j => G {j}) := by
        ext C
        simp only [Finset.mem_inter,Finset.mem_biUnion]
        have eqj j : G {j} = F {i} ∩ F {j} := by simpa [G] using meet {i} {j}
        simp_rw [eqj,Finset.mem_inter]
        grind
      rw [Finset.biUnion_insert]
      exact cm_glue_ge ci old (joint ▸ inside) (slope 1)

def cellPos {a c} (s : Cell a c) := Finset.univ.filter fun t : Cell a c =>
  t ≤ s ∧ t.1.card % 2 = 0 ∧ (t.1.Nonempty ∨ t.2.Nonempty)

private theorem proper_cell_any {a c : ℕ} (s : Cell a c) (even : s.1.card % 2 = 0)
    (hn : s.1.Nonempty ∨ s.2.Nonempty) (ord : LinearOrder (Cell a c)) :
    @CMdim _ ord (orderComplex (subcells s)) (((s.1.card/2 : ℕ) : ℤ) + (s.2.card : ℤ) - 2) := by
  classical
  let j := Fin.castAddEmb (n := a) (a+1)
  let up (t : Cell a c) : Cell (a+(a+1)) c := (t.1.map j,t.2)
  have le (x y : Cell a c) : up x ≤ up y ↔ x ≤ y := by
    change x.1.map j ⊆ y.1.map j ∧ x.2 ⊆ y.2 ↔ x.1 ⊆ y.1 ∧ x.2 ⊆ y.2
    simp [up]
  have strict (x y : Cell a c) : up x < up y ↔ x < y := by simp only [lt_iff_le_not_ge,le]
  have mem (t : Cell a c) : up t ∈ subcells (up s) ↔ t ∈ subcells s := by
    simp [subcells,strict,up,Finset.map_nonempty]
  have cm := proper_cell (a := a+(a+1)) (by omega) (up s) (by simpa [up] using even)
    (by simpa [up] using hn) (enumOrder _)
  simp only [up,Finset.card_map] at cm
  apply pull_chart ord (enumOrder _) _ _ up (fun t ht => (mem t).mpr ht) _ (fun x _ y _ => le x y) cm
  intro y hy
  have ss := (Finset.mem_filter.mp hy).2.1.le.1
  let t : Cell a c := (s.1.filter (fun i => j i ∈ y.1),y.2)
  have eq : up t = y := by
    change (t.1.map j,t.2) = y
    refine Prod.ext ?_ rfl
    ext i
    change i ∈ (s.1.filter _).map j ↔ i ∈ y.1
    constructor
    · rintro h
      obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp h
      exact (Finset.mem_filter.mp hk).2
    · intro h
      obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp (ss h)
      exact Finset.mem_map.mpr ⟨k,Finset.mem_filter.mpr ⟨hk,h⟩,rfl⟩
  exact ⟨t,(mem t).mp (eq ▸ hy),eq⟩

theorem positive_cell {a c : ℕ} (s : Cell a c) (oo : LinearOrder (Cell a c)) :
    @CMdim _ oo (orderComplex (cellPos s)) (((s.1.card/2 : ℕ) : ℤ) + (s.2.card : ℤ) - 1) := by
  classical
  letI : DecidableEq (Cell a c) := oo.toDecidableEq
  by_cases even : s.1.card % 2 = 0
  · by_cases hn : s.1.Nonempty ∨ s.2.Nonempty
    · have proper := proper_cell_any s even hn oo
      have eq : cellPos s = insert s (subcells s) := by
        ext t
        simp only [cellPos,subcells,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
        by_cases h : t = s <;> simp_all [lt_iff_le_and_ne]
      let O : PartialOrder (Cell a c) := inferInstance
      let R := Residual.backwards O
      have rev (A : Finset (Cell a c)) : @orderComplex _ R A = @orderComplex _ O A :=
        @Residual.reverse_complex _ O A
      have addTop := @CMdim_adjoin_min _ R _ _ oo (subcells s) s
        (fun x hx => (Finset.mem_filter.mp hx).2.1) _ (by rw [rev]; exact proper)
      rw [rev] at addTop
      rw [eq]
      convert addTop using 1 <;> omega
    · have emp : cellPos s = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro t ht
        obtain ⟨le,_,h|h⟩ := (Finset.mem_filter.mp ht).2
        · exact hn (Or.inl (h.mono le.1))
        · exact hn (Or.inr (h.mono le.2))
      have cm := @cm_small _ oo _ (orderComplex (cellPos s)) (orderComplex_isComplex _)
      have card : s.1 = ∅ ∧ s.2 = ∅ := by simpa [Finset.nonempty_iff_ne_empty] using hn
      have dim : F1.dim (orderComplex (cellPos s)) = -1 := by simp [emp,orderComplex,F1.dim]
      have hc := cm (by omega)
      refine ⟨?_,hc,by simpa [card.1,card.2] using dim⟩
      intro C hC
      unfold F1.facets at hC
      simp only [Finset.mem_filter] at hC
      have h := (mem_orderComplex.mp hC.1).1
      rw [emp,Finset.subset_empty] at h
      simp [h,dim]
  · let W := s.1
    let F (I : Finset (Fin a)) := orderComplex (cellPos (W \ I,s.2))
    let d (i : ℕ) : ℤ := (((W.card-i)/2 : ℕ) : ℤ) + (s.2.card : ℤ) - 1
    have wNon : W.Nonempty := Finset.card_pos.mp (by dsimp [W]; omega)
    have meet (I J : Finset (Fin a)) : F (I ∪ J) = F I ∩ F J := by
      ext C
      simp only [F,Finset.mem_inter,mem_orderComplex]
      have one (t : Cell a c) : t ∈ cellPos (W \ (I ∪ J),s.2) ↔
          t ∈ cellPos (W \ I,s.2) ∧ t ∈ cellPos (W \ J,s.2) := by
        simp only [cellPos,Finset.mem_filter,Finset.mem_univ,true_and,Prod.le_def]
        simp only [Finset.subset_iff,Finset.mem_sdiff,Finset.mem_union]
        grind
      simp only [Finset.subset_iff,one]
      grind
    have cover : W.biUnion (fun i => F {i}) = orderComplex (cellPos s) := by
      ext C
      rw [Finset.mem_biUnion,mem_orderComplex]
      constructor
      · rintro ⟨i,hi,hC⟩
        obtain ⟨sub,ch⟩ := mem_orderComplex.mp hC
        refine ⟨?_,ch⟩
        intro t ht
        obtain ⟨le,e,n⟩ := (Finset.mem_filter.mp (sub ht)).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨le.1.trans Finset.sdiff_subset,le.2⟩,e,n⟩
      · rintro ⟨sub,ch⟩
        rcases C.eq_empty_or_nonempty with rfl | cn
        · exact ⟨wNon.choose,wNon.choose_spec,(orderComplex_isComplex _).1⟩
        obtain ⟨t,ht,maxi⟩ := CMADMAux.chain_greatest cn ch
        obtain ⟨le,e,_⟩ := (Finset.mem_filter.mp (sub ht)).2
        have strict : t.1 ⊂ W := Finset.ssubset_iff_subset_ne.mpr ⟨le.1,fun h => even (by simpa only [h] using e)⟩
        obtain ⟨i,hi,hn⟩ := Finset.exists_of_ssubset strict
        refine ⟨i,hi,mem_orderComplex.mpr ⟨?_,ch⟩⟩
        intro r hr
        obtain ⟨rs,re,rn⟩ := (Finset.mem_filter.mp (sub hr)).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨?_,rs.2⟩,re,rn⟩
        intro j hj
        exact Finset.mem_sdiff.mpr ⟨rs.1 hj,fun h => hn ((Finset.mem_singleton.mp h) ▸ (maxi _ hr).1 hj)⟩
    have ranks (I : Finset (Fin a)) (sub : I ⊆ W) (non : I.Nonempty) : @CMdim _ oo (F I) (d I.card) := by
      have dec : (W \ I).card < s.1.card := by
        rw [Finset.card_sdiff_of_subset sub]; have := Finset.card_pos.mpr non; dsimp [W]; omega
      have h := positive_cell (W \ I,s.2) oo
      simpa [F,d,Finset.card_sdiff_of_subset sub] using h
    have cm := @graded_cover _ _ oo _ W wNon F d meet ranks (by intro i; dsimp [d]; omega)
    rw [cover] at cm
    convert cm using 1 <;> dsimp [d,W] <;> omega
termination_by s.1.card
end FullCells

section Palettes
open CMADMAux (cm_glue_ge)
variable {p n e z : List ℕ}

abbrev Key (a b c : ℕ) := Fin a ⊕ (Fin b ⊕ Fin c)
abbrev Tint := Bool × Bool
abbrev Palette (a b c : ℕ) := Key a b c → Finset Tint

def tint {a b c} : MVx a b c → Key a b c → Option Tint
  | .F s _, .inl i => (s i).map fun v => (false,v)
  | .T t _, .inr (.inl i) => (t i).map fun v => (false,v)
  | .F _ u, .inr (.inr j) => (u j).map fun v => (false,v)
  | .T _ v, .inr (.inr j) => (v j).map fun t => (true,t)
  | _, _ => none

def allowed {a b c} (P : Palette a b c) (x : MVx a b c) :=
  ∀ i v, tint x i = some v → v ∈ P i

noncomputable def chart (p n e z : List ℕ) (P : Palette p.length n.length e.length) : Finset (Finset (MVx p.length n.length e.length)) := by
  classical
  exact (flag (cutVerts p n e z) (nadj p n e z)).filter (fun C => ∀ x ∈ C, allowed P x)

private theorem mem_chart {P : Palette p.length n.length e.length} {C} :
    C ∈ chart p n e z P ↔ C ∈ flag (cutVerts p n e z) (nadj p n e z) ∧ ∀ x ∈ C, allowed P x := by
  classical exact Finset.mem_filter

private theorem coherent {C : Finset (MVx p.length n.length e.length)}
    (hC : C ∈ flag (cutVerts p n e z) (nadj p n e z)) {x y} (hx : x ∈ C) (hy : y ∈ C)
    (i : Key p.length n.length e.length) {k l : Tint} (hk : tint x i = some k) (hl : tint y i = some l) : k = l := by
  by_cases h : x = y
  · subst y; exact Option.some.inj (hk.symm.trans hl)
  have edge := (mem_flag.mp hC).2 x hx y hy h
  have same {m : ℕ} (s t : Fin m → Option Bool) (j : Fin m) (f : Bool → Tint)
      (hi : incl s t = true ∨ incl t s = true) (h : (s j).map f = some k) (h' : (t j).map f = some l) : k = l := by
    rcases hi with hi | hi
    all_goals rcases (of_decide_eq_true hi : ∀ _, _) j with a | a
    all_goals first | (rw [a] at h; contradiction) | (rw [a] at h'; contradiction)
                    | (rw [a] at h; exact Option.some.inj (h.symm.trans h')) | (rw [a] at h'; exact Option.some.inj (h.symm.trans h'))
  cases x <;> cases y <;> cases i with
  | inl i =>
    all_goals simp only [tint,reduceCtorEq] at hk hl
    all_goals simp only [nadj,L40EEQ.nrule,Bool.or_eq_true,Bool.and_eq_true] at edge
    all_goals apply same _ _ i _ _ hk hl; tauto
  | inr i =>
    cases i with
    | inl i =>
      all_goals simp only [tint,reduceCtorEq] at hk hl
      all_goals simp only [nadj,L40EEQ.nrule,Bool.or_eq_true,Bool.and_eq_true] at edge
      all_goals apply same _ _ i _ _ hk hl; tauto
    | inr i =>
      all_goals simp only [tint,reduceCtorEq] at hk hl
      all_goals simp only [nadj,L40EEQ.nrule,Bool.or_eq_true,Bool.and_eq_true,Bool.false_eq_true,false_or,or_false] at edge
      all_goals first
        | (apply same _ _ i _ _ hk hl; tauto)
        | (rcases (of_decide_eq_true edge.2 : ∀ _, _) i with h | h <;> simp_all)

def active {a b c : ℕ} (P : Palette a b c) {k : ℕ} (j : Fin k → Key a b c) :=
  Finset.univ.filter fun i => (P (j i)).Nonempty

abbrev foK {a b c} (i : Fin a) : Key a b c := .inl i
abbrev toK {a b c} (i : Fin b) : Key a b c := .inr (.inl i)
abbrev peK {a b c} (i : Fin c) : Key a b c := .inr (.inr i)

private def breadth {a b c} (P : Palette a b c) (z : List ℕ) : ℤ :=
  (((active P foK).card / 2 : ℕ) : ℤ) + (((active P toK).card / 2 : ℕ) : ℤ) +
    ((active P peK).card : ℤ) - 1 - (if z = [] ∧ ∀ i, (P i).Nonempty then 1 else 0)

def permitsOdd {a b c} (P : Palette a b c) :=
  (∀ i v, v ∈ P (foK i) → v.1 = false) ∧ (∀ i v, v ∈ P (toK i) → v.1 = false)

def paletteSize {a b c} (P : Palette a b c) := ∑ i, (P i).card

def atKey {a b c} (P : Palette a b c) (i : Key a b c) (s : Finset Tint) (j : Key a b c) :=
  if j = i then s else P j

theorem atKey_smaller {a b c} (P : Palette a b c) (i) (s : Finset Tint) (sub : s ⊂ P i) :
    paletteSize (atKey P i s) < paletteSize P := by
  apply Finset.sum_lt_sum
  · intro j _
    by_cases h : j = i <;> simp [atKey,h,Finset.card_le_card sub.le]
  · exact ⟨i,Finset.mem_univ _,by simpa [atKey] using Finset.card_lt_card sub⟩

private theorem breadth_same {a b c} (P Q : Palette a b c) (z : List ℕ)
    (he : ∀ i, (P i).Nonempty ↔ (Q i).Nonempty) : breadth P z = breadth Q z := by
  simp only [breadth,active,he]

private theorem chart_split (P : Palette p.length n.length e.length) (i) (k : Tint) (hk : k ∈ P i) :
    chart p n e z P = chart p n e z (atKey P i {k}) ∪ chart p n e z (atKey P i ((P i).erase k)) := by
  ext C
  simp only [Finset.mem_union,mem_chart]
  constructor
  · rintro ⟨hc,ok⟩
    by_cases hit : ∃ x ∈ C, tint x i = some k
    · obtain ⟨x,hx,hk'⟩ := hit
      refine Or.inl ⟨hc,?_⟩
      intro y hy j l h
      by_cases eq : j = i
      · subst j; simp [atKey,(coherent hc hx hy i hk' h).symm]
      · simpa [atKey,eq] using ok y hy j l h
    · refine Or.inr ⟨hc,?_⟩
      intro y hy j l h
      by_cases eq : j = i
      · subst j
        simp only [atKey,ite_true,Finset.mem_erase]
        exact ⟨fun e => hit ⟨y,hy,by simpa [e] using h⟩,ok y hy i l h⟩
      · simpa [atKey,eq] using ok y hy j l h
  · rintro (⟨hc,ok⟩ | ⟨hc,ok⟩)
    all_goals refine ⟨hc,fun x hx j l h => ?_⟩
    all_goals have v := ok x hx j l h
    all_goals by_cases eq : j = i
    all_goals first | (simpa [atKey,eq] using v) | (subst j; simp [atKey] at v; simp_all)

private theorem chart_meet (P : Palette p.length n.length e.length) (i) (k : Tint) :
    chart p n e z (atKey P i {k}) ∩ chart p n e z (atKey P i ((P i).erase k)) =
      chart p n e z (atKey P i ∅) := by
  ext C
  simp only [Finset.mem_inter,mem_chart]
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

private theorem breadth_blank {a b c} (P : Palette a b c) (z : List ℕ) (i : Key a b c) :
    breadth P z - 1 ≤ breadth (atKey P i ∅) z := by
  have absent : ¬ (z = [] ∧ ∀ j, (atKey P i ∅ j).Nonempty) := by
    rintro ⟨_,h⟩
    simpa [atKey] using h i
  unfold breadth
  rw [if_neg absent]
  have one {m : ℕ} (f : Fin m → Key a b c) (hf : Function.Injective f) (j : Fin m) :
      active (atKey P (f j) ∅) f = (active P f).erase j := by
    ext k
    by_cases eq : k = j <;> simp [active,atKey,eq,hf.eq_iff]
  have other {m : ℕ} (f : Fin m → Key a b c) (h : ∀ j, f j ≠ i) :
      active (atKey P i ∅) f = active P f := by simp [active,atKey,h]
  have low {m : ℕ} (S : Finset (Fin m)) (j) : S.card ≤ (S.erase j).card+1 := by
    by_cases h : j ∈ S
    · exact (Finset.card_erase_add_one h).ge
    · simp [Finset.erase_eq_of_notMem h]
  cases i with
  | inl j =>
    rw [one foK Sum.inl_injective j,other toK (by simp [toK]),other peK (by simp [peK])]
    have := low (active P foK) j
    split <;> omega
  | inr k =>
    cases k with
    | inl j =>
      rw [one toK (Sum.inr_injective.comp Sum.inl_injective) j,other foK (by simp [foK]),other peK (by simp [peK])]
      have := low (active P toK) j
      split <;> omega
    | inr j =>
      rw [one peK (Sum.inr_injective.comp Sum.inr_injective) j,other foK (by simp [foK]),other toK (by simp [toK])]
      have := low (active P peK) j
      split <;> omega

theorem glue_chart_sets {V : Type} [ord : LinearOrder V] (de : DecidableEq (Finset V))
    (K L R J : Finset (Finset V)) (d k : ℤ)
    (cover : K = (letI := de; L ∪ R)) (meet : (letI := de; L ∩ R) = J)
    (l : CMADMAux.CMdim L d) (r : CMADMAux.CMdim R d) (j : CMADMAux.CMdim J k)
    (lower : d - 1 ≤ k) : CMADMAux.CMdim K d := by
  have eq : de = @Finset.decidableEq V ord.toDecidableEq := Subsingleton.elim _ _
  rw [eq] at cover meet
  rw [cover]
  apply cm_glue_ge (n := d) (k := k) l r _ lower
  rw [meet]
  exact j

set_option maxHeartbeats 800000 in
private theorem palette_cm (p n e z : List ℕ)
    (fixed : ∀ P : Palette p.length n.length e.length, permitsOdd P → (∀ i, (P i).card ≤ 1) →
      CMADMAux.CMdim (chart p n e z P) (breadth P z))
    (P : Palette p.length n.length e.length) (legal : permitsOdd P) :
    CMADMAux.CMdim (chart p n e z P) (breadth P z) := by
  classical
  suffices all : ∀ k (P : Palette p.length n.length e.length), permitsOdd P → paletteSize P ≤ k →
      CMADMAux.CMdim (chart p n e z P) (breadth P z) from all _ P legal le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro P legal bound
    by_cases done : ∀ i, (P i).card ≤ 1
    · exact fixed P legal done
    push_neg at done
    obtain ⟨i,hi⟩ := done
    have pn := Finset.card_pos.mp (by omega : 0 < (P i).card)
    obtain ⟨k,hk⟩ := pn
    have singleton : {k} ⊂ P i := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.singleton_subset_iff.mpr hk,fun eq => by rw [← eq,Finset.card_singleton] at hi; omega⟩
    have er := Finset.erase_ssubset hk
    have left : ((P i).erase k).Nonempty := Finset.card_pos.mp (by have := Finset.card_erase_add_one hk; omega)
    have sub {s : Finset Tint} (h : s ⊆ P i) (j) : atKey P i s j ⊆ P j := by
      by_cases eq : j = i <;> simp [atKey,eq,h]
    have leg {s : Finset Tint} (h : s ⊆ P i) : permitsOdd (atKey P i s) :=
      ⟨fun j v hv => legal.1 j v (sub h _ hv),fun j v hv => legal.2 j v (sub h _ hv)⟩
    have smaller (s : Finset Tint) (h : s ⊂ P i) : CMADMAux.CMdim (chart p n e z (atKey P i s)) (breadth (atKey P i s) z) := by
      have decrease := atKey_smaller P i s h
      exact ih _ (decrease.trans_le bound) _ (leg h.le) le_rfl
    have size (s : Finset Tint) (h : s.Nonempty) : breadth (atKey P i s) z = breadth P z := by
      apply breadth_same
      intro j
      by_cases eq : j = i <;> simp [atKey,eq,h,show (P i).Nonempty from ⟨k,hk⟩]
    have l := smaller {k} singleton
    have r := smaller ((P i).erase k) er
    have m := smaller ∅ (Finset.empty_ssubset.mpr ⟨k,hk⟩)
    rw [size _ (Finset.singleton_nonempty _)] at l
    rw [size _ left] at r
    let L := chart p n e z (atKey P i {k})
    let R := chart p n e z (atKey P i ((P i).erase k))
    let J := chart p n e z (atKey P i ∅)
    have meet : L ∩ R = J := chart_meet (p := p) (n := n) (e := e) (z := z) P i k
    have unionEq : chart p n e z P = L ∪ R := chart_split (p := p) (n := n) (e := e) (z := z) P i k hk
    exact glue_chart_sets (V := MVx p.length n.length e.length) inferInstance
      (chart p n e z P) L R J (breadth P z) (breadth (atKey P i ∅) z)
      unionEq meet l r m (breadth_blank P z i)

def allTints {a b c} : Palette a b c
  | .inl _ | .inr (.inl _) => Finset.univ.filter (fun v => v.1 = false)
  | .inr (.inr _) => Finset.univ

theorem cut_of_fixed {p n e z : List ℕ}
    (fixed : ∀ P : Palette p.length n.length e.length, permitsOdd P → (∀ i, (P i).card ≤ 1) →
      CMADMAux.CMdim (chart p n e z P) (breadth P z)) : CutEE p n e z := by
  classical
  have lit (x : MVx p.length n.length e.length) : allowed allTints x := by
    intro i v
    cases i with
    | inl j => cases x <;> simp [tint,allTints] <;> grind
    | inr j => cases j <;> cases x <;> simp [tint,allTints] <;> grind
  have eq : chart p n e z allTints = flag (cutVerts p n e z) (nadj p n e z) := by ext C; simp [mem_chart,lit]
  have univ (i : Key p.length n.length e.length) : (allTints i).Nonempty := by
    refine ⟨(false,false),?_⟩
    cases i with
    | inl => simp [allTints]
    | inr j => cases j <;> simp [allTints]
  have legal : permitsOdd (@allTints p.length n.length e.length) := by
    constructor <;> intro i v <;> simp [foK,toK,allTints]
  have cm := palette_cm p n e z fixed allTints legal
  unfold CutEE
  rw [eq] at cm
  have b : breadth (@allTints p.length n.length e.length) z = rowDim p n e z := by
    simp only [breadth,rowDim,active,univ,Finset.filter_true_of_mem,implies_true,Finset.card_univ,Fintype.card_fin,and_true]
    split <;> omega
  rwa [b] at cm

end Palettes

section Rectangles
open CMADMAux
abbrev PairV (a b c : ℕ) := Cell a c ⊕ Cell b c

def cellComp {a c} (s t : Cell a c) := decide (s ≤ t ∨ t ≤ s)

def box {X Y : Type} [DecidableEq X] [DecidableEq Y] (S : Finset X) (T : Finset Y) : Finset (X ⊕ Y) :=
  S.disjSum T

def mixedEdge {a b c} (A : Cell a c) (B : Cell b c) (tight : Prop) [Decidable tight] :
    PairV a b c → PairV a b c → Bool
  | .inl s,.inl t => cellComp s t
  | .inr u,.inr v => cellComp u v
  | .inl s,.inr v | .inr v,.inl s => decide (¬(tight ∧ s = A ∧ v = B))

def part {a c} (A : Cell a c) (off : Prop) [Decidable off] :=
  (cellPos A).filter (fun x => ¬(off ∧ x = A))

private def mixedV {a b c} (A : Cell a c) (B : Cell b c) (tight : Prop) [Decidable tight] :=
  box (part A (tight ∧ B = (∅,∅))) (part B (tight ∧ A = (∅,∅)))

private def sideRank {a c} (t : Cell a c) : ℤ := ((t.1.card/2 : ℕ) : ℤ) + (t.2.card : ℤ)

private theorem cell_flag {a c} (T : Finset (Cell a c)) :
    @flag _ (enumOrder _) _ T cellComp = orderComplex T := by
  ext C
  rw [@mem_flag _ (enumOrder _) _,mem_orderComplex]
  apply and_congr_right
  intro _
  constructor
  · intro h x hx y hy
    by_cases eq : x = y
    · exact Or.inl eq.le
    · exact of_decide_eq_true (h x hx y hy eq)
  · exact fun h x hx y hy _ => decide_eq_true (h x hx y hy)

theorem box_cm {a b c} (A : Cell a c) (B : Cell b c) (tight : Prop) [Decidable tight]
    (S : Finset (Cell a c)) (T : Finset (Cell b c))
    (cross : ∀ x ∈ S, ∀ y ∈ T, ¬(tight ∧ x = A ∧ y = B))
    {d e : ℤ} (hs : @CMdim _ (enumOrder _) (orderComplex S) d)
    (ht : @CMdim _ (enumOrder _) (orderComplex T) e) :
    @CMdim _ (enumOrder _) (@flag _ (enumOrder _) _ (box S T) (mixedEdge A B tight)) (d+e+1) := by
  classical
  letI := enumOrder (PairV a b c)
  let E := mixedEdge A B tight
  let left : PairV a b c → Prop := fun x => x.isLeft
  apply flag_split left
  · intro x hx hl y hy hr
    cases x with
    | inr x => simp [left] at hl
    | inl x =>
      cases y with
      | inl y => simp [left] at hr
      | inr y =>
        have h := cross x (by simpa [box] using hx) y (by simpa [box] using hy)
        exact ⟨decide_eq_true h,decide_eq_true h⟩
  · let f : PairV a b c → Cell a c := Sum.elim id (fun _ => (∅,∅))
    apply @flag_chart _ _ _ _ (enumOrder _) _ _ S _ cellComp f Sum.inl _ _ _ _ _ _ (by rw [cell_flag]; exact hs)
    · rintro (x|y) h <;> simp_all [left,box,f]
    · intro x hx; simpa [left,box] using hx
    · rintro (x|y) h
      · rfl
      · simp [left] at h
    · intros; rfl
    · rintro (x|u) hx (y|v) hy _ <;> first | rfl | (exfalso; exact Bool.noConfusion (Finset.mem_filter.mp hx).2) | (exfalso; exact Bool.noConfusion (Finset.mem_filter.mp hy).2) | (exfalso; exact (Finset.mem_filter.mp hx).2 rfl) | (exfalso; exact (Finset.mem_filter.mp hy).2 rfl)
  · let f : PairV a b c → Cell b c := Sum.elim (fun _ => (∅,∅)) id
    apply @flag_chart _ _ _ _ (enumOrder _) _ _ T _ cellComp f Sum.inr _ _ _ _ _ _ (by rw [cell_flag]; exact ht)
    · rintro (x|y) h <;> simpa [left,box,f] using h
    · intro x hx; simpa [left,box] using hx
    · rintro (x|y) h
      · simp [left] at h
      · rfl
    · intros; rfl
    · rintro (x|u) hx (y|v) hy _ <;> first | rfl | (exfalso; exact Bool.noConfusion (Finset.mem_filter.mp hx).2) | (exfalso; exact Bool.noConfusion (Finset.mem_filter.mp hy).2) | (exfalso; exact (Finset.mem_filter.mp hx).2 rfl) | (exfalso; exact (Finset.mem_filter.mp hy).2 rfl)

private theorem part_eq_full {a c} (A : Cell a c) {off : Prop} [Decidable off] (h : ¬ off) :
    part A off = cellPos A := by simp [part,h]

private theorem part_eq_proper {a c} (A : Cell a c) {off : Prop} [Decidable off] (h : off) :
    part A off = subcells A := by
  ext x
  simp [part,cellPos,subcells,h,lt_iff_le_and_ne]
  tauto

set_option maxHeartbeats 1000000 in
private theorem mixed_cm {a b c} (A : Cell a c) (B : Cell b c) (tight : Prop) [Decidable tight]
    (raw : tight → A.1.card % 2 = 0 ∧ B.1.card % 2 = 0 ∧ (A ≠ (∅,∅) ∨ B ≠ (∅,∅))) :
    @CMdim _ (enumOrder _) (@flag _ (enumOrder _) _ (mixedV A B tight) (mixedEdge A B tight))
      (sideRank A + sideRank B - 1 - if tight then 1 else 0) := by
  classical
  have pa := positive_cell A (enumOrder _)
  have pb := positive_cell B (enumOrder _)
  change @CMdim _ (enumOrder _) _ (sideRank A - 1) at pa
  change @CMdim _ (enumOrder _) _ (sideRank B - 1) at pb
  have hn {u v : ℕ} (S : Cell u v) (h : S ≠ (∅,∅)) : S.1.Nonempty ∨ S.2.Nonempty := by
    by_contra! no
    exact h (Prod.ext no.1 no.2)
  by_cases h : tight
  · obtain ⟨ea,eb,non⟩ := raw h
    rw [if_pos h]
    by_cases za : A = (∅,∅)
    · have zb := non.resolve_left (not_not_intro za)
      rw [mixedV,part_eq_full _ (by tauto : ¬(tight ∧ B = (∅,∅))),
        part_eq_proper _ (show tight ∧ A = (∅,∅) from ⟨h,za⟩)]
      have pr := proper_cell_any B eb (hn B zb) (enumOrder _)
      have cm := box_cm A B tight _ _ (fun _ _ y hy eq => (Finset.mem_filter.mp hy).2.1.ne eq.2.2) pa pr
      convert cm using 1 <;> unfold sideRank <;> omega
    by_cases zb : B = (∅,∅)
    · rw [mixedV,part_eq_proper _ (show tight ∧ B = (∅,∅) from ⟨h,zb⟩),
        part_eq_full _ (by tauto : ¬(tight ∧ A = (∅,∅)))]
      have pr := proper_cell_any A ea (hn A za) (enumOrder _)
      have cm := box_cm A B tight _ _ (fun x hx _ _ eq => (Finset.mem_filter.mp hx).2.1.ne eq.2.1) pr pb
      convert cm using 1 <;> unfold sideRank <;> omega
    letI := enumOrder (PairV a b c)
    let E := mixedEdge A B tight
    let V := box (cellPos A) (cellPos B)
    let W := box (subcells A) (subcells B)
    let a' : PairV a b c := .inl A
    let b' : PairV a b c := .inr B
    have av : a' ∈ V := by simp [a',V,box,cellPos,ea,hn A za]
    have bv : b' ∈ V := by simp [b',V,box,cellPos,eb,hn B zb]
    have core : CMdim (flag W E) (sideRank A - 2 + (sideRank B - 2) + 1) :=
      box_cm A B tight _ _ (fun x hx _ _ eq => (Finset.mem_filter.mp hx).2.1.ne eq.2.1)
        (proper_cell_any A ea (hn A za) _) (proper_cell_any B eb (hn B zb) _)
    have memW {x : PairV a b c} : x ∈ W ↔ x ∈ V ∧ x ≠ a' ∧ x ≠ b' := by
      cases x <;> simp [V,W,box,a',b',subcells,cellPos,lt_iff_le_and_ne] <;> tauto
    have coneA (x : PairV a b c) (xv : x ∈ V) (xb : x ≠ b') : E a' x = true ∧ E x a' = true := by
      cases x with
      | inl s =>
        have m : s ∈ cellPos A := by simpa [V,box] using xv
        have le := (Finset.mem_filter.mp m).2.1
        simp [E,a',mixedEdge,cellComp,le]
      | inr t =>
        have ne : t ≠ B := fun eq => xb (congrArg Sum.inr eq)
        exact ⟨decide_eq_true (fun bad => ne bad.2.2),decide_eq_true (fun bad => ne bad.2.2)⟩
    have coneB (x : PairV a b c) (xv : x ∈ V) (xa : x ≠ a') : E b' x = true ∧ E x b' = true := by
      cases x with
      | inr t =>
        have m : t ∈ cellPos B := by simpa [V,box] using xv
        have le := (Finset.mem_filter.mp m).2.1
        simp [E,b',mixedEdge,cellComp,le]
      | inl s =>
        have ne : s ≠ A := fun eq => xa (congrArg Sum.inl eq)
        exact ⟨decide_eq_true (fun bad => ne bad.2.1),decide_eq_true (fun bad => ne bad.2.1)⟩
    have missing : E a' b' ≠ true := by simp [E,a',b',mixedEdge,h]
    have la : F1.link (flag V E) {a'} = flag W E := by
      rw [MSQAux.flag_link E av]
      congr 1
      ext x
      rw [mem_neighbours,memW]
      exact ⟨fun ⟨v,u,e,_⟩ => ⟨v,u,fun eq => missing (eq ▸ e)⟩,
        fun ⟨v,u,w⟩ => ⟨v,u,coneA x v w⟩⟩
    have lb : F1.link (flag V E) {b'} = flag W E := by
      rw [MSQAux.flag_link E bv]
      congr 1
      ext x
      rw [mem_neighbours,memW]
      exact ⟨fun ⟨v,u,_,e⟩ => ⟨v,fun eq => missing (eq ▸ e),u⟩,
        fun ⟨v,u,w⟩ => ⟨v,w,coneB x v u⟩⟩
    have one {x : PairV a b c} (m : x ∈ V) : {x} ∈ flag V E := mem_flag.mpr (by simp [m])
    have cm := CMdim_suspension (MSQAux.flag_complex V E) (one av) (one bv) la lb
      (fun C hc ha hb => missing ((mem_flag.mp hc).2 _ ha _ hb (by simp [a',b'])))
      (fun C hc ha hb => mem_flag.mpr ⟨fun x hx => memW.mpr ⟨(mem_flag.mp hc).1 hx,fun eq => ha (eq ▸ hx),fun eq => hb (eq ▸ hx)⟩,
        (mem_flag.mp hc).2⟩) core
    rw [mixedV,part_eq_full _ (by tauto : ¬(tight ∧ B = (∅,∅))),part_eq_full _ (by tauto : ¬(tight ∧ A = (∅,∅)))]
    convert cm using 1 <;> omega
  · rw [if_neg h,mixedV,part_eq_full _ (by tauto : ¬(tight ∧ B = (∅,∅))),
      part_eq_full _ (by tauto : ¬(tight ∧ A = (∅,∅)))]
    have cm := box_cm A B tight _ _ (fun _ _ _ _ t => h t.1) pa pb
    convert cm using 1 <;> omega

end Rectangles

section FixedPalette
open BASEMSAux (Lab)
open CMADMAux (CMdim enumOrder)

variable {a b c : ℕ}

noncomputable def chosen (S : Finset Tint) : Tint :=
  if hn : S.Nonempty then hn.choose else (false,false)

private theorem chosen_eq {S : Finset Tint} (bound : S.card ≤ 1) {v} (hv : v ∈ S) : chosen S = v := by
  have hn : S.Nonempty := ⟨v,hv⟩
  exact (show chosen S = hn.choose by simp [chosen,hn]).trans (Finset.card_le_one.mp bound _ hn.choose_spec _ hv)

def slots {k} (P : Palette a b c) (j : Fin k → Key a b c) (tag : Bool) :=
  Finset.univ.filter (fun i => ∃ v : Bool, (tag,v) ∈ P (j i))

def capF (P : Palette a b c) : Cell a c := (slots P foK false,slots P peK false)
def capT (P : Palette a b c) : Cell b c := (slots P toK false,slots P peK true)
private def tight (P : Palette a b c) (z : List ℕ) : Prop := z = [] ∧ ∀ i, (P i).Nonempty

private instance instDecidableTight (P : Palette a b c) (z : List ℕ) : Decidable (tight P z) := by
  unfold tight
  infer_instance

theorem odd_slots {P : Palette a b c} (legal : permitsOdd P) :
    (capF P).1 = active P foK ∧ (capT P).1 = active P toK := by
  have aux {m} (j : Fin m → Key a b c) (h : ∀ i v, v ∈ P (j i) → v.1 = false) :
      slots P j false = active P j := by
    ext i; simp only [active,slots,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun ⟨v,m⟩ => ⟨_,m⟩,fun ⟨⟨d,v⟩,m⟩ => ⟨v,(h i (d,v) m) ▸ m⟩⟩
  exact ⟨aux foK legal.1,aux toK legal.2⟩

theorem pe_slots {P : Palette a b c} (bd : ∀ i, (P i).card ≤ 1) :
    Disjoint (capF P).2 (capT P).2 ∧ (capF P).2 ∪ (capT P).2 = active P peK := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro i l r
    obtain ⟨u,hu⟩ := (Finset.mem_filter.mp l).2
    obtain ⟨v,hv⟩ := (Finset.mem_filter.mp r).2
    have h := Finset.card_le_one.mp (bd (peK i)) _ hu _ hv
    exact Bool.noConfusion (congrArg Prod.fst h)
  · ext i
    simp only [capF,capT,slots,active,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro (⟨x,h⟩|⟨x,h⟩) <;> exact ⟨_,h⟩
    · rintro ⟨⟨u,v⟩,h⟩; cases u <;> tauto

private theorem tight_iff {P : Palette a b c} (legal : permitsOdd P) (bd : ∀ i, (P i).card ≤ 1) (z) :
    tight P z ↔ z = [] ∧ (capF P).1 = Finset.univ ∧ (capT P).1 = Finset.univ ∧
      (capF P).2 ∪ (capT P).2 = Finset.univ := by
  rw [(odd_slots legal).1,(odd_slots legal).2,(pe_slots bd).2]
  simp only [tight,Finset.eq_univ_iff_forall,active,Finset.mem_filter,Finset.mem_univ,true_and]
  exact and_congr_right fun _ => ⟨fun f => ⟨fun _ => f _,fun _ => f _,fun _ => f _⟩,
    fun ⟨l,m,r⟩ i => by cases i with
                       | inl j => exact l j
                       | inr j => cases j with
                                  | inl k => exact m k
                                  | inr k => exact r k⟩

noncomputable def writeLab {k} (P : Palette a b c) (j : Fin k → Key a b c) (S : Finset (Fin k)) : Lab k :=
  fun i => if i ∈ S then some (chosen (P (j i))).2 else none

def readLab {k} (s : Lab k) := Finset.univ.filter (fun i => s i ≠ none)

theorem read_write {k} (P : Palette a b c) (j : Fin k → Key a b c) (S : Finset (Fin k)) :
    readLab (writeLab P j S) = S := by ext i; by_cases h : i ∈ S <;> simp [readLab,writeLab,h]

def fitsLab {k} (P : Palette a b c) (j : Fin k → Key a b c) (tag : Bool) (s : Lab k) :=
  ∀ i v, s i = some v → (tag,v) ∈ P (j i)

theorem write_fits {k} {P : Palette a b c} (bd : ∀ i, (P i).card ≤ 1)
    (j : Fin k → Key a b c) (tag : Bool) (S : Finset (Fin k)) :
    fitsLab P j tag (writeLab P j S) ↔ S ⊆ slots P j tag := by
  constructor
  · intro ok i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(chosen (P (j i))).2,ok i (chosen (P (j i))).2 (by simp [writeLab,hi])⟩
  · intro sub i v hv
    by_cases m : i ∈ S
    · obtain ⟨t,ht⟩ := (Finset.mem_filter.mp (sub m)).2
      have eq : t = v := by simpa [writeLab,m,chosen_eq (bd _) ht] using hv
      exact eq ▸ ht
    · simp [writeLab,m] at hv

private theorem recover_lab {k} {P : Palette a b c} (bd : ∀ i, (P i).card ≤ 1)
    {j : Fin k → Key a b c} {tag : Bool} {s : Lab k} (ok : fitsLab P j tag s) :
    writeLab P j (readLab s) = s := by
  funext i
  cases h : s i with
  | none => simp [writeLab,readLab,h]
  | some v => simp [writeLab,readLab,h,chosen_eq (bd _) (ok i v h)]

theorem allowed_F (P : Palette a b c) (s : Lab a) (u : Lab c) :
    allowed P (.F s u) ↔ fitsLab P foK false s ∧ fitsLab P peK false u := by
  constructor
  · intro h
    exact ⟨fun i v eq => h (foK i) _ (by simp [foK,tint,eq]),
      fun i v eq => h (peK i) _ (by simp [peK,tint,eq])⟩
  · rintro ⟨hs,hu⟩ (i|i) v eq
    · cases h : s i with
      | none => simp [tint,h] at eq
      | some value =>
        simp only [tint,h,Option.map_some,Option.some.injEq] at eq
        exact eq ▸ hs i value h
    · cases i with
      | inl => contradiction
      | inr j =>
        cases h : u j with
        | none => simp [tint,h] at eq
        | some value =>
          simp only [tint,h,Option.map_some,Option.some.injEq] at eq
          exact eq ▸ hu j value h

theorem allowed_T (P : Palette a b c) (s : Lab b) (u : Lab c) :
    allowed P (.T s u) ↔ fitsLab P toK false s ∧ fitsLab P peK true u := by
  constructor
  · intro h
    exact ⟨fun i v eq => h (toK i) _ (by simp [toK,tint,eq]),
      fun i v eq => h (peK i) _ (by simp [peK,tint,eq])⟩
  · rintro ⟨hs,hu⟩ (i|i) v eq
    · contradiction
    · cases i with
      | inl j =>
        cases h : s j with
        | none => simp [tint,h] at eq
        | some value =>
          simp only [tint,h,Option.map_some,Option.some.injEq] at eq
          exact eq ▸ hs j value h
      | inr j =>
        cases h : u j with
        | none => simp [tint,h] at eq
        | some value =>
          simp only [tint,h,Option.map_some,Option.some.injEq] at eq
          exact eq ▸ hu j value h

noncomputable def enc (P : Palette a b c) : PairV a b c → MVx a b c
  | .inl s => .F (writeLab P foK s.1) (writeLab P peK s.2)
  | .inr t => .T (writeLab P toK t.1) (writeLab P peK t.2)

def dec : MVx a b c → PairV a b c
  | .F s u => .inl (readLab s,readLab u)
  | .T t v => .inr (readLab t,readLab v)
  | .D .. => .inl (∅,∅)

theorem dec_enc (P : Palette a b c) (x : PairV a b c) : dec (enc P x) = x := by
  cases x <;> simp [dec,enc,read_write]

theorem enc_dec {P : Palette a b c} (bd : ∀ i, (P i).card ≤ 1)
    {x : MVx a b c} (ok : allowed P x) (real : ∀ s u t v, x ≠ .D s u t v) : enc P (dec x) = x := by
  cases x with
  | F s u =>
    obtain ⟨hs,hu⟩ := (allowed_F ..).mp ok
    simp [enc,dec,recover_lab bd hs,recover_lab bd hu]
  | T t v =>
    obtain ⟨ht,hv⟩ := (allowed_T ..).mp ok
    simp [enc,dec,recover_lab bd ht,recover_lab bd hv]
  | D s u t v => exact (real _ _ _ _ rfl).elim

private theorem chart_gap {P : Palette a b c} (legal : permitsOdd P) (bd : ∀ i, (P i).card ≤ 1)
    (z : List ℕ) (s : Cell a c) (t : Cell b c) (hs : s ≤ capF P) (ht : t ≤ capT P) :
    gap z (writeLab P foK s.1) (writeLab P toK t.1) (writeLab P peK s.2) (writeLab P peK t.2) ↔
      ¬(tight P z ∧ s = capF P ∧ t = capT P) := by
  classical
  rw [tight_iff legal bd]
  have dis := Finset.disjoint_left.mp (pe_slots bd).1
  have top {m : ℕ} (x : Finset (Fin m)) : x = Finset.univ ↔ ∀ i, i ∈ x := Finset.eq_univ_iff_forall
  have covers : (s.1 = Finset.univ ∧ t.1 = Finset.univ ∧ s.2 ∪ t.2 = Finset.univ) ↔
      (((capF P).1 = Finset.univ ∧ (capT P).1 = Finset.univ ∧ (capF P).2 ∪ (capT P).2 = Finset.univ) ∧
        s = capF P ∧ t = capT P) := by
    constructor
    · rintro ⟨pall,nall,all⟩
      have fe : s.1 = (capF P).1 := Finset.Subset.antisymm hs.1 (pall ▸ Finset.subset_univ _)
      have te : t.1 = (capT P).1 := Finset.Subset.antisymm ht.1 (nall ▸ Finset.subset_univ _)
      have fs : s.2 = (capF P).2 := Finset.Subset.antisymm hs.2 (fun i hi =>
        ((Finset.mem_union.mp ((top _).mp all i)).resolve_right (fun h => dis hi (ht.2 h))))
      have ts : t.2 = (capT P).2 := Finset.Subset.antisymm ht.2 (fun i hi =>
        ((Finset.mem_union.mp ((top _).mp all i)).resolve_left (fun h => dis (hs.2 h) hi)))
      exact ⟨⟨fe ▸ pall,te ▸ nall,by rwa [← fs,← ts]⟩,Prod.ext fe fs,Prod.ext te ts⟩
    · rintro ⟨h,rfl,rfl⟩; exact h
  have miss : gap z (writeLab P foK s.1) (writeLab P toK t.1) (writeLab P peK s.2) (writeLab P peK t.2) ↔
      ¬(z = [] ∧ s.1 = Finset.univ ∧ t.1 = Finset.univ ∧ s.2 ∪ t.2 = Finset.univ) := by
    simp only [gap,top,Finset.mem_union,not_and_or,not_forall,not_or]
    simp [writeLab]
  rw [miss,covers]
  tauto

theorem write_live {k l} (P : Palette a b c) (j : Fin k → Key a b c) (o : Fin l → Key a b c)
    (s : Cell k l) : live (writeLab P j s.1) (writeLab P o s.2) ↔ s.1.Nonempty ∨ s.2.Nonempty := by
  simp [live,writeLab,Finset.Nonempty]

private theorem write_empty {k} (P : Palette a b c) (j : Fin k → Key a b c) : writeLab P j ∅ = noLabel k := by
  funext i; simp [writeLab,noLabel]

variable {p n e z : List ℕ}

private noncomputable def chartVerts (p n e z : List ℕ) (P : Palette p.length n.length e.length) : Finset (MVx p.length n.length e.length) := by
  classical exact (cutVerts p n e z).filter (allowed P)

private theorem chart_flag (p n e z) (P : Palette p.length n.length e.length) :
    chart p n e z P = flag (chartVerts p n e z P) (nadj p n e z) := by
  classical
  ext C
  simp only [mem_chart,mem_flag,chartVerts,Finset.subset_iff,Finset.mem_filter]
  exact ⟨fun ⟨⟨sub,edge⟩,ok⟩ => ⟨fun _ hx => ⟨sub hx,ok _ hx⟩,edge⟩,
    fun ⟨sub,edge⟩ => ⟨⟨fun _ hx => (sub hx).1,edge⟩,fun _ hx => (sub hx).2⟩⟩

private theorem encode_mem (row : Row p n e z) {P : Palette p.length n.length e.length}
    (legal : permitsOdd P) (bd : ∀ i, (P i).card ≤ 1) (x : PairV p.length n.length e.length) :
    enc P x ∈ chartVerts p n e z P ↔ x ∈ mixedV (capF P) (capT P) (tight P z) := by
  classical
  rw [chartVerts,Finset.mem_filter,mem_cut]
  cases x with
  | inl s =>
    have ok : allowed P (enc P (.inl s)) ↔ s ≤ capF P := by
      rw [enc,allowed_F,write_fits bd,write_fits bd]
      rfl
    rw [ok]
    simp only [mixedV,box,Finset.inl_mem_disjSum,part,cellPos,Finset.mem_filter,Finset.mem_univ,true_and]
    have parity := read_write P foK s.1
    unfold readLab at parity
    rw [enc,valid_F row,parity,write_live]
    by_cases sub : s ≤ capF P
    · have g := chart_gap legal bd z s (∅,∅) sub ⟨Finset.empty_subset _,Finset.empty_subset _⟩
      simp only [write_empty] at g
      rw [g]; tauto
    · tauto
  | inr t =>
    have ok : allowed P (enc P (.inr t)) ↔ t ≤ capT P := by
      rw [enc,allowed_T,write_fits bd,write_fits bd]
      rfl
    rw [ok]
    simp only [mixedV,box,Finset.inr_mem_disjSum,part,cellPos,Finset.mem_filter,Finset.mem_univ,true_and]
    have parity := read_write P toK t.1
    unfold readLab at parity
    rw [enc,valid_T row,parity,write_live]
    by_cases sub : t ≤ capT P
    · have g := chart_gap legal bd z (∅,∅) t ⟨Finset.empty_subset _,Finset.empty_subset _⟩ sub
      simp only [write_empty] at g
      rw [g]; tauto
    · tauto

theorem write_inc {a b c k} (P : Palette a b c) (j : Fin k → Key a b c) (X Y : Finset (Fin k)) :
    incl (writeLab P j X) (writeLab P j Y) = true ↔ X ⊆ Y := by
  rw [incl,MSQAux.bool_decision]
  constructor
  · intro h i hi
    by_contra hn
    simpa [writeLab,hi,hn] using h i
  · intro h i
    by_cases hi : i ∈ X
    · simp [writeLab,hi,h hi]
    · simp [writeLab,hi]

private theorem write_ne {a b c k l} (P : Palette a b c) (i : Fin k → Key a b c) (j : Fin l → Key a b c)
    {x y : Cell k l} (ne : x ≠ y) :
    ¬(writeLab P i x.1 = writeLab P i y.1 ∧ writeLab P j x.2 = writeLab P j y.2) := by
  rintro ⟨l,r⟩
  apply ne
  exact Prod.ext (by simpa [read_write] using congrArg readLab l) (by simpa [read_write] using congrArg readLab r)

private theorem level_comparable {a b c} (P : Palette a b c) {l m : List ℕ} (hp : BASEMSAux.Pos l) (hm : BASEMSAux.Pos m)
    (i : Fin l.length → Key a b c) (j : Fin m.length → Key a b c)
    {s t : Cell l.length m.length} (ne : s ≠ t) (le : s ≤ t) :
    lsize l (writeLab P i s.1) + lsize m (writeLab P j s.2) + 1 ≠
      lsize l (writeLab P i t.1) + lsize m (writeLab P j t.2) + 1 :=
  BASEMSAux.nested_ne hp hm (write_ne P i j ne) (of_decide_eq_true ((write_inc ..).mpr le.1))
    (of_decide_eq_true ((write_inc ..).mpr le.2))

private theorem encode_edge (row : Row p n e z) {P : Palette p.length n.length e.length}
    (legal : permitsOdd P) (bd : ∀ i, (P i).card ≤ 1)
    {x y : PairV p.length n.length e.length} (hx : enc P x ∈ chartVerts p n e z P)
    (hy : enc P y ∈ chartVerts p n e z P) (ne : x ≠ y) :
    nadj p n e z (enc P x) (enc P y) = true ↔ mixedEdge (capF P) (capT P) (tight P z) x y = true := by
  classical
  have pe : BASEMSAux.Pos e := fun i hi => (row.2.2.1 i hi).2
  have ppos : BASEMSAux.Pos p := fun i hi => by have := row.1 i hi; omega
  have npos : BASEMSAux.Pos n := fun i hi => by have := row.2.1 i hi; omega
  have mix (s : Cell p.length e.length) (t : Cell n.length e.length)
      (hs : enc P (.inl s) ∈ chartVerts p n e z P) (ht : enc P (.inr t) ∈ chartVerts p n e z P) :
      nadj p n e z (enc P (.inl s)) (enc P (.inr t)) = true ↔ ¬(tight P z ∧ s = capF P ∧ t = capT P) := by
    obtain ⟨v₁,h₁⟩ := Finset.mem_filter.mp hs
    obtain ⟨v₂,h₂⟩ := Finset.mem_filter.mp ht
    have a₁ := (allowed_F ..).mp h₁
    have a₂ := (allowed_T ..).mp h₂
    have ls : s ≤ capF P := ⟨(write_fits bd ..).mp a₁.1,(write_fits bd ..).mp a₁.2⟩
    have lt : t ≤ capT P := ⟨(write_fits bd ..).mp a₂.1,(write_fits bd ..).mp a₂.2⟩
    have dis : disj (writeLab P peK s.2) (writeLab P peK t.2) = true := by
      apply decide_eq_true
      intro j
      by_cases use : j ∈ s.2
      · have no : j ∉ t.2 := fun h => Finset.disjoint_left.mp (pe_slots bd).1 (ls.2 use) (lt.2 h)
        simp [writeLab,no]
      · simp [writeLab,use]
    rw [enc,enc,edge_FT row _ _ _ _ (mem_cut.mp v₁) (mem_cut.mp v₂),chart_gap legal bd z s t ls lt]
    exact and_iff_right dis
  cases x <;> cases y
  case inl.inl s t =>
    have diff : s ≠ t := fun h => ne (congrArg Sum.inl h)
    have l := level_comparable P ppos pe foK peK diff
    have r := level_comparable P ppos pe foK peK diff.symm
    simp only [enc,nadj,L40EEQ.nrule,levF,mixedEdge,cellComp,Bool.or_eq_true,Bool.and_eq_true,
      Bool.not_eq_true',decide_eq_false_iff_not,MSQAux.bool_decision,write_inc]
    change _ ↔ (s.1 ⊆ t.1 ∧ s.2 ⊆ t.2) ∨ (t.1 ⊆ s.1 ∧ t.2 ⊆ s.2)
    change (s.1 ⊆ t.1 ∧ s.2 ⊆ t.2) → _ at l
    change (t.1 ⊆ s.1 ∧ t.2 ⊆ s.2) → _ at r
    grind
  case inr.inr s t =>
    have diff : s ≠ t := fun h => ne (congrArg Sum.inr h)
    have l := level_comparable P npos pe toK peK diff
    have r := level_comparable P npos pe toK peK diff.symm
    simp only [enc,nadj,L40EEQ.nrule,levT,mixedEdge,cellComp,Bool.or_eq_true,Bool.and_eq_true,
      Bool.not_eq_true',decide_eq_false_iff_not,MSQAux.bool_decision,write_inc]
    change _ ↔ (s.1 ⊆ t.1 ∧ s.2 ⊆ t.2) ∨ (t.1 ⊆ s.1 ∧ t.2 ⊆ s.2)
    change (s.1 ⊆ t.1 ∧ s.2 ⊆ t.2) → _ at l
    change (t.1 ⊆ s.1 ∧ t.2 ⊆ s.2) → _ at r
    grind
  case inl.inr s t => exact (mix s t hx hy).trans ⟨decide_eq_true,of_decide_eq_true⟩
  case inr.inl t s =>
    have sw : ∀ x y, nadj p n e z x y = nadj p n e z y x := fun _ _ => Bool.or_comm ..
    rw [sw]
    exact (mix s t hy hx).trans ⟨decide_eq_true,of_decide_eq_true⟩

theorem fixed_chart (row : Row p n e z) (P : Palette p.length n.length e.length)
    (legal : permitsOdd P) (bd : ∀ i, (P i).card ≤ 1) :
    CMdim (chart p n e z P) (breadth P z) := by
  classical
  have raw (h : tight P z) : (capF P).1.card % 2 = 0 ∧ (capT P).1.card % 2 = 0 ∧
      (capF P ≠ (∅,∅) ∨ capT P ≠ (∅,∅)) := by
    obtain ⟨zero,po,no,pe⟩ := (tight_iff legal bd z).mp h
    subst z
    have npar := row.2.2.2.2.2.1
    have rank := row.2.2.2.2.1
    have nn := row.2.2.2.2.2.2
    simp only [List.length_nil,add_zero] at npar
    simp only [L40EEQ.rk,List.sum_nil,add_zero] at rank nn
    have pp := BASEMSAux.sum_parity p 1 row.1
    have np := BASEMSAux.sum_parity n 1 row.2.1
    have ep := BASEMSAux.sum_parity e 0 (fun l hl => (row.2.2.1 l hl).1)
    norm_num at pp np ep
    refine ⟨by rw [po,Finset.card_univ,Fintype.card_fin]; omega,by simpa [no] using npar,?_⟩
    by_contra! emp
    have zp : p.length = 0 := by simpa [emp.1] using congrArg Finset.card po.symm
    have zn : n.length = 0 := by simpa [emp.2] using congrArg Finset.card no.symm
    have ze : e.length = 0 := by simpa [emp.1,emp.2] using congrArg Finset.card pe.symm
    simp_all
  have cm := mixed_cm (capF P) (capT P) (tight P z) raw
  have re (x) (hx : x ∈ chartVerts p n e z P) : enc P (dec x) = x := by
    apply enc_dec bd (Finset.mem_filter.mp hx).2
    intro s u t v eq
    have xm := mem_cut.mp (Finset.mem_filter.mp hx).1
    subst x; contradiction
  have toM (x) (hx : x ∈ chartVerts p n e z P) := (encode_mem row legal bd (dec x)).mp (by rwa [re x hx])
  rw [chart_flag]
  have dim : breadth P z = sideRank (capF P) + sideRank (capT P) - 1 - (if tight P z then 1 else 0) := by
    have sizes := Finset.card_union_of_disjoint (pe_slots bd).1
    rw [(pe_slots bd).2] at sizes
    simp only [breadth,sideRank,(odd_slots legal).1,(odd_slots legal).2,tight]
    omega
  rw [dim]
  apply @flag_chart _ _ _ _ (enumOrder _) _ _ _ _ _ dec (enc P) toM
    (fun y hy => (encode_mem row legal bd y).mpr hy) re (fun x _ => dec_enc P x) _ _ cm
  intro x hx y hy ne
  have eqx := re x hx
  have eqy := re y hy
  have different : dec x ≠ dec y := fun eq => ne (eqx.symm.trans ((congrArg (enc P) eq).trans eqy))
  have ed := encode_edge row legal bd (x := dec x) (y := dec y) (by rwa [eqx]) (by rwa [eqy]) different
  rwa [eqx,eqy] at ed

end FixedPalette

end EEQAux

theorem unitProof_EEQ : L40EEQ.EEQ := by
  apply EEQAux.of_cut
  intro p n e z row
  exact EEQAux.cut_of_fixed (EEQAux.fixed_chart row)
