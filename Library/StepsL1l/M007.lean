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
public import Library.StepsL1l.M005
public import Library.StepsL1l.M006

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace MSQAux

open CMADMAux L40MS L40MSQ

theorem bool_decision (P : Prop) (d : Decidable P) : @decide P d = true ↔ P :=
  @decide_eq_true_iff P d

section Flags

variable {V : Type} [LinearOrder V] [Fintype V]

def flag (S : Finset V) (E : V → V → Bool) : Finset (Finset V) :=
  S.powerset.filter (fun C => ∀ x ∈ C, ∀ y ∈ C, x ≠ y → E x y = true)

theorem mem_flag {S : Finset V} {E : V → V → Bool} {C : Finset V} :
    C ∈ flag S E ↔ C ⊆ S ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → E x y = true := by
  simp [flag]

theorem flag_complex (S : Finset V) (E : V → V → Bool) : F1.IsComplex (flag S E) := by
  constructor
  · exact mem_flag.mpr (by simp)
  · intro C hc D sub
    obtain ⟨hs, hp⟩ := mem_flag.mp hc
    exact mem_flag.mpr ⟨sub.trans hs, fun x hx y hy => hp x (sub hx) y (sub hy)⟩

theorem flag_map {W : Type} [LinearOrder W] [Fintype W]
    {S : Finset V} {T : Finset W} {E : V → V → Bool} {R : W → W → Bool}
    (f : V → W) (hS : ∀ x ∈ S, f x ∈ T)
    (he : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → E x y = true → R (f x) (f y) = true)
    (C : Finset V) (hc : C ∈ flag S E) : C.image f ∈ flag T R := by
  obtain ⟨sub, pairs⟩ := mem_flag.mp hc
  apply mem_flag.mpr
  refine ⟨Finset.image_subset_iff.mpr (fun x hx => hS x (sub hx)), ?_⟩
  intro v hv w hw ne
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw
  have nxy : x ≠ y := fun h => ne (congrArg f h)
  exact he x (sub hx) y (sub hy) nxy (pairs x hx y hy nxy)

theorem flag_chart {W : Type} [LinearOrder W] [Fintype W]
    {S : Finset V} {T : Finset W} {E : V → V → Bool} {R : W → W → Bool}
    (f : V → W) (g : W → V) (forward : ∀ x ∈ S, f x ∈ T)
    (back : ∀ y ∈ T, g y ∈ S) (gf : ∀ x ∈ S, g (f x) = x)
    (fg : ∀ y ∈ T, f (g y) = y)
    (edge : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (E x y = true ↔ R (f x) (f y) = true))
    {d : ℤ} (cm : CMdim (flag T R) d) : CMdim (flag S E) d := by
  apply CMdim_of_maps (flag_complex S E) f g
  · exact flag_map f forward (fun x hx y hy h => (edge x hx y hy h).mp)
  · apply flag_map g back
    intro x hx y hy ne h
    have nd : g x ≠ g y := fun e => ne (by simpa only [fg x hx, fg y hy] using congrArg f e)
    apply (edge _ (back x hx) _ (back y hy) nd).mpr
    rwa [fg x hx, fg y hy]
  · exact fun _ hc x hx => gf x ((mem_flag.mp hc).1 hx)
  · exact fun _ hc x hx => fg x ((mem_flag.mp hc).1 hx)
  · exact cm

def neighbours (S : Finset V) (E : V → V → Bool) (v : V) : Finset V :=
  S.filter (fun x => x ≠ v ∧ E v x = true ∧ E x v = true)

theorem mem_neighbours {S : Finset V} {E : V → V → Bool} {v x : V} :
    x ∈ neighbours S E v ↔ x ∈ S ∧ x ≠ v ∧ E v x = true ∧ E x v = true :=
  Finset.mem_filter

theorem flag_link {S : Finset V} (E : V → V → Bool) {v : V} (hv : v ∈ S) :
    F1.link (flag S E) {v} = flag (neighbours S E v) E := by
  ext C
  simp only [F1.link, Finset.mem_filter, Finset.disjoint_singleton_right, Finset.union_singleton,
    mem_flag]
  constructor
  · rintro ⟨⟨sub,pairs⟩, absent, _, ins⟩
    refine ⟨?_, pairs⟩
    intro x hx
    have ne : x ≠ v := fun e => absent (e ▸ hx)
    exact Finset.mem_filter.mpr ⟨sub hx,ne,ins _ (Finset.mem_insert_self ..) _
      (Finset.mem_insert_of_mem hx) ne.symm, ins _ (Finset.mem_insert_of_mem hx) _
        (Finset.mem_insert_self ..) ne⟩
  · rintro ⟨sub,pairs⟩
    have get {x} (hx : x ∈ C) := Finset.mem_filter.mp (sub hx)
    have hs : C ⊆ S := fun x hx => (get hx).1
    refine ⟨⟨hs,pairs⟩,fun h => (get h).2.1 rfl,Finset.insert_subset hv hs,?_⟩
    intro x hx y hy ne
    simp only [Finset.mem_insert] at hx hy
    rcases hx with ex | xc <;> rcases hy with ey | yc
    · exact (ne (ex.trans ey.symm)).elim
    · exact ex.symm ▸ (get yc).2.2.1
    · exact ey.symm ▸ (get xc).2.2.2
    · exact pairs x xc y yc ne

theorem flag_split {S : Finset V} {E : V → V → Bool} (P : V → Prop) [DecidablePred P]
    (cross : ∀ x ∈ S, P x → ∀ y ∈ S, ¬ P y → E x y = true ∧ E y x = true)
    {d e : ℤ} (left : CMdim (flag (S.filter P) E) d)
    (right : CMdim (flag (S.filter (fun x => ¬ P x)) E) e) :
    CMdim (flag S E) (d+e+1) := by
  apply CMdim_split (flag_complex S E) P (L := flag (S.filter P) E)
    (U := flag (S.filter (fun x => ¬ P x)) E) _ _ _ left right
  · intro C
    constructor
    · intro hc
      obtain ⟨sub,pairs⟩ := mem_flag.mp hc
      refine ⟨C.filter P, mem_flag.mpr ⟨Finset.filter_subset_filter P sub, ?_⟩,
        C.filter (fun x => ¬ P x), mem_flag.mpr ⟨Finset.filter_subset_filter _ sub, ?_⟩, ?_⟩
      · exact fun x hx y hy => pairs x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
      · exact fun x hx y hy => pairs x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
      · ext x
        simp only [Finset.mem_union,Finset.mem_filter]
        tauto
    · rintro ⟨A,ha,B,hb,rfl⟩
      obtain ⟨sa,ea⟩ := mem_flag.mp ha
      obtain ⟨sb,eb⟩ := mem_flag.mp hb
      have a {x} (hx : x ∈ A) := Finset.mem_filter.mp (sa hx)
      have b {x} (hx : x ∈ B) := Finset.mem_filter.mp (sb hx)
      refine mem_flag.mpr ⟨Finset.union_subset (sa.trans (Finset.filter_subset ..))
        (sb.trans (Finset.filter_subset ..)), ?_⟩
      intro x hx y hy ne
      rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
      · exact ea x hx y hy ne
      · exact (cross x (a hx).1 (a hx).2 y (b hy).1 (b hy).2).1
      · exact (cross y (a hy).1 (a hy).2 x (b hx).1 (b hx).2).2
      · exact eb x hx y hy ne
  · exact fun _ hc _ hx => (Finset.mem_filter.mp ((mem_flag.mp hc).1 hx)).2
  · exact fun _ hc _ hx => (Finset.mem_filter.mp ((mem_flag.mp hc).1 hx)).2

theorem flag_attach {S : Finset V} {E : V → V → Bool} {v : V} (hv : v ∉ S) {d : ℤ}
    (old : CMdim (flag S E) d) (lk : CMdim (flag (neighbours (insert v S) E v) E) (d-1)) :
    CMdim (flag (insert v S) E) d := by
  apply CMdim_attach_vertex (flag_complex ..) v _ d _ (by rwa [flag_link E (Finset.mem_insert_self ..)])
  · apply mem_flag.mpr
    simp
  · convert old using 2
    ext C
    simp only [Finset.mem_filter, mem_flag]
    constructor
    · rintro ⟨⟨hs,hp⟩,hn⟩
      exact ⟨fun x hx => (Finset.mem_insert.mp (hs hx)).resolve_left (fun e => hn (e ▸ hx)),hp⟩
    · rintro ⟨hs,hp⟩
      exact ⟨⟨hs.trans (Finset.subset_insert ..),hp⟩,fun h => hv (hs h)⟩

end Flags

section Sweep

variable {V : Type} [LinearOrder V] [Fintype V]

/-- Initial segments may split ties. All vertices in the fixed base are present. -/
def Initial (B T : Finset V) (r : V → ℕ) (S : Finset V) : Prop :=
  B ⊆ S ∧ S ⊆ T ∧ ∀ v ∈ S, v ∉ B → ∀ u ∈ T, r u < r v → u ∈ S

def past (B T : Finset V) (r : V → ℕ) (v : V) : Finset V :=
  T.filter (fun u => u ∈ B ∨ r u < r v)

theorem mem_past {B T : Finset V} {r : V → ℕ} {v x : V} :
    x ∈ past B T r v ↔ x ∈ T ∧ (x ∈ B ∨ r x < r v) := Finset.mem_filter

theorem sweep {B T : Finset V} {r : V → ℕ} {E : V → V → Bool} {d : ℤ}
    (base : CMdim (flag B E) d)
    (ties : ∀ v ∈ T, v ∉ B → ∀ u ∈ T, u ∉ B → u ≠ v → r u = r v → E v u ≠ true)
    (links : ∀ v ∈ T, v ∉ B → CMdim (flag (neighbours (past B T r v) E v) E) (d-1))
    (S : Finset V) (stage : Initial B T r S) : CMdim (flag S E) d := by
  classical
  by_cases same : S = B
  · rwa [same]
  have someCap : (S \ B).Nonempty := Finset.sdiff_nonempty.mpr (fun h => same (Finset.Subset.antisymm h stage.1))
  obtain ⟨v,hv,maximal⟩ := (S \ B).exists_max_image r someCap
  obtain ⟨vs,nb⟩ := Finset.mem_sdiff.mp hv
  have vt := stage.2.1 vs
  have smaller : Initial B T r (S.erase v) := by
    refine ⟨fun x hx => Finset.mem_erase.mpr ⟨fun e => nb (e ▸ hx),stage.1 hx⟩,
      (Finset.erase_subset ..).trans stage.2.1, ?_⟩
    intro x hx xb y yt ry
    have xs := (Finset.mem_erase.mp hx).2
    have rx := maximal x (Finset.mem_sdiff.mpr ⟨xs,xb⟩)
    exact Finset.mem_erase.mpr ⟨fun eq => by subst y; omega,stage.2.2 x xs xb y yt ry⟩
  have ih := sweep base ties links (S.erase v) smaller
  have eqN : neighbours S E v = neighbours (past B T r v) E v := by
    ext u
    simp only [neighbours,past,Finset.mem_filter]
    constructor
    · rintro ⟨us,ne,vu,uv⟩
      refine ⟨⟨stage.2.1 us,?_⟩,ne,vu,uv⟩
      by_cases ub : u ∈ B
      · exact Or.inl ub
      · have le := maximal u (Finset.mem_sdiff.mpr ⟨us,ub⟩)
        exact Or.inr (lt_of_le_of_ne le (fun he => ties v vt nb u (stage.2.1 us) ub ne he vu))
    · rintro ⟨⟨ut,ub | lt⟩,h⟩
      · exact ⟨stage.1 ub,h⟩
      · exact ⟨stage.2.2 v vs nb u ut lt,h⟩
  have add := flag_attach (Finset.notMem_erase v S) ih
  rw [Finset.insert_erase vs,eqN] at add
  exact add (links v vt nb)
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem vs

end Sweep

abbrev Vertex (p n e : List ℕ) := QVx p.length n.length e.length (rk p n e + 1)

section Windows

variable {e : List ℕ}
abbrev Items (e : List ℕ) := Fin e.length → Option (Bool × Bool)

/-- Strict containment of the second interval, with compatible items. -/
def Inside (a : ℕ) (I : Items e) (b : ℕ) (J : Items e) : Prop :=
  a ≤ b ∧ beta e b J ≤ beta e a I ∧ (a < b ∨ beta e b J < beta e a I) ∧ inclI J I = true

def ApartWin (a : ℕ) (I : Items e) (b : ℕ) (J : Items e) : Prop :=
  (beta e a I ≤ b ∨ beta e b J ≤ a) ∧ disjI I J = true

theorem capcap_iff (a : ℕ) (I : Items e) (b : ℕ) (J : Items e) :
    capcap e a I b J = true ↔ Inside a I b J ∨ Inside b J a I ∨ ApartWin a I b J := by
  have := show a < beta e a I by unfold beta; omega
  have := show b < beta e b J by unfold beta; omega
  simp only [capcap,Inside,ApartWin,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    Bool.and_eq_false_iff,decide_eq_false_iff_not,decide_eq_true_eq]
  grind

theorem apart_symm {a b : ℕ} {I J : Items e} (h : ApartWin a I b J) : ApartWin b J a I := by
  refine ⟨h.1.symm,?_⟩
  simpa only [disjI,decide_eq_true_eq,or_comm] using h.2

theorem incl_trans {k : ℕ} {I J H : Fin k → Option (Bool × Bool)}
    (h : inclI I J = true) (t : inclI J H = true) : inclI I H = true := by
  simp only [inclI,decide_eq_true_eq] at *
  intro u
  rcases h u with h | h
  · exact Or.inl h
  · simpa only [h] using t u

theorem inside_trans {a b c : ℕ} {I J H : Items e} (h : Inside a I b J) (k : Inside b J c H) :
    Inside a I c H := by
  obtain ⟨l,r,strict,i⟩ := h
  obtain ⟨l',r',_,i'⟩ := k
  exact ⟨l.trans l',r'.trans r,by omega,incl_trans i' i⟩

theorem inside_apart {a b c : ℕ} {I J H : Items e} (h : Inside a I b J) (k : ApartWin a I c H) :
    ApartWin b J c H := by
  obtain ⟨left,right,_,inc⟩ := h
  obtain ⟨bounds,dis⟩ := k
  refine ⟨by omega,?_⟩
  simp only [disjI,inclI,decide_eq_true_eq] at *
  intro u
  rcases inc u with h | h
  · exact Or.inl h
  · simpa only [h] using dis u

theorem restrict_capN {p n : List ℕ} {a b : ℕ} {I J : Items e}
    (inside : Inside a I b J) (v : MVx p.length n.length e.length)
    (h : capN p n e a I v = true) : capN p n e b J v = true := by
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
  cases v <;> simp only [capN,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  all_goals rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  all_goals first | exact Or.inl ⟨by omega, av _ h₂⟩ | exact Or.inr ⟨by omega,ori _ h₂⟩
                  | exact Or.inr ⟨by omega,half _ h₂⟩ | exact Or.inl ⟨by omega,ori _ h₂⟩

theorem qadj_swap {p n e} (x y : Vertex p n e) :
    qadj p n e x y = true ↔ qadj p n e y x = true := by
  cases x <;> cases y
  · simp only [qadj,adj,Bool.or_eq_true,or_comm]
  · rfl
  · rfl
  · simp only [qadj,capcap_iff]
    constructor <;> rintro (h | h | h)
    all_goals first | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr (apart_symm h))

def insideV {p n e} (a : ℕ) (I : Items e) : Vertex p n e → Prop
  | .N _ => False
  | .C b J => Inside a I b.val J

theorem window_cross {p n e} {a : Fin (rk p n e + 1)} {I : Items e} {x y : Vertex p n e}
    (inner : insideV a.val I x) (outer : ¬ insideV a.val I y)
    (edge : qadj p n e (.C a I) y = true) : qadj p n e x y = true ∧ qadj p n e y x = true := by
  suffices h : qadj p n e x y = true from ⟨h,(qadj_swap x y).mp h⟩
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

def isBase {p n e} : Vertex p n e → Bool
  | .N _ => true
  | .C _ _ => false

def baseVerts (p n e) := (qverts p n e).filter (isBase (p := p) (n := n) (e := e) · = true)

theorem mem_base {p n e} {v : Vertex p n e} :
    v ∈ baseVerts p n e ↔ v ∈ qverts p n e ∧ isBase v = true := Finset.mem_filter

theorem mem_qv {p n e} {v : Vertex p n e} :
    v ∈ qverts p n e ↔ isQVx p n e v = true := by
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

theorem mem_nv {p n e} {v : MVx p.length n.length e.length} :
    v ∈ verts p n e ↔ isVx p n e v = true :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

theorem flag_qms (p n e) : flag (qverts p n e) (qadj p n e) = QMS p n e := by
  ext C
  rw [mem_flag,QMS,Finset.mem_filter,Finset.mem_powerset]

theorem flag_nms (p n e) : flag (verts p n e) (adj p n e) = NMS p n e := by
  ext C
  rw [mem_flag,NMS,Finset.mem_filter,Finset.mem_powerset]

abbrev rowDim (p n e : List ℕ) : ℤ :=
  (((p.length - 1) / 2 : ℕ) : ℤ) + ((n.length / 2 : ℕ) : ℤ) + (e.length : ℤ)

theorem base_cm {p n e : List ℕ} (h : IsMSRow p n e) :
    CMdim (flag (baseVerts p n e) (qadj p n e)) (rowDim p n e) := by
  let f : Vertex p n e → MVx p.length n.length e.length
    | .N v => v
    | .C _ _ => .F (fun _ => none) (fun _ => none)
  apply flag_chart (T := verts p n e) (R := adj p n e) f QVx.N
  · intro x hx
    rcases mem_base.mp hx with ⟨h',base⟩
    cases x with
    | N => exact mem_nv.mpr (mem_qv.mp h')
    | C => contradiction
  · intro x hx
    exact mem_base.mpr ⟨mem_qv.mpr (mem_nv.mp hx),rfl⟩
  · intro x hx
    cases x with
    | N => rfl
    | C => exact Bool.noConfusion (mem_base.mp hx).2
  · intros; rfl
  · intro x hx y hy ne
    cases x <;> cases y <;> first | rfl | exact Bool.noConfusion (mem_base.mp hx).2
                                   | exact Bool.noConfusion (mem_base.mp hy).2
  · rw [flag_nms]
    exact unitProof_BASEMS p n e h

theorem no_caps {p n : List ℕ} (row : IsMSRow p n []) :
    CMdim (QMS p n []) (rowDim p n []) := by
  have eq : qverts p n [] = baseVerts p n [] := by
    ext v
    cases v with
    | N => rw [mem_base]; exact (and_iff_left rfl).symm
    | C al I =>
      rw [mem_base,mem_qv]
      simp [isQVx,beta,capU]
  rw [← flag_qms]
  rw [eq]
  exact base_cm row

/-- Sweep by the left endpoint first. Earlier strictly contained caps then share the
left endpoint, so their faces are chains in a proper Boolean interval. -/
def capRank {p n e} : Vertex p n e → ℕ
  | .N _ => 0
  | .C a I => (rk p n e + 1) * a.val + capU e I

theorem cap_facts {p n e : List ℕ} {a : Fin (rk p n e + 1)} {I : Items e} :
    QVx.C a I ∈ qverts p n e ↔ a.val % 2 = 1 ∧ a.val ≤ rk p n e ∧
      beta e a I % 2 = 1 ∧ beta e a I ≤ rk p n e ∧ 2 ≤ capU e I := by
  have oq (x : ℕ) : qv p n e x = true ↔ x % 2 = 1 ∧ x ≤ rk p n e :=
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
  simp only [isQVx,Bool.and_eq_true,oq,diff]
  tauto

private theorem valid_width {p n e} {a : Fin (rk p n e + 1)} {I : Items e}
    (h : QVx.C a I ∈ qverts p n e) : capU e I ≤ rk p n e := by
  have bound := (cap_facts.mp h).2.2.2.1
  unfold beta at bound
  omega

theorem width_key_lt {N k l u v : ℕ} (hk : k < l) (hu : u ≤ N) :
    (N+1)*k+u < (N+1)*l+v := by
  have h := Nat.mul_le_mul_left (N+1) (show k+1 ≤ l from hk)
  rw [Nat.mul_add,Nat.mul_one] at h
  omega

theorem rank_ties (p n e : List ℕ) :
    ∀ v ∈ qverts p n e, v ∉ baseVerts p n e → ∀ u ∈ qverts p n e, u ∉ baseVerts p n e →
      u ≠ v → capRank u = capRank v → qadj p n e v u ≠ true := by
  intro v hv vb u hu ub _ eq
  cases v with
  | N => exact (vb (Finset.mem_filter.mpr ⟨hv,rfl⟩)).elim
  | C a I =>
    cases u with
    | N => exact (ub (Finset.mem_filter.mpr ⟨hu,rfl⟩)).elim
    | C b J =>
      have wa := valid_width hv
      have wb := valid_width hu
      change (rk p n e + 1) * b.val + capU e J =
        (rk p n e + 1) * a.val + capU e I at eq
      have al : a.val = b.val := by
        rcases lt_trichotomy a.val b.val with h | h | h
        · exact False.elim ((ne_of_lt (width_key_lt (v := capU e J) h wa)) eq.symm)
        · exact h
        · exact False.elim ((ne_of_lt (width_key_lt (v := capU e I) h wb)) eq)
      have wt : capU e J = capU e I := by rw [al] at eq; omega
      simp [qadj,capcap,al,wt,beta]

noncomputable def preNeighbours {p n e} (a : Fin (rk p n e + 1)) (I : Items e) :=
  neighbours (past (baseVerts p n e) (qverts p n e) capRank (.C a I)) (qadj p n e) (.C a I)

def support {e} (I : Items e) := Finset.univ.filter (fun u => (I u).isSome)

noncomputable def innerVerts {p n e} (a : Fin (rk p n e + 1)) (I : Items e) : Finset (Vertex p n e) := by
  classical
  exact (preNeighbours a I).filter (insideV a.val I)

noncomputable def outerVerts {p n e} (a : Fin (rk p n e + 1)) (I : Items e) : Finset (Vertex p n e) := by
  classical
  exact (preNeighbours a I).filter (fun x => ¬ insideV a.val I x)

section BooleanInside

variable {p n e : List ℕ}

def restrictI (I : Items e) (S : Finset (Fin e.length)) : Items e :=
  fun u => if u ∈ S then I u else none

theorem support_iff {I : Items e} {u} : u ∈ support I ↔ I u ≠ none := by
  simp [support,Option.isSome_iff_ne_none]

theorem support_restrict {I : Items e} {S} (h : S ⊆ support I) :
    support (restrictI I S) = S := by
  ext u
  rw [support_iff]
  by_cases hu : u ∈ S <;> simp [restrictI,hu]
  exact support_iff.mp (h hu)

theorem restrict_self {I J : Items e} (h : inclI J I = true) :
    restrictI I (support J) = J := by
  funext u
  rcases (of_decide_eq_true h : ∀ i, J i = none ∨ J i = I i) u with hj | hj
  · simp [restrictI,support_iff,hj]
  · by_cases hn : J u = none <;> simp [restrictI,support_iff,hn,hj.symm]

theorem incl_restrict {I : Items e} {S T : Finset (Fin e.length)} (hs : S ⊆ support I) :
    inclI (restrictI I S) (restrictI I T) = true ↔ S ⊆ T := by
  simp only [inclI,decide_eq_true_eq]
  constructor
  · intro h u hu
    have z := h u
    by_contra hn
    simpa [restrictI,hu,hn,support_iff.mp (hs hu)] using z
  · intro sub u
    by_cases hu : u ∈ S
    · simp [restrictI,hu,sub hu]
    · simp [restrictI,hu]

def mass (e : List ℕ) (S : Finset (Fin e.length)) := ∑ u ∈ S, e.get u

theorem capU_mass (I : Items e) : capU e I = mass e (support I) := by
  simp [capU,mass,support,Finset.sum_filter]

theorem mass_mono {S T : Finset (Fin e.length)} (h : S ⊆ T) : mass e S ≤ mass e T :=
  Finset.sum_le_sum_of_subset h

theorem mass_strict (row : IsMSRow p n e) {S T : Finset (Fin e.length)} (h : S ⊂ T) :
    mass e S < mass e T := by
  obtain ⟨u,ut,us⟩ := Finset.exists_of_ssubset h
  have pos := (row.2.2.1 (e.get u) (List.get_mem ..)).2
  have m := mass_mono (Finset.insert_subset ut h.le)
  change (∑ i ∈ insert u S, e.get i) ≤ _ at m
  rw [Finset.sum_insert us] at m
  unfold mass at m ⊢
  omega

theorem mass_even (row : IsMSRow p n e) (S : Finset (Fin e.length)) : mass e S % 2 = 0 := by
  induction S using Finset.induction_on with
  | empty => simp [mass]
  | @insert i S hi ih =>
    have even := (row.2.2.1 (e.get i) (List.get_mem ..)).1
    unfold mass at ih ⊢
    rw [Finset.sum_insert hi]
    omega

theorem width_restrict {I : Items e} {S} (sub : S ⊆ support I) :
    capU e (restrictI I S) = mass e S := by rw [capU_mass,support_restrict sub]

theorem cap_support_nonempty {a : Fin (rk p n e + 1)} {I : Items e} (hv : QVx.C a I ∈ qverts p n e) :
    (support I).Nonempty := by
  apply Finset.nonempty_iff_ne_empty.mpr
  intro h
  have w := (cap_facts.mp hv).2.2.2.2
  simp [capU_mass,h,mass] at w

theorem capRank_lt_iff {a b : Fin (rk p n e + 1)} {I J : Items e}
    (ha : QVx.C a I ∈ qverts p n e) (hb : QVx.C b J ∈ qverts p n e) :
    capRank (p := p) (n := n) (e := e) (.C a I) < capRank (.C b J) ↔
      a.val < b.val ∨ (a.val = b.val ∧ capU e I < capU e J) := by
  change _ * a.val + _ < _ * b.val + _ ↔ _
  have wa := valid_width ha
  have wb := valid_width hb
  rcases lt_trichotomy a.val b.val with h | h | h
  · simp [h,width_key_lt (v := capU e J) h wa]
  · simp [h]
  · have l := width_key_lt (v := capU e I) h wb
    simp [h.ne',h.not_gt,l.not_gt]

theorem mem_preN {a : Fin (rk p n e + 1)} {I : Items e} {x : Vertex p n e} :
    x ∈ preNeighbours a I ↔ x ∈ qverts p n e ∧
      (x ∈ baseVerts p n e ∨ capRank x < capRank (p := p) (n := n) (e := e) (.C a I)) ∧
      x ≠ .C a I ∧ qadj p n e (.C a I) x = true := by
  rw [preNeighbours,mem_neighbours,mem_past]
  have eq := qadj_swap (p := p) (n := n) (e := e) (.C a I) x
  tauto

theorem inner_shape {a b : Fin (rk p n e + 1)} {I J : Items e}
    (ha : QVx.C a I ∈ qverts p n e) :
    QVx.C b J ∈ innerVerts a I ↔
      QVx.C b J ∈ qverts p n e ∧ b = a ∧ capU e J < capU e I ∧ inclI J I = true := by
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

def properSupport {c : ℕ} (W : Finset (Fin c)) := W.powerset.filter (fun S => S.Nonempty ∧ S ≠ W)

theorem mem_proper {c : ℕ} {W S : Finset (Fin c)} :
    S ∈ properSupport W ↔ S.Nonempty ∧ S ⊂ W := by
  simp only [properSupport,Finset.mem_filter,Finset.mem_powerset,Finset.ssubset_iff_subset_ne]
  tauto

def compSupport {c : ℕ} (S T : Finset (Fin c)) := decide (S ⊆ T ∨ T ⊆ S)

theorem boolean_cm {c : ℕ} (W : Finset (Fin c)) (hn : W.Nonempty) :
    @CMdim _ (CMADMAux.enumOrder _) (@flag _ (CMADMAux.enumOrder _) _ (properSupport W) compSupport)
      ((W.card : ℤ)-2) := by
  let Z := CMADMAux.supportSelection W (W.card-1) (Nat.sub_le ..)
  have eq : @flag _ (CMADMAux.enumOrder _) _ (properSupport W) compSupport = orderComplex Z.carrier := by
    have carriers : properSupport W = Z.carrier := by
      ext S
      rw [mem_proper,CMADMAux.mem_supportSelection]
      constructor
      · rintro ⟨ne,ss⟩
        have := Finset.card_lt_card ss
        exact ⟨ne,ss.le,by omega⟩
      · rintro ⟨ne,sub,card⟩
        have := Finset.card_pos.mpr hn
        exact ⟨ne,Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun h => by subst S; omega⟩⟩
    ext C
    rw [@mem_flag _ (CMADMAux.enumOrder _) _,carriers,mem_orderComplex]
    refine and_congr_right (fun _ => ⟨?_,?_⟩)
    · intro h x hx y hy
      by_cases eq : x = y
      · exact Or.inl eq.le
      · exact of_decide_eq_true (h x hx y hy eq)
    · exact fun h x hx y hy _ => decide_eq_true (h x hx y hy)
  rw [eq]
  have h := CMADMAux.CMdim_supportSelection W (W.card-1) (Nat.sub_le ..) hn
  have pos := Finset.card_pos.mpr hn
  convert h using 1 <;> omega

def vSupport : Vertex p n e → Finset (Fin e.length)
  | .C _ J => support J
  | .N _ => ∅

theorem inner_decode {a : Fin (rk p n e + 1)} {I : Items e} (ha : QVx.C a I ∈ qverts p n e)
    {x : Vertex p n e} (hx : x ∈ innerVerts a I) :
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

theorem inner_encode (row : IsMSRow p n e) {a : Fin (rk p n e + 1)} {I : Items e}
    (ha : QVx.C a I ∈ qverts p n e) {S : Finset (Fin e.length)} (hs : S ∈ properSupport (support I)) :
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

theorem common_start {a : ℕ} {I : Items e} {S T : Finset (Fin e.length)} (row : IsMSRow p n e)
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

theorem inner_cm (row : IsMSRow p n e) {a : Fin (rk p n e + 1)} {I : Items e}
    (ha : QVx.C a I ∈ qverts p n e) :
    CMdim (flag (innerVerts a I) (qadj p n e)) ((support I).card - 2 : ℤ) := by
  let g (S) : Vertex p n e := .C a (restrictI I S)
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

theorem stage_of_factors {p n e} (row : IsMSRow p n e)
    (factors : ∀ (a : Fin (rk p n e + 1)) (I : Items e), QVx.C a I ∈ qverts p n e →
      CMdim (flag (innerVerts a I) (qadj p n e)) ((support I).card - 2 : ℤ) ∧
      CMdim (flag (outerVerts a I) (qadj p n e)) (rowDim p n e - (support I).card))
    (S : Finset (Vertex p n e)) (hs : Initial (baseVerts p n e) (qverts p n e) capRank S) :
    CMdim (flag S (qadj p n e)) (rowDim p n e) := by
  classical
  apply sweep (base_cm row) (rank_ties p n e) _ S hs
  intro v hv hnb
  cases v with
  | N x => exact (hnb (Finset.mem_filter.mpr ⟨hv,rfl⟩)).elim
  | C a I =>
    obtain ⟨l,r⟩ := factors a I hv
    have cross : ∀ x ∈ preNeighbours a I, insideV a.val I x →
        ∀ y ∈ preNeighbours a I, ¬ insideV a.val I y →
        qadj p n e x y = true ∧ qadj p n e y x = true :=
      fun _ _ hi _ hy ho => window_cross hi ho (mem_preN.mp hy).2.2.2
    have cm := flag_split (insideV a.val I) cross l r
    rw [show ((support I).card - 2 : ℤ) + (rowDim p n e - (support I).card) + 1 =
      rowDim p n e - 1 by omega] at cm
    exact cm

def Stages (p n e : List ℕ) : Prop :=
  ∀ S, Initial (baseVerts p n e) (qverts p n e) capRank S →
    CMdim (flag S (qadj p n e)) (rowDim p n e)

section Deletion

variable {p n e : List ℕ}

/-- The surviving indices, with their original weights. Their enumeration is immaterial. -/
structure Deletion (e : List ℕ) (I : Items e) where
  lengths : List ℕ
  idx : Fin lengths.length ≃ {u : Fin e.length // I u = none}
  weight : ∀ j, lengths.get j = e.get (idx j).val

noncomputable def deleteSupport (I : Items e) : Deletion e I := by
  classical
  let K := {u : Fin e.length // I u = none}
  let φ := (Fintype.equivFin K).symm
  let w (j : Fin (Fintype.card K)) := e.get (φ j).val
  let t := List.ofFn w
  have len : t.length = Fintype.card K := List.length_ofFn
  refine ⟨t,(finCongr len).trans φ,?_⟩
  intro j
  simp [t,w,Equiv.trans_apply,finCongr,Fin.cast]

namespace Deletion

variable {I : Items e} (D : Deletion e I)

def keep (j : Fin D.lengths.length) : Fin e.length := (D.idx j).val
def read {α : Type} (s : Fin e.length → α) (j : Fin D.lengths.length) := s (D.keep j)

def extend {α : Type} (s : Fin D.lengths.length → α) (h : Fin e.length → α) (u : Fin e.length) : α :=
  if hu : I u = none then s (D.idx.symm ⟨u,hu⟩) else h u

@[simp] theorem read_extend {α : Type} (s : Fin D.lengths.length → α) (h : Fin e.length → α) :
    D.read (D.extend s h) = s := by
  funext j
  simp [read,extend,keep,(D.idx j).property]

theorem extend_kept {α : Type} (s : Fin D.lengths.length → α) (h : Fin e.length → α) (j) :
    D.extend s h (D.keep j) = s j := congrFun (D.read_extend s h) j

theorem extend_removed {α : Type} (s : Fin D.lengths.length → α) (h : Fin e.length → α)
    {u} (hu : I u ≠ none) : D.extend s h u = h u := by simp [extend,hu]

theorem forall_coords (P : Fin e.length → Prop) :
    (∀ i, P i) ↔ (∀ j, P (D.keep j)) ∧ (∀ i, I i ≠ none → P i) := by
  constructor
  · exact fun H => ⟨fun j => H _,fun i _ => H i⟩
  · intro h i
    by_cases hi : I i = none
    · simpa [keep] using h.1 (D.idx.symm ⟨i,hi⟩)
    · exact h.2 i hi

theorem row (hr : IsMSRow p n e) : IsMSRow p n D.lengths := by
  refine ⟨hr.1,hr.2.1,?_,hr.2.2.2⟩
  intro x hx
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hx
  rw [D.weight]
  exact hr.2.2.1 _ (List.get_mem ..)

theorem card : D.lengths.length + (support I).card = e.length := by
  classical
  have eq : (support I)ᶜ = Finset.univ.filter (fun i => I i = none) := by
    ext i
    simp [support_iff]
  have count : D.lengths.length = (support I)ᶜ.card := by
    rw [eq]
    simpa [Fintype.card_subtype] using Fintype.card_congr D.idx
  rw [count,Finset.card_compl_add_card,Fintype.card_fin]

theorem split_sum (f : Fin e.length → ℕ) :
    ∑ i, f i = (∑ j, f (D.keep j)) + ∑ i ∈ support I, f i := by
  classical
  let K := Finset.univ.filter (fun i => I i = none)
  have eqK : K = (support I)ᶜ := by ext i; simp [K,support_iff]
  have keepSum : (∑ j, f (D.keep j)) = ∑ i ∈ K, f i := by
    calc
      _ = ∑ s : {u : Fin e.length // I u = none}, f s.val := D.idx.sum_comp (fun s => f s.val)
      _ = ∑ i ∈ K, f i := by
        exact Finset.sum_subtype K (by intro i; simp [K]) f |>.symm
  rw [keepSum,eqK,add_comm,Finset.sum_add_sum_compl]

theorem total : e.sum = D.lengths.sum + capU e I := by
  have sums (s : List ℕ) : (∑ j : Fin s.length, s.get j) = s.sum := by
    induction s with
    | nil => simp
    | cons x t ih =>
      change (∑ j : Fin (t.length+1), (x::t).get j) = _
      rw [Fin.sum_univ_succ]
      simpa using congrArg (x + ·) ih
  rw [← sums e,D.split_sum,capU_mass]
  change _ + _ = _ + _
  congr 1
  simpa only [keep,← D.weight] using sums D.lengths

end Deletion

def pad {α : Type} (I : Items e) (f : Bool × Bool → α) (active : Bool) (u : Fin e.length) :=
  if active then (I u).map f else none

def weightOf {α : Type} (l : List ℕ) (s : Fin l.length → Option α) :=
  ∑ j, if (s j).isSome then l.get j else 0

theorem weight_extend {α : Type} {I : Items e} (D : Deletion e I) (s : Fin D.lengths.length → Option α)
    (f : Bool × Bool → α) (active : Bool) :
    weightOf e (D.extend s (pad I f active)) =
      weightOf D.lengths s + (if active then capU e I else 0) := by
  unfold weightOf
  rw [D.split_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [D.extend_kept,D.weight]
    rfl
  · cases active with
    | false =>
      apply Finset.sum_eq_zero
      intro u hu
      simp [D.extend_removed _ _ (support_iff.mp hu),pad]
    | true =>
      rw [if_pos rfl,capU_mass]
      apply Finset.sum_congr rfl
      intro u hu
      simp [D.extend_removed _ _ (support_iff.mp hu),pad,Option.isSome_iff_ne_none,support_iff.mp hu]

def pos (p n e : List ℕ) : MVx p.length n.length e.length → ℕ
  | .F A B => levF p e A B
  | .T A B => rk p n e - levT n e A B
  | .D A B _ _ => tau p e A B

def inflatePos (a w q : ℕ) : ℕ := if q ≤ a then q else q+w

theorem inflate_le (a w q r : ℕ) : inflatePos a w q ≤ inflatePos a w r ↔ q ≤ r := by
  unfold inflatePos
  split <;> split <;> omega

theorem inflate_lt (a w q r : ℕ) : inflatePos a w q < inflatePos a w r ↔ q < r := by
  simpa only [← not_le,inflate_le]

theorem inflate_eq (a w q r : ℕ) : inflatePos a w q = inflatePos a w r ↔ q = r := by
  simp only [le_antisymm_iff,inflate_le]

def expandN {p n e : List ℕ} {I : Items e} (D : Deletion e I) (right : Bool)
    (x : MVx p.length n.length D.lengths.length) : MVx p.length n.length e.length :=
  match x with
  | .F s u => .F s (D.extend u (pad I Prod.fst right))
  | .T t v => .T t (D.extend v (pad I Prod.snd (!right)))
  | .D s u t v => .D s (D.extend u (pad I Prod.fst right)) t (D.extend v (pad I Prod.snd (!right)))

abbrev inflateN {p n e : List ℕ} {I : Items e} (D : Deletion e I) (a : ℕ)
    (x : MVx p.length n.length D.lengths.length) :=
  expandN D (decide (a < pos p n D.lengths x)) x

def readN {p n e : List ℕ} {I : Items e} (D : Deletion e I) :
    MVx p.length n.length e.length → MVx p.length n.length D.lengths.length
  | .F s u => .F s (D.read u)
  | .T t v => .T t (D.read v)
  | .D s u t v => .D s (D.read u) t (D.read v)

theorem read_inflate {I : Items e} (D : Deletion e I) (a : ℕ) (x : MVx p.length n.length D.lengths.length) :
    readN D (inflateN D a x) = x := by cases x <;> simp [readN,inflateN,expandN]

theorem rank_delete {I : Items e} (D : Deletion e I) :
    rk p n e = rk p n D.lengths + capU e I := by unfold rk; rw [D.total]; omega

theorem expand_size {I : Items e} (D : Deletion e I) (s : Fin D.lengths.length → Option Bool)
    (f : Bool × Bool → Bool) (side : Bool) :
    lsize e (D.extend s (pad I f side)) = lsize D.lengths s + (if side then capU e I else 0) :=
  weight_extend D s f side

theorem pos_expand {I : Items e} (row : IsMSRow p n e) (D : Deletion e I) (b : Bool)
    (x : MVx p.length n.length D.lengths.length) :
    pos p n e (expandN D b x) = pos p n D.lengths x + (if b then capU e I else 0) := by
  have nr := rank_delete (p := p) (n := n) D
  cases x with
  | F s u =>
    simp only [expandN,pos,levF,expand_size]; omega
  | T t v =>
    have sp := (BASEMSAux.rowFacts row).sp
    have bt := BASEMSAux.size_bound n t
    have bv := BASEMSAux.size_bound D.lengths v
    have sumEq := D.total
    cases b <;> simp [expandN,pos,levT,expand_size,rk] <;> omega
  | D s u t v =>
    simp only [expandN,pos,tau,expand_size]; omega

theorem pos_inflate {I : Items e} (row : IsMSRow p n e) (D : Deletion e I) (a : ℕ)
    (x : MVx p.length n.length D.lengths.length) :
    pos p n e (inflateN D a x) = inflatePos a (capU e I) (pos p n D.lengths x) := by
  rw [inflateN,pos_expand row]
  by_cases h : pos p n D.lengths x ≤ a
  · simp [inflatePos,h,h.not_gt]
  · simp [inflatePos,h,Nat.lt_of_not_ge h]

theorem pos_odd {x : MVx p.length n.length e.length} (hx : isVx p n e x = true) :
    pos p n e x % 2 = 1 ∧ pos p n e x ≤ rk p n e := by
  cases x <;> simp only [isVx,Bool.and_eq_true,qv,decide_eq_true_eq,pos] at * <;> tauto

theorem valid_inflate {I : Items e} (row : IsMSRow p n e) (D : Deletion e I)
    {a : Fin (rk p n e + 1)} (ha : QVx.C a I ∈ qverts p n e)
    (x : MVx p.length n.length D.lengths.length) (hx : isVx p n D.lengths x = true) :
    isVx p n e (inflateN D a.val x) = true := by
  have small := BASEMSAux.rowFacts (D.row row)
  have large := BASEMSAux.rowFacts row
  cases x with
  | F s u =>
    obtain ⟨par,non⟩ := (BASEMSAux.validF small ..).mp hx
    apply (BASEMSAux.validF large ..).mpr
    refine ⟨par,fun ⟨po,pe⟩ => non ⟨po,?_⟩⟩
    intro j
    simpa only [D.extend_kept] using pe (D.keep j)
  | T t v => exact (BASEMSAux.validT large ..).mpr ((BASEMSAux.validT small ..).mp hx)
  | D s u t v =>
    obtain ⟨ts,tt,sp⟩ := (BASEMSAux.validD small ..).mp hx
    apply (BASEMSAux.validD large ..).mpr
    refine ⟨ts,tt,(D.forall_coords _).mpr ⟨?_,?_⟩⟩
    · intro j
      simp only [D.extend_kept]
      exact sp j
    · intro i hi
      rw [D.extend_removed _ _ hi,D.extend_removed _ _ hi]
      cases b : decide (a.val < pos p n D.lengths (.D s u t v)) <;>
        simp [pad,b,Option.isSome_iff_ne_none,hi]

open BASEMSAux L40ADM

theorem pos_mono (row : IsMSRow p n e) {x y : MVx p.length n.length e.length}
    (hx : isVx p n e x = true) (hy : isVx p n e y = true) (rel : BASEMSAux.Rel x y) :
    pos p n e x ≤ pos p n e y := by
  have rf := rowFacts row
  have tags := tag_le rf hx hy rel
  have edgeif (h : x ≠ y) := (edge rf hx hy h).mpr (Or.inl rel)
  cases x <;> cases y
  case F.F s u s' u' =>
    obtain ⟨sp,su⟩ := (relFF ..).mp rel
    exact Nat.add_le_add_right (Nat.add_le_add (size_inc p rf.pp s s' sp).1
      (size_inc e rf.pe u u' su).1) 1
  case F.T =>
    have h := edgeif (by intro he; cases he)
    simp only [adj,rule,Bool.or_false,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [pos]
    omega
  case F.D =>
    have h := edgeif (by intro he; cases he)
    simp only [adj,rule,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1.1
  case T.F => exact False.elim ((by decide : ¬ (3 : Fin 4) ≤ 1) tags)
  case T.T t v t' v' =>
    obtain ⟨st,sv⟩ := (relTT ..).mp rel
    have h := Nat.add_le_add (size_inc n rf.pn t' t st).1 (size_inc e rf.pe v' v sv).1
    change _ - (_ + _ + 1) ≤ _ - (_ + _ + 1)
    omega
  case T.D => exact False.elim ((by decide : ¬ (3 : Fin 4) ≤ 2) tags)
  case D.F => exact False.elim ((by decide : ¬ (2 : Fin 4) ≤ 1) tags)
  case D.T =>
    have h := edgeif (by intro he; cases he)
    simp only [adj,rule,Bool.or_false,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1.1
  case D.D s u t v s' u' t' v' =>
    have h := (relDD _ _ _ _ _ _ _ _ ((validD rf ..).mp hx).2.2 ((validD rf ..).mp hy).2.2).mp rel
    exact Nat.add_le_add (size_inc p rf.pp s s' h.1.1).1 (size_inc e rf.pe u u' h.1.2).1

private def fillCoord (k : Fin 4) (right : Bool) (item : Bool × Bool) : WE :=
  if k = 1 then (if right then .o item.1 else .bot)
  else if k = 2 then (if right then .o item.1 else .h item.2)
  else (if right then .top else .h item.2)

theorem fill_mono : ∀ (i j : Fin 4) (b c : Bool) (z : Bool × Bool),
    1 ≤ i → i ≤ j → (b = true → c = true) → (fillCoord i b z).le (fillCoord j c z) = true := by decide

theorem rel_coords {a b c} (x y : MVx a b c) :
    BASEMSAux.Rel x y ↔ (∀ i, (poCoord (phi x) i).le (poCoord (phi y) i) = true) ∧
      (∀ i, (noCoord (phi x) i).le (noCoord (phi y) i) = true) ∧
      ∀ i, (peCoord (phi x) i).le (peCoord (phi y) i) = true := by
  unfold BASEMSAux.Rel
  cases phi x <;> cases phi y
  simp only [pLe_mk,poCoord,noCoord,peCoord]

theorem inflate_odd_coords {I : Items e} (D : Deletion e I) (a : ℕ)
    (x : MVx p.length n.length D.lengths.length) :
    poCoord (phi (inflateN D a x)) = poCoord (phi x) ∧
    noCoord (phi (inflateN D a x)) = noCoord (phi x) := by
  cases x <;> exact ⟨rfl,rfl⟩

theorem inflate_keep_coord {I : Items e} (D : Deletion e I) (a : ℕ)
    (x : MVx p.length n.length D.lengths.length) (j) :
    peCoord (phi (inflateN D a x)) (D.keep j) = peCoord (phi x) j := by
  cases x <;> simp only [inflateN,expandN,phi,peCoord,D.extend_kept]

theorem inflate_fill_coord {I : Items e} (D : Deletion e I) (a : ℕ)
    (x : MVx p.length n.length D.lengths.length) {i z} (hz : I i = some z) :
    peCoord (phi (inflateN D a x)) i = fillCoord (tag x) (decide (a < pos p n D.lengths x)) z := by
  have ne : I i ≠ none := by simp [hz]
  cases h : decide (a < pos p n D.lengths x) <;> cases x <;>
    simp [inflateN,expandN,phi,peCoord,D.extend_removed _ _ ne,fillCoord,pad,h,hz,tag,fe,te,de]

theorem rel_inflate {I : Items e} (row : IsMSRow p n e) (D : Deletion e I) (a : ℕ)
    {x y : MVx p.length n.length D.lengths.length}
    (hx : isVx p n D.lengths x = true) (hy : isVx p n D.lengths y = true) :
    BASEMSAux.Rel (inflateN D a x) (inflateN D a y) ↔ BASEMSAux.Rel x y := by
  rw [rel_coords,rel_coords,(inflate_odd_coords D a x).1,(inflate_odd_coords D a x).2,
    (inflate_odd_coords D a y).1,(inflate_odd_coords D a y).2,D.forall_coords
      (fun i => (peCoord (phi (inflateN D a x)) i).le (peCoord (phi (inflateN D a y)) i) = true)]
  simp only [inflate_keep_coord]
  constructor
  · exact fun h => ⟨h.1,h.2.1,h.2.2.1⟩
  · intro h
    refine ⟨h.1,h.2.1,h.2.2,?_⟩
    have rel := (rel_coords x y).mpr h
    have rank := pos_mono (D.row row) hx hy rel
    intro i hi
    obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp hi
    rw [inflate_fill_coord D a x hz,inflate_fill_coord D a y hz]
    apply fill_mono
    · cases x
      · exact le_refl (1 : Fin 4)
      · exact (by decide : (1 : Fin 4) ≤ 3)
      · exact (by decide : (1 : Fin 4) ≤ 2)
    · exact tag_le (rowFacts (D.row row)) hx hy rel
    · simp only [decide_eq_true_eq]; omega

theorem edge_inflate {I : Items e} (row : IsMSRow p n e) (D : Deletion e I)
    {a : Fin (rk p n e + 1)} (ha : QVx.C a I ∈ qverts p n e)
    {x y : MVx p.length n.length D.lengths.length}
    (hx : isVx p n D.lengths x = true) (hy : isVx p n D.lengths y = true) (ne : x ≠ y) :
    adj p n e (inflateN D a x) (inflateN D a y) = true ↔ adj p n D.lengths x y = true := by
  have bigNe : inflateN D a x ≠ inflateN D a y := fun h => ne
    (by simpa only [read_inflate] using congrArg (readN D) h)
  rw [edge (rowFacts row) (valid_inflate row D ha x hx) (valid_inflate row D ha y hy) bigNe,
    edge (rowFacts (D.row row)) hx hy ne]
  exact or_congr (rel_inflate row D a hx hy) (rel_inflate row D a hy hx)

theorem extend_read_iff {α : Type} {I : Items e} (D : Deletion e I) (s h : Fin e.length → α) :
    D.extend (D.read s) h = s ↔ ∀ i, I i ≠ none → h i = s i := by
  rw [funext_iff,D.forall_coords]
  simp only [D.extend_kept,Deletion.read,true_and,implies_true,eq_self]
  exact forall_congr' (fun i => forall_congr' (fun hi => by rw [D.extend_removed _ _ hi]))

theorem agrees {α : Type} {I : Items e} (D : Deletion e I) (s : Fin e.length → Option α)
    (f : Bool × Bool → α) (b : Bool) :
    D.extend (D.read s) (pad I f b) = s ↔
      ∀ i, I i = none ∨ s i = (if b then (I i).map f else none) := by
  rw [extend_read_iff]
  unfold pad
  constructor
  · intro h i
    by_cases hi : I i = none
    · exact Or.inl hi
    · exact Or.inr (h i hi).symm
  · exact fun h i hi => ((h i).resolve_left hi).symm

def sideCondition (a width q : ℕ) (b : Bool) := if b then a + width + 2 ≤ q else q ≤ a

def leftOK {i j k} (I : Fin k → Option (Bool × Bool)) : MVx i j k → Bool
  | .F _ u => avoids I u
  | .T _ v | .D _ _ _ v => halfIn I v

def rightOK {i j k} (I : Fin k → Option (Bool × Bool)) : MVx i j k → Bool
  | .F _ u | .D _ u _ _ => orientIn I u
  | .T _ v => avoids I v

theorem capN_lr (a : ℕ) (I : Items e) (x : MVx p.length n.length e.length) :
    capN p n e a I x = true ↔
      (pos p n e x ≤ a ∧ leftOK I x = true) ∨ (beta e a I ≤ pos p n e x ∧ rightOK I x = true) := by
  cases x <;> simp only [capN,pos,leftOK,rightOK,Bool.or_eq_true,Bool.and_eq_true,bool_decision] <;> tauto

theorem capN_chart {I : Items e} (row : IsMSRow p n e) (D : Deletion e I) (a : ℕ)
    (x : MVx p.length n.length e.length) (valid : isVx p n e x = true) :
    capN p n e a I x = true ↔ ∃ b : Bool, sideCondition a (capU e I) (pos p n e x) b ∧
        expandN D b (readN D x) = x := by
  have dual {f g : Lab e.length} (sp : Split f g) (k : Bool × Bool → Bool)
      (full : ∀ i, I i = none ∨ f i = (I i).map k) : ∀ i, I i = none ∨ g i = none := by
    intro i
    rcases full i with h | h
    · exact Or.inl h
    · cases hi : I i with
      | none => exact Or.inl rfl
      | some z =>
        have eq := sp i
        rw [h,hi] at eq
        cases hg : g i <;> simp_all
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
  | D s u t v =>
    have split := ((validD (rowFacts row) ..).mp valid).2.2
    have h₁ := dual split Prod.fst
    have h₂ := dual (f := v) (g := u) (fun i => (split i).symm) Prod.snd
    simp only [leftOK,rightOK,decide_eq_true_eq,orientIn,halfIn,
      Bool.exists_bool,sideCondition,pos,beta,readN,expandN,MVx.D.injEq,agrees] at *
    simp at *
    tauto

theorem read_valid_of_chart {I : Items e} (row : IsMSRow p n e) (D : Deletion e I)
    {a b} {x : MVx p.length n.length e.length} (valid : isVx p n e x = true)
    (side : sideCondition a (capU e I) (pos p n e x) b) (eq : expandN D b (readN D x) = x) :
    isVx p n D.lengths (readN D x) = true := by
  have small := rowFacts (D.row row)
  have big := rowFacts row
  have wt := pos_expand row D b (readN D x)
  rw [eq] at wt
  cases x with
  | F s u =>
    have parity := ((validF big ..).mp valid).1
    have lo : 2 ≤ levF p e s u := by
      simp only [isVx,Bool.and_eq_true,decide_eq_true_eq] at valid
      exact valid.1.2
    apply (validF small ..).mpr
    refine ⟨parity,fun ⟨po,pe⟩ => ?_⟩
    have zeroP := (size_zero p small.pp s).mpr po
    have zeroE := (size_zero D.lengths small.pe (D.read u)).mpr pe
    change levF p e s u = lsize p s + lsize D.lengths (D.read u) + 1 + _ at wt
    rw [zeroP,zeroE] at wt
    cases b <;> simp [sideCondition,pos] at wt side <;> omega
  | T t v => exact (validT small ..).mpr ((validT big ..).mp valid)
  | D s u t v =>
    obtain ⟨ts,tt,sp⟩ := (validD big ..).mp valid
    exact (validD small ..).mpr ⟨ts,tt,fun j => sp (D.keep j)⟩

theorem noncap_preimage {I : Items e} (row : IsMSRow p n e) (D : Deletion e I)
    (a : ℕ) (x : MVx p.length n.length e.length) (valid : isVx p n e x = true)
    (edge : capN p n e a I x = true) :
    isVx p n D.lengths (readN D x) = true ∧ inflateN D a (readN D x) = x := by
  obtain ⟨b,sc,eq⟩ := (capN_chart row D a x valid).mp edge
  refine ⟨read_valid_of_chart row D valid sc eq,?_⟩
  have wt := pos_expand row D b (readN D x)
  rw [eq] at wt
  have side : decide (a < pos p n D.lengths (readN D x)) = b := by
    cases b <;> simp [sideCondition] at wt sc ⊢ <;> omega
  simpa only [inflateN,side] using eq

theorem noncap_image {I : Items e} (row : IsMSRow p n e) (D : Deletion e I)
    {a : Fin (rk p n e + 1)} (ha : QVx.C a I ∈ qverts p n e) (y : MVx p.length n.length D.lengths.length)
    (hy : isVx p n D.lengths y = true) : capN p n e a I (inflateN D a y) = true := by
  apply (capN_chart row D a _ (valid_inflate row D ha y hy)).mpr
  refine ⟨decide (a.val < pos p n D.lengths y),?_,by rw [read_inflate]⟩
  rw [pos_inflate row]
  have odd := (pos_odd hy).1
  have ao := (cap_facts.mp ha).1
  by_cases left : pos p n D.lengths y ≤ a.val
  · simp [sideCondition,inflatePos,left,left.not_gt]
  · have right : a.val < pos p n D.lengths y := by omega
    simp [sideCondition,inflatePos,left,right]; omega

def expandItems {I : Items e} (D : Deletion e I) (side : Bool) (J : Items D.lengths) :=
  D.extend J (pad I id side)

theorem capU_expand {I : Items e} (D : Deletion e I) (side : Bool) (J : Items D.lengths) :
    capU e (expandItems D side J) = capU D.lengths J + (if side then capU e I else 0) :=
  weight_extend D J id side

def before {p n e} (a : ℕ) : Vertex p n e → Bool
  | .N _ => true
  | .C b _ => decide (b.val < a)

def prefixVerts (p n e : List ℕ) (a : ℕ) := (qverts p n e).filter (fun x => before a x = true)

theorem mem_prefix {a} {x : Vertex p n e} :
    x ∈ prefixVerts p n e a ↔ x ∈ qverts p n e ∧ before a x = true := Finset.mem_filter

theorem prefix_initial (p n e : List ℕ) (a : ℕ) :
    Initial (baseVerts p n e) (qverts p n e) capRank (prefixVerts p n e a) := by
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

theorem mem_outer {a : Fin (rk p n e+1)} {I : Items e} {x : Vertex p n e} :
    x ∈ outerVerts a I ↔ x ∈ preNeighbours a I ∧ ¬ insideV a.val I x := by
  classical
  exact Finset.mem_filter

theorem outer_N {a : Fin (rk p n e+1)} {I : Items e} {x : MVx p.length n.length e.length} :
    QVx.N x ∈ outerVerts a I ↔ isVx p n e x = true ∧ capN p n e a I x = true := by
  rw [mem_outer,mem_preN]
  constructor
  · exact fun h => ⟨mem_qv.mp h.1.1,h.1.2.2.2⟩
  · intro ⟨valid,edge⟩
    have hv : QVx.N x ∈ qverts p n e := mem_qv.mpr valid
    exact ⟨⟨hv,Or.inl (mem_base.mpr ⟨hv,rfl⟩),by simp,edge⟩,id⟩

theorem item_agrees {I : Items e} (D : Deletion e I) (J : Items e) (b : Bool) :
    expandItems D b (D.read J) = J ↔ if b then inclI I J = true else disjI I J = true := by
  rw [expandItems,agrees]
  cases b <;> simp [inclI,disjI,bool_decision,eq_comm]

theorem outer_C {a b : Fin (rk p n e+1)} {I J : Items e} (ha : QVx.C a I ∈ qverts p n e)
    (D : Deletion e I) :
    QVx.C b J ∈ outerVerts a I ↔ QVx.C b J ∈ qverts p n e ∧ b.val < a.val ∧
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

def upStart {I : Items e} (D : Deletion e I) (b : Fin (rk p n D.lengths+1)) : Fin (rk p n e+1) :=
  ⟨b.val,by have := rank_delete (p := p) (n := n) D; have := b.isLt; omega⟩

def upItems {I : Items e} (D : Deletion e I) (a b : ℕ) (J : Items D.lengths) :=
  expandItems D (decide (a < beta D.lengths b J)) J

theorem end_expand {I : Items e} (D : Deletion e I) (a b : ℕ) (J : Items D.lengths) :
    beta e b (upItems D a b J) = inflatePos a (capU e I) (beta D.lengths b J) := by
  unfold upItems
  by_cases h : beta D.lengths b J ≤ a
  · rw [decide_eq_false h.not_gt,show inflatePos a (capU e I) (beta D.lengths b J) = _ from if_pos h]
    simp [beta,capU_expand]
  · have hr := Nat.lt_of_not_ge h
    rw [decide_eq_true hr,show inflatePos a (capU e I) (beta D.lengths b J) = _ from if_neg h]
    simp only [beta,capU_expand,if_true]
    omega

def liftVertex {I : Items e} (D : Deletion e I) (a : ℕ) : Vertex p n D.lengths → Vertex p n e
  | .N x => .N (inflateN D a x)
  | .C b J => .C (upStart D b) (upItems D a b.val J)

theorem lift_mem_outer {I : Items e} (row : IsMSRow p n e) (D : Deletion e I)
    {a : Fin (rk p n e+1)} (ha : QVx.C a I ∈ qverts p n e)
    {x : Vertex p n D.lengths} (hx : x ∈ prefixVerts p n D.lengths a) :
    liftVertex D a x ∈ outerVerts a I := by
  obtain ⟨small,earlier⟩ := mem_prefix.mp hx
  cases x with
  | N v => exact outer_N.mpr ⟨valid_inflate row D ha v (mem_qv.mp small),noncap_image row D ha v (mem_qv.mp small)⟩
  | C b J =>
    have ba : b.val < a.val := of_decide_eq_true earlier
    have rank := rank_delete (p := p) (n := n) D
    obtain ⟨bo,bb,eo,eb,wide⟩ := cap_facts.mp small
    obtain ⟨ao,_,_,_,_⟩ := cap_facts.mp ha
    have ev : capU e I % 2 = 0 := by rw [capU_mass]; exact mass_even row _
    change QVx.C (upStart D b) (upItems D a b.val J) ∈ outerVerts a I
    rw [outer_C ha D]
    change (_ ∧ b.val < a.val ∧ _)
    let side := decide (a.val < beta D.lengths b.val J)
    have ending := end_expand D a.val b.val J
    refine ⟨cap_facts.mpr ?_,ba,side,?_,?_⟩
    · change b.val % 2 = 1 ∧ b.val ≤ _ ∧ beta e b.val _ % 2 = 1 ∧ beta e b.val _ ≤ _ ∧ 2 ≤ _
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

theorem cap_preimage {I : Items e} (row : IsMSRow p n e) (D : Deletion e I)
    {a b : Fin (rk p n e+1)} (ha : QVx.C a I ∈ qverts p n e) {J : Items e}
    (hx : QVx.C b J ∈ outerVerts a I) : ∃ x ∈ prefixVerts p n D.lengths a.val, liftVertex D a.val x = .C b J := by
  obtain ⟨hb,early,side,sc,agree⟩ := (outer_C ha D).mp hx
  have weight := capU_expand D side (D.read J)
  rw [agree] at weight
  have rank := rank_delete (p := p) (n := n) D
  obtain ⟨ao,_,_,ae,_⟩ := cap_facts.mp ha
  obtain ⟨bo,_,eo,be,wide⟩ := cap_facts.mp hb
  have ev : capU e I % 2 = 0 := by rw [capU_mass]; exact mass_even row _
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
  refine ⟨.C k (D.read J),mem_prefix.mpr ⟨cap_facts.mpr ?_,decide_eq_true early⟩,?_⟩
  · change b.val % 2 = 1 ∧ b.val ≤ _ ∧ beta D.lengths b.val (D.read J) % 2 = 1 ∧
      beta D.lengths b.val (D.read J) ≤ _ ∧ 2 ≤ _
    cases side <;> simp only [sideCondition,beta,Bool.false_eq_true,if_false,if_true] at *
    all_goals omega
  · change QVx.C b (expandItems D (decide (a.val < beta D.lengths b.val (D.read J))) (D.read J)) = _
    rw [decideSide,agree]

theorem coordinate_test {α : Type} {I : Items e} (D : Deletion e I) (b c : Bool)
    (s : Items D.lengths) (t : Fin D.lengths.length → Option α) (f : Bool × Bool → α)
    (R : Option (Bool × Bool) → Option α → Prop)
    (extra : ∀ z : Bool × Bool, R (if b then some z else none) (if c then some (f z) else none)) :
    (∀ i, R (expandItems D b s i) (D.extend t (pad I f c) i)) ↔ ∀ j, R (s j) (t j) := by
  rw [D.forall_coords]
  simp only [expandItems,D.extend_kept]
  apply and_iff_left
  intro i hi
  obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp hi
  simpa only [D.extend_removed _ _ hi,pad,hz,Option.map_some,id_eq] using extra z

theorem bool_ext {b c : Bool} (h : b = true ↔ c = true) : b = c := by
  cases b <;> cases c <;> simp_all

theorem incl_pad {I : Items e} (D : Deletion e I) (b c : Bool)
    (s t : Items D.lengths) (h : b = true → c = true) :
    inclI (expandItems D b s) (expandItems D c t) = inclI s t := by
  apply bool_ext
  simp only [inclI,bool_decision]
  exact coordinate_test D b c s t id (fun x y => x = none ∨ x = y) (by cases b <;> cases c <;> simp_all)

theorem disj_pad {I : Items e} (D : Deletion e I) (b c : Bool)
    (s t : Items D.lengths) (h : ¬ (b = true ∧ c = true)) :
    disjI (expandItems D b s) (expandItems D c t) = disjI s t := by
  apply bool_ext
  simp only [disjI,bool_decision]
  exact coordinate_test D b c s t id (fun x y => x = none ∨ y = none) (by cases b <;> cases c <;> simp_all)

theorem avoids_pad {I : Items e} (D : Deletion e I) (b c : Bool)
    (s : Items D.lengths) (t : Fin D.lengths.length → Option Bool) (f : Bool × Bool → Bool)
    (h : ¬ (b = true ∧ c = true)) :
    avoids (expandItems D b s) (D.extend t (pad I f c)) = avoids s t := by
  apply bool_ext
  simp only [avoids,bool_decision]
  exact coordinate_test D b c s t f (fun x y => x = none ∨ y = none) (by cases b <;> cases c <;> simp_all)

theorem orient_pad {I : Items e} (D : Deletion e I) (b c : Bool)
    (s : Items D.lengths) (t : Fin D.lengths.length → Option Bool) (h : b = true → c = true) :
    orientIn (expandItems D b s) (D.extend t (pad I Prod.fst c)) = orientIn s t := by
  apply bool_ext
  simp only [orientIn,bool_decision]
  exact coordinate_test D b c s t Prod.fst (fun x y => x = none ∨ y = x.map Prod.fst)
    (by cases b <;> cases c <;> simp_all)

theorem half_pad {I : Items e} (D : Deletion e I) (b c : Bool)
    (s : Items D.lengths) (t : Fin D.lengths.length → Option Bool) (h : b = true → c = true) :
    halfIn (expandItems D b s) (D.extend t (pad I Prod.snd c)) = halfIn s t := by
  apply bool_ext
  simp only [halfIn,bool_decision]
  exact coordinate_test D b c s t Prod.snd (fun x y => x = none ∨ y = x.map Prod.snd)
    (by cases b <;> cases c <;> simp_all)

theorem capcap_lift {I : Items e} (D : Deletion e I) {a b c : ℕ} (ba : b < a) (ca : c < a)
    (J H : Items D.lengths) :
    capcap e b (upItems D a b J) c (upItems D a c H) = true ↔ capcap D.lengths b J c H = true := by
  have smallEnd (q z : ℕ) (h : z < a) : inflatePos a (capU e I) q ≤ z ↔ q ≤ z := by
    have fixed : inflatePos a (capU e I) z = z := if_pos h.le
    simpa only [fixed] using inflate_le a (capU e I) q z
  have nested (k l : ℕ) (P Q : Items D.lengths) :
      Inside k (upItems D a k P) l (upItems D a l Q) ↔ Inside k P l Q := by
    simp only [Inside,end_expand,inflate_le,inflate_lt]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro endLE
    apply and_congr_right
    intro _
    rw [upItems,upItems,incl_pad D _ _ _ _ (by simp only [bool_decision]; omega)]
  rw [capcap_iff,capcap_iff,nested,nested]
  apply or_congr Iff.rfl
  apply or_congr Iff.rfl
  simp only [ApartWin,end_expand,smallEnd _ c ca,smallEnd _ b ba]
  apply and_congr_right
  intro sep
  rw [upItems,upItems,disj_pad D _ _ _ _ (by simp only [bool_decision]; omega)]

theorem capN_lift {I : Items e} (row : IsMSRow p n e) (D : Deletion e I) {a b : ℕ} (ba : b < a)
    (J : Items D.lengths) (x : MVx p.length n.length D.lengths.length) :
    capN p n e b (upItems D a b J) (inflateN D a x) = true ↔ capN p n D.lengths b J x = true := by
  have fixed : inflatePos a (capU e I) b = b := if_pos ba.le
  have leB (q : ℕ) : inflatePos a (capU e I) q ≤ b ↔ q ≤ b := by
    simpa only [fixed] using inflate_le a (capU e I) q b
  rw [capN_lr,capN_lr,pos_inflate row,end_expand,leB,inflate_le]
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

theorem lift_inj {I : Items e} (D : Deletion e I) (a : ℕ) :
    Function.Injective (liftVertex (p := p) (n := n) D a) := by
  intro x y eq
  cases x <;> cases y
  case N.N x y =>
    have h := congrArg (readN D) (QVx.N.inj eq)
    exact congrArg QVx.N (by simpa only [read_inflate] using h)
  case N.C => cases eq
  case C.N => cases eq
  case C.C b J c H =>
    obtain ⟨start,labels⟩ := QVx.C.inj eq
    have vals := congrArg (fun i : Fin (rk p n e + 1) => i.val) start
    have bc : b = c := Fin.ext vals
    have jh := congrArg D.read labels
    simp only [upItems,expandItems,D.read_extend] at jh
    rw [bc,jh]

theorem lift_edge {I : Items e} (row : IsMSRow p n e) (D : Deletion e I)
    {a : Fin (rk p n e+1)} (ha : QVx.C a I ∈ qverts p n e)
    {x y : Vertex p n D.lengths} (hx : x ∈ prefixVerts p n D.lengths a.val)
    (hy : y ∈ prefixVerts p n D.lengths a.val) (ne : x ≠ y) :
    qadj p n e (liftVertex D a.val x) (liftVertex D a.val y) = true ↔ qadj p n D.lengths x y = true := by
  obtain ⟨xv,xb⟩ := mem_prefix.mp hx
  obtain ⟨yv,yb⟩ := mem_prefix.mp hy
  cases x <;> cases y
  case N.N => exact edge_inflate row D ha (mem_qv.mp xv) (mem_qv.mp yv) (fun h => ne (congrArg QVx.N h))
  case N.C => exact capN_lift row D (of_decide_eq_true yb) _ _
  case C.N => exact capN_lift row D (of_decide_eq_true xb) _ _
  case C.C => exact capcap_lift D (of_decide_eq_true xb) (of_decide_eq_true yb) _ _

end Deletion

theorem outer_collapse {p n e} (row : IsMSRow p n e)
    (ih : ∀ t : List ℕ, t.length < e.length → IsMSRow p n t → Stages p n t)
    {a : Fin (rk p n e + 1)} {I : Items e} (ha : QVx.C a I ∈ qverts p n e) :
    CMdim (flag (outerVerts a I) (qadj p n e)) (rowDim p n e - (support I).card) := by
  classical
  let D := deleteSupport I
  let U := outerVerts a I
  let T := prefixVerts p n D.lengths a.val
  let g := liftVertex (p := p) (n := n) D a.val
  have surj : ∀ x ∈ U, ∃ y ∈ T, g y = x := by
    intro x hx
    cases x with
    | N x =>
      obtain ⟨xv,adj⟩ := outer_N.mp hx
      obtain ⟨sv,eq⟩ := noncap_preimage row D a.val x xv adj
      exact ⟨.N (readN D x),mem_prefix.mpr ⟨mem_qv.mpr sv,rfl⟩,congrArg QVx.N eq⟩
    | C b J => exact cap_preimage row D ha hx
  let f (x : Vertex p n e) : Vertex p n D.lengths :=
    if h : x ∈ U then (surj x h).choose else .N (.F (fun _ => none) (fun _ => none))
  have fg {x} (h : x ∈ U) : f x ∈ T ∧ g (f x) = x := by simpa [f,h] using (surj x h).choose_spec
  have back (x) (h : x ∈ T) : g x ∈ U := lift_mem_outer row D ha h
  have card := D.card
  have non := Finset.card_pos.mpr (cap_support_nonempty ha)
  have cm := ih D.lengths (by omega) (D.row row) T (prefix_initial ..)
  have dimEq : rowDim p n e - (support I).card = rowDim p n D.lengths := by unfold rowDim; omega
  rw [dimEq]
  apply flag_chart f g (fun _ h => (fg h).1) back (fun _ h => (fg h).2)
    (fun x hx => lift_inj D a.val ((fg (back x hx)).2)) _ cm
  intro x hx y hy ne
  have xn := fg hx
  have yn := fg hy
  have nq : f x ≠ f y := fun eq => ne (xn.2.symm.trans ((congrArg g eq).trans yn.2))
  have edges : qadj p n e (g (f x)) (g (f y)) = true ↔ qadj p n D.lengths (f x) (f y) = true :=
    lift_edge row D ha xn.1 yn.1 nq
  rwa [xn.2,yn.2] at edges

theorem stages {p n e} (row : IsMSRow p n e) : Stages p n e := by
  intro S hs
  apply stage_of_factors row _ S hs
  intro a I ha
  exact ⟨inner_cm row ha, outer_collapse row (fun t ht row' => stages row') ha⟩
termination_by e.length

theorem full {p n e} (row : IsMSRow p n e) : CMdim (QMS p n e) (rowDim p n e) := by
  rw [← flag_qms]
  exact stages row _ ⟨Finset.filter_subset ..,Finset.Subset.rfl,fun _ _ _ _ h _ => h⟩

end MSQAux

theorem unitProof_MSQ : L40MSQ.MSQ := by
  exact fun _ _ _ row => MSQAux.full row
