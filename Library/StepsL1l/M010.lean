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
public import Library.StepsL1l.M009

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace VVQAux

open L40MS L40ADM BASEMSAux
open scoped BigOperators

variable {p n e : List ℕ} {a b c : ℕ}

abbrev V (p n e : List ℕ) := L40VVQ.VVx p.length n.length e.length (rk p n e + 1)
abbrev Item (k : ℕ) := Fin k → Option (Bool × Bool)
abbrev nadj (p n e : List ℕ) (x y : MVx p.length n.length e.length) :=
  L40VVQ.rule p n e x y || L40VVQ.rule p n e y x

structure RowFacts (p n e : List ℕ) : Prop where
  pp : Pos p
  pn : Pos n
  pe : Pos e
  bp : 2 ≤ p.sum
  sp : p.sum % 2 = 0
  sn : n.sum % 2 = 0
  se : e.sum % 2 = 0
  bn : 2 ≤ n.sum
  wp : ∀ s, lsize p s % 2 = count s % 2
  wn : ∀ s, lsize n s % 2 = count s % 2
  wev : ∀ s, lsize e s % 2 = 0
  adm : Admissible p.length n.length 1 1 true

theorem rowFacts (h : L40VVQ.IsVVRow p n e) : RowFacts p n e := by
  obtain ⟨po,no,ev,a,a2,b,b2⟩ := h
  have pp : Pos p := fun x hx => by have := po x hx; omega
  have pn : Pos n := fun x hx => by have := no x hx; omega
  have ep := fun x hx => (ev x hx).1
  refine ⟨pp,pn,fun x hx => (ev x hx).2, a2.trans (length_bound p pp), ?_, ?_, ?_, b2.trans (length_bound n pn),
    fun s => ?_, fun s => ?_, fun s => ?_, ?_⟩
  · simpa [a] using sum_parity p 1 po
  · simpa [b] using sum_parity n 1 no
  · simpa using sum_parity e 0 ep
  · simpa using size_parity p 1 po s
  · simpa using size_parity n 1 no s
  · simpa using size_parity e 0 ep s
  · simp [Admissible, a, Nat.add_mod, b]

abbrev Valid (p n e : List ℕ) (x : MVx p.length n.length e.length) := L40VVQ.isVx p n e (.N x) = true
theorem validF (h : RowFacts p n e) (s : Lab p.length) (t : Lab e.length) :
    Valid p n e (.F s t) ↔ count s % 2 = 1 := by
  simp only [Valid, L40VVQ.isVx, L40VVQ.qv, Bool.and_eq_true, decide_eq_true_eq]
  unfold rk levF
  have := h.wp s
  have := h.wev t
  have := h.bn
  have := size_bound p s
  have := size_bound e t
  omega

theorem validT (h : RowFacts p n e) (s : Lab n.length) (t : Lab e.length) :
    Valid p n e (.T s t) ↔ count s % 2 = 1 := by
  simp only [Valid, L40VVQ.isVx, L40VVQ.qv, Bool.and_eq_true, decide_eq_true_eq]
  unfold rk levT
  have := h.wn s
  have := h.wev t
  have := h.bp
  have := h.sp
  have := h.sn
  have := h.se
  have := size_bound n s
  have := size_bound e t
  omega

theorem validD (h : RowFacts p n e) (s : Lab p.length) (u : Lab e.length)
    (t : Lab n.length) (v : Lab e.length) :
    Valid p n e (.D s u t v) ↔ Total s ∧ Total t ∧ Split u v := by
  simp only [Valid, L40VVQ.isVx, L40VVQ.qv, Bool.and_eq_true, decide_eq_true_eq]
  unfold rk tau
  constructor
  · tauto
  · rintro ⟨hs,ht,hu⟩
    refine ⟨⟨⟨hs, ht⟩,hu⟩,?_⟩
    rw [total_size _ _ hs]
    have := h.wev u
    have := h.sp
    have := size_bound e u
    omega

theorem labelF (h : RowFacts p n e) (t : Lab p.length) (v : Lab e.length) :
    Valid p n e (.F t v) ↔ isF 1 (phi (.F (b := n.length) t v)) = true := by
  rw [validF h]
  have nonempty : count t % 2 = 1 → (∀ i, t i = none) → False := by
    intro odd empty
    simp [count, empty] at odd
  have range : ∀ z, z = none ∨ fe z = .o false ∨ fe z = .o true := by decide
  simp [phi, isF, fo_range, fo_zero, fe_bot, support_count, range]
  intro odd
  exact Or.inl (Classical.not_forall.mp (nonempty odd))

theorem labelT (h : RowFacts p n e) (t : Lab n.length) (v : Lab e.length) :
    Valid p n e (.T t v) ↔ isT 1 (phi (.T (a := p.length) t v)) = true := by
  rw [validT h]
  have nonempty : count t % 2 = 1 → (∀ i, t i = none) → False := by
    intro odd empty
    simp [count, empty] at odd
  have range : ∀ z, z = none ∨ te z = .h false ∨ te z = .h true := by decide
  simp [phi, isT, tn_range, tn_top, te_top, support_count, range]
  intro odd
  exact Or.inl (Classical.not_forall.mp (nonempty odd))

theorem kind {x : MVx p.length n.length e.length} (h : RowFacts p n e)
    (hx : Valid p n e x) : CMADMAux.HasKind 1 1 true (phi x) (tag x) := by
  cases x with
  | F s u => exact (labelF h s u).mp hx
  | T t v => exact (labelT h t v).mp hx
  | D s u t v =>
    obtain ⟨hs,ht,_⟩ := (validD h ..).mp hx
    exact labelD hs ht

theorem tag_le {x y : MVx p.length n.length e.length} (h : RowFacts p n e)
    (hx : Valid p n e x) (hy : Valid p n e y) (hl : pLe (phi x) (phi y) = true) :
    tag x ≤ tag y := CMADMAux.kinds_mono h.adm (kind h hx) (kind h hy) hl

private theorem recover_phi (h : RowFacts p n e) {x : MVx p.length n.length e.length}
    (hx : Valid p n e x) : recover (tag x) (phi x) = x := by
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
    have hs := ((validD h ..).mp hx).2.2
    simp [recover, tag, phi, po, no, fun i => d₁ _ _ (hs i), fun i => d₂ _ _ (hs i)]

private theorem phi_inj (h : RowFacts p n e) {x y : MVx p.length n.length e.length}
    (hx : Valid p n e x) (hy : Valid p n e y) (eq : phi x = phi y) : x = y := by
  have refl := (CMADMAux.coordinateOrder ..).le_refl (phi x)
  have tl := tag_le h hx hy (by rwa [← eq])
  have tr := tag_le h hy hx (by rwa [← eq])
  rw [← recover_phi h hx, ← recover_phi h hy, le_antisymm tl tr, eq]

private theorem edgeFF (h : RowFacts p n e) (s s' : Lab p.length) (u u' : Lab e.length)
    (ne : MVx.F (b := n.length) s u ≠ .F s' u') :
    nadj p n e (.F s u) (.F s' u') = true ↔ Comp (.F (b := n.length) s u) (.F s' u') := by
  have nf : ¬ (s = s' ∧ u = u') := fun ⟨a,b⟩ => ne (a ▸ b ▸ rfl)
  have nr : ¬ (s' = s ∧ u' = u) := fun ⟨a,b⟩ => nf ⟨a.symm,b.symm⟩
  have hf := @nested_ne p e h.pp h.pe s s' u u' nf
  have hr := @nested_ne p e h.pp h.pe s' s u' u nr
  simp only [Comp, relFF, nadj, L40VVQ.rule, incl, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, levF, Inc] at *
  grind

private theorem edgeTT (h : RowFacts p n e) (t t' : Lab n.length) (v v' : Lab e.length)
    (ne : MVx.T (a := p.length) t v ≠ .T t' v') :
    nadj p n e (.T t v) (.T t' v') = true ↔ Comp (.T (a := p.length) t v) (.T t' v') := by
  have nf : ¬ (t = t' ∧ v = v') := fun ⟨a,b⟩ => ne (a ▸ b ▸ rfl)
  have nr : ¬ (t' = t ∧ v' = v) := fun ⟨a,b⟩ => nf ⟨a.symm,b.symm⟩
  have hf := @nested_ne n e h.pn h.pe t t' v v' nf
  have hr := @nested_ne n e h.pn h.pe t' t v' v nr
  simp only [Comp, relTT, nadj, L40VVQ.rule, incl, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, levT, Inc] at *
  grind

theorem comp_forward (h : RowFacts p n e) {x y : MVx p.length n.length e.length}
    (hx : Valid p n e x) (hy : Valid p n e y) (lt : tag x < tag y) : Comp x y ↔ Rel x y :=
  or_iff_left (fun rev => (not_le_of_gt lt) (tag_le h hy hx rev))

private theorem edgeFT (h : RowFacts p n e) {s : Lab p.length} {t : Lab n.length} {u v : Lab e.length}
    (hx : Valid p n e (.F s u)) (hy : Valid p n e (.T t v)) :
    nadj p n e (.F s u) (.T t v) = true ↔ Comp (.F s u) (.T t v) := by
  rw [comp_forward h hx hy (by change (1 : Fin 4) < 3; decide), relFT]
  simp only [nadj, L40VVQ.rule, Bool.or_false, Bool.and_eq_true, disj, decide_eq_true_eq]
  unfold levF levT rk
  refine and_iff_right_of_imp (fun dis => ?_)
  have := size_apart e u v dis
  have := size_bound p s
  have := size_bound n t
  have := h.sp
  have := h.sn
  have := h.wp s
  have := h.wn t
  have := (validF h ..).mp hx
  have := (validT h ..).mp hy
  omega

private theorem edgeFD (h : RowFacts p n e) {a s : Lab p.length} {u f g : Lab e.length} {t : Lab n.length}
    (hx : Valid p n e (.F a u)) (hy : Valid p n e (.D s f t g)) :
    nadj p n e (.F a u) (.D s f t g) = true ↔ Comp (.F a u) (.D s f t g) := by
  rw [comp_forward h hx hy (by change (1 : Fin 4) < 2; decide), relFD]
  simp only [nadj, L40VVQ.rule, Bool.false_or, Bool.and_eq_true, incl, decide_eq_true_eq]
  unfold levF tau
  constructor
  · tauto
  · rintro ⟨hp,he⟩
    refine ⟨⟨?_,hp⟩,he⟩
    have := (size_inc p h.pp _ _ hp).1
    have := (size_inc e h.pe _ _ he).1
    have := total_size p s ((validD h ..).mp hy).1
    have := h.sp
    have := h.wp a
    have := (validF h ..).mp hx
    omega

private theorem edgeDT (h : RowFacts p n e) {s : Lab p.length} {t b : Lab n.length} {f g v : Lab e.length}
    (hx : Valid p n e (.D s f t g)) (hy : Valid p n e (.T b v)) :
    nadj p n e (.D s f t g) (.T b v) = true ↔ Comp (.D s f t g) (.T b v) := by
  obtain ⟨hs,ht,sp⟩ := (validD h ..).mp hx
  rw [comp_forward h hx hy (by change (2 : Fin 4) < 3; decide), relDT _ _ _ _ _ _ sp]
  simp only [nadj, L40VVQ.rule, Bool.or_false, Bool.and_eq_true, incl, decide_eq_true_eq]
  unfold levT tau rk
  constructor
  · tauto
  · rintro ⟨hn,he⟩
    refine ⟨⟨?_,hn⟩,he⟩
    have localDis : ∀ f g v : Option Bool, f.isSome ≠ g.isSome → (v = none ∨ v = g) →
        f = none ∨ v = none := by decide
    have := size_apart e f v (fun i => localDis _ _ _ (sp i) (he i))
    have := size_bound p s
    have := size_bound n b
    have := h.sn
    have := h.wn b
    have := (validT h ..).mp hy
    omega

private theorem ruleDD (h : RowFacts p n e)
    {s s' : Lab p.length} {t t' : Lab n.length} {u u' v v' : Lab e.length}
    (hx : Valid p n e (.D s u t v)) (hy : Valid p n e (.D s' u' t' v'))
    (ne : MVx.D s u t v ≠ .D s' u' t' v') :
    L40VVQ.rule p n e (.D s u t v) (.D s' u' t' v') = true ↔ Rel (.D s u t v) (.D s' u' t' v') := by
  obtain ⟨_,_,sp⟩ := (validD h ..).mp hx
  obtain ⟨_,ht',sp'⟩ := (validD h ..).mp hy
  have smaller : tau p e s u ≠ rk p n e := by
    unfold tau rk
    have := size_bound p s
    have := size_bound e u
    have := h.bn
    omega
  have positive : tau p e s u ≠ 0 := by
    unfold tau
    rw [total_size _ _ ((validD h ..).mp hx).1]
    have := h.bp
    omega
  rw [relDD _ _ _ _ _ _ _ _ sp sp']
  simp only [L40VVQ.rule, positive, smaller, decide_false, Bool.false_and, Bool.or_false, Bool.and_eq_true,
    incl, decide_eq_true_eq]
  constructor
  · tauto
  · rintro ⟨⟨ps,pu⟩,nt,nv⟩
    refine ⟨⟨⟨⟨?_,ps⟩,pu⟩,nt⟩,nv⟩
    obtain ⟨pLeq,pEq⟩ := size_inc p h.pp _ _ ps
    obtain ⟨eLeq,eEq⟩ := size_inc e h.pe _ _ pu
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

theorem edge_flip {x y : MVx p.length n.length e.length}
    (edge : nadj p n e x y = true ↔ Comp x y) : nadj p n e y x = true ↔ Comp y x := by
  change (L40VVQ.rule p n e y x || L40VVQ.rule p n e x y) = true ↔ _
  rw [Bool.or_comm (L40VVQ.rule p n e y x)]
  exact edge.trans or_comm

theorem edge (h : RowFacts p n e) {x y : MVx p.length n.length e.length}
    (hx : Valid p n e x) (hy : Valid p n e y) (ne : x ≠ y) :
    nadj p n e x y = true ↔ Comp x y := by
  cases x <;> cases y
  · exact edgeFF h _ _ _ _ ne
  · exact edgeFT h hx hy
  · exact edgeFD h hx hy
  · exact edge_flip (edgeFT h hy hx)
  · exact edgeTT h _ _ _ _ ne
  · exact edge_flip (edgeDT h hy hx)
  · exact edge_flip (edgeFD h hy hx)
  · exact edgeDT h hx hy
  · simp only [nadj, Bool.or_eq_true, Comp]
    exact or_congr (ruleDD h hx hy ne) (ruleDD h hy hx ne.symm)

def ori (I : Item c) : Lab c := fun i => (I i).map Prod.fst
def half (I : Item c) : Lab c := fun i => (I i).map Prod.snd
theorem weight (I : Item e.length) : L40VVQ.capU e I = lsize e (ori I) := by
  simp [L40VVQ.capU, lsize, ori]

theorem cap_valid (h : RowFacts p n e) (I : Item e.length) :
    L40VVQ.isVx p n e (.C 0 I) = true ↔ ∃ i, I i ≠ none := by
  have := h.wev (ori I)
  have := size_bound e (ori I)
  have := h.bp
  have z : lsize e (ori I) = 0 ↔ ∀ i, I i = none := by
    rw [size_zero e h.pe]
    simp [ori]
  simp only [L40VVQ.isVx, Bool.and_eq_true]
  constructor
  · rintro ⟨_,len⟩
    have k := of_decide_eq_true len
    simp only [L40VVQ.beta, Fin.val_zero, zero_add, weight] at k
    exact Classical.not_forall.mp (fun he => by have := z.mpr he; omega)
  · intro ex
    have nz : lsize e (ori I) ≠ 0 := fun eq => ex.elim (fun i hi => hi (z.mp eq i))
    refine ⟨⟨decide_eq_true ⟨rfl,Nat.zero_le _⟩,decide_eq_true ?_⟩,decide_eq_true ?_⟩
    all_goals simp only [L40VVQ.beta, Fin.val_zero, zero_add, weight, rk]
    all_goals omega

def itemCoord : Option (Bool × Bool) → WE
  | none => .bot
  | some (o,h) => .i o h

def readItem : WE → Option (Bool × Bool)
  | .i o h => some (o,h)
  | _ => none

def capMap (I : Item c) : El a b c :=
  .mk (fun _ => .z) (fun _ => .z) (fun i => itemCoord (I i))

def baseMap {a b c m} : L40VVQ.VVx a b c m → El a b c
  | .N x => BASEMSAux.phi x
  | .C _ I => capMap I

def baseKind {a b c m} : L40VVQ.VVx a b c m → Fin 4
  | .N x => BASEMSAux.tag x
  | .C .. => 0

def atBase {a b c m} : L40VVQ.VVx a b c m → Prop
  | .N _ => True
  | .C al _ => al.val = 0

abbrev BaseValid (p n e : List ℕ) (x : V p n e) :=
  L40VVQ.isVx p n e x = true ∧ atBase x

theorem cap_label (I : Item c) : isCap (capMap (a := a) (b := b) I) = true ↔ ∃ i, I i ≠ none := by
  have allowed : ∀ s, itemCoord s = .bot ∨ ∃ x y, itemCoord s = .i x y := by decide
  have bot : ∀ s, itemCoord s = .bot ↔ s = none := by decide
  simp only [isCap, capMap, Bool.and_eq_true]
  constructor
  · intro hc
    obtain ⟨i,hi⟩ := of_decide_eq_true hc.2
    exact ⟨i,fun z => hi ((bot _).mpr z)⟩
  · rintro ⟨i,hi⟩
    exact ⟨⟨⟨decide_eq_true (fun _ => trivial),decide_eq_true (fun _ => trivial)⟩,
      decide_eq_true (fun j => allowed (I j))⟩,decide_eq_true ⟨i,fun z => hi ((bot _).mp z)⟩⟩

private theorem base_kind (h : RowFacts p n e) {x : V p n e} (hx : BaseValid p n e x) :
    CMADMAux.HasKind 1 1 true (baseMap x) (baseKind x) := by
  cases x with
  | N x => exact kind h hx.1
  | C al I =>
    have eq : al = 0 := Fin.ext hx.2
    subst al
    exact ⟨rfl, (cap_label I).mpr ((cap_valid h I).mp hx.1)⟩

private theorem base_inj (h : RowFacts p n e) {x y : V p n e} (hx : BaseValid p n e x)
    (hy : BaseValid p n e y) (eq : baseMap x = baseMap y) : x = y := by
  have k : baseKind x = baseKind y := by
    have r := (CMADMAux.coordinateOrder ..).le_refl (baseMap x)
    apply le_antisymm
    · exact CMADMAux.kinds_mono h.adm (base_kind h hx) (base_kind h hy) (by rwa [← eq])
    · exact CMADMAux.kinds_mono h.adm (base_kind h hy) (base_kind h hx) (by rwa [← eq])
  cases x with
  | N x =>
    cases y with
    | N y => exact congrArg _ (phi_inj h hx.1 hy.1 eq)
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

theorem onto (h : RowFacts p n e) {y : El p.length n.length e.length}
    (hy : y ∈ famP _ _ _ 1 1 true) :
    ∃ x, BaseValid p n e x ∧ baseMap x = y := by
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
      exact ⟨.N x, ⟨(labelF h ..).mpr (eq.symm ▸ hf), trivial⟩, eq⟩
    · have raw := hc
      simp only [isCap, Bool.and_eq_true, decide_eq_true_eq] at raw
      let I : Item e.length := fun i => readItem (pe i)
      have read : ∀ w, (w = .bot ∨ ∃ x y, w = .i x y) → itemCoord (readItem w) = w := by decide
      have eq : capMap I = .mk po no pe := mkEq
        (funext fun i => (raw.1.1.1 i).symm) (funext fun i => (raw.1.1.2 i).symm)
        (funext fun i => read _ (raw.1.2 i))
      exact ⟨.C 0 I, ⟨(cap_valid h I).mpr ((cap_label I).mp (eq.symm ▸ hc)), rfl⟩, eq⟩
    · simp only [isD, Bool.and_eq_true, decide_eq_true_eq] at hd
      have r₁ : ∀ w, (∃ b, w = .s b) → fo (readW w) = w := by decide
      have r₂ : ∀ w, (∃ b, w = .s b) → tn (readW w) = w := by decide
      have r₃ : ∀ w, (∃ b, w = .h b ∨ w = .o b) → de (readO w) (readH w) = w := by decide
      have sign : ∀ w, (∃ b, w = .s b) → (readW w).isSome = true := by decide
      have sides : ∀ w, (∃ b, w = .h b ∨ w = .o b) → (readO w).isSome ≠ (readH w).isSome := by decide
      refine ⟨.N (.D (fun i => readW (po i)) (fun i => readO (pe i))
        (fun i => readW (no i)) (fun i => readH (pe i))), ⟨(validD h ..).mpr ?_, trivial⟩, ?_⟩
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
      exact ⟨.N x, ⟨(labelT h ..).mpr (eq.symm ▸ ht), trivial⟩, eq⟩

private theorem cap_inc_size (h : RowFacts p n e) (I J : Item e.length)
    (inc : L40VVQ.inclI I J = true) :
    L40VVQ.capU e I ≤ L40VVQ.capU e J ∧ (L40VVQ.capU e I = L40VVQ.capU e J → I = J) := by
  have hi := of_decide_eq_true inc
  have ho : Inc (ori I) (ori J) := by
    intro i
    rcases hi i with z | z <;> simp [ori, z]
  obtain ⟨hle, heq⟩ := size_inc e h.pe _ _ ho
  rw [weight, weight]
  refine ⟨hle, fun eq => funext fun i => ?_⟩
  rcases hi i with z | z
  · have := congrFun (heq eq) i
    have hj : J i = none := by simpa [ori, z] using this
    exact z.trans hj.symm
  · exact z

theorem orient_size (h : RowFacts p n e) (I : Item e.length) (u : Lab e.length)
    (inc : L40VVQ.orientIn I u = true) : L40VVQ.capU e I ≤ lsize e u := by
  rw [weight]
  apply (size_inc e h.pe _ _ ?_).1
  intro i
  rcases of_decide_eq_true inc i with hi | hi
  · exact Or.inl (by simp [ori, hi])
  · exact Or.inr hi.symm

theorem avoids_size (I : Item e.length) (v : Lab e.length) (ha : L40VVQ.avoids I v = true) :
    L40VVQ.capU e I + lsize e v ≤ e.sum := by
  rw [weight]
  apply size_apart
  intro i
  rcases of_decide_eq_true ha i with hi | hi
  · exact Or.inl (by simp [ori, hi])
  · exact Or.inr hi

private theorem capN_rel (h : RowFacts p n e) (I : Item e.length) {x : MVx p.length n.length e.length}
    (hx : Valid p n e x) :
    L40VVQ.capN p n e 0 I x = true ↔ pLe (capMap I) (phi x) = true := by
  cases x with
  | F s u =>
    have pe : ∀ i t, (itemCoord i).le (fe t) = true ↔ i = none ∨ t = i.map Prod.fst := by decide
    have eq : pLe (capMap I) (phi (.F (b := n.length) s u)) = true ↔ L40VVQ.orientIn I u = true := by
      simp [capMap, phi, CMADMAux.pLe_mk, z_le, pe, L40VVQ.orientIn]
    rw [eq]
    have odds := (validF h ..).mp hx
    have := h.wp s
    have bound := orient_size h I u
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
  | T t v =>
    have pe : ∀ i z, (itemCoord i).le (te z) = true ↔ i = none ∨ z = none := by decide
    have eq : pLe (capMap I) (phi (.T (a := p.length) t v)) = true ↔ L40VVQ.avoids I v = true := by
      simp [capMap, phi, CMADMAux.pLe_mk, z_le, pe, L40VVQ.avoids]
    rw [eq]
    have odds := (validT h ..).mp hx
    have := h.wn t
    have := h.sn
    have := h.bp
    have := size_bound n t
    have := size_bound e v
    have impossible : ¬ rk p n e - levT n e t v ≤ 0 := by unfold rk levT; omega
    have no : decide (rk p n e - levT n e t v ≤ 0) = false := decide_eq_false impossible
    simp only [L40VVQ.capN, no, Bool.false_and, Bool.false_or, Bool.or_false,
      L40VVQ.beta, zero_add, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · exact And.right
    · intro ho
      refine ⟨?_,ho⟩
      have := avoids_size I v ho
      unfold levT rk
      omega
  | D s u t v =>
    have pe : ∀ i f g, (itemCoord i).le (de f g) = true ↔ i = none ∨ f = i.map Prod.fst := by decide
    have eq : pLe (capMap I) (phi (.D s u t v)) = true ↔ L40VVQ.orientIn I u = true := by
      simp [capMap, phi, CMADMAux.pLe_mk, z_le, pe, L40VVQ.orientIn]
    rw [eq]
    have := total_size _ _ ((validD h ..).mp hx).1
    have := h.bp
    have impossible : ¬ tau p e s u ≤ 0 := by unfold tau; omega
    have no : decide (tau p e s u ≤ 0) = false := decide_eq_false impossible
    simp only [L40VVQ.capN, no, Bool.false_and, Bool.false_or, Bool.or_false,
      L40VVQ.beta, zero_add, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · exact And.right
    · intro ho
      refine ⟨?_,ho⟩
      have := orient_size h I u ho
      unfold tau
      omega

theorem capcap_rel (h : RowFacts p n e) (I J : Item e.length) (ne : I ≠ J) :
    L40VVQ.capcap e 0 I 0 J = true ↔
      pLe (capMap (a := p.length) (b := n.length) I) (capMap J) = true ∨
      pLe (capMap (a := p.length) (b := n.length) J) (capMap I) = true := by
  have pe : ∀ x y, (itemCoord x).le (itemCoord y) = true ↔ x = none ∨ x = y := by decide
  have rel (A B : Item e.length) : pLe (capMap (a := p.length) (b := n.length) A) (capMap B) = true ↔
      L40VVQ.inclI A B = true := by simp [capMap, CMADMAux.pLe_mk, pe, z_le, L40VVQ.inclI]
  rw [rel, rel]
  simp only [L40VVQ.capcap, L40VVQ.beta, zero_add, decide_true, Bool.true_and, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · rintro ⟨_, (⟨_,ij⟩ | ⟨_,ji⟩) | ⟨hd,_⟩⟩
    · exact Or.inl ij
    · exact Or.inr ji
    · omega
  · rintro (ij | ji)
    · obtain ⟨le,eq⟩ := cap_inc_size h I J ij
      exact ⟨by intro hh; exact ne (eq (by omega)), Or.inl (Or.inl ⟨by omega,ij⟩)⟩
    · obtain ⟨le,eq⟩ := cap_inc_size h J I ji
      exact ⟨by intro hh; exact ne.symm (eq (by omega)), Or.inl (Or.inr ⟨by omega,ji⟩)⟩

private theorem base_edge (h : RowFacts p n e) {x y : V p n e}
    (hx : BaseValid p n e x) (hy : BaseValid p n e y) (ne : x ≠ y) :
    L40VVQ.qadj p n e x y = true ↔
      pLe (baseMap x) (baseMap y) = true ∨ pLe (baseMap y) (baseMap x) = true := by
  have cn (I : Item e.length) (z : MVx p.length n.length e.length)
      (hc : BaseValid p n e (.C 0 I)) (hz : Valid p n e z) :
      L40VVQ.capN p n e 0 I z = true ↔ pLe (capMap I) (phi z) = true ∨ pLe (phi z) (capMap I) = true := by
    rw [capN_rel h I hz, or_iff_left]
    intro rev
    have le := CMADMAux.kinds_mono h.adm (kind h hz) (base_kind h hc) rev
    cases z <;> norm_num [baseKind, BASEMSAux.tag] at le
  cases x with
  | N x =>
    cases y with
    | N y => exact edge h hx.1 hy.1 (fun eq => ne (congrArg _ eq))
    | C al J =>
      have eq : al = 0 := Fin.ext hy.2
      subst al
      exact (cn J x hy hx.1).trans or_comm
  | C al I =>
    have eq : al = 0 := Fin.ext hx.2
    subst al
    cases y with
    | N y => exact cn I y hx hy.1
    | C al J =>
      have eq : al = 0 := Fin.ext hy.2
      subst al
      exact capcap_rel h I J (fun eq => ne (congrArg _ eq))

noncomputable def flag {V : Type*} (A : Finset V) (r : V → V → Bool) :
    Finset (Finset V) := by
  classical
  exact A.powerset.filter (fun C => ∀ x ∈ C, ∀ y ∈ C, x ≠ y → r x y = true)

theorem mem_flag {V : Type*} [DecidableEq V] {A C : Finset V} {r : V → V → Bool} :
    C ∈ flag A r ↔ C ⊆ A ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → r x y = true := by
  classical
  simp [flag]

theorem flag_complex {V : Type*} [DecidableEq V] (A : Finset V) (r : V → V → Bool) :
    F1.IsComplex (flag A r) := by
  constructor
  · exact mem_flag.mpr (by simp)
  · intro C hc D sub
    obtain ⟨ha,hr⟩ := mem_flag.mp hc
    exact mem_flag.mpr ⟨sub.trans ha, fun x hx y hy => hr x (sub hx) y (sub hy)⟩

noncomputable def baseVerts (p n e : List ℕ) : Finset (V p n e) := by
  classical
  exact (L40VVQ.qverts p n e).filter atBase

noncomputable def base (p n e : List ℕ) :=
  flag (baseVerts p n e) (L40VVQ.qadj p n e)

private theorem memBase {C : Finset (V p n e)} :
    C ∈ base p n e ↔ (∀ x ∈ C, BaseValid p n e x) ∧
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → L40VVQ.qadj p n e x y = true := by
  classical
  simp [base, mem_flag, Finset.subset_iff, baseVerts, L40VVQ.qverts, BaseValid]

theorem memDelta {C : Finset (El a b c)} :
    C ∈ DeltaP a b c 1 1 true ↔ (∀ x ∈ C, x ∈ famP a b c 1 1 true) ∧
      ∀ x ∈ C, ∀ y ∈ C, pLe x y = true ∨ pLe y x = true := by
  simp [DeltaP, Finset.subset_iff]

theorem transfer (h : RowFacts p n e) :
    CMADMAux.CMdim (base p n e) (((p.length/2 : ℕ) : ℤ) + ((n.length/2 : ℕ) : ℤ) + (e.length : ℤ)) := by
  classical
  let P := famP p.length n.length e.length 1 1 true
  let g (y : El p.length n.length e.length) : V p n e :=
    if hy : y ∈ P then (onto h hy).choose else .N (.F (fun _ => none) (fun _ => none))
  have rg {y} (hy : y ∈ P) : BaseValid p n e (g y) ∧ baseMap (g y) = y := by
    simpa only [g, dif_pos hy] using (onto h hy).choose_spec
  have target {x : V p n e} (hx : BaseValid p n e x) : baseMap x ∈ P :=
    CMADMAux.mem_famP_iff.mpr ⟨baseKind x,base_kind h hx⟩
  have lg {x : V p n e} (hx : BaseValid p n e x) : g (baseMap x) = x :=
    base_inj h (rg (target hx)).1 hx (rg (target hx)).2
  refine CMADMAux.CMdim_of_maps (B := DeltaP p.length n.length e.length 1 1 true)
    ?_ baseMap g ?_ ?_ ?_ ?_ ?_
  · constructor
    · exact memBase.mpr (by simp)
    · intro C hc D sub
      obtain ⟨valid,clique⟩ := memBase.mp hc
      exact memBase.mpr ⟨fun x hx => valid x (sub hx),fun x hx y hy => clique x (sub hx) y (sub hy)⟩
  · intro C hc
    obtain ⟨valid,clique⟩ := memBase.mp hc
    apply memDelta.mpr
    constructor
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := image_witness hy
      exact target (valid x hx)
    · intro v hv w hw
      obtain ⟨x,hx,rfl⟩ := image_witness hv
      obtain ⟨y,hy,rfl⟩ := image_witness hw
      by_cases eq : x = y
      · subst y
        exact Or.inl ((CMADMAux.coordinateOrder ..).le_refl _)
      · exact (base_edge h (valid x hx) (valid y hy) eq).mp (clique x hx y hy eq)
  · intro D hd
    obtain ⟨valid,chain⟩ := memDelta.mp hd
    apply memBase.mpr
    constructor
    · intro x hx
      obtain ⟨v,hv,rfl⟩ := image_witness hx
      exact (rg (valid v hv)).1
    · intro x hx y hy ne
      obtain ⟨v,hv,rfl⟩ := image_witness hx
      obtain ⟨w,hw,rfl⟩ := image_witness hy
      have rv := rg (valid v hv)
      have rw' := rg (valid w hw)
      apply (base_edge h rv.1 rw'.1 ne).mpr
      simpa only [rv.2, rw'.2] using chain v hv w hw
  · exact fun C hc x hx => lg ((memBase.mp hc).1 x hx)
  · exact fun D hd y hy => (rg ((memDelta.mp hd).1 y hy)).2
  · exact unitProof_CMADM _ _ _ 1 1 true h.adm

theorem base_CM (row : L40VVQ.IsVVRow p n e) :
    CMADMAux.CMdim (base p n e) (((p.length/2 : ℕ) : ℤ) + ((n.length/2 : ℕ) : ℤ) + (e.length : ℤ)) :=
  transfer (rowFacts row)

section FlagLinks

variable {X : Type} [LinearOrder X] {r : X → X → Bool} {A : Finset X} {v : X}

/-- Both directed tests allow use with any presentation of the flag relation. -/
noncomputable def neighbors (A : Finset X) (r : X → X → Bool) (v : X) :=
  A.filter (fun x => x ≠ v ∧ r v x = true ∧ r x v = true)

theorem flag_link : F1.link (flag (insert v A) r) {v} = flag (neighbors A r v) r := by
  classical
  ext C
  simp only [F1.link, Finset.mem_filter, Finset.union_singleton, Finset.disjoint_singleton_right,
    mem_flag, neighbors]
  constructor
  · rintro ⟨⟨sub,clique⟩,nv,_,large⟩
    refine ⟨fun x hx => ?_,clique⟩
    have ne : x ≠ v := fun eq => nv (eq ▸ hx)
    exact Finset.mem_filter.mpr ⟨(Finset.mem_insert.mp (sub hx)).resolve_left ne,ne,
      large v (by simp) x (Finset.mem_insert_of_mem hx) ne.symm,
      large x (Finset.mem_insert_of_mem hx) v (by simp) ne⟩
  · rintro ⟨sub,clique⟩
    have small : C ⊆ A := fun x hx => (Finset.mem_filter.mp (sub hx)).1
    refine ⟨⟨small.trans (Finset.subset_insert ..),clique⟩,
      fun hv => (Finset.mem_filter.mp (sub hv)).2.1 rfl, Finset.insert_subset_insert _ small, ?_⟩
    intro x hx y hy ne
    rcases Finset.mem_insert.mp hx with ex | mx <;> rcases Finset.mem_insert.mp hy with ey | my
    all_goals try subst x
    all_goals try subst y
    · exact (ne rfl).elim
    · exact (Finset.mem_filter.mp (sub my)).2.2.1
    · exact (Finset.mem_filter.mp (sub mx)).2.2.2
    · exact clique x mx y my ne

theorem flag_step [Fintype X] (hv : v ∉ A) {d : ℤ} (old : CMADMAux.CMdim (flag A r) d)
    (link : CMADMAux.CMdim (flag (neighbors A r v) r) (d-1)) :
    CMADMAux.CMdim (flag (insert v A) r) d := by
  classical
  let K := flag (insert v A) r
  let S := CMADMAux.closedStar K v
  have kC : F1.IsComplex K := flag_complex ..
  have one : {v} ∈ K := mem_flag.mpr (by simp)
  have newlink : CMADMAux.CMdim (F1.link K {v}) (d-1) := by rwa [flag_link]
  have star : CMADMAux.CMdim S d := by
    simpa only [sub_add_cancel] using CMADMAux.CMdim_closedStar kC one newlink
  have del (C : Finset X) : C ∈ flag A r ↔ C ∈ K ∧ v ∉ C := by
    change _ ↔ C ∈ flag (insert v A) r ∧ _
    simp only [mem_flag]
    constructor
    · exact fun ⟨sub,hr⟩ => ⟨⟨sub.trans (Finset.subset_insert ..),hr⟩,fun h => hv (sub h)⟩
    · rintro ⟨⟨sub,hr⟩,nv⟩
      exact ⟨fun x hx => (Finset.mem_insert.mp (sub hx)).resolve_left (fun eq => nv (eq ▸ hx)),hr⟩
  have un : flag A r ∪ S = K := by
    ext C
    simp only [Finset.mem_union, del, S, CMADMAux.mem_closedStar kC]
    by_cases hvC : v ∈ C
    · simp [hvC]
    · exact ⟨fun h => h.elim And.left (fun hi => kC.2 _ hi _ (Finset.subset_insert ..)),
        fun h => Or.inl ⟨h,hvC⟩⟩
  have inter : flag A r ∩ S = F1.link K {v} := by
    ext C
    simp only [Finset.mem_inter, del, S, CMADMAux.mem_closedStar kC, F1.link, Finset.mem_filter,
      Finset.disjoint_singleton_right, Finset.union_singleton, and_assoc]
  change CMADMAux.CMdim K d
  rw [← un]
  exact CMADMAux.cm_glue old star (inter ▸ newlink)

end FlagLinks

theorem Q_eq_flag (p n e : List ℕ) :
    L40VVQ.QVV p n e = flag (L40VVQ.qverts p n e) (L40VVQ.qadj p n e) := by
  classical
  ext C
  simp [L40VVQ.QVV, mem_flag]

theorem without_pe (h : L40VVQ.IsVVRow p n []) :
    CMADMAux.CMdim (L40VVQ.QVV p n []) (((p.length/2 : ℕ) : ℤ) + ((n.length/2 : ℕ) : ℤ)) := by
  have eq : L40VVQ.qverts p n [] = baseVerts p n [] := by
    classical
    ext x
    cases x with
    | N x => simp [baseVerts, atBase]
    | C al I =>
      simp [baseVerts, L40VVQ.qverts, L40VVQ.isVx, L40VVQ.beta, L40VVQ.capU, atBase]
  rw [Q_eq_flag, eq]
  simpa only [List.length_nil, Nat.cast_zero, add_zero, base] using base_CM h

theorem flag_split {X : Type} [LinearOrder X] [Fintype X] {A B : Finset X} {r : X → X → Bool}
    (dis : Disjoint A B) (cross : ∀ x ∈ A, ∀ y ∈ B, r x y = true ∧ r y x = true)
    {a b : ℤ} (ha : CMADMAux.CMdim (flag A r) a) (hb : CMADMAux.CMdim (flag B r) b) :
    CMADMAux.CMdim (flag (A ∪ B) r) (a+b+1) := by
  classical
  apply CMADMAux.CMdim_split (flag_complex ..) (· ∈ A) _ _ _ ha hb
  · intro C
    constructor
    · intro h
      have sub := (mem_flag.mp h).1
      have cl := (mem_flag.mp h).2
      have rest (D : Finset X) : C ∩ D ∈ flag D r :=
        mem_flag.mpr ⟨Finset.inter_subset_right,
          fun x hx y hy => cl x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1⟩
      refine ⟨_,rest A,_,rest B,?_⟩
      ext x
      simp only [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun h => h.elim And.left And.left,fun h => (Finset.mem_union.mp (sub h)).imp (And.intro h) (And.intro h)⟩
    · rintro ⟨D,hd,E,he,rfl⟩
      obtain ⟨sd,cd⟩ := mem_flag.mp hd
      obtain ⟨se,ce⟩ := mem_flag.mp he
      refine mem_flag.mpr ⟨Finset.union_subset_union sd se,?_⟩
      intro x hx y hy hne
      rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
      · exact cd x hx y hy hne
      · exact (cross x (sd hx) y (se hy)).1
      · exact (cross y (sd hy) x (se hx)).2
      · exact ce x hx y hy hne
  · exact fun _ h _ hx => (mem_flag.mp h).1 hx
  · exact fun _ h _ hx hh => Finset.disjoint_left.mp dis hh ((mem_flag.mp h).1 hx)

theorem flag_chart {X Y : Type} [LinearOrder X] [LinearOrder Y] [Nonempty Y] {A : Finset X} {B : Finset Y}
    {r : X → X → Bool} {s : Y → Y → Bool} (f : Y → X)
    (image : ∀ x, x ∈ A ↔ ∃ y ∈ B, f y = x)
    (inj : ∀ y ∈ B, ∀ z ∈ B, f y = f z → y = z)
    (edge : ∀ y ∈ B, ∀ z ∈ B, y ≠ z → (r (f y) (f z) = true ↔ s y z = true))
    {d : ℤ} (h : CMADMAux.CMdim (flag B s) d) : CMADMAux.CMdim (flag A r) d := by
  classical
  let g (x : X) := if hx : x ∈ A then ((image x).mp hx).choose else Classical.arbitrary Y
  have left {x} (hx : x ∈ A) : g x ∈ B ∧ f (g x) = x := by
    simpa only [g, dif_pos hx] using ((image x).mp hx).choose_spec
  have fm {y} (hy : y ∈ B) := (image (f y)).mpr ⟨y,hy,rfl⟩
  have right {y} (hy : y ∈ B) : g (f y) = y := inj _ (left (fm hy)).1 _ hy (left (fm hy)).2
  apply CMADMAux.CMdim_of_maps (flag_complex ..) g f _ _ _ _ h
  · intro C hc
    obtain ⟨sub,cl⟩ := mem_flag.mp hc
    refine mem_flag.mpr ⟨Finset.image_subset_iff.mpr (fun x hx => (left (sub hx)).1),?_⟩
    intro v hv w hw ne
    obtain ⟨x,hx,rfl⟩ := BASEMSAux.image_witness hv
    obtain ⟨y,hy,rfl⟩ := BASEMSAux.image_witness hw
    apply (edge _ (left (sub hx)).1 _ (left (sub hy)).1 ne).mp
    rw [(left (sub hx)).2, (left (sub hy)).2]
    exact cl x hx y hy (fun eq => ne (congrArg _ eq))
  · intro C hc
    obtain ⟨sub,cl⟩ := mem_flag.mp hc
    refine mem_flag.mpr ⟨Finset.image_subset_iff.mpr (fun x hx => fm (sub hx)),?_⟩
    intro v hv w hw ne
    obtain ⟨x,hx,rfl⟩ := BASEMSAux.image_witness hv
    obtain ⟨y,hy,rfl⟩ := BASEMSAux.image_witness hw
    have nxy := fun eq => ne (congrArg f eq)
    exact (edge x (sub hx) y (sub hy) nxy).mpr (cl x hx y hy nxy)
  · exact fun _ hc _ hx => (left ((mem_flag.mp hc).1 hx)).2
  · exact fun _ hc _ hx => right ((mem_flag.mp hc).1 hx)

section Stages
variable {X : Type} [LinearOrder X] [Fintype X] {K : Type} [LinearOrder K]
variable {r : X → X → Bool} {B T : Finset X} {key : X → K}

def Initial (B T : Finset X) (key : X → K) (S : Finset X) :=
  B ⊆ S ∧ S ⊆ B ∪ T ∧ ∀ x ∈ S, x ∉ B → ∀ y ∈ T, key y < key x → y ∈ S

theorem stage_induction {d : ℤ} (baseCM : CMADMAux.CMdim (flag B r) d)
    (tie : ∀ v ∈ T, ∀ w ∈ T, v ≠ w → key v = key w → r v w = false)
    (links : ∀ v ∈ T, v ∉ B →
      CMADMAux.CMdim (flag (neighbors (B ∪ T.filter (fun w => key w < key v)) r v) r) (d-1))
    (S : Finset X) (hs : Initial B T key S) : CMADMAux.CMdim (flag S r) d := by
  classical
  by_cases eq : S = B
  · simpa only [eq] using baseCM
  have extra : (S \ B).Nonempty := by
    by_contra! empty
    apply eq
    exact le_antisymm (by simpa using empty) hs.1
  obtain ⟨v,hv,maximal⟩ := (S \ B).exists_max_image key extra
  obtain ⟨vm,vb⟩ := Finset.mem_sdiff.mp hv
  have vt := (Finset.mem_union.mp (hs.2.1 vm)).resolve_left vb
  have pred : Initial B T key (S.erase v) := by
    refine ⟨fun x hx => Finset.mem_erase.mpr ⟨fun he => vb (he ▸ hx),hs.1 hx⟩,
      (Finset.erase_subset ..).trans hs.2.1,?_⟩
    intro x hx xb y yt lt
    have xm := (Finset.mem_erase.mp hx).2
    refine Finset.mem_erase.mpr ⟨?_,hs.2.2 x xm xb y yt lt⟩
    rintro rfl
    exact lt.not_ge (maximal x (Finset.mem_sdiff.mpr ⟨xm,xb⟩))
  have ih := stage_induction baseCM tie links (S.erase v) pred
  have nb : neighbors (S.erase v) r v = neighbors (B ∪ T.filter (fun w => key w < key v)) r v := by
    ext w
    simp only [neighbors, Finset.mem_filter, Finset.mem_erase, Finset.mem_union]
    constructor
    · rintro ⟨⟨ne,wm⟩,oth⟩
      refine ⟨?_,oth⟩
      by_cases wb : w ∈ B
      · exact Or.inl wb
      have wt := (Finset.mem_union.mp (hs.2.1 wm)).resolve_left wb
      refine Or.inr ⟨wt,lt_of_le_of_ne (maximal w (Finset.mem_sdiff.mpr ⟨wm,wb⟩)) ?_⟩
      intro keq
      have bad := tie v vt w wt ne.symm keq.symm
      simp [bad] at oth
    · rintro ⟨wb | ⟨wt,lt⟩,oth⟩
      · exact ⟨⟨oth.1,hs.1 wb⟩,oth⟩
      · exact ⟨⟨oth.1,hs.2.2 v vm vb w wt lt⟩,oth⟩
  have step := flag_step (Finset.notMem_erase v S) ih (nb ▸ links v vt vb)
  rwa [Finset.insert_erase vm] at step
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem vm

end Stages

namespace Inner

/-- Half-scale positions of caps with fixed items. Supports retain the original PE indices. -/
@[ext] structure Cap (c M : ℕ) where
  start : Fin (M+1)
  supp : Finset (Fin c)
  deriving Fintype, Inhabited

variable {M : ℕ}

noncomputable instance : LinearOrder (Cap c M) := CMADMAux.enumOrder _
attribute [local instance 5] Classical.propDecidable

set_option maxHeartbeats 900000

abbrev C := Cap c M
abbrev mass (m : Fin c → ℕ) (S : Finset (Fin c)) := ∑ i ∈ S, m i
def finish (m : Fin c → ℕ) (x : Cap c M) := x.start.val + mass m x.supp + 1

def fits (m : Fin c → ℕ) (W : Finset (Fin c)) (x : Cap c M) : Prop :=
  x.supp.Nonempty ∧ x.supp ⊂ W ∧ finish m x ≤ mass m W + 1

noncomputable def vertices (m : Fin c → ℕ) (W : Finset (Fin c)) : Finset (Cap c M) := by
  classical
  exact Finset.univ.filter (fits m W)

noncomputable def first (m : Fin c → ℕ) (W : Finset (Fin c)) : Finset (Cap c M) := by
  classical
  exact (vertices m W).filter (fun x => x.start.val = 0)

def inside (m : Fin c → ℕ) (x y : Cap c M) :=
  y.start ≤ x.start ∧ finish m x ≤ finish m y ∧ x.supp ⊂ y.supp

def before (m : Fin c → ℕ) (x y : Cap c M) :=
  finish m x ≤ y.start ∧ Disjoint x.supp y.supp

noncomputable def adj (m : Fin c → ℕ) (x y : Cap c M) : Bool := by
  classical
  exact decide (inside m x y ∨ inside m y x ∨ before m x y ∨ before m y x)

theorem mem_vertices {m : Fin c → ℕ} {W : Finset (Fin c)} {x : Cap c M} :
    x ∈ vertices m W ↔ fits m W x := by classical simp [vertices]

private theorem mem_first {m : Fin c → ℕ} {W : Finset (Fin c)} {x : Cap c M} :
    x ∈ first m W ↔ fits m W x ∧ x.start.val = 0 := by classical simp [first, mem_vertices]

theorem mass_mono (m : Fin c → ℕ) {S T : Finset (Fin c)} (sub : S ⊆ T) :
    mass m S ≤ mass m T := Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; omega)

theorem mass_diff (m : Fin c → ℕ) {S T : Finset (Fin c)} (sub : S ⊆ T) :
    mass m (T \ S) + mass m S = mass m T := Finset.sum_sdiff sub

theorem mass_strict {m : Fin c → ℕ} (pos : ∀ i, 0 < m i) {S T : Finset (Fin c)}
    (sub : S ⊂ T) : mass m S < mass m T := by
  obtain ⟨i,hi,hs⟩ := Finset.exists_of_ssubset sub
  have h : {i} ⊆ T \ S := Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hi,hs⟩)
  have le := mass_mono m h
  have eq := mass_diff m sub.le
  have := pos i
  change (∑ j ∈ ({i} : Finset (Fin c)), m j) ≤ mass m (T \ S) at le
  rw [Finset.sum_singleton] at le
  omega

private theorem first_cm (m : Fin c → ℕ) (W : Finset (Fin c)) (wn : W.Nonempty) :
    CMADMAux.CMdim (flag (first (M := M) m W) (adj m)) ((W.card : ℤ)-2) := by
  classical
  letI : DecidableEq (Finset (Fin c)) := (CMADMAux.enumOrder _).toDecidableEq
  let B := (CMADMAux.supportSelection W (W.card-1) (Nat.sub_le ..)).carrier
  have memB {S} : S ∈ B ↔ S.Nonempty ∧ S ⊂ W := by
    rw [CMADMAux.mem_supportSelection]
    have := Finset.card_pos.mpr wn
    constructor
    · rintro ⟨hn,sub,lt⟩
      exact ⟨hn,Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => by subst S; omega⟩⟩
    · rintro ⟨hn,sub⟩
      have := Finset.card_lt_card sub
      exact ⟨hn,sub.le,by omega⟩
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
  have dimB := CMADMAux.CMdim_supportSelection W (W.card-1) (Nat.sub_le ..) wn
  let f (s : Finset (Fin c)) : Cap c M := ⟨0,s⟩
  apply @flag_chart _ _ _ (CMADMAux.enumOrder _) _ _ B _ cmp f
  · intro x
    rw [mem_first]
    constructor
    · rintro ⟨⟨hn,sub,_⟩,z⟩
      refine ⟨_,memB.mpr ⟨hn,sub⟩,?_⟩
      apply Cap.ext
      · exact Fin.ext z.symm
      · rfl
    · rintro ⟨s,hs,rfl⟩
      obtain ⟨hn,sub⟩ := memB.mp hs
      exact ⟨⟨hn,sub,by simpa [f,finish] using mass_mono m sub.le⟩,rfl⟩
  · exact fun _ _ _ _ h => congrArg Cap.supp h
  · intro s hs t ht ne
    have iff (x y : Finset (Fin c)) (hne : x ≠ y) : inside m (f x) (f y) ↔ x ⊆ y := by
      constructor
      · exact fun h => h.2.2.le
      · intro inc
        exact ⟨le_rfl,by simpa [f,finish] using mass_mono m inc,Finset.ssubset_iff_subset_ne.mpr ⟨inc,hne⟩⟩
    have no (x y : Finset (Fin c)) : ¬before m (f x) (f y) := by simp [before,f,finish]
    simpa [adj,cmp,no,iff s t ne,iff t s ne.symm]
  · rw [eq]
    have := Finset.card_pos.mpr wn
    convert dimB using 1 <;> omega

def key (m : Fin c → ℕ) (x : Cap c M) := (finish m x)^2 + mass m x.supp

theorem key_lt {m : Fin c → ℕ} {x y : Cap c M}
    (f : finish m x < finish m y ∨ (finish m x ≤ finish m y ∧ mass m x.supp < mass m y.supp)) :
    key m x < key m y := by
  unfold key
  rcases f with lt | ⟨le,lt⟩
  · have b : mass m x.supp ≤ finish m x := by unfold finish; omega
    have h := Nat.mul_self_le_mul_self (show finish m x + 1 ≤ finish m y by omega)
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,pow_two] at *
    omega
  · have h := Nat.mul_self_le_mul_self le
    simp only [pow_two] at *
    omega

theorem inside_lt {m : Fin c → ℕ} (pos : ∀ i, 0 < m i) {x y : Cap c M} (h : inside m x y) :
    key m x < key m y := key_lt (Or.inr ⟨h.2.1,mass_strict pos h.2.2⟩)

theorem before_lt {m : Fin c → ℕ} {x y : Cap c M} (h : before m x y) :
    key m x < key m y := by
  apply key_lt (Or.inl ?_)
  have hh := h.1
  exact lt_of_le_of_lt hh (by unfold finish; omega)

theorem adj_symm (m : Fin c → ℕ) (x y : Cap c M) : adj m x y = adj m y x := by
  unfold adj
  congr 1
  apply propext
  tauto

theorem ties {m : Fin c → ℕ} (pos : ∀ i, 0 < m i) {x y : Cap c M} (eq : key m x = key m y) :
    adj m x y = false := by
  simp only [adj, decide_eq_false_iff_not]
  rintro (h | h | h | h)
  · have := inside_lt pos h; omega
  · have := inside_lt pos h; omega
  · have := before_lt h; omega
  · have := before_lt h; omega

def outer (m : Fin c → ℕ) (x v : Cap c M) :=
  before m x v ∨ (x.start.val = 0 ∧ inside m v x)

private theorem earlier_neighbors {m : Fin c → ℕ} (pos : ∀ i, 0 < m i) {W : Finset (Fin c)}
    {v x : Cap c M} (vn : v.start.val ≠ 0) :
    x ∈ neighbors (first m W ∪ (vertices m W).filter (fun y => key m y < key m v)) (adj m) v ↔
      fits m W x ∧ (inside m x v ∨ outer m x v) := by
  classical
  simp only [neighbors, Finset.mem_filter, Finset.mem_union, mem_first, mem_vertices]
  rw [adj_symm m v x]
  simp only [and_self,adj,decide_eq_true_eq]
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
    obtain ⟨valid,when⟩ : fits m W x ∧ (x.start.val = 0 ∨ key m x < key m v) := by tauto
    exact ⟨valid,by rcases adjacent with h | h | h | h <;> first | tauto | grind⟩
  · rintro ⟨valid,h | h | ⟨zero,h⟩⟩
    · exact ⟨Or.inr ⟨valid,lt₁ h⟩,fun eq => (lt₁ h).ne (congrArg _ eq),Or.inl h⟩
    · exact ⟨Or.inr ⟨valid,lt₃ h⟩,fun eq => (lt₃ h).ne (congrArg _ eq),Or.inr (Or.inr (Or.inl h))⟩
    · exact ⟨Or.inl ⟨valid,zero⟩,fun eq => vn (eq ▸ zero),Or.inr (Or.inl h)⟩

theorem inside_outer_cross {m : Fin c → ℕ} {x y v : Cap c M}
    (hx : inside m x v) (hy : outer m y v) : adj m x y = true ∧ adj m y x = true := by
  classical
  rw [adj_symm m y x, and_self]
  apply decide_eq_true
  rcases hy with beforeY | ⟨_,insideY⟩
  · exact Or.inr (Or.inr (Or.inr ⟨beforeY.1.trans hx.1, beforeY.2.mono_right hx.2.2.le⟩))
  · exact Or.inl ⟨insideY.1.trans hx.1,hx.2.1.trans insideY.2.1,hx.2.2.trans insideY.2.2⟩

def put (M t : ℕ) : Fin (M+1) := ⟨min t M,by omega⟩
theorem put_val {t M : ℕ} (h : t ≤ M) : (put M t).val = t := Nat.min_eq_left h

def translate (a : ℕ) (x : Cap c M) : Cap c M := ⟨put M (a + x.start.val),x.supp⟩

private theorem inside_chart {m : Fin c → ℕ} {W : Finset (Fin c)} {v : Cap c M}
    (vm : fits m W v) (bound : mass m W + 1 ≤ M) {d : ℤ}
    (ih : CMADMAux.CMdim (flag (vertices (M := M) m v.supp) (adj m)) d) :
    CMADMAux.CMdim (flag ((vertices m W).filter (fun x => decide (inside m x v))) (adj m)) d := by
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
    simp only [Finset.mem_filter, mem_vertices, decide_eq_true_eq]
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
      exact ⟨⟨yv.1,yv.2.1.trans vm.2.1,le.trans vm.2.2⟩,by change v.start.val ≤ _; omega,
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
    simp only [adj,decide_eq_true_eq, inside_iff x y h₁ h₂,inside_iff y x h₂ h₁,
      before_iff x y h₁ h₂,before_iff y x h₂ h₁]

private noncomputable def cutoff (m : Fin c → ℕ) (W : Finset (Fin c)) (t : ℕ) :
    Finset (Cap c M) := by
  classical
  exact (vertices m W).filter (fun x => x.start.val = 0 ∨ finish m x ≤ t)

private theorem mem_cutoff {m : Fin c → ℕ} {W : Finset (Fin c)} {x : Cap c M} {t : ℕ} :
    x ∈ cutoff m W t ↔ fits m W x ∧ (x.start.val = 0 ∨ finish m x ≤ t) := by
  classical simp [cutoff,mem_vertices]

private theorem cutoff_initial (m : Fin c → ℕ) (W : Finset (Fin c)) (t : ℕ) :
    Initial (first (M := M) m W) (vertices m W) (key m) (cutoff m W t) := by
  classical
  refine ⟨fun x hx => mem_cutoff.mpr ⟨(mem_first.mp hx).1,Or.inl (mem_first.mp hx).2⟩,
    fun x hx => Finset.mem_union_right _ (mem_vertices.mpr (mem_cutoff.mp hx).1),?_⟩
  intro x hx xb y hy lt
  obtain ⟨valid, z | endX⟩ := mem_cutoff.mp hx
  · exact (xb (mem_first.mpr ⟨valid,z⟩)).elim
  · refine mem_cutoff.mpr ⟨mem_vertices.mp hy,Or.inr ?_⟩
    by_contra! bad
    exact lt.asymm (key_lt (Or.inl (by omega)))

def inflate (m : Fin c → ℕ) (v x : Cap c M) : Cap c M :=
  ⟨x.start,if finish m x ≤ v.start.val then x.supp else x.supp ∪ v.supp⟩

theorem inflate_early {m : Fin c → ℕ} {v x : Cap c M} (le : finish m x ≤ v.start.val) :
    inflate m v x = x := by cases x; simp_all [inflate]

theorem inflate_late {m : Fin c → ℕ} {v x : Cap c M} (lt : v.start.val < finish m x)
    (dis : Disjoint x.supp v.supp) :
    (inflate m v x).supp = x.supp ∪ v.supp ∧ finish m (inflate m v x) = finish m x + mass m v.supp := by
  have neg : ¬finish m x ≤ v.start.val := not_le.mpr lt
  have su : (inflate m v x).supp = x.supp ∪ v.supp := if_neg neg
  refine ⟨su,?_⟩
  unfold finish
  rw [su, show mass m (x.supp ∪ v.supp) = mass m x.supp + mass m v.supp from Finset.sum_union dis]
  change x.start.val + _ + 1 = _
  omega

theorem rem_sub {U W S : Finset (Fin c)} (h : S ⊆ W \ U) : S ⊆ W ∧ Disjoint S U :=
  ⟨fun _ hi => (Finset.mem_sdiff.mp (h hi)).1,Finset.disjoint_left.mpr (fun i hi => (Finset.mem_sdiff.mp (h hi)).2)⟩

private theorem rem_union {U W S : Finset (Fin c)} (uw : U ⊆ W) (ss : S ⊂ W \ U) : S ∪ U ⊂ W := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.union_subset (rem_sub ss.le).1 uw,?_⟩
  obtain ⟨i,hin,notin⟩ := Finset.exists_of_ssubset ss
  intro eq
  have hi : i ∈ S ∪ U := eq.symm ▸ (Finset.mem_sdiff.mp hin).1
  exact (Finset.mem_union.mp hi).elim notin (Finset.mem_sdiff.mp hin).2

theorem sub_remove {S T U : Finset (Fin c)} (su : Disjoint S U) :
    S ⊆ T ∪ U ↔ S ⊆ T := by
  exact ⟨fun h i hi => (Finset.mem_union.mp (h hi)).resolve_right (Finset.disjoint_left.mp su hi),
    fun h => h.trans (Finset.subset_union_left ..)⟩

theorem union_strict {S T U : Finset (Fin c)} (su : Disjoint S U) (tu : Disjoint T U) :
    S ∪ U ⊂ T ∪ U ↔ S ⊂ T := by
  simp only [lt_iff_le_not_ge, Finset.le_eq_subset, Finset.union_subset_iff,
    Finset.subset_union_right, and_true, sub_remove su, sub_remove tu]

theorem extend_strict {S T U : Finset (Fin c)} (su : Disjoint S U) (hn : U.Nonempty) :
    S ⊂ T ∪ U ↔ S ⊆ T := by
  rw [lt_iff_le_not_ge]
  have no : ¬ T ∪ U ⊆ S := by
    obtain ⟨i,hi⟩ := hn
    exact fun h => Finset.disjoint_left.mp su (h (Finset.mem_union_right _ hi)) hi
  simp only [Finset.le_eq_subset,sub_remove su,no,not_false_eq_true,and_true]

private theorem inflate_edge {m : Fin c → ℕ} {v x y : Cap c M} {W : Finset (Fin c)}
    (vn : v.supp.Nonempty) (hx : x ∈ cutoff m (W \ v.supp) v.start.val)
    (hy : y ∈ cutoff m (W \ v.supp) v.start.val) :
    adj m (inflate m v x) (inflate m v y) = adj m x y := by
  classical
  obtain ⟨xv,stageX⟩ := mem_cutoff.mp hx
  obtain ⟨yv,stageY⟩ := mem_cutoff.mp hy
  have dx := (rem_sub xv.2.1.le).2
  have dy := (rem_sub yv.2.1.le).2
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
    simp only [adj,inside,before,starts,Fin.le_def,fin,cmp]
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
    simp [adj,inside,before,start,Fin.le_def,sx,sy,fx,fy,zx,zy,union_strict dx dy,union_strict dy dx,
      Nat.ne_of_gt fx0,Nat.ne_of_gt fy0]

private theorem outer_chart {m : Fin c → ℕ} {W : Finset (Fin c)} {v : Cap c M} (vm : fits m W v)
    (vn : v.start.val ≠ 0) {d : ℤ}
    (ih : CMADMAux.CMdim (flag (cutoff (M := M) m (W \ v.supp) v.start.val) (adj m)) d) :
    CMADMAux.CMdim (flag ((vertices m W).filter (fun x => decide (outer m x v))) (adj m)) d := by
  classical
  have md := mass_diff m vm.2.1.le
  have bound : v.start.val ≤ mass m (W \ v.supp) := by have := vm.2.2; unfold finish at this; omega
  have erase (z : Cap c M) (hz : z ∈ cutoff m (W \ v.supp) v.start.val) :
      (inflate m v z).supp \ v.supp = z.supp := by
    have ds := (rem_sub (mem_cutoff.mp hz).1.2.1.le).2
    by_cases le : finish m z ≤ v.start.val
    · rw [inflate_early le,Finset.sdiff_eq_self_iff_disjoint.mpr ds]
    · rw [(inflate_late (lt_of_not_ge le) ds).1]
      ext i
      simp only [Finset.mem_sdiff,Finset.mem_union]
      have : i ∈ z.supp → i ∉ v.supp := fun h => Finset.disjoint_left.mp ds h
      tauto
  apply flag_chart (inflate m v) _ _ _ ih
  · intro x
    simp only [Finset.mem_filter,mem_vertices,decide_eq_true_eq]
    constructor
    · rintro ⟨xv,left | ⟨zero,container⟩⟩
      · have sub : x.supp ⊆ W \ v.supp := fun i hi =>
          Finset.mem_sdiff.mpr ⟨xv.2.1.le hi, Finset.disjoint_left.mp left.2 hi⟩
        have proper : x.supp ≠ W \ v.supp := by
          intro eq
          have le := left.1
          unfold finish at le
          rw [eq] at le
          omega
        exact ⟨x,mem_cutoff.mpr ⟨⟨xv.1,Finset.ssubset_iff_subset_ne.mpr ⟨sub,proper⟩,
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
          ⟨xv.2.1.le (Finset.mem_sdiff.mp hi).1,(Finset.mem_sdiff.mp hi).2⟩
        have proper : z.supp ≠ W \ v.supp := by
          intro eq
          rw [eq,Finset.sdiff_union_of_subset vm.2.1.le] at uz
          exact xv.2.1.ne uz.symm
        have zn : z.supp.Nonempty := Finset.sdiff_nonempty.mpr (not_le_of_gt container.2.2)
        have fit : fits m (W \ v.supp) z := ⟨zn,Finset.ssubset_iff_subset_ne.mpr ⟨sub,proper⟩,
          by have := xv.2.2; omega⟩
        exact ⟨z,mem_cutoff.mpr ⟨fit,Or.inl zero⟩,Cap.ext rfl
          ((inflate_late late (rem_sub sub).2).1.trans uz)⟩
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨zv,st⟩ := mem_cutoff.mp hz
      have ⟨sub,ds⟩ := rem_sub zv.2.1.le
      by_cases le : finish m z ≤ v.start.val
      · rw [inflate_early le]
        exact ⟨⟨zv.1,zv.2.1.trans_le (Finset.sdiff_subset ..),by have := vm.2.2; unfold finish at this; omega⟩,
          Or.inl ⟨le,ds⟩⟩
      · obtain ⟨su,fin⟩ := inflate_late (lt_of_not_ge le) ds
        have sup : v.supp ⊂ (inflate m v z).supp := by
          rw [su]
          apply Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right,?_⟩
          obtain ⟨i,hi⟩ := zv.1
          exact fun eq => Finset.disjoint_left.mp ds hi (eq ▸ Finset.mem_union_left v.supp hi)
        refine ⟨⟨vm.1.mono sup.le, su ▸ rem_union vm.2.1.le zv.2.1,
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
  · exact fun x hx y hy _ => by rw [inflate_edge vm.1 hx hy]

theorem stages_cm (m : Fin c → ℕ) (pos : ∀ i, 0 < m i) (W : Finset (Fin c))
    (wn : W.Nonempty) (bound : mass m W + 1 ≤ M) (S : Finset (Cap c M))
    (init : Initial (first m W) (vertices m W) (key m) S) :
    CMADMAux.CMdim (flag S (adj m)) ((W.card : ℤ)-2) := by
  classical
  apply stage_induction (first_cm m W wn) (fun _ _ _ _ _ eq => ties pos eq) _ S init
  intro v hv nonbase
  have vm := mem_vertices.mp hv
  have vn : v.start.val ≠ 0 := fun z => nonbase (mem_first.mpr ⟨vm,z⟩)
  let L := (vertices m W).filter (fun x => decide (inside m x v))
  let R := (vertices m W).filter (fun x => decide (outer m x v))
  have eq : neighbors (first m W ∪ (vertices m W).filter (fun y => key m y < key m v)) (adj m) v
      = L ∪ R := by
    ext x
    rw [earlier_neighbors pos vn]
    simp only [L,R,Finset.mem_union,Finset.mem_filter,mem_vertices,decide_eq_true_eq]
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
  have rnon : (W \ v.supp).Nonempty := Finset.sdiff_nonempty.mpr (not_le_of_gt vm.2.1)
  have md := mass_diff m vm.2.1.le
  have small := stages_cm m pos v.supp vm.1 (by omega) (vertices (M := M) m v.supp)
    (by refine ⟨fun _ hx => mem_vertices.mpr (mem_first.mp hx).1,Finset.subset_union_right,?_⟩
        exact fun _ _ _ _ hy _ => hy)
  have rest := stages_cm m pos (W \ v.supp) rnon (by omega) (cutoff m (W \ v.supp) v.start.val)
    (cutoff_initial ..)
  have split := flag_split dis cross (inside_chart vm bound small) (outer_chart vm vn rest)
  have cd := Finset.card_sdiff_add_card_eq_card vm.2.1.le
  rw [eq]
  convert split using 1 <;> omega
termination_by W.card
decreasing_by
  all_goals first | exact Finset.card_lt_card vm.2.1 | have := Finset.card_sdiff_add_card_eq_card vm.2.1.le
  all_goals have := Finset.card_pos.mpr vm.1
  all_goals omega

theorem full_cm (m : Fin c → ℕ) (pos : ∀ i, 0 < m i) (W : Finset (Fin c)) (wn : W.Nonempty)
    (bound : mass m W + 1 ≤ M) :
    CMADMAux.CMdim (flag (vertices (M := M) m W) (adj m)) ((W.card : ℤ)-2) :=
  stages_cm m pos W wn bound _ ⟨fun _ hx => mem_vertices.mpr (mem_first.mp hx).1,
    Finset.subset_union_right,fun _ _ _ _ hy _ => hy⟩

end Inner

namespace Deletion

abbrev support (I : Item c) := Finset.univ.filter (fun i => I i ≠ none)

/-- Reindex the surviving PE cycles, preserving their lengths. -/
structure Row (e : List ℕ) (I : Item e.length) where
  rest : List ℕ
  idx : Fin rest.length ≃ {i : Fin e.length // I i = none}
  length_eq : ∀ j, rest.get j = e.get (idx j).val

noncomputable def row (e : List ℕ) (I : Item e.length) : Row e I := by
  classical
  let R := {i : Fin e.length // I i = none}
  let iso := (Fintype.equivFin R).symm
  let w (j : Fin (Fintype.card R)) := e.get (iso j).val
  let rest := List.ofFn w
  have size : rest.length = Fintype.card R := List.length_ofFn
  let idx := (finCongr size).trans iso
  exact ⟨rest,idx,fun j => by simp [rest,idx,w,List.get_eq_getElem,finCongr]; rfl⟩

variable {I : Item e.length}

theorem preserves (D : Row e I) (row : L40VVQ.IsVVRow p n e) : L40VVQ.IsVVRow p n D.rest := by
  obtain ⟨po,no,ev,rest⟩ := row
  refine ⟨po,no,?_,rest⟩
  intro u hu
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hu
  rw [D.length_eq]
  exact ev _ (List.get_mem ..)

theorem card_rest (D : Row e I) : D.rest.length + (support I).card = e.length := by
  classical
  have s : D.rest.length = (Finset.univ.filter (fun i => I i = none)).card := by
    simpa only [Fintype.card_fin, Fintype.card_subtype] using Fintype.card_congr D.idx
  rw [s, ← Finset.card_union_of_disjoint]
  · have all : Finset.univ.filter (fun i => I i = none) ∪ support I = Finset.univ := by
      ext i; simp [support, Classical.em]
    rw [all,Finset.card_univ,Fintype.card_fin]
  · exact Finset.disjoint_left.mpr (fun _ h k => (Finset.mem_filter.mp k).2 (Finset.mem_filter.mp h).2)

def keep (D : Row e I) {A : Type} (s : Fin e.length → A) := fun j => s (D.idx j).val

noncomputable def fill (D : Row e I) {A : Type} (s : Fin D.rest.length → A) (mark : Fin e.length → A) :
    Fin e.length → A := fun i => if h : I i = none then s (D.idx.symm ⟨i,h⟩) else mark i

private theorem fill_keep (D : Row e I) {A : Type} (s : Fin D.rest.length → A) (mark : Fin e.length → A)
    (j : Fin D.rest.length) : fill D s mark (D.idx j).val = s j := by
  simp only [fill, (D.idx j).property, dif_pos, Subtype.coe_eta, Equiv.symm_apply_apply]

private theorem fill_mark (D : Row e I) {A : Type} (s : Fin D.rest.length → A) (mark : Fin e.length → A)
    {i : Fin e.length} (hi : I i ≠ none) : fill D s mark i = mark i := dif_neg hi

theorem forall_split (D : Row e I) (P : Fin e.length → Prop) :
    (∀ i, P i) ↔ (∀ j, P (D.idx j).val) ∧ (∀ i, I i ≠ none → P i) := by
  refine ⟨fun h => ⟨fun _ => h _,fun _ _ => h _⟩,fun ⟨hr,hm⟩ i => ?_⟩
  by_cases hi : I i = none
  · simpa using hr (D.idx.symm ⟨i,hi⟩)
  · exact hm i hi

theorem sum_keep (D : Row e I) (f : Fin e.length → ℕ) :
    ∑ j, f (D.idx j).val = ∑ i ∈ Finset.univ.filter (fun i => I i = none), f i := by
  classical
  rw [Fintype.sum_equiv D.idx _ (fun j => f j.val) (fun _ => rfl)]
  symm
  apply Finset.sum_subtype
  intro i
  exact Finset.mem_filter.trans (by simp)

private theorem sum_fill (D : Row e I) {A : Type} (s : Fin D.rest.length → Option A)
    (mark : Fin e.length → Option A) :
    (∑ i, if (fill D s mark i).isSome then e.get i else 0) =
      (∑ j, if (s j).isSome then D.rest.get j else 0) +
      ∑ i ∈ support I, if (mark i).isSome then e.get i else 0 := by
  classical
  let f (i : Fin e.length) := if (fill D s mark i).isSome then e.get i else 0
  have eq := Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i => I i = none) f
  change ∑ i, f i = _
  rw [← eq, ← sum_keep D]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by simp only [f,fill_keep,D.length_eq]
  · exact Finset.sum_congr rfl fun i hi => by
      simp only [f,fill_mark D s mark (Finset.mem_filter.mp hi).2]

theorem capU_support (I : Item e.length) : L40VVQ.capU e I = ∑ i ∈ support I, e.get i := by
  simp [L40VVQ.capU, support, Finset.sum_filter, Option.isSome_iff_ne_none]

theorem total (D : Row e I) : e.sum = D.rest.sum + L40VVQ.capU e I := by
  classical
  let s : Lab D.rest.length := fun _ => some false
  let mark : Lab e.length := fun _ => some false
  have ht : Total (fill D s mark) := by
    rw [Total,forall_split D]
    exact ⟨fun j => by simp [fill_keep,s],fun i hi => by simp [fill_mark D s mark hi,mark]⟩
  have hh := sum_fill D s mark
  change lsize e _ = lsize D.rest _ + _ at hh
  rw [total_size _ _ ht,total_size _ _ (show Total s from fun _ => rfl)] at hh
  simpa [mark,capU_support] using hh

def marked {A : Type} (on : Prop) [Decidable on] (f : Fin e.length → Option A) :=
  fun i => if on then f i else none

theorem fill_weight (D : Row e I) {A : Type} (s : Fin D.rest.length → Option A)
    (f : Fin e.length → Option A) (active : ∀ i, I i ≠ none → (f i).isSome = true)
    (q : Prop) [Decidable q] :
    (∑ i, if (fill D s (marked q f) i).isSome then e.get i else 0) =
      (∑ j, if (s j).isSome then D.rest.get j else 0) + (if q then L40VVQ.capU e I else 0) := by
  classical
  rw [sum_fill]
  congr 1
  by_cases on : q
  · rw [if_pos on, capU_support]
    exact Finset.sum_congr rfl fun i hi => by
      simp [marked,on,active i (Finset.mem_filter.mp hi).2]
  · simp [marked,on]

end Deletion

abbrev Extends (I J : Item c) := ∀ i, I i = none ∨ I i = J i
abbrev Separate (I J : Item c) := ∀ i, I i = none ∨ J i = none

private theorem sep_symm {I J : Item c} : Separate I J ↔ Separate J I :=
  ⟨fun h i => (h i).symm,fun h i => (h i).symm⟩

theorem extends_trans {I J L : Item c} (a : Extends I J) (b : Extends J L) : Extends I L := by
  intro i
  rcases a i with z | eq
  · exact Or.inl z
  · simpa only [eq] using b i

theorem extends_anti {I J : Item c} (a : Extends I J) (b : Extends J I) : I = J := by
  funext i
  rcases a i with z | eq
  · rcases b i with w | w <;> simp_all
  · exact eq

theorem cap_positive (h : RowFacts p n e) (I : Item e.length) :
    (∃ i, I i ≠ none) ↔ 2 ≤ L40VVQ.capU e I := by
  have z : lsize e (ori I) = 0 ↔ ∀ i, I i = none := by rw [size_zero e h.pe]; simp [ori]
  rw [← not_forall, ← z, weight]
  have := h.wev (ori I)
  omega

private theorem cap_fit (h : RowFacts p n e) (a : Fin (rk p n e+1)) (I : Item e.length) :
    L40VVQ.isVx p n e (.C a I) = true ↔
    a.val % 2 = 0 ∧ L40VVQ.beta e a.val I ≤ rk p n e ∧ ∃ i, I i ≠ none := by
  rw [cap_positive h]
  have wa := h.wev (ori I)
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

def cin (e : List ℕ) (l : ℕ) (I : Item e.length) (t : ℕ) (J : Item e.length) :=
  t ≤ l ∧ L40VVQ.beta e l I ≤ L40VVQ.beta e t J ∧ Extends I J ∧ I ≠ J

def cleft (e : List ℕ) (l : ℕ) (I : Item e.length) (t : ℕ) (J : Item e.length) :=
  L40VVQ.beta e l I ≤ t ∧ Separate I J

theorem capcap_iff (h : RowFacts p n e) (l : ℕ) (I : Item e.length) (t : ℕ) (J : Item e.length) :
    L40VVQ.capcap e l I t J = true ↔
    cin e l I t J ∨ cin e t J l I ∨ cleft e l I t J ∨ cleft e t J l I := by
  have convertNest (a b : ℕ) (A B : Item e.length) (la : b ≤ a) (hi : L40VVQ.beta e a A ≤ L40VVQ.beta e b B)
      (ij : Extends A B) : (¬(a = b ∧ L40VVQ.beta e a A = L40VVQ.beta e b B)) ↔ A ≠ B := by
    have ⟨_,eq⟩ := cap_inc_size h A B (decide_eq_true ij)
    unfold L40VVQ.beta at *
    constructor
    · rintro ne rfl; exact ne ⟨by omega,by omega⟩
    · rintro ne ⟨eqs,eqw⟩; exact ne (eq (by omega))
  have far (a b : ℕ) (A B : Item e.length) (lt : L40VVQ.beta e a A ≤ b) : a ≠ b := by
    unfold L40VVQ.beta at lt; omega
  simp only [L40VVQ.capcap,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_false_imp,
    decide_eq_true_eq,decide_eq_false_iff_not,L40VVQ.inclI,L40VVQ.disjI]
  constructor
  · rintro ⟨neq,((⟨⟨lo,hi⟩,ij⟩ | ⟨⟨lo,hi⟩,ji⟩) | ⟨(left | right),apart⟩)⟩
    · exact Or.inl ⟨lo,hi,ij,(convertNest _ _ _ _ lo hi ij).mp (fun ⟨a,b⟩ => neq a b)⟩
    · exact Or.inr (Or.inl ⟨lo,hi,ji,(convertNest _ _ _ _ lo hi ji).mp (fun ⟨a,b⟩ => neq a.symm b.symm)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨left,apart⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨right,sep_symm.mp apart⟩))
  · rintro (⟨lo,hi,ij,ne⟩ | ⟨lo,hi,ji,ne⟩ | ⟨left,apart⟩ | ⟨right,apart⟩)
    · exact ⟨fun a b => (convertNest _ _ _ _ lo hi ij).mpr ne ⟨a,b⟩,Or.inl (Or.inl ⟨⟨lo,hi⟩,ij⟩)⟩
    · exact ⟨fun a b => (convertNest _ _ _ _ lo hi ji).mpr ne ⟨a.symm,b.symm⟩,Or.inl (Or.inr ⟨⟨lo,hi⟩,ji⟩)⟩
    · exact ⟨fun a _ => far l t I J left a,Or.inr ⟨Or.inl left,apart⟩⟩
    · exact ⟨fun a _ => far t l J I right a.symm,Or.inr ⟨Or.inr right,sep_symm.mp apart⟩⟩

def sortKey (e : List ℕ) (l : ℕ) (I : Item e.length) := (L40VVQ.beta e l I)^2 + L40VVQ.capU e I

theorem order_cap {l t : ℕ} {I J : Item e.length}
    (a : L40VVQ.beta e l I < L40VVQ.beta e t J ∨
      (L40VVQ.beta e l I ≤ L40VVQ.beta e t J ∧ L40VVQ.capU e I < L40VVQ.capU e J)) :
    sortKey e l I < sortKey e t J := by
  unfold sortKey
  rcases a with lt | ⟨le,lt⟩
  · have b : L40VVQ.capU e I ≤ L40VVQ.beta e l I := by unfold L40VVQ.beta; omega
    have hh := Nat.mul_self_le_mul_self (show L40VVQ.beta e l I + 1 ≤ L40VVQ.beta e t J by omega)
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,pow_two] at *
    omega
  · have hh := Nat.mul_self_le_mul_self le
    simp only [pow_two] at *
    omega

theorem cin_order (h : RowFacts p n e) {l t : ℕ} {I J : Item e.length} (s : cin e l I t J) :
    sortKey e l I < sortKey e t J := by
  obtain ⟨_,hi,ext,ne⟩ := s
  obtain ⟨le,eq⟩ := cap_inc_size h I J (decide_eq_true ext)
  exact order_cap (Or.inr ⟨hi,lt_of_le_of_ne le (fun he => ne (eq he))⟩)

theorem cleft_order {l t : ℕ} {I J : Item e.length} (s : cleft e l I t J) :
    sortKey e l I < sortKey e t J := order_cap (Or.inl (lt_of_le_of_lt s.1 (by unfold L40VVQ.beta; omega)))

def keyV (p n e : List ℕ) : V p n e → ℕ
  | .N _ => 0
  | .C l I => sortKey e l.val I

noncomputable def laterVerts (p n e : List ℕ) : Finset (V p n e) := by
  classical exact (L40VVQ.qverts p n e).filter (fun x => ¬atBase x)

private def atCut (t : ℕ) : V p n e → Prop
  | .N _ => True
  | .C l I => l.val = 0 ∨ L40VVQ.beta e l.val I ≤ t

noncomputable def cutoffV (p n e : List ℕ) (t : ℕ) : Finset (V p n e) := by
  classical exact (L40VVQ.qverts p n e).filter (atCut t)

theorem memBaseV {x : V p n e} : x ∈ baseVerts p n e ↔ BaseValid p n e x := by
  classical simp [baseVerts,L40VVQ.qverts,BaseValid]

theorem memLater {x : V p n e} : x ∈ laterVerts p n e ↔ L40VVQ.isVx p n e x = true ∧ ¬atBase x := by
  classical simp [laterVerts,L40VVQ.qverts]

theorem memCut {x : V p n e} {t : ℕ} :
    x ∈ cutoffV p n e t ↔ L40VVQ.isVx p n e x = true ∧ atCut t x := by
  classical simp [cutoffV,L40VVQ.qverts]

theorem all_init :
    Initial (baseVerts p n e) (laterVerts p n e) (keyV p n e) (L40VVQ.qverts p n e) := by
  classical
  letI : DecidableEq (V p n e) := (inferInstance : LinearOrder (V p n e)).toDecidableEq
  refine ⟨Finset.filter_subset ..,fun x hx => ?_,fun _ _ _ _ hy _ => (Finset.mem_filter.mp hy).1⟩
  by_cases b : atBase x
  · apply Finset.mem_union.mpr
    exact Or.inl (Finset.mem_filter.mpr ⟨hx,b⟩)
  · apply Finset.mem_union.mpr
    exact Or.inr (Finset.mem_filter.mpr ⟨hx,b⟩)

theorem cut_init (t : ℕ) :
    Initial (baseVerts p n e) (laterVerts p n e) (keyV p n e) (cutoffV p n e t) := by
  classical
  refine ⟨?_,(Finset.filter_subset ..).trans all_init.2.1,?_⟩
  · intro x hx
    have hh := memBaseV.mp hx
    exact memCut.mpr ⟨hh.1,by cases x with
                              | N => trivial
                              | C l I => exact Or.inl hh.2⟩
  · intro x hx xb y hy lt
    obtain ⟨vv,cut⟩ := memCut.mp hx
    have out := fun h => xb (memBaseV.mpr ⟨vv,h⟩)
    obtain ⟨vy,ny⟩ := memLater.mp hy
    apply memCut.mpr ⟨vy,?_⟩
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

def insideV (l : ℕ) (I : Item e.length) : V p n e → Prop
  | .N _ => False
  | .C t J => cin e t.val J l I

def outerV (l : ℕ) (I : Item e.length) : V p n e → Prop
  | .N x => L40VVQ.capN p n e l I x = true
  | .C t J => cleft e t.val J l I ∨ (t.val = 0 ∧ cin e l I t.val J)

noncomputable def selectV (p n e : List ℕ) (P : V p n e → Prop) : Finset (V p n e) := by
  classical exact (L40VVQ.qverts p n e).filter P

theorem memSelect {P : V p n e → Prop} {x : V p n e} : x ∈ selectV p n e P ↔
    L40VVQ.isVx p n e x = true ∧ P x := by classical simp [selectV,L40VVQ.qverts]

private theorem qadj_symm (h : RowFacts p n e) (v w : V p n e) :
    L40VVQ.qadj p n e v w = L40VVQ.qadj p n e w v := by
  cases v <;> cases w
  · exact Bool.or_comm ..
  · rfl
  · rfl
  · apply Bool.eq_iff_iff.mpr
    simp only [L40VVQ.qadj,capcap_iff h]
    tauto

section
attribute [local instance 2000] LinearOrder.toDecidableEq

private theorem neighbor_parts (h : RowFacts p n e) (l : Fin (rk p n e+1)) (I : Item e.length)
    (ln : l.val ≠ 0) :
    neighbors (baseVerts p n e ∪ (laterVerts p n e).filter (fun x => keyV p n e x < sortKey e l.val I))
      (L40VVQ.qadj p n e) (.C l I) =
      selectV p n e (insideV l.val I) ∪ selectV p n e (outerV l.val I) := by
  classical
  ext x
  simp only [neighbors,Finset.mem_filter,Finset.mem_union,memBaseV,memLater,memSelect,BaseValid]
  rw [qadj_symm h (.C l I) x]
  simp only [and_self]
  cases x with
  | N x => simp [insideV,outerV,L40VVQ.qadj,atBase]
  | C t J =>
    simp only [L40VVQ.qadj,capcap_iff h,atBase,insideV,outerV,keyV]
    have e₁ := @cin_order _ _ _ h t.val l.val J I
    have e₂ := @cin_order _ _ _ h l.val t.val I J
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

private theorem tied_false (h : RowFacts p n e) {x y : V p n e} (hx : x ∈ laterVerts p n e)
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
      obtain a := (capcap_iff h ..).mp adj
      change sortKey e l.val I = sortKey e t.val J at eq
      rcases a with a | a | a | a
      · exact (cin_order h a).ne eq
      · exact (cin_order h a).ne eq.symm
      · exact (cleft_order a).ne eq
      · exact (cleft_order a).ne eq.symm

theorem drop_label {J I : Item c} (ij : Extends J I) {σ : Lab c} :
    (L40VVQ.avoids I σ = true → L40VVQ.avoids J σ = true) ∧
    (L40VVQ.orientIn I σ = true → L40VVQ.orientIn J σ = true) ∧
    (L40VVQ.halfIn I σ = true → L40VVQ.halfIn J σ = true) := by
  simp only [L40VVQ.avoids,L40VVQ.orientIn,L40VVQ.halfIn,decide_eq_true_eq]
  refine ⟨?_,?_,?_⟩ <;> intro ha i <;> rcases ij i with hi | hi
  all_goals first | exact Or.inl hi | simpa only [hi] using ha i

theorem drop_capN {l t : ℕ} {I J : Item e.length} (inJ : cin e t J l I)
    (x : MVx p.length n.length e.length) (hx : L40VVQ.capN p n e l I x = true) :
    L40VVQ.capN p n e t J x = true := by
  obtain ⟨lo,hi,ij,ne⟩ := inJ
  cases x with
  | F s u =>
    have ⟨da,do',_⟩ := drop_label (σ := u) ij
    simp only [L40VVQ.capN,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hx ⊢
    rcases hx with ⟨p,h⟩ | ⟨p,h⟩
    · exact Or.inl ⟨p.trans lo,da h⟩
    · exact Or.inr ⟨hi.trans p,do' h⟩
  | T s u =>
    have ⟨da,_,dh⟩ := drop_label (σ := u) ij
    simp only [L40VVQ.capN,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hx ⊢
    rcases hx with ⟨p,h⟩ | ⟨p,h⟩
    · exact Or.inl ⟨hi.trans p,da h⟩
    · exact Or.inr ⟨p.trans lo,dh h⟩
  | D s u b z =>
    have do' := (drop_label (σ := u) ij).2.1
    have dh := (drop_label (σ := z) ij).2.2
    simp only [L40VVQ.capN,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hx ⊢
    rcases hx with ⟨p,h⟩ | ⟨p,h⟩
    · exact Or.inl ⟨hi.trans p,do' h⟩
    · exact Or.inr ⟨p.trans lo,dh h⟩

private theorem parts_cross (h : RowFacts p n e) (l : ℕ) (I : Item e.length) {x y : V p n e}
    (hx : insideV l I x) (hy : outerV l I y) :
    L40VVQ.qadj p n e x y = true ∧ L40VVQ.qadj p n e y x = true := by
  rw [qadj_symm h y x,and_self]
  cases x with
  | N x => exact hx.elim
  | C t J =>
    cases y with
    | N y => exact drop_capN hx y hy
    | C k K =>
      apply (capcap_iff h ..).mpr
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

private theorem parts_disjoint (h : RowFacts p n e) (l : ℕ) (I : Item e.length) :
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
    · exact (cin_order h inX).asymm (cin_order h inv)

def portion (I : Item c) (S : Finset (Fin c)) : Item c := fun i => if i ∈ S then I i else none

theorem mem_support {I : Item c} {i : Fin c} : i ∈ Deletion.support I ↔ I i ≠ none := by
  simp [Deletion.support]

theorem support_portion (I : Item c) (S : Finset (Fin c)) (sub : S ⊆ Deletion.support I) :
    Deletion.support (portion I S) = S := by
  ext i
  rw [mem_support]
  by_cases hi : i ∈ S <;> simp [portion,hi,fun h => mem_support.mp (sub h)]

theorem portion_all (I : Item c) : portion I (Deletion.support I) = I := by
  funext i
  by_cases hi : I i = none <;> simp [portion, mem_support, hi]

theorem portion_extends (I : Item c) {S T : Finset (Fin c)}
    (ss : S ⊆ Deletion.support I) :
    Extends (portion I S) (portion I T) ↔ S ⊆ T := by
  constructor
  · intro ext i hi
    have nz := mem_support.mp (ss hi)
    by_contra ht
    simpa [portion,hi,ht,nz] using ext i
  · intro sub i
    by_cases hi : i ∈ S <;> simp [portion,hi,fun h => sub h]

theorem portion_sep (I : Item c) {S T : Finset (Fin c)} (ss : S ⊆ Deletion.support I) :
    Separate (portion I S) (portion I T) ↔ Disjoint S T := by
  rw [Finset.disjoint_left]
  constructor
  · intro sep i hi ht
    have nz := mem_support.mp (ss hi)
    simpa [portion,hi,ht,nz] using sep i
  · intro sep i
    by_cases hi : i ∈ S <;> simp [portion,hi,fun h => sep h]

theorem portion_ne (I : Item c) {S T : Finset (Fin c)}
    (ss : S ⊆ Deletion.support I) (ts : T ⊆ Deletion.support I) :
    portion I S ≠ portion I T ↔ S ≠ T := by
  constructor
  · exact fun h eq => h (eq ▸ rfl)
  · intro h eq
    apply h
    rw [← support_portion I S ss,← support_portion I T ts,eq]

theorem portion_of_ext {I J : Item c} (ext : Extends J I) :
    Deletion.support J ⊆ Deletion.support I ∧ portion I (Deletion.support J) = J := by
  constructor
  · intro i hi
    obtain z | eq := ext i
    · exact ((mem_support.mp hi) z).elim
    · exact mem_support.mpr (eq ▸ mem_support.mp hi)
  · funext i
    rcases ext i with z | eq
    · simp [portion,mem_support,z]
    · by_cases hi : J i = none <;> simp_all [portion,mem_support]

def halfLen (e : List ℕ) (i : Fin e.length) := e.get i / 2

theorem weight_half (row : L40VVQ.IsVVRow p n e) (I : Item e.length) :
    L40VVQ.capU e I = 2 * Inner.mass (halfLen e) (Deletion.support I) := by
  rw [Deletion.capU_support]
  unfold Inner.mass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have := (row.2.2.1 _ (List.get_mem e i)).1
  unfold halfLen
  omega

set_option maxHeartbeats 900000 in
theorem inside_cm (row : L40VVQ.IsVVRow p n e) (l : Fin (rk p n e+1)) (I : Item e.length)
    (valid : L40VVQ.isVx p n e (.C l I) = true) :
    CMADMAux.CMdim (flag (selectV p n e (insideV l.val I)) (L40VVQ.qadj p n e))
      (((Deletion.support I).card : ℤ) - 2) := by
  classical
  let m := halfLen e
  let W := Deletion.support I
  let M := rk p n e
  let h := rowFacts row
  obtain ⟨lev,upper,non⟩ := (cap_fit h l I).mp valid
  have massI := weight_half row I
  change L40VVQ.capU e I = 2 * Inner.mass m W at massI
  have up : l.val + 2 * Inner.mass m W + 2 ≤ M := by rwa [L40VVQ.beta,massI] at upper
  have wn : W.Nonempty := by obtain ⟨i,hi⟩ := non; exact ⟨i,mem_support.mpr hi⟩
  let f (x : Inner.Cap e.length M) : V p n e := .C (Inner.put M (l.val + 2*x.start.val)) (portion I x.supp)
  have submass {S : Finset (Fin e.length)} (ss : S ⊆ W) :
      L40VVQ.capU e (portion I S) = 2 * Inner.mass m S := by
    rw [weight_half row, support_portion I S ss]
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
        obtain ⟨tev,_,jn⟩ := (cap_fit h t J).mp tv
        obtain ⟨sub,eq⟩ := portion_of_ext ext
        have proper : Deletion.support J ⊂ W := Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun same =>
          ne (by rw [← eq,same]; exact portion_all I)⟩
        let z : Inner.Cap e.length M := ⟨Inner.put M ((t.val-l.val)/2),Deletion.support J⟩
        have zv : z.start.val = (t.val-l.val)/2 := Inner.put_val (by have := t.isLt; dsimp [M]; omega)
        have loc : l.val+2*z.start.val = t.val := by rw [zv]; omega
        have endZ : l.val+2*Inner.finish m z = L40VVQ.beta e t.val J := by
          change l.val + 2 * (z.start.val + Inner.mass m (Deletion.support J) + 1) =
            t.val + L40VVQ.capU e J + 2
          have wj : L40VVQ.capU e J = 2 * Inner.mass m (Deletion.support J) := weight_half row J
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
        exact ⟨(cap_fit h ..).mpr ⟨by omega,cap.trans upper,⟨i,by simp [portion,hi,mem_support.mp (ss hi)]⟩⟩,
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
    simp only [f,L40VVQ.qadj,capcap_iff h,Inner.adj,decide_eq_true_eq,nest a b,nest b a,left a b,left b a]
  · apply Inner.full_cm m _ W wn (by omega)
    intro i
    have ev : e.get i % 2 = 0 ∧ 0 < e.get i := row.2.2.1 _ (List.get_mem e i)
    change 0 < e.get i / 2
    omega

namespace Expansion

open Deletion

variable {I : Item e.length} (D : Row e I)

noncomputable def liftOpt {A : Type} (g : Bool × Bool → A) (q : Prop)
    (v : Fin D.rest.length → Option A) : Fin e.length → Option A := by
  classical
  exact fill D v (marked q (fun i => (I i).map g))

theorem keep_lift {A : Type} (g : Bool × Bool → A) (q : Prop)
    (v : Fin D.rest.length → Option A) : keep D (liftOpt D g q v) = v :=
  funext fun j => fill_keep ..

theorem on_mark {A : Type} (g : Bool × Bool → A) (q : Prop) [Decidable q]
    (v : Fin D.rest.length → Option A) {i : Fin e.length} (hi : I i ≠ none) :
    liftOpt D g q v i = if q then (I i).map g else none := by
  classical
  unfold liftOpt
  rw [fill_mark _ _ _ hi]
  by_cases b : q <;> simp [marked,b]

theorem reconstruct {A : Type} (g : Bool × Bool → A) (q : Prop) [Decidable q]
    (v : Fin e.length → Option A) (agree : ∀ i, I i ≠ none → v i = if q then (I i).map g else none) :
    liftOpt D g q (keep D v) = v := by
  apply funext
  exact (forall_split D (fun i => liftOpt D g q (keep D v) i = v i)).mpr
    ⟨fun j => congrFun (keep_lift ..) j,fun i hi => (on_mark D g q _ hi).trans (agree i hi).symm⟩

theorem weight_lift {A : Type} (g : Bool × Bool → A) (q : Prop) [Decidable q]
    (v : Fin D.rest.length → Option A) :
    (∑ i, if (liftOpt D g q v i).isSome then e.get i else 0) =
    (∑ j, if (v j).isSome then D.rest.get j else 0) + (if q then L40VVQ.capU e I else 0) := by
  classical
  unfold liftOpt
  have ww := @fill_weight e I D A v (fun i => (I i).map g)
    (fun i hi => by simpa [Option.isSome_iff_ne_none] using hi) q (Classical.propDecidable q)
  by_cases hq : q <;> simpa [hq] using ww

abbrev InclBy {a : Type} {b : Type} {k : ℕ} (f : a → b) (x : Fin k → Option a)
    (y : Fin k → Option b) := ∀ i, x i = none ∨ y i = (x i).map f
abbrev DisjLab {a : Type} {b : Type} {k : ℕ} (x : Fin k → Option a)
    (y : Fin k → Option b) := ∀ i, x i = none ∨ y i = none

theorem incl_by {a b : Type} (nz : ∃ i, I i ≠ none) (f : a → b) (g : Bool × Bool → a)
    (k : Bool × Bool → b) (fk : ∀ t, f (g t) = k t) (q r : Prop)
    (u : Fin D.rest.length → Option a) (v : Fin D.rest.length → Option b) :
    InclBy f (liftOpt D g q u) (liftOpt D k r v) ↔ InclBy f u v ∧ (q → r) := by
  classical
  unfold InclBy
  rw [forall_split D]
  have left (j : Fin D.rest.length) : liftOpt D g q u (D.idx j).val = u j := congrFun (keep_lift ..) j
  have right (j : Fin D.rest.length) : liftOpt D k r v (D.idx j).val = v j := congrFun (keep_lift ..) j
  simp only [left,right]
  apply and_congr_right
  intro _
  obtain ⟨j,hj⟩ := nz
  constructor
  · intro hh hq
    by_contra hr
    simpa [on_mark D _ _ _ hj,hq,hr,hj] using hh j hj
  · intro imp i hi
    by_cases hq : q
    · have hr := imp hq
      rcases Option.ne_none_iff_exists'.mp hi with ⟨t,hit⟩
      simp [on_mark D _ _ _ hi,hq,hr,hit,fk]
    · simp [on_mark D _ _ _ hi,hq]

theorem disj_lab {a b : Type} (nz : ∃ i, I i ≠ none) (g : Bool × Bool → a)
    (k : Bool × Bool → b) (q r : Prop) (u : Fin D.rest.length → Option a) (v : Fin D.rest.length → Option b) :
    DisjLab (liftOpt D g q u) (liftOpt D k r v) ↔ DisjLab u v ∧ ¬(q ∧ r) := by
  classical
  unfold DisjLab
  rw [forall_split D]
  have left (j : Fin D.rest.length) : liftOpt D g q u (D.idx j).val = u j := congrFun (keep_lift ..) j
  have right (j : Fin D.rest.length) : liftOpt D k r v (D.idx j).val = v j := congrFun (keep_lift ..) j
  simp only [left,right]
  apply and_congr_right
  intro _
  obtain ⟨j,hj⟩ := nz
  constructor
  · rintro hh ⟨hq,hr⟩
    simpa [on_mark D _ _ _ hj,hq,hr,hj] using hh j hj
  · intro imp i hi
    by_cases hq : q <;> by_cases hr : r <;> simp_all [on_mark D _ _ _ hi]

theorem inclBool (nz : ∃ i, I i ≠ none) (g : Bool × Bool → Bool) (q r : Prop)
    (u v : Lab D.rest.length) :
    incl (liftOpt D g q u) (liftOpt D g r v) = true ↔ incl u v = true ∧ (q → r) := by
  simpa [incl,InclBy,eq_comm] using incl_by D nz id g g (fun _ => rfl) q r u v

theorem inclItem (nz : ∃ i, I i ≠ none) (q r : Prop) (u v : Item D.rest.length) :
    L40VVQ.inclI (liftOpt D id q u) (liftOpt D id r v) = true ↔ L40VVQ.inclI u v = true ∧ (q → r) := by
  simpa [L40VVQ.inclI,InclBy,eq_comm] using incl_by D nz id id id (fun _ => rfl) q r u v

theorem rank : rk p n e = rk p n D.rest + L40VVQ.capU e I := by
  unfold rk
  rw [Deletion.total D]
  omega

def shift (l w t : ℕ) := t + (if l < t then w else 0)

theorem shift_le (l w a b : ℕ) : shift l w a ≤ shift l w b ↔ a ≤ b := by
  unfold shift
  split_ifs <;> omega

theorem shift_lt (l w a b : ℕ) : shift l w a < shift l w b ↔ a < b := lt_iff_lt_of_le_iff_le (shift_le l w b a)

theorem shift_eq (l w a b : ℕ) : shift l w a = shift l w b ↔ a = b := by
  simp only [le_antisymm_iff,shift_le]

private abbrev posT (p n e : List ℕ) (t : Lab n.length) (v : Lab e.length) := rk p n e - levT n e t v

noncomputable def expandN (l : ℕ) : MVx p.length n.length D.rest.length → MVx p.length n.length e.length
  | .F s u => .F s (liftOpt D Prod.fst (l < levF p D.rest s u) u)
  | .T t v => .T t (liftOpt D Prod.snd (posT p n D.rest t v ≤ l) v)
  | .D s u t v => .D s (liftOpt D Prod.fst (l < tau p D.rest s u) u)
      t (liftOpt D Prod.snd (tau p D.rest s u ≤ l) v)

noncomputable def expand (l : ℕ) : V p n D.rest → V p n e
  | .N v => .N (expandN D l v)
  | .C j J => .C (Inner.put (rk p n e) j.val) (liftOpt D id (l < L40VVQ.beta D.rest j.val J) J)

theorem start_eq (j : Fin (rk p n D.rest+1)) :
    (Inner.put (rk p n e) j.val).val = j.val := Inner.put_val (by have := j.isLt; rw [rank D]; omega)

theorem F_pos (l : ℕ) (s : Lab p.length) (u : Lab D.rest.length) :
    levF p e s (liftOpt D Prod.fst (l < levF p D.rest s u) u) =
      shift l (L40VVQ.capU e I) (levF p D.rest s u) := by
  classical
  have w := weight_lift D Prod.fst (l < levF p D.rest s u) u
  change lsize e _ = lsize D.rest _ + _ at w
  change lsize p s + lsize e _ + 1 = (lsize p s + lsize D.rest u + 1) + _
  rw [w]
  omega

theorem D_pos (l : ℕ) (s : Lab p.length) (u : Lab D.rest.length) :
    tau p e s (liftOpt D Prod.fst (l < tau p D.rest s u) u) =
      shift l (L40VVQ.capU e I) (tau p D.rest s u) := by
  classical
  have w := weight_lift D Prod.fst (l < tau p D.rest s u) u
  change lsize e _ = lsize D.rest _ + _ at w
  change lsize p s + _ = (lsize p s + lsize D.rest u) + _
  rw [w,Nat.add_assoc]

private theorem T_pos (hs : RowFacts p n D.rest) (l : ℕ) (t : Lab n.length) (v : Lab D.rest.length) :
    posT p n e t (liftOpt D Prod.snd (posT p n D.rest t v ≤ l) v) =
      shift l (L40VVQ.capU e I) (posT p n D.rest t v) := by
  classical
  have w := weight_lift D Prod.snd (posT p n D.rest t v ≤ l) v
  change lsize e _ = lsize D.rest _ + _ at w
  change rk p n e - (lsize n t + lsize e _ + 1) = _
  rw [rank D,w]
  unfold shift
  have ble : levT n D.rest t v ≤ rk p n D.rest := by
    have := size_bound n t
    have := size_bound D.rest v
    have := hs.bp
    unfold levT rk
    omega
  by_cases early : posT p n D.rest t v ≤ l
  · simp only [if_pos early,if_neg (not_lt.mpr early),add_zero]
    unfold posT levT at *
    omega
  · simp only [if_neg early,if_pos (lt_of_not_ge early),add_zero]
    unfold posT levT at *
    omega

theorem C_pos (l t : ℕ) (J : Item D.rest.length) :
    L40VVQ.beta e t (liftOpt D id (l < L40VVQ.beta D.rest t J) J) =
      shift l (L40VVQ.capU e I) (L40VVQ.beta D.rest t J) := by
  classical
  have w := weight_lift D id (l < L40VVQ.beta D.rest t J) J
  change L40VVQ.capU e _ = L40VVQ.capU D.rest J + _ at w
  change t + L40VVQ.capU e _ + 2 = (t + L40VVQ.capU D.rest J + 2) + _
  rw [w]
  omega

def position (p n e : List ℕ) : MVx p.length n.length e.length → ℕ
  | .F s u => levF p e s u
  | .T t v => posT p n e t v
  | .D s u _ _ => tau p e s u

def word (g : Bool × Bool) (k : Fin 4) (after : Bool) : WE :=
  if after then (if k = 3 then .top else .o g.1) else (if k ≤ 1 then .bot else .h g.2)

private theorem word_mono : ∀ g i j b d, i ≤ j → (b = true → d = true) →
    (word g i b).le (word g j d) = true := by decide

theorem pos_mono (h : RowFacts p n e) {x y : MVx p.length n.length e.length} (hx : Valid p n e x)
    (hy : Valid p n e y) (hr : Rel x y) : position p n e x ≤ position p n e y := by
  have tags := tag_le h hx hy hr
  cases x with
  | F s u =>
    cases y with
    | F s' u' =>
      obtain ⟨ss,uu⟩ := (relFF ..).mp hr
      exact Nat.add_le_add_right (Nat.add_le_add (size_inc p h.pp _ _ ss).1 (size_inc e h.pe _ _ uu).1) 1
    | T t v =>
      have ha := (edgeFT h hx hy).mpr (Or.inl hr)
      simp only [nadj,L40VVQ.rule,Bool.or_false,Bool.and_eq_true,decide_eq_true_eq] at ha
      change levF p e s u ≤ rk p n e - levT n e t v
      omega
    | D s' u' t v =>
      have ha := (edgeFD h hx hy).mpr (Or.inl hr)
      simp only [nadj,L40VVQ.rule,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at ha
      exact ha.1.1
  | T t v =>
    cases y with
    | F _ _ => norm_num [BASEMSAux.tag] at tags
    | D _ _ _ _ => norm_num [BASEMSAux.tag] at tags
    | T t' v' =>
      obtain ⟨tt,vv⟩ := (relTT ..).mp hr
      exact Nat.sub_le_sub_left (Nat.add_le_add_right
        (Nat.add_le_add (size_inc n h.pn _ _ tt).1 (size_inc e h.pe _ _ vv).1) 1) _
  | D s u t v =>
    cases y with
    | F _ _ => norm_num [BASEMSAux.tag] at tags
    | T t' v' =>
      have ha := (edgeDT h hx hy).mpr (Or.inl hr)
      simp only [nadj,L40VVQ.rule,Bool.or_false,Bool.and_eq_true,decide_eq_true_eq] at ha
      exact ha.1.1
    | D s' u' t' v' =>
      obtain ⟨⟨ss,uu⟩,_,_⟩ := (relDD _ _ _ _ _ _ _ _ ((validD h ..).mp hx).2.2
        ((validD h ..).mp hy).2.2).mp hr
      exact Nat.add_le_add (size_inc p h.pp _ _ ss).1 (size_inc e h.pe _ _ uu).1

private theorem po_same (l : ℕ) (x : MVx p.length n.length D.rest.length) :
    CMADMAux.poCoord (phi (expandN D l x)) = CMADMAux.poCoord (phi x) := by cases x <;> rfl
private theorem no_same (l : ℕ) (x : MVx p.length n.length D.rest.length) :
    CMADMAux.noCoord (phi (expandN D l x)) = CMADMAux.noCoord (phi x) := by cases x <;> rfl
private theorem pe_same (l : ℕ) (x : MVx p.length n.length D.rest.length) (j : Fin D.rest.length) :
    CMADMAux.peCoord (phi (expandN D l x)) (D.idx j).val = CMADMAux.peCoord (phi x) j := by
  have atJ {A : Type} (g : Bool × Bool → A) (q : Prop) (v : Fin D.rest.length → Option A) :
      liftOpt D g q v (D.idx j).val = v j := congrFun (keep_lift ..) j
  cases x <;> simp [expandN,phi,CMADMAux.peCoord,atJ]

private theorem pe_mark (l : ℕ) (x : MVx p.length n.length D.rest.length) {i : Fin e.length} {g : Bool × Bool}
    (hg : I i = some g) : CMADMAux.peCoord (phi (expandN D l x)) i =
      word g (tag x) (decide (l < position p n D.rest x)) := by
  classical
  have hi : I i ≠ none := by simp [hg]
  cases x with
  | F s u =>
    by_cases side : l < levF p D.rest s u <;>
      simp [expandN,CMADMAux.peCoord,phi,position,BASEMSAux.tag,word,on_mark D _ _ _ hi,side,hg,fe]
  | T t v =>
    by_cases side : l < posT p n D.rest t v
    · simp only [expandN,CMADMAux.peCoord,phi,position,BASEMSAux.tag,word,on_mark D _ _ _ hi,
        if_neg (not_le.mpr side),decide_eq_true_eq,side,if_true, hg, te]
    · simp only [expandN,CMADMAux.peCoord,phi,position,BASEMSAux.tag,word,on_mark D _ _ _ hi,
        if_pos (le_of_not_gt side),decide_eq_true_eq,side,if_false,hg,Option.map_some,te] <;> rfl
  | D s u t v =>
    by_cases side : l < tau p D.rest s u <;>
      simp [expandN,CMADMAux.peCoord,phi,position,BASEMSAux.tag,word,on_mark D _ _ _ hi,side,hg,de,
        Nat.le_of_not_gt, Nat.not_le_of_lt]

private theorem pLe_coords (x y : El a b c) : pLe x y = true ↔
    ((∀ i, (CMADMAux.poCoord x i).le (CMADMAux.poCoord y i) = true) ∧
    (∀ i, (CMADMAux.noCoord x i).le (CMADMAux.noCoord y i) = true)) ∧
    (∀ i, (CMADMAux.peCoord x i).le (CMADMAux.peCoord y i) = true) := by
  cases x <;> cases y
  simp [CMADMAux.pLe_mk,CMADMAux.poCoord,CMADMAux.noCoord,CMADMAux.peCoord,and_assoc]

private theorem rel_expand (h : RowFacts p n D.rest) (l : ℕ) {x y : MVx p.length n.length D.rest.length}
    (hx : Valid p n D.rest x) (hy : Valid p n D.rest y) :
    Rel (expandN D l x) (expandN D l y) ↔ Rel x y := by
  change pLe _ _ = true ↔ pLe _ _ = true
  rw [pLe_coords,pLe_coords,po_same,po_same,no_same,no_same,forall_split D (fun i =>
    (CMADMAux.peCoord (phi (expandN D l x)) i).le (CMADMAux.peCoord (phi (expandN D l y)) i) = true)]
  simp only [pe_same]
  constructor
  · exact fun ⟨odd,small,_⟩ => ⟨odd,small⟩
  · rintro ⟨odd,small⟩
    have rel : Rel x y := (pLe_coords ..).mpr ⟨odd,small⟩
    refine ⟨odd,small,?_⟩
    intro i hi
    cases eq : I i with
    | none => exact (hi eq).elim
    | some g =>
      rw [pe_mark D l x eq,pe_mark D l y eq]
      apply word_mono _ _ _ _ _ (tag_le h hx hy rel)
      simp only [decide_eq_true_eq]
      exact fun hl => hl.trans_le (pos_mono h hx hy rel)

private theorem valid_expandN (h : RowFacts p n e) (hs : RowFacts p n D.rest) (l : ℕ)
    {x : MVx p.length n.length D.rest.length} (hx : Valid p n D.rest x) : Valid p n e (expandN D l x) := by
  classical
  cases x with
  | F s u => exact (validF h ..).mpr ((validF hs ..).mp hx)
  | T t v => exact (validT h ..).mpr ((validT hs ..).mp hx)
  | D s u t v =>
    obtain ⟨st,tt,sp⟩ := (validD hs ..).mp hx
    apply (validD h ..).mpr ⟨st,tt,?_⟩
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

private theorem N_edge (h : RowFacts p n e) (hs : RowFacts p n D.rest) (l : ℕ)
    {x y : MVx p.length n.length D.rest.length} (hx : Valid p n D.rest x) (hy : Valid p n D.rest y)
    (ne : x ≠ y) (big : expandN D l x ≠ expandN D l y) :
    nadj p n e (expandN D l x) (expandN D l y) = true ↔ nadj p n D.rest x y = true := by
  rw [edge h (valid_expandN D h hs l hx) (valid_expandN D h hs l hy) big,edge hs hx hy ne]
  exact or_congr (rel_expand D hs l hx hy) (rel_expand D hs l hy hx)

theorem shift_before {l a : ℕ} (le : a ≤ l) (w b : ℕ) : shift l w b ≤ a ↔ b ≤ a := by
  convert shift_le l w b a using 1
  simp [shift,not_lt.mpr le]

private theorem before_shift {l a : ℕ} (le : a ≤ l) (w b : ℕ) : a ≤ shift l w b ↔ a ≤ b := by
  convert shift_le l w a b using 1
  simp [shift,not_lt.mpr le]

theorem cut_start {l : ℕ} {k : Fin (rk p n D.rest+1)} {J : Item D.rest.length}
    (hk : L40VVQ.VVx.C k J ∈ cutoffV p n D.rest l) : k.val ≤ l := by
  obtain z | endK := (memCut.mp hk).2
  · omega
  · unfold L40VVQ.beta at endK
    omega

private theorem cap_T (p n e : List ℕ) (j : ℕ) (J : Item e.length) (t : Lab n.length) (v : Lab e.length) :
    L40VVQ.capN p n e j J (.T t v) = true ↔
    (L40VVQ.beta e j J ≤ posT p n e t v ∧ L40VVQ.avoids J v = true) ∨
    (posT p n e t v ≤ j ∧ L40VVQ.halfIn J v = true) := by
  simp only [L40VVQ.capN,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,posT]

private theorem C_N_edge (hs : RowFacts p n D.rest) (nz : ∃ i, I i ≠ none) (l : ℕ)
    (k : Fin (rk p n D.rest+1)) (J : Item D.rest.length) (hk : k.val ≤ l)
    (x : MVx p.length n.length D.rest.length) :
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
  | T t v =>
    change L40VVQ.capN p n e (Inner.put (rk p n e) k.val).val (liftOpt D id hot J)
      (.T t (liftOpt D Prod.snd (posT p n D.rest t v ≤ l) v)) = true ↔ _
    dsimp only [hot]
    simp only [cap_T,start_eq,C_pos,T_pos D hs,
      Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,shift_before hk,shift_le,away,inclH]
    grind only
  | D s u t v =>
    simp only [expand,expandN,L40VVQ.qadj,L40VVQ.capN,start_eq,C_pos,D_pos,
      Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,shift_before hk,shift_le,inclO,inclH]
    grind only

theorem C_C_edge (nz : ∃ i, I i ≠ none) (l : ℕ) (j k : Fin (rk p n D.rest+1))
    (J K : Item D.rest.length) (hj : j.val ≤ l) (hk : k.val ≤ l) :
    L40VVQ.qadj p n e (expand D l (.C j J)) (expand D l (.C k K)) = true ↔
    L40VVQ.capcap D.rest j.val J k.val K = true := by
  classical
  have apart (q r : Prop) (u v : Item D.rest.length) :
      L40VVQ.disjI (liftOpt D id q u) (liftOpt D id r v) = true ↔ L40VVQ.disjI u v = true ∧ ¬(q ∧ r) := by
    simpa only [L40VVQ.disjI,decide_eq_true_eq,DisjLab] using disj_lab D nz id id q r u v
  simp only [expand,L40VVQ.qadj,L40VVQ.capcap,start_eq,C_pos,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',Bool.and_eq_false_imp,decide_eq_true_eq,decide_eq_false_iff_not,
    shift_eq,shift_le,shift_before hj,shift_before hk,inclItem D nz,apart]
  grind only

def projectN : MVx p.length n.length e.length → MVx p.length n.length D.rest.length
  | .F s u => .F s (keep D u)
  | .T t v => .T t (keep D v)
  | .D s u t v => .D s (keep D u) t (keep D v)

private theorem project_valid (h : RowFacts p n e) (hs : RowFacts p n D.rest) {x : MVx p.length n.length e.length}
    (hx : Valid p n e x) : Valid p n D.rest (projectN D x) := by
  cases x with
  | F s u => exact (validF hs ..).mpr ((validF h ..).mp hx)
  | T t v => exact (validT hs ..).mpr ((validT h ..).mp hx)
  | D s u t v =>
    obtain ⟨st,tt,sp⟩ := (validD h ..).mp hx
    exact (validD hs ..).mpr ⟨st,tt,fun j => sp (D.idx j).val⟩

theorem expand_inj (l : ℕ) (x y : V p n D.rest) (eq : expand D l x = expand D l y) : x = y := by
  have inv (a : MVx p.length n.length D.rest.length) : projectN D (expandN D l a) = a := by
    cases a <;> simp [projectN,expandN,keep_lift]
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
      rw [start_eq D,start_eq D] at same
      have lab := congrArg (keep D) su
      rw [keep_lift,keep_lift] at lab
      exact congrArg₂ L40VVQ.VVx.C (Fin.ext same) lab

theorem expand_edge (h : RowFacts p n e) (hs : RowFacts p n D.rest) (nz : ∃ i, I i ≠ none)
    (l : ℕ) (x : V p n D.rest) (hx : x ∈ cutoffV p n D.rest l)
    (y : V p n D.rest) (hy : y ∈ cutoffV p n D.rest l) (ne : x ≠ y) :
    L40VVQ.qadj p n e (expand D l x) (expand D l y) = true ↔ L40VVQ.qadj p n D.rest x y = true := by
  cases x with
  | N x =>
    cases y with
    | N y =>
      exact N_edge D h hs l (memCut.mp hx).1 (memCut.mp hy).1 (fun eq => ne (congrArg _ eq))
        (fun eq => ne (expand_inj D l _ _ (congrArg L40VVQ.VVx.N eq)))
    | C k K => exact C_N_edge D hs nz l k K (cut_start D hy) x
  | C j J =>
    cases y with
    | N y => exact C_N_edge D hs nz l j J (cut_start D hx) y
    | C k K => exact C_C_edge D nz l j k J K (cut_start D hx) (cut_start D hy)

theorem parity (h : RowFacts p n e) {x : MVx p.length n.length e.length} (hx : Valid p n e x) :
    position p n e x % 2 = 0 := by
  cases x with
  | F s u =>
    simp only [Valid,L40VVQ.isVx,Bool.and_eq_true] at hx
    exact (of_decide_eq_true hx.1.1).1
  | T t v =>
    simp only [Valid,L40VVQ.isVx,Bool.and_eq_true] at hx
    exact (of_decide_eq_true hx.1.1).1
  | D s u t v =>
    simp only [Valid,L40VVQ.isVx,Bool.and_eq_true] at hx
    exact (of_decide_eq_true hx.2).1

theorem window_side {l w t : ℕ} (le : l % 2 = 0) (te : t % 2 = 0) :
    (t ≤ l → shift l w t ≤ l) ∧ (l < t → l+w+2 ≤ shift l w t) := by
  unfold shift
  split_ifs <;> omega

theorem avoids_iff (I : Item c) (s : Lab c) :
    L40VVQ.avoids I s = true ↔ ∀ i, I i ≠ none → s i = none := by
  simp only [L40VVQ.avoids,decide_eq_true_eq]
  exact forall_congr' (fun _ => or_iff_not_imp_left)
theorem ori_iff (I : Item c) (s : Lab c) :
    L40VVQ.orientIn I s = true ↔ ∀ i, I i ≠ none → s i = (I i).map Prod.fst := by
  simp only [L40VVQ.orientIn,decide_eq_true_eq]
  exact forall_congr' (fun _ => or_iff_not_imp_left)
theorem half_iff (I : Item c) (s : Lab c) :
    L40VVQ.halfIn I s = true ↔ ∀ i, I i ≠ none → s i = (I i).map Prod.snd := by
  simp only [L40VVQ.halfIn,decide_eq_true_eq]
  exact forall_congr' (fun _ => or_iff_not_imp_left)

private theorem expandN_out (hs : RowFacts p n D.rest) {l : ℕ} (lp : l%2 = 0)
    {x : MVx p.length n.length D.rest.length} (hx : Valid p n D.rest x) :
    L40VVQ.capN p n e l I (expandN D l x) = true := by
  classical
  have sides := window_side (w := L40VVQ.capU e I) lp (parity hs hx)
  cases x with
  | F s u =>
    change _ ∧ _ at sides
    simp only [position] at sides
    simp only [expandN,L40VVQ.capN,F_pos,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      avoids_iff,ori_iff,L40VVQ.beta]
    by_cases late : l < levF p D.rest s u
    · exact Or.inr ⟨sides.2 late,fun i hi => by simp [on_mark D _ _ _ hi,late]⟩
    · exact Or.inl ⟨sides.1 (le_of_not_gt late),fun i hi => by simp [on_mark D _ _ _ hi,late]⟩
  | T t v =>
    simp only [position] at sides
    simp only [expandN,cap_T,T_pos D hs,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      avoids_iff,half_iff,L40VVQ.beta]
    by_cases early : posT p n D.rest t v ≤ l
    · exact Or.inr ⟨sides.1 early,fun i hi => by simp [on_mark D _ _ _ hi,early]⟩
    · exact Or.inl ⟨sides.2 (lt_of_not_ge early),fun i hi => by simp [on_mark D _ _ _ hi,early]⟩
  | D s u t v =>
    simp only [position] at sides
    simp only [expandN,L40VVQ.capN,D_pos,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      ori_iff,half_iff,L40VVQ.beta]
    by_cases late : l < tau p D.rest s u
    · exact Or.inl ⟨sides.2 late,fun i hi => by simp [on_mark D _ _ _ hi,late]⟩
    · exact Or.inr ⟨sides.1 (le_of_not_gt late),fun i hi => by simp [on_mark D _ _ _ hi,le_of_not_gt late]⟩

theorem recover_size {u : Lab e.length} {q : Prop} [Decidable q] (g : Bool × Bool → Bool)
    (agree : ∀ i, I i ≠ none → u i = if q then (I i).map g else none) :
    lsize e u = lsize D.rest (keep D u) + (if q then L40VVQ.capU e I else 0) := by
  have ww := weight_lift D g q (keep D u)
  rw [reconstruct D g q u agree] at ww
  exact ww

private theorem project_inv (h : RowFacts p n e) (hs : RowFacts p n D.rest) (l : ℕ)
    {x : MVx p.length n.length e.length} (hx : Valid p n e x) (out : L40VVQ.capN p n e l I x = true) :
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
  | T t v =>
    simp only [L40VVQ.capN,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,avoids_iff,half_iff] at out
    apply congrArg (MVx.T t)
    apply reconstruct
    have rke := rank (p := p) (n := n) D
    have ble : levT n D.rest t (keep D v) ≤ rk p n D.rest := by
      have := size_bound n t; have := size_bound D.rest (keep D v); have := hs.bp
      unfold levT rk; omega
    rcases out with ⟨le,empty⟩ | ⟨le,full⟩
    · have sz := recover_size (q := False) D Prod.snd (u := v) (by simpa using empty)
      have late : ¬posT p n D.rest t (keep D v) ≤ l := by
        simp only [if_false,add_zero] at sz; unfold posT levT L40VVQ.beta at *; omega
      simpa [late] using empty
    · have sz := recover_size (q := True) D Prod.snd (u := v) (by simpa using full)
      have early : posT p n D.rest t (keep D v) ≤ l := by
        simp only [if_true] at sz; unfold posT levT at *; omega
      simpa [early] using full
  | D s u t v =>
    have split := ((validD h ..).mp hx).2.2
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

theorem disjoint_on {J : Item e.length} :
    Separate J I ↔ ∀ i, I i ≠ none → J i = none := by
  unfold Separate
  exact forall_congr' (fun _ => or_comm.trans or_iff_not_imp_left)

theorem extension_on {J : Item e.length} :
    Extends I J ↔ ∀ i, I i ≠ none → J i = I i := by
  unfold Extends
  simp only [or_iff_not_imp_left]
  exact forall_congr' (fun i => imp_congr_right fun _ => eq_comm)

theorem survives {J : Item e.length} (ne : I ≠ J) (inc : Extends I J) :
    ∃ j, keep D J j ≠ none := by
  by_contra! empty
  apply ne
  apply funext
  exact (forall_split D (fun i => I i = J i)).mpr
    ⟨fun j => (D.idx j).property.trans (empty j).symm,fun i hi => ((extension_on.mp inc) i hi).symm⟩

theorem extra_item (J : Item D.rest.length) {q : Prop} (nz : ∃ j, J j ≠ none) : I ≠ liftOpt D id q J := by
  intro eq
  obtain ⟨j,hj⟩ := nz
  have h := congrFun eq (D.idx j).val
  rw [(D.idx j).property] at h
  exact hj ((congrFun (keep_lift D id q J) j).symm.trans h.symm)

private theorem cap_image (h : RowFacts p n e) (hs : RowFacts p n D.rest)
    (l : Fin (rk p n e+1)) (lv : L40VVQ.isVx p n e (.C l I) = true)
    (k : Fin (rk p n D.rest+1)) (J : Item D.rest.length) (mem : L40VVQ.VVx.C k J ∈ cutoffV p n D.rest l.val) :
    expand D l.val (.C k J) ∈ selectV p n e (outerV l.val I) := by
  classical
  obtain ⟨lp,vb,ni⟩ := (cap_fit h ..).mp lv
  obtain ⟨kv,whereK⟩ := memCut.mp mem
  obtain ⟨kp,kb,nj⟩ := (cap_fit hs ..).mp kv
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
    apply (cap_fit h ..).mpr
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

theorem cap_preimage (h : RowFacts p n e) (hs : RowFacts p n D.rest)
    (l : Fin (rk p n e+1)) (lv : L40VVQ.isVx p n e (.C l I) = true)
    (t : Fin (rk p n e+1)) (J : Item e.length) (hm : L40VVQ.VVx.C t J ∈ selectV p n e (outerV l.val I)) :
    ∃ y ∈ cutoffV p n D.rest l.val, expand D l.val y = .C t J := by
  classical
  obtain ⟨vvalid,vouter⟩ := memSelect.mp hm
  obtain ⟨tp,tb,nj⟩ := (cap_fit h ..).mp vvalid
  obtain ⟨lp,lb,ni⟩ := (cap_fit h ..).mp lv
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
    ⟨.C k K,memCut.mpr ⟨(cap_fit hs ..).mpr ⟨tp,ub,nz⟩,stage⟩,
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

private theorem outer_CM (row : L40VVQ.IsVVRow p n e) (l : Fin (rk p n e+1))
    (lv : L40VVQ.isVx p n e (.C l I) = true) {d : ℤ}
    (ih : CMADMAux.CMdim (flag (cutoffV p n D.rest l.val) (L40VVQ.qadj p n D.rest)) d) :
    CMADMAux.CMdim (flag (selectV p n e (outerV l.val I)) (L40VVQ.qadj p n e)) d := by
  classical
  let h := rowFacts row
  let hs := rowFacts (Deletion.preserves D row)
  obtain ⟨lp,lb,ni⟩ := (cap_fit h ..).mp lv
  letI : Nonempty (V p n D.rest) := ⟨.N (.F (fun _ => none) (fun _ => none))⟩
  refine flag_chart (A := selectV p n e (outerV l.val I)) (B := cutoffV p n D.rest l.val)
    (r := L40VVQ.qadj p n e) (s := L40VVQ.qadj p n D.rest) (expand D l.val) ?_
    (fun x _ y _ => expand_inj D _ x y) (expand_edge D h hs ni l.val) ih
  intro x
  constructor
  · intro hx
    cases x with
    | C t J => exact cap_preimage D h hs l lv t J hx
    | N x =>
      obtain ⟨vv,adj⟩ := memSelect.mp hx
      exact ⟨.N (projectN D x),memCut.mpr ⟨project_valid D h hs vv,trivial⟩,
        congrArg L40VVQ.VVx.N (project_inv D h hs l.val vv adj)⟩
  · rintro ⟨y,hy,rfl⟩
    cases y with
    | C k J => exact cap_image D h hs l lv k J hy
    | N x =>
      have vv := (memCut.mp hy).1
      exact memSelect.mpr ⟨valid_expandN D h hs l.val vv,expandN_out D hs lp vv⟩

end Expansion

theorem deletion_shortens {I : Item e.length} (D : Deletion.Row e I) (used : ∃ i, I i ≠ none) :
    D.rest.length < e.length := by
  obtain ⟨i,hi⟩ := used
  have nonempty : (Deletion.support I).Nonempty := ⟨i,mem_support.mpr hi⟩
  have pos := Finset.card_pos.mpr nonempty
  have count := Deletion.card_rest D
  omega

theorem stages (p n e : List ℕ) (row : L40VVQ.IsVVRow p n e) (S : Finset (V p n e))
    (init : Initial (baseVerts p n e) (laterVerts p n e) (keyV p n e) S) :
    CMADMAux.CMdim (flag S (L40VVQ.qadj p n e))
      (((p.length/2 : ℕ) : ℤ) + ((n.length/2 : ℕ) : ℤ) + (e.length : ℤ)) := by
  classical
  let h := rowFacts row
  refine stage_induction (B := baseVerts p n e) (T := laterVerts p n e) (key := keyV p n e)
    (r := L40VVQ.qadj p n e) (base_CM row) (fun _ hx _ hy _ eq => tied_false h hx hy eq) ?_ S init
  intro v hv nb
  obtain ⟨valid,later⟩ := memLater.mp hv
  cases v with
  | N x => exact (later trivial).elim
  | C l I =>
    let D := Deletion.row e I
    have small := stages p n D.rest (Deletion.preserves D row) (cutoffV p n D.rest l.val) (cut_init _)
    have ip := inside_cm row l I valid
    have op := Expansion.outer_CM D row l valid small
    have cm := flag_split (parts_disjoint h l.val I)
      (fun _ hx _ hy => parts_cross h _ I (memSelect.mp hx).2 (memSelect.mp hy).2) ip op
    have cnt := Deletion.card_rest D
    rw [show keyV p n e (.C l I) = sortKey e l.val I from rfl,neighbor_parts h l I later]
    convert cm using 1 <;> omega
termination_by e.length
decreasing_by
  exact deletion_shortens (Deletion.row e I) (((cap_fit h l I).mp valid).2.2)

end VVQAux

theorem unitProof_VVQ : L40VVQ.VVQ := by
  intro p n e row
  rw [VVQAux.Q_eq_flag]
  exact VVQAux.stages p n e row _ VVQAux.all_init
