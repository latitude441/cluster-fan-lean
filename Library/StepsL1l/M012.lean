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
public import Library.StepsL1l.M007
public import Library.StepsL1l.M011

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace MSQ0Aux

open L40ADM L40MS L40MSQ L40MS0 BASEMSAux CMADMAux MSQAux
open scoped BigOperators

variable {p n e : List ℕ}

/-- The length and parity hypotheses shared by the zero and positive NO rows. -/
def Row (p n e : List ℕ) : Prop :=
  (∀ x ∈ p, x % 2 = 1) ∧ (∀ x ∈ n, x % 2 = 1) ∧
  (∀ x ∈ e, x % 2 = 0 ∧ 0 < x) ∧ p.length % 2 = 1 ∧ n.length % 2 = 0

theorem row0 (h : IsMS0Row p e) : Row p [] e :=
  ⟨h.1, by simp, h.2.1, h.2.2.1, rfl⟩

private structure ParityFacts (p n e : List ℕ) : Prop where
  pp : Pos p
  pn : Pos n
  pe : Pos e
  sp : p.sum % 2 = 1
  sn : n.sum % 2 = 0
  se : e.sum % 2 = 0
  wp : ∀ s, lsize p s % 2 = count s % 2
  wn : ∀ s, lsize n s % 2 = count s % 2
  wev : ∀ s, lsize e s % 2 = 0
  adm : Admissible p.length n.length 0 1 false

private theorem parityFacts (h : Row p n e) : ParityFacts p n e := by
  obtain ⟨po,no,ev,a,b⟩ := h
  have pp : Pos p := fun x hx => by have := po x hx; omega
  have pn : Pos n := fun x hx => by have := no x hx; omega
  have ep := fun x hx => (ev x hx).1
  refine ⟨pp,pn,fun x hx => (ev x hx).2, ?_, ?_, ?_,
    fun s => ?_, fun s => ?_, fun s => ?_, ?_⟩
  · simpa [a] using sum_parity p 1 po
  · simpa [b] using sum_parity n 1 no
  · simpa using sum_parity e 0 ep
  · simpa using size_parity p 1 po s
  · simpa using size_parity n 1 no s
  · simpa using size_parity e 0 ep s
  · simp [Admissible, a, Nat.add_mod, b]

/-- F-labels include the missing top level in the subdivided model. -/
def extended (p n e : List ℕ) : MVx p.length n.length e.length → Prop
  | .F s u => count s % 2 = 0 ∧ ¬ ((∀ i, s i = none) ∧ (∀ i, u i = none))
  | x => isVx p n e x = true

private theorem extendedF (h : ParityFacts p n e) (s : Lab p.length) (t : Lab e.length) :
    extended p n e (.F s t) ↔ count s % 2 = 0 ∧ ¬ ((∀ i, s i = none) ∧ (∀ i, t i = none)) := Iff.rfl

theorem validF_iff (row : Row p n e) (s : Lab p.length) (t : Lab e.length) :
    isVx p n e (.F s t) = true ↔ extended p n e (.F s t) ∧ levF p e s t + 1 ≤ rk p n e := by
  have h := parityFacts row
  simp only [isVx, qv, Bool.and_eq_true, decide_eq_true_eq, extended]
  unfold levF
  rw [← size_zero p h.pp, ← size_zero e h.pe]
  have := h.wp s
  have := h.wev t
  omega

theorem extended_of_valid (row : Row p n e) {x} (hx : isVx p n e x = true) : extended p n e x := by
  cases x with
  | F s t => exact ((validF_iff row s t).mp hx).1
  | T => exact hx
  | D => exact hx

private theorem extendedT (h : ParityFacts p n e) (s : Lab n.length) (t : Lab e.length) :
    extended p n e (.T s t) ↔ count s % 2 = 1 := by
  simp only [extended, isVx, qv, Bool.and_eq_true, decide_eq_true_eq]
  unfold rk levT
  have := h.wn s
  have := h.wev t
  have := h.sp
  have := h.sn
  have := h.se
  have := size_bound n s
  have := size_bound e t
  omega

private theorem extendedD (h : ParityFacts p n e) (s : Lab p.length) (u : Lab e.length)
    (t : Lab n.length) (v : Lab e.length) :
    extended p n e (.D s u t v) ↔ Total s ∧ Total t ∧ Split u v := by
  simp only [extended, isVx, qv, Bool.and_eq_true, decide_eq_true_eq]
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

private theorem extendedLabelF (h : ParityFacts p n e) (s : Lab p.length) (u : Lab e.length) :
    extended p n e (.F s u) ↔ isF 0 (phi (.F (b := n.length) s u)) = true := by
  rw [extendedF h]
  have range : ∀ z, z = none ∨ fe z = .o false ∨ fe z = .o true := by decide
  simp [phi, isF, fo_range, fo_zero, fe_bot, support_count, range]
  by_cases hz : ∀ i, s i = none
  · have hn : ¬ ∃ i, s i ≠ none := fun ⟨i,hi⟩ => hi (hz i)
    simp [hz, hn]
  · have hn := Classical.not_forall.mp hz
    simp [hz, hn]

private theorem extendedLabelT (h : ParityFacts p n e) (t : Lab n.length) (v : Lab e.length) :
    extended p n e (.T t v) ↔ isT 1 (phi (.T (a := p.length) t v)) = true := by
  rw [extendedT h]
  have nonempty : count t % 2 = 1 → (∀ i, t i = none) → False := by
    intro odd empty
    simp [count, empty] at odd
  have range : ∀ z, z = none ∨ te z = .h false ∨ te z = .h true := by decide
  simp [phi, isT, tn_range, tn_top, te_top, support_count, range]
  intro odd
  exact Or.inl (Classical.not_forall.mp (nonempty odd))

private theorem extendedKind {x : MVx p.length n.length e.length} (h : ParityFacts p n e)
    (hx : extended p n e x) : CMADMAux.HasKind 0 1 false (phi x) (tag x) := by
  cases x with
  | F s u => exact (extendedLabelF h s u).mp hx
  | T t v => exact (extendedLabelT h t v).mp hx
  | D s u t v =>
    obtain ⟨hs,ht,_⟩ := (extendedD h ..).mp hx
    exact labelD hs ht

private theorem extendedTagLe {x y : MVx p.length n.length e.length} (h : ParityFacts p n e)
    (hx : extended p n e x) (hy : extended p n e y) (hl : pLe (phi x) (phi y) = true) :
    tag x ≤ tag y := CMADMAux.kinds_mono h.adm (extendedKind h hx) (extendedKind h hy) hl

private theorem extendedRecover (h : ParityFacts p n e) {x : MVx p.length n.length e.length}
    (hx : extended p n e x) : recover (tag x) (phi x) = x := by
  have po : ∀ s, readW (fo s) = s := by decide
  have no : ∀ s, readW (tn s) = s := by decide
  have ev : ∀ s, BASEMSAux.readO (fe s) = s := by decide
  have eh : ∀ s, BASEMSAux.readH (te s) = s := by decide
  have d₁ : ∀ s t : Option Bool, s.isSome ≠ t.isSome → BASEMSAux.readO (de s t) = s := by decide
  have d₂ : ∀ s t : Option Bool, s.isSome ≠ t.isSome → BASEMSAux.readH (de s t) = t := by decide
  cases x with
  | F s u => simp [recover, tag, phi, po, ev]
  | T t v => simp [recover, tag, phi, no, eh]
  | D s u t v =>
    have hs := ((extendedD h ..).mp hx).2.2
    simp [recover, tag, phi, po, no, fun i => d₁ _ _ (hs i), fun i => d₂ _ _ (hs i)]

private theorem extendedInj (h : ParityFacts p n e) {x y : MVx p.length n.length e.length}
    (hx : extended p n e x) (hy : extended p n e y) (eq : phi x = phi y) : x = y := by
  have refl := (CMADMAux.coordinateOrder ..).le_refl (phi x)
  have tl := extendedTagLe h hx hy (by rwa [← eq])
  have tr := extendedTagLe h hy hx (by rwa [← eq])
  rw [← extendedRecover h hx, ← extendedRecover h hy, le_antisymm tl tr, eq]

private theorem extendedOnto (h : ParityFacts p n e) {y : El p.length n.length e.length}
    (hy : y ∈ famP _ _ _ 0 1 false) :
    ∃ x, extended p n e x ∧ phi x = y := by
  cases y with
  | mk po no pe =>
    simp only [famP, Finset.mem_filter, Finset.mem_univ, true_and, Bool.false_and,
      Bool.or_false, Bool.or_eq_true] at hy
    rcases hy with (hf | hd) | ht
    · let x : MVx p.length n.length e.length := .F (fun i => readW (po i)) (fun i => BASEMSAux.readO (pe i))
      have raw := hf
      simp only [isF, Bool.and_eq_true, decide_eq_true_eq] at raw
      have r₁ : ∀ w, w ≠ .T → fo (readW w) = w := by decide
      have r₂ : ∀ w, (w = .bot ∨ ∃ b, w = .o b) → fe (BASEMSAux.readO w) = w := by decide
      have eq : phi x = .mk po no pe := by
        apply mkEq
        · exact funext fun i => r₁ _ (raw.1.1.1.1 i)
        · exact funext fun i => (raw.1.1.2 i).symm
        · exact funext fun i => r₂ _ (raw.1.2 i)
      exact ⟨x, (extendedLabelF h ..).mpr (eq.symm ▸ hf), eq⟩
    · simp only [isD, Bool.and_eq_true, decide_eq_true_eq] at hd
      have r₁ : ∀ w, (∃ b, w = .s b) → fo (readW w) = w := by decide
      have r₂ : ∀ w, (∃ b, w = .s b) → tn (readW w) = w := by decide
      have r₃ : ∀ w, (∃ b, w = .h b ∨ w = .o b) → de (BASEMSAux.readO w) (BASEMSAux.readH w) = w := by decide
      have sign : ∀ w, (∃ b, w = .s b) → (readW w).isSome = true := by decide
      have sides : ∀ w, (∃ b, w = .h b ∨ w = .o b) → (BASEMSAux.readO w).isSome ≠ (BASEMSAux.readH w).isSome := by decide
      refine ⟨.D (fun i => readW (po i)) (fun i => BASEMSAux.readO (pe i))
        (fun i => readW (no i)) (fun i => BASEMSAux.readH (pe i)), (extendedD h ..).mpr ?_, ?_⟩
      · exact ⟨fun i => sign _ (hd.1.1 i), fun i => sign _ (hd.1.2 i), fun i => sides _ (hd.2 i)⟩
      · exact mkEq (funext fun i => r₁ _ (hd.1.1 i))
          (funext fun i => r₂ _ (hd.1.2 i)) (funext fun i => r₃ _ (hd.2 i))
    · let x : MVx p.length n.length e.length := .T (fun i => readW (no i)) (fun i => BASEMSAux.readH (pe i))
      have raw := ht
      simp only [isT, Bool.and_eq_true, decide_eq_true_eq] at raw
      have r₁ : ∀ w, w ≠ .z → tn (readW w) = w := by decide
      have r₂ : ∀ w, (w = .top ∨ ∃ b, w = .h b) → te (BASEMSAux.readH w) = w := by decide
      have eq : phi x = .mk po no pe := by
        apply mkEq
        · exact funext fun i => (raw.1.1.1.1 i).symm
        · exact funext fun i => r₁ _ (raw.1.1.1.2 i)
        · exact funext fun i => r₂ _ (raw.1.2 i)
      exact ⟨x, (extendedLabelT h ..).mpr (eq.symm ▸ ht), eq⟩

variable {a b c : ℕ}

/-- Comparability graph before undoing the top-edge subdivisions. -/
noncomputable def extendedVerts (p n e : List ℕ) : Finset (MVx p.length n.length e.length) := by
  classical
  exact Finset.univ.filter (extended p n e)

noncomputable def compareV {a b c : ℕ} (x y : MVx a b c) : Bool := by
  classical
  exact decide (Comp x y)

theorem extended_cm (row : Row p n e) :
    CMdim (flag (extendedVerts p n e) compareV) (rowDim p n e) := by
  classical
  have h := parityFacts row
  let P := famP p.length n.length e.length 0 1 false
  let g (y : El p.length n.length e.length) : MVx p.length n.length e.length :=
    if hy : y ∈ P then (extendedOnto h hy).choose else .F (fun _ => none) (fun _ => none)
  have rg {y} (hy : y ∈ P) : extended p n e (g y) ∧ phi (g y) = y := by
    simpa only [g, dif_pos hy] using (extendedOnto h hy).choose_spec
  have target {x : MVx p.length n.length e.length} (hx : extended p n e x) : phi x ∈ P :=
    CMADMAux.mem_famP_iff.mpr ⟨tag x,extendedKind h hx⟩
  let cmp (x y : El p.length n.length e.length) := pLe x y || pLe y x
  have chart : flag P cmp = DeltaP p.length n.length e.length 0 1 false := by
    ext C
    rw [mem_flag, memΔ]
    simp only [Finset.subset_iff,cmp,Bool.or_eq_true]
    constructor
    · rintro ⟨valid,edges⟩
      refine ⟨valid,fun x hx y hy => ?_⟩
      by_cases eq : x = y
      · subst y
        exact Or.inl ((CMADMAux.coordinateOrder ..).le_refl _)
      · exact edges x hx y hy eq
    · exact fun h => ⟨h.1,fun x hx y hy _ => h.2 x hx y hy⟩
  apply flag_chart (T := P) (R := cmp) phi g
  · exact fun x hx => target (Finset.mem_filter.mp hx).2
  · exact fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(rg hy).1⟩
  · exact fun x hx => extendedInj h (rg (target (Finset.mem_filter.mp hx).2)).1
      (Finset.mem_filter.mp hx).2 (rg (target (Finset.mem_filter.mp hx).2)).2
  · exact fun y hy => (rg hy).2
  · intro x hx y hy ne
    simp only [compareV,cmp,bool_decision,Comp,BASEMSAux.Rel,Bool.or_eq_true]
  · rw [chart]
    have odd := row.2.2.2.1
    have eq : (p.length - 1)/2 = p.length/2 := by omega
    unfold rowDim
    rw [eq]
    exact unitProof_CMADM _ _ _ 0 1 false h.adm

/-- The extra equal-level rule, kept separate from coordinate comparability. -/
def Top (p n e : List ℕ) : MVx p.length n.length e.length → MVx p.length n.length e.length → Prop
  | .D s u t v, .D s' u' t' v' =>
      tau p e s u = rk p n e ∧ tau p e s' u' = rk p n e ∧
      (∃ k, p.get k = 1 ∧ s k ≠ s' k ∧ ∀ k', k' ≠ k → s k' = s' k') ∧
      u = u' ∧ t = t' ∧ v = v'
  | _, _ => False

theorem top_symm {x y} (h : Top p n e x y) : Top p n e y x := by
  cases x <;> cases y <;> try contradiction
  obtain ⟨a,b,⟨k,one,ne,rest⟩,u,t,v⟩ := h
  exact ⟨b,a,⟨k,one,ne.symm,fun j hj => (rest j hj).symm⟩,u.symm,t.symm,v.symm⟩

private theorem edgeFF' (h : ParityFacts p n e) (s s' : Lab p.length) (u u' : Lab e.length)
    (ne : MVx.F (b := n.length) s u ≠ .F s' u') :
    adj p n e (.F s u) (.F s' u') = true ↔ Comp (.F (b := n.length) s u) (.F s' u') := by
  have nf : ¬ (s = s' ∧ u = u') := fun ⟨a,b⟩ => ne (a ▸ b ▸ rfl)
  have nr : ¬ (s' = s ∧ u' = u) := fun ⟨a,b⟩ => nf ⟨a.symm,b.symm⟩
  have hf := @nested_ne p e h.pp h.pe s s' u u' nf
  have hr := @nested_ne p e h.pp h.pe s' s u' u nr
  simp only [Comp, relFF, adj, rule, incl, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, levF, Inc] at *
  grind

private theorem edgeTT' (h : ParityFacts p n e) (t t' : Lab n.length) (v v' : Lab e.length)
    (ne : MVx.T (a := p.length) t v ≠ .T t' v') :
    adj p n e (.T t v) (.T t' v') = true ↔ Comp (.T (a := p.length) t v) (.T t' v') := by
  have nf : ¬ (t = t' ∧ v = v') := fun ⟨a,b⟩ => ne (a ▸ b ▸ rfl)
  have nr : ¬ (t' = t ∧ v' = v) := fun ⟨a,b⟩ => nf ⟨a.symm,b.symm⟩
  have hf := @nested_ne n e h.pn h.pe t t' v v' nf
  have hr := @nested_ne n e h.pn h.pe t' t v' v nr
  simp only [Comp, relTT, adj, rule, incl, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, levT, Inc] at *
  grind

private theorem comp_forward' (h : ParityFacts p n e) {x y : MVx p.length n.length e.length}
    (hx : extended p n e x) (hy : extended p n e y) (lt : tag x < tag y) : Comp x y ↔ BASEMSAux.Rel x y :=
  or_iff_left (fun rev => (not_le_of_gt lt) (extendedTagLe h hy hx rev))

private theorem edgeFT' (h : ParityFacts p n e) {s : Lab p.length} {t : Lab n.length} {u v : Lab e.length}
    (hx : extended p n e (.F s u)) (hy : extended p n e (.T t v)) :
    adj p n e (.F s u) (.T t v) = true ↔ Comp (.F s u) (.T t v) := by
  rw [comp_forward' h hx hy (by change (1 : Fin 4) < 3; decide), relFT]
  simp only [adj, rule, Bool.or_false, Bool.and_eq_true, disj, decide_eq_true_eq]
  unfold levF levT rk
  refine and_iff_right_of_imp (fun dis => ?_)
  have := size_apart e u v dis
  have := size_bound p s
  have := size_bound n t
  have := h.sp
  have := h.sn
  have := h.wp s
  have := h.wn t
  have := ((extendedF h ..).mp hx).1
  have := (extendedT h ..).mp hy
  omega

private theorem edgeFD' (h : ParityFacts p n e) {a s : Lab p.length} {u f g : Lab e.length} {t : Lab n.length}
    (hx : extended p n e (.F a u)) (hy : extended p n e (.D s f t g)) :
    adj p n e (.F a u) (.D s f t g) = true ↔ Comp (.F a u) (.D s f t g) := by
  rw [comp_forward' h hx hy (by change (1 : Fin 4) < 2; decide), relFD]
  simp only [adj, rule, Bool.false_or, Bool.and_eq_true, incl, decide_eq_true_eq]
  unfold levF tau
  constructor
  · tauto
  · rintro ⟨hp,he⟩
    refine ⟨⟨?_,hp⟩,he⟩
    have := (size_inc p h.pp _ _ hp).1
    have := (size_inc e h.pe _ _ he).1
    have := total_size p s ((extendedD h ..).mp hy).1
    have := h.sp
    have := h.wp a
    have := ((extendedF h ..).mp hx).1
    omega

private theorem edgeDT' (h : ParityFacts p n e) {s : Lab p.length} {t b : Lab n.length} {f g v : Lab e.length}
    (hx : extended p n e (.D s f t g)) (hy : extended p n e (.T b v)) :
    adj p n e (.D s f t g) (.T b v) = true ↔ Comp (.D s f t g) (.T b v) := by
  obtain ⟨hs,ht,sp⟩ := (extendedD h ..).mp hx
  rw [comp_forward' h hx hy (by change (2 : Fin 4) < 3; decide), relDT _ _ _ _ _ _ sp]
  simp only [adj, rule, Bool.or_false, Bool.and_eq_true, incl, decide_eq_true_eq]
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
    have := (extendedT h ..).mp hy
    omega

private theorem ruleDD' (h : ParityFacts p n e)
    {s s' : Lab p.length} {t t' : Lab n.length} {u u' v v' : Lab e.length}
    (hx : extended p n e (.D s u t v)) (hy : extended p n e (.D s' u' t' v'))
    (ne : MVx.D s u t v ≠ .D s' u' t' v') :
    rule p n e (.D s u t v) (.D s' u' t' v') = true ↔ BASEMSAux.Rel (.D s u t v) (.D s' u' t' v') ∨ Top p n e (.D s u t v) (.D s' u' t' v') := by
  obtain ⟨_,_,sp⟩ := (extendedD h ..).mp hx
  obtain ⟨_,ht',sp'⟩ := (extendedD h ..).mp hy
  rw [relDD _ _ _ _ _ _ _ _ sp sp']
  simp only [rule, Bool.or_eq_true, Bool.and_eq_true, incl, decide_eq_true_eq, Top]
  have regroup (A B C D E F : Prop) : (((((A ∧ B) ∧ C) ∧ D) ∧ E) ∧ F) ↔ (A ∧ B ∧ C ∧ D ∧ E ∧ F) := by tauto
  rw [regroup]
  apply or_congr_left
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

theorem edge_iff (row : Row p n e) {x y} (hx : isVx p n e x = true)
    (hy : isVx p n e y = true) (ne : x ≠ y) :
    adj p n e x y = true ↔ Comp x y ∨ Top p n e x y := by
  have h := parityFacts row
  have ex := extended_of_valid row hx
  have ey := extended_of_valid row hy
  cases x <;> cases y
  · exact (edgeFF' h _ _ _ _ ne).trans (Iff.of_eq (or_false _).symm)
  · exact (edgeFT' h ex ey).trans (Iff.of_eq (or_false _).symm)
  · exact (edgeFD' h ex ey).trans (Iff.of_eq (or_false _).symm)
  · exact (edge_flip (edgeFT' h ey ex)).trans (Iff.of_eq (or_false _).symm)
  · exact (edgeTT' h _ _ _ _ ne).trans (Iff.of_eq (or_false _).symm)
  · exact (edge_flip (edgeDT' h ey ex)).trans (Iff.of_eq (or_false _).symm)
  · exact (edge_flip (edgeFD' h ey ex)).trans (Iff.of_eq (or_false _).symm)
  · exact (edgeDT' h ex ey).trans (Iff.of_eq (or_false _).symm)
  · simp only [adj,Bool.or_eq_true,ruleDD' h ex ey ne,ruleDD' h ey ex ne.symm,Comp]
    constructor
    · rintro ((h|h)|(h|h))
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (top_symm h)
    · rintro ((h|h)|h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr h)

private theorem dummyRow (row : Row p n e) : IsMSRow [1] [1,1] e :=
  ⟨by simp, by simp, row.2.2.1, rfl, rfl, by decide⟩

theorem deletedRow {I : Items e} (D : Deletion e I) (hr : Row p n e) : Row p n D.lengths := by
  exact ⟨hr.1, hr.2.1, (D.row (dummyRow hr)).2.2.1, hr.2.2.2⟩

theorem deletedRow0 {I : Items e} (D : Deletion e I) (hr : IsMS0Row p e)
    {a : Fin (rk p [] e+1)} (ha : QVx.C a I ∈ qverts p [] e) : IsMS0Row p D.lengths := by
  have h := deletedRow D (row0 hr)
  have ⟨odd,_,_,last,_⟩ := cap_facts.mp ha
  have nr := MSQAux.rank_delete (p := p) (n := []) D
  exact ⟨hr.1,h.2.2.1,hr.2.2.1, by unfold beta at last; omega⟩

theorem pos_expand' {I : Items e} (row : Row p n e) (D : Deletion e I) (b : Bool)
    (x : MVx p.length n.length D.lengths.length) :
    pos p n e (expandN D b x) = pos p n D.lengths x + (if b then capU e I else 0) := by
  have nr := rank_delete (p := p) (n := n) D
  cases x with
  | F s u =>
    simp only [expandN,pos,levF,expand_size]; omega
  | T t v =>
    have sp := (parityFacts row).sp
    have bt := BASEMSAux.size_bound n t
    have bv := BASEMSAux.size_bound D.lengths v
    have sumEq := D.total
    cases b <;> simp [expandN,pos,levT,expand_size,rk] <;> omega
  | D s u t v =>
    simp only [expandN,pos,tau,expand_size]; omega

theorem pos_inflate' {I : Items e} (row : Row p n e) (D : Deletion e I) (a : ℕ)
    (x : MVx p.length n.length D.lengths.length) :
    pos p n e (inflateN D a x) = inflatePos a (capU e I) (pos p n D.lengths x) := by
  rw [inflateN,pos_expand' row]
  by_cases h : pos p n D.lengths x ≤ a
  · simp [inflatePos,h,h.not_gt]
  · simp [inflatePos,h,Nat.lt_of_not_ge h]

theorem valid_inflate' {I : Items e} (row : Row p n e) (D : Deletion e I)
    {a : Fin (rk p n e + 1)} (ha : QVx.C a I ∈ qverts p n e)
    (x : MVx p.length n.length D.lengths.length) (hx : isVx p n D.lengths x = true) :
    isVx p n e (inflateN D a.val x) = true := by
  have small := parityFacts (deletedRow D row)
  have large := parityFacts row
  cases x with
  | F s u =>
    have src := (validF_iff (deletedRow D row) s u).mp hx
    apply (validF_iff row ..).mpr
    obtain ⟨par,non⟩ := src.1
    refine ⟨⟨par,fun ⟨hp,he⟩ => non ⟨hp,fun j => ?_⟩⟩,?_⟩
    · simpa only [D.extend_kept] using he (D.keep j)
    · have bound := src.2
      have w := pos_inflate' row D a.val (.F s u)
      have r := rank_delete (p := p) (n := n) D
      change levF p e s _ = inflatePos a.val _ (levF p D.lengths s u) at w
      unfold inflatePos at w
      split at w <;> omega
  | T t v => exact (extendedT large ..).mpr ((extendedT small ..).mp hx)
  | D s u t v =>
    obtain ⟨ts,tt,sp⟩ := (extendedD small ..).mp hx
    apply (extendedD large ..).mpr
    refine ⟨ts,tt,(D.forall_coords _).mpr ⟨?_,?_⟩⟩
    · intro j
      simp only [D.extend_kept]
      exact sp j
    · intro i hi
      rw [D.extend_removed _ _ hi,D.extend_removed _ _ hi]
      cases b : decide (a.val < pos p n D.lengths (.D s u t v)) <;>
        simp [pad,b,Option.isSome_iff_ne_none,hi]

open BASEMSAux L40ADM

theorem pos_mono' (row : Row p n e) {x y : MVx p.length n.length e.length}
    (hx : isVx p n e x = true) (hy : isVx p n e y = true) (rel : BASEMSAux.Rel x y) :
    pos p n e x ≤ pos p n e y := by
  have rf := parityFacts row
  have tags := extendedTagLe rf (extended_of_valid row hx) (extended_of_valid row hy) rel
  have edgeif (h : x ≠ y) := (edge_iff row hx hy h).mpr (Or.inl (Or.inl rel))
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
    have h := (relDD _ _ _ _ _ _ _ _ ((extendedD rf ..).mp hx).2.2 ((extendedD rf ..).mp hy).2.2).mp rel
    exact Nat.add_le_add (size_inc p rf.pp s s' h.1.1).1 (size_inc e rf.pe u u' h.1.2).1

theorem rel_inflate' {I : Items e} (row : Row p n e) (D : Deletion e I) (a : ℕ)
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
    have rank := pos_mono' (deletedRow D row) hx hy rel
    intro i hi
    obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp hi
    rw [inflate_fill_coord D a x hz,inflate_fill_coord D a y hz]
    apply fill_mono
    · cases x
      · exact le_refl (1 : Fin 4)
      · exact (by decide : (1 : Fin 4) ≤ 3)
      · exact (by decide : (1 : Fin 4) ≤ 2)
    · exact extendedTagLe (parityFacts (deletedRow D row)) (extended_of_valid (deletedRow D row) hx) (extended_of_valid (deletedRow D row) hy) rel
    · simp only [decide_eq_true_eq]; omega

theorem top_inflate {I : Items e} (row : Row p n e) (D : Deletion e I)
    {a : Fin (rk p n e + 1)} (ha : QVx.C a I ∈ qverts p n e)
    (x y : MVx p.length n.length D.lengths.length) :
    Top p n e (inflateN D a x) (inflateN D a y) ↔ Top p n D.lengths x y := by
  have nr := rank_delete (p := p) (n := n) D
  have bound := (cap_facts.mp ha).2.2.2.1
  unfold beta at bound
  have lt : a.val < rk p n D.lengths := by omega
  have mx : inflatePos a (capU e I) (rk p n D.lengths) = rk p n e := by
    rw [inflatePos,if_neg lt.not_ge,nr]
  have atTop (v : MVx p.length n.length D.lengths.length) :
      pos p n e (inflateN D a v) = rk p n e ↔ pos p n D.lengths v = rk p n D.lengths := by
    rw [pos_inflate' row]
    exact (Iff.of_eq (congrArg (fun z => inflatePos a.val (capU e I) (pos p n D.lengths v) = z) mx.symm)).trans
      (inflate_eq ..)
  have readEq {α : Type} {f g : Fin D.lengths.length → α} {z w : Fin e.length → α}
      (h : D.extend f z = D.extend g w) : f = g := by
    simpa only [D.read_extend] using congrArg D.read h
  cases x <;> cases y <;> try exact Iff.rfl
  case D.D s u t v s' u' t' v' =>
    have b₁ := atTop (.D s u t v)
    have b₂ := atTop (.D s' u' t' v')
    constructor
    · rintro ⟨h₁,h₂,k,i,j,l⟩
      exact ⟨b₁.mp h₁,b₂.mp h₂,k,readEq i,j,readEq l⟩
    · rintro ⟨h₁,h₂,k,rfl,rfl,rfl⟩
      have side : decide (a.val < pos p n D.lengths (.D s' u t v)) =
          decide (a.val < pos p n D.lengths (.D s u t v)) := by
        change decide (a.val < tau p D.lengths s' u) = decide (a.val < tau p D.lengths s u)
        rw [h₁,h₂]
      exact ⟨b₁.mpr h₁,b₂.mpr h₂,k,by simp only [side],rfl,by simp only [side]⟩

theorem edge_inflate' {I : Items e} (row : Row p n e) (D : Deletion e I)
    {a : Fin (rk p n e + 1)} (ha : QVx.C a I ∈ qverts p n e)
    {x y : MVx p.length n.length D.lengths.length}
    (hx : isVx p n D.lengths x = true) (hy : isVx p n D.lengths y = true) (ne : x ≠ y) :
    adj p n e (inflateN D a x) (inflateN D a y) = true ↔ adj p n D.lengths x y = true := by
  have bigNe : inflateN D a x ≠ inflateN D a y := fun h => ne
    (by simpa only [read_inflate] using congrArg (readN D) h)
  rw [edge_iff row (valid_inflate' row D ha x hx) (valid_inflate' row D ha y hy) bigNe,
    edge_iff (deletedRow D row) hx hy ne]
  exact or_congr (or_congr (rel_inflate' row D a hx hy) (rel_inflate' row D a hy hx))
    (top_inflate row D ha x y)

theorem capN_chart' {I : Items e} (row : Row p n e) (D : Deletion e I) (a : ℕ)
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
    have split := ((extendedD (parityFacts row) ..).mp valid).2.2
    have h₁ := dual split Prod.fst
    have h₂ := dual (f := v) (g := u) (fun i => (split i).symm) Prod.snd
    simp only [leftOK,rightOK,decide_eq_true_eq,orientIn,halfIn,
      Bool.exists_bool,sideCondition,pos,beta,readN,expandN,MVx.D.injEq,agrees] at *
    simp at *
    tauto

theorem read_valid_of_chart' {I : Items e} (row : Row p n e) (D : Deletion e I)
    {a : ℕ} (bound : a + 2 ≤ rk p n D.lengths) {b} {x : MVx p.length n.length e.length} (valid : isVx p n e x = true)
    (side : sideCondition a (capU e I) (pos p n e x) b) (eq : expandN D b (readN D x) = x) :
    isVx p n D.lengths (readN D x) = true := by
  have small := parityFacts (deletedRow D row)
  have big := parityFacts row
  have wt := pos_expand' row D b (readN D x)
  rw [eq] at wt
  cases x with
  | F s u =>
    have massEven : capU e I % 2 = 0 := by rw [capU_mass]; exact mass_even (dummyRow row) _
    have nr := rank_delete (p := p) (n := n) D
    change levF p e s u = levF p D.lengths s (D.read u) + _ at wt
    change sideCondition a _ (levF p e s u) b at side
    simp only [readN,isVx,qv,Bool.and_eq_true,decide_eq_true_eq] at valid ⊢
    cases b <;> simp [sideCondition] at wt side <;> omega
  | T t v => exact (extendedT small ..).mpr ((extendedT big ..).mp valid)
  | D s u t v =>
    obtain ⟨ts,tt,sp⟩ := (extendedD big ..).mp valid
    exact (extendedD small ..).mpr ⟨ts,tt,fun j => sp (D.keep j)⟩

theorem noncap_preimage' {I : Items e} (row : Row p n e) (D : Deletion e I)
    (a : ℕ) (bound : a + 2 ≤ rk p n D.lengths) (x : MVx p.length n.length e.length) (valid : isVx p n e x = true)
    (edge : capN p n e a I x = true) :
    isVx p n D.lengths (readN D x) = true ∧ inflateN D a (readN D x) = x := by
  obtain ⟨b,sc,eq⟩ := (capN_chart' row D a x valid).mp edge
  refine ⟨read_valid_of_chart' row D bound valid sc eq,?_⟩
  have wt := pos_expand' row D b (readN D x)
  rw [eq] at wt
  have side : decide (a < pos p n D.lengths (readN D x)) = b := by
    cases b <;> simp [sideCondition] at wt sc ⊢ <;> omega
  simpa only [inflateN,side] using eq

theorem noncap_image' {I : Items e} (row : Row p n e) (D : Deletion e I)
    {a : Fin (rk p n e + 1)} (ha : QVx.C a I ∈ qverts p n e) (y : MVx p.length n.length D.lengths.length)
    (hy : isVx p n D.lengths y = true) : capN p n e a I (inflateN D a y) = true := by
  apply (capN_chart' row D a _ (valid_inflate' row D ha y hy)).mpr
  refine ⟨decide (a.val < pos p n D.lengths y),?_,by rw [read_inflate]⟩
  rw [pos_inflate' row]
  have odd := (pos_odd hy).1
  have ao := (cap_facts.mp ha).1
  by_cases left : pos p n D.lengths y ≤ a.val
  · simp [sideCondition,inflatePos,left,left.not_gt]
  · have right : a.val < pos p n D.lengths y := by omega
    simp [sideCondition,inflatePos,left,right]; omega

theorem lift_mem_outer' {I : Items e} (row : Row p n e) (D : Deletion e I)
    {a : Fin (rk p n e+1)} (ha : QVx.C a I ∈ qverts p n e)
    {x : Vertex p n D.lengths} (hx : x ∈ prefixVerts p n D.lengths a) :
    liftVertex D a x ∈ outerVerts a I := by
  obtain ⟨small,earlier⟩ := mem_prefix.mp hx
  cases x with
  | N v => exact outer_N.mpr ⟨valid_inflate' row D ha v (mem_qv.mp small),noncap_image' row D ha v (mem_qv.mp small)⟩
  | C b J =>
    have ba : b.val < a.val := of_decide_eq_true earlier
    have rank := rank_delete (p := p) (n := n) D
    obtain ⟨bo,bb,eo,eb,wide⟩ := cap_facts.mp small
    obtain ⟨ao,_,_,_,_⟩ := cap_facts.mp ha
    have ev : capU e I % 2 = 0 := by rw [capU_mass]; exact mass_even (dummyRow row) _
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

theorem cap_preimage' {I : Items e} (row : Row p n e) (D : Deletion e I)
    {a b : Fin (rk p n e+1)} (ha : QVx.C a I ∈ qverts p n e) {J : Items e}
    (hx : QVx.C b J ∈ outerVerts a I) : ∃ x ∈ prefixVerts p n D.lengths a.val, liftVertex D a.val x = .C b J := by
  obtain ⟨hb,early,side,sc,agree⟩ := (outer_C ha D).mp hx
  have weight := capU_expand D side (D.read J)
  rw [agree] at weight
  have rank := rank_delete (p := p) (n := n) D
  obtain ⟨ao,_,_,ae,_⟩ := cap_facts.mp ha
  obtain ⟨bo,_,eo,be,wide⟩ := cap_facts.mp hb
  have ev : capU e I % 2 = 0 := by rw [capU_mass]; exact mass_even (dummyRow row) _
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

theorem capN_lift' {I : Items e} (row : Row p n e) (D : Deletion e I) {a b : ℕ} (ba : b < a)
    (J : Items D.lengths) (x : MVx p.length n.length D.lengths.length) :
    capN p n e b (upItems D a b J) (inflateN D a x) = true ↔ capN p n D.lengths b J x = true := by
  have fixed : inflatePos a (capU e I) b = b := if_pos ba.le
  have leB (q : ℕ) : inflatePos a (capU e I) q ≤ b ↔ q ≤ b := by
    simpa only [fixed] using inflate_le a (capU e I) q b
  rw [capN_lr,capN_lr,pos_inflate' row,end_expand,leB,inflate_le]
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

theorem lift_edge' {I : Items e} (row : Row p n e) (D : Deletion e I)
    {a : Fin (rk p n e+1)} (ha : QVx.C a I ∈ qverts p n e)
    {x y : Vertex p n D.lengths} (hx : x ∈ prefixVerts p n D.lengths a.val)
    (hy : y ∈ prefixVerts p n D.lengths a.val) (ne : x ≠ y) :
    qadj p n e (liftVertex D a.val x) (liftVertex D a.val y) = true ↔ qadj p n D.lengths x y = true := by
  obtain ⟨xv,xb⟩ := mem_prefix.mp hx
  obtain ⟨yv,yb⟩ := mem_prefix.mp hy
  cases x <;> cases y
  case N.N => exact edge_inflate' row D ha (mem_qv.mp xv) (mem_qv.mp yv) (fun h => ne (congrArg QVx.N h))
  case N.C => exact capN_lift' row D (of_decide_eq_true yb) _ _
  case C.N => exact capN_lift' row D (of_decide_eq_true xb) _ _
  case C.C => exact capcap_lift D (of_decide_eq_true xb) (of_decide_eq_true yb) _ _

theorem inner_encode' (row : Row p n e) {a : Fin (rk p n e + 1)} {I : Items e}
    (ha : QVx.C a I ∈ qverts p n e) {S : Finset (Fin e.length)} (hs : S ∈ properSupport (support I)) :
    QVx.C a (restrictI I S) ∈ innerVerts a I := by
  obtain ⟨non,ss⟩ := mem_proper.mp hs
  have m := mass_strict (dummyRow row) ss
  have sm := width_restrict ss.le
  have wm := capU_mass I
  have even := mass_even (dummyRow row) S
  have positive := mass_strict (dummyRow row) (Finset.empty_ssubset.mpr non)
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

theorem common_start' {a : ℕ} {I : Items e} {S T : Finset (Fin e.length)} (row : Row p n e)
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
    · have m := mass_strict (dummyRow row) (Finset.ssubset_iff_subset_ne.mpr ⟨h,ne⟩)
      exact Or.inr (Or.inl ⟨le_rfl,by omega,Or.inr (by omega),h⟩)
    · have m := mass_strict (dummyRow row) (Finset.ssubset_iff_subset_ne.mpr ⟨h,ne.symm⟩)
      exact Or.inl ⟨le_rfl,by omega,Or.inr (by omega),h⟩

theorem inner_cm' (row : Row p n e) {a : Fin (rk p n e + 1)} {I : Items e}
    (ha : QVx.C a I ∈ qverts p n e) :
    CMdim (flag (innerVerts a I) (qadj p n e)) ((support I).card - 2 : ℤ) := by
  let g (S) : Vertex p n e := .C a (restrictI I S)
  apply @flag_chart _ _ _ _ (CMADMAux.enumOrder _) _ _ (properSupport (support I)) _ compSupport
    vSupport g _ _ _ _ _ _ (boolean_cm _ (cap_support_nonempty ha))
  · exact fun x hx => (inner_decode ha hx).1
  · exact fun S hs => inner_encode' row ha hs
  · exact fun x hx => (inner_decode ha hx).2.symm
  · exact fun S hs => support_restrict (mem_proper.mp hs).2.le
  · intro x hx y hy ne
    obtain ⟨sx,ex⟩ := inner_decode ha hx
    obtain ⟨sy,ey⟩ := inner_decode ha hy
    have ns : vSupport x ≠ vSupport y := fun eq => ne (ex.trans ((congrArg g eq).trans ey.symm))
    conv_lhs => rw [ex,ey]
    exact (common_start' row (mem_proper.mp sx).2.le (mem_proper.mp sy).2.le ns).trans
      ⟨decide_eq_true,of_decide_eq_true⟩

theorem base_of_nms {p n e : List ℕ} (h : CMdim (NMS p n e) (rowDim p n e)) :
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
    exact h

theorem stage_from_base {p n e} (base : CMdim (NMS p n e) (rowDim p n e))
    (factors : ∀ (a : Fin (rk p n e + 1)) (I : Items e), QVx.C a I ∈ qverts p n e →
      CMdim (flag (innerVerts a I) (qadj p n e)) ((support I).card - 2 : ℤ) ∧
      CMdim (flag (outerVerts a I) (qadj p n e)) (rowDim p n e - (support I).card))
    (S : Finset (Vertex p n e)) (hs : Initial (baseVerts p n e) (qverts p n e) capRank S) :
    CMdim (flag S (qadj p n e)) (rowDim p n e) := by
  classical
  apply sweep (base_of_nms base) (rank_ties p n e) _ S hs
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

theorem outer_collapse0 {p e} (row : IsMS0Row p e)
    (ih : ∀ t : List ℕ, t.length < e.length → IsMS0Row p t → Stages p [] t)
    {a : Fin (rk p [] e + 1)} {I : Items e} (ha : QVx.C a I ∈ qverts p [] e) :
    CMdim (flag (outerVerts a I) (qadj p [] e)) (rowDim p [] e - (support I).card) := by
  classical
  let D := deleteSupport I
  let U := outerVerts a I
  let T := prefixVerts p [] D.lengths a.val
  let g := liftVertex (p := p) (n := []) D a.val
  have surj : ∀ x ∈ U, ∃ y ∈ T, g y = x := by
    intro x hx
    cases x with
    | N x =>
      obtain ⟨xv,adj⟩ := outer_N.mp hx
      obtain ⟨sv,eq⟩ := noncap_preimage' (row0 row) D a.val (by
        have w := rank_delete (p := p) (n := []) D
        have bound := (cap_facts.mp ha).2.2.2.1
        unfold beta at bound
        omega) x xv adj
      exact ⟨.N (readN D x),mem_prefix.mpr ⟨mem_qv.mpr sv,rfl⟩,congrArg QVx.N eq⟩
    | C b J => exact cap_preimage' (row0 row) D ha hx
  let f (x : Vertex p [] e) : Vertex p [] D.lengths :=
    if h : x ∈ U then (surj x h).choose else .N (.F (fun _ => none) (fun _ => none))
  have fg {x} (h : x ∈ U) : f x ∈ T ∧ g (f x) = x := by simpa [f,h] using (surj x h).choose_spec
  have back (x) (h : x ∈ T) : g x ∈ U := lift_mem_outer' (row0 row) D ha h
  have card := D.card
  have non := Finset.card_pos.mpr (cap_support_nonempty ha)
  have cm := ih D.lengths (by omega) (deletedRow0 D row ha) T (prefix_initial ..)
  have dimEq : rowDim p [] e - (support I).card = rowDim p [] D.lengths := by unfold rowDim; omega
  rw [dimEq]
  apply flag_chart f g (fun _ h => (fg h).1) back (fun _ h => (fg h).2)
    (fun x hx => lift_inj D a.val ((fg (back x hx)).2)) _ cm
  intro x hx y hy ne
  have xn := fg hx
  have yn := fg hy
  have nq : f x ≠ f y := fun eq => ne (xn.2.symm.trans ((congrArg g eq).trans yn.2))
  have edges : qadj p [] e (g (f x)) (g (f y)) = true ↔ qadj p [] D.lengths (f x) (f y) = true :=
    lift_edge' (row0 row) D ha xn.1 yn.1 nq
  rwa [xn.2,yn.2] at edges

theorem stages0 (base : ∀ p e, IsMS0Row p e → CMdim (NMS p [] e) (rowDim p [] e))
    {p e : List ℕ} (row : IsMS0Row p e) : Stages p [] e := by
  intro S hs
  apply stage_from_base (base p e row) _ S hs
  intro a I ha
  exact ⟨inner_cm' (row0 row) ha,outer_collapse0 row (fun t ht hr => stages0 base (e := t) hr) ha⟩
termination_by e.length

theorem unit_of_base (base : ∀ p e, IsMS0Row p e → CMdim (NMS p [] e) (rowDim p [] e)) :
    MSQ0 := by
  intro p e row
  rw [← flag_qms]
  simpa [CMdim,rowDim] using stages0 base row _ ⟨Finset.filter_subset ..,Finset.Subset.rfl,fun _ _ _ _ h _ => h⟩

section Stellar
open Finset F1 F10
variable {V : Type} [LinearOrder V] {K : Finset (Finset V)} {τ s : Finset V} {y v : V}

private theorem stellar_insert (hc : IsComplex K) (ht : τ ∈ K) (fresh : ∀ S ∈ K, y ∉ S)
    (S : Finset V) (hy : y ∉ S) :
    insert y S ∈ stellar K τ y ↔ ¬ τ ⊆ S ∧ S ∪ τ ∈ K := by
  constructor
  · intro face
    have m := Glueing.not_subset_erase (mem_stellar K τ y) ht fresh _ face
    rw [erase_insert hy] at m
    exact ⟨m.1,m.2.mpr (Or.inl (fun h => fresh _ h (mem_insert_self ..)))⟩
  · rintro ⟨miss,whole⟩
    apply (mem_stellar ..).mpr
    right
    refine ⟨S ∩ τ,Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right,?_⟩,S \ τ,?_,?_⟩
    · intro eq
      apply miss
      exact eq ▸ (show S ∩ τ ⊆ S from inter_subset_left)
    · apply (F1.Sphere.mem_link ..).mpr
      exact ⟨hc.2 _ whole _ (sdiff_subset.trans subset_union_left),sdiff_disjoint,
        by simpa only [sdiff_union_self_eq_union] using whole⟩
    · rw [Glueing.inter_union_sdiff' τ S]

def replacement (s : Finset V) (v y : V) := insert y (s.erase v)

private theorem replacement_face (hc : IsComplex K) (ht : τ ∈ K) (fresh : ∀ S ∈ K, y ∉ S)
    (hs : s ∈ K) (sub : τ ⊆ s) (hv : v ∈ τ) : replacement s v y ∈ stellar K τ y := by
  apply (stellar_insert hc ht fresh _ (fun h => fresh _ hs (mem_of_mem_erase h))).mpr
  constructor
  · exact fun h => notMem_erase v s (h hv)
  · exact hc.2 _ hs _ (union_subset (erase_subset ..) sub)

theorem stellar_dim (hc : IsComplex K) (ht : τ ∈ K) (nt : τ.Nonempty)
    (fresh : ∀ S ∈ K, y ∉ S) : dim (stellar K τ y) = dim K := by
  classical
  suffices h : (stellar K τ y).sup card = K.sup card by simp only [dim,h]
  apply le_antisymm <;> apply Finset.sup_le
  · intro C hC
    rcases (mem_stellar ..).mp hC with ⟨old,_⟩ | ⟨A,ss,B,lk,rfl⟩
    · exact Finset.le_sup old
    · obtain ⟨v,vt,va⟩ := exists_of_ssubset ss
      obtain ⟨_,dis,whole⟩ := (F1.Sphere.mem_link ..).mp lk
      have vb : v ∉ B := fun h => disjoint_left.mp dis h vt
      have vab : v ∉ A ∪ B := by simp [va,vb]
      have incl : insert v (A ∪ B) ⊆ B ∪ τ := insert_subset (mem_union_right _ vt)
        (union_subset (ss.le.trans subset_union_right) subset_union_left)
      have c := card_le_card incl
      rw [card_insert_of_notMem vab] at c
      exact (card_insert_le ..).trans (c.trans (Finset.le_sup whole))
  · intro C hC
    by_cases sub : τ ⊆ C
    · obtain ⟨v,hv⟩ := nt
      have h := replacement_face hc ht fresh hC sub hv
      have c := Finset.le_sup (f := card) h
      have no : y ∉ C.erase v := fun k => fresh _ hC (mem_of_mem_erase k)
      simpa only [replacement,card_insert_of_notMem no,card_erase_add_one (sub hv)] using c
    · exact Finset.le_sup ((mem_stellar ..).mpr (Or.inl ⟨hC,sub⟩))

private theorem replacement_link (hc : IsComplex K) (ht : τ ∈ K) (fresh : ∀ S ∈ K, y ∉ S)
    (hs : s ∈ K) (sub : τ ⊆ s) (hv : v ∈ τ) :
    link (stellar K τ y) (replacement s v y) = link K s := by
  classical
  have ys := fresh _ hs
  have vs := sub hv
  have yv : y ≠ v := fun e => ys (e ▸ vs)
  ext t
  constructor
  · intro h
    obtain ⟨_,dis,face⟩ := (F1.Sphere.mem_link ..).mp h
    have yt : y ∉ t := fun k => disjoint_left.mp dis k (mem_insert_self ..)
    have yts : y ∉ t ∪ s.erase v := by simp [yt,ys]
    rw [replacement,union_insert] at face
    obtain ⟨miss,whole⟩ := (stellar_insert hc ht fresh _ yts).mp face
    have vt : v ∉ t := by
      intro h
      apply miss
      intro u hu
      by_cases eq : u = v
      · exact mem_union_left _ (eq ▸ h)
      · exact mem_union_right _ (mem_erase.mpr ⟨eq,sub hu⟩)
    have ds : Disjoint t s := disjoint_left.mpr fun u ut us =>
      disjoint_left.mp dis ut (mem_insert_of_mem (mem_erase.mpr ⟨fun eq => vt (eq ▸ ut),us⟩))
    have wh : t ∪ s ∈ K := hc.2 _ whole _ (by
      intro u hu
      rcases mem_union.mp hu with k|k
      · exact mem_union_left _ (mem_union_left _ k)
      · by_cases eq : u = v
        · exact mem_union_right _ (eq ▸ hv)
        · exact mem_union_left _ (mem_union_right _ (mem_erase.mpr ⟨eq,k⟩)))
    exact (F1.Sphere.mem_link ..).mpr ⟨hc.2 _ wh _ subset_union_left,ds,wh⟩
  · intro h
    obtain ⟨tK,dis,whole⟩ := (F1.Sphere.mem_link ..).mp h
    have yt := fresh _ tK
    have vt : v ∉ t := fun k => disjoint_left.mp dis k vs
    have move : replacement (t ∪ s) v y = t ∪ replacement s v y := by
      ext u
      simp only [replacement,mem_union,mem_erase,mem_insert]
      by_cases eq : u = v <;> grind
    have face := replacement_face hc ht fresh whole (sub.trans subset_union_right) hv
    rw [move] at face
    have sc := stellar_isComplex K τ y hc ht ⟨v,hv⟩ fresh
    apply (F1.Sphere.mem_link ..).mpr
    refine ⟨sc.2 _ face _ subset_union_left,disjoint_left.mpr ?_,face⟩
    intro u ut us
    rcases mem_insert.mp us with eq | k
    · exact yt (eq ▸ ut)
    · exact disjoint_left.mp dis ut (mem_of_mem_erase k)

/-- Descent of purity, integral Cohen–Macaulayness and dimension through a stellar subdivision. -/
theorem unsub [Fintype V] {d : ℤ} (hc : IsComplex K) (ht : τ ∈ K) (nt : τ.Nonempty)
    (fresh : ∀ S ∈ K, y ∉ S) (cm : CMdim (stellar K τ y) d) : CMdim K d := by
  have hcm : IsCM K := by
    refine ⟨hc,fun s hs i hi => ?_⟩
    by_cases inside : τ ⊆ s
    · obtain ⟨v,hv⟩ := nt
      have face := replacement_face hc ht fresh hs inside hv
      have eq := replacement_link hc ht fresh hs inside hv
      rw [← eq] at hi ⊢
      exact cm.2.1.2 _ face i hi
    · have face := (mem_stellar K τ y s).mpr (Or.inl ⟨hs,inside⟩)
      have old := Links.linkOld_of (fun _ _ => mem_stellar) V K τ y hc ht nt fresh s face (fresh s hs)
      by_cases whole : s ∪ τ ∈ K
      · obtain ⟨eq,cut,ne,fr⟩ := old.2.2.2 whole
        have lc := F1.Sphere.isComplex_link K s hc hs
        have dims := stellar_dim lc cut ne fr
        have van := cm.2.1.2 s face i (by rw [eq,dims]; exact hi)
        rw [eq] at van
        obtain ⟨iso⟩ := Glueing.stellarHomology_of_mem (mem_stellar _ _ _) lc cut ne fr i
        letI := van
        exact iso.symm.injective.subsingleton
      · have eq := old.2.2.1 whole
        rw [← eq] at hi ⊢
        exact cm.2.1.2 _ face i hi
  exact ⟨F10.isPure_of_isCM K hcm,hcm,(stellar_dim hc ht nt fresh).symm.trans cm.2.2⟩

end Stellar

section TopCoordinates

abbrev V0 (p e : List ℕ) := MVx p.length 0 e.length
private abbrev emptyLab (k : ℕ) : Lab k := fun _ => none
def complete {m : ℕ} (s : Lab m) (b : Bool) : Lab m := fun i => some ((s i).getD b)
private def eraseCoord {m : ℕ} (s : Lab m) (k : Fin m) : Lab m := fun i => if i = k then none else s i

private theorem complete_at {m : ℕ} (s : Lab m) (b) {i} (hi : s i ≠ none) :
    complete s b i = s i := by cases v : s i <;> simp_all [complete]

private theorem size_total_iff (l : List ℕ) (pos : Pos l) (s : Lab l.length) :
    lsize l s = l.sum ↔ Total s := by
  constructor
  · intro eq
    have full : Total (complete s false) := fun _ => rfl
    have inc : Inc s (complete s false) := fun i => by
      by_cases z : s i = none
      · exact Or.inl z
      · exact Or.inr (complete_at s false z).symm
    have same := (size_inc l pos _ _ inc).2 (eq.trans (total_size l _ full).symm)
    rwa [same]
  · exact total_size l s

private theorem omit_size (l : List ℕ) (s : Lab l.length) (k) (ht : Total s) :
    lsize l (eraseCoord s k) + l.get k = l.sum := by
  have z := total_size l s ht
  simp only [lsize,ht,ite_true] at z
  let f (i : Fin l.length) := if ((eraseCoord s k) i).isSome then l.get i else 0
  have atK : f k = 0 := by simp [f,eraseCoord]
  have off : (∑ i ∈ Finset.univ.erase k, f i) = ∑ i ∈ Finset.univ.erase k, l.get i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [f,eraseCoord,(Finset.mem_erase.mp hi).1,ht i]
  have a := Finset.sum_erase_add Finset.univ f (Finset.mem_univ k)
  have b := Finset.sum_erase_add Finset.univ (fun i => l.get i) (Finset.mem_univ k)
  rw [atK,add_zero,off] at a
  change (∑ i, f i) + l.get k = _
  omega

private theorem one_missing (l : List ℕ) (pos : Pos l) (s : Lab l.length)
    (size : lsize l s + 1 = l.sum) :
    ∃ k, l.get k = 1 ∧ s k = none ∧ ∀ j, j ≠ k → s j ≠ none := by
  have missing : ∃ k, s k = none := by
    by_contra! full
    have tot := total_size l s (fun i => Option.isSome_iff_ne_none.mpr (full i))
    omega
  obtain ⟨k,hk⟩ := missing
  let u := complete s false
  have full : Total u := fun _ => rfl
  have m := omit_size l u k full
  have inc : Inc s (eraseCoord u k) := by
    intro j
    by_cases hz : s j = none
    · exact Or.inl hz
    · have ne : j ≠ k := fun eq => hz (eq ▸ hk)
      exact Or.inr (by simpa [eraseCoord,ne,u] using (complete_at s false hz).symm)
  have ⟨le,inj⟩ := size_inc l pos _ _ inc
  have positive := pos _ (List.get_mem l k)
  have eq := inj (by omega)
  refine ⟨k,by omega,hk,fun j hj => ?_⟩
  rw [eq]
  simp [eraseCoord,hj,u,complete]

private def Center (p e : List ℕ) (z : V0 p e) : Prop :=
  extended p [] e z ∧ ¬ isVx p [] e z = true

def endpoint {a c : ℕ} : MVx a 0 c → Bool → MVx a 0 c
  | .F s u,b => .D (complete s b) u (emptyLab 0) (emptyLab c)
  | z,_ => z

private theorem centerF (row : IsMS0Row p e) (s : Lab p.length) (u : Lab e.length) :
    Center p e (.F s u) ↔ Total u ∧ ∃ k, p.get k = 1 ∧ s k = none ∧ ∀ i, i ≠ k → s i ≠ none := by
  have h := parityFacts (row0 row)
  have ps := size_bound p s
  have es := size_bound e u
  have sp := h.sp
  have ep := h.se
  have wp := h.wp s
  have we := h.wev u
  have lower := row.2.2.2
  simp only [rk,List.sum_nil,Nat.add_zero] at lower
  rw [Center,validF_iff (row0 row)]
  change (_ ∧ _) ∧ ¬ ((_ ∧ _) ∧ levF p e s u + 1 ≤ rk p [] e) ↔ _
  simp only [levF,rk,List.sum_nil,Nat.add_zero]
  constructor
  · rintro ⟨⟨par,non⟩,no⟩
    have z : ¬ lsize p s + lsize e u + 1 + 1 ≤ p.sum + e.sum := fun h => no ⟨⟨par,non⟩,h⟩
    exact ⟨(size_total_iff e h.pe u).mp (by omega),one_missing p h.pp s (by omega)⟩
  · rintro ⟨fu,k,one,missing,rest⟩
    have full : Total (complete s false) := fun _ => rfl
    have eq : eraseCoord (complete s false) k = s := by
      funext i
      by_cases v : i = k
      · subst i; simp [eraseCoord,missing]
      · simpa [eraseCoord,v] using complete_at s false (rest i v)
    have cut := omit_size p _ k full
    rw [eq,one] at cut
    have eu := total_size e u fu
    have non : ¬ ((∀ i, s i = none) ∧ (∀ i, u i = none)) := by
      rintro ⟨hp,he⟩
      have := (size_zero p h.pp s).mpr hp
      have := (size_zero e h.pe u).mpr he
      omega
    exact ⟨⟨by omega,non⟩,fun hh => by omega⟩

private theorem noT0 (row : Row p [] e) {s : Lab 0} {u : Lab e.length}
    (ext : extended p [] e (.T s u)) : False := by
  have odd := (extendedT (parityFacts row) s u).mp ext
  simp [count] at odd

private theorem total_inc_eq {m} {s t : Lab m} (full : Total s) (inc : Inc s t) : s = t :=
  funext fun i => (inc i).resolve_left (Option.isSome_iff_ne_none.mp (full i))

private theorem split_total {m} {s t : Lab m} (full : Total s) (sp : Split s t) : t = emptyLab m := by
  funext i
  have := sp i
  have := full i
  cases eq : t i <;> simp_all [emptyLab]

private theorem noTopCmp {s t : Lab p.length} {u v : Lab e.length} {q q' : Lab 0} {w w' : Lab e.length}
    (r : Row p [] e) (a : extended p [] e (.D s u q w)) (b : extended p [] e (.D t v q' w'))
    (full : Total u) (full' : Total v)
    (h : Comp (.D s u q w) (.D t v q' w')) : MVx.D s u q w = .D t v q' w' := by
  have A := (extendedD (parityFacts r) ..).mp a
  have B := (extendedD (parityFacts r) ..).mp b
  have hw := (split_total full A.2.2).trans (split_total full' B.2.2).symm
  have hq : q = q' := Subsingleton.elim ..
  rcases h with h|h
  · obtain ⟨⟨hs,hu⟩,_⟩ := (relDD _ _ _ _ _ _ _ _ A.2.2 B.2.2).mp h
    rw [total_inc_eq A.1 hs,total_inc_eq full hu,hq,hw]
  · obtain ⟨⟨hs,hu⟩,_⟩ := (relDD _ _ _ _ _ _ _ _ B.2.2 A.2.2).mp h
    rw [total_inc_eq B.1 hs,total_inc_eq full' hu,hq,hw]

end TopCoordinates

section Endpoints

def Pair {a c : ℕ} (z x y : MVx a 0 c) : Prop :=
  (x = endpoint z false ∧ y = endpoint z true) ∨ (x = endpoint z true ∧ y = endpoint z false)

private def meetD {a c : ℕ} : MVx a 0 c → MVx a 0 c → MVx a 0 c
  | .D s u _ _, .D t _ _ _ => .F (fun i => if s i = t i then s i else none) u
  | x,_ => x

private theorem meet_pair {z x y : V0 p e} (center : Center p e z) (pair : Pair z x y) :
    meetD x y = z := by
  cases z with
  | T => exact False.elim (center.2 center.1)
  | D => exact False.elim (center.2 center.1)
  | F s u =>
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp only [meetD,endpoint,MVx.F.injEq,and_true] <;> funext i <;> cases h : s i <;> simp [complete,h]

private theorem end_spec (row : IsMS0Row p e) {z : V0 p e} (hz : Center p e z) (b : Bool) :
    isVx p [] e (endpoint z b) = true ∧ Comp z (endpoint z b) := by
  cases z with
  | T => exact False.elim (hz.2 hz.1)
  | D => exact False.elim (hz.2 hz.1)
  | F s u =>
    obtain ⟨fu,_⟩ := (centerF row s u).mp hz
    constructor
    · apply (extendedD (parityFacts (row0 row)) ..).mpr
      exact ⟨fun _ => rfl,fun i => Fin.elim0 i,fun i => by simp [fu i,emptyLab]⟩
    · apply Or.inl
      apply (relFD ..).mpr
      exact ⟨fun i => by cases h : s i <;> simp [complete,h],fun i => Or.inr rfl⟩

private theorem pair_top (row : IsMS0Row p e) {z x y : V0 p e} (hz : Center p e z)
    (pair : Pair z x y) : Top p [] e x y := by
  suffices forward : Top p [] e (endpoint z false) (endpoint z true) by
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact forward
    · exact top_symm forward
  cases z with
  | T => exact False.elim (hz.2 hz.1)
  | D => exact False.elim (hz.2 hz.1)
  | F s u =>
    obtain ⟨fu,k,one,hk,rest⟩ := (centerF row s u).mp hz
    have lev (b : Bool) : tau p e (complete s b) u = rk p [] e := by
      simp [tau,rk,total_size p _ (show Total (complete s b) from fun _ => rfl),total_size e u fu]
    exact ⟨lev _,lev _,⟨k,one,by simp [complete,hk],fun i hi =>
      (complete_at s false (rest i hi)).trans (complete_at s true (rest i hi)).symm⟩,rfl,rfl,rfl⟩

private theorem full_of_tau (row : Row p [] e) {s : Lab p.length} {u : Lab e.length}
    (top : tau p e s u = rk p [] e) : Total u := by
  have hp := size_bound p s
  have he := size_bound e u
  apply (size_total_iff e (parityFacts row).pe u).mp
  simp only [tau,rk,List.sum_nil,Nat.add_zero] at top
  omega

private theorem complete_omit (s t : Lab a) (k : Fin a) (b : Bool)
    (total : Total t) (hk : t k = some b) (rest : ∀ i, i ≠ k → s i = t i) :
    complete (eraseCoord s k) b = t := by
  funext i
  by_cases eq : i = k
  · subst i; simp [complete,eraseCoord,hk]
  · have ne := Option.isSome_iff_ne_none.mp (total i)
    simpa [complete,eraseCoord,eq,rest i eq] using (complete_at t b ne)

private theorem top_pair (row : IsMS0Row p e) {x y : V0 p e} (ex : extended p [] e x)
    (ey : extended p [] e y) (top : Top p [] e x y) : ∃ z, Center p e z ∧ Pair z x y := by
  cases x <;> cases y <;> try contradiction
  case D.D s u q w t v q' w' =>
    obtain ⟨ht,_,⟨k,one,ne,rest⟩,rfl,rfl,rfl⟩ := top
    obtain ⟨fs,_,split⟩ := (extendedD (parityFacts (row0 row)) ..).mp ex
    obtain ⟨ft,_,_⟩ := (extendedD (parityFacts (row0 row)) ..).mp ey
    have fu := full_of_tau (row0 row) ht
    have eqw := split_total fu split
    have eqq : q = emptyLab 0 := Subsingleton.elim ..
    subst w
    subst q
    refine ⟨.F (eraseCoord s k) u,(centerF row ..).mpr ⟨fu,k,one,by simp [eraseCoord],?_⟩,?_⟩
    · intro j hj
      simpa [eraseCoord,hj] using Option.isSome_iff_ne_none.mp (fs j)
    · obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp (Option.isSome_iff_ne_none.mp (fs k))
      obtain ⟨d,hd⟩ := Option.ne_none_iff_exists'.mp (Option.isSome_iff_ne_none.mp (ft k))
      have hs := complete_omit s s k b fs hb (fun _ _ => rfl)
      have h' := complete_omit s t k d ft hd rest
      cases b <;> cases d <;> simp_all [Pair,endpoint]

private theorem total_po_comp {s t : Lab p.length} {u v : Lab e.length} {q q' : Lab 0} {w w' : Lab e.length}
    (r : Row p [] e) (a : extended p [] e (.D s u q w)) (b : extended p [] e (.D t v q' w'))
    (h : Comp (.D s u q w) (.D t v q' w')) : s = t := by
  have A := (extendedD (parityFacts r) ..).mp a
  have B := (extendedD (parityFacts r) ..).mp b
  rcases h with h|h
  · exact total_inc_eq A.1 ((relDD _ _ _ _ _ _ _ _ A.2.2 B.2.2).mp h).1.1
  · exact (total_inc_eq B.1 ((relDD _ _ _ _ _ _ _ _ B.2.2 A.2.2).mp h).1.1).symm

private theorem end_incomp (row : IsMS0Row p e) {z : V0 p e} (hz : Center p e z) :
    ¬ Comp (endpoint z false) (endpoint z true) := by
  have top := pair_top row hz (Or.inl ⟨rfl,rfl⟩)
  have f := extended_of_valid (row0 row) (end_spec row hz false).1
  have t := extended_of_valid (row0 row) (end_spec row hz true).1
  cases z with
  | T => exact False.elim (hz.2 hz.1)
  | D => exact False.elim (hz.2 hz.1)
  | F s u =>
    intro comp
    have eq := total_po_comp (row0 row) f t comp
    obtain ⟨k,_,ne,_⟩ := top.2.2.1
    exact ne (congrFun eq k)

private theorem center_le_F (row : IsMS0Row p e) {s t : Lab p.length} {u v : Lab e.length}
    (hz : Center p e (.F s u)) (ex : extended p [] e (.F t v))
    (inc : Inc s t ∧ Inc u v) : s = t ∧ u = v := by
  have h := parityFacts (row0 row)
  obtain ⟨fu,k,one,hk,rest⟩ := (centerF row ..).mp hz
  have ev := total_inc_eq fu inc.2
  have ⟨le,eq⟩ := size_inc p h.pp _ _ inc.1
  have par := h.wp t
  have par' := h.wp s
  have odd := h.sp
  have a : count t % 2 = 0 := ex.1
  have b : count s % 2 = 0 := hz.1.1
  have bound := size_bound p t
  have big : ¬ levF p e s u + 1 ≤ rk p [] e := fun h =>
    hz.2 ((validF_iff (row0 row) ..).mpr ⟨hz.1,h⟩)
  simp only [levF,rk,List.sum_nil,Nat.add_zero,total_size e u fu] at big
  exact ⟨eq (by omega),ev⟩

private theorem center_le_D (row : IsMS0Row p e) {s t : Lab p.length} {u v w : Lab e.length} {q : Lab 0}
    (hz : Center p e (.F s u)) (ex : extended p [] e (.D t v q w))
    (inc : Inc s t ∧ Inc u v) : ∃ b, MVx.D t v q w = endpoint (.F s u) b := by
  obtain ⟨fu,k,one,missing,rest⟩ := (centerF row ..).mp hz
  obtain ⟨ft,_,sp⟩ := (extendedD (parityFacts (row0 row)) ..).mp ex
  have uv := total_inc_eq fu inc.2
  subst v
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp (Option.isSome_iff_ne_none.mp (ft k))
  refine ⟨b,?_⟩
  have st : complete s b = t := by
    funext i
    by_cases h : i = k
    · subst i; simp [complete,missing,hb]
    · exact (complete_at s b (rest i h)).trans ((inc.1 i).resolve_left (rest i h))
  simp only [endpoint,st,split_total fu sp,show q = emptyLab 0 from Subsingleton.elim ..]

end Endpoints

section FlagSubdivision
open Finset

variable {V : Type} [LinearOrder V] [Fintype V]
noncomputable def graph (S : Finset V) (R : V → V → Prop) :=
  flag S (fun x y => @decide (R x y) (Classical.propDecidable _))

private theorem mem_graph {S : Finset V} {R : V → V → Prop} (refl : ∀ x, R x x) (C : Finset V) :
    C ∈ graph S R ↔ C ⊆ S ∧ ∀ x ∈ C, ∀ y ∈ C, R x y := by
  rw [graph,mem_flag]
  simp only [bool_decision]
  refine and_congr_right fun _ => ⟨?_,fun h x hx y hy _ => h x hx y hy⟩
  intro h x hx y hy
  by_cases eq : x = y
  · exact eq ▸ refl x
  · exact h x hx y hy eq

private theorem graph_union {S : Finset V} {R : V → V → Prop} (rr : ∀ x, R x x)
    (rs : ∀ {x y}, R x y → R y x) (A B : Finset V) (hb : B ∈ graph S R) :
    A ∪ B ∈ graph S R ↔ A ∈ graph S R ∧ ∀ x ∈ A, ∀ y ∈ B, R x y := by
  obtain ⟨bs,bc⟩ := (mem_graph rr _).mp hb
  rw [mem_graph rr,mem_graph rr]
  constructor
  · rintro ⟨sub,h⟩
    exact ⟨⟨Finset.Subset.trans subset_union_left sub,fun x hx y hy =>
      h x (mem_union_left _ hx) y (mem_union_left _ hy)⟩,
      fun x hx y hy => h x (mem_union_left _ hx) y (mem_union_right _ hy)⟩
  · rintro ⟨⟨asub,ac⟩,ab⟩
    refine ⟨union_subset asub bs,fun x hx y hy => ?_⟩
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact ac x hx y hy
    · exact ab x hx y hy
    · exact rs (ab y hy x hx)
    · exact bc x hx y hy

private theorem graph_step (de : DecidableEq V) {S : Finset V} {R E : V → V → Prop} {z u v : V}
    (fresh : z ∉ S) (hu : u ∈ S) (hv : v ∈ S) (uv : u ≠ v) (arc : R u v)
    (rr : ∀ x, R x x) (er : ∀ x, E x x)
    (rs : ∀ {x y}, R x y → R y x) (es : ∀ {x y}, E x y → E y x)
    (old : ∀ x ∈ S, ∀ y ∈ S, E x y ↔ R x y ∧ ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)))
    (new : ∀ x ∈ S, E z x ↔ R x u ∧ R x v) :
    letI : DecidableEq V := de
    graph (insert z S) E = F10.stellar (graph S R) {u,v} z := by
  have de_eq : de = (inferInstance : LinearOrder V).toDecidableEq := Subsingleton.elim ..
  subst de
  try dsimp only
  classical
  have edge : ({u,v} : Finset V) ∈ graph S R := by
    rw [mem_graph rr]
    simp only [insert_subset_iff,singleton_subset_iff,mem_insert,mem_singleton]
    grind
  have fr : ∀ C ∈ graph S R, z ∉ C := fun C hc h => fresh ((mem_graph rr C).mp hc |>.1 h)
  have ordinary (A : Finset V) (nz : z ∉ A) :
      A ∈ graph (insert z S) E ↔ A ∈ graph S R ∧ ¬ ({u,v} : Finset V) ⊆ A := by
    rw [mem_graph rr,mem_graph er]
    simp only [Finset.subset_iff,mem_insert,insert_subset_iff,singleton_subset_iff,mem_singleton] at *
    constructor
    · rintro ⟨sub,cl⟩
      have hS : ∀ x ∈ A, x ∈ S := by grind
      refine ⟨⟨hS,fun x hx y hy => ((old x (hS x hx) y (hS y hy)).mp (cl x hx y hy)).1⟩,?_⟩
      grind
    · rintro ⟨⟨sub,cl⟩,miss⟩
      refine ⟨by grind,fun x hx y hy => (old x (sub hx) y (sub hy)).mpr ⟨cl x hx y hy,?_⟩⟩
      grind
  ext C
  by_cases hz : z ∈ C
  · let A := C.erase z
    have nz : z ∉ A := notMem_erase z C
    have eq : C = insert z A := (insert_erase hz).symm
    have complex : F1.IsComplex (graph S R) := flag_complex ..
    rw [eq,stellar_insert complex edge fr A nz]
    have charInsert : insert z A ∈ graph (insert z S) E ↔ A ∈ graph (insert z S) E ∧ ∀ x ∈ A, E z x := by
      rw [mem_graph er,mem_graph er]
      constructor
      · rintro ⟨sub,cl⟩
        exact ⟨⟨(subset_insert z A).trans sub,fun x hx y hy =>
          cl x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)⟩,
          fun x hx => cl z (mem_insert_self ..) x (mem_insert_of_mem hx)⟩
      · rintro ⟨⟨sub,cl⟩,near⟩
        refine ⟨insert_subset (mem_insert_self ..) sub,fun x hx y hy => ?_⟩
        rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hy with rfl|hy
        · exact er _
        · exact near _ hy
        · exact es (near _ hx)
        · exact cl _ hx _ hy
    rw [charInsert,ordinary A nz,graph_union rr rs A _ edge]
    constructor
    · rintro ⟨⟨mem,miss⟩,near⟩
      refine ⟨miss,mem,fun x hx y hy => ?_⟩
      have cross := (new x ((mem_graph rr A).mp mem |>.1 hx)).mp (near x hx)
      rcases mem_insert.mp hy with rfl|hy
      · exact cross.1
      · exact mem_singleton.mp hy ▸ cross.2
    · rintro ⟨miss,mem,cross⟩
      exact ⟨⟨mem,miss⟩,fun x hx => (new x ((mem_graph rr A).mp mem |>.1 hx)).mpr
        ⟨cross x hx _ (mem_insert_self ..),cross x hx _ (mem_insert_of_mem (mem_singleton_self _))⟩⟩
  · rw [ordinary C hz]
    exact (F10.Links.mem_stellar_of_not_mem (fun _ _ => F10.mem_stellar) _ _ _ _ hz).symm

end FlagSubdivision

section Neighbourhood

theorem comp_symm {a b c} {x y : MVx a b c} : Comp x y → Comp y x := Or.symm
private theorem comp_refl {a b c} (x : MVx a b c) : Comp x x := Or.inl ((coordinateOrder ..).le_refl _)

private def flipOne {m} (s t : Lab m) := ∃ k, s k ≠ t k ∧ ∀ i, i ≠ k → s i = t i

private theorem no_three_flips {m} {s t u : Lab m} (fs : Total s) (ft : Total t) (fu : Total u)
    (st : flipOne s t) (su : flipOne s u) (tu : flipOne t u) : False := by
  obtain ⟨i,sti,hst⟩ := st
  obtain ⟨j,suj,hsu⟩ := su
  obtain ⟨k,tuk,htu⟩ := tu
  have binary : ∀ a b c : Option Bool, a.isSome → b.isSome → c.isSome → a ≠ b → a ≠ c → b = c := by decide
  by_cases eq : i = j
  · subst j
    by_cases ik : i = k
    · subst k; exact tuk (binary _ _ _ (fs i) (ft i) (fu i) sti suj)
    · exact tuk ((hst _ (Ne.symm ik)).symm.trans (hsu _ (Ne.symm ik)))
  · by_cases ki : k = i
    · have := hst j (Ne.symm eq)
      have := htu j (fun q => eq (ki ▸ q.symm))
      grind
    · have := hsu i eq
      have := htu i (Ne.symm ki)
      grind

private theorem flip_top {s t : Lab p.length} {u v w w' : Lab e.length} {q q' : Lab 0}
    (h : Top p [] e (.D s u q w) (.D t v q' w')) : flipOne s t := by
  obtain ⟨k,_,ne,rest⟩ := h.2.2.1
  exact ⟨k,ne,rest⟩

private theorem cmpFD {s t : Lab p.length} {u v w : Lab e.length} {q : Lab 0} (r : Row p [] e)
    (f : extended p [] e (.F s u)) (d : extended p [] e (.D t v q w)) :
    Comp (.F s u) (.D t v q w) ↔ Inc s t ∧ Inc u v :=
  (comp_forward' (parityFacts r) f d (by change (1 : Fin 4) < 2; decide)).trans (relFD ..)

private theorem inc_end {m} {s t : Lab m} (h : Inc t s) (b : Bool) : Inc t (complete s b) := by
  intro i
  rcases h i with k | k
  · exact Or.inl k
  · by_cases z : s i = none
    · exact Or.inl (k.trans z)
    · exact Or.inr (k.trans (complete_at s b z).symm)

private theorem near_center (row : IsMS0Row p e) {z x : V0 p e} (hz : Center p e z)
    (ex : extended p [] e x) (near : Comp z x) :
    x = endpoint z false ∨ x = endpoint z true ∨
      (Comp x (endpoint z false) ∧ Comp x (endpoint z true)) := by
  cases z with
  | T => exact False.elim (hz.2 hz.1)
  | D => exact False.elim (hz.2 hz.1)
  | F s u =>
    cases x with
    | T t v => exact False.elim (noT0 (row0 row) ex)
    | D t v q w =>
      obtain ⟨b,eq⟩ := center_le_D row hz ex ((cmpFD (row0 row) hz.1 ex).mp near)
      cases b
      · exact Or.inl eq
      · exact Or.inr (Or.inl eq)
    | F t v =>
      have inc : Inc t s ∧ Inc v u := by
        rcases near with h|h
        · obtain ⟨eq,eq'⟩ := center_le_F row hz ex ((relFF ..).mp h)
          subst t; subst v
          exact ⟨fun i => Or.inr rfl,fun i => Or.inr rfl⟩
        · exact (relFF ..).mp h
      exact Or.inr (Or.inr ⟨Or.inl ((relFD ..).mpr ⟨inc_end inc.1 _,inc.2⟩),
        Or.inl ((relFD ..).mpr ⟨inc_end inc.1 _,inc.2⟩)⟩)

private theorem common_ends (row : IsMS0Row p e) {z x : V0 p e} (hz : Center p e z)
    (ex : extended p [] e x)
    (near : ∀ b, Comp x (endpoint z b) ∨ Top p [] e x (endpoint z b)) : Comp z x := by
  have r := row0 row
  have cmp (b) := (end_spec row hz b).2
  have valid (b) := extended_of_valid r (end_spec row hz b).1
  have edge := pair_top row hz (Or.inl ⟨rfl,rfl⟩)
  cases z with
  | T => exact False.elim (hz.2 hz.1)
  | D => exact False.elim (hz.2 hz.1)
  | F s u =>
    cases x with
    | T t v => exact False.elim (noT0 r ex)
    | F t v =>
      have h (b) := (cmpFD r ex (valid b)).mp ((near b).resolve_right id)
      have atCoord : ∀ a z : Option Bool,
          (a = none ∨ a = some (z.getD false)) → (a = none ∨ a = some (z.getD true)) → a = none ∨ a = z := by decide
      exact Or.inr ((relFF ..).mpr ⟨fun i => atCoord _ _ ((h false).1 i) ((h true).1 i),(h false).2⟩)
    | D t v q w =>
      have fu := ((centerF row ..).mp hz).1
      have ft := ((extendedD (parityFacts r) ..).mp ex).1
      rcases near false with ca | ta <;> rcases near true with cb | tb
      · have eq := (total_po_comp r ex (valid false) ca).symm.trans (total_po_comp r ex (valid true) cb)
        obtain ⟨k,hk,_⟩ := flip_top edge
        exact False.elim (hk (congrFun eq k))
      · have eq := noTopCmp r ex (valid false) (full_of_tau r tb.1) fu ca
        rw [eq]; exact cmp false
      · have eq := noTopCmp r ex (valid true) (full_of_tau r ta.1) fu cb
        rw [eq]; exact cmp true
      · exact False.elim (no_three_flips ft (fun _ => rfl) (fun _ => rfl) (flip_top ta) (flip_top tb) (flip_top edge))

end Neighbourhood

section Smooth
open Finset

private noncomputable def centers (p e : List ℕ) : Finset (V0 p e) := by
  classical
  exact univ.filter (Center p e)

private theorem mem_centers {z : V0 p e} : z ∈ centers p e ↔ Center p e z := by
  classical
  simp [centers]

private def smoothR (W : Finset (MVx a 0 c)) (x y : MVx a 0 c) : Prop :=
  Comp x y ∨ ∃ z ∈ W, Pair z x y

private theorem smooth_refl (W : Finset (MVx a 0 c)) (x : MVx a 0 c) : smoothR W x x := Or.inl (comp_refl x)

private theorem smooth_symm {W : Finset (MVx a 0 c)} {x y} : smoothR W x y → smoothR W y x := by
  rintro (h|⟨z,hz,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩)
  · exact Or.inl (comp_symm h)
  · exact Or.inr ⟨z,hz,Or.inr ⟨rfl,rfl⟩⟩
  · exact Or.inr ⟨z,hz,Or.inl ⟨rfl,rfl⟩⟩

private theorem smooth_insert {W : Finset (MVx a 0 c)} {z x y} :
    smoothR (insert z W) x y ↔ smoothR W x y ∨ Pair z x y := by
  simp only [smoothR,mem_insert]
  constructor
  · rintro (h|⟨t,eq|ht,k⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (eq ▸ k)
    · exact Or.inl (Or.inr ⟨t,ht,k⟩)
  · rintro ((h|⟨t,ht,k⟩)|k)
    · exact Or.inl h
    · exact Or.inr ⟨t,Or.inr ht,k⟩
    · exact Or.inr ⟨z,Or.inl rfl,k⟩

set_option maxHeartbeats 1200000 in
private theorem smooth_flag (row : IsMS0Row p e) (W : Finset (V0 p e)) (hW : W ⊆ centers p e) :
    CMdim (graph ((extendedVerts p [] e) \ W) (smoothR W)) (rowDim p [] e) := by
  classical
  induction W using Finset.induction_on with
  | empty =>
    have edges : (fun x y : V0 p e => @decide (smoothR ∅ x y) (Classical.propDecidable _)) = compareV := by
      funext x y
      apply bool_ext
      simp [smoothR,bool_decision,compareV]
    rw [sdiff_empty]
    have eq : graph (extendedVerts p [] e) (smoothR ∅) = flag (extendedVerts p [] e) compareV :=
      congrArg (flag (extendedVerts p [] e)) edges
    rw [eq]
    exact extended_cm (row0 row)
  | @insert z W nz ih =>
    have hz := mem_centers.mp (hW (mem_insert_self ..))
    have subW : W ⊆ centers p e := fun x hx => hW (mem_insert_of_mem hx)
    have oldcm := ih subW
    let S := extendedVerts p [] e \ insert z W
    let K := graph S (smoothR (insert z W))
    let u := endpoint z false
    let v := endpoint z true
    have fr : z ∉ S := by simp [S]
    have ext_mem (x : V0 p e) : x ∈ extendedVerts p [] e ↔ extended p [] e x := by simp [extendedVerts]
    have src : insert z S = extendedVerts p [] e \ W := by
      have ze := (ext_mem z).mpr hz.1
      ext x
      simp only [S,mem_sdiff,mem_insert]
      grind
    have ends (b) : endpoint z b ∈ S := by
      have ok := (end_spec row hz b).1
      apply mem_sdiff.mpr
      exact ⟨(ext_mem _).mpr (extended_of_valid (row0 row) ok),fun h => (mem_centers.mp (hW h)).2 ok⟩
    have arc : smoothR (insert z W) u v := Or.inr ⟨z,mem_insert_self ..,Or.inl ⟨rfl,rfl⟩⟩
    have nc : ¬ Comp u v := end_incomp row hz
    have ne : u ≠ v := fun eq => nc (by rw [eq]; exact comp_refl _)
    have prev : ¬ smoothR W u v := by
      rintro (bad|⟨t,ht,pair⟩)
      · exact nc bad
      · have eq := (meet_pair (mem_centers.mp (subW ht)) pair).symm.trans
          (meet_pair hz (show Pair z u v from Or.inl ⟨rfl,rfl⟩))
        exact nz (eq ▸ ht)
    have step : graph (insert z S) (smoothR W) = F10.stellar K {u,v} z := by
      apply graph_step (inferInstance : DecidableEq (V0 p e)) (R := smoothR (insert z W)) (E := smoothR W) (S := S) (u := u) (v := v) fr
        (ends false) (ends true) ne arc (smooth_refl _) (smooth_refl _) smooth_symm smooth_symm
      · intro x hx y hy
        rw [smooth_insert]
        change smoothR W x y ↔ (smoothR W x y ∨ Pair z x y) ∧ ¬ Pair z x y
        constructor
        · refine fun h => ⟨Or.inl h,?_⟩
          rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
          · exact prev h
          · exact prev (smooth_symm h)
        · exact fun h => h.1.resolve_right h.2
      · intro x hx
        have ex := (ext_mem x).mp (mem_sdiff.mp hx).1
        constructor
        · rintro (near|⟨t,ht,pr⟩)
          · rcases near_center row hz ex near with eq|eq|⟨p,q⟩
            · subst x; exact ⟨Or.inl (comp_refl _),arc⟩
            · subst x; exact ⟨smooth_symm arc,Or.inl (comp_refl _)⟩
            · exact ⟨Or.inl p,Or.inl q⟩
          · have center := mem_centers.mp (subW ht)
            rcases pr with ⟨eq,_⟩|⟨eq,_⟩
            · exact False.elim (hz.2 (eq ▸ (end_spec row center false).1))
            · exact False.elim (hz.2 (eq ▸ (end_spec row center true).1))
        · rintro ⟨left,right⟩
          apply Or.inl
          apply common_ends row hz ex
          intro b
          have h : smoothR (insert z W) x (endpoint z b) := by cases b <;> assumption
          rcases h with h|⟨t,ht,pair⟩
          · exact Or.inl h
          · exact Or.inr (pair_top row (mem_centers.mp (hW ht)) pair)
    have edge : ({u,v} : Finset _) ∈ K := by
      apply (mem_graph (smooth_refl (insert z W)) _).mpr
      simp only [insert_subset_iff,singleton_subset_iff,mem_insert,mem_singleton]
      refine ⟨⟨ends false,ends true⟩,?_⟩
      rintro x (rfl|rfl) y (rfl|rfl)
      · exact Or.inl (comp_refl _)
      · exact arc
      · exact smooth_symm arc
      · exact Or.inl (comp_refl _)
    have complex : F1.IsComplex K := flag_complex ..
    apply unsub complex edge (by simp) (fun C hc hi => fr ((mem_flag.mp hc).1 hi))
    rw [← step,src]
    exact oldcm

theorem base0 (row : IsMS0Row p e) : CMdim (NMS p [] e) (rowDim p [] e) := by
  classical
  let W := centers p e
  have cm := smooth_flag row W Subset.rfl
  suffices eq : graph (extendedVerts p [] e \ W) (smoothR W) = NMS p [] e by rwa [← eq]
  ext C
  rw [mem_graph (smooth_refl W),memN]
  have vs (x : V0 p e) : x ∈ extendedVerts p [] e \ W ↔ isVx p [] e x = true := by
    simp only [mem_sdiff,W,mem_centers,Center,extendedVerts,mem_filter,mem_univ,true_and]
    have := extended_of_valid (row0 row) (x := x)
    tauto
  simp only [subset_iff,vs,Valid]
  refine and_congr_right fun valid => ⟨?_,?_⟩
  · intro h x hx y hy ne
    apply (edge_iff (row0 row) (valid hx) (valid hy) ne).mpr
    rcases h x hx y hy with k|⟨z,hz,k⟩
    · exact Or.inl k
    · exact Or.inr (pair_top row (mem_centers.mp hz) k)
  · intro h x hx y hy
    by_cases eq : x = y
    · subst y; exact Or.inl (comp_refl _)
    · rcases (edge_iff (row0 row) (valid hx) (valid hy) eq).mp (h x hx y hy eq) with k|k
      · exact Or.inl k
      · obtain ⟨z,hz,k⟩ := top_pair row (extended_of_valid (row0 row) (valid hx))
            (extended_of_valid (row0 row) (valid hy)) k
        exact Or.inr ⟨z,mem_centers.mpr hz,k⟩

end Smooth

end MSQ0Aux

theorem unitProof_MSQ0 : L40MS0.MSQ0 := by
  exact MSQ0Aux.unit_of_base (fun _ _ row => MSQ0Aux.base0 row)
