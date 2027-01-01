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
public import Library.StepsL1l.M004

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace BASEMSAux

open L40ADM L40MS
open scoped BigOperators

-- Weighted cycle counts give the parity and level bounds in Lemma PAR.
abbrev Lab (k : ℕ) := Fin k → Option Bool
def count {k : ℕ} (s : Lab k) : ℕ := ∑ i, if (s i).isSome then 1 else 0
abbrev Inc {k : ℕ} (s t : Lab k) := ∀ i, s i = none ∨ s i = t i
abbrev Apart {k : ℕ} (s t : Lab k) := ∀ i, s i = none ∨ t i = none
abbrev Total {k : ℕ} (s : Lab k) := ∀ i, (s i).isSome = true
abbrev Split {k : ℕ} (s t : Lab k) := ∀ i, (s i).isSome ≠ (t i).isSome
abbrev Pos (l : List ℕ) := ∀ x ∈ l, 0 < x

theorem size_cons (x : ℕ) (l : List ℕ) (s : Lab (x::l).length) :
    lsize (x::l) s = (if (s 0).isSome then x else 0) + lsize l (fun i => s i.succ) := by
  simp [lsize, Fin.sum_univ_succ]

theorem count_cons {k : ℕ} (s : Lab (k+1)) :
    count s = (if (s 0).isSome then 1 else 0) + count (fun i : Fin k => s i.succ) := by
  unfold count
  rw [Fin.sum_univ_succ]

theorem support_count {k : ℕ} (s : Lab k) :
    (Finset.univ.filter (fun i => s i ≠ none)).card = count s := by
  classical
  simp only [count, Option.isSome_iff_ne_none, Finset.sum_boole, Nat.cast_id]

theorem size_parity (l : List ℕ) (r : ℕ) (h : ∀ x ∈ l, x % 2 = r) (s : Lab l.length) :
    (lsize l s) % 2 = (if r = 0 then 0 else count s % 2) := by
  induction l with
  | nil => simp [lsize, count]
  | cons x l ih =>
    have hx := h x (by simp)
    have ih' := ih (fun y hy => h y (by simp [hy])) (fun i => s i.succ)
    rw [size_cons, count_cons]
    cases e : (s 0).isSome <;> simp only [e, Bool.false_eq_true, if_false, if_true, zero_add] <;>
      split_ifs at * <;> omega

theorem sum_parity (l : List ℕ) (r : ℕ) (h : ∀ x ∈ l, x % 2 = r) :
    l.sum % 2 = (if r = 0 then 0 else l.length % 2) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x (by simp)
    have ih' := ih (fun y hy => h y (by simp [hy]))
    simp only [List.sum_cons, List.length_cons]
    split_ifs at * <;> omega

theorem length_bound (l : List ℕ) (h : Pos l) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x (by simp)
    have ih' := ih (fun y hy => h y (by simp [hy]))
    simp only [List.sum_cons, List.length_cons]
    omega

theorem size_bound (l : List ℕ) (s : Lab l.length) : lsize l s ≤ l.sum := by
  induction l with
  | nil => simp [lsize]
  | cons x l ih =>
    have ih' := ih (fun i => s i.succ)
    rw [size_cons, List.sum_cons]
    split <;> omega

theorem size_zero (l : List ℕ) (hp : Pos l) (s : Lab l.length) :
    lsize l s = 0 ↔ ∀ i, s i = none := by
  induction l with
  | nil => simp [lsize]
  | cons x l ih =>
    have hx := hp x (by simp)
    rw [size_cons, Nat.add_eq_zero_iff, ih (fun y hy => hp y (by simp [hy]))]
    change _ ↔ ∀ i : Fin (l.length + 1), s i = none
    rw [Fin.forall_fin_succ]
    cases h : s 0 <;> simp [h, Nat.ne_of_gt hx]

theorem total_size (l : List ℕ) (s : Lab l.length) (ht : Total s) : lsize l s = l.sum := by
  induction l with
  | nil => simp [lsize]
  | cons x l ih =>
    rw [size_cons, ih (fun i => s i.succ) (fun i => ht i.succ)]
    simp [ht 0]

theorem size_inc (l : List ℕ) (hp : Pos l) (s t : Lab l.length) (h : Inc s t) :
    lsize l s ≤ lsize l t ∧ (lsize l s = lsize l t → s = t) := by
  induction l with
  | nil => exact ⟨by simp [lsize], fun _ => funext fun i => Fin.elim0 i⟩
  | cons x l ih =>
    have hx := hp x (by simp)
    obtain ⟨hle, heq⟩ := ih (fun y hy => hp y (by simp [hy]))
      (fun i => s i.succ) (fun i => t i.succ) (fun i => h i.succ)
    let w (z : Option Bool) := if z.isSome then x else 0
    have one (a b : Option Bool) (inc : a = none ∨ a = b) :
        w a ≤ w b ∧ (w a = w b → a = b) := by
      rcases inc with rfl | rfl
      · cases b <;> simp [w, Nat.ne_of_lt hx]
      · simp
    obtain ⟨le₀,eq₀⟩ := one _ _ (h 0)
    rw [size_cons, size_cons]
    change w (s 0) + _ ≤ w (t 0) + _ ∧ (w (s 0) + _ = w (t 0) + _ → _)
    refine ⟨by omega,fun hh => funext (Fin.cases (eq₀ (by omega)) (fun j => ?_))⟩
    exact congrFun (heq (by omega)) j

theorem size_apart (l : List ℕ) (s t : Lab l.length) (h : Apart s t) :
    lsize l s + lsize l t ≤ l.sum := by
  induction l with
  | nil => simp [lsize]
  | cons x l ih =>
    have hh := ih (fun i => s i.succ) (fun i => t i.succ) (fun i => h i.succ)
    have h0 := h 0
    rw [size_cons, size_cons, List.sum_cons]
    rcases h0 with h0 | h0 <;> simp [h0] <;> split <;> omega

variable {p n e : List ℕ}

structure RowFacts (p n e : List ℕ) : Prop where
  pp : Pos p
  pn : Pos n
  pe : Pos e
  sp : p.sum % 2 = 1
  sn : n.sum % 2 = 0
  se : e.sum % 2 = 0
  bn : 2 ≤ n.sum
  wp : ∀ s, lsize p s % 2 = count s % 2
  wn : ∀ s, lsize n s % 2 = count s % 2
  wev : ∀ s, lsize e s % 2 = 0
  adm : Admissible p.length n.length 0 1 false

theorem rowFacts (h : IsMSRow p n e) : RowFacts p n e := by
  obtain ⟨po,no,ev,a,b,b2⟩ := h
  have pp : Pos p := fun x hx => by have := po x hx; omega
  have pn : Pos n := fun x hx => by have := no x hx; omega
  have ep := fun x hx => (ev x hx).1
  refine ⟨pp,pn,fun x hx => (ev x hx).2, ?_, ?_, ?_, b2.trans (length_bound n pn),
    fun s => ?_, fun s => ?_, fun s => ?_, ?_⟩
  · simpa [a] using sum_parity p 1 po
  · simpa [b] using sum_parity n 1 no
  · simpa using sum_parity e 0 ep
  · simpa using size_parity p 1 po s
  · simpa using size_parity n 1 no s
  · simpa using size_parity e 0 ep s
  · simp [Admissible, a, Nat.add_mod, b]

abbrev Valid (p n e : List ℕ) (x : MVx p.length n.length e.length) := isVx p n e x = true
theorem validF (h : RowFacts p n e) (s : Lab p.length) (t : Lab e.length) :
    Valid p n e (.F s t) ↔ count s % 2 = 0 ∧ ¬ ((∀ i, s i = none) ∧ (∀ i, t i = none)) := by
  simp only [Valid, isVx, qv, Bool.and_eq_true, decide_eq_true_eq]
  unfold rk levF
  rw [← size_zero p h.pp, ← size_zero e h.pe]
  have := h.wp s
  have := h.wev t
  have := h.bn
  have := size_bound p s
  have := size_bound e t
  omega

theorem validT (h : RowFacts p n e) (s : Lab n.length) (t : Lab e.length) :
    Valid p n e (.T s t) ↔ count s % 2 = 1 := by
  simp only [Valid, isVx, qv, Bool.and_eq_true, decide_eq_true_eq]
  unfold rk levT
  have := h.wn s
  have := h.wev t
  have := h.sp
  have := h.sn
  have := h.se
  have := size_bound n s
  have := size_bound e t
  omega

theorem validD (h : RowFacts p n e) (s : Lab p.length) (u : Lab e.length)
    (t : Lab n.length) (v : Lab e.length) :
    Valid p n e (.D s u t v) ↔ Total s ∧ Total t ∧ Split u v := by
  simp only [Valid, isVx, qv, Bool.and_eq_true, decide_eq_true_eq]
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

def fo : Option Bool → WO | none => .z | some s => .s s
def tn : Option Bool → WO | none => .T | some s => .s s
def fe : Option Bool → WE | none => .bot | some s => .o s
def te : Option Bool → WE | none => .top | some s => .h s
def de (u v : Option Bool) : WE := match u with
  | some s => .o s
  | none => .h (v.getD false)
def readW : WO → Option Bool | .s s => some s | _ => none
def readO : WE → Option Bool | .o s => some s | _ => none
def readH : WE → Option Bool | .h s => some s | _ => none

def phi {a b c : ℕ} : MVx a b c → El a b c
  | .F s u => .mk (fun i => fo (s i)) (fun _ => .z) (fun i => fe (u i))
  | .T t v => .mk (fun _ => .T) (fun i => tn (t i)) (fun i => te (v i))
  | .D s u t v => .mk (fun i => fo (s i)) (fun i => tn (t i)) (fun i => de (u i) (v i))

theorem fo_range : ∀ s, fo s ≠ .T := by decide
theorem fo_zero : ∀ s, fo s = .z ↔ s = none := by decide
theorem tn_range : ∀ s, tn s ≠ .z := by decide
theorem tn_top : ∀ s, tn s = .T ↔ s = none := by decide
theorem fe_bot : ∀ s, fe s = .bot ↔ s = none := by decide
theorem te_top : ∀ s, te s = .top ↔ s = none := by decide

theorem labelF (h : RowFacts p n e) (s : Lab p.length) (u : Lab e.length) :
    Valid p n e (.F s u) ↔ isF 0 (phi (.F (b := n.length) s u)) = true := by
  rw [validF h]
  have range : ∀ z, z = none ∨ fe z = .o false ∨ fe z = .o true := by decide
  simp [phi, isF, fo_range, fo_zero, fe_bot, support_count, range]
  by_cases hz : ∀ i, s i = none
  · have hn : ¬ ∃ i, s i ≠ none := fun ⟨i,hi⟩ => hi (hz i)
    simp [hz, hn]
  · have hn := Classical.not_forall.mp hz
    simp [hz, hn]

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

theorem labelD {a b c} {s : Lab a} {u : Lab c} {t : Lab b} {v : Lab c}
    (hp : Total s) (hn : Total t) : isD (phi (.D s u t v)) = true := by
  have po : ∀ w : Option Bool, w.isSome → ∃ b, fo w = .s b := by decide
  have no : ∀ w : Option Bool, w.isSome → ∃ b, tn w = .s b := by decide
  have ev : ∀ w z, ∃ b, de w z = .h b ∨ de w z = .o b := by decide
  simp only [phi, isD, Bool.and_eq_true]
  exact ⟨⟨decide_eq_true (fun i => po _ (hp i)), decide_eq_true (fun i => no _ (hn i))⟩,
    decide_eq_true (fun i => ev (u i) (v i))⟩

def tag {a b c} : MVx a b c → Fin 4
  | .F .. => 1 | .T .. => 3 | .D .. => 2

theorem kind {x : MVx p.length n.length e.length} (h : RowFacts p n e)
    (hx : Valid p n e x) : CMADMAux.HasKind 0 1 false (phi x) (tag x) := by
  cases x with
  | F s u => exact (labelF h s u).mp hx
  | T t v => exact (labelT h t v).mp hx
  | D s u t v =>
    obtain ⟨hs,ht,_⟩ := (validD h ..).mp hx
    exact labelD hs ht

theorem tag_le {x y : MVx p.length n.length e.length} (h : RowFacts p n e)
    (hx : Valid p n e x) (hy : Valid p n e y) (hl : pLe (phi x) (phi y) = true) :
    tag x ≤ tag y := CMADMAux.kinds_mono h.adm (kind h hx) (kind h hy) hl

def recover {a b c} (k : Fin 4) (y : El a b c) : MVx a b c :=
  match y with
  | .mk po no pe =>
    if k = 1 then .F (fun i => readW (po i)) (fun i => readO (pe i))
    else if k = 3 then .T (fun i => readW (no i)) (fun i => readH (pe i))
    else .D (fun i => readW (po i)) (fun i => readO (pe i))
            (fun i => readW (no i)) (fun i => readH (pe i))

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

theorem mkEq {a b c} {p p' : Fin a → WO} {n n' : Fin b → WO} {e e' : Fin c → WE}
    (hp : p = p') (hn : n = n') (he : e = e') : El.mk p n e = .mk p' n' e' := by
  cases hp; cases hn; cases he; rfl

theorem onto (h : RowFacts p n e) {y : El p.length n.length e.length}
    (hy : y ∈ famP _ _ _ 0 1 false) :
    ∃ x, Valid p n e x ∧ phi x = y := by
  cases y with
  | mk po no pe =>
    simp only [famP, Finset.mem_filter, Finset.mem_univ, true_and, Bool.false_and,
      Bool.or_false, Bool.or_eq_true] at hy
    rcases hy with (hf | hd) | ht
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
      exact ⟨x, (labelF h ..).mpr (eq.symm ▸ hf), eq⟩
    · simp only [isD, Bool.and_eq_true, decide_eq_true_eq] at hd
      have r₁ : ∀ w, (∃ b, w = .s b) → fo (readW w) = w := by decide
      have r₂ : ∀ w, (∃ b, w = .s b) → tn (readW w) = w := by decide
      have r₃ : ∀ w, (∃ b, w = .h b ∨ w = .o b) → de (readO w) (readH w) = w := by decide
      have sign : ∀ w, (∃ b, w = .s b) → (readW w).isSome = true := by decide
      have sides : ∀ w, (∃ b, w = .h b ∨ w = .o b) → (readO w).isSome ≠ (readH w).isSome := by decide
      refine ⟨.D (fun i => readW (po i)) (fun i => readO (pe i))
        (fun i => readW (no i)) (fun i => readH (pe i)), (validD h ..).mpr ?_, ?_⟩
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
      exact ⟨x, (labelT h ..).mpr (eq.symm ▸ ht), eq⟩

variable {a b c : ℕ}
-- Each comparison in the product order translates to signed inclusions
-- or disjointness. Positive cycle lengths then recover the level inequalities.
abbrev Rel (x y : MVx a b c) := pLe (phi x) (phi y) = true
abbrev Comp (x y : MVx a b c) := Rel x y ∨ Rel y x

private theorem fo_le : ∀ x y, (fo x).le (fo y) = true ↔ x = none ∨ x = y := by decide
private theorem tn_le : ∀ x y, (tn x).le (tn y) = true ↔ y = none ∨ y = x := by decide
theorem fe_le : ∀ x y, (fe x).le (fe y) = true ↔ x = none ∨ x = y := by decide
theorem te_le : ∀ x y, (te x).le (te y) = true ↔ y = none ∨ y = x := by decide
theorem z_le : ∀ x, WO.z.le x = true := by decide
private theorem le_top : ∀ x : WO, x.le .T = true := by decide
theorem relFF (s s' : Lab a) (u u' : Lab c) :
    Rel (.F (b := b) s u) (.F s' u') ↔ Inc s s' ∧ Inc u u' := by
  simp [Rel, phi, CMADMAux.pLe_mk, fo_le, fe_le, z_le]

theorem relTT (t t' : Lab b) (v v' : Lab c) :
    Rel (.T (a := a) t v) (.T t' v') ↔ Inc t' t ∧ Inc v' v := by
  simp [Rel, phi, CMADMAux.pLe_mk, tn_le, te_le, le_top]

theorem relFT (s : Lab a) (t : Lab b) (u v : Lab c) :
    Rel (.F s u) (.T t v) ↔ Apart u v := by
  have pe : ∀ x y, (fe x).le (te y) = true ↔ x = none ∨ y = none := by decide
  simp [Rel, phi, CMADMAux.pLe_mk, z_le, le_top, pe]

theorem relFD (s p : Lab a) (t : Lab b) (u f g : Lab c) :
    Rel (.F s u) (.D p f t g) ↔ Inc s p ∧ Inc u f := by
  have pe : ∀ x y z, (fe x).le (de y z) = true ↔ x = none ∨ x = y := by decide
  simp [Rel, phi, CMADMAux.pLe_mk, fo_le, z_le, pe]

theorem relDT (p : Lab a) (n t : Lab b) (f g v : Lab c) (hs : Split f g) :
    Rel (.D p f n g) (.T t v) ↔ Inc t n ∧ Inc v g := by
  have pe : ∀ x y z : Option Bool, x.isSome ≠ y.isSome →
    ((de x y).le (te z) = true ↔ z = none ∨ z = y) := by decide
  simp [Rel, phi, CMADMAux.pLe_mk, tn_le, le_top, fun i => pe _ _ (v i) (hs i)]

theorem relDD (s s' : Lab a) (u u' : Lab c) (t t' : Lab b) (v v' : Lab c)
    (hs : Split u v) (hs' : Split u' v') :
    Rel (.D s u t v) (.D s' u' t' v') ↔ (Inc s s' ∧ Inc u u') ∧ Inc t' t ∧ Inc v' v := by
  have pe : ∀ x y z w : Option Bool, x.isSome ≠ y.isSome → z.isSome ≠ w.isSome →
    ((de x y).le (de z w) = true ↔ (x = none ∨ x = z) ∧ (w = none ∨ w = y)) := by decide
  simp only [Rel, phi, CMADMAux.pLe_mk, fo_le, tn_le, fun i => pe _ _ _ _ (hs i) (hs' i),
    forall_and, Inc]
  tauto

theorem nested_ne {l m : List ℕ} (hl : Pos l) (hm : Pos m)
    {s s' : Lab l.length} {u u' : Lab m.length}
    (ne : ¬ (s = s' ∧ u = u')) (hs : Inc s s') (hu : Inc u u') :
    lsize l s + lsize m u + 1 ≠ lsize l s' + lsize m u' + 1 := by
  obtain ⟨h₁, e₁⟩ := size_inc l hl _ _ hs
  obtain ⟨h₂, e₂⟩ := size_inc m hm _ _ hu
  exact fun eq => ne ⟨e₁ (by omega), e₂ (by omega)⟩

private theorem edgeFF (h : RowFacts p n e) (s s' : Lab p.length) (u u' : Lab e.length)
    (ne : MVx.F (b := n.length) s u ≠ .F s' u') :
    adj p n e (.F s u) (.F s' u') = true ↔ Comp (.F (b := n.length) s u) (.F s' u') := by
  have nf : ¬ (s = s' ∧ u = u') := fun ⟨a,b⟩ => ne (a ▸ b ▸ rfl)
  have nr : ¬ (s' = s ∧ u' = u) := fun ⟨a,b⟩ => nf ⟨a.symm,b.symm⟩
  have hf := @nested_ne p e h.pp h.pe s s' u u' nf
  have hr := @nested_ne p e h.pp h.pe s' s u' u nr
  simp only [Comp, relFF, adj, rule, incl, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, levF, Inc] at *
  grind

private theorem edgeTT (h : RowFacts p n e) (t t' : Lab n.length) (v v' : Lab e.length)
    (ne : MVx.T (a := p.length) t v ≠ .T t' v') :
    adj p n e (.T t v) (.T t' v') = true ↔ Comp (.T (a := p.length) t v) (.T t' v') := by
  have nf : ¬ (t = t' ∧ v = v') := fun ⟨a,b⟩ => ne (a ▸ b ▸ rfl)
  have nr : ¬ (t' = t ∧ v' = v) := fun ⟨a,b⟩ => nf ⟨a.symm,b.symm⟩
  have hf := @nested_ne n e h.pn h.pe t t' v v' nf
  have hr := @nested_ne n e h.pn h.pe t' t v' v nr
  simp only [Comp, relTT, adj, rule, incl, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, levT, Inc] at *
  grind

theorem comp_forward (h : RowFacts p n e) {x y : MVx p.length n.length e.length}
    (hx : Valid p n e x) (hy : Valid p n e y) (lt : tag x < tag y) : Comp x y ↔ Rel x y :=
  or_iff_left (fun rev => (not_le_of_gt lt) (tag_le h hy hx rev))

private theorem edgeFT (h : RowFacts p n e) {s : Lab p.length} {t : Lab n.length} {u v : Lab e.length}
    (hx : Valid p n e (.F s u)) (hy : Valid p n e (.T t v)) :
    adj p n e (.F s u) (.T t v) = true ↔ Comp (.F s u) (.T t v) := by
  rw [comp_forward h hx hy (by change (1 : Fin 4) < 3; decide), relFT]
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
  have := ((validF h ..).mp hx).1
  have := (validT h ..).mp hy
  omega

private theorem edgeFD (h : RowFacts p n e) {a s : Lab p.length} {u f g : Lab e.length} {t : Lab n.length}
    (hx : Valid p n e (.F a u)) (hy : Valid p n e (.D s f t g)) :
    adj p n e (.F a u) (.D s f t g) = true ↔ Comp (.F a u) (.D s f t g) := by
  rw [comp_forward h hx hy (by change (1 : Fin 4) < 2; decide), relFD]
  simp only [adj, rule, Bool.false_or, Bool.and_eq_true, incl, decide_eq_true_eq]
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
    have := ((validF h ..).mp hx).1
    omega

private theorem edgeDT (h : RowFacts p n e) {s : Lab p.length} {t b : Lab n.length} {f g v : Lab e.length}
    (hx : Valid p n e (.D s f t g)) (hy : Valid p n e (.T b v)) :
    adj p n e (.D s f t g) (.T b v) = true ↔ Comp (.D s f t g) (.T b v) := by
  obtain ⟨hs,ht,sp⟩ := (validD h ..).mp hx
  rw [comp_forward h hx hy (by change (2 : Fin 4) < 3; decide), relDT _ _ _ _ _ _ sp]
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
    have := (validT h ..).mp hy
    omega

private theorem ruleDD (h : RowFacts p n e)
    {s s' : Lab p.length} {t t' : Lab n.length} {u u' v v' : Lab e.length}
    (hx : Valid p n e (.D s u t v)) (hy : Valid p n e (.D s' u' t' v'))
    (ne : MVx.D s u t v ≠ .D s' u' t' v') :
    rule p n e (.D s u t v) (.D s' u' t' v') = true ↔ Rel (.D s u t v) (.D s' u' t' v') := by
  obtain ⟨_,_,sp⟩ := (validD h ..).mp hx
  obtain ⟨_,ht',sp'⟩ := (validD h ..).mp hy
  have smaller : tau p e s u ≠ rk p n e := by
    unfold tau rk
    have := size_bound p s
    have := size_bound e u
    have := h.bn
    omega
  rw [relDD _ _ _ _ _ _ _ _ sp sp']
  simp only [rule, smaller, decide_false, Bool.false_and, Bool.or_false, Bool.and_eq_true,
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
    (edge : adj p n e x y = true ↔ Comp x y) : adj p n e y x = true ↔ Comp y x := by
  change (rule p n e y x || rule p n e x y) = true ↔ _
  rw [Bool.or_comm (rule p n e y x)]
  exact edge.trans or_comm

theorem edge (h : RowFacts p n e) {x y : MVx p.length n.length e.length}
    (hx : Valid p n e x) (hy : Valid p n e y) (ne : x ≠ y) :
    adj p n e x y = true ↔ Comp x y := by
  cases x <;> cases y
  · exact edgeFF h _ _ _ _ ne
  · exact edgeFT h hx hy
  · exact edgeFD h hx hy
  · exact edge_flip (edgeFT h hy hx)
  · exact edgeTT h _ _ _ _ ne
  · exact edge_flip (edgeDT h hy hx)
  · exact edge_flip (edgeFD h hy hx)
  · exact edgeDT h hx hy
  · simp only [adj, Bool.or_eq_true, Comp]
    exact or_congr (ruleDD h hx hy ne) (ruleDD h hy hx ne.symm)

theorem memN {C : Finset (MVx p.length n.length e.length)} :
    C ∈ NMS p n e ↔ (∀ x ∈ C, Valid p n e x) ∧
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → adj p n e x y = true := by
  simp [NMS, verts, Finset.subset_iff, Valid]

theorem memΔ {C : Finset (El a b c)} :
    C ∈ DeltaP a b c 0 1 false ↔ (∀ x ∈ C, x ∈ famP a b c 0 1 false) ∧
      ∀ x ∈ C, ∀ y ∈ C, pLe x y = true ∨ pLe y x = true := by
  simp [DeltaP, Finset.subset_iff]

-- Use the same decidable equality on image faces as CMdim_of_maps.
theorem image_witness {X Y : Type} [LinearOrder Y] {f : X → Y} {C : Finset X} {y : Y}
    (hy : y ∈ C.image f) : ∃ x ∈ C, f x = y := Finset.mem_image.mp hy

theorem transfer (h : RowFacts p n e) :
    CMADMAux.CMdim (NMS p n e) (((p.length/2 : ℕ) : ℤ) + ((n.length/2 : ℕ) : ℤ) + (e.length : ℤ)) := by
  classical
  let P := famP p.length n.length e.length 0 1 false
  let g (y : El p.length n.length e.length) : MVx p.length n.length e.length :=
    if hy : y ∈ P then (onto h hy).choose else .F (fun _ => none) (fun _ => none)
  have rg {y} (hy : y ∈ P) : Valid p n e (g y) ∧ phi (g y) = y := by
    simpa only [g, dif_pos hy] using (onto h hy).choose_spec
  have target {x : MVx p.length n.length e.length} (hx : Valid p n e x) : phi x ∈ P :=
    CMADMAux.mem_famP_iff.mpr ⟨tag x,kind h hx⟩
  have lg {x : MVx p.length n.length e.length} (hx : Valid p n e x) : g (phi x) = x :=
    phi_inj h (rg (target hx)).1 hx (rg (target hx)).2
  refine CMADMAux.CMdim_of_maps (B := DeltaP p.length n.length e.length 0 1 false)
    ?_ phi g ?_ ?_ ?_ ?_ ?_
  · constructor
    · exact memN.mpr (by simp)
    · intro C hc D sub
      obtain ⟨valid,clique⟩ := memN.mp hc
      exact memN.mpr ⟨fun x hx => valid x (sub hx),fun x hx y hy => clique x (sub hx) y (sub hy)⟩
  · intro C hc
    obtain ⟨valid,clique⟩ := memN.mp hc
    apply memΔ.mpr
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
      · exact (edge h (valid x hx) (valid y hy) eq).mp (clique x hx y hy eq)
  · intro D hd
    obtain ⟨valid,chain⟩ := memΔ.mp hd
    apply memN.mpr
    constructor
    · intro x hx
      obtain ⟨v,hv,rfl⟩ := image_witness hx
      exact (rg (valid v hv)).1
    · intro x hx y hy ne
      obtain ⟨v,hv,rfl⟩ := image_witness hx
      obtain ⟨w,hw,rfl⟩ := image_witness hy
      have rv := rg (valid v hv)
      have rw' := rg (valid w hw)
      apply (edge h rv.1 rw'.1 ne).mpr
      simpa only [Comp, Rel, rv.2, rw'.2] using chain v hv w hw
  · exact fun C hc x hx => lg ((memN.mp hc).1 x hx)
  · exact fun D hd y hy => (rg ((memΔ.mp hd).1 y hy)).2
  · exact unitProof_CMADM _ _ _ 0 1 false h.adm

end BASEMSAux

theorem unitProof_BASEMS : L40MS.BASEMS := by
  intro p n e row
  have odd := row.2.2.2.1
  have eq : (p.length - 1)/2 = p.length/2 := by omega
  rw [eq]
  exact BASEMSAux.transfer (BASEMSAux.rowFacts row)
