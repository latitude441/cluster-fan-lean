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

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace L40

/-- The value of a D-vertex on one PE coordinate: an orientation `o ±` or a half `h ±`. -/
inductive PEval where
  | o (sgn : Bool)
  | h (sgn : Bool)
  deriving DecidableEq, Fintype

/-- `true` for a half value `h ±`. -/
def PEval.isH : PEval → Bool
  | .o _ => false
  | .h _ => true

/-- The vertices of `B^sd` for `b` NO and `c` PE coordinates (before the validity filter `isVx`). -/
inductive Vx (b c : ℕ) where
  | T (tau : Fin b → Option Bool) (z : Fin c → Option Bool)
  | cap (I : Fin c → Option (Bool × Bool))
  | D (t : Fin b → Bool) (y : Fin c → PEval)
  | f (t : Fin b → Bool) (j : Fin b) (s : Fin c → Bool)
  deriving DecidableEq, Fintype

/-- this one comes from an enumeration. -/
noncomputable instance (b c : ℕ) : LinearOrder (Vx b c) :=
  LinearOrder.lift' (Fintype.equivFin (Vx b c)) (Fintype.equivFin (Vx b c)).injective

variable (l m : List ℕ)

/-- `n`, the rank. -/
def rk : ℕ := l.sum + m.sum

/-- `σ ⊑ ρ` for signed sets (partial maps): `ρ` extends `σ`. -/
def ext {k : ℕ} {α : Type} [DecidableEq α] (σ ρ : Fin k → Option α) : Bool :=
  decide (∀ u, σ u = none ∨ σ u = ρ u)

/-- The size of the support of a signed set. -/
def suppCard {k : ℕ} {α : Type} (σ : Fin k → Option α) : ℕ :=
  (Finset.univ.filter (fun u => (σ u).isSome = true)).card

/-- `|B|` of a T-cut label `(τ, z)`. -/
def labelSize (tau : Fin l.length → Option Bool) (z : Fin m.length → Option Bool) : ℕ :=
  (∑ k, if (tau k).isSome then l.get k else 0) + ∑ u, if (z u).isSome then m.get u else 0

/-- `‖U‖` of a cap. -/
def capSize (I : Fin m.length → Option (Bool × Bool)) : ℕ :=
  ∑ u, if (I u).isSome then m.get u else 0

def allH (y : Fin m.length → PEval) : Bool := decide (∀ u, (y u).isH = true)

/-- `y ≤ y'` in the product of `{h_± < o_+, o_-}`. -/
def yLe (y y' : Fin m.length → PEval) : Bool :=
  decide (∀ u, y u = y' u ∨ ((y u).isH = true ∧ (y' u).isH = false))

/-- The both-colour pair: both all-h with equal `y`, `t` and `t'` differ in exactly one coordinate, of length 1. -/
def bothColour (t : Fin l.length → Bool) (y : Fin m.length → PEval) (t' : Fin l.length → Bool)
    (y' : Fin m.length → PEval) : Bool :=
  allH m y && decide (y = y') &&
    decide ((Finset.univ.filter (fun k => t k ≠ t' k)).card = 1 ∧ ∀ k, t k ≠ t' k → l.get k = 1)

/-- a subdivision vertex needs `l_j = 1` and the representative `t j = +`. -/
def isVx : Vx l.length m.length → Bool
  | .T tau z => decide (suppCard tau % 2 = 1) && decide (labelSize l m tau z + 3 ≤ rk l m)
  | .cap I => decide (∃ u, (I u).isSome = true) && decide (capSize m I + 2 ≤ rk l m)
  | .D _ _ => true
  | .f t j _ => decide (l.get j = 1) && t j

def rule : Vx l.length m.length → Vx l.length m.length → Bool
  | .T tau z, .T tau' z' => ext tau tau' && ext z z' && !(decide (tau = tau') && decide (z = z'))
  | .D t y, .T tau z =>
      decide (∀ k, tau k = none ∨ tau k = some (t k)) && decide (∀ u, ∀ s : Bool, z u = some s → y u = .h s)
  | .D t y, .D t' y' => (decide (t = t') && yLe m y y' && !decide (y = y')) || bothColour l m t y t' y'
  | .cap I, .cap I' => ext I I' && !decide (I = I')
  | .cap I, .T tau z =>
      decide (∀ u, (I u).isNone = true ∨ (z u).isNone = true) && decide (labelSize l m tau z + capSize m I + 3 ≤ rk l m)
  | .cap I, .D _ y =>
      (decide (∀ u, ∀ o hh : Bool, I u = some (o, hh) → y u = .o o) &&
          decide (∃ u, I u = none ∧ (y u).isH = false)) ||
        (allH m y && decide (∀ u, ∀ o hh : Bool, I u = some (o, hh) → y u = .h hh))
  | _, _ => false

def adjB (x x' : Vx l.length m.length) : Bool := rule l m x x' || rule l m x' x

/-- The both-colour edges of `B`. -/
def isBC : Vx l.length m.length → Vx l.length m.length → Bool
  | .D t y, .D t' y' => bothColour l m t y t' y'
  | _, _ => false

/-- The all-h D-vertex `δ(t, s) = (t, h_s)`. -/
def delta (t : Fin l.length → Bool) (s : Fin m.length → Bool) : Vx l.length m.length :=
  .D t (fun u => .h (s u))

/-- The neighbours of the subdivision vertex of the both-colour edge `δ(t,s) - δ(t^j,s)` (`t j = +`): its two
ends and their common neighbours in `B`. -/
def fAdj (t : Fin l.length → Bool) (j : Fin l.length) (s : Fin m.length → Bool) (x : Vx l.length m.length) : Bool :=
  decide (x = delta l m t s) || decide (x = delta l m (Function.update t j false) s) ||
    (adjB l m (delta l m t s) x && adjB l m (delta l m (Function.update t j false) s) x)

/-- The edges of `B^sd`: the edges of `B` other than the both-colour edges, and the edges at the subdivision
vertices. -/
def adjSd : Vx l.length m.length → Vx l.length m.length → Bool
  | .f _ _ _, .f _ _ _ => false
  | .f t j s, x => fAdj l m t j s x
  | x, .f t j s => fAdj l m t j s x
  | x, x' => adjB l m x x' && !isBC l m x x'

/-- The vertices of `B^sd`. -/
def verts : Finset (Vx l.length m.length) := Finset.univ.filter (fun x => isVx l m x = true)

/-- `B^sd`: the flag complex of the graph `adjSd` on `verts`. -/
def Bsd : Finset (Finset (Vx l.length m.length)) :=
  (verts l m).powerset.filter (fun σ => ∀ x ∈ σ, ∀ x' ∈ σ, x ≠ x' → adjSd l m x x' = true)

/-- The vertex lies in `V_s`: its PE half data are all given by `s` (T-cuts `z = s` on `supp z`, caps halves `s`
on `U`, D-vertices `h_{s_u}` wherever `h`, subdivision vertices between two `δ(t, s)`). -/
def inVs (s : Fin m.length → Bool) : Vx l.length m.length → Bool
  | .T _ z => decide (∀ u, z u = none ∨ z u = some (s u))
  | .cap I => decide (∀ u, ∀ o hh : Bool, I u = some (o, hh) → hh = s u)
  | .D _ y => decide (∀ u, ∀ σ : Bool, y u = .h σ → σ = s u)
  | .f _ _ s' => decide (s' = s)

/-- `s^W`: the signs of `s` changed on `W`. -/
def flipOn (s : Fin m.length → Bool) (W : Finset (Fin m.length)) : Fin m.length → Bool :=
  fun u => if u ∈ W then !s u else s u

def Vs (s : Fin m.length → Bool) : Finset (Vx l.length m.length) :=
  (verts l m).filter (fun x => inVs l m s x = true)

/-- `V_(s,W) = V_s ∩ V_(s^W)`. -/
def VsW (s : Fin m.length → Bool) (W : Finset (Fin m.length)) : Finset (Vx l.length m.length) :=
  (verts l m).filter (fun x => inVs l m s x = true ∧ inVs l m (flipOn m s W) x = true)

/-- `a = e = 0`, NO lengths odd, PE lengths even and positive, `b ≥ 2` even (so `n` is
even and `n ≥ 4`), `c ≥ 1`. -/
def IsRow : Prop :=
  (∀ x ∈ l, x % 2 = 1) ∧ (∀ x ∈ m, x % 2 = 0 ∧ 0 < x) ∧ 2 ≤ l.length ∧ l.length % 2 = 0 ∧ 1 ≤ m.length

def L40R2 : Prop :=
  ∀ (l m : List ℕ), IsRow l m → ∀ (s : Fin m.length → Bool) (W : Finset (Fin m.length)), W.Nonempty →
    F1.IsPure (F1.induced (Bsd l m) (VsW l m s W)) ∧ F1.IsCM (F1.induced (Bsd l m) (VsW l m s W)) ∧
      F1.dim (F1.induced (Bsd l m) (VsW l m s W)) = ((l.length / 2 : ℕ) : ℤ) + (m.length : ℤ) - (W.card : ℤ)

def L40R1 : Prop :=
  ∀ (l m : List ℕ), IsRow l m → ∀ (s : Fin m.length → Bool),
    F1.IsPure (F1.induced (Bsd l m) (Vs l m s)) ∧ F1.IsCM (F1.induced (Bsd l m) (Vs l m s)) ∧
      F1.dim (F1.induced (Bsd l m) (Vs l m s)) = ((l.length / 2 : ℕ) : ℤ) + (m.length : ℤ)

end L40

namespace L40R2Aux

open L40

theorem mem_induced_iff {l m : List ℕ} {s : Fin m.length → Bool}
    {W : Finset (Fin m.length)} {a : Finset (Vx l.length m.length)} :
    a ∈ F1.induced (Bsd l m) (VsW l m s W) ↔
      a ⊆ VsW l m s W ∧ ∀ x ∈ a, ∀ y ∈ a, x ≠ y → adjSd l m x y = true := by
  classical
  simp only [F1.induced, Finset.mem_filter, Bsd, Finset.mem_powerset]
  constructor
  · rintro ⟨⟨_, he⟩, hs⟩
    exact ⟨hs, he⟩
  · rintro ⟨hs, he⟩
    exact ⟨⟨fun x hx => (Finset.mem_filter.mp (hs hx)).1, he⟩, hs⟩

variable {l m : List ℕ} {s : Fin m.length → Bool} {W : Finset (Fin m.length)}

private theorem flip_ne (u : Fin m.length) (hu : u ∈ W) : s u ≠ flipOn m s W u := by
  simp only [flipOn, if_pos hu]
  cases s u <;> decide

theorem mem_T_halves {τ : Fin l.length → Option Bool} {z : Fin m.length → Option Bool}
    (h : Vx.T τ z ∈ VsW l m s W) :
    ∀ u, z u = none ∨ (u ∉ W ∧ z u = some (s u)) := by
  obtain ⟨_, ha, hb⟩ := Finset.mem_filter.mp h
  simp only [inVs, decide_eq_true_eq] at ha hb
  intro u
  rcases ha u with hn | hs
  · exact Or.inl hn
  · refine Or.inr ⟨?_, hs⟩
    intro hw
    rcases hb u with hn | hf
    · simp [hs] at hn
    · exact flip_ne u hw (Option.some.inj (hs.symm.trans hf))

theorem mem_cap_half {I : Fin m.length → Option (Bool × Bool)}
    (h : Vx.cap I ∈ VsW l m s W) {u o hh} (hi : I u = some (o, hh)) :
    u ∉ W ∧ hh = s u := by
  obtain ⟨_, ha, hb⟩ := Finset.mem_filter.mp h
  simp only [inVs, decide_eq_true_eq] at ha hb
  exact ⟨fun hw => flip_ne u hw ((ha u o hh hi).symm.trans (hb u o hh hi)), ha u o hh hi⟩

theorem mem_D_half {t : Fin l.length → Bool} {y : Fin m.length → PEval}
    (h : Vx.D t y ∈ VsW l m s W) {u hh} (hy : y u = .h hh) :
    u ∉ W ∧ hh = s u := by
  obtain ⟨_, ha, hb⟩ := Finset.mem_filter.mp h
  simp only [inVs, decide_eq_true_eq] at ha hb
  exact ⟨fun hw => flip_ne u hw ((ha u hh hy).symm.trans (hb u hh hy)), ha u hh hy⟩

theorem no_subdivision (hne : W.Nonempty) (t : Fin l.length → Bool) (j : Fin l.length)
    (e : Fin m.length → Bool) : Vx.f t j e ∉ VsW l m s W := by
  rintro h
  obtain ⟨_, ha, hb⟩ := Finset.mem_filter.mp h
  simp only [inVs, decide_eq_true_eq] at ha hb
  obtain ⟨u, hu⟩ := hne
  exact flip_ne u hu (congrFun (ha.symm.trans hb) u)

theorem oriented_on_W {t : Fin l.length → Bool} {y : Fin m.length → PEval}
    (h : Vx.D t y ∈ VsW l m s W) (u : Fin m.length) (hu : u ∈ W) :
    (y u).isH = false := by
  cases hy : y u with
  | o _ => rfl
  | h hh => exact False.elim ((mem_D_half h hy).1 hu)

theorem no_allH {t : Fin l.length → Bool} {y : Fin m.length → PEval}
    (h : Vx.D t y ∈ VsW l m s W) (hne : W.Nonempty) : allH m y = false := by
  obtain ⟨u, hu⟩ := hne
  have hall : ¬ (∀ i, (y i).isH = true) := fun ht => by
    simpa [oriented_on_W h u hu] using ht u
  simp [allH, hall]

theorem cap_none_on_W {I : Fin m.length → Option (Bool × Bool)}
    (h : Vx.cap I ∈ VsW l m s W) {u} (hu : u ∈ W) : I u = none := by
  cases hi : I u with
  | none => rfl
  | some p => exact False.elim ((mem_cap_half h (o := p.1) (hh := p.2) hi).1 hu)

theorem cap_D_rule {I : Fin m.length → Option (Bool × Bool)}
    {t : Fin l.length → Bool} {y : Fin m.length → PEval}
    (hc : Vx.cap I ∈ VsW l m s W) (hd : Vx.D t y ∈ VsW l m s W) (hne : W.Nonempty) :
    adjSd l m (.cap I) (.D t y) = true ↔
      ∀ u o hh, I u = some (o, hh) → y u = .o o := by
  obtain ⟨u, hu⟩ := hne
  have hex : ∃ i, I i = none ∧ (y i).isH = false :=
    ⟨u, cap_none_on_W hc hu, oriented_on_W hd u hu⟩
  simp [adjSd, adjB, isBC, rule, hex, no_allH hd ⟨u, hu⟩]

theorem D_D_rule {t t' : Fin l.length → Bool} {y y' : Fin m.length → PEval}
    (hd : Vx.D t y ∈ VsW l m s W) (hd' : Vx.D t' y' ∈ VsW l m s W)
    (hne : W.Nonempty) :
    adjSd l m (.D t y) (.D t' y') = true ↔
      (t = t' ∧ y ≠ y' ∧ (yLe m y y' = true ∨ yLe m y' y = true)) := by
  simp [adjSd, adjB, isBC, rule, bothColour, no_allH hd hne, no_allH hd' hne] <;> grind

private theorem sum_get (xs : List ℕ) : (∑ i : Fin xs.length, xs.get i) = xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change (∑ i : Fin (xs.length + 1), (x :: xs).get i) = x + xs.sum
    rw [Fin.sum_univ_succ]
    simpa using congrArg (x + ·) ih

private theorem part_sum_gap {α : Type*} [Fintype α] [DecidableEq α]
    (f g : α → ℕ) (u : α) (d : ℕ) (h : ∀ i, g i ≤ f i)
    (hu : g u + d ≤ f u) : (∑ i, g i) + d ≤ ∑ i, f i := by
  classical
  have hp : ∀ i ∈ (Finset.univ : Finset α),
      g i + (if i = u then d else 0) ≤ f i := by
    intro i _
    by_cases hi : i = u
    · simpa [hi] using hu
    · simpa [hi] using h i
  simpa [Finset.sum_add_distrib] using Finset.sum_le_sum hp

private theorem missing_NO {τ : Fin l.length → Option Bool} (row : IsRow l m)
    (ho : suppCard τ % 2 = 1) : ∃ k, τ k = none := by
  classical
  by_contra! h
  have hs : ∀ i, (τ i).isSome = true := by
    intro i
    cases he : τ i with
    | none => exact (h i he).elim
    | some _ => rfl
  have hc : suppCard τ = l.length := by simp [suppCard, hs]
  have := row.2.2.2.1
  omega

private theorem size_of_disjoint {τ : Fin l.length → Option Bool}
    {z : Fin m.length → Option Bool} {I : Fin m.length → Option (Bool × Bool)}
    (row : IsRow l m) (ho : suppCard τ % 2 = 1)
    (hd : ∀ i, I i = none ∨ z i = none)
    (hu : ∃ u, I u = none ∧ z u = none) :
    labelSize l m τ z + capSize m I + 3 ≤ rk l m := by
  classical
  obtain ⟨k, hk⟩ := missing_NO row ho
  obtain ⟨u, hi, hz⟩ := hu
  have hlk := row.1 (l.get k) (List.get_mem l k)
  have hmu := row.2.1 (m.get u) (List.get_mem m u)
  let a := fun i : Fin l.length => if (τ i).isSome then l.get i else 0
  let b := fun i : Fin m.length => if (z i).isSome then m.get i else 0
  let d := fun i : Fin m.length => if (I i).isSome then m.get i else 0
  have h₁ : (∑ i, a i) + 1 ≤ l.sum := by
    rw [← sum_get]
    apply part_sum_gap _ _ k
    · intro i
      simp only [a]
      split <;> omega
    · rw [show a k = 0 by simp [a, hk]]
      omega
  have h₂ : (∑ i, b i) + (∑ i, d i) + 2 ≤ m.sum := by
    rw [← sum_get, ← Finset.sum_add_distrib]
    apply part_sum_gap _ _ u
    · intro i
      rcases hd i with h | h
      · simp [d, h, b] <;> split <;> omega
      · simp [b, h, d] <;> split <;> omega
    · rw [show b u = 0 by simp [b, hz], show d u = 0 by simp [d, hi]]
      omega
  change (∑ i, a i) + (∑ i, b i) + (∑ i, d i) + 3 ≤ l.sum + m.sum
  omega

/-- The order complex on an arbitrary finite subset of a partially ordered type. -/
noncomputable def orderComplex {α : Type*} [PartialOrder α] (A : Finset α) :
    Finset (Finset α) := by
  classical
  exact A.powerset.filter (fun C => ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x)

theorem mem_orderComplex {α : Type*} [PartialOrder α] {A C : Finset α} :
    C ∈ orderComplex A ↔ C ⊆ A ∧ ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x := by
  classical
  simp [orderComplex]

/-- Two chains on opposite sides of a cut concatenate whenever all cross pairs are ordered. -/
theorem union_chain_iff {α : Type*} [PartialOrder α] [DecidableEq α] {A C D : Finset α}
    (sep : ∀ x ∈ C, ∀ y ∈ D, x ≤ y) :
    C ∪ D ∈ orderComplex A ↔ C ∈ orderComplex A ∧ D ∈ orderComplex A := by
  classical
  simp only [mem_orderComplex, Finset.union_subset_iff, Finset.mem_union]
  grind

/-- For an inserted pivot, the remaining chain is the union of its two strict interval pieces. -/
theorem pivot_chain_iff {α : Type*} [PartialOrder α] [DecidableEq α]
    [DecidableLT α] {A C : Finset α} {v : α} (hv : v ∈ A) (hcv : v ∉ C) :
    insert v C ∈ orderComplex A ↔
      ∃ L ∈ orderComplex (A.filter (· < v)), ∃ U ∈ orderComplex (A.filter (v < ·)), C = L ∪ U := by
  classical
  constructor
  · intro h
    obtain ⟨ha, hc⟩ := mem_orderComplex.mp h
    have hA : C ⊆ A := fun x hx => ha (Finset.mem_insert_of_mem hx)
    have hC : ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x := fun x hx y hy =>
      hc x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
    refine ⟨C.filter (· < v), mem_orderComplex.mpr ⟨?_, ?_⟩,
      C.filter (v < ·), mem_orderComplex.mpr ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨hx, hvx⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hA hx, hvx⟩
    · intro x hx y hy
      exact hC x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
    · intro x hx
      obtain ⟨hx, hvx⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hA hx, hvx⟩
    · intro x hx y hy
      exact hC x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
    · ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hx
        have hne : x ≠ v := fun he => hcv (he ▸ hx)
        rcases hc x (Finset.mem_insert_of_mem hx) v (Finset.mem_insert_self ..) with h | h
        · exact Or.inl ⟨hx, lt_of_le_of_ne h hne⟩
        · exact Or.inr ⟨hx, lt_of_le_of_ne h (Ne.symm hne)⟩
      · rintro (h | h) <;> exact h.1
  · rintro ⟨L, hL, U, hU, rfl⟩
    obtain ⟨hLa, hLc⟩ := mem_orderComplex.mp hL
    obtain ⟨hUa, hUc⟩ := mem_orderComplex.mp hU
    have hl : ∀ x ∈ L, x < v := fun x hx => (Finset.mem_filter.mp (hLa hx)).2
    have hu : ∀ x ∈ U, v < x := fun x hx => (Finset.mem_filter.mp (hUa hx)).2
    have hvL : L ∈ orderComplex A := mem_orderComplex.mpr
      ⟨fun x hx => (Finset.mem_filter.mp (hLa hx)).1, hLc⟩
    have hvU : U ∈ orderComplex A := mem_orderComplex.mpr
      ⟨fun x hx => (Finset.mem_filter.mp (hUa hx)).1, hUc⟩
    have H := mem_orderComplex.mp ((union_chain_iff (fun x hx y hy =>
      (lt_trans (hl x hx) (hu y hy)).le)).mpr ⟨hvL, hvU⟩)
    apply mem_orderComplex.mpr
    refine ⟨Finset.insert_subset hv H.1, ?_⟩
    intro x hx y hy
    have hcomp (z : α) (hz : z ∈ L ∪ U) : v ≤ z ∨ z ≤ v := by
      rcases Finset.mem_union.mp hz with h | h
      · exact Or.inr (hl _ h).le
      · exact Or.inl (hu _ h).le
    have hx' := Finset.mem_insert.mp hx
    have hy' := Finset.mem_insert.mp hy
    rcases hx' with ex | hLx <;> rcases hy' with ey | hLy
    · rw [ex, ey]; exact Or.inl le_rfl
    · rw [ex]; exact hcomp y hLy
    · rw [ey]; exact (hcomp x hLx).symm
    · exact H.2 x hLx y hLy

theorem link_pivot_iff {α : Type*} [PartialOrder α] [DecidableLT α] (ord : LinearOrder α)
    {A C : Finset α} {v : α} (hv : v ∈ A) :
    C ∈ @F1.link α ord (orderComplex A) {v} ↔
      ∃ L ∈ orderComplex (A.filter (· < v)), ∃ U ∈ orderComplex (A.filter (v < ·)), C = L ∪ U := by
  classical
  have hd (L U : Finset α) (hl : L ∈ orderComplex (A.filter (· < v)))
      (hu : U ∈ orderComplex (A.filter (v < ·))) : v ∉ L ∪ U := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact lt_irrefl _ (Finset.mem_filter.mp ((mem_orderComplex.mp hl).1 h)).2
    · exact lt_irrefl _ (Finset.mem_filter.mp ((mem_orderComplex.mp hu).1 h)).2
  simp only [F1.link, Finset.mem_filter, Finset.disjoint_singleton_right, Finset.union_singleton]
  constructor
  · rintro ⟨_, hn, hc⟩
    exact (pivot_chain_iff hv hn).mp hc
  · intro h
    obtain ⟨L, hl, U, hu, he⟩ := h
    have hn : v ∉ C := he ▸ hd L U hl hu
    have hc := (pivot_chain_iff hv hn).mpr ⟨L, hl, U, hu, he⟩
    obtain ⟨ha, hch⟩ := mem_orderComplex.mp hc
    exact ⟨mem_orderComplex.mpr ⟨fun x hx => ha (Finset.mem_insert_of_mem hx),
      fun x hx y hy => hch x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)⟩, hn, hc⟩

theorem orderComplex_isComplex {α : Type*} [PartialOrder α] (A : Finset α) :
    F1.IsComplex (orderComplex A) := by
  constructor
  · exact mem_orderComplex.mpr ⟨Finset.empty_subset _, by simp⟩
  · intro a ha b hb
    obtain ⟨hA, hch⟩ := mem_orderComplex.mp ha
    exact mem_orderComplex.mpr ⟨hb.trans hA, fun x hx y hy => hch x (hb hx) y (hb hy)⟩

/-- Delete one vertex of a face and compute its link inside the vertex link. -/
theorem link_erase {α : Type*} [LinearOrder α] {K : Finset (Finset α)}
    (hK : F1.IsComplex K) {C : Finset α} {v : α} (hv : v ∈ C) :
    F1.link (F1.link K {v}) (C.erase v) = F1.link K C := by
  classical
  ext T
  have he : C.erase v ∪ {v} = C := by simp [hv]
  have hs (T : Finset α) (h : T ∪ C ∈ K) (D : Finset α) (hD : D ⊆ T ∪ C) :=
    hK.2 _ h _ hD
  simp only [F1.link, Finset.mem_filter, Finset.disjoint_singleton_right]
  constructor
  · rintro ⟨⟨hT, hvT, _⟩, hd, _, _, hu⟩
    refine ⟨hT, ?_, ?_⟩
    · rw [← he, Finset.disjoint_union_right]
      exact ⟨hd, Finset.disjoint_singleton_right.mpr hvT⟩
    · simpa only [Finset.union_assoc, he] using hu
  · rintro ⟨hT, hd, hTC⟩
    have hd' := hd
    rw [← he, Finset.disjoint_union_right] at hd'
    have hdis := Finset.disjoint_singleton_right.mp hd'.2
    have hsing : ({v} : Finset α) ⊆ C := Finset.singleton_subset_iff.mpr hv
    refine ⟨⟨hT, hdis, hs T hTC _ (Finset.union_subset_union_right hsing)⟩, hd'.1,
      hs T hTC _ (Finset.union_subset_union_right (Finset.erase_subset _ _)), ?_, ?_⟩
    · simp [hdis]
    · simpa only [Finset.union_assoc, he] using hTC

theorem cm_of_vertex_links {α : Type*} [LinearOrder α] {K : Finset (Finset α)}
    (hK : F1.IsComplex K) (hH : ∀ i < F1.dim K, Subsingleton (F1.homology K i))
    (hV : ∀ v : α, {v} ∈ K → F1.IsCM (F1.link K {v})) : F1.IsCM K := by
  classical
  refine ⟨hK, ?_⟩
  intro C hC i hi
  rcases C.eq_empty_or_nonempty with he | ⟨v, hv⟩
  · subst C
    have h : F1.link K ∅ = K := by ext T; simp [F1.link]
    rw [h] at hi ⊢
    exact hH i hi
  · have hvC : ({v} : Finset α) ⊆ C := Finset.singleton_subset_iff.mpr hv
    have hpair : C.erase v ∈ F1.link K {v} := by
      simp [F1.link, hv, hC, hK.2 _ hC _ (Finset.erase_subset v C)]
    rw [← link_erase hK hv] at hi ⊢
    exact (hV v (hK.2 _ hC _ hvC)).2 _ hpair i hi

private theorem in_verts {α : Type*} [LinearOrder α] {K : Finset (Finset α)} {a : α} :
    F1.IsComplex K → (a ∈ F11.verts K ↔ ∃ C ∈ K, a ∈ C) := by
  intro hK
  constructor
  · intro h
    exact Finset.mem_biUnion.mp (Finset.mem_filter.mp h).1
  · rintro ⟨C, hC, ha⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨C, hC, ha⟩,
      hK.2 C hC {a} (Finset.singleton_subset_iff.mpr ha)⟩

/-- An isomorphism can use arbitrary extensions of its vertex maps outside the complexes. -/
theorem simpIso_of_maps {α β : Type} [LinearOrder α] [LinearOrder β]
    {K : Finset (Finset α)} {J : Finset (Finset β)} (hK : F1.IsComplex K) (hJ : F1.IsComplex J) (f : α → β) (g : β → α)
    (hf : ∀ C ∈ K, C.image f ∈ J) (hg : ∀ D ∈ J, D.image g ∈ K)
    (hgf : ∀ C ∈ K, ∀ x ∈ C, g (f x) = x) (hfg : ∀ D ∈ J, ∀ y ∈ D, f (g y) = y) :
    F11.SimpIso K J := by
  classical
  let e : (↥(F11.verts K)) ≃ (↥(F11.verts J)) := {
    toFun := fun x => ⟨f x, by
      obtain ⟨C, hc, hx⟩ := (in_verts hK).mp x.2
      exact (in_verts hJ).mpr ⟨_, hf C hc, Finset.mem_image_of_mem _ hx⟩⟩
    invFun := fun y => ⟨g y, by
      obtain ⟨D, hd, hy⟩ := (in_verts hJ).mp y.2
      exact (in_verts hK).mpr ⟨_, hg D hd, Finset.mem_image_of_mem _ hy⟩⟩
    left_inv := fun x => Subtype.ext (by
      obtain ⟨C, hc, hx⟩ := (in_verts hK).mp x.2
      exact hgf C hc x hx)
    right_inv := fun y => Subtype.ext (by
      obtain ⟨D, hd, hy⟩ := (in_verts hJ).mp y.2
      exact hfg D hd y hy) }
  refine ⟨e, fun C hc x hx => (in_verts hK).mpr ⟨C, hc, hx⟩,
    fun D hd y hy => (in_verts hJ).mpr ⟨D, hd, hy⟩, ?_⟩
  intro S
  let C := S.map (Function.Embedding.subtype fun x => x ∈ F11.verts K)
  have heq : (S.map e.toEmbedding).map (Function.Embedding.subtype fun y => y ∈ F11.verts J) =
      C.image f := by simp [C, e, Finset.map_eq_image, Finset.image_image, Function.comp_def]
  rw [heq]
  change C ∈ K ↔ C.image f ∈ J
  refine ⟨hf C, fun h => ?_⟩
  have invC : ∀ x ∈ C, g (f x) = x := by
    intro x hx
    obtain ⟨x', _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨C', hC', hx'⟩ := (in_verts hK).mp x'.2
    exact hgf C' hC' _ hx'
  have he : (C.image f).image g = C := by
    rw [Finset.image_image]
    calc
      _ = C.image id := Finset.image_congr (fun x hx => invC x hx)
      _ = C := Finset.image_id
  exact he ▸ hg _ h

theorem link_complex {α : Type*} [LinearOrder α] {K : Finset (Finset α)}
    (hK : F1.IsComplex K) {C : Finset α} (hc : C ∈ K) : F1.IsComplex (F1.link K C) := by
  classical
  constructor
  · simp [F1.link, hK.1, hc]
  · intro a ha t ht
    obtain ⟨ha, hd, hu⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hK.2 a ha t ht, hd.mono_left ht,
      hK.2 _ hu _ (Finset.union_subset_union_left ht)⟩

def tagL {α : Type} (x : α) : Lex (Sum α α) := toLex (.inl x)
def tagR {α : Type} (x : α) : Lex (Sum α α) := toLex (.inr x)
def untag {α : Type} (z : Lex (Sum α α)) : α := (ofLex z).elim id id

theorem mem_joinFace {α : Type} {L U : Finset α} {z : Lex (Sum α α)} :
    z ∈ F2.joinFace L U ↔ (∃ x ∈ L, tagL x = z) ∨ (∃ y ∈ U, tagR y = z) := by
  constructor
  · intro hz
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hz
    rcases Finset.mem_disjSum.mp hs with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨y, hy, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact Finset.mem_map.mpr ⟨.inl x, Finset.mem_disjSum.mpr (Or.inl ⟨x, hx, rfl⟩), rfl⟩
    · exact Finset.mem_map.mpr ⟨.inr y, Finset.mem_disjSum.mpr (Or.inr ⟨y, hy, rfl⟩), rfl⟩

private theorem cm_pivot_join {α : Type} [PartialOrder α] [Fintype α] [DecidableLT α]
    (ord : LinearOrder α) {A : Finset α} {v : α} (hv : v ∈ A)
    (hL : @F1.IsCM α ord (orderComplex (A.filter (· < v))))
    (hU : @F1.IsCM α ord (orderComplex (A.filter (v < ·)))) :
    @F1.IsCM α ord (@F1.link α ord (orderComplex A) {v}) := by
  classical
  let L := A.filter (· < v)
  let U := A.filter (v < ·)
  let X := @F1.link α ord (orderComplex A) {v}
  let Y := @F2.join α α ord ord (orderComplex L) (orderComplex U)
  let ord' : LinearOrder (Lex (Sum α α)) := by letI := ord; infer_instance
  have hY : @F1.IsCM _ ord' Y :=
    @F2.join_isCM α α ord ord _ _ (orderComplex L) (orderComplex U) hL hU
  have hX : F1.IsComplex X := by
    apply @link_complex _ ord _ (orderComplex_isComplex A)
    exact mem_orderComplex.mpr ⟨Finset.singleton_subset_iff.mpr hv, by simp⟩
  let f := fun x : α => if x < v then tagL x else tagR x
  have lo {C : Finset α} (h : C ∈ orderComplex L) {x} (hx : x ∈ C) : x < v :=
    (Finset.mem_filter.mp ((mem_orderComplex.mp h).1 hx)).2
  have up {D : Finset α} (h : D ∈ orderComplex U) {x} (hx : x ∈ D) : v < x :=
    (Finset.mem_filter.mp ((mem_orderComplex.mp h).1 hx)).2
  have hjoin (D : Finset (Lex (Sum α α))) (h : D ∈ Y) :
      ∃ a ∈ orderComplex L, ∃ b ∈ orderComplex U, F2.joinFace a b = D := by
    obtain ⟨⟨a, b⟩, hab, eq⟩ := Finset.mem_image.mp h
    exact ⟨a, (Finset.mem_product.mp hab).1, b, (Finset.mem_product.mp hab).2, eq⟩
  have he : @F11.SimpIso α ord _ ord' X Y := by
    apply @simpIso_of_maps _ _ ord ord' _ _ hX hY.1 f untag
    · intro C hC
      obtain ⟨a, ha, b, hb, rfl⟩ := (link_pivot_iff ord hv).mp hC
      refine Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩
      change F2.joinFace a b = (a ∪ b).image f
      ext q
      rw [mem_joinFace]
      constructor
      · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
        · exact Finset.mem_image.mpr ⟨x, Finset.mem_union_left _ hx, by simp [f, lo ha hx]⟩
        · exact Finset.mem_image.mpr ⟨x, Finset.mem_union_right _ hx, by simp [f, (up hb hx).asymm]⟩
      · intro hq
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
        rcases Finset.mem_union.mp hx with h | h
        · exact Or.inl ⟨x, h, by simp [f, lo ha h]⟩
        · exact Or.inr ⟨x, h, by simp [f, (up hb h).asymm]⟩
    · intro D hD
      obtain ⟨a, ha, b, hb, rfl⟩ := hjoin D hD
      apply (link_pivot_iff ord hv).mpr
      refine ⟨a, ha, b, hb, ?_⟩
      ext x
      constructor
      · intro h
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
        rcases mem_joinFace.mp hq with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
        · exact Finset.mem_union_left _ hy
        · exact Finset.mem_union_right _ hy
      · intro hx
        rcases Finset.mem_union.mp hx with h | h
        · exact Finset.mem_image.mpr ⟨tagL x, mem_joinFace.mpr (Or.inl ⟨x, h, rfl⟩), rfl⟩
        · exact Finset.mem_image.mpr ⟨tagR x, mem_joinFace.mpr (Or.inr ⟨x, h, rfl⟩), rfl⟩
    · intro _ _ x _
      by_cases hx : x < v <;> simp [f, hx, untag, tagL, tagR]
    · intro D hD q hq
      obtain ⟨a, ha, b, hb, rfl⟩ := hjoin D hD
      rcases mem_joinFace.mp hq with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · change (if x < v then tagL x else tagR x) = tagL x
        simp [lo ha hx]
      · change (if x < v then tagL x else tagR x) = tagR x
        simp [(up hb hx).asymm]
  exact (@F11.simpIso_isCM α _ ord ord' X Y he).mpr hY

noncomputable def openRange {α : Type*} [PartialOrder α]
    (A : Finset α) (lo hi : Option α) : Finset α := by
  classical
  exact A.filter (fun x => (∀ a ∈ lo, a < x) ∧ ∀ b ∈ hi, x < b)

theorem mem_openRange {α : Type*} [PartialOrder α] {A : Finset α} {lo hi : Option α} {x : α} :
    x ∈ openRange A lo hi ↔ x ∈ A ∧ (∀ a ∈ lo, a < x) ∧ ∀ b ∈ hi, x < b := by
  classical
  simp [openRange]

def properBounds {α : Type*} [PartialOrder α] (A : Finset α) (lo hi : Option α) : Prop :=
  (∀ a ∈ lo, a ∈ A) ∧ (∀ b ∈ hi, b ∈ A) ∧ ∀ a ∈ lo, ∀ b ∈ hi, a < b

/-- The interval criterion uses reduced integral homology in the ambient enumeration of vertices.
The two absent endpoints give the whole poset. -/
theorem cm_of_open_ranges {α : Type} [PartialOrder α] [Fintype α] [DecidableLT α]
    (ord : LinearOrder α) (A : Finset α)
    (H : ∀ lo hi, properBounds A lo hi → @F11.LowerVanishing α ord (orderComplex (openRange A lo hi))) :
    @F1.IsCM α ord (orderComplex A) := by
  classical
  have main (n : ℕ) : ∀ lo hi, (openRange A lo hi).card = n → properBounds A lo hi →
      @F1.IsCM α ord (orderComplex (openRange A lo hi)) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro lo hi hn hab
      let I := openRange A lo hi
      apply @cm_of_vertex_links α ord _ (orderComplex_isComplex I) (H lo hi hab)
      intro v hv
      have hvI : v ∈ I := (mem_orderComplex.mp hv).1 (Finset.mem_singleton_self _)
      obtain ⟨hvA, hlv, hvu⟩ := mem_openRange.mp hvI
      have h1 : I.filter (· < v) = openRange A lo (some v) := by
        ext x
        simp only [Finset.mem_filter, I, mem_openRange, Option.mem_some_iff]
        constructor
        · rintro ⟨⟨hx, hl, hu⟩, hv'⟩
          exact ⟨hx, hl, by simpa using hv'⟩
        · rintro ⟨hx, hl, hv'⟩
          have hlt : x < v := hv' v rfl
          exact ⟨⟨hx, hl, fun b hb => lt_trans hlt (hvu b hb)⟩, hlt⟩
      have h2 : I.filter (v < ·) = openRange A (some v) hi := by
        ext x
        simp only [Finset.mem_filter, I, mem_openRange, Option.mem_some_iff]
        constructor
        · rintro ⟨⟨hx, hl, hu⟩, hv'⟩
          exact ⟨hx, by simpa using hv', hu⟩
        · rintro ⟨hx, hv', hu⟩
          have hlt : v < x := hv' v rfl
          exact ⟨⟨hx, fun a ha => lt_trans (hlv a ha) hlt, hu⟩, hlt⟩
      have smaller (p : α → Prop) [DecidablePred p] (hp : ¬ p v) :
          (I.filter p).card < n := by
        rw [← hn]
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
        intro he
        have hv' : v ∈ I.filter p := he.symm ▸ hvI
        exact hp (Finset.mem_filter.mp hv').2
      apply cm_pivot_join ord hvI
      · rw [h1]
        apply ih _ (h1 ▸ smaller (· < v) (lt_irrefl v)) lo (some v) rfl
        exact ⟨hab.1, by simpa using hvA, by simpa using hlv⟩
      · rw [h2]
        apply ih _ (h2 ▸ smaller (v < ·) (lt_irrefl v)) (some v) hi rfl
        exact ⟨by simpa using hvA, hab.2.1, by simpa using hvu⟩
  have e : openRange A none none = A := by ext; simp [mem_openRange]
  have h := main _ none none rfl (by simp [properBounds])
  simpa only [e] using h

/-- A Morse matching for a shelling, stated using the least facet containing each face.
Within one part of the partition the distinguished vertex can be toggled in either direction. -/
theorem vanishing_of_partition {V : Type} [LinearOrder V] [Fintype V] {I : Type*} [PartialOrder I]
    {K : Finset (Finset V)} (hK : F1.IsComplex K) (d : ℤ)
    (label : Finset V → I) (pivot : I → Option V)
    (mono : ∀ A ∈ K, ∀ B ∈ K, A ⊆ B → label A ≤ label B)
    (ins : ∀ A ∈ K, ∀ v, pivot (label A) = some v → v ∉ A →
      insert v A ∈ K ∧ label (insert v A) = label A)
    (del : ∀ A ∈ K, ∀ v, pivot (label A) = some v → v ∈ A → label (A.erase v) = label A)
    (terminal : ∀ A ∈ K, pivot (label A) = none → (A.card : ℤ) = d + 1) :
    ∀ i, i ≠ d → Subsingleton (F1.homology K i) := by
  classical
  let M := (K ×ˢ K).filter (fun p =>
    ∃ v, pivot (label p.1) = some v ∧ v ∉ p.1 ∧ insert v p.1 = p.2)
  have mem {A B} : (A,B) ∈ M ↔ A ∈ K ∧ B ∈ K ∧
      ∃ v, pivot (label A) = some v ∧ v ∉ A ∧ insert v A = B := by
    simp [M, and_assoc]
  have mate {A B} (h : (A, B) ∈ M) :
      ∃ v, pivot (label A) = some v ∧ pivot (label B) = some v ∧ v ∉ A ∧
        v ∈ B ∧ insert v A = B ∧ B.erase v = A := by
    obtain ⟨ha, _, v, hp, hv, rfl⟩ := mem.mp h
    exact ⟨v, hp, (ins A ha v hp hv).2 ▸ hp, hv, Finset.mem_insert_self .., rfl,
      Finset.erase_insert hv⟩
  have hm : F2.IsMatching K M := by
    constructor
    · rintro ⟨A, B⟩ hh
      obtain ⟨ha, hb, v, hp, hv, rfl⟩ := mem.mp hh
      exact ⟨ha, hb, Finset.subset_insert _ _, Finset.card_insert_of_notMem hv⟩
    · intro A _
      apply Finset.card_le_one.mpr
      rintro ⟨x,y⟩ hx ⟨u,w⟩ hu
      obtain ⟨hx', hx⟩ := Finset.mem_filter.mp hx
      obtain ⟨hu', hu⟩ := Finset.mem_filter.mp hu
      obtain ⟨i, hi, hi', hix, hiy, hxy, hxy'⟩ := mate hx'
      obtain ⟨j, hj, hj', hju, hjw, huw, huw'⟩ := mate hu'
      rcases hx with hx | hx <;> rcases hu with hu | hu <;> dsimp at hx hu <;> grind
  let weight (A : Finset V) : ℕ := match pivot (label A) with
    | none => 2 * A.card
    | some v => if v ∈ A then 2 * (A.card - 1) else 2 * A.card + 1
  let lt' (A B : Finset V) := label B < label A ∨ label B = label A ∧ weight B < weight A
  have desc {A B} (e : F2.HasseEdge K M A B) : lt' A B := by
    obtain ⟨ha, hb, he | he⟩ := e
    · obtain ⟨_, _, v, hp, hv, rfl⟩ := mem.mp he.2
      have hi := (ins A ha v hp hv).2
      exact Or.inr ⟨hi, by simp [weight, hi, hp, hv]⟩
    · obtain ⟨⟨hBA, hcard⟩, hnot⟩ := he
      have hmono := mono B hb A ha hBA
      rcases hmono.lt_or_eq with hlt | heq
      · exact Or.inl hlt
      · refine Or.inr ⟨heq, ?_⟩
        cases hp : pivot (label A) with
        | none => simp [weight, heq, hp, hcard]
        | some v =>
          by_cases hA : v ∈ A
          · by_cases hB : v ∈ B
            · have hpos : 0 < B.card := Finset.card_pos.mpr ⟨v, hB⟩
              simp only [weight, heq, hp, hA, hB, if_true]
              omega
            · have hs : insert v B ⊆ A := Finset.insert_subset hA hBA
              have he : insert v B = A := Finset.eq_of_subset_of_card_le hs
                (by rw [Finset.card_insert_of_notMem hB, hcard])
              exact (hnot (mem.mpr ⟨hb, ha, v, heq ▸ hp, hB, he⟩)).elim
          · have hB : v ∉ B := fun hv => hA (hBA hv)
            simp [weight, heq, hp, hA, hB, hcard]
  have ac : F2.IsAcyclic K M := by
    intro A h
    have path {x y} (p : Relation.TransGen (F2.HasseEdge K M) x y) : lt' x y := by
      induction p with
      | single e => exact desc e
      | tail _ e ih =>
        have h := desc e
        change _ ∨ _ ∧ _ at h ih ⊢
        rcases ih with h₁ | ⟨h₁, h₁'⟩ <;> rcases h with h₂ | ⟨h₂, h₂'⟩
        · exact Or.inl (lt_trans h₂ h₁)
        · exact Or.inl (h₂.symm ▸ h₁)
        · exact Or.inl (h₁ ▸ h₂)
        · exact Or.inr ⟨h₂.trans h₁, lt_trans h₂' h₁'⟩
    have hn := path h
    exact hn.elim (lt_irrefl _) (fun p => lt_irrefl _ p.2)
  apply (F2.morse_homology K hK M hm ac d ?_).1
  intro A hA
  simp only [F2.critical, Finset.mem_filter] at hA
  obtain ⟨ha, hc⟩ := hA
  apply terminal A ha
  cases hp : pivot (label A) with
  | none => rfl
  | some v =>
    exfalso
    by_cases hv : v ∈ A
    · have hd := del A ha v hp hv
      have hmem : (A.erase v, A) ∈ M := mem.mpr
        ⟨hK.2 A ha _ (Finset.erase_subset _ _), ha, v, hd ▸ hp, Finset.notMem_erase _ _, Finset.insert_erase hv⟩
      exact (hc _ hmem).2 rfl
    · have hmem : (A, insert v A) ∈ M := mem.mpr
        ⟨ha, (ins A ha v hp hv).1, v, hp, hv, rfl⟩
      exact (hc _ hmem).1 rfl

theorem chain_greatest {V : Type*} [PartialOrder V] {C : Finset V} (hn : C.Nonempty)
    (h : ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x) : ∃ a ∈ C, ∀ x ∈ C, x ≤ a := by
  classical
  induction C using Finset.induction_on with
  | empty => simp at hn
  | @insert a C _ ih =>
    by_cases he : C.Nonempty
    · obtain ⟨b, hb, hmax⟩ := ih he (fun x hx y hy =>
        h x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
      rcases h a (Finset.mem_insert_self ..) b (Finset.mem_insert_of_mem hb) with hab | hba
      · refine ⟨b, Finset.mem_insert_of_mem hb, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hab
        · exact hmax x hx
      · refine ⟨a, Finset.mem_insert_self .., fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact le_rfl
        · exact (hmax x hx).trans hba
    · have hz : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
      simp [hz]

/-- If an ascending closure operator on a poset has a least fixed point,
its order complex has zero reduced integral homology in every degree. -/
theorem homology_of_closure {V : Type} [PartialOrder V] [Fintype V]
    (ord : LinearOrder V) {A : Finset V} (f : V → V) (p : V)
    (hf : ∀ x ∈ A, f x ∈ A) (up : ∀ x ∈ A, x ≤ f x)
    (idem : ∀ x ∈ A, f (f x) = f x)
    (hmono : ∀ x ∈ A, ∀ y ∈ A, x ≤ y → f x ≤ f y)
    (hp : p ∈ A) (hp' : f p = p) (least : ∀ x ∈ A, f x = x → p ≤ x)
    (i : ℤ) : Subsingleton (@F1.homology _ ord (orderComplex A) i) := by
  classical
  let moved (C : Finset V) := C.filter (fun x => f x ≠ x)
  let best (S : Finset V) := ∃ a ∈ S, ∀ x ∈ S, x ≤ a
  let chooseV (S : Finset V) := if hb : best S then f hb.choose else p
  have good (C : Finset V) (hC : C ∈ orderComplex A) :
      chooseV (moved C) ∈ A ∧ f (chooseV (moved C)) = chooseV (moved C) ∧
      ∀ x ∈ C, x ≤ chooseV (moved C) ∨ chooseV (moved C) ≤ x := by
    obtain ⟨hA, hc⟩ := mem_orderComplex.mp hC
    by_cases hb : best (moved C)
    · simp only [chooseV, dif_pos hb]
      let a := hb.choose
      have hs : a ∈ moved C := hb.choose_spec.1
      have ha := (Finset.mem_filter.mp hs).1
      have htop : ∀ x ∈ moved C, x ≤ a := hb.choose_spec.2
      refine ⟨hf a (hA ha), idem a (hA ha), fun x hx => ?_⟩
      rcases hc x hx a ha with h | h
      · exact Or.inl (h.trans (up a (hA ha)))
      · by_cases he : f x = x
        · exact Or.inr (he ▸ hmono a (hA ha) x (hA hx) h)
        · exact Or.inl ((htop x (Finset.mem_filter.mpr ⟨hx, he⟩)).trans (up a (hA ha)))
    · simp only [chooseV, dif_neg hb]
      refine ⟨hp, hp', fun x hx => Or.inr (least x (hA hx) ?_)⟩
      by_contra hn
      apply hb
      exact chain_greatest ⟨x, Finset.mem_filter.mpr ⟨hx, hn⟩⟩
        (fun a ha b hb => hc a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1)
  apply @vanishing_of_partition V ord _ (Finset V) _ (orderComplex A) (orderComplex_isComplex A) (i + 1)
    moved (fun S => some (chooseV S)) ?_ ?_ ?_ ?_ i (by omega)
  · intro C _ D _ h
    exact Finset.filter_subset_filter _ h
  · intro C hC v he _
    have hv := Option.some.inj he
    subst v
    obtain ⟨ha, hfix, hcomp⟩ := good C hC
    obtain ⟨hcA, hc⟩ := mem_orderComplex.mp hC
    constructor
    · refine mem_orderComplex.mpr ⟨Finset.insert_subset ha hcA, ?_⟩
      intro x hx y hy
      rcases Finset.mem_insert.mp hx with ex | hx <;> rcases Finset.mem_insert.mp hy with ey | hy
      · rw [ex, ey]; exact Or.inl le_rfl
      · rw [ex]; exact (hcomp y hy).symm
      · rw [ey]; exact hcomp x hx
      · exact hc x hx y hy
    · ext y
      simp only [moved, Finset.mem_filter, Finset.mem_insert]
      grind
  · intro C hC v he _
    have hv := Option.some.inj he
    subst v
    have hfix := (good C hC).2.1
    ext y
    simp only [moved, Finset.mem_filter, Finset.mem_erase]
    grind
  · simp

/-- A matching certificate on a family of faces. The family may be a single part
of an order-preserving partition and need not itself be a complex. -/
structure Parts {V : Type} [DecidableEq V] (S : Finset V → Prop) (k : ℕ) where
  key : Finset V → Finset (Finset V)
  pivot : Finset V → Option V
  monotone : ∀ A, S A → ∀ B, S B → A ⊆ B → key A ⊆ key B
  same : ∀ A, S A → ∀ B, S B → key A = key B → pivot A = pivot B
  add : ∀ A, S A → ∀ v, pivot A = some v → v ∉ A →
    S (insert v A) ∧ key (insert v A) = key A
  erase : ∀ A, S A → ∀ v, pivot A = some v → v ∈ A →
    S (A.erase v) ∧ key (A.erase v) = key A
  terminal : ∀ A, S A → pivot A = none → A.card = k

namespace Parts
variable {V : Type} [DecidableEq V] [Fintype V] {S : Finset V → Prop} {k : ℕ}

noncomputable def fromKey {I : Type} [PartialOrder I] (key : Finset V → I)
    (p : Finset V → Option V)
    (mono : ∀ A, S A → ∀ B, S B → A ⊆ B → key A ≤ key B)
    (same : ∀ A, S A → ∀ B, S B → key A = key B → p A = p B)
    (add : ∀ A, S A → ∀ v, p A = some v → v ∉ A → S (insert v A) ∧ key (insert v A) = key A)
    (del : ∀ A, S A → ∀ v, p A = some v → v ∈ A → S (A.erase v) ∧ key (A.erase v) = key A)
    (endp : ∀ A, S A → p A = none → A.card = k) : Parts S k := by
  classical
  let K (i : I) := Finset.univ.filter (fun B => S B ∧ key B ≤ i)
  have km {i j} (h : i ≤ j) : K i ⊆ K j := by
    intro B hb
    obtain ⟨_, hs, hB⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hB.trans h⟩
  have self (A) (hA : S A) : A ∈ K (key A) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA, le_rfl⟩
  refine ⟨fun A => K (key A), p, fun A hA B hB h => km (mono A hA B hB h), ?_, ?_, ?_, endp⟩
  · intro A hA B hB he
    apply same A hA B hB
    exact le_antisymm (Finset.mem_filter.mp (he ▸ self A hA)).2.2
      (Finset.mem_filter.mp (he.symm ▸ self B hB)).2.2
  · intro A hA v hp hv
    obtain ⟨h, e⟩ := add A hA v hp hv
    exact ⟨h, congrArg K e⟩
  · intro A hA v hp hv
    obtain ⟨h, e⟩ := del A hA v hp hv
    exact ⟨h, congrArg K e⟩

noncomputable def stratify {I : Type} [PartialOrder I] (f : Finset V → I)
    (mono : ∀ A, S A → ∀ B, S B → A ⊆ B → f A ≤ f B)
    (D : ∀ i, Parts (fun A => S A ∧ f A = i) k) : Parts S k := by
  classical
  let key (A : Finset V) : Lex (I × Finset (Finset V)) := toLex (f A, (D (f A)).key A)
  let p (A : Finset V) := (D (f A)).pivot A
  apply fromKey key p
  · intro A ha B hb hab
    rcases (mono A ha B hb hab).lt_or_eq with h | h
    · exact Prod.Lex.left _ _ h
    · change Prod.Lex _ _ (f A, _) (f B, _)
      rw [h]
      exact Prod.Lex.right _ ((D _).monotone _ ⟨ha, h⟩ _ ⟨hb, rfl⟩ hab)
  · intro A ha B hb he
    have e := congrArg (fun z => (ofLex z).1) he
    have e' := congrArg (fun z => (ofLex z).2) he
    change f A = f B at e
    change (D (f A)).key A = (D (f B)).key B at e'
    exact (congrArg (fun i => (D i).pivot A) e).trans ((D _).same _ ⟨ha, e⟩ _ ⟨hb, rfl⟩
      ((congrArg (fun i => (D i).key A) e).symm.trans e'))
  · intro A ha v hp hv
    obtain ⟨⟨hs, ef⟩, ek⟩ := (D (f A)).add _ ⟨ha, rfl⟩ _ hp hv
    exact ⟨hs, congrArg toLex (Prod.ext ef ((congrArg (fun i => (D i).key _) ef).trans ek))⟩
  · intro A ha v hp hv
    obtain ⟨⟨hs, ef⟩, ek⟩ := (D (f A)).erase _ ⟨ha, rfl⟩ _ hp hv
    exact ⟨hs, congrArg toLex (Prod.ext ef ((congrArg (fun i => (D i).key _) ef).trans ek))⟩
  · intro A ha hp
    exact (D (f A)).terminal _ ⟨ha, rfl⟩ hp

def toggle (v : V)
    (add : ∀ A, S A → v ∉ A → S (insert v A)) (del : ∀ A, S A → v ∈ A → S (A.erase v)) :
    Parts S k where
  key _ := ∅
  pivot _ := some v
  monotone _ _ _ _ _ := fun _ h => h
  same _ _ _ _ _ := rfl
  add A ha _ he hv := by cases he; exact ⟨add A ha hv, rfl⟩
  erase A ha _ he hv := by cases he; exact ⟨del A ha hv, rfl⟩
  terminal _ _ h := by contradiction

def fixed (h : ∀ A, S A → A.card = k) : Parts S k where
  key _ := ∅
  pivot _ := none
  monotone _ _ _ _ _ := fun _ h => h
  same _ _ _ _ _ := rfl
  add _ _ _ he := by contradiction
  erase _ _ _ he := by contradiction
  terminal A ha _ := h A ha

def congr {T : Finset V → Prop} (h : ∀ A, S A ↔ T A) (D : Parts S k) : Parts T k := by
  have e : S = T := funext fun A => propext (h A)
  exact e ▸ D

noncomputable def attach (v : V) {T : Finset V → Prop}
    (h : ∀ A, T A ↔ v ∈ A ∧ S (A.erase v)) (hn : ∀ A, S A → v ∉ A)
    (D : Parts S k) : Parts T (k+1) := by
  classical
  let key (A : Finset V) := D.key (A.erase v)
  let p (A : Finset V) := D.pivot (A.erase v)
  apply fromKey key p
  · intro A ha B hb hab
    exact D.monotone _ ((h A).mp ha).2 _ ((h B).mp hb).2 (Finset.erase_subset_erase v hab)
  · intro A ha B hb eq
    exact D.same _ ((h A).mp ha).2 _ ((h B).mp hb).2 eq
  · intro A ha u hp hu
    obtain ⟨hv, hs⟩ := (h A).mp ha
    have huv : u ≠ v := fun e => hu (e ▸ hv)
    have he : (insert u A).erase v = insert u (A.erase v) := by ext; simp; grind
    obtain ⟨hs', eq⟩ := D.add _ hs u hp (fun h => hu (Finset.mem_of_mem_erase h))
    exact ⟨(h _).mpr ⟨Finset.mem_insert_of_mem hv, he ▸ hs'⟩, by simpa only [key, he] using eq⟩
  · intro A ha u hp hu
    obtain ⟨hv, hs⟩ := (h A).mp ha
    have huv : u ≠ v := by
      rintro rfl
      have he := (D.add _ hs u hp (Finset.notMem_erase _ _)).1
      exact hn _ he (Finset.mem_insert_self ..)
    have he : (A.erase u).erase v = (A.erase v).erase u := by ext; simp [and_left_comm]
    obtain ⟨hs', eq⟩ := D.erase _ hs u hp (Finset.mem_erase.mpr ⟨huv, hu⟩)
    exact ⟨(h _).mpr ⟨Finset.mem_erase.mpr ⟨huv.symm, hv⟩, he ▸ hs'⟩, by simpa only [key, he] using eq⟩
  · intro A ha hp
    obtain ⟨hv, hs⟩ := (h A).mp ha
    have := D.terminal _ hs hp
    have := Finset.card_erase_add_one hv
    omega

theorem vanish {V : Type} [Fintype V] [ord : LinearOrder V] {K : Finset (Finset V)} (hK : F1.IsComplex K)
    (D : @Parts V ord.toDecidableEq (fun A => A ∈ K) k) (i : ℤ) (hi : i ≠ (k : ℤ) - 1) :
    Subsingleton (F1.homology K i) := by
  classical
  let p (j : Finset (Finset V)) := if h : ∃ A ∈ K, D.key A = j then D.pivot h.choose else none
  have he A (ha : A ∈ K) : p (D.key A) = D.pivot A := by
    have h : ∃ B ∈ K, D.key B = D.key A := ⟨A, ha, rfl⟩
    simp only [p, dif_pos h]
    exact D.same _ h.choose_spec.1 _ ha h.choose_spec.2
  apply vanishing_of_partition hK ((k : ℤ) - 1) D.key p D.monotone ?_ ?_ ?_ i hi
  · intro A ha v hp hv
    exact D.add A ha v ((he A ha).symm.trans hp) hv
  · intro A ha v hp hv
    exact (D.erase A ha v ((he A ha).symm.trans hp) hv).2
  · intro A ha hn
    rw [D.terminal A ha ((he A ha).symm.trans hn)]
    omega

end Parts

private theorem chain_least {V : Type} [PartialOrder V] {C : Finset V} (hn : C.Nonempty)
    (h : ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x) : ∃ a ∈ C, ∀ x ∈ C, a ≤ x :=
  @chain_greatest (OrderDual V) _ C hn (fun x hx y hy => (h x hx y hy).symm)

theorem chain_insert {V : Type} [PartialOrder V] [DecidableEq V] {A C : Finset V}
    (hc : C ∈ orderComplex A) {v : V} (hv : v ∈ A)
    (cmp : ∀ x ∈ C, x ≤ v ∨ v ≤ x) : insert v C ∈ orderComplex A := by
  obtain ⟨hA, hch⟩ := mem_orderComplex.mp hc
  apply mem_orderComplex.mpr
  refine ⟨Finset.insert_subset hv hA, ?_⟩
  intro x hx y hy
  rcases Finset.mem_insert.mp hx with ex | hx <;> rcases Finset.mem_insert.mp hy with ey | hy
  · rw [ex, ey]; exact Or.inl le_rfl
  · rw [ex]; exact (cmp y hy).symm
  · rw [ey]; exact cmp x hx
  · exact hch x hx y hy

noncomputable def upset {V : Type} [PartialOrder V] [Fintype V] (x : V) : Finset V := by
  classical exact Finset.univ.filter (x ≤ ·)

private theorem mem_upset {V : Type} [PartialOrder V] [Fintype V] {x y : V} :
    y ∈ upset x ↔ x ≤ y := by classical simp [upset]

noncomputable def activeUp {V : Type} [PartialOrder V] [Fintype V] (P : V → Prop) (C : Finset V) :
    Finset V := by
  classical exact (C.filter P).biUnion upset

private theorem mem_activeUp {V : Type} [PartialOrder V] [Fintype V] {P : V → Prop} {C : Finset V} {y : V} :
    y ∈ activeUp P C ↔ ∃ x ∈ C, P x ∧ x ≤ y := by
  classical
  simp only [activeUp, Finset.mem_biUnion, Finset.mem_filter, mem_upset]
  grind

private theorem activeUp_zero {V : Type} [PartialOrder V] [Fintype V] {P : V → Prop} {C : Finset V} :
    activeUp P C = ∅ ↔ ∀ x ∈ C, ¬ P x := by
  classical
  constructor
  · intro he x hx hp
    have h := (mem_activeUp (y := x)).mpr ⟨x, hx, hp, le_rfl⟩
    simp [he] at h
  · intro h
    ext x
    simp [mem_activeUp]
    grind

private theorem activeUp_first {V : Type} [PartialOrder V] [Fintype V] {P : V → Prop} {C : Finset V} {z : V} :
    activeUp P C = upset z ↔ z ∈ C ∧ P z ∧ ∀ x ∈ C, P x → z ≤ x := by
  constructor
  · intro he
    have hz : z ∈ activeUp P C := he ▸ mem_upset.mpr le_rfl
    obtain ⟨w, hw, hp, hwz⟩ := mem_activeUp.mp hz
    have h (x) (hx : x ∈ C) (hP : P x) : z ≤ x :=
      mem_upset.mp (he ▸ (mem_activeUp (y := x)).mpr ⟨x, hx, hP, le_rfl⟩)
    have e := le_antisymm hwz (h w hw hp)
    exact ⟨e ▸ hw, e ▸ hp, h⟩
  · rintro ⟨hz, hp, hm⟩
    ext x
    rw [mem_activeUp, mem_upset]
    exact ⟨fun ⟨w, hw, hP, hwx⟩ => (hm w hw hP).trans hwx, fun h => ⟨z, hz, hp, h⟩⟩

/-- Match by the first vertex in an upper set. If no lower vertex is available
to toggle, removing that first vertex leaves precisely its strict upper interval. -/
noncomputable def firstActiveParts {V : Type} [PartialOrder V] [Fintype V] [DecidableEq V] [DecidableLT V]
    (I : Finset V) (P : V → Prop) (G : Finset V → Prop) (k : ℕ)
    (up : ∀ x ∈ I, ∀ y ∈ I, x ≤ y → P x → P y)
    (zero : Parts (fun C => C ∈ orderComplex I ∧ G ∅ ∧ ∀ x ∈ C, ¬ P x) (k+1))
    (step : ∀ z ∈ I, P z → G (upset z) →
      (∃ v ∈ I, ¬P v ∧ v ≤ z ∧ ∀ x ∈ I, ¬P x → x ≤ z → x ≤ v) ∨
      ((∀ x ∈ I, ¬P x → ¬x ≤ z) ∧ Nonempty (Parts (fun C => C ∈ orderComplex (I.filter (z < ·))) k))) :
    Parts (fun C => C ∈ orderComplex I ∧ G (activeUp P C)) (k+1) := by
  classical
  apply Parts.stratify (activeUp P)
  · intro A _ B _ hab y hy
    obtain ⟨x, hx, hp, hxy⟩ := mem_activeUp.mp hy
    exact mem_activeUp.mpr ⟨x, hab hx, hp, hxy⟩
  · intro j
    by_cases h0 : j = ∅
    · subst j
      apply Parts.congr _ zero
      intro C
      rw [← activeUp_zero]
      grind
    by_cases hocc : ∃ C ∈ orderComplex I, G j ∧ activeUp P C = j
    · apply Classical.choice
      obtain ⟨C, hC, hG, he⟩ := hocc
      have hn : (C.filter P).Nonempty := by
        by_contra! h
        apply h0
        rw [← he, activeUp_zero]
        intro x hx hp
        have hh : x ∈ C.filter P := Finset.mem_filter.mpr ⟨hx, hp⟩
        simpa [h] using hh
      obtain ⟨z, hz, hm⟩ := chain_least hn (fun x hx y hy =>
        (mem_orderComplex.mp hC).2 x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)
      obtain ⟨hzC, hzP⟩ := Finset.mem_filter.mp hz
      have hj : j = upset z := he ▸ activeUp_first.mpr ⟨hzC, hzP,
        fun x hx hp => hm x (Finset.mem_filter.mpr ⟨hx, hp⟩)⟩
      rw [hj] at hG ⊢
      have hzI := (mem_orderComplex.mp hC).1 hzC
      let S (D : Finset V) := (D ∈ orderComplex I ∧ G (activeUp P D)) ∧ activeUp P D = upset z
      have memS (D) : S D ↔ D ∈ orderComplex I ∧ z ∈ D ∧ ∀ x ∈ D, P x → z ≤ x := by
        dsimp [S]
        have := @activeUp_first _ _ _ P D z
        grind
      change Nonempty (Parts S _)
      rcases step z hzI hzP hG with ⟨v, hvI, hvP, hvz, hvmax⟩ | ⟨hmin, htail⟩
      · refine ⟨Parts.toggle v ?_ ?_⟩
        · intro D hD _
          obtain ⟨hK, hzD, hfirst⟩ := (memS D).mp hD
          apply (memS _).mpr
          refine ⟨chain_insert hK hvI ?_, Finset.mem_insert_of_mem hzD, ?_⟩
          · intro x hx
            by_cases hPx : P x
            · exact Or.inr (hvz.trans (hfirst x hx hPx))
            · rcases (mem_orderComplex.mp hK).2 x hx z hzD with h | h
              · exact Or.inl (hvmax x ((mem_orderComplex.mp hK).1 hx) hPx h)
              · exact Or.inr (hvz.trans h)
          · intro x hx hp
            rcases Finset.mem_insert.mp hx with e | h
            · exact (hvP (e ▸ hp)).elim
            · exact hfirst x h hp
        · intro D hD _
          obtain ⟨hK, hzD, hfirst⟩ := (memS D).mp hD
          exact (memS _).mpr ⟨(orderComplex_isComplex I).2 _ hK _ (Finset.erase_subset _ _),
            Finset.mem_erase.mpr ⟨fun e => hvP (e ▸ hzP), hzD⟩, fun x hx => hfirst x (Finset.mem_of_mem_erase hx)⟩
      · refine ⟨Parts.attach z ?_ ?_ htail.some⟩
        · intro D
          rw [memS]
          constructor
          · rintro ⟨hK, hzD, hfirst⟩
            refine ⟨hzD, mem_orderComplex.mpr ⟨?_, ?_⟩⟩
            · intro x hx
              obtain ⟨hne, hxD⟩ := Finset.mem_erase.mp hx
              have hxI := (mem_orderComplex.mp hK).1 hxD
              refine Finset.mem_filter.mpr ⟨hxI, lt_of_le_of_ne ?_ hne.symm⟩
              rcases (mem_orderComplex.mp hK).2 x hxD z hzD with h | h
              · by_cases hp : P x
                · exact hfirst x hxD hp
                · exact (hmin x hxI hp h).elim
              · exact h
            · intro x hx y hy
              exact (mem_orderComplex.mp hK).2 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
          · rintro ⟨hzD, hK⟩
            have hcmp (x) (hx : x ∈ D.erase z) := Finset.mem_filter.mp ((mem_orderComplex.mp hK).1 hx)
            have hKI : D.erase z ∈ orderComplex I := mem_orderComplex.mpr
              ⟨fun x hx => (hcmp x hx).1, (mem_orderComplex.mp hK).2⟩
            exact ⟨Finset.insert_erase hzD ▸ chain_insert hKI hzI (fun x hx => Or.inr (hcmp x hx).2.le),
              hzD, fun x hx _ => by
                by_cases he : x = z
                · exact he ▸ le_rfl
                · exact (hcmp x (Finset.mem_erase.mpr ⟨he, hx⟩)).2.le⟩
        · intro D hD hzD
          exact lt_irrefl _ (Finset.mem_filter.mp ((mem_orderComplex.mp hD).1 hzD)).2
    · apply Parts.fixed
      rintro D ⟨⟨hD, hG⟩, he⟩
      exact (hocc ⟨D, hD, he ▸ hG, he⟩).elim

noncomputable def closureParts {V : Type} [PartialOrder V] [Fintype V] [DecidableEq V]
    {A : Finset V} (f : V → V) (p : V)
    (hf : ∀ x ∈ A, f x ∈ A) (up : ∀ x ∈ A, x ≤ f x)
    (idem : ∀ x ∈ A, f (f x) = f x)
    (hmono : ∀ x ∈ A, ∀ y ∈ A, x ≤ y → f x ≤ f y)
    (hp : p ∈ A) (hp' : f p = p) (least : ∀ x ∈ A, f x = x → p ≤ x)
    (k : ℕ) : Parts (fun C => C ∈ orderComplex A) k := by
  classical
  let moved (C : Finset V) := C.filter (fun x => f x ≠ x)
  let best (S : Finset V) := ∃ a ∈ S, ∀ x ∈ S, x ≤ a
  let chooseV (S : Finset V) := if hb : best S then f hb.choose else p
  have good (C : Finset V) (hC : C ∈ orderComplex A) :
      chooseV (moved C) ∈ A ∧ f (chooseV (moved C)) = chooseV (moved C) ∧
      ∀ x ∈ C, x ≤ chooseV (moved C) ∨ chooseV (moved C) ≤ x := by
    obtain ⟨hA, hc⟩ := mem_orderComplex.mp hC
    by_cases hb : best (moved C)
    · simp only [chooseV, dif_pos hb]
      let a := hb.choose
      have hs : a ∈ moved C := hb.choose_spec.1
      have ha := (Finset.mem_filter.mp hs).1
      have htop : ∀ x ∈ moved C, x ≤ a := hb.choose_spec.2
      refine ⟨hf a (hA ha), idem a (hA ha), fun x hx => ?_⟩
      rcases hc x hx a ha with h | h
      · exact Or.inl (h.trans (up a (hA ha)))
      · by_cases he : f x = x
        · exact Or.inr (he ▸ hmono a (hA ha) x (hA hx) h)
        · exact Or.inl ((htop x (Finset.mem_filter.mpr ⟨hx, he⟩)).trans (up a (hA ha)))
    · simp only [chooseV, dif_neg hb]
      refine ⟨hp, hp', fun x hx => Or.inr (least x (hA hx) ?_)⟩
      by_contra hn
      apply hb
      exact chain_greatest ⟨x, Finset.mem_filter.mpr ⟨hx, hn⟩⟩
        (fun a ha b hb => hc a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1)
  apply Parts.fromKey moved (fun C => some (chooseV (moved C)))
  · intro C _ D _ h
    exact Finset.filter_subset_filter _ h
  · intro _ _ _ _ h
    rw [h]
  · intro C hC v he _
    have hv := Option.some.inj he
    subst v
    obtain ⟨ha, hfix, hcomp⟩ := good C hC
    obtain ⟨hcA, hc⟩ := mem_orderComplex.mp hC
    constructor
    · refine mem_orderComplex.mpr ⟨Finset.insert_subset ha hcA, ?_⟩
      intro x hx y hy
      rcases Finset.mem_insert.mp hx with ex | hx <;> rcases Finset.mem_insert.mp hy with ey | hy
      · rw [ex, ey]; exact Or.inl le_rfl
      · rw [ex]; exact (hcomp y hy).symm
      · rw [ey]; exact hcomp x hx
      · exact hc x hx y hy
    · ext y
      simp only [moved, Finset.mem_filter, Finset.mem_insert]
      grind
  · intro C hC v he _
    have hv := Option.some.inj he
    subst v
    have hfix := (good C hC).2.1
    refine ⟨(orderComplex_isComplex A).2 _ hC _ (Finset.erase_subset _ _), ?_⟩
    ext y
    simp only [moved, Finset.mem_filter, Finset.mem_erase]
    grind
  · simp

/-- Attach one cone. Its new faces outside the previous union either pair by
the cone vertex or are suspensions of faces of the intersection. -/
noncomputable def coneCoverParts {V : Type} [PartialOrder V] [DecidableEq V] [Fintype V] [DecidableLT V]
    {A U : Finset V} {v : V} (hv : v ∈ A) (hn : v ∉ U) (hU : U ⊆ A)
    (cover : ∀ C ∈ orderComplex A, ¬ C ⊆ U → ∀ x ∈ C, v ≤ x)
    (k : ℕ) (D : Parts (fun C => C ∈ orderComplex U) (k+1))
    (L : Parts (fun C => C ∈ orderComplex (U.filter (v < ·))) k) :
    Parts (fun C => C ∈ orderComplex A) (k+1) := by
  classical
  let outside (C : Finset V) := decide (¬ C ⊆ U)
  have mono (C E : Finset V) (h : C ⊆ E) : outside C ≤ outside E := by
    by_cases he : E ⊆ U
    · simp [outside, he, h.trans he]
    · simp [outside, he]
  apply Parts.stratify outside (fun _ _ _ _ h => mono _ _ h)
  intro j
  cases j with
  | false =>
    apply Parts.congr _ D
    intro C
    simp only [outside, decide_eq_false_iff_not, not_not, mem_orderComplex]
    exact ⟨fun ⟨hs, hc⟩ => ⟨⟨hs.trans hU, hc⟩, hs⟩, fun ⟨⟨_, hc⟩, hs⟩ => ⟨hs, hc⟩⟩
  | true =>
    let tail (C : Finset V) := outside (C.erase v)
    apply Parts.stratify tail (fun C _ E _ h => mono _ _ (Finset.erase_subset_erase _ h))
    intro j
    cases j with
    | true =>
      apply Parts.toggle v
      · rintro C ⟨⟨hc, ho⟩, ht⟩ hnv
        have hno : ¬C ⊆ U := of_decide_eq_true ho
        refine ⟨⟨chain_insert hc hv (fun x hx => Or.inr (cover C hc hno x hx)), ?_⟩, ?_⟩
        · exact decide_eq_true (fun hs => hn (hs (Finset.mem_insert_self ..)))
        · simpa only [tail, Finset.erase_insert hnv] using ho
      · rintro C ⟨⟨hc, _⟩, ht⟩ _
        exact ⟨⟨(orderComplex_isComplex A).2 _ hc _ (Finset.erase_subset _ _), ht⟩, by simp [tail, ht] at *⟩
    | false =>
      apply Parts.attach v _ _ L
      · intro C
        simp only [outside, tail, decide_eq_true_eq, decide_eq_false_iff_not, not_not]
        constructor
        · rintro ⟨⟨hc, ho⟩, ht⟩
          have hvc : v ∈ C := by by_contra h; exact ho (by simpa [Finset.erase_eq_of_notMem h] using ht)
          refine ⟨hvc, mem_orderComplex.mpr ⟨?_, ?_⟩⟩
          · intro x hx
            exact Finset.mem_filter.mpr ⟨ht hx, lt_of_le_of_ne (cover C hc ho x (Finset.mem_of_mem_erase hx))
              (Finset.mem_erase.mp hx).1.symm⟩
          · intro x hx y hy
            exact (mem_orderComplex.mp hc).2 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
        · rintro ⟨hvc, ht⟩
          have hu (x) (hx : x ∈ C.erase v) := Finset.mem_filter.mp ((mem_orderComplex.mp ht).1 hx)
          have hCA : C.erase v ∈ orderComplex A := mem_orderComplex.mpr
            ⟨fun x hx => hU (hu x hx).1, (mem_orderComplex.mp ht).2⟩
          refine ⟨⟨Finset.insert_erase hvc ▸ chain_insert hCA hv (fun x hx => Or.inr (hu x hx).2.le),
            fun hs => hn (hs hvc)⟩, fun x hx => (hu x hx).1⟩
      · intro C hC hvc
        exact lt_irrefl _ (Finset.mem_filter.mp ((mem_orderComplex.mp hC).1 hvc)).2

noncomputable def coneParts {V : Type} [PartialOrder V] [DecidableEq V] [Fintype V]
    (A : Finset V) (v : V) (hv : v ∈ A) (hle : ∀ x ∈ A, v ≤ x) (k : ℕ) :
    Parts (fun C => C ∈ orderComplex A) k :=
  Parts.toggle v (fun C hC _ => chain_insert hC hv (fun x hx => Or.inr (hle x ((mem_orderComplex.mp hC).1 hx))))
    (fun C hC _ => (orderComplex_isComplex A).2 _ hC _ (Finset.erase_subset _ _))

noncomputable def chartParts {V U : Type} [PartialOrder V] [PartialOrder U]
    [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U]
    (A : Finset V) (B : Finset U) (f : V → U) (g : U → V)
    (hf : ∀ x ∈ A, f x ∈ B) (hg : ∀ y ∈ B, g y ∈ A)
    (hgf : ∀ x ∈ A, g (f x) = x) (hfg : ∀ y ∈ B, f (g y) = y)
    (hle : ∀ x ∈ A, ∀ y ∈ A, x ≤ y ↔ f x ≤ f y)
    {k : ℕ} (D : Parts (fun C => C ∈ orderComplex B) k) : Parts (fun C => C ∈ orderComplex A) k := by
  classical
  have equivC (C : Finset V) (hs : C ⊆ A) : C ∈ orderComplex A ↔ C.image f ∈ orderComplex B := by
    rw [mem_orderComplex, mem_orderComplex]
    constructor
    · rintro ⟨_, h⟩
      constructor
      · rintro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact hf x (hs hx)
      · intro x hx y hy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
        exact (h a ha b hb).imp (hle _ (hs ha) _ (hs hb)).mp (hle _ (hs hb) _ (hs ha)).mp
    · rintro ⟨_, h⟩
      exact ⟨hs, fun x hx y hy => (h _ (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy)).imp
        (hle _ (hs hx) _ (hs hy)).mpr (hle _ (hs hy) _ (hs hx)).mpr⟩
  have forward (C) (hc : C ∈ orderComplex A) := (equivC C (mem_orderComplex.mp hc).1).mp hc
  let key (C : Finset V) := D.key (C.image f)
  let p (C : Finset V) := (D.pivot (C.image f)).map g
  have lift (C : Finset V) (hc : C ∈ orderComplex A) (v) (hv : p C = some v) :
      ∃ y ∈ B, D.pivot (C.image f) = some y ∧ v = g y := by
    cases e : D.pivot (C.image f) with
    | none => simp [p, e] at hv
    | some y =>
      refine ⟨y, ?_, rfl, by simpa [p, e, eq_comm] using hv⟩
      by_cases hy : y ∈ C.image f
      · exact (mem_orderComplex.mp (forward C hc)).1 hy
      · exact (mem_orderComplex.mp (D.add _ (forward C hc) _ e hy).1).1 (Finset.mem_insert_self ..)
  apply Parts.fromKey key p
  · intro C hc E he h
    exact D.monotone _ (forward C hc) _ (forward E he) (Finset.image_subset_image h)
  · intro C hc E he h
    exact congrArg (Option.map g) (D.same _ (forward C hc) _ (forward E he) h)
  · intro C hc v hv hn
    obtain ⟨y, hy, hp, rfl⟩ := lift C hc v hv
    have hs := (mem_orderComplex.mp hc).1
    have hn' : y ∉ C.image f := by
      intro h
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
      exact hn (by simpa [hgf x (hs hx)] using hx)
    obtain ⟨ha, he⟩ := D.add _ (forward C hc) _ hp hn'
    have hi : (insert (g y) C).image f = insert y (C.image f) := by simp [hfg y hy]
    exact ⟨(equivC _ (Finset.insert_subset (hg y hy) hs)).mpr (hi ▸ ha), by simpa only [key, hi] using he⟩
  · intro C hc v hv hm
    obtain ⟨y, hy, hp, rfl⟩ := lift C hc v hv
    have heq : (C.erase (g y)).image f = (C.image f).erase y := by
      ext w
      simp only [Finset.mem_image, Finset.mem_erase]
      have h := (mem_orderComplex.mp hc).1
      constructor
      · rintro ⟨x, ⟨hne, hx⟩, rfl⟩
        exact ⟨fun eq => hne ((hgf _ (h hx)).symm.trans (congrArg g eq)), x, hx, rfl⟩
      · rintro ⟨hne, x, hx, rfl⟩
        exact ⟨x, ⟨fun eq => hne ((congrArg f eq).trans (hfg _ hy)), hx⟩, rfl⟩
    have hym : y ∈ C.image f := hfg _ hy ▸ Finset.mem_image_of_mem f hm
    exact ⟨(orderComplex_isComplex A).2 _ hc _ (Finset.erase_subset _ _), by
      simpa only [key, heq] using (D.erase _ (forward C hc) _ hp hym).2⟩
  · intro C hc hp
    have e : D.pivot (C.image f) = none := by cases he : D.pivot (C.image f) <;> simp_all [p]
    have hinj : Set.InjOn f (C : Set V) := fun x hx y hy h =>
      (hgf x ((mem_orderComplex.mp hc).1 hx)).symm.trans ((congrArg g h).trans (hgf y ((mem_orderComplex.mp hc).1 hy)))
    simpa only [Finset.card_image_of_injOn hinj] using D.terminal _ (forward C hc) e

private noncomputable def generated {V : Type} [PartialOrder V] (I B : Finset V) : Finset V := by
  classical exact I.filter (fun x => ∃ a ∈ B, a ≤ x)

private theorem mem_generated {V : Type} [PartialOrder V] {I B : Finset V} {x : V} :
    x ∈ generated I B ↔ x ∈ I ∧ ∃ a ∈ B, a ≤ x := by classical simp [generated]

/-- Cones based at successive atoms. Only the part above each atom that has
already occurred needs a certificate of one smaller cardinality. -/
theorem atomParts {V L : Type} [PartialOrder V] [Fintype V] [DecidableEq V] [DecidableLT V]
    [LinearOrder L] (I B : Finset V) (s : V → L) (k : ℕ)
    (anti : ∀ a ∈ B, ∀ b ∈ B, a ≤ b → a = b)
    (inj : Set.InjOn s (B : Set V)) (sub : B ⊆ I) (hn : B.Nonempty)
    (cover : ∀ x ∈ I, ∃ a ∈ B, a ≤ x)
    (links : ∀ a ∈ B, (B.filter (fun x => s x < s a)).Nonempty →
      Nonempty (Parts (fun C => C ∈ orderComplex
        ((generated I (B.filter (fun x => s x < s a))).filter (a < ·))) k)) :
    Nonempty (Parts (fun C => C ∈ orderComplex I) (k+1)) := by
  classical
  have full : generated I B = I := by ext x; rw [mem_generated]; exact ⟨And.left, fun h => ⟨h, cover x h⟩⟩
  rw [← full]
  suffices go : ∀ S ⊆ B, S.Nonempty → (∀ a ∈ S, ∀ x ∈ B, s x < s a → x ∈ S) →
      Nonempty (Parts (fun C => C ∈ orderComplex (generated I S)) (k+1)) from
    go B (fun _ h => h) hn (fun _ _ _ h _ => h)
  intro S
  induction S using Finset.strongInductionOn
  case _ S ih =>
    intro hS hne hlower
    obtain ⟨a, ha, hmax⟩ := S.exists_max_image s hne
    let Z := S.erase a
    have hZ : Z = B.filter (fun x => s x < s a) := by
      ext x
      rw [Finset.mem_filter]
      constructor
      · intro hx
        obtain ⟨hxa, hxS⟩ := Finset.mem_erase.mp hx
        exact ⟨hS hxS, lt_of_le_of_ne (hmax x hxS) (fun e => hxa (inj (hS hxS) (hS ha) e))⟩
      · rintro ⟨hx, hlt⟩
        exact Finset.mem_erase.mpr ⟨fun e => (ne_of_lt hlt) (congrArg s e), hlower a ha x hx hlt⟩
    have haA : a ∈ generated I S := mem_generated.mpr ⟨sub (hS ha), a, ha, le_rfl⟩
    by_cases hnZ : Z.Nonempty
    · have hZU : Z ⊆ S := Finset.erase_subset _ _
      obtain ⟨old⟩ := ih Z (Finset.erase_ssubset ha) (hZU.trans hS) hnZ (by
        intro y hy x hx hxy
        rw [hZ, Finset.mem_filter] at hy ⊢
        exact ⟨hx, hxy.trans hy.2⟩)
      have hlink := links a (hS ha) (hZ ▸ hnZ)
      rw [← hZ] at hlink
      refine ⟨coneCoverParts haA ?_ ?_ ?_ k old hlink.some⟩
      · intro h
        obtain ⟨_, b, hb, hba⟩ := mem_generated.mp h
        exact (Finset.mem_erase.mp hb).1 (anti b (hS (hZU hb)) a (hS ha) hba)
      · intro x hx
        obtain ⟨hI, b, hb, hbx⟩ := mem_generated.mp hx
        exact mem_generated.mpr ⟨hI, b, hZU hb, hbx⟩
      · intro C hc hnot
        obtain ⟨hA, hcomp⟩ := mem_orderComplex.mp hc
        have hnon : C.Nonempty := by by_contra! he; exact hnot (by simp [he])
        obtain ⟨x, hx, hm⟩ := chain_least hnon hcomp
        obtain ⟨_, b, hb, hbx⟩ := mem_generated.mp (hA hx)
        by_cases e : b = a
        · exact fun y hy => (e ▸ hbx).trans (hm y hy)
        · exfalso
          apply hnot
          intro y hy
          exact mem_generated.mpr ⟨(mem_generated.mp (hA hy)).1, b, Finset.mem_erase.mpr ⟨e, hb⟩, hbx.trans (hm y hy)⟩
    · exact ⟨coneParts _ a haA (fun x hx => by
        obtain ⟨_, b, hb, hbx⟩ := mem_generated.mp hx
        by_cases e : b = a
        · exact e ▸ hbx
        · exact (hnZ ⟨b, Finset.mem_erase.mpr ⟨e, hb⟩⟩).elim) _⟩

noncomputable def selection {V : Type} [DecidableEq V] (Ω X P : Finset V)
    (rs : List ℕ) : Finset (Finset V) := by
  classical exact Ω.powerset.filter (fun Y => X ⊆ Y ∧ Y.card ∈ rs ∧ ∃ i ∈ Y, i ∈ P)

theorem mem_selection {V : Type} [DecidableEq V] {Ω X P Y : Finset V} {rs : List ℕ} :
    Y ∈ selection Ω X P rs ↔ Y ⊆ Ω ∧ X ⊆ Y ∧ Y.card ∈ rs ∧ ∃ i ∈ Y, i ∈ P := by
  classical simp [selection, and_assoc]

private theorem min_selection {V : Type} [DecidableEq V] {Ω X P Y : Finset V} {r : ℕ}
    (hXY : X ⊆ Y) (hY : Y ⊆ Ω) (hr : X.card < r) (hrY : r ≤ Y.card) (hit : ∃ i ∈ Y, i ∈ P) :
    ∃ A ∈ selection Ω X P [r], A ⊆ Y := by
  classical
  obtain ⟨i, hi, hp⟩ := hit
  obtain ⟨A, hl, hu, ha⟩ := Finset.exists_subsuperset_card_eq (Finset.insert_subset hi hXY)
    ((Finset.card_insert_le ..).trans hr) hrY
  exact ⟨A, mem_selection.mpr ⟨hu.trans hY, (Finset.subset_insert _ _).trans hl,
    by simp [ha], i, hl (Finset.mem_insert_self ..), hp⟩, hu⟩

private theorem cheaper {V : Type} [DecidableEq V] {A B : Finset V} (w : V → ℕ)
    (inj : Function.Injective w) (hne : B ≠ A) (hc : B.card = A.card)
    (sum : ∑ i ∈ B, w i ≤ ∑ i ∈ A, w i) :
    ∃ i ∈ B \ A, ∃ j ∈ A \ B, w i < w j := by
  classical
  by_contra! h
  have hab : ¬A ⊆ B := fun hs => hne (Finset.eq_of_subset_of_card_le hs hc.le).symm
  obtain ⟨j, hj, hjB⟩ := Finset.not_subset.mp hab
  have hne' : (A \ B).Nonempty := ⟨j, Finset.mem_sdiff.mpr ⟨hj,hjB⟩⟩
  obtain ⟨m, hm, hmax⟩ := (A \ B).exists_max_image w hne'
  have hmin (i) (hi : i ∈ B \ A) : w m + 1 ≤ w i := by
    apply Nat.succ_le_of_lt
    exact lt_of_le_of_ne (h i hi m hm) (fun e =>
      (Finset.mem_sdiff.mp hi).2 ((inj e) ▸ (Finset.mem_sdiff.mp hm).1))
  have cc : (A \ B).card = (B \ A).card := by
    simp only [Finset.card_sdiff, hc, Finset.inter_comm A B]
  have hs₁ : (∑ x ∈ A \ B, w x) ≤ (A \ B).card * w m := by
    simpa using Finset.sum_le_sum hmax
  have hs₂ : (B \ A).card * (w m + 1) ≤ ∑ x ∈ B \ A, w x := by
    simpa using Finset.sum_le_sum hmin
  have ha := Finset.sum_sdiff (f := w) (Finset.inter_subset_left (s₁ := A) (s₂ := B))
  have hb := Finset.sum_sdiff (f := w) (Finset.inter_subset_right (s₁ := A) (s₂ := B))
  have ea : A \ (A ∩ B) = A \ B := by ext; simp <;> tauto
  have eb : B \ (A ∩ B) = B \ A := by ext; simp <;> tauto
  rw [ea] at ha
  rw [eb] at hb
  rw [← cc, Nat.mul_add, Nat.mul_one] at hs₂
  have := Finset.card_pos.mpr hne'
  omega

/-- Rank-selected Boolean intervals, with an optional restriction requiring
a selected face to meet the given preferred subset of the variable coordinates. -/
theorem booleanSelectionParts {V : Type} [Fintype V] [DecidableEq V] (rs : List ℕ)
    (Ω X P : Finset V) (hX : X ⊆ Ω) (hP : P ⊆ Ω \ X) (hPn : P.Nonempty)
    (hsort : rs.Pairwise (· < ·)) (hr : ∀ r ∈ rs, X.card < r ∧ r ≤ Ω.card) :
    Nonempty (Parts (fun C => C ∈ orderComplex (selection Ω X P rs)) rs.length) := by
  classical
  induction rs generalizing X P with
  | nil =>
    refine ⟨Parts.fixed ?_⟩
    intro C hc
    have h : C = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro Y hy
      have hY := mem_selection.mp ((mem_orderComplex.mp hc).1 hy)
      simpa using hY.2.2.1
    simp [h]
  | cons r rs ih =>
    let I := selection Ω X P (r :: rs)
    let B := selection Ω X P [r]
    let e := Fintype.equivFin V
    let w (x : V) := if x ∈ P then (e x).val else Fintype.card V + (e x).val
    have small {x y : V} (h : w x < w y) (hy : y ∈ P) : x ∈ P := by
      by_contra hn; have := (e y).isLt; simp [w, hy, hn] at h; omega
    have wi : Function.Injective w := by
      intro x y hw
      apply e.injective; apply Fin.ext
      have hx' := (e x).isLt
      have hy' := (e y).isLt
      by_cases hx : x ∈ P <;> by_cases hy : y ∈ P <;> simp_all [w] <;> omega
    let score (A : Finset V) : Lex (ℕ × ℕ) := toLex (∑ i ∈ A, w i, ((Fintype.equivFin (Finset V)) A).val)
    have si : Function.Injective score := fun _ _ he =>
      (Fintype.equivFin (Finset V)).injective (Fin.ext (congrArg (fun z => (ofLex z).2) he))
    have hr' := hr r (List.mem_cons_self ..)
    have Bcard (a : Finset V) (h : a ∈ B) : a.card = r := by simpa using (mem_selection.mp h).2.2.1
    have sub : B ⊆ I := by
      intro a ha
      obtain ⟨h₁,h₂,_,h₃⟩ := mem_selection.mp ha
      exact mem_selection.mpr ⟨h₁,h₂,by simp [Bcard a ha],h₃⟩
    have pair := List.pairwise_cons.mp hsort
    have Bne : B.Nonempty := by
      obtain ⟨i, hi⟩ := hPn
      obtain ⟨a,ha,_⟩ := min_selection hX (Finset.Subset.refl Ω) hr'.1 hr'.2
        ⟨i,(Finset.mem_sdiff.mp (hP hi)).1,hi⟩
      exact ⟨a,ha⟩
    apply atomParts I B score rs.length (fun a ha b hb h =>
      Finset.eq_of_subset_of_card_le h (by rw [Bcard a ha, Bcard b hb])) si.injOn sub Bne
    · intro Y hy
      obtain ⟨hΩ, hx, hcard, hit⟩ := mem_selection.mp hy
      have hle : r ≤ Y.card := by rcases List.mem_cons.mp hcard with he | he
                                  · omega
                                  · exact (pair.1 _ he).le
      exact min_selection hx hΩ hr'.1 hle hit
    · intro a ha hprev
      let P' := (Ω \ a).filter (fun i => ∃ j ∈ a \ X, w i < w j)
      let prev := B.filter (fun b => score b < score a)
      have hA := mem_selection.mp ha
      have h₁ (b : Finset V) (hb : b ∈ prev) : ∃ i ∈ b, i ∈ P' := by
        obtain ⟨hb, hlt⟩ := Finset.mem_filter.mp hb
        have hB := mem_selection.mp hb
        have hs : (∑ i ∈ b, w i) ≤ ∑ i ∈ a, w i := by
          have fst {p q : ℕ × ℕ} (h : Prod.Lex (· < ·) (· < ·) p q) : p.1 ≤ q.1 := by
            cases h with
            | left _ _ h => exact h.le
            | right => exact le_rfl
          exact fst hlt
        obtain ⟨i, hi, j, hj, hij⟩ := cheaper w wi (fun he => (ne_of_lt (Finset.mem_filter.mp
          (show b ∈ prev from Finset.mem_filter.mpr ⟨hb,hlt⟩)).2) (congrArg score he))
          (by rw [Bcard b hb, Bcard a ha]) hs
        obtain ⟨hib, hia⟩ := Finset.mem_sdiff.mp hi
        obtain ⟨hja, hjb⟩ := Finset.mem_sdiff.mp hj
        exact ⟨i, hib, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hB.1 hib, hia⟩,
          j, Finset.mem_sdiff.mpr ⟨hja, fun h => hjb (hB.2.1 h)⟩, hij⟩⟩
      have h₂ (Y : Finset V) (haY : a ⊆ Y) (i : V) (hi : i ∈ Y) (hi' : i ∈ P') :
          ∃ b ∈ prev, b ⊆ Y := by
        obtain ⟨hiΩ, j, hj, hij⟩ := Finset.mem_filter.mp hi'
        obtain ⟨hiΩ, hia⟩ := Finset.mem_sdiff.mp hiΩ
        obtain ⟨hja, hjX⟩ := Finset.mem_sdiff.mp hj
        let b := insert i (a.erase j)
        have hin : i ∉ a.erase j := fun h => hia (Finset.mem_of_mem_erase h)
        have hc : b.card = r := by
          change (insert i (a.erase j)).card = r
          rw [Finset.card_insert_of_notMem hin, Finset.card_erase_add_one hja, Bcard a ha]
        have hb : b ∈ B := mem_selection.mpr ⟨Finset.insert_subset hiΩ ((Finset.erase_subset _ _).trans hA.1),
          fun x hx => Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨fun he => hjX (he ▸ hx), hA.2.1 hx⟩), by simp [hc], by
          obtain ⟨x,hxa,hxP⟩ := hA.2.2.2
          by_cases he : x = j
          · exact ⟨i, Finset.mem_insert_self .., small hij (he ▸ hxP)⟩
          · exact ⟨x, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he,hxa⟩),hxP⟩⟩
        have hs : (∑ x ∈ b, w x) < ∑ x ∈ a, w x := by
          rw [show b = insert i (a.erase j) from rfl, Finset.sum_insert hin]
          have := Finset.sum_erase_add a w hja
          omega
        exact ⟨b, Finset.mem_filter.mpr ⟨hb, Prod.Lex.left _ _ hs⟩,
          Finset.insert_subset hi ((Finset.erase_subset _ _).trans haY)⟩
      have hP'n : P'.Nonempty := by
        obtain ⟨b,hb⟩ := hprev
        obtain ⟨i,_,hi⟩ := h₁ b hb
        exact ⟨i,hi⟩
      have eql : (generated I prev).filter (a < ·) = selection Ω a P' rs := by
        ext Y
        simp only [Finset.mem_filter, mem_generated, mem_selection]
        constructor
        · rintro ⟨⟨hI, b, hb, hbY⟩, halt⟩
          obtain ⟨i, hib, hiP'⟩ := h₁ b hb
          obtain ⟨hΩ,_,hR,_⟩ := mem_selection.mp hI
          rcases List.mem_cons.mp hR with he | he
          · have := Finset.card_lt_card halt
            rw [Bcard a ha] at this
            omega
          · exact ⟨hΩ,halt.le,he,i,hbY hib,hiP'⟩
        · rintro ⟨hΩ,haY,hR,i,hi,hiP⟩
          have hne : a ≠ Y := by intro he; have hlt := pair.1 _ hR; have hEq := congrArg Finset.card he; rw [Bcard a ha] at hEq; omega
          obtain ⟨b,hb,hbY⟩ := h₂ Y haY i hi hiP
          obtain ⟨j,hja,hjP⟩ := hA.2.2.2
          exact ⟨⟨mem_selection.mpr ⟨hΩ,hA.2.1.trans haY,List.mem_cons_of_mem _ hR,j,haY hja,hjP⟩,
            b,hb,hbY⟩, lt_of_le_of_ne haY hne⟩
      change Nonempty (Parts (fun C => C ∈ orderComplex ((generated I prev).filter (a < ·))) _)
      rw [eql]
      exact ih a P' hA.1 (Finset.filter_subset _ _) hP'n pair.2
        (fun r' hr'' => ⟨by rw [Bcard a ha]; exact pair.1 _ hr'', (hr _ (List.mem_cons_of_mem _ hr'')).2⟩)

/-- Length-free coordinates. The last T field is the coordinatewise permission
for an orientation, so it contains all of W. A D orientation on W includes the label p. -/
inductive Q (b c : ℕ) where
  | cap (σ : Fin c → Option Bool)
  | D (t : Fin b → Bool) (ρ : Fin c → Option Bool)
  | T (τ : Fin b → Option Bool) (N : Fin c → Bool)
  deriving DecidableEq, Fintype

namespace Q

variable {b c : ℕ}

/-- The set of signed completions on each NO coordinate. -/
def noSigns : Q b c → Fin b → Set Bool
  | .cap _, _ => ∅
  | .D t _, i => {t i}
  | .T τ _, i => {a | τ i = none ∨ τ i = some a}

/-- Possible orientation signs at a PE coordinate of the poset element. -/
def peSigns : Q b c → Fin c → Set Bool
  | .cap σ, i | .D _ σ, i => {a | σ i = some a}
  | .T _ N, i => { _a : Bool | N i = true }

def level : Q b c → ℕ
  | .cap _ => 0
  | .D _ _ => 1
  | .T _ _ => 2

def Below (x y : Q b c) : Prop :=
  x.level ≤ y.level ∧ (∀ i, x.noSigns i ⊆ y.noSigns i) ∧ ∀ i, x.peSigns i ⊆ y.peSigns i

private theorem partial_signed_inj {α : Type*} {f g : α → Option Bool}
    (h : ∀ i a, f i = some a ↔ g i = some a) : f = g := by
  funext i
  cases hf : f i <;> cases hg : g i <;> grind

private theorem partial_allowed_inj {α : Type*} {f g : α → Option Bool}
    (h : ∀ i a, (f i = none ∨ f i = some a) ↔ (g i = none ∨ g i = some a)) : f = g := by
  funext i
  have ht := h i true
  have hf := h i false
  cases hx : f i with
  | none => cases hy : g i with
            | none => rfl
            | some v => cases v <;> simp_all
  | some v => cases hy : g i with
              | none => cases v <;> simp_all
              | some w => cases v <;> cases w <;> simp_all

instance : PartialOrder (Q b c) where
  le := Below
  le_refl _ := ⟨le_rfl, fun _ => Set.Subset.rfl, fun _ => Set.Subset.rfl⟩
  le_trans _ _ _ h g := ⟨h.1.trans g.1, fun i => (h.2.1 i).trans (g.2.1 i),
    fun i => (h.2.2 i).trans (g.2.2 i)⟩
  le_antisymm x y h g := by
    have hk := le_antisymm h.1 g.1
    have hn : ∀ i a, a ∈ x.noSigns i ↔ a ∈ y.noSigns i :=
      fun i a => ⟨(fun ha => h.2.1 i ha), (fun ha => g.2.1 i ha)⟩
    have hp : ∀ i a, a ∈ x.peSigns i ↔ a ∈ y.peSigns i :=
      fun i a => ⟨(fun ha => h.2.2 i ha), (fun ha => g.2.2 i ha)⟩
    cases x <;> cases y <;> try (exact False.elim (by simpa [level] using hk))
    case cap.cap σ σ' => exact congrArg Q.cap (partial_signed_inj hp)
    case D.D t ρ t' ρ' =>
      have ht : t = t' := funext fun i => (hn i (t i)).mp rfl
      cases ht
      exact congrArg (Q.D t) (partial_signed_inj hp)
    case T.T τ N τ' N' =>
      have ht : τ = τ' := partial_allowed_inj hn
      cases ht
      have hN : N = N' := by
        funext i
        have hi : N i = true ↔ N' i = true := hp i true
        cases he : N i <;> cases he' : N' i <;> simp_all
      rw [hN]

def Allowed (W : Finset (Fin c)) : Q b c → Prop
  | .cap σ => (∃ i, (σ i).isSome = true) ∧ ∀ i ∈ W, σ i = none
  | .D _ ρ => ∀ i ∈ W, (ρ i).isSome = true
  | .T τ N => suppCard τ % 2 = 1 ∧ ∀ i ∈ W, N i = true

def realize (s : Fin c → Bool) : Q b c → Vx b c
  | .cap σ => .cap (fun u => (σ u).map (fun a => (a, s u)))
  | .D t ρ => .D t (fun u => (ρ u).elim (.h (s u)) PEval.o)
  | .T τ N => .T τ (fun u => if N u then none else some (s u))

def orient : PEval → Option Bool
  | .o a => some a
  | .h _ => none

def readVx : Vx b c → Q b c
  | .cap I => .cap (fun u => (I u).map Prod.fst)
  | .D t y => .D t (fun u => orient (y u))
  | .T τ z => .T τ (fun u => (z u).isNone)
  | .f _ _ _ => .cap (fun _ => none)

@[simp] theorem read_realize (s : Fin c → Bool) (q : Q b c) : readVx (realize s q) = q := by
  cases q with
  | cap σ =>
    apply congrArg Q.cap
    funext u
    cases hu : σ u <;> simp [hu]
  | D t ρ =>
    apply congrArg (Q.D t)
    funext u
    cases hu : ρ u <;> simp [hu, orient]
  | T τ N =>
    apply congrArg (Q.T τ)
    funext u
    cases hu : N u <;> simp [hu]

theorem realize_read {v : Vx l.length m.length} (hv : v ∈ VsW l m s W) (hne : W.Nonempty) :
    realize s (readVx v) = v := by
  cases v with
  | T τ z =>
    apply congrArg (Vx.T τ)
    funext i
    rcases mem_T_halves hv i with h | ⟨_, h⟩ <;> simp [h]
  | cap I =>
    apply congrArg Vx.cap
    funext i
    cases hi : I i with
    | none => simp [hi]
    | some item =>
      obtain ⟨o, hh⟩ := item
      have := (mem_cap_half hv hi).2
      simp [hi, this]
  | D t y =>
    apply congrArg (Vx.D t)
    funext i
    cases hi : y i with
    | o a => simp [hi, orient]
    | h a => simp [hi, orient, (mem_D_half hv hi).2]
  | f t j e => exact False.elim (no_subdivision hne t j e hv)

private theorem cap_size_bound (row : IsRow l m) (I : Fin m.length → Option (Bool × Bool)) :
    capSize m I + 2 ≤ rk l m := by
  have hl : l.length ≤ l.sum := by
    rw [← sum_get l]
    have h : (∑ _i : Fin l.length, 1) ≤ ∑ i : Fin l.length, l.get i :=
      Finset.sum_le_sum (fun i _ => by
        have := row.1 (l.get i) (List.get_mem l i)
        omega)
    simpa using h
  have hm : capSize m I ≤ m.sum := by
    rw [← sum_get m]
    unfold capSize
    apply Finset.sum_le_sum
    intro i _
    split <;> simp
  unfold rk
  have := row.2.2.1
  omega

theorem read_allowed {v : Vx l.length m.length} (hv : v ∈ VsW l m s W) (hne : W.Nonempty) :
    (readVx v).Allowed W := by
  have hver : isVx l m v = true :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
  cases v with
  | cap I =>
    simp only [isVx, Bool.and_eq_true, decide_eq_true_eq] at hver
    obtain ⟨i, hi⟩ := hver.1
    constructor
    · exact ⟨i, by simpa using hi⟩
    · intro j hj
      simp [cap_none_on_W hv hj]
  | D t y =>
    intro i hi
    have ho := oriented_on_W hv i hi
    cases he : y i <;> simp_all [orient, PEval.isH]
  | T τ z =>
    simp only [isVx, Bool.and_eq_true, decide_eq_true_eq] at hver
    refine ⟨hver.1, ?_⟩
    intro i hi
    rcases mem_T_halves hv i with he | ⟨hn, _⟩
    · simp [he]
    · exact (hn hi).elim
  | f t j e => exact (no_subdivision hne t j e hv).elim

private theorem mem_VsW_iff {v : Vx l.length m.length} :
    v ∈ VsW l m s W ↔ isVx l m v = true ∧
      inVs l m s v = true ∧ inVs l m (flipOn m s W) v = true := by
  simp [VsW, verts]

theorem realize_allowed (row : IsRow l m) (hne : W.Nonempty)
    (q : Q l.length m.length) (h : q.Allowed W) : q.realize s ∈ VsW l m s W := by
  classical
  apply mem_VsW_iff.mpr
  cases q with
  | cap σ =>
    let I : Fin m.length → Option (Bool × Bool) := fun u => (σ u).map (fun a => (a, s u))
    obtain ⟨hs, hw⟩ := h
    have hi : ∃ u, (I u).isSome = true := by
      obtain ⟨i, hi⟩ := hs
      exact ⟨i, by simpa [I] using hi⟩
    have hm : ∀ u o hh, I u = some (o, hh) → u ∉ W ∧ hh = s u := by
      intro u o hh he
      constructor
      · intro hu
        simp [I, hw u hu] at he
      · cases hv : σ u <;> simp_all [I]
    change isVx l m (.cap I) = true ∧ _
    refine ⟨by simp [isVx, hi, cap_size_bound row I], ?_⟩
    change decide (∀ u o hh, I u = some (o, hh) → hh = s u) = true ∧
      decide (∀ u o hh, I u = some (o, hh) → hh = flipOn m s W u) = true
    simp only [decide_eq_true_eq]
    exact ⟨fun u o hh he => (hm u o hh he).2, fun u o hh he => by
      simpa [flipOn, (hm u o hh he).1] using (hm u o hh he).2⟩
  | D t ρ =>
    let y : Fin m.length → PEval := fun u => (ρ u).elim (.h (s u)) PEval.o
    have hm : ∀ u a, y u = .h a → u ∉ W ∧ a = s u := by
      intro u a he
      cases hr : ρ u with
      | none =>
        have hnot : u ∉ W := fun hw => by simpa [hr] using h u hw
        exact ⟨hnot, by simpa [y, hr, eq_comm] using he⟩
      | some _ => simp [y, hr] at he
    change true = true ∧ decide (∀ u a, y u = .h a → a = s u) = true ∧
      decide (∀ u a, y u = .h a → a = flipOn m s W u) = true
    simp only [decide_eq_true_eq, eq_self, true_and]
    exact ⟨fun u a he => (hm u a he).2, fun u a he => by
      simpa [flipOn, (hm u a he).1] using (hm u a he).2⟩
  | T τ N =>
    let z : Fin m.length → Option Bool := fun u => if N u then none else some (s u)
    obtain ⟨ho, hw⟩ := h
    obtain ⟨u, hu⟩ := hne
    have hz : z u = none := by simp [z, hw u hu]
    have hs := size_of_disjoint (τ := τ) (z := z) (I := fun _ => none) row ho
      (fun _ => Or.inl rfl) ⟨u, rfl, hz⟩
    have hsize : labelSize l m τ z + 3 ≤ rk l m := by simpa [capSize] using hs
    change isVx l m (.T τ z) = true ∧ _
    refine ⟨by simp [isVx, ho, hsize], ?_⟩
    change decide (∀ i, z i = none ∨ z i = some (s i)) = true ∧
      decide (∀ i, z i = none ∨ z i = some (flipOn m s W i)) = true
    simp only [decide_eq_true_eq]
    exact ⟨fun i => by cases hi : N i <;> simp [z, hi], fun i => by
      by_cases hi : i ∈ W
      · simp [z, hw i hi]
      · cases hN : N i <;> simp [z, hN, flipOn, hi]⟩

noncomputable def vertexEquiv (row : IsRow l m) (hne : W.Nonempty) :
    {v // v ∈ VsW l m s W} ≃ {q : Q l.length m.length // q.Allowed W} where
  toFun v := ⟨readVx v.1, read_allowed v.2 hne⟩
  invFun q := ⟨q.1.realize s, realize_allowed row hne q.1 q.2⟩
  left_inv v := Subtype.ext (realize_read v.2 hne)
  right_inv q := Subtype.ext (read_realize s q.1)

private def Ext {ι α : Type*} (f g : ι → Option α) : Prop :=
  ∀ i, f i = none ∨ f i = g i

private theorem ext_iff_some {ι α : Type*} (f g : ι → Option α) :
    Ext f g ↔ ∀ i a, f i = some a → g i = some a := by
  constructor
  · intro h i a hf
    rcases h i with h | h <;> grind
  · intro h i
    cases hf : f i with
    | none => simp
    | some a => exact Or.inr (h i a hf).symm

private theorem free_subset {x y : Option Bool} :
    ({a | x = none ∨ x = some a} : Set Bool) ⊆ {a | y = none ∨ y = some a} ↔
      y = none ∨ y = x := by
  change (∀ ⦃a : Bool⦄, _ → _) ↔ _
  cases x with
  | none =>
    cases y with
    | none => simp
    | some b => cases b <;> simp <;> decide
  | some a => cases y with
    | none => simp
    | some b => cases a <;> cases b <;> decide

private theorem below_cc {σ σ' : Fin c → Option Bool} :
    (Q.cap σ : Q b c) ≤ .cap σ' ↔ Ext σ σ' := by
  change Below _ _ ↔ _
  simp only [Below, level, le_refl, true_and, noSigns, Set.empty_subset,
    implies_true, peSigns, ext_iff_some] <;> rfl

private theorem below_cd {σ ρ : Fin c → Option Bool} {t : Fin b → Bool} :
    (Q.cap σ : Q b c) ≤ .D t ρ ↔ Ext σ ρ := by
  change Below _ _ ↔ _
  simp only [Below, level, Nat.zero_le, true_and, noSigns, Set.empty_subset,
    implies_true, peSigns, ext_iff_some] <;> rfl

private theorem below_ct {σ : Fin c → Option Bool} {τ : Fin b → Option Bool} {N : Fin c → Bool} :
    (Q.cap σ : Q b c) ≤ .T τ N ↔ ∀ i a, σ i = some a → N i = true := by
  change Below _ _ ↔ _
  simp only [Below, level, Nat.zero_le, true_and, noSigns, Set.empty_subset,
    implies_true, peSigns] <;> rfl

private theorem below_dd {ρ ρ' : Fin c → Option Bool} {t t' : Fin b → Bool} :
    (Q.D t ρ : Q b c) ≤ .D t' ρ' ↔ t = t' ∧ Ext ρ ρ' := by
  change Below _ _ ↔ _
  simp only [Below, level, le_refl, true_and, noSigns, Set.singleton_subset_iff,
    Set.mem_singleton_iff, peSigns, ext_iff_some]
  exact and_congr ⟨fun h => funext h, fun h => congrFun h⟩ Iff.rfl

private theorem below_dt {ρ : Fin c → Option Bool} {t : Fin b → Bool}
    {τ : Fin b → Option Bool} {N : Fin c → Bool} :
    (Q.D t ρ : Q b c) ≤ .T τ N ↔
    (∀ i, τ i = none ∨ τ i = some (t i)) ∧ ∀ i a, ρ i = some a → N i = true := by
  change Below _ _ ↔ _
  simp only [Below, level, show 1 ≤ 2 by decide, true_and, noSigns, Set.singleton_subset_iff,
    Set.mem_setOf_eq, peSigns] <;> rfl

private theorem below_tt {τ τ' : Fin b → Option Bool} {N N' : Fin c → Bool} :
    (Q.T τ N : Q b c) ≤ .T τ' N' ↔ Ext τ' τ ∧ ∀ i, N i = true → N' i = true := by
  change Below _ _ ↔ _
  simp only [Below, level, le_refl, true_and, noSigns, free_subset, peSigns]
  change (_ ∧ ∀ i, ∀ ⦃a : Bool⦄, N i = true → N' i = true) ↔ _
  exact and_congr Iff.rfl ⟨fun h i hi => @h i true hi, fun h i _ hi => h i hi⟩

private theorem not_below_level {x y : Q b c} (h : y.level < x.level) : ¬ x ≤ y :=
  fun hle => (not_le_of_gt h) hle.1

private theorem ext_map_cap {σ σ' : Fin c → Option Bool} (s : Fin c → Bool) :
    ext (fun i => (σ i).map (fun a => (a, s i)))
        (fun i => (σ' i).map (fun a => (a, s i))) = true ↔ Ext σ σ' := by
  simp only [ext, decide_eq_true_eq, Ext]
  apply forall_congr'
  intro i
  cases σ i <;> cases σ' i <;> simp

private theorem yLe_realize (m : List ℕ) (s : Fin m.length → Bool)
    (ρ ρ' : Fin m.length → Option Bool) :
    yLe m (fun i => (ρ i).elim (.h (s i)) PEval.o)
      (fun i => (ρ' i).elim (.h (s i)) PEval.o) = true ↔ Ext ρ ρ' := by
  simp only [yLe, decide_eq_true_eq, Ext]
  apply forall_congr'
  intro i
  cases ρ i <;> cases ρ' i <;> simp [PEval.isH]

private theorem ext_T_mask (N N' s : Fin c → Bool) :
    ext (fun i => if N i then none else some (s i))
        (fun i => if N' i then none else some (s i)) = true ↔
      ∀ i, N' i = true → N i = true := by
  simp only [ext, decide_eq_true_eq]
  apply forall_congr'
  intro i
  cases N i <;> cases N' i <;> simp

private theorem realize_ne {x y : Q b c} (s : Fin c → Bool) (h : x ≠ y) :
    x.realize s ≠ y.realize s := by
  intro he
  exact h (by simpa using congrArg readVx he)

private theorem rule_realize (row : IsRow l m) (hw : W.Nonempty)
    (x y : Q l.length m.length) (hx : x.Allowed W) (hy : y.Allowed W) (hne : x ≠ y) :
    rule l m (x.realize s) (y.realize s) = true ↔
      (match x, y with | .T .., .T .. => y ≤ x | _, _ => x ≤ y) := by
  classical
  have vx := realize_allowed (s := s) row hw x hx
  have vy := realize_allowed (s := s) row hw y hy
  have hh := realize_ne s hne
  cases x with
  | cap σ =>
    let I := fun i => (σ i).map (fun a => (a, s i))
    cases y with
    | cap σ' =>
      let I' := fun i => (σ' i).map (fun a => (a, s i))
      have hd : I ≠ I' := fun he => hh (congrArg Vx.cap he)
      change (ext I I' && !decide (I = I')) = true ↔ _
      simp only [hd, decide_false, Bool.not_false, Bool.and_true, below_cc]
      exact ext_map_cap s
    | D t ρ =>
      let Y := fun i => (ρ i).elim (.h (s i)) PEval.o
      have hn : allH m Y = false := no_allH vy hw
      obtain ⟨u, hu⟩ := hw
      have hex : ∃ i, I i = none ∧ (Y i).isH = false :=
        ⟨u, cap_none_on_W vx hu, oriented_on_W vy u hu⟩
      change rule l m (.cap I) (.D t Y) = true ↔ _
      simp only [rule, hn, Bool.false_and, Bool.or_false, hex, decide_true, Bool.and_true,
        decide_eq_true_eq, below_cd, ext_iff_some]
      apply forall_congr'
      intro i
      cases hs : σ i <;> cases hr : ρ i <;> simp [I, Y, hs, hr, eq_comm]
    | T τ N =>
      let z := fun i => if N i then none else some (s i)
      change rule l m (.cap I) (.T τ z) = true ↔ _
      simp only [rule, Bool.and_eq_true, decide_eq_true_eq, below_ct]
      have hdis : (∀ i, (I i).isNone = true ∨ (z i).isNone = true) ↔
          (∀ i a, σ i = some a → N i = true) := by
        apply forall_congr'
        intro i
        cases hs : σ i <;> cases hn : N i <;> simp [I, z, hs, hn]
      constructor
      · exact fun h => hdis.mp h.1
      · intro he
        have hd := hdis.mpr he
        refine ⟨hd, size_of_disjoint row hy.1 ?_ ?_⟩
        · intro i
          simpa only [Option.isNone_iff_eq_none] using hd i
        · obtain ⟨u, hu⟩ := hw
          exact ⟨u, cap_none_on_W vx hu, by simp [z, hy.2 u hu]⟩
  | D t ρ =>
    let Y := fun i => (ρ i).elim (.h (s i)) PEval.o
    cases y with
    | cap σ' =>
      exact iff_of_false (by simp [realize, rule]) (not_below_level (by simp [level]))
    | D t' ρ' =>
      let Y' := fun i => (ρ' i).elim (.h (s i)) PEval.o
      have hn : allH m Y = false := no_allH vx hw
      change rule l m (.D t Y) (.D t' Y') = true ↔ _
      have hyLe : yLe m Y Y' = true ↔ Ext ρ ρ' := yLe_realize m s ρ ρ'
      by_cases ht : t = t'
      · have hd : Y ≠ Y' := fun hY => hh (by change Vx.D t Y = Vx.D t' Y'; rw [ht, hY])
        simp [rule, bothColour, hn, ht, hd, below_dd, hyLe]
      · simp [rule, bothColour, hn, ht, below_dd]
    | T τ N =>
      let z := fun i => if N i then none else some (s i)
      change rule l m (.D t Y) (.T τ z) = true ↔ _
      simp only [rule, Bool.and_eq_true, decide_eq_true_eq, below_dt]
      apply and_congr_right
      intro _
      apply forall_congr'
      intro i
      cases hr : ρ i <;> cases hn : N i <;> simp [z, Y, hr, hn]
  | T τ N =>
    let z := fun i => if N i then none else some (s i)
    cases y with
    | cap σ => exact iff_of_false (by simp [realize, rule]) (not_below_level (by simp [level]))
    | D t ρ => exact iff_of_false (by simp [realize, rule]) (not_below_level (by simp [level]))
    | T τ' N' =>
      let z' := fun i => if N' i then none else some (s i)
      have hd : ¬ (τ = τ' ∧ z = z') := fun he =>
        hh (by change Vx.T τ z = Vx.T τ' z'; rw [he.1, he.2])
      change rule l m (.T τ z) (.T τ' z') = true ↔ _
      have hτ : ext τ τ' = true ↔ Ext τ τ' := by simp [ext, Ext]
      have hN : ext z z' = true ↔ ∀ i, N' i = true → N i = true := ext_T_mask N N' s
      have hneg : (decide (τ = τ') && decide (z = z')) = false := by
        by_cases ht : τ = τ'
        · have hz : z ≠ z' := fun h => hd ⟨ht, h⟩
          simp [hz]
        · simp [ht]
      simp only [rule, hneg, Bool.not_false, Bool.and_true, Bool.and_eq_true, hτ, hN, below_tt]

theorem comparable_iff_adj (row : IsRow l m) (hw : W.Nonempty)
    (x y : Q l.length m.length) (hx : x.Allowed W) (hy : y.Allowed W) (hne : x ≠ y) :
    adjSd l m (x.realize s) (y.realize s) = true ↔ x ≤ y ∨ y ≤ x := by
  have hr := rule_realize (s := s) row hw x y hx hy hne
  have hr' := rule_realize (s := s) row hw y x hy hx (Ne.symm hne)
  have hv := realize_allowed (s := s) row hw x hx
  cases x <;> cases y <;>
    simp only [realize, adjSd, isBC, adjB, bothColour,
      Bool.not_false, Bool.and_true, Bool.or_eq_true] at *
  all_goals first
    | exact hr.or hr'
    | exact (hr.or hr').trans or_comm
    | have hn := no_allH hv hw
      simp only [hn, Bool.false_and, Bool.not_false, Bool.and_true, Bool.or_eq_true]
      exact hr.or hr'

/-- The induced flag complex consists exactly of the chains of the length-free model. -/
theorem face_iff_chain (row : IsRow l m) (hw : W.Nonempty)
    (C : Finset (Vx l.length m.length)) :
    C ∈ F1.induced (Bsd l m) (VsW l m s W) ↔ C ⊆ VsW l m s W ∧
      ∀ x ∈ C, ∀ y ∈ C, readVx x ≤ readVx y ∨ readVx y ≤ readVx x := by
  rw [mem_induced_iff]
  apply and_congr_right
  intro hs
  have hp (x y) (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) :
      adjSd l m x y = true ↔ readVx x ≤ readVx y ∨ readVx y ≤ readVx x := by
    have h := realize_read (hs hx) hw
    have h' := realize_read (hs hy) hw
    have hd : readVx x ≠ readVx y := fun he => hne (h.symm.trans ((congrArg (realize s) he).trans h'))
    simpa only [h, h'] using comparable_iff_adj (s := s) row hw (readVx x) (readVx y)
      (read_allowed (hs hx) hw) (read_allowed (hs hy) hw) hd
  constructor
  · intro he x hx y hy
    by_cases h : x = y
    · subst y
      exact Or.inl le_rfl
    · exact (hp x y hx hy h).mp (he x hx y hy h)
  · intro he x hx y hy h
    exact (hp x y hx hy h).mpr (he x hx y hy)

/-- In a full-width mask representation, N contains W, while a D orientation has
an entry at every point of W. These entries are removed when computing the rank. -/
def rank (W : Finset (Fin c)) : Q b c → ℕ
  | .cap σ => suppCard σ
  | .D _ ρ => suppCard ρ - W.card + 1
  | .T τ N => (Finset.univ.filter (fun i => N i = true)).card - W.card +
      1 + (b - suppCard τ + 1) / 2

def support {ι α : Type*} [Fintype ι] (f : ι → Option α) : Finset ι :=
  Finset.univ.filter (fun i => (f i).isSome = true)

private theorem support_subset {ι α : Type*} [Fintype ι] {f g : ι → Option α}
    (h : Ext f g) : support f ⊆ support g := by
  intro i hi
  have hf := (Finset.mem_filter.mp hi).2
  rcases h i with he | he
  · simp [he] at hf
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he ▸ hf⟩

private theorem support_strict {ι α : Type*} [Fintype ι] {f g : ι → Option α}
    (h : Ext f g) (hn : f ≠ g) : (support f).card < (support g).card := by
  classical
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨support_subset h, ?_⟩
  intro he
  apply hn
  funext i
  rcases h i with hi | hi
  · have hnot : i ∉ support g := by rw [← he]; simp [support, hi]
    cases hg : g i with
    | none => exact hi
    | some v => exact (hnot (by simp [support, hg])).elim
  · exact hi

private theorem W_card_le_D {W : Finset (Fin c)} {ρ : Fin c → Option Bool}
    (hw : ∀ i ∈ W, (ρ i).isSome = true) :
    W.card ≤ (support ρ).card := by
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw i hi⟩

private theorem cap_card_room {W : Finset (Fin c)} {σ : Fin c → Option Bool}
    (hw : ∀ i ∈ W, σ i = none) : (support σ).card + W.card ≤ c := by
  have hd : Disjoint (support σ) W := by
    apply Finset.disjoint_left.mpr
    intro i hi hiW
    have he := (Finset.mem_filter.mp hi).2
    simp [hw i hiW] at he
  rw [← Finset.card_union_of_disjoint hd]
  simpa using Finset.card_le_univ (support σ ∪ W)

theorem rank_le {W : Finset (Fin c)} (even_b : b % 2 = 0)
    (q : Q b c) (hq : q.Allowed W) : q.rank W ≤ c - W.card + b / 2 + 1 := by
  cases q with
  | cap σ =>
    have hc := cap_card_room hq.2
    change (support σ).card ≤ _
    omega
  | D t ρ =>
    have hc : (support ρ).card ≤ c := by simpa using Finset.card_le_univ (support ρ)
    change (support ρ).card - W.card + 1 ≤ _
    omega
  | T τ N =>
    have hc : (Finset.univ.filter (fun i => N i = true)).card ≤ c := by
      simpa using Finset.card_le_univ (Finset.univ.filter (fun i => N i = true))
    have ho := hq.1
    have ht : suppCard τ ≤ b := by
      simpa [suppCard, support] using Finset.card_le_univ (support τ)
    simp only [rank]
    omega

private theorem disjoint_cap {W : Finset (Fin c)} {σ : Fin c → Option Bool}
    (hw : ∀ i ∈ W, σ i = none) : Disjoint (support σ) W := by
  apply Finset.disjoint_left.mpr
  intro i hi hiW
  have he := (Finset.mem_filter.mp hi).2
  simp [hw i hiW] at he

def mask (N : Fin c → Bool) := Finset.univ.filter fun i => N i = true

private theorem support_le_mask {ρ : Fin c → Option Bool} {N : Fin c → Bool}
    (h : ∀ i a, ρ i = some a → N i = true) : support ρ ⊆ mask N := by
  intro i hi
  have hs := (Finset.mem_filter.mp hi).2
  cases he : ρ i with
  | none => simp [he] at hs
  | some a => exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, h i a he⟩

private theorem mask_mono {N N' : Fin c → Bool}
    (h : ∀ i, N i = true → N' i = true) : mask N ⊆ mask N' :=
  fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, h i (Finset.mem_filter.mp hi).2⟩

private theorem mask_inj {N N' : Fin c → Bool} (h : mask N = mask N') : N = N' := by
  funext i
  have he : i ∈ mask N ↔ i ∈ mask N' := by rw [h]
  simpa [mask] using he

private theorem no_headroom {τ : Fin b → Option Bool} (he : b % 2 = 0)
    (ho : suppCard τ % 2 = 1) : suppCard τ < b := by
  have hc : (support τ).card ≤ b := by simpa using Finset.card_le_univ (support τ)
  change suppCard τ ≤ b at hc
  omega

theorem rank_strict {W : Finset (Fin c)} (hb : b % 2 = 0)
    {x y : Q b c} (hx : x.Allowed W) (hy : y.Allowed W)
    (h : x ≤ y) (hne : x ≠ y) : x.rank W < y.rank W := by
  have hl := h.1
  cases x with
  | cap σ =>
    cases y with
    | cap σ' =>
      exact support_strict (below_cc.mp h) (fun he => hne (congrArg Q.cap he))
    | D t ρ =>
      have ha := support_subset (below_cd.mp h)
      have hw : W ⊆ support ρ := fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy i hi⟩
      have hc := Finset.card_le_card (Finset.union_subset ha hw)
      rw [Finset.card_union_of_disjoint (disjoint_cap hx.2)] at hc
      change (support σ).card < (support ρ).card - W.card + 1
      omega
    | T τ N =>
      have ha := support_le_mask (below_ct.mp h)
      have hw : W ⊆ mask N := fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.2 i hi⟩
      have hc := Finset.card_le_card (Finset.union_subset ha hw)
      rw [Finset.card_union_of_disjoint (disjoint_cap hx.2)] at hc
      change (support σ).card < (mask N).card - W.card + 1 + _
      omega
  | D t ρ =>
    cases y with
    | cap _ => simp [level] at hl
    | D t' ρ' =>
      obtain ⟨ht, hg⟩ := below_dd.mp h
      subst t'
      have hc := support_strict hg (fun he => hne (congrArg (Q.D t) he))
      have hw := W_card_le_D hx
      change (support ρ).card - W.card + 1 < (support ρ').card - W.card + 1
      omega
    | T τ N =>
      have hc := Finset.card_le_card (support_le_mask (below_dt.mp h).2)
      have hh := no_headroom hb hy.1
      change (support ρ).card - W.card + 1 < (mask N).card - W.card + 1 + (b - suppCard τ + 1) / 2
      omega
  | T τ N =>
    cases y with
    | cap _ => simp [level] at hl
    | D _ _ => simp [level] at hl
    | T τ' N' =>
      obtain ⟨ht, hN⟩ := below_tt.mp h
      have hc := Finset.card_le_card (mask_mono hN)
      have hw : W.card ≤ (mask N).card := Finset.card_le_card
        (fun i (hi : i ∈ W) => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2 i hi⟩)
      have ht₁ := no_headroom hb hx.1
      have ht₂ := no_headroom hb hy.1
      have ho := hx.1
      have ho' := hy.1
      change (mask N).card - W.card + 1 + (b - suppCard τ + 1) / 2 <
        (mask N').card - W.card + 1 + (b - suppCard τ' + 1) / 2
      by_cases he : τ' = τ
      · subst τ'
        have hne' : mask N ≠ mask N' := fun eq => hne (congrArg (Q.T τ) (mask_inj eq))
        have hm := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mask_mono hN, hne'⟩)
        omega
      · have hs : suppCard τ' < suppCard τ := support_strict ht he
        omega

theorem rank_pos {W : Finset (Fin c)} (q : Q b c) (h : q.Allowed W) : 0 < q.rank W := by
  cases q with
  | cap σ =>
    obtain ⟨u, hu⟩ := h.1
    exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
  | D _ _ => simp [rank]
  | T τ N => simp [rank]

theorem face_card_le (row : IsRow l m) (hw : W.Nonempty) {C : Finset (Vx l.length m.length)}
    (hc : C ∈ F1.induced (Bsd l m) (VsW l m s W)) :
    C.card ≤ m.length - W.card + l.length / 2 + 1 := by
  classical
  obtain ⟨hv, hchain⟩ := (face_iff_chain row hw C).mp hc
  let r := fun x : Vx l.length m.length => (readVx x).rank W
  have hinj : Set.InjOn r (C : Set (Vx l.length m.length)) := by
    intro x hx y hy eq
    by_contra hne
    have hd : readVx x ≠ readVx y := fun he => hne ((realize_read (hv hx) hw).symm.trans
      ((congrArg (realize s) he).trans (realize_read (hv hy) hw)))
    have hqa := read_allowed (hv hx) hw
    have hqb := read_allowed (hv hy) hw
    rcases hchain x hx y hy with h | h
    · exact (rank_strict row.2.2.2.1 hqa hqb h hd).ne eq
    · exact (rank_strict row.2.2.2.1 hqb hqa h (Ne.symm hd)).ne eq.symm
  have hs : C.image r ⊆ Finset.Icc 1 (m.length - W.card + l.length / 2 + 1) := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    have hq := read_allowed (hv hx) hw
    exact Finset.mem_Icc.mpr ⟨rank_pos _ hq, rank_le row.2.2.2.1 _ hq⟩
  have hb := Finset.card_le_card hs
  rw [Finset.card_image_of_injOn hinj] at hb
  simpa using hb

private def trim {ι α : Type*} [DecidableEq ι] (f : ι → Option α) (A : Finset ι) :=
  fun i => if i ∈ A then f i else none

private theorem support_trim {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Option α) {A : Finset ι} (hA : A ⊆ support f) :
    support (trim f A) = A := by
  ext i
  simp only [support, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi : i ∈ A
  · have he := (Finset.mem_filter.mp (hA hi)).2
    simp [support, trim, hi, he]
  · simp [support, trim, hi]

private theorem ext_trim {ι α : Type*} [Fintype ι] [DecidableEq ι]
    {f g : ι → Option α} {A : Finset ι} (he : Ext f g) (hA : support f ⊆ A) :
    Ext f (trim g A) := by
  intro i
  rcases hf : f i with _ | a
  · exact Or.inl rfl
  · have hi : i ∈ support f := by simp [support, hf]
    exact Or.inr (by simpa [trim, hA hi, hf] using (he i).resolve_left (by simp [hf]))

private theorem trim_ext {ι α : Type*} [DecidableEq ι] (g : ι → Option α) (A : Finset ι) :
    Ext (trim g A) g := by
  intro i
  by_cases hi : i ∈ A <;> simp [trim, hi]

private theorem mem_support_iff {ι α : Type*} [Fintype ι] (g : ι → Option α) (i : ι) :
    i ∈ support g ↔ (g i).isSome = true := by simp [support]

private theorem signed_interp {ι α : Type*} [Fintype ι] [DecidableEq ι]
    {f g : ι → Option α} (h : Ext f g) (k : ℕ)
    (lo : (support f).card ≤ k) (hi : k ≤ (support g).card) :
    ∃ z, Ext f z ∧ Ext z g ∧ (support z).card = k := by
  obtain ⟨U, hU, hU', hk⟩ := Finset.exists_subsuperset_card_eq (support_subset h) lo hi
  exact ⟨trim g U, ext_trim h hU, trim_ext g U, by rw [support_trim g hU', hk]⟩

private def addW {W : Finset (Fin c)} (σ ρ : Fin c → Option Bool) :=
  fun i => if i ∈ W then ρ i else σ i

private theorem addW_cap {W : Finset (Fin c)} {σ ρ : Fin c → Option Bool}
    (hw : ∀ i ∈ W, σ i = none) : Ext σ (addW (W := W) σ ρ) := by
  intro i
  by_cases hi : i ∈ W <;> simp [addW, hi, *]

private theorem addW_all {W : Finset (Fin c)} (σ : Fin c → Option Bool)
    {ρ : Fin c → Option Bool} (hw : ∀ i ∈ W, (ρ i).isSome = true) :
    ∀ i ∈ W, (addW (W := W) σ ρ i).isSome = true := by
  intro i hi
  simp [addW, hi, hw i hi]

private theorem addW_support {W : Finset (Fin c)} (σ : Fin c → Option Bool)
    {ρ : Fin c → Option Bool} (hw : ∀ i ∈ W, (ρ i).isSome = true) :
    support (addW (W := W) σ ρ) = support σ ∪ W := by
  ext i
  simp only [Finset.mem_union, mem_support_iff]
  by_cases hi : i ∈ W <;> simp [addW, hi, *]

private theorem rank_addW {W : Finset (Fin c)} {σ ρ : Fin c → Option Bool}
    {t : Fin b → Bool} (hσ : ∀ i ∈ W, σ i = none) (hρ : ∀ i ∈ W, (ρ i).isSome = true) :
    rank W (.D t (addW (W := W) σ ρ)) = rank W (.cap σ : Q b c) + 1 := by
  change (support (addW (W := W) σ ρ)).card - W.card + 1 = (support σ).card + 1
  rw [addW_support σ hρ, Finset.card_union_of_disjoint (disjoint_cap hσ)]
  omega

private theorem ext_full (f : Fin b → Option Bool) :
    ∀ i, f i = none ∨ f i = some ((f i).getD false) := by
  intro i
  cases h : f i <;> simp

private theorem mask_iff (N : Fin c → Bool) (i : Fin c) : i ∈ mask N ↔ N i = true := by
  simp [mask]

private theorem mask_of_finset (A : Finset (Fin c)) : mask (fun i => decide (i ∈ A)) = A := by
  ext i
  simp [mask]

private theorem step_TT {W : Finset (Fin c)} (hb : b % 2 = 0)
    {τ τ' : Fin b → Option Bool} {N N' : Fin c → Bool}
    (hx : (Q.T τ N).Allowed W) (hy : (Q.T τ' N').Allowed W)
    (h : Q.T τ N ≤ Q.T τ' N') (hk : rank W (.T τ N) < rank W (.T τ' N')) :
    ∃ z, z.Allowed W ∧ Q.T τ N ≤ z ∧ z ≤ Q.T τ' N' ∧ z.rank W = rank W (.T τ N) + 1 := by
  obtain ⟨hτ, hN⟩ := below_tt.mp h
  have hw : W ⊆ mask N := fun i hi => (mask_iff N i).mpr (hx.2 i hi)
  have hWN := Finset.card_le_card hw
  by_cases he : mask N = mask N'
  · have eN := mask_inj he
    subst N'
    have ht : τ' ≠ τ := by rintro rfl; exact (lt_irrefl _ hk)
    have hc : suppCard τ' < suppCard τ := support_strict hτ ht
    have ho := hx.1
    have ho' := hy.1
    obtain ⟨a, ha', ha, ka⟩ := signed_interp hτ (suppCard τ - 2)
      (show suppCard τ' ≤ _ by omega) (show suppCard τ - 2 ≤ _ by change _ ≤ suppCard τ; omega)
    change suppCard a = suppCard τ - 2 at ka
    have hh := no_headroom hb hx.1
    exact ⟨.T a N, ⟨by omega, hx.2⟩,
      below_tt.mpr ⟨ha, fun _ h => h⟩, below_tt.mpr ⟨ha', fun _ h => h⟩,
      by simp only [rank]; omega⟩
  · have hi := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mask_mono hN, he⟩)
    obtain ⟨A, ha, ha', ka⟩ := Finset.exists_subsuperset_card_eq (mask_mono hN)
      (Nat.le_succ _) hi
    let P := fun i => decide (i ∈ A)
    have hp : mask P = A := mask_of_finset A
    have hl : ∀ i, N i = true → P i = true := fun i hn => decide_eq_true (ha ((mask_iff N i).mpr hn))
    have hu : ∀ i, P i = true → N' i = true := fun i hP => (mask_iff N' i).mp (ha' (of_decide_eq_true hP))
    refine ⟨.T τ P, ⟨hx.1, fun i hi => hl i (hx.2 i hi)⟩,
      below_tt.mpr ⟨fun _ => Or.inr rfl, hl⟩, below_tt.mpr ⟨hτ, hu⟩, ?_⟩
    change (mask P).card - W.card + 1 + _ = (mask N).card - W.card + 1 + _ + 1
    rw [hp, ka]
    omega

private theorem step_DT {W : Finset (Fin c)} (hb : b % 2 = 0)
    {t : Fin b → Bool} {ρ : Fin c → Option Bool} {τ : Fin b → Option Bool} {N : Fin c → Bool}
    (hx : (Q.D t ρ).Allowed W) (hy : (Q.T τ N).Allowed W) (h : Q.D t ρ ≤ Q.T τ N) :
    ∃ z, z.Allowed W ∧ Q.D t ρ ≤ z ∧ z ≤ Q.T τ N ∧ z.rank W = rank W (.D t ρ) + 1 := by
  obtain ⟨hτ, hN⟩ := below_dt.mp h
  have hs := support_le_mask hN
  have hw := W_card_le_D hx
  by_cases he : support ρ = mask N
  · have hlt := no_headroom hb hy.1
    have hmiss : ∃ j, τ j = none := by
      by_contra! hf
      have hall : ∀ i, (τ i).isSome = true := by
        intro i
        cases hu : τ i <;> simp_all
      simp [suppCard, hall] at hlt
    obtain ⟨j, hj⟩ := hmiss
    let A := Finset.univ.erase j
    let f := fun i => some (t i)
    let g := trim f A
    have hall : ∀ i, i ∈ support f := fun i => (mem_support_iff f i).mpr rfl
    have hg : support g = A := support_trim f (fun i _ => hall i)
    have hc : suppCard g = b - 1 := by
      change (support g).card = _
      simp [hg, A]
    have hA : support τ ⊆ A := by
      intro i hi
      apply Finset.mem_erase.mpr
      refine ⟨?_, Finset.mem_univ _⟩
      intro e
      subst i
      simpa [hj] using (mem_support_iff τ j).mp hi
    have het : Ext τ g := ext_trim hτ hA
    have hgt : Ext g f := trim_ext _ _
    have hbc : 1 ≤ b := by omega
    refine ⟨.T g N, ⟨by omega, hy.2⟩, below_dt.mpr ⟨hgt, hN⟩,
      below_tt.mpr ⟨het, fun _ h => h⟩, ?_⟩
    change (mask N).card - W.card + 1 + (b - suppCard g + 1) / 2 =
      (support ρ).card - W.card + 1 + 1
    rw [← he, hc]
    omega
  · have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs, he⟩)
    let f := fun i => some ((ρ i).getD false)
    let g := trim f (mask N)
    have hg : support g = mask N := support_trim f (fun i _ => (mem_support_iff f i).mpr rfl)
    have hext : Ext ρ g := ext_trim (ext_full ρ) hs
    obtain ⟨a, ha, ha', ka⟩ := signed_interp hext ((support ρ).card + 1) (Nat.le_succ _)
      (by rw [hg]; omega)
    have hw' : (Q.D t a).Allowed W := fun i hi => (mem_support_iff a i).mp
      (support_subset ha ((mem_support_iff ρ i).mpr (hx i hi)))
    have hsub : support a ⊆ mask N := hg ▸ support_subset ha'
    have hN' : ∀ i v, a i = some v → N i = true := by
      intro i v hv
      exact (mask_iff N i).mp (hsub ((mem_support_iff a i).mpr (by simp [hv])))
    refine ⟨.D t a, hw', below_dd.mpr ⟨rfl, ha⟩, below_dt.mpr ⟨hτ, hN'⟩, ?_⟩
    change (support a).card - W.card + 1 = (support ρ).card - W.card + 1 + 1
    omega

theorem step_between {W : Finset (Fin c)} (hb : b % 2 = 0)
    {x y : Q b c} (hx : x.Allowed W) (hy : y.Allowed W) (h : x ≤ y) (hk : x.rank W < y.rank W) :
    ∃ z, z.Allowed W ∧ x ≤ z ∧ z ≤ y ∧ z.rank W = x.rank W + 1 := by
  have hl := h.1
  cases x with
  | cap σ =>
    cases y with
    | cap σ' =>
      obtain ⟨a, ha, ha', ka⟩ := signed_interp (below_cc.mp h) ((support σ).card+1) (Nat.le_succ _) hk
      have hwa : (Q.cap a : Q b c).Allowed W := by
        constructor
        · obtain ⟨i, hi⟩ := hx.1
          exact ⟨i, (mem_support_iff a i).mp (support_subset ha ((mem_support_iff σ i).mpr hi))⟩
        · intro i hi
          rcases ha' i with h | h
          · exact h
          · exact h.trans (hy.2 i hi)
      exact ⟨.cap a, hwa, below_cc.mpr ha, below_cc.mpr ha', ka⟩
    | D t ρ =>
      let a := addW (W := W) σ ρ
      have ha' : Ext a ρ := by
        intro i
        by_cases hi : i ∈ W <;> simp [a, addW, hi, (below_cd.mp h) i]
      exact ⟨.D t a, addW_all σ hy, below_cd.mpr (addW_cap hx.2), below_dd.mpr ⟨rfl, ha'⟩,
        rank_addW hx.2 hy⟩
    | T τ N =>
      let t := fun i => (τ i).getD false
      let p := fun _ : Fin c => some true
      let a := addW (W := W) σ p
      have hp : ∀ i ∈ W, (p i).isSome = true := fun _ _ => rfl
      have ha : ∀ i v, a i = some v → N i = true := by
        intro i v he
        by_cases hi : i ∈ W
        · exact hy.2 i hi
        · exact below_ct.mp h i v (by simpa [a, addW, hi] using he)
      exact ⟨.D t a, addW_all σ hp, below_cd.mpr (addW_cap hx.2), below_dt.mpr ⟨ext_full τ, ha⟩,
        rank_addW hx.2 hp⟩
  | D t ρ =>
    cases y with
    | cap _ => simp [level] at hl
    | D t' ρ' =>
      obtain ⟨ht, he⟩ := below_dd.mp h
      subst t'
      have hw := W_card_le_D hx
      change (support ρ).card - W.card + 1 < (support ρ').card - W.card + 1 at hk
      obtain ⟨a, ha, ha', ka⟩ := signed_interp he ((support ρ).card+1) (Nat.le_succ _) (by omega)
      have hwa : (Q.D t a).Allowed W := fun i hi => (mem_support_iff a i).mp
        (support_subset ha ((mem_support_iff ρ i).mpr (hx i hi)))
      refine ⟨.D t a, hwa, below_dd.mpr ⟨rfl, ha⟩, below_dd.mpr ⟨rfl, ha'⟩, ?_⟩
      change (support a).card - W.card + 1 = (support ρ).card - W.card + 1 + 1
      omega
    | T τ N => exact step_DT hb hx hy h
  | T τ N =>
    cases y with
    | cap _ => simp [level] at hl
    | D _ _ => simp [level] at hl
    | T τ' N' => exact step_TT hb hx hy h hk

private def singleSign {ι : Type*} [DecidableEq ι] (i : ι) (a : Bool) : ι → Option Bool :=
  fun j => if j = i then some a else none

private theorem support_single {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (a : Bool) :
    support (singleSign i a) = {i} := by
  ext j
  rw [mem_support_iff]
  by_cases h : j = i <;> simp [singleSign, h]

private theorem single_ext {ι : Type*} [DecidableEq ι] {i : ι} {a : Bool} {f : ι → Option Bool}
    (hi : f i = some a) : Ext (singleSign i a) f := by
  intro j
  by_cases h : j = i <;> simp [singleSign, h, hi]

theorem bottom_at {W : Finset (Fin c)} (x : Q b c) (hx : x.Allowed W) :
    ∃ z, z.Allowed W ∧ z ≤ x ∧ z.rank W = 1 := by
  cases x with
  | cap σ =>
    obtain ⟨i, hi⟩ := hx.1
    cases he : σ i with
    | none => simp [he] at hi
    | some a =>
      refine ⟨.cap (singleSign i a), ⟨⟨i, by simp [singleSign]⟩, ?_⟩,
        below_cc.mpr (single_ext he), ?_⟩
      · intro j hj
        have hne : j ≠ i := by rintro rfl; simpa [he] using hx.2 _ hj
        simp [singleSign, hne]
      · change (support (singleSign i a)).card = 1
        simp [support_single]
  | D t ρ =>
    have hW : W ⊆ support ρ := fun i hi => (mem_support_iff ρ i).mpr (hx i hi)
    refine ⟨.D t (trim ρ W), ?_, below_dd.mpr ⟨rfl, trim_ext ρ W⟩, ?_⟩
    · intro i hi
      simp [trim, hi, hx i hi]
    · change (support (trim ρ W)).card - W.card + 1 = 1
      simp [support_trim ρ hW]
  | T τ N =>
    let p := fun _ : Fin c => some true
    let a := trim p W
    have ha : support a = W := support_trim p (fun i _ => (mem_support_iff p i).mpr rfl)
    refine ⟨.D (fun i => (τ i).getD false) a, ?_, below_dt.mpr ⟨ext_full τ, ?_⟩, ?_⟩
    · intro i hi
      simp [a, trim, p, hi]
    · intro i v he
      apply hx.2 i
      rw [← ha]
      exact (mem_support_iff a i).mpr (by simp [he])
    · change (support a).card - W.card + 1 = 1
      simp [ha]

private def lastT (c : ℕ) (i : Fin b) (a : Bool) : Q b c :=
  .T (singleSign i a) (fun _ => true)

private theorem lastT_props {W : Finset (Fin c)} (i : Fin b) (a : Bool) :
    (lastT c i a).Allowed W ∧ (lastT c i a).rank W = c - W.card + b / 2 + 1 := by
  have hc : suppCard (singleSign i a) = 1 := by
    change (support (singleSign i a)).card = 1
    simp [support_single]
  have hh : 0 < b := i.pos
  refine ⟨⟨by simp [hc], fun _ _ => rfl⟩, ?_⟩
  simp only [lastT, rank, hc]
  simp
  omega

theorem top_at {W : Finset (Fin c)} (hb : 0 < b) (x : Q b c) (hx : x.Allowed W) :
    ∃ z, z.Allowed W ∧ x ≤ z ∧ z.rank W = c - W.card + b / 2 + 1 := by
  let i₀ : Fin b := ⟨0, hb⟩
  cases x with
  | cap σ => exact ⟨lastT c i₀ true, (lastT_props i₀ true).1,
      below_ct.mpr (fun _ _ _ => rfl), (lastT_props i₀ true).2⟩
  | D t ρ => exact ⟨lastT c i₀ (t i₀), (lastT_props _ _).1,
      below_dt.mpr ⟨single_ext rfl, fun _ _ _ => rfl⟩, (lastT_props _ _).2⟩
  | T τ N =>
    have ho := hx.1
    have hpos : (support τ).Nonempty := Finset.card_pos.mp (show 0 < suppCard τ by omega)
    obtain ⟨i, hi⟩ := hpos
    have hm := (mem_support_iff τ i).mp hi
    cases he : τ i with
    | none => simp [he] at hm
    | some a => exact ⟨lastT c i a, (lastT_props i a).1,
        below_tt.mpr ⟨single_ext he, fun _ _ => rfl⟩, (lastT_props i a).2⟩

theorem interpolate {W : Finset (Fin c)} (hb : b % 2 = 0)
    {x y : Q b c} (hx : x.Allowed W) (hy : y.Allowed W) (h : x ≤ y)
    (k : ℕ) (hlo : x.rank W ≤ k) (hhi : k ≤ y.rank W) :
    ∃ z, z.Allowed W ∧ x ≤ z ∧ z ≤ y ∧ z.rank W = k := by
  induction k with
  | zero =>
    exact ⟨x, hx, le_rfl, h, by omega⟩
  | succ k ih =>
    by_cases he : x.rank W = k+1
    · exact ⟨x, hx, le_rfl, h, he⟩
    · obtain ⟨a, ha, hxa, hay, hka⟩ := ih (by omega) (by omega)
      obtain ⟨z, hz, haz, hzy, hkz⟩ := step_between hb ha hy hay (by omega)
      exact ⟨z, hz, hxa.trans haz, hzy, by omega⟩

private theorem le_of_comparable_rank {W : Finset (Fin c)} (hb : b % 2 = 0)
    {x y : Q b c} (hx : x.Allowed W) (hy : y.Allowed W)
    (h : x ≤ y ∨ y ≤ x) (hk : x.rank W ≤ y.rank W) : x ≤ y := by
  rcases h with he | he
  · exact he
  · by_contra hn
    have hne : y ≠ x := by rintro rfl; exact hn le_rfl
    exact (not_lt_of_ge hk) (rank_strict hb hy hx he hne)

private theorem chain_with_ends {W : Finset (Fin c)} (hb : b % 2 = 0) (hbpos : 0 < b)
    (C : Finset (Q b c)) (hc : ∀ x ∈ C, x.Allowed W)
    (hch : ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x) :
    ∃ A B : Q b c, A.Allowed W ∧ B.Allowed W ∧ A.rank W = 1 ∧
      B.rank W = c - W.card + b / 2 + 1 ∧ A ≤ B ∧ ∀ x ∈ C, A ≤ x ∧ x ≤ B := by
  classical
  by_cases hn : C.Nonempty
  · obtain ⟨a, ha, hmin⟩ := C.exists_min_image (rank W) hn
    obtain ⟨b', hb', hmax⟩ := C.exists_max_image (rank W) hn
    obtain ⟨A, hA, hAa, kA⟩ := bottom_at a (hc a ha)
    obtain ⟨B, hB, hbB, kB⟩ := top_at hbpos b' (hc b' hb')
    have haC (x) (hx : x ∈ C) : a ≤ x := le_of_comparable_rank hb (hc a ha) (hc x hx)
      (hch a ha x hx) (hmin x hx)
    have hCb (x) (hx : x ∈ C) : x ≤ b' := le_of_comparable_rank hb (hc x hx) (hc b' hb')
      (hch x hx b' hb') (hmax x hx)
    exact ⟨A, B, hA, hB, kA, kB, hAa.trans ((haC _ hb').trans hbB),
      fun x hx => ⟨hAa.trans (haC x hx), (hCb x hx).trans hbB⟩⟩
  · let d : Q b c := .D (fun _ => true) (fun _ => some true)
    have hd : d.Allowed W := fun _ _ => rfl
    obtain ⟨A, hA, hAd, kA⟩ := bottom_at d hd
    obtain ⟨B, hB, hdB, kB⟩ := top_at hbpos d hd
    exact ⟨A, B, hA, hB, kA, kB, hAd.trans hdB, fun x hx => (hn ⟨x, hx⟩).elim⟩

theorem fill_chain_rank {W : Finset (Fin c)} (hb : b % 2 = 0) (hbpos : 0 < b)
    (C : Finset (Q b c)) (hc : ∀ x ∈ C, x.Allowed W)
    (hch : ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x)
    (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ c - W.card + b / 2 + 1) :
    ∃ z, z.Allowed W ∧ z.rank W = k ∧ ∀ x ∈ C, x ≤ z ∨ z ≤ x := by
  classical
  obtain ⟨A, B, hA, hB, kA, kB, hAB, hAB'⟩ := chain_with_ends hb hbpos C hc hch
  let S := insert A (insert B C)
  have hS (x) (hx : x ∈ S) : x.Allowed W := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hA
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hB
    · exact hc x hx
  have ab (x) (hx : x ∈ S) : A ≤ x ∧ x ≤ B := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨le_rfl, hAB⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨hAB, le_rfl⟩
    · exact hAB' x hx
  have sch (x) (hx : x ∈ S) (y) (hy : y ∈ S) : x ≤ y ∨ y ≤ x := by
    rcases Finset.mem_insert.mp hx with eq | hx'
    · rw [eq]; exact Or.inl (ab y hy).1
    rcases Finset.mem_insert.mp hx' with eq | hx'
    · rw [eq]; exact Or.inr (ab y hy).2
    rcases Finset.mem_insert.mp hy with eq | hy'
    · rw [eq]; exact Or.inr (ab x hx).1
    rcases Finset.mem_insert.mp hy' with eq | hy'
    · rw [eq]; exact Or.inl (ab x hx).2
    · exact hch x hx' y hy'
  have cmp (x) (hx : x ∈ S) (y) (hy : y ∈ S) :=
    le_of_comparable_rank hb (hS x hx) (hS y hy) (sch x hx y hy)
  let L := S.filter (fun x => x.rank W ≤ k)
  let U := S.filter (fun x => k ≤ x.rank W)
  have hL : L.Nonempty := ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_insert_self .., kA ▸ hk⟩⟩
  have hU : U.Nonempty := ⟨B, Finset.mem_filter.mpr ⟨by simp [S], kB ▸ hk'⟩⟩
  obtain ⟨a, ha, ma⟩ := L.exists_max_image (rank W) hL
  obtain ⟨b', hb', mb⟩ := U.exists_min_image (rank W) hU
  obtain ⟨haS, hka⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbS, hkb⟩ := Finset.mem_filter.mp hb'
  obtain ⟨z, hz, haz, hzb, kz⟩ := interpolate hb (hS a haS) (hS b' hbS)
    (cmp a haS b' hbS (hka.trans hkb)) k hka hkb
  refine ⟨z, hz, kz, ?_⟩
  intro x hx
  have hxS : x ∈ S := by simp [S, hx]
  by_cases hr : x.rank W ≤ k
  · exact Or.inl ((cmp x hxS a haS (ma x (Finset.mem_filter.mpr ⟨hxS, hr⟩))).trans haz)
  · exact Or.inr (hzb.trans (cmp b' hbS x hxS (mb x (Finset.mem_filter.mpr ⟨hxS, by omega⟩))))

theorem isComplex_induced : F1.IsComplex (F1.induced (Bsd l m) (VsW l m s W)) := by
  constructor
  · exact mem_induced_iff.mpr ⟨Finset.empty_subset _, by simp⟩
  · intro a ha t ht
    obtain ⟨hV, hE⟩ := mem_induced_iff.mp ha
    exact mem_induced_iff.mpr ⟨ht.trans hV, fun x hx y hy => hE x (ht hx) y (ht hy)⟩

private theorem mem_facets_iff {α : Type*} [LinearOrder α] {K : Finset (Finset α)} {C : Finset α} :
    C ∈ F1.facets K ↔ C ∈ K ∧ ∀ T ∈ K, C ⊆ T → C = T := by
  simp [F1.facets]

theorem facet_card (row : IsRow l m) (hw : W.Nonempty) {C : Finset (Vx l.length m.length)}
    (hc : C ∈ F1.facets (F1.induced (Bsd l m) (VsW l m s W))) :
    C.card = m.length - W.card + l.length / 2 + 1 := by
  classical
  obtain ⟨hface, hmax⟩ := mem_facets_iff.mp hc
  apply Nat.le_antisymm (face_card_le row hw hface)
  let S := C.image readVx
  let r := fun x : Vx l.length m.length => (readVx x).rank W
  let R := m.length - W.card + l.length / 2 + 1
  obtain ⟨hv, hchain⟩ := (face_iff_chain row hw C).mp hface
  have hS : ∀ x ∈ S, x.Allowed W := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    exact read_allowed (hv hx) hw
  have chS : ∀ x ∈ S, ∀ y ∈ S, x ≤ y ∨ y ≤ x := by
    intro q hq p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp
    exact hchain x hx y hy
  have hall : Finset.Icc 1 R ⊆ C.image r := by
    intro k hk
    obtain ⟨hk, hk'⟩ := Finset.mem_Icc.mp hk
    obtain ⟨z, hz, kz, hcz⟩ := fill_chain_rank row.2.2.2.1 (by have := row.2.2.1; omega)
      S hS chS k hk hk'
    let u := z.realize s
    have hu : u ∈ VsW l m s W := realize_allowed row hw z hz
    have hread : readVx u = z := read_realize s z
    have comp (x) (hx : x ∈ C) : readVx x ≤ readVx u ∨ readVx u ≤ readVx x := by
      rw [hread]
      exact hcz _ (Finset.mem_image_of_mem _ hx)
    have hf : insert u C ∈ F1.induced (Bsd l m) (VsW l m s W) := by
      apply (face_iff_chain row hw _).mpr
      refine ⟨Finset.insert_subset hu hv, ?_⟩
      intro x hx y hy
      rcases Finset.mem_insert.mp hx with ex | hx <;> rcases Finset.mem_insert.mp hy with ey | hy
      · rw [ex, ey]; exact Or.inl le_rfl
      · rw [ex]; exact (comp y hy).symm
      · rw [ey]; exact comp x hx
      · exact hchain x hx y hy
    have he := hmax _ hf (Finset.subset_insert u C)
    have huC : u ∈ C := he.symm ▸ Finset.mem_insert_self u C
    exact Finset.mem_image.mpr ⟨u, huC, by change (readVx u).rank W = k; rw [hread, kz]⟩
  have H := (Finset.card_le_card hall).trans Finset.card_image_le
  simpa [R] using H

theorem pure_and_dim (row : IsRow l m) (hw : W.Nonempty) :
    F1.IsPure (F1.induced (Bsd l m) (VsW l m s W)) ∧
    F1.dim (F1.induced (Bsd l m) (VsW l m s W)) =
      ((l.length / 2 : ℕ) : ℤ) + (m.length : ℤ) - (W.card : ℤ) := by
  classical
  let K := F1.induced (Bsd l m) (VsW l m s W)
  let R := m.length - W.card + l.length / 2 + 1
  have hK : F1.IsComplex K := isComplex_induced
  obtain ⟨F, hF, largest⟩ := K.exists_max_image Finset.card ⟨∅, hK.1⟩
  have hf : F ∈ F1.facets K := mem_facets_iff.mpr ⟨hF,
    fun t ht hft => Finset.eq_of_subset_of_card_le hft (largest t ht)⟩
  have hR : K.sup Finset.card = R := le_antisymm
    (Finset.sup_le (fun x hx => face_card_le row hw hx)) (by
      rw [← show F.card = R from facet_card row hw hf]
      exact Finset.le_sup hF)
  have hwc : W.card ≤ m.length := by simpa using Finset.card_le_univ W
  have hdim : F1.dim K = ((l.length / 2 : ℕ) : ℤ) + (m.length : ℤ) - (W.card : ℤ) := by
    rw [F1.dim, hR]
    dsimp [R]
    omega
  refine ⟨?_, hdim⟩
  intro C hc
  change (C.card : ℤ) - 1 = ((K.sup Finset.card : ℕ) : ℤ) - 1
  rw [hR, facet_card row hw hc]

noncomputable def allowedSet (b : ℕ) (W : Finset (Fin c)) : Finset (Q b c) := by
  classical
  exact Finset.univ.filter (fun q => q.Allowed W)

private theorem mem_allowedSet {W : Finset (Fin c)} {q : Q b c} :
    q ∈ allowedSet b W ↔ q.Allowed W := by classical simp [allowedSet]

noncomputable def enumeration (b c : ℕ) : LinearOrder (Q b c) :=
  LinearOrder.lift' (Fintype.equivFin (Q b c)) (Fintype.equivFin (Q b c)).injective

theorem induced_iso (row : IsRow l m) (hw : W.Nonempty) :
    @F11.SimpIso _ inferInstance _ (enumeration l.length m.length)
      (F1.induced (Bsd l m) (VsW l m s W)) (orderComplex (allowedSet l.length W)) := by
  classical
  letI : DecidableEq (Q l.length m.length) := (enumeration l.length m.length).toDecidableEq
  letI : DecidableEq (Vx l.length m.length) := (inferInstance : LinearOrder (Vx l.length m.length)).toDecidableEq
  apply @simpIso_of_maps _ _ inferInstance (enumeration l.length m.length) _ _ isComplex_induced
    (orderComplex_isComplex _) readVx (realize s)
  · intro C hC
    obtain ⟨hV, hch⟩ := (face_iff_chain row hw C).mp hC
    apply mem_orderComplex.mpr
    constructor
    · intro q hq
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
      exact mem_allowedSet.mpr (read_allowed (hV hx) hw)
    · intro a ha b' hb'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb'
      exact hch x hx y hy
  · intro C hC
    obtain ⟨hV, hch⟩ := mem_orderComplex.mp hC
    apply (face_iff_chain row hw _).mpr
    constructor
    · intro x hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      exact realize_allowed row hw q (mem_allowedSet.mp (hV hq))
    · intro x hx y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hy
      simpa using hch a ha b' hb'
  · intro C hC x hx
    exact realize_read ((mem_induced_iff.mp hC).1 hx) hw
  · exact fun _ _ x _ => read_realize s x

/-- The homological input of the interval criterion, expressed entirely in
length-free coordinates. Absent endpoints denote the adjoined bottom and top. -/
def IntervalsVanish (b : ℕ) {c : ℕ} (W : Finset (Fin c)) : Prop :=
  ∀ lo hi, properBounds (allowedSet b W) lo hi →
    @F11.LowerVanishing _ (enumeration b c) (orderComplex (openRange (allowedSet b W) lo hi))

theorem isCM_of_intervals (row : IsRow l m) (hw : W.Nonempty) (H : IntervalsVanish l.length W) :
    F1.IsCM (F1.induced (Bsd l m) (VsW l m s W)) := by
  classical
  have hQ := cm_of_open_ranges (enumeration l.length m.length) (allowedSet l.length W) H
  exact (@F11.simpIso_isCM _ _ _ (enumeration l.length m.length) _ _ (induced_iso (s := s) row hw)).mpr hQ

private def setBit (u : Fin c) (N : Fin c → Bool) (i : Fin c) :=
  if i = u then true else N i

def mark (u : Fin c) : Q b c → Q b c
  | .T τ N => .T τ (setBit u N)
  | q => q

private theorem mark_up (u : Fin c) (q : Q b c) : q ≤ mark u q := by
  cases q with
  | cap _ | D _ _ => exact le_rfl
  | T τ N =>
    exact below_tt.mpr ⟨fun _ => Or.inr rfl, fun i hi => by simp [setBit, hi]⟩

private theorem mark_idem (u : Fin c) (q : Q b c) : mark u (mark u q) = mark u q := by
  cases q with
  | cap _ | D _ _ => rfl
  | T τ N =>
    apply congrArg (Q.T τ)
    funext i
    by_cases hi : i = u <;> simp [setBit, hi]

private theorem mark_mono (u : Fin c) : Monotone (mark (b := b) u) := by
  intro x y h
  have hl := h.1
  cases x with
  | cap _ => exact h.trans (mark_up u y)
  | D _ _ => exact h.trans (mark_up u y)
  | T τ N =>
    cases y with
    | cap _ => simp [level] at hl
    | D _ _ => simp [level] at hl
    | T τ' N' =>
      obtain ⟨ht, hm⟩ := below_tt.mp h
      apply below_tt.mpr
      refine ⟨ht, ?_⟩
      intro i
      by_cases hi : i = u
      · simp [setBit, hi]
      · simpa [setBit, hi] using hm i

private theorem mark_allowed {W : Finset (Fin c)} (u : Fin c) (q : Q b c) (hq : q.Allowed W) :
    (mark u q).Allowed W := by
  cases q with
  | cap _ | D _ _ => exact hq
  | T τ N =>
    exact ⟨hq.1, fun i hi => by simp [setBit, hq.2 i hi]⟩

/-- The upper interval of a T-cut has vanishing reduced homology in every degree as
soon as there is a PE coordinate outside its mask. This is the contractible case of INT(b). -/
theorem upper_T_homology {W : Finset (Fin c)} {τ : Fin b → Option Bool} {N : Fin c → Bool}
    (hT : (Q.T τ N).Allowed W) (u : Fin c) (hu : N u = false) (i : ℤ) :
    Subsingleton (@F1.homology _ (enumeration b c)
      (orderComplex (openRange (allowedSet b W) (some (.T τ N)) none)) i) := by
  classical
  let x := Q.T τ N
  let I := openRange (allowedSet b W) (some x) none
  have memI (y : Q b c) : y ∈ I ↔ y.Allowed W ∧ x < y := by
    simp [I, mem_openRange, mem_allowedSet]
  have hs : x < mark u x := by
    apply lt_of_le_of_ne (mark_up u x)
    intro h
    have he : N = setBit u N := (Q.T.inj h).2
    have := congrFun he u
    simp [setBit, hu] at this
  apply homology_of_closure (enumeration b c) (A := I) (mark u) (mark u x)
  · intro y hy
    obtain ⟨hya, hxy⟩ := (memI y).mp hy
    exact (memI _).mpr ⟨mark_allowed u y hya, hxy.trans_le (mark_up u y)⟩
  · exact fun y _ => mark_up u y
  · exact fun y _ => mark_idem u y
  · exact fun _ _ _ _ h => mark_mono u h
  · exact (memI _).mpr ⟨mark_allowed u x hT, hs⟩
  · exact mark_idem u x
  · intro y hy hfix
    have h := mark_mono u ((memI y).mp hy).2.le
    simpa only [hfix] using h

theorem intervals_of_remaining {W : Finset (Fin c)}
    (H : ∀ lo hi : Option (Q b c), properBounds (allowedSet b W) lo hi →
      (∀ τ N, lo = some (.T τ N) → hi = none → ∀ u, N u = true) →
      @F11.LowerVanishing _ (enumeration b c) (orderComplex (openRange (allowedSet b W) lo hi))) :
    IntervalsVanish b W := by
  classical
  intro lo hi hb
  by_cases h : ∀ τ N, lo = some (.T τ N) → hi = none → ∀ u, N u = true
  · exact H lo hi hb h
  · push_neg at h
    obtain ⟨τ, N, rfl, rfl, u, hu⟩ := h
    have ha := mem_allowedSet.mp (hb.1 (.T τ N) rfl)
    intro i _
    exact upper_T_homology ha u (by cases he : N u <;> simp_all) i

def bottom (b c : ℕ) : Q b c := .cap (fun _ => none)

private theorem bottom_le (x : Q b c) : bottom b c ≤ x := by
  cases x with
  | cap _ => exact below_cc.mpr (fun _ => Or.inl rfl)
  | D _ _ => exact below_cd.mpr (fun _ => Or.inl rfl)
  | T _ _ => exact below_ct.mpr (fun _ _ h => by contradiction)

private theorem bottom_rank (W : Finset (Fin c)) : (bottom b c).rank W = 0 := by
  simp [bottom, rank, suppCard]

def occupied (u : Fin c) : Q b c → Bool
  | .cap σ | .D _ σ => (σ u).isSome
  | .T _ N => N u

def negative (u : Fin c) : Q b c → Prop
  | .cap σ | .D _ σ => σ u = some false
  | .T _ _ => False

def write (u : Fin c) (v : Option Bool) : Q b c → Q b c
  | .cap σ => .cap (Function.update σ u v)
  | .D t σ => .D t (Function.update σ u v)
  | .T τ N => .T τ (Function.update N u v.isSome)

private theorem write_occ (u : Fin c) (v : Option Bool) (q : Q b c) :
    occupied u (write u v q) = v.isSome := by cases q <;> simp [write, occupied]

private theorem write_idem (u : Fin c) (v : Option Bool) (q : Q b c) :
    write u v (write u v q) = write u v q := by cases q <;> simp [write, Function.update_idem]

private theorem erase_cold {u : Fin c} {q : Q b c} (hc : occupied u q = false) : write u none q = q := by
  cases q with
  | cap σ | D _ σ =>
    have he : σ u = none := by cases e : σ u <;> simp_all [occupied]
    simp [write, ← he, Function.update_eq_self]
  | T τ N =>
    change N u = false at hc
    simp [write, ← hc, Function.update_eq_self]

private theorem write_signs_ne (q : Q b c) (u i : Fin c) (h : i ≠ u) (v : Option Bool) :
    (write u v q).peSigns i = q.peSigns i := by cases q <;> simp [write, peSigns, Function.update_of_ne h]

private theorem write_no (q : Q b c) (u : Fin c) (v : Option Bool) :
    (write u v q).noSigns = q.noSigns := by cases q <;> rfl

private theorem write_level (q : Q b c) (u : Fin c) (v : Option Bool) :
    (write u v q).level = q.level := by cases q <;> rfl

private theorem write_mono (u : Fin c) (v : Option Bool) : Monotone (write (b := b) u v) := by
  intro x y h
  refine ⟨by simpa only [write_level] using h.1, by simpa only [write_no] using h.2.1, ?_⟩
  intro i
  by_cases hi : i = u
  · subst i
    have hl := h.1
    cases x <;> cases y <;> cases v <;> simp_all [write, peSigns, level, Set.subset_def]
  · simpa only [write_signs_ne _ _ _ hi] using h.2.2 i

private theorem erase_le (u : Fin c) (q : Q b c) : write u none q ≤ q := by
  refine ⟨by rw [write_level], by rw [write_no]; exact fun _ => Set.Subset.rfl, ?_⟩
  intro i
  by_cases hi : i = u
  · subst i; cases q <;> simp [write, peSigns, Set.subset_def]
  · rw [write_signs_ne _ _ _ hi]

private theorem good_le {u : Fin c} {q : Q b c} (hn : ¬negative u q) : q ≤ write u (some true) q := by
  refine ⟨by rw [write_level], by rw [write_no]; exact fun _ => Set.Subset.rfl, ?_⟩
  intro i
  by_cases hi : i = u
  · subst i
    cases q with
    | cap σ | D _ σ =>
      cases he : σ u with
      | none => simp [peSigns, write, he, Set.subset_def]
      | some a => cases a <;> simp_all [negative, peSigns, write, Set.subset_def]
    | T _ _ => simp [peSigns, write, Set.subset_def]
  · rw [write_signs_ne _ _ _ hi]

private theorem written_good (u : Fin c) (q : Q b c) : ¬negative u (write u (some true) q) := by
  cases q <;> simp [negative, write]

private theorem hot_iff (u : Fin c) (q : Q b c) :
    occupied u q = true ↔ ∃ a, a ∈ q.peSigns u := by
  cases q with
  | cap σ | D _ σ => cases he : σ u <;> simp [occupied, peSigns, he]
  | T _ N => simp [occupied, peSigns]

private theorem hot_mono (u : Fin c) {x y : Q b c} (h : x ≤ y) (hx : occupied u x = true) :
    occupied u y = true := by
  obtain ⟨a, ha⟩ := (hot_iff u x).mp hx
  exact (hot_iff u y).mpr ⟨a, h.2.2 u ha⟩

private theorem neg_down (u : Fin c) {x y : Q b c} (h : x ≤ y) (hx : occupied u x = true)
    (hy : negative u y) : negative u x := by
  have hl := h.1
  have hs := h.2.2 u
  cases y with
  | T _ _ => exact hy.elim
  | cap σ | D _ σ =>
    change σ u = some false at hy
    cases x with
    | cap ρ | D _ ρ =>
      cases he : ρ u with
      | none => simp [occupied, he] at hx
      | some a =>
        have ha : σ u = some a := hs he
        simp_all [negative]
    | T _ _ => simp [level] at hl

private theorem new_support {ι α : Type} [Fintype ι] [DecidableEq ι]
    (f : ι → Option α) (u : ι) : support (Function.update f u none) = (support f).erase u := by
  ext i
  by_cases he : i = u <;> simp [mem_support_iff, he, Function.update_of_ne]

private theorem new_mask (N : Fin c → Bool) (u : Fin c) :
    mask (Function.update N u false) = (mask N).erase u := by
  ext i
  by_cases he : i = u <;> simp [mask_iff, he, Function.update_of_ne]

private theorem write_allowed {W : Finset (Fin c)} {q : Q b c} (hq : q.Allowed W)
    {u : Fin c} (hu : u ∉ W) (v : Option Bool) :
    (write u v q).Allowed W ∨ write u v q = bottom b c := by
  have ne (i) (hi : i ∈ W) : i ≠ u := fun h => hu (h ▸ hi)
  cases q with
  | cap σ =>
    by_cases hs : ∃ i, ((Function.update σ u v) i).isSome = true
    · exact Or.inl ⟨hs, fun i hi => by simpa [Function.update_of_ne (ne i hi)] using hq.2 i hi⟩
    · right
      apply congrArg Q.cap
      funext i
      cases he : Function.update σ u v i with
      | none => rfl
      | some a => exact (hs ⟨i, by simp [he]⟩).elim
  | D t ρ => exact Or.inl (fun i hi => by simpa [Function.update_of_ne (ne i hi)] using hq i hi)
  | T τ N => exact Or.inl ⟨hq.1, fun i hi => by simpa [Function.update_of_ne (ne i hi)] using hq.2 i hi⟩

private theorem erase_rank {W : Finset (Fin c)} {q : Q b c} (hq : q.Allowed W)
    {u : Fin c} (hu : u ∉ W) (hh : occupied u q = true) :
    (write u none q).rank W + 1 = q.rank W := by
  cases q with
  | cap σ =>
    change (support (Function.update σ u none)).card + 1 = (support σ).card
    rw [new_support, Finset.card_erase_add_one ((mem_support_iff _ _).mpr hh)]
  | D t ρ =>
    have hW : W ⊆ (support ρ).erase u := fun i hi => Finset.mem_erase.mpr
      ⟨fun he => hu (he ▸ hi), (mem_support_iff _ _).mpr (hq i hi)⟩
    have := Finset.card_le_card hW
    have := Finset.card_erase_add_one ((mem_support_iff ρ u).mpr hh)
    change (support (Function.update ρ u none)).card - W.card + 1 + 1 = (support ρ).card - W.card + 1
    rw [new_support]
    omega
  | T τ N =>
    have hW : W ⊆ (mask N).erase u := fun i hi => Finset.mem_erase.mpr
      ⟨fun he => hu (he ▸ hi), (mask_iff _ _).mpr (hq.2 i hi)⟩
    have := Finset.card_le_card hW
    have := Finset.card_erase_add_one ((mask_iff N u).mpr hh)
    change (mask (Function.update N u false)).card - W.card + 1 + _ + 1 = (mask N).card - W.card + 1 + _
    rw [new_mask]
    omega

private def ceilingRank (W : Finset (Fin c)) (hi : Option (Q b c)) :=
  hi.elim (c - W.card + b / 2 + 2) (rank W)

noncomputable def between (W : Finset (Fin c)) (a : Q b c) (hi : Option (Q b c)) :=
  openRange (allowedSet b W) (some a) hi

private theorem mem_between {W : Finset (Fin c)} {a z : Q b c} {hi : Option (Q b c)} :
    z ∈ between W a hi ↔ z.Allowed W ∧ a < z ∧ ∀ y ∈ hi, z < y := by
  simp [between, mem_openRange, mem_allowedSet]

private theorem sub_between {W : Finset (Fin c)} {a z : Q b c} {hi : Option (Q b c)}
    (hz : z ∈ between W a hi) [DecidableLT (Q b c)] :
    (between W a hi).filter (z < ·) = between W z hi := by
  ext w
  simp only [Finset.mem_filter, mem_between]
  have haz := (mem_between.mp hz).2.1
  grind [lt_trans]

private theorem rank_from {W : Finset (Fin c)} (hb : b % 2 = 0) {a z : Q b c}
    (ha : a.Allowed W ∨ a = bottom b c) (hz : z.Allowed W) (h : a < z) : a.rank W < z.rank W := by
  rcases ha with h' | rfl
  · exact rank_strict hb h' hz h.le h.ne
  · rw [bottom_rank]; exact rank_pos _ hz

private theorem rank_to {W : Finset (Fin c)} (hb : b % 2 = 0) {z : Q b c} {hi : Option (Q b c)}
    (hy : ∀ y ∈ hi, y.Allowed W) (hz : z.Allowed W) (h : ∀ y ∈ hi, z < y) :
    z.rank W < ceilingRank W hi := by
  cases hi with
  | none => have := rank_le hb z hz; simp only [ceilingRank, Option.elim_none]; omega
  | some y => exact rank_strict hb hz (hy y rfl) (h y rfl).le (h y rfl).ne

private theorem dim_between_le {W : Finset (Fin c)} (hb : b % 2 = 0) {a : Q b c} {hi : Option (Q b c)}
    (ha : a.Allowed W ∨ a = bottom b c) (hy : ∀ y ∈ hi, y.Allowed W) :
    F1.dim (orderComplex (between W a hi)) ≤ ((ceilingRank W hi - a.rank W - 1 : ℕ) : ℤ) - 1 := by
  classical
  have hcard (C) (hc : C ∈ orderComplex (between W a hi)) :
      C.card ≤ ceilingRank W hi - a.rank W - 1 := by
    obtain ⟨hI, hch⟩ := mem_orderComplex.mp hc
    have hinj : Set.InjOn (rank W) (C : Set (Q b c)) := by
      intro x hx y hy eq
      by_contra hn
      have hxa := (mem_between.mp (hI hx)).1
      have hya := (mem_between.mp (hI hy)).1
      rcases hch x hx y hy with h | h
      · exact (ne_of_lt (rank_strict hb hxa hya h hn)) eq
      · exact (ne_of_lt (rank_strict hb hya hxa h (Ne.symm hn))) eq.symm
    have hs : C.image (rank W) ⊆ Finset.Ioo (a.rank W) (ceilingRank W hi) := by
      intro i hi'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi'
      obtain ⟨hxa, hax, hxy⟩ := mem_between.mp (hI hx)
      exact Finset.mem_Ioo.mpr ⟨rank_from hb ha hxa hax, rank_to hb hy hxa hxy⟩
    have H := Finset.card_le_card hs
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ioo] at H
    omega
  have := Finset.sup_le hcard
  unfold F1.dim
  omega

private theorem plus_allowed {W : Finset (Fin c)} {a : Q b c} (ha : a.Allowed W ∨ a = bottom b c)
    {u : Fin c} (hu : u ∉ W) : (write u (some true) a).Allowed W := by
  rcases ha with ha | rfl
  · rcases write_allowed ha hu (some true) with h | h
    · exact h
    · have e := write_occ u (some true) a
      rw [h] at e
      contradiction
  · exact ⟨⟨u, by simp [write, bottom]⟩, fun i hi => by
      simp [Function.update_of_ne (show i ≠ u from fun e => hu (e ▸ hi))]⟩

/-- A gap at an unfixed PE coordinate is eliminated by raising the lower endpoint.
All recursive calls have rank exactly one greater. -/
private theorem parts_PE_step {W : Finset (Fin c)} (hb : b % 2 = 0)
    {a : Q b c} {hi : Option (Q b c)} (ha : a.Allowed W ∨ a = bottom b c)
    (hy : ∀ y ∈ hi, y.Allowed W) (hay : ∀ y ∈ hi, a < y)
    (u : Fin c) (hu : u ∉ W) (hc : occupied u a = false) (hyhot : ∀ y ∈ hi, occupied u y = true)
    (k : ℕ) (hk : ceilingRank W hi - a.rank W - 1 = k+1)
    (rec : ∀ z ∈ between W a hi, z.rank W = a.rank W + 1 →
      Nonempty (Parts (fun C => C ∈ orderComplex (between W z hi)) k)) :
    Nonempty (Parts (fun C => C ∈ orderComplex (between W a hi)) (k+1)) := by
  classical
  let I := between W a hi
  let P := fun x : Q b c => occupied u x = true
  have hf := erase_cold (q := a) hc
  have handler (z) (hz : z ∈ I) (hp : P z) :
      (∃ v ∈ I, ¬P v ∧ v ≤ z ∧ ∀ x ∈ I, ¬P x → x ≤ z → x ≤ v) ∨
      ((∀ x ∈ I, ¬P x → ¬x ≤ z) ∧ Nonempty (Parts (fun C => C ∈ orderComplex (I.filter (z < ·))) k)) := by
    obtain ⟨hza, haz, hzy⟩ := mem_between.mp hz
    let v := write u none z
    have hav : a ≤ v := hf ▸ write_mono u none haz.le
    have hvz : v ≤ z := erase_le u z
    have hcold : ¬P v := by simp [P, v, write_occ]
    have hmax (x) (h : ¬P x) (hxz : x ≤ z) : x ≤ v := by
      have hx : occupied u x = false := by simpa [P] using h
      exact erase_cold hx ▸ write_mono u none hxz
    by_cases he : v = a
    · right
      constructor
      · intro x hx hxP hxz
        exact (not_le_of_gt (mem_between.mp hx).2.1) (he ▸ hmax x hxP hxz)
      · rw [show I.filter (z < ·) = between W z hi from sub_between hz]
        apply rec z hz
        have := erase_rank hza hu hp
        simpa only [← he] using this.symm
    · left
      have hva : v.Allowed W := (write_allowed hza hu none).resolve_right (fun eq =>
        he (le_antisymm (by change write u none z ≤ a; rw [eq]; exact bottom_le a) hav))
      exact ⟨v, mem_between.mpr ⟨hva, lt_of_le_of_ne hav (Ne.symm he), fun y hy => hvz.trans_lt (hzy y hy)⟩,
        hcold, hvz, fun x _ h hxz => hmax x h hxz⟩
  have up (x) (_ : x ∈ I) (y) (_ : y ∈ I) (h : x ≤ y) (hP : P x) : P y := hot_mono u h hP
  cases hi with
  | some y =>
    have hya := hy y rfl
    have hay' := hay y rfl
    let v := write u none y
    have hvlt : v < y := lt_of_le_of_ne (erase_le u y) (fun eq => by
      have e : occupied u v = false := write_occ u none y; rw [eq, hyhot y rfl] at e; contradiction)
    have hvra : a.rank W < v.rank W := by
      have := erase_rank hya hu (hyhot y rfl)
      change y.rank W - a.rank W - 1 = k+1 at hk
      change a.rank W < (write u none y).rank W
      omega
    have hne : v ≠ a := fun eq => (ne_of_lt hvra) (congrArg (rank W) eq.symm)
    have hav : a ≤ v := hf ▸ write_mono u none hay'.le
    have hva : v.Allowed W := (write_allowed hya hu none).resolve_right
      (fun e => hne (le_antisymm (by change write u none y ≤ a; rw [e]; exact bottom_le a) hav))
    have hvI : v ∈ I := mem_between.mpr ⟨hva, lt_of_le_of_ne hav (Ne.symm hne), by simpa using hvlt⟩
    have hvc : ¬P v := by simp [P, v, write_occ]
    let Z := fun C => C ∈ orderComplex I ∧ True ∧ ∀ x ∈ C, ¬P x
    have zero : Parts Z (k+1) := Parts.toggle v (by
      rintro C ⟨hC, _, hs⟩ _
      refine ⟨chain_insert hC hvI ?_, trivial, ?_⟩
      · intro x hx
        have hc' : occupied u x = false := by simpa [P] using hs x hx
        have hxy := (mem_between.mp ((mem_orderComplex.mp hC).1 hx)).2.2 y rfl
        exact Or.inl (erase_cold hc' ▸ write_mono u none hxy.le)
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hvc
        · exact hs x hx) (by
      rintro C ⟨hC, _, hs⟩ _
      exact ⟨(orderComplex_isComplex I).2 _ hC _ (Finset.erase_subset _ _), trivial,
        fun x hx => hs x (Finset.mem_of_mem_erase hx)⟩)
    exact ⟨Parts.congr (fun C => show (C ∈ orderComplex I ∧ True) ↔ _ from ⟨And.left, fun h => ⟨h, trivial⟩⟩) (firstActiveParts I P (fun _ => True) k up zero
      (fun z hz hp _ => handler z hz hp))⟩
  | none =>
    let G := fun j : Finset (Q b c) => ∃ x ∈ j, negative u x
    have Giff (C : Finset (Q b c)) : G (activeUp P C) ↔ ∃ x ∈ C, negative u x := by
      constructor
      · rintro ⟨y, hy, hneg⟩
        obtain ⟨x, hx, hp, hxy⟩ := mem_activeUp.mp hy
        exact ⟨x, hx, neg_down u hxy hp hneg⟩
      · rintro ⟨x, hx, hneg⟩
        have hp : P x := by
          cases x with
          | cap σ | D _ σ => change σ u = some false at hneg; simp [P, occupied, hneg]
          | T _ _ => contradiction
        exact ⟨x, mem_activeUp.mpr ⟨x,hx,hp,le_rfl⟩, hneg⟩
    let tag (C : Finset (Q b c)) := decide (G (activeUp P C))
    refine ⟨Parts.stratify tag ?_ (fun j => Classical.choice (show Nonempty _ from ?_))⟩
    · intro A _ B _ h
      by_cases ha : G (activeUp P A)
      · obtain ⟨x, hx, hn⟩ := (Giff A).mp ha
        simp [tag, ha, (Giff B).mpr ⟨x, h hx, hn⟩]
      · simp [tag, ha]
    · cases j with
      | true =>
        have zero : Parts (fun C => C ∈ orderComplex I ∧ G ∅ ∧ ∀ x ∈ C, ¬P x) (k+1) :=
          Parts.fixed (by rintro C ⟨_, ⟨x, hx, _⟩, _⟩; simp at hx)
        refine ⟨Parts.congr ?_ (firstActiveParts I P G k up zero (fun z hz hp _ => handler z hz hp))⟩
        intro C
        simp [tag, I]
      | false =>
        let J := I.filter (fun x => ¬negative u x)
        let f := write (b := b) u (some true)
        let v := f a
        have hgooda : ¬negative u a := by
          cases a with
          | cap σ | D _ σ => cases he : σ u <;> simp_all [occupied, negative]
          | T _ _ => simp [negative]
        have hav : a < v := lt_of_le_of_ne (good_le hgooda) (fun e => by
          have hh : occupied u v = true := write_occ _ _ _
          rw [← e, hc] at hh; contradiction)
        have hvJ : v ∈ J := Finset.mem_filter.mpr
          ⟨mem_between.mpr ⟨plus_allowed ha hu, hav, by simp⟩, written_good u a⟩
        have hJ (x) (hx : x ∈ J) : f x ∈ J := by
          obtain ⟨hxI, hxg⟩ := Finset.mem_filter.mp hx
          obtain ⟨hxa, hax, _⟩ := mem_between.mp hxI
          exact Finset.mem_filter.mpr ⟨mem_between.mpr
            ⟨plus_allowed (Or.inl hxa) hu, hax.trans_le (good_le hxg), by simp⟩, written_good u x⟩
        refine ⟨Parts.congr ?_ (closureParts f v hJ (fun x hx => good_le (Finset.mem_filter.mp hx).2)
          (fun x _ => write_idem _ _ _) (fun _ _ _ _ h => write_mono _ _ h) hvJ (write_idem _ _ _)
          (fun x hx he => he ▸ write_mono _ _ (mem_between.mp (Finset.mem_filter.mp hx).1).2.1.le) (k+1))⟩
        intro C
        simp only [mem_orderComplex, tag, decide_eq_false_iff_not, Giff]
        change (C ⊆ I.filter _ ∧ _) ↔ (C ⊆ I ∧ _) ∧ _
        constructor
        · rintro ⟨h, hch⟩
          exact ⟨⟨fun x hx => (Finset.mem_filter.mp (h hx)).1, hch⟩,
            fun ⟨x, hx, hn⟩ => (Finset.mem_filter.mp (h hx)).2 hn⟩
        · rintro ⟨⟨h, hch⟩, hn⟩
          exact ⟨fun x hx => Finset.mem_filter.mpr ⟨h hx, fun he => hn ⟨x, hx, he⟩⟩, hch⟩

private def GapFree (W : Finset (Fin c)) (a : Q b c) (hi : Option (Q b c)) : Prop :=
  ¬ ∃ u ∉ W, occupied u a = false ∧ ∀ y ∈ hi, occupied u y = true

private abbrev IntervalParts (W : Finset (Fin c)) (a : Q b c) (hi : Option (Q b c)) :=
  Nonempty (Parts (fun C => C ∈ orderComplex (between W a hi)) (ceilingRank W hi - rank W a - 1))

private theorem reduce_PE {W : Finset (Fin c)} (hb : b % 2 = 0)
    (hbase : ∀ (a : Q b c) hi, (a.Allowed W ∨ a = bottom b c) → (∀ y ∈ hi, y.Allowed W) →
      (∀ y ∈ hi, a < y) → GapFree W a hi → IntervalParts W a hi)
    {a : Q b c} {hi : Option (Q b c)} (ha : a.Allowed W ∨ a = bottom b c)
    (hy : ∀ y ∈ hi, y.Allowed W) (hay : ∀ y ∈ hi, a < y) : IntervalParts W a hi := by
  classical
  generalize hk : ceilingRank W hi - rank W a - 1 = k
  change Nonempty (Parts _ (ceilingRank W hi - rank W a - 1))
  rw [hk]
  induction k generalizing a with
  | zero =>
    refine ⟨Parts.fixed ?_⟩
    intro C hC
    by_contra hn
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
    obtain ⟨hzA, haz, hzy⟩ := mem_between.mp ((mem_orderComplex.mp hC).1 hz)
    have h₁ := rank_from hb ha hzA haz
    have h₂ := rank_to hb hy hzA hzy
    omega
  | succ k ih =>
    by_cases hg : GapFree W a hi
    · exact hk ▸ hbase a hi ha hy hay hg
    · obtain ⟨u, hu, hc, hh⟩ := Classical.not_not.mp hg
      apply parts_PE_step hb ha hy hay u hu hc hh k hk
      intro z hz hzr
      obtain ⟨hza, _, hzy⟩ := mem_between.mp hz
      exact ih (Or.inl hza) hzy (by omega)

private theorem intervals_of_gapFree {W : Finset (Fin c)} (hb : b % 2 = 0)
    (H : ∀ (a : Q b c) hi, (a.Allowed W ∨ a = bottom b c) → (∀ y ∈ hi, y.Allowed W) →
      (∀ y ∈ hi, a < y) → GapFree W a hi → IntervalParts W a hi) : IntervalsVanish b W := by
  classical
  intro lo hi bounds
  let a := lo.getD (bottom b c)
  have ha : a.Allowed W ∨ a = bottom b c := by
    cases he : lo with
    | none => exact Or.inr (by simp [a, he])
    | some x => exact Or.inl (by simpa [a, he] using mem_allowedSet.mp (bounds.1 x (by simp [he])))
  have hy y (h : y ∈ hi) := mem_allowedSet.mp (bounds.2.1 y h)
  have botlt (z : Q b c) (hz : z.Allowed W) : bottom b c < z := by
    apply lt_of_le_of_ne (bottom_le _)
    intro he
    have := rank_pos z hz
    rw [← he, bottom_rank] at this
    omega
  have hay y (h : y ∈ hi) : a < y := by
    cases e : lo with
    | none => simpa [a, e] using botlt _ (hy y h)
    | some x => simpa [a, e] using bounds.2.2 x (by simp [e]) y h
  have he : openRange (allowedSet b W) lo hi = between W a hi := by
    ext z
    simp only [mem_openRange, mem_allowedSet, mem_between]
    cases h : lo with
    | none => simp [a, h]; grind
    | some x => simp [a, h]
  rw [he]
  have hp := reduce_PE hb H ha hy hay
  intro i hi'
  have hdim := dim_between_le hb ha hy
  let ord := enumeration b c
  have deq : (inferInstance : DecidableEq (Q b c)) = ord.toDecidableEq := Subsingleton.elim _ _
  have D : @Parts (Q b c) ord.toDecidableEq (fun C => C ∈ orderComplex (between W a hi))
      (ceilingRank W hi - rank W a - 1) := deq ▸ hp.some
  exact @Parts.vanish _ _ _ ord _ (orderComplex_isComplex _) D i (by omega)

private def released (τ : Fin b → Option Bool) : Finset (Fin b) := Finset.univ.filter (fun i => τ i = none)
def cut (t : Fin b → Bool) (R : Finset (Fin b)) := fun i => if i ∈ R then none else some (t i)

private theorem mem_released {τ : Fin b → Option Bool} {i : Fin b} : i ∈ released τ ↔ τ i = none := by simp [released]

private theorem released_cut (t : Fin b → Bool) (R : Finset (Fin b)) : released (cut t R) = R := by
  ext i; by_cases hi : i ∈ R <;> simp [mem_released,cut,hi]

private theorem release_card (τ : Fin b → Option Bool) : (released τ).card + suppCard τ = b := by
  classical
  have he : released τ = (support τ)ᶜ := by
    ext i
    cases h : τ i <;> simp [mem_released, mem_support_iff, h]
  change (released τ).card + (support τ).card = b
  rw [he, Finset.card_compl]
  have h : (support τ).card ≤ b := by simpa using Finset.card_le_univ (support τ)
  simp; omega

private theorem cut_unique {τ : Fin b → Option Bool} {t : Fin b → Bool}
    (h : ∀ i, τ i = none ∨ τ i = some (t i)) : cut t (released τ) = τ := by
  funext i
  rcases h i with he | he <;> simp [cut, mem_released, he]

private theorem cut_ext_iff {t : Fin b → Bool} {R S : Finset (Fin b)} :
    Ext (cut t S) (cut t R) ↔ R ⊆ S := by
  constructor
  · intro h i hi
    rcases h i with e | e <;> by_contra hn <;> simp_all [cut]
  · intro h i
    by_cases hi : i ∈ S
    · exact Or.inl (by simp [cut,hi])
    · simp [cut,hi, show i ∉ R from fun hr => hi (h hr)]

private theorem cut_le_iff {t : Fin b → Bool} {X Y : Finset (Fin b)} {N : Fin c → Bool} :
    Q.T (cut t X) N ≤ Q.T (cut t Y) N ↔ X ⊆ Y := by
  rw [below_tt,cut_ext_iff]; simp

private theorem cut_lt_iff {t : Fin b → Bool} {X Y : Finset (Fin b)} {N : Fin c → Bool} :
    Q.T (cut t X) N < Q.T (cut t Y) N ↔ X ⊂ Y := by
  simp only [lt_iff_le_not_ge,cut_le_iff]

private def releasedQ : Q b c → Finset (Fin b)
  | .T τ _ => released τ
  | _ => ∅

private def Roof (hi : Option (Q b c)) (τ : Fin b → Option Bool) (N : Fin c → Bool) : Prop :=
  (hi = some (.T τ N) ∧ suppCard τ % 2 = 1) ∨
    (hi = none ∧ τ = (fun _ => none) ∧ N = (fun _ => true))

private theorem roof_rank {W : Finset (Fin c)} {hi : Option (Q b c)}
    {τ : Fin b → Option Bool} {N : Fin c → Bool} (hr : Roof hi τ N) (hb : b % 2 = 0) :
    ceilingRank W hi = (mask N).card - W.card + 2 + (released τ).card / 2 := by
  rcases hr with ⟨rfl,h⟩ | ⟨rfl,rfl,rfl⟩
  · change (mask N).card - W.card + 1 + (b - suppCard τ + 1)/2 = _
    have := release_card τ; omega
  · simp [ceilingRank, mask, released]; omega

private theorem below_top (z : Q b c) :
    z ≤ Q.T (fun _ => none) (fun _ => true) := by
  cases z with
  | cap σ => exact below_ct.mpr (fun _ _ _ => rfl)
  | D _ _ => exact below_dt.mpr ⟨fun _ => Or.inl rfl, fun _ _ _ => rfl⟩
  | T _ _ => exact below_tt.mpr ⟨fun _ => Or.inl rfl, fun _ _ => rfl⟩

private theorem below_roof {hi : Option (Q b c)} {τ N} (hr : Roof hi τ N)
    {W : Finset (Fin c)} {z : Q b c} (hz : z.Allowed W) :
    (∀ y ∈ hi, z < y) ↔ z < Q.T τ N := by
  rcases hr with ⟨rfl,_⟩ | ⟨rfl,rfl,rfl⟩
  · simp
  · simp only [Option.not_mem_none, false_implies, implies_true, true_iff]
    apply lt_of_le_of_ne (below_top z)
    rintro rfl
    have he := hz.1
    simp [suppCard] at he

private theorem mask_fixed {a : Q b c} {hi : Option (Q b c)} {W : Finset (Fin c)} {τ N}
    (hr : Roof hi τ N) (hg : GapFree W a hi) (hle : a ≤ Q.T τ N)
    (haW : ∀ u ∈ W, occupied u a = true) : (fun u => occupied u a) = N := by
  funext u
  cases hc : occupied u a with
  | true => exact (hot_mono u hle hc).symm
  | false =>
    by_contra he
    have hp : N u = true := by cases hn : N u <;> simp_all
    apply hg
    refine ⟨u, fun hu => by have := haW u hu; simp_all, hc, ?_⟩
    rcases hr with ⟨rfl,_⟩ | ⟨rfl,_,_⟩
    · simpa [occupied] using hp
    · simp

private theorem occupied_middle {a z : Q b c} {τ N} (ha : a ≤ z) (hz : z ≤ Q.T τ N)
    (he : (fun u => occupied u a) = N) : (fun u => occupied u z) = N := by
  funext u
  have h : occupied u a = N u := congrFun he u
  cases hv : occupied u z with
  | false =>
    cases hN : N u with
    | false => rfl
    | true => have hh := hot_mono u ha (h.trans hN); rw [hv] at hh; contradiction
  | true => exact (hot_mono u hz hv).symm

private def oddRanks (x y : ℕ) : List ℕ :=
  (List.range (y/2 - (x+1)/2)).map (fun i => 2*((x+1)/2 + i)+1)

private theorem oddRanks_len (x y : ℕ) : (oddRanks x y).length = y/2 - (x+1)/2 := by simp [oddRanks]

private theorem oddRanks_sorted (x y : ℕ) : (oddRanks x y).Pairwise (· < ·) := by
  apply List.Pairwise.map _ (fun _ _ h => by omega) List.pairwise_lt_range

private theorem mem_oddRanks {r x y : ℕ} : r ∈ oddRanks x y ↔ x < r ∧ r < y ∧ r % 2 = 1 := by
  simp only [oddRanks,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,he⟩; omega
  · rintro ⟨hx,hy,ho⟩
    exact ⟨r/2 - (x+1)/2,by omega,by omega⟩

private def Tflat (I : Finset (Q b c)) (t : Fin b → Bool) (N : Fin c → Bool)
    (X Ω : Finset (Fin b)) : Prop :=
  ∀ z, z ∈ I ↔ ∃ R, X ⊂ R ∧ R ⊂ Ω ∧ R.card % 2 = 1 ∧ z = .T (cut t R) N

private theorem flat_parts {I : Finset (Q b c)} {t N} {X Ω : Finset (Fin b)} (h : Tflat I t N X Ω)
    (hX : X ⊆ Ω) {P : Finset (Fin b)} (hp : P ⊆ Ω \ X) (hn : P.Nonempty) :
    Nonempty (Parts (fun C => C ∈ orderComplex (I.filter (fun z => ∃ i ∈ releasedQ z, i ∈ P)))
      (Ω.card / 2 - (X.card + 1) / 2)) := by
  classical
  let rs := oddRanks X.card Ω.card
  let B := selection Ω X P rs
  let g := fun R => Q.T (cut t R) N
  let A := I.filter (fun z => ∃ i ∈ releasedQ z, i ∈ P)
  have mem (z) : z ∈ A ↔ ∃ R ∈ B, g R = z := by
    simp only [A,Finset.mem_filter,h z]
    constructor
    · rintro ⟨⟨R,hx,hΩ,ho,rfl⟩,hit⟩
      change ∃ i ∈ released (cut t R), i ∈ P at hit
      rw [released_cut] at hit
      exact ⟨R,mem_selection.mpr ⟨hΩ.le,hx.le,mem_oddRanks.mpr
        ⟨Finset.card_lt_card hx,Finset.card_lt_card hΩ,ho⟩,hit⟩,rfl⟩
    · rintro ⟨R,hR,rfl⟩
      obtain ⟨hΩ,hx,hcard,hit⟩ := mem_selection.mp hR
      obtain ⟨h₁,h₂,h₃⟩ := mem_oddRanks.mp hcard
      exact ⟨⟨R,lt_of_le_of_ne hx (fun e => (ne_of_lt h₁) (congrArg Finset.card e)),
        lt_of_le_of_ne hΩ (fun e => (ne_of_lt h₂) (congrArg Finset.card e)),h₃,rfl⟩,
        by simpa [g,releasedQ,released_cut] using hit⟩
  have back (R) : releasedQ (g R) = R := released_cut _ _
  have fwd (z) (hz : z ∈ A) : g (releasedQ z) = z := by
    obtain ⟨R,_,rfl⟩ := (mem z).mp hz
    rw [back]
  obtain ⟨D⟩ := booleanSelectionParts rs Ω X P hX hp hn (oddRanks_sorted ..)
    (fun r hr => ⟨(mem_oddRanks.mp hr).1,(mem_oddRanks.mp hr).2.1.le⟩)
  rw [← oddRanks_len X.card Ω.card]
  refine ⟨chartParts A B releasedQ g ?_ (fun R hR => (mem _).mpr ⟨R,hR,rfl⟩) fwd (fun R _ => back R) ?_ D⟩
  · intro z hz
    obtain ⟨R,hR,rfl⟩ := (mem z).mp hz
    rwa [back]
  · intro x hx y hy
    obtain ⟨R,_,rfl⟩ := (mem x).mp hx
    obtain ⟨S,_,rfl⟩ := (mem y).mp hy
    rw [back,back]; exact cut_le_iff

private theorem flat_all_parts {I : Finset (Q b c)} {t N} {X Ω : Finset (Fin b)} (h : Tflat I t N X Ω)
    (hX : X ⊂ Ω) : Nonempty (Parts (fun C => C ∈ orderComplex I) (Ω.card / 2 - (X.card + 1) / 2)) := by
  classical
  have hp : (Ω \ X).Nonempty := Finset.sdiff_nonempty.mpr (not_le_of_gt hX)
  have D := flat_parts h hX.le (Finset.Subset.refl _) hp
  have he : I.filter (fun z => ∃ i ∈ releasedQ z, i ∈ Ω \ X) = I := by
    ext z; rw [Finset.mem_filter]
    refine ⟨And.left,fun hz => ⟨hz,?_⟩⟩
    obtain ⟨R,hXR,hRΩ,_,rfl⟩ := (h _).mp hz
    obtain ⟨i,hiR,hiX⟩ := Finset.not_subset.mp (not_le_of_gt hXR)
    exact ⟨i, by simpa [releasedQ,released_cut] using hiR, Finset.mem_sdiff.mpr ⟨hRΩ.le hiR,hiX⟩⟩
  rwa [he] at D

private theorem follows_ext {τ σ : Fin b → Option Bool} {t : Fin b → Bool}
    (he : Ext τ σ) (h : ∀ i, σ i = none ∨ σ i = some (t i)) :
    ∀ i, τ i = none ∨ τ i = some (t i) := by
  intro i; rcases he i with e | e <;> grind

private theorem ext_occ_eq {c} {ρ ρ' : Fin c → Option Bool} (he : Ext ρ ρ')
    (ho : ∀ i, (ρ i).isSome = (ρ' i).isSome) : ρ = ρ' := by
  funext i
  rcases he i with h | h
  · have := ho i
    cases h' : ρ' i <;> simp_all
  · exact h

private theorem odd_cut (hb : b % 2 = 0) (t : Fin b → Bool) (R : Finset (Fin b)) :
    suppCard (cut t R) % 2 = 1 ↔ R.card % 2 = 1 := by
  have hc := release_card (cut t R)
  rw [released_cut] at hc
  omega

private theorem D_flat {W : Finset (Fin c)} (hb : b % 2 = 0)
    {t : Fin b → Bool} {ρ : Fin c → Option Bool} {hi : Option (Q b c)} {τ N}
    (ha : (Q.D t ρ).Allowed W) (hr : Roof hi τ N) (hle : Q.D t ρ < Q.T τ N)
    (hm : (fun u => (ρ u).isSome) = N) :
    Tflat (between W (.D t ρ) hi) t N ∅ (released τ) := by
  have ht := (below_dt.mp hle.le).1
  have hy := cut_unique ht
  have hW (u) (hu : u ∈ W) : N u = true := (congrFun hm u).symm.trans (ha u hu)
  intro z
  constructor
  · intro hz
    obtain ⟨hza, hDz, hzi⟩ := mem_between.mp hz
    have hzr := (below_roof hr hza).mp hzi
    have he := occupied_middle hDz.le hzr.le (show (fun u => occupied u (.D t ρ)) = N from hm)
    have hl := hDz.le.1
    cases z with
    | cap _ => simp [level] at hl
    | D v ρ' =>
      obtain ⟨h₁,h₂⟩ := below_dd.mp hDz.le
      have h₃ := ext_occ_eq h₂ (fun i => (congrFun hm i).trans (congrFun he i).symm)
      exact (hDz.ne (by rw [h₁,h₃])).elim
    | T σ M =>
      change M = N at he; subst M
      have hs := cut_unique (below_dt.mp hDz.le).1
      have hsmall : released σ ⊂ released τ := (cut_lt_iff (t:=t) (N:=N)).mp (by simpa only [hs,hy] using hzr)
      have ho' := hza.1
      have ho : (released σ).card % 2 = 1 := by have := release_card σ; omega
      exact ⟨released σ,Finset.empty_ssubset.mpr (Finset.card_pos.mp (by omega)),hsmall,ho,by rw [hs]⟩
  · rintro ⟨R,_,hΩ,ho,rfl⟩
    have hza : (Q.T (cut t R) N).Allowed W := ⟨(odd_cut hb _ _).mpr ho,hW⟩
    apply mem_between.mpr
    refine ⟨hza,lt_of_le_of_ne (below_dt.mpr ⟨?_,(below_dt.mp hle.le).2⟩) (by intro e; cases e),
      (below_roof hr hza).mpr ?_⟩
    · intro i; by_cases hi : i ∈ R <;> simp [cut,hi]
    · rw [← hy]; exact cut_lt_iff.mpr hΩ

private theorem T_flat {W : Finset (Fin c)} (hb : b % 2 = 0)
    {σ : Fin b → Option Bool} {M : Fin c → Bool} {hi : Option (Q b c)} {τ N}
    (ha : (Q.T σ M).Allowed W) (hr : Roof hi τ N) (hle : Q.T σ M < Q.T τ N) (hm : M = N) :
    Tflat (between W (.T σ M) hi) (fun i => (σ i).getD false) N (released σ) (released τ) := by
  subst M
  let t := fun i => (σ i).getD false
  have hs := cut_unique (ext_full σ)
  have hy := cut_unique (follows_ext (below_tt.mp hle.le).1 (ext_full σ))
  intro z
  constructor
  · intro hz
    obtain ⟨hza, hLz, hzi⟩ := mem_between.mp hz
    have hzr := (below_roof hr hza).mp hzi
    have he := occupied_middle hLz.le hzr.le (show (fun u => occupied u (.T σ N)) = N from rfl)
    have hl := hLz.le.1
    cases z with
    | cap _ | D _ _ => simp [level] at hl
    | T ξ M =>
      change M = N at he; subst M
      have hz' := cut_unique (follows_ext (below_tt.mp hLz.le).1 (ext_full σ))
      have h₁ : released σ ⊂ released ξ := (cut_lt_iff (t:=fun i => (σ i).getD false) (N:=N)).mp (by simpa only [hs,hz'] using hLz)
      have h₂ : released ξ ⊂ released τ := (cut_lt_iff (t:=fun i => (σ i).getD false) (N:=N)).mp (by simpa only [hy,hz'] using hzr)
      have ho := hza.1
      exact ⟨released ξ,h₁,h₂,by have := release_card ξ; omega,by rw [hz']⟩
  · rintro ⟨R,h₁,h₂,ho,rfl⟩
    have hza : (Q.T (cut t R) N).Allowed W := ⟨(odd_cut hb _ _).mpr ho,ha.2⟩
    refine mem_between.mpr ⟨hza,?_,(below_roof hr hza).mpr ?_⟩
    · conv_lhs => rw [← hs]
      exact cut_lt_iff.mpr h₁
    · conv_rhs => rw [← hy]
      exact cut_lt_iff.mpr h₂

private theorem equal_outside {a z : Q b c} {hi : Option (Q b c)} {W : Finset (Fin c)}
    (gap : GapFree W a hi) (haz : a ≤ z) (hzy : ∀ y ∈ hi, z ≤ y) {u : Fin c} (hu : u ∉ W) :
    occupied u a = occupied u z := by
  cases h : occupied u a with
  | true => exact (hot_mono u haz h).symm
  | false =>
    by_contra he
    have h' : occupied u z = true := by cases he' : occupied u z <;> simp_all
    exact gap ⟨u,hu,h,fun y hy => hot_mono u (hzy y hy) h'⟩

private theorem cap_W_none {W : Finset (Fin c)} {σ : Fin c → Option Bool}
    (ha : (Q.cap σ : Q b c).Allowed W ∨ Q.cap σ = bottom b c) : ∀ u ∈ W, σ u = none := by
  rcases ha with h | h
  · exact h.2
  · have he : σ = fun _ => none := Q.cap.inj h
    simp [he]

private theorem no_cap_between {W : Finset (Fin c)} {σ σ' : Fin c → Option Bool} {hi : Option (Q b c)}
    (ha : (Q.cap σ : Q b c).Allowed W ∨ Q.cap σ = bottom b c) (gap : GapFree W (.cap σ) hi)
    (hz : Q.cap σ' ∈ between W (.cap σ) hi) : False := by
  obtain ⟨hza,haz,hzy⟩ := mem_between.mp hz
  apply haz.ne
  apply congrArg Q.cap
  apply ext_occ_eq (below_cc.mp haz.le)
  intro i
  by_cases hiW : i ∈ W
  · rw [cap_W_none ha i hiW,hza.2 i hiW]
  · exact equal_outside gap haz.le (fun y hy => (hzy y hy).le) hiW

private theorem lower_upper_parts {W : Finset (Fin c)} (hb : b % 2 = 0)
    {a y : Q b c} (ha : a.Allowed W ∨ a = bottom b c) (hy : y.Allowed W)
    (hay : a < y) (hkind : y.level < 2) (gap : GapFree W a (some y)) :
    IntervalParts W a (some y) := by
  classical
  have hz (z : Q b c) (h : z ∈ between W a (some y)) : False := by
    obtain ⟨hza,haz,hzy⟩ := mem_between.mp h
    have hzy' := hzy y rfl
    have hl := haz.le.1
    have hl' := hzy'.le.1
    cases z with
    | T τ N => change 2 ≤ y.level at hl'; omega
    | cap σ' =>
      cases a with
      | cap σ => exact no_cap_between ha gap h
      | D _ _ | T _ _ => simp [level] at hl
    | D t ρ =>
      cases y with
      | cap _ => simp [level] at hl'
      | T _ _ => simp [level] at hkind
      | D t' ρ' =>
        obtain ⟨ht,he⟩ := below_dd.mp hzy'.le
        apply hzy'.ne
        have hg : ρ = ρ' := ext_occ_eq he (by
          intro i
          by_cases hiW : i ∈ W
          · rw [hza i hiW,hy i hiW]
          · have h1 := equal_outside gap haz.le (fun y hy => (hzy y hy).le) hiW
            have h2 := equal_outside gap hay.le (by simp) hiW
            exact h1.symm.trans h2)
        rw [ht,hg]
  have hk : y.rank W - a.rank W - 1 = 0 := by
    by_contra hn
    by_cases haa : a.Allowed W
    · obtain ⟨z, hza, haz, hzy, hrz⟩ := step_between hb haa hy hay.le (rank_from hb ha hy hay)
      apply hz z (mem_between.mpr ⟨hza,lt_of_le_of_ne haz (by rintro rfl; omega),?_
        ⟩)
      simpa using lt_of_le_of_ne hzy (fun e => by have := congrArg (rank W) e; omega)
    · obtain rfl := ha.resolve_left haa
      obtain ⟨z,hza,hzy,hr⟩ := bottom_at y hy
      rw [bottom_rank] at hn
      apply hz z (mem_between.mpr ⟨hza,lt_of_le_of_ne (bottom_le z) ?_,?_⟩)
      · intro e; have he := congrArg (rank W) e; rw [bottom_rank,hr] at he; contradiction
      · simpa using lt_of_le_of_ne hzy (fun e => by have := congrArg (rank W) e; omega)
  refine ⟨Parts.fixed ?_⟩
  intro C hC
  have he : C = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx =>
    hz x ((mem_orderComplex.mp hC).1 hx))
  simpa [ceilingRank,he] using hk.symm

private theorem D_roof_parts {W : Finset (Fin c)} (hbpos : 0 < b) (hb : b % 2 = 0)
    {t : Fin b → Bool} {ρ : Fin c → Option Bool} {hi : Option (Q b c)} {τ N}
    (ha : (Q.D t ρ).Allowed W) (hr : Roof hi τ N) (hay : ∀ y ∈ hi, Q.D t ρ < y)
    (gap : GapFree W (.D t ρ) hi) : IntervalParts W (.D t ρ) hi := by
  have hle := (below_roof hr ha).mp hay
  have hm := mask_fixed hr gap hle.le ha
  have hchart := D_flat hb ha hr hle hm
  have hpos : (released τ).Nonempty := by
    apply Finset.card_pos.mp
    rcases hr with ⟨_,ho⟩ | ⟨_,rfl,_⟩
    · have := release_card τ; omega
    · simpa [released] using hbpos
  have hm' : support ρ = mask N := by ext i; rw [mem_support_iff,mask_iff,← hm]; rfl
  have hk : ceilingRank W hi - rank W (.D t ρ) - 1 = (released τ).card/2 - (0+1)/2 := by
    rw [roof_rank hr hb]
    change _ - ((support ρ).card - W.card + 1) - 1 = _
    rw [hm']; omega
  unfold IntervalParts
  rw [hk]
  simpa using flat_all_parts hchart (Finset.empty_ssubset.mpr hpos)

private theorem T_roof_parts {W : Finset (Fin c)} (hb : b % 2 = 0)
    {σ : Fin b → Option Bool} {M : Fin c → Bool} {hi : Option (Q b c)} {τ N}
    (ha : (Q.T σ M).Allowed W) (hr : Roof hi τ N) (hay : ∀ y ∈ hi, Q.T σ M < y)
    (gap : GapFree W (.T σ M) hi) : IntervalParts W (.T σ M) hi := by
  have hle := (below_roof hr ha).mp hay
  have hm : M = N := mask_fixed hr gap hle.le ha.2
  have hs := cut_unique (ext_full σ)
  have ht := cut_unique (follows_ext (below_tt.mp hle.le).1 (ext_full σ))
  have hinc : released σ ⊂ released τ := (cut_lt_iff (t:=fun i => (σ i).getD false) (N:=N)).mp (by simpa only [hs,ht,hm] using hle)
  have D := flat_all_parts (T_flat hb ha hr hle hm) hinc
  unfold IntervalParts
  have hk : ceilingRank W hi - rank W (.T σ M) - 1 =
      (released τ).card / 2 - ((released σ).card + 1) / 2 := by
    rw [roof_rank hr hb]
    change _ - ((mask M).card - W.card + 1 + (b - suppCard σ + 1)/2) - 1 = _
    rw [hm]; have := release_card σ; omega
  rw [hk]; exact D

private noncomputable def Dcode (W : Finset (Fin c)) (q : Q b c) : Finset (Fin b ⊕ Fin c) := by
  classical
  exact Finset.univ.filter (fun j => match q, j with
    | .D t _, .inl i => t i = true
    | .D _ ρ, .inr u => u ∈ W ∧ ρ u = some true
    | _, _ => False)

private theorem codeL {W : Finset (Fin c)} {t : Fin b → Bool} {ρ : Fin c → Option Bool} {i} :
    Sum.inl i ∈ Dcode W (.D t ρ) ↔ t i = true := by simp [Dcode]
private theorem codeR {W : Finset (Fin c)} {t : Fin b → Bool} {ρ : Fin c → Option Bool} {i} :
    Sum.inr i ∈ Dcode W (.D t ρ) ↔ i ∈ W ∧ ρ i = some true := by simp [Dcode]

def agrees (W : Finset (Fin c)) (σ ρ : Fin c → Option Bool) :=
  (∀ u ∈ W, (ρ u).isSome = true) ∧ ∀ u ∉ W, ρ u = σ u

private theorem agrees_mask {W : Finset (Fin c)} {σ ρ : Fin c → Option Bool} {N : Fin c → Bool}
    (h : agrees W σ ρ) (hN : ∀ u, N u = true ↔ u ∈ W ∨ (σ u).isSome = true) :
    (fun u => (ρ u).isSome) = N := by
  funext u
  by_cases hu : u ∈ W
  · exact (h.1 u hu).trans ((hN u).mpr (Or.inl hu)).symm
  · have hh := hN u
    rw [h.2 u hu]
    cases hn : N u <;> cases hs : (σ u).isSome <;> simp_all

private theorem agrees_add {W : Finset (Fin c)} {σ ρ : Fin c → Option Bool}
    (h : agrees W σ ρ) : addW (W := W) σ ρ = ρ := by
  funext i
  by_cases hi : i ∈ W
  · simp [addW,hi]
  · simp [addW,hi,h.2 i hi]

private theorem agrees_inj {W : Finset (Fin c)} {σ ρ ρ' : Fin c → Option Bool}
    {t t' : Fin b → Bool} (h : agrees W σ ρ) (h' : agrees W σ ρ')
    (he : Dcode W (.D t ρ) = Dcode W (.D t' ρ')) : Q.D t ρ = Q.D t' ρ' := by
  have ht : t = t' := by
    funext i
    have eq : t i = true ↔ t' i = true := by rw [← codeL (W:=W) (ρ:=ρ),he,codeL]
    cases e : t i <;> cases e' : t' i <;> simp_all
  have hp : ρ = ρ' := by
    funext i
    by_cases hi : i ∈ W
    · have eq : i ∈ W ∧ ρ i = some true ↔ i ∈ W ∧ ρ' i = some true := by
        rw [← codeR (t:=t),he,codeR]
      have hp := h.1 i hi; have hp' := h'.1 i hi
      cases e : ρ i with
      | none => simp [e] at hp
      | some x =>
        cases e' : ρ' i with
        | none => simp [e'] at hp'
        | some y => cases x <;> cases y <;> simp_all
    · rw [h.2 i hi,h'.2 i hi]
  rw [ht,hp]

private def leastD (W : Finset (Fin c)) (σ : Fin c → Option Bool) (τ : Fin b → Option Bool) : Q b c :=
  .D (fun i => (τ i).getD false) (addW (W := W) σ (fun _ => some false))

private theorem least_agrees (W : Finset (Fin c)) (σ : Fin c → Option Bool) :
    agrees W σ (addW (W := W) σ (fun _ => some false)) := by
  constructor <;> intro i hi <;> simp [addW,hi]

private theorem least_code_sub {W : Finset (Fin c)} {σ ρ : Fin c → Option Bool} {t : Fin b → Bool}
    {τ : Fin b → Option Bool} (h : ∀ i, τ i = none ∨ τ i = some (t i)) :
    Dcode W (leastD W σ τ) ⊆ Dcode W (.D t ρ) := by
  intro j hj
  cases j with
  | inl i =>
    have hh := codeL.mp hj
    apply codeL.mpr
    rcases h i with he | he <;> simpa [he] using hh
  | inr i =>
    obtain ⟨hi, hp⟩ := codeR.mp hj
    simp [addW,hi] at hp

private theorem code_loss {W : Finset (Fin c)} {σ ρ : Fin c → Option Bool} {t : Fin b → Bool}
    (R : Finset (Fin b)) :
    ¬Dcode W (.D t ρ) ⊆ Dcode W (leastD W σ (cut t R)) ↔
      (∃ u ∈ W, ρ u = some true) ∨ ∃ i ∈ R, t i = true := by
  constructor
  · intro h
    obtain ⟨j,hj,hn⟩ := Finset.not_subset.mp h
    cases j with
    | inl i =>
      have ht := codeL.mp hj
      exact Or.inr ⟨i,by by_contra hi; exact hn (codeL.mpr (by simp [cut,hi,ht])),ht⟩
    | inr u => exact Or.inl ⟨u,(codeR.mp hj).1,(codeR.mp hj).2⟩
  · rintro (⟨u,hu,hp⟩ | ⟨i,hi,ht⟩) hs
    · have he := (codeR.mp (hs (codeR.mpr ⟨hu,hp⟩))).2
      simp [addW,hu] at he
    · have he := codeL.mp (hs ((codeL (i:=i)).mpr ht))
      simp [cut,hi] at he

private structure CapRoof (W : Finset (Fin c)) (σ : Fin c → Option Bool)
    (hi : Option (Q b c)) (τ : Fin b → Option Bool) (N : Fin c → Bool) : Prop where
  roof : Roof hi τ N
  gap : GapFree W (.cap σ) hi
  cap_ok : (Q.cap σ : Q b c).Allowed W ∨ Q.cap σ = bottom b c
  mask_ok : ∀ u, N u = true ↔ u ∈ W ∨ (σ u).isSome = true

private theorem makeCapRoof {W : Finset (Fin c)} {σ : Fin c → Option Bool}
    {hi : Option (Q b c)} {τ N} (hr : Roof hi τ N) (gap : GapFree W (.cap σ) hi)
    (ha : (Q.cap σ : Q b c).Allowed W ∨ Q.cap σ = bottom b c)
    (hy : ∀ y ∈ hi, y.Allowed W) (hay : ∀ y ∈ hi, Q.cap σ < y) : CapRoof W σ hi τ N := by
  refine ⟨hr,gap,ha,?_⟩
  intro u
  by_cases hu : u ∈ W
  · have hN : N u = true := by
      rcases hr with ⟨rfl,_⟩ | ⟨_,_,rfl⟩
      · exact (hy _ rfl).2 u hu
      · rfl
    simp [hu,hN]
  · have hle : Q.cap σ ≤ Q.T τ N := by
      rcases hr with ⟨rfl,_⟩ | ⟨_,rfl,rfl⟩
      · exact (hay _ rfl).le
      · exact below_top _
    have h' : ∀ y ∈ hi, Q.T τ N ≤ y := by rcases hr with ⟨rfl,_⟩ | ⟨rfl,_,_⟩ <;> simp
    have he : (σ u).isSome = N u := equal_outside gap hle h' hu
    simp [hu,he]

private theorem D_mem_cap {W : Finset (Fin c)} {σ ρ : Fin c → Option Bool} {hi : Option (Q b c)}
    {τ N} (fr : CapRoof W σ hi τ N) {t : Fin b → Bool} :
    Q.D t ρ ∈ between W (.cap σ) hi ↔ agrees W σ ρ ∧ (∀ i, τ i = none ∨ τ i = some (t i)) := by
  constructor
  · intro h
    obtain ⟨hd,hcd,hdy⟩ := mem_between.mp h
    refine ⟨⟨hd,?_⟩,(below_dt.mp ((below_roof fr.roof hd).mp hdy).le).1⟩
    intro i hiW
    rcases below_cd.mp hcd.le i with he | he
    · have h := equal_outside fr.gap hcd.le (fun y hy => (hdy y hy).le) hiW
      change (σ i).isSome = (ρ i).isSome at h
      cases e : ρ i <;> simp_all
    · exact he.symm
  · rintro ⟨hp,ht⟩
    have hd : (Q.D t ρ).Allowed W := hp.1
    have hm := agrees_mask hp fr.mask_ok
    refine mem_between.mpr ⟨hd,lt_of_le_of_ne (below_cd.mpr ?_) (by intro e; cases e),
      (below_roof fr.roof hd).mpr (lt_of_le_of_ne (below_dt.mpr ⟨ht,?_⟩) (by intro e; cases e))⟩
    · intro i
      by_cases hiW : i ∈ W
      · exact Or.inl (cap_W_none fr.cap_ok i hiW)
      · exact Or.inr (hp.2 i hiW).symm
    · intro i v he
      have h := congrFun hm i
      simpa [he] using h.symm

private theorem D_le_face {W : Finset (Fin c)} {σ ρ : Fin c → Option Bool} {N : Fin c → Bool}
    (ha : agrees W σ ρ) (hN : ∀ u, N u = true ↔ u ∈ W ∨ (σ u).isSome = true)
    {t : Fin b → Bool} {ξ : Fin b → Option Bool} (h : ∀ i, ξ i = none ∨ ξ i = some (t i)) :
    Q.D t ρ ≤ Q.T ξ N := below_dt.mpr ⟨h,fun i v he => by
      have eq := congrFun (agrees_mask ha hN) i; simpa [he] using eq.symm⟩

private theorem T_mask_cap {W : Finset (Fin c)} {σ : Fin c → Option Bool} {hi : Option (Q b c)}
    {τ N} (fr : CapRoof W σ hi τ N) {ξ M} (hz : Q.T ξ M ∈ between W (.cap σ) hi) : M = N := by
  obtain ⟨hA,haz,hzy⟩ := mem_between.mp hz
  funext u
  by_cases hu : u ∈ W
  · exact (hA.2 u hu).trans ((fr.mask_ok u).mpr (Or.inl hu)).symm
  · have he : (σ u).isSome = M u := equal_outside fr.gap haz.le (fun y hy => (hzy y hy).le) hu
    have hN := fr.mask_ok u
    cases h₁ : M u <;> cases h₂ : N u <;> simp_all

private theorem roof_nonempty {hi : Option (Q b c)} {τ N} (hr : Roof hi τ N) (hb : b % 2 = 0)
    (hpos : 0 < b) : (released τ).Nonempty := by
  apply Finset.card_pos.mp
  rcases hr with ⟨_,ho⟩ | ⟨_,rfl,_⟩
  · have := release_card τ; omega
  · simpa [released] using hpos

private theorem cap_roof_parts {W : Finset (Fin c)} (hb : b % 2 = 0) (hbpos : 0 < b)
    {σ : Fin c → Option Bool} {hi : Option (Q b c)} {τ N} (fr : CapRoof W σ hi τ N) :
    IntervalParts W (.cap σ) hi := by
  classical
  let I := between W (.cap σ) hi
  let B := I.filter (fun x => x.level = 1)
  let Ω := released τ
  let code := Dcode (b := b) W
  let score (x : Q b c) : Lex (ℕ × ℕ) := toLex ((code x).card, ((Fintype.equivFin (Q b c)) x).val)
  have si : Function.Injective score := fun _ _ he =>
    (Fintype.equivFin (Q b c)).injective (Fin.ext (congrArg (fun z => (ofLex z).2) he))
  have cmp {x y : Q b c} (h : score x < score y) : (code x).card ≤ (code y).card := by
    have fst {p q : ℕ × ℕ} (h : Prod.Lex (· < ·) (· < ·) p q) : p.1 ≤ q.1 := by
      cases h with
      | left _ _ h => exact h.le
      | right => exact le_rfl
    exact fst h
  have memB {t ρ} : Q.D t ρ ∈ B ↔ agrees W σ ρ ∧ ∀ i, τ i = none ∨ τ i = some (t i) := by
    exact ⟨fun h => (D_mem_cap fr).mp (Finset.mem_filter.mp h).1,
      fun h => Finset.mem_filter.mpr ⟨(D_mem_cap fr).mpr h,rfl⟩⟩
  have rep {x : Q b c} (hx : x ∈ B) : ∃ t ρ, x = Q.D t ρ := by
    have he := (Finset.mem_filter.mp hx).2
    cases x <;> simp_all [level]
  have inject : Set.InjOn code (B : Set (Q b c)) := by
    intro x hx y hy he
    obtain ⟨t,ρ,rfl⟩ := rep hx
    obtain ⟨t',ρ',rfl⟩ := rep hy
    exact agrees_inj (memB.mp hx).1 (memB.mp hy).1 he
  have canon (ξ) (h : Ext τ ξ) : leastD W σ ξ ∈ B :=
    memB.mpr ⟨least_agrees _ _,follows_ext h (ext_full ξ)⟩
  have Bne : B.Nonempty := ⟨_,canon τ (fun _ => Or.inr rfl)⟩
  have rankD {t ρ} (h : Q.D t ρ ∈ B) : (Q.D t ρ).rank W = rank W (.cap σ : Q b c) + 1 := by
    have hp := (memB.mp h).1
    simpa only [agrees_add hp] using rank_addW (t:=t) (cap_W_none fr.cap_ok) hp.1
  have mcard : (mask N).card = (support σ).card + W.card := by
    let ρ := addW (W := W) σ (fun _ => some false)
    have hp := least_agrees W σ
    have he := agrees_mask hp fr.mask_ok
    have e : mask N = support ρ := by ext i; rw [mask_iff,mem_support_iff,← he]
    rw [e, show support ρ = support σ ∪ W from addW_support σ (fun _ _ => rfl),
      Finset.card_union_of_disjoint (disjoint_cap (cap_W_none fr.cap_ok))]
  have hk : ceilingRank W hi - rank W (.cap σ : Q b c) - 1 = Ω.card/2 + 1 := by
    rw [roof_rank fr.roof hb, mcard]
    change _ - (support σ).card - 1 = (released τ).card/2 + 1
    omega
  unfold IntervalParts
  rw [hk]
  apply atomParts I B score (Ω.card/2) ?_ si.injOn (Finset.filter_subset _ _) Bne ?_ ?_
  · intro x hx y hy h
    obtain ⟨t,ρ,rfl⟩ := rep hx
    obtain ⟨t',ρ',rfl⟩ := rep hy
    by_contra hn
    have hlt := rank_strict (x:=Q.D t ρ) (y:=Q.D t' ρ') hb (memB.mp hx).1.1 (memB.mp hy).1.1 h hn
    rw [rankD hx,rankD hy] at hlt
    exact (lt_irrefl _ hlt)
  · intro z hz
    cases z with
    | cap σ' => exact (no_cap_between fr.cap_ok fr.gap hz).elim
    | D t ρ => exact ⟨_,Finset.mem_filter.mpr ⟨hz,rfl⟩,le_rfl⟩
    | T ξ M =>
      obtain rfl := T_mask_cap fr hz
      obtain ⟨hza,_,hzy⟩ := mem_between.mp hz
      have hroof := (below_roof fr.roof hza).mp hzy
      exact ⟨_,canon ξ (below_tt.mp hroof.le).1,D_le_face (least_agrees W σ) fr.mask_ok (ext_full ξ)⟩
  · intro d hd hnon
    obtain ⟨t,ρ,rfl⟩ := rep hd
    let d := Q.D t ρ
    let prev := B.filter (fun x => score x < score d)
    have hdI : d ∈ I := (Finset.mem_filter.mp hd).1
    obtain ⟨hρ,ht⟩ := memB.mp hd
    have droof := (below_roof (z:=Q.D t ρ) fr.roof hρ.1).mp (mem_between.mp hdI).2.2
    have chart := D_flat (t:=t) (ρ:=ρ) hb hρ.1 fr.roof droof (agrees_mask hρ fr.mask_ok)
    let P := Ω.filter (fun i => (∃ u ∈ W, ρ u = some true) ∨ t i = true)
    have found (R : Finset (Fin b)) (hR : R ⊆ Ω) :
        (∃ x ∈ prev, x ≤ Q.T (cut t R) N) ↔
          (∃ u ∈ W, ρ u = some true) ∨ ∃ i ∈ R, t i = true := by
      have hξ : Ext τ (cut t R) := by
        have h := (cut_ext_iff (t:=t)).mpr hR
        simpa only [Ω,cut_unique ht] using h
      let m := leastD W σ (cut t R)
      have hmB := canon _ hξ
      have msub : code m ⊆ code d := least_code_sub (fun i => by by_cases hi : i ∈ R <;> simp [cut,hi])
      rw [← code_loss (σ:=σ) (W:=W) R]
      constructor
      · rintro ⟨x,hx,hxy⟩ hs
        obtain ⟨hxB,hlt⟩ := Finset.mem_filter.mp hx
        obtain ⟨t',ρ',rfl⟩ := rep hxB
        have hsub : code d ⊆ code (.D t' ρ') := hs.trans (least_code_sub (below_dt.mp hxy).1)
        have he := inject hd hxB (Finset.eq_of_subset_of_card_le hsub (cmp hlt))
        exact (ne_of_lt hlt) (congrArg score he.symm)
      · intro hs
        have hc := Finset.card_lt_card (lt_of_le_not_ge msub hs)
        exact ⟨m,Finset.mem_filter.mpr ⟨hmB,Prod.Lex.left _ _ hc⟩,
          D_le_face (least_agrees W σ) fr.mask_ok (ext_full _)⟩
    have hit (R : Finset (Fin b)) (hR : R ⊆ Ω) (hn : R.Nonempty) :
        (∃ x ∈ prev, x ≤ Q.T (cut t R) N) ↔ ∃ i ∈ R, i ∈ P := by
      rw [found R hR]
      constructor
      · rintro (hp | ⟨i,hi,ht⟩)
        · obtain ⟨i,hi⟩ := hn
          exact ⟨i,hi,Finset.mem_filter.mpr ⟨hR hi,Or.inl hp⟩⟩
        · exact ⟨i,hi,Finset.mem_filter.mpr ⟨hR hi,Or.inr ht⟩⟩
      · rintro ⟨i,hi,hp⟩
        exact (Finset.mem_filter.mp hp).2.imp_right (fun h => ⟨i,hi,h⟩)
    have hPn : P.Nonempty := by
      obtain ⟨x,hx⟩ := hnon
      have hxI : x ∈ I := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
      obtain ⟨xa,_,xt⟩ := mem_between.mp hxI
      have hxle := ((below_roof fr.roof xa).mp xt).le
      have h0 : cut t Ω = τ := cut_unique ht
      obtain ⟨i,_,hi⟩ := (hit Ω (Finset.Subset.refl _) (roof_nonempty fr.roof hb hbpos)).mp
        ⟨x,hx,by simpa only [h0] using hxle⟩
      exact ⟨i,hi⟩
    have hsel := flat_parts chart (Finset.empty_subset _) (P:=P) (by
      simpa only [Finset.sdiff_empty] using (show P ⊆ Ω from Finset.filter_subset _ _)) hPn
    have he : (generated I prev).filter (d < ·) =
        (between W d hi).filter (fun z => ∃ i ∈ releasedQ z, i ∈ P) := by
      ext z
      simp only [Finset.mem_filter, mem_generated]
      have eP : z ∈ I ∧ d < z ↔ z ∈ between W d hi := by
        rw [← show I.filter (d < ·) = between W d hi from sub_between hdI, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hz,hprev⟩,hdz⟩
        have hz' := eP.mp ⟨hz,hdz⟩
        obtain ⟨R,hne,hR,_,rfl⟩ := (chart z).mp hz'
        exact ⟨hz',by simpa [releasedQ,released_cut] using (hit R hR.le (Finset.empty_ssubset.mp hne)).mp hprev⟩
      · rintro ⟨hz,hh⟩
        obtain ⟨hzI,hdz⟩ := eP.mpr hz
        obtain ⟨R,hne,hR,_,rfl⟩ := (chart z).mp hz
        refine ⟨⟨hzI,(hit R hR.le (Finset.empty_ssubset.mp hne)).mpr ?_⟩,hdz⟩
        simpa [releasedQ,released_cut] using hh
    change Nonempty (Parts (fun C => C ∈ orderComplex ((generated I prev).filter (d < ·))) _)
    rw [he]
    simpa [Ω] using hsel

/-- With all PE coordinates fixed across an interval, the cap case is the
union of the cones on its D atoms. The other upper intervals are rank-selected Boolean intervals. -/
private theorem roof_parts {W : Finset (Fin c)} (hb₀ : 0 < b) (hb : b % 2 = 0)
    {a : Q b c} {hi : Option (Q b c)} {τ N} (hr : Roof hi τ N)
    (ha : a.Allowed W ∨ a = bottom b c) (hy : ∀ y ∈ hi, y.Allowed W)
    (hay : ∀ y ∈ hi, a < y) (hg : GapFree W a hi) : IntervalParts W a hi := by
  cases a with
  | cap σ => exact cap_roof_parts hb hb₀ (makeCapRoof hr hg ha hy hay)
  | D t ρ => exact D_roof_parts hb₀ hb (ha.resolve_right (by intro e; cases e)) hr hay hg
  | T σ M => exact T_roof_parts hb (ha.resolve_right (by intro e; cases e)) hr hay hg

private theorem gapFree_base {W : Finset (Fin c)} (hb₀ : 2 ≤ b) (hb : b % 2 = 0)
    (a : Q b c) (hi : Option (Q b c)) (ha : a.Allowed W ∨ a = bottom b c)
    (hy : ∀ y ∈ hi, y.Allowed W) (hay : ∀ y ∈ hi, a < y) (hg : GapFree W a hi) :
    IntervalParts W a hi := by
  have hp : 0 < b := by omega
  cases hi with
  | none =>
    exact roof_parts hp hb (τ:=fun _ => none) (N:=fun _ => true) (Or.inr ⟨rfl,rfl,rfl⟩) ha hy hay hg
  | some y =>
    cases y with
    | cap σ => exact lower_upper_parts hb ha (hy _ rfl) (hay _ rfl) (by simp [level]) hg
    | D t ρ => exact lower_upper_parts hb ha (hy _ rfl) (hay _ rfl) (by simp [level]) hg
    | T τ N => exact roof_parts hp hb (Or.inl ⟨rfl,(hy _ rfl).1⟩) ha hy hay hg

theorem intervalsVanish (W : Finset (Fin c)) (hb₀ : 2 ≤ b) (hb : b % 2 = 0) : IntervalsVanish b W :=
  intervals_of_gapFree hb (gapFree_base hb₀ hb)

end Q
end L40R2Aux

theorem unitProof_L40R2 : L40.L40R2 := by
  intro l m row s W hw
  have H := L40R2Aux.Q.pure_and_dim (s := s) row hw
  exact ⟨H.1, L40R2Aux.Q.isCM_of_intervals row hw
    (L40R2Aux.Q.intervalsVanish W row.2.2.1 row.2.2.2.1), H.2⟩
