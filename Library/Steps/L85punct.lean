/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Base001.Basic
public import Library.StepsL3s.Shend

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace L85Punct

/-- A forest: an ordered list of slots. A slot is a boundary edge (`leaf`) or a side beyond which a tile `y` lies
(`node y j r`: the tile `y`, its own slots `j`, then the other slots `r` of the list). The slots stand in clockwise order. -/
inductive F (S : Type) : Type
  | nil : F S
  | leaf (r : F S) : F S
  | node (y : S) (j r : F S) : F S

namespace F
variable {S : Type}

/-- number of slots -/
def len : F S → ℕ
  | nil => 0
  | leaf r => len r + 1
  | node _ _ r => len r + 1

/-- number of boundary edges -/
def lv : F S → ℕ
  | nil => 0
  | leaf r => lv r + 1
  | node _ j r => lv j + lv r

/-- the tiles -/
def tl : F S → List S
  | nil => []
  | leaf r => tl r
  | node y j r => y :: (tl j ++ tl r)

/-- each tile `y` has `w y + 1` slots; with the side towards its parent it has `w y + 2` sides -/
def V (w : S → ℕ) : F S → Prop
  | nil => True
  | leaf r => V w r
  | node y j r => len j = w y + 1 ∧ V w j ∧ V w r

variable [DecidableEq S]

/-- the set of the tiles -/
def con (k : F S) : Finset S := k.tl.toFinset

/-- The diagonals above the tiles, read from the edge number `o` on: (the number of the first edge below the diagonal, that number plus
the number of edges below it, the tiles below it). -/
def ar : ℕ → F S → Finset (ℕ × ℕ × Finset S)
  | _, nil => ∅
  | o, leaf r => ar (o + 1) r
  | o, node y j r => insert (o, o + lv j, insert y (con j)) (ar o j ∪ ar (o + lv j) r)
end F

/-- A tiling of the punctured polygon, read from its base side. `up x A r B`: the tile `x` at the base does not touch the puncture; its
other sides are, in clockwise order, the slots `A`, the side beyond which the puncture lies (beyond it the tiling `r`, which has this side
as its base), and the slots `B`. `two x A f B`: the tile `x` at the base touches the puncture `z` between the slots `A` and the slots `B`;
so it has two rays (sides that end in `z`). `f` is the part between its two rays, with the ray after `z` as the base; the first edge of
`f` is the ray before `z`. `f = leaf nil` says that the two rays are the same ray. -/
inductive Pn (S : Type) : Type
  | up (x : S) (A : F S) (r : Pn S) (B : F S) : Pn S
  | two (x : S) (A f B : F S) : Pn S

/-- The data of a diagonal. The gaps between the boundary edges have the numbers `0, 1, ...` in clockwise order; the base side of the
whole polygon is the edge from the last gap to the gap `0`. `cut lo hi C`: from the gap `lo` to the gap `hi`, the base is not below it, the
tiles below it are `C`. `over lo hi C`: from `lo` to `hi`, the base is below it, together with the tiles `C`. `ray g C`: from the gap `g`
to the puncture; `C` holds every tile once, with the phase that it has on the turn from the ray round to the ray again that holds the base. -/
inductive Arc (S : Type) : Type
  | cut (lo hi : ℕ) (C : Finset S) : Arc S
  | over (lo hi : ℕ) (C : Finset S) : Arc S
  | ray (g : ℕ) (C : Finset S) : Arc S
  deriving DecidableEq

section maps
variable {S : Type} [DecidableEq S] (sh : S → S)
/-- turn the tiles in `C` by one phase and leave the others -/
def tw (C : Finset S) (s : S) : S := if s ∈ C then sh s else s
/-- a diagonal before the puncture -/
def cA (c : ℕ × ℕ × Finset S) : Arc S := .cut c.1 c.2.1 c.2.2
/-- a diagonal after the puncture: its tiles are read one turn later -/
def cB (c : ℕ × ℕ × Finset S) : Arc S := .cut c.1 c.2.1 (c.2.2.image sh)
/-- A diagonal of the part between two rays, where `o` is the gap of the earlier ray and `T` is the set of all tiles. If the earlier ray
is below it, it is a ray; else it is a cut. (The first edge of the part is the earlier ray, so the gap numbers are less by one.) -/
def cF (o : ℕ) (T : Finset S) (c : ℕ × ℕ × Finset S) : Arc S :=
  if c.1 = o then .ray (c.2.1 - 1) (T.image (tw sh c.2.2)) else .cut (c.1 - 1) (c.2.1 - 1) (c.2.2.image sh)
end maps

namespace Pn
open F
variable {S : Type}

/-- number of boundary edges without the base -/
def lvP : Pn S → ℕ
  | up _ A r B => lv A + lvP r + lv B
  | two _ A f B => lv A + (lv f - 1) + lv B

/-- the tiles -/
def tlP : Pn S → List S
  | up x A r B => x :: (tl A ++ (tl B ++ tlP r))
  | two x A f B => x :: (tl A ++ (tl B ++ tl f))

/-- every tile `x` has `w x + 2` vertices (the puncture is a vertex of a tile of the second kind) -/
def VP (w : S → ℕ) : Pn S → Prop
  | up x A r B => len A + len B = w x ∧ V w A ∧ V w B ∧ VP w r
  | two x A f B => len A + len B + 1 = w x ∧ len f = 1 ∧ V w A ∧ V w f ∧ V w B

variable [DecidableEq S]

/-- The data of all diagonals of a tiling; `o` is the first gap after the base, `K` is the set of the tiles below the base. -/
def DP (sh : S → S) : ℕ → Finset S → Pn S → Finset (Arc S)
  | o, K, up x A r B => (ar o A).image cA ∪ ((ar (o + lv A + lvP r) B).image (cB sh) ∪
      insert (Arc.over (o + lv A) (o + lv A + lvP r) (insert x (K ∪ (con A ∪ con B))))
        (DP sh (o + lv A) (insert x (K ∪ (con A ∪ con B))) r))
  | o, K, two x A f B => (ar o A).image cA ∪ ((ar (o + lv A + (lv f - 1)) B).image (cB sh) ∪
      insert (Arc.ray (o + lv A) (insert x (K ∪ (con A ∪ con B)) ∪ con f))
        ((ar (o + lv A) f).image (cF sh (o + lv A) (insert x (K ∪ (con A ∪ con B)) ∪ con f))))
end Pn

section statement
open F1 SHL Pn
variable {t : ℕ} (a : Fin t → ℕ) (e : ℕ)

/-- A symbol is a pair (index of the tile, phase in `ℤ/e`). One turn round the puncture adds 1 to the phase. -/
def turn (s : Fin t × ZMod e) : Fin t × ZMod e := (s.1, s.2 + 1)

/-- `p` is a tiling with exactly one tile of each index `i`, with `a i + 2` vertices and any phase. -/
def IsTiling (p : Pn (Fin t × ZMod e)) : Prop := VP (fun s => a s.1) p ∧ ((tlP p).map Prod.fst).Perm (List.finRange t)

/-- The data of the tiling `p` of the whole punctured polygon (no tile is below the base). -/
def data (p : Pn (Fin t × ZMod e)) : Finset (Arc (Fin t × ZMod e)) := DP (turn e) 0 ∅ p

/-- For every number `t ≥ 1` of tiles, all weights
`a i ≥ 1` and every number `e ≥ 2` of phases: the sets of data that are contained in the data of one tiling form a finite complex
`K = X(a; The linear
order on the data is arbitrary; the definitions of the library use it for the signs only. -/
def PUNCT : Prop := ∀ (t : ℕ) (a : Fin t → ℕ) (e : ℕ), 1 ≤ t → (∀ i, 1 ≤ a i) → 2 ≤ e →
  (∃ K : Finset (Finset (Arc (Fin t × ZMod e))), ∀ s, s ∈ K ↔ ∃ p, IsTiling a e p ∧ s ⊆ data e p) ∧
  ∀ [LinearOrder (Arc (Fin t × ZMod e))] (K : Finset (Finset (Arc (Fin t × ZMod e)))),
    (∀ s, s ∈ K ↔ ∃ p, IsTiling a e p ∧ s ⊆ data e p) → Shellable K ∧ IsCM K ∧ dim K = (t : ℤ) - 1
end statement

end L85Punct

namespace L85Punct

namespace F
variable {S : Type}

def app : F S → F S → F S
  | nil, b => b
  | leaf r, b => leaf (app r b)
  | node y j r, b => node y j (app r b)

/-- boundary edges in each slot -/
def slots : F S → List ℕ
  | nil => []
  | leaf r => 1 :: slots r
  | node _ j r => lv j :: slots r

def mp (g : S → S) : F S → F S
  | nil => nil
  | leaf r => leaf (mp g r)
  | node y j r => node (g y) (mp g j) (mp g r)

variable [DecidableEq S]

/-- the preorder key of a tile and of all tiles below it -/
def rkF (κ : S → ℕ) : F S → List ℕ
  | nil => []
  | leaf r => rkF κ r
  | node y j r => κ y :: 0 :: (slots j ++ (rkF κ j ++ rkF κ r))

def rk (κ : S → ℕ) (x : S) (k : F S) : List ℕ := κ x :: 0 :: (slots k ++ rkF κ k)

/-- no improving move: `h` = the given face, `L` = the last slot may be open, `q` = the key of the tile above -/
def good (h : ℕ × ℕ × Finset S → Prop) (κ : S → ℕ) : Prop → ℕ → ℕ → F S → Prop
  | _, _, _, nil => True
  | L, q, o, leaf r => good h κ L q (o + 1) r
  | L, q, o, node y j r => (h (o, o + lv j, insert y (con j)) ∨ (L ∧ r = nil ∧ q < κ y)) ∧
      good h κ True (κ y) o j ∧ good h κ L q (o + lv j) r

end F

/-- `l₁` is smaller than `l₂` at the first difference. -/
def LT' (l₁ l₂ : List ℕ) : Prop := ∃ (p : List ℕ) (a b : ℕ) (s₁ s₂ : List ℕ), l₁ = p ++ a :: s₁ ∧ l₂ = p ++ b :: s₂ ∧ a < b

theorem LT'.ctx {l₁ l₂ : List ℕ} (h : LT' l₁ l₂) (p s s' : List ℕ) : LT' (p ++ (l₁ ++ s)) (p ++ (l₂ ++ s')) := by
  obtain ⟨q, a, b, s₁, s₂, rfl, rfl, hab⟩ := h
  exact ⟨p ++ q, a, b, s₁ ++ s, s₂ ++ s', by simp, by simp, hab⟩

theorem LT'.cons {l₁ l₂ : List ℕ} (h : LT' l₁ l₂) (a : ℕ) : LT' (a :: l₁) (a :: l₂) := by
  simpa using h.ctx [a] [] []

theorem LT'.app {l₁ l₂ : List ℕ} (h : LT' l₁ l₂) (s s' : List ℕ) : LT' (l₁ ++ s) (l₂ ++ s') := by
  simpa using h.ctx [] s s'

theorem LT'.pre {l₁ l₂ : List ℕ} (h : LT' l₁ l₂) (p : List ℕ) : LT' (p ++ l₁) (p ++ l₂) := by
  simpa using h.ctx p [] []

theorem LT'.head {a b : ℕ} (h : a < b) (s s' : List ℕ) : LT' (a :: s) (b :: s') := ⟨[], a, b, s, s', rfl, rfl, h⟩

theorem LT'.lt {l₁ l₂ : List ℕ} (h : LT' l₁ l₂) : l₁ < l₂ := by
  obtain ⟨p, a, b, s₁, s₂, rfl, rfl, hab⟩ := h
  induction p with
  | nil => exact List.Lex.rel hab
  | cons c p ih => exact List.Lex.cons ih

namespace F
variable {S : Type}

section app
theorem app_nil (a : F S) : app a nil = a := by
  induction a <;> simp_all [app]
theorem app_assoc (a b c : F S) : app (app a b) c = app a (app b c) := by
  induction a <;> simp_all [app]
theorem len_app (a b : F S) : len (app a b) = len a + len b := by
  induction a <;> simp_all [app, len] <;> omega
theorem lv_app (a b : F S) : lv (app a b) = lv a + lv b := by
  induction a <;> simp_all [app, lv] <;> omega
theorem tl_app (a b : F S) : tl (app a b) = tl a ++ tl b := by
  induction a <;> simp_all [app, tl]
theorem slots_app (a b : F S) : slots (app a b) = slots a ++ slots b := by
  induction a <;> simp_all [app, slots]
theorem rkF_app (κ : S → ℕ) (a b : F S) : rkF κ (app a b) = rkF κ a ++ rkF κ b := by
  induction a <;> simp_all [app, rkF]
theorem V_app (w : S → ℕ) (a b : F S) : V w (app a b) ↔ V w a ∧ V w b := by
  induction a <;> simp_all [app, V, and_assoc]
theorem len_slots (a : F S) : (slots a).length = len a := by
  induction a <;> simp_all [slots, len]

theorem split (n : ℕ) (a : F S) (h : n ≤ len a) : ∃ b c, a = app b c ∧ len b = n := by
  induction a generalizing n with
  | nil => exact ⟨nil, nil, rfl, by simp [len] at h ⊢; omega⟩
  | leaf r ih =>
    cases n with
    | zero => exact ⟨nil, leaf r, rfl, rfl⟩
    | succ n => obtain ⟨b, c, rfl, hb⟩ := ih n (by simp [len] at h; omega); exact ⟨leaf b, c, rfl, by simp [len, hb]⟩
  | node y j r _ ih =>
    cases n with
    | zero => exact ⟨nil, node y j r, rfl, rfl⟩
    | succ n => obtain ⟨b, c, rfl, hb⟩ := ih n (by simp [len] at h; omega); exact ⟨node y j b, c, rfl, by simp [len, hb]⟩

theorem eq_nil_of_len {a : F S} (h : len a = 0) : a = nil := by cases a <;> simp_all [len]
theorem len_pos_of_ne {a : F S} (h : a ≠ nil) : 1 ≤ len a := by cases a <;> simp_all [len]
end app

section weights
variable (w : S → ℕ)
theorem lv_eq {k : F S} (h : V w k) : lv k = len k + ((tl k).map w).sum := by
  induction k with
  | nil => rfl
  | leaf r ih => simp only [V] at h; simp [lv, len, tl, ih h]; omega
  | node y j r ihj ihr =>
    obtain ⟨h1, h2, h3⟩ := h
    simp [lv, len, tl, ihj h2, ihr h3, h1]; omega
theorem len_le_lv {k : F S} (h : V w k) : len k ≤ lv k := by rw [lv_eq w h]; omega
end weights

variable [DecidableEq S]

theorem con_app (a b : F S) : con (app a b) = con a ∪ con b := by simp [con, tl_app]
theorem mem_con {a : F S} {s : S} : s ∈ con a ↔ s ∈ tl a := by simp [con]
@[simp] theorem con_nil : con (nil : F S) = ∅ := rfl
theorem con_leaf (r : F S) : con (leaf r) = con r := rfl
theorem con_node (y : S) (j r : F S) : con (node y j r) = insert y (con j ∪ con r) := by simp [con, tl]

theorem ar_app (o : ℕ) (a b : F S) : ar o (app a b) = ar o a ∪ ar (o + lv a) b := by
  induction a generalizing o with
  | nil => simp [app, ar, lv]
  | leaf r ih => simp [app, ar, lv, ih, add_assoc, add_comm 1]
  | node y j r _ ih => simp [app, ar, lv, ih, add_assoc, Finset.insert_union, Finset.union_assoc]

section bounds
variable {w : S → ℕ} (hw : ∀ s, 1 ≤ w s)
include hw

theorem ar_bd {k : F S} (hk : V w k) {o : ℕ} {c : ℕ × ℕ × Finset S} (hc : c ∈ ar o k) :
    o ≤ c.1 ∧ c.2.1 ≤ o + lv k ∧ c.1 + 2 ≤ c.2.1 ∧ c.2.2 ⊆ con k ∧ (2 ≤ len k → c.2.1 < c.1 + lv k) := by
  induction k generalizing o with
  | nil => simp [ar] at hc
  | leaf r ih =>
    have h1 := ih hk (o := o + 1) hc
    refine ⟨by omega, by simp [lv]; omega, h1.2.2.1, h1.2.2.2.1, ?_⟩
    intro _; simp [lv]; omega
  | node y j r ihj ihr =>
    obtain ⟨h1, h2, h3⟩ := hk
    have hj : 2 ≤ lv j := by have := len_le_lv w h2; have := hw y; omega
    have hr : r ≠ nil → 1 ≤ lv r := fun h => le_trans (len_pos_of_ne h) (len_le_lv w h3)
    have hr' : 2 ≤ len (node y j r) → 1 ≤ lv r := by
      intro h; apply hr; rintro rfl; simp [len] at h
    simp only [ar, Finset.mem_insert, Finset.mem_union] at hc
    rcases hc with rfl | hc | hc
    · refine ⟨le_rfl, by simp [lv], by simpa using hj, ?_, ?_⟩
      · rw [con_node]; intro s; simp; tauto
      · intro h; have := hr' h; simp [lv]; omega
    · have h4 := ihj h2 hc
      refine ⟨h4.1, by simp [lv]; omega, h4.2.2.1, ?_, ?_⟩
      · rw [con_node]; exact h4.2.2.2.1.trans (by intro s; simp; tauto)
      · intro h; have := h4.2.2.2.2 (by have := hw y; omega); simp [lv]; omega
    · have h4 := ihr h3 hc
      refine ⟨by omega, by simp [lv]; omega, h4.2.2.1, ?_, ?_⟩
      · rw [con_node]; exact h4.2.2.2.1.trans (by intro s; simp; tauto)
      · intro h; simp [lv]; omega

theorem card_ar {k : F S} (hk : V w k) (o : ℕ) : (ar o k).card = (tl k).length := by
  induction k generalizing o with
  | nil => rfl
  | leaf r ih => simpa [ar, tl] using ih hk (o + 1)
  | node y j r ihj ihr =>
    obtain ⟨h1, h2, h3⟩ := hk
    rw [ar, Finset.card_insert_of_notMem, Finset.card_union_of_disjoint, ihj h2, ihr h3]
    · simp [tl]
    · rw [Finset.disjoint_left]; intro c hc hc'
      have a1 := ar_bd hw h2 hc; have a2 := ar_bd hw h3 hc'; omega
    · rw [Finset.mem_union]; rintro (hc | hc)
      · have a1 := (ar_bd hw h2 hc).2.2.2.2 (by have := hw y; omega); simp at a1
      · have a1 := ar_bd hw h3 hc; have := len_le_lv w h2; simp at a1; omega
end bounds

section uniq
variable {h : ℕ × ℕ × Finset S → Prop} {κ : S → ℕ}

theorem min_prop {L : Prop} {q o : ℕ} {k : F S} (hk : good h κ L q o k) {s : S} (hs : s ∈ tl k) :
    (∃ c ∈ ar o k, h c ∧ s ∈ c.2.2) ∨ (L ∧ q < κ s) := by
  induction k generalizing L q o with
  | nil => simp [tl] at hs
  | leaf r ih => exact ih hk hs
  | node y j r ihj ihr =>
    obtain ⟨h1, h2, h3⟩ := hk
    have key : (∃ c ∈ ar o (node y j r), h c ∧ s ∈ c.2.2) ∨ s ∈ tl r ∨ ((L ∧ q < κ y) ∧ (s = y ∨ s ∈ tl j)) := by
      simp only [tl, List.mem_cons, List.mem_append] at hs
      rcases h1 with h1 | ⟨hL, _, hq⟩
      · rcases hs with rfl | hs | hs
        · exact .inl ⟨_, by simp [ar], h1, by simp⟩
        · exact .inl ⟨_, by simp [ar], h1, by simp [mem_con, hs]⟩
        · exact .inr (.inl hs)
      · rcases hs with rfl | hs | hs
        · exact .inr (.inr ⟨⟨hL, hq⟩, .inl rfl⟩)
        · exact .inr (.inr ⟨⟨hL, hq⟩, .inr hs⟩)
        · exact .inr (.inl hs)
    rcases key with key | hr | ⟨⟨hL, hq⟩, rfl | hj⟩
    · exact .inl key
    · rcases ihr h3 hr with ⟨c, hc, h4⟩ | h4
      · exact .inl ⟨c, by simp [ar, hc], h4⟩
      · exact .inr h4
    · exact .inr ⟨hL, hq⟩
    · rcases ihj h2 hj with ⟨c, hc, h4⟩ | h4
      · exact .inl ⟨c, by simp [ar, hc], h4⟩
      · exact .inr ⟨hL, hq.trans h4.2⟩

variable {w : S → ℕ} (hw : ∀ s, 1 ≤ w s) (hκ : Function.Injective κ)
include hw hκ

theorem root_eq {x x' : S} {o : ℕ} {k k' : F S} (hv : V w k) (hv' : V w k')
    (hk : good h κ True (κ x) o k) (hk' : good h κ True (κ x') o k')
    (hx : x ∉ con k) (hx' : x' ∉ con k') (hs : insert x (con k) = insert x' (con k'))
    (hag : ∀ c, h c → (c ∈ ar o k ↔ c ∈ ar o k')) : x = x' := by
  by_contra hne
  have h1 : x ∈ tl k' := by
    have : x ∈ insert x' (con k') := hs ▸ Finset.mem_insert_self _ _
    simpa [hne, mem_con] using this
  have h2 : x' ∈ tl k := by
    have : x' ∈ insert x (con k) := hs ▸ Finset.mem_insert_self _ _
    simpa [Ne.symm hne, mem_con] using this
  have a1 : κ x' < κ x := by
    rcases min_prop hk' h1 with ⟨c, hc, hh, hm⟩ | h3
    · exact absurd ((ar_bd hw hv ((hag c hh).2 hc)).2.2.2.1 hm) hx
    · exact h3.2
  have a2 : κ x < κ x' := by
    rcases min_prop hk h2 with ⟨c, hc, hh, hm⟩ | h3
    · exact absurd ((ar_bd hw hv' ((hag c hh).1 hc)).2.2.2.1 hm) hx'
    · exact h3.2
  omega

theorem sep_j {y : S} {j r : F S} {o : ℕ} (hv : V w (node y j r)) {c : ℕ × ℕ × Finset S} :
    c ∈ ar o j ↔ c ∈ ar o (node y j r) ∧ c.2.1 ≤ o + lv j ∧ c.2.1 < c.1 + lv j := by
  obtain ⟨h1, h2, h3⟩ := hv
  constructor
  · intro hc
    have a1 := ar_bd hw h2 hc
    exact ⟨by simp [ar, hc], a1.2.1, a1.2.2.2.2 (by have := hw y; omega)⟩
  · rintro ⟨hc, h4, h5⟩
    simp only [ar, Finset.mem_insert, Finset.mem_union] at hc
    rcases hc with rfl | hc | hc
    · simp at h5
    · exact hc
    · have a1 := ar_bd hw h3 hc; omega

theorem sep_r {y : S} {j r : F S} {o : ℕ} (hv : V w (node y j r)) {c : ℕ × ℕ × Finset S} :
    c ∈ ar (o + lv j) r ↔ c ∈ ar o (node y j r) ∧ o + lv j ≤ c.1 := by
  obtain ⟨h1, h2, h3⟩ := hv
  have hj : 2 ≤ lv j := by have := len_le_lv w h2; have := hw y; omega
  constructor
  · intro hc
    exact ⟨by simp [ar, hc], (ar_bd hw h3 hc).1⟩
  · rintro ⟨hc, h4⟩
    simp only [ar, Finset.mem_insert, Finset.mem_union] at hc
    rcases hc with rfl | hc | hc
    · simp at h4; omega
    · have a1 := ar_bd hw h2 hc; omega
    · exact hc

omit hw hκ in
theorem lv_congr {k k' : F S} (hv : V w k) (hv' : V w k') (hl : len k = len k') (hs : con k = con k')
    (hn : (tl k).Nodup) (hn' : (tl k').Nodup) : lv k = lv k' := by
  rw [lv_eq w hv, lv_eq w hv', hl, ((List.perm_of_nodup_nodup_toFinset_eq hn hn' hs).map w).sum_eq]

/-- two equal top diagonals give equal subtrees -/
theorem node_eq {y y' : S} {j j' : F S} {o : ℕ} (hj : len j = w y + 1) (hj' : len j' = w y' + 1) (hv : V w j) (hv' : V w j')
    (hk : good h κ True (κ y) o j) (hk' : good h κ True (κ y') o j') (hn : (y :: tl j).Nodup) (hn' : (y' :: tl j').Nodup)
    (hs : insert y (con j) = insert y' (con j')) (hag : ∀ c, h c → (c ∈ ar o j ↔ c ∈ ar o j')) :
    y = y' ∧ con j = con j' := by
  have hy : y ∉ con j := by simpa [mem_con] using (List.nodup_cons.1 hn).1
  have hy' : y' ∉ con j' := by simpa [mem_con] using (List.nodup_cons.1 hn').1
  have e := root_eq hw hκ hv hv' hk hk' hy hy' hs hag
  subst e
  refine ⟨rfl, ?_⟩
  have := congrArg (fun s => s.erase y) hs
  simpa [Finset.erase_insert hy, Finset.erase_insert hy'] using this

theorem uniq {k k' : F S} {L : Prop} {q o : ℕ} (hv : V w k) (hv' : V w k') (hk : good h κ L q o k) (hk' : good h κ L q o k')
    (hl : len k = len k') (hs : con k = con k') (hn : (tl k).Nodup) (hn' : (tl k').Nodup)
    (hag : ∀ c, h c → (c ∈ ar o k ↔ c ∈ ar o k')) : k = k' := by
  induction k generalizing k' L q o with
  | nil => exact (eq_nil_of_len (by simpa [len] using hl.symm)).symm
  | leaf r ih =>
    cases k' with
    | nil => simp [len] at hl
    | leaf r' => rw [ih (k' := r') (o := o + 1) hv hv' hk hk' (by simpa [len] using hl) hs hn hn' hag]
    | node y' j' r' =>
      exfalso
      obtain ⟨h1, _, _⟩ := hk'
      rcases h1 with h1 | ⟨_, h1, _⟩
      · have := (hag _ h1).2 (by simp [ar])
        have := (ar_bd (w := w) hw (k := r) (o := o + 1) hv this).1
        simp at this
      · subst h1
        have : r = nil := eq_nil_of_len (by simpa [len] using hl)
        subst this
        rw [con_leaf, con_node] at hs
        simp at hs
        exact absurd hs.symm (Finset.insert_ne_empty _ _)
  | node y j r ihj ihr =>
    cases k' with
    | nil => simp [len] at hl
    | leaf r' =>
      exfalso
      obtain ⟨h1, _, _⟩ := hk
      rcases h1 with h1 | ⟨_, h1, _⟩
      · have := (hag _ h1).1 (by simp [ar])
        have := (ar_bd (w := w) hw (k := r') (o := o + 1) hv' this).1
        simp at this
      · subst h1
        have : r' = nil := eq_nil_of_len (by simpa [len] using hl.symm)
        subst this
        rw [con_leaf, con_node] at hs
        simp at hs
    | node y' j' r' =>
      have hvv := hv; have hvv' := hv'
      obtain ⟨v1, v2, v3⟩ := hv
      obtain ⟨v1', v2', v3'⟩ := hv'
      obtain ⟨g1, g2, g3⟩ := hk
      obtain ⟨g1', g2', g3'⟩ := hk'
      have hlr : len r = len r' := by simpa [len] using hl
      have pj : 2 ≤ lv j := by have := len_le_lv w v2; have := hw y; omega
      have pj' : 2 ≤ lv j' := by have := len_le_lv w v2'; have := hw y'; omega
      have nn := hn; have nn' := hn'
      simp only [tl, List.nodup_cons, List.nodup_append, List.mem_append, not_or] at nn nn'
      have claim : lv j = lv j' ∧ insert y (con j) = insert y' (con j') := by
        by_cases hr : r = nil
        · subst hr
          have hr' : r' = nil := eq_nil_of_len (by simpa [len] using hlr.symm)
          subst hr'
          have := lv_congr hvv hvv' hl hs hn hn'
          refine ⟨by simpa [lv] using this, ?_⟩
          simpa [con_node] using hs
        · have hr' : r' ≠ nil := by rintro rfl; exact hr (eq_nil_of_len (by simpa [len] using hlr))
          have t : h (o, o + lv j, insert y (con j)) := by
            rcases g1 with g | ⟨_, g, _⟩
            · exact g
            · exact absurd g hr
          have t' : h (o, o + lv j', insert y' (con j')) := by
            rcases g1' with g | ⟨_, g, _⟩
            · exact g
            · exact absurd g hr'
          have u := (hag _ t).1 (by simp [ar])
          have u' := (hag _ t').2 (by simp [ar])
          simp only [ar, Finset.mem_insert, Finset.mem_union, Prod.mk.injEq] at u u'
          have k1 : lv j ≤ lv j' ∧ (lv j = lv j' → insert y (con j) = insert y' (con j')) := by
            rcases u with u | u | u
            · exact ⟨by omega, fun _ => u.2.2⟩
            · have := (ar_bd hw v2' u).2.2.2.2 (by have := hw y'; omega)
              simp at this; exact ⟨by omega, fun e => by omega⟩
            · have := (ar_bd hw v3' u).1; simp at this; omega
          have k2 : lv j' ≤ lv j := by
            rcases u' with u | u | u
            · omega
            · have := (ar_bd hw v2 u).2.2.2.2 (by have := hw y; omega)
              simp at this; omega
            · have := (ar_bd hw v3 u).1; simp at this; omega
          exact ⟨by omega, k1.2 (by omega)⟩
      obtain ⟨c1, c2⟩ := claim
      have agj : ∀ c, h c → (c ∈ ar o j ↔ c ∈ ar o j') := by
        intro c hc
        rw [sep_j hw hκ hvv, sep_j hw hκ hvv', hag c hc, c1]
      have agr : ∀ c, h c → (c ∈ ar (o + lv j) r ↔ c ∈ ar (o + lv j) r') := by
        intro c hc
        rw [sep_r hw hκ hvv, hag c hc, c1, sep_r hw hκ hvv']
      have nj : (y :: tl j).Nodup := List.nodup_cons.2 ⟨nn.1.1, nn.2.1⟩
      have nj' : (y' :: tl j').Nodup := List.nodup_cons.2 ⟨nn'.1.1, nn'.2.1⟩
      obtain ⟨e1, e2⟩ := node_eq hw hκ v1 v1' v2 v2' g2 g2' nj nj' c2 agj
      subst e1
      have e3 : j = j' := ihj v2 v2' g2 g2' (by omega) e2 nn.2.1 nn'.2.1 agj
      subst e3
      have e4 : con r = con r' := by
        ext s
        have hs' := Finset.ext_iff.1 hs s
        simp only [con_node, Finset.mem_insert, Finset.mem_union, mem_con] at hs' ⊢
        constructor
        · intro hh
          rcases hs'.1 (.inr (.inr hh)) with rfl | h1 | h1
          · exact absurd hh nn.1.2
          · exact absurd rfl (nn.2.2.2 s h1 s hh)
          · exact h1
        · intro hh
          rcases hs'.2 (.inr (.inr hh)) with rfl | h1 | h1
          · exact absurd hh nn'.1.2
          · exact absurd rfl (nn'.2.2.2 s h1 s hh)
          · exact h1
      rw [ihr v3 v3' g3 g3' hlr e4 nn.2.2.1 nn'.2.2.1 agr]

/-- two forests with all top diagonals in the face: the shorter one is the first part of the longer one -/
theorem prefix_eq {A A' : F S} {q q' o : ℕ} (hv : V w A) (hv' : V w A') (hk : good h κ False q o A) (hk' : good h κ False q' o A')
    (hl : len A ≤ len A') (hn : (tl A).Nodup) (hn' : (tl A').Nodup)
    (h1 : ∀ c, h c → c ∈ ar o A → c.1 < o + lv A' → c ∈ ar o A') (h2 : ∀ c, h c → c ∈ ar o A' → c.1 < o + lv A → c ∈ ar o A) :
    ∃ E, A' = app A E := by
  induction A generalizing A' o with
  | nil => exact ⟨A', rfl⟩
  | leaf r ih =>
    cases A' with
    | nil => simp [len] at hl
    | leaf r' =>
      obtain ⟨E, rfl⟩ := ih (A' := r') (o := o + 1) hv hv' hk hk' (by simpa [len] using hl) hn hn'
        (fun c hc hm hb => h1 c hc hm (by simp [lv]; omega)) (fun c hc hm hb => h2 c hc hm (by simp [lv]; omega))
      exact ⟨E, rfl⟩
    | node y' j' r' =>
      exfalso
      obtain ⟨g1, _, _⟩ := hk'
      rcases g1 with g1 | g1
      · have := h2 _ g1 (by simp [ar]) (by simp [lv])
        have := (ar_bd (w := w) hw (k := r) (o := o + 1) hv this).1
        simp at this
      · exact g1.1
  | node y j r ihj ihr =>
    have pj : 2 ≤ lv j := by have := len_le_lv w hv.2.1; have := hw y; have := hv.1; omega
    cases A' with
    | nil => simp [len] at hl
    | leaf r' =>
      exfalso
      obtain ⟨g1, _, _⟩ := hk
      rcases g1 with g1 | g1
      · have := h1 _ g1 (by simp [ar]) (by simp [lv])
        have := (ar_bd (w := w) hw (k := r') (o := o + 1) hv' this).1
        simp at this
      · exact g1.1
    | node y' j' r' =>
      have hvv := hv; have hvv' := hv'
      obtain ⟨v1, v2, v3⟩ := hv
      obtain ⟨v1', v2', v3'⟩ := hv'
      obtain ⟨g1, g2, g3⟩ := hk
      obtain ⟨g1', g2', g3'⟩ := hk'
      have pj' : 2 ≤ lv j' := by have := len_le_lv w v2'; have := hw y'; omega
      have nn := hn; have nn' := hn'
      simp only [tl, List.nodup_cons, List.nodup_append, List.mem_append, not_or] at nn nn'
      have t : h (o, o + lv j, insert y (con j)) := by
        rcases g1 with g | g
        · exact g
        · exact absurd g.1 id
      have t' : h (o, o + lv j', insert y' (con j')) := by
        rcases g1' with g | g
        · exact g
        · exact absurd g.1 id
      have u := h1 _ t (by simp [ar]) (by simp [lv]; omega)
      have u' := h2 _ t' (by simp [ar]) (by simp [lv]; omega)
      simp only [ar, Finset.mem_insert, Finset.mem_union, Prod.mk.injEq] at u u'
      have k1 : lv j ≤ lv j' ∧ (lv j = lv j' → insert y (con j) = insert y' (con j')) := by
        rcases u with u | u | u
        · exact ⟨by omega, fun _ => u.2.2⟩
        · have := (ar_bd hw v2' u).2.2.2.2 (by have := hw y'; omega)
          simp at this; exact ⟨by omega, fun e => by omega⟩
        · have := (ar_bd hw v3' u).1; simp at this; omega
      have k2 : lv j' ≤ lv j := by
        rcases u' with u | u | u
        · omega
        · have := (ar_bd hw v2 u).2.2.2.2 (by have := hw y; omega)
          simp at this; omega
        · have := (ar_bd hw v3 u).1; simp at this; omega
      have c1 : lv j = lv j' := by omega
      have c2 := k1.2 c1
      have agj : ∀ c, h c → (c ∈ ar o j ↔ c ∈ ar o j') := by
        intro c hc
        rw [sep_j hw hκ hvv, sep_j hw hκ hvv', c1]
        constructor
        · rintro ⟨a, b, d⟩; have t9 := (ar_bd hw hvv a).2.2.1; exact ⟨h1 c hc a (by simp only [lv]; omega), b, d⟩
        · rintro ⟨a, b, d⟩; have t9 := (ar_bd hw hvv' a).2.2.1; exact ⟨h2 c hc a (by simp only [lv]; omega), b, d⟩
      have nj : (y :: tl j).Nodup := List.nodup_cons.2 ⟨nn.1.1, nn.2.1⟩
      have nj' : (y' :: tl j').Nodup := List.nodup_cons.2 ⟨nn'.1.1, nn'.2.1⟩
      obtain ⟨e1, e2⟩ := node_eq hw hκ v1 v1' v2 v2' g2 g2' nj nj' c2 agj
      subst e1
      have e3 : j = j' := uniq hw hκ v2 v2' g2 g2' (by omega) e2 nn.2.1 nn'.2.1 agj
      subst e3
      have ag1 : ∀ c, h c → c ∈ ar (o + lv j) r → c.1 < o + lv j + lv r' → c ∈ ar (o + lv j) r' := by
        intro c hc hm hb
        have a := (sep_r hw hκ hvv).1 hm
        have hb' : c.1 < o + lv (node y j r') := by simp only [lv]; omega
        exact (sep_r hw hκ hvv').2 ⟨h1 c hc a.1 hb', a.2⟩
      have ag2 : ∀ c, h c → c ∈ ar (o + lv j) r' → c.1 < o + lv j + lv r → c ∈ ar (o + lv j) r := by
        intro c hc hm hb
        have a := (sep_r hw hκ hvv').1 hm
        have hb' : c.1 < o + lv (node y j r) := by simp only [lv]; omega
        exact (sep_r hw hκ hvv).2 ⟨h2 c hc a.1 hb', a.2⟩
      obtain ⟨E, rfl⟩ := ihr v3 v3' g3 g3' (by simpa [len] using hl) nn.2.2.1 nn'.2.2.1 ag1 ag2
      exact ⟨E, rfl⟩

end uniq

section improve
variable {h : ℕ × ℕ × Finset S → Prop} {κ : S → ℕ}

theorem bad_split {L : Prop} {q o : ℕ} {k : F S} (hb : ¬ good h κ L q o k) : ∃ A y j r, k = app A (node y j r) ∧
    ((¬ h (o + lv A, o + lv A + lv j, insert y (con j)) ∧ ¬ (L ∧ r = nil ∧ q < κ y)) ∨ ¬ good h κ True (κ y) (o + lv A) j) := by
  induction k generalizing o with
  | nil => exact absurd trivial hb
  | leaf r ih =>
    obtain ⟨A, y, j, r', rfl, hh⟩ := ih (o := o + 1) hb
    refine ⟨leaf A, y, j, r', rfl, ?_⟩
    rw [show o + lv (leaf A) = o + 1 + lv A by simp [lv]; omega]; exact hh
  | node y j r _ ih =>
    by_cases h1 : h (o, o + lv j, insert y (con j)) ∨ (L ∧ r = nil ∧ q < κ y)
    · by_cases h2 : good h κ True (κ y) o j
      · have h3 : ¬ good h κ L q (o + lv j) r := fun h3 => hb ⟨h1, h2, h3⟩
        obtain ⟨A, y', j', r', rfl, hh⟩ := ih h3
        refine ⟨node y j A, y', j', r', rfl, ?_⟩
        rw [show o + lv (node y j A) = o + lv j + lv A by simp [lv]; omega]; exact hh
      · exact ⟨nil, y, j, r, rfl, .inr (by simpa [lv] using h2)⟩
    · exact ⟨nil, y, j, r, rfl, .inl (by simpa [lv, not_or] using h1)⟩

theorem head_lt {w : S → ℕ} (hw : ∀ s, 1 ≤ w s) {j : F S} (hv : V w j) (hl : 2 ≤ len j) : ∃ a t, slots j = a :: t ∧ a < lv j := by
  cases j with
  | nil => simp [len] at hl
  | leaf r => exact ⟨1, slots r, rfl, by have := len_le_lv w (k := r) hv; simp [len] at hl; simp [lv]; omega⟩
  | node y i r => exact ⟨lv i, slots r, rfl, by have := len_le_lv w (k := r) hv.2.2; simp [len] at hl; simp [lv]; omega⟩

theorem pre_cons {α : Type} {l₁ l₂ p t : List α} {a : α} (he : l₁ ++ l₂ = p ++ a :: t) (hl : p.length < l₁.length) :
    ∃ u, l₁ = p ++ a :: u := by
  induction p generalizing l₁ with
  | nil =>
    cases l₁ with
    | nil => simp at hl
    | cons b l => simp at he; exact ⟨l, by simp [he.1]⟩
  | cons c p ih =>
    cases l₁ with
    | nil => simp at hl
    | cons b l =>
      simp at he hl
      obtain ⟨u, hu⟩ := ih he.2 hl
      exact ⟨u, by simp [he.1, hu]⟩

/-- opening a slot of the first part makes the slot list smaller -/
theorem slots_lt {w : S → ℕ} (hw : ∀ s, 1 ≤ w s) {A j r C E : F S} (hv : V w j) (hl : 2 ≤ len j)
    (he : app A (app j r) = app C E) (hc : len A < len C) (s s' : List ℕ) : LT' (slots C ++ s) (slots A ++ lv j :: s') := by
  obtain ⟨a, t, h1, h2⟩ := head_lt hw hv hl
  have h3 := congrArg slots he
  rw [slots_app, slots_app, slots_app, h1] at h3
  obtain ⟨u, hu⟩ := pre_cons (l₁ := slots C) (l₂ := slots E) (p := slots A) (a := a) (t := t ++ slots r) (by simp [← h3])
    (by rw [len_slots, len_slots]; exact hc)
  exact ⟨slots A, a, lv j, u ++ s, s', by simp [hu], rfl, h2⟩

theorem rkF_node (κ : S → ℕ) (A : F S) (y : S) (j r : F S) : rkF κ (app A (node y j r)) = rkF κ A ++ (rk κ y j ++ rkF κ r) := by
  rw [rkF_app]; simp [rkF, rk]

theorem perm_con {l l' : List S} (hp : l.Perm l') : l.toFinset = l'.toFinset := List.toFinset_eq_of_perm _ _ hp

theorem improve {w : S → ℕ} (hw : ∀ s, 1 ≤ w s) (hκ : Function.Injective κ) (n : ℕ) : ∀ (h : ℕ × ℕ × Finset S → Prop) (x : S) (k : F S) (o : ℕ),
    (tl k).length = n → V w k → len k = w x + 1 → (x :: tl k).Nodup → ¬ good h κ True (κ x) o k →
    ∃ x' k', len k' = w x' + 1 ∧ V w k' ∧ (x' :: tl k').Perm (x :: tl k) ∧
      (∃ d ∈ ar o k, ¬ h d ∧ ∀ c ∈ ar o k, c ≠ d → c ∈ ar o k') ∧ LT' (rk κ x' k') (rk κ x k) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro h x k o hn hv hl hnd hb
  obtain ⟨A, y, j, r, rfl, hh⟩ := bad_split hb
  rw [V_app] at hv
  obtain ⟨vA, vy, vj, vr⟩ := hv
  rw [len_app] at hl
  simp only [len] at hl
  have hlj : 2 ≤ len j := by have := hw y; omega
  rcases hh with ⟨h1, h2⟩ | h1
  · have harr : ∀ c ∈ ar o (app A (node y j r)), c ≠ (o + lv A, o + lv A + lv j, insert y (con j)) → c ∈ ar o (app A (app j r)) := by
      intro c hc hne
      rw [ar_app, ar] at hc
      rw [ar_app, ar_app]
      simp only [Finset.mem_union, Finset.mem_insert] at hc ⊢
      tauto
    have hdm : (o + lv A, o + lv A + lv j, insert y (con j)) ∈ ar o (app A (node y j r)) := by
      rw [ar_app, ar]; simp
    by_cases hr : r = nil
    · subst hr
      have hne : κ y ≠ κ x := by
        intro e; have := hκ e; subst this
        simp [tl_app, tl] at hnd
      have hlt : κ y < κ x := by
        have : ¬ κ x < κ y := fun hh => h2 ⟨trivial, rfl, hh⟩
        omega
      obtain ⟨C, E, he, hC⟩ := split (w y) (app A (app j nil)) (by simp only [len_app, len]; omega)
      have hE := congrArg len he
      simp only [len_app, len] at hE hl
      have hV : V w (app C E) := by rw [← he]; simp [V_app, vA, vj, V]
      rw [V_app] at hV
      have ht := congrArg tl he
      simp only [tl_app, tl, List.append_nil] at ht
      refine ⟨y, app C (node x E nil), by simp [len_app, len]; omega, by simp only [V_app, V]; exact ⟨hV.1, by omega, hV.2, trivial⟩, ?_,
        ⟨_, hdm, h1, fun c hc hne' => ?_⟩, LT'.head hlt _ _⟩
      · simp only [tl_app, tl, List.append_nil]
        rw [List.perm_iff_count]; intro a
        have := congrArg (List.count a) ht
        simp only [List.count_append, List.count_cons] at this ⊢
        omega
      · have := harr c hc hne'
        rw [he, ar_app] at this
        rw [ar_app, ar]
        simp only [Finset.mem_union, Finset.mem_insert] at this ⊢
        tauto
    · have hr1 := len_pos_of_ne hr
      obtain ⟨C, E, he, hC⟩ := split (w x) (app A (app j r)) (by simp only [len_app]; omega)
      have hE := congrArg len he
      simp only [len_app] at hE
      have hV : V w (app C E) := by rw [← he]; simp only [V_app]; exact ⟨vA, vj, vr⟩
      rw [V_app] at hV
      have ht := congrArg tl he
      simp only [tl_app] at ht
      refine ⟨x, app C (node y E nil), by simp [len_app, len]; omega, by simp only [V_app, V]; exact ⟨hV.1, by omega, hV.2, trivial⟩, ?_,
        ⟨_, hdm, h1, fun c hc hne' => ?_⟩, ?_⟩
      · simp only [tl_app, tl, List.append_nil]
        rw [List.perm_iff_count]; intro a
        have := congrArg (List.count a) ht
        simp only [List.count_append, List.count_cons] at this ⊢
        omega
      · have := harr c hc hne'
        rw [he, ar_app] at this
        rw [ar_app, ar]
        simp only [Finset.mem_union, Finset.mem_insert] at this ⊢
        tauto
      · have := slots_lt hw vj hlj he (by omega) (slots (node y E nil) ++ rkF κ (app C (node y E nil))) (slots r ++ rkF κ (app A (node y j r)))
        simp only [rk, slots_app, slots]
        simpa [slots] using (this.cons 0).cons (κ x)
  · have hn' : (tl j).length < n := by rw [← hn]; simp [tl_app, tl]; omega
    have hnd' : (y :: tl j).Nodup := by
      simp only [tl_app, tl, List.nodup_cons, List.nodup_append, List.mem_append, not_or] at hnd ⊢
      tauto
    obtain ⟨y', j', e1, e2, e3, ⟨d, d1, d2, d3⟩, e5⟩ := ih _ hn' h y j _ rfl vj vy hnd' h1
    have hlv : lv j' = lv j := by
      have a1 := (e3.map w).sum_eq
      rw [lv_eq w e2, lv_eq w vj, e1, vy]
      simp only [List.map_cons, List.sum_cons] at a1; omega
    have hcon : insert y' (con j') = insert y (con j) := by
      have := perm_con e3; simpa [con] using this
    refine ⟨x, app A (node y' j' r), by simp [len_app, len]; omega, by simp only [V_app, V]; exact ⟨vA, e1, e2, vr⟩, ?_,
      ⟨d, by rw [ar_app, ar]; simp [d1], d2, fun c hc hne' => ?_⟩, ?_⟩
    · simp only [tl_app, tl]
      rw [List.perm_iff_count] at e3 ⊢; intro a
      have := e3 a
      simp only [List.count_append, List.count_cons] at this ⊢
      omega
    · rw [ar_app, ar] at hc ⊢
      rw [hlv, hcon]
      simp only [Finset.mem_union, Finset.mem_insert] at hc ⊢
      have := d3 c
      tauto
    · simp only [rk, rkF_node, slots_app, slots, hlv]
      have := e5.ctx (κ x :: 0 :: (slots A ++ lv j :: slots r) ++ rkF κ A) (rkF κ r) (rkF κ r)
      simpa [rk] using this

/-- a forest that is not good has an open top diagonal, or an improving move inside one slot -/
theorem improve_slot {w : S → ℕ} (hw : ∀ s, 1 ≤ w s) (hκ : Function.Injective κ) {L : Prop} {q o : ℕ} {A : F S}
    (hv : V w A) (hn : (tl A).Nodup) (hb : ¬ good h κ L q o A) :
    (∃ A0 y j A2, A = app A0 (node y j A2) ∧ ¬ h (o + lv A0, o + lv A0 + lv j, insert y (con j)) ∧ ¬ (L ∧ A2 = nil ∧ q < κ y)) ∨
    (∃ A', V w A' ∧ len A' = len A ∧ slots A' = slots A ∧ lv A' = lv A ∧ (tl A').Perm (tl A) ∧
      (∃ d ∈ ar o A, ¬ h d ∧ ∀ c ∈ ar o A, c ≠ d → c ∈ ar o A') ∧ LT' (rkF κ A') (rkF κ A)) := by
  obtain ⟨A0, y, j, r, rfl, hh⟩ := bad_split hb
  rcases hh with ⟨h1, h2⟩ | h1
  · exact .inl ⟨A0, y, j, r, rfl, h1, h2⟩
  · right
    rw [V_app] at hv
    obtain ⟨vA, vy, vj, vr⟩ := hv
    have hnd' : (y :: tl j).Nodup := by
      simp only [tl_app, tl, List.nodup_cons, List.nodup_append, List.mem_append, not_or] at hn ⊢
      tauto
    obtain ⟨y', j', e1, e2, e3, ⟨d, d1, d2, d3⟩, e5⟩ := improve hw hκ _ h y j _ rfl vj vy hnd' h1
    have hlv : lv j' = lv j := by
      have a1 := (e3.map w).sum_eq
      rw [lv_eq w e2, lv_eq w vj, e1, vy]
      simp only [List.map_cons, List.sum_cons] at a1; omega
    have hcon : insert y' (con j') = insert y (con j) := by
      have := perm_con e3; simpa [con] using this
    refine ⟨app A0 (node y' j' r), by simp only [V_app, V]; exact ⟨vA, e1, e2, vr⟩, by simp [len_app, len], by simp [slots_app, slots, hlv],
      by simp [lv_app, lv, hlv], ?_, ⟨d, by rw [ar_app, ar]; simp [d1], d2, fun c hc hne' => ?_⟩, ?_⟩
    · simp only [tl_app, tl]
      rw [List.perm_iff_count] at e3 ⊢; intro a
      have := e3 a
      simp only [List.count_append, List.count_cons] at this ⊢
      omega
    · rw [ar_app, ar] at hc ⊢
      rw [hlv, hcon]
      simp only [Finset.mem_union, Finset.mem_insert] at hc ⊢
      have := d3 c
      tauto
    · rw [rkF_node, rkF_node]
      exact e5.ctx _ _ _

theorem ar_open {o : ℕ} {A0 A2 j : F S} {y : S} {c : ℕ × ℕ × Finset S} (hc : c ∈ ar o (app A0 (node y j A2)))
    (hne : c ≠ (o + lv A0, o + lv A0 + lv j, insert y (con j))) : c ∈ ar o (app A0 (app j A2)) := by
  rw [ar_app, ar] at hc
  rw [ar_app, ar_app]
  simp only [Finset.mem_union, Finset.mem_insert] at hc ⊢
  tauto

theorem mem_top (o : ℕ) (A0 A2 j : F S) (y : S) : (o + lv A0, o + lv A0 + lv j, insert y (con j)) ∈ ar o (app A0 (node y j A2)) := by
  rw [ar_app, ar]; simp

theorem ar_succ (o : ℕ) (k : F S) : ar (o + 1) k = (ar o k).image (fun c => (c.1 + 1, c.2.1 + 1, c.2.2)) := by
  induction k generalizing o with
  | nil => simp [ar]
  | leaf r ih => simp [ar, ih]
  | node y j r ihj ihr =>
    rw [ar, ar, Finset.image_insert, Finset.image_union, ihj, show o + 1 + lv j = (o + lv j) + 1 by omega, ihr]

end improve
end F

/-! ### Punctured tilings -/

namespace Pn
open F
variable {S : Type}

def root : Pn S → S
  | up x _ _ _ => x
  | two x _ _ _ => x

variable [DecidableEq S]

def rkP (w κ : S → ℕ) : Pn S → List ℕ
  | up x A r B => κ x :: (2 * w x + 1 - 2 * len A) :: (slots A ++ lvP r :: (slots B ++ (rkF κ A ++ (rkF κ B ++ rkP w κ r))))
  | two x A f B => κ x :: (2 * w x + 1 - (2 * len A + 1)) :: (slots A ++ (lv f - 1) :: (slots B ++ (rkF κ A ++ (rkF κ B ++ rkF κ f))))

/-- no improving move that keeps the given face `h` -/
def goodP (sh : S → S) (κ : S → ℕ) (pref : S → Prop) (h : Arc S → Prop) : ℕ → Finset S → Pn S → Prop
  | o, K, up x A r B => good (fun c => h (cA c)) κ False 0 o A ∧ good (fun c => h (cB sh c)) κ True (κ x) (o + lv A + lvP r) B ∧
      (h (Arc.over (o + lv A) (o + lv A + lvP r) (insert x (K ∪ (con A ∪ con B)))) ∨ (B = nil ∧ κ x < κ (root r))) ∧
      goodP sh κ pref h (o + lv A) (insert x (K ∪ (con A ∪ con B))) r
  | o, K, two x A f B => good (fun c => h (cA c)) κ False 0 o A ∧ good (fun c => h (cB sh c)) κ True (κ x) (o + lv A + (lv f - 1)) B ∧
      good (fun c => h (cF sh (o + lv A) (insert x (K ∪ (con A ∪ con B)) ∪ con f) c)) κ (B = nil) (κ x) (o + lv A) f ∧
      (h (Arc.ray (o + lv A) (insert x (K ∪ (con A ∪ con B)) ∪ con f)) ∨ (f = leaf nil ∧ B = nil ∧ pref x))

end Pn

/-- the place of the puncture in a sequence of slots -/
inductive Pu (S : Type) : Type
  | st (r : Pn S) : Pu S
  | zz (f : F S) : Pu S

namespace Pu
open F Pn
variable {S : Type}
def lvU : Pu S → ℕ
  | st r => lvP r
  | zz f => lv f - 1
def lenU : Pu S → ℕ
  | st _ => 1
  | zz _ => 2
def tlU : Pu S → List S
  | st r => tlP r
  | zz f => tl f
def VU (w : S → ℕ) : Pu S → Prop
  | st r => VP w r
  | zz f => len f = 1 ∧ V w f
def mkP (x : S) (A : F S) : Pu S → F S → Pn S
  | st r, B => up x A r B
  | zz f, B => two x A f B
def rkU (w κ : S → ℕ) : Pu S → List ℕ
  | st r => rkP w κ r
  | zz f => rkF κ f
theorem lenU_st (r : Pn S) : lenU (st r) = 1 := rfl
theorem lenU_zz (f : F S) : lenU (zz f) = 2 := rfl
theorem ex_mk (p : Pn S) : ∃ x A P B, p = mkP x A P B := by
  cases p with
  | up x A r B => exact ⟨x, A, st r, B, rfl⟩
  | two x A f B => exact ⟨x, A, zz f, B, rfl⟩
theorem root_mk (x : S) (A : F S) (P : Pu S) (B : F S) : root (mkP x A P B) = x := by cases P <;> rfl
theorem lvP_mk (x : S) (A : F S) (P : Pu S) (B : F S) : lvP (mkP x A P B) = lv A + lvU P + lv B := by cases P <;> rfl
theorem tlP_mk (x : S) (A : F S) (P : Pu S) (B : F S) : tlP (mkP x A P B) = x :: (tl A ++ (tl B ++ tlU P)) := by cases P <;> rfl
theorem VP_mk (w : S → ℕ) (x : S) (A : F S) (P : Pu S) (B : F S) :
    VP w (mkP x A P B) ↔ len A + lenU P + len B = w x + 1 ∧ V w A ∧ V w B ∧ VU w P := by
  cases P with
  | st r => simp only [mkP, VP, lenU, VU]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
  | zz f => simp only [mkP, VP, lenU, VU]; constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨by omega, ?_⟩ <;> tauto
theorem rkP_mk (w κ : S → ℕ) (x : S) (A : F S) (P : Pu S) (B : F S) : rkP w κ (mkP x A P B) =
    κ x :: (2 * w x + 1 - (2 * len A + (lenU P - 1))) :: (slots A ++ lvU P :: (slots B ++ (rkF κ A ++ (rkF κ B ++ rkU w κ P)))) := by
  cases P <;> rfl
variable [DecidableEq S]
def DU (sh : S → S) (o : ℕ) (K : Finset S) : Pu S → Finset (Arc S)
  | st r => insert (Arc.over o (o + lvP r) K) (DP sh o K r)
  | zz f => insert (Arc.ray o (K ∪ con f)) ((ar o f).image (cF sh o (K ∪ con f)))
def SD (sh : S → S) (o : ℕ) (K : Finset S) (A : F S) (P : Pu S) (B : F S) : Finset (Arc S) :=
  (ar o A).image cA ∪ ((ar (o + lv A + lvU P) B).image (cB sh) ∪ DU sh (o + lv A) K P)
theorem DP_mk (sh : S → S) (o : ℕ) (K : Finset S) (x : S) (A : F S) (P : Pu S) (B : F S) :
    DP sh o K (mkP x A P B) = SD sh o (insert x (K ∪ (con A ∪ con B))) A P B := by cases P <;> rfl

theorem mem_SD {sh : S → S} {o : ℕ} {K : Finset S} {A : F S} {P : Pu S} {B : F S} {c : Arc S} :
    c ∈ SD sh o K A P B ↔ (∃ a ∈ ar o A, cA a = c) ∨ (∃ a ∈ ar (o + lv A + lvU P) B, cB sh a = c) ∨ c ∈ DU sh (o + lv A) K P := by
  simp [SD]

/-- the ways to give the base tile `x` the first slots of the sequence `A, P, B`, and the rest to `y` -/
def RG (w : S → ℕ) (x y : S) (A : F S) (P : Pu S) (B : F S) (p : Pn S) : Prop :=
  (∃ C E, A = app C E ∧ len C = w x ∧ p = up x C (mkP y E P B) nil) ∨
  (∃ B1 E, B = app B1 E ∧ len A + lenU P + len B1 = w x ∧ p = mkP x A P (app B1 (node y E nil))) ∨
  (len A + 1 = w x ∧ ∃ f, P = zz f ∧ p = two x A (node y (app f B) nil) nil)

theorem regroup {w : S → ℕ} (hw : ∀ s, 1 ≤ w s) (sh : S → S) {x y : S} {A : F S} {P : Pu S} {B : F S}
    (vA : V w A) (vP : VU w P) (vB : V w B) (hl : len A + lenU P + len B = w x + w y + 1) (o : ℕ) (K : Finset S) :
    ∃ p, RG w x y A P B p ∧ VP w p ∧ (tlP p).Perm (x :: y :: (tl A ++ (tl B ++ tlU P))) ∧
      SD sh o (insert x (insert y (K ∪ (con A ∪ con B)))) A P B ⊆ DP sh o K p := by
  have hP : lenU P = 1 ∨ lenU P = 2 := by cases P <;> simp [lenU]
  by_cases c1 : w x ≤ len A
  · obtain ⟨C, E, rfl, hC⟩ := split (w x) A c1
    rw [len_app] at hl
    rw [V_app] at vA
    refine ⟨up x C (mkP y E P B) nil, .inl ⟨C, E, rfl, hC, rfl⟩, ?_, ?_, ?_⟩
    · simp only [VP, VP_mk]; exact ⟨by simp [len, hC], vA.1, trivial, by omega, vA.2, vB, vP⟩
    · simp only [tlP, tlP_mk, tl_app, tl]
      rw [List.perm_iff_count]; intro a
      simp only [List.count_append, List.count_cons, List.count_nil]; omega
    · have hK : insert y (insert x (K ∪ (con C ∪ con nil)) ∪ (con E ∪ con B)) = insert x (insert y (K ∪ (con (app C E) ∪ con B))) := by
        ext s; simp only [con_app, con_nil, Finset.mem_insert, Finset.mem_union, Finset.notMem_empty]; tauto
      intro c hc
      rw [mem_SD] at hc
      simp only [DP, DP_mk, hK, Finset.mem_union, Finset.mem_insert, mem_SD, Finset.mem_image]
      rcases hc with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | hc
      · rw [ar_app, Finset.mem_union] at ha
        rcases ha with ha | ha
        · exact .inl ⟨a, ha, rfl⟩
        · exact .inr (.inr (.inr (.inl ⟨a, ha, rfl⟩)))
      · refine .inr (.inr (.inr (.inr (.inl ⟨a, ?_, rfl⟩))))
        rwa [lv_app, ← add_assoc] at ha
      · refine .inr (.inr (.inr (.inr (.inr ?_))))
        rwa [lv_app, ← add_assoc] at hc
  by_cases c2 : len A + lenU P ≤ w x
  · obtain ⟨B1, E, rfl, hB⟩ := split (w x - (len A + lenU P)) B (by omega)
    rw [len_app] at hl
    rw [V_app] at vB
    refine ⟨mkP x A P (app B1 (node y E nil)), .inr (.inl ⟨B1, E, rfl, by omega, rfl⟩), ?_, ?_, ?_⟩
    · rw [VP_mk]; simp only [V_app, V, len_app, len]; exact ⟨by omega, vA, ⟨vB.1, by omega, vB.2, trivial⟩, vP⟩
    · simp only [tlP_mk, tl_app, tl]
      rw [List.perm_iff_count]; intro a
      simp only [List.count_append, List.count_cons, List.count_nil]; omega
    · have hK : insert x (K ∪ (con A ∪ con (app B1 (node y E nil)))) = insert x (insert y (K ∪ (con A ∪ con (app B1 E)))) := by
        ext s; simp only [con_app, con_node, con_nil, Finset.mem_insert, Finset.mem_union, Finset.notMem_empty]; tauto
      intro c hc
      rw [mem_SD] at hc
      rw [DP_mk, hK, mem_SD]
      rcases hc with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | hc
      · exact .inl ⟨a, ha, rfl⟩
      · refine .inr (.inl ⟨a, ?_, rfl⟩)
        rw [ar_app] at ha ⊢
        simp only [ar, Finset.mem_union, Finset.mem_insert] at ha ⊢; tauto
      · exact .inr (.inr hc)
  · cases P with
    | st r => simp [lenU] at c2; omega
    | zz f =>
      simp only [lenU] at c2 hl
      obtain ⟨hf, vf⟩ := vP
      have hlf : 1 ≤ lv f := by have := len_le_lv w vf; omega
      refine ⟨two x A (node y (app f B) nil) nil, .inr (.inr ⟨by omega, f, rfl, rfl⟩), ?_, ?_, ?_⟩
      · simp only [VP, V, V_app, len_app, len]; exact ⟨by omega, by simp, vA, ⟨by omega, ⟨vf, vB⟩, trivial⟩, trivial⟩
      · simp only [tlP, tl_app, tl, tlU]
        rw [List.perm_iff_count]; intro a
        simp only [List.count_append, List.count_cons, List.count_nil]; omega
      · have hK : insert x (K ∪ (con A ∪ con nil)) ∪ con (node y (app f B) nil) = insert x (insert y (K ∪ (con A ∪ con B))) ∪ con f := by
          ext s; simp only [con_app, con_node, con_nil, Finset.mem_insert, Finset.mem_union, Finset.notMem_empty]; tauto
        intro c hc
        rw [mem_SD] at hc
        simp only [DP, hK, Finset.mem_union, Finset.mem_insert, Finset.mem_image]
        rcases hc with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | hc
        · exact .inl ⟨a, ha, rfl⟩
        · refine .inr (.inr (.inr ⟨(a.1 + 1, a.2.1 + 1, a.2.2), ?_, ?_⟩))
          · have e9 : ar (o + lv A + lv f) B = (ar (o + lv A + (lv f - 1)) B).image (fun c => (c.1 + 1, c.2.1 + 1, c.2.2)) := by
              rw [show o + lv A + lv f = (o + lv A + (lv f - 1)) + 1 by omega, ar_succ]
            simp only [ar, ar_app, e9, Finset.mem_union, Finset.mem_insert]
            exact .inr (.inl (.inr (Finset.mem_image.2 ⟨a, ha, rfl⟩)))
          · have h1 := (ar_bd hw vB ha).1
            simp only [lvU] at h1
            simp only [cF, cB]
            split_ifs with hh
            · omega
            · simp
        · simp only [DU, Finset.mem_insert, Finset.mem_image] at hc
          rcases hc with rfl | ⟨a, ha, rfl⟩
          · exact .inr (.inr (.inl rfl))
          · refine .inr (.inr (.inr ⟨a, ?_, rfl⟩))
            simp only [ar, ar_app, Finset.mem_union, Finset.mem_insert]
            exact .inr (.inl (.inl ha))

theorem root_RG {w : S → ℕ} {x y : S} {A : F S} {P : Pu S} {B : F S} {p : Pn S} (h : RG w x y A P B p) : root p = x := by
  rcases h with ⟨C, E, _, _, rfl⟩ | ⟨B1, E, _, _, rfl⟩ | ⟨_, f, _, rfl⟩
  · rfl
  · exact root_mk _ _ _ _
  · rfl

theorem rk_head {w κ : S → ℕ} {p p' : Pn S} (h : κ (root p') < κ (root p)) : LT' (rkP w κ p') (rkP w κ p) := by
  cases p <;> cases p' <;> exact LT'.head h _ _

section ranks
variable {w κ : S → ℕ} (hw : ∀ s, 1 ≤ w s)
include hw

theorem rk_A {x y : S} {A0 j A2 B : F S} {P : Pu S} {p : Pn S} (vj : V w j) (hj : len j = w y + 1)
    (hl : len (app A0 (node y j A2)) + lenU P + len B = w x + 1) (h : RG w x y (app A0 (app j A2)) P B p) :
    LT' (rkP w κ p) (rkP w κ (mkP x (app A0 (node y j A2)) P B)) := by
  have hP : lenU P = 1 ∨ lenU P = 2 := by cases P <;> simp [lenU]
  have hy := hw y
  rw [rkP_mk]
  simp only [len_app, len] at hl
  rcases h with ⟨C, E, he, hC, rfl⟩ | ⟨B1, E, he, hB, rfl⟩ | ⟨hA, f, rfl, rfl⟩
  · simp only [rkP]
    apply LT'.cons
    by_cases hc : 2 * (len A0 + (len A2 + 1)) + (lenU P - 1) < 2 * w x
    · exact LT'.head (by simp only [len_app, len]; omega) _ _
    · rw [show 2 * w x + 1 - 2 * len C = 2 * w x + 1 - (2 * len (app A0 (node y j A2)) + (lenU P - 1)) by simp only [len_app, len]; omega]
      apply LT'.cons
      have := slots_lt hw vj (by omega) he (by omega)
      simp only [slots_app, slots, List.append_assoc, List.cons_append]
      exact this _ _
  · rw [rkP_mk]
    apply LT'.cons
    exact LT'.head (by simp only [len_app, len] at hB ⊢; omega) _ _
  · simp only [rkP]
    apply LT'.cons
    exact LT'.head (by simp only [len_app, len, lenU] at hA hl ⊢; omega) _ _

theorem rk_B {x y : S} {A B0 j B2 : F S} {P : Pu S} {p : Pn S} (vj : V w j) (hj : len j = w y + 1) (hn : B2 ≠ nil)
    (hl : len A + lenU P + len (app B0 (node y j B2)) = w x + 1) (h : RG w x y A P (app B0 (app j B2)) p) :
    LT' (rkP w κ p) (rkP w κ (mkP x A P (app B0 (node y j B2)))) := by
  have hP : lenU P = 1 ∨ lenU P = 2 := by cases P <;> simp [lenU]
  have hy := hw y
  have h2 := len_pos_of_ne hn
  simp only [len_app, len] at hl
  rcases h with ⟨C, E, he, hC, rfl⟩ | ⟨B1, E, he, hB, rfl⟩ | ⟨hA, f, rfl, rfl⟩
  · have := congrArg len he; simp only [len_app] at this; omega
  · rw [rkP_mk, rkP_mk]
    apply LT'.cons; apply LT'.cons; apply LT'.pre; apply LT'.cons
    have := slots_lt hw vj (by omega) he (by omega)
    simp only [slots_app, slots, List.append_assoc, List.cons_append]
    exact this _ _
  · simp only [lenU] at hl; omega

theorem rk_st {x y : S} {A A2 B2 B : F S} {P2 : Pu S} {p : Pn S} (hn : B ≠ nil) (h2 : len A2 + lenU P2 + len B2 = w y + 1) (v2 : V w B2)
    (hl : len A + 1 + len B = w x + 1) (h : RG w x y (app A A2) P2 (app B2 B) p) :
    LT' (rkP w κ p) (rkP w κ (mkP x A (st (mkP y A2 P2 B2)) B)) := by
  have hP : lenU P2 = 1 ∨ lenU P2 = 2 := by cases P2 <;> simp [lenU]
  have hy := hw y
  have h3 := len_pos_of_ne hn
  rcases h with ⟨C, E, he, hC, rfl⟩ | ⟨B1, E, he, hB, rfl⟩ | ⟨hA, f, rfl, rfl⟩
  · rw [rkP_mk]; simp only [rkP]
    apply LT'.cons
    exact LT'.head (by simp only [lenU_st]; omega) _ _
  · rw [rkP_mk, rkP_mk]
    apply LT'.cons
    by_cases hc : 0 < 2 * len A2 + (lenU P2 - 1)
    · exact LT'.head (by simp only [len_app, lenU_st] at hB ⊢; omega) _ _
    · have : A2 = nil := eq_nil_of_len (by omega)
      subst this
      rw [app_nil, show lenU P2 - 1 = lenU (st (mkP y nil P2 B2)) - 1 by simp only [lenU_st]; omega]
      apply LT'.cons; apply LT'.pre
      apply LT'.head
      have := len_le_lv w v2
      simp only [len] at h2
      simp only [lvU, lvP_mk]; omega
  · simp only [lenU_zz, len_app] at hP h2 hA
    rw [rkP_mk]; simp only [rkP]
    apply LT'.cons
    exact LT'.head (by simp only [len_app, lenU_st]; omega) _ _

theorem rk_zz {x y : S} {A f0 ds B : F S} {p : Pn S} (hn : B ≠ nil) (hf : len f0 = 1) (vf : V w f0) (hd : len ds = w y) (vd : V w ds)
    (hl : len A + 2 + len B = w x + 1) (h : RG w x y A (zz f0) (app ds B) p) :
    LT' (rkP w κ p) (rkP w κ (mkP x A (zz (node y (app f0 ds) nil)) B)) := by
  have hy := hw y
  have h3 := len_pos_of_ne hn
  rcases h with ⟨C, E, he, hC, rfl⟩ | ⟨B1, E, he, hB, rfl⟩ | ⟨hA, f, _, rfl⟩
  · have := congrArg len he; simp only [len_app] at this; omega
  · rw [rkP_mk, rkP_mk]
    apply LT'.cons; apply LT'.cons; apply LT'.pre
    apply LT'.head
    have := len_le_lv w vf
    have := len_le_lv w vd
    simp only [lvU, lv, lv_app]; omega
  · omega

theorem rk_first {x y : S} {A D f g B : F S} {p : Pn S} (hD : 1 ≤ len D) (hl : len A + 2 + len B = w x + 1)
    (h : RG w x y (app A D) (zz g) B p) : LT' (rkP w κ p) (rkP w κ (mkP x A (zz f) B)) := by
  rcases h with ⟨C, E, he, hC, rfl⟩ | ⟨B1, E, he, hB, rfl⟩ | ⟨hA, f, _, rfl⟩
  · rw [rkP_mk]; simp only [rkP]
    apply LT'.cons
    exact LT'.head (by simp only [lenU]; omega) _ _
  · rw [rkP_mk, rkP_mk]
    apply LT'.cons
    exact LT'.head (by simp only [len_app, lenU] at hB ⊢; omega) _ _
  · rw [rkP_mk]; simp only [rkP]
    apply LT'.cons
    exact LT'.head (by simp only [len_app, lenU] at hA ⊢; omega) _ _
end ranks

section improve
variable {I : Type} {w κ : S → ℕ} {idx : S → I} {sh : S → S} {pref : S → Prop} {h : Arc S → Prop}

/-- there is an improving move that keeps the face `h` -/
def Imp (w κ : S → ℕ) (idx : S → I) (sh : S → S) (h : Arc S → Prop) (o : ℕ) (K : Finset S) (p : Pn S) : Prop :=
  ∃ p', VP w p' ∧ ((tlP p').map idx).Perm ((tlP p).map idx) ∧
    (∃ d ∈ DP sh o K p, ¬ h d ∧ ∀ c ∈ DP sh o K p, c ≠ d → c ∈ DP sh o K p') ∧ LT' (rkP w κ p') (rkP w κ p)

theorem fin (hw : ∀ s, 1 ≤ w s) {o : ℕ} {K : Finset S} {p : Pn S} {x y : S} {A : F S} {P : Pu S} {B : F S} {d : Arc S}
    (vA : V w A) (vP : VU w P) (vB : V w B) (hl : len A + lenU P + len B = w x + w y + 1)
    (hp : ((x :: y :: (tl A ++ (tl B ++ tlU P))).map idx).Perm ((tlP p).map idx)) (hd : d ∈ DP sh o K p) (hh : ¬ h d)
    (hs : ∀ c ∈ DP sh o K p, c ≠ d → c ∈ SD sh o (insert x (insert y (K ∪ (con A ∪ con B)))) A P B)
    (hr : ∀ p', RG w x y A P B p' → LT' (rkP w κ p') (rkP w κ p)) : Imp w κ idx sh h o K p := by
  obtain ⟨p', h1, h2, h3, h4⟩ := regroup hw sh vA vP vB hl o K
  exact ⟨p', h2, (h3.map idx).trans hp, ⟨d, hd, hh, fun c hc hn => h4 (hs c hc hn)⟩, hr p' h1⟩

/-- the same with the two tiles exchanged: used when the base tile gets a smaller symbol -/
theorem fin' (hw : ∀ s, 1 ≤ w s) {o : ℕ} {K : Finset S} {p : Pn S} {x y : S} {A : F S} {P : Pu S} {B : F S} {d : Arc S}
    (vA : V w A) (vP : VU w P) (vB : V w B) (hl : len A + lenU P + len B = w x + w y + 1)
    (hp : ((x :: y :: (tl A ++ (tl B ++ tlU P))).map idx).Perm ((tlP p).map idx)) (hd : d ∈ DP sh o K p) (hh : ¬ h d)
    (hs : ∀ c ∈ DP sh o K p, c ≠ d → c ∈ SD sh o (insert x (insert y (K ∪ (con A ∪ con B)))) A P B)
    (hr : κ y < κ (root p)) : Imp w κ idx sh h o K p := by
  refine fin (x := y) (y := x) hw vA vP vB (by omega) ?_ hd hh ?_ ?_
  · refine List.Perm.trans ?_ hp
    simp only [List.map_cons]; exact List.Perm.swap _ _ _
  · intro c hc hn; rw [Finset.insert_comm]; exact hs c hc hn
  · intro p' hp'; exact rk_head (by rw [root_RG hp']; exact hr)

variable (hw : ∀ s, 1 ≤ w s) (hκ : Function.Injective κ)
include hw hκ

theorem imp_A {o : ℕ} {K : Finset S} {x : S} {A : F S} {P : Pu S} {B : F S} (hv : VP w (mkP x A P B)) (hn : (tlP (mkP x A P B)).Nodup)
    (hb : ¬ good (fun c => h (cA c)) κ False 0 o A) : Imp w κ idx sh h o K (mkP x A P B) := by
  have hv' := hv
  rw [VP_mk] at hv
  obtain ⟨hl, vA, vB, vP⟩ := hv
  have nA : (tl A).Nodup := by
    rw [tlP_mk] at hn; simp only [List.nodup_cons, List.nodup_append] at hn; exact hn.2.1
  rcases improve_slot hw hκ vA nA hb with ⟨A0, y, j, A2, rfl, h1, _⟩ | ⟨A', h1, h2, h3, h4, h5, ⟨d, h6, h7, h8⟩, h9⟩
  · have vA' := vA
    simp only [V_app, V] at vA
    refine fin (x := x) (y := y) (A := app A0 (app j A2)) (P := P) (B := B) (d := cA (o + lv A0, o + lv A0 + lv j, insert y (con j))) hw
      (by simp only [V_app]; tauto) vP vB (by simp only [len_app, len] at hl ⊢; omega) ?_ ?_ h1 ?_ ?_
    · apply List.Perm.map
      simp only [tlP_mk, tl_app, tl]
      rw [List.perm_iff_count]; intro a
      simp only [List.count_append, List.count_cons]; omega
    · rw [DP_mk, mem_SD]; exact .inl ⟨_, mem_top _ _ _ _ _, rfl⟩
    · intro c hc hne
      rw [DP_mk, mem_SD] at hc
      have hK : insert x (insert y (K ∪ (con (app A0 (app j A2)) ∪ con B))) = insert x (K ∪ (con (app A0 (node y j A2)) ∪ con B)) := by
        ext s; simp only [con_app, con_node, Finset.mem_insert, Finset.mem_union, or_assoc, or_left_comm, or_comm]
      have hL : lv (app A0 (app j A2)) = lv (app A0 (node y j A2)) := by simp [lv_app, lv]
      rw [hK, mem_SD, hL]
      rcases hc with ⟨a, ha, rfl⟩ | hc
      · exact .inl ⟨a, ar_open ha (by rintro rfl; exact hne rfl), rfl⟩
      · exact .inr hc
    · intro p' hp'; exact rk_A hw vA.2.2.1 vA.2.1 hl hp'
  · refine ⟨mkP x A' P B, by rw [VP_mk]; exact ⟨by omega, h1, vB, vP⟩, ?_, ⟨cA d, by rw [DP_mk, mem_SD]; exact .inl ⟨d, h6, rfl⟩, h7, ?_⟩, ?_⟩
    · apply List.Perm.map
      rw [tlP_mk, tlP_mk]; exact (h5.append_right _).cons _
    · intro c hc hne
      have hc' : con A' = con A := perm_con h5
      rw [DP_mk, mem_SD] at hc ⊢
      rw [hc', h4]
      rcases hc with ⟨a, ha, rfl⟩ | hc
      · exact .inl ⟨a, h8 a ha (by rintro rfl; exact hne rfl), rfl⟩
      · exact .inr hc
    · rw [rkP_mk, rkP_mk, h2, h3]
      apply LT'.cons; apply LT'.cons; apply LT'.pre; apply LT'.cons; apply LT'.pre
      exact h9.app _ _

theorem imp_B {o : ℕ} {K : Finset S} {x : S} {A : F S} {P : Pu S} {B : F S} (hv : VP w (mkP x A P B)) (hn : (tlP (mkP x A P B)).Nodup)
    (hb : ¬ good (fun c => h (cB sh c)) κ True (κ x) (o + lv A + lvU P) B) : Imp w κ idx sh h o K (mkP x A P B) := by
  have hv' := hv
  rw [VP_mk] at hv
  obtain ⟨hl, vA, vB, vP⟩ := hv
  have nB : (tl B).Nodup := by
    rw [tlP_mk] at hn; simp only [List.nodup_cons, List.nodup_append] at hn; exact hn.2.2.1.1
  have nx : x ∉ tl B := by
    rw [tlP_mk] at hn; simp only [List.nodup_cons, List.mem_append, not_or] at hn; exact hn.1.2.1
  rcases improve_slot hw hκ vB nB hb with ⟨B0, y, j, B2, rfl, h1, hL⟩ | ⟨B', h1, h2, h3, h4, h5, ⟨d, h6, h7, h8⟩, h9⟩
  · have vB' := vB
    simp only [V_app, V] at vB
    have q1 : V w (app B0 (app j B2)) := by simp only [V_app]; tauto
    have q2 : len A + lenU P + len (app B0 (app j B2)) = w x + w y + 1 := by simp only [len_app, len] at hl ⊢; omega
    have q3 : ((x :: y :: (tl A ++ (tl (app B0 (app j B2)) ++ tlU P))).map idx).Perm ((tlP (mkP x A P (app B0 (node y j B2)))).map idx) := by
      apply List.Perm.map
      simp only [tlP_mk, tl_app, tl]
      rw [List.perm_iff_count]; intro a
      simp only [List.count_append, List.count_cons]; omega
    have q4 : cB sh (o + lv A + lvU P + lv B0, o + lv A + lvU P + lv B0 + lv j, insert y (con j)) ∈ DP sh o K (mkP x A P (app B0 (node y j B2))) := by
      rw [DP_mk, mem_SD]; exact .inr (.inl ⟨_, mem_top _ _ _ _ _, rfl⟩)
    have q5 : ∀ c ∈ DP sh o K (mkP x A P (app B0 (node y j B2))), c ≠ cB sh (o + lv A + lvU P + lv B0, o + lv A + lvU P + lv B0 + lv j, insert y (con j)) →
        c ∈ SD sh o (insert x (insert y (K ∪ (con A ∪ con (app B0 (app j B2)))))) A P (app B0 (app j B2)) := by
      intro c hc hne
      rw [DP_mk, mem_SD] at hc
      have hK : insert x (insert y (K ∪ (con A ∪ con (app B0 (app j B2))))) = insert x (K ∪ (con A ∪ con (app B0 (node y j B2)))) := by
        ext s; simp only [con_app, con_node, Finset.mem_insert, Finset.mem_union, or_assoc, or_left_comm, or_comm]
      rw [hK, mem_SD]
      rcases hc with hc | ⟨a, ha, rfl⟩ | hc
      · exact .inl hc
      · exact .inr (.inl ⟨a, ar_open ha (by rintro rfl; exact hne rfl), rfl⟩)
      · exact .inr (.inr hc)
    by_cases h2 : B2 = nil
    · subst h2
      have hne : κ y ≠ κ x := by
        intro e; have := hκ e; subst this; simp [tl_app, tl] at nx
      have : ¬ κ x < κ y := fun hh => hL ⟨trivial, rfl, hh⟩
      exact fin' hw vA vP q1 q2 q3 q4 h1 q5 (by rw [root_mk]; omega)
    · exact fin hw vA vP q1 q2 q3 q4 h1 q5 (fun p' hp' => rk_B hw vB.2.2.1 vB.2.1 h2 hl hp')
  · refine ⟨mkP x A P B', by rw [VP_mk]; exact ⟨by omega, vA, h1, vP⟩, ?_, ⟨cB sh d, by rw [DP_mk, mem_SD]; exact .inr (.inl ⟨d, h6, rfl⟩), h7, ?_⟩, ?_⟩
    · apply List.Perm.map
      rw [tlP_mk, tlP_mk]; exact ((h5.append_right _).append_left _).cons _
    · intro c hc hne
      have hc' : con B' = con B := perm_con h5
      rw [DP_mk, mem_SD] at hc ⊢
      rw [hc']
      rcases hc with hc | ⟨a, ha, rfl⟩ | hc
      · exact .inl hc
      · exact .inr (.inl ⟨a, h8 a ha (by rintro rfl; exact hne rfl), rfl⟩)
      · exact .inr (.inr hc)
    · rw [rkP_mk, rkP_mk, h3]
      apply LT'.cons; apply LT'.cons; apply LT'.pre; apply LT'.cons; apply LT'.pre; apply LT'.pre
      exact h9.app _ _

omit hκ in
theorem imp_st {o : ℕ} {K : Finset S} {x : S} {A : F S} {r : Pn S} {B : F S} (hκ : Function.Injective κ) (hv : VP w (mkP x A (st r) B))
    (hn : (tlP (mkP x A (st r) B)).Nodup)
    (h1 : ¬ h (Arc.over (o + lv A) (o + lv A + lvP r) (insert x (K ∪ (con A ∪ con B))))) (h2 : ¬ (B = nil ∧ κ x < κ (root r))) :
    Imp w κ idx sh h o K (mkP x A (st r) B) := by
  have hv' := hv
  rw [VP_mk] at hv
  obtain ⟨hl, vA, vB, vP⟩ := hv
  obtain ⟨y, A2, P2, B2, rfl⟩ := ex_mk r
  simp only [VU] at vP
  rw [VP_mk] at vP
  obtain ⟨l2, vA2, vB2, vP2⟩ := vP
  rw [lenU_st] at hl
  have nx : y ≠ x := by
    rintro rfl
    rw [tlP_mk, tlU, tlP_mk] at hn; simp at hn
  have q1 : V w (app A A2) := by rw [V_app]; exact ⟨vA, vA2⟩
  have q1' : V w (app B2 B) := by rw [V_app]; exact ⟨vB2, vB⟩
  have q2 : len (app A A2) + lenU P2 + len (app B2 B) = w x + w y + 1 := by simp only [len_app]; omega
  have q3 : ((x :: y :: (tl (app A A2) ++ (tl (app B2 B) ++ tlU P2))).map idx).Perm ((tlP (mkP x A (st (mkP y A2 P2 B2)) B)).map idx) := by
    apply List.Perm.map
    simp only [tlP_mk, tl_app, tlU]
    rw [List.perm_iff_count]; intro a
    simp only [List.count_append, List.count_cons]; omega
  have q4 : Arc.over (o + lv A) (o + lv A + lvP (mkP y A2 P2 B2)) (insert x (K ∪ (con A ∪ con B))) ∈ DP sh o K (mkP x A (st (mkP y A2 P2 B2)) B) := by
    rw [DP_mk, mem_SD]; refine .inr (.inr ?_); simp only [DU]; exact Finset.mem_insert_self _ _
  have q5 : ∀ c ∈ DP sh o K (mkP x A (st (mkP y A2 P2 B2)) B), c ≠ Arc.over (o + lv A) (o + lv A + lvP (mkP y A2 P2 B2)) (insert x (K ∪ (con A ∪ con B))) →
      c ∈ SD sh o (insert x (insert y (K ∪ (con (app A A2) ∪ con (app B2 B))))) (app A A2) P2 (app B2 B) := by
    intro c hc hne
    have hK : insert x (insert y (K ∪ (con (app A A2) ∪ con (app B2 B)))) = insert y (insert x (K ∪ (con A ∪ con B)) ∪ (con A2 ∪ con B2)) := by
      ext s; simp only [con_app, Finset.mem_insert, Finset.mem_union, or_assoc, or_left_comm, or_comm]
    rw [DP_mk, mem_SD] at hc
    rw [hK, mem_SD]
    simp only [lvU, lvP_mk] at hc
    rcases hc with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | hc
    · exact .inl ⟨a, by rw [ar_app]; exact Finset.mem_union_left _ ha, rfl⟩
    · refine .inr (.inl ⟨a, ?_, rfl⟩)
      rw [ar_app]; refine Finset.mem_union_right _ ?_
      rw [lv_app, show o + (lv A + lv A2) + lvU P2 + lv B2 = o + lv A + (lv A2 + lvU P2 + lv B2) by omega]; exact ha
    · simp only [DU, Finset.mem_insert] at hc
      rcases hc with hc | hc
      · exact absurd hc hne
      · rw [DP_mk, mem_SD] at hc
        rw [ar_app, lv_app, ← add_assoc]
        rcases hc with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | hc
        · exact .inl ⟨a, Finset.mem_union_right _ ha, rfl⟩
        · refine .inr (.inl ⟨a, ?_, rfl⟩)
          rw [ar_app]; exact Finset.mem_union_left _ ha
        · exact .inr (.inr hc)
  by_cases hB : B = nil
  · have hne : κ y ≠ κ x := fun e => nx (hκ e)
    have : ¬ κ x < κ y := fun hh => h2 ⟨hB, by rw [root_mk]; exact hh⟩
    exact fin' hw q1 vP2 q1' q2 q3 q4 h1 q5 (by rw [root_mk]; omega)
  · exact fin hw q1 vP2 q1' q2 q3 q4 h1 q5 (fun p' hp' => rk_st hw hB l2 vB2 (by omega) hp')

omit hκ in
theorem imp_zz {o : ℕ} {K : Finset S} {x y : S} {A : F S} {j : F S} {B : F S} (hκ : Function.Injective κ) (hv : VP w (mkP x A (zz (node y j nil)) B))
    (hn : (tlP (mkP x A (zz (node y j nil)) B)).Nodup)
    (h1 : ¬ h (cF sh (o + lv A) (insert x (K ∪ (con A ∪ con B)) ∪ con (node y j nil)) (o + lv A, o + lv A + lv j, insert y (con j))))
    (h2 : ¬ (B = nil ∧ κ x < κ y)) :
    Imp w κ idx sh h o K (mkP x A (zz (node y j nil)) B) := by
  have hv' := hv
  rw [VP_mk] at hv
  obtain ⟨hl, vA, vB, vP⟩ := hv
  simp only [VU, V] at vP
  obtain ⟨-, vy, vj, -⟩ := vP
  rw [lenU_zz] at hl
  have hy := hw y
  obtain ⟨f0, ds, rfl, hf0⟩ := split 1 j (by omega)
  rw [V_app] at vj
  obtain ⟨vf, vd⟩ := vj
  rw [len_app] at vy
  have hlf : 1 ≤ lv f0 := by have := len_le_lv w vf; omega
  have nx : y ≠ x := by
    rintro rfl
    rw [tlP_mk, tlU, tl] at hn; simp at hn
  have q1' : V w (app ds B) := by rw [V_app]; exact ⟨vd, vB⟩
  have q0 : VU w (zz f0) := ⟨hf0, vf⟩
  have q2 : len A + lenU (zz f0) + len (app ds B) = w x + w y + 1 := by simp only [len_app, lenU_zz]; omega
  have q3 : ((x :: y :: (tl A ++ (tl (app ds B) ++ tlU (zz f0)))).map idx).Perm ((tlP (mkP x A (zz (node y (app f0 ds) nil)) B)).map idx) := by
    apply List.Perm.map
    simp only [tlP_mk, tl_app, tlU, tl]
    rw [List.perm_iff_count]; intro a
    simp only [List.count_append, List.count_cons, List.count_nil]; omega
  have q4 : cF sh (o + lv A) (insert x (K ∪ (con A ∪ con B)) ∪ con (node y (app f0 ds) nil)) (o + lv A, o + lv A + lv (app f0 ds), insert y (con (app f0 ds))) ∈
      DP sh o K (mkP x A (zz (node y (app f0 ds) nil)) B) := by
    rw [DP_mk, mem_SD]; refine .inr (.inr ?_); simp only [DU]
    refine Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ?_); simp [ar]
  have q5 : ∀ c ∈ DP sh o K (mkP x A (zz (node y (app f0 ds) nil)) B), c ≠ cF sh (o + lv A) (insert x (K ∪ (con A ∪ con B)) ∪ con (node y (app f0 ds) nil)) (o + lv A, o + lv A + lv (app f0 ds), insert y (con (app f0 ds))) →
      c ∈ SD sh o (insert x (insert y (K ∪ (con A ∪ con (app ds B))))) A (zz f0) (app ds B) := by
    intro c hc hne
    have hK : insert x (insert y (K ∪ (con A ∪ con (app ds B)))) ∪ con f0 = insert x (K ∪ (con A ∪ con B)) ∪ con (node y (app f0 ds) nil) := by
      ext s; simp only [con_app, con_node, con_nil, Finset.mem_insert, Finset.mem_union, Finset.notMem_empty, or_false, false_or, or_assoc, or_left_comm, or_comm]
    rw [DP_mk, mem_SD] at hc
    rw [mem_SD]
    simp only [lvU, lv, lv_app] at hc ⊢
    rcases hc with hc | ⟨a, ha, rfl⟩ | hc
    · exact .inl hc
    · refine .inr (.inl ⟨a, ?_, rfl⟩)
      rw [ar_app]; refine Finset.mem_union_right _ ?_
      rw [show o + lv A + (lv f0 - 1) + lv ds = o + lv A + (lv f0 + lv ds + 0 - 1) by omega]; exact ha
    · simp only [DU, Finset.mem_insert, Finset.mem_image] at hc ⊢
      rw [hK]
      rcases hc with hc | ⟨a, ha, rfl⟩
      · exact .inr (.inr (.inl hc))
      · simp only [ar, Finset.mem_insert, Finset.mem_union, Finset.notMem_empty, or_false] at ha
        rcases ha with rfl | ha
        · exact absurd rfl hne
        · rw [ar_app, Finset.mem_union] at ha
          rcases ha with ha | ha
          · exact .inr (.inr (.inr ⟨a, ha, rfl⟩))
          · right; left
            have e9 : ar (o + lv A + lv f0) ds = (ar (o + lv A + (lv f0 - 1)) ds).image (fun c => (c.1 + 1, c.2.1 + 1, c.2.2)) := by
              rw [show o + lv A + lv f0 = (o + lv A + (lv f0 - 1)) + 1 by omega, ar_succ]
            have h9 := (ar_bd hw vd ha).1
            rw [e9] at ha
            obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
            refine ⟨b, by rw [ar_app]; exact Finset.mem_union_left _ hb, ?_⟩
            simp only [cF, cB]
            split_ifs with hh
            · simp only at h9; omega
            · simp
  by_cases hB : B = nil
  · have hne : κ y ≠ κ x := fun e => nx (hκ e)
    have : ¬ κ x < κ y := fun hh => h2 ⟨hB, hh⟩
    exact fin' hw vA q0 q1' q2 q3 q4 h1 q5 (by rw [root_mk]; omega)
  · exact fin hw vA q0 q1' q2 q3 q4 h1 q5 (fun p' hp' => rk_zz hw hB hf0 vf (by omega) vd (by omega) hp')

omit [DecidableEq S] hw hκ in
theorem tl_mp (g : S → S) (k : F S) : tl (mp g k) = (tl k).map g := by
  induction k <;> simp_all [mp, tl]
omit [DecidableEq S] hw hκ in
theorem len_mp (g : S → S) (k : F S) : len (mp g k) = len k := by
  induction k <;> simp_all [mp, len]
omit [DecidableEq S] hw hκ in
theorem lv_mp (g : S → S) (k : F S) : lv (mp g k) = lv k := by
  induction k <;> simp_all [mp, lv]
omit hw hκ in
theorem con_mp (g : S → S) (k : F S) : con (mp g k) = (con k).image g := by
  ext s; simp [con, tl_mp]
omit [DecidableEq S] hw hκ in
theorem V_mp {g : S → S} (hg : ∀ s, w (g s) = w s) {k : F S} (hk : V w k) : V w (mp g k) := by
  induction k with
  | nil => trivial
  | leaf r ih => exact ih hk
  | node y j r ihj ihr => exact ⟨by rw [len_mp, hg]; exact hk.1, ihj hk.2.1, ihr hk.2.2⟩
omit hw hκ in
theorem ar_mp (g : S → S) (o : ℕ) (k : F S) : ar o (mp g k) = (ar o k).image (fun c => (c.1, c.2.1, c.2.2.image g)) := by
  induction k generalizing o with
  | nil => simp [mp, ar]
  | leaf r ih => simp [mp, ar, ih]
  | node y j r ihj ihr =>
    simp only [mp, ar, Finset.image_insert, Finset.image_union, ihj, ihr, lv_mp, con_mp]

omit hκ in
/-- the tile at the earlier ray of the far part -/
theorem split_left (f : F S) (hv : V w f) (hf : ∃ y j r, f = node y j r) : ∃ t ds g, V w ds ∧ len ds = w t ∧ V w g ∧ len g = len f ∧
    lv f = lv ds + lv g ∧ 1 ≤ lv g ∧ (tl f).Perm (t :: (tl ds ++ tl g)) ∧ ∀ o, ∀ c ∈ ar o f,
      c = (o, o + 1 + lv ds, insert t (con ds)) ∨ c ∈ ar (o + 1) ds ∨
      (∃ C', (o + lv ds, c.2.1, C') ∈ ar (o + lv ds) g ∧ c.1 = o ∧ c.2.2 = insert t (con ds ∪ C')) ∨
      (o + lv ds < c.1 ∧ c ∈ ar (o + lv ds) g) := by
  induction f with
  | nil => obtain ⟨_, _, _, h⟩ := hf; cases h
  | leaf r _ => obtain ⟨_, _, _, h⟩ := hf; cases h
  | node y j r ihj _ =>
    obtain ⟨h1, h2, h3⟩ := hv
    cases j with
    | nil => simp [len] at h1
    | leaf i =>
      refine ⟨y, i, leaf r, h2, by simpa [len] using h1, h3, by simp [len], by simp [lv]; omega, by simp [lv], by simp [tl], ?_⟩
      intro o c hc
      simp only [ar, lv, Finset.mem_insert, Finset.mem_union] at hc
      rcases hc with rfl | hc | hc
      · left; rw [show o + (lv i + 1) = o + 1 + lv i by omega, con_leaf]
      · exact .inr (.inl hc)
      · refine .inr (.inr (.inr ⟨?_, ?_⟩))
        · have := (ar_bd hw h3 hc).1; omega
        · simp only [ar]; rw [show o + lv i + 1 = o + (lv i + 1) by omega]; exact hc
    | node z i r' =>
      obtain ⟨t, ds, g, e1, e2, e3, e4, e5, e6, e7, e8⟩ := ihj h2 ⟨z, i, r', rfl⟩
      have hcon : con (node z i r') = insert t (con ds ∪ con g) := by
        have := perm_con e7; simpa [con] using this
      refine ⟨t, ds, node y g r, e1, e2, ⟨by omega, e3, h3⟩, by simp [len], by simp only [lv] at e5 ⊢; omega, by simp only [lv]; omega, ?_, ?_⟩
      · rw [List.perm_iff_count] at e7 ⊢; intro a
        have := e7 a
        rw [show tl (node y (node z i r') r) = y :: (tl (node z i r') ++ tl r) from rfl, show tl (node y g r) = y :: (tl g ++ tl r) from rfl]
        simp only [List.count_append, List.count_cons] at this ⊢; omega
      · intro o c hc
        rw [ar] at hc
        simp only [Finset.mem_insert, Finset.mem_union] at hc
        rcases hc with rfl | hc | hc
        · refine .inr (.inr (.inl ⟨insert y (con g), ?_, rfl, ?_⟩))
          · simp only [ar, Finset.mem_insert, Prod.mk.injEq, true_and, and_true]; left; omega
          · simp only [hcon]
            ext s; simp only [Finset.mem_insert, Finset.mem_union, or_left_comm]
        · rcases e8 o c hc with h | h | ⟨C', h4, h5, h6⟩ | ⟨h4, h5⟩
          · exact .inl h
          · exact .inr (.inl h)
          · refine .inr (.inr (.inl ⟨C', ?_, h5, h6⟩)); simp only [ar, Finset.mem_insert, Finset.mem_union]; exact .inr (.inl h4)
          · refine .inr (.inr (.inr ⟨h4, ?_⟩)); simp only [ar, Finset.mem_insert, Finset.mem_union]; exact .inr (.inl h5)
        · refine .inr (.inr (.inr ⟨?_, ?_⟩))
          · have := (ar_bd hw h3 hc).1; omega
          · simp only [ar, Finset.mem_insert, Finset.mem_union]; right; right
            rw [show o + lv ds + lv g = o + lv (node z i r') by omega]; exact hc

omit hw hκ in
theorem tw_eq {x t : S} {K : Finset S} {A B ds f g : F S} {C' : Finset S} (hf : con f = insert t (con ds ∪ con g)) (hC : C' ⊆ con g)
    (d1 : ∀ s ∈ insert x (K ∪ (con A ∪ con B)) ∪ con g, s ∉ insert t (con ds)) (d2 : ∀ s ∈ insert t (con ds), sh s ∉ con g) :
    (insert x (K ∪ (con A ∪ con B)) ∪ con f).image (tw sh (insert t (con ds ∪ C'))) =
      (insert x (insert (sh t) (K ∪ (con (app A (mp sh ds)) ∪ con B))) ∪ con g).image (tw sh C') := by
  have aux : ∀ s ∈ insert x (K ∪ (con A ∪ con B)) ∪ con g, tw sh (insert t (con ds ∪ C')) s = tw sh C' s := by
    intro s hs
    have h1 := d1 s hs
    simp only [Finset.mem_insert, not_or] at h1
    have : s ∈ insert t (con ds ∪ C') ↔ s ∈ C' := by simp only [Finset.mem_insert, Finset.mem_union]; tauto
    simp only [tw, this]
  have aux2 : ∀ s ∈ insert t (con ds), tw sh (insert t (con ds ∪ C')) s = tw sh C' (sh s) := by
    intro s hs
    have h1 : s ∈ insert t (con ds ∪ C') := by simp only [Finset.mem_insert, Finset.mem_union] at hs ⊢; tauto
    have h2 : sh s ∉ C' := fun hh => d2 s hs (hC hh)
    rw [tw, tw, ite_eq_left h1, ite_eq_right h2]
  ext u
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    by_cases h1 : s ∈ insert t (con ds)
    · refine ⟨sh s, ?_, (aux2 s h1).symm⟩
      have : sh s = sh t ∨ sh s ∈ con (mp sh ds) := by
        rcases Finset.mem_insert.1 h1 with rfl | h1
        · exact .inl rfl
        · exact .inr (by rw [con_mp]; exact Finset.mem_image_of_mem _ h1)
      simp only [con_app, Finset.mem_insert, Finset.mem_union]; tauto
    · have h2 : s ∈ insert x (K ∪ (con A ∪ con B)) ∪ con g := by
        rw [hf] at hs; simp only [Finset.mem_insert, Finset.mem_union] at hs h1 ⊢; tauto
      refine ⟨s, ?_, (aux s h2).symm⟩
      simp only [con_app, Finset.mem_insert, Finset.mem_union] at h2 ⊢; tauto
  · rintro ⟨s, hs, rfl⟩
    have h1 : s ∈ insert x (K ∪ (con A ∪ con B)) ∪ con g ∨ s = sh t ∨ s ∈ con (mp sh ds) := by
      simp only [con_app, Finset.mem_insert, Finset.mem_union] at hs ⊢; tauto
    rcases h1 with h1 | h1
    · refine ⟨s, ?_, aux s h1⟩
      rw [hf]; simp only [Finset.mem_insert, Finset.mem_union] at h1 ⊢; tauto
    · obtain ⟨s', h2, rfl⟩ : ∃ s' ∈ insert t (con ds), s = sh s' := by
        rcases h1 with rfl | h1
        · exact ⟨t, Finset.mem_insert_self _ _, rfl⟩
        · rw [con_mp, Finset.mem_image] at h1; obtain ⟨s', h2, rfl⟩ := h1; exact ⟨s', Finset.mem_insert_of_mem h2, rfl⟩
      refine ⟨s', ?_, aux2 s' h2⟩
      rw [hf]; simp only [Finset.mem_insert, Finset.mem_union] at h2 ⊢; tauto

omit hκ in
theorem imp_first {o : ℕ} {K : Finset S} {x : S} {A f B : F S} (hidx : ∀ s, idx (sh s) = idx s) (hwi : ∀ s s', idx s = idx s' → w s = w s')
    (hv : VP w (mkP x A (zz f) B)) (hn : ((tlP (mkP x A (zz f) B)).map idx).Nodup) (hK : ∀ s ∈ K, ∀ t ∈ tlP (mkP x A (zz f) B), idx s ≠ idx t)
    (hf : ∃ y j r, f = node y j r) (h1 : ¬ h (Arc.ray (o + lv A) (insert x (K ∪ (con A ∪ con B)) ∪ con f))) :
    Imp w κ idx sh h o K (mkP x A (zz f) B) := by
  have hv' := hv
  rw [VP_mk] at hv
  obtain ⟨hl, vA, vB, hf1, vf⟩ := hv
  rw [lenU_zz] at hl
  obtain ⟨t, ds, g, e1, e2, e3, e4, e5, e6, e7, e8⟩ := split_left hw f vf hf
  have hwt : w (sh t) = w t := hwi _ _ (hidx t)
  have ht := hw t
  have hcon : con f = insert t (con ds ∪ con g) := by
    have := perm_con e7; simpa [con] using this
  -- the indices of the tiles are different
  have hn' : ((x :: (tl A ++ (tl B ++ (t :: (tl ds ++ tl g))))).map idx).Nodup := by
    refine (List.Perm.nodup_iff ?_).1 hn
    apply List.Perm.map
    rw [tlP_mk, tlU]
    exact ((e7.append_left _).append_left _).cons _
  have hK' : ∀ s ∈ K, ∀ u ∈ insert t (con ds), idx s ≠ idx u := by
    intro s hs u hu
    apply hK s hs
    rw [tlP_mk, tlU]
    have : u ∈ tl f := by
      rw [← mem_con, hcon]; simp only [Finset.mem_insert, Finset.mem_union] at hu ⊢; tauto
    simp [this]
  have dis : ∀ s ∈ insert x (K ∪ (con A ∪ con B)) ∪ con g, ∀ u ∈ insert t (con ds), idx s ≠ idx u := by
    intro s hs u hu
    by_cases hsK : s ∈ K
    · exact hK' s hsK u hu
    · simp only [Finset.mem_insert, Finset.mem_union, mem_con] at hs hu
      simp only [List.map_cons, List.map_append, List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons, List.mem_map, not_or, not_exists, not_and] at hn'
      obtain ⟨⟨a1, a2, a3, a4, a5⟩, b1, ⟨b2, ⟨⟨b3, b4⟩, b5, b6, b7⟩, b8⟩, b9⟩ := hn'
      have hu' : idx u = idx t ∨ ∃ v ∈ tl ds, idx v = idx u := by
        rcases hu with rfl | hu
        · exact .inl rfl
        · exact .inr ⟨u, hu, rfl⟩
      have hs' : s = x ∨ s ∈ tl A ∨ s ∈ tl B ∨ s ∈ tl g := by tauto
      rcases hs' with rfl | hs' | hs' | hs'
      · rcases hu' with hu' | ⟨v, hv, hu'⟩
        · rw [hu']; exact a3
        · rw [← hu']; exact fun e => a4 v hv e.symm
      · rcases hu' with hu' | ⟨v, hv, hu'⟩
        · rw [hu']; exact b9 _ ⟨s, hs', rfl⟩ _ (.inr (.inl rfl))
        · rw [← hu']; exact b9 _ ⟨s, hs', rfl⟩ _ (.inr (.inr (.inl ⟨v, hv, rfl⟩)))
      · rcases hu' with hu' | ⟨v, hv, hu'⟩
        · rw [hu']; exact b8 _ ⟨s, hs', rfl⟩ _ (.inl rfl)
        · rw [← hu']; exact b8 _ ⟨s, hs', rfl⟩ _ (.inr (.inl ⟨v, hv, rfl⟩))
      · rcases hu' with hu' | ⟨v, hv, hu'⟩
        · rw [hu']; exact b4 s hs'
        · rw [← hu']; exact fun e => b7 _ ⟨v, hv, rfl⟩ _ ⟨s, hs', rfl⟩ e.symm
  have d1 : ∀ s ∈ insert x (K ∪ (con A ∪ con B)) ∪ con g, s ∉ insert t (con ds) := fun s hs hu => dis s hs s hu rfl
  have d2 : ∀ s ∈ insert t (con ds), sh s ∉ con g := fun s hs hu => dis (sh s) (Finset.mem_union_right _ hu) s hs (hidx s)
  have hT : ∀ C' ⊆ con g, _ := fun C' hC => tw_eq (sh := sh) (x := x) (K := K) (A := A) (B := B) (ds := ds) (g := g) (t := t) hcon hC d1 d2
  have hT0 := hT ∅ (Finset.empty_subset _)
  have tw0 : ∀ U : Finset S, U.image (tw sh ∅) = U := by
    intro U; ext s; simp [tw]
  rw [tw0, Finset.union_empty] at hT0
  have q1 : V w (app A (mp sh ds)) := by rw [V_app]; exact ⟨vA, V_mp (fun s => hwi _ _ (hidx s)) e1⟩
  refine fin (x := x) (y := sh t) (A := app A (mp sh ds)) (P := zz g) (B := B)
    (d := Arc.ray (o + lv A) (insert x (K ∪ (con A ∪ con B)) ∪ con f)) hw q1 ⟨by omega, e3⟩ vB
    (by simp only [len_app, len_mp, lenU_zz, hwt]; omega) ?_ ?_ h1 ?_ ?_
  · rw [tlP_mk]
    simp only [tlU, tl_app, tl_mp, List.map_cons, List.map_append, List.map_map, hidx]
    have e7' := e7.map idx
    have hc : (idx ∘ sh) = idx := funext hidx
    rw [hc]
    classical
    rw [List.perm_iff_count] at e7' ⊢; intro a
    have := e7' a
    simp only [List.map_cons, List.map_append, List.count_append, List.count_cons] at this ⊢; omega
  · rw [DP_mk, mem_SD]; refine .inr (.inr ?_); simp only [DU]; exact Finset.mem_insert_self _ _
  · intro c hc hne
    rw [DP_mk, mem_SD] at hc
    rw [mem_SD]
    simp only [lvU, lv_app, lv_mp] at hc ⊢
    rcases hc with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | hc
    · exact .inl ⟨a, by rw [ar_app]; exact Finset.mem_union_left _ ha, rfl⟩
    · refine .inr (.inl ⟨a, ?_, rfl⟩)
      rw [show o + (lv A + lv ds) + (lv g - 1) = o + lv A + (lv f - 1) by omega]; exact ha
    · simp only [DU, Finset.mem_insert, Finset.mem_image] at hc ⊢
      rw [← add_assoc]
      rcases hc with hc | ⟨a, ha, rfl⟩
      · exact absurd hc hne
      · have hcut : ∀ a ∈ ar (o + lv A + 1) ds, ∃ b ∈ ar o (app A (mp sh ds)), cA b = Arc.cut (a.1 - 1) (a.2.1 - 1) (a.2.2.image sh) := by
          intro a ha
          rw [ar_succ, Finset.mem_image] at ha
          obtain ⟨b, hb, rfl⟩ := ha
          refine ⟨(b.1, b.2.1, b.2.2.image sh), ?_, by simp [cA]⟩
          rw [ar_app, ar_mp]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb)
        rcases e8 _ a ha with rfl | h2 | ⟨C', h2, h3, h4⟩ | ⟨h2, h3⟩
        · right; right; left
          simp only [cF, ite_true]
          rw [hT0]; congr 1; omega
        · obtain ⟨b, hb, h5⟩ := hcut a h2
          left; refine ⟨b, hb, ?_⟩
          have := (ar_bd hw e1 h2).1
          rw [h5, cF]; split_ifs with hh
          · omega
          · rfl
        · right; right; right
          refine ⟨(o + lv A + lv ds, a.2.1, C'), h2, ?_⟩
          have h6 := (ar_bd hw e3 h2).2.2.2.1
          simp only [cF, ite_true, h3, h4]
          rw [hT C' h6]
        · right; right; right
          refine ⟨a, h3, ?_⟩
          rw [cF, cF]; split_ifs with hh h7
          · omega
          · omega
          · omega
          · rfl
  · intro p' hp'; exact rk_first hw (by rw [len_mp]; omega) (by omega) hp'

omit hκ in
theorem imp_leaf {o : ℕ} {K : Finset S} {x : S} {A B : F S} (hidx : ∀ s, idx (sh s) = idx s) (hwi : ∀ s s', idx s = idx s' → w s = w s')
    (hpref : ∀ s, ¬ pref s → ∃ s0, idx s0 = idx s ∧ κ s0 < κ s)
    (hv : VP w (mkP x A (zz (leaf nil)) B)) (h2 : ¬ (B = nil ∧ pref x))
    (h1 : ¬ h (Arc.ray (o + lv A) (insert x (K ∪ (con A ∪ con B)) ∪ con (leaf nil)))) :
    Imp w κ idx sh h o K (mkP x A (zz (leaf nil)) B) := by
  have hv' := hv
  rw [VP_mk] at hv
  obtain ⟨hl, vA, vB, -, -⟩ := hv
  rw [lenU_zz] at hl
  have hd : Arc.ray (o + lv A) (insert x (K ∪ (con A ∪ con B)) ∪ con (leaf nil)) ∈ DP sh o K (mkP x A (zz (leaf nil)) B) := by
    rw [DP_mk, mem_SD]; refine .inr (.inr ?_); simp only [DU]; exact Finset.mem_insert_self _ _
  by_cases hB : B = nil
  · subst hB
    obtain ⟨x0, i1, i2⟩ := hpref x (fun hh => h2 ⟨rfl, hh⟩)
    refine ⟨mkP x0 A (zz (leaf nil)) nil, ?_, ?_, ⟨_, hd, h1, ?_⟩, rk_head (by rw [root_mk, root_mk]; exact i2)⟩
    · rw [VP_mk]; exact ⟨by rw [lenU_zz, hwi _ _ i1]; exact hl, vA, trivial, rfl, trivial⟩
    · rw [tlP_mk, tlP_mk]; simp [i1]
    · intro c hc hne
      rw [DP_mk, mem_SD] at hc ⊢
      rcases hc with hc | hc | hc
      · exact .inl hc
      · exact .inr (.inl hc)
      · simp only [DU, ar, Finset.image_empty, Finset.mem_insert, Finset.notMem_empty, or_false] at hc
        exact absurd hc hne
  · have h3 := len_pos_of_ne hB
    refine ⟨mkP x (app A (mp sh B)) (zz (leaf nil)) nil, ?_, ?_, ⟨_, hd, h1, ?_⟩, ?_⟩
    · rw [VP_mk]; exact ⟨by rw [lenU_zz, len_app, len_mp]; simp only [len]; omega,
        by rw [V_app]; exact ⟨vA, V_mp (fun s => hwi _ _ (hidx s)) vB⟩, trivial, rfl, trivial⟩
    · rw [tlP_mk, tlP_mk]
      have hc : (idx ∘ sh) = idx := funext hidx
      simp only [tlU, tl_app, tl_mp, tl, List.map_cons, List.map_append, List.map_map, hc, List.append_nil, List.map_nil, List.nil_append]
      exact List.Perm.refl _
    · intro c hc hne
      rw [DP_mk, mem_SD] at hc ⊢
      rcases hc with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | hc
      · exact .inl ⟨a, by rw [ar_app]; exact Finset.mem_union_left _ ha, rfl⟩
      · refine .inl ⟨(a.1, a.2.1, a.2.2.image sh), ?_, rfl⟩
        rw [ar_app, ar_mp]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simpa [lvU, lv] using ha))
      · simp only [DU, ar, Finset.image_empty, Finset.mem_insert, Finset.notMem_empty, or_false] at hc
        exact absurd hc hne
    · rw [rkP_mk, rkP_mk]
      apply LT'.cons
      exact LT'.head (by simp only [len_app, len_mp, lenU_zz]; omega) _ _

omit hw hκ [DecidableEq S] in
theorem lvP_eq : ∀ q : Pn S, VP w q → (∀ s, 1 ≤ w s) → lvP q + 1 = ((tlP q).map w).sum := by
  intro q hq hw; induction q with
  | up x A r B ih =>
    obtain ⟨h1, h2, h3, h4⟩ := hq
    have := ih h4; have e1 := lv_eq w h2; have e2 := lv_eq w h3
    simp only [lvP, tlP, List.map_cons, List.map_append, List.sum_cons, List.sum_append]; omega
  | two x A f B =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := hq
    have e1 := lv_eq w h3; have e2 := lv_eq w h4; have e3 := lv_eq w h5
    simp only [lvP, tlP, List.map_cons, List.map_append, List.sum_cons, List.sum_append]; omega

omit hκ [DecidableEq S] in
theorem lvP_congr (hwi : ∀ s s', idx s = idx s' → w s = w s') {p p' : Pn S} (hv : VP w p) (hv' : VP w p')
    (hp : ((tlP p).map idx).Perm ((tlP p').map idx)) : lvP p = lvP p' := by
  classical
  have hww : ∃ wi : I → ℕ, ∀ s, w s = wi (idx s) := by
    refine ⟨fun i => if hi : ∃ s, idx s = i then w hi.choose else 0, fun s => ?_⟩
    have hi : ∃ s', idx s' = idx s := ⟨s, rfl⟩
    show w s = dite _ _ _
    rw [dite_eq_left hi]; exact hwi _ _ hi.choose_spec.symm
  obtain ⟨wi, hwi'⟩ := hww
  have e1 := lvP_eq p hv hw; have e2 := lvP_eq p' hv' hw
  have e3 := (hp.map wi).sum_eq
  rw [List.map_map, List.map_map, show wi ∘ idx = w from funext fun s => (hwi' s).symm] at e3
  omega

theorem improveP (hidx : ∀ s, idx (sh s) = idx s) (hwi : ∀ s s', idx s = idx s' → w s = w s')
    (hpref : ∀ s, ¬ pref s → ∃ s0, idx s0 = idx s ∧ κ s0 < κ s) (p : Pn S) : ∀ (o : ℕ) (K : Finset S), VP w p → ((tlP p).map idx).Nodup →
    (∀ s ∈ K, ∀ t ∈ tlP p, idx s ≠ idx t) → ¬ goodP sh κ pref h o K p → Imp w κ idx sh h o K p := by
  induction p with
  | up x A r B ih =>
    intro o K hv hn hK hb
    have hn0 := List.Nodup.of_map _ hn
    by_cases b1 : good (fun c => h (cA c)) κ False 0 o A
    swap
    · exact imp_A (P := st r) hw hκ hv hn0 b1
    by_cases b2 : good (fun c => h (cB sh c)) κ True (κ x) (o + lv A + lvP r) B
    swap
    · exact imp_B (P := st r) hw hκ hv hn0 b2
    by_cases b3 : h (Arc.over (o + lv A) (o + lv A + lvP r) (insert x (K ∪ (con A ∪ con B)))) ∨ (B = nil ∧ κ x < κ (root r))
    swap
    · rw [not_or] at b3
      exact imp_st hw hκ hv hn0 b3.1 b3.2
    have b4 : ¬ goodP sh κ pref h (o + lv A) (insert x (K ∪ (con A ∪ con B))) r := fun b4 => hb ⟨b1, b2, b3, b4⟩
    obtain ⟨hl, vA, vB, vr⟩ := hv
    have hn1 := hn
    simp only [tlP, List.map_cons, List.map_append, List.nodup_cons, List.nodup_append, List.mem_append, List.mem_map, not_or, not_exists, not_and] at hn1
    obtain ⟨⟨a1, a2, a3⟩, b5, ⟨b6, b7, b8⟩, b9⟩ := hn1
    have hK' : ∀ s ∈ insert x (K ∪ (con A ∪ con B)), ∀ t ∈ tlP r, idx s ≠ idx t := by
      intro s hs t ht
      simp only [Finset.mem_insert, Finset.mem_union, mem_con] at hs
      rcases hs with rfl | hs | hs | hs
      · exact fun e => a3 t ht e.symm
      · exact hK s hs t (by simp [tlP, ht])
      · exact b9 _ ⟨s, hs, rfl⟩ _ (.inr ⟨t, ht, rfl⟩)
      · exact b8 _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    obtain ⟨r', c1, c2, ⟨d, c3, c4, c5⟩, c6⟩ := ih _ _ vr b7 hK' b4
    have hlr : lvP r' = lvP r := lvP_congr hw hwi c1 vr c2
    refine ⟨up x A r' B, ⟨hl, vA, vB, c1⟩, ?_, ⟨d, ?_, c4, ?_⟩, ?_⟩
    · simp only [tlP, List.map_cons, List.map_append]
      exact ((c2.append_left _).append_left _).cons _
    · simp only [DP, Finset.mem_union, Finset.mem_insert]; exact .inr (.inr (.inr c3))
    · intro c hc hne
      simp only [DP, Finset.mem_union, Finset.mem_insert, hlr] at hc ⊢
      rcases hc with hc | hc | hc | hc
      · exact .inl hc
      · exact .inr (.inl hc)
      · exact .inr (.inr (.inl hc))
      · exact .inr (.inr (.inr (c5 c hc hne)))
    · simp only [rkP, hlr]
      apply LT'.cons; apply LT'.cons; apply LT'.pre; apply LT'.cons; apply LT'.pre; apply LT'.pre; apply LT'.pre
      exact c6
  | two x A f B =>
    intro o K hv hn hK hb
    have hn0 := List.Nodup.of_map _ hn
    by_cases b1 : good (fun c => h (cA c)) κ False 0 o A
    swap
    · exact imp_A (P := zz f) hw hκ hv hn0 b1
    by_cases b2 : good (fun c => h (cB sh c)) κ True (κ x) (o + lv A + (lv f - 1)) B
    swap
    · exact imp_B (P := zz f) hw hκ hv hn0 b2
    by_cases b3 : good (fun c => h (cF sh (o + lv A) (insert x (K ∪ (con A ∪ con B)) ∪ con f) c)) κ (B = nil) (κ x) (o + lv A) f
    · have b4 : ¬ (h (Arc.ray (o + lv A) (insert x (K ∪ (con A ∪ con B)) ∪ con f)) ∨ (f = leaf nil ∧ B = nil ∧ pref x)) :=
        fun b4 => hb ⟨b1, b2, b3, b4⟩
      rw [not_or] at b4
      cases f with
      | nil => obtain ⟨_, h2, _⟩ := hv; simp [len] at h2
      | leaf r =>
        have : r = nil := by
          obtain ⟨_, h2, _⟩ := hv; exact eq_nil_of_len (by simpa [len] using h2)
        subst this
        exact imp_leaf hw hidx hwi hpref hv (fun hh => b4.2 ⟨rfl, hh⟩) b4.1
      | node y j r => exact imp_first hw hidx hwi hv hn hK ⟨y, j, r, rfl⟩ b4.1
    · obtain ⟨hl, hf, vA, vf, vB⟩ := hv
      have nf : (tl f).Nodup := by
        simp only [tlP, List.nodup_cons, List.nodup_append] at hn0; exact hn0.2.2.1.2.1
      rcases improve_slot hw hκ vf nf b3 with ⟨B0, y, j, B2, rfl, h1, hL⟩ | ⟨f', h1, h2, h3, h4, h5, ⟨d, h6, h7, h8⟩, h9⟩
      · simp only [len_app, len] at hf
        have e1 : B0 = nil := eq_nil_of_len (by omega)
        have e2 : B2 = nil := eq_nil_of_len (by omega)
        subst e1; subst e2
        exact imp_zz hw hκ ⟨hl, hf, vA, vf, vB⟩ hn0 (by simpa [lv, app] using h1) (fun hh => hL ⟨hh.1, rfl, hh.2⟩)
      · have hc' : con f' = con f := perm_con h5
        refine ⟨two x A f' B, ⟨hl, by omega, vA, h1, vB⟩, ?_, ⟨_, ?_, h7, ?_⟩, ?_⟩
        · apply List.Perm.map
          simp only [tlP]; exact ((h5.append_left _).append_left _).cons _
        · simp only [DP, Finset.mem_union, Finset.mem_insert]
          exact .inr (.inr (.inr (Finset.mem_image_of_mem _ h6)))
        · intro c hc hne
          simp only [DP, Finset.mem_union, Finset.mem_insert, hc', h4] at hc ⊢
          rcases hc with hc | hc | hc | hc
          · exact .inl hc
          · exact .inr (.inl hc)
          · exact .inr (.inr (.inl hc))
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
            exact .inr (.inr (.inr (Finset.mem_image_of_mem _ (h8 a ha (by rintro rfl; exact hne rfl)))))
        · simp only [rkP, h4]
          apply LT'.cons; apply LT'.cons; apply LT'.pre; apply LT'.cons; apply LT'.pre; apply LT'.pre; apply LT'.pre
          exact h9
end improve

section uniqueness
variable {I : Type} {w κ : S → ℕ} {idx : S → I} {sh : S → S} {pref : S → Prop} {h : Arc S → Prop}

theorem mem_up {o : ℕ} {K : Finset S} {x : S} {A : F S} {r : Pn S} {B : F S} {c : Arc S} : c ∈ DP sh o K (up x A r B) ↔
    (∃ a ∈ ar o A, cA a = c) ∨ (∃ a ∈ ar (o + lv A + lvP r) B, cB sh a = c) ∨
      c = Arc.over (o + lv A) (o + lv A + lvP r) (insert x (K ∪ (con A ∪ con B))) ∨ c ∈ DP sh (o + lv A) (insert x (K ∪ (con A ∪ con B))) r := by
  simp only [DP, Finset.mem_union, Finset.mem_insert, Finset.mem_image]

theorem mem_two {o : ℕ} {K : Finset S} {x : S} {A f B : F S} {c : Arc S} : c ∈ DP sh o K (two x A f B) ↔
    (∃ a ∈ ar o A, cA a = c) ∨ (∃ a ∈ ar (o + lv A + (lv f - 1)) B, cB sh a = c) ∨
      c = Arc.ray (o + lv A) (insert x (K ∪ (con A ∪ con B)) ∪ con f) ∨
      ∃ a ∈ ar (o + lv A) f, cF sh (o + lv A) (insert x (K ∪ (con A ∪ con B)) ∪ con f) a = c := by
  simp only [DP, Finset.mem_union, Finset.mem_insert, Finset.mem_image]

/-- the place of a diagonal in a domain with `l` edges from the gap `o` on -/
def Pos (o l : ℕ) : Arc S → Prop
  | .cut lo hi _ => o ≤ lo ∧ lo + 2 ≤ hi ∧ hi ≤ o + l
  | .over lo hi _ => o ≤ lo ∧ lo ≤ hi ∧ hi ≤ o + l ∧ hi < lo + l
  | .ray g _ => o ≤ g ∧ g ≤ o + l

theorem pos_cF (hw : ∀ s, 1 ≤ w s) {o : ℕ} {T : Finset S} {f : F S} (vf : V w f) {a : ℕ × ℕ × Finset S} (ha : a ∈ ar o f) :
    Pos o (lv f - 1) (cF sh o T a) := by
  have h1 := ar_bd hw vf ha
  rw [cF]; split_ifs with hh
  · simp only [Pos]; omega
  · simp only [Pos]; omega

theorem pos_DP (hw : ∀ s, 1 ≤ w s) (p : Pn S) : ∀ (o : ℕ) (K : Finset S), VP w p → ∀ c ∈ DP sh o K p, Pos o (lvP p) c := by
  induction p with
  | up x A r B ih =>
    rintro o K ⟨hl, vA, vB, vr⟩ c hc
    have lA := len_le_lv w vA; have lB := len_le_lv w vB; have hx := hw x
    simp only [lvP]
    rcases mem_up.1 hc with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | hc
    · have := ar_bd hw vA ha; simp only [cA, Pos]; omega
    · have := ar_bd hw vB ha; simp only [cB, Pos]; omega
    · simp only [Pos]; omega
    · have := ih _ _ vr c hc
      cases c <;> simp only [Pos] at this ⊢ <;> omega
  | two x A f B =>
    rintro o K ⟨hl, hf, vA, vf, vB⟩ c hc
    simp only [lvP]
    rcases mem_two.1 hc with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | ⟨a, ha, rfl⟩
    · have := ar_bd hw vA ha; simp only [cA, Pos]; omega
    · have := ar_bd hw vB ha; simp only [cB, Pos]; omega
    · simp only [Pos]; omega
    · have := pos_cF (sh := sh) hw vf (T := insert x (K ∪ (con A ∪ con B)) ∪ con f) ha
      revert this; generalize cF sh _ _ a = c; intro this
      cases c <;> simp only [Pos] at this ⊢ <;> omega

/-- the diagonals at the puncture start after the first slots -/
theorem pos_big (hw : ∀ s, 1 ≤ w s) {x : S} {A : F S} {P : Pu S} {B : F S} {o : ℕ} {K : Finset S} (hv : VP w (mkP x A P B)) :
    (∀ lo hi C, Arc.over lo hi C ∈ DP sh o K (mkP x A P B) → o + lv A ≤ lo) ∧
    (∀ g C, Arc.ray g C ∈ DP sh o K (mkP x A P B) → o + lv A ≤ g ∧ g ≤ o + lv A + lvU P) ∧
    (∀ lo hi C, Arc.cut lo hi C ∈ DP sh o K (mkP x A P B) → lo < o + lv A → (lo, hi, C) ∈ ar o A) ∧
    (∀ lo hi C, Arc.cut lo hi C ∈ DP sh o K (mkP x A P B) → o + lv A + lvU P ≤ lo → ∃ a ∈ ar (o + lv A + lvU P) B, cB sh a = Arc.cut lo hi C) := by
  rw [VP_mk] at hv
  obtain ⟨hl, vA, vB, vP⟩ := hv
  have hU : ∀ K', ∀ c ∈ DU sh (o + lv A) K' P, match c with
      | .cut lo hi _ => o + lv A ≤ lo ∧ lo + 2 ≤ hi ∧ hi ≤ o + lv A + lvU P
      | .over lo _ _ => o + lv A ≤ lo
      | .ray g _ => o + lv A ≤ g ∧ g ≤ o + lv A + lvU P := by
    intro K' c hc
    cases P with
    | st r =>
      simp only [DU, Finset.mem_insert] at hc
      rcases hc with rfl | hc
      · exact le_rfl
      · have := pos_DP hw r _ _ vP c hc
        cases c <;> simp only [Pos, lvU] at this ⊢ <;> omega
    | zz f =>
      simp only [DU, Finset.mem_insert, Finset.mem_image] at hc
      rcases hc with rfl | ⟨a, ha, rfl⟩
      · exact ⟨le_rfl, by omega⟩
      · have := pos_cF (sh := sh) hw vP.2 (T := K' ∪ con f) ha
        revert this; generalize cF sh _ _ a = c; intro this
        cases c <;> simp only [Pos, lvU] at this ⊢ <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro lo hi C hc
    rw [DP_mk, mem_SD] at hc
    rcases hc with ⟨a, _, hc⟩ | ⟨a, _, hc⟩ | hc
    · cases hc
    · cases hc
    · exact hU _ _ hc
  · intro g C hc
    rw [DP_mk, mem_SD] at hc
    rcases hc with ⟨a, _, hc⟩ | ⟨a, _, hc⟩ | hc
    · cases hc
    · cases hc
    · exact hU _ _ hc
  · intro lo hi C hc hlo
    rw [DP_mk, mem_SD] at hc
    rcases hc with ⟨a, ha, hc⟩ | ⟨a, ha, hc⟩ | hc
    · cases hc; exact ha
    · cases hc; have := (ar_bd hw vB ha).1; omega
    · have := hU _ _ hc; simp only at this; omega
  · intro lo hi C hc hlo
    rw [DP_mk, mem_SD] at hc
    rcases hc with ⟨a, ha, hc⟩ | ⟨a, ha, hc⟩ | hc
    · cases hc; have := ar_bd hw vA ha; omega
    · exact ⟨a, ha, hc⟩
    · have := hU _ _ hc; simp only at this; omega

/-- the tile `s` is in the data of `c`, if `c` is a cut over the base or a ray -/
def inC (s : S) : Arc S → Prop
  | .cut _ _ _ => True
  | .over _ _ C => s ∈ C
  | .ray _ C => s ∈ C

/-- index disjointness -/
def DJ (idx : S → I) (K : Finset S) (l : List S) : Prop := ∀ s ∈ K, ∀ t ∈ l, idx s ≠ idx t

theorem DJ_up {x : S} {A B : F S} {r : Pn S} {K : Finset S} (hn : ((tlP (up x A r B)).map idx).Nodup) (hK : DJ idx K (tlP (up x A r B))) :
    DJ idx (insert x (K ∪ (con A ∪ con B))) (tlP r) := by
  simp only [tlP, List.map_cons, List.map_append, List.nodup_cons, List.nodup_append, List.mem_append, List.mem_map, not_or, not_exists, not_and] at hn
  obtain ⟨⟨a1, a2, a3⟩, b5, ⟨b6, b7, b8⟩, b9⟩ := hn
  intro s hs t ht
  simp only [Finset.mem_insert, Finset.mem_union, mem_con] at hs
  rcases hs with rfl | hs | hs | hs
  · exact fun e => a3 t ht e.symm
  · exact hK s hs t (by simp [tlP, ht])
  · exact b9 _ ⟨s, hs, rfl⟩ _ (.inr ⟨t, ht, rfl⟩)
  · exact b8 _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩

theorem nd_up {x : S} {A B : F S} {r : Pn S} (hn : ((tlP (up x A r B)).map idx).Nodup) : ((tlP r).map idx).Nodup := by
  simp only [tlP, List.map_cons, List.map_append, List.nodup_cons, List.nodup_append] at hn
  exact hn.2.2.1.2.1

theorem DJ_two {x : S} {A B f : F S} {K : Finset S} (hn : ((tlP (two x A f B)).map idx).Nodup) (hK : DJ idx K (tlP (two x A f B))) :
    DJ idx (insert x (K ∪ (con A ∪ con B))) (tl f) := by
  simp only [tlP, List.map_cons, List.map_append, List.nodup_cons, List.nodup_append, List.mem_append, List.mem_map, not_or, not_exists, not_and] at hn
  obtain ⟨⟨a1, a2, a3⟩, b5, ⟨b6, b7, b8⟩, b9⟩ := hn
  intro s hs t ht
  simp only [Finset.mem_insert, Finset.mem_union, mem_con] at hs
  rcases hs with rfl | hs | hs | hs
  · exact fun e => a3 t ht e.symm
  · exact hK s hs t (by simp [tlP, ht])
  · exact b9 _ ⟨s, hs, rfl⟩ _ (.inr ⟨t, ht, rfl⟩)
  · exact b8 _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩

theorem mem_ray (hw : ∀ s, 1 ≤ w s) {T : Finset S} {f : F S} (vf : V w f) {o : ℕ} {a : ℕ × ℕ × Finset S} (ha : a ∈ ar o f) {s : S} (hs : s ∈ T) (hf : s ∉ con f) :
    inC s (cF sh o T a) := by
  rw [cF]; split_ifs with hh
  · refine Finset.mem_image.2 ⟨s, hs, ?_⟩
    rw [tw, ite_eq_right (fun hc => hf ((ar_bd hw vf ha).2.2.2.1 hc))]
  · trivial

theorem K_in (hw : ∀ s, 1 ≤ w s) (p : Pn S) : ∀ (o : ℕ) (K : Finset S), VP w p → ((tlP p).map idx).Nodup → DJ idx K (tlP p) →
    ∀ s ∈ K, ∀ c ∈ DP sh o K p, inC s c := by
  induction p with
  | up x A r B ih =>
    intro o K hv hn hK s hs c hc
    rcases mem_up.1 hc with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | hc
    · trivial
    · trivial
    · simp [inC, hs]
    · exact ih _ _ hv.2.2.2 (nd_up hn) (DJ_up hn hK) s (by simp [hs]) c hc
  | two x A f B =>
    intro o K hv hn hK s hs c hc
    have hsf : s ∉ con f := fun hh => hK s hs s (by simp [tlP, mem_con.1 hh]) rfl
    rcases mem_two.1 hc with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | ⟨a, ha, rfl⟩
    · trivial
    · trivial
    · simp [inC, hs]
    · exact mem_ray hw hv.2.2.2.1 ha (by simp [hs]) hsf

theorem root_in (hw : ∀ s, 1 ≤ w s) (p : Pn S) (o : ℕ) (K : Finset S) (hv : VP w p) (hn : ((tlP p).map idx).Nodup) (hK : DJ idx K (tlP p)) :
    ∀ c ∈ DP sh o K p, inC (root p) c := by
  cases p with
  | up x A r B =>
    intro c hc
    rcases mem_up.1 hc with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | hc
    · trivial
    · trivial
    · simp [inC, root]
    · exact K_in hw r _ _ hv.2.2.2 (nd_up hn) (DJ_up hn hK) x (by simp) c hc
  | two x A f B =>
    intro c hc
    have hsf : x ∉ con f := fun hh => DJ_two hn hK x (by simp) x (mem_con.1 hh) rfl
    rcases mem_two.1 hc with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | ⟨a, ha, rfl⟩
    · trivial
    · trivial
    · simp [inC, root]
    · exact mem_ray hw hv.2.2.2.1 ha (by simp [root]) hsf

theorem cut_idx (hw : ∀ s, 1 ≤ w s) (hidx : ∀ s, idx (sh s) = idx s) (p : Pn S) : ∀ (o : ℕ) (K : Finset S), VP w p →
    ∀ lo hi C, Arc.cut lo hi C ∈ DP sh o K p → ∀ u ∈ C, ∃ t ∈ (tlP p).tail, idx u = idx t := by
  have im : ∀ {C : Finset S} {k : F S}, C ⊆ con k → ∀ u ∈ C.image sh, ∃ t ∈ tl k, idx u = idx t := by
    intro C k hC u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
    exact ⟨v, mem_con.1 (hC hv), hidx v⟩
  induction p with
  | up x A r B ih =>
    intro o K hv lo hi C hc u hu
    simp only [tlP, List.tail_cons, List.mem_append]
    rcases mem_up.1 hc with ⟨a, ha, e⟩ | ⟨a, ha, e⟩ | e | hc
    · cases e; exact ⟨u, .inl (mem_con.1 ((ar_bd hw hv.2.1 ha).2.2.2.1 hu)), rfl⟩
    · cases e; obtain ⟨t, ht, e⟩ := im (ar_bd hw hv.2.2.1 ha).2.2.2.1 u hu; exact ⟨t, .inr (.inl ht), e⟩
    · cases e
    · obtain ⟨t, ht, e⟩ := ih _ _ hv.2.2.2 lo hi C hc u hu
      exact ⟨t, .inr (.inr (List.mem_of_mem_tail ht)), e⟩
  | two x A f B =>
    intro o K hv lo hi C hc u hu
    simp only [tlP, List.tail_cons, List.mem_append]
    rcases mem_two.1 hc with ⟨a, ha, e⟩ | ⟨a, ha, e⟩ | e | ⟨a, ha, e⟩
    · cases e; exact ⟨u, .inl (mem_con.1 ((ar_bd hw hv.2.2.1 ha).2.2.2.1 hu)), rfl⟩
    · cases e; obtain ⟨t, ht, e⟩ := im (ar_bd hw hv.2.2.2.2 ha).2.2.2.1 u hu; exact ⟨t, .inr (.inl ht), e⟩
    · cases e
    · rw [cF] at e; split_ifs at e
      cases e; obtain ⟨t, ht, e⟩ := im (ar_bd hw hv.2.2.2.1 ha).2.2.2.1 u hu; exact ⟨t, .inr (.inr ht), e⟩

theorem cut_root (hw : ∀ s, 1 ≤ w s) (hidx : ∀ s, idx (sh s) = idx s) {p : Pn S} {o : ℕ} {K : Finset S} (hv : VP w p)
    (hn : ((tlP p).map idx).Nodup) {lo hi C} (hc : Arc.cut lo hi C ∈ DP sh o K p) : ∀ u ∈ C, idx u ≠ idx (root p) := by
  intro u hu e
  obtain ⟨t, ht, e2⟩ := cut_idx hw hidx p o K hv lo hi C hc u hu
  have : tlP p = root p :: (tlP p).tail := by cases p <;> rfl
  rw [this, List.map_cons, List.nodup_cons] at hn
  exact hn.1 (List.mem_map.2 ⟨t, ht, by rw [← e2, e]⟩)

/-- the tiles in one datum have different indices -/
theorem big_inj (hw : ∀ s, 1 ≤ w s) (hidx : ∀ s, idx (sh s) = idx s) (p : Pn S) : ∀ (o : ℕ) (K : Finset S), VP w p → ((tlP p).map idx).Nodup → DJ idx K (tlP p) →
    (∀ s ∈ K, ∀ t ∈ K, idx s = idx t → s = t) → ∀ s t : S, ∀ c ∈ DP sh o K p, inC s c → inC t c → idx s = idx t → (∃ lo hi C, c = Arc.cut lo hi C) ∨ s = t := by
  have inj : ∀ {l : List S}, (l.map idx).Nodup → ∀ s ∈ l, ∀ t ∈ l, idx s = idx t → s = t := by
    intro l hl s hs t ht e; exact List.inj_on_of_nodup_map hl hs ht e
  induction p with
  | up x A r B ih =>
    intro o K hv hn hK hKi s t c hc hs ht e
    have hi : ∀ s ∈ insert x (K ∪ (con A ∪ con B)), ∀ t ∈ insert x (K ∪ (con A ∪ con B)), idx s = idx t → s = t := by
      have q : ∀ s ∈ insert x (K ∪ (con A ∪ con B)), s ∈ K ∨ s ∈ tlP (up x A r B) := by
        intro s hs; simp only [Finset.mem_insert, Finset.mem_union, mem_con, tlP, List.mem_cons, List.mem_append] at hs ⊢; tauto
      intro s hs t ht e
      rcases q s hs with h1 | h1 <;> rcases q t ht with h2 | h2
      · exact hKi s h1 t h2 e
      · exact absurd e (hK s h1 t h2)
      · exact absurd e.symm (hK t h2 s h1)
      · exact inj hn s h1 t h2 e
    rcases mem_up.1 hc with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | hc
    · exact .inl ⟨_, _, _, rfl⟩
    · exact .inl ⟨_, _, _, rfl⟩
    · exact .inr (hi s hs t ht e)
    · exact ih _ _ hv.2.2.2 (nd_up hn) (DJ_up hn hK) hi s t c hc hs ht e
  | two x A f B =>
    intro o K hv hn hK hKi s t c hc hs ht e
    have hi : ∀ s ∈ insert x (K ∪ (con A ∪ con B)) ∪ con f, ∀ t ∈ insert x (K ∪ (con A ∪ con B)) ∪ con f, idx s = idx t → s = t := by
      have q : ∀ s ∈ insert x (K ∪ (con A ∪ con B)) ∪ con f, s ∈ K ∨ s ∈ tlP (two x A f B) := by
        intro s hs; simp only [Finset.mem_insert, Finset.mem_union, mem_con, tlP, List.mem_cons, List.mem_append] at hs ⊢; tauto
      intro s hs t ht e
      rcases q s hs with h1 | h1 <;> rcases q t ht with h2 | h2
      · exact hKi s h1 t h2 e
      · exact absurd e (hK s h1 t h2)
      · exact absurd e.symm (hK t h2 s h1)
      · exact inj hn s h1 t h2 e
    rcases mem_two.1 hc with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | ⟨a, ha, rfl⟩
    · exact .inl ⟨_, _, _, rfl⟩
    · exact .inl ⟨_, _, _, rfl⟩
    · exact .inr (hi s hs t ht e)
    · rw [cF] at hs ht ⊢
      split_ifs at hs ht ⊢ with hh
      · right
        obtain ⟨s', h1, rfl⟩ := Finset.mem_image.1 hs
        obtain ⟨t', h2, rfl⟩ := Finset.mem_image.1 ht
        have ti : ∀ u, idx (tw sh a.2.2 u) = idx u := by intro u; rw [tw]; split_ifs <;> simp [hidx]
        rw [ti, ti] at e
        rw [hi s' h1 t' h2 e]
      · exact .inl ⟨_, _, _, rfl⟩

/-- where a tile of a tiling without improving move can be, seen from the base -/
theorem vis (hw : ∀ s, 1 ≤ w s) (hidx : ∀ s, idx (sh s) = idx s) (hdown : ∀ s s', pref s → κ s' < κ s → pref s') (p : Pn S) :
    ∀ (o : ℕ) (K : Finset S), VP w p → ((tlP p).map idx).Nodup → DJ idx K (tlP p) → goodP sh κ pref h o K p → ∀ s ∈ tlP p,
    (∃ lo hi C, Arc.cut lo hi C ∈ DP sh o K p ∧ h (Arc.cut lo hi C) ∧ ∃ u ∈ C, idx u = idx s) ∨
    (∃ lo hi C, Arc.over lo hi C ∈ DP sh o K p ∧ h (Arc.over lo hi C) ∧ ∀ u ∈ C, idx u ≠ idx s) ∨
    (∃ g1 C1 g2 C2, Arc.ray g1 C1 ∈ DP sh o K p ∧ h (Arc.ray g1 C1) ∧ Arc.ray g2 C2 ∈ DP sh o K p ∧ h (Arc.ray g2 C2) ∧ s ∈ C1 ∧ sh s ∈ C2) ∨
    (κ (root p) ≤ κ s ∧ (∀ c ∈ DP sh o K p, h c → inC s c) ∧ ((∀ c ∈ DP sh o K p, h c → ∃ lo hi C, c = Arc.cut lo hi C) → pref s)) := by
  induction p with
  | up x A r B ih =>
    intro o K hv hn hK hg s hs
    obtain ⟨g1, g2, g3, g4⟩ := hg
    have djr := DJ_up hn hK
    have ndr := nd_up hn
    have rr : root r ∈ tlP r := by cases r <;> simp [root, tlP]
    have IH := ih _ _ hv.2.2.2 ndr djr g4
    have big : ∀ s ∈ insert x (K ∪ (con A ∪ con B)), ∀ c ∈ DP sh o K (up x A r B), inC s c := by
      intro s hs c hc
      rcases mem_up.1 hc with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | hc
      · trivial
      · trivial
      · exact hs
      · exact K_in hw r _ _ hv.2.2.2 ndr djr s hs c hc
    have hov : Arc.over (o + lv A) (o + lv A + lvP r) (insert x (K ∪ (con A ∪ con B))) ∈ DP sh o K (up x A r B) := mem_up.2 (.inr (.inr (.inl rfl)))
    have sub : ∀ c ∈ DP sh (o + lv A) (insert x (K ∪ (con A ∪ con B))) r, c ∈ DP sh o K (up x A r B) := fun c hc => mem_up.2 (.inr (.inr (.inr hc)))
    simp only [tlP, List.mem_cons, List.mem_append] at hs
    rcases hs with rfl | hs | hs | hs
    · -- the base tile
      refine .inr (.inr (.inr ⟨le_rfl, fun c hc _ => big s (by simp) c hc, ?_⟩))
      intro hno
      rcases g3 with g3 | ⟨hB, g3⟩
      · obtain ⟨_, _, _, hh⟩ := hno _ hov g3; cases hh
      · rcases IH (root r) rr with ⟨lo, hi, C, h1, h2, u, hu, e⟩ | ⟨lo, hi, C, h1, h2, _⟩ | ⟨g1, C1, _, _, h1, h2, _⟩ | ⟨_, _, h3⟩
        · exact absurd e (cut_root hw hidx hv.2.2.2 ndr h1 u hu)
        · obtain ⟨_, _, _, hh⟩ := hno _ (sub _ h1) h2; cases hh
        · obtain ⟨_, _, _, hh⟩ := hno _ (sub _ h1) h2; cases hh
        · exact hdown _ _ (h3 (fun c hc hcc => hno c (sub c hc) hcc)) g3
    · rcases min_prop g1 hs with ⟨c, hc, hh, hm⟩ | ⟨hf, _⟩
      · exact .inl ⟨_, _, _, mem_up.2 (.inl ⟨c, hc, rfl⟩), hh, s, hm, rfl⟩
      · exact hf.elim
    · rcases min_prop g2 hs with ⟨c, hc, hh, hm⟩ | ⟨_, hq⟩
      · exact .inl ⟨_, _, _, mem_up.2 (.inr (.inl ⟨c, hc, rfl⟩)), hh, sh s, Finset.mem_image_of_mem _ hm, hidx s⟩
      · refine .inr (.inr (.inr ⟨le_of_lt hq, fun c hc _ => big s (by simp [mem_con, hs]) c hc, ?_⟩))
        intro hno
        rcases g3 with g3 | ⟨hB, g3⟩
        · obtain ⟨_, _, _, hh⟩ := hno _ hov g3; cases hh
        · subst hB; simp [tl] at hs
    · rcases IH s hs with ⟨lo, hi, C, h1, h2, h3⟩ | ⟨lo, hi, C, h1, h2, h3⟩ | ⟨g1, C1, g2, C2, h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3⟩
      · exact .inl ⟨lo, hi, C, sub _ h1, h2, h3⟩
      · exact .inr (.inl ⟨lo, hi, C, sub _ h1, h2, h3⟩)
      · exact .inr (.inr (.inl ⟨g1, C1, g2, C2, sub _ h1, h2, sub _ h3, h4, h5⟩))
      · by_cases g3' : h (Arc.over (o + lv A) (o + lv A + lvP r) (insert x (K ∪ (con A ∪ con B))))
        · exact .inr (.inl ⟨_, _, _, hov, g3', fun u hu => djr u hu s hs⟩)
        · rcases g3 with g3 | ⟨hB, g3⟩
          · exact absurd g3 g3'
          refine .inr (.inr (.inr ⟨le_trans (le_of_lt g3) h1, ?_, fun hno => h3 (fun c hc hcc => hno c (sub c hc) hcc)⟩))
          intro c hc hcc
          rcases mem_up.1 hc with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | hc
          · trivial
          · trivial
          · exact absurd hcc g3'
          · exact h2 c hc hcc
  | two x A f B =>
    intro o K hv hn hK hg s hs
    obtain ⟨g1, g2, g3, g4⟩ := hg
    have djf := DJ_two hn hK
    have big : ∀ s ∈ insert x (K ∪ (con A ∪ con B)), ∀ c ∈ DP sh o K (two x A f B), inC s c := by
      intro s hs c hc
      have hsf : s ∉ con f := fun hh => djf s hs s (mem_con.1 hh) rfl
      rcases mem_two.1 hc with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | ⟨a, ha, rfl⟩
      · trivial
      · trivial
      · exact Finset.mem_union_left _ hs
      · exact mem_ray hw hv.2.2.2.1 ha (Finset.mem_union_left _ hs) hsf
    have hray : Arc.ray (o + lv A) (insert x (K ∪ (con A ∪ con B)) ∪ con f) ∈ DP sh o K (two x A f B) := mem_two.2 (.inr (.inr (.inl rfl)))
    simp only [tlP, List.mem_cons, List.mem_append] at hs
    rcases hs with rfl | hs | hs | hs
    · refine .inr (.inr (.inr ⟨le_rfl, fun c hc _ => big s (by simp) c hc, ?_⟩))
      intro hno
      rcases g4 with g4 | ⟨_, _, g4⟩
      · obtain ⟨_, _, _, hh⟩ := hno _ hray g4; cases hh
      · exact g4
    · rcases min_prop g1 hs with ⟨c, hc, hh, hm⟩ | ⟨hf, _⟩
      · exact .inl ⟨_, _, _, mem_two.2 (.inl ⟨c, hc, rfl⟩), hh, s, hm, rfl⟩
      · exact hf.elim
    · rcases min_prop g2 hs with ⟨c, hc, hh, hm⟩ | ⟨_, hq⟩
      · exact .inl ⟨_, _, _, mem_two.2 (.inr (.inl ⟨c, hc, rfl⟩)), hh, sh s, Finset.mem_image_of_mem _ hm, hidx s⟩
      · refine .inr (.inr (.inr ⟨le_of_lt hq, fun c hc _ => big s (by simp [mem_con, hs]) c hc, ?_⟩))
        intro hno
        rcases g4 with g4 | ⟨_, hB, _⟩
        · obtain ⟨_, _, _, hh⟩ := hno _ hray g4; cases hh
        · subst hB; simp [tl] at hs
    · have g4' : h (Arc.ray (o + lv A) (insert x (K ∪ (con A ∪ con B)) ∪ con f)) := by
        rcases g4 with g4 | ⟨hf, _, _⟩
        · exact g4
        · subst hf; simp [tl] at hs
      have hsT : s ∈ insert x (K ∪ (con A ∪ con B)) ∪ con f := Finset.mem_union_right _ (mem_con.2 hs)
      by_cases hid : ∃ c ∈ ar (o + lv A) f, h (cF sh (o + lv A) (insert x (K ∪ (con A ∪ con B)) ∪ con f) c) ∧ s ∈ c.2.2
      · obtain ⟨c, hc, hh, hm⟩ := hid
        have hc' : cF sh (o + lv A) (insert x (K ∪ (con A ∪ con B)) ∪ con f) c ∈ DP sh o K (two x A f B) := mem_two.2 (.inr (.inr (.inr ⟨c, hc, rfl⟩)))
        by_cases hlo : c.1 = o + lv A
        · rw [cF, ite_eq_left hlo] at hh hc'
          exact .inr (.inr (.inl ⟨_, _, _, _, hray, g4', hc', hh, hsT, Finset.mem_image.2 ⟨s, hsT, by rw [tw, ite_eq_left hm]⟩⟩))
        · rw [cF, ite_eq_right hlo] at hh hc'
          exact .inl ⟨_, _, _, hc', hh, sh s, Finset.mem_image_of_mem _ hm, hidx s⟩
      · refine .inr (.inr (.inr ⟨?_, ?_, ?_⟩))
        · rcases min_prop g3 hs with hh | ⟨_, hq⟩
          · exact absurd hh hid
          · exact le_of_lt hq
        · intro c hc hcc
          rcases mem_two.1 hc with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | ⟨a, ha, rfl⟩
          · trivial
          · trivial
          · exact hsT
          · rw [cF] at hcc ⊢; split_ifs at hcc ⊢ with hh
            · refine Finset.mem_image.2 ⟨s, hsT, ?_⟩
              rw [tw, ite_eq_right (fun hm => hid ⟨a, ha, by rw [cF, ite_eq_left hh]; exact hcc, hm⟩)]
            · trivial
        · intro hno
          obtain ⟨_, _, _, hh⟩ := hno _ hray g4'; cases hh

theorem root_half (hw : ∀ s, 1 ≤ w s) (hidx : ∀ s, idx (sh s) = idx s) (hdown : ∀ s s', pref s → κ s' < κ s → pref s') (hsh : ∀ s, sh s ≠ s)
    (hpu : ∀ s s', idx s = idx s' → pref s → pref s' → s = s') {p p' : Pn S} {o : ℕ} {K : Finset S} (hv : VP w p) (hv' : VP w p')
    (hn : ((tlP p).map idx).Nodup) (hn' : ((tlP p').map idx).Nodup) (hK : DJ idx K (tlP p)) (hK' : DJ idx K (tlP p'))
    (hKi : ∀ s ∈ K, ∀ t ∈ K, idx s = idx t → s = t) (hp : ((tlP p).map idx).Perm ((tlP p').map idx))
    (hg : goodP sh κ pref h o K p) (hg' : goodP sh κ pref h o K p') (hag : ∀ c, h c → (c ∈ DP sh o K p ↔ c ∈ DP sh o K p')) :
    κ (root p') ≤ κ (root p) := by
  have rr : root p ∈ tlP p := by cases p <;> simp [root, tlP]
  obtain ⟨s, hs, hsi⟩ : ∃ s ∈ tlP p', idx s = idx (root p) := by
    have := hp.subset (List.mem_map_of_mem (f := idx) rr)
    simpa using this
  have rin := root_in (sh := sh) hw p o K hv hn hK
  rcases vis hw hidx hdown p' o K hv' hn' hK' hg' s hs with ⟨lo, hi, C, h1, h2, u, hu, e⟩ | ⟨lo, hi, C, h1, h2, h3⟩ | ⟨g1, C1, g2, C2, h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3⟩
  · exact absurd (e.trans hsi) (cut_root hw hidx hv hn ((hag _ h2).2 h1) u hu)
  · exact absurd hsi.symm (h3 _ (rin _ ((hag _ h2).2 h1)))
  · have a1 := rin _ ((hag _ h2).2 h1)
    have a2 := rin _ ((hag _ h4).2 h3)
    rcases big_inj hw hidx p' o K hv' hn' hK' hKi s (root p) _ h1 h5 a1 hsi with ⟨_, _, _, hh⟩ | b1
    · cases hh
    rcases big_inj hw hidx p' o K hv' hn' hK' hKi (sh s) (root p) _ h3 h6 a2 (by rw [hidx, hsi]) with ⟨_, _, _, hh⟩ | b2
    · cases hh
    exact absurd (b2.trans b1.symm) (hsh s)
  · have : s = root p := by
      by_cases hc : ∀ c ∈ DP sh o K p', h c → ∃ lo hi C, c = Arc.cut lo hi C
      · refine hpu _ _ hsi (h3 hc) ?_
        have hc' : ∀ c ∈ DP sh o K p, h c → ∃ lo hi C, c = Arc.cut lo hi C := fun c hcm hcc => hc c ((hag c hcc).1 hcm) hcc
        rcases vis hw hidx hdown p o K hv hn hK hg (root p) rr with ⟨lo, hi, C, h1, h2, u, hu, e⟩ | ⟨lo, hi, C, h1, h2, h3⟩ | ⟨g1, C1, g2, C2, h1, h2, h3, h4, h5, h6⟩ | ⟨_, _, h3⟩
        · exact absurd e (cut_root hw hidx hv hn h1 u hu)
        · obtain ⟨_, _, _, hh⟩ := hc' _ h1 h2; cases hh
        · obtain ⟨_, _, _, hh⟩ := hc' _ h1 h2; cases hh
        · exact h3 hc'
      · push Not at hc
        obtain ⟨c, hcm, hcc, hcn⟩ := hc
        rcases big_inj hw hidx p' o K hv' hn' hK' hKi s (root p) c hcm (h2 c hcm hcc) (rin c ((hag c hcc).2 hcm)) hsi with ⟨lo, hi, C, hh⟩ | b1
        · exact absurd hh (hcn lo hi C)
        · exact b1
    rw [← this]; exact h1

theorem good_mk {o : ℕ} {K : Finset S} {x : S} {A : F S} {P : Pu S} {B : F S} (hg : goodP sh κ pref h o K (mkP x A P B)) :
    good (fun c => h (cA c)) κ False 0 o A ∧ good (fun c => h (cB sh c)) κ True (κ x) (o + lv A + lvU P) B ∧
      ((∃ c ∈ DP sh o K (mkP x A P B), h c ∧ ((∃ hi C, c = Arc.over (o + lv A) hi C) ∨ ∃ C, c = Arc.ray (o + lv A) C)) ∨
        (B = nil ∧ (P = zz (leaf nil) ∨ ∃ r, P = st r))) := by
  cases P with
  | st r =>
    obtain ⟨g1, g2, g3, g4⟩ := hg
    refine ⟨g1, g2, ?_⟩
    rcases g3 with g3 | g3
    · exact .inl ⟨_, mem_up.2 (.inr (.inr (.inl rfl))), g3, .inl ⟨_, _, rfl⟩⟩
    · exact .inr ⟨g3.1, .inr ⟨r, rfl⟩⟩
  | zz f =>
    obtain ⟨g1, g2, g3, g4⟩ := hg
    refine ⟨g1, g2, ?_⟩
    rcases g4 with g4 | g4
    · exact .inl ⟨_, mem_two.2 (.inr (.inr (.inl rfl))), g4, .inr ⟨_, rfl⟩⟩
    · exact .inr ⟨g4.2.1, .inl (by rw [g4.1])⟩

omit [DecidableEq S] in
theorem cA_inj {a b : ℕ × ℕ × Finset S} (e : cA a = cA b) : a = b := by
  obtain ⟨a1, a2, a3⟩ := a; obtain ⟨b1, b2, b3⟩ := b
  simp only [cA, Arc.cut.injEq] at e; simp [e]

theorem cB_inj (hinj : Function.Injective sh) {a b : ℕ × ℕ × Finset S} (e : cB sh a = cB sh b) : a = b := by
  obtain ⟨a1, a2, a3⟩ := a; obtain ⟨b1, b2, b3⟩ := b
  simp only [cB, Arc.cut.injEq] at e
  obtain ⟨rfl, rfl, e⟩ := e
  rw [Finset.image_injective hinj e]

theorem A_half (hw : ∀ s, 1 ≤ w s) (hκ : Function.Injective κ) {o : ℕ} {K : Finset S} {x : S} {A A' : F S} {P P' : Pu S} {B B' : F S}
    (hv : VP w (mkP x A P B)) (hv' : VP w (mkP x A' P' B')) (hn : ((tlP (mkP x A P B)).map idx).Nodup) (hn' : ((tlP (mkP x A' P' B')).map idx).Nodup)
    (hp : ((tlP (mkP x A P B)).map idx).Perm ((tlP (mkP x A' P' B')).map idx))
    (hg : goodP sh κ pref h o K (mkP x A P B)) (hg' : goodP sh κ pref h o K (mkP x A' P' B'))
    (hag : ∀ c, h c → (c ∈ DP sh o K (mkP x A P B) ↔ c ∈ DP sh o K (mkP x A' P' B'))) (hl : len A ≤ len A') : A = A' := by
  obtain ⟨b1, b2, b3, b4⟩ := pos_big (sh := sh) (o := o) (K := K) hw hv
  obtain ⟨b1', b2', b3', b4'⟩ := pos_big (sh := sh) (o := o) (K := K) hw hv'
  obtain ⟨g1, g2, g3⟩ := good_mk hg
  obtain ⟨g1', g2', g3'⟩ := good_mk hg'
  have hv0 := hv; have hv0' := hv'
  rw [VP_mk] at hv hv'
  obtain ⟨l1, vA, vB, vP⟩ := hv
  obtain ⟨l1', vA', vB', vP'⟩ := hv'
  have n0 := List.Nodup.of_map _ hn
  have n0' := List.Nodup.of_map _ hn'
  have nA : (tl A).Nodup := by rw [tlP_mk] at n0; simp only [List.nodup_cons, List.nodup_append] at n0; exact n0.2.1
  have nA' : (tl A').Nodup := by rw [tlP_mk] at n0'; simp only [List.nodup_cons, List.nodup_append] at n0'; exact n0'.2.1
  have mA : ∀ c ∈ ar o A, cA c ∈ DP sh o K (mkP x A P B) := fun c hc => by rw [DP_mk, mem_SD]; exact .inl ⟨c, hc, rfl⟩
  have mA' : ∀ c ∈ ar o A', cA c ∈ DP sh o K (mkP x A' P' B') := fun c hc => by rw [DP_mk, mem_SD]; exact .inl ⟨c, hc, rfl⟩
  have t1 : ∀ c, h (cA c) → c ∈ ar o A → c.1 < o + lv A' → c ∈ ar o A' := fun c hc hm hlo => b3' _ _ _ ((hag _ hc).1 (mA c hm)) hlo
  have t2 : ∀ c, h (cA c) → c ∈ ar o A' → c.1 < o + lv A → c ∈ ar o A := fun c hc hm hlo => b3 _ _ _ ((hag _ hc).2 (mA' c hm)) hlo
  obtain ⟨E, rfl⟩ := prefix_eq hw hκ vA vA' g1 g1' hl nA nA' t1 t2
  by_cases hE : E = nil
  · rw [hE, app_nil]
  exfalso
  have lE := len_pos_of_ne hE
  have vE := ((V_app w A E).1 vA').2
  have lvE := len_le_lv w vE
  rw [len_app] at l1'
  rcases g3 with ⟨c, hcm, hcc, hh⟩ | ⟨hB, hP⟩
  · have := (hag c hcc).1 hcm
    rcases hh with ⟨hi, C, rfl⟩ | ⟨C, rfl⟩
    · have := b1' _ _ _ this; rw [lv_app] at this; omega
    · have := (b2' _ _ this).1; rw [lv_app] at this; omega
  · subst hB
    simp only [len] at l1
    have hU' : lenU P' = 1 ∨ lenU P' = 2 := by cases P' <;> simp [lenU]
    rcases hP with rfl | ⟨r, rfl⟩
    · rw [lenU_zz] at l1
      have hB' : B' = nil := eq_nil_of_len (by omega)
      cases P' with
      | zz f' => rw [lenU_zz] at l1'; omega
      | st r' =>
        have rr : root r' ∈ tlP r' := by cases r' <;> simp [root, tlP]
        subst hB'
        rw [tlP_mk] at hn' hp
        rw [tlP_mk] at hp
        simp only [tlU, tl, List.nil_append, List.append_nil, List.map_cons, List.map_append] at hn' hp
        have m1 : idx (root r') ∈ idx x :: (List.map idx (tl A)) := by
          have q := hp.symm.subset (a := idx (root r')) (by simp only [List.mem_cons, List.mem_append]; exact .inr (.inr (List.mem_map_of_mem rr)))
          simpa using q
        simp only [List.nodup_cons, List.nodup_append, List.mem_append, not_or] at hn'
        rcases List.mem_cons.1 m1 with m1 | m1
        · exact hn'.1.2 (by rw [← m1]; exact List.mem_map_of_mem rr)
        · obtain ⟨s, hs, hsi⟩ := List.mem_map.1 m1
          refine hn'.2.2.2 (idx s) ?_ (idx (root r')) (List.mem_map_of_mem rr) hsi
          rw [tl_app]; exact List.mem_map_of_mem (List.mem_append_left _ hs)
    · rw [lenU_st] at l1; omega

theorem A_eq (hw : ∀ s, 1 ≤ w s) (hκ : Function.Injective κ) {o : ℕ} {K : Finset S} {x : S} {A A' : F S} {P P' : Pu S} {B B' : F S}
    (hv : VP w (mkP x A P B)) (hv' : VP w (mkP x A' P' B')) (hn : ((tlP (mkP x A P B)).map idx).Nodup) (hn' : ((tlP (mkP x A' P' B')).map idx).Nodup)
    (hp : ((tlP (mkP x A P B)).map idx).Perm ((tlP (mkP x A' P' B')).map idx))
    (hg : goodP sh κ pref h o K (mkP x A P B)) (hg' : goodP sh κ pref h o K (mkP x A' P' B'))
    (hag : ∀ c, h c → (c ∈ DP sh o K (mkP x A P B) ↔ c ∈ DP sh o K (mkP x A' P' B'))) : A = A' := by
  rcases le_total (len A) (len A') with hl | hl
  · exact A_half hw hκ hv hv' hn hn' hp hg hg' hag hl
  · exact (A_half hw hκ hv' hv hn' hn hp.symm hg' hg (fun c hc => (hag c hc).symm) hl).symm

omit [DecidableEq S] in
theorem cancel [DecidableEq S] {D U U' : Finset S} (h1 : ∀ s ∈ U, s ∉ D) (h2 : ∀ s ∈ U', s ∉ D) (e : D ∪ U = D ∪ U') : U = U' := by
  ext s
  have := Finset.ext_iff.1 e s
  simp only [Finset.mem_union] at this
  constructor
  · intro hs; exact (this.1 (.inr hs)).resolve_left (h1 s hs)
  · intro hs; exact (this.2 (.inr hs)).resolve_left (h2 s hs)

theorem B_disj {o : ℕ} {K : Finset S} {x : S} {A : F S} {P : Pu S} {B : F S} (hn : (tlP (mkP x A P B)).Nodup)
    (hK : DJ idx K (tlP (mkP x A P B))) : ∀ s ∈ con B, s ∉ insert x (K ∪ con A) := by
  intro s hs hc
  rw [mem_con] at hs
  rw [tlP_mk] at hn hK
  simp only [List.nodup_cons, List.nodup_append, List.mem_append, not_or] at hn
  simp only [Finset.mem_insert, Finset.mem_union, mem_con] at hc
  rcases hc with rfl | hc | hc
  · exact hn.1.2.1 hs
  · exact hK s hc s (by simp [hs]) rfl
  · exact hn.2.2.2 s hc s (.inl hs) rfl

theorem K_split {x : S} {K : Finset S} {A B : F S} : insert x (K ∪ (con A ∪ con B)) = insert x (K ∪ con A) ∪ con B := by
  ext s; simp only [Finset.mem_insert, Finset.mem_union, or_assoc]

theorem tw_inj (hidx : ∀ s, idx (sh s) = idx s) (hsh : ∀ s, sh s ≠ s) {T C C' : Finset S} (hT : ∀ s ∈ T, ∀ t ∈ T, idx s = idx t → s = t)
    (hC : C ⊆ T) (hC' : C' ⊆ T) (e : T.image (tw sh C) = T.image (tw sh C')) : C = C' := by
  have ti : ∀ C u, idx (tw sh C u) = idx u := by intro C u; rw [tw]; split_ifs <;> simp [hidx]
  have key : ∀ C C' : Finset S, C ⊆ T → T.image (tw sh C) = T.image (tw sh C') → C ⊆ C' := by
    intro C C' hC e s hs
    have : sh s ∈ T.image (tw sh C) := Finset.mem_image.2 ⟨s, hC hs, by rw [tw, ite_eq_left hs]⟩
    rw [e] at this
    obtain ⟨u, hu, hu2⟩ := Finset.mem_image.1 this
    have : u = s := hT u hu s (hC hs) (by rw [← ti C' u, hu2, hidx])
    subst this
    by_contra hns
    rw [tw, ite_eq_right hns] at hu2
    exact hsh u hu2.symm
  exact Finset.Subset.antisymm (key C C' hC e) (key C' C hC' e.symm)

theorem cF_inj (hidx : ∀ s, idx (sh s) = idx s) (hsh : ∀ s, sh s ≠ s) (hinj : Function.Injective sh) {o : ℕ} {T : Finset S}
    (hT : ∀ s ∈ T, ∀ t ∈ T, idx s = idx t → s = t) {a b : ℕ × ℕ × Finset S} (ha : o ≤ a.1 ∧ a.1 + 2 ≤ a.2.1 ∧ a.2.2 ⊆ T)
    (hb : o ≤ b.1 ∧ b.1 + 2 ≤ b.2.1 ∧ b.2.2 ⊆ T) (e : cF sh o T a = cF sh o T b) : a = b := by
  obtain ⟨a1, a2, a3⟩ := a; obtain ⟨b1, b2, b3⟩ := b
  simp only at ha hb
  rw [cF, cF] at e
  split_ifs at e with h1 h2 h2
  · simp only [Arc.ray.injEq] at e h1 h2
    have := tw_inj hidx hsh hT ha.2.2 hb.2.2 e.2
    simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, this⟩
  · simp only [Arc.cut.injEq] at e h1 h2
    have := Finset.image_injective hinj e.2.2
    simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, this⟩

theorem shape (hw : ∀ s, 1 ≤ w s) {f : F S} (hf : len f = 1) (vf : V w f) : f = leaf nil ∨ ∃ y j, f = node y j nil ∧ 2 ≤ lv j := by
  cases f with
  | nil => simp [len] at hf
  | leaf r => left; rw [eq_nil_of_len (a := r) (by simpa [len] using hf)]
  | node y j r =>
    right; refine ⟨y, j, by rw [eq_nil_of_len (a := r) (by simpa [len] using hf)], ?_⟩
    have := len_le_lv w vf.2.1; have := vf.1; have := hw y; omega

/-- uniqueness: a face lies in at most one tiling without improving move -/
theorem uniqP (hw : ∀ s, 1 ≤ w s) (hκ : Function.Injective κ) (hidx : ∀ s, idx (sh s) = idx s) (hwi : ∀ s s', idx s = idx s' → w s = w s')
    (hdown : ∀ s s', pref s → κ s' < κ s → pref s') (hsh : ∀ s, sh s ≠ s) (hinj : Function.Injective sh)
    (hpu : ∀ s s', idx s = idx s' → pref s → pref s' → s = s') (p : Pn S) : ∀ (p' : Pn S) (o : ℕ) (K : Finset S), VP w p → VP w p' →
    ((tlP p).map idx).Nodup → ((tlP p').map idx).Nodup → DJ idx K (tlP p) → DJ idx K (tlP p') → (∀ s ∈ K, ∀ t ∈ K, idx s = idx t → s = t) →
    ((tlP p).map idx).Perm ((tlP p').map idx) → goodP sh κ pref h o K p → goodP sh κ pref h o K p' →
    (∀ c, h c → (c ∈ DP sh o K p ↔ c ∈ DP sh o K p')) → p = p' := by
  have rootE : ∀ (p p' : Pn S) (o : ℕ) (K : Finset S), VP w p → VP w p' →
      ((tlP p).map idx).Nodup → ((tlP p').map idx).Nodup → DJ idx K (tlP p) → DJ idx K (tlP p') → (∀ s ∈ K, ∀ t ∈ K, idx s = idx t → s = t) →
      ((tlP p).map idx).Perm ((tlP p').map idx) → goodP sh κ pref h o K p → goodP sh κ pref h o K p' →
      (∀ c, h c → (c ∈ DP sh o K p ↔ c ∈ DP sh o K p')) → root p = root p' := by
    intro p p' o K hv hv' hn hn' hK hK' hKi hp hg hg' hag
    apply hκ
    exact le_antisymm (root_half hw hidx hdown hsh hpu hv' hv hn' hn hK' hK hKi hp.symm hg' hg (fun c hc => (hag c hc).symm))
      (root_half hw hidx hdown hsh hpu hv hv' hn hn' hK hK' hKi hp hg hg' hag)
  -- a tiling of the second kind has no cut over the base
  have noover : ∀ {o K x A f B lo hi C}, Arc.over lo hi C ∉ DP sh o K (two x A f B) := by
    intro o K x A f B lo hi C hc
    rcases mem_two.1 hc with ⟨a, _, e⟩ | ⟨a, _, e⟩ | e | ⟨a, _, e⟩
    · cases e
    · cases e
    · cases e
    · rw [cF] at e; split_ifs at e
  induction p with
  | up x A r B ih =>
    intro p' o K hv hv' hn hn' hK hK' hKi hp hg hg' hag
    have e := rootE _ _ o K hv hv' hn hn' hK hK' hKi hp hg hg' hag
    obtain ⟨x', A', P', B', rfl⟩ := ex_mk p'
    rw [root_mk] at e
    obtain rfl : x = x' := e
    obtain rfl : A = A' := A_eq (P := st r) hw hκ hv hv' hn hn' hp hg hg' hag
    have hvv := hv; have hvv' := hv'
    have pb := pos_big (sh := sh) (o := o) (K := K) (P := st r) hw hv
    have pb' := pos_big (sh := sh) (o := o) (K := K) hw hv'
    obtain ⟨l1, vA, vB, vr⟩ := hv
    rw [VP_mk] at hv'
    obtain ⟨l1', -, vB', vP'⟩ := hv'
    have hgg := hg
    obtain ⟨g1, g2, g3, g4⟩ := hg
    have n0 := List.Nodup.of_map _ hn; have n0' := List.Nodup.of_map _ hn'
    have dB := B_disj (o := o) (P := st r) n0 hK
    have dB' := B_disj (o := o) n0' hK'
    have ov : Arc.over (o + lv A) (o + lv A + lvP r) (insert x (K ∪ (con A ∪ con B))) ∈ DP sh o K (up x A r B) := mem_up.2 (.inr (.inr (.inl rfl)))
    cases P' with
    | zz f' =>
      exfalso
      rw [lenU_zz] at l1'
      rcases g3 with g3 | ⟨hB, _⟩
      · exact noover ((hag _ g3).1 ov)
      · subst hB; simp only [len] at l1; omega
    | st r' =>
      rw [lenU_st] at l1'
      have lB : len B = len B' := by omega
      obtain ⟨-, g2', g3', g4'⟩ := hg'
      have ov' : Arc.over (o + lv A) (o + lv A + lvP r') (insert x (K ∪ (con A ∪ con B'))) ∈ DP sh o K (up x A r' B') := mem_up.2 (.inr (.inr (.inl rfl)))
      have claim : lvP r = lvP r' ∧ con B = con B' := by
        by_cases hB : B = nil
        · have hB' : B' = nil := eq_nil_of_len (by rw [← lB, hB]; rfl)
          have := lvP_congr hw hwi hvv hvv' hp
          rw [lvP_mk] at this
          simp only [lvP, lvU, hB, hB', lv] at this
          exact ⟨by omega, by rw [hB, hB']⟩
        · have hB' : B' ≠ nil := by rintro rfl; exact hB (eq_nil_of_len (by rw [lB]; rfl))
          have h3 := g3.resolve_right (fun hh => hB hh.1)
          have h3' := g3'.resolve_right (fun hh => hB' hh.1)
          have u := (hag _ h3).1 ov
          have u' := (hag _ h3').2 ov'
          have k1 : lvP r ≤ lvP r' ∧ (lvP r = lvP r' → insert x (K ∪ (con A ∪ con B)) = insert x (K ∪ (con A ∪ con B'))) := by
            rcases mem_up.1 u with ⟨a, _, e⟩ | ⟨a, _, e⟩ | e | hc
            · cases e
            · cases e
            · simp only [Arc.over.injEq] at e; exact ⟨by omega, fun _ => e.2.2⟩
            · have := pos_DP hw r' _ _ vP' _ hc; simp only [Pos] at this; exact ⟨by omega, fun e => by omega⟩
          have k2 : lvP r' ≤ lvP r := by
            rcases mem_up.1 u' with ⟨a, _, e⟩ | ⟨a, _, e⟩ | e | hc
            · cases e
            · cases e
            · simp only [Arc.over.injEq] at e; omega
            · have := pos_DP hw r _ _ vr _ hc; simp only [Pos] at this; omega
          have k3 : lvP r = lvP r' := by omega
          have k4 := k1.2 k3
          rw [K_split, K_split] at k4
          exact ⟨k3, cancel dB dB' k4⟩
      obtain ⟨c1, c2⟩ := claim
      have nB : (tl B).Nodup := by simp only [tlP, List.nodup_cons, List.nodup_append] at n0; exact n0.2.2.1.1
      have nB' : (tl B').Nodup := by rw [tlP_mk] at n0'; simp only [List.nodup_cons, List.nodup_append] at n0'; exact n0'.2.2.1.1
      rw [← c1] at g2'
      have agB : ∀ c, h (cB sh c) → (c ∈ ar (o + lv A + lvP r) B ↔ c ∈ ar (o + lv A + lvP r) B') := by
        intro c hc
        constructor
        · intro hm
          have h1 := (hag _ hc).1 (mem_up.2 (.inr (.inl ⟨c, hm, rfl⟩)))
          obtain ⟨a, ha, e⟩ := pb'.2.2.2 _ _ _ h1 (by simp only [lvU]; rw [← c1]; exact (ar_bd hw vB hm).1)
          have := cB_inj hinj (a := a) (b := c) e
          subst this; simp only [lvU] at ha; rwa [← c1] at ha
        · intro hm
          have h1 := (hag _ hc).2 (mem_up.2 (.inr (.inl ⟨c, by rw [← c1]; exact hm, rfl⟩)))
          obtain ⟨a, ha, e⟩ := pb.2.2.2 _ _ _ h1 (by simp only [lvU]; exact (ar_bd hw vB' hm).1)
          have := cB_inj hinj (a := a) (b := c) e
          subst this; exact ha
      obtain rfl : B = B' := uniq hw hκ vB vB' g2 g2' lB c2 nB nB' agB
      have hpr : ((tlP r).map idx).Perm ((tlP r').map idx) := by
        rw [tlP_mk] at hp
        simp only [tlP, tlU, List.map_cons, List.map_append] at hp
        exact (List.perm_append_left_iff _).1 ((List.perm_append_left_iff _).1 ((List.perm_cons _).1 hp))
      have hKi' : ∀ s ∈ insert x (K ∪ (con A ∪ con B)), ∀ t ∈ insert x (K ∪ (con A ∪ con B)), idx s = idx t → s = t := by
        intro s hs t ht e
        rcases big_inj hw hidx _ o K hvv hn hK hKi s t _ ov hs ht e with ⟨_, _, _, hh⟩ | hh
        · cases hh
        · exact hh
      have agr : ∀ c, h c → (c ∈ DP sh (o + lv A) (insert x (K ∪ (con A ∪ con B))) r ↔ c ∈ DP sh (o + lv A) (insert x (K ∪ (con A ∪ con B))) r') := by
        have key : ∀ r r' : Pn S, VP w r → lvP r = lvP r' → ∀ c, c ∈ DP sh (o + lv A) (insert x (K ∪ (con A ∪ con B))) r → c ∈ DP sh o K (up x A r' B) →
            c ∈ DP sh (o + lv A) (insert x (K ∪ (con A ∪ con B))) r' := by
          intro r r' vr c1 c hc h2
          have h3 := pos_DP hw r _ _ vr c hc
          rcases mem_up.1 h2 with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | h2
          · have := ar_bd hw vA ha; simp only [cA, Pos] at h3; omega
          · have := ar_bd hw vB ha; simp only [cB, Pos] at h3; omega
          · simp only [Pos] at h3; omega
          · exact h2
        intro c hc
        constructor
        · intro hm; exact key r r' vr c1 c hm ((hag c hc).1 (mem_up.2 (.inr (.inr (.inr hm)))))
        · intro hm; exact key r' r vP' c1.symm c hm ((hag c hc).2 (mem_up.2 (.inr (.inr (.inr hm)))))
      have := ih r' _ _ vr vP' (nd_up hn) (nd_up hn') (DJ_up hn hK) (DJ_up hn' hK') hKi' hpr g4 g4' agr
      rw [this]; rfl
  | two x A f B =>
    intro p' o K hv hv' hn hn' hK hK' hKi hp hg hg' hag
    have e := rootE _ _ o K hv hv' hn hn' hK hK' hKi hp hg hg' hag
    obtain ⟨x', A', P', B', rfl⟩ := ex_mk p'
    rw [root_mk] at e
    obtain rfl : x = x' := e
    obtain rfl : A = A' := A_eq (P := zz f) hw hκ hv hv' hn hn' hp hg hg' hag
    have hvv := hv; have hvv' := hv'
    have pb := pos_big (sh := sh) (o := o) (K := K) (P := zz f) hw hv
    have pb' := pos_big (sh := sh) (o := o) (K := K) hw hv'
    obtain ⟨l1, lf, vA, vf, vB⟩ := hv
    rw [VP_mk] at hv'
    obtain ⟨l1', -, vB', vP'⟩ := hv'
    obtain ⟨g1, g2, g3, g4⟩ := hg
    have n0 := List.Nodup.of_map _ hn; have n0' := List.Nodup.of_map _ hn'
    have dB := B_disj (o := o) (P := zz f) n0 hK
    have dB' := B_disj (o := o) n0' hK'
    cases P' with
    | st r' =>
      exfalso
      rw [lenU_st] at l1'
      obtain ⟨-, g2', g3', g4'⟩ := hg'
      rcases g3' with g3' | ⟨hB, _⟩
      · exact noover ((hag _ g3').2 (mem_up.2 (.inr (.inr (.inl rfl)))))
      · subst hB; simp only [len] at l1'; omega
    | zz f' =>
      rw [lenU_zz] at l1'
      obtain ⟨lf', vf'⟩ := vP'
      have lB : len B = len B' := by omega
      obtain ⟨-, g2', g3', g4'⟩ := hg'
      have pf : 1 ≤ lv f := by have := len_le_lv w vf; omega
      have pf' : 1 ≤ lv f' := by have := len_le_lv w vf'; omega
      have hBB : B = nil ↔ B' = nil := by
        constructor <;> rintro rfl
        · exact eq_nil_of_len (by rw [← lB]; rfl)
        · exact eq_nil_of_len (by rw [lB]; rfl)
      -- the later ray is in the face if B is not empty
      have last : ∀ (f B : F S), len f = 1 → V w f → B ≠ nil →
          good (fun c => h (cF sh (o + lv A) (insert x (K ∪ (con A ∪ con B)) ∪ con f) c)) κ (B = nil) (κ x) (o + lv A) f →
          (h (Arc.ray (o + lv A) (insert x (K ∪ (con A ∪ con B)) ∪ con f)) ∨ (f = leaf nil ∧ B = nil ∧ pref x)) →
          ∃ C, Arc.ray (o + lv A + (lv f - 1)) C ∈ DP sh o K (two x A f B) ∧ h (Arc.ray (o + lv A + (lv f - 1)) C) ∧
            (con f ≠ ∅ → C = (insert x (K ∪ (con A ∪ con B)) ∪ con f).image (tw sh (con f))) := by
        intro f B lf vf hB g3 g4
        have g4 := g4.resolve_right (fun hh => hB hh.2.1)
        rcases shape hw lf vf with rfl | ⟨y, j, rfl, hj⟩
        · exact ⟨_, by simpa [lv] using mem_two.2 (.inr (.inr (.inl rfl))), by simpa [lv] using g4, fun hh => absurd rfl hh⟩
        · obtain ⟨g5, _, _⟩ := g3
          have g5 := g5.resolve_right (fun hh => hB hh.1)
          have e1 : cF sh (o + lv A) (insert x (K ∪ (con A ∪ con B)) ∪ con (node y j nil)) (o + lv A, o + lv A + lv j, insert y (con j)) =
              Arc.ray (o + lv A + (lv (node y j nil) - 1)) ((insert x (K ∪ (con A ∪ con B)) ∪ con (node y j nil)).image (tw sh (con (node y j nil)))) := by
            rw [cF, ite_eq_left rfl]
            simp only [lv, con_node, con_nil, Finset.union_empty, Arc.ray.injEq, and_true]; omega
          refine ⟨_, ?_, ?_, fun _ => rfl⟩
          · rw [← e1]; exact mem_two.2 (.inr (.inr (.inr ⟨_, by simp [ar], rfl⟩)))
          · rw [← e1]; exact g5
      have c1 : lv f = lv f' := by
        by_cases hB : B = nil
        · have hB' := hBB.1 hB
          have := lvP_congr hw hwi hvv hvv' hp
          rw [lvP_mk] at this
          simp only [lvP, lvU, hB, hB', lv] at this; omega
        · have hB' : B' ≠ nil := fun hh => hB (hBB.2 hh)
          obtain ⟨C, m1, m2, _⟩ := last f B lf vf hB g3 g4
          obtain ⟨C', m1', m2', _⟩ := last f' B' lf' vf' hB' g3' g4'
          have k1 := (pb'.2.1 _ _ ((hag _ m2).1 m1)).2
          have k2 := (pb.2.1 _ _ ((hag _ m2').2 m1')).2
          simp only [lvU] at k1 k2; omega
      have df : ∀ s ∈ con f, s ∉ insert x (K ∪ (con A ∪ con B)) := fun s hs hh => DJ_two hn hK s hh s (mem_con.1 hs) rfl
      have df' : ∀ s ∈ con f', s ∉ insert x (K ∪ (con A ∪ con B')) := fun s hs hh => DJ_two hn' hK' s hh s (mem_con.1 hs) rfl
      have ray1 : Arc.ray (o + lv A) (insert x (K ∪ (con A ∪ con B)) ∪ con f) ∈ DP sh o K (two x A f B) := mem_two.2 (.inr (.inr (.inl rfl)))
      have hTi : ∀ s ∈ insert x (K ∪ (con A ∪ con B)) ∪ con f, ∀ t ∈ insert x (K ∪ (con A ∪ con B)) ∪ con f, idx s = idx t → s = t := by
        intro s hs t ht e
        rcases big_inj hw hidx _ o K hvv hn hK hKi s t _ ray1 hs ht e with ⟨_, _, _, hh⟩ | hh
        · cases hh
        · exact hh
      have small : ∀ f : F S, len f = 1 → V w f → lv f = 1 → f = leaf nil := by
        intro f lf vf h1
        rcases shape hw lf vf with rfl | ⟨y, j, rfl, hj⟩
        · rfl
        · simp only [lv] at h1; omega
      by_cases hr : h (Arc.ray (o + lv A) (insert x (K ∪ (con A ∪ con B)) ∪ con f))
      · have c2 : insert x (K ∪ (con A ∪ con B)) ∪ con f = insert x (K ∪ (con A ∪ con B')) ∪ con f' := by
          rcases mem_two.1 ((hag _ hr).1 ray1) with ⟨a, _, e⟩ | ⟨a, _, e⟩ | e | ⟨a, ha, e⟩
          · cases e
          · cases e
          · simp only [Arc.ray.injEq] at e; exact e.2
          · have := ar_bd hw vf' ha
            rw [cF] at e; split_ifs at e with hh
            simp only [Arc.ray.injEq] at e; omega
        have c3 : con f = con f' := by
          by_cases hB : B = nil
          · have hB' := hBB.1 hB
            rw [hB, hB'] at c2
            rw [hB] at df; rw [hB'] at df'
            exact cancel df df' c2
          · have hB' : B' ≠ nil := fun hh => hB (hBB.2 hh)
            by_cases h1 : lv f = 1
            · rw [small f lf vf h1, small f' lf' vf' (by omega)]
            · obtain ⟨C, m1, m2, m3⟩ := last f B lf vf hB g3 g4
              have hne : con f ≠ ∅ := by
                rcases shape hw lf vf with rfl | ⟨y, j, rfl, hj⟩
                · exact absurd rfl h1
                · rw [con_node]; exact Finset.insert_ne_empty _ _
              rw [m3 hne] at m1 m2
              rcases mem_two.1 ((hag _ m2).1 m1) with ⟨a, _, e⟩ | ⟨a, _, e⟩ | e | ⟨a, ha, e⟩
              · cases e
              · cases e
              · simp only [Arc.ray.injEq] at e; omega
              · have b1 := ar_bd hw vf' ha
                rw [cF] at e; split_ifs at e with hh
                simp only [Arc.ray.injEq] at e
                have b2 : a.2.2 = con f' := by
                  rcases shape hw lf' vf' with rfl | ⟨y, j, rfl, hj⟩
                  · simp [ar] at ha
                  · simp only [ar, Finset.mem_insert, Finset.mem_union, Finset.notMem_empty, or_false] at ha
                    rcases ha with rfl | ha
                    · simp [con_node]
                    · have b3 := (ar_bd hw vf'.2.1 ha).2.2.2.2 (by have := vf'.1; have := hw y; omega)
                      simp only [lv] at c1; omega
                rw [b2, ← c2] at e
                exact (tw_inj hidx hsh hTi (by rw [c2]; exact Finset.subset_union_right) Finset.subset_union_right e.2).symm
        have c4 : con B = con B' := by
          have c5 : insert x (K ∪ (con A ∪ con B)) = insert x (K ∪ (con A ∪ con B')) := by
            rw [Finset.union_comm, Finset.union_comm _ (con f'), ← c3] at c2
            refine cancel (fun s hs hh => df s hh hs) (fun s hs hh => df' s (c3 ▸ hh) hs) c2
          rw [K_split, K_split] at c5
          exact cancel dB dB' c5
        have nB : (tl B).Nodup := by simp only [tlP, List.nodup_cons, List.nodup_append] at n0; exact n0.2.2.1.1
        have nB' : (tl B').Nodup := by rw [tlP_mk] at n0'; simp only [List.nodup_cons, List.nodup_append] at n0'; exact n0'.2.2.1.1
        have nf : (tl f).Nodup := by simp only [tlP, List.nodup_cons, List.nodup_append] at n0; exact n0.2.2.1.2.1
        have nf' : (tl f').Nodup := by rw [tlP_mk] at n0'; simp only [List.nodup_cons, List.nodup_append, tlU] at n0'; exact n0'.2.2.1.2.1
        rw [← c1] at g2'
        have agB : ∀ c, h (cB sh c) → (c ∈ ar (o + lv A + (lv f - 1)) B ↔ c ∈ ar (o + lv A + (lv f - 1)) B') := by
          intro c hc
          constructor
          · intro hm
            have h1 := (hag _ hc).1 (mem_two.2 (.inr (.inl ⟨c, hm, rfl⟩)))
            obtain ⟨a, ha, e⟩ := pb'.2.2.2 _ _ _ h1 (by simp only [lvU]; rw [← c1]; exact (ar_bd hw vB hm).1)
            have := cB_inj hinj (a := a) (b := c) e
            subst this; simp only [lvU] at ha; rwa [← c1] at ha
          · intro hm
            have h1 := (hag _ hc).2 (mem_two.2 (.inr (.inl ⟨c, by rw [← c1]; exact hm, rfl⟩)))
            obtain ⟨a, ha, e⟩ := pb.2.2.2 _ _ _ h1 (by simp only [lvU]; exact (ar_bd hw vB' hm).1)
            have := cB_inj hinj (a := a) (b := c) e
            subst this; exact ha
        obtain rfl : B = B' := uniq hw hκ vB vB' g2 g2' lB c4 nB nB' agB
        have key : ∀ f f' : F S, V w f → V w f' → lv f = lv f' → con f = con f' → (∀ s ∈ insert x (K ∪ (con A ∪ con B)) ∪ con f, ∀ t ∈ insert x (K ∪ (con A ∪ con B)) ∪ con f, idx s = idx t → s = t) →
            ∀ c ∈ ar (o + lv A) f, cF sh (o + lv A) (insert x (K ∪ (con A ∪ con B)) ∪ con f) c ∈ DP sh o K (two x A f' B) → c ∈ ar (o + lv A) f' := by
          intro f f' vf vf' c1 c3 hTi c hc hm
          have b1 := ar_bd hw vf hc
          rcases mem_two.1 hm with ⟨a, ha, e⟩ | ⟨a, ha, e⟩ | e | ⟨a, ha, e⟩
          · have b2 := ar_bd hw vA ha
            rw [cF] at e; split_ifs at e
            · cases e
            · simp only [cA, Arc.cut.injEq] at e; omega
          · have b2 := ar_bd hw vB ha
            rw [cF] at e; split_ifs at e
            · cases e
            · simp only [cB, Arc.cut.injEq] at e; omega
          · rw [cF] at e; split_ifs at e
            simp only [Arc.ray.injEq] at e; omega
          · have b2 := ar_bd hw vf' ha
            rw [← c3] at e
            have := cF_inj hidx hsh hinj hTi ⟨b2.1, b2.2.2.1, by rw [c3]; exact b2.2.2.2.1.trans Finset.subset_union_right⟩
              ⟨b1.1, b1.2.2.1, b1.2.2.2.1.trans Finset.subset_union_right⟩ e
            rw [← this]; exact ha
        rw [← c3] at g3'
        have agf : ∀ c, h (cF sh (o + lv A) (insert x (K ∪ (con A ∪ con B)) ∪ con f) c) → (c ∈ ar (o + lv A) f ↔ c ∈ ar (o + lv A) f') := by
          intro c hc
          constructor
          · intro hm; exact key f f' vf vf' c1 c3 hTi c hm ((hag _ hc).1 (mem_two.2 (.inr (.inr (.inr ⟨c, hm, rfl⟩)))))
          · intro hm
            have := (hag _ hc).2 (mem_two.2 (.inr (.inr (.inr ⟨c, hm, by rw [← c3]⟩))))
            rw [c3] at this hTi
            exact key f' f vf' vf c1.symm c3.symm hTi c hm this
        obtain rfl : f = f' := uniq hw hκ vf vf' g3 g3' (by omega) c3 nf nf' agf
        rfl
      · obtain ⟨rfl, hB, _⟩ := g4.resolve_left hr
        obtain rfl := hB
        obtain rfl := hBB.1 rfl
        obtain rfl := small f' lf' vf' (by rw [← c1]; rfl)
        rfl

theorem good_all {h : ℕ × ℕ × Finset S → Prop} (k : F S) : ∀ (o q : ℕ), (∀ c ∈ ar o k, h c) → good h κ True q o k → good h κ False q o k := by
  induction k with
  | nil => intro _ _ _ _; trivial
  | leaf r ih => intro o q hh hg; exact ih _ _ hh hg
  | node y j r _ ih =>
    intro o q hh ⟨h1, h2, h3⟩
    exact ⟨.inl (hh _ (by simp [ar])), h2, ih _ _ (fun c hc => hh c (by simp [ar, hc])) h3⟩

theorem good_of_all {h : ℕ × ℕ × Finset S → Prop} (k : F S) : ∀ (L : Prop) (o q : ℕ), (∀ c ∈ ar o k, h c) → good h κ L q o k := by
  induction k with
  | nil => intro _ _ _ _; trivial
  | leaf r ih => intro L o q hh; exact ih _ _ _ hh
  | node y j r ihj ihr =>
    intro L o q hh
    exact ⟨.inl (hh _ (by simp [ar])), ihj _ _ _ (fun c hc => hh c (by simp [ar, hc])), ihr _ _ _ (fun c hc => hh c (by simp [ar, hc]))⟩

theorem goodP_all (p : Pn S) : ∀ (o : ℕ) (K : Finset S), (∀ c ∈ DP sh o K p, h c) → goodP sh κ pref h o K p := by
  induction p with
  | up x A r B ih =>
    intro o K hh
    exact ⟨good_of_all _ _ _ _ (fun c hc => hh _ (mem_up.2 (.inl ⟨c, hc, rfl⟩))), good_of_all _ _ _ _ (fun c hc => hh _ (mem_up.2 (.inr (.inl ⟨c, hc, rfl⟩)))),
      .inl (hh _ (mem_up.2 (.inr (.inr (.inl rfl))))), ih _ _ (fun c hc => hh _ (mem_up.2 (.inr (.inr (.inr hc)))))⟩
  | two x A f B =>
    intro o K hh
    exact ⟨good_of_all _ _ _ _ (fun c hc => hh _ (mem_two.2 (.inl ⟨c, hc, rfl⟩))), good_of_all _ _ _ _ (fun c hc => hh _ (mem_two.2 (.inr (.inl ⟨c, hc, rfl⟩)))),
      good_of_all _ _ _ _ (fun c hc => hh _ (mem_two.2 (.inr (.inr (.inr ⟨c, hc, rfl⟩))))), .inl (hh _ (mem_two.2 (.inr (.inr (.inl rfl)))))⟩

theorem card_DP (hw : ∀ s, 1 ≤ w s) (hidx : ∀ s, idx (sh s) = idx s) (hsh : ∀ s, sh s ≠ s) (hinj : Function.Injective sh) (p : Pn S) :
    ∀ (o : ℕ) (K : Finset S), VP w p → ((tlP p).map idx).Nodup → DJ idx K (tlP p) → (∀ s ∈ K, ∀ t ∈ K, idx s = idx t → s = t) →
      (DP sh o K p).card = (tlP p).length := by
  have cAB : ∀ {o1 o2 : ℕ} {A B : F S}, V w A → V w B → o1 + lv A ≤ o2 → Disjoint ((ar o1 A).image cA) ((ar o2 B).image (cB sh)) := by
    intro o1 o2 A B vA vB hle
    rw [Finset.disjoint_left]; intro c hc hc'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨b, hb, e⟩ := Finset.mem_image.1 hc'
    have b1 := ar_bd hw vA ha; have b2 := ar_bd hw vB hb
    simp only [cA, cB, Arc.cut.injEq] at e; omega
  induction p with
  | up x A r B ih =>
    intro o K hv hn hK hKi
    have hvv := hv
    obtain ⟨l1, vA, vB, vr⟩ := hv
    have ov : Arc.over (o + lv A) (o + lv A + lvP r) (insert x (K ∪ (con A ∪ con B))) ∈ DP sh o K (up x A r B) := mem_up.2 (.inr (.inr (.inl rfl)))
    have hKi' : ∀ s ∈ insert x (K ∪ (con A ∪ con B)), ∀ t ∈ insert x (K ∪ (con A ∪ con B)), idx s = idx t → s = t := by
      intro s hs t ht e
      rcases big_inj hw hidx _ o K hvv hn hK hKi s t _ ov hs ht e with ⟨_, _, _, hh⟩ | hh
      · cases hh
      · exact hh
    have IH := ih (o + lv A) _ vr (nd_up hn) (DJ_up hn hK) hKi'
    have pr := pos_DP (sh := sh) hw r (o + lv A) (insert x (K ∪ (con A ∪ con B))) vr
    rw [DP, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_insert_of_notMem, IH, Finset.card_image_of_injective _ (fun _ _ e => cA_inj e),
      Finset.card_image_of_injective _ (fun _ _ e => cB_inj hinj e), card_ar hw vA, card_ar hw vB]
    · simp only [tlP, List.length_cons, List.length_append]; omega
    · intro hc; have := pr _ hc; simp only [Pos] at this; omega
    · rw [Finset.disjoint_left]; intro c hc hc'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hc
      have b2 := ar_bd hw vB hb
      rcases Finset.mem_insert.1 hc' with e | hc'
      · cases e
      · have := pr _ hc'; simp only [cB, Pos] at this; omega
    · rw [Finset.disjoint_union_right]
      refine ⟨cAB vA vB (by omega), ?_⟩
      rw [Finset.disjoint_left]; intro c hc hc'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hc
      have b2 := ar_bd hw vA hb
      rcases Finset.mem_insert.1 hc' with e | hc'
      · cases e
      · have := pr _ hc'; simp only [cA, Pos] at this; omega
  | two x A f B =>
    intro o K hv hn hK hKi
    have hvv := hv
    obtain ⟨l1, lf, vA, vf, vB⟩ := hv
    have ray1 : Arc.ray (o + lv A) (insert x (K ∪ (con A ∪ con B)) ∪ con f) ∈ DP sh o K (two x A f B) := mem_two.2 (.inr (.inr (.inl rfl)))
    have hTi : ∀ s ∈ insert x (K ∪ (con A ∪ con B)) ∪ con f, ∀ t ∈ insert x (K ∪ (con A ∪ con B)) ∪ con f, idx s = idx t → s = t := by
      intro s hs t ht e
      rcases big_inj hw hidx _ o K hvv hn hK hKi s t _ ray1 hs ht e with ⟨_, _, _, hh⟩ | hh
      · cases hh
      · exact hh
    have hin : Set.InjOn (cF sh (o + lv A) (insert x (K ∪ (con A ∪ con B)) ∪ con f)) (ar (o + lv A) f : Set (ℕ × ℕ × Finset S)) := by
      intro a ha b hb e
      have b1 := ar_bd hw vf (Finset.mem_coe.1 ha); have b2 := ar_bd hw vf (Finset.mem_coe.1 hb)
      exact cF_inj hidx hsh hinj hTi ⟨b1.1, b1.2.2.1, b1.2.2.2.1.trans Finset.subset_union_right⟩ ⟨b2.1, b2.2.2.1, b2.2.2.2.1.trans Finset.subset_union_right⟩ e
    have pr : ∀ c ∈ (ar (o + lv A) f).image (cF sh (o + lv A) (insert x (K ∪ (con A ∪ con B)) ∪ con f)), Pos (o + lv A) (lv f - 1) c := by
      intro c hc
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
      exact pos_cF hw vf ha
    rw [DP, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_insert_of_notMem, Finset.card_image_of_injOn hin, Finset.card_image_of_injective _ (fun _ _ e => cA_inj e),
      Finset.card_image_of_injective _ (fun _ _ e => cB_inj hinj e), card_ar hw vA, card_ar hw vB, card_ar hw vf]
    · simp only [tlP, List.length_cons, List.length_append]; omega
    · intro hc
      obtain ⟨a, ha, e⟩ := Finset.mem_image.1 hc
      have := ar_bd hw vf ha
      rw [cF] at e; split_ifs at e
      simp only [Arc.ray.injEq] at e; omega
    · rw [Finset.disjoint_left]; intro c hc hc'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hc
      have b2 := ar_bd hw vB hb
      rcases Finset.mem_insert.1 hc' with e | hc'
      · cases e
      · have := pr _ hc'; simp only [cB, Pos] at this; omega
    · rw [Finset.disjoint_union_right]
      refine ⟨cAB vA vB (by omega), ?_⟩
      rw [Finset.disjoint_left]; intro c hc hc'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hc
      have b2 := ar_bd hw vA hb
      rcases Finset.mem_insert.1 hc' with e | hc'
      · cases e
      · have := pr _ hc'; simp only [cA, Pos] at this; omega

/-- all diagonals with places at most `N` -/
def allArcs [Fintype S] (N : ℕ) : Finset (Arc S) :=
  ((Finset.range (N + 1) ×ˢ (Finset.range (N + 1) ×ˢ (Finset.univ : Finset (Finset S)))).image (fun c => Arc.cut c.1 c.2.1 c.2.2)) ∪
  (((Finset.range (N + 1) ×ˢ (Finset.range (N + 1) ×ˢ (Finset.univ : Finset (Finset S)))).image (fun c => Arc.over c.1 c.2.1 c.2.2)) ∪
  ((Finset.range (N + 1) ×ˢ (Finset.univ : Finset (Finset S))).image (fun c => Arc.ray c.1 c.2)))

theorem mem_all [Fintype S] {N l : ℕ} (hl : l ≤ N) {c : Arc S} (hc : Pos 0 l c) : c ∈ allArcs N := by
  simp only [allArcs, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
  rcases c with ⟨lo, hi, C⟩ | ⟨lo, hi, C⟩ | ⟨g, C⟩
  · simp only [Pos] at hc; exact .inl ⟨(lo, hi, C), ⟨by simp only; omega, by simp only; omega⟩, rfl⟩
  · simp only [Pos] at hc; exact .inr (.inl ⟨(lo, hi, C), ⟨by simp only; omega, by simp only; omega⟩, rfl⟩)
  · simp only [Pos] at hc; exact .inr (.inr ⟨(g, C), by simp only; omega, rfl⟩)

/-- `n` boundary edges -/
def lvs : ℕ → F S
  | 0 => nil
  | n + 1 => leaf (lvs n)
/-- a tiling with the given tiles, one inside the other -/
def chain (w : S → ℕ) : S → List S → Pn S
  | x, [] => two x (lvs (w x - 1)) (leaf nil) nil
  | x, y :: l => up x (lvs (w x)) (chain w y l) nil
omit [DecidableEq S] in
theorem lvs_ok (n : ℕ) : len (lvs n : F S) = n ∧ V w (lvs n) ∧ tl (lvs n : F S) = [] := by
  induction n with
  | zero => exact ⟨rfl, trivial, rfl⟩
  | succ n ih => exact ⟨by simp [lvs, len, ih.1], ih.2.1, ih.2.2⟩
omit [DecidableEq S] in
theorem chain_ok (hw : ∀ s, 1 ≤ w s) (l : List S) : ∀ x, VP w (chain w x l) ∧ tlP (chain w x l) = x :: l := by
  induction l with
  | nil =>
    intro x
    have h1 := lvs_ok (S := S) (w := w) (w x - 1); have := hw x
    exact ⟨⟨by rw [h1.1]; simp only [len]; omega, rfl, h1.2.1, trivial, trivial⟩, by simp [chain, tlP, h1.2.2, tl]⟩
  | cons y l ih =>
    intro x
    have h1 := lvs_ok (S := S) (w := w) (w x)
    exact ⟨⟨by rw [h1.1]; simp [len], h1.2.1, trivial, (ih y).1⟩, by simp [chain, tlP, h1.2.2, tl, (ih y).2]⟩
end uniqueness

/-! ### The ordering criterion -/
section criterion
open F1 SHL

/-- If for each face `H` two different facets that contain `H` cannot both be without an earlier neighbour that contains `H`
(earlier: smaller key), then the complex is shellable. -/
theorem crit {V : Type} [LinearOrder V] (K : Finset (Finset V)) (Φ : Finset (Finset V)) (hne : Φ.Nonempty)
    (hK : ∀ s, s ∈ K ↔ ∃ f ∈ Φ, s ⊆ f) (t : ℕ) (hc : ∀ f ∈ Φ, f.card = t) (key : Finset V → List ℕ)
    (H1 : ∀ (H : Finset V), ∀ f ∈ Φ, ∀ g ∈ Φ, H ⊆ f → H ⊆ g → f ≠ g →
      (∃ f' ∈ Φ, H ⊆ f' ∧ key f' < key f ∧ ∃ x ∈ f, ∀ c ∈ f, c ≠ x → c ∈ f') ∨
      (∃ g' ∈ Φ, H ⊆ g' ∧ key g' < key g ∧ ∃ x ∈ g, ∀ c ∈ g, c ≠ x → c ∈ g')) :
    Shellable K ∧ dim K = (t : ℤ) - 1 := by
  have hdim : dim K = (t : ℤ) - 1 := by
    have : K.sup Finset.card = t := by
      apply le_antisymm
      · apply Finset.sup_le; intro s hs
        obtain ⟨f, hf, hsf⟩ := (hK s).1 hs
        rw [← hc f hf]; exact Finset.card_le_card hsf
      · obtain ⟨f, hf⟩ := hne
        rw [← hc f hf]; exact Finset.le_sup (f := Finset.card) ((hK f).2 ⟨f, hf, subset_rfl⟩)
    rw [dim, this]
  refine ⟨?_, hdim⟩
  let e0 : Fin Φ.card ≃ Φ := Φ.equivFin.symm
  let σ := Tuple.sort (fun i => key (e0 i).1)
  have hmono : Monotone (fun i => key (e0 (σ i)).1) := Tuple.monotone_sort (fun i => key (e0 i).1)
  let G : Fin Φ.card → Finset V := fun i => (e0 (σ i)).1
  have Gm : ∀ i, G i ∈ Φ := fun i => (e0 (σ i)).2
  have Ginj : Function.Injective G := fun i j e => σ.injective (e0.injective (Subtype.ext e))
  have Gsurj : ∀ f ∈ Φ, ∃ i, G i = f := fun f hf => ⟨σ.symm (e0.symm ⟨f, hf⟩), by simp [G]⟩
  have hpos : 0 < Φ.card := Finset.card_pos.2 hne
  have core : ∀ i j : Fin Φ.card, i < j → ∃ k < j, G i ∩ G j ⊆ G k ∧ ∃ x ∈ G j, G k ∩ G j = (G j).erase x := by
    intro i j hij
    classical
    have ex : ∃ m : Fin Φ.card, G i ∩ G j ⊆ G m := ⟨i, Finset.inter_subset_left⟩
    obtain ⟨m, hm, hmin⟩ : ∃ m : Fin Φ.card, G i ∩ G j ⊆ G m ∧ ∀ m' < m, ¬ G i ∩ G j ⊆ G m' := by
      have wf : WellFounded ((· < ·) : Fin Φ.card → Fin Φ.card → Prop) := wellFounded_lt
      exact WellFounded.has_min wf {m | G i ∩ G j ⊆ G m} ex |>.imp fun m hm => ⟨hm.1, fun m' h1 h2 => hm.2 m' h2 h1⟩
    have hmi : m ≤ i := by by_contra hh; exact hmin i (not_le.1 hh) Finset.inter_subset_left
    have hmj : m < j := lt_of_le_of_lt hmi hij
    rcases H1 (G i ∩ G j) (G m) (Gm m) (G j) (Gm j) hm Finset.inter_subset_right (fun e => absurd (Ginj e) (ne_of_lt hmj)) with
      ⟨f', h1, h2, h3, _⟩ | ⟨f', h1, h2, h3, x, h4, h5⟩
    · exfalso
      obtain ⟨k, rfl⟩ := Gsurj f' h1
      have : k < m := by by_contra hh; exact absurd (hmono (not_lt.1 hh)) (not_le.2 h3)
      exact hmin k this h2
    · obtain ⟨k, rfl⟩ := Gsurj f' h1
      have hkj : k < j := by by_contra hh; exact absurd (hmono (not_lt.1 hh)) (not_le.2 h3)
      refine ⟨k, hkj, h2, x, h4, ?_⟩
      have hx : x ∉ G k := by
        intro hx
        have hsub : G j ⊆ G k := by
          intro c hcm
          by_cases hcx : c = x
          · rw [hcx]; exact hx
          · exact h5 c hcm hcx
        have := Finset.eq_of_subset_of_card_le hsub (by rw [hc _ (Gm j), hc _ (Gm k)])
        exact absurd (Ginj this) (ne_of_gt hkj)
      ext c
      simp only [Finset.mem_inter, Finset.mem_erase]
      constructor
      · rintro ⟨a1, a2⟩; exact ⟨fun e => hx (e ▸ a1), a2⟩
      · rintro ⟨a1, a2⟩; exact ⟨h5 c a2 a1, a2⟩
  refine ⟨Φ.card, fun i => if hi : i < Φ.card then G ⟨i, hi⟩ else ∅, hpos, ?_, ?_, ?_⟩
  · intro s; rw [hK]
    constructor
    · rintro ⟨f, hf, hsf⟩
      obtain ⟨i, rfl⟩ := Gsurj f hf
      exact ⟨i.1, i.2, by simpa [i.2] using hsf⟩
    · rintro ⟨i, hi, hs⟩
      simp only [dite_eq_left hi] at hs
      exact ⟨_, Gm ⟨i, hi⟩, hs⟩
  · intro i hi
    simp only [dite_eq_left hi]; rw [hc _ (Gm _), hdim]; ring
  · intro i j hij hj
    have hi : i < Φ.card := lt_trans hij hj
    obtain ⟨k, hk, h1, h2⟩ := core ⟨i, hi⟩ ⟨j, hj⟩ hij
    simp only [dite_eq_left hi, dite_eq_left hj]
    refine ⟨fun e => absurd (Fin.mk.inj_iff.1 (Ginj e)) (ne_of_lt hij), k.1, hk, ?_⟩
    simp only [dite_eq_left k.2]
    exact ⟨h1, h2⟩
end criterion

/-! ### The theorem -/
section final
open F1 SHL
theorem punct : PUNCT := by
  intro t a e ht ha he
  have : NeZero e := ⟨by omega⟩
  have : Fact (1 < e) := ⟨by omega⟩
  let w : Fin t × ZMod e → ℕ := fun s => a s.1
  let κ : Fin t × ZMod e → ℕ := fun s => s.1.1 + t * s.2.val
  let pref : Fin t × ZMod e → Prop := fun s => s.2 = 0
  have hw : ∀ s, 1 ≤ w s := fun s => ha _
  have hidx : ∀ s : Fin t × ZMod e, Prod.fst (turn e s) = Prod.fst s := fun s => rfl
  have hwi : ∀ s s' : Fin t × ZMod e, Prod.fst s = Prod.fst s' → w s = w s' := fun s s' h => by simp only [w, h]
  have hκ : Function.Injective κ := by
    intro s s' h
    simp only [κ] at h
    have h1 := s.1.2; have h2 := s'.1.2
    have m1 : (s.1.1 + t * s.2.val) % t = s.1.1 := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
    have m2 : (s'.1.1 + t * s'.2.val) % t = s'.1.1 := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
    have e1 : s.1.1 = s'.1.1 := by rw [← m1, ← m2, h]
    have e2 : s.2.val = s'.2.val := by
      have : t * s.2.val = t * s'.2.val := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    exact Prod.ext (Fin.ext e1) (ZMod.val_injective e e2)
  have hsh : ∀ s : Fin t × ZMod e, turn e s ≠ s := by
    intro s h
    have := congrArg Prod.snd h
    simp only [turn, add_eq_left] at this
    exact one_ne_zero this
  have hinj : Function.Injective (turn (t := t) e) := by
    intro s s' h
    simp only [turn, Prod.mk.injEq, add_left_inj] at h
    exact Prod.ext h.1 h.2
  have hpu : ∀ s s' : Fin t × ZMod e, Prod.fst s = Prod.fst s' → pref s → pref s' → s = s' := fun s s' h1 h2 h3 => Prod.ext h1 (h2.trans h3.symm)
  have hdown : ∀ s s' : Fin t × ZMod e, pref s → κ s' < κ s → pref s' := by
    intro s s' h1 h2
    simp only [pref] at h1 ⊢
    simp only [κ, h1, ZMod.val_zero, mul_zero, add_zero] at h2
    have h3 := s.1.2
    by_contra h4
    have h5 : 1 ≤ s'.2.val := Nat.one_le_iff_ne_zero.2 (fun h6 => h4 ((ZMod.val_eq_zero _).1 h6))
    have : t * 1 ≤ t * s'.2.val := Nat.mul_le_mul_left _ h5
    omega
  have hpref : ∀ s : Fin t × ZMod e, ¬ pref s → ∃ s0 : Fin t × ZMod e, Prod.fst s0 = Prod.fst s ∧ κ s0 < κ s := by
    intro s h1
    refine ⟨(s.1, 0), rfl, ?_⟩
    simp only [κ, ZMod.val_zero, mul_zero, add_zero]
    have h5 : 1 ≤ s.2.val := Nat.one_le_iff_ne_zero.2 (fun h6 => h1 ((ZMod.val_eq_zero _).1 h6))
    have : t * 1 ≤ t * s.2.val := Nat.mul_le_mul_left _ h5
    omega
  have nd : ∀ p, IsTiling a e p → ((tlP p).map Prod.fst).Nodup := fun p hp => hp.2.nodup_iff.2 (List.nodup_finRange t)
  have dj : ∀ p : Pn (Fin t × ZMod e), DJ Prod.fst (∅ : Finset (Fin t × ZMod e)) (tlP p) := fun p s hs => absurd hs (Finset.notMem_empty _)
  have ki : ∀ s ∈ (∅ : Finset (Fin t × ZMod e)), ∀ u ∈ (∅ : Finset (Fin t × ZMod e)), Prod.fst s = Prod.fst u → s = u := fun s hs => absurd hs (Finset.notMem_empty _)
  have hcard : ∀ p, IsTiling a e p → (data e p).card = t := by
    intro p hp
    rw [data, card_DP hw hidx hsh hinj p 0 ∅ hp.1 (nd p hp) (dj p) ki]
    have := hp.2.length_eq
    simpa using this
  have pq : ∀ p p', IsTiling a e p → IsTiling a e p' → ((tlP p).map Prod.fst).Perm ((tlP p').map Prod.fst) := fun p p' h1 h2 => h1.2.trans h2.2.symm
  have uq : ∀ (h : Arc (Fin t × ZMod e) → Prop) p p', IsTiling a e p → IsTiling a e p' → goodP (turn e) κ pref h 0 ∅ p → goodP (turn e) κ pref h 0 ∅ p' →
      (∀ c, h c → c ∈ data e p ∧ c ∈ data e p') → p = p' := by
    intro h p p' h1 h2 g1 g2 hag
    exact uniqP hw hκ hidx hwi hdown hsh hinj hpu p p' 0 ∅ h1.1 h2.1 (nd p h1) (nd p' h2) (dj p) (dj p') ki (pq p p' h1 h2) g1 g2
      (fun c hc => ⟨fun _ => (hag c hc).2, fun _ => (hag c hc).1⟩)
  have dinj : ∀ p p', IsTiling a e p → IsTiling a e p' → data e p = data e p' → p = p' := by
    intro p p' h1 h2 hd
    refine uq (fun c => c ∈ data e p) p p' h1 h2 (goodP_all p 0 ∅ (fun c hc => hc)) (goodP_all p' 0 ∅ (fun c hc => ?_)) (fun c hc => ⟨hc, hd ▸ hc⟩)
    show c ∈ data e p
    rw [hd]; exact hc
  obtain ⟨x0, l0, hl0⟩ : ∃ x0 l0, (List.finRange t).map (fun i => (i, (0 : ZMod e))) = x0 :: l0 := by
    cases hc : (List.finRange t).map (fun i => (i, (0 : ZMod e))) with
    | nil => have := congrArg List.length hc; simp at this; omega
    | cons x l => exact ⟨x, l, rfl⟩
  have hchain := chain_ok (w := w) hw l0 x0
  have hex : IsTiling a e (chain w x0 l0) := by
    refine ⟨hchain.1, ?_⟩
    rw [hchain.2, ← hl0, List.map_map]
    simp [Function.comp_def]
  -- finiteness
  have hlv : ∀ p, IsTiling a e p → lvP p = lvP (chain w x0 l0) := fun p hp => lvP_congr hw hwi hp.1 hex.1 (pq _ _ hp hex)
  have hsub : ∀ p, IsTiling a e p → data e p ⊆ allArcs (lvP (chain w x0 l0)) := by
    intro p hp c hc
    exact mem_all (le_of_eq (hlv p hp)) (pos_DP hw p 0 ∅ hp.1 c hc)
  let Φ : Finset (Finset (Arc (Fin t × ZMod e))) := by
    classical
    exact (allArcs (lvP (chain w x0 l0))).powerset.filter (fun s => ∃ p, IsTiling a e p ∧ data e p = s)
  have mΦ : ∀ s, s ∈ Φ ↔ ∃ p, IsTiling a e p ∧ data e p = s := by
    intro s
    simp only [Φ, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨by obtain ⟨p, hp, rfl⟩ := h; exact hsub p hp, h⟩⟩
  constructor
  · classical
    refine ⟨(allArcs (lvP (chain w x0 l0))).powerset.filter (fun s => ∃ p, IsTiling a e p ∧ s ⊆ data e p), fun s => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨by obtain ⟨p, hp, hs⟩ := h; exact hs.trans (hsub p hp), h⟩⟩
  · intro _ K hK
    classical
    let key : Finset (Arc (Fin t × ZMod e)) → List ℕ := fun s => if hs : ∃ p, IsTiling a e p ∧ data e p = s then rkP w κ hs.choose else []
    have hkey : ∀ p, IsTiling a e p → key (data e p) = rkP w κ p := by
      intro p hp
      have hs : ∃ p', IsTiling a e p' ∧ data e p' = data e p := ⟨p, hp, rfl⟩
      simp only [key]
      rw [dite_eq_left hs, dinj _ _ hs.choose_spec.1 hp hs.choose_spec.2]
    have imp : ∀ (H : Finset (Arc (Fin t × ZMod e))) p, IsTiling a e p → H ⊆ data e p → ¬ goodP (turn e) κ pref (fun c => c ∈ H) 0 ∅ p →
        ∃ f' ∈ Φ, H ⊆ f' ∧ key f' < key (data e p) ∧ ∃ x ∈ data e p, ∀ c ∈ data e p, c ≠ x → c ∈ f' := by
      intro H p hp hH hb
      obtain ⟨p', h1, h2, ⟨d, h3, h4, h5⟩, h6⟩ := improveP (idx := Prod.fst) hw hκ hidx hwi hpref p 0 ∅ hp.1 (nd p hp) (dj p) hb
      have hp' : IsTiling a e p' := ⟨h1, h2.trans hp.2⟩
      refine ⟨data e p', (mΦ _).2 ⟨p', hp', rfl⟩, fun c hc => h5 c (hH hc) (fun hcd => h4 (hcd ▸ hc)), ?_, d, h3, h5⟩
      rw [hkey p hp, hkey p' hp']; exact h6.lt
    have hS := crit K Φ ⟨_, (mΦ _).2 ⟨_, hex, rfl⟩⟩ (fun s => by
        rw [hK]; constructor
        · rintro ⟨p, hp, hs⟩; exact ⟨_, (mΦ _).2 ⟨p, hp, rfl⟩, hs⟩
        · rintro ⟨f, hf, hs⟩; obtain ⟨p, hp, rfl⟩ := (mΦ _).1 hf; exact ⟨p, hp, hs⟩) t
      (fun f hf => by obtain ⟨p, hp, rfl⟩ := (mΦ _).1 hf; exact hcard p hp) key (by
        intro H f hf g hg h1 h2 hne
        obtain ⟨p, hp, rfl⟩ := (mΦ _).1 hf
        obtain ⟨p', hp', rfl⟩ := (mΦ _).1 hg
        by_cases g1 : goodP (turn e) κ pref (fun c => c ∈ H) 0 ∅ p
        · by_cases g2 : goodP (turn e) κ pref (fun c => c ∈ H) 0 ∅ p'
          · exact absurd (congrArg (data e) (uq _ p p' hp hp' g1 g2 (fun c hc => ⟨h1 hc, h2 hc⟩))) hne
          · exact .inr (imp H p' hp' h2 g2)
        · exact .inl (imp H p hp h1 g1))
    exact ⟨hS.1, SHCM.unitProof_SHCM.{0, 0}.2.1 _ K hS.1, hS.2⟩
end final

end Pu

end L85Punct
