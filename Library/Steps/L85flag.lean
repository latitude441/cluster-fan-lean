/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.L85punct

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

namespace L85Flag

open L85Punct

variable {t : ℕ} (a : Fin t → ℕ) (e : ℕ)

/-- one phase less -/
def bk (s : Fin t × ZMod e) : Fin t × ZMod e := (s.1, s.2 - 1)

/-- the weight of a set of symbols: the sum of the weights of their tiles -/
def wt (C : Finset (Fin t × ZMod e)) : ℕ := ∑ s ∈ C, a s.1

/-- the indices that occur in a set of symbols -/
def ix (C : Finset (Fin t × ZMod e)) : Finset (Fin t) := C.image Prod.fst

/-- no index occurs twice -/
def Once (C : Finset (Fin t × ZMod e)) : Prop := ∀ s ∈ C, ∀ s' ∈ C, s.1 = s'.1 → s = s'

/-- the number of boundary edges of the polygon with the tiles of the index set `D` -/
def size (D : Finset (Fin t)) : ℕ := ∑ i ∈ D, a i

/-- A cut from `lo` to `hi` that does not go over the base has `1 +` (weight of its tiles) edges below it; a cut over the base goes from
`hi` over the base to `lo`, and has `lo + M - hi` edges below it; a ray carries each tile once. -/
def Valid (D : Finset (Fin t)) : Arc (Fin t × ZMod e) → Prop
  | .cut lo hi C => hi < size a D ∧ hi = lo + 1 + wt a e C ∧ C.Nonempty ∧ Once e C ∧ ix e C ⊆ D
  | .over lo hi C => lo ≤ hi ∧ hi < size a D ∧ lo + size a D = hi + 1 + wt a e C ∧ C.Nonempty ∧ Once e C ∧ ix e C ⊆ D
  | .ray g C => g < size a D ∧ Once e C ∧ ix e C = D

/-- from the ray `(g, R)` one gets to the ray `(g', R')`, `g ≤ g'`: some tiles, of total weight `g' - g`, get one more phase, the others keep it -/
def Step (g : ℕ) (R : Finset (Fin t × ZMod e)) (g' : ℕ) (R' : Finset (Fin t × ZMod e)) : Prop :=
  ∃ A ⊆ R, g' = g + wt a e A ∧ R' = R.image (tw (turn e) A)

/-- Two cuts: nested with nested sets of tiles, or side by side with different indices (the phases are read in the same lift; a cut
behind a cut over the base is read one turn later, so its phases are lowered by one). A cut and a ray: the tiles of the cut are among the tiles
of the ray. Two rays: `Step`. -/
def Fit : Arc (Fin t × ZMod e) → Arc (Fin t × ZMod e) → Prop
  | .cut lo hi C, .cut lo' hi' C' => (lo ≤ lo' ∧ hi' ≤ hi ∧ C' ⊆ C) ∨ (lo' ≤ lo ∧ hi ≤ hi' ∧ C ⊆ C') ∨
      ((hi ≤ lo' ∨ hi' ≤ lo) ∧ Disjoint (ix e C) (ix e C'))
  | .cut lo hi C, .over lo' hi' C' => (hi ≤ lo' ∧ C ⊆ C') ∨ (hi' ≤ lo ∧ C.image (bk e) ⊆ C') ∨ (lo' ≤ lo ∧ hi ≤ hi' ∧ Disjoint (ix e C) (ix e C'))
  | .over lo' hi' C', .cut lo hi C => (hi ≤ lo' ∧ C ⊆ C') ∨ (hi' ≤ lo ∧ C.image (bk e) ⊆ C') ∨ (lo' ≤ lo ∧ hi ≤ hi' ∧ Disjoint (ix e C) (ix e C'))
  | .over lo hi C, .over lo' hi' C' => (lo ≤ lo' ∧ hi' ≤ hi ∧ C ⊆ C') ∨ (lo' ≤ lo ∧ hi ≤ hi' ∧ C' ⊆ C)
  | .cut lo hi C, .ray g R => (hi ≤ g ∧ C ⊆ R) ∨ (g ≤ lo ∧ C.image (bk e) ⊆ R)
  | .ray g R, .cut lo hi C => (hi ≤ g ∧ C ⊆ R) ∨ (g ≤ lo ∧ C.image (bk e) ⊆ R)
  | .over lo hi C, .ray g R => lo ≤ g ∧ g ≤ hi ∧ C ⊆ R
  | .ray g R, .over lo hi C => lo ≤ g ∧ g ≤ hi ∧ C ⊆ R
  | .ray g R, .ray g' R' => Step a e g R g' R' ∨ Step a e g' R' g R

end L85Flag

namespace L85Flag

open L85Punct L85Punct.Pn F1 SHL

variable {t : ℕ} (a : Fin t → ℕ) (e : ℕ)

/-- For all `t`, all weights `a i ≥ 1` and all `e ≥ 2`: a set `s` of data lies in
the data of one tiling if and only if each datum in `s` is valid and any two of them fit. -/
def FLAG : Prop := ∀ (t : ℕ) (a : Fin t → ℕ) (e : ℕ), 1 ≤ t → (∀ i, 1 ≤ a i) → 2 ≤ e → ∀ s : Finset (Arc (Fin t × ZMod e)),
  (∃ p, IsTiling a e p ∧ s ⊆ data e p) ↔ (∀ c ∈ s, Valid a e Finset.univ c) ∧ ∀ c ∈ s, ∀ c' ∈ s, Fit a e c c'

/-- The sets of valid data that fit in pairs form a finite complex; it is pure and shellable, Cohen-Macaulay over `ℤ`, and of
dimension `t - 1`. -/
def FLAGCM : Prop := ∀ (t : ℕ) (a : Fin t → ℕ) (e : ℕ), 1 ≤ t → (∀ i, 1 ≤ a i) → 2 ≤ e →
  (∃ K : Finset (Finset (Arc (Fin t × ZMod e))), ∀ s, s ∈ K ↔ (∀ c ∈ s, Valid a e Finset.univ c) ∧ ∀ c ∈ s, ∀ c' ∈ s, Fit a e c c') ∧
  ∀ [LinearOrder (Arc (Fin t × ZMod e))] (K : Finset (Finset (Arc (Fin t × ZMod e)))),
    (∀ s, s ∈ K ↔ (∀ c ∈ s, Valid a e Finset.univ c) ∧ ∀ c ∈ s, ∀ c' ∈ s, Fit a e c c') → Shellable K ∧ IsCM K ∧ dim K = (t : ℤ) - 1

def UNIT_L85FLAG : Prop := FLAG ∧ FLAGCM

end L85Flag

namespace HXL85FLAG

open L85Punct L85Punct.F L85Punct.Pn L85Punct.Pu

variable {S : Type} [DecidableEq S]

/-! ### Inserting one tile that has one side other than boundary edges -/

/-- replace the boundary edge number `q` by the tile `y` with `w y + 1` boundary edges -/
def graft (w : S → ℕ) : F S → ℕ → S → F S
  | .nil, _, _ => .nil
  | .leaf r, 0, y => .node y (lvs (w y + 1)) r
  | .leaf r, q + 1, y => .leaf (graft w r q y)
  | .node z j r, q, y => if q < lv j then .node z (graft w j q y) r else .node z j (graft w r (q - lv j) y)

/-- the new place of a gap -/
def up1 (q d x : ℕ) : ℕ := if q < x then x + d else x

/-- the new data of a diagonal of a forest -/
def lam (w : S → ℕ) (q : ℕ) (y : S) (c : ℕ × ℕ × Finset S) : ℕ × ℕ × Finset S :=
  (up1 q (w y) c.1, up1 q (w y) c.2.1, if c.1 ≤ q ∧ q < c.2.1 then insert y c.2.2 else c.2.2)

variable {w : S → ℕ} (hw : ∀ s, 1 ≤ w s)

theorem lv_lvs (n : ℕ) : lv (lvs n : F S) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [lvs, lv, ih]

theorem con_lvs (n : ℕ) : con (lvs n : F S) = ∅ := by simp [con, (lvs_ok (S := S) (w := fun _ => 0) n).2.2]

theorem ar_lvs (n o : ℕ) : ar o (lvs n : F S) = ∅ := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih => simp [lvs, ar, ih]

theorem len_graft (k : F S) (q : ℕ) (y : S) : len (graft w k q y) = len k := by
  induction k generalizing q with
  | nil => rfl
  | leaf r ih => cases q <;> simp [graft, len, ih]
  | node z j r _ ihr => unfold graft; split_ifs <;> simp [len, ihr]

theorem V_graft (k : F S) (q : ℕ) (y : S) (hk : V w k) : V w (graft w k q y) := by
  induction k generalizing q with
  | nil => trivial
  | leaf r ih =>
    cases q with
    | zero => exact ⟨(lvs_ok (w := w) _).1, (lvs_ok _).2.1, hk⟩
    | succ q => exact ih q hk
  | node z j r ihj ihr =>
    obtain ⟨h1, h2, h3⟩ := hk
    unfold graft; split_ifs
    · exact ⟨by rw [len_graft]; exact h1, ihj q h2, h3⟩
    · exact ⟨h1, h2, ihr _ h3⟩

theorem tl_graft (k : F S) (q : ℕ) (y : S) (hq : q < lv k) : (tl (graft w k q y)).Perm (y :: tl k) := by
  induction k generalizing q with
  | nil => simp [lv] at hq
  | leaf r ih =>
    cases q with
    | zero => simp [graft, tl, (lvs_ok (S := S) (w := w) _).2.2]
    | succ q => exact ih q (by simp only [lv] at hq; omega)
  | node z j r ihj ihr =>
    unfold graft; split_ifs with h
    · simp only [tl]
      refine (List.Perm.cons z ((ihj q h).append_right _)).trans ?_
      simp only [List.cons_append]
      exact List.Perm.swap _ _ _
    · simp only [tl]
      refine (List.Perm.cons z ((ihr (q - lv j) (by simp only [lv] at hq; omega)).append_left _)).trans ?_
      exact (List.Perm.cons z List.perm_middle).trans (List.Perm.swap _ _ _)

theorem con_graft (k : F S) (q : ℕ) (y : S) (hq : q < lv k) : con (graft w k q y) = insert y (con k) := by
  ext s
  simp only [con, List.mem_toFinset, Finset.mem_insert, (tl_graft (w := w) k q y hq).mem_iff, List.mem_cons]

theorem lv_graft (k : F S) (q : ℕ) (y : S) (hq : q < lv k) : lv (graft w k q y) = lv k + w y := by
  induction k generalizing q with
  | nil => simp [lv] at hq
  | leaf r ih =>
    cases q with
    | zero => simp only [graft, lv, lv_lvs]; omega
    | succ q => simp only [graft, lv, ih q (by simp only [lv] at hq; omega)]; omega
  | node z j r ihj ihr =>
    unfold graft; split_ifs with h
    · simp only [lv, ihj q h]; omega
    · simp only [lv, ihr (q - lv j) (by simp only [lv] at hq; omega)]; omega

theorem ar_shift (k : F S) (o d : ℕ) : ar (o + d) k = (ar o k).image (fun c => (c.1 + d, c.2.1 + d, c.2.2)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, ar_succ, ih, Finset.image_image]
    exact Finset.image_congr fun c _ => rfl

include hw in
theorem ear_mem (k : F S) (q : ℕ) (y : S) (hq : q < lv k) (o : ℕ) : (o + q, o + q + w y + 1, ({y} : Finset S)) ∈ ar o (graft w k q y) := by
  induction k generalizing q o with
  | nil => simp [lv] at hq
  | leaf r ih =>
    cases q with
    | zero => simp [graft, ar, lv_lvs, con_lvs, ar_lvs]; left; omega
    | succ q =>
      have := ih q (by simp only [lv] at hq; omega) (o + 1)
      simp only [graft, ar]
      rwa [show o + 1 + q = o + (q + 1) by omega] at this
  | node z j r ihj ihr =>
    unfold graft; split_ifs with h
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (ihj q h o))
    · have := ihr (q - lv j) (by simp only [lv] at hq; omega) (o + lv j)
      rw [show o + lv j + (q - lv j) = o + q by omega] at this
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _ this)

include hw in
theorem ar_graft (k : F S) (hk : V w k) (q : ℕ) (y : S) (hq : q < lv k) (o : ℕ) {c : ℕ × ℕ × Finset S} (hc : c ∈ ar o k) :
    lam w (o + q) y c ∈ ar o (graft w k q y) := by
  induction k generalizing q o with
  | nil => simp [lv] at hq
  | leaf r ih =>
    have hb := ar_bd hw (o := o + 1) (show V w r from hk) (show c ∈ ar (o + 1) r from hc)
    cases q with
    | zero =>
      have e : lam w (o + 0) y c = (c.1 + w y, c.2.1 + w y, c.2.2) := by
        unfold lam up1
        rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
      rw [e]
      simp only [graft, ar, lv_lvs]
      refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
      rw [show o + (w y + 1) = o + 1 + w y by omega, ar_shift]
      exact Finset.mem_image.2 ⟨c, hc, rfl⟩
    | succ q =>
      have := ih hk q (by simp only [lv] at hq; omega) (o + 1) hc
      simp only [graft, ar]
      rwa [show o + 1 + q = o + (q + 1) by omega] at this
  | node z j r ihj ihr =>
    obtain ⟨h1, h2, h3⟩ := hk
    have lj := len_le_lv w h2
    simp only [ar, Finset.mem_insert, Finset.mem_union] at hc
    unfold graft; split_ifs with h
    · simp only [ar, Finset.mem_insert, Finset.mem_union, lv_graft j q y h, con_graft j q y h]
      rcases hc with rfl | hc | hc
      · left
        unfold lam up1
        simp only
        rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega), Finset.insert_comm]
        simp only [Prod.mk.injEq, and_true, true_and]; omega
      · exact .inr (.inl (ihj h2 q h o hc))
      · right; right
        have hb := ar_bd hw h3 hc
        have e : lam w (o + q) y c = (c.1 + w y, c.2.1 + w y, c.2.2) := by
          unfold lam up1
          rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
        rw [e, ← add_assoc, ar_shift]
        exact Finset.mem_image.2 ⟨c, hc, rfl⟩
    · simp only [ar, Finset.mem_insert, Finset.mem_union]
      have hq' : q - lv j < lv r := by simp only [lv] at hq; omega
      rcases hc with rfl | hc | hc
      · left
        unfold lam up1
        simp only
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      · right; left
        have hb := ar_bd hw h2 hc
        have e : lam w (o + q) y c = c := by
          unfold lam up1
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        rwa [e]
      · right; right
        have := ihr h3 (q - lv j) hq' (o + lv j) hc
        rwa [show o + lv j + (q - lv j) = o + q by omega] at this

/-! ### The same on tilings of the punctured polygon -/

variable (sh bk : S → S)

/-- insert the tile `y` at the boundary edge number `q` (not the base); `y` carries the phase it has when the edge is read between the gaps `0` and
`M - 1` -/
def graftP (w : S → ℕ) : Pn S → ℕ → S → Pn S
  | .up x A r B, q, y =>
    if q < lv A then .up x (graft w A q y) r B
    else if q < lv A + lvP r then .up x A (graftP w r (q - lv A) y) B
    else .up x A r (graft w B (q - lv A - lvP r) (bk y))
  | .two x A f B, q, y =>
    if q < lv A then .two x (graft w A q y) f B
    else if q < lv A + (lv f - 1) then .two x A (graft w f (q - lv A + 1) (bk y)) B
    else .two x A f (graft w B (q - lv A - (lv f - 1)) (bk y))

/-- the new data of a diagonal of a tiling -/
def lamP (w : S → ℕ) (q : ℕ) (y : S) : Arc S → Arc S
  | .cut lo hi C => .cut (up1 q (w y) lo) (up1 q (w y) hi) (if lo ≤ q ∧ q < hi then insert y C else C)
  | .over lo hi C => .over (up1 q (w y) lo) (up1 q (w y) hi) (if q < lo then insert y C else if hi ≤ q then insert (bk y) C else C)
  | .ray g C => .ray (up1 q (w y) g) (insert (if q < g then y else bk y) C)

/-- one more tile below the base -/
def addK (z : S) : Arc S → Arc S
  | .cut lo hi C => .cut lo hi C
  | .over lo hi C => .over lo hi (insert z C)
  | .ray g C => .ray g (insert z C)

variable {sh bk} {I : Type} {idx : S → I} (hidx : ∀ s, idx (sh s) = idx s) (hbs : ∀ s, sh (bk s) = s) (hws : ∀ s, w (bk s) = w s)

theorem tl_con {k : F S} {s : S} (h : s ∈ con k) : s ∈ tl k := mem_con.1 h

theorem ar_con (hw : ∀ s, 1 ≤ w s) {k : F S} (hk : V w k) {o : ℕ} {c : ℕ × ℕ × Finset S} (hc : c ∈ ar o k) : c.2.2 ⊆ con k := (ar_bd hw hk hc).2.2.2.1

theorem DP_addK (hw : ∀ s, 1 ≤ w s) (p : Pn S) : ∀ (o : ℕ) (K : Finset S) (z : S), VP w p → z ∉ tlP p → ∀ c ∈ DP sh o K p, addK z c ∈ DP sh o (insert z K) p := by
  induction p with
  | up x A r B ih =>
    rintro o K z ⟨hl, vA, vB, vr⟩ hz c hc
    simp only [tlP, List.mem_cons, List.mem_append, not_or] at hz
    have e : insert x (insert z K ∪ (con A ∪ con B)) = insert z (insert x (K ∪ (con A ∪ con B))) := by
      rw [Finset.insert_union, Finset.insert_comm]
    rw [mem_up, e]
    rcases mem_up.1 hc with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | hc
    · exact .inl ⟨a, ha, rfl⟩
    · exact .inr (.inl ⟨a, ha, rfl⟩)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (ih _ _ z vr hz.2.2.2 c hc)))
  | two x A f B =>
    rintro o K z ⟨hl, hf, vA, vf, vB⟩ hz c hc
    simp only [tlP, List.mem_cons, List.mem_append, not_or] at hz
    have e : insert x (insert z K ∪ (con A ∪ con B)) ∪ con f = insert z (insert x (K ∪ (con A ∪ con B)) ∪ con f) := by
      rw [Finset.insert_union z, Finset.insert_comm, Finset.insert_union z]
    rw [mem_two, e]
    rcases mem_two.1 hc with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | ⟨a, ha, rfl⟩
    · exact .inl ⟨a, ha, rfl⟩
    · exact .inr (.inl ⟨a, ha, rfl⟩)
    · exact .inr (.inr (.inl rfl))
    · refine .inr (.inr (.inr ⟨a, ha, ?_⟩))
      have hza : z ∉ a.2.2 := fun h => hz.2.2.2 (mem_con.1 (ar_con hw vf ha h))
      unfold cF
      split_ifs
      · rw [Finset.image_insert, show tw sh a.2.2 z = z from ite_eq_right hza]; rfl
      · rfl

/-- the gaps moved by `d` -/
def shP (d : ℕ) : Arc S → Arc S
  | .cut lo hi C => .cut (lo + d) (hi + d) C
  | .over lo hi C => .over (lo + d) (hi + d) C
  | .ray g C => .ray (g + d) C

theorem DP_shift (hw : ∀ s, 1 ≤ w s) (p : Pn S) : ∀ (o d : ℕ) (K : Finset S), VP w p → ∀ c ∈ DP sh o K p, shP d c ∈ DP sh (o + d) K p := by
  have hs : ∀ (k : F S) (o d : ℕ) (a : ℕ × ℕ × Finset S), a ∈ ar o k → (a.1 + d, a.2.1 + d, a.2.2) ∈ ar (o + d) k := fun k o d a ha => by
    rw [ar_shift]; exact Finset.mem_image.2 ⟨a, ha, rfl⟩
  induction p with
  | up x A r B ih =>
    rintro o d K ⟨hl, vA, vB, vr⟩ c hc
    rw [mem_up]
    rcases mem_up.1 hc with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | hc
    · exact .inl ⟨_, hs _ _ _ _ ha, rfl⟩
    · refine .inr (.inl ⟨(a.1 + d, a.2.1 + d, a.2.2), ?_, rfl⟩)
      rw [show o + d + lv A + lvP r = o + lv A + lvP r + d by omega]
      exact hs _ _ _ _ ha
    · refine .inr (.inr (.inl ?_))
      simp only [shP, Arc.over.injEq, and_true]; omega
    · refine .inr (.inr (.inr ?_))
      rw [show o + d + lv A = o + lv A + d by omega]
      exact ih _ _ _ vr c hc
  | two x A f B =>
    rintro o d K ⟨hl, hf, vA, vf, vB⟩ c hc
    rw [mem_two]
    rcases mem_two.1 hc with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | ⟨a, ha, rfl⟩
    · exact .inl ⟨_, hs _ _ _ _ ha, rfl⟩
    · refine .inr (.inl ⟨(a.1 + d, a.2.1 + d, a.2.2), ?_, rfl⟩)
      rw [show o + d + lv A + (lv f - 1) = o + lv A + (lv f - 1) + d by omega]
      exact hs _ _ _ _ ha
    · refine .inr (.inr (.inl ?_))
      simp only [shP, Arc.ray.injEq, and_true]; omega
    · refine .inr (.inr (.inr ⟨(a.1 + d, a.2.1 + d, a.2.2), ?_, ?_⟩))
      · rw [show o + d + lv A = o + lv A + d by omega]
        exact hs _ _ _ _ ha
      · have hb := ar_bd hw vf ha
        unfold cF
        by_cases h : a.1 = o + lv A
        · rw [ite_eq_left h, ite_eq_left (by simp only; omega)]
          simp only [shP, Arc.ray.injEq, and_true]; omega
        · rw [ite_eq_right h, ite_eq_right (by simp only; omega)]
          simp only [shP, Arc.cut.injEq, and_true]; omega

theorem cB_ins {q : ℕ} {y : S} {a : ℕ × ℕ × Finset S} (hbs : ∀ s, sh (bk s) = s) (hws : ∀ s, w (bk s) = w s) :
    cB sh (lam w q (bk y) a) = lamP bk w q y (cB sh a) := by
  unfold cB lam lamP
  simp only [hws]
  split_ifs
  · rw [Finset.image_insert, hbs]
  · rfl

include hws in
theorem lvP_graft (p : Pn S) : ∀ (q : ℕ) (y : S), VP w p → q < lvP p → lvP (graftP bk w p q y) = lvP p + w y := by
  induction p with
  | up x A r B ih =>
    rintro q y ⟨_, vA, vB, vr⟩ hq
    simp only [lvP] at hq
    unfold graftP
    split_ifs with h1 h2
    · simp only [lvP, lv_graft A q y h1]; omega
    · simp only [lvP, ih (q - lv A) y vr (by omega)]; omega
    · simp only [lvP, lv_graft B (q - lv A - lvP r) (bk y) (by omega), hws]; omega
  | two x A f B =>
    rintro q y ⟨_, hf, vA, vf, vB⟩ hq
    have hfl : 1 ≤ lv f := by have := len_le_lv w vf; omega
    simp only [lvP] at hq
    unfold graftP
    split_ifs with h1 h2
    · simp only [lvP, lv_graft A q y h1]; omega
    · simp only [lvP, lv_graft f (q - lv A + 1) (bk y) (by omega), hws]; omega
    · simp only [lvP, lv_graft B (q - lv A - (lv f - 1)) (bk y) (by omega), hws]; omega

theorem VP_graft (p : Pn S) : ∀ (q : ℕ) (y : S), VP w p → VP w (graftP bk w p q y) := by
  induction p with
  | up x A r B ih =>
    rintro q y ⟨h, vA, vB, vr⟩
    unfold graftP
    split_ifs with h1 h2
    · exact ⟨by rw [len_graft]; exact h, V_graft _ _ _ vA, vB, vr⟩
    · exact ⟨h, vA, vB, ih _ _ vr⟩
    · exact ⟨by rw [len_graft]; exact h, vA, V_graft _ _ _ vB, vr⟩
  | two x A f B =>
    rintro q y ⟨h, hf, vA, vf, vB⟩
    unfold graftP
    split_ifs with h1 h2
    · exact ⟨by rw [len_graft]; exact h, hf, V_graft _ _ _ vA, vf, vB⟩
    · exact ⟨h, by rw [len_graft]; exact hf, vA, V_graft _ _ _ vf, vB⟩
    · exact ⟨by rw [len_graft]; exact h, hf, vA, vf, V_graft _ _ _ vB⟩

theorem tlP_graft (p : Pn S) : ∀ (q : ℕ) (y : S), VP w p → q < lvP p →
    (tlP (graftP bk w p q y)).Perm (y :: tlP p) ∨ (tlP (graftP bk w p q y)).Perm (bk y :: tlP p) := by
  have mid : ∀ (x z : S) (l1 l1' l2 : List S), l1'.Perm (z :: l1) → (x :: (l1' ++ l2)).Perm (z :: x :: (l1 ++ l2)) := by
    intro x z l1 l1' l2 h
    exact (List.Perm.cons x (h.append_right l2)).trans (List.Perm.swap _ _ _)
  have mid2 : ∀ (x z : S) (l0 l1 l1' l2 : List S), l1'.Perm (z :: l1) → (x :: (l0 ++ (l1' ++ l2))).Perm (z :: x :: (l0 ++ (l1 ++ l2))) := by
    intro x z l0 l1 l1' l2 h
    refine (List.Perm.cons x ((h.append_right l2).append_left l0)).trans ?_
    exact (List.Perm.cons x List.perm_middle).trans (List.Perm.swap _ _ _)
  have mid3 : ∀ (x z : S) (l0 l1 l2 l2' : List S), l2'.Perm (z :: l2) → (x :: (l0 ++ (l1 ++ l2'))).Perm (z :: x :: (l0 ++ (l1 ++ l2))) := by
    intro x z l0 l1 l2 l2' h
    refine (List.Perm.cons x ((h.append_left l1).append_left l0)).trans ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact (List.Perm.cons x List.perm_middle).trans (List.Perm.swap _ _ _)
  induction p with
  | up x A r B ih =>
    rintro q y ⟨_, vA, vB, vr⟩ hq
    simp only [lvP] at hq
    unfold graftP
    split_ifs with h1 h2
    · exact .inl (mid _ _ _ _ _ (tl_graft A q y h1))
    · rcases ih (q - lv A) y vr (by omega) with h | h
      · exact .inl (mid3 _ _ _ _ _ _ h)
      · exact .inr (mid3 _ _ _ _ _ _ h)
    · exact .inr (mid2 _ _ _ _ _ _ (tl_graft B _ _ (by omega)))
  | two x A f B =>
    rintro q y ⟨_, hf, vA, vf, vB⟩ hq
    simp only [lvP] at hq
    unfold graftP
    split_ifs with h1 h2
    · exact .inl (mid _ _ _ _ _ (tl_graft A q y h1))
    · exact .inr (mid3 _ _ _ _ _ _ (tl_graft f _ _ (by omega)))
    · exact .inr (mid2 _ _ _ _ _ _ (tl_graft B _ _ (by omega)))

include hw hbs hws in
/-- the new diagonal is there -/
theorem ear_graft (p : Pn S) : ∀ (o q : ℕ) (K : Finset S) (y : S), VP w p → q < lvP p →
    Arc.cut (o + q) (o + q + w y + 1) {y} ∈ DP sh o K (graftP bk w p q y) := by
  have hB : ∀ (q d : ℕ) (y : S), cB sh (q, q + d + 1, {bk y}) = Arc.cut q (q + d + 1) {y} := by
    intro q d y; simp [cB, hbs]
  induction p with
  | up x A r B ih =>
    rintro o q K y ⟨_, vA, vB, vr⟩ hq
    simp only [lvP] at hq
    unfold graftP
    split_ifs with h1 h2
    · exact mem_up.2 (.inl ⟨_, ear_mem hw A q y h1 o, rfl⟩)
    · have := ih (o + lv A) (q - lv A) (insert x (K ∪ (con A ∪ con B))) y vr (by omega)
      rw [show o + lv A + (q - lv A) = o + q by omega] at this
      exact mem_up.2 (.inr (.inr (.inr this)))
    · refine mem_up.2 (.inr (.inl ⟨_, ear_mem hw B (q - lv A - lvP r) (bk y) (by omega) _, ?_⟩))
      rw [hB, hws, show o + lv A + lvP r + (q - lv A - lvP r) = o + q by omega]
  | two x A f B =>
    rintro o q K y ⟨_, hf, vA, vf, vB⟩ hq
    have hfl : 1 ≤ lv f := by have := len_le_lv w vf; omega
    simp only [lvP] at hq
    unfold graftP
    split_ifs with h1 h2
    · exact mem_two.2 (.inl ⟨_, ear_mem hw A q y h1 o, rfl⟩)
    · refine mem_two.2 (.inr (.inr (.inr ⟨_, ear_mem hw f (q - lv A + 1) (bk y) (by omega) _, ?_⟩)))
      unfold cF
      rw [ite_eq_right (by simp only; omega), Finset.image_singleton, hbs]
      simp only [Arc.cut.injEq, and_true, hws]; omega
    · refine mem_two.2 (.inr (.inl ⟨_, ear_mem hw B (q - lv A - (lv f - 1)) (bk y) (by omega) _, ?_⟩))
      rw [hB, hws, show o + lv A + (lv f - 1) + (q - lv A - (lv f - 1)) = o + q by omega]

include hw hbs hws in
theorem DP_graft (p : Pn S) : ∀ (o q : ℕ) (K : Finset S) (y : S), VP w p → q < lvP p → y ∉ tlP p → bk y ∉ tlP p → bk y ∉ K → ∀ c ∈ DP sh o K p,
    lamP bk w (o + q) y c ∈ DP sh o K (graftP bk w p q y) := by
  have hs : ∀ (k : F S) (o d : ℕ) (a : ℕ × ℕ × Finset S), a ∈ ar o k → (a.1 + d, a.2.1 + d, a.2.2) ∈ ar (o + d) k := fun k o d a ha => by
    rw [ar_shift]; exact Finset.mem_image.2 ⟨a, ha, rfl⟩
  have hlow : ∀ (Q : ℕ) (y : S) (a : ℕ × ℕ × Finset S), a.1 < a.2.1 → Q < a.1 → lam w Q y a = (a.1 + w y, a.2.1 + w y, a.2.2) := by
    intro Q y a h1 h2
    unfold lam up1
    rw [ite_eq_left h2, ite_eq_left (by omega), ite_eq_right (by omega)]
  have hhigh : ∀ (Q : ℕ) (y : S) (a : ℕ × ℕ × Finset S), a.1 < a.2.1 → a.2.1 ≤ Q → lam w Q y a = a := by
    intro Q y a h1 h2
    unfold lam up1
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hcA : ∀ Q y a, lamP bk w Q y (cA a) = cA (lam w Q y a) := fun Q y a => rfl
  -- a diagonal of an inner tiling when the new tile is before it or after it
  have hin1 : ∀ (Q : ℕ) (y : S) (c : Arc S) (o l : ℕ), Pos o l c → Q < o → lamP bk w Q y c = shP (w y) (addK y c) := by
    intro Q y c o l hc hQ
    cases c with
    | cut lo hi C =>
      simp only [Pos] at hc
      simp only [lamP, up1, shP, addK]
      rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
    | «over» lo hi C =>
      simp only [Pos] at hc
      simp only [lamP, up1, shP, addK]
      rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    | ray g C =>
      simp only [Pos] at hc
      simp only [lamP, up1, shP, addK]
      rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  have hin2 : ∀ (Q : ℕ) (y : S) (c : Arc S) (o l : ℕ), Pos o l c → o + l ≤ Q → lamP bk w Q y c = addK (bk y) c := by
    intro Q y c o l hc hQ
    cases c with
    | cut lo hi C =>
      simp only [Pos] at hc
      simp only [lamP, up1, addK]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    | «over» lo hi C =>
      simp only [Pos] at hc
      simp only [lamP, up1, addK]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    | ray g C =>
      simp only [Pos] at hc
      simp only [lamP, up1, addK]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  induction p with
  | up x A r B ih =>
    rintro o q K y ⟨hl, vA, vB, vr⟩ hq hy hby hyK c hc
    simp only [tlP, List.mem_cons, List.mem_append, not_or] at hy hby
    have pr := fun (K : Finset S) => pos_DP (sh := sh) hw r (o + lv A) K vr
    simp only [lvP] at hq
    unfold graftP
    split_ifs with h1 h2
    · rw [mem_up, lv_graft A q y h1, con_graft A q y h1]
      have e : insert x (K ∪ (insert y (con A) ∪ con B)) = insert y (insert x (K ∪ (con A ∪ con B))) := by
        ext s; simp only [Finset.mem_insert, Finset.mem_union]; tauto
      rw [e]
      rcases mem_up.1 hc with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | hc
      · exact .inl ⟨_, ar_graft hw A vA q y h1 o ha, rfl⟩
      · have hb := ar_bd hw vB ha
        refine .inr (.inl ⟨(a.1 + w y, a.2.1 + w y, a.2.2), ?_, ?_⟩)
        · rw [show o + (lv A + w y) + lvP r = o + lv A + lvP r + w y by omega]; exact hs _ _ _ _ ha
        · have := hlow (o + q) y (a.1, a.2.1, a.2.2.image sh) (by simp only; omega) (by simp only; omega)
          change _ = cA (lam w (o + q) y (a.1, a.2.1, a.2.2.image sh))
          rw [this]; rfl
      · refine .inr (.inr (.inl ?_))
        simp only [lamP, up1]
        rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
        simp only [Arc.over.injEq, and_true]; omega
      · refine .inr (.inr (.inr ?_))
        rw [hin1 _ _ _ _ _ (pr _ c hc) (by omega), show o + (lv A + w y) = o + lv A + w y by omega]
        exact DP_shift hw r _ _ _ vr _ (DP_addK hw r _ _ y vr hy.2.2.2 c hc)
    · have hq' : q - lv A < lvP r := by omega
      have el : lvP (graftP bk w r (q - lv A) y) = lvP r + w y := lvP_graft hws r _ y vr hq'
      rw [mem_up, el]
      rcases mem_up.1 hc with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | hc
      · have hb := ar_bd hw vA ha
        exact .inl ⟨a, ha, by rw [hcA, hhigh _ _ _ (by omega) (by omega)]⟩
      · have hb := ar_bd hw vB ha
        refine .inr (.inl ⟨(a.1 + w y, a.2.1 + w y, a.2.2), ?_, ?_⟩)
        · rw [show o + lv A + (lvP r + w y) = o + lv A + lvP r + w y by omega]; exact hs _ _ _ _ ha
        · have := hlow (o + q) y (a.1, a.2.1, a.2.2.image sh) (by simp only; omega) (by simp only; omega)
          change _ = cA (lam w (o + q) y (a.1, a.2.1, a.2.2.image sh))
          rw [this]; rfl
      · refine .inr (.inr (.inl ?_))
        simp only [lamP, up1]
        rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        simp only [Arc.over.injEq, and_true, true_and]; omega
      · refine .inr (.inr (.inr ?_))
        have := ih (o + lv A) (q - lv A) _ y vr hq' hy.2.2.2 hby.2.2.2 (by
          simp only [Finset.mem_insert, Finset.mem_union, mem_con, not_or]
          exact ⟨hby.1, hyK, hby.2.1, hby.2.2.1⟩) c hc
        rwa [show o + lv A + (q - lv A) = o + q by omega] at this
    · have hq' : q - lv A - lvP r < lv B := by omega
      rw [mem_up, con_graft B _ (bk y) hq']
      have e : insert x (K ∪ (con A ∪ insert (bk y) (con B))) = insert (bk y) (insert x (K ∪ (con A ∪ con B))) := by
        ext s; simp only [Finset.mem_insert, Finset.mem_union]; tauto
      rw [e]
      rcases mem_up.1 hc with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | hc
      · have hb := ar_bd hw vA ha
        exact .inl ⟨a, ha, by rw [hcA, hhigh _ _ _ (by omega) (by omega)]⟩
      · refine .inr (.inl ⟨_, ar_graft hw B vB _ (bk y) hq' _ ha, ?_⟩)
        rw [cB_ins hbs hws, show o + lv A + lvP r + (q - lv A - lvP r) = o + q by omega]
      · refine .inr (.inr (.inl ?_))
        simp only [lamP, up1]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      · refine .inr (.inr (.inr ?_))
        rw [hin2 _ _ _ _ _ (pr _ c hc) (by omega)]
        exact DP_addK hw r _ _ _ vr hby.2.2.2 c hc
  | two x A f B =>
    rintro o q K y ⟨hl, hf, vA, vf, vB⟩ hq hy hby hyK c hc
    simp only [tlP, List.mem_cons, List.mem_append, not_or] at hy hby
    simp only [lvP] at hq
    have hfl : 1 ≤ lv f := by have := len_le_lv w vf; omega
    -- the new data of the diagonals between the two rays when the set of all tiles gets one more tile
    have hF : ∀ (z : S) (T : Finset S) (a : ℕ × ℕ × Finset S) (o' : ℕ), a ∈ ar o' f → z ∉ tl f → cF sh o' (insert z T) a = addK z (cF sh o' T a) := by
      intro z T a o' ha hz
      have hza : z ∉ a.2.2 := fun h => hz (mem_con.1 (ar_con hw vf ha h))
      unfold cF
      split_ifs
      · rw [Finset.image_insert, show tw sh a.2.2 z = z from ite_eq_right hza]; rfl
      · rfl
    have hFs : ∀ (T : Finset S) (a : ℕ × ℕ × Finset S) (o' d : ℕ), a ∈ ar o' f → cF sh (o' + d) T (a.1 + d, a.2.1 + d, a.2.2) = shP d (cF sh o' T a) := by
      intro T a o' d ha
      have hb := ar_bd hw vf ha
      unfold cF
      by_cases h : a.1 = o'
      · rw [ite_eq_left h, ite_eq_left (by simp only; omega)]
        simp only [shP, Arc.ray.injEq, and_true]; omega
      · rw [ite_eq_right h, ite_eq_right (by simp only; omega)]
        simp only [shP, Arc.cut.injEq, and_true]; omega
    unfold graftP
    split_ifs with h1 h2
    · rw [mem_two, lv_graft A q y h1, con_graft A q y h1]
      have e : insert x (K ∪ (insert y (con A) ∪ con B)) ∪ con f = insert y (insert x (K ∪ (con A ∪ con B)) ∪ con f) := by
        ext s; simp only [Finset.mem_insert, Finset.mem_union]; tauto
      rw [e]
      rcases mem_two.1 hc with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | ⟨a, ha, rfl⟩
      · exact .inl ⟨_, ar_graft hw A vA q y h1 o ha, rfl⟩
      · have hb := ar_bd hw vB ha
        refine .inr (.inl ⟨(a.1 + w y, a.2.1 + w y, a.2.2), ?_, ?_⟩)
        · rw [show o + (lv A + w y) + (lv f - 1) = o + lv A + (lv f - 1) + w y by omega]; exact hs _ _ _ _ ha
        · have := hlow (o + q) y (a.1, a.2.1, a.2.2.image sh) (by simp only; omega) (by simp only; omega)
          change _ = cA (lam w (o + q) y (a.1, a.2.1, a.2.2.image sh))
          rw [this]; rfl
      · refine .inr (.inr (.inl ?_))
        simp only [lamP, up1]
        rw [ite_eq_left (by omega), ite_eq_left (by omega)]
        simp only [Arc.ray.injEq, and_true]; omega
      · refine .inr (.inr (.inr ⟨(a.1 + w y, a.2.1 + w y, a.2.2), ?_, ?_⟩))
        · rw [show o + (lv A + w y) = o + lv A + w y by omega]; exact hs _ _ _ _ ha
        · rw [hin1 _ _ _ _ _ (pos_cF hw vf ha) (by omega), show o + (lv A + w y) = o + lv A + w y by omega, hFs _ _ _ _ ha, hF _ _ _ _ ha hy.2.2.2]
    · have hq' : q - lv A + 1 < lv f := by omega
      rw [mem_two, lv_graft f _ (bk y) hq', con_graft f _ (bk y) hq', hws]
      rw [Finset.union_insert]
      rcases mem_two.1 hc with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | ⟨a, ha, rfl⟩
      · have hb := ar_bd hw vA ha
        exact .inl ⟨a, ha, by rw [hcA, hhigh _ _ _ (by omega) (by omega)]⟩
      · have hb := ar_bd hw vB ha
        refine .inr (.inl ⟨(a.1 + w y, a.2.1 + w y, a.2.2), ?_, ?_⟩)
        · rw [show o + lv A + (lv f + w y - 1) = o + lv A + (lv f - 1) + w y by omega]; exact hs _ _ _ _ ha
        · have := hlow (o + q) y (a.1, a.2.1, a.2.2.image sh) (by simp only; omega) (by simp only; omega)
          change _ = cA (lam w (o + q) y (a.1, a.2.1, a.2.2.image sh))
          rw [this]; rfl
      · refine .inr (.inr (.inl ?_))
        simp only [lamP, up1]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · have hb := ar_bd hw vf ha
        refine .inr (.inr (.inr ⟨_, ar_graft hw f vf _ (bk y) hq' _ ha, ?_⟩))
        have hza : bk y ∉ a.2.2 := fun h => hby.2.2.2 (mem_con.1 (ar_con hw vf ha h))
        rw [show o + lv A + (q - lv A + 1) = o + q + 1 by omega]
        have hT : bk y ∉ insert x (K ∪ (con A ∪ con B)) ∪ con f := by
          simp only [Finset.mem_insert, Finset.mem_union, mem_con, not_or]
          exact ⟨⟨hby.1, hyK, hby.2.1, hby.2.2.1⟩, hby.2.2.2⟩
        generalize insert x (K ∪ (con A ∪ con B)) ∪ con f = T at hT ⊢
        by_cases h : a.1 = o + lv A
        · have e1 : lam w (o + q + 1) (bk y) a = (a.1, up1 (o + q + 1) (w y) a.2.1, if o + q + 1 < a.2.1 then insert (bk y) a.2.2 else a.2.2) := by
            unfold lam
            rw [hws]
            simp only [Prod.mk.injEq]
            refine ⟨ite_eq_right (by omega), trivial, ?_⟩
            by_cases h3 : o + q + 1 < a.2.1
            · rw [ite_eq_left ⟨by omega, h3⟩, ite_eq_left h3]
            · rw [ite_eq_right (by omega), ite_eq_right h3]
          rw [e1]
          unfold cF
          rw [ite_eq_left h, ite_eq_left h]
          simp only [lamP]
          by_cases h3 : o + q + 1 < a.2.1
          · rw [ite_eq_left h3, ite_eq_left (by omega), Finset.image_insert]
            unfold up1
            rw [ite_eq_left h3, ite_eq_left (by omega)]
            simp only [Arc.ray.injEq]
            refine ⟨by omega, ?_⟩
            rw [show tw sh (insert (bk y) a.2.2) (bk y) = y by rw [tw, ite_eq_left (Finset.mem_insert_self _ _), hbs]]
            congr 1
            refine Finset.image_congr fun s hs' => ?_
            unfold tw
            have : s ≠ bk y := fun e => hT (e ▸ hs')
            simp only [Finset.mem_insert, this, false_or]
          · rw [ite_eq_right h3, ite_eq_right (by omega), Finset.image_insert]
            unfold up1
            rw [ite_eq_right h3, ite_eq_right (by omega), show tw sh a.2.2 (bk y) = bk y from ite_eq_right hza]
        · have e1 : cF sh (o + lv A) (insert (bk y) T) (lam w (o + q + 1) (bk y) a) =
              cB sh ((lam w (o + q + 1) (bk y) a).1 - 1, (lam w (o + q + 1) (bk y) a).2.1 - 1, (lam w (o + q + 1) (bk y) a).2.2) := by
            unfold cF
            rw [ite_eq_right]
            · rfl
            · unfold lam up1; simp only; split_ifs <;> omega
          have e2 : cF sh (o + lv A) T a = cB sh (a.1 - 1, a.2.1 - 1, a.2.2) := by
            unfold cF
            rw [ite_eq_right h]; rfl
          rw [e1, e2, ← cB_ins hbs hws]
          congr 1
          unfold lam up1
          simp only [Prod.mk.injEq]
          refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, ?_⟩
          by_cases h3 : a.1 ≤ o + q + 1 ∧ o + q + 1 < a.2.1
          · rw [ite_eq_left h3, ite_eq_left (by omega)]
          · rw [ite_eq_right h3, ite_eq_right (by omega)]
    · have hq' : q - lv A - (lv f - 1) < lv B := by omega
      rw [mem_two, con_graft B _ (bk y) hq']
      have e : insert x (K ∪ (con A ∪ insert (bk y) (con B))) ∪ con f = insert (bk y) (insert x (K ∪ (con A ∪ con B)) ∪ con f) := by
        ext s; simp only [Finset.mem_insert, Finset.mem_union]; tauto
      rw [e]
      rcases mem_two.1 hc with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | rfl | ⟨a, ha, rfl⟩
      · have hb := ar_bd hw vA ha
        exact .inl ⟨a, ha, by rw [hcA, hhigh _ _ _ (by omega) (by omega)]⟩
      · refine .inr (.inl ⟨_, ar_graft hw B vB _ (bk y) hq' _ ha, ?_⟩)
        rw [cB_ins hbs hws, show o + lv A + (lv f - 1) + (q - lv A - (lv f - 1)) = o + q by omega]
      · refine .inr (.inr (.inl ?_))
        simp only [lamP, up1]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · refine .inr (.inr (.inr ⟨a, ha, ?_⟩))
        rw [hin2 _ _ _ _ _ (pos_cF hw vf ha) (by omega), hF _ _ _ _ ha hby.2.2.2]

/-! ### One more tile at the base, and one more tile between two rays -/

include hw in
theorem base_ear (p : Pn S) (y : S) (α β : ℕ) (hαβ : α + β = w y) (vp : VP w p) (hy : y ∉ tlP p) :
    VP w (.up y (lvs α) p (lvs β)) ∧ tlP (.up y (lvs α) p (lvs β)) = y :: tlP p ∧
      Arc.over α (α + lvP p) {y} ∈ DP sh 0 ∅ (.up y (lvs α) p (lvs β)) ∧
      ∀ c ∈ DP sh 0 ∅ p, shP α (addK y c) ∈ DP sh 0 ∅ (.up y (lvs α) p (lvs β)) := by
  refine ⟨⟨by rw [(lvs_ok (S := S) (w := w) α).1, (lvs_ok (S := S) (w := w) β).1, hαβ], (lvs_ok α).2.1, (lvs_ok β).2.1, vp⟩, ?_, ?_, ?_⟩
  · simp [tlP, (lvs_ok (S := S) (w := w) α).2.2, (lvs_ok (S := S) (w := w) β).2.2]
  · refine mem_up.2 (.inr (.inr (.inl ?_)))
    simp [lv_lvs, con_lvs]
  · intro c hc
    refine mem_up.2 (.inr (.inr (.inr ?_)))
    have := DP_shift hw p 0 α _ vp _ (DP_addK hw p 0 ∅ y vp hy c hc)
    simpa [lv_lvs, con_lvs] using this

/-- the tile `y` between the ray that ends the first `h` edges and the next `w y` edges (the first edge of `f` is a ray) -/
def wrapF (w : S → ℕ) : F S → ℕ → S → F S
  | .nil, _, _ => .nil
  | .leaf r, _, y => .node y (.leaf (lvs (w y))) r
  | .node z j r, h, y => if h = lv j then .node y (.node z j (lvs (w y))) r else .node z (wrapF w j h y) r

include hw in
theorem wrap_ok (f : F S) : ∀ (o h : ℕ) (y : S), V w f → 1 ≤ len f → (h = 1 ∨ ∃ C, (o, o + h, C) ∈ ar o f) →
    len (wrapF w f h y) = len f ∧ V w (wrapF w f h y) ∧ lv (wrapF w f h y) = lv f + w y ∧ (tl (wrapF w f h y)).Perm (y :: tl f) ∧
    (h = 1 → (o, o + 1 + w y, {y}) ∈ ar o (wrapF w f h y)) ∧
    ∀ (hi : ℕ) (C : Finset S), (o, hi, C) ∈ ar o f → (hi ≤ o + h → (o, hi, C) ∈ ar o (wrapF w f h y)) ∧
      (o + h ≤ hi → (o, hi + w y, insert y C) ∈ ar o (wrapF w f h y)) := by
  induction f with
  | nil => intro o h y _ hl _; simp [len] at hl
  | leaf r ih =>
    intro o h y vf _ hh
    have hno : ∀ hi C, (o, hi, C) ∉ ar o (leaf r) := fun hi C hc => by
      have := ar_bd hw (o := o + 1) (show V w r from vf) hc
      simp only at this; omega
    have h1 : h = 1 := by
      rcases hh with h | ⟨C, hC⟩
      · exact h
      · exact absurd hC (hno _ _)
    refine ⟨by simp [wrapF, len], ⟨?_, (lvs_ok _).2.1, vf⟩, ?_, ?_, ?_, fun hi C hc => absurd hc (hno _ _)⟩
    · simp [len, (lvs_ok (S := S) (w := w) (w y)).1]
    · simp only [wrapF, lv, lv_lvs]; omega
    · simp [wrapF, tl, (lvs_ok (S := S) (w := w) (w y)).2.2]
    · intro _
      simp only [wrapF, ar, lv, lv_lvs, Finset.mem_insert]
      left
      simp only [Prod.mk.injEq, true_and]
      exact ⟨by omega, by simp [con_leaf, con_lvs]⟩
  | node z j r ihj ihr =>
    rintro o h y ⟨v1, v2, v3⟩ _ hh
    have hz := hw z
    have hlj := len_le_lv w v2
    -- the diagonals at the first gap: the first one of the list and those of its slots
    have hfirst : ∀ hi C, (o, hi, C) ∈ ar o (node z j r) → (hi = o + lv j ∧ C = insert z (con j)) ∨ ((o, hi, C) ∈ ar o j ∧ hi < o + lv j) := by
      intro hi C hc
      simp only [ar, Finset.mem_insert, Finset.mem_union] at hc
      rcases hc with e | hc | hc
      · simp only [Prod.mk.injEq, true_and] at e; exact .inl e
      · have := (ar_bd hw v2 hc).2.2.2.2 (by omega); exact .inr ⟨hc, this⟩
      · have := ar_bd hw v3 hc; simp only at this; omega
    unfold wrapF
    split_ifs with he
    · subst he
      have hn : lv j ≠ 1 := by omega
      refine ⟨by simp [len], ⟨by simp [len, (lvs_ok (S := S) (w := w) (w y)).1], ⟨v1, v2, (lvs_ok _).2.1⟩, v3⟩, ?_, ?_, fun h => absurd h hn, ?_⟩
      · simp only [lv, lv_lvs]; omega
      · simp [tl, (lvs_ok (S := S) (w := w) (w y)).2.2]
      · intro hi C hc
        simp only [ar, lv, lv_lvs, Finset.mem_insert, Finset.mem_union, con_node, con_lvs, Finset.union_empty]
        rcases hfirst hi C hc with ⟨rfl, rfl⟩ | ⟨hc, hlt⟩
        · exact ⟨fun _ => .inr (.inl (.inl rfl)), fun _ => .inl (by rw [add_assoc])⟩
        · exact ⟨fun _ => .inr (.inl (.inr (.inl hc))), fun h => absurd h (by omega)⟩
    · have hh' : h = 1 ∨ ∃ C, (o, o + h, C) ∈ ar o j := by
        rcases hh with h1 | ⟨C, hC⟩
        · exact .inl h1
        · rcases hfirst _ _ hC with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd (by omega) he
          · exact .inr ⟨C, h1⟩
      have hlt : h < lv j := by
        rcases hh with h1 | ⟨C, hC⟩
        · omega
        · rcases hfirst _ _ hC with ⟨h1, _⟩ | ⟨_, h1⟩
          · exact absurd (by omega) he
          · omega
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ihj o h y v2 (by omega) hh'
      have hcon : con (wrapF w j h y) = insert y (con j) := by
        ext s
        simp only [con, List.mem_toFinset, Finset.mem_insert, a4.mem_iff, List.mem_cons]
      refine ⟨by simp [len], ⟨by rw [a1]; exact v1, a2, v3⟩, by simp only [lv, a3]; omega, ?_, ?_, ?_⟩
      · simp only [tl]
        exact (List.Perm.cons z (a4.append_right _)).trans (List.Perm.swap _ _ _)
      · intro h1
        simp only [ar, Finset.mem_insert, Finset.mem_union]
        exact .inr (.inl (a5 h1))
      · intro hi C hc
        simp only [ar, Finset.mem_insert, Finset.mem_union, hcon, a3]
        rcases hfirst hi C hc with ⟨rfl, rfl⟩ | ⟨hc, _⟩
        · refine ⟨fun h => absurd h (by omega), fun _ => .inl ?_⟩
          rw [add_assoc, Finset.insert_comm]
        · exact ⟨fun h => .inr (.inl ((a6 hi C hc).1 h)), fun h => .inr (.inl ((a6 hi C hc).2 h))⟩

/-- the tile `y` between the ray at the gap `g` and the next `w y` edges -/
def wrapP (bk : S → S) (w : S → ℕ) : Pn S → ℕ → S → Pn S
  | .up x A r B, g, y => .up x A (wrapP bk w r (g - lv A) y) B
  | .two x A f B, g, y => .two x A (wrapF w f (g - lv A + 1) (bk y)) B

include hw hbs hws in
theorem wedge (p : Pn S) : ∀ (o g : ℕ) (K : Finset S) (y : S) (R : Finset S), VP w p → bk y ∉ tlP p → bk y ∉ K → Arc.ray (o + g) R ∈ DP sh o K p →
    VP w (wrapP bk w p g y) ∧ (tlP (wrapP bk w p g y)).Perm (bk y :: tlP p) ∧ lvP (wrapP bk w p g y) = lvP p + w y ∧
    (∀ g1 R1, Arc.ray g1 R1 ∈ DP sh o K p → (g1 ≤ o + g → Arc.ray g1 (insert (bk y) R1) ∈ DP sh o K (wrapP bk w p g y)) ∧
      (o + g ≤ g1 → Arc.ray (g1 + w y) (insert y R1) ∈ DP sh o K (wrapP bk w p g y))) := by
  induction p with
  | up x A r B ih =>
    rintro o g K y R ⟨hl, vA, vB, vr⟩ hy hyK hR
    simp only [tlP, List.mem_cons, List.mem_append, not_or] at hy
    have hray : ∀ g1 R1, Arc.ray g1 R1 ∈ DP sh o K (up x A r B) → Arc.ray g1 R1 ∈ DP sh (o + lv A) (insert x (K ∪ (con A ∪ con B))) r := by
      intro g1 R1 h
      rcases mem_up.1 h with ⟨a, _, e⟩ | ⟨a, _, e⟩ | e | h
      · cases e
      · cases e
      · cases e
      · exact h
    have hR' := hray _ _ hR
    have hp := pos_DP hw r _ _ vr _ hR'
    simp only [Pos] at hp
    rw [show o + g = o + lv A + (g - lv A) by omega] at hR'
    obtain ⟨a1, a2, a3, a4⟩ := ih (o + lv A) (g - lv A) _ y R vr hy.2.2.2 (by
      simp only [Finset.mem_insert, Finset.mem_union, mem_con, not_or]
      exact ⟨hy.1, hyK, hy.2.1, hy.2.2.1⟩) hR'
    refine ⟨⟨hl, vA, vB, a1⟩, ?_, by simp only [wrapP, lvP, a3]; omega, fun g1 R1 h1 => ?_⟩
    · simp only [wrapP, tlP]
      refine (List.Perm.cons x ((a2.append_left _).append_left _)).trans ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact (List.Perm.cons x List.perm_middle).trans (List.Perm.swap _ _ _)
    · have := a4 g1 R1 (hray _ _ h1)
      rw [show o + lv A + (g - lv A) = o + g by omega] at this
      exact ⟨fun h => mem_up.2 (.inr (.inr (.inr (this.1 h)))), fun h => mem_up.2 (.inr (.inr (.inr (this.2 h))))⟩
  | two x A f B =>
    rintro o g K y R ⟨hl, hf, vA, vf, vB⟩ hy hyK hR
    simp only [tlP, List.mem_cons, List.mem_append, not_or] at hy
    have hfl : 1 ≤ lv f := by have := len_le_lv w vf; omega
    set T := insert x (K ∪ (con A ∪ con B)) ∪ con f with hTdef
    have hT : bk y ∉ T := by
      simp only [hTdef, Finset.mem_insert, Finset.mem_union, mem_con, not_or]
      exact ⟨⟨hy.1, hyK, hy.2.1, hy.2.2.1⟩, hy.2.2.2⟩
    have hray : ∀ g1 R1, Arc.ray g1 R1 ∈ DP sh o K (two x A f B) → (g1 = o + lv A ∧ R1 = T) ∨
        ∃ hi C, (o + lv A, hi, C) ∈ ar (o + lv A) f ∧ o + lv A + 2 ≤ hi ∧ g1 = hi - 1 ∧ R1 = T.image (tw sh C) := by
      intro g1 R1 h
      rcases mem_two.1 h with ⟨a, _, e⟩ | ⟨a, _, e⟩ | e | ⟨a, ha, e⟩
      · cases e
      · cases e
      · simp only [Arc.ray.injEq] at e; exact .inl e
      · unfold cF at e
        split_ifs at e with h1
        simp only [Arc.ray.injEq] at e
        have hb := ar_bd hw vf ha
        exact .inr ⟨a.2.1, a.2.2, by rwa [show (o + lv A, a.2.1, a.2.2) = a from Prod.ext h1.symm rfl], by omega, e.1.symm, e.2.symm⟩
    have hh : g - lv A + 1 = 1 ∨ ∃ C, (o + lv A, o + lv A + (g - lv A + 1), C) ∈ ar (o + lv A) f := by
      rcases hray _ _ hR with ⟨h, _⟩ | ⟨hi, C, h, h2, h3, _⟩
      · left; omega
      · right; exact ⟨C, by rwa [show o + lv A + (g - lv A + 1) = hi by omega]⟩
    have hg : lv A ≤ g := by
      rcases hray _ _ hR with ⟨h, _⟩ | ⟨hi, C, h, h2, h3, _⟩ <;> omega
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := wrap_ok hw f (o + lv A) (g - lv A + 1) (bk y) vf (by omega) hh
    have hcon : con (wrapF w f (g - lv A + 1) (bk y)) = insert (bk y) (con f) := by
      ext s
      simp only [con, List.mem_toFinset, Finset.mem_insert, a4.mem_iff, List.mem_cons]
    rw [hws] at a3 a5 a6
    refine ⟨⟨hl, by rw [a1]; exact hf, vA, a2, vB⟩, ?_, by simp only [wrapP, lvP, a3]; omega, ?_⟩
    · simp only [wrapP, tlP]
      refine (List.Perm.cons x ((a4.append_left _).append_left _)).trans ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact (List.Perm.cons x List.perm_middle).trans (List.Perm.swap _ _ _)
    · have hT' : insert x (K ∪ (con A ∪ con B)) ∪ con (wrapF w f (g - lv A + 1) (bk y)) = insert (bk y) T := by
        rw [hcon, Finset.union_insert]
      have hsame : ∀ C, T.image (tw sh (insert (bk y) C)) = T.image (tw sh C) := by
        intro C
        refine Finset.image_congr fun s hs => ?_
        have : s ≠ bk y := fun e => hT (e ▸ hs)
        simp only [tw, Finset.mem_insert, this, false_or]
      have hnew : ∀ C, (insert (bk y) T).image (tw sh (insert (bk y) C)) = insert y (T.image (tw sh C)) := by
        intro C
        rw [Finset.image_insert, hsame, show tw sh (insert (bk y) C) (bk y) = y by rw [tw, ite_eq_left (Finset.mem_insert_self _ _), hbs]]
      intro g1 R1 h1
      rcases hray _ _ h1 with ⟨rfl, rfl⟩ | ⟨hi, C, h, h2, rfl, rfl⟩
      · refine ⟨fun _ => mem_two.2 (.inr (.inr (.inl (by rw [hT'])))), fun h => ?_⟩
        refine mem_two.2 (.inr (.inr (.inr ⟨_, a5 (by omega), ?_⟩)))
        rw [hT']
        unfold cF
        rw [ite_eq_left rfl]
        have := hnew ∅
        rw [show T.image (tw sh ∅) = T by
          conv_rhs => rw [← Finset.image_id (s := T)]
          exact Finset.image_congr fun s _ => by simp [tw]] at this
        rw [show insert (bk y) (∅ : Finset S) = {bk y} from rfl] at this
        rw [this]
        simp only [Arc.ray.injEq, and_true]; omega
      · have hbkC : bk y ∉ C := fun h' => hy.2.2.2 (mem_con.1 (ar_con hw vf h h'))
        refine ⟨fun h3 => ?_, fun h3 => ?_⟩
        · refine mem_two.2 (.inr (.inr (.inr ⟨_, (a6 hi C h).1 (by omega), ?_⟩)))
          rw [hT']
          unfold cF
          rw [ite_eq_left rfl, Finset.image_insert, show tw sh C (bk y) = bk y from ite_eq_right hbkC]
        · refine mem_two.2 (.inr (.inr (.inr ⟨_, (a6 hi C h).2 (by omega), ?_⟩)))
          rw [hT']
          unfold cF
          rw [ite_eq_left rfl, hnew]
          simp only [Arc.ray.injEq, and_true]; omega

end HXL85FLAG

namespace HXL85FLAG

open L85Punct L85Punct.F L85Punct.Pn L85Punct.Pu L85Flag

variable {t : ℕ} {a : Fin t → ℕ} {e : ℕ} (ha : ∀ i, 1 ≤ a i) (he : 2 ≤ e)

abbrev Sy (t e : ℕ) : Type := Fin t × ZMod e

theorem fit_symm {x y : Arc (Sy t e)} (h : Fit a e x y) : Fit a e y x := by
  cases x <;> cases y <;> simp only [Fit] at h ⊢
  · rcases h with h | h | ⟨h, h'⟩
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr ⟨h.symm, h'.symm⟩)
  all_goals first | exact h | exact h.symm

/-- the symbols of the other tiles -/
def del (y : Sy t e) (C : Finset (Sy t e)) : Finset (Sy t e) := C.filter fun s => s.1 ≠ y.1

theorem mem_del {y s : Sy t e} {C : Finset (Sy t e)} : s ∈ del y C ↔ s ∈ C ∧ s.1 ≠ y.1 := by simp [del]

theorem mem_ix {C : Finset (Sy t e)} {i : Fin t} : i ∈ ix e C ↔ ∃ s ∈ C, s.1 = i := by simp [ix]

theorem del_of_not {y : Sy t e} {C : Finset (Sy t e)} (h : y.1 ∉ ix e C) : del y C = C :=
  Finset.filter_true_of_mem fun s hs h' => h (mem_ix.2 ⟨s, hs, h'⟩)

theorem ins_del {y z : Sy t e} {C : Finset (Sy t e)} (hC : Once e C) (hz : z ∈ C) (hzy : z.1 = y.1) : insert z (del y C) = C := by
  ext s
  rw [Finset.mem_insert, mem_del]
  constructor
  · rintro (rfl | h)
    · exact hz
    · exact h.1
  · intro hs
    by_cases h : s.1 = y.1
    · exact .inl (hC _ hs _ hz (h.trans hzy.symm))
    · exact .inr ⟨hs, h⟩

theorem wt_del {y z : Sy t e} {C : Finset (Sy t e)} (hC : Once e C) (hz : z ∈ C) (hzy : z.1 = y.1) : wt a e C = a y.1 + wt a e (del y C) := by
  conv_lhs => rw [← ins_del hC hz hzy]
  unfold wt
  rw [Finset.sum_insert, hzy]
  intro h; exact (mem_del.1 h).2 hzy

theorem once_del {y : Sy t e} {C : Finset (Sy t e)} (hC : Once e C) : Once e (del y C) := fun s hs s' hs' h =>
  hC s (mem_del.1 hs).1 s' (mem_del.1 hs').1 h

theorem ix_del {y : Sy t e} {C : Finset (Sy t e)} : ix e (del y C) = (ix e C).erase y.1 := by
  ext i
  rw [Finset.mem_erase, mem_ix, mem_ix]
  constructor
  · rintro ⟨s, hs, rfl⟩; exact ⟨(mem_del.1 hs).2, s, (mem_del.1 hs).1, rfl⟩
  · rintro ⟨h, s, hs, rfl⟩; exact ⟨s, mem_del.2 ⟨hs, h⟩, rfl⟩

theorem del_mono {y : Sy t e} {C C' : Finset (Sy t e)} (h : C ⊆ C') : del y C ⊆ del y C' := Finset.filter_subset_filter _ h

theorem del_image {y : Sy t e} {C : Finset (Sy t e)} {f : Sy t e → Sy t e} (hf : ∀ s, (f s).1 = s.1) : del y (C.image f) = (del y C).image f := by
  ext s
  simp only [mem_del, Finset.mem_image]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, h⟩; exact ⟨s, ⟨hs, by rwa [hf] at h⟩, rfl⟩
  · rintro ⟨s, ⟨hs, h⟩, rfl⟩; exact ⟨⟨s, hs, rfl⟩, by rwa [hf]⟩

theorem ix_mono {C C' : Finset (Sy t e)} (h : C ⊆ C') : ix e C ⊆ ix e C' := Finset.image_subset_image h

theorem del_disj {y : Sy t e} {C C' : Finset (Sy t e)} (h : Disjoint (ix e C) (ix e C')) : Disjoint (ix e (del y C)) (ix e (del y C')) :=
  Finset.disjoint_of_subset_left (ix_mono (Finset.filter_subset _ _)) (Finset.disjoint_of_subset_right (ix_mono (Finset.filter_subset _ _)) h)

theorem size_erase {D : Finset (Fin t)} {i : Fin t} (h : i ∈ D) : size a D = a i + size a (D.erase i) := by
  unfold size; rw [Finset.add_sum_erase _ _ h]

theorem wt_one (y : Sy t e) : wt a e {y} = a y.1 := by simp [wt]

theorem sub_one {y : Sy t e} {C : Finset (Sy t e)} (h : C ⊆ {y}) (hC : C.Nonempty) : C = {y} := (Finset.subset_singleton_iff.1 h).resolve_left hC.ne_empty

theorem bk_fst (s : Sy t e) : (bk e s).1 = s.1 := rfl
theorem sh_fst (s : Sy t e) : (turn e s).1 = s.1 := rfl
theorem sh_bk (s : Sy t e) : turn e (bk e s) = s := by simp [turn, bk]
theorem bk_sh (s : Sy t e) : bk e (turn e s) = s := by simp [turn, bk]
theorem tw_fst (A : Finset (Sy t e)) (s : Sy t e) : (tw (turn e) A s).1 = s.1 := by unfold tw; split_ifs <;> rfl

include he in
theorem sh_ne (s : Sy t e) : turn e s ≠ s := by
  have : Fact (1 < e) := ⟨he⟩
  intro h
  have := congrArg Prod.snd h
  simp [turn] at this

include he in
theorem bk_ne (s : Sy t e) : bk e s ≠ s := by
  intro h
  have := sh_ne he (bk e s)
  rw [sh_bk] at this; exact this h.symm

theorem tw_del {y : Sy t e} {R A : Finset (Sy t e)} : del y (R.image (tw (turn e) A)) = (del y R).image (tw (turn e) (del y A)) := by
  rw [del_image (tw_fst A)]
  refine Finset.image_congr fun s hs => ?_
  have hs := mem_del.1 (Finset.mem_coe.1 hs)
  unfold tw
  by_cases h : s ∈ A
  · rw [ite_eq_left h, ite_eq_left (mem_del.2 ⟨h, hs.2⟩)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (mem_del.1 h').1]

/-- the step between two rays after a tile is taken out: the tile is in the step or not -/
theorem step_del {y z z' : Sy t e} {g g' : ℕ} {R R' : Finset (Sy t e)} (h : Step a e g R g' R') (hR : Once e R) (hR' : Once e R') (hz : z ∈ R)
    (hz' : z' ∈ R') (hzy : z.1 = y.1) (hzy' : z'.1 = y.1) :
    ∃ A ⊆ del y R, del y R' = (del y R).image (tw (turn e) A) ∧ ((z' = z ∧ z ≠ turn e z ∧ g' = g + wt a e A) ∨ (z' = turn e z ∧ g' = g + a y.1 + wt a e A) ∨ z = turn e z) := by
  obtain ⟨A, hA, hg, rfl⟩ := h
  refine ⟨del y A, del_mono hA, tw_del, ?_⟩
  by_cases h0 : z = turn e z
  · exact .inr (.inr h0)
  have h1 : tw (turn e) A z ∈ R.image (tw (turn e) A) := Finset.mem_image_of_mem _ hz
  have h2 := hR' _ hz' _ h1 (by rw [tw_fst, hzy, hzy'])
  by_cases h : z ∈ A
  · right; left
    rw [show tw (turn e) A z = turn e z from ite_eq_left h] at h2
    refine ⟨h2, ?_⟩
    rw [wt_del (fun s hs s' hs' => hR s (hA hs) s' (hA hs')) h hzy] at hg
    omega
  · left
    rw [show tw (turn e) A z = z from ite_eq_right h] at h2
    refine ⟨h2, h0, ?_⟩
    rw [del_of_not]
    · exact hg
    · intro h'
      obtain ⟨s, hs, hs'⟩ := mem_ix.1 h'
      exact h (hR s (hA hs) z hz (hs'.trans hzy.symm) ▸ hs)

/-! ### Taking out a tile that has one side other than boundary edges -/

/-- the old place of a gap -/
def dn (q d x : ℕ) : ℕ := if q < x then x - d else x

/-- take out the tile `y` of the cut from `q` to `q + a y + 1` -/
def ctC (a : Fin t → ℕ) (q : ℕ) (y : Sy t e) : Arc (Sy t e) → Arc (Sy t e)
  | .cut lo hi C => .cut (dn q (a y.1) lo) (dn q (a y.1) hi) (del y C)
  | .over lo hi C => .over (dn q (a y.1) lo) (dn q (a y.1) hi) (del y C)
  | .ray g R => .ray (dn q (a y.1) g) (del y R)

/-- take out the tile `y` of the cut over the base from `β` to `α` -/
def ctO (α : ℕ) (y : Sy t e) : Arc (Sy t e) → Arc (Sy t e)
  | .cut lo hi C => .cut (lo - α) (hi - α) (del y C)
  | .over lo hi C => .over (lo - α) (hi - α) (del y C)
  | .ray g R => .ray (g - α) (del y R)

/-- the place of a datum relative to the cut from `q` to `q + a y + 1` with the one tile `y` -/
def Rel (a : Fin t → ℕ) (q : ℕ) (y : Sy t e) : Arc (Sy t e) → Prop
  | .cut lo hi C => (lo ≤ q ∧ q + a y.1 + 1 ≤ hi ∧ y ∈ C) ∨ ((q + a y.1 + 1 ≤ lo ∨ hi ≤ q) ∧ y.1 ∉ ix e C)
  | .over lo hi C => (q + a y.1 + 1 ≤ lo ∧ y ∈ C) ∨ (hi ≤ q ∧ bk e y ∈ C) ∨ (lo ≤ q ∧ q + a y.1 + 1 ≤ hi ∧ y.1 ∉ ix e C)
  | .ray g R => (q + a y.1 + 1 ≤ g ∧ y ∈ R) ∨ (g ≤ q ∧ bk e y ∈ R)

theorem rel_of {D : Finset (Fin t)} {q : ℕ} {y : Sy t e} {h : Arc (Sy t e)} (hh : Valid a e D h) (hf : Fit a e (.cut q (q + a y.1 + 1) {y}) h)
    (hne : h ≠ .cut q (q + a y.1 + 1) {y}) : Rel a q y h := by
  have hix : ∀ C : Finset (Sy t e), Disjoint (ix e {y}) (ix e C) → y.1 ∉ ix e C := fun C hd h' =>
    Finset.disjoint_left.1 hd (mem_ix.2 ⟨y, Finset.mem_singleton_self _, rfl⟩) h'
  cases h with
  | cut lo hi C =>
    simp only [Fit, Valid] at hf hh
    rcases hf with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · exfalso; apply hne
      have hC := sub_one h3 hh.2.2.1
      subst hC
      have := wt_one (a := a) y
      simp only [Arc.cut.injEq, and_true]; omega
    · exact .inl ⟨h1, h2, h3 (Finset.mem_singleton_self _)⟩
    · exact .inr ⟨h1, hix _ h2⟩
  | «over» lo hi C =>
    simp only [Fit] at hf
    rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact .inl ⟨h1, h2 (Finset.mem_singleton_self _)⟩
    · exact .inr (.inl ⟨h1, h2 (by simp)⟩)
    · exact .inr (.inr ⟨h1, h2, hix _ h3⟩)
  | ray g R =>
    simp only [Fit] at hf
    rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨h1, h2 (Finset.mem_singleton_self _)⟩
    · exact .inr ⟨h1, h2 (by simp)⟩

include ha in
theorem lam_ctC {D : Finset (Fin t)} {q : ℕ} {y : Sy t e} {h : Arc (Sy t e)} (hh : Valid a e D h) (hr : Rel a q y h) :
    lamP (bk e) (fun s => a s.1) q y (ctC a q y h) = h := by
  have hy := ha y.1
  cases h with
  | cut lo hi C =>
    simp only [Valid] at hh
    simp only [ctC, lamP, up1, dn]
    rcases hr with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · rw [ite_eq_right (show ¬ q < lo by omega), ite_eq_left (show q < hi by omega), ite_eq_right (show ¬ q < lo by omega), ite_eq_left (show q < hi - a y.1 by omega),
        ite_eq_left ⟨h1, by omega⟩, ins_del (y := y) hh.2.2.2.1 h3 rfl]
      simp only [Arc.cut.injEq, and_true, true_and]; omega
    · rw [del_of_not h2]
      rcases h1 with h1 | h1
      · rw [ite_eq_left (show q < lo by omega), ite_eq_left (show q < hi by omega), ite_eq_left (show q < lo - a y.1 by omega), ite_eq_left (show q < hi - a y.1 by omega), ite_eq_right (by omega)]
        simp only [Arc.cut.injEq, and_true]; omega
      · rw [ite_eq_right (show ¬ q < lo by omega), ite_eq_right (show ¬ q < hi by omega), ite_eq_right (show ¬ q < lo by omega), ite_eq_right (show ¬ q < hi by omega), ite_eq_right (by omega)]
  | «over» lo hi C =>
    simp only [Valid] at hh
    simp only [ctC, lamP, up1, dn]
    rcases hr with ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h2, h3⟩
    · rw [ite_eq_left (show q < lo by omega), ite_eq_left (show q < hi by omega), ite_eq_left (show q < lo - a y.1 by omega), ite_eq_left (show q < hi - a y.1 by omega), ite_eq_left (show q < lo - a y.1 by omega),
        ins_del (y := y) hh.2.2.2.2.1 h3 rfl]
      simp only [Arc.over.injEq, and_true]; omega
    · rw [ite_eq_right (show ¬ q < lo by omega), ite_eq_right (show ¬ q < hi by omega), ite_eq_right (show ¬ q < lo by omega), ite_eq_right (show ¬ q < hi by omega), ite_eq_right (show ¬ q < lo by omega), ite_eq_left (by omega),
        ins_del (y := y) hh.2.2.2.2.1 h3 rfl]
    · rw [ite_eq_right (show ¬ q < lo by omega), ite_eq_left (show q < hi by omega), ite_eq_right (show ¬ q < lo by omega), ite_eq_left (show q < hi - a y.1 by omega), ite_eq_right (show ¬ q < lo by omega), ite_eq_right (by omega),
        del_of_not h3]
      simp only [Arc.over.injEq, and_true, true_and]; omega
  | ray g R =>
    simp only [Valid] at hh
    simp only [ctC, lamP, up1, dn]
    rcases hr with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · rw [ite_eq_left (show q < g by omega), ite_eq_left (show q < g - a y.1 by omega), ite_eq_left (show q < g - a y.1 by omega), ins_del (y := y) hh.2.1 h3 rfl]
      simp only [Arc.ray.injEq, and_true]; omega
    · rw [ite_eq_right (show ¬ q < g by omega), ite_eq_right (show ¬ q < g by omega), ite_eq_right (show ¬ q < g by omega), ins_del (y := y) hh.2.1 h3 rfl]

theorem del_ne {y z : Sy t e} {C : Finset (Sy t e)} (hC : Once e C) (hz : z ∈ C) (hzy : z.1 = y.1) (h : wt a e C ≠ a y.1) : (del y C).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h0
  apply h
  rw [wt_del hC hz hzy, h0]; simp [wt]

theorem ix_sub {y : Sy t e} {C : Finset (Sy t e)} {D : Finset (Fin t)} (h : ix e C ⊆ D) : ix e (del y C) ⊆ D.erase y.1 := by
  rw [ix_del]; exact Finset.erase_subset_erase _ h

include ha in
theorem valid_ctC {D : Finset (Fin t)} {q : ℕ} {y : Sy t e} {h : Arc (Sy t e)} (hy : y.1 ∈ D) (hq : q + a y.1 + 1 < size a D) (hh : Valid a e D h)
    (hr : Rel a q y h) (hne : h ≠ .cut q (q + a y.1 + 1) {y}) : Valid a e (D.erase y.1) (ctC a q y h) := by
  have hs := size_erase (a := a) hy
  have hay := ha y.1
  cases h with
  | cut lo hi C =>
    simp only [Valid] at hh
    obtain ⟨v1, v2, v3, v4, v5⟩ := hh
    simp only [ctC, Valid, dn]
    rcases hr with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · have hw := wt_del (a := a) v4 h3 rfl
      have hn : wt a e C ≠ a y.1 := by
        intro hc
        have h0 : del y C = ∅ := by
          by_contra h0
          obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.2 h0
          have : a s.1 ≤ wt a e (del y C) := Finset.single_le_sum (f := fun s : Sy t e => a s.1) (fun _ _ => Nat.zero_le _) hs
          have := ha s.1; omega
        have hC : C = {y} := by rw [← ins_del (y := y) v4 h3 rfl, h0]; rfl
        apply hne; subst hC
        simp only [Arc.cut.injEq, and_true]; omega
      rw [ite_eq_right (show ¬ q < lo by omega), ite_eq_left (show q < hi by omega)]
      exact ⟨by omega, by omega, del_ne v4 h3 rfl hn, once_del v4, ix_sub v5⟩
    · have hd := del_of_not h2
      refine ⟨?_, ?_, by rw [hd]; exact v3, once_del v4, ix_sub v5⟩
      · split_ifs <;> omega
      · rw [hd]; split_ifs <;> omega
  | «over» lo hi C =>
    simp only [Valid] at hh
    obtain ⟨v0, v1, v2, v3, v4, v5⟩ := hh
    simp only [ctC, Valid, dn]
    rcases hr with ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h2, h3⟩
    · have hw := wt_del (a := a) v4 h3 rfl
      have hn : wt a e C ≠ a y.1 := by omega
      refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, del_ne v4 h3 rfl hn, once_del v4, ix_sub v5⟩
    · have hw := wt_del (a := a) (y := y) v4 h3 rfl
      have hn : wt a e C ≠ a y.1 := by omega
      refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, del_ne v4 h3 rfl hn, once_del v4, ix_sub v5⟩
    · have hd := del_of_not h3
      refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, by rw [hd]; split_ifs <;> omega, by rw [hd]; exact v3, once_del v4, ix_sub v5⟩
  | ray g R =>
    simp only [Valid] at hh
    obtain ⟨v1, v2, v3⟩ := hh
    simp only [ctC, Valid, dn]
    refine ⟨?_, once_del v2, by rw [ix_del, v3]⟩
    rcases hr with ⟨h1, _⟩ | ⟨h1, _⟩ <;> split_ifs <;> omega

/-- a gap that is not strictly below the cut -/
def Good (q d x : ℕ) : Prop := x ≤ q ∨ q + d + 1 ≤ x

theorem dn_le {q d x x' : ℕ} (h : x ≤ x') (_h1 : Good q d x) (h2 : Good q d x') : dn q d x ≤ dn q d x' := by
  unfold dn; unfold Good at h2; split_ifs <;> omega

theorem del_bk {y : Sy t e} {C C' : Finset (Sy t e)} (h : C.image (bk e) ⊆ C') : (del y C).image (bk e) ⊆ del y C' := by
  rw [← del_image bk_fst]; exact del_mono h

include he in
theorem step_dn {q : ℕ} {y : Sy t e} {g g' : ℕ} {R R' : Finset (Sy t e)} (h : Step a e g R g' R') (hR : Once e R) (hR' : Once e R')
    (hr : (q < g ∧ q + a y.1 ≤ g ∧ y ∈ R) ∨ (g ≤ q ∧ bk e y ∈ R)) (hr' : (q < g' ∧ q + a y.1 ≤ g' ∧ y ∈ R') ∨ (g' ≤ q ∧ bk e y ∈ R')) :
    Step a e (dn q (a y.1) g) (del y R) (dn q (a y.1) g') (del y R') := by
  have hle : g ≤ g' := by obtain ⟨A, _, hg, _⟩ := h; omega
  have ne1 : ∀ s : Sy t e, s ≠ turn e s := fun s h => sh_ne he s h.symm
  rcases hr with ⟨h0, h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hr' with ⟨h0', h3, h4⟩ | ⟨h3, h4⟩
  · obtain ⟨A, hA, hi, h5⟩ := step_del (y := y) h hR hR' h2 h4 rfl rfl
    rcases h5 with ⟨_, _, h5⟩ | ⟨h5, _⟩ | h5
    · exact ⟨A, hA, by unfold dn; split_ifs <;> omega, hi⟩
    · exact absurd h5 (ne1 _)
    · exact absurd h5 (ne1 _)
  · omega
  · obtain ⟨A, hA, hi, h5⟩ := step_del (y := y) h hR hR' h2 h4 rfl rfl
    rcases h5 with ⟨h5, _, _⟩ | ⟨_, h5⟩ | h5
    · exact absurd h5.symm (bk_ne he y)
    · exact ⟨A, hA, by unfold dn; split_ifs <;> omega, hi⟩
    · exact absurd h5 (ne1 _)
  · obtain ⟨A, hA, hi, h5⟩ := step_del (y := y) h hR hR' h2 h4 rfl rfl
    rcases h5 with ⟨_, _, h5⟩ | ⟨h5, _⟩ | h5
    · exact ⟨A, hA, by unfold dn; split_ifs <;> omega, hi⟩
    · exact absurd h5 (ne1 _)
    · exact absurd h5 (ne1 _)

include he in
theorem step_ctC {q : ℕ} {y : Sy t e} {g g' : ℕ} {R R' : Finset (Sy t e)} (h : Step a e g R g' R') (hR : Once e R) (hR' : Once e R')
    (hr : Rel a q y (.ray g R)) (hr' : Rel a q y (.ray g' R')) : Step a e (dn q (a y.1) g) (del y R) (dn q (a y.1) g') (del y R') := by
  simp only [Rel] at hr hr'
  exact step_dn he h hR hR' (hr.imp (fun h => ⟨by omega, by omega, h.2⟩) id) (hr'.imp (fun h => ⟨by omega, by omega, h.2⟩) id)

include he in
theorem fit_ctC {D : Finset (Fin t)} {q : ℕ} {y : Sy t e} {h h' : Arc (Sy t e)} (hh : Valid a e D h) (hh' : Valid a e D h')
    (hr : Rel a q y h) (hr' : Rel a q y h') (hf : Fit a e h h') : Fit a e (ctC a q y h) (ctC a q y h') := by
  have gcut : ∀ lo hi C, Rel a q y (.cut lo hi C) → lo ≤ hi → Good q (a y.1) lo ∧ Good q (a y.1) hi := by
    intro lo hi C hr hl; unfold Good; simp only [Rel] at hr; omega
  have gov : ∀ lo hi C, Rel a q y (.over lo hi C) → lo ≤ hi → Good q (a y.1) lo ∧ Good q (a y.1) hi := by
    intro lo hi C hr hl; unfold Good; simp only [Rel] at hr; omega
  have gray : ∀ g C, Rel a q y (.ray g C) → Good q (a y.1) g := by
    intro g C hr; unfold Good; simp only [Rel] at hr; omega
  have cc : ∀ lo hi C lo' hi' C', Good q (a y.1) lo ∧ Good q (a y.1) hi → Good q (a y.1) lo' ∧ Good q (a y.1) hi' → Fit a e (.cut lo hi C) (.over lo' hi' C') →
      Fit a e (ctC a q y (.cut lo hi C)) (ctC a q y (.over lo' hi' C')) := by
    intro lo hi C lo' hi' C' g1 g2 hf
    simp only [Fit, ctC] at hf ⊢
    rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact .inl ⟨dn_le h1 g1.2 g2.1, del_mono h2⟩
    · exact .inr (.inl ⟨dn_le h1 g2.2 g1.1, del_bk h2⟩)
    · exact .inr (.inr ⟨dn_le h1 g2.1 g1.1, dn_le h2 g1.2 g2.2, del_disj h3⟩)
  have cr : ∀ lo hi C g R, Good q (a y.1) lo ∧ Good q (a y.1) hi → Good q (a y.1) g → Fit a e (.cut lo hi C) (.ray g R) →
      Fit a e (ctC a q y (.cut lo hi C)) (ctC a q y (.ray g R)) := by
    intro lo hi C g R g1 g2 hf
    simp only [Fit, ctC] at hf ⊢
    rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨dn_le h1 g1.2 g2, del_mono h2⟩
    · exact .inr ⟨dn_le h1 g2 g1.1, del_bk h2⟩
  have or : ∀ lo hi C g R, Good q (a y.1) lo ∧ Good q (a y.1) hi → Good q (a y.1) g → Fit a e (.over lo hi C) (.ray g R) →
      Fit a e (ctC a q y (.over lo hi C)) (ctC a q y (.ray g R)) := by
    intro lo hi C g R g1 g2 hf
    simp only [Fit, ctC] at hf ⊢
    exact ⟨dn_le hf.1 g1.1 g2, dn_le hf.2.1 g2 g1.2, del_mono hf.2.2⟩
  cases h with
  | cut lo hi C =>
    have g1 := gcut _ _ _ hr (by simp only [Valid] at hh; omega)
    cases h' with
    | cut lo' hi' C' =>
      have g2 := gcut _ _ _ hr' (by simp only [Valid] at hh'; omega)
      simp only [Fit, ctC] at hf ⊢
      rcases hf with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1 | h1, h3⟩
      · exact .inl ⟨dn_le h1 g1.1 g2.1, dn_le h2 g2.2 g1.2, del_mono h3⟩
      · exact .inr (.inl ⟨dn_le h1 g2.1 g1.1, dn_le h2 g1.2 g2.2, del_mono h3⟩)
      · exact .inr (.inr ⟨.inl (dn_le h1 g1.2 g2.1), del_disj h3⟩)
      · exact .inr (.inr ⟨.inr (dn_le h1 g2.2 g1.1), del_disj h3⟩)
    | «over» lo' hi' C' => exact cc _ _ _ _ _ _ g1 (gov _ _ _ hr' (by simp only [Valid] at hh'; omega)) hf
    | ray g R => exact cr _ _ _ _ _ g1 (gray _ _ hr') hf
  | «over» lo hi C =>
    have g1 := gov _ _ _ hr (by simp only [Valid] at hh; omega)
    cases h' with
    | cut lo' hi' C' => exact fit_symm (cc _ _ _ _ _ _ (gcut _ _ _ hr' (by simp only [Valid] at hh'; omega)) g1 (fit_symm hf))
    | «over» lo' hi' C' =>
      have g2 := gov _ _ _ hr' (by simp only [Valid] at hh'; omega)
      simp only [Fit, ctC] at hf ⊢
      rcases hf with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact .inl ⟨dn_le h1 g1.1 g2.1, dn_le h2 g2.2 g1.2, del_mono h3⟩
      · exact .inr ⟨dn_le h1 g2.1 g1.1, dn_le h2 g1.2 g2.2, del_mono h3⟩
    | ray g R => exact or _ _ _ _ _ g1 (gray _ _ hr') hf
  | ray g R =>
    cases h' with
    | cut lo' hi' C' => exact fit_symm (cr _ _ _ _ _ (gcut _ _ _ hr' (by simp only [Valid] at hh'; omega)) (gray _ _ hr) (fit_symm hf))
    | «over» lo' hi' C' => exact fit_symm (or _ _ _ _ _ (gov _ _ _ hr' (by simp only [Valid] at hh'; omega)) (gray _ _ hr) (fit_symm hf))
    | ray g' R' =>
      simp only [Valid] at hh hh'
      rcases hf with hf | hf
      · exact .inl (step_ctC he hf hh.2.1 hh'.2.1 hr hr')
      · exact .inr (step_ctC he hf hh'.2.1 hh.2.1 hr' hr)

/-! ### Taking out the tile of a cut over the base with one tile -/

/-- the place of a datum relative to the cut over the base from `β` to `α` with the one tile `y` -/
def RelO (α β : ℕ) (y : Sy t e) : Arc (Sy t e) → Prop
  | .cut lo hi C => α ≤ lo ∧ hi ≤ β ∧ y.1 ∉ ix e C
  | .over lo hi C => α ≤ lo ∧ hi ≤ β ∧ y ∈ C
  | .ray g R => α ≤ g ∧ g ≤ β ∧ y ∈ R

theorem relO_of {D : Finset (Fin t)} {α β : ℕ} {y : Sy t e} (hy : Valid a e D (.over α β {y})) {h : Arc (Sy t e)} (hh : Valid a e D h)
    (hf : Fit a e (.over α β {y}) h) (hne : h ≠ .over α β {y}) : RelO α β y h := by
  simp only [Valid] at hy
  have h1y := wt_one (a := a) y
  cases h with
  | cut lo hi C =>
    simp only [Fit, Valid] at hf hh
    rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exfalso
      obtain rfl := sub_one h2 hh.2.2.1
      omega
    · exfalso
      obtain ⟨s, hs⟩ := hh.2.2.1
      have hC : C = {s} := by
        ext s'
        rw [Finset.mem_singleton]
        constructor
        · intro hs'
          have h3 := Finset.mem_singleton.1 (h2 (Finset.mem_image_of_mem _ hs))
          have h4 := Finset.mem_singleton.1 (h2 (Finset.mem_image_of_mem _ hs'))
          rw [← sh_bk s', h4, ← h3, sh_bk]
        · rintro rfl; exact hs
      have h3 := congrArg Prod.fst (Finset.mem_singleton.1 (h2 (Finset.mem_image_of_mem _ hs)))
      have h5 : wt a e C = a y.1 := by rw [hC, wt_one, ← h3]; rfl
      omega
    · exact ⟨h1, h2, fun h' => Finset.disjoint_left.1 h3 h' (mem_ix.2 ⟨y, Finset.mem_singleton_self _, rfl⟩)⟩
  | «over» lo hi C =>
    simp only [Fit, Valid] at hf hh
    rcases hf with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨h1, h2, h3 (Finset.mem_singleton_self _)⟩
    · exfalso; apply hne
      obtain rfl := sub_one h3 hh.2.2.2.1
      simp only [Arc.over.injEq, and_true]; omega
  | ray g R =>
    simp only [Fit] at hf
    exact ⟨hf.1, hf.2.1, hf.2.2 (Finset.mem_singleton_self _)⟩

theorem add_ctO {D : Finset (Fin t)} {α β : ℕ} {y : Sy t e} {h : Arc (Sy t e)} (hh : Valid a e D h) (hr : RelO α β y h) :
    shP α (addK y (ctO α y h)) = h := by
  cases h with
  | cut lo hi C =>
    simp only [Valid] at hh
    simp only [ctO, addK, shP, del_of_not hr.2.2, Arc.cut.injEq, and_true]
    simp only [RelO] at hr; omega
  | «over» lo hi C =>
    simp only [Valid] at hh
    simp only [ctO, addK, shP, ins_del (y := y) hh.2.2.2.2.1 hr.2.2 rfl, Arc.over.injEq, and_true]
    simp only [RelO] at hr; omega
  | ray g R =>
    simp only [Valid] at hh
    simp only [ctO, addK, shP, ins_del (y := y) hh.2.1 hr.2.2 rfl, Arc.ray.injEq, and_true]
    simp only [RelO] at hr; omega

theorem valid_ctO {D : Finset (Fin t)} {α β : ℕ} {y : Sy t e} (hy : Valid a e D (.over α β {y})) (hyD : y.1 ∈ D) {h : Arc (Sy t e)} (hh : Valid a e D h)
    (hr : RelO α β y h) (hne : h ≠ .over α β {y}) (ha : ∀ i, 1 ≤ a i) : Valid a e (D.erase y.1) (ctO α y h) := by
  simp only [Valid] at hy
  have h1y := wt_one (a := a) y
  have hs := size_erase (a := a) hyD
  cases h with
  | cut lo hi C =>
    simp only [Valid] at hh
    obtain ⟨v1, v2, v3, v4, v5⟩ := hh
    simp only [RelO] at hr
    simp only [ctO, Valid]
    have hd := del_of_not hr.2.2
    exact ⟨by omega, by rw [hd]; omega, by rw [hd]; exact v3, once_del v4, ix_sub v5⟩
  | «over» lo hi C =>
    simp only [Valid] at hh
    obtain ⟨v0, v1, v2, v3, v4, v5⟩ := hh
    simp only [RelO] at hr
    simp only [ctO, Valid]
    have hw := wt_del (a := a) v4 hr.2.2 rfl
    have hn : wt a e C ≠ a y.1 := by
      intro hc
      have h0 : del y C = ∅ := by
        by_contra h0
        obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.2 h0
        have : a s.1 ≤ wt a e (del y C) := Finset.single_le_sum (f := fun s : Sy t e => a s.1) (fun _ _ => Nat.zero_le _) hs
        have := ha s.1; omega
      have hC : C = {y} := by rw [← ins_del (y := y) v4 hr.2.2 rfl, h0]; rfl
      apply hne; subst hC
      simp only [Arc.over.injEq, and_true]; omega
    exact ⟨by omega, by omega, by omega, del_ne v4 hr.2.2 rfl hn, once_del v4, ix_sub v5⟩
  | ray g R =>
    simp only [Valid] at hh
    obtain ⟨v1, v2, v3⟩ := hh
    simp only [RelO] at hr
    simp only [ctO, Valid]
    exact ⟨by omega, once_del v2, by rw [ix_del, v3]⟩

include he in
theorem step_ctO {α β : ℕ} {y : Sy t e} {g g' : ℕ} {R R' : Finset (Sy t e)} (h : Step a e g R g' R') (hR : Once e R) (hR' : Once e R')
    (hr : RelO α β y (.ray g R)) (hr' : RelO α β y (.ray g' R')) : Step a e (g - α) (del y R) (g' - α) (del y R') := by
  simp only [RelO] at hr hr'
  obtain ⟨A, hA, hi, h5⟩ := step_del (y := y) h hR hR' hr.2.2 hr'.2.2 rfl rfl
  rcases h5 with ⟨_, _, h5⟩ | ⟨h5, _⟩ | h5
  · exact ⟨A, hA, by omega, hi⟩
  · exact absurd h5.symm (sh_ne he _)
  · exact absurd h5.symm (sh_ne he _)

include he in
theorem fit_ctO {D : Finset (Fin t)} {α β : ℕ} {y : Sy t e} {h h' : Arc (Sy t e)} (hh : Valid a e D h) (hh' : Valid a e D h')
    (hr : RelO α β y h) (hr' : RelO α β y h') (hf : Fit a e h h') : Fit a e (ctO α y h) (ctO α y h') := by
  cases h <;> cases h' <;> simp only [Fit, ctO, Valid] at hf hh hh' ⊢
  · rcases hf with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h3⟩
    · exact .inl ⟨by omega, by omega, del_mono h3⟩
    · exact .inr (.inl ⟨by omega, by omega, del_mono h3⟩)
    · exact .inr (.inr ⟨by omega, del_disj h3⟩)
  · rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact .inl ⟨by omega, del_mono h2⟩
    · exact .inr (.inl ⟨by omega, del_bk h2⟩)
    · exact .inr (.inr ⟨by omega, by omega, del_disj h3⟩)
  · rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨by omega, del_mono h2⟩
    · exact .inr ⟨by omega, del_bk h2⟩
  · rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact .inl ⟨by omega, del_mono h2⟩
    · exact .inr (.inl ⟨by omega, del_bk h2⟩)
    · exact .inr (.inr ⟨by omega, by omega, del_disj h3⟩)
  · rcases hf with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact .inl ⟨by omega, by omega, del_mono h3⟩
    · exact .inr ⟨by omega, by omega, del_mono h3⟩
  · exact ⟨by omega, by omega, del_mono hf.2.2⟩
  · rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨by omega, del_mono h2⟩
    · exact .inr ⟨by omega, del_bk h2⟩
  · exact ⟨by omega, by omega, del_mono hf.2.2⟩
  · rcases hf with hf | hf
    · exact .inl (step_ctO he hf hh.2.1 hh'.2.1 hr hr')
    · exact .inr (step_ctO he hf hh'.2.1 hh.2.1 hr' hr)

end HXL85FLAG

namespace HXL85FLAG

open L85Punct L85Punct.F L85Punct.Pn L85Punct.Pu L85Flag

variable {t : ℕ} {a : Fin t → ℕ} {e : ℕ} (ha : ∀ i, 1 ≤ a i) (he : 2 ≤ e)

theorem wt_mono {C C' : Finset (Sy t e)} (h : C ⊆ C') : wt a e C ≤ wt a e C' := Finset.sum_le_sum_of_subset h

include ha in
theorem wt_lt {C C' : Finset (Sy t e)} (h : C ⊆ C') (hne : C ≠ C') : wt a e C < wt a e C' := by
  obtain ⟨s, hs, hs'⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨h, hne⟩)
  exact Finset.sum_lt_sum_of_subset h hs hs' (ha s.1) (fun _ _ _ => Nat.zero_le _)

theorem wt_le_of_mem {C : Finset (Sy t e)} {s : Sy t e} (h : s ∈ C) : a s.1 ≤ wt a e C :=
  Finset.single_le_sum (f := fun s : Sy t e => a s.1) (fun _ _ => Nat.zero_le _) h

include he in
/-- if the second ray lies between the other two, then the tiles that turn from the first to the second turn also from the
first to the third -/
theorem step_trans (ha : ∀ i, 1 ≤ a i) {g g2 g3 : ℕ} {R R2 R3 : Finset (Sy t e)} (hR : Once e R) (hR3 : Once e R3) {A : Finset (Sy t e)} (hA : A ⊆ R) (hg : g2 = g + wt a e A)
    (h2 : R2 = R.image (tw (turn e) A)) (h23 : Step a e g2 R2 g3 R3) (h13 : Step a e g R g3 R3) : ∀ y ∈ A, turn e y ∈ R3 := by
  obtain ⟨A2, hA2, hg3, h3⟩ := h23
  obtain ⟨A3, hA3, hg3', h3'⟩ := h13
  set P := R.filter fun z => tw (turn e) A z ∈ A2 with hP
  have hinj : Set.InjOn (tw (turn e) A) (R : Set (Sy t e)) := fun z hz z' hz' h => hR z hz z' hz' (by
    have := congrArg Prod.fst h; rwa [tw_fst, tw_fst] at this)
  have hPA : P.image (tw (turn e) A) = A2 := by
    ext s
    simp only [hP, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨z, ⟨_, hz⟩, rfl⟩; exact hz
    · intro hs
      have := hA2 hs
      rw [h2] at this
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 this
      exact ⟨z, ⟨hz, hs⟩, rfl⟩
  have hwP : wt a e P = wt a e A2 := by
    rw [← hPA]
    unfold wt
    rw [Finset.sum_image fun z hz z' hz' h => hinj (Finset.mem_filter.1 hz).1 (Finset.mem_filter.1 hz').1 h]
    exact Finset.sum_congr rfl fun z _ => by rw [tw_fst]
  have hsub : A3 ⊆ A ∪ P := by
    intro z hz
    by_contra hn
    rw [Finset.mem_union, not_or] at hn
    have hzR := hA3 hz
    have t1 : tw (turn e) A z = z := ite_eq_right hn.1
    have t2 : z ∉ A2 := fun h => hn.2 (Finset.mem_filter.2 ⟨hzR, by rwa [t1]⟩)
    have m1 : z ∈ R3 := by
      rw [h3, h2]
      exact Finset.mem_image.2 ⟨z, Finset.mem_image.2 ⟨z, hzR, t1⟩, ite_eq_right t2⟩
    have m2 : turn e z ∈ R3 := by
      rw [h3']; exact Finset.mem_image.2 ⟨z, hzR, ite_eq_left hz⟩
    exact sh_ne he z (hR3 _ m2 _ m1 rfl)
  have hw1 : wt a e (A ∪ P) ≤ wt a e A + wt a e P := by
    unfold wt; rw [← Finset.sum_union_inter]; exact Nat.le_add_right _ _
  have heq : A3 = A ∪ P := by
    by_contra hne
    have := wt_lt ha hsub hne; omega
  intro y hy
  rw [h3']
  exact Finset.mem_image.2 ⟨y, hA hy, ite_eq_left (by rw [heq]; exact Finset.mem_union_left _ hy)⟩

/-- the tilings with the tiles of the index set `D` -/
def Tl (a : Fin t → ℕ) (D : Finset (Fin t)) (p : Pn (Sy t e)) : Prop :=
  VP (fun s => a s.1) p ∧ ((tlP p).map Prod.fst).Nodup ∧ ((tlP p).map Prod.fst).toFinset = D

include ha in
theorem tl_size {D : Finset (Fin t)} {p : Pn (Sy t e)} (h : Tl a D p) : lvP p + 1 = size a D := by
  rw [lvP_eq p h.1 fun s => ha s.1, size, ← h.2.2, List.sum_toFinset _ h.2.1, List.map_map]; rfl

theorem tl_not {D : Finset (Fin t)} {p : Pn (Sy t e)} (h : Tl a D p) {s : Sy t e} (hs : s.1 ∉ D) : s ∉ tlP p := fun h' =>
  hs (by rw [← h.2.2]; exact List.mem_toFinset.2 (List.mem_map_of_mem h'))

theorem tl_ins {D : Finset (Fin t)} {p p' : Pn (Sy t e)} {i : Fin t} (hi : i ∈ D) (h : Tl a (D.erase i) p) {s : Sy t e} (hs : s.1 = i)
    (hv : VP (fun s => a s.1) p') (hp : (tlP p').Perm (s :: tlP p)) : Tl a D p' := by
  have h1 := hp.map Prod.fst
  simp only [List.map_cons, hs] at h1
  refine ⟨hv, h1.nodup_iff.2 (List.nodup_cons.2 ⟨fun h' => ?_, h.2.1⟩), ?_⟩
  · have := List.mem_toFinset.2 h'
    rw [h.2.2] at this; simp at this
  · rw [List.toFinset_eq_of_perm _ _ h1, List.toFinset_cons, h.2.2, Finset.insert_erase hi]

/-- the claim that is proved by induction on the number of tiles -/
def Ext (a : Fin t → ℕ) (e : ℕ) (D : Finset (Fin t)) : Prop :=
  ∀ H : Finset (Arc (Sy t e)), (∀ h ∈ H, Valid a e D h) → (∀ h ∈ H, ∀ h' ∈ H, Fit a e h h') → ∃ p, Tl a D p ∧ ∀ h ∈ H, h ∈ DP (turn e) 0 ∅ p

include ha he in
/-- a cut with one tile that fits -/
theorem stepA {D : Finset (Fin t)} {q : ℕ} {y : Sy t e} (ih : Ext a e (D.erase y.1)) {H : Finset (Arc (Sy t e))} (hH : ∀ h ∈ H, Valid a e D h)
    (hF : ∀ h ∈ H, ∀ h' ∈ H, Fit a e h h') (hy : Valid a e D (.cut q (q + a y.1 + 1) {y})) (hyF : ∀ h ∈ H, Fit a e (.cut q (q + a y.1 + 1) {y}) h) :
    ∃ p, Tl a D p ∧ ∀ h ∈ H, h ∈ DP (turn e) 0 ∅ p := by
  have hyD : y.1 ∈ D := hy.2.2.2.2 (mem_ix.2 ⟨y, Finset.mem_singleton_self _, rfl⟩)
  have hq : q + a y.1 + 1 < size a D := hy.1
  obtain ⟨p, hp, hpH⟩ := ih ((H.erase (.cut q (q + a y.1 + 1) {y})).image (ctC a q y)) (by
    refine Finset.forall_mem_image.2 fun h hh => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hh
    exact valid_ctC ha hyD hq (hH h h2) (rel_of (hH h h2) (hyF h h2) h1) h1) (by
    refine Finset.forall_mem_image.2 fun h hh => Finset.forall_mem_image.2 fun h' hh' => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hh
    obtain ⟨h1', h2'⟩ := Finset.mem_erase.1 hh'
    exact fit_ctC he (hH h h2) (hH h' h2') (rel_of (hH h h2) (hyF h h2) h1) (rel_of (hH h' h2') (hyF h' h2') h1') (hF h h2 h' h2'))
  have hs := tl_size ha hp
  have hs' := size_erase (a := a) hyD
  have hq' : q < lvP p := by omega
  have hny : y.1 ∉ D.erase y.1 := by simp
  refine ⟨graftP (bk e) (fun s => a s.1) p q y, ?_, fun h hh => ?_⟩
  · rcases tlP_graft (w := fun s : Sy t e => a s.1) (bk := bk e) p q y hp.1 hq' with h | h
    · exact tl_ins hyD hp rfl (VP_graft p q y hp.1) h
    · exact tl_ins hyD hp (s := bk e y) rfl (VP_graft p q y hp.1) h
  · by_cases h1 : h = .cut q (q + a y.1 + 1) {y}
    · have := ear_graft (w := fun s : Sy t e => a s.1) (sh := turn e) (bk := bk e) (fun s => ha s.1) sh_bk (fun s => rfl) p 0 q ∅ y hp.1 hq'
      rw [zero_add] at this
      rw [h1]; exact this
    · have hr := rel_of (hH h hh) (hyF h hh) h1
      have := DP_graft (w := fun s : Sy t e => a s.1) (sh := turn e) (bk := bk e) (fun s => ha s.1) sh_bk (fun s => rfl) p 0 q ∅ y hp.1 hq' (tl_not hp hny)
        (tl_not hp (s := bk e y) hny) (by simp) _ (hpH _ (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨h1, hh⟩)))
      rw [zero_add, lam_ctC ha (hH h hh) hr] at this
      exact this

include ha he in
/-- a cut over the base with one tile that fits -/
theorem stepB {D : Finset (Fin t)} {α β : ℕ} {y : Sy t e} (ih : Ext a e (D.erase y.1)) {H : Finset (Arc (Sy t e))} (hH : ∀ h ∈ H, Valid a e D h)
    (hF : ∀ h ∈ H, ∀ h' ∈ H, Fit a e h h') (hy : Valid a e D (.over α β {y})) (hyF : ∀ h ∈ H, Fit a e (.over α β {y}) h) :
    ∃ p, Tl a D p ∧ ∀ h ∈ H, h ∈ DP (turn e) 0 ∅ p := by
  have hyD : y.1 ∈ D := hy.2.2.2.2.2 (mem_ix.2 ⟨y, Finset.mem_singleton_self _, rfl⟩)
  obtain ⟨p, hp, hpH⟩ := ih ((H.erase (.over α β {y})).image (ctO α y)) (by
    refine Finset.forall_mem_image.2 fun h hh => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hh
    exact valid_ctO hy hyD (hH h h2) (relO_of hy (hH h h2) (hyF h h2) h1) h1 ha) (by
    refine Finset.forall_mem_image.2 fun h hh => Finset.forall_mem_image.2 fun h' hh' => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hh
    obtain ⟨h1', h2'⟩ := Finset.mem_erase.1 hh'
    exact fit_ctO he (hH h h2) (hH h' h2') (relO_of hy (hH h h2) (hyF h h2) h1) (relO_of hy (hH h' h2') (hyF h' h2') h1') (hF h h2 h' h2'))
  have hs := tl_size ha hp
  have hs' := size_erase (a := a) hyD
  have h1y := wt_one (a := a) y
  have hy' := hy
  simp only [Valid] at hy'
  have hny : y.1 ∉ D.erase y.1 := by simp
  obtain ⟨b1, b2, b3, b4⟩ := base_ear (w := fun s : Sy t e => a s.1) (sh := turn e) (fun s => ha s.1) p y α (size a D - 1 - β) (by omega) hp.1 (tl_not hp hny)
  refine ⟨_, tl_ins hyD hp rfl b1 (by rw [b2]), fun h hh => ?_⟩
  by_cases h1 : h = .over α β {y}
  · rw [h1]; rwa [show α + lvP p = β by omega] at b3
  · have hr := relO_of hy (hH h hh) (hyF h hh) h1
    have := b4 _ (hpH _ (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨h1, hh⟩)))
    rwa [add_ctO (hH h hh) hr] at this

include ha he in
/-- only rays, and one tile `y` between the ray at `g` and the next ray, at `g + a y` -/
theorem stepC {D : Finset (Fin t)} {g : ℕ} {y : Sy t e} {R : Finset (Sy t e)} (ih : Ext a e (D.erase y.1)) {H : Finset (Arc (Sy t e))} (hH : ∀ h ∈ H, Valid a e D h)
    (hF : ∀ h ∈ H, ∀ h' ∈ H, Fit a e h h') (hray : ∀ h ∈ H, ∃ g' R', h = .ray g' R') (hR : Arc.ray g R ∈ H)
    (hgD : g + a y.1 < size a D)
    (hy : ∀ g' R', Arc.ray g' R' ∈ H → (g < g' ∧ g + a y.1 ≤ g' ∧ y ∈ R') ∨ (g' ≤ g ∧ bk e y ∈ R')) :
    ∃ p, Tl a D p ∧ ∀ h ∈ H, h ∈ DP (turn e) 0 ∅ p := by
  have hv : ∀ g' R', Arc.ray g' R' ∈ H → g' < size a D ∧ Once e R' ∧ ix e R' = D := fun g' R' h => hH _ h
  have hgy : bk e y ∈ R := by
    rcases hy _ _ hR with ⟨h, _⟩ | ⟨_, h⟩
    · omega
    · exact h
  have hyD : y.1 ∈ D := by
    rw [← (hv _ _ hR).2.2]; exact mem_ix.2 ⟨_, hgy, rfl⟩
  have hs' := size_erase (a := a) hyD
  have hay := ha y.1
  have hny : y.1 ∉ D.erase y.1 := by simp
  obtain ⟨p, hp, hpH⟩ := ih (H.image (ctC a g y)) (by
    refine Finset.forall_mem_image.2 fun h hh => ?_
    obtain ⟨g', R', rfl⟩ := hray h hh
    obtain ⟨v1, v2, v3⟩ := hv _ _ hh
    refine ⟨?_, once_del v2, by rw [ix_del, v3]⟩
    unfold dn
    rcases hy _ _ hh with ⟨h1, h2, _⟩ | ⟨h1, _⟩ <;> split_ifs <;> omega) (by
    refine Finset.forall_mem_image.2 fun h hh => Finset.forall_mem_image.2 fun h' hh' => ?_
    have hf := hF h hh h' hh'
    obtain ⟨g1, R1, rfl⟩ := hray h hh
    obtain ⟨g2, R2, rfl⟩ := hray h' hh'
    rcases hf with hf | hf
    · exact .inl (step_dn he hf (hv _ _ hh).2.1 (hv _ _ hh').2.1 (hy _ _ hh) (hy _ _ hh'))
    · exact .inr (step_dn he hf (hv _ _ hh').2.1 (hv _ _ hh).2.1 (hy _ _ hh') (hy _ _ hh)))
  have h0 := hpH _ (Finset.mem_image_of_mem _ hR)
  simp only [ctC, dn, lt_irrefl, ite_false] at h0
  rw [show g = 0 + g by omega] at h0
  obtain ⟨b1, b2, b3, b4⟩ := wedge (w := fun s : Sy t e => a s.1) (sh := turn e) (bk := bk e) (fun s => ha s.1) sh_bk (fun s => rfl) p 0 g ∅ y _ hp.1
    (tl_not hp (s := bk e y) hny) (by simp) h0
  refine ⟨_, tl_ins hyD hp (s := bk e y) rfl b1 b2, fun h hh => ?_⟩
  obtain ⟨g', R', rfl⟩ := hray h hh
  have h1 := hpH _ (Finset.mem_image_of_mem _ hh)
  simp only [ctC] at h1
  have h2 := b4 _ _ h1
  rcases hy _ _ hh with ⟨h3, h4, h5⟩ | ⟨h3, h5⟩
  · have := h2.2 (by unfold dn; rw [ite_eq_left h3]; omega)
    rw [ins_del (y := y) (hv _ _ hh).2.1 h5 rfl] at this
    unfold dn at this
    rw [ite_eq_left h3] at this
    rwa [show g' - a y.1 + a y.1 = g' by omega] at this
  · have := h2.1 (by unfold dn; rw [ite_eq_right (by omega)]; omega)
    rw [ins_del (y := y) (hv _ _ hh).2.1 h5 rfl] at this
    unfold dn at this
    rwa [ite_eq_right (show ¬ g < g' by omega)] at this

include ha in
/-- the case of one tile -/
theorem ext_one {i : Fin t} : Ext a e {i} := by
  intro H hH hF
  have hs : size a {i} = a i := by simp [size]
  have hray : ∀ h ∈ H, ∃ g φ, h = .ray g {(i, φ)} := by
    intro h hh
    have hv := hH h hh
    have h1 : ∀ C : Finset (Sy t e), C.Nonempty → ix e C ⊆ {i} → a i ≤ wt a e C := by
      intro C ⟨s, hs⟩ h
      have := Finset.mem_singleton.1 (h (mem_ix.2 ⟨s, hs, rfl⟩))
      rw [← this]; exact wt_le_of_mem hs
    cases h with
    | cut lo hi C =>
      simp only [Valid] at hv
      have := h1 C hv.2.2.1 hv.2.2.2.2; omega
    | «over» lo hi C =>
      simp only [Valid] at hv
      have := h1 C hv.2.2.2.1 hv.2.2.2.2.2; omega
    | ray g R =>
      simp only [Valid] at hv
      obtain ⟨_, v2, v3⟩ := hv
      obtain ⟨s, hs, hs'⟩ := mem_ix.1 (show i ∈ ix e R by rw [v3]; simp)
      refine ⟨g, s.2, ?_⟩
      congr 1
      ext s'
      rw [Finset.mem_singleton]
      constructor
      · intro h
        have := Finset.mem_singleton.1 (show s'.1 ∈ ({i} : Finset (Fin t)) by rw [← v3]; exact mem_ix.2 ⟨s', h, rfl⟩)
        rw [v2 _ h _ hs (this.trans hs'.symm)]; exact Prod.ext hs' rfl
      · rintro rfl; rwa [show (i, s.2) = s from Prod.ext hs'.symm rfl]
  -- one ray that holds all data
  obtain ⟨g, φ, hg, hall⟩ : ∃ (g : ℕ) (φ : ZMod e), g < a i ∧ ∀ h ∈ H, h = Arc.ray g {(i, φ)} := by
    rcases H.eq_empty_or_nonempty with rfl | ⟨h, hh⟩
    · exact ⟨0, 0, ha i, by simp⟩
    · obtain ⟨g, φ, rfl⟩ := hray h hh
      have hv := hH _ hh
      simp only [Valid, hs] at hv
      refine ⟨g, φ, hv.1, fun h' hh' => ?_⟩
      obtain ⟨g', φ', rfl⟩ := hray h' hh'
      have hv' := hH _ hh'
      simp only [Valid, hs] at hv'
      have key : ∀ g φ g' φ', g' < a i → Step a e g {(i, φ)} g' {(i, φ')} → Arc.ray g' {(i, φ')} = (Arc.ray g {(i, φ)} : Arc (Sy t e)) := by
        rintro g φ g' φ' hg' ⟨A, hA, h1, h2⟩
        rcases Finset.subset_singleton_iff.1 hA with rfl | rfl
        · simp only [wt, Finset.sum_empty, add_zero] at h1
          rw [h1, h2]; simp [tw]
        · rw [wt_one] at h1; simp only at h1; omega
      rcases hF _ hh _ hh' with h | h
      · exact key _ _ _ _ hv'.1 h
      · exact (key _ _ _ _ hv.1 h).symm
  have hl := fun n => lvs_ok (S := Sy t e) (w := fun s => a s.1) n
  refine ⟨.two (i, φ) (lvs g) (.leaf .nil) (lvs (a i - 1 - g)), ⟨⟨?_, rfl, (hl _).2.1, trivial, (hl _).2.1⟩, ?_, ?_⟩, fun h hh => ?_⟩
  · rw [(hl _).1, (hl _).1]; simp only; omega
  · simp [tlP, (hl _).2.2, tl]
  · simp [tlP, (hl _).2.2, tl]
  · rw [hall h hh]
    refine mem_two.2 (.inr (.inr (.inl ?_)))
    simp [lv_lvs, (hl _).2.2, con, tl]

/-- the cut with the one tile `y` whose first gap is `s`; the phase of `y` is read when the cut starts at the gap `s - M` -/
def ear (a : Fin t → ℕ) (e M s : ℕ) (y : Sy t e) : Arc (Sy t e) :=
  if s + a y.1 + 1 < M then .cut s (s + a y.1 + 1) {turn e y} else .over (s + a y.1 + 1 - M) s {y}

theorem once_one (y : Sy t e) : Once e {y} := by
  intro s hs s' hs' _; rw [Finset.mem_singleton.1 hs, Finset.mem_singleton.1 hs']

theorem ix_one (y : Sy t e) : ix e {y} = {y.1} := by simp [ix]

theorem img_bk (y : Sy t e) : ({turn e y} : Finset (Sy t e)).image (bk e) = {y} := by simp [bk_sh]

include ha he in

theorem stepAB {D : Finset (Fin t)} {s : ℕ} {y : Sy t e} (hyD : y.1 ∈ D) (hs : s < size a D) (hD : a y.1 < size a D) (ih : Ext a e (D.erase y.1))
    {H : Finset (Arc (Sy t e))} (hH : ∀ h ∈ H, Valid a e D h) (hF : ∀ h ∈ H, ∀ h' ∈ H, Fit a e h h') (hyF : ∀ h ∈ H, Fit a e (ear a e (size a D) s y) h) :
    ∃ p, Tl a D p ∧ ∀ h ∈ H, h ∈ DP (turn e) 0 ∅ p := by
  unfold ear at hyF
  split_ifs at hyF with h
  · refine stepA (y := turn e y) (q := s) ha he ih hH hF ⟨h, ?_, by simp, once_one _, by rw [ix_one, sh_fst]; simpa using hyD⟩ hyF
    rw [wt_one]; simp only [sh_fst]; omega
  · refine stepB ha he ih hH hF ⟨by omega, hs, ?_, by simp, once_one _, by rw [ix_one]; simpa using hyD⟩ hyF
    rw [wt_one]; omega

/-- the symbols below a cut (none for a ray) -/
def below : Arc (Sy t e) → Finset (Sy t e)
  | .cut _ _ C => C
  | .over _ _ C => C
  | .ray _ _ => ∅

include ha he in
/-- each set of data that fit in pairs lies in the data of one tiling -/
theorem ext_all : ∀ (n : ℕ) (D : Finset (Fin t)), D.card = n → D.Nonempty → Ext a e D := by
  intro n
  induction n with
  | zero => intro D h hD; exact absurd h (Finset.card_pos.2 hD).ne'
  | succ n ihn =>
    intro D hn hDne
    by_cases h1 : n = 0
    · subst h1
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hn
      exact ext_one ha
    have ih : ∀ i ∈ D, Ext a e (D.erase i) := fun i hi =>
      ihn _ (by rw [Finset.card_erase_of_mem hi, hn]; rfl) (Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hi, hn]; simp only [Nat.add_sub_cancel]; omega))
    have hlt : ∀ i ∈ D, a i < size a D := fun i hi => by
      rw [size_erase hi]
      obtain ⟨j, hj⟩ : (D.erase i).Nonempty := Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hi, hn]; simp only [Nat.add_sub_cancel]; omega)
      have : a j ≤ size a (D.erase i) := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hj
      have := ha j; omega
    intro H hH hF
    by_cases hc : ∃ c ∈ H, (below c).Nonempty
    · -- a cut with the least number of tiles
      obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image (H.filter fun c => (below c).Nonempty) (fun c => (below c).card)
        (by obtain ⟨c, h1, h2⟩ := hc; exact ⟨c, Finset.mem_filter.2 ⟨h1, h2⟩⟩)
      obtain ⟨hcH, y, hy⟩ := Finset.mem_filter.1 hc
      have hvc := hH c hcH
      have hm : ∀ h ∈ H, (below h).Nonempty → below h ⊆ below c → below h = below c := fun h hh h1 h2 =>
        Finset.eq_of_subset_of_card_le h2 (hmin h (Finset.mem_filter.2 ⟨hh, h1⟩))
      cases c with
      | ray g R => simp [below] at hy
      | cut lo hi C =>
        simp only [below] at hy hm
        simp only [Valid] at hvc
        obtain ⟨v1, v2, v3, v4, v5⟩ := hvc
        have hyD : y.1 ∈ D := v5 (mem_ix.2 ⟨y, hy, rfl⟩)
        have hyw : a y.1 ≤ wt a e C := wt_le_of_mem hy
        refine stepA (q := lo) (y := y) ha he (ih _ hyD) hH hF ⟨by omega, by rw [wt_one]; omega, by simp, once_one _, by rw [ix_one]; simpa using hyD⟩ fun h hh => ?_
        have hf := hF _ hcH h hh
        have hvh := hH h hh
        have hdy : ∀ C', Disjoint (ix e C) (ix e C') → Disjoint (ix e {y}) (ix e C') := fun C' h =>
          Finset.disjoint_of_subset_left (ix_mono (Finset.singleton_subset_iff.2 hy)) h
        cases h with
        | cut lo' hi' C' =>
          simp only [Fit, Valid] at hf hvh ⊢
          rcases hf with ⟨f1, f2, f3⟩ | ⟨f1, f2, f3⟩ | ⟨f1, f2⟩
          · have := hm _ hh hvh.2.2.1 f3
            simp only [below] at this
            rw [this] at hvh ⊢
            exact .inr (.inl ⟨by omega, by omega, Finset.singleton_subset_iff.2 hy⟩)
          · exact .inr (.inl ⟨f1, by omega, Finset.singleton_subset_iff.2 (f3 hy)⟩)
          · exact .inr (.inr ⟨by omega, hdy _ f2⟩)
        | «over» lo' hi' C' =>
          simp only [Fit] at hf ⊢
          rcases hf with ⟨f1, f2⟩ | ⟨f1, f2⟩ | ⟨f1, f2, f3⟩
          · exact .inl ⟨by omega, Finset.singleton_subset_iff.2 (f2 hy)⟩
          · refine .inr (.inl ⟨f1, ?_⟩)
            rw [Finset.image_singleton]; exact Finset.singleton_subset_iff.2 (f2 (Finset.mem_image_of_mem _ hy))
          · exact .inr (.inr ⟨f1, by omega, hdy _ f3⟩)
        | ray g R =>
          simp only [Fit] at hf ⊢
          rcases hf with ⟨f1, f2⟩ | ⟨f1, f2⟩
          · exact .inl ⟨by omega, Finset.singleton_subset_iff.2 (f2 hy)⟩
          · refine .inr ⟨f1, ?_⟩
            rw [Finset.image_singleton]; exact Finset.singleton_subset_iff.2 (f2 (Finset.mem_image_of_mem _ hy))
      | «over» lo hi C =>
        simp only [below] at hy hm
        simp only [Valid] at hvc
        obtain ⟨v0, v1, v2, v3, v4, v5⟩ := hvc
        have hyD : y.1 ∈ D := v5 (mem_ix.2 ⟨y, hy, rfl⟩)
        have hyw : a y.1 ≤ wt a e C := wt_le_of_mem hy
        refine stepAB (s := hi) (y := y) ha he hyD v1 (hlt _ hyD) (ih _ hyD) hH hF fun h hh => ?_
        have hf := hF _ hcH h hh
        have hvh := hH h hh
        have hdy : ∀ C', Disjoint (ix e C') (ix e C) → Disjoint (ix e {y}) (ix e C') := fun C' h =>
          Finset.disjoint_of_subset_left (ix_mono (Finset.singleton_subset_iff.2 hy)) h.symm
        have hdy' : ∀ C', Disjoint (ix e C') (ix e C) → Disjoint (ix e {turn e y}) (ix e C') := fun C' h => by
          have := hdy C' h; rw [ix_one] at this ⊢; exact this
        unfold ear
        cases h with
        | cut lo' hi' C' =>
          simp only [Fit, Valid] at hf hvh
          rcases hf with ⟨f1, f2⟩ | ⟨f1, f2⟩ | ⟨f1, f2, f3⟩
          · exfalso
            have := hm _ hh hvh.2.2.1 f2
            simp only [below] at this
            rw [this] at hvh; omega
          · exfalso
            have hcard : (C'.image (bk e)).card = C'.card := Finset.card_image_of_injective _ fun s s' h => by rw [← sh_bk s, h, sh_bk]
            have hle := hmin _ (Finset.mem_filter.2 ⟨hh, hvh.2.2.1⟩)
            simp only [below] at hle
            have := Finset.eq_of_subset_of_card_le f2 (by rw [hcard]; exact hle)
            have hw : wt a e C' = wt a e C := by
              rw [← this]; unfold wt
              rw [Finset.sum_image fun s _ s' _ h => by rw [← sh_bk s, h, sh_bk]]; rfl
            omega
          · split_ifs
            · exact .inr (.inr ⟨.inr f2, hdy' _ f3⟩)
            · exact .inr (.inr ⟨by omega, f2, (hdy _ f3).symm⟩)
        | «over» lo' hi' C' =>
          simp only [Fit, Valid] at hf hvh
          rcases hf with ⟨f1, f2, f3⟩ | ⟨f1, f2, f3⟩
          · split_ifs
            · refine .inr (.inl ⟨f2, ?_⟩)
              rw [img_bk]; exact Finset.singleton_subset_iff.2 (f3 hy)
            · exact .inl ⟨by omega, f2, Finset.singleton_subset_iff.2 (f3 hy)⟩
          · have := hm _ hh hvh.2.2.2.1 f3
            simp only [below] at this
            rw [this] at hvh ⊢
            split_ifs
            · refine .inr (.inl ⟨by omega, ?_⟩)
              rw [img_bk]; exact Finset.singleton_subset_iff.2 hy
            · exact .inl ⟨by omega, by omega, Finset.singleton_subset_iff.2 hy⟩
        | ray g R =>
          simp only [Fit] at hf
          obtain ⟨f1, f2, f3⟩ := hf
          split_ifs
          · refine .inr ⟨f2, ?_⟩
            rw [img_bk]; exact Finset.singleton_subset_iff.2 (f3 hy)
          · exact ⟨by omega, f2, Finset.singleton_subset_iff.2 (f3 hy)⟩
    · -- only rays
      have hray : ∀ h ∈ H, ∃ g R, h = .ray g R := by
        intro h hh
        have hv := hH h hh
        cases h with
        | cut lo hi C => exact absurd ⟨_, hh, hv.2.2.1⟩ hc
        | «over» lo hi C => exact absurd ⟨_, hh, hv.2.2.2.1⟩ hc
        | ray g R => exact ⟨g, R, rfl⟩
      rcases H.eq_empty_or_nonempty with rfl | hHne
      · obtain ⟨i, hi⟩ := hDne
        exact stepAB (s := 0) (y := (i, 0)) ha he hi (lt_of_le_of_lt (Nat.zero_le _) (hlt i hi)) (hlt i hi) (ih _ hi) hH hF (by simp)
      -- the least ray
      let gp : Arc (Sy t e) → ℕ := fun h => match h with | .ray g _ => g | .cut _ _ _ => 0 | .over _ _ _ => 0
      obtain ⟨h0, hh0, hmin⟩ := Finset.exists_min_image H gp hHne
      obtain ⟨g, R, rfl⟩ := hray h0 hh0
      have hvR := hH _ hh0
      simp only [Valid] at hvR
      -- a ray at the same gap is the same ray
      have hsame : ∀ R', Arc.ray g R' ∈ H → R' = R := by
        have key : ∀ (R R' : Finset (Sy t e)), Step a e g R g R' → R' = R := by
          rintro R R' ⟨A, hA, h1, h2⟩
          have : A = ∅ := by
            by_contra h
            obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.2 h
            have := wt_le_of_mem (a := a) hs; have := ha s.1; omega
          rw [h2, this]
          conv_rhs => rw [← Finset.image_id (s := R)]
          exact Finset.image_congr fun s _ => by simp [tw]
        intro R' h
        rcases hF _ hh0 _ h with h | h
        · exact key _ _ h
        · exact (key _ _ h).symm
      by_cases hnext : ∃ h ∈ H, g < gp h
      · obtain ⟨h2, hh2, hmin2⟩ := Finset.exists_min_image (H.filter fun h => g < gp h) gp (by
          obtain ⟨h, h1, h2⟩ := hnext; exact ⟨h, Finset.mem_filter.2 ⟨h1, h2⟩⟩)
        obtain ⟨hh2, hg2⟩ := Finset.mem_filter.1 hh2
        obtain ⟨g2, R2, rfl⟩ := hray h2 hh2
        change g < g2 at hg2
        have hord : ∀ g' R' g'' R'', Arc.ray g' R' ∈ H → Arc.ray g'' R'' ∈ H → g' < g'' → Step a e g' R' g'' R'' := by
          intro g' R' g'' R'' h h' hl
          rcases hF _ h _ h' with h | ⟨A, _, h, _⟩
          · exact h
          · omega
        have hvR2 := hH _ hh2
        simp only [Valid] at hvR2
        obtain ⟨A, hA, hgA, hRA⟩ := hord _ _ _ _ hh0 hh2 hg2
        have hAne : A.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp [wt] at hgA; omega
        obtain ⟨y, hy⟩ := hAne
        have hyD : y.1 ∈ D := by rw [← hvR.2.2]; exact mem_ix.2 ⟨y, hA hy, rfl⟩
        have hyw : a y.1 ≤ wt a e A := wt_le_of_mem hy
        have hay := ha y.1
        -- the tile `y` has turned at each later ray
        have hlater : ∀ g' R', Arc.ray g' R' ∈ H → g' = g ∧ R' = R ∨ (g2 ≤ g' ∧ turn e y ∈ R') := by
          intro g' R' h
          have h1 : g ≤ g' := hmin _ h
          rcases h1.eq_or_lt with rfl | h1
          · exact .inl ⟨rfl, hsame _ h⟩
          · have h3 : g2 ≤ g' := hmin2 _ (Finset.mem_filter.2 ⟨h, h1⟩)
            refine .inr ⟨h3, ?_⟩
            have hv' := hH _ h
            simp only [Valid] at hv'
            have h23 : Step a e g2 R2 g' R' := by
              rcases hF _ hh2 _ h with h' | h'
              · exact h'
              · obtain ⟨B, hB, h4, h5⟩ := h'
                have hB0 : B = ∅ := by
                  by_contra hne
                  obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.2 hne
                  have := wt_le_of_mem (a := a) hs; have := ha s.1; omega
                subst hB0
                refine ⟨∅, Finset.empty_subset _, by simp [wt] at h4 ⊢; omega, ?_⟩
                have hid : ∀ X : Finset (Sy t e), X.image (tw (turn e) ∅) = X := fun X => by
                  conv_rhs => rw [← Finset.image_id (s := X)]
                  exact Finset.image_congr fun s _ => by simp [tw]
                rw [hid] at h5 ⊢; exact h5.symm
            exact step_trans he ha hvR.2.1 hv'.2.1 hA hgA hRA h23 (hord _ _ _ _ hh0 h h1) y hy
        by_cases hsm : a y.1 = g2 - g
        · refine stepC (y := turn e y) (g := g) ha he (ih _ hyD) hH hF hray hh0 (by simp only [sh_fst]; omega) fun g' R' h => ?_
          rcases hlater g' R' h with ⟨rfl, rfl⟩ | ⟨h3, h4⟩
          · exact .inr ⟨le_rfl, by rw [bk_sh]; exact hA hy⟩
          · exact .inl ⟨by omega, by simp only [sh_fst]; omega, h4⟩
        · refine stepAB (s := g) (y := y) ha he hyD hvR.1 (hlt _ hyD) (ih _ hyD) hH hF fun h hh => ?_
          obtain ⟨g', R', rfl⟩ := hray h hh
          unfold ear
          rw [ite_eq_left (by omega)]
          rcases hlater g' R' hh with ⟨rfl, rfl⟩ | ⟨h3, h4⟩
          · refine .inr ⟨le_rfl, ?_⟩
            rw [img_bk]; exact Finset.singleton_subset_iff.2 (hA hy)
          · exact .inl ⟨by omega, Finset.singleton_subset_iff.2 h4⟩
      · -- one ray
        push Not at hnext
        obtain ⟨i, hi⟩ := hDne
        obtain ⟨y, hy, rfl⟩ := mem_ix.1 (show i ∈ ix e R by rw [hvR.2.2]; exact hi)
        refine stepAB (s := g) (y := y) ha he hi hvR.1 (hlt _ hi) (ih _ hi) hH hF fun h hh => ?_
        obtain ⟨g', R', rfl⟩ := hray h hh
        have h1 : g ≤ g' := hmin _ hh
        have h2 : g' ≤ g := hnext _ hh
        obtain rfl : g' = g := by omega
        obtain rfl := hsame _ hh
        unfold ear
        split_ifs
        · refine .inr ⟨le_rfl, ?_⟩
          rw [img_bk]; exact Finset.singleton_subset_iff.2 hy
        · have := hlt _ hi
          exact ⟨by omega, le_rfl, Finset.singleton_subset_iff.2 hy⟩

end HXL85FLAG

namespace HXL85FLAG

open L85Punct L85Punct.F L85Punct.Pn L85Punct.Pu L85Flag

variable {t : ℕ} {a : Fin t → ℕ} {e : ℕ} (ha : ∀ i, 1 ≤ a i) (he : 2 ≤ e)

/-! ### The data of a tiling fit in pairs -/

theorem mem_ix_con {k : F (Sy t e)} {i : Fin t} : i ∈ ix e (con k) ↔ i ∈ (tl k).map Prod.fst := by
  rw [mem_ix, List.mem_map]
  exact ⟨fun ⟨s, h, h'⟩ => ⟨s, mem_con.1 h, h'⟩, fun ⟨s, h, h'⟩ => ⟨s, mem_con.2 h, h'⟩⟩

theorem once_list {l : List (Sy t e)} (h : (l.map Prod.fst).Nodup) : Once e l.toFinset := fun _ hs _ hs' h' =>
  List.inj_on_of_nodup_map h (List.mem_toFinset.1 hs) (List.mem_toFinset.1 hs') h'

theorem wt_list {l : List (Sy t e)} (h : (l.map Prod.fst).Nodup) : wt a e l.toFinset = (l.map fun s => a s.1).sum := by
  unfold wt; rw [List.sum_toFinset _ (List.Nodup.of_map _ h)]

/-- two diagonals of a forest -/
def Lam (c c' : ℕ × ℕ × Finset (Sy t e)) : Prop :=
  (c.1 ≤ c'.1 ∧ c'.2.1 ≤ c.2.1 ∧ c'.2.2 ⊆ c.2.2) ∨ (c'.1 ≤ c.1 ∧ c.2.1 ≤ c'.2.1 ∧ c.2.2 ⊆ c'.2.2) ∨
    ((c.2.1 ≤ c'.1 ∨ c'.2.1 ≤ c.1) ∧ Disjoint (ix e c.2.2) (ix e c'.2.2))

theorem lam_symm {c c' : ℕ × ℕ × Finset (Sy t e)} (h : Lam c c') : Lam c' c := by
  rcases h with h | h | ⟨h, h'⟩
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr ⟨h.symm, h'.symm⟩)

include ha in
theorem forest_ok (k : F (Sy t e)) : ∀ (o : ℕ), V (fun s => a s.1) k → ((tl k).map Prod.fst).Nodup →
    (∀ c ∈ ar o k, c.2.1 = c.1 + 1 + wt a e c.2.2 ∧ c.2.2.Nonempty ∧ Once e c.2.2) ∧ ∀ c ∈ ar o k, ∀ c' ∈ ar o k, Lam c c' := by
  induction k with
  | nil => intro o _ _; simp [ar]
  | leaf r ih => intro o hv hn; exact ih (o + 1) hv hn
  | node y j r ihj ihr =>
    rintro o ⟨v1, v2, v3⟩ hn
    simp only [tl, List.map_cons, List.map_append] at hn
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 hn
    rw [List.mem_append, not_or] at n1
    obtain ⟨n3, n4, n5⟩ := List.nodup_append.1 n2
    obtain ⟨j1, j2⟩ := ihj o v2 n3
    obtain ⟨r1, r2⟩ := ihr (o + lv j) v3 n4
    have hw : ∀ s : Sy t e, 1 ≤ (fun s : Sy t e => a s.1) s := fun s => ha s.1
    have hcon : insert y (con j) = (y :: tl j).toFinset := by simp [con]
    have hyj : ((y :: tl j).map Prod.fst).Nodup := by
      rw [List.map_cons]; exact List.nodup_cons.2 ⟨n1.1, n3⟩
    have hdisj : ∀ C C' : Finset (Sy t e), C ⊆ insert y (con j) → C' ⊆ con r → Disjoint (ix e C) (ix e C') := by
      intro C C' h h'
      rw [Finset.disjoint_left]
      intro i hi hi'
      have h1 := mem_ix_con.1 (ix_mono h' hi')
      obtain ⟨s, hs, rfl⟩ := mem_ix.1 (ix_mono h hi)
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact n1.2 h1
      · exact n5 _ (List.mem_map_of_mem (mem_con.1 hs)) _ h1 rfl
    have top : ∀ c' ∈ ar o (node y j r), Lam (o, o + lv j, insert y (con j)) c' := by
      intro c' hc'
      simp only [ar, Finset.mem_insert, Finset.mem_union] at hc'
      rcases hc' with rfl | hc' | hc'
      · exact .inl ⟨le_rfl, le_rfl, Finset.Subset.rfl⟩
      · have hb := ar_bd hw v2 hc'
        exact .inl ⟨hb.1, hb.2.1, hb.2.2.2.1.trans (Finset.subset_insert _ _)⟩
      · have hb := ar_bd hw v3 hc'
        exact .inr (.inr ⟨.inl hb.1, hdisj _ _ Finset.Subset.rfl hb.2.2.2.1⟩)
    have jr : ∀ c ∈ ar o j, ∀ c' ∈ ar (o + lv j) r, Lam c c' := by
      intro c hc c' hc'
      have hb := ar_bd hw v2 hc
      have hb' := ar_bd hw v3 hc'
      exact .inr (.inr ⟨.inl (by omega), hdisj _ _ (hb.2.2.2.1.trans (Finset.subset_insert _ _)) hb'.2.2.2.1⟩)
    refine ⟨fun c hc => ?_, fun c hc c' hc' => ?_⟩
    · simp only [ar, Finset.mem_insert, Finset.mem_union] at hc
      rcases hc with rfl | hc | hc
      · refine ⟨?_, by simp, by rw [hcon]; exact once_list hyj⟩
        simp only
        rw [hcon, wt_list hyj, List.map_cons, List.sum_cons, lv_eq _ v2]
        change len j = a y.1 + 1 at v1
        omega
      · exact j1 c hc
      · exact r1 c hc
    · have hc0 := hc
      have hc0' := hc'
      simp only [ar, Finset.mem_insert, Finset.mem_union] at hc hc'
      rcases hc with rfl | hc | hc
      · exact top _ hc0'
      · rcases hc' with rfl | hc' | hc'
        · exact lam_symm (top _ hc0)
        · exact j2 c hc c' hc'
        · exact jr c hc c' hc'
      · rcases hc' with rfl | hc' | hc'
        · exact lam_symm (top _ hc0)
        · exact lam_symm (jr c' hc' c hc)
        · exact r2 c hc c' hc'

theorem once_image {C : Finset (Sy t e)} {f : Sy t e → Sy t e} (hf : ∀ s, (f s).1 = s.1) (h : Once e C) : Once e (C.image f) := by
  intro s hs s' hs' h'
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hs
  obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hs'
  rw [hf, hf] at h'
  rw [h z hz z' hz' h']

theorem ix_image {C : Finset (Sy t e)} {f : Sy t e → Sy t e} (hf : ∀ s, (f s).1 = s.1) : ix e (C.image f) = ix e C := by
  unfold ix; rw [Finset.image_image]; exact Finset.image_congr fun s _ => hf s

theorem wt_image {C : Finset (Sy t e)} {f : Sy t e → Sy t e} (hf : ∀ s, (f s).1 = s.1) (h : Once e C) : wt a e (C.image f) = wt a e C := by
  unfold wt
  rw [Finset.sum_image fun s hs s' hs' h' => h s hs s' hs' (by have := congrArg Prod.fst h'; rwa [hf, hf] at this)]
  exact Finset.sum_congr rfl fun s _ => by rw [hf]

theorem bk_img_sh (C : Finset (Sy t e)) : (C.image (turn e)).image (bk e) = C := by
  rw [Finset.image_image]
  conv_rhs => rw [← Finset.image_id (s := C)]
  exact Finset.image_congr fun s _ => bk_sh s

theorem once_union {C C' : Finset (Sy t e)} (h : Once e C) (h' : Once e C') (hd : Disjoint (ix e C) (ix e C')) : Once e (C ∪ C') := by
  intro s hs s' hs' e1
  have hn : ∀ s ∈ C, ∀ s' ∈ C', s.1 ≠ s'.1 := fun s hs s' hs' e2 =>
    Finset.disjoint_left.1 hd (mem_ix.2 ⟨s, hs, rfl⟩) (mem_ix.2 ⟨s', hs', e2.symm⟩)
  rcases Finset.mem_union.1 hs with hs | hs <;> rcases Finset.mem_union.1 hs' with hs' | hs'
  · exact h _ hs _ hs' e1
  · exact absurd e1 (hn _ hs _ hs')
  · exact absurd e1.symm (hn _ hs' _ hs)
  · exact h' _ hs _ hs' e1

theorem wt_union {C C' : Finset (Sy t e)} (hd : Disjoint (ix e C) (ix e C')) : wt a e (C ∪ C') = wt a e C + wt a e C' := by
  unfold wt
  refine Finset.sum_union (Finset.disjoint_left.2 fun s hs hs' => Finset.disjoint_left.1 hd (mem_ix.2 ⟨s, hs, rfl⟩) (mem_ix.2 ⟨s, hs', rfl⟩))

theorem ix_union {C C' : Finset (Sy t e)} : ix e (C ∪ C') = ix e C ∪ ix e C' := Finset.image_union _ _

/-- where a datum of a tiling read with the tiles `K` below the base lies -/
def Sits (o l : ℕ) (K : Finset (Sy t e)) : Arc (Sy t e) → Prop
  | .cut lo hi C => o ≤ lo ∧ hi ≤ o + l ∧ Disjoint (ix e C) (ix e K)
  | .over lo hi C => o ≤ lo ∧ hi ≤ o + l ∧ K ⊆ C
  | .ray g R => o ≤ g ∧ g ≤ o + l ∧ K ⊆ R

theorem lam_fit {lo hi lo' hi' : ℕ} {C C' : Finset (Sy t e)} (h : Lam (lo, hi, C) (lo', hi', C')) : Fit a e (.cut lo hi C) (.cut lo' hi' C') := h

theorem lam_fit' {d lo hi lo' hi' : ℕ} {C C' : Finset (Sy t e)} (h : Lam (lo, hi, C) (lo', hi', C')) (h1 : d ≤ lo) (h2 : d ≤ lo') :
    Fit a e (.cut (lo - d) (hi - d) (C.image (turn e))) (.cut (lo' - d) (hi' - d) (C'.image (turn e))) := by
  rcases h with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩ | ⟨h3, h5⟩
  · exact .inl ⟨by simp only at h3 h4; omega, by simp only at h3 h4; omega, Finset.image_subset_image h5⟩
  · exact .inr (.inl ⟨by simp only at h3 h4; omega, by simp only at h3 h4; omega, Finset.image_subset_image h5⟩)
  · refine .inr (.inr ⟨by simp only at h3; omega, ?_⟩)
    rwa [ix_image sh_fst, ix_image sh_fst]

/-- a cut below the slots before the inner part, against a datum of the inner part -/
theorem fit_before {o l lo hi : ℕ} {K C : Finset (Sy t e)} {c : Arc (Sy t e)} (h : Sits o l K c) (h1 : hi ≤ o) (h2 : C ⊆ K) :
    Fit a e (.cut lo hi C) c := by
  cases c with
  | cut lo' hi' C' => exact .inr (.inr ⟨.inl (h1.trans h.1), Finset.disjoint_of_subset_left (ix_mono h2) h.2.2.symm⟩)
  | «over» lo' hi' C' => exact .inl ⟨h1.trans h.1, h2.trans h.2.2⟩
  | ray g R => exact .inl ⟨h1.trans h.1, h2.trans h.2.2⟩

/-- the same for a cut below the slots after the inner part (its tiles are read one turn later) -/
theorem fit_after {o l lo hi : ℕ} {K C : Finset (Sy t e)} {c : Arc (Sy t e)} (h : Sits o l K c) (h1 : o + l ≤ lo) (h2 : C ⊆ K) :
    Fit a e (.cut lo hi (C.image (turn e))) c := by
  cases c with
  | cut lo' hi' C' =>
    refine .inr (.inr ⟨.inr (h.2.1.trans h1), ?_⟩)
    rw [ix_image sh_fst]; exact Finset.disjoint_of_subset_left (ix_mono h2) h.2.2.symm
  | «over» lo' hi' C' => exact .inr (.inl ⟨h.2.1.trans h1, by rw [bk_img_sh]; exact h2.trans h.2.2⟩)
  | ray g R => exact .inr ⟨h.2.1.trans h1, by rw [bk_img_sh]; exact h2.trans h.2.2⟩

/-- the cut over the base against a datum of the inner part -/
theorem fit_over {o l : ℕ} {K : Finset (Sy t e)} {c : Arc (Sy t e)} (h : Sits o l K c) : Fit a e (.over o (o + l) K) c := by
  cases c with
  | cut lo' hi' C' => exact .inr (.inr ⟨h.1, h.2.1, h.2.2⟩)
  | «over» lo' hi' C' => exact .inl ⟨h.1, h.2.1, h.2.2⟩
  | ray g R => exact ⟨h.1, h.2.1, h.2.2⟩

theorem ix_list {l : List (Sy t e)} {i : Fin t} : i ∈ ix e l.toFinset ↔ i ∈ l.map Prod.fst := by
  rw [mem_ix, List.mem_map]
  exact ⟨fun ⟨s, h, h'⟩ => ⟨s, List.mem_toFinset.1 h, h'⟩, fun ⟨s, h, h'⟩ => ⟨s, List.mem_toFinset.2 h, h'⟩⟩

/-- adding the tiles `L` to `K` when the tiles `L ++ R` are left -/
theorem add_list {K : Finset (Sy t e)} {L R : List (Sy t e)} (hn : ((L ++ R).map Prod.fst).Nodup) (hK : Once e K) (hd : Disjoint (ix e K) (ix e (L ++ R).toFinset)) :
    Once e (K ∪ L.toFinset) ∧ Disjoint (ix e (K ∪ L.toFinset)) (ix e R.toFinset) ∧
      ix e K ∪ ix e (L ++ R).toFinset = ix e (K ∪ L.toFinset) ∪ ix e R.toFinset ∧ wt a e (K ∪ L.toFinset) = wt a e K + (L.map fun s => a s.1).sum := by
  rw [List.map_append] at hn
  obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 hn
  have hLR : ix e (L ++ R).toFinset = ix e L.toFinset ∪ ix e R.toFinset := by rw [List.toFinset_append, ix_union]
  rw [hLR, Finset.disjoint_union_right] at hd
  have hLR' : Disjoint (ix e L.toFinset) (ix e R.toFinset) := Finset.disjoint_left.2 fun i hi hi' => n3 _ (ix_list.1 hi) _ (ix_list.1 hi') rfl
  refine ⟨once_union hK (once_list n1) hd.1, ?_, by rw [hLR, ix_union, Finset.union_assoc], by rw [wt_union hd.1, wt_list n1]⟩
  rw [ix_union, Finset.disjoint_union_left]; exact ⟨hd.2, hLR'⟩

/-- the ray after some of the tiles `C` have turned -/
theorem tw_sub {T C C' : Finset (Sy t e)} (_hT : Once e T) (_hC : C ⊆ T) (hC' : C' ⊆ T) (hd : Disjoint (ix e C') (ix e C)) : C' ⊆ T.image (tw (turn e) C) := by
  intro s hs
  refine Finset.mem_image.2 ⟨s, hC' hs, ite_eq_right fun h => ?_⟩
  exact Finset.disjoint_left.1 hd (mem_ix.2 ⟨s, hs, rfl⟩) (mem_ix.2 ⟨s, h, rfl⟩)

theorem step_two {T C C' : Finset (Sy t e)} (hT : Once e T) (hC : C ⊆ C') (hC' : C' ⊆ T) {g g' : ℕ} (hg : g' + wt a e C = g + wt a e C') :
    Step a e g (T.image (tw (turn e) C)) g' (T.image (tw (turn e) C')) := by
  have t1 : ∀ (X : Finset (Sy t e)) s, s ∈ X → tw (turn e) X s = turn e s := fun X s h => ite_eq_left h
  have t2 : ∀ (X : Finset (Sy t e)) s, s ∉ X → tw (turn e) X s = s := fun X s h => ite_eq_right h
  refine ⟨C' \ C, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hs
    exact Finset.mem_image.2 ⟨s, hC' h1, t2 _ _ h2⟩
  · have : wt a e (C' \ C) + wt a e C = wt a e C' := Finset.sum_sdiff hC
    omega
  · rw [Finset.image_image]
    refine Finset.image_congr fun s hs => ?_
    change tw (turn e) C' s = tw (turn e) (C' \ C) (tw (turn e) C s)
    by_cases h : s ∈ C
    · rw [t1 C s h, t1 C' s (hC h), t2]
      intro h'
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 h'
      have := hT _ (hC' h1) _ (hC' (hC h)) rfl
      rw [this] at h2; exact h2 h
    · rw [t2 C s h]
      by_cases h' : s ∈ C'
      · rw [t1 C' s h', t1 _ s (Finset.mem_sdiff.2 ⟨h', h⟩)]
      · rw [t2 C' s h', t2 _ s fun h2 => h' (Finset.mem_sdiff.1 h2).1]

theorem tw_none (T : Finset (Sy t e)) : T.image (tw (turn e) ∅) = T := by
  conv_rhs => rw [← Finset.image_id (s := T)]
  exact Finset.image_congr fun s _ => by simp [tw]

include ha in
theorem tiling_ok (p : Pn (Sy t e)) : ∀ (o : ℕ) (K : Finset (Sy t e)) (D : Finset (Fin t)), VP (fun s => a s.1) p → ((tlP p).map Prod.fst).Nodup → Once e K →
    Disjoint (ix e K) (ix e (tlP p).toFinset) → D = ix e K ∪ ix e (tlP p).toFinset → o ≤ wt a e K →
    (∀ c ∈ DP (turn e) o K p, Valid a e D c ∧ Sits o (lvP p) K c) ∧ ∀ c ∈ DP (turn e) o K p, ∀ c' ∈ DP (turn e) o K p, Fit a e c c' := by
  have hw : ∀ s : Sy t e, 1 ≤ (fun s : Sy t e => a s.1) s := fun s => ha s.1
  have hsz : ∀ (p : Pn (Sy t e)) (K : Finset (Sy t e)) (D : Finset (Fin t)), VP (fun s => a s.1) p → ((tlP p).map Prod.fst).Nodup → Once e K →
      Disjoint (ix e K) (ix e (tlP p).toFinset) → D = ix e K ∪ ix e (tlP p).toFinset → size a D = wt a e K + lvP p + 1 := by
    intro p K D hv hn hK hd hD
    have h1 : ∀ C : Finset (Sy t e), Once e C → size a (ix e C) = wt a e C := by
      intro C hC
      unfold size ix wt
      rw [Finset.sum_image fun s hs s' hs' h => hC s hs s' hs' h]
    rw [hD]
    unfold size
    rw [Finset.sum_union hd]
    change size a _ + size a _ = _
    rw [h1 _ hK, h1 _ (once_list hn), wt_list hn, add_assoc, lvP_eq p hv hw]
  -- the cuts below the slots before and after the inner part
  have slots : ∀ (A : F (Sy t e)) (o : ℕ) (K : Finset (Sy t e)) (D : Finset (Fin t)), V (fun s => a s.1) A → ((tl A).map Prod.fst).Nodup → ix e (con A) ⊆ D →
      Disjoint (ix e (con A)) (ix e K) → o + lv A < size a D → ∀ c ∈ ar o A, ∀ f : Sy t e → Sy t e, (∀ s, (f s).1 = s.1) →
        Valid a e D (.cut c.1 c.2.1 (c.2.2.image f)) ∧ Disjoint (ix e (c.2.2.image f)) (ix e K) := by
    intro A o K D vA hn hD hd hlt c hc f hf
    obtain ⟨h1, _⟩ := forest_ok ha A o vA hn
    obtain ⟨h2, h3, h4⟩ := h1 c hc
    have hb := ar_bd hw vA hc
    refine ⟨⟨by omega, by rw [wt_image hf h4]; exact h2, h3.image _, once_image hf h4, ?_⟩, ?_⟩
    · rw [ix_image hf]; exact (ix_mono hb.2.2.2.1).trans hD
    · rw [ix_image hf]; exact Finset.disjoint_of_subset_left (ix_mono hb.2.2.2.1) hd
  have idim : ∀ C : Finset (Sy t e), C.image id = C := fun C => Finset.image_id
  induction p with
  | up x A r B ih =>
    intro o K D hv hn hK hd hD ho
    have hs := hsz _ _ _ hv hn hK hd hD
    obtain ⟨v1, vA, vB, vr⟩ := hv
    change len A + len B = a x.1 at v1
    have hl : tlP (up x A r B) = (x :: (tl A ++ tl B)) ++ tlP r := by simp [tlP]
    rw [hl] at hn hd hD
    obtain ⟨k1, k2, k3, k4⟩ := add_list (a := a) hn hK hd
    have hnL := (List.nodup_append.1 (by rw [List.map_append] at hn; exact hn)).1
    have hnr := (List.nodup_append.1 (by rw [List.map_append] at hn; exact hn)).2.1
    have hK2 : insert x (K ∪ (con A ∪ con B)) = K ∪ (x :: (tl A ++ tl B)).toFinset := by
      ext s; simp only [con, Finset.mem_insert, Finset.mem_union, List.mem_toFinset, List.mem_cons, List.mem_append]; tauto
    rw [← hK2] at k1 k2 k3 k4
    set K2 := insert x (K ∪ (con A ∪ con B)) with hK2def
    simp only [List.map_cons, List.map_append] at hnL
    obtain ⟨m1, m2⟩ := List.nodup_cons.1 hnL
    obtain ⟨m3, m4, m5⟩ := List.nodup_append.1 m2
    have eA := lv_eq _ vA
    have eB := lv_eq _ vB
    simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append] at k4
    have cA2 : con A ⊆ K2 := fun s hs => by simp only [hK2def, Finset.mem_insert, Finset.mem_union]; tauto
    have cB2 : con B ⊆ K2 := fun s hs => by simp only [hK2def, Finset.mem_insert, Finset.mem_union]; tauto
    have cK2 : K ⊆ K2 := fun s hs => by simp only [hK2def, Finset.mem_insert, Finset.mem_union]; tauto
    rw [k3] at hD
    have cD : ix e K2 ⊆ D := by rw [hD]; exact Finset.subset_union_left
    have dA : Disjoint (ix e (con A)) (ix e K) := Finset.disjoint_of_subset_left (fun i hi => by
      have := mem_ix_con.1 hi; rw [ix_list]; simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons]; tauto) hd.symm
    have dB : Disjoint (ix e (con B)) (ix e K) := Finset.disjoint_of_subset_left (fun i hi => by
      have := mem_ix_con.1 hi; rw [ix_list]; simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons]; tauto) hd.symm
    have dAB : Disjoint (ix e (con A)) (ix e (con B)) := Finset.disjoint_left.2 fun i hi hi' => m5 _ (mem_ix_con.1 hi) _ (mem_ix_con.1 hi') rfl
    obtain ⟨r1, r2⟩ := ih (o + lv A) K2 D vr hnr k1 k2 hD (by omega)
    simp only [lvP] at hs ⊢
    have okA := slots A o K D vA m3 ((ix_mono cA2).trans cD) dA (by omega)
    have okB := slots B (o + lv A + lvP r) K D vB m4 ((ix_mono cB2).trans cD) dB (by omega)
    have lamA := (forest_ok ha A o vA m3).2
    have lamB := (forest_ok ha B (o + lv A + lvP r) vB m4).2
    -- the pairs with a cut before, with a cut after, with the cut over the base
    have pA : ∀ c ∈ ar o A, ∀ c' ∈ DP (turn e) o K (up x A r B), Fit a e (cA c) c' := by
      intro c hc c' hc'
      have hb := ar_bd hw vA hc
      replace hc' := mem_up.1 hc'
      rcases hc' with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩ | rfl | hc'
      · exact lam_fit (lamA c hc c' hc')
      · have hb' := ar_bd hw vB hc'
        refine .inr (.inr ⟨.inl (by omega), ?_⟩)
        rw [ix_image sh_fst]
        exact Finset.disjoint_of_subset_left (ix_mono hb.2.2.2.1) (Finset.disjoint_of_subset_right (ix_mono hb'.2.2.2.1) dAB)
      · exact .inl ⟨hb.2.1, hb.2.2.2.1.trans cA2⟩
      · exact fit_before (r1 _ hc').2 hb.2.1 (hb.2.2.2.1.trans cA2)
    have pB : ∀ c ∈ ar (o + lv A + lvP r) B, ∀ c' ∈ DP (turn e) o K (up x A r B), Fit a e (cB (turn e) c) c' := by
      intro c hc c' hc'
      have hb := ar_bd hw vB hc
      have hc0' := hc'
      replace hc' := mem_up.1 hc'
      rcases hc' with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩ | rfl | hc'
      · exact fit_symm (pA c' hc' _ (mem_up.2 (.inr (.inl ⟨c, hc, rfl⟩))))
      · have := lam_fit' (a := a) (d := 0) (lamB c hc c' hc') (Nat.zero_le _) (Nat.zero_le _)
        exact this
      · exact .inr (.inl ⟨hb.1, by rw [bk_img_sh]; exact hb.2.2.2.1.trans cB2⟩)
      · exact fit_after (r1 _ hc').2 hb.1 (hb.2.2.2.1.trans cB2)
    have pO : ∀ c' ∈ DP (turn e) o K (up x A r B), Fit a e (.over (o + lv A) (o + lv A + lvP r) K2) c' := by
      intro c' hc'
      replace hc' := mem_up.1 hc'
      rcases hc' with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩ | rfl | hc'
      · exact fit_symm (pA c' hc' _ (mem_up.2 (.inr (.inr (.inl rfl)))))
      · exact fit_symm (pB c' hc' _ (mem_up.2 (.inr (.inr (.inl rfl)))))
      · exact .inl ⟨le_rfl, le_rfl, Finset.Subset.rfl⟩
      · exact fit_over (r1 _ hc').2
    refine ⟨fun c hc => ?_, fun c hc c' hc' => ?_⟩
    · replace hc := mem_up.1 hc
      rcases hc with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | rfl | hc
      · have hb := ar_bd hw vA hc
        have := okA c hc id fun _ => rfl
        rw [idim] at this
        exact ⟨this.1, by omega, by omega, this.2⟩
      · have hb := ar_bd hw vB hc
        have := okB c hc (turn e) sh_fst
        exact ⟨this.1, by omega, by omega, this.2⟩
      · change Valid a e D (.over (o + lv A) (o + lv A + lvP r) K2) ∧ Sits o _ K (.over (o + lv A) (o + lv A + lvP r) K2)
        exact ⟨⟨by omega, by omega, by omega, ⟨x, Finset.mem_insert_self _ _⟩, k1, cD⟩, by omega, by omega, cK2⟩
      · obtain ⟨h1, h2⟩ := r1 c hc
        refine ⟨h1, ?_⟩
        cases c with
        | cut lo hi C => exact ⟨by have := h2.1; omega, by have := h2.2.1; omega, Finset.disjoint_of_subset_right (ix_mono cK2) h2.2.2⟩
        | «over» lo hi C => exact ⟨by have := h2.1; omega, by have := h2.2.1; omega, cK2.trans h2.2.2⟩
        | ray g R => exact ⟨by have := h2.1; omega, by have := h2.2.1; omega, cK2.trans h2.2.2⟩
    · have hc0 := hc
      have hc0' := hc'
      replace hc := mem_up.1 hc
      rcases hc with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | rfl | hc
      · exact pA c hc _ hc'
      · exact pB c hc _ hc'
      · exact pO _ hc'
      · replace hc' := mem_up.1 hc'
        rcases hc' with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩ | rfl | hc'
        · exact fit_symm (pA c' hc' _ hc0)
        · exact fit_symm (pB c' hc' _ hc0)
        · exact fit_symm (pO _ hc0)
        · exact r2 _ hc _ hc'
  | two x A f B =>
    intro o K D hv hn hK hd hD ho
    have hs := hsz _ _ _ hv hn hK hd hD
    obtain ⟨v1, hf, vA, vf, vB⟩ := hv
    change len A + len B + 1 = a x.1 at v1
    have hl : tlP (two x A f B) = (x :: (tl A ++ tl B)) ++ tl f := by simp [tlP]
    rw [hl] at hn hd hD
    obtain ⟨k1, k2, k3, k4⟩ := add_list (a := a) hn hK hd
    have hnL := (List.nodup_append.1 (by rw [List.map_append] at hn; exact hn)).1
    have hnr := (List.nodup_append.1 (by rw [List.map_append] at hn; exact hn)).2.1
    have hK2 : insert x (K ∪ (con A ∪ con B)) = K ∪ (x :: (tl A ++ tl B)).toFinset := by
      ext s; simp only [con, Finset.mem_insert, Finset.mem_union, List.mem_toFinset, List.mem_cons, List.mem_append]; tauto
    rw [← hK2] at k1 k2 k3 k4
    set K2 := insert x (K ∪ (con A ∪ con B)) with hK2def
    simp only [List.map_cons, List.map_append] at hnL
    obtain ⟨m1, m2⟩ := List.nodup_cons.1 hnL
    obtain ⟨m3, m4, m5⟩ := List.nodup_append.1 m2
    have eA := lv_eq _ vA
    have eB := lv_eq _ vB
    have ef := lv_eq _ vf
    simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append] at k4
    have cA2 : con A ⊆ K2 := fun s hs => by simp only [hK2def, Finset.mem_insert, Finset.mem_union]; tauto
    have cB2 : con B ⊆ K2 := fun s hs => by simp only [hK2def, Finset.mem_insert, Finset.mem_union]; tauto
    have cK2 : K ⊆ K2 := fun s hs => by simp only [hK2def, Finset.mem_insert, Finset.mem_union]; tauto
    rw [k3] at hD
    have cD : ix e K2 ⊆ D := by rw [hD]; exact Finset.subset_union_left
    have cDf : ix e (con f) ⊆ D := by rw [hD]; exact Finset.subset_union_right
    have dA : Disjoint (ix e (con A)) (ix e K) := Finset.disjoint_of_subset_left (fun i hi => by
      have := mem_ix_con.1 hi; rw [ix_list]; simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons]; tauto) hd.symm
    have dB : Disjoint (ix e (con B)) (ix e K) := Finset.disjoint_of_subset_left (fun i hi => by
      have := mem_ix_con.1 hi; rw [ix_list]; simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons]; tauto) hd.symm
    have dAB : Disjoint (ix e (con A)) (ix e (con B)) := Finset.disjoint_left.2 fun i hi hi' => m5 _ (mem_ix_con.1 hi) _ (mem_ix_con.1 hi') rfl
    have d2f : Disjoint (ix e K2) (ix e (con f)) := k2
    simp only [lvP] at hs ⊢
    have okA := slots A o K D vA m3 ((ix_mono cA2).trans cD) dA (by omega)
    have okB := slots B (o + lv A + (lv f - 1)) K D vB m4 ((ix_mono cB2).trans cD) dB (by omega)
    have lamA := (forest_ok ha A o vA m3).2
    have lamB := (forest_ok ha B (o + lv A + (lv f - 1)) vB m4).2
    obtain ⟨okf, lamf⟩ := forest_ok ha f (o + lv A) vf hnr
    have hT : Once e (K2 ∪ con f) := once_union k1 (once_list hnr) d2f
    set T := K2 ∪ con f with hTdef
    have c2T : K2 ⊆ T := Finset.subset_union_left
    have cfT : con f ⊆ T := Finset.subset_union_right
    have hTD : ix e T = D := by rw [hTdef, ix_union, hD]; rfl
    -- the diagonals between the two rays
    have hcF : ∀ c ∈ ar (o + lv A) f, (c.1 = o + lv A ∧ cF (turn e) (o + lv A) T c = .ray (c.2.1 - 1) (T.image (tw (turn e) c.2.2))) ∨
        (o + lv A + 1 ≤ c.1 ∧ cF (turn e) (o + lv A) T c = .cut (c.1 - 1) (c.2.1 - 1) (c.2.2.image (turn e))) := by
      intro c hc
      have hb := ar_bd hw vf hc
      unfold cF
      by_cases h : c.1 = o + lv A
      · exact .inl ⟨h, ite_eq_left h⟩
      · exact .inr ⟨by omega, ite_eq_right h⟩
    have sf : ∀ c ∈ ar (o + lv A) f, Sits (o + lv A) (lv f - 1) K2 (cF (turn e) (o + lv A) T c) ∧ Valid a e D (cF (turn e) (o + lv A) T c) := by
      intro c hc
      have hb := ar_bd hw vf hc
      obtain ⟨w1, w2, w3⟩ := okf c hc
      have dc : Disjoint (ix e K2) (ix e c.2.2) := Finset.disjoint_of_subset_right (ix_mono hb.2.2.2.1) d2f
      rcases hcF c hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2]
      · refine ⟨⟨by omega, by omega, tw_sub hT (hb.2.2.2.1.trans cfT) c2T dc⟩, by omega, once_image (tw_fst _) hT, by rw [ix_image (tw_fst _), hTD]⟩
      · refine ⟨⟨by omega, by omega, by rw [ix_image sh_fst]; exact dc.symm⟩, by omega, by rw [wt_image sh_fst w3]; omega, w2.image _, once_image sh_fst w3, ?_⟩
        rw [ix_image sh_fst]; exact (ix_mono hb.2.2.2.1).trans cDf
    have sT : Sits (o + lv A) (lv f - 1) K2 (.ray (o + lv A) T) := ⟨le_rfl, by omega, c2T⟩
    have pA : ∀ c ∈ ar o A, ∀ c' ∈ DP (turn e) o K (two x A f B), Fit a e (cA c) c' := by
      intro c hc c' hc'
      have hb := ar_bd hw vA hc
      replace hc' := mem_two.1 hc'
      rcases hc' with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩ | rfl | ⟨c', hc', rfl⟩
      · exact lam_fit (lamA c hc c' hc')
      · have hb' := ar_bd hw vB hc'
        refine .inr (.inr ⟨.inl (by omega), ?_⟩)
        rw [ix_image sh_fst]
        exact Finset.disjoint_of_subset_left (ix_mono hb.2.2.2.1) (Finset.disjoint_of_subset_right (ix_mono hb'.2.2.2.1) dAB)
      · exact fit_before sT hb.2.1 (hb.2.2.2.1.trans cA2)
      · exact fit_before (sf _ hc').1 hb.2.1 (hb.2.2.2.1.trans cA2)
    have pB : ∀ c ∈ ar (o + lv A + (lv f - 1)) B, ∀ c' ∈ DP (turn e) o K (two x A f B), Fit a e (cB (turn e) c) c' := by
      intro c hc c' hc'
      have hb := ar_bd hw vB hc
      replace hc' := mem_two.1 hc'
      rcases hc' with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩ | rfl | ⟨c', hc', rfl⟩
      · exact fit_symm (pA c' hc' _ (mem_two.2 (.inr (.inl ⟨c, hc, rfl⟩))))
      · have := lam_fit' (a := a) (d := 0) (lamB c hc c' hc') (Nat.zero_le _) (Nat.zero_le _)
        exact this
      · exact fit_after sT hb.1 (hb.2.2.2.1.trans cB2)
      · exact fit_after (sf _ hc').1 hb.1 (hb.2.2.2.1.trans cB2)
    -- a ray made from `C` against a ray made from a larger set
    have rr : ∀ C C' : Finset (Sy t e), C ⊆ C' → C' ⊆ T → ∀ g g', g' + wt a e C = g + wt a e C' →
        Fit a e (.ray g (T.image (tw (turn e) C))) (.ray g' (T.image (tw (turn e) C'))) := fun C C' h h' g g' hg => .inl (step_two hT h h' hg)
    have pT : ∀ c ∈ ar (o + lv A) f, Fit a e (.ray (o + lv A) T) (cF (turn e) (o + lv A) T c) := by
      intro c hc
      have hb := ar_bd hw vf hc
      obtain ⟨w1, w2, w3⟩ := okf c hc
      rcases hcF c hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2]
      · have := rr ∅ c.2.2 (Finset.empty_subset _) (hb.2.2.2.1.trans cfT) (o + lv A) (c.2.1 - 1) (by simp [wt]; unfold wt at w1; omega)
        rwa [tw_none] at this
      · exact .inr ⟨by omega, by rw [bk_img_sh]; exact hb.2.2.2.1.trans cfT⟩
    -- a ray against a cut, both between the two rays
    have rc : ∀ c ∈ ar (o + lv A) f, ∀ c' ∈ ar (o + lv A) f, c.1 = o + lv A → o + lv A + 1 ≤ c'.1 →
        Fit a e (.ray (c.2.1 - 1) (T.image (tw (turn e) c.2.2))) (.cut (c'.1 - 1) (c'.2.1 - 1) (c'.2.2.image (turn e))) := by
      intro c hc c' hc' h1 h2
      have hb := ar_bd hw vf hc
      have hb' := ar_bd hw vf hc'
      rcases lamf c hc c' hc' with ⟨l1, l2, l3⟩ | ⟨l1, l2, l3⟩ | ⟨l1, l3⟩
      · refine .inl ⟨by omega, ?_⟩
        intro s hs
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hs
        exact Finset.mem_image.2 ⟨z, cfT (hb'.2.2.2.1 hz), ite_eq_left (l3 hz)⟩
      · omega
      · refine .inr ⟨by omega, ?_⟩
        rw [bk_img_sh]
        exact tw_sub hT (hb.2.2.2.1.trans cfT) (hb'.2.2.2.1.trans cfT) l3.symm
    have pf : ∀ c ∈ ar (o + lv A) f, ∀ c' ∈ ar (o + lv A) f, Fit a e (cF (turn e) (o + lv A) T c) (cF (turn e) (o + lv A) T c') := by
      intro c hc c' hc'
      have hb := ar_bd hw vf hc
      have hb' := ar_bd hw vf hc'
      obtain ⟨w1, w2, w3⟩ := okf c hc
      obtain ⟨w1', w2', w3'⟩ := okf c' hc'
      rcases hcF c hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hcF c' hc' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> rw [h2, h2']
      · rcases lamf c hc c' hc' with ⟨l1, l2, l3⟩ | ⟨l1, l2, l3⟩ | ⟨l1, l3⟩
        · exact fit_symm (rr _ _ l3 (hb.2.2.2.1.trans cfT) _ _ (by omega))
        · exact rr _ _ l3 (hb'.2.2.2.1.trans cfT) _ _ (by omega)
        · omega
      · exact rc c hc c' hc' h1 h1'
      · exact fit_symm (rc c' hc' c hc h1' h1)
      · exact lam_fit' (d := 1) (lamf c hc c' hc') (by omega) (by omega)
    refine ⟨fun c hc => ?_, fun c hc c' hc' => ?_⟩
    · have low : ∀ c : Arc (Sy t e), Sits (o + lv A) (lv f - 1) K2 c → Sits o (lv A + (lv f - 1) + lv B) K c := by
        intro c h2
        cases c with
        | cut lo hi C => exact ⟨by have := h2.1; omega, by have := h2.2.1; omega, Finset.disjoint_of_subset_right (ix_mono cK2) h2.2.2⟩
        | «over» lo hi C => exact ⟨by have := h2.1; omega, by have := h2.2.1; omega, cK2.trans h2.2.2⟩
        | ray g R => exact ⟨by have := h2.1; omega, by have := h2.2.1; omega, cK2.trans h2.2.2⟩
      replace hc := mem_two.1 hc
      rcases hc with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | rfl | ⟨c, hc, rfl⟩
      · have hb := ar_bd hw vA hc
        have := okA c hc id fun _ => rfl
        rw [idim] at this
        exact ⟨this.1, by omega, by omega, this.2⟩
      · have hb := ar_bd hw vB hc
        have := okB c hc (turn e) sh_fst
        exact ⟨this.1, by omega, by omega, this.2⟩
      · exact ⟨⟨by omega, hT, hTD⟩, low _ sT⟩
      · exact ⟨(sf c hc).2, low _ (sf c hc).1⟩
    · have hc0 := hc
      have hc0' := hc'
      replace hc := mem_two.1 hc
      rcases hc with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | rfl | ⟨c, hc, rfl⟩
      · exact pA c hc _ hc'
      · exact pB c hc _ hc'
      · replace hc' := mem_two.1 hc'
        rcases hc' with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩ | rfl | ⟨c', hc', rfl⟩
        · exact fit_symm (pA c' hc' _ hc0)
        · exact fit_symm (pB c' hc' _ hc0)
        · have := rr ∅ ∅ Finset.Subset.rfl (Finset.empty_subset _) (o + lv A) (o + lv A) rfl
          rwa [tw_none] at this
        · exact pT c' hc'
      · replace hc' := mem_two.1 hc'
        rcases hc' with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩ | rfl | ⟨c', hc', rfl⟩
        · exact fit_symm (pA c' hc' _ hc0)
        · exact fit_symm (pB c' hc' _ hc0)
        · exact fit_symm (pT c hc)
        · exact pf c hc c' hc'

include ha in
/-- the data of a tiling are valid and fit in pairs -/
theorem data_fit {D : Finset (Fin t)} {p : Pn (Sy t e)} (h : Tl a D p) :
    (∀ c ∈ DP (turn e) 0 ∅ p, Valid a e D c) ∧ ∀ c ∈ DP (turn e) 0 ∅ p, ∀ c' ∈ DP (turn e) 0 ∅ p, Fit a e c c' := by
  have h0 : ix e (∅ : Finset (Sy t e)) = ∅ := rfl
  have := tiling_ok ha p 0 ∅ D h.1 h.2.1 (by intro s hs; simp at hs) (by rw [h0]; simp) (by
    rw [h0, Finset.empty_union, ← h.2.2]
    ext i; rw [List.mem_toFinset, ix_list]) (Nat.zero_le _)
  exact ⟨fun c hc => (this.1 c hc).1, this.2⟩

end HXL85FLAG

namespace HXL85FLAG

open L85Punct L85Punct.F L85Punct.Pn L85Punct.Pu L85Flag

theorem tl_iff {t : ℕ} {a : Fin t → ℕ} {e : ℕ} (p : Pn (Sy t e)) : Tl a Finset.univ p ↔ IsTiling a e p := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, (List.perm_ext_iff_of_nodup h2 (List.nodup_finRange t)).2 fun i => ?_⟩
    rw [← List.mem_toFinset, h3]; simp
  · rintro ⟨h1, h2⟩
    refine ⟨h1, h2.nodup_iff.2 (List.nodup_finRange t), ?_⟩
    ext i; rw [List.mem_toFinset, h2.mem_iff]; simp

theorem flag : FLAG := by
  intro t a e ht ha he s
  constructor
  · rintro ⟨p, hp, hs⟩
    obtain ⟨h1, h2⟩ := data_fit ha ((tl_iff p).2 hp)
    exact ⟨fun c hc => h1 c (hs hc), fun c hc c' hc' => h2 c (hs hc) c' (hs hc')⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨p, hp, hs⟩ := ext_all ha he _ Finset.univ rfl ⟨⟨0, ht⟩, Finset.mem_univ _⟩ s h1 h2
    exact ⟨p, (tl_iff p).1 hp, hs⟩

theorem flagcm : FLAGCM := by
  intro t a e ht ha he
  obtain ⟨⟨K, hK⟩, h2⟩ := punct t a e ht ha he
  have hf := flag t a e ht ha he
  refine ⟨⟨K, fun s => (hK s).trans (hf s)⟩, fun K hK => h2 K fun s => (hK s).trans (hf s).symm⟩

end HXL85FLAG

theorem L85Flag.unitProof_L85FLAG : L85Flag.UNIT_L85FLAG := ⟨HXL85FLAG.flag, HXL85FLAG.flagcm⟩
