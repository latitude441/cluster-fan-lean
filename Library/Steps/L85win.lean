/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Lampoly
public import Library.Steps.Fanflip
public import Library.Base020.VecApi
public import Library.Steps.L85slant

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false

namespace L85PURE

open Finset

variable {V : Type*} [DecidableEq V]

/-- The labels of the link of the face `P`. -/
def LV (CL : Set (Finset V)) (P : Finset V) : Set V := {v | v ∉ P ∧ ∃ C ∈ CL, insert v P ⊆ C}

/-- `x` and `y` are neighbours on the link polygon of the face `P` of codimension 2. -/
def Nb (CL : Set (Finset V)) (P : Finset V) (x y : V) : Prop := x ∉ P ∧ y ∉ P ∧ x ≠ y ∧ insert x (insert y P) ∈ CL

/-- `p` is a value of the phase of `x` on the line. -/
def IsLift (φ : V → ℝ) (Q : ℝ) (x : V) (p : ℝ) : Prop := ∃ k : ℤ, p = φ x + k * Q

/-- The phase difference from `x` to `y`, modulo `Q`, in `[0, Q)`. -/
noncomputable def Df (φ : V → ℝ) (Q : ℝ) (x y : V) : ℝ := Q * Int.fract ((φ y - φ x) / Q)

/-- each vertex `x` of the polygon has a neighbour `y` that comes next after `x` in the cyclic order of the phases (no other
vertex has a phase in the half-open arc from `x` to `y`). -/
def TurnedOnce (CL : Set (Finset V)) (φ : V → ℝ) (Q : ℝ) (P : Finset V) : Prop :=
  ∀ x ∈ LV CL P, ∃ y, Nb CL P x y ∧ 0 < Df φ Q x y ∧ ∀ z ∈ LV CL P, z ≠ x → Df φ Q x y ≤ Df φ Q x z

/-- (i) the two ends of a ridge that contains `f`; (ii) two neighbours on the link polygon, with five or more vertices, of a face
of codimension 2 that contains `f`. -/
def Act (CL : Set (Finset V)) (s : ℕ) (f : Finset V) (x y : V) : Prop :=
  (∃ ρ, f ⊆ ρ ∧ x ∉ ρ ∧ y ∉ ρ ∧ x ≠ y ∧ insert x ρ ∈ CL ∧ insert y ρ ∈ CL) ∨
    ∃ P, f ⊆ P ∧ P.card + 2 = s ∧ ¬ (LV CL P).encard ≤ 4 ∧ Nb CL P x y

/-- `J` is a set of pairs (label, value of its phase on the line) that is closed downwards for the polygon order of the link of `f`: for a generating pair `x, y` the pair `(x, p)` is before
`(y, p + D)`, `D` the phase difference from `x` to `y`. (The generating pairs are symmetric in `x, y`; so for `D > 0` also `(y, p')` is before `(x, p' + Q - D)`, and for `D = 0` the pairs `(x, p)`
and `(y, p)` are in one class.) -/
def IsIdeal (CL : Set (Finset V)) (s : ℕ) (φ : V → ℝ) (Q : ℝ) (f : Finset V) (J : Set (V × ℝ)) : Prop :=
  ∀ x y p, Act CL s f x y → IsLift φ Q x p → (y, p + Df φ Q x y) ∈ J → (x, p) ∈ J

/-- `τ` adds `Q`. -/
structure IsWindow (CL : Set (Finset V)) (s : ℕ) (φ : V → ℝ) (Q : ℝ) (f : Finset V) (J1 J2 : Set (V × ℝ)) : Prop where
  id1 : IsIdeal CL s φ Q f J1
  id2 : IsIdeal CL s φ Q f J2
  sub : J1 ⊆ J2
  per : ∀ x p, (x, p) ∈ J2 → (x, p - Q) ∈ J1

def WSet (φ : V → ℝ) (Q : ℝ) (J1 J2 : Set (V × ℝ)) : Set V := {x | ∃ p, IsLift φ Q x p ∧ (x, p) ∈ J2 ∧ (x, p) ∉ J1}

/-- The part of the link of `f` on the labels `S` is pure, with facets that are facets of the link: each face `g ⊇ f` with all labels outside `f` in `S` lies in a cluster with all labels
outside `f` in `S`. -/
def PureOn (CL : Set (Finset V)) (f : Finset V) (S : Set V) : Prop :=
  ∀ g, f ⊆ g → (∃ C ∈ CL, g ⊆ C) → (∀ v ∈ g, v ∉ f → v ∈ S) → ∃ C ∈ CL, g ⊆ C ∧ ∀ v ∈ C, v ∉ f → v ∈ S

section Phase

variable {φ : V → ℝ} {Q : ℝ}

theorem Df_nonneg (hQ : 0 < Q) (x y : V) : 0 ≤ Df φ Q x y := mul_nonneg hQ.le (Int.fract_nonneg _)

theorem Df_lt (hQ : 0 < Q) (x y : V) : Df φ Q x y < Q := by
  unfold Df; nlinarith [Int.fract_lt_one ((φ y - φ x) / Q)]

theorem Df_eq (hQ : 0 < Q) {x y : V} {t : ℝ} (h0 : 0 ≤ t) (h1 : t < Q) (k : ℤ) (h : t = φ y - φ x + k * Q) : Df φ Q x y = t := by
  unfold Df
  have h2 : Int.fract ((φ y - φ x) / Q) = t / Q := by
    rw [Int.fract_eq_iff]
    refine ⟨div_nonneg h0 hQ.le, (div_lt_one hQ).2 h1, -k, ?_⟩
    rw [h]; push_cast; field_simp; ring
  rw [h2]; field_simp

theorem Df_shift (hQ : 0 < Q) (x y : V) : ∃ k : ℤ, Df φ Q x y = φ y - φ x + k * Q := by
  refine ⟨-⌊(φ y - φ x) / Q⌋, ?_⟩
  unfold Df Int.fract; push_cast; field_simp; ring

theorem IsLift.next (hQ : 0 < Q) {x : V} (y : V) {p : ℝ} (h : IsLift φ Q x p) : IsLift φ Q y (p + Df φ Q x y) := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨l, hl⟩ := Df_shift (φ := φ) hQ x y
  exact ⟨k + l, by rw [hl]; push_cast; ring⟩

theorem IsLift.add {x : V} {p : ℝ} (h : IsLift φ Q x p) (n : ℤ) : IsLift φ Q x (p + n * Q) := by
  obtain ⟨k, rfl⟩ := h; exact ⟨k + n, by push_cast; ring⟩

theorem IsLift.diff {x : V} {p q : ℝ} (h : IsLift φ Q x p) (h' : IsLift φ Q x q) : ∃ n : ℤ, q = p + n * Q := by
  obtain ⟨k, rfl⟩ := h; obtain ⟨l, rfl⟩ := h'; exact ⟨l - k, by push_cast; ring⟩

/-- two values of one phase: the larger is larger by at least `Q` -/
theorem IsLift.gap (hQ : 0 < Q) {x : V} {p q : ℝ} (h : IsLift φ Q x p) (h' : IsLift φ Q x q) (hlt : p < q) : ∃ n : ℕ, q = p + Q + n * Q := by
  obtain ⟨n, rfl⟩ := h.diff h'
  have h1 : (0 : ℝ) < n := by by_contra h1; push Not at h1; nlinarith
  have h2 : 1 ≤ n := by exact_mod_cast (by exact_mod_cast h1 : (0 : ℤ) < n)
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n - 1)
  refine ⟨m, ?_⟩
  have : (n : ℝ) = m + 1 := by exact_mod_cast (by omega : n = (m : ℤ) + 1)
  rw [this]; ring

theorem exists_lift_ge (hQ : 0 < Q) {x : V} {p : ℝ} (h : IsLift φ Q x p) (a : ℝ) : ∃ q, IsLift φ Q x q ∧ a ≤ q ∧ q < a + Q := by
  refine ⟨p + (-⌊(p - a) / Q⌋ : ℤ) * Q, h.add _, ?_, ?_⟩
  · have := Int.floor_le ((p - a) / Q); rw [le_div_iff₀ hQ] at this; push_cast; linarith
  · have := Int.lt_floor_add_one ((p - a) / Q); rw [div_lt_iff₀ hQ] at this; push_cast; linarith

theorem self_lift (x : V) : IsLift φ Q x (φ x) := ⟨0, by simp⟩

end Phase

section Rank2

variable {CL : Set (Finset V)} {s : ℕ} {r : V → ℕ} {P : Finset V}

theorem Nb.symm {x y : V} (h : Nb CL P x y) : Nb CL P y x := ⟨h.2.1, h.1, h.2.2.1.symm, by rw [Finset.insert_comm]; exact h.2.2.2⟩

theorem Nb.left {x y : V} (h : Nb CL P x y) : x ∈ LV CL P := ⟨h.1, _, h.2.2.2, Finset.insert_subset_insert _ (Finset.subset_insert _ _)⟩

theorem Nb.right {x y : V} (h : Nb CL P x y) : y ∈ LV CL P := h.symm.left

/-- a cluster over a face of codimension 2 is an edge of the polygon -/
theorem edge_of (hM : Closed CL s) (hP : P.card + 2 = s) {C : Finset V} (hC : C ∈ CL) (hPC : P ⊆ C) {x : V} (hx : x ∈ C) (hxP : x ∉ P) :
    ∃ y, Nb CL P x y ∧ C = insert x (insert y P) := by
  obtain ⟨y, hy, he⟩ := Finset.exists_eq_insert_iff.2 ⟨Finset.insert_subset hx hPC, by rw [Finset.card_insert_of_notMem hxP, hM.card C hC]; omega⟩
  rw [Finset.mem_insert, not_or] at hy
  rw [Finset.insert_comm] at he
  exact ⟨y, ⟨hxP, hy.2, fun h => hy.1 h.symm, he ▸ hC⟩, he.symm⟩

/-- each vertex of the polygon has two neighbours -/
theorem two_nb (hM : Closed CL s) (hP : P.card + 2 = s) {x : V} (hx : x ∈ LV CL P) : ∃ y z, Nb CL P x y ∧ Nb CL P x z ∧ y ≠ z := by
  obtain ⟨hxP, C, hC, hxC⟩ := hx
  obtain ⟨y, hy, rfl⟩ := edge_of hM hP hC ((Finset.subset_insert _ _).trans hxC) (hxC (Finset.mem_insert_self _ _)) hxP
  have hyC : y ∈ insert x (insert y P) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  obtain ⟨z, hz, hzC⟩ := hM.flip _ hC y hyC
  have he : (insert x (insert y P)).erase y = insert x P := by
    rw [Finset.insert_comm, Finset.erase_insert]
    simp only [Finset.mem_insert, not_or]; exact ⟨hy.2.2.1.symm, hy.2.1⟩
  rw [he] at hzC
  simp only [Finset.mem_insert, not_or] at hz
  exact ⟨y, z, hy, ⟨hxP, hz.2.2, fun h => hz.1 h.symm, by rw [Finset.insert_comm]; exact hzC⟩, fun h => hz.2.1 h.symm⟩

/-- purity on a polygon is a statement on the neighbours -/
theorem pure_of_nb (hM : Closed CL s) (hP : P.card + 2 = s)
    (h : ∀ m a b, Nb CL P a b → r a < m → r b < m → ∀ x ∈ LV CL P, r x < m → ∃ y, Nb CL P x y ∧ r y < m) : PureAt CL r P := by
  intro m ⟨C, hC, hPC, hCm⟩ g hPg ⟨G, hG, hgG⟩ hgm
  by_cases hgP : g ⊆ P
  · exact ⟨C, hC, hgP.trans hPC, hCm⟩
  obtain ⟨x, hxg, hxP⟩ := Finset.not_subset.1 hgP
  obtain ⟨y, hy, hGe⟩ := edge_of hM hP hG (hPg.trans hgG) (hgG hxg) hxP
  by_cases hyg : y ∈ g
  · refine ⟨G, hG, hgG, fun v hv hvP => ?_⟩
    rw [hGe] at hv
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact hgm _ hxg hxP
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · exact hgm _ hyg hvP
      · exact absurd hv hvP
  · have hn : ∃ a ∈ C, a ∉ P := by
      by_contra hn; push Not at hn
      have := Finset.card_le_card (fun v hv => hn v hv : C ⊆ P)
      rw [hM.card C hC] at this; omega
    obtain ⟨a, ha, haP⟩ := hn
    obtain ⟨b, hb, hCe⟩ := edge_of hM hP hC hPC ha haP
    have hbC : b ∈ C := by rw [hCe]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    obtain ⟨z, hz, hzm⟩ := h m a b hb (hCm a ha haP) (hCm b hbC hb.2.1) x hy.left (hgm x hxg hxP)
    refine ⟨_, hz.2.2.2, fun v hv => ?_, fun v hv hvP => ?_⟩
    · have := hgG hv
      rw [hGe] at this
      rcases Finset.mem_insert.1 this with rfl | h1
      · exact Finset.mem_insert_self _ _
      · rcases Finset.mem_insert.1 h1 with rfl | h1
        · exact absurd hv hyg
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h1)
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · exact hgm _ hxg hxP
      · rcases Finset.mem_insert.1 hv with rfl | hv
        · exact hzm
        · exact absurd hv hvP

/-- a polygon with at most four vertices is pure for every order -/
theorem pure_small (hM : Closed CL s) (hP : P.card + 2 = s) (h4 : (LV CL P).encard ≤ 4) : PureAt CL r P := by
  refine pure_of_nb hM hP fun m a b hab ha hb x hx hxm => ?_
  by_cases hxa : x = a
  · exact ⟨b, hxa ▸ hab, hb⟩
  by_cases hxb : x = b
  · exact ⟨a, hxb ▸ hab.symm, ha⟩
  obtain ⟨y, z, hy, hz, hyz⟩ := two_nb hM hP hx
  by_contra hno
  push Not at hno
  have hym := hno y hy
  have hzm := hno z hz
  have hsub : (({a, b, x, y, z} : Finset V) : Set V) ⊆ LV CL P := by
    intro v hv
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact hab.left
    · exact hab.right
    · exact hx
    · exact hy.right
    · exact hz.right
  have hc : ({a, b, x, y, z} : Finset V).card = 5 := by
    have h1 : a ≠ y := fun h => by subst h; omega
    have h2 : a ≠ z := fun h => by subst h; omega
    have h3 : b ≠ y := fun h => by subst h; omega
    have h5 : b ≠ z := fun h => by subst h; omega
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using hyz
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hy.2.2.1, hz.2.2.1⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨fun h => hxb h.symm, h3, h5⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hab.2.2.1, fun h => hxa h.symm, h1, h2⟩
  have := (Set.encard_le_encard hsub).trans h4
  rw [Set.encard_coe_eq_coe_finsetCard, hc] at this
  exact absurd this (by decide)

end Rank2

end L85PURE

namespace L85PURE

open Finset

variable {V : Type*} [DecidableEq V]

section Chain

variable {CL : Set (Finset V)} {s : ℕ} {φ : V → ℝ} {Q : ℝ} {P f : Finset V}

/-- The walk around a polygon that is turned once: from each value of the phase of a vertex it visits each later value of the phase of each vertex. -/
theorem chain (hQ : 0 < Q) (hfin : (LV CL P).Finite) (hT : TurnedOnce CL φ Q P) {x0 : V} (hx0 : x0 ∈ LV CL P) {p0 : ℝ} (hp0 : IsLift φ Q x0 p0) :
    ∃ (v : ℕ → V) (p : ℕ → ℝ), v 0 = x0 ∧ p 0 = p0 ∧ (∀ n, Nb CL P (v n) (v (n + 1))) ∧ (∀ n, p (n + 1) = p n + Df φ Q (v n) (v (n + 1))) ∧
      (∀ n, p n < p (n + 1)) ∧ (∀ n, IsLift φ Q (v n) (p n)) ∧ ∀ w ∈ LV CL P, ∀ t, IsLift φ Q w t → p0 ≤ t → ∃ n, v n = w ∧ p n = t := by
  classical
  have hT' : ∀ x, ∃ y, x ∈ LV CL P → Nb CL P x y ∧ 0 < Df φ Q x y ∧ ∀ z ∈ LV CL P, z ≠ x → Df φ Q x y ≤ Df φ Q x z := fun x => by
    by_cases hx : x ∈ LV CL P
    · obtain ⟨y, hy⟩ := hT x hx; exact ⟨y, fun _ => hy⟩
    · exact ⟨x, fun h => absurd h hx⟩
  choose nx hnx using hT'
  obtain ⟨v, hv0, hvs⟩ : ∃ v : ℕ → V, v 0 = x0 ∧ ∀ n, v (n + 1) = nx (v n) := ⟨fun n => nx^[n] x0, rfl, fun n => Function.iterate_succ_apply' nx n x0⟩
  have hv : ∀ n, v n ∈ LV CL P := fun n => by
    induction n with
    | zero => rw [hv0]; exact hx0
    | succ n ih => rw [hvs]; exact (hnx _ ih).1.right
  obtain ⟨p, hp00, hps⟩ : ∃ p : ℕ → ℝ, p 0 = p0 ∧ ∀ n, p (n + 1) = p n + Df φ Q (v n) (v (n + 1)) :=
    ⟨fun n => Nat.rec p0 (fun k q => q + Df φ Q (v k) (v (k + 1))) n, rfl, fun n => rfl⟩
  obtain ⟨z0, hz0, hmin⟩ := Set.exists_min_image (LV CL P) (fun x => Df φ Q x (nx x)) hfin ⟨x0, hx0⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Df φ Q z0 (nx z0) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδ ▸ (hnx z0 hz0).2.1
  have hinc : ∀ n, p n + δ ≤ p (n + 1) := fun n => by
    rw [hps, hvs]; have := hmin (v n) (hv n); simp only [← hδ] at this; linarith
  have hbig : ∀ n : ℕ, p0 + n * δ ≤ p n := fun n => by
    induction n with
    | zero => rw [hp00]; simp
    | succ n ih => have := hinc n; push_cast; linarith
  have hl : ∀ n, IsLift φ Q (v n) (p n) := fun n => by
    induction n with
    | zero => rw [hv0, hp00]; exact hp0
    | succ n ih => rw [hps]; exact ih.next hQ _
  refine ⟨v, p, hv0, hp00, fun n => by rw [hvs]; exact (hnx _ (hv n)).1, hps, fun n => by have := hinc n; linarith, hl, fun w hw t ht hpt => ?_⟩
  have hex : ∃ N, t < p N := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((t - p0) / δ)
    refine ⟨N, ?_⟩
    rw [div_lt_iff₀ hδ0] at hN; have := hbig N; linarith
  obtain ⟨N, hN, hNmin⟩ : ∃ N, t < p N ∧ ∀ k < N, ¬ t < p k := ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hN0 : N ≠ 0 := fun h => by rw [h, hp00] at hN; linarith
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0
  have hle : p n ≤ t := not_lt.1 (hNmin n (Nat.lt_succ_self n))
  have hlt : t < p n + Df φ Q (v n) (v (n + 1)) := by rw [← hps]; exact hN
  refine ⟨n, ?_⟩
  by_cases hw' : w = v n
  · subst hw'
    refine ⟨rfl, ?_⟩
    rcases hle.lt_or_eq with h | h
    · obtain ⟨m, hm⟩ := (hl n).gap hQ ht h
      have h1 := Df_lt (φ := φ) hQ (v n) (v (n + 1))
      have h2 : 0 ≤ (m : ℝ) * Q := by positivity
      linarith
    · exact h
  · exfalso
    obtain ⟨k, hk⟩ := hl n
    obtain ⟨l, hl'⟩ := ht
    have h1 := Df_lt (φ := φ) hQ (v n) (v (n + 1))
    have h2 : Df φ Q (v n) w = t - p n := Df_eq hQ (by linarith) (by linarith) (l - k) (by rw [hk, hl']; push_cast; ring)
    have h3 := (hnx _ (hv n)).2.2 w hw hw'
    rw [← hvs, h2] at h3
    linarith

def Fst (φ : V → ℝ) (Q : ℝ) (J1 : Set (V × ℝ)) (x : V) (q : ℝ) : Prop := IsLift φ Q x q ∧ (x, q) ∉ J1 ∧ (x, q - Q) ∈ J1

variable {J1 J2 : Set (V × ℝ)}

theorem down_n (hp : ∀ x p, (x, p) ∈ J1 → (x, p - Q) ∈ J1) {x : V} {p : ℝ} (h : (x, p) ∈ J1) (n : ℕ) : (x, p - n * Q) ∈ J1 := by
  induction n with
  | zero => simpa using h
  | succ n ih => have := hp _ _ ih; rwa [show p - ((n + 1 : ℕ) : ℝ) * Q = p - n * Q - Q by push_cast; ring]

theorem Fst.unique (hQ : 0 < Q) (hp : ∀ x p, (x, p) ∈ J1 → (x, p - Q) ∈ J1) {x : V} {q q' : ℝ} (h : Fst φ Q J1 x q) (h' : Fst φ Q J1 x q') : q = q' := by
  rcases lt_trichotomy q q' with hlt | h1 | hlt
  · obtain ⟨n, hn⟩ := h.1.gap hQ h'.1 hlt
    refine absurd ?_ h.2.1
    have := down_n hp h'.2.2 n
    rwa [hn, show q + Q + n * Q - Q - n * Q = q by ring] at this
  · exact h1
  · obtain ⟨n, hn⟩ := h'.1.gap hQ h.1 hlt
    refine absurd ?_ h'.2.1
    have := down_n hp h.2.2 n
    rwa [hn, show q' + Q + n * Q - Q - n * Q = q' by ring] at this

theorem mem_W (hQ : 0 < Q) (hw : IsWindow CL s φ Q f J1 J2) {x : V} {q : ℝ} (h : Fst φ Q J1 x q) : x ∈ WSet φ Q J1 J2 ↔ (x, q) ∈ J2 := by
  have hp : ∀ x p, (x, p) ∈ J1 → (x, p - Q) ∈ J1 := fun x p h => hw.per x p (hw.sub h)
  constructor
  · rintro ⟨p, h1, h2, h3⟩
    rwa [h.unique hQ hp ⟨h1, h3, hw.per x p h2⟩]
  · intro h2; exact ⟨q, h.1, h2, h.2.1⟩

/-- On a polygon that is turned once, an order that follows the window has pure initial segments. -/
theorem nb_turned (hQ : 0 < Q) (hfin : (LV CL P).Finite) (hP : P.card + 2 = s) (hfP : f ⊆ P) (hbig : ¬ (LV CL P).encard ≤ 4) (hT : TurnedOnce CL φ Q P)
    (hw : IsWindow CL s φ Q f J1 J2) (hpr : ∀ x ∈ LV CL P, ∃ q, Fst φ Q J1 x q) {r : V → ℕ}
    (hr : ∀ x ∈ LV CL P, ∀ y ∈ LV CL P, ∀ q q', Fst φ Q J1 x q → Fst φ Q J1 y q' → q < q' → (y ∈ WSet φ Q J1 J2 → x ∈ WSet φ Q J1 J2) → r x < r y) :
    ∀ m a b, Nb CL P a b → r a < m → r b < m → ∀ x ∈ LV CL P, r x < m → ∃ y, Nb CL P x y ∧ r y < m := by
  intro m a b hab ha hb x hx hxm
  have hp : ∀ x p, (x, p) ∈ J1 → (x, p - Q) ∈ J1 := fun x p h => hw.per x p (hw.sub h)
  obtain ⟨q, hq⟩ := hpr x hx
  obtain ⟨v, p, hv0, hp0, hnb, hps, hinc, hl, hvis⟩ := chain (p0 := q - 2 * Q) hQ hfin hT hx (by have := hq.1.add (-2); push_cast at this; rwa [show q - 2 * Q = q + -2 * Q by ring])
  have hmono : StrictMono p := strictMono_nat_of_lt_succ hinc
  have hact : ∀ n, Act CL s f (v n) (v (n + 1)) := fun n => Or.inr ⟨P, hfP, hP, hbig, hnb n⟩
  have hd1 : ∀ n k, (v (n + k), p (n + k)) ∈ J1 → (v n, p n) ∈ J1 := fun n k => by
    induction k with
    | zero => exact id
    | succ k ih => intro h; refine ih (hw.id1 _ _ _ (hact (n + k)) (hl _) ?_); rw [← hps]; exact h
  have hd2 : ∀ n k, (v (n + k), p (n + k)) ∈ J2 → (v n, p n) ∈ J2 := fun n k => by
    induction k with
    | zero => exact id
    | succ k ih => intro h; refine ih (hw.id2 _ _ _ (hact (n + k)) (hl _) ?_); rw [← hps]; exact h
  have hex : ∃ n, (v n, p n) ∉ J1 := by
    obtain ⟨n, h1, h2⟩ := hvis x hx q hq.1 (by linarith)
    exact ⟨n, by rw [h1, h2]; exact hq.2.1⟩
  obtain ⟨i, hi, himin⟩ : ∃ i, (v i, p i) ∉ J1 ∧ ∀ k < i, (v k, p k) ∈ J1 := by
    classical
    exact ⟨Nat.find hex, Nat.find_spec hex, fun k hk => not_not.1 (Nat.find_min hex hk)⟩
  have hout : ∀ n, i ≤ n → (v n, p n) ∉ J1 := fun n hn h => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; exact hi (hd1 i k h)
  have hin : ∀ n, (v n, p n) ∈ J1 → n < i := fun n h => by by_contra hh; exact hout n (not_lt.1 hh) h
  -- the value p i is above q - Q
  have hpi : q - Q < p i := by
    obtain ⟨n, h1, h2⟩ := hvis x hx (q - Q) (by have := hq.1.add (-1); push_cast at this; rwa [show q - Q = q + -1 * Q by ring]) (by linarith)
    have := hin n (by rw [h1, h2]; exact hq.2.2)
    rw [← h2]; exact hmono this

  have A : ∀ n, i ≤ n → p n < p i + Q → Fst φ Q J1 (v n) (p n) := fun n hn hlt => by
    refine ⟨hl n, hout n hn, ?_⟩
    have h1 : p i ≤ p n := hmono.monotone hn
    obtain ⟨k, h2, h3⟩ := hvis (v n) (hnb n).left (p n - Q) (by have := (hl n).add (-1); push_cast at this; rwa [show p n - Q = p n + -1 * Q by ring]) (by linarith)
    have : k < i := by
      by_contra hk
      have := hmono.monotone (not_lt.1 hk)
      linarith
    rw [← h3, ← h2]; exact himin k this

  have B' : ∀ w ∈ LV CL P, ∀ t, Fst φ Q J1 w t → ∃ n, i ≤ n ∧ v n = w ∧ p n = t ∧ p n < p i + Q := fun w hwP t ht => by
    have hge : q - 2 * Q ≤ t := by
      by_contra hlt
      push Not at hlt
      obtain ⟨t', h1, h2, h3⟩ := exists_lift_ge hQ ht.1 (q - 2 * Q)
      obtain ⟨n, hn⟩ := ht.1.gap hQ h1 (by linarith)
      obtain ⟨k, h4, h5⟩ := hvis w hwP t' h1 h2
      have h6 : k < i := by
        by_contra hk
        have := hmono.monotone (not_lt.1 hk)
        linarith
      have h7 := himin k h6
      rw [h4, h5] at h7
      have h8 := down_n hp h7 (n + 1)
      rw [hn, show t + Q + n * Q - ((n + 1 : ℕ) : ℝ) * Q = t by push_cast; ring] at h8
      exact ht.2.1 h8
    obtain ⟨n, h1, h2⟩ := hvis w hwP t ht.1 hge
    have hin' : i ≤ n := by
      by_contra hk
      have := himin n (not_le.1 hk)
      rw [h1, h2] at this
      exact ht.2.1 this
    refine ⟨n, hin', h1, h2, ?_⟩
    by_contra hk
    push Not at hk
    obtain ⟨k, h3, h4⟩ := hvis w hwP (t - Q) (by have := ht.1.add (-1); push_cast at this; rwa [show t - Q = t + -1 * Q by ring]) (by linarith)
    have h5 := hin k (by rw [h3, h4]; exact ht.2.2)
    have h6 := hmono h5
    linarith
  have mono : ∀ n n', i ≤ n → n < n' → p n' < p i + Q → r (v n) < r (v n') := fun n n' h1 h2 h3 => by
    have h4 := A n h1 ((hmono h2).trans h3)
    have h5 := A n' (h1.trans h2.le) h3
    refine hr _ (hnb n).left _ (hnb n').left _ _ h4 h5 (hmono h2) fun h6 => ?_
    rw [mem_W hQ hw h5] at h6
    rw [mem_W hQ hw h4]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h2.le
    exact hd2 n k h6
  obtain ⟨n, hn, h1, h2, h3⟩ := B' x hx q hq
  rcases hn.lt_or_eq with hlt | heq
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    refine ⟨v k, ?_, ?_⟩
    · have := (hnb k).symm; rwa [h1] at this
    · have := mono k (k + 1) (by omega) (Nat.lt_succ_self k) h3
      rw [h1] at this; exact this.trans hxm
  · subst heq
    obtain ⟨z, hz, hzx, hzm⟩ : ∃ z ∈ LV CL P, z ≠ x ∧ r z < m := by
      by_cases hax : a = x
      · exact ⟨b, hab.right, fun h => hab.2.2.1 (hax.trans h.symm), hb⟩
      · exact ⟨a, hab.left, hax, ha⟩
    obtain ⟨t, ht⟩ := hpr z hz
    obtain ⟨n', hn', h4, h5, h6⟩ := B' z hz t ht
    have hne : n' ≠ i := fun h => hzx (by rw [← h4, h, h1])
    refine ⟨v (i + 1), by have := hnb i; rwa [h1] at this, ?_⟩
    rcases (by omega : i + 1 ≤ n').lt_or_eq with h7 | h7
    · have := mono (i + 1) n' (by omega) h7 h6
      rw [h4] at this; exact this.trans hzm
    · rw [h7, h4]; exact hzm

end Chain

end L85PURE

namespace L85PURE

open Finset

variable {V : Type*} [DecidableEq V]

section Main

variable {CL : Set (Finset V)} {s : ℕ} {φ : V → ℝ} {Q : ℝ} {f : Finset V} {J1 J2 : Set (V × ℝ)}

theorem Act.symm {x y : V} (h : Act CL s f x y) : Act CL s f y x := by
  rcases h with ⟨ρ, h1, h2, h3, h4, h5, h6⟩ | ⟨P, h1, h2, h3, h4⟩
  · exact Or.inl ⟨ρ, h1, h3, h2, h4.symm, h6, h5⟩
  · exact Or.inr ⟨P, h1, h2, h3, h4.symm⟩

theorem windows_pure_proper (hQ : 0 < Q) (hM : Closed CL s) (hfin : CL.Finite)
    (hT : ∀ P : Finset V, f ⊆ P → P.card + 2 = s → ¬ (LV CL P).encard ≤ 4 → TurnedOnce CL φ Q P)
    (hw : IsWindow CL s φ Q f J1 J2) (hpr : ∀ x, ∃ q, Fst φ Q J1 x q) (hC : ∃ C ∈ CL, f ⊆ C ∧ ∀ v ∈ C, v ∉ f → v ∈ WSet φ Q J1 J2) : PureOn CL f (WSet φ Q J1 J2) := by
  classical
  obtain ⟨W, hW⟩ : ∃ W, W = WSet φ Q J1 J2 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : Finset V, ∀ v, v ∈ L ↔ ∃ C ∈ CL, v ∈ C := ⟨hfin.toFinset.biUnion id, fun v => by simp⟩
  have hp : ∀ x p, (x, p) ∈ J1 → (x, p - Q) ∈ J1 := fun x p h => hw.per x p (hw.sub h)
  choose q hq using hpr
  obtain ⟨e, he⟩ : ∃ e : V → ℕ, ∀ x ∈ L, ∀ y ∈ L, e x = e y → x = y := by
    refine ⟨fun x => if h : x ∈ L then (L.equivFin ⟨x, h⟩).val else 0, fun x hx y hy h => ?_⟩
    simp only [hx, hy, dite_eq_left] at h
    exact congrArg Subtype.val (L.equivFin.injective (Fin.ext h))
  let key : V → ℕ ×ₗ ℝ ×ₗ ℕ := fun x => toLex (if x ∈ W then 0 else 1, toLex (q x, e x))
  let r : V → ℕ := fun x => (L.filter fun y => key y < key x).card
  have r1 : ∀ x ∈ L, ∀ y, key x < key y → r x < r y := fun x hx y h => by
    refine Finset.card_lt_card ⟨fun z hz => ?_, fun h' => ?_⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
      exact Finset.mem_filter.2 ⟨h1, h2.trans h⟩
    · exact lt_irrefl _ (Finset.mem_filter.1 (h' (Finset.mem_filter.2 ⟨hx, h⟩))).2
  have hsep : Sep CL r := fun C hC C' hC' x hx y hy h => by
    have hxL := (hL x).2 ⟨C, hC, hx⟩
    have hyL := (hL y).2 ⟨C', hC', hy⟩
    rcases lt_trichotomy (key x) (key y) with h1 | h1 | h1
    · exact absurd h (r1 x hxL y h1).ne
    · have h2 := congrArg (fun k : ℕ ×ₗ ℝ ×ₗ ℕ => (ofLex (ofLex k).2).2) h1
      exact he x hxL y hyL h2
    · exact absurd h (r1 y hyL x h1).ne'
  have hrW : ∀ x ∈ L, (r x < (L.filter fun y => y ∈ W).card ↔ x ∈ W) := fun x hx => by
    constructor
    · intro h
      by_contra hxW
      refine absurd h (not_lt.2 (Finset.card_le_card fun y hy => ?_))
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
      refine Finset.mem_filter.2 ⟨h1, ?_⟩
      show toLex _ < toLex _
      rw [Prod.Lex.toLex_lt_toLex]
      left; simp [h2, hxW]
    · intro hxW
      refine Finset.card_lt_card ⟨fun z hz => ?_, fun h' => ?_⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
        refine Finset.mem_filter.2 ⟨h1, ?_⟩
        by_contra hzW
        have h3 : (toLex _ : ℕ ×ₗ ℝ ×ₗ ℕ) < toLex _ := h2
        rw [Prod.Lex.toLex_lt_toLex] at h3
        simp [hxW, hzW] at h3
      · exact lt_irrefl _ (Finset.mem_filter.1 (h' (Finset.mem_filter.2 ⟨hx, hxW⟩))).2
  have hLV : ∀ P, ∀ x ∈ LV CL P, x ∈ L := fun P x hx => by
    obtain ⟨-, C, hC, hxC⟩ := hx; exact (hL x).2 ⟨C, hC, hxC (Finset.mem_insert_self _ _)⟩
  have h2 : ∀ P : Finset V, f ⊆ P → P.card + 2 = s → PureAt CL r P := fun P hfP hP => by
    by_cases h4 : (LV CL P).encard ≤ 4
    · exact pure_small hM hP h4
    · refine pure_of_nb hM hP (nb_turned hQ (L.finite_toSet.subset (hLV P)) hP hfP h4 (hT P hfP hP h4) hw (fun x _ => ⟨q x, hq x⟩) fun x hx y hy a b ha hb hab h => ?_)
      refine r1 x (hLV P x hx) y ?_
      show toLex _ < toLex _
      rw [Prod.Lex.toLex_lt_toLex]
      rw [← hW] at h
      by_cases hyW : y ∈ W
      · right
        refine ⟨by simp [hyW, h hyW], ?_⟩
        rw [Prod.Lex.toLex_lt_toLex]
        left; rw [(hq x).unique hQ hp ha, (hq y).unique hQ hp hb]; exact hab
      · by_cases hxW : x ∈ W
        · left; simp [hyW, hxW]
        · right
          refine ⟨by simp [hyW, hxW], ?_⟩
          rw [Prod.Lex.toLex_lt_toLex]
          left; rw [(hq x).unique hQ hp ha, (hq y).unique hQ hp hb]; exact hab
  have main := pure_of_rank_two hM hsep f h2 (L.filter fun y => y ∈ W).card
  have tr : ∀ g : Finset V, (∃ C ∈ CL, g ⊆ C) → ((∀ v ∈ g, v ∉ f → v ∈ W) ↔ Below r (L.filter fun y => y ∈ W).card f g) := fun g ⟨C, hC, hgC⟩ =>
    ⟨fun h v hv hvf => (hrW v ((hL v).2 ⟨C, hC, hgC hv⟩)).2 (h v hv hvf), fun h v hv hvf => (hrW v ((hL v).2 ⟨C, hC, hgC hv⟩)).1 (h v hv hvf)⟩
  rw [← hW] at hC ⊢
  obtain ⟨C, hC, hfC, hCW⟩ := hC
  intro g hfg hgC hgW
  obtain ⟨D, hD, hgD, hDm⟩ := main ⟨C, hC, hfC, (tr C ⟨C, hC, subset_rfl⟩).1 hCW⟩ g hfg hgC ((tr g hgC).1 hgW)
  exact ⟨D, hD, hgD, (tr D ⟨D, hD, subset_rfl⟩).2 hDm⟩

theorem Fst.pass (hQ : 0 < Q) (hw : IsWindow CL s φ Q f J1 J2) {x y : V} (h : Act CL s f x y) (hy : ∃ q, Fst φ Q J1 y q) : ∃ q, Fst φ Q J1 x q := by
  classical
  obtain ⟨q, hq⟩ := hy
  obtain ⟨k, hk⟩ := hq.1
  obtain ⟨l, hl⟩ := Df_shift (φ := φ) hQ x y
  have h1 : IsLift φ Q x (q - Q - Df φ Q x y) := ⟨k - 1 - l, by rw [hl, hk]; push_cast; ring⟩
  have h2 : (x, q - Q - Df φ Q x y) ∈ J1 := hw.id1 x y _ h h1 (by rw [sub_add_cancel]; exact hq.2.2)
  have h3 : (x, q + Df φ Q y x) ∉ J1 := fun h' => hq.2.1 (hw.id1 y x _ h.symm hq.1 h')
  have h4 := hq.1.next hQ x
  have h5 := Df_nonneg (φ := φ) hQ x y
  have h6 := Df_nonneg (φ := φ) hQ y x
  obtain ⟨n, hn⟩ := h1.gap hQ h4 (by linarith)
  have hex : ∃ n : ℕ, (x, q - Q - Df φ Q x y + n * Q) ∉ J1 := ⟨n + 1, by rw [hn] at h3; push_cast; rwa [show q - Q - Df φ Q x y + (n + 1) * Q = q - Q - Df φ Q x y + Q + n * Q by ring]⟩
  have hn0 : Nat.find hex ≠ 0 := fun h0 => by
    have := Nat.find_spec hex; rw [h0] at this; exact this (by simpa using h2)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  refine ⟨q - Q - Df φ Q x y + (m + 1 : ℕ) * Q, by have := h1.add (m + 1 : ℕ); push_cast at this ⊢; exact this, by have := Nat.find_spec hex; rwa [hm] at this, ?_⟩
  have := not_not.1 (Nat.find_min hex (by rw [hm]; exact Nat.lt_succ_self m))
  push_cast
  rwa [show q - Q - Df φ Q x y + (m + 1) * Q - Q = q - Q - Df φ Q x y + m * Q by ring]

/-- `CL` is the finite set of the clusters (facets, `s` labels each) of a closed pseudomanifold with flip-connected links, `φ` a phase with values modulo `Q > 0`. Let `f`
be a face. If the link polygon of each face of codimension 2 over `f` that has five or more vertices is turned once by `φ`, strictly, then each window of the polygon order of the link of
`f` that holds a cluster of the link gives a pure complex, with facets of `s - |f|` labels. -/
theorem windows_pure (hQ : 0 < Q) (hM : Closed CL s) (hfin : CL.Finite)
    (hT : ∀ P : Finset V, f ⊆ P → P.card + 2 = s → ¬ (LV CL P).encard ≤ 4 → TurnedOnce CL φ Q P)
    (hw : IsWindow CL s φ Q f J1 J2) (hC : ∃ C ∈ CL, f ⊆ C ∧ ∀ v ∈ C, v ∉ f → v ∈ WSet φ Q J1 J2) : PureOn CL f (WSet φ Q J1 J2) := by
  classical
  let pr : V → Prop := fun x => ∃ q, Fst φ Q J1 x q
  let J : Set (V × ℝ) → Set (V × ℝ) := fun J0 => {z | (pr z.1 ∧ z ∈ J0) ∨ (¬ pr z.1 ∧ z.2 < 0)}
  have hJ : ∀ J0, IsIdeal CL s φ Q f J0 → IsIdeal CL s φ Q f (J J0) := fun J0 h0 x y p h hl hy => by
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.elim fun q hq => Fst.pass hQ hw h ⟨q, hq⟩, h0 x y p h hl h2⟩
    · exact Or.inr ⟨fun h3 => h1 (Fst.pass hQ hw h.symm h3), by have := Df_nonneg (φ := φ) hQ x y; simp only at h2 ⊢; linarith⟩
  have hw' : IsWindow CL s φ Q f (J J1) (J J2) := by
    refine ⟨hJ _ hw.id1, hJ _ hw.id2, fun z hz => ?_, fun x p hz => ?_⟩
    · rcases hz with ⟨h1, h2⟩ | h
      · exact Or.inl ⟨h1, hw.sub h2⟩
      · exact Or.inr h
    · rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, hw.per x p h2⟩
      · exact Or.inr ⟨h1, by simp only at h2 ⊢; linarith⟩
  have hWS : WSet φ Q (J J1) (J J2) = WSet φ Q J1 J2 := by
    ext x
    constructor
    · rintro ⟨p, h1, h2, h3⟩
      rcases h2 with ⟨h4, h5⟩ | h2
      · exact ⟨p, h1, h5, fun h6 => h3 (Or.inl ⟨h4, h6⟩)⟩
      · exact absurd (Or.inr h2) h3
    · rintro ⟨p, h1, h2, h3⟩
      have h4 : pr x := ⟨p, h1, h3, hw.per x p h2⟩
      refine ⟨p, h1, Or.inl ⟨h4, h2⟩, fun h5 => ?_⟩
      rcases h5 with ⟨-, h5⟩ | ⟨h5, -⟩
      · exact h3 h5
      · exact h5 h4
  have hpr : ∀ x, ∃ q, Fst φ Q (J J1) x q := fun x => by
    by_cases hx : pr x
    · obtain ⟨q, h1, h2, h3⟩ := id hx
      exact ⟨q, h1, fun h => h.elim (fun h => h2 h.2) fun h => h.1 hx, Or.inl ⟨hx, h3⟩⟩
    · obtain ⟨q, h1, h2, h3⟩ := exists_lift_ge hQ (self_lift (φ := φ) (Q := Q) x) 0
      exact ⟨q, h1, fun h => h.elim (fun h => hx h.1) fun h => absurd h.2 (not_lt.2 h2), Or.inr ⟨hx, by simp only; linarith⟩⟩
  rw [← hWS] at hC ⊢
  exact windows_pure_proper hQ hM hfin hT hw' hpr hC

end Main

end L85PURE

namespace L85PURE

open F1 F16 LAMPOLY

section Core

variable {A : Type*} [LinearOrder A] {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {K : Finset (Finset A)} {V : Finset A}
  {g : A → Module.Dual ℝ E} {h : A → ℝ}
  (hC : IsComplex K)
  (hb : ∀ f : Module.Dual ℝ E, ∃ C : ℝ, ∀ y, (∀ a ∈ V, g a y ≤ h a) → f y ≤ C)
  (hK : ∀ S, S ∈ K ↔ ∃ y, (∀ a ∈ V, g a y ≤ h a) ∧ ∀ a, a ∈ S ↔ a ∈ V ∧ g a y = h a)

/-- `y` is the vertex (a point) of the polytope whose tight forms are exactly those of `F` -/
def VertexOf (g : A → Module.Dual ℝ E) (h : A → ℝ) (V F : Finset A) (y : E) : Prop := (∀ a ∈ V, g a y ≤ h a) ∧ ∀ a, a ∈ F ↔ a ∈ V ∧ g a y = h a

include hC hK in
theorem ker_zero {F : Finset A} (hF : F ∈ K) (hc : F.card = Module.finrank ℝ E) {v : E} (hv : ∀ a ∈ F, g a v = 0) : v = 0 := by
  have hsp := (indep hC hK hF).span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_coe, Subspace.dual_finrank_eq, hc])
  refine (Module.forall_dual_apply_eq_zero_iff ℝ v).1 fun f => ?_
  have hf : f ∈ Submodule.span ℝ (Set.range fun a : F => g a) := hsp ▸ Submodule.mem_top
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨a, rfl⟩; exact hv a a.2
  · rfl
  · intro a b _ _ ha hb; rw [LinearMap.add_apply, ha, hb, add_zero]
  · intro r a _ ha; rw [LinearMap.smul_apply, ha, smul_zero]

include hC hK in
/-- the edge directions at a vertex -/
theorem dirs {F : Finset A} (hF : F ∈ K) (hc : F.card = Module.finrank ℝ E) : ∃ e : A → E, ∀ a ∈ F, ∀ b ∈ F, g b (e a) = if b = a then -1 else 0 := by
  classical
  let L : E →ₗ[ℝ] (F → ℝ) := LinearMap.pi fun a => g a
  have hfr : Module.finrank ℝ E = Module.finrank ℝ (F → ℝ) := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hc]
  have hLi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun v hv => ker_zero hC hK hF hc fun a ha => congrFun hv ⟨a, ha⟩
  have hLs : Function.Surjective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 hLi
  choose e he using fun a : A => hLs (fun b : F => if (b : A) = a then -1 else 0)
  exact ⟨e, fun a _ b hb => congrFun (he a) ⟨b, hb⟩⟩

include hC hb hK in
/-- one step along an edge -/
theorem edge {F : Finset A} (hF : F ∈ K) (hc : F.card = Module.finrank ℝ E) {a : A} (ha : a ∈ F) {e : E} (he : ∀ b ∈ F, g b e = if b = a then -1 else 0) :
    ∃ b, b ∉ F ∧ insert b (F.erase a) ∈ K ∧ ∀ y, VertexOf g h V F y → ∃ t : ℝ, 0 < t ∧ VertexOf g h V (insert b (F.erase a)) (y + t • e) := by
  classical
  obtain ⟨y, hy, hy'⟩ := (hK F).1 hF
  have uniq : ∀ z, VertexOf g h V F z → z = y := fun z hz => by
    rw [← sub_eq_zero]
    exact ker_zero hC hK hF hc fun a ha => by rw [map_sub, ((hz.2 a).1 ha).2, ((hy' a).1 ha).2, sub_self]
  have hne : e ≠ 0 := fun h' => by have := he a ha; rw [h', map_zero, if_pos rfl] at this; norm_num at this
  obtain ⟨t, ht, hP, b, hbV, hbv, hbt⟩ := LAMPOLY.step hb hy hne fun b hb hbt => by
    rw [he b ((hy' b).2 ⟨hb, hbt⟩)]; split_ifs <;> norm_num
  have hval : ∀ c ∈ F, g c (y + t • e) = h c - if c = a then t else 0 := fun c hcF => by
    rw [map_add, map_smul, he c hcF, ((hy' c).1 hcF).2]; split_ifs <;> simp [sub_eq_add_neg]
  let T := V.filter fun c => g c (y + t • e) = h c
  have hT : T ∈ K := (hK T).2 ⟨_, hP, fun c => Finset.mem_filter⟩
  have hbF : b ∉ F := fun h' => by rw [he b h'] at hbv; split_ifs at hbv <;> norm_num at hbv
  have hsub : insert b (F.erase a) ⊆ T := Finset.insert_subset (Finset.mem_filter.2 ⟨hbV, hbt⟩) fun c hc => by
    obtain ⟨hca, hcF⟩ := Finset.mem_erase.1 hc
    exact Finset.mem_filter.2 ⟨((hy' c).1 hcF).1, by rw [hval c hcF, if_neg hca, sub_zero]⟩
  have hcard : (insert b (F.erase a)).card = Module.finrank ℝ E := by
    rw [Finset.card_insert_of_notMem fun h' => hbF (Finset.mem_of_mem_erase h'), Finset.card_erase_add_one ha, hc]
  have hTe : insert b (F.erase a) = T := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact card_le hC hK hT)
  refine ⟨b, hbF, by rw [hTe]; exact hT, fun z hz => ⟨t, ht, ?_⟩⟩
  rw [uniq z hz, hTe]
  exact ⟨hP, fun c => Finset.mem_filter⟩

end Core

/-- no cited theorem. -/
theorem closed_of_polytope {A : Type*} [LinearOrder A] {K : Finset (Finset A)} (hC : IsComplex K) (hS : IsDualOfSimplePolytope K) :
    ∃ n, Closed (facets K : Set (Finset A)) n := by
  classical
  obtain ⟨E, _, _, _, g, h, -, hb, hK, hfull, -⟩ := hS
  have fK : ∀ {F}, F ∈ facets K → F ∈ K := fun hF => (Finset.mem_filter.1 hF).1
  have toF : ∀ {F}, F ∈ K → F.card = Module.finrank ℝ E → F ∈ facets K := fun {F} hF hc => by
    refine Finset.mem_filter.2 ⟨hF, fun G hG hFG => Finset.eq_of_subset_of_card_le hFG ?_⟩
    rw [hc]; exact card_le hC hK hG
  have cIns : ∀ {F : Finset A} {a b}, F.card = Module.finrank ℝ E → a ∈ F → b ∉ F → (insert b (F.erase a)).card = Module.finrank ℝ E := fun {F a b} hc ha hb => by
    rw [Finset.card_insert_of_notMem fun h' => hb (Finset.mem_of_mem_erase h'), Finset.card_erase_add_one ha, hc]
  refine ⟨Module.finrank ℝ E, fun C hCf => hfull C hCf, fun C hCf x hx => ?_, fun C hCf x hx y y' hy hy' h1 h2 => ?_, fun f C hCf C' hCf' hfC hfC' => ?_⟩
  · -- a flip exists
    obtain ⟨e, he⟩ := dirs hC hK (fK hCf) (hfull C hCf)
    obtain ⟨b, hbC, hT, -⟩ := edge hC hb hK (fK hCf) (hfull C hCf) hx (he x hx)
    exact ⟨b, hbC, toF hT (cIns (hfull C hCf) hx hbC)⟩
  · -- it is unique
    have hc := hfull C hCf
    obtain ⟨e, he⟩ := dirs hC hK (fK hCf) hc
    obtain ⟨z, hz, hz'⟩ := (hK C).1 (fK hCf)
    have ray : ∀ b, b ∉ C → insert b (C.erase x) ∈ facets K → ∃ t : ℝ, 0 < t ∧ (∀ a ∈ verts K, g a (z + t • e x) ≤ h a) ∧ g b (z + t • e x) = h b := fun b hbC hbK => by
      obtain ⟨w, hw, hw'⟩ := (hK _).1 (fK hbK)
      have hxT : x ∉ insert b (C.erase x) := fun h' => (Finset.mem_insert.1 h').elim (fun h' => hbC (h' ▸ hx)) fun h' => (Finset.mem_erase.1 h').1 rfl
      have hxV := ((hz' x).1 hx).1
      have hlt : g x w < h x := lt_of_le_of_ne (hw x hxV) fun h' => hxT ((hw' x).2 ⟨hxV, h'⟩)
      have hwz : w = z + (h x - g x w) • e x := by
        rw [← sub_eq_zero]
        refine ker_zero hC hK (fK hCf) hc fun a ha => ?_
        rw [map_sub, map_add, map_smul, he x hx a ha, ((hz' a).1 ha).2]
        by_cases hax : a = x
        · subst hax; simp
        · rw [if_neg hax, ((hw' a).1 (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hax, ha⟩))).2]; simp
      refine ⟨h x - g x w, by linarith, by rw [← hwz]; exact hw, ?_⟩
      rw [← hwz]; exact ((hw' b).1 (Finset.mem_insert_self _ _)).2
    -- the earlier of the two end points is tight for both
    have key : ∀ (b b' : A) (t t' : ℝ), b ∉ C → b ∈ verts K → 0 < t → t < t' → g b (z + t • e x) = h b → (∀ a ∈ verts K, g a (z + t' • e x) ≤ h a) → False := fun b b' t t' hbC hbV ht htt h3 h4 => by
      have h5 := lt_of_le_of_ne (hz b hbV) fun h' => hbC ((hz' b).2 ⟨hbV, h'⟩)
      have h6 := h4 b hbV
      rw [map_add, map_smul, smul_eq_mul] at h3 h6
      nlinarith
    obtain ⟨t, ht, h3, h4⟩ := ray y hy h1
    obtain ⟨t', ht', h3', h4'⟩ := ray y' hy' h2
    have hyV : y ∈ verts K := by
      obtain ⟨w, -, hw'⟩ := (hK _).1 (fK h1); exact ((hw' y).1 (Finset.mem_insert_self _ _)).1
    have hyV' : y' ∈ verts K := by
      obtain ⟨w, -, hw'⟩ := (hK _).1 (fK h2); exact ((hw' y').1 (Finset.mem_insert_self _ _)).1
    rcases lt_trichotomy t t' with h5 | h5 | h5
    · exact absurd (key y y' t t' hy hyV ht h5 h4 h3') id
    · subst h5
      by_contra hne
      let T := (verts K).filter fun c => g c (z + t • e x) = h c
      have hT : T ∈ K := (hK T).2 ⟨_, h3, fun c => Finset.mem_filter⟩
      have hsub : insert y (insert y' (C.erase x)) ⊆ T := by
        refine Finset.insert_subset (Finset.mem_filter.2 ⟨hyV, h4⟩) (Finset.insert_subset (Finset.mem_filter.2 ⟨hyV', h4'⟩) fun c hc => ?_)
        obtain ⟨hcx, hcC⟩ := Finset.mem_erase.1 hc
        refine Finset.mem_filter.2 ⟨((hz' c).1 hcC).1, ?_⟩
        rw [map_add, map_smul, he x hx c hcC, if_neg hcx, ((hz' c).1 hcC).2]; simp
      have h6 := (Finset.card_le_card hsub).trans (card_le hC hK hT)
      rw [Finset.card_insert_of_notMem, cIns hc hx hy'] at h6
      · omega
      · rw [Finset.mem_insert, not_or]; exact ⟨hne, fun h' => hy (Finset.mem_of_mem_erase h')⟩
    · exact absurd (key y' y t' t hy' hyV' ht' h5 h4' h3) id
  · -- a linear form that is largest at the vertex of `C'` leads from `C` to `C'`
    let ψ : Module.Dual ℝ E := ∑ a ∈ C', g a
    have hψ : ∀ z, ψ z = ∑ a ∈ C', g a z := fun z => by simp [ψ, LinearMap.sum_apply]
    have hy : ∀ F, ∃ y, F ∈ K → VertexOf g h (verts K) F y := fun F => by
      by_cases hF : F ∈ K
      · obtain ⟨y, hy⟩ := (hK F).1 hF; exact ⟨y, fun _ => hy⟩
      · exact ⟨0, fun h' => absurd h' hF⟩
    choose y hy using hy
    have hyC' := hy C' (fK hCf')
    induction' hn : ((facets K).filter fun D => ψ (y C) < ψ (y D)).card using Nat.strong_induction_on with n ih generalizing C
    by_cases hCC : C = C'
    · rw [hCC]
    have hyC := hy C (fK hCf)
    have hc := hfull C hCf
    obtain ⟨e, he⟩ := dirs hC hK (fK hCf) hc
    have hsum : y C' - y C = ∑ a ∈ C, (h a - g a (y C')) • e a := by
      rw [← sub_eq_zero]
      refine ker_zero hC hK (fK hCf) hc fun b hbC => ?_
      rw [map_sub, map_sub, map_sum, Finset.sum_eq_single b, map_smul, he b hbC b hbC, if_pos rfl, ((hyC.2 b).1 hbC).2, smul_eq_mul]
      · ring
      · intro a ha hab; rw [map_smul, he a ha b hbC, if_neg hab.symm, smul_zero]
      · intro h'; exact absurd hbC h'
    have hpos : 0 < ψ (y C' - y C) := by
      rw [map_sub, hψ, hψ, sub_pos]
      refine Finset.sum_lt_sum (fun a ha => ?_) ?_
      · rw [((hyC'.2 a).1 ha).2]; exact hyC.1 a ((hyC'.2 a).1 ha).1
      · by_contra hno
        push Not at hno
        refine hCC (Finset.eq_of_subset_of_card_le (fun a ha => ?_) (by rw [hc, hfull C' hCf'])).symm
        have h1 := (hyC'.2 a).1 ha
        exact (hyC.2 a).2 ⟨h1.1, le_antisymm (hyC.1 a h1.1) (by have := hno a ha; rwa [h1.2] at this)⟩
    rw [hsum, map_sum] at hpos
    obtain ⟨a, ha, hapos⟩ : ∃ a ∈ C, 0 < ψ ((h a - g a (y C')) • e a) := by
      by_contra hno; push Not at hno
      exact absurd hpos (not_lt.2 (Finset.sum_nonpos hno))
    rw [map_smul, smul_eq_mul] at hapos
    have haV := ((hyC.2 a).1 ha).1
    have h1 := hyC'.1 a haV
    have haC' : a ∉ C' := fun h' => by rw [((hyC'.2 a).1 h').2, sub_self, zero_mul] at hapos; exact lt_irrefl _ hapos
    have hea : 0 < ψ (e a) := by
      by_contra hno; push Not at hno
      have : (h a - g a (y C')) * ψ (e a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hno
      linarith
    obtain ⟨b, hbC, hT, hTy⟩ := edge hC hb hK (fK hCf) hc ha (he a ha)
    obtain ⟨t, ht, hTv⟩ := hTy (y C) hyC
    set D := insert b (C.erase a) with hD
    have hDf : D ∈ facets K := toF hT (cIns hc ha hbC)
    have hyD : y D = y C + t • e a := by
      rw [← sub_eq_zero]
      refine ker_zero hC hK hT (hfull D hDf) fun c hc => ?_
      rw [map_sub, (((hy D hT).2 c).1 hc).2, ((hTv.2 c).1 hc).2, sub_self]
    have hlt : ψ (y C) < ψ (y D) := by rw [hyD, map_add, map_smul, smul_eq_mul]; nlinarith
    have hfD : f ⊆ D := fun v hv => Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun h' => haC' (h' ▸ hfC' hv), hfC hv⟩)
    refine .head ⟨hCf, hDf, hfC, a, ha, fun h' => haC' (hfC' h'), b, hbC, rfl⟩ (ih _ ?_ D hDf hfD rfl)
    rw [← hn]
    refine Finset.card_lt_card ⟨fun G hG => ?_, fun h' => ?_⟩
    · obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hG
      exact Finset.mem_filter.2 ⟨h2, hlt.trans h3⟩
    · exact lt_irrefl _ (Finset.mem_filter.1 (h' (Finset.mem_filter.2 ⟨hDf, hlt⟩))).2

section Rows

open F18 F74

attribute [local instance] CLSTAB.ordV F16.AtomOf.linearOrder F16.CPFVtx.linearOrder XiVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-- it is closed, with flip-connected links, for every finite irreducible `W` and every regular row. -/
theorem closed_regular (Q : CoxFactor) (j : ℕ) (u : Q.G) (h : RegularRow Q j u) : ∃ n, Closed (facets (Lam Q.cs Q.chi j) : Set (Finset (AtomOf (Q.B →₀ ℝ)))) n :=
  closed_of_polytope (OrbitApi.orbitC_isComplex (gammaC Q.chi) (Rphi Q.chi)^[j] (F16.CpfApi.gammaC_isComplex Q.cs Q.chi)) (lam_regular Q j u h).1

/-- For every finite irreducible `W`, every regular row `(u, j)`, every phase `φ` on the labels modulo `Q > 0`, every face `f` of the label complex:
if each link polygon with five or more vertices over `f` is turned once by `φ`, strictly, then every window of the polygon order of the link of `f` that holds a cluster is pure. -/
theorem regular_windows (Q : CoxFactor) (j : ℕ) (u : Q.G) (h : RegularRow Q j u) (φ : AtomOf (Q.B →₀ ℝ) → ℝ) {q : ℝ} (hq : 0 < q) :
    ∃ n, (∀ C ∈ facets (Lam Q.cs Q.chi j), C.card = n) ∧ ∀ f : Finset (AtomOf (Q.B →₀ ℝ)),
      (∀ P : Finset (AtomOf (Q.B →₀ ℝ)), f ⊆ P → P.card + 2 = n → ¬ (LV (facets (Lam Q.cs Q.chi j) : Set (Finset (AtomOf (Q.B →₀ ℝ)))) P).encard ≤ 4 →
        TurnedOnce (facets (Lam Q.cs Q.chi j) : Set (Finset (AtomOf (Q.B →₀ ℝ)))) φ q P) →
      ∀ J1 J2, IsWindow (facets (Lam Q.cs Q.chi j) : Set (Finset (AtomOf (Q.B →₀ ℝ)))) n φ q f J1 J2 →
        (∃ C ∈ facets (Lam Q.cs Q.chi j), f ⊆ C ∧ ∀ v ∈ C, v ∉ f → v ∈ WSet φ q J1 J2) →
        PureOn (facets (Lam Q.cs Q.chi j) : Set (Finset (AtomOf (Q.B →₀ ℝ)))) f (WSet φ q J1 J2) := by
  obtain ⟨n, hn⟩ := closed_regular Q j u h
  exact ⟨n, hn.card, fun f hT J1 J2 hw hC => windows_pure hq hn (Finset.finite_toSet _) hT hw hC⟩

end Rows

end L85PURE

namespace L85PURE

/-! Part 1: from betweenness to "turned once" -/
section Comb

variable {V : Type*} [DecidableEq V] {CL : Set (Finset V)} {s : ℕ} {φ : V → ℝ} {Q : ℝ} {P : Finset V}

/-- a vertex of a link polygon has no third neighbour -/
theorem Nb.uniq (hM : Closed CL s) {x u w z : V} (hu : Nb CL P x u) (hw : Nb CL P x w) (hz : Nb CL P x z) (h : u ≠ w) : z = u ∨ z = w := by
  by_contra hno; push Not at hno
  have hC := hu.2.2.2
  have huC : u ∈ insert x (insert u P) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have he : (insert x (insert u P)).erase u = insert x P := by
    rw [Finset.insert_comm, Finset.erase_insert]
    simp only [Finset.mem_insert, not_or]; exact ⟨hu.2.2.1.symm, hu.2.1⟩
  have hn : ∀ v, v ≠ u → Nb CL P x v → v ∉ insert x (insert u P) := fun v hv h => by
    simp only [Finset.mem_insert, not_or]; exact ⟨h.2.2.1.symm, hv, h.2.1⟩
  have hi : ∀ v, Nb CL P x v → insert v ((insert x (insert u P)).erase u) ∈ CL := fun v h => by
    rw [he, Finset.insert_comm]; exact h.2.2.2
  exact hno.2 (hM.thin _ hC u huC z w (hn z hno.1 hz) (hn w h.symm hw) (hi z hz) (hi w hw))

/-- a link polygon with a closed walk of four different vertices has only these four vertices -/
theorem four_of_square (hM : Closed CL s) {x u v w : V} (h1 : Nb CL P x u) (h2 : Nb CL P u v) (h3 : Nb CL P v w) (h4 : Nb CL P w x) (huw : u ≠ w) (hxv : x ≠ v) :
    (LV CL P).encard ≤ 4 := by
  have inR : ∀ a ∈ ({x, u, v, w} : Finset V), ∀ b, Nb CL P a b → b ∈ ({x, u, v, w} : Finset V) := by
    intro a ha b hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    rcases ha with rfl | rfl | rfl | rfl
    · rcases Nb.uniq hM h1 h4.symm hab huw with h | h <;> simp [h]
    · rcases Nb.uniq hM h1.symm h2 hab hxv with h | h <;> simp [h]
    · rcases Nb.uniq hM h2.symm h3 hab huw with h | h <;> simp [h]
    · rcases Nb.uniq hM h3.symm h4 hab hxv.symm with h | h <;> simp [h]
  have key : ∀ C, Relation.ReflTransGen (FlipAt CL P) (insert u (insert v P)) C → ∃ a ∈ ({x, u, v, w} : Finset V), ∃ b ∈ ({x, u, v, w} : Finset V), Nb CL P a b ∧ C = insert a (insert b P) := by
    intro C hC
    induction hC with
    | refl => exact ⟨u, by simp, v, by simp, h2, rfl⟩
    | @tail C C' _ hs ih =>
      obtain ⟨a, ha, b, hb, hab, rfl⟩ := ih
      obtain ⟨-, hC', hf, c, hc, hcP, y, hy, rfl⟩ := hs
      have hcab : c = a ∨ c = b := by
        rcases Finset.mem_insert.1 hc with h | h
        · exact Or.inl h
        · exact Or.inr ((Finset.mem_insert.1 h).resolve_right hcP)
      have hy' : y ≠ a ∧ y ≠ b ∧ y ∉ P := by simpa only [Finset.mem_insert, not_or] using hy
      rcases hcab with rfl | rfl
      · have he : (insert c (insert b P)).erase c = insert b P := by
          rw [Finset.erase_insert]; simp only [Finset.mem_insert, not_or]; exact ⟨hab.2.2.1, hab.1⟩
        rw [he] at hC' ⊢
        have hn : Nb CL P b y := ⟨hab.2.1, hy'.2.2, hy'.2.1.symm, by rw [Finset.insert_comm]; exact hC'⟩
        exact ⟨y, inR b hb y hn, b, hb, hn.symm, rfl⟩
      · have he : (insert a (insert c P)).erase c = insert a P := by
          rw [Finset.insert_comm, Finset.erase_insert]; simp only [Finset.mem_insert, not_or]; exact ⟨hab.2.2.1.symm, hab.2.1⟩
        rw [he] at hC' ⊢
        have hn : Nb CL P a y := ⟨hab.1, hy'.2.2, hy'.1.symm, by rw [Finset.insert_comm]; exact hC'⟩
        exact ⟨y, inR a ha y hn, a, ha, hn.symm, rfl⟩
  have hsub : LV CL P ⊆ (({x, u, v, w} : Finset V) : Set V) := by
    rintro z ⟨hzP, C, hC, hzC⟩
    obtain ⟨a, ha, b, hb, -, rfl⟩ := key C (hM.conn P _ h2.2.2.2 C hC ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)) ((Finset.subset_insert _ _).trans hzC))
    have hz := hzC (Finset.mem_insert_self _ _)
    rcases Finset.mem_insert.1 hz with rfl | h
    · exact ha
    · rcases Finset.mem_insert.1 h with rfl | h
      · exact hb
      · exact absurd h hzP
  refine (Set.encard_le_encard hsub).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast Finset.card_le_four

/-- equal phases are equal for every reference label -/
theorem Df_eq_of_zero (hQ : 0 < Q) {x y : V} (h : Df φ Q x y = 0) (z : V) : Df φ Q z y = Df φ Q z x := by
  obtain ⟨k, hk⟩ := Df_shift (φ := φ) hQ x y
  rw [h] at hk
  unfold Df
  have : (φ y - φ z) / Q = (φ x - φ z) / Q + ((-k : ℤ) : ℝ) := by
    push_cast; field_simp; linarith
  rw [this, Int.fract_add_intCast]

/-- A link polygon with five or more vertices is turned once, strictly, if for each vertex `x` (the phases are read from `x` on) each vertex `v` that is neither
`x` nor a neighbour of `x` has a phase strictly between the phases of its two neighbours. -/
theorem turned_of_between (hQ : 0 < Q) (hM : Closed CL s) (hfin : CL.Finite) (hP : P.card + 2 = s) (hbig : ¬ (LV CL P).encard ≤ 4)
    (hB : ∀ x ∈ LV CL P, ∀ v u w, Nb CL P v u → Nb CL P v w → u ≠ w → v ≠ x → ¬ Nb CL P x v →
      (Df φ Q x u < Df φ Q x v ∧ Df φ Q x v < Df φ Q x w) ∨ (Df φ Q x w < Df φ Q x v ∧ Df φ Q x v < Df φ Q x u)) : TurnedOnce CL φ Q P := by
  intro x hx
  have hLf : (LV CL P).Finite := by
    refine (hfin.biUnion fun C _ => C.finite_toSet).subset ?_
    rintro v ⟨-, C, hC, hv⟩
    exact Set.mem_biUnion hC (hv (Finset.mem_insert_self _ _))
  obtain ⟨y0, -, h0, -, -⟩ := two_nb hM hP hx
  obtain ⟨y, hy, hmin⟩ := Set.exists_min_image (LV CL P \ {x}) (Df φ Q x) (hLf.subset Set.sdiff_subset) ⟨y0, h0.symm.left, h0.2.2.1.symm⟩
  obtain ⟨u, w, hu, hw, huw⟩ := two_nb hM hP hy.1
  have hyx : y ≠ x := hy.2
  have hxy : Nb CL P x y := by
    by_contra hno
    rcases hB x hx y u w hu hw huw hyx hno with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact absurd (hmin u ⟨hu.symm.left, fun h => hno (h ▸ hu.symm)⟩) (not_le.2 h1)
    · exact absurd (hmin w ⟨hw.symm.left, fun h => hno (h ▸ hw.symm)⟩) (not_le.2 h1)
  refine ⟨y, hxy, ?_, fun z hz hzx => hmin z ⟨hz, hzx⟩⟩
  rcases (Df_nonneg (φ := φ) hQ x y).eq_or_lt with h | h
  swap
  · exact h
  exfalso
  obtain ⟨x', hx', hn⟩ : ∃ x' ∈ LV CL P, x' ∉ (({y, u, w} : Finset V) : Set V) := by
    by_contra hno; push Not at hno
    refine hbig ((Set.encard_le_encard hno).trans ?_)
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast Finset.card_le_three.trans (by norm_num)
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hn
  have h1 := hB x' hx' y u w hu hw huw (fun e => hn.1 e.symm) fun h' => by
    rcases Nb.uniq hM hu hw h'.symm huw with e | e
    · exact hn.2.1 e
    · exact hn.2.2 e
  have h2 := Df_eq_of_zero hQ h.symm x'
  rcases Nb.uniq hM hu hw hxy.symm huw with e | e <;> subst e <;> rcases h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith

end Comb

end L85PURE

namespace L85PURE

/-! Part 2: the pairing of labels, and the expansions of the changed labels -/

open F1 F16 F74 Module
open HXT41 (levIdx)
open FANCHAR (lft time num HH eA eB tm Sup Dat)
open FANFLIP (stA stA_apply)

/-- the common vector `b p1 = b' q1` occurs in `b' q` only through a vector of `b` that is not in `b'` -/
theorem exch {κ H : Type*} [AddCommGroup H] [Module ℝ H] (b b' : Basis κ ℝ H) {q q1 p1 : κ} (h1 : b p1 = b' q1) (hq : q1 ≠ q) (hc : b.repr (b' q) p1 ≠ 0) :
    ∃ p, (∀ q', b p ≠ b' q') ∧ b.repr (b' q) p ≠ 0 ∧ b'.repr (b p) q1 ≠ 0 := by
  classical
  by_contra hno; push Not at hno
  have h2 : b'.repr (b' q) q1 = 0 := by
    rw [Basis.repr_self, Finsupp.single_apply]; exact ite_eq_right hq.symm
  have h3 : b' q = (b.repr (b' q)).sum fun p r => r • b p := by
    conv_lhs => rw [← b.linearCombination_repr (b' q)]
    rfl
  rw [h3, map_finsuppSum, Finsupp.sum, Finsupp.finsetSum_apply, Finset.sum_eq_single p1] at h2
  · rw [map_smul, Finsupp.smul_apply, h1, Basis.repr_self, Finsupp.single_apply, ite_eq_left rfl, smul_eq_mul, mul_one] at h2
    exact hc h2
  · intro p hp hne
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases h4 : ∀ q', b p ≠ b' q'
    · rw [hno p h4 (Finsupp.mem_support_iff.1 hp), mul_zero]
    · push Not at h4
      obtain ⟨q', h4⟩ := h4
      rw [h4, Basis.repr_self, Finsupp.single_apply, ite_eq_right, mul_zero]
      rintro rfl
      exact hne (b.injective (h4.trans h1.symm))
  · intro h; exact absurd (Finsupp.notMem_support_iff.1 h) hc

section Labels

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

/-- the pairing of the weight of the lift `(y, m)` with the root of the lift `(z, n)` -/
noncomputable def pp (y : B →₀ ℝ) (m : ℤ) (z : B →₀ ℝ) (n : ℤ) : ℝ := (SGINST.gal cs χ hM).B ((SGINST.gal cs χ hM).X (lft χ m y)) (lft χ n z)

theorem memFr {a : B →₀ ℝ} (ha : a ∈ aPos cs) : a ∈ (SGINST.gal cs χ hM).Fr (levIdx χ a) := by
  have h := HXT41.levIdx_spec cs hM χ ha
  rw [SGINST.gal_Fr, SGINST.mem_Frm_iff, ← HXT190.lev_eq_frameB cs χ (F84.Plugs.hST cs hM χ) _ h.1]
  exact h.2

theorem pp_shift (y z : B →₀ ℝ) (m n : ℤ) : pp cs χ hM y m z n = pp cs χ hM y (m - n) z 0 := by
  have h1 : lft χ m y = (SGINST.deck cs χ hM).f n (lft χ (m - n) y) := by
    change (SGINST.deck cs χ hM).f m y = (SGINST.deck cs χ hM).f n ((SGINST.deck cs χ hM).f (m - n) y)
    rw [← (SGINST.deck cs χ hM).add]; congr 2; ring
  unfold pp
  rw [h1, FANFLIP.lft_zero]
  exact (SGINST.deck cs χ hM).iso_X n _ _

theorem pp_zero (y z : B →₀ ℝ) : pp cs χ hM y 0 z 0 = (SGINST.gal cs χ hM).B ((SGINST.gal cs χ hM).X y) z := by
  unfold pp; rw [FANFLIP.lft_zero, FANFLIP.lft_zero]

theorem pp_one (y z : B →₀ ℝ) : pp cs χ hM y 1 z 0 = (SGINST.gal cs χ hM).B ((SGINST.gal cs χ hM).X z) y := by
  have h1 : lft χ 1 y = -(SGINST.gal cs χ hM).c y := (SGINST.deck cs χ hM).one y
  unfold pp
  rw [h1, FANFLIP.lft_zero, (SGINST.gal cs χ hM).X_deck, (SGINST.gal cs χ hM).euler', neg_neg]

theorem pp_self {y : B →₀ ℝ} (hy : y ∈ aPos cs) (m : ℤ) : pp cs χ hM y m y m = 1 := by
  rw [pp_shift, sub_self, pp_zero]; exact (SGINST.gal cs χ hM).wt_self (memFr cs χ hM hy)

theorem pp_next {y : B →₀ ℝ} (hy : y ∈ aPos cs) (m : ℤ) : pp cs χ hM y (m + 1) y m = 1 := by
  rw [pp_shift, add_sub_cancel_left, pp_one]; exact (SGINST.gal cs χ hM).wt_self (memFr cs χ hM hy)

/-- the value of the pairing for two labels in one window, the level of the first at least the level of the second -/
theorem pair_lev {y z : B →₀ ℝ} (hy : y ∈ aPos cs) (hz : z ∈ aPos cs) (hne : y ≠ z) (h : levIdx χ z ≤ levIdx χ y) :
    (SGINST.gal cs χ hM).B ((SGINST.gal cs χ hM).X y) z ≤ 0 ∧ ((SGINST.gal cs χ hM).B ((SGINST.gal cs χ hM).X y) z = 0 ↔ Compat χ y z) := by
  have hy1 := HXT41.levIdx_spec cs hM χ hy
  have hz1 := HXT41.levIdx_spec cs hM χ hz
  rcases h.lt_or_eq with h | h
  · refine ⟨(SGINST.gal cs χ hM).wt_nonpos (memFr cs χ hM hy) ?_ (by exact_mod_cast h) (memFr cs χ hM hz), ?_⟩
    · rw [SGINST.gal_h]; have := hy1.1; omega
    · rw [HXT198.eulerCompat cs hM χ y hy z hz h, (SGINST.gal cs χ hM).symm]
      change 2 * F16.CoxeterMatrix.geometricForm M z (xv χ y) = 0 ↔ _
      constructor
      · intro h'; linarith
      · intro h'; rw [h', mul_zero]
  · have h0 := (SGINST.gal cs χ hM).wt_orth (memFr cs χ hM hy) (h ▸ memFr cs χ hM hz) hne
    exact ⟨h0.le, iff_of_true h0 (HXT90.compat_of_lev_adj cs hM χ hy1.1 h.le (by omega) hy1.2 hz1.2 hne)⟩

/-- For two different labels and lifts with the time of `(z, n)` at most one period before the time of `(y, m)`: the pairing is at most `0`, and it is `0` exactly if the
labels are compatible. -/
theorem pair_main {y z : B →₀ ℝ} (hy : y ∈ aPos cs) (hz : z ∈ aPos cs) (hne : y ≠ z) {m n : ℤ} (h1 : time χ y m - (χ.order + 2) ≤ time χ z n) (h2 : time χ z n ≤ time χ y m) :
    pp cs χ hM y m z n ≤ 0 ∧ (pp cs χ hM y m z n = 0 ↔ Compat χ y z) := by
  have hy1 := (HXT41.levIdx_spec cs hM χ hy).1
  have hz1 := (HXT41.levIdx_spec cs hM χ hz).1
  have hL : (0 : ℤ) < (χ.order : ℤ) + 2 := by positivity
  unfold FANCHAR.time at h1 h2
  have h3 : 0 ≤ m - n := by
    by_contra h; push Not at h
    have : (m - n) * ((χ.order : ℤ) + 2) ≤ -1 * ((χ.order : ℤ) + 2) := mul_le_mul_of_nonneg_right (by omega) hL.le
    have e : (m - n) * ((χ.order : ℤ) + 2) = m * ((χ.order : ℤ) + 2) - n * ((χ.order : ℤ) + 2) := by ring
    omega
  have h4 : m - n ≤ 1 := by
    by_contra h; push Not at h
    have : 2 * ((χ.order : ℤ) + 2) ≤ (m - n) * ((χ.order : ℤ) + 2) := mul_le_mul_of_nonneg_right (by omega) hL.le
    have e : (m - n) * ((χ.order : ℤ) + 2) = m * ((χ.order : ℤ) + 2) - n * ((χ.order : ℤ) + 2) := by ring
    omega
  rw [pp_shift]
  rcases (show m - n = 0 ∨ m - n = 1 by omega) with h | h
  · rw [h, pp_zero]
    refine pair_lev cs χ hM hy hz hne ?_
    obtain rfl : m = n := by omega
    omega
  · rw [h, pp_one, (F49.compat_c1 cs χ).1 y hy z hz]
    refine pair_lev cs χ hM hz hy hne.symm ?_
    obtain rfl : m = n + 1 := by omega
    rw [add_mul, one_mul] at h1
    omega

include hM in
/-- a common label occurs only through a changed label. -/
theorem expansions {a a' : B → B →₀ ℝ} (ha : FANCHAR.Lists χ a) (ha' : FANCHAR.Lists χ a') :
    ∃ c d : B × ℤ → (B × ℤ →₀ ℝ),
      (∀ q, lft χ q.2 (a' q.1) = (c q).sum fun p r => r • lft χ p.2 (a p.1)) ∧
      (∀ p, lft χ p.2 (a p.1) = (d p).sum fun q r => r • lft χ q.2 (a' q.1)) ∧
      (∀ q p, c q p ≠ 0 → time χ (a p.1) p.2 ≤ time χ (a' q.1) q.2 ∧ time χ (a' q.1) q.2 - χ.order ≤ time χ (a p.1) p.2) ∧
      (∀ p q, d p q ≠ 0 → time χ (a p.1) p.2 ≤ time χ (a' q.1) q.2 ∧ time χ (a' q.1) q.2 ≤ time χ (a p.1) p.2 + χ.order) ∧
      (∀ q p1 q1, a p1.1 = a' q1.1 → p1.2 = q1.2 → q1 ≠ q → c q p1 ≠ 0 → ∃ p, (∀ i, a p.1 ≠ a' i) ∧ c q p ≠ 0 ∧ d p q1 ≠ 0) ∧
      ∀ p q1 p1, a p1.1 = a' q1.1 → p1.2 = q1.2 → p1 ≠ p → d p q1 ≠ 0 → ∃ q, (∀ i, a' q.1 ≠ a i) ∧ d p q ≠ 0 ∧ c q p1 ≠ 0 := by
  classical
  obtain ⟨G, hP, hG, -, -⟩ := FANCHAR.pr cs χ hM ha ha'
  obtain ⟨bB, hbB, hd⟩ := FANFLIP.dat cs χ hM ha ha' hG
  have hcom : ∀ (i j : B) (k : ℤ), a i = a' j → stA B (i, k) = bB (j, k) := fun i j k h => by
    rw [hbB, stA_apply]; unfold eB
    rw [Finset.sum_eq_single i]
    · dsimp only; rw [hP.G_unit h.symm, ite_eq_left rfl, one_smul, h, FANFLIP.num_self, add_zero]
    · intro i' _ hi; dsimp only; rw [hP.G_unit h.symm, ite_eq_right hi, zero_smul]
    · intro h'; exact absurd (Finset.mem_univ i) h'
  let π : HH B →ₗ[ℝ] (B →₀ ℝ) := (stA B).constr ℝ fun p => lft χ p.2 (a p.1)
  have hπA : ∀ p, π (stA B p) = lft χ p.2 (a p.1) := fun p => (stA B).constr_basis ℝ _ p
  have hπB : ∀ q, π (bB q) = lft χ q.2 (a' q.1) := fun q => by
    rw [hbB]; unfold eB
    rw [map_sum]
    refine Eq.trans ?_ (hP.lift_exp q.1 q.2).symm
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ← stA_apply, hπA]; rfl
  refine ⟨fun q => (stA B).repr (bB q), fun p => bB.repr (stA B p), fun q => ?_, fun p => ?_, fun q p h => ?_, fun p q h => ?_, fun q p1 q1 h1 h2 h3 h4 => ?_, fun p q1 p1 h1 h2 h3 h4 => ?_⟩
  · rw [← hπB]
    conv_lhs => rw [← (stA B).linearCombination_repr (bB q)]
    rw [Finsupp.linearCombination_apply, map_finsuppSum]
    exact Finsupp.sum_congr fun p _ => by rw [map_smul, hπA]
  · rw [← hπA]
    conv_lhs => rw [← bB.linearCombination_repr (stA B p)]
    rw [Finsupp.linearCombination_apply, map_finsuppSum]
    exact Finsupp.sum_congr fun q _ => by rw [map_smul, hπB]
  · exact hd.BA q p h
  · exact hd.AB p q h
  · have h5 : stA B p1 = bB q1 := by
      obtain ⟨i, k⟩ := p1; obtain ⟨j, k'⟩ := q1; dsimp only at h1 h2; subst h2; exact hcom i j k h1
    obtain ⟨p, k1, k2, k3⟩ := exch (stA B) bB h5 h3 h4
    exact ⟨p, fun i h => k1 (i, p.2) (hcom p.1 i p.2 h), k2, k3⟩
  · have h5 : stA B p1 = bB q1 := by
      obtain ⟨i, k⟩ := p1; obtain ⟨j, k'⟩ := q1; dsimp only at h1 h2; subst h2; exact hcom i j k h1
    obtain ⟨q, k1, k2, k3⟩ := exch bB (stA B) h5.symm h3 h4
    exact ⟨q, fun i h => k1 (i, q.2) (hcom i q.1 q.2 h.symm).symm, k2, k3⟩

end Labels

end L85PURE

namespace L85PURE

/-! Part 3: the time of the middle label of two flipped labels -/

open F1 F16 F74 Module
open HXT41 (levIdx)
open FANCHAR (lft time num)

section Middle

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

theorem time_succ (v : B →₀ ℝ) (m : ℤ) : time χ v (m + 1) = time χ v m + (χ.order + 2) := by unfold FANCHAR.time; ring

/-- two lifts of one label with times less than one period apart are equal -/
theorem lift_uniq {v : B →₀ ℝ} {m n : ℤ} (h1 : time χ v m - time χ v n < χ.order + 2) (h2 : time χ v n - time χ v m < χ.order + 2) : m = n := by
  have hL : (0 : ℤ) < (χ.order : ℤ) + 2 := by positivity
  unfold FANCHAR.time at h1 h2
  have e : (m - n) * ((χ.order : ℤ) + 2) = m * ((χ.order : ℤ) + 2) - n * ((χ.order : ℤ) + 2) := by ring
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · have : (m - n) * ((χ.order : ℤ) + 2) ≤ -1 * ((χ.order : ℤ) + 2) := mul_le_mul_of_nonneg_right (by omega) hL.le
    omega
  · have : 1 * ((χ.order : ℤ) + 2) ≤ (m - n) * ((χ.order : ℤ) + 2) := mul_le_mul_of_nonneg_right (by omega) hL.le
    omega

variable {b : B → B →₀ ℝ} (hb : FANCHAR.Lists χ b) {t : B →₀ ℝ} (ht : t ∈ aPos cs) {nt tu tw : ℤ} {e : B × ℤ →₀ ℝ}
  (he : lft χ nt t = e.sum fun p r => r • lft χ p.2 (b p.1)) (hs : ∀ p, e p ≠ 0 → tu ≤ time χ (b p.1) p.2 ∧ time χ (b p.1) p.2 ≤ tw)
  (hw : tw ≤ tu + χ.order + 1) (ht1 : tu ≤ time χ t nt) (ht2 : time χ t nt ≤ tw)

include he in
/-- the pairing with a lift, term by term -/
theorem eval (y : B →₀ ℝ) (m : ℤ) : pp cs χ hM y m t nt = e.sum fun p r => r * pp cs χ hM y m (b p.1) p.2 := by
  unfold pp; rw [he, map_finsuppSum]
  exact Finsupp.sum_congr fun p _ => by rw [map_smul, smul_eq_mul]

theorem compat_list (i j : B) (h : i ≠ j) (hb : FANCHAR.Lists χ b) : Compat χ (b i) (b j) :=
  ((F16.CpfApi.mem_gammaC_iff χ _).1 hb.2.1).2 _ (Finset.mem_image_of_mem b (Finset.mem_univ i)) _ (Finset.mem_image_of_mem b (Finset.mem_univ j)) fun h' => h (hb.1 h')

include he hs hw hb in
/-- the coefficient of a lift as a pairing -/
theorem coef {p : B × ℤ} (hp : e p ≠ 0) {m : ℤ} (hm : m = p.2 ∨ m = p.2 + 1) (h1 : time χ (b p.1) m - (χ.order + 2) ≤ tu) (h2 : tw ≤ time χ (b p.1) m) :
    e p = pp cs χ hM (b p.1) m t nt := by
  have hap : ∀ i, b i ∈ aPos cs := FANCHAR.mem_ap cs χ hb
  rw [eval cs χ hM he, Finsupp.sum, Finset.sum_eq_single p]
  · rcases hm with rfl | rfl
    · rw [pp_self cs χ hM (hap _), mul_one]
    · rw [pp_next cs χ hM (hap _), mul_one]
  · intro p' hp' hne
    have hp'0 := Finsupp.mem_support_iff.1 hp'
    have hi : p.1 ≠ p'.1 := fun h => by
      refine hne (Prod.ext h.symm ?_)
      have k1 := hs p hp; have k2 := hs p' hp'0
      rw [← h] at k2
      exact lift_uniq cs χ (v := b p.1) (by omega) (by omega)
    rw [((pair_main cs χ hM (hap p.1) (hap p'.1) (fun h => hi (hb.1 h)) (h1.trans (hs p' hp'0).1) ((hs p' hp'0).2.trans h2)).2).2 (compat_list cs χ _ _ hi hb), mul_zero]
  · intro h; exact absurd (Finsupp.notMem_support_iff.1 h) hp

include he hs hw hb ht ht1 ht2 hM in
/-- a label that is compatible with the expanded label has a time strictly inside the range -/
theorem strict {p : B × ℤ} (hp : e p ≠ 0) (hne : b p.1 ≠ t) (hc : Compat χ (b p.1) t) : tu < time χ (b p.1) p.2 ∧ time χ (b p.1) p.2 < tw := by
  have hap : ∀ i, b i ∈ aPos cs := FANCHAR.mem_ap cs χ hb
  have k := hs p hp
  constructor
  · refine lt_of_le_of_ne k.1 fun h => hp ?_
    have h1 : time χ (b p.1) (p.2 + 1) - (χ.order + 2) ≤ tu := by rw [time_succ]; omega
    have h2 : tw ≤ time χ (b p.1) (p.2 + 1) := by rw [time_succ]; omega
    rw [coef cs χ hM hb he hs hw hp (Or.inr rfl) h1 h2]
    exact (pair_main cs χ hM (hap p.1) ht hne (h1.trans ht1) (ht2.trans h2)).2.2 hc
  · refine lt_of_le_of_ne k.2 fun h => hp ?_
    have h1 : time χ (b p.1) p.2 - (χ.order + 2) ≤ tu := by omega
    rw [coef cs χ hM hb he hs hw hp (Or.inl rfl) h1 h.ge]
    exact (pair_main cs χ hM (hap p.1) ht hne (h1.trans ht1) (ht2.trans h.ge)).2.2 hc

include he hs hw hb ht ht1 ht2 hM in
/-- a lift at the start of the range has a coefficient that is not positive -/
theorem start_nonpos {p : B × ℤ} (hp : e p ≠ 0) (hne : b p.1 ≠ t) (h : time χ (b p.1) p.2 = tu) : e p ≤ 0 := by
  have hap : ∀ i, b i ∈ aPos cs := FANCHAR.mem_ap cs χ hb
  have h1 : time χ (b p.1) (p.2 + 1) - (χ.order + 2) ≤ tu := by rw [time_succ]; omega
  have h2 : tw ≤ time χ (b p.1) (p.2 + 1) := by rw [time_succ]; omega
  rw [coef cs χ hM hb he hs hw hp (Or.inr rfl) h1 h2]
  exact (pair_main cs χ hM (hap p.1) ht hne (h1.trans ht1) (ht2.trans h2)).1

end Middle

section Middle2

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

include hM in
/-- All times are taken in the
window from `s` to `s + h + 1`. -/
theorem middle {D D' V0 X0 : Finset (B →₀ ℝ)} (hD : IsCluster χ D) (hD' : IsCluster χ D') {s tu tv tw nx nu nv nw : ℤ} (hX : ∀ x ∈ X0, x ∈ aPos cs ∧ time χ x nx = s ∧ x ∉ D ∧ x ∉ D')
    (hU : ∀ u ∈ D, u ∉ D' → time χ u nu = tu) (hW : ∀ w ∈ D', w ∉ D → time χ w nw = tw) (hV : ∀ v ∈ V0, v ∈ D ∧ v ∈ D' ∧ time χ v nv = tv)
    (h1 : s ≤ tu) (h2 : tu < tw) (h3 : tw ≤ s + χ.order + 1) (h4 : s ≤ tv) (h5 : tv ≤ s + χ.order + 1)
    (hXP : ∀ x ∈ X0, ∀ p ∈ D, p ∈ D' → p ∉ V0 → Compat χ x p)
    (hinc : (∃ x ∈ X0, ∃ w ∈ D', w ∉ D ∧ ¬ Compat χ x w) ∨ ∃ x ∈ X0, (∀ w ∈ D', w ∉ D → Compat χ x w) ∧ ∃ u ∈ D, u ∉ D' ∧ ¬ Compat χ x u) : tu < tv ∧ tv < tw := by
  classical
  obtain ⟨a, ha, rfl⟩ := CLSTAB.list_of_cluster cs χ hD
  obtain ⟨a', ha', rfl⟩ := CLSTAB.list_of_cluster cs χ hD'
  have hap := FANCHAR.mem_ap cs χ ha
  have hap' := FANCHAR.mem_ap cs χ ha'
  have cm : ∀ x y, x ∈ aPos cs → y ∈ aPos cs → (Compat χ x y ↔ Compat χ y x) := fun x y hx hy => (F49.compat_c1 cs χ).1 x hx y hy
  have mA : ∀ {v}, v ∈ Finset.univ.image a ↔ ∃ i, a i = v := by simp
  have mA' : ∀ {v}, v ∈ Finset.univ.image a' ↔ ∃ i, a' i = v := by simp
  obtain ⟨c, d, hc, hd, tc, td, ec, ed⟩ := expansions cs χ hM ha ha'
  rcases hinc with ⟨x, hx, w, hw, hwD, hxw⟩ | ⟨x, hx, hxW, u, hu, huD, hxu⟩
  · obtain ⟨j, rfl⟩ := mA'.1 hw
    have hq := hW _ hw hwD
    have F1 : ∀ p, c (j, nw) p ≠ 0 → a p.1 ∉ Finset.univ.image a' → time χ (a p.1) p.2 = tu := fun p hp hn => by
      have k := tc _ _ hp; dsimp only at k; rw [hq] at k
      have k' := hU _ (mA.2 ⟨p.1, rfl⟩) hn
      have : p.2 = nu := lift_uniq cs χ (v := a p.1) (by omega) (by omega)
      rw [this]; exact k'
    have F2 : ∀ p, c (j, nw) p ≠ 0 → tu ≤ time χ (a p.1) p.2 ∧ time χ (a p.1) p.2 ≤ tw := fun p hp => by
      by_cases hn : a p.1 ∈ Finset.univ.image a'
      · obtain ⟨i1, h⟩ := mA'.1 hn
        have k := tc _ _ hp; dsimp only at k; rw [hq] at k
        obtain ⟨p', k1, k2, k3⟩ := ec (j, nw) p (i1, p.2) h.symm rfl (fun h' => hwD (mA.2 ⟨p.1, by rw [← h, (Prod.mk.inj h').1]⟩)) hp
        have k4 := td _ _ k3; dsimp only at k4; rw [h] at k4
        rw [F1 p' k2 fun h' => by obtain ⟨i, h'⟩ := mA'.1 h'; exact k1 i h'.symm] at k4
        exact ⟨k4.1, k.1⟩
      · rw [F1 p hp hn]; exact ⟨le_rfl, h2.le⟩
    have hex := hc (j, nw); dsimp only at hex
    have hne : ∀ i, a i ≠ a' j := fun i h => hwD (mA.2 ⟨i, h⟩)
    obtain ⟨p, hp, hpV⟩ : ∃ p, c (j, nw) p ≠ 0 ∧ a p.1 ∈ V0 := by
      by_contra hno; push Not at hno
      have hX1 := hX x hx
      have k := pair_main cs χ hM hX1.1 (hap' j) (fun h => hX1.2.2.2 (mA'.2 ⟨j, h.symm⟩)) (m := nx + 1) (n := nw) (by rw [time_succ]; omega) (by rw [time_succ]; omega)
      have k' : pp cs χ hM x (nx + 1) (a' j) nw < 0 := lt_of_le_of_ne k.1 fun h => hxw (k.2.1 h)
      rw [eval cs χ hM hex] at k'
      refine absurd k' (not_lt.2 (Finset.sum_nonneg fun p hp => ?_))
      have hp0 := Finsupp.mem_support_iff.1 hp
      have r := F2 p hp0
      have l := pair_main cs χ hM hX1.1 (hap p.1) (fun h => hX1.2.2.1 (mA.2 ⟨p.1, h.symm⟩)) (m := nx + 1) (n := p.2) (by rw [time_succ]; omega) (by rw [time_succ]; omega)
      by_cases hn : a p.1 ∈ Finset.univ.image a'
      · dsimp only
        rw [l.2.2 (hXP x hx _ (mA.2 ⟨p.1, rfl⟩) hn (hno p hp0)), mul_zero]
      · exact mul_nonneg_of_nonpos_of_nonpos (start_nonpos cs χ hM ha (hap' j) hex F2 (by omega) (by omega) (by omega) hp0 (hne p.1) (F1 p hp0 hn)) l.1
    have hpD' : a p.1 ∈ Finset.univ.image a' := (hV _ hpV).2.1
    obtain ⟨i1, hi1⟩ := mA'.1 hpD'
    have hcp : Compat χ (a p.1) (a' j) := by
      rw [← hi1]; exact compat_list cs χ _ _ (fun h => hne p.1 (by rw [← hi1, h])) ha'
    have st := strict cs χ hM ha (hap' j) hex F2 (by omega) (by omega) (by omega) hp (hne p.1) hcp
    have hv := (hV _ hpV).2.2
    have : p.2 = nv := lift_uniq cs χ (v := a p.1) (by omega) (by omega)
    rw [this, hv] at st; exact st
  · obtain ⟨i, rfl⟩ := mA.1 hu
    have hq := hU _ hu huD
    have F1 : ∀ q, d (i, nu) q ≠ 0 → a' q.1 ∉ Finset.univ.image a → time χ (a' q.1) q.2 = tw := fun q hp hn => by
      have k := td _ _ hp; dsimp only at k; rw [hq] at k
      have k' := hW _ (mA'.2 ⟨q.1, rfl⟩) hn
      have : q.2 = nw := lift_uniq cs χ (v := a' q.1) (by omega) (by omega)
      rw [this]; exact k'
    have F2 : ∀ q, d (i, nu) q ≠ 0 → tu ≤ time χ (a' q.1) q.2 ∧ time χ (a' q.1) q.2 ≤ tw := fun q hp => by
      by_cases hn : a' q.1 ∈ Finset.univ.image a
      · obtain ⟨i1, h⟩ := mA.1 hn
        have k := td _ _ hp; dsimp only at k; rw [hq] at k
        obtain ⟨q', k1, k2, k3⟩ := ed (i, nu) q (i1, q.2) h rfl (fun h' => huD (mA'.2 ⟨q.1, by rw [← h, (Prod.mk.inj h').1]⟩)) hp
        have k4 := tc _ _ k3; dsimp only at k4; rw [h] at k4
        rw [F1 q' k2 fun h' => by obtain ⟨i, h'⟩ := mA.1 h'; exact k1 i h'.symm] at k4
        exact ⟨k.1, k4.1⟩
      · rw [F1 q hp hn]; exact ⟨h2.le, le_rfl⟩
    have hex := hd (i, nu); dsimp only at hex
    have hne : ∀ j, a' j ≠ a i := fun j h => huD (mA'.2 ⟨j, h⟩)
    have hX1 := hX x hx
    obtain ⟨q, hp, hpV⟩ : ∃ q, d (i, nu) q ≠ 0 ∧ a' q.1 ∈ V0 := by
      by_contra hno; push Not at hno
      have k := pair_main cs χ hM hX1.1 (hap i) (fun h => hX1.2.2.1 (mA.2 ⟨i, h.symm⟩)) (m := nx + 1) (n := nu) (by rw [time_succ]; omega) (by rw [time_succ]; omega)
      refine hxu (k.2.1 ?_)
      rw [eval cs χ hM hex]
      refine Finset.sum_eq_zero fun q hq => ?_
      have hp0 := Finsupp.mem_support_iff.1 hq
      have r := F2 q hp0
      have l := pair_main cs χ hM hX1.1 (hap' q.1) (fun h => hX1.2.2.2 (mA'.2 ⟨q.1, h.symm⟩)) (m := nx + 1) (n := q.2) (by rw [time_succ]; omega) (by rw [time_succ]; omega)
      dsimp only
      by_cases hn : a' q.1 ∈ Finset.univ.image a
      · rw [l.2.2 (hXP x hx _ hn (mA'.2 ⟨q.1, rfl⟩) (hno q hp0)), mul_zero]
      · rw [l.2.2 (hxW _ (mA'.2 ⟨q.1, rfl⟩) hn), mul_zero]
    obtain ⟨i1, hi1⟩ := mA.1 (hV _ hpV).1
    have hcp : Compat χ (a' q.1) (a i) := by
      rw [← hi1]; exact compat_list cs χ _ _ (fun h => hne q.1 (by rw [← hi1, h])) ha
    have st := strict cs χ hM ha' (hap i) hex F2 (by omega) (by omega) (by omega) hp (hne q.1) hcp
    have hv := (hV _ hpV).2.2
    have : q.2 = nv := lift_uniq cs χ (v := a' q.1) (by omega) (by omega)
    rw [this, hv] at st; exact st

end Middle2

end L85PURE

namespace L85PURE

/-! Part 4: the time turns each big link polygon once, strictly, in the rows at a real eigenvalue -/

open F1 F16 F74 LAMPOLY Module
open HXT41 (levIdx)
open FANCHAR (lft time num)

attribute [local instance] CLSTAB.ordV F16.AtomOf.linearOrder

section Real

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

include hM in
/-- the rotation raises the level by `2`, modulo `h + 2` -/
theorem lev_iter (m : ℕ) {a : B →₀ ℝ} (ha : a ∈ aPos cs) : levIdx χ ((Rphi χ)^[m] a) = (levIdx χ a + 2 * m) % (χ.order + 2) := by
  have hL := F44.OptApi.levelsL1_at cs hM χ
  induction m with
  | zero =>
    have := (HXT41.levIdx_spec cs hM χ ha).1
    rw [mul_zero, add_zero, Nat.mod_eq_of_lt (by omega)]; rfl
  | succ m ih =>
    have hm := R_mem cs χ hM m ha
    have h1 := HXT41.levIdx_spec cs hM χ hm
    rw [Function.iterate_succ_apply']
    have h2 : Rphi χ ((Rphi χ)^[m] a) ∈ lev χ ((levIdx χ ((Rphi χ)^[m] a) + 2) % (χ.order + 2)) := by
      rw [← hL.2.2 _ h1.1]; exact Set.mem_image_of_mem _ h1.2
    rw [HXT41.levIdx_eq cs hM χ (Nat.lt_succ_iff.1 (Nat.mod_lt _ (by omega))) h2, ih, Nat.mod_add_mod]
    congr 1

variable {j : ℕ}

/-- the labels of a set of orbits -/
noncomputable def lab (F : Finset (AtomOf (B →₀ ℝ))) : Finset (B →₀ ℝ) := F.biUnion AtomOf.val

theorem mem_lab {F : Finset (AtomOf (B →₀ ℝ))} {a : B →₀ ℝ} : a ∈ lab F ↔ ∃ O ∈ F, a ∈ O.val := by unfold lab; exact Finset.mem_biUnion

/-- the value of the phase difference: the time of `z` in the window that starts at the level of `x` -/
theorem Df_lev {φ : AtomOf (B →₀ ℝ) → ℝ} {x z : AtomOf (B →₀ ℝ)} {lx lz : ℕ} (hx : φ x = lx) (hz : φ z = lz) (h1 : lx ≤ χ.order + 1) (h2 : lz ≤ χ.order + 1) :
    Df φ ((χ.order : ℝ) + 2) x z = (((lz : ℤ) + (if lx ≤ lz then 0 else 1) * ((χ.order : ℤ) + 2) - lx : ℤ) : ℝ) := by
  refine Df_eq (by positivity) ?_ ?_ (if lx ≤ lz then 0 else 1) ?_
  · exact_mod_cast (show (0 : ℤ) ≤ (lz : ℤ) + (if lx ≤ lz then 0 else 1) * ((χ.order : ℤ) + 2) - lx by split_ifs <;> omega)
  · have : (lz : ℤ) + (if lx ≤ lz then 0 else 1) * ((χ.order : ℤ) + 2) - lx < (χ.order : ℤ) + 2 := by split_ifs <;> omega
    exact_mod_cast this
  · rw [hx, hz]; push_cast; ring

set_option maxHeartbeats 4000000 in
include hM in
/-- Let `h + 2` divide `2 j` (so `R^j` keeps the times of the labels), let each facet of the complex `Lam(j)` be a
full cluster, and let `φ` be the time of the labels of an orbit. Then for each face `P` of codimension 2 whose link polygon has five or more vertices, the phase `φ` modulo `h + 2` turns this polygon
once, strictly. -/
theorem real_turned (hreal : (χ.order + 2) ∣ 2 * j) (hfull : ∀ F ∈ facets (Lam cs χ j), IsCluster χ (F.biUnion AtomOf.val)) {n : ℕ}
    (hn : Closed (facets (Lam cs χ j) : Set (Finset (AtomOf (B →₀ ℝ)))) n) {φ : AtomOf (B →₀ ℝ) → ℝ} (hφ : ∀ O ∈ verts (Lam cs χ j), ∀ a ∈ O.val, φ O = levIdx χ a)
    {P : Finset (AtomOf (B →₀ ℝ))} (hP : P.card + 2 = n) (hbig : ¬ (LV (facets (Lam cs χ j) : Set (Finset (AtomOf (B →₀ ℝ)))) P).encard ≤ 4) :
    TurnedOnce (facets (Lam cs χ j) : Set (Finset (AtomOf (B →₀ ℝ)))) φ ((χ.order : ℝ) + 2) P := by
  classical
  have hG : IsComplex (gammaC χ) := F16.CpfApi.gammaC_isComplex cs χ
  have hG' := F16.CpfApi.mem_gammaC_iff χ
  have fL : ∀ {F}, F ∈ facets (Lam cs χ j) → F ∈ Lam cs χ j := fun hF => (Finset.mem_filter.1 hF).1
  have hcl : ∀ {F}, F ∈ facets (Lam cs χ j) → IsCluster χ (lab F) := fun {F} hF => hfull F hF
  -- the orbits
  have hat : ∀ {F O}, F ∈ facets (Lam cs χ j) → O ∈ F → O.val ∈ atoms (gammaC χ) (Rphi χ)^[j] := fun hF hO => (mem_orb.1 (fL hF)).1 _ hO
  have hLv : ∀ {F O}, F ∈ facets (Lam cs χ j) → O ∈ F → ∃ l : ℕ, l ≤ χ.order + 1 ∧ φ O = l ∧ ∀ a ∈ O.val, a ∈ aPos cs ∧ levIdx χ a = l := fun {F O} hF hO => by
    have hO' := hat hF hO
    obtain ⟨h1, ⟨a, ha⟩, -, -⟩ := OrbitApi.mem_atoms_iff.1 hO'
    have hsub := ((hG' _).1 h1).1
    have hl := atom_ind hG hO' (fun b => levIdx χ b = levIdx χ a) (fun b hb h => by
      have hb1 := HXT41.levIdx_spec cs hM χ (hsub hb)
      obtain ⟨k, hk⟩ := hreal
      rw [lev_iter cs χ hM j (hsub hb), hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; exact h) ha rfl
    exact ⟨levIdx χ a, (HXT41.levIdx_spec cs hM χ (hsub ha)).1, hφ O ((mem_vert hG).2 hO') a ha, fun b hb => ⟨hsub hb, hl b hb⟩⟩
  have hdis : ∀ {F F' O O' a}, F ∈ facets (Lam cs χ j) → F' ∈ facets (Lam cs χ j) → O ∈ F → O' ∈ F' → a ∈ O.val → a ∈ O'.val → O = O' := fun hF hF' hO hO' h1 h2 =>
    atom_eq hG (hat hF hO) (hat hF' hO') h1 h2
  have cm : ∀ x y, x ∈ aPos cs → y ∈ aPos cs → Compat χ x y → Compat χ y x := fun x y hx hy h => ((F49.compat_c1 cs χ).1 x hx y hy).1 h
  have hcF : ∀ {F}, F ∈ facets (Lam cs χ j) → ∀ a ∈ lab F, ∀ b ∈ lab F, a ≠ b → Compat χ a b := fun hF => ((hG' _).1 (hcl hF).1).2
  have hpF : ∀ {F}, F ∈ facets (Lam cs χ j) → ∀ a ∈ lab F, a ∈ aPos cs := fun hF => ((hG' _).1 (hcl hF).1).1
  -- compatible orbits are neighbours
  have flag : ∀ y ∈ LV (facets (Lam cs χ j) : Set (Finset (AtomOf (B →₀ ℝ)))) P, ∀ z ∈ LV (facets (Lam cs χ j) : Set (Finset (AtomOf (B →₀ ℝ)))) P, y ≠ z →
      (∀ a ∈ y.val, ∀ b ∈ z.val, Compat χ a b) → Nb (facets (Lam cs χ j) : Set (Finset (AtomOf (B →₀ ℝ)))) P y z := by
    rintro y ⟨hyP, C, hC, hyC⟩ z ⟨hzP, C', hC', hzC⟩ hyz hcomp
    have hC : C ∈ facets (Lam cs χ j) := hC
    have hC' : C' ∈ facets (Lam cs χ j) := hC'
    refine ⟨hyP, hzP, hyz, ?_⟩
    have key : insert y (insert z P) ∈ Lam cs χ j := by
      refine mem_orb.2 ⟨fun O hO => ?_, (hG' _).2 ⟨fun a ha => ?_, fun a ha b hb hab => ?_⟩⟩
      · rcases Finset.mem_insert.1 hO with rfl | hO
        · exact hat hC (hyC (Finset.mem_insert_self _ _))
        · exact hat hC' (hzC hO)
      · obtain ⟨O, hO, haO⟩ := Finset.mem_biUnion.1 ha
        rcases Finset.mem_insert.1 hO with rfl | hO
        · exact hpF hC a (mem_lab.2 ⟨_, hyC (Finset.mem_insert_self _ _), haO⟩)
        · exact hpF hC' a (mem_lab.2 ⟨_, hzC hO, haO⟩)
      · obtain ⟨O, hO, haO⟩ := Finset.mem_biUnion.1 ha
        obtain ⟨O', hO', hbO⟩ := Finset.mem_biUnion.1 hb
        have two : ∀ O ∈ insert z P, ∀ a ∈ O.val, ∀ b ∈ y.val, b ≠ a → Compat χ b a := fun O hO a haO b hb hba => by
          rcases Finset.mem_insert.1 hO with e | hO
          · exact hcomp b hb a (e ▸ haO)
          · exact hcF hC b (mem_lab.2 ⟨y, hyC (Finset.mem_insert_self _ _), hb⟩) a (mem_lab.2 ⟨O, hyC (Finset.mem_insert_of_mem hO), haO⟩) hba
        rcases Finset.mem_insert.1 hO with e | hO1 <;> rcases Finset.mem_insert.1 hO' with e' | hO1'
        · exact hcF hC a (mem_lab.2 ⟨y, hyC (Finset.mem_insert_self _ _), e ▸ haO⟩) b (mem_lab.2 ⟨y, hyC (Finset.mem_insert_self _ _), e' ▸ hbO⟩) hab
        · exact two O' hO1' b hbO a (e ▸ haO) hab
        · exact cm _ _ (hpF hC b (mem_lab.2 ⟨y, hyC (Finset.mem_insert_self _ _), e' ▸ hbO⟩)) (hpF hC' a (mem_lab.2 ⟨O, hzC hO1, haO⟩)) (two O hO1 a haO b (e' ▸ hbO) hab.symm)
        · exact hcF hC' a (mem_lab.2 ⟨_, hzC hO1, haO⟩) b (mem_lab.2 ⟨_, hzC hO1', hbO⟩) hab
    obtain ⟨F, hF, hsub⟩ := HXT6.exists_facet_superset key
    have hcard : (insert y (insert z P)).card = n := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hzP]
      · omega
      · rw [Finset.mem_insert, not_or]; exact ⟨hyz, hyP⟩
    rw [Finset.eq_of_subset_of_card_le hsub (by rw [hn.card F hF, hcard])]
    exact hF
  refine turned_of_between (by positivity) hn (Finset.finite_toSet _) hP hbig ?_
  intro x hx v u w hvu hvw huw hvx hxv
  have hxu : x ≠ u := fun h => hxv (h ▸ hvu.symm)
  have hxw : x ≠ w := fun h => hxv (h ▸ hvw.symm)
  obtain ⟨hxP, Cx, hCx, hxC⟩ := id hx
  have hCx : Cx ∈ facets (Lam cs χ j) := hCx
  have hDu : insert v (insert u P) ∈ facets (Lam cs χ j) := hvu.2.2.2
  have hDw : insert v (insert w P) ∈ facets (Lam cs χ j) := hvw.2.2.2
  have hxCx := hxC (Finset.mem_insert_self x P)
  obtain ⟨lx, kx, ex, hlx⟩ := hLv hCx hxCx
  obtain ⟨lv, kv, ev, hlv⟩ := hLv hDu (O := v) (by simp)
  obtain ⟨lu, ku, eu, hlu⟩ := hLv hDu (O := u) (by simp)
  obtain ⟨lw, kw, ew, hlw⟩ := hLv hDw (O := w) (by simp)
  rw [Df_lev cs χ ex ev kx kv, Df_lev cs χ ex eu kx ku, Df_lev cs χ ex ew kx kw]
  -- the labels of `x` are not labels of the two clusters
  have hxD : ∀ {F}, F ∈ facets (Lam cs χ j) → x ∉ F → ∀ a ∈ x.val, a ∉ lab F := fun hF hxF a ha h => by
    obtain ⟨O, hO, haO⟩ := mem_lab.1 h
    exact hxF (hdis hCx hF hxCx hO ha haO ▸ hO)
  have hxDu : x ∉ insert v (insert u P) := by simp only [Finset.mem_insert, not_or]; exact ⟨hvx.symm, hxu, hxP⟩
  have hxDw : x ∉ insert v (insert w P) := by simp only [Finset.mem_insert, not_or]; exact ⟨hvx.symm, hxw, hxP⟩
  -- the changed labels
  have hsu : ∀ a ∈ lab (insert v (insert u P)), a ∉ lab (insert v (insert w P)) → a ∈ u.val := fun a ha hn => by
    obtain ⟨O, hO, haO⟩ := mem_lab.1 ha
    rcases Finset.mem_insert.1 hO with rfl | hO
    · exact absurd (mem_lab.2 ⟨O, Finset.mem_insert_self _ _, haO⟩) hn
    · rcases Finset.mem_insert.1 hO with rfl | hO
      · exact haO
      · exact absurd (mem_lab.2 ⟨O, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hO), haO⟩) hn
  have hsw : ∀ a ∈ lab (insert v (insert w P)), a ∉ lab (insert v (insert u P)) → a ∈ w.val := fun a ha hn => by
    obtain ⟨O, hO, haO⟩ := mem_lab.1 ha
    rcases Finset.mem_insert.1 hO with rfl | hO
    · exact absurd (mem_lab.2 ⟨O, Finset.mem_insert_self _ _, haO⟩) hn
    · rcases Finset.mem_insert.1 hO with rfl | hO
      · exact haO
      · exact absurd (mem_lab.2 ⟨O, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hO), haO⟩) hn
  have huDw : u ∉ insert v (insert w P) := by simp only [Finset.mem_insert, not_or]; exact ⟨hvu.2.2.1.symm, huw, hvu.2.1⟩
  have hwDu : w ∉ insert v (insert u P) := by simp only [Finset.mem_insert, not_or]; exact ⟨hvw.2.2.1.symm, huw.symm, hvw.2.1⟩
  have huD : ∀ a ∈ u.val, a ∈ lab (insert v (insert u P)) ∧ a ∉ lab (insert v (insert w P)) := fun a ha => by
    refine ⟨mem_lab.2 ⟨u, by simp, ha⟩, fun h => ?_⟩
    obtain ⟨O, hO, haO⟩ := mem_lab.1 h
    exact huDw (hdis hDu hDw (O := u) (by simp) hO ha haO ▸ hO)
  have hwD : ∀ a ∈ w.val, a ∈ lab (insert v (insert w P)) ∧ a ∉ lab (insert v (insert u P)) := fun a ha => by
    refine ⟨mem_lab.2 ⟨w, by simp, ha⟩, fun h => ?_⟩
    obtain ⟨O, hO, haO⟩ := mem_lab.1 h
    exact hwDu (hdis hDw hDu (O := w) (by simp) hO ha haO ▸ hO)
  have hvD : ∀ a ∈ v.val, a ∈ lab (insert v (insert u P)) ∧ a ∈ lab (insert v (insert w P)) := fun a ha =>
    ⟨mem_lab.2 ⟨v, by simp, ha⟩, mem_lab.2 ⟨v, by simp, ha⟩⟩
  -- the common labels outside of `v` are compatible with the labels of `x`
  have hXP : ∀ a ∈ x.val, ∀ p ∈ lab (insert v (insert u P)), p ∈ lab (insert v (insert w P)) → p ∉ v.val → Compat χ a p := fun a ha p hp hp' hpv => by
    obtain ⟨O, hO, haO⟩ := mem_lab.1 hp
    have hOv : O ≠ v := fun h => hpv (h ▸ haO)
    have hOP : O ∈ P := by
      rcases Finset.mem_insert.1 ((Finset.mem_insert.1 hO).resolve_left hOv) with rfl | h
      · exact absurd hp' (huD p haO).2
      · exact h
    refine hcF hCx a (mem_lab.2 ⟨x, hxCx, ha⟩) p (mem_lab.2 ⟨O, hxC (Finset.mem_insert_of_mem hOP), haO⟩) fun h => ?_
    subst h
    exact hxP (hdis hCx hDu hxCx hO ha haO ▸ hOP)
  -- `u` and `w` have different times
  have hlne : lu ≠ lw := fun h => by
    have hcomp : ∀ a ∈ u.val, ∀ b ∈ w.val, Compat χ a b := fun a ha b hb => by
      have hab : a ≠ b := fun h => (huD a ha).2 (h ▸ (hwD b hb).1)
      have h1 := HXT41.levIdx_spec cs hM χ (hlu a ha).1
      have h2 := HXT41.levIdx_spec cs hM χ (hlw b hb).1
      have h3 := (hlu a ha).2; have h4 := (hlw b hb).2
      exact HXT90.compat_of_lev_adj cs hM χ h1.1 (by omega) (by omega) h1.2 h2.2 hab
    obtain ⟨-, ⟨b, hb⟩, -, -⟩ := OrbitApi.mem_atoms_iff.1 (hat hDw (O := w) (by simp))
    refine (hwD b hb).2 ?_
    have hbig : lab (insert v (insert u P)) ∪ w.val ∈ gammaC χ := by
      refine (hG' _).2 ⟨fun a ha => ?_, fun a ha c hc hac => ?_⟩
      · rcases Finset.mem_union.1 ha with h | h
        · exact hpF hDu a h
        · exact (hlw a h).1
      · have one : ∀ a ∈ lab (insert v (insert u P)), ∀ c ∈ w.val, Compat χ a c := fun a ha c hc => by
          by_cases h : a ∈ lab (insert v (insert w P))
          · exact hcF hDw a h c (hwD c hc).1 fun h' => (hwD c hc).2 (h' ▸ ha)
          · exact hcomp a (hsu a ha h) c hc
        rcases Finset.mem_union.1 ha with h | h <;> rcases Finset.mem_union.1 hc with h' | h'
        · exact hcF hDu a h c h' hac
        · exact one a h c h'
        · exact cm _ _ (hpF hDu c h') (hlw a h).1 (one c h' a h)
        · exact hcF hDw a (hwD a h).1 c (hwD c h').1 hac
    rw [(hcl hDu).2 _ hbig Finset.subset_union_left]
    exact Finset.mem_union_right _ hb
  -- `x` is not a neighbour of both
  have hnot : ¬ ((∀ a ∈ x.val, ∀ b ∈ u.val, Compat χ a b) ∧ ∀ a ∈ x.val, ∀ b ∈ w.val, Compat χ a b) := fun ⟨h1, h2⟩ =>
    hbig (four_of_square hn (flag x hx u hvu.right hxu h1) hvu.symm hvw (flag x hx w hvw.right hxw h2).symm huw hvx.symm)
  have hinc : ∀ (u w : AtomOf (B →₀ ℝ)) (D D' : Finset (B →₀ ℝ)), (∀ a ∈ u.val, a ∈ D ∧ a ∉ D') → (∀ a ∈ w.val, a ∈ D' ∧ a ∉ D) → (∀ a ∈ D', a ∉ D → a ∈ w.val) →
      ¬ ((∀ a ∈ x.val, ∀ b ∈ u.val, Compat χ a b) ∧ ∀ a ∈ x.val, ∀ b ∈ w.val, Compat χ a b) →
      (∃ a ∈ x.val, ∃ b ∈ D', b ∉ D ∧ ¬ Compat χ a b) ∨ ∃ a ∈ x.val, (∀ b ∈ D', b ∉ D → Compat χ a b) ∧ ∃ b ∈ D, b ∉ D' ∧ ¬ Compat χ a b := by
    intro u w D D' h1 h2 h3 h4
    by_cases h5 : ∀ a ∈ x.val, ∀ b ∈ w.val, Compat χ a b
    · right
      have h6 : ¬ ∀ a ∈ x.val, ∀ b ∈ u.val, Compat χ a b := fun h => h4 ⟨h, h5⟩
      push Not at h6
      obtain ⟨a, ha, b, hb, hab⟩ := h6
      exact ⟨a, ha, fun c hc hc' => h5 a ha c (h3 c hc hc'), b, (h1 b hb).1, (h1 b hb).2, hab⟩
    · left
      push Not at h5
      obtain ⟨a, ha, b, hb, hab⟩ := h5
      exact ⟨a, ha, b, (h2 b hb).1, (h2 b hb).2, hab⟩
  have hT : ∀ {O : AtomOf (B →₀ ℝ)} {l : ℕ}, (∀ a ∈ O.val, a ∈ aPos cs ∧ levIdx χ a = l) → ∀ a ∈ O.val, time χ a (if lx ≤ l then 0 else 1) = (l : ℤ) + (if lx ≤ l then 0 else 1) * ((χ.order : ℤ) + 2) :=
    fun h a ha => by unfold FANCHAR.time; rw [(h a ha).2]
  have hX : ∀ {D D' : Finset (B →₀ ℝ)}, (∀ a ∈ x.val, a ∉ D) → (∀ a ∈ x.val, a ∉ D') → ∀ a ∈ x.val, a ∈ aPos cs ∧ time χ a 0 = lx ∧ a ∉ D ∧ a ∉ D' := fun h1 h2 a ha =>
    ⟨(hlx a ha).1, by unfold FANCHAR.time; rw [(hlx a ha).2, zero_mul, add_zero], h1 a ha, h2 a ha⟩
  have hltgt : (lu : ℤ) + (if lx ≤ lu then 0 else 1) * ((χ.order : ℤ) + 2) < (lw : ℤ) + (if lx ≤ lw then 0 else 1) * ((χ.order : ℤ) + 2) ∨
      (lw : ℤ) + (if lx ≤ lw then 0 else 1) * ((χ.order : ℤ) + 2) < (lu : ℤ) + (if lx ≤ lu then 0 else 1) * ((χ.order : ℤ) + 2) := by
    split_ifs <;> omega
  rcases hltgt with h | h
  · left
    have := middle cs χ hM (hcl hDu) (hcl hDw) (V0 := v.val) (X0 := x.val) (hX (hxD hDu hxDu) (hxD hDw hxDw)) (fun a ha hn => hT hlu a (hsu a ha hn)) (fun a ha hn => hT hlw a (hsw a ha hn))
      (fun a ha => ⟨(hvD a ha).1, (hvD a ha).2, hT hlv a ha⟩) (by split_ifs <;> omega) h (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega) hXP
      (hinc u w _ _ huD hwD hsw hnot)
    exact ⟨Int.cast_lt.2 (sub_lt_sub_right this.1 _), Int.cast_lt.2 (sub_lt_sub_right this.2 _)⟩
  · right
    have := middle cs χ hM (hcl hDw) (hcl hDu) (V0 := v.val) (X0 := x.val) (hX (hxD hDw hxDw) (hxD hDu hxDu)) (fun a ha hn => hT hlw a (hsw a ha hn)) (fun a ha hn => hT hlu a (hsu a ha hn))
      (fun a ha => ⟨(hvD a ha).2, (hvD a ha).1, hT hlv a ha⟩) (by split_ifs <;> omega) h (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
      (fun a ha p hp hp' hpv => hXP a ha p hp' hp hpv) (hinc w u _ _ hwD huD hsu fun h' => hnot ⟨h'.2, h'.1⟩)
    exact ⟨Int.cast_lt.2 (sub_lt_sub_right this.1 _), Int.cast_lt.2 (sub_lt_sub_right this.2 _)⟩

end Real

section Sectors

variable {V : Type*} [DecidableEq V] {CL : Set (Finset V)} {s : ℕ} {φ : V → ℝ} {Q : ℝ} {f : Finset V}

/-- a straight sector of the phase is a window -/
theorem sector_window (hQ : 0 < Q) {c w : ℝ} (h0 : 0 ≤ w) (hw : w ≤ Q) : IsWindow CL s φ Q f {z | z.2 < c} {z | z.2 < c + w} := by
  refine ⟨fun x y p _ _ h => ?_, fun x y p _ _ h => ?_, fun z h => ?_, fun x p h => ?_⟩
  · have := Df_nonneg (φ := φ) hQ x y; simp only [Set.mem_ofPred_eq] at h ⊢; linarith
  · have := Df_nonneg (φ := φ) hQ x y; simp only [Set.mem_ofPred_eq] at h ⊢; linarith
  · simp only [Set.mem_ofPred_eq] at h ⊢; linarith
  · simp only [Set.mem_ofPred_eq] at h ⊢; linarith

/-- the labels of a straight sector -/
theorem wset_sector (c w : ℝ) : WSet φ Q {z : V × ℝ | z.2 < c} {z | z.2 < c + w} = {v | ∃ p, IsLift φ Q v p ∧ c ≤ p ∧ p < c + w} := by
  ext v
  constructor
  · rintro ⟨p, h1, h2, h3⟩; exact ⟨p, h1, not_lt.1 h3, h2⟩
  · rintro ⟨p, h1, h2, h3⟩; exact ⟨p, h1, h3, not_lt.2 h2⟩

end Sectors

section RealRows

open F18

attribute [local instance] CLSTAB.ordV F16.AtomOf.linearOrder F16.CPFVtx.linearOrder XiVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-- the time of the labels is constant on the orbits, so it is a phase of the row -/
theorem time_exists (Q : CoxFactor) {j : ℕ} (hreal : (Q.chi.order + 2) ∣ 2 * j) : ∃ φ : AtomOf (Q.B →₀ ℝ) → ℝ, ∀ O ∈ verts (Lam Q.cs Q.chi j), ∀ a ∈ O.val, φ O = levIdx Q.chi a := by
  classical
  have hG : IsComplex (gammaC Q.chi) := F16.CpfApi.gammaC_isComplex Q.cs Q.chi
  refine ⟨fun O => if h : O.val.Nonempty then (levIdx Q.chi h.choose : ℝ) else 0, fun O hO a ha => ?_⟩
  have hO' := (mem_vert hG).1 hO
  have hn : O.val.Nonempty := ⟨a, ha⟩
  have hsub := ((F16.CpfApi.mem_gammaC_iff Q.chi _).1 (OrbitApi.mem_atoms_iff.1 hO').1).1
  have h1 := atom_ind hG hO' (fun b => levIdx Q.chi b = levIdx Q.chi a) (fun b hb h => by
    have hb1 := HXT41.levIdx_spec Q.cs Q.irr Q.chi (hsub hb)
    obtain ⟨k, hk⟩ := hreal
    rw [lev_iter Q.cs Q.chi Q.irr j (hsub hb), hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; exact h) ha rfl _ hn.choose_spec
  dsimp only
  rw [dite_eq_left hn, h1]

/-- For every finite irreducible `W` and every regular row `(u, j)` with `h + 2` a divisor of `2 j` (so the eigenvalue
`exp(2πij/(h+2))` is `1` or `-1`), with the time of the labels of an orbit as the phase `φ` modulo `h + 2`: for each face `f` of the label complex (the empty face included) each window of the
polygon order of the link of `f` that holds a cluster is pure of full dimension. Each facet of the label complex has `s` labels, `2 s` the real dimension of the fixed space of the row. -/
theorem real_windows (Q : CoxFactor) (j : ℕ) (u : Q.G) (h : RegularRow Q j u) (hreal : (Q.chi.order + 2) ∣ 2 * j) (φ : AtomOf (Q.B →₀ ℝ) → ℝ)
    (hφ : ∀ O ∈ verts (Lam Q.cs Q.chi j), ∀ a ∈ O.val, φ O = levIdx Q.chi a) :
    ∃ s, 2 * s = Module.finrank ℝ (ROTCM.rowFix Q.chi {(j, u)}) ∧ (∀ C ∈ facets (Lam Q.cs Q.chi j), C.card = s) ∧ ∀ (f : Finset (AtomOf (Q.B →₀ ℝ))) (J1 J2 : Set (AtomOf (Q.B →₀ ℝ) × ℝ)),
      IsWindow (facets (Lam Q.cs Q.chi j) : Set (Finset (AtomOf (Q.B →₀ ℝ)))) s φ ((Q.chi.order : ℝ) + 2) f J1 J2 →
        (∃ C ∈ facets (Lam Q.cs Q.chi j), f ⊆ C ∧ ∀ v ∈ C, v ∉ f → v ∈ WSet φ ((Q.chi.order : ℝ) + 2) J1 J2) →
        PureOn (facets (Lam Q.cs Q.chi j) : Set (Finset (AtomOf (Q.B →₀ ℝ)))) f (WSet φ ((Q.chi.order : ℝ) + 2) J1 J2) := by
  obtain ⟨n, hn⟩ := closed_regular Q j u h
  refine ⟨n, ?_, hn.card, fun f J1 J2 hw hC => windows_pure (by positivity) hn (Finset.finite_toSet _) (fun P _ hP hbig => ?_) hw hC⟩
  · obtain ⟨C, hC, -⟩ := HXT6.exists_facet_superset (OrbitApi.orbitC_isComplex (gammaC Q.chi) (Rphi Q.chi)^[j] (F16.CpfApi.gammaC_isComplex Q.cs Q.chi)).1
    rw [← hn.card C hC]; exact (lam_full Q j u h hC).2
  · exact real_turned Q.cs Q.chi Q.irr hreal (fun F hF => (lam_full Q j u h hF).1) hn hφ hP hbig

/-- The straight sectors: in a regular row at a real eigenvalue the labels of the link of a face `f` with a time in `[c, c + w)`, `0 ≤ w ≤ h + 2`, give a pure complex, if they hold a cluster of this
link. -/
theorem real_sectors (Q : CoxFactor) (j : ℕ) (u : Q.G) (h : RegularRow Q j u) (hreal : (Q.chi.order + 2) ∣ 2 * j) (φ : AtomOf (Q.B →₀ ℝ) → ℝ)
    (hφ : ∀ O ∈ verts (Lam Q.cs Q.chi j), ∀ a ∈ O.val, φ O = levIdx Q.chi a) (f : Finset (AtomOf (Q.B →₀ ℝ))) (c w : ℝ) (hw0 : 0 ≤ w) (hw : w ≤ (Q.chi.order : ℝ) + 2)
    (hC : ∃ C ∈ facets (Lam Q.cs Q.chi j), f ⊆ C ∧ ∀ v ∈ C, v ∉ f → ∃ p, IsLift φ ((Q.chi.order : ℝ) + 2) v p ∧ c ≤ p ∧ p < c + w) :
    PureOn (facets (Lam Q.cs Q.chi j) : Set (Finset (AtomOf (Q.B →₀ ℝ)))) f {v | ∃ p, IsLift φ ((Q.chi.order : ℝ) + 2) v p ∧ c ≤ p ∧ p < c + w} := by
  obtain ⟨n, -, -, hn⟩ := real_windows Q j u h hreal φ hφ
  have e := wset_sector (V := AtomOf (Q.B →₀ ℝ)) (φ := φ) (Q := (Q.chi.order : ℝ) + 2) c w
  rw [← e]
  refine hn f _ _ (sector_window (by positivity) hw0 hw) ?_
  rw [e]; exact hC

/-- the hypotheses of `real_windows` hold for every finite irreducible `W` (the row `u = 1`, `j = 0`). -/
theorem example_real (Q : CoxFactor) : ∃ φ : AtomOf (Q.B →₀ ℝ) → ℝ, RegularRow Q 0 1 ∧ (Q.chi.order + 2) ∣ 2 * 0 ∧ ∀ O ∈ verts (Lam Q.cs Q.chi 0), ∀ a ∈ O.val, φ O = levIdx Q.chi a := by
  obtain ⟨φ, hφ⟩ := time_exists Q (j := 0) (by simp)
  exact ⟨φ, regular_one Q, by simp, hφ⟩

end RealRows

end L85PURE

namespace L85PURE

/-! Part 5: the order of time from any cut, with any order of equal times, has the exchange rule (rows at a real eigenvalue) -/

section Cut

variable {V : Type*} [DecidableEq V] {CL : Set (Finset V)} {s : ℕ} {φ : V → ℝ} {Q : ℝ}

/-- An order that follows the phase from a cut `c` on grows each link polygon as a path, if the big link polygons are turned once, strictly. -/
theorem cut_pure (hQ : 0 < Q) (hM : Closed CL s) (hfin : CL.Finite) (hT : ∀ P : Finset V, P.card + 2 = s → ¬ (LV CL P).encard ≤ 4 → TurnedOnce CL φ Q P) (c : ℝ) {r : V → ℕ}
    (hr : ∀ x y, (∃ C ∈ CL, x ∈ C) → (∃ C ∈ CL, y ∈ C) → ∀ p q, IsLift φ Q x p → c ≤ p → p < c + Q → IsLift φ Q y q → c ≤ q → q < c + Q → p < q → r x < r y) :
    ∀ P : Finset V, P.card + 2 = s → PureAt CL r P := by
  classical
  intro P hP
  by_cases h4 : (LV CL P).encard ≤ 4
  · exact pure_small hM hP h4
  have hw : IsWindow CL s φ Q P {z | z.2 < c} {z | z.2 < c + Q} := by
    refine ⟨fun x y p _ _ h => ?_, fun x y p _ _ h => ?_, fun z h => ?_, fun x p h => ?_⟩
    · have := Df_nonneg (φ := φ) hQ x y; simp only [Set.mem_ofPred_eq] at h ⊢; linarith
    · have := Df_nonneg (φ := φ) hQ x y; simp only [Set.mem_ofPred_eq] at h ⊢; linarith
    · simp only [Set.mem_ofPred_eq] at h ⊢; linarith
    · simp only [Set.mem_ofPred_eq] at h ⊢; linarith
  have fst : ∀ x q, Fst φ Q {z : V × ℝ | z.2 < c} x q → c ≤ q ∧ q < c + Q := fun x q h => by
    have h1 := h.2.1; have h2 := h.2.2
    simp only [Set.mem_ofPred_eq, not_lt] at h1 h2
    exact ⟨h1, by linarith⟩
  have hL : ∀ x ∈ LV CL P, ∃ C ∈ CL, x ∈ C := fun x hx => by
    obtain ⟨-, C, hC, h⟩ := hx; exact ⟨C, hC, h (Finset.mem_insert_self _ _)⟩
  have hf : (LV CL P).Finite := (hfin.biUnion fun C _ => C.finite_toSet).subset fun x hx => by
    obtain ⟨C, hC, h⟩ := hL x hx; exact Set.mem_biUnion hC h
  refine pure_of_nb hM hP (nb_turned hQ hf hP subset_rfl h4 (hT P hP h4) hw (fun x _ => ?_) fun x hx y hy a b ha hb hab _ => ?_)
  · obtain ⟨q, h1, h2, h3⟩ := exists_lift_ge hQ (self_lift (φ := φ) (Q := Q) x) c
    exact ⟨q, h1, by simpa using h2, by simp only [Set.mem_ofPred_eq]; linarith⟩
  · exact hr x y (hL x hx) (hL y hy) a b ha.1 (fst x a ha).1 (fst x a ha).2 hb.1 (fst y b hb).1 (fst y b hb).2 hab

end Cut

section Sub

variable {V : Type*} [DecidableEq V] {CL : Set (Finset V)} {s : ℕ} {L : V → Prop} [DecidablePred L]

/-- the clusters as sets of labels (elements of the subtype `L`) -/
def subCL (CL : Set (Finset V)) (L : V → Prop) : Set (Finset {v // L v}) := {C | C.map (Function.Embedding.subtype L) ∈ CL}

theorem map_sub {C : Finset V} (h : ∀ v ∈ C, L v) : ∃ C' : Finset {v // L v}, C'.map (Function.Embedding.subtype L) = C :=
  ⟨C.subtype L, Finset.subtype_map_of_mem h⟩

theorem closed_sub (hM : Closed CL s) (hL : ∀ C ∈ CL, ∀ v ∈ C, L v) : Closed (subCL CL L) s := by
  have key : ∀ (C : Finset {v // L v}) (x y : {v // L v}), (insert y (C.erase x)).map (Function.Embedding.subtype L) = insert y.1 ((C.map (Function.Embedding.subtype L)).erase x.1) := fun C x y => by
    rw [Finset.map_insert, Finset.map_erase]; rfl
  have mm : ∀ (C : Finset {v // L v}) (x : {v // L v}), x.1 ∈ C.map (Function.Embedding.subtype L) ↔ x ∈ C := fun C x => Finset.mem_map' (Function.Embedding.subtype L)
  refine ⟨fun C hC => ?_, fun C hC x hx => ?_, fun C hC x hx y y' hy hy' h h' => ?_, fun f C hC C' hC' hf hf' => ?_⟩
  · rw [← Finset.card_map (Function.Embedding.subtype L)]; exact hM.card _ hC
  · obtain ⟨y, hy, h⟩ := hM.flip _ hC x.1 ((mm C x).2 hx)
    exact ⟨⟨y, hL _ h y (Finset.mem_insert_self _ _)⟩, fun h' => hy ((mm C ⟨y, _⟩).2 h'), by change _ ∈ CL; rw [key]; exact h⟩
  · refine Subtype.ext (hM.thin _ hC x.1 ((mm C x).2 hx) y.1 y'.1 (fun h1 => hy ((mm C y).1 h1)) (fun h1 => hy' ((mm C y').1 h1)) ?_ ?_)
    · rw [← key]; exact h
    · rw [← key]; exact h'
  · have lift : ∀ E, Relation.ReflTransGen (FlipAt CL (f.map (Function.Embedding.subtype L))) (C.map (Function.Embedding.subtype L)) E →
        ∃ E', E'.map (Function.Embedding.subtype L) = E ∧ Relation.ReflTransGen (FlipAt (subCL CL L) f) C E' := by
      intro E hE
      induction hE with
      | refl => exact ⟨C, rfl, .refl⟩
      | tail _ h ih =>
        obtain ⟨E', rfl, h1⟩ := ih
        obtain ⟨h2, h3, h4, x, hx, hxf, y, hy, rfl⟩ := h
        obtain ⟨x', hx', rfl⟩ := Finset.mem_map.1 hx
        have hyL := hL _ h3 y (Finset.mem_insert_self _ _)
        refine ⟨insert ⟨y, hyL⟩ (E'.erase x'), key E' x' ⟨y, hyL⟩, h1.tail ⟨h2, ?_, Finset.map_subset_map.1 h4, x', hx', fun h => hxf (Finset.mem_map_of_mem _ h), ⟨y, hyL⟩, fun h => hy ((mm E' ⟨y, hyL⟩).2 h), rfl⟩⟩
        change _ ∈ CL; rw [key]; exact h3
    obtain ⟨E', h1, h2⟩ := lift _ (hM.conn _ _ hC _ hC' (Finset.map_subset_map.2 hf) (Finset.map_subset_map.2 hf'))
    rwa [Finset.map_injective _ h1] at h2

theorem pure_sub (hL : ∀ C ∈ CL, ∀ v ∈ C, L v) {r : V → ℕ} {P : Finset {v // L v}} (h : PureAt CL r (P.map (Function.Embedding.subtype L))) : PureAt (subCL CL L) (fun v => r v.1) P := by
  have mm : ∀ (C : Finset {v // L v}) (x : {v // L v}), x.1 ∈ C.map (Function.Embedding.subtype L) ↔ x ∈ C := fun C x => Finset.mem_map' (Function.Embedding.subtype L)
  have bb : ∀ (m : ℕ) (C : Finset {v // L v}), Below (fun v : {v // L v} => r v.1) m P C ↔ Below r m (P.map (Function.Embedding.subtype L)) (C.map (Function.Embedding.subtype L)) := fun m C => by
    constructor
    · intro h v hv hvP
      obtain ⟨v', hv', rfl⟩ := Finset.mem_map.1 hv
      exact h v' hv' fun h' => hvP (Finset.mem_map_of_mem _ h')
    · intro h v hv hvP
      exact h v.1 ((mm C v).2 hv) fun h' => hvP ((mm P v).1 h')
  intro m ⟨C, hC, hPC, hCm⟩ g hPg ⟨G, hG, hgG⟩ hgm
  obtain ⟨E, hE, h1, h2⟩ := h m ⟨_, hC, Finset.map_subset_map.2 hPC, (bb m C).1 hCm⟩ _ (Finset.map_subset_map.2 hPg) ⟨_, hG, Finset.map_subset_map.2 hgG⟩ ((bb m g).1 hgm)
  obtain ⟨E', rfl⟩ := map_sub (hL E hE)
  exact ⟨E', hE, Finset.map_subset_map.1 h1, (bb m E').2 h2⟩

end Sub

section RealRows

open F1 F16 F18 F74 LAMPOLY
open HXT41 (levIdx)

attribute [local instance] CLSTAB.ordV F16.AtomOf.linearOrder F16.CPFVtx.linearOrder XiVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-- `Lam(j)` is a flag complex: orbits that lie pairwise in common faces form a face -/
theorem lam_flag (Q : CoxFactor) (j : ℕ) {σ : Finset (AtomOf (Q.B →₀ ℝ))} (h : ∀ O ∈ σ, ∀ O' ∈ σ, ({O, O'} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j) : σ ∈ Lam Q.cs Q.chi j := by
  classical
  have hG' := F16.CpfApi.mem_gammaC_iff Q.chi
  refine mem_orb.2 ⟨fun O hO => (mem_orb.1 (h O hO O hO)).1 O (by simp), (hG' _).2 ⟨fun a ha => ?_, fun a ha b hb hab => ?_⟩⟩
  · obtain ⟨O, hO, haO⟩ := Finset.mem_biUnion.1 ha
    exact ((hG' _).1 (mem_orb.1 (h O hO O hO)).2).1 (Finset.mem_biUnion.2 ⟨O, by simp, haO⟩)
  · obtain ⟨O, hO, haO⟩ := Finset.mem_biUnion.1 ha
    obtain ⟨O', hO', hbO⟩ := Finset.mem_biUnion.1 hb
    exact ((hG' _).1 (mem_orb.1 (h O hO O' hO')).2).2 a (Finset.mem_biUnion.2 ⟨O, by simp, haO⟩) b (Finset.mem_biUnion.2 ⟨O', by simp, hbO⟩) hab

/-- Let `W` be a finite irreducible Coxeter group and `(u, j)` a regular row with `h + 2` a divisor of `2 j`.
Let `τ` be the time of a label (an orbit of `R^j`; all labels of an orbit have one time in `0, ..., h + 1`). Read the times from any cut `c` on, and break the ties in any way: each one-to-one order
`rk` of the labels that follows the time from `c` on has the exchange rule on the label complex `Lam(j)`. -/
theorem real_exchange (Q : CoxFactor) (j : ℕ) (u : Q.G) (h : RegularRow Q j u) (hreal : (Q.chi.order + 2) ∣ 2 * j) (τ : {O // O ∈ verts (Lam Q.cs Q.chi j)} → ℕ)
    (hτ : ∀ O, ∀ a ∈ O.1.val, τ O = levIdx Q.chi a) (c : ℕ) (hc : c ≤ Q.chi.order + 2) (rk : {O // O ∈ verts (Lam Q.cs Q.chi j)} → ℕ) (hinj : ∀ a b, rk a = rk b → a = b)
    (hrk : ∀ x y, (τ x + (Q.chi.order + 2) - c) % (Q.chi.order + 2) < (τ y + (Q.chi.order + 2) - c) % (Q.chi.order + 2) → rk x < rk y) :
    SlantClass.Exchange (fun x y => x ≠ y ∧ ({x.1, y.1} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j) rk := by
  classical
  obtain ⟨n, hn⟩ := closed_regular Q j u h
  have hΛ : IsComplex (Lam Q.cs Q.chi j) := OrbitApi.orbitC_isComplex (gammaC Q.chi) (Rphi Q.chi)^[j] (F16.CpfApi.gammaC_isComplex Q.cs Q.chi)
  have hG : IsComplex (gammaC Q.chi) := F16.CpfApi.gammaC_isComplex Q.cs Q.chi
  have hv : ∀ O, O ∈ verts (Lam Q.cs Q.chi j) ↔ ({O} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j := fun O => by
    unfold F16.verts
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_biUnion.2 ⟨_, h, by simp⟩, h⟩⟩
  have fL : ∀ {F}, F ∈ facets (Lam Q.cs Q.chi j) → F ∈ Lam Q.cs Q.chi j := fun hF => (Finset.mem_filter.1 hF).1
  have hL : ∀ C ∈ (facets (Lam Q.cs Q.chi j) : Set (Finset (AtomOf (Q.B →₀ ℝ)))), ∀ v ∈ C, v ∈ verts (Lam Q.cs Q.chi j) := fun C hC v hvC =>
    (hv v).2 (hΛ.2 C (fL hC) _ (Finset.singleton_subset_iff.2 hvC))
  have hMs := closed_sub hn hL
  -- the phase of the labels
  let φ : AtomOf (Q.B →₀ ℝ) → ℝ := fun O => if h : O ∈ verts (Lam Q.cs Q.chi j) then (τ ⟨O, h⟩ : ℝ) else 0
  have hφ : ∀ O (h : O ∈ verts (Lam Q.cs Q.chi j)), φ O = (τ ⟨O, h⟩ : ℝ) := fun O h => dite_eq_left h
  have hφ' : ∀ O ∈ verts (Lam Q.cs Q.chi j), ∀ a ∈ O.val, φ O = levIdx Q.chi a := fun O h a ha => by rw [hφ O h, hτ ⟨O, h⟩ a ha]
  let r : AtomOf (Q.B →₀ ℝ) → ℕ := fun O => if h : O ∈ verts (Lam Q.cs Q.chi j) then rk ⟨O, h⟩ else 0
  have hr' : ∀ O (h : O ∈ verts (Lam Q.cs Q.chi j)), r O = rk ⟨O, h⟩ := fun O h => dite_eq_left h
  have hτb : ∀ O, τ O ≤ Q.chi.order + 1 := fun O => by
    obtain ⟨h1, ⟨a, ha⟩, -, -⟩ := OrbitApi.mem_atoms_iff.1 ((mem_vert hG).1 O.2)
    rw [hτ O a ha]
    exact (HXT41.levIdx_spec Q.cs Q.irr Q.chi (((F16.CpfApi.mem_gammaC_iff Q.chi _).1 h1).1 ha)).1
  have hpos : ∀ O : {O // O ∈ verts (Lam Q.cs Q.chi j)}, ∀ p : ℝ, IsLift φ ((Q.chi.order : ℝ) + 2) O.1 p → (c : ℝ) ≤ p → p < c + ((Q.chi.order : ℝ) + 2) →
      p = c + (((τ O + (Q.chi.order + 2) - c) % (Q.chi.order + 2) : ℕ) : ℝ) := fun O p hp h1 h2 => by
    obtain ⟨k, hk⟩ := hp
    rw [hφ O.1 O.2] at hk
    have hk' : p = ((τ O + k * (Q.chi.order + 2) : ℤ) : ℝ) := by rw [hk]; push_cast; ring
    have h3 : (c : ℤ) ≤ τ O + k * (Q.chi.order + 2) := by rw [hk'] at h1; exact_mod_cast h1
    have h4 : (τ O : ℤ) + k * (Q.chi.order + 2) < c + (Q.chi.order + 2) := by
      rw [hk'] at h2
      have : (((τ O : ℤ) + k * (Q.chi.order + 2) : ℤ) : ℝ) < ((c + (Q.chi.order + 2) : ℤ) : ℝ) := by push_cast at h2 ⊢; linarith
      exact_mod_cast this
    have h5 : (((τ O + (Q.chi.order + 2) - c) % (Q.chi.order + 2) : ℕ) : ℤ) = τ O + k * (Q.chi.order + 2) - c := by
      push_cast [show c ≤ τ O + (Q.chi.order + 2) by omega]
      rw [show (τ O : ℤ) + (Q.chi.order + 2) - c = (τ O + k * (Q.chi.order + 2) - c) + (Q.chi.order + 2) * (1 - k) by ring, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by linarith) (by linarith)
    have h6 : (τ O : ℤ) + k * (Q.chi.order + 2) = c + (((τ O + (Q.chi.order + 2) - c) % (Q.chi.order + 2) : ℕ) : ℤ) := by rw [h5]; ring
    rw [hk', h6, Int.cast_add, Int.cast_natCast, Int.cast_natCast]
  have h2 : ∀ P : Finset (AtomOf (Q.B →₀ ℝ)), P.card + 2 = n → PureAt (facets (Lam Q.cs Q.chi j) : Set (Finset (AtomOf (Q.B →₀ ℝ)))) r P := by
    refine cut_pure (φ := φ) (Q := (Q.chi.order : ℝ) + 2) (by positivity) hn (Finset.finite_toSet _)
      (fun P hP hbig => real_turned Q.cs Q.chi Q.irr hreal (fun F hF => (lam_full Q j u h hF).1) hn hφ' hP hbig) (c : ℝ) ?_
    rintro x y ⟨C, hC, hxC⟩ ⟨C', hC', hyC⟩ p q hp hp1 hp2 hq hq1 hq2 hpq
    have hx := hL C hC x hxC; have hy := hL C' hC' y hyC
    rw [hr' x hx, hr' y hy]
    refine hrk ⟨x, hx⟩ ⟨y, hy⟩ ?_
    have e1 := hpos ⟨x, hx⟩ p hp hp1 hp2; have e2 := hpos ⟨y, hy⟩ q hq hq1 hq2
    rw [e1, e2] at hpq
    exact_mod_cast (add_lt_add_iff_left _).1 hpq
  have hrr : (fun v : {O // O ∈ verts (Lam Q.cs Q.chi j)} => r v.1) = rk := funext fun v => hr' v.1 v.2
  have hF : SlantLocal.FlagClosed (subCL (facets (Lam Q.cs Q.chi j) : Set (Finset (AtomOf (Q.B →₀ ℝ)))) fun O => O ∈ verts (Lam Q.cs Q.chi j)) n
      (fun x y => x ≠ y ∧ ({x.1, y.1} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j) := by
    refine ⟨hMs, fun a b => ⟨fun ⟨hab, h1⟩ => ⟨hab, ?_⟩, fun ⟨hab, C, hC, ha, hb⟩ => ⟨hab, ?_⟩⟩, fun σ hσ => ?_⟩
    · obtain ⟨F, hF, hsub⟩ := HXT6.exists_facet_superset h1
      obtain ⟨C, rfl⟩ := map_sub (hL F hF)
      exact ⟨C, hF, by simpa using hsub (Finset.mem_insert_self a.1 _), by simpa using hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b.1))⟩
    · refine hΛ.2 _ (fL hC) _ ?_
      intro v hvv
      rcases Finset.mem_insert.1 hvv with rfl | hvv
      · exact Finset.mem_map_of_mem _ ha
      · rw [Finset.mem_singleton.1 hvv]; exact Finset.mem_map_of_mem _ hb
    · have : σ.map (Function.Embedding.subtype fun O => O ∈ verts (Lam Q.cs Q.chi j)) ∈ Lam Q.cs Q.chi j := by
        refine lam_flag Q j fun O hO O' hO' => ?_
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hO
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hO'
        by_cases hxy : x = y
        · subst hxy; simpa using (hv x.1).1 x.2
        · exact (hσ x hx y hy hxy).2
      obtain ⟨F, hF, hsub⟩ := HXT6.exists_facet_superset this
      obtain ⟨C, rfl⟩ := map_sub (hL F hF)
      exact ⟨C, hF, Finset.map_subset_map.1 hsub⟩
  exact SlantLocal.local_exchange hF hinj fun P hP => hrr ▸ pure_sub hL (h2 _ (by rw [Finset.card_map]; exact hP))

/-- the labels of `Lam(j)`, their compatibility, and the number of labels in a facet, for the statements on slant systems -/
theorem lam_max (Q : CoxFactor) (j : ℕ) (u : Q.G) (h : RegularRow Q j u) : ∃ n, (∀ C ∈ facets (Lam Q.cs Q.chi j), C.card = n) ∧ ∀ σ : Finset {O // O ∈ verts (Lam Q.cs Q.chi j)},
    SlantClass.Clique (fun x y => x ≠ y ∧ ({x.1, y.1} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j) σ →
    SlantClass.lkF (fun x y => x ≠ y ∧ ({x.1, y.1} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j) σ = ∅ → σ.map (Function.Embedding.subtype _) ∈ facets (Lam Q.cs Q.chi j) := by
  classical
  obtain ⟨n, hn⟩ := closed_regular Q j u h
  refine ⟨n, hn.card, fun σ hσ hl => ?_⟩
  have hΛ : IsComplex (Lam Q.cs Q.chi j) := OrbitApi.orbitC_isComplex (gammaC Q.chi) (Rphi Q.chi)^[j] (F16.CpfApi.gammaC_isComplex Q.cs Q.chi)
  have hv : ∀ O, O ∈ verts (Lam Q.cs Q.chi j) ↔ ({O} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j := fun O => by
    unfold F16.verts
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_biUnion.2 ⟨_, h, by simp⟩, h⟩⟩
  have h1 : σ.map (Function.Embedding.subtype fun O => O ∈ verts (Lam Q.cs Q.chi j)) ∈ Lam Q.cs Q.chi j := by
    refine lam_flag Q j fun O hO O' hO' => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hO
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hO'
    by_cases hxy : x = y
    · subst hxy; simpa using (hv x.1).1 x.2
    · exact (hσ x hx y hy hxy).2
  obtain ⟨F, hF, hsub⟩ := HXT6.exists_facet_superset h1
  have hFL := (Finset.mem_filter.1 hF).1
  suffices F ⊆ σ.map (Function.Embedding.subtype _) by rw [Finset.Subset.antisymm hsub this]; exact hF
  intro O hO
  have hOv := (hv O).2 (hΛ.2 F hFL _ (Finset.singleton_subset_iff.2 hO))
  by_contra hno
  have hOσ : (⟨O, hOv⟩ : {O // O ∈ verts (Lam Q.cs Q.chi j)}) ∉ σ := fun h' => hno (Finset.mem_map_of_mem _ h')
  have : (⟨O, hOv⟩ : {O // O ∈ verts (Lam Q.cs Q.chi j)}) ∈ (∅ : Set {O // O ∈ verts (Lam Q.cs Q.chi j)}) := by
    rw [← hl]
    refine ⟨hOσ, fun y hy => ⟨fun e => hOσ (e ▸ hy), hΛ.2 F hFL _ ?_⟩⟩
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hO
    · rw [Finset.mem_singleton.1 hz]; exact hsub (Finset.mem_map_of_mem _ hy)
  exact this

/-- the base of the link of each face completes this face to one
facet of `Lam(j)`, and holds no other label. -/
theorem base_one_cluster (Q : CoxFactor) (j : ℕ) (u : Q.G) (h : RegularRow Q j u) (rk : {O // O ∈ verts (Lam Q.cs Q.chi j)} → ℕ) (hinj : ∀ a b, rk a = rk b → a = b)
    (hex : SlantClass.Exchange (fun x y => x ≠ y ∧ ({x.1, y.1} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j) rk) (σ : Finset {O // O ∈ verts (Lam Q.cs Q.chi j)})
    (hσ : SlantClass.Clique (fun x y => x ≠ y ∧ ({x.1, y.1} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j) σ) :
    ∃ D : Finset {O // O ∈ verts (Lam Q.cs Q.chi j)}, Disjoint σ D ∧ (∀ x, x ∈ SlantClass.flagBase (fun x y => x ≠ y ∧ ({x.1, y.1} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j) rk σ ↔ x ∈ D) ∧
      (σ ∪ D).map (Function.Embedding.subtype _) ∈ facets (Lam Q.cs Q.chi j) := by
  classical
  obtain ⟨n, -, hmax⟩ := lam_max Q j u h
  have hs : ∀ x y : {O // O ∈ verts (Lam Q.cs Q.chi j)}, (x ≠ y ∧ ({x.1, y.1} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j) → (y ≠ x ∧ ({y.1, x.1} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j) :=
    fun x y ⟨h1, h2⟩ => ⟨h1.symm, by rwa [Finset.pair_comm]⟩
  obtain ⟨D, h1, h2, h3⟩ := SlantClass.base_completes hs hex _ σ hσ rfl
  refine ⟨D, Finset.disjoint_left.2 fun a ha hD => (h1 a hD).1.1 ha, fun x => ⟨fun hx => ?_, h1 x⟩, hmax _ h2 h3⟩
  by_contra hxD
  have : x ∈ (∅ : Set {O // O ∈ verts (Lam Q.cs Q.chi j)}) := by
    rw [← h3]
    refine ⟨fun h => (Finset.mem_union.1 h).elim hx.1.1 hxD, fun y hy => ?_⟩
    rcases Finset.mem_union.1 hy with hy | hy
    · exact hx.1.2 y hy
    · rcases lt_trichotomy (rk y) (rk x) with h | h | h
      · exact hx.2 y (h1 y hy).1 h
      · exact absurd (hinj _ _ h.symm ▸ hy) hxD
      · exact hs _ _ ((h1 y hy).2 x hx.1 h)
  exact this

/-- The label complex of a regular row at a real eigenvalue is vertex decomposable, and the labels can be taken away in the order of time from any cut. -/
theorem real_vd (Q : CoxFactor) (j : ℕ) (u : Q.G) (h : RegularRow Q j u) (hreal : (Q.chi.order + 2) ∣ 2 * j) :
    ∃ n, (∀ C ∈ facets (Lam Q.cs Q.chi j), C.card = n) ∧ SlantClass.VD n {s : Finset {O // O ∈ verts (Lam Q.cs Q.chi j)} | SlantClass.Clique (fun x y => x ≠ y ∧ ({x.1, y.1} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j) s} := by
  classical
  obtain ⟨n, hn, hmax⟩ := lam_max Q j u h
  have hG : IsComplex (gammaC Q.chi) := F16.CpfApi.gammaC_isComplex Q.cs Q.chi
  -- the time of an orbit
  have hτ : ∀ O : {O // O ∈ verts (Lam Q.cs Q.chi j)}, ∃ t : ℕ, t ≤ Q.chi.order + 1 ∧ ∀ a ∈ O.1.val, t = levIdx Q.chi a := fun O => by
    have hO' := (mem_vert hG).1 O.2
    obtain ⟨h1, ⟨a, ha⟩, -, -⟩ := OrbitApi.mem_atoms_iff.1 hO'
    have hsub := ((F16.CpfApi.mem_gammaC_iff Q.chi _).1 h1).1
    refine ⟨levIdx Q.chi a, (HXT41.levIdx_spec Q.cs Q.irr Q.chi (hsub ha)).1, fun b hb => ?_⟩
    refine (atom_ind hG hO' (fun b => levIdx Q.chi b = levIdx Q.chi a) (fun b hb h => ?_) ha rfl b hb).symm
    have hb1 := HXT41.levIdx_spec Q.cs Q.irr Q.chi (hsub hb)
    obtain ⟨k, hk⟩ := hreal
    rw [lev_iter Q.cs Q.chi Q.irr j (hsub hb), hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; exact h
  choose τ hτb hτ using hτ
  let e := (Fintype.equivFin {O // O ∈ verts (Lam Q.cs Q.chi j)})
  let N := Fintype.card {O // O ∈ verts (Lam Q.cs Q.chi j)}
  let rk : {O // O ∈ verts (Lam Q.cs Q.chi j)} → ℕ := fun O => τ O * N + (e O).val
  have hlt : ∀ x y, τ x < τ y → rk x < rk y := fun x y hxy => by
    have h1 : (τ x + 1) * N ≤ τ y * N := Nat.mul_le_mul_right _ hxy
    have h2 := (e x).isLt
    have h3 : (τ x + 1) * N = τ x * N + N := by ring
    show τ x * N + (e x).val < τ y * N + (e y).val
    omega
  have hinj : ∀ a b, rk a = rk b → a = b := fun a b hab => by
    rcases lt_trichotomy (τ a) (τ b) with h1 | h1 | h1
    · exact absurd hab (hlt a b h1).ne
    · refine e.injective (Fin.ext ?_)
      have : τ a * N + (e a).val = τ b * N + (e b).val := hab
      rw [h1] at this; omega
    · exact absurd hab (hlt b a h1).ne'
  have hex := real_exchange Q j u h hreal τ hτ 0 (by omega) rk hinj fun x y hxy => hlt x y (by
    have h1 := hτb x; have h2 := hτb y
    rwa [Nat.sub_zero, Nat.sub_zero, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hxy)
  refine ⟨n, hn, SlantClass.flag_vd (fun x y ⟨h1, h2⟩ => ⟨h1.symm, by rwa [Finset.pair_comm]⟩) hex (fun x y hxy h' => absurd (hinj x y h') hxy) fun σ hσ hl => ?_⟩
  rw [← hn _ (hmax σ hσ hl), Finset.card_map]

end RealRows

end L85PURE

namespace L85PURE

/-! Part 7: each real `j` has a regular row; the times of the orbits; the turning with no hypothesis on `Lam(j)`; turning is symmetric; the order of time gives a slant system;
vertex decomposable in the order of time, with the last label first or with the first label first -/

section Reverse

variable {V : Type*} [DecidableEq V] {CL : Set (Finset V)} {φ : V → ℝ} {Q : ℝ} {P : Finset V}

theorem Df_neg (x y : V) : Df (fun v => -φ v) Q x y = Df φ Q y x := by
  unfold Df; rw [show -φ y - -φ x = φ x - φ y by ring]

/-- the phase differences of three labels add up, modulo the period -/
theorem Df_tri (hQ : 0 < Q) (x y z : V) : Df φ Q x y = Df φ Q x z + Df φ Q z y ∨ Df φ Q x y + Q = Df φ Q x z + Df φ Q z y := by
  obtain ⟨a, ha⟩ := Df_shift (φ := φ) hQ x z
  obtain ⟨b, hb⟩ := Df_shift (φ := φ) hQ z y
  have h1 := Df_nonneg (φ := φ) hQ x z
  have h2 := Df_nonneg (φ := φ) hQ z y
  have h3 := Df_lt (φ := φ) hQ x z
  have h4 := Df_lt (φ := φ) hQ z y
  by_cases h : Df φ Q x z + Df φ Q z y < Q
  · exact Or.inl (Df_eq hQ (by linarith) h (a + b) (by rw [ha, hb]; push_cast; ring))
  · have h5 := Df_eq (φ := φ) hQ (x := x) (y := y) (t := Df φ Q x z + Df φ Q z y - Q) (by linarith) (by linarith) (a + b - 1) (by rw [ha, hb]; push_cast; ring)
    exact Or.inr (by linarith)

/-- if the phase turns a link polygon once, strictly, then the opposite phase does also. -/
theorem turned_neg (hQ : 0 < Q) (hfin : (LV CL P).Finite) (hT : TurnedOnce CL φ Q P) : TurnedOnce CL (fun v => -φ v) Q P := by
  classical
  have : Finite (LV CL P) := hfin
  choose f hf1 hf2 hf3 using hT
  let g : LV CL P → LV CL P := fun x => ⟨f x.1 x.2, (hf1 x.1 x.2).right⟩
  have hinj : Function.Injective g := by
    intro x x' he
    by_contra hne
    have hne' : x.1 ≠ x'.1 := fun h => hne (Subtype.ext h)
    have e : f x'.1 x'.2 = f x.1 x.2 := (congrArg Subtype.val he).symm
    have a1 := hf2 x.1 x.2
    have a2 := hf2 x'.1 x'.2
    have b1 := hf3 x.1 x.2 x'.1 x'.2 hne'.symm
    have b2 := hf3 x'.1 x'.2 x.1 x.2 hne'
    rw [e] at a2 b2
    have c1 := Df_lt (φ := φ) hQ x.1 x'.1
    have c2 := Df_lt (φ := φ) hQ x'.1 x.1
    rcases Df_tri (φ := φ) hQ x.1 (f x.1 x.2) x'.1 with h | h <;> rcases Df_tri (φ := φ) hQ x'.1 (f x.1 x.2) x.1 with h' | h' <;> linarith
  intro y hy
  obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.1 hinj) ⟨y, hy⟩
  have e : f x.1 x.2 = y := congrArg Subtype.val hx
  have h1 := hf1 x.1 x.2
  have h2 := hf2 x.1 x.2
  have h3 := hf3 x.1 x.2
  rw [e] at h1 h2 h3
  refine ⟨x.1, h1.symm, by rw [Df_neg]; exact h2, fun z hz hzy => ?_⟩
  rw [Df_neg, Df_neg]
  by_contra hlt
  have hlt := not_le.1 hlt
  by_cases hzx : z = x.1
  · rw [hzx] at hlt; exact lt_irrefl _ hlt
  have h4 := h3 z hz hzx
  have h5 : 0 < Df φ Q z y := lt_of_lt_of_le (hf2 z hz) (hf3 z hz y hy hzy.symm)
  have h6 := Df_lt (φ := φ) hQ x.1 z
  rcases Df_tri (φ := φ) hQ x.1 y z with h | h <;> linarith

end Reverse

section Ordered

variable {α : Type*} [DecidableEq α] {rk : α → ℕ}

/-- `v` is the last vertex of the complex `K`, in the order `rk`, that is not a cone point: some face of `K` does not stay a face with `v` added, and each later vertex `w` of `K` is a cone point
(each face of `K` stays a face with `w` added). -/
def LastFree (rk : α → ℕ) (K : Set (Finset α)) (v : α) : Prop :=
  {v} ∈ K ∧ (∃ s ∈ K, insert v s ∉ K) ∧ ∀ w, {w} ∈ K → rk v < rk w → ∀ s ∈ K, insert w s ∈ K

/-- vertex decomposable, facets with `n` vertices, and at each step, in the complex and in each link and deletion that occurs, the vertex that goes away is the
last one in the order `rk` that is not a cone point. (A cone point can not go away: the deletion has a smaller dimension.) -/
inductive VDIn (rk : α → ℕ) : ℕ → Set (Finset α) → Prop
  | simplex (σ : Finset α) : VDIn rk σ.card {s | s ⊆ σ}
  | step {n : ℕ} {K : Set (Finset α)} (v : α) (down : ∀ s ∈ K, ∀ t, t ⊆ s → t ∈ K) (last : LastFree rk K v)
      (hd : VDIn rk (n + 1) (SlantClass.del K v)) (hl : VDIn rk n (SlantClass.link K v)) : VDIn rk (n + 1) K

theorem VDIn.vd {n : ℕ} {K : Set (Finset α)} (h : VDIn rk n K) : SlantClass.VD n K := by
  induction h with
  | simplex σ => exact .simplex σ
  | step v down _ _ _ hd hl => exact .step v down hd hl

variable {comp : α → α → Prop} {n : ℕ}

/-- the cliques of the link of `σ` with labels that are before `m` or in the base of `σ` -/
def winF (comp : α → α → Prop) (rk : α → ℕ) (σ : Finset α) (m : ℕ) : Set (Finset α) :=
  {t | SlantClass.Clique comp t ∧ ∀ u ∈ t, u ∈ SlantClass.lkF comp σ ∧ (rk u < m ∨ u ∈ SlantClass.flagBase comp rk σ)}

theorem winF_vd [Finite α] (hs : ∀ x y, comp x y → comp y x) (hex : SlantClass.Exchange comp rk) (hinj : ∀ a b, rk a = rk b → a = b)
    (hn : ∀ σ, SlantClass.Clique comp σ → SlantClass.lkF comp σ = ∅ → σ.card = n) :
    ∀ N : ℕ, ∀ (σ : Finset α) (m k : ℕ), SlantClass.Clique comp σ → σ.card + k = n →
      {u | u ∈ SlantClass.lkF comp σ ∧ (rk u < m ∨ u ∈ SlantClass.flagBase comp rk σ)}.ncard = N → VDIn rk k (winF comp rk σ m) := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro σ m k hσ hk hN
    by_cases hne : {v | v ∈ SlantClass.lkF comp σ ∧ rk v < m ∧ v ∉ SlantClass.flagBase comp rk σ}.Nonempty
    · obtain ⟨v, ⟨hv, hvm, hvB⟩, hmax⟩ := Set.exists_max_image _ rk (Set.toFinite _) hne
      have hvσ := SlantClass.clique_insert hs hσ hv
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
        obtain ⟨D, _, h2, h3⟩ := SlantClass.base_completes hs hex _ (insert v σ) hvσ rfl
        have h4 := hn _ h2 h3
        have h5 : (insert v σ).card ≤ (insert v σ ∪ D).card := Finset.card_le_card Finset.subset_union_left
        rw [Finset.card_insert_of_notMem hv.1] at h5
        exact ⟨k - 1, by omega⟩
      have down : ∀ s ∈ winF comp rk σ m, ∀ t, t ⊆ s → t ∈ winF comp rk σ m := fun s hs t ht => ⟨SlantClass.clique_mono hs.1 ht, fun u hu => hs.2 u (ht hu)⟩
      -- a label that is not in the base and before `m` is `v` or before `v`
      have hle : ∀ u ∈ SlantClass.lkF comp σ, rk u < m → u ∉ SlantClass.flagBase comp rk σ → u ≠ v → rk u < rk v := fun u hu hum huB huv =>
        lt_of_le_of_ne (hmax u ⟨hu, hum, huB⟩) fun h => huv (hinj _ _ h)
      have last : LastFree rk (winF comp rk σ m) v := by
        refine ⟨⟨fun a ha b hb hab => absurd ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hb).symm) hab, fun u hu => by rw [Finset.mem_singleton.1 hu]; exact ⟨hv, Or.inl hvm⟩⟩, ?_, ?_⟩
        · obtain ⟨y, hy, hyv, hc⟩ : ∃ y ∈ SlantClass.lkF comp σ, rk y < rk v ∧ ¬ comp v y := by
            by_contra h
            push Not at h
            exact hvB ⟨hv, h⟩
          refine ⟨{y}, ⟨fun a ha b hb hab => absurd ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hb).symm) hab, fun u hu => by rw [Finset.mem_singleton.1 hu]; exact ⟨hy, Or.inl (hyv.trans hvm)⟩⟩, fun h => ?_⟩
          exact hc (h.1 v (by simp) y (by simp) fun e => absurd hyv (by rw [e]; exact lt_irrefl _))
        · intro w hw hvw s hs'
          have hw1 := hw.2 w (Finset.mem_singleton_self w)
          have hwB : w ∈ SlantClass.flagBase comp rk σ := by
            by_contra hB
            exact absurd (hmax w ⟨hw1.1, hw1.2.resolve_right hB, hB⟩) (not_le.2 hvw)
          have hwu : ∀ u ∈ s, w ≠ u → comp w u := fun u hu hne' => by
            rcases lt_trichotomy (rk u) (rk w) with h | h | h
            · exact hwB.2 u (hs'.2 u hu).1 h
            · exact absurd (hinj _ _ h).symm hne'
            · have huB : u ∈ SlantClass.flagBase comp rk σ := by
                by_contra hB
                exact absurd (hmax u ⟨(hs'.2 u hu).1, (hs'.2 u hu).2.resolve_right hB, hB⟩) (not_le.2 (hvw.trans h))
              exact hs _ _ (huB.2 w hw1.1 h)
          refine ⟨fun a ha b hb hab => ?_, fun u hu => ?_⟩
          · rcases Finset.mem_insert.1 ha with h1 | h1 <;> rcases Finset.mem_insert.1 hb with h2 | h2
            · exact absurd (h1.trans h2.symm) hab
            · rw [h1]; exact hwu b h2 (by rw [← h1]; exact hab)
            · rw [h2]; exact hs _ _ (hwu a h1 (by rw [← h2]; exact hab.symm))
            · exact hs'.1 a h1 b h2 hab
          · rcases Finset.mem_insert.1 hu with h1 | h1
            · rw [h1]; exact hw1
            · exact hs'.2 u h1
      have e1 : SlantClass.del (winF comp rk σ m) v = winF comp rk σ (rk v) := by
        ext t
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1.1, fun u hu => ⟨(h1.2 u hu).1, ?_⟩⟩
          by_cases hB : u ∈ SlantClass.flagBase comp rk σ
          · exact Or.inr hB
          · exact Or.inl (hle u (h1.2 u hu).1 ((h1.2 u hu).2.resolve_right hB) hB fun e => h2 (e ▸ hu))
        · intro h1
          refine ⟨⟨h1.1, fun u hu => ⟨(h1.2 u hu).1, (h1.2 u hu).2.imp_left fun h => h.trans hvm⟩⟩, fun hvt => ?_⟩
          exact (h1.2 v hvt).2.elim (lt_irrefl _) hvB
      have e2 : SlantClass.link (winF comp rk σ m) v = winF comp rk (insert v σ) (rk v) := by
        ext t
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨SlantClass.clique_mono h2.1 (Finset.subset_insert _ _), fun u hu => ?_⟩
          have huv : u ≠ v := fun e => h1 (e ▸ hu)
          have hu1 := h2.2 u (Finset.mem_insert_of_mem hu)
          have hul : u ∈ SlantClass.lkF comp (insert v σ) := by
            refine ⟨fun h => (Finset.mem_insert.1 h).elim huv hu1.1.1, fun y hy => ?_⟩
            rcases Finset.mem_insert.1 hy with h | h
            · rw [h]; exact h2.1 u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_self _ _) huv
            · exact hu1.1.2 y h
          refine ⟨hul, ?_⟩
          by_cases hB : u ∈ SlantClass.flagBase comp rk σ
          · exact Or.inr (SlantClass.flagBase_mono hul hB)
          · exact Or.inl (hle u hu1.1 (hu1.2.resolve_right hB) hB huv)
        · intro h1
          have hvt : v ∉ t := fun h => (h1.2 v h).1.1 (Finset.mem_insert_self _ _)
          refine ⟨hvt, SlantClass.clique_insert hs h1.1 ⟨hvt, fun y hy => hs _ _ ((h1.2 y hy).1.2 v (Finset.mem_insert_self _ _))⟩, fun u hu => ?_⟩
          rcases Finset.mem_insert.1 hu with h | h
          · rw [h]; exact ⟨hv, Or.inl hvm⟩
          · have h2 := h1.2 u h
            refine ⟨SlantClass.lkF_insert h2.1, ?_⟩
            by_cases h3 : rk v ≤ rk u
            · exact Or.inr (SlantClass.flagBase_exchange hex hσ hv (h2.2.resolve_left (not_lt.2 h3)) h3)
            · exact Or.inl ((not_le.1 h3).trans hvm)
      have hmem : v ∈ {u | u ∈ SlantClass.lkF comp σ ∧ (rk u < m ∨ u ∈ SlantClass.flagBase comp rk σ)} := ⟨hv, Or.inl hvm⟩
      refine VDIn.step v down last ?_ ?_
      · rw [e1]
        refine ih _ ?_ σ (rk v) (k' + 1) hσ hk rfl
        rw [← hN]
        refine Set.ncard_lt_ncard ⟨fun u hu => ⟨hu.1, hu.2.imp_left fun h => h.trans hvm⟩, fun h => ?_⟩ (Set.toFinite _)
        exact (h hmem).2.elim (lt_irrefl _) hvB
      · rw [e2]
        refine ih _ ?_ (insert v σ) (rk v) k' hvσ (by rw [Finset.card_insert_of_notMem hv.1]; omega) rfl
        rw [← hN]
        refine Set.ncard_lt_ncard ⟨fun u hu => ⟨SlantClass.lkF_insert hu.1, ?_⟩, fun h => (h hmem).1.1 (Finset.mem_insert_self _ _)⟩ (Set.toFinite _)
        by_cases h3 : rk v ≤ rk u
        · exact Or.inr (SlantClass.flagBase_exchange hex hσ hv (hu.2.resolve_left (not_lt.2 h3)) h3)
        · exact Or.inl ((not_le.1 h3).trans hvm)
    · -- all labels that are left are in the base, and the base is one simplex
      obtain ⟨D, h1, h2, h3⟩ := SlantClass.base_completes hs hex _ σ hσ rfl
      have hdis : Disjoint σ D := Finset.disjoint_left.2 fun a ha hD => (h1 a hD).1.1 ha
      have hcard : D.card = k := by
        have := hn _ h2 h3
        rw [Finset.card_union_of_disjoint hdis] at this; omega
      have hB : ∀ x, x ∈ SlantClass.flagBase comp rk σ → x ∈ D := by
        intro x hx
        by_contra hxD
        have : x ∈ SlantClass.lkF comp (σ ∪ D) := by
          refine ⟨fun h => (Finset.mem_union.1 h).elim hx.1.1 hxD, fun y hy => ?_⟩
          rcases Finset.mem_union.1 hy with hy | hy
          · exact hx.1.2 y hy
          · rcases lt_trichotomy (rk y) (rk x) with h | h | h
            · exact hx.2 y (h1 y hy).1 h
            · exact absurd (hinj _ _ h ▸ hy) hxD
            · exact hs _ _ ((h1 y hy).2 x hx.1 h)
        rw [h3] at this; exact this
      have e : winF comp rk σ m = {s | s ⊆ D} := by
        ext t
        constructor
        · intro h u hu
          refine hB u ?_
          by_contra hc
          exact hne ⟨u, (h.2 u hu).1, (h.2 u hu).2.resolve_right hc, hc⟩
        · exact fun ht => ⟨SlantClass.clique_mono h2 fun a ha => Finset.mem_union_right _ (ht ha), fun u hu => ⟨(h1 u (ht hu)).1, Or.inr (h1 u (ht hu))⟩⟩
      rw [e, ← hcard]; exact .simplex D

/-- A flag complex whose maximal cliques have `n` labels is vertex decomposable in the order `rk`, for each one-to-one order `rk` with the exchange rule. -/
theorem flag_vdin [Finite α] (hs : ∀ x y, comp x y → comp y x) (hex : SlantClass.Exchange comp rk) (hinj : ∀ a b, rk a = rk b → a = b)
    (hn : ∀ σ, SlantClass.Clique comp σ → SlantClass.lkF comp σ = ∅ → σ.card = n) : VDIn rk n {s : Finset α | SlantClass.Clique comp s} := by
  obtain ⟨m, hm⟩ := (Set.finite_range rk).bddAbove
  have h := winF_vd hs hex hinj hn _ ∅ (m + 1) n (fun x hx => absurd hx (Finset.notMem_empty x)) (by simp) rfl
  have e : winF comp rk ∅ (m + 1) = {s : Finset α | SlantClass.Clique comp s} := by
    ext t
    exact ⟨fun h => h.1, fun h => ⟨h, fun u _ => ⟨⟨Finset.notMem_empty u, fun y hy => absurd hy (Finset.notMem_empty y)⟩, Or.inl (Nat.lt_succ_of_le (hm ⟨u, rfl⟩))⟩⟩⟩
  rwa [e] at h

end Ordered

section RealRows2

open F1 F16 F18 F74 LAMPOLY
open HXT41 (levIdx)

attribute [local instance] CLSTAB.ordV F16.AtomOf.linearOrder F16.CPFVtx.linearOrder XiVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-- if `h + 2` divides `2 j`, then `(1, j)` or `(w0, j)` is regular, `w0` the longest element. The point is the sum of the fundamental weights. -/
theorem real_row_exists (Q : CoxFactor) {j : ℕ} (hreal : (Q.chi.order + 2) ∣ 2 * j) : ∃ u, RegularRow Q j u := by
  obtain ⟨ω, hω⟩ := F73.Bridge.exists_fundamentalWeights Q.cs
  have hx : ∀ i, 0 < F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (∑ b, ω b) := fun i => by
    rw [map_sum, Finset.sum_congr rfl fun b _ => hω b i, Finset.sum_ite_eq Finset.univ i fun _ => (1 : ℝ), ite_eq_left (Finset.mem_univ i)]
    exact one_pos
  have hreg : ∀ t : Q.G, Q.cs.IsReflection t → CLSTAB.act Q.cs t (∑ b, ω b, 0) ≠ (∑ b, ω b, 0) := fun t ht h => by
    have h1 : F16.CoxeterSystem.geometricRepresentation Q.cs t (∑ b, ω b) = ∑ b, ω b := congrArg Prod.fst h
    have h2 : t = 1 := F73.Bridge.eq_one_of_mem_openChamber Q.cs hx fun i => by rw [h1]; exact hx i
    have h3 := ht.odd_length
    rw [h2, Q.cs.length_one] at h3
    exact absurd h3 (by decide)
  obtain ⟨k, hk⟩ := hreal
  have hang : 2 * Real.pi * (j : ℝ) / ((Q.chi.order : ℝ) + 2) = k * Real.pi := by
    have h1 : (2 : ℝ) * j = ((Q.chi.order : ℝ) + 2) * k := by exact_mod_cast hk
    have h2 : ((Q.chi.order : ℝ) + 2) ≠ 0 := by positivity
    rw [div_eq_iff h2, show 2 * Real.pi * (j : ℝ) = Real.pi * (2 * j) by ring, h1]; ring
  have hrow : ∀ u : Q.G, Real.cos (k * Real.pi) • F16.CoxeterSystem.geometricRepresentation Q.cs u (∑ b, ω b) = ∑ b, ω b → RegularRow Q j u := fun u hu => by
    refine ⟨(∑ b, ω b, 0), (ROTCM.mem_rowFix Q {(j, u)} _).2 ?_, hreg⟩
    rintro _ rfl
    refine Prod.ext ?_ ?_
    · change Real.cos (2 * Real.pi * (j : ℝ) / ((Q.chi.order : ℝ) + 2)) • F16.CoxeterSystem.geometricRepresentation Q.cs u (∑ b, ω b) -
        Real.sin (2 * Real.pi * (j : ℝ) / ((Q.chi.order : ℝ) + 2)) • F16.CoxeterSystem.geometricRepresentation Q.cs u 0 = ∑ b, ω b
      rw [map_zero, smul_zero, sub_zero, hang]; exact hu
    · change Real.sin (2 * Real.pi * (j : ℝ) / ((Q.chi.order : ℝ) + 2)) • F16.CoxeterSystem.geometricRepresentation Q.cs u (∑ b, ω b) +
        Real.cos (2 * Real.pi * (j : ℝ) / ((Q.chi.order : ℝ) + 2)) • F16.CoxeterSystem.geometricRepresentation Q.cs u 0 = 0
      rw [map_zero, smul_zero, add_zero, hang, Real.sin_nat_mul_pi, zero_smul]
  rcases Nat.even_or_odd k with he | ho
  · refine ⟨1, hrow 1 ?_⟩
    obtain ⟨m, rfl⟩ := he
    rw [show (((m + m : ℕ) : ℝ) * Real.pi) = m * (2 * Real.pi) by push_cast; ring, Real.cos_nat_mul_two_pi, one_smul, map_one]; rfl
  · refine ⟨F20.longest Q.cs Set.univ, hrow _ ?_⟩
    obtain ⟨m, rfl⟩ := ho
    have hw : F16.CoxeterSystem.geometricRepresentation Q.cs (F20.longest Q.cs Set.univ) (∑ b, ω b) = -∑ b, ω b := by
      have h1 : ∀ i, F16.CoxeterSystem.geometricRepresentation Q.cs (F20.longest Q.cs Set.univ) (ω i) = -ω (F20.opp Q.cs Set.univ i) := F20.VecApi.longest_omega Q.cs ω hω
      rw [map_sum, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_neg_distrib]
      congr 1
      exact Function.Bijective.sum_comp (F20.Glue.opp_univ_involutive Q.cs).1.bijective ω
    rw [show (((2 * m + 1 : ℕ) : ℝ) * Real.pi) = m * (2 * Real.pi) + Real.pi by push_cast; ring, Real.cos_add_pi, Real.cos_nat_mul_two_pi, hw]
    simp

/-- the size of a facet of the label complex of a regular row, with the closed pseudomanifold -/
theorem closed_size (Q : CoxFactor) (j : ℕ) (u : Q.G) (h : RegularRow Q j u) :
    ∃ s, 2 * s = Module.finrank ℝ (ROTCM.rowFix Q.chi {(j, u)}) ∧ Closed (facets (Lam Q.cs Q.chi j) : Set (Finset (AtomOf (Q.B →₀ ℝ)))) s := by
  obtain ⟨n, hn⟩ := closed_regular Q j u h
  obtain ⟨C, hC, -⟩ := HXT6.exists_facet_superset (OrbitApi.orbitC_isComplex (gammaC Q.chi) (Rphi Q.chi)^[j] (F16.CpfApi.gammaC_isComplex Q.cs Q.chi)).1
  exact ⟨n, by rw [← hn.card C hC]; exact (lam_full Q j u h hC).2, hn⟩

/-- its facets are closed and each facet is a full cluster. -/
theorem real_turned_all (Q : CoxFactor) {j : ℕ} (hreal : (Q.chi.order + 2) ∣ 2 * j) :
    ∃ n, Closed (facets (Lam Q.cs Q.chi j) : Set (Finset (AtomOf (Q.B →₀ ℝ)))) n ∧ (∀ F ∈ facets (Lam Q.cs Q.chi j), IsCluster Q.chi (F.biUnion AtomOf.val)) ∧
      ∀ φ : AtomOf (Q.B →₀ ℝ) → ℝ, (∀ O ∈ verts (Lam Q.cs Q.chi j), ∀ a ∈ O.val, φ O = levIdx Q.chi a) → ∀ P : Finset (AtomOf (Q.B →₀ ℝ)), P.card + 2 = n →
        ¬ (LV (facets (Lam Q.cs Q.chi j) : Set (Finset (AtomOf (Q.B →₀ ℝ)))) P).encard ≤ 4 → TurnedOnce (facets (Lam Q.cs Q.chi j) : Set (Finset (AtomOf (Q.B →₀ ℝ)))) φ ((Q.chi.order : ℝ) + 2) P := by
  obtain ⟨u, h⟩ := real_row_exists Q hreal
  obtain ⟨n, hn⟩ := closed_regular Q j u h
  exact ⟨n, hn, fun F hF => (lam_full Q j u h hF).1, fun φ hφ P hP hbig => real_turned Q.cs Q.chi Q.irr hreal (fun F hF => (lam_full Q j u h hF).1) hn hφ hP hbig⟩

/-- The time of a label is a number in `0, ..., h + 1`; `R^j` raises it by `2 j` modulo `h + 2`; if `h + 2` divides `2 j`, all labels of an orbit of `R^j` have one time. -/
theorem orbit_time (Q : CoxFactor) (j : ℕ) : (∀ a ∈ aPos Q.cs, levIdx Q.chi a ≤ Q.chi.order + 1 ∧ levIdx Q.chi ((Rphi Q.chi)^[j] a) = (levIdx Q.chi a + 2 * j) % (Q.chi.order + 2)) ∧
    ((Q.chi.order + 2) ∣ 2 * j → ∀ O ∈ verts (Lam Q.cs Q.chi j), O.val.Nonempty ∧ (∀ a ∈ O.val, a ∈ aPos Q.cs) ∧ ∃ t, ∀ a ∈ O.val, levIdx Q.chi a = t) := by
  classical
  refine ⟨fun a ha => ⟨(HXT41.levIdx_spec Q.cs Q.irr Q.chi ha).1, lev_iter Q.cs Q.chi Q.irr j ha⟩, fun hreal O hO => ?_⟩
  have hG : IsComplex (gammaC Q.chi) := F16.CpfApi.gammaC_isComplex Q.cs Q.chi
  have hO' := (mem_vert hG).1 hO
  obtain ⟨h1, ⟨a, ha⟩, -, -⟩ := OrbitApi.mem_atoms_iff.1 hO'
  have hsub := ((F16.CpfApi.mem_gammaC_iff Q.chi _).1 h1).1
  refine ⟨⟨a, ha⟩, fun b hb => hsub hb, levIdx Q.chi a, fun b hb => ?_⟩
  refine atom_ind hG hO' (fun b => levIdx Q.chi b = levIdx Q.chi a) (fun b hb h => ?_) ha rfl b hb
  have hb1 := HXT41.levIdx_spec Q.cs Q.irr Q.chi (hsub hb)
  obtain ⟨k, hk⟩ := hreal
  rw [lev_iter Q.cs Q.chi Q.irr j (hsub hb), hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; exact h

/-- In a regular row at a real eigenvalue, with `rk` as in `real_exchange`: for each complex `K` with labels in `Lam(j)` (the labels of a face pairwise
compatible) the relation "`z` before `x` in `rk`, and `x` not in the base of the link of `σ`" with the bases `flagBase` is a slant system. For `K = Lam(j)` each label is its own label. -/
theorem real_slant (Q : CoxFactor) (j : ℕ) (u : Q.G) (h : RegularRow Q j u) (hreal : (Q.chi.order + 2) ∣ 2 * j) (τ : {O // O ∈ verts (Lam Q.cs Q.chi j)} → ℕ)
    (hτ : ∀ O, ∀ a ∈ O.1.val, τ O = levIdx Q.chi a) (c : ℕ) (hc : c ≤ Q.chi.order + 2) (rk : {O // O ∈ verts (Lam Q.cs Q.chi j)} → ℕ) (hinj : ∀ a b, rk a = rk b → a = b)
    (hrk : ∀ x y, (τ x + (Q.chi.order + 2) - c) % (Q.chi.order + 2) < (τ y + (Q.chi.order + 2) - c) % (Q.chi.order + 2) → rk x < rk y)
    {α : Type*} [DecidableEq α] (K : Set (Finset α)) (lab : α → {O // O ∈ verts (Lam Q.cs Q.chi j)})
    (hK : ∀ σ ∈ SlantClass.Labs K lab, SlantClass.Clique (fun x y => x ≠ y ∧ ({x.1, y.1} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j) σ) :
    ∃ S : SlantClass.SlantSystem K lab,
      (∀ σ z x, S.lt σ z x ↔ rk z < rk x ∧ x ∉ SlantClass.flagBase (fun x y => x ≠ y ∧ ({x.1, y.1} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j) rk σ) ∧
      ∀ σ, S.B σ = SlantClass.flagBase (fun x y => x ≠ y ∧ ({x.1, y.1} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j) rk σ :=
  ⟨SlantClass.flagSystem K lab hK (real_exchange Q j u h hreal τ hτ c hc rk hinj hrk), fun _ _ _ => Iff.rfl, fun _ => rfl⟩

/-- in a regular row, if `φ` turns each link polygon with five or more vertices once, strictly,
then each one-to-one order that follows `φ` from a cut `c` on has the exchange rule. -/
theorem exchange_of_turned (Q : CoxFactor) (j : ℕ) (u : Q.G) (h : RegularRow Q j u) {q : ℝ} (hq : 0 < q) {φ : AtomOf (Q.B →₀ ℝ) → ℝ}
    (hT : ∀ n, Closed (facets (Lam Q.cs Q.chi j) : Set (Finset (AtomOf (Q.B →₀ ℝ)))) n → ∀ P : Finset (AtomOf (Q.B →₀ ℝ)), P.card + 2 = n →
      ¬ (LV (facets (Lam Q.cs Q.chi j) : Set (Finset (AtomOf (Q.B →₀ ℝ)))) P).encard ≤ 4 → TurnedOnce (facets (Lam Q.cs Q.chi j) : Set (Finset (AtomOf (Q.B →₀ ℝ)))) φ q P) (c : ℝ)
    (rk : {O // O ∈ verts (Lam Q.cs Q.chi j)} → ℕ) (hinj : ∀ a b, rk a = rk b → a = b)
    (hrk : ∀ x y : {O // O ∈ verts (Lam Q.cs Q.chi j)}, ∀ p p' : ℝ, IsLift φ q x.1 p → c ≤ p → p < c + q → IsLift φ q y.1 p' → c ≤ p' → p' < c + q → p < p' → rk x < rk y) :
    SlantClass.Exchange (fun x y => x ≠ y ∧ ({x.1, y.1} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j) rk := by
  classical
  obtain ⟨n, hn⟩ := closed_regular Q j u h
  have hΛ : IsComplex (Lam Q.cs Q.chi j) := OrbitApi.orbitC_isComplex (gammaC Q.chi) (Rphi Q.chi)^[j] (F16.CpfApi.gammaC_isComplex Q.cs Q.chi)
  have hv : ∀ O, O ∈ verts (Lam Q.cs Q.chi j) ↔ ({O} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j := fun O => by
    unfold F16.verts
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_biUnion.2 ⟨_, h, by simp⟩, h⟩⟩
  have fL : ∀ {F}, F ∈ facets (Lam Q.cs Q.chi j) → F ∈ Lam Q.cs Q.chi j := fun hF => (Finset.mem_filter.1 hF).1
  have hL : ∀ C ∈ (facets (Lam Q.cs Q.chi j) : Set (Finset (AtomOf (Q.B →₀ ℝ)))), ∀ v ∈ C, v ∈ verts (Lam Q.cs Q.chi j) := fun C hC v hvC =>
    (hv v).2 (hΛ.2 C (fL hC) _ (Finset.singleton_subset_iff.2 hvC))
  have hMs := closed_sub hn hL
  let r : AtomOf (Q.B →₀ ℝ) → ℕ := fun O => if h : O ∈ verts (Lam Q.cs Q.chi j) then rk ⟨O, h⟩ else 0
  have hr' : ∀ O (h : O ∈ verts (Lam Q.cs Q.chi j)), r O = rk ⟨O, h⟩ := fun O h => dite_eq_left h
  have h2 : ∀ P : Finset (AtomOf (Q.B →₀ ℝ)), P.card + 2 = n → PureAt (facets (Lam Q.cs Q.chi j) : Set (Finset (AtomOf (Q.B →₀ ℝ)))) r P := by
    refine cut_pure (φ := φ) (Q := q) hq hn (Finset.finite_toSet _) (hT n hn) c ?_
    rintro x y ⟨C, hC, hxC⟩ ⟨C', hC', hyC⟩ p q hp hp1 hp2 hq hq1 hq2 hpq
    have hx := hL C hC x hxC; have hy := hL C' hC' y hyC
    rw [hr' x hx, hr' y hy]
    exact hrk ⟨x, hx⟩ ⟨y, hy⟩ p q hp hp1 hp2 hq hq1 hq2 hpq
  have hrr : (fun v : {O // O ∈ verts (Lam Q.cs Q.chi j)} => r v.1) = rk := funext fun v => hr' v.1 v.2
  have hF : SlantLocal.FlagClosed (subCL (facets (Lam Q.cs Q.chi j) : Set (Finset (AtomOf (Q.B →₀ ℝ)))) fun O => O ∈ verts (Lam Q.cs Q.chi j)) n
      (fun x y => x ≠ y ∧ ({x.1, y.1} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j) := by
    refine ⟨hMs, fun a b => ⟨fun ⟨hab, h1⟩ => ⟨hab, ?_⟩, fun ⟨hab, C, hC, ha, hb⟩ => ⟨hab, ?_⟩⟩, fun σ hσ => ?_⟩
    · obtain ⟨F, hF, hsub⟩ := HXT6.exists_facet_superset h1
      obtain ⟨C, rfl⟩ := map_sub (hL F hF)
      exact ⟨C, hF, by simpa using hsub (Finset.mem_insert_self a.1 _), by simpa using hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b.1))⟩
    · refine hΛ.2 _ (fL hC) _ ?_
      intro v hvv
      rcases Finset.mem_insert.1 hvv with rfl | hvv
      · exact Finset.mem_map_of_mem _ ha
      · rw [Finset.mem_singleton.1 hvv]; exact Finset.mem_map_of_mem _ hb
    · have : σ.map (Function.Embedding.subtype fun O => O ∈ verts (Lam Q.cs Q.chi j)) ∈ Lam Q.cs Q.chi j := by
        refine lam_flag Q j fun O hO O' hO' => ?_
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hO
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hO'
        by_cases hxy : x = y
        · subst hxy; simpa using (hv x.1).1 x.2
        · exact (hσ x hx y hy hxy).2
      obtain ⟨F, hF, hsub⟩ := HXT6.exists_facet_superset this
      obtain ⟨C, rfl⟩ := map_sub (hL F hF)
      exact ⟨C, hF, Finset.map_subset_map.1 hsub⟩
  exact SlantLocal.local_exchange hF hinj fun P hP => hrr ▸ pure_sub hL (h2 _ (by rw [Finset.card_map]; exact hP))

/-- `Lam(j)` is turned once by the time, so it is turned once by the opposite phase. -/
theorem real_exchange_rev (Q : CoxFactor) (j : ℕ) (u : Q.G) (h : RegularRow Q j u) (hreal : (Q.chi.order + 2) ∣ 2 * j) (τ : {O // O ∈ verts (Lam Q.cs Q.chi j)} → ℕ)
    (hτ : ∀ O, ∀ a ∈ O.1.val, τ O = levIdx Q.chi a) (c : ℕ) (hc : c ≤ Q.chi.order + 2) (rk : {O // O ∈ verts (Lam Q.cs Q.chi j)} → ℕ) (hinj : ∀ a b, rk a = rk b → a = b)
    (hrk : ∀ x y, (τ x + (Q.chi.order + 2) - c) % (Q.chi.order + 2) < (τ y + (Q.chi.order + 2) - c) % (Q.chi.order + 2) → rk y < rk x) :
    SlantClass.Exchange (fun x y => x ≠ y ∧ ({x.1, y.1} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j) rk := by
  classical
  let φ : AtomOf (Q.B →₀ ℝ) → ℝ := fun O => if h : O ∈ verts (Lam Q.cs Q.chi j) then (τ ⟨O, h⟩ : ℝ) else 0
  have hφ : ∀ O (h : O ∈ verts (Lam Q.cs Q.chi j)), φ O = (τ ⟨O, h⟩ : ℝ) := fun O h => dite_eq_left h
  have hφ' : ∀ O ∈ verts (Lam Q.cs Q.chi j), ∀ a ∈ O.val, φ O = levIdx Q.chi a := fun O h a ha => by rw [hφ O h, hτ ⟨O, h⟩ a ha]
  -- a lift of the opposite phase in the window that starts at `-(c + h + 1)` gives the time from the cut `c`
  have hpos : ∀ O : {O // O ∈ verts (Lam Q.cs Q.chi j)}, ∀ p : ℝ, IsLift (fun v => -φ v) ((Q.chi.order : ℝ) + 2) O.1 p → -((c : ℝ) + Q.chi.order + 1) ≤ p →
      p < -((c : ℝ) + Q.chi.order + 1) + ((Q.chi.order : ℝ) + 2) → p = -(c + (((τ O + (Q.chi.order + 2) - c) % (Q.chi.order + 2) : ℕ) : ℝ)) := fun O p hp h1 h2 => by
    obtain ⟨k, hk⟩ := hp
    have hk : p = -φ O.1 + k * ((Q.chi.order : ℝ) + 2) := hk
    rw [hφ O.1 O.2] at hk
    have hk' : p = ((-(τ O : ℤ) + k * (Q.chi.order + 2) : ℤ) : ℝ) := by rw [hk]; push_cast; ring
    have h3 : -((c : ℤ) + Q.chi.order + 1) ≤ -(τ O : ℤ) + k * (Q.chi.order + 2) := by rw [hk'] at h1; exact_mod_cast h1
    have h4 : -(τ O : ℤ) + k * (Q.chi.order + 2) < -((c : ℤ) + Q.chi.order + 1) + (Q.chi.order + 2) := by rw [hk'] at h2; exact_mod_cast h2
    have h5 : (((τ O + (Q.chi.order + 2) - c) % (Q.chi.order + 2) : ℕ) : ℤ) = τ O - k * (Q.chi.order + 2) - c := by
      push_cast [show c ≤ τ O + (Q.chi.order + 2) by omega]
      rw [show (τ O : ℤ) + (Q.chi.order + 2) - c = (τ O - k * (Q.chi.order + 2) - c) + (Q.chi.order + 2) * (1 + k) by ring, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by linarith) (by linarith)
    have h6 : -(τ O : ℤ) + k * (Q.chi.order + 2) = -(c + (((τ O + (Q.chi.order + 2) - c) % (Q.chi.order + 2) : ℕ) : ℤ)) := by rw [h5]; ring
    rw [hk', h6, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_natCast]
  refine exchange_of_turned Q j u h (q := (Q.chi.order : ℝ) + 2) (by positivity) (φ := fun v => -φ v) (fun n hn P hP hbig => ?_) (-((c : ℝ) + Q.chi.order + 1)) rk hinj
    fun x y p p' hp hp1 hp2 hq hq1 hq2 hpq => ?_
  · refine turned_neg (by positivity) ?_ (real_turned Q.cs Q.chi Q.irr hreal (fun F hF => (lam_full Q j u h hF).1) hn hφ' hP hbig)
    refine ((Finset.finite_toSet (facets (Lam Q.cs Q.chi j))).biUnion fun C _ => C.finite_toSet).subset fun x hx => ?_
    obtain ⟨-, C, hC, h⟩ := hx
    exact Set.mem_biUnion hC (h (Finset.mem_insert_self _ _))
  · refine hrk y x ?_
    rw [hpos x p hp hp1 hp2, hpos y p' hq hq1 hq2] at hpq
    exact_mod_cast (add_lt_add_iff_left _).1 (neg_lt_neg_iff.1 hpq)

theorem exchange_vdin (Q : CoxFactor) (j : ℕ) (u : Q.G) (h : RegularRow Q j u) :
    ∃ n, (∀ C ∈ facets (Lam Q.cs Q.chi j), C.card = n) ∧ ∀ rk : {O // O ∈ verts (Lam Q.cs Q.chi j)} → ℕ, (∀ a b, rk a = rk b → a = b) →
      SlantClass.Exchange (fun x y => x ≠ y ∧ ({x.1, y.1} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j) rk →
        VDIn rk n {s : Finset {O // O ∈ verts (Lam Q.cs Q.chi j)} | SlantClass.Clique (fun x y => x ≠ y ∧ ({x.1, y.1} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j) s} := by
  classical
  obtain ⟨n, hn, hmax⟩ := lam_max Q j u h
  refine ⟨n, hn, fun rk hinj hex => flag_vdin (fun x y ⟨h1, h2⟩ => ⟨h1.symm, by rwa [Finset.pair_comm]⟩) hex hinj fun σ hσ hl => ?_⟩
  rw [← hn _ (hmax σ hσ hl), Finset.card_map]

/-- In a regular row at a real eigenvalue let `rk` be a one-to-one order of the labels that follows the time from a cut `c`, or that goes against the time from
a cut `c`, with equal times in any order. Then `Lam(j)` is vertex decomposable so that at each step the last label in `rk` that is not a cone point goes away: with the first form the last time goes
first, with the second form the first time goes first. -/
theorem real_vdin (Q : CoxFactor) (j : ℕ) (u : Q.G) (h : RegularRow Q j u) (hreal : (Q.chi.order + 2) ∣ 2 * j) :
    ∃ n, (∀ C ∈ facets (Lam Q.cs Q.chi j), C.card = n) ∧
      SlantClass.VD n {s : Finset {O // O ∈ verts (Lam Q.cs Q.chi j)} | SlantClass.Clique (fun x y => x ≠ y ∧ ({x.1, y.1} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j) s} ∧
      ∀ τ : {O // O ∈ verts (Lam Q.cs Q.chi j)} → ℕ, (∀ O, ∀ a ∈ O.1.val, τ O = levIdx Q.chi a) → ∀ c : ℕ, c ≤ Q.chi.order + 2 →
        ∀ rk : {O // O ∈ verts (Lam Q.cs Q.chi j)} → ℕ, (∀ a b, rk a = rk b → a = b) →
        ((∀ x y, (τ x + (Q.chi.order + 2) - c) % (Q.chi.order + 2) < (τ y + (Q.chi.order + 2) - c) % (Q.chi.order + 2) → rk x < rk y) ∨
          ∀ x y, (τ x + (Q.chi.order + 2) - c) % (Q.chi.order + 2) < (τ y + (Q.chi.order + 2) - c) % (Q.chi.order + 2) → rk y < rk x) →
        VDIn rk n {s : Finset {O // O ∈ verts (Lam Q.cs Q.chi j)} | SlantClass.Clique (fun x y => x ≠ y ∧ ({x.1, y.1} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j) s} := by
  classical
  obtain ⟨n, hn, hv⟩ := exchange_vdin Q j u h
  obtain ⟨n', hn', hvd⟩ := real_vd Q j u h hreal
  obtain ⟨C, hC, -⟩ := HXT6.exists_facet_superset (OrbitApi.orbitC_isComplex (gammaC Q.chi) (Rphi Q.chi)^[j] (F16.CpfApi.gammaC_isComplex Q.cs Q.chi)).1
  obtain rfl : n' = n := (hn' C hC).symm.trans (hn C hC)
  exact ⟨n', hn', hvd, fun τ hτ c hc rk hinj hrk => hv rk hinj
    (hrk.elim (fun h' => real_exchange Q j u h hreal τ hτ c hc rk hinj h') fun h' => real_exchange_rev Q j u h hreal τ hτ c hc rk hinj h')⟩

end RealRows2

end L85PURE

namespace L85WIN

open F1 F16 F18 F74 LAMPOLY L85PURE
open HXT41 (levIdx)

/-- purity in the links of rank 2 gives purity in all links (`pure_of_rank_two`) -/
def RankTwo.{v} : Prop :=
  ∀ (V : Type v) [DecidableEq V] (CL : Set (Finset V)) (s : ℕ) (r : V → ℕ), Closed CL s → Sep CL r →
    ∀ f : Finset V, (∀ P : Finset V, f ⊆ P → P.card + 2 = s → PureAt CL r P) → PureAt CL r f

def Windows.{v} : Prop :=
  ∀ (V : Type v) [DecidableEq V] (CL : Set (Finset V)) (s : ℕ) (φ : V → ℝ) (Q : ℝ) (f : Finset V) (J1 J2 : Set (V × ℝ)), 0 < Q → Closed CL s → CL.Finite →
    (∀ P : Finset V, f ⊆ P → P.card + 2 = s → ¬ (LV CL P).encard ≤ 4 → TurnedOnce CL φ Q P) →
    IsWindow CL s φ Q f J1 J2 → (∃ C ∈ CL, f ⊆ C ∧ ∀ v ∈ C, v ∉ f → v ∈ WSet φ Q J1 J2) → PureOn CL f (WSet φ Q J1 J2)

section Rows

attribute [local instance] CLSTAB.ordV F16.AtomOf.linearOrder F16.CPFVtx.linearOrder XiVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-- the label complex of a regular row is a closed pseudomanifold with flip-connected links; each facet has `s` labels, `2 s` the real dimension of the fixed space of the row (`closed_size`) -/
def ClosedRows : Prop :=
  ∀ (Q : CoxFactor) (j : ℕ) (u : Q.G), RegularRow Q j u → ∃ s, 2 * s = Module.finrank ℝ (ROTCM.rowFix Q.chi {(j, u)}) ∧ Closed (facets (Lam Q.cs Q.chi j) : Set (Finset (AtomOf (Q.B →₀ ℝ)))) s

/-- the windows theorem for the regular rows, with the turning of the link polygons as a hypothesis (`regular_windows`) -/
def RowWindows : Prop :=
  ∀ (Q : CoxFactor) (j : ℕ) (u : Q.G), RegularRow Q j u → ∀ (φ : AtomOf (Q.B →₀ ℝ) → ℝ) (q : ℝ), 0 < q →
    ∃ n, (∀ C ∈ facets (Lam Q.cs Q.chi j), C.card = n) ∧ ∀ f : Finset (AtomOf (Q.B →₀ ℝ)),
      (∀ P : Finset (AtomOf (Q.B →₀ ℝ)), f ⊆ P → P.card + 2 = n → ¬ (LV (facets (Lam Q.cs Q.chi j) : Set (Finset (AtomOf (Q.B →₀ ℝ)))) P).encard ≤ 4 →
        TurnedOnce (facets (Lam Q.cs Q.chi j) : Set (Finset (AtomOf (Q.B →₀ ℝ)))) φ q P) →
      ∀ J1 J2, IsWindow (facets (Lam Q.cs Q.chi j) : Set (Finset (AtomOf (Q.B →₀ ℝ)))) n φ q f J1 J2 →
        (∃ C ∈ facets (Lam Q.cs Q.chi j), f ⊆ C ∧ ∀ v ∈ C, v ∉ f → v ∈ WSet φ q J1 J2) →
        PureOn (facets (Lam Q.cs Q.chi j) : Set (Finset (AtomOf (Q.B →₀ ℝ)))) f (WSet φ q J1 J2)

/-- for each `j` with `h + 2` a divisor of `2 j` the facets are closed, each facet is a full cluster, and time turns each link polygon with five or more vertices once, strictly
(`real_turned_all`) -/
def RealTurned : Prop :=
  ∀ (Q : CoxFactor) (j : ℕ), (Q.chi.order + 2) ∣ 2 * j →
    ∃ n, Closed (facets (Lam Q.cs Q.chi j) : Set (Finset (AtomOf (Q.B →₀ ℝ)))) n ∧ (∀ F ∈ facets (Lam Q.cs Q.chi j), IsCluster Q.chi (F.biUnion AtomOf.val)) ∧
      ∀ φ : AtomOf (Q.B →₀ ℝ) → ℝ, (∀ O ∈ verts (Lam Q.cs Q.chi j), ∀ a ∈ O.val, φ O = levIdx Q.chi a) → ∀ P : Finset (AtomOf (Q.B →₀ ℝ)), P.card + 2 = n →
        ¬ (LV (facets (Lam Q.cs Q.chi j) : Set (Finset (AtomOf (Q.B →₀ ℝ)))) P).encard ≤ 4 → TurnedOnce (facets (Lam Q.cs Q.chi j) : Set (Finset (AtomOf (Q.B →₀ ℝ)))) φ ((Q.chi.order : ℝ) + 2) P

/-- sentence (P) for each regular row at a real eigenvalue, with no hypothesis on the polygons (`real_windows`) -/
def RealWindows : Prop :=
  ∀ (Q : CoxFactor) (j : ℕ) (u : Q.G), RegularRow Q j u → (Q.chi.order + 2) ∣ 2 * j → ∀ φ : AtomOf (Q.B →₀ ℝ) → ℝ, (∀ O ∈ verts (Lam Q.cs Q.chi j), ∀ a ∈ O.val, φ O = levIdx Q.chi a) →
    ∃ s, 2 * s = Module.finrank ℝ (ROTCM.rowFix Q.chi {(j, u)}) ∧ (∀ C ∈ facets (Lam Q.cs Q.chi j), C.card = s) ∧ ∀ (f : Finset (AtomOf (Q.B →₀ ℝ))) (J1 J2 : Set (AtomOf (Q.B →₀ ℝ) × ℝ)),
      IsWindow (facets (Lam Q.cs Q.chi j) : Set (Finset (AtomOf (Q.B →₀ ℝ)))) s φ ((Q.chi.order : ℝ) + 2) f J1 J2 →
        (∃ C ∈ facets (Lam Q.cs Q.chi j), f ⊆ C ∧ ∀ v ∈ C, v ∉ f → v ∈ WSet φ ((Q.chi.order : ℝ) + 2) J1 J2) →
        PureOn (facets (Lam Q.cs Q.chi j) : Set (Finset (AtomOf (Q.B →₀ ℝ)))) f (WSet φ ((Q.chi.order : ℝ) + 2) J1 J2)

/-- orbits that lie pairwise in common faces of `Lam(j)` form a face (`lam_flag`) -/
def FlagRows : Prop :=
  ∀ (Q : CoxFactor) (j : ℕ) (σ : Finset (AtomOf (Q.B →₀ ℝ))), (∀ O ∈ σ, ∀ O' ∈ σ, ({O, O'} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j) → σ ∈ Lam Q.cs Q.chi j

/-- at a real eigenvalue each one-to-one order of the labels that follows the time from a cut `c` has the exchange rule (`real_exchange`) -/
def RealExchange : Prop :=
  ∀ (Q : CoxFactor) (j : ℕ) (u : Q.G), RegularRow Q j u → (Q.chi.order + 2) ∣ 2 * j → ∀ τ : {O // O ∈ verts (Lam Q.cs Q.chi j)} → ℕ, (∀ O, ∀ a ∈ O.1.val, τ O = levIdx Q.chi a) →
    ∀ c : ℕ, c ≤ Q.chi.order + 2 → ∀ rk : {O // O ∈ verts (Lam Q.cs Q.chi j)} → ℕ, (∀ a b, rk a = rk b → a = b) →
    (∀ x y, (τ x + (Q.chi.order + 2) - c) % (Q.chi.order + 2) < (τ y + (Q.chi.order + 2) - c) % (Q.chi.order + 2) → rk x < rk y) →
    SlantClass.Exchange (fun x y => x ≠ y ∧ ({x.1, y.1} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j) rk

/-- with the exchange rule the base of the link of each face is one cluster of this link (`base_one_cluster`) -/
def BaseCluster : Prop :=
  ∀ (Q : CoxFactor) (j : ℕ) (u : Q.G), RegularRow Q j u → ∀ rk : {O // O ∈ verts (Lam Q.cs Q.chi j)} → ℕ, (∀ a b, rk a = rk b → a = b) →
    SlantClass.Exchange (fun x y => x ≠ y ∧ ({x.1, y.1} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j) rk → ∀ σ : Finset {O // O ∈ verts (Lam Q.cs Q.chi j)},
    SlantClass.Clique (fun x y => x ≠ y ∧ ({x.1, y.1} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j) σ →
    ∃ D : Finset {O // O ∈ verts (Lam Q.cs Q.chi j)}, Disjoint σ D ∧
      (∀ x, x ∈ SlantClass.flagBase (fun x y => x ≠ y ∧ ({x.1, y.1} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j) rk σ ↔ x ∈ D) ∧
      (σ ∪ D).map (Function.Embedding.subtype _) ∈ facets (Lam Q.cs Q.chi j)

/-- the label complex of a regular row at a real eigenvalue is vertex decomposable, and it is so in the order of time, from each cut and with equal times in any order: at each step the last
label that is not a cone point goes away, where "last" is read with the time or against the time (`real_vdin`) -/
def RealVD : Prop :=
  ∀ (Q : CoxFactor) (j : ℕ) (u : Q.G), RegularRow Q j u → (Q.chi.order + 2) ∣ 2 * j →
    ∃ n, (∀ C ∈ facets (Lam Q.cs Q.chi j), C.card = n) ∧ SlantClass.VD n {s : Finset {O // O ∈ verts (Lam Q.cs Q.chi j)} |
      SlantClass.Clique (fun x y => x ≠ y ∧ ({x.1, y.1} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j) s} ∧
      ∀ τ : {O // O ∈ verts (Lam Q.cs Q.chi j)} → ℕ, (∀ O, ∀ a ∈ O.1.val, τ O = levIdx Q.chi a) → ∀ c : ℕ, c ≤ Q.chi.order + 2 →
        ∀ rk : {O // O ∈ verts (Lam Q.cs Q.chi j)} → ℕ, (∀ a b, rk a = rk b → a = b) →
        ((∀ x y, (τ x + (Q.chi.order + 2) - c) % (Q.chi.order + 2) < (τ y + (Q.chi.order + 2) - c) % (Q.chi.order + 2) → rk x < rk y) ∨
          ∀ x y, (τ x + (Q.chi.order + 2) - c) % (Q.chi.order + 2) < (τ y + (Q.chi.order + 2) - c) % (Q.chi.order + 2) → rk y < rk x) →
        VDIn rk n {s : Finset {O // O ∈ verts (Lam Q.cs Q.chi j)} | SlantClass.Clique (fun x y => x ≠ y ∧ ({x.1, y.1} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j) s}

/-- the straight sectors. The labels of the link of a face `f` with a time in `[c, c + w)`, `0 ≤ w ≤ h + 2`, give a pure complex, if they hold a cluster of the link (`real_sectors`) -/
def RealSectors : Prop :=
  ∀ (Q : CoxFactor) (j : ℕ) (u : Q.G), RegularRow Q j u → (Q.chi.order + 2) ∣ 2 * j → ∀ φ : AtomOf (Q.B →₀ ℝ) → ℝ, (∀ O ∈ verts (Lam Q.cs Q.chi j), ∀ a ∈ O.val, φ O = levIdx Q.chi a) →
    ∀ (f : Finset (AtomOf (Q.B →₀ ℝ))) (c w : ℝ), 0 ≤ w → w ≤ (Q.chi.order : ℝ) + 2 →
      (∃ C ∈ facets (Lam Q.cs Q.chi j), f ⊆ C ∧ ∀ v ∈ C, v ∉ f → ∃ p, IsLift φ ((Q.chi.order : ℝ) + 2) v p ∧ c ≤ p ∧ p < c + w) →
      PureOn (facets (Lam Q.cs Q.chi j) : Set (Finset (AtomOf (Q.B →₀ ℝ)))) f {v | ∃ p, IsLift φ ((Q.chi.order : ℝ) + 2) v p ∧ c ≤ p ∧ p < c + w}

/-- the range is not empty. -/
def RealRows : Prop :=
  ∀ Q : CoxFactor, RegularRow Q 0 1 ∧ ∀ j : ℕ, (Q.chi.order + 2) ∣ 2 * j → ∃ u, RegularRow Q j u

/-- the times. The time of a label is in `0, ..., h + 1`; `R^j` raises it by `2 j` modulo `h + 2`; if `h + 2` divides `2 j`, then `R^j` keeps the times and all labels of an orbit have one time
(`orbit_time`) -/
def RowTimes : Prop :=
  ∀ (Q : CoxFactor) (j : ℕ), (∀ a ∈ aPos Q.cs, levIdx Q.chi a ≤ Q.chi.order + 1 ∧ levIdx Q.chi ((Rphi Q.chi)^[j] a) = (levIdx Q.chi a + 2 * j) % (Q.chi.order + 2)) ∧
    ((Q.chi.order + 2) ∣ 2 * j → ∀ O ∈ verts (Lam Q.cs Q.chi j), O.val.Nonempty ∧ (∀ a ∈ O.val, a ∈ aPos Q.cs) ∧ ∃ t, ∀ a ∈ O.val, levIdx Q.chi a = t)

/-- the order of time is a slant system, on `Lam(j)` (each label is its own label) and on each complex `K` with labels in `Lam(j)`, the labels of a face pairwise compatible (`real_slant`) -/
def RealSlant.{x} : Prop :=
  ∀ (Q : CoxFactor) (j : ℕ) (u : Q.G), RegularRow Q j u → (Q.chi.order + 2) ∣ 2 * j → ∀ τ : {O // O ∈ verts (Lam Q.cs Q.chi j)} → ℕ, (∀ O, ∀ a ∈ O.1.val, τ O = levIdx Q.chi a) →
    ∀ c : ℕ, c ≤ Q.chi.order + 2 → ∀ rk : {O // O ∈ verts (Lam Q.cs Q.chi j)} → ℕ, (∀ a b, rk a = rk b → a = b) →
    (∀ x y, (τ x + (Q.chi.order + 2) - c) % (Q.chi.order + 2) < (τ y + (Q.chi.order + 2) - c) % (Q.chi.order + 2) → rk x < rk y) →
    ∀ (α : Type x) [DecidableEq α] (K : Set (Finset α)) (lab : α → {O // O ∈ verts (Lam Q.cs Q.chi j)}),
      (∀ σ ∈ SlantClass.Labs K lab, SlantClass.Clique (fun x y => x ≠ y ∧ ({x.1, y.1} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j) σ) →
      ∃ S : SlantClass.SlantSystem K lab,
        (∀ σ z x, S.lt σ z x ↔ rk z < rk x ∧ x ∉ SlantClass.flagBase (fun x y => x ≠ y ∧ ({x.1, y.1} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j) rk σ) ∧
        ∀ σ, S.B σ = SlantClass.flagBase (fun x y => x ≠ y ∧ ({x.1, y.1} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j) rk σ

/-- for every regular row, each one-to-one order with the exchange rule is an order of vertex decomposition of `Lam(j)`, the last label that is not a cone point first (`exchange_vdin`) -/
def ExchangeVD : Prop :=
  ∀ (Q : CoxFactor) (j : ℕ) (u : Q.G), RegularRow Q j u → ∃ n, (∀ C ∈ facets (Lam Q.cs Q.chi j), C.card = n) ∧ ∀ rk : {O // O ∈ verts (Lam Q.cs Q.chi j)} → ℕ, (∀ a b, rk a = rk b → a = b) →
    SlantClass.Exchange (fun x y => x ≠ y ∧ ({x.1, y.1} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j) rk →
      VDIn rk n {s : Finset {O // O ∈ verts (Lam Q.cs Q.chi j)} | SlantClass.Clique (fun x y => x ≠ y ∧ ({x.1, y.1} : Finset (AtomOf (Q.B →₀ ℝ))) ∈ Lam Q.cs Q.chi j) s}

end Rows

/-- the fifteen clauses -/
def UNIT_L85WIN.{v, w, x} : Prop :=
  RankTwo.{v} ∧ Windows.{w} ∧ ClosedRows ∧ RowWindows ∧ RealTurned ∧ RealWindows ∧ FlagRows ∧ RealExchange ∧ BaseCluster ∧ RealVD ∧ RealSectors ∧ RealRows ∧ RowTimes ∧ RealSlant.{x} ∧ ExchangeVD

theorem rankTwo.{v} : RankTwo.{v} := fun _ _ _ _ _ hM hr f h => pure_of_rank_two hM hr f h

theorem windows.{v} : Windows.{v} := fun _ _ _ _ _ _ _ _ _ hQ hM hfin hT hw hC => windows_pure hQ hM hfin hT hw hC

theorem closedRows : ClosedRows := fun Q j u h => closed_size Q j u h

theorem rowWindows : RowWindows := fun Q j u h φ _ hq => regular_windows Q j u h φ hq

theorem realTurned : RealTurned := fun Q _ hreal => real_turned_all Q hreal

theorem realWindows : RealWindows := fun Q j u h hreal φ hφ => real_windows Q j u h hreal φ hφ

theorem flagRows : FlagRows := fun Q j _ h => lam_flag Q j h

theorem realExchange : RealExchange := fun Q j u h hreal τ hτ c hc rk hinj hrk => real_exchange Q j u h hreal τ hτ c hc rk hinj hrk

theorem baseCluster : BaseCluster := fun Q j u h rk hinj hex σ hσ => base_one_cluster Q j u h rk hinj hex σ hσ

theorem realVD : RealVD := fun Q j u h hreal => real_vdin Q j u h hreal

theorem realSectors : RealSectors := fun Q j u h hreal φ hφ f c w hw0 hw hC => real_sectors Q j u h hreal φ hφ f c w hw0 hw hC

theorem realRows : RealRows := fun Q => ⟨regular_one Q, fun _ hreal => real_row_exists Q hreal⟩

theorem rowTimes : RowTimes := fun Q j => orbit_time Q j

theorem realSlant.{x} : RealSlant.{x} := fun Q j u h hreal τ hτ c hc rk hinj hrk _ _ K lab hK => real_slant Q j u h hreal τ hτ c hc rk hinj hrk K lab hK

theorem exchangeVD : ExchangeVD := fun Q j u h => exchange_vdin Q j u h

/-- no hypothesis and no cited theorem -/
theorem unitProof_L85WIN.{v, w, x} : UNIT_L85WIN.{v, w, x} :=
  ⟨rankTwo, windows, closedRows, rowWindows, realTurned, realWindows, flagRows, realExchange, baseCluster, realVD, realSectors, realRows, rowTimes, realSlant, exchangeVD⟩

end L85WIN
