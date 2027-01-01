/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base025.Forest
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F36

namespace BallChainAuxTree

open SimpleGraph

section Tree

variable {V : Type*} {G : SimpleGraph V}

/-- along a geodesic walk `p` from `s` to
`t` (length `d(s, t)`): `d(s, v_j) = j` and `d(v_j, t) = d - j`. -/
theorem dist_getVert (hconn : G.Connected) {s t : V} (p : G.Walk s t)
    (hlen : p.length = G.dist s t) {j : ℕ} (hj : j ≤ p.length) :
    G.dist s (p.getVert j) = j ∧ G.dist (p.getVert j) t = p.length - j := by
  have h1 : G.dist s (p.getVert j) ≤ j :=
    (SimpleGraph.dist_le (p.take j)).trans (by rw [SimpleGraph.Walk.take_length]; exact inf_le_left)
  have h2 : G.dist (p.getVert j) t ≤ p.length - j :=
    (SimpleGraph.dist_le (p.drop j)).trans (by rw [SimpleGraph.Walk.drop_length])
  have h3 : G.dist s t ≤ G.dist s (p.getVert j) + G.dist (p.getVert j) t := hconn.dist_triangle
  omega

/-- `d(x, v) ≤ d(x, u) + 1` for an edge `u ~ v` of the connected graph `G`. -/
theorem dist_le_succ_of_adj (hconn : G.Connected) (x : V) {u v : V} (huv : G.Adj u v) :
    G.dist x v ≤ G.dist x u + 1 := by
  have h : G.dist x v ≤ G.dist x u + G.dist u v := hconn.dist_triangle
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr huv] at h
  exact h

/-- for a proper 2-colouring `col` of the connected
graph `G` and an edge `u ~ v`, `d(x, u) ≠ d(x, v)`. -/
theorem dist_ne_of_adj (hconn : G.Connected) (col : V → Bool)
    (hcol : ∀ u v : V, G.Adj u v → col u ≠ col v) (x : V) {u v : V} (huv : G.Adj u v) :
    G.dist x u ≠ G.dist x v := by
  have hu := F25.Forest.colour_eq_iff_even_dist col hcol (hconn.preconnected x u)
  have hv := F25.Forest.colour_eq_iff_even_dist col hcol (hconn.preconnected x v)
  intro heq
  rw [heq] at hu
  have key : (col u = col x) ↔ (col v = col x) := hu.trans hv.symm
  have hne := hcol u v huv
  revert key hne
  generalize col u = a1
  generalize col v = a2
  generalize col x = a3
  cases a1 <;> cases a2 <;> cases a3 <;> decide

/-- One step along an edge changes `d(x, ·)` by exactly one. -/
theorem dist_step (hconn : G.Connected) (col : V → Bool) (hcol : ∀ u v : V, G.Adj u v → col u ≠ col v)
    (x : V) {u v : V} (huv : G.Adj u v) :
    G.dist x v = G.dist x u + 1 ∨ G.dist x v + 1 = G.dist x u := by
  have h1 := dist_le_succ_of_adj hconn x huv
  have h2 := dist_le_succ_of_adj hconn x huv.symm
  have h3 := dist_ne_of_adj hconn col hcol x huv
  omega

/-- Distances between two vertices of a geodesic walk: `d(v_a, v_b) = b - a` for `a ≤ b`. -/
theorem dist_getVert_getVert (hconn : G.Connected) {u v : V} (p : G.Walk u v)
    (hp : p.length = G.dist u v) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length) :
    G.dist (p.getVert a) (p.getVert b) = b - a := by
  have hlow : b - a ≤ G.dist (p.getVert a) (p.getVert b) := by
    have h1 := (dist_getVert hconn p hp hb).1
    have h2 := (dist_getVert hconn p hp (le_trans hab hb)).1
    have h3 : G.dist u (p.getVert b) ≤ G.dist u (p.getVert a) + G.dist (p.getVert a) (p.getVert b) :=
      hconn.dist_triangle
    omega
  have hup : ∀ n, a + n ≤ p.length → G.dist (p.getVert a) (p.getVert (a + n)) ≤ n := by
    intro n
    induction n with
    | zero =>
      intro _
      have h0 : G.dist (p.getVert a) (p.getVert (a + 0)) = 0 := by
        rw [Nat.add_zero, SimpleGraph.dist_self]
      omega
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have hadj : G.Adj (p.getVert (a + n)) (p.getVert (a + n + 1)) := p.adj_getVert_succ (by omega)
      have h2 := dist_le_succ_of_adj hconn (p.getVert a) hadj
      have h3 : a + (n + 1) = a + n + 1 := by omega
      rw [h3]
      omega
  have h := hup (b - a) (by omega)
  have h4 : a + (b - a) = b := by omega
  rw [h4] at h
  omega

/-- in a connected forest with a proper 2-colouring, along a geodesic walk `p` the distance from any vertex
`x` falls by one per step up to an index `m` and then rises by one per step. -/
theorem gate (hconn : G.Connected) (hacyc : G.IsAcyclic) (col : V → Bool)
    (hcol : ∀ u v : V, G.Adj u v → col u ≠ col v) {u v : V} (p : G.Walk u v)
    (hp : p.length = G.dist u v) (x : V) :
    ∃ m ≤ p.length, (∀ a ≤ m, G.dist x (p.getVert a) = G.dist x (p.getVert m) + (m - a)) ∧
      ∀ a, m ≤ a → a ≤ p.length → G.dist x (p.getVert a) = G.dist x (p.getVert m) + (a - m) := by
  classical
  have hstep : ∀ a < p.length, G.dist x (p.getVert (a + 1)) = G.dist x (p.getVert a) + 1 ∨
      G.dist x (p.getVert (a + 1)) + 1 = G.dist x (p.getVert a) := fun a ha =>
    dist_step hconn col hcol x (p.adj_getVert_succ ha)
  -- no interior peak: two predecessors of one vertex would be equal
  have hpeak : ∀ a, a + 1 + 1 ≤ p.length →
      G.dist x (p.getVert a) + 1 = G.dist x (p.getVert (a + 1)) →
      G.dist x (p.getVert (a + 1 + 1)) + 1 = G.dist x (p.getVert (a + 1)) → False := by
    intro a ha h1 h2
    have hadj1 : G.Adj (p.getVert a) (p.getVert (a + 1)) := p.adj_getVert_succ (by omega)
    have hadj2 : G.Adj (p.getVert (a + 1 + 1)) (p.getVert (a + 1)) :=
      (p.adj_getVert_succ (i := a + 1) (by omega)).symm
    have heq : p.getVert a = p.getVert (a + 1 + 1) :=
      F25.Forest.eq_of_pred hacyc (hconn.preconnected x (p.getVert (a + 1))) hadj1 hadj2 h1 h2
    have e1 := (dist_getVert hconn p hp (j := a) (by omega)).1
    have e2 := (dist_getVert hconn p hp (j := a + 1 + 1) (by omega)).1
    rw [heq] at e1
    omega
  -- an up-step is followed by an up-step
  have hprop : ∀ a, a + 1 + 1 ≤ p.length →
      G.dist x (p.getVert (a + 1)) = G.dist x (p.getVert a) + 1 →
      G.dist x (p.getVert (a + 1 + 1)) = G.dist x (p.getVert (a + 1)) + 1 := by
    intro a ha hup
    rcases hstep (a + 1) (by omega) with h | h
    · exact h
    · exact (hpeak a ha (by omega) h).elim
  -- `m`: the first up-step (or the end)
  have hex : ∃ a, p.length ≤ a ∨ G.dist x (p.getVert (a + 1)) = G.dist x (p.getVert a) + 1 :=
    ⟨p.length, Or.inl le_rfl⟩
  obtain ⟨m, hmdef⟩ : ∃ m, m = Nat.find hex := ⟨_, rfl⟩
  have hmspec : p.length ≤ m ∨ G.dist x (p.getVert (m + 1)) = G.dist x (p.getVert m) + 1 := by
    rw [hmdef]; exact Nat.find_spec hex
  have hmmin : ∀ a < m, ¬ (p.length ≤ a ∨ G.dist x (p.getVert (a + 1)) = G.dist x (p.getVert a) + 1) := by
    intro a ha
    rw [hmdef] at ha
    exact Nat.find_min hex ha
  have hmle : m ≤ p.length := by
    rw [hmdef]; exact Nat.find_min' hex (Or.inl le_rfl)
  have hdownstep : ∀ a < m, G.dist x (p.getVert (a + 1)) + 1 = G.dist x (p.getVert a) := by
    intro a ha
    have h := hmmin a ha
    rw [not_or] at h
    obtain ⟨h1, h2⟩ := h
    rcases hstep a (by omega) with h' | h'
    · exact absurd h' h2
    · exact h'
  have hupstep : ∀ n, m + n < p.length →
      G.dist x (p.getVert (m + n + 1)) = G.dist x (p.getVert (m + n)) + 1 := by
    intro n
    induction n with
    | zero =>
      intro hn
      rw [Nat.add_zero]
      rcases hmspec with h | h
      · omega
      · exact h
    | succ n ih =>
      intro hn
      have h := ih (by omega)
      have h' := hprop (m + n) (by omega) h
      have e : m + (n + 1) = m + n + 1 := by omega
      rw [e]
      exact h'
  have hdownf : ∀ n, n ≤ m → G.dist x (p.getVert (m - n)) = G.dist x (p.getVert m) + n := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [Nat.sub_zero, Nat.add_zero]
    | succ n ih =>
      intro hn
      have h := ih (by omega)
      have hs := hdownstep (m - (n + 1)) (by omega)
      have e : m - (n + 1) + 1 = m - n := by omega
      rw [e] at hs
      omega
  have hupf : ∀ n, m + n ≤ p.length → G.dist x (p.getVert (m + n)) = G.dist x (p.getVert m) + n := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [Nat.add_zero, Nat.add_zero]
    | succ n ih =>
      intro hn
      have h := ih (by omega)
      have hs := hupstep n (by omega)
      have e : m + (n + 1) = m + n + 1 := by omega
      rw [e]
      omega
  refine ⟨m, hmle, ?_, ?_⟩
  · intro a ha
    have h := hdownf (m - a) (by omega)
    have e : m - (m - a) = a := by omega
    rw [e] at h
    exact h
  · intro a ha1 ha2
    have h := hupf (a - m) (by omega)
    have e : m + (a - m) = a := by omega
    rw [e] at h
    exact h

theorem getVert_of_between (hconn : G.Connected) (hacyc : G.IsAcyclic) {u v : V} (p : G.Walk u v)
    (hp : p.length = G.dist u v) {y : V} (hy : G.dist u y + G.dist y v = G.dist u v) :
    p.getVert (G.dist u y) = y := by
  have hpath : p.IsPath := SimpleGraph.Walk.isPath_of_length_eq_dist p hp
  obtain ⟨q1, -, hq1l⟩ := hconn.exists_path_of_dist u y
  obtain ⟨q2, -, hq2l⟩ := hconn.exists_path_of_dist y v
  have hq : (q1.append q2).IsPath :=
    SimpleGraph.Walk.isPath_of_length_eq_dist _
      (by rw [SimpleGraph.Walk.length_append, hq1l, hq2l, hy])
  have heq : q1.append q2 = p :=
    congrArg Subtype.val ((hacyc.subsingleton_path u v).elim ⟨_, hq⟩ ⟨p, hpath⟩)
  have hmem : y ∈ p.support := by
    rw [← heq, SimpleGraph.Walk.mem_support_append_iff]
    exact Or.inl q1.end_mem_support
  obtain ⟨n, hn, hnle⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hmem
  have hd := (dist_getVert hconn p hp hnle).1
  rw [hn] at hd
  rw [hd]
  exact hn

/-- Beyond `s` is inherited along a geodesic from `s`: `d(x, t) = d(x, s) + d(s, t)` and `y` between `s` and `x`
give `d(y, t) = d(y, s) + d(s, t)` (triangle inequalities). -/
theorem beyond_of_between (hconn : G.Connected) {s t x y : V}
    (hx : G.dist x t = G.dist x s + G.dist s t) (hy : G.dist s y + G.dist y x = G.dist s x) :
    G.dist y t = G.dist y s + G.dist s t := by
  have h1 : G.dist y t ≤ G.dist y s + G.dist s t := hconn.dist_triangle
  have h2 : G.dist x t ≤ G.dist x y + G.dist y t := hconn.dist_triangle
  have c1 : G.dist x s = G.dist s x := SimpleGraph.dist_comm
  have c2 : G.dist y s = G.dist s y := SimpleGraph.dist_comm
  have c3 : G.dist x y = G.dist y x := SimpleGraph.dist_comm
  omega

/-- For `x` beyond `s` and `y` on `[s, t]`: `d(x, y) = d(x, s) + d(s, y)` (triangle inequalities). -/
theorem dist_beyond_path (hconn : G.Connected) {s t x y : V}
    (hx : G.dist x t = G.dist x s + G.dist s t) (hy : G.dist s y + G.dist y t = G.dist s t) :
    G.dist x y = G.dist x s + G.dist s y := by
  have h1 : G.dist x y ≤ G.dist x s + G.dist s y := hconn.dist_triangle
  have h2 : G.dist x t ≤ G.dist x y + G.dist y t := hconn.dist_triangle
  omega

/-- A vertex at distance `k + 1` from `b` has a neighbour at distance `k` from `b`, between `b` and it. -/
theorem exists_pred (hconn : G.Connected) {b y : V} {k : ℕ} (h : G.dist b y = k + 1) :
    ∃ π, G.Adj π y ∧ G.dist b π = k ∧ G.dist b π + G.dist π y = G.dist b y := by
  obtain ⟨g, -, hg⟩ := hconn.exists_path_of_dist b y
  have hk : k < g.length := by omega
  have hadj : G.Adj (g.getVert k) (g.getVert (k + 1)) := g.adj_getVert_succ hk
  have hlast : g.getVert (k + 1) = y := by
    have e : k + 1 = g.length := by omega
    rw [e, SimpleGraph.Walk.getVert_length]
  rw [hlast] at hadj
  have hd := dist_getVert hconn g hg (j := k) (by omega)
  refine ⟨g.getVert k, hadj, hd.1, ?_⟩
  rw [hd.1, hd.2]
  omega

/-- For the joined data of a ball: a vertex beyond `s` in the ball is at distance at most `l` from `s`. -/
theorem beyond_le (hconn : G.Connected) {s t : V} {l : ℕ} (Bl P : Finset V)
    (hP : ∀ x, x ∈ P ↔ G.dist s x + G.dist x t = G.dist s t)
    (hBl : ∀ x, x ∈ Bl ↔ ∃ q ∈ P, G.dist q x ≤ l) (x : V) (hx : x ∈ Bl)
    (hbx : G.dist x t = G.dist x s + G.dist s t) : G.dist s x ≤ l := by
  obtain ⟨q, hq, hqx⟩ := (hBl x).mp hx
  have h1 := dist_beyond_path hconn hbx ((hP q).mp hq)
  have c1 : G.dist x s = G.dist s x := SimpleGraph.dist_comm
  have c2 : G.dist x q = G.dist q x := SimpleGraph.dist_comm
  omega

/-- in a connected forest, for `x` beyond `s` and `z` beyond `t` (`s ≠ t`): -/
theorem dist_join (hconn : G.Connected) (hacyc : G.IsAcyclic) (col : V → Bool)
    (hcol : ∀ u v : V, G.Adj u v → col u ≠ col v) {s t x z : V} (hD : G.dist s t ≠ 0)
    (hx : G.dist x t = G.dist x s + G.dist s t) (hz : G.dist z s = G.dist z t + G.dist s t) :
    G.dist x z = G.dist x s + G.dist s t + G.dist t z := by
  obtain ⟨g, -, hg⟩ := hconn.exists_path_of_dist x t
  have hs : g.getVert (G.dist x s) = s := getVert_of_between hconn hacyc g hg hx.symm
  have ht : g.getVert (G.dist x s + G.dist s t) = t := by
    rw [← hx, ← hg, SimpleGraph.Walk.getVert_length]
  obtain ⟨m, hm, hdown, hup⟩ := gate hconn hacyc col hcol g hg z
  have e0 := hdown 0 (Nat.zero_le _)
  rw [SimpleGraph.Walk.getVert_zero] at e0
  have eT := hup (G.dist x s + G.dist s t) (by omega) (by omega)
  rw [ht] at eT
  have c1 : G.dist x z = G.dist z x := SimpleGraph.dist_comm
  have c2 : G.dist t z = G.dist z t := SimpleGraph.dist_comm
  by_cases hkm : G.dist x s ≤ m
  · have eS := hdown (G.dist x s) hkm
    rw [hs] at eS
    omega
  · have eS := hup (G.dist x s) (by omega) (by omega)
    rw [hs] at eS
    omega

/-- an interior gate
vertex would have its two path neighbours and the first step towards `x` as ball neighbours. -/
theorem beyond_or_beyond (hconn : G.Connected) (hacyc : G.IsAcyclic) (col : V → Bool)
    (hcol : ∀ u v : V, G.Adj u v → col u ≠ col v) {s t : V} {l : ℕ} (hl : 1 ≤ l) (Bl P : Finset V)
    (hP : ∀ x, x ∈ P ↔ G.dist s x + G.dist x t = G.dist s t)
    (hBl : ∀ x, x ∈ Bl ↔ ∃ q ∈ P, G.dist q x ≤ l)
    (hdeg3 : ∀ x ∈ Bl, ∀ a ∈ Bl, ∀ b ∈ Bl, ∀ c ∈ Bl, G.Adj x a → G.Adj x b → G.Adj x c →
      a ≠ b → a ≠ c → b ≠ c → False)
    (x : V) (hx : x ∉ P) :
    G.dist x t = G.dist x s + G.dist s t ∨ G.dist x s = G.dist x t + G.dist s t := by
  obtain ⟨p, -, hp⟩ := hconn.exists_path_of_dist s t
  obtain ⟨m, hm, hdown, hup⟩ := gate hconn hacyc col hcol p hp x
  have e0 := hdown 0 (Nat.zero_le _)
  rw [SimpleGraph.Walk.getVert_zero] at e0
  have eD := hup p.length hm le_rfl
  rw [SimpleGraph.Walk.getVert_length] at eD
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · left
    omega
  · rcases Nat.lt_or_ge m p.length with hmD | hmD
    · exfalso
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have inP : ∀ y ∈ P, y ∈ Bl := fun y hy =>
        (hBl y).mpr ⟨y, hy, by rw [SimpleGraph.dist_self]; omega⟩
      have hqP : p.getVert (m' + 1) ∈ P := by
        rw [hP]
        have hd := dist_getVert hconn p hp (j := m' + 1) (by omega)
        rw [hd.1, hd.2]
        omega
      have hn1P : p.getVert m' ∈ P := by
        rw [hP]
        have hd := dist_getVert hconn p hp (j := m') (by omega)
        rw [hd.1, hd.2]
        omega
      have hn2P : p.getVert (m' + 1 + 1) ∈ P := by
        rw [hP]
        have hd := dist_getVert hconn p hp (j := m' + 1 + 1) (by omega)
        rw [hd.1, hd.2]
        omega
      have hadj1 : G.Adj (p.getVert (m' + 1)) (p.getVert m') :=
        (p.adj_getVert_succ (i := m') (by omega)).symm
      have hadj2 : G.Adj (p.getVert (m' + 1)) (p.getVert (m' + 1 + 1)) := p.adj_getVert_succ (by omega)
      have f1 := hdown m' (by omega)
      have f2 := hup (m' + 1 + 1) (by omega) (by omega)
      have hxq : x ≠ p.getVert (m' + 1) := by
        intro h
        apply hx
        rw [h]
        exact hqP
      have hfq : G.dist x (p.getVert (m' + 1)) ≠ 0 := fun h => hxq ((hconn.dist_eq_zero_iff).mp h)
      have hxq' : G.dist x (p.getVert (m' + 1)) = (G.dist x (p.getVert (m' + 1)) - 1) + 1 := by omega
      obtain ⟨u, hu, hud, -⟩ := exists_pred hconn hxq'
      have huB : u ∈ Bl := (hBl u).mpr ⟨p.getVert (m' + 1), hqP, by
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hu.symm]; exact hl⟩
      have hn12 : p.getVert m' ≠ p.getVert (m' + 1 + 1) := by
        intro h
        have h1 := (dist_getVert hconn p hp (j := m') (by omega)).1
        have h2 := (dist_getVert hconn p hp (j := m' + 1 + 1) (by omega)).1
        rw [h] at h1
        omega
      have hn1u : p.getVert m' ≠ u := by
        intro h
        rw [h] at f1
        omega
      have hn2u : p.getVert (m' + 1 + 1) ≠ u := by
        intro h
        rw [h] at f2
        omega
      exact hdeg3 _ (inP _ hqP) _ (inP _ hn1P) _ (inP _ hn2P) u huB hadj1 hadj2 hu.symm hn12 hn1u hn2u
    · right
      have hmeq : m = p.length := le_antisymm hm hmD
      omega

/-- T-INJ: if no vertex of the ball has three distinct ball neighbours, two ball vertices beyond `s` at the same
distance from `s` are equal (induction on the distance: their predecessors coincide, and then the common
predecessor, or `s` with the next vertex of `[s, t]`, would have three ball neighbours). -/
theorem side_inj (hconn : G.Connected) {s t : V} (hst : s ≠ t) {l : ℕ} (hl : 1 ≤ l) (Bl P : Finset V)
    (hP : ∀ x, x ∈ P ↔ G.dist s x + G.dist x t = G.dist s t)
    (hBl : ∀ x, x ∈ Bl ↔ ∃ q ∈ P, G.dist q x ≤ l)
    (hdeg3 : ∀ x ∈ Bl, ∀ a ∈ Bl, ∀ b ∈ Bl, ∀ c ∈ Bl, G.Adj x a → G.Adj x b → G.Adj x c →
      a ≠ b → a ≠ c → b ≠ c → False) :
    ∀ k : ℕ, ∀ x x' : V, x ∈ Bl → x' ∈ Bl → x ≠ s → x' ≠ s →
      G.dist x t = G.dist x s + G.dist s t → G.dist x' t = G.dist x' s + G.dist s t →
      G.dist s x = k → G.dist s x' = k → x = x' := by
  have hsP : s ∈ P := (hP s).mpr (by rw [SimpleGraph.dist_self, Nat.zero_add])
  have inball : ∀ y, G.dist s y ≤ l → y ∈ Bl := fun y hy => (hBl y).mpr ⟨s, hsP, hy⟩
  have hD : G.dist s t ≠ 0 := fun h => hst ((hconn.dist_eq_zero_iff).mp h)
  intro k
  induction k with
  | zero =>
    intro x x' _ _ hxs _ _ _ hk _
    exact absurd ((hconn.dist_eq_zero_iff).mp hk).symm hxs
  | succ k ih =>
    intro x x' hx hx' hxs hx's hbx hbx' hk hk'
    by_contra hne
    obtain ⟨π, hπ, hπk, hπb⟩ := exists_pred hconn hk
    obtain ⟨π', hπ', hπ'k, hπ'b⟩ := exists_pred hconn hk'
    have hbπ := beyond_of_between hconn hbx hπb
    have hbπ' := beyond_of_between hconn hbx' hπ'b
    have hlx := beyond_le hconn Bl P hP hBl x hx hbx
    have hlx' := beyond_le hconn Bl P hP hBl x' hx' hbx'
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · -- `k = 0`: both predecessors are `s`; `s` has the ball neighbours `x`, `x'` and the next vertex of `[s, t]`
      subst hk0
      have hπs : π = s := ((hconn.dist_eq_zero_iff).mp hπk).symm
      have hπ's : π' = s := ((hconn.dist_eq_zero_iff).mp hπ'k).symm
      rw [hπs] at hπ
      rw [hπ's] at hπ'
      have c3 : G.dist t s = G.dist s t := SimpleGraph.dist_comm
      have hts : G.dist t s = (G.dist s t - 1) + 1 := by omega
      obtain ⟨g1, hg1, hg1k, hg1b⟩ := exists_pred hconn hts
      have c1 : G.dist s g1 = G.dist g1 s := SimpleGraph.dist_comm
      have c2 : G.dist g1 t = G.dist t g1 := SimpleGraph.dist_comm
      have hg1s : G.dist s g1 = 1 := by
        rw [c1]
        exact SimpleGraph.dist_eq_one_iff_adj.mpr hg1
      have hg1P : G.dist s g1 + G.dist g1 t = G.dist s t := by omega
      have hg1B : g1 ∈ Bl := (hBl g1).mpr ⟨g1, (hP g1).mpr hg1P, by rw [SimpleGraph.dist_self]; omega⟩
      have hxg1 : x ≠ g1 := by
        intro h
        rw [← h] at hg1P
        have c4 : G.dist x s = G.dist s x := SimpleGraph.dist_comm
        omega
      have hx'g1 : x' ≠ g1 := by
        intro h
        rw [← h] at hg1P
        have c4 : G.dist x' s = G.dist s x' := SimpleGraph.dist_comm
        omega
      exact hdeg3 s (inball s (by rw [SimpleGraph.dist_self]; omega)) x hx x' hx' g1 hg1B hπ hπ' hg1.symm
        hne hxg1 hx'g1
    · -- `k ≥ 1`: the predecessors coincide (induction) and have three ball neighbours
      have hπs : π ≠ s := by
        intro h
        rw [h, SimpleGraph.dist_self] at hπk
        omega
      have hπ's : π' ≠ s := by
        intro h
        rw [h, SimpleGraph.dist_self] at hπ'k
        omega
      have hπB : π ∈ Bl := inball π (by omega)
      have hπ'B : π' ∈ Bl := inball π' (by omega)
      have hππ' : π = π' := ih π π' hπB hπ'B hπs hπ's hbπ hbπ' hπk hπ'k
      rw [← hππ'] at hπ'
      have hk1 : G.dist s π = (k - 1) + 1 := by omega
      obtain ⟨ρ, hρ, hρk, -⟩ := exists_pred hconn hk1
      have hρB : ρ ∈ Bl := inball ρ (by omega)
      have hxρ : x ≠ ρ := by
        intro h
        rw [h] at hk
        omega
      have hx'ρ : x' ≠ ρ := by
        intro h
        rw [h] at hk'
        omega
      exact hdeg3 π hπB x hx x' hx' ρ hρB hπ hπ' hρ.symm hne hxρ hx'ρ

/-- A finite set of positive integers that is closed downwards (in `[1, ∞)`) is `[1, its card]`. -/
theorem eq_Icc_of_down (S : Finset ℕ) (h0 : 0 ∉ S)
    (hdown : ∀ k ∈ S, ∀ k', 1 ≤ k' → k' ≤ k → k' ∈ S) : S = Finset.Icc 1 S.card := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Finset.card_empty, Finset.Icc_eq_empty (by omega)]
  · obtain ⟨m, hm⟩ : ∃ m, S.max' hS = m := ⟨_, rfl⟩
    have hmS : m ∈ S := by
      rw [← hm]
      exact S.max'_mem hS
    have hle : ∀ k ∈ S, k ≤ m := fun k hk => le_of_le_of_eq (S.le_max' k hk) hm
    have hEq : S = Finset.Icc 1 m := by
      ext k
      rw [Finset.mem_Icc]
      constructor
      · intro hk
        refine ⟨?_, hle k hk⟩
        rcases Nat.eq_zero_or_pos k with h | h
        · rw [h] at hk
          exact absurd hk h0
        · exact h
      · rintro ⟨h1, h2⟩
        exact hdown m hmS k h1 h2
    rw [hEq, Nat.card_Icc, Nat.add_sub_cancel]

/-- The distances from `s` of the ball vertices beyond `s` are exactly `1, .., i` (`i` their number). -/
theorem side_image (hconn : G.Connected) {s t : V} (hst : s ≠ t) {l : ℕ} (hl : 1 ≤ l) (Bl P : Finset V)
    (hP : ∀ x, x ∈ P ↔ G.dist s x + G.dist x t = G.dist s t)
    (hBl : ∀ x, x ∈ Bl ↔ ∃ q ∈ P, G.dist q x ≤ l)
    (hdeg3 : ∀ x ∈ Bl, ∀ a ∈ Bl, ∀ b ∈ Bl, ∀ c ∈ Bl, G.Adj x a → G.Adj x b → G.Adj x c →
      a ≠ b → a ≠ c → b ≠ c → False)
    (A : Finset V) (hA : ∀ x, x ∈ A ↔ x ∈ Bl ∧ (x ≠ s ∧ G.dist x t = G.dist x s + G.dist s t)) :
    A.image (fun x => G.dist s x) = Finset.Icc 1 A.card := by
  have hinj := side_inj hconn hst hl Bl P hP hBl hdeg3
  have hsP : s ∈ P := (hP s).mpr (by rw [SimpleGraph.dist_self, Nat.zero_add])
  have hcard : (A.image (fun x => G.dist s x)).card = A.card := by
    apply Finset.card_image_of_injOn
    intro x hx x' hx' hxx'
    have h1 := (hA x).mp hx
    have h2 := (hA x').mp hx'
    have hxx'' : G.dist s x' = G.dist s x := hxx'.symm
    exact hinj (G.dist s x) x x' h1.1 h2.1 h1.2.1 h2.2.1 h1.2.2 h2.2.2 rfl hxx''
  rw [← hcard]
  apply eq_Icc_of_down
  · intro h0
    rw [Finset.mem_image] at h0
    obtain ⟨x, hx, hx0⟩ := h0
    have h1 := (hA x).mp hx
    exact h1.2.1 ((hconn.dist_eq_zero_iff).mp hx0).symm
  · intro k hk k' hk'1 hk'k
    rw [Finset.mem_image] at hk ⊢
    obtain ⟨x, hx, hxk⟩ := hk
    have hxk' : G.dist s x = k := hxk
    have h1 := (hA x).mp hx
    have hlx := beyond_le hconn Bl P hP hBl x h1.1 h1.2.2
    obtain ⟨g, -, hg⟩ := hconn.exists_path_of_dist s x
    have hd := dist_getVert hconn g hg (j := k') (by omega)
    have hyb : G.dist (g.getVert k') t = G.dist (g.getVert k') s + G.dist s t :=
      beyond_of_between hconn h1.2.2 (by rw [hd.1, hd.2]; omega)
    have hys : g.getVert k' ≠ s := by
      intro h
      have e := hd.1
      rw [h, SimpleGraph.dist_self] at e
      omega
    have hyB : g.getVert k' ∈ Bl := (hBl _).mpr ⟨s, hsP, by rw [hd.1]; omega⟩
    exact ⟨g.getVert k', (hA _).mpr ⟨hyB, hys, hyb⟩, hd.1⟩

/-- if no vertex of the ball `Bl` (the vertices within
`l ≥ 1` of `[s, t]`, `s ≠ t`) has three distinct ball neighbours, and `i`, `j` are the numbers of ball vertices
beyond `s` and beyond `t`, the ball is the chain `e 0 - .. -/
theorem chain (hconn : G.Connected) (hacyc : G.IsAcyclic) (col : V → Bool)
    (hcol : ∀ u v : V, G.Adj u v → col u ≠ col v) {s t : V} (hst : s ≠ t) {l : ℕ} (hl : 1 ≤ l)
    (Bl P : Finset V) (hP : ∀ x, x ∈ P ↔ G.dist s x + G.dist x t = G.dist s t)
    (hBl : ∀ x, x ∈ Bl ↔ ∃ q ∈ P, G.dist q x ≤ l)
    (hdeg3 : ∀ x ∈ Bl, ∀ a ∈ Bl, ∀ b ∈ Bl, ∀ c ∈ Bl, G.Adj x a → G.Adj x b → G.Adj x c →
      a ≠ b → a ≠ c → b ≠ c → False)
    (i j : ℕ) (A C : Finset V) (hi : A.card = i) (hj : C.card = j)
    (hA : ∀ x, x ∈ A ↔ x ∈ Bl ∧ (x ≠ s ∧ G.dist x t = G.dist x s + G.dist s t))
    (hC : ∀ x, x ∈ C ↔ x ∈ Bl ∧ (x ≠ t ∧ G.dist x s = G.dist x t + G.dist s t)) :
    ∃ e : ℕ → V,
      (∀ a b, a ≤ i + G.dist s t + j → b ≤ i + G.dist s t + j → e a = e b → a = b) ∧
      (∀ x, x ∈ Bl ↔ ∃ a, a ≤ i + G.dist s t + j ∧ e a = x) ∧
      (∀ a b, a ≤ i + G.dist s t + j → b ≤ i + G.dist s t + j →
        (G.Adj (e a) (e b) ↔ a + 1 = b ∨ b + 1 = a)) ∧
      (∀ a b, a ≤ i + G.dist s t + j → b ≤ i + G.dist s t + j →
        G.dist (e a) (e b) + min a b = max a b) ∧
      e i = s ∧ e (i + G.dist s t) = t ∧
      (∀ x, x ∈ P ↔ ∃ a, i ≤ a ∧ a ≤ i + G.dist s t ∧ e a = x) := by
  classical
  have hD : G.dist s t ≠ 0 := fun h => hst ((hconn.dist_eq_zero_iff).mp h)
  have cst : G.dist t s = G.dist s t := SimpleGraph.dist_comm
  have hsP : s ∈ P := (hP s).mpr (by rw [SimpleGraph.dist_self, Nat.zero_add])
  have htP : t ∈ P := (hP t).mpr (by rw [SimpleGraph.dist_self, Nat.add_zero])
  -- the data of the `t` side
  have hP' : ∀ x, x ∈ P ↔ G.dist t x + G.dist x s = G.dist t s := by
    intro x
    rw [hP]
    have c1 : G.dist t x = G.dist x t := SimpleGraph.dist_comm
    have c2 : G.dist x s = G.dist s x := SimpleGraph.dist_comm
    constructor
    · intro h
      omega
    · intro h
      omega
  have hC' : ∀ x, x ∈ C ↔ x ∈ Bl ∧ (x ≠ t ∧ G.dist x s = G.dist x t + G.dist t s) := by
    intro x
    rw [hC, cst]
  have imgA := side_image hconn hst hl Bl P hP hBl hdeg3 A hA
  have imgC := side_image hconn hst.symm hl Bl P hP' hBl hdeg3 C hC'
  have injA := side_inj hconn hst hl Bl P hP hBl hdeg3
  have injC := side_inj hconn hst.symm hl Bl P hP' hBl hdeg3
  -- the far ends `a1` (beyond `s`, at distance `i`) and `c1` (beyond `t`, at distance `j`)
  obtain ⟨a1, ha1b, ha1d, ha1l⟩ :
      ∃ a1, G.dist a1 t = G.dist a1 s + G.dist s t ∧ G.dist s a1 = i ∧ i ≤ l := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · refine ⟨s, by rw [SimpleGraph.dist_self, Nat.zero_add], by rw [SimpleGraph.dist_self, h0], by omega⟩
    · have hmem : i ∈ A.image (fun x => G.dist s x) := by
        rw [imgA, hi, Finset.mem_Icc]
        omega
      rw [Finset.mem_image] at hmem
      obtain ⟨x, hx, hxi⟩ := hmem
      have h1 := (hA x).mp hx
      refine ⟨x, h1.2.2, hxi, ?_⟩
      rw [← hxi]
      exact beyond_le hconn Bl P hP hBl x h1.1 h1.2.2
  obtain ⟨c1, hc1b, hc1d, hc1l⟩ :
      ∃ c1, G.dist c1 s = G.dist c1 t + G.dist t s ∧ G.dist t c1 = j ∧ j ≤ l := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · refine ⟨t, by rw [SimpleGraph.dist_self, Nat.zero_add], by rw [SimpleGraph.dist_self, h0], by omega⟩
    · have hmem : j ∈ C.image (fun x => G.dist t x) := by
        rw [imgC, hj, Finset.mem_Icc]
        omega
      rw [Finset.mem_image] at hmem
      obtain ⟨x, hx, hxj⟩ := hmem
      have h1 := (hC' x).mp hx
      refine ⟨x, h1.2.2, hxj, ?_⟩
      rw [← hxj]
      exact beyond_le hconn Bl P hP' hBl x h1.1 h1.2.2
  have hc1b' : G.dist c1 s = G.dist c1 t + G.dist s t := by rw [hc1b, cst]
  have ca1 : G.dist a1 s = G.dist s a1 := SimpleGraph.dist_comm
  have cc1 : G.dist c1 t = G.dist t c1 := SimpleGraph.dist_comm
  have hdac : G.dist a1 c1 = i + G.dist s t + j := by
    have h := dist_join hconn hacyc col hcol hD ha1b hc1b'
    omega
  obtain ⟨w, -, hw⟩ := hconn.exists_path_of_dist a1 c1
  have hE : ∀ a b, a ≤ b → b ≤ i + G.dist s t + j → G.dist (w.getVert a) (w.getVert b) = b - a :=
    fun a b hab hb => dist_getVert_getVert hconn w hw hab (by omega)
  have hes : w.getVert i = s := by
    have h := getVert_of_between hconn hacyc w hw (y := s) (by
      have c2 : G.dist s c1 = G.dist c1 s := SimpleGraph.dist_comm
      omega)
    rw [ca1, ha1d] at h
    exact h
  have het : w.getVert (i + G.dist s t) = t := by
    have h := getVert_of_between hconn hacyc w hw (y := t) (by omega)
    have e : G.dist a1 t = i + G.dist s t := by omega
    rw [e] at h
    exact h
  -- the path `[s, t]` is `e [i, i + d]`
  have hpathE : ∀ x, x ∈ P ↔ ∃ a, i ≤ a ∧ a ≤ i + G.dist s t ∧ w.getVert a = x := by
    intro x
    constructor
    · intro hx
      have hxP := (hP x).mp hx
      have h1 := dist_beyond_path hconn ha1b hxP
      have hxP' := (hP' x).mp hx
      have h2 := dist_beyond_path hconn hc1b hxP'
      have c2 : G.dist x c1 = G.dist c1 x := SimpleGraph.dist_comm
      have c3 : G.dist t x = G.dist x t := SimpleGraph.dist_comm
      have hb := getVert_of_between hconn hacyc w hw (y := x) (by omega)
      exact ⟨G.dist a1 x, by omega, by omega, hb⟩
    · rintro ⟨a, ha1, ha2, rfl⟩
      rw [hP]
      have h1 := hE i a ha1 (by omega)
      have h2 := hE a (i + G.dist s t) ha2 (by omega)
      rw [hes] at h1
      rw [het] at h2
      omega
  -- the ball is `e [0, i + d + j]`
  have hballE : ∀ x, x ∈ Bl ↔ ∃ a, a ≤ i + G.dist s t + j ∧ w.getVert a = x := by
    intro x
    constructor
    · intro hx
      by_cases hxP : x ∈ P
      · obtain ⟨a, h1, h2, h3⟩ := (hpathE x).mp hxP
        exact ⟨a, by omega, h3⟩
      · rcases beyond_or_beyond hconn hacyc col hcol hl Bl P hP hBl hdeg3 x hxP with hbs | hbt
        · -- beyond `s`: `x` is the vertex at distance `d(s, x)` on the geodesic `s → a1`
          have hxs : x ≠ s := by
            intro h
            apply hxP
            rw [h]
            exact hsP
          have hxA : x ∈ A := (hA x).mpr ⟨hx, hxs, hbs⟩
          have hk : G.dist s x ∈ Finset.Icc 1 i := by
            rw [← hi, ← imgA, Finset.mem_image]
            exact ⟨x, hxA, rfl⟩
          rw [Finset.mem_Icc] at hk
          obtain ⟨hk1, hk2⟩ := hk
          obtain ⟨g, -, hg⟩ := hconn.exists_path_of_dist s a1
          have hd := dist_getVert hconn g hg (j := G.dist s x) (by omega)
          have hyb : G.dist (g.getVert (G.dist s x)) t =
              G.dist (g.getVert (G.dist s x)) s + G.dist s t :=
            beyond_of_between hconn ha1b (by rw [hd.1, hd.2]; omega)
          have hys : g.getVert (G.dist s x) ≠ s := by
            intro h
            have e := hd.1
            rw [h, SimpleGraph.dist_self] at e
            omega
          have hyB : g.getVert (G.dist s x) ∈ Bl := (hBl _).mpr ⟨s, hsP, by rw [hd.1]; omega⟩
          have hyx : g.getVert (G.dist s x) = x :=
            injA (G.dist s x) _ x hyB hx hys hxs hyb hbs hd.1 rfl
          have hxa : G.dist x a1 = i - G.dist s x := by
            have e := hd.2
            rw [hyx] at e
            omega
          have cxa : G.dist a1 x = G.dist x a1 := SimpleGraph.dist_comm
          have cxs : G.dist x s = G.dist s x := SimpleGraph.dist_comm
          have hxc : G.dist x c1 = G.dist x s + G.dist s t + G.dist t c1 :=
            dist_join hconn hacyc col hcol hD hbs hc1b'
          have hb := getVert_of_between hconn hacyc w hw (y := x) (by omega)
          exact ⟨G.dist a1 x, by omega, hb⟩
        · -- beyond `t`: `x` is the vertex at distance `d(t, x)` on the geodesic `t → c1`
          have hxt : x ≠ t := by
            intro h
            apply hxP
            rw [h]
            exact htP
          have hbt' : G.dist x s = G.dist x t + G.dist t s := by rw [hbt, cst]
          have hxC : x ∈ C := (hC x).mpr ⟨hx, hxt, hbt⟩
          have hk : G.dist t x ∈ Finset.Icc 1 j := by
            rw [← hj, ← imgC, Finset.mem_image]
            exact ⟨x, hxC, rfl⟩
          rw [Finset.mem_Icc] at hk
          obtain ⟨hk1, hk2⟩ := hk
          obtain ⟨g, -, hg⟩ := hconn.exists_path_of_dist t c1
          have hd := dist_getVert hconn g hg (j := G.dist t x) (by omega)
          have hyb : G.dist (g.getVert (G.dist t x)) s =
              G.dist (g.getVert (G.dist t x)) t + G.dist t s :=
            beyond_of_between hconn hc1b (by rw [hd.1, hd.2]; omega)
          have hyt : g.getVert (G.dist t x) ≠ t := by
            intro h
            have e := hd.1
            rw [h, SimpleGraph.dist_self] at e
            omega
          have hyB : g.getVert (G.dist t x) ∈ Bl := (hBl _).mpr ⟨t, htP, by rw [hd.1]; omega⟩
          have hyx : g.getVert (G.dist t x) = x :=
            injC (G.dist t x) _ x hyB hx hyt hxt hyb hbt' hd.1 rfl
          have hxc : G.dist x c1 = j - G.dist t x := by
            have e := hd.2
            rw [hyx] at e
            omega
          have hax : G.dist a1 x = G.dist a1 s + G.dist s t + G.dist t x :=
            dist_join hconn hacyc col hcol hD ha1b hbt
          have hb := getVert_of_between hconn hacyc w hw (y := x) (by omega)
          exact ⟨G.dist a1 x, by omega, hb⟩
    · rintro ⟨a, ha, rfl⟩
      rcases Nat.lt_or_ge a i with h1 | h1
      · have h := hE a i (by omega) (by omega)
        rw [hes, SimpleGraph.dist_comm] at h
        exact (hBl _).mpr ⟨s, hsP, by omega⟩
      · rcases Nat.lt_or_ge (i + G.dist s t) a with h2 | h2
        · have h := hE (i + G.dist s t) a (by omega) ha
          rw [het] at h
          exact (hBl _).mpr ⟨t, htP, by omega⟩
        · have hm : w.getVert a ∈ P := (hpathE _).mpr ⟨a, h1, h2, rfl⟩
          exact (hBl _).mpr ⟨_, hm, by rw [SimpleGraph.dist_self]; omega⟩
  refine ⟨w.getVert, ?_, hballE, ?_, ?_, hes, het, hpathE⟩
  · intro a b ha hb hab
    rcases le_total a b with h | h
    · have e := hE a b h hb
      rw [hab, SimpleGraph.dist_self] at e
      omega
    · have e := hE b a h ha
      rw [hab, SimpleGraph.dist_self] at e
      omega
  · intro a b ha hb
    rw [← SimpleGraph.dist_eq_one_iff_adj]
    rcases le_total a b with h | h
    · rw [hE a b h hb]
      constructor
      · intro h'
        omega
      · intro h'
        omega
    · rw [SimpleGraph.dist_comm, hE b a h ha]
      constructor
      · intro h'
        omega
      · intro h'
        omega
  · intro a b ha hb
    rcases le_total a b with h | h
    · rw [hE a b h hb, min_eq_left h, max_eq_right h]
      omega
    · rw [SimpleGraph.dist_comm, hE b a h ha, min_eq_right h, max_eq_left h]
      omega

end Tree

end BallChainAuxTree

end F36
