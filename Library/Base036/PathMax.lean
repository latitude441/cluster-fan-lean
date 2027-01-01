/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base036.Glue
public import Library.Base025.TVGraph
public import Library.Base025.Forest

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F36

namespace PathMax

section Graph

variable {V : Type*} {G : SimpleGraph V}

/-- Auxiliary statement. -/
theorem exists_pred (hconn : G.Connected) {s x : V} (hsx : s ≠ x) :
    ∃ w, G.Adj w x ∧ G.dist s w + 1 = G.dist s x := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist s x
  have hp0 : p.length ≠ 0 := by
    rw [hp]
    intro h0
    exact hsx ((hconn.dist_eq_zero_iff).mp h0)
  obtain ⟨q, h, p', hpp, hl⟩ := F25.Forest.geodesic_decomp p hp hp0
  refine ⟨q, h, ?_⟩
  have hlen := congrArg SimpleGraph.Walk.length hpp
  rw [SimpleGraph.Walk.length_concat] at hlen
  omega

/-- along an edge `u - v`, `d(b, v) ≤ d(b, u) + 1` (connected graph). -/
theorem dist_le_succ_of_adj (hconn : G.Connected) (b : V) {u v : V} (huv : G.Adj u v) :
    G.dist b v ≤ G.dist b u + 1 := by
  have h : G.dist b v ≤ G.dist b u + G.dist u v := hconn.dist_triangle
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr huv] at h
  exact h

end Graph

section Side

variable {V : Type*} {G : SimpleGraph V}

/-- `s ∈ P`. -/
theorem start_mem {s t : V} {P : Finset V} (hP : ∀ v, v ∈ P ↔ G.dist s v + G.dist v t = G.dist s t) :
    s ∈ P := by
  rw [hP, SimpleGraph.dist_self, zero_add]

/-- `P ⊆ Ball`. -/
theorem mem_ball_of_mem {P Ball : Finset V} {l : ℕ} (hB : ∀ x, x ∈ Ball ↔ ∃ p ∈ P, G.dist p x ≤ l)
    {p : V} (hp : p ∈ P) : p ∈ Ball :=
  (hB p).mpr ⟨p, hp, by rw [SimpleGraph.dist_self]; exact Nat.zero_le l⟩

/-- a ball node `x` beyond `s` has `d(s, x) ≤ l` (for `p ∈ P`:
`d(x, s) + d(s, t) = d(x, t) ≤ d(x, p) + d(p, t)` and `d(s, p) + d(p, t) = d(s, t)`). -/
theorem side_dist_le (hconn : G.Connected) {s t : V} {l : ℕ} {P Ball : Finset V}
    (hP : ∀ v, v ∈ P ↔ G.dist s v + G.dist v t = G.dist s t)
    (hB : ∀ x, x ∈ Ball ↔ ∃ p ∈ P, G.dist p x ≤ l)
    {x : V} (hx : x ∈ Ball) (hxt : G.dist x t = G.dist x s + G.dist s t) : G.dist s x ≤ l := by
  obtain ⟨p, hp, hpx⟩ := (hB x).mp hx
  have h1 := (hP p).mp hp
  have h2 : G.dist x t ≤ G.dist x p + G.dist p t := hconn.dist_triangle
  have e1 : G.dist x p = G.dist p x := SimpleGraph.dist_comm
  have e2 : G.dist x s = G.dist s x := SimpleGraph.dist_comm
  omega

/-- the neighbour `w` of a node `x` beyond `s` one step closer to `s` is beyond `s` and in
the ball, when `d(s, x) ≥ 2`. -/
theorem pred_mem_side (hconn : G.Connected) {s t : V} {l : ℕ} {P Ball S : Finset V}
    (hP : ∀ v, v ∈ P ↔ G.dist s v + G.dist v t = G.dist s t)
    (hB : ∀ x, x ∈ Ball ↔ ∃ p ∈ P, G.dist p x ≤ l)
    (hS : ∀ x, x ∈ S ↔ x ∈ Ball ∧ x ≠ s ∧ G.dist x t = G.dist x s + G.dist s t)
    {x w : V} (hx : x ∈ S) (hwx : G.Adj w x) (hd : G.dist s w + 1 = G.dist s x) (h2 : 2 ≤ G.dist s x) :
    w ∈ S := by
  obtain ⟨hxB, -, hxt⟩ := (hS x).mp hx
  have hxl := side_dist_le hconn hP hB hxB hxt
  refine (hS w).mpr ⟨(hB w).mpr ⟨s, start_mem hP, by omega⟩, ?_, ?_⟩
  · intro hws
    rw [hws, SimpleGraph.dist_self] at hd
    omega
  · have h1 : G.dist w t ≤ G.dist w s + G.dist s t := hconn.dist_triangle
    have h2' : G.dist x t ≤ G.dist x w + G.dist w t := hconn.dist_triangle
    have e1 : G.dist x w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hwx.symm
    have e2 : G.dist w s = G.dist s w := SimpleGraph.dist_comm
    have e3 : G.dist x s = G.dist s x := SimpleGraph.dist_comm
    omega

/-- for `s ≠ t` the neighbour `a` of `s` on `P` towards `t` (`d(a, t) + 1 = d(s, t)`). -/
theorem exists_succ (hconn : G.Connected) {s t : V} (hst : s ≠ t) {P : Finset V}
    (hP : ∀ v, v ∈ P ↔ G.dist s v + G.dist v t = G.dist s t) :
    ∃ a, G.Adj s a ∧ a ∈ P ∧ G.dist a t + 1 = G.dist s t := by
  obtain ⟨a, has, hda⟩ := exists_pred hconn (Ne.symm hst)
  have e1 : G.dist s a = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr has.symm
  have e2 : G.dist t a = G.dist a t := SimpleGraph.dist_comm
  have e3 : G.dist t s = G.dist s t := SimpleGraph.dist_comm
  refine ⟨a, has.symm, (hP a).mpr (by omega), by omega⟩

/-- two ball nodes beyond `s` at the same distance `k + 1` from `s` are equal (else their
common predecessor, or `s` with its neighbour on `P`, has three ball neighbours, against `h3`). -/
theorem side_inj (hconn : G.Connected) {s t : V} (hst : s ≠ t) {l : ℕ} {P Ball S : Finset V}
    (hP : ∀ v, v ∈ P ↔ G.dist s v + G.dist v t = G.dist s t)
    (hB : ∀ x, x ∈ Ball ↔ ∃ p ∈ P, G.dist p x ≤ l)
    (hS : ∀ x, x ∈ S ↔ x ∈ Ball ∧ x ≠ s ∧ G.dist x t = G.dist x s + G.dist s t)
    (h3 : ∀ x ∈ Ball, ∀ a b c, a ∈ Ball → b ∈ Ball → c ∈ Ball → G.Adj x a → G.Adj x b → G.Adj x c →
      a = b ∨ a = c ∨ b = c) :
    ∀ k : ℕ, ∀ x y, x ∈ S → y ∈ S → G.dist s x = k + 1 → G.dist s y = k + 1 → x = y := by
  intro k
  induction k with
  | zero =>
    intro x y hx hy hdx hdy
    by_contra hxy
    obtain ⟨hxB, -, hxt⟩ := (hS x).mp hx
    obtain ⟨hyB, -, hyt⟩ := (hS y).mp hy
    obtain ⟨a, hsa, haP, hat⟩ := exists_succ hconn hst hP
    have hsx : G.Adj s x := SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
    have hsy : G.Adj s y := SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
    have ex : G.dist x s = G.dist s x := SimpleGraph.dist_comm
    have ey : G.dist y s = G.dist s y := SimpleGraph.dist_comm
    have hax : a ≠ x := by
      intro h
      rw [h] at hat
      omega
    have hay : a ≠ y := by
      intro h
      rw [h] at hat
      omega
    rcases h3 s (mem_ball_of_mem hB (start_mem hP)) x y a hxB hyB (mem_ball_of_mem hB haP) hsx hsy hsa with
      h | h | h
    · exact hxy h
    · exact hax h.symm
    · exact hay h.symm
  | succ k ih =>
    intro x y hx hy hdx hdy
    by_contra hxy
    obtain ⟨hxB, hxs, hxt⟩ := (hS x).mp hx
    obtain ⟨hyB, hys, -⟩ := (hS y).mp hy
    have hxl := side_dist_le hconn hP hB hxB hxt
    obtain ⟨wx, hwx, hdwx⟩ := exists_pred hconn (Ne.symm hxs)
    obtain ⟨wy, hwy, hdwy⟩ := exists_pred hconn (Ne.symm hys)
    have hwxS := pred_mem_side hconn hP hB hS hx hwx hdwx (by omega)
    have hwyS := pred_mem_side hconn hP hB hS hy hwy hdwy (by omega)
    have hw : wx = wy := ih wx wy hwxS hwyS (by omega) (by omega)
    rw [← hw] at hwy
    obtain ⟨hzB, hzs, -⟩ := (hS wx).mp hwxS
    obtain ⟨wz, hwz, hdwz⟩ := exists_pred hconn (Ne.symm hzs)
    have hwzB : wz ∈ Ball := (hB wz).mpr ⟨s, start_mem hP, by omega⟩
    have hzx : wz ≠ x := by
      intro h
      rw [h] at hdwz
      omega
    have hzy : wz ≠ y := by
      intro h
      rw [h] at hdwz
      omega
    rcases h3 wx hzB x y wz hxB hyB hwzB hwx hwy hwz.symm with h | h | h
    · exact hxy h
    · exact hzx h.symm
    · exact hzy h.symm

/-- the side set has at most `l` nodes (`x ↦ d(s, x)` maps it injectively into
`[1, l]`). -/
theorem side_card_le (hconn : G.Connected) {s t : V} (hst : s ≠ t) {l : ℕ} {P Ball S : Finset V}
    (hP : ∀ v, v ∈ P ↔ G.dist s v + G.dist v t = G.dist s t)
    (hB : ∀ x, x ∈ Ball ↔ ∃ p ∈ P, G.dist p x ≤ l)
    (hS : ∀ x, x ∈ S ↔ x ∈ Ball ∧ x ≠ s ∧ G.dist x t = G.dist x s + G.dist s t)
    (h3 : ∀ x ∈ Ball, ∀ a b c, a ∈ Ball → b ∈ Ball → c ∈ Ball → G.Adj x a → G.Adj x b → G.Adj x c →
      a = b ∨ a = c ∨ b = c) :
    S.card ≤ l := by
  have hmaps : Set.MapsTo (fun x => G.dist s x) (S : Set V) (Finset.Icc 1 l : Set ℕ) := by
    intro x hx
    obtain ⟨hxB, hxs, hxt⟩ := (hS x).mp (Finset.mem_coe.mp hx)
    have h1 : G.dist s x ≠ 0 := fun h => hxs ((hconn.dist_eq_zero_iff).mp h).symm
    have h2 := side_dist_le hconn hP hB hxB hxt
    simp only [Finset.coe_Icc, Set.mem_Icc]
    omega
  have hinj : Set.InjOn (fun x => G.dist s x) (S : Set V) := by
    intro x hx y hy hxy
    have hx' := Finset.mem_coe.mp hx
    have hy' := Finset.mem_coe.mp hy
    obtain ⟨-, hxs, -⟩ := (hS x).mp hx'
    have h1 : G.dist s x ≠ 0 := fun h => hxs ((hconn.dist_eq_zero_iff).mp h).symm
    have hxy' : G.dist s x = G.dist s y := hxy
    exact side_inj hconn hst hP hB hS h3 (G.dist s x - 1) x y hx' hy' (by omega) (by omega)
  have h := Finset.card_le_card_of_injOn (fun x => G.dist s x) hmaps hinj
  rw [Nat.card_Icc] at h
  omega

/-- the distances from `s` of the side nodes are downward closed: a side node at
distance `k` gives a side node at every distance `1 ≤ m ≤ k`. -/
theorem side_down (hconn : G.Connected) {s t : V} {l : ℕ} {P Ball S : Finset V}
    (hP : ∀ v, v ∈ P ↔ G.dist s v + G.dist v t = G.dist s t)
    (hB : ∀ x, x ∈ Ball ↔ ∃ p ∈ P, G.dist p x ≤ l)
    (hS : ∀ x, x ∈ S ↔ x ∈ Ball ∧ x ≠ s ∧ G.dist x t = G.dist x s + G.dist s t) :
    ∀ k : ℕ, ∀ x ∈ S, G.dist s x = k → ∀ m, 1 ≤ m → m ≤ k → ∃ y ∈ S, G.dist s y = m := by
  intro k
  induction k with
  | zero =>
    intro x _ _ m h1 h2
    omega
  | succ k ih =>
    intro x hx hk m h1 h2
    rcases Nat.lt_or_ge m (k + 1) with hlt | hge
    · obtain ⟨-, hxs, -⟩ := (hS x).mp hx
      obtain ⟨w, hw, hdw⟩ := exists_pred hconn (Ne.symm hxs)
      have hwS := pred_mem_side hconn hP hB hS hx hw hdw (by omega)
      exact ih w hwS (by omega) m h1 (by omega)
    · exact ⟨x, hx, by omega⟩

/-- a side node `x` gives `d(s, x) ≤ #S` (the image of `x ↦ d(s, x)` contains `[1, d(s, x)]`). -/
theorem le_side_card (hconn : G.Connected) {s t : V} {l : ℕ} {P Ball S : Finset V}
    (hP : ∀ v, v ∈ P ↔ G.dist s v + G.dist v t = G.dist s t)
    (hB : ∀ x, x ∈ Ball ↔ ∃ p ∈ P, G.dist p x ≤ l)
    (hS : ∀ x, x ∈ S ↔ x ∈ Ball ∧ x ≠ s ∧ G.dist x t = G.dist x s + G.dist s t)
    {x : V} (hx : x ∈ S) : G.dist s x ≤ S.card := by
  have hsub : Finset.Icc 1 (G.dist s x) ⊆ S.image (fun y => G.dist s y) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    obtain ⟨y, hy, hdy⟩ := side_down hconn hP hB hS (G.dist s x) x hx rfl m hm.1 hm.2
    exact Finset.mem_image.mpr ⟨y, hy, hdy⟩
  have h1 := Finset.card_le_card hsub
  have h2 : (S.image (fun y => G.dist s y)).card ≤ S.card := Finset.card_image_le
  rw [Nat.card_Icc] at h1
  omega

/-- (the tree step): if `s` is a nearest node of `P` to `c` (`hmin`), then every `v ∈ P` has
`d(v, c) = d(v, s) + d(s, c)` (induction along `P` from `s`). -/
theorem proj_end (hconn : G.Connected) (hac : G.IsAcyclic)
    (hpar : ∀ b u v, G.Adj u v → G.dist b u ≠ G.dist b v) {s t c : V} {P : Finset V}
    (hP : ∀ v, v ∈ P ↔ G.dist s v + G.dist v t = G.dist s t)
    (hmin : ∀ p ∈ P, G.dist s c ≤ G.dist p c) :
    ∀ k : ℕ, ∀ v ∈ P, G.dist s v ≤ k → G.dist v c = G.dist v s + G.dist s c := by
  have hpredP : ∀ v ∈ P, ∀ u, G.Adj u v → G.dist s u + 1 = G.dist s v → u ∈ P := by
    intro v hv u huv hdu
    have hv' := (hP v).mp hv
    refine (hP u).mpr ?_
    have h1 : G.dist u t ≤ G.dist u v + G.dist v t := hconn.dist_triangle
    have h2 : G.dist s t ≤ G.dist s u + G.dist u t := hconn.dist_triangle
    have e : G.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr huv
    omega
  intro k
  induction k with
  | zero =>
    intro v _ hk
    have hsv : s = v := (hconn.dist_eq_zero_iff).mp (by omega)
    subst hsv
    rw [SimpleGraph.dist_self, zero_add]
  | succ k ih =>
    intro v hv hk
    rcases Nat.lt_or_ge (G.dist s v) (k + 1) with hlt | hge
    · exact ih v hv (by omega)
    have hsv : s ≠ v := by
      intro h
      rw [h, SimpleGraph.dist_self] at hge
      omega
    obtain ⟨u, huv, hdu⟩ := exists_pred hconn hsv
    have huP := hpredP v hv u huv hdu
    have ihu := ih u huP (by omega)
    have hb1 := dist_le_succ_of_adj hconn c huv
    have hb2 := dist_le_succ_of_adj hconn c huv.symm
    have hne := hpar c u v huv
    have e1 : G.dist v c = G.dist c v := SimpleGraph.dist_comm
    have e2 : G.dist u c = G.dist c u := SimpleGraph.dist_comm
    have e3 : G.dist v s = G.dist s v := SimpleGraph.dist_comm
    have e4 : G.dist u s = G.dist s u := SimpleGraph.dist_comm
    by_contra hcon
    have hdown : G.dist c v + 1 = G.dist c u := by omega
    rcases Nat.eq_zero_or_pos (G.dist s u) with h0 | hpos
    · have hsu : s = u := (hconn.dist_eq_zero_iff).mp h0
      subst hsu
      have := hmin v hv
      omega
    · have hsu : s ≠ u := by
        intro h
        rw [h, SimpleGraph.dist_self] at hpos
        omega
      obtain ⟨u', hu'u, hdu'⟩ := exists_pred hconn hsu
      have hu'P := hpredP u huP u' hu'u hdu'
      have ihu' := ih u' hu'P (by omega)
      have e5 : G.dist u' c = G.dist c u' := SimpleGraph.dist_comm
      have e6 : G.dist u' s = G.dist s u' := SimpleGraph.dist_comm
      have hd1 : G.dist c u' + 1 = G.dist c u := by omega
      have heq := F25.Forest.eq_of_pred hac (hconn.preconnected c u) hu'u huv.symm hd1 hdown
      rw [heq] at hdu'
      omega

end Side

section Assembly

variable {V : Type*} {G : SimpleGraph V}

/-- (the graph core of `pathMax`): with `S`, `T` the ball nodes beyond `s` and beyond `t`, a ball `≠` all
of `V` and no ball node with three ball neighbours, `max #S #T = l`.  `≤`: `side_card_le` on both sides.  `≥`: else
the ball is closed under adjacency (a ball node `c` at distance exactly `l` from `P` with a neighbour outside: its
nearest node `p₀` of `P` is `s` (then `c` is beyond `s` at distance `l`: -/
theorem max_eq (hconn : G.Connected) (hac : G.IsAcyclic)
    (hpar : ∀ b u v, G.Adj u v → G.dist b u ≠ G.dist b v) {s t : V} (hst : s ≠ t) {l : ℕ} (hl : 1 ≤ l)
    {P Ball S T : Finset V}
    (hP : ∀ v, v ∈ P ↔ G.dist s v + G.dist v t = G.dist s t)
    (hB : ∀ x, x ∈ Ball ↔ ∃ p ∈ P, G.dist p x ≤ l)
    (hS : ∀ x, x ∈ S ↔ x ∈ Ball ∧ x ≠ s ∧ G.dist x t = G.dist x s + G.dist s t)
    (hT : ∀ x, x ∈ T ↔ x ∈ Ball ∧ x ≠ t ∧ G.dist x s = G.dist x t + G.dist s t)
    (hw : ∃ w, w ∉ Ball)
    (h3 : ∀ x ∈ Ball, ∀ a b c, a ∈ Ball → b ∈ Ball → c ∈ Ball → G.Adj x a → G.Adj x b → G.Adj x c →
      a = b ∨ a = c ∨ b = c) :
    max S.card T.card = l := by
  have hts : G.dist t s = G.dist s t := SimpleGraph.dist_comm
  have hP' : ∀ v, v ∈ P ↔ G.dist t v + G.dist v s = G.dist t s := by
    intro v
    rw [hP v]
    have e1 : G.dist t v = G.dist v t := SimpleGraph.dist_comm
    have e2 : G.dist v s = G.dist s v := SimpleGraph.dist_comm
    constructor <;> intro h <;> omega
  have hT' : ∀ x, x ∈ T ↔ x ∈ Ball ∧ x ≠ t ∧ G.dist x s = G.dist x t + G.dist t s := by
    intro x
    rw [hT x, hts]
  have hiS := side_card_le hconn hst hP hB hS h3
  have hjT := side_card_le hconn (Ne.symm hst) hP' hB hT' h3
  have hm1 := le_max_left S.card T.card
  have hm2 := le_max_right S.card T.card
  have hm3 := max_le hiS hjT
  by_contra hmax
  have hlt : S.card < l ∧ T.card < l := by omega
  obtain ⟨w, hwB⟩ := hw
  obtain ⟨c, z, hc, hz, hcz⟩ :=
    F25.TVGraph.exists_edge_out hconn Ball (a := s) (mem_ball_of_mem hB (start_mem hP)) hwB
  have hfar : ∀ p ∈ P, l ≤ G.dist p c := by
    intro p hp
    by_contra hpc
    exact hz ((hB z).mpr ⟨p, hp, by have := dist_le_succ_of_adj hconn p hcz; omega⟩)
  obtain ⟨p0, hp0, hp0c⟩ := (hB c).mp hc
  have hd0 : G.dist p0 c = l := le_antisymm hp0c (hfar p0 hp0)
  by_cases h0s : p0 = s
  · -- the nearest node is `s`: `c` is beyond `s` at distance `l`
    rw [h0s] at hd0
    have hmin : ∀ p ∈ P, G.dist s c ≤ G.dist p c := fun p hp => by
      rw [hd0]
      exact hfar p hp
    have key := proj_end hconn hac hpar hP hmin (G.dist s t) t ((hP t).mpr (by
      rw [SimpleGraph.dist_self, add_zero])) le_rfl
    have hcs : c ≠ s := by
      intro h
      rw [h, SimpleGraph.dist_self] at hd0
      omega
    have e1 : G.dist c t = G.dist t c := SimpleGraph.dist_comm
    have e2 : G.dist c s = G.dist s c := SimpleGraph.dist_comm
    have hcS : c ∈ S := (hS c).mpr ⟨hc, hcs, by omega⟩
    have := le_side_card hconn hP hB hS hcS
    omega
  by_cases h0t : p0 = t
  · -- the nearest node is `t`: `c` is beyond `t` at distance `l`
    rw [h0t] at hd0
    have hmin : ∀ p ∈ P, G.dist t c ≤ G.dist p c := fun p hp => by
      rw [hd0]
      exact hfar p hp
    have key := proj_end hconn hac hpar hP' hmin (G.dist t s) s ((hP' s).mpr (by
      rw [SimpleGraph.dist_self, add_zero])) le_rfl
    have hct : c ≠ t := by
      intro h
      rw [h, SimpleGraph.dist_self] at hd0
      omega
    have e1 : G.dist c s = G.dist s c := SimpleGraph.dist_comm
    have e2 : G.dist c t = G.dist t c := SimpleGraph.dist_comm
    have hcT : c ∈ T := (hT' c).mpr ⟨hc, hct, by omega⟩
    have := le_side_card hconn hP' hB hT' hcT
    omega
  · -- an interior nearest node `p₀` has three ball neighbours
    have hP0 := (hP p0).mp hp0
    obtain ⟨a, hap, hda⟩ := exists_pred hconn (Ne.symm h0s)
    obtain ⟨b, hbp, hdb⟩ := exists_pred hconn (Ne.symm h0t)
    have hc0 : c ≠ p0 := by
      intro h
      rw [h, SimpleGraph.dist_self] at hd0
      omega
    obtain ⟨g, hgp, hdg⟩ := exists_pred hconn hc0
    have hea : G.dist a p0 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hap
    have heb : G.dist b p0 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hbp
    have haP : a ∈ P := by
      rw [hP]
      have h1 : G.dist a t ≤ G.dist a p0 + G.dist p0 t := hconn.dist_triangle
      have h2 : G.dist s t ≤ G.dist s a + G.dist a t := hconn.dist_triangle
      omega
    have hbP : b ∈ P := by
      rw [hP]
      have h1 : G.dist s b ≤ G.dist s p0 + G.dist p0 b := hconn.dist_triangle
      have h2 : G.dist s t ≤ G.dist s b + G.dist b t := hconn.dist_triangle
      have e1 : G.dist p0 b = G.dist b p0 := SimpleGraph.dist_comm
      have e2 : G.dist t b = G.dist b t := SimpleGraph.dist_comm
      have e3 : G.dist t p0 = G.dist p0 t := SimpleGraph.dist_comm
      omega
    have hgP : g ∉ P := by
      intro hg
      have := hfar g hg
      have e : G.dist g c = G.dist c g := SimpleGraph.dist_comm
      have e' : G.dist p0 c = G.dist c p0 := SimpleGraph.dist_comm
      omega
    have hgB : g ∈ Ball := (hB g).mpr ⟨p0, hp0, by
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hgp.symm]
      exact hl⟩
    have hab : a ≠ b := by
      intro h
      rw [← h] at hdb
      have hbP' := (hP a).mp haP
      have e1 : G.dist t a = G.dist a t := SimpleGraph.dist_comm
      have e2 : G.dist t p0 = G.dist p0 t := SimpleGraph.dist_comm
      omega
    have hag : a ≠ g := fun h => hgP (h ▸ haP)
    have hbg : b ≠ g := fun h => hgP (h ▸ hbP)
    rcases h3 p0 (mem_ball_of_mem hB hp0) a b g (mem_ball_of_mem hB haP) (mem_ball_of_mem hB hbP) hgB
      hap.symm hbp.symm hgp.symm with h | h | h
    · exact hab h
    · exact hag h
    · exact hbg h

end Assembly

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- under the hypotheses of
the statement of record `pathBall` (word for word), `max i j = l`. -/
theorem pathMax [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (s t : B) (hst : s ≠ t) (l : ℕ) (hl : 1 ≤ l) (hne : ballSet M s t l ≠ Finset.univ)
    (hpath : ∀ x ∈ ballSet M s t l,
      ((ballSet M s t l).filter fun y => (coxeterGraph M).Adj x y).card ≤ 2)
    (hsl : ∀ x ∈ ballSet M s t l, ∀ y ∈ ballSet M s t l, (coxeterGraph M).Adj x y → M x y = 3)
    (i j : ℕ)
    (hi : ((ballSet M s t l).filter fun x =>
      x ≠ s ∧ (coxeterGraph M).dist x t = (coxeterGraph M).dist x s + (coxeterGraph M).dist s t).card = i)
    (hj : ((ballSet M s t l).filter fun x =>
      x ≠ t ∧ (coxeterGraph M).dist x s = (coxeterGraph M).dist x t + (coxeterGraph M).dist s t).card = j) :
    max i j = l := by
  have hconn : (coxeterGraph M).Connected := hirr.2
  have hac : (coxeterGraph M).IsAcyclic := Glue.coxeterGraph_isAcyclic cs
  have hpar : ∀ b u v, (coxeterGraph M).Adj u v → (coxeterGraph M).dist b u ≠ (coxeterGraph M).dist b v :=
    fun b u v huv => F25.TVGraph.dist_ne_of_adj cs hconn
      (F25.Forest.forestFacts _ (F25.Glue.coxeterGraph_isAcyclic cs)) (j := b) huv
  have hP : ∀ v, v ∈ pathSet M s t ↔
      (coxeterGraph M).dist s v + (coxeterGraph M).dist v t = (coxeterGraph M).dist s t := by
    intro v
    simp only [pathSet, Finset.mem_filter, Finset.mem_univ, true_and]
  have hw : ∃ w, w ∉ ballSet M s t l := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hne (Finset.eq_univ_of_forall h)
  have h3 : ∀ x ∈ ballSet M s t l, ∀ a b c, a ∈ ballSet M s t l → b ∈ ballSet M s t l →
      c ∈ ballSet M s t l → (coxeterGraph M).Adj x a → (coxeterGraph M).Adj x b →
      (coxeterGraph M).Adj x c → a = b ∨ a = c ∨ b = c := by
    intro x hx a b c ha hb hc hxa hxb hxc
    by_contra hne3
    simp only [not_or] at hne3
    obtain ⟨hab, hac', hbc⟩ := hne3
    have hsub : ({a, b, c} : Finset B) ⊆ (ballSet M s t l).filter fun y => (coxeterGraph M).Adj x y := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rw [Finset.mem_filter]
      rcases hy with rfl | rfl | rfl
      · exact ⟨ha, hxa⟩
      · exact ⟨hb, hxb⟩
      · exact ⟨hc, hxc⟩
    have hcard : ({a, b, c} : Finset B).card = 3 := Finset.card_eq_three.mpr ⟨a, b, c, hab, hac', hbc, rfl⟩
    have h1 := Finset.card_le_card hsub
    have h2 := hpath x hx
    omega
  rw [← hi, ← hj]
  exact max_eq hconn hac hpar hst hl hP (Glue.mem_ballSet_iff M s t l) (fun x => Finset.mem_filter)
    (fun x => Finset.mem_filter) hw h3

end Exports

end PathMax

end F36
