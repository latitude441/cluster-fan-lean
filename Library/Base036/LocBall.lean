/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base036.Glue
public import Library.Base036.Defs
public import Library.Base027.Main
public import Library.Base025.Forest

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F36

namespace LocBall

section GraphFacts

variable {V : Type*} {G : SimpleGraph V}

/-- in a connected graph, a neighbour `z` of `y` is at most one step farther from `a` than `y`. -/
theorem dist_le_of_adj (hconn : G.Connected) (a : V) {y z : V} (hyz : G.Adj y z) :
    G.dist a z ≤ G.dist a y + 1 :=
  (F25.Forest.reach_dist_le_of_adj hyz (hconn a y)).2

/-- in a tree with a proper 2-colouring `c`, every node `y` has a median `p` of `s, t, y`:
`d(s, p) + d(t, p) = d(s, t)`, `d(s, y) = d(s, p) + d(p, y)` and `d(t, y) = d(t, p) + d(p, y)`. Induction on
`d(s, y)` along a geodesic from `s` (last step `y' - y`): the colouring gives `d(t, y) = d(t, y') ± 1`; if `y` is
farther from `t` the median of `y'` serves; -/
theorem exists_median (hacyc : G.IsAcyclic) (hconn : G.Connected) (c : V → Bool)
    (hc : ∀ u v : V, G.Adj u v → c u ≠ c v) (s t : V) :
    ∀ (n : ℕ) (y : V), G.dist s y = n → ∃ p : V, G.dist s p + G.dist t p = G.dist s t ∧
      G.dist s y = G.dist s p + G.dist p y ∧ G.dist t y = G.dist t p + G.dist p y := by
  intro n
  induction n with
  | zero =>
    intro y hy
    have hsy : s = y := hconn.dist_eq_zero_iff.mp hy
    subst hsy
    refine ⟨s, ?_, ?_, ?_⟩
    · rw [SimpleGraph.dist_self, SimpleGraph.dist_comm, zero_add]
    · rw [SimpleGraph.dist_self, zero_add]
    · rw [SimpleGraph.dist_self, add_zero]
  | succ n ih =>
    intro y hy
    obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist s y
    obtain ⟨y', hy'y, q', hqq, hq'⟩ := F25.Forest.geodesic_decomp q hq (by omega)
    have hlen := congrArg SimpleGraph.Walk.length hqq
    rw [SimpleGraph.Walk.length_concat] at hlen
    have hsy' : G.dist s y' = n := by omega
    obtain ⟨p', h1, h2, h3⟩ := ih y' hsy'
    -- the colouring: `d(t, y) ≠ d(t, y')`
    have hpar : G.dist t y ≠ G.dist t y' := by
      intro heq
      have e1 := F25.Forest.colour_eq_iff_even_dist c hc (hconn t y)
      have e2 := F25.Forest.colour_eq_iff_even_dist c hc (hconn t y')
      rw [heq, ← e2] at e1
      have hne := hc y' y hy'y
      revert e1 hne
      generalize c y = a
      generalize c y' = b
      generalize c t = d
      cases a <;> cases b <;> cases d <;> simp
    have hda := dist_le_of_adj hconn t hy'y
    have hdb := dist_le_of_adj hconn t hy'y.symm
    have hdc := dist_le_of_adj hconn p' hy'y
    have htri : G.dist s y ≤ G.dist s p' + G.dist p' y := hconn.dist_triangle
    rcases (show G.dist t y = G.dist t y' + 1 ∨ G.dist t y' = G.dist t y + 1 by omega) with hA | hB
    · -- `y` is farther from `t` than `y'`: the median of `y'` serves
      exact ⟨p', h1, by omega, by omega⟩
    · by_cases hp0 : G.dist p' y' = 0
      · -- the median of `y'` is `y'`, so `y'` and then `y` lie on `[s, t]`
        have hpy : p' = y' := hconn.dist_eq_zero_iff.mp hp0
        subst hpy
        refine ⟨y, ?_, ?_, ?_⟩
        · omega
        · rw [SimpleGraph.dist_self, add_zero]
        · rw [SimpleGraph.dist_self, add_zero]
      · -- impossible: the step from `y'` towards `t` would be the step towards `p'`
        exfalso
        obtain ⟨r, hr⟩ := hconn.exists_walk_length_eq_dist p' y'
        obtain ⟨z, hzy', r', hrr, hr'⟩ := F25.Forest.geodesic_decomp r hr (by omega)
        have hlen' := congrArg SimpleGraph.Walk.length hrr
        rw [SimpleGraph.Walk.length_concat] at hlen'
        have hdd : G.dist t z ≤ G.dist t p' + G.dist p' z := hconn.dist_triangle
        have hde := dist_le_of_adj hconn t hzy'
        have hz : z = y :=
          F25.Forest.eq_of_pred hacyc (hconn t y') hzy' hy'y.symm (by omega) (by omega)
        subst hz
        omega

/-- a node `y` with `d(s, y) + d(y, t) ≤ d(s, t) + 2 e` is within `e` of a node
`p` of the geodesic set of `s, t` (`d(s, p) + d(p, t) = d(s, t)`). -/
theorem exists_near_path (hacyc : G.IsAcyclic) (hconn : G.Connected) (c : V → Bool)
    (hc : ∀ u v : V, G.Adj u v → c u ≠ c v) (s t y : V) (e : ℕ)
    (hy : G.dist s y + G.dist y t ≤ G.dist s t + 2 * e) :
    ∃ p : V, G.dist s p + G.dist p t = G.dist s t ∧ G.dist p y ≤ e := by
  obtain ⟨p, h1, h2, h3⟩ := exists_median hacyc hconn c hc s t _ y rfl
  have hpt : G.dist p t = G.dist t p := SimpleGraph.dist_comm
  have hyt : G.dist y t = G.dist t y := SimpleGraph.dist_comm
  refine ⟨p, by omega, by omega⟩

/-- if every node `x` with `d(s, x) + d(x, t) = d(s, t)` lies in `K`, then the distance in the induced graph
`G[K]` between `s' = s` and `t' = t` is `d(s, t)` (a geodesic lifts to `G[K]`, `SimpleGraph.Walk.induce`; a walk of
`G[K]` maps to `G` with the same length). -/
theorem dist_induce_eq (hconn : G.Connected) (K : Set V) {s t : V}
    (hK : ∀ x, G.dist s x + G.dist x t = G.dist s t → x ∈ K) (s' t' : K) (hs : (s' : V) = s)
    (ht : (t' : V) = t) : (G.induce K).dist s' t' = G.dist s t := by
  obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist s t
  have hsupp : ∀ x ∈ q.support, x ∈ K := by
    intro x hx
    obtain ⟨j, hj, hjl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
    obtain ⟨h1, h2⟩ := F27.Path.dist_getVert hconn q hq hjl
    apply hK
    rw [← hj, h1, h2, ← hq]
    omega
  have hlen : (q.induce K hsupp).length = q.length := by
    have h := SimpleGraph.Walk.length_map (SimpleGraph.Embedding.induce K).toHom (q.induce K hsupp)
    rw [SimpleGraph.Walk.map_induce] at h
    exact h.symm
  have hs' : s' = ⟨s, hsupp s q.start_mem_support⟩ := Subtype.ext hs
  have ht' : t' = ⟨t, hsupp t q.end_mem_support⟩ := Subtype.ext ht
  apply le_antisymm
  · rw [hs', ht', ← hq, ← hlen]
    exact SimpleGraph.dist_le _
  · have hreach : (G.induce K).Reachable s' t' := by
      rw [hs', ht']
      exact ⟨q.induce K hsupp⟩
    obtain ⟨r, hr⟩ := hreach.exists_walk_length_eq_dist
    have h := SimpleGraph.dist_le (r.map (SimpleGraph.Embedding.induce K).toHom)
    rw [SimpleGraph.Walk.length_map, hr] at h
    have h' : G.dist (s' : V) (t' : V) ≤ (G.induce K).dist s' t' := h
    rw [hs, ht] at h'
    exact h'

end GraphFacts

section Cheb

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- the three-term recurrence of `chebV` in coordinates. -/
theorem chebV_add_two_apply (A : Matrix V V ℝ) (k : ℕ) (y s : V) :
    F27.chebV A (k + 2) y s = 2 * ∑ z, A y z * F27.chebV A (k + 1) z s - F27.chebV A k y s := by
  rw [F27.Glue.chebV_add_two, Matrix.sub_apply, Matrix.mul_apply, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-- for `A` supported on the edges of a connected graph `G`, `(chebV A k) y s ≠ 0` forces
`d(s, y) + 1 ≤ k` (two-step induction with the recurrence). -/
theorem chebV_support (G : SimpleGraph V) (hconn : G.Connected) (A : Matrix V V ℝ)
    (hA : ∀ u v, A u v ≠ 0 → G.Adj u v) (s : V) :
    ∀ (k : ℕ) (y : V), F27.chebV A k y s ≠ 0 → G.dist s y + 1 ≤ k := by
  suffices h : ∀ k : ℕ, (∀ y : V, F27.chebV A k y s ≠ 0 → G.dist s y + 1 ≤ k) ∧
      (∀ y : V, F27.chebV A (k + 1) y s ≠ 0 → G.dist s y + 1 ≤ k + 1) from fun k => (h k).1
  intro k
  induction k with
  | zero =>
    refine ⟨fun y hy => (hy (by rw [F27.Glue.chebV_zero, Matrix.zero_apply])).elim, fun y hy => ?_⟩
    have hys : y = s := by
      by_contra h
      exact hy (Matrix.one_apply_ne h)
    subst hys
    simp
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    show ∀ y : V, F27.chebV A (k + 2) y s ≠ 0 → G.dist s y + 1 ≤ k + 2
    intro y hy
    by_contra hcon
    apply hy
    have h1 : F27.chebV A k y s = 0 := by
      by_contra h
      have := ih.1 y h
      omega
    have h2 : ∀ z, A y z * F27.chebV A (k + 1) z s = 0 := by
      intro z
      by_contra h
      have hadj := hA y z (left_ne_zero_of_mul h)
      have hd := ih.2 z (right_ne_zero_of_mul h)
      have hd2 := dist_le_of_adj hconn s hadj.symm
      omega
    rw [chebV_add_two_apply, Finset.sum_eq_zero (fun z _ => h2 z), h1]
    ring

/-- let `A` be supported on the edges of a connected graph `G`, `K` a set
of nodes containing `s` and every node `y` with `d(t, y) + d(s, y) + 1 ≤ n`, and `AK` the restriction of `A` to `K`.
Then `(chebV A k) y s = (chebV AK k) y s` for every `y ∈ K` with `d(t, y) + k ≤ n` (induction on `k`: in the
recurrence a term `A y z (chebV A (k + 1)) z s` with `z ∉ K` vanishes by the support fact, and for `z ∈ K` the
induction hypothesis applies to `z`, a neighbour of `y`). -/
theorem chebV_local (G : SimpleGraph V) (hconn : G.Connected) (A : Matrix V V ℝ)
    (hA : ∀ u v, A u v ≠ 0 → G.Adj u v) (K : Set V) [Fintype K] [DecidableEq K] (AK : Matrix K K ℝ)
    (hAK : ∀ a b : K, AK a b = A a b) (s t : V) (hsK : s ∈ K) (n : ℕ)
    (hR : ∀ y, G.dist t y + G.dist s y + 1 ≤ n → y ∈ K) :
    ∀ (k : ℕ) (y : V) (hy : y ∈ K), G.dist t y + k ≤ n →
      F27.chebV A k y s = F27.chebV AK k ⟨y, hy⟩ ⟨s, hsK⟩ := by
  suffices h : ∀ k : ℕ, (∀ (y : V) (hy : y ∈ K), G.dist t y + k ≤ n →
      F27.chebV A k y s = F27.chebV AK k ⟨y, hy⟩ ⟨s, hsK⟩) ∧
      (∀ (y : V) (hy : y ∈ K), G.dist t y + (k + 1) ≤ n →
        F27.chebV A (k + 1) y s = F27.chebV AK (k + 1) ⟨y, hy⟩ ⟨s, hsK⟩) from fun k => (h k).1
  intro k
  induction k with
  | zero =>
    refine ⟨fun y hy _ => ?_, fun y hy _ => ?_⟩
    · rw [F27.Glue.chebV_zero, F27.Glue.chebV_zero, Matrix.zero_apply, Matrix.zero_apply]
    · show (1 : Matrix V V ℝ) y s = (1 : Matrix K K ℝ) ⟨y, hy⟩ ⟨s, hsK⟩
      by_cases h : y = s
      · subst h
        simp
      · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (fun e => h (congrArg Subtype.val e))]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    show ∀ (y : V) (hy : y ∈ K), G.dist t y + (k + 2) ≤ n →
      F27.chebV A (k + 2) y s = F27.chebV AK (k + 2) ⟨y, hy⟩ ⟨s, hsK⟩
    intro y hy hyn
    have hvan : ∀ z ∈ (Finset.univ : Finset V), z ∉ K.toFinset →
        A y z * F27.chebV A (k + 1) z s = 0 := by
      intro z _ hz
      by_contra h
      have hadj := hA y z (left_ne_zero_of_mul h)
      have hd1 := chebV_support G hconn A hA s (k + 1) z (right_ne_zero_of_mul h)
      have hd2 := dist_le_of_adj hconn t hadj
      exact hz (Set.mem_toFinset.mpr (hR z (by omega)))
    have hsum : ∑ z, A y z * F27.chebV A (k + 1) z s =
        ∑ z : K, AK ⟨y, hy⟩ z * F27.chebV AK (k + 1) z ⟨s, hsK⟩ := by
      calc ∑ z, A y z * F27.chebV A (k + 1) z s
          = ∑ z ∈ K.toFinset, A y z * F27.chebV A (k + 1) z s :=
            (Finset.sum_subset (f := fun z => A y z * F27.chebV A (k + 1) z s)
              (Finset.subset_univ K.toFinset) hvan).symm
        _ = ∑ z : K, A y z * F27.chebV A (k + 1) z s :=
            Finset.sum_subtype K.toFinset (fun z => Set.mem_toFinset)
              (fun z => A y z * F27.chebV A (k + 1) z s)
        _ = ∑ z : K, AK ⟨y, hy⟩ z * F27.chebV AK (k + 1) z ⟨s, hsK⟩ := by
            refine Finset.sum_congr rfl (fun z _ => ?_)
            have e : AK ⟨y, hy⟩ z = A y z := hAK ⟨y, hy⟩ z
            rw [e]
            by_cases h0 : A y z = 0
            · rw [h0, zero_mul, zero_mul]
            · have hd2 := dist_le_of_adj hconn t (hA y z h0)
              rw [ih.2 z z.2 (by omega)]
    rw [chebV_add_two_apply A k y s, chebV_add_two_apply AK k ⟨y, hy⟩ ⟨s, hsK⟩,
      ih.1 y hy (by omega), hsum]

end Cheb

section Coxeter

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- Auxiliary statement. -/
theorem chebN_restrict [DecidableEq B] (M : CoxeterMatrix B) (K : Set B) (a b : K) :
    F27.chebN (restrictMatrix M K) a b = F27.chebN M a b := by
  by_cases h : a = b
  · subst h
    rw [F27.Glue.chebN_self, F27.Glue.chebN_self]
  · have h' : (a : B) ≠ b := fun e => h (Subtype.ext e)
    rw [F27.Glue.chebN_of_ne _ h, F27.Glue.chebN_of_ne _ h']
    rfl

/-- Auxiliary statement. -/
theorem holeRho_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (N : CoxeterMatrix ι) (a b : ι) :
    F27.holeRho N a b ((0 : ℕ) : ℤ) = 1 := by
  rw [F27.holeRho, ite_eq_right (by omega), Nat.cast_zero, Int.toNat_zero, mul_zero,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_inv,
    F27.Hole.constantCoeff_detPoly, F27.Hole.constantCoeff_detPoly, inv_one, mul_one]

/-- `π(s, t) > 0` for finite `W`: -/
theorem pathWeight_pos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (s t : B) :
    0 < F27.pathWeight M s t := by
  classical
  unfold F27.pathWeight
  apply Finset.prod_pos
  intro p hp
  have hadj := (Finset.mem_filter.mp hp).2.1
  obtain ⟨hne, h2⟩ := (F27.Glue.coxeterGraph_adj_iff M p.1 p.2).mp hadj
  have h0 := F27.Glue.coxeterMatrix_ne_zero cs p.1 p.2
  have h1 := M.off_diagonal p.1 p.2 hne
  have h3 : (3 : ℝ) ≤ (M p.1 p.2 : ℝ) := by exact_mod_cast (show 3 ≤ M p.1 p.2 by omega)
  have hpos : 0 < Real.cos (Real.pi / M p.1 p.2) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have : 0 < Real.pi / M p.1 p.2 := div_pos Real.pi_pos (by linarith)
      linarith [Real.pi_pos]
    · exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
  linarith

/-- (the ball contains the two-sided neighbourhood): -/
theorem mem_ballSet_of_le [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (s t : B) (l e : ℕ) (he : e ≤ l) (y : B)
    (hy : (F27.coxeterGraph M).dist s y + (F27.coxeterGraph M).dist y t ≤
      (F27.coxeterGraph M).dist s t + 2 * e) : y ∈ ballSet M s t l := by
  obtain ⟨c, hc⟩ := F27.Glue.exists_bipartition cs
  have hcol : ∀ u v : B, (F27.coxeterGraph M).Adj u v → c u ≠ c v := by
    intro u v huv hcuv
    have h := (F27.Glue.coxeterGraph_adj_iff M u v).mp huv
    exact h.2 (hc u v h.1 hcuv)
  obtain ⟨p, hp, hpy⟩ :=
    exists_near_path (F27.Glue.coxeterGraph_isAcyclic cs) hirr.2 c hcol s t y e hy
  rw [Glue.mem_ballSet_iff]
  refine ⟨p, ?_, ?_⟩
  · show p ∈ Finset.univ.filter fun v =>
      (coxeterGraph M).dist s v + (coxeterGraph M).dist v t = (coxeterGraph M).dist s t
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ p, hp⟩
  · exact le_trans hpy he

end Coxeter

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem locBall [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (s t : B) (l : ℕ) (s' t' : (ballSet M s t l : Set B)) (hs : (s' : B) = s) (ht : (t' : B) = t)
    (l' : ℕ) (hl : l' ≤ l) (hG : Defs.BallGFFacts M) :
    holeRho M s t (l' : ℤ) = holeRho (restrictMatrix M (ballSet M s t l : Set B)) s' t' (l' : ℤ) := by
  rw [Glue.holeRho_eq_F27, Glue.holeRho_eq_F27]
  have hconn : (F27.coxeterGraph M).Connected := hirr.2
  have hsK : s ∈ (ballSet M s t l : Set B) := by
    have h := s'.2
    rw [hs] at h
    exact h
  have htK : t ∈ (ballSet M s t l : Set B) := by
    have h := t'.2
    rw [ht] at h
    exact h
  have hs'' : s' = ⟨s, hsK⟩ := Subtype.ext hs
  have ht'' : t' = ⟨t, htK⟩ := Subtype.ext ht
  -- (a) the distance in the ball: `d_K(s', t') = d(s, t)`
  have hd : (F27.coxeterGraph (restrictMatrix M (ballSet M s t l : Set B))).dist s' t' =
      (F27.coxeterGraph M).dist s t := by
    have hgr : F27.coxeterGraph (restrictMatrix M (ballSet M s t l : Set B)) =
        (F27.coxeterGraph M).induce (ballSet M s t l : Set B) :=
      Glue.coxeterGraph_restrictMatrix M _
    rw [hgr]
    refine dist_induce_eq hconn _ (fun x hx => ?_) s' t' hs ht
    apply Finset.mem_coe.mpr
    apply Glue.pathSet_subset_ballSet M s t l
    show x ∈ Finset.univ.filter fun v =>
      (coxeterGraph M).dist s v + (coxeterGraph M).dist v t = (coxeterGraph M).dist s t
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ x, hx⟩
  -- (b) equal Chebyshev entries for `j = 2 e + d + 1`, `e ≤ l`
  have hkey : ∀ e ≤ l, F27.chebV (F27.chebN M) (2 * e + (F27.coxeterGraph M).dist s t + 1) t s =
      F27.chebV (F27.chebN (restrictMatrix M (ballSet M s t l : Set B)))
        (2 * e + (F27.coxeterGraph M).dist s t + 1) t' s' := by
    intro e he
    have hR : ∀ y, (F27.coxeterGraph M).dist t y + (F27.coxeterGraph M).dist s y + 1 ≤
        2 * e + (F27.coxeterGraph M).dist s t + 1 → y ∈ (ballSet M s t l : Set B) := by
      intro y hy
      have hyt : (F27.coxeterGraph M).dist y t = (F27.coxeterGraph M).dist t y := SimpleGraph.dist_comm
      exact Finset.mem_coe.mpr (mem_ballSet_of_le cs hirr s t l e he y (by omega))
    have h := chebV_local (F27.coxeterGraph M) hconn (F27.chebN M)
      (fun u v huv => F27.Glue.adj_of_chebN_ne_zero huv) (ballSet M s t l : Set B)
      (F27.chebN (restrictMatrix M (ballSet M s t l : Set B))) (chebN_restrict M _) s t hsK
      (2 * e + (F27.coxeterGraph M).dist s t + 1) hR (2 * e + (F27.coxeterGraph M).dist s t + 1) t htK
      (by rw [SimpleGraph.dist_self, zero_add])
    rw [hs'', ht'']
    exact h

  have hP : F27.Defs.PathGFFacts M := fun a b => F27.pathGF cs hirr a b
  have e1 : ∀ e : ℕ, F27.chebV (F27.chebN M) (2 * e + (F27.coxeterGraph M).dist s t + 1) t s =
      F27.pathWeight M s t * F27.holeRho M s t (e : ℤ) := fun e =>
    F27.Hole.chebV_eq_holeRho M hP s t _ _ (by omega) (fun _ => by rw [Int.toNat_natCast])
  have e2 : ∀ e : ℕ, F27.chebV (F27.chebN (restrictMatrix M (ballSet M s t l : Set B)))
      (2 * e + (F27.coxeterGraph M).dist s t + 1) t' s' =
      F27.pathWeight (restrictMatrix M (ballSet M s t l : Set B)) s' t' *
        F27.holeRho (restrictMatrix M (ballSet M s t l : Set B)) s' t' (e : ℤ) := fun e =>
    F27.Hole.chebV_eq_holeRho _ (hG s t l) s' t' _ _ (by rw [hd]; omega)
      (fun _ => by rw [hd, Int.toNat_natCast])
  -- (c) `l' = 0`: `π = π_K`; then cancel `π ≠ 0`
  have h0 := (e1 0).symm.trans ((hkey 0 (Nat.zero_le l)).trans (e2 0))
  rw [holeRho_zero, holeRho_zero, mul_one, mul_one] at h0
  have h1 := (e1 l').symm.trans ((hkey l' hl).trans (e2 l'))
  rw [← h0] at h1
  exact mul_left_cancel₀ (pathWeight_pos cs s t).ne' h1

end Exports

end LocBall

end F36
