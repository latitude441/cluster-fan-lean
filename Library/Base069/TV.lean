/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base069.Tree
public import Library.Base069.TwoBranch
public import Library.Base025.MainOpt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F69.TVAux

open F25 F25.TVGraph

section Uniform

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- Uniform bound: an edge of the Coxeter graph of a finite `W` whose label is not `3` has label at least `4`. -/
theorem four_le [Finite W] (cs : CoxeterSystem M W) {i j : B} (hij : (coxeterGraph M).Adj i j)
    (hnt : M i j ≠ 3) : 4 ≤ M i j := by
  obtain ⟨hne, hn2⟩ := Glue.coxeterGraph_adj_iff.mp hij
  have h0 := Glue.coxeterMatrix_ne_zero cs i j
  have h1 := M.off_diagonal i j hne
  omega

/-- (clause (a)): a node `j` of degree `3` and an edge `x - y` whose label is not `3`, with `x` nearer to
`j`, contradict finiteness: the test vector `α_n₁ + α_n₂ + 2 Σ_(geodesic j .. x) α + √2 α_y` (two neighbours
`n₁, n₂` of `j` off the geodesic and different from `y`) has `B ≤ 1 + 1 + 4 + 2 + 2 (0 - 1 - 1 - 2) = 0`. -/
theorem branchHeavy_false' [Finite W] (cs : CoxeterSystem M W)
    (hconn : (coxeterGraph M).Connected) (hF : Defs.ForestFacts (coxeterGraph M))
    {j x y : B} {N : Finset B} (hN : ∀ b, b ∈ N ↔ (coxeterGraph M).Adj j b) (hcard : N.card = 3)
    (hxy : (coxeterGraph M).Adj x y) (hnt : M x y ≠ 3)
    (hlt : (coxeterGraph M).dist j x < (coxeterGraph M).dist j y) : False := by
  classical
  obtain ⟨_, _, hF3, _⟩ := hF
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist j x
  have hpath := p.isPath_of_length_eq_dist hp
  have hjS : j ∈ p.support.toFinset := List.mem_toFinset.mpr p.start_mem_support
  have hxS : x ∈ p.support.toFinset := List.mem_toFinset.mpr p.end_mem_support
  have hyS : y ∉ p.support.toFinset := by
    intro hyS
    have := dist_start_lt p hp (List.mem_toFinset.mp hyS) hxy.ne.symm
    omega
  -- at most one neighbour of `j` lies on the geodesic or equals `y`
  have huniq : ∀ n ∈ N, ∀ n' ∈ N, (n ∈ p.support.toFinset ∨ n = y) →
      (n' ∈ p.support.toFinset ∨ n' = y) → n = n' := by
    by_cases hxj : x = j
    · have hS : ∀ n ∈ N, n ∉ p.support.toFinset := by
        intro n hn hnS
        have hle := dist_start_le p hp (List.mem_toFinset.mp hnS)
        rw [hxj, SimpleGraph.dist_self] at hle
        exact ((hN n).mp hn).ne (((hconn.preconnected j n).dist_eq_zero_iff).mp (by omega))
      intro n hn n' hn' hb hb'
      rcases hb with hb | hb
      · exact absurd hb (hS n hn)
      rcases hb' with hb' | hb'
      · exact absurd hb' (hS n' hn')
      rw [hb, hb']
    · have hyN : ∀ n ∈ N, n ≠ y := by
        intro n hn hny
        have hadj : (coxeterGraph M).Adj j y := by
          rw [← hny]
          exact (hN n).mp hn
        have h1 : (coxeterGraph M).dist j y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
        exact hxj (((hconn.preconnected j x).dist_eq_zero_iff).mp (by omega)).symm
      have hclose : ∀ n ∈ N, n ∈ p.support.toFinset →
          (coxeterGraph M).dist x n + 1 = (coxeterGraph M).dist x j := by
        intro n hn hnS
        have hadj : (coxeterGraph M).Adj j n := (hN n).mp hn
        have hlt' := dist_end_lt p hp (List.mem_toFinset.mp hnS) hadj.ne.symm
        have htri : (coxeterGraph M).dist j x ≤ (coxeterGraph M).dist j n + (coxeterGraph M).dist n x :=
          hconn.dist_triangle
        have h1 : (coxeterGraph M).dist j n = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
        have e1 : (coxeterGraph M).dist x n = (coxeterGraph M).dist n x := SimpleGraph.dist_comm
        have e2 : (coxeterGraph M).dist x j = (coxeterGraph M).dist j x := SimpleGraph.dist_comm
        omega
      intro n hn n' hn' hb hb'
      rcases hb with hb | hb
      · rcases hb' with hb' | hb'
        · exact hF3 x j n n' (hconn.preconnected x j) ((hN n).mp hn).symm ((hN n').mp hn').symm
            (hclose n hn hb) (hclose n' hn' hb')
        · exact absurd hb' (hyN n' hn')
      · exact absurd hb (hyN n hn)
  -- two neighbours of `j` off the geodesic and different from `y`
  obtain ⟨a1, a2, a3, h12, h13, h23, hN3⟩ := Finset.card_eq_three.mp hcard
  have m1 : a1 ∈ N := by rw [hN3]; simp
  have m2 : a2 ∈ N := by rw [hN3]; simp
  have m3 : a3 ∈ N := by rw [hN3]; simp
  obtain ⟨n1, n2, hn1, hn2, hn12, ga, gb⟩ : ∃ n1 n2, n1 ∈ N ∧ n2 ∈ N ∧ n1 ≠ n2 ∧
      ¬(n1 ∈ p.support.toFinset ∨ n1 = y) ∧ ¬(n2 ∈ p.support.toFinset ∨ n2 = y) := by
    by_cases b1 : a1 ∈ p.support.toFinset ∨ a1 = y
    · exact ⟨a2, a3, m2, m3, h23, fun b2 => h12 (huniq a1 m1 a2 m2 b1 b2),
        fun b3 => h13 (huniq a1 m1 a3 m3 b1 b3)⟩
    · by_cases b2 : a2 ∈ p.support.toFinset ∨ a2 = y
      · exact ⟨a1, a3, m1, m3, h13, b1, fun b3 => h23 (huniq a2 m2 a3 m3 b2 b3)⟩
      · exact ⟨a1, a2, m1, m2, h12, b1, b2⟩
  rw [not_or] at ga gb
  have gaS : n1 ∉ p.support.toFinset := ga.1
  have gbS : n2 ∉ p.support.toFinset := gb.1
  have gay : n1 ≠ y := ga.2
  have gby : n2 ≠ y := gb.2
  have hn1j : (coxeterGraph M).Adj n1 j := ((hN n1).mp hn1).symm
  have hn2j : (coxeterGraph M).Adj n2 j := ((hN n2).mp hn2).symm
  have hqyx : 4 ≤ M y x := by
    have := four_le cs hxy hnt
    rwa [M.symmetric] at this
  -- the test vector
  obtain ⟨U, hU⟩ : ∃ U : B →₀ ℝ, U = ∑ z ∈ p.support.toFinset, (2 : ℝ) • simpleRoot z := ⟨_, rfl⟩
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hUU : CoxeterMatrix.geometricForm M U U ≤ 4 := by
    have h := path_self_le (M := M) 2 (by norm_num) p hpath
    rw [← hU] at h
    linarith
  have h1U : CoxeterMatrix.geometricForm M (simpleRoot n1) U ≤ -1 := by
    have h := path_off_le (M := M) 2 (by norm_num) p.support.toFinset gaS hjS
    rw [← hU] at h
    linarith [TV.edge_le hn1j]
  have h2U : CoxeterMatrix.geometricForm M (simpleRoot n2) U ≤ -1 := by
    have h := path_off_le (M := M) 2 (by norm_num) p.support.toFinset gbS hjS
    rw [← hU] at h
    linarith [TV.edge_le hn2j]
  have hyU : Real.sqrt 2 * CoxeterMatrix.geometricForm M (simpleRoot y) U ≤ -2 := by
    have h := path_off_le (M := M) 2 (by norm_num) p.support.toFinset hyS hxS
    rw [← hU] at h
    have h' := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg 2)
    linarith [sqrt_two_mul_gram_le (M := M) hqyx]
  have f12 := Glue.geometricForm_simpleRoot_nonpos (M := M) hn12
  have f14 := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 2)
    (Glue.geometricForm_simpleRoot_nonpos (M := M) gay)
  have f24 := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 2)
    (Glue.geometricForm_simpleRoot_nonpos (M := M) gby)
  have hsum := form_add4 (M := M) ((1 : ℝ) • simpleRoot n1) ((1 : ℝ) • simpleRoot n2) U
    (Real.sqrt 2 • simpleRoot y)
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Glue.geometricForm_simpleRoot_self] at hsum
  rw [Glue.geometricForm_comm U (simpleRoot y)] at hsum
  apply false_of_form_nonpos cs (b := n1)
    (X := (1 : ℝ) • simpleRoot n1 + (1 : ℝ) • simpleRoot n2 + U + Real.sqrt 2 • simpleRoot y)
  · rw [hU]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Glue.simpleRoot_apply_self,
      Glue.simpleRoot_apply_of_ne hn12, Glue.simpleRoot_apply_of_ne gay,
      sum_apply_of_notMem (2 : ℝ) p.support.toFinset gaS]
    norm_num
  · rw [hsum]
    linarith

/-- (clause (b)): two edges `s - a`, `t - e` whose labels are not `3`, where `(s, t)` is a nearest pair of
their ends and the edges differ: the test vector `α_a + √2 Σ_(geodesic s .. t) α + α_e` has
`B ≤ 1 + 2 + 1 + 2 (-1 + 0 - 1) = 0`. -/
theorem twoHeavy_false' [Finite W] (cs : CoxeterSystem M W)
    (hconn : (coxeterGraph M).Connected) {s a t e : B}
    (hsa : (coxeterGraph M).Adj s a) (hte : (coxeterGraph M).Adj t e) (hntsa : M s a ≠ 3)
    (hntte : M t e ≠ 3)
    (m1 : (coxeterGraph M).dist s t ≤ (coxeterGraph M).dist a t)
    (m2 : (coxeterGraph M).dist s t ≤ (coxeterGraph M).dist s e)
    (m3 : (coxeterGraph M).dist s t ≤ (coxeterGraph M).dist a e)
    (hne : ¬ (s = t ∧ a = e)) : False := by
  classical
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist s t
  have hpath := p.isPath_of_length_eq_dist hp
  have hsS : s ∈ p.support.toFinset := List.mem_toFinset.mpr p.start_mem_support
  have htS : t ∈ p.support.toFinset := List.mem_toFinset.mpr p.end_mem_support
  have haS : a ∉ p.support.toFinset := by
    intro haS
    have := dist_end_lt p hp (List.mem_toFinset.mp haS) hsa.ne.symm
    omega
  have heS : e ∉ p.support.toFinset := by
    intro heS
    have := dist_start_lt p hp (List.mem_toFinset.mp heS) hte.ne.symm
    omega
  have hae : a ≠ e := by
    intro hae
    rw [hae, SimpleGraph.dist_self] at m3
    exact hne ⟨((hconn.preconnected s t).dist_eq_zero_iff).mp (by omega), hae⟩
  have hqas : 4 ≤ M a s := by
    have := four_le cs hsa hntsa
    rwa [M.symmetric] at this
  have hqet : 4 ≤ M e t := by
    have := four_le cs hte hntte
    rwa [M.symmetric] at this
  obtain ⟨U, hU⟩ : ∃ U : B →₀ ℝ, U = ∑ x ∈ p.support.toFinset, Real.sqrt 2 • simpleRoot x := ⟨_, rfl⟩
  have hUU : CoxeterMatrix.geometricForm M U U ≤ 2 := by
    have h := path_self_le (M := M) (Real.sqrt 2) (Real.sqrt_nonneg 2) p hpath
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← hU] at h
    exact h
  have haU : CoxeterMatrix.geometricForm M (simpleRoot a) U ≤ -1 := by
    have h := path_off_le (M := M) (Real.sqrt 2) (Real.sqrt_nonneg 2) p.support.toFinset haS hsS
    rw [← hU] at h
    linarith [sqrt_two_mul_gram_le (M := M) hqas]
  have heU : CoxeterMatrix.geometricForm M (simpleRoot e) U ≤ -1 := by
    have h := path_off_le (M := M) (Real.sqrt 2) (Real.sqrt_nonneg 2) p.support.toFinset heS htS
    rw [← hU] at h
    linarith [sqrt_two_mul_gram_le (M := M) hqet]
  have hae' := Glue.geometricForm_simpleRoot_nonpos (M := M) hae
  have hsum := form_add3 (M := M) ((1 : ℝ) • simpleRoot a) U ((1 : ℝ) • simpleRoot e)
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Glue.geometricForm_simpleRoot_self] at hsum
  rw [Glue.geometricForm_comm U (simpleRoot e)] at hsum
  apply false_of_form_nonpos cs (b := a) (X := (1 : ℝ) • simpleRoot a + U + (1 : ℝ) • simpleRoot e)
  · rw [hU]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Glue.simpleRoot_apply_self,
      Glue.simpleRoot_apply_of_ne hae, sum_apply_of_notMem (Real.sqrt 2) p.support.toFinset haS]
    norm_num
  · rw [hsum]
    linarith

/-- at a node of degree `3` every edge has label `3`. -/
theorem tvA [Finite W] (cs : CoxeterSystem M W) (hconn : (coxeterGraph M).Connected)
    (hF : Defs.ForestFacts (coxeterGraph M)) {j : B} {N : Finset B}
    (hN : ∀ b, b ∈ N ↔ (coxeterGraph M).Adj j b) (hcard : N.card = 3) {u v : B}
    (huv : (coxeterGraph M).Adj u v) : M u v = 3 := by
  by_contra hnt
  have hne := dist_ne_of_adj cs hconn hF (j := j) huv
  by_cases hlt : (coxeterGraph M).dist j u < (coxeterGraph M).dist j v
  · exact branchHeavy_false' cs hconn hF hN hcard huv hnt hlt
  · exact branchHeavy_false' cs hconn hF hN hcard huv.symm (by rwa [M.symmetric]) (by omega)

/-- at most one edge has a label other than `3`. -/
theorem tvB [Finite W] (cs : CoxeterSystem M W) (hconn : (coxeterGraph M).Connected) {u v u' v' : B}
    (huv : (coxeterGraph M).Adj u v) (hu'v' : (coxeterGraph M).Adj u' v') (hnt : M u v ≠ 3) (hnt' : M u' v' ≠ 3) :
    (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := by
  by_contra hne
  have hntvu : M v u ≠ 3 := by rwa [M.symmetric]
  have hntv'u' : M v' u' ≠ 3 := by rwa [M.symmetric]
  by_cases c1 : (coxeterGraph M).dist u u' ≤ (coxeterGraph M).dist v u' ∧
      (coxeterGraph M).dist u u' ≤ (coxeterGraph M).dist u v' ∧
      (coxeterGraph M).dist u u' ≤ (coxeterGraph M).dist v v'
  · exact twoHeavy_false' cs hconn huv hu'v' hnt hnt' c1.1 c1.2.1 c1.2.2 fun h => hne (Or.inl h)
  by_cases c2 : (coxeterGraph M).dist v u' ≤ (coxeterGraph M).dist u u' ∧
      (coxeterGraph M).dist v u' ≤ (coxeterGraph M).dist v v' ∧
      (coxeterGraph M).dist v u' ≤ (coxeterGraph M).dist u v'
  · exact twoHeavy_false' cs hconn huv.symm hu'v' hntvu hnt' c2.1 c2.2.1 c2.2.2
      fun h => hne (Or.inr ⟨h.2, h.1⟩)
  by_cases c3 : (coxeterGraph M).dist u v' ≤ (coxeterGraph M).dist v v' ∧
      (coxeterGraph M).dist u v' ≤ (coxeterGraph M).dist u u' ∧
      (coxeterGraph M).dist u v' ≤ (coxeterGraph M).dist v u'
  · exact twoHeavy_false' cs hconn huv hu'v'.symm hnt hntv'u' c3.1 c3.2.1 c3.2.2
      fun h => hne (Or.inr h)
  have c4 : (coxeterGraph M).dist v v' ≤ (coxeterGraph M).dist u v' ∧
      (coxeterGraph M).dist v v' ≤ (coxeterGraph M).dist v u' ∧
      (coxeterGraph M).dist v v' ≤ (coxeterGraph M).dist u u' := by
    simp only [not_and_or, not_le] at c1 c2 c3
    refine ⟨?_, ?_, ?_⟩ <;> omega
  exact twoHeavy_false' cs hconn huv.symm hu'v'.symm hntvu hntv'u' c4.1 c4.2.1 c4.2.2
    fun h => hne (Or.inl ⟨h.2, h.1⟩)

end Uniform

end F69.TVAux

namespace F69

namespace TV

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- a node has at most three neighbours. -/
theorem deg_le_three (Q : CoxFactor) (c : Q.B) :
    (Finset.univ.filter fun t => t ≠ c ∧ Q.M c t ≠ 2).card ≤ 3 := by
  refine (F25.tvStar Q.cs c (N := Finset.univ.filter fun t => t ≠ c ∧ Q.M c t ≠ 2) ?_).2.1
  intro b
  rw [Finset.mem_filter, F25.Glue.coxeterGraph_adj_iff]
  exact ⟨fun h => ⟨fun e => h.2.1 e.symm, h.2.2⟩, fun h => ⟨Finset.mem_univ _, fun e => h.1 e.symm, h.2⟩⟩

/-- if some node has at least three
neighbours, every bond of the diagram is `2` or `3`. -/
theorem branch_all_three (Q : CoxFactor) {c : Q.B}
    (hc : 3 ≤ (Finset.univ.filter fun t => t ≠ c ∧ Q.M c t ≠ 2).card) :
    ∀ i j : Q.B, i ≠ j → Q.M i j = 2 ∨ Q.M i j = 3 := by
  intro i j hij
  have hN : ∀ b, b ∈ (Finset.univ.filter fun t => t ≠ c ∧ Q.M c t ≠ 2) ↔ (F25.coxeterGraph Q.M).Adj c b := by
    intro b
    rw [Finset.mem_filter, F25.Glue.coxeterGraph_adj_iff]
    exact ⟨fun h => ⟨fun e => h.2.1 e.symm, h.2.2⟩, fun h => ⟨Finset.mem_univ _, fun e => h.1 e.symm, h.2⟩⟩
  have hcard : (Finset.univ.filter fun t => t ≠ c ∧ Q.M c t ≠ 2).card = 3 :=
    le_antisymm (deg_le_three Q c) hc
  by_cases h2 : Q.M i j = 2
  · exact Or.inl h2
  · have hadj : (F25.coxeterGraph Q.M).Adj i j := F25.Glue.coxeterGraph_adj_iff.mpr ⟨hij, h2⟩
    have hconn : (F25.coxeterGraph Q.M).Connected := Q.irr.2
    exact Or.inr (F69.TVAux.tvA Q.cs hconn
      (F25.Forest.forestFacts _ (F25.Glue.coxeterGraph_isAcyclic Q.cs)) hN hcard hadj)

/-- at most one bond is neither `2` nor
`3`. -/
theorem heavy_unique (Q : CoxFactor) {a s t b : Q.B} (has : a ≠ s) (htb : t ≠ b)
    (h1 : Q.M a s ≠ 2 ∧ Q.M a s ≠ 3) (h2 : Q.M t b ≠ 2 ∧ Q.M t b ≠ 3) :
    (a = t ∧ s = b) ∨ (a = b ∧ s = t) := by
  have hadj1 : (F25.coxeterGraph Q.M).Adj a s := F25.Glue.coxeterGraph_adj_iff.mpr ⟨has, h1.1⟩
  have hadj2 : (F25.coxeterGraph Q.M).Adj t b := F25.Glue.coxeterGraph_adj_iff.mpr ⟨htb, h2.1⟩
  have hconn : (F25.coxeterGraph Q.M).Connected := Q.irr.2
  exact F69.TVAux.tvB Q.cs hconn hadj1 hadj2 h1.2 h2.2

/-- the nodes fixed by a diagram automorphism form
ONE component.  (If `b ∉ C = comp Fix a`, an edge `y - x` leaving the component `D` of `b` in the complement of `C` ends
in `C`; `x - δ y` is a second bond from `C` into `D`, so `tree_one_edge` gives `δ y = y` and `y ∈ C`.) -/
theorem fix_connected (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ) {a b : Q.B}
    (ha : δ a = a) (hb : δ b = b) : b ∈ comp Q (Finset.univ.filter fun j => δ j = j) a := by
  obtain ⟨Fx, hFx⟩ : ∃ Fx : Finset Q.B, Fx = Finset.univ.filter fun j => δ j = j := ⟨_, rfl⟩
  rw [← hFx]
  have memF : ∀ j, j ∈ Fx ↔ δ j = j := fun j => by
    rw [hFx, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ j, h⟩⟩
  by_contra hbC
  obtain ⟨C, hC⟩ : ∃ C : Finset Q.B, C = comp Q Fx a := ⟨_, rfl⟩
  rw [← hC] at hbC
  have hCF : ∀ j ∈ C, δ j = j := fun j hj =>
    (memF j).mp (F69.Tree.comp_subset Q Fx a (by rw [← hC]; exact hj))
  have haC : a ∈ C := by
    rw [hC]
    exact F69.Tree.mem_comp_self Q ((memF a).mpr ha)
  obtain ⟨Y, hY⟩ : ∃ Y : Finset Q.B, Y = Finset.univ \ C := ⟨_, rfl⟩
  have memY : ∀ j, j ∈ Y ↔ j ∉ C := fun j => by
    rw [hY, Finset.mem_sdiff]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ j, h⟩⟩
  have hbY : b ∈ Y := (memY b).mpr hbC
  have haY : a ∉ Y := fun h => (memY a).mp h haC
  have hbD : b ∈ comp Q Y b := F69.Tree.mem_comp_self Q hbY
  have haD : a ∉ comp Q Y b := fun h => haY (F69.Tree.comp_subset Q Y b h)
  obtain ⟨y, x, hyD, hxD, hyx⟩ := F69.Tree.exists_edge_out Q (comp Q Y b) hbD haD
  have hyY : y ∈ Y := F69.Tree.comp_subset Q Y b hyD
  have hyx' : y ≠ x := fun e => hxD (e ▸ hyD)
  have hxC : x ∈ C := by
    by_contra hxC
    exact hxD (F69.Tree.mem_comp_of_adj Q hyD ((memY x).mpr hxC) hyx' hyx)
  have hxF : δ x = x := hCF x hxC
  have hCδ : ∀ j, δ j ∈ C ↔ j ∈ C := by
    intro j
    constructor
    · intro h
      have h' : δ j = j := δ.injective (hCF (δ j) h)
      rwa [h'] at h
    · intro h
      rwa [hCF j h]
  have hYδ : ∀ j, δ j ∈ Y ↔ j ∈ Y := fun j => by
    rw [memY, memY]
    exact not_congr (hCδ j)
  have hδyD : δ y ∈ comp Q Y b := by
    have h := (F69.Tree.mem_comp_perm Q δ hδ.1 hYδ (a := b) (b := y)).mpr hyD
    rwa [hb] at h
  have hMxy : Q.M x y ≠ 2 := by
    rw [Q.M.symmetric]
    exact hyx
  have hMxδy : Q.M x (δ y) ≠ 2 := by
    have h := hδ.1 x y
    rw [hxF] at h
    rw [h]
    exact hMxy
  have hdisj : Disjoint C Y := by
    rw [Finset.disjoint_left]
    intro j hjC hjY
    exact (memY j).mp hjY hjC
  have hxx : x ∈ comp Q C x := F69.Tree.mem_comp_self Q hxC
  have hδy : δ y ∈ comp Q Y y := by
    rw [F69.Tree.comp_eq_of_mem Q hyD]
    exact hδyD
  obtain ⟨-, hyy⟩ := F69.Tree.tree_one_edge Q hdisj hxx hδy hMxy hMxδy
  have hyF : y ∈ Fx := (memF y).mpr hyy.symm
  have hyC : y ∈ C := by
    rw [hC] at hxC ⊢
    exact F69.Tree.mem_comp_of_adj Q hxC hyF (Ne.symm hyx') hMxy
  exact (memY y).mp hyY hyC

/-- a fixed node `c` and a second fixed node `c'` give `c` a fixed
neighbour. -/
theorem exists_fixed_adj (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ) {c c' : Q.B}
    (hc : δ c = c) (hc' : δ c' = c') (hne : c ≠ c') : ∃ d, δ d = d ∧ c ≠ d ∧ Q.M c d ≠ 2 := by
  obtain ⟨d, hdX, hcd, hM⟩ := F69.Tree.exists_adj_of_mem_comp Q (fix_connected Q δ hδ hc hc') hne
  exact ⟨d, (Finset.mem_filter.mp hdX).2, hcd, hM⟩

/-- a fixed node `c` with a moved neighbour `z` and a fixed neighbour `d` has at least
three neighbours (`z`, `δ z`, `d`). -/
theorem three_le_deg_of_moved_adj (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ) {c z d : Q.B}
    (hc : δ c = c) (hz : δ z ≠ z) (hcz : Q.M c z ≠ 2) (hd : δ d = d) (hcd : c ≠ d) (hMcd : Q.M c d ≠ 2) :
    3 ≤ (Finset.univ.filter fun t => t ≠ c ∧ Q.M c t ≠ 2).card := by
  have hMcz' : Q.M c (δ z) ≠ 2 := by
    have h := hδ.1 c z
    rw [hc] at h
    rw [h]
    exact hcz
  have hzc : z ≠ c := fun e => hz (e ▸ hc)
  have hδzc : δ z ≠ c := fun e => hzc (δ.injective (e.trans hc.symm))
  have hzd : z ≠ d := fun e => hz (e ▸ hd)
  have hδzd : δ z ≠ d := fun e => hz (δ.injective (e ▸ hd))
  have h3' : 2 < (Finset.univ.filter fun t => t ≠ c ∧ Q.M c t ≠ 2).card :=
    Finset.two_lt_card.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzc, hcz⟩,
      δ z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hδzc, hMcz'⟩,
      d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => hcd e.symm, hMcd⟩, fun e => hz e.symm, hzd, hδzd⟩
  omega

/-- beside a node of degree at least three, every node
has at most two neighbours. -/
theorem deg_le_two_of_ne (Q : CoxFactor) {b j : Q.B}
    (hb : 3 ≤ (Finset.univ.filter fun t => t ≠ b ∧ Q.M b t ≠ 2).card) (hj : j ≠ b) :
    (Finset.univ.filter fun t => t ≠ j ∧ Q.M j t ≠ 2).card ≤ 2 := by
  by_contra h
  exact F69.TwoBranch.two_branch_false Q (Ne.symm hj) hb (by omega)

end TV

end F69
