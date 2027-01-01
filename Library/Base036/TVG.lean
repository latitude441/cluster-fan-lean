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

namespace TVG

section Numbers

/-- `cos (π / m) ≥ √3 / 2` for `m ≥ 6` (monotonicity of `cos` on `[0, π]`, `cos (π / 6) = √3 / 2`). -/
theorem sqrt_three_div_two_le_cos {m : ℕ} (hm : 6 ≤ m) :
    Real.sqrt 3 / 2 ≤ Real.cos (Real.pi / (m : ℝ)) := by
  have hm' : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpi := Real.pi_pos
  have h1 : Real.pi / (m : ℝ) ≤ Real.pi / 6 := div_le_div_of_nonneg_left hpi.le (by norm_num) hm'
  have h0 : 0 ≤ Real.pi / (m : ℝ) := div_nonneg hpi.le (by linarith)
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) h1
  rwa [Real.cos_pi_div_six] at hc

end Numbers

section GramFacts

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem four_le [Finite W] (cs : CoxeterSystem M W) {i j : B} (hij : (F25.coxeterGraph M).Adj i j)
    (hnt : M i j ≠ 3) : 4 ≤ M i j := by
  obtain ⟨hne, hn2⟩ := F25.Glue.coxeterGraph_adj_iff.mp hij
  have h0 : M i j ≠ 0 := F25.Glue.coxeterMatrix_ne_zero cs i j
  have h1 : M i j ≠ 1 := M.off_diagonal i j hne
  omega

/-- a label at least `6` gives `√3 · B(α_i, α_j) ≤ -3/2` (as `B(α_i, α_j) = -cos (π / M i j)` and
`cos (π / M i j) ≥ √3 / 2`). -/
theorem sqrt_three_mul_gram_le {i j : B} (hsix : 6 ≤ M i j) :
    Real.sqrt 3 * F25.CoxeterMatrix.geometricForm M (F25.simpleRoot i) (F25.simpleRoot j) ≤ -3 / 2 := by
  rw [F25.Glue.geometricForm_simpleRoot_simpleRoot]
  have hc := sqrt_three_div_two_le_cos hsix
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hm := mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg 3)
  linarith

end GramFacts

section TestVectors

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- 6 ≤ M u v`
and `sqrt_three_mul_gram_le`): a label at least `6` on `u - v` and a neighbour `z ≠ v` of `u` contradict finiteness
(test vector `α_z + 2 α_u + √3 α_v`: `B ≤ 8 + 2 (2 · (-1/2) + 0 - 3) = 0`). -/
theorem six_le_false [Finite W] (cs : CoxeterSystem M W) {z u v : B} (hzu : (F25.coxeterGraph M).Adj z u)
    (hzv : z ≠ v) (hsix : 6 ≤ M u v) : False := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsum := F25.TVGraph.form_add3 (M := M) ((1 : ℝ) • F25.simpleRoot z) ((2 : ℝ) • F25.simpleRoot u)
    (Real.sqrt 3 • F25.simpleRoot v)
  simp only [F25.TV.form_smul_smul, F25.Glue.geometricForm_simpleRoot_self] at hsum
  have f12 := F25.TV.edge_le hzu
  have f13 := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 3)
    (F25.Glue.geometricForm_simpleRoot_nonpos (M := M) hzv)
  have f23 := sqrt_three_mul_gram_le (M := M) hsix
  apply F25.TVGraph.false_of_form_nonpos cs (b := z)
    (X := (1 : ℝ) • F25.simpleRoot z + (2 : ℝ) • F25.simpleRoot u + Real.sqrt 3 • F25.simpleRoot v)
  · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, F25.Glue.simpleRoot_apply_self,
      F25.Glue.simpleRoot_apply_of_ne hzu.ne, F25.Glue.simpleRoot_apply_of_ne hzv]
    norm_num
  · rw [hsum]
    linarith

/-- (clause (a); a node `j` of degree `3` and an edge `x - y`
whose label is not `3`, with `x` nearer to `j`, contradict finiteness (test vector
`α_n₁ + α_n₂ + 2 Σ_(geodesic j .. x) α + √2 α_y`). -/
theorem branchHeavy_false [Finite W] (cs : CoxeterSystem M W)
    (hconn : (F25.coxeterGraph M).Connected) (hF : F25.Defs.ForestFacts (F25.coxeterGraph M))
    {j x y : B} {N : Finset B} (hN : ∀ b, b ∈ N ↔ (F25.coxeterGraph M).Adj j b) (hcard : N.card = 3)
    (hxy : (F25.coxeterGraph M).Adj x y) (hnt : M x y ≠ 3)
    (hlt : (F25.coxeterGraph M).dist j x < (F25.coxeterGraph M).dist j y) : False := by
  classical
  obtain ⟨_, _, hF3, _⟩ := hF
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist j x
  have hpath := p.isPath_of_length_eq_dist hp
  have hjS : j ∈ p.support.toFinset := List.mem_toFinset.mpr p.start_mem_support
  have hxS : x ∈ p.support.toFinset := List.mem_toFinset.mpr p.end_mem_support
  have hyS : y ∉ p.support.toFinset := by
    intro hyS
    have := F25.TVGraph.dist_start_lt p hp (List.mem_toFinset.mp hyS) hxy.ne.symm
    omega
  -- at most one neighbour of `j` lies on the geodesic or equals `y`
  have huniq : ∀ n ∈ N, ∀ n' ∈ N, (n ∈ p.support.toFinset ∨ n = y) →
      (n' ∈ p.support.toFinset ∨ n' = y) → n = n' := by
    by_cases hxj : x = j
    · have hS : ∀ n ∈ N, n ∉ p.support.toFinset := by
        intro n hn hnS
        have hle := F25.TVGraph.dist_start_le p hp (List.mem_toFinset.mp hnS)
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
        have hadj : (F25.coxeterGraph M).Adj j y := by
          rw [← hny]
          exact (hN n).mp hn
        have h1 : (F25.coxeterGraph M).dist j y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
        exact hxj (((hconn.preconnected j x).dist_eq_zero_iff).mp (by omega)).symm
      have hclose : ∀ n ∈ N, n ∈ p.support.toFinset →
          (F25.coxeterGraph M).dist x n + 1 = (F25.coxeterGraph M).dist x j := by
        intro n hn hnS
        have hadj : (F25.coxeterGraph M).Adj j n := (hN n).mp hn
        have hlt' := F25.TVGraph.dist_end_lt p hp (List.mem_toFinset.mp hnS) hadj.ne.symm
        have htri : (F25.coxeterGraph M).dist j x ≤
            (F25.coxeterGraph M).dist j n + (F25.coxeterGraph M).dist n x :=
          hconn.dist_triangle
        have h1 : (F25.coxeterGraph M).dist j n = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
        have e1 : (F25.coxeterGraph M).dist x n = (F25.coxeterGraph M).dist n x := SimpleGraph.dist_comm
        have e2 : (F25.coxeterGraph M).dist x j = (F25.coxeterGraph M).dist j x := SimpleGraph.dist_comm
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
  have hn1j : (F25.coxeterGraph M).Adj n1 j := ((hN n1).mp hn1).symm
  have hn2j : (F25.coxeterGraph M).Adj n2 j := ((hN n2).mp hn2).symm
  have hqyx : 4 ≤ M y x := by
    have := four_le cs hxy hnt
    rwa [M.symmetric] at this
  -- the test vector
  obtain ⟨U, hU⟩ : ∃ U : B →₀ ℝ, U = ∑ z ∈ p.support.toFinset, (2 : ℝ) • F25.simpleRoot z := ⟨_, rfl⟩
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hUU : F25.CoxeterMatrix.geometricForm M U U ≤ 4 := by
    have h := F25.TVGraph.path_self_le (M := M) 2 (by norm_num) p hpath
    rw [← hU] at h
    linarith
  have h1U : F25.CoxeterMatrix.geometricForm M (F25.simpleRoot n1) U ≤ -1 := by
    have h := F25.TVGraph.path_off_le (M := M) 2 (by norm_num) p.support.toFinset gaS hjS
    rw [← hU] at h
    linarith [F25.TV.edge_le hn1j]
  have h2U : F25.CoxeterMatrix.geometricForm M (F25.simpleRoot n2) U ≤ -1 := by
    have h := F25.TVGraph.path_off_le (M := M) 2 (by norm_num) p.support.toFinset gbS hjS
    rw [← hU] at h
    linarith [F25.TV.edge_le hn2j]
  have hyU : Real.sqrt 2 * F25.CoxeterMatrix.geometricForm M (F25.simpleRoot y) U ≤ -2 := by
    have h := F25.TVGraph.path_off_le (M := M) 2 (by norm_num) p.support.toFinset hyS hxS
    rw [← hU] at h
    have h' := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg 2)
    linarith [F25.TVGraph.sqrt_two_mul_gram_le (M := M) hqyx]
  have f12 := F25.Glue.geometricForm_simpleRoot_nonpos (M := M) hn12
  have f14 := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 2)
    (F25.Glue.geometricForm_simpleRoot_nonpos (M := M) gay)
  have f24 := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 2)
    (F25.Glue.geometricForm_simpleRoot_nonpos (M := M) gby)
  have hsum := F25.TVGraph.form_add4 (M := M) ((1 : ℝ) • F25.simpleRoot n1) ((1 : ℝ) • F25.simpleRoot n2) U
    (Real.sqrt 2 • F25.simpleRoot y)
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, F25.Glue.geometricForm_simpleRoot_self] at hsum
  rw [F25.Glue.geometricForm_comm U (F25.simpleRoot y)] at hsum
  apply F25.TVGraph.false_of_form_nonpos cs (b := n1)
    (X := (1 : ℝ) • F25.simpleRoot n1 + (1 : ℝ) • F25.simpleRoot n2 + U + Real.sqrt 2 • F25.simpleRoot y)
  · rw [hU]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, F25.Glue.simpleRoot_apply_self,
      F25.Glue.simpleRoot_apply_of_ne hn12, F25.Glue.simpleRoot_apply_of_ne gay,
      F25.TVGraph.sum_apply_of_notMem (2 : ℝ) p.support.toFinset gaS]
    norm_num
  · rw [hsum]
    linarith

/-- (clause (b); two edges `s - a`, `t - e` whose labels are
not `3`, where `(s, t)` is a nearest pair of their ends and the edges differ, contradict finiteness (test vector
`α_a + √2 Σ_(geodesic s .. t) α + α_e`). -/
theorem twoHeavy_false [Finite W] (cs : CoxeterSystem M W)
    (hconn : (F25.coxeterGraph M).Connected) {s a t e : B}
    (hsa : (F25.coxeterGraph M).Adj s a) (hte : (F25.coxeterGraph M).Adj t e) (hntsa : M s a ≠ 3)
    (hntte : M t e ≠ 3)
    (m1 : (F25.coxeterGraph M).dist s t ≤ (F25.coxeterGraph M).dist a t)
    (m2 : (F25.coxeterGraph M).dist s t ≤ (F25.coxeterGraph M).dist s e)
    (m3 : (F25.coxeterGraph M).dist s t ≤ (F25.coxeterGraph M).dist a e)
    (hne : ¬ (s = t ∧ a = e)) : False := by
  classical
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist s t
  have hpath := p.isPath_of_length_eq_dist hp
  have hsS : s ∈ p.support.toFinset := List.mem_toFinset.mpr p.start_mem_support
  have htS : t ∈ p.support.toFinset := List.mem_toFinset.mpr p.end_mem_support
  have haS : a ∉ p.support.toFinset := by
    intro haS
    have := F25.TVGraph.dist_end_lt p hp (List.mem_toFinset.mp haS) hsa.ne.symm
    omega
  have heS : e ∉ p.support.toFinset := by
    intro heS
    have := F25.TVGraph.dist_start_lt p hp (List.mem_toFinset.mp heS) hte.ne.symm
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
  obtain ⟨U, hU⟩ : ∃ U : B →₀ ℝ, U = ∑ x ∈ p.support.toFinset, Real.sqrt 2 • F25.simpleRoot x := ⟨_, rfl⟩
  have hUU : F25.CoxeterMatrix.geometricForm M U U ≤ 2 := by
    have h := F25.TVGraph.path_self_le (M := M) (Real.sqrt 2) (Real.sqrt_nonneg 2) p hpath
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← hU] at h
    exact h
  have haU : F25.CoxeterMatrix.geometricForm M (F25.simpleRoot a) U ≤ -1 := by
    have h := F25.TVGraph.path_off_le (M := M) (Real.sqrt 2) (Real.sqrt_nonneg 2) p.support.toFinset haS hsS
    rw [← hU] at h
    linarith [F25.TVGraph.sqrt_two_mul_gram_le (M := M) hqas]
  have heU : F25.CoxeterMatrix.geometricForm M (F25.simpleRoot e) U ≤ -1 := by
    have h := F25.TVGraph.path_off_le (M := M) (Real.sqrt 2) (Real.sqrt_nonneg 2) p.support.toFinset heS htS
    rw [← hU] at h
    linarith [F25.TVGraph.sqrt_two_mul_gram_le (M := M) hqet]
  have hae' := F25.Glue.geometricForm_simpleRoot_nonpos (M := M) hae
  have hsum := F25.TVGraph.form_add3 (M := M) ((1 : ℝ) • F25.simpleRoot a) U ((1 : ℝ) • F25.simpleRoot e)
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, F25.Glue.geometricForm_simpleRoot_self] at hsum
  rw [F25.Glue.geometricForm_comm U (F25.simpleRoot e)] at hsum
  apply F25.TVGraph.false_of_form_nonpos cs (b := a)
    (X := (1 : ℝ) • F25.simpleRoot a + U + (1 : ℝ) • F25.simpleRoot e)
  · rw [hU]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, F25.Glue.simpleRoot_apply_self,
      F25.Glue.simpleRoot_apply_of_ne hae, F25.TVGraph.sum_apply_of_notMem (Real.sqrt 2) p.support.toFinset haS]
    norm_num
  · rw [hsum]
    linarith

end TestVectors

section Assembly

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `four_le cs` for `four_le_of_heavy hcr`, `six_le_false` for `six_false`; (d) for every label `≥ 6`. -/
theorem tvGraph_F25 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : F25.IsIrreducible M)
    (hF : F25.Defs.ForestFacts (F25.coxeterGraph M)) :
    (∀ (j : B) (N : Finset B), (∀ b, b ∈ N ↔ (F25.coxeterGraph M).Adj j b) → N.card = 3 →
        ∀ u v, (F25.coxeterGraph M).Adj u v → M u v = 3) ∧
      (∀ u v u' v', (F25.coxeterGraph M).Adj u v → (F25.coxeterGraph M).Adj u' v' → M u v ≠ 3 →
        M u' v' ≠ 3 → (u = u' ∧ v = v') ∨ (u = v' ∧ v = u')) ∧
      (∀ u v x y, (F25.coxeterGraph M).Adj u v → M u v ≠ 3 → (F25.coxeterGraph M).Adj u x → x ≠ v →
        (F25.coxeterGraph M).Adj v y → y ≠ u → Fintype.card B = 4) ∧
      (∀ u v, u ≠ v → 6 ≤ M u v → Fintype.card B = 2) := by
  classical
  obtain ⟨_, hconn⟩ := hirr
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (a): at a node of degree `3` every edge has label `3`
    intro j N hN hcard u v huv
    by_contra hnt
    have hne := F25.TVGraph.dist_ne_of_adj cs hconn hF (j := j) huv
    by_cases hlt : (F25.coxeterGraph M).dist j u < (F25.coxeterGraph M).dist j v
    · exact branchHeavy_false cs hconn hF hN hcard huv hnt hlt
    · exact branchHeavy_false cs hconn hF hN hcard huv.symm (by rwa [M.symmetric]) (by omega)
  · -- (b): at most one edge has a label other than `3`
    intro u v u' v' huv hu'v' hnt hnt'
    by_contra hne
    have hntvu : M v u ≠ 3 := by rwa [M.symmetric]
    have hntv'u' : M v' u' ≠ 3 := by rwa [M.symmetric]
    by_cases c1 : (F25.coxeterGraph M).dist u u' ≤ (F25.coxeterGraph M).dist v u' ∧
        (F25.coxeterGraph M).dist u u' ≤ (F25.coxeterGraph M).dist u v' ∧
        (F25.coxeterGraph M).dist u u' ≤ (F25.coxeterGraph M).dist v v'
    · exact twoHeavy_false cs hconn huv hu'v' hnt hnt' c1.1 c1.2.1 c1.2.2 fun h => hne (Or.inl h)
    by_cases c2 : (F25.coxeterGraph M).dist v u' ≤ (F25.coxeterGraph M).dist u u' ∧
        (F25.coxeterGraph M).dist v u' ≤ (F25.coxeterGraph M).dist v v' ∧
        (F25.coxeterGraph M).dist v u' ≤ (F25.coxeterGraph M).dist u v'
    · exact twoHeavy_false cs hconn huv.symm hu'v' hntvu hnt' c2.1 c2.2.1 c2.2.2
        fun h => hne (Or.inr ⟨h.2, h.1⟩)
    by_cases c3 : (F25.coxeterGraph M).dist u v' ≤ (F25.coxeterGraph M).dist v v' ∧
        (F25.coxeterGraph M).dist u v' ≤ (F25.coxeterGraph M).dist u u' ∧
        (F25.coxeterGraph M).dist u v' ≤ (F25.coxeterGraph M).dist v u'
    · exact twoHeavy_false cs hconn huv hu'v'.symm hnt hntv'u' c3.1 c3.2.1 c3.2.2
        fun h => hne (Or.inr h)
    have c4 : (F25.coxeterGraph M).dist v v' ≤ (F25.coxeterGraph M).dist u v' ∧
        (F25.coxeterGraph M).dist v v' ≤ (F25.coxeterGraph M).dist v u' ∧
        (F25.coxeterGraph M).dist v v' ≤ (F25.coxeterGraph M).dist u u' := by
      simp only [not_and_or, not_le] at c1 c2 c3
      refine ⟨?_, ?_, ?_⟩ <;> omega
    exact twoHeavy_false cs hconn huv.symm hu'v'.symm hntvu hntv'u' c4.1 c4.2.1 c4.2.2
      fun h => hne (Or.inl ⟨h.2, h.1⟩)
  · -- (c): an edge with label other than `3` with further edges at both ends: exactly four nodes
    intro u v x y huv hnt hux hxv hvy hyu
    have hq : 4 ≤ M u v := four_le cs huv hnt
    have hq' : 4 ≤ M v u := by rwa [M.symmetric]
    have hxy : x ≠ y := by
      rintro rfl
      exact F25.TVGraph.triangle_false cs hux.symm huv hvy.symm
    have hall : ∀ w, w ∈ ({x, u, v, y} : Finset B) := by
      intro w
      by_contra hw
      obtain ⟨c, z, hc, hz, hcz⟩ :=
        F25.TVGraph.exists_edge_out hconn ({x, u, v, y} : Finset B) (a := x) (by simp) hw
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc hz
      obtain ⟨hzx, hzu, hzv, hzy⟩ := hz
      rcases hc with rfl | rfl | rfl | rfl
      · exact F25.TVGraph.heavyChain_false cs hcz.symm hux.symm hq hvy hzu hzv hzy hxv hxy hyu.symm
      · exact F25.TVGraph.heavyBranch_false cs hux.symm hcz.symm hq (Ne.symm hzx) hxv hzv
      · exact F25.TVGraph.heavyBranch_false cs hvy.symm hcz.symm hq' (Ne.symm hzy) hyu hzu
      · exact F25.TVGraph.heavyChain_false cs hcz.symm hvy.symm hq' hux hzv hzu hzx hyu hxy.symm hxv.symm
    have hcard4 : ({x, u, v, y} : Finset B).card = 4 := by
      have m1 : x ∉ ({u, v, y} : Finset B) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hux.ne.symm, hxv, hxy⟩
      have m2 : u ∉ ({v, y} : Finset B) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨huv.ne, hyu.symm⟩
      have e1 := Finset.card_insert_of_notMem m1
      have e2 := Finset.card_insert_of_notMem m2
      have e3 := Finset.card_pair hvy.ne
      omega
    rw [← Finset.card_univ, ← Finset.eq_univ_of_forall hall, hcard4]
  · -- (d): a label at least `6` forces exactly two nodes
    intro u v huv hsix
    have hsix' : 6 ≤ M v u := by rwa [M.symmetric]
    have hall : ∀ w, w ∈ ({u, v} : Finset B) := by
      intro w
      by_contra hw
      obtain ⟨c, z, hc, hz, hcz⟩ :=
        F25.TVGraph.exists_edge_out hconn ({u, v} : Finset B) (a := u) (by simp) hw
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc hz
      obtain ⟨hzu, hzv⟩ := hz
      rcases hc with rfl | rfl
      · exact six_le_false cs hcz.symm hzv hsix
      · exact six_le_false cs hcz.symm hzu hsix'
    rw [← Finset.card_univ, ← Finset.eq_univ_of_forall hall, Finset.card_pair huv]

end Assembly

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem tvGraph' [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) :
    (∀ (j : B) (N : Finset B), (∀ b, b ∈ N ↔ (coxeterGraph M).Adj j b) → N.card = 3 →
        ∀ u v, (coxeterGraph M).Adj u v → M u v = 3) ∧
      (∀ u v u' v', (coxeterGraph M).Adj u v → (coxeterGraph M).Adj u' v' → M u v ≠ 3 → M u' v' ≠ 3 →
        (u = u' ∧ v = v') ∨ (u = v' ∧ v = u')) ∧
      (∀ u v x y, (coxeterGraph M).Adj u v → M u v ≠ 3 → (coxeterGraph M).Adj u x → x ≠ v →
        (coxeterGraph M).Adj v y → y ≠ u → Fintype.card B = 4) ∧
      (∀ u v, u ≠ v → 6 ≤ M u v → Fintype.card B = 2) := by
  exact tvGraph_F25 cs ((Glue.isIrreducible_iff_F25 M).mp hirr)
    (F25.Forest.forestFacts _ (F25.Glue.coxeterGraph_isAcyclic cs))

end Exports

end TVG

end F36
