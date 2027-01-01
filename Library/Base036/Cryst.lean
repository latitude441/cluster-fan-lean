/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base036.Glue
public import Library.Base025.Forest

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F36

namespace Cryst

/-! ### (b) The lattice: the reflection formula on the generators `ℓ_j α_j` -/

section LatticeAux

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F27.Glue.geometricRepresentation_simple_apply cs i v

theorem mul_apply (cs : CoxeterSystem M W) (w w' : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * w') v =
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w' v) :=
  F27.Glue.geometricRepresentation_mul_apply cs w w' v

theorem one_apply (cs : CoxeterSystem M W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs 1 v = v :=
  F27.Glue.geometricRepresentation_one_apply cs v

/-- One generator: for the integer `k` with `2 ℓ_j B(α_j, α_i) = k ℓ_i`,
`σ(s_i)(ℓ_j α_j) = ℓ_j α_j - k • (ℓ_i α_i)`. -/
theorem simple_gen (cs : CoxeterSystem M W) (ℓ : B → ℝ) (i j : B) (k : ℤ)
    (hk : 2 * ℓ j * CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot i) = k * ℓ i) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) (ℓ j • simpleRoot j) =
      ℓ j • simpleRoot j - k • (ℓ i • simpleRoot i) := by
  rw [simple_apply, map_smul, smul_eq_mul, Glue.geometricForm_comm (simpleRoot i) (simpleRoot j)]
  congr 1
  rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul, ← hk, mul_assoc]

/-- `σ(s_i)` maps the lattice `Λ = ⟨ℓ_j α_j⟩` into itself (`AddSubgroup.closure_le` and `simple_gen`). -/
theorem closure_le_comap_simple (cs : CoxeterSystem M W) (ℓ : B → ℝ)
    (hℓ : ∀ i j, ∃ k : ℤ, 2 * ℓ i * CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = k * ℓ j)
    (i : B) :
    AddSubgroup.closure (Set.range fun j => ℓ j • simpleRoot j) ≤
      (AddSubgroup.closure (Set.range fun j => ℓ j • simpleRoot j)).comap
        (CoxeterSystem.geometricRepresentation cs (cs.simple i)).toAddMonoidHom := by
  rw [AddSubgroup.closure_le]
  rintro _ ⟨j, rfl⟩
  obtain ⟨k, hk⟩ := hℓ j i
  show CoxeterSystem.geometricRepresentation cs (cs.simple i) (ℓ j • simpleRoot j) ∈
    AddSubgroup.closure (Set.range fun j => ℓ j • simpleRoot j)
  rw [simple_gen cs ℓ i j k hk]
  have hj : ℓ j • simpleRoot j ∈ AddSubgroup.closure (Set.range fun j => ℓ j • simpleRoot j) :=
    AddSubgroup.subset_closure ⟨j, rfl⟩
  have hi : ℓ i • simpleRoot i ∈ AddSubgroup.closure (Set.range fun j => ℓ j • simpleRoot j) :=
    AddSubgroup.subset_closure ⟨i, rfl⟩
  exact AddSubgroup.sub_mem _ hj (AddSubgroup.zsmul_mem _ hi k)

end LatticeAux

section ForestAux

variable {V : Type*} {G : SimpleGraph V}

/-- The chosen root of the connected component of `x` (`Quot.out` of the component). -/
noncomputable def root (G : SimpleGraph V) (x : V) : V :=
  Quot.out (G.connectedComponentMk x)

/-- `x` is reachable from its root. -/
theorem root_reach (x : V) : G.Reachable (root G x) x :=
  SimpleGraph.ConnectedComponent.exact (Quot.out_eq (G.connectedComponentMk x))

/-- Two reachable nodes have the same root. -/
theorem root_eq {x y : V} (h : G.Reachable x y) : root G x = root G y := by
  unfold root
  rw [SimpleGraph.ConnectedComponent.sound h]

theorem exists_pred {b t : V} (h : G.Reachable b t) (hne : b ≠ t) :
    ∃ p, G.Adj p t ∧ G.dist b p + 1 = G.dist b t := by
  obtain ⟨q, hq⟩ := h.exists_walk_length_eq_dist
  have hq0 : q.length ≠ 0 := fun h0 => hne (SimpleGraph.Walk.eq_of_length_eq_zero h0)
  obtain ⟨p, hp, q', hqq, hq'⟩ := F25.Forest.geodesic_decomp q hq hq0
  refine ⟨p, hp, ?_⟩
  rw [← hq', ← hq, hqq, SimpleGraph.Walk.length_concat]

/-- The parent of `x`: a neighbour of `x` one step closer to the root of `x` (junk at the root). -/
noncomputable def par (G : SimpleGraph V) (x : V) : V :=
  @Classical.epsilon V ⟨x⟩ fun p => G.Adj p x ∧ G.dist (root G x) p + 1 = G.dist (root G x) x

/-- Off the root, the parent is a neighbour one step closer to the root. -/
theorem par_spec {x : V} (h : root G x ≠ x) :
    G.Adj (par G x) x ∧ G.dist (root G x) (par G x) + 1 = G.dist (root G x) x := by
  obtain ⟨p, hp⟩ := exists_pred (root_reach x) h
  exact Classical.epsilon_spec
    (p := fun p => G.Adj p x ∧ G.dist (root G x) p + 1 = G.dist (root G x) x) ⟨p, hp⟩

/-- The lengths by recursion along the parents: `lenAux r 0 x = 1`, `lenAux r (n + 1) x = r (par x) x · lenAux r n (par x)`. -/
noncomputable def lenAux (G : SimpleGraph V) (r : V → V → ℝ) : ℕ → V → ℝ
  | 0, _ => 1
  | n + 1, x => r (par G x) x * lenAux G r n (par G x)

/-- The length of `x`: the product of the edge weights `r` along the parent chain from the root to `x`. -/
noncomputable def len (G : SimpleGraph V) (r : V → V → ℝ) (x : V) : ℝ :=
  lenAux G r (G.dist (root G x) x) x

/-- Off the root: `len x = r (par x) x · len (par x)`. -/
theorem len_step (r : V → V → ℝ) {x : V} (h : root G x ≠ x) :
    len G r x = r (par G x) x * len G r (par G x) := by
  obtain ⟨hadj, hd⟩ := par_spec h
  have hroot : root G (par G x) = root G x := root_eq hadj.reachable
  unfold len
  rw [hroot, ← hd]
  rfl

/-- Positive edge weights give positive lengths. -/
theorem len_pos (r : V → V → ℝ) (hr : ∀ u v, G.Adj u v → 0 < r u v) (x : V) : 0 < len G r x := by
  suffices h : ∀ n : ℕ, ∀ x : V, G.dist (root G x) x = n → 0 < len G r x from h _ x rfl
  intro n
  induction n with
  | zero =>
    intro x hx
    unfold len
    rw [hx]
    show (0 : ℝ) < 1
    norm_num
  | succ n ih =>
    intro x hx
    have hne : root G x ≠ x := by
      intro h
      rw [h, SimpleGraph.dist_self] at hx
      omega
    obtain ⟨hadj, hd⟩ := par_spec hne
    rw [len_step r hne]
    refine mul_pos (hr _ _ hadj) (ih _ ?_)
    rw [root_eq hadj.reachable]
    omega

theorem len_edge (hG : G.IsAcyclic) (r : V → V → ℝ) {u v : V} (huv : G.Adj u v)
    (hd : G.dist (root G v) u + 1 = G.dist (root G v) v) : len G r v = r u v * len G r u := by
  have hne : root G v ≠ v := by
    intro h
    rw [h, SimpleGraph.dist_self] at hd
    omega
  obtain ⟨hadj, hd'⟩ := par_spec hne
  have hpu : par G v = u := F25.Forest.eq_of_pred hG (root_reach v) hadj huv hd' hd
  rw [len_step r hne, hpu]

/-- Three Booleans: `x = z ↔ y = z` forces `x = y`. -/
theorem bool_eq_of_iff {x y z : Bool} (h : x = z ↔ y = z) : x = y := by
  cases x <;> cases y <;> cases z <;> simp_all

theorem adj_dist (c : V → Bool) (hc : ∀ u v : V, G.Adj u v → c u ≠ c v) {b u v : V}
    (hbu : G.Reachable b u) (huv : G.Adj u v) :
    G.dist b v = G.dist b u + 1 ∨ G.dist b u = G.dist b v + 1 := by
  obtain ⟨hbv, h1⟩ := F25.Forest.reach_dist_le_of_adj huv hbu
  obtain ⟨-, h2⟩ := F25.Forest.reach_dist_le_of_adj huv.symm hbv
  have hu := F25.Forest.colour_eq_iff_even_dist c hc hbu
  have hv := F25.Forest.colour_eq_iff_even_dist c hc hbv
  have hne : G.dist b u ≠ G.dist b v := by
    intro heq
    rw [heq] at hu
    exact hc u v huv (bool_eq_of_iff (hu.trans hv.symm))
  omega

end ForestAux

/-! ### (a) The labels `3, 4, 6`: the edge ratios `2 cos (π / m) ∈ {1, √2, √3}` -/

section LabelAux

/-- For `m ∈ {3, 4, 6}`: `r = 2 cos (π / m) > 0` and `r · r = -k` for some `k ∈ {-1, -2, -3}`. -/
theorem label_facts {m : ℕ} (hm : m = 3 ∨ m = 4 ∨ m = 6) :
    0 < 2 * Real.cos (Real.pi / m) ∧ ∃ k : ℤ, (k = -1 ∨ k = -2 ∨ k = -3) ∧
      2 * Real.cos (Real.pi / m) * (2 * Real.cos (Real.pi / m)) = -(k : ℝ) := by
  rcases hm with rfl | rfl | rfl
  · have e : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [e, Real.cos_pi_div_three]
    refine ⟨by norm_num, -1, Or.inl rfl, by norm_num⟩
  · have e : ((4 : ℕ) : ℝ) = 4 := by norm_num
    rw [e, Real.cos_pi_div_four]
    have h2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hp := Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)
    refine ⟨by linarith, -2, Or.inr (Or.inl rfl), ?_⟩
    push_cast
    linear_combination h2
  · have e : ((6 : ℕ) : ℝ) = 6 := by norm_num
    rw [e, Real.cos_pi_div_six]
    have h3 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have hp := Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)
    refine ⟨by linarith, -3, Or.inr (Or.inr rfl), ?_⟩
    push_cast
    linear_combination h3

end LabelAux

/-! ### (a) The lengths of a crystallographic finite Coxeter system -/

section LengthsAux

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem exists_lengths [Finite W] (cs : CoxeterSystem M W)
    (hcr : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3 ∨ M i j = 4 ∨ M i j = 6) :
    ∃ ℓ : B → ℝ, (∀ i, 0 < ℓ i) ∧ ∀ i j, i ≠ j → ∃ k : ℤ, (k = 0 ∨ k = -1 ∨ k = -2 ∨ k = -3) ∧
      2 * ℓ i * CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = k * ℓ j := by
  have hG : (coxeterGraph M).IsAcyclic := Glue.coxeterGraph_isAcyclic cs
  obtain ⟨c, hc⟩ := Glue.exists_bipartition cs
  have hcol : ∀ u v, (coxeterGraph M).Adj u v → c u ≠ c v := by
    intro u v h hcuv
    obtain ⟨hne, h2⟩ := Glue.coxeterGraph_adj_iff.mp h
    exact h2 (hc u v hne hcuv)
  have hlab : ∀ u v, (coxeterGraph M).Adj u v → M u v = 3 ∨ M u v = 4 ∨ M u v = 6 := by
    intro u v h
    obtain ⟨hne, h2⟩ := Glue.coxeterGraph_adj_iff.mp h
    rcases hcr u v hne with h' | h' | h' | h'
    · exact absurd h' h2
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h')
  have hr : ∀ u v, (coxeterGraph M).Adj u v → 0 < (fun a b => 2 * Real.cos (Real.pi / M a b)) u v :=
    fun u v h => (label_facts (hlab u v h)).1
  refine ⟨len (coxeterGraph M) (fun a b => 2 * Real.cos (Real.pi / M a b)), fun i => len_pos _ hr i,
    fun i j hij => ?_⟩
  rw [Glue.geometricForm_simpleRoot_simpleRoot]
  by_cases hadj : (coxeterGraph M).Adj i j
  · have hroot : root (coxeterGraph M) i = root (coxeterGraph M) j := root_eq hadj.reachable
    rcases adj_dist c hcol (root_reach i) hadj with h | h
    · -- `d(ρ, j) = d(ρ, i) + 1`: `ℓ_j = 2 cos (π / M i j) ℓ_i`, `k = -1`
      have he := len_edge hG (fun a b => 2 * Real.cos (Real.pi / M a b)) hadj
        (by rw [← hroot]; exact h.symm)
      refine ⟨-1, Or.inr (Or.inl rfl), ?_⟩
      rw [he]
      push_cast
      ring
    · -- `d(ρ, i) = d(ρ, j) + 1`: `ℓ_i = 2 cos (π / M j i) ℓ_j`, `k = -(2 cos)² ∈ {-1, -2, -3}`
      have he := len_edge hG (fun a b => 2 * Real.cos (Real.pi / M a b)) hadj.symm h.symm
      obtain ⟨-, k, hk, hkr⟩ := label_facts (hlab i j hadj)
      refine ⟨k, Or.inr hk, ?_⟩
      rw [he]
      simp only [M.symmetric j i]
      have hk' : (k : ℝ) = -(2 * Real.cos (Real.pi / M i j) * (2 * Real.cos (Real.pi / M i j))) := by
        rw [hkr]; ring
      rw [hk']
      ring
  · have h2 : M i j = 2 := by
      by_contra h
      exact hadj (Glue.coxeterGraph_adj_iff.mpr ⟨hij, h⟩)
    refine ⟨0, Or.inl rfl, ?_⟩
    rw [h2]
    have e : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [e, Real.cos_pi_div_two]
    simp

end LengthsAux

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem crystPred [Finite W] (cs : CoxeterSystem M W)
    (hcr : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3 ∨ M i j = 4 ∨ M i j = 6) :
    IsCryst M ∧ ∃ ℓ : B → ℝ, (∀ i, 0 < ℓ i) ∧ ∀ i j, i ≠ j → ∃ k : ℤ, (k = 0 ∨ k = -1 ∨ k = -2 ∨ k = -3) ∧
      2 * ℓ i * CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = k * ℓ j := by
  obtain ⟨ℓ, hpos, hk⟩ := exists_lengths cs hcr
  refine ⟨⟨ℓ, hpos, fun i j => ?_⟩, ℓ, hpos, hk⟩
  by_cases hij : i = j
  · subst hij
    refine ⟨2, ?_⟩
    simp [Glue.geometricForm_simpleRoot_simpleRoot, Real.cos_pi]
  · obtain ⟨k, -, hk'⟩ := hk i j hij
    exact ⟨k, hk'⟩

theorem crystLattice (cs : CoxeterSystem M W) (ℓ : B → ℝ)
    (hℓ : ∀ i j, ∃ k : ℤ, 2 * ℓ i * CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = k * ℓ j)
    (w : W) :
    ∀ v ∈ AddSubgroup.closure (Set.range fun j => ℓ j • simpleRoot j),
      CoxeterSystem.geometricRepresentation cs w v ∈
        AddSubgroup.closure (Set.range fun j => ℓ j • simpleRoot j) := by
  refine cs.simple_induction_left
    (p := fun w => ∀ v ∈ AddSubgroup.closure (Set.range fun j => ℓ j • simpleRoot j),
      CoxeterSystem.geometricRepresentation cs w v ∈
        AddSubgroup.closure (Set.range fun j => ℓ j • simpleRoot j)) w ?_ ?_
  · intro v hv
    rw [one_apply]
    exact hv
  · intro w i ih v hv
    rw [mul_apply]
    exact closure_le_comap_simple cs ℓ hℓ i (ih v hv)

end Exports

end Cryst

end F36
