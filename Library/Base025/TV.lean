/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base025.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F25

namespace TV

section FormExpansion

variable {B : Type*} {M : CoxeterMatrix B}

/-- `B(a • x, b • y) = a b B(x, y)`. -/
theorem form_smul_smul (x y : B →₀ ℝ) (a b : ℝ) :
    CoxeterMatrix.geometricForm M (a • x) (b • y) = a * b * CoxeterMatrix.geometricForm M x y := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- `B(x, Σ_{b ∈ N} c_b α_b) = Σ_{b ∈ N} c_b B(x, α_b)`. -/
theorem form_sum_right (x : B →₀ ℝ) (N : Finset B) (c : B → ℝ) :
    CoxeterMatrix.geometricForm M x (∑ b ∈ N, c b • simpleRoot b) =
      ∑ b ∈ N, c b * CoxeterMatrix.geometricForm M x (simpleRoot b) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, smul_eq_mul]

/-- `B(Σ_{b ∈ N} c_b α_b, y) = Σ_{b ∈ N} c_b B(α_b, y)`. -/
theorem form_sum_left (N : Finset B) (c : B → ℝ) (y : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (∑ b ∈ N, c b • simpleRoot b) y =
      ∑ b ∈ N, c b * CoxeterMatrix.geometricForm M (simpleRoot b) y := by
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- the Gram expansion `B(Σ c_b α_b, Σ c_b' α_b') = Σ_b Σ_b' c_b c_b' B(α_b, α_b')`. -/
theorem form_sum_sum (N : Finset B) (c : B → ℝ) :
    CoxeterMatrix.geometricForm M (∑ b ∈ N, c b • simpleRoot b) (∑ b' ∈ N, c b' • simpleRoot b') =
      ∑ b ∈ N, ∑ b' ∈ N, c b * c b' * CoxeterMatrix.geometricForm M (simpleRoot b) (simpleRoot b') := by
  rw [form_sum_left]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [form_sum_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b' _ => ?_
  ring

/-- for nonnegative coefficients, `B(Σ c_b α_b, Σ c_b α_b) ≤ Σ c_b²` (the diagonal Gram entries are `1`,
the off-diagonal ones `≤ 0`). -/
theorem form_sum_le (N : Finset B) (c : B → ℝ) (hc : ∀ b ∈ N, 0 ≤ c b) :
    CoxeterMatrix.geometricForm M (∑ b ∈ N, c b • simpleRoot b) (∑ b' ∈ N, c b' • simpleRoot b') ≤
      ∑ b ∈ N, c b ^ 2 := by
  classical
  rw [form_sum_sum]
  refine Finset.sum_le_sum fun b hb => ?_
  calc ∑ b' ∈ N, c b * c b' * CoxeterMatrix.geometricForm M (simpleRoot b) (simpleRoot b')
      ≤ ∑ b' ∈ N, (if b = b' then c b ^ 2 else 0) := by
        refine Finset.sum_le_sum fun b' hb' => ?_
        split_ifs with h
        · subst h
          rw [Glue.geometricForm_simpleRoot_self, mul_one, sq]
        · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hc b hb) (hc b' hb'))
            (Glue.geometricForm_simpleRoot_nonpos h)
    _ = c b ^ 2 := by
        rw [Finset.sum_ite_eq]
        simp [hb]

/-- the coordinate of `α_(f i)` at `f j` is `0` for `j ≠ i` (`f` injective). -/
theorem coord_of_ne {n : ℕ} {f : Fin n → B} (hf : Function.Injective f) {i j : Fin n} (h : j ≠ i) :
    simpleRoot (f i) (f j) = 0 := Glue.simpleRoot_apply_of_ne (hf.ne h)

/-- off the diagonal (`f` injective) the Gram entries are `≤ 0`. -/
theorem offdiag_le {n : ℕ} {f : Fin n → B} (hf : Function.Injective f) {i j : Fin n} (h : i ≠ j) :
    CoxeterMatrix.geometricForm M (simpleRoot (f i)) (simpleRoot (f j)) ≤ 0 :=
  Glue.geometricForm_simpleRoot_nonpos (hf.ne h)

/-- an edge of the Coxeter graph has Gram entry `≤ -1/2`. -/
theorem edge_le {i j : B} (h : (coxeterGraph M).Adj i j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) ≤ -1 / 2 :=
  Glue.geometricForm_simpleRoot_le_neg_half (Glue.coxeterGraph_adj_iff.mp h).1
    (Glue.coxeterGraph_adj_iff.mp h).2

end FormExpansion

section Cosines

/-- `cos (π / m) ≥ 1/2` for `m ≥ 3`. -/
theorem half_le_cos_pi_div {m : ℕ} (hm : 3 ≤ m) : 1 / 2 ≤ Real.cos (Real.pi / (m : ℝ)) := by
  have hm' : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpi := Real.pi_pos
  have h1 : Real.pi / (m : ℝ) ≤ Real.pi / 3 := div_le_div_of_nonneg_left hpi.le (by norm_num) hm'
  have h0 : 0 ≤ Real.pi / (m : ℝ) := div_nonneg hpi.le (by linarith)
  have h2 := Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) h1
  rwa [Real.cos_pi_div_three] at h2

/-- `cos² (π / m) ≥ 1/4` for `m ≥ 3`. -/
theorem quarter_le_cos_sq_pi_div {m : ℕ} (hm : 3 ≤ m) : 1 / 4 ≤ Real.cos (Real.pi / (m : ℝ)) ^ 2 := by
  have h := half_le_cos_pi_div hm
  have h2 := mul_le_mul h h (by norm_num) (le_trans (by norm_num) h)
  rw [sq]
  linarith

/-- `cos² (π / m) ≥ 1/2` for `m ≥ 4` (`cos (π / 4) = √2 / 2`). -/
theorem half_le_cos_sq_pi_div {m : ℕ} (hm : 4 ≤ m) : 1 / 2 ≤ Real.cos (Real.pi / (m : ℝ)) ^ 2 := by
  have hm' : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpi := Real.pi_pos
  have h1 : Real.pi / (m : ℝ) ≤ Real.pi / 4 := div_le_div_of_nonneg_left hpi.le (by norm_num) hm'
  have h0 : 0 ≤ Real.pi / (m : ℝ) := div_nonneg hpi.le (by linarith)
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) h1
  rw [Real.cos_pi_div_four] at hc
  have hs0 : 0 ≤ Real.sqrt 2 / 2 := by positivity
  have h2 := mul_le_mul hc hc hs0 (le_trans hs0 hc)
  have e : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [sq]
  linarith

end Cosines

section Star

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- (the star test vector `v = α_j + Σ_{b ∈ N} c_b α_b`, KF 2.1): if `j ∉ N`, `c_b ≥ 0` and
`B(α_j, α_b) = -c_b` on `N`, then `B(v, v) ≤ 1 - Σ c_b²` (the cross terms give `-2 Σ c_b²`, the `N`-block at most
`Σ c_b²`), so `0 < 1 - Σ_{b ∈ N} c_b²` for finite `W` (`v ≠ 0`: its coordinate at `j` is `1`). -/
theorem star_pos [Finite W] (cs : CoxeterSystem M W) (j : B) (N : Finset B) (c : B → ℝ)
    (hjN : ∀ b ∈ N, j ≠ b) (hc0 : ∀ b ∈ N, 0 ≤ c b)
    (hjc : ∀ b ∈ N, CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot b) = -c b) :
    0 < 1 - ∑ b ∈ N, c b ^ 2 := by
  obtain ⟨u, hu⟩ : ∃ u : B →₀ ℝ, u = ∑ b ∈ N, c b • simpleRoot b := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : B →₀ ℝ, v = simpleRoot j + u := ⟨_, rfl⟩
  have hvj : v j = 1 := by
    have h0 : ∀ b ∈ N, (c b • simpleRoot b) j = 0 := fun b hb => by
      rw [Finsupp.smul_apply, Glue.simpleRoot_apply_of_ne (hjN b hb), smul_zero]
    rw [hv, hu, Finsupp.add_apply, Finsupp.finsetSum_apply, Glue.simpleRoot_apply_self,
      Finset.sum_eq_zero h0, add_zero]
  have hv0 : v ≠ 0 := by
    intro h
    rw [h, Finsupp.coe_zero, Pi.zero_apply] at hvj
    exact zero_ne_one hvj
  have hpos := Glue.geometricForm_pos cs v hv0
  have hexp : CoxeterMatrix.geometricForm M v v =
      1 + 2 * CoxeterMatrix.geometricForm M (simpleRoot j) u + CoxeterMatrix.geometricForm M u u := by
    rw [hv]
    simp only [map_add, LinearMap.add_apply]
    rw [Glue.geometricForm_simpleRoot_self, Glue.geometricForm_comm u (simpleRoot j)]
    ring
  have hju : CoxeterMatrix.geometricForm M (simpleRoot j) u = -∑ b ∈ N, c b ^ 2 := by
    rw [hu, form_sum_right, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [hjc b hb]
    ring
  have huu : CoxeterMatrix.geometricForm M u u ≤ ∑ b ∈ N, c b ^ 2 := by
    rw [hu]
    exact form_sum_le N c hc0
  linarith

/-- the export cites it. -/
theorem star_facts [Finite W] (cs : CoxeterSystem M W) (j : B) {N : Finset B}
    (hN : ∀ b, b ∈ N ↔ (coxeterGraph M).Adj j b) :
    0 < 1 - ∑ b ∈ N, Real.cos (Real.pi / (M j b : ℝ)) ^ 2 ∧ N.card ≤ 3 ∧
      (N.card = 3 → ∀ b ∈ N, M j b = 3) ∧
      (N.card = 2 → ∑ b ∈ N, Real.cos (Real.pi / (M j b : ℝ)) ^ 2 < 1) := by
  classical
  -- every neighbour `b` of `j` has `M j b ≥ 3`: `≠ 2` (an edge), `≠ 1` (off the diagonal), `≠ 0` (finite `W`)
  have hm3 : ∀ b ∈ N, 3 ≤ M j b := by
    intro b hb
    obtain ⟨hjb, h2⟩ := Glue.coxeterGraph_adj_iff.mp ((hN b).mp hb)
    have h1 : M j b ≠ 1 := M.off_diagonal j b hjb
    have h0 : M j b ≠ 0 := Glue.coxeterMatrix_ne_zero cs j b
    omega
  have hjN : ∀ b ∈ N, j ≠ b := fun b hb => (Glue.coxeterGraph_adj_iff.mp ((hN b).mp hb)).1
  have hc0 : ∀ b ∈ N, 0 ≤ Real.cos (Real.pi / (M j b : ℝ)) := fun b hb =>
    le_trans (by norm_num) (half_le_cos_pi_div (hm3 b hb))
  have hpos : 0 < 1 - ∑ b ∈ N, Real.cos (Real.pi / (M j b : ℝ)) ^ 2 :=
    star_pos cs j N (fun b => Real.cos (Real.pi / (M j b : ℝ))) hjN hc0
      (fun b _ => Glue.geometricForm_simpleRoot_simpleRoot j b)
  have hq : ∀ b ∈ N, (1 : ℝ) / 4 ≤ Real.cos (Real.pi / (M j b : ℝ)) ^ 2 := fun b hb =>
    quarter_le_cos_sq_pi_div (hm3 b hb)
  have hsum : (N.card : ℝ) * (1 / 4) ≤ ∑ b ∈ N, Real.cos (Real.pi / (M j b : ℝ)) ^ 2 := by
    have h := Finset.sum_le_sum hq
    rwa [Finset.sum_const, nsmul_eq_mul] at h
  refine ⟨hpos, ?_, ?_, ?_⟩
  · have hlt4 : (N.card : ℝ) < 4 := by linarith
    have hlt4' : N.card < 4 := by exact_mod_cast hlt4
    omega
  · intro hcard b0 hb0
    by_contra hne
    have hge4 : 4 ≤ M j b0 := by
      have := hm3 b0 hb0
      omega
    have hb0sq := half_le_cos_sq_pi_div hge4
    have hrest : ((N.erase b0).card : ℝ) * (1 / 4) ≤
        ∑ b ∈ N.erase b0, Real.cos (Real.pi / (M j b : ℝ)) ^ 2 := by
      have h := Finset.sum_le_sum fun b (hb : b ∈ N.erase b0) => hq b (Finset.mem_of_mem_erase hb)
      rwa [Finset.sum_const, nsmul_eq_mul] at h
    have hcard' : ((N.erase b0).card : ℝ) = 2 := by
      rw [Finset.card_erase_of_mem hb0, hcard]
      norm_num
    have hsplit := Finset.add_sum_erase N (fun b => Real.cos (Real.pi / (M j b : ℝ)) ^ 2) hb0
    linarith
  · intro _
    linarith

end Star

section Arms

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

set_option maxHeartbeats 1000000 in
/-- (the test vector with coefficients `(3; 2,1; 2,1; 2,1)` in the order `f 0, f 1, ...`): if the listed
pairs are edges of the Coxeter graph and `f` is injective, then `v := Σ_i c_i α_(f i)` has
`B(v, v) ≤ (Σ c_i²) - Σ_(edges) c_a c_b = 24 - 24 = 0` (diagonal Gram entries `1`, listed edges `≤ -1/2`
in both orders, every other off-diagonal entry `≤ 0`), against `0 < B(v, v)` for `v ≠ 0` (finite `W`). -/
theorem arm1_false [Finite W] (cs : CoxeterSystem M W) (f : Fin 7 → B) (hf : Function.Injective f)
    (e01 : (coxeterGraph M).Adj (f 0) (f 1))
    (e12 : (coxeterGraph M).Adj (f 1) (f 2))
    (e03 : (coxeterGraph M).Adj (f 0) (f 3))
    (e34 : (coxeterGraph M).Adj (f 3) (f 4))
    (e05 : (coxeterGraph M).Adj (f 0) (f 5))
    (e56 : (coxeterGraph M).Adj (f 5) (f 6)) : False := by
  obtain ⟨v, hv⟩ : ∃ v : B →₀ ℝ, v =
      (3 : ℝ) • simpleRoot (f 0) + (2 : ℝ) • simpleRoot (f 1) + (1 : ℝ) • simpleRoot (f 2) +
      (2 : ℝ) • simpleRoot (f 3) + (1 : ℝ) • simpleRoot (f 4) + (2 : ℝ) • simpleRoot (f 5) +
      (1 : ℝ) • simpleRoot (f 6) := ⟨_, rfl⟩
  have hv0 : v ≠ 0 := by
    intro h0
    have h := congrArg (fun x : B →₀ ℝ => x (f 0)) h0
    simp only [hv, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Glue.simpleRoot_apply_self,
      coord_of_ne hf (show (0 : Fin 7) ≠ 1 by decide), coord_of_ne hf (show (0 : Fin 7) ≠ 2 by decide),
      coord_of_ne hf (show (0 : Fin 7) ≠ 3 by decide), coord_of_ne hf (show (0 : Fin 7) ≠ 4 by decide),
      coord_of_ne hf (show (0 : Fin 7) ≠ 5 by decide), coord_of_ne hf (show (0 : Fin 7) ≠ 6 by decide),
      Finsupp.coe_zero, Pi.zero_apply] at h
    norm_num at h
  have hpos := Glue.geometricForm_pos cs v hv0
  simp only [hv, map_add, LinearMap.add_apply, form_smul_smul, Glue.geometricForm_simpleRoot_self] at hpos
  linarith [edge_le e01,
    edge_le e01.symm,
    edge_le e12,
    edge_le e12.symm,
    edge_le e03,
    edge_le e03.symm,
    edge_le e34,
    edge_le e34.symm,
    edge_le e05,
    edge_le e05.symm,
    edge_le e56,
    edge_le e56.symm,
    offdiag_le (M := M) hf (show (0 : Fin 7) ≠ 2 by decide),
    offdiag_le (M := M) hf (show (0 : Fin 7) ≠ 4 by decide),
    offdiag_le (M := M) hf (show (0 : Fin 7) ≠ 6 by decide),
    offdiag_le (M := M) hf (show (1 : Fin 7) ≠ 3 by decide),
    offdiag_le (M := M) hf (show (1 : Fin 7) ≠ 4 by decide),
    offdiag_le (M := M) hf (show (1 : Fin 7) ≠ 5 by decide),
    offdiag_le (M := M) hf (show (1 : Fin 7) ≠ 6 by decide),
    offdiag_le (M := M) hf (show (2 : Fin 7) ≠ 0 by decide),
    offdiag_le (M := M) hf (show (2 : Fin 7) ≠ 3 by decide),
    offdiag_le (M := M) hf (show (2 : Fin 7) ≠ 4 by decide),
    offdiag_le (M := M) hf (show (2 : Fin 7) ≠ 5 by decide),
    offdiag_le (M := M) hf (show (2 : Fin 7) ≠ 6 by decide),
    offdiag_le (M := M) hf (show (3 : Fin 7) ≠ 1 by decide),
    offdiag_le (M := M) hf (show (3 : Fin 7) ≠ 2 by decide),
    offdiag_le (M := M) hf (show (3 : Fin 7) ≠ 5 by decide),
    offdiag_le (M := M) hf (show (3 : Fin 7) ≠ 6 by decide),
    offdiag_le (M := M) hf (show (4 : Fin 7) ≠ 0 by decide),
    offdiag_le (M := M) hf (show (4 : Fin 7) ≠ 1 by decide),
    offdiag_le (M := M) hf (show (4 : Fin 7) ≠ 2 by decide),
    offdiag_le (M := M) hf (show (4 : Fin 7) ≠ 5 by decide),
    offdiag_le (M := M) hf (show (4 : Fin 7) ≠ 6 by decide),
    offdiag_le (M := M) hf (show (5 : Fin 7) ≠ 1 by decide),
    offdiag_le (M := M) hf (show (5 : Fin 7) ≠ 2 by decide),
    offdiag_le (M := M) hf (show (5 : Fin 7) ≠ 3 by decide),
    offdiag_le (M := M) hf (show (5 : Fin 7) ≠ 4 by decide),
    offdiag_le (M := M) hf (show (6 : Fin 7) ≠ 0 by decide),
    offdiag_le (M := M) hf (show (6 : Fin 7) ≠ 1 by decide),
    offdiag_le (M := M) hf (show (6 : Fin 7) ≠ 2 by decide),
    offdiag_le (M := M) hf (show (6 : Fin 7) ≠ 3 by decide),
    offdiag_le (M := M) hf (show (6 : Fin 7) ≠ 4 by decide)]

set_option maxHeartbeats 1000000 in
/-- (the test vector with coefficients `(4; 2; 3,2,1; 3,2,1)` in the order `f 0, f 1, ...`): if the listed
pairs are edges of the Coxeter graph and `f` is injective, then `v := Σ_i c_i α_(f i)` has
`B(v, v) ≤ (Σ c_i²) - Σ_(edges) c_a c_b = 48 - 48 = 0` (diagonal Gram entries `1`, listed edges `≤ -1/2`
in both orders, every other off-diagonal entry `≤ 0`), against `0 < B(v, v)` for `v ≠ 0` (finite `W`). -/
theorem arm2_false [Finite W] (cs : CoxeterSystem M W) (f : Fin 8 → B) (hf : Function.Injective f)
    (e01 : (coxeterGraph M).Adj (f 0) (f 1))
    (e02 : (coxeterGraph M).Adj (f 0) (f 2))
    (e23 : (coxeterGraph M).Adj (f 2) (f 3))
    (e34 : (coxeterGraph M).Adj (f 3) (f 4))
    (e05 : (coxeterGraph M).Adj (f 0) (f 5))
    (e56 : (coxeterGraph M).Adj (f 5) (f 6))
    (e67 : (coxeterGraph M).Adj (f 6) (f 7)) : False := by
  obtain ⟨v, hv⟩ : ∃ v : B →₀ ℝ, v =
      (4 : ℝ) • simpleRoot (f 0) + (2 : ℝ) • simpleRoot (f 1) + (3 : ℝ) • simpleRoot (f 2) +
      (2 : ℝ) • simpleRoot (f 3) + (1 : ℝ) • simpleRoot (f 4) + (3 : ℝ) • simpleRoot (f 5) +
      (2 : ℝ) • simpleRoot (f 6) + (1 : ℝ) • simpleRoot (f 7) := ⟨_, rfl⟩
  have hv0 : v ≠ 0 := by
    intro h0
    have h := congrArg (fun x : B →₀ ℝ => x (f 0)) h0
    simp only [hv, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Glue.simpleRoot_apply_self,
      coord_of_ne hf (show (0 : Fin 8) ≠ 1 by decide), coord_of_ne hf (show (0 : Fin 8) ≠ 2 by decide),
      coord_of_ne hf (show (0 : Fin 8) ≠ 3 by decide), coord_of_ne hf (show (0 : Fin 8) ≠ 4 by decide),
      coord_of_ne hf (show (0 : Fin 8) ≠ 5 by decide), coord_of_ne hf (show (0 : Fin 8) ≠ 6 by decide),
      coord_of_ne hf (show (0 : Fin 8) ≠ 7 by decide),
      Finsupp.coe_zero, Pi.zero_apply] at h
    norm_num at h
  have hpos := Glue.geometricForm_pos cs v hv0
  simp only [hv, map_add, LinearMap.add_apply, form_smul_smul, Glue.geometricForm_simpleRoot_self] at hpos
  linarith [edge_le e01,
    edge_le e01.symm,
    edge_le e02,
    edge_le e02.symm,
    edge_le e23,
    edge_le e23.symm,
    edge_le e34,
    edge_le e34.symm,
    edge_le e05,
    edge_le e05.symm,
    edge_le e56,
    edge_le e56.symm,
    edge_le e67,
    edge_le e67.symm,
    offdiag_le (M := M) hf (show (0 : Fin 8) ≠ 3 by decide),
    offdiag_le (M := M) hf (show (0 : Fin 8) ≠ 4 by decide),
    offdiag_le (M := M) hf (show (0 : Fin 8) ≠ 6 by decide),
    offdiag_le (M := M) hf (show (0 : Fin 8) ≠ 7 by decide),
    offdiag_le (M := M) hf (show (1 : Fin 8) ≠ 2 by decide),
    offdiag_le (M := M) hf (show (1 : Fin 8) ≠ 3 by decide),
    offdiag_le (M := M) hf (show (1 : Fin 8) ≠ 4 by decide),
    offdiag_le (M := M) hf (show (1 : Fin 8) ≠ 5 by decide),
    offdiag_le (M := M) hf (show (1 : Fin 8) ≠ 6 by decide),
    offdiag_le (M := M) hf (show (1 : Fin 8) ≠ 7 by decide),
    offdiag_le (M := M) hf (show (2 : Fin 8) ≠ 1 by decide),
    offdiag_le (M := M) hf (show (2 : Fin 8) ≠ 4 by decide),
    offdiag_le (M := M) hf (show (2 : Fin 8) ≠ 5 by decide),
    offdiag_le (M := M) hf (show (2 : Fin 8) ≠ 6 by decide),
    offdiag_le (M := M) hf (show (2 : Fin 8) ≠ 7 by decide),
    offdiag_le (M := M) hf (show (3 : Fin 8) ≠ 0 by decide),
    offdiag_le (M := M) hf (show (3 : Fin 8) ≠ 1 by decide),
    offdiag_le (M := M) hf (show (3 : Fin 8) ≠ 5 by decide),
    offdiag_le (M := M) hf (show (3 : Fin 8) ≠ 6 by decide),
    offdiag_le (M := M) hf (show (3 : Fin 8) ≠ 7 by decide),
    offdiag_le (M := M) hf (show (4 : Fin 8) ≠ 0 by decide),
    offdiag_le (M := M) hf (show (4 : Fin 8) ≠ 1 by decide),
    offdiag_le (M := M) hf (show (4 : Fin 8) ≠ 2 by decide),
    offdiag_le (M := M) hf (show (4 : Fin 8) ≠ 5 by decide),
    offdiag_le (M := M) hf (show (4 : Fin 8) ≠ 6 by decide),
    offdiag_le (M := M) hf (show (4 : Fin 8) ≠ 7 by decide),
    offdiag_le (M := M) hf (show (5 : Fin 8) ≠ 1 by decide),
    offdiag_le (M := M) hf (show (5 : Fin 8) ≠ 2 by decide),
    offdiag_le (M := M) hf (show (5 : Fin 8) ≠ 3 by decide),
    offdiag_le (M := M) hf (show (5 : Fin 8) ≠ 4 by decide),
    offdiag_le (M := M) hf (show (5 : Fin 8) ≠ 7 by decide),
    offdiag_le (M := M) hf (show (6 : Fin 8) ≠ 0 by decide),
    offdiag_le (M := M) hf (show (6 : Fin 8) ≠ 1 by decide),
    offdiag_le (M := M) hf (show (6 : Fin 8) ≠ 2 by decide),
    offdiag_le (M := M) hf (show (6 : Fin 8) ≠ 3 by decide),
    offdiag_le (M := M) hf (show (6 : Fin 8) ≠ 4 by decide),
    offdiag_le (M := M) hf (show (7 : Fin 8) ≠ 0 by decide),
    offdiag_le (M := M) hf (show (7 : Fin 8) ≠ 1 by decide),
    offdiag_le (M := M) hf (show (7 : Fin 8) ≠ 2 by decide),
    offdiag_le (M := M) hf (show (7 : Fin 8) ≠ 3 by decide),
    offdiag_le (M := M) hf (show (7 : Fin 8) ≠ 4 by decide),
    offdiag_le (M := M) hf (show (7 : Fin 8) ≠ 5 by decide)]

set_option maxHeartbeats 1000000 in
/-- (the test vector with coefficients `(6; 3; 4,2; 5,4,3,2,1)` in the order `f 0, f 1, ...`): if the listed
pairs are edges of the Coxeter graph and `f` is injective, then `v := Σ_i c_i α_(f i)` has
`B(v, v) ≤ (Σ c_i²) - Σ_(edges) c_a c_b = 120 - 120 = 0` (diagonal Gram entries `1`, listed edges `≤ -1/2`
in both orders, every other off-diagonal entry `≤ 0`), against `0 < B(v, v)` for `v ≠ 0` (finite `W`). -/
theorem arm3_false [Finite W] (cs : CoxeterSystem M W) (f : Fin 9 → B) (hf : Function.Injective f)
    (e01 : (coxeterGraph M).Adj (f 0) (f 1))
    (e02 : (coxeterGraph M).Adj (f 0) (f 2))
    (e23 : (coxeterGraph M).Adj (f 2) (f 3))
    (e04 : (coxeterGraph M).Adj (f 0) (f 4))
    (e45 : (coxeterGraph M).Adj (f 4) (f 5))
    (e56 : (coxeterGraph M).Adj (f 5) (f 6))
    (e67 : (coxeterGraph M).Adj (f 6) (f 7))
    (e78 : (coxeterGraph M).Adj (f 7) (f 8)) : False := by
  obtain ⟨v, hv⟩ : ∃ v : B →₀ ℝ, v =
      (6 : ℝ) • simpleRoot (f 0) + (3 : ℝ) • simpleRoot (f 1) + (4 : ℝ) • simpleRoot (f 2) +
      (2 : ℝ) • simpleRoot (f 3) + (5 : ℝ) • simpleRoot (f 4) + (4 : ℝ) • simpleRoot (f 5) +
      (3 : ℝ) • simpleRoot (f 6) + (2 : ℝ) • simpleRoot (f 7) + (1 : ℝ) • simpleRoot (f 8) := ⟨_, rfl⟩
  have hv0 : v ≠ 0 := by
    intro h0
    have h := congrArg (fun x : B →₀ ℝ => x (f 0)) h0
    simp only [hv, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Glue.simpleRoot_apply_self,
      coord_of_ne hf (show (0 : Fin 9) ≠ 1 by decide), coord_of_ne hf (show (0 : Fin 9) ≠ 2 by decide),
      coord_of_ne hf (show (0 : Fin 9) ≠ 3 by decide), coord_of_ne hf (show (0 : Fin 9) ≠ 4 by decide),
      coord_of_ne hf (show (0 : Fin 9) ≠ 5 by decide), coord_of_ne hf (show (0 : Fin 9) ≠ 6 by decide),
      coord_of_ne hf (show (0 : Fin 9) ≠ 7 by decide), coord_of_ne hf (show (0 : Fin 9) ≠ 8 by decide),
      Finsupp.coe_zero, Pi.zero_apply] at h
    norm_num at h
  have hpos := Glue.geometricForm_pos cs v hv0
  simp only [hv, map_add, LinearMap.add_apply, form_smul_smul, Glue.geometricForm_simpleRoot_self] at hpos
  linarith [edge_le e01,
    edge_le e01.symm,
    edge_le e02,
    edge_le e02.symm,
    edge_le e23,
    edge_le e23.symm,
    edge_le e04,
    edge_le e04.symm,
    edge_le e45,
    edge_le e45.symm,
    edge_le e56,
    edge_le e56.symm,
    edge_le e67,
    edge_le e67.symm,
    edge_le e78,
    edge_le e78.symm,
    offdiag_le (M := M) hf (show (0 : Fin 9) ≠ 3 by decide),
    offdiag_le (M := M) hf (show (0 : Fin 9) ≠ 5 by decide),
    offdiag_le (M := M) hf (show (0 : Fin 9) ≠ 6 by decide),
    offdiag_le (M := M) hf (show (0 : Fin 9) ≠ 7 by decide),
    offdiag_le (M := M) hf (show (0 : Fin 9) ≠ 8 by decide),
    offdiag_le (M := M) hf (show (1 : Fin 9) ≠ 2 by decide),
    offdiag_le (M := M) hf (show (1 : Fin 9) ≠ 3 by decide),
    offdiag_le (M := M) hf (show (1 : Fin 9) ≠ 4 by decide),
    offdiag_le (M := M) hf (show (1 : Fin 9) ≠ 5 by decide),
    offdiag_le (M := M) hf (show (1 : Fin 9) ≠ 6 by decide),
    offdiag_le (M := M) hf (show (1 : Fin 9) ≠ 7 by decide),
    offdiag_le (M := M) hf (show (1 : Fin 9) ≠ 8 by decide),
    offdiag_le (M := M) hf (show (2 : Fin 9) ≠ 1 by decide),
    offdiag_le (M := M) hf (show (2 : Fin 9) ≠ 4 by decide),
    offdiag_le (M := M) hf (show (2 : Fin 9) ≠ 5 by decide),
    offdiag_le (M := M) hf (show (2 : Fin 9) ≠ 6 by decide),
    offdiag_le (M := M) hf (show (2 : Fin 9) ≠ 7 by decide),
    offdiag_le (M := M) hf (show (2 : Fin 9) ≠ 8 by decide),
    offdiag_le (M := M) hf (show (3 : Fin 9) ≠ 0 by decide),
    offdiag_le (M := M) hf (show (3 : Fin 9) ≠ 1 by decide),
    offdiag_le (M := M) hf (show (3 : Fin 9) ≠ 4 by decide),
    offdiag_le (M := M) hf (show (3 : Fin 9) ≠ 5 by decide),
    offdiag_le (M := M) hf (show (3 : Fin 9) ≠ 6 by decide),
    offdiag_le (M := M) hf (show (3 : Fin 9) ≠ 7 by decide),
    offdiag_le (M := M) hf (show (3 : Fin 9) ≠ 8 by decide),
    offdiag_le (M := M) hf (show (4 : Fin 9) ≠ 1 by decide),
    offdiag_le (M := M) hf (show (4 : Fin 9) ≠ 2 by decide),
    offdiag_le (M := M) hf (show (4 : Fin 9) ≠ 3 by decide),
    offdiag_le (M := M) hf (show (4 : Fin 9) ≠ 6 by decide),
    offdiag_le (M := M) hf (show (4 : Fin 9) ≠ 7 by decide),
    offdiag_le (M := M) hf (show (4 : Fin 9) ≠ 8 by decide),
    offdiag_le (M := M) hf (show (5 : Fin 9) ≠ 0 by decide),
    offdiag_le (M := M) hf (show (5 : Fin 9) ≠ 1 by decide),
    offdiag_le (M := M) hf (show (5 : Fin 9) ≠ 2 by decide),
    offdiag_le (M := M) hf (show (5 : Fin 9) ≠ 3 by decide),
    offdiag_le (M := M) hf (show (5 : Fin 9) ≠ 7 by decide),
    offdiag_le (M := M) hf (show (5 : Fin 9) ≠ 8 by decide),
    offdiag_le (M := M) hf (show (6 : Fin 9) ≠ 0 by decide),
    offdiag_le (M := M) hf (show (6 : Fin 9) ≠ 1 by decide),
    offdiag_le (M := M) hf (show (6 : Fin 9) ≠ 2 by decide),
    offdiag_le (M := M) hf (show (6 : Fin 9) ≠ 3 by decide),
    offdiag_le (M := M) hf (show (6 : Fin 9) ≠ 4 by decide),
    offdiag_le (M := M) hf (show (6 : Fin 9) ≠ 8 by decide),
    offdiag_le (M := M) hf (show (7 : Fin 9) ≠ 0 by decide),
    offdiag_le (M := M) hf (show (7 : Fin 9) ≠ 1 by decide),
    offdiag_le (M := M) hf (show (7 : Fin 9) ≠ 2 by decide),
    offdiag_le (M := M) hf (show (7 : Fin 9) ≠ 3 by decide),
    offdiag_le (M := M) hf (show (7 : Fin 9) ≠ 4 by decide),
    offdiag_le (M := M) hf (show (7 : Fin 9) ≠ 5 by decide),
    offdiag_le (M := M) hf (show (8 : Fin 9) ≠ 0 by decide),
    offdiag_le (M := M) hf (show (8 : Fin 9) ≠ 1 by decide),
    offdiag_le (M := M) hf (show (8 : Fin 9) ≠ 2 by decide),
    offdiag_le (M := M) hf (show (8 : Fin 9) ≠ 3 by decide),
    offdiag_le (M := M) hf (show (8 : Fin 9) ≠ 4 by decide),
    offdiag_le (M := M) hf (show (8 : Fin 9) ≠ 5 by decide),
    offdiag_le (M := M) hf (show (8 : Fin 9) ≠ 6 by decide)]

end Arms

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- For finite `W` (irreducible or not) and a
node `j` with neighbour set `N` in the Coxeter graph: `ε_j = 1 - ∑_{b ∈ N} cos² (π / M j b) > 0`; hence (a)
`|N| ≤ 3`, (b) `|N| = 3` forces `M j b = 3` for every neighbour `b`, (c) `|N| = 2` forces
`cos² (π / M j b₁) + cos² (π / M j b₂) < 1`. (The library's crystallographic clause of (c) is not stated here.) -/
theorem tvStar [Finite W] (cs : CoxeterSystem M W) (j : B) {N : Finset B}
    (hN : ∀ b, b ∈ N ↔ (coxeterGraph M).Adj j b) :
    0 < 1 - ∑ b ∈ N, Real.cos (Real.pi / (M j b : ℝ)) ^ 2 ∧ N.card ≤ 3 ∧
      (N.card = 3 → ∀ b ∈ N, M j b = 3) ∧
      (N.card = 2 → ∑ b ∈ N, Real.cos (Real.pi / (M j b : ℝ)) ^ 2 < 1) := by
  exact star_facts cs j hN

/-- For finite `W` there are no 7 distinct nodes
`β = f 0`, `a_i = f 1, f 3, f 5`, `a_i' = f 2, f 4, f 6` with `β ~ a_i ~ a_i'` (`i = 1, 2, 3`) in the Coxeter graph
(test vector `(3; 2,1; 2,1; 2,1)`; other edges among the nodes are allowed). -/
theorem arm1 [Finite W] (cs : CoxeterSystem M W) (f : Fin 7 → B) (hf : Function.Injective f) :
    ¬ ((coxeterGraph M).Adj (f 0) (f 1) ∧ (coxeterGraph M).Adj (f 1) (f 2) ∧
      (coxeterGraph M).Adj (f 0) (f 3) ∧ (coxeterGraph M).Adj (f 3) (f 4) ∧
      (coxeterGraph M).Adj (f 0) (f 5) ∧ (coxeterGraph M).Adj (f 5) (f 6)) := by
  rintro ⟨e01, e12, e03, e34, e05, e56⟩
  exact arm1_false cs f hf e01 e12 e03 e34 e05 e56

/-- For finite `W` there are no 8 distinct nodes
`β = f 0`, `l = f 1`, `b₁, b₂, b₃ = f 2, f 3, f 4`, `c₁, c₂, c₃ = f 5, f 6, f 7` with `β ~ l`, `β ~ b₁ ~ b₂ ~ b₃` and
`β ~ c₁ ~ c₂ ~ c₃` in the Coxeter graph (test vector `(4; 2; 3,2,1; 3,2,1)`). -/
theorem arm2 [Finite W] (cs : CoxeterSystem M W) (f : Fin 8 → B) (hf : Function.Injective f) :
    ¬ ((coxeterGraph M).Adj (f 0) (f 1) ∧
      (coxeterGraph M).Adj (f 0) (f 2) ∧ (coxeterGraph M).Adj (f 2) (f 3) ∧ (coxeterGraph M).Adj (f 3) (f 4) ∧
      (coxeterGraph M).Adj (f 0) (f 5) ∧ (coxeterGraph M).Adj (f 5) (f 6) ∧ (coxeterGraph M).Adj (f 6) (f 7)) := by
  rintro ⟨e01, e02, e23, e34, e05, e56, e67⟩
  exact arm2_false cs f hf e01 e02 e23 e34 e05 e56 e67

/-- For finite `W` there are no 9 distinct nodes
`β = f 0`, `l = f 1`, `b₁, b₂ = f 2, f 3`, `c₁, .., c₅ = f 4, .., f 8` with `β ~ l`, `β ~ b₁ ~ b₂` and
`β ~ c₁ ~ c₂ ~ c₃ ~ c₄ ~ c₅` in the Coxeter graph (test vector `(6; 3; 4,2; 5,4,3,2,1)`). -/
theorem arm3 [Finite W] (cs : CoxeterSystem M W) (f : Fin 9 → B) (hf : Function.Injective f) :
    ¬ ((coxeterGraph M).Adj (f 0) (f 1) ∧
      (coxeterGraph M).Adj (f 0) (f 2) ∧ (coxeterGraph M).Adj (f 2) (f 3) ∧
      (coxeterGraph M).Adj (f 0) (f 4) ∧ (coxeterGraph M).Adj (f 4) (f 5) ∧ (coxeterGraph M).Adj (f 5) (f 6) ∧
      (coxeterGraph M).Adj (f 6) (f 7) ∧ (coxeterGraph M).Adj (f 7) (f 8)) := by
  rintro ⟨e01, e02, e23, e04, e45, e56, e67, e78⟩
  exact arm3_false cs f hf e01 e02 e23 e04 e45 e56 e67 e78

end Exports

end TV

end F25
