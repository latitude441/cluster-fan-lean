/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base072.Basic
public import Library.Base016.MainOpt
public import Library.Base016.Glue
public import Library.Base059.BaseApi
public import Library.Base070.Ncp

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F72.Prim

open F1 F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem prodOn_apply (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J : Finset B) (b : Bool) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (prodOn cs χ J b) v =
      v - ∑ k ∈ J.filter (fun i => χ.colour i = b),
        (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot k) v) • simpleRoot k :=
  F70.Ncp.noncommProd_apply cs _ _ v

theorem prodOn_mul_self (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J : Finset B) (b : Bool) :
    prodOn cs χ J b * prodOn cs χ J b = 1 :=
  F70.Ncp.noncommProd_mul_self cs _ _

/-- on `Finset.univ`, `prodOn` IS `Bicolouring.prod` (definitional; prodOn_univ read backwards). -/
theorem prod_eq_prodOn_univ [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) :
    χ.prod b = prodOn cs χ Finset.univ b :=
  rfl

/-- `σ(prodOn J b) α_i = -α_i` for `i ∈ J` of colour `b`. -/
theorem prodOn_apply_simpleRoot_self (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J : Finset B) (b : Bool) {i : B}
    (hi : i ∈ J) (hb : χ.colour i = b) :
    F16.CoxeterSystem.geometricRepresentation cs (prodOn cs χ J b) (simpleRoot i) = -simpleRoot i := by
  rw [prodOn_apply, Finset.sum_eq_single i]
  · rw [F16.Glue.geometricForm_simpleRoot_self, mul_one, two_smul]
    abel
  · intro k hk hki
    rw [F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hki ((Finset.mem_filter.mp hk).2.trans hb.symm),
      mul_zero, zero_smul]
  · intro hi'
    exact absurd (Finset.mem_filter.mpr ⟨hi, hb⟩) hi'

/-! ## 2. Coordinates and the form in the simple-root basis -/

/-- the `i`-th coordinate of `Σ_{k ∈ s} f_k α_k`. -/
theorem sum_smul_simpleRoot_apply [DecidableEq B] (s : Finset B) (f : B → ℝ) (i : B) :
    (∑ k ∈ s, f k • simpleRoot k) i = if i ∈ s then f i else 0 := by
  simp [Finsupp.finsetSum_apply, simpleRoot, Finsupp.single_apply]

/-- `B(y, v) = Σ_i y_i B(α_i, v)`. -/
theorem form_expand [Fintype B] (y v : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M y v = ∑ i, y i * F16.CoxeterMatrix.geometricForm M (simpleRoot i) v := by
  conv_lhs => rw [← Finsupp.univ_sum_single y]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finsupp.smul_single_one, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rfl

/-- if `B(α_j, w) = δ_ij / 2` for every `j` (the coroot-dual weight `ω_i`), then `B(y, w) = y_i / 2` for
every `y`. -/
theorem form_eq_half_coord [Fintype B] [DecidableEq B] {w : B →₀ ℝ} {i : B}
    (h : ∀ j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) w = if j = i then 1 / 2 else 0) (y : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M y w = y i / 2 := by
  rw [form_expand, Finset.sum_eq_single i]
  · rw [h i, if_pos rfl]
    ring
  · intro j _ hji
    rw [h j, if_neg hji, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- a vector `r` supported on `J` is `B`-orthogonal to every `v` with `B(α_j, v) = 0` for `j ∈ J`. -/
theorem form_eq_zero_of_supp [Fintype B] (J : Finset B) (r v : B →₀ ℝ) (hr : ∀ i, i ∉ J → r i = 0)
    (hv : ∀ j ∈ J, F16.CoxeterMatrix.geometricForm M (simpleRoot j) v = 0) :
    F16.CoxeterMatrix.geometricForm M r v = 0 := by
  rw [form_expand]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  by_cases hj : j ∈ J
  · rw [hv j hj, mul_zero]
  · rw [hr j hj, zero_mul]

/-- membership in the parabolic perp `V_J^⊥ = ⨅ j ∈ J, ker B(α_j)` (the library's form, pos_face_fix_on). -/
theorem mem_perp_iff (J : Finset B) (v : B →₀ ℝ) :
    v ∈ (⨅ j ∈ J, LinearMap.ker (F16.CoxeterMatrix.geometricForm M (simpleRoot j))) ↔
      ∀ j ∈ J, F16.CoxeterMatrix.geometricForm M (simpleRoot j) v = 0 := by
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]

/--  If `x - σ(c_J) x = r` then for `i ∈ J`:
`2 B(α_i, x) = r_i` (`i` white) and `2 B(α_i, x) = 2 B(α_i, r) - r_i` (`i` black).  Proof: apply `b_J` (an involution):
`σ(b_J) x - σ(w_J) x = σ(b_J) r`, and read coordinate `i` with `prodOn_apply`.  At `J = univ`, `x = T r` it is the
coordinate form of `T` (t_par compares the two). -/
theorem coxOn_coord (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J : Finset B) (r x : B →₀ ℝ)
    (hx : x - F16.CoxeterSystem.geometricRepresentation cs (prodOn cs χ J true * prodOn cs χ J false) x = r)
    {i : B} (hi : i ∈ J) :
    2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) x =
      if χ.colour i = true then 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) r - r i else r i := by
  classical
  have hb : F16.CoxeterSystem.geometricRepresentation cs (prodOn cs χ J true) x -
      F16.CoxeterSystem.geometricRepresentation cs (prodOn cs χ J false) x =
      F16.CoxeterSystem.geometricRepresentation cs (prodOn cs χ J true) r := by
    have h1 : F16.CoxeterSystem.geometricRepresentation cs (prodOn cs χ J true)
        (F16.CoxeterSystem.geometricRepresentation cs (prodOn cs χ J true * prodOn cs χ J false) x) =
        F16.CoxeterSystem.geometricRepresentation cs (prodOn cs χ J false) x := by
      rw [← F16.Glue.geometricRepresentation_mul_apply, ← mul_assoc, prodOn_mul_self, one_mul]
    rw [← hx, map_sub, h1]
  have hc := congrArg (fun v : B →₀ ℝ => v i) hb
  simp only [prodOn_apply, Finsupp.sub_apply, sum_smul_simpleRoot_apply, Finset.mem_filter] at hc
  by_cases hcol : χ.colour i = true
  · rw [if_pos hcol]
    simp [hi, hcol] at hc
    linarith
  · rw [if_neg hcol]
    simp [hi, hcol] at hc
    linarith

/-- `R(-α_i) = ρ_i` (point_ids (a); `-α_i ∈ -Π_b` gives `α_i`, else `σ(c)(-α_i) = σ(c_b) α_i`). -/
theorem Rphi_neg_simpleRoot [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (i : B) :
    Rphi χ (-simpleRoot i) = rhoLev χ i := by
  have h1 : ¬ ∃ j, χ.colour j = false ∧ -simpleRoot i = simpleRoot j :=
    fun ⟨j, _, hj⟩ => F59.BaseApi.bh_simpleRoot_ne_neg j i hj.symm
  unfold Rphi rhoLev
  rw [if_neg h1]
  by_cases hc : χ.colour i = true
  · rw [if_pos ⟨i, hc, rfl⟩, if_pos hc, neg_neg]
  · have h2 : ¬ ∃ j, χ.colour j = true ∧ -simpleRoot i = -simpleRoot j := by
      rintro ⟨j, hj, hij⟩
      have hij' : i = j := F59.BaseApi.bh_simpleRoot_injective (neg_inj.mp hij)
      exact hc (by rw [hij']; exact hj)
    have hw : F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (simpleRoot i) = -simpleRoot i :=
      prodOn_apply_simpleRoot_self cs χ Finset.univ false (Finset.mem_univ i) (by simpa using hc)
    rw [if_neg h2, if_neg hc, F16.Glue.geometricRepresentation_mul_apply, map_neg, hw, neg_neg]

/-- `Π^(1) = Π_b`. -/
theorem mem_lev_one [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    a ∈ lev χ 1 ↔ ∃ j, χ.colour j = true ∧ a = simpleRoot j := by
  unfold lev
  rw [if_neg (by norm_num), show (1 : ℕ) / 2 = 0 by norm_num, Function.iterate_zero, Set.image_id]
  rfl

/-- `Π^(2) = R(-Π_w)`. -/
theorem mem_lev_two [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    a ∈ lev χ 2 ↔ ∃ j, χ.colour j = false ∧ a = Rphi χ (-simpleRoot j) := by
  unfold lev
  rw [if_pos (by norm_num), show (2 : ℕ) / 2 = 1 by norm_num, Function.iterate_one]
  constructor
  · rintro ⟨x, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨-simpleRoot j, ⟨j, hj, rfl⟩, rfl⟩

/-- no bound on `p`. -/
theorem Rphi_mem_lev [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {a : B →₀ ℝ} {p : ℕ}
    (ha : a ∈ lev χ p) : Rphi χ a ∈ lev χ (p + 2) := by
  unfold lev at ha ⊢
  rw [show (p + 2) % 2 = p % 2 from Nat.add_mod_right p 2, show (p + 2) / 2 = p / 2 + 1 by omega]
  split_ifs at ha ⊢ with h
  · obtain ⟨s, hs, rfl⟩ := ha
    exact ⟨s, hs, Function.iterate_succ_apply' _ _ _⟩
  · obtain ⟨s, hs, rfl⟩ := ha
    exact ⟨s, hs, Function.iterate_succ_apply' _ _ _⟩

/-- one level down: an element of `Π^(q)`, `q ≥ 2`, is `R` of an element of `Π^(q-2)` (definitional). -/
theorem lev_down [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {a : B →₀ ℝ} {q : ℕ}
    (ha : a ∈ lev χ q) (hq : 2 ≤ q) : ∃ a' ∈ lev χ (q - 2), Rphi χ a' = a := by
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 2 := ⟨q - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  unfold lev at ha ⊢
  rw [show (q' + 2) % 2 = q' % 2 from Nat.add_mod_right q' 2, show (q' + 2) / 2 = q' / 2 + 1 by omega] at ha
  split_ifs at ha ⊢ with h
  · obtain ⟨s, hs, rfl⟩ := ha
    exact ⟨(Rphi χ)^[q' / 2] s, ⟨s, hs, rfl⟩, (Function.iterate_succ_apply' _ _ _).symm⟩
  · obtain ⟨s, hs, rfl⟩ := ha
    exact ⟨(Rphi χ)^[q' / 2] s, ⟨s, hs, rfl⟩, (Function.iterate_succ_apply' _ _ _).symm⟩

/-- `k` levels down: definitional. -/
theorem lev_down_iter [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (k : ℕ) {a : B →₀ ℝ} {q : ℕ}
    (ha : a ∈ lev χ q) (hk : 2 * k ≤ q) : ∃ a' ∈ lev χ (q - 2 * k), (Rphi χ)^[k] a' = a := by
  induction k generalizing a q with
  | zero => exact ⟨a, by simpa using ha, rfl⟩
  | succ k ih =>
    obtain ⟨a₁, ha₁, rfl⟩ := ih ha (by omega)
    obtain ⟨a', ha', rfl⟩ := lev_down χ ha₁ (by omega)
    refine ⟨a', ?_, ?_⟩
    · have e : q - 2 * k - 2 = q - 2 * (k + 1) := by omega
      rwa [e] at ha'
    · rw [Function.iterate_succ_apply]

/-- the first two levels consist of the `ρ_i`: -/
theorem lev_low [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {a : B →₀ ℝ} {p : ℕ} (ha : a ∈ lev χ p)
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) : ∃ i, a = rhoLev χ i ∧ (if χ.colour i = true then 1 else 2) = p := by
  rcases (show p = 1 ∨ p = 2 by omega) with rfl | rfl
  · obtain ⟨j, hj, rfl⟩ := (mem_lev_one χ a).mp ha
    exact ⟨j, by simp [rhoLev, hj], by simp [hj]⟩
  · obtain ⟨j, hj, rfl⟩ := (mem_lev_two χ a).mp ha
    exact ⟨j, Rphi_neg_simpleRoot χ j, by simp [hj]⟩

end F72.Prim
