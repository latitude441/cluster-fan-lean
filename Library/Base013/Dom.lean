/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base013.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F13.Dom

attribute [local instance high] Finset.decidableDforallFinset

open Real

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- A word with letters in `J` changes only the coordinates in `J`. -/
theorem wordProd_apply_eq (cs : CoxeterSystem M W) {J : Set B} (z : B →₀ ℝ) {k : B} (hk : k ∉ J) :
    ∀ ω : List B, (∀ i ∈ ω, i ∈ J) →
      CoxeterSystem.geometricRepresentation cs (cs.wordProd ω) z k = z k := by
  intro ω
  induction ω with
  | nil =>
    intro _
    rw [CoxeterSystem.wordProd_nil, Glue.geometricRepresentation_one_apply]
  | cons i ω ih =>
    intro hω
    have hi : i ∈ J := hω i (by simp)
    have hik : i ≠ k := by
      intro h
      apply hk
      rw [← h]
      exact hi
    rw [CoxeterSystem.wordProd_cons, Glue.geometricRepresentation_mul_apply,
      Glue.geometricRepresentation_simple_apply, Finsupp.sub_apply, Finsupp.smul_apply,
      ih (fun j hj => hω j (by simp [hj]))]
    classical
    simp [simpleRoot, hik]

/-- Elements of `W_J` change only the coordinates in `J`. -/
theorem apply_eq_of_mem_parabolic (cs : CoxeterSystem M W) {J : Set B} {v : W}
    (hv : v ∈ parabolic cs J) (z : B →₀ ℝ) {k : B} (hk : k ∉ J) :
    CoxeterSystem.geometricRepresentation cs v z k = z k := by
  obtain ⟨ω, hω, rfl⟩ := Glue.exists_wordProd_eq_of_mem_parabolic cs hv
  exact wordProd_apply_eq cs z hk ω hω

/-- For `v ∈ W_J` and `j ∈ J`, the root `σ(v) α_j` is supported on `J`. -/
theorem apply_simpleRoot_eq_zero (cs : CoxeterSystem M W) {J : Set B} {v : W}
    (hv : v ∈ parabolic cs J) {j : B} (hj : j ∈ J) {k : B} (hk : k ∉ J) :
    CoxeterSystem.geometricRepresentation cs v (simpleRoot j) k = 0 := by
  rw [apply_eq_of_mem_parabolic cs hv _ hk]
  have hjk : j ≠ k := by
    intro h
    apply hk
    rw [← h]
    exact hj
  classical
  simp [simpleRoot, hjk]

/-- A nonpositive vector supported on `J` pairs nonpositively with a `J`-dominant vector. -/
theorem form_nonpos_of_dom {J : Set B} {y z : B →₀ ℝ} (hy : ∀ k, y k ≤ 0)
    (hsupp : ∀ k, k ∉ J → y k = 0)
    (hz : ∀ j ∈ J, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) z) :
    CoxeterMatrix.geometricForm M y z ≤ 0 := by
  conv_lhs => rw [Glue.eq_sum_simpleRoot y]
  rw [LinearMap.BilinForm.sum_left]
  apply Finset.sum_nonpos
  intro k hk
  rw [LinearMap.BilinForm.smul_left]
  have hkJ : k ∈ J := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp hk) (hsupp k h)
  have h1 := hy k
  have h2 := hz k hkJ
  nlinarith

/-- A nonpositive vector supported on `J` pairs nonnegatively with `α_a`, `a ∉ J`. -/
theorem form_simpleRoot_nonneg {J : Set B} {y : B →₀ ℝ} (hy : ∀ k, y k ≤ 0)
    (hsupp : ∀ k, k ∉ J → y k = 0) {a : B} (ha : a ∉ J) :
    0 ≤ CoxeterMatrix.geometricForm M y (simpleRoot a) := by
  conv_rhs => rw [Glue.eq_sum_simpleRoot y]
  rw [LinearMap.BilinForm.sum_left]
  apply Finset.sum_nonneg
  intro k hk
  rw [LinearMap.BilinForm.smul_left]
  have hkJ : k ∈ J := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp hk) (hsupp k h)
  have hka : k ≠ a := by
    intro h
    apply ha
    rw [← h]
    exact hkJ
  have h1 := Glue.geometricForm_simpleRoot_nonpos (M := M) hka
  have h2 := hy k
  nlinarith

/-- A `W_J`-orbit contains at most one `J`-dominant vector. -/
theorem eq_of_dom (cs : CoxeterSystem M W) (J : Set B) (z : B →₀ ℝ)
    (hz : ∀ j ∈ J, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) z) :
    ∀ (N : ℕ) (v : W), cs.length v = N → v ∈ parabolic cs J →
      (∀ j ∈ J, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j)
        (CoxeterSystem.geometricRepresentation cs v z)) →
      CoxeterSystem.geometricRepresentation cs v z = z := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro v hvN hv hdom
  by_cases h1 : v = 1
  · rw [h1, Glue.geometricRepresentation_one_apply]
  have hvi : v⁻¹ ∈ parabolic cs J := Subgroup.inv_mem _ hv
  have hvi1 : v⁻¹ ≠ 1 := inv_ne_one.mpr h1
  obtain ⟨j, hj, hdesc⟩ := Glue.exists_rightDescent_mem_of_mem_parabolic_of_ne_one cs hvi hvi1
  rw [CoxeterSystem.isRightDescent_iff] at hdesc
  have hlt : cs.length (v⁻¹ * cs.simple j) < cs.length v⁻¹ := by omega
  have hnp := Glue.nonpos_of_length_gt cs v⁻¹ j hlt
  have hysupp : ∀ k, k ∉ J →
      CoxeterSystem.geometricRepresentation cs v⁻¹ (simpleRoot j) k = 0 :=
    fun k hk => apply_simpleRoot_eq_zero cs hvi hj hk
  have hform : CoxeterMatrix.geometricForm M (simpleRoot j)
        (CoxeterSystem.geometricRepresentation cs v z) =
      CoxeterMatrix.geometricForm M
        (CoxeterSystem.geometricRepresentation cs v⁻¹ (simpleRoot j)) z := by
    rw [← Glue.geometricForm_geometricRepresentation cs v⁻¹ (simpleRoot j),
      Glue.geometricRepresentation_inv_apply_apply]
  have hle := form_nonpos_of_dom (M := M) hnp hysupp hz
  have hzero : CoxeterMatrix.geometricForm M (simpleRoot j)
      (CoxeterSystem.geometricRepresentation cs v z) = 0 := by
    have := hdom j hj
    linarith
  have hfix : CoxeterSystem.geometricRepresentation cs (cs.simple j * v) z =
      CoxeterSystem.geometricRepresentation cs v z := by
    rw [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_simple_apply, hzero]
    simp
  have hlen : cs.length (cs.simple j * v) < N := by
    have e : cs.length (cs.simple j * v) = cs.length (v⁻¹ * cs.simple j) := by
      rw [← CoxeterSystem.length_inv cs (cs.simple j * v), mul_inv_rev, CoxeterSystem.inv_simple]
    rw [e, ← hvN, ← CoxeterSystem.length_inv cs v]
    exact hlt
  have hmem : cs.simple j * v ∈ parabolic cs J :=
    Subgroup.mul_mem _ (Glue.simple_mem_parabolic cs hj) hv
  have := ih _ hlen (cs.simple j * v) rfl hmem (by rw [hfix]; exact hdom)
  rw [← hfix]
  exact this

/-- `pathWord cs y m = s_{y (m-1)} ⋯ s_{y 0}`. -/
noncomputable def pathWord (cs : CoxeterSystem M W) (y : ℕ → B) : ℕ → W
  | 0 => 1
  | m + 1 => cs.simple (y m) * pathWord cs y m

/-- **`σ(w₀(C)) α_a = c*`** (export). If `x` is a label-3 path (`n ≥ 1` nodes) enumerating `C`, `a ∉ C`,
`M a (x 0) = 3`, `M a (x k) = 2` for `k ≠ 0`, and `W_C` is finite, then `σ(w₀(C)) α_a = α_a + ∑_{i ∈ C} α_i` and
`2 B(α_a, σ(w₀(C)) α_a) = 1`. -/
theorem longest_simpleRoot_path (cs : CoxeterSystem M W) (C : Finset B) {n : ℕ} (x : Fin n → B)
    (hx : IsLabel3Path M x) (hrange : Set.range x = (C : Set B)) (hn : 1 ≤ n) {a : B} (ha : a ∉ C)
    (hadj : ∀ k : Fin n, M a (x k) = if (k : ℕ) = 0 then 3 else 2)
    (hfin : Finite (parabolic cs (C : Set B))) :
    CoxeterSystem.geometricRepresentation cs (longest cs (C : Set B)) (simpleRoot a) = cStar a C ∧
      2 * CoxeterMatrix.geometricForm M (simpleRoot a)
          (CoxeterSystem.geometricRepresentation cs (longest cs (C : Set B)) (simpleRoot a)) = 1 := by
  -- the path as a function on ℕ
  obtain ⟨y, hyx⟩ : ∃ y : ℕ → B, ∀ l (h : l < n), y l = x ⟨l, h⟩ :=
    ⟨fun l => if h : l < n then x ⟨l, h⟩ else a, fun l h => by simp [h]⟩
  have hyC : ∀ l, l < n → y l ∈ C := by
    intro l hl
    have : x ⟨l, hl⟩ ∈ (C : Set B) := by
      rw [← hrange]
      exact Set.mem_range_self _
    rw [hyx l hl]
    exact this
  have hy3 : ∀ k, k + 1 < n → M (y k) (y (k + 1)) = 3 := by
    intro k hk
    rw [hyx k (by omega), hyx (k + 1) hk]
    exact hx.2.1 ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl
  have hy2 : ∀ k l, k < n → l < n → k ≠ l → k + 1 ≠ l → l + 1 ≠ k → M (y k) (y l) = 2 := by
    intro k l hk hl h1 h2 h3
    rw [hyx k hk, hyx l hl]
    exact hx.2.2 ⟨k, hk⟩ ⟨l, hl⟩ (fun h => h1 (congrArg Fin.val h)) h2 h3
  have hya3 : M a (y 0) = 3 := by
    rw [hyx 0 (by omega)]
    have := hadj ⟨0, by omega⟩
    simpa using this
  have hya2 : ∀ k, k < n → k ≠ 0 → M a (y k) = 2 := by
    intro k hk hk0
    rw [hyx k hk]
    have := hadj ⟨k, hk⟩
    simpa [hk0] using this
  -- Gram entries along the path
  have fy3' : ∀ k, k + 1 < n →
      CoxeterMatrix.geometricForm M (simpleRoot (y (k + 1))) (simpleRoot (y k)) = -(1 / 2) := by
    intro k hk
    rw [Glue.geometricForm_comm]
    exact Glue.geometricForm_simpleRoot_of_eq_three (hy3 k hk)
  have fy3 : ∀ k, k + 1 < n →
      CoxeterMatrix.geometricForm M (simpleRoot (y k)) (simpleRoot (y (k + 1))) = -(1 / 2) :=
    fun k hk => Glue.geometricForm_simpleRoot_of_eq_three (hy3 k hk)
  have fy2 : ∀ k l, k < n → l < n → k ≠ l → k + 1 ≠ l → l + 1 ≠ k →
      CoxeterMatrix.geometricForm M (simpleRoot (y k)) (simpleRoot (y l)) = 0 :=
    fun k l hk hl h1 h2 h3 => Glue.geometricForm_simpleRoot_of_eq_two (hy2 k l hk hl h1 h2 h3)
  have fay : CoxeterMatrix.geometricForm M (simpleRoot a) (simpleRoot (y 0)) = -(1 / 2) :=
    Glue.geometricForm_simpleRoot_of_eq_three hya3
  have fya : CoxeterMatrix.geometricForm M (simpleRoot (y 0)) (simpleRoot a) = -(1 / 2) := by
    rw [Glue.geometricForm_comm]
    exact fay
  have fay0 : ∀ k, k < n → k ≠ 0 →
      CoxeterMatrix.geometricForm M (simpleRoot a) (simpleRoot (y k)) = 0 :=
    fun k hk hk0 => Glue.geometricForm_simpleRoot_of_eq_two (hya2 k hk hk0)
  have fya0 : ∀ k, k < n → k ≠ 0 →
      CoxeterMatrix.geometricForm M (simpleRoot (y k)) (simpleRoot a) = 0 := by
    intro k hk hk0
    rw [Glue.geometricForm_comm]
    exact fay0 k hk hk0
  -- the partial sums `P m = α_a + ∑_{l < m} α_{y l}`
  obtain ⟨P, hP⟩ : ∃ P : ℕ → B →₀ ℝ,
      ∀ m, P m = simpleRoot a + ∑ l ∈ Finset.range m, simpleRoot (y l) := ⟨_, fun m => rfl⟩
  have hPs : ∀ m, P (m + 1) = P m + simpleRoot (y m) := by
    intro m
    rw [hP, hP, Finset.sum_range_succ, add_assoc]
  have hPI : ∀ k, k + 1 ≤ n → P n = P (k + 1) + ∑ l ∈ Finset.Ico (k + 1) n, simpleRoot (y l) := by
    intro k hk
    rw [hP, hP, ← Finset.sum_range_add_sum_Ico _ hk, add_assoc]
  -- `B(α_{y m}, P m) = -1/2`
  have key : ∀ m, m < n → CoxeterMatrix.geometricForm M (simpleRoot (y m)) (P m) = -(1 / 2) := by
    intro m hm
    rw [hP, LinearMap.BilinForm.add_right, LinearMap.BilinForm.sum_right]
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · rw [Finset.range_zero, Finset.sum_empty, add_zero, fya]
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [fya0 (m' + 1) hm (by omega), zero_add,
        Finset.sum_eq_single_of_mem m' (Finset.mem_range.mpr (by omega))]
      · exact fy3' m' hm
      · intro l hl hne
        have hl' := Finset.mem_range.mp hl
        exact fy2 (m' + 1) l hm (by omega) (by omega) (by omega) (by omega)
  -- `σ(s_{y m}) (P m) = P (m + 1)`
  have step : ∀ m, m < n →
      CoxeterSystem.geometricRepresentation cs (cs.simple (y m)) (P m) = P (m + 1) := by
    intro m hm
    rw [Glue.geometricRepresentation_simple_apply, key m hm, hPs,
      show (2 : ℝ) * -(1 / 2) = -1 by norm_num, neg_one_smul, sub_neg_eq_add]
  have hu : ∀ m, m ≤ n →
      CoxeterSystem.geometricRepresentation cs (pathWord cs y m) (simpleRoot a) = P m := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [hP, Finset.range_zero, Finset.sum_empty, add_zero]
      exact Glue.geometricRepresentation_one_apply cs _
    | succ m ih =>
      intro hm
      rw [pathWord, Glue.geometricRepresentation_mul_apply, ih (by omega), step m (by omega)]
  have humem : ∀ m, m ≤ n → pathWord cs y m ∈ parabolic cs (C : Set B) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact Subgroup.one_mem _
    | succ m ih =>
      intro hm
      exact Subgroup.mul_mem _ (Glue.simple_mem_parabolic cs (hyC m (by omega))) (ih (by omega))
  -- `P n` is `C`-dominant
  have hIco : ∀ k, k < n →
      -(1 / 2) ≤ ∑ l ∈ Finset.Ico (k + 1) n,
        CoxeterMatrix.geometricForm M (simpleRoot (y k)) (simpleRoot (y l)) := by
    intro k hk
    by_cases hk1 : k + 1 < n
    · rw [Finset.sum_eq_single_of_mem (k + 1) (Finset.mem_Ico.mpr ⟨le_refl _, hk1⟩), fy3 k hk1]
      intro l hl hne
      obtain ⟨hl1, hl2⟩ := Finset.mem_Ico.mp hl
      exact fy2 k l hk hl2 (by omega) (by omega) (by omega)
    · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]
      norm_num
  have hdomS : ∀ j ∈ (C : Set B), 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) (P n) := by
    intro j hj
    obtain ⟨⟨k, hk⟩, rfl⟩ : j ∈ Set.range x := by
      rw [hrange]
      exact hj
    rw [← hyx k hk, hPI k (by omega), LinearMap.BilinForm.add_right, hPs,
      LinearMap.BilinForm.add_right, key k hk, Glue.geometricForm_simpleRoot_self,
      LinearMap.BilinForm.sum_right]
    have := hIco k hk
    linarith
  -- `2 B(α_a, P n) = 1`
  have hfinal : 2 * CoxeterMatrix.geometricForm M (simpleRoot a) (P n) = 1 := by
    rw [hP, LinearMap.BilinForm.add_right, Glue.geometricForm_simpleRoot_self,
      LinearMap.BilinForm.sum_right,
      Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega)), fay]
    · norm_num
    · intro l hl hne
      exact fay0 l (Finset.mem_range.mp hl) hne
  -- `c* = P n`
  have hcstar : cStar a C = P n := by
    unfold cStar
    rw [hP]
    congr 1
    symm
    apply Finset.sum_bij (fun l _ => y l)
    · intro l hl
      exact hyC l (Finset.mem_range.mp hl)
    · intro l1 hl1 l2 hl2 h
      have h1 := Finset.mem_range.mp hl1
      have h2 := Finset.mem_range.mp hl2
      rw [hyx l1 h1, hyx l2 h2] at h
      have := hx.1 h
      simpa using this
    · intro i hi
      obtain ⟨⟨k, hk⟩, hki⟩ : i ∈ Set.range x := by
        rw [hrange]
        exact hi
      exact ⟨k, Finset.mem_range.mpr hk, by rw [hyx k hk]; exact hki⟩
    · intro l _
      rfl
  -- `σ(w₀(C)) α_a` is `C`-dominant
  have spec := Glue.longest_spec cs (C : Set B) hfin
  have hw0mem : longest cs (C : Set B) ∈ parabolic cs (C : Set B) := spec.1
  have hdomR : ∀ j ∈ (C : Set B), 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j)
      (CoxeterSystem.geometricRepresentation cs (longest cs (C : Set B)) (simpleRoot a)) := by
    intro j hj
    have hinv := Glue.geometricForm_geometricRepresentation cs (longest cs (C : Set B))
      (CoxeterSystem.geometricRepresentation cs (longest cs (C : Set B)) (simpleRoot j)) (simpleRoot a)
    rw [← Glue.geometricRepresentation_mul_apply, Glue.longest_mul_self cs _ hfin,
      Glue.geometricRepresentation_one_apply] at hinv
    rw [hinv]
    exact form_simpleRoot_nonneg (Glue.nonpos_of_length_gt cs _ j (spec.2.1 j hj))
      (fun k hk => apply_simpleRoot_eq_zero cs hw0mem hj hk) ha
  -- uniqueness of the dominant vector in the `W_C`-orbit of `α_a`
  have hv : longest cs (C : Set B) * (pathWord cs y n)⁻¹ ∈ parabolic cs (C : Set B) :=
    Subgroup.mul_mem _ hw0mem (Subgroup.inv_mem _ (humem n le_rfl))
  have hvP : CoxeterSystem.geometricRepresentation cs
      (longest cs (C : Set B) * (pathWord cs y n)⁻¹) (P n) =
      CoxeterSystem.geometricRepresentation cs (longest cs (C : Set B)) (simpleRoot a) := by
    rw [Glue.geometricRepresentation_mul_apply, ← hu n le_rfl,
      Glue.geometricRepresentation_inv_apply_apply]
  have heq := eq_of_dom cs (C : Set B) (P n) hdomS _ _ rfl hv (by rw [hvP]; exact hdomR)
  rw [hvP] at heq
  refine ⟨heq.trans hcstar.symm, ?_⟩
  rw [heq]
  exact hfinal

end F13.Dom
