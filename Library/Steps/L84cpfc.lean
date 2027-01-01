/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.L84transport

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace L84F

open F1 F16
open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The geometric representation of `W` on `V` (short name). -/
noncomputable abbrev gr (cs : CoxeterSystem M W) (w : W) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) :=
  F16.CoxeterSystem.geometricRepresentation cs w

/-- The coordinate `x_j = (α_j^∨, x) = 2 B(α_j, x)` (the simple roots have length one). -/
noncomputable def crd (M : CoxeterMatrix B) (x : B →₀ ℝ) (j : B) : ℝ :=
  2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) x

/-- The entry `2 B(α_i, α_j)`. -/
noncomputable def cC (M : CoxeterMatrix B) (i j : B) : ℝ := crd M (simpleRoot j) i

/-! ### Elementary facts on the form and the simple reflections -/

theorem cC_comm (i j : B) : cC M i j = cC M j i := by
  unfold cC crd; rw [F16.Glue.geometricForm_comm]

theorem cC_self (i : B) : cC M i i = 2 := by
  unfold cC crd; rw [F16.Glue.geometricForm_simpleRoot_self]; norm_num

theorem cC_nonpos {i j : B} (h : i ≠ j) : cC M i j ≤ 0 := by
  unfold cC crd
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  have := F8.PD.gram_nonpos (M := M) h
  linarith

theorem crd_add (x y : B →₀ ℝ) (j : B) : crd M (x + y) j = crd M x j + crd M y j := by
  unfold crd; rw [map_add]; ring

theorem crd_smul (t : ℝ) (x : B →₀ ℝ) (j : B) : crd M (t • x) j = t * crd M x j := by
  unfold crd; rw [map_smul, smul_eq_mul]; ring

theorem crd_neg (x : B →₀ ℝ) (j : B) : crd M (-x) j = -crd M x j := by
  unfold crd; rw [map_neg]; ring

theorem crd_sub (x y : B →₀ ℝ) (j : B) : crd M (x - y) j = crd M x j - crd M y j := by
  unfold crd; rw [map_sub]; ring

theorem gr_simple (cs : CoxeterSystem M W) (s : B) (x : B →₀ ℝ) :
    gr cs (cs.simple s) x = x - crd M x s • simpleRoot s :=
  F16.Glue.geometricRepresentation_simple_apply cs s x

theorem gr_mul (cs : CoxeterSystem M W) (u v : W) (x : B →₀ ℝ) : gr cs (u * v) x = gr cs u (gr cs v x) :=
  F16.Glue.geometricRepresentation_mul_apply cs u v x

theorem gr_one (cs : CoxeterSystem M W) (x : B →₀ ℝ) : gr cs 1 x = x :=
  F16.Glue.geometricRepresentation_one_apply cs x

theorem gr_inv_gr (cs : CoxeterSystem M W) (u : W) (x : B →₀ ℝ) : gr cs u⁻¹ (gr cs u x) = x := by
  rw [← gr_mul, inv_mul_cancel, gr_one]

theorem gr_gr_inv (cs : CoxeterSystem M W) (u : W) (x : B →₀ ℝ) : gr cs u (gr cs u⁻¹ x) = x := by
  rw [← gr_mul, mul_inv_cancel, gr_one]

theorem gr_inj (cs : CoxeterSystem M W) (u : W) {x y : B →₀ ℝ} (h : gr cs u x = gr cs u y) : x = y := by
  rw [← gr_inv_gr cs u x, h, gr_inv_gr]

theorem gr_ss (cs : CoxeterSystem M W) (s : B) (x : B →₀ ℝ) :
    gr cs (cs.simple s) (gr cs (cs.simple s) x) = x := by
  rw [← gr_mul, cs.simple_mul_simple_self, gr_one]

theorem sr_apply (s j : B) : simpleRoot s j = if j = s then 1 else 0 := by
  unfold simpleRoot; rw [Finsupp.single_apply]; simp only [eq_comm]

theorem gr_simple_apply (cs : CoxeterSystem M W) (s j : B) (x : B →₀ ℝ) :
    gr cs (cs.simple s) x j = if j = s then x s - crd M x s else x j := by
  rw [gr_simple, Finsupp.sub_apply, Finsupp.smul_apply, sr_apply, smul_eq_mul]
  split_ifs with h
  · subst h; ring
  · ring

theorem crd_simple (cs : CoxeterSystem M W) (s j : B) (x : B →₀ ℝ) :
    crd M (gr cs (cs.simple s) x) j = crd M x j - crd M x s * cC M s j := by
  rw [gr_simple, crd_sub, crd_smul, cC_comm]; rfl

theorem gr_simple_self (cs : CoxeterSystem M W) (s : B) :
    gr cs (cs.simple s) (simpleRoot s) = -simpleRoot s :=
  F16.Glue.geometricRepresentation_simple_simpleRoot cs s

variable [Fintype B]

theorem eq_sum_simple (x : B →₀ ℝ) : x = ∑ i, x i • simpleRoot i := by
  ext j
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, sr_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]; simp

theorem crd_eq_sum (x : B →₀ ℝ) (s : B) : crd M x s = ∑ i, cC M s i * x i := by
  conv_lhs => rw [eq_sum_simple x]
  unfold crd
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  unfold cC crd; ring

/-- The pairing of a root vector with a coordinate vector: `Σ_j β_j y_j`. -/
noncomputable def pr (b : B →₀ ℝ) (y : B → ℝ) : ℝ := ∑ j, b j * y j

theorem pr_crd (b x : B →₀ ℝ) : pr b (crd M x) = 2 * F16.CoxeterMatrix.geometricForm M b x := by
  conv_rhs => rw [eq_sum_simple b]
  rw [map_sum, LinearMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  unfold crd; ring

theorem pr_add_left (a b : B →₀ ℝ) (y : B → ℝ) : pr (a + b) y = pr a y + pr b y := by
  unfold pr; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.add_apply]; ring

theorem pr_neg_left (a : B →₀ ℝ) (y : B → ℝ) : pr (-a) y = -pr a y := by
  unfold pr; rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.neg_apply]; ring

theorem pr_simple (s : B) (y : B → ℝ) : pr (simpleRoot s) y = y s := by
  unfold pr
  simp only [sr_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The action of `s` on coordinate vectors. -/
noncomputable def sy (M : CoxeterMatrix B) (s : B) (y : B → ℝ) (j : B) : ℝ := y j - y s * cC M s j

theorem pr_sy (cs : CoxeterSystem M W) (s : B) (b : B →₀ ℝ) (y : B → ℝ) :
    pr (gr cs (cs.simple s) b) (sy M s y) = pr b y := by
  have h1 : pr (gr cs (cs.simple s) b) (sy M s y)
      = pr b (sy M s y) - crd M b s * sy M s y s := by
    rw [gr_simple, sub_eq_add_neg, pr_add_left, pr_neg_left, sub_eq_add_neg]
    congr 2
    unfold pr
    simp only [Finsupp.smul_apply, sr_apply, smul_eq_mul]
    rw [Finset.sum_eq_single s]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ s) h
  have h2 : pr b (sy M s y) = pr b y - y s * crd M b s := by
    rw [crd_eq_sum]
    unfold pr sy
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2]
  unfold sy
  rw [cC_self]; ring

/-! ### The Euler coordinates of a word -/

/-- The Euler coordinates of `a` at the word `c`: `ε_c(a)_j = a_j + Σ (2 B(α_i, α_j) a_i : i before j in c)` for a
letter `j` of `c`, and `0` for the other `j`. -/
noncomputable def eu (M : CoxeterMatrix B) : List B → (B →₀ ℝ) → B → ℝ
  | [], _, _ => 0
  | s :: c, a, j => if j = s then a s else eu M c a j + (if j ∈ c then cC M s j * a s else 0)

omit [Fintype B] in
theorem eu_notMem {c : List B} {a : B →₀ ℝ} {j : B} (h : j ∉ c) : eu M c a j = 0 := by
  induction c with
  | nil => rfl
  | cons s c ih =>
    rw [List.mem_cons, not_or] at h
    simp only [eu, ite_eq_right h.1, ite_eq_right h.2, ih h.2, add_zero]

omit [Fintype B] in
theorem eu_add (c : List B) (a b : B →₀ ℝ) (j : B) : eu M c (a + b) j = eu M c a j + eu M c b j := by
  induction c with
  | nil => simp [eu]
  | cons s c ih =>
    simp only [eu, ih, Finsupp.add_apply]
    split_ifs <;> ring

omit [Fintype B] in
theorem eu_neg (c : List B) (a : B →₀ ℝ) (j : B) : eu M c (-a) j = -eu M c a j := by
  induction c with
  | nil => simp [eu]
  | cons s c ih =>
    simp only [eu, ih, Finsupp.neg_apply]
    split_ifs <;> ring

omit [Fintype B] in
/-- `ε_c(a)` depends only on the coefficients of `a` at the letters of `c`. -/
theorem eu_congr {c : List B} {a b : B →₀ ℝ} (h : ∀ i ∈ c, a i = b i) (j : B) : eu M c a j = eu M c b j := by
  induction c with
  | nil => rfl
  | cons s c ih =>
    simp only [eu, ih fun i hi => h i (List.mem_cons_of_mem _ hi), h s List.mem_cons_self]

omit [Fintype B] in
/-- `ε_(s c)(a) = ε_c(a)` when `a_s = 0` and `s` is not a letter of `c`. -/
theorem eu_cons_of_zero {s : B} {c : List B} (hs : s ∉ c) {a : B →₀ ℝ} (h : a s = 0) (j : B) :
    eu M (s :: c) a j = eu M c a j := by
  simp only [eu, h, mul_zero, ite_self, add_zero]
  split_ifs with e
  · subst e; rw [eu_notMem hs]
  · rfl

omit [Fintype B] in
theorem eu_append_ne {s : B} {c : List B} {a : B →₀ ℝ} {j : B} (hj : j ≠ s) :
    eu M (c ++ [s]) a j = eu M c a j := by
  induction c with
  | nil => simp [eu, hj]
  | cons t c ih => simp only [List.cons_append, eu, ih, List.mem_append, List.mem_singleton, hj, or_false]

omit [Fintype B] in
theorem eu_append_self {s : B} {c : List B} (hs : s ∉ c) (a : B →₀ ℝ) :
    eu M (c ++ [s]) a s = a s + (c.map fun i => cC M s i * a i).sum := by
  induction c with
  | nil => simp [eu]
  | cons t c ih =>
    rw [List.mem_cons, not_or] at hs
    simp only [List.cons_append, eu, ih hs.2, ite_eq_right hs.1, List.mem_append, List.mem_singleton, or_true, ite_true,
      List.map_cons, List.sum_cons]
    rw [cC_comm t s]; ring

/-- `x_s` as a sum over the letters of a word that carries the support of `x`. -/
theorem crd_eq_list {s : B} {c : List B} (hn : (s :: c).Nodup) {a : B →₀ ℝ} (ha : ∀ i, i ∉ s :: c → a i = 0) :
    crd M a s = 2 * a s + (c.map fun i => cC M s i * a i).sum := by
  rw [crd_eq_sum]
  have h1 : ((s :: c).map fun i => cC M s i * a i).sum = ∑ i ∈ (s :: c).toFinset, cC M s i * a i :=
    (List.sum_toFinset _ hn).symm
  have h2 : ∑ i, cC M s i * a i = ∑ i ∈ (s :: c).toFinset, cC M s i * a i := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
    rw [ha i (fun h => hi (List.mem_toFinset.2 h)), mul_zero]
  rw [h2, ← h1, List.map_cons, List.sum_cons, cC_self]

/-- **Move identity.**  For `a` supported in the letters of `s c`: `ε_(c s)(s a) = s . ε_(s c)(a)` on the letters. -/
theorem eu_move (cs : CoxeterSystem M W) {s : B} {c : List B} (hn : (s :: c).Nodup) {a : B →₀ ℝ}
    (ha : ∀ i, i ∉ s :: c → a i = 0) {j : B} (hj : j ∈ s :: c) :
    eu M (c ++ [s]) (gr cs (cs.simple s) a) j = sy M s (eu M (s :: c) a) j := by
  have hs : s ∉ c := (List.nodup_cons.1 hn).1
  have e : ∀ i ∈ c, gr cs (cs.simple s) a i = a i := fun i hi => by
    rw [gr_simple_apply, ite_eq_right (ne_of_mem_of_not_mem hi hs)]
  unfold sy
  by_cases hjs : j = s
  · subst hjs
    rw [eu_append_self hs, cC_self]
    have : (c.map fun i => cC M j i * gr cs (cs.simple j) a i) = c.map fun i => cC M j i * a i :=
      List.map_congr_left fun i hi => by rw [e i hi]
    rw [this, gr_simple_apply, ite_eq_left rfl, crd_eq_list hn ha]
    simp only [eu, ite_true]; ring
  · have hjc : j ∈ c := (List.mem_cons.1 hj).resolve_left hjs
    rw [eu_append_ne hjs, eu_congr e]
    simp only [eu, ite_eq_right hjs, ite_eq_left hjc, ite_true]; ring

/-- `c⁻¹ r = r + a` for the vector `r` with coordinates `-ε_c(a)` on the letters of `c`, `a` supported there. -/
theorem inv_word_ray (cs : CoxeterSystem M W) (c : List B) (hn : c.Nodup) :
    ∀ (a r : B →₀ ℝ), (∀ i, i ∉ c → a i = 0) → (∀ j ∈ c, crd M r j = -eu M c a j) →
      gr cs (cs.wordProd c.reverse) r = r + a := by
  induction c with
  | nil =>
    intro a r ha _
    have : a = 0 := Finsupp.ext fun i => ha i (by simp)
    rw [this, List.reverse_nil, cs.wordProd_nil, gr_one, add_zero]
  | cons s c ih =>
    intro a r ha hr
    have hs : s ∉ c := (List.nodup_cons.1 hn).1
    rw [List.reverse_cons, cs.wordProd_append, cs.wordProd_singleton, gr_mul]
    have h0 : crd M r s = -a s := by
      rw [hr s List.mem_cons_self]; simp [eu]
    have h1 : gr cs (cs.simple s) r = r + a s • simpleRoot s := by
      rw [gr_simple, h0, neg_smul, sub_neg_eq_add]
    have h2 := ih (List.nodup_cons.1 hn).2 (a - a s • simpleRoot s) (gr cs (cs.simple s) r) (fun i hi => by
      rw [Finsupp.sub_apply, Finsupp.smul_apply, sr_apply, smul_eq_mul]
      by_cases his : i = s
      · subst his; simp
      · rw [ite_eq_right his, ha i (by simp [his, hi])]; ring) (fun j hj => by
      have hjs : j ≠ s := fun h => hs (h ▸ hj)
      rw [crd_simple, hr j (List.mem_cons_of_mem _ hj), h0]
      rw [eu_congr (c := c) (a := a - a s • simpleRoot s) (b := a) (fun i hi => by
        rw [Finsupp.sub_apply, Finsupp.smul_apply, sr_apply, ite_eq_right (ne_of_mem_of_not_mem hi hs)]; simp)]
      simp only [eu, ite_eq_right hjs, ite_eq_left hj]; ring)
    rw [h2, h1]; abel

/-- A vector supported in the letters of `c` and fixed by `c⁻¹` is zero. -/
theorem fixed_eq_zero [Finite W] (cs : CoxeterSystem M W) (c : List B) (hn : c.Nodup) (z : B →₀ ℝ)
    (hz : ∀ i, i ∉ c → z i = 0) (hf : gr cs (cs.wordProd c.reverse) z = z) : z = 0 := by
  have off : ∀ (l : List B) (x : B →₀ ℝ) (i : B), i ∉ l → gr cs (cs.wordProd l) x i = x i := by
    intro l
    induction l with
    | nil => intro x i _; rw [cs.wordProd_nil, gr_one]
    | cons t l ih =>
      intro x i hi
      rw [List.mem_cons, not_or] at hi
      rw [cs.wordProd_cons, gr_mul, gr_simple_apply, ite_eq_right hi.1, ih x i hi.2]
  have key : ∀ (l : List B), l.Nodup → ∀ x, gr cs (cs.wordProd l.reverse) x = x → ∀ i ∈ l, crd M x i = 0 := by
    intro l
    induction l with
    | nil => intro _ x _ i hi; simp at hi
    | cons s l ih =>
      intro hl x hx i hi
      have hs : s ∉ l := (List.nodup_cons.1 hl).1
      rw [List.reverse_cons, cs.wordProd_append, cs.wordProd_singleton, gr_mul] at hx
      have h1 := DFunLike.congr_fun hx s
      rw [off _ _ _ (by simpa using hs), gr_simple_apply, ite_eq_left rfl] at h1
      have h0 : crd M x s = 0 := by linarith
      rcases List.mem_cons.1 hi with rfl | hi
      · exact h0
      · refine ih (List.nodup_cons.1 hl).2 x ?_ i hi
        rw [gr_simple, h0, zero_smul, sub_zero] at hx
        exact hx
  by_contra hne
  have hp : 0 < F16.CoxeterMatrix.geometricForm M z z := F16.Glue.geometricForm_pos cs z hne
  have : pr z (crd M z) = 0 := Finset.sum_eq_zero fun i _ => by
    by_cases hi : i ∈ c
    · rw [key c hn z hf i hi, mul_zero]
    · rw [hz i hi, zero_mul]
  rw [pr_crd] at this
  linarith

end L84F

namespace L84F

open F1 F16
open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-! ### Labels, the move on labels, compatibility at a word -/

/-- `a` is the negative of a simple root. -/
def Neg (a : B →₀ ℝ) : Prop := ∃ i, a = -simpleRoot i

/-- The labels at the word `c`: the positive roots supported in the letters of `c`, and `-α_i` for a letter `i`. -/
def IsLab (cs : CoxeterSystem M W) (c : List B) (a : B →₀ ℝ) : Prop :=
  (a ∈ positiveRoots cs ∧ ∀ i, i ∉ c → a i = 0) ∨ ∃ i ∈ c, a = -simpleRoot i

/-- The move on labels: `s` acts by the reflection, except that `-α_i` is fixed for `i ≠ s`. -/
noncomputable def mv (cs : CoxeterSystem M W) (s : B) (a : B →₀ ℝ) : B →₀ ℝ :=
  if ∃ i, i ≠ s ∧ a = -simpleRoot i then a else gr cs (cs.simple s) a

theorem nsr_apply (s j : B) : (-simpleRoot s : B →₀ ℝ) j = if j = s then -1 else 0 := by
  rw [Finsupp.neg_apply, sr_apply]; split_ifs <;> simp

theorem nsr_inj {i j : B} (h : (-simpleRoot i : B →₀ ℝ) = -simpleRoot j) : i = j := by
  have := DFunLike.congr_fun h i
  rw [nsr_apply, nsr_apply, ite_eq_left rfl] at this
  by_contra hne
  rw [ite_eq_right hne] at this; norm_num at this

theorem not_neg_of_pos {cs : CoxeterSystem M W} {a : B →₀ ℝ} (h : a ∈ positiveRoots cs) : ¬ Neg a := by
  rintro ⟨i, rfl⟩
  have := h.2 i
  rw [nsr_apply, ite_eq_left rfl] at this; norm_num at this

theorem sr_not_neg (s : B) : ¬ Neg (simpleRoot s : B →₀ ℝ) := by
  rintro ⟨i, h⟩
  have := DFunLike.congr_fun h s
  rw [sr_apply, nsr_apply, ite_eq_left rfl] at this
  split_ifs at this <;> norm_num at this

theorem sr_pos (cs : CoxeterSystem M W) (s : B) : simpleRoot s ∈ positiveRoots cs :=
  ⟨F16.Glue.simpleRoot_mem_roots cs s, fun j => by rw [sr_apply]; split_ifs <;> norm_num⟩

theorem gr_pos (cs : CoxeterSystem M W) (s : B) {a : B →₀ ℝ} (h : a ∈ positiveRoots cs) (hne : a ≠ simpleRoot s) :
    gr cs (cs.simple s) a ∈ positiveRoots cs :=
  (F20.TauApi.TauInt.simple_apply_mem_positiveRoots cs s h hne).1

theorem mv_neg_ne (cs : CoxeterSystem M W) {s i : B} (h : i ≠ s) : mv cs s (-simpleRoot i) = -simpleRoot i := by
  unfold mv; rw [ite_eq_left ⟨i, h, rfl⟩]

theorem mv_neg_self (cs : CoxeterSystem M W) (s : B) : mv cs s (-simpleRoot s) = simpleRoot s := by
  unfold mv
  rw [ite_eq_right, map_neg, gr_simple_self, neg_neg]
  rintro ⟨i, h, e⟩; exact h (nsr_inj e).symm

theorem mv_not_neg (cs : CoxeterSystem M W) (s : B) {a : B →₀ ℝ} (h : ¬ Neg a) :
    mv cs s a = gr cs (cs.simple s) a := by
  unfold mv; rw [ite_eq_right]
  rintro ⟨i, _, e⟩; exact h ⟨i, e⟩

theorem mv_pos (cs : CoxeterSystem M W) (s : B) {a : B →₀ ℝ} (h : a ∈ positiveRoots cs) :
    mv cs s a = gr cs (cs.simple s) a := mv_not_neg cs s (not_neg_of_pos h)

theorem mv_self (cs : CoxeterSystem M W) (s : B) : mv cs s (simpleRoot s) = -simpleRoot s := by
  rw [mv_not_neg cs s (sr_not_neg s), gr_simple_self]

/-- The four kinds of labels at a word with the letter `s`. -/
theorem lab_cases {cs : CoxeterSystem M W} {c : List B} {a : B →₀ ℝ} (h : IsLab cs c a) (s : B) :
    a = -simpleRoot s ∨ (∃ i ∈ c, i ≠ s ∧ a = -simpleRoot i) ∨ a = simpleRoot s ∨
      (a ∈ positiveRoots cs ∧ a ≠ simpleRoot s ∧ ∀ i, i ∉ c → a i = 0) := by
  rcases h with ⟨h, h'⟩ | ⟨i, hi, rfl⟩
  · by_cases e : a = simpleRoot s
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr ⟨h, e, h'⟩))
  · by_cases e : i = s
    · subst e; exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨i, hi, e, rfl⟩)

theorem lab_supp {cs : CoxeterSystem M W} {c : List B} {a : B →₀ ℝ} (h : IsLab cs c a) :
    ∀ i, i ∉ c → a i = 0 := by
  rcases h with ⟨_, h'⟩ | ⟨i, hi, rfl⟩
  · exact h'
  · intro j hj; rw [nsr_apply, ite_eq_right (ne_of_mem_of_not_mem hi hj).symm]

theorem lab_mem_congr {cs : CoxeterSystem M W} {c d : List B} (hcd : ∀ i, i ∈ c ↔ i ∈ d) {a : B →₀ ℝ} :
    IsLab cs c a ↔ IsLab cs d a := by
  unfold IsLab; simp only [hcd]

theorem ne_head {i s : B} {c : List B} (h : i ∉ s :: c) : i ≠ s := fun e => h (e ▸ List.mem_cons_self)

theorem mem_rot {s : B} {c : List B} (i : B) : i ∈ c ++ [s] ↔ i ∈ s :: c := by simp [or_comm]

theorem mv_mv (cs : CoxeterSystem M W) (s : B) {c : List B} {a : B →₀ ℝ} (h : IsLab cs c a) :
    mv cs s (mv cs s a) = a := by
  rcases lab_cases h s with rfl | ⟨i, _, hi, rfl⟩ | rfl | ⟨h1, h2, _⟩
  · rw [mv_neg_self, mv_self]
  · rw [mv_neg_ne cs hi, mv_neg_ne cs hi]
  · rw [mv_self, mv_neg_self]
  · rw [mv_pos cs s h1, mv_pos cs s (gr_pos cs s h1 h2), gr_ss]

theorem mv_lab (cs : CoxeterSystem M W) {s : B} {c : List B} (hs : s ∈ c) {a : B →₀ ℝ} (h : IsLab cs c a) :
    IsLab cs c (mv cs s a) := by
  rcases lab_cases h s with rfl | ⟨i, hi, hne, rfl⟩ | rfl | ⟨h1, h2, h3⟩
  · rw [mv_neg_self]
    exact Or.inl ⟨sr_pos cs s, fun i hi => by rw [sr_apply, ite_eq_right (ne_of_mem_of_not_mem hs hi).symm]⟩
  · rw [mv_neg_ne cs hne]; exact Or.inr ⟨i, hi, rfl⟩
  · rw [mv_self]; exact Or.inr ⟨s, hs, rfl⟩
  · rw [mv_pos cs s h1]
    refine Or.inl ⟨gr_pos cs s h1 h2, fun i hi => ?_⟩
    rw [gr_simple_apply, ite_eq_right (ne_of_mem_of_not_mem hs hi).symm, h3 i hi]

/-- The coordinates of the ray of the label `a` at the word `c`: `ω_i` for `a = -α_i`, and `-ε_c(a)` for a
positive root. -/
noncomputable def mu (M : CoxeterMatrix B) (c : List B) (a : B →₀ ℝ) (j : B) : ℝ :=
  if Neg a then -a j else -eu M c a j

theorem mu_neg (c : List B) (i j : B) : mu M c (-simpleRoot i) j = if j = i then 1 else 0 := by
  unfold mu; rw [ite_eq_left ⟨i, rfl⟩, nsr_apply]; split_ifs <;> simp

theorem mu_not_neg (c : List B) {a : B →₀ ℝ} (h : ¬ Neg a) (j : B) : mu M c a j = -eu M c a j := by
  unfold mu; rw [ite_eq_right h]

theorem mu_notMem {cs : CoxeterSystem M W} {c : List B} {a : B →₀ ℝ} (h : IsLab cs c a) {j : B} (hj : j ∉ c) :
    mu M c a j = 0 := by
  unfold mu; rw [lab_supp h j hj, eu_notMem hj]; simp

theorem mu_head {s : B} {c : List B} {a : B →₀ ℝ} (h : ¬ Neg a) : mu M (s :: c) a s = -a s := by
  rw [mu_not_neg _ h]; simp [eu]

variable [Fintype B]

/-- Compatibility of two different labels at the word `c`: `-α_i` and `b` are compatible iff `b_i = 0`; two
positive roots are compatible iff both Euler pairings `ε_c(a, b)`, `ε_c(b, a)` are nonnegative. -/
def Cmp (M : CoxeterMatrix B) (c : List B) (a b : B →₀ ℝ) : Prop :=
  (∀ i, a = -simpleRoot i → b i = 0) ∧ (∀ i, b = -simpleRoot i → a i = 0) ∧
    (¬ Neg a → ¬ Neg b → 0 ≤ pr b (eu M c a) ∧ 0 ≤ pr a (eu M c b))

theorem Cmp.symm {c : List B} {a b : B →₀ ℝ} (h : Cmp M c a b) : Cmp M c b a :=
  ⟨h.2.1, h.1, fun ha hb => (h.2.2 hb ha).symm⟩

theorem pr_congr {b : B →₀ ℝ} {y z : B → ℝ} (h : ∀ i, b i ≠ 0 → y i = z i) : pr b y = pr b z :=
  Finset.sum_congr rfl fun i _ => by
    by_cases hb : b i = 0
    · rw [hb, zero_mul, zero_mul]
    · rw [h i hb]

/-- The Euler pairing is carried by a move. -/
theorem pr_eu_move (cs : CoxeterSystem M W) {s : B} {c : List B} (hn : (s :: c).Nodup) {a b : B →₀ ℝ}
    (ha : ∀ i, i ∉ s :: c → a i = 0) (hb : ∀ i, i ∉ s :: c → b i = 0) :
    pr (gr cs (cs.simple s) b) (eu M (c ++ [s]) (gr cs (cs.simple s) a)) = pr b (eu M (s :: c) a) := by
  rw [← pr_sy cs s b]
  refine pr_congr fun i hi => eu_move cs hn ha ?_
  by_contra hic
  have hne : i ≠ s := fun h => hic (h ▸ List.mem_cons_self)
  rw [gr_simple_apply, ite_eq_right hne] at hi
  exact hi (hb i hic)

omit [Fintype B] in
theorem eu_head {s : B} {c : List B} {a : B →₀ ℝ} : eu M (s :: c) a s = a s := by simp [eu]

theorem pr_simple_eu {s : B} {c : List B} {a : B →₀ ℝ} : pr (simpleRoot s) (eu M (s :: c) a) = a s := by
  rw [pr_simple, eu_head]

theorem pr_eu_simple (cs : CoxeterSystem M W) {s : B} {c : List B} (hn : (s :: c).Nodup) {b : B →₀ ℝ}
    (hb : ∀ i, i ∉ s :: c → b i = 0) :
    pr b (eu M (s :: c) (simpleRoot s)) = -(gr cs (cs.simple s) b) s := by
  have h1 := pr_eu_move cs hn (a := simpleRoot s) (b := b) (fun i hi => by
    rw [sr_apply, ite_eq_right (ne_head hi)]) hb
  have hs : s ∉ c := (List.nodup_cons.1 hn).1
  rw [← h1, gr_simple_self]
  unfold pr
  rw [Finset.sum_eq_single s]
  · rw [eu_neg, eu_append_self hs, sr_apply, ite_eq_left rfl]
    have : (c.map fun i => cC M s i * (simpleRoot s : B →₀ ℝ) i).sum = 0 := by
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      rw [sr_apply, ite_eq_right (ne_of_mem_of_not_mem hi hs), mul_zero]
    rw [this]; ring
  · intro j _ hj
    rw [eu_neg, eu_append_ne hj, eu_congr (c := c) (a := simpleRoot s) (b := 0) (fun i hi => by
      rw [sr_apply, ite_eq_right (ne_of_mem_of_not_mem hi hs)]; rfl)]
    have : ∀ (l : List B) (k : B), eu M l (0 : B →₀ ℝ) k = 0 := by
      intro l; induction l with
      | nil => intro k; rfl
      | cons t l ih => intro k; simp [eu, ih]
    rw [this]; ring
  · intro h; exact absurd (Finset.mem_univ s) h

/-- **Compatibility is carried by a move.** -/
theorem cmp_move (cs : CoxeterSystem M W) {s : B} {c : List B} (hn : (s :: c).Nodup) {a b : B →₀ ℝ}
    (ha : IsLab cs (s :: c) a) (hb : IsLab cs (s :: c) b) (hab : a ≠ b) :
    Cmp M (s :: c) a b ↔ Cmp M (c ++ [s]) (mv cs s a) (mv cs s b) := by
  have hs : s ∉ c := (List.nodup_cons.1 hn).1
  -- the case `a = -α_s`
  have A : ∀ b, IsLab cs (s :: c) b → -simpleRoot s ≠ b →
      (Cmp M (s :: c) (-simpleRoot s) b ↔ Cmp M (c ++ [s]) (mv cs s (-simpleRoot s)) (mv cs s b)) := by
    intro b hb hne
    rw [mv_neg_self]
    rcases lab_cases hb s with rfl | ⟨i, _, hi, rfl⟩ | rfl | ⟨h1, h2, h3⟩
    · exact absurd rfl hne
    · rw [mv_neg_ne cs hi]
      refine iff_of_true ⟨fun k hk => ?_, fun k hk => ?_, fun h => absurd ⟨s, rfl⟩ h⟩
        ⟨fun k hk => absurd ⟨k, hk⟩ (sr_not_neg s), fun k hk => ?_, fun _ h => absurd ⟨i, rfl⟩ h⟩
      · rw [← nsr_inj hk, nsr_apply, ite_eq_right hi.symm]
      · rw [← nsr_inj hk, nsr_apply, ite_eq_right hi]
      · rw [← nsr_inj hk, sr_apply, ite_eq_right hi]
    · rw [mv_self]
      refine iff_of_false (fun h => ?_) (fun h => ?_)
      · have := h.1 s rfl; rw [sr_apply, ite_eq_left rfl] at this; norm_num at this
      · have := h.2.1 s rfl; rw [sr_apply, ite_eq_left rfl] at this; norm_num at this
    · have hbn := not_neg_of_pos h1
      have h4 := gr_pos cs s h1 h2
      have h4n := not_neg_of_pos h4
      rw [mv_pos cs s h1]
      have e1 : pr (gr cs (cs.simple s) b) (eu M (c ++ [s]) (simpleRoot s)) = (gr cs (cs.simple s) b) s := by
        have := pr_eu_move cs hn (a := -simpleRoot s) (b := b)
          (fun i hi => by rw [nsr_apply, ite_eq_right (ne_head hi)]) h3
        rw [map_neg, gr_simple_self, neg_neg] at this
        rw [this]
        have e : eu M (s :: c) (-simpleRoot s) = fun j => -eu M (s :: c) (simpleRoot s) j := funext fun j => eu_neg _ _ _
        rw [e]
        have : pr b (fun j => -eu M (s :: c) (simpleRoot s) j) = -pr b (eu M (s :: c) (simpleRoot s)) := by
          unfold pr; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [this, pr_eu_simple cs hn h3, neg_neg]
      have e2 : pr (simpleRoot s) (eu M (c ++ [s]) (gr cs (cs.simple s) b)) = -b s := by
        have := pr_eu_move cs hn (a := b) (b := -simpleRoot s) h3
          (fun i hi => by rw [nsr_apply, ite_eq_right (ne_head hi)])
        rw [map_neg, gr_simple_self, neg_neg] at this
        rw [this, pr_neg_left, pr_simple_eu]
      constructor
      · intro h
        have h0 : b s = 0 := h.1 s rfl
        refine ⟨fun k hk => absurd ⟨k, hk⟩ (sr_not_neg s), fun k hk => absurd ⟨k, hk⟩ h4n, fun _ _ => ⟨?_, ?_⟩⟩
        · rw [e1]; exact h4.2 s
        · rw [e2, h0, neg_zero]
      · intro h
        have h0 := (h.2.2 (sr_not_neg s) h4n).2
        rw [e2] at h0
        have h5 := h1.2 s
        have h0 : b s = 0 := by linarith
        refine ⟨fun k hk => by rw [← nsr_inj hk]; exact h0, fun k hk => absurd ⟨k, hk⟩ hbn,
          fun h => absurd ⟨s, rfl⟩ h⟩
  -- the case `a = -α_i`, `i ≠ s`, `b` not `-α_s`
  have A2 : ∀ i, i ∈ s :: c → i ≠ s → ∀ b, IsLab cs (s :: c) b → -simpleRoot i ≠ b → b ≠ -simpleRoot s →
      (Cmp M (s :: c) (-simpleRoot i) b ↔ Cmp M (c ++ [s]) (mv cs s (-simpleRoot i)) (mv cs s b)) := by
    intro i hi his b hb hne hbs
    rw [mv_neg_ne cs his]
    rcases lab_cases hb s with h | ⟨k, _, hk, rfl⟩ | rfl | ⟨h1, h2, h3⟩
    · exact absurd h hbs
    · rw [mv_neg_ne cs hk]
      have hki : k ≠ i := fun h => hne (h ▸ rfl)
      refine iff_of_true ⟨fun l hl => ?_, fun l hl => ?_, fun h => absurd ⟨i, rfl⟩ h⟩
        ⟨fun l hl => ?_, fun l hl => ?_, fun h => absurd ⟨i, rfl⟩ h⟩
      · rw [← nsr_inj hl, nsr_apply, ite_eq_right hki.symm]
      · rw [← nsr_inj hl, nsr_apply, ite_eq_right hki]
      · rw [← nsr_inj hl, nsr_apply, ite_eq_right hki.symm]
      · rw [← nsr_inj hl, nsr_apply, ite_eq_right hki]
    · rw [mv_self]
      refine iff_of_true ⟨fun l hl => ?_, fun l hl => absurd ⟨l, hl⟩ (sr_not_neg s), fun h => absurd ⟨i, rfl⟩ h⟩
        ⟨fun l hl => ?_, fun l hl => ?_, fun h => absurd ⟨i, rfl⟩ h⟩
      · rw [← nsr_inj hl, sr_apply, ite_eq_right his]
      · rw [← nsr_inj hl, nsr_apply, ite_eq_right his]
      · rw [← nsr_inj hl, nsr_apply, ite_eq_right his.symm]
    · have hbn := not_neg_of_pos h1
      have h4n := not_neg_of_pos (gr_pos cs s h1 h2)
      rw [mv_pos cs s h1]
      have e : gr cs (cs.simple s) b i = b i := by rw [gr_simple_apply, ite_eq_right his]
      constructor
      · intro h
        exact ⟨fun l hl => by rw [← nsr_inj hl, e]; exact h.1 i rfl, fun l hl => absurd ⟨l, hl⟩ h4n,
          fun h => absurd ⟨i, rfl⟩ h⟩
      · intro h
        exact ⟨fun l hl => by rw [← nsr_inj hl, ← e]; exact h.1 i rfl, fun l hl => absurd ⟨l, hl⟩ hbn,
          fun h => absurd ⟨i, rfl⟩ h⟩
  -- the case `a = α_s`, `b` a positive root different from `α_s`
  have A3 : ∀ b, b ∈ positiveRoots cs → b ≠ simpleRoot s → (∀ i, i ∉ s :: c → b i = 0) →
      (Cmp M (s :: c) (simpleRoot s) b ↔ Cmp M (c ++ [s]) (mv cs s (simpleRoot s)) (mv cs s b)) := by
    intro b h1 h2 h3
    have hbn := not_neg_of_pos h1
    have h4 := gr_pos cs s h1 h2
    have h4n := not_neg_of_pos h4
    rw [mv_self, mv_pos cs s h1]
    constructor
    · intro h
      have h0 := (h.2.2 (sr_not_neg s) hbn).1
      rw [pr_eu_simple cs hn h3] at h0
      have h5 := h4.2 s
      refine ⟨fun l hl => by rw [← nsr_inj hl]; linarith, fun l hl => absurd ⟨l, hl⟩ h4n,
        fun h => absurd ⟨s, rfl⟩ h⟩
    · intro h
      have h0 := h.1 s rfl
      refine ⟨fun l hl => absurd ⟨l, hl⟩ (sr_not_neg s), fun l hl => absurd ⟨l, hl⟩ hbn, fun _ _ => ⟨?_, ?_⟩⟩
      · rw [pr_eu_simple cs hn h3, h0, neg_zero]
      · rw [pr_simple_eu]; exact h1.2 s
  have sw : ∀ {c' : List B} {x y : B →₀ ℝ}, Cmp M c' x y ↔ Cmp M c' y x := ⟨Cmp.symm, Cmp.symm⟩
  by_cases ha0 : a = -simpleRoot s
  · subst ha0; exact A b hb hab
  by_cases hb0 : b = -simpleRoot s
  · subst hb0; rw [sw, A a ha hab.symm, sw]
  rcases lab_cases ha s with h | ⟨i, hi, his, rfl⟩ | rfl | ⟨h1, h2, h3⟩
  · exact absurd h ha0
  · exact A2 i hi his b hb hab hb0
  · rcases lab_cases hb s with h | ⟨i, hi, his, rfl⟩ | rfl | ⟨h1, h2, h3⟩
    · exact absurd h hb0
    · rw [sw, A2 i hi his _ ha hab.symm ha0, sw]
    · exact absurd rfl hab
    · exact A3 b h1 h2 h3
  · rcases lab_cases hb s with h | ⟨i, hi, his, rfl⟩ | rfl | ⟨g1, g2, g3⟩
    · exact absurd h hb0
    · rw [sw, A2 i hi his _ ha hab.symm ha0, sw]
    · rw [sw, A3 a h1 h2 h3, sw]
    · have an := not_neg_of_pos h1
      have bn := not_neg_of_pos g1
      have an' := not_neg_of_pos (gr_pos cs s h1 h2)
      have bn' := not_neg_of_pos (gr_pos cs s g1 g2)
      rw [mv_pos cs s h1, mv_pos cs s g1]
      unfold Cmp
      rw [pr_eu_move cs hn h3 g3, pr_eu_move cs hn g3 h3]
      exact ⟨fun h => ⟨fun l hl => absurd ⟨l, hl⟩ an', fun l hl => absurd ⟨l, hl⟩ bn', fun _ _ => h.2.2 an bn⟩,
        fun h => ⟨fun l hl => absurd ⟨l, hl⟩ an, fun l hl => absurd ⟨l, hl⟩ bn, fun _ _ => h.2.2 an' bn'⟩⟩

/-- **The ray of a moved label** is the reflected ray, on the letters of the word (label not `-α_s`). -/
theorem mu_move (cs : CoxeterSystem M W) {s : B} {c : List B} (hn : (s :: c).Nodup) {a : B →₀ ℝ}
    (ha : IsLab cs (s :: c) a) (hne : a ≠ -simpleRoot s) {j : B} (hj : j ∈ s :: c) :
    mu M (c ++ [s]) (mv cs s a) j = sy M s (mu M (s :: c) a) j := by
  have key : ∀ a, ¬ Neg a → (∀ i, i ∉ s :: c → a i = 0) →
      -eu M (c ++ [s]) (gr cs (cs.simple s) a) j = sy M s (mu M (s :: c) a) j := by
    intro a h h3
    rw [eu_move cs hn h3 hj]
    unfold sy
    rw [mu_not_neg _ h, mu_not_neg _ h]; ring
  rcases lab_cases ha s with h | ⟨i, _, hi, rfl⟩ | rfl | ⟨h1, h2, h3⟩
  · exact absurd h hne
  · rw [mv_neg_ne cs hi]; unfold sy
    rw [mu_neg, mu_neg, mu_neg, ite_eq_right hi.symm]; ring
  · have h := key (simpleRoot s) (sr_not_neg s) (lab_supp ha)
    rw [← h, gr_simple_self, mv_self, mu_neg, eu_neg, neg_neg]
    by_cases hjs : j = s
    · subst hjs
      rw [eu_append_self (List.nodup_cons.1 hn).1, sr_apply, ite_eq_left rfl]
      have : (c.map fun i => cC M j i * (simpleRoot j : B →₀ ℝ) i).sum = 0 := by
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        rw [sr_apply, ite_eq_right (ne_of_mem_of_not_mem hi (List.nodup_cons.1 hn).1), mul_zero]
      rw [this, add_zero]
    · rw [ite_eq_right hjs, eu_append_ne hjs]
      have : ∀ (l : List B), s ∉ l → ∀ k, eu M l (simpleRoot s : B →₀ ℝ) k = 0 := by
        intro l; induction l with
        | nil => intro _ k; rfl
        | cons t l ih =>
          intro hl k
          rw [List.mem_cons, not_or] at hl
          simp only [eu, ih hl.2, sr_apply, ite_eq_right (Ne.symm hl.1)]; simp
      rw [this c (List.nodup_cons.1 hn).1]
  · rw [mv_pos cs s h1, mu_not_neg _ (not_neg_of_pos (gr_pos cs s h1 h2))]
    exact key a (not_neg_of_pos h1) h3

/-- The ray of the label `α_s` at a word that ends in `s` is `-ω_s`. -/
theorem mu_last {s : B} {c : List B} (hs : s ∉ c) (j : B) :
    mu M (c ++ [s]) (simpleRoot s) j = if j = s then -1 else 0 := by
  rw [mu_not_neg _ (sr_not_neg s)]
  by_cases hjs : j = s
  · subst hjs
    rw [eu_append_self hs, sr_apply, ite_eq_left rfl, ite_eq_left rfl]
    have : (c.map fun i => cC M j i * (simpleRoot j : B →₀ ℝ) i).sum = 0 := by
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      rw [sr_apply, ite_eq_right (ne_of_mem_of_not_mem hi hs), mul_zero]
    rw [this, add_zero]
  · rw [ite_eq_right hjs, eu_append_ne hjs]
    have : ∀ (l : List B), s ∉ l → ∀ k, eu M l (simpleRoot s : B →₀ ℝ) k = 0 := by
      intro l; induction l with
      | nil => intro _ k; rfl
      | cons t l ih =>
        intro hl k
        rw [List.mem_cons, not_or] at hl
        simp only [eu, ih hl.2, sr_apply, ite_eq_right (Ne.symm hl.1)]; simp
    rw [this c hs, neg_zero]

end L84F

namespace L84F

open F1 F16
open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-! ### Every label is carried to the negative simple root of the head letter by finitely many moves -/

/-- `Hits c a`: some number of moves (rotate the word, move the label) leads to a word `s c'` with the label `-α_s`. -/
inductive Hits (cs : CoxeterSystem M W) : List B → (B →₀ ℝ) → Prop
  | now (s : B) (c : List B) : Hits cs (s :: c) (-simpleRoot s)
  | step {s : B} {c : List B} {a : B →₀ ℝ} : Hits cs (c ++ [s]) (mv cs s a) → Hits cs (s :: c) a

theorem hits_neg (cs : CoxeterSystem M W) (i : B) : ∀ (l r : List B), Hits cs (l ++ i :: r) (-simpleRoot i)
  | [], r => Hits.now i r
  | t :: l, r => by
    by_cases h : i = t
    · subst h; exact Hits.now i _
    · refine Hits.step ?_
      rw [mv_neg_ne cs h]; change Hits cs ((l ++ i :: r) ++ [t]) _; rw [List.append_assoc]
      exact hits_neg cs i l (r ++ [t])

theorem hits_neg' (cs : CoxeterSystem M W) {i : B} {c : List B} (h : i ∈ c) : Hits cs c (-simpleRoot i) := by
  obtain ⟨l, r, rfl⟩ := List.append_of_mem h
  exact hits_neg cs i l r

theorem not_hits_pass (cs : CoxeterSystem M W) : ∀ (l d : List B) (a : B →₀ ℝ), ¬ Hits cs (l ++ d) a →
    a ∈ positiveRoots cs →
      ¬ Hits cs (d ++ l) (gr cs (cs.wordProd l.reverse) a) ∧ gr cs (cs.wordProd l.reverse) a ∈ positiveRoots cs
  | [], d, a, h, ha => by
    rw [List.reverse_nil, cs.wordProd_nil, gr_one]; simpa using ⟨h, ha⟩
  | s :: l, d, a, h, ha => by
    have hne : a ≠ simpleRoot s := by
      rintro rfl
      refine h (Hits.step ?_)
      rw [mv_self]
      exact hits_neg' cs (by simp)
    have h1 : ¬ Hits cs (l ++ (d ++ [s])) (gr cs (cs.simple s) a) := fun hh => h (Hits.step (by
      rw [mv_pos cs s ha]; change Hits cs ((l ++ d) ++ [s]) _; rw [List.append_assoc]; exact hh))
    have h2 := not_hits_pass cs l (d ++ [s]) _ h1 (gr_pos cs s ha hne)
    rw [List.reverse_cons, cs.wordProd_append, cs.wordProd_singleton, gr_mul]
    simpa using h2

variable [Fintype B]

theorem hits_all [Finite W] (cs : CoxeterSystem M W) {c : List B} (hn : c.Nodup) {a : B →₀ ℝ}
    (ha : IsLab cs c a) : Hits cs c a := by
  rcases ha with ⟨ha, hs⟩ | ⟨i, hi, rfl⟩
  swap
  · exact hits_neg' cs hi
  by_contra hno
  obtain ⟨g, hg⟩ : ∃ g, g = cs.wordProd c.reverse := ⟨_, rfl⟩
  have off : ∀ (l : List B), (∀ i ∈ l, i ∈ c) → ∀ (x : B →₀ ℝ) (i : B), i ∉ c →
      gr cs (cs.wordProd l) x i = x i := by
    intro l
    induction l with
    | nil => intro _ x i _; rw [cs.wordProd_nil, gr_one]
    | cons t l ih =>
      intro hl x i hi
      rw [cs.wordProd_cons, gr_mul, gr_simple_apply,
        ite_eq_right (ne_of_mem_of_not_mem (hl t List.mem_cons_self) hi).symm,
        ih (fun k hk => hl k (List.mem_cons_of_mem _ hk)) x i hi]
  have it : ∀ m : ℕ, ¬ Hits cs c (gr cs (g ^ m) a) ∧ gr cs (g ^ m) a ∈ positiveRoots cs ∧
      ∀ i, i ∉ c → gr cs (g ^ m) a i = 0 := by
    intro m
    induction m with
    | zero => rw [pow_zero, gr_one]; exact ⟨hno, ha, hs⟩
    | succ m ih =>
      have h := not_hits_pass cs c [] (gr cs (g ^ m) a) (by simpa using ih.1) ih.2.1
      rw [pow_succ', gr_mul]
      refine ⟨by simpa [hg] using h.1, by rw [hg] at h ⊢; exact h.2, fun i hi => ?_⟩
      rw [hg, off _ (fun k hk => List.mem_reverse.1 hk) _ i hi, ← hg]; exact ih.2.2 i hi
  obtain ⟨N, hN⟩ : ∃ N, N = orderOf g := ⟨_, rfl⟩
  have hN0 : 0 < N := hN ▸ orderOf_pos g
  obtain ⟨z, hz⟩ : ∃ z, z = ∑ m ∈ Finset.range N, gr cs (g ^ m) a := ⟨_, rfl⟩
  have hfix : gr cs g z = z := by
    rw [hz, map_sum]
    have h1 : ∑ m ∈ Finset.range N, gr cs g (gr cs (g ^ m) a) = ∑ m ∈ Finset.range N, gr cs (g ^ (m + 1)) a :=
      Finset.sum_congr rfl fun m _ => by rw [pow_succ', gr_mul]
    have h2 := Finset.sum_range_succ (fun m => gr cs (g ^ m) a) N
    have h3 := Finset.sum_range_succ' (fun m => gr cs (g ^ m) a) N
    have h4 : g ^ N = 1 := hN ▸ pow_orderOf_eq_one g
    rw [h2, h4, pow_zero] at h3
    rw [h1]; exact (add_right_cancel h3).symm
  have hsupp : ∀ i, i ∉ c → z i = 0 := fun i hi => by
    rw [hz, Finsupp.finsetSum_apply]; exact Finset.sum_eq_zero fun m _ => (it m).2.2 i hi
  have h0 := fixed_eq_zero cs c hn z hsupp (hg ▸ hfix)
  have hane : a ≠ 0 := F16.Glue.root_ne_zero cs ha.1
  refine hane (Finsupp.ext fun i => ?_)
  have h1 : z i = 0 := by rw [h0]; rfl
  rw [hz, Finsupp.finsetSum_apply] at h1
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ => (it m).2.1.2 i).1 h1 0 (Finset.mem_range.2 hN0)
  rw [pow_zero, gr_one] at h2; exact h2

/-! ### Faces and the uniqueness of the positive representation -/

/-- The faces of the label complex at the word `c`: the finite sets of pairwise compatible labels. -/
def IsFace (cs : CoxeterSystem M W) (c : List B) (f : Finset (B →₀ ℝ)) : Prop :=
  (∀ a ∈ f, IsLab cs c a) ∧ ∀ a ∈ f, ∀ b ∈ f, a ≠ b → Cmp M c a b

theorem IsFace.subset {cs : CoxeterSystem M W} {c : List B} {f g : Finset (B →₀ ℝ)} (h : IsFace cs c f)
    (hg : g ⊆ f) : IsFace cs c g :=
  ⟨fun a ha => h.1 a (hg ha), fun a ha b hb => h.2 a (hg ha) b (hg hb)⟩

theorem lab_rot {cs : CoxeterSystem M W} {s : B} {c : List B} {a : B →₀ ℝ} :
    IsLab cs (s :: c) a ↔ IsLab cs (c ++ [s]) a := lab_mem_congr fun i => (mem_rot i).symm

theorem mv_injOn (cs : CoxeterSystem M W) (s : B) {c : List B} {a b : B →₀ ℝ} (ha : IsLab cs c a)
    (hb : IsLab cs c b) (h : mv cs s a = mv cs s b) : a = b := by
  rw [← mv_mv cs s ha, h, mv_mv cs s hb]

theorem face_move (cs : CoxeterSystem M W) {s : B} {c : List B} (hn : (s :: c).Nodup) {f : Finset (B →₀ ℝ)}
    (hf : IsFace cs (s :: c) f) : IsFace cs (c ++ [s]) (f.image (mv cs s)) := by
  refine ⟨fun a₀ ha₀ => ?_, fun a₀ ha₀ b₀ hb₀ hab => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha₀
    exact lab_rot.1 (mv_lab cs List.mem_cons_self (hf.1 a ha))
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha₀
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hb₀
    have hne : a ≠ b := fun h => hab (h ▸ rfl)
    exact (cmp_move cs hn (hf.1 a ha) (hf.1 b hb) hne).1 (hf.2 a ha b hb hne)

theorem face_unmove (cs : CoxeterSystem M W) {s : B} {c : List B} (hn : (s :: c).Nodup) {f : Finset (B →₀ ℝ)}
    (hf : IsFace cs (c ++ [s]) f) : IsFace cs (s :: c) (f.image (mv cs s)) := by
  have hl : ∀ a ∈ f, IsLab cs (s :: c) (mv cs s a) := fun a ha =>
    mv_lab cs List.mem_cons_self (lab_rot.2 (hf.1 a ha))
  refine ⟨fun a₀ ha₀ => ?_, fun a₀ ha₀ b₀ hb₀ hab => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha₀
    exact hl a ha
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha₀
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hb₀
    have hne : a ≠ b := fun h => hab (h ▸ rfl)
    refine (cmp_move cs hn (hl a ha) (hl b hb) hab).2 ?_
    rw [mv_mv cs s (hf.1 a ha), mv_mv cs s (hf.1 b hb)]
    exact hf.2 a ha b hb hne

theorem image_mv_mv (cs : CoxeterSystem M W) (s : B) {c : List B} {f : Finset (B →₀ ℝ)}
    (hf : ∀ a ∈ f, IsLab cs c a) : (f.image (mv cs s)).image (mv cs s) = f := by
  rw [Finset.image_image]
  calc f.image (mv cs s ∘ mv cs s) = f.image id := Finset.image_congr fun a ha => mv_mv cs s (hf a ha)
    _ = f := Finset.image_id

/-- A label with `a_s = 0` at `s c` is a label at `c`. -/
theorem lab_strip {cs : CoxeterSystem M W} {s : B} {c : List B} {a : B →₀ ℝ} (ha : IsLab cs (s :: c) a)
    (h : a s = 0) : IsLab cs c a := by
  rcases ha with ⟨h1, h2⟩ | ⟨i, hi, rfl⟩
  · refine Or.inl ⟨h1, fun i hi => ?_⟩
    by_cases his : i = s
    · subst his; exact h
    · exact h2 i (by simp [his, hi])
  · rw [nsr_apply] at h
    have his : i ≠ s := fun e => by subst e; simp at h
    exact Or.inr ⟨i, (List.mem_cons.1 hi).resolve_left his, rfl⟩

theorem lab_unstrip {cs : CoxeterSystem M W} {s : B} {c : List B} (hs : s ∉ c) {a : B →₀ ℝ} (ha : IsLab cs c a) :
    IsLab cs (s :: c) a ∧ a s = 0 := by
  refine ⟨?_, lab_supp ha s hs⟩
  rcases ha with ⟨h1, h2⟩ | ⟨i, hi, rfl⟩
  · exact Or.inl ⟨h1, fun i hi => h2 i fun h => hi (List.mem_cons_of_mem _ h)⟩
  · exact Or.inr ⟨i, List.mem_cons_of_mem _ hi, rfl⟩

omit [Fintype B] in
theorem mu_strip {s : B} {c : List B} (hs : s ∉ c) {a : B →₀ ℝ} (h : a s = 0) : mu M (s :: c) a = mu M c a := by
  funext j; unfold mu; rw [eu_cons_of_zero hs h]

theorem cmp_strip {s : B} {c : List B} (hs : s ∉ c) {a b : B →₀ ℝ} (ha : a s = 0) (hb : b s = 0) :
    Cmp M (s :: c) a b ↔ Cmp M c a b := by
  have e1 : eu M (s :: c) a = eu M c a := funext fun j => eu_cons_of_zero hs ha j
  have e2 : eu M (s :: c) b = eu M c b := funext fun j => eu_cons_of_zero hs hb j
  unfold Cmp; rw [e1, e2]

/-- In a face at `s c`: if `-α_s` is a vertex, the `s`-coordinate of every other ray is `0`; the other rays have
`s`-coordinate `≤ 0` in any case. -/
theorem mu_head_zero {cs : CoxeterSystem M W} {s : B} {c : List B} {f : Finset (B →₀ ℝ)}
    (hf : IsFace cs (s :: c) f) (hsf : -simpleRoot s ∈ f) {a : B →₀ ℝ} (ha : a ∈ f) (hne : a ≠ -simpleRoot s) :
    a s = 0 ∧ mu M (s :: c) a s = 0 := by
  have h0 : a s = 0 := (hf.2 _ hsf a ha hne.symm).1 s rfl
  refine ⟨h0, ?_⟩
  unfold mu; rw [h0, eu_head, h0]; simp

omit [Fintype B] in
theorem mu_head_nonpos {cs : CoxeterSystem M W} {s : B} {c : List B} {a : B →₀ ℝ} (ha : IsLab cs (s :: c) a)
    (hne : a ≠ -simpleRoot s) : mu M (s :: c) a s ≤ 0 := by
  rcases ha with ⟨h1, _⟩ | ⟨i, _, rfl⟩
  · rw [mu_head (not_neg_of_pos h1)]; have := h1.2 s; linarith
  · rw [mu_neg]
    have : s ≠ i := fun e => hne (e ▸ rfl)
    rw [ite_eq_right this]

/-- The point `Σ t_a (ray of a)` in coordinates. -/
noncomputable def pt (M : CoxeterMatrix B) (c : List B) (f : Finset (B →₀ ℝ)) (t : (B →₀ ℝ) → ℝ) (j : B) : ℝ :=
  ∑ a ∈ f, t a * mu M c a j

omit [Fintype B] in
theorem pt_congr {c : List B} {f : Finset (B →₀ ℝ)} {t t' : (B →₀ ℝ) → ℝ} (h : ∀ a ∈ f, t a = t' a) (j : B) :
    pt M c f t j = pt M c f t' j := Finset.sum_congr rfl fun a ha => by rw [h a ha]

omit [Fintype B] in
theorem pt_erase {s : B} {c : List B} {f : Finset (B →₀ ℝ)} (hsf : -simpleRoot s ∈ f) (t : (B →₀ ℝ) → ℝ) (j : B) :
    pt M (s :: c) f t j = pt M (s :: c) (f.erase (-simpleRoot s)) t j + t (-simpleRoot s) * (if j = s then 1 else 0) := by
  unfold pt
  rw [← Finset.sum_erase_add _ _ hsf, mu_neg]

theorem pt_head {cs : CoxeterSystem M W} {s : B} {c : List B} {f : Finset (B →₀ ℝ)}
    (hf : IsFace cs (s :: c) f) (hsf : -simpleRoot s ∈ f) (t : (B →₀ ℝ) → ℝ) :
    pt M (s :: c) f t s = t (-simpleRoot s) := by
  rw [pt_erase hsf, ite_eq_left rfl, mul_one]
  have : pt M (s :: c) (f.erase (-simpleRoot s)) t s = 0 := Finset.sum_eq_zero fun a ha => by
    rw [(mu_head_zero hf hsf (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha)).2, mul_zero]
  rw [this, zero_add]

theorem pt_head_nonpos {cs : CoxeterSystem M W} {s : B} {c : List B} {f : Finset (B →₀ ℝ)}
    (hf : IsFace cs (s :: c) f) (hsf : -simpleRoot s ∉ f) {t : (B →₀ ℝ) → ℝ} (ht : ∀ a ∈ f, 0 < t a) :
    pt M (s :: c) f t s ≤ 0 := Finset.sum_nonpos fun a ha =>
  mul_nonpos_of_nonneg_of_nonpos (ht a ha).le (mu_head_nonpos (hf.1 a ha) fun h => hsf (h ▸ ha))

theorem pt_move (cs : CoxeterSystem M W) {s : B} {c : List B} (hn : (s :: c).Nodup) {f : Finset (B →₀ ℝ)}
    (hf : IsFace cs (s :: c) f) (hsf : -simpleRoot s ∉ f) (t : (B →₀ ℝ) → ℝ) {j : B} (hj : j ∈ s :: c) :
    pt M (c ++ [s]) (f.image (mv cs s)) (fun a => t (mv cs s a)) j = sy M s (pt M (s :: c) f t) j := by
  unfold pt sy
  rw [Finset.sum_image fun a ha b hb h => mv_injOn cs s (hf.1 a ha) (hf.1 b hb) h, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  beta_reduce
  rw [mv_mv cs s (hf.1 a ha), mu_move cs hn (hf.1 a ha) (fun h => hsf (h ▸ ha)) hj]
  unfold sy; ring

theorem pt_notMem {cs : CoxeterSystem M W} {c : List B} {f : Finset (B →₀ ℝ)} (hf : IsFace cs c f)
    (t : (B →₀ ℝ) → ℝ) {j : B} (hj : j ∉ c) : pt M c f t j = 0 :=
  Finset.sum_eq_zero fun a ha => by rw [mu_notMem (hf.1 a ha) hj, mul_zero]

/-- **Uniqueness.**  A point is a positive combination of the rays of at most one face. -/
theorem face_unique [Finite W] (cs : CoxeterSystem M W) : ∀ (n : ℕ) (c : List B), c.length = n → c.Nodup →
    ∀ (f g : Finset (B →₀ ℝ)) (t u : (B →₀ ℝ) → ℝ), IsFace cs c f → IsFace cs c g → (∀ a ∈ f, 0 < t a) →
      (∀ a ∈ g, 0 < u a) → (∀ j, pt M c f t j = pt M c g u j) → f = g := by
  intro n
  induction n with
  | zero =>
    intro c hc _ f g t u hf hg _ _ _
    have h0 : c = [] := List.eq_nil_of_length_eq_zero hc
    subst h0
    have key : ∀ f, IsFace cs ([] : List B) f → f = ∅ := fun f hf => Finset.eq_empty_of_forall_notMem fun a ha => by
      rcases hf.1 a ha with ⟨h1, h2⟩ | ⟨i, hi, _⟩
      · exact F16.Glue.root_ne_zero cs h1.1 (Finsupp.ext fun i => h2 i (by simp))
      · simp at hi
    rw [key f hf, key g hg]
  | succ n IH =>
    -- both faces contain `-α_s`
    have both : ∀ (s : B) (c : List B), (s :: c).length = n + 1 → (s :: c).Nodup →
        ∀ (f g : Finset (B →₀ ℝ)) (t u : (B →₀ ℝ) → ℝ), IsFace cs (s :: c) f → IsFace cs (s :: c) g →
          (∀ a ∈ f, 0 < t a) → (∀ a ∈ g, 0 < u a) → (∀ j, pt M (s :: c) f t j = pt M (s :: c) g u j) →
            -simpleRoot s ∈ f → f = g := by
      intro s c hc hn f g t u hf hg ht hu h hsf
      have hs : s ∉ c := (List.nodup_cons.1 hn).1
      have hsg : -simpleRoot s ∈ g := by
        by_contra hsg
        have h1 := pt_head_nonpos hg hsg hu
        rw [← h s, pt_head hf hsf] at h1
        exact absurd (ht _ hsf) (not_lt.2 h1)
      have htu : t (-simpleRoot s) = u (-simpleRoot s) := by
        rw [← pt_head hf hsf t, ← pt_head hg hsg u, h s]
      have st : ∀ f, IsFace cs (s :: c) f → -simpleRoot s ∈ f → IsFace cs c (f.erase (-simpleRoot s)) := by
        intro f hf hsf
        have z : ∀ a ∈ f.erase (-simpleRoot s), a s = 0 := fun a ha =>
          (mu_head_zero hf hsf (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha)).1
        exact ⟨fun a ha => lab_strip (hf.1 a (Finset.mem_of_mem_erase ha)) (z a ha), fun a ha b hb hab =>
          (cmp_strip hs (z a ha) (z b hb)).1
            (hf.2 a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab)⟩
      have ps : ∀ f, IsFace cs (s :: c) f → -simpleRoot s ∈ f → ∀ t j,
          pt M (s :: c) (f.erase (-simpleRoot s)) t j = pt M c (f.erase (-simpleRoot s)) t j := by
        intro f hf hsf t j
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [mu_strip hs (mu_head_zero hf hsf (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha)).1]
      have e : f.erase (-simpleRoot s) = g.erase (-simpleRoot s) := by
        refine IH c (by simpa using hc) (List.nodup_cons.1 hn).2 _ _ t u (st f hf hsf) (st g hg hsg)
          (fun a ha => ht a (Finset.mem_of_mem_erase ha)) (fun a ha => hu a (Finset.mem_of_mem_erase ha)) fun j => ?_
        have h1 := h j
        rw [pt_erase hsf, pt_erase hsg, htu, ps f hf hsf, ps g hg hsg] at h1
        exact add_right_cancel h1
      rw [← Finset.insert_erase hsf, e, Finset.insert_erase hsg]
    -- a face with a vertex
    have main : ∀ (c : List B) (a : B →₀ ℝ), Hits cs c a → c.length = n + 1 → c.Nodup →
        ∀ (f g : Finset (B →₀ ℝ)) (t u : (B →₀ ℝ) → ℝ), IsFace cs c f → IsFace cs c g → (∀ a ∈ f, 0 < t a) →
          (∀ a ∈ g, 0 < u a) → (∀ j, pt M c f t j = pt M c g u j) → a ∈ f → f = g := by
      intro c a hit
      induction hit with
      | now s c => exact both s c
      | @step s c a _ ih =>
        intro hc hn f g t u hf hg ht hu h haf
        by_cases hsf : -simpleRoot s ∈ f
        · exact both s c hc hn f g t u hf hg ht hu h hsf
        by_cases hsg : -simpleRoot s ∈ g
        · exact (both s c hc hn g f u t hg hf hu ht (fun j => (h j).symm) hsg).symm
        have hn' : (c ++ [s]).Nodup := by
          rw [List.nodup_append_comm]; exact hn
        have e := ih (by simpa using hc) hn' (f.image (mv cs s)) (g.image (mv cs s)) (fun a => t (mv cs s a))
          (fun a => u (mv cs s a)) (face_move cs hn hf) (face_move cs hn hg) (fun b₀ hb₀ => by
            obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hb₀
            beta_reduce; rw [mv_mv cs s (hf.1 b hb)]; exact ht b hb) (fun b₀ hb₀ => by
            obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hb₀
            beta_reduce; rw [mv_mv cs s (hg.1 b hb)]; exact hu b hb) (fun j => by
            by_cases hj : j ∈ s :: c
            · rw [pt_move cs hn hf hsf t hj, pt_move cs hn hg hsg u hj]
              unfold sy; rw [h j, h s]
            · have hj' : j ∉ c ++ [s] := fun hh => hj ((mem_rot j).1 hh)
              rw [pt_notMem (face_move cs hn hf) _ hj', pt_notMem (face_move cs hn hg) _ hj'])
          (Finset.mem_image_of_mem _ haf)
        rw [← image_mv_mv cs s hf.1, e, image_mv_mv cs s hg.1]
    intro c hc hn f g t u hf hg ht hu h
    rcases f.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · rcases g.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · rfl
      · exact (main c a (hits_all cs hn (hg.1 a ha)) hc hn g ∅ u t hg hf hu ht (fun j => (h j).symm) ha).symm
    · exact main c a (hits_all cs hn (hf.1 a ha)) hc hn f g t u hf hg ht hu h ha

end L84F

namespace L84F

open F1 F16
open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-! ### Definitions: Coxeter words, sortable elements, Cambrian cones, the `c`-parking complex -/

/-- A Coxeter word: every index occurs exactly once.  Its product is a Coxeter element `c`. -/
def IsCoxWord (c : List B) : Prop := c.Nodup ∧ ∀ i, i ∈ c

/-- The word `c^(K_1) c^(K_2) ⋯ c^(K_p)`, where `c^K` is the subword of `c` on the letters in `K`. -/
noncomputable def blockWord (c : List B) (K : List (Set B)) : List B := K.flatMap fun X => c.filter fun i => i ∈ X

/-- `v` is `c`-sortable (Reading): `v` has a reduced word `c^(K_1) c^(K_2) ⋯ c^(K_p)` with `K_1 ⊇ K_2 ⊇ ⋯ ⊇ K_p`. -/
def IsSortable (cs : CoxeterSystem M W) (c : List B) (v : W) : Prop :=
  ∃ K : List (Set B), K.Pairwise (fun X Y => Y ⊆ X) ∧ cs.wordProd (blockWord c K) = v ∧
    cs.length v = (blockWord c K).length

/-- The roots `C_c^r(v)`, `r` a letter of `c`, of the `c`-Cambrian cone of the `c`-sortable element `v`
(Reading-Speyer), by recursion on the first letter `s` of `c`: if `ℓ(s v) < ℓ(v)`, then
`C_c^r(v) = s C_(s c s)^r(s v)`; otherwise `C_c^s(v) = α_s` and `C_c^r(v) = C_(s c)^r(v)` for `r ≠ s`. -/
noncomputable def camRoot (cs : CoxeterSystem M W) : List B → W → B → (B →₀ ℝ)
  | [], _, _ => 0
  | s :: c, v, r =>
    if cs.length (cs.simple s * v) < cs.length v then
      gr cs (cs.simple s) (camRoot cs (c ++ [s]) (cs.simple s * v) r)
    else if r = s then simpleRoot s else camRoot cs c v r
termination_by c v => (c.length, cs.length v)
decreasing_by
  · simp only [List.length_append, List.length_cons, List.length_nil]; exact Prod.Lex.right _ ‹_›
  · exact Prod.Lex.left _ _ (by simp)

/-- `x` is the fundamental weight `ω_t`: its coordinates are `x_t = 1` and `x_j = 0` for `j ≠ t`. -/
def IsWt (M : CoxeterMatrix B) (t : B) (x : B →₀ ℝ) : Prop := ∀ j, crd M x j = if j = t then 1 else 0

/-- `x` lies in the union of the orbits `W ω_t`. -/
def InOrb (cs : CoxeterSystem M W) (x : B →₀ ℝ) : Prop := ∃ (u : W) (t : B) (y : B →₀ ℝ), IsWt M t y ∧ x = gr cs u y

/-- The rays of the `c`-Cambrian cone `C_c(v) = {x : (C_c^r(v), x) ≥ 0 for every r}`: the points of the union of the
orbits `W ω_t` that are orthogonal to all but one of the roots `C_c^r(v)` and pair positively with that one. -/
def camRays (cs : CoxeterSystem M W) (c : List B) (v : W) : Set (B →₀ ℝ) :=
  {x | InOrb cs x ∧ ∃ r ∈ c, 0 < F16.CoxeterMatrix.geometricForm M (camRoot cs c v r) x ∧
    ∀ r' ∈ c, r' ≠ r → F16.CoxeterMatrix.geometricForm M (camRoot cs c v r') x = 0}

/-- the sets `{(x, z x) : x ∈ G}`, where `G` is a set of rays of one
`c`-Cambrian cone `C_c(v)` (`v` a `c`-sortable element) and `z ∈ W`. -/
def cpfSet (cs : CoxeterSystem M W) (c : List B) : Set (Finset (CPFVtx B)) :=
  {F | ∃ (v z : W) (G : Finset (B →₀ ℝ)), IsSortable cs c v ∧ (∀ x ∈ G, x ∈ camRays cs c v) ∧
    F = G.image fun x => (⟨x, gr cs z x⟩ : CPFVtx B)}

/-! ### Recursion of the sortable elements -/

theorem sgn (cs : CoxeterSystem M W) (s : B) (w : W) :
    cs.length (cs.simple s * w) < cs.length w ↔ gr cs w⁻¹ (simpleRoot s) ∉ positiveRoots cs := by
  have e1 : cs.length (w⁻¹ * cs.simple s) = cs.length (cs.simple s * w) := by
    rw [← cs.length_inv (cs.simple s * w), mul_inv_rev, cs.inv_simple]
  have hroot : gr cs w⁻¹ (simpleRoot s) ∈ roots cs := ⟨w⁻¹, s, rfl⟩
  constructor
  · intro h hp
    have h1 : F8.IsNonpos (gr cs w⁻¹ (simpleRoot s)) := F8.nonpos_of_length_gt cs w⁻¹ s (by
      rw [e1, cs.length_inv]; exact h)
    exact F16.Glue.root_ne_zero cs hroot (Finsupp.ext fun i => le_antisymm (h1 i) (hp.2 i))
  · intro h
    by_contra hlt
    refine h ⟨hroot, F8.nonneg_of_length_lt cs w⁻¹ s ?_⟩
    rw [e1, cs.length_inv]
    exact lt_of_le_of_ne (not_lt.1 hlt) (cs.length_simple_mul_ne w s).symm

theorem blockWord_cons (c : List B) (X : Set B) (K : List (Set B)) :
    blockWord c (X :: K) = c.filter (fun i => i ∈ X) ++ blockWord c K := by
  unfold blockWord; rw [List.flatMap_cons]

theorem blockWord_nil (c : List B) : blockWord c [] = [] := rfl

theorem blockWord_mem {c : List B} {K : List (Set B)} {i : B} (h : i ∈ blockWord c K) : i ∈ c := by
  unfold blockWord at h
  obtain ⟨X, _, h⟩ := List.mem_flatMap.1 h
  exact (List.mem_filter.1 h).1

theorem word_off (cs : CoxeterSystem M W) : ∀ (l : List B) (x : B →₀ ℝ) (i : B), i ∉ l →
    gr cs (cs.wordProd l) x i = x i
  | [], x, i, _ => by rw [cs.wordProd_nil, gr_one]
  | t :: l, x, i, hi => by
    rw [List.mem_cons, not_or] at hi
    rw [cs.wordProd_cons, gr_mul, gr_simple_apply, ite_eq_right hi.1, word_off cs l x i hi.2]

/-- An element with a word that avoids `s` has no left descent `s`. -/
theorem not_desc (cs : CoxeterSystem M W) {s : B} {l : List B} (h : s ∉ l) :
    ¬ cs.length (cs.simple s * cs.wordProd l) < cs.length (cs.wordProd l) := by
  rw [sgn, not_not, ← cs.wordProd_reverse]
  have hroot : gr cs (cs.wordProd l.reverse) (simpleRoot s) ∈ roots cs := ⟨_, s, rfl⟩
  rcases (F8.root_nonneg_or_nonpos cs _ hroot).1 with h1 | h1
  · exact ⟨hroot, h1⟩
  · have := h1 s
    rw [word_off cs _ _ s (by simpa using h), sr_apply, ite_eq_left rfl] at this
    norm_num at this

theorem blockWord_cons_notMem {s : B} {c : List B} : ∀ {K : List (Set B)}, (∀ X ∈ K, s ∉ X) →
    blockWord (s :: c) K = blockWord c K
  | [], _ => rfl
  | X :: K, h => by
    rw [blockWord_cons, blockWord_cons, blockWord_cons_notMem fun Y hY => h Y (List.mem_cons_of_mem _ hY),
      List.filter_cons_of_neg (by simpa using h X List.mem_cons_self)]

theorem sortable_lift (cs : CoxeterSystem M W) {s : B} {c : List B} (hs : s ∉ c) {v : W} (h : IsSortable cs c v) :
    IsSortable cs (s :: c) v ∧ ¬ cs.length (cs.simple s * v) < cs.length v := by
  obtain ⟨K, hK, hv, hl⟩ := h
  refine ⟨⟨K.map fun X => X \ {s}, ?_, ?_⟩, ?_⟩
  · exact List.pairwise_map.2 (hK.imp fun h => Set.sdiff_subset_sdiff_left h)
  · have e : blockWord (s :: c) (K.map fun X => X \ {s}) = blockWord c K := by
      rw [blockWord_cons_notMem (by simp)]
      unfold blockWord
      rw [List.flatMap_map]
      refine List.flatMap_congr fun X _ => List.filter_congr fun i hi => ?_
      have : i ≠ s := ne_of_mem_of_not_mem hi hs
      simp [this]
    rw [e]; exact ⟨hv, hl⟩
  · rw [← hv]; exact not_desc cs fun h => hs (blockWord_mem h)

theorem sortable_drop (cs : CoxeterSystem M W) {s : B} {c : List B} {v : W} (h : IsSortable cs (s :: c) v)
    (hd : ¬ cs.length (cs.simple s * v) < cs.length v) : IsSortable cs c v := by
  obtain ⟨K, hK, hv, hl⟩ := h
  have hK' : ∀ X ∈ K, s ∉ X := by
    cases K with
    | nil => simp
    | cons X K =>
      have hX : s ∉ X := fun hX => by
        refine hd ?_
        rw [blockWord_cons, List.filter_cons_of_pos (by simpa using hX), List.cons_append] at hv hl
        rw [cs.wordProd_cons] at hv
        rw [hl, ← hv, cs.simple_mul_simple_cancel_left]
        exact lt_of_le_of_lt (cs.length_wordProd_le _) (by simp)
      intro Y hY
      rcases List.mem_cons.1 hY with rfl | hY
      · exact hX
      · exact fun h => hX ((List.pairwise_cons.1 hK).1 Y hY h)
  rw [blockWord_cons_notMem hK'] at hv hl
  exact ⟨K, hK, hv, hl⟩

/-- The nested sets for the rotated word, one letter `s` later. -/
noncomputable def shft (s : B) : Set B → List (Set B) → List (Set B)
  | X, [] => [X \ {s}]
  | X, Y :: K => {x | (x ∈ X ∧ x ≠ s) ∨ (x = s ∧ s ∈ Y)} :: shft s Y K

theorem shft_sub (s : B) : ∀ (X : Set B) (K : List (Set B)), (X :: K).Pairwise (fun X Y => Y ⊆ X) →
    ∀ Z ∈ shft s X K, Z ⊆ X
  | X, [], _, Z, hZ => by
    simp only [shft, List.mem_singleton] at hZ; rw [hZ]; exact Set.sdiff_subset
  | X, Y :: K, h, Z, hZ => by
    have hYX : Y ⊆ X := (List.pairwise_cons.1 h).1 Y List.mem_cons_self
    rcases List.mem_cons.1 hZ with rfl | hZ
    · rintro x (hx | ⟨rfl, hx⟩)
      · exact hx.1
      · exact hYX hx
    · exact (shft_sub s Y K (List.pairwise_cons.1 h).2 Z hZ).trans hYX

theorem shft_nested (s : B) : ∀ (X : Set B) (K : List (Set B)), (X :: K).Pairwise (fun X Y => Y ⊆ X) →
    (shft s X K).Pairwise (fun X Y => Y ⊆ X)
  | X, [], _ => List.pairwise_singleton _ _
  | X, Y :: K, h => by
    have hYX : Y ⊆ X := (List.pairwise_cons.1 h).1 Y List.mem_cons_self
    refine List.pairwise_cons.2 ⟨fun Z hZ x hx => ?_, shft_nested s Y K (List.pairwise_cons.1 h).2⟩
    have hxY := shft_sub s Y K (List.pairwise_cons.1 h).2 Z hZ hx
    by_cases hxs : x = s
    · exact Or.inr ⟨hxs, hxs ▸ hxY⟩
    · exact Or.inl ⟨hYX hxY, hxs⟩

theorem shft_word {s : B} {c : List B} (hs : s ∉ c) : ∀ (X : Set B) (K : List (Set B)),
    blockWord (c ++ [s]) (shft s X K) = c.filter (fun i => i ∈ X) ++ blockWord (s :: c) K
  | X, [] => by
    simp only [shft, blockWord_cons, blockWord_nil, List.append_nil, List.filter_append]
    rw [List.filter_cons_of_neg (by simp), List.filter_nil, List.append_nil]
    exact List.filter_congr fun i hi => by simp [ne_of_mem_of_not_mem hi hs]
  | X, Y :: K => by
    simp only [shft, blockWord_cons, List.filter_append]
    rw [shft_word hs Y K, List.append_assoc]
    congr 1
    · exact List.filter_congr fun i hi => by simp [ne_of_mem_of_not_mem hi hs]
    · by_cases h : s ∈ Y
      · rw [List.filter_cons_of_pos (by simpa using h), List.filter_cons_of_pos (by simpa using h)]; rfl
      · rw [List.filter_cons_of_neg (by simpa using h), List.filter_cons_of_neg (by simpa using h)]; rfl

theorem sortable_down (cs : CoxeterSystem M W) {s : B} {c : List B} (hs : s ∉ c) {v : W}
    (h : IsSortable cs (s :: c) v) (hd : cs.length (cs.simple s * v) < cs.length v) :
    IsSortable cs (c ++ [s]) (cs.simple s * v) := by
  obtain ⟨K, hK, hv, hl⟩ := h
  cases K with
  | nil =>
    rw [blockWord_nil, List.length_nil] at hl; omega
  | cons X K =>
    have hX : s ∈ X := by
      by_contra hX
      have hK' : ∀ Y ∈ X :: K, s ∉ Y := fun Y hY => by
        rcases List.mem_cons.1 hY with rfl | hY
        · exact hX
        · exact fun h => hX ((List.pairwise_cons.1 hK).1 Y hY h)
      rw [blockWord_cons_notMem hK'] at hv
      rw [← hv] at hd
      exact not_desc cs (fun h => hs (blockWord_mem h)) hd
    rw [blockWord_cons, List.filter_cons_of_pos (by simpa using hX), List.cons_append, cs.wordProd_cons] at hv
    rw [blockWord_cons, List.filter_cons_of_pos (by simpa using hX), List.cons_append, List.length_cons] at hl
    have hv' : cs.simple s * v = cs.wordProd (c.filter (fun i => i ∈ X) ++ blockWord (s :: c) K) := by
      rw [← hv, cs.simple_mul_simple_cancel_left]
    refine ⟨shft s X K, shft_nested s X K hK, ?_, ?_⟩
    · rw [shft_word hs, hv']
    · rw [shft_word hs]
      have h1 := cs.length_wordProd_le (c.filter (fun i => i ∈ X) ++ blockWord (s :: c) K)
      rw [← hv'] at h1
      rcases cs.length_simple_mul v s with h2 | h2 <;> omega

/-- The nested sets for the word `s c`, one letter `s` earlier. -/
noncomputable def ushft (s : B) : Prop → List (Set B) → List (Set B)
  | p, [] => [{x | x = s ∧ p}]
  | p, Y :: K => {x | (x ∈ Y ∧ x ≠ s) ∨ (x = s ∧ p)} :: ushft s (s ∈ Y) K

theorem ushft_sub (s : B) : ∀ (p : Prop) (K : List (Set B)) (X : Set B), (∀ Y ∈ K, Y ⊆ X) → (p → s ∈ X) →
    ∀ Z ∈ ushft s p K, Z ⊆ X
  | p, [], X, _, hp, Z, hZ => by
    simp only [ushft, List.mem_singleton] at hZ; rw [hZ]; rintro x ⟨rfl, h⟩; exact hp h
  | p, Y :: K, X, h, hp, Z, hZ => by
    rcases List.mem_cons.1 hZ with rfl | hZ
    · rintro x (hx | ⟨rfl, hx⟩)
      · exact h Y List.mem_cons_self hx.1
      · exact hp hx
    · exact ushft_sub s _ K X (fun Y' hY' => h Y' (List.mem_cons_of_mem _ hY')) (fun h' => h Y List.mem_cons_self h') Z hZ

theorem ushft_nested (s : B) : ∀ (p : Prop) (K : List (Set B)), K.Pairwise (fun X Y => Y ⊆ X) →
    (∀ Y ∈ K, s ∈ Y → p) → (ushft s p K).Pairwise (fun X Y => Y ⊆ X)
  | p, [], _, _ => List.pairwise_singleton _ _
  | p, Y :: K, h, hp => by
    have h1 := List.pairwise_cons.1 h
    refine List.pairwise_cons.2 ⟨fun Z hZ x hx => ?_, ushft_nested s _ K h1.2 fun Y' hY' h' => h1.1 Y' hY' h'⟩
    have hxY := ushft_sub s _ K Y h1.1 id Z hZ hx
    by_cases hxs : x = s
    · exact Or.inr ⟨hxs, hp Y List.mem_cons_self (hxs ▸ hxY)⟩
    · exact Or.inl ⟨hxY, hxs⟩

theorem ushft_word {s : B} {c : List B} (hs : s ∉ c) : ∀ (p : Prop) (K : List (Set B)),
    blockWord (s :: c) (ushft s p K) = (if p then [s] else []) ++ blockWord (c ++ [s]) K
  | p, [] => by
    simp only [ushft, blockWord_cons, blockWord_nil, List.append_nil]
    have e : c.filter (fun i => @decide (i ∈ {x | x = s ∧ p}) (Classical.propDecidable _)) = [] := List.filter_eq_nil_iff.2 fun i hi => by
      simp [ne_of_mem_of_not_mem hi hs]
    by_cases hp : p
    · rw [List.filter_cons_of_pos (by simpa using hp), e, ite_eq_left hp]
    · rw [List.filter_cons_of_neg (by simpa using hp), e, ite_eq_right hp]
  | p, Y :: K => by
    simp only [ushft, blockWord_cons]
    rw [ushft_word hs _ K, List.filter_append]
    have e : c.filter (fun i => @decide (i ∈ {x | (x ∈ Y ∧ x ≠ s) ∨ (x = s ∧ p)}) (Classical.propDecidable _)) = c.filter fun i => decide (i ∈ Y) :=
      List.filter_congr fun i hi => by simp [ne_of_mem_of_not_mem hi hs]
    have e2 : ([s].filter fun i => decide (i ∈ Y)) = if s ∈ Y then [s] else [] := by
      by_cases h : s ∈ Y
      · rw [List.filter_cons_of_pos (by simpa using h), ite_eq_left h, List.filter_nil]
      · rw [List.filter_cons_of_neg (by simpa using h), ite_eq_right h, List.filter_nil]
    by_cases hp : p
    · rw [List.filter_cons_of_pos (by simpa using hp), e, ite_eq_left hp, e2]; simp
    · rw [List.filter_cons_of_neg (by simpa using hp), e, ite_eq_right hp, e2]; simp

theorem sortable_up (cs : CoxeterSystem M W) {s : B} {c : List B} (hs : s ∉ c) {v : W}
    (h : IsSortable cs (c ++ [s]) v) (hd : ¬ cs.length (cs.simple s * v) < cs.length v) :
    IsSortable cs (s :: c) (cs.simple s * v) := by
  obtain ⟨K, hK, hv, hl⟩ := h
  have e := ushft_word hs True K
  rw [ite_eq_left trivial, List.singleton_append] at e
  refine ⟨ushft s True K, ushft_nested s True K hK (fun _ _ _ => trivial), ?_, ?_⟩
  · rw [e, cs.wordProd_cons, hv]
  · rw [e, List.length_cons, ← hl]
    rcases cs.length_simple_mul v s with h2 | h2 <;> omega

theorem sortable_one (cs : CoxeterSystem M W) (c : List B) : IsSortable cs c 1 :=
  ⟨[], List.Pairwise.nil, by rw [blockWord_nil, cs.wordProd_nil], by rw [blockWord_nil, cs.length_one, List.length_nil]⟩

theorem camRoot_desc (cs : CoxeterSystem M W) {s : B} {c : List B} {v : W} (r : B)
    (h : cs.length (cs.simple s * v) < cs.length v) :
    camRoot cs (s :: c) v r = gr cs (cs.simple s) (camRoot cs (c ++ [s]) (cs.simple s * v) r) := by
  rw [camRoot, ite_eq_left h]

theorem camRoot_asc (cs : CoxeterSystem M W) {s : B} {c : List B} {v : W} (r : B)
    (h : ¬ cs.length (cs.simple s * v) < cs.length v) :
    camRoot cs (s :: c) v r = if r = s then simpleRoot s else camRoot cs c v r := by
  rw [camRoot, ite_eq_right h]

/-- **The chamber of `w` lies in a Cambrian cone.**  For every `w` there is a `c`-sortable `v` such that `w⁻¹` carries
every root `C_c^r(v)` to a positive root. -/
theorem exists_sortable (cs : CoxeterSystem M W) : ∀ (n : ℕ) (c : List B), c.length = n → c.Nodup → ∀ (m : ℕ) (w : W),
    cs.length w = m → ∃ v, IsSortable cs c v ∧
      (∀ γ ∈ positiveRoots cs, gr cs v⁻¹ γ ∉ positiveRoots cs → gr cs w⁻¹ γ ∉ positiveRoots cs) ∧
        ∀ r ∈ c, gr cs w⁻¹ (camRoot cs c v r) ∈ positiveRoots cs := by
  intro n
  induction n with
  | zero =>
    intro c hc _ m w _
    have h0 : c = [] := List.eq_nil_of_length_eq_zero hc
    subst h0
    refine ⟨1, sortable_one cs _, fun γ hγ h => ?_, by simp⟩
    rw [inv_one, gr_one] at h; exact absurd hγ h
  | succ n IH =>
    intro c hc hn m
    induction m using Nat.strong_induction_on generalizing c with
    | _ m IHm =>
      intro w hw
      cases c with
      | nil => simp at hc
      | cons s c =>
        have hs : s ∉ c := (List.nodup_cons.1 hn).1
        by_cases hd : cs.length (cs.simple s * w) < cs.length w
        · obtain ⟨v, h1, h2, h3⟩ := IHm _ (hw ▸ hd) (c ++ [s]) (by simpa using hc)
            (by rw [List.nodup_append_comm]; exact hn) (cs.simple s * w) rfl
          have hinv : ∀ x, gr cs (cs.simple s * w)⁻¹ (gr cs (cs.simple s) x) = gr cs w⁻¹ x := fun x => by
            rw [mul_inv_rev, gr_mul, cs.inv_simple, gr_ss]
          have hv : ¬ cs.length (cs.simple s * v) < cs.length v := by
            rw [sgn, not_not]
            by_contra hh
            have h4 := h2 _ (sr_pos cs s) hh
            rw [← sgn, cs.simple_mul_simple_cancel_left] at h4
            omega
          refine ⟨cs.simple s * v, sortable_up cs hs h1 hv, fun γ hγ h => ?_, fun r hr => ?_⟩
          · by_cases hγs : γ = simpleRoot s
            · subst hγs; exact (sgn cs s w).1 hd
            · have h5 := h2 _ (gr_pos cs s hγ hγs) (by
                rw [mul_inv_rev, gr_mul, cs.inv_simple] at h; exact h)
              rwa [hinv] at h5
          · have hd' : cs.length (cs.simple s * (cs.simple s * v)) < cs.length (cs.simple s * v) := by
              rw [cs.simple_mul_simple_cancel_left]
              exact lt_of_le_of_ne (not_lt.1 hv) (cs.length_simple_mul_ne v s).symm
            rw [camRoot_desc cs r hd', cs.simple_mul_simple_cancel_left]
            have h6 := h3 r ((mem_rot r).2 hr)
            rw [← hinv, gr_ss]; exact h6
        · obtain ⟨v, h1, h2, h3⟩ := IH c (by simpa using hc) (List.nodup_cons.1 hn).2 _ w rfl
          obtain ⟨h4, h5⟩ := sortable_lift cs hs h1
          refine ⟨v, h4, h2, fun r hr => ?_⟩
          rw [camRoot_asc cs r h5]
          split_ifs with hrs
          · by_contra hh; exact hd ((sgn cs s w).2 hh)
          · exact h3 r ((List.mem_cons.1 hr).resolve_left hrs)

end L84F

namespace L84F

open F1 F16
open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B]

/-! ### The rays of a Cambrian cone are the rays of a face of the label complex -/

/-- `lb` gives, for the letters `r` of `c`, the label whose ray is dual to the root `C_c^r(v)`. -/
structure Dual (cs : CoxeterSystem M W) (c : List B) (v : W) (lb : B → (B →₀ ℝ)) : Prop where
  face : IsFace cs c (c.toFinset.image lb)
  orth : ∀ r ∈ c, ∀ r' ∈ c, pr (camRoot cs c v r) (mu M c (lb r')) = if r = r' then 1 else 0
  expan : ∀ b : B →₀ ℝ, (∀ i, i ∉ c → b i = 0) → b = ∑ r ∈ c.toFinset, pr b (mu M c (lb r)) • camRoot cs c v r
  pos : ∀ r ∈ c, gr cs v⁻¹ (camRoot cs c v r) ∈ positiveRoots cs
  supp : ∀ r ∈ c, ∀ i, i ∉ c → camRoot cs c v r i = 0

theorem not_both_pos (cs : CoxeterSystem M W) {x : B →₀ ℝ} (h : x ∈ positiveRoots cs) (h' : -x ∈ positiveRoots cs) :
    False :=
  F16.Glue.root_ne_zero cs h.1 (Finsupp.ext fun i => le_antisymm (by
    have := h'.2 i; rw [Finsupp.neg_apply] at this; simpa using this) (h.2 i))

theorem exists_dual (cs : CoxeterSystem M W) : ∀ (n : ℕ) (c : List B), c.length = n → c.Nodup → ∀ (m : ℕ) (v : W),
    cs.length v = m → IsSortable cs c v → ∃ lb, Dual cs c v lb := by
  intro n
  induction n with
  | zero =>
    intro c hc _ m v _ _
    have h0 : c = [] := List.eq_nil_of_length_eq_zero hc
    subst h0
    exact ⟨fun _ => 0, ⟨⟨by simp, by simp⟩, by simp, fun b hb => Finsupp.ext fun i => by simp [hb i (by simp)],
      by simp, by simp⟩⟩
  | succ n IH =>
    intro c hc hn m
    induction m using Nat.strong_induction_on generalizing c with
    | _ m IHm =>
      intro v hv hsort
      cases c with
      | nil => simp at hc
      | cons s c =>
        have hs : s ∉ c := (List.nodup_cons.1 hn).1
        have hn' : (c ++ [s]).Nodup := by rw [List.nodup_append_comm]; exact hn
        by_cases hd : cs.length (cs.simple s * v) < cs.length v
        · obtain ⟨lb, hD⟩ := IHm _ (hv ▸ hd) (c ++ [s]) (by simpa using hc) hn' (cs.simple s * v) rfl
            (sortable_down cs hs hsort hd)
          have hmem : ∀ r, r ∈ s :: c → r ∈ c ++ [s] := fun r hr => (mem_rot r).2 hr
          have hset : (c ++ [s]).toFinset = (s :: c).toFinset := by ext r; simp [or_comm]
          have hlab : ∀ r ∈ s :: c, IsLab cs (c ++ [s]) (lb r) := fun r hr =>
            hD.face.1 _ (Finset.mem_image_of_mem _ (List.mem_toFinset.2 (hmem r hr)))
          have hlab' : ∀ r ∈ s :: c, IsLab cs (s :: c) (mv cs s (lb r)) := fun r hr =>
            mv_lab cs List.mem_cons_self (lab_rot.2 (hlab r hr))
          have hF := face_unmove cs hn hD.face
          -- `α_s` is not one of the labels
          have hno : ∀ r₀ ∈ s :: c, lb r₀ ≠ simpleRoot s := by
            intro r₀ hr₀ h0
            have hz : ∀ r ∈ s :: c, r ≠ r₀ → mu M (c ++ [s]) (lb r) s = 0 := by
              intro r hr hne
              have hne' : lb r ≠ lb r₀ := fun h => by
                have h1 := hD.orth r (hmem r hr) r (hmem r hr)
                have h2 := hD.orth r (hmem r hr) r₀ (hmem r₀ hr₀)
                rw [ite_eq_left rfl, h] at h1
                rw [ite_eq_right hne, h1] at h2; norm_num at h2
              have hne2 : mv cs s (lb r) ≠ -simpleRoot s := fun h => by
                rw [← mv_self cs s, ← h0] at h
                exact hne' (mv_injOn cs s (hlab r hr) (hlab r₀ hr₀) h)
              have hin : ∀ r ∈ s :: c, mv cs s (lb r) ∈ ((c ++ [s]).toFinset.image lb).image (mv cs s) := fun r hr =>
                Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (List.mem_toFinset.2 (hmem r hr)))
              have h3 := mu_head_zero hF (by
                have := hin r₀ hr₀; rwa [h0, mv_self] at this) (hin r hr) hne2
              have h4 := mu_move cs hn (hlab' r hr) hne2 (j := s) List.mem_cons_self
              rw [mv_mv cs s (hlab r hr)] at h4
              rw [h4]; unfold sy; rw [h3.2]; ring
            have h1 := hD.expan (simpleRoot s) (fun i hi => by
              rw [sr_apply, ite_eq_right (ne_of_mem_of_not_mem (hmem s List.mem_cons_self) hi).symm])
            rw [Finset.sum_eq_single r₀] at h1
            · rw [pr_simple, h0, mu_last hs, ite_eq_left rfl, neg_one_smul] at h1
              have h2 := hD.pos r₀ (hmem r₀ hr₀)
              have h3 : gr cs (cs.simple s * v)⁻¹ (simpleRoot s) ∈ positiveRoots cs := by
                by_contra hh
                rw [← sgn, cs.simple_mul_simple_cancel_left] at hh; omega
              rw [h1, map_neg] at h3
              exact not_both_pos cs h2 h3
            · intro r hr hne
              rw [pr_simple, hz r ((mem_rot r).1 (List.mem_toFinset.1 hr)) hne, zero_smul]
            · intro h; exact absurd (List.mem_toFinset.2 (hmem r₀ hr₀)) h
          have hmu : ∀ r ∈ s :: c, ∀ j ∈ s :: c,
              mu M (c ++ [s]) (lb r) j = sy M s (mu M (s :: c) (mv cs s (lb r))) j := fun r hr j hj => by
            have := mu_move cs hn (hlab' r hr) (fun h => hno r hr (by
              rw [← mv_mv cs s (hlab r hr), h, mv_neg_self])) hj
            rwa [mv_mv cs s (hlab r hr)] at this
          have hpr : ∀ r ∈ s :: c, ∀ b : B →₀ ℝ, (∀ i, i ∉ s :: c → b i = 0) →
              pr b (mu M (c ++ [s]) (lb r)) = pr (gr cs (cs.simple s) b) (mu M (s :: c) (mv cs s (lb r))) := by
            intro r hr b hb
            rw [← pr_sy cs s (gr cs (cs.simple s) b), gr_ss]
            exact pr_congr fun i hi => hmu r hr i (by by_contra h; exact hi (hb i h))
          have hsupp : ∀ b : B →₀ ℝ, (∀ i, i ∉ s :: c → b i = 0) →
              ∀ i, i ∉ s :: c → gr cs (cs.simple s) b i = 0 := fun b hb i hi => by
            rw [gr_simple_apply, ite_eq_right (ne_head hi), hb i hi]
          have hrot : ∀ b : B →₀ ℝ, (∀ i, i ∉ c ++ [s] → b i = 0) → ∀ i, i ∉ s :: c → b i = 0 := fun b hb i hi =>
            hb i fun h => hi ((mem_rot i).1 h)
          have hrot' : ∀ b : B →₀ ℝ, (∀ i, i ∉ s :: c → b i = 0) → ∀ i, i ∉ c ++ [s] → b i = 0 := fun b hb i hi =>
            hb i fun h => hi ((mem_rot i).2 h)
          refine ⟨fun r => mv cs s (lb r), ⟨?_, ?_, ?_, ?_, ?_⟩⟩
          · rw [Finset.image_image, hset] at hF; exact hF
          · intro r hr r' hr'
            rw [camRoot_desc cs r hd, ← hpr r' hr' _ (hrot _ (hD.supp r (hmem r hr)))]
            exact hD.orth r (hmem r hr) r' (hmem r' hr')
          · intro b hb
            have h1 := congrArg (gr cs (cs.simple s)) (hD.expan (gr cs (cs.simple s) b) (hrot' _ (hsupp b hb)))
            rw [gr_ss, map_sum, hset] at h1
            rw [h1]
            refine Finset.sum_congr rfl fun r hr => ?_
            have hr' := List.mem_toFinset.1 hr
            rw [map_smul, camRoot_desc cs r hd, hpr r hr' _ (hsupp b hb), gr_ss, ← h1]
          · intro r hr
            have := hD.pos r (hmem r hr)
            rw [mul_inv_rev, gr_mul, cs.inv_simple] at this
            rw [camRoot_desc cs r hd]; exact this
          · intro r hr
            rw [camRoot_desc cs r hd]
            exact hsupp _ (hrot _ (hD.supp r (hmem r hr)))
        · obtain ⟨lb, hD⟩ := IH c (by simpa using hc) (List.nodup_cons.1 hn).2 _ v rfl (sortable_drop cs hsort hd)
          have hlab : ∀ r ∈ c, IsLab cs c (lb r) := fun r hr =>
            hD.face.1 _ (Finset.mem_image_of_mem _ (List.mem_toFinset.2 hr))
          obtain ⟨lb', hlb'⟩ : ∃ lb' : B → (B →₀ ℝ), lb' = fun r => if r = s then -simpleRoot s else lb r := ⟨_, rfl⟩
          have e0 : lb' s = -simpleRoot s := by rw [hlb']; simp
          have e1 : ∀ r ∈ c, lb' r = lb r := fun r hr => by
            rw [hlb']; simp [ne_of_mem_of_not_mem hr hs]
          have m0 : mu M (s :: c) (lb' s) = fun j => if j = s then 1 else 0 := by
            rw [e0]; exact funext fun j => mu_neg _ _ _
          have m1 : ∀ r ∈ c, mu M (s :: c) (lb' r) = mu M c (lb r) := fun r hr => by
            rw [e1 r hr, mu_strip hs (lab_supp (hlab r hr) s hs)]
          have k0 : camRoot cs (s :: c) v s = simpleRoot s := by rw [camRoot_asc cs s hd, ite_eq_left rfl]
          have k1 : ∀ r ∈ c, camRoot cs (s :: c) v r = camRoot cs c v r := fun r hr => by
            rw [camRoot_asc cs r hd, ite_eq_right (ne_of_mem_of_not_mem hr hs)]
          have pd : ∀ b : B →₀ ℝ, pr b (fun j => if j = s then 1 else 0) = b s := fun b => by
            unfold pr; simp
          refine ⟨lb', ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
          · intro a ha
            obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 ha
            rcases List.mem_cons.1 (List.mem_toFinset.1 hr) with rfl | hr
            · rw [e0]; exact Or.inr ⟨r, List.mem_cons_self, rfl⟩
            · rw [e1 r hr]; exact (lab_unstrip hs (hlab r hr)).1
          · have q : ∀ r ∈ c, Cmp M (s :: c) (-simpleRoot s) (lb r) := fun r hr => by
              have hz := lab_supp (hlab r hr) s hs
              refine ⟨fun i hi => by rw [← nsr_inj hi]; exact hz, fun i hi => ?_, fun h => absurd ⟨s, rfl⟩ h⟩
              rw [nsr_apply, ite_eq_right]
              rintro rfl
              rw [hi, nsr_apply, ite_eq_left rfl] at hz; norm_num at hz
            intro a ha b hb hab
            obtain ⟨r, hr₀, rfl⟩ := Finset.mem_image.1 ha
            obtain ⟨r', hr₀', rfl⟩ := Finset.mem_image.1 hb
            rcases List.mem_cons.1 (List.mem_toFinset.1 hr₀) with h | hr
            · rcases List.mem_cons.1 (List.mem_toFinset.1 hr₀') with h' | hr'
              · exact absurd (by rw [h, h']) hab
              · rw [h, e0, e1 r' hr']; exact q r' hr'
            · rcases List.mem_cons.1 (List.mem_toFinset.1 hr₀') with h' | hr'
              · rw [h', e0, e1 r hr]; exact (q r hr).symm
              · rw [e1 r hr, e1 r' hr'] at hab ⊢
                rw [cmp_strip hs (lab_supp (hlab r hr) s hs) (lab_supp (hlab r' hr') s hs)]
                exact hD.face.2 _ (Finset.mem_image_of_mem _ (List.mem_toFinset.2 hr)) _
                  (Finset.mem_image_of_mem _ (List.mem_toFinset.2 hr')) hab
          · intro r hr₀ r' hr₀'
            rcases List.mem_cons.1 hr₀ with h | hr
            · rcases List.mem_cons.1 hr₀' with h' | hr'
              · rw [h, h', k0, pr_simple, m0]
              · rw [h, k0, pr_simple, m1 r' hr', mu_notMem (hlab r' hr') hs,
                  ite_eq_right (ne_of_mem_of_not_mem hr' hs).symm]
            · rcases List.mem_cons.1 hr₀' with h' | hr'
              · rw [h', k1 r hr, m0, pd, hD.supp r hr _ hs, ite_eq_right (ne_of_mem_of_not_mem hr hs)]
              · rw [k1 r hr, m1 r' hr']; exact hD.orth r hr r' hr'
          · intro b hb
            obtain ⟨b', hb'⟩ : ∃ b', b' = b - b s • simpleRoot s := ⟨_, rfl⟩
            have h1 : ∀ i, b' i = if i = s then 0 else b i := fun i => by
              rw [hb', Finsupp.sub_apply, Finsupp.smul_apply, sr_apply, smul_eq_mul]
              split_ifs with h
              · subst h; ring
              · ring
            have h2 := hD.expan b' fun i hi => by
              rw [h1]; split_ifs with h
              · rfl
              · exact hb i (by simp [h, hi])
            rw [List.toFinset_cons, Finset.sum_insert (by simpa using hs), k0, m0, pd]
            have h3 : ∑ r ∈ c.toFinset, pr b (mu M (s :: c) (lb' r)) • camRoot cs (s :: c) v r = b' := by
              conv_rhs => rw [h2]
              refine Finset.sum_congr rfl fun r hr => ?_
              have hr := List.mem_toFinset.1 hr
              rw [k1 r hr, m1 r hr]
              congr 1
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [h1]; split_ifs with h
              · subst h; rw [mu_notMem (hlab r hr) hs, mul_zero, zero_mul]
              · rfl
            rw [h3, hb']; abel
          · intro r hr
            rcases List.mem_cons.1 hr with rfl | hr
            · rw [k0]; by_contra hh; exact hd ((sgn cs _ v).2 hh)
            · rw [k1 r hr]; exact hD.pos r hr
          · intro r hr i hi
            rcases List.mem_cons.1 hr with rfl | hr
            · rw [k0, sr_apply, ite_eq_right (ne_head hi)]
            · rw [k1 r hr]; exact hD.supp r hr i fun h => hi (List.mem_cons_of_mem _ h)

/-! ### Rays as vectors -/

variable [Finite W]

theorem crd_injective (cs : CoxeterSystem M W) {x y : B →₀ ℝ} (h : ∀ j, crd M x j = crd M y j) : x = y :=
  F59.BaseApi.eq_of_form_simpleRoot cs fun j => by have := h j; unfold crd at this; linarith

theorem exists_wt (cs : CoxeterSystem M W) : ∃ ω : B → (B →₀ ℝ), ∀ t, IsWt M t (ω t) := by
  obtain ⟨ω, hω⟩ := F59.BaseApi.exists_isFundWt cs
  refine ⟨fun t => (1 / 2 : ℝ) • ω t, fun t j => ?_⟩
  rw [crd_smul]; unfold crd; rw [hω t j]; split_ifs <;> norm_num

theorem exists_vec (cs : CoxeterSystem M W) (y : B → ℝ) : ∃ x : B →₀ ℝ, ∀ j, crd M x j = y j := by
  obtain ⟨ω, hω⟩ := exists_wt cs
  refine ⟨∑ i, y i • ω i, fun j => ?_⟩
  have : crd M (∑ i, y i • ω i) j = ∑ i, y i * crd M (ω i) j := by
    unfold crd; rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; ring
  rw [this]; simp only [hω _ j, mul_ite, mul_one, mul_zero]; simp

/-- The ray (a vector) of the label `a` at the word `c`. -/
noncomputable def ray (cs : CoxeterSystem M W) (c : List B) (a : B →₀ ℝ) : B →₀ ℝ :=
  Classical.choose (exists_vec cs (mu M c a))

theorem crd_ray (cs : CoxeterSystem M W) (c : List B) (a : B →₀ ℝ) (j : B) : crd M (ray cs c a) j = mu M c a j :=
  Classical.choose_spec (exists_vec cs (mu M c a)) j

theorem ray_neg (cs : CoxeterSystem M W) (c : List B) (i : B) : IsWt M i (ray cs c (-simpleRoot i)) := fun j => by
  rw [crd_ray, mu_neg]

theorem isWt_unique (cs : CoxeterSystem M W) {t : B} {x y : B →₀ ℝ} (hx : IsWt M t x) (hy : IsWt M t y) : x = y :=
  crd_injective cs fun j => by rw [hx j, hy j]

/-- The ray of a moved label, for a Coxeter word: `r(s a) = s r(a)` for `a ≠ -α_s`. -/
theorem ray_move (cs : CoxeterSystem M W) {s : B} {c : List B} (hc : IsCoxWord (s :: c)) {a : B →₀ ℝ}
    (ha : IsLab cs (s :: c) a) (hne : a ≠ -simpleRoot s) :
    ray cs (c ++ [s]) (mv cs s a) = gr cs (cs.simple s) (ray cs (s :: c) a) :=
  crd_injective cs fun j => by
    rw [crd_ray, mu_move cs hc.1 ha hne (hc.2 j), crd_simple, crd_ray, crd_ray]; rfl

theorem ray_last (cs : CoxeterSystem M W) {s : B} {c : List B} (hc : IsCoxWord (s :: c)) :
    ray cs (c ++ [s]) (simpleRoot s) = -ray cs (s :: c) (-simpleRoot s) :=
  crd_injective cs fun j => by
    rw [crd_ray, mu_last (List.nodup_cons.1 hc.1).1, crd_neg, crd_ray, mu_neg]; split_ifs <;> simp

omit [Fintype B] [Finite W] in
theorem cox_rot {s : B} {c : List B} (hc : IsCoxWord (s :: c)) : IsCoxWord (c ++ [s]) :=
  ⟨by rw [List.nodup_append_comm]; exact hc.1, fun i => (mem_rot i).2 (hc.2 i)⟩

theorem ray_orb (cs : CoxeterSystem M W) {c : List B} {a : B →₀ ℝ} (h : Hits cs c a) : IsCoxWord c → IsLab cs c a →
    InOrb cs (ray cs c a) := by
  induction h with
  | now s c => intro _ _; exact ⟨1, s, _, ray_neg cs _ s, by rw [gr_one]⟩
  | @step s c a _ ih =>
    intro hc ha
    by_cases hne : a = -simpleRoot s
    · subst hne; exact ⟨1, s, _, ray_neg cs _ s, by rw [gr_one]⟩
    · obtain ⟨u, t, y, hy, e⟩ := ih (cox_rot hc) (lab_rot.1 (mv_lab cs List.mem_cons_self ha))
      refine ⟨cs.simple s * u, t, y, hy, ?_⟩
      rw [gr_mul, ← e, ray_move cs hc ha hne, gr_ss]

/-- two positively proportional points of the orbits `W ω_t` are equal. -/
theorem orb_unique (cs : CoxeterSystem M W) {x y : B →₀ ℝ} (hx : InOrb cs x) (hy : InOrb cs y) {l : ℝ} (hl : 0 < l)
    (h : x = l • y) : x = y := by
  obtain ⟨u, t, x', hx', rfl⟩ := hx
  obtain ⟨u', t', y', hy', rfl⟩ := hy
  obtain ⟨ω, hω⟩ := F59.BaseApi.exists_isFundWt cs
  have hw : ∀ t, IsWt M t ((1 / 2 : ℝ) • ω t) := fun t j => by
    rw [crd_smul]; unfold crd; rw [hω t j]; split_ifs <;> norm_num
  obtain rfl := isWt_unique cs hx' (hw t)
  obtain rfl := isWt_unique cs hy' (hw t')
  have h1 : gr cs (u'⁻¹ * u) ((1 / 2 : ℝ) • ω t) = (l * (1 / 2)) • ω t' := by
    rw [gr_mul, h, map_smul, gr_inv_gr, smul_smul]
  have h2 := (F59.BaseApi.fundWt_type_unique cs hω (by norm_num) (by positivity) h1).2
  have h3 : l = 1 := by linarith
  rw [h, h3, one_smul]

/-! ### The Cambrian complex is the label complex -/

/-- The faces `{(r(a), z r(a)) : a ∈ f}` for the faces `f` of the label complex at `c` and `z ∈ W`. -/
def kSet (cs : CoxeterSystem M W) (c : List B) : Set (Finset (CPFVtx B)) :=
  {F | ∃ (f : Finset (B →₀ ℝ)) (z : W), IsFace cs c f ∧
    F = f.image fun a => (⟨ray cs c a, gr cs z (ray cs c a)⟩ : CPFVtx B)}

theorem form_ray (cs : CoxeterSystem M W) (c : List B) (b a : B →₀ ℝ) :
    2 * F16.CoxeterMatrix.geometricForm M b (ray cs c a) = pr b (mu M c a) := by
  rw [← pr_crd]; exact congrArg _ (funext fun j => crd_ray cs c a j)

theorem cpfSet_eq (cs : CoxeterSystem M W) {c : List B} (hc : IsCoxWord c) : cpfSet cs c = kSet cs c := by
  have hall : c.toFinset = Finset.univ := Finset.eq_univ_of_forall fun i => List.mem_toFinset.2 (hc.2 i)
  ext F
  constructor
  · rintro ⟨v, z, G, hv, hG, rfl⟩
    obtain ⟨lb, hD⟩ := exists_dual cs _ c rfl hc.1 _ v rfl hv
    have key : ∀ x ∈ G, ∃ r ∈ c, ray cs c (lb r) = x := by
      intro x hx
      obtain ⟨horb, r, hr, h1, h2⟩ := hG x hx
      refine ⟨r, hr, ?_⟩
      have hlab := hD.face.1 _ (Finset.mem_image_of_mem lb (List.mem_toFinset.2 hr))
      have h3 : x = (2 * F16.CoxeterMatrix.geometricForm M (camRoot cs c v r) x) • ray cs c (lb r) := by
        refine crd_injective cs fun j => ?_
        rw [crd_smul, crd_ray]
        have h4 := hD.expan (simpleRoot j) fun i hi => absurd (hc.2 i) hi
        have h5 : crd M x j = 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) x := rfl
        rw [h5]
        conv_lhs => rw [h4]
        rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single r]
        · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, pr_simple]; ring
        · intro r' _ hne
          rw [map_smul, LinearMap.smul_apply, h2 r' (hc.2 r') hne, smul_zero]
        · intro h; exact absurd (List.mem_toFinset.2 hr) h
      exact (orb_unique cs horb (ray_orb cs (hits_all cs hc.1 hlab) hc hlab) (by linarith) h3).symm
    refine ⟨(c.toFinset.image lb).filter fun a => ray cs c a ∈ G, z, hD.face.subset (Finset.filter_subset _ _), ?_⟩
    ext p
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨r, hr, e⟩ := key x hx
      exact ⟨lb r, ⟨⟨r, List.mem_toFinset.2 hr, rfl⟩, e ▸ hx⟩, by rw [e]⟩
    · rintro ⟨a, ⟨_, ha⟩, rfl⟩
      exact ⟨_, ha, rfl⟩
  · rintro ⟨f, z, hf, rfl⟩
    obtain ⟨x0, hx0⟩ := exists_vec cs (pt M c f fun _ => 1)
    obtain ⟨g, hg⟩ := F8.exists_mem_closedChamber cs x0
    obtain ⟨v, hv, _, hpos⟩ := exists_sortable cs _ c rfl hc.1 _ g⁻¹ rfl
    rw [inv_inv] at hpos
    obtain ⟨lb, hD⟩ := exists_dual cs _ c rfl hc.1 _ v rfl hv
    have hinj : ∀ r r', lb r = lb r' → r = r' := fun r r' h => by
      by_contra hne
      have h1 := hD.orth r (hc.2 r) r (hc.2 r)
      have h2 := hD.orth r (hc.2 r) r' (hc.2 r')
      rw [ite_eq_left rfl, h] at h1
      rw [ite_eq_right hne, h1] at h2; norm_num at h2
    -- the coefficients of `x0` in the cone of `v`
    obtain ⟨k, hk⟩ : ∃ k : B → ℝ, k = fun r => pr (camRoot cs c v r) (crd M x0) := ⟨_, rfl⟩
    have hk0 : ∀ r, 0 ≤ k r := fun r => by
      have h1 : k r = 2 * F16.CoxeterMatrix.geometricForm M (gr cs g (camRoot cs c v r)) (gr cs g x0) := by
        rw [hk]; beta_reduce
        rw [pr_crd]; congr 1
        exact (F16.Glue.geometricForm_geometricRepresentation cs g _ _).symm
      have h2 := (hpos r (hc.2 r)).2
      rw [h1, ← pr_crd]
      refine Finset.sum_nonneg fun i _ => mul_nonneg (h2 i) ?_
      have := hg i
      unfold crd
      exact mul_nonneg (by norm_num) this
    have hex : ∀ j, pt M c f (fun _ => 1) j = ∑ r, k r * mu M c (lb r) j := fun j => by
      rw [← hx0 j]
      have h4 := hD.expan (simpleRoot j) fun i hi => absurd (hc.2 i) hi
      rw [hall] at h4
      have h5 : crd M x0 j = 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) x0 := rfl
      rw [h5]
      conv_lhs => rw [h4]
      rw [map_sum, LinearMap.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, pr_simple, hk]; beta_reduce
      rw [pr_crd]; ring
    obtain ⟨R, hR⟩ : ∃ R : Finset B, R = Finset.univ.filter fun r => 0 < k r := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t : (B →₀ ℝ) → ℝ, ∀ r, t (lb r) = k r :=
      ⟨Function.extend lb k 0, fun r => (show Function.Injective lb from hinj).extend_apply k 0 r⟩
    have hRf : R.image lb ⊆ c.toFinset.image lb :=
      Finset.image_subset_image fun r _ => List.mem_toFinset.2 (hc.2 r)
    have hfe : f = R.image lb := by
      refine face_unique cs _ c rfl hc.1 f (R.image lb) (fun _ => 1) t hf (hD.face.subset hRf)
        (fun _ _ => one_pos) (fun a ha => ?_) fun j => ?_
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 ha
        rw [ht]; rw [hR] at hr; exact (Finset.mem_filter.1 hr).2
      · rw [hex j]
        unfold pt
        rw [Finset.sum_image fun a _ b _ h => hinj a b h, hR]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs with h
        · rw [ht]
        · have : k r = 0 := le_antisymm (not_lt.1 h) (hk0 r)
          rw [this, zero_mul]
    refine ⟨v, z, f.image (ray cs c), hv, fun x hx => ?_, by rw [Finset.image_image]; rfl⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    refine ⟨ray_orb cs (hits_all cs hc.1 (hf.1 a ha)) hc (hf.1 a ha), ?_⟩
    rw [hfe] at ha
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 ha
    refine ⟨r, hc.2 r, ?_, fun r' hr' hne => ?_⟩
    · have h1 := form_ray cs c (camRoot cs c v r) (lb r)
      rw [hD.orth r (hc.2 r) r (hc.2 r), ite_eq_left rfl] at h1; linarith
    · have h1 := form_ray cs c (camRoot cs c v r') (lb r)
      rw [hD.orth r' hr' r (hc.2 r), ite_eq_right hne] at h1; linarith

end L84F

namespace L84F

open F1 F16
open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-! ### Equivariant isomorphisms, the move map on vertices, chains of moves -/

/-- `A` is a `W`-equivariant simplicial isomorphism from the complex with the faces `X` onto the complex with the
faces `Y`, with the inverse `A'` on vertices. -/
structure VIso (cs : CoxeterSystem M W) (X Y : Set (Finset (CPFVtx B))) (A A' : CPFVtx B → CPFVtx B) : Prop where
  fwd : ∀ F ∈ X, F.image A ∈ Y
  bwd : ∀ F ∈ Y, F.image A' ∈ X
  left : ∀ F ∈ X, ∀ v ∈ F, A' (A v) = v
  right : ∀ F ∈ Y, ∀ v ∈ F, A (A' v) = v
  equiv : ∀ (u : W), ∀ F ∈ X, ∀ v ∈ F, A (act cs u v) = act cs u (A v)

theorem VIso.trans {cs : CoxeterSystem M W} {X Y Z : Set (Finset (CPFVtx B))} {A A' C C' : CPFVtx B → CPFVtx B}
    (h : VIso cs X Y A A') (k : VIso cs Y Z C C') : VIso cs X Z (C ∘ A) (A' ∘ C') where
  fwd F hF := by rw [← Finset.image_image]; exact k.fwd _ (h.fwd F hF)
  bwd F hF := by rw [← Finset.image_image]; exact h.bwd _ (k.bwd F hF)
  left F hF v hv := by
    simp only [Function.comp]
    rw [k.left _ (h.fwd F hF) _ (Finset.mem_image_of_mem _ hv), h.left F hF v hv]
  right F hF v hv := by
    simp only [Function.comp]
    rw [h.right _ (k.bwd F hF) _ (Finset.mem_image_of_mem _ hv), k.right F hF v hv]
  equiv u F hF v hv := by
    simp only [Function.comp]
    rw [h.equiv u F hF v hv, k.equiv u _ (h.fwd F hF) _ (Finset.mem_image_of_mem _ hv)]

theorem VIso.refl (cs : CoxeterSystem M W) (X : Set (Finset (CPFVtx B))) : VIso cs X X id id where
  fwd F hF := by rwa [Finset.image_id]
  bwd F hF := by rwa [Finset.image_id]
  left _ _ _ _ := rfl
  right _ _ _ _ := rfl
  equiv _ _ _ _ _ := rfl

/-- The move map `Φ_s`: `(ω_s, p) ↦ (-ω_s, -p)`, and `(r, p) ↦ (s r, p)` for every other ray `r`. -/
noncomputable def PHI (cs : CoxeterSystem M W) (s : B) (v : CPFVtx B) : CPFVtx B :=
  if IsWt M s v.root then ⟨-v.root, -v.pt⟩ else ⟨gr cs (cs.simple s) v.root, v.pt⟩

/-- The inverse of `Φ_s`: `(-ω_s, p) ↦ (ω_s, -p)`, and `(r, p) ↦ (s r, p)` for every other ray `r`. -/
noncomputable def PHI' (cs : CoxeterSystem M W) (s : B) (v : CPFVtx B) : CPFVtx B :=
  if IsWt M s (-v.root) then ⟨-v.root, -v.pt⟩ else ⟨gr cs (cs.simple s) v.root, v.pt⟩

/-- `MoveChain c d A`: the Coxeter word `d` is reached from the Coxeter word `c` by a chain of moves (`s c' ↦ c' s`)
and of exchanges of adjacent commuting letters, and `A` is the composite of the move maps `Φ_s` along the chain. -/
inductive MoveChain (cs : CoxeterSystem M W) : List B → List B → (CPFVtx B → CPFVtx B) → Prop
  | nil (c : List B) : MoveChain cs c c id
  | comm {l r d : List B} {s t : B} {A : CPFVtx B → CPFVtx B} :
      M s t = 2 → MoveChain cs (l ++ t :: s :: r) d A → MoveChain cs (l ++ s :: t :: r) d A
  | move {s : B} {c d : List B} {A : CPFVtx B → CPFVtx B} :
      MoveChain cs (c ++ [s]) d A → MoveChain cs (s :: c) d (A ∘ PHI cs s)

theorem cC_two {s t : B} (h : M s t = 2) : cC M s t = 0 := by
  unfold cC crd
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, h]; simp

theorem ne_of_two {s t : B} (h : M s t = 2) : s ≠ t := by
  rintro rfl; rw [M.diagonal] at h; norm_num at h

theorem two_symm {s t : B} (h : M s t = 2) : M t s = 2 := by rw [M.symmetric]; exact h

/-- `ε_c` does not change under an exchange of adjacent commuting letters. -/
theorem eu_swap {s t : B} (h : M s t = 2) (r : List B) (a : B →₀ ℝ) :
    ∀ (l : List B) (j : B), eu M (l ++ s :: t :: r) a j = eu M (l ++ t :: s :: r) a j
  | [], j => by
    have h1 := cC_two h
    have h2 : cC M t s = 0 := by rw [cC_comm]; exact h1
    have hne := ne_of_two h
    simp only [List.nil_append, eu, List.mem_cons]
    by_cases hjs : j = s
    · subst hjs; simp [hne, h2]
    · by_cases hjt : j = t
      · subst hjt; simp [hjs, h1]
      · simp only [hjs, hjt, false_or, ite_false]; ring
  | x :: l, j => by
    have hm : j ∈ l ++ s :: t :: r ↔ j ∈ l ++ t :: s :: r := by simp [or_left_comm]
    simp only [List.cons_append, eu, eu_swap h r a l j, hm]

variable [Fintype B] [Finite W]

theorem kSet_congr (cs : CoxeterSystem M W) {c d : List B} (h : ∀ a j, eu M c a j = eu M d a j)
    (hm : ∀ i, i ∈ c ↔ i ∈ d) : kSet cs c = kSet cs d := by
  have h1 : eu M c = eu M d := funext fun a => funext fun j => h a j
  have h2 : mu M c = mu M d := by funext a j; unfold mu; rw [h1]
  have h3 : ∀ a, ray cs c a = ray cs d a := fun a => crd_injective cs fun j => by rw [crd_ray, crd_ray, h2]
  have h4 : ∀ f, IsFace cs c f ↔ IsFace cs d f := fun f => by
    unfold IsFace Cmp; rw [h1]; simp only [lab_mem_congr hm]
  ext F; unfold kSet; simp only [Set.mem_ofPred_eq, h3, h4]

/-- The ray determines the label. -/
theorem ray_inj (cs : CoxeterSystem M W) {c : List B} (hn : c.Nodup) {a b : B →₀ ℝ} (ha : IsLab cs c a)
    (hb : IsLab cs c b) (h : ray cs c a = ray cs c b) : a = b := by
  have sf : ∀ a, IsLab cs c a → IsFace cs c {a} := fun a ha =>
    ⟨fun x hx => by rw [Finset.mem_singleton.1 hx]; exact ha, fun x hx y hy hxy => by
      rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy] at hxy; exact absurd rfl hxy⟩
  have := face_unique cs _ c rfl hn {a} {b} (fun _ => 1) (fun _ => 1) (sf a ha) (sf b hb)
    (fun _ _ => one_pos) (fun _ _ => one_pos) fun j => by
      unfold pt
      rw [Finset.sum_singleton, Finset.sum_singleton, ← crd_ray cs c a, ← crd_ray cs c b, h]
  exact Finset.singleton_injective this

theorem kSet_vertex (cs : CoxeterSystem M W) {c : List B} {F : Finset (CPFVtx B)} (hF : F ∈ kSet cs c)
    {v : CPFVtx B} (hv : v ∈ F) : ∃ a p, IsLab cs c a ∧ v = ⟨ray cs c a, p⟩ := by
  obtain ⟨f, z, hf, rfl⟩ := hF
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
  exact ⟨a, _, hf.1 a ha, rfl⟩

theorem PHI_ray (cs : CoxeterSystem M W) {s : B} {c : List B} (hc : IsCoxWord (s :: c)) {a : B →₀ ℝ}
    (ha : IsLab cs (s :: c) a) (p : B →₀ ℝ) :
    PHI cs s ⟨ray cs (s :: c) a, p⟩ = ⟨ray cs (c ++ [s]) (mv cs s a), if a = -simpleRoot s then -p else p⟩ := by
  unfold PHI
  by_cases h : a = -simpleRoot s
  · subst h
    rw [ite_eq_left (ray_neg cs _ s), mv_neg_self, ray_last cs hc, ite_eq_left rfl]
  · rw [ite_eq_right, ray_move cs hc ha h, ite_eq_right h]
    intro hw
    exact h (ray_inj cs hc.1 ha (Or.inr ⟨s, List.mem_cons_self, rfl⟩) (isWt_unique cs hw (ray_neg cs _ s)))

theorem PHI'_ray (cs : CoxeterSystem M W) {s : B} {c : List B} (hc : IsCoxWord (s :: c)) {b : B →₀ ℝ}
    (hb : IsLab cs (c ++ [s]) b) (p : B →₀ ℝ) :
    PHI' cs s ⟨ray cs (c ++ [s]) b, p⟩ = ⟨ray cs (s :: c) (mv cs s b), if b = simpleRoot s then -p else p⟩ := by
  unfold PHI'
  by_cases h : b = simpleRoot s
  · subst h
    have e := ray_last cs hc
    have e2 : -ray cs (c ++ [s]) (simpleRoot s) = ray cs (s :: c) (-simpleRoot s) := by rw [e, neg_neg]
    simp only [e2]
    rw [ite_eq_left (ray_neg cs _ s), mv_self]; simp
  · have hb' : IsLab cs (s :: c) (mv cs s b) := mv_lab cs List.mem_cons_self (lab_rot.2 hb)
    have hne : mv cs s b ≠ -simpleRoot s := fun h' => h (by rw [← mv_mv cs s hb, h', mv_neg_self])
    have e := ray_move cs hc hb' hne
    rw [mv_mv cs s hb] at e
    rw [ite_eq_right, ite_eq_right h]
    · simp only [e, gr_ss]
    · intro hw
      have h1 : ray cs (c ++ [s]) b = ray cs (c ++ [s]) (simpleRoot s) := by
        rw [ray_last cs hc, ← isWt_unique cs hw (ray_neg cs (s :: c) s), neg_neg]
      exact h (ray_inj cs (cox_rot hc).1 hb (Or.inl ⟨sr_pos cs s, fun i hi => absurd ((cox_rot hc).2 i) hi⟩) h1)

/-- The move map on the faces with one common group element. -/
theorem PHI_face (cs : CoxeterSystem M W) {s : B} {c : List B} (hc : IsCoxWord (s :: c)) {f : Finset (B →₀ ℝ)}
    (hf : IsFace cs (s :: c) f) (z : W) :
    (f.image fun a => (⟨ray cs (s :: c) a, gr cs z (ray cs (s :: c) a)⟩ : CPFVtx B)).image (PHI cs s) =
      (f.image (mv cs s)).image fun b => (⟨ray cs (c ++ [s]) b,
        gr cs (if -simpleRoot s ∈ f then z else z * cs.simple s) (ray cs (c ++ [s]) b)⟩ : CPFVtx B) := by
  rw [Finset.image_image, Finset.image_image]
  refine Finset.image_congr fun a ha => ?_
  have hla := hf.1 a ha
  simp only [Function.comp]
  rw [PHI_ray cs hc hla]
  congr 1
  by_cases h : a = -simpleRoot s
  · subst h
    rw [ite_eq_left rfl, ite_eq_left (Finset.mem_coe.1 ha), mv_neg_self, ray_last cs hc, map_neg]
  · rw [ite_eq_right h, ray_move cs hc hla h]
    split_ifs with hs
    · rw [gr_simple, crd_ray, (mu_head_zero hf hs ha h).2, zero_smul, sub_zero]
    · rw [gr_mul, gr_ss]

theorem move_viso (cs : CoxeterSystem M W) {s : B} {c : List B} (hc : IsCoxWord (s :: c)) :
    VIso cs (cpfSet cs (s :: c)) (cpfSet cs (c ++ [s])) (PHI cs s) (PHI' cs s) := by
  rw [cpfSet_eq cs hc, cpfSet_eq cs (cox_rot hc)]
  have hleft : ∀ F ∈ kSet cs (s :: c), ∀ v ∈ F, PHI' cs s (PHI cs s v) = v := by
    intro F hF v hv
    obtain ⟨a, p, ha, rfl⟩ := kSet_vertex cs hF hv
    have ha' := lab_rot.1 (mv_lab cs (s := s) List.mem_cons_self ha)
    rw [PHI_ray cs hc ha, PHI'_ray cs hc ha', mv_mv cs s ha]
    by_cases h : a = -simpleRoot s
    · subst h; rw [mv_neg_self, ite_eq_left rfl, ite_eq_left rfl, neg_neg]
    · rw [ite_eq_right h, ite_eq_right]
      intro h'; exact h (by rw [← mv_mv cs s ha, h', mv_self])
  refine ⟨?_, ?_, hleft, ?_, ?_⟩
  · rintro F ⟨f, z, hf, rfl⟩
    exact ⟨_, _, face_move cs hc.1 hf, PHI_face cs hc hf z⟩
  · rintro F ⟨f, z, hf, rfl⟩
    have hf' := face_unmove cs hc.1 hf
    obtain ⟨z', hz'⟩ : ∃ z' : W, (if -simpleRoot s ∈ f.image (mv cs s) then z' else z' * cs.simple s) = z := by
      by_cases h : -simpleRoot s ∈ f.image (mv cs s)
      · exact ⟨z, by rw [ite_eq_left h]⟩
      · exact ⟨z * cs.simple s, by rw [ite_eq_right h, mul_assoc, cs.simple_mul_simple_self, mul_one]⟩
    have e := PHI_face cs hc hf' z'
    rw [hz', image_mv_mv cs s hf.1] at e
    rw [← e, Finset.image_image]
    refine ⟨_, z', hf', ?_⟩
    have hF : (f.image (mv cs s)).image (fun a => (⟨ray cs (s :: c) a, gr cs z' (ray cs (s :: c) a)⟩ : CPFVtx B)) ∈
        kSet cs (s :: c) := ⟨_, z', hf', rfl⟩
    calc _ = Finset.image id _ := Finset.image_congr fun v hv => hleft _ hF v hv
      _ = _ := Finset.image_id
  · intro F hF v hv
    obtain ⟨b, p, hb, rfl⟩ := kSet_vertex cs hF hv
    have hb' : IsLab cs (s :: c) (mv cs s b) := mv_lab cs List.mem_cons_self (lab_rot.2 hb)
    rw [PHI'_ray cs hc hb, PHI_ray cs hc hb', mv_mv cs s hb]
    by_cases h : b = simpleRoot s
    · subst h; rw [mv_self, ite_eq_left rfl, ite_eq_left rfl, neg_neg]
    · rw [ite_eq_right h, ite_eq_right]
      intro h'; exact h (by rw [← mv_mv cs s hb, h', mv_neg_self])
  · intro u F _ v _
    unfold PHI act
    simp only
    split_ifs
    · simp only [map_neg]
    · rfl

omit [Fintype B] [Finite W] in
theorem cox_swap {l r : List B} {s t : B} (h : IsCoxWord (l ++ s :: t :: r)) : IsCoxWord (l ++ t :: s :: r) := by
  have p : (l ++ s :: t :: r).Perm (l ++ t :: s :: r) := (List.Perm.swap t s r).append_left l
  exact ⟨p.nodup_iff.1 h.1, fun i => p.mem_iff.1 (h.2 i)⟩

theorem cpfSet_swap (cs : CoxeterSystem M W) {l r : List B} {s t : B} (h : M s t = 2)
    (hc : IsCoxWord (l ++ s :: t :: r)) : cpfSet cs (l ++ s :: t :: r) = cpfSet cs (l ++ t :: s :: r) := by
  rw [cpfSet_eq cs hc, cpfSet_eq cs (cox_swap hc)]
  exact kSet_congr cs (fun a j => eu_swap h r a l j) fun i => by simp [or_left_comm]

theorem chain_viso (cs : CoxeterSystem M W) {c d : List B} {A : CPFVtx B → CPFVtx B} (h : MoveChain cs c d A) :
    IsCoxWord c → IsCoxWord d ∧ ∃ A', VIso cs (cpfSet cs c) (cpfSet cs d) A A' := by
  induction h with
  | nil c => exact fun hc => ⟨hc, id, VIso.refl cs _⟩
  | comm h _ ih =>
    intro hc
    obtain ⟨hd, A', hA⟩ := ih (cox_swap hc)
    exact ⟨hd, A', by rw [cpfSet_swap cs h hc]; exact hA⟩
  | move _ ih =>
    intro hc
    obtain ⟨hd, A', hA⟩ := ih (cox_rot hc)
    exact ⟨hd, _, (move_viso cs hc).trans hA⟩

/-! ### A chain to the bipartite word exists -/

omit [Fintype B] [Finite W] in
theorem MoveChain.trans {cs : CoxeterSystem M W} {c d e : List B} {A C : CPFVtx B → CPFVtx B}
    (h : MoveChain cs c d A) (k : MoveChain cs d e C) : MoveChain cs c e (C ∘ A) := by
  induction h with
  | nil c => exact k
  | comm h _ ih => exact MoveChain.comm h (ih k)
  | move _ ih => exact MoveChain.move (ih k)

/-- Words that differ by exchanges of adjacent commuting letters. -/
inductive Swp (M : CoxeterMatrix B) : List B → List B → Prop
  | refl (c : List B) : Swp M c c
  | step {l r d : List B} {s t : B} : M s t = 2 → Swp M (l ++ t :: s :: r) d → Swp M (l ++ s :: t :: r) d

omit [Fintype B] in
theorem Swp.trans {c d e : List B} (h : Swp M c d) (k : Swp M d e) : Swp M c e := by
  induction h with
  | refl c => exact k
  | step h _ ih => exact Swp.step h (ih k)

omit [Fintype B] in
theorem Swp.cons (x : B) {c d : List B} (h : Swp M c d) : Swp M (x :: c) (x :: d) := by
  induction h with
  | refl c => exact Swp.refl _
  | @step l r d s t h _ ih => exact Swp.step (l := x :: l) h ih

omit [Fintype B] in
theorem Swp.app_left (l : List B) {c d : List B} (h : Swp M c d) : Swp M (l ++ c) (l ++ d) := by
  induction l with
  | nil => exact h
  | cons x l ih => exact ih.cons x

omit [Fintype B] in
theorem Swp.app_right (e : List B) {c d : List B} (h : Swp M c d) : Swp M (c ++ e) (d ++ e) := by
  induction h with
  | refl c => exact Swp.refl _
  | @step l r d s t h _ ih =>
    have e1 : (l ++ s :: t :: r) ++ e = l ++ s :: t :: (r ++ e) := by simp
    have e2 : (l ++ t :: s :: r) ++ e = l ++ t :: s :: (r ++ e) := by simp
    rw [e1]; rw [e2] at ih; exact Swp.step h ih

omit [Fintype B] [Finite W] in
theorem Swp.chain (cs : CoxeterSystem M W) {c d : List B} (h : Swp M c d) : MoveChain cs c d id := by
  induction h with
  | refl c => exact MoveChain.nil c
  | step h _ ih => exact MoveChain.comm h ih

omit [Fintype B] in
theorem swp_bring (x : B) (r : List B) : ∀ (l : List B), (∀ y ∈ l, M x y = 2) → Swp M (x :: (l ++ r)) (l ++ x :: r)
  | [], _ => Swp.refl _
  | y :: l, h => Swp.step (l := []) (h y List.mem_cons_self)
      ((swp_bring x r l fun z hz => h z (List.mem_cons_of_mem _ hz)).cons y)

omit [Fintype B] in
theorem swp_part (p : B → Prop) : ∀ (c : List B), (∀ x y, [x, y].Sublist c → ¬ p x → p y → M x y = 2) →
    Swp M c (c.filter (fun i => p i) ++ c.filter fun i => ¬ p i)
  | [], _ => Swp.refl _
  | x :: c, h => by
    have ih := (swp_part p c fun a b hab => h a b (hab.cons x)).cons x
    by_cases hx : p x
    · rw [List.filter_cons_of_pos (by simpa using hx), List.filter_cons_of_neg (by simpa using hx)]
      exact ih
    · rw [List.filter_cons_of_neg (by simpa using hx), List.filter_cons_of_pos (by simpa using hx)]
      refine ih.trans (swp_bring x _ _ fun y hy => ?_)
      have hy := List.mem_filter.1 hy
      exact h x y ((List.singleton_sublist.2 hy.1).cons_cons x) hx (by simpa using hy.2)

omit [Fintype B] in
theorem swp_perm {c d : List B} (h : c.Perm d) : (∀ x ∈ c, ∀ y ∈ c, x ≠ y → M x y = 2) → c.Nodup → Swp M c d := by
  induction h with
  | nil => exact fun _ _ => Swp.refl _
  | cons x _ ih =>
    exact fun h hn => (ih (fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      (List.nodup_cons.1 hn).2).cons x
  | swap x y l =>
    intro h hn
    have hne : y ≠ x := fun e => (List.nodup_cons.1 hn).1 (e ▸ List.mem_cons_self)
    exact Swp.step (l := []) (h y (by simp) x (by simp) hne) (Swp.refl _)
  | trans p _ ih1 ih2 =>
    exact fun h hn => (ih1 h hn).trans (ih2 (fun a ha b hb => h a (p.mem_iff.2 ha) b (p.mem_iff.2 hb))
      (p.nodup_iff.1 hn))

omit [Fintype B] [Finite W] in
/-- Moving the letters of a prefix, one after the other. -/
theorem chain_prefix (cs : CoxeterSystem M W) : ∀ (l r : List B), ∃ A, MoveChain cs (l ++ r) (r ++ l) A
  | [], r => ⟨id, by simpa using MoveChain.nil r⟩
  | x :: l, r => by
    obtain ⟨A, hA⟩ := chain_prefix cs l (r ++ [x])
    refine ⟨A ∘ PHI cs x, MoveChain.move ?_⟩
    simpa using hA

/-- The indices of one colour, as a list. -/
noncomputable def cls {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) : List B :=
  (Finset.univ.filter fun i => χ.colour i = e).toList

/-- The bipartite Coxeter word: the black letters, then the white letters; its product is `b = c_b c_w`. -/
noncomputable def bipWord {cs : CoxeterSystem M W} (χ : Bicolouring cs) : List B := cls χ true ++ cls χ false

omit [Finite W] in
theorem mem_cls {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (i : B) : i ∈ cls χ e ↔ χ.colour i = e := by
  unfold cls; rw [Finset.mem_toList, Finset.mem_filter]; simp

omit [Finite W] in
theorem cls_nodup {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) : (cls χ e).Nodup :=
  Finset.nodup_toList _

omit [Finite W] in
theorem cox_bip {cs : CoxeterSystem M W} (χ : Bicolouring cs) : IsCoxWord (bipWord χ) := by
  refine ⟨List.nodup_append'.2 ⟨cls_nodup χ _, cls_nodup χ _, fun i h h' => ?_⟩, fun i => ?_⟩
  · rw [mem_cls] at h h'; rw [h] at h'; exact absurd h' (by decide)
  · unfold bipWord; rw [List.mem_append, mem_cls, mem_cls]
    cases χ.colour i <;> simp

omit [Fintype B] in
theorem not_both_sub {c : List B} (hn : c.Nodup) {x y : B} (h : [x, y].Sublist c) (h' : [y, x].Sublist c) : False := by
  induction c with
  | nil => simp at h
  | cons z c ih =>
    have hz := List.nodup_cons.1 hn
    rcases List.sublist_cons_iff.1 h with h1 | ⟨l, e, h1⟩
    · rcases List.sublist_cons_iff.1 h' with h2 | ⟨l, e, h2⟩
      · exact ih hz.2 h1 h2
      · obtain ⟨rfl, rfl⟩ : y = z ∧ [x] = l := by simpa using e
        exact hz.1 (h1.subset (by simp))
    · obtain ⟨rfl, rfl⟩ : x = z ∧ [y] = l := by simpa using e
      rcases List.sublist_cons_iff.1 h' with h2 | ⟨l, e, h2⟩
      · exact hz.1 (h2.subset (by simp))
      · obtain ⟨rfl, rfl⟩ : y = x ∧ [x] = l := by simpa using e
        exact hz.1 (h1.subset (by simp))

/-- **Chain existence.**  From every Coxeter word there is a chain of moves to the bipartite word (`W` finite: the
Coxeter graph is a forest). -/
theorem exists_chain (cs : CoxeterSystem M W) (χ : Bicolouring cs) : ∀ (n : ℕ) (c : List B), IsCoxWord c →
    (Finset.univ.filter fun p : B × B => χ.colour p.1 = true ∧ χ.colour p.2 = false ∧ M p.1 p.2 ≠ 2 ∧
      [p.2, p.1].Sublist c).card = n → ∃ A, MoveChain cs c (bipWord χ) A := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro c hc hn
    obtain ⟨S, hS⟩ : ∃ S, S = Finset.univ.filter fun p : B × B => χ.colour p.1 = true ∧ χ.colour p.2 = false ∧
      M p.1 p.2 ≠ 2 ∧ [p.2, p.1].Sublist c := ⟨_, rfl⟩
    have col : ∀ x y, x ≠ y → χ.colour x = χ.colour y → M x y = 2 := fun x y h h' =>
      F16.Glue.coxeterMatrix_eq_two_of_colour_eq χ h h'
    rcases S.eq_empty_or_nonempty with h0 | ⟨⟨i, j⟩, hij⟩
    · obtain ⟨q, hq⟩ : ∃ q : B → Prop, q = fun x => χ.colour x = true := ⟨_, rfl⟩
      have h1 : Swp M c (c.filter (fun x => q x) ++ c.filter fun x => ¬ q x) :=
        swp_part q c fun x y hxy hx hy => by
          rw [hq] at hx hy
          by_contra hne
          have : (y, x) ∈ S := by
            rw [hS]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hy, by simpa using hx, fun h => hne (two_symm h), hxy⟩
          rw [h0] at this; simp at this
      have h2 : ∀ (p : B → Prop) [DecidablePred p] (e : Bool), (∀ x, p x ↔ χ.colour x = e) →
          Swp M (c.filter fun x => decide (p x)) (cls χ e) := by
        intro p _ e hp
        refine swp_perm ?_ (fun x hx y hy hxy => col x y hxy ?_) (hc.1.filter _)
        · refine (List.perm_ext_iff_of_nodup (hc.1.filter _) (cls_nodup χ e)).2 fun x => ?_
          rw [List.mem_filter, mem_cls, ← hp]; simp [hc.2 x]
        · have hx := (List.mem_filter.1 hx).2
          have hy := (List.mem_filter.1 hy).2
          rw [(hp x).1 (by simpa using hx), (hp y).1 (by simpa using hy)]
      refine ⟨id, Swp.chain cs (h1.trans (((h2 q true fun x => by rw [hq]).app_right _).trans
        ((h2 (fun x => ¬ q x) false fun x => by rw [hq]; simp).app_left _)))⟩
    · rw [hS] at hij
      obtain ⟨_, hi, hj, hM, hsub⟩ := Finset.mem_filter.1 hij
      simp only at hi hj hM hsub
      have hne : j ≠ i := fun e => by rw [e, hi] at hj; exact absurd hj (by decide)
      have adj : ∀ x y, x ≠ y → M x y ≠ 2 → (coxeterGraph M).Adj x y := fun x y h h' =>
        F8.PD.coxeterGraph_adj_iff.2 ⟨h, h'⟩
      have hbr := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 (F16.Glue.coxeterGraph_isAcyclic cs)
        (adj j i hne fun h => hM (two_symm h))
      rw [SimpleGraph.isBridge_iff] at hbr
      obtain ⟨p, hp⟩ : ∃ p : B → Prop, p = fun x => ((coxeterGraph M).deleteEdges {s(j, i)}).Reachable j x := ⟨_, rfl⟩
      have pj : p j := by rw [hp]
      have pi' : ¬ p i := by rw [hp]; exact hbr
      -- the only edge between the two sides is `j - i`
      have cut : ∀ x y, ¬ p x → p y → M x y ≠ 2 → x = i ∧ y = j := by
        intro x y hx hy hxy
        have hxy' : y ≠ x := fun e => hx (e ▸ hy)
        have ha := adj y x hxy' fun h => hxy (two_symm h)
        by_cases he : s(y, x) = s(j, i)
        · rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, _⟩
          · exact ⟨h2, h1⟩
          · exact absurd (h1 ▸ hy) pi'
        · refine absurd ?_ hx
          rw [hp] at hy ⊢
          refine hy.trans (SimpleGraph.Adj.reachable ?_)
          rw [SimpleGraph.deleteEdges_adj]
          exact ⟨ha, by simpa using he⟩
      have h1 := swp_part (M := M) p c fun x y hxy hx hy => by
        by_contra h
        obtain ⟨rfl, rfl⟩ := cut x y hx hy h
        exact not_both_sub hc.1 hxy hsub
      obtain ⟨cA, hcA⟩ : ∃ l, l = c.filter fun x => p x := ⟨_, rfl⟩
      obtain ⟨cB, hcB⟩ : ∃ l, l = c.filter fun x => ¬ p x := ⟨_, rfl⟩
      rw [← hcA, ← hcB] at h1
      obtain ⟨A, hA⟩ := chain_prefix cs cA cB
      have h2 := (Swp.chain cs h1).trans hA
      have hd := (chain_viso cs h2 hc).1
      have mA : ∀ x ∈ cA, p x := fun x hx => by rw [hcA] at hx; simpa using (List.mem_filter.1 hx).2
      have mB : ∀ x ∈ cB, ¬ p x := fun x hx => by rw [hcB] at hx; simpa using (List.mem_filter.1 hx).2
      have sA : cA.Sublist c := by rw [hcA]; exact List.filter_sublist
      have sB : cB.Sublist c := by rw [hcB]; exact List.filter_sublist
      have hlt : (Finset.univ.filter fun p : B × B => χ.colour p.1 = true ∧ χ.colour p.2 = false ∧ M p.1 p.2 ≠ 2 ∧
          [p.2, p.1].Sublist (cB ++ cA)).card < n := by
        rw [← hn]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)
        · rintro ⟨i', j'⟩ h'
          obtain ⟨_, hi', hj', hM', hsub'⟩ := Finset.mem_filter.1 h'
          simp only at hi' hj' hM' hsub'
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hi', hj', hM', ?_⟩
          obtain ⟨l1, l2, e, s1, s2⟩ := List.sublist_append_iff.1 hsub'
          rcases l1 with _ | ⟨x, _ | ⟨y, l1⟩⟩
          · rw [List.nil_append] at e; rw [← e] at s2; exact s2.trans sA
          · obtain ⟨rfl, rfl⟩ : j' = x ∧ [i'] = l2 := by simpa using e
            obtain ⟨h3, h4⟩ := cut j' i' (mB _ (s1.subset (by simp))) (mA _ (s2.subset (by simp)))
              fun h => hM' (two_symm h)
            rw [h4, hj] at hi'; exact absurd hi' (by decide)
          · obtain ⟨rfl, rfl, e2⟩ : j' = x ∧ i' = y ∧ [] = l1 ++ l2 := by simpa using e
            obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 e2.symm
            exact s1.trans sB
        · intro e
          have h' : (i, j) ∈ Finset.univ.filter fun p : B × B => χ.colour p.1 = true ∧ χ.colour p.2 = false ∧
              M p.1 p.2 ≠ 2 ∧ [p.2, p.1].Sublist (cB ++ cA) := by rw [e]; exact hij
          have hsub' := (Finset.mem_filter.1 h').2.2.2.2
          simp only at hsub'
          have jA : j ∈ cA := by rw [hcA]; exact List.mem_filter.2 ⟨hc.2 j, by simpa using pj⟩
          have iB : i ∈ cB := by rw [hcB]; exact List.mem_filter.2 ⟨hc.2 i, by simpa using pi'⟩
          have hij' : [i, j].Sublist (cB ++ cA) := by
            have := (List.singleton_sublist.2 iB).append (List.singleton_sublist.2 jA)
            simpa using this
          exact not_both_sub hd.1 hij' hsub'
      obtain ⟨C, hC⟩ := IH _ hlt (cB ++ cA) hd rfl
      exact ⟨_, h2.trans hC⟩

end L84F

namespace L84F

open F1 F16
open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-! ### The bipartite word: the label complex is the complex `cpf` of the library -/

theorem crd_simple_two {i j : B} (h : M i j = 2) : crd M (simpleRoot j : B →₀ ℝ) i = 0 := cC_two h

/-- A product of commuting simple reflections: `v ↦ v - Σ v_i α_i`. -/
theorem gr_list (cs : CoxeterSystem M W) : ∀ (l : List B), l.Nodup → (∀ i ∈ l, ∀ j ∈ l, i ≠ j → M i j = 2) →
    ∀ v : B →₀ ℝ, gr cs (cs.wordProd l.reverse) v = v - (l.map fun i => crd M v i • (simpleRoot i : B →₀ ℝ)).sum
  | [], _, _, v => by rw [List.reverse_nil, cs.wordProd_nil, gr_one]; simp
  | s :: l, hn, h, v => by
    have hn' := List.nodup_cons.1 hn
    rw [List.reverse_cons, cs.wordProd_append, cs.wordProd_singleton, gr_mul,
      gr_list cs l hn'.2 (fun i hi j hj => h i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj))]
    have e : (l.map fun i => crd M (gr cs (cs.simple s) v) i • (simpleRoot i : B →₀ ℝ)) =
        l.map fun i => crd M v i • (simpleRoot i : B →₀ ℝ) := List.map_congr_left fun i hi => by
      have hne : i ≠ s := ne_of_mem_of_not_mem hi hn'.1
      rw [crd_simple, cC_two (h s List.mem_cons_self i (List.mem_cons_of_mem _ hi) hne.symm), mul_zero, sub_zero]
    rw [e, List.map_cons, List.sum_cons, gr_simple]; abel

/-- The composite of the label moves along a list of letters. -/
noncomputable def mvs (cs : CoxeterSystem M W) (l : List B) (a : B →₀ ℝ) : B →₀ ℝ := l.foldl (fun x s => mv cs s x) a

theorem mvs_lab (cs : CoxeterSystem M W) {c : List B} : ∀ (l : List B), (∀ i ∈ l, i ∈ c) → ∀ a, IsLab cs c a →
    IsLab cs c (mvs cs l a)
  | [], _, _, h => h
  | s :: l, hl, a, h => mvs_lab cs l (fun i hi => hl i (List.mem_cons_of_mem _ hi)) _
      (mv_lab cs (hl s List.mem_cons_self) h)

variable [Fintype B]

theorem mvs_inj (cs : CoxeterSystem M W) {c : List B} : ∀ (l : List B), (∀ i ∈ l, i ∈ c) → ∀ a b, IsLab cs c a →
    IsLab cs c b → mvs cs l a = mvs cs l b → a = b
  | [], _, _, _, _, _, h => h
  | s :: l, hl, a, b, ha, hb, h => mv_injOn cs s ha hb (mvs_inj cs l (fun i hi => hl i (List.mem_cons_of_mem _ hi)) _ _
      (mv_lab cs (hl s List.mem_cons_self) ha) (mv_lab cs (hl s List.mem_cons_self) hb) h)

theorem cmp_prefix (cs : CoxeterSystem M W) : ∀ (l r : List B), (l ++ r).Nodup → ∀ a b, IsLab cs (l ++ r) a →
    IsLab cs (l ++ r) b → a ≠ b → (Cmp M (l ++ r) a b ↔ Cmp M (r ++ l) (mvs cs l a) (mvs cs l b))
  | [], r, _, a, b, _, _, _ => by simp [mvs]
  | s :: l, r, hn, a, b, ha, hb, hab => by
    have hn1 : (s :: (l ++ r)).Nodup := hn
    have ha1 : IsLab cs (s :: (l ++ r)) a := ha
    have hb1 : IsLab cs (s :: (l ++ r)) b := hb
    have h1 := cmp_move cs hn1 ha1 hb1 hab
    have h2 := cmp_prefix cs l (r ++ [s]) (by
      rw [← List.append_assoc, List.nodup_append_comm]; exact hn1) (mv cs s a) (mv cs s b)
      (by rw [← List.append_assoc]; exact lab_rot.1 (mv_lab cs List.mem_cons_self ha1))
      (by rw [← List.append_assoc]; exact lab_rot.1 (mv_lab cs List.mem_cons_self hb1))
      (fun h => hab (mv_injOn cs s ha1 hb1 h))
    rw [← List.append_assoc] at h2
    change Cmp M (s :: (l ++ r)) a b ↔ _
    rw [h1, h2]
    have e : r ++ [s] ++ l = r ++ s :: l := by simp
    rw [e]; rfl

theorem cls_two {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) :
    ∀ i ∈ cls χ e, ∀ j ∈ cls χ e, i ≠ j → M i j = 2 := fun i hi j hj h =>
  F16.Glue.coxeterMatrix_eq_two_of_colour_eq χ h (by rw [(mem_cls χ e i).1 hi, (mem_cls χ e j).1 hj])

theorem gr_prod (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (v : B →₀ ℝ) :
    gr cs (χ.prod e) v = v - ((cls χ e).map fun i => crd M v i • (simpleRoot i : B →₀ ℝ)).sum := by
  have h := F49.BaseApi.prod_apply16 cs χ e v
  unfold cls
  rw [Finset.sum_map_toList]
  exact h

theorem gr_cls (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (v : B →₀ ℝ) :
    gr cs (cs.wordProd (cls χ e).reverse) v = gr cs (χ.prod e) v := by
  rw [gr_list cs _ (cls_nodup χ e) (cls_two χ e), gr_prod]

theorem gr_prod_prod (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (v : B →₀ ℝ) :
    gr cs (χ.prod e) (gr cs (χ.prod e) v) = v := by
  rw [← gr_mul, F49.BaseApi.prod_mul_self16, gr_one]

/-- The label moves along one colour class are the truncated reflection `τ_e`. -/
theorem mvs_cls (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) {c : List B} (hc : IsCoxWord c)
    {a : B →₀ ℝ} (ha : IsLab cs c a) : mvs cs (cls χ e) a = F49.tauC χ e a := by
  unfold F49.tauC
  by_cases h : ∃ i, χ.colour i ≠ e ∧ a = -simpleRoot i
  · rw [ite_eq_left h]
    obtain ⟨i, hi, rfl⟩ := h
    have : ∀ l : List B, (∀ j ∈ l, χ.colour j = e) → mvs cs l (-simpleRoot i : B →₀ ℝ) = -simpleRoot i := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons s l ih =>
        intro hl
        have hne : i ≠ s := fun h => hi (h ▸ hl s List.mem_cons_self)
        change mvs cs l (mv cs s (-simpleRoot i)) = _
        rw [mv_neg_ne cs hne, ih fun j hj => hl j (List.mem_cons_of_mem _ hj)]
    exact this _ fun j hj => (mem_cls χ e j).1 hj
  · rw [ite_eq_right h]
    have key : ∀ l : List B, l.Nodup → (∀ j ∈ l, χ.colour j = e) → ∀ a, IsLab cs c a →
        (∀ i, a = -simpleRoot i → χ.colour i = e) →
          mvs cs l a = a - (l.map fun i => crd M a i • (simpleRoot i : B →₀ ℝ)).sum := by
      intro l
      induction l with
      | nil => intro _ _ a _ _; simp [mvs]
      | cons s l ih =>
        intro hn hl a ha hP
        have hn' := List.nodup_cons.1 hn
        have hse := hl s List.mem_cons_self
        have e1 : mv cs s a = gr cs (cs.simple s) a := by
          by_cases hneg : Neg a
          · obtain ⟨i, rfl⟩ := hneg
            by_cases his : i = s
            · subst his; rw [mv_neg_self, map_neg, gr_simple_self, neg_neg]
            · rw [mv_neg_ne cs his, gr_simple, crd_neg,
                crd_simple_two (F16.Glue.coxeterMatrix_eq_two_of_colour_eq χ (Ne.symm his) (hse.trans (hP i rfl).symm))]
              simp
          · exact mv_not_neg cs s hneg
        have e2 : (l.map fun i => crd M (mv cs s a) i • (simpleRoot i : B →₀ ℝ)) =
            l.map fun i => crd M a i • (simpleRoot i : B →₀ ℝ) := List.map_congr_left fun i hi => by
          have hne : i ≠ s := ne_of_mem_of_not_mem hi hn'.1
          rw [e1, crd_simple, cC_two (F16.Glue.coxeterMatrix_eq_two_of_colour_eq χ hne.symm
            (hse.trans (hl i (List.mem_cons_of_mem _ hi)).symm)), mul_zero, sub_zero]
        change mvs cs l (mv cs s a) = _
        rw [ih hn'.2 (fun j hj => hl j (List.mem_cons_of_mem _ hj)) _ (mv_lab cs (hc.2 s) ha) ?_, e2, e1, gr_simple,
          List.map_cons, List.sum_cons]
        · abel
        · intro i hi
          by_contra hcol
          have his : i ≠ s := fun h => hcol (h ▸ hse)
          have h1 := DFunLike.congr_fun hi i
          rw [e1, gr_simple_apply, ite_eq_right his, nsr_apply, ite_eq_left rfl] at h1
          rcases ha with ⟨h2, _⟩ | ⟨k, _, rfl⟩
          · have := h2.2 i; rw [h1] at this; norm_num at this
          · rw [nsr_apply] at h1
            by_cases hik : i = k
            · subst hik; exact hcol (hP i rfl)
            · rw [ite_eq_right hik] at h1; norm_num at h1
    rw [key _ (cls_nodup χ e) (fun j hj => (mem_cls χ e j).1 hj) a ha (fun i hi => by
      by_contra hcol; exact h ⟨i, hcol, hi⟩)]
    exact (gr_prod cs χ e a).symm

variable [Finite W]

theorem lab_iff_aPos (cs : CoxeterSystem M W) {c : List B} (hc : IsCoxWord c) (a : B →₀ ℝ) :
    IsLab cs c a ↔ a ∈ aPos cs := by
  rw [F16.mem_aPos]
  constructor
  · rintro (⟨h, _⟩ | ⟨i, _, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, h⟩
  · rintro (h | ⟨i, h⟩)
    · exact Or.inl ⟨h, fun i hi => absurd (hc.2 i) hi⟩
    · exact Or.inr ⟨i, hc.2 i, h⟩

/-- Compatibility at the bipartite word is invariant under the rotation `R`. -/
theorem cmp_rphi (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs)
    (hab : a ≠ b) : Cmp M (bipWord χ) (Rphi χ a) (Rphi χ b) ↔ Cmp M (bipWord χ) a b := by
  have hc := cox_bip χ
  have hR := F49.BaseApi.tau_aPos16 cs χ
  have hτ := F49.BaseApi.tau_eq16 cs χ
  have hc' : IsCoxWord (cls χ false ++ cls χ true) := ⟨by rw [List.nodup_append_comm]; exact hc.1, fun i => by
    have := hc.2 i; unfold bipWord at this; simp only [List.mem_append] at this ⊢; exact this.symm⟩
  have hRa := hR.2.mapsTo (Finset.mem_coe.2 ha)
  have hRb := hR.2.mapsTo (Finset.mem_coe.2 hb)
  have back : ∀ a ∈ aPos cs, mvs cs (cls χ false) (mvs cs (cls χ true) (Rphi χ a)) = a := fun a ha => by
    have h1 := hR.2.mapsTo (Finset.mem_coe.2 ha)
    rw [mvs_cls cs χ true hc ((lab_iff_aPos cs hc _).2 h1), hτ.2.1 a, hτ.2.2.2 true _ (hR.1 false a ha),
      mvs_cls cs χ false hc ((lab_iff_aPos cs hc _).2 (hR.1 false a ha)), hτ.2.2.2 false a ha]
  have hne : Rphi χ a ≠ Rphi χ b := fun h => hab (hR.2.injOn (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb) h)
  have la := (lab_iff_aPos cs hc _).2 hRa
  have lb := (lab_iff_aPos cs hc _).2 hRb
  have h1 := cmp_prefix cs (cls χ true) (cls χ false) hc.1 _ _ la lb hne
  have l2 : ∀ x, IsLab cs (bipWord χ) x → IsLab cs (cls χ false ++ cls χ true) (mvs cs (cls χ true) x) := fun x hx =>
    (lab_iff_aPos cs hc' _).2 ((lab_iff_aPos cs hc _).1 (mvs_lab cs _ (fun i _ => hc.2 i) x hx))
  have h2 := cmp_prefix cs (cls χ false) (cls χ true) hc'.1 _ _ (l2 _ la) (l2 _ lb)
    fun h => hne (mvs_inj cs _ (fun i _ => hc.2 i) _ _ la lb h)
  rw [back a ha, back b hb] at h2
  exact h1.trans h2

/-- **The compatibility of the library (`Compat`) is the compatibility at the bipartite word.** -/
theorem compat_iff_cmp (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a b : B →₀ ℝ} (ha : a ∈ aPos cs)
    (hb : b ∈ aPos cs) (hab : a ≠ b) : Compat χ a b ↔ Cmp M (bipWord χ) a b := by
  have it : ∀ k : ℕ, Cmp M (bipWord χ) ((Rphi χ)^[k] a) ((Rphi χ)^[k] b) ↔ Cmp M (bipWord χ) a b := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', cmp_rphi cs χ
        (F49.C1Api.iterate_mem cs χ ha k) (F49.C1Api.iterate_mem cs χ hb k)
        fun h => hab (F49.C1Api.iterate_injOn cs χ k (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb) h), ih]
  constructor
  · rintro ⟨k, i, hk, h0⟩
    rw [← it k, hk]
    refine ⟨fun j hj => by rw [← nsr_inj hj]; exact h0, fun j hj => ?_, fun h => absurd ⟨i, rfl⟩ h⟩
    rw [hj, nsr_apply] at h0
    rw [nsr_apply]
    by_cases hji : j = i
    · subst hji; simp at h0
    · rw [ite_eq_right hji]
  · intro h
    obtain ⟨k, i, hk⟩ := F49.C1Api.iterate_neg cs χ a ha
    refine ⟨k, i, hk, ?_⟩
    rw [← it k, hk] at h
    exact h.1 i rfl

theorem face_iff_gammaC (cs : CoxeterSystem M W) (χ : Bicolouring cs) (f : Finset (B →₀ ℝ)) :
    IsFace cs (bipWord χ) f ↔ f ∈ gammaC χ := by
  rw [F16.CpfApi.mem_gammaC_iff]
  have hl := lab_iff_aPos cs (cox_bip χ)
  constructor
  · intro h
    have h1 : f ⊆ aPos cs := fun a ha => (hl a).1 (h.1 a ha)
    exact ⟨h1, fun a ha b hb hab => (compat_iff_cmp cs χ (h1 ha) (h1 hb) hab).2 (h.2 a ha b hb hab)⟩
  · intro h
    exact ⟨fun a ha => (hl a).2 (h.1 ha), fun a ha b hb hab =>
      (compat_iff_cmp cs χ (h.1 ha) (h.1 hb) hab).1 (h.2 a ha b hb hab)⟩

/-- `a` is the negative of a black simple root. -/
def NegB {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : Prop := ∃ i, χ.colour i = true ∧ a = -simpleRoot i

/-- The sign on points: `-p` at the label `-α_i`, `i` black, and `p` at the other labels. -/
noncomputable def sg {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a p : B →₀ ℝ) : B →₀ ℝ := if NegB χ a then -p else p

/-- The map `J` on the vertices of `cpf cs χ`: `(a, p) ↦ (ray of a, ± p)`, with the sign `-` exactly at
`a = -α_i`, `i` black.  It is `H ∘ SR` (`J_eq`). -/
noncomputable def J (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : CPFVtx B) : CPFVtx B :=
  ⟨ray cs (bipWord χ) v.root, sg χ v.root v.pt⟩

/-- The label of a ray at the bipartite word. -/
noncomputable def labOf (cs : CoxeterSystem M W) (χ : Bicolouring cs) (x : B →₀ ℝ) : B →₀ ℝ :=
  Classical.epsilon fun a => IsLab cs (bipWord χ) a ∧ ray cs (bipWord χ) a = x

/-- The inverse of `J`. -/
noncomputable def Jinv (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : CPFVtx B) : CPFVtx B :=
  ⟨labOf cs χ v.root, sg χ (labOf cs χ v.root) v.pt⟩

theorem labOf_ray (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a : B →₀ ℝ} (ha : IsLab cs (bipWord χ) a) :
    labOf cs χ (ray cs (bipWord χ) a) = a := by
  have h := Classical.epsilon_spec (p := fun b => IsLab cs (bipWord χ) b ∧ ray cs (bipWord χ) b = ray cs (bipWord χ) a)
    ⟨a, ha, rfl⟩
  exact ray_inj cs (cox_bip χ).1 h.1 ha h.2

omit [Finite W] in
theorem sg_sg {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a p : B →₀ ℝ) : sg χ a (sg χ a p) = p := by
  unfold sg; split_ifs <;> simp

omit [Finite W] in
theorem sg_gr (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a p : B →₀ ℝ) (u : W) :
    sg χ a (gr cs u p) = gr cs u (sg χ a p) := by
  unfold sg; split_ifs <;> simp

omit [Fintype B] [Finite W] in
theorem eu_front {l r : List B} (h : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → M i j = 2) (hn : l.Nodup) (a : B →₀ ℝ) :
    ∀ i ∈ l, eu M (l ++ r) a i = a i := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons x l ih =>
    intro i hi
    have hn' := List.nodup_cons.1 hn
    simp only [List.cons_append, eu]
    by_cases hix : i = x
    · rw [ite_eq_left hix, hix]
    · have hil := (List.mem_cons.1 hi).resolve_left hix
      rw [ite_eq_right hix, ih (fun i hi j hj => h i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj)) hn'.2 i hil,
        cC_two (h x List.mem_cons_self i hi (Ne.symm hix))]
      simp

omit [Finite W] in
theorem list_sum_zero {l : List B} {k : B → ℝ} (h : ∀ i ∈ l, k i = 0) :
    (l.map fun i => k i • (simpleRoot i : B →₀ ℝ)).sum = 0 :=
  List.sum_eq_zero fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    rw [h i hi, zero_smul]

/-- The point `x_a` of the library and the ray of `a`: for a positive root `a`, `x_a = c_w c_b (ray of a)`. -/
theorem xv_pos (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a : B →₀ ℝ} (ha : a ∈ positiveRoots cs) :
    xv χ a = gr cs (χ.prod false) (gr cs (χ.prod true) (ray cs (bipWord χ) a)) := by
  have hc := cox_bip χ
  have h1 := inv_word_ray cs (bipWord χ) hc.1 a (ray cs (bipWord χ) a) (fun i hi => absurd (hc.2 i) hi)
    (fun j _ => by rw [crd_ray, mu_not_neg _ (not_neg_of_pos ha)])
  have h2 : gr cs (cs.wordProd (bipWord χ).reverse) (ray cs (bipWord χ) a) =
      gr cs (χ.prod false) (gr cs (χ.prod true) (ray cs (bipWord χ) a)) := by
    unfold bipWord
    rw [List.reverse_append, cs.wordProd_append, gr_mul, gr_cls, gr_cls]
  rw [h2] at h1
  rw [F49.BaseApi.xv_eq_iff16]
  change _ - gr cs (χ.prod true * χ.prod false) _ = a
  rw [gr_mul, gr_prod_prod, gr_prod_prod, h1]; abel

theorem prod_ray_neg_ne (cs : CoxeterSystem M W) (χ : Bicolouring cs) {i : B} {e : Bool} (hi : χ.colour i ≠ e)
    {x : B →₀ ℝ} (hx : IsWt M i x) : gr cs (χ.prod e) x = x := by
  rw [gr_prod, list_sum_zero fun j hj => ?_, sub_zero]
  rw [hx j, ite_eq_right]
  rintro rfl; exact hi ((mem_cls χ e j).1 hj)

theorem prod_ray_neg_eq (cs : CoxeterSystem M W) (χ : Bicolouring cs) {i : B} {e : Bool} (hi : χ.colour i = e)
    {x : B →₀ ℝ} (hx : IsWt M i x) : gr cs (χ.prod e) x = x - simpleRoot i := by
  have h := F49.BaseApi.prod_apply16 cs χ e x
  change gr cs (χ.prod e) x = _ at h
  rw [h, Finset.sum_eq_single i]
  · have : 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) x = 1 := by
      have := hx i; rw [ite_eq_left rfl] at this; exact this
    rw [this, one_smul]
  · intro j _ hj
    have : 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) x = 0 := by
      have := hx j; rw [ite_eq_right hj] at this; exact this
    rw [this, zero_smul]
  · intro h; exact (h (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)).elim

theorem xv_black (cs : CoxeterSystem M W) (χ : Bicolouring cs) {i : B} (hi : χ.colour i = true)
    {x : B →₀ ℝ} (hx : IsWt M i x) : xv χ (-simpleRoot i) = -x := by
  rw [F49.BaseApi.xv_eq_iff16]
  change _ - gr cs (χ.prod true * χ.prod false) _ = _
  rw [gr_mul, map_neg, map_neg, prod_ray_neg_ne cs χ (by rw [hi]; decide) hx, prod_ray_neg_eq cs χ hi hx]; abel

theorem xv_white (cs : CoxeterSystem M W) (χ : Bicolouring cs) {i : B} (hi : χ.colour i = false)
    {x : B →₀ ℝ} (hx : IsWt M i x) : xv χ (-simpleRoot i) = x - simpleRoot i := by
  rw [F49.BaseApi.xv_eq_iff16, ← prod_ray_neg_eq cs χ hi hx]
  change _ - gr cs (χ.prod true * χ.prod false) _ = _
  rw [gr_mul, gr_prod_prod, prod_ray_neg_ne cs χ (e := true) (by rw [hi]; decide) hx, prod_ray_neg_eq cs χ hi hx]; abel

/-- **The common group element.**  For a face `f` at the bipartite word there is `g ∈ W` with
`g (ray of a) = ± x_a` for every `a ∈ f`, with the sign `-` exactly at `a = -α_i`, `i` black. -/
theorem common_sheet (cs : CoxeterSystem M W) (χ : Bicolouring cs) {f : Finset (B →₀ ℝ)}
    (hf : IsFace cs (bipWord χ) f) : ∃ g : W, ∀ a ∈ f, gr cs g (ray cs (bipWord χ) a) = sg χ a (xv χ a) := by
  obtain ⟨N, hN⟩ : ∃ N, N = (cls χ true).filter fun i => decide (-simpleRoot i ∉ f) := ⟨_, rfl⟩
  have hNs : ∀ i ∈ N, i ∈ cls χ true ∧ -simpleRoot i ∉ f := fun i hi => by
    rw [hN] at hi; simpa using List.mem_filter.1 hi
  have hNn : N.Nodup := by rw [hN]; exact (cls_nodup χ true).filter _
  have hg := gr_list cs N hNn fun i hi j hj => cls_two χ true i (hNs i hi).1 j (hNs j hj).1
  refine ⟨χ.prod false * cs.wordProd N.reverse, fun a ha => ?_⟩
  rw [gr_mul, hg]
  have hnegfix : ∀ i, a = -simpleRoot i → i ∉ N →
      (N.map fun j => crd M (ray cs (bipWord χ) a) j • (simpleRoot j : B →₀ ℝ)).sum = 0 := fun i hi hiN =>
    list_sum_zero fun j hj => by
      rw [hi, ray_neg cs (bipWord χ) i j, ite_eq_right (ne_of_mem_of_not_mem hj hiN)]
  rcases hf.1 a ha with ⟨hp, _⟩ | ⟨i, _, rfl⟩
  · have hnb : ¬ NegB χ a := fun ⟨i, _, h⟩ => not_neg_of_pos hp ⟨i, h⟩
    unfold sg
    rw [ite_eq_right hnb, xv_pos cs χ hp, gr_prod cs χ true]
    congr 2
    have hz : ∀ i ∈ cls χ true, i ∉ N → crd M (ray cs (bipWord χ) a) i = 0 := fun i hi hiN => by
      have hif : -simpleRoot i ∈ f := by
        by_contra h; exact hiN (by rw [hN]; exact List.mem_filter.2 ⟨hi, by simpa using h⟩)
      have hne : (-simpleRoot i : B →₀ ℝ) ≠ a := fun h => not_neg_of_pos hp ⟨i, h.symm⟩
      rw [crd_ray, mu_not_neg _ (not_neg_of_pos hp)]
      unfold bipWord
      rw [eu_front (cls_two χ true) (cls_nodup χ true) a i hi, (hf.2 _ hif a ha hne).1 i rfl, neg_zero]
    rw [hN]
    have : ∀ l : List B, (∀ i ∈ l, i ∈ cls χ true) →
        ((l.filter fun i => decide (-simpleRoot i ∉ f)).map fun i =>
          crd M (ray cs (bipWord χ) a) i • (simpleRoot i : B →₀ ℝ)).sum =
        (l.map fun i => crd M (ray cs (bipWord χ) a) i • (simpleRoot i : B →₀ ℝ)).sum := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons x l ih =>
        intro hl
        have ih := ih fun i hi => hl i (List.mem_cons_of_mem _ hi)
        by_cases hx : -simpleRoot x ∉ f
        · rw [List.filter_cons_of_pos (by simpa using hx), List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]
        · have hxN : x ∉ N := fun h => hx (hNs x h).2
          rw [List.filter_cons_of_neg (by simpa using hx), ih, List.map_cons, List.sum_cons,
            hz x (hl x List.mem_cons_self) hxN, zero_smul, zero_add]
    exact this _ fun i hi => hi
  · have hiN : i ∉ N := fun h => (hNs i h).2 ha
    rw [hnegfix i rfl hiN, sub_zero]
    have hw := ray_neg cs (bipWord χ) i
    unfold sg
    cases hi : χ.colour i with
    | true =>
      rw [ite_eq_left ⟨i, hi, rfl⟩, xv_black cs χ hi hw, neg_neg, prod_ray_neg_ne cs χ (by rw [hi]; decide) hw]
    | false =>
      rw [ite_eq_right, xv_white cs χ hi hw, prod_ray_neg_eq cs χ hi hw]
      rintro ⟨j, hj, h⟩
      rw [← nsr_inj h, hi] at hj; exact absurd hj (by decide)

/-- The faces of the complex `cpf` of the library, with images. -/
theorem mem_cpf_image (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Finset (CPFVtx B)) :
    F ∈ cpf cs χ ↔ ∃ f ∈ gammaC χ, ∃ u : W, F = f.image fun a => (⟨a, gr cs u (xv χ a)⟩ : CPFVtx B) := by
  rw [F16.CpfApi.mem_cpf_iff]
  refine exists_congr fun f => and_congr_right fun _ => exists_congr fun u => ?_
  constructor
  · intro h; ext v; rw [h v, Finset.mem_image]
  · rintro rfl v; rw [Finset.mem_image]

/-- here in the direction `J⁻¹ : -/
theorem bip_viso (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    VIso cs (cpfSet cs (bipWord χ)) {F | F ∈ cpf cs χ} (Jinv cs χ) (J cs χ) := by
  have hc := cox_bip χ
  rw [cpfSet_eq cs hc]
  have vert : ∀ F ∈ cpf cs χ, ∀ v ∈ F, IsLab cs (bipWord χ) v.root := by
    intro F hF v hv
    obtain ⟨f, hf, u, rfl⟩ := (mem_cpf_image cs χ F).1 hF
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
    exact ((face_iff_gammaC cs χ f).2 hf).1 a ha
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro F ⟨f, z, hf, rfl⟩
    obtain ⟨g, hg⟩ := common_sheet cs χ hf
    refine (mem_cpf_image cs χ _).2 ⟨f, (face_iff_gammaC cs χ f).1 hf, z * g⁻¹, ?_⟩
    rw [Finset.image_image]
    refine Finset.image_congr fun a ha => ?_
    have ha := Finset.mem_coe.1 ha
    simp only [Function.comp, Jinv]
    rw [labOf_ray cs χ (hf.1 a ha)]
    congr 1
    rw [sg_gr, gr_mul]
    congr 1
    rw [← sg_sg χ a (xv χ a), ← hg a ha, sg_gr, gr_inv_gr]
  · rintro F hF
    obtain ⟨f, hf, u, rfl⟩ := (mem_cpf_image cs χ F).1 hF
    have hf' := (face_iff_gammaC cs χ f).2 hf
    obtain ⟨g, hg⟩ := common_sheet cs χ hf'
    refine ⟨f, u * g, hf', ?_⟩
    rw [Finset.image_image]
    refine Finset.image_congr fun a ha => ?_
    simp only [Function.comp, J]
    congr 1
    rw [sg_gr, gr_mul, hg a (Finset.mem_coe.1 ha)]
  · intro F hF v hv
    obtain ⟨a, p, ha, rfl⟩ := kSet_vertex cs hF hv
    simp only [J, Jinv]
    rw [labOf_ray cs χ ha, sg_sg]
  · intro F hF v hv
    have := vert F hF v hv
    simp only [J, Jinv]
    rw [labOf_ray cs χ this, sg_sg]
  · intro u F _ v _
    simp only [Jinv, act]
    congr 1
    exact sg_gr cs χ _ _ u

end L84F

namespace L84F

open F1 F16
open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]

/-! ### The complex as a finite set of faces -/

theorem cpfSet_finite (cs : CoxeterSystem M W) (c : List B) : (cpfSet cs c).Finite := by
  let : Fintype W := Fintype.ofFinite W
  obtain ⟨ω, hω⟩ := exists_wt cs
  obtain ⟨V, hV⟩ : ∃ V : Finset (CPFVtx B), V = (Finset.univ : Finset (W × W × B)).image
      (fun p => (⟨gr cs p.1 (ω p.2.2), gr cs p.2.1 (gr cs p.1 (ω p.2.2))⟩ : CPFVtx B)) := ⟨_, rfl⟩
  refine Set.Finite.subset (Finset.finite_toSet V.powerset) ?_
  rintro F ⟨v, z, G, _, hG, rfl⟩
  rw [Finset.mem_coe, Finset.mem_powerset]
  intro p hp
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨u, t, y, hy, rfl⟩ := (hG x hx).1
  obtain rfl := isWt_unique cs hy (hω t)
  rw [hV]
  exact Finset.mem_image.2 ⟨(u, z, t), Finset.mem_univ _, rfl⟩

noncomputable def cpfC (cs : CoxeterSystem M W) (c : List B) : Finset (Finset (CPFVtx B)) :=
  (cpfSet_finite cs c).toFinset

theorem mem_cpfC (cs : CoxeterSystem M W) (c : List B) (F : Finset (CPFVtx B)) : F ∈ cpfC cs c ↔ F ∈ cpfSet cs c :=
  Set.Finite.mem_toFinset _

theorem cpfC_isComplex (cs : CoxeterSystem M W) (c : List B) : IsComplex (cpfC cs c) := by
  unfold IsComplex
  refine ⟨?_, ?_⟩
  · rw [mem_cpfC]
    exact ⟨1, 1, ∅, sortable_one cs c, by simp, by simp⟩
  · intro s hs t hts
    rw [mem_cpfC] at hs ⊢
    obtain ⟨v, z, G, hv, hG, rfl⟩ := hs
    refine ⟨v, z, G.filter fun x => (⟨x, gr cs z x⟩ : CPFVtx B) ∈ t, hv,
      fun x hx => hG x (Finset.mem_filter.1 hx).1, ?_⟩
    ext p
    rw [Finset.mem_image]
    constructor
    · intro hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hts hp)
      exact ⟨x, Finset.mem_filter.2 ⟨hx, hp⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact (Finset.mem_filter.1 hx).2

theorem cpfC_stable (cs : CoxeterSystem M W) (c : List B) (u : W) {s : Finset (CPFVtx B)} (hs : s ∈ cpfC cs c) :
    s.image (act cs u) ∈ cpfC cs c := by
  rw [mem_cpfC] at hs ⊢
  obtain ⟨v, z, G, hv, hG, rfl⟩ := hs
  refine ⟨v, u * z, G, hv, hG, ?_⟩
  rw [Finset.image_image]
  refine Finset.image_congr fun x _ => ?_
  simp only [Function.comp, act]
  congr 1
  exact (gr_mul cs u z x).symm

def ofVIso {cs : CoxeterSystem M W} {χ : Bicolouring cs} {c : List B} {A A' : CPFVtx B → CPFVtx B}
    (h : VIso cs (cpfSet cs c) {F | F ∈ cpf cs χ} A A') : L84T.TransportDatum cs χ (cpfC cs c) where
  A := A
  A' := A'
  isComplex := cpfC_isComplex cs c
  left s hs v hv := h.left s ((mem_cpfC cs c s).1 hs) v hv
  right t ht v hv := h.right t ht v hv
  onto := by
    ext F
    rw [Finset.mem_image]
    constructor
    · intro hF
      refine ⟨F.image A', (mem_cpfC cs c _).2 (h.bwd F hF), ?_⟩
      rw [Finset.image_image]
      calc F.image (A ∘ A') = F.image id := Finset.image_congr fun v hv => h.right F hF v hv
        _ = F := Finset.image_id
    · rintro ⟨s, hs, rfl⟩
      exact h.fwd s ((mem_cpfC cs c s).1 hs)
  stable u _ hs := cpfC_stable cs c u hs
  equiv u s hs v hv := h.equiv u s ((mem_cpfC cs c s).1 hs) v hv

theorem transport_viso (cs : CoxeterSystem M W) (χ : Bicolouring cs) {c : List B} (hc : IsCoxWord c)
    {Ψ : CPFVtx B → CPFVtx B} (h : MoveChain cs c (bipWord χ) Ψ) :
    ∃ A', VIso cs (cpfSet cs c) {F | F ∈ cpf cs χ} (Jinv cs χ ∘ Ψ) A' := by
  obtain ⟨_, Ψ', hΨ⟩ := chain_viso cs h hc
  exact ⟨_, hΨ.trans (bip_viso cs χ)⟩

/-- **The transport datum of the `c`-parking complex** along a chain of moves from `c` to the bipartite word:
`A = J⁻¹ ∘ Ψ`. -/
noncomputable def datum (cs : CoxeterSystem M W) (χ : Bicolouring cs) {c : List B} (hc : IsCoxWord c)
    {Ψ : CPFVtx B → CPFVtx B} (h : MoveChain cs c (bipWord χ) Ψ) : L84T.TransportDatum cs χ (cpfC cs c) :=
  ofVIso (Classical.choose_spec (transport_viso cs χ hc h))

theorem datum_A (cs : CoxeterSystem M W) (χ : Bicolouring cs) {c : List B} (hc : IsCoxWord c)
    {Ψ : CPFVtx B → CPFVtx B} (h : MoveChain cs c (bipWord χ) Ψ) : (datum cs χ hc h).A = Jinv cs χ ∘ Ψ := rfl

theorem chain_exists (cs : CoxeterSystem M W) (χ : Bicolouring cs) {c : List B} (hc : IsCoxWord c) :
    ∃ Ψ, MoveChain cs c (bipWord χ) Ψ := exists_chain cs χ _ c hc rfl

/-- it is Cohen-Macaulay over `ℤ`, pure and shellable.  A chain exists for every `c`. -/
theorem leaf_L84 [DecidableEq B] (hirr : F16.IsIrreducible M) (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {c : List B} (hc : IsCoxWord c) :
    (∃ Ψ, MoveChain cs c (bipWord χ) Ψ) ∧
      ∀ (Ψ : CPFVtx B → CPFVtx B) (h : MoveChain cs c (bipWord χ) Ψ) (F : Refl) (w : W),
        F16.SimpIso (orbitC (cpfC cs c) (L84T.Tc (datum cs χ hc h) F w)) (Kfw cs χ F w) ∧
          IsCM (orbitC (cpfC cs c) (L84T.Tc (datum cs χ hc h) F w)) ∧
            SHL.Shellable (orbitC (cpfC cs c) (L84T.Tc (datum cs χ hc h) F w)) :=
  ⟨chain_exists cs χ hc, fun _ h F w => ⟨L84T.simpIso_transport (datum cs χ hc h) F w,
    L84T.isCM_transport hirr (datum cs χ hc h) F w⟩⟩

/-- for `F = S` every finite Coxeter system is allowed;
for `F = SR` the system is irreducible (for a reducible system the vertex map `Rx` of the library is only a formula with
`h = order of c`, and not always the map of Josuat-Verges). -/
theorem leaf_iso (cs : CoxeterSystem M W) (χ : Bicolouring cs) {c : List B} (hc : IsCoxWord c)
    {Ψ : CPFVtx B → CPFVtx B} (h : MoveChain cs c (bipWord χ) Ψ) (F : Refl)
    (_hF : F = Refl.S ∨ F16.IsIrreducible M) (w : W) :
    F16.SimpIso (orbitC (cpfC cs c) (L84T.Tc (datum cs χ hc h) F w)) (Kfw cs χ F w) :=
  L84T.simpIso_transport (datum cs χ hc h) F w

theorem chain_independent (cs : CoxeterSystem M W) (χ : Bicolouring cs) {c : List B} (hc : IsCoxWord c)
    {Ψ₁ Ψ₂ : CPFVtx B → CPFVtx B} (h₁ : MoveChain cs c (bipWord χ) Ψ₁) (h₂ : MoveChain cs c (bipWord χ) Ψ₂)
    (F : Refl) (hF : F = Refl.S ∨ F16.IsIrreducible M) (w : W) :
    F16.SimpIso (orbitC (cpfC cs c) (L84T.Tc (datum cs χ hc h₁) F w))
      (orbitC (cpfC cs c) (L84T.Tc (datum cs χ hc h₂) F w)) :=
  F16.Glue.simpIso_trans _ _ _ (leaf_iso cs χ hc h₁ F hF w)
    (F16.Glue.simpIso_symm _ _ (leaf_iso cs χ hc h₂ F hF w))

/-! ### The complex depends only on the Coxeter element -/

theorem cpfC_elt (cs : CoxeterSystem M W) {c d : List B} (hc : IsCoxWord c) (hd : IsCoxWord d)
    (h : cs.wordProd c = cs.wordProd d) : cpfC cs c = cpfC cs d := by
  have key : cpfSet cs c = cpfSet cs d := by
    rw [cpfSet_eq cs hc, cpfSet_eq cs hd]
    refine kSet_congr cs (fun a j => ?_) fun i => ⟨fun _ => hd.2 i, fun _ => hc.2 i⟩
    obtain ⟨r, hr⟩ := exists_vec cs fun j => -eu M c a j
    obtain ⟨r', hr'⟩ := exists_vec cs fun j => -eu M d a j
    have h1 := inv_word_ray cs c hc.1 a r (fun i hi => absurd (hc.2 i) hi) fun j _ => hr j
    have h2 := inv_word_ray cs d hd.1 a r' (fun i hi => absurd (hd.2 i) hi) fun j _ => hr' j
    have h3 : r - r' = 0 := by
      refine fixed_eq_zero cs c hc.1 _ (fun i hi => absurd (hc.2 i) hi) ?_
      rw [map_sub, h1, cs.wordProd_reverse, h, ← cs.wordProd_reverse, h2]; abel
    have h4 : r = r' := sub_eq_zero.1 h3
    have h5 := hr j
    rw [h4, hr' j] at h5
    linarith
  ext F; rw [mem_cpfC, mem_cpfC, key]

/-! ### The Cambrian fan: the cones cover `V`, and a point has one positive representation -/

/-- **The `c`-Cambrian cones form a complete simplicial fan** (proved, for every Coxeter word of a finite Coxeter
system).  (1) Every `x ∈ V` lies in the cone `C_c(v)` of some `c`-sortable `v`.  (2) If a point is a positive combination
of a set `G` of rays of one cone and of a set `G'` of rays of another cone, then `G = G'`. -/
theorem cambrian_fan (cs : CoxeterSystem M W) {c : List B} (hc : IsCoxWord c) :
    (∀ x : B →₀ ℝ, ∃ v, IsSortable cs c v ∧ ∀ r, 0 ≤ F16.CoxeterMatrix.geometricForm M (camRoot cs c v r) x) ∧
      ∀ (v v' : W) (G G' : Finset (B →₀ ℝ)) (t t' : (B →₀ ℝ) → ℝ), IsSortable cs c v → IsSortable cs c v' →
        (∀ x ∈ G, x ∈ camRays cs c v ∧ 0 < t x) → (∀ x ∈ G', x ∈ camRays cs c v' ∧ 0 < t' x) →
          ∑ x ∈ G, t x • x = ∑ x ∈ G', t' x • x → G = G' := by
  constructor
  · intro x
    obtain ⟨g, hg⟩ := F8.exists_mem_closedChamber cs x
    obtain ⟨v, hv, _, hpos⟩ := exists_sortable cs _ c rfl hc.1 _ g⁻¹ rfl
    rw [inv_inv] at hpos
    refine ⟨v, hv, fun r => ?_⟩
    have h1 : F16.CoxeterMatrix.geometricForm M (camRoot cs c v r) x =
        F16.CoxeterMatrix.geometricForm M (gr cs g (camRoot cs c v r)) (gr cs g x) :=
      (F16.Glue.geometricForm_geometricRepresentation cs g _ _).symm
    have h2 : 0 ≤ pr (gr cs g (camRoot cs c v r)) (crd M (gr cs g x)) :=
      Finset.sum_nonneg fun i _ => mul_nonneg ((hpos r (hc.2 r)).2 i) (mul_nonneg (by norm_num) (hg i))
    rw [pr_crd, ← h1] at h2; linarith
  · intro v v' G G' t t' hv hv' hG hG' hsum
    -- a set of rays of one cone is the set of rays of a face of labels
    have key : ∀ (v : W) (G : Finset (B →₀ ℝ)) (t : (B →₀ ℝ) → ℝ), IsSortable cs c v →
        (∀ x ∈ G, x ∈ camRays cs c v ∧ 0 < t x) → ∃ f, IsFace cs c f ∧ G = f.image (ray cs c) ∧
          (∀ a ∈ f, 0 < t (ray cs c a)) ∧ ∀ j, crd M (∑ x ∈ G, t x • x) j = pt M c f (fun a => t (ray cs c a)) j := by
      intro v G t hv hG
      have h1 : (G.image fun x => (⟨x, gr cs 1 x⟩ : CPFVtx B)) ∈ cpfSet cs c :=
        ⟨v, 1, G, hv, fun x hx => (hG x hx).1, rfl⟩
      rw [cpfSet_eq cs hc] at h1
      obtain ⟨f, z, hf, e⟩ := h1
      have hGf : G = f.image (ray cs c) := by
        have e' := congrArg (Finset.image CPFVtx.root) e
        rw [Finset.image_image, Finset.image_image] at e'
        have e1 : G.image (CPFVtx.root ∘ fun x => (⟨x, gr cs 1 x⟩ : CPFVtx B)) = G := Finset.image_id
        rw [e1] at e'; exact e'
      refine ⟨f, hf, hGf, fun a ha => (hG _ (hGf ▸ Finset.mem_image_of_mem _ ha)).2, fun j => ?_⟩
      rw [hGf, Finset.sum_image fun a ha b hb h => ray_inj cs hc.1 (hf.1 a ha) (hf.1 b hb) h]
      unfold pt crd
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, smul_eq_mul, ← crd_ray cs c a j]; unfold crd; ring
    obtain ⟨f, hf, e, ht, hp⟩ := key v G t hv hG
    obtain ⟨f', hf', e', ht', hp'⟩ := key v' G' t' hv' hG'
    have := face_unique cs _ c rfl hc.1 f f' _ _ hf hf' ht ht' fun j => by rw [← hp j, ← hp' j, hsum]
    rw [e, e', this]

end L84F

namespace L84F

open F1 F16
open scoped Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- the composite of the move maps along the letters of the word `c`. -/
noncomputable def rotMap (cs : CoxeterSystem M W) (c : List B) : CPFVtx B → CPFVtx B :=
  c.foldl (fun A s => PHI cs s ∘ A) id

theorem fold_comp (cs : CoxeterSystem M W) : ∀ (l : List B) (A : CPFVtx B → CPFVtx B),
    l.foldl (fun A s => PHI cs s ∘ A) A = rotMap cs l ∘ A
  | [], A => rfl
  | s :: l, A => by
    have h : rotMap cs (s :: l) = rotMap cs l ∘ PHI cs s := fold_comp cs l (PHI cs s ∘ id)
    rw [h, List.foldl_cons, fold_comp cs l]; rfl

theorem rotMap_cons (cs : CoxeterSystem M W) (s : B) (l : List B) : rotMap cs (s :: l) = rotMap cs l ∘ PHI cs s :=
  fold_comp cs l (PHI cs s ∘ id)

theorem rotMap_append (cs : CoxeterSystem M W) (l r : List B) : rotMap cs (l ++ r) = rotMap cs r ∘ rotMap cs l := by
  unfold rotMap; rw [List.foldl_append]; exact fold_comp cs r _

theorem wt_fixed (cs : CoxeterSystem M W) {s t : B} (hst : s ≠ t) {x : B →₀ ℝ} (hx : IsWt M t x) :
    gr cs (cs.simple s) x = x := by
  rw [gr_simple, hx s, ite_eq_right hst, zero_smul, sub_zero]

theorem PHI_comm (cs : CoxeterSystem M W) {s t : B} (h : M s t = 2) : PHI cs s ∘ PHI cs t = PHI cs t ∘ PHI cs s := by
  have hst := ne_of_two h
  have comm : ∀ x : B →₀ ℝ, gr cs (cs.simple s) (gr cs (cs.simple t) x) = gr cs (cs.simple t) (gr cs (cs.simple s) x) := by
    intro x
    rw [gr_simple cs s, crd_simple, gr_simple cs t (gr cs _ x), crd_simple, gr_simple cs t x, gr_simple cs s x,
      cC_two h, cC_two (two_symm h)]
    simp only [mul_zero, sub_zero]; abel
  have wneg : ∀ (i j : B) (x : B →₀ ℝ), IsWt M i x → ¬ IsWt M j (-x) := fun i j x hx hy => by
    have h1 := hy i
    rw [crd_neg, hx i, ite_eq_left rfl] at h1
    split_ifs at h1 <;> norm_num at h1
  have wmv : ∀ (i j : B), i ≠ j → ∀ x : B →₀ ℝ, IsWt M j (gr cs (cs.simple i) x) ↔ IsWt M j x := fun i j hij x => by
    constructor
    · intro hx
      have := wt_fixed cs hij hx
      rw [gr_ss] at this; rw [this]; exact hx
    · intro hx; rw [wt_fixed cs hij hx]; exact hx
  have wne : ∀ (x : B →₀ ℝ), IsWt M t x → ¬ IsWt M s x := fun x hx hy => by
    have := hx s; rw [hy s, ite_eq_left rfl, ite_eq_right hst] at this; norm_num at this
  funext ⟨r, p⟩
  simp only [Function.comp, PHI]
  by_cases ht : IsWt M t r
  · have hs := wne r ht
    rw [ite_eq_left ht, ite_eq_right hs]
    simp only
    rw [ite_eq_right (wneg t s r ht), wt_fixed cs hst ht, ite_eq_left ht, map_neg, wt_fixed cs hst ht]
  · by_cases hs : IsWt M s r
    · rw [ite_eq_right ht, ite_eq_left hs]
      simp only
      rw [ite_eq_right (wneg s t r hs), wt_fixed cs hst.symm hs, ite_eq_left hs, map_neg, wt_fixed cs hst.symm hs]
    · rw [ite_eq_right ht, ite_eq_right hs]
      simp only
      rw [ite_eq_right (fun h => hs ((wmv t s hst.symm r).1 h)), ite_eq_right (fun h => ht ((wmv s t hst r).1 h)), comm]

theorem chain_rot (cs : CoxeterSystem M W) {c d : List B} {A : CPFVtx B → CPFVtx B} (h : MoveChain cs c d A) :
    A ∘ rotMap cs c = rotMap cs d ∘ A := by
  induction h with
  | nil c => rfl
  | @comm l r d s t A h _ ih =>
    have e : rotMap cs (l ++ s :: t :: r) = rotMap cs (l ++ t :: s :: r) := by
      funext v
      have hp := congrFun (PHI_comm cs h) (rotMap cs l v)
      simp only [rotMap_append, rotMap_cons, Function.comp] at hp ⊢
      rw [hp]
    rw [e]; exact ih
  | @move s c d A _ ih =>
    rw [rotMap_append] at ih
    have e : rotMap cs [s] = PHI cs s := rfl
    rw [e] at ih
    funext v
    have h1 := congrFun ih (PHI cs s v)
    simp only [rotMap_cons, Function.comp] at h1 ⊢
    exact h1

variable [Fintype B] [Finite W]

/-- The sign on points along a list of moves. -/
noncomputable def sgs (cs : CoxeterSystem M W) : List B → (B →₀ ℝ) → (B →₀ ℝ) → (B →₀ ℝ)
  | [], _, p => p
  | s :: l, a, p => sgs cs l (mv cs s a) (if a = -simpleRoot s then -p else p)

theorem rot_prefix (cs : CoxeterSystem M W) : ∀ (l r : List B), IsCoxWord (l ++ r) → ∀ (a p : B →₀ ℝ),
    IsLab cs (l ++ r) a →
      rotMap cs l ⟨ray cs (l ++ r) a, p⟩ = ⟨ray cs (r ++ l) (mvs cs l a), sgs cs l a p⟩
  | [], r, _, a, p, _ => by simp [rotMap, mvs, sgs]
  | s :: l, r, hc, a, p, ha => by
    have hc1 : IsCoxWord (s :: (l ++ r)) := hc
    have ha1 : IsLab cs (s :: (l ++ r)) a := ha
    have h2 := rot_prefix cs l (r ++ [s]) (by rw [← List.append_assoc]; exact cox_rot hc1) (mv cs s a)
      (if a = -simpleRoot s then -p else p)
      (by rw [← List.append_assoc]; exact lab_rot.1 (mv_lab cs List.mem_cons_self ha1))
    rw [rotMap_cons]
    change rotMap cs l (PHI cs s ⟨ray cs (s :: (l ++ r)) a, p⟩) = _
    rw [PHI_ray cs hc1 ha1, List.append_assoc, h2]
    have e : r ++ [s] ++ l = r ++ s :: l := by simp
    rw [e]; rfl

omit [Fintype B] [Finite W] in
theorem sgs_eq (cs : CoxeterSystem M W) {c : List B} : ∀ (l : List B), l.Nodup → (∀ i ∈ l, i ∈ c) →
    ∀ a, IsLab cs c a → ∀ p, sgs cs l a p = if ∃ i ∈ l, a = -simpleRoot i then -p else p
  | [], _, _, a, _, p => by simp [sgs]
  | s :: l, hn, hl, a, ha, p => by
    have hn' := List.nodup_cons.1 hn
    have ih := sgs_eq cs l hn'.2 (fun i hi => hl i (List.mem_cons_of_mem _ hi)) _ (mv_lab cs (hl s List.mem_cons_self) ha)
    change sgs cs l (mv cs s a) _ = _
    rw [ih]
    by_cases h : a = -simpleRoot s
    · subst h
      rw [ite_eq_right, ite_eq_left rfl, ite_eq_left ⟨s, List.mem_cons_self, rfl⟩]
      rintro ⟨i, _, hi⟩
      rw [mv_neg_self] at hi; exact sr_not_neg s ⟨i, hi⟩
    · rw [ite_eq_right h]
      have e : (∃ i ∈ l, mv cs s a = -simpleRoot i) ↔ ∃ i ∈ s :: l, a = -simpleRoot i := by
        constructor
        · rintro ⟨i, hi, e⟩
          refine ⟨i, List.mem_cons_of_mem _ hi, ?_⟩
          rw [← mv_mv cs s ha, e, mv_neg_ne cs (ne_of_mem_of_not_mem hi hn'.1)]
        · rintro ⟨i, hi, rfl⟩
          have his : i ≠ s := fun e => h (e ▸ rfl)
          exact ⟨i, (List.mem_cons.1 hi).resolve_left his, mv_neg_ne cs his⟩
      simp only [e]

/-- The rotation at the bipartite word in label coordinates. -/
theorem rot_bip (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a : B →₀ ℝ} (ha : a ∈ aPos cs) (p : B →₀ ℝ) :
    rotMap cs (bipWord χ) ⟨ray cs (bipWord χ) a, p⟩ =
      ⟨ray cs (bipWord χ) (F49.tauC χ false (F49.tauC χ true a)), if Neg a then -p else p⟩ := by
  have hc := cox_bip χ
  have hc' : IsCoxWord (cls χ false ++ cls χ true) := ⟨by rw [List.nodup_append_comm]; exact hc.1, fun i => by
    have := hc.2 i; unfold bipWord at this; simp only [List.mem_append] at this ⊢; exact this.symm⟩
  have la := (lab_iff_aPos cs hc a).2 ha
  have hτ := (F49.BaseApi.tau_aPos16 cs χ).1 true a ha
  have la2 : IsLab cs (cls χ false ++ cls χ true) (F49.tauC χ true a) := (lab_iff_aPos cs hc' _).2 hτ
  have h1 := rot_prefix cs (cls χ true) (cls χ false) hc a p la
  rw [mvs_cls cs χ true hc la, sgs_eq cs _ (cls_nodup χ true) (fun i _ => hc.2 i) a la p] at h1
  have h2 := rot_prefix cs (cls χ false) (cls χ true) hc' _
    (if ∃ i ∈ cls χ true, a = -simpleRoot i then -p else p) la2
  rw [mvs_cls cs χ false hc' la2, sgs_eq cs _ (cls_nodup χ false) (fun i _ => hc'.2 i) _ la2] at h2
  have e : rotMap cs (bipWord χ) = rotMap cs (cls χ false) ∘ rotMap cs (cls χ true) := rotMap_append cs _ _
  rw [e]
  change rotMap cs (cls χ false) (rotMap cs (cls χ true) ⟨ray cs (cls χ true ++ cls χ false) a, p⟩) = _
  rw [h1, h2]
  congr 1
  simp only [mem_cls]
  -- a white `-α_i` after the black pass is `a` itself
  have e2 : (∃ i, χ.colour i = false ∧ F49.tauC χ true a = -simpleRoot i) ↔ ∃ i, χ.colour i = false ∧ a = -simpleRoot i := by
    constructor
    · rintro ⟨i, hi, h⟩
      refine ⟨i, hi, ?_⟩
      have h3 := (F49.BaseApi.tau_eq16 cs χ).2.2.2 true a ha
      rw [h] at h3
      rw [← h3]; unfold F49.tauC
      rw [ite_eq_left ⟨i, by rw [hi]; decide, rfl⟩]
    · rintro ⟨i, hi, rfl⟩
      refine ⟨i, hi, ?_⟩
      unfold F49.tauC
      rw [ite_eq_left ⟨i, by rw [hi]; decide, rfl⟩]
  simp only [e2]
  by_cases hb : ∃ i, χ.colour i = true ∧ a = -simpleRoot i
  · have hw : ¬ ∃ i, χ.colour i = false ∧ a = -simpleRoot i := by
      rintro ⟨j, hj, h⟩
      obtain ⟨i, hi, h'⟩ := hb
      rw [h'] at h; rw [nsr_inj h, hj] at hi; exact absurd hi (by decide)
    obtain ⟨i, hi, h'⟩ := hb
    rw [ite_eq_right hw, ite_eq_left ⟨i, hi, h'⟩, ite_eq_left (show Neg a from ⟨i, h'⟩)]
  · rw [ite_eq_right hb]
    by_cases hn : Neg a
    · obtain ⟨i, h⟩ := hn
      have hi : χ.colour i = false := by
        cases hh : χ.colour i with
        | false => rfl
        | true => exact absurd ⟨i, hh, h⟩ hb
      rw [ite_eq_left ⟨i, hi, h⟩, ite_eq_left (show Neg a from ⟨i, h⟩)]
    · rw [ite_eq_right hn, ite_eq_right]
      rintro ⟨i, _, h⟩; exact hn ⟨i, h⟩

theorem J_rot (hirr : F16.IsIrreducible M) (cs : CoxeterSystem M W) (χ : Bicolouring cs) {v : CPFVtx B}
    (hv : v ∈ verts (cpf cs χ)) : rotMap cs (bipWord χ) (J cs χ (Rx χ v)) = J cs χ v := by
  have ha := ((F44.Vert.mem_verts_cpf cs χ v).1 hv).1
  have hR := (F44.rx_eq cs χ (F44.OptApi.levelsL1_at cs hirr χ) v hv).1
  have hRa : Rphi χ v.root ∈ aPos cs := (F49.BaseApi.tau_aPos16 cs χ).2.mapsTo (Finset.mem_coe.2 ha)
  rw [hR]
  unfold J
  simp only
  rw [rot_bip cs χ hRa]
  have hτ := F49.BaseApi.tau_eq16 cs χ
  have e1 : F49.tauC χ false (F49.tauC χ true (Rphi χ v.root)) = v.root := by
    rw [hτ.2.1, hτ.2.2.2 true _ ((F49.BaseApi.tau_aPos16 cs χ).1 false _ ha), hτ.2.2.2 false _ ha]
  rw [e1]
  congr 1
  have hw := F44.RLift.rphi_eq_neg_white_iff cs χ ha
  have hnot := F44.RLift.not_white_and_negBlack χ (a := v.root)
  have hneg : Neg (Rphi χ v.root) ↔ NegB χ (Rphi χ v.root) ∨ ∃ i, χ.colour i = false ∧ Rphi χ v.root = -simpleRoot i := by
    constructor
    · rintro ⟨i, h⟩
      cases hh : χ.colour i with
      | true => exact Or.inl ⟨i, hh, h⟩
      | false => exact Or.inr ⟨i, hh, h⟩
    · rintro (⟨i, _, h⟩ | ⟨i, _, h⟩) <;> exact ⟨i, h⟩
  have hexcl : NegB χ (Rphi χ v.root) → ¬ ∃ i, χ.colour i = false ∧ Rphi χ v.root = -simpleRoot i := by
    rintro ⟨i, hi, h⟩ ⟨j, hj, h'⟩
    rw [h] at h'; rw [nsr_inj h', hj] at hi; exact absurd hi (by decide)
  unfold sg
  by_cases w1 : ∃ i, χ.colour i = false ∧ v.root = simpleRoot i
  · have b0 : ¬ NegB χ v.root := fun h => hnot ⟨w1, h⟩
    have w2 := hw.2 w1
    have b1 : ¬ NegB χ (Rphi χ v.root) := fun h => hexcl h w2
    rw [ite_eq_left (hneg.2 (Or.inr w2)), ite_eq_right b1, ite_eq_left (Or.inl w1), ite_eq_right b0, neg_neg]
  · have w2 : ¬ ∃ i, χ.colour i = false ∧ Rphi χ v.root = -simpleRoot i := fun h => w1 (hw.1 h)
    by_cases b0 : ∃ i, χ.colour i = true ∧ v.root = -simpleRoot i
    · rw [ite_eq_left (show _ ∨ _ from Or.inr b0), ite_eq_left (show NegB χ v.root from b0)]
      by_cases b1 : NegB χ (Rphi χ v.root)
      · rw [ite_eq_left (hneg.2 (Or.inl b1)), ite_eq_left b1, neg_neg]
      · rw [ite_eq_right (fun h => (hneg.1 h).elim b1 w2), ite_eq_right b1]
    · rw [ite_eq_right (show ¬ (_ ∨ _) from fun h => h.elim w1 b0), ite_eq_right (show ¬ NegB χ v.root from b0)]
      by_cases b1 : NegB χ (Rphi χ v.root)
      · rw [ite_eq_left (hneg.2 (Or.inl b1)), ite_eq_left b1, neg_neg]
      · rw [ite_eq_right (fun h => (hneg.1 h).elim b1 w2), ite_eq_right b1]

/-- **`J = H ∘ SR`.** For `W` irreducible and every vertex `v` of `cpf cs χ`, with `(a, p) = SR(v)`:
`J v = (-c_w x_a, -p)`. -/
theorem J_eq (hirr : F16.IsIrreducible M) (cs : CoxeterSystem M W) (χ : Bicolouring cs) {v : CPFVtx B}
    (hv : v ∈ verts (cpf cs χ)) :
    J cs χ v = ⟨-gr cs (χ.prod false) (xv χ (SRx χ v).root), -(SRx χ v).pt⟩ := by
  have ha := ((F44.Vert.mem_verts_cpf cs χ v).1 hv).1
  have hS := (F44.rx_eq cs χ (F44.OptApi.levelsL1_at cs hirr χ) v hv).2
  have hτ := F49.BaseApi.tau_eq16 cs χ
  rw [hS]
  simp only [J]
  rw [hτ.2.2.1 _ ha]
  congr 1
  · rcases (F16.mem_aPos cs _).1 ha with hp | ⟨i, hi⟩
    · have e : F49.tauC χ false v.root = gr cs (χ.prod false) v.root := by
        unfold F49.tauC; rw [ite_eq_right]
        rintro ⟨i, _, h⟩; exact not_neg_of_pos hp ⟨i, h⟩
      have hx := xv_pos cs χ hp
      have hx2 := (F49.BaseApi.xv_eq_iff16 cs χ v.root _).1 rfl
      change xv χ v.root - gr cs (χ.prod true * χ.prod false) (xv χ v.root) = v.root at hx2
      have e3 : xv χ (gr cs (χ.prod false) v.root) = -gr cs (χ.prod false) (ray cs (bipWord χ) v.root) := by
        rw [F49.BaseApi.xv_eq_iff16]
        change _ - gr cs (χ.prod true * χ.prod false) _ = _
        rw [gr_mul, map_neg, map_neg, gr_prod_prod]
        conv_rhs => rw [← hx2, map_sub, gr_mul]
        rw [hx, gr_prod_prod, gr_prod_prod]; abel
      rw [e, e3, map_neg, gr_prod_prod, neg_neg]
    · rw [hi]
      have hwt := ray_neg cs (bipWord χ) i
      cases hc : χ.colour i with
      | true =>
        have e : F49.tauC χ false (-simpleRoot i) = -simpleRoot i := by
          unfold F49.tauC; rw [ite_eq_left ⟨i, by rw [hc]; decide, rfl⟩]
        rw [e, xv_black cs χ hc hwt, map_neg, neg_neg, prod_ray_neg_ne cs χ (by rw [hc]; decide) hwt]
      | false =>
        have e : F49.tauC χ false (-simpleRoot i) = simpleRoot i := by
          unfold F49.tauC; rw [ite_eq_right]
          · exact F20.TauApi.TauInt.prod_neg_simpleRoot_self cs (F20.Glue.ofF16 χ) hc
          · rintro ⟨j, hj, h⟩; rw [← nsr_inj h] at hj; exact hj hc
        have e2 : xv χ (simpleRoot i) = -(ray cs (bipWord χ) (-simpleRoot i) - simpleRoot i) := by
          rw [← xv_white cs χ hc hwt, F44.Orth.xv_neg cs χ, neg_neg]
        rw [e, e2, ← prod_ray_neg_eq cs χ hc hwt, map_neg, neg_neg, gr_prod_prod]
  · unfold sg
    by_cases h : ∃ i, χ.colour i = true ∧ v.root = -simpleRoot i
    · rw [ite_eq_left h, ite_eq_left (show NegB χ v.root from h)]
    · rw [ite_eq_right h, ite_eq_right (show ¬ NegB χ v.root from h), neg_neg]

theorem datum_rot (hirr : F16.IsIrreducible M) (cs : CoxeterSystem M W) (χ : Bicolouring cs) {c : List B}
    (hc : IsCoxWord c) {Ψ : CPFVtx B → CPFVtx B} (h : MoveChain cs c (bipWord χ) Ψ) :
    ∀ s ∈ cpfC cs c, ∀ v ∈ s, Rx χ ((datum cs χ hc h).A (rotMap cs c v)) = (datum cs χ hc h).A v := by
  intro s hs v hv
  obtain ⟨D, hD⟩ : ∃ D, D = datum cs χ hc h := ⟨_, rfl⟩
  have hx : D.A v ∈ verts (cpf cs χ) := F44.Vert.mem_verts_of_mem_face cs χ (D.image_mem hs) (Finset.mem_image_of_mem _ hv)
  have hL := F44.OptApi.levelsL1_at cs hirr χ
  have hSS := F44.JvS.jvS_amb cs hirr χ
  have hRR := F44.JvSR.jvSR_amb cs hirr χ hL
  -- `y` with `R y = A v`
  obtain ⟨x, hxd⟩ : ∃ x, x = D.A v := ⟨_, rfl⟩
  rw [← hxd] at hx
  have hvS : ∀ F : Refl, ∀ y ∈ verts (cpf cs χ), Fx χ F y ∈ verts (cpf cs χ) := fun F y hy =>
    (F18.JoinApi.mem_verts_iff _ _).2 (L84T.fxPreserves cs χ F y ((F18.JoinApi.mem_verts_iff _ _).1 hy))
  obtain ⟨y, hy⟩ : ∃ y, y = SRx χ (Sx χ x) := ⟨_, rfl⟩
  have hSx : Sx χ x ∈ verts (cpf cs χ) := hvS Refl.S x hx
  have hyv : y ∈ verts (cpf cs χ) := hy ▸ hvS Refl.SR _ hSx
  have hRy : Rx χ y ∈ verts (cpf cs χ) := by
    have h1 := ((F44.Vert.mem_verts_cpf cs χ y).1 hyv).1
    exact F44.Vert.mk_mem_verts cs χ ((F49.BaseApi.tau_aPos16 cs χ).2.mapsTo (Finset.mem_coe.2 h1)) _
  have hR : Rx χ y = x := by
    have h1 : Sx χ (Rx χ y) = Sx χ x := by
      change SRx χ y = _
      rw [hy]; exact hRR.2.2 _ hSx
    have h2 : Sx χ (Sx χ (Rx χ y)) = Rx χ y := hSS.2.2 _ hRy
    rw [← h2, h1]; exact hSS.2.2 _ hx
  have hJ := J_rot hirr cs χ hyv
  rw [hR] at hJ
  -- `Ψ v = J x`
  obtain ⟨_, Ψ', hΨ⟩ := chain_viso cs h hc
  have hΨv : s.image Ψ ∈ cpfSet cs (bipWord χ) := hΨ.fwd s ((mem_cpfC cs c s).1 hs)
  have e1 : Ψ v = J cs χ x := by
    rw [hxd, hD, datum_A]
    exact ((bip_viso cs χ).left _ hΨv _ (Finset.mem_image_of_mem _ hv)).symm
  have e2 : Ψ (rotMap cs c v) = rotMap cs (bipWord χ) (Ψ v) := congrFun (chain_rot cs h) v
  have e3 : D.A (rotMap cs c v) = y := by
    rw [hD, datum_A]
    change Jinv cs χ (Ψ (rotMap cs c v)) = y
    rw [e2, e1, hJ]
    have hyF := (F18.JoinApi.mem_verts_iff _ _).1 hyv
    exact (bip_viso cs χ).right {y} hyF y (Finset.mem_singleton_self y)
  rw [← hD, e3, hR, hxd]

end L84F
