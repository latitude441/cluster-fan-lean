/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsRd.Tw25main.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXTW25

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace fold_existsAux

open F16
variable (Q : CoxFactor) (δ : Equiv.Perm Q.B)

abbrev labelSet (i : Q.B) : Finset Q.B := {i, δ i}

abbrev Index := ↥(Finset.univ.image (labelSet Q δ))

def label (i : Q.B) : Index Q δ := ⟨labelSet Q δ i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

variable {Q δ}

theorem has_rep (b : Index Q δ) : ∃ i, labelSet Q δ i = b.val := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp b.property
  exact ⟨i, hi⟩

noncomputable def rep (b : Index Q δ) : Q.B := Classical.choose (has_rep b)

theorem rep_eq (b : Index Q δ) : labelSet Q δ (rep b) = b.val := Classical.choose_spec (has_rep b)

theorem mem_rep (b : Index Q δ) : rep b ∈ b.val := by
  rw [← rep_eq b]; exact Finset.mem_insert_self _ _

theorem invol (h2 : δ * δ = 1) (i : Q.B) : δ (δ i) = i := DFunLike.congr_fun (show δ * δ = 1 from h2) i

theorem label_eq (h2 : δ * δ = 1) (b : Index Q δ) {i : Q.B} (hi : i ∈ b.val) :
    labelSet Q δ i = b.val := by
  obtain ⟨j, e⟩ := has_rep b
  rw [← e] at hi ⊢
  simp only [labelSet, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · rfl
  · simp only [labelSet, invol h2, Finset.pair_comm]

theorem labels (h2 : δ * δ = 1) (b : Index Q δ) (i : Q.B) : i ∈ b.val ↔ label Q δ i = b := by
  constructor
  · intro h; exact Subtype.ext (label_eq h2 b h)
  · rintro rfl; exact Finset.mem_insert_self _ _

theorem colours (hδ : IsColDiag Q δ) (b : Index Q δ) {i : Q.B} (hi : i ∈ b.val) :
    Q.chi.colour (rep b) = Q.chi.colour i := by
  rw [← rep_eq b] at hi
  simp only [labelSet, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with e | e <;> rw [e]
  exact (hδ.2 _).symm

noncomputable def weight (b : Index Q δ) : ℝ := (Real.sqrt (b.val.card : ℝ))⁻¹

theorem weight_pos (b : Index Q δ) : 0 < weight b := by
  have hp : 0 < (b.val.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨_, mem_rep b⟩
  unfold weight
  positivity

noncomputable def root (b : Index Q δ) : Q.B →₀ ℝ := weight b • ∑ i ∈ b.val, F16.simpleRoot i

noncomputable def liftV (Q : CoxFactor) (δ : Equiv.Perm Q.B) := Finsupp.linearCombination ℝ (@root Q δ)

theorem lift_simple (b : Index Q δ) : liftV Q δ (F16.simpleRoot b) = root b := by
  simp [liftV, F16.simpleRoot]

theorem root_eval (b : Index Q δ) (i : Q.B) : root b i = if i ∈ b.val then weight b else 0 := by
  classical
  simp [root, Finsupp.smul_apply, Finsupp.finsetSum_apply, F16.simpleRoot, Finsupp.single_apply]

theorem lift_eval (h2 : δ * δ = 1) (v : Index Q δ →₀ ℝ) (i : Q.B) :
    liftV Q δ v i = v (label Q δ i) * weight (label Q δ i) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg, add_mul]
  | single b r =>
    simp only [liftV, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul, root_eval,
      labels h2, Finsupp.single_apply]
    by_cases e : label Q δ i = b
    · simp [e]
    · simp [e, Ne.symm e]

theorem lift_inj (h2 : δ * δ = 1) : Function.Injective (liftV Q δ) := by
  intro x y h
  ext b
  have he := DFunLike.congr_fun h (rep b)
  rw [lift_eval h2, lift_eval h2, (labels h2 b _).1 (mem_rep b)] at he
  exact mul_right_cancel₀ (weight_pos b).ne' he

theorem label_delta (h2 : δ * δ = 1) (i : Q.B) : label Q δ (δ i) = label Q δ i := by
  apply Subtype.ext
  change {δ i, δ (δ i)} = {i, δ i}
  rw [invol h2, Finset.pair_comm]

theorem fixed_iff (y : Q.B →₀ ℝ) : dV δ y = y ↔ ∀ i, y (δ i) = y i := by
  change Finsupp.mapDomain δ y = y ↔ _
  rw [← HXT488Aux.thetaV_eq_mapDomain]
  constructor
  · intro h i; rw [← F20.Glue.thetaV_apply δ y i, h]
  · intro h; ext j; obtain ⟨i, rfl⟩ := δ.surjective j
    rw [F20.Glue.thetaV_apply, h]

theorem lift_range (h2 : δ * δ = 1) (y : Q.B →₀ ℝ) : y ∈ LinearMap.range (liftV Q δ) ↔ dV δ y = y := by
  classical
  rw [fixed_iff]
  constructor
  · rintro ⟨v, rfl⟩ i; simp only [lift_eval h2, label_delta h2]
  · intro hy
    refine ⟨Finsupp.equivFunOnFinite.symm (fun b => y (rep b) / weight b), ?_⟩
    ext i
    rw [lift_eval h2]
    change y (rep (label Q δ i)) / weight _ * weight _ = y i
    rw [div_mul_cancel₀ _ (weight_pos _).ne']
    have hm := mem_rep (label Q δ i)
    change rep (label Q δ i) ∈ ({i, δ i} : Finset _) at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h <;> rw [h]
    exact hy i

private noncomputable abbrev form (Q : CoxFactor) := F16.CoxeterMatrix.geometricForm Q.M

theorem form_delta (hδ : IsColDiag Q δ) (i : Q.B) (v : Q.B →₀ ℝ) :
    form Q (simpleRoot (δ i)) (F20.thetaV δ v) = form Q (simpleRoot i) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single j r =>
    have e : (Finsupp.single j r : Q.B →₀ ℝ) = r • simpleRoot j := by simp [simpleRoot]
    rw [e, map_smul, show F20.thetaV δ (simpleRoot j) = simpleRoot (δ j) from
      F20.Glue.thetaV_simpleRoot δ j, map_smul, map_smul]
    simp only [form, F16.Glue.geometricForm_simpleRoot_simpleRoot, hδ.1 i j]

theorem sig_mul (Q : CoxFactor) (g h : Q.G) (y : Q.B →₀ ℝ) :
    sig Q (g * h) y = sig Q g (sig Q h y) := by simp [sig, Module.End.mul_apply]

theorem sig_one (y : Q.B →₀ ℝ) : sig Q 1 y = y := by simp [sig]

theorem delta_simple (hδ : IsColDiag Q δ) (i : Q.B) (v : Q.B →₀ ℝ) :
    F20.thetaV δ (sig Q (Q.cs.simple i) v) = sig Q (Q.cs.simple (δ i)) (F20.thetaV δ v) := by
  simp only [sig, F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul]
  rw [← form_delta hδ i v]
  change _ - _ • (F20.thetaV δ (F20.simpleRoot i)) = _
  rw [F20.Glue.thetaV_simpleRoot]
  rfl

def Commutes (δ : Equiv.Perm Q.B) (g : Q.G) :=
  ∀ v : Q.B →₀ ℝ, F20.thetaV δ (sig Q g v) = sig Q g (F20.thetaV δ v)

theorem comm_mul {g h : Q.G} (hg : Commutes δ g) (hh : Commutes δ h) : Commutes δ (g * h) := by
  intro v; rw [sig_mul, hg, hh, sig_mul]

theorem comm_inv {g : Q.G} (hg : Commutes δ g) : Commutes δ g⁻¹ := by
  intro v
  apply F16.Glue.geometricRepresentation_apply_injective Q.cs g
  change sig Q g _ = sig Q g _
  rw [← hg, ← sig_mul, ← sig_mul, mul_inv_cancel, sig_one, sig_one]

noncomputable def genAt (Q : CoxFactor) (δ : Equiv.Perm Q.B) (i : Q.B) : Q.G :=
  if δ i = i then Q.cs.simple i else Q.cs.simple i * Q.cs.simple (δ i)

noncomputable def gen (b : Index Q δ) := genAt Q δ (rep b)

theorem gen_eq (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (b : Index Q δ) {i : Q.B} (hi : i ∈ b.val) :
    gen b = genAt Q δ i := by
  rw [← rep_eq b] at hi
  simp only [labelSet, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | e
  · rfl
  · rw [e]; unfold gen genAt; rw [invol h2]
    by_cases h : δ (rep b) = rep b
    · simp [h]
    · simp only [h, Ne.symm h, ite_false]
      exact Q.chi.comm _ _ (hδ.2 _).symm

theorem comm_genAt (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (i : Q.B) : Commutes δ (genAt Q δ i) := by
  intro v; unfold genAt
  split_ifs with e
  · rw [delta_simple hδ, e]
  · rw [sig_mul, delta_simple hδ, delta_simple hδ, invol h2, ← sig_mul]
    rw [(Q.chi.comm i (δ i) (hδ.2 i).symm).eq]

theorem gen_sq (hδ : IsColDiag Q δ) (i : Q.B) : genAt Q δ i * genAt Q δ i = 1 := by
  unfold genAt; split_ifs
  · exact Q.cs.simple_mul_simple_self _
  · rw [← pow_two, (Q.chi.comm i (δ i) (hδ.2 i).symm).mul_pow, pow_two, pow_two,
      Q.cs.simple_mul_simple_self, Q.cs.simple_mul_simple_self, one_mul]

theorem cross_zero (hδ : IsColDiag Q δ) {i : Q.B} (h : δ i ≠ i) :
    form Q (simpleRoot i) (simpleRoot (δ i)) = 0 :=
  F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi (Ne.symm h) (hδ.2 _).symm

theorem root_single (b : Index Q δ) {i : Q.B} (hb : b.val = {i}) : root b = simpleRoot i := by
  simp [root, weight, hb]

theorem root_pair (b : Index Q δ) {i j : Q.B} (hb : b.val = {i,j}) (hne : i ≠ j) :
    root b = (Real.sqrt 2)⁻¹ • (simpleRoot i + simpleRoot j) := by
  simp [root, weight, hb, hne]

theorem norm_root (hδ : IsColDiag Q δ) (b : Index Q δ) : form Q (root b) (root b) = 1 := by
  let i := rep b
  have he : b.val = {i, δ i} := (rep_eq b).symm
  by_cases h : δ i = i
  · rw [h, Finset.pair_eq_singleton] at he
    rw [root_single b he]; exact F16.Glue.geometricForm_simpleRoot_self _
  · rw [root_pair b he (Ne.symm h)]
    have hcross := cross_zero hδ h
    have hcross' := (F16.Glue.geometricForm_comm (M := Q.M) (simpleRoot (δ i)) (simpleRoot i)).trans hcross
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, map_add, LinearMap.add_apply,
      hcross, hcross', form, F16.Glue.geometricForm_simpleRoot_self]
    ring_nf
    norm_num [pow_two, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem gen_reflect (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (b : Index Q δ) (v : Q.B →₀ ℝ)
    (hv : F20.thetaV δ v = v) :
    sig Q (gen b) v = v - (2 * form Q (root b) v) • root b := by
  let i := rep b
  have he : b.val = {i, δ i} := (rep_eq b).symm
  change sig Q (genAt Q δ i) v = _
  unfold genAt
  split_ifs with h
  · rw [h, Finset.pair_eq_singleton] at he
    rw [root_single b he]; exact F16.Glue.geometricRepresentation_simple_apply _ _ _
  · rw [sig_mul, root_pair b he (Ne.symm h)]
    have hp : form Q (simpleRoot (δ i)) v = form Q (simpleRoot i) v := by
      simpa only [hv] using form_delta hδ i v
    simp only [sig, F16.Glue.geometricRepresentation_simple_apply, map_sub,
      map_smul, LinearMap.smul_apply, smul_eq_mul, map_add, LinearMap.add_apply, hp, cross_zero hδ h,
      mul_zero, smul_smul, smul_add]
    have hs : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1/2 : ℝ) := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]; ring
    match_scalars <;> first | ring1 | (simp only [form] at *; linear_combination (4 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) v) * hs)

theorem theta_root (i : Q.B) : F20.thetaV δ (F16.simpleRoot i) = F16.simpleRoot (δ i) :=
  F20.Glue.thetaV_simpleRoot δ i

theorem theta_nonpos {y : Q.B →₀ ℝ} (h : ∀ j, y j ≤ 0) (j : Q.B) : F20.thetaV δ y j ≤ 0 := by
  obtain ⟨k,rfl⟩ := δ.surjective j
  rw [F20.Glue.thetaV_apply]; exact h k

theorem descent {g : Q.G} (hg : g ≠ 1) : ∃ i, Q.cs.length (g * Q.cs.simple i) < Q.cs.length g := by
  obtain ⟨l,hr,he⟩ := Q.cs.exists_isReduced g
  induction l using List.reverseRecOn with
  | nil => simp_all
  | append_singleton l i ih =>
    refine ⟨i, ?_⟩
    have red : Q.cs.length (Q.cs.wordProd (l ++ [i])) = (l ++ [i]).length := by exact hr
    rw [he, Q.cs.wordProd_append, Q.cs.wordProd_singleton, mul_assoc, Q.cs.simple_mul_simple_self, mul_one]
    rw [Q.cs.wordProd_append, Q.cs.wordProd_singleton, List.length_append] at red
    have le : Q.cs.length (Q.cs.wordProd l) ≤ l.length := Q.cs.length_wordProd_le l
    simp only [List.length_singleton] at red
    omega

theorem neg_desc {g : Q.G} {i : Q.B} (hn : ∀ j, sig Q g (simpleRoot i) j ≤ 0) :
    Q.cs.length (g * Q.cs.simple i) < Q.cs.length g := by
  by_contra! h
  have hp := F16.Glue.nonneg_of_length_lt Q.cs g i (lt_of_le_of_ne h (Q.cs.length_mul_simple_ne g i).symm)
  have hz : sig Q g (simpleRoot i) = 0 := by ext j; exact le_antisymm (hn j) (hp j)
  exact F16.Glue.simpleRoot_ne_zero i
    (F16.Glue.geometricRepresentation_apply_injective Q.cs g (hz.trans (map_zero _).symm))

theorem orbit_descent (hδ : IsColDiag Q δ) {g : Q.G} (hg : Commutes δ g) {i : Q.B}
    (hd : Q.cs.length (g * Q.cs.simple i) < Q.cs.length g) :
    Q.cs.length (g * genAt Q δ i) < Q.cs.length g := by
  unfold genAt
  split_ifs with e
  · exact hd
  · rw [← mul_assoc]
    apply lt_trans _ hd
    apply neg_desc
    have n : ∀ j, sig Q g (simpleRoot i) j ≤ 0 := F20.Glue.nonpos_of_length_gt Q.cs g i hd
    have neg := fun j => theta_nonpos (δ := δ) n j
    rw [hg, theta_root] at neg
    have s : sig Q (Q.cs.simple i) (simpleRoot (δ i)) = simpleRoot (δ i) := by
      rw [sig, F16.Glue.geometricRepresentation_simple_apply, cross_zero hδ e]; simp
    simpa only [sig_mul, s] using neg

/-- A descent sends every simple root in its diagram orbit to a nonpositive root.
The corresponding positive orbit sum therefore detects any nonidentity element. -/
theorem fixed_faithful (h2 : δ * δ = 1) {g : Q.G} (hg : Commutes δ g)
    (fix : ∀ v, sig Q g (liftV Q δ v) = liftV Q δ v) : g = 1 := by
  by_contra h
  obtain ⟨i,hd⟩ := descent h
  have n : ∀ j, sig Q g (simpleRoot i) j ≤ 0 := F20.Glue.nonpos_of_length_gt Q.cs g i hd
  have n' := fun j => theta_nonpos (δ := δ) n j
  rw [hg, theta_root] at n'
  let b := label Q δ i
  have f := fix (simpleRoot b)
  rw [lift_simple] at f
  have m : i ∈ b.val := Finset.mem_insert_self _ _
  have fp := DFunLike.congr_fun f i
  rw [root_eval, ite_eq_left m] at fp
  have nonpos : sig Q g (root b) i ≤ 0 := by
    unfold root
    rw [map_smul, map_sum, Finsupp.smul_apply, Finsupp.finsetSum_apply, smul_eq_mul]
    apply mul_nonpos_of_nonneg_of_nonpos (weight_pos b).le
    apply Finset.sum_nonpos
    intro j hj
    change j ∈ ({i, δ i} : Finset _) at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact n _
    · exact n' _
  exact (weight_pos b).not_ge (fp ▸ nonpos)

private noncomputable abbrev cosine (n : ℕ) := Real.cos (Real.pi / (n : ℝ))

private theorem cosine_two : cosine 2 = 0 := by norm_num [cosine, Real.cos_pi_div_two]
private theorem cosine_three : cosine 3 = 1 / 2 := by norm_num [cosine, Real.cos_pi_div_three]
private theorem cosine_four : cosine 4 = Real.sqrt 2 / 2 := by norm_num [cosine, Real.cos_pi_div_four]

private theorem cosine_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : cosine m ≤ cosine n := by
  have hp : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hle : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have h1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
  · exact div_le_self Real.pi_pos.le h1
  · exact div_le_div_of_nonneg_left Real.pi_pos.le hp hle

private theorem cosine_large {n : ℕ} (h1 : n ≠ 1) (h2 : n ≠ 2) : 1/2 ≤ cosine n := by
  by_cases h0 : n = 0
  · subst n; norm_num [cosine]
  · rw [← cosine_three]; apply cosine_mono <;> omega

private theorem cosine_larger {n : ℕ} (h1 : n ≠ 1) (h2 : n ≠ 2) (h3 : n ≠ 3) :
    Real.sqrt 2 / 2 ≤ cosine n := by
  by_cases h0 : n = 0
  · subst n; norm_num [cosine]; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  · rw [← cosine_four]; apply cosine_mono <;> omega

private theorem disj_index (h2 : δ * δ = 1) {b c : Index Q δ} (hne : b ≠ c) {i j : Q.B}
    (hi : i ∈ b.val) (hj : j ∈ c.val) : i ≠ j := by
  rintro rfl; exact hne (((labels h2 b i).mp hi).symm.trans ((labels h2 c i).mp hj))

private theorem gram_gt (hδ : IsColDiag Q δ) (b c : Index Q δ) : -1 < form Q (root b) (root c) := by
  have hne : root b + root c ≠ 0 := by
    intro h
    have e := DFunLike.congr_fun h (rep b)
    rw [Finsupp.add_apply, root_eval, ite_eq_left (mem_rep b), root_eval] at e
    change weight b + _ = 0 at e
    split_ifs at e <;> linarith [weight_pos b, weight_pos c]
  have e := F16.Glue.geometricForm_pos Q.cs _ hne
  change 0 < form Q _ _ at e
  simp only [map_add, LinearMap.add_apply, norm_root hδ,
    F16.Glue.geometricForm_comm (M := Q.M) (root c) (root b)] at e
  linarith

private theorem delta_gram (hδ : IsColDiag Q δ) (i j : Q.B) :
    form Q (simpleRoot (δ i)) (simpleRoot (δ j)) = form Q (simpleRoot i) (simpleRoot j) := by
  simpa only [theta_root] using form_delta hδ i (simpleRoot j)

private theorem mixed_gram (hδ : IsColDiag Q δ) {b c : Index Q δ} {i j : Q.B} (hb : b.val = {i, δ i})
    (hc : c.val = {j}) (hi : δ i ≠ i) (hj : δ j = j) :
    form Q (root b) (root c) = -(Real.sqrt 2 * cosine (Q.M i j)) := by
  have cross := delta_gram hδ i j
  rw [hj] at cross
  rw [root_pair b hb (Ne.symm hi), root_single c hc, map_smul, LinearMap.smul_apply,
    smul_eq_mul, map_add, LinearMap.add_apply, cross, form, F16.Glue.geometricForm_simpleRoot_simpleRoot]
  change _ = -(Real.sqrt 2 * Real.cos _)
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

private theorem double_gram (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) {b c : Index Q δ} {i j : Q.B}
    (hb : b.val = {i, δ i}) (hc : c.val = {j, δ j}) (hi : δ i ≠ i) (hj : δ j ≠ j) :
    form Q (root b) (root c) = -(cosine (Q.M i j) + cosine (Q.M i (δ j))) := by
  have cross := delta_gram hδ i (δ j)
  rw [invol h2] at cross
  rw [root_pair b hb (Ne.symm hi), root_pair c hc (Ne.symm hj)]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, map_add, LinearMap.add_apply,
    cross, delta_gram hδ i j, form, F16.Glue.geometricForm_simpleRoot_simpleRoot, cosine]
  field_simp
  ring_nf
  norm_num

private def angleExists (z : ℝ) := ∃ n : ℕ, n ≠ 1 ∧ z = -cosine n

private theorem mixed_angle {z : ℝ} {n : ℕ} (hn : n ≠ 1) (hz : -1 < z)
    (he : z = -(Real.sqrt 2 * cosine n)) : angleExists z := by
  by_cases h2 : n = 2
  · refine ⟨2, by decide, ?_⟩; simp [he, h2, cosine_two]
  by_cases h3 : n = 3
  · refine ⟨4, by decide, ?_⟩; rw [he, h3, cosine_three, cosine_four]; ring
  have low := mul_le_mul_of_nonneg_left (cosine_larger hn h2 h3) (Real.sqrt_nonneg 2)
  exfalso
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

private theorem double_angle {z : ℝ} {m n : ℕ} (hm : m ≠ 1) (hn : n ≠ 1) (hz : -1 < z)
    (he : z = -(cosine m + cosine n)) : angleExists z := by
  by_cases h : m = 2
  · exact ⟨n, hn, by simpa [h, cosine_two] using he⟩
  by_cases h' : n = 2
  · exact ⟨m, hm, by simpa [h', cosine_two] using he⟩
  exfalso; linarith [cosine_large hm h, cosine_large hn h']

/-- For a pair of two-element orbits the negative Gram entry is a sum of two cosines.
Positive definiteness forces one to vanish. For a mixed pair the only nonzero
possibility comes from an edge of order three and gives folded order four. -/
private theorem angles (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (b c : Index Q δ) (hne : b ≠ c) :
    angleExists (form Q (root b) (root c)) := by
  let i := rep b
  let j := rep c
  have hb : b.val = {i, δ i} := (rep_eq b).symm
  have hc : c.val = {j, δ j} := (rep_eq c).symm
  have hn := Q.M.off_diagonal i j (disj_index h2 hne (mem_rep b) (mem_rep c))
  have bound := gram_gt hδ b c
  by_cases hi : δ i = i <;> by_cases hj : δ j = j
  · rw [hi, Finset.pair_eq_singleton] at hb
    rw [hj, Finset.pair_eq_singleton] at hc
    exact ⟨Q.M i j, hn, by rw [root_single b hb, root_single c hc]; exact F16.Glue.geometricForm_simpleRoot_simpleRoot _ _⟩
  · rw [hi, Finset.pair_eq_singleton] at hb
    rw [F16.Glue.geometricForm_comm (M := Q.M) (root b) (root c)]
    exact mixed_angle (Q.M.off_diagonal j i (disj_index h2 (Ne.symm hne) (mem_rep c) (mem_rep b)))
      (gram_gt hδ c b) (mixed_gram hδ hc hb hj hi)
  · rw [hj, Finset.pair_eq_singleton] at hc
    exact mixed_angle hn bound (mixed_gram hδ hb hc hi hj)
  · have hjm : δ j ∈ c.val := by rw [hc]; simp
    exact double_angle hn (Q.M.off_diagonal _ _ (disj_index h2 hne (mem_rep b) hjm)) bound
      (double_gram hδ h2 hb hc hi hj)

private noncomputable def entry (z : ℝ) : ℕ := open Classical in
  if h : angleExists z then Classical.choose h else 1

private theorem entry_spec {z : ℝ} (hz : angleExists z) : entry z ≠ 1 ∧ z = -cosine (entry z) := by
  simpa only [entry, dite_eq_left hz] using Classical.choose_spec hz

noncomputable def mat (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) : CoxeterMatrix (Index Q δ) where
  M b c := if b = c then 1 else entry (form Q (root b) (root c))
  isSymm := by
    apply Matrix.IsSymm.ext; intro b c
    by_cases h : b = c
    · subst c; rfl
    · simp [h, Ne.symm h, F16.Glue.geometricForm_comm (M := Q.M) (root c) (root b)]
  diagonal := by simp
  off_diagonal := by intro b c h; simpa [h] using (entry_spec (angles hδ h2 b c h)).1

theorem mat_gram (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (b c : Index Q δ) :
    form Q (root b) (root c) = -Real.cos (Real.pi / (mat hδ h2 b c : ℝ)) := by
  by_cases h : b = c
  · subst c; rw [norm_root hδ, (mat hδ h2).diagonal]; norm_num
  · simpa [mat, h, cosine] using (entry_spec (angles hδ h2 b c h)).2

theorem lift_form (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (b : Index Q δ) (v : Index Q δ →₀ ℝ) :
    form Q (root b) (liftV Q δ v) = F16.CoxeterMatrix.geometricForm (mat hδ h2) (simpleRoot b) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single c r =>
    have e : (Finsupp.single c r : Index Q δ →₀ ℝ) = r • simpleRoot c := by simp [simpleRoot]
    rw [e, map_smul, map_smul, map_smul, lift_simple, mat_gram hδ h2,
      F16.Glue.geometricForm_simpleRoot_simpleRoot]

/-- Agreement on the invariant subspace identifies each element of the abstract
folded Coxeter group with a unique element of the ambient centralizer. -/
private def Matches {M : CoxeterMatrix (Index Q δ)} (g' : M.Group) (g : Q.G) : Prop :=
  Commutes δ g ∧ ∀ v, liftV Q δ (F16.CoxeterSystem.geometricRepresentation M.toCoxeterSystem g' v) =
    sig Q g (liftV Q δ v)

private theorem matches_one (M : CoxeterMatrix (Index Q δ)) : Matches (M := M) 1 (1 : Q.G) :=
  ⟨fun y => by rw [sig_one, sig_one], fun v => by simp [sig_one]⟩

private theorem matches_mul {M : CoxeterMatrix (Index Q δ)} {x y : M.Group} {g h : Q.G}
    (hx : Matches x g) (hy : Matches y h) : Matches (x*y) (g*h) := by
  refine ⟨comm_mul hx.1 hy.1, fun v => ?_⟩
  rw [map_mul, Module.End.mul_apply, hx.2, hy.2, sig_mul]

private theorem matches_simple (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (b : Index Q δ) :
    Matches ((mat hδ h2).toCoxeterSystem.simple b) (gen b) := by
  refine ⟨comm_genAt hδ h2 (rep b), fun v => ?_⟩
  have hv : F20.thetaV δ (liftV Q δ v) = liftV Q δ v := (HXT488Aux.thetaV_eq_mapDomain _ _).trans
    ((lift_range h2 _).mp ⟨v,rfl⟩)
  rw [F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, lift_simple, gen_reflect hδ h2 b _ hv,
    lift_form hδ h2]

private theorem match_exists (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (x : (mat hδ h2).Group) :
    ∃ g : Q.G, Matches x g := by
  apply (mat hδ h2).toCoxeterSystem.simple_induction x
  · intro b; exact ⟨_, matches_simple hδ h2 b⟩
  · exact ⟨_, matches_one _⟩
  · rintro a b ⟨g,hg⟩ ⟨h,hh⟩; exact ⟨_, matches_mul hg hh⟩

private theorem match_unique (h2 : δ * δ = 1) {M : CoxeterMatrix (Index Q δ)} {x : M.Group} {g h : Q.G}
    (hg : Matches x g) (hh : Matches x h) : g = h := by
  apply inv_mul_eq_one.mp
  apply fixed_faithful h2 (comm_mul (comm_inv hg.1) hh.1)
  intro v
  rw [sig_mul, ← hh.2, hg.2, ← sig_mul, inv_mul_cancel, sig_one]

noncomputable def groupMap (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) : (mat hδ h2).Group →* Q.G :=
  MonoidHom.mk' (fun x => Classical.choose (match_exists hδ h2 x)) fun x y =>
    match_unique h2 (Classical.choose_spec (match_exists hδ h2 _))
      (matches_mul (Classical.choose_spec (match_exists hδ h2 x)) (Classical.choose_spec (match_exists hδ h2 y)))

private theorem matches_map (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (x : (mat hδ h2).Group) :
    Matches x (groupMap hδ h2 x) := Classical.choose_spec (match_exists hδ h2 x)

theorem group_inj (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) : Function.Injective (groupMap hδ h2) := by
  intro g h e
  apply F16.Glue.geometricRepresentation_injective (mat hδ h2).toCoxeterSystem
  apply LinearMap.ext
  intro v
  apply lift_inj h2
  rw [(matches_map hδ h2 g).2, (matches_map hδ h2 h).2, e]

theorem group_range (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) (g : Q.G) :
    g ∈ (groupMap hδ h2).range ↔ Commutes δ g := by
  constructor
  · rintro ⟨x, rfl⟩; exact (matches_map hδ h2 x).1
  · intro hg
    induction g using (measure Q.cs.length).wf.induction with
    | h g ih =>
      by_cases e : g = 1
      · subst g; exact Subgroup.one_mem _
      obtain ⟨i,hd⟩ := descent e
      have hr := ih (g * genAt Q δ i) (orbit_descent hδ hg hd) (comm_mul hg (comm_genAt hδ h2 i))
      have hs : genAt Q δ i ∈ (groupMap hδ h2).range := by
        let b := label Q δ i
        refine ⟨(mat hδ h2).toCoxeterSystem.simple b, ?_⟩
        rw [match_unique h2 (matches_map hδ h2 _) (matches_simple hδ h2 b)]
        exact gen_eq hδ h2 b (Finset.mem_insert_self _ _)
      simpa only [mul_assoc, gen_sq hδ, mul_one] using Subgroup.mul_mem _ hr hs

private theorem graph_pair {A : Type} (M : CoxeterMatrix A) (i j : A) :
    (F16.coxeterGraph M).Adj i j ↔ i ≠ j ∧ M i j ≠ 2 := by
  rw [F16.coxeterGraph, SimpleGraph.fromRel_adj]
  simp [M.symmetric j i]

private theorem edge_neg (h2 : δ * δ = 1) {b c : Index Q δ} (hne : b ≠ c) {i j : Q.B}
    (hi : i ∈ b.val) (hj : j ∈ c.val) (he : Q.M i j ≠ 2) : form Q (root b) (root c) < 0 := by
  have row (k : Q.B) : form Q (simpleRoot k) (root c) =
      weight c * ∑ l ∈ c.val, form Q (simpleRoot k) (simpleRoot l) := by
    rw [root, map_smul, map_sum, smul_eq_mul]
  have pairle (k) (hk : k ∈ b.val) (l) (hl : l ∈ c.val) :
      form Q (simpleRoot k) (simpleRoot l) ≤ 0 := by
    rw [form, F16.Glue.geometricForm_simpleRoot_simpleRoot]
    change -cosine (Q.M k l) ≤ 0
    by_cases e : Q.M k l = 2
    · rw [e, cosine_two]; norm_num
    · linarith [cosine_large (Q.M.off_diagonal _ _ (disj_index h2 hne hk hl)) e]
  have pairlt : form Q (simpleRoot i) (simpleRoot j) < 0 := by
    rw [form, F16.Glue.geometricForm_simpleRoot_simpleRoot]
    change -cosine (Q.M i j) < 0
    linarith [cosine_large (Q.M.off_diagonal _ _ (disj_index h2 hne hi hj)) he]
  change form Q (weight b • ∑ k ∈ b.val, simpleRoot k) (root c) < 0
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_sum, LinearMap.sum_apply]
  apply mul_neg_of_pos_of_neg (weight_pos b)
  apply Finset.sum_neg'
  · intro k hk; rw [row]
    exact mul_nonpos_of_nonneg_of_nonpos (weight_pos c).le (Finset.sum_nonpos (pairle k hk))
  · refine ⟨i, hi, ?_⟩
    rw [row]
    exact mul_neg_of_pos_of_neg (weight_pos c) (Finset.sum_neg' (pairle i hi) ⟨j,hj,pairlt⟩)

theorem folded_irr (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) : F16.IsIrreducible (mat hδ h2) := by
  classical
  have onto : Function.Surjective (label Q δ) := fun b => ⟨rep b, (labels h2 b _).mp (mem_rep b)⟩
  have adj : ∀ {i j}, (F16.coxeterGraph Q.M).Adj i j →
      (F16.coxeterGraph (mat hδ h2)).Adj (label Q δ i) (label Q δ j) := by
    intro i j h
    have hi : i ∈ (label Q δ i).val := Finset.mem_insert_self _ _
    have hj : j ∈ (label Q δ j).val := Finset.mem_insert_self _ _
    have hne : label Q δ i ≠ label Q δ j := by
      intro e
      have hei := colours hδ _ hi
      have hej := colours hδ _ hj
      rw [e] at hei
      exact F16.Glue.colour_ne_of_adj Q.chi h (hei.symm.trans hej)
    refine (graph_pair _ _ _).2 ⟨hne, fun eq => ?_⟩
    have en := edge_neg h2 hne hi hj ((graph_pair _ _ _).1 h).2
    rw [mat_gram hδ h2, eq] at en
    norm_num [Real.cos_pi_div_two] at en
  let f : (F16.coxeterGraph Q.M) →g (F16.coxeterGraph (mat hδ h2)) := ⟨label Q δ, adj⟩
  exact ⟨Q.irr.1.map (label Q δ), Q.irr.2.map f onto⟩

private theorem comm_gen_colour (hδ : IsColDiag Q δ) (b c : Index Q δ)
    (h : Q.chi.colour (rep b) = Q.chi.colour (rep c)) : Commute (gen b) (gen c) := by
  let i := rep b
  let j := rep c
  have h₀ : Commute (Q.cs.simple i) (Q.cs.simple j) := Q.chi.comm _ _ h
  have h₁ : Commute (Q.cs.simple (δ i)) (Q.cs.simple j) := Q.chi.comm _ _ ((hδ.2 i).trans h)
  have h₂ : Commute (Q.cs.simple i) (Q.cs.simple (δ j)) := Q.chi.comm _ _ (h.trans (hδ.2 j).symm)
  have h₃ : Commute (Q.cs.simple (δ i)) (Q.cs.simple (δ j)) := Q.chi.comm _ _ ((hδ.2 i).trans (h.trans (hδ.2 j).symm))
  change Commute (genAt Q δ i) (genAt Q δ j)
  unfold genAt; split_ifs
  · exact h₀
  · exact h₀.mul_right h₂
  · exact h₀.mul_left h₁
  · exact (h₀.mul_right h₂).mul_left (h₁.mul_right h₃)

noncomputable def foldedColour (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) : F16.Bicolouring (mat hδ h2).toCoxeterSystem where
  colour b := Q.chi.colour (rep b)
  comm b c h := by
    apply group_inj hδ h2
    simp only [map_mul, fun b => match_unique h2 (matches_map hδ h2 _) (matches_simple hδ h2 b)]
    exact (comm_gen_colour hδ b c h).eq

noncomputable def factor (hδ : IsColDiag Q δ) (h2 : δ * δ = 1) : CoxFactor where
  B := Index Q δ
  M := mat hδ h2
  G := (mat hδ h2).Group
  instFinite := Finite.of_injective _ (group_inj hδ h2)
  cs := (mat hδ h2).toCoxeterSystem
  chi := foldedColour hδ h2
  irr := folded_irr hδ h2

end fold_existsAux

/-- a colour-keeping diagram involution `δ ≠ 1` has a folded factor: -/
theorem fold_exists (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ) (hδ2 : δ * δ = 1) (hδ1 : δ ≠ 1) :
    ∃ (Q' : CoxFactor) (orb : Q'.B → Finset Q.B) (Lm : (Q'.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) (ψ : Q'.G →* Q.G),
      IsFold Q δ Q' orb Lm ψ := by
  let Q' := fold_existsAux.factor hδ hδ2
  refine ⟨Q', Subtype.val, fold_existsAux.liftV Q δ, fold_existsAux.groupMap hδ hδ2, ?_⟩
  refine {
    orb_cover := fun i => ⟨fold_existsAux.label Q δ i, Finset.mem_insert_self _ _⟩
    orb_ne := fun b => ⟨_, fold_existsAux.mem_rep b⟩
    orb_eq := fun b i hi => (fold_existsAux.label_eq hδ2 b hi).symm
    orb_inj := Subtype.val_injective
    lm_inj := fold_existsAux.lift_inj hδ2
    lm_range := fold_existsAux.lift_range hδ2
    lm_simple := fold_existsAux.lift_simple
    psi_inj := fold_existsAux.group_inj hδ hδ2
    psi_range := ?_
    equivar := fun g v => (fold_existsAux.matches_map hδ hδ2 g).2 v
    colour := fun b i hi => fold_existsAux.colours hδ b hi }
  intro g
  have e := fold_existsAux.group_range hδ hδ2 g
  simp only [fold_existsAux.Commutes, HXT488Aux.thetaV_eq_mapDomain] at e
  exact e

end HXTW25
