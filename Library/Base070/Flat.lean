/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base070.ConjFix
public import Library.Base070.Conj
public import Library.Base049.MainOpt
public import Library.Base059.BaseApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F70.Flat

open F1 F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- coordinates of a combination of simple roots. -/
private theorem sum_smul_simpleRoot_apply [DecidableEq B] (S : Finset B) (f : B → ℝ) (j : B) :
    (∑ k ∈ S, f k • F16.simpleRoot k) j = if j ∈ S then f j else 0 := by
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, F16.simpleRoot, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  exact Finset.sum_ite_eq' S j f

/-- a vanishing combination of simple roots has vanishing coefficients. -/
private theorem coeff_eq_zero_of_sum_eq_zero [DecidableEq B] (S : Finset B) (f : B → ℝ)
    (h : ∑ k ∈ S, f k • F16.simpleRoot k = 0) {k : B} (hk : k ∈ S) : f k = 0 := by
  have h2 := congrArg (fun v : B →₀ ℝ => v k) h
  simp only [sum_smul_simpleRoot_apply, if_pos hk, Finsupp.coe_zero, Pi.zero_apply] at h2
  exact h2

/-- `v - Σ_{k ∈ S} f_k α_k = -v` forces `v_j = 0` off `S`. -/
private theorem apply_eq_zero_of_neg [DecidableEq B] (S : Finset B) (f : B → ℝ) (v : B →₀ ℝ)
    (h : v - ∑ k ∈ S, f k • F16.simpleRoot k = -v) {j : B} (hj : j ∉ S) : v j = 0 := by
  have h2 := congrArg (fun x : B →₀ ℝ => x j) h
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_neg, Pi.neg_apply, sum_smul_simpleRoot_apply,
    if_neg hj, sub_zero] at h2
  linarith

/-- the form of `α_k` against a combination of simple roots of the colour of `k`. -/
private theorem form_simpleRoot_sum {cs : CoxeterSystem M W} [DecidableEq B] (χ : Bicolouring cs) (c : Bool)
    (S : Finset B) (hS : ∀ j ∈ S, χ.colour j = c) (f : B → ℝ) {k : B} (hk : χ.colour k = c) :
    F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) (∑ j ∈ S, f j • F16.simpleRoot j) =
      if k ∈ S then f k else 0 := by
  rw [map_sum]
  have h : ∀ j ∈ S, F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) (f j • F16.simpleRoot j) =
      if k = j then f j else 0 := by
    intro j hj
    rw [map_smul, smul_eq_mul]
    by_cases hkj : k = j
    · subst hkj
      rw [if_pos rfl, F16.Glue.geometricForm_simpleRoot_self, mul_one]
    · rw [if_neg hkj, F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hkj (hk.trans (hS j hj).symm),
        mul_zero]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq]

/-- the reflection `w s_i w⁻¹` is the reflection in the root `σ(w) α_i`. -/
private theorem refl_apply (cs : CoxeterSystem M W) (w : W) (i : B) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (w * cs.simple i * w⁻¹) v =
      v - (2 * F16.CoxeterMatrix.geometricForm M
        (F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot i)) v) •
        F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot i) := by
  rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply,
    F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul,
    F16.Glue.geometricRepresentation_apply_inv_apply, F59.BaseApi.bh_form_sigma_right, inv_inv]

/-- `B(v, ω_n) = v_n`. -/
private theorem form_fundWt_right [Fintype B] [DecidableEq B] {ω : B → B →₀ ℝ} (hω : F59.IsFundWt M ω)
    (n : B) (v : B →₀ ℝ) : F16.CoxeterMatrix.geometricForm M v (ω n) = v n := by
  have h1 := (Finsupp.univ_sum_single v).symm
  conv_lhs => rw [h1]
  rw [F16.Glue.geometricForm_comm, map_sum, Finset.sum_eq_single n]
  · rw [F59.BaseApi.bh_single_eq_smul, map_smul, smul_eq_mul, F16.Glue.geometricForm_comm, hω n n, if_pos rfl,
      mul_one]
  · intro j _ hjn
    rw [F59.BaseApi.bh_single_eq_smul, map_smul, smul_eq_mul, F16.Glue.geometricForm_comm, hω n j, if_neg hjn,
      mul_zero]
  · intro h
    exact absurd (Finset.mem_univ n) h

theorem top_pivot_flat [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool)
    (ω : B → B →₀ ℝ) (hω : F59.IsFundWt M ω) (u : B →₀ ℝ) (hu : u ∈ F16.roots cs)
    (hcap : F16.CoxeterMatrix.geometricForm M u
        ((Finset.univ.filter fun j => χ.colour j = b).sum fun j => u j • F16.simpleRoot j) =
      F16.CoxeterMatrix.geometricForm M u
        ((Finset.univ.filter fun j => χ.colour j = !b).sum fun j => u j • F16.simpleRoot j))
    (n : B) (hn : χ.colour n = b) (hn0 : F16.CoxeterMatrix.geometricForm M u (F16.simpleRoot n) ≠ 0)
    (hsingle : ∀ m : B, χ.colour m = b → m ≠ n → F16.CoxeterMatrix.geometricForm M u (F16.simpleRoot m) = 0) :
    Module.finrank ℝ (Submodule.span ℝ {β | β ∈ F16.roots cs ∧ F16.CoxeterMatrix.geometricForm M β (ω n) = 0 ∧
        F16.CoxeterMatrix.geometricForm M β
          ((Finset.univ.filter fun j => χ.colour j = !b).sum fun j => u j • F16.simpleRoot j) = 0}) =
      Fintype.card B - 2 := by
  classical
  -- the two coloured parts of `u`
  obtain ⟨uY, huY⟩ : ∃ v : B →₀ ℝ,
      ((Finset.univ.filter fun j => χ.colour j = !b).sum fun j => u j • F16.simpleRoot j) = v := ⟨_, rfl⟩
  obtain ⟨uX, huX⟩ : ∃ v : B →₀ ℝ,
      ((Finset.univ.filter fun j => χ.colour j = b).sum fun j => u j • F16.simpleRoot j) = v := ⟨_, rfl⟩
  rw [huY] at hcap ⊢
  rw [huX] at hcap
  have hcolne : ∀ k, χ.colour k = !b → χ.colour k ≠ b := by
    intro k h1 h2
    rw [h2] at h1
    cases b <;> simp at h1
  have hcolor : ∀ k, χ.colour k ≠ b → χ.colour k = !b := by
    intro k h
    cases hk : χ.colour k <;> cases b <;> simp_all
  have husum0 : u = ∑ j, u j • F16.simpleRoot j := by
    conv_lhs => rw [← Finsupp.univ_sum_single u]
    exact Finset.sum_congr rfl (fun j _ => F59.BaseApi.bh_single_eq_smul j (u j))
  have husum : u = uX + uY := by
    rw [← huX, ← huY]
    conv_lhs => rw [husum0, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => χ.colour j = b)]
    congr 1
    exact Finset.sum_congr (Finset.filter_congr (fun j _ => ⟨hcolor j, hcolne j⟩)) (fun _ _ => rfl)
  have hmemY : ∀ k, k ∈ (Finset.univ.filter fun j => χ.colour j = !b) ↔ χ.colour k = !b := by
    intro k
    simp
  have hmemB : ∀ k, k ∈ (Finset.univ.filter fun j => χ.colour j = b) ↔ χ.colour k = b := by
    intro k
    simp
  have hYsum : ∀ k, χ.colour k = !b →
      F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) uY = u k := by
    intro k hk
    rw [← huY, form_simpleRoot_sum χ (!b) _ (fun j hj => (hmemY j).1 hj) u hk, if_pos ((hmemY k).2 hk)]
  have hXsum : ∀ k, χ.colour k = b →
      F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) uX = u k := by
    intro k hk
    rw [← huX, form_simpleRoot_sum χ b _ (fun j hj => (hmemB j).1 hj) u hk, if_pos ((hmemB k).2 hk)]
  have hYb : ∀ k, χ.colour k = b → F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) uY =
      F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) u - u k := by
    intro k hk
    have h := congrArg (F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k)) husum
    rw [map_add, hXsum k hk] at h
    linarith
  have hBuu : F16.CoxeterMatrix.geometricForm M u u = 1 := F70.Ncp.form_root_self cs hu
  have hsplit : F16.CoxeterMatrix.geometricForm M u uX + F16.CoxeterMatrix.geometricForm M u uY = 1 := by
    have h := congrArg (F16.CoxeterMatrix.geometricForm M u) husum
    rw [map_add] at h
    linarith
  have hhalfY : F16.CoxeterMatrix.geometricForm M u uY = 1 / 2 := by linarith
  have hsingle' : ∀ m, χ.colour m = b → m ≠ n →
      F16.CoxeterMatrix.geometricForm M (F16.simpleRoot m) u = 0 := by
    intro m hm hmn
    rw [F16.Glue.geometricForm_comm]
    exact hsingle m hm hmn
  have huXn : F16.CoxeterMatrix.geometricForm M u uX =
      u n * F16.CoxeterMatrix.geometricForm M u (F16.simpleRoot n) := by
    rw [← huX, map_sum]
    simp only [map_smul, smul_eq_mul]
    rw [Finset.sum_eq_single n]
    · intro m hm hmn
      rw [hsingle m ((hmemB m).1 hm) hmn, mul_zero]
    · intro hn'
      exact absurd ((hmemB n).2 hn) hn'
  have hun2 : u n * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot n) u = 1 / 2 := by
    rw [F16.Glue.geometricForm_comm]
    linarith
  have hun : u n ≠ 0 := by
    intro h
    rw [h, zero_mul] at hun2
    norm_num at hun2
  -- the group elements `c_T`, `c_{X,u}`, `t_u`
  obtain ⟨T, hT⟩ : ∃ T : Finset B, (Finset.univ.filter fun j => χ.colour j = !b ∧ u j ≠ 0) = T := ⟨_, rfl⟩
  obtain ⟨Xu, hXu⟩ : ∃ T : Finset B, (Finset.univ.filter fun j => χ.colour j = b ∧ u j ≠ 0) = T := ⟨_, rfl⟩
  have hmemT : ∀ k, k ∈ T ↔ χ.colour k = !b ∧ u k ≠ 0 := by
    intro k
    rw [← hT]
    simp
  have hmemX : ∀ k, k ∈ Xu ↔ χ.colour k = b ∧ u k ≠ 0 := by
    intro k
    rw [← hXu]
    simp
  have commT : (T : Set B).Pairwise (Function.onFun Commute cs.simple) := fun i hi j hj _ =>
    χ.comm i j (((hmemT i).1 (Finset.mem_coe.mp hi)).1.trans ((hmemT j).1 (Finset.mem_coe.mp hj)).1.symm)
  have commX : (Xu : Set B).Pairwise (Function.onFun Commute cs.simple) := fun i hi j hj _ =>
    χ.comm i j (((hmemX i).1 (Finset.mem_coe.mp hi)).1.trans ((hmemX j).1 (Finset.mem_coe.mp hj)).1.symm)
  obtain ⟨cT, hcT⟩ : ∃ c : W, T.noncommProd cs.simple commT = c := ⟨_, rfl⟩
  obtain ⟨cX, hcX⟩ : ∃ c : W, Xu.noncommProd cs.simple commX = c := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ c : W, F16.rootRefl cs u = c := ⟨_, rfl⟩
  have hcTf : ∀ v, F16.CoxeterSystem.geometricRepresentation cs cT v =
      v - ∑ k ∈ T, (2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) v) • F16.simpleRoot k := by
    intro v
    rw [← hcT]
    exact F70.Ncp.noncommProd_apply cs T commT v
  have hcXf : ∀ v, F16.CoxeterSystem.geometricRepresentation cs cX v =
      v - ∑ k ∈ Xu, (2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) v) • F16.simpleRoot k := by
    intro v
    rw [← hcX]
    exact F70.Ncp.noncommProd_apply cs Xu commX v
  have htf : ∀ v, F16.CoxeterSystem.geometricRepresentation cs t v =
      v - (2 * F16.CoxeterMatrix.geometricForm M u v) • u := by
    intro v
    rw [← ht]
    exact F44.Vert.rootRefl_apply cs hu v
  have hcTinv : ∀ v, F16.CoxeterSystem.geometricRepresentation cs cT
      (F16.CoxeterSystem.geometricRepresentation cs cT v) = v := by
    intro v
    rw [← F16.Glue.geometricRepresentation_mul_apply, ← hcT, F70.Ncp.noncommProd_mul_self,
      F16.Glue.geometricRepresentation_one_apply]
  have hcXinv : ∀ v, F16.CoxeterSystem.geometricRepresentation cs cX
      (F16.CoxeterSystem.geometricRepresentation cs cX v) = v := by
    intro v
    rw [← F16.Glue.geometricRepresentation_mul_apply, ← hcX, F70.Ncp.noncommProd_mul_self,
      F16.Glue.geometricRepresentation_one_apply]
  have htinv : ∀ v, F16.CoxeterSystem.geometricRepresentation cs t
      (F16.CoxeterSystem.geometricRepresentation cs t v) = v := by
    intro v
    rw [← F16.Glue.geometricRepresentation_mul_apply, ← ht, F44.Vert.rootRefl_mul_self cs hu,
      F16.Glue.geometricRepresentation_one_apply]
  have hgf : ∀ v, F16.CoxeterSystem.geometricRepresentation cs (t * cX * t * cT) v =
      F16.CoxeterSystem.geometricRepresentation cs t (F16.CoxeterSystem.geometricRepresentation cs cX
        (F16.CoxeterSystem.geometricRepresentation cs t (F16.CoxeterSystem.geometricRepresentation cs cT v))) := by
    intro v
    simp only [F16.Glue.geometricRepresentation_mul_apply]
  -- `g = t_u c_{X,u} t_u c_T` fixes `ω_n` and `u_Y`
  have huω : F16.CoxeterMatrix.geometricForm M u (ω n) = u n := form_fundWt_right hω n u
  have hcTω : F16.CoxeterSystem.geometricRepresentation cs cT (ω n) = ω n := by
    rw [hcTf, sub_eq_self]
    apply Finset.sum_eq_zero
    intro k hk
    have hkn : k ≠ n := fun h => hcolne k ((hmemT k).1 hk).1 (h ▸ hn)
    rw [hω n k, if_neg hkn, mul_zero, zero_smul]
  have htω : F16.CoxeterSystem.geometricRepresentation cs t (ω n) = ω n - (2 * u n) • u := by
    rw [htf, huω]
  have hcXtω : F16.CoxeterSystem.geometricRepresentation cs cX
      (F16.CoxeterSystem.geometricRepresentation cs t (ω n)) =
      F16.CoxeterSystem.geometricRepresentation cs t (ω n) := by
    rw [hcXf, sub_eq_self]
    apply Finset.sum_eq_zero
    intro m hm
    obtain ⟨hmb, -⟩ := (hmemX m).1 hm
    rw [htω, map_sub, map_smul, smul_eq_mul]
    by_cases hmn : m = n
    · rw [hmn, hω n n, if_pos rfl]
      have h0 : (1 : ℝ) - 2 * u n * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot n) u = 0 := by
        linear_combination (-2 : ℝ) * hun2
      rw [h0, mul_zero, zero_smul]
    · rw [hω n m, if_neg hmn, hsingle' m hmb hmn]
      simp
  have hgω : F16.CoxeterSystem.geometricRepresentation cs (t * cX * t * cT) (ω n) = ω n := by
    rw [hgf, hcTω, hcXtω, htinv]
  have hTsum : ∑ k ∈ T, u k • F16.simpleRoot k = uY := by
    rw [← huY, ← hT, Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : χ.colour j = !b
    · by_cases hu0 : u j = 0
      · simp [hj, hu0]
      · simp [hj, hu0]
    · simp [hj]
  have hXusum : ∑ k ∈ Xu, u k • F16.simpleRoot k = uX := by
    rw [← huX, ← hXu, Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : χ.colour j = b
    · by_cases hu0 : u j = 0
      · simp [hj, hu0]
      · simp [hj, hu0]
    · simp [hj]
  have hcTuY : F16.CoxeterSystem.geometricRepresentation cs cT uY = -uY := by
    rw [hcTf]
    have h : ∑ k ∈ T, (2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) uY) • F16.simpleRoot k =
        (2 : ℝ) • uY := by
      conv_rhs => rw [← hTsum]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [hYsum k ((hmemT k).1 hk).1, mul_smul]
    rw [h, two_smul]
    abel
  have hcXuX : F16.CoxeterSystem.geometricRepresentation cs cX uX = -uX := by
    rw [hcXf]
    have h : ∑ k ∈ Xu, (2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) uX) • F16.simpleRoot k =
        (2 : ℝ) • uX := by
      conv_rhs => rw [← hXusum]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [hXsum k ((hmemX k).1 hk).1, mul_smul]
    rw [h, two_smul]
    abel
  have htuY : F16.CoxeterSystem.geometricRepresentation cs t uY = -uX := by
    rw [htf, hhalfY]
    norm_num
    rw [husum]
    abel
  have htuX : F16.CoxeterSystem.geometricRepresentation cs t uX = -uY := by
    have hhalfX : F16.CoxeterMatrix.geometricForm M u uX = 1 / 2 := by linarith
    rw [htf, hhalfX]
    norm_num
    rw [husum]
    abel
  have hguY : F16.CoxeterSystem.geometricRepresentation cs (t * cX * t * cT) uY = uY := by
    rw [hgf, hcTuY, map_neg, htuY, neg_neg, hcXuX, map_neg, htuX, neg_neg]
  have hgU : ∀ y ∈ Submodule.span ℝ ({ω n, uY} : Set (B →₀ ℝ)),
      F16.CoxeterSystem.geometricRepresentation cs (t * cX * t * cT) y = y := by
    intro y hy
    obtain ⟨r, s, rfl⟩ := Submodule.mem_span_pair.mp hy
    rw [map_add, map_smul, map_smul, hgω, hguY]
  have hclos := (F49.stab_subspace cs (Submodule.span ℝ ({ω n, uY} : Set (B →₀ ℝ))) _).1 hgU
  -- the simple roots off `supp u` lie in the root set
  have hsimpleY : ∀ i, u i = 0 → F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) uY = 0 := by
    intro i hi
    by_cases hib : χ.colour i = b
    · have hin : i ≠ n := fun h => hun (h ▸ hi)
      rw [hYb i hib, hsingle' i hib hin, hi, sub_zero]
    · rw [hYsum i (hcolor i hib), hi]
  have hsimpleω : ∀ i, u i = 0 → F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (ω n) = 0 := by
    intro i hi
    have hin : i ≠ n := fun h => hun (h ▸ hi)
    rw [hω n i, if_neg hin]
  -- KEY: a vector orthogonal to the root set lies in `span(ω_n, u_Y)`
  have key : ∀ x : B →₀ ℝ, (∀ β, β ∈ F16.roots cs → F16.CoxeterMatrix.geometricForm M β (ω n) = 0 →
      F16.CoxeterMatrix.geometricForm M β uY = 0 → F16.CoxeterMatrix.geometricForm M β x = 0) →
      x ∈ Submodule.span ℝ ({ω n, uY} : Set (B →₀ ℝ)) := by
    intro x hx
    have hgx : F16.CoxeterSystem.geometricRepresentation cs (t * cX * t * cT) x = x := by
      refine Subgroup.closure_induction
        (p := fun h _ => F16.CoxeterSystem.geometricRepresentation cs h x = x) ?_ ?_ ?_ ?_ hclos
      · rintro r ⟨hr, hrU⟩
        obtain ⟨w, i, rfl⟩ := hr
        have hβ : F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot i) ∈ F16.roots cs := ⟨w, i, rfl⟩
        have hfix : ∀ v, F16.CoxeterSystem.geometricRepresentation cs (w * cs.simple i * w⁻¹) v = v →
            F16.CoxeterMatrix.geometricForm M
              (F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot i)) v = 0 := by
          intro v hv
          rw [refl_apply, sub_eq_self] at hv
          rcases smul_eq_zero.mp hv with h | h
          · linarith
          · exact absurd h (F16.Glue.root_ne_zero cs hβ)
        have h1 := hfix _ (hrU _ (Submodule.subset_span (Set.mem_insert _ _)))
        have h2 := hfix _ (hrU _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
        show F16.CoxeterSystem.geometricRepresentation cs (w * cs.simple i * w⁻¹) x = x
        rw [refl_apply, hx _ hβ h1 h2, mul_zero, zero_smul, sub_zero]
      · exact F16.Glue.geometricRepresentation_one_apply cs x
      · intro a c _ _ ha hc
        show F16.CoxeterSystem.geometricRepresentation cs (a * c) x = x
        rw [F16.Glue.geometricRepresentation_mul_apply, hc, ha]
      · intro a _ ha
        show F16.CoxeterSystem.geometricRepresentation cs a⁻¹ x = x
        calc F16.CoxeterSystem.geometricRepresentation cs a⁻¹ x =
            F16.CoxeterSystem.geometricRepresentation cs a⁻¹
              (F16.CoxeterSystem.geometricRepresentation cs a x) := by rw [ha]
          _ = x := F16.Glue.geometricRepresentation_inv_apply_apply cs a x
    -- decomposition `x = y + z` with `y ∈ Fix(c_T) ∩ Fix(w1)` and `z ∈ (-1)-spaces`
    obtain ⟨c, hc⟩ : ∃ c, F16.CoxeterSystem.geometricRepresentation cs cT x = c := ⟨_, rfl⟩
    have hgx' : F16.CoxeterSystem.geometricRepresentation cs t (F16.CoxeterSystem.geometricRepresentation cs cX
        (F16.CoxeterSystem.geometricRepresentation cs t c)) = x := by
      rw [← hc, ← hgf]
      exact hgx
    have hW1x : F16.CoxeterSystem.geometricRepresentation cs t (F16.CoxeterSystem.geometricRepresentation cs cX
        (F16.CoxeterSystem.geometricRepresentation cs t x)) = c := by
      rw [← hgx', htinv, hcXinv, htinv]
    have hcTc : F16.CoxeterSystem.geometricRepresentation cs cT c = x := by
      rw [← hc, hcTinv]
    obtain ⟨z, hz⟩ : ∃ z : B →₀ ℝ, (1 / 2 : ℝ) • (x - c) = z := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : B →₀ ℝ, (1 / 2 : ℝ) • (x + c) = y := ⟨_, rfl⟩
    have hxyz : y + z = x := by
      rw [← hy, ← hz, ← smul_add, add_add_sub_cancel, ← two_smul ℝ x, smul_smul]
      norm_num
    have hz_cT : F16.CoxeterSystem.geometricRepresentation cs cT z = -z := by
      rw [← hz, map_smul, map_sub, hc, hcTc, ← smul_neg, neg_sub]
    have hz_W1 : F16.CoxeterSystem.geometricRepresentation cs cX (F16.CoxeterSystem.geometricRepresentation cs t z) =
        -F16.CoxeterSystem.geometricRepresentation cs t z := by
      have h : F16.CoxeterSystem.geometricRepresentation cs t (F16.CoxeterSystem.geometricRepresentation cs cX
          (F16.CoxeterSystem.geometricRepresentation cs t z)) = -z := by
        rw [← hz]
        simp only [map_smul, map_sub, hW1x, hgx']
        rw [← smul_neg, neg_sub]
      have h2 := congrArg (F16.CoxeterSystem.geometricRepresentation cs t) h
      rwa [htinv, map_neg] at h2
    have hy_cT : F16.CoxeterSystem.geometricRepresentation cs cT y = y := by
      rw [← hy, map_smul, map_add, hc, hcTc, add_comm]
    have hy_W1 : F16.CoxeterSystem.geometricRepresentation cs cX (F16.CoxeterSystem.geometricRepresentation cs t y) =
        F16.CoxeterSystem.geometricRepresentation cs t y := by
      have h : F16.CoxeterSystem.geometricRepresentation cs t (F16.CoxeterSystem.geometricRepresentation cs cX
          (F16.CoxeterSystem.geometricRepresentation cs t y)) = y := by
        rw [← hy]
        simp only [map_smul, map_add, hW1x, hgx']
        rw [add_comm]
      have h2 := congrArg (F16.CoxeterSystem.geometricRepresentation cs t) h
      rwa [htinv] at h2
    -- `z ∈ ℝ u_Y`
    have hzT : ∀ j, j ∉ T → z j = 0 := by
      intro j hj
      rw [hcTf] at hz_cT
      exact apply_eq_zero_of_neg T _ z hz_cT hj
    have hzX : ∀ j, j ∉ Xu → (F16.CoxeterSystem.geometricRepresentation cs t z) j = 0 := by
      intro j hj
      rw [hcXf] at hz_W1
      exact apply_eq_zero_of_neg Xu _ _ hz_W1 hj
    have hzeq : z = (2 * F16.CoxeterMatrix.geometricForm M u z) • uY := by
      ext j
      rw [Finsupp.smul_apply, smul_eq_mul, ← huY, sum_smul_simpleRoot_apply]
      by_cases hjb : χ.colour j = b
      · have hjT : j ∉ T := fun h => hcolne j ((hmemT j).1 h).1 hjb
        rw [hzT j hjT, if_neg (fun h => hcolne j ((hmemY j).1 h) hjb), mul_zero]
      · have hjX : j ∉ Xu := fun h => hjb ((hmemX j).1 h).1
        have h := hzX j hjX
        rw [htf, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at h
        rw [if_pos ((hmemY j).2 (hcolor j hjb))]
        linarith
    -- `y` is a multiple of `ω_n`
    have hyT : ∀ k ∈ T, F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) y = 0 := by
      intro k hk
      rw [hcTf, sub_eq_self] at hy_cT
      have h := coeff_eq_zero_of_sum_eq_zero T _ hy_cT hk
      linarith
    have hyX : ∀ m ∈ Xu, m ≠ n → F16.CoxeterMatrix.geometricForm M (F16.simpleRoot m) y = 0 := by
      intro m hm hmn
      rw [hcXf, sub_eq_self] at hy_W1
      have h := coeff_eq_zero_of_sum_eq_zero Xu _ hy_W1 hm
      rw [htf, map_sub, map_smul, smul_eq_mul, hsingle' m ((hmemX m).1 hm).1 hmn] at h
      linarith
    have hyL : ∀ i, u i = 0 → F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) y = 0 := by
      intro i hi
      have hα : F16.simpleRoot i ∈ F16.roots cs := ⟨1, i, F16.Glue.geometricRepresentation_one_apply cs _⟩
      have hx0 := hx _ hα (hsimpleω i hi) (hsimpleY i hi)
      have hz0 : F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) z = 0 := by
        rw [hzeq, map_smul, hsimpleY i hi, smul_zero]
      have h := congrArg (F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i)) hxyz
      rw [map_add, hz0, hx0, add_zero] at h
      exact h
    have hyall : ∀ i, i ≠ n → F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) y = 0 := by
      intro i hin
      by_cases hi : u i = 0
      · exact hyL i hi
      · by_cases hib : χ.colour i = b
        · exact hyX i ((hmemX i).2 ⟨hib, hi⟩) hin
        · exact hyT i ((hmemT i).2 ⟨hcolor i hib, hi⟩)
    have hyeq : y = F16.CoxeterMatrix.geometricForm M (F16.simpleRoot n) y • ω n := by
      conv_lhs => rw [F59.BaseApi.eq_sum_form_smul_fundWt cs hω y]
      rw [Finset.sum_eq_single n (fun i _ hin => by rw [hyall i hin, zero_smul])
        (fun h => absurd (Finset.mem_univ n) h)]
    exact Submodule.mem_span_pair.mpr ⟨F16.CoxeterMatrix.geometricForm M (F16.simpleRoot n) y,
      2 * F16.CoxeterMatrix.geometricForm M u z, by rw [← hyeq, ← hzeq, hxyz]⟩
  -- dimension count with the positive definite form
  have hrefl : (F16.CoxeterMatrix.geometricForm M).IsRefl := fun x y h => by
    rw [F16.Glue.geometricForm_comm]
    exact h
  have hdim : ∀ U : Submodule ℝ (B →₀ ℝ),
      Module.finrank ℝ U + Module.finrank ℝ ((F16.CoxeterMatrix.geometricForm M).orthogonal U) =
        Fintype.card B := by
    intro U
    have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal hrefl U
    have hbot : U ⊓ (F16.CoxeterMatrix.geometricForm M).orthogonal ⊤ = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      rw [Submodule.mem_inf] at hv
      have hvv := (LinearMap.BilinForm.mem_orthogonal_iff.mp hv.2) v Submodule.mem_top
      rw [Submodule.mem_bot]
      by_contra hne
      have hpos := F16.Glue.geometricForm_pos cs v hne
      linarith
    rw [hbot, finrank_bot, add_zero, Module.finrank_finsupp_self] at h
    exact h
  -- `ω_n` and `u_Y` are independent
  have hk : ∃ k, χ.colour k = !b ∧ u k ≠ 0 := by
    by_contra hcon
    have h0 : uY = 0 := by
      rw [← huY]
      apply Finset.sum_eq_zero
      intro j hj
      have hj' := (hmemY j).1 hj
      have hu0 : u j = 0 := by
        by_contra hne
        exact hcon ⟨j, hj', hne⟩
      rw [hu0, zero_smul]
    rw [h0, map_zero] at hhalfY
    norm_num at hhalfY
  obtain ⟨k, hkc, hku⟩ := hk
  have hkn : k ≠ n := fun h => hcolne k hkc (h ▸ hn)
  have hind : LinearIndependent ℝ ![ω n, uY] := by
    rw [LinearIndependent.pair_iff]
    intro s r hsr
    have h1 := congrArg (F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k)) hsr
    rw [map_add, map_smul, map_smul, hω n k, if_neg hkn, hYsum k hkc, map_zero, smul_eq_mul, smul_eq_mul,
      mul_zero, zero_add] at h1
    have hr : r = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact h
      · exact absurd h hku
    have h2 := congrArg (F16.CoxeterMatrix.geometricForm M (F16.simpleRoot n)) hsr
    rw [map_add, map_smul, map_smul, hω n n, if_pos rfl, hr, zero_smul, add_zero, map_zero, smul_eq_mul,
      mul_one] at h2
    exact ⟨h2, hr⟩
  have hPfin : Module.finrank ℝ (Submodule.span ℝ ({ω n, uY} : Set (B →₀ ℝ))) = 2 := by
    have h := finrank_span_eq_card hind
    have hr : Set.range ![ω n, uY] = ({ω n, uY} : Set (B →₀ ℝ)) := by
      simp [Matrix.range_cons, Matrix.range_empty, Set.union_singleton, Set.pair_comm]
    rw [hr] at h
    simpa using h
  have hlow : (F16.CoxeterMatrix.geometricForm M).orthogonal
      (Submodule.span ℝ {β | β ∈ F16.roots cs ∧ F16.CoxeterMatrix.geometricForm M β (ω n) = 0 ∧
        F16.CoxeterMatrix.geometricForm M β uY = 0}) ≤ Submodule.span ℝ ({ω n, uY} : Set (B →₀ ℝ)) := by
    intro v hv
    exact key v (fun β hβ h1 h2 =>
      (LinearMap.BilinForm.mem_orthogonal_iff.mp hv) β (Submodule.subset_span ⟨hβ, h1, h2⟩))
  have hup : Submodule.span ℝ {β | β ∈ F16.roots cs ∧ F16.CoxeterMatrix.geometricForm M β (ω n) = 0 ∧
        F16.CoxeterMatrix.geometricForm M β uY = 0} ≤
      (F16.CoxeterMatrix.geometricForm M).orthogonal (Submodule.span ℝ ({ω n, uY} : Set (B →₀ ℝ))) := by
    rw [Submodule.span_le]
    rintro β ⟨_, h1, h2⟩
    rw [SetLike.mem_coe, LinearMap.BilinForm.mem_orthogonal_iff]
    intro p hp
    obtain ⟨r, s, rfl⟩ := Submodule.mem_span_pair.mp hp
    rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      F16.Glue.geometricForm_comm (ω n) β, h1, F16.Glue.geometricForm_comm uY β, h2]
    simp
  have e1 := hdim (Submodule.span ℝ {β | β ∈ F16.roots cs ∧ F16.CoxeterMatrix.geometricForm M β (ω n) = 0 ∧
        F16.CoxeterMatrix.geometricForm M β uY = 0})
  have e2 := hdim (Submodule.span ℝ ({ω n, uY} : Set (B →₀ ℝ)))
  have m1 := Submodule.finrank_mono hlow
  have m2 := Submodule.finrank_mono hup
  omega

end F70.Flat
