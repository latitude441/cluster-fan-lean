/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base059.Basic
public import Library.Base016.Main
public import Library.Base016.MainOpt
public import Library.Base016.Glue
public import Library.Base008.Main
public import Library.Base013.Main
public import Library.Base013.MainOpt
public import Library.Base041.Main
public import Library.Base044.Main
public import Library.Base044.MainOpt
public import Library.Base044.OptApi
public import Library.Base044.Orth
public import Library.Base047.Main
public import Library.Base049.Main
public import Library.Base049.BaseApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F59.BaseApi

open F1 F16 F18 F39

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Helpers

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `single k a = a • α_k`. -/
theorem bh_single_eq_smul (k : B) (a : ℝ) : Finsupp.single k a = a • F16.simpleRoot k := by
  unfold F16.simpleRoot
  rw [Finsupp.smul_single_one]

/-- `mapDomain` commutes with negation (no `Finsupp.mapDomain_neg` in this Mathlib). -/
theorem bh_mapDomain_neg (θ : B → B) (v : B →₀ ℝ) :
    Finsupp.mapDomain θ (-v) = -Finsupp.mapDomain θ v := by
  rw [neg_eq_zero_sub, Finsupp.mapDomain_sub, Finsupp.mapDomain_zero, ← neg_eq_zero_sub]

/-- `θ_* α_i = α_{θ i}`. -/
theorem bh_mapDomain_simpleRoot (θ : B → B) (i : B) :
    Finsupp.mapDomain θ (F16.simpleRoot i) = F16.simpleRoot (θ i) := by
  unfold F16.simpleRoot
  rw [Finsupp.mapDomain_single]

/-- `α_i ≠ -α_k`. -/
theorem bh_simpleRoot_ne_neg (i k : B) : F16.simpleRoot i ≠ -F16.simpleRoot k := by
  classical
  intro h
  have h1 : (F16.simpleRoot i : B →₀ ℝ) i = (-F16.simpleRoot k : B →₀ ℝ) i := by rw [h]
  rw [Finsupp.neg_apply] at h1
  unfold F16.simpleRoot at h1
  rw [Finsupp.single_eq_same, Finsupp.single_apply] at h1
  split_ifs at h1 <;> norm_num at h1

/-- the simple roots are distinct. -/
theorem bh_simpleRoot_injective : Function.Injective (F16.simpleRoot : B → B →₀ ℝ) := by
  intro i j h
  unfold F16.simpleRoot at h
  exact Finsupp.single_left_injective one_ne_zero h

/-- `B(u, σ(w) x) = B(σ(w⁻¹) u, x)`. -/
theorem bh_form_sigma_right (cs : CoxeterSystem M W) (w : W) (u x : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M u (F16.CoxeterSystem.geometricRepresentation cs w x) =
      F16.CoxeterMatrix.geometricForm M (F16.CoxeterSystem.geometricRepresentation cs w⁻¹ u) x := by
  rw [← F16.Glue.geometricForm_geometricRepresentation cs w⁻¹ u
    (F16.CoxeterSystem.geometricRepresentation cs w x), F16.Glue.geometricRepresentation_inv_apply_apply]

/-- `B(ω_t, ω_t) ≠ 0` (finite `W`). -/
theorem bh_form_fundWt_self_ne [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundWt M ω) (t : B) : F16.CoxeterMatrix.geometricForm M (ω t) (ω t) ≠ 0 := by
  have h0 : ω t ≠ 0 := by
    intro h0
    have h := hω t t
    rw [h0, map_zero, if_pos rfl] at h
    exact zero_ne_one h
  have hpos : 0 < F16.CoxeterMatrix.geometricForm M (ω t) (ω t) := F8.geometricForm_pos cs (ω t) h0
  exact ne_of_gt hpos

/-- `α_i ∈ Φ_{≥-1}`. -/
theorem bh_simpleRoot_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (i : B) :
    F16.simpleRoot i ∈ F16.aPos cs := by
  classical
  rw [F16.mem_aPos]
  refine Or.inl ⟨⟨1, i, F16.Glue.geometricRepresentation_one_apply cs _⟩, fun j => ?_⟩
  unfold F16.simpleRoot
  rw [Finsupp.single_apply]
  split_ifs <;> norm_num

end Helpers

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem exists_isFundWt [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) :
    ∃ ω : B → B →₀ ℝ, IsFundWt M ω :=
  F8.exists_isFundamentalWeights cs

theorem eq_of_form_simpleRoot [Finite W] (cs : CoxeterSystem M W) {x y : B →₀ ℝ}
    (h : ∀ j, F16.CoxeterMatrix.geometricForm M (F16.simpleRoot j) x =
      F16.CoxeterMatrix.geometricForm M (F16.simpleRoot j) y) : x = y := by
  have hd : ∀ j, F16.CoxeterMatrix.geometricForm M (F16.simpleRoot j) (x - y) = 0 := by
    intro j
    rw [map_sub, h j, sub_self]
  have hlin : F16.CoxeterMatrix.geometricForm M (x - y) = 0 := by
    apply Finsupp.lhom_ext
    intro j b
    rw [LinearMap.zero_apply, bh_single_eq_smul, map_smul, F16.Glue.geometricForm_comm, hd j, smul_zero]
  by_contra hne
  have hpos : 0 < F16.CoxeterMatrix.geometricForm M (x - y) (x - y) :=
    F8.geometricForm_pos cs (x - y) (sub_ne_zero.mpr hne)
  rw [hlin, LinearMap.zero_apply] at hpos
  exact lt_irrefl 0 hpos

theorem eq_sum_form_smul_fundWt [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    {ω : B → B →₀ ℝ} (hω : IsFundWt M ω) (x : B →₀ ℝ) :
    x = ∑ i, F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) x • ω i := by
  apply eq_of_form_simpleRoot cs
  intro j
  have hω' : ∀ i, F16.CoxeterMatrix.geometricForm M (F16.simpleRoot j) (ω i) = if j = i then 1 else 0 :=
    fun i => hω i j
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, hω', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

/-- t ∈ T}` is `W_{Tᶜ}`: -/
theorem fixer_fundWt [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundWt M ω) (T : Set B) (w : W) :
    (∀ t ∈ T, F16.CoxeterSystem.geometricRepresentation cs w (ω t) = ω t) ↔ w ∈ F16.parabolic cs Tᶜ :=
  F8.fixer_fundamentalWeights cs hω T w

/-- both lie in the closed chamber. -/
theorem fundWt_type_unique [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundWt M ω) {w : W} {u v : B} {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (h : F16.CoxeterSystem.geometricRepresentation cs w (c • ω u) = c' • ω v) : u = v ∧ c = c' := by
  have hcham : ∀ (r : ℝ) (x : B), 0 < r → r • ω x ∈ F8.closedChamber M := by
    intro r x hr i
    show 0 ≤ F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (r • ω x)
    rw [map_smul, hω, smul_eq_mul]
    split_ifs <;> linarith
  have h2 : F16.CoxeterSystem.geometricRepresentation cs w (c • ω u) ∈ F8.closedChamber M := by
    rw [h]
    exact hcham c' v hc'
  have hfix : F16.CoxeterSystem.geometricRepresentation cs w (c • ω u) = c • ω u :=
    F8.eq_of_mem_closedChamber cs (hcham c u hc) h2
  rw [hfix] at h
  have hu := congrArg (F16.CoxeterMatrix.geometricForm M (F16.simpleRoot u)) h
  rw [map_smul, map_smul, hω, hω, smul_eq_mul, smul_eq_mul, if_pos rfl, mul_one] at hu
  by_cases huv : u = v
  · rw [if_pos huv, mul_one] at hu
    exact ⟨huv, hu⟩
  · rw [if_neg huv, mul_zero] at hu
    exact absurd hu (ne_of_gt hc)

theorem opp_mem [Finite W] (cs : CoxeterSystem M W) (K : Set B) {i : B} (hi : i ∈ K) :
    F16.opp cs K i ∈ K :=
  (F13.longest_simpleRoot_parabolic cs K inferInstance hi).1

theorem longest_simpleRoot [Finite W] (cs : CoxeterSystem M W) (K : Set B) {i : B} (hi : i ∈ K) :
    F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs K) (F16.simpleRoot i) =
      -F16.simpleRoot (F16.opp cs K i) :=
  (F13.longest_simpleRoot_parabolic cs K inferInstance hi).2

theorem longest_mem [Finite W] (cs : CoxeterSystem M W) (K : Set B) :
    F16.longest cs K ∈ F16.parabolic cs K :=
  (F13.Glue.longest_spec cs K inferInstance).1

theorem longest_mul_self [Finite W] (cs : CoxeterSystem M W) (K : Set B) :
    F16.longest cs K * F16.longest cs K = 1 :=
  F13.Glue.longest_mul_self cs K inferInstance

theorem opp_opp [Finite W] (cs : CoxeterSystem M W) (K : Set B) {i : B} (hi : i ∈ K) :
    F16.opp cs K (F16.opp cs K i) = i :=
  (F13.Glue.opp_spec cs K inferInstance).2.1 i hi

/-- a lift `φ` of a diagram automorphism `θ` with `θ K = K` fixes `w₀(K)` (finite `W`; `φ(w₀(K)) ∈ W_K` has
every `s ∈ K` as a right descent, by the root criterion, so it is the unique longest element). -/
theorem bh_lift_longest [Finite W] (cs : CoxeterSystem M W) (θ : Equiv.Perm B) (φ : W →* W)
    (hφ : ∀ k, φ (cs.simple k) = cs.simple (θ k)) (hθ : ∀ i i', M (θ i) (θ i') = M i i')
    (K : Set B) (hK : ∀ i, θ i ∈ K ↔ i ∈ K) : φ (F16.longest cs K) = F16.longest cs K := by
  have hfin : Finite (F16.parabolic cs K) := inferInstance
  have hL : F13.IsLongest cs K (F16.longest cs K) := by
    unfold F13.IsLongest
    exact ⟨(F13.Glue.longest_spec cs K hfin).1, (F13.Glue.longest_spec cs K hfin).2.1⟩
  have hmem : φ (F16.longest cs K) ∈ F16.parabolic cs K := by
    have hle : F16.parabolic cs K ≤ (F16.parabolic cs K).comap φ := by
      apply (F16.Glue.parabolic_le_iff cs).mpr
      intro i hi
      show φ (cs.simple i) ∈ F16.parabolic cs K
      rw [hφ]
      exact F16.Glue.simple_mem_parabolic cs ((hK i).mpr hi)
    exact hle (longest_mem cs K)
  have hL' : F13.IsLongest cs K (φ (F16.longest cs K)) := by
    unfold F13.IsLongest
    refine ⟨hmem, fun s hs => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, θ k = s := ⟨θ.symm s, θ.apply_symm_apply s⟩
    have hk : k ∈ K := (hK k).mp hs
    have hroot : F16.CoxeterSystem.geometricRepresentation cs (φ (F16.longest cs K)) (F16.simpleRoot (θ k)) =
        -F16.simpleRoot (θ (F16.opp cs K k)) := by
      rw [← bh_mapDomain_simpleRoot θ k, F49.BaseApi.transport_apply cs cs θ (fun k l => (hθ k l).symm) φ hφ,
        longest_simpleRoot cs K hk, bh_mapDomain_neg, bh_mapDomain_simpleRoot]
    rcases lt_or_gt_of_ne (cs.length_mul_simple_ne (φ (F16.longest cs K)) (θ k)) with h | h
    · exact h
    · exfalso
      have hn := F16.Glue.nonneg_of_length_lt cs _ _ h
      rw [hroot] at hn
      have h0 := hn (θ (F16.opp cs K k))
      rw [Finsupp.neg_apply] at h0
      unfold F16.simpleRoot at h0
      rw [Finsupp.single_eq_same] at h0
      norm_num at h0
  exact (F13.Glue.existsUnique_isLongest cs K).unique hL' hL

theorem opp_diag [Finite W] (cs : CoxeterSystem M W) (θ : Equiv.Perm B) (hθ : ∀ i i', M (θ i) (θ i') = M i i')
    (K : Set B) (hK : ∀ i, θ i ∈ K ↔ i ∈ K) {i : B} (hi : i ∈ K) :
    F16.opp cs K (θ i) = θ (F16.opp cs K i) := by
  obtain ⟨φ, hφ⟩ := F49.BaseApi.exists_lift cs cs θ (fun k l => (hθ k l).symm)
  have hfix := bh_lift_longest cs θ φ hφ hθ K hK
  have hθi : θ i ∈ K := (hK i).mpr hi
  have h1 := longest_simpleRoot cs K hθi
  have h2 : F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs K) (F16.simpleRoot (θ i)) =
      -F16.simpleRoot (θ (F16.opp cs K i)) := by
    rw [← hfix, ← bh_mapDomain_simpleRoot θ i,
      F49.BaseApi.transport_apply cs cs θ (fun k l => (hθ k l).symm) φ hφ, longest_simpleRoot cs K hi,
      bh_mapDomain_neg, bh_mapDomain_simpleRoot]
  rw [h1] at h2
  exact bh_simpleRoot_injective (neg_injective h2)

theorem longest_fundWt [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundWt M ω) (v : B) :
    F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (ω v) =
      -ω (F16.opp cs Set.univ v) := by
  apply eq_of_form_simpleRoot cs
  intro j
  have hinv : (F16.longest cs Set.univ)⁻¹ = F16.longest cs Set.univ :=
    inv_eq_of_mul_eq_one_right (longest_mul_self cs Set.univ)
  rw [bh_form_sigma_right cs, hinv, longest_simpleRoot cs Set.univ (Set.mem_univ j)]
  simp only [map_neg, LinearMap.neg_apply]
  rw [hω v (F16.opp cs Set.univ j), hω (F16.opp cs Set.univ v) j]
  have hiff : F16.opp cs Set.univ j = v ↔ j = F16.opp cs Set.univ v := by
    constructor
    · rintro rfl
      exact (opp_opp cs _ (Set.mem_univ j)).symm
    · rintro rfl
      exact opp_opp cs _ (Set.mem_univ v)
  by_cases h : j = F16.opp cs Set.univ v
  · rw [if_pos h, if_pos (hiff.mpr h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mp h'))]

theorem mapDomain_fundWt [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundWt M ω) (θ : Equiv.Perm B) (hθ : ∀ i i', M (θ i) (θ i') = M i i') (i : B) :
    Finsupp.mapDomain θ (ω i) = ω (θ i) := by
  apply eq_of_form_simpleRoot cs
  intro j
  obtain ⟨j', rfl⟩ : ∃ j', θ j' = j := ⟨θ.symm j, θ.apply_symm_apply j⟩
  rw [F49.BaseApi.form_mapDomain (M' := M) θ (fun k l => (hθ k l).symm), hω, hω]
  by_cases h : j' = i
  · rw [if_pos h, if_pos (by rw [h])]
  · rw [if_neg h, if_neg (fun h' => h (θ.injective h'))]

theorem form_mapDomain_mapDomain (θ : Equiv.Perm B) (hθ : ∀ i i', M (θ i) (θ i') = M i i') (x y : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M (Finsupp.mapDomain θ x) (Finsupp.mapDomain θ y) =
      F16.CoxeterMatrix.geometricForm M x y := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [Finsupp.mapDomain_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hf, hg]
  | single k a =>
    rw [Finsupp.mapDomain_single, bh_single_eq_smul, bh_single_eq_smul, map_smul, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply,
      F49.BaseApi.form_mapDomain (M' := M) θ (fun k l => (hθ k l).symm) k y]

theorem form_simpleRoot_omP [DecidableEq B] {ω : B → B →₀ ℝ} (hω : IsFundWt M ω) {t k : B} (hk : k ≠ t)
    (j : B) :
    F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) (omP M ω t j) = if k = j then 1 else 0 := by
  unfold omP
  rw [map_sub, map_smul, hω j k, hω t k, if_neg hk, smul_zero, sub_zero]

/-- `B(ω_t, ω_t) > 0`. -/
theorem form_omP_fundWt [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundWt M ω) (t j : B) :
    F16.CoxeterMatrix.geometricForm M (omP M ω t j) (ω t) = 0 := by
  have hne := bh_form_fundWt_self_ne cs hω t
  unfold omP
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hne,
    sub_self]

theorem omP_self [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ} (hω : IsFundWt M ω)
    (t : B) : omP M ω t t = 0 := by
  have hne := bh_form_fundWt_self_ne cs hω t
  unfold omP
  rw [div_self hne, one_smul, sub_self]

theorem longest_fundWt_self [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundWt M ω) (t : B) :
    F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs ({t}ᶜ : Set B)) (ω t) = ω t := by
  have hm := longest_mem cs ({t}ᶜ : Set B)
  exact (fixer_fundWt cs hω {t} _).mpr hm t (Set.mem_singleton t)

theorem longest_omP [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundWt M ω) {t j : B} (hj : j ≠ t) :
    F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs ({t}ᶜ : Set B)) (omP M ω t j) =
      -omP M ω t (F16.opp cs ({t}ᶜ : Set B) j) := by
  have hinv : (F16.longest cs ({t}ᶜ : Set B))⁻¹ = F16.longest cs ({t}ᶜ : Set B) :=
    inv_eq_of_mul_eq_one_right (longest_mul_self cs _)
  have hjK : j ∈ ({t}ᶜ : Set B) := hj
  have hιj : F16.opp cs ({t}ᶜ : Set B) j ≠ t := opp_mem cs _ hjK
  obtain ⟨y, hy⟩ : ∃ y, y = F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs ({t}ᶜ : Set B))
      (omP M ω t j) + omP M ω t (F16.opp cs ({t}ᶜ : Set B) j) := ⟨_, rfl⟩
  have hk : ∀ k, k ≠ t → F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) y = 0 := by
    intro k hk
    have hkK : k ∈ ({t}ᶜ : Set B) := hk
    have hιk : F16.opp cs ({t}ᶜ : Set B) k ≠ t := opp_mem cs _ hkK
    rw [hy, map_add, bh_form_sigma_right cs, hinv, longest_simpleRoot cs _ hkK, map_neg, LinearMap.neg_apply,
      form_simpleRoot_omP hω hιk, form_simpleRoot_omP hω hk]
    have hiff : F16.opp cs ({t}ᶜ : Set B) k = j ↔ k = F16.opp cs ({t}ᶜ : Set B) j := by
      constructor
      · rintro rfl
        exact (opp_opp cs _ hkK).symm
      · rintro rfl
        exact opp_opp cs _ hjK
    by_cases h : k = F16.opp cs ({t}ᶜ : Set B) j
    · rw [if_pos h, if_pos (hiff.mpr h)]
      ring
    · rw [if_neg h, if_neg (fun h' => h (hiff.mp h'))]
      ring
  have ht : F16.CoxeterMatrix.geometricForm M y (ω t) = 0 := by
    rw [hy, map_add, LinearMap.add_apply, form_omP_fundWt cs hω, add_zero, F16.Glue.geometricForm_comm,
      bh_form_sigma_right cs, hinv, longest_fundWt_self cs hω t, F16.Glue.geometricForm_comm,
      form_omP_fundWt cs hω]
  have hyt : y = F16.CoxeterMatrix.geometricForm M (F16.simpleRoot t) y • ω t := by
    apply eq_of_form_simpleRoot cs
    intro k
    rw [map_smul, hω t k, smul_eq_mul]
    by_cases hkt : k = t
    · subst hkt
      rw [if_pos rfl, mul_one]
    · rw [if_neg hkt, mul_zero, hk k hkt]
  have hy0 : y = 0 := by
    have hne := bh_form_fundWt_self_ne cs hω t
    rw [hyt, map_smul, LinearMap.smul_apply, smul_eq_mul] at ht
    have hr : F16.CoxeterMatrix.geometricForm M (F16.simpleRoot t) y = 0 := by
      rcases mul_eq_zero.mp ht with h | h
      · exact h
      · exact absurd h hne
    rw [hyt, hr, zero_smul]
  rw [hy] at hy0
  exact eq_neg_of_add_eq_zero_left hy0

theorem mapDomain_omP [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundWt M ω) (θ : Equiv.Perm B) (hθ : ∀ i i', M (θ i) (θ i') = M i i') {t : B} (htθ : θ t = t)
    (j : B) : Finsupp.mapDomain θ (omP M ω t j) = omP M ω t (θ j) := by
  have hB := form_mapDomain_mapDomain θ hθ (ω j) (ω t)
  rw [mapDomain_fundWt cs hω θ hθ, mapDomain_fundWt cs hω θ hθ, htθ] at hB
  unfold omP
  rw [Finsupp.mapDomain_sub, Finsupp.mapDomain_smul, mapDomain_fundWt cs hω θ hθ, mapDomain_fundWt cs hω θ hθ,
    htθ, hB]

/-- J)` is cut out by the walls outside `J + t`: `InFlat ω t J x` iff `B(α_k, x) = 0` for every
`k ∉ insert t J` (finite `W`; -/
theorem inFlat_iff_form [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundWt M ω) (t : B) (J : Finset B) (x : B →₀ ℝ) :
    InFlat ω t J x ↔ ∀ k, k ∉ insert t J → F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) x = 0 := by
  constructor
  · rintro ⟨e, rfl⟩ k hk
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [map_smul, hω, if_neg (by rintro rfl; exact hk hi), smul_zero]
  · intro h
    refine ⟨fun i => F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) x, ?_⟩
    refine (eq_sum_form_smul_fundWt cs hω x).trans ?_
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    show F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) x • ω i = 0
    rw [h i hi, zero_smul]

theorem rho_add (cs : CoxeterSystem M W) (θ : Equiv.Perm B) (t : B) (x y : B →₀ ℝ) :
    rho cs θ t (x + y) = rho cs θ t x + rho cs θ t y := by
  unfold rho
  rw [Finsupp.mapDomain_add, map_add]

theorem rho_smul (cs : CoxeterSystem M W) (θ : Equiv.Perm B) (t : B) (r : ℝ) (x : B →₀ ℝ) :
    rho cs θ t (r • x) = r • rho cs θ t x := by
  unfold rho
  rw [Finsupp.mapDomain_smul, map_smul]

theorem rho_neg (cs : CoxeterSystem M W) (θ : Equiv.Perm B) (t : B) (x : B →₀ ℝ) :
    rho cs θ t (-x) = -rho cs θ t x := by
  simpa using rho_smul cs θ t (-1) x

theorem rho_sub (cs : CoxeterSystem M W) (θ : Equiv.Perm B) (t : B) (x y : B →₀ ℝ) :
    rho cs θ t (x - y) = rho cs θ t x - rho cs θ t y := by
  unfold rho
  rw [Finsupp.mapDomain_sub, map_sub]

theorem rho_fundWt_self [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundWt M ω) (θ : Equiv.Perm B) (hθ : ∀ i i', M (θ i) (θ i') = M i i') {t : B} (htθ : θ t = t) :
    rho cs θ t (ω t) = ω t := by
  unfold rho
  rw [mapDomain_fundWt cs hω θ hθ, htθ, longest_fundWt_self cs hω t]

theorem rho_omP [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundWt M ω) (θ : Equiv.Perm B) (hθ : ∀ i i', M (θ i) (θ i') = M i i') {t : B} (htθ : θ t = t)
    {j : B} (hj : j ≠ t) :
    rho cs θ t (omP M ω t j) = -omP M ω t (F16.opp cs ({t}ᶜ : Set B) (θ j)) := by
  have hθj : θ j ≠ t := fun h => hj (θ.injective (h.trans htθ.symm))
  unfold rho
  rw [mapDomain_omP cs hω θ hθ htθ, longest_omP cs hω hθj]

theorem rho_rho [Finite W] (cs : CoxeterSystem M W) (θ : Equiv.Perm B) (hθ : ∀ i i', M (θ i) (θ i') = M i i')
    (hθ2 : θ * θ = 1) {t : B} (htθ : θ t = t) (x : B →₀ ℝ) : rho cs θ t (rho cs θ t x) = x := by
  obtain ⟨φ, hφ⟩ := F49.BaseApi.exists_lift cs cs θ (fun k l => (hθ k l).symm)
  have hK : ∀ i, θ i ∈ ({t}ᶜ : Set B) ↔ i ∈ ({t}ᶜ : Set B) := by
    intro i
    simp only [Set.mem_compl_singleton_iff]
    constructor
    · intro h h'
      exact h (by rw [h', htθ])
    · intro h h'
      exact h (θ.injective (h'.trans htθ.symm))
  have hfix := bh_lift_longest cs θ φ hφ hθ _ hK
  have hθθ : (⇑θ ∘ ⇑θ) = id := by
    funext i
    have h := Equiv.Perm.ext_iff.mp hθ2 i
    simpa [Equiv.Perm.mul_apply] using h
  unfold rho
  rw [← F49.BaseApi.transport_apply cs cs θ (fun k l => (hθ k l).symm) φ hφ, hfix,
    ← F16.Glue.geometricRepresentation_mul_apply, longest_mul_self, F16.Glue.geometricRepresentation_one_apply,
    ← Finsupp.mapDomain_comp, hθθ, Finsupp.mapDomain_id]

/-- a positive root) is never an A-set label: its sign is `-1`. -/
theorem labSign_of_isNonneg {cs : CoxeterSystem M W} (χ : Bicolouring cs) (F : Refl) {a : B →₀ ℝ}
    (ha : F16.IsNonneg a) : labSign χ F a = -1 := by
  unfold labSign
  rw [if_neg]
  rintro ⟨i, -, rfl⟩
  have h0 := ha i
  simp [F16.simpleRoot] at h0
  linarith

theorem labSign_mapDomain {cs : CoxeterSystem M W} (χ : Bicolouring cs) (F : Refl) (θ : Equiv.Perm B)
    (hθc : ∀ i, χ.colour (θ i) = χ.colour i) (a : B →₀ ℝ) :
    labSign χ F (Finsupp.mapDomain θ a) = labSign χ F a := by
  have key : InAset χ F (Finsupp.mapDomain θ a) ↔ InAset χ F a := by
    unfold InAset
    constructor
    · rintro ⟨i, hc, hi⟩
      refine ⟨θ.symm i, by rw [← hθc, θ.apply_symm_apply]; exact hc, ?_⟩
      apply Finsupp.mapDomain_injective θ.injective
      rw [hi, bh_mapDomain_neg, bh_mapDomain_simpleRoot, θ.apply_symm_apply]
    · rintro ⟨i, hc, rfl⟩
      exact ⟨θ i, by rw [hθc]; exact hc, by rw [bh_mapDomain_neg, bh_mapDomain_simpleRoot]⟩
  unfold labSign
  by_cases h : InAset χ F a
  · rw [if_pos (key.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (key.mp h')), if_neg h]

theorem xv_add [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a b : B →₀ ℝ) :
    F16.xv χ (a + b) = F16.xv χ a + F16.xv χ b :=
  F44.Orth.xv_add cs χ a b

theorem xv_smul [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (r : ℝ) (a : B →₀ ℝ) :
    F16.xv χ (r • a) = r • F16.xv χ a :=
  F44.Orth.xv_smul cs χ r a

theorem xv_neg [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    F16.xv χ (-a) = -F16.xv χ a :=
  F44.Orth.xv_neg cs χ a

theorem xv_cox [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    F16.xv χ (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) a) =
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (F16.xv χ a) :=
  F44.Orth.xv_cox cs χ a

/-- for `a ∈ aPos`, `x_{F a} = labSign(F, a) σ(w) x_a` for some `w` (finite `W`, reducible
allowed; for `F = SR` the case
`c a ∈ -Π_w` cannot occur when `a ∈ aPos \ (Π_w ∪ -Π_b)`). -/
theorem xv_flab [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl) {a : B →₀ ℝ}
    (ha : a ∈ F16.aPos cs) :
    ∃ w : W, F16.xv χ (F39.flab χ F a) =
      labSign χ F a • F16.CoxeterSystem.geometricRepresentation cs w (F16.xv χ a) := by
  have hcw2 : χ.prod false * χ.prod false = 1 := F49.BaseApi.prod_mul_self16 cs χ false
  have hcb : ∀ v, F16.xv χ (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) v) =
      -F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (F16.xv χ v) := by
    intro v
    have h' : F16.CoxeterSystem.geometricRepresentation cs (χ.prod false)
        (F16.xv χ (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) v)) = -F16.xv χ v :=
      F41.cw_xv_cb cs (⟨χ.colour, χ.comm⟩ : F41.Bicolouring cs) v
    calc F16.xv χ (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) v)
        = F16.CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod false)
            (F16.xv χ (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) v)) := by
          rw [hcw2, F16.Glue.geometricRepresentation_one_apply]
      _ = F16.CoxeterSystem.geometricRepresentation cs (χ.prod false)
            (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false)
              (F16.xv χ (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) v))) :=
          F16.Glue.geometricRepresentation_mul_apply cs _ _ _
      _ = -F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (F16.xv χ v) := by
          rw [h', map_neg]
  have hlab1 : ∀ G : Refl, InAset χ G a → labSign χ G a = 1 := fun G h => by
    unfold labSign
    rw [if_pos h]
  have hlab2 : ∀ G : Refl, ¬ InAset χ G a → labSign χ G a = -1 := fun G h => by
    unfold labSign
    rw [if_neg h]
  cases F with
  | S =>
    show ∃ w : W, F16.xv χ (F16.Sphi χ a) =
      labSign χ Refl.S a • F16.CoxeterSystem.geometricRepresentation cs w (F16.xv χ a)
    unfold F16.Sphi
    split_ifs with h1 h2
    · exact ⟨1, by rw [hlab1 Refl.S h1, one_smul, F16.Glue.geometricRepresentation_one_apply]⟩
    · exact ⟨1, by
        rw [hlab2 Refl.S h1, F16.Glue.geometricRepresentation_one_apply, xv_neg cs χ, neg_one_smul]⟩
    · exact ⟨χ.prod false, by rw [hlab2 Refl.S h1, hcb, neg_one_smul]⟩
  | SR =>
    show ∃ w : W, F16.xv χ (F16.Sphi χ (F16.Rphi χ a)) =
      labSign χ Refl.SR a • F16.CoxeterSystem.geometricRepresentation cs w (F16.xv χ a)
    by_cases r1 : ∃ i, χ.colour i = false ∧ a = F16.simpleRoot i
    · obtain ⟨i, hi, rfl⟩ := r1
      have hR : F16.Rphi χ (F16.simpleRoot i) = -F16.simpleRoot i := by
        unfold F16.Rphi
        rw [if_pos ⟨i, hi, rfl⟩]
      have hS : F16.Sphi χ (-F16.simpleRoot i) = -F16.simpleRoot i := by
        unfold F16.Sphi
        rw [if_pos ⟨i, hi, rfl⟩]
      have hn : ¬ InAset χ Refl.SR (F16.simpleRoot i) := by
        intro hin
        unfold InAset at hin
        obtain ⟨k, -, hk⟩ := hin
        exact bh_simpleRoot_ne_neg i k hk
      exact ⟨1, by rw [hR, hS, hlab2 Refl.SR hn, xv_neg cs χ, F16.Glue.geometricRepresentation_one_apply,
        neg_one_smul]⟩
    by_cases r2 : ∃ i, χ.colour i = true ∧ a = -F16.simpleRoot i
    · obtain ⟨i, hi, rfl⟩ := r2
      have hR : F16.Rphi χ (-F16.simpleRoot i) = F16.simpleRoot i := by
        unfold F16.Rphi
        rw [if_neg r1, if_pos ⟨i, hi, rfl⟩, neg_neg]
      have hS : F16.Sphi χ (F16.simpleRoot i) = -F16.simpleRoot i := by
        unfold F16.Sphi
        rw [if_neg (by rintro ⟨k, -, hk⟩; exact bh_simpleRoot_ne_neg i k hk), if_pos ⟨i, hi, Or.inl rfl⟩]
      have hp : InAset χ Refl.SR (-F16.simpleRoot i) := by
        unfold InAset
        exact ⟨i, hi, rfl⟩
      exact ⟨1, by rw [hR, hS, hlab1 Refl.SR hp, one_smul, F16.Glue.geometricRepresentation_one_apply]⟩
    have hR : F16.Rphi χ a = F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) a := by
      unfold F16.Rphi
      rw [if_neg r1, if_neg r2]
    have hneg : labSign χ Refl.SR a = -1 := hlab2 Refl.SR (by
      intro hin
      unfold InAset at hin
      exact r2 hin)
    rw [hR, hneg]
    unfold F16.Sphi
    split_ifs with s1 s2
    · exfalso
      obtain ⟨i, hi, hci⟩ := s1
      have hRi : F16.Rphi χ (F16.simpleRoot i) = -F16.simpleRoot i := by
        unfold F16.Rphi
        rw [if_pos ⟨i, hi, rfl⟩]
      have hinj := (F49.BaseApi.tau_aPos16 cs χ).2.injOn
      have hai : a = F16.simpleRoot i :=
        hinj (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr (bh_simpleRoot_mem_aPos cs i))
          (hR.trans (hci.trans hRi.symm))
      exact r1 ⟨i, hi, hai⟩
    · exact ⟨χ.prod true * χ.prod false, by rw [xv_neg cs χ, xv_cox cs χ, neg_one_smul]⟩
    · exact ⟨χ.prod false * (χ.prod true * χ.prod false), by
        rw [hcb, xv_cox cs χ,
          F16.Glue.geometricRepresentation_mul_apply cs (χ.prod false) (χ.prod true * χ.prod false),
          neg_one_smul]⟩

theorem xv_Fp [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl)
    (θ : Equiv.Perm B) (hθM : ∀ i i', M (θ i) (θ i') = M i i') (hθc : ∀ i, χ.colour (θ i) = χ.colour i)
    {a : B →₀ ℝ} (ha : a ∈ F16.aPos cs) :
    ∃ w : W, F16.xv χ (Fp χ F θ a) =
      labSign χ F a • F16.CoxeterSystem.geometricRepresentation cs w (Finsupp.mapDomain θ (F16.xv χ a)) := by
  have ha' : Finsupp.mapDomain θ a ∈ F16.aPos cs :=
    F49.BaseApi.mapDomain_mem_aPos cs cs θ (fun k l => (hθM k l).symm) a ha
  obtain ⟨w, hw⟩ := xv_flab cs χ F ha'
  refine ⟨w, ?_⟩
  unfold Fp
  rw [hw, labSign_mapDomain χ F θ hθc a, ← (F47.diag_cpf cs χ θ hθM hθc).1 a]

end Exports

end F59.BaseApi
