/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base059.BaseApi
public import Library.Base025.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F59.Flat

open F1 F16 F18 F39

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section FFHelpers

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- (FF-0) The lift of `θ`: a group map `φ : -/
theorem ff_lift (cs : CoxeterSystem M W) (θ : Equiv.Perm B) (hθ : ∀ i i', M (θ i) (θ i') = M i i') :
    ∃ φ : W →* W, (∀ k, φ (cs.simple k) = cs.simple (θ k)) ∧
      ∀ (g : W) (v : B →₀ ℝ), F16.CoxeterSystem.geometricRepresentation cs (φ g) (Finsupp.mapDomain θ v) =
        Finsupp.mapDomain θ (F16.CoxeterSystem.geometricRepresentation cs g v) := by
  obtain ⟨φ, hφ⟩ := F49.BaseApi.exists_lift cs cs (⇑θ) (fun k l => (hθ k l).symm)
  exact ⟨φ, hφ, fun g v => F49.BaseApi.transport_apply cs cs (⇑θ) (fun k l => (hθ k l).symm) φ hφ g v⟩

/-- (FF-1) Pairing with `θ_*`: -/
theorem ff_form_mapDomain (θ : Equiv.Perm B) (hθ : ∀ i i', M (θ i) (θ i') = M i i') (k : B) (v : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M (F16.simpleRoot (θ k)) (Finsupp.mapDomain θ v) =
      F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) v :=
  F49.BaseApi.form_mapDomain (M' := M) (⇑θ) (fun k l => (hθ k l).symm) k v

/-- (FF-2) `B(α_k, σ(w₀(K)) v) = -B(α_{ι_K k}, v)` for `k ∈ K` (finite `W`; `w₀(K)² = 1`, invariance of `B`,
`σ(w₀(K)) α_k = -α_{ι_K k}`). -/
theorem ff_form_longest [Finite W] (cs : CoxeterSystem M W) (K : Set B) {k : B} (hk : k ∈ K)
    (v : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k)
        (F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs K) v) =
      -F16.CoxeterMatrix.geometricForm M (F16.simpleRoot (F16.opp cs K k)) v := by
  have h2 : F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs K)
      (F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs K) (F16.simpleRoot k)) =
        F16.simpleRoot k := by
    rw [← F16.Glue.geometricRepresentation_mul_apply, F59.BaseApi.longest_mul_self cs K,
      F16.Glue.geometricRepresentation_one_apply]
  have h1 := F16.Glue.geometricForm_geometricRepresentation cs (F16.longest cs K)
    (F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs K) (F16.simpleRoot k)) v
  rw [h2, F59.BaseApi.longest_simpleRoot cs K hk, LinearMap.map_neg₂] at h1
  exact h1

/-- (FF-3) The lift `φ` of `θ` maps `W_{S-t}` into itself when `θ t = t`. -/
theorem ff_lift_parabolic (cs : CoxeterSystem M W) (θ : Equiv.Perm B) {t : B} (htθ : θ t = t)
    (φ : W →* W) (hφ : ∀ k, φ (cs.simple k) = cs.simple (θ k)) {w : W}
    (hw : w ∈ F16.parabolic cs ({t}ᶜ : Set B)) : φ w ∈ F16.parabolic cs ({t}ᶜ : Set B) := by
  have hle : F16.parabolic cs ({t}ᶜ : Set B) ≤ (F16.parabolic cs ({t}ᶜ : Set B)).comap φ := by
    show Subgroup.closure (cs.simple '' ({t}ᶜ : Set B)) ≤ _
    rw [Subgroup.closure_le]
    rintro _ ⟨k, hk, rfl⟩
    show φ (cs.simple k) ∈ F16.parabolic cs ({t}ᶜ : Set B)
    rw [hφ k]
    have hθk : θ k ∈ ({t}ᶜ : Set B) := by
      rw [Set.mem_compl_singleton_iff] at hk ⊢
      intro h0
      apply hk
      have h1 : θ k = θ t := by rw [htθ]; exact h0
      exact θ.injective h1
    exact Subgroup.subset_closure (Set.mem_image_of_mem cs.simple hθk)
  exact hle hw

/-- if `σ(h) θ_*` fixes `σ(π) ω_t`, then `θ t = t` and `π⁻¹ h φ(π) ∈ W_{S-t}` fixes `ω_t`
(`BaseApi.mapDomain_fundWt`, `BaseApi.fundWt_type_unique` with `c = c' = 1`, `BaseApi.fixer_fundWt` with `T = {t}`). -/
theorem ff_fixed_node [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    {ω : B → B →₀ ℝ} (hω : IsFundWt M ω)
    (θ : Equiv.Perm B) (hθ : ∀ i i', M (θ i) (θ i') = M i i') (φ : W →* W)
    (htr : ∀ (g : W) (v : B →₀ ℝ), F16.CoxeterSystem.geometricRepresentation cs (φ g) (Finsupp.mapDomain θ v) =
        Finsupp.mapDomain θ (F16.CoxeterSystem.geometricRepresentation cs g v))
    (h π : W) (t : B)
    (hy : F16.CoxeterSystem.geometricRepresentation cs h
        (Finsupp.mapDomain θ (F16.CoxeterSystem.geometricRepresentation cs π (ω t))) =
      F16.CoxeterSystem.geometricRepresentation cs π (ω t)) :
    θ t = t ∧ F16.CoxeterSystem.geometricRepresentation cs (π⁻¹ * h * φ π) (ω t) = ω t ∧
      π⁻¹ * h * φ π ∈ F16.parabolic cs ({t}ᶜ : Set B) := by
  have hg0 : F16.CoxeterSystem.geometricRepresentation cs (π⁻¹ * h * φ π) (ω (θ t)) = ω t := by
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply,
      ← F59.BaseApi.mapDomain_fundWt cs hω θ hθ t, htr, hy, F16.Glue.geometricRepresentation_inv_apply_apply]
  have hθt : θ t = t := by
    have h1 : F16.CoxeterSystem.geometricRepresentation cs (π⁻¹ * h * φ π) ((1 : ℝ) • ω (θ t)) =
        (1 : ℝ) • ω t := by
      rw [one_smul, one_smul]; exact hg0
    exact (F59.BaseApi.fundWt_type_unique cs hω one_pos one_pos h1).1
  rw [hθt] at hg0
  refine ⟨hθt, hg0, (F59.BaseApi.fixer_fundWt cs hω ({t} : Set B) _).mp ?_⟩
  intro t' ht'
  rw [Set.mem_singleton_iff.mp ht']
  exact hg0

/-- a `P`-dominant `z₂ ⊥ ω_t` is `∑_{j ∈ J} a_j ω^P_j` with `a_j = B(α_j, z₂)` and
`J = {j ≠ t : a_j > 0}` (pairing with every `α_k`, `k ≠ t`: `BaseApi.form_simpleRoot_omP`; the `ω_t`-part vanishes by
`BaseApi.eq_sum_form_smul_fundWt`, `BaseApi.form_omP_fundWt` and `B(ω_t, ω_t) ≠ 0` from `BaseApi.omP_self`). -/
theorem ff_normal_form [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    {ω : B → B →₀ ℝ} (hω : IsFundWt M ω) (t : B) (z₂ : B →₀ ℝ)
    (hdom : ∀ k ∈ ({t}ᶜ : Set B), 0 ≤ F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) z₂)
    (hperp : F16.CoxeterMatrix.geometricForm M z₂ (ω t) = 0)
    (a : B → ℝ) (ha : ∀ j, a j = F16.CoxeterMatrix.geometricForm M (F16.simpleRoot j) z₂)
    (J : Finset B) (hJ : ∀ j, j ∈ J ↔ j ≠ t ∧ 0 < a j) :
    z₂ = ∑ j ∈ J, a j • omP M ω t j := by
  obtain ⟨y, hy'⟩ : ∃ y : B →₀ ℝ, y = z₂ - ∑ j ∈ J, a j • omP M ω t j := ⟨_, rfl⟩
  have hyk : ∀ k, k ≠ t → F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) y = 0 := by
    intro k hk
    rw [hy', map_sub, map_sum]
    simp only [map_smul, F59.BaseApi.form_simpleRoot_omP hω hk, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq]
    rw [← ha k]
    by_cases hkJ : k ∈ J
    · rw [ite_eq_left hkJ, sub_self]
    · rw [ite_eq_right hkJ, sub_zero]
      have h1 : ¬ (0 < a k) := fun h0 => hkJ ((hJ k).mpr ⟨hk, h0⟩)
      have h2 : 0 ≤ a k := by
        rw [ha k]
        exact hdom k (Set.mem_compl_singleton_iff.mpr hk)
      linarith [not_lt.mp h1]
  have hyexp : y = F16.CoxeterMatrix.geometricForm M (F16.simpleRoot t) y • ω t := by
    conv_lhs => rw [F59.BaseApi.eq_sum_form_smul_fundWt cs hω y]
    refine Finset.sum_eq_single t (fun i _ hi => ?_) (fun h0 => absurd (Finset.mem_univ t) h0)
    rw [hyk i hi, zero_smul]
  have hyt : F16.CoxeterMatrix.geometricForm M y (ω t) = 0 := by
    rw [hy', LinearMap.map_sub₂, LinearMap.map_sum₂, hperp]
    simp only [LinearMap.map_smul₂, F59.BaseApi.form_omP_fundWt cs hω, smul_eq_mul, mul_zero,
      Finset.sum_const_zero, sub_zero]
  have hωt0 : F16.CoxeterMatrix.geometricForm M (ω t) (ω t) ≠ 0 := by
    intro h0
    have h1 := F59.BaseApi.omP_self cs hω t
    unfold omP at h1
    rw [h0, zero_div, zero_smul, sub_zero] at h1
    have h2 := hω t t
    rw [h1, map_zero, ite_eq_left rfl] at h2
    exact zero_ne_one h2
  rw [hyexp, LinearMap.map_smul₂, smul_eq_mul] at hyt
  have hc0 : F16.CoxeterMatrix.geometricForm M (F16.simpleRoot t) y = 0 :=
    (mul_eq_zero.mp hyt).resolve_right hωt0
  rw [hc0, zero_smul] at hyexp
  rw [hyexp] at hy'
  exact sub_eq_zero.mp hy'.symm

end FFHelpers

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `W` finite, `θ` a diagram automorphism, `k = σ(h) θ`
fixing `σ(π) ω_t` and negating `z`: `z = ∑_J a_j σ(π') ω^P_j` with `π' ∈ π W_{S-t}`, `ν J = J`, `a ∘ ν = a` and
`k (σ(π') ω_j) = σ(π' w₀(S-t)) ω_{θ j}` on `J`. -/
theorem forced_flat [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    {ω : B → B →₀ ℝ} (hω : IsFundWt M ω)
    (θ : Equiv.Perm B) (hθ : ∀ i i', M (θ i) (θ i') = M i i')
    (h π : W) (t : B) (z : B →₀ ℝ)
    (hy : F16.CoxeterSystem.geometricRepresentation cs h
        (Finsupp.mapDomain θ (F16.CoxeterSystem.geometricRepresentation cs π (ω t))) =
      F16.CoxeterSystem.geometricRepresentation cs π (ω t))
    (hz : F16.CoxeterSystem.geometricRepresentation cs h (Finsupp.mapDomain θ z) = -z) :
    ∃ π' : W, π⁻¹ * π' ∈ F16.parabolic cs ({t}ᶜ : Set B) ∧
      ∃ (J : Finset B) (a : B → ℝ), t ∉ J ∧ (∀ j ∈ J, 0 < a j) ∧
        z = ∑ j ∈ J, a j • F16.CoxeterSystem.geometricRepresentation cs π' (omP M ω t j) ∧
        (∀ j ∈ J, F16.opp cs ({t}ᶜ : Set B) (θ j) ∈ J ∧ a (F16.opp cs ({t}ᶜ : Set B) (θ j)) = a j) ∧
        ∀ j ∈ J, F16.CoxeterSystem.geometricRepresentation cs h
            (Finsupp.mapDomain θ (F16.CoxeterSystem.geometricRepresentation cs π' (ω j))) =
          F16.CoxeterSystem.geometricRepresentation cs (π' * F16.longest cs ({t}ᶜ : Set B)) (ω (θ j)) := by
  -- the lift `φ` of `θ` (FF-0)
  obtain ⟨φ, hφ, htr⟩ := ff_lift cs θ hθ

  obtain ⟨hθt, hg0, hgP⟩ := ff_fixed_node cs hω θ hθ φ htr h π t hy
  obtain ⟨g, hg⟩ : ∃ g : W, g = π⁻¹ * h * φ π := ⟨_, rfl⟩
  rw [← hg] at hg0 hgP

  obtain ⟨z₁, hz₁⟩ : ∃ z₁ : B →₀ ℝ, z₁ = F16.CoxeterSystem.geometricRepresentation cs π⁻¹ z := ⟨_, rfl⟩
  have hz1 : F16.CoxeterSystem.geometricRepresentation cs g (Finsupp.mapDomain θ z₁) = -z₁ := by
    rw [hz₁, ← htr, ← F16.Glue.geometricRepresentation_mul_apply, hg, map_inv φ π, mul_inv_cancel_right,
      F16.Glue.geometricRepresentation_mul_apply, hz, map_neg]
  obtain ⟨p, hpP, hpC⟩ := F25.pfd_exists cs ({t}ᶜ : Set B) z₁
  have hp : p ∈ F16.parabolic cs ({t}ᶜ : Set B) := hpP
  obtain ⟨z₂, hz₂⟩ : ∃ z₂ : B →₀ ℝ, z₂ = F16.CoxeterSystem.geometricRepresentation cs p z₁ := ⟨_, rfl⟩
  have hdom : ∀ k ∈ ({t}ᶜ : Set B), 0 ≤ F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) z₂ := by
    rw [hz₂]
    exact hpC

  have hθω : Finsupp.mapDomain θ (ω t) = ω t := by
    rw [F59.BaseApi.mapDomain_fundWt cs hω θ hθ t, hθt]
  have hperp1 : F16.CoxeterMatrix.geometricForm M z₁ (ω t) = 0 := by
    have h1 := F16.Glue.geometricForm_geometricRepresentation cs g (Finsupp.mapDomain θ z₁)
      (Finsupp.mapDomain θ (ω t))
    rw [F59.BaseApi.form_mapDomain_mapDomain θ hθ z₁ (ω t), hz1, hθω, hg0, LinearMap.map_neg₂] at h1
    linarith
  have hpω : F16.CoxeterSystem.geometricRepresentation cs p (ω t) = ω t :=
    (F59.BaseApi.fixer_fundWt cs hω ({t} : Set B) p).mpr hp t (Set.mem_singleton t)
  have hperp2 : F16.CoxeterMatrix.geometricForm M z₂ (ω t) = 0 := by
    have h1 := F16.Glue.geometricForm_geometricRepresentation cs p z₁ (ω t)
    rw [hpω, ← hz₂, hperp1] at h1
    exact h1
  obtain ⟨a, ha⟩ : ∃ a : B → ℝ, ∀ j, a j = F16.CoxeterMatrix.geometricForm M (F16.simpleRoot j) z₂ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : Finset B, ∀ j, j ∈ J ↔ j ≠ t ∧ 0 < a j :=
    ⟨Finset.univ.filter (fun j => j ≠ t ∧ 0 < a j), fun j => by simp⟩
  have hnf : z₂ = ∑ j ∈ J, a j • omP M ω t j := ff_normal_form cs hω t z₂ hdom hperp2 a ha J hJ

  have hθP : ∀ k, k ≠ t → θ k ≠ t := fun k hk h0 => hk (θ.injective (h0.trans hθt.symm))
  have hθP' : ∀ k, k ≠ t → θ.symm k ≠ t := by
    intro k hk h0
    apply hk
    have h1 := congrArg θ h0
    rw [Equiv.apply_symm_apply, hθt] at h1
    exact h1
  have hφp : φ p ∈ F16.parabolic cs ({t}ᶜ : Set B) := ff_lift_parabolic cs θ hθt φ hφ hp
  obtain ⟨q, hq⟩ : ∃ q : W, q = p * g * (φ p)⁻¹ := ⟨_, rfl⟩
  have hqP : q ∈ F16.parabolic cs ({t}ᶜ : Set B) := by
    rw [hq]
    exact mul_mem (mul_mem hp hgP) (inv_mem hφp)
  have hqz : F16.CoxeterSystem.geometricRepresentation cs q (Finsupp.mapDomain θ z₂) = -z₂ := by
    rw [hz₂, ← htr, ← F16.Glue.geometricRepresentation_mul_apply, hq, inv_mul_cancel_right,
      F16.Glue.geometricRepresentation_mul_apply, hz1, map_neg]
  have hxdom : ∀ k ∈ ({t}ᶜ : Set B),
      0 ≤ F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) (Finsupp.mapDomain θ z₂) := by
    intro k hk
    have h1 := ff_form_mapDomain θ hθ (θ.symm k) z₂
    rw [Equiv.apply_symm_apply] at h1
    rw [h1]
    exact hdom _ (Set.mem_compl_singleton_iff.mpr (hθP' k (Set.mem_compl_singleton_iff.mp hk)))
  have hwdom : ∀ k ∈ ({t}ᶜ : Set B), 0 ≤ F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k)
      (F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs ({t}ᶜ : Set B)) (-z₂)) := by
    intro k hk
    rw [ff_form_longest cs _ hk, map_neg, neg_neg]
    exact hdom _ (F59.BaseApi.opp_mem cs _ hk)
  have hw0q : F16.longest cs ({t}ᶜ : Set B) * q ∈ F16.parabolic cs ({t}ᶜ : Set B) :=
    mul_mem (F59.BaseApi.longest_mem cs _) hqP
  have hw0qx : F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs ({t}ᶜ : Set B) * q)
      (Finsupp.mapDomain θ z₂) =
        F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs ({t}ᶜ : Set B)) (-z₂) := by
    rw [F16.Glue.geometricRepresentation_mul_apply, hqz]
  have hwx : ∀ k ∈ ({t}ᶜ : Set B), 0 ≤ F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k)
      (F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs ({t}ᶜ : Set B) * q)
        (Finsupp.mapDomain θ z₂)) := by
    rw [hw0qx]
    exact hwdom
  have hx_eq : F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs ({t}ᶜ : Set B) * q)
      (Finsupp.mapDomain θ z₂) = Finsupp.mapDomain θ z₂ :=
    F25.pfd_unique (J := ({t}ᶜ : Set B)) (x := Finsupp.mapDomain θ z₂)
      (w := F16.longest cs ({t}ᶜ : Set B) * q) cs hxdom hw0q hwx
  have hθx : Finsupp.mapDomain θ z₂ =
      F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs ({t}ᶜ : Set B)) (-z₂) :=
    hx_eq.symm.trans hw0qx
  -- `ν J = J` and `a ∘ ν = a` (compare the pairings with `α_{θ j}`)
  have hν : ∀ j ∈ J, F16.opp cs ({t}ᶜ : Set B) (θ j) ∈ J ∧
      a (F16.opp cs ({t}ᶜ : Set B) (θ j)) = a j := by
    intro j hj
    obtain ⟨hjt, hja⟩ := (hJ j).mp hj
    have hθj : θ j ∈ ({t}ᶜ : Set B) := Set.mem_compl_singleton_iff.mpr (hθP j hjt)
    have h1 : a (F16.opp cs ({t}ᶜ : Set B) (θ j)) = a j := by
      rw [ha, ha]
      have h2 := ff_form_mapDomain θ hθ j z₂
      rw [hθx, ff_form_longest cs _ hθj, map_neg, neg_neg] at h2
      exact h2
    refine ⟨(hJ _).mpr ⟨Set.mem_compl_singleton_iff.mp (F59.BaseApi.opp_mem cs _ hθj), ?_⟩, h1⟩
    rw [h1]
    exact hja

  have hstab : F16.longest cs ({t}ᶜ : Set B) * q ∈ F16.parabolic cs (({t}ᶜ : Set B) ∩
      {i | F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (Finsupp.mapDomain θ z₂) = 0}) :=
    (F25.pfd_stab (J := ({t}ᶜ : Set B)) (x := Finsupp.mapDomain θ z₂)
      (w := F16.longest cs ({t}ᶜ : Set B) * q) cs hxdom hw0q).mp hx_eq
  have hfix : ∀ j ∈ J, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs ({t}ᶜ : Set B) * q)
      (ω (θ j)) = ω (θ j) := by
    intro j hj
    obtain ⟨_, hja⟩ := (hJ j).mp hj
    have hsub : (({t}ᶜ : Set B) ∩
        {i | F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (Finsupp.mapDomain θ z₂) = 0}) ⊆
          ({θ j} : Set B)ᶜ := by
      rintro i ⟨_, hi⟩ hij
      rw [Set.mem_singleton_iff] at hij
      rw [Set.mem_ofPred_eq, hij, ff_form_mapDomain θ hθ, ← ha] at hi
      linarith
    have hmem : F16.longest cs ({t}ᶜ : Set B) * q ∈ F16.parabolic cs ({θ j} : Set B)ᶜ :=
      Subgroup.closure_mono (Set.image_mono (f := cs.simple) hsub) hstab
    exact (F59.BaseApi.fixer_fundWt cs hω ({θ j} : Set B) _).mpr hmem (θ j) (Set.mem_singleton _)
  have hlast : ∀ j ∈ J, F16.CoxeterSystem.geometricRepresentation cs h
      (Finsupp.mapDomain θ (F16.CoxeterSystem.geometricRepresentation cs (π * p⁻¹) (ω j))) =
        F16.CoxeterSystem.geometricRepresentation cs (π * p⁻¹ * F16.longest cs ({t}ᶜ : Set B)) (ω (θ j)) := by
    intro j hj
    rw [← htr, F59.BaseApi.mapDomain_fundWt cs hω θ hθ j, ← F16.Glue.geometricRepresentation_mul_apply]
    have hw : h * φ (π * p⁻¹) = π * p⁻¹ * F16.longest cs ({t}ᶜ : Set B) *
        (F16.longest cs ({t}ᶜ : Set B) * q) := by
      rw [mul_assoc (π * p⁻¹), ← mul_assoc (F16.longest cs ({t}ᶜ : Set B)) (F16.longest cs ({t}ᶜ : Set B)) q,
        F59.BaseApi.longest_mul_self cs ({t}ᶜ : Set B), one_mul, hq, hg, map_mul, map_inv]
      simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]
    rw [hw, F16.Glue.geometricRepresentation_mul_apply cs (π * p⁻¹ * F16.longest cs ({t}ᶜ : Set B))
      (F16.longest cs ({t}ᶜ : Set B) * q), hfix j hj]
  -- assemble with `π' := π p⁻¹`
  have hzz : z = F16.CoxeterSystem.geometricRepresentation cs (π * p⁻¹) z₂ := by
    rw [hz₂, hz₁, F16.Glue.geometricRepresentation_mul_apply cs π p⁻¹,
      F16.Glue.geometricRepresentation_inv_apply_apply, F16.Glue.geometricRepresentation_apply_inv_apply]
  refine ⟨π * p⁻¹, ?_, J, a, ?_, ?_, ?_, hν, hlast⟩
  · rw [inv_mul_cancel_left]
    exact inv_mem hp
  · intro htJ
    exact ((hJ t).mp htJ).1 rfl
  · intro j hj
    exact ((hJ j).mp hj).2
  · rw [hzz, hnf, map_sum]
    simp only [map_smul]

end Exports

end F59.Flat
