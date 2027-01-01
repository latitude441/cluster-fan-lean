/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base024.Glue
public import Library.Base024.Dual

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F24

namespace Frame

attribute [local instance high] Finset.decidableDforallFinset

open F1

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `α_i (j) = 0` for `i ≠ j`. -/
theorem simpleRoot_apply_of_ne {i j : B} (h : i ≠ j) : simpleRoot i j = 0 := by
  classical
  simp only [Glue.simpleRoot_def, Finsupp.single_apply, h, ↓reduceIte]

/-- `thetaV θ α_i = α_{θ i}`. -/
theorem thetaV_simpleRoot (θ : Equiv.Perm B) (i : B) :
    thetaV θ (simpleRoot i) = simpleRoot (θ i) := by
  simp only [thetaV, simpleRoot, Finsupp.domLCongr_single]

/-- A permutation `θ` of the nodes preserving `M` preserves the form: `B(θ u, θ v) = B(u, v)`. -/
theorem geometricForm_thetaV (θ : Equiv.Perm B) (hM : ∀ i j, M (θ i) (θ j) = M i j)
    (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (thetaV θ u) (thetaV θ v) =
      CoxeterMatrix.geometricForm M u v := by
  induction u using Finsupp.induction_linear
  · simp only [map_zero, LinearMap.zero_apply]
  · rename_i f g hf hg
    simp only [map_add, LinearMap.add_apply, hf, hg]
  · rename_i a b
    induction v using Finsupp.induction_linear
    · simp only [map_zero]
    · rename_i f g hf hg
      simp only [map_add, hf, hg]
    · rename_i c d
      simp only [thetaV, Finsupp.domLCongr_single, Glue.geometricForm_single_single, hM]

/-- The fundamental weights are permuted by a diagram automorphism: -/
theorem thetaV_fundamentalWeight [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (θ : Equiv.Perm B)
    (hM : ∀ i j, M (θ i) (θ j) = M i j) (r : B) :
    thetaV θ (ω r) = ω (θ r) := by
  have hω' : IsFundamentalWeights M (fun r => (thetaV θ).symm (ω (θ r))) := by
    intro i j
    show CoxeterMatrix.geometricForm M (simpleRoot j) ((thetaV θ).symm (ω (θ i))) =
      if j = i then 1 else 0
    have h := geometricForm_thetaV θ hM (simpleRoot j) ((thetaV θ).symm (ω (θ i)))
    rw [LinearEquiv.apply_symm_apply, thetaV_simpleRoot, hω (θ i) (θ j)] at h
    rw [← h]
    by_cases hji : j = i
    · subst hji
      simp
    · have hθji : θ j ≠ θ i := fun h' => hji (θ.injective h')
      simp [hji, hθji]
  have h : ω r = (thetaV θ).symm (ω (θ r)) :=
    congrFun (Glue.isFundamentalWeights_unique cs hω hω') r
  rw [h, LinearEquiv.apply_symm_apply]

/-- Expansion of the form in its first argument: `B(u, p) = ∑_i u_i B(α_i, p)`. -/
theorem geometricForm_eq_sum_left [Fintype B] (u p : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M u p =
      ∑ i, u i * CoxeterMatrix.geometricForm M (simpleRoot i) p := by
  classical
  induction u using Finsupp.induction_linear
  · simp only [LinearMap.BilinForm.zero_left, Finsupp.coe_zero, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero]
  · rename_i f g hf hg
    simp only [LinearMap.BilinForm.add_left, hf, hg, Finsupp.add_apply, add_mul,
      Finset.sum_add_distrib]
  · rename_i a b
    rw [Finset.sum_eq_single a]
    · have hs : Finsupp.single a b = b • simpleRoot a := by
        rw [Glue.simpleRoot_def, Finsupp.smul_single_one]
      rw [Finsupp.single_eq_same, hs, LinearMap.BilinForm.smul_left]
    · intro k _ hk
      simp only [Finsupp.single_apply, Ne.symm hk, ↓reduceIte, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ a) h

/-- `B(u, ω_s) = u_s` (the coefficients of `u` in the simple roots are read off by the fundamental
weights). -/
theorem geometricForm_fundamentalWeight_right [Fintype B] [DecidableEq B] {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (u : B →₀ ℝ) (s : B) :
    CoxeterMatrix.geometricForm M u (ω s) = u s := by
  rw [geometricForm_eq_sum_left]
  simp only [hω s, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/--
`B(α_i, z) = 0` for every `i` forces `z = 0`. -/
theorem eq_zero_of_forall_simpleRoot [Finite W] [Fintype B] (cs : CoxeterSystem M W)
    (z : B →₀ ℝ) (h : ∀ i, CoxeterMatrix.geometricForm M (simpleRoot i) z = 0) : z = 0 := by
  by_contra hz
  have hpos := Glue.geometricForm_pos cs z hz
  rw [geometricForm_eq_sum_left] at hpos
  simp only [h, mul_zero, Finset.sum_const_zero, lt_self_iff_false] at hpos

/-- `B(u, x) = u_t - u_{θ t}` for `x = ω_t - ω_{θ t}`. -/
theorem geometricForm_x [Fintype B] [DecidableEq B] {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (θ : Equiv.Perm B) (t : B) (u : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M u (ω t - ω (θ t)) = u t - u (θ t) := by
  rw [LinearMap.BilinForm.sub_right, geometricForm_fundamentalWeight_right hω,
    geometricForm_fundamentalWeight_right hω]

/-- (b2), the inclusion `⊇` on generators: `α_k` (`k ≠ t, θ t`) and a `θ`-fixed `β` are orthogonal to
`x = ω_t - ω_{θ t}`. -/
theorem gen_perp [Fintype B] [DecidableEq B] {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (θ : Equiv.Perm B) (t : B) (β : B →₀ ℝ)
    (hθβ : thetaV θ β = β) :
    ∀ s ∈ simpleRoot '' {k | k ≠ t ∧ k ≠ θ t} ∪ {β},
      CoxeterMatrix.geometricForm M s (ω t - ω (θ t)) = 0 := by
  rintro s (⟨k, ⟨hkt, hkθ⟩, rfl⟩ | hs)
  · rw [geometricForm_x hω, simpleRoot_apply_of_ne hkt, simpleRoot_apply_of_ne hkθ, sub_self]
  · rw [Set.mem_singleton_iff.1 hs, geometricForm_x hω]
    have h := Glue.thetaV_apply_apply θ β t
    rw [hθβ] at h
    rw [h, sub_self]

/-- (b2), the inclusion `⊆`: a vector orthogonal to `x` lies in the span of the `α_k` (`k ≠ t, θ t`) and `β`.
(`u := v - (v_t / β_t) β` has `u_t = 0` and `u_{θ t} = u_t - B(u, x) = 0`, so `u` is a combination of the
`α_k`, `k ≠ t, θ t`.) -/
theorem mem_span_of_perp [Fintype B] [DecidableEq B] {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (θ : Equiv.Perm B) (t : B) (β : B →₀ ℝ)
    (hθβ : thetaV θ β = β) (hβt : β t ≠ 0) (v : B →₀ ℝ)
    (hv : CoxeterMatrix.geometricForm M v (ω t - ω (θ t)) = 0) :
    v ∈ Submodule.span ℝ (simpleRoot '' {k | k ≠ t ∧ k ≠ θ t} ∪ {β}) := by
  have key : ∀ u : B →₀ ℝ, u t = 0 → u (θ t) = 0 →
      u ∈ Submodule.span ℝ (simpleRoot '' {k | k ≠ t ∧ k ≠ θ t} ∪ {β}) := by
    intro u hut huθ
    rw [← Finsupp.univ_sum_single u]
    refine Submodule.sum_mem _ (fun k _ => ?_)
    by_cases hkt : k = t
    · rw [hkt, hut, Finsupp.single_zero]
      exact Submodule.zero_mem _
    by_cases hkθ : k = θ t
    · rw [hkθ, huθ, Finsupp.single_zero]
      exact Submodule.zero_mem _
    have hs : Finsupp.single k (u k) = u k • simpleRoot k := by
      rw [Glue.simpleRoot_def, Finsupp.smul_single_one]
    rw [hs]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨k, ⟨hkt, hkθ⟩, rfl⟩))
  have hβperp : CoxeterMatrix.geometricForm M β (ω t - ω (θ t)) = 0 :=
    gen_perp hω θ t β hθβ β (Or.inr rfl)
  have hut : (v - (v t / β t) • β) t = 0 := by
    rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, div_mul_cancel₀ (v t) hβt, sub_self]
  have hu_perp : CoxeterMatrix.geometricForm M (v - (v t / β t) • β) (ω t - ω (θ t)) = 0 := by
    rw [LinearMap.BilinForm.sub_left, LinearMap.BilinForm.smul_left, hv, hβperp, mul_zero,
      sub_zero]
  have huθ : (v - (v t / β t) • β) (θ t) = 0 := by
    have h := geometricForm_x hω θ t (v - (v t / β t) • β)
    rw [hu_perp, hut] at h
    linarith
  have hβmem : β ∈ Submodule.span ℝ (simpleRoot '' {k | k ≠ t ∧ k ≠ θ t} ∪ {β}) :=
    Submodule.subset_span (Or.inr rfl)
  have hmem := Submodule.add_mem _ (key _ hut huθ) (Submodule.smul_mem _ (v t / β t) hβmem)
  rwa [sub_add_cancel] at hmem

/-- The chamber step of (c): a nonzero `p` in the closed chamber whose orthogonal complement is spanned by
roots orthogonal to `p` is a positive multiple of one fundamental weight. two
such indices `r ≠ r'` would give `B(α_{r'}, p) α_r - B(α_r, p) α_{r'} ⊥ p` with a nonzero `r`-coordinate. -/
theorem eq_smul_fundamentalWeight_of_perp [DecidableEq B] [Finite W] [Fintype B]
    (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (p : B →₀ ℝ)
    (hp : p ∈ closedChamber M) (hp0 : p ≠ 0)
    (H : ∀ v, CoxeterMatrix.geometricForm M v p = 0 →
      v ∈ Submodule.span ℝ {γ | γ ∈ roots cs ∧ CoxeterMatrix.geometricForm M γ p = 0}) :
    ∃ r, 0 < CoxeterMatrix.geometricForm M (simpleRoot r) p ∧
      p = CoxeterMatrix.geometricForm M (simpleRoot r) p • ω r := by
  have hc : ∀ i, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot i) p :=
    (Glue.mem_closedChamber_iff M p).1 hp
  have hroot : ∀ γ ∈ roots cs, CoxeterMatrix.geometricForm M γ p = 0 →
      ∀ i, CoxeterMatrix.geometricForm M (simpleRoot i) p ≠ 0 → γ i = 0 := by
    intro γ hγ hγp i hi
    rw [geometricForm_eq_sum_left] at hγp
    rcases (Glue.root_nonneg_or_nonpos cs γ hγ).1 with hnn | hnp
    · have h0 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ => mul_nonneg (hnn k) (hc k))).1 hγp i (Finset.mem_univ i)
      exact (mul_eq_zero.1 h0).resolve_right hi
    · have h0 := (Finset.sum_eq_zero_iff_of_nonpos
        (fun k _ => mul_nonpos_of_nonpos_of_nonneg (hnp k) (hc k))).1 hγp i (Finset.mem_univ i)
      exact (mul_eq_zero.1 h0).resolve_right hi
  have hperp : ∀ v, CoxeterMatrix.geometricForm M v p = 0 →
      ∀ i, CoxeterMatrix.geometricForm M (simpleRoot i) p ≠ 0 → v i = 0 := by
    intro v hv
    have hmem : v ∈ Finsupp.supported ℝ ℝ
        {i | CoxeterMatrix.geometricForm M (simpleRoot i) p = 0} := by
      refine (Submodule.span_le.2 ?_) (H v hv)
      rintro γ ⟨hγ, hγp⟩
      rw [SetLike.mem_coe, Finsupp.mem_supported']
      intro i hi
      exact hroot γ hγ hγp i hi
    intro i hi
    exact (Finsupp.mem_supported' ℝ v).1 hmem i hi
  have huniq : ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot i) p ≠ 0 →
      CoxeterMatrix.geometricForm M (simpleRoot j) p ≠ 0 → i = j := by
    intro i j hi hj
    by_contra hij
    have hv : CoxeterMatrix.geometricForm M
        (CoxeterMatrix.geometricForm M (simpleRoot j) p • simpleRoot i -
          CoxeterMatrix.geometricForm M (simpleRoot i) p • simpleRoot j) p = 0 := by
      rw [LinearMap.BilinForm.sub_left, LinearMap.BilinForm.smul_left,
        LinearMap.BilinForm.smul_left]
      ring
    have h0 := hperp _ hv i hi
    rw [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
      Glue.simpleRoot_apply_self, simpleRoot_apply_of_ne (Ne.symm hij), mul_one, mul_zero,
      sub_zero] at h0
    exact hj h0
  obtain ⟨r, hr⟩ : ∃ r, CoxeterMatrix.geometricForm M (simpleRoot r) p ≠ 0 := by
    by_contra hall
    exact hp0 (eq_zero_of_forall_simpleRoot cs p (fun i => by
      by_contra hi
      exact hall ⟨i, hi⟩))
  refine ⟨r, lt_of_le_of_ne (hc r) (Ne.symm hr), ?_⟩
  have hz : p - CoxeterMatrix.geometricForm M (simpleRoot r) p • ω r = 0 := by
    apply eq_zero_of_forall_simpleRoot cs
    intro i
    rw [LinearMap.BilinForm.sub_right, LinearMap.BilinForm.smul_right, hω r i]
    by_cases hir : i = r
    · subst hir
      simp
    · have hi0 : CoxeterMatrix.geometricForm M (simpleRoot i) p = 0 := by
        by_contra hi
        exact hir (huniq i r hi hr)
      simp [hir, hi0]
  exact sub_eq_zero.1 hz

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `θ` a permutation of `B` preserving `M` (a diagram
automorphism), `T` a `θ`-stable set of nodes, and `u₁ : Then `u₁ ∈ W_{B \ T}`. (Neither
colour-preservation nor irreducibility nor `θ² = 1` is used: -/
theorem frameCentre_a [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (θ : Equiv.Perm B) (hM : ∀ i j, M (θ i) (θ j) = M i j)
    (T : Set B) (hT : ∀ i, θ i ∈ T ↔ i ∈ T) (u₁ : W)
    (hu₁ : ∀ r ∈ T, CoxeterSystem.geometricRepresentation cs u₁ (thetaV θ (ω r)) = ω (θ r)) :
    u₁ ∈ parabolic cs Tᶜ := by
  have hfix : ∀ s ∈ T, CoxeterSystem.geometricRepresentation cs u₁ (ω s) = ω s := by
    intro s hs
    have hs' : θ.symm s ∈ T := (hT (θ.symm s)).1 (by rw [Equiv.apply_symm_apply]; exact hs)
    have h := hu₁ (θ.symm s) hs'
    rw [thetaV_fundamentalWeight cs hω θ hM, Equiv.apply_symm_apply] at h
    exact h
  exact (Glue.fixer_fundamentalWeights cs hω T u₁).1 hfix

/-- Setting
of (a) with `θ` an involution and `t ∈ T`: `x = ω_t - ω_{θ t}` satisfies `-(σ(u₁) (θ x)) = x`. Only `θ² = 1`, the
`θ`-stability of `T` and the hypothesis on `u₁` are used; `hM`, finiteness and the fundamental-weight property
of `ω` are not, and are dropped (the strongest true form). -/
theorem frameCentre_b1 (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) (θ : Equiv.Perm B)
    (hθ : ∀ i, θ (θ i) = i) (T : Set B) (hT : ∀ i, θ i ∈ T ↔ i ∈ T) (t : B) (ht : t ∈ T) (u₁ : W)
    (hu₁ : ∀ r ∈ T, CoxeterSystem.geometricRepresentation cs u₁ (thetaV θ (ω r)) = ω (θ r)) :
    -(CoxeterSystem.geometricRepresentation cs u₁ (thetaV θ (ω t - ω (θ t)))) = ω t - ω (θ t) := by
  have h1 := hu₁ t ht
  have h2 := hu₁ (θ t) ((hT t).2 ht)
  rw [hθ t] at h2
  rw [map_sub, map_sub, h1, h2, neg_sub]

/-- For `x = ω_t - ω_{θ t}`:
`x^⊥ = span ({α_k : k ≠ t, θ t} ∪ {β})`. The library's `θ t ≠ t` is not needed and is dropped (the strongest
true form: for `θ t = t` both sides are the whole space). -/
theorem frameCentre_b2 [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (θ : Equiv.Perm B) (t : B) (β : B →₀ ℝ)
    (hβ : β ∈ roots cs) (hθβ : thetaV θ β = β) (hβt : β t ≠ 0) :
    {v : B →₀ ℝ | CoxeterMatrix.geometricForm M v (ω t - ω (θ t)) = 0} =
      (Submodule.span ℝ (simpleRoot '' {k | k ≠ t ∧ k ≠ θ t} ∪ {β}) : Set (B →₀ ℝ)) := by
  have : Finite B := Glue.finite_index cs
  have : Fintype B := Fintype.ofFinite B
  ext v
  constructor
  · intro hv
    exact SetLike.mem_coe.2 (mem_span_of_perp hω θ t β hθβ hβt v hv)
  · intro hv
    have hle : Submodule.span ℝ (simpleRoot '' {k | k ≠ t ∧ k ≠ θ t} ∪ {β}) ≤
        LinearMap.ker (LinearMap.flip (CoxeterMatrix.geometricForm M) (ω t - ω (θ t))) := by
      rw [Submodule.span_le]
      intro s hs
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.flip_apply]
      exact gen_perp hω θ t β hθβ s hs
    have h := hle (SetLike.mem_coe.1 hv)
    rw [LinearMap.mem_ker, LinearMap.flip_apply] at h
    exact h

/--
for `θ t ≠ t` and `y = ±(ω_t - ω_{θ t})` there are `g ∈ W`, `r ∈ B` and `c > 0` with `σ(g) y = c ω_r`. -/
theorem frameCentre_c [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (θ : Equiv.Perm B) (t : B) (htθ : θ t ≠ t)
    (hBP : ∃ β ∈ roots cs, thetaV θ β = β ∧ β t ≠ 0) :
    ∀ y ∈ ({ω t - ω (θ t), -(ω t - ω (θ t))} : Set (B →₀ ℝ)),
      ∃ (g : W) (r : B) (c : ℝ), 0 < c ∧ CoxeterSystem.geometricRepresentation cs g y = c • ω r := by
  have : Finite B := Glue.finite_index cs
  have : Fintype B := Fintype.ofFinite B
  obtain ⟨β, hβ, hθβ, hβt⟩ := hBP
  intro y hy
  have hy' : y = ω t - ω (θ t) ∨ y = -(ω t - ω (θ t)) := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hy
  -- `y^⊥ = x^⊥`
  have hyx : ∀ v, CoxeterMatrix.geometricForm M v y = 0 ↔
      CoxeterMatrix.geometricForm M v (ω t - ω (θ t)) = 0 := by
    intro v
    rcases hy' with h | h
    · rw [h]
    · rw [h, LinearMap.BilinForm.neg_right, neg_eq_zero]
  -- `x ≠ 0` (`B(α_t, x) = 1`), so `y ≠ 0`
  have hx0 : ω t - ω (θ t) ≠ 0 := by
    intro h0
    have h1 := geometricForm_x hω θ t (simpleRoot t)
    rw [h0, map_zero, Glue.simpleRoot_apply_self, simpleRoot_apply_of_ne (Ne.symm htθ),
      sub_zero] at h1
    exact zero_ne_one h1
  have hy0 : y ≠ 0 := by
    rcases hy' with h | h
    · rw [h]
      exact hx0
    · rw [h]
      exact neg_ne_zero.2 hx0

  obtain ⟨g, hg⟩ := Glue.exists_mem_closedChamber cs y
  have hp0 : CoxeterSystem.geometricRepresentation cs g y ≠ 0 := by
    intro h0
    apply hy0
    apply Glue.geometricRepresentation_apply_injective cs g
    rw [h0, map_zero]
  -- `p^⊥ = σ(g) (x^⊥)` is spanned by the roots `σ(g) α_k` (`k ≠ t, θ t`) and `σ(g) β`, all orthogonal to `p`
  have H : ∀ v, CoxeterMatrix.geometricForm M v (CoxeterSystem.geometricRepresentation cs g y) = 0 →
      v ∈ Submodule.span ℝ {γ | γ ∈ roots cs ∧
        CoxeterMatrix.geometricForm M γ (CoxeterSystem.geometricRepresentation cs g y) = 0} := by
    intro v hv
    have hu : CoxeterMatrix.geometricForm M
        (CoxeterSystem.geometricRepresentation cs g⁻¹ v) y = 0 := by
      rw [← Glue.geometricForm_geometricRepresentation cs g
          (CoxeterSystem.geometricRepresentation cs g⁻¹ v) y,
        Glue.geometricRepresentation_apply_inv_apply]
      exact hv
    have hspan := mem_span_of_perp hω θ t β hθβ hβt _ ((hyx _).1 hu)
    have hv' : v ∈ Submodule.map (CoxeterSystem.geometricRepresentation cs g)
        (Submodule.span ℝ (simpleRoot '' {k | k ≠ t ∧ k ≠ θ t} ∪ {β})) :=
      Submodule.mem_map.2 ⟨_, hspan, Glue.geometricRepresentation_apply_inv_apply cs g v⟩
    rw [Submodule.map_span] at hv'
    refine Submodule.span_mono ?_ hv'
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨Glue.geometricRepresentation_mem_roots cs g ?_, ?_⟩
    · rcases hs with ⟨k, _, rfl⟩ | hs
      · exact Glue.simpleRoot_mem_roots cs k
      · rw [Set.mem_singleton_iff.1 hs]
        exact hβ
    · rw [Glue.geometricForm_geometricRepresentation cs g s y, hyx]
      exact gen_perp hω θ t β hθβ s hs
  obtain ⟨r, hr, hpr⟩ := eq_smul_fundamentalWeight_of_perp cs hω _ hg hp0 H
  exact ⟨g, r, _, hr, hpr⟩

end Exports

end Frame

end F24
