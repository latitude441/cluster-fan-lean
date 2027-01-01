/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base006.Defs
public import Library.Base001.Chain

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F6.Split

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type} [LinearOrder V]

/-! ## 1. Faces with exactly `p` caps -/

/-- (suggested): for `p ≥ 1`, the faces of `K_{≤p}` not in `K_{≤p-1}` are the faces with exactly `p`
caps. -/
theorem mem_sdiff_stage (Δ : Finset (Finset V)) (C : Finset V) (p : ℕ) (hp : 1 ≤ p) (s : Finset V) :
    s ∈ stage Δ C p \ stage Δ C (p - 1) ↔ s ∈ Δ ∧ (s ∩ C).card = p := by
  simp only [Finset.mem_sdiff, stage, Finset.mem_filter]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, ?_⟩
    by_contra hne
    exact h3 ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, h2.le⟩, ?_⟩
    rintro ⟨-, h4⟩
    omega

/-! ## 2. The sign twist -/

/-- (suggested): the sign twist. -/
theorem sign_twist (τ σ : Finset V) (v : V) (hvσ : v ∉ σ) (hvτ : v ∉ τ) (hd : Disjoint τ σ) :
    sign (τ ∪ insert v σ) v * theta (insert v σ) τ = sign (insert v σ) v * theta σ τ := by
  have hd' : Disjoint τ (insert v σ) := Finset.disjoint_insert_right.2 ⟨hvτ, hd⟩
  rw [F1.Chain.sign_union τ (insert v σ) v hd', F1.Chain.theta_insert_left σ τ v hvσ]
  have h := F1.Chain.sign_mul_self τ v
  linear_combination (sign (insert v σ) v * theta σ τ) * h

/-- `θ(σ, τ)² = 1`. -/
theorem theta_mul_self (σ τ : Finset V) : theta σ τ * theta σ τ = 1 := by
  unfold F1.theta
  rw [← mul_pow]
  norm_num

/-! ## 3. The face bijection -/

/-- `(τ ∪ σ) ∩ C = τ` for `τ ⊆ C`, `σ ∩ C = ∅`. -/
theorem union_inter_cap {C τ σ : Finset V} (hτ : τ ⊆ C) (hσ : Disjoint σ C) : (τ ∪ σ) ∩ C = τ := by
  rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hτ,
    Finset.disjoint_iff_inter_eq_empty.1 hσ, Finset.union_empty]

/-- `(τ ∪ σ) \ C = σ` for `τ ⊆ C`, `σ ∩ C = ∅`. -/
theorem union_sdiff_cap {C τ σ : Finset V} (hτ : τ ⊆ C) (hσ : Disjoint σ C) : (τ ∪ σ) \ C = σ := by
  rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.2 hτ,
    Finset.sdiff_eq_self_of_disjoint hσ, Finset.empty_union]

/-- a cap face lies in `C`. -/
theorem subset_of_mem_capFaces {Δ : Finset (Finset V)} {C : Finset V} {p : ℕ} {τ : Finset V}
    (h : τ ∈ capFaces Δ C p) : τ ⊆ C := by
  rw [capFaces, Finset.mem_filter] at h
  exact h.2.1

/-- a cap face of `capFaces Δ C p` has `p` vertices. -/
theorem card_of_mem_capFaces {Δ : Finset (Finset V)} {C : Finset V} {p : ℕ} {τ : Finset V}
    (h : τ ∈ capFaces Δ C p) : τ.card = p := by
  rw [capFaces, Finset.mem_filter] at h
  exact h.2.2

/-- a face of a cap link has no cap vertex. -/
theorem disjoint_of_mem_capLink {Δ : Finset (Finset V)} {C τ : Finset V} {q : ℤ} {σ : Finset V}
    (h : σ ∈ faces (capLink Δ C τ) q) : Disjoint σ C := by
  rw [faces, Finset.mem_filter, capLink, Finset.mem_filter] at h
  exact h.1.2

/-- the forward map of the face bijection lands where it should. -/
theorem split_fwd (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ) (p : ℕ) (hp : 1 ≤ p)
    (n q : ℤ) (h : n = q + p) {s : Finset V} (hs : s ∈ faces (stage Δ C p \ stage Δ C (p - 1)) n) :
    s ∩ C ∈ capFaces Δ C p ∧ s \ C ∈ faces (capLink Δ C (s ∩ C)) q := by
  rw [faces, Finset.mem_filter, mem_sdiff_stage Δ C p hp] at hs
  obtain ⟨⟨hsΔ, hcard⟩, hsn⟩ := hs
  refine ⟨?_, ?_⟩
  · rw [capFaces, Finset.mem_filter]
    exact ⟨hΔ.2 s hsΔ _ Finset.inter_subset_left, Finset.inter_subset_right, hcard⟩
  · rw [faces, Finset.mem_filter, capLink, Finset.mem_filter, link, Finset.mem_filter,
      Finset.sdiff_union_inter]
    refine ⟨⟨⟨hΔ.2 s hsΔ _ Finset.sdiff_subset, Finset.disjoint_sdiff_inter s C, hsΔ⟩,
      Finset.sdiff_disjoint⟩, ?_⟩
    have hc := Finset.card_sdiff_add_card_inter s C
    omega

/-- the inverse map of the face bijection lands where it should. -/
theorem split_inv (Δ : Finset (Finset V)) (C : Finset V) (p : ℕ) (hp : 1 ≤ p)
    (n q : ℤ) (h : n = q + p) {τ σ : Finset V} (hτ : τ ∈ capFaces Δ C p)
    (hσ : σ ∈ faces (capLink Δ C τ) q) :
    τ ∪ σ ∈ faces (stage Δ C p \ stage Δ C (p - 1)) n := by
  rw [capFaces, Finset.mem_filter] at hτ
  rw [faces, Finset.mem_filter, capLink, Finset.mem_filter, link, Finset.mem_filter] at hσ
  obtain ⟨-, hτC, hτc⟩ := hτ
  obtain ⟨⟨⟨-, hστ, hστΔ⟩, hσC⟩, hσq⟩ := hσ
  rw [faces, Finset.mem_filter, mem_sdiff_stage Δ C p hp, union_inter_cap hτC hσC,
    Finset.card_union_of_disjoint hστ.symm]
  refine ⟨⟨?_, hτc⟩, ?_⟩
  · rw [Finset.union_comm]
    exact hστΔ
  · push_cast
    omega

/-- (suggested): the face bijection `s ↦ (s ∩ C, s \ C)` for `n = q + p`. -/
noncomputable def faceSplit (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ) (p : ℕ) (hp : 1 ≤ p)
    (n q : ℤ) (h : n = q + p) :
    faces (stage Δ C p \ stage Δ C (p - 1)) n ≃
      Σ τ : capFaces Δ C p, faces (capLink Δ C (τ : Finset V)) q where
  toFun s := ⟨⟨(s : Finset V) ∩ C, (split_fwd Δ C hΔ p hp n q h s.2).1⟩,
    ⟨(s : Finset V) \ C, (split_fwd Δ C hΔ p hp n q h s.2).2⟩⟩
  invFun x := ⟨(x.1 : Finset V) ∪ (x.2 : Finset V), split_inv Δ C p hp n q h x.1.2 x.2.2⟩
  left_inv s := Subtype.ext (by
    show (s : Finset V) ∩ C ∪ (s : Finset V) \ C = s
    rw [Finset.union_comm, Finset.sdiff_union_inter])
  right_inv x :=
    Sigma.subtype_ext
      (Subtype.ext (union_inter_cap (subset_of_mem_capFaces x.1.2) (disjoint_of_mem_capLink x.2.2)))
      (union_sdiff_cap (subset_of_mem_capFaces x.1.2) (disjoint_of_mem_capLink x.2.2))

/-- the underlying Finset of an inverse image of the face bijection. -/
theorem faceSplit_symm_coe (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ) (p : ℕ) (hp : 1 ≤ p)
    (n q : ℤ) (h : n = q + p) (x : Σ τ : capFaces Δ C p, faces (capLink Δ C (τ : Finset V)) q) :
    (((faceSplit Δ C hΔ p hp n q h).symm x : faces (stage Δ C p \ stage Δ C (p - 1)) n) : Finset V) =
      (x.1 : Finset V) ∪ (x.2 : Finset V) :=
  rfl

/-! ## 4. The chain isomorphism -/

/-- the sign-twisted chain isomorphism `Φ y (s) = θ(s \ C, s ∩ C) · y_{s ∩ C}(s \ C)`. -/
noncomputable def phi (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ) (p : ℕ) (hp : 1 ≤ p)
    (n q : ℤ) (h : n = q + p) :
    ((τ : capFaces Δ C p) → Chains (capLink Δ C (τ : Finset V)) q) ≃ₗ[ℤ]
      relChains (stage Δ C p) (stage Δ C (p - 1)) n where
  toFun y s := theta ((faceSplit Δ C hΔ p hp n q h s).2 : Finset V)
      ((faceSplit Δ C hΔ p hp n q h s).1 : Finset V) *
    y (faceSplit Δ C hΔ p hp n q h s).1 (faceSplit Δ C hΔ p hp n q h s).2
  invFun x τ σ := theta (σ : Finset V) (τ : Finset V) * x ((faceSplit Δ C hΔ p hp n q h).symm ⟨τ, σ⟩)
  map_add' y y' := by
    funext s
    simp only [Pi.add_apply, mul_add]
  map_smul' r y := by
    funext s
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  left_inv y := by
    funext τ σ
    dsimp only
    rw [Equiv.apply_symm_apply]
    dsimp only
    rw [← mul_assoc, theta_mul_self, one_mul]
  right_inv x := by
    funext s
    dsimp only
    rw [Sigma.eta, Equiv.symm_apply_apply, ← mul_assoc, theta_mul_self, one_mul]

/-- `Φ y (e⁻¹ (τ, σ)) = θ(σ, τ) · y_τ(σ)`. -/
theorem phi_apply_symm (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ) (p : ℕ) (hp : 1 ≤ p)
    (n q : ℤ) (h : n = q + p) (y : (τ : capFaces Δ C p) → Chains (capLink Δ C (τ : Finset V)) q)
    (x : Σ τ : capFaces Δ C p, faces (capLink Δ C (τ : Finset V)) q) :
    phi Δ C hΔ p hp n q h y ((faceSplit Δ C hΔ p hp n q h).symm x) =
      theta (x.2 : Finset V) (x.1 : Finset V) * y x.1 x.2 := by
  have hφ : ∀ s, phi Δ C hΔ p hp n q h y s =
      theta ((faceSplit Δ C hΔ p hp n q h s).2 : Finset V)
        ((faceSplit Δ C hΔ p hp n q h s).1 : Finset V) *
      y (faceSplit Δ C hΔ p hp n q h s).1 (faceSplit Δ C hΔ p hp n q h s).2 := fun s => rfl
  rw [hφ, Equiv.apply_symm_apply]

/-! ## 5. The commutation with the boundary -/

/-- Auxiliary statement. -/
theorem bd_apply_sum (K : Finset (Finset V)) (m n : ℤ) (c : Chains K m) (t : faces K n) :
    bd K m n c t = ∑ s : faces K m, bdMatrix K m n t s * c s := by
  simp [bd, Matrix.mulVec, dotProduct]

/-- off the diagonal block (different cap parts of the same size) the boundary entry vanishes. -/
theorem entry_off (C τ τ0 σ σ' : Finset V) (hτC : τ ⊆ C) (hτ0C : τ0 ⊆ C) (hc : τ.card = τ0.card)
    (hσC : Disjoint σ C) (hσ'C : Disjoint σ' C) (hne : τ ≠ τ0) :
    (∑ v ∈ τ ∪ σ, if (τ ∪ σ).erase v = τ0 ∪ σ' then sign (τ ∪ σ) v else 0) = 0 := by
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [ite_eq_right_iff]
  intro hv
  exfalso
  have h1 : ((τ ∪ σ).erase v) ∩ C = τ.erase v := by
    rw [Finset.erase_inter, union_inter_cap hτC hσC]
  have h2 : τ.erase v = τ0 := by
    rw [← h1, hv, union_inter_cap hτ0C hσ'C]
  by_cases hvτ : v ∈ τ
  · have h3 := Finset.card_erase_of_mem hvτ
    have hpos := Finset.card_pos.2 ⟨v, hvτ⟩
    rw [h2] at h3
    omega
  · rw [Finset.erase_eq_of_notMem hvτ] at h2
    exact hne h2

/-- on the diagonal block the boundary entry is the cap-link entry, up to the twist. -/
theorem entry_on (C τ σ σ' : Finset V) (hτC : τ ⊆ C) (hσC : Disjoint σ C) (hσ'C : Disjoint σ' C) :
    (∑ v ∈ τ ∪ σ, if (τ ∪ σ).erase v = τ ∪ σ' then sign (τ ∪ σ) v else 0) * theta σ τ =
      theta σ' τ * ∑ v ∈ σ, if σ.erase v = σ' then sign σ v else 0 := by
  have hd : Disjoint τ σ := Finset.disjoint_of_subset_left hτC hσC.symm
  rw [Finset.sum_union hd]
  have h0 : (∑ v ∈ τ, if (τ ∪ σ).erase v = τ ∪ σ' then sign (τ ∪ σ) v else 0) = 0 := by
    refine Finset.sum_eq_zero fun v hv => ?_
    rw [ite_eq_right_iff]
    intro he
    exfalso
    have hmem : v ∈ (τ ∪ σ).erase v := by
      rw [he]
      exact Finset.mem_union_left _ hv
    exact Finset.notMem_erase v _ hmem
  rw [h0, zero_add, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hvτ : v ∉ τ := Finset.disjoint_right.1 hd hv
  have hE : (τ ∪ σ).erase v = τ ∪ σ.erase v := by
    rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hvτ]
  have hiff : (τ ∪ σ).erase v = τ ∪ σ' ↔ σ.erase v = σ' := by
    rw [hE]
    constructor
    · intro he
      have he' := congrArg (· \ C) he
      rwa [union_sdiff_cap hτC (Finset.disjoint_of_subset_left (Finset.erase_subset v σ) hσC),
        union_sdiff_cap hτC hσ'C] at he'
    · intro he
      rw [he]
  by_cases he : σ.erase v = σ'
  · rw [ite_eq_left (hiff.2 he), ite_eq_left he]
    subst he
    have hT := sign_twist τ (σ.erase v) v (Finset.notMem_erase v σ) hvτ
      (Finset.disjoint_of_subset_right (Finset.erase_subset v σ) hd)
    rw [Finset.insert_erase hv] at hT
    rw [hT, mul_comm]
  · rw [ite_eq_right (mt hiff.1 he), ite_eq_right he, zero_mul, mul_zero]

theorem capSplit : CapSplitProp V := by
  intro Δ C hΔ p hp
  refine ⟨phi Δ C hΔ p hp, ?_⟩
  intro m n q r hm hn _ y
  funext t'
  obtain ⟨⟨τ0, σ'⟩, rfl⟩ := (faceSplit Δ C hΔ p hp n r hn).symm.surjective t'
  rw [phi_apply_symm]
  dsimp only
  unfold relBd
  rw [bd_apply_sum, ← (faceSplit Δ C hΔ p hp m q hm).symm.sum_comp, Fintype.sum_sigma]
  simp only [phi_apply_symm]
  have hτ0C : (τ0 : Finset V) ⊆ C := subset_of_mem_capFaces τ0.2
  have hσ'C : Disjoint (σ' : Finset V) C := disjoint_of_mem_capLink σ'.2
  rw [Fintype.sum_eq_single τ0]
  · rw [bd_apply_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← mul_assoc, ← mul_assoc]
    congr 1
    exact entry_on C τ0 σ σ' hτ0C (disjoint_of_mem_capLink σ.2) hσ'C
  · intro τ hτ
    refine Finset.sum_eq_zero fun σ _ => ?_
    have h0 : bdMatrix (stage Δ C p \ stage Δ C (p - 1)) m n
        ((faceSplit Δ C hΔ p hp n r hn).symm ⟨τ0, σ'⟩) ((faceSplit Δ C hΔ p hp m q hm).symm ⟨τ, σ⟩) = 0 :=
      entry_off C τ τ0 σ σ' (subset_of_mem_capFaces τ.2) hτ0C
        ((card_of_mem_capFaces τ.2).trans (card_of_mem_capFaces τ0.2).symm)
        (disjoint_of_mem_capLink σ.2) hσ'C (fun he => hτ (Subtype.ext he))
    rw [h0, zero_mul]

end F6.Split
