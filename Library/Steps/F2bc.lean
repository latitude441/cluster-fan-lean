/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.E1
public import Library.Steps.V2
public import Library.Steps.V3

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F2BC

open F16

/-- a representation `y = ∑_{b ∈ T} t_b λ_b` with `T` a cluster face and all `t_b > 0` is the
one of item (a), so `T = S(y)`.
(b) For cluster faces `S`, `S'`: `y ∈ cone(S) ∩ cone(S')` iff `y ∈ cone(S ∩ S')`; and if `T = S(y)`, then
`y ∈ cone(S)` iff `T ⊆ S`.
(c) If `T = S(y)`, there is `ε > 0` such that every `y'` with `|y'_i - y_i| < ε` for all `i` has `T ⊆ S(y')`. -/
def UNIT_F2BC : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool),
      (∀ S ∈ gammaC χ, ∀ S' ∈ gammaC χ, ∀ y : B →₀ ℝ,
        ((∃ t : (B →₀ ℝ) → ℝ, (∀ b ∈ S, 0 ≤ t b) ∧ y = ∑ b ∈ S, t b • E1.lamP χ e b) ∧
          (∃ t : (B →₀ ℝ) → ℝ, (∀ b ∈ S', 0 ≤ t b) ∧ y = ∑ b ∈ S', t b • E1.lamP χ e b)) ↔
        ∃ t : (B →₀ ℝ) → ℝ, (∀ b ∈ S ∩ S', 0 ≤ t b) ∧ y = ∑ b ∈ S ∩ S', t b • E1.lamP χ e b) ∧
      (∀ (y : B →₀ ℝ), ∀ T ∈ gammaC χ, ∀ t : (B →₀ ℝ) → ℝ,
        (∀ b ∈ T, 0 < t b) → y = ∑ b ∈ T, t b • E1.lamP χ e b →
        ∀ S ∈ gammaC χ,
          ((∃ u : (B →₀ ℝ) → ℝ, (∀ b ∈ S, 0 ≤ u b) ∧ y = ∑ b ∈ S, u b • E1.lamP χ e b) ↔ T ⊆ S)) ∧
      (∀ (y : B →₀ ℝ), ∀ T ∈ gammaC χ, ∀ t : (B →₀ ℝ) → ℝ,
        (∀ b ∈ T, 0 < t b) → y = ∑ b ∈ T, t b • E1.lamP χ e b →
        ∃ ε : ℝ, 0 < ε ∧ ∀ y' : B →₀ ℝ, (∀ i : B, |y' i - y i| < ε) →
          ∀ T' ∈ gammaC χ, ∀ t' : (B →₀ ℝ) → ℝ,
            (∀ b ∈ T', 0 < t' b) → y' = ∑ b ∈ T', t' b • E1.lamP χ e b → T ⊆ T')

end F2BC

namespace HXF2BCAux

open F16

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool)

/-- `x ↦ λ_x` as a linear map. -/
noncomputable def lamL : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) where
  toFun := E1.lamP χ e
  map_add' x y := by
    unfold E1.lamP
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : χ.colour i = e <;> simp [h, add_smul, add_comm]
  map_smul' c x := by
    unfold E1.lamP
    rw [RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : χ.colour i = e <;> simp [h, smul_smul, neg_smul, smul_neg]

theorem lam_inj (x y : B →₀ ℝ) (h : E1.lamP χ e x = E1.lamP χ e y) : x = y := by
  have h0 : E1.lamP χ e (x - y) = 0 := by
    have h1 : lamL χ e (x - y) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr h
    exact h1
  apply Finsupp.ext
  intro l
  have hl := HXV3Aux.lam_simple χ e (x - y) l
  rw [h0] at hl
  have hz : E1.formP M (0 : B →₀ ℝ) (simpleRoot l) = 0 := by
    unfold E1.formP
    rw [map_zero, LinearMap.zero_apply, mul_zero]
  rw [hz] at hl
  have h2 : (x - y) l = 0 := by
    split_ifs at hl with hc
    · exact hl.symm
    · linarith
  rw [Finsupp.coe_sub, Pi.sub_apply] at h2
  linarith

theorem lamsum (S : Finset (B →₀ ℝ)) (t : (B →₀ ℝ) → ℝ) :
    E1.lamP χ e (∑ b ∈ S, t b • b) = ∑ b ∈ S, t b • E1.lamP χ e b := by
  have h1 : lamL χ e (∑ b ∈ S, t b • b) = ∑ b ∈ S, t b • lamL χ e b := by
    rw [map_sum]
    simp only [map_smul]
  exact h1

theorem gam_sub {S S' : Finset (B →₀ ℝ)} (hS : S ∈ gammaC χ) (h : S' ⊆ S) : S' ∈ gammaC χ := by
  classical
  simp only [gammaC, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
  exact ⟨h.trans hS.1, fun a ha b hb hab => hS.2 a (h ha) b (h hb) hab⟩

theorem gam_aPos {S : Finset (B →₀ ℝ)} (hS : S ∈ gammaC χ) : S ⊆ aPos cs := by
  classical
  simp only [gammaC, Finset.mem_filter, Finset.mem_powerset] at hS
  exact hS.1

theorem uniq {S1 S2 : Finset (B →₀ ℝ)} (h1 : S1 ∈ gammaC χ) (h2 : S2 ∈ gammaC χ)
    {t1 t2 : (B →₀ ℝ) → ℝ} (p1 : ∀ b ∈ S1, 0 < t1 b) (p2 : ∀ b ∈ S2, 0 < t2 b)
    (heq : ∑ b ∈ S1, t1 b • E1.lamP χ e b = ∑ b ∈ S2, t2 b • E1.lamP χ e b) : S2 ⊆ S1 := by
  classical
  obtain ⟨v, ℓ, hℓ⟩ := V2.unitProof_V2 B W M cs χ
  have hz : ∑ b ∈ S1, t1 b • b = ∑ b ∈ S2, t2 b • b := by
    apply lam_inj χ e
    rw [lamsum, lamsum]
    exact heq
  by_contra hns
  rw [Finset.not_subset] at hns
  obtain ⟨b0, hb0S2, hb0S1⟩ := hns
  have a1 : ℓ S1 (∑ b ∈ S1, t1 b • b) = ∑ b ∈ S1, t1 b * v b := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro b hb
    rw [map_smul, (hℓ S1 h1).1 b hb, smul_eq_mul]
  have a2 : ℓ S1 (∑ b ∈ S2, t2 b • b) < ∑ b ∈ S2, t2 b * v b := by
    rw [map_sum]
    apply Finset.sum_lt_sum
    · intro b hb
      rw [map_smul, smul_eq_mul]
      apply mul_le_mul_of_nonneg_left _ (p2 b hb).le
      by_cases hbS1 : b ∈ S1
      · exact ((hℓ S1 h1).1 b hbS1).le
      · exact ((hℓ S1 h1).2 b (gam_aPos χ h2 hb) hbS1).le
    · refine ⟨b0, hb0S2, ?_⟩
      rw [map_smul, smul_eq_mul]
      exact mul_lt_mul_of_pos_left ((hℓ S1 h1).2 b0 (gam_aPos χ h2 hb0S2) hb0S1) (p2 b0 hb0S2)
  have a3 : ℓ S2 (∑ b ∈ S2, t2 b • b) = ∑ b ∈ S2, t2 b * v b := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro b hb
    rw [map_smul, (hℓ S2 h2).1 b hb, smul_eq_mul]
  have a4 : ℓ S2 (∑ b ∈ S1, t1 b • b) ≤ ∑ b ∈ S1, t1 b * v b := by
    rw [map_sum]
    apply Finset.sum_le_sum
    intro b hb
    rw [map_smul, smul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (p1 b hb).le
    by_cases hbS2 : b ∈ S2
    · exact ((hℓ S2 h2).1 b hbS2).le
    · exact ((hℓ S2 h2).2 b (gam_aPos χ h1 hb) hbS2).le
  rw [hz] at a1 a4
  linarith

theorem mono {S1 S2 : Finset (B →₀ ℝ)} (h : S1 ⊆ S2) {y : B →₀ ℝ}
    (hy : ∃ t : (B →₀ ℝ) → ℝ, (∀ b ∈ S1, 0 ≤ t b) ∧ y = ∑ b ∈ S1, t b • E1.lamP χ e b) :
    ∃ t : (B →₀ ℝ) → ℝ, (∀ b ∈ S2, 0 ≤ t b) ∧ y = ∑ b ∈ S2, t b • E1.lamP χ e b := by
  classical
  obtain ⟨t, ht, hyt⟩ := hy
  refine ⟨fun b => if b ∈ S1 then t b else 0, ?_, ?_⟩
  · intro b _
    by_cases hb : b ∈ S1
    · simpa [hb] using ht b hb
    · simp [hb]
  · rw [hyt]
    have h3 := Finset.sum_subset h (f := fun b => (if b ∈ S1 then t b else 0) • E1.lamP χ e b)
      (by intro x _ hx; simp [hx])
    rw [← h3]
    apply Finset.sum_congr rfl
    intro b hb
    simp [hb]

theorem support_pos {S : Finset (B →₀ ℝ)} (hS : S ∈ gammaC χ) {y : B →₀ ℝ}
    (hy : ∃ t : (B →₀ ℝ) → ℝ, (∀ b ∈ S, 0 ≤ t b) ∧ y = ∑ b ∈ S, t b • E1.lamP χ e b) :
    ∃ T0 ∈ gammaC χ, T0 ⊆ S ∧ ∃ t : (B →₀ ℝ) → ℝ, (∀ b ∈ T0, 0 < t b) ∧
      y = ∑ b ∈ T0, t b • E1.lamP χ e b := by
  classical
  obtain ⟨t, ht, hyt⟩ := hy
  refine ⟨S.filter (fun b => 0 < t b), gam_sub χ hS (Finset.filter_subset _ _),
    Finset.filter_subset _ _, t, ?_, ?_⟩
  · intro b hb
    exact (Finset.mem_filter.mp hb).2
  · rw [hyt]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro b hb hnb
    have h0 : t b = 0 := by
      have h1 : ¬ 0 < t b := fun h => hnb (Finset.mem_filter.mpr ⟨hb, h⟩)
      exact le_antisymm (not_lt.mp h1) (ht b hb)
    simp [h0]

theorem cone2 {y : B →₀ ℝ} {T : Finset (B →₀ ℝ)} (hT : T ∈ gammaC χ) {t : (B →₀ ℝ) → ℝ}
    (hp : ∀ b ∈ T, 0 < t b) (hy : y = ∑ b ∈ T, t b • E1.lamP χ e b)
    {S : Finset (B →₀ ℝ)} (hS : S ∈ gammaC χ) :
    (∃ u : (B →₀ ℝ) → ℝ, (∀ b ∈ S, 0 ≤ u b) ∧ y = ∑ b ∈ S, u b • E1.lamP χ e b) ↔ T ⊆ S := by
  constructor
  · intro hcone
    obtain ⟨T0, hT0, hT0S, t0, hp0, hy0⟩ := support_pos χ e hS hcone
    have h3 := uniq χ e hT0 hT hp0 hp (hy0.symm.trans hy)
    exact h3.trans hT0S
  · intro hTS
    exact mono χ e hTS ⟨t, fun b hb => (hp b hb).le, hy⟩

/-- The coefficient map of the vectors of `S`, in coordinates. -/
noncomputable def Lmap (S : Finset (B →₀ ℝ)) : (S → ℝ) →ₗ[ℝ] (B → ℝ) where
  toFun := fun t l => ∑ b : S, t b * (E1.lamP χ e (b : B →₀ ℝ)) l
  map_add' := by
    intro t s
    ext l
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro c t
    ext l
    simp [Finset.mul_sum, mul_assoc]

theorem cone_closed {S : Finset (B →₀ ℝ)} (hS : S ∈ gammaC χ) :
    IsClosed {f : B → ℝ | ∃ y : B →₀ ℝ, (∃ t : (B →₀ ℝ) → ℝ, (∀ b ∈ S, 0 ≤ t b) ∧
      y = ∑ b ∈ S, t b • E1.lamP χ e b) ∧ ⇑y = f} := by
  classical
  have hinj : LinearMap.ker (Lmap χ e S) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro t ht
    have h0 : ∑ b : S, t b • E1.lamP χ e (b : B →₀ ℝ) = 0 := by
      ext l
      have h1 := congrFun ht l
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
        smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply]
      exact h1
    exact funext (Fintype.linearIndependent_iff.mp (HXV3Aux.lam_indep χ e S hS) t h0)
  have hce := LinearMap.isClosedEmbedding_of_injective hinj
  have hor : IsClosed {t : S → ℝ | ∀ b, 0 ≤ t b} := by
    simpa only [Set.setOf_forall] using
      isClosed_iInter (fun b : S => isClosed_le continuous_const (continuous_apply b))
  have himg := hce.isClosedMap _ hor
  have hset : {f : B → ℝ | ∃ y : B →₀ ℝ, (∃ t : (B →₀ ℝ) → ℝ, (∀ b ∈ S, 0 ≤ t b) ∧
      y = ∑ b ∈ S, t b • E1.lamP χ e b) ∧ ⇑y = f} = Lmap χ e S '' {t : S → ℝ | ∀ b, 0 ≤ t b} := by
    ext f
    constructor
    · rintro ⟨y, ⟨t, ht, hyt⟩, rfl⟩
      refine ⟨fun b => t b, fun b => ht b b.2, ?_⟩
      ext l
      show ∑ b : S, t b * (E1.lamP χ e (b : B →₀ ℝ)) l = y l
      rw [hyt, Finsupp.coe_finsetSum, Finset.sum_apply]
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_coe_sort S (fun b => t b * (E1.lamP χ e b) l)
    · rintro ⟨s, hs, rfl⟩
      refine ⟨∑ b ∈ S, (fun b : B →₀ ℝ => if h : b ∈ S then s ⟨b, h⟩ else 0) b • E1.lamP χ e b,
        ⟨fun b : B →₀ ℝ => if h : b ∈ S then s ⟨b, h⟩ else 0, ?_, rfl⟩, ?_⟩
      · intro b hb
        simp only [hb, dif_pos]
        exact hs ⟨b, hb⟩
      · ext l
        show _ = ∑ b : S, s b * (E1.lamP χ e (b : B →₀ ℝ)) l
        rw [Finsupp.coe_finsetSum, Finset.sum_apply]
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        rw [← Finset.sum_coe_sort S]
        apply Finset.sum_congr rfl
        intro b _
        simp [b.2]
  rw [hset]
  exact himg

end HXF2BCAux

theorem F2BC.unitProof_F2BC : F2BC.UNIT_F2BC := by
  intro B W _ M _ _ cs χ e
  refine ⟨?_, ?_, ?_⟩
  · intro S hS S' hS' y
    constructor
    · rintro ⟨hy1, hy2⟩
      obtain ⟨T0, hT0, hT0S, t0, hp0, hy0⟩ := HXF2BCAux.support_pos χ e hS hy1
      have h2 := (HXF2BCAux.cone2 χ e hT0 hp0 hy0 hS').mp hy2
      have hsub : T0 ⊆ S ∩ S' := Finset.subset_inter hT0S h2
      exact HXF2BCAux.mono χ e hsub ⟨t0, fun b hb => (hp0 b hb).le, hy0⟩
    · intro h
      exact ⟨HXF2BCAux.mono χ e Finset.inter_subset_left h,
        HXF2BCAux.mono χ e Finset.inter_subset_right h⟩
  · intro y T hT t hp hy S hS
    exact HXF2BCAux.cone2 χ e hT hp hy hS
  · intro y T hT t hp hy
    classical
    let Zs : Finset (Finset (B →₀ ℝ)) := (F16.gammaC χ).filter (fun S => ¬ T ⊆ S)
    let Zc : Set (B → ℝ) := ⋃ S ∈ Zs, {f : B → ℝ | ∃ y0 : B →₀ ℝ, (∃ u : (B →₀ ℝ) → ℝ,
      (∀ b ∈ S, 0 ≤ u b) ∧ y0 = ∑ b ∈ S, u b • E1.lamP χ e b) ∧ ⇑y0 = f}
    have hclosed : IsClosed Zc := by
      apply isClosed_biUnion_finset
      intro S hS
      exact HXF2BCAux.cone_closed χ e (Finset.mem_filter.mp hS).1
    have hyZ : (⇑y : B → ℝ) ∉ Zc := by
      intro hmem
      simp only [Zc, Set.mem_iUnion] at hmem
      obtain ⟨S, hS, y0, hy0, hyy⟩ := hmem
      have h0 : y0 = y := DFunLike.coe_injective hyy
      rw [h0] at hy0
      have hSm := Finset.mem_filter.mp hS
      exact hSm.2 ((HXF2BCAux.cone2 χ e hT hp hy hSm.1).mp hy0)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl (⇑y) hyZ
    refine ⟨ε, hε, ?_⟩
    intro y' hy' T' hT' t' hp' hy''
    by_contra hnot
    have hball' : (⇑y' : B → ℝ) ∈ Metric.ball (⇑y : B → ℝ) ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i
      rw [Real.dist_eq]
      exact hy' i
    have h1 := hball hball'
    apply h1
    simp only [Zc, Set.mem_iUnion]
    exact ⟨T', Finset.mem_filter.mpr ⟨hT', hnot⟩, y', ⟨t', fun b hb => (hp' b hb).le, hy''⟩, rfl⟩
