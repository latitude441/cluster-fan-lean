/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P6c54c
public import Library.Steps.P6dom
public import Library.Steps.P1l34

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P6LFH34A

def UNIT_P6LFH34A : Prop := P6LF.UNIT_P6LF

end P6LFH34A

namespace HXP6LFH34AAux

open F1 F16 P6LF P6V Classical

attribute [local instance] F16.CPFVtx.linearOrder

set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {B W : Type} [Fintype B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

private theorem cfacet_as_FF (E : Finset (B →₀ ℝ)) (w : W) :
    cfacet χ E w = F60.Ridge.FF cs χ E (w * χ.prod false) := by
  classical
  unfold cfacet F60.Ridge.FF
  apply Finset.image_congr
  intro a _
  simp only [vtx, lpt, F16.Glue.geometricRepresentation_mul_apply]

private theorem cfacet_subset_iff {E C : Finset (B →₀ ℝ)} {u w : W} :
    cfacet χ E u ⊆ cfacet χ C w ↔ ∀ a ∈ E, a ∈ C ∧
      CoxeterSystem.geometricRepresentation cs u (lpt χ a) =
        CoxeterSystem.geometricRepresentation cs w (lpt χ a) := by
  rw [cfacet_as_FF, cfacet_as_FF, F60.Ridge.FF_subset_iff]
  simp only [lpt, F16.Glue.geometricRepresentation_mul_apply]

private theorem cfacet_eq_pair [DecidableEq B] (hirr : IsIrreducible M)
    {C C' : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ) {u w : W}
    (h : cfacet χ C u = cfacet χ C' w) : C = C' ∧ u = w := by
  have he : C = C' := by
    exact Finset.Subset.antisymm
      (fun a ha => ((cfacet_subset_iff.mp h.subset) a ha).1)
      (fun a ha => ((cfacet_subset_iff.mp h.symm.subset) a ha).1)
  subst C'
  exact ⟨rfl, HXP6JUAux.eq_of_action_on_cluster hirr hC
    (fun a ha => ((cfacet_subset_iff.mp h.subset) a ha).2)⟩

/-- Only the lift joined to `(D, z)` contributes to the link coefficient at `(C, u)`. -/
private theorem linkCoeff_at_facet [DecidableEq B] (hirr : IsIrreducible M) (o : Finset (B →₀ ℝ) → ℤ)
    {C : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ) (D : Finset (B →₀ ℝ)) (z u : W) :
    LKc χ o D z (cfacet χ C u) =
      if Partner χ C D (u⁻¹ * z) then o C * osign χ C u else 0 := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  have eq_partner {ρ : W} (h : cfacet χ C (z * ρ⁻¹) = cfacet χ C u) :
      ρ = u⁻¹ * z := by
    rw [← (cfacet_eq_pair hirr hC h).2]
    simp [mul_assoc]
  unfold LKc
  rw [Finset.sum_eq_single_of_mem C hC]
  · by_cases hp : Partner χ C D (u⁻¹ * z)
    · rw [ite_eq_left hp, Finset.sum_eq_single_of_mem (u⁻¹ * z) (by simp [hp])]
      · simp
      · intro ρ _ hρ
        exact ite_eq_right (fun h => hρ (eq_partner h))
    · rw [ite_eq_right hp]
      apply Finset.sum_eq_zero
      intro ρ hρ
      exact ite_eq_right (fun h => hp (eq_partner h ▸ (Finset.mem_filter.mp hρ).2))
  · intro E hE hEC
    apply Finset.sum_eq_zero
    intro ρ _
    exact ite_eq_right (fun h => hEC (cfacet_eq_pair hirr hE h).1)

private theorem linkCoeff_unit [DecidableEq B] (hirr : IsIrreducible M) (o : Finset (B →₀ ℝ) → ℤ)
    {C D : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ) (ho : o C = 1 ∨ o C = -1)
    {z u : W} (hp : Partner χ C D (u⁻¹ * z)) :
    LKc χ o D z (cfacet χ C u) = 1 ∨ LKc χ o D z (cfacet χ C u) = -1 := by
  rw [linkCoeff_at_facet hirr o hC, ite_eq_left hp]
  have hs : osign χ C u = 1 ∨ osign χ C u = -1 := neg_one_pow_eq_or ℤ _
  rcases ho with h | h <;> rcases hs with h' | h' <;> simp [h, h']

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "TopFaces" => F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1)
local notation "Ridges" => F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 2)

private theorem cluster_iff_full_face {C : Finset (B →₀ ℝ)} :
    C ∈ clusters χ ↔ C ∈ gammaC χ ∧ C.card = Fintype.card B := by
  classical
  let _ : LinearOrder (B →₀ ℝ) := rootOrder B
  change C ∈ facets (gammaC χ) ↔ _
  rw [F1.Glue.mem_facets_iff]
  constructor
  · rintro ⟨hC, hmax⟩
    obtain ⟨D, hD, hCD, hcard⟩ := (F60.gamma_pure cs χ C hC).2
    exact ⟨hC, (congrArg Finset.card (hmax D hD hCD)).trans hcard⟩
  · rintro ⟨hC, hsize⟩
    exact ⟨hC, fun D hD hCD => Finset.eq_of_subset_of_card_le hCD
      ((F60.gamma_pure cs χ D hD).1.trans_eq hsize.symm)⟩

private theorem cfacet_mem_cpf {E : Finset (B →₀ ℝ)} (hE : E ∈ gammaC χ) (z : W) :
    cfacet χ E z ∈ cpf cs χ := by
  rw [cfacet_as_FF]
  exact (F60.Ridge.mem_cpf' cs χ _).mpr ⟨E, hE, _, rfl⟩

private theorem card_cfacet (E : Finset (B →₀ ℝ)) (z : W) :
    (cfacet χ E z).card = E.card := by
  rw [cfacet_as_FF, F60.Ridge.card_FF]

private theorem topFace_iff {s : Finset (CPFVtx B)} :
    s ∈ TopFaces ↔ ∃ C ∈ clusters χ, ∃ z : W, s = cfacet χ C z := by
  rw [F1.Glue.mem_faces_iff]
  constructor
  · rintro ⟨hs, hsize⟩
    obtain ⟨C, hC, u, rfl⟩ := (F60.Ridge.mem_cpf' cs χ s).mp hs
    rw [F60.Ridge.card_FF] at hsize
    refine ⟨C, cluster_iff_full_face.mpr ⟨hC, by omega⟩, u * (χ.prod false)⁻¹, ?_⟩
    simp [cfacet_as_FF]
  · rintro ⟨C, hC, z, rfl⟩
    obtain ⟨hC, hsize⟩ := cluster_iff_full_face.mp hC
    refine ⟨cfacet_mem_cpf hC z, ?_⟩
    rw [card_cfacet, hsize]
    omega

/-- At a ridge, a nonzero coefficient of a cycle requires a second nonzero coface. -/
private theorem cycle_ridge_has_other_coface (c : TopFaces → ℤ)
    (hc : bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2) c = 0)
    (s : TopFaces) (hs : c s ≠ 0) (e : Ridges) (hes : e.1 ⊆ s.1) :
    ∃ t : TopFaces, e.1 ⊆ t.1 ∧ t ≠ s ∧ c t ≠ 0 := by
  classical
  let b := bdMatrix (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2) e
  have hsum : ∑ t, b t * c t = 0 :=
    (F4.RelChain.bd_apply_sum _ _ _ c e).symm.trans (congrFun hc e)
  have hsizeE := (F1.Glue.mem_faces_iff.mp e.2).2
  have hsizeS := (F1.Glue.mem_faces_iff.mp s.2).2
  obtain ⟨v, hvE, hvS⟩ := Finset.exists_eq_insert_iff.mpr
    (show e.1 ⊆ s.1 ∧ e.1.card + 1 = s.1.card from ⟨hes, by omega⟩)
  have hv : v ∈ s.1 := hvS ▸ Finset.mem_insert_self _ _
  have hbs : b s = sign s.1 v := by
    unfold b bdMatrix
    rw [Finset.sum_eq_single_of_mem v hv]
    · rw [← hvS, Finset.erase_insert hvE, ite_eq_left rfl]
    · intro w _ hw
      apply ite_eq_right
      intro he
      exact hvE (he ▸ Finset.mem_erase.mpr ⟨Ne.symm hw, hv⟩)
  by_contra h
  have hzero (t : TopFaces) (ht : t ≠ s) : b t * c t = 0 := by
    by_cases he : e.1 ⊆ t.1
    · have hct : c t = 0 := by
        by_contra hn
        exact h ⟨t, he, ht, hn⟩
      rw [hct, mul_zero]
    · have hbt : b t = 0 := by
        unfold b bdMatrix
        apply Finset.sum_eq_zero
        intro w _
        apply ite_eq_right
        intro hw
        exact he (hw ▸ Finset.erase_subset w t.1)
      rw [hbt, zero_mul]
  rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s) (fun t _ ht => hzero t ht), hbs] at hsum
  exact hs ((mul_eq_zero.mp hsum).resolve_left (pow_ne_zero _ (by norm_num)))

set_option maxHeartbeats 600000 in
private theorem cluster_at_wall {C0 C1 C : Finset (B →₀ ℝ)} {r : B →₀ ℝ}
    (hC0 : C0 ∈ clusters χ) (hC1 : C1 ∈ clusters χ) (hC : C ∈ clusters χ)
    (hw : IsWall χ C0 C1 r) (hsub : C0 ∩ C1 ⊆ C) : C = C0 ∨ C = C1 := by
  classical
  obtain ⟨h0, hn0⟩ := cluster_iff_full_face.mp hC0
  obtain ⟨h1, hn1⟩ := cluster_iff_full_face.mp hC1
  obtain ⟨hf, hn⟩ := cluster_iff_full_face.mp hC
  let E := C0 ∩ C1
  let S := (gammaC χ).filter (fun T => E ⊆ T ∧ T.card = Fintype.card B)
  have he : E ∈ gammaC χ := (CpfApi.gammaC_isComplex cs χ).2 C0 h0 E Finset.inter_subset_left
  have hS : S.card = 2 := F60.gamma_ridge2 cs χ E he (hw.2.1.trans hn0)
  have hsubS : ({C0, C1} : Finset _) ⊆ S := by
    intro T hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨h0, Finset.inter_subset_left, hn0⟩
    · exact Finset.mem_filter.mpr ⟨h1, Finset.inter_subset_right, hn1⟩
  have hpair : ({C0, C1} : Finset _) = S :=
    Finset.eq_of_subset_of_card_le hsubS (by rw [hS, Finset.card_pair hw.1])
  have hmem : C ∈ S := Finset.mem_filter.mpr ⟨hf, hsub, hn⟩
  rw [← hpair] at hmem
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

/-- The inverse orbit point of a last facet is on the negative side of each increasing flip. -/
private theorem lastFacet_wall_pairing_neg {θ η : B →₀ ℝ} {rk : Finset (B →₀ ℝ) → ℕ}
    (hη : ∀ i, 0 < G η (Finsupp.single i 1)) (c : Finset (CPFVtx B) → ℤ)
    (hc : bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2)
      (fun s => c s.1) = 0) {C0 C1 : Finset (B →₀ ℝ)} {z0 : W} {r : B →₀ ℝ}
    (hC0 : C0 ∈ clusters χ) (hC1 : C1 ∈ clusters χ)
    (hlast : IsLastFacet χ θ η rk c C0 z0) (hw : IsWall χ C0 C1 r) (hrk : rk C0 < rk C1) :
    G r (σ z0⁻¹ θ) < 0 := by
  classical
  let E := C0 ∩ C1
  obtain ⟨hC0face, hC0card⟩ := cluster_iff_full_face.mp hC0
  have hE : E ∈ gammaC χ :=
    (CpfApi.gammaC_isComplex cs χ).2 C0 hC0face E Finset.inter_subset_left
  have hEcard : E.card + 1 = Fintype.card B := hw.2.1.trans hC0card
  let e : Ridges := ⟨cfacet χ E z0, F1.Glue.mem_faces_iff.mpr ⟨cfacet_mem_cpf hE z0, by
    rw [card_cfacet]
    omega⟩⟩
  let s : TopFaces := ⟨cfacet χ C0 z0, topFace_iff.mpr ⟨C0, hC0, z0, rfl⟩⟩
  have hes : e.1 ⊆ s.1 := cfacet_subset_iff.mpr (fun a ha => ⟨Finset.inter_subset_left ha, rfl⟩)
  obtain ⟨s', hes', hne, hs'⟩ := cycle_ridge_has_other_coface (fun a => c a.1) hc s hlast.1 e hes
  obtain ⟨C, hC, z, hsEq⟩ := topFace_iff.mp s'.2
  have hsPair : ¬ (C = C0 ∧ z = z0) := by
    rintro ⟨rfl, rfl⟩
    exact hne (Subtype.ext hsEq)
  have hlater := hlast.2 C hC z hsPair (hsEq ▸ hs')
  have hsub := cfacet_subset_iff.mp (show cfacet χ E z0 ⊆ cfacet χ C z from hsEq ▸ hes')
  have hCcases := cluster_at_wall hC0 hC1 hC hw (fun a ha => (hsub a ha).1)
  have hfix a (ha : a ∈ E) : σ (z0⁻¹ * z) (lpt χ a) = lpt χ a := by
    rw [F16.Glue.geometricRepresentation_mul_apply, ← (hsub a ha).2,
      F16.Glue.geometricRepresentation_inv_apply_apply]
  obtain ⟨t, ht, hu⟩ := (F16.Glue.rootReflection_bijective cs).1 r hw.2.2.1
  have hz : z = z0 ∨ z = z0 * t := by
    have hstab := HXP6S3Aux.wall_stabilizer (g := z0⁻¹ * z) hC0 hw (by
      intro a ha
      have ha' : a ∈ C0 ∧ a ∈ C1 := by simpa only [Finset.mem_inter] using ha
      apply hfix a
      simpa only [E, Finset.mem_inter] using ha')
    rcases hstab with h | h
    · exact Or.inl (inv_mul_eq_one.mp h).symm
    · exact Or.inr (by rw [← hu _ h]; simp)
  rcases hz with rfl | rfl
  · have hEq := hCcases.resolve_left (fun h => hsPair ⟨h, rfl⟩)
    subst C
    rcases hlater with h | ⟨_, h⟩
    · exact False.elim ((lt_irrefl _) h)
    · exact False.elim ((not_lt_of_ge hrk.le) h)
  · have hrη : 0 < G r η :=
      (F73.RootApi.mem_positiveRoots_iff_form_pos cs
        (fun i => by rw [F16.Glue.geometricForm_comm]; exact hη i) hw.2.2.1.1).mp hw.2.2.1
    obtain ⟨w, i, hr, htEq⟩ := ht
    have htinv : t⁻¹ = t := by rw [htEq, mul_inv_rev, mul_inv_rev, inv_inv, cs.inv_simple, mul_assoc]
    have htne : t ≠ 1 := F60.StabFacAux.isReflection_ne_one cs ⟨w, i, htEq⟩
    have hscore : G (σ (z0 * t)⁻¹ θ) η = G (σ z0⁻¹ θ) η - 2 * G r (σ z0⁻¹ θ) * G r η := by
      rw [mul_inv_rev, htinv, F16.Glue.geometricRepresentation_mul_apply, htEq,
        F16.Glue.geometricRepresentation_conj_apply, hr,
        LinearMap.BilinForm.sub_left, LinearMap.BilinForm.smul_left]
    by_contra! hn
    rcases hlater with h | ⟨h, _⟩
    · rw [hscore] at h
      linarith only [h, mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hn) hrη.le]
    · exact htne (mul_left_cancel (h.symm.trans (mul_one z0).symm))

/-- Coordinate dominance compares the orbit scores. Genericity leaves the rank comparison on a single sheet. -/
private theorem later_of_coord_le {θ η : B →₀ ℝ} {rk : Finset (B →₀ ℝ) → ℕ}
    (hη : ∀ i, 0 < G η (Finsupp.single i 1))
    (hgeneric : Function.Injective (fun z : W => G (σ z⁻¹ θ) η))
    (hRank : ∀ C ∈ clusters χ, ∀ C' ∈ clusters χ, rk C = rk C' → C = C')
    {C0 C : Finset (B →₀ ℝ)} (hC0 : C0 ∈ clusters χ) (hC : C ∈ clusters χ) {z0 z : W}
    (hne : ¬ (C = C0 ∧ z = z0)) (hCoords : ∀ i, (σ z0⁻¹ θ) i ≤ (σ z⁻¹ θ) i)
    (hTie : z = z0 → rk C ≤ rk C0) : later (cs := cs) θ η rk C0 z0 C z := by
  have hle : G (σ z0⁻¹ θ) η ≤ G (σ z⁻¹ θ) η := by
    rw [F73.RootApi.form_eq_sum (σ z0⁻¹ θ) η, F73.RootApi.form_eq_sum (σ z⁻¹ θ) η]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hCoords i) ?_
    rw [F16.Glue.geometricForm_comm]
    exact (hη i).le
  by_cases hz : z = z0
  · exact Or.inr ⟨hz.symm, lt_of_le_of_ne (hTie hz) (fun h => hne ⟨hRank C hC C0 hC0 h, hz⟩)⟩
  · exact Or.inl (lt_of_le_of_ne hle (fun h => hz (hgeneric h).symm))

private theorem lpt_eq_fan_point (a : B →₀ ℝ) : lpt χ a = P1OD3.yM χ false a := by
  classical
  have hx : xv χ a = σ (χ.prod false) (P1OD3.yM χ false a) := by
    apply (F44.Bridge.xv_eq_iff cs χ a _).mpr
    rw [← F16.Glue.geometricRepresentation_mul_apply, mul_assoc,
      F44.Bridge.prod_mul_self cs χ false, mul_one]
    exact HXP1L34Aux.colour_difference_lambda χ a
  rw [lpt, hx, ← F16.Glue.geometricRepresentation_mul_apply,
    F44.Bridge.prod_mul_self, F16.Glue.geometricRepresentation_one_apply]

omit [Finite W] in
private theorem dominant_orbit_point_regular {θ : B →₀ ℝ} (hθ : ∀ i, 0 < G θ (Finsupp.single i 1))
    (z : W) {r : B →₀ ℝ} (hr : r ∈ positiveRoots cs) : G r (σ z⁻¹ θ) ≠ 0 := by
  have hroot := F16.Glue.geometricRepresentation_mem_roots cs z hr.1
  have hθ' (i : B) : 0 < G (simpleRoot i) θ := by
    rw [F16.Glue.geometricForm_comm]
    exact hθ i
  have he := F16.Glue.geometricForm_geometricRepresentation cs z r (σ z⁻¹ θ)
  rw [F16.Glue.geometricRepresentation_apply_inv_apply] at he
  rw [← he]
  rcases F73.RootApi.pos_or_neg_mem_positiveRoots cs hroot with hp | hn
  · exact ((F73.RootApi.mem_positiveRoots_iff_form_pos cs hθ' hroot).mp hp).ne'
  · have h := (F73.RootApi.mem_positiveRoots_iff_form_pos cs hθ' hn.1).mp hn
    rw [map_neg, LinearMap.neg_apply] at h
    exact (neg_pos.mp h).ne

private theorem partner_fixes_common_label {C D : Finset (B →₀ ℝ)} {ρ : W}
    (hρ : Partner χ C D ρ) {a : B →₀ ℝ} (haC : a ∈ C) (haD : a ∈ D) :
    σ ρ (lpt χ a) = lpt χ a := by
  let x := lpt χ a
  let y := σ ρ x
  have hpair : G x y = G x x := by
    have hb := hρ a haC a haD
    simpa only [beta, ite_eq_right (show ¬ col χ a + 2 ≤ col χ a by omega)] using hb
  have hnorm : G y y = G x x := F16.Glue.geometricForm_geometricRepresentation cs ρ x x
  apply sub_eq_zero.mp
  by_contra hn
  have h := F16.Glue.geometricForm_pos cs (y - x) hn
  rw [LinearMap.BilinForm.sub_left, LinearMap.BilinForm.sub_right, LinearMap.BilinForm.sub_right,
    F16.Glue.geometricForm_comm y x, hnorm, hpair] at h
  linarith

private theorem partner_coord_le_label [DecidableEq B] (hirr : IsIrreducible M) (hcryst : IsCryst M)
    {C D : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ)
    {ρ : W} (hρ : Partner χ C D ρ) {a : B →₀ ℝ} (ha : a ∈ D) (i : B) :
    (σ ρ (lpt χ a)) i ≤ lpt χ a i := by
  have hlevels := F72.Rot.levelsL1_of cs hirr χ
  have hterminal (hcol : χ.order ≤ col χ a) : σ ρ (lpt χ a) = lpt χ a := by
    apply HXP6JUAux.eq_of_cluster_pairings hirr hC
    intro b hb
    have hbpos := ((CpfApi.mem_gammaC_iff χ C).mp (cluster_iff_full_face.mp hC).1).1 hb
    obtain ⟨j, ⟨hj, hbj⟩, _⟩ := hlevels.2.1 b hbpos
    have he := HXP6S3Aux.col_eq_at_level hirr hj hbj
    rw [hρ b hb a ha, beta, ite_eq_right (show ¬ col χ a + 2 ≤ col χ b by omega),
      F16.Glue.geometricForm_comm]
  obtain ⟨hwhite, hblack⟩ := F44.top_levels cs χ hlevels
  by_cases hw : ∃ j, χ.colour j = false ∧ a = simpleRoot j
  · have hl : a ∈ lev χ χ.order := by rw [hwhite]; exact hw
    simp only [hterminal (HXP6S3Aux.col_eq_at_level hirr (Nat.le_succ _) hl).ge, le_refl]
  by_cases hb : ∃ j, χ.colour j = true ∧ a = -simpleRoot j
  · have hl : a ∈ lev χ (χ.order + 1) := by rw [hblack]; exact hb
    have he := HXP6S3Aux.col_eq_at_level hirr le_rfl hl
    simp only [hterminal (by omega), le_refl]
  have hapos := ((CpfApi.mem_gammaC_iff χ D).mp (cluster_iff_full_face.mp hD).1).1 ha
  exact sub_nonneg.mp (by simpa only [Finsupp.sub_apply] using
    (P6BND.unitProof_P6BND B W M cs hirr hcryst χ C hC a hapos hw hb _ (fun b hb' => hρ b hb' a ha) i).1)

omit [Finite W] in
private theorem wall_off_label_unique {C D : Finset (B →₀ ℝ)} {r a b : B →₀ ℝ}
    (hw : IsWall χ C D r) (ha : a ∈ C) (ha' : a ∉ D) (hb : b ∈ C) (hb' : b ∉ D) : a = b := by
  classical
  have hd := Finset.card_sdiff_add_card_inter C D
  have hi := hw.2.1
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp (show (C \ D).card = 1 by omega)
  have hm {x} (hx : x ∈ C) (hx' : x ∉ D) : x = e :=
    Finset.mem_singleton.mp (he ▸ Finset.mem_sdiff.mpr ⟨hx, hx'⟩)
  exact (hm ha ha').trans (hm hb hb').symm

local notation "V" => (B →₀ ℝ)

open private wall_at_label single_wall_pair coeff_wall_pair from Library.Steps.P6dom

private structure SheetCharts (χ : Bicolouring cs) (C0 : Finset V) where
  partner : Finset V → W
  coord : Finset V → V →ₗ[ℝ] (V → ℝ)
  paired : ∀ D ∈ clusters χ, Partner χ C0 D (partner D)
  expand : ∀ D ∈ clusters χ, ∀ v : V,
    v = ∑ a ∈ D, coord D v a • σ (partner D) (lpt χ a)
  recover : ∀ D ∈ clusters χ, ∀ (v : V) (p : V → ℝ),
    v = ∑ a ∈ D, p a • σ (partner D) (lpt χ a) → ∀ a ∈ D, coord D v a = p a

private theorem exists_sheetCharts [DecidableEq B] (hirr : IsIrreducible M)
    {C0 : Finset V} (hC0 : C0 ∈ clusters χ) : Nonempty (SheetCharts χ C0) := by
  classical
  have h (D : Finset V) (hD : D ∈ clusters χ) :
      ∃ (w : W) (u : V →ₗ[ℝ] (V → ℝ)), Partner χ C0 D w ∧
        (∀ v : V, v = ∑ a ∈ D, u v a • σ w (lpt χ a)) ∧
        (∀ (v : V) (p : V → ℝ), v = ∑ a ∈ D, p a • σ w (lpt χ a) →
          ∀ a ∈ D, u v a = p a) := by
    obtain ⟨w, hw⟩ := HXP6S3Aux.partner_exists hirr hC0 hD
    obtain ⟨u, hu, hrec⟩ := HXP1L34Aux.cluster_coordinates (χ := χ) D
      (HXP6S3Aux.card_of_mem_clusters hD)
      (HXP1L34Aux.face_independent χ (cluster_iff_full_face.mp hD).1)
    refine ⟨w, u.comp (σ w⁻¹), hw, ?_, ?_⟩
    · intro v
      have e := congrArg (σ w) (hu (σ w⁻¹ v))
      simpa only [LinearMap.comp_apply, F16.Glue.geometricRepresentation_apply_inv_apply,
        map_sum, map_smul, ← lpt_eq_fan_point] using e
    · intro v p hp a ha
      have e := congrArg (σ w⁻¹) hp
      exact hrec p _ (by simpa only [map_sum, map_smul,
        F16.Glue.geometricRepresentation_inv_apply_apply, lpt_eq_fan_point] using e) a ha
  choose! w u hpair hExpand hRecover using h
  exact ⟨⟨w, u, hpair, hExpand, hRecover⟩⟩

private theorem form_act_left (u : W) (r x : V) : G (σ u r) x = G r (σ u⁻¹ x) := by
  simpa only [F16.Glue.geometricRepresentation_apply_inv_apply] using
    F16.Glue.geometricForm_geometricRepresentation cs u r (σ u⁻¹ x)

private theorem signed_chart_wall (hirr : IsIrreducible M) {C0 D : Finset V}
    (A : SheetCharts χ C0) (hD : D ∈ clusters χ) {a : V} (ha : a ∈ D) :
    ∃ r ∈ roots cs, ∃ d : ℝ, d ≠ 0 ∧ ∀ x, G r x = (A.coord D x a) * d := by
  obtain ⟨E, _, r, hr, he⟩ := wall_at_label hD ha
  let w := A.partner D
  refine ⟨σ w r, F16.Glue.geometricRepresentation_mem_roots cs w hr.2.2.1.1,
    G r (lpt χ a), single_wall_pair hirr hD hr he, ?_⟩
  intro x
  have h := congrArg (σ w⁻¹) (A.expand D hD x)
  have hx : σ w⁻¹ x = ∑ b ∈ D, A.coord D x b • lpt χ b := by
    simpa only [w, map_sum, map_smul, F16.Glue.geometricRepresentation_inv_apply_apply] using h
  exact (form_act_left w r x).trans (coeff_wall_pair hr he _ _ hx)

private theorem chart_coord_label {C0 D : Finset V} (A : SheetCharts χ C0)
    (hD : D ∈ clusters χ) {a b : V} (ha : a ∈ D) (hb : b ∈ D) :
    A.coord D (σ (A.partner D) (lpt χ a)) b = if b = a then 1 else 0 := by
  classical
  apply A.recover D hD _ (fun b => if b = a then 1 else 0) _ b hb
  rw [Finset.sum_eq_single_of_mem a ha]
  · simp
  · intro c _ hc
    simp [hc]

private theorem positive_root_pairing {p : V}
    (hp : ∀ i, 0 ≤ G p (simpleRoot i)) {r : V} (hr : r ∈ positiveRoots cs) : 0 ≤ G r p := by
  change 0 ≤ F8.CoxeterMatrix.geometricForm M r p
  rw [F8.CH.form_eq_sum]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hr.2 i) (by
    change 0 ≤ G (simpleRoot i) p
    exact (F16.Glue.geometricForm_comm (simpleRoot i) p).symm ▸ hp i)

private theorem adjacent_pairings [DecidableEq B] {θ : V}
    (hθ : ∀ i : B, 0 < G θ (simpleRoot i)) (u : W) (i : B) {r : V} (hr : r ∈ roots cs) :
    let x := σ u θ
    let y := σ (u * cs.simple i) θ
    let t := σ u (simpleRoot i)
    0 < G r x * G r y ∨
      ((r = t ∨ r = -t) ∧ G r x = -G r y ∧ G r x ≠ 0) := by
  let b := σ u⁻¹ r
  have hb : b ∈ roots cs := F16.Glue.geometricRepresentation_mem_roots cs _ hr
  have hru : σ u b = r := F16.Glue.geometricRepresentation_apply_inv_apply cs u r
  have hx : G r (σ u θ) = G b θ := by
    rw [← hru, F16.Glue.geometricForm_geometricRepresentation]
  have hy : G r (σ (u * cs.simple i) θ) = G (σ (cs.simple i) b) θ := by
    rw [F16.Glue.geometricRepresentation_mul_apply, ← hru,
      F16.Glue.geometricForm_geometricRepresentation]
    simpa only [cs.inv_simple] using (form_act_left (cs.simple i) b θ).symm
  have root_pos (b : V) (hb : b ∈ positiveRoots cs) : 0 < G b θ := by
    have h := positive_root_pairing (fun i => (hθ i).le) hb
    apply lt_of_le_of_ne h
    intro hz
    apply dominant_orbit_point_regular hθ (1 : W) hb
    simpa only [inv_one, F16.Glue.geometricRepresentation_one_apply] using hz.symm
  dsimp only
  rw [hx, hy]
  rcases F73.RootApi.pos_or_neg_mem_positiveRoots cs hb with hb | hb
  · by_cases he : b = simpleRoot i
    · right
      refine ⟨Or.inl (by rw [← hru, he]), ?_, (root_pos b hb).ne'⟩
      simp only [he, F16.Glue.geometricRepresentation_simple_simpleRoot, map_neg,
        LinearMap.neg_apply, neg_neg]
    · exact Or.inl (mul_pos (root_pos b hb)
        (root_pos _ (F73.RootApi.simple_apply_mem_positiveRoots cs hb i he)))
  · by_cases he : -b = simpleRoot i
    · right
      have hb' : b = -simpleRoot i := by
        simpa only [neg_neg] using congrArg Neg.neg he
      refine ⟨Or.inr (by rw [← hru, hb', map_neg]), ?_, ?_⟩
      · simp only [hb', map_neg, F16.Glue.geometricRepresentation_simple_simpleRoot,
          LinearMap.neg_apply, neg_neg]
      · have hp := root_pos (-b) hb
        rw [map_neg, LinearMap.neg_apply] at hp
        exact (neg_pos.mp hp).ne
    · have hp := root_pos (-b) hb
      have hq := root_pos _ (F73.RootApi.simple_apply_mem_positiveRoots cs hb i he)
      rw [map_neg, LinearMap.neg_apply] at hp
      rw [map_neg, map_neg, LinearMap.neg_apply] at hq
      exact Or.inl (mul_pos_of_neg_of_neg (neg_pos.mp hp) (neg_pos.mp hq))

private theorem chart_signs_across [DecidableEq B] (hirr : IsIrreducible M)
    {C0 D : Finset V} (A : SheetCharts χ C0) (hD : D ∈ clusters χ) {a : V} (ha : a ∈ D)
    {θ : V} (hθ : ∀ i, 0 < G θ (simpleRoot i)) (u : W) (i : B) :
    let x := σ u θ
    let y := σ (u * cs.simple i) θ
    let t := σ u (simpleRoot i)
    let c := A.coord D
    0 < c x a * c y a ∨
      (c (x + y) a = 0 ∧ c x a ≠ 0 ∧
        ∃ d : ℝ, d ≠ 0 ∧ ∀ v, G t v = c v a * d) := by
  dsimp only
  obtain ⟨r, hr, d, hd, htest⟩ := signed_chart_wall hirr A hD ha
  rcases adjacent_pairings hθ u i hr with h | ⟨hroot, hneg, hn⟩
  · rw [htest, htest] at h
    apply Or.inl
    by_contra! hnp
    exact (not_lt_of_ge (show (A.coord D (σ u θ) a * d) *
        (A.coord D (σ (u * cs.simple i) θ) a * d) ≤ 0 by
      rw [show (A.coord D (σ u θ) a * d) * (A.coord D (σ (u * cs.simple i) θ) a * d) =
        (A.coord D (σ u θ) a * A.coord D (σ (u * cs.simple i) θ) a) * (d * d) by ring]
      exact mul_nonpos_of_nonpos_of_nonneg hnp (mul_self_nonneg _))) h
  · rw [htest, htest] at hneg
    rw [htest] at hn
    refine Or.inr ⟨?_, fun hz => hn (by simp [hz]), ?_⟩
    · simp only [map_add, Pi.add_apply]
      apply (mul_eq_zero.mp ?_).resolve_right hd
      rw [add_mul, hneg, neg_add_cancel]
    · rcases hroot with h | h
      · exact ⟨d, hd, fun v => h ▸ htest v⟩
      · refine ⟨-d, neg_ne_zero.mpr hd, fun v => ?_⟩
        have ht := htest v
        rw [h, map_neg, LinearMap.neg_apply] at ht
        linarith only [ht, mul_neg (A.coord D v a) d]

private theorem mod_two_eq_of_even_difference {ι : Type*} [DecidableEq ι]
    (P Q : Finset ι) (he : ((P \ Q) ∪ (Q \ P)).card % 2 = 0) :
    P.card % 2 = Q.card % 2 := by
  have hd : Disjoint (P \ Q) (Q \ P) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
  rw [Finset.card_union_of_disjoint hd] at he
  have hp := Finset.card_sdiff_add_card_inter P Q
  have hq := Finset.card_sdiff_add_card_inter Q P
  rw [Finset.inter_comm Q P] at hq
  omega

private theorem even_of_ridge_fibers {ι κ : Type*} [DecidableEq κ]
    (S : Finset ι) (f : ι → κ) (h : ∀ b ∈ S.image f, (S.filter (fun a => f a = b)).card = 2) :
    S.card % 2 = 0 := by
  have he : S.card = (S.image f).card * 2 := calc
    _ = ∑ b ∈ S.image f, (S.filter (fun a => f a = b)).card :=
      Finset.card_eq_sum_card_fiberwise (s := S) (t := S.image f) (f := f)
        (fun a ha => Finset.mem_image_of_mem f ha)
    _ = _ := Finset.sum_const_nat h
  omega

private noncomputable def signedCoord {C0 : Finset V} (A : SheetCharts χ C0)
    (D : Finset V) (x a : V) : ℝ :=
  if a ∈ C0 then -A.coord D x a else A.coord D x a

private noncomputable def coveredCharts {C0 : Finset V} (A : SheetCharts χ C0) (x : V) :
    Finset (Finset V) :=
  (clusters χ).filter fun D =>
    P6DOM.Kset χ C0 ⊆ D ∧ ∀ a ∈ D \ P6DOM.Kset χ C0, 0 < signedCoord A D x a

private theorem inter_eq_erase_of_sdiff {D E : Finset V} {a : V}
    (he : D \ E = {a}) : D ∩ E = D.erase a := by
  classical
  have ha := Finset.mem_sdiff.mp (he.symm ▸ Finset.mem_singleton_self a)
  ext b
  constructor
  · intro hb
    obtain ⟨hbD, hbE⟩ := Finset.mem_inter.mp hb
    exact Finset.mem_erase.mpr ⟨fun e => ha.2 (e ▸ hbE), hbD⟩
  · intro hb
    obtain ⟨hne, hbD⟩ := Finset.mem_erase.mp hb
    refine Finset.mem_inter.mpr ⟨hbD, ?_⟩
    by_contra hbE
    exact hne (Finset.mem_singleton.mp (he ▸ Finset.mem_sdiff.mpr ⟨hbD, hbE⟩))

/-- The two sheets over each shared ridge contribute an even number of changes. -/
private theorem covered_parity_across (hirr : IsIrreducible M)
    {C0 : Finset V} (hC0 : C0 ∈ clusters χ) (A : SheetCharts χ C0)
    {θ : V} (hθ : ∀ i, 0 < G θ (simpleRoot i)) (u : W) (i : B) :
    (coveredCharts A (σ u θ)).card % 2 = (coveredCharts A (σ (u * cs.simple i) θ)).card % 2 := by
  classical
  let x := σ u θ
  let y := σ (u * cs.simple i) θ
  let m := x + y
  let K := P6DOM.Kset χ C0
  let P := coveredCharts A x
  let Q := coveredCharts A y
  let S := (P \ Q) ∪ (Q \ P)
  let hinge (D : Finset V) (a : V) := a ∈ D \ K ∧ A.coord D m a = 0 ∧
    ∀ b ∈ D \ K, b ≠ a → 0 < signedCoord A D m b
  have sameOrCross {D : Finset V} {a : V} (hD : D ∈ clusters χ) (ha : a ∈ D) :
      (A.coord D m a ≠ 0 →
        (0 < signedCoord A D x a ↔ 0 < signedCoord A D m a) ∧
        (0 < signedCoord A D y a ↔ 0 < signedCoord A D m a)) ∧
      (A.coord D m a = 0 →
        (0 < signedCoord A D x a ↔ ¬ 0 < signedCoord A D y a) ∧
        ∃ d : ℝ, d ≠ 0 ∧ ∀ v, G (σ u (simpleRoot i)) v = A.coord D v a * d) := by
    have h := chart_signs_across hirr A hD ha hθ u i
    change 0 < A.coord D x a * A.coord D y a ∨
      (A.coord D m a = 0 ∧ A.coord D x a ≠ 0 ∧ _) at h
    have hadd : A.coord D m a = A.coord D x a + A.coord D y a := by
      simp only [m, map_add, Pi.add_apply]
    rcases h with hp | ⟨hz, hn, d, hd, hf⟩
    · have hs : (0 < A.coord D x a ∧ 0 < A.coord D y a) ∨
          (A.coord D x a < 0 ∧ A.coord D y a < 0) := mul_pos_iff.mp hp
      have hne : A.coord D m a ≠ 0 := by
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith only [hadd, h1, h2]
      refine ⟨fun _ => ?_, fun h => (hne h).elim⟩
      rcases hs with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
        by_cases ha0 : a ∈ C0 <;> simp only [signedCoord, ha0, ite_true, ite_false] <;>
        constructor <;> constructor <;> intro h <;> linarith
    · refine ⟨fun h => (h hz).elim, fun _ => ⟨?_, d, hd, hf⟩⟩
      rcases lt_or_gt_of_ne hn with hl | hl <;>
        by_cases ha0 : a ∈ C0 <;> simp only [signedCoord, ha0, ite_true, ite_false] <;>
        constructor <;> intro h <;> linarith
  have zero_unique {D : Finset V} {a b : V} (hD : D ∈ clusters χ)
      (ha : a ∈ D) (hb : b ∈ D) (hza : A.coord D m a = 0) (hzb : A.coord D m b = 0) :
      a = b := by
    obtain ⟨_, d, hd, hdv⟩ := (sameOrCross hD ha).2 hza
    obtain ⟨_, e, _, hev⟩ := (sameOrCross hD hb).2 hzb
    by_contra hne
    have he := (hdv (σ (A.partner D) (lpt χ a))).symm.trans (hev _)
    rw [chart_coord_label A hD ha ha, chart_coord_label A hD ha hb,
      ite_eq_left rfl, ite_eq_right (show b ≠ a from fun h => hne h.symm),
      one_mul, zero_mul] at he
    exact hd he
  have toggle (D : Finset V) :
      D ∈ S ↔ D ∈ clusters χ ∧ K ⊆ D ∧ ∃ a, hinge D a := by
    simp only [S, Finset.mem_union, Finset.mem_sdiff]
    have hp : D ∈ P ↔ D ∈ clusters χ ∧ K ⊆ D ∧
        ∀ a ∈ D \ K, 0 < signedCoord A D x a := by simp only [P, coveredCharts, Finset.mem_filter, K]
    have hq : D ∈ Q ↔ D ∈ clusters χ ∧ K ⊆ D ∧
        ∀ a ∈ D \ K, 0 < signedCoord A D y a := by simp only [Q, coveredCharts, Finset.mem_filter, K]
    rw [hp,hq]
    constructor
    · intro h
      have hD : D ∈ clusters χ := h.elim (fun h => h.1.1) (fun h => h.1.1)
      have hKD : K ⊆ D := h.elim (fun h => h.1.2.1) (fun h => h.1.2.1)
      have hne : ¬ ((∀ a ∈ D \ K, 0 < signedCoord A D x a) ↔
          (∀ a ∈ D \ K, 0 < signedCoord A D y a)) := by
        intro he
        rcases h with ⟨⟨_, _, hx⟩, hy⟩ | ⟨⟨_, _, hy⟩, hx⟩
        · exact hy ⟨hD, hKD, he.mp hx⟩
        · exact hx ⟨hD, hKD, he.mpr hy⟩
      obtain ⟨a, ha, hza⟩ : ∃ a ∈ D \ K, A.coord D m a = 0 := by
        by_contra! hn
        apply hne
        constructor <;> intro he b hb
        · have hsign := (sameOrCross hD (Finset.mem_sdiff.mp hb).1).1 (hn b hb)
          exact hsign.2.mpr (hsign.1.mp (he b hb))
        · have hsign := (sameOrCross hD (Finset.mem_sdiff.mp hb).1).1 (hn b hb)
          exact hsign.1.mpr (hsign.2.mp (he b hb))
      refine ⟨hD, hKD, a, ha, hza, ?_⟩
      intro b hb hba
      have hzb : A.coord D m b ≠ 0 := fun he =>
        hba (zero_unique hD (Finset.mem_sdiff.mp hb).1 (Finset.mem_sdiff.mp ha).1 he hza)
      have hsign := (sameOrCross hD (Finset.mem_sdiff.mp hb).1).1 hzb
      rcases h with ⟨⟨_, _, hx⟩, _⟩ | ⟨⟨_, _, hy⟩, _⟩
      · exact hsign.1.mp (hx b hb)
      · exact hsign.2.mp (hy b hb)
    · rintro ⟨hD, hKD, a, ha, hz, hm⟩
      have hsign := ((sameOrCross hD (Finset.mem_sdiff.mp ha).1).2 hz).1
      have he (b : V) (hb : b ∈ D \ K) (hba : b ≠ a) :
          0 < signedCoord A D x b ∧ 0 < signedCoord A D y b := by
        have hzb : A.coord D m b ≠ 0 := fun hn =>
          hba (zero_unique hD (Finset.mem_sdiff.mp hb).1 (Finset.mem_sdiff.mp ha).1 hn hz)
        have disj := (sameOrCross hD (Finset.mem_sdiff.mp hb).1).1 hzb
        exact ⟨disj.1.mpr (hm b hb hba), disj.2.mpr (hm b hb hba)⟩
      have hx : (∀ b ∈ D \ K, 0 < signedCoord A D x b) ↔ 0 < signedCoord A D x a := by
        refine ⟨fun h => h a ha, fun h b hb => ?_⟩
        by_cases hba : b = a
        · rwa [hba]
        · exact (he b hb hba).1
      have hy : (∀ b ∈ D \ K, 0 < signedCoord A D y b) ↔ 0 < signedCoord A D y a := by
        refine ⟨fun h => h a ha, fun h b hb => ?_⟩
        by_cases hba : b = a
        · rwa [hba]
        · exact (he b hb hba).2
      rw [hx,hy]
      by_cases hs : 0 < signedCoord A D x a
      · exact Or.inl ⟨⟨hD, hKD, hs⟩, fun h => (hsign.mp hs) h.2.2⟩
      · have ht : 0 < signedCoord A D y a := by
          by_contra hn
          exact hs (hsign.mpr hn)
        exact Or.inr ⟨⟨hD, hKD, ht⟩, fun h => hs h.2.2⟩
  let removed (D : Finset V) : V :=
    if h : D ∈ S then ((toggle D).mp h).2.2.choose else 0
  have hrem {D : Finset V} (hD : D ∈ S) : hinge D (removed D) := by
    simp only [removed, dite_eq_left hD]
    exact ((toggle D).mp hD).2.2.choose_spec
  let f (D : Finset V) := D.erase (removed D)
  apply mod_two_eq_of_even_difference P Q
  change S.card % 2 = 0
  apply even_of_ridge_fibers S f
  intro R hR
  obtain ⟨D, hDS, rfl⟩ := Finset.mem_image.mp hR
  let a := removed D
  have hHa : hinge D a := hrem hDS
  obtain ⟨ha, hza, hma⟩ := hHa
  obtain ⟨hD, hKD, _⟩ := (toggle D).mp hDS
  obtain ⟨haD, haK⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨E, hE, r, hw, hdiff⟩ := wall_at_label hD haD
  have hRidge : D ∩ E = D.erase a := inter_eq_erase_of_sdiff hdiff
  have hKE : K ⊆ E := by
    intro k hk
    have hka : k ≠ a := fun e => haK (show a ∈ K from e ▸ hk)
    have he : k ∈ D.erase a := Finset.mem_erase.mpr ⟨hka, hKD hk⟩
    rw [← hRidge] at he
    exact (Finset.mem_inter.mp he).2
  have hcard := Finset.card_sdiff_add_card_inter E D
  have hwcard := hw.2.1
  rw [Finset.inter_comm E D, HXP6S3Aux.card_of_mem_clusters hE] at hcard
  rw [HXP6S3Aux.card_of_mem_clusters hD] at hwcard
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (show (E \ D).card = 1 by omega)
  have ⟨hbE, hbD⟩ := Finset.mem_sdiff.mp (hb.symm ▸ Finset.mem_singleton_self b)
  have hErase : E.erase b = D.erase a := by
    rw [← inter_eq_erase_of_sdiff hb, Finset.inter_comm, hRidge]
  have common (d : V) (hd : d ∈ D.erase a) :
      σ (A.partner E) (lpt χ d) = σ (A.partner D) (lpt χ d) := by
    have hd' := Finset.mem_inter.mp (hRidge.symm ▸ hd)
    apply HXP6JUAux.eq_of_cluster_pairings hirr hC0
    intro c hc
    exact (A.paired E hE c hc d hd'.2).trans (A.paired D hD c hc d hd'.1).symm
  let p (d : V) : ℝ := if d = b then 0 else A.coord D m d
  have hp : m = ∑ d ∈ E, p d • σ (A.partner E) (lpt χ d) := calc
    m = ∑ d ∈ D, A.coord D m d • σ (A.partner D) (lpt χ d) := A.expand D hD m
    _ = ∑ d ∈ D.erase a, A.coord D m d • σ (A.partner D) (lpt χ d) := by
      symm
      apply Finset.sum_subset (Finset.erase_subset a D)
      intro d hd hn
      have he : d = a := by simpa only [Finset.mem_erase, hd, and_true, not_not] using hn
      simp only [he, hza, zero_smul]
    _ = ∑ d ∈ E.erase b, p d • σ (A.partner E) (lpt χ d) := by
      rw [← hErase]
      exact Finset.sum_congr rfl fun d hd => by
        rw [common d (hErase ▸ hd)]
        simp [p, (Finset.mem_erase.mp hd).1]
    _ = ∑ d ∈ E, p d • σ (A.partner E) (lpt χ d) := by
      apply Finset.sum_subset (Finset.erase_subset b E)
      intro d hd hn
      have he : d = b := by simpa only [Finset.mem_erase, hd, and_true, not_not] using hn
      simp [p, he]
  have hrE := A.recover E hE m p hp
  have hhb : hinge E b := by
    refine ⟨Finset.mem_sdiff.mpr ⟨hbE, fun hk => hbD (hKD hk)⟩,
      by simpa only [p, ite_eq_left rfl] using hrE b hbE, ?_⟩
    intro d hd hdb
    obtain ⟨hdE, hdK⟩ := Finset.mem_sdiff.mp hd
    have he : d ∈ D.erase a := hErase ▸ Finset.mem_erase.mpr ⟨hdb, hdE⟩
    have hr := hma d (Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp he).2, hdK⟩)
      (Finset.mem_erase.mp he).1
    simpa only [signedCoord, hrE d hdE, p, ite_eq_right hdb] using hr
  have hES : E ∈ S := (toggle E).mpr ⟨hE, hKE, b, hhb⟩
  have hrb : removed E = b := zero_unique hE
    (Finset.mem_sdiff.mp (hrem hES).1).1 hbE (hrem hES).2.1 hhb.2.1
  have hEq : S.filter (fun T => f T = f D) = {D, E} := by
    ext T
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hTS, hT⟩
      apply cluster_at_wall hD hE ((toggle T).mp hTS).1 hw
      rw [hRidge]
      change f D ⊆ T
      rw [← hT]
      exact Finset.erase_subset _ _
    · rintro (rfl | rfl)
      · exact ⟨hDS, rfl⟩
      · exact ⟨hES, by simpa only [f, hrb] using hErase⟩
  rw [hEq, Finset.card_pair hw.1]

private theorem base_chart_expand {C0 : Finset V} (hC0 : C0 ∈ clusters χ)
    (A : SheetCharts χ C0) (v : V) : v = ∑ b ∈ C0, A.coord C0 v b • lpt χ b := by
  calc
    _ = ∑ b ∈ C0, A.coord C0 v b • σ (A.partner C0) (lpt χ b) := A.expand C0 hC0 v
    _ = _ := Finset.sum_congr rfl fun b hb => by
      rw [partner_fixes_common_label (A.paired C0 hC0) hb hb]

private theorem exists_orbit_with_negative_coordinates [DecidableEq B] (hirr : IsIrreducible M)
    {C0 : Finset V} (hC0 : C0 ∈ clusters χ) (A : SheetCharts χ C0)
    {θ : V} (hθ : ∀ i, 0 < G θ (simpleRoot i)) :
    ∃ u : W, ∀ b ∈ C0, A.coord C0 (σ u θ) b < 0 := by
  classical
  let v := ∑ b ∈ C0, (-1 : ℝ) • lpt χ b
  have hneg (b : V) (hb : b ∈ C0) : A.coord C0 v b = -1 := by
    apply A.recover C0 hC0 v (fun _ => -1) _ b hb
    exact Finset.sum_congr rfl fun a ha => by
      rw [partner_fixes_common_label (A.paired C0 hC0) ha ha]
  let _ : Fintype W := Fintype.ofFinite W
  obtain ⟨w, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun w : W => G (σ w v) θ) ⟨(1 : W), Finset.mem_univ _⟩
  have hdom (i : B) : 0 ≤ G (σ w v) (simpleRoot i) := by
    have hf := hmax (cs.simple i * w) (Finset.mem_univ _)
    change G (σ (cs.simple i * w) v) θ ≤ G (σ w v) θ at hf
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_apply,
      map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      F16.Glue.geometricForm_comm (simpleRoot i) (σ w v),
      F16.Glue.geometricForm_comm (simpleRoot i) θ] at hf
    by_contra! h
    nlinarith only [hf, mul_neg_of_neg_of_pos h (hθ i)]
  refine ⟨w⁻¹, fun b hb => ?_⟩
  obtain ⟨r, hr, d, hd, ht⟩ := signed_chart_wall hirr A hC0 hb
  have hv := ht v
  rw [hneg b hb, neg_one_mul] at hv
  let r' := σ w r
  have hr' : r' ∈ roots cs := F16.Glue.geometricRepresentation_mem_roots cs w hr
  have hform : G r' (σ w v) = -d :=
    (F16.Glue.geometricForm_geometricRepresentation cs w r v).trans hv
  have hw : G r' θ = A.coord C0 (σ w⁻¹ θ) b * d :=
    (form_act_left w r θ).trans (ht _)
  rcases F73.RootApi.pos_or_neg_mem_positiveRoots cs hr' with hpos | hneg
  · have hp := positive_root_pairing hdom hpos
    rw [hform] at hp
    have hd' : d < 0 := lt_of_le_of_ne (by linarith only [hp]) hd
    have ht' : 0 < G r' θ := by
      apply lt_of_le_of_ne (positive_root_pairing (fun j => (hθ j).le) hpos)
      intro hn
      apply dominant_orbit_point_regular hθ (1 : W) hpos
      simpa only [inv_one, F16.Glue.geometricRepresentation_one_apply] using hn.symm
    rw [hw] at ht'
    exact neg_of_mul_pos_left ht' hd'.le
  · have hp := positive_root_pairing hdom hneg
    change 0 ≤ G (-r') (σ w v) at hp
    rw [map_neg, LinearMap.neg_apply, hform, neg_neg] at hp
    have hd' : 0 < d := lt_of_le_of_ne hp hd.symm
    have ht' : 0 < G (-r') θ := by
      apply lt_of_le_of_ne (positive_root_pairing (fun j => (hθ j).le) hneg)
      intro hn
      apply dominant_orbit_point_regular hθ (1 : W) hneg
      simpa only [inv_one, F16.Glue.geometricRepresentation_one_apply] using hn.symm
    rw [map_neg, LinearMap.neg_apply, hw] at ht'
    exact neg_of_mul_neg_left (neg_pos.mp ht') hd'.le

open private sub_pairing from Library.Steps.P6dom

/-- At a point with negative base coordinates, the base is the sole covering cluster. -/
private theorem covered_at_negative_base (hirr : IsIrreducible M)
    (hcr : IsCryst M) {C0 : Finset V} (hC0 : C0 ∈ clusters χ)
    (A : SheetCharts χ C0) {v : V} (hv : ∀ a ∈ C0, A.coord C0 v a < 0) :
    coveredCharts A v = {C0} := by
  classical
  let K := P6DOM.Kset χ C0
  have hK0 : K ⊆ C0 := Finset.filter_subset _ _
  ext D
  rw [Finset.mem_singleton]
  change (D ∈ (clusters χ).filter _) ↔ D = C0
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hD, hKD, hSign⟩
    let w := A.partner D
    let p := A.coord D v
    let j := D ∩ C0
    let U := D \ C0
    let y := ∑ a ∈ j, p a • lpt χ a
    let z := ∑ a ∈ U, p a • lpt χ a
    have hpa (a : V) (ha : a ∈ U) : 0 < p a := by
      obtain ⟨haD, ha0⟩ := Finset.mem_sdiff.mp ha
      have haK : a ∉ K := fun hk => ha0 (hK0 hk)
      simpa only [signedCoord, ite_eq_right ha0, p] using hSign a (Finset.mem_sdiff.mpr ⟨haD, haK⟩)
    have hyz : v = σ w z + y := by
      let f (a : V) := p a • σ w (lpt χ a)
      have hsplit : D \ j = U := by
        ext a
        simp only [j, U, Finset.mem_sdiff, Finset.mem_inter]
        tauto
      have hs : (∑ a ∈ U, f a) + ∑ a ∈ j, f a = ∑ a ∈ D, f a := by
        rw [← hsplit, Finset.sum_sdiff (Finset.inter_subset_left (s₁ := D) (s₂ := C0))]
      have hY : (∑ a ∈ j, f a) = y := by
        apply Finset.sum_congr rfl
        intro a ha
        obtain ⟨haD, haC⟩ := Finset.mem_inter.mp ha
        dsimp only [f, w]
        rw [partner_fixes_common_label (A.paired D hD) haC haD]
      have hZ : (∑ a ∈ U, f a) = σ w z := by simp only [z, f, map_sum, map_smul]
      rw [hY, hZ] at hs
      exact (A.expand D hD v).trans hs.symm
    let q (b : V) := A.coord C0 v b - if b ∈ D then p b else 0
    have hY : y = ∑ b ∈ C0, (if b ∈ D then p b else 0) • lpt χ b := by
      have he : j = C0.filter (fun b => b ∈ D) := by
        ext b
        simp only [j, Finset.mem_inter, Finset.mem_filter, and_comm]
      dsimp only [y]
      rw [he, Finset.sum_filter]
      exact Finset.sum_congr rfl fun b _ => by
        by_cases hb : b ∈ D <;> simp [hb]
    have hzExpand : σ w z = ∑ b ∈ C0, q b • lpt χ b := by
      calc
        _ = v - y := eq_sub_of_add_eq hyz.symm
        _ = _ := by
          conv_lhs => rw [base_chart_expand hC0 A v, hY]
          simp only [q, sub_smul, Finset.sum_sub_distrib]
    have hdiff (b : V) (hb : b ∈ C0) : 0 ≤ G (lpt χ b) (σ w z - z) := by
      simp only [z, map_sub, map_sum, map_smul, smul_eq_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_nonneg
      intro a ha
      have haD := (Finset.mem_sdiff.mp ha).1
      have hapos := ((CpfApi.mem_gammaC_iff χ D).mp (cluster_iff_full_face.mp hD).1).1 haD
      have ht := sub_pairing hirr hcr hC0 hapos (fun c hc => A.paired D hD c hc a haD) hb
      have hn : G (lpt χ a - σ w (lpt χ a)) (lpt χ b) ≤ 0 := by
        rw [ht]
        split <;> simp
      rw [map_sub, LinearMap.sub_apply, F16.Glue.geometricForm_comm (lpt χ a),
        F16.Glue.geometricForm_comm (σ w (lpt χ a))] at hn
      rw [← mul_sub]
      exact mul_nonneg (hpa a ha).le (by linarith only [hn])
    have hGram : G (σ w z) (σ w z - z) ≤ 0 := by
      calc
        _ = G (∑ b ∈ C0, q b • lpt χ b) (σ w z - z) :=
          congrArg (fun l => G l (σ w z - z)) hzExpand
        _ ≤ 0 := by
          simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
          apply Finset.sum_nonpos
          intro b hb
          by_cases hbD : b ∈ D
          · have he := F16.Glue.geometricForm_geometricRepresentation cs w (lpt χ b) z
            change G (σ (A.partner D) (lpt χ b)) (σ w z) = _ at he
            rw [partner_fixes_common_label (A.paired D hD) hb hbD] at he
            rw [map_sub, he, sub_self, mul_zero]
          · exact mul_nonpos_of_nonpos_of_nonneg
              (by simpa only [q, ite_eq_right hbD, sub_zero] using (hv b hb).le) (hdiff b hb)
    have hzEq : σ w z = z := by
      by_contra hn
      have hpos := F16.Glue.geometricForm_pos cs _ (sub_ne_zero.mpr hn)
      have hnorm := F16.Glue.geometricForm_geometricRepresentation cs w z z
      rw [LinearMap.BilinForm.sub_left, LinearMap.BilinForm.sub_right,
        LinearMap.BilinForm.sub_right, F16.Glue.geometricForm_comm z (σ w z), hnorm] at hpos
      rw [map_sub, hnorm] at hGram
      linarith only [hGram, hpos]
    have hsub : D ⊆ C0 := by
      intro a haD
      by_contra ha0
      have haU : a ∈ U := Finset.mem_sdiff.mpr ⟨haD, ha0⟩
      have hface := (cluster_iff_full_face.mp hD).1
      have hapos := ((CpfApi.mem_gammaC_iff χ D).mp hface).1 haD
      have hac : insert a K ∈ gammaC χ :=
        (CpfApi.gammaC_isComplex cs χ).2 D hface _ (Finset.insert_subset_iff.mpr ⟨haD, hKD⟩)
      have hg : P6DOM.IsG χ C0 a (σ w (lpt χ a)) := fun b hb => A.paired D hD b hb a haD
      have hex := base_chart_expand hC0 A (σ w (lpt χ a))
      have hn := HXP6DOMAux.dominance_coefficients hirr hcr hC0 hapos hac hg _ hex
      obtain ⟨i, hdrop⟩ := HXP6DOMAux.base_drop hirr hcr hC0 hD haD ha0 hg _ hex hn
      have hpos : 0 < ∑ b ∈ U, p b * (lpt χ b i - (σ w (lpt χ b)) i) :=
        Finset.sum_pos'
          (fun b hb => mul_nonneg (hpa b hb).le
            (sub_nonneg.mpr (partner_coord_le_label hirr hcr hC0 hD (A.paired D hD)
              (Finset.mem_sdiff.mp hb).1 i)))
          ⟨a, haU, mul_pos (hpa a haU) (sub_pos.mpr hdrop)⟩
      have he := congrArg (fun x : V => x i) hzEq
      simp only [z, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finsupp.smul_apply, smul_eq_mul] at he
      simp only [mul_sub, Finset.sum_sub_distrib, he, sub_self, lt_self_iff_false] at hpos
    exact Finset.eq_of_subset_of_card_le hsub (by
      rw [HXP6S3Aux.card_of_mem_clusters hC0, HXP6S3Aux.card_of_mem_clusters hD])
  · rintro rfl
    exact ⟨hC0, hK0, fun a ha => by
      have ha0 := (Finset.mem_sdiff.mp ha).1
      simpa only [signedCoord, ite_eq_left ha0, neg_pos] using hv a ha0⟩

/-- An odd count in one Weyl chamber gives a signed sheet in every chamber. -/
private theorem sheet_coordinates (hirr : IsIrreducible M) (hcryst : IsCryst M)
    {C0 : Finset V} (hC0 : C0 ∈ clusters χ) {θ : V}
    (hθ : ∀ i : B, 0 < G θ (simpleRoot i)) (u : W) :
    let K := P6DOM.Kset χ C0
    ∃ D ∈ clusters χ, K ⊆ D ∧ D \ K ⊆ P6DOM.linkVerts χ K ∧ ∃ ρ₀ : W,
      Partner χ C0 D ρ₀ ∧ ∃ q : V → ℝ,
        σ u θ = ∑ a ∈ D, q a • σ ρ₀ (lpt χ a) ∧
        ∀ a ∈ D \ K, if a ∈ C0 then q a < 0 else 0 < q a := by
  classical
  let K := P6DOM.Kset χ C0
  obtain ⟨A⟩ := exists_sheetCharts hirr hC0
  obtain ⟨u₀, hu₀⟩ := exists_orbit_with_negative_coordinates hirr hC0 A hθ
  have hParity : ∀ w : W, (coveredCharts A (σ w θ)).card % 2 =
      (coveredCharts A (σ (1 : W) θ)).card % 2 := by
    intro w
    apply cs.simple_induction_right (p := fun w =>
      (coveredCharts A (σ w θ)).card % 2 = (coveredCharts A (σ (1 : W) θ)).card % 2)
    · rfl
    · intro w i h
      exact (covered_parity_across hirr hC0 A hθ w i).symm.trans h
  have hOdd := (hParity u).trans (hParity u₀).symm
  rw [covered_at_negative_base hirr hcryst hC0 A hu₀, Finset.card_singleton] at hOdd
  obtain ⟨D, hD⟩ := Finset.card_pos.mp (show 0 < (coveredCharts A (σ u θ)).card by omega)
  change D ∈ (clusters χ).filter _ at hD
  obtain ⟨hD, hKD, hSign⟩ := Finset.mem_filter.mp hD
  refine ⟨D, hD, hKD, ?_, A.partner D, A.paired D hD, A.coord D (σ u θ),
    A.expand D hD _, ?_⟩
  · intro a ha
    obtain ⟨haD, haK⟩ := Finset.mem_sdiff.mp ha
    have hface := (cluster_iff_full_face.mp hD).1
    exact Finset.mem_filter.mpr
      ⟨((CpfApi.mem_gammaC_iff χ D).mp hface).1 haD, haK,
        (CpfApi.gammaC_isComplex cs χ).2 D hface (insert a K)
          (Finset.insert_subset_iff.mpr ⟨haD, hKD⟩)⟩
  · intro a ha
    by_cases ha0 : a ∈ C0 <;>
      simpa only [signedCoord, ha0, ite_true, ite_false, neg_pos] using hSign a ha

private theorem sheet_loss_bounds (dom : P6DOM.DOM53)
    (hirr : IsIrreducible M) (hcryst : IsCryst M)
    {C0 D : Finset V} (hC0 : C0 ∈ clusters χ) (hD : D ∈ clusters χ)
    {ρ₀ : W} (hρ₀ : Partner χ C0 D ρ₀)
    (hKD : P6DOM.Kset χ C0 ⊆ D)
    (hlink : D \ P6DOM.Kset χ C0 ⊆ P6DOM.linkVerts χ (P6DOM.Kset χ C0))
    (coord : V →ₗ[ℝ] (V → ℝ))
    (expand : ∀ v : V, v = ∑ b ∈ C0, coord v b • lpt χ b)
    (hBasis : ∀ a ∈ C0, ∀ k ∈ C0, coord (lpt χ a) k = if k = a then 1 else 0)
    (q : V → ℝ)
    (hSign : ∀ a ∈ D \ P6DOM.Kset χ C0, if a ∈ C0 then q a < 0 else 0 < q a) :
    let K := P6DOM.Kset χ C0
    ∃ L : V → V → ℝ,
      (∀ a ∈ D \ K, ∀ k ∈ K, L a k ≤ q a * coord (σ ρ₀ (lpt χ a)) k) ∧
      ∀ C ∈ clusters χ, ∀ ρ : W, Partner χ C D ρ → ∀ a ∈ D \ K, ∀ i : B,
        -(∑ k ∈ K, L a k * (lpt χ k i - (σ ρ (lpt χ k)) i)) ≤
          q a * ((σ ρ (lpt χ a)) i - (σ ρ₀ (lpt χ a)) i) := by
  classical
  let K := P6DOM.Kset χ C0
  have hKC0 : K ⊆ C0 := Finset.filter_subset _ _
  have perLabel (a : V) (ha : a ∈ D \ K) :
      ∃ L : V → ℝ, (∀ k ∈ K, L k ≤ q a * coord (σ ρ₀ (lpt χ a)) k) ∧
        ∀ C ∈ clusters χ, ∀ ρ : W, Partner χ C D ρ → ∀ i : B,
          -(∑ k ∈ K, L k * (lpt χ k i - (σ ρ (lpt χ k)) i)) ≤
            q a * ((σ ρ (lpt χ a)) i - (σ ρ₀ (lpt χ a)) i) := by
    obtain ⟨haD, haK⟩ := Finset.mem_sdiff.mp ha
    by_cases ha0 : a ∈ C0
    · have hfix := partner_fixes_common_label hρ₀ ha0 haD
      have hq : q a < 0 := by simpa only [ite_eq_left ha0] using hSign a ha
      refine ⟨fun _ => 0, ?_, ?_⟩
      · intro k hk
        have hne : k ≠ a := fun he => haK (he ▸ hk)
        simp only [hfix, hBasis a ha0 k (hKC0 hk), ite_eq_right hne, mul_zero, le_refl]
      · intro C hC ρ hρ i
        have hdiff := sub_nonpos.mpr (partner_coord_le_label hirr hcryst hC hD hρ haD i)
        simpa only [zero_mul, Finset.sum_const_zero, neg_zero, hfix] using
          mul_nonneg_of_nonpos_of_nonpos hq.le hdiff
    · have hq : 0 < q a := by simpa only [ite_eq_right ha0] using hSign a ha
      have halink := hlink ha
      unfold P6DOM.linkVerts at halink
      obtain ⟨hapos, _, hface⟩ := Finset.mem_filter.mp halink
      obtain ⟨ν, _, hνUpper, hνLoss⟩ := dom B W M cs hirr hcryst χ C0 hC0 a hapos ha0 hface
      have hg0 : P6DOM.IsG χ C0 a (σ ρ₀ (lpt χ a)) := fun b hb => hρ₀ b hb a haD
      refine ⟨fun k => q a * ν k, ?_, ?_⟩
      · intro k hk
        exact mul_le_mul_of_nonneg_left (hνUpper _ hg0 _ (expand _) k hk) hq.le
      · intro C hC ρ hρ i
        have hn := hνLoss C hC _ _ (fun b hb => hρ b hb a haD) hg0
          (fun k => σ ρ (lpt χ k)) (fun k hk b hb => hρ b hb k (hKD hk)) i
        simp only [Finsupp.sub_apply] at hn
        have hd :
            -(∑ k ∈ K, ν k * (lpt χ k i - (σ ρ (lpt χ k)) i)) ≤
              (σ ρ (lpt χ a)) i - (σ ρ₀ (lpt χ a)) i := by
          linarith only [hn]
        simpa only [mul_neg, Finset.mul_sum, mul_assoc] using mul_le_mul_of_nonneg_left hd hq.le
  let L (a k : V) := if ha : a ∈ D \ K then (perLabel a ha).choose k else 0
  refine ⟨L, ?_, ?_⟩
  · intro a ha k hk
    have ha' : a ∈ D \ K := ha
    simpa only [L, dite_eq_left ha'] using (perLabel a ha').choose_spec.1 k hk
  · intro C hC ρ hρ a ha i
    have ha' : a ∈ D \ K := ha
    simpa only [L, dite_eq_left ha'] using (perLabel a ha').choose_spec.2 C hC ρ hρ i

/-- The total coordinate gain is bounded below by the unused budget on the common face. -/
private theorem sum_budget_lower_bound {ι : Type*} [DecidableEq ι] {K D : Finset ι} (hKD : K ⊆ D)
    {f p q : ι → ℝ} (L : ι → ι → ℝ)
    (hface : ∀ k ∈ K, f k = -q k * p k)
    (hLoss : ∀ a ∈ D \ K, -(∑ k ∈ K, L a k * p k) ≤ f a) :
    (∑ k ∈ K, (-q k - ∑ a ∈ D \ K, L a k) * p k) ≤ ∑ a ∈ D, f a := by
  have hswap : (∑ k ∈ K, (∑ a ∈ D \ K, L a k) * p k) =
      ∑ a ∈ D \ K, ∑ k ∈ K, L a k * p k := by
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  have hsum := Finset.sum_le_sum hLoss
  rw [Finset.sum_neg_distrib] at hsum
  have hfaceSum := Finset.sum_congr rfl hface
  rw [← Finset.sum_sdiff hKD]
  simp only [sub_mul, Finset.sum_sub_distrib, hswap, ← hfaceSum]
  linarith only [hsum]

/-- Equality of sheet vectors forces every loss on the common face to vanish. -/
private theorem partner_dominance (hirr : IsIrreducible M) (hcryst : IsCryst M)
    {K C0 D : Finset V} (hKC0 : K ⊆ C0) (hKD : K ⊆ D) (hD : D ∈ clusters χ)
    {ρ₀ : W} (hρ₀ : Partner χ C0 D ρ₀) {v : V}
    (coord : V →ₗ[ℝ] (V → ℝ))
    (hBasis : ∀ a ∈ C0, ∀ k ∈ C0, coord (lpt χ a) k = if k = a then 1 else 0)
    (hNeg : ∀ k ∈ K, coord v k < 0)
    {q : V → ℝ} {L : V → V → ℝ}
    (hq : v = ∑ a ∈ D, q a • σ ρ₀ (lpt χ a))
    (hUpper : ∀ a ∈ D \ K, ∀ k ∈ K, L a k ≤ q a * coord (σ ρ₀ (lpt χ a)) k)
    (hLoss : ∀ C ∈ clusters χ, ∀ ρ : W, Partner χ C D ρ → ∀ a ∈ D \ K, ∀ i : B,
      -(∑ k ∈ K, L a k * (lpt χ k i - (σ ρ (lpt χ k)) i)) ≤
        q a * ((σ ρ (lpt χ a)) i - (σ ρ₀ (lpt χ a)) i)) :
    ∀ C ∈ clusters χ, ∀ ρ : W, Partner χ C D ρ →
      (∀ i : B, v i ≤ (σ (ρ * ρ₀⁻¹) v) i) ∧
        (σ (ρ * ρ₀⁻¹) v = v → ∀ k ∈ K, lpt χ k - σ ρ (lpt χ k) = 0) := by
  classical
  let budget (k : V) := -q k - ∑ a ∈ D \ K, L a k
  have hBudget (k : V) (hk : k ∈ K) : 0 < budget k := by
    let f (a : V) := q a * coord (σ ρ₀ (lpt χ a)) k
    have hk0 := hKC0 hk
    have hs : coord v k = ∑ a ∈ D, f a := by
      rw [hq, map_sum]
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f]
    have hSumK : ∑ a ∈ K, f a = q k := by
      rw [Finset.sum_eq_single_of_mem k hk]
      · simp [f, partner_fixes_common_label hρ₀ hk0 (hKD hk), hBasis k hk0 k hk0]
      · intro a ha hne
        simp only [f, partner_fixes_common_label hρ₀ (hKC0 ha) (hKD ha),
          hBasis a (hKC0 ha) k hk0, ite_eq_right hne.symm, mul_zero]
    have hSplit : (∑ a ∈ D \ K, f a) + ∑ a ∈ K, f a = coord v k :=
      (Finset.sum_sdiff hKD).trans hs.symm
    have hSumUpper : ∑ a ∈ D \ K, L a k ≤ ∑ a ∈ D \ K, f a :=
      Finset.sum_le_sum fun a ha => hUpper a ha k hk
    dsimp only [budget]
    linarith only [hSplit, hSumK, hSumUpper, hNeg k hk]
  intro C hC ρ hρ
  let p (k : V) (i : B) := lpt χ k i - (σ ρ (lpt χ k)) i
  have hp (k : V) (hk : k ∈ K) (i : B) : 0 ≤ p k i :=
    sub_nonneg.mpr (partner_coord_le_label hirr hcryst hC hD hρ (hKD hk) i)
  have hNonneg (i : B) (k : V) (hk : k ∈ K) : 0 ≤ budget k * p k i :=
    mul_nonneg (hBudget k hk).le (hp k hk i)
  have hDom (i : B) : (∑ k ∈ K, budget k * p k i) ≤ (σ (ρ * ρ₀⁻¹) v) i - v i := by
    let f (a : V) := q a * ((σ ρ (lpt χ a)) i - (σ ρ₀ (lpt χ a)) i)
    have hface (k : V) (hk : k ∈ K) : f k = -q k * p k i := by
      dsimp only [f, p]
      rw [partner_fixes_common_label hρ₀ (hKC0 hk) (hKD hk)]
      ring
    have hsum : (∑ k ∈ K, budget k * p k i) ≤ ∑ a ∈ D, f a :=
      sum_budget_lower_bound hKD L hface (fun a ha => hLoss C hC ρ hρ a ha i)
    have hBefore : v i = ∑ a ∈ D, q a * (σ ρ₀ (lpt χ a)) i := by
      simpa only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul] using
        congrArg (fun x : V => x i) hq
    have hstep (a : V) : σ (ρ * ρ₀⁻¹) (σ ρ₀ (lpt χ a)) = σ ρ (lpt χ a) := by
      rw [← F16.Glue.geometricRepresentation_mul_apply]
      simp [mul_assoc]
    have hAfter : (σ (ρ * ρ₀⁻¹) v) i = ∑ a ∈ D, q a * (σ ρ (lpt χ a)) i := by
      rw [hq, map_sum]
      simp only [map_smul, hstep, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [hBefore, hAfter]
    simpa only [f, mul_sub, Finset.sum_sub_distrib] using hsum
  refine ⟨fun i => sub_nonneg.mp ((Finset.sum_nonneg (hNonneg i)).trans (hDom i)), ?_⟩
  intro he k hk
  ext i
  have hle := hDom i
  rw [he, sub_self] at hle
  have hsum := le_antisymm hle (Finset.sum_nonneg (hNonneg i))
  have hprod := (Finset.sum_eq_zero_iff_of_nonneg (hNonneg i)).mp hsum k hk
  have hz := (mul_eq_zero.mp hprod).resolve_left (hBudget k hk).ne'
  simpa only [Finsupp.sub_apply, Finsupp.zero_apply, p] using hz

private theorem rank_lt_of_flip_chain {rk : Finset V → ℕ}
    (hFlip : ∀ X ∈ clusters χ, ∀ Y ∈ clusters χ, flipLT χ X Y → rk X < rk Y)
    {X Y : Finset V}
    (h : Relation.TransGen (fun X Y => X ∈ clusters χ ∧ Y ∈ clusters χ ∧ flipLT χ X Y) X Y) :
    rk X < rk Y := by
  induction h with
  | single h => exact hFlip _ h.1 _ h.2.1 h.2.2
  | tail _ h ih => exact ih.trans (hFlip _ h.1 _ h.2.1 h.2.2)

end HXP6LFH34AAux

theorem P6LFH34A.unitProof_P6LFH34A : P6LFH34A.UNIT_P6LFH34A := by
  classical
  unfold P6LFH34A.UNIT_P6LFH34A P6LF.UNIT_P6LF
  intro B W _ _ M _ _ cs hirr hcryst χ o _ hoUnit θ η hθ hη hgeneric rk hRank hFlip
    c hc C0 hC0 z0 hlast
  let _ : DecidableEq B := Classical.decEq B
  have hWalls : ∀ C ∈ P6V.clusters χ, ∀ r : B →₀ ℝ, P6V.IsWall χ C0 C r →
      (∀ a ∈ C0, a ∉ C → 0 < F16.CoxeterMatrix.geometricForm M r (P6V.lpt χ a)) →
      F16.CoxeterMatrix.geometricForm M r (F16.CoxeterSystem.geometricRepresentation cs z0⁻¹ θ) < 0 := by
    intro C hC r hw hs
    apply HXP6LFH34AAux.lastFacet_wall_pairing_neg hη c hc hC0 hC hlast hw
    apply hFlip C0 hC0 C hC
    let _ : DecidableEq B := Classical.decEq B
    refine ⟨r, hw, fun a ha => ?_⟩
    obtain ⟨ha₀, ha₁⟩ := Finset.mem_sdiff.mp ha
    exact hs a ha₀ ha₁
  let σ := F16.CoxeterSystem.geometricRepresentation cs
  let θ₀ := σ z0⁻¹ θ
  let K := P6DOM.Kset χ C0
  obtain ⟨coord, expandC0, recoverC0⟩ := HXP1L34Aux.cluster_coordinates (χ := χ) C0
    (HXP6S3Aux.card_of_mem_clusters hC0)
    (HXP1L34Aux.face_independent χ (HXP6LFH34AAux.cluster_iff_full_face.mp hC0).1)
  have hNeg (k : B →₀ ℝ) (hk : k ∈ K) : coord θ₀ k < 0 := by
    obtain ⟨hk0, C, hC, r, hw, hkn, hp⟩ := Finset.mem_filter.mp hk
    have hwall := hWalls C hC r hw (fun b hb hbn => by
      simpa only [HXP6LFH34AAux.wall_off_label_unique hw hb hbn hk0 hkn] using hp)
    have horth (b : B →₀ ℝ) (hb : b ∈ C0) (hbk : b ≠ k) :
        F16.CoxeterMatrix.geometricForm M r (P1OD3.yM χ false b) = 0 := by
      have hbc : b ∈ C := by
        by_contra hbn
        exact hbk (HXP6LFH34AAux.wall_off_label_unique hw hb hbn hk0 hkn)
      rw [← HXP6LFH34AAux.lpt_eq_fan_point, F16.Glue.geometricForm_comm]
      let _ : DecidableEq B := Classical.decEq B
      exact hw.2.2.2 b (Finset.mem_inter.mpr ⟨hb, hbc⟩)
    have hpair := HXP1L34Aux.pair_expansion_at_wall hk0 (P1OD3.yM χ false) r horth (coord θ₀)
    rw [← expandC0 θ₀, ← HXP6LFH34AAux.lpt_eq_fan_point] at hpair
    change F16.CoxeterMatrix.geometricForm M r θ₀ < 0 at hwall
    rw [hpair] at hwall
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg hn hp.le)) hwall
  have hKC0 : K ⊆ C0 := Finset.filter_subset _ _
  have expand (v : B →₀ ℝ) : v = ∑ b ∈ C0, coord v b • P6V.lpt χ b := by
    simpa only [HXP6LFH34AAux.lpt_eq_fan_point] using expandC0 v
  have hBasis (a : B →₀ ℝ) (ha : a ∈ C0) (k : B →₀ ℝ) (hk : k ∈ C0) :
      coord (P6V.lpt χ a) k = if k = a then 1 else 0 := by
    apply recoverC0 (fun b => if b = a then 1 else 0) _ ?_ k hk
    rw [Finset.sum_eq_single_of_mem a ha]
    · simp [HXP6LFH34AAux.lpt_eq_fan_point]
    · intro b _ hba
      simp [hba]
  obtain ⟨D, hD, hKD, hlink, ρ₀, hρ₀, q, hq, hSign⟩ :=
    HXP6LFH34AAux.sheet_coordinates hirr hcryst hC0 hθ z0⁻¹
  obtain ⟨L, hUpper, hLoss⟩ :=
    HXP6LFH34AAux.sheet_loss_bounds P6DOM.unitProof_P6DOM.1 hirr hcryst hC0 hD hρ₀ hKD hlink coord expand hBasis q hSign
  have hDom :=
    HXP6LFH34AAux.partner_dominance hirr hcryst hKC0 hKD hD hρ₀ coord hBasis hNeg hq hUpper hLoss
  let z₂ := z0 * ρ₀
  have hp₀ : P6V.Partner χ C0 D (z0⁻¹ * z₂) := by simpa [z₂] using hρ₀
  refine ⟨D, hD, z₂, HXP6LFH34AAux.linkCoeff_unit hirr o hC0 (hoUnit C0 hC0) hp₀, ?_⟩
  intro C hC z hne hnz
  let ρ := z⁻¹ * z₂
  have hp : P6V.Partner χ C D ρ := by
    by_contra hp
    exact hnz (by rw [HXP6LFH34AAux.linkCoeff_at_facet hirr o hC, ite_eq_right hp])
  obtain ⟨hCoords, hTie⟩ := hDom C hC ρ hp
  have hvec : σ (ρ * ρ₀⁻¹) θ₀ = σ z⁻¹ θ := by
    change F16.CoxeterSystem.geometricRepresentation cs (ρ * ρ₀⁻¹)
      (F16.CoxeterSystem.geometricRepresentation cs z0⁻¹ θ) = σ z⁻¹ θ
    rw [← F16.Glue.geometricRepresentation_mul_apply]
    simp [σ, ρ, z₂, mul_assoc]
  refine HXP6LFH34AAux.later_of_coord_le hη hgeneric hRank hC0 hC hne (fun i => ?_) ?_
  · change θ₀ i ≤ (σ z⁻¹ θ) i
    rw [← hvec]
    exact hCoords i
  · intro hz
    have hEqual : σ (ρ * ρ₀⁻¹) θ₀ = θ₀ := by rw [hvec, hz]
    have hZero (k : B →₀ ℝ) (hk : k ∈ K) (g : B →₀ ℝ) (hg : P6DOM.IsG χ C k g) :
        P6V.lpt χ k - g = 0 := by
      have he : g = σ ρ (P6V.lpt χ k) :=
        HXP6JUAux.eq_of_cluster_pairings hirr hC
          (fun b hb => (hg b hb).trans (hp b hb k (hKD hk)).symm)
      rw [he]
      exact hTie hEqual k hk
    rcases P6DOM.unitProof_P6DOM.2 B W M cs hirr hcryst χ C0 hC0 C hC hZero with he | hchain
    · exact (congrArg rk he).le
    · exact (HXP6LFH34AAux.rank_lt_of_flip_chain hFlip hchain).le
