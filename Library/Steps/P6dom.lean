/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P6c54c
public import Library.Steps.P6ju
public import Library.Steps.P6s3
public import Library.Steps.P6bnd
public import Library.Steps.P6c41
public import Library.Steps.P6c24
public import Library.Steps.Sup1
public import Library.Steps.P6gram
public import Library.StepsL3s.Ordf

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P6DOM

open F1 F16 Classical

attribute [local instance] F16.CPFVtx.linearOrder

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- `K(C₀)`: the labels `k` of `C₀` whose opposite wall has `C₀` on its positive side. -/
noncomputable def Kset (χ : Bicolouring cs) (C0 : Finset (B →₀ ℝ)) : Finset (B →₀ ℝ) :=
  C0.filter (fun k => ∃ C ∈ P6V.clusters χ, ∃ r : B →₀ ℝ,
    P6V.IsWall χ C0 C r ∧ k ∉ C ∧ 0 < F16.CoxeterMatrix.geometricForm M r (P6V.lpt χ k))

/-- `g` is the vector `g^C_a`: `(l_b, g) = β_a(l_b)` for every `b ∈ C`. -/
def IsG (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (a g : B →₀ ℝ) : Prop :=
  ∀ b ∈ C, F16.CoxeterMatrix.geometricForm M (P6V.lpt χ b) g = P6V.beta χ a b

/-- The labels (vertices) of the link of `K` in the cluster complex. -/
noncomputable def linkVerts (χ : Bicolouring cs) (K : Finset (B →₀ ℝ)) : Finset (B →₀ ℝ) :=
  (F16.aPos cs).filter (fun a => a ∉ K ∧ insert a K ∈ F16.gammaC χ)

/-- Premise (the shadow of (5.3) and (5.4)). -/
def DOM53 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → P6V.IsCryst M → ∀ (χ : Bicolouring cs), ∀ C0 ∈ P6V.clusters χ,
      ∀ a ∈ F16.aPos cs, a ∉ C0 → insert a (Kset χ C0) ∈ F16.gammaC χ →
        ∃ ν : (B →₀ ℝ) → ℝ,
          (∀ k ∈ Kset χ C0, 0 ≤ ν k) ∧
          (∀ g0 : B →₀ ℝ, IsG χ C0 a g0 → ∀ x : (B →₀ ℝ) → ℝ, g0 = ∑ b ∈ C0, x b • P6V.lpt χ b →
            ∀ k ∈ Kset χ C0, ν k ≤ x k) ∧
          (∀ C ∈ P6V.clusters χ, ∀ g g0 : B →₀ ℝ, IsG χ C a g → IsG χ C0 a g0 →
            ∀ h : (B →₀ ℝ) → (B →₀ ℝ), (∀ k ∈ Kset χ C0, IsG χ C k (h k)) →
              ∀ i : B, (P6V.lpt χ a - g) i ≤
                (P6V.lpt χ a - g0) i + ∑ k ∈ Kset χ C0, ν k * (P6V.lpt χ k - h k) i)

/-- Premise (the shadow of (5.1)). -/
def ORD51 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → P6V.IsCryst M → ∀ (χ : Bicolouring cs), ∀ C0 ∈ P6V.clusters χ, ∀ C ∈ P6V.clusters χ,
      (∀ k ∈ Kset χ C0, ∀ g : B →₀ ℝ, IsG χ C k g → P6V.lpt χ k - g = 0) →
      C = C0 ∨ Relation.TransGen
        (fun X Y => X ∈ P6V.clusters χ ∧ Y ∈ P6V.clusters χ ∧ P6LF.flipLT χ X Y) C C0

/-- **The shadows of (5.3), (5.4) and (5.1)**. -/
def UNIT_P6DOM : Prop :=
  DOM53 ∧ ORD51

end P6DOM

namespace HXP6DOMAux

open F16 P6V P6DOM

set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable

variable {B W : Type} [Fintype B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "V" => (B →₀ ℝ)
local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "L" => lpt χ

private theorem cluster_of_full_face {C : Finset V} (hC : C ∈ gammaC χ)
    (hcard : C.card = Fintype.card B) : C ∈ clusters χ := by
  apply HXP6S3Aux.mem_clusters_iff.mpr
  exact ⟨hC, fun E hE hCE => Finset.eq_of_subset_of_card_le hCE
    (hcard ▸ (F60.gamma_pure cs χ E hE).1)⟩

private theorem extend_face {S : Finset V} (hS : S ∈ gammaC χ) :
    ∃ D ∈ clusters χ, S ⊆ D := by
  obtain ⟨D, hD, hSD, hcard⟩ := (F60.gamma_pure cs χ S hS).2
  exact ⟨D, cluster_of_full_face hD hcard, hSD⟩

private theorem cluster_labels {C : Finset V} (hC : C ∈ clusters χ) :
    C ⊆ aPos cs :=
  ((F16.CpfApi.mem_gammaC_iff χ C).mp (HXP6S3Aux.mem_clusters_iff.mp hC).1).1

private theorem column_data (hirr : IsIrreducible M) {a : V} (ha : a ∈ aPos cs) :
    col χ a ≤ χ.order + 1 ∧ a ∈ lev χ (col χ a) := by
  obtain ⟨hp, hal⟩ := HXT41.levIdx_spec cs hirr χ ha
  rw [HXP6S3Aux.col_eq_at_level hirr hp hal]
  exact ⟨hp, hal⟩

private theorem terminal_iff (hirr : IsIrreducible M) {a : V} (ha : a ∈ aPos cs) :
    SUP1.Terminal χ a ↔ χ.order ≤ col χ a := by
  obtain ⟨hp, hal⟩ := column_data (χ := χ) hirr ha
  obtain ⟨htop, hlast⟩ := F44.top_levels cs χ (F72.Rot.levelsL1_of cs hirr χ)
  constructor
  · rintro (hw | hb)
    · have h : a ∈ lev χ χ.order := by rwa [htop]
      rw [HXP6S3Aux.col_eq_at_level hirr (Nat.le_succ _) h]
    · have h : a ∈ lev χ (χ.order + 1) := by rwa [hlast]
      rw [HXP6S3Aux.col_eq_at_level hirr le_rfl h]
      omega
  · intro h
    rcases (show col χ a = χ.order ∨ col χ a = χ.order + 1 by omega) with he | he
    · exact Or.inl (by rwa [he, htop] at hal)
    · exact Or.inr (by rwa [he, hlast] at hal)

private theorem exists_g (hirr : IsIrreducible M) {C : Finset V}
    (hC : C ∈ clusters χ) {a : V} (ha : a ∈ aPos cs) :
    ∃ g : V, IsG χ C a g := by
  obtain ⟨D, hD, haD⟩ := extend_face (F44.Vert.singleton_mem_gammaC cs χ ha)
  obtain ⟨w, hw⟩ := HXP6S3Aux.partner_exists hirr hC hD
  exact ⟨σ w (L a), fun b hb => hw b hb a (haD (Finset.mem_singleton_self a))⟩

private theorem g_unique (hirr : IsIrreducible M) {C : Finset V}
    (hC : C ∈ clusters χ) {a u v : V} (hu : IsG χ C a u) (hv : IsG χ C a v) : u = v :=
  HXP6JUAux.eq_of_cluster_pairings hirr hC fun b hb => (hu b hb).trans (hv b hb).symm

private theorem sub_pairing (hirr : IsIrreducible M) (hcr : IsCryst M)
    {C : Finset V} (hC : C ∈ clusters χ) {a g : V} (ha : a ∈ aPos cs)
    (hg : IsG χ C a g) {b : V} (hb : b ∈ C) :
    G (L a - g) (L b) =
      if SUP1.Terminal χ a then 0 else min 0 (G (σ (χ.prod false) a) (L b)) := by
  classical
  have h := SUP1.unitProof_SUP1 B W M cs hirr hcr χ a ha b (cluster_labels hC hb)
  rw [map_sub, LinearMap.sub_apply, Glue.geometricForm_comm g, hg b hb, h]
  by_cases ht : SUP1.Terminal χ a
  · simp [ht]
  · simp only [ite_eq_right ht]
    by_cases hp : 0 ≤ G (σ (χ.prod false) a) (L b)
    · rw [max_eq_left (neg_nonpos.mpr hp), min_eq_left hp]
      ring
    · have hn := le_of_not_ge hp
      rw [max_eq_right (neg_nonneg.mpr hn), min_eq_right hn]
      ring

private theorem g_le_label (hirr : IsIrreducible M) (hcr : IsCryst M)
    {C : Finset V} (hC : C ∈ clusters χ) {a g : V} (ha : a ∈ aPos cs)
    (hg : IsG χ C a g) (i : B) : g i ≤ L a i := by
  by_cases ht : SUP1.Terminal χ a
  · have he : L a - g = 0 := by
      apply HXP6S3Aux.eq_of_cluster_pairings hirr hC
      intro b hb
      rw [sub_pairing hirr hcr hC ha hg hb, ite_eq_left ht, map_zero, LinearMap.zero_apply]
    rw [sub_eq_zero.mp he]
  · have h := P6BND.unitProof_P6BND B W M cs hirr hcr χ C hC a ha
      (fun hw => ht (Or.inl hw)) (fun hb => ht (Or.inr hb)) g hg i
    exact sub_nonneg.mp h.1

private theorem zero_pairing_for_compat (hirr : IsIrreducible M)
    {a b : V} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (hcol : col χ a ≤ col χ b)
    (h : Compat χ a b) : G (σ (χ.prod false) a) (L b) = 0 := by
  obtain ⟨hq, hbl⟩ := column_data hirr hb
  obtain ⟨_, hal⟩ := column_data hirr ha
  rw [lpt, Glue.geometricForm_geometricRepresentation, Glue.geometricForm_comm a]
  exact (F48.EdgeAux.compat_iff_form cs χ (F72.Rot.levelsL1_of cs hirr χ)
    (F49.compat_c1 cs χ) hcol hq hal hbl).mp h

private theorem g_eq_label_of_mem (hirr : IsIrreducible M) (hcr : IsCryst M)
    {C : Finset V} (hC : C ∈ clusters χ) {a g : V} (ha : a ∈ C) (hg : IsG χ C a g) :
    g = L a := by
  have hapos := cluster_labels hC ha
  symm
  apply sub_eq_zero.mp
  apply HXP6S3Aux.eq_of_cluster_pairings hirr hC
  intro b hb
  rw [sub_pairing hirr hcr hC hapos hg hb, map_zero, LinearMap.zero_apply]
  by_cases ht : SUP1.Terminal χ a
  · simp [ht]
  rw [ite_eq_right ht, min_eq_left_iff]
  obtain ⟨hq, hbl⟩ := column_data hirr (cluster_labels hC hb)
  obtain ⟨_, hal⟩ := column_data hirr hapos
  by_cases hnear : col χ b ≤ col χ a + 1
  · rw [lpt, Glue.geometricForm_geometricRepresentation, Glue.geometricForm_comm a]
    exact (HXSUP1Aux.pairing_sign hirr hal hbl (Nat.lt_of_not_ge ((terminal_iff hirr hapos).not.mp ht)) hq).1 hnear
  · exact (zero_pairing_for_compat hirr hapos (cluster_labels hC hb) (by omega)
      (((F16.CpfApi.mem_gammaC_iff χ C).mp (HXP6S3Aux.mem_clusters_iff.mp hC).1).2
        a ha b hb (by intro he; subst b; omega))).ge

private theorem wall_at_label {C : Finset V} (hC : C ∈ clusters χ) {a : V} (ha : a ∈ C) :
    ∃ D ∈ clusters χ, ∃ r : V, IsWall χ C D r ∧ C \ D = {a} := by
  classical
  have hface := (HXP6S3Aux.mem_clusters_iff.mp hC).1
  have hcard := HXP6S3Aux.card_of_mem_clusters hC
  let S := C.erase a
  have hS : S ∈ gammaC χ :=
    (F16.CpfApi.gammaC_isComplex cs χ).2 C hface S (Finset.erase_subset a C)
  have hScard : S.card + 1 = Fintype.card B := by
    dsimp [S]
    have he := Finset.card_erase_of_mem ha
    have hp := Finset.card_pos.mpr (show C.Nonempty from ⟨a, ha⟩)
    omega
  let U := (gammaC χ).filter (fun E => S ⊆ E ∧ E.card = Fintype.card B)
  have hU : U.card = 2 := by
    dsimp only [U]
    convert F60.gamma_ridge2 cs χ S hS hScard using 2
  have hCU : C ∈ U := Finset.mem_filter.mpr ⟨hface, Finset.erase_subset a C, hcard⟩
  have hE : (U.erase C).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hCU, hU]
    decide
  obtain ⟨D, hD⟩ := hE
  obtain ⟨hDC, hDU⟩ := Finset.mem_erase.mp hD
  obtain ⟨hDF, hSD, hDc⟩ := Finset.mem_filter.mp hDU
  have haD : a ∉ D := by
    intro haD
    apply hDC
    symm
    apply Finset.eq_of_subset_of_card_le _ (hDc.trans hcard.symm).le
    rw [← Finset.insert_erase ha]
    exact Finset.insert_subset haD hSD
  have hcap : C ∩ D = S := by
    ext b
    rw [Finset.mem_inter, Finset.mem_erase]
    exact ⟨fun ⟨hbC, hbD⟩ => ⟨fun he => haD (he ▸ hbD), hbC⟩,
      fun ⟨hne, hbC⟩ => ⟨hbC, hSD (Finset.mem_erase.mpr ⟨hne, hbC⟩)⟩⟩
  have hoff : C \ D = {a} := by
    ext b
    rw [Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨hbC, hbD⟩
      exact by_contra fun hne => hbD (hSD (Finset.mem_erase.mpr ⟨hne, hbC⟩))
    · rintro rfl
      exact ⟨ha, haD⟩
  obtain ⟨t, ht, hfix⟩ := (F60.cluster_stab cs χ C hface hcard).2 a ha
  let u := χ.prod false
  obtain ⟨r, ⟨hr, hrt⟩, _⟩ :=
    (F16.Glue.rootReflection_bijective cs).2 (u * t * u⁻¹) (ht.conj u)
  refine ⟨D, cluster_of_full_face hDF hDc, r, ⟨hDC.symm, ?_, hr, ?_⟩, hoff⟩
  · calc
      (C ∩ D).card + 1 = S.card + 1 := congrArg (fun E : Finset V => E.card + 1) hcap
      _ = C.card := hScard.trans hcard.symm
  · intro b hb
    have hbe : b ∈ C.erase a := by
      change b ∈ S
      rw [← hcap]
      exact hb
    have hx := (hfix t).2 (Or.inr rfl) b hbe
    have hfb : σ (u * t * u⁻¹) (L b) = L b := by
      change σ (u * t * u⁻¹) (σ u (xv χ b)) = _
      simp only [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_inv_apply_apply, hx]
      rfl
    obtain ⟨w, i, hir, he⟩ := hrt
    rw [he, Glue.geometricRepresentation_conj_apply, hir, sub_eq_self] at hfb
    have hre := Glue.root_ne_zero cs hr.1
    exact (Glue.geometricForm_comm _ _).trans
      ((mul_eq_zero.mp ((smul_eq_zero.mp hfb).resolve_right hre)).resolve_left (by norm_num))

private theorem root_exchange {r : V} {w : W} (h : IsRootReflection cs r w) (v : V) :
    σ w v = v - (2 * G r v) • r := by
  obtain ⟨z, i, hi, rfl⟩ := h
  rw [Glue.geometricRepresentation_conj_apply, hi]

private theorem wall_root_ne {r : V} (hr : r ∈ positiveRoots cs) :
    ∃ i : B, 0 < r i := by
  by_contra! h
  exact Glue.root_ne_zero cs hr.1 (Finsupp.ext fun i => le_antisymm (h i) (hr.2 i))

private theorem sum_pairing (x : V) (S : Finset V) (c : V → ℝ) :
    G x (∑ b ∈ S, c b • L b) = ∑ b ∈ S, c b * G x (L b) := by
  simp only [map_sum, map_smul, smul_eq_mul]

private theorem cluster_expansion (hirr : IsIrreducible M) {C : Finset V}
    (hC : C ∈ clusters χ) (v : V) :
    ∃ c : V → ℝ, v = ∑ b ∈ C, c b • L b := by
  have hm : v ∈ Submodule.span ℝ (Set.range (fun b : C => L b)) := by
    rw [HXP6JUAux.span_lpt_of_cluster hirr hC]
    exact Submodule.mem_top
  have hm' : v ∈ Submodule.span ℝ (L '' (C : Set V)) := by
    rwa [Set.image_eq_range]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).mp hm'
  exact ⟨c, hc.symm⟩

private theorem single_wall_pair (hirr : IsIrreducible M) {C D : Finset V}
    (hC : C ∈ clusters χ) {p r : V} (hr : IsWall χ C D r) (hp : C \ D = {p}) :
    G r (L p) ≠ 0 := by
  intro hz
  apply Glue.root_ne_zero cs hr.2.2.1.1
  apply HXP6S3Aux.eq_of_cluster_pairings hirr hC
  intro b hb
  rw [map_zero, LinearMap.zero_apply]
  by_cases hbD : b ∈ D
  · exact (Glue.geometricForm_comm _ _).trans (hr.2.2.2 b (Finset.mem_inter.mpr ⟨hb, hbD⟩))
  · have he : b = p := Finset.mem_singleton.mp (hp ▸ Finset.mem_sdiff.mpr ⟨hb, hbD⟩)
    rwa [he]

private theorem coeff_wall_pair {C D : Finset V} {p r : V}
    (hr : IsWall χ C D r) (hp : C \ D = {p}) (c : V → ℝ) (v : V)
    (hv : v = ∑ b ∈ C, c b • L b) : G r v = c p * G r (L p) := by
  have hpC : p ∈ C := (Finset.mem_sdiff.mp (hp.symm ▸ Finset.mem_singleton_self p)).1
  rw [hv, sum_pairing, Finset.sum_eq_single_of_mem p hpC]
  intro b hb hbp
  have hbD : b ∈ D := by
    by_contra hn
    exact hbp (Finset.mem_singleton.mp (hp ▸ Finset.mem_sdiff.mpr ⟨hb, hn⟩))
  rw [Glue.geometricForm_comm r, hr.2.2.2 b (Finset.mem_inter.mpr ⟨hb, hbD⟩), mul_zero]

private theorem partner_eq_one_of_fixed_K (hirr : IsIrreducible M) (hcr : IsCryst M)
    {C D : Finset V} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) {w : W}
    (hw : Partner χ C D w)
    (hfix : ∀ k ∈ Kset χ D, ∀ g : V, IsG χ C k g → L k - g = 0) :
    w = 1 := by
  -- A dominant vector has strictly negative cluster coordinates outside K.
  obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights cs
  let θ : V := ∑ i, ω i
  have hθ (v : V) : G v θ = ∑ i, v i := by
    simp only [θ, map_sum, F44.Orth.form_weight hω]
  obtain ⟨c, hc⟩ := cluster_expansion hirr hD θ
  have hneg {b : V} (hb : b ∈ D) (hbK : b ∉ Kset χ D) : c b < 0 := by
    obtain ⟨E, hE, r, hr, hoff⟩ := wall_at_label hD hb
    have hbE := (Finset.mem_sdiff.mp (hoff.symm ▸ Finset.mem_singleton_self b)).2
    have hnr : G r (L b) < 0 := by
      apply lt_of_le_of_ne _ (single_wall_pair hirr hD hr hoff)
      exact le_of_not_gt fun h => hbK (Finset.mem_filter.mpr ⟨hb, E, hE, r, hr, hbE, h⟩)
    obtain ⟨i, hi⟩ := wall_root_ne hr.2.2.1
    have hpos : 0 < G r θ := by
      rw [hθ]
      exact Finset.sum_pos' (fun j _ => hr.2.2.1.2 j) ⟨i, Finset.mem_univ _, hi⟩
    rw [coeff_wall_pair hr hoff c θ hc] at hpos
    exact neg_of_mul_pos_left hpos hnr.le
  have hfixed {b : V} (hb : b ∈ D) (hbK : b ∈ Kset χ D) : σ w (L b) = L b :=
    (sub_eq_zero.mp (hfix b hbK _ (fun a ha => hw a ha b hb))).symm
  have hd (i : B) : (σ w θ - θ) i =
      ∑ b ∈ D, c b * (σ w (L b) i - L b i) := by
    have he := congrArg (σ w) hc
    simp only [map_sum, map_smul] at he
    rw [Finsupp.sub_apply, he, hc, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply,
      ← Finset.sum_sub_distrib]
    simp only [Finsupp.smul_apply, smul_eq_mul, mul_sub]
  have hterm {b : V} (hb : b ∈ D) (i : B) : 0 ≤ c b * (σ w (L b) i - L b i) := by
    by_cases hbK : b ∈ Kset χ D
    · rw [hfixed hb hbK, sub_self, mul_zero]
    · exact mul_nonneg_of_nonpos_of_nonpos (hneg hb hbK).le
        (sub_nonpos.mpr (g_le_label hirr hcr hC (cluster_labels hD hb) (fun a ha => hw a ha b hb) i))
  have hd0 : σ w θ - θ = 0 := by
    by_contra hn
    have hnonneg (i : B) : 0 ≤ (σ w θ - θ) i := by
      rw [hd]
      exact Finset.sum_nonneg fun b hb => hterm hb i
    have hn' : ∃ i, 0 < (σ w θ - θ) i := by
      by_contra! h
      exact hn (Finsupp.ext fun i => le_antisymm (h i) (hnonneg i))
    have hp : 0 < G (σ w θ - θ) θ := by
      rw [hθ]
      obtain ⟨i, hi⟩ := hn'
      exact Finset.sum_pos' (fun j _ => hnonneg j) ⟨i, Finset.mem_univ _, hi⟩
    have hsq := Glue.geometricForm_pos cs _ hn
    have hnorm := Glue.geometricForm_geometricRepresentation cs w θ θ
    rw [map_sub, LinearMap.sub_apply] at hp
    simp only [map_sub, LinearMap.sub_apply, Glue.geometricForm_comm θ (σ w θ)] at hsq
    linarith
  apply HXP6JUAux.eq_of_action_on_cluster hirr hD
  intro b hb
  rw [Glue.geometricRepresentation_one_apply]
  by_cases hbK : b ∈ Kset χ D
  · exact hfixed hb hbK
  · ext i
    have hs := hd i
    rw [hd0, Finsupp.zero_apply] at hs
    have ht := Finset.single_le_sum (f := fun v => c v * (σ w (L v) i - L v i))
      (fun v hv => hterm hv i) hb
    rw [← hs] at ht
    exact sub_eq_zero.mp ((mul_eq_zero.mp (le_antisymm ht (hterm hb i))).resolve_left (hneg hb hbK).ne)

private theorem terminal_weight {b : V} (hb : SUP1.Terminal χ b) :
    ∃ i : B, ∀ v : V, G v (L b) = -(v i / 2) := by
  obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights cs
  suffices hl : ∃ i : B, L b = -( (1 / 2 : ℝ) • ω i) by
    obtain ⟨i, hi⟩ := hl
    refine ⟨i, fun v => ?_⟩
    rw [hi, map_neg, map_smul, smul_eq_mul, F44.Orth.form_weight hω]
    ring
  rcases hb with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · have hp : HXT84.posRoot cs χ 0 i = -simpleRoot i := by
      change σ (χ.prod false) (simpleRoot i) = _
      rw [F72.Prim.prod_eq_prodOn_univ]
      exact F72.Prim.prodOn_apply_simpleRoot_self cs χ Finset.univ false (Finset.mem_univ i) hi
    have hx := HXT84.xv_posRoot cs χ ω hω 0 (t := i) (by simpa using hi)
    rw [hp, F44.Orth.xv_neg] at hx
    refine ⟨i, ?_⟩
    rw [lpt, neg_eq_iff_eq_neg.mp hx, map_neg, map_smul, ← Glue.geometricRepresentation_mul_apply]
    change -((1 / 2 : ℝ) • σ (χ.prod false * χ.prod false) (ω i)) = _
    rw [F44.Bridge.prod_mul_self, Glue.geometricRepresentation_one_apply]
  · have hg : HXT84.gLev χ 1 = 1 := F44.Bridge.prod_mul_self cs χ false
    have hp : HXT84.posRoot cs χ 1 i = simpleRoot i := by
      change σ (HXT84.gLev χ 1) (simpleRoot i) = _
      rw [hg, Glue.geometricRepresentation_one_apply]
    have hx := HXT84.xv_posRoot cs χ ω hω 1 (t := i) (by simpa using hi)
    rw [hp, hg, Glue.geometricRepresentation_one_apply] at hx
    refine ⟨i, ?_⟩
    rw [lpt, F44.Orth.xv_neg, hx, map_neg, map_smul, F44.Orth.prod_weight_ne cs χ hω (by simp [hi])]

private theorem compat_of_near (hirr : IsIrreducible M)
    {a b : V} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (hne : a ≠ b)
    (hle : col χ a ≤ col χ b) (hclose : col χ b ≤ col χ a + 1) : Compat χ a b := by
  obtain ⟨hp, hal⟩ := column_data (χ := χ) hirr ha
  obtain ⟨hq, hbl⟩ := column_data (χ := χ) hirr hb
  apply (F48.EdgeAux.compat_iff_form cs χ (F72.Rot.levelsL1_of cs hirr χ)
    (F49.compat_c1 cs χ) hle hq hal hbl).mpr
  by_cases hs : col χ a = col χ b
  · obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights cs
    obtain ⟨i, _, hia⟩ := (HXT84.lev_iff_posRoot cs hirr χ hp a).mp hal
    obtain ⟨j, hj, hjb⟩ := (HXT84.lev_iff_posRoot cs hirr χ hq b).mp hbl
    have hij : i ≠ j := by
      rintro rfl
      exact hne (hia.trans ((congrArg (fun p => HXT84.posRoot cs χ p i) hs).trans hjb.symm))
    rw [hia, hjb, HXT84.form_xv_posRoot_root cs χ ω hω hle i hj, hs]
    have he (n : ℕ) : HXT84.rhoProd cs χ n n = 1 := by
      simp [HXT84.rhoProd, HXT84.blockWord, cs.wordProd_nil]
    rw [he, Glue.geometricRepresentation_one_apply, hω j i]
    simp [hij]
  · by_cases ht : SUP1.Terminal χ a
    · have hacol := (terminal_iff hirr ha).mp ht
      have hap : col χ a = χ.order := by omega
      have hbp : col χ b = χ.order + 1 := by omega
      obtain ⟨htop, hlast⟩ := F44.top_levels cs χ (F72.Rot.levelsL1_of cs hirr χ)
      rw [hap, htop] at hal
      rw [hbp, hlast] at hbl
      obtain ⟨i, hi, rfl⟩ := hal
      obtain ⟨j, hj, rfl⟩ := hbl
      have hij : i ≠ j := fun he => by simp [← he, hi] at hj
      have hpw : σ (χ.prod false) (simpleRoot i) = -simpleRoot i := by
        rw [F72.Prim.prod_eq_prodOn_univ]
        exact F72.Prim.prodOn_apply_simpleRoot_self cs χ Finset.univ false (Finset.mem_univ i) hi
      obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights cs
      have hg : HXT84.gLev χ 1 = 1 := F44.Bridge.prod_mul_self cs χ false
      have hpj : HXT84.posRoot cs χ 1 j = simpleRoot j := by
        change σ (HXT84.gLev χ 1) (simpleRoot j) = _
        rw [hg, Glue.geometricRepresentation_one_apply]
      have hx := HXT84.xv_posRoot cs χ ω hω 1 (t := j) (by simpa using hj)
      rw [hpj, hg, Glue.geometricRepresentation_one_apply] at hx
      have hl : L (-simpleRoot j) = -((1 / 2 : ℝ) • ω j) := by
        rw [lpt, F44.Orth.xv_neg, hx, map_neg, map_smul, F44.Orth.prod_weight_ne cs χ hω (by simp [hj])]
      calc
        G (xv χ (-simpleRoot j)) (simpleRoot i) =
            G (L (-simpleRoot j)) (σ (χ.prod false) (simpleRoot i)) :=
          (Glue.geometricForm_geometricRepresentation cs _ _ _).symm
        _ = 0 := by
          rw [hl, hpw]
          simp only [map_neg, LinearMap.neg_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
          rw [Glue.geometricForm_comm (ω j), hω j i, ite_eq_right hij, mul_zero, neg_zero, neg_zero]
    · have ht' := Nat.lt_of_not_ge (fun h => ht ((terminal_iff hirr ha).mpr h))
      obtain ⟨hn, hp⟩ := HXSUP1Aux.pairing_sign hirr hal hbl ht' hq
      exact le_antisymm (hp (by omega)) (hn hclose)

private theorem compat_of_equal_beta (hirr : IsIrreducible M)
    (hcr : IsCryst M) {a b : V} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (hne : a ≠ b)
    (hle : col χ a ≤ col χ b) (he : beta χ a b = G (L a) (L b)) : Compat χ a b := by
  by_cases hclose : col χ b ≤ col χ a + 1
  · exact compat_of_near hirr ha hb hne hle hclose
  obtain ⟨_, hal⟩ := column_data (χ := χ) hirr ha
  obtain ⟨hq, hbl⟩ := column_data (χ := χ) hirr hb
  have hlt : col χ a < χ.order := by omega
  have ht : ¬ SUP1.Terminal χ a := fun h => (not_le_of_gt hlt) ((terminal_iff hirr ha).mp h)
  have hc := SUP1.unitProof_SUP1 B W M cs hirr hcr χ a ha b hb
  rw [he, ite_eq_right ht] at hc
  have hh : G (xv χ b) a = G (σ (χ.prod false) a) (L b) := by
    rw [lpt, Glue.geometricForm_geometricRepresentation, Glue.geometricForm_comm a]
  have hn := (HXSUP1Aux.pairing_sign hirr hal hbl hlt hq).2 (by omega)
  apply (F48.EdgeAux.compat_iff_form cs χ (F72.Rot.levelsL1_of cs hirr χ)
    (F49.compat_c1 cs χ) hle hq hal hbl).mpr
  rw [← hh, max_eq_right (neg_nonneg.mpr hn)] at hc
  linarith

private theorem gram_lower_of_order (hirr : IsIrreducible M) (hcr : IsCryst M)
    {C : Finset V} (hC : C ∈ clusters χ) {a b g h : V} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs)
    (hne : a ≠ b) (hle : col χ a ≤ col χ b) (hg : IsG χ C a g) (hh : IsG χ C b h) :
    G (L a) (L b) ≤ G g h := by
  by_cases ht : SUP1.Terminal χ b
  · have he : L b - h = 0 := by
      apply HXP6S3Aux.eq_of_cluster_pairings hirr hC
      intro d hd
      rw [sub_pairing hirr hcr hC hb hh hd, ite_eq_left ht, map_zero, LinearMap.zero_apply]
    obtain ⟨i, hi⟩ := terminal_weight ht
    rw [← sub_eq_zero.mp he, hi, hi]
    have hle' := g_le_label hirr hcr hC ha hg i
    linarith
  by_cases hnear : col χ b ≤ col χ a + 1
  · have hac := compat_of_near hirr ha hb hne hle hnear
    have hface : ({a, b} : Finset V) ∈ gammaC χ := by
      apply (F16.CpfApi.mem_gammaC_iff χ _).mpr
      constructor
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ha
        · exact hb
      · intro x hx y hy hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact (hxy (hx.trans hy.symm)).elim
        · simpa [hx, hy] using hac
        · simpa [hx, hy] using ((F49.compat_c1 cs χ).1 a ha b hb).mp hac
        · exact (hxy (hx.trans hy.symm)).elim
    obtain ⟨D, hD, hsub⟩ := extend_face hface
    obtain ⟨w, hw⟩ := HXP6S3Aux.partner_exists hirr hC hD
    rw [g_unique hirr hC hg (fun d hd => hw d hd a (hsub (by simp))),
      g_unique hirr hC hh (fun d hd => hw d hd b (hsub (by simp))),
      Glue.geometricForm_geometricRepresentation]
  · have hlt : col χ b < χ.order := Nat.lt_of_not_ge
      (fun hb' => ht ((terminal_iff hirr hb).mpr hb'))
    exact (P6GRAM.unitProof_P6GRAM B W M cs hirr hcr χ C hC a ha b hb (by omega) (by omega) g h hg hh).1

private theorem gram_lower (hirr : IsIrreducible M) (hcr : IsCryst M)
    {C : Finset V} (hC : C ∈ clusters χ) {a b g h : V} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs)
    (hne : a ≠ b) (hg : IsG χ C a g) (hh : IsG χ C b h) :
    G (L a) (L b) ≤ G g h := by
  rcases le_total (col χ a) (col χ b) with hle | hle
  · exact gram_lower_of_order hirr hcr hC ha hb hne hle hg hh
  · rw [Glue.geometricForm_comm (L a), Glue.geometricForm_comm g]
    exact gram_lower_of_order hirr hcr hC hb ha hne.symm hle hh hg

private theorem support_at_clusters (hirr : IsIrreducible M) (χ : Bicolouring cs) :
    ∃ (p : Finset V → V) (s : V → ℝ), ∀ C ∈ clusters χ, ∀ b ∈ aPos cs,
      (b ∈ C → G (p C) (lpt χ b) = s b) ∧ (b ∉ C → G (p C) (lpt χ b) < s b) := by
  let Q : F18.CoxFactor :=
    @F18.CoxFactor.mk B inferInstance inferInstance M W inferInstance inferInstance cs χ hirr
  obtain ⟨p, s, hs⟩ := HXORDFAux.support_points Q
  let point (C : Finset V) : V := if h : C ∈ gammaC χ then p ⟨C, h⟩ else 0
  refine ⟨point, s, fun C hC b hb => ?_⟩
  have hf := (HXP6S3Aux.mem_clusters_iff.mp hC).1
  have h := hs ⟨C, hf⟩ b hb
  change (b ∈ C → G (p ⟨C, hf⟩) (lpt χ b) = s b) ∧
    (b ∉ C → G (p ⟨C, hf⟩) (lpt χ b) < s b) at h
  simpa only [point, dite_eq_left hf] using h

private theorem exchange_labels {C D : Finset V} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ)
    {a r : V} (hr : IsWall χ C D r) (ha : C \ D = {a}) :
    ∃ b : V, D \ C = {b} ∧ ¬ Compat χ a b := by
  have h₁ := Finset.card_sdiff_add_card_inter D C
  have h₂ := HXP6S3Aux.card_of_mem_clusters hC
  have h₃ := HXP6S3Aux.card_of_mem_clusters hD
  rw [Finset.inter_comm D C] at h₁
  have hcap : (C ∩ D).card + 1 = C.card := hr.2.1
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (show (D \ C).card = 1 by omega)
  have ha' := Finset.mem_sdiff.mp (ha.symm ▸ Finset.mem_singleton_self a)
  have hb' := Finset.mem_sdiff.mp (hb.symm ▸ Finset.mem_singleton_self b)
  have hne : a ≠ b := fun he => ha'.2 (he ▸ hb'.1)
  refine ⟨b, hb, fun hc => ?_⟩
  have hface : insert b C ∈ gammaC χ := by
    apply (F16.CpfApi.mem_gammaC_iff χ _).mpr
    constructor
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact cluster_labels hD hb'.1
      · exact cluster_labels hC ht
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with hxb | hx <;> rcases Finset.mem_insert.mp hy with hyb | hy
      · exact (hxy (hxb.trans hyb.symm)).elim
      · subst x
        by_cases hyD : y ∈ D
        · exact ((F16.CpfApi.mem_gammaC_iff χ D).mp (HXP6S3Aux.mem_clusters_iff.mp hD).1).2 _ hb'.1 _ hyD hxy
        · have he : y = a := Finset.mem_singleton.mp (ha ▸ Finset.mem_sdiff.mpr ⟨hy, hyD⟩)
          subst y
          exact ((F49.compat_c1 cs χ).1 a (cluster_labels hC ha'.1) b (cluster_labels hD hb'.1)).mp hc
      · subst y
        by_cases hxD : x ∈ D
        · exact ((F16.CpfApi.mem_gammaC_iff χ D).mp (HXP6S3Aux.mem_clusters_iff.mp hD).1).2 _ hxD _ hb'.1 hxy
        · have he : x = a := Finset.mem_singleton.mp (ha ▸ Finset.mem_sdiff.mpr ⟨hx, hxD⟩)
          rwa [he]
      · exact ((F16.CpfApi.mem_gammaC_iff χ C).mp (HXP6S3Aux.mem_clusters_iff.mp hC).1).2 _ hx _ hy hxy
  exact hb'.2 (((HXP6S3Aux.mem_clusters_iff.mp hC).2 _ hface (Finset.subset_insert b C)) ▸ Finset.mem_insert_self b C)

private theorem wall_symm {C D : Finset V} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ)
    {r : V} (hr : IsWall χ C D r) : IsWall χ D C r := by
  refine ⟨hr.1.symm, ?_, hr.2.2.1, fun b hb => hr.2.2.2 b ?_⟩
  · simpa only [Finset.inter_comm C D, HXP6S3Aux.card_of_mem_clusters hC,
      HXP6S3Aux.card_of_mem_clusters hD] using hr.2.1
  · obtain ⟨hbD, hbC⟩ := Finset.mem_inter.mp hb
    exact Finset.mem_inter.mpr ⟨hbC, hbD⟩

private theorem supports_diff (hirr : IsIrreducible M) {p : Finset V → V} {s : V → ℝ}
    (hs : ∀ C ∈ clusters χ, ∀ b ∈ aPos cs,
      (b ∈ C → G (p C) (L b) = s b) ∧ (b ∉ C → G (p C) (L b) < s b))
    {C D : Finset V} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ)
    {a r : V} (hw : IsWall χ C D r) (ha : C \ D = {a}) :
    ∃ t : ℝ, p C - p D = t • r ∧ 0 < t * G r (L a) := by
  obtain ⟨haC, haD⟩ := Finset.mem_sdiff.mp (ha.symm ▸ Finset.mem_singleton_self a)
  have haP := cluster_labels hC haC
  have hp : 0 < G (p C - p D) (L a) := by
    rw [map_sub, LinearMap.sub_apply, (hs C hC a haP).1 haC]
    exact sub_pos.mpr ((hs D hD a haP).2 haD)
  have hn := single_wall_pair hirr hC hw ha
  let t := G (p C - p D) (L a) / G r (L a)
  have ht : t * G r (L a) = G (p C - p D) (L a) := div_mul_cancel₀ _ hn
  refine ⟨t, HXP6S3Aux.eq_of_cluster_pairings hirr hC ?_, ht ▸ hp⟩
  intro b hb
  by_cases hbD : b ∈ D
  · have hbP := cluster_labels hC hb
    rw [map_sub, LinearMap.sub_apply, (hs C hC b hbP).1 hb, (hs D hD b hbP).1 hbD,
      map_smul, LinearMap.smul_apply, Glue.geometricForm_comm r, hw.2.2.2 b
        (Finset.mem_inter.mpr ⟨hb, hbD⟩), smul_zero, sub_self]
  · have he := Finset.mem_singleton.mp (ha ▸ Finset.mem_sdiff.mpr ⟨hb, hbD⟩)
    rw [he, map_smul, LinearMap.smul_apply, smul_eq_mul, ht]

private theorem across_for_face (hirr : IsIrreducible M) {C D E : Finset V}
    (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) (hE : E ∈ clusters χ)
    {r : V} (hw : IsWall χ C D r) :
    ∃ u v : W, Partner χ C E u ∧ Partner χ D E v ∧
      (v = u ∨ ∀ b : V, σ v b = σ u b - (2 * G r (σ u b)) • r) := by
  obtain ⟨u, hu⟩ := HXP6S3Aux.partner_exists hirr hC hE
  obtain ⟨v, hv⟩ := HXP6S3Aux.partner_exists hirr hD hE
  refine ⟨u, v, hu, hv, (HXP6S3Aux.partners_across_wall hirr hC hE hw hu hv).imp_right ?_⟩
  intro h b
  have he : σ (v * u⁻¹) (σ u b) = σ v b := by
    rw [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_inv_apply_apply]
  rw [← he, root_exchange h]

private theorem stays_on_wrong_side (hirr : IsIrreducible M) (hcr : IsCryst M)
    {C D E : Finset V} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) (hE : E ∈ clusters χ)
    {r : V} (hw : IsWall χ C D r) (hu : Partner χ C E 1) {b : V} (hb : b ∈ E)
    (hneg : G r (L b) < 0) : Partner χ D E 1 := by
  obtain ⟨v, hv⟩ := HXP6S3Aux.partner_exists hirr hD hE
  rcases HXP6S3Aux.partners_across_wall hirr hC hE hw hu hv with he | hr
  · exact he ▸ hv
  · have hr' : IsRootReflection cs r v := by simpa using hr
    obtain ⟨i, hi⟩ := wall_root_ne hw.2.2.1
    have hle := g_le_label hirr hcr hD (cluster_labels hE hb) (fun a ha => hv a ha b hb) i
    rw [root_exchange hr', Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at hle
    nlinarith [mul_neg_of_neg_of_pos hneg hi]

private theorem identity_partner_self (hirr : IsIrreducible M) (hcr : IsCryst M)
    {C : Finset V} (hC : C ∈ clusters χ) : Partner χ C C 1 := by
  obtain ⟨w, hw⟩ := HXP6S3Aux.partner_exists hirr hC hC
  intro b hb a ha
  have he := g_eq_label_of_mem hirr hcr hC ha (fun d hd => hw d hd a ha)
  rw [Glue.geometricRepresentation_one_apply, ← he]
  exact hw b hb a ha

private theorem crossing_changes_outgoing (hirr : IsIrreducible M) (hcr : IsCryst M)
    {C D : Finset V} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ)
    {a r : V} (hr : IsWall χ C D r) (ha : C \ D = {a})
    (hbN : ∀ b ∈ D \ C, G r (L b) < 0) :
    IsG χ D a (L a - (2 * G r (L a)) • r) := by
  obtain ⟨b, hb, hnc⟩ := exchange_labels hC hD hr ha
  have ha' := Finset.mem_sdiff.mp (ha.symm ▸ Finset.mem_singleton_self a)
  have hb' := Finset.mem_sdiff.mp (hb.symm ▸ Finset.mem_singleton_self b)
  have hne : a ≠ b := fun he => ha'.2 (he ▸ hb'.1)
  have hstay := stays_on_wrong_side hirr hcr hD hC hD (wall_symm hC hD hr)
    (identity_partner_self hirr hcr hD) hb'.1 (hbN b (hb.symm ▸ Finset.mem_singleton_self b))
  obtain ⟨w, hw⟩ := HXP6S3Aux.partner_exists hirr hD hC
  rcases HXP6S3Aux.partners_across_wall hirr hC hC hr (identity_partner_self hirr hcr hC) hw with h | h
  · exfalso
    apply hnc
    rcases le_total (col χ a) (col χ b) with hc | hc
    · apply compat_of_equal_beta hirr hcr (cluster_labels hC ha'.1) (cluster_labels hD hb'.1) hne hc
      have hh := hw b hb'.1 a ha'.1
      rw [h, Glue.geometricRepresentation_one_apply, Glue.geometricForm_comm] at hh
      exact hh.symm
    · apply ((F49.compat_c1 cs χ).1 b (cluster_labels hD hb'.1) a (cluster_labels hC ha'.1)).mp
      apply compat_of_equal_beta hirr hcr (cluster_labels hD hb'.1) (cluster_labels hC ha'.1) hne.symm hc
      have hh := hstay a ha'.1 b hb'.1
      rw [Glue.geometricRepresentation_one_apply, Glue.geometricForm_comm] at hh
      exact hh.symm
  · have h' : IsRootReflection cs r w := by simpa using h
    intro d hd
    rw [← root_exchange h']
    exact hw d hd a ha'.1

private theorem negative_wall_on_fixed (hirr : IsIrreducible M) (hcr : IsCryst M)
    {p : Finset V → V} {s : V → ℝ}
    (hs : ∀ C ∈ clusters χ, ∀ b ∈ aPos cs,
      (b ∈ C → G (p C) (L b) = s b) ∧ (b ∉ C → G (p C) (L b) < s b))
    {C D E : Finset V} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) (hE : E ∈ clusters χ)
    {a r : V} (hr : IsWall χ C D r) (ha : C \ D = {a}) (hn : G r (L a) < 0)
    (hfix : Partner χ C E 1) :
    ∀ b ∈ E, G r (L b) ≤ 0 := by
  obtain ⟨b, hb, _⟩ := exchange_labels hC hD hr ha
  obtain ⟨hbD, hbC⟩ := Finset.mem_sdiff.mp (hb.symm ▸ Finset.mem_singleton_self b)
  obtain ⟨t, ht, hta⟩ := supports_diff hirr hs hC hD hr ha
  have htN : t < 0 := neg_of_mul_pos_left hta hn.le
  have htb : t * G r (L b) < 0 := by
    have hp : G (p C - p D) (L b) < 0 := by
      rw [map_sub, LinearMap.sub_apply, (hs D hD b (cluster_labels hD hbD)).1 hbD]
      exact sub_neg.mpr ((hs C hC b (cluster_labels hD hbD)).2 hbC)
    simpa only [ht, map_smul, LinearMap.smul_apply, smul_eq_mul] using hp
  have hbP : 0 < G r (L b) := pos_of_mul_neg_right htb htN.le
  have hg := crossing_changes_outgoing hirr hcr hD hC (wall_symm hC hD hr) hb
    (fun d hd => (Finset.mem_singleton.mp (ha ▸ hd)).symm ▸ hn)
  intro d hd
  have hdG : IsG χ C d (L d) := fun x hx => by
    simpa only [Glue.geometricRepresentation_one_apply] using hfix x hx d hd
  have hdb : d ≠ b := by
    rintro rfl
    have he := g_unique hirr hC hdG hg
    obtain ⟨i, hi⟩ := wall_root_ne hr.2.2.1
    have hei := congrArg (fun v : V => v i) he
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at hei
    nlinarith [mul_pos hbP hi]
  have hgL := gram_lower hirr hcr hC (cluster_labels hE hd) (cluster_labels hD hbD) hdb hdG hg
  rw [map_sub, map_smul, smul_eq_mul, Glue.geometricForm_comm (L d) r] at hgL
  exact nonpos_of_mul_nonpos_right
    (show (2 * G r (L b)) * G r (L d) ≤ 0 by linarith only [hgL]) (by positivity)

private theorem upward_to_fixed (hirr : IsIrreducible M) (hcr : IsCryst M)
    {p : Finset V → V} {s : V → ℝ}
    (hs : ∀ C ∈ clusters χ, ∀ b ∈ aPos cs,
      (b ∈ C → G (p C) (L b) = s b) ∧ (b ∉ C → G (p C) (L b) < s b))
    {C E : Finset V} (hC : C ∈ clusters χ) (hE : E ∈ clusters χ)
    (hne : C ≠ E) (hfix : Partner χ C E 1) :
    ∃ D ∈ clusters χ, P6LF.flipLT χ C D ∧ Partner χ D E 1 ∧
      ∑ i, p D i < ∑ i, p C i := by
  have hnot : ¬ E ⊆ C := fun h => hne (Finset.eq_of_subset_of_card_le h
    (by rw [HXP6S3Aux.card_of_mem_clusters hC, HXP6S3Aux.card_of_mem_clusters hE])).symm
  obtain ⟨b, hbE, hbC⟩ := Finset.not_subset.mp hnot
  obtain ⟨c, hc⟩ := cluster_expansion hirr hC (L b)
  have hnegs : ∃ a ∈ C, c a < 0 := by
    by_contra! hn
    have hl : G (p E - p C) (L b) ≤ 0 := by
      rw [hc, sum_pairing]
      apply Finset.sum_nonpos
      intro d hd
      apply mul_nonpos_of_nonneg_of_nonpos (hn d hd)
      rw [map_sub, LinearMap.sub_apply, (hs C hC d (cluster_labels hC hd)).1 hd]
      by_cases hdE : d ∈ E
      · rw [(hs E hE d (cluster_labels hC hd)).1 hdE, sub_self]
      · exact (sub_neg.mpr ((hs E hE d (cluster_labels hC hd)).2 hdE)).le
    rw [map_sub, LinearMap.sub_apply, (hs E hE b (cluster_labels hE hbE)).1 hbE] at hl
    exact (not_lt_of_ge (sub_nonpos.mp hl) ((hs C hC b (cluster_labels hE hbE)).2 hbC))
  obtain ⟨a, ha, hca⟩ := hnegs
  obtain ⟨D, hD, r, hr, hoff⟩ := wall_at_label hC ha
  have hpair := coeff_wall_pair hr hoff c (L b) hc
  have haP : 0 < G r (L a) := by
    rcases lt_or_gt_of_ne (single_wall_pair hirr hC hr hoff) with hn | hp
    · have h := negative_wall_on_fixed hirr hcr hs hC hD hE hr hoff hn hfix b hbE
      rw [hpair] at h
      exact (not_lt_of_ge h (mul_pos_of_neg_of_neg hca hn)).elim
    · exact hp
  have hbN : G r (L b) < 0 := hpair ▸ mul_neg_of_neg_of_pos hca haP
  obtain ⟨t, ht, hta⟩ := supports_diff hirr hs hC hD hr hoff
  have htP := pos_of_mul_pos_left hta haP.le
  refine ⟨D, hD, ⟨r, hr, fun d hd => (Finset.mem_singleton.mp (hoff ▸ hd)).symm ▸ haP⟩,
    stays_on_wrong_side hirr hcr hC hD hE hr hfix hbE hbN, ?_⟩
  have hs' : ∑ i, (p C - p D) i = ∑ i, t * r i := by
    rw [ht]
    simp only [Finsupp.smul_apply, smul_eq_mul]
  simp only [Finsupp.sub_apply, Finset.sum_sub_distrib] at hs'
  have hpos : 0 < ∑ i, t * r i := by
    obtain ⟨i, hi⟩ := wall_root_ne hr.2.2.1
    exact Finset.sum_pos' (fun i _ => mul_nonneg htP.le (hr.2.2.1.2 i))
      ⟨i, Finset.mem_univ _, mul_pos htP hi⟩
  linarith

theorem order : ORD51 := by
  classical
  intro B W _ _ M _ _ cs hirr hcr χ E hE C hC hK
  obtain ⟨w, hw⟩ := HXP6S3Aux.partner_exists hirr hC hE
  have he := partner_eq_one_of_fixed_K hirr hcr hC hE hw hK
  rw [he] at hw
  let R := fun X Y : Finset (B →₀ ℝ) => X ∈ clusters χ ∧ Y ∈ clusters χ ∧ P6LF.flipLT χ X Y
  obtain ⟨p, s, hs⟩ := support_at_clusters hirr χ
  let U := (clusters χ).filter (fun D => Relation.ReflTransGen R C D ∧ Partner χ D E 1)
  have hCU : C ∈ U := Finset.mem_filter.mpr ⟨hC, Relation.ReflTransGen.refl, hw⟩
  obtain ⟨X, hX, hmin⟩ := Finset.exists_min_image U (fun X => ∑ i, p X i) ⟨C, hCU⟩
  obtain ⟨hXC, hpath, hfix⟩ := Finset.mem_filter.mp hX
  have hXE : X = E := by
    by_contra hne
    obtain ⟨D, hD, hflip, hDfix, hlt⟩ := upward_to_fixed hirr hcr hs hXC hE hne hfix
    have hDU : D ∈ U := Finset.mem_filter.mpr ⟨hD, hpath.tail ⟨hXC, hD, hflip⟩, hDfix⟩
    exact (not_lt_of_ge (hmin D hDU)) hlt
  subst X
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hpath with heq | htrans
  · exact Or.inl heq.symm
  · exact Or.inr htrans

private theorem support_pairing (hirr : IsIrreducible M) (hcr : IsCryst M)
    {C : Finset V} (hC : C ∈ clusters χ) {a b g : V} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs)
    (hg : IsG χ C a g) : G g (L b) ≤ beta χ a b := by
  by_cases ht : SUP1.Terminal χ a
  · have he : L a - g = 0 := by
      apply HXP6S3Aux.eq_of_cluster_pairings hirr hC
      intro d hd
      rw [sub_pairing hirr hcr hC ha hg hd, ite_eq_left ht, map_zero, LinearMap.zero_apply]
    rw [← sub_eq_zero.mp he, SUP1.unitProof_SUP1 B W M cs hirr hcr χ a ha b hb, ite_eq_left ht, add_zero]
  let Q : F18.CoxFactor :=
    @F18.CoxFactor.mk B inferInstance inferInstance M W inferInstance inferInstance cs χ hirr
  let r := σ (χ.prod false) a
  have hr : r ∈ roots cs := Glue.geometricRepresentation_mem_roots cs _
    (F44.Vert.mem_roots_of_mem_aPos cs ha)
  have hcl : HXRF.IsCluster Q C := (HXP6S3Aux.mem_clusters_iff.mp hC)
  have hcharts : HXRF.U09pAux.ClusterInterpolation Q := by
    intro E hE f
    have hEc : E ∈ clusters χ := HXP6S3Aux.mem_clusters_iff.mpr hE
    have hbase := HXP6JUAux.lpt_linearIndependent_of_face hirr hE.1
    let bas : Module.Basis E ℝ V :=
      Module.Basis.mk hbase (HXP6JUAux.span_lpt_of_cluster hirr hEc).ge
    refine ⟨bas.constr ℝ (fun d => f d), fun d hd => ?_⟩
    change bas.constr ℝ (fun d : E => f d) (L d) = f d
    rw [← show bas ⟨d, hd⟩ = L d from Module.Basis.mk_apply _ _ _, Module.Basis.constr_basis]
  obtain ⟨l, hl, hle⟩ := HXRF.U09pAux.supporting_forms Q (HXRF.unitProof_ConvAll Q)
    (R := {r}) (fun d hd => (Finset.mem_singleton.mp hd).symm ▸ hr) hcharts
    (HXRF.U09pAux.directedGalleries Q) C hcl
  have hform (d : V) : HXRF.U09pAux.rayCost Q {r} d = |G r (L d)| := by
    simp only [HXRF.U09pAux.rayCost, Finset.sum_singleton]
    exact congrArg abs (Glue.geometricForm_comm _ _)
  have habs (v : ℝ) : 2 * max 0 (-v) + v = |v| := by
    rcases le_total 0 v with hp | hn
    · rw [max_eq_left (neg_nonpos.mpr hp), abs_of_nonneg hp]
      ring
    · rw [max_eq_right (neg_nonneg.mpr hn), abs_of_nonpos hn]
      ring
  let m := (2 : ℝ) • (G g - G (L a)) + G r
  have hm : m = l := by
    apply LinearMap.ext_on_range (HXP6JUAux.span_lpt_of_cluster hirr hC)
    intro d
    have he := hg d.val d.property
    rw [SUP1.unitProof_SUP1 B W M cs hirr hcr χ a ha d.val (cluster_labels hC d.property),
      ite_eq_right ht] at he
    have hh := hl d.val d.property
    change l (L d.val) = _ at hh
    rw [hform] at hh
    simp only [m, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [Glue.geometricForm_comm g, he, hh]
    change 2 * (G (L a) (L d.val) + max 0 (-G r (L d.val)) - G (L a) (L d.val)) +
      G r (L d.val) = |G r (L d.val)|
    linarith [habs (G r (L d.val))]
  have he := hle b hb
  change l (L b) ≤ _ at he
  rw [hform, ← hm] at he
  simp only [m, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at he
  rw [SUP1.unitProof_SUP1 B W M cs hirr hcr χ a ha b hb, ite_eq_right ht]
  linarith [habs (G r (L b))]

private theorem K_wall (χ : Bicolouring cs) {C : Finset V} {k : V} (hk : k ∈ Kset χ C) :
    ∃ D ∈ clusters χ, ∃ r : V, IsWall χ C D r ∧ C \ D = {k} ∧ 0 < G r (lpt χ k) := by
  obtain ⟨hkC, D, hD, r, hr, hkD, hpos⟩ := Finset.mem_filter.mp hk
  have hcard := Finset.card_sdiff_add_card_inter C D
  have hcard' := hr.2.1
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (show (C \ D).card = 1 by omega)
  have he : k = a := Finset.mem_singleton.mp (ha ▸ Finset.mem_sdiff.mpr ⟨hkC, hkD⟩)
  exact ⟨D, hD, r, hr, he ▸ ha, hpos⟩

theorem dominance_coefficients (hirr : IsIrreducible M) (hcr : IsCryst M)
    {C0 : Finset V} (hC0 : C0 ∈ clusters χ) {a g0 : V} (ha : a ∈ aPos cs)
    (hac : insert a (Kset χ C0) ∈ gammaC χ) (hg0 : IsG χ C0 a g0)
    (x : V → ℝ) (hx : g0 = ∑ b ∈ C0, x b • L b) :
    ∀ k ∈ Kset χ C0, 0 ≤ x k := by
  obtain ⟨E, hE, hs⟩ := extend_face hac
  have haE : a ∈ E := hs (Finset.mem_insert_self a _)
  obtain ⟨p, s, hp⟩ := support_at_clusters hirr χ
  intro k hk
  have hkE : k ∈ E := hs (Finset.mem_insert_of_mem hk)
  obtain ⟨D, hD, r, hr, hoff, hpos⟩ := K_wall χ hk
  have hneg : ∀ b ∈ D \ C0, G r (L b) < 0 := by
    intro b hb
    obtain ⟨t, ht, hta⟩ := supports_diff hirr hp hC0 hD hr hoff
    have htP := pos_of_mul_pos_left hta hpos.le
    obtain ⟨hbD, hbC0⟩ := Finset.mem_sdiff.mp hb
    have hlt : G (p C0 - p D) (L b) < 0 := by
      rw [map_sub, LinearMap.sub_apply, (hp D hD b (cluster_labels hD hbD)).1 hbD]
      exact sub_neg.mpr ((hp C0 hC0 b (cluster_labels hD hbD)).2 hbC0)
    rw [ht, map_smul, LinearMap.smul_apply, smul_eq_mul] at hlt
    exact neg_of_mul_neg_right hlt htP.le
  have hmove := crossing_changes_outgoing hirr hcr hC0 hD hr hoff hneg
  obtain ⟨u, v, hu, hv, he⟩ := across_for_face hirr hC0 hD hE hr
  have hkC0 := (Finset.mem_filter.mp hk).1
  have huK := g_eq_label_of_mem hirr hcr hC0 hkC0 (fun b hb => hu b hb k hkE)
  have hne : L k - (2 * G r (L k)) • r ≠ L k := by
    intro h
    rw [sub_eq_self] at h
    exact (smul_ne_zero (ne_of_gt (mul_pos (by norm_num) hpos)) (Glue.root_ne_zero cs hr.2.2.1.1)) h
  have href := he.resolve_left (fun h =>
    hne ((g_unique hirr hD hmove (fun b hb => hv b hb k hkE)).trans
      ((congrArg (fun w => σ w (L k)) h).trans huK)))
  have haU := g_unique hirr hC0 hg0 (fun b hb => hu b hb a haE)
  have hb := support_pairing hirr hcr hD ha (cluster_labels hC0 hkC0) (fun b hb => hv b hb a haE)
  rw [← hg0 k hkC0, href, ← haU] at hb
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Glue.geometricForm_comm (L k) g0] at hb
  have hgr : 0 ≤ G r g0 := by
    exact nonneg_of_mul_nonneg_right
      (nonneg_of_mul_nonneg_left
        (show (2 : ℝ) * G r g0 * G r (L k) ≥ 0 by linarith only [hb]) hpos)
      (by norm_num)
  rw [coeff_wall_pair hr hoff x g0 hx] at hgr
  exact nonneg_of_mul_nonneg_left hgr hpos

private theorem mono_g_flip (hirr : IsIrreducible M) (hcr : IsCryst M)
    {C D : Finset V} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ)
    (hflip : P6LF.flipLT χ C D) {a g g' : V} (ha : a ∈ aPos cs)
    (hg : IsG χ C a g) (hg' : IsG χ D a g') (i : B) : g' i ≤ g i := by
  obtain ⟨r, hr, hpos⟩ := hflip
  have hcard := Finset.card_sdiff_add_card_inter C D
  have hcard' := hr.2.1
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (show (C \ D).card = 1 by omega)
  have hmem : b ∈ C \ D := hb.symm ▸ Finset.mem_singleton_self b
  have hbC := (Finset.mem_sdiff.mp hmem).1
  obtain ⟨E, hE, hEa⟩ := extend_face (F44.Vert.singleton_mem_gammaC cs χ ha)
  have haE := hEa (Finset.mem_singleton_self a)
  obtain ⟨u, w, hu, hw, h⟩ := across_for_face hirr hC hD hE hr
  have h1 := g_unique hirr hC hg (fun d hd => hu d hd a haE)
  have h2 := g_unique hirr hD hg' (fun d hd => hw d hd a haE)
  rcases h with hw | hw
  · rw [h1, h2, hw]
  · have hmove : g' = g - (2 * G r g) • r := by
      rw [h1, h2, hw]
    have hle := support_pairing hirr hcr hD ha (cluster_labels hC hbC) hg'
    rw [hmove, ← hg b hbC] at hle
    simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Glue.geometricForm_comm (L b) g] at hle
    have hnonneg := nonneg_of_mul_nonneg_left
      (show 0 ≤ (2 * G r g) * G r (L b) by linarith only [hle]) (hpos b hmem)
    rw [hmove, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    exact sub_le_self _ (mul_nonneg hnonneg (hr.2.2.1.2 i))

private theorem mono_g_order (hirr : IsIrreducible M) (hcr : IsCryst M)
    {C D : Finset V} (hC : C ∈ clusters χ)
    (h : Relation.ReflTransGen
      (fun X Y => X ∈ clusters χ ∧ Y ∈ clusters χ ∧ P6LF.flipLT χ X Y) C D)
    {a : V} (ha : a ∈ aPos cs) {g : V} (hg : IsG χ C a g) :
    ∀ {g' : V}, IsG χ D a g' → ∀ i : B, g' i ≤ g i := by
  induction h with
  | refl =>
      intro g' hg' i
      rw [g_unique hirr hC hg' hg]
  | tail _ hs ih =>
      intro g' hg' i
      obtain ⟨u, hu⟩ := exists_g hirr hs.1 ha
      exact (mono_g_flip hirr hcr hs.1 hs.2.1 hs.2.2 ha hu hg' i).trans (ih hu i)

theorem dominance_across_flip (hirr : IsIrreducible M) (hcr : IsCryst M)
    {C0 C : Finset V} (hC0 : C0 ∈ clusters χ) (hC : C ∈ clusters χ)
    (hflip : P6LF.flipLT χ C0 C) {a g0 g : V}
    (hac : insert a (Kset χ C0) ∈ gammaC χ) (hg0 : IsG χ C0 a g0) (hg : IsG χ C a g)
    (x : V → ℝ) (hx : g0 = ∑ b ∈ C0, x b • L b) (h : V → V)
    (hh : ∀ b ∈ Kset χ C0, IsG χ C b (h b)) (i : B) :
    g0 i - g i = ∑ b ∈ Kset χ C0, x b * (L b i - h b i) := by
  obtain ⟨r, hr, hpos⟩ := hflip
  have hcard := Finset.card_sdiff_add_card_inter C0 C
  have hcard' := hr.2.1
  obtain ⟨k, hoff⟩ := Finset.card_eq_one.mp (show (C0 \ C).card = 1 by omega)
  have hkoff : k ∈ C0 \ C := hoff.symm ▸ Finset.mem_singleton_self k
  obtain ⟨hk0, hkC⟩ := Finset.mem_sdiff.mp hkoff
  have hkK : k ∈ Kset χ C0 := Finset.mem_filter.mpr ⟨hk0, C, hC, r, hr, hkC, hpos k hkoff⟩
  obtain ⟨D, hD, hsub⟩ := extend_face hac
  have haD := hsub (Finset.mem_insert_self a _)
  obtain ⟨u, v, hu, hv, hw⟩ := across_for_face hirr hC0 hC hD hr
  have h0 := g_unique hirr hC0 hg0 (fun d hd => hu d hd a haD)
  have h1 := g_unique hirr hC hg (fun d hd => hv d hd a haD)
  have hterm : ∑ b ∈ Kset χ C0, x b * (L b i - h b i) = x k * (L k i - h k i) := by
    apply Finset.sum_eq_single_of_mem k hkK
    intro b hb hbk
    have hb0 := (Finset.mem_filter.mp hb).1
    have hbC : b ∈ C := by
      by_contra hn
      exact hbk (Finset.mem_singleton.mp (hoff ▸ Finset.mem_sdiff.mpr ⟨hb0, hn⟩))
    rw [g_eq_label_of_mem hirr hcr hC hbC (hh b hb), sub_self, mul_zero]
  rw [hterm]
  have hkD := hsub (Finset.mem_insert_of_mem hkK)
  have hkU := g_eq_label_of_mem hirr hcr hC0 hk0 (fun d hd => hu d hd k hkD)
  have hkV := g_unique hirr hC (hh k hkK) (fun d hd => hv d hd k hkD)
  rcases hw with he | he
  · rw [h0, h1, he, hkV, he, hkU, sub_self, sub_self, mul_zero]
  · have hga : g = g0 - (2 * G r g0) • r := by rw [h1, he, ← h0]
    have hgk : h k = L k - (2 * G r (L k)) • r := by rw [hkV, he, hkU]
    have hcoef := coeff_wall_pair hr hoff x g0 hx
    rw [hga, hgk, Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul, hcoef]
    ring

private theorem coordinate_le_of_inversion_pairings (p : V) (w : W)
    (h : ∀ r ∈ positiveRoots cs, (∀ j : B, σ w r j ≤ 0) → G r p ≤ 0) (i : B) :
    p i ≤ σ w p i := by
  obtain ⟨word, hred, rfl⟩ := cs.exists_isReduced w
  induction word with
  | nil =>
      rw [cs.wordProd_nil, Glue.geometricRepresentation_one_apply]
  | cons s word ih =>
      let u := cs.wordProd word
      have htail : cs.IsReduced word := by
        simpa only [List.drop_succ_cons, List.drop_zero] using hred.drop 1
      have hlen : cs.length (cs.simple s * u) = word.length + 1 := by
        simpa only [u, cs.wordProd_cons, List.length_cons] using hred.eq
      have hinv : u⁻¹ * cs.simple s = (cs.simple s * u)⁻¹ := by simp
      have hlt : cs.length u⁻¹ < cs.length (u⁻¹ * cs.simple s) := by
        rw [hinv, cs.length_inv, cs.length_inv, hlen]
        change cs.length (cs.wordProd word) < word.length + 1
        rw [htail.eq]
        omega
      let β := σ u⁻¹ (simpleRoot s)
      have hβ : β ∈ positiveRoots cs :=
        ⟨Glue.geometricRepresentation_mem_roots cs _ (Glue.simpleRoot_mem_roots cs _),
          Glue.nonneg_of_length_lt cs _ _ hlt⟩
      have hβinv : σ (cs.wordProd (s :: word)) β = -simpleRoot s := by
        rw [cs.wordProd_cons]
        change σ (cs.simple s * u) (σ u⁻¹ (simpleRoot s)) = _
        rw [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_apply_inv_apply,
          Glue.geometricRepresentation_simple_simpleRoot]
      have hβp : G β p ≤ 0 := by
        apply h β hβ
        rw [hβinv]
        intro j
        exact neg_nonpos.mpr (F8.Inv.isNonneg_simpleRoot s j)
      have hincl {r : V} (hr : r ∈ positiveRoots cs) (hn : ∀ j, σ u r j ≤ 0) :
          ∀ j, σ (cs.wordProd (s :: word)) r j ≤ 0 := by
        have hnr : -(σ u r) ∈ positiveRoots cs :=
          ⟨(Glue.neg_mem_roots_iff cs _).mpr (Glue.geometricRepresentation_mem_roots cs u hr.1),
            fun j => neg_nonneg.mpr (hn j)⟩
        have hne : -(σ u r) ≠ simpleRoot s := by
          intro he
          have hb : β = -r := by
            change σ u⁻¹ (simpleRoot s) = _
            rw [← he, map_neg, Glue.geometricRepresentation_inv_apply_apply]
          obtain ⟨j, hj⟩ := wall_root_ne hr
          have hk := hβ.2 j
          rw [hb, Finsupp.neg_apply] at hk
          linarith only [hj, hk]
        have hp := (F73.RootApi.simple_apply_mem_positiveRoots cs hnr s hne).2
        intro j
        rw [cs.wordProd_cons, Glue.geometricRepresentation_mul_apply]
        have hj := hp j
        rw [map_neg, Finsupp.neg_apply] at hj
        exact neg_nonneg.mp hj
      have hlu : p i ≤ σ u p i := by
        apply ih
        all_goals first | exact htail | exact fun r hr hn => h r hr (hincl hr hn)
      apply hlu.trans
      rw [cs.wordProd_cons, Glue.geometricRepresentation_mul_apply,
        Glue.geometricRepresentation_simple_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      have hpair : G (simpleRoot s) (σ u p) = G β p := by
        have he := Glue.geometricForm_geometricRepresentation cs u β p
        have hx : σ u β = simpleRoot s := Glue.geometricRepresentation_apply_inv_apply cs u _
        rw [hx] at he
        exact he
      rw [hpair]
      have hle := mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 2) hβp)
        (F8.Inv.isNonneg_simpleRoot s i)
      exact (sub_zero (σ u p i)).symm.le.trans (sub_le_sub_left hle _)

private theorem support_strict_flip (hirr : IsIrreducible M)
    {p : Finset V → V} {s : V → ℝ}
    (hs : ∀ C ∈ clusters χ, ∀ b ∈ aPos cs,
      (b ∈ C → G (p C) (L b) = s b) ∧ (b ∉ C → G (p C) (L b) < s b))
    {C D : Finset V} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ)
    (hf : P6LF.flipLT χ C D) : ∑ i, p D i < ∑ i, p C i := by
  obtain ⟨r, hr, hpos⟩ := hf
  have hc := Finset.card_sdiff_add_card_inter C D
  have hn := hr.2.1
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (show (C \ D).card = 1 by omega)
  obtain ⟨t, ht, htp⟩ := supports_diff hirr hs hC hD hr hb
  have ht0 := pos_of_mul_pos_left htp (hpos b (hb.symm ▸ Finset.mem_singleton_self b)).le
  have hp : 0 < ∑ i, (p C - p D) i := by
    rw [ht]
    obtain ⟨j, hj⟩ := wall_root_ne hr.2.2.1
    simp only [Finsupp.smul_apply, smul_eq_mul]
    exact Finset.sum_pos' (fun i _ => mul_nonneg ht0.le (hr.2.2.1.2 i))
      ⟨j, Finset.mem_univ _, mul_pos ht0 hj⟩
  simp only [Finsupp.sub_apply, Finset.sum_sub_distrib] at hp
  exact sub_pos.mp hp

/-- Minimize one coordinate of the images of a vector, breaking ties toward
earlier clusters. Every incoming wall must act by a reflection there. -/
theorem earliest_minimum (hirr : IsIrreducible M)
    {D : Finset V} (hD : D ∈ clusters χ) (y : V) (i : B) :
    ∃ X ∈ clusters χ, ∃ v : W, Partner χ X D v ∧
      (∀ C ∈ clusters χ, ∀ w : W, Partner χ C D w → σ v y i ≤ σ w y i) ∧
      (∀ E ∈ clusters χ, P6LF.flipLT χ E X →
        ∀ w : W, Partner χ E D w → σ v y i < σ w y i) := by
  classical
  obtain ⟨p, s, hs⟩ := support_at_clusters hirr χ
  have hex : ∀ C : Finset V, ∃ w : W, C ∈ clusters χ → Partner χ C D w := by
    intro C
    by_cases hc : C ∈ clusters χ
    · obtain ⟨w, hw⟩ := HXP6S3Aux.partner_exists hirr hc hD
      exact ⟨w, fun _ => hw⟩
    · exact ⟨1, fun h => (hc h).elim⟩
  choose f hf using hex
  let cost := fun C => σ (f C) y i
  obtain ⟨Y, hY, hmin⟩ := Finset.exists_min_image (clusters χ) cost ⟨D, hD⟩
  let U := (clusters χ).filter (fun C => cost C = cost Y)
  have hm : Y ∈ U := Finset.mem_filter.mpr ⟨hY, rfl⟩
  obtain ⟨X, hXU, hmax⟩ := Finset.exists_max_image U (fun C => ∑ j, p C j) ⟨Y, hm⟩
  obtain ⟨hX, he⟩ := Finset.mem_filter.mp hXU
  refine ⟨X, hX, f X, hf X hX, ?_, ?_⟩
  · intro C hC w hw
    rw [HXP6JUAux.partner_unique hirr hC hD hw (hf C hC)]
    exact he.le.trans (hmin C hC)
  · intro E hE hflip w hw
    rw [HXP6JUAux.partner_unique hirr hE hD hw (hf E hE)]
    apply lt_of_le_of_ne (he.le.trans (hmin E hE))
    intro heq
    have hEU : E ∈ U := Finset.mem_filter.mpr ⟨hE, heq.symm.trans he⟩
    exact (not_lt_of_ge (hmax E hEU)) (support_strict_flip hirr hs hE hX hflip)

theorem incoming_strict (hirr : IsIrreducible M) (hcr : IsCryst M)
    {X D : Finset V} (hX : X ∈ clusters χ) (hD : D ∈ clusters χ)
    {v : W} (hv : Partner χ X D v) {y : V} {i : B}
    (hstrict : ∀ E ∈ clusters χ, P6LF.flipLT χ E X →
      ∀ w : W, Partner χ E D w → σ v y i < σ w y i)
    {E : Finset V} (hE : E ∈ clusters χ) {r : V} (hr : IsWall χ E X r)
    (hpos : ∀ b ∈ E \ X, 0 < G r (L b)) :
    0 < r i ∧ G r (σ v y) < 0 ∧ ∀ b ∈ D, G r (σ v (L b)) ≤ 0 := by
  obtain ⟨w, hw⟩ := HXP6S3Aux.partner_exists hirr hE hD
  have hlt := hstrict E hE ⟨r, hr, hpos⟩ w hw
  have hne : w ≠ v := by rintro rfl; exact lt_irrefl _ hlt
  have hrw := (HXP6S3Aux.partners_across_wall hirr hX hD
    (wall_symm hE hX hr) hv hw).resolve_left hne
  have href (z : V) : σ w z = σ v z - (2 * G r (σ v z)) • r := by
    have h := root_exchange hrw (σ v z)
    rwa [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_inv_apply_apply] at h
  rw [href, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at hlt
  have hi : 0 < r i := lt_of_le_of_ne (hr.2.2.1.2 i) (by intro e; rw [← e, mul_zero, sub_zero] at hlt; exact lt_irrefl _ hlt)
  have hneg : 2 * G r (σ v y) < 0 := neg_of_mul_neg_left (by linarith only [hlt] :
    2 * G r (σ v y) * r i < 0) hi.le
  refine ⟨hi, by linarith only [hneg], ?_⟩
  intro b hb
  have hc := Finset.card_sdiff_add_card_inter E X
  have hn := hr.2.1
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp (show (E \ X).card = 1 by omega)
  have hm : d ∈ E \ X := hd.symm ▸ Finset.mem_singleton_self d
  have hdE := (Finset.mem_sdiff.mp hm).1
  have ht := support_pairing hirr hcr hX (cluster_labels hD hb)
    (cluster_labels hE hdE) (fun z hz => hv z hz b hb)
  rw [← hw d hdE b hb, href, map_sub, map_smul, smul_eq_mul,
    Glue.geometricForm_comm (L d) r, Glue.geometricForm_comm (L d)] at ht
  have hnp : 2 * G r (σ v (L b)) ≤ 0 :=
    nonpos_of_mul_nonpos_left (by linarith only [ht] :
      2 * G r (σ v (L b)) * G r (L d) ≤ 0) (hpos d hm)
  linarith only [hnp]

private theorem incoming_at_nonK (hirr : IsIrreducible M)
    {X : Finset V} (hX : X ∈ clusters χ) {b : V} (hb : b ∈ X) (hbK : b ∉ Kset χ X) :
    ∃ E ∈ clusters χ, ∃ r : V, IsWall χ E X r ∧ X \ E = {b} ∧
      G r (L b) < 0 ∧ ∀ c ∈ E \ X, 0 < G r (L c) := by
  obtain ⟨E, hE, r, hr, hoff⟩ := wall_at_label hX hb
  have hbE := (Finset.mem_sdiff.mp (hoff.symm ▸ Finset.mem_singleton_self b)).2
  have hn : G r (L b) < 0 := by
    apply lt_of_le_of_ne _ (single_wall_pair hirr hX hr hoff)
    exact le_of_not_gt fun h => hbK (Finset.mem_filter.mpr ⟨hb, E, hE, r, hr, hbE, h⟩)
  obtain ⟨p, s, hp⟩ := support_at_clusters hirr χ
  obtain ⟨t, ht, htp⟩ := supports_diff hirr hp hX hE hr hoff
  refine ⟨E, hE, r, wall_symm hX hE hr, hoff, hn, ?_⟩
  intro c hc
  obtain ⟨hcE, hcX⟩ := Finset.mem_sdiff.mp hc
  have hP := cluster_labels hE hcE
  have hlt : G (p X - p E) (L c) < 0 := by
    rw [map_sub, LinearMap.sub_apply, (hp E hE c hP).1 hcE]
    exact sub_neg.mpr ((hp X hX c hP).2 hcX)
  rw [ht, map_smul, LinearMap.smul_apply, smul_eq_mul] at hlt
  exact pos_of_mul_neg_right hlt (neg_of_mul_pos_left htp hn.le).le

/-- A positive coordinate drop from a supported value is detected on a
negative wall. The wall also meets the selected coordinate. -/
theorem drop_witness (hirr : IsIrreducible M) (hcr : IsCryst M)
    {C X : Finset V} (hC : C ∈ clusters χ) (hX : X ∈ clusters χ)
    {a g g' : V} (ha : a ∈ aPos cs) (hg : IsG χ C a g) (hg' : IsG χ X a g')
    {i : B} (hlt : g' i < g i) :
    ∃ b ∈ X, b ∉ Kset χ X ∧ G g (L b) < beta χ a b ∧
      ∃ E ∈ clusters χ, ∃ r : V, IsWall χ E X r ∧ X \ E = {b} ∧
        G r (L b) < 0 ∧ (∀ c ∈ E \ X, 0 < G r (L c)) ∧ 0 < r i := by
  obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights cs
  obtain ⟨c, hc⟩ := cluster_expansion hirr hX (ω i)
  have hd : 0 < ∑ b ∈ X, c b * G (g - g') (L b) := by
    rw [← sum_pairing, ← hc, F44.Orth.form_weight hω, Finsupp.sub_apply]
    exact sub_pos.mpr hlt
  obtain ⟨b, hb, hp⟩ : ∃ b ∈ X, 0 < c b * G (g - g') (L b) := by
    by_contra! hn
    exact not_lt_of_ge (Finset.sum_nonpos hn) hd
  have hle : G (g - g') (L b) ≤ 0 := by
    rw [map_sub, LinearMap.sub_apply, Glue.geometricForm_comm g', hg' b hb]
    exact sub_nonpos.mpr (support_pairing hirr hcr hC ha (cluster_labels hX hb) hg)
  have hneg := neg_of_mul_pos_left hp hle
  have hbk : b ∉ Kset χ X := by
    intro h
    obtain ⟨E, _, r, hr, hoff, hpos⟩ := K_wall χ h
    have hpair := coeff_wall_pair hr hoff c (ω i) hc
    rw [F44.Orth.form_weight hω] at hpair
    have hi := hr.2.2.1.2 i
    rw [hpair] at hi
    exact (not_lt_of_ge hi) (mul_neg_of_neg_of_pos hneg hpos)
  have hn := neg_of_mul_pos_right hp hneg.le
  rw [map_sub, LinearMap.sub_apply, Glue.geometricForm_comm g', hg' b hb] at hn
  obtain ⟨E, hE, r, hr, hoff, hrb, he⟩ := incoming_at_nonK hirr hX hb hbk
  have hpair := coeff_wall_pair (wall_symm hE hX hr) hoff c (ω i) hc
  rw [F44.Orth.form_weight hω] at hpair
  refine ⟨b, hb, hbk, sub_neg.mp hn, E, hE, r, hr, hoff, hrb, he, ?_⟩
  rw [hpair]
  exact mul_pos_of_neg_of_neg hneg hrb

/-- On the minimizing cluster, the coefficient of the residual is
strictly positive at every label outside its positive walls. -/
theorem strict_coefficients (hirr : IsIrreducible M) (hcr : IsCryst M)
    {X D : Finset V} (hX : X ∈ clusters χ) (hD : D ∈ clusters χ)
    {v : W} (hv : Partner χ X D v) {y : V} {i : B}
    (hstrict : ∀ E ∈ clusters χ, P6LF.flipLT χ E X →
      ∀ w : W, Partner χ E D w → σ v y i < σ w y i)
    (c : V → ℝ) (hc : σ v y = ∑ b ∈ X, c b • L b) :
    ∀ b ∈ X, b ∉ Kset χ X → 0 < c b := by
  intro b hb hbk
  obtain ⟨E, hE, r, hr, hoff, hrb, he⟩ := incoming_at_nonK hirr hX hb hbk
  have hn := (incoming_strict hirr hcr hX hD hv hstrict hE hr he).2.1
  rw [coeff_wall_pair (wall_symm hE hX hr) hoff c _ hc] at hn
  exact pos_of_mul_neg_left hn hrb.le

private theorem residual_formula (hirr : IsIrreducible M) (hcr : IsCryst M)
    {C0 D : Finset V} (hC0 : C0 ∈ clusters χ) {a g0 : V}
    (haD : a ∈ D) (hkD : Kset χ C0 ⊆ D) (hg0 : IsG χ C0 a g0)
    {u : W} (hu : Partner χ C0 D u) (x : V → ℝ) :
    σ u (L a - ∑ k ∈ Kset χ C0, x k • L k) =
      g0 - ∑ k ∈ Kset χ C0, x k • L k := by
  have ha := g_unique hirr hC0 hg0 (fun b hb => hu b hb a haD)
  rw [map_sub, ← ha, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [map_smul, g_eq_label_of_mem hirr hcr hC0 (Finset.mem_filter.mp hk).1
    (fun b hb => hu b hb k (hkD hk))]

private theorem zero_residual_pair (χ : Bicolouring cs)
    {C0 E : Finset V} {r k g0 : V} (hk : k ∈ Kset χ C0) (hr : IsWall χ C0 E r)
    (hoff : C0 \ E = {k}) (x : V → ℝ) (hx : g0 = ∑ b ∈ C0, x b • lpt χ b) :
    G r (g0 - ∑ b ∈ Kset χ C0, x b • lpt χ b) = 0 := by
  rw [map_sub, coeff_wall_pair hr hoff x g0 hx, sum_pairing, Finset.sum_eq_single_of_mem k hk]
  · exact sub_self _
  intro b hb hbk
  have hbC := (Finset.mem_filter.mp hb).1
  have hbE : b ∈ E := by
    by_contra hn
    exact hbk (Finset.mem_singleton.mp (hoff ▸ Finset.mem_sdiff.mpr ⟨hbC, hn⟩))
  rw [Glue.geometricForm_comm r, hr.2.2.2 b (Finset.mem_inter.mpr ⟨hbC, hbE⟩), mul_zero]

theorem residual_for_fixed (hirr : IsIrreducible M) (hcr : IsCryst M)
    {C0 D X : Finset V} (hC0 : C0 ∈ clusters χ) (hX : X ∈ clusters χ)
    {a : V} (ha : a ∈ aPos cs) (haD : a ∈ D) (hkD : Kset χ C0 ⊆ D)
    {u v : W} (hu : Partner χ C0 D u) (hv : Partner χ X D v)
    (hf : ∀ k ∈ Kset χ C0, σ v (L k) = L k)
    (x : V → ℝ) (i : B) :
    σ u (L a - ∑ k ∈ Kset χ C0, x k • L k) i ≤
      σ v (L a - ∑ k ∈ Kset χ C0, x k • L k) i := by
  have hfix : ∀ k ∈ Kset χ C0, ∀ g : V, IsG χ X k g → L k - g = 0 := by
    intro k hk g hg
    rw [g_unique hirr hX hg (fun b hb => hv b hb k (hkD hk)), hf k hk, sub_self]
  have hpath : Relation.ReflTransGen (fun A Z =>
      A ∈ clusters χ ∧ Z ∈ clusters χ ∧ P6LF.flipLT χ A Z) X C0 := by
    classical
    rcases order B W M cs hirr hcr χ C0 hC0 X hX hfix with h | h
    · exact h ▸ Relation.ReflTransGen.refl
    · exact h.to_reflTransGen
  have h1 : IsG χ C0 a (σ u (L a)) := fun b hb => hu b hb a haD
  have h2 : IsG χ X a (σ v (L a)) := fun b hb => hv b hb a haD
  have hs : σ v (∑ k ∈ Kset χ C0, x k • L k) = ∑ k ∈ Kset χ C0, x k • L k := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [map_smul, hf k hk]
  rw [residual_formula hirr hcr hC0 haD hkD h1 hu x, map_sub, hs,
    Finsupp.sub_apply, Finsupp.sub_apply]
  exact sub_le_sub (mono_g_order hirr hcr hX hpath ha h2 h1 i) le_rfl

/-- For a label in the link outside the base cluster, the base vector
cannot equal the label vector. -/
theorem base_moves (hirr : IsIrreducible M) (hcr : IsCryst M)
    {C0 D : Finset V} (hC0 : C0 ∈ clusters χ) (hD : D ∈ clusters χ)
    {a g0 : V} (haD : a ∈ D) (hnot : a ∉ C0)
    (hg0 : IsG χ C0 a g0) (x : V → ℝ) (hx : g0 = ∑ b ∈ C0, x b • L b)
    (hcoeff : ∀ k ∈ Kset χ C0, 0 ≤ x k) : g0 ≠ L a := by
  intro hfix
  rw [hfix] at hg0 hx
  have ha := cluster_labels hD haD
  obtain ⟨p, s, hp⟩ := support_at_clusters hirr χ
  have hpos : 0 < G (p D - p C0) (L a) := by
    rw [map_sub, LinearMap.sub_apply, (hp D hD a ha).1 haD]
    exact sub_pos.mpr ((hp C0 hC0 a ha).2 hnot)
  rw [hx, sum_pairing] at hpos
  apply not_le_of_gt hpos
  apply Finset.sum_nonpos
  intro b hb
  have hbP := cluster_labels hC0 hb
  have hneg : G (p D - p C0) (L b) ≤ 0 := by
    rw [map_sub, LinearMap.sub_apply, (hp C0 hC0 b hbP).1 hb]
    apply sub_nonpos.mpr
    by_cases hbD : b ∈ D
    · exact ((hp D hD b hbP).1 hbD).le
    · exact ((hp D hD b hbP).2 hbD).le
  apply mul_nonpos_of_nonneg_of_nonpos _ hneg
  by_cases hbK : b ∈ Kset χ C0
  · exact hcoeff b hbK
  obtain ⟨E, hE, r, hr, hoff, hrb, he⟩ := incoming_at_nonK hirr hC0 hb hbK
  have hc := Finset.card_sdiff_add_card_inter E C0
  have hn := hr.2.1
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp (show (E \ C0).card = 1 by omega)
  have hm : d ∈ E \ C0 := hd.symm ▸ Finset.mem_singleton_self d
  have hdE := (Finset.mem_sdiff.mp hm).1
  have hdpos := he d hm
  have hgD := crossing_changes_outgoing hirr hcr hE hC0 hr hd
    (fun z hz => (Finset.mem_singleton.mp (hoff ▸ hz)).symm ▸ hrb)
  have hne : a ≠ d := by
    rintro rfl
    have heq := (g_unique hirr hC0 hgD hg0)
    rw [sub_eq_self] at heq
    exact smul_ne_zero (ne_of_gt (mul_pos (by norm_num) hdpos))
      (Glue.root_ne_zero cs hr.2.2.1.1) heq
  have hgram := gram_lower hirr hcr hC0 ha (cluster_labels hE hdE) hne hg0 hgD
  rw [map_sub, map_smul, smul_eq_mul, Glue.geometricForm_comm (L a) r] at hgram
  have hnonpos : G r (L a) ≤ 0 := nonpos_of_mul_nonpos_right
    (show (2 * G r (L d)) * G r (L a) ≤ 0 by linarith only [hgram]) (by positivity)
  rw [coeff_wall_pair (wall_symm hE hC0 hr) hoff x _ hx] at hnonpos
  exact le_of_not_gt fun h => not_lt_of_ge hnonpos (mul_pos_of_neg_of_neg h hrb)

theorem base_drop (hirr : IsIrreducible M) (hcr : IsCryst M)
    {C0 D : Finset V} (hC0 : C0 ∈ clusters χ) (hD : D ∈ clusters χ)
    {a g0 : V} (haD : a ∈ D) (hnot : a ∉ C0)
    (hg0 : IsG χ C0 a g0) (x : V → ℝ) (hx : g0 = ∑ b ∈ C0, x b • L b)
    (hcoeff : ∀ k ∈ Kset χ C0, 0 ≤ x k) :
    ∃ j : B, g0 j < L a j := by
  by_contra! hn
  apply base_moves hirr hcr hC0 hD haD hnot hg0 x hx hcoeff
  exact Finsupp.ext fun j => le_antisymm
    (g_le_label hirr hcr hC0 (cluster_labels hD haD) hg0 j) (hn j)

/-- A coordinate strictly above the rotated bound forces an earlier
label on a positive wall of the base cluster. -/
theorem earlier_label (hirr : IsIrreducible M) (hcr : IsCryst M)
    {C0 D : Finset V} (hC0 : C0 ∈ clusters χ) (hD : D ∈ clusters χ)
    {a g0 : V} (haD : a ∈ D) (hnot : a ∉ C0) (hkD : Kset χ C0 ⊆ D)
    (hg0 : IsG χ C0 a g0) (hnt : ¬ SUP1.Terminal χ a) {i : B}
    (hpart : L (Rphi χ a) i < g0 i) :
    ∃ k ∈ Kset χ C0, col χ k < col χ a ∧ 0 < G (g0 - L (Rphi χ a)) (L k) ∧
      ∃ E ∈ clusters χ, ∃ r : V, IsWall χ C0 E r ∧ C0 \ E = {k} ∧ 0 < r i := by
  have ha := cluster_labels hD haD
  obtain ⟨_, hal⟩ := column_data (χ := χ) hirr ha
  have hlt : col χ a < χ.order := Nat.lt_of_not_ge ((terminal_iff hirr ha).not.mp hnt)
  have heq : L (Rphi χ a) = L a - σ (χ.prod false) a := by
    have hdiff := congrArg (σ (χ.prod false)) (F44.Bridge.xv_sub cs χ a)
    rw [map_sub] at hdiff
    simp only [lpt, F48.Levels.Rphi_eq_of_mem_lev cs χ (F72.Rot.levelsL1_of cs hirr χ)
      (by omega) hal, F44.Orth.xv_cox]
    rw [← hdiff]
    abel
  have hform (b : V) (hb : b ∈ C0) :
      G (g0 - L (Rphi χ a)) (L b) =
        max 0 (G (σ (χ.prod false) a) (L b)) := by
    have hsub := sub_pairing hirr hcr hC0 ha hg0 hb
    rw [ite_eq_right hnt, map_sub, LinearMap.sub_apply] at hsub
    rw [heq, map_sub, LinearMap.sub_apply, map_sub, LinearMap.sub_apply]
    rcases le_total 0 (G (σ (χ.prod false) a) (L b)) with hp | hp
    · rw [min_eq_left hp] at hsub
      rw [max_eq_right hp]
      linarith only [hsub]
    · rw [min_eq_right hp] at hsub
      rw [max_eq_left hp]
      linarith only [hsub]
  obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights cs
  obtain ⟨c, hc⟩ := cluster_expansion hirr hC0 (ω i)
  have hpos : 0 < ∑ b ∈ C0, c b * G (g0 - L (Rphi χ a)) (L b) := by
    rw [← sum_pairing, ← hc, F44.Orth.form_weight hω, Finsupp.sub_apply]
    exact sub_pos.mpr hpart
  obtain ⟨k, hk, hp⟩ : ∃ k ∈ C0, 0 < c k * G (g0 - L (Rphi χ a)) (L k) := by
    by_contra! hn
    exact not_lt_of_ge (Finset.sum_nonpos hn) hpos
  have hck := pos_of_mul_pos_left hp (show 0 ≤ G (g0 - L (Rphi χ a)) (L k) by
    rw [hform k hk]; exact le_max_left _ _)
  have hkp := pos_of_mul_pos_right hp hck.le
  obtain ⟨E, hE, r, hr, hoff⟩ := wall_at_label hC0 hk
  have hpair := coeff_wall_pair hr hoff c (ω i) hc
  rw [F44.Orth.form_weight hω] at hpair
  have hrk : 0 < G r (L k) := by
    apply lt_of_le_of_ne _ (single_wall_pair hirr hC0 hr hoff).symm
    exact nonneg_of_mul_nonneg_right (hpair ▸ hr.2.2.1.2 i) hck
  have hkK : k ∈ Kset χ C0 := Finset.mem_filter.mpr ⟨hk, E, hE, r, hr,
    (Finset.mem_sdiff.mp (hoff.symm ▸ Finset.mem_singleton_self k)).2, hrk⟩
  refine ⟨k, hkK, ?_, hkp, E, hE, r, hr, hoff, by rw [hpair]; exact mul_pos hck hrk⟩
  by_contra! hn
  have haK := ((F16.CpfApi.mem_gammaC_iff χ D).mp (HXP6S3Aux.mem_clusters_iff.mp hD).1).2
    a haD k (hkD hkK) (fun he => hnot (he.symm ▸ hk))
  rw [hform k hk, zero_pairing_for_compat hirr ha (cluster_labels hC0 hk) hn haK, max_self] at hkp
  exact lt_irrefl _ hkp

theorem later_label (hirr : IsIrreducible M) (hcr : IsCryst M)
    {C0 D : Finset V} (hC0 : C0 ∈ clusters χ) (hD : D ∈ clusters χ)
    {a g0 : V} (haD : a ∈ D) (hg0 : IsG χ C0 a g0)
    {j : B} (hj : g0 j < L a j) :
    ∃ b ∈ C0, b ∉ Kset χ C0 ∧ col χ a + 2 ≤ col χ b ∧ G (L a) (L b) < beta χ a b := by
  have hself : IsG χ D a (L a) := fun d hd => by
    simpa only [Glue.geometricRepresentation_one_apply] using
      identity_partner_self hirr hcr hD d hd a haD
  obtain ⟨b, hb, hbk, hlt, _⟩ := drop_witness hirr hcr hD hC0 (cluster_labels hD haD) hself hg0 hj
  refine ⟨b, hb, hbk, ?_, hlt⟩
  by_contra hn
  rw [beta, ite_eq_right hn] at hlt
  exact lt_irrefl _ hlt

/-- If the only label of the base outside K is terminal, the residual
is a nonnegative multiple of a negative fundamental weight. -/
theorem single_terminal (hirr : IsIrreducible M) (hcr : IsCryst M)
    {C0 D : Finset V} (hC0 : C0 ∈ clusters χ) (hD : D ∈ clusters χ)
    {a b g0 : V} (haD : a ∈ D) (hnot : a ∉ C0) (hkD : Kset χ C0 ⊆ D)
    (hb : b ∈ C0) (hbk : b ∉ Kset χ C0) (ht : SUP1.Terminal χ b)
    (hone : ∀ z ∈ C0, z ∉ Kset χ C0 → z = b)
    (hg0 : IsG χ C0 a g0) (x : V → ℝ) (hx : g0 = ∑ z ∈ C0, x z • L z)
    {s : V} (hs : s ∈ positiveRoots cs) :
    G s (g0 - ∑ k ∈ Kset χ C0, x k • L k) ≤ 0 := by
  classical
  have hsub : C0 ⊆ insert b (Kset χ C0) := by
    intro z hz
    by_cases hk : z ∈ Kset χ C0
    · exact Finset.mem_insert_of_mem hk
    · exact Finset.mem_insert.mpr (Or.inl (hone z hz hk))
  have heq : C0 = insert b (Kset χ C0) :=
    Finset.Subset.antisymm hsub (Finset.insert_subset hb (Finset.filter_subset _ _))
  have hbD : b ∉ D := by
    intro h
    have hle : C0 ⊆ D := Finset.Subset.trans hsub (Finset.insert_subset h hkD)
    have he : C0 = D := Finset.eq_of_subset_of_card_le hle
      (by rw [HXP6S3Aux.card_of_mem_clusters hD, HXP6S3Aux.card_of_mem_clusters hC0])
    exact hnot (he.symm ▸ haD)
  have hoff : C0 \ D = {b} := by
    ext z
    rw [Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨fun h => hone z h.1 (fun hk => h.2 (hkD hk)), fun h => h.symm ▸ And.intro hb hbD⟩
  have hc := Finset.card_sdiff_add_card_inter C0 D
  rw [hoff, Finset.card_singleton, add_comm] at hc
  obtain ⟨E, hE, r, hr, hbE, hrb, _⟩ := incoming_at_nonK hirr hC0 hb hbk
  have hw : IsWall χ C0 D r := by
    refine ⟨fun h => hbD (h ▸ hb), hc, hr.2.2.1, ?_⟩
    intro z hz
    obtain ⟨hz0, hzD⟩ := Finset.mem_inter.mp hz
    have hzE : z ∈ E := by
      by_contra hn
      have he : z = b := Finset.mem_singleton.mp (hbE ▸ Finset.mem_sdiff.mpr ⟨hz0, hn⟩)
      exact hbD (he ▸ hzD)
    exact hr.2.2.2 z (Finset.mem_inter.mpr ⟨hzE, hz0⟩)
  have hcard := Finset.card_sdiff_add_card_inter D C0
  rw [Finset.inter_comm, HXP6S3Aux.card_of_mem_clusters hD] at hcard
  rw [HXP6S3Aux.card_of_mem_clusters hC0] at hc
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp (show (D \ C0).card = 1 by omega)
  have had : a = d := Finset.mem_singleton.mp (hd ▸ Finset.mem_sdiff.mpr ⟨haD, hnot⟩)
  subst d
  have hga := crossing_changes_outgoing hirr hcr hD hC0 (wall_symm hC0 hD hw) hd
    (fun z hz => (Finset.mem_singleton.mp (hoff ▸ hz)).symm ▸ hrb)
  have hm := g_unique hirr hC0 hg0 hga
  have hpair := coeff_wall_pair hw hoff x g0 hx
  have hpos : 0 < G r (L a) := by
    apply lt_of_le_of_ne _ (single_wall_pair hirr hD (wall_symm hC0 hD hw) hd).symm
    obtain ⟨i, hi⟩ := wall_root_ne hw.2.2.1
    have h := g_le_label hirr hcr hC0 (cluster_labels hD haD) hga i
    rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at h
    have hh := nonneg_of_mul_nonneg_left
      (show 0 ≤ 2 * G r (L a) * r i by linarith only [h]) hi
    linarith only [hh]
  have hrev : G r g0 = - G r (L a) := by
    obtain ⟨u, hu⟩ := HXP6S3Aux.partner_exists hirr hC0 hD
    have hnorm : G g0 g0 = G (L a) (L a) := by
      rw [g_unique hirr hC0 hg0 (fun z hz => hu z hz a haD), Glue.geometricForm_geometricRepresentation]
    have he : G (L a - g0) (L a + g0) = 0 := by
      simp only [map_sub, LinearMap.sub_apply, map_add, hnorm, Glue.geometricForm_comm g0 (L a)]
      ring
    have hdiff : L a - g0 = (2 * G r (L a)) • r := by rw [hm, sub_sub_cancel]
    rw [hdiff, map_smul, LinearMap.smul_apply, smul_eq_mul, map_add] at he
    have hz := (mul_eq_zero.mp he).resolve_left (ne_of_gt (mul_pos (by norm_num) hpos))
    linarith only [hz]
  have hxb : 0 ≤ x b := by
    rw [hrev] at hpair
    exact (pos_of_mul_neg_left (show x b * G r (L b) < 0 by linarith only [hpair, hpos]) hrb.le).le
  rw [heq, Finset.sum_insert hbk] at hx
  rw [hx, add_sub_cancel_right, map_smul, smul_eq_mul]
  obtain ⟨i, hi⟩ := terminal_weight ht
  rw [hi]
  exact mul_nonpos_of_nonneg_of_nonpos hxb (neg_nonpos.mpr (div_nonneg (hs.2 i) (by norm_num)))

private theorem lower_bound_by_rotation (hirr : IsIrreducible M) (hcr : IsCryst M)
    {C : Finset V} (hC : C ∈ clusters χ) {a g : V} (ha : a ∈ aPos cs)
    (hg : IsG χ C a g) (hnt : ¬ SUP1.Terminal χ a) (i : B) :
    L (Rphi χ a) i ≤ g i := by
  have h := (P6BND.unitProof_P6BND B W M cs hirr hcr χ C hC a ha
    (fun hw => hnt (Or.inl hw)) (fun hb => hnt (Or.inr hb)) g hg i).2
  simp only [Finsupp.sub_apply] at h
  linarith only [h]

/-- With the coefficients determined by the base cluster, only strict
minima on the incoming flips need to be tested. -/
theorem residual_comparison (hirr : IsIrreducible M) (hcr : IsCryst M)
    {C0 D : Finset V} (hC0 : C0 ∈ clusters χ) (hD : D ∈ clusters χ)
    {a g0 : V} (ha : a ∈ aPos cs) (hnot : a ∉ C0)
    (haD : a ∈ D) (hkD : Kset χ C0 ⊆ D) (hg0 : IsG χ C0 a g0)
    (x : V → ℝ) (hx : g0 = ∑ b ∈ C0, x b • L b)
    (hcoeff : ∀ k ∈ Kset χ C0, 0 ≤ x k) (i : B)
    {C : Finset V} (hC : C ∈ clusters χ) {w : W} (hw : Partner χ C D w) :
    (g0 - ∑ k ∈ Kset χ C0, x k • L k) i ≤
      σ w (L a - ∑ k ∈ Kset χ C0, x k • L k) i := by
  classical
  let y := L a - ∑ k ∈ Kset χ C0, x k • L k
  let p := g0 - ∑ k ∈ Kset χ C0, x k • L k
  obtain ⟨u, hu⟩ := HXP6S3Aux.partner_exists hirr hC0 hD
  have hu0 : σ u y = p := residual_formula hirr hcr hC0 haD hkD hg0 hu x
  obtain ⟨X, hX, v, hv, hmin, hstrict⟩ := earliest_minimum hirr hD y i
  apply le_trans _ (hmin C hC w hw)
  change p i ≤ σ v y i
  have hgX : IsG χ X a (σ v (L a)) := fun b hb => hv b hb a haD
  have hsum : ∑ k ∈ Kset χ C0, x k * σ v (L k) i ≤ ∑ k ∈ Kset χ C0, x k * L k i := by
    apply Finset.sum_le_sum
    intro k hk
    exact mul_le_mul_of_nonneg_left (g_le_label hirr hcr hX
      (cluster_labels hD (hkD hk)) (fun b hb => hv b hb k (hkD hk)) i) (hcoeff k hk)
  by_cases hdrop : σ v (L a) i < g0 i
  · have hnt : ¬ SUP1.Terminal χ a := by
      intro hterm
      have hzero : L a - σ v (L a) = 0 := by
        apply HXP6S3Aux.eq_of_cluster_pairings hirr hX
        intro b hb
        rw [sub_pairing hirr hcr hX ha hgX hb, ite_eq_left hterm, map_zero, LinearMap.zero_apply]
      have hle := g_le_label hirr hcr hC0 ha hg0 i
      rw [sub_eq_zero.mp hzero] at hle
      exact not_lt_of_ge hle hdrop
    have hA : col χ a < χ.order := Nat.lt_of_not_ge ((terminal_iff hirr ha).not.mp hnt)
    let T := χ.prod false * χ.prod true
    let R := fun z : V => L z - σ T (L z)
    let Q := fun z g : V => g - σ T (L z)
    let early := fun z : V => col χ z ≤ col χ a
    have rot (z : V) (hz : z ∈ aPos cs) (ht : col χ z < χ.order) :
        L (Rphi χ z) = σ T (L z) ∧ R z = σ (χ.prod false) z := by
      obtain ⟨_, hl⟩ := column_data (χ := χ) hirr hz
      have e : L (Rphi χ z) = σ T (L z) := by
        simp only [lpt, T, F48.Levels.Rphi_eq_of_mem_lev cs χ
          (F72.Rot.levelsL1_of cs hirr χ) (by omega) hl, F44.Orth.xv_cox cs χ,
          ← Glue.geometricRepresentation_mul_apply, mul_assoc]
      refine ⟨e, ?_⟩
      have h := congrArg (σ (χ.prod false)) (F44.Bridge.xv_sub cs χ z)
      rw [map_sub] at h
      dsimp only [R]
      rw [← e]
      simp only [lpt, F48.Levels.Rphi_eq_of_mem_lev cs χ
        (F72.Rot.levelsL1_of cs hirr χ) (by omega) hl, F44.Orth.xv_cox]
      exact h
    have rsign (z b : V) (hz : z ∈ aPos cs) (hb : b ∈ aPos cs) (ht : col χ z < χ.order) :
        (col χ b ≤ col χ z → 0 ≤ G (R z) (L b)) ∧
        (col χ z < col χ b → G (R z) (L b) ≤ 0) := by
      obtain ⟨_, hl⟩ := column_data (χ := χ) hirr hz
      obtain ⟨hp, hbl⟩ := column_data (χ := χ) hirr hb
      rw [(rot z hz ht).2, lpt, Glue.geometricForm_geometricRepresentation, Glue.geometricForm_comm z]
      obtain ⟨hn, hp'⟩ := HXSUP1Aux.pairing_sign hirr hl hbl ht hp
      exact ⟨fun h => hn (by omega), fun h => hp' (by omega)⟩
    have qtest {Y : Finset V} (hY : Y ∈ clusters χ) {z g : V}
        (hz : z ∈ aPos cs) (ht : col χ z < χ.order) (hg : IsG χ Y z g)
        (b : V) (hb : b ∈ Y) :
        G (Q z g) (L b) = if col χ b ≤ col χ z then G (R z) (L b) else 0 := by
      have hs := sub_pairing hirr hcr hY hz hg hb
      have hn : ¬ SUP1.Terminal χ z := fun h => ht.not_ge ((terminal_iff hirr hz).mp h)
      rw [ite_eq_right hn, ← (rot z hz ht).2] at hs
      have he : Q z g = R z - (L z - g) := by unfold Q R; abel
      rw [he, map_sub, LinearMap.sub_apply, hs]
      obtain ⟨hp, hm⟩ := rsign z b hz (cluster_labels hY hb) ht
      split_ifs with h
      · rw [min_eq_left (hp h), sub_zero]
      · rw [min_eq_right (hm (by omega)), sub_self]
    have orth {Y : Finset V} (hY : Y ∈ clusters χ) {b z : V}
        (hb : b ∈ Y) (hz : z ∈ Y) (he : early b) (hl : ¬ early z) :
        G (R b) (L z) = 0 := by
      unfold early at he hl
      rw [(rot b (cluster_labels hY hb) (by omega)).2]
      apply zero_pairing_for_compat hirr (cluster_labels hY hb) (cluster_labels hY hz) (by omega)
      exact ((F16.CpfApi.mem_gammaC_iff χ Y).mp (HXP6S3Aux.mem_clusters_iff.mp hY).1).2
        b hb z hz (by intro h; subst z; omega)
    have decomp {Y : Finset V} (hY : Y ∈ clusters χ) (g : V) (hg : IsG χ Y a g)
        (c : V → ℝ) (hc : g = ∑ z ∈ Y, c z • L z) :
        Q a g = ∑ z ∈ Y.filter early, c z • R z ∧
        ∀ d : V, (∀ z ∈ Y, ¬ early z → G (R d) (L z) = 0) →
          G (L d) g = G (L d) (L a) := by
      let A := ∑ z ∈ Y.filter early, c z • L z
      let U := ∑ z ∈ Y.filter (fun z => ¬ early z), c z • L z
      have hgu : g = A + U := hc.trans (Finset.sum_filter_add_sum_filter_not Y early _).symm
      have hua (d : V) (hd : ∀ z ∈ Y, ¬ early z → G (R d) (L z) = 0) :
          G (σ T (L d)) U = G (L d) U := by
        apply sub_eq_zero.mp
        rw [← LinearMap.sub_apply, ← map_sub, ← neg_sub]
        change G (-(R d)) U = 0
        rw [map_neg, LinearMap.neg_apply]
        unfold U
        rw [sum_pairing]
        simp only [neg_eq_zero]
        exact Finset.sum_eq_zero fun z hz => by
          rw [hd z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2, mul_zero]
      have hAU : G (σ T A) U = G A U := by
        simp only [A, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        apply Finset.sum_congr rfl
        intro d hd
        rw [hua d (fun z hz hl => orth hY (Finset.mem_filter.mp hd).1 hz
          (Finset.mem_filter.mp hd).2 hl)]
      have h1 : G (L a) A = G g A := by
        unfold A
        rw [sum_pairing, sum_pairing]
        apply Finset.sum_congr rfl
        intro d hd
        obtain ⟨hd, he⟩ := Finset.mem_filter.mp hd
        unfold early at he
        rw [Glue.geometricForm_comm g, hg d hd, beta, ite_eq_right (by omega)]
      have h2 : G (σ T (L a)) U = G g U := by
        apply sub_eq_zero.mp
        rw [← LinearMap.sub_apply, ← map_sub, ← neg_sub]
        change G (-(Q a g)) U = 0
        rw [map_neg, LinearMap.neg_apply, neg_eq_zero]
        unfold U
        rw [sum_pairing]
        apply Finset.sum_eq_zero
        intro z hz
        obtain ⟨hz, hl⟩ := Finset.mem_filter.mp hz
        rw [qtest hY ha hA hg z hz, ite_eq_right hl, mul_zero]
      have hnorm : G (L a) (L a) = G g g := by
        obtain ⟨w', hw'⟩ := HXP6S3Aux.partner_exists hirr hY hD
        rw [g_unique hirr hY hg (fun b hb => hw' b hb a haD), Glue.geometricForm_geometricRepresentation]
      have he : σ T (L a) = σ T A + U := by
        have hdot : G (σ T (L a)) (σ T A + U) = G g g := by
          rw [map_add, Glue.geometricForm_geometricRepresentation, h1, h2, ← map_add, ← hgu]
        have hsq : G (σ T A + U) (σ T A + U) = G g g := by
          rw [hgu]
          simp only [map_add, LinearMap.add_apply, Glue.geometricForm_geometricRepresentation,
            Glue.geometricForm_comm U (σ T A), Glue.geometricForm_comm U A, hAU]
        by_contra hne
        have hp := Glue.geometricForm_pos cs _ (sub_ne_zero.mpr hne)
        simp only [map_sub, LinearMap.sub_apply, hdot, hsq,
          Glue.geometricForm_geometricRepresentation, hnorm,
          Glue.geometricForm_comm (σ T A + U) (σ T (L a))] at hp
        linarith only [hp]
      constructor
      · unfold Q
        rw [he, hgu, add_sub_add_right_eq_sub]
        simp only [A, R, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
      · intro d hd
        rw [← Glue.geometricForm_geometricRepresentation cs T (L d) (L a), he, map_add,
          Glue.geometricForm_geometricRepresentation, hua d hd, ← map_add, ← hgu]
    have incoming {Y : Finset V} (hY : Y ∈ clusters χ) {g : V} (hg : IsG χ Y a g)
        {b : V} (hb : b ∈ Y) (hk : b ∉ Kset χ Y) (he : early b) :
        ∃ E ∈ clusters χ, P6LF.flipLT χ E Y ∧ IsG χ E a g ∧
          ∃ r : V, IsWall χ E Y r ∧ Y \ E = {b} ∧ G r (L b) < 0 ∧
          ∃ d ∈ E, col χ d < col χ b ∧ 0 < G r (L d) ∧
            IsG χ Y d (L d - (2 * G r (L d)) • r) := by
      obtain ⟨E, hE, r, hr, hoff, hrb, hp⟩ := incoming_at_nonK hirr hY hb hk
      obtain ⟨d, hd, _⟩ := exchange_labels hY hE (wall_symm hE hY hr) hoff
      have hm : d ∈ E \ Y := hd.symm ▸ Finset.mem_singleton_self d
      have hdE := (Finset.mem_sdiff.mp hm).1
      have hpos := hp d hm
      have hgd := crossing_changes_outgoing hirr hcr hE hY hr hd
        (fun z hz => (Finset.mem_singleton.mp (hoff ▸ hz)).symm ▸ hrb)
      have hlt : col χ d < col χ b := by
        by_contra hn
        have h := hgd b hb
        rw [beta, ite_eq_right (by omega), map_sub, map_smul, smul_eq_mul,
          Glue.geometricForm_comm (L b) r, Glue.geometricForm_comm (L b)] at h
        linarith only [h, mul_neg_of_pos_of_neg (show 0 < 2 * G r (L d) by positivity) hrb]
      refine ⟨E, hE, ⟨r, hr, hp⟩, ?_, r, hr, hoff, hrb, d, hdE, hlt, hpos, hgd⟩
      intro z hz
      by_cases hzY : z ∈ Y
      · exact hg z hzY
      have heq : z = d := Finset.mem_singleton.mp (hd ▸ Finset.mem_sdiff.mpr ⟨hz, hzY⟩)
      subst z
      have hed : early d := le_trans hlt.le he
      obtain ⟨c, hc⟩ := cluster_expansion hirr hY g
      rw [beta, ite_eq_right (by unfold early at hed; omega), Glue.geometricForm_comm (L a)]
      apply (decomp hY g hg c hc).2
      intro z hz hl
      apply orth hE hdE _ hed hl
      by_contra hn
      exact hl ((Finset.mem_singleton.mp (hoff ▸ Finset.mem_sdiff.mpr ⟨hz, hn⟩) : z = b).symm ▸ he)
    have hXE : ∀ b ∈ X, early b → b ∈ Kset χ X := by
      intro b hb he
      by_contra hn
      obtain ⟨E, hE, hf, hg, _⟩ := incoming hX hgX hb hn he
      obtain ⟨w', hw'⟩ := HXP6S3Aux.partner_exists hirr hE hD
      have hs := hstrict E hE hf w' hw'
      have heq := g_unique hirr hE hg (fun z hz => hw' z hz a haD)
      have hm : ∑ k ∈ Kset χ C0, x k * σ v (L k) i ≤
          ∑ k ∈ Kset χ C0, x k * σ w' (L k) i := by
        apply Finset.sum_le_sum
        intro k hk
        exact mul_le_mul_of_nonneg_left (mono_g_flip hirr hcr hE hX hf (cluster_labels hD (hkD hk))
          (fun z hz => hw' z hz k (hkD hk)) (fun z hz => hv z hz k (hkD hk)) i) (hcoeff k hk)
      simp only [y, map_sub, map_sum, map_smul, Finsupp.sub_apply, Finsupp.finsetSum_apply,
        Finsupp.smul_apply, smul_eq_mul, heq] at hs
      exact not_lt_of_ge (sub_le_sub_left hm _) hs
    have hde := (decomp hC0 g0 hg0 x hx).1
    have xearly (b : V) (hb : b ∈ C0) (he : early b) : 0 ≤ x b := by
      by_cases hk : b ∈ Kset χ C0
      · exact hcoeff b hk
      obtain ⟨E, hE, _, hg, r, hr, hoff, hrb, d, hd, hdb, hpos, hgd⟩ := incoming hC0 hg0 hb hk he
      have hda : col χ d < col χ a := lt_of_lt_of_le hdb he
      have hne : d ≠ a := by intro h; subst d; omega
      have h := gram_lower hirr hcr hC0 (cluster_labels hE hd) ha hne hgd hg0
      rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        hg d hd, beta, ite_eq_right (by omega), Glue.geometricForm_comm (L a)] at h
      have hle := nonpos_of_mul_nonpos_right
        (show 2 * G r (L d) * G r g0 ≤ 0 by linarith only [h]) (by positivity)
      rw [coeff_wall_pair (wall_symm hE hC0 hr) hoff x _ hx] at hle
      exact le_of_not_gt fun hn => not_lt_of_ge hle (mul_pos_of_neg_of_neg hn hrb)
    obtain ⟨l, hl⟩ := cluster_expansion hirr hC0 (L a)
    have ksign (k : V) (hk : k ∈ Kset χ C0) (he : early k) : 0 ≤ l k := by
      obtain ⟨F, hF, r, hr, hoff, hp⟩ := K_wall χ hk
      have hkC := (Finset.mem_filter.mp hk).1
      obtain ⟨f, s, hs⟩ := support_at_clusters hirr χ
      have hneg : ∀ b ∈ F \ C0, G r (L b) < 0 := by
        intro b hb
        obtain ⟨t, ht, ht'⟩ := supports_diff hirr hs hC0 hF hr hoff
        have htP := pos_of_mul_pos_left ht' hp.le
        obtain ⟨hbf, hbn⟩ := Finset.mem_sdiff.mp hb
        have hlt : G (f C0 - f F) (L b) < 0 := by
          rw [map_sub, LinearMap.sub_apply, (hs F hF b (cluster_labels hF hbf)).1 hbf]
          exact sub_neg.mpr ((hs C0 hC0 b (cluster_labels hF hbf)).2 hbn)
        rw [ht, map_smul, LinearMap.smul_apply, smul_eq_mul] at hlt
        exact neg_of_mul_neg_right hlt htP.le
      have hmove := crossing_changes_outgoing hirr hcr hC0 hF hr hoff hneg
      have h := support_pairing hirr hcr hF (cluster_labels hC0 hkC) ha hmove
      have hf := identity_partner_self hirr hcr hD a haD k (hkD hk)
      rw [Glue.geometricRepresentation_one_apply, Glue.geometricForm_comm] at hf
      rw [← hf, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
      have hle := nonneg_of_mul_nonneg_right
        (show 0 ≤ 2 * G r (L k) * G r (L a) by linarith only [h]) (by positivity)
      rw [coeff_wall_pair hr hoff l _ hl] at hle
      exact nonneg_of_mul_nonneg_left hle hp
    have qpos (z g : V) (hz : z ∈ aPos cs) (he : early z) (hg : IsG χ C0 z g)
        (hle : ∀ b ∈ C0, col χ b ≤ col χ z → 0 ≤ l b) : 0 ≤ G (Q z g) (L a) := by
      rw [hl, sum_pairing]
      apply Finset.sum_nonneg
      intro b hb
      have ht : col χ z < χ.order := lt_of_le_of_lt he hA
      rw [qtest hC0 hz ht hg b hb]
      split_ifs with h
      · exact mul_nonneg (hle b hb h) ((rsign z b hz (cluster_labels hC0 hb) ht).1 h)
      · rw [mul_zero]
    have lpos : ∀ b ∈ C0, early b → 0 ≤ l b := by
      suffices H : ∀ n : ℕ, ∀ b ∈ C0, col χ b < n → early b → 0 ≤ l b from
        fun b hb he => H _ b hb (Nat.lt_succ_self _) he
      intro n
      induction n with
      | zero => intro b hb h; omega
      | succ n ih =>
        intro b hb hbn he
        by_cases hk : b ∈ Kset χ C0
        · exact ksign b hk he
        obtain ⟨E, hE, _, _, r, hr, hoff, hrb, d, hd, hdb, hpos, hgd⟩ := incoming hC0 hg0 hb hk he
        have hda : col χ d < col χ a := lt_of_lt_of_le hdb he
        have hdp := cluster_labels hE hd
        have hq := qpos d _ hdp hda.le hgd (fun z hz hzd =>
          ih z hz (by omega) (le_trans hzd hda.le))
        have hm := (rsign d a hdp ha (by omega)).2 hda
        have e : Q d (L d - (2 * G r (L d)) • r) = R d - (2 * G r (L d)) • r := by
          unfold Q R
          abel
        rw [e, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at hq
        have hle := nonpos_of_mul_nonpos_right
          (show 2 * G r (L d) * G r (L a) ≤ 0 by linarith only [hq, hm]) (by positivity)
        rw [coeff_wall_pair (wall_symm hE hC0 hr) hoff l _ hl] at hle
        exact le_of_not_gt fun hn => not_lt_of_ge hle (mul_pos_of_neg_of_neg hn hrb)
    have hqle : G (Q a g0) (L a) ≤ 0 := by
      rw [hde, Glue.geometricForm_comm, map_sum]
      apply Finset.sum_nonpos
      intro b hb
      obtain ⟨hb, he⟩ := Finset.mem_filter.mp hb
      rw [map_smul, smul_eq_mul, Glue.geometricForm_comm]
      apply mul_nonpos_of_nonneg_of_nonpos (xearly b hb he)
      have hbp := cluster_labels hC0 hb
      have ht : col χ b < χ.order := lt_of_le_of_lt he hA
      rcases lt_or_eq_of_le (show col χ b ≤ col χ a from he) with h | h
      · exact (rsign b a hbp ha ht).2 h
      have hne : b ≠ a := fun h => hnot (h ▸ hb)
      rw [(rot b hbp ht).2, zero_pairing_for_compat hirr hbp ha h.le
        (compat_of_near hirr hbp ha hne h.le (by omega))]
    have xzero (b : V) (hb : b ∈ C0) (he : early b) (hk : b ∉ Kset χ C0) : x b = 0 := by
      by_contra hn
      have hxb := lt_of_le_of_ne (xearly b hb he) (Ne.symm hn)
      have hbP := cluster_labels hC0 hb
      have ht : col χ b < χ.order := lt_of_le_of_lt he hA
      have hdiag : 0 < G (R b) (L b) := by
        have hne : R b ≠ 0 := by
          rw [(rot b hbP ht).2]
          exact Glue.root_ne_zero cs (Glue.geometricRepresentation_mem_roots cs _
            (F44.Vert.mem_roots_of_mem_aPos cs hbP))
        have hp := Glue.geometricForm_pos cs _ hne
        simp only [R, map_sub, LinearMap.sub_apply, Glue.geometricForm_geometricRepresentation,
          Glue.geometricForm_comm (σ T (L b)) (L b)] at hp ⊢
        linarith only [hp]
      have hq : 0 < G (Q a g0) (L b) := by
        rw [hde, Glue.geometricForm_comm, map_sum]
        apply Finset.sum_pos'
        · intro z hz
          obtain ⟨hz, hez⟩ := Finset.mem_filter.mp hz
          rw [map_smul, smul_eq_mul, Glue.geometricForm_comm]
          apply mul_nonneg (xearly z hz hez)
          have hzp := cluster_labels hC0 hz
          have hzt : col χ z < χ.order := lt_of_le_of_lt hez hA
          rcases le_or_gt (col χ b) (col χ z) with h | h
          · exact (rsign z b hzp hbP hzt).1 h
          have hc := ((F16.CpfApi.mem_gammaC_iff χ C0).mp
            (HXP6S3Aux.mem_clusters_iff.mp hC0).1).2 z hz b hb (by intro e; subst z; omega)
          rw [(rot z hzp hzt).2, zero_pairing_for_compat hirr hzp hbP h.le hc]
        · refine ⟨b, Finset.mem_filter.mpr ⟨hb, he⟩, ?_⟩
          rw [map_smul, smul_eq_mul, Glue.geometricForm_comm]
          exact mul_pos hxb hdiag
      have hlb : l b = 0 := by
        apply le_antisymm _ (lpos b hb he)
        by_contra! h
        apply not_lt_of_ge hqle
        rw [hl, sum_pairing]
        apply Finset.sum_pos' _ ⟨b, hb, mul_pos h hq⟩
        intro z hz
        rw [qtest hC0 ha hA hg0 z hz]
        split_ifs with hz'
        · exact mul_nonneg (lpos z hz hz') ((rsign a z ha (cluster_labels hC0 hz) hA).1 hz')
        · rw [mul_zero]
      obtain ⟨E, hE, _, hg, r, hr, hoff, hrb, d, hd, hdb, hpos, hgd⟩ := incoming hC0 hg0 hb hk he
      have hra := coeff_wall_pair (wall_symm hE hC0 hr) hoff l _ hl
      rw [hlb, zero_mul] at hra
      have hda : col χ d < col χ a := lt_of_lt_of_le hdb he
      have hdp := cluster_labels hE hd
      have hq' := qpos d _ hdp hda.le hgd (fun z hz hzd => lpos z hz (le_trans hzd hda.le))
      have e : Q d (L d - (2 * G r (L d)) • r) = R d - (2 * G r (L d)) • r := by
        unfold Q R
        abel
      rw [e, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hra,
        mul_zero, sub_zero] at hq'
      have hub : G (L d - (2 * G r (L d)) • r) g0 ≤ G (L d) (L a) := by
        by_cases hsep : col χ d + 2 ≤ col χ a
        · have h := (P6GRAM.unitProof_P6GRAM B W M cs hirr hcr χ C0 hC0 d hdp a ha
            hsep (by omega) _ _ hgd hg0).2
          rw [(rot d hdp (by omega)).1] at h
          unfold R at hq'
          rw [map_sub, LinearMap.sub_apply] at hq'
          exact h.trans (sub_nonneg.mp hq')
        have hc := compat_of_near hirr hdp ha (by intro h; subst d; omega) hda.le (by omega)
        have hface : ({d, a} : Finset V) ∈ gammaC χ := by
          apply (F16.CpfApi.mem_gammaC_iff χ _).mpr
          constructor
          · intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hdp
            · exact ha
          · intro z hz t ht hzt
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz ht
            rcases hz with hz | hz <;> rcases ht with ht | ht
            · exact (hzt (hz.trans ht.symm)).elim
            · simpa [hz, ht] using hc
            · simpa [hz, ht] using ((F49.compat_c1 cs χ).1 d hdp a ha).mp hc
            · exact (hzt (hz.trans ht.symm)).elim
        obtain ⟨F, hF, hs⟩ := extend_face hface
        obtain ⟨w', hw'⟩ := HXP6S3Aux.partner_exists hirr hC0 hF
        rw [g_unique hirr hC0 hgd (fun z hz => hw' z hz d (hs (by simp))),
          g_unique hirr hC0 hg0 (fun z hz => hw' z hz a (hs (by simp))),
          Glue.geometricForm_geometricRepresentation]
      rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hg d hd,
        beta, ite_eq_right (by omega), Glue.geometricForm_comm (L a),
        coeff_wall_pair (wall_symm hE hC0 hr) hoff x _ hx] at hub
      linarith only [hub, mul_neg_of_pos_of_neg (show 0 < 2 * G r (L d) by positivity)
        (mul_neg_of_pos_of_neg hxb hrb)]
    let S := (Kset χ C0).filter early
    have hSC : S ⊆ C0 := fun k hk => (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1
    have hSK : S ⊆ Kset χ C0 := Finset.filter_subset _ _
    have hqr : Q a g0 = ∑ k ∈ S, x k • R k := by
      rw [hde]
      symm
      apply Finset.sum_subset
      · exact fun k hk => Finset.mem_filter.mpr ⟨hSC hk, (Finset.mem_filter.mp hk).2⟩
      · intro z hz hn
        obtain ⟨hz, he⟩ := Finset.mem_filter.mp hz
        rw [xzero z hz he (fun hk => hn (Finset.mem_filter.mpr ⟨hk, he⟩)), zero_smul]
    have test (b : V) (hb : b ∈ X) (he : early b) :
        ∃ H : V, (∀ z ∈ C0, G (L z) H = beta χ z b) ∧ G g0 H ≤ G (L a) (L b) := by
      have hbp := cluster_labels hX hb
      unfold early at he
      by_cases hsmall : col χ b < 2
      · refine ⟨L b, fun z _ => ?_, ?_⟩
        · rw [beta, ite_eq_right (by omega)]
        · have h := support_pairing hirr hcr hC0 ha hbp hg0
          rwa [beta, ite_eq_right (by omega)] at h
      let n := col χ b - 2
      have hn : n + 2 = col χ b := by unfold n; omega
      have hlev := F72.Rot.levelsL1_of cs hirr χ
      have hbl := (column_data (χ := χ) hirr hbp).2
      have him := hlev.2.2 n (by omega)
      rw [hn, Nat.mod_eq_of_lt (by omega : col χ b < χ.order + 2)] at him
      rw [← him] at hbl
      obtain ⟨t, htl, htb⟩ := hbl
      have htp := hlev.1 n (by omega) htl
      have htc := HXP6S3Aux.col_eq_at_level hirr (show n ≤ χ.order + 1 by omega) htl
      have hrot : σ T (L t) = L b := by rw [← (rot t htp (by omega)).1, htb]
      obtain ⟨H, hH⟩ := exists_g hirr hC0 htp
      refine ⟨H, ?_, ?_⟩
      · intro z hz
        rw [hH z hz, beta, beta]
        by_cases h : col χ t + 2 ≤ col χ z
        · rw [ite_eq_left h, ite_eq_right (by omega), htb, Glue.geometricForm_comm]
        rw [ite_eq_right h]
        by_cases h' : col χ z + 2 ≤ col χ b
        · rw [ite_eq_left h', (rot z (cluster_labels hC0 hz) (by omega)).1,
            ← hrot, Glue.geometricForm_geometricRepresentation, Glue.geometricForm_comm]
        rw [ite_eq_right h']
        have hzp := cluster_labels hC0 hz
        have hc := compat_of_near hirr htp hzp (by intro e; subst z; omega)
          (by omega : col χ t ≤ col χ z) (by omega)
        have ho : G (R t) (L z) = 0 := by
          rw [(rot t htp (by omega)).2]
          exact zero_pairing_for_compat hirr htp hzp (by omega) hc
        unfold R at ho
        rw [map_sub, LinearMap.sub_apply, hrot] at ho
        rw [Glue.geometricForm_comm (L z)]
        exact sub_eq_zero.mp ho
      · have h := (P6GRAM.unitProof_P6GRAM B W M cs hirr hcr χ C0 hC0 t htp a ha
          (by omega) (by omega) H g0 hH hg0).2
        rw [htb, Glue.geometricForm_comm H, Glue.geometricForm_comm (L b)] at h
        exact h
    let Z := σ v (L a) - g0 + ∑ k ∈ S, x k • (L k - σ v (L k))
    have zearly (b : V) (hb : b ∈ X) (he : early b) : 0 ≤ G Z (L b) := by
      obtain ⟨H, hH, hupp⟩ := test b hb he
      have hh : G (L b - H) g0 =
          ∑ k ∈ S, x k * G (L b) (L k - σ v (L k)) := by
        rw [hx, sum_pairing]
        calc
          _ = ∑ k ∈ S, x k * G (L b - H) (L k) := by
            symm
            apply Finset.sum_subset hSC
            intro k hk hn
            by_cases he' : early k
            · rw [xzero k hk he' (fun h => hn (Finset.mem_filter.mpr ⟨h, he'⟩)), zero_mul]
            · unfold early at he' he
              rw [map_sub, LinearMap.sub_apply, Glue.geometricForm_comm H, hH k hk, beta,
                ite_eq_right (by omega), Glue.geometricForm_comm (L b), sub_self, mul_zero]
          _ = _ := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [map_sub, LinearMap.sub_apply, map_sub, Glue.geometricForm_comm H, hH k (hSC hk),
              hv b hb k (hkD (hSK hk))]
      unfold Z
      rw [Glue.geometricForm_comm, map_add, map_sub, hgX b hb, beta,
        ite_eq_right (by unfold early at he; omega), map_sum]
      simp only [map_smul, smul_eq_mul]
      rw [← hh, map_sub, LinearMap.sub_apply, Glue.geometricForm_comm H]
      linarith only [hupp]
    have zlate (b : V) (hb : b ∈ X) (he : ¬ early b) : G Z (L b) = 0 := by
      have e : Z = Q a (σ v (L a)) - ∑ k ∈ S, x k • Q k (σ v (L k)) := by
        have eq : σ v (L a) - g0 = Q a (σ v (L a)) - Q a g0 := by
          unfold Q
          abel
        unfold Z
        rw [eq, hqr]
        have hsum' : (∑ k ∈ S, x k • (L k - σ v (L k))) =
            (∑ k ∈ S, x k • R k) - ∑ k ∈ S, x k • Q k (σ v (L k)) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro k hk
          rw [← smul_sub]
          unfold R Q
          rw [sub_sub_sub_cancel_right]
        rw [hsum']
        abel
      rw [e, map_sub, LinearMap.sub_apply, qtest hX ha hA hgX b hb,
        ite_eq_right he, Glue.geometricForm_comm, map_sum]
      suffices h : (∑ k ∈ S, G (L b) (x k • Q k (σ v (L k)))) = 0 by rw [h, sub_zero]
      apply Finset.sum_eq_zero
      intro k hk
      have he' : early k := (Finset.mem_filter.mp hk).2
      have hkP := cluster_labels hC0 (hSC hk)
      have hkG : IsG χ X k (σ v (L k)) := fun z hz => hv z hz k (hkD (hSK hk))
      unfold early at he he'
      rw [map_smul, smul_eq_mul, Glue.geometricForm_comm, qtest hX hkP (by omega) hkG b hb,
        ite_eq_right (by omega), mul_zero]
    have zi : 0 ≤ Z i := by
      obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights cs
      obtain ⟨c, hc⟩ := cluster_expansion hirr hX (ω i)
      rw [← F44.Orth.form_weight hω, hc, sum_pairing]
      apply Finset.sum_nonneg
      intro b hb
      by_cases he : early b
      · obtain ⟨E, _, r, hr, hoff, hp⟩ := K_wall χ (hXE b hb he)
        have ht := coeff_wall_pair hr hoff c (ω i) hc
        rw [F44.Orth.form_weight hω] at ht
        have hci : 0 ≤ c b := nonneg_of_mul_nonneg_left (ht ▸ hr.2.2.1.2 i) hp
        exact mul_nonneg hci (zearly b hb he)
      · rw [zlate b hb he, mul_zero]
    have hle : ∑ k ∈ S, x k * (L k i - σ v (L k) i) ≤
        ∑ k ∈ Kset χ C0, x k * (L k i - σ v (L k) i) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hSK
      intro k hk _
      exact mul_nonneg (hcoeff k hk) (sub_nonneg.mpr (g_le_label hirr hcr hX
        (cluster_labels hD (hkD hk)) (fun z hz => hv z hz k (hkD hk)) i))
    simp only [Z, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib] at zi hle
    simp only [p, y, map_sub, map_sum, map_smul, Finsupp.sub_apply, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul]
    linarith only [zi, hle]
  · simp only [p, y, map_sub, map_sum, map_smul, Finsupp.sub_apply,
      Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    exact sub_le_sub (le_of_not_gt hdrop) hsum

end HXP6DOMAux

theorem P6DOM.unitProof_P6DOM : P6DOM.UNIT_P6DOM := by
  constructor
  · unfold P6DOM.DOM53
    classical
    intro B W _ _ M _ _ cs hirr hcr χ C0 hC0 a ha hnot hac
    obtain ⟨gBase, hgBase⟩ := HXP6DOMAux.exists_g hirr hC0 ha
    obtain ⟨x, hx⟩ := HXP6DOMAux.cluster_expansion hirr hC0 gBase
    have hcoeff := HXP6DOMAux.dominance_coefficients hirr hcr hC0 ha
      (by convert hac using 1; ext b; simp only [Finset.mem_insert]) hgBase x hx
    refine ⟨x, hcoeff, ?_, ?_⟩
    · intro g0 hg0 y hy k hk
      obtain ⟨D, _, r, hr, hoff, hpos⟩ := HXP6DOMAux.K_wall χ hk
      have he := HXP6DOMAux.g_unique hirr hC0 hg0 hgBase
      have h1 := HXP6DOMAux.coeff_wall_pair hr hoff x gBase hx
      have h2 := HXP6DOMAux.coeff_wall_pair hr hoff y g0 hy
      rw [he, h1] at h2
      exact le_of_eq (mul_right_cancel₀ hpos.ne' h2)
    · intro C hC g g0 hg hg0 h hh i
      have he := HXP6DOMAux.g_unique hirr hC0 hg0 hgBase
      rw [he]
      simp only [Finsupp.sub_apply]
      by_cases hbelow : Relation.ReflTransGen (fun X Y =>
        X ∈ P6V.clusters χ ∧ Y ∈ P6V.clusters χ ∧ P6LF.flipLT χ X Y) C C0
      · have hcomp := HXP6DOMAux.mono_g_order hirr hcr hC hbelow ha hg hgBase i
        have hsum : 0 ≤ ∑ k ∈ P6DOM.Kset χ C0, x k * ((P6V.lpt χ k) i - (h k) i) := by
          apply Finset.sum_nonneg
          intro k hk
          have hkA := HXP6DOMAux.cluster_labels hC0 (Finset.mem_filter.mp hk).1
          exact mul_nonneg (hcoeff k hk)
            (sub_nonneg.mpr (HXP6DOMAux.g_le_label hirr hcr hC hkA (hh k hk) i))
        linarith
      · by_cases hflip : P6LF.flipLT χ C0 C
        · have hw := HXP6DOMAux.dominance_across_flip hirr hcr hC0 hC hflip
            (by convert hac using 1; ext k; simp only [Finset.mem_insert])
            hgBase hg x hx h hh i
          linarith
        · obtain ⟨D, hD, hsub⟩ := HXP6DOMAux.extend_face hac
          have haD := hsub (Finset.mem_insert_self a _)
          have hkD : P6DOM.Kset χ C0 ⊆ D := fun k hk => hsub (Finset.mem_insert_of_mem hk)
          obtain ⟨v, hv⟩ := HXP6S3Aux.partner_exists hirr hC hD
          let σ := F16.CoxeterSystem.geometricRepresentation cs
          have hcomp := HXP6DOMAux.residual_comparison hirr hcr hC0 hD ha hnot haD hkD
            hgBase x hx hcoeff i hC hv
          have heq : σ v (P6V.lpt χ a - ∑ k ∈ P6DOM.Kset χ C0, x k • P6V.lpt χ k) =
              g - ∑ k ∈ P6DOM.Kset χ C0, x k • h k := by
            have he1 := HXP6DOMAux.g_unique hirr hC hg (fun b hb => hv b hb a haD)
            rw [map_sub, he1, map_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro k hk
            rw [map_smul, HXP6DOMAux.g_unique hirr hC (hh k hk) (fun b hb => hv b hb k (hkD hk))]
          rw [heq] at hcomp
          simp only [Finsupp.sub_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at hcomp
          simp only [mul_sub, Finset.sum_sub_distrib]
          linarith only [hcomp]
  · exact HXP6DOMAux.order
