/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P6ju
public import Library.Steps.P6s3
public import Library.Steps.P6bnd
public import Library.Steps.P6c44
public import Library.StepsL3s.Ordf

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P6SQI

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

/-- **Proposition 5.1, first clause**: the signed quotient identity on the link of `K(C₀)`. -/
def UNIT_P6SQI : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → P6V.IsCryst M → ∀ (χ : Bicolouring cs), ∀ C0 ∈ P6V.clusters χ,
      ∃ star : (B →₀ ℝ) → (B →₀ ℝ),
        Set.BijOn star (linkVerts χ (Kset χ C0) : Set (B →₀ ℝ)) (linkVerts χ (Kset χ C0) : Set (B →₀ ℝ)) ∧
        (∀ t : Finset (B →₀ ℝ), t ⊆ linkVerts χ (Kset χ C0) →
          (t ∪ Kset χ C0 ∈ F16.gammaC χ ↔ t.image star ∪ Kset χ C0 ∈ F16.gammaC χ)) ∧
        (∀ a ∈ linkVerts χ (Kset χ C0), ∀ g : B →₀ ℝ, IsG χ C0 a g →
          P6V.lpt χ (star a) - (if a ∈ C0 then (-1 : ℝ) else 1) • g ∈
            Submodule.span ℝ ((fun k => P6V.lpt χ k) '' (Kset χ C0 : Set (B →₀ ℝ))))

end P6SQI

namespace HXP6SQIAux

open F16 P6V P6SQI Classical

variable {B W : Type} [Fintype B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "V" => B →₀ ℝ
local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

private theorem cluster_of_face_card {D : Finset V} (hD : D ∈ gammaC χ)
    (hcard : D.card = Fintype.card B) : D ∈ clusters χ := by
  apply HXP6S3Aux.mem_clusters_iff.mpr
  refine ⟨hD, fun E hE hDE => Finset.eq_of_subset_of_card_le hDE ?_⟩
  rw [hcard]
  exact (F60.gamma_pure cs χ E hE).1

theorem extend_face_to_cluster {F : Finset V} (hF : F ∈ gammaC χ) :
    ∃ D ∈ clusters χ, F ⊆ D := by
  obtain ⟨D, hD, hFD, hcard⟩ := (F60.gamma_pure cs χ F hF).2
  exact ⟨D, cluster_of_face_card hD hcard, hFD⟩

theorem linkVerts_iff {K : Finset V} {a : V} :
    a ∈ linkVerts χ K ↔ a ∉ K ∧ insert a K ∈ gammaC χ := by
  simp only [linkVerts, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨((CpfApi.mem_gammaC_iff χ _).mp h.2).1
    (Finset.mem_insert_self a K), h⟩⟩

theorem linkVerts_eq_empty_of_cluster {K : Finset V} (hK : K ∈ clusters χ) :
    linkVerts χ K = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨han, haf⟩ := linkVerts_iff.mp ha
  have h := (HXP6S3Aux.mem_clusters_iff.mp hK).2 (insert a K) haf
    (fun _ hk => Finset.mem_insert_of_mem hk)
  exact han (h ▸ Finset.mem_insert_self a K)

theorem linkVerts_empty_eq_aPos : linkVerts χ ∅ = aPos cs := by
  classical
  ext a
  constructor
  · intro ha
    exact ((CpfApi.mem_gammaC_iff χ _).mp (linkVerts_iff.mp ha).2).1 (Finset.mem_insert_self _ _)
  · intro ha
    apply linkVerts_iff.mpr
    refine ⟨by simp, (CpfApi.mem_gammaC_iff χ _).mpr ⟨?_, ?_⟩⟩
    · simpa only [Finset.insert_empty, Finset.singleton_subset_iff] using ha
    · simp

private theorem alternate_cluster_at_vertex {C : Finset V} (hC : C ∈ clusters χ)
    {a : V} (ha : a ∈ C) : ∃ D ∈ clusters χ, C.erase a ⊆ D ∧ a ∉ D := by
  classical
  have hCf := (HXP6S3Aux.mem_clusters_iff.mp hC).1
  let F := C.erase a
  have hF := (CpfApi.gammaC_isComplex cs χ).2 C hCf F (Finset.erase_subset a C)
  have hcard := HXP6S3Aux.card_of_mem_clusters hC
  have hFc : F.card + 1 = Fintype.card B := by
    dsimp only [F]
    have := Finset.card_erase_of_mem ha
    have := Finset.card_pos.mpr ⟨a, ha⟩
    omega
  let T := (gammaC χ).filter (fun D => F ⊆ D ∧ D.card = Fintype.card B)
  have hTc : T.card = 2 := F60.gamma_ridge2 cs χ F hF hFc
  have hCT : C ∈ T := Finset.mem_filter.mpr ⟨hCf, Finset.erase_subset a C, hcard⟩
  have hex : (T.erase C).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hCT, hTc]
    decide
  obtain ⟨D, hD⟩ := hex
  obtain ⟨hDC, hDT⟩ := Finset.mem_erase.mp hD
  obtain ⟨hDf, hFD, hDc⟩ := Finset.mem_filter.mp hDT
  refine ⟨D, cluster_of_face_card hDf hDc, hFD, fun haD => hDC ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le _ (by rw [hcard, hDc])
  intro b hb
  by_cases hba : b = a
  · simpa only [hba] using haD
  · exact hFD (Finset.mem_erase.mpr ⟨hba, hb⟩)

theorem beta_eq_pairing_on_face (hirr : IsIrreducible M) {F : Finset V}
    (hF : F ∈ gammaC χ) {a b : V} (ha : a ∈ F) (hb : b ∈ F) :
    beta χ a b = G (lpt χ b) (lpt χ a) := by
  classical
  by_cases hgap : col χ a + 2 ≤ col χ b
  · obtain ⟨D, hD, hFD⟩ := extend_face_to_cluster hF
    have haPos := ((CpfApi.mem_gammaC_iff χ F).mp hF).1 ha
    have hbPos := ((CpfApi.mem_gammaC_iff χ F).mp hF).1 hb
    obtain ⟨hp, hap⟩ := HXT41.levIdx_spec cs hirr χ haPos
    obtain ⟨hq, hbq⟩ := HXT41.levIdx_spec cs hirr χ hbPos
    have hne : b ≠ a := by
      intro heq
      rw [heq] at hgap
      omega
    rw [beta, ite_eq_left hgap]
    rw [HXP6S3Aux.col_eq_at_level hirr hp hap, HXP6S3Aux.col_eq_at_level hirr hq hbq] at hgap
    have hz := HXT62.cluster_pairwise cs hirr χ D (HXP6S3Aux.mem_clusters_iff.mp hD)
      b a (hFD hb) (hFD ha) hne _ _ hq (by omega) hbq hap
    have hrot := HXT42.rphi_eq_cox cs hirr χ (hgap.trans hq) hap
    have hdiff : σ (χ.prod true * χ.prod false) (xv χ a) = xv χ a - a := by
      calc
        _ = xv χ a - (xv χ a - σ (χ.prod true * χ.prod false) (xv χ a)) :=
          (sub_sub_cancel _ _).symm
        _ = _ := by rw [F44.Bridge.xv_sub]
    simp only [lpt, Glue.geometricForm_geometricRepresentation]
    rw [Glue.geometricForm_comm (xv χ (Rphi χ a)), hrot, F44.Orth.xv_cox, hdiff, map_sub, hz, sub_zero]
  · rw [beta, ite_eq_right hgap, Glue.geometricForm_comm]

theorem isG_eq_lpt_on_cluster (hirr : IsIrreducible M) {C : Finset V}
    (hC : C ∈ clusters χ) {a g : V} (ha : a ∈ C) (hg : IsG χ C a g) : g = lpt χ a := by
  classical
  apply HXP6JUAux.eq_of_cluster_pairings hirr hC
  intro b hb
  exact (hg b hb).trans
    (beta_eq_pairing_on_face hirr (HXP6S3Aux.mem_clusters_iff.mp hC).1 ha hb)

theorem partner_fixes_shared_span (hirr : IsIrreducible M) {C D K : Finset V}
    (hC : C ∈ clusters χ) (hKC : K ⊆ C) (hKD : K ⊆ D) {ρ : W}
    (hρ : Partner χ C D ρ) {v : V}
    (hv : v ∈ Submodule.span ℝ (lpt χ '' (K : Set V))) : σ ρ v = v := by
  have hle : Submodule.span ℝ (lpt χ '' (K : Set V)) ≤
      LinearMap.ker (σ ρ - LinearMap.id) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, hk, rfl⟩
    have heq := isG_eq_lpt_on_cluster hirr hC (hKC hk)
      (fun b hb => hρ b hb k (hKD hk))
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr heq)
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hle hv))

theorem exists_isG_in_link (hirr : IsIrreducible M) {C K : Finset V}
    (hC : C ∈ clusters χ) (hKC : K ⊆ C) {a : V} (ha : a ∈ linkVerts χ K) :
    ∃ ρ : W, IsG χ C a (σ ρ (lpt χ a)) ∧
      ∀ v ∈ Submodule.span ℝ (lpt χ '' (K : Set V)), σ ρ v = v := by
  classical
  obtain ⟨D, hD, hsub⟩ := extend_face_to_cluster (linkVerts_iff.mp ha).2
  have haD := hsub (Finset.mem_insert_self a K)
  have hKD : K ⊆ D := fun k hk => hsub (Finset.mem_insert_of_mem hk)
  obtain ⟨ρ, hρ⟩ := HXP6S3Aux.partner_exists hirr hC hD
  exact ⟨ρ, fun b hb => hρ b hb a haD,
    fun _ hv => partner_fixes_shared_span hirr hC hKC hKD hρ hv⟩

theorem eq_of_positive_proportional_link_classes (hirr : IsIrreducible M) {K : Finset V}
    {a b : V} (ha : a ∈ linkVerts χ K) (hb : b ∈ linkVerts χ K) {t : ℝ} (ht : 0 < t)
    (h : lpt χ a - t • lpt χ b ∈ Submodule.span ℝ (lpt χ '' (K : Set V))) : a = b := by
  classical
  by_contra hab
  obtain ⟨haK, haF⟩ := linkVerts_iff.mp ha
  obtain ⟨_, hbF⟩ := linkVerts_iff.mp hb
  obtain ⟨A, hA, hKA⟩ := extend_face_to_cluster haF
  obtain ⟨D, hD, hKD⟩ := extend_face_to_cluster hbF
  obtain ⟨E, hE, hKE, haE⟩ : ∃ E ∈ clusters χ, insert b K ⊆ E ∧ a ∉ E := by
    by_cases haD : a ∈ D
    · obtain ⟨E, hE, hDE, haE⟩ := alternate_cluster_at_vertex hD haD
      refine ⟨E, hE, fun c hc => hDE (Finset.mem_erase.mpr ⟨?_, hKD hc⟩), haE⟩
      rintro rfl
      rcases Finset.mem_insert.mp hc with he | hk
      · exact hab he
      · exact haK hk
    · exact ⟨D, hD, hKD, haD⟩
  let Q : F18.CoxFactor :=
    @F18.CoxFactor.mk B inferInstance inferInstance M W inferInstance inferInstance cs χ hirr
  obtain ⟨p, support, hp⟩ := HXORDFAux.support_points Q
  let A' : {F : Finset V // F ∈ gammaC χ} := ⟨A, (HXP6S3Aux.mem_clusters_iff.mp hA).1⟩
  let E' : {F : Finset V // F ∈ gammaC χ} := ⟨E, (HXP6S3Aux.mem_clusters_iff.mp hE).1⟩
  have hs (F : {F : Finset V // F ∈ gammaC χ}) (c : V) (hc : c ∈ aPos cs) :
      (c ∈ F.val → G (p F) (lpt χ c) = support c) ∧
        (c ∉ F.val → G (p F) (lpt χ c) < support c) := hp F c hc
  have label {c : V} (hc : c ∈ linkVerts χ K) : c ∈ aPos cs :=
    ((CpfApi.mem_gammaC_iff χ _).mp (linkVerts_iff.mp hc).2).1 (Finset.mem_insert_self _ _)
  have hbE := (hs E' b (label hb)).1 (hKE (Finset.mem_insert_self _ _))
  have hpos : 0 < G (p A' - p E') (lpt χ a) := by
    rw [map_sub, LinearMap.sub_apply, (hs A' a (label ha)).1 (hKA (Finset.mem_insert_self _ _))]
    exact sub_pos.mpr ((hs E' a (label ha)).2 haE)
  have hnonpos : G (p A' - p E') (lpt χ b) ≤ 0 := by
    rw [map_sub, LinearMap.sub_apply, hbE]
    apply sub_nonpos.mpr
    by_cases hbA : b ∈ A
    · exact le_of_eq ((hs A' b (label hb)).1 hbA)
    · exact le_of_lt ((hs A' b (label hb)).2 hbA)
  have hker : Submodule.span ℝ (lpt χ '' (K : Set V)) ≤ LinearMap.ker (G (p A' - p E')) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, hk, rfl⟩
    have hkA := hKA (Finset.mem_insert_of_mem hk)
    have hkE := hKE (Finset.mem_insert_of_mem hk)
    have hkPos := ((CpfApi.mem_gammaC_iff χ A).mp A'.property).1 hkA
    apply LinearMap.mem_ker.mpr
    rw [map_sub, LinearMap.sub_apply, (hs A' k hkPos).1 hkA, (hs E' k hkPos).1 hkE, sub_self]
  have hz := LinearMap.mem_ker.mp (hker h)
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hz
  exact (not_lt_of_ge (hz.trans_le (mul_nonpos_of_nonneg_of_nonpos ht.le hnonpos))) hpos

private theorem exists_positive_normal_at_vertex {C : Finset V} (hC : C ∈ clusters χ)
    {a : V} (ha : a ∈ C) :
    ∃ D ∈ clusters χ, ∃ r, IsWall χ C D r ∧ a ∉ D ∧ G r (lpt χ a) ≠ 0 ∧
      ∀ b ∈ C.erase a, G r (lpt χ b) = 0 := by
  classical
  have hCf := (HXP6S3Aux.mem_clusters_iff.mp hC).1
  have hCc := HXP6S3Aux.card_of_mem_clusters hC
  obtain ⟨D, hD, hCD, haD⟩ := alternate_cluster_at_vertex hC ha
  have hinter : C ∩ D = C.erase a := by
    ext b
    rw [Finset.mem_inter, Finset.mem_erase]
    exact ⟨fun h => ⟨fun he => haD (he ▸ h.2), h.1⟩,
      fun h => ⟨h.2, hCD (Finset.mem_erase.mpr h)⟩⟩
  have hc : (C ∩ D).card + 1 = C.card := by
    rw [hinter, Finset.card_erase_of_mem ha]
    have := Finset.card_pos.mpr ⟨a, ha⟩
    omega
  have hne : C ≠ D := fun h => haD (h ▸ ha)
  have hstab := F60.cluster_stab cs χ C hCf hCc
  obtain ⟨s, hs, hfix⟩ := hstab.2 a ha
  obtain ⟨w, i, rfl⟩ := hs
  let u := σ w (simpleRoot i)
  let s := w * cs.simple i * w⁻¹
  have hu : u ∈ roots cs := ⟨w, i, rfl⟩
  have hune : u ≠ 0 := by
    intro he
    have h := F48.RootApi.geometricForm_root_self cs hu
    simp [he] at h
  have fix_iff (b : V) : σ s (xv χ b) = xv χ b ↔ G u (xv χ b) = 0 := by
    dsimp only [s]
    rw [Glue.geometricRepresentation_conj_apply]
    change (_ - (2 * G u (xv χ b)) • u = _) ↔ _
    rw [sub_eq_self, smul_eq_zero, or_iff_left hune, mul_eq_zero, or_iff_right (by norm_num)]
  have hz (b : V) (hb : b ∈ C.erase a) : G u (xv χ b) = 0 :=
    (fix_iff b).mp ((hfix s).mpr (Or.inr rfl) b hb)
  have hza : G u (xv χ a) ≠ 0 := by
    intro he
    apply (F60.StabFacAux.isReflection_ne_one cs (t := s) ⟨w, i, rfl⟩)
    apply hstab.1 s
    intro b hb
    apply (fix_iff b).mpr
    by_cases hba : b = a
    · simpa only [hba] using he
    · exact hz b (Finset.mem_erase.mpr ⟨hba, hb⟩)
  let v := σ (χ.prod false) u
  have hv : v ∈ roots cs := Glue.geometricRepresentation_mem_roots cs _ hu
  have hp (b : V) : G v (lpt χ b) = G u (xv χ b) :=
    Glue.geometricForm_geometricRepresentation cs (χ.prod false) u (xv χ b)
  have mk (r : V) (hr : r ∈ positiveRoots cs) (hra : G r (lpt χ a) ≠ 0)
      (hrb : ∀ b ∈ C.erase a, G r (lpt χ b) = 0) :
      IsWall χ C D r ∧ a ∉ D ∧ G r (lpt χ a) ≠ 0 ∧
        ∀ b ∈ C.erase a, G r (lpt χ b) = 0 := by
    refine ⟨⟨hne, hc, hr, fun b hb => ?_⟩, haD, hra, hrb⟩
    rw [Glue.geometricForm_comm]
    exact hrb b (hinter ▸ hb)
  refine ⟨D, hD, ?_⟩
  rcases F73.RootApi.pos_or_neg_mem_positiveRoots cs hv with hvp | hvn
  · exact ⟨v, mk v hvp (by rwa [hp]) (fun b hb => (hp b).trans (hz b hb))⟩
  · refine ⟨-v, mk (-v) hvn ?_ ?_⟩
    · rw [map_neg, LinearMap.neg_apply, hp, neg_ne_zero]
      exact hza
    · intro b hb
      rw [map_neg, LinearMap.neg_apply, hp, hz b hb, neg_zero]

private theorem exists_normal_with_half_pairing (hirr : IsIrreducible M) {C : Finset V}
    (hC : C ∈ clusters χ) {a : V} (ha : a ∈ C) :
    ∃ z ∈ roots cs, G z (lpt χ a) = 1 / 2 ∧ ∀ b ∈ C.erase a, G z (lpt χ b) = 0 := by
  classical
  have hcluster := HXP6S3Aux.mem_clusters_iff.mp hC
  have hsub := ((CpfApi.mem_gammaC_iff χ C).mp hcluster.1).1
  have hmem (b : V) := F48.JvList.mem_jvList cs χ (F72.Rot.levelsL1_of cs hirr χ) hsub b
  obtain ⟨L₁, L₂, he⟩ := List.mem_iff_append.mp ((hmem a).mpr ha)
  have hpair := HXT62.cluster_list_pairwise cs hirr χ C hcluster
  rw [he, List.pairwise_append, List.pairwise_cons] at hpair
  obtain ⟨_, ⟨hbelow, htail⟩, hcross⟩ := hpair
  let P := (L₂.map (rootRefl cs)).prod
  let z := σ (χ.prod false) (σ P⁻¹ a)
  have har := F48.RootApi.mem_roots_of_mem_aPos cs (hsub ha)
  have hr (b : V) (hb : b ∈ L₂) : b ∈ roots cs := by
    apply F48.RootApi.mem_roots_of_mem_aPos cs (hsub ((hmem b).mp ?_))
    rw [he]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hb)
  have hG (b : V) : G z (lpt χ b) = G a (σ P (xv χ b)) := by
    change G (σ (χ.prod false) (σ P⁻¹ a)) (σ (χ.prod false) (xv χ b)) = _
    rw [Glue.geometricForm_geometricRepresentation]
    have h := Glue.geometricForm_geometricRepresentation cs P (σ P⁻¹ a) (xv χ b)
    rw [Glue.geometricRepresentation_apply_inv_apply] at h
    exact h.symm
  refine ⟨z, Glue.geometricRepresentation_mem_roots cs _ (Glue.geometricRepresentation_mem_roots cs _ har),
    ?_, ?_⟩
  · have hPa : σ P (xv χ a) = xv χ a := by
      apply F48.Bw39.prod_fix_of_perp cs L₂ hr
      intro b hb
      rw [Glue.geometricForm_comm]
      exact hbelow b hb
    rw [hG, hPa, Glue.geometricForm_comm, F48.XApi.geometricForm_xv_self cs χ har]
  · intro b hb
    obtain ⟨hba, hbC⟩ := Finset.mem_erase.mp hb
    have hbl : b ∈ L₁ ++ a :: L₂ := he ▸ (hmem b).mpr hbC
    rw [hG]
    rcases List.mem_append.mp hbl with hl | hl
    · have hPb : σ P (xv χ b) = xv χ b := by
        apply F48.Bw39.prod_fix_of_perp cs L₂ hr
        intro c hc
        rw [Glue.geometricForm_comm]
        exact hcross b hl c (List.mem_cons_of_mem _ hc)
      rw [hPb, Glue.geometricForm_comm]
      exact hcross b hl a (by simp)
    · have hl₂ := (List.mem_cons.mp hl).resolve_left hba
      rw [F48.Bw39.fix_xv cs χ L₂ hr htail b hl₂, F48.XApi.geometricForm_cox_xv cs χ a b,
        hbelow b hl₂, neg_zero]

private theorem normal_eq_smul (hirr : IsIrreducible M) {C : Finset V} (hC : C ∈ clusters χ)
    {a r v : V} (_ha : a ∈ C) (hra : G r (lpt χ a) ≠ 0)
    (hr : ∀ b ∈ C.erase a, G r (lpt χ b) = 0)
    (hv : ∀ b ∈ C.erase a, G v (lpt χ b) = 0) :
    v = (G v (lpt χ a) / G r (lpt χ a)) • r := by
  classical
  apply HXP6JUAux.eq_of_cluster_pairings hirr hC
  intro b hb
  rw [Glue.geometricForm_comm (lpt χ b) v, map_smul, smul_eq_mul, Glue.geometricForm_comm (lpt χ b) r]
  by_cases he : b = a
  · subst b
    exact (div_mul_cancel₀ _ hra).symm
  · have hb' := Finset.mem_erase.mpr ⟨he, hb⟩
    rw [hr b hb', hv b hb', mul_zero]

private theorem normal_pairing_sq (hirr : IsIrreducible M) {C : Finset V} (hC : C ∈ clusters χ)
    {a r : V} (ha : a ∈ C) (hr : r ∈ roots cs) (horth : ∀ b ∈ C.erase a, G r (lpt χ b) = 0) :
    G r (lpt χ a) ^ 2 = 1 / 4 := by
  obtain ⟨z, hz, hza, hzb⟩ := exists_normal_with_half_pairing hirr hC ha
  have he := normal_eq_smul hirr hC ha (show G z (lpt χ a) ≠ 0 by rw [hza]; norm_num) hzb horth
  have hf : G r r = G z z := (F48.RootApi.geometricForm_root_self cs hr).trans
    (F48.RootApi.geometricForm_root_self cs hz).symm
  conv_lhs at hf => rw [he]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, F48.RootApi.geometricForm_root_self cs hz, hza] at hf
  nlinarith only [hf]

private theorem incompatible_exchange {C D : Finset V}
    (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) {a b : V} (ha : a ∈ C)
    (haD : a ∉ D) (hcommon : C.erase a = D.erase b) : ¬ Compat χ a b := by
  classical
  intro hab
  have hCf := (HXP6S3Aux.mem_clusters_iff.mp hC).1
  have hDf := (HXP6S3Aux.mem_clusters_iff.mp hD).1
  obtain ⟨hCpos, hc⟩ := (CpfApi.mem_gammaC_iff χ C).mp hCf
  obtain ⟨hDpos, hd⟩ := (CpfApi.mem_gammaC_iff χ D).mp hDf
  have cross (x y : V) (hx : x ∈ C) (hy : y ∈ D) (hne : x ≠ y) : Compat χ x y := by
    by_cases hxD : x ∈ D
    · exact hd x hxD y hy hne
    by_cases hyC : y ∈ C
    · exact hc x hx y hyC hne
    have he : x = a := by
      by_contra hn
      have hx' : x ∈ D.erase b := hcommon ▸ Finset.mem_erase.mpr ⟨hn, hx⟩
      exact hxD (Finset.mem_erase.mp hx').2
    have hf : y = b := by
      by_contra hn
      have hy' : y ∈ C.erase a := hcommon.symm ▸ Finset.mem_erase.mpr ⟨hn, hy⟩
      exact hyC (Finset.mem_erase.mp hy').2
    simpa only [he, hf] using hab
  have hU : C ∪ D ∈ gammaC χ := by
    refine (CpfApi.mem_gammaC_iff χ _).mpr ⟨Finset.union_subset hCpos hDpos, ?_⟩
    intro x hx y hy hne
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact hc _ hx _ hy hne
    · exact cross _ _ hx hy hne
    · exact ((F49.compat_c1 cs χ).1 _ (hDpos hx) _ (hCpos hy)).mpr (cross _ _ hy hx hne.symm)
    · exact hd _ hx _ hy hne
  have h := (HXP6S3Aux.mem_clusters_iff.mp hD).2 (C ∪ D) hU Finset.subset_union_right
  exact haD (h.symm ▸ Finset.mem_union_left D ha)

theorem earlier_exchange_reflects_test_vector (hirr : IsIrreducible M) {C D : Finset V}
    (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) {a b r g : V} (ha : a ∈ C) (hb : b ∈ D)
    (haD : a ∉ D) (hcommon : C.erase a = D.erase b)
    (hr : r ∈ positiveRoots cs) (hra : G r (lpt χ a) ≠ 0)
    (horth : ∀ k ∈ C.erase a, G r (lpt χ k) = 0) (hgap : col χ a + 2 ≤ col χ b)
    (hg : IsG χ D a g) :
    g = lpt χ a - (2 * G r (lpt χ a)) • r ∧ 0 < G r (lpt χ a) := by
  classical
  have hCpos := ((CpfApi.mem_gammaC_iff χ C).mp (HXP6S3Aux.mem_clusters_iff.mp hC).1).1
  have hDpos := ((CpfApi.mem_gammaC_iff χ D).mp (HXP6S3Aux.mem_clusters_iff.mp hD).1).1
  have hL := F72.Rot.levelsL1_of cs hirr χ
  obtain ⟨p, ⟨hp, hap⟩, _⟩ := hL.2.1 a (hCpos ha)
  obtain ⟨q, ⟨hq, hbq⟩, _⟩ := hL.2.1 b (hDpos hb)
  have hpg := HXP6S3Aux.col_eq_at_level hirr hp hap
  have hqg := HXP6S3Aux.col_eq_at_level hirr hq hbq
  have hgap' : p + 2 ≤ q := by simpa only [hpg, hqg] using hgap
  have hne : a ≠ b := fun he => haD (he.symm ▸ hb)
  have har := F48.RootApi.mem_roots_of_mem_aPos cs (hCpos ha)
  have hbr := F48.RootApi.mem_roots_of_mem_aPos cs (hDpos hb)
  have hEuler : G (xv χ b) a ≠ 0 := by
    intro he
    by_cases hneg : a = -b
    · rw [hneg, map_neg, F48.XApi.geometricForm_xv_self cs χ hbr] at he
      norm_num at he
    · apply incompatible_exchange hC hD ha haD hcommon
      apply (F48.lemma_edge cs hirr χ hL (F49.compat_c1 cs χ) a b (hCpos ha) (hDpos hb) hne).mpr
      exact (F48.ExApi.exEdge_iff_of_le cs χ hL (by omega : p ≤ q) hq hap hbq).mpr
        ⟨hneg, (F48.ec cs χ a b har hbr hne hneg).mpr he⟩
  have hgneq : g ≠ lpt χ a := by
    intro he
    have h := hg b hb
    rw [he, beta, ite_eq_left hgap] at h
    simp only [lpt, Glue.geometricForm_geometricRepresentation] at h
    rw [Glue.geometricForm_comm (xv χ (Rphi χ a)), HXT42.rphi_eq_cox cs hirr χ (hgap'.trans hq) hap,
      F44.Orth.xv_cox] at h
    apply hEuler
    have hx := congrArg (G (xv χ b)) (F44.Bridge.xv_sub cs χ a)
    simpa only [map_sub, h, sub_self, eq_comm] using hx
  have hKD : C.erase a ⊆ D := by
    rw [hcommon]
    exact Finset.erase_subset b D
  have haL : a ∈ linkVerts χ (C.erase a) := by
    apply linkVerts_iff.mpr
    refine ⟨by simp, ?_⟩
    rw [Finset.insert_erase ha]
    exact (HXP6S3Aux.mem_clusters_iff.mp hC).1
  obtain ⟨ρ, hρ, _⟩ := exists_isG_in_link hirr hD hKD haL
  have hge : g = σ ρ (lpt χ a) := HXP6JUAux.eq_of_cluster_pairings hirr hD
    (fun c hc => (hg c hc).trans (hρ c hc).symm)
  have hnorm : G g g = G (lpt χ a) (lpt χ a) := by
    rw [hge, Glue.geometricForm_geometricRepresentation]
  have hv (k : V) (hk : k ∈ C.erase a) : G (lpt χ a - g) (lpt χ k) = 0 := by
    rw [Glue.geometricForm_comm (lpt χ a - g), map_sub, hg k (hKD hk),
      beta_eq_pairing_on_face hirr (HXP6S3Aux.mem_clusters_iff.mp hC).1 ha (Finset.mem_erase.mp hk).2,
      sub_self]
  let t := G (lpt χ a - g) (lpt χ a) / G r (lpt χ a)
  have hd : lpt χ a - g = t • r := normal_eq_smul hirr hC ha hra horth hv
  have ht : t ≠ 0 := by
    intro hz
    apply hgneq
    exact (sub_eq_zero.mp (by simpa only [hz, zero_smul] using hd)).symm
  have hg' : g = lpt χ a - t • r := by rw [← hd, sub_sub_cancel]
  conv_lhs at hnorm => rw [hg']
  simp only [map_sub, map_smul, smul_eq_mul, LinearMap.sub_apply, LinearMap.smul_apply,
    Glue.geometricForm_comm (lpt χ a) r, F48.RootApi.geometricForm_root_self cs hr.1] at hnorm
  have htval : t = 2 * G r (lpt χ a) := by
    have hprod : t * (t - 2 * G r (lpt χ a)) = 0 := by nlinarith only [hnorm]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left ht)
  obtain ⟨j, hj⟩ : ∃ j, 0 < r j := by
    by_contra! hn
    exact (F73.Bridge.root_nonneg_or_nonpos cs hr.1).2 ⟨hr.2, hn⟩
  have hbound := (HXP6BNDAux.coordinate_bounds hirr hD hap (by omega) hg j).1
  rw [hd, Finsupp.smul_apply, smul_eq_mul] at hbound
  have htp : 0 < t := by
    by_contra! h
    exact (not_lt_of_ge hbound) (mul_neg_of_neg_of_pos (lt_of_le_of_ne h ht) hj)
  rw [htval] at hg' htp
  exact ⟨hg', by linarith only [htp]⟩

private theorem span_erase_eq_normal_ker (hirr : IsIrreducible M) {C : Finset V}
    (hC : C ∈ clusters χ) {a r : V} (ha : a ∈ C) (hra : G r (lpt χ a) ≠ 0)
    (horth : ∀ k ∈ C.erase a, G r (lpt χ k) = 0) :
    Submodule.span ℝ (lpt χ '' (C.erase a : Set V)) = LinearMap.ker (G r) := by
  classical
  let S := Submodule.span ℝ (lpt χ '' (C.erase a : Set V))
  have hle : S ≤ LinearMap.ker (G r) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, hk, rfl⟩
    exact LinearMap.mem_ker.mpr (horth k hk)
  apply le_antisymm hle
  intro v hv
  have hset : insert (lpt χ a) (lpt χ '' (C.erase a : Set V)) =
      Set.range (fun k : C => lpt χ k) := by
    ext x
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨⟨a, ha⟩, rfl⟩
      · exact ⟨⟨k, (Finset.mem_erase.mp hk).2⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      by_cases he : (k : V) = a
      · exact Or.inl (congrArg (lpt χ) he)
      · exact Or.inr ⟨k, Finset.mem_erase.mpr ⟨he, k.property⟩, rfl⟩
  have hspan : v ∈ Submodule.span ℝ (insert (lpt χ a) (lpt χ '' (C.erase a : Set V))) := by
    rw [hset, HXP6JUAux.span_lpt_of_cluster hirr hC]
    exact Submodule.mem_top
  obtain ⟨c, w, hw, he⟩ := Submodule.mem_span_insert.mp hspan
  have hz := LinearMap.mem_ker.mp hv
  rw [he, map_add, map_smul, smul_eq_mul, LinearMap.mem_ker.mp (hle hw), add_zero] at hz
  simpa only [he, (mul_eq_zero.mp hz).resolve_right hra, zero_smul, zero_add] using hw

private theorem signed_classes_of_exchange (hirr : IsIrreducible M) {C D : Finset V}
    (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) {a b g : V}
    (ha : a ∈ C) (hb : b ∈ D) (haD : a ∉ D) (hbC : b ∉ C)
    (hcommon : C.erase a = D.erase b) (haK : a ∉ Kset χ C) (hg : IsG χ C b g) :
    lpt χ b + lpt χ a ∈ Submodule.span ℝ (lpt χ '' (C.erase a : Set V)) ∧
      lpt χ a - g ∈ Submodule.span ℝ (lpt χ '' (C.erase a : Set V)) := by
  classical
  obtain ⟨E, hE, r, hw, haE, hra, horth⟩ := exists_positive_normal_at_vertex hC ha
  have hr := hw.2.2.1
  have haSide : G r (lpt χ a) < 0 := by
    refine lt_of_le_of_ne (le_of_not_gt (fun h => haK ?_)) hra
    unfold Kset
    exact Finset.mem_filter.mpr ⟨ha, E, hE, r, hw, haE, h⟩
  have horth' (k : V) (hk : k ∈ D.erase b) : G r (lpt χ k) = 0 := horth k (hcommon.symm ▸ hk)
  have hsa := normal_pairing_sq hirr hC ha hr.1 horth
  have hsb := normal_pairing_sq hirr hD hb hr.1 horth'
  have hrb : G r (lpt χ b) ≠ 0 := fun h => by rw [h] at hsb; norm_num at hsb
  have hCpos := ((CpfApi.mem_gammaC_iff χ C).mp (HXP6S3Aux.mem_clusters_iff.mp hC).1).1
  have hDpos := ((CpfApi.mem_gammaC_iff χ D).mp (HXP6S3Aux.mem_clusters_iff.mp hD).1).1
  have hL := F72.Rot.levelsL1_of cs hirr χ
  obtain ⟨p, ⟨hp, hap⟩, _⟩ := hL.2.1 a (hCpos ha)
  obtain ⟨q, ⟨hq, hbq⟩, _⟩ := hL.2.1 b (hDpos hb)
  have hgap : col χ a + 2 ≤ col χ b ∨ col χ b + 2 ≤ col χ a := by
    rw [HXP6S3Aux.col_eq_at_level hirr hp hap, HXP6S3Aux.col_eq_at_level hirr hq hbq]
    by_contra! h
    apply incompatible_exchange hC hD ha haD hcommon
    have hab : a ≠ b := fun he => haD (he.symm ▸ hb)
    rcases le_total q p with hqp | hpq
    · exact HXT90.compat_of_lev_adj cs hirr χ hp hqp (by omega) hap hbq hab
    · exact ((F49.compat_c1 cs χ).1 _ (hCpos ha) _ (hDpos hb)).mpr
        (HXT90.compat_of_lev_adj cs hirr χ hq hpq (by omega) hbq hap hab.symm)
  have hba : col χ b + 2 ≤ col χ a := by
    apply hgap.resolve_left
    intro hh
    have hKD : C.erase a ⊆ D := by rw [hcommon]; exact Finset.erase_subset b D
    have haL : a ∈ linkVerts χ (C.erase a) := by
      apply linkVerts_iff.mpr
      refine ⟨by simp, ?_⟩
      rw [Finset.insert_erase ha]
      exact (HXP6S3Aux.mem_clusters_iff.mp hC).1
    obtain ⟨ρ, hρ, _⟩ := exists_isG_in_link hirr hD hKD haL
    exact (not_lt_of_ge haSide.le)
      (earlier_exchange_reflects_test_vector hirr hC hD ha hb haD hcommon hr hra horth hh hρ).2
  obtain ⟨hgb, hbSide⟩ := earlier_exchange_reflects_test_vector hirr hD hC hb ha hbC hcommon.symm
    hr hrb horth' hba hg
  have split_sign (x : ℝ) (hx : x ^ 2 = 1 / 4) : x = 1 / 2 ∨ x = -(1 / 2) := by
    have h : (x - 1 / 2) * (x + 1 / 2) = 0 := by nlinarith only [hx]
    rcases mul_eq_zero.mp h with h | h
    · left; linarith only [h]
    · right; linarith only [h]
  have ha' := (split_sign _ hsa).resolve_left (by linarith only [haSide])
  have hb' := (split_sign _ hsb).resolve_right (by linarith only [hbSide])
  rw [span_erase_eq_normal_ker hirr hC ha hra horth]
  constructor <;> apply LinearMap.mem_ker.mpr
  · rw [map_add, ha', hb']
    norm_num
  · rw [hgb, map_sub, map_sub, map_smul, smul_eq_mul, hb', ha', F48.RootApi.geometricForm_root_self cs hr.1]
    norm_num

theorem signed_rotation_of_terminal_cluster (hirr : IsIrreducible M) {C : Finset V}
    (hC : C ∈ clusters χ) (hterminal : ∀ a ∈ aPos cs, a ∈ C ↔ χ.order ≤ col χ a)
    {a g : V} (ha : a ∈ aPos cs) (hg : IsG χ C a g) :
    lpt χ (Rphi χ a) = (if a ∈ C then (-1 : ℝ) else 1) • g := by
  classical
  have hlevels := F72.Rot.levelsL1_of cs hirr χ
  obtain ⟨p, ⟨hp, hap⟩, _⟩ := hlevels.2.1 a ha
  have hca := HXP6S3Aux.col_eq_at_level hirr hp hap
  by_cases haC : a ∈ C
  · have hhigh := (hterminal a ha).mp haC
    rw [hca] at hhigh
    have htop := F44.top_levels cs χ hlevels
    have hR : Rphi χ a = -a := by
      rcases (show p = χ.order ∨ p = χ.order + 1 from by omega) with he | he
      · rw [he, htop.1] at hap
        obtain ⟨i, hi, rfl⟩ := hap
        exact F44.Vert.rphi_white χ hi
      · rw [he, htop.2] at hap
        obtain ⟨i, hi, rfl⟩ := hap
        simpa only [neg_neg] using F44.Vert.rphi_black χ hi
    rw [hR, ite_eq_left haC, isG_eq_lpt_on_cluster hirr hC haC hg]
    simp only [lpt, F44.Orth.xv_neg, map_neg, neg_one_smul]
  · have hlo := Nat.lt_of_not_ge (fun h => haC ((hterminal a ha).mpr h))
    rw [hca] at hlo
    have hr := HXT42.rphi_eq_cox cs hirr χ (show p + 2 ≤ χ.order + 1 from by omega) hap
    rw [ite_eq_right haC, one_smul]
    apply HXP6JUAux.eq_of_cluster_pairings hirr hC
    intro b hb
    have hbPos := ((CpfApi.mem_gammaC_iff χ C).mp (HXP6S3Aux.mem_clusters_iff.mp hC).1).1 hb
    obtain ⟨q, ⟨hq, hbq⟩, _⟩ := hlevels.2.1 b hbPos
    have hcb := HXP6S3Aux.col_eq_at_level hirr hq hbq
    have hhigh := (hterminal b hbPos).mp hb
    rw [hcb] at hhigh
    rw [hg b hb, beta, hca, hcb]
    split_ifs with hgap
    · rw [Glue.geometricForm_comm]
    · have hne : b ≠ a := fun he => haC (he ▸ hb)
      have hz := HXT90.form_xv_eq_zero_of_lev_adj cs hirr χ (HXT62.cluster_pairwise cs hirr χ)
        hq (by omega) (by omega) hbq hap hne
      rw [Glue.geometricForm_comm (lpt χ a)]
      simp only [lpt, Glue.geometricForm_geometricRepresentation, hr, F44.Orth.xv_cox]
      have hd := congrArg (G (xv χ b)) (F44.Bridge.xv_sub cs χ a)
      rw [map_sub, hz, sub_eq_zero] at hd
      exact hd.symm

private theorem pairing_with_terminal_weight (i : B) (r : V) :
    G r (lpt χ (if χ.colour i = true then -simpleRoot i else simpleRoot i)) = -(r i / 2) := by
  classical
  let ω (j : B) := (2 : ℝ) • xv χ (F72.rhoLev χ j)
  have hω (j k : B) : G (simpleRoot k) (ω j) = if k = j then 1 else 0 := by
    simp only [ω, map_smul, smul_eq_mul, (F72.point_ids cs χ j).2.1 k]
    split_ifs <;> norm_num
  have he (j : B) : (xv χ (-simpleRoot j)) =
      if χ.colour j = true then -xv χ (F72.rhoLev χ j)
      else σ (χ.prod false) (xv χ (F72.rhoLev χ j)) := (F72.point_ids cs χ j).2.2
  have hl : lpt χ (if χ.colour i = true then -simpleRoot i else simpleRoot i) =
      -xv χ (F72.rhoLev χ i) := by
    by_cases hi : χ.colour i = true
    · rw [ite_eq_left hi, lpt, he, ite_eq_left hi, map_neg]
      congr 1
      apply F44.Orth.cw_fix cs χ
      intro j hj
      have hjne : j ≠ i := fun h => Bool.false_ne_true (hj.symm.trans (h ▸ hi))
      simp only [F72.rhoLev, ite_eq_left hi, simpleRoot, Finsupp.single_apply, Ne.symm hjne,
        ite_false]
    · have hneg : xv χ (simpleRoot i) = -xv χ (-simpleRoot i) := by
        rw [F44.Orth.xv_neg, neg_neg]
      rw [ite_eq_right hi, lpt, hneg, he, ite_eq_right hi, map_neg,
        ← Glue.geometricRepresentation_mul_apply, F44.Bridge.prod_mul_self,
        Glue.geometricRepresentation_one_apply]
  have hp := F44.Orth.form_weight hω r i
  simp only [ω, map_smul, smul_eq_mul] at hp
  rw [hl, map_neg]
  linarith only [hp]

theorem terminal_of_empty_K (hirr : IsIrreducible M) {C : Finset V}
    (hC : C ∈ clusters χ) (hK : Kset χ C = ∅) :
    ∀ a ∈ aPos cs, a ∈ C ↔ χ.order ≤ col χ a := by
  classical
  let f (i : B) : V := if χ.colour i = true then -simpleRoot i else simpleRoot i
  let T := (Finset.univ : Finset B).image f
  have hCf := (HXP6S3Aux.mem_clusters_iff.mp hC).1
  have hlevels := F72.Rot.levelsL1_of cs hirr χ
  have htop := F44.top_levels cs χ hlevels
  have flev (i : B) : f i ∈ lev χ (if χ.colour i = true then χ.order + 1 else χ.order) := by
    by_cases hi : χ.colour i = true
    · rw [ite_eq_left hi, htop.2]
      exact ⟨i, hi, ite_eq_left hi⟩
    · rw [ite_eq_right hi, htop.1]
      have hj : χ.colour i = false := by cases h : χ.colour i <;> simp [h] at hi ⊢
      exact ⟨i, hj, ite_eq_right hi⟩
  have fpos (i : B) : f i ∈ aPos cs := hlevels.1 _ (by split_ifs <;> omega) (flev i)
  have inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have h := congrArg (fun a => G (simpleRoot i) (lpt χ a)) hij
    change G (simpleRoot i) (lpt χ (f i)) = G (simpleRoot i) (lpt χ (f j)) at h
    rw [show G (simpleRoot i) (lpt χ (f i)) = -((simpleRoot i : V) i / 2) from
      pairing_with_terminal_weight i _, show G (simpleRoot i) (lpt χ (f j)) =
      -((simpleRoot i : V) j / 2) from pairing_with_terminal_weight j _,
      Glue.simpleRoot_apply_self] at h
    have hz : (simpleRoot i : V) j = 0 := by simp [simpleRoot, hne]
    rw [hz] at h
    norm_num at h
  have hT (a : V) (ha : a ∈ aPos cs) : a ∈ T ↔ χ.order ≤ col χ a := by
    constructor
    · rintro haT
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp haT
      rw [HXP6S3Aux.col_eq_at_level hirr (by split_ifs <;> omega) (flev i)]
      split_ifs <;> omega
    · intro hca
      obtain ⟨m, ⟨hm, ham⟩, _⟩ := hlevels.2.1 a ha
      rw [HXP6S3Aux.col_eq_at_level hirr hm ham] at hca
      rcases (show m = χ.order ∨ m = χ.order + 1 from by omega) with he | he
      · rw [he, htop.1] at ham
        obtain ⟨i, hi, rfl⟩ := ham
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ite_eq_right (by simp [hi])⟩
      · rw [he, htop.2] at ham
        obtain ⟨i, hi, rfl⟩ := ham
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ite_eq_left hi⟩
  have hTpos : T ⊆ aPos cs := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact fpos i
  have hTf : T ∈ gammaC χ := by
    refine (CpfApi.mem_gammaC_iff χ T).mpr ⟨hTpos, fun a ha b hb hab => ?_⟩
    obtain ⟨m, ⟨hm, ham⟩, _⟩ := hlevels.2.1 a (hTpos ha)
    obtain ⟨n, ⟨hn, hbn⟩, _⟩ := hlevels.2.1 b (hTpos hb)
    have hma := (hT a (hTpos ha)).mp ha
    have hnb := (hT b (hTpos hb)).mp hb
    rw [HXP6S3Aux.col_eq_at_level hirr hm ham] at hma
    rw [HXP6S3Aux.col_eq_at_level hirr hn hbn] at hnb
    rcases le_total n m with hnm | hmn
    · exact HXT90.compat_of_lev_adj cs hirr χ hm hnm (by omega) ham hbn hab
    · exact (F44.Bridge.compat_symm cs hirr χ (hTpos ha) (hTpos hb) hab).mpr
        (HXT90.compat_of_lev_adj cs hirr χ hn hmn (by omega) hbn ham hab.symm)
  let θ := ∑ i : B, lpt χ (f i)
  have hθ (r : V) (hr : r ∈ positiveRoots cs) : G r θ < 0 := by
    have hex : ∃ i, 0 < r i := by
      by_contra! hn
      exact (F73.Bridge.root_nonneg_or_nonpos cs hr.1).2 ⟨hr.2, hn⟩
    obtain ⟨i, hi⟩ := hex
    have hpair (j : B) : G r (lpt χ (f j)) = -(r j / 2) := pairing_with_terminal_weight j r
    dsimp only [θ]
    rw [map_sum]
    simp_rw [hpair]
    have hlt : (∑ j : B, -(r j / 2)) < ∑ _ : B, (0 : ℝ) :=
      Finset.sum_lt_sum (fun j _ => by linarith only [hr.2 j])
        ⟨i, Finset.mem_univ _, by linarith only [hi]⟩
    simpa only [Finset.sum_const_zero] using hlt
  let L : Module.Basis (↑C) ℝ V := Module.Basis.mk
    (HXP6JUAux.lpt_linearIndependent_of_face hirr hCf)
    (le_of_eq (HXP6JUAux.span_lpt_of_cluster hirr hC).symm)
  have hL (b : C) : L b = lpt χ b := Module.Basis.mk_apply _ _ _
  have hsum : ∑ b : C, L.repr θ b • lpt χ b = θ := by
    simpa only [hL] using L.sum_repr θ
  have hcoeff (a : C) : 0 < L.repr θ a := by
    obtain ⟨D, hD, r, hw, haD, _, hrb⟩ := exists_positive_normal_at_vertex hC a.property
    have hna : ¬ 0 < G r (lpt χ a) := by
      intro hpos
      have hm : (a : V) ∈ Kset χ C := by
        unfold Kset
        exact Finset.mem_filter.mpr ⟨a.property, D, hD, r, hw, haD, hpos⟩
      rw [hK] at hm
      exact Finset.notMem_empty _ hm
    have hprod : L.repr θ a * G r (lpt χ a) = G r θ := calc
      _ = ∑ b : C, L.repr θ b * G r (lpt χ b) := by
        symm
        apply Finset.sum_eq_single a
        · intro b _ hba
          have hn : (b : V) ≠ a := fun h => hba (Subtype.ext h)
          rw [hrb b (Finset.mem_erase.mpr ⟨hn, b.property⟩), mul_zero]
        · simp
      _ = _ := by
        have h := congrArg (G r) hsum
        simpa only [map_sum, map_smul, smul_eq_mul] using h
    by_contra! hnonpos
    have := mul_nonneg_of_nonpos_of_nonpos hnonpos (le_of_not_gt hna)
    rw [hprod] at this
    exact (not_le_of_gt (hθ r hw.2.2.1)) this
  let Q : F18.CoxFactor :=
    @F18.CoxFactor.mk B inferInstance inferInstance M W inferInstance inferInstance cs χ hirr
  obtain ⟨p, supports, hp⟩ := HXORDFAux.support_points Q
  let C' : {F : Finset V // F ∈ gammaC χ} := ⟨C, hCf⟩
  let T' : {F : Finset V // F ∈ gammaC χ} := ⟨T, hTf⟩
  have hs (F : {F : Finset V // F ∈ gammaC χ}) (c : V) (hc : c ∈ aPos cs) :
      (c ∈ F.val → G (p F) (lpt χ c) = supports c) ∧
        (c ∉ F.val → G (p F) (lpt χ c) < supports c) := hp F c hc
  have hle (F : {F : Finset V // F ∈ gammaC χ}) (c : V) (hc : c ∈ aPos cs) :
      G (p F) (lpt χ c) ≤ supports c := by
    by_cases hm : c ∈ F.val
    · exact le_of_eq ((hs F c hc).1 hm)
    · exact le_of_lt ((hs F c hc).2 hm)
  have horder : G (p T') θ ≤ G (p C') θ := by
    rw [← hsum]
    simp only [map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_le_sum
    intro b _
    apply mul_le_mul_of_nonneg_left _ (hcoeff b).le
    have hpos := ((CpfApi.mem_gammaC_iff χ C).mp hCf).1 b.property
    rw [(hs C' b hpos).1 b.property]
    exact hle T' b hpos
  have hTC : T ⊆ C := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    by_contra hni
    have htight (j : B) : G (p T') (lpt χ (f j)) = supports (f j) :=
      (hs T' (f j) (fpos j)).1 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    apply (not_lt_of_ge horder)
    dsimp only [θ]
    rw [map_sum, map_sum]
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
    · rw [htight j]
      exact hle C' (f j) (fpos j)
    · rw [htight i]
      exact (hs C' (f i) (fpos i)).2 hni
  have heq : T = C := by
    apply Finset.eq_of_subset_of_card_le hTC
    rw [HXP6S3Aux.card_of_mem_clusters hC, Finset.card_image_of_injective _ inj, Finset.card_univ]
  intro a ha
  exact heq ▸ hT a ha

private theorem cluster_contains_link_vertex {K : Finset V} {a : V} (ha : a ∈ linkVerts χ K) :
    ∃ D ∈ clusters χ, K ⊆ D ∧ a ∈ (D : Set V) \ (K : Set V) := by
  obtain ⟨han, hface⟩ := linkVerts_iff.mp ha
  obtain ⟨D, hD, hsub⟩ := extend_face_to_cluster hface
  exact ⟨D, hD, fun _ hk => hsub (Finset.mem_insert_of_mem hk),
    hsub (Finset.mem_insert_self _ _), han⟩

private theorem mem_link_of_cluster {D K : Finset V} (hD : D ∈ clusters χ) (hKD : K ⊆ D)
    {a : V} (ha : a ∈ (D : Set V) \ (K : Set V)) : a ∈ linkVerts χ K := by
  refine linkVerts_iff.mpr ⟨ha.2, (CpfApi.gammaC_isComplex cs χ).2 D
    (HXP6S3Aux.mem_clusters_iff.mp hD).1 _ ?_⟩
  exact Finset.insert_subset_iff.mpr ⟨ha.1, hKD⟩

theorem antidominant_link_vertex_mem_cluster (hirr : IsIrreducible M) {C : Finset V}
    (hC : C ∈ clusters χ) {a : V} (ha : a ∈ linkVerts χ (Kset χ C))
    (hant : ∀ r ∈ positiveRoots cs, G r (lpt χ a) ≤ 0) : a ∈ C := by
  classical
  by_contra haC
  obtain ⟨D, hD, hKD, haD⟩ := cluster_contains_link_vertex ha
  have hCf := (HXP6S3Aux.mem_clusters_iff.mp hC).1
  have hDf := (HXP6S3Aux.mem_clusters_iff.mp hD).1
  let L : Module.Basis (↑C) ℝ V := Module.Basis.mk
    (HXP6JUAux.lpt_linearIndependent_of_face hirr hCf)
    (le_of_eq (HXP6JUAux.span_lpt_of_cluster hirr hC).symm)
  have hL (b : C) : L b = lpt χ b := Module.Basis.mk_apply _ _ _
  have hsum : ∑ b : C, L.repr (lpt χ a) b • lpt χ b = lpt χ a := by
    simpa only [hL] using L.sum_repr (lpt χ a)
  have hcoeff (b : C) (hb : (b : V) ∉ Kset χ C) : 0 ≤ L.repr (lpt χ a) b := by
    obtain ⟨E, hE, r, hw, hbE, hrb, hr⟩ := exists_positive_normal_at_vertex hC b.property
    have hneg : G r (lpt χ b) < 0 := by
      refine lt_of_le_of_ne (le_of_not_gt (fun h => hb ?_)) hrb
      unfold Kset
      exact Finset.mem_filter.mpr ⟨b.property, E, hE, r, hw, hbE, h⟩
    have hprod : L.repr (lpt χ a) b * G r (lpt χ b) = G r (lpt χ a) := calc
      _ = ∑ c : C, L.repr (lpt χ a) c * G r (lpt χ c) := by
        symm
        apply Finset.sum_eq_single b
        · intro c _ hcb
          rw [hr c (Finset.mem_erase.mpr ⟨fun h => hcb (Subtype.ext h), c.property⟩), mul_zero]
        · simp
      _ = _ := by
        have h := congrArg (G r) hsum
        simpa only [map_sum, map_smul, smul_eq_mul] using h
    by_contra! hn
    have hpos := mul_pos_of_neg_of_neg hn hneg
    rw [hprod] at hpos
    exact (not_lt_of_ge (hant r hw.2.2.1)) hpos
  let Q : F18.CoxFactor :=
    @F18.CoxFactor.mk B inferInstance inferInstance M W inferInstance inferInstance cs χ hirr
  obtain ⟨p, support, hp⟩ := HXORDFAux.support_points Q
  let C' : {F : Finset V // F ∈ gammaC χ} := ⟨C, hCf⟩
  let D' : {F : Finset V // F ∈ gammaC χ} := ⟨D, hDf⟩
  have hs (F : {F : Finset V // F ∈ gammaC χ}) (c : V) (hc : c ∈ aPos cs) :
      (c ∈ F.val → G (p F) (lpt χ c) = support c) ∧
        (c ∉ F.val → G (p F) (lpt χ c) < support c) := hp F c hc
  have hnonpos : G (p D' - p C') (lpt χ a) ≤ 0 := by
    rw [← hsum]
    simp only [map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_nonpos
    intro b _
    have hpos := ((CpfApi.mem_gammaC_iff χ C).mp hCf).1 b.property
    have hbC := (hs C' b hpos).1 b.property
    rw [map_sub, LinearMap.sub_apply, hbC]
    by_cases hb : (b : V) ∈ Kset χ C
    · rw [(hs D' b hpos).1 (hKD hb), sub_self, mul_zero]
    · apply mul_nonpos_of_nonneg_of_nonpos (hcoeff b hb)
      apply sub_nonpos.mpr
      by_cases hbD : (b : V) ∈ D
      · exact le_of_eq ((hs D' b hpos).1 hbD)
      · exact le_of_lt ((hs D' b hpos).2 hbD)
  have hapos := ((CpfApi.mem_gammaC_iff χ D).mp hDf).1 haD.1
  rw [map_sub, LinearMap.sub_apply, (hs D' a hapos).1 haD.1] at hnonpos
  exact (not_le_of_gt ((hs C' a hapos).2 haC)) (sub_nonpos.mp hnonpos)

theorem terminal_link_vertex_mem_cluster (hirr : IsIrreducible M) {C : Finset V}
    (hC : C ∈ clusters χ) {a : V} (ha : a ∈ linkVerts χ (Kset χ C))
    (hterminal : χ.order ≤ col χ a) : a ∈ C := by
  classical
  obtain ⟨D, hD, _, haD⟩ := cluster_contains_link_vertex ha
  have hapos := ((CpfApi.mem_gammaC_iff χ D).mp (HXP6S3Aux.mem_clusters_iff.mp hD).1).1 haD.1
  have hL := F72.Rot.levelsL1_of cs hirr χ
  obtain ⟨p, ⟨hp, hap⟩, _⟩ := hL.2.1 a hapos
  rw [HXP6S3Aux.col_eq_at_level hirr hp hap] at hterminal
  apply antidominant_link_vertex_mem_cluster hirr hC ha
  intro r hr
  have htop := F44.top_levels cs χ hL
  rcases (show p = χ.order ∨ p = χ.order + 1 from by omega) with he | he
  · rw [he, htop.1] at hap
    obtain ⟨i, hi, rfl⟩ := hap
    have h := pairing_with_terminal_weight (χ := χ) i r
    simp only [hi, Bool.false_eq_true, ite_false] at h
    rw [h]
    linarith only [hr.2 i]
  · rw [he, htop.2] at hap
    obtain ⟨i, hi, rfl⟩ := hap
    have h := pairing_with_terminal_weight (χ := χ) i r
    rw [ite_eq_left hi] at h
    rw [h]
    linarith only [hr.2 i]

theorem signed_cluster_images_at_ridge (hirr : IsIrreducible M) {C : Finset V}
    (hC : C ∈ clusters χ) {K : Finset V} (hK : K = Kset χ C)
    (hcard : K.card + 1 = Fintype.card B) (g u : V → V)
    (hg : ∀ a ∈ linkVerts χ K, IsG χ C a (g a))
    (hu : ∀ a, u a = (if a ∈ C then (-1 : ℝ) else 1) • g a) :
      let S := Submodule.span ℝ (lpt χ '' (K : Set V))
      ∀ P : Set (V ⧸ S),
        (∃ D ∈ clusters χ, K ⊆ D ∧ (fun a => S.mkQ (u a)) '' ((D : Set V) \ (K : Set V)) = P) ↔
        (∃ E ∈ clusters χ, K ⊆ E ∧ (fun b => S.mkQ (lpt χ b)) '' ((E : Set V) \ (K : Set V)) = P) := by
  classical
  have hKC : K ⊆ C := hK.symm ▸ Finset.filter_subset _ _
  have one (D : Finset V) (hD : D ∈ clusters χ) (hKD : K ⊆ D) :
      ∃ a ∈ (D : Set V) \ (K : Set V), (D : Set V) \ (K : Set V) = {a} ∧ D.erase a = K := by
    have h := Finset.card_sdiff_of_subset hKD
    rw [HXP6S3Aux.card_of_mem_clusters hD] at h
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (show (D \ K).card = 1 from by omega)
    have ha' : a ∈ D \ K := by rw [ha]; exact Finset.mem_singleton_self _
    have hs : (D : Set V) \ (K : Set V) = {a} := by
      rw [← Finset.coe_sdiff, ha, Finset.coe_singleton]
    obtain ⟨haD, haK⟩ := Finset.mem_sdiff.mp ha'
    refine ⟨a, ⟨haD, haK⟩, hs, ?_⟩
    ext b
    rw [Finset.mem_erase]
    constructor
    · intro ⟨hba, hbD⟩
      by_contra hbK
      have hb := Finset.mem_sdiff.mpr ⟨hbD, hbK⟩
      exact hba (Finset.mem_singleton.mp (ha ▸ hb))
    · exact fun hb => ⟨fun hba => haK (hba ▸ hb), hKD hb⟩
  obtain ⟨a, ha, hCa, herase⟩ := one C hC hKC
  obtain ⟨D, hD, hCD, haD⟩ := alternate_cluster_at_vertex hC ha.1
  have hKD : K ⊆ D := herase ▸ hCD
  obtain ⟨b, hb, hDb, herase'⟩ := one D hD hKD
  have hbC : b ∉ C := fun h => by
    have he : b = a := (show b ∈ ({a} : Set V) from hCa ▸ ⟨h, hb.2⟩)
    exact haD (he ▸ hb.1)
  have hbL := mem_link_of_cluster hD hKD hb
  have haL := mem_link_of_cluster hC hKC ha
  have haK : a ∉ Kset χ C := hK ▸ ha.2
  obtain ⟨hex₁, hex₂⟩ := signed_classes_of_exchange hirr hC hD ha.1 hb.1 haD hbC
    (herase.trans herase'.symm) haK (hg b hbL)
  let S := Submodule.span ℝ (lpt χ '' (K : Set V))
  have hua : u a = -lpt χ a := by
    have haC : a ∈ C := ha.1
    rw [hu, ite_eq_left haC, neg_one_smul, isG_eq_lpt_on_cluster hirr hC haC (hg a haL)]
  have hub : u b = g b := by rw [hu, ite_eq_right hbC, one_smul]
  have hqa : S.mkQ (lpt χ b) = S.mkQ (u a) := by
    apply (Submodule.Quotient.eq S).mpr
    rw [hua, sub_neg_eq_add]
    simpa only [herase, S] using hex₁
  have hqb : S.mkQ (lpt χ a) = S.mkQ (u b) := by
    apply (Submodule.Quotient.eq S).mpr
    rw [hub]
    simpa only [herase, S] using hex₂
  have hKf := (CpfApi.gammaC_isComplex cs χ).2 C (HXP6S3Aux.mem_clusters_iff.mp hC).1 K hKC
  let T := (gammaC χ).filter (fun F => K ⊆ F ∧ F.card = Fintype.card B)
  have hTc : T.card = 2 := F60.gamma_ridge2 cs χ K hKf hcard
  have hCT : C ∈ T := Finset.mem_filter.mpr
    ⟨(HXP6S3Aux.mem_clusters_iff.mp hC).1, hKC, HXP6S3Aux.card_of_mem_clusters hC⟩
  have hDT : D ∈ T := Finset.mem_filter.mpr
    ⟨(HXP6S3Aux.mem_clusters_iff.mp hD).1, hKD, HXP6S3Aux.card_of_mem_clusters hD⟩
  have hneCD : C ≠ D := by
    intro he
    apply haD
    rw [← he]
    exact ha.1
  have hT : ({C, D} : Finset (Finset V)) = T := by
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hCT, Finset.singleton_subset_iff.mpr hDT⟩)
    rw [hTc, Finset.card_pair hneCD]
  have cases_cluster (F : Finset V) (hF : F ∈ clusters χ) (hKF : K ⊆ F) : F = C ∨ F = D := by
    have hFT : F ∈ T := Finset.mem_filter.mpr
      ⟨(HXP6S3Aux.mem_clusters_iff.mp hF).1, hKF, HXP6S3Aux.card_of_mem_clusters hF⟩
    simpa only [← hT, Finset.mem_insert, Finset.mem_singleton] using hFT
  have hswap₁ : (fun a => S.mkQ (u a)) '' ((C : Set V) \ (K : Set V)) =
      (fun b => S.mkQ (lpt χ b)) '' ((D : Set V) \ (K : Set V)) := by
    rw [hCa, hDb, Set.image_singleton, Set.image_singleton, hqa]
  have hswap₂ : (fun a => S.mkQ (u a)) '' ((D : Set V) \ (K : Set V)) =
      (fun b => S.mkQ (lpt χ b)) '' ((C : Set V) \ (K : Set V)) := by
    rw [hCa, hDb, Set.image_singleton, Set.image_singleton, hqb]
  intro _ P
  constructor <;> rintro ⟨F, hF, hKF, hP⟩ <;> rcases cases_cluster F hF hKF with rfl | rfl
  · exact ⟨D, hD, hKD, hswap₁.symm.trans hP⟩
  · exact ⟨C, hC, hKC, hswap₂.symm.trans hP⟩
  · exact ⟨D, hD, hKD, hswap₂.trans hP⟩
  · exact ⟨C, hC, hKC, hswap₁.trans hP⟩

theorem lift_cluster_images [DecidableEq V] (hirr : IsIrreducible M) {K : Finset V} (u : V → V)
    (hmatch :
      let S := Submodule.span ℝ (lpt χ '' (K : Set V))
      ∀ P : Set (V ⧸ S),
        (∃ D ∈ clusters χ, K ⊆ D ∧ (fun a => S.mkQ (u a)) '' ((D : Set V) \ (K : Set V)) = P) ↔
        (∃ E ∈ clusters χ, K ⊆ E ∧ (fun b => S.mkQ (lpt χ b)) '' ((E : Set V) \ (K : Set V)) = P)) :
    ∃ star : V → V,
      Set.BijOn star (linkVerts χ K : Set V) (linkVerts χ K : Set V) ∧
      (∀ t : Finset V, t ⊆ linkVerts χ K →
        (t ∪ K ∈ gammaC χ ↔ t.image star ∪ K ∈ gammaC χ)) ∧
      ∀ a ∈ linkVerts χ K, lpt χ (star a) - u a ∈ Submodule.span ℝ (lpt χ '' (K : Set V)) := by
  classical
  let S := Submodule.span ℝ (lpt χ '' (K : Set V))
  let U (a : V) := S.mkQ (u a)
  let L (a : V) := S.mkQ (lpt χ a)
  let A := (linkVerts χ K : Set V)
  have hinj : Set.InjOn L A := by
    intro a ha b hb hab
    have h := (Submodule.Quotient.eq S).mp hab
    exact eq_of_positive_proportional_link_classes hirr ha hb zero_lt_one (by simpa using h)
  have exists_label (a : V) (ha : a ∈ A) : ∃ b ∈ A, L b = U a := by
    obtain ⟨D, hD, hKD, haD⟩ := cluster_contains_link_vertex ha
    obtain ⟨E, hE, hKE, he⟩ := (hmatch (U '' ((D : Set V) \ (K : Set V)))).mp
      ⟨D, hD, hKD, rfl⟩
    have hm : U a ∈ L '' ((E : Set V) \ (K : Set V)) :=
      he.symm ▸ Set.mem_image_of_mem U haD
    obtain ⟨b, hbE, hb⟩ := hm
    exact ⟨b, mem_link_of_cluster hE hKE hbE, hb⟩
  let star (a : V) := if ha : a ∈ A then (exists_label a ha).choose else a
  have hstar (a : V) (ha : a ∈ A) : star a ∈ A ∧ L (star a) = U a := by
    simpa only [star, dite_eq_left ha] using (exists_label a ha).choose_spec
  have hsurj : Set.SurjOn star A A := by
    intro b hb
    obtain ⟨E, hE, hKE, hbE⟩ := cluster_contains_link_vertex hb
    obtain ⟨D, hD, hKD, hd⟩ := (hmatch (L '' ((E : Set V) \ (K : Set V)))).mpr
      ⟨E, hE, hKE, rfl⟩
    have hm : L b ∈ U '' ((D : Set V) \ (K : Set V)) :=
      hd.symm ▸ Set.mem_image_of_mem L hbE
    obtain ⟨a, haD, ha⟩ := hm
    have haA := mem_link_of_cluster hD hKD haD
    exact ⟨a, haA, hinj (hstar a haA).1 hb ((hstar a haA).2.trans ha)⟩
  let f : A → A := fun a => ⟨star a, (hstar a a.property).1⟩
  have hf : Function.Surjective f := by
    intro b
    obtain ⟨a, ha, hab⟩ := hsurj b.property
    exact ⟨⟨a, ha⟩, Subtype.ext hab⟩
  have hstarInj : Set.InjOn star A := by
    intro a ha b hb hab
    exact congrArg Subtype.val ((Finite.surjective_iff_bijective.mp hf).1
      (show f ⟨a, ha⟩ = f ⟨b, hb⟩ from Subtype.ext hab))
  refine ⟨star, ⟨fun a ha => (hstar a ha).1, hstarInj, hsurj⟩, ?_, ?_⟩
  · intro t ht
    constructor
    · intro hface
      obtain ⟨D, hD, hsub⟩ := extend_face_to_cluster hface
      have hKD := (Finset.subset_union_right : K ⊆ t ∪ K).trans hsub
      obtain ⟨E, hE, hKE, he⟩ := (hmatch (U '' ((D : Set V) \ (K : Set V)))).mp
        ⟨D, hD, hKD, rfl⟩
      apply (CpfApi.gammaC_isComplex cs χ).2 E (HXP6S3Aux.mem_clusters_iff.mp hE).1
      intro b hb
      rcases Finset.mem_union.mp hb with hb | hb
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
        have haA : a ∈ A := ht ha
        have haD : a ∈ (D : Set V) \ (K : Set V) :=
          ⟨hsub (Finset.mem_union_left _ ha), (linkVerts_iff.mp haA).1⟩
        have hm : U a ∈ L '' ((E : Set V) \ (K : Set V)) :=
          he.symm ▸ Set.mem_image_of_mem U haD
        obtain ⟨b, hbE, hb⟩ := hm
        have heq := hinj (hstar a haA).1 (mem_link_of_cluster hE hKE hbE) ((hstar a haA).2.trans hb.symm)
        exact heq.symm ▸ hbE.1
      · exact hKE hb
    · intro hface
      obtain ⟨E, hE, hsub⟩ := extend_face_to_cluster hface
      have hKE := (Finset.subset_union_right : K ⊆ t.image star ∪ K).trans hsub
      obtain ⟨D, hD, hKD, hd⟩ := (hmatch (L '' ((E : Set V) \ (K : Set V)))).mpr
        ⟨E, hE, hKE, rfl⟩
      apply (CpfApi.gammaC_isComplex cs χ).2 D (HXP6S3Aux.mem_clusters_iff.mp hD).1
      intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · have haA : a ∈ A := ht ha
        have hsaE : star a ∈ (E : Set V) \ (K : Set V) :=
          ⟨hsub (Finset.mem_union_left _ (Finset.mem_image_of_mem star ha)),
            (linkVerts_iff.mp (hstar a haA).1).1⟩
        have hm : L (star a) ∈ U '' ((D : Set V) \ (K : Set V)) :=
          hd.symm ▸ Set.mem_image_of_mem L hsaE
        obtain ⟨a', ha'D, ha'⟩ := hm
        have ha'A := mem_link_of_cluster hD hKD ha'D
        have heq := hinj (hstar a' ha'A).1 (hstar a haA).1 ((hstar a' ha'A).2.trans ha')
        exact (hstarInj ha'A haA heq) ▸ ha'D.1
      · exact hKD ha
  · intro a ha
    exact (Submodule.Quotient.eq S).mp (hstar a ha).2

private theorem rotation_preserves_faces [DecidableEq V] {t : Finset V} (ht : t ⊆ aPos cs) :
    t ∈ gammaC χ ↔ t.image (Rphi χ) ∈ gammaC χ := by
  classical
  have hr := F44.Bridge.rphi_bijOn cs χ
  rw [CpfApi.mem_gammaC_iff, CpfApi.mem_gammaC_iff]
  constructor
  · rintro ⟨_, h⟩
    constructor
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      exact hr.mapsTo (ht hb)
    · intro a ha b hb hab
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
      exact (F60.Rot.compat_rphi_iff cs χ _ (ht ha') _ (ht hb')).mpr
        (h _ ha' _ hb' (fun he => hab (congrArg _ he)))
  · rintro ⟨_, h⟩
    refine ⟨ht, fun a ha b hb hab => ?_⟩
    exact (F60.Rot.compat_rphi_iff cs χ _ (ht ha) _ (ht hb)).mp
      (h _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb)
        (fun he => hab (hr.injOn (ht ha) (ht hb) he)))

/-- The root at a position in the word with the cluster letters omitted. -/
private noncomputable def retainedRoot (C : Finset V) (a : V) : V := by
  classical
  exact (if a ∈ C then (-1 : ℝ) else 1) •
    σ (χ.prod false) (σ (HXT63.chainU χ C (col χ a))⁻¹ a)

private theorem link_vertex_is_almost_positive {K : Finset V} {a : V}
    (ha : a ∈ linkVerts χ K) : a ∈ aPos cs :=
  ((CpfApi.mem_gammaC_iff χ _).mp (linkVerts_iff.mp ha).2).1 (Finset.mem_insert_self _ _)

private theorem directed_compat_iff (hirr : IsIrreducible M) {a b : V}
    (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (hne : a ≠ b)
    (hcol : col χ a ≤ col χ b) : Compat χ a b ↔ G (xv χ b) a = 0 := by
  classical
  have hlev := F72.Rot.levelsL1_of cs hirr χ
  obtain ⟨p, ⟨hp, hap⟩, _⟩ := hlev.2.1 a ha
  obtain ⟨q, ⟨hq, hbq⟩, _⟩ := hlev.2.1 b hb
  rw [HXP6S3Aux.col_eq_at_level hirr hp hap, HXP6S3Aux.col_eq_at_level hirr hq hbq] at hcol
  rw [F48.lemma_edge cs hirr χ hlev (F49.compat_c1 cs χ) a b ha hb hne,
    F48.ExApi.exEdge_iff_of_le cs χ hlev hcol hq hap hbq]
  have har := F48.RootApi.mem_roots_of_mem_aPos cs ha
  have hbr := F48.RootApi.mem_roots_of_mem_aPos cs hb
  by_cases hneg : a = -b
  · rw [hneg, map_neg, F48.XApi.geometricForm_xv_self cs χ hbr]
    norm_num
  · rw [F48.ec cs χ a b har hbr hne hneg]
    exact and_iff_right hneg

private theorem retainedRoot_pairing (hirr : IsIrreducible M) {C : Finset V}
    (hC : C ∈ clusters χ) {a b : V} (ha : a ∈ aPos cs) (hb : b ∈ C) :
    G (retainedRoot (χ := χ) C a) (lpt χ b) =
      (if a ∈ C then (-1 : ℝ) else 1) *
        (if col χ b ≤ col χ a then -G (xv χ a) b else G (xv χ b) a) := by
  classical
  have hc := HXP6S3Aux.mem_clusters_iff.mp hC
  have hbp := ((CpfApi.mem_gammaC_iff χ _).mp hc.1).1 hb
  have hlev := F72.Rot.levelsL1_of cs hirr χ
  obtain ⟨p, ⟨hp, hap⟩, _⟩ := hlev.2.1 a ha
  obtain ⟨q, ⟨hq, hbq⟩, _⟩ := hlev.2.1 b hbp
  rw [retainedRoot, LinearMap.BilinForm.smul_left, lpt,
    Glue.geometricForm_geometricRepresentation, HXP6S3Aux.col_eq_at_level hirr hp hap,
    HXP6S3Aux.col_eq_at_level hirr hq hbq]
  let U := HXT63.chainU χ C p
  have hmove : G (σ U⁻¹ a) (xv χ b) = G a (σ U (xv χ b)) := by
    simpa only [Glue.geometricRepresentation_apply_inv_apply] using
      (Glue.geometricForm_geometricRepresentation cs U (σ U⁻¹ a) (xv χ b)).symm
  rw [hmove]
  by_cases h : q ≤ p
  · have hfix := HXT63.chain_fix_low cs hirr χ (HXT62.cluster_pairwise cs hirr χ)
      C hc b hb q p hq h hbq
    have he := congrArg (fun v => σ U v) hfix
    change σ U (σ (U⁻¹ * (χ.prod true * χ.prod false)) (xv χ b)) =
      σ U (xv χ b) at he
    rw [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_apply_inv_apply] at he
    rw [ite_eq_left h, ← he, F48.XApi.geometricForm_cox_xv]
  · have hfix := HXT63.chain_fix_high cs hirr χ (HXT62.cluster_pairwise cs hirr χ)
      C hc b hb q p hq (Nat.lt_of_not_ge h) hbq
    rw [ite_eq_right h, hfix, Glue.geometricForm_comm a]

theorem linkVerts_iff_retainedRoot_perp (hirr : IsIrreducible M) {C K : Finset V}
    (hC : C ∈ clusters χ) (hKC : K ⊆ C) {a : V} (ha : a ∈ aPos cs)
    (han : a ∉ K) :
    a ∈ linkVerts χ K ↔ ∀ k ∈ K, G (retainedRoot (χ := χ) C a) (lpt χ k) = 0 := by
  classical
  have hCf := (HXP6S3Aux.mem_clusters_iff.mp hC).1
  have hcompat (k : V) (hk : k ∈ K) :
      Compat χ a k ↔ G (retainedRoot (χ := χ) C a) (lpt χ k) = 0 := by
    have hkp := ((CpfApi.mem_gammaC_iff χ C).mp hCf).1 (hKC hk)
    have hak : a ≠ k := fun he => han (he.symm ▸ hk)
    rw [retainedRoot_pairing hirr hC ha (hKC hk)]
    by_cases h : col χ k ≤ col χ a
    · rw [ite_eq_left h, (F49.compat_c1 cs χ).1 a ha k hkp,
        directed_compat_iff hirr hkp ha hak.symm h]
      by_cases hac : a ∈ C <;> simp [hac]
    · rw [ite_eq_right h, directed_compat_iff hirr ha hkp hak (by omega)]
      by_cases hac : a ∈ C <;> simp [hac]
  rw [linkVerts_iff]
  constructor
  · intro h k hk
    apply (hcompat k hk).mp
    exact ((CpfApi.mem_gammaC_iff χ _).mp h.2).2 a (Finset.mem_insert_self _ _)
      k (Finset.mem_insert_of_mem hk) (fun he => han (he.symm ▸ hk))
  · intro h
    refine ⟨han, (CpfApi.mem_gammaC_iff χ _).mpr ⟨?_, ?_⟩⟩
    · exact Finset.insert_subset_iff.mpr ⟨ha, hKC.trans ((CpfApi.mem_gammaC_iff χ _).mp hCf).1⟩
    · intro b hb d hd hne
      rcases Finset.mem_insert.mp hb with hb | hb
      · subst b
        rcases Finset.mem_insert.mp hd with hd | hd
        · exact (hne hd.symm).elim
        · exact (hcompat d hd).mpr (h d hd)
      · rcases Finset.mem_insert.mp hd with hd | hd
        · subst d
          have hbp := ((CpfApi.mem_gammaC_iff χ _).mp hCf).1 (hKC hb)
          exact ((F49.compat_c1 cs χ).1 a ha b hbp).mp ((hcompat b hb).mpr (h b hb))
        · exact ((CpfApi.mem_gammaC_iff χ _).mp hCf).2 b (hKC hb) d (hKC hd) hne

private theorem retainedRoot_after_level (hirr : IsIrreducible M) (C : Finset V)
    {a : V} {p : ℕ} {i : B} (hp : p ≤ χ.order + 1) (ha : a ∈ lev χ p)
    (hi : χ.colour i = decide (p % 2 = 1)) (hai : a = HXT84.posRoot cs χ p i) :
    retainedRoot (χ := χ) C a = (if a ∈ C then (1 : ℝ) else -1) •
      σ (HXT84.keptProd cs χ C 0 (p + 1)) (simpleRoot i) := by
  classical
  have hstep : σ (HXT84.gLev χ (p + 1)) (simpleRoot i) = -a := by
    change σ (HXT84.gLev χ p * χ.prod _) (simpleRoot i) = -a
    rw [Glue.geometricRepresentation_mul_apply, F72.Prim.prod_eq_prodOn_univ,
      F72.Prim.prodOn_apply_simpleRoot_self cs χ Finset.univ _ (Finset.mem_univ i) hi,
      map_neg, hai, HXT84.posRoot]
  have htrans : σ (χ.prod false) (σ (HXT63.chainU χ C p)⁻¹ (-a)) =
      σ (HXT84.keptProd cs χ C 0 (p + 1)) (simpleRoot i) := by
    rw [← hstep, ← Glue.geometricRepresentation_mul_apply cs (HXT63.chainU χ C p)⁻¹]
    change σ (χ.prod false) (σ ((HXT84.chainU χ C p)⁻¹ * HXT84.gLev χ (p + 1))
      (simpleRoot i)) = _
    rw [HXT84.chainU_inv_mul_gLev cs hirr χ C hp, ← Glue.geometricRepresentation_mul_apply,
      ← mul_assoc]
    change σ (χ.prod false * χ.prod false * _) (simpleRoot i) = _
    rw [F44.Bridge.prod_mul_self, one_mul]
  have hn : σ (χ.prod false) (σ (HXT63.chainU χ C p)⁻¹ a) =
      -σ (HXT84.keptProd cs χ C 0 (p + 1)) (simpleRoot i) := by
    rw [map_neg, map_neg, neg_eq_iff_eq_neg] at htrans
    exact htrans
  rw [retainedRoot, HXP6S3Aux.col_eq_at_level hirr hp ha, hn]
  by_cases h : a ∈ C <;> simp [h]

private theorem retainedTest_after_level [DecidableEq B] (hirr : IsIrreducible M)
    {C : Finset V} (hC : C ∈ clusters χ) {a g : V} {p : ℕ} {i : B}
    (hp : p ≤ χ.order + 1) (ha : a ∈ lev χ p)
    (hi : χ.colour i = decide (p % 2 = 1)) (hai : a = HXT84.posRoot cs χ p i)
    (hg : IsG χ C a g) (ω : B → V) (hω : HXT42.IsFundamentalWeights M ω) :
    g = (1 / 2 : ℝ) • σ (HXT84.keptProd cs χ C 0 (p + 1)) (ω i) := by
  classical
  have hlabel : g = σ (χ.prod false) (HXT61.labelY cs χ C p a) := by
    apply HXP6JUAux.eq_of_cluster_pairings hirr hC
    intro b hb
    obtain ⟨hq, hbq⟩ := HXT41.levIdx_spec cs hirr χ
      (HXT80.mem_aPos_of_isCluster (HXP6S3Aux.mem_clusters_iff.mp hC) hb)
    rw [hg b hb, lpt, Glue.geometricForm_geometricRepresentation]
    exact (HXP6S3Aux.label_pairing_eq_beta hirr hC hb hp hq ha hbq).symm
  have hword (L : List B) (hL : ∀ j ∈ L, j ≠ i) : σ (cs.wordProd L) (ω i) = ω i := by
    induction L with
    | nil => simp
    | cons j L ih =>
      rw [cs.wordProd_cons, Glue.geometricRepresentation_mul_apply,
        ih (fun k hk => hL k (List.mem_cons_of_mem _ hk)),
        Glue.geometricRepresentation_simple_apply, hω i j, ite_eq_right (hL j (by simp))]
      simp
  rw [hlabel, hai]
  change σ (χ.prod false) (HXT84.labelY cs χ C p (HXT84.posRoot cs χ p i)) = _
  rw [HXT84.labelY_posRoot cs hirr χ ω hω C hp hi, map_smul,
    ← Glue.geometricRepresentation_mul_apply]
  change (1 / 2 : ℝ) • σ (χ.prod false * (χ.prod false * _)) (ω i) = _
  rw [← mul_assoc, F44.Bridge.prod_mul_self, one_mul]
  by_cases h : p + 2 ≤ χ.order + 2
  · rw [min_eq_left h, show p + 2 = (p + 1) + 1 from rfl,
      HXT84.keptProd_succ cs χ C 0 (p + 1) (Nat.zero_le _),
      Glue.geometricRepresentation_mul_apply, hword]
    intro j hj he
    subst j
    have hcol := (HXT84.mem_blockLetters cs χ (p + 1) i).mp (List.mem_filter.mp hj).1
    rw [HXT84.colour_succ, hi] at hcol
    cases decide (p % 2 = 1) <;> simp at hcol
  · rw [min_eq_right (by omega), show χ.order + 2 = p + 1 by omega]

private theorem retainedRoot_mem_roots (C : Finset V) {a : V} (ha : a ∈ aPos cs) :
    retainedRoot (χ := χ) C a ∈ roots cs := by
  classical
  have h := Glue.geometricRepresentation_mem_roots cs (χ.prod false)
    (Glue.geometricRepresentation_mem_roots cs (HXT63.chainU χ C (col χ a))⁻¹
      (F48.RootApi.mem_roots_of_mem_aPos cs ha))
  by_cases hC : a ∈ C
  · simpa [retainedRoot, hC] using (Glue.neg_mem_roots_iff cs _).mpr h
  · simpa [retainedRoot, hC] using h

private theorem retainedRoot_on_cluster (hirr : IsIrreducible M) {C : Finset V}
    (hC : C ∈ clusters χ) {a b : V} (ha : a ∈ C) (hb : b ∈ C) :
    G (retainedRoot (χ := χ) C a) (lpt χ b) = if a = b then 1 / 2 else 0 := by
  classical
  have hCf := (HXP6S3Aux.mem_clusters_iff.mp hC).1
  have hCp := ((CpfApi.mem_gammaC_iff χ C).mp hCf).1
  rw [retainedRoot_pairing hirr hC (hCp ha) hb, ite_eq_left ha]
  by_cases hab : a = b
  · subst b
    rw [ite_eq_left (le_refl _), ite_eq_left rfl,
      F48.XApi.geometricForm_xv_self cs χ (F48.RootApi.mem_roots_of_mem_aPos cs (hCp ha))]
    norm_num
  · have hc := ((CpfApi.mem_gammaC_iff χ C).mp hCf).2 a ha b hb hab
    rw [ite_eq_right hab]
    split_ifs with ho
    · have hc' := ((F49.compat_c1 cs χ).1 a (hCp ha) b (hCp hb)).mp hc
      rw [(directed_compat_iff hirr (hCp hb) (hCp ha) (Ne.symm hab) ho).mp hc']
      norm_num
    · rw [(directed_compat_iff hirr (hCp ha) (hCp hb) hab (by omega)).mp hc, mul_zero]

private theorem retainedRoot_negative_off_K (hirr : IsIrreducible M) {C : Finset V}
    (hC : C ∈ clusters χ) {a : V} (ha : a ∈ C) (haK : a ∉ Kset χ C) :
    -retainedRoot (χ := χ) C a ∈ positiveRoots cs := by
  classical
  have hCa := ((CpfApi.mem_gammaC_iff χ C).mp (HXP6S3Aux.mem_clusters_iff.mp hC).1).1 ha
  obtain ⟨D, hD, r, hw, haD, _, _⟩ := exists_positive_normal_at_vertex hC ha
  rcases F73.RootApi.pos_or_neg_mem_positiveRoots cs (retainedRoot_mem_roots C hCa) with hp | hp
  · exfalso
    apply haK
    refine Finset.mem_filter.mpr ⟨ha, D, hD, _, ⟨hw.1, hw.2.1, hp, ?_⟩, haD, ?_⟩
    · intro b hb
      have hn : a ≠ b := fun he => haD (he.symm ▸ (Finset.mem_inter.mp hb).2)
      rw [Glue.geometricForm_comm, retainedRoot_on_cluster hirr hC ha (Finset.mem_inter.mp hb).1,
        ite_eq_right hn]
    · rw [retainedRoot_on_cluster hirr hC ha ha, ite_eq_left rfl]
      norm_num
  · exact hp

private theorem retainedRoot_expansion (hirr : IsIrreducible M) {C : Finset V}
    (hC : C ∈ clusters χ) (r : V) :
    ∑ b ∈ C, (2 * G r (lpt χ b)) • retainedRoot (χ := χ) C b = r := by
  classical
  apply HXP6JUAux.eq_of_cluster_pairings hirr hC
  intro a ha
  rw [map_sum, Finset.sum_eq_single a]
  · rw [map_smul, smul_eq_mul, Glue.geometricForm_comm (lpt χ a) (retainedRoot C a),
      retainedRoot_on_cluster hirr hC ha ha, ite_eq_left rfl, Glue.geometricForm_comm (lpt χ a) r]
    ring
  · intro b hb hba
    rw [map_smul, smul_eq_mul, Glue.geometricForm_comm (lpt χ a) (retainedRoot C b),
      retainedRoot_on_cluster hirr hC hb ha, ite_eq_right hba, mul_zero]
  · exact fun hn => (hn ha).elim

omit [Finite W] in
private theorem keptWord_split (C : Finset V) {p q : ℕ} (hpq : p ≤ q) :
    HXT84.keptWord cs χ C 0 q =
      HXT84.keptWord cs χ C 0 p ++ HXT84.keptWord cs χ C p q := by
  simp only [HXT84.keptWord, Nat.sub_zero]
  rw [show q = p + (q - p) by omega, ← List.range'_append (s := 0)]
  simp [List.map_append, List.flatten_append]

omit [Finite W] in
private theorem keptWord_through_level (C : Finset V) (p : ℕ) :
    HXT84.keptWord cs χ C 0 (p + 1) =
      HXT84.keptWord cs χ C 0 p ++ HXT84.keptLetters cs χ C p := by
  rw [keptWord_split C (Nat.le_succ p)]
  unfold HXT84.keptWord
  simp

private theorem keptWord_isReduced [DecidableEq B] (hirr : IsIrreducible M)
    {C : Finset V} (hC : C ∈ clusters χ) :
    cs.IsReduced (HXT84.keptWord cs χ C 0 (χ.order + 2)) := by
  rw [F81.PlugBru.keptWord_eq84]
  exact (F81.clusterIsFacet_all F81.hx84 F81.hx85 F81.hx86 F81.hx87 F81.hx89 F81.hx103
    F81.hx104 F81.hx105 F81.hx106 F81.hx107 F81.hx108 F81.hx120 F81.hx121 F81.hx122 F81.hx123
    F81.hx124 B W M cs hirr χ C (HXP6S3Aux.mem_clusters_iff.mp hC)).1

omit [Fintype B] [Finite W] in
private theorem positiveRoot_of_reduced_prefix {L R : List B} {i : B}
    (h : cs.IsReduced ((L ++ [i]) ++ R)) :
    σ (cs.wordProd L) (simpleRoot i) ∈ positiveRoots cs := by
  have hL : cs.IsReduced L := by
    simpa [List.append_assoc, List.take_left] using h.take L.length
  have hLi : cs.IsReduced (L ++ [i]) := by
    simpa only [List.take_left] using h.take (L ++ [i]).length
  refine ⟨⟨_, i, rfl⟩, Glue.nonneg_of_length_lt cs _ _ ?_⟩
  have hlen := hLi.eq
  simp only [cs.wordProd_append, cs.wordProd_singleton, List.length_append,
    List.length_singleton] at hlen
  rw [hL.eq, hlen]
  exact Nat.lt_succ_self _

omit [Finite W] in
private theorem block_tail_fixes_root {p : ℕ} {i : B}
    (hi : χ.colour i = decide (p % 2 = 1)) (L : List B)
    (hL : ∀ j ∈ L, j ∈ HXT84.blockLetters χ p ∧ j ≠ i) :
    σ (cs.wordProd L) (simpleRoot i) = simpleRoot i := by
  induction L with
  | nil => simp
  | cons j L ih =>
    obtain ⟨hj, hji⟩ := hL j (by simp)
    rw [cs.wordProd_cons, Glue.geometricRepresentation_mul_apply,
      ih (fun k hk => hL k (List.mem_cons_of_mem _ hk)),
      Glue.geometricRepresentation_simple_apply,
      Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hji
        (((HXT84.mem_blockLetters cs χ p j).mp hj).trans hi.symm)]
    simp

private theorem retainedRoot_positive_off_cluster [DecidableEq B] (hirr : IsIrreducible M)
    {C : Finset V} (hC : C ∈ clusters χ) {a : V} (ha : a ∈ aPos cs) (haC : a ∉ C) :
    retainedRoot (χ := χ) C a ∈ positiveRoots cs := by
  classical
  obtain ⟨p, ⟨hp, hap⟩, _⟩ := (F72.Rot.levelsL1_of cs hirr χ).2.1 a ha
  obtain ⟨i, hi, hai⟩ := (HXT84.lev_iff_posRoot cs hirr χ hp a).mp hap
  have hiK : i ∈ HXT84.keptLetters cs χ C p :=
    List.mem_filter.mpr ⟨(HXT84.mem_blockLetters cs χ p i).mpr hi, by simpa [← hai] using haC⟩
  obtain ⟨L, R, hsplit⟩ := List.mem_iff_append.mp hiK
  have hnodup : (HXT84.keptLetters cs χ C p).Nodup := by
    unfold HXT84.keptLetters HXT84.blockLetters
    exact (Finset.nodup_toList _).filter _
  have hR : ∀ j ∈ R, j ∈ HXT84.blockLetters χ p ∧ j ≠ i := by
    intro j hj
    have hjK : j ∈ HXT84.keptLetters cs χ C p := by rw [hsplit]; simp [hj]
    refine ⟨(List.mem_filter.mp hjK).1, ?_⟩
    have hin : i ∉ R := by
      rw [hsplit, List.nodup_append] at hnodup
      exact (List.nodup_cons.mp hnodup.2.1).1
    exact fun he => hin (he ▸ hj)
  rw [retainedRoot_after_level hirr C hp hap hi hai, ite_eq_right haC, neg_one_smul]
  unfold HXT84.keptProd
  rw [keptWord_through_level C p, hsplit, cs.wordProd_append, cs.wordProd_append,
    cs.wordProd_cons, Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_mul_apply,
    Glue.geometricRepresentation_mul_apply, block_tail_fixes_root hi R hR,
    Glue.geometricRepresentation_simple_simpleRoot, map_neg, map_neg, neg_neg,
    ← Glue.geometricRepresentation_mul_apply, ← cs.wordProd_append]
  apply positiveRoot_of_reduced_prefix (R := R ++ HXT84.keptWord cs χ C (p + 1) (χ.order + 2))
  have hr := keptWord_isReduced hirr hC
  rw [keptWord_split C (show p + 1 ≤ χ.order + 2 by omega), keptWord_through_level C p,
    hsplit] at hr
  simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hr

omit [Fintype B] [Finite W] in
private theorem not_positive_neg {r : V} (hr : r ∈ positiveRoots cs)
    (hn : -r ∈ positiveRoots cs) : False :=
  (F73.Bridge.root_nonneg_or_nonpos cs hr.1).2 ⟨hr.2, fun i => by simpa using hn.2 i⟩

omit [Fintype B] [Finite W] in
private theorem simpleRoot_positive (i : B) : simpleRoot i ∈ positiveRoots cs := by
  refine ⟨⟨1, i, by simp⟩, fun j => ?_⟩
  by_cases h : j = i
  · subst j
    simp [simpleRoot]
  · simp [simpleRoot, Ne.symm h]

omit [Fintype B] [Finite W] in
private theorem stays_negative_on_reduced_word (L R : List B) (h : cs.IsReduced (L ++ R))
    {r : V} (hr : r ∈ positiveRoots cs) (hL : -(σ (cs.wordProd L)⁻¹ r) ∈ positiveRoots cs) :
    -(σ (cs.wordProd (L ++ R))⁻¹ r) ∈ positiveRoots cs := by
  induction R generalizing L with
  | nil => simpa using hL
  | cons i R ih =>
    have hred : cs.IsReduced ((L ++ [i]) ++ R) := by simpa [List.append_assoc] using h
    suffices hnext : -(σ (cs.wordProd (L ++ [i]))⁻¹ r) ∈ positiveRoots cs by
      simpa only [List.append_assoc, List.singleton_append] using ih (L ++ [i]) hred hnext
    have hne : -(σ (cs.wordProd L)⁻¹ r) ≠ simpleRoot i := by
      intro he
      have he' := congrArg (fun v => σ (cs.wordProd L) v) he
      rw [map_neg, Glue.geometricRepresentation_apply_inv_apply] at he'
      exact not_positive_neg hr (he'.symm ▸ positiveRoot_of_reduced_prefix hred)
    have hpos := F73.RootApi.simple_apply_mem_positiveRoots cs hL i hne
    rw [cs.wordProd_append, cs.wordProd_singleton, mul_inv_rev, cs.inv_simple,
      Glue.geometricRepresentation_mul_apply, ← map_neg]
    exact hpos

private theorem keptPrefix_stays_negative [DecidableEq B] (hirr : IsIrreducible M)
    {C : Finset V} (hC : C ∈ clusters χ) {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ χ.order + 2)
    {r : V} (hr : r ∈ positiveRoots cs)
    (hp : -(σ (HXT84.keptProd cs χ C 0 p)⁻¹ r) ∈ positiveRoots cs) :
    -(σ (HXT84.keptProd cs χ C 0 q)⁻¹ r) ∈ positiveRoots cs := by
  have hred := keptWord_isReduced hirr hC
  rw [keptWord_split C hq] at hred
  have hred' : cs.IsReduced (HXT84.keptWord cs χ C 0 q) := by
    simpa only [List.take_left] using hred.take (HXT84.keptWord cs χ C 0 q).length
  rw [keptWord_split C hpq] at hred'
  have he := stays_negative_on_reduced_word _ _ hred' hr hp
  rw [← keptWord_split C hpq] at he
  exact he

private theorem retainedWeight_pairing [DecidableEq B] (hirr : IsIrreducible M)
    {C : Finset V} (hC : C ∈ clusters χ) {b : V} (hb : b ∈ C) :
    ∃ i : B, retainedRoot (χ := χ) C b =
      σ (HXT84.keptProd cs χ C 0 (col χ b + 1)) (simpleRoot i) ∧
      ∀ r : V, G r (lpt χ b) =
        (1 / 2 : ℝ) * (σ (HXT84.keptProd cs χ C 0 (col χ b + 1))⁻¹ r) i := by
  classical
  have hbp := ((CpfApi.mem_gammaC_iff χ C).mp (HXP6S3Aux.mem_clusters_iff.mp hC).1).1 hb
  obtain ⟨p, ⟨hp, hbp'⟩, _⟩ := (F72.Rot.levelsL1_of cs hirr χ).2.1 b hbp
  obtain ⟨i, hi, hbi⟩ := (HXT84.lev_iff_posRoot cs hirr χ hp b).mp hbp'
  obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights cs
  have hg : IsG χ C b (lpt χ b) := fun d hd =>
    (beta_eq_pairing_on_face hirr (HXP6S3Aux.mem_clusters_iff.mp hC).1 hb hd).symm
  rw [HXP6S3Aux.col_eq_at_level hirr hp hbp']
  refine ⟨i, ?_, fun r => ?_⟩
  · simpa [hb] using retainedRoot_after_level hirr C hp hbp' hi hbi
  · rw [retainedTest_after_level hirr hC hp hbp' hi hbi hg ω hω,
      LinearMap.BilinForm.smul_right]
    congr 1
    let w := HXT84.keptProd cs χ C 0 (p + 1)
    calc
      G r (σ w (ω i)) = G (σ w⁻¹ r) (ω i) := by
        simpa only [Glue.geometricRepresentation_apply_inv_apply] using
          Glue.geometricForm_geometricRepresentation cs w (σ w⁻¹ r) (ω i)
      _ = _ := F44.Orth.form_weight hω _ i

omit [Fintype B] [Finite W] in
private theorem positiveRoot_of_positive_coord {r : V} (hr : r ∈ roots cs) {i : B}
    (hi : 0 < r i) : r ∈ positiveRoots cs := by
  refine ⟨hr, ?_⟩
  rcases (F73.Bridge.root_nonneg_or_nonpos cs hr).1 with h | h
  · exact h
  · exact (not_lt_of_ge (h i) hi).elim

private theorem retainedRoots_off_K_obtuse [DecidableEq B] (hirr : IsIrreducible M)
    {C : Finset V} (hC : C ∈ clusters χ) {a b : V}
    (ha : a ∈ C) (hb : b ∈ C) (haK : a ∉ Kset χ C) (hbK : b ∉ Kset χ C)
    (hab : a ≠ b) (habcol : col χ a ≤ col χ b) :
    G (retainedRoot (χ := χ) C a) (retainedRoot (χ := χ) C b) ≤ 0 := by
  classical
  let u := retainedRoot (χ := χ) C a
  let v := retainedRoot (χ := χ) C b
  let A := HXT84.keptProd cs χ C 0 (col χ a + 1)
  let D := HXT84.keptProd cs χ C 0 (col χ b + 1)
  obtain ⟨i, hi, hAi⟩ := retainedWeight_pairing hirr hC ha
  obtain ⟨j, hj, hDj⟩ := retainedWeight_pairing hirr hC hb
  change u = σ A (simpleRoot i) at hi
  change v = σ D (simpleRoot j) at hj
  have hu : -u ∈ positiveRoots cs := retainedRoot_negative_off_K hirr hC ha haK
  have hv : -v ∈ positiveRoots cs := retainedRoot_negative_off_K hirr hC hb hbK
  let m := G u v
  change m ≤ 0
  by_contra! hm
  let r := σ (rootRefl cs u) (-v)
  have hur : u ∈ roots cs := (Glue.neg_mem_roots_iff cs u).mp hu.1
  have hr : r ∈ roots cs := Glue.geometricRepresentation_mem_roots cs _ hv.1
  have he : r = (2 * m) • u - v := by
    rw [show r = σ (rootRefl cs u) (-v) by rfl, F73.RootApi.rootRefl_apply cs hur,
      map_neg, mul_neg, neg_smul]
    change -v - -((2 * m) • u) = _
    abel
  have haa : G u (lpt χ a) = 1 / 2 := by
    simpa [u] using retainedRoot_on_cluster hirr hC ha ha
  have habz : G u (lpt χ b) = 0 := by
    simpa [u, hab] using retainedRoot_on_cluster hirr hC ha hb
  have hbaz : G v (lpt χ a) = 0 := by
    simpa [v, Ne.symm hab] using retainedRoot_on_cluster hirr hC hb ha
  have hbb : G v (lpt χ b) = 1 / 2 := by
    simpa [v] using retainedRoot_on_cluster hirr hC hb hb
  have hra : 0 < G r (lpt χ a) := by
    rw [he, LinearMap.BilinForm.sub_left, LinearMap.BilinForm.smul_left, haa, hbaz]
    linarith
  have hrb : G r (lpt χ b) < 0 := by
    rw [he, LinearMap.BilinForm.sub_left, LinearMap.BilinForm.smul_left, habz, hbb]
    norm_num
  have hposA : σ A⁻¹ r ∈ positiveRoots cs := by
    apply positiveRoot_of_positive_coord (Glue.geometricRepresentation_mem_roots cs _ hr) (i := i)
    rw [hAi] at hra
    change 0 < (1 / 2 : ℝ) * (σ A⁻¹ r) i at hra
    linarith
  have hnegD : -(σ D⁻¹ r) ∈ positiveRoots cs := by
    apply positiveRoot_of_positive_coord ((Glue.neg_mem_roots_iff cs _).mpr
      (Glue.geometricRepresentation_mem_roots cs _ hr)) (i := j)
    rw [hDj] at hrb
    change (1 / 2 : ℝ) * (σ D⁻¹ r) j < 0 at hrb
    simp only [Finsupp.neg_apply]
    linarith
  have hbound : col χ b + 1 ≤ χ.order + 2 := by
    obtain ⟨p, ⟨hp, hbp⟩, _⟩ := (F72.Rot.levelsL1_of cs hirr χ).2.1 b
      (((CpfApi.mem_gammaC_iff χ C).mp (HXP6S3Aux.mem_clusters_iff.mp hC).1).1 hb)
    rw [HXP6S3Aux.col_eq_at_level hirr hp hbp]
    omega
  have hrpos : r ∈ positiveRoots cs := by
    rcases F73.RootApi.pos_or_neg_mem_positiveRoots cs hr with h | h
    · exact h
    · have hstart : -(σ A⁻¹ (-r)) ∈ positiveRoots cs := by simpa only [map_neg, neg_neg] using hposA
      have hend := keptPrefix_stays_negative hirr hC (Nat.succ_le_succ habcol) hbound h hstart
      exact (not_positive_neg (by simpa only [map_neg, neg_neg] using hend) hnegD).elim
  have huv : σ D⁻¹ u ∈ positiveRoots cs := by
    have hstart : -(σ A⁻¹ (-u)) ∈ positiveRoots cs := by
      simpa only [map_neg, neg_neg, hi, Glue.geometricRepresentation_inv_apply_apply] using
        (simpleRoot_positive (cs := cs) i)
    have h := keptPrefix_stays_negative hirr hC (Nat.succ_le_succ habcol) hbound hu hstart
    simpa only [map_neg, neg_neg] using h
  have hev : simpleRoot j = (1 : ℝ) • (-(σ D⁻¹ r)) + (2 * m) • (σ D⁻¹ u) := by
    rw [one_smul, he, map_sub, map_smul, hj, Glue.geometricRepresentation_inv_apply_apply]
    abel
  have hn : ∀ x ∈ positiveRoots cs, x ≠ simpleRoot j → x ∈ F73.rootsIn cs ⊤ := by
    intro x hx _
    rw [F73.rootsIn_top]
    exact hx.1
  have hn₁ : -(σ D⁻¹ r) ≠ simpleRoot j := by
    intro hx
    rw [hx] at hev
    rw [one_smul] at hev
    have hz : (2 * m) • (σ D⁻¹ u) = 0 := calc
      _ = simpleRoot j + (2 * m) • (σ D⁻¹ u) - simpleRoot j := by abel
      _ = _ := by rw [← hev, sub_self]
    have he0 := (smul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) hm.ne')
    have hf := F48.RootApi.geometricForm_root_self cs huv.1
    simp [he0] at hf
  have hn₂ : σ D⁻¹ u ≠ simpleRoot j := by
    intro hx
    have hx' := congrArg (fun z => σ D z) hx
    rw [Glue.geometricRepresentation_apply_inv_apply, ← hj] at hx'
    rw [hx'] at haa
    rw [hbaz] at haa
    norm_num at haa
  have hs : simpleRoot j ∈ F73.canonSimple cs ⊤ := by
    rw [F73.canonSimple_top]
    exact ⟨j, rfl⟩
  exact ((F73.RootApi.mem_canonSimple_iff cs ⊤ _).mp hs).2.2
    ⟨_, _, hn _ hnegD hn₁, hn _ huv hn₂, hnegD, huv, hn₁, hn₂,
      1, 2 * m, zero_lt_one, by positivity, hev⟩

private theorem positive_root_pairs_nonpos_off_K [DecidableEq B] (hirr : IsIrreducible M)
    {C : Finset V} (hC : C ∈ clusters χ) {r : V} (hr : r ∈ positiveRoots cs)
    (hrK : ∀ k ∈ Kset χ C, G r (lpt χ k) = 0) : ∀ b ∈ C, G r (lpt χ b) ≤ 0 := by
  classical
  let K := Kset χ C
  let R := retainedRoot (χ := χ) C
  have hob (b c : V) (hb : b ∈ C) (hc : c ∈ C) (hbk : b ∉ K) (hck : c ∉ K)
      (hne : b ≠ c) : G (R b) (R c) ≤ 0 := by
    rcases le_total (col χ b) (col χ c) with ht | ht
    · exact retainedRoots_off_K_obtuse hirr hC hb hc hbk hck hne ht
    · rw [Glue.geometricForm_comm]
      exact retainedRoots_off_K_obtuse hirr hC hc hb hck hbk (Ne.symm hne) ht
  by_contra! hn
  let S := (aPos cs).filter (fun z => z ∈ positiveRoots cs ∧
    (∀ k ∈ K, G z (lpt χ k) = 0) ∧ ∃ b ∈ C, 0 < G z (lpt χ b))
  have hrS : r ∈ S := Finset.mem_filter.mpr ⟨(mem_aPos cs r).mpr (Or.inl hr), hr, hrK, hn⟩
  let score (z : V) := ∑ i : B, z i
  obtain ⟨z, hz, hzmax⟩ := Finset.exists_max_image S score ⟨r, hrS⟩
  obtain ⟨hzP, hzK, hzpos⟩ := (Finset.mem_filter.mp hz).2
  let f (b : V) := 2 * G z (lpt χ b)
  let x := ∑ b ∈ C, (max (f b) 0) • R b
  let y := ∑ b ∈ C, (min (f b) 0) • R b
  have hxy : x + y = z := by
    rw [show x + y = ∑ b ∈ C, ((max (f b) 0) • R b + (min (f b) 0) • R b) from
      (Finset.sum_add_distrib).symm]
    simp only [← add_smul, max_add_min, add_zero, f, R]
    exact retainedRoot_expansion hirr hC z
  have hx : x ≠ 0 := by
    obtain ⟨b, hb, hbpos⟩ := hzpos
    intro he
    have hh := congrArg (fun w => G w (lpt χ b)) he
    change G (∑ c ∈ C, (max (f c) 0) • R c) (lpt χ b) = _ at hh
    rw [LinearMap.BilinForm.sum_left, Finset.sum_eq_single b] at hh
    · rw [LinearMap.BilinForm.smul_left, retainedRoot_on_cluster hirr hC hb hb,
        ite_eq_left rfl, LinearMap.BilinForm.zero_left] at hh
      have hh' : f b ≤ 0 := by linarith [le_max_left (f b) 0]
      exact (not_le_of_gt (mul_pos (by norm_num : (0 : ℝ) < 2) hbpos)) hh'
    · intro c hc hcb
      rw [LinearMap.BilinForm.smul_left, retainedRoot_on_cluster hirr hC hc hb,
        ite_eq_right hcb, mul_zero]
    · exact fun h => (h hb).elim
  have hcross : 0 ≤ G x y := by
    unfold x y
    rw [LinearMap.BilinForm.sum_left]
    apply Finset.sum_nonneg
    intro b hb
    rw [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.sum_right]
    by_cases hbpos : 0 < f b
    · apply mul_nonneg (le_max_right _ _)
      apply Finset.sum_nonneg
      intro c hc
      rw [LinearMap.BilinForm.smul_right]
      by_cases hcn : f c < 0
      · have hbk : b ∉ K := fun h => by simp [f, hzK b h] at hbpos
        have hck : c ∉ K := fun h => by simp [f, hzK c h] at hcn
        have hne : b ≠ c := fun h => not_lt_of_ge hbpos.le (h.symm ▸ hcn)
        exact mul_nonneg_of_nonpos_of_nonpos (min_le_right _ _) (hob b c hb hc hbk hck hne)
      · rw [min_eq_right (le_of_not_gt hcn), zero_mul]
    · rw [max_eq_right (le_of_not_gt hbpos), zero_mul]
  have hG : 0 < G x z := by
    rw [← hxy, map_add]
    exact add_pos_of_pos_of_nonneg (Glue.geometricForm_pos cs x hx) hcross
  obtain ⟨b, hb, hbpos, hbr⟩ : ∃ b ∈ C, 0 < f b ∧ 0 < G (R b) z := by
    by_contra! h
    unfold x at hG
    rw [LinearMap.BilinForm.sum_left] at hG
    exact (not_lt_of_ge (Finset.sum_nonpos fun b hb => by
      rw [LinearMap.BilinForm.smul_left]
      by_cases hbpos : 0 < f b
      · exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) (h b hb hbpos)
      · rw [max_eq_right (le_of_not_gt hbpos), zero_mul])) hG
  have hbK : b ∉ K := fun h => by simp [f, hzK b h] at hbpos
  have hwall := retainedRoot_negative_off_K hirr hC hb hbK
  have hRb : R b ∈ roots cs := (Glue.neg_mem_roots_iff cs _).mp hwall.1
  let z' := σ (rootRefl cs (R b)) z
  have hz'r : z' ∈ roots cs := Glue.geometricRepresentation_mem_roots cs _ hzP.1
  let d := 2 * G (R b) z
  have hd : 0 < d := mul_pos (by norm_num) hbr
  have hz'e : z' = z - d • R b := F73.RootApi.rootRefl_apply cs hRb z
  have hinc (i : B) : z i ≤ z' i := by
    have h := hwall.2 i
    rw [Finsupp.neg_apply, neg_nonneg] at h
    rw [hz'e, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    linarith only [mul_nonpos_of_nonneg_of_nonpos hd.le h]
  have hz'p : z' ∈ positiveRoots cs := ⟨hz'r, fun i => (hzP.2 i).trans (hinc i)⟩
  have hz'K (k : V) (hk : k ∈ K) : G z' (lpt χ k) = 0 := by
    have hkC : k ∈ C := (Finset.mem_filter.mp hk).1
    have hne : b ≠ k := fun ht => hbK (ht.symm ▸ hk)
    rw [hz'e, LinearMap.BilinForm.sub_left, LinearMap.BilinForm.smul_left,
      retainedRoot_on_cluster hirr hC hb hkC, ite_eq_right hne, mul_zero, hzK k hk, sub_zero]
  have hz'coord : 0 ≤ G z' (lpt χ b) := by
    obtain ⟨i, hi, hweight⟩ := retainedWeight_pairing hirr hC hb
    let w := HXT84.keptProd cs χ C 0 (col χ b + 1)
    have hp : σ w⁻¹ z ∈ positiveRoots cs := by
      apply positiveRoot_of_positive_coord (Glue.geometricRepresentation_mem_roots cs _ hzP.1) (i := i)
      have hform := hweight z
      change (G z) (lpt χ b) = (1 / 2 : ℝ) * (σ w⁻¹ z) i at hform
      change 0 < 2 * G z (lpt χ b) at hbpos
      linarith
    have hm : σ w⁻¹ z ≠ simpleRoot i := by
      intro he
      apply not_positive_neg hzP
      have h := congrArg (fun v => σ w v) he
      rw [Glue.geometricRepresentation_apply_inv_apply, ← hi] at h
      exact h.symm ▸ hwall
    have he : σ w⁻¹ z' = σ (cs.simple i) (σ w⁻¹ z) := by
      have hsi : simpleRoot i ∈ roots cs := ⟨1, i, by simp⟩
      have hc := F48.RootApi.rootRefl_conj cs hsi w
      rw [← hi, F48.RootApi.rootRefl_simpleRoot] at hc
      change σ w⁻¹ (σ (rootRefl cs (R b)) z) = _
      rw [show R b = retainedRoot C b from rfl, hc, ← Glue.geometricRepresentation_mul_apply,
        show w⁻¹ * (w * cs.simple i * w⁻¹) = cs.simple i * w⁻¹ by group,
        Glue.geometricRepresentation_mul_apply]
    rw [hweight]
    have hpos := (F73.RootApi.simple_apply_mem_positiveRoots cs hp i hm).2 i
    change 0 ≤ (1 / 2 : ℝ) * (σ w⁻¹ z') i
    rw [he]
    exact mul_nonneg (by norm_num) hpos
  have hz'ex : ∃ c ∈ C, 0 < G z' (lpt χ c) := by
    by_contra! h
    have hzero := le_antisymm (h b hb) hz'coord
    have hpair : 0 ≤ G (R b) z' := by
      rw [← retainedRoot_expansion hirr hC z', map_sum]
      apply Finset.sum_nonneg
      intro c hc
      rw [map_smul, smul_eq_mul]
      by_cases hcb : c = b
      · subst c
        rw [hzero, mul_zero, zero_mul]
      by_cases hcK : c ∈ K
      · rw [hz'K c hcK, mul_zero, zero_mul]
      exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (h c hc))
        (hob b c hb hc hbK hcK (Ne.symm hcb))
    rw [hz'e, map_sub, map_smul, smul_eq_mul,
      F48.RootApi.geometricForm_root_self cs hRb] at hpair
    dsimp only [d] at hpair
    linarith
  have hz'S : z' ∈ S := Finset.mem_filter.mpr
    ⟨(mem_aPos cs z').mpr (Or.inl hz'p), hz'p, hz'K, hz'ex⟩
  obtain ⟨i, hi⟩ : ∃ i, R b i < 0 := by
    by_contra! h
    exact not_positive_neg (show R b ∈ positiveRoots cs from ⟨hRb, h⟩) hwall
  have hlt : z i < z' i := by
    rw [hz'e, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    linarith only [mul_neg_of_pos_of_neg hd hi]
  exact (not_lt_of_ge (hzmax z' hz'S)) (Finset.sum_lt_sum (fun j _ => hinc j) ⟨i, Finset.mem_univ _, hlt⟩)

private theorem retainedRoot_before_level (hirr : IsIrreducible M) {C : Finset V}
    {a : V} {i : B} {p : ℕ} (hp : p ≤ χ.order + 1) (ha : a ∈ lev χ p)
    (hi : χ.colour i = decide (p % 2 = 1)) (hai : a = HXT84.posRoot cs χ p i)
    (haC : a ∉ C) : retainedRoot (χ := χ) C a =
      σ (HXT84.keptProd cs χ C 0 p) (simpleRoot i) := by
  classical
  have hiK : i ∈ HXT84.keptLetters cs χ C p :=
    List.mem_filter.mpr ⟨(HXT84.mem_blockLetters cs χ p i).mpr hi, by simpa [← hai] using haC⟩
  obtain ⟨L, R, hsplit⟩ := List.mem_iff_append.mp hiK
  have hnodup : (HXT84.keptLetters cs χ C p).Nodup := by
    unfold HXT84.keptLetters HXT84.blockLetters
    exact (Finset.nodup_toList _).filter _
  have hmem (j : B) (hj : j ∈ L ++ i :: R) : j ∈ HXT84.blockLetters χ p :=
    (List.mem_filter.mp (show j ∈ HXT84.keptLetters cs χ C p by rwa [hsplit])).1
  rw [hsplit, List.nodup_append] at hnodup
  have hL (j : B) (hj : j ∈ L) : j ∈ HXT84.blockLetters χ p ∧ j ≠ i := by
    refine ⟨hmem j (List.mem_append_left _ hj), ?_⟩
    intro he
    exact hnodup.2.2 j hj i (List.mem_cons_self ..) he
  have hR (j : B) (hj : j ∈ R) : j ∈ HXT84.blockLetters χ p ∧ j ≠ i := by
    refine ⟨hmem j (List.mem_append_right _ (List.mem_cons_of_mem _ hj)), ?_⟩
    exact fun he => (List.nodup_cons.mp hnodup.2.1).1 (he ▸ hj)
  rw [retainedRoot_after_level hirr C hp ha hi hai, ite_eq_right haC,
    HXT84.keptProd_succ cs χ C 0 p (Nat.zero_le _), Glue.geometricRepresentation_mul_apply,
    hsplit, cs.wordProd_append, Glue.geometricRepresentation_mul_apply, cs.wordProd_cons,
    Glue.geometricRepresentation_mul_apply, block_tail_fixes_root hi R hR,
    Glue.geometricRepresentation_simple_simpleRoot, map_neg, block_tail_fixes_root hi L hL,
    map_neg, neg_one_smul, neg_neg]

theorem test_difference_eq_retainedRoot [DecidableEq B] (hirr : IsIrreducible M)
    {C : Finset V} (hC : C ∈ clusters χ) {a g : V}
    (ha : a ∈ linkVerts χ (Kset χ C)) (haC : a ∉ C) (hg : IsG χ C a g) :
    lpt χ a - g = retainedRoot (χ := χ) C a := by
  classical
  have hCa := link_vertex_is_almost_positive ha
  have hr := retainedRoot_positive_off_cluster hirr hC hCa haC
  have hk := (linkVerts_iff_retainedRoot_perp hirr hC (Finset.filter_subset _ _) hCa
    (linkVerts_iff.mp ha).1).mp ha
  have hnon := positive_root_pairs_nonpos_off_K hirr hC hr hk
  have hlev := F72.Rot.levelsL1_of cs hirr χ
  obtain ⟨p, ⟨hp, hap⟩, _⟩ := hlev.2.1 a hCa
  have hap' := HXP6S3Aux.col_eq_at_level hirr hp hap
  apply HXP6JUAux.eq_of_cluster_pairings hirr hC
  intro b hb
  have hbp := ((CpfApi.mem_gammaC_iff χ C).mp (HXP6S3Aux.mem_clusters_iff.mp hC).1).1 hb
  obtain ⟨q, ⟨hq, hbq⟩, _⟩ := hlev.2.1 b hbp
  have hbq' := HXP6S3Aux.col_eq_at_level hirr hq hbq
  have hne : b ≠ a := fun he => haC (he ▸ hb)
  rw [map_sub, hg b hb, beta, Glue.geometricForm_comm (lpt χ b) (retainedRoot C a),
    retainedRoot_pairing hirr hC hCa hb, ite_eq_right haC, one_mul, hap', hbq']
  by_cases hgap : p + 2 ≤ q
  · rw [ite_eq_left hgap, ite_eq_right (by omega : ¬q ≤ p)]
    have hR := HXT42.rphi_eq_cox cs hirr χ (hgap.trans hq) hap
    rw [Glue.geometricForm_comm (lpt χ (Rphi χ a))]
    simp only [lpt, Glue.geometricForm_geometricRepresentation, hR, F44.Orth.xv_cox]
    rw [← map_sub, F44.Bridge.xv_sub]
  · rw [ite_eq_right hgap, Glue.geometricForm_comm (lpt χ a), sub_self]
    by_cases hq' : q < p
    · have hz : G (retainedRoot (χ := χ) C a) (lpt χ b) = 0 := by
        refine le_antisymm (hnon b hb) (le_of_not_gt fun hneg => ?_)
        obtain ⟨i, _, hweight⟩ := retainedWeight_pairing hirr hC hb
        have hlocal : -(σ (HXT84.keptProd cs χ C 0 (q + 1))⁻¹
            (retainedRoot (χ := χ) C a)) ∈ positiveRoots cs := by
          apply positiveRoot_of_positive_coord ((Glue.neg_mem_roots_iff cs _).mpr
            (Glue.geometricRepresentation_mem_roots cs _ hr.1)) (i := i)
          rw [hweight, hbq'] at hneg
          simp only [Finsupp.neg_apply]
          linarith
        have hlate := keptPrefix_stays_negative hirr hC (show q + 1 ≤ p by omega)
          (show p ≤ χ.order + 2 by omega) hr hlocal
        obtain ⟨j, hj, hae⟩ := (HXT84.lev_iff_posRoot cs hirr χ hp a).mp hap
        rw [retainedRoot_before_level hirr hp hap hj hae haC,
          Glue.geometricRepresentation_inv_apply_apply] at hlate
        exact not_positive_neg (simpleRoot_positive j) hlate
      rw [retainedRoot_pairing hirr hC hCa hb, ite_eq_right haC, one_mul, hap', hbq'] at hz
      exact hz.symm
    · rcases (show q = p ∨ q = p + 1 by omega) with hq' | hq'
      · rw [ite_eq_left (by omega : q ≤ p),
          HXT90.form_xv_eq_zero_of_lev_adj cs hirr χ (HXT62.cluster_pairwise cs hirr χ)
            hp (by omega : q ≤ p) (by omega : p ≤ q + 1) hap hbq (Ne.symm hne), neg_zero]
      · rw [ite_eq_right (by omega : ¬q ≤ p),
          HXT90.form_xv_eq_zero_of_lev_adj cs hirr χ (HXT62.cluster_pairwise cs hirr χ)
            hq (by omega : p ≤ q) (by omega : q ≤ p + 1) hbq hap hne]

omit [Finite W] in
private theorem block_preserves_positive {p : ℕ} {r : V} (hr : r ∈ positiveRoots cs)
    (L : List B) (hL : ∀ j ∈ L, j ∈ HXT84.blockLetters χ p) (hn : L.Nodup)
    (hrL : ∀ j ∈ L, r ≠ simpleRoot j) : σ (cs.wordProd L) r ∈ positiveRoots cs := by
  induction L with
  | nil => simpa using hr
  | cons i L ih =>
    have hi := (HXT84.mem_blockLetters cs χ p i).mp (hL i (List.mem_cons_self ..))
    obtain ⟨hin, hnd⟩ := List.nodup_cons.mp hn
    rw [cs.wordProd_cons, Glue.geometricRepresentation_mul_apply]
    apply F73.RootApi.simple_apply_mem_positiveRoots cs
    · exact ih (fun j hj => hL j (List.mem_cons_of_mem _ hj)) hnd
        (fun j hj => hrL j (List.mem_cons_of_mem _ hj))
    · intro he
      apply hrL i (List.mem_cons_self ..)
      have h := congrArg (fun v => σ (cs.wordProd L)⁻¹ v) he
      rw [Glue.geometricRepresentation_inv_apply_apply, ← cs.wordProd_reverse] at h
      rw [block_tail_fixes_root hi L.reverse] at h
      · exact h
      · intro j hj
        have hj' := List.mem_reverse.mp hj
        exact ⟨hL j (List.mem_cons_of_mem _ hj'), fun he => hin (he ▸ hj')⟩

/-- Every positive root perpendicular to the fixed face occurs at a position in its link. -/
theorem exists_link_vertex_of_positive_root [DecidableEq B] (hirr : IsIrreducible M)
    {C K : Finset V} (hC : C ∈ clusters χ) (hKC : K ⊆ C) {r : V}
    (hr : r ∈ positiveRoots cs) (hrK : ∀ k ∈ K, G r (lpt χ k) = 0) :
    ∃ a ∈ linkVerts χ K, a ∉ C ∧ retainedRoot (χ := χ) C a = r := by
  classical
  let d (p : ℕ) := σ (HXT84.keptProd cs χ C 0 p)⁻¹ r
  have hlast : -d (χ.order + 2) ∈ positiveRoots cs := by
    have hprod : HXT84.keptProd cs χ C 0 (χ.order + 2) = longest cs Set.univ := by
      unfold HXT84.keptProd
      rw [F81.PlugBru.keptWord_eq84]
      exact (F81.clusterIsFacet_all F81.hx84 F81.hx85 F81.hx86 F81.hx87 F81.hx89 F81.hx103
        F81.hx104 F81.hx105 F81.hx106 F81.hx107 F81.hx108 F81.hx120 F81.hx121 F81.hx122
        F81.hx123 F81.hx124 B W M cs hirr χ C (HXP6S3Aux.mem_clusters_iff.mp hC)).2
    have hinv : (longest cs Set.univ)⁻¹ = longest cs Set.univ := F9.Glue.longest_inv cs
    have hneg : ∀ i, σ (longest cs Set.univ) r i ≤ 0 := by
      have h := Set.mem_image_of_mem (fun b => σ (longest cs Set.univ) b) hr
      have hs : (fun b => σ (longest cs Set.univ) b) '' positiveRoots cs =
          {b | b ∈ roots cs ∧ ∀ i, b i ≤ 0} := (F9.Glue.longest_roots_univ cs).1
      rw [hs] at h
      exact h.2
    change -σ (HXT84.keptProd cs χ C 0 (χ.order + 2))⁻¹ r ∈ positiveRoots cs
    rw [hprod, hinv]
    exact ⟨(Glue.neg_mem_roots_iff cs _).mpr (Glue.geometricRepresentation_mem_roots cs _ hr.1),
      fun i => by simpa using hneg i⟩
  have hex : ∃ n : ℕ, -d n ∈ positiveRoots cs := ⟨_, hlast⟩
  let q := Nat.find hex
  have hq : -d q ∈ positiveRoots cs := Nat.find_spec hex
  have hqle : q ≤ χ.order + 2 := Nat.find_min' hex hlast
  have hq0 : q ≠ 0 := by
    intro he
    have hd0 : d 0 = r := by simp [d, HXT84.keptProd, HXT84.keptWord]
    exact not_positive_neg hr (by simpa only [he, hd0] using hq)
  obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero hq0
  have hpl : p ≤ χ.order + 1 := by omega
  have hdq : -d (p + 1) ∈ positiveRoots cs := by simpa [hp] using hq
  have hdp : d p ∈ positiveRoots cs := by
    rcases F73.RootApi.pos_or_neg_mem_positiveRoots cs
      (Glue.geometricRepresentation_mem_roots cs (HXT84.keptProd cs χ C 0 p)⁻¹ hr.1) with h | h
    · exact h
    · exact (Nat.find_min hex (by change p < q; omega) h).elim
  let L := HXT84.keptLetters cs χ C p
  have hd_step : d (p + 1) = σ (cs.wordProd L.reverse) (d p) := by
    change σ (HXT84.keptProd cs χ C 0 (p + 1))⁻¹ r =
      σ (cs.wordProd L.reverse) (σ (HXT84.keptProd cs χ C 0 p)⁻¹ r)
    rw [HXT84.keptProd_succ cs χ C 0 p (Nat.zero_le _), mul_inv_rev,
      Glue.geometricRepresentation_mul_apply, cs.wordProd_reverse]
  obtain ⟨i, hi, hei⟩ : ∃ i ∈ L, d p = simpleRoot i := by
    by_contra! hn
    have hnd : L.Nodup := by
      unfold L HXT84.keptLetters HXT84.blockLetters
      exact (Finset.nodup_toList _).filter _
    have h := block_preserves_positive hdp L.reverse
      (fun j hj => (List.mem_filter.mp (show j ∈ L from List.mem_reverse.mp hj)).1)
      (List.nodup_reverse.mpr hnd) (fun j hj => hn j (List.mem_reverse.mp hj))
    exact not_positive_neg (hd_step.symm ▸ h) hdq
  have hic := (HXT84.mem_blockLetters cs χ p i).mp (List.mem_filter.mp hi).1
  let a := HXT84.posRoot cs χ p i
  have hap : a ∈ lev χ p := (HXT84.lev_iff_posRoot cs hirr χ hpl a).mpr ⟨i, hic, rfl⟩
  have ha := (F72.Rot.levelsL1_of cs hirr χ).1 p hpl hap
  have haC : a ∉ C := by
    unfold L HXT84.keptLetters at hi
    simp only [List.mem_filter, decide_eq_true_eq] at hi
    exact hi.2
  have he : retainedRoot (χ := χ) C a = r := by
    rw [retainedRoot_before_level hirr hpl hap hic rfl haC, ← hei]
    exact Glue.geometricRepresentation_apply_inv_apply cs _ _
  refine ⟨a, (linkVerts_iff_retainedRoot_perp hirr hC hKC ha (fun h => haC (hKC h))).mpr ?_, haC, he⟩
  simpa only [he] using hrK

theorem retainedRoot_injOn_linkVerts [DecidableEq B] (hirr : IsIrreducible M)
    {C : Finset V} (hC : C ∈ clusters χ) :
    Set.InjOn (retainedRoot (χ := χ) C) (linkVerts χ (Kset χ C) : Set V) := by
  classical
  intro a ha b hb he
  have haP := link_vertex_is_almost_positive ha
  have hbP := link_vertex_is_almost_positive hb
  by_cases haC : a ∈ C <;> by_cases hbC : b ∈ C
  · by_contra hn
    have h := congrArg (G (lpt χ a)) he
    rw [Glue.geometricForm_comm (lpt χ a) (retainedRoot C a),
      Glue.geometricForm_comm (lpt χ a) (retainedRoot C b), retainedRoot_on_cluster hirr hC haC haC,
      retainedRoot_on_cluster hirr hC hbC haC, ite_eq_left rfl, ite_eq_right (Ne.symm hn)] at h
    norm_num at h
  · exact (not_positive_neg (retainedRoot_positive_off_cluster hirr hC hbP hbC)
      (he ▸ retainedRoot_negative_off_K hirr hC haC (linkVerts_iff.mp ha).1)).elim
  · exact (not_positive_neg (retainedRoot_positive_off_cluster hirr hC haP haC)
      (he.symm ▸ retainedRoot_negative_off_K hirr hC hbC (linkVerts_iff.mp hb).1)).elim
  · have hlev := F72.Rot.levelsL1_of cs hirr χ
    obtain ⟨p, ⟨hp, hap⟩, _⟩ := hlev.2.1 a haP
    obtain ⟨q, ⟨hq, hbq⟩, _⟩ := hlev.2.1 b hbP
    obtain ⟨i, hi, hai⟩ := (HXT84.lev_iff_posRoot cs hirr χ hp a).mp hap
    obtain ⟨j, hj, hbj⟩ := (HXT84.lev_iff_posRoot cs hirr χ hq b).mp hbq
    have hpa := retainedRoot_before_level hirr hp hap hi hai haC
    have hqb := retainedRoot_before_level hirr hq hbq hj hbj hbC
    have hra := retainedRoot_positive_off_cluster hirr hC haP haC
    have hrb := retainedRoot_positive_off_cluster hirr hC hbP hbC
    have hafter_a := retainedRoot_after_level hirr C hp hap hi hai
    have hafter_b := retainedRoot_after_level hirr C hq hbq hj hbj
    rcases lt_trichotomy p q with hpq | hpq | hpq
    · have haNeg : -(σ (HXT84.keptProd cs χ C 0 (p + 1))⁻¹
          (retainedRoot (χ := χ) C a)) ∈ positiveRoots cs := by
        rw [hafter_a, ite_eq_right haC, neg_one_smul, map_neg,
          Glue.geometricRepresentation_inv_apply_apply, neg_neg]
        exact simpleRoot_positive i
      have hbad := keptPrefix_stays_negative hirr hC hpq (show q ≤ χ.order + 2 by omega) hra haNeg
      rw [he, hqb, Glue.geometricRepresentation_inv_apply_apply] at hbad
      exact (not_positive_neg (simpleRoot_positive j) hbad).elim
    · subst q
      rw [hpa, hqb] at he
      have hh := Glue.geometricRepresentation_apply_injective cs _ he
      have hij : i = j := by
        by_contra hn
        have h := congrArg (fun z : V => z i) hh
        simp [simpleRoot, Ne.symm hn] at h
      rw [hai, hbj, hij]
    · have hbNeg : -(σ (HXT84.keptProd cs χ C 0 (q + 1))⁻¹
          (retainedRoot (χ := χ) C b)) ∈ positiveRoots cs := by
        rw [hafter_b, ite_eq_right hbC, neg_one_smul, map_neg,
          Glue.geometricRepresentation_inv_apply_apply, neg_neg]
        exact simpleRoot_positive j
      have hbad := keptPrefix_stays_negative hirr hC hpq (show p ≤ χ.order + 2 by omega) hrb hbNeg
      rw [← he, hpa, Glue.geometricRepresentation_inv_apply_apply] at hbad
      exact (not_positive_neg (simpleRoot_positive i) hbad).elim

theorem test_differences_bijOn_positive_perp [DecidableEq B] (hirr : IsIrreducible M)
    {C : Finset V} (hC : C ∈ clusters χ) (g : V → V)
    (hg : ∀ a ∈ linkVerts χ (Kset χ C), IsG χ C a (g a)) :
    Set.BijOn (fun a => lpt χ a - g a)
      ((linkVerts χ (Kset χ C) : Set V) \ (C : Set V))
      {r | r ∈ positiveRoots cs ∧ ∀ k ∈ Kset χ C, G r (lpt χ k) = 0} := by
  classical
  have hsub : Kset χ C ⊆ C := Finset.filter_subset _ _
  have he (a : V) (ha : a ∈ linkVerts χ (Kset χ C)) (haC : a ∉ C) :
      lpt χ a - g a = retainedRoot (χ := χ) C a :=
    test_difference_eq_retainedRoot hirr hC ha haC (hg a ha)
  refine ⟨?_, ?_, ?_⟩
  · rintro a ⟨ha, haC⟩
    change lpt χ a - g a ∈ positiveRoots cs ∧
      ∀ k ∈ Kset χ C, G (lpt χ a - g a) (lpt χ k) = 0
    rw [he a ha haC]
    have hap := link_vertex_is_almost_positive ha
    exact ⟨retainedRoot_positive_off_cluster hirr hC hap haC,
      (linkVerts_iff_retainedRoot_perp hirr hC hsub hap (linkVerts_iff.mp ha).1).mp ha⟩
  · rintro a ⟨ha, haC⟩ b ⟨hb, hbC⟩ h
    exact retainedRoot_injOn_linkVerts hirr hC ha hb ((he a ha haC).symm.trans (h.trans (he b hb hbC)))
  · rintro r ⟨hr, hrK⟩
    obtain ⟨a, ha, haC, hr'⟩ := exists_link_vertex_of_positive_root hirr hC hsub hr hrK
    exact ⟨a, ⟨ha, haC⟩, (he a ha haC).trans hr'⟩

end HXP6SQIAux

theorem P6SQI.unitProof_P6SQI : P6SQI.UNIT_P6SQI := by
  classical
  intro B W _ _ M _ _ cs hirr hcryst χ C0 hC0
  by_cases hK : P6SQI.Kset χ C0 = C0
  · have hlink : P6SQI.linkVerts χ (P6SQI.Kset χ C0) = ∅ := by
      rw [hK]
      exact HXP6SQIAux.linkVerts_eq_empty_of_cluster hC0
    refine ⟨id, Set.bijOn_id _, ?_, ?_⟩
    · intro t _
      simp
    · intro a ha
      simp [hlink] at ha
  · by_cases hKempty : P6SQI.Kset χ C0 = ∅
    · have hlast := HXP6SQIAux.terminal_of_empty_K hirr hC0 hKempty
      have hlink : P6SQI.linkVerts χ (P6SQI.Kset χ C0) = F16.aPos cs := by
        rw [hKempty]
        exact HXP6SQIAux.linkVerts_empty_eq_aPos
      refine ⟨F16.Rphi χ, ?_, ?_, ?_⟩
      · rw [hlink]
        exact F44.Bridge.rphi_bijOn cs χ
      · intro t ht
        rw [hlink] at ht
        rw [hKempty, Finset.union_empty, Finset.union_empty]
        exact HXP6SQIAux.rotation_preserves_faces ht
      · intro a ha g hg
        rw [hlink] at ha
        have h := HXP6SQIAux.signed_rotation_of_terminal_cluster hirr hC0 hlast ha hg
        by_cases hac : a ∈ C0 <;> simp [h, hac]
    · let K := P6SQI.Kset χ C0
      have hKC : K ⊆ C0 := Finset.filter_subset _ _
      have hex (a : B →₀ ℝ) (ha : a ∈ P6SQI.linkVerts χ K) : ∃ g, P6SQI.IsG χ C0 a g := by
        obtain ⟨ρ, hρ, _⟩ := HXP6SQIAux.exists_isG_in_link hirr hC0 hKC ha
        exact ⟨_, hρ⟩
      let g (a : B →₀ ℝ) := if ha : a ∈ P6SQI.linkVerts χ K then (hex a ha).choose else 0
      let u (a : B →₀ ℝ) := (if a ∈ C0 then (-1 : ℝ) else 1) • g a
      have hg (a : B →₀ ℝ) (ha : a ∈ P6SQI.linkVerts χ K) : P6SQI.IsG χ C0 a (g a) := by
        change P6SQI.IsG χ C0 a (if h : a ∈ P6SQI.linkVerts χ K then (hex a h).choose else 0)
        rw [dite_eq_left ha]
        exact (hex a ha).choose_spec
      obtain ⟨star, hbij, hfaces, hsigned⟩ :=
        HXP6SQIAux.lift_cluster_images (χ := χ) hirr (K := K) u (by
          by_cases hcard : K.card + 1 = Fintype.card B
          · apply HXP6SQIAux.signed_cluster_images_at_ridge hirr hC0 rfl hcard g u hg
            intro a
            by_cases hac : a ∈ C0 <;> simp [u, hac]
          · have hnonterminal (a : B →₀ ℝ) (ha : a ∈ P6SQI.linkVerts χ K) (han : a ∉ C0) :
                P6V.col χ a < χ.order := Nat.lt_of_not_ge
              (fun h => han (HXP6SQIAux.terminal_link_vertex_mem_cluster hirr hC0 ha h))
            let V := B →₀ ℝ
            let G := F16.CoxeterMatrix.geometricForm M
            let σ := F16.CoxeterSystem.geometricRepresentation cs
            let l := P6V.lpt χ
            let S := Submodule.span ℝ (l '' (K : Set V))
            let U := G.orthogonal S
            let L := P6SQI.linkVerts χ K
            let J := C0 \ K
            let R := HXP6SQIAux.retainedRoot (χ := χ) C0
            let d (p : ℕ) := HXT84.keptProd cs χ C0 0 p
            let Q := {r : V | r ∈ F16.roots cs ∧ r ∈ U}
            let P (p : ℕ) := {r : V | r ∈ Q ∧ σ (d p)⁻¹ r ∈ F16.positiveRoots cs}
            have swap (x y : V) : G x y = G y x := F16.Glue.geometricForm_comm _ _
            have invpair (w : W) (x y : V) : G (σ w⁻¹ x) y = G x (σ w y) := by
              simpa only [σ, F16.Glue.geometricRepresentation_apply_inv_apply] using
                (F16.Glue.geometricForm_geometricRepresentation cs w (σ w⁻¹ x) y).symm
            have upair (r : V) : r ∈ U ↔ ∀ k ∈ K, G r (l k) = 0 := by
              change (∀ x ∈ S, G x r = 0) ↔ _
              constructor
              · intro h k hk
                rw [swap]
                exact h _ (Submodule.subset_span ⟨k, hk, rfl⟩)
              · intro h x hx
                rw [swap]
                have hs : S ≤ LinearMap.ker (G r) := by
                  apply Submodule.span_le.mpr
                  rintro _ ⟨k, hk, rfl⟩
                  exact LinearMap.mem_ker.mpr (h k hk)
                exact LinearMap.mem_ker.mp (hs hx)
            have qneg (r : V) (hr : r ∈ Q) : -r ∈ Q :=
              ⟨(F16.Glue.neg_mem_roots_iff cs _).mpr hr.1, U.neg_mem hr.2⟩
            let E := {w : W | ∀ k ∈ K, σ w (l k) = l k}
            have eone : (1 : W) ∈ E := by intro k _; simp [σ]
            have emul (x y : W) (hx : x ∈ E) (hy : y ∈ E) : x * y ∈ E := by
              intro k hk
              rw [F16.Glue.geometricRepresentation_mul_apply, hy k hk, hx k hk]
            have einv (w : W) (hw : w ∈ E) : w⁻¹ ∈ E := by
              intro k hk
              conv_rhs => rw [← F16.Glue.geometricRepresentation_inv_apply_apply cs w (l k), hw k hk]
            have eqQ (w : W) (hw : w ∈ E) {r : V} (hr : r ∈ Q) : σ w r ∈ Q := by
              refine ⟨F16.Glue.geometricRepresentation_mem_roots cs w hr.1, (upair _).mpr ?_⟩
              intro k hk
              calc
                G (σ w r) (l k) = G (σ w r) (σ w (l k)) := by rw [hw k hk]
                _ = _ := (F16.Glue.geometricForm_geometricRepresentation cs w r (l k)).trans
                  ((upair _).mp hr.2 k hk)
            have reflE (r : V) (hr : r ∈ Q) : F16.rootRefl cs r ∈ E := by
              intro k hk
              rw [F73.RootApi.rootRefl_apply cs hr.1, (upair _).mp hr.2 k hk]
              simp
            let I (p : ℕ) := (HXT84.keptLetters cs χ C0 p).filter
              (fun i => decide (σ (d p) (F16.simpleRoot i) ∈ U))
            let N (p : ℕ) := (HXT84.keptLetters cs χ C0 p).filter
              (fun i => !decide (σ (d p) (F16.simpleRoot i) ∈ U))
            let t (p : ℕ) := d p * cs.wordProd (I p) * (d p)⁻¹
            have it (p : ℕ) (i : B) (hi : i ∈ I p) :
                σ (d p) (F16.simpleRoot i) ∈ Q :=
              ⟨⟨d p, i, rfl⟩, of_decide_eq_true (List.mem_filter.mp hi).2⟩
            have conjSimple (w : W) (i : B) :
                F16.rootRefl cs (σ w (F16.simpleRoot i)) = w * cs.simple i * w⁻¹ := by
              rw [F48.RootApi.rootRefl_conj cs (show F16.simpleRoot i ∈ F16.roots cs from
                ⟨1, i, by simp⟩), F48.RootApi.rootRefl_simpleRoot]
            have tfix (p : ℕ) : t p ∈ E := by
              have h (A : List B) (hA : ∀ i ∈ A, i ∈ I p) : d p * cs.wordProd A * (d p)⁻¹ ∈ E := by
                induction A with
                | nil => simpa using eone
                | cons i A ih =>
                  rw [cs.wordProd_cons, show d p * (cs.simple i * cs.wordProd A) * (d p)⁻¹ =
                    (d p * cs.simple i * (d p)⁻¹) * (d p * cs.wordProd A * (d p)⁻¹) by group,
                    ← conjSimple]
                  exact emul _ _ (reflE _ (it p i (hA i (by simp))))
                    (ih (fun j hj => hA j (List.mem_cons_of_mem _ hj)))
              exact h (I p) (fun _ h => h)
            have tpos (p : ℕ) (r : V) (hr : r ∈ Q) :
                r ∈ P (p + 1) ↔ σ (t p)⁻¹ r ∈ P p := by
              let z := σ (t p)⁻¹ r
              let v := σ (d p)⁻¹ z
              have hz : z ∈ Q := eqQ _ (einv _ (tfix p)) hr
              have hv : v ∈ F16.roots cs := F16.Glue.geometricRepresentation_mem_roots cs _ hz.1
              have hpart : cs.wordProd (I p) * cs.wordProd (N p) =
                  cs.wordProd (HXT84.keptLetters cs χ C0 p) :=
                HXT84.word_partition cs _ _ (fun _ ha _ hb =>
                  HXT84.block_comm cs χ p _ (List.mem_filter.mp ha).1 _ (List.mem_filter.mp hb).1)
              have hd : d (p + 1) = ((t p) * d p) * cs.wordProd (N p) := by
                change HXT84.keptProd cs χ C0 0 (p + 1) = _
                rw [HXT84.keptProd_succ cs χ C0 0 p (Nat.zero_le _), ← hpart]
                dsimp only [t]
                group <;> rfl
              have hneg (i : B) (hi : i ∈ N p) : σ (d p) (F16.simpleRoot i) ∉ U := by
                have h : (!decide (σ (d p) (F16.simpleRoot i) ∈ U)) = true := (List.mem_filter.mp hi).2
                simpa using h
              have hne (i : B) (hi : i ∈ N p) : v ≠ F16.simpleRoot i ∧ -v ≠ F16.simpleRoot i := by
                have hz' : σ (d p) v = z := F16.Glue.geometricRepresentation_apply_inv_apply cs _ _
                constructor
                · intro h
                  exact hneg i hi (by rw [← h, hz']; exact hz.2)
                · intro h
                  exact hneg i hi (by rw [← h, map_neg, hz']; exact U.neg_mem hz.2)
              have hmem (i : B) (hi : i ∈ (N p).reverse) : i ∈ HXT84.blockLetters χ p :=
                (List.mem_filter.mp (show i ∈ HXT84.keptLetters cs χ C0 p from
                  (List.mem_filter.mp (show i ∈ N p from List.mem_reverse.mp hi)).1)).1
              have hnd : (N p).reverse.Nodup := by
                apply List.nodup_reverse.mpr
                unfold N HXT84.keptLetters HXT84.blockLetters
                exact ((Finset.nodup_toList _).filter _).filter _
              change (r ∈ Q ∧ σ (d (p + 1))⁻¹ r ∈ F16.positiveRoots cs) ↔
                (z ∈ Q ∧ v ∈ F16.positiveRoots cs)
              simp only [hr, hz, true_and]
              rw [hd, mul_inv_rev, mul_inv_rev, F16.Glue.geometricRepresentation_mul_apply,
                F16.Glue.geometricRepresentation_mul_apply, ← cs.wordProd_reverse]
              change σ (cs.wordProd (N p).reverse) v ∈ F16.positiveRoots cs ↔ v ∈ F16.positiveRoots cs
              refine ⟨fun h => ?_, fun h => HXP6SQIAux.block_preserves_positive h _ hmem hnd
                (fun i hi => (hne i (List.mem_reverse.mp hi)).1)⟩
              rcases F73.RootApi.pos_or_neg_mem_positiveRoots cs hv with hv' | hv'
              · exact hv'
              · have hf := HXP6SQIAux.block_preserves_positive hv' _ hmem hnd
                  (fun i hi => (hne i (List.mem_reverse.mp hi)).2)
                exact (HXP6SQIAux.not_positive_neg h (by simpa only [map_neg] using hf)).elim
            let w (p : ℕ) : W := Nat.rec 1 (fun q x => t q * x) p
            have wfix (p : ℕ) : w p ∈ E := by
              induction p with
              | zero => exact eone
              | succ p ih => exact emul _ _ (tfix p) ih
            have wpos (p : ℕ) (r : V) (hr : r ∈ Q) :
                r ∈ P p ↔ σ (w p)⁻¹ r ∈ F16.positiveRoots cs := by
              induction p generalizing r with
              | zero =>
                have hd : d 0 = 1 := by simp [d, HXT84.keptProd, HXT84.keptWord]
                simp [P, hd, w, σ, hr]
              | succ p ih =>
                rw [tpos p r hr, ih _ (eqQ _ (einv _ (tfix p)) hr)]
                change _ ↔ σ (t p * w p)⁻¹ r ∈ F16.positiveRoots cs
                rw [mul_inv_rev (t p) (w p), F16.Glue.geometricRepresentation_mul_apply cs (w p)⁻¹ (t p)⁻¹ r]
            let A (p : ℕ) (b : V) := σ (w p) (-R b)
            let H (p : ℕ) (b : V) := σ (w p) (-l b)
            have jC (b : V) (hb : b ∈ J) : b ∈ C0 := (Finset.mem_sdiff.mp hb).1
            have jK (b : V) (hb : b ∈ J) : b ∉ K := (Finset.mem_sdiff.mp hb).2
            have rotU (s : W) (hs : s ∈ E) (r : V) (hr : r ∈ U) : σ s r ∈ U := by
              apply (upair _).mpr
              intro k hk
              calc
                G (σ s r) (l k) = G (σ s r) (σ s (l k)) := by rw [hs k hk]
                _ = _ := (F16.Glue.geometricForm_geometricRepresentation cs s r (l k)).trans
                  ((upair _).mp hr k hk)
            have baseU (b : V) (hb : b ∈ J) : R b ∈ U := by
              apply (upair _).mpr
              intro k hk
              have hn : b ≠ k := fun he => jK b hb (he.symm ▸ hk)
              exact (HXP6SQIAux.retainedRoot_on_cluster hirr hC0 (jC b hb) (hKC hk)).trans
                (ite_eq_right hn)
            have basePos (b : V) (hb : b ∈ J) : -R b ∈ F16.positiveRoots cs :=
              HXP6SQIAux.retainedRoot_negative_off_K hirr hC0 (jC b hb) (jK b hb)
            have framePos (p : ℕ) (b : V) (hb : b ∈ J) : A p b ∈ P p := by
              have hq : A p b ∈ Q := eqQ _ (wfix p) ⟨(basePos b hb).1, U.neg_mem (baseU b hb)⟩
              apply (wpos _ _ hq).mpr
              change σ (w p)⁻¹ (σ (w p) (-R b)) ∈ F16.positiveRoots cs
              rw [F16.Glue.geometricRepresentation_inv_apply_apply]
              exact basePos b hb
            have frame_pair (p : ℕ) {b c : V} (hb : b ∈ J) (hc : c ∈ J) :
                G (A p b) (H p c) = if b = c then (1 / 2 : ℝ) else 0 := by
              change G (σ (w p) (-R b)) (σ (w p) (-l c)) = _
              rw [F16.Glue.geometricForm_geometricRepresentation, LinearMap.BilinForm.neg_left,
                LinearMap.BilinForm.neg_right, neg_neg]
              have h := HXP6SQIAux.retainedRoot_on_cluster hirr hC0 (jC b hb) (jC c hc)
              by_cases he : b = c <;> simpa only [he, ite_true, ite_false] using h
            have base_expand (r : V) (hr : r ∈ U) : ∑ b ∈ J, (2 * G r (l b)) • R b = r := by
              calc
                _ = ∑ b ∈ C0, (2 * G r (l b)) • R b := by
                  apply Finset.sum_subset (Finset.sdiff_subset)
                  intro b hb hbj
                  have hk : b ∈ K := by
                    by_contra hn
                    exact hbj (Finset.mem_sdiff.mpr ⟨hb, hn⟩)
                  rw [(upair _).mp hr b hk, mul_zero, zero_smul]
                _ = r := HXP6SQIAux.retainedRoot_expansion hirr hC0 r
            have frame_expand (p : ℕ) (r : V) (hr : r ∈ U) :
                ∑ b ∈ J, (2 * G r (H p b)) • A p b = r := by
              have h := congrArg (fun x => σ (w p) x)
                (base_expand (σ (w p)⁻¹ r) (rotU _ (einv _ (wfix p)) _ hr))
              rw [F16.Glue.geometricRepresentation_apply_inv_apply, map_sum] at h
              calc
                _ = ∑ b ∈ J, σ (w p) ((2 * G (σ (w p)⁻¹ r) (l b)) • R b) := by
                  apply Finset.sum_congr rfl
                  intro b _
                  simp only [map_smul, H, A, invpair, map_neg, mul_neg, neg_smul, smul_neg, neg_neg]
                _ = r := h
            have frame_nonneg (p : ℕ) (r : V) (hr : r ∈ P p) (b : V) (hb : b ∈ J) :
                0 ≤ G r (H p b) := by
              change 0 ≤ G r (σ (w p) (-l b))
              rw [← invpair, map_neg, neg_nonneg]
              have hp := (wpos p r hr.1).mp hr
              have hu := (upair _).mp (rotU _ (einv _ (wfix p)) _ hr.1.2)
              exact HXP6SQIAux.positive_root_pairs_nonpos_off_K hirr hC0 hp hu b (jC b hb)
            have frame_simple (p : ℕ) (r : V) (hr : r ∈ P p)
                (hs : ∀ b ∈ J, A p b ≠ r → σ (F16.rootRefl cs r) (A p b) ∈ P p) :
                ∃ b ∈ J, A p b = r := by
              by_contra! hn
              let f (x : V) := σ (d p)⁻¹ (σ (F16.rootRefl cs r) x)
              have h := congrArg f (frame_expand p r hr.1.2)
              have hself : σ (F16.rootRefl cs r) r = -r := by
                rw [F73.RootApi.rootRefl_apply cs hr.1.1,
                  F48.RootApi.geometricForm_root_self cs hr.1.1, mul_one, two_smul]
                abel
              dsimp only [f] at h
              simp only [map_sum, map_smul, hself, map_neg] at h
              have hnon (i : B) : 0 ≤ -(σ (d p)⁻¹ r) i := by
                have hi := congrArg (fun v : V => v i) h
                change (∑ b ∈ J, (2 * G r (H p b)) •
                  σ (d p)⁻¹ (σ (F16.rootRefl cs r) (A p b))) i = -(σ (d p)⁻¹ r) i at hi
                simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at hi
                rw [← hi]
                exact Finset.sum_nonneg (fun b hb => mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
                  (frame_nonneg p r hr b hb)) ((hs b hb (hn b hb)).2.2 i))
              exact HXP6SQIAux.not_positive_neg hr.2
                ⟨(F16.Glue.neg_mem_roots_iff cs _).mpr hr.2.1, fun i => by simpa using hnon i⟩
            have simple_in_frame (p : ℕ) (i : B) (hi : σ (d p) (F16.simpleRoot i) ∈ U) :
                ∃ b ∈ J, A p b = σ (d p) (F16.simpleRoot i) := by
              let r := σ (d p) (F16.simpleRoot i)
              have hrQ : r ∈ Q := ⟨⟨d p, i, rfl⟩, hi⟩
              have hrP : r ∈ P p := by
                refine ⟨hrQ, ?_⟩
                change σ (d p)⁻¹ (σ (d p) (F16.simpleRoot i)) ∈ F16.positiveRoots cs
                rw [F16.Glue.geometricRepresentation_inv_apply_apply]
                exact HXP6SQIAux.simpleRoot_positive i
              apply frame_simple p r hrP
              intro b hb hne
              refine ⟨eqQ _ (reflE _ hrQ) (framePos p b hb).1, ?_⟩
              change σ (d p)⁻¹ (σ (F16.rootRefl cs r) (A p b)) ∈ F16.positiveRoots cs
              have he : (d p)⁻¹ * F16.rootRefl cs r = cs.simple i * (d p)⁻¹ := by
                change (d p)⁻¹ * F16.rootRefl cs (σ (d p) (F16.simpleRoot i)) = _
                rw [conjSimple]
                group
              rw [← F16.Glue.geometricRepresentation_mul_apply cs (d p)⁻¹, he,
                F16.Glue.geometricRepresentation_mul_apply]
              apply F73.RootApi.simple_apply_mem_positiveRoots cs (framePos p b hb).2 i
              intro hh
              apply hne
              simpa only [σ, F16.Glue.geometricRepresentation_apply_inv_apply] using
                congrArg (fun y => σ (d p) y) hh
            let agree (x y : V) := ∀ r ∈ U, G r x = G r y
            have agreeQ (x y : V) (h : agree x y) : S.mkQ x = S.mkQ y := by
              apply (Submodule.Quotient.eq S).mpr
              have hS : G.orthogonal U = S := F73.RootApi.orthogonal_orthogonal cs S
              rw [← hS]
              intro r hr
              rw [map_sub, h r hr, sub_self]
            have agrees_frame (p : ℕ) {x y : V}
                (h : ∀ b ∈ J, G (A p b) x = G (A p b) y) : agree x y := by
              intro r hr
              rw [← frame_expand p r hr, LinearMap.BilinForm.sum_left, LinearMap.BilinForm.sum_left]
              exact Finset.sum_congr rfl fun b hb => by rw [LinearMap.BilinForm.smul_left,
                LinearMap.BilinForm.smul_left, h b hb]
            have gOrbit (a : V) (ha : a ∈ L) : ∃ s ∈ E, σ s (l a) = g a := by
              obtain ⟨s, hs, hfix⟩ := HXP6SQIAux.exists_isG_in_link hirr hC0 hKC ha
              exact ⟨s, fun k hk => hfix _ (Submodule.subset_span ⟨k, hk, rfl⟩),
                HXP6JUAux.eq_of_cluster_pairings hirr hC0 (fun b hb => (hs b hb).trans (hg a ha b hb).symm)⟩
            let zeroTest (x : V) := ∀ f : V →ₗ[ℝ] ℝ,
              (∀ r ∈ Q, G r x = 0 → f r = 0) → ∀ r ∈ U, G r x = 0 → f r = 0
            have zeroTest_link (a : V) (ha : a ∈ L) (s : W) (hs : s ∈ E) (e : ℝ) (he : e ≠ 0) :
                zeroTest (e • σ s (l a)) := by
              obtain ⟨D, hD, hKD, haD⟩ := HXP6SQIAux.cluster_contains_link_vertex ha
              intro f hf r hr hrx
              have hin : σ s⁻¹ r ∈ U := rotU _ (einv _ hs) r hr
              have hx : G (σ s⁻¹ r) (l a) = 0 := by
                rw [LinearMap.BilinForm.smul_right, ← invpair] at hrx
                exact (mul_eq_zero.mp hrx).resolve_left he
              have hxsum := congrArg (fun y => σ s y)
                (HXP6SQIAux.retainedRoot_expansion hirr hD (σ s⁻¹ r))
              rw [F16.Glue.geometricRepresentation_apply_inv_apply, map_sum] at hxsum
              calc
                f r = ∑ b ∈ D, f (σ s ((2 * G (σ s⁻¹ r) (l b)) •
                    HXP6SQIAux.retainedRoot (χ := χ) D b)) := by
                  conv_lhs => rw [← hxsum, map_sum]
                _ = 0 := by
                  apply Finset.sum_eq_zero
                  intro b hb
                  rw [map_smul, map_smul, smul_eq_mul]
                  by_cases hbk : b ∈ K
                  · rw [(upair _).mp hin b hbk, mul_zero, zero_mul]
                  by_cases hba : b = a
                  · subst b
                    rw [hx, mul_zero, zero_mul]
                  let y := HXP6SQIAux.retainedRoot (χ := χ) D b
                  have hyU : y ∈ U := by
                    apply (upair _).mpr
                    intro k hk
                    have hn : b ≠ k := fun heq => hbk (heq.symm ▸ hk)
                    exact (HXP6SQIAux.retainedRoot_on_cluster hirr hD hb (hKD hk)).trans (ite_eq_right hn)
                  have hyQ : y ∈ Q := ⟨HXP6SQIAux.retainedRoot_mem_roots D
                    (F16.CpfApi.mem_gammaC_iff χ _ |>.mp (HXP6S3Aux.mem_clusters_iff.mp hD).1 |>.1 hb), hyU⟩
                  have hz : G (σ s y) (e • σ s (l a)) = 0 := by
                    rw [LinearMap.BilinForm.smul_right, F16.Glue.geometricForm_geometricRepresentation,
                      HXP6SQIAux.retainedRoot_on_cluster hirr hD hb haD.1, ite_eq_right hba, mul_zero]
                  rw [hf _ (eqQ _ hs hyQ) hz, mul_zero]
            have qsign (p : ℕ) {r : V} (hr : r ∈ Q) : r ∈ P p ∨ -r ∈ P p := by
              rcases F73.RootApi.pos_or_neg_mem_positiveRoots cs
                (F16.Glue.geometricRepresentation_mem_roots cs (d p)⁻¹ hr.1) with h | h
              · exact Or.inl ⟨hr, h⟩
              · exact Or.inr ⟨qneg r hr, by simpa only [map_neg] using h⟩
            have dual_match (p : ℕ) (x b : V) (hb : b ∈ J) (htest : zeroTest x)
                (hnon : ∀ c ∈ J, 0 ≤ G (A p c) x) (hbx : G (A p b) x = 1 / 2) :
                agree x (H p b) := by
              apply agrees_frame
              intro c hc
              rw [frame_pair p hc hb]
              by_cases hcb : c = b
              · subst c
                simpa using hbx
              · rw [ite_eq_right hcb]
                refine le_antisymm (le_of_not_gt fun hcx => ?_) (hnon c hc)
                have hz (r : V) (hr : r ∈ P p) (hx : G r x = 0) : G r (H p c) = 0 := by
                  have hsum : (∑ i ∈ J, (2 * G r (H p i)) * G (A p i) x) = 0 := by
                    conv_rhs => rw [← hx, ← frame_expand p r hr.1.2]
                    simp only [LinearMap.BilinForm.sum_left, LinearMap.BilinForm.smul_left]
                  have hle : (2 * G r (H p c)) * G (A p c) x ≤
                      ∑ i ∈ J, (2 * G r (H p i)) * G (A p i) x :=
                    Finset.single_le_sum (fun i hi => mul_nonneg
                      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (frame_nonneg p r hr i hi)) (hnon i hi)) hc
                  rw [hsum] at hle
                  exact le_antisymm (le_of_not_gt (fun h =>
                    (not_lt_of_ge hle) (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) h) hcx)))
                    (frame_nonneg p r hr c hc)
                have hz' (r : V) (hr : r ∈ Q) (hx : G r x = 0) : G r (H p c) = 0 := by
                  rcases qsign p hr with hp | hp
                  · exact hz r hp hx
                  · have h := hz (-r) hp (by rw [LinearMap.BilinForm.neg_left, hx, neg_zero])
                    rwa [LinearMap.BilinForm.neg_left, neg_eq_zero] at h
                let r := A p c - (2 * G (A p c) x) • A p b
                have hr : r ∈ U := U.sub_mem (framePos p c hc).1.2
                  (U.smul_mem _ (framePos p b hb).1.2)
                have hx : G r x = 0 := by
                  simp only [r, LinearMap.BilinForm.sub_left, LinearMap.BilinForm.smul_left, hbx]
                  ring
                have h := htest (G (H p c)) (fun y hy hxy => (swap _ _).trans (hz' y hy hxy)) r hr hx
                rw [swap] at h
                simp only [r, LinearMap.BilinForm.sub_left, LinearMap.BilinForm.smul_left,
                  frame_pair p hc hc, frame_pair p hb hc, ite_eq_left rfl, ite_eq_right (Ne.symm hcb),
                  mul_zero, sub_zero] at h
                norm_num at h
            let active (p : ℕ) (b : V) := ∃ i ∈ I p, A p b = σ (d p) (F16.simpleRoot i)
            have blockI (p : ℕ) (i : B) (hi : i ∈ I p) : i ∈ HXT84.blockLetters χ p :=
              (List.mem_filter.mp (show i ∈ HXT84.keptLetters cs χ C0 p from
                (List.mem_filter.mp hi).1)).1
            have moveH (p : ℕ) (b : V) : H (p + 1) b = σ (t p) (H p b) :=
              F16.Glue.geometricRepresentation_mul_apply cs _ _ _
            have moveA (p : ℕ) (b : V) : A (p + 1) b = σ (t p) (A p b) :=
              F16.Glue.geometricRepresentation_mul_apply cs _ _ _
            have fix_block (p : ℕ) (x : V)
                (hx : ∀ i ∈ I p, G (σ (d p) (F16.simpleRoot i)) x = 0) : σ (t p) x = x := by
              have h (T : List B) (hT : ∀ i ∈ T, i ∈ I p) :
                  σ (d p * cs.wordProd T * (d p)⁻¹) x = x := by
                induction T with
                | nil => simp
                | cons i T ih =>
                  rw [cs.wordProd_cons, show d p * (cs.simple i * cs.wordProd T) * (d p)⁻¹ =
                    (d p * cs.simple i * (d p)⁻¹) * (d p * cs.wordProd T * (d p)⁻¹) by group,
                    F16.Glue.geometricRepresentation_mul_apply,
                    ih (fun j hj => hT j (List.mem_cons_of_mem _ hj)), ← conjSimple,
                    F73.RootApi.rootRefl_apply cs (it p i (hT i (by simp))).1, hx i (hT i (by simp))]
                  simp
              exact h (I p) (fun _ h => h)
            have passive (p : ℕ) (b : V) (hb : b ∈ J) (hn : ¬active p b) :
                H (p + 1) b = H p b := by
              rw [moveH]
              apply fix_block
              intro i hi
              obtain ⟨c, hc, hci⟩ := simple_in_frame p i (it p i hi).2
              have hne : c ≠ b := fun e => hn ⟨i, hi, e ▸ hci⟩
              rw [← hci, frame_pair p hc hb, ite_eq_right hne]
            have passive_interval (b : V) (hb : b ∈ J) (p q : ℕ) (hpq : p ≤ q)
                (hn : ∀ s, p ≤ s → s < q → ¬active s b) : H q b = H p b := by
              induction q with
              | zero => rw [Nat.eq_zero_of_le_zero hpq]
              | succ q ih =>
                by_cases he : p = q + 1
                · rw [he]
                · have hp' : p ≤ q := by omega
                  rw [passive q b hb (hn q hp' (by omega))]
                  exact ih hp' (fun s hs ht => hn s hs (by omega))
            obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights cs
            have weight_pair (s : W) (i : B) (r : V) :
                G r ((1 / 2 : ℝ) • σ s (ω i)) = (1 / 2 : ℝ) * (σ s⁻¹ r) i := by
              rw [LinearMap.BilinForm.smul_right, ← invpair, F44.Orth.form_weight hω]
            have blockCross (p : ℕ) (i : B) (hi : i ∈ I p) :
                σ (t p) (σ (d p) (F16.simpleRoot i)) = -σ (d p) (F16.simpleRoot i) := by
              have hnd : (I p).Nodup := by
                unfold I HXT84.keptLetters HXT84.blockLetters
                exact ((Finset.nodup_toList _).filter _).filter _
              obtain ⟨D, F, hsplit⟩ := List.mem_iff_append.mp hi
              have hh (j : B) (hj : j ∈ D ++ i :: F) : j ∈ HXT84.blockLetters χ p :=
                blockI p j (hsplit.symm ▸ hj)
              rw [hsplit, List.nodup_append] at hnd
              have hD (j : B) (hj : j ∈ D) : j ∈ HXT84.blockLetters χ p ∧ j ≠ i :=
                ⟨hh j (List.mem_append_left _ hj), fun e =>
                  hnd.2.2 j hj i (List.mem_cons_self ..) e⟩
              have hF (j : B) (hj : j ∈ F) : j ∈ HXT84.blockLetters χ p ∧ j ≠ i :=
                ⟨hh j (List.mem_append_right _ (List.mem_cons_of_mem _ hj)), fun e =>
                  (List.nodup_cons.mp hnd.2.1).1 (e ▸ hj)⟩
              have hic := (HXT84.mem_blockLetters cs χ p i).mp (blockI p i hi)
              dsimp only [t]
              rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply,
                F16.Glue.geometricRepresentation_mul_apply, hsplit, cs.wordProd_append,
                F16.Glue.geometricRepresentation_mul_apply, cs.wordProd_cons,
                F16.Glue.geometricRepresentation_mul_apply, HXP6SQIAux.block_tail_fixes_root hic F hF,
                F16.Glue.geometricRepresentation_simple_simpleRoot, map_neg,
                HXP6SQIAux.block_tail_fixes_root hic D hD, map_neg]
            have crossingAt (a : V) (ha : a ∈ L) (han : a ∉ C0)
                (p : ℕ) (hp : p ≤ χ.order + 1) (hap : a ∈ F16.lev χ p)
                (i : B) (hic : χ.colour i = decide (p % 2 = 1)) (hai : a = HXT84.posRoot cs χ p i) :
                ∃ b ∈ J, active p b ∧ A p b = R a ∧ agree (l a) (H p b) ∧
                  agree (g a) (H (p + 1) b) ∧ l a = (1 / 2 : ℝ) • σ (d p) (ω i) ∧
                  g a = (1 / 2 : ℝ) • σ (d (p + 1)) (ω i) := by
              have hbefore : R a = σ (d p) (F16.simpleRoot i) :=
                HXP6SQIAux.retainedRoot_before_level hirr hp hap hic hai han
              have hafter : R a = -σ (d (p + 1)) (F16.simpleRoot i) := by
                simpa only [han, ite_false, neg_one_smul] using
                  HXP6SQIAux.retainedRoot_after_level hirr C0 hp hap hic hai
              have hrU : R a ∈ U := (upair _).mpr ((HXP6SQIAux.linkVerts_iff_retainedRoot_perp
                hirr hC0 hKC (HXP6SQIAux.link_vertex_is_almost_positive ha)
                (HXP6SQIAux.linkVerts_iff.mp ha).1).mp ha)
              have hi : i ∈ I p := List.mem_filter.mpr
                ⟨List.mem_filter.mpr ⟨(HXT84.mem_blockLetters cs χ p i).mpr hic,
                  by simp only [← hai, decide_eq_true_eq]; exact han⟩, by simp [← hbefore, hrU]⟩
              obtain ⟨b, hb, hbi⟩ := simple_in_frame p i (it p i hi).2
              have hbnext : A (p + 1) b = σ (d (p + 1)) (F16.simpleRoot i) := by
                rw [moveA, hbi, blockCross p i hi, ← hbefore, hafter, neg_neg]
              have hg' : g a = (1 / 2 : ℝ) • σ (d (p + 1)) (ω i) :=
                HXP6SQIAux.retainedTest_after_level hirr hC0 hp hap hic hai (hg a ha) ω hω
              have hl' : l a = (1 / 2 : ℝ) • σ (d p) (ω i) := by
                have hr := HXP6SQIAux.test_difference_eq_retainedRoot hirr hC0 ha han (hg a ha)
                have hkept : i ∈ HXT84.keptLetters cs χ C0 p := (List.mem_filter.mp hi).1
                let T := HXT84.keptLetters cs χ C0 p
                have hnd : T.Nodup := by
                  unfold T HXT84.keptLetters HXT84.blockLetters
                  exact (Finset.nodup_toList _).filter _
                obtain ⟨D, F, hsplit⟩ := List.mem_iff_append.mp hkept
                change T = D ++ i :: F at hsplit
                have hmem (j : B) (hj : j ∈ D ++ i :: F) : j ∈ HXT84.blockLetters χ p :=
                  (List.mem_filter.mp (show j ∈ HXT84.keptLetters cs χ C0 p from by
                    change j ∈ T
                    rwa [hsplit])).1
                rw [hsplit, List.nodup_append] at hnd
                have hf (X : List B) (hX : ∀ j ∈ X, j ≠ i) : σ (cs.wordProd X) (ω i) = ω i := by
                  induction X with
                  | nil => simp
                  | cons j X ih =>
                    rw [cs.wordProd_cons, F16.Glue.geometricRepresentation_mul_apply,
                      ih (fun k hk => hX k (List.mem_cons_of_mem _ hk)),
                      F16.Glue.geometricRepresentation_simple_apply, hω i j, ite_eq_right (hX j (by simp))]
                    simp
                have hD (j : B) (hj : j ∈ D) : j ≠ i :=
                  fun e => hnd.2.2 j hj i (List.mem_cons_self ..) e
                have hF (j : B) (hj : j ∈ F) : j ≠ i :=
                  fun e => (List.nodup_cons.mp hnd.2.1).1 (e ▸ hj)
                have hwp : σ (cs.wordProd T) (ω i) = ω i - (2 : ℝ) • F16.simpleRoot i := by
                  rw [hsplit, cs.wordProd_append, F16.Glue.geometricRepresentation_mul_apply,
                    cs.wordProd_cons, F16.Glue.geometricRepresentation_mul_apply, hf F hF,
                    F16.Glue.geometricRepresentation_simple_apply, hω i i, ite_eq_left rfl, mul_one,
                    map_sub, hf D hD, map_smul, HXP6SQIAux.block_tail_fixes_root hic D
                      (fun j hj => ⟨hmem j (List.mem_append_left _ hj), hD j hj⟩)]
                have hd : d (p + 1) = d p * cs.wordProd T :=
                  HXT84.keptProd_succ cs χ C0 0 p (Nat.zero_le _)
                change l a - g a = R a at hr
                rw [hg', hd, F16.Glue.geometricRepresentation_mul_apply, hwp,
                  map_sub, map_smul, hbefore, smul_sub, smul_smul,
                  show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at hr
                exact (sub_eq_iff_eq_add.mp hr).trans (by abel)
              have hm (q : ℕ) (x : V) (hx : x = (1 / 2 : ℝ) • σ (d q) (ω i))
                  (ht : zeroTest x) (he : A q b = σ (d q) (F16.simpleRoot i)) : agree x (H q b) := by
                apply dual_match q x b hb ht
                · intro c hc
                  rw [hx, weight_pair]
                  exact mul_nonneg (by norm_num) ((framePos q c hc).2.2 i)
                · rw [hx, weight_pair, he, F16.Glue.geometricRepresentation_inv_apply_apply]
                  simp [F16.simpleRoot]
              have hltest : zeroTest (l a) := by
                simpa [σ] using zeroTest_link a ha 1 eone 1 one_ne_zero
              obtain ⟨s, hs, hsg⟩ := gOrbit a ha
              have hgtest : zeroTest (g a) := by
                simpa only [one_smul, hsg] using zeroTest_link a ha s hs 1 one_ne_zero
              exact ⟨b, hb, ⟨i, hi, hbi⟩, hbi.trans hbefore.symm,
                hm p _ hl' hltest hbi, hm (p + 1) _ hg' hgtest hbnext, hl', hg'⟩
            have event_of_label (a : V) (ha : a ∈ L) (han : a ∉ C0) :
                ∃ b ∈ J, active (P6V.col χ a) b ∧ agree (l a) (H (P6V.col χ a) b) ∧
                  agree (g a) (H (P6V.col χ a + 1) b) := by
              obtain ⟨p, ⟨hp, hap⟩, _⟩ := (F72.Rot.levelsL1_of cs hirr χ).2.1 a
                (HXP6SQIAux.link_vertex_is_almost_positive ha)
              obtain ⟨i, hi, hai⟩ := (HXT84.lev_iff_posRoot cs hirr χ hp a).mp hap
              rw [HXP6S3Aux.col_eq_at_level hirr hp hap]
              obtain ⟨b, hb, hact, _, hl, hg, _, _⟩ := crossingAt a ha han p hp hap i hi hai
              exact ⟨b, hb, hact, hl, hg⟩
            have label_of_event (p : ℕ) (hp : p ≤ χ.order + 1) (b : V) (hb : b ∈ J)
                (hact : active p b) : ∃ a ∈ L, a ∉ C0 ∧ P6V.col χ a = p ∧
                  agree (l a) (H p b) ∧ agree (g a) (H (p + 1) b) ∧ R a = A p b := by
              obtain ⟨i, hi, hbi⟩ := hact
              have hic := (HXT84.mem_blockLetters cs χ p i).mp (blockI p i hi)
              let a := HXT84.posRoot cs χ p i
              have hap : a ∈ F16.lev χ p := (HXT84.lev_iff_posRoot cs hirr χ hp a).mpr ⟨i, hic, rfl⟩
              have haP := (F72.Rot.levelsL1_of cs hirr χ).1 p hp hap
              have han : a ∉ C0 := by
                have hh : i ∈ HXT84.keptLetters cs χ C0 p := (List.mem_filter.mp hi).1
                unfold HXT84.keptLetters at hh
                simpa only [List.mem_filter, decide_eq_true_eq] using (List.mem_filter.mp hh).2
              have hau : R a ∈ U := by
                change HXP6SQIAux.retainedRoot (χ := χ) C0 a ∈ U
                rw [HXP6SQIAux.retainedRoot_before_level hirr hp hap hic rfl han]
                exact (it p i hi).2
              have ha : a ∈ L := (HXP6SQIAux.linkVerts_iff_retainedRoot_perp hirr hC0 hKC haP
                (fun h => han (hKC h))).mpr ((upair _).mp hau)
              obtain ⟨c, hc, _, hcr, hla, hga, _, _⟩ := crossingAt a ha han p hp hap i hic rfl
              have hcj : A p c = σ (d p) (F16.simpleRoot i) :=
                hcr.trans (HXP6SQIAux.retainedRoot_before_level hirr hp hap hic rfl han)
              have hbc : b = c := by
                by_contra hn
                have hz := frame_pair p hb hc
                rw [hbi, ← hcj, ite_eq_right hn, frame_pair p hc hc, ite_eq_left rfl] at hz
                norm_num at hz
              exact ⟨a, ha, han, HXP6S3Aux.col_eq_at_level hirr hp hap, hbc.symm ▸ hla, hbc.symm ▸ hga,
                hcr.symm.trans (hcj.trans hbi.symm)⟩
            let last := χ.order + 2
            have dlast : d last = F16.longest cs Set.univ := by
              unfold d last HXT84.keptProd
              rw [F81.PlugBru.keptWord_eq84]
              exact (F81.clusterIsFacet_all F81.hx84 F81.hx85 F81.hx86 F81.hx87 F81.hx89 F81.hx103
                F81.hx104 F81.hx105 F81.hx106 F81.hx107 F81.hx108 F81.hx120 F81.hx121 F81.hx122
                F81.hx123 F81.hx124 B W M cs hirr χ C0 (HXP6S3Aux.mem_clusters_iff.mp hC0)).2
            have finalP (r : V) (hr : r ∈ Q) : r ∈ P last ↔ -r ∈ F16.positiveRoots cs := by
              have hs : (fun b => σ (F16.longest cs Set.univ) b) '' F16.positiveRoots cs =
                  {b | b ∈ F16.roots cs ∧ ∀ i, b i ≤ 0} := (F9.Glue.longest_roots_univ cs).1
              constructor
              · intro hp
                have hi := Set.mem_image_of_mem (fun b => σ (F16.longest cs Set.univ) b) hp.2
                rw [hs, ← dlast] at hi
                change σ (d last) (σ (d last)⁻¹ r) ∈
                  {b | b ∈ F16.roots cs ∧ ∀ i, b i ≤ 0} at hi
                rw [F16.Glue.geometricRepresentation_apply_inv_apply] at hi
                refine ⟨(qneg _ hr).1, fun i => ?_⟩
                change 0 ≤ -(r i)
                exact neg_nonneg.mpr (hi.2 i)
              · intro hn
                have hneg : r ∈ {b | b ∈ F16.roots cs ∧ ∀ i, b i ≤ 0} :=
                  ⟨hr.1, fun i => neg_nonneg.mp (show 0 ≤ -(r i) from hn.2 i)⟩
                rw [← hs] at hneg
                obtain ⟨r', hr', he⟩ := hneg
                refine ⟨hr, ?_⟩
                change σ (d last)⁻¹ r ∈ F16.positiveRoots cs
                rw [dlast, ← he, F16.Glue.geometricRepresentation_inv_apply_apply]
                exact hr'
            have final_nonneg (r : V) (hr : r ∈ P last) (b : V) (hb : b ∈ J) :
                0 ≤ G r (l b) := by
              have h := HXP6SQIAux.positive_root_pairs_nonpos_off_K hirr hC0 ((finalP r hr.1).mp hr)
                ((upair _).mp (U.neg_mem hr.1.2)) b (jC b hb)
              rwa [LinearMap.BilinForm.neg_left, neg_nonpos] at h
            have base_pair {b c : V} (hb : b ∈ J) (hc : c ∈ J) :
                G (R b) (l c) = if b = c then (1 / 2 : ℝ) else 0 := by
              have ht := HXP6SQIAux.retainedRoot_on_cluster hirr hC0 (jC b hb) (jC c hc)
              by_cases h : b = c <;> simpa only [h, ite_true, ite_false] using ht
            have final_root (b : V) (hb : b ∈ J) : ∃ j ∈ J, A last j = R b := by
              have hQ : R b ∈ Q := ⟨(F16.Glue.neg_mem_roots_iff cs _).mp (basePos b hb).1, baseU b hb⟩
              have hp : R b ∈ P last := (finalP _ hQ).mpr (basePos b hb)
              obtain ⟨j, hj, hjpos⟩ : ∃ j ∈ J, 0 < G (R b) (H last j) := by
                by_contra! h
                have hz : R b = 0 := (frame_expand last _ hQ.2).symm.trans (Finset.sum_eq_zero
                  (fun c hc => by rw [le_antisymm (h c hc) (frame_nonneg last _ hp c hc), mul_zero, zero_smul]))
                have hself := F48.RootApi.geometricForm_root_self cs hQ.1
                simp [hz] at hself
              have hz (c : V) (hc : c ∈ J) (hbc : b ≠ c) : G (A last j) (l c) = 0 := by
                have hsum : ∑ i ∈ J, (2 * G (R b) (H last i)) * G (A last i) (l c) = 0 := by
                  have h := congrArg (fun z => G z (l c)) (frame_expand last _ hQ.2)
                  change G (∑ i ∈ J, (2 * G (R b) (H last i)) • A last i) (l c) = G (R b) (l c) at h
                  simpa only [LinearMap.BilinForm.sum_left, LinearMap.BilinForm.smul_left,
                    base_pair hb hc, ite_eq_right hbc, smul_eq_mul] using h
                have hle : (2 * G (R b) (H last j)) * G (A last j) (l c) ≤
                    ∑ i ∈ J, (2 * G (R b) (H last i)) * G (A last i) (l c) :=
                  Finset.single_le_sum (fun i hi => mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
                    (frame_nonneg last _ hp i hi)) (final_nonneg _ (framePos last i hi) c hc)) hj
                rw [hsum] at hle
                exact le_antisymm (le_of_not_gt fun h =>
                  (not_lt_of_ge hle) (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hjpos) h))
                  (final_nonneg _ (framePos last j hj) c hc)
              let e := 2 * G (A last j) (l b)
              have hev : A last j = e • R b := by
                have h := base_expand (A last j) (framePos last j hj).1.2
                rw [Finset.sum_eq_single b (fun c hc hn => by rw [hz c hc (Ne.symm hn), mul_zero, zero_smul])
                  (fun hn => (hn hb).elim)] at h
                exact h.symm
              have hnorm := F48.RootApi.geometricForm_root_self cs (framePos last j hj).1.1
              rw [hev, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right,
                F48.RootApi.geometricForm_root_self cs hQ.1] at hnorm
              have hnon : 0 ≤ e := mul_nonneg (by norm_num) (final_nonneg _ (framePos last j hj) b hb)
              have he : e = 1 := by nlinarith
              exact ⟨j, hj, by rw [hev, he, one_smul]⟩
            have final_frame (j : V) (hj : j ∈ J) :
                ∃ b ∈ J, agree (l b) (H last j) := by
              have hsome (i : V) (hi : i ∈ J) : ∃ b ∈ J, A last i = R b := by
                by_contra! h
                have he (b : V) (hb : b ∈ J) : G (R b) (H last i) = 0 := by
                  obtain ⟨k, hk, hkb⟩ := final_root b hb
                  have hki : k ≠ i := fun e => h b hb (e ▸ hkb)
                  rw [← hkb, frame_pair last hk hi, ite_eq_right hki]
                have hsum := congrArg (fun r => G r (H last i))
                  (base_expand _ (framePos last i hi).1.2)
                change G (∑ b ∈ J, (2 * G (A last i) (l b)) • R b) (H last i) =
                  G (A last i) (H last i) at hsum
                simp only [LinearMap.BilinForm.sum_left, LinearMap.BilinForm.smul_left,
                  frame_pair last hi hi, ite_eq_left rfl, smul_eq_mul] at hsum
                have h0 : (∑ b ∈ J, (2 * G (A last i) (l b)) * G (R b) (H last i)) = 0 :=
                  Finset.sum_eq_zero fun b hb => by rw [he b hb, mul_zero]
                rw [h0] at hsum
                norm_num at hsum
              obtain ⟨b, hb, hjb⟩ := hsome j hj
              refine ⟨b, hb, agrees_frame last ?_⟩
              intro i hi
              obtain ⟨c, hc, hic⟩ := hsome i hi
              have he : i = j ↔ c = b := by
                constructor
                · intro hij
                  have hr : R c = R b := hic.symm.trans (show A last i = R b by rw [hij, hjb])
                  by_contra hcb
                  have h := base_pair hc hb
                  rw [hr, ite_eq_right hcb, base_pair hb hb, ite_eq_left rfl] at h
                  norm_num at h
                · intro hcb
                  have hr : A last i = A last j := hic.trans (show R c = A last j by rw [hcb, hjb])
                  by_contra hij
                  have h := frame_pair last hi hj
                  rw [hr, ite_eq_right hij, frame_pair last hj hj, ite_eq_left rfl] at h
                  norm_num at h
              rw [frame_pair last hi hj, hic, base_pair hc hb]
              by_cases hij : i = j
              · simp only [hij, he.mp hij, ite_true]
              · have hcb : c ≠ b := fun h => hij (he.mpr h)
                simp only [hij, hcb, ite_false]
            have jL (b : V) (hb : b ∈ J) : b ∈ L :=
              HXP6SQIAux.mem_link_of_cluster hC0 hKC ⟨jC b hb, jK b hb⟩
            have image_exists (a : V) (ha : a ∈ L) : ∃ b ∈ L, agree (l b) (u a) := by
              obtain ⟨j, hj, p, hp, hstart⟩ : ∃ j ∈ J, ∃ p ≤ last, agree (u a) (H p j) := by
                by_cases hac : a ∈ C0
                · have hk := (HXP6SQIAux.linkVerts_iff.mp ha).1
                  have hg' := HXP6SQIAux.isG_eq_lpt_on_cluster hirr hC0 hac (hg a ha)
                  refine ⟨a, Finset.mem_sdiff.mpr ⟨hac, hk⟩, 0, Nat.zero_le _, ?_⟩
                  intro r _
                  simp [u, hac, hg', H, w, σ, l]
                · obtain ⟨j, hj, _, _, ha'⟩ := event_of_label a ha hac
                  exact ⟨j, hj, P6V.col χ a + 1, by dsimp [last]; have h := hnonterminal a ha hac; omega,
                    by simpa only [u, hac, ite_false, one_smul] using ha'⟩
              by_cases he : ∃ q : ℕ, p ≤ q ∧ q < last ∧ active q j
              · let q := Nat.find he
                have hq : p ≤ q ∧ q < last ∧ active q j := Nat.find_spec he
                have heq := passive_interval j hj p q hq.1 (fun s hs hsq hact =>
                  Nat.find_min he hsq ⟨hs, hsq.trans hq.2.1, hact⟩)
                obtain ⟨b, hb, _, _, hlb, _, _⟩ := label_of_event q (by dsimp [last] at hq; omega) j hj hq.2.2
                exact ⟨b, hb, fun r hr => (hlb r hr).trans ((congrArg (G r) heq).trans (hstart r hr).symm)⟩
              · have heq := passive_interval j hj p last hp (fun s hs hsl hact => he ⟨s, hs, hsl, hact⟩)
                obtain ⟨b, hb, hlb⟩ := final_frame j hj
                exact ⟨b, jL b hb, fun r hr => (hlb r hr).trans ((congrArg (G r) heq).trans (hstart r hr).symm)⟩
            have preimage_exists (b : V) (hb : b ∈ L) : ∃ a ∈ L, agree (l b) (u a) := by
              obtain ⟨j, hj, p, hp, hend⟩ : ∃ j ∈ J, ∃ p ≤ last, agree (l b) (H p j) := by
                by_cases hbc : b ∈ C0
                · have hbJ : b ∈ J := Finset.mem_sdiff.mpr ⟨hbc, (HXP6SQIAux.linkVerts_iff.mp hb).1⟩
                  obtain ⟨j, hj, hbj⟩ := final_root b hbJ
                  obtain ⟨c, hc, hcj⟩ := final_frame j hj
                  have he := hcj _ (baseU b hbJ)
                  rw [base_pair hbJ hc, ← hbj, frame_pair last hj hj, ite_eq_left rfl] at he
                  have hbc' : b = c := by
                    by_contra h
                    rw [ite_eq_right h] at he
                    norm_num at he
                  exact ⟨j, hj, last, le_rfl, hbc'.symm ▸ hcj⟩
                · obtain ⟨j, hj, _, hl, _⟩ := event_of_label b hb hbc
                  exact ⟨j, hj, P6V.col χ b, by dsimp [last]; have h := hnonterminal b hb hbc; omega, hl⟩
              let F := (Finset.range p).filter fun q => active q j
              by_cases hF : F.Nonempty
              · obtain ⟨q, hqF, hqmax⟩ := Finset.exists_max_image F (fun q => q) hF
                have hq := Finset.mem_filter.mp hqF
                have hqp := Finset.mem_range.mp hq.1
                have heq := passive_interval j hj (q + 1) p (by omega) (fun s hs hsp hact => by
                  have hmax := hqmax s (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsp, hact⟩)
                  omega)
                obtain ⟨a, ha, han, _, _, hga, _⟩ := label_of_event q (by dsimp [last] at hp; omega) j hj hq.2
                refine ⟨a, ha, fun r hr => (hend r hr).trans ((congrArg (G r) heq).trans ?_)⟩
                simpa only [u, han, ite_false, one_smul] using (hga r hr).symm
              · have heq := passive_interval j hj 0 p (Nat.zero_le _) (fun s _ hsp hact =>
                  hF ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsp, hact⟩⟩)
                have hg' := HXP6SQIAux.isG_eq_lpt_on_cluster hirr hC0 (jC j hj) (hg j (jL j hj))
                refine ⟨j, jL j hj, fun r hr => (hend r hr).trans ((congrArg (G r) heq).trans ?_)⟩
                simp [H, w, σ, u, jC j hj, hg', l]
            have level (a : V) (ha : a ∈ F16.aPos cs) :
                P6V.col χ a ≤ χ.order + 1 ∧ a ∈ F16.lev χ (P6V.col χ a) := by
              obtain ⟨p, ⟨hp, hap⟩, _⟩ := (F72.Rot.levelsL1_of cs hirr χ).2.1 a ha
              rw [HXP6S3Aux.col_eq_at_level hirr hp hap]
              exact ⟨hp, hap⟩
            have cpos (b : V) (hb : b ∈ C0) : b ∈ F16.aPos cs :=
              ((F16.CpfApi.mem_gammaC_iff χ _).mp (HXP6S3Aux.mem_clusters_iff.mp hC0).1).1 hb
            have positive_before (r : V) (hr : r ∈ F16.positiveRoots cs) (p q : ℕ)
                (hpq : p ≤ q) (hq : q ≤ last)
                (hpos : σ (d q)⁻¹ r ∈ F16.positiveRoots cs) :
                σ (d p)⁻¹ r ∈ F16.positiveRoots cs := by
              rcases F73.RootApi.pos_or_neg_mem_positiveRoots cs
                (F16.Glue.geometricRepresentation_mem_roots cs (d p)⁻¹ hr.1) with hp | hp
              · exact hp
              · exact (HXP6SQIAux.not_positive_neg hpos
                  (HXP6SQIAux.keptPrefix_stays_negative hirr hC0 hpq hq hr hp)).elim
            have pos_pairs (r : V) (hr : r ∈ F16.positiveRoots cs) (hU : r ∈ U)
                (b : V) (hb : b ∈ C0) : G r (l b) ≤ 0 :=
              HXP6SQIAux.positive_root_pairs_nonpos_off_K hirr hC0 hr ((upair _).mp hU) b hb
            have past_zero (r : V) (hr : r ∈ F16.positiveRoots cs) (hU : r ∈ U)
                (b : V) (hb : b ∈ C0)
                (hpos : σ (d (P6V.col χ b + 1))⁻¹ r ∈ F16.positiveRoots cs) :
                G r (l b) = 0 := by
              obtain ⟨i, _, hi⟩ := HXP6SQIAux.retainedWeight_pairing hirr hC0 hb
              exact le_antisymm (pos_pairs r hr hU b hb)
                (by rw [hi]; exact mul_nonneg (by norm_num) (hpos.2 i))
            have out_data (a : V) (ha : a ∈ L) (han : a ∉ C0) :
                ∃ i : B, χ.colour i = decide (P6V.col χ a % 2 = 1) ∧
                  R a = σ (d (P6V.col χ a)) (F16.simpleRoot i) ∧
                  R a = -σ (d (P6V.col χ a + 1)) (F16.simpleRoot i) ∧
                  l a = (1 / 2 : ℝ) • σ (d (P6V.col χ a)) (ω i) ∧
                  g a = (1 / 2 : ℝ) • σ (d (P6V.col χ a + 1)) (ω i) ∧
                  a = HXT84.posRoot cs χ (P6V.col χ a) i := by
              have h := level a (HXP6SQIAux.link_vertex_is_almost_positive ha)
              obtain ⟨i, hi, he⟩ := (HXT84.lev_iff_posRoot cs hirr χ h.1 a).mp h.2
              obtain ⟨_, _, _, _, _, _, hl, hg⟩ := crossingAt a ha han (P6V.col χ a) h.1 h.2 i hi he
              exact ⟨i, hi, HXP6SQIAux.retainedRoot_before_level hirr h.1 h.2 hi he han,
                by simpa only [han, ite_false, neg_one_smul] using
                  HXP6SQIAux.retainedRoot_after_level hirr C0 h.1 h.2 hi he, hl, hg, he⟩
            have outQ (a : V) (ha : a ∈ L) (han : a ∉ C0) :
                R a ∈ F16.positiveRoots cs ∧ R a ∈ U :=
              ⟨HXP6SQIAux.retainedRoot_positive_off_cluster hirr hC0
                (HXP6SQIAux.link_vertex_is_almost_positive ha) han,
              (upair _).mpr ((HXP6SQIAux.linkVerts_iff_retainedRoot_perp hirr hC0 hKC
                (HXP6SQIAux.link_vertex_is_almost_positive ha) (HXP6SQIAux.linkVerts_iff.mp ha).1).mp ha)⟩
            have reflect_pos (b : V) (hb : b ∈ J) (r : V) (hr : r ∈ F16.positiveRoots cs) (hru : r ∈ U)
                (hz : G r (l b) = 0) :
                σ (F16.rootRefl cs (R b)) r ∈ F16.positiveRoots cs := by
              have hQ : R b ∈ Q := ⟨(F16.Glue.neg_mem_roots_iff cs _).mp (basePos b hb).1, baseU b hb⟩
              obtain ⟨c, hc, hc'⟩ : ∃ c ∈ J, G r (l c) < 0 := by
                by_contra! h
                have he : r = 0 := (base_expand r hru).symm.trans (Finset.sum_eq_zero
                  (fun c hc => by rw [le_antisymm (pos_pairs r hr hru c (jC c hc)) (h c hc), mul_zero, zero_smul]))
                have hnorm := F48.RootApi.geometricForm_root_self cs hr.1
                simp [he] at hnorm
              have hne : b ≠ c := fun h => (ne_of_lt hc') (h ▸ hz)
              let r' := σ (F16.rootRefl cs (R b)) r
              have hr' : r' ∈ Q := eqQ _ (reflE _ hQ) ⟨hr.1, hru⟩
              have hrc : G r' (l c) = G r (l c) := by
                dsimp only [r']
                rw [F73.RootApi.rootRefl_apply cs hQ.1, LinearMap.BilinForm.sub_left,
                  LinearMap.BilinForm.smul_left, base_pair hb hc, ite_eq_right hne, mul_zero, sub_zero]
              rcases F73.RootApi.pos_or_neg_mem_positiveRoots cs hr'.1 with h | h
              · exact h
              · have hn := pos_pairs (-r') h (U.neg_mem hr'.2) c (jC c hc)
                rw [LinearMap.BilinForm.neg_left, hrc, neg_nonpos] at hn
                exact (not_lt_of_ge hn hc').elim
            have future_orth (b : V) (hb : b ∈ J) (r : V) (hr : r ∈ F16.positiveRoots cs) (hru : r ∈ U)
                (hpos : σ (d (P6V.col χ b + 1))⁻¹ r ∈ F16.positiveRoots cs) : G (R b) r = 0 := by
              let q := P6V.col χ b + 1
              obtain ⟨i, hi, hw⟩ := HXP6SQIAux.retainedWeight_pairing hirr hC0 (jC b hb)
              have hi' : R b = σ (d q) (F16.simpleRoot i) := hi
              have hz := past_zero r hr hru b (jC b hb) hpos
              let f := F16.rootRefl cs (R b)
              have hQ : R b ∈ Q := ⟨(F16.Glue.neg_mem_roots_iff cs _).mp (basePos b hb).1, baseU b hb⟩
              have hne : σ (d q)⁻¹ r ≠ F16.simpleRoot i := by
                intro h
                rw [hw, h] at hz
                norm_num [F16.simpleRoot] at hz
              have hlocal : σ (d q)⁻¹ (σ f r) ∈ F16.positiveRoots cs := by
                have hmul : (d q)⁻¹ * f = cs.simple i * (d q)⁻¹ := by
                  dsimp only [f]
                  rw [hi', conjSimple]
                  group
                rw [← F16.Glue.geometricRepresentation_mul_apply, hmul,
                  F16.Glue.geometricRepresentation_mul_apply]
                exact F73.RootApi.simple_apply_mem_positiveRoots cs hpos i hne
              have h := past_zero _ (reflect_pos b hb r hr hru hz)
                (rotU _ (reflE _ hQ) _ hru) b (jC b hb) hlocal
              rw [F73.RootApi.rootRefl_apply cs hQ.1, LinearMap.BilinForm.sub_left,
                LinearMap.BilinForm.smul_left, hz, base_pair hb hb, ite_eq_left rfl] at h
              linarith
            have early_g (a : V) (ha : a ∈ L) (han : a ∉ C0) (b : V) (hb : b ∈ J)
                (hba : P6V.col χ b ≤ P6V.col χ a) : G (R b) (g a) = 0 := by
              let q := P6V.col χ b + 1
              let p := P6V.col χ a
              obtain ⟨i, _, _, _, _, hg', pai⟩ := out_data a ha han
              have hpb := level b (cpos b (jC b hb))
              obtain ⟨j, hj, pbj⟩ := (HXT84.lev_iff_posRoot cs hirr χ hpb.1 b).mp hpb.2
              have hj' : R b = σ (d q) (F16.simpleRoot j) := by
                simpa only [jC b hb, ite_true, one_smul] using
                  HXP6SQIAux.retainedRoot_after_level hirr C0 hpb.1 hpb.2 hj pbj
              by_cases he : p + 1 = q
              · have hn : i ≠ j := by
                  intro h
                  have hcol : P6V.col χ a = P6V.col χ b := Nat.add_right_cancel he
                  have hab : a = b := pai.trans (by rw [hcol, h, ← pbj])
                  exact han (hab.symm ▸ jC b hb)
                rw [hg', weight_pair, show P6V.col χ a + 1 = q from he, hj',
                  F16.Glue.geometricRepresentation_inv_apply_apply]
                simp [F16.simpleRoot, Ne.symm hn]
              have hpq : q ≤ p := by dsimp [p, q] at *; omega
              have hpa : p + 1 ≤ last := by
                have h := hnonterminal a ha han
                dsimp [p, last]
                omega
              obtain ⟨k, hk, hkq⟩ := simple_in_frame q j (by rw [← hj']; exact baseU b hb)
              have hkq' : A q k = R b := hkq.trans hj'.symm
              have stable (s : ℕ) (hqs : q ≤ s) (hsp : s ≤ p + 1) : A s k = R b := by
                induction s with
                | zero =>
                  have hz : q = 0 := by omega
                  exact hz ▸ hkq'
                | succ s ih =>
                  by_cases hs : s + 1 = q
                  · rw [hs]; exact hkq'
                  have hs' : q ≤ s := by omega
                  rw [moveA, ih hs' (by omega)]
                  apply fix_block
                  intro v hv
                  obtain ⟨c, hc, hcv⟩ := simple_in_frame s v (it s v hv).2
                  obtain ⟨z, hz, hzn, _, _, _, hzr⟩ := label_of_event s (by dsimp [last] at hpa; omega)
                    c hc ⟨v, hv, hcv⟩
                  have he' : R z = σ (d s) (F16.simpleRoot v) := hzr.trans hcv
                  rw [← he', swap]
                  apply future_orth b hb _ (outQ z hz hzn).1 (outQ z hz hzn).2
                  apply positive_before _ (outQ z hz hzn).1 q s hs' (by omega)
                  rw [he', F16.Glue.geometricRepresentation_inv_apply_apply]
                  exact HXP6SQIAux.simpleRoot_positive v
              obtain ⟨c, hc, hact, _, hga⟩ := event_of_label a ha han
              have hkc : k ≠ c := by
                intro e
                have hs := stable p hpq (by omega)
                have ht := stable (p + 1) (by omega) le_rfl
                obtain ⟨i', hi', hci⟩ := hact
                have hm := blockCross p i' hi'
                change A p c = σ (d p) (F16.simpleRoot i') at hci
                rw [← hci, ← moveA, ← e, hs, ht] at hm
                have hn := F48.RootApi.geometricForm_root_self cs ((F16.Glue.neg_mem_roots_iff cs _).mp
                  (basePos b hb).1)
                have h0 : R b = 0 := by
                  have htw : (2 : ℝ) • R b = 0 := by
                    rw [two_smul]
                    nth_rw 2 [hm]
                    exact add_neg_cancel _
                  exact (smul_eq_zero.mp htw).resolve_left (by norm_num)
                simp [h0] at hn
              rw [← stable (p + 1) (by omega) le_rfl, hga _ (framePos (p + 1) k hk).1.2,
                frame_pair (p + 1) hk hc, ite_eq_right hkc]
            let full (p : ℕ) := (C0.filter fun b => b ∈ F16.lev χ p).toList
            let lists (n : ℕ) : List V := Nat.rec [] (fun s A => full (last - (s + 1)) ++ A) n
            let tail (p : ℕ) := lists (last - p)
            let dropK (D : List V) := D.filter fun b => decide (b ∉ K)
            let rp (D : List V) := (D.map fun b => F16.rootRefl cs (R b)).prod
            have full_mem {p : ℕ} {b : V} (hb : b ∈ full p) : b ∈ C0 ∧ b ∈ F16.lev χ p :=
              Finset.mem_filter.mp (Finset.mem_toList.mp hb)
            have tail_step (p : ℕ) (hp : p < last) : tail p = full p ++ tail (p + 1) := by
              have he : last - p = (last - (p + 1)) + 1 := by omega
              change lists (last - p) = _
              rw [he]
              change full (last - ((last - (p + 1)) + 1)) ++ tail (p + 1) = _
              rw [show last - ((last - (p + 1)) + 1) = p by omega]
            have list_mem (n : ℕ) (hn : n ≤ last) (b : V) (hb : b ∈ lists n) :
                b ∈ C0 ∧ last - n ≤ P6V.col χ b := by
              induction n with
              | zero => exact (List.not_mem_nil hb).elim
              | succ n ih =>
                change b ∈ full (last - (n + 1)) ++ lists n at hb
                rcases List.mem_append.mp hb with hb | hb
                · have hh := full_mem hb
                  have he := HXP6S3Aux.col_eq_at_level hirr (show last - (n + 1) ≤ χ.order + 1 by
                    dsimp [last] at *; omega) hh.2
                  exact ⟨hh.1, he.ge⟩
                · have hh := ih (by omega) hb
                  exact ⟨hh.1, le_trans (by omega) hh.2⟩
            have list_nd (n : ℕ) (hn : n ≤ last) : (lists n).Nodup := by
              induction n with
              | zero => exact List.nodup_nil
              | succ n ih =>
                change (full (last - (n + 1)) ++ lists n).Nodup
                rw [List.nodup_append]
                refine ⟨Finset.nodup_toList _, ih (by omega), ?_⟩
                intro b hb c hc hbc
                subst c
                have hh := list_mem n (by omega) b hc
                have he := HXP6S3Aux.col_eq_at_level hirr (show last - (n + 1) ≤ χ.order + 1 by
                  dsimp [last] at *; omega) (full_mem hb).2
                omega
            have rp_app (D F : List V) : rp (D ++ F) = rp D * rp F := by
              simp only [rp, List.map_append, List.prod_append]
            have rp_cons (b : V) (D : List V) : rp (b :: D) = F16.rootRefl cs (R b) * rp D := rfl
            have rr (b : V) (hb : b ∈ C0) : R b ∈ F16.roots cs :=
              HXP6SQIAux.retainedRoot_mem_roots C0 (cpos b hb)
            have rp_fixes (D : List V) (hD : ∀ b ∈ D, b ∈ C0) (x : V)
                (hx : ∀ b ∈ D, G (R b) x = 0) : σ (rp D) x = x := by
              have h := F48.Bw39.prod_fix_of_perp cs (D.map R)
                (fun r hr => by obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr; exact rr b (hD b hb)) x
                (fun r hr => by obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr; exact hx b hb)
              simpa only [rp, List.map_map, Function.comp_def] using h
            have refl_preserves (b c : V) (hb : b ∈ C0) (hc : c ∈ C0) (hne : b ≠ c) (x : V) :
                G (σ (F16.rootRefl cs (R b)) x) (l c) = G x (l c) := by
              have hz : G (R b) (l c) = 0 :=
                (HXP6SQIAux.retainedRoot_on_cluster hirr hC0 hb hc).trans (ite_eq_right hne)
              rw [F73.RootApi.rootRefl_apply cs (rr b hb), LinearMap.BilinForm.sub_left,
                LinearMap.BilinForm.smul_left, hz, mul_zero, sub_zero]
            have rp_away (D : List V) (hD : ∀ b ∈ D, b ∈ C0) (c : V) (hc : c ∈ C0)
                (hcn : c ∉ D) (x : V) : G (σ (rp D) x) (l c) = G x (l c) := by
              induction D with
              | nil => simp [rp, σ]
              | cons b D ih =>
                rw [rp_cons, F16.Glue.geometricRepresentation_mul_apply,
                  refl_preserves b c (hD b (by simp)) hc (fun e => hcn (e ▸ List.mem_cons_self ..))]
                exact ih (fun d hd => hD d (List.mem_cons_of_mem _ hd))
                  (fun h => hcn (List.mem_cons_of_mem _ h))
            have prune (D : List V) (hnd : D.Nodup) (hD : ∀ b ∈ D, b ∈ C0) (x : V)
                (hx : ∀ k ∈ K, G (σ (rp D) x) (l k) = G x (l k)) :
                σ (rp (dropK D)) x = σ (rp D) x := by
              induction D with
              | nil => rfl
              | cons b D ih =>
                have hb := hD b (by simp)
                have hD' (c : V) (hc : c ∈ D) := hD c (List.mem_cons_of_mem _ hc)
                have hn := List.nodup_cons.mp hnd
                let y := σ (rp D) x
                have hbfix (hbK : b ∈ K) : σ (F16.rootRefl cs (R b)) y = y := by
                  have he := (hx b hbK).trans (rp_away D hD' b hb hn.1 x).symm
                  rw [rp_cons, F16.Glue.geometricRepresentation_mul_apply] at he
                  change G (σ (F16.rootRefl cs (R b)) y) (l b) = G y (l b) at he
                  have hp : G (R b) (l b) = 1 / 2 :=
                    (HXP6SQIAux.retainedRoot_on_cluster hirr hC0 hb hb).trans (ite_eq_left rfl)
                  rw [F73.RootApi.rootRefl_apply cs (rr b hb), LinearMap.BilinForm.sub_left,
                    LinearMap.BilinForm.smul_left, hp] at he
                  have hz : G (R b) y = 0 := by linarith
                  rw [F73.RootApi.rootRefl_apply cs (rr b hb), hz, mul_zero, zero_smul, sub_zero]
                have hy (k : V) (hk : k ∈ K) : G y (l k) = G x (l k) := by
                  have h := hx k hk
                  rw [rp_cons, F16.Glue.geometricRepresentation_mul_apply] at h
                  by_cases hk' : b = k
                  · subst k
                    rwa [hbfix hk] at h
                  · rwa [refl_preserves b k hb (hKC hk) hk'] at h
                have he := ih hn.2 hD' hy
                by_cases hbk : b ∈ K
                · simp only [dropK, List.filter_cons, hbk, not_true_eq_false, decide_false, Bool.false_eq_true,
                    ite_false] at he ⊢
                  rw [he, rp_cons, F16.Glue.geometricRepresentation_mul_apply, hbfix hbk]
                · have hd : dropK (b :: D) = b :: dropK D := by simp [dropK, hbk]
                  rw [hd, rp_cons, rp_cons, F16.Glue.geometricRepresentation_mul_apply,
                    F16.Glue.geometricRepresentation_mul_apply, he]
            let c := χ.prod true * χ.prod false
            let y (p : ℕ) := χ.prod false * (HXT63.chainU χ C0 p)⁻¹ * c * χ.prod false
            have white : χ.prod false * χ.prod false = 1 := F44.Bridge.prod_mul_self cs χ false
            have yu (p : ℕ) : y p = (χ.prod false * (HXT63.chainU χ C0 p)⁻¹) * c * χ.prod false := rfl
            have chain_end : y (χ.order + 1) = 1 := by
              have hchain : HXT63.chainU χ C0 (χ.order + 1) = F48.jvProd χ C0 := by
                change HXT84.chainU χ C0 (χ.order + 1) = _
                rw [HXT84.chainU_range, min_eq_left (by omega)]
                rfl
              have hγ : C0 ∈ F48.gammaJV χ := by
                rw [F48.gammaJV_eq cs hirr χ (F72.Rot.levelsL1_of cs hirr χ) (F49.compat_c1 cs χ)]
                exact (HXP6S3Aux.mem_clusters_iff.mp hC0).1
              have hProd : F48.jvProd χ C0 = c := by
                obtain ⟨_, hle, hlen⟩ := (F48.Gamma.mem_gammaJV χ C0).1 hγ
                have hn := F48.Ncc.reflLength_cox cs χ
                have hcard := HXP6S3Aux.card_of_mem_clusters hC0
                rw [F48.RlApi.absLe_iff] at hle
                have hz : F48.reflLength cs ((F48.jvProd χ C0)⁻¹ * c) = 0 := by
                  dsimp only [c]
                  rw [hlen, hcard, hn] at hle
                  omega
                rwa [F48.RlApi.reflLength_eq_zero_iff, inv_mul_eq_one] at hz
              rw [yu, hchain, hProd, mul_assoc (χ.prod false), inv_mul_cancel, mul_one, white]
            have chain_step (p : ℕ) (hp : p + 1 < last) : rp (full (p + 1)) * y (p + 1) = y p := by
              let f := F48.levProd χ C0 (p + 1)
              let v := χ.prod false * (HXT63.chainU χ C0 (p + 1))⁻¹
              have hstep : HXT63.chainU χ C0 (p + 1) = f * HXT63.chainU χ C0 p :=
                HXT84.chainU_succ χ C0 p (by dsimp [last] at hp; omega)
              have hb (b : V) (hb : b ∈ full (p + 1)) :
                  F16.rootRefl cs (R b) = v * F16.rootRefl cs b * v⁻¹ := by
                have hc := full_mem hb
                have he : R b = -σ v b := by
                  change HXP6SQIAux.retainedRoot (χ := χ) C0 b = _
                  rw [HXP6SQIAux.retainedRoot, ite_eq_left hc.1,
                    HXP6S3Aux.col_eq_at_level hirr (by dsimp [last] at hp; omega) hc.2,
                    F16.Glue.geometricRepresentation_mul_apply, neg_one_smul]
                have hbr := F48.RootApi.mem_roots_of_mem_aPos cs (cpos b hc.1)
                rw [he, F48.RootApi.rootRefl_neg cs (F16.Glue.geometricRepresentation_mem_roots cs v hbr),
                  F48.RootApi.rootRefl_conj cs hbr]
              have hprod (D : List V) (hD : ∀ b ∈ D, b ∈ full (p + 1)) :
                  rp D = v * (D.map (F16.rootRefl cs)).prod * v⁻¹ := by
                induction D with
                | nil => simp [rp]
                | cons b D ih =>
                  rw [rp_cons, hb b (hD b (by simp)), ih (fun j hj => hD j (List.mem_cons_of_mem _ hj)),
                    List.map_cons, List.prod_cons]
                  group
              rw [hprod _ (fun _ h => h), yu (p + 1), yu p]
              change (v * f * v⁻¹) * (v * c * χ.prod false) =
                χ.prod false * (HXT63.chainU χ C0 p)⁻¹ * c * χ.prod false
              dsimp only [v]
              rw [hstep]
              group
            have tail_y (n : ℕ) (hn : n < last) : rp (lists n) = y (last - (n + 1)) := by
              induction n with
              | zero =>
                change (1 : W) = y (last - (0 + 1))
                rw [show last - (0 + 1) = χ.order + 1 from rfl, chain_end]
              | succ n ih =>
                change rp (full (last - (n + 1)) ++ lists n) = y (last - (n + 1 + 1))
                rw [rp_app, ih (by omega)]
                have he : last - (n + 1 + 1) + 1 = last - (n + 1) := by omega
                simpa only [he] using chain_step (last - (n + 1 + 1)) (by omega)
            have y_test (a : V) (ha : a ∈ L) (han : a ∉ C0) : σ (y (P6V.col χ a)) (l a) = g a := by
              let p := P6V.col χ a
              have hp := (level a (HXP6SQIAux.link_vertex_is_almost_positive ha)).1
              obtain ⟨i, hi, _, _, _, hg', hai⟩ := out_data a ha han
              have hn : χ.colour i ≠ decide ((p + 1) % 2 = 1) := by
                change χ.colour i = decide (p % 2 = 1) at hi
                rw [HXT84.colour_succ, hi]
                cases decide (p % 2 = 1) <;> decide
              have hxv : F16.xv χ a = (1 / 2 : ℝ) • σ (HXT84.gLev χ p) (ω i) :=
                (congrArg (F16.xv χ) hai).trans (HXT84.xv_posRoot cs χ ω hω p hi)
              rw [hg', yu]
              change σ (χ.prod false * (HXT84.chainU χ C0 p)⁻¹ * c * χ.prod false) (σ (χ.prod false) (F16.xv χ a)) = _
              rw [← F16.Glue.geometricRepresentation_mul_apply, mul_assoc _ (χ.prod false), white, mul_one,
                hxv, map_smul, ← F16.Glue.geometricRepresentation_mul_apply]
              change (1 / 2 : ℝ) • σ (χ.prod false * (HXT84.chainU χ C0 p)⁻¹ * c * HXT84.gLev χ p) (ω i) = _
              rw [mul_assoc _ c, ← HXT84.gLev_two cs χ p]
              change (1 / 2 : ℝ) • σ (χ.prod false * (HXT84.chainU χ C0 p)⁻¹ *
                (HXT84.gLev χ (p + 1) * χ.prod (decide ((p + 1) % 2 = 1)))) (ω i) = _
              rw [← mul_assoc, F16.Glue.geometricRepresentation_mul_apply,
                F44.Orth.prod_weight_ne cs χ hω hn, mul_assoc,
                HXT84.chainU_inv_mul_gLev cs hirr χ C0 hp]
              change (1 / 2 : ℝ) • σ (χ.prod false * (χ.prod false * d (p + 1))) (ω i) = _
              rw [← mul_assoc, white, one_mul]
            let T := rp (dropK (tail 0))
            have tE : T ∈ E := by
              have h (D : List V) (hD : ∀ b ∈ D, b ∈ J) : rp D ∈ E := by
                induction D with
                | nil => exact eone
                | cons b D ih =>
                  rw [rp_cons]
                  have hb := hD b (by simp)
                  exact emul _ _ (reflE _ ⟨rr b (jC b hb), baseU b hb⟩)
                    (ih (fun j hj => hD j (List.mem_cons_of_mem _ hj)))
              apply h
              intro b hb
              have hh := List.mem_filter.mp hb
              exact Finset.mem_sdiff.mpr ⟨(list_mem (last - 0) (by omega) b hh.1).1, of_decide_eq_true hh.2⟩
            have T_test (a : V) (ha : a ∈ L) (han : a ∉ C0) : σ T (l a) = g a := by
              let q := P6V.col χ a + 1
              have hq : 0 < q ∧ q ≤ last := by dsimp [q, last]; have h := hnonterminal a ha han; omega
              have he0 : σ (rp (tail q)) (l a) = g a := by
                change σ (rp (lists (last - q))) (l a) = _
                rw [tail_y _ (by omega), show last - (last - q + 1) = P6V.col χ a by dsimp [q] at *; omega]
                exact y_test a ha han
              have he1 : σ (rp (dropK (tail q))) (l a) = g a := by
                have h := prune (tail q) (list_nd _ (by omega)) (fun b hb => (list_mem _ (by omega) b hb).1)
                  (l a) (fun k hk => by
                    obtain ⟨D, hD, hKD, haD⟩ := HXP6SQIAux.cluster_contains_link_vertex ha
                    rw [he0, swap (g a) (l k), swap (l a) (l k)]
                    exact (hg a ha k (hKC hk)).trans
                      (HXP6SQIAux.beta_eq_pairing_on_face hirr (HXP6S3Aux.mem_clusters_iff.mp hD).1
                        haD.1 (hKD hk)))
                exact h.trans he0
              have h (n p : ℕ) (hp : p + n = q) : σ (rp (dropK (tail p))) (l a) = g a := by
                induction n generalizing p with
                | zero =>
                  have he : p = q := by omega
                  rwa [he]
                | succ n ih =>
                  have hp' : p < last := by omega
                  rw [tail_step p hp', show dropK (full p ++ tail (p + 1)) =
                    dropK (full p) ++ dropK (tail (p + 1)) by simp [dropK, List.filter_append],
                    rp_app, F16.Glue.geometricRepresentation_mul_apply, ih (p + 1) (by omega)]
                  apply rp_fixes
                  · exact fun b hb => (full_mem (List.mem_filter.mp hb).1).1
                  · intro b hb
                    have hh := List.mem_filter.mp hb
                    have hc := full_mem hh.1
                    have he := HXP6S3Aux.col_eq_at_level hirr (show p ≤ χ.order + 1 by dsimp [last] at hp'; omega) hc.2
                    exact early_g a ha han b (Finset.mem_sdiff.mpr ⟨hc.1, of_decide_eq_true hh.2⟩)
                      (by dsimp [q] at hp; omega)
              exact h q 0 (Nat.zero_add q)
            let F (x y : V) := G (x - σ T x) y
            have diffU (s : W) (hs : s ∈ E) (x : V) : x - σ s x ∈ U := by
              apply (upair _).mpr
              intro k hk
              have he : G (σ s x) (l k) = G x (l k) := by
                have h := invpair s⁻¹ x (l k)
                simpa only [inv_inv, einv s hs k hk] using h
              rw [LinearMap.BilinForm.sub_left, he, sub_self]
            have Fflip (x y : V) : F x y = G (y - σ T⁻¹ y) x := by
              simp only [F, LinearMap.BilinForm.sub_left]
              rw [swap x y, swap (σ T x) y, ← invpair]
            have Fcongr {x x' y y' : V} (hx : agree x x') (hy : agree y y') : F x y = F x' y' := by
              calc
                F x y = F x y' := hy _ (diffU T tE x)
                _ = F x' y' := by rw [Fflip x, Fflip x']; exact hx _ (diffU _ (einv _ tE) _)
            have Fshift (x y : V) : F (σ T x) (σ T y) = F x y := by
              change G (σ T x - σ T (σ T x)) (σ T y) = _
              rw [← map_sub, F16.Glue.geometricForm_geometricRepresentation]
            have Fnegshift (x y : V) : F (-x) (σ T y) = F y x := by
              simp only [F, LinearMap.BilinForm.sub_left, map_neg, LinearMap.BilinForm.neg_left]
              change -(G x (σ T y)) - -(G (σ T x) (σ T y)) = _
              rw [F16.Glue.geometricForm_geometricRepresentation]
              rw [swap x y, swap x (σ T y)]
              ring
            have Fout (a b : V) (ha : a ∈ L) (han : a ∉ C0) : F (l a) (l b) = G (R a) (l b) := by
              change G (l a - σ T (l a)) (l b) = _
              rw [T_test a ha han, HXP6SQIAux.test_difference_eq_retainedRoot hirr hC0 ha han (hg a ha)]
            have early_fix (b : V) (hb : b ∈ L) (hbn : b ∉ C0) (p : ℕ) (hp : p < P6V.col χ b) :
                σ (HXT63.chainU χ C0 p) (F16.xv χ b) = F16.xv χ b := by
              let q := P6V.col χ b
              obtain ⟨i, _, hr, _, _, _, _⟩ := out_data b hb hbn
              have hq : q ≤ χ.order + 1 := (level b (HXP6SQIAux.link_vertex_is_almost_positive hb)).1
              have hpos : σ (d q)⁻¹ (R b) ∈ F16.positiveRoots cs := by
                rw [hr, F16.Glue.geometricRepresentation_inv_apply_apply]
                exact HXP6SQIAux.simpleRoot_positive i
              have hf (s : ℕ) (hs : s < q) :
                  σ (F48.levProd χ C0 s) (F16.xv χ b) = F16.xv χ b := by
                apply F48.Bw39.prod_fix_of_perp cs (full s)
                · exact fun k hk => F48.RootApi.mem_roots_of_mem_aPos cs (cpos k (full_mem hk).1)
                · intro k hk
                  have hh := full_mem hk
                  have he := HXP6S3Aux.col_eq_at_level hirr (show s ≤ χ.order + 1 by omega) hh.2
                  have hz := past_zero _ (outQ b hb hbn).1 (outQ b hb hbn).2 k hh.1 (by
                    rw [he]
                    exact positive_before _ (outQ b hb hbn).1 (s + 1) q (by omega)
                      (by dsimp [last]; omega) hpos)
                  have h := HXP6SQIAux.retainedRoot_pairing hirr hC0
                    (HXP6SQIAux.link_vertex_is_almost_positive hb) hh.1
                  change G (R b) (l k) = _ at h
                  rw [hz, ite_eq_right hbn, one_mul, ite_eq_left (show P6V.col χ k ≤ P6V.col χ b by omega)] at h
                  rw [swap, ← neg_eq_zero]
                  exact h.symm
              induction p with
              | zero =>
                change σ (HXT84.chainU χ C0 0) (F16.xv χ b) = _
                rw [HXT84.chainU_zero]
                exact hf 0 hp
              | succ p ih =>
                have hi' : F16.CoxeterSystem.geometricRepresentation cs (HXT84.chainU χ C0 p) (F16.xv χ b) =
                    F16.xv χ b := ih (by omega)
                change σ (HXT84.chainU χ C0 (p + 1)) (F16.xv χ b) = _
                rw [HXT84.chainU_succ χ C0 p (by omega), F16.Glue.geometricRepresentation_mul_apply, hi']
                exact hf (p + 1) hp
            have later_nonneg (a b : V) (ha : a ∈ L) (hb : b ∈ L) (han : a ∉ C0) (hbn : b ∉ C0)
                (hba : P6V.col χ b ≤ P6V.col χ a) : 0 ≤ G (R a) (l b) := by
              obtain ⟨i, _, hei, _, _, _, _⟩ := out_data a ha han
              obtain ⟨j, _, _, _, hw, _, _⟩ := out_data b hb hbn
              rw [hw, weight_pair]
              have h := positive_before (R a) (outQ a ha han).1 _ _ hba
                (by have ht := hnonterminal a ha han; dsimp [last]; omega)
                (by rw [hei, F16.Glue.geometricRepresentation_inv_apply_apply];
                    exact HXP6SQIAux.simpleRoot_positive i)
              exact mul_nonneg (by norm_num) (h.2 j)
            have earlier_compat (a b : V) (ha : a ∈ L) (hb : b ∈ L) (han : a ∉ C0) (hbn : b ∉ C0)
                (hne : a ≠ b) (hab : P6V.col χ a ≤ P6V.col χ b) :
                (F16.Compat χ a b ↔ G (R a) (l b) = 0) ∧ G (R a) (l b) ≤ 0 := by
              have haP := HXP6SQIAux.link_vertex_is_almost_positive ha
              have hbP := HXP6SQIAux.link_vertex_is_almost_positive hb
              have hc := HXP6SQIAux.directed_compat_iff hirr haP hbP hne hab
              obtain ⟨i, _, hia', hia, _, _, pa⟩ := out_data a ha han
              obtain ⟨j, _, _, _, hwb, _, pb⟩ := out_data b hb hbn
              by_cases he : P6V.col χ a = P6V.col χ b
              · have hij : i ≠ j := fun e => hne (pa.trans (by rw [he, e, ← pb]))
                have ⟨hp, hbq⟩ := level b hbP
                have ⟨_, hap⟩ := level a haP
                have hz : G (R a) (l b) = 0 := by
                  rw [hwb, weight_pair, ← he]
                  rw [hia', F16.Glue.geometricRepresentation_inv_apply_apply]
                  simp [F16.simpleRoot, hij, Ne.symm hij]
                have hx := HXT90.form_xv_eq_zero_of_lev_adj cs hirr χ (HXT62.cluster_pairwise cs hirr χ)
                  hp hab (by omega : P6V.col χ b ≤ P6V.col χ a + 1) hbq hap hne.symm
                exact ⟨by rw [hc, hx, hz], hz.le⟩
              have hlt : P6V.col χ a < P6V.col χ b := lt_of_le_of_ne hab he
              have hx : G (R a) (l b) = G (F16.xv χ b) a := by
                let v := HXT63.chainU χ C0 (P6V.col χ a)
                have hRa : R a = σ (χ.prod false) (σ v⁻¹ a) := by
                  change HXP6SQIAux.retainedRoot (χ := χ) C0 a = _
                  rw [HXP6SQIAux.retainedRoot, ite_eq_right han, one_smul]
                rw [hRa]
                change G (σ (χ.prod false) (σ v⁻¹ a)) (σ (χ.prod false) (F16.xv χ b)) = _
                rw [F16.Glue.geometricForm_geometricRepresentation, invpair, early_fix b hb hbn _ hlt, swap]
              refine ⟨by rw [hx]; exact hc, ?_⟩
              have h := HXP6SQIAux.keptPrefix_stays_negative hirr hC0
                (show P6V.col χ a + 1 ≤ P6V.col χ b by omega)
                (show P6V.col χ b ≤ last by have hh := hnonterminal b hb hbn; dsimp [last]; omega)
                (outQ a ha han).1 (by
                  rw [hia, map_neg, F16.Glue.geometricRepresentation_inv_apply_apply, neg_neg]
                  exact HXP6SQIAux.simpleRoot_positive i)
              rw [hwb, weight_pair]
              exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
                (neg_nonneg.mp (show 0 ≤ -((σ (d (P6V.col χ b))⁻¹ (R a)) j) from h.2 j))
            have mixed_compat (a b : V) (ha : a ∈ L) (hbn : b ∈ C0) (han : a ∉ C0) :
                F16.Compat χ a b ↔ G (R a) (l b) = 0 := by
              have haP := HXP6SQIAux.link_vertex_is_almost_positive ha
              have hbP := cpos b hbn
              have hab : a ≠ b := fun h => han (h.symm ▸ hbn)
              have h := HXP6SQIAux.retainedRoot_pairing hirr hC0 haP hbn
              change G (R a) (l b) = _ at h
              rw [ite_eq_right han, one_mul] at h
              by_cases hc : P6V.col χ b ≤ P6V.col χ a
              · rw [h, ite_eq_left hc, neg_eq_zero,
                  (F49.compat_c1 cs χ).1 a haP b hbP,
                  HXP6SQIAux.directed_compat_iff hirr hbP haP hab.symm hc]
              · rw [h, ite_eq_right hc, HXP6SQIAux.directed_compat_iff hirr haP hbP hab (by omega)]
            have compatF (a b : V) (ha : a ∈ L) (hb : b ∈ L) (hne : a ≠ b) :
                F16.Compat χ a b ↔ (a ∉ C0 → 0 ≤ F (l a) (l b)) ∧ (b ∉ C0 → 0 ≤ F (l b) (l a)) := by
              have hsym := (F49.compat_c1 cs χ).1 a (HXP6SQIAux.link_vertex_is_almost_positive ha)
                b (HXP6SQIAux.link_vertex_is_almost_positive hb)
              by_cases hac : a ∈ C0
              · by_cases hbc : b ∈ C0
                · have h := ((F16.CpfApi.mem_gammaC_iff χ _).mp
                    (HXP6S3Aux.mem_clusters_iff.mp hC0).1).2 a hac b hbc hne
                  simp [hac, hbc, h]
                · rw [hsym, mixed_compat b a hb hac hbc]
                  simp only [hac, hbc, not_true_eq_false, not_false_eq_true, false_implies, true_implies, true_and]
                  rw [Fout b a hb hbc]
                  exact ⟨fun h => h.ge, fun h => le_antisymm (pos_pairs _ (outQ b hb hbc).1 (outQ b hb hbc).2 a hac) h⟩
              · by_cases hbc : b ∈ C0
                · rw [mixed_compat a b ha hbc hac]
                  simp only [hac, hbc, not_true_eq_false, not_false_eq_true, false_implies, true_implies, and_true]
                  rw [Fout a b ha hac]
                  exact ⟨fun h => h.ge, fun h => le_antisymm (pos_pairs _ (outQ a ha hac).1 (outQ a ha hac).2 b hbc) h⟩
                · simp only [hac, hbc, not_false_eq_true, true_implies]
                  rw [Fout a b ha hac, Fout b a hb hbc]
                  rcases le_total (P6V.col χ a) (P6V.col χ b) with h | h
                  · have he := earlier_compat a b ha hb hac hbc hne h
                    rw [he.1]
                    exact ⟨fun hz => ⟨hz.ge, later_nonneg b a hb ha hbc hac h⟩, fun h => le_antisymm he.2 h.1⟩
                  · have he := earlier_compat b a hb ha hbc hac hne.symm h
                    rw [hsym, he.1]
                    exact ⟨fun hz => ⟨later_nonneg a b ha hb hac hbc h, hz.ge⟩, fun h => le_antisymm he.2 h.2⟩
            let star (a : V) := if ha : a ∈ L then (image_exists a ha).choose else a
            have hstar (a : V) (ha : a ∈ L) : star a ∈ L ∧ agree (l (star a)) (u a) := by
              simpa only [star, dite_eq_left ha] using (image_exists a ha).choose_spec
            have label_inj (a b : V) (ha : a ∈ L) (hb : b ∈ L) (h : agree (l a) (l b)) : a = b :=
              HXP6SQIAux.eq_of_positive_proportional_link_classes hirr ha hb zero_lt_one
                (by simpa only [one_smul] using (Submodule.Quotient.eq S).mp (agreeQ _ _ h))
            let f : ↥L → ↥L := fun a => ⟨star a, (hstar a a.property).1⟩
            have fSurj : Function.Surjective f := by
              intro b
              obtain ⟨a, ha, hb⟩ := preimage_exists b b.property
              have hs := hstar a ha
              exact ⟨⟨a, ha⟩, Subtype.ext (label_inj _ _ hs.1 b.property
                (fun r hr => (hs.2 r hr).trans (hb r hr).symm))⟩
            have starInj : Set.InjOn star (L : Set V) := by
              intro a ha b hb h
              exact congrArg Subtype.val
                ((Finite.surjective_iff_bijective.mp fSurj).1
                  (show f ⟨a, ha⟩ = f ⟨b, hb⟩ from Subtype.ext h))
            have signedEq (a : V) (ha : a ∈ L) :
                agree (l (star a)) (if a ∈ C0 then -l a else σ T (l a)) := by
              have hs := (hstar a ha).2
              by_cases h : a ∈ C0
              · simpa only [u, h, ite_true, neg_one_smul, HXP6SQIAux.isG_eq_lpt_on_cluster hirr hC0 h (hg a ha), l] using hs
              · simpa only [u, h, ite_false, one_smul, T_test a ha h] using hs
            have compat_forward (a b : V) (ha : a ∈ L) (hb : b ∈ L) (hne : a ≠ b)
                (hc : F16.Compat χ a b) : F16.Compat χ (star a) (star b) := by
              have hsym := (F49.compat_c1 cs χ).1 a (HXP6SQIAux.link_vertex_is_almost_positive ha)
                b (HXP6SQIAux.link_vertex_is_almost_positive hb)
              have hsign (x y : V) (hx : x ∈ L) (hy : y ∈ L) (hn : x ≠ y) (hxy : F16.Compat χ x y)
                  (hxn : star x ∉ C0) : 0 ≤ F (l (star x)) (l (star y)) := by
                have hh := (compatF x y hx hy hn).mp hxy
                by_cases hyc : y ∈ C0
                · rw [Fout _ _ (hstar x hx).1 hxn, signedEq y hy _ (outQ _ (hstar x hx).1 hxn).2,
                    ite_eq_left hyc, map_neg, neg_nonneg]
                  exact pos_pairs _ (outQ _ (hstar x hx).1 hxn).1 (outQ _ (hstar x hx).1 hxn).2 y hyc
                · rw [Fcongr (signedEq x hx) (signedEq y hy), ite_eq_right hyc]
                  by_cases hxc : x ∈ C0
                  · rw [ite_eq_left hxc, Fnegshift]
                    exact hh.2 hyc
                  · rw [ite_eq_right hxc, Fshift]
                    exact hh.1 hxc
              exact (compatF _ _ (hstar a ha).1 (hstar b hb).1 (fun h => hne (starInj ha hb h))).mpr
                ⟨hsign a b ha hb hne hc, hsign b a hb ha hne.symm (hsym.mp hc)⟩
            let im (D : Finset V) := (D \ K).image star ∪ K
            have hfK : K ∈ F16.gammaC χ := (F16.CpfApi.gammaC_isComplex cs χ).2 C0
              (HXP6S3Aux.mem_clusters_iff.mp hC0).1 K hKC
            have activeD {D : Finset V} (hD : D ∈ P6V.clusters χ) (hKD : K ⊆ D) {a : V}
                (ha : a ∈ D \ K) : a ∈ L := by
              obtain ⟨h, hn⟩ := Finset.mem_sdiff.mp ha
              exact HXP6SQIAux.mem_link_of_cluster hD hKD ⟨h, hn⟩
            have cross_compat (a b : V) (ha : a ∈ L) (hb : b ∈ K) : F16.Compat χ a b := by
              obtain ⟨D, hD, hKD, haD⟩ := HXP6SQIAux.cluster_contains_link_vertex ha
              exact ((F16.CpfApi.mem_gammaC_iff χ _).mp (HXP6S3Aux.mem_clusters_iff.mp hD).1).2
                a haD.1 b (hKD hb) (fun h => haD.2 (h.symm ▸ hb))
            have imCluster (D : Finset V) (hD : D ∈ P6V.clusters χ) (hKD : K ⊆ D) :
                im D ∈ P6V.clusters χ ∧ K ⊆ im D := by
              have hface : im D ∈ F16.gammaC χ := by
                apply (F16.CpfApi.mem_gammaC_iff χ _).mpr
                constructor
                · intro a ha
                  rcases Finset.mem_union.mp ha with h | h
                  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
                    exact HXP6SQIAux.link_vertex_is_almost_positive (hstar b (activeD hD hKD hb)).1
                  · exact cpos a (hKC h)
                · intro a ha b hb hne
                  rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
                  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
                    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
                    have hn : x ≠ y := fun e => hne (congrArg star e)
                    apply compat_forward x y (activeD hD hKD hx) (activeD hD hKD hy) hn
                    exact ((F16.CpfApi.mem_gammaC_iff χ _).mp (HXP6S3Aux.mem_clusters_iff.mp hD).1).2
                      x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1 hn
                  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
                    exact cross_compat _ _ (hstar x (activeD hD hKD hx)).1 hb
                  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
                    have hh := (hstar y (activeD hD hKD hy)).1
                    exact ((F49.compat_c1 cs χ).1 _ (HXP6SQIAux.link_vertex_is_almost_positive hh)
                      a (cpos a (hKC ha))).mp (cross_compat (star y) a hh ha)
                  · exact ((F16.CpfApi.mem_gammaC_iff χ _).mp hfK).2 a ha b hb hne
              have hdis : Disjoint ((D \ K).image star) K := by
                rw [Finset.disjoint_left]
                intro x hx hk
                obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
                exact (HXP6SQIAux.linkVerts_iff.mp (hstar a (activeD hD hKD ha)).1).1 hk
              have hci : (im D).card = Fintype.card B := by
                change ((D \ K).image star ∪ K).card = _
                rw [Finset.card_union_of_disjoint hdis,
                  Finset.card_image_of_injOn (fun a ha b hb h => starInj (activeD hD hKD ha) (activeD hD hKD hb) h),
                  Finset.card_sdiff_of_subset hKD]
                have hc := HXP6S3Aux.card_of_mem_clusters hD
                have hle := Finset.card_le_card hKD
                omega
              refine ⟨(HXP6S3Aux.mem_clusters_iff).mpr ⟨hface, ?_⟩, Finset.subset_union_right⟩
              intro E hE hsub
              obtain ⟨D', hD', hED'⟩ := HXP6SQIAux.extend_face_to_cluster hE
              apply Finset.eq_of_subset_of_card_le hsub
              rw [hci, ← HXP6S3Aux.card_of_mem_clusters hD']
              exact Finset.card_le_card hED'
            let Fam := (P6V.clusters χ).filter (fun D => K ⊆ D)
            have fam_mem (D : Finset V) : D ∈ Fam ↔ D ∈ P6V.clusters χ ∧ K ⊆ D := Finset.mem_filter
            let φ : ↥Fam → ↥Fam := fun D =>
              ⟨im D, (fam_mem _).mpr (imCluster _ ((fam_mem _).mp D.property).1 ((fam_mem _).mp D.property).2)⟩
            have phiInj : Function.Injective φ := by
              intro D E h
              have hd := (fam_mem _).mp D.property
              have he := (fam_mem _).mp E.property
              have hh : im D = im E := congrArg Subtype.val h
              have sub (A B : Finset V) (hA : A ∈ Fam) (hB : B ∈ Fam)
                  (h : im A = im B) : A ⊆ B := by
                obtain ⟨hA, hKA⟩ := (fam_mem _).mp hA
                obtain ⟨hB, hKB⟩ := (fam_mem _).mp hB
                intro a ha
                by_cases hak : a ∈ K
                · exact hKB hak
                have ha' : a ∈ A \ K := Finset.mem_sdiff.mpr ⟨ha, hak⟩
                have hmem : star a ∈ im B := h ▸ Finset.mem_union_left K (Finset.mem_image_of_mem star ha')
                rcases Finset.mem_union.mp hmem with hx | hx
                · obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hx
                  exact (starInj (activeD hB hKB hb) (activeD hA hKA ha') hba) ▸ (Finset.mem_sdiff.mp hb).1
                · exact ((HXP6SQIAux.linkVerts_iff.mp (hstar a (activeD hA hKA ha')).1).1 hx).elim
              exact Subtype.ext (Finset.Subset.antisymm (sub _ _ D.property E.property hh)
                (sub _ _ E.property D.property hh.symm))
            have phiSurj := Finite.injective_iff_surjective.mp phiInj
            have class_image (D : Finset V) (hD : D ∈ P6V.clusters χ) (hKD : K ⊆ D) :
                (fun a => S.mkQ (u a)) '' ((D : Set V) \ (K : Set V)) =
                  (fun b => S.mkQ (l b)) '' ((im D : Set V) \ (K : Set V)) := by
              ext z
              constructor
              · rintro ⟨a, ha, rfl⟩
                have ha' : a ∈ L := HXP6SQIAux.mem_link_of_cluster hD hKD ha
                obtain ⟨hb, he⟩ := hstar a ha'
                exact ⟨star a, ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _
                  (Finset.mem_sdiff.mpr ⟨ha.1, ha.2⟩)), (HXP6SQIAux.linkVerts_iff.mp hb).1⟩,
                  agreeQ _ _ he⟩
              · rintro ⟨b, hb, rfl⟩
                have hm : b ∈ im D := hb.1
                rcases Finset.mem_union.mp hm with h | h
                · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
                  obtain ⟨ha', han⟩ := Finset.mem_sdiff.mp ha
                  exact ⟨a, ⟨ha', han⟩, (agreeQ _ _ (hstar a (activeD hD hKD ha)).2).symm⟩
                · exact (hb.2 h).elim
            change ∀ Z : Set (V ⧸ S),
              (∃ D ∈ P6V.clusters χ, K ⊆ D ∧ (fun a => S.mkQ (u a)) '' ((D : Set V) \ (K : Set V)) = Z) ↔
              (∃ E ∈ P6V.clusters χ, K ⊆ E ∧ (fun b => S.mkQ (l b)) '' ((E : Set V) \ (K : Set V)) = Z)
            intro Z
            constructor
            · rintro ⟨D, hD, hKD, hZ⟩
              obtain ⟨hE, hKE⟩ := imCluster D hD hKD
              exact ⟨im D, hE, hKE, (class_image D hD hKD).symm.trans hZ⟩
            · rintro ⟨E, hE, hKE, hZ⟩
              obtain ⟨D, hD⟩ := phiSurj ⟨E, (fam_mem _).mpr ⟨hE, hKE⟩⟩
              have hd := (fam_mem _).mp D.property
              have he : im D.val = E := congrArg Subtype.val hD
              refine ⟨D.val, hd.1, hd.2, (class_image D.val hd.1 hd.2).trans ?_⟩
              rw [he]
              exact hZ)
      refine ⟨star, hbij, hfaces, ?_⟩
      intro a ha v hv
      change a ∈ P6SQI.linkVerts χ K at ha
      have he : g a = v := HXP6JUAux.eq_of_cluster_pairings hirr hC0
        (fun b hb => (hg a ha b hb).trans (hv b hb).symm)
      by_cases hac : a ∈ C0 <;> simpa [u, he, hac] using hsigned a ha
