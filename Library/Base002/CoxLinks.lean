/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base002.Defs
public import Library.Base001.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F2.CoxLinks

open F1 F2

attribute [local instance high] Finset.decidableDforallFinset

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-! ## 1. Standard parabolic subgroups: monotonicity, `W_B = ⊤`, `W_∅ = ⊥`, intersections -/

section Parabolic

theorem parabolic_mono (cs : CoxeterSystem M W) {I J : Set B} (h : I ⊆ J) :
    parabolic cs I ≤ parabolic cs J :=
  Subgroup.closure_mono (Set.image_mono h)

theorem parabolic_univ (cs : CoxeterSystem M W) : parabolic cs Set.univ = ⊤ := by
  unfold parabolic
  rw [Set.image_univ]
  exact cs.subgroup_closure_range_simple

theorem parabolic_empty (cs : CoxeterSystem M W) : parabolic cs ∅ = ⊥ := by
  unfold parabolic
  rw [Set.image_empty, Subgroup.closure_empty]

theorem simple_mem_parabolic (cs : CoxeterSystem M W) {J : Set B} {j : B} (hj : j ∈ J) :
    cs.simple j ∈ parabolic cs J :=
  Subgroup.subset_closure (Set.mem_image_of_mem _ hj)

/-- A finite intersection of maximal parabolics `W_{B \ {f i}}` lies in `W_{B \ f(S)}`. -/
theorem mem_parabolic_of_forall (cs : CoxeterSystem M W) (hP : ParabolicFacts cs) {ι : Type*}
    (S : Finset ι) (f : ι → B) (z : W) (h : ∀ i ∈ S, z ∈ parabolic cs {f i}ᶜ) :
    z ∈ parabolic cs {b | ∀ i ∈ S, b ≠ f i} := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hs : {b : B | ∀ i ∈ (∅ : Finset ι), b ≠ f i} = Set.univ := by
      ext b; simp
    rw [hs, parabolic_univ]
    exact Subgroup.mem_top z
  | insert a S _ ih =>
    have h1 : z ∈ parabolic cs {f a}ᶜ := h a (Finset.mem_insert_self a S)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h3 : z ∈ parabolic cs {f a}ᶜ ⊓ parabolic cs {b | ∀ i ∈ S, b ≠ f i} :=
      Subgroup.mem_inf.mpr ⟨h1, h2⟩
    rw [hP.inf_eq] at h3
    have hs : ({f a}ᶜ ∩ {b | ∀ i ∈ S, b ≠ f i} : Set B) = {b | ∀ i ∈ insert a S, b ≠ f i} := by
      ext b
      simp
    rw [hs] at h3
    exact h3

end Parabolic

/-! ## 2. Faces, common elements and chambers -/

section Faces

/-- the colour condition is
implied by the common-element condition. -/
theorem isCosetFace_iff_common (P : B → Subgroup W) (σ : Finset (CosetVertex P)) :
    IsCosetFace P σ ↔ ∃ w : W, ∀ v ∈ σ, (QuotientGroup.mk w : W ⧸ P v.1) = v.2 := by
  constructor
  · exact fun h => h.2
  · rintro ⟨w, hw⟩
    refine ⟨?_, w, hw⟩
    rintro ⟨a, x⟩ hu ⟨b, y⟩ hv (h : a = b)
    subst h
    have h1 := hw _ hu
    have h2 := hw _ hv
    simp only at h1 h2
    rw [← h1, ← h2]

/-- `w` is a common element of the vertices of `σ`. -/
def IsCommon (cs : CoxeterSystem M W) (σ : Finset (CoxVertex cs)) (w : W) : Prop :=
  ∀ v ∈ σ, (QuotientGroup.mk w : W ⧸ maxParabolic cs v.1) = v.2

/-- The colours not used by `σ`. -/
def freeCol (cs : CoxeterSystem M W) (σ : Finset (CoxVertex cs)) : Set B :=
  {b | ∀ v ∈ σ, b ≠ v.1}

/-- (suggested): membership in the Coxeter complex. -/
theorem mem_coxeterComplex_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (σ : Finset (CoxVertex cs)) : σ ∈ coxeterComplex cs ↔ IsCosetFace (maxParabolic cs) σ := by
  unfold coxeterComplex cosetComplex
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_coxeterComplex_iff_common [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (σ : Finset (CoxVertex cs)) : σ ∈ coxeterComplex cs ↔ ∃ w : W, IsCommon cs σ w := by
  rw [mem_coxeterComplex_iff, isCosetFace_iff_common]
  rfl

theorem mem_chamber_iff [Fintype B] (cs : CoxeterSystem M W) (w : W) (v : CoxVertex cs) :
    v ∈ chamber cs w ↔ (QuotientGroup.mk w : W ⧸ maxParabolic cs v.1) = v.2 := by
  obtain ⟨a, c⟩ := v
  simp only [chamber, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp hs
    exact eq_of_heq h
  · intro h
    exact ⟨a, by subst h; rfl⟩

theorem mk_mem_chamber [Fintype B] (cs : CoxeterSystem M W) (w : W) (s : B) :
    (⟨s, QuotientGroup.mk w⟩ : CoxVertex cs) ∈ chamber cs w :=
  (mem_chamber_iff cs w _).mpr rfl

/-- Two vertices of one chamber with the same colour are equal. -/
theorem eq_of_mem_chamber [Fintype B] (cs : CoxeterSystem M W) (w : W) {v v' : CoxVertex cs}
    (hv : v ∈ chamber cs w) (hv' : v' ∈ chamber cs w) (h : v.1 = v'.1) : v = v' := by
  obtain ⟨a, c⟩ := v
  obtain ⟨b, c'⟩ := v'
  rw [mem_chamber_iff] at hv hv'
  simp only at h hv hv'
  subst h
  rw [← hv, ← hv']

theorem isCommon_of_subset_chamber [Fintype B] (cs : CoxeterSystem M W) {σ : Finset (CoxVertex cs)}
    {w : W} (h : σ ⊆ chamber cs w) : IsCommon cs σ w :=
  fun v hv => (mem_chamber_iff cs w v).mp (h hv)

/-- (suggested): every face lies in the chamber of each of its common elements. -/
theorem subset_chamber [Fintype B] [Finite W] (cs : CoxeterSystem M W) (σ : Finset (CoxVertex cs))
    (w : W) (hw : ∀ v ∈ σ, (QuotientGroup.mk w : W ⧸ maxParabolic cs v.1) = v.2) : σ ⊆ chamber cs w := by
  intro v hv
  rw [mem_chamber_iff]
  exact hw v hv

/-- (suggested). -/
theorem card_chamber [Fintype B] (cs : CoxeterSystem M W) (w : W) :
    (chamber cs w).card = Fintype.card B := by
  simp [chamber, Finset.card_map, Finset.card_univ]

theorem mem_of_subset_chamber [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    {σ : Finset (CoxVertex cs)} {w : W} (h : σ ⊆ chamber cs w) : σ ∈ coxeterComplex cs :=
  (mem_coxeterComplex_iff_common cs σ).mpr ⟨w, isCommon_of_subset_chamber cs h⟩

theorem chamber_mem [Fintype B] [Finite W] (cs : CoxeterSystem M W) (w : W) :
    chamber cs w ∈ coxeterComplex cs :=
  mem_of_subset_chamber cs (subset_refl _)

theorem exists_subset_chamber [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    {σ : Finset (CoxVertex cs)} (hσ : σ ∈ coxeterComplex cs) : ∃ w : W, σ ⊆ chamber cs w := by
  obtain ⟨w, hw⟩ := (mem_coxeterComplex_iff_common cs σ).mp hσ
  exact ⟨w, subset_chamber cs σ w hw⟩

theorem card_le_of_mem [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    {σ : Finset (CoxVertex cs)} (hσ : σ ∈ coxeterComplex cs) : σ.card ≤ Fintype.card B := by
  obtain ⟨w, hw⟩ := exists_subset_chamber cs hσ
  rw [← card_chamber cs w]
  exact Finset.card_le_card hw

/-- The common elements of a face `σ` with common element `w` are exactly `w W_{freeCol σ}`. -/
theorem isCommon_iff (cs : CoxeterSystem M W) (hP : ParabolicFacts cs) (σ : Finset (CoxVertex cs))
    {w : W} (hw : IsCommon cs σ w) (x : W) :
    IsCommon cs σ x ↔ w⁻¹ * x ∈ parabolic cs (freeCol cs σ) := by
  constructor
  · intro hx
    apply mem_parabolic_of_forall cs hP σ Sigma.fst (w⁻¹ * x)
    intro v hv
    have h1 := hw v hv
    have h2 := hx v hv
    rw [← h2] at h1
    exact QuotientGroup.eq.mp h1
  · intro hx v hv
    have hsub : freeCol cs σ ⊆ ({v.1}ᶜ : Set B) := fun b hb => hb v hv
    have h1 : w⁻¹ * x ∈ maxParabolic cs v.1 := parabolic_mono cs hsub hx
    rw [← hw v hv]
    exact (QuotientGroup.eq.mpr h1).symm

end Faces

section PartA

theorem isComplex' [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    [LinearOrder (CoxVertex cs)] : IsComplex (coxeterComplex cs) := by
  refine ⟨mem_of_subset_chamber cs (w := 1) (Finset.empty_subset _), ?_⟩
  intro s hs t hts
  obtain ⟨w, hw⟩ := exists_subset_chamber cs hs
  exact mem_of_subset_chamber cs (hts.trans hw)

theorem colour_injective' [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    [LinearOrder (CoxVertex cs)] :
    ∀ σ ∈ coxeterComplex cs, ∀ u ∈ σ, ∀ v ∈ σ, u.1 = v.1 → u = v := by
  intro σ hσ
  exact ((mem_coxeterComplex_iff cs σ).mp hσ).1

theorem isBalanced' [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    [LinearOrder (CoxVertex cs)] (d : ℕ) (e : B ≃ Fin (d + 1)) :
    IsBalanced (coxeterComplex cs) (fun v => e v.1) := by
  intro s hs u hu v hv h
  exact colour_injective' cs s hs u hu v hv (e.injective h)

theorem eq_chamber_of_mem_facets [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    [LinearOrder (CoxVertex cs)] {F : Finset (CoxVertex cs)} (hF : F ∈ facets (coxeterComplex cs)) :
    ∃ w : W, chamber cs w = F := by
  unfold facets at hF
  rw [Finset.mem_filter] at hF
  obtain ⟨w, hw⟩ := exists_subset_chamber cs hF.1
  exact ⟨w, (hF.2 _ (chamber_mem cs w) hw).symm⟩

theorem chamber_mem_facets [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    [LinearOrder (CoxVertex cs)] (w : W) : chamber cs w ∈ facets (coxeterComplex cs) := by
  unfold facets
  rw [Finset.mem_filter]
  refine ⟨chamber_mem cs w, fun t ht hsub => Finset.eq_of_subset_of_card_le hsub ?_⟩
  rw [card_chamber]
  exact card_le_of_mem cs ht

theorem sup_card [Fintype B] [Finite W] (cs : CoxeterSystem M W) :
    (coxeterComplex cs).sup Finset.card = Fintype.card B := by
  apply le_antisymm
  · exact Finset.sup_le (fun s hs => card_le_of_mem cs hs)
  · rw [← card_chamber cs 1]
    exact Finset.le_sup (f := Finset.card) (chamber_mem cs 1)

theorem isPure_dim' [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    [LinearOrder (CoxVertex cs)] :
    IsPure (coxeterComplex cs) ∧ dim (coxeterComplex cs) = (Fintype.card B : ℤ) - 1 := by
  have hdim : dim (coxeterComplex cs) = (Fintype.card B : ℤ) - 1 := by
    unfold dim
    rw [sup_card]
  refine ⟨?_, hdim⟩
  intro F hF
  obtain ⟨w, rfl⟩ := eq_chamber_of_mem_facets cs hF
  rw [hdim, card_chamber]

theorem facets' [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    [LinearOrder (CoxVertex cs)] (hP : ParabolicFacts cs) :
    (∀ w : W, chamber cs w ∈ facets (coxeterComplex cs)) ∧ Function.Injective (chamber cs) ∧
      ∀ F ∈ facets (coxeterComplex cs), ∃ w : W, chamber cs w = F := by
  refine ⟨chamber_mem_facets cs, ?_, fun F hF => eq_chamber_of_mem_facets cs hF⟩
  intro w w' h
  have hmem : ∀ s ∈ (Finset.univ : Finset B), w⁻¹ * w' ∈ parabolic cs {id s}ᶜ := by
    intro s _
    have h1 : (⟨s, QuotientGroup.mk w'⟩ : CoxVertex cs) ∈ chamber cs w := by
      rw [h]; exact mk_mem_chamber cs w' s
    rw [mem_chamber_iff] at h1
    exact QuotientGroup.eq.mp h1
  have h2 := mem_parabolic_of_forall cs hP Finset.univ id (w⁻¹ * w') hmem
  have hs : {b : B | ∀ i ∈ (Finset.univ : Finset B), b ≠ id i} = ∅ := by
    ext b; simp
  rw [hs, parabolic_empty, Subgroup.mem_bot] at h2
  exact inv_mul_eq_one.mp h2

end PartA

section Links

variable [Fintype B] [Finite W] (cs : CoxeterSystem M W) [LinearOrder (CoxVertex cs)]

/-- The facet of the link of `τ` indexed by `u`: the chamber of `y u` minus `τ`. -/
noncomputable def linkF (τ : Finset (CoxVertex cs)) (y u : W) : Finset (CoxVertex cs) :=
  chamber cs (y * u) \ τ

/-- The restriction: the vertices of `linkF` whose colour is a right descent of `u`. -/
noncomputable def linkR (τ : Finset (CoxVertex cs)) (y u : W) : Finset (CoxVertex cs) :=
  (linkF cs τ y u).filter (fun v => cs.length (u * cs.simple v.1) < cs.length u)

variable {cs}

omit [LinearOrder (CoxVertex cs)] in
theorem tau_subset_chamber (hP : ParabolicFacts cs) {τ : Finset (CoxVertex cs)} {y : W}
    (hy : IsCommon cs τ y) {u : W} (hu : u ∈ parabolic cs (freeCol cs τ)) :
    τ ⊆ chamber cs (y * u) := by
  apply subset_chamber cs τ (y * u)
  refine (isCommon_iff cs hP τ hy (y * u)).mpr ?_
  rw [inv_mul_cancel_left]
  exact hu

omit [LinearOrder (CoxVertex cs)] in
/-- A vertex of the chamber of `y u` lies outside `τ` iff its colour is free for `τ`. -/
theorem not_mem_tau_iff (hP : ParabolicFacts cs) {τ : Finset (CoxVertex cs)} {y : W}
    (hy : IsCommon cs τ y) {u : W} (hu : u ∈ parabolic cs (freeCol cs τ)) {v : CoxVertex cs}
    (hv : v ∈ chamber cs (y * u)) : v ∉ τ ↔ v.1 ∈ freeCol cs τ := by
  constructor
  · intro hvτ t ht hvt
    apply hvτ
    rw [eq_of_mem_chamber cs (y * u) hv (tau_subset_chamber hP hy hu ht) hvt]
    exact ht
  · intro hvK hvτ
    exact hvK v hvτ rfl

theorem mem_linkF_iff (hP : ParabolicFacts cs) {τ : Finset (CoxVertex cs)} {y : W}
    (hy : IsCommon cs τ y) {u : W} (hu : u ∈ parabolic cs (freeCol cs τ)) (v : CoxVertex cs) :
    v ∈ linkF cs τ y u ↔ v ∈ chamber cs (y * u) ∧ v.1 ∈ freeCol cs τ := by
  unfold linkF
  rw [Finset.mem_sdiff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (not_mem_tau_iff hP hy hu h1).mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (not_mem_tau_iff hP hy hu h1).mpr h2⟩

theorem union_subset_chamber (hP : ParabolicFacts cs) {τ : Finset (CoxVertex cs)} {y : W}
    (hy : IsCommon cs τ y) {u : W} (hu : u ∈ parabolic cs (freeCol cs τ)) {G : Finset (CoxVertex cs)}
    (hG : G ⊆ linkF cs τ y u) : G ∪ τ ⊆ chamber cs (y * u) :=
  Finset.union_subset (hG.trans Finset.sdiff_subset) (tau_subset_chamber hP hy hu)

/-- If `R u ⊆ H` (and `H ∪ τ` lies in the chamber of `y u`), then `u` is the minimal representative of its coset
modulo `W_J`, `J` the colours free for `H ∪ τ`. -/
theorem isMinRep_of_linkR_subset (hP : ParabolicFacts cs) {τ : Finset (CoxVertex cs)} {y : W}
    (hy : IsCommon cs τ y) {u : W} (hu : u ∈ parabolic cs (freeCol cs τ)) {H : Finset (CoxVertex cs)}
    (hR : linkR cs τ y u ⊆ H) : IsMinRep cs (freeCol cs (H ∪ τ)) u := by
  rw [hP.minRep_iff]
  intro j hj
  rcases lt_or_gt_of_ne (cs.length_mul_simple_ne u j) with hlt | hgt
  · exfalso
    have hjτ : j ∈ freeCol cs τ := fun t ht => hj t (Finset.mem_union_right _ ht)
    have hvF : (⟨j, QuotientGroup.mk (y * u)⟩ : CoxVertex cs) ∈ linkF cs τ y u :=
      (mem_linkF_iff hP hy hu _).mpr ⟨mk_mem_chamber cs (y * u) j, hjτ⟩
    have hvR : (⟨j, QuotientGroup.mk (y * u)⟩ : CoxVertex cs) ∈ linkR cs τ y u := by
      unfold linkR
      rw [Finset.mem_filter]
      exact ⟨hvF, hlt⟩
    exact hj _ (Finset.mem_union_left _ (hR hvR)) rfl
  · exact hgt

end Links

/-- (suggested): -/
theorem link_shellingPartition [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    [LinearOrder (CoxVertex cs)] (hP : ParabolicFacts cs) (τ : Finset (CoxVertex cs))
    (hτ : τ ∈ coxeterComplex cs) :
    ∃ (I : Finset W) (F R : W → Finset (CoxVertex cs)) (rk : W → ℕ),
      ShellingPartition (link (coxeterComplex cs) τ) I F R rk ∧
        (∀ u ∈ I, (F u).card = Fintype.card B - τ.card) ∧ (I.filter (fun u => R u = F u)).card = 1 := by
  obtain ⟨y, hy⟩ := (mem_coxeterComplex_iff_common cs τ).mp hτ
  set K : Set B := freeCol cs τ with hK
  have hfin : (parabolic cs K : Set W).Finite := Set.toFinite _
  have hI : ∀ u : W, u ∈ hfin.toFinset ↔ u ∈ parabolic cs K := fun u => by
    rw [Set.Finite.mem_toFinset]; rfl
  have hlink : ∀ G : Finset (CoxVertex cs), G ∈ link (coxeterComplex cs) τ ↔
      G ∈ coxeterComplex cs ∧ Disjoint G τ ∧ G ∪ τ ∈ coxeterComplex cs := fun G => by
    unfold link
    rw [Finset.mem_filter]
  -- the common elements of `G ∪ τ` for `G` in an interval
  have hcommon : ∀ u ∈ parabolic cs K, ∀ G : Finset (CoxVertex cs), G ⊆ linkF cs τ y u →
      IsCommon cs (G ∪ τ) (y * u) := fun u hu G hG =>
    isCommon_of_subset_chamber cs (union_subset_chamber hP hy hu hG)
  -- two indices whose intervals contain `G` differ by an element of `W_J`, `J` free for `G ∪ τ`
  have hdiff : ∀ u ∈ parabolic cs K, ∀ u' ∈ parabolic cs K, ∀ G : Finset (CoxVertex cs),
      G ⊆ linkF cs τ y u → G ⊆ linkF cs τ y u' → u⁻¹ * u' ∈ parabolic cs (freeCol cs (G ∪ τ)) := by
    intro u hu u' hu' G hG hG'
    have h1 := (isCommon_iff cs hP (G ∪ τ) (hcommon u hu G hG) (y * u')).mp (hcommon u' hu' G hG')
    rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left] at h1
  refine ⟨hfin.toFinset, linkF cs τ y, linkR cs τ y, cs.length, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- sub
    intro u _
    exact Finset.filter_subset _ _
  · -- mem
    intro u hu G _ hGF
    rw [hI] at hu
    rw [hlink]
    refine ⟨mem_of_subset_chamber cs (hGF.trans Finset.sdiff_subset), ?_,
      mem_of_subset_chamber cs (union_subset_chamber hP hy hu hGF)⟩
    exact Finset.disjoint_of_subset_left hGF Finset.sdiff_disjoint
  · -- cover
    intro G hG
    rw [hlink] at hG
    obtain ⟨_, hdisj, hGτ⟩ := hG
    obtain ⟨x, hx⟩ := (mem_coxeterComplex_iff_common cs _).mp hGτ
    have hxτ : IsCommon cs τ x := fun v hv => hx v (Finset.mem_union_right _ hv)
    have hu0 : y⁻¹ * x ∈ parabolic cs K := (isCommon_iff cs hP τ hy x).mp hxτ
    obtain ⟨v, hvJ, hmin⟩ := hP.exists_minRep (freeCol cs (G ∪ τ)) (y⁻¹ * x)
    have hJK : freeCol cs (G ∪ τ) ⊆ K := fun b hb t ht => hb t (Finset.mem_union_right _ ht)
    have hu : y⁻¹ * x * v ∈ parabolic cs K := mul_mem hu0 (parabolic_mono cs hJK hvJ)
    have hyu : y * (y⁻¹ * x * v) = x * v := by rw [mul_assoc, mul_inv_cancel_left]
    have hcom : IsCommon cs (G ∪ τ) (y * (y⁻¹ * x * v)) := by
      refine (isCommon_iff cs hP (G ∪ τ) hx _).mpr ?_
      rw [hyu, inv_mul_cancel_left]
      exact hvJ
    have hsub := subset_chamber cs _ _ hcom
    have hGF : G ⊆ linkF cs τ y (y⁻¹ * x * v) := by
      intro g hg
      unfold linkF
      rw [Finset.mem_sdiff]
      exact ⟨hsub (Finset.mem_union_left _ hg), Finset.disjoint_left.mp hdisj hg⟩
    refine ⟨y⁻¹ * x * v, (hI _).mpr hu, ?_, hGF⟩
    intro r hr
    by_contra hrG
    unfold linkR at hr
    rw [Finset.mem_filter] at hr
    obtain ⟨hrF, hdesc⟩ := hr
    rw [mem_linkF_iff hP hy hu] at hrF
    have hrJ : r.1 ∈ freeCol cs (G ∪ τ) := by
      intro t ht hrt
      have := eq_of_mem_chamber cs _ hrF.1 (hsub ht) hrt
      subst this
      rcases Finset.mem_union.mp ht with h | h
      · exact hrG h
      · exact hrF.2 r h rfl
    have := hmin (cs.simple r.1) (simple_mem_parabolic cs hrJ)
    omega
  · -- unique
    intro u hu u' hu' G hRG hGF hRG' hGF'
    rw [hI] at hu hu'
    have h1 := isMinRep_of_linkR_subset hP hy hu hRG
    have h2 := isMinRep_of_linkR_subset hP hy hu' hRG'
    exact hP.minRep_unique _ u u' h1 h2 (hdiff u hu u' hu' G hGF hGF')
  · -- drop
    intro u hu u' hu' G hRG hGF r hr hRG' hGF'
    rw [hI] at hu hu'
    have hG'F : G.erase r ⊆ linkF cs τ y u := (Finset.erase_subset r G).trans hGF
    have hd := hdiff u hu u' hu' (G.erase r) hG'F hGF'
    have hmin' := isMinRep_of_linkR_subset hP hy hu' hRG'
    unfold linkR at hr
    rw [Finset.mem_filter] at hr
    obtain ⟨hrF, hdesc⟩ := hr
    rw [mem_linkF_iff hP hy hu] at hrF
    have hrJ : r.1 ∈ freeCol cs (G.erase r ∪ τ) := by
      intro t ht hrt
      have := eq_of_mem_chamber cs _ hrF.1 (union_subset_chamber hP hy hu hG'F ht) hrt
      subst this
      rcases Finset.mem_union.mp ht with h | h
      · exact (Finset.notMem_erase r G) h
      · exact hrF.2 r h rfl
    have hle : cs.length u' ≤ cs.length u := by
      have := hmin' (u'⁻¹ * u) (by
        have := inv_mem hd
        rwa [mul_inv_rev, inv_inv] at this)
      rwa [mul_inv_cancel_left] at this
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have hminu : IsMinRep cs (freeCol cs (G.erase r ∪ τ)) u := by
        intro z hz
        have := hmin' (u'⁻¹ * u * z) (mul_mem (by
          have := inv_mem hd
          rwa [mul_inv_rev, inv_inv] at this) hz)
        rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul] at this
        omega
      have := hminu (cs.simple r.1) (simple_mem_parabolic cs hrJ)
      omega
  · -- card F u
    intro u hu
    rw [hI] at hu
    unfold linkF
    rw [Finset.card_sdiff_of_subset (tau_subset_chamber hP hy hu), card_chamber]
  · -- exactly one full interval
    obtain ⟨u0, ⟨hu0K, hu0d⟩, huniq⟩ := hP.existsUnique_fullDescent ‹Finite W› K
    have hfull : ∀ u ∈ parabolic cs K,
        (linkR cs τ y u = linkF cs τ y u ↔ ∀ s ∈ K, cs.length (u * cs.simple s) < cs.length u) := by
      intro u hu
      constructor
      · intro h s hs
        have hvF : (⟨s, QuotientGroup.mk (y * u)⟩ : CoxVertex cs) ∈ linkF cs τ y u :=
          (mem_linkF_iff hP hy hu _).mpr ⟨mk_mem_chamber cs (y * u) s, hs⟩
        rw [← h] at hvF
        unfold linkR at hvF
        exact (Finset.mem_filter.mp hvF).2
      · intro h
        unfold linkR
        apply Finset.filter_true_of_mem
        intro v hv
        exact h v.1 ((mem_linkF_iff hP hy hu v).mp hv).2
    rw [Finset.card_eq_one]
    refine ⟨u0, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
    · rw [Finset.mem_filter, hI]
      exact ⟨hu0K, (hfull u0 hu0K).mpr hu0d⟩
    · intro x hx
      rw [Finset.mem_filter, hI] at hx
      exact huniq x ⟨hx.1, (hfull x hx.1).mp hx.2⟩

theorem isHomologySphere_of [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    [LinearOrder (CoxVertex cs)] (hP : ParabolicFacts cs) (hsh : ShellMatchProp (CoxVertex cs) W)
    (hmo : MorseProp (CoxVertex cs)) :
    IsHomologySphere (coxeterComplex cs) ((Fintype.card B : ℤ) - 1) := by
  have : Fintype (CoxVertex cs) := Fintype.ofFinite _
  refine ⟨isComplex' cs, ?_⟩
  intro τ hτ
  obtain ⟨I, F, R, rk, hpart, hcard, hone⟩ := link_shellingPartition cs hP τ hτ
  have hcx : IsComplex (link (coxeterComplex cs) τ) :=
    F1.Sphere.sphereFacts.isComplex_link _ τ (isComplex' cs) hτ
  obtain ⟨Mt, hM, hacyc, hcrit⟩ := hsh _ I F R rk hcx hpart
  have hτB : τ.card ≤ Fintype.card B := card_le_of_mem cs hτ
  have hcritcard : ∀ s ∈ critical (link (coxeterComplex cs) τ) Mt,
      (s.card : ℤ) = ((Fintype.card B : ℤ) - 1 - (τ.card : ℤ)) + 1 := by
    intro s hs
    rw [hcrit] at hs
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
    rw [hcard u (Finset.mem_filter.mp hu).1]
    push_cast [hτB]
    ring
  obtain ⟨hvan, ⟨e⟩⟩ := hmo _ Mt _ hcx hM hacyc hcritcard
  have hc1 : (critical (link (coxeterComplex cs) τ) Mt).card = 1 := by
    rw [hcrit]
    obtain ⟨u0, hu0⟩ := Finset.card_eq_one.mp hone
    rw [hu0, Finset.image_singleton, Finset.card_singleton]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hc1
  have : Unique (critical (link (coxeterComplex cs) τ) Mt) :=
    { default := ⟨c, by rw [hc]; exact Finset.mem_singleton_self c⟩
      uniq := fun x => by
        obtain ⟨xv, hxv⟩ := x
        apply Subtype.ext
        show xv = c
        have hx := hxv
        rw [hc] at hx
        exact Finset.mem_singleton.mp hx }
  intro i
  constructor
  · intro hi
    have hid : i = (Fintype.card B : ℤ) - 1 - (τ.card : ℤ) := by rw [hi]
    rw [hid]
    exact ⟨e.trans (LinearEquiv.funUnique _ ℤ ℤ)⟩
  · intro hi
    exact hvan i hi

end F2.CoxLinks
