/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.G2
public import Library.Steps.G4
public import Library.Steps.D2

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P3SHD

open F16

/-- The hyperplane of `γ`: `{x : (γ, x) = 0}`. -/
def rootHyp {B : Type} (M : CoxeterMatrix B) (γ : B →₀ ℝ) : Set (B →₀ ℝ) := {x | E1.formP M γ x = 0}

/-- The positive roots whose hyperplanes contain `H_β ∩ H_γ`: the set of the hyperplanes through `H_β ∩ H_γ`. -/
def thru {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (β γ : B →₀ ℝ) : Set (B →₀ ℝ) :=
  {ε | ε ∈ positiveRoots cs ∧ rootHyp M β ∩ rootHyp M γ ⊆ rootHyp M ε}

/-- The closure of the region of the hyperplanes of the positive roots `P` that contains the dominant chamber: the `x` with
`(ε, x) ≥ 0` for every `ε ∈ P`. -/
def regionCl {B : Type} (M : CoxeterMatrix B) (P : Set (B →₀ ℝ)) : Set (B →₀ ℝ) := {x | ∀ ε ∈ P, 0 ≤ E1.formP M ε x}

/-- it defines a facet of their region containing the dominant
chamber (it meets the closed region in a set whose span is `H_δ`). -/
def IsBasicHyp {B : Type} (M : CoxeterMatrix B) (P : Set (B →₀ ℝ)) (δ : B →₀ ℝ) : Prop :=
  δ ∈ P ∧ ((Submodule.span ℝ (regionCl M P ∩ rootHyp M δ) : Submodule ℝ (B →₀ ℝ)) : Set (B →₀ ℝ)) = rootHyp M δ

/-- different root hyperplanes, `H_β` basic and `H_γ` not basic in the set of the hyperplanes
through `H_β ∩ H_γ`. -/
def Cuts {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (β γ : B →₀ ℝ) : Prop :=
  β ∈ positiveRoots cs ∧ γ ∈ positiveRoots cs ∧ rootHyp M β ≠ rootHyp M γ ∧
    IsBasicHyp M (thru cs β γ) β ∧ ¬ IsBasicHyp M (thru cs β γ) γ

/-- The points of `H_γ` on no hyperplane that cuts `H_γ`. -/
def uncut {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (γ : B →₀ ℝ) : Set (B →₀ ℝ) :=
  rootHyp M γ \ ⋃ β ∈ {β | Cuts cs β γ}, rootHyp M β

/-- the closure of a connected component of `uncut γ` (topology of `B → ℝ`). -/
def IsShard {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (γ : B →₀ ℝ)
    (S : Set (B →₀ ℝ)) : Prop :=
  ∃ x ∈ uncut cs γ, S = Finsupp.equivFunOnFinite ⁻¹'
    closure (connectedComponentIn (Finsupp.equivFunOnFinite '' uncut cs γ) (Finsupp.equivFunOnFinite x))

/-- **The proposition "the walls are shards"** (the earlier paper on the shellability of reflection-fixed complexes), for every finite Coxeter system, colouring and class `J`. -/
def SH : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F26.Bicolouring cs) (e : Bool),
    (∀ γ ∈ positiveRoots cs, IsShard cs γ (G2.Wall χ e γ)) ∧
    ∀ γ ∈ positiveRoots cs, (∃ Ψ : Set (B →₀ ℝ), G1.IsPlane (cs := cs) Ψ ∧ G1.IsNonBasic cs Ψ γ) →
      (∃ S₁ S₂ : Set (B →₀ ℝ), IsShard cs γ S₁ ∧ IsShard cs γ S₂ ∧ S₁ ≠ S₂) ∧
      ∀ S : Set (B →₀ ℝ), IsShard cs γ S → (∃ γ' ∈ positiveRoots cs, S = G2.Wall χ e γ') → S = G2.Wall χ e γ

def UNIT_P3SHD : Prop := SH

end P3SHD

namespace HXP3SHDAux

open F16 P3SHD

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W}

omit [Fintype B] in
theorem hyp_ker (b : B →₀ ℝ) :
    rootHyp M b = (LinearMap.ker ((F16.CoxeterMatrix.geometricForm M) b) : Set (B →₀ ℝ)) := by
  ext x
  simp [rootHyp, E1.formP]

/-- Taking the orthogonal complement twice identifies the normals through an intersection. -/
theorem thru_span (cs : CoxeterSystem M W) (b g v : B →₀ ℝ) :
    v ∈ thru cs b g ↔ v ∈ positiveRoots cs ∧ v ∈ Submodule.span ℝ ({b, g} : Set _) := by
  let U := Submodule.span ℝ ({b, g} : Set _)
  have hb : b ∈ U := Submodule.subset_span (by simp)
  have hg : g ∈ U := Submodule.subset_span (by simp)
  constructor
  · rintro ⟨hv, h⟩
    refine ⟨hv, ?_⟩
    change v ∈ U
    rw [← LinearMap.BilinForm.orthogonal_orthogonal (D2Aux.form_nondeg cs) D2Aux.form_isRefl U]
    intro x hx
    rw [F26.Glue.geometricForm_comm]
    simp only [hyp_ker] at h
    exact h ⟨hx b hb, hx g hg⟩
  · rintro ⟨hv, hspan⟩
    refine ⟨hv, ?_⟩
    obtain ⟨a, d, rfl⟩ := Submodule.mem_span_pair.mp hspan
    rintro x ⟨hb', hg'⟩
    change E1.formP M b x = 0 at hb'
    change E1.formP M g x = 0 at hg'
    change E1.formP M (a • b + d • g) x = 0
    rw [HXG2Aux.formP_comb, hb', hg']; ring

omit [Finite W] in
theorem eq_of_mem_rootLine {b g : B →₀ ℝ} (hb : b ∈ positiveRoots cs)
    (hg : g ∈ positiveRoots cs) (h : g ∈ Submodule.span ℝ {b}) : g = b := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
  have hb0 := F16.Glue.root_ne_zero cs hb.1
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hb0
  have hi' : 0 < b i := lt_of_le_of_ne (hb.2 i) (by simpa using hi.symm)
  apply HXG1Aux.prop_eq (cs := cs) hb.1 hg.1 _ ha.symm
  have hgi := hg.2 i
  rw [← ha, Finsupp.smul_apply, smul_eq_mul] at hgi
  exact nonneg_of_mul_nonneg_left hgi hi'

theorem eq_of_hyp_subset {b g : B →₀ ℝ} (hb : b ∈ positiveRoots cs)
    (hg : g ∈ positiveRoots cs) (h : rootHyp M b ⊆ rootHyp M g) : g = b := by
  have ht : g ∈ thru cs b b := ⟨hg, fun _ hx => h hx.1⟩
  apply eq_of_mem_rootLine hb hg
  simpa using ((thru_span cs b b g).mp ht).2

omit [Finite W] in
theorem independent_roots {b g : B →₀ ℝ} (hb : b ∈ positiveRoots cs)
    (hg : g ∈ positiveRoots cs) (hne : b ≠ g) : LinearIndependent ℝ ![b, g] := by
  apply (LinearIndependent.pair_iff' (F16.Glue.root_ne_zero cs hb.1)).2
  intro a ha
  exact hne (eq_of_mem_rootLine hb hg (Submodule.mem_span_singleton.mpr ⟨a, ha⟩)).symm

omit [Finite W] in
theorem pair_dimension {b g : B →₀ ℝ} (hb : b ∈ positiveRoots cs)
    (hg : g ∈ positiveRoots cs) (hne : b ≠ g) :
    Module.finrank ℝ (Submodule.span ℝ ({b, g} : Set _)) = 2 := by
  rw [← Matrix.range_cons_cons_empty b g ![], finrank_span_eq_card (independent_roots hb hg hne)]
  simp

omit [Finite W] in
theorem plane_pair {b g : B →₀ ℝ} (hb : b ∈ positiveRoots cs)
    (hg : g ∈ positiveRoots cs) (hne : b ≠ g) :
    G1.IsPlane (cs := cs) {v | v ∈ roots cs ∧ v ∈ Submodule.span ℝ ({b, g} : Set _)} := by
  exact ⟨_, pair_dimension hb hg hne, ⟨b, hb.1, g, hg.1,
    Submodule.subset_span (by simp), Submodule.subset_span (by simp), independent_roots hb hg hne⟩, rfl⟩

theorem thru_plane {Ψ : Set (B →₀ ℝ)} (hΨ : G1.IsPlane (cs := cs) Ψ) {b g : B →₀ ℝ}
    (hb : b ∈ Ψ ∩ positiveRoots cs) (hg : g ∈ Ψ ∩ positiveRoots cs) (hne : b ≠ g) :
    thru cs b g = Ψ ∩ positiveRoots cs := by
  obtain ⟨U, hdim, _, rfl⟩ := hΨ
  have hspan : Submodule.span ℝ ({b, g} : Set _) = U := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_le.mpr
      rintro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · exact hb.1.2
      · obtain rfl := Set.mem_singleton_iff.mp hz
        exact hg.1.2
    · rw [hdim, pair_dimension hb.2 hg.2 hne]
  ext v
  rw [thru_span, hspan]
  exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

theorem first_pair (χ : F26.Bicolouring cs) (e : Bool) {Ψ : Set (B →₀ ℝ)}
    (hΨ : G1.IsPlane (cs := cs) Ψ) {g : B →₀ ℝ} (hng : G1.IsNonBasic cs Ψ g) :
    ∃ b d, G2.IsFirst χ e Ψ b ∧ G1.IsBasic cs Ψ d ∧ b ≠ d ∧
      ∀ z, G1.IsBasic cs Ψ z ↔ z = b ∨ z = d := by
  obtain ⟨b, d, hne, basics, hneg, _⟩ := G1.unitProof_G1 B W M cs χ e Ψ hΨ ⟨g, hng⟩
  have hd := (basics d).2 (Or.inr rfl)
  exact ⟨b, d, ⟨(basics b).2 (Or.inl rfl), d, hd, hne.symm, hneg⟩, hd, hne, basics⟩

/-- On a basic hyperplane the other basic root selects a halfspace spanning the hyperplane. -/
theorem basic_facet (χ : F26.Bicolouring cs) (e : Bool) {Ψ : Set (B →₀ ℝ)}
    (hΨ : G1.IsPlane (cs := cs) Ψ) {b : B →₀ ℝ} (hb : G1.IsBasic cs Ψ b) :
    IsBasicHyp M (Ψ ∩ positiveRoots cs) b := by
  obtain ⟨d, hd, hne⟩ := HXG4e2Aux.other_basic Ψ hΨ χ e b hb
  obtain ⟨U, hdim, _, hU⟩ := hΨ
  have memU {z : B →₀ ℝ} (hz : z ∈ Ψ) : z ∈ U := ((hU ▸ hz) : z ∈ {v | v ∈ F26.roots cs ∧ v ∈ U}).2
  have comb := HXG1Aux.plane_span U hdim (memU hb.1) (memU hd.1)
    (independent_roots hb.2.1 hd.2.1 hne.symm)
  have region (x : B →₀ ℝ) (hbx : E1.formP M b x = 0) (hdx : 0 ≤ E1.formP M d x) :
      x ∈ regionCl M (Ψ ∩ positiveRoots cs) := by
    rintro z ⟨hz, hzp⟩
    obtain ⟨a, c, hzc⟩ := comb z (memU hz)
    have hc := HXG2Aux.coef_nonneg hb hd hne hz hzp hzc
    rw [hzc, HXG2Aux.formP_comb, hbx, mul_zero, zero_add]
    exact mul_nonneg hc hdx
  refine ⟨⟨hb.1, hb.2.1⟩, Set.Subset.antisymm ?_ ?_⟩
  · rw [hyp_ker]
    exact Submodule.span_le.mpr (fun _ h => h.2)
  · intro x hx
    change E1.formP M b x = 0 at hx
    by_cases hdx : 0 ≤ E1.formP M d x
    · exact Submodule.subset_span ⟨region x hx hdx, hx⟩
    · have hneg (t : B →₀ ℝ) : E1.formP M t (-x) = - E1.formP M t x := by
        simp [E1.formP]
      have hx' : E1.formP M b (-x) = 0 := by rw [hneg, hx, neg_zero]
      have hd' : 0 ≤ E1.formP M d (-x) := by rw [hneg]; linarith
      have hm : -x ∈ Submodule.span ℝ (regionCl M (Ψ ∩ positiveRoots cs) ∩ rootHyp M b) :=
        Submodule.subset_span ⟨region (-x) hx' hd', hx'⟩
      simpa using (Submodule.neg_mem _ hm)

theorem facet_iff_basic (χ : F26.Bicolouring cs) (e : Bool) {Ψ : Set (B →₀ ℝ)}
    (hΨ : G1.IsPlane (cs := cs) Ψ) {g : B →₀ ℝ} (hg : g ∈ Ψ ∩ positiveRoots cs) :
    IsBasicHyp M (Ψ ∩ positiveRoots cs) g ↔ G1.IsBasic cs Ψ g := by
  refine ⟨?_, basic_facet χ e hΨ⟩
  intro hfacet
  by_contra hnb
  have hn : G1.IsNonBasic cs Ψ g := ⟨hg.1, hg.2, hnb⟩
  obtain ⟨b, d, hf, hd, hne, _⟩ := first_pair χ e hΨ hn
  obtain ⟨a, c, ha, hc, hcomb⟩ := HXG2Aux.rank2 hΨ hn hf.1 hd hne.symm
  have hle : regionCl M (Ψ ∩ positiveRoots cs) ∩ rootHyp M g ⊆ rootHyp M b := by
    rintro x ⟨hx, hxg⟩
    have hb0 := hx b ⟨hf.1.1, hf.1.2.1⟩
    have hd0 := hx d ⟨hd.1, hd.2.1⟩
    change E1.formP M g x = 0 at hxg
    rw [hcomb, HXG2Aux.formP_comb] at hxg
    change E1.formP M b x = 0
    by_contra h
    have := mul_pos ha (lt_of_le_of_ne hb0 (Ne.symm h))
    linarith [mul_nonneg hc hd0]
  have hsub : rootHyp M g ⊆ rootHyp M b := by
    rw [hyp_ker (M := M) b] at hle ⊢
    rw [← hfacet.2]
    exact Submodule.span_le.mpr hle
  exact hnb (eq_of_hyp_subset hg.2 hf.1.2.1 hsub ▸ hf.1)

theorem first_cuts (χ : F26.Bicolouring cs) (e : Bool) {Ψ : Set (B →₀ ℝ)}
    (hΨ : G1.IsPlane (cs := cs) Ψ) {g b : B →₀ ℝ} (hn : G1.IsNonBasic cs Ψ g)
    (hf : G2.IsFirst χ e Ψ b) : Cuts cs b g := by
  have hb : b ∈ Ψ ∩ positiveRoots cs := ⟨hf.1.1, hf.1.2.1⟩
  have hg : g ∈ Ψ ∩ positiveRoots cs := ⟨hn.1, hn.2.1⟩
  have hne : b ≠ g := fun h => hn.2.2 (h ▸ hf.1)
  refine ⟨hb.2, hg.2, fun h => hne (eq_of_hyp_subset hb.2 hg.2 h.le).symm, ?_⟩
  rw [thru_plane hΨ hb hg hne, facet_iff_basic χ e hΨ hb, facet_iff_basic χ e hΨ hg]
  exact ⟨hf.1, hn.2.2⟩

/-- Both basic hyperplanes of a cutting plane have the same trace on the hyperplane of g. -/
theorem cut_trace (χ : F26.Bicolouring cs) (e : Bool) {b g x : B →₀ ℝ}
    (hc : Cuts cs b g) (hxg : E1.formP M g x = 0) (hxb : E1.formP M b x = 0) :
    ∃ (Ψ : Set (B →₀ ℝ)) (f : B →₀ ℝ), G1.IsPlane (cs := cs) Ψ ∧ G1.IsNonBasic cs Ψ g ∧
      G2.IsFirst χ e Ψ f ∧ E1.formP M f x = 0 := by
  obtain ⟨hb, hg, hdiff, hbF, hgF⟩ := hc
  have hne : b ≠ g := fun h => hdiff (congrArg (rootHyp M) h)
  let Ψ : Set (B →₀ ℝ) := {v | v ∈ roots cs ∧ v ∈ Submodule.span ℝ ({b, g} : Set _)}
  have hp : G1.IsPlane (cs := cs) Ψ := plane_pair hb hg hne
  have hb' : b ∈ Ψ ∩ positiveRoots cs := ⟨⟨hb.1, Submodule.subset_span (by simp)⟩, hb⟩
  have hg' : g ∈ Ψ ∩ positiveRoots cs := ⟨⟨hg.1, Submodule.subset_span (by simp)⟩, hg⟩
  rw [thru_plane hp hb' hg' hne] at hbF hgF
  have hbasic := (facet_iff_basic χ e hp hb').mp hbF
  have hn : G1.IsNonBasic cs Ψ g := ⟨hg'.1, hg, fun h => hgF (basic_facet χ e hp h)⟩
  obtain ⟨f, d, hf, hd, hfd, hbasics⟩ := first_pair χ e hp hn
  refine ⟨Ψ, f, hp, hn, hf, ?_⟩
  rcases (hbasics b).mp hbasic with heq | heq
  · rwa [← heq]
  · obtain ⟨a, c, ha, _, hcomb⟩ := HXG2Aux.rank2 hp hn hf.1 hd hfd.symm
    rw [hcomb, HXG2Aux.formP_comb, ← heq, hxb, mul_zero, add_zero] at hxg
    exact (mul_eq_zero.mp hxg).resolve_left ha.ne'

omit [Fintype B] [Finite W] in
theorem mem_uncut {g x : B →₀ ℝ} :
    x ∈ uncut cs g ↔ E1.formP M g x = 0 ∧ ∀ b, Cuts cs b g → E1.formP M b x ≠ 0 := by
  simp [uncut, rootHyp]

theorem uncut_first (χ : F26.Bicolouring cs) (e : Bool) {g x : B →₀ ℝ} :
    x ∈ uncut cs g ↔ E1.formP M g x = 0 ∧
      ∀ Ψ, G1.IsPlane (cs := cs) Ψ → G1.IsNonBasic cs Ψ g →
        ∀ b, G2.IsFirst χ e Ψ b → E1.formP M b x ≠ 0 := by
  rw [mem_uncut]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun _ hΨ hn _ hf => h _ (first_cuts χ e hΨ hn hf)⟩
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun b hc hb => ?_⟩
    obtain ⟨Ψ, f, hΨ, hn, hf, hz⟩ := cut_trace χ e hc hx hb
    exact h Ψ hΨ hn f hf hz

theorem strict_uncut (χ : F26.Bicolouring cs) (e : Bool) (g : B →₀ ℝ) :
    G4c.Op χ e g ⊆ uncut cs g := by
  intro x hx
  exact (uncut_first χ e).2 ⟨hx.1, fun Ψ hp hn b hf => (hx.2 Ψ hp hn b hf).ne⟩

theorem strict_nonempty (χ : F26.Bicolouring cs) (e : Bool) {g : B →₀ ℝ}
    (hg : g ∈ positiveRoots cs) : (G4c.Op χ e g).Nonempty := by
  obtain ⟨R, hR, hRc, hgR⟩ := G4d.unitProof_G4d B W M cs χ e g hg
  exact ⟨_, G4b.unitProof_G4b B W M cs χ e g hg R hR hRc hgR (fun _ => 1) (fun _ _ => one_pos)⟩

theorem continuous_pair (b : B →₀ ℝ) :
    Continuous (fun p : B → ℝ => E1.formP M b (Finsupp.equivFunOnFinite.symm p)) := by
  let L := ((F16.CoxeterMatrix.geometricForm M) b).comp
    (Finsupp.linearEquivFunOnFinite ℝ ℝ B).symm.toLinearMap
  change Continuous (fun p => 2 * L p)
  exact continuous_const.mul L.continuous_of_finiteDimensional

/-- The strict wall is convex, and the intermediate value theorem keeps every sign fixed on its component. -/
theorem strict_component (χ : F26.Bicolouring cs) (e : Bool) {g x : B →₀ ℝ}
    (hg : g ∈ positiveRoots cs) (hx : x ∈ G4c.Op χ e g) :
    connectedComponentIn (Finsupp.equivFunOnFinite '' uncut cs g) (Finsupp.equivFunOnFinite x) =
      Finsupp.equivFunOnFinite '' G4c.Op χ e g := by
  let E : (B →₀ ℝ) ≃ (B → ℝ) := Finsupp.equivFunOnFinite
  let C := connectedComponentIn (E '' uncut cs g) (E x)
  have hstart : E x ∈ C := mem_connectedComponentIn (Set.mem_image_of_mem E (strict_uncut χ e g hx))
  have hsub : C ⊆ E '' uncut cs g := connectedComponentIn_subset _ _
  have hpc : IsPreconnected C := isPreconnected_connectedComponentIn
  apply Set.Subset.antisymm
  · intro p hp
    obtain ⟨y, hy, rfl⟩ := hsub hp
    refine ⟨y, ⟨hy.1, fun Ψ hΨ hn b hf => ?_⟩, rfl⟩
    let f := fun p : B → ℝ => E1.formP M b (E.symm p)
    have hfx : f (E x) < 0 := by simpa [f] using hx.2 Ψ hΨ hn b hf
    by_contra hnlt
    have hfy : 0 ≤ f (E y) := by simpa [f] using le_of_not_gt hnlt
    have hfc : Continuous f := continuous_pair b
    obtain ⟨q, hq, hzero⟩ := hpc.intermediate_value hstart hp hfc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (f (E x)) (f (E y)) from ⟨hfx.le, hfy⟩)
    obtain ⟨z, hz, rfl⟩ := hsub hq
    exact ((uncut_first χ e).mp hz).2 Ψ hΨ hn b hf (by simpa [f] using hzero)
  · have hconv := (G4c.unitProof_G4c B W M cs χ e g hg).1
    have hconv' : Convex ℝ (E '' G4c.Op χ e g) := by
      rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ a d ha hd had
      obtain rfl : d = 1 - a := by linarith
      refine ⟨_, hconv y hy z hz a ha (by linarith), ?_⟩
      ext i
      rfl
    exact hconv'.isPreconnected.subset_connectedComponentIn (Set.mem_image_of_mem E hx)
      (Set.image_mono (strict_uncut χ e g))

theorem strict_closure (χ : F26.Bicolouring cs) (e : Bool) {g : B →₀ ℝ}
    (hg : g ∈ positiveRoots cs) : G2.Wall χ e g = Finsupp.equivFunOnFinite ⁻¹'
      closure (Finsupp.equivFunOnFinite '' G4c.Op χ e g) := by
  ext y
  change y ∈ G2.Wall χ e g ↔ Finsupp.equivFunOnFinite y ∈ closure _
  rw [(G4c.unitProof_G4c B W M cs χ e g hg).2.2 (strict_nonempty χ e hg) y, Metric.mem_closure_iff]
  constructor
  · intro h ε hε
    obtain ⟨x, hx, hxy⟩ := h ε hε
    refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
    rw [dist_comm, dist_pi_lt_iff hε]
    exact fun i => by simpa [Real.dist_eq] using hxy i
  · intro h ε hε
    obtain ⟨_, ⟨x, hx, rfl⟩, hxy⟩ := h ε hε
    rw [dist_comm, dist_pi_lt_iff hε] at hxy
    exact ⟨x, hx, fun i => by simpa [Real.dist_eq] using hxy i⟩

theorem wall_shard (χ : F26.Bicolouring cs) (e : Bool) {g : B →₀ ℝ}
    (hg : g ∈ positiveRoots cs) : IsShard cs g (G2.Wall χ e g) := by
  obtain ⟨x, hx⟩ := strict_nonempty χ e hg
  refine ⟨x, strict_uncut χ e g hx, ?_⟩
  rw [strict_component χ e hg hx, strict_closure χ e hg]

theorem two_shards (χ : F26.Bicolouring cs) (e : Bool) {g : B →₀ ℝ} (hg : g ∈ positiveRoots cs)
    {Ψ : Set (B →₀ ℝ)} (hΨ : G1.IsPlane (cs := cs) Ψ) (hn : G1.IsNonBasic cs Ψ g) :
    ∃ S₁ S₂, IsShard cs g S₁ ∧ IsShard cs g S₂ ∧ S₁ ≠ S₂ := by
  obtain ⟨b, _, hf, _⟩ := first_pair χ e hΨ hn
  obtain ⟨x, hx⟩ := strict_nonempty χ e hg
  have hneg : -x ∈ uncut cs g := by
    obtain ⟨h0, havoid⟩ := mem_uncut.mp (strict_uncut χ e g hx)
    apply mem_uncut.mpr
    simpa [E1.formP] using And.intro h0 havoid
  let E : (B →₀ ℝ) ≃ (B → ℝ) := Finsupp.equivFunOnFinite
  let S := E ⁻¹' closure (connectedComponentIn (E '' uncut cs g) (E (-x)))
  have hm : -x ∈ S := subset_closure (mem_connectedComponentIn (Set.mem_image_of_mem E hneg))
  refine ⟨_, S, wall_shard χ e hg, ⟨-x, hneg, rfl⟩, fun heq => ?_⟩
  have hw : -x ∈ G2.Wall χ e g := heq.symm ▸ hm
  have hle := hw.2 Ψ hΨ hn b hf
  have hlt := hx.2 Ψ hΨ hn b hf
  have hnegpair : E1.formP M b (-x) = - E1.formP M b x := by simp [E1.formP]
  linarith

omit [Finite W] in
theorem shard_subset {g : B →₀ ℝ} {S : Set (B →₀ ℝ)} (h : IsShard cs g S) :
    S ⊆ rootHyp M g := by
  obtain ⟨x, hx, rfl⟩ := h
  let E : (B →₀ ℝ) ≃ (B → ℝ) := Finsupp.equivFunOnFinite
  let H : Set (B → ℝ) := {p | E1.formP M g (E.symm p) = 0}
  have hc : IsClosed H := isClosed_eq (continuous_pair g) continuous_const
  have hs : E '' uncut cs g ⊆ H := by
    rintro _ ⟨y, hy, rfl⟩
    change E1.formP M g (E.symm (E y)) = 0
    simpa using (mem_uncut.mp hy).1
  intro y hy
  have hmem : E y ∈ H := closure_minimal ((connectedComponentIn_subset _ _).trans hs) hc hy
  change E1.formP M g (E.symm (E y)) = 0 at hmem
  exact (E.symm_apply_apply y) ▸ hmem

/-- A codimension-one face in the wall determines its positive normal. -/
theorem wall_normal (χ : F26.Bicolouring cs) (e : Bool) {g d : B →₀ ℝ}
    (hg : g ∈ positiveRoots cs) (hd : d ∈ positiveRoots cs)
    (h : G2.Wall χ e d ⊆ rootHyp M g) : g = d := by
  obtain ⟨R, hR, hRc, hdR⟩ := G4d.unitProof_G4d B W M cs χ e d hd
  have hgR : g ∈ G3.PhiS χ e R := by
    refine ⟨hg.1, fun b hb => ?_⟩
    exact h (G2.unitProof_G2 B W M cs χ e d b hd
      (HXG4bAux.gamma_sub (F26.Glue.toF16 χ) hR hb) (hdR.2 b hb))
  have hdim : Module.finrank ℝ (Submodule.span ℝ (G3.PhiS χ e R)) + R.card = Fintype.card B :=
    F1C.unitProof_F1C B W M cs (F26.Glue.toF16 χ) e R hR
  have heq : Submodule.span ℝ {d} = Submodule.span ℝ (G3.PhiS χ e R) := by
    apply Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (Set.singleton_subset_iff.mpr hdR))
    rw [finrank_span_singleton (F16.Glue.root_ne_zero cs hd.1)]
    omega
  apply eq_of_mem_rootLine hd hg
  exact heq.symm ▸ Submodule.subset_span hgR

end HXP3SHDAux

theorem P3SHD.unitProof_P3SHD : P3SHD.UNIT_P3SHD := by
  intro B W _ _ M _ _ cs χ e
  refine ⟨fun _ hg => HXP3SHDAux.wall_shard χ e hg, ?_⟩
  rintro g hg ⟨Ψ, hΨ, hn⟩
  refine ⟨HXP3SHDAux.two_shards χ e hg hΨ hn, ?_⟩
  rintro S hS ⟨d, hd, rfl⟩
  rw [HXP3SHDAux.wall_normal χ e hg hd (HXP3SHDAux.shard_subset hS)]
