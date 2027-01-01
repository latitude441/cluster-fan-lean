/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.S9fan
public import Library.Steps.Qgflats

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace S94

open F16

/-- `PF'_X` (the earlier paper on the shellability of reflection-fixed complexes, Section 9): the cosets `w W_π`, `w ∈ W`, `π ≤_T c`, with `w Fix(π) ⊆ X`. -/
def PFof {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (c : W) (X : Submodule ℝ (B →₀ ℝ)) : Set (Set W) :=
  {s | ∃ w π : W, PRINTBR.absOrd cs π c ∧ s = PRINTBR.coset w (PRINTBR.ncPar cs π) ∧
    ∀ v ∈ PRINTBR.fixSp cs π, CoxeterSystem.geometricRepresentation cs w v ∈ X}

/-- `PF'_X ∖ {W}`, ordered by reverse inclusion. -/
abbrev Proper {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (c : W) (X : Submodule ℝ (B →₀ ℝ)) : Type :=
  {s : Set W // s ∈ PFof cs c X ∧ s ≠ Set.univ}ᵒᵈ

/-- `c` is a Coxeter element: the product of all simple reflections, each once, in some order. -/
def IsCoxElt {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (c : W) : Prop :=
  ∃ l : List B, l.Nodup ∧ (∀ i, i ∈ l) ∧ c = (l.map cs.simple).prod

open scoped ContinuousMap in
/-- Proposition 9.4 for the conjugates `c` of a bipartite Coxeter element. -/
def UNIT_S94C : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (c : W), IsConj (PRINTBR.coxC χ) c → ∀ A : Set (B →₀ ℝ), A ⊆ roots cs →
      ∀ [Fintype (Proper cs c (QGFlats.flatOf M A))], ∃ N : ℕ,
        Nonempty (P7C55S.Realization (S9Top.chains (Proper cs c (QGFlats.flatOf M A))) ≃ₕ
          P7C55S.SphereWedge ((Module.finrank ℝ (QGFlats.flatOf M A) : ℤ) - 1) N)

end S94

namespace S9NC

open F16 S94 FUSS
open scoped ContinuousMap

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

local notation "Bf" => CoxeterMatrix.geometricForm
local notation "ρ" => CoxeterSystem.geometricRepresentation

section Core

variable [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- The vertex of a positive root on the sheet of `w`. -/
noncomputable def vx (w : W) (b : B →₀ ℝ) : FussVtx B := ⟨b, 1, ρ cs w (xv χ b)⟩

theorem vx_inj (w : W) : Function.Injective (vx cs χ w) := fun _ _ h => congrArg FussVtx.root h

theorem mem_K (X : Submodule ℝ (B →₀ ℝ)) (s : Finset (FussVtx B)) : s ∈ QGFlats.placedInPos cs χ 1 X ↔
    ∃ f ∈ gammaC χ, (∀ b ∈ f, b ∈ positiveRoots cs) ∧ ∃ w : W, s = f.image (vx cs χ w) ∧ ∀ b ∈ f, ρ cs w (xv χ b) ∈ X := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  unfold QGFlats.placedInPos cpfMPos
  rw [Finset.mem_filter, Finset.mem_image, HXFUSS.gamma_one χ]
  constructor
  · rintro ⟨⟨⟨f, w⟩, hp, rfl⟩, hX⟩
    obtain ⟨hf, hpos⟩ := Finset.mem_filter.1 (Finset.mem_product.1 hp).1
    obtain ⟨f', hf', rfl⟩ := Finset.mem_image.1 hf
    refine ⟨f', hf', fun b hb => hpos (b, 1) (Finset.mem_image_of_mem _ hb), w, ?_, fun b hb => ?_⟩
    · rw [Finset.image_image]; rfl
    · exact hX ⟨b, 1, ρ cs w (xv χ b)⟩ (Finset.mem_image.2 ⟨(b, 1), Finset.mem_image_of_mem _ hb, rfl⟩)
  · rintro ⟨f, hf, hpos, w, rfl, hX⟩
    refine ⟨⟨(f.image fun a => (a, 1), w), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hf, fun a ha => ?_⟩, Finset.mem_univ _⟩, ?_⟩, fun v hv => ?_⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      exact hpos b hb
    · rw [Finset.image_image]; rfl
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hv
      exact hX b hb

/-- The elements that carry the standard points of the roots of `s` to the points of `s`. -/
def trans (s : Finset (FussVtx B)) : Set W := {u | ∀ v ∈ s, ρ cs u (xv χ v.root) = v.pt}

theorem face_elt (hirr : IsIrreducible M) {f : Finset (B →₀ ℝ)} (hf : f ∈ gammaC χ) :
    ∃ π ∈ PRINTBR.NC cs χ, PRINTBR.fixSp cs π = Submodule.span ℝ (xv χ '' (f : Set (B →₀ ℝ))) := by
  classical
  refine ⟨(F48.jvProd χ f)⁻¹ * PRINTBR.coxC χ, ?_, P1A.unitProof_P1A.2.1 B W M cs hirr χ f hf⟩
  have h1 := P1A.unitProof_P1A.1 B W M cs hirr χ
  rw [← h1] at hf
  obtain ⟨h2, -⟩ := (Finset.mem_filter.1 hf).2
  have h3 : PRINTBR.reflLen cs (F48.jvProd χ f) + PRINTBR.reflLen cs ((F48.jvProd χ f)⁻¹ * PRINTBR.coxC χ) = PRINTBR.reflLen cs (PRINTBR.coxC χ) := h2
  change PRINTBR.reflLen cs ((F48.jvProd χ f)⁻¹ * PRINTBR.coxC χ) +
    PRINTBR.reflLen cs (((F48.jvProd χ f)⁻¹ * PRINTBR.coxC χ)⁻¹ * PRINTBR.coxC χ) = PRINTBR.reflLen cs (PRINTBR.coxC χ)
  have h4 := HXPRINTBR.reflLen_conj cs (PRINTBR.coxC χ)⁻¹ (F48.jvProd χ f)
  have e : ((F48.jvProd χ f)⁻¹ * PRINTBR.coxC χ)⁻¹ * PRINTBR.coxC χ = (PRINTBR.coxC χ)⁻¹ * F48.jvProd χ f * (PRINTBR.coxC χ)⁻¹⁻¹ := by group
  rw [e, h4]
  omega

theorem trans_face (f : Finset (B →₀ ℝ)) (w : W) (u : W) : u ∈ trans cs χ (f.image (vx cs χ w)) ↔ ∀ b ∈ f, ρ cs u (xv χ b) = ρ cs w (xv χ b) := by
  classical
  constructor
  · exact fun h b hb => h (vx cs χ w b) (Finset.mem_image_of_mem _ hb)
  · intro h v hv
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hv
    exact h b hb

theorem trans_mem (hirr : IsIrreducible M) (X : Submodule ℝ (B →₀ ℝ)) {s : Finset (FussVtx B)} (hs : s ∈ QGFlats.placedInPos cs χ 1 X)
    (hne : s.Nonempty) : trans cs χ s ∈ PFof cs (PRINTBR.coxC χ) X ∧ trans cs χ s ≠ Set.univ := by
  classical
  obtain ⟨f, hf, hpos, w, rfl, hX⟩ := (mem_K cs χ X s).1 hs
  obtain ⟨π, hπ, hfix⟩ := face_elt cs χ hirr hf
  refine ⟨⟨w, π, hπ, ?_, ?_⟩, fun h => ?_⟩
  · ext u
    rw [trans_face]
    constructor
    · intro h
      refine ⟨w⁻¹ * u, ?_, by group⟩
      change PRINTBR.fixSp cs π ≤ PRINTBR.fixSp cs (w⁻¹ * u)
      rw [hfix, Submodule.span_le]
      rintro _ ⟨b, hb, rfl⟩
      change xv χ b ∈ PRINTBR.fixSp cs (w⁻¹ * u)
      rw [mf, rho_mul, h b hb, rho_inv]
    · rintro ⟨y, hy, rfl⟩ b hb
      have h1 : xv χ b ∈ PRINTBR.fixSp cs π := by rw [hfix]; exact Submodule.subset_span ⟨b, hb, rfl⟩
      rw [rho_mul, (mf cs y _).1 (hy h1)]
  · intro v hv
    rw [hfix] at hv
    have hle : Submodule.span ℝ (xv χ '' (f : Set (B →₀ ℝ))) ≤ X.comap (ρ cs w) := by
      rw [Submodule.span_le]
      rintro _ ⟨b, hb, rfl⟩
      exact hX b hb
    exact hle hv
  · obtain ⟨v, hv⟩ := hne
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hv
    have hall : ∀ u : W, ρ cs u (xv χ b) = ρ cs w (xv χ b) := fun u => (trans_face cs χ f w u).1 (h ▸ Set.mem_univ u) b hb
    have h1 : ρ cs (PRINTBR.coxC χ) (xv χ b) = xv χ b := by rw [hall, ← hall 1, rho_one]
    have h2 := x_sub cs χ b
    rw [h1, sub_self] at h2
    have h3 := form_root cs (hpos b hb).1
    rw [← h2] at h3
    simp at h3

theorem coset_sub (hirr : IsIrreducible M) (X : Submodule ℝ (B →₀ ℝ)) {m π : W} (hX : ∀ v ∈ PRINTBR.fixSp cs π, ρ cs m v ∈ X) (s : Finset (FussVtx B)) :
    (s ∈ QGFlats.placedInPos cs χ 1 X ∧ (s.Nonempty → PRINTBR.coset m (PRINTBR.ncPar cs π) ⊆ trans cs χ s)) ↔
      s ∈ (Kf cs χ π).image fun f => f.image (vx cs χ m) := by
  classical
  rw [Finset.mem_image, mem_K]
  constructor
  · rintro ⟨⟨f, hf, hpos, w, rfl, hw⟩, h⟩
    rcases f.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, (mem_Kf cs χ).2 ⟨hf, by simp⟩, by simp⟩
    have h' := h (hne.image _)
    have h1 : ∀ b ∈ f, ρ cs m (xv χ b) = ρ cs w (xv χ b) :=
      (trans_face cs χ f w m).1 (h' ⟨1, fun v _ => (mf cs 1 v).2 (rho_one cs v), (mul_one m).symm⟩)
    refine ⟨f, (mem_Kf cs χ).2 ⟨hf, fun b hb => ⟨hpos b hb, ?_⟩⟩, Finset.image_congr fun b hb => ?_⟩
    · have h2 := (trans_face cs χ f w (m * π)).1 (h' ⟨π, fun v hv => hv, rfl⟩) b hb
      rw [← h1 b hb, rho_mul] at h2
      have h3 := congrArg (ρ cs m⁻¹) h2
      rw [rho_inv, rho_inv] at h3
      exact (mf cs π _).2 h3
    · unfold vx; rw [h1 b hb]
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨h1, h2⟩ := (mem_Kf cs χ).1 hf
    refine ⟨⟨f, h1, fun b hb => (h2 b hb).1, m, rfl, fun b hb => hX _ (h2 b hb).2⟩, fun _ => ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [trans_face]
    intro b hb
    rw [rho_mul, (mf cs y _).1 (hy (h2 b hb).2)]

theorem K_cx (X : Submodule ℝ (B →₀ ℝ)) : F1.IsComplex (QGFlats.placedInPos cs χ 1 X) := by
  classical
  refine ⟨(mem_K cs χ X _).2 ⟨∅, (gammaC_isComplex cs χ).1, by simp, 1, by simp, by simp⟩, fun s hs t hts => ?_⟩
  obtain ⟨f, hf, hpos, w, rfl, hw⟩ := (mem_K cs χ X s).1 hs
  obtain ⟨g, hg, rfl⟩ := Finset.subset_image_iff.1 hts
  exact (mem_K cs χ X _).2 ⟨g, (gammaC_isComplex cs χ).2 f hf g (by exact_mod_cast hg), fun b hb => hpos b (hg hb), w, rfl, fun b hb => hw b (hg hb)⟩

theorem core (hirr : IsIrreducible M) (X : Submodule ℝ (B →₀ ℝ)) [Fintype (Proper cs (PRINTBR.coxC χ) X)] [Nonempty (Proper cs (PRINTBR.coxC χ) X)] :
    Nonempty (S9Top.R (QGFlats.placedInPos cs χ 1 X) ≃ₕ S9Top.R (S9Top.chains (Proper cs (PRINTBR.coxC χ) X))) := by
  classical
  let g : Finset (FussVtx B) → Proper cs (PRINTBR.coxC χ) X := fun s =>
    if h : s ∈ QGFlats.placedInPos cs χ 1 X ∧ s.Nonempty then OrderDual.toDual ⟨trans cs χ s, trans_mem cs χ hirr X h.1 h.2⟩ else Classical.arbitrary _
  have hg : ∀ s (h1 : s ∈ QGFlats.placedInPos cs χ 1 X) (h2 : s.Nonempty), (OrderDual.ofDual (g s)).1 = trans cs χ s := by
    intro s h1 h2
    have e : g s = OrderDual.toDual ⟨trans cs χ s, trans_mem cs χ hirr X h1 h2⟩ := dif_pos ⟨h1, h2⟩
    rw [e]; rfl
  refine S9Top.fibre (K_cx cs χ X) (g := g) ?_ ?_
  · intro σ τ hστ hτ hne
    have hσ := (K_cx cs χ X).2 τ hτ σ hστ
    change (OrderDual.ofDual (g τ)).1 ⊆ (OrderDual.ofDual (g σ)).1
    rw [hg σ hσ hne, hg τ hτ (hne.mono hστ)]
    exact fun u hu v hv => hu v (hστ hv)
  · intro q
    obtain ⟨⟨m, π, hπ, hs, hX⟩, hu⟩ := (OrderDual.ofDual q).2
    have hne : π ≠ PRINTBR.coxC χ := by
      rintro rfl
      apply hu
      rw [hs]
      refine Set.eq_univ_of_forall fun x => ⟨m⁻¹ * x, ?_, by group⟩
      change PRINTBR.fixSp cs (PRINTBR.coxC χ) ≤ _
      rw [HXPRINTBR.fix_c_bot]
      exact bot_le
    have e : S9Top.below (QGFlats.placedInPos cs χ 1 X) g q = (Kf cs χ π).image fun f => f.image (vx cs χ m) := by
      ext s
      rw [← coset_sub cs χ hirr X hX s, S9Top.mem_below]
      refine and_congr_right fun h1 => forall_congr' fun h2 => ?_
      change (OrderDual.ofDual q).1 ⊆ (OrderDual.ofDual (g s)).1 ↔ _
      rw [hg s h1 h2, hs]
    rw [e]
    have := fib_contr cs χ hirr hπ hne
    exact (S9Top.relabel (vx_inj cs χ m) _).contractibleSpace

end Core

theorem chains_cx (Q : Type) [PartialOrder Q] [Fintype Q] : F1.IsComplex (S9Top.chains Q) := by
  classical
  unfold S9Top.chains
  refine ⟨Finset.mem_filter.2 ⟨by simp, by simp⟩, fun s hs t hts => Finset.mem_filter.2 ⟨by simp, ?_⟩⟩
  exact (Finset.mem_filter.1 hs).2.mono (by exact_mod_cast hts)

theorem chains_iso {Q Q' : Type} [PartialOrder Q] [Fintype Q] [PartialOrder Q'] [Fintype Q'] (e : Q ≃o Q') :
    Nonempty (S9Top.R (S9Top.chains Q') ≃ₜ S9Top.R (S9Top.chains Q)) := by
  classical
  have h : S9Top.chains Q' = (S9Top.chains Q).image fun s => s.image e := by
    ext s
    unfold S9Top.chains
    rw [Finset.mem_image]
    constructor
    · intro hs
      refine ⟨s.image e.symm, Finset.mem_filter.2 ⟨by simp, ?_⟩, ?_⟩
      · rw [Finset.coe_image]
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
        have := (Finset.mem_filter.1 hs).2 ha hb fun h => hab (by rw [h])
        simpa using this
      · rw [Finset.image_image]; ext x; simp
    · rintro ⟨t, ht, rfl⟩
      refine Finset.mem_filter.2 ⟨by simp, ?_⟩
      rw [Finset.coe_image]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      have := (Finset.mem_filter.1 ht).2 ha hb fun h => hab (by rw [h])
      simpa using this
  rw [h]
  exact ⟨S9Top.relabel e.injective _⟩

theorem shift_mem (cs : CoxeterSystem M W) (c u : W) (X : Submodule ℝ (B →₀ ℝ)) {s : Set W} (h : s ∈ PFof cs c X) :
    {x | x * u ∈ s} ∈ PFof cs (u * c * u⁻¹) X := by
  obtain ⟨w, π, h1, rfl, h2⟩ := h
  have hf : ∀ (y : W) v, v ∈ PRINTBR.fixSp cs (u * y * u⁻¹) ↔ ρ cs u⁻¹ v ∈ PRINTBR.fixSp cs y := by
    intro y v
    rw [mf, mf, rho_mul, rho_mul]
    constructor
    · intro h
      have := congrArg (ρ cs u⁻¹) h
      rwa [rho_inv] at this
    · intro h; rw [h, rho_inv']
  refine ⟨w * u⁻¹, u * π * u⁻¹, ?_, ?_, fun v hv => ?_⟩
  · change PRINTBR.reflLen cs (u * π * u⁻¹) + PRINTBR.reflLen cs ((u * π * u⁻¹)⁻¹ * (u * c * u⁻¹)) = PRINTBR.reflLen cs (u * c * u⁻¹)
    have e : (u * π * u⁻¹)⁻¹ * (u * c * u⁻¹) = u * (π⁻¹ * c) * u⁻¹ := by group
    rw [e, HXPRINTBR.reflLen_conj, HXPRINTBR.reflLen_conj, HXPRINTBR.reflLen_conj]
    exact h1
  · ext x
    constructor
    · rintro ⟨y, hy, hx⟩
      refine ⟨u * y * u⁻¹, fun v hv => (hf y v).2 (hy ((hf π v).1 hv)), ?_⟩
      rw [eq_mul_inv_of_mul_eq hx]; group
    · rintro ⟨y, hy, rfl⟩
      refine ⟨u⁻¹ * y * u, fun v hv => ?_, by group⟩
      have h3 : ρ cs u v ∈ PRINTBR.fixSp cs (u * π * u⁻¹) := (hf π _).2 (by rwa [rho_inv])
      have h4 := (mf cs y _).1 (hy h3)
      rw [mf, rho_mul, rho_mul, h4, rho_inv]
  · rw [rho_mul]
    exact h2 _ ((hf π v).1 hv)

theorem shift_iso (cs : CoxeterSystem M W) (c u : W) (X : Submodule ℝ (B →₀ ℝ)) : Nonempty (Proper cs c X ≃o Proper cs (u * c * u⁻¹) X) := by
  have hne : ∀ (u : W) (s : Set W), s ≠ Set.univ → {x | x * u ∈ s} ≠ Set.univ := by
    intro u s hs h
    apply hs
    refine Set.eq_univ_of_forall fun x => ?_
    have : x * u⁻¹ ∈ {x | x * u ∈ s} := h ▸ Set.mem_univ _
    simpa using this
  have hback : ∀ s ∈ PFof cs (u * c * u⁻¹) X, {x | x * u⁻¹ ∈ s} ∈ PFof cs c X := by
    intro s hs
    have := shift_mem cs _ u⁻¹ X hs
    have e : u⁻¹ * (u * c * u⁻¹) * u⁻¹⁻¹ = c := by group
    rwa [e] at this
  let e : {s : Set W // s ∈ PFof cs c X ∧ s ≠ Set.univ} ≃o {s : Set W // s ∈ PFof cs (u * c * u⁻¹) X ∧ s ≠ Set.univ} :=
    { toFun := fun s => ⟨{x | x * u ∈ s.1}, shift_mem cs c u X s.2.1, hne u _ s.2.2⟩
      invFun := fun s => ⟨{x | x * u⁻¹ ∈ s.1}, hback _ s.2.1, hne u⁻¹ _ s.2.2⟩
      left_inv := fun s => Subtype.ext (by ext x; simp)
      right_inv := fun s => Subtype.ext (by ext x; simp)
      map_rel_iff' := by
        intro a b
        constructor
        · intro h x hx
          have : x * u⁻¹ ∈ {x | x * u ∈ b.1} := h (show x * u⁻¹ * u ∈ a.1 by simpa using hx)
          simpa using this
        · exact fun h x hx => h hx }
  exact ⟨e.dual⟩

theorem unitProof_S94C : UNIT_S94C := by
  classical
  intro B W _ _ M _ _ cs hirr χ c hc A hA
  have hDW := QGFlats.unitProof_DELW B W M cs hirr χ 1 le_rfl A hA ∅
  generalize QGFlats.flatOf M A = X at hDW ⊢
  intro inst
  obtain ⟨u, hu⟩ := isConj_iff.1 hc
  subst hu
  let _ : Fintype (Proper cs (PRINTBR.coxC χ) X) := Fintype.ofFinite _
  obtain ⟨e⟩ := shift_iso cs (PRINTBR.coxC χ) u X
  obtain ⟨h1⟩ := chains_iso e
  have h2 := S9Top.realHomeo (chains_cx (Proper cs (u * PRINTBR.coxC χ * u⁻¹) X))
  obtain ⟨⟨t, C, hS⟩, -, hdim⟩ := hDW.2 (by simp)
  have hdel : QGFlats.del (QGFlats.placedInPos cs χ 1 X) ∅ = QGFlats.placedInPos cs χ 1 X := by
    unfold QGFlats.del; exact Finset.filter_true_of_mem fun s _ => by simp
  rw [hdel] at hS hdim
  by_cases h0 : Module.finrank ℝ X = 0
  · -- `dim X = 0`: both sides are empty
    have hXb : X = ⊥ := Submodule.finrank_eq_zero.1 h0
    have hempty : IsEmpty (Proper cs (u * PRINTBR.coxC χ * u⁻¹) X) := by
      refine ⟨fun q => ?_⟩
      obtain ⟨⟨m, π, hπ, hs, hm⟩, hne⟩ := (OrderDual.ofDual q).2
      apply hne
      rw [hs]
      refine Set.eq_univ_of_forall fun x => ⟨m⁻¹ * x, fun v hv => ?_, by group⟩
      have h3 := hm v hv
      rw [hXb, Submodule.mem_bot] at h3
      have h4 : v = 0 := by rw [← rho_inv cs m v, h3, map_zero]
      rw [h4]; exact Submodule.zero_mem _
    have hch : S9Top.chains (Proper cs (u * PRINTBR.coxC χ * u⁻¹) X) = {∅} := by
      ext s
      have hs : s = ∅ := Finset.eq_empty_of_isEmpty s
      subst hs
      simp only [Finset.mem_singleton, iff_true]
      exact (chains_cx _).1
    refine ⟨0, ?_⟩
    rw [hch, h0]
    have := HXP7C55SAux.realization_empty (V := Proper cs (u * PRINTBR.coxC χ * u⁻¹) X)
    have : IsEmpty (P7C55S.SphereWedge (((0 : ℕ) : ℤ) - 1) 0) := by
      unfold P7C55S.SphereWedge P7C55S.sphereWedgeTop
      rw [if_pos (by norm_num)]
      exact inferInstanceAs (IsEmpty Empty)
    exact HXP7C55SAux.empty_homotopyEquiv _ _
  · have hd : 0 ≤ F1.dim (QGFlats.placedInPos cs χ 1 X) := by omega
    have hne : Nonempty (Proper cs (PRINTBR.coxC χ) X) := by
      have hmem : C 0 ∈ QGFlats.placedInPos cs χ 1 X := (hS.2.1 _).2 ⟨0, hS.1, subset_rfl⟩
      have hcard := hS.2.2.1 0 hS.1
      have hpos : (C 0).Nonempty := by rw [← Finset.card_pos]; omega
      exact ⟨OrderDual.toDual ⟨_, trans_mem cs χ hirr X hmem hpos⟩⟩
    obtain ⟨h3⟩ := core cs χ hirr X
    obtain ⟨h4⟩ := HXP7C55SAux.wedge_from_shelling _ t C hS hd
    have h5 := S9Top.realHomeo (K_cx cs χ X)
    have hdd : F1.dim (QGFlats.placedInPos cs χ 1 X) = (Module.finrank ℝ X : ℤ) - 1 := by omega
    rw [← hdd]
    exact ⟨_, ⟨h2.toHomotopyEquiv.trans (h1.toHomotopyEquiv.trans (h3.symm.trans (h5.symm.toHomotopyEquiv.trans h4)))⟩⟩

end S9NC

namespace S9NC

open F16 S94

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The moves on words: exchange of two commuting first letters, and rotation. -/
inductive Mv (cs : CoxeterSystem M W) : List B → List B → Prop
  | refl (l) : Mv cs l l
  | symm {l l'} : Mv cs l l' → Mv cs l' l
  | trans {l l' l''} : Mv cs l l' → Mv cs l' l'' → Mv cs l l''
  | swap (a b l) : Commute (cs.simple a) (cs.simple b) → Mv cs (a :: b :: l) (b :: a :: l)
  | rot (x l) : Mv cs (x :: l) (l ++ [x])

theorem Mv.conj {cs : CoxeterSystem M W} {l l' : List B} (h : Mv cs l l') : IsConj (l.map cs.simple).prod (l'.map cs.simple).prod := by
  induction h with
  | refl l => exact IsConj.refl _
  | symm _ ih => exact ih.symm
  | trans _ _ h1 h2 => exact h1.trans h2
  | swap a b l h =>
    have e : ((a :: b :: l).map cs.simple).prod = ((b :: a :: l).map cs.simple).prod := by
      simp only [List.map_cons, List.prod_cons, ← mul_assoc]
      rw [h.eq]
    rw [e]
  | rot x l =>
    refine isConj_iff.2 ⟨(cs.simple x)⁻¹, ?_⟩
    simp only [List.map_cons, List.prod_cons, List.map_append, List.prod_append, List.map_nil, List.prod_nil, mul_one]
    group

theorem Mv.perm {cs : CoxeterSystem M W} {l l' : List B} (h : Mv cs l l') : l.Perm l' := by
  induction h with
  | refl l => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ h1 h2 => exact h1.trans h2
  | swap a b l _ => exact .swap _ _ _
  | rot x l => exact (List.perm_append_singleton x l).symm

theorem Mv.rots (cs : CoxeterSystem M W) (a b : List B) : Mv cs (a ++ b) (b ++ a) := by
  induction a generalizing b with
  | nil => simpa using Mv.refl b
  | cons x a ih =>
    have h := (Mv.rot (cs := cs) x (a ++ b)).trans (by rw [List.append_assoc]; exact ih (b ++ [x]))
    simpa using h

theorem Mv.pass (cs : CoxeterSystem M W) (i : B) (w : List B) (h : ∀ x ∈ w, Commute (cs.simple i) (cs.simple x)) :
    ∀ v, Mv cs (i :: w ++ v) (w ++ i :: v) := by
  induction w with
  | nil => exact fun v => Mv.refl _
  | cons a w ih =>
    intro v
    have h1 : Mv cs (i :: (a :: w) ++ v) (a :: i :: (w ++ v)) := Mv.swap i a _ (h a List.mem_cons_self)
    have h2 : Mv cs (a :: i :: (w ++ v)) (i :: w ++ (v ++ [a])) := by simpa using Mv.rot (cs := cs) a (i :: (w ++ v))
    have h3 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (v ++ [a])
    have h4 : Mv cs (w ++ i :: (v ++ [a])) (a :: w ++ i :: v) := by
      have := (Mv.rot (cs := cs) a (w ++ i :: v)).symm
      simpa using this
    exact h1.trans (h2.trans (h3.trans h4))

/-- A letter with at most one non-commuting partner in the word can be put in front of both sides of a move. -/
theorem Mv.lift (cs : CoxeterSystem M W) (i : B) {l l' : List B} (h : Mv cs l l') : l.Nodup →
    (∀ x ∈ l, ∀ y ∈ l, x ≠ y → Commute (cs.simple i) (cs.simple x) ∨ Commute (cs.simple i) (cs.simple y)) → Mv cs (i :: l) (i :: l') := by
  induction h with
  | refl l => exact fun _ _ => .refl _
  | symm h ih =>
    intro h1 h2
    exact (ih (h.perm.nodup_iff.2 h1) fun x hx y hy => h2 x (h.perm.mem_iff.1 hx) y (h.perm.mem_iff.1 hy)).symm
  | trans h h' ih ih' =>
    intro h1 h2
    exact (ih h1 h2).trans (ih' (h.perm.nodup_iff.1 h1) fun x hx y hy => h2 x (h.perm.mem_iff.2 hx) y (h.perm.mem_iff.2 hy))
  | swap a b l h =>
    intro _ _
    have h1 := Mv.rot (cs := cs) i (a :: b :: l)
    have h2 : Mv cs (a :: b :: l ++ [i]) (b :: a :: l ++ [i]) := Mv.swap a b (l ++ [i]) h
    exact h1.trans (h2.trans (Mv.rot (cs := cs) i (b :: a :: l)).symm)
  | rot x l =>
    intro h1 h2
    by_cases hx : Commute (cs.simple i) (cs.simple x)
    · have a1 := Mv.swap (cs := cs) i x l hx
      have a2 : Mv cs (x :: i :: l) (i :: (l ++ [x])) := Mv.rot (cs := cs) x (i :: l)
      exact a1.trans a2
    · have hl : ∀ y ∈ l, Commute (cs.simple i) (cs.simple y) := fun y hy =>
        (h2 x List.mem_cons_self y (List.mem_cons_of_mem _ hy) fun e => (List.nodup_cons.1 h1).1 (e ▸ hy)).resolve_left hx
      have a1 : Mv cs (i :: x :: l) (x :: l ++ [i]) := Mv.rot (cs := cs) i (x :: l)
      have a2 : Mv cs (x :: l ++ [i]) (l ++ i :: [x]) := by simpa using Mv.rot (cs := cs) x (l ++ [i])
      have a3 : Mv cs (l ++ i :: [x]) (i :: l ++ [x]) := (Mv.pass cs i l hl [x]).symm
      exact a1.trans (a2.trans a3)

theorem comm_of_not_adj (cs : CoxeterSystem M W) {i j : B} (h : ¬ (F8.coxeterGraph M).Adj i j) : Commute (cs.simple i) (cs.simple j) := by
  by_cases hij : i = j
  · rw [hij]
  · have h2 : M i j = 2 ∨ M i j = 1 := by
      by_contra h'
      apply h
      push Not at h'
      simp only [F8.coxeterGraph] at *
      simp_all
    rcases h2 with h2 | h2
    · have h3 := cs.simple_mul_simple_pow i j
      rw [h2, pow_two] at h3
      have h4 : (cs.simple i * cs.simple j)⁻¹ = cs.simple i * cs.simple j := inv_eq_of_mul_eq_one_left h3
      rw [mul_inv_rev, cs.inv_simple, cs.inv_simple] at h4
      exact h4.symm
    · exact absurd h2 (M.off_diagonal i j hij)

/-- Every nonempty set of nodes has a node with at most one non-commuting partner in the set. -/
theorem leaf [Finite W] (cs : CoxeterSystem M W) {J : Finset B} (hJ : J.Nonempty) :
    ∃ i ∈ J, ∀ x ∈ J, ∀ y ∈ J, x ≠ y → Commute (cs.simple i) (cs.simple x) ∨ Commute (cs.simple i) (cs.simple y) := by
  classical
  by_contra hcon
  push Not at hcon
  have h := F8.PD.geometricForm_sum_nonpos (M := M) J fun k hk => by
    obtain ⟨x, hx, y, hy, hxy, h1, h2⟩ := hcon k hk
    exact ⟨x, y, hxy, hx, hy, not_not.1 fun h => h1 (comm_of_not_adj cs h), not_not.1 fun h => h2 (comm_of_not_adj cs h)⟩
  have hne : (∑ k ∈ J, F8.simpleRoot k : B →₀ ℝ) ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := hJ
    have h1 := DFunLike.congr_fun h0 k
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single k] at h1
    · simp [F8.simpleRoot] at h1
    · intro j _ hj; simp [F8.simpleRoot, Finsupp.single_eq_of_ne hj.symm]
    · exact fun h => absurd hk h
  exact absurd h (not_le.2 (F8.geometricForm_pos cs _ hne))

/-- Two words with the same set of letters, each once, are linked by the moves. -/
theorem all_mv [Finite W] (cs : CoxeterSystem M W) (n : ℕ) : ∀ l l' : List B, l.length = n → l.Nodup → l.Perm l' → Mv cs l l' := by
  classical
  induction n with
  | zero =>
    intro l l' h _ hp
    rw [List.length_eq_zero_iff] at h
    subst h
    rw [List.nil_perm.1 hp]
    exact .refl _
  | succ n ih =>
    intro l l' h hn hp
    have hne : l.toFinset.Nonempty := by
      cases l with
      | nil => simp at h
      | cons a l => exact ⟨a, by simp⟩
    obtain ⟨i, hi, hleaf⟩ := leaf cs hne
    simp only [List.mem_toFinset] at hi hleaf
    obtain ⟨a, b, rfl⟩ := List.append_of_mem hi
    obtain ⟨a', b', rfl⟩ := List.append_of_mem (hp.mem_iff.1 hi)
    have h1 : Mv cs (a ++ i :: b) (i :: (b ++ a)) := Mv.rots cs a (i :: b)
    have h2 : Mv cs (a' ++ i :: b') (i :: (b' ++ a')) := Mv.rots cs a' (i :: b')
    have hp2 : (b ++ a).Perm (b' ++ a') := List.Perm.cons_inv (h1.perm.symm.trans (hp.trans h2.perm))
    have hn2 := h1.perm.nodup_iff.1 hn
    have h3 := ih (b ++ a) (b' ++ a') (by have := h1.perm.length_eq; simp only [List.length_cons] at this; omega) (List.nodup_cons.1 hn2).2 hp2
    refine h1.trans ((h3.lift cs i (List.nodup_cons.1 hn2).2 fun x hx y hy => ?_).trans h2.symm)
    exact hleaf x (h1.perm.mem_iff.2 (List.mem_cons_of_mem _ hx)) y (h1.perm.mem_iff.2 (List.mem_cons_of_mem _ hy))

theorem colouring [Finite W] (cs : CoxeterSystem M W) (n : ℕ) : ∀ J : Finset B, J.card = n →
    ∃ col : B → Bool, ∀ i ∈ J, ∀ j ∈ J, col i = col j → Commute (cs.simple i) (cs.simple j) := by
  classical
  induction n with
  | zero =>
    intro J h
    rw [Finset.card_eq_zero] at h
    subst h
    exact ⟨fun _ => true, by simp⟩
  | succ n ih =>
    intro J h
    obtain ⟨i, hi, hleaf⟩ := leaf cs (Finset.card_pos.1 (by omega : 0 < J.card))
    obtain ⟨col, hcol⟩ := ih (J.erase i) (by rw [Finset.card_erase_of_mem hi]; omega)
    have hex : ∃ e : Bool, ∀ j ∈ J, j ≠ i → col j = e → Commute (cs.simple i) (cs.simple j) := by
      by_cases hall : ∀ j ∈ J, Commute (cs.simple i) (cs.simple j)
      · exact ⟨true, fun j hj _ _ => hall j hj⟩
      · push Not at hall
        obtain ⟨x, hx, hnx⟩ := hall
        refine ⟨!col x, fun j hj _ hc => ?_⟩
        have hne : x ≠ j := fun e => by rw [e] at hc; cases hcj : col j <;> simp [hcj] at hc
        exact (hleaf x hx j hj hne).resolve_left hnx
    obtain ⟨e, he⟩ := hex
    refine ⟨fun j => if j = i then e else col j, fun a ha b hb hab => ?_⟩
    by_cases h1 : a = i <;> by_cases h2 : b = i
    · rw [h1, h2]
    · simp only [h1, h2, if_true, if_false] at hab
      rw [h1]; exact he b hb h2 hab.symm
    · simp only [h1, h2, if_true, if_false] at hab
      rw [h2]; exact (he a ha h1 hab).symm
    · simp only [h1, h2, if_false] at hab
      exact hcol a (Finset.mem_erase.2 ⟨h1, ha⟩) b (Finset.mem_erase.2 ⟨h2, hb⟩) hab

theorem coxC_elt [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : IsCoxElt cs (PRINTBR.coxC χ) := by
  classical
  have h : ∀ b, χ.prod b = ((Finset.univ.filter fun i => χ.colour i = b).toList.map cs.simple).prod := by
    intro b
    unfold Bicolouring.prod
    rw [← Finset.noncommProd_toFinset _ cs.simple (fun i hi j hj _ => χ.comm i j (by
      simp at hi hj; rw [hi, hj])) (Finset.nodup_toList _)]
    exact Finset.noncommProd_congr (by simp) (fun _ _ => rfl) _
  refine ⟨(Finset.univ.filter fun i => χ.colour i = true).toList ++ (Finset.univ.filter fun i => χ.colour i = false).toList, ?_, ?_, ?_⟩
  · refine List.Nodup.append (Finset.nodup_toList _) (Finset.nodup_toList _) fun x hx hy => ?_
    simp at hx hy
    rw [hx] at hy
    exact Bool.noConfusion hy
  · intro i
    cases hc : χ.colour i <;> simp [hc]
  · rw [List.map_append, List.prod_append, ← h, ← h]; rfl

/-- All Coxeter elements of a finite Coxeter group are conjugate, and each is conjugate to a bipartite one. -/
theorem cox_conj [Fintype B] [Finite W] (cs : CoxeterSystem M W) {c : W} (hc : IsCoxElt cs c) :
    ∃ χ : Bicolouring cs, IsConj (PRINTBR.coxC χ) c := by
  classical
  obtain ⟨col, hcol⟩ := colouring cs _ (Finset.univ : Finset B) rfl
  let χ : Bicolouring cs := ⟨col, fun i j h => hcol i (Finset.mem_univ _) j (Finset.mem_univ _) h⟩
  refine ⟨χ, ?_⟩
  obtain ⟨l, h1, h2, h3⟩ := coxC_elt χ
  obtain ⟨l', k1, k2, k3⟩ := hc
  rw [h3, k3]
  exact (all_mv cs _ l l' rfl h1 ((List.perm_ext_iff_of_nodup h1 k1).2 fun a => ⟨fun _ => k2 a, fun _ => h2 a⟩)).conj

end S9NC

namespace S94

open F16
open scoped ContinuousMap

/-- **Proposition 9.4 of the earlier paper on the shellability of reflection-fixed complexes.** -/
def UNIT_S94 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ c : W, IsCoxElt cs c → ∀ A : Set (B →₀ ℝ), A ⊆ roots cs →
      ∀ [Fintype (Proper cs c (QGFlats.flatOf M A))], ∃ N : ℕ,
        Nonempty (P7C55S.Realization (S9Top.chains (Proper cs c (QGFlats.flatOf M A))) ≃ₕ
          P7C55S.SphereWedge ((Module.finrank ℝ (QGFlats.flatOf M A) : ℤ) - 1) N)

end S94

theorem S94.unitProof_S94 : S94.UNIT_S94 := by
  intro B W _ _ M _ _ cs hirr c hc A hA inst
  obtain ⟨χ, h⟩ := S9NC.cox_conj cs hc
  exact S9NC.unitProof_S94C B W M cs hirr χ c h A hA
