/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1blk
public import Library.Steps.P1t51bt
public import Library.Steps.P1l41
public import Library.Steps.Cap14b
public import Library.Steps.D2

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7L24

open F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The point of a label in the capstone frame: `x(a) = c_{J'} λ(a)`, `c_{J'} = χ.prod false`. -/
noncomputable def xPt [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : (B →₀ ℝ) × ℕ) : B →₀ ℝ :=
  CoxeterSystem.geometricRepresentation cs (χ.prod false) (lamL χ a)

/-- `W_X`: the pointwise stabiliser in `W` of the subspace `X`. -/
def ptStabX (cs : CoxeterSystem M W) (X : Submodule ℝ (B →₀ ℝ)) : Set W :=
  {w | ∀ y ∈ X, CoxeterSystem.geometricRepresentation cs w y = y}

end Defs

open Classical in
/-- **Lemma 2.4 (ii), (iii) of the earlier paper on parabolic geometry and homology.**  For a positive cluster `C` and `D⁺(C) ⊆ f ⊆ C`, with `g'(a)` the wall root of `HC` at `Ha`
for the exchanged colouring and `X_f = span x(f)`:
(A) for `a ∈ C \ f` the positive roots orthogonal to `x(b)`, `b ∈ C`, `b ≠ a`, are exactly `g'(a)`, and `x(a)` is not orthogonal to it;
(B) `{g'(a) : a ∈ C \ f}` is a simple system of the roots orthogonal to `X_f`, and (C) the `g'(a)` are pairwise distinct;
(D) the reflections in the `g'(a)`, `a ∈ C \ f`, generate `W_{X_f}`;
(E) `{g'(a) : a ∈ C \ f} = Π'(Hf)`, the simple system of Lemma 2.3 for `(J', J)` at `(HC, Hf)`. -/
def UNIT_P7L24 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ,
      IsLabOrd cs (P1T51B.swapC χ) m ρ' →
      ∀ C f : Finset ((B →₀ ℝ) × ℕ), IsCl χ m C → (∀ a ∈ C, a.1 ∈ positiveRoots cs) →
        P1BLK.Dpos χ m ρ' C ⊆ f → f ⊆ C →
          let g' : (B →₀ ℝ) × ℕ → B →₀ ℝ := fun a =>
            wallR cs (lamL (P1T51B.swapC χ)) (C.image (P1T51B.H χ m)) (P1T51B.H χ m a)
          -- (A) the wall normals opposite the labels of C \ f
          (∀ a ∈ C \ f, (∀ r : B →₀ ℝ, (r ∈ positiveRoots cs ∧ ∀ b ∈ C, b ≠ a →
                F16.CoxeterMatrix.geometricForm M r (xPt χ b) = 0) ↔ r = g' a) ∧
              F16.CoxeterMatrix.geometricForm M (g' a) (xPt χ a) ≠ 0) ∧
          -- (B) they form a simple system of the roots orthogonal to X_f, and (C) are pairwise distinct
          (D2.IsSimpleSys
              {r | (r ∈ positiveRoots cs ∨ -r ∈ positiveRoots cs) ∧
                ∀ y ∈ Submodule.span ℝ (xPt χ '' (f : Set ((B →₀ ℝ) × ℕ))), F16.CoxeterMatrix.geometricForm M r y = 0}
              ((C \ f).image g') ∧
            ((C \ f).image g').card = (C \ f).card) ∧
          -- (D) the reflections in them generate W_{X_f}
          (ptStabX cs (Submodule.span ℝ (xPt χ '' (f : Set ((B →₀ ℝ) × ℕ)))) =
              (Subgroup.closure {w | ∃ a ∈ C \ f, P1BLK.IsReflIn cs (g' a) w} : Set W)) ∧
          -- (E) the simple system of Lemma 2.3 for (J', J) at (HC, Hf)
          ((((C \ f).image g' : Finset (B →₀ ℝ)) : Set (B →₀ ℝ))
              = PiF cs (P1T51B.swapC χ) (f.image (P1T51B.H χ m)))

end P7L24

namespace HXP7L24Aux

private theorem vanishesOnSpan {ι V U : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup U] [Module ℝ U] (L : V →ₗ[ℝ] U) (v : ι → V) (s : Set ι) :
    (∀ y ∈ Submodule.span ℝ (v '' s), L y = 0) ↔ ∀ a ∈ s, L (v a) = 0 := by
  constructor
  · exact fun h a ha => h _ (Submodule.subset_span ⟨a, ha, rfl⟩)
  · intro h y hy
    have hker : Submodule.span ℝ (v '' s) ≤ LinearMap.ker L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, ha, rfl⟩
      exact LinearMap.mem_ker.mpr (h a ha)
    exact LinearMap.mem_ker.mp (hker hy)

end HXP7L24Aux

set_option maxHeartbeats 1500000 in
open F1 F16 FUSS P1OF in
theorem P7L24.unitProof_P7L24 : P7L24.UNIT_P7L24 := by
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ C f hC hpos hD hf
  classical
  let half := P1T51B.H χ m
  let χ' := P1T51B.swapC χ
  let HC := C.image half
  let Hf := f.image half
  let g := wallR cs (lamL χ') HC
  let x := P7L24.xPt χ
  let β := F16.CoxeterMatrix.geometricForm M
  let σ := F16.CoxeterSystem.geometricRepresentation cs
  let X := Submodule.span ℝ (x '' (f : Set ((B →₀ ℝ) × ℕ)))

  have hlabels := HXP1T51BAux.P1MIN3.cl_sub_labels hC
  have hinj : Set.InjOn half (C : Set ((B →₀ ℝ) × ℕ)) :=
    fun _ ha _ hb e => HXP1T51BAux.halfStep_injOn χ hm (hlabels ha) (hlabels hb) e
  have hHC : IsCl χ' m HC := (HXP1T51BAux.halfStep_cluster_iff χ hm hlabels).2 hC
  have hfHC : Hf ⊆ HC := Finset.image_subset_image hf
  have hDHf : Dset χ' m ρ HC ⊆ Hf := by
    have hImage (d : DecidableEq ((B →₀ ℝ) × ℕ)) :
        @Finset.image _ _ d half C = HC := by
      ext b
      simp only [HC, P1FCP.mem_image_any]
    intro b hb
    have hbC : b ∈ HC := by
      unfold Dset at hb
      exact (P1FCP.mem_filter_any.1 hb).1
    obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.1 hbC
    have haD : a ∈ P1BLK.Dpos χ m ρ C := by
      unfold P1BLK.Dpos
      refine P1FCP.mem_filter_any.2 ⟨ha, ?_⟩
      rw [hImage]
      exact hb
    exact Finset.mem_image_of_mem half (hD haD)
  have hdiff : (C \ f).image half = HC \ Hf := by
    ext b
    constructor
    · intro hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨haC, haf⟩ := Finset.mem_sdiff.1 ha
      refine Finset.mem_sdiff.2 ⟨Finset.mem_image_of_mem _ haC, ?_⟩
      intro hb
      obtain ⟨d, hd, he⟩ := P1FCP.mem_image_any.1 hb
      exact haf (hinj (hf hd) haC he ▸ hd)
    · intro hb
      obtain ⟨hbC, hbf⟩ := Finset.mem_sdiff.1 hb
      obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.1 hbC
      exact Finset.mem_image_of_mem half (Finset.mem_sdiff.2
        ⟨ha, fun haf => hbf (Finset.mem_image_of_mem _ haf)⟩)
  have wallImages : (C \ f).image (fun a => g (half a)) = (HC \ Hf).image g := by
    rw [← hdiff, Finset.image_image]
    rfl

  have hsign (a) (ha : a ∈ C) :
      lamL χ' (half a) = x a ∨ lamL χ' (half a) = -x a :=
    HXP1T51BAux.positive_halfStep χ (m := m) (hpos a ha)
  have hpair (a) (ha : a ∈ C) (r : B →₀ ℝ) :
      β r (lamL χ' (half a)) = 0 ↔ β r (x a) = 0 := by
    rcases hsign a ha with h | h
    · rw [h]
    · rw [h, map_neg, neg_eq_zero]
  have horthFace (r : B →₀ ℝ) :
      (∀ y ∈ X, β r y = 0) ↔ ∀ b ∈ Hf, β r (lamL χ' b) = 0 := by
    refine (HXP7L24Aux.vanishesOnSpan (β r) x (f : Set ((B →₀ ℝ) × ℕ))).trans ?_
    constructor
    · intro h b hb
      obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.1 hb
      exact (hpair a (hf ha) r).2 (h a ha)
    · intro h a ha
      exact (hpair a (hf ha) r).1 (h _ (Finset.mem_image_of_mem _ ha))

  have hwall := P1MIN2.l44_proved B W M cs hirr χ' m hm HC hHC
  have hunique := (P1L44S.unitProof_P1L44S B W M cs hirr χ' m hm).2.1 HC hHC
  have hginj : Set.InjOn g (↑(HC \ Hf) : Set ((B →₀ ℝ) × ℕ)) := by
    intro a ha b hb he
    by_contra hne
    have hneq := (hwall a (Finset.mem_sdiff.1 ha).1).2.2
    apply hneq
    change β (g a) (lamL χ' a) = 0
    rw [he]
    exact (hwall b (Finset.mem_sdiff.1 hb).1).2.1 a (Finset.mem_sdiff.1 ha).1 hne
  have hmin := P1F3R.minimal_of_D χ' m ρ hρ HC Hf hHC hDHf
  have hgeom := HXP1T51BAux.P1MIN5.minimal_cluster_data hirr χ' hm hρ hHC hfHC hmin

  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a ha
    have haC := (Finset.mem_sdiff.1 ha).1
    have haHC : half a ∈ HC := Finset.mem_image_of_mem _ haC
    refine ⟨fun r => ?_, fun h => (hwall _ haHC).2.2 ((hpair a haC _).2 h)⟩
    constructor
    · rintro ⟨hr, horth⟩
      apply hunique _ haHC r hr
      intro b hb hne
      obtain ⟨d, hd, rfl⟩ := P1FCP.mem_image_any.1 hb
      exact (hpair d hd r).2 (horth d hd (fun e => hne (congrArg half e)))
    · rintro rfl
      refine ⟨(hwall _ haHC).1, fun b hb hne => (hpair b hb _).1 ?_⟩
      exact (hwall _ haHC).2.1 _ (Finset.mem_image_of_mem _ hb)
        (fun e => hne (hinj hb haC e))
  · change D2.IsSimpleSys _ ((C \ f).image (fun a => g (half a)))
    rw [wallImages]
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hr)
      have hr' := hgeom.2.2.1 a ha
      exact ⟨Or.inl hr'.1, (horthFace _).2 hr'.2⟩
    · -- Pair a putative dependence with the label of each wall in turn.
      rw [Fintype.linearIndependent_iff]
      intro c hc δ
      obtain ⟨a, ha, he⟩ := Finset.mem_image.1 δ.property
      have heval := congrArg (fun y => β y (lamL χ' a)) hc
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, map_zero, LinearMap.zero_apply] at heval
      rw [Finset.sum_eq_single_of_mem δ (Finset.mem_univ δ)] at heval
      · have hne : β (δ : B →₀ ℝ) (lamL χ' a) ≠ 0 := he ▸ (hwall a (Finset.mem_sdiff.1 ha).1).2.2
        exact (mul_eq_zero.1 heval).resolve_right hne
      · intro ε _ hεδ
        obtain ⟨b, hb, hbε⟩ := Finset.mem_image.1 ε.property
        have hba : b ≠ a := by
          intro hab
          apply hεδ
          apply Subtype.ext
          rw [← hbε, hab, he]
        have hzero : β (ε : B →₀ ℝ) (lamL χ' a) = 0 :=
          hbε ▸ (hwall b (Finset.mem_sdiff.1 hb).1).2.1 a (Finset.mem_sdiff.1 ha).1 (Ne.symm hba)
        change c ε * β (ε : B →₀ ℝ) (lamL χ' a) = 0
        rw [hzero, mul_zero]
    · have hgen (r) (hr : r ∈ PhiP cs χ' Hf) :
          ∃ c : (B →₀ ℝ) → ℝ, (∀ δ ∈ (HC \ Hf).image g, 0 ≤ c δ) ∧
            r = ∑ δ ∈ (HC \ Hf).image g, c δ • δ := by
        obtain ⟨c, hc, he⟩ := hgeom.2.2.2 r hr
        let d : (B →₀ ℝ) → ℝ := fun δ =>
          if h : ∃ a ∈ HC \ Hf, g a = δ then c h.choose else 0
        have hd (a) (ha : a ∈ HC \ Hf) : d (g a) = c a := by
          have hex : ∃ b ∈ HC \ Hf, g b = g a := ⟨a, ha, rfl⟩
          have heq : hex.choose = a := hginj hex.choose_spec.1 ha hex.choose_spec.2
          simp only [d, dite_eq_left hex, heq]
        refine ⟨d, ?_, ?_⟩
        · intro δ hδ
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hδ
          rw [hd a ha]
          exact hc a ha
        · rw [Finset.sum_image hginj]
          exact he.trans (Finset.sum_congr rfl fun a ha => by rw [hd a ha]).symm
      rintro r ⟨hroot, horth⟩
      rcases hroot with hp | hn
      · obtain ⟨c, hc, he⟩ := hgen r ⟨hp, (horthFace r).1 horth⟩
        exact ⟨c, hc, Or.inl he⟩
      · have hne : ∀ b ∈ Hf, β (-r) (lamL χ' b) = 0 := by
          intro b hb
          rw [map_neg, LinearMap.neg_apply, (horthFace r).1 horth b hb, neg_zero]
        obtain ⟨c, hc, he⟩ := hgen (-r) ⟨hn, hne⟩
        exact ⟨c, hc, Or.inr (by simpa only [neg_neg] using congrArg Neg.neg he)⟩
  · change ((C \ f).image (fun a => g (half a))).card = (C \ f).card
    rw [wallImages, Finset.card_image_of_injOn hginj, ← hdiff]
    exact Finset.card_image_of_injOn (fun _ ha _ hb => hinj (Finset.mem_sdiff.1 ha).1 (Finset.mem_sdiff.1 hb).1)
  · have hstab : P7L24.ptStabX cs X = (↑(P1C53B.WF cs χ' Hf) : Set W) := by
      ext w
      change (∀ y ∈ X, σ w y = y) ↔ w ∈ P1C53B.WF cs χ' Hf
      have hspan := HXP7L24Aux.vanishesOnSpan (σ w - LinearMap.id) x (f : Set ((B →₀ ℝ) × ℕ))
      simp only [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hspan
      rw [hspan]
      simp only [P1C53B.WF, P1FCP.mem_filter_any, P1FCP.mem_univ_any, true_and]
      have hfix (a) (ha : a ∈ C) :
          σ w (lamL χ' (half a)) = lamL χ' (half a) ↔ σ w (x a) = x a := by
        rcases hsign a ha with h | h
        · rw [h]
        · simp only [h, map_neg, neg_inj]
      constructor
      · intro h b hb
        obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.1 hb
        exact (hfix a (hf ha)).2 (h a ha)
      · intro h a ha
        exact (hfix a (hf ha)).1 (h _ (Finset.mem_image_of_mem _ ha))
    have hgens :
        {w | ∃ b ∈ HC \ Hf, P1BLK.IsReflIn cs (g b) w} =
          {w | ∃ a ∈ C \ f, P1BLK.IsReflIn cs (g (half a)) w} := by
      ext w
      change (∃ b ∈ HC \ Hf, P1BLK.IsReflIn cs (g b) w) ↔
        ∃ a ∈ C \ f, P1BLK.IsReflIn cs (g (half a)) w
      rw [← hdiff]
      constructor
      · rintro ⟨b, hb, hw⟩
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
        exact ⟨a, ha, hw⟩
      · rintro ⟨a, ha, hw⟩
        exact ⟨half a, Finset.mem_image_of_mem _ ha, hw⟩
    change P7L24.ptStabX cs X =
      (Subgroup.closure {w | ∃ a ∈ C \ f, P1BLK.IsReflIn cs (g (half a)) w} : Set W)
    rw [hstab, P1BLK.unitProof_P1BLK.1 B W M cs hirr χ' m hm ρ hρ HC Hf hHC hDHf hfHC,
      P1BLK.stdPar, hgens]
  · change (↑((C \ f).image (fun a => g (half a))) : Set (B →₀ ℝ)) = PiF cs χ' Hf
    rw [wallImages]
    exact (P1MIN5.lem45_proved B W M cs hirr χ' m hm ρ hρ HC Hf hHC hfHC hmin).2
