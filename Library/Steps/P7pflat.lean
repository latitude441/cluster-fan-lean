/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P4thiv
public import Library.StepsTwo.P2wfr
public import Library.Steps.P1blc
public import Library.Steps.Sphrz
public import Library.Steps.P1t51as
public import Library.Steps.P1h12c
public import Batteries.Tactic.OpenPrivate

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7PFLAT

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open Classical in
/-- the faces of `CPF(Q)` all of whose vertex vectors lie in the subspace `Y`. -/
noncomputable def cpfFlat (Q : CoxFactor) (Y : Submodule ℝ (Q.B →₀ ℝ)) : Finset (Finset (CPFVtx Q.B)) :=
  (cpf Q.cs Q.chi).filter (fun S => ∀ v ∈ S, v.pt ∈ Y)

/-- Proposition 3.7 (Flats), the homology sentence, at `m = 1` for the full complex. -/
def UNIT_P7PFLAT : Prop :=
  ∀ (Q : CoxFactor) (Y : Submodule ℝ (Q.B →₀ ℝ)), P2T1.IsFlat Q.cs Y →
    (∀ k : ℤ, k ≠ (Module.finrank ℝ Y : ℤ) - 1 → Subsingleton (homology (cpfFlat Q Y) k)) ∧
    Module.Free ℤ (homology (cpfFlat Q Y) ((Module.finrank ℝ Y : ℤ) - 1)) ∧
    Module.Finite ℤ (homology (cpfFlat Q Y) ((Module.finrank ℝ Y : ℤ) - 1)) ∧
    Module.finrank ℤ (homology (cpfFlat Q Y) ((Module.finrank ℝ Y : ℤ) - 1)) =
      (orderOf (Q.chi.prod true * Q.chi.prod false) + 1) ^ Module.finrank ℝ Y

end P7PFLAT

namespace HXP7PFLATAux

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

section PaperModel

open Finset FUSS P1OF P1BLC

attribute [local instance] FUSS.FussVtx.linearOrder

open private type_of_labels wordTypeCounts facesBySpan HXP1BLC2Aux.finrankPF
  HXP1BLC2Aux.spanPF_flat from Library.Steps.P1blc
open private HXP1BLCAAux.flatsBelow HXP1BLCAAux.memFlatsBelow characteristicSum
  from Library.Steps.P1blc
open private swapLam from Library.Steps.P1t51brs
open private listing_exists from Library.Steps.P1c53b

private theorem paper_face {Q : CoxFactor} {χ : Bicolouring Q.cs}
    {S : Finset (FussVtx Q.B)} :
    S ∈ cpfL Q.cs χ 1 ↔ ∃ f ∈ gammaP χ 1, ∃ u : Q.G, pf χ f u = S := by
  classical
  simp only [cpfL, P1FCP.mem_image_any, Finset.mem_product, P1FCP.mem_univ_any, and_true]
  exact ⟨fun ⟨⟨f, u⟩, hf, he⟩ => ⟨f, hf, u, he⟩,
    fun ⟨f, hf, u, he⟩ => ⟨(f, u), hf, he⟩⟩

private theorem paper_span {Q : CoxFactor} {χ : Bicolouring Q.cs}
    {S : Finset (FussVtx Q.B)} (hS : S ∈ cpfL Q.cs χ 1) :
    P2T1.IsFlat Q.cs (spanPts S) ∧ Module.finrank ℝ (spanPts S) = S.card := by
  classical
  let : Fintype Q.G := Fintype.ofFinite Q.G
  obtain ⟨f, hf, u, rfl⟩ := (paper_face (Q := Q)).1 hS
  obtain ⟨C, hC, hfC⟩ := P1MIN4.lem43b_proved Q.B Q.G Q.M Q.cs Q.irr χ 1 (by decide) f hf
  exact ⟨HXP1BLC2Aux.spanPF_flat Q.cs χ Q.irr (by decide) hC hfC u,
    (HXP1BLC2Aux.finrankPF Q.cs χ Q.irr (by decide) hf u).trans (P1FCP.pf_card χ f u).symm⟩

private theorem paper_count (Q : CoxFactor) (χ : Bicolouring Q.cs)
    {μ : Submodule ℝ (Q.B →₀ ℝ) → Submodule ℝ (Q.B →₀ ℝ) → ℤ}
    (hμ : P2T1.IsMobius Q.cs μ) (X : Submodule ℝ (Q.B →₀ ℝ)) (hX : P2T1.IsFlat Q.cs X) :
    facesBySpan (cpfL Q.cs χ 1) X = (-1) ^ Module.finrank ℝ X *
      P2T1.chiX Q.cs μ X (-(P2L2.hC (P1T51B.swapC χ) : ℤ) - 1) := by
  classical
  let : Fintype Q.G := Fintype.ofFinite Q.G
  have hp := type_of_labels Q.cs χ (cpfL Q.cs χ 1) (gammaP χ 1)
    (fun S => paper_face (Q := Q) (χ := χ) (S := S)) X hX
  rw [(wordTypeCounts Q.cs χ Q.irr (by decide : 1 ≤ 1) X).1] at hp
  have h := (P2T1.unitProof_P2T1 Q.B Q.G Q.M Q.cs (P1T51B.swapC χ) Q.irr μ hμ X hX 1 (by decide)).2.1
  exact mul_right_cancel₀ (HXP1FLMAux.cardWX_ne_zero Q.cs X) (hp.trans (by simpa using h))

private theorem points_in {Q : CoxFactor} (S : Finset (FussVtx Q.B))
    (Y : Submodule ℝ (Q.B →₀ ℝ)) : spanPts S ≤ Y ↔ ∀ a ∈ S, a.pt ∈ Y := by
  classical
  rw [spanPts, Submodule.span_le]
  constructor
  · intro h a ha
    exact h (P1FCP.mem_image_any.mpr ⟨a, ha, rfl⟩)
  · intro h x hx
    obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.mp (Finset.mem_coe.mp hx)
    exact h a ha

open Classical in
private theorem paper_alternating (Q : CoxFactor) (χ : Bicolouring Q.cs)
    (Y : Submodule ℝ (Q.B →₀ ℝ)) (hY : P2T1.IsFlat Q.cs Y) :
    (∑ S ∈ (cpfL Q.cs χ 1).filter (fun S => ∀ a ∈ S, a.pt ∈ Y), (-1 : ℤ) ^ S.card) =
      (-(P2L2.hC (P1T51B.swapC χ) : ℤ) - 1) ^ Module.finrank ℝ Y := by
  classical
  let : Fintype Q.G := Fintype.ofFinite Q.G
  let K := (cpfL Q.cs χ 1).filter (fun S => ∀ a ∈ S, a.pt ∈ Y)
  let T := HXP1BLCAAux.flatsBelow Q.cs Y
  let c : ℤ := -(P2L2.hC (P1T51B.swapC χ) : ℤ) - 1
  obtain ⟨μ, hμ, hsum⟩ := characteristicSum Q.cs
  have carrier (S) (hS : S ∈ K) : spanPts S ∈ T := by
    obtain ⟨hface, hpts⟩ := Finset.mem_filter.mp hS
    exact (HXP1BLCAAux.memFlatsBelow Q.cs _ _).2
      ⟨(paper_span (Q := Q) hface).1, (points_in (Q := Q) S Y).2 hpts⟩
  change (∑ S ∈ K, (-1 : ℤ) ^ S.card) = c ^ Module.finrank ℝ Y
  rw [← hsum Y hY c, ← Finset.sum_fiberwise_of_maps_to carrier
    (fun S : Finset (FussVtx Q.B) => (-1 : ℤ) ^ S.card)]
  apply Finset.sum_congr rfl
  intro X hX
  obtain ⟨hflat, hle⟩ := (HXP1BLCAAux.memFlatsBelow Q.cs X Y).1 hX
  have same : K.filter (fun S => spanPts S = X) =
      (cpfL Q.cs χ 1).filter (fun S => spanPts S = X) := by
    ext S
    simp only [K, Finset.mem_filter]
    constructor
    · exact fun ⟨⟨hS, _⟩, hx⟩ => ⟨hS, hx⟩
    · exact fun ⟨hS, hx⟩ => ⟨⟨hS, (points_in (Q := Q) S Y).1 (hx ▸ hle)⟩, hx⟩
  rw [same]
  calc
    (∑ S ∈ (cpfL Q.cs χ 1).filter (fun S => spanPts S = X), (-1 : ℤ) ^ S.card) =
        ∑ _ ∈ (cpfL Q.cs χ 1).filter (fun S => spanPts S = X),
          (-1 : ℤ) ^ Module.finrank ℝ X := by
      apply Finset.sum_congr rfl
      intro S hS
      obtain ⟨hface, rfl⟩ := Finset.mem_filter.mp hS
      rw [(paper_span (Q := Q) hface).2]
    _ = facesBySpan (cpfL Q.cs χ 1) X * (-1 : ℤ) ^ Module.finrank ℝ X := by
      simp [facesBySpan]
    _ = P2T1.chiX Q.cs μ X c := by
      rw [paper_count Q χ hμ X hflat, ← show c = -(P2L2.hC (P1T51B.swapC χ) : ℤ) - 1 from rfl]
      rw [mul_comm ((-1 : ℤ) ^ Module.finrank ℝ X), mul_assoc, ← mul_pow]
      norm_num

private theorem swap_twice {Q : CoxFactor} (χ : Bicolouring Q.cs) :
    P1T51B.swapC (P1T51B.swapC χ) = χ := by
  cases χ
  simp [P1T51B.swapC]

private noncomputable def paper_vertex (Q : CoxFactor) (w : Q.G) : CPFVtx Q.B ↪ FussVtx Q.B where
  toFun v := ⟨v.root, 1, -(CoxeterSystem.geometricRepresentation Q.cs w v.pt)⟩
  inj' := by
    rintro ⟨a, x⟩ ⟨b, y⟩ h
    have hab : a = b := congrArg FussVtx.root h
    have hxy : x = y := F16.Glue.geometricRepresentation_apply_injective Q.cs w
      (neg_injective (congrArg FussVtx.pt h))
    cases hab
    cases hxy
    rfl

private theorem paper_full_image (Q : CoxFactor) (w : Q.G) :
    cpfL Q.cs (P1T51B.swapC Q.chi) 1 =
      (cpf Q.cs Q.chi).image (Finset.map (paper_vertex Q w)) := by
  classical
  let χ := Q.chi
  let κ := P1T51B.swapC χ
  let σ := CoxeterSystem.geometricRepresentation Q.cs
  let cw := χ.prod false
  have mulcw : cw * cw = 1 := HXP1T51BAux.Half.prod_mul_self χ false
  have hL : gammaP κ 1 = (gammaC χ).image (fun f => f.image fun a => (a, 1)) := by
    rw [P1MKB.gammaP_eq_gammaM_swap]
    change gammaM (P1T51B.swapC (P1T51B.swapC χ)) 1 = _
    rw [swap_twice (Q := Q) χ, HXFUSS.gamma_one]
  have sheet (f : Finset (Q.B →₀ ℝ)) (u : Q.G) :
      pf κ (f.image fun a => (a, 1)) (w * u * cw) =
        (f.image (fun a => (⟨a, σ u (xv χ a)⟩ : CPFVtx Q.B))).map (paper_vertex Q w) := by
    simp only [P1OF.pf, Finset.map_eq_image, Finset.image_image]
    apply Finset.image_congr
    intro a _
    change FussVtx.mk a 1 (σ (w * u * cw) (TWU.lamV κ a)) =
      FussVtx.mk a 1 (-σ w (σ u (xv χ a)))
    rw [swapLam χ, map_neg, HXII2Aux.lam_pt, mul_assoc (w * u), mulcw, mul_one]
    rw [F16.Glue.geometricRepresentation_mul_apply]
  ext S
  rw [paper_face (Q := Q), hL]
  simp only [cpf, P1FCP.mem_image_any, Finset.mem_product, P1FCP.mem_univ_any, and_true]
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, z, hz⟩
    let u := w⁻¹ * z * cw
    have eu : w * u * cw = z := by
      calc
        w * u * cw = (w * w⁻¹) * z * (cw * cw) := by simp [u, mul_assoc]
        _ = z := by simp [mulcw]
    refine ⟨_, ⟨(f, u), hf, rfl⟩, ?_⟩
    rw [← sheet f u, eu]
    exact hz
  · rintro ⟨_, ⟨⟨f, u⟩, hf, rfl⟩, rfl⟩
    exact ⟨_, ⟨f, hf, rfl⟩, w * u * cw, sheet f u⟩

open Classical in
private theorem paper_flat_image (Q : CoxFactor) (w : Q.G) {Y Z : Submodule ℝ (Q.B →₀ ℝ)}
    (hZ : ∀ x, x ∈ Y ↔ CoxeterSystem.geometricRepresentation Q.cs w x ∈ Z) :
    (cpfL Q.cs (P1T51B.swapC Q.chi) 1).filter (fun s => ∀ a ∈ s, a.pt ∈ Z) =
      (P7PFLAT.cpfFlat Q Y).image (Finset.map (paper_vertex Q w)) := by
  classical
  rw [paper_full_image Q w]
  ext s
  simp only [P7PFLAT.cpfFlat, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨f, hf, rfl⟩, h⟩
    refine ⟨f, ⟨hf, ?_⟩, rfl⟩
    intro a ha
    have hp := h _ (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
    change -(CoxeterSystem.geometricRepresentation Q.cs w a.pt) ∈ Z at hp
    exact (hZ a.pt).2 (by simpa using hp)
  · rintro ⟨f, ⟨hf, hp⟩, rfl⟩
    refine ⟨⟨f, hf, rfl⟩, ?_⟩
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
    change -(CoxeterSystem.geometricRepresentation Q.cs w b.pt) ∈ Z
    exact Z.neg_mem ((hZ b.pt).1 (hp b hb))

private theorem paper_euler (Q : CoxFactor) (Y : Submodule ℝ (Q.B →₀ ℝ))
    (hY : P2T1.IsFlat Q.cs Y) :
    LCTRE.rchi (P7PFLAT.cpfFlat Q Y) =
      -(-((orderOf (Q.chi.prod true * Q.chi.prod false) : ℤ) + 1)) ^ Module.finrank ℝ Y := by
  classical
  have ha := paper_alternating Q (P1T51B.swapC Q.chi) Y hY
  rw [swap_twice (Q := Q) Q.chi,
    paper_flat_image Q 1 (Y := Y) (Z := Y) (fun x => by simp [map_one])] at ha
  rw [Finset.sum_image (Finset.map_injective (paper_vertex Q 1)).injOn] at ha
  simp only [Finset.card_map] at ha
  unfold LCTRE.rchi
  rw [Finset.sum_neg_distrib, ha]
  change -(-(orderOf (Q.chi.prod true * Q.chi.prod false) : ℤ) - 1) ^ Module.finrank ℝ Y = _
  congr 2
  ring

private theorem shelling_euler {V : Type} [LinearOrder V] (K : Finset (Finset V))
    (hsh : SHL.Shellable K) : LCTRE.rchi K =
      (((-1 : ℤˣ) ^ dim K : ℤˣ) : ℤ) * Module.finrank ℤ (homology K (dim K)) := by
  classical
  let A := K.biUnion id
  let e : ↥A ↪ V := Function.Embedding.subtype (· ∈ A)
  let K' := (Finset.univ : Finset (Finset ↥A)).filter (fun s => s.map e ∈ K)
  have himage : K'.image (Finset.map e) = K := by
    ext s
    constructor
    · intro hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      exact (Finset.mem_filter.mp ht).2
    · intro hs
      have hsub (a) (ha : a ∈ s) : a ∈ A := Finset.mem_biUnion.mpr ⟨s, hs, ha⟩
      have he : (s.subtype (· ∈ A)).map e = s := Finset.subtype_map_of_mem hsub
      exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm ▸ hs⟩, he⟩
  have hsh' := (HXSHCMAux.shellable_map_iff e K').1 (himage.symm ▸ hsh)
  have hc' := (SHCM.unitProof_SHCM.{0, 0}.2.1 _ _ hsh').1
  have hi := F11.Iso.simpIso_image e K' hc'
  rw [himage] at hi
  have hiso := F16.Glue.simpIso_homIso K' K ((F16.Glue.simpIso_iff_F11 K' K).2 hi)
  obtain ⟨E⟩ := hiso.2 (dim K')
  obtain ⟨N, Fc, hFc⟩ := hsh'
  obtain ⟨hinj, hcard, hcover, htre⟩ := HXLTJAux.tre_hyps K' N Fc hFc
  have hrank := (SPHRZ.unitProof_SPHRZ ↥A K' N Fc hFc).2.2.2
  have hχ := @LCTRE.unitProof_TRE ↥A LinearOrder.toDecidableEq N (fun k : Fin N => Fc k) K' (dim K')
    hFc.1 hinj hcard hcover htre
  have hsum : LCTRE.rchi K = LCTRE.rchi K' := by
    rw [← himage]
    unfold LCTRE.rchi
    rw [Finset.sum_image (Finset.map_injective e).injOn]
    simp only [Finset.card_map]
  rw [hsum, hχ, ← hrank, ← hiso.1, E.finrank_eq]

private theorem rank_from_shelling (Q : CoxFactor) (Y : Submodule ℝ (Q.B →₀ ℝ))
    (hY : P2T1.IsFlat Q.cs Y) (hs : SHL.Shellable (P7PFLAT.cpfFlat Q Y))
    (hd : dim (P7PFLAT.cpfFlat Q Y) = (Module.finrank ℝ Y : ℤ) - 1) :
    Module.finrank ℤ (homology (P7PFLAT.cpfFlat Q Y) (dim (P7PFLAT.cpfFlat Q Y))) =
      (orderOf (Q.chi.prod true * Q.chi.prod false) + 1) ^ Module.finrank ℝ Y := by
  let K := P7PFLAT.cpfFlat Q Y
  let e := Module.finrank ℝ Y
  let t := orderOf (Q.chi.prod true * Q.chi.prod false) + 1
  have hd' : dim K = (e : ℤ) - 1 := hd
  have hsign : -((-1 : ℤ) ^ e) = (((-1 : ℤˣ) ^ dim K : ℤˣ) : ℤ) :=
    HXTREAux.facet_sign (by omega)
  have heuler := (shelling_euler K hs).symm.trans (paper_euler Q Y hY)
  change (((-1 : ℤˣ) ^ dim K : ℤˣ) : ℤ) * Module.finrank ℤ (homology K (dim K)) =
    -(-(t : ℤ)) ^ e at heuler
  rw [← hsign, ← neg_one_mul (t : ℤ), mul_pow, ← neg_mul] at heuler
  exact_mod_cast (mul_left_cancel₀ (neg_ne_zero.mpr (pow_ne_zero _ (by norm_num : (-1 : ℤ) ≠ 0))) heuler)

private theorem standard_coordinates (Q : CoxFactor) (Y : Submodule ℝ (Q.B →₀ ℝ))
    (hY : P2T1.IsFlat Q.cs Y) : ∃ (w : Q.G) (P : Finset Q.B), ∀ z,
      z ∈ Y ↔ ∀ i ∈ P, CoxeterMatrix.geometricForm Q.M (simpleRoot i)
        (CoxeterSystem.geometricRepresentation Q.cs w z) = 0 := by
  classical
  let σ := CoxeterSystem.geometricRepresentation Q.cs
  let β := CoxeterMatrix.geometricForm Q.M
  obtain ⟨y, hy⟩ := HXU06.U06oAux.joint_fixer Q (Y : Set (Q.B →₀ ℝ))
  obtain ⟨v, x, P, hv, hfix, _⟩ := HXU06.U06oAux.dominant_fixer Q y
  have gmul (u u' : Q.G) (a : Q.B →₀ ℝ) : σ (u * u') a = σ u (σ u' a) :=
    F16.Glue.geometricRepresentation_mul_apply Q.cs u u' a
  have ginv (u : Q.G) (a : Q.B →₀ ℝ) : σ u⁻¹ (σ u a) = a :=
    F16.Glue.geometricRepresentation_inv_apply_apply Q.cs u a
  have invg (u : Q.G) (a : Q.B →₀ ℝ) : σ u (σ u⁻¹ a) = a :=
    F16.Glue.geometricRepresentation_apply_inv_apply Q.cs u a
  have simple_fixed (i : Q.B) (a : Q.B →₀ ℝ) :
      σ (Q.cs.simple i) a = a ↔ β (simpleRoot i) a = 0 := by
    rw [show σ (Q.cs.simple i) a = a - (2 * β (simpleRoot i) a) • simpleRoot i from
      F16.Glue.geometricRepresentation_simple_apply Q.cs i a]
    have hr : (simpleRoot i : Q.B →₀ ℝ) ≠ 0 :=
      F16.Glue.root_ne_zero Q.cs (HXFUSS.simple_pos Q i).1
    simp [sub_eq_self, smul_eq_zero, hr]
  change σ v x = y at hv
  change ∀ g, σ g y = y ↔ ∀ a ∈ Y, σ g a = a at hy
  change ∀ t, σ t x = x ↔ t ∈ F16.parabolic Q.cs ↑P at hfix
  refine ⟨v⁻¹, P, fun z => ⟨?_, ?_⟩⟩
  · intro hz i hi
    have hx := (hfix _).2 (Subgroup.subset_closure ⟨i, hi, rfl⟩)
    have hyi : σ (v * Q.cs.simple i * v⁻¹) y = y := by
      rw [← hv, gmul, gmul, ginv, hx]
    have hz' := (hy _).1 hyi z hz
    apply (simple_fixed i _).1
    have eq := congrArg (σ v⁻¹) hz'
    simpa only [gmul, ginv] using eq
  · intro hz
    have par_fix (t : Q.G) (ht : t ∈ F16.parabolic Q.cs ↑P) : σ t (σ v⁻¹ z) = σ v⁻¹ z := by
      induction ht using Subgroup.closure_induction with
      | mem t ht =>
        obtain ⟨i, hi, rfl⟩ := ht
        exact (simple_fixed i _).2 (hz i hi)
      | one => exact F16.Glue.geometricRepresentation_one_apply Q.cs _
      | mul a b _ _ ha hb => rw [gmul, hb, ha]
      | inv a _ ha => simpa only [ginv] using (congrArg (σ a⁻¹) ha).symm
    obtain ⟨R, _, hR⟩ := hY
    have memFix (t : Q.G) (a : Q.B →₀ ℝ) : a ∈ PRINTBR.fixSp Q.cs t ↔ σ t a = a := by
      change a ∈ LinearMap.ker (σ t - LinearMap.id) ↔ _
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    have stack (a : Q.B →₀ ℝ) : a ∈ Y ↔ ∀ t ∈ R, σ t a = a := by
      rw [hR]
      simp only [Submodule.mem_iInf, memFix]
    apply (stack z).2
    intro t ht
    have hty := (hy t).2 (fun a ha => (stack a).1 ha t ht)
    have hconj : σ (v⁻¹ * t * v) x = x := by
      rw [gmul, gmul, hv, hty, ← hv, ginv]
    have hz' := par_fix _ ((hfix _).1 hconj)
    simpa only [gmul, invg] using congrArg (σ v) hz'

private theorem standard_rank (Q : CoxFactor) (P : Finset Q.B)
    (Z : Submodule ℝ (Q.B →₀ ℝ))
    (hZ : ∀ x, x ∈ Z ↔ ∀ i ∈ P, CoxeterMatrix.geometricForm Q.M (simpleRoot i) x = 0) :
    Module.finrank ℝ Z + P.card = Fintype.card Q.B := by
  classical
  let β := CoxeterMatrix.geometricForm Q.M
  let π : (Q.B →₀ ℝ) →ₗ[ℝ] (↥P → ℝ) := LinearMap.pi fun i => β (simpleRoot i.1)
  have hz : LinearMap.ker π = Z := by
    ext x
    rw [LinearMap.mem_ker, hZ]
    exact ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i.1 i.2⟩
  obtain ⟨ω, hω⟩ := F8.exists_isFundamentalWeights Q.cs
  have pair (j i : Q.B) : β (simpleRoot i) (ω j) = if i = j then 1 else 0 := hω j i
  have hπ : Function.Surjective π := by
    intro a
    refine ⟨∑ i : P, a i • ω i.1, ?_⟩
    funext i
    change β (simpleRoot i.1) (∑ j : P, a j • ω j.1) = a i
    rw [map_sum, Finset.sum_eq_single i]
    · simp [pair]
    · intro j _ hji
      have hne : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
      simp [pair, hne]
    · simp
  have h := LinearMap.finrank_range_add_finrank_ker π
  rw [LinearMap.range_eq_top.2 hπ, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe, Module.finrank_finsupp_self, hz] at h
  omega

private theorem simple_normal_wall (Q : CoxFactor) (χ : Bicolouring Q.cs)
    (ρ : (Q.B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd Q.cs χ 1 ρ)
    (C : Finset ((Q.B →₀ ℝ) × ℕ)) (hC : IsCl χ 1 C) (z : Q.G) (i : Q.B)
    (orth : ∀ a ∈ Tset Q.cs χ 1 ρ C z,
      CoxeterMatrix.geometricForm Q.M (simpleRoot i)
        (CoxeterSystem.geometricRepresentation Q.cs z (lamL χ a)) = 0) :
    ∃ a ∈ C, ∀ b ∈ C, b ≠ a → CoxeterMatrix.geometricForm Q.M (simpleRoot i)
      (CoxeterSystem.geometricRepresentation Q.cs z (lamL χ b)) = 0 := by
  classical
  let σ := CoxeterSystem.geometricRepresentation Q.cs
  let β := CoxeterMatrix.geometricForm Q.M
  let T := Tset Q.cs χ 1 ρ C z
  let U := C \ T
  let g := wallR Q.cs (lamL χ) C
  have hD : Dset χ 1 ρ C ⊆ T := by
    intro a ha
    exact (P1FCP.mem_Tset Q.cs χ 1 ρ C z a).2 (Or.inl ha)
  have hdata := HXP1T51BAux.P1MIN5.minimal_cluster_data Q.irr χ (by decide : 1 ≤ 1) hρ hC
    (P1FCP.Tset_sub Q.cs χ 1 ρ C z) (P1F3R.minimal_of_D χ 1 ρ hρ C T hC hD)
  have pos (a) (ha : a ∈ U) : HXRF.IsPosRoot Q (σ z (g a)) := by
    have hp := (hdata.2.2.1 a ha).1
    have hr := F16.Glue.geometricRepresentation_mem_roots Q.cs z hp.1
    rcases HXFUSS.sign_root Q hr with h | h
    · exact h
    · exact ((Finset.mem_sdiff.mp ha).2 ((P1FCP.mem_Tset Q.cs χ 1 ρ C z a).2
        (Or.inr ⟨(Finset.mem_sdiff.mp ha).1, h⟩))).elim
  have expand (r : Q.B →₀ ℝ) (hr : r ∈ PhiP Q.cs χ T) :
      ∃ c : (Q.B →₀ ℝ) × ℕ → ℝ, (∀ a ∈ U, 0 ≤ c a) ∧
        σ z r = ∑ a ∈ U, c a • σ z (g a) := by
    obtain ⟨c, hc, h⟩ := hdata.2.2.2 r hr
    refine ⟨c, hc, ?_⟩
    calc
      σ z r = σ z (∑ a ∈ U, c a • g a) := congrArg (σ z) h
      _ = ∑ a ∈ U, c a • σ z (g a) := by simp only [map_sum, map_smul]
  let r := σ z⁻¹ (simpleRoot i)
  have hre : σ z r = simpleRoot i := F16.Glue.geometricRepresentation_apply_inv_apply Q.cs z _
  have horth (a) (ha : a ∈ T) : β r (lamL χ a) = 0 := by
    rw [← F16.Glue.geometricForm_geometricRepresentation Q.cs z, hre]
    exact orth a ha
  have sum_pos (c : (Q.B →₀ ℝ) × ℕ → ℝ) (hc : ∀ a ∈ U, 0 ≤ c a) (j : Q.B) :
      0 ≤ ∑ a ∈ U, (c a • σ z (g a)) j := by
    refine Finset.sum_nonneg fun a ha => ?_
    rw [Finsupp.smul_apply, smul_eq_mul]
    exact mul_nonneg (hc a ha) ((pos a ha).2 j)
  have hr := F16.Glue.geometricRepresentation_mem_roots Q.cs z⁻¹ (HXFUSS.simple_pos Q i).1
  have hrp : HXRF.IsPosRoot Q r := by
    rcases HXFUSS.sign_root Q hr with hp | hn
    · exact hp
    · obtain ⟨c, hc, h⟩ := expand (-r) ⟨hn, fun a ha => by
        change β (-r) (lamL χ a) = 0
        rw [map_neg, LinearMap.neg_apply, horth a ha, neg_zero]⟩
      rw [map_neg, hre] at h
      have eq := congrArg (fun a : Q.B →₀ ℝ => a i) h
      simp only [Finsupp.neg_apply, Finsupp.finsetSum_apply] at eq
      have h1 : (simpleRoot i : Q.B →₀ ℝ) i = 1 := by simp [simpleRoot]
      rw [h1] at eq
      linarith [sum_pos c hc i]
  obtain ⟨c, hc, h⟩ := expand r ⟨hrp, horth⟩
  rw [hre] at h
  obtain ⟨a, ha, hca⟩ : ∃ a ∈ U, c a ≠ 0 := by
    by_contra! hn
    apply F16.Glue.root_ne_zero Q.cs (HXFUSS.simple_pos Q i).1
    rw [h]
    exact Finset.sum_eq_zero fun a ha => by rw [hn a ha, zero_smul]
  have hcpos := lt_of_le_of_ne (hc a ha) (Ne.symm hca)
  have support (j : Q.B) (hj : j ≠ i) : σ z (g a) j = 0 := by
    have eq := congrArg (fun x : Q.B →₀ ℝ => x j) h
    simp only [Finsupp.finsetSum_apply] at eq
    have h0 : (simpleRoot i : Q.B →₀ ℝ) j = 0 := by simp [simpleRoot, Ne.symm hj]
    rw [h0] at eq
    have hle := Finset.single_le_sum (f := fun b => (c b • σ z (g b)) j)
      (fun b hb => by
        rw [Finsupp.smul_apply, smul_eq_mul]
        exact mul_nonneg (hc b hb) ((pos b hb).2 j)) ha
    rw [← eq, Finsupp.smul_apply, smul_eq_mul] at hle
    nlinarith [(pos a ha).2 j]
  have ray : σ z (g a) = (σ z (g a) i) • simpleRoot i := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [simpleRoot]
    · simp [simpleRoot, Ne.symm hj, support j hj]
  have coord : σ z (g a) i ≠ 0 := fun hz => F16.Glue.root_ne_zero Q.cs (pos a ha).1
    (by rw [ray, hz, zero_smul])
  have haC := (Finset.mem_sdiff.mp ha).1
  refine ⟨a, haC, fun b hb hba => ?_⟩
  have hw := (P1MIN2.l44_proved Q.B Q.G Q.M Q.cs Q.irr χ 1 (by decide) C hC a haC).2.1 b hb hba
  have hh : β (σ z (g a)) (σ z (lamL χ b)) = 0 :=
    (F16.Glue.geometricForm_geometricRepresentation Q.cs z _ _).trans hw
  rw [ray, map_smul, LinearMap.smul_apply, smul_eq_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left coord

open Classical in
private theorem standard_facet (Q : CoxFactor) (χ : Bicolouring Q.cs)
    (ρ : (Q.B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd Q.cs χ 1 ρ)
    (C : Finset ((Q.B →₀ ℝ) × ℕ)) (hC : IsCl χ 1 C) (z : Q.G)
    (Z : Submodule ℝ (Q.B →₀ ℝ)) (P : Finset Q.B)
    (hZ : ∀ x, x ∈ Z ↔ ∀ i ∈ P, CoxeterMatrix.geometricForm Q.M (simpleRoot i) x = 0)
    (hT : pf χ (Tset Q.cs χ 1 ρ C z) z ⊆ (pf χ C z).filter (fun a => a.pt ∈ Z)) :
    ((pf χ C z).filter (fun a => a.pt ∈ Z)).card = Module.finrank ℝ Z := by
  classical
  let σ := CoxeterSystem.geometricRepresentation Q.cs
  let f := C.filter (fun a => σ z (lamL χ a) ∈ Z)
  have hf : f ⊆ C := Finset.filter_subset _ _
  have reform : (pf χ C z).filter (fun a => a.pt ∈ Z) = pf χ f z := by
    rw [P1FCP.pf_eq, P1FCP.pf_eq, Finset.filter_image]
    rfl
  have ctr (i) (hi : i ∈ P) : ∃ a ∈ C, ∀ b ∈ C, b ≠ a →
      CoxeterMatrix.geometricForm Q.M (simpleRoot i) (σ z (lamL χ b)) = 0 := by
    apply simple_normal_wall Q χ ρ hρ C hC z i
    intro a ha
    have hp : P1FCP.vtxL Q.cs χ z a ∈ pf χ (Tset Q.cs χ 1 ρ C z) z := by
      rw [P1FCP.pf_eq]
      exact P1FCP.mem_image_any.mpr ⟨a, ha, rfl⟩
    exact (hZ _).1 (Finset.mem_filter.mp (hT hp)).2 i hi
  choose a ha horth using ctr
  have omitted : C \ f ⊆ P.attach.image (fun i => a i.1 i.2) := by
    intro b hb
    obtain ⟨hbC, hbf⟩ := Finset.mem_sdiff.mp hb
    have hz' : σ z (lamL χ b) ∉ Z := fun h => hbf (Finset.mem_filter.mpr ⟨hbC, h⟩)
    rw [hZ] at hz'
    push Not at hz'
    obtain ⟨i, hi, hn⟩ := hz'
    refine Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, ?_⟩
    by_contra he
    exact hn (horth i hi b hbC (Ne.symm he))
  have hrest : (C \ f).card ≤ P.card := (Finset.card_le_card omitted).trans
    (Finset.card_image_le.trans_eq Finset.card_attach)
  have hsplit := Finset.card_sdiff_add_card_eq_card hf
  have hrank := standard_rank Q P Z hZ
  have hfcard : (pf χ f z).card = f.card := P1FCP.pf_card χ f z
  have hp : pf χ f z ∈ cpfL Q.cs χ 1 :=
    (paper_face (Q := Q)).2 ⟨f, P1FCP.gammaP_sub χ 1 hC.1 hf, z, rfl⟩
  have hle : spanPts (pf χ f z) ≤ Z := by
    apply (points_in (Q := Q) _ _).2
    rw [P1FCP.pf_eq]
    intro a ha
    obtain ⟨b, hb, rfl⟩ := P1FCP.mem_image_any.mp ha
    exact (Finset.mem_filter.mp hb).2
  have hupper := Submodule.finrank_mono hle
  rw [(paper_span (Q := Q) hp).2, hfcard] at hupper
  rw [reform, hfcard]
  have hCcard := hC.2
  omega

private theorem restrict_intervals {V : Type} [LinearOrder V] (K : Finset (Finset V))
    (hK : IsComplex K) (p : V → Prop) [DecidablePred p] (N : ℕ) (F R : ℕ → Finset V) (d : ℕ)
    (hcover : ∀ S ∈ K, ∃ i < N, S ⊆ F i)
    (hnew : ∀ i < N, R i ⊆ F i ∧ ∀ S, S ⊆ F i →
      ((S ∈ K ∧ ∀ j < i, ¬ S ⊆ F j) ↔ R i ⊆ S))
    (hcard : ∀ i < N, R i ⊆ (F i).filter p → ((F i).filter p).card = d) :
    SHL.Shellable (K.filter (fun S => ∀ v ∈ S, p v)) ∧
      dim (K.filter (fun S => ∀ v ∈ S, p v)) = (d : ℤ) - 1 := by
  classical
  let Kp := K.filter (fun S => ∀ v ∈ S, p v)
  let G (i : ℕ) := (F i).filter p
  let I := {i : Fin N // R i.val ⊆ G i.val}
  let key (i : I) := i.val.val
  have hcx : IsComplex Kp := by
    refine ⟨Finset.mem_filter.mpr ⟨hK.1, by simp⟩, ?_⟩
    intro s hs t ht
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨hK.2 s h₁ t ht, fun v hv => h₂ v (ht hv)⟩
  have first (s) (hs : s ∈ Kp) : ∃ i : I, s ⊆ G (key i) ∧ R (key i) ⊆ s ∧
      ∀ j < key i, ¬ s ⊆ F j := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hs
    let h := hcover s h₁
    let i := Nat.find h
    obtain ⟨hiN, hi⟩ := Nat.find_spec h
    have hbefore : ∀ j < i, ¬ s ⊆ F j := fun j hj he =>
      (not_lt_of_ge (Nat.find_min' h ⟨hj.trans hiN, he⟩)) hj
    have hR := ((hnew i hiN).2 s hi).1 ⟨h₁, hbefore⟩
    have hsG : s ⊆ G i := fun v hv => Finset.mem_filter.mpr ⟨hi hv, h₂ v hv⟩
    exact ⟨⟨⟨i, hiN⟩, hR.trans hsG⟩, hsG, hR, hbefore⟩
  have hG (i : I) : G (key i) ∈ Kp := by
    have sF : G (key i) ⊆ F (key i) := Finset.filter_subset _ _
    exact Finset.mem_filter.mpr ⟨(((hnew (key i) i.val.isLt).2 _ sF).2 i.2).1,
      fun v hv => (Finset.mem_filter.mp hv).2⟩
  have hi : SHL.IvShell Kp d := by
    apply HXFUSS.shell_of_key Kp hcx d (G ∘ key) (R ∘ key) key
      (fun i => hcard _ i.val.isLt i.2) hG (fun i => i.2)
    · intro s hs
      obtain ⟨i, h, _⟩ := first s hs
      exact ⟨i, h⟩
    · intro i s hsi hRi
      have hs := hcx.2 _ (hG i) s hsi
      obtain ⟨j, hsj, hRj, hbefore⟩ := first s hs
      refine ⟨j, ?_, hsj⟩
      have hle : key j ≤ key i := le_of_not_gt fun hlt =>
        hbefore (key i) hlt (hsi.trans (Finset.filter_subset _ _))
      have hne : key j ≠ key i := by
        intro he
        apply hRi
        change R (key i) ⊆ s
        rw [← he]
        exact hRj
      exact lt_of_le_of_ne hle hne
    · intro i s hsi hRi j hsj
      have h := ((hnew (key i) i.val.isLt).2 s (hsi.trans (Finset.filter_subset _ _))).2 hRi
      have hle : key i ≤ key j := le_of_not_gt fun hlt =>
        h.2 (key j) hlt (hsj.trans (Finset.filter_subset _ _))
      rcases lt_or_eq_of_le hle with hlt | he
      · exact Or.inr hlt
      · exact Or.inl (Subtype.ext (Fin.ext he.symm))
  obtain ⟨hs, hd⟩ := HXSHCMAux.interval_shellable _ Kp d hcx hi
  change SHL.Shellable Kp ∧ dim Kp = _
  exact ⟨hs, by omega⟩

set_option maxHeartbeats 1000000 in
private theorem flat_shelling (Q : CoxFactor) (Y : Submodule ℝ (Q.B →₀ ℝ))
    (hY : P2T1.IsFlat Q.cs Y) :
    SHL.Shellable (P7PFLAT.cpfFlat Q Y) ∧
      dim (P7PFLAT.cpfFlat Q Y) = (Module.finrank ℝ Y : ℤ) - 1 := by
  classical
  let χ := P1T51B.swapC Q.chi
  let K := cpfL Q.cs χ 1
  obtain ⟨w, P, hP⟩ := standard_coordinates Q Y hY
  let σ := CoxeterSystem.geometricRepresentation Q.cs
  let Z := LinearMap.ker (LinearMap.pi fun i : ↥P => CoxeterMatrix.geometricForm Q.M (simpleRoot i.1))
  have hZ (x : Q.B →₀ ℝ) : x ∈ Z ↔ ∀ i ∈ P, CoxeterMatrix.geometricForm Q.M (simpleRoot i) x = 0 := by
    change (LinearMap.pi (fun i : ↥P => CoxeterMatrix.geometricForm Q.M (simpleRoot i.1))) x = 0 ↔ _
    exact ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i.1 i.2⟩
  have frame (x : Q.B →₀ ℝ) : x ∈ Y ↔ σ w x ∈ Z := (hP x).trans (hZ _).symm
  have hmap : Y.map (σ w) = Z := by
    ext x
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (frame y).1 hy
    · intro hx
      have h := F16.Glue.geometricRepresentation_apply_inv_apply Q.cs w x
      exact ⟨σ w⁻¹ x, (frame _).2 (h.symm ▸ hx), h⟩
  let E := LinearEquiv.ofBijective (σ w)
    ⟨F16.Glue.geometricRepresentation_apply_injective Q.cs w, fun x =>
      ⟨σ w⁻¹ x, F16.Glue.geometricRepresentation_apply_inv_apply Q.cs w x⟩⟩
  have hrank : Module.finrank ℝ Z = Module.finrank ℝ Y := hmap ▸ E.finrank_map_eq Y
  obtain ⟨ρ, hρ⟩ := HXP1H12CAux.label_order_exists (cs := Q.cs) χ 1
  obtain ⟨N, Cs, zs, hlist⟩ := listing_exists Q.cs χ 1 ρ hρ
  let F (i : ℕ) := pf χ (Cs i) (zs i)
  let R (i : ℕ) := pf χ (Tset Q.cs χ 1 ρ (Cs i) (zs i)) (zs i)
  obtain ⟨hint, hcov⟩ := P1MIN6.thm51a_proved Q.B Q.G Q.M Q.cs Q.irr χ 1 (by decide) ρ hρ N Cs zs hlist
  have hi : ∀ i < N, R i ⊆ F i ∧ ∀ S, S ⊆ F i →
      ((S ∈ K ∧ ∀ j < i, ¬ S ⊆ F j) ↔ R i ⊆ S) := fun i hi => (hint i hi).2
  have hcard i (hi : i < N) (hri : R i ⊆ (F i).filter fun a => a.pt ∈ Z) :
      ((F i).filter (fun a => a.pt ∈ Z)).card = Module.finrank ℝ Z :=
    standard_facet Q χ ρ hρ (Cs i) (hlist.1 i hi) (zs i) Z P hZ hri
  obtain ⟨hs, hd⟩ := restrict_intervals K (HXP1T51ASAux.cpfL_complex Q.cs χ 1)
    (fun a => a.pt ∈ Z) N F R _ hcov hi hcard
  change SHL.Shellable ((cpfL Q.cs χ 1).filter (fun S => ∀ a ∈ S, a.pt ∈ Z)) at hs
  change dim ((cpfL Q.cs χ 1).filter (fun S => ∀ a ∈ S, a.pt ∈ Z)) = _ at hd
  rw [paper_flat_image Q w frame] at hs hd
  exact ⟨(HXSHCMAux.shellable_map_iff _ _).1 hs,
    (HXSHCMAux.dim_map _ _).symm.trans (by simpa only [hrank] using hd)⟩

end PaperModel

end HXP7PFLATAux

theorem P7PFLAT.unitProof_P7PFLAT : P7PFLAT.UNIT_P7PFLAT := by
  intro Q Y hY
  let : LinearOrder (F16.CPFVtx Q.B) := F16.CPFVtx.linearOrder Q.B
  obtain ⟨hs, hd⟩ := HXP7PFLATAux.flat_shelling Q Y hY
  have hCM := SHCM.unitProof_SHCM.{0, 0}.2.1 _ _ hs
  obtain ⟨hv, hf, hfin⟩ := HXSPHHAux.homology_of_isCM (P7PFLAT.cpfFlat Q Y) hCM
  have hrank := HXP7PFLATAux.rank_from_shelling Q Y hY hs hd
  rw [← hd]
  exact ⟨hv, hf, hfin, hrank⟩
