/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Cap43z
public import Library.Steps.P4rkz
public import Library.Steps.Oddsph
public import Library.Steps.P4l37f
public import Library.Steps.P4c66
public import Library.Steps.P4evh

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4DJZ

open Finset F1 F16 F18 HXT486 HXRF RSIDE DIMC RHOP

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- Corollary 4.6 (a), (b), (c), no cited hypothesis: -/
def COR66Z : Prop :=
  ∀ (Q : CoxFactor) (F : Refl) (w : Q.G),
    (Even (orderOf (Q.chi.prod true * Q.chi.prod false)) →
      (∃ m : ℤ, SG3N.NF Q F w = 2 * m + 1) ∧
      ∀ g : Equiv.Perm (LTJ.Vt Q), (∀ y, (g y : CPFVtx Q.B) = Tmap Q.chi F w y) →
        ∀ φ, LTJ.Induced Q g φ →
          LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) * LTJ.sg (LTJ.nJ' Q F) ≠ 0 ∧
          0 < LTJ.sg (((nonreal Q w / 2 : ℕ) : ℤ) + (bw Q w : ℤ)) *
            (LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) * LTJ.sg (LTJ.nJ' Q F))) ∧
    (¬ Even (orderOf (Q.chi.prod true * Q.chi.prod false)) →
      (∀ (μ : ℝ) (x : Q.B →₀ ℝ), grp Q w x = μ • x → x = 0) →
      SG3N.NF Q F w = 1 ∧
      ∀ g : Equiv.Perm (LTJ.Vt Q), (∀ y, (g y : CPFVtx Q.B) = Tmap Q.chi F w y) →
        ∀ φ, LTJ.Induced Q g φ →
          LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) * LTJ.sg (LTJ.nJ' Q F) =
            LTJ.sg ((Fintype.card Q.B / 2 : ℕ) : ℤ)) ∧
    (¬ Even (orderOf (Q.chi.prod true * Q.chi.prod false)) →
      (∃ (μ : ℝ) (x : Q.B →₀ ℝ), x ≠ 0 ∧ grp Q w x = μ • x) →
      ∃ m : ℤ, SG3N.NF Q F w = 2 * m)

/-- The even-h sentence, no cited hypothesis: -/
def EVHZ : Prop :=
  ∀ (Q : CoxFactor) (F : Refl) (w : Q.G),
    Even (orderOf (Q.chi.prod true * Q.chi.prod false)) →
      (∃ m : ℤ, SG3N.NF Q F w = 2 * m + 1) ∧ 1 ≤ SG3N.NF Q F w

/-- the character formula (named, no hypothesis), Proposition 4.4 (named), Corollary 4.6 and the even-h sentence. -/
def UNIT_P4DJZ : Prop :=
  ODDSPH.DJCHAR ∧ P4L37W.FULL ∧ COR66Z ∧ EVHZ

end P4DJZ

namespace HXP4DJZAux

open Finset F16 F18 FUSS P1OF LTJ
open F4.RelChain (relSign relSign_sign relSign_mul_self)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

open private HXP4RKZAux.paperVertex HXP4RKZAux.paperFace_iff HXP4RKZAux.orderByLabels
  HXP4RKZAux.paperSign HXP4RKZAux.orderAtOne HXP4RKZAux.coxeterNumber_swap from Library.Steps.P4rkz
open private HXTROAux.posSign HXTROAux.bcoef_sum HXTROAux.zMap from Library.Steps.Ltj
open private HXODDSPHAux.vertexAction HXODDSPHAux.action_face from Library.Steps.Oddsph
open private HXP4THIVAux.rationalTop from Library.Steps.P4thiv
open private HXP1HOMAux.act_apply HXP1HOMAux.move HXP1HOMAux.move_inv from Library.Steps.P1hom

set_option maxHeartbeats 2000000

noncomputable section

private abbrev paperColor (Q : CoxFactor) := P1T51B.swapC Q.chi
private abbrev paperComplex (Q : CoxFactor) := cpfL Q.cs (paperColor Q) 1
private abbrev CPFChainFace (Q : CoxFactor) (k : ℕ) := LCTRO.Fc (Vt Q) (Xc Q) k

private def vertexEmbedding (Q : CoxFactor) : Vt Q ↪ FussVtx Q.B :=
  (Function.Embedding.subtype _).trans (HXP4RKZAux.paperVertex Q.B)

private def paperFace (Q : CoxFactor) (s : Finset (Vt Q)) : Finset (FussVtx Q.B) :=
  s.map (vertexEmbedding Q)

private theorem mem_paperComplex (Q : CoxFactor) (t : Finset (FussVtx Q.B)) :
    t ∈ paperComplex Q ↔ ∃ s ∈ Xc Q, paperFace Q s = t := by
  classical
  rw [paperComplex, HXP4RKZAux.paperParkingFaces, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    let s := a.subtype (· ∈ verts (cpf Q.cs Q.chi))
    have he : s.map (Function.Embedding.subtype _) = a :=
      Finset.subtype_map_of_mem (HXLTJAux.face_sub_verts Q ha)
    refine ⟨s, HXLTJAux.mem_xc.mpr (he ▸ ha), ?_⟩
    rw [paperFace, vertexEmbedding, ← Finset.map_map, he]
  · rintro ⟨s, hs, rfl⟩
    exact ⟨_, HXLTJAux.mem_xc.mp hs, by rw [paperFace, vertexEmbedding, Finset.map_map]⟩

private def faceEmbedding (Q : CoxFactor) (k : ℕ) : CPFChainFace Q k ↪ Finset (FussVtx Q.B) where
  toFun s := paperFace Q s.val
  inj' := fun _ _ h => Subtype.ext (Finset.map_inj.mp h)

private theorem paperFace_card (Q : CoxFactor) (s : Finset (Vt Q)) :
    (paperFace Q s).card = s.card :=
  Finset.card_map _

section PaperAction

attribute [local instance] FUSS.FussVtx.linearOrder

private theorem paperFace_equivariant (Q : CoxFactor) (u : Q.G) (g : Equiv.Perm (Vt Q))
    (hg : ∀ v, (g v : CPFVtx Q.B) = act Q.cs u v) (s : Finset (Vt Q)) :
    paperFace Q (s.map g.toEmbedding) = (paperFace Q s).image (P1FCP.tk Q.cs u) := by
  classical
  simp only [paperFace, Finset.map_eq_image, Finset.image_image]
  apply Finset.image_congr
  intro v _
  change HXP4RKZAux.paperVertex Q.B (g v).val =
    P1FCP.tk Q.cs u (HXP4RKZAux.paperVertex Q.B v.val)
  rw [hg v]
  change (⟨v.val.root, 1, -(F16.CoxeterSystem.geometricRepresentation Q.cs u v.val.pt)⟩ :
    FussVtx Q.B) = ⟨v.val.root, 1, F16.CoxeterSystem.geometricRepresentation Q.cs u (-v.val.pt)⟩
  rw [map_neg]

end PaperAction

private def vertexEquiv (Q : CoxFactor) :
    Vt Q ≃ Set.range (vertexEmbedding Q : Vt Q → FussVtx Q.B) :=
  Equiv.ofInjective _ (vertexEmbedding Q).injective

private theorem paperOrder_inj (Q : CoxFactor) (ρ : (Q.B →₀ ℝ) × ℕ → ℕ)
    (hρ : IsLabOrd Q.cs (paperColor Q) 1 ρ) {t : Finset (FussVtx Q.B)}
    (ht : t ∈ paperComplex Q) : Set.InjOn (ρ ∘ P1HOM.labV) (t : Set (FussVtx Q.B)) := by
  classical
  let _ := FUSS.FussVtx.linearOrder Q.B
  obtain ⟨f, hf, z, rfl⟩ := (HXP4RKZAux.paperFace_iff Q t).mp ht
  have hlabels : f ⊆ labelsM Q.cs 1 := by
    unfold gammaP at hf
    exact Finset.mem_powerset.mp (P1FCP.mem_filter_any.mp hf).1
  intro a ha b hb he
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  obtain rfl : x = y := hρ.1 (hlabels hx) (hlabels hy) he
  rfl

private def paperOrientation (Q : CoxFactor) (ρ : (Q.B →₀ ℝ) × ℕ → ℕ)
    (s : Finset (Vt Q)) : ℚ :=
  letI : LinearOrder (FussVtx Q.B) := HXP4RKZAux.orderByLabels ρ
  (relSign (vertexEquiv Q) s : ℚ)

private theorem orientation_sq (Q : CoxFactor) (ρ : (Q.B →₀ ℝ) × ℕ → ℕ)
    (s : Finset (Vt Q)) : paperOrientation Q ρ s * paperOrientation Q ρ s = 1 := by
  let _ := HXP4RKZAux.orderByLabels ρ
  simpa only [paperOrientation, Int.cast_mul, Int.cast_one] using
    congrArg (fun z : ℤ => (z : ℚ)) (relSign_mul_self (vertexEquiv Q) s)

private theorem erase_ordered (Q : CoxFactor) (s : Finset (Vt Q)) (v : Vt Q) :
    @Finset.erase (Vt Q) (fun a b => LinearOrder.toDecidableEq a b) s v = s.erase v := by
  ext a
  simp only [Finset.mem_erase]

private theorem orientation_boundary (Q : CoxFactor) (ρ : (Q.B →₀ ℝ) × ℕ → ℕ)
    (hρ : IsLabOrd Q.cs (paperColor Q) 1 ρ) {s : Finset (Vt Q)}
    (hs : s ∈ Xc Q) {v : Vt Q} (hv : v ∈ s) :
    paperOrientation Q ρ s * P1HOM.sgnV ρ (paperFace Q s) (vertexEmbedding Q v) =
      HXTROAux.posSign s v * paperOrientation Q ρ (s.erase v) := by
  classical
  let _ := HXP4RKZAux.orderByLabels ρ
  have hm : paperFace Q s ∈ paperComplex Q := (mem_paperComplex Q _).mpr ⟨s, hs, rfl⟩
  have hsign : F1.sign (s.map (vertexEquiv Q).toEmbedding) (vertexEquiv Q v) =
      F1.sign (paperFace Q s) (vertexEmbedding Q v) := by
    simp only [F1.sign, paperFace, Finset.card_filter, Finset.sum_map]
    rfl
  have h := relSign_sign (vertexEquiv Q) s v hv
  rw [hsign, erase_ordered Q s v] at h
  rw [HXP4RKZAux.paperSign Q ρ hρ hm (Finset.mem_map_of_mem _ hv)]
  simpa only [paperOrientation, Int.cast_mul, F1.sign, HXTROAux.posSign, Int.cast_pow,
    Int.cast_neg, Int.cast_one] using congrArg (fun z : ℤ => (z : ℚ)) h

private theorem paperOrder_lt_of_rank (Q : CoxFactor) (ρ : (Q.B →₀ ℝ) × ℕ → ℕ)
    {a b : FussVtx Q.B} (h : ρ (P1HOM.labV a) < ρ (P1HOM.labV b)) :
    letI := HXP4RKZAux.orderByLabels ρ
    a < b := by
  let _ := FUSS.FussVtx.linearOrder Q.B
  change toLex (ρ (P1HOM.labV a), a) < toLex (ρ (P1HOM.labV b), b)
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)

private theorem rank_lt_of_paperOrder (Q : CoxFactor) (ρ : (Q.B →₀ ℝ) × ℕ → ℕ)
    {s : Finset (FussVtx Q.B)} (hinj : Set.InjOn (ρ ∘ P1HOM.labV) (s : Set (FussVtx Q.B)))
    {a b : FussVtx Q.B} (ha : a ∈ s) (hb : b ∈ s)
    (h : letI := HXP4RKZAux.orderByLabels ρ; a < b) :
    ρ (P1HOM.labV a) < ρ (P1HOM.labV b) := by
  let _ := FUSS.FussVtx.linearOrder Q.B
  change toLex (ρ (P1HOM.labV a), a) < toLex (ρ (P1HOM.labV b), b) at h
  rw [Prod.Lex.toLex_lt_toLex] at h
  rcases h with h | ⟨he, hlt⟩
  · exact h
  · exact False.elim (ne_of_lt hlt (hinj ha hb he))

private theorem relSign_insertAcross {V W : Type} [LinearOrder V] [LinearOrder W]
    (e : V ≃ W) {s : Finset V} {v : V} (hv : v ∉ s) :
    relSign e (insert v s) =
      F1.sign (insert v s) v * F1.sign ((insert v s).map e.toEmbedding) (e v) * relSign e s := by
  have hd := relSign_sign e (insert v s) v (Finset.mem_insert_self v s)
  rw [Finset.erase_insert hv] at hd
  calc
    relSign e (insert v s) =
        (relSign e (insert v s) * F1.sign ((insert v s).map e.toEmbedding) (e v)) *
          F1.sign ((insert v s).map e.toEmbedding) (e v) := by
      rw [mul_assoc, F1.sign, ← mul_pow]
      norm_num
    _ = _ := by rw [hd]; ring

private theorem relSign_compAcross {V W U : Type} [LinearOrder V] [LinearOrder W] [LinearOrder U]
    (e : V ≃ W) (f : W ≃ U) (s : Finset V) :
    relSign (e.trans f) s = relSign f (s.map e.toEmbedding) * relSign e s := by
  induction s using Finset.induction_on with
  | empty => simp [relSign]
  | @insert v s hv ih =>
    have hv' : e v ∉ s.map e.toEmbedding := fun h => hv ((Finset.mem_map' e.toEmbedding).mp h)
    have hn := relSign_insertAcross f hv'
    have hm : insert (e v) (s.map e.toEmbedding) = (insert v s).map e.toEmbedding :=
      (Finset.map_insert _ _ _).symm
    rw [hm] at hn
    have hmap : ((insert v s).map e.toEmbedding).map f.toEmbedding =
        (insert v s).map (e.trans f).toEmbedding := Finset.map_map _ _ _
    rw [relSign_insertAcross (e.trans f) hv, ih, relSign_insertAcross e hv, hn, hmap]
    simp only [Equiv.trans_apply]
    have hs : F1.sign ((insert v s).map e.toEmbedding) (e v) *
        F1.sign ((insert v s).map e.toEmbedding) (e v) = 1 := by
      unfold F1.sign
      rw [← mul_pow]
      norm_num
    linear_combination -(F1.sign (insert v s) v *
      F1.sign ((insert v s).map (e.trans f).toEmbedding) (f (e v)) *
      relSign f (s.map e.toEmbedding) * relSign e s) * hs

private theorem orientation_equivariant (Q : CoxFactor) (ρ : (Q.B →₀ ℝ) × ℕ → ℕ)
    (hρ : IsLabOrd Q.cs (paperColor Q) 1 ρ) (u : Q.G) (g : Equiv.Perm (Vt Q))
    (hg : ∀ v, (g v : CPFVtx Q.B) = act Q.cs u v) {s : Finset (Vt Q)} (hs : s ∈ Xc Q) :
    paperOrientation Q ρ (s.map g.toEmbedding) * LCTRO.osign g s = paperOrientation Q ρ s := by
  classical
  let _ := HXP4RKZAux.orderByLabels ρ
  let e := vertexEquiv Q
  let g' := (e.symm.trans g).trans e
  have hc : e.trans g' = g.trans e := Equiv.ext fun a => by simp [g']
  have hlabel (v : Vt Q) : P1HOM.labV (vertexEmbedding Q (g v)) =
      P1HOM.labV (vertexEmbedding Q v) := by
    change P1HOM.labV (HXP4RKZAux.paperVertex Q.B (g v).val) =
      P1HOM.labV (HXP4RKZAux.paperVertex Q.B v.val)
    rw [hg v]
    rfl
  have hpos : relSign g' (s.map e.toEmbedding) = 1 := by
    have hinj := paperOrder_inj Q ρ hρ ((mem_paperComplex Q _).mpr ⟨s, hs, rfl⟩)
    unfold relSign
    rw [show (((s.map e.toEmbedding) ×ˢ (s.map e.toEmbedding)).filter
        (fun p => p.1 < p.2 ∧ g' p.2 < g' p.1)) = ∅ by
      ext p
      rcases p with ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.notMem_empty, iff_false]
      rintro ⟨⟨ha, hb⟩, hab, hba⟩
      obtain ⟨a₀, ha₀, ea⟩ := Finset.mem_map.mp ha
      obtain ⟨b₀, hb₀, eb⟩ := Finset.mem_map.mp hb
      rw [← ea, ← eb] at hab hba
      have hsa : vertexEmbedding Q a₀ ∈ paperFace Q s := Finset.mem_map_of_mem _ ha₀
      have hsb : vertexEmbedding Q b₀ ∈ paperFace Q s := Finset.mem_map_of_mem _ hb₀
      have hl := rank_lt_of_paperOrder Q ρ hinj hsa hsb hab
      apply (not_lt_of_gt ?_) hba
      change g' (e a₀) < g' (e b₀)
      simp only [g', Equiv.trans_apply, Equiv.symm_apply_apply]
      apply paperOrder_lt_of_rank Q ρ
      change ρ (P1HOM.labV (vertexEmbedding Q (g a₀))) < ρ (P1HOM.labV (vertexEmbedding Q (g b₀)))
      rw [hlabel a₀, hlabel b₀]
      exact hl]
    simp
  have h := relSign_compAcross e g' s
  rw [hc, relSign_compAcross g e s, hpos, one_mul] at h
  simpa [e, paperOrientation, relSign, LCTRO.osign] using congrArg (fun a : ℤ => (a : ℚ)) h

private def liftChain (Q : CoxFactor) (ρ : (Q.B →₀ ℝ) × ℕ → ℕ) (k : ℕ) :
    (CPFChainFace Q k → ℚ) →ₗ[ℚ] (Finset (FussVtx Q.B) → ℚ) := by
  classical
  refine
    { toFun := fun c t => ∑ s : CPFChainFace Q k,
        if t = faceEmbedding Q k s then paperOrientation Q ρ s.val * c s else 0
      map_add' := ?_
      map_smul' := ?_ }
  · intro x y
    funext t
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp [mul_add]
  · intro a x
    funext t
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by split_ifs <;> ring

private theorem liftChain_apply_image (Q : CoxFactor) (ρ : (Q.B →₀ ℝ) × ℕ → ℕ)
    (k : ℕ) (c : CPFChainFace Q k → ℚ) (s : CPFChainFace Q k) :
    liftChain Q ρ k c (faceEmbedding Q k s) = paperOrientation Q ρ s.val * c s := by
  classical
  change (∑ t : CPFChainFace Q k, if faceEmbedding Q k s = faceEmbedding Q k t then
    paperOrientation Q ρ t.val * c t else 0) = _
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ ht
    exact ite_eq_right (fun he => ht ((faceEmbedding Q k).injective he.symm))
  · simp

private theorem liftChain_apply_off (Q : CoxFactor) (ρ : (Q.B →₀ ℝ) × ℕ → ℕ)
    (k : ℕ) (c : CPFChainFace Q k → ℚ) {t : Finset (FussVtx Q.B)}
    (ht : t ∉ Set.range (faceEmbedding Q k : CPFChainFace Q k → Finset (FussVtx Q.B))) :
    liftChain Q ρ k c t = 0 := by
  classical
  change (∑ s : CPFChainFace Q k, if t = faceEmbedding Q k s then paperOrientation Q ρ s.val * c s else 0) = 0
  exact Finset.sum_eq_zero fun s _ => ite_eq_right (fun he => ht ⟨s, he.symm⟩)

private theorem liftChain_injective (Q : CoxFactor) (ρ : (Q.B →₀ ℝ) × ℕ → ℕ) (k : ℕ) :
    Function.Injective (liftChain Q ρ k) := by
  intro x y h
  funext s
  have he := congrFun h (faceEmbedding Q k s)
  simp only [liftChain_apply_image] at he
  have he' := congrArg (paperOrientation Q ρ s.val * ·) he
  simpa only [← mul_assoc, orientation_sq, one_mul] using he'

open Classical in
private theorem boundary_liftChain_sum (Q : CoxFactor) (ρ : (Q.B →₀ ℝ) × ℕ → ℕ)
    (k : ℕ) (c : CPFChainFace Q (k+1) → ℚ) (t : Finset (FussVtx Q.B)) :
    P1HOM.bdCh Q.cs (paperColor Q) 1 ρ (liftChain Q ρ (k+1) c) t =
      ∑ s : CPFChainFace Q (k+1), ∑ v ∈ s.val,
        if paperFace Q (@Finset.erase (Vt Q) (fun a b => LinearOrder.toDecidableEq a b) s.val v) = t then
          P1HOM.sgnV ρ (paperFace Q s.val) (vertexEmbedding Q v) *
            (paperOrientation Q ρ s.val * c s) else 0 := by
  classical
  let j := faceEmbedding Q (k+1)
  let S := Finset.univ.map j
  let term (a : Finset (FussVtx Q.B)) := ∑ v ∈ a, if a.erase v = t then
    P1HOM.sgnV ρ a v * liftChain Q ρ (k+1) c a else 0
  have hsub : S ⊆ paperComplex Q := by
    intro a ha
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.mp ha
    exact (mem_paperComplex Q _).mpr ⟨s.val, s.property.1, rfl⟩
  have hoff (a) (_ : a ∈ paperComplex Q) (ha : a ∉ S) : term a = 0 := by
    have hn : a ∉ Set.range j := fun ⟨s, hs⟩ => ha (Finset.mem_map.mpr ⟨s, Finset.mem_univ _, hs⟩)
    simp [term, liftChain_apply_off _ _ _ _ hn]
  change (∑ a ∈ paperComplex Q, term a) = _
  rw [← Finset.sum_subset hsub hoff]
  change (∑ a ∈ Finset.univ.map j, term a) = _
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun s _ => ?_
  change term (faceEmbedding Q (k+1) s) = _
  unfold term
  rw [liftChain_apply_image]
  change (∑ v ∈ s.val.map (vertexEmbedding Q),
    if (paperFace Q s.val).erase v = t then
      P1HOM.sgnV ρ (paperFace Q s.val) v * (paperOrientation Q ρ s.val * c s) else 0) = _
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun v _ => ?_
  have he : (paperFace Q s.val).erase (vertexEmbedding Q v) =
      paperFace Q (@Finset.erase (Vt Q) (fun a b => LinearOrder.toDecidableEq a b) s.val v) := by
    ext x
    simp only [paperFace, Finset.mem_erase, Finset.mem_map]
    constructor
    · rintro ⟨hne, w, hw, rfl⟩
      exact ⟨w, ⟨fun h => hne (congrArg (vertexEmbedding Q) h), hw⟩, rfl⟩
    · rintro ⟨w, ⟨hne, hw⟩, rfl⟩
      exact ⟨fun h => hne ((vertexEmbedding Q).injective h), ⟨w, hw, rfl⟩⟩
  simp only [he]

private theorem liftChain_boundary (Q : CoxFactor) (ρ : (Q.B →₀ ℝ) × ℕ → ℕ)
    (hρ : IsLabOrd Q.cs (paperColor Q) 1 ρ) (k : ℕ) (c : CPFChainFace Q (k+1) → ℚ) :
    P1HOM.bdCh Q.cs (paperColor Q) 1 ρ (liftChain Q ρ (k+1) c) =
      liftChain Q ρ k (LCTRO.bd (Vt Q) (Xc Q) k c) := by
  classical
  funext t
  rw [boundary_liftChain_sum]
  simp only [erase_ordered Q]
  by_cases ht : t ∈ Set.range (faceEmbedding Q k : CPFChainFace Q k → Finset (FussVtx Q.B))
  · obtain ⟨r, rfl⟩ := ht
    rw [liftChain_apply_image]
    simp only [LCTRO.bd, Matrix.mulVecLin_apply, Matrix.mulVec_apply_eq_sum, Matrix.of_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hc : r.val.card + 1 = s.val.card := by rw [s.property.2, r.property.2]
    rw [HXTROAux.bcoef_sum _ _ hc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    simp only [erase_ordered Q]
    by_cases he : r.val = s.val.erase v
    · have hm : paperFace Q (s.val.erase v) = faceEmbedding Q k r :=
        congrArg (paperFace Q) he.symm
      simp only [ite_eq_left hm, ite_eq_left he]
      calc
        _ = (paperOrientation Q ρ s.val * P1HOM.sgnV ρ (paperFace Q s.val) (vertexEmbedding Q v)) * c s := by ring
        _ = _ := by
          rw [orientation_boundary Q ρ hρ s.property.1 hv]
          simp only [he]
          ring
    · have hm : paperFace Q (s.val.erase v) ≠ faceEmbedding Q k r :=
        fun h => he (Finset.map_inj.mp h).symm
      simp only [ite_eq_right hm, ite_eq_right he, zero_mul, mul_zero]
  · rw [liftChain_apply_off _ _ _ _ ht]
    apply Finset.sum_eq_zero
    intro s _
    apply Finset.sum_eq_zero
    intro v hv
    apply ite_eq_right
    intro he
    apply ht
    refine ⟨⟨s.val.erase v, HXLTJAux.xc_isCx Q _ s.property.1 _ (Finset.erase_subset _ _), ?_⟩, he⟩
    rw [Finset.card_erase_of_mem hv, s.property.2]
    simp

private theorem action_inverse (Q : CoxFactor) (u : Q.G) (g : Equiv.Perm (Vt Q))
    (hg : ∀ v, (g v : CPFVtx Q.B) = act Q.cs u v) (v : Vt Q) :
    (g.symm v : CPFVtx Q.B) = act Q.cs u⁻¹ v := by
  have h := hg (g.symm v)
  simp only [Equiv.apply_symm_apply] at h
  rw [h, ← F52.Shared.act_mul, inv_mul_cancel, F52.Shared.act_one]

private theorem action_preserves (Q : CoxFactor) (u : Q.G) (g : Equiv.Perm (Vt Q))
    (hg : ∀ v, (g v : CPFVtx Q.B) = act Q.cs u v) :
    ∀ s ∈ Xc Q, s.map g.toEmbedding ∈ Xc Q := by
  have he : g = HXODDSPHAux.vertexAction Q u := Equiv.ext fun v => Subtype.ext (hg v)
  subst g
  exact fun _ hs => HXODDSPHAux.action_face Q u hs

private def mappedFace (Q : CoxFactor) (k : ℕ) (g : Equiv.Perm (Vt Q))
    (hp : ∀ s ∈ Xc Q, s.map g.toEmbedding ∈ Xc Q) (s : CPFChainFace Q k) : CPFChainFace Q k :=
  ⟨s.val.map g.toEmbedding, hp _ s.property.1, (Finset.card_map _).trans s.property.2⟩

private theorem gC_apply_mappedFace (Q : CoxFactor) (k : ℕ) (g : Equiv.Perm (Vt Q))
    (hp : ∀ s ∈ Xc Q, s.map g.toEmbedding ∈ Xc Q) (c : CPFChainFace Q k → ℚ) (s : CPFChainFace Q k) :
    LCTRO.gC (Xc Q) g k c (mappedFace Q k g hp s) = LCTRO.osign g s.val * c s := by
  classical
  simp only [LCTRO.gC, Matrix.mulVecLin_apply, Matrix.mulVec_apply_eq_sum, Matrix.of_apply]
  rw [Finset.sum_eq_single s]
  · simp [mappedFace]
  · intro t _ ht
    have hn : s.val.map g.toEmbedding ≠ t.val.map g.toEmbedding :=
      fun he => ht (Subtype.ext (Finset.map_inj.mp he).symm)
    simp [mappedFace, hn]
  · simp

private theorem liftChain_action (Q : CoxFactor) (ρ : (Q.B →₀ ℝ) × ℕ → ℕ)
    (hρ : IsLabOrd Q.cs (paperColor Q) 1 ρ) (u : Q.G) (g : Equiv.Perm (Vt Q))
    (hg : ∀ v, (g v : CPFVtx Q.B) = act Q.cs u v) (k : ℕ) (c : CPFChainFace Q k → ℚ) :
    P1HOM.actCh Q.cs u (liftChain Q ρ k c) = liftChain Q ρ k (LCTRO.gC (Xc Q) g k c) := by
  classical
  let _ := FUSS.FussVtx.linearOrder Q.B
  let hp := action_preserves Q u g hg
  let hi := action_preserves Q u⁻¹ g.symm (action_inverse Q u g hg)
  have hgSurj : Function.Surjective (mappedFace Q k g hp) := fun t =>
    ⟨mappedFace Q k g.symm hi t, Subtype.ext (F4.RelChain.map_map_symm g t.val)⟩
  funext t
  rw [HXP1HOMAux.act_apply]
  by_cases ht : t ∈ Set.range (faceEmbedding Q k : CPFChainFace Q k → Finset (FussVtx Q.B))
  · obtain ⟨r, rfl⟩ := ht
    obtain ⟨s, rfl⟩ := hgSurj r
    have he : (faceEmbedding Q k (mappedFace Q k g hp s)).image (P1FCP.tk Q.cs u⁻¹) =
        faceEmbedding Q k s := by
      change (paperFace Q (s.val.map g.toEmbedding)).image (P1FCP.tk Q.cs u⁻¹) = paperFace Q s.val
      rw [paperFace_equivariant Q u g hg]
      simpa only [HXP1HOMAux.move] using HXP1HOMAux.move_inv (cs := Q.cs) u (paperFace Q s.val)
    rw [he, liftChain_apply_image, liftChain_apply_image, gC_apply_mappedFace]
    change paperOrientation Q ρ s.val * c s =
      paperOrientation Q ρ (s.val.map g.toEmbedding) * (LCTRO.osign g s.val * c s)
    rw [← mul_assoc]
    exact (congrArg (· * c s) (orientation_equivariant Q ρ hρ u g hg s.property.1)).symm
  · have hpre : t.image (P1FCP.tk Q.cs u⁻¹) ∉
        Set.range (faceEmbedding Q k : CPFChainFace Q k → Finset (FussVtx Q.B)) := by
      rintro ⟨s, he⟩
      apply ht
      refine ⟨mappedFace Q k g hp s, ?_⟩
      change paperFace Q (s.val.map g.toEmbedding) = t
      rw [paperFace_equivariant Q u g hg, show paperFace Q s.val = _ from he]
      simpa only [HXP1HOMAux.move, inv_inv] using
        (HXP1HOMAux.move_inv (cs := Q.cs) u⁻¹ t)
    rw [liftChain_apply_off _ _ _ _ hpre, liftChain_apply_off _ _ _ _ ht]

private theorem det_simple (Q : CoxFactor) (i : Q.B) :
    LinearMap.det (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple i)) = -1 := by
  classical
  let b : Module.Basis Q.B ℝ (Q.B →₀ ℝ) := Finsupp.basisSingleOne
  let A := LinearMap.toMatrix b b (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple i))
  rw [← LinearMap.det_toMatrix b]
  change A.det = -1
  have hrow : (∑ j : Q.B, A i j • (1 : Matrix Q.B Q.B ℝ) j) = A i := by
    funext j
    simp [Finset.sum_apply, Pi.smul_apply, Matrix.one_apply, mul_ite]
  have hupdate : A = (1 : Matrix Q.B Q.B ℝ).updateRow i (A i) := by
    ext j k
    by_cases hj : j = i
    · subst j
      simp
    · rw [Matrix.updateRow_ne hj]
      simp only [A, b, LinearMap.toMatrix_apply, Finsupp.basisSingleOne_repr, LinearEquiv.refl_apply]
      change F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple i) (simpleRoot k) j =
        (1 : Matrix Q.B Q.B ℝ) j k
      rw [F16.Glue.geometricRepresentation_simple_apply]
      simp [F16.simpleRoot, Finsupp.single_apply, Matrix.one_apply, hj, eq_comm]
  have hdiag : A i i = -1 := by
    simp only [A, b, LinearMap.toMatrix_apply, Finsupp.basisSingleOne_repr, LinearEquiv.refl_apply]
    change F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple i) (simpleRoot i) i = -1
    rw [F16.Glue.geometricRepresentation_simple_simpleRoot]
    simp [F16.simpleRoot]
  calc
    A.det = ((1 : Matrix Q.B Q.B ℝ).updateRow i (A i)).det := congrArg Matrix.det hupdate
    _ = ((1 : Matrix Q.B Q.B ℝ).updateRow i (∑ j, A i j • (1 : Matrix Q.B Q.B ℝ) j)).det :=
      congrArg (fun row => ((1 : Matrix Q.B Q.B ℝ).updateRow i row).det) hrow.symm
    _ = A i i := by rw [Matrix.det_updateRow_sum]; simp
    _ = -1 := hdiag

private theorem det_length (Q : CoxFactor) (u : Q.G) :
    LinearMap.det (F16.CoxeterSystem.geometricRepresentation Q.cs u) =
      (-1 : ℝ) ^ Q.cs.length u := by
  have hw (w : List Q.B) :
      LinearMap.det (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.wordProd w)) =
        (-1 : ℝ) ^ w.length := by
    induction w with
    | nil => simp
    | cons i w ih => rw [Q.cs.wordProd_cons, map_mul, map_mul, det_simple, ih, List.length_cons, pow_succ']
  obtain ⟨w, hr, rfl⟩ := Q.cs.exists_isReduced u
  exact (hw w).trans (congrArg ((-1 : ℝ) ^ ·) hr.symm)

private theorem top_support (Q : CoxFactor) {k : ℕ} (hk : Fintype.card Q.B = k)
    (t : Finset (FussVtx Q.B)) :
    t ∈ Set.range (faceEmbedding Q k : CPFChainFace Q k → Finset (FussVtx Q.B)) ↔
      ∃ C z, IsCl (paperColor Q) 1 C ∧ t = pf (paperColor Q) C z := by
  constructor
  · rintro ⟨s, rfl⟩
    have hs : paperFace Q s.val ∈ paperComplex Q :=
      (mem_paperComplex Q _).mpr ⟨s.val, s.property.1, rfl⟩
    obtain ⟨C, hC, z, he⟩ := (HXP4RKZAux.paperFace_iff Q _).mp hs
    have hc := (paperFace_card Q s.val).trans s.property.2
    rw [he, P1FCP.pf_card] at hc
    exact ⟨C, z, ⟨hC, hc.trans hk.symm⟩, he⟩
  · rintro ⟨C, z, hC, he⟩
    have ht := (HXP4RKZAux.paperFace_iff Q t).mpr ⟨C, hC.1, z, he⟩
    obtain ⟨s, hs, hst⟩ := (mem_paperComplex Q t).mp ht
    have hc : s.card = k := by
      rw [← paperFace_card Q s, hst, he, P1FCP.pf_card, ← hk]
      exact hC.2
    exact ⟨⟨s, hs, hc⟩, hst⟩

private theorem liftCycle (Q : CoxFactor) (ρ : (Q.B →₀ ℝ) × ℕ → ℕ)
    (hρ : IsLabOrd Q.cs (paperColor Q) 1 ρ) {k : ℕ} (hk : Fintype.card Q.B = k+1)
    (x : LCTRO.Z (Vt Q) (Xc Q) (k+1)) :
    P1HOM.IsTopCyc Q.cs (paperColor Q) 1 ρ (IsCl (paperColor Q) 1) (liftChain Q ρ (k+1) x.val) := by
  refine ⟨?_, ?_⟩
  · intro t ht
    exact (top_support Q hk t).mp
      (Classical.byContradiction (fun h => ht (liftChain_apply_off Q ρ (k+1) x.val h)))
  · have hz : LCTRO.bd (Vt Q) (Xc Q) k x.val = 0 := x.property
    rw [liftChain_boundary Q ρ hρ, hz, map_zero]

private theorem exists_liftCycle (Q : CoxFactor) (ρ : (Q.B →₀ ℝ) × ℕ → ℕ)
    (hρ : IsLabOrd Q.cs (paperColor Q) 1 ρ) {k : ℕ} (hk : Fintype.card Q.B = k+1)
    (c : Finset (FussVtx Q.B) → ℚ)
    (hc : P1HOM.IsTopCyc Q.cs (paperColor Q) 1 ρ (IsCl (paperColor Q) 1) c) :
    ∃ z : LCTRO.Z (Vt Q) (Xc Q) (k+1), liftChain Q ρ (k+1) z.val = c := by
  classical
  let x (s : CPFChainFace Q (k+1)) := paperOrientation Q ρ s.val * c (faceEmbedding Q (k+1) s)
  have he : liftChain Q ρ (k+1) x = c := by
    funext t
    by_cases ht : t ∈ Set.range (faceEmbedding Q (k+1) : CPFChainFace Q (k+1) → Finset (FussVtx Q.B))
    · obtain ⟨s, rfl⟩ := ht
      rw [liftChain_apply_image]
      simp only [x, ← mul_assoc, orientation_sq, one_mul]
    · rw [liftChain_apply_off Q ρ (k+1) x ht]
      by_contra h
      exact ht ((top_support Q hk t).mpr (hc.1 t (Ne.symm h)))
  have hx : LCTRO.bd (Vt Q) (Xc Q) k x = 0 := by
    apply liftChain_injective Q ρ k
    rw [map_zero, ← liftChain_boundary Q ρ hρ, he, hc.2]
  exact ⟨⟨x, hx⟩, he⟩

private def cycleLift (Q : CoxFactor) (ρ : (Q.B →₀ ℝ) × ℕ → ℕ) (k : ℕ) :
    LCTRO.Z (Vt Q) (Xc Q) (k+1) →ₗ[ℚ] (Finset (FussVtx Q.B) → ℚ) :=
  (liftChain Q ρ (k+1)).comp (LCTRO.Z (Vt Q) (Xc Q) (k+1)).subtype

private theorem cycleLift_apply (Q : CoxFactor) (ρ : (Q.B →₀ ℝ) × ℕ → ℕ) (k : ℕ)
    (z : LCTRO.Z (Vt Q) (Xc Q) (k+1)) : cycleLift Q ρ k z = liftChain Q ρ (k+1) z.val := rfl

private theorem cycleLift_injective (Q : CoxFactor) (ρ : (Q.B →₀ ℝ) × ℕ → ℕ) (k : ℕ) :
    Function.Injective (cycleLift Q ρ k) :=
  (liftChain_injective Q ρ (k+1)).comp Subtype.val_injective

private theorem cycleLift_span (Q : CoxFactor) (ρ : (Q.B →₀ ℝ) × ℕ → ℕ)
    (hρ : IsLabOrd Q.cs (paperColor Q) 1 ρ) {k : ℕ} (hk : Fintype.card Q.B = k+1)
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℚ (LCTRO.Z (Vt Q) (Xc Q) (k+1)))
    (c : Finset (FussVtx Q.B) → ℚ)
    (hc : P1HOM.IsTopCyc Q.cs (paperColor Q) 1 ρ (IsCl (paperColor Q) 1) c) :
    c ∈ Submodule.span ℚ (Set.range (cycleLift Q ρ k ∘ b)) := by
  obtain ⟨z, he⟩ := exists_liftCycle Q ρ hρ hk c hc
  have hz : cycleLift Q ρ k z ∈ Submodule.span ℚ (Set.range (cycleLift Q ρ k ∘ b)) := by
    rw [← b.sum_repr z, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  simpa only [cycleLift_apply, he] using hz

private def cpfCycleAction (Q : CoxFactor) (u : Q.G) (g : Equiv.Perm (Vt Q))
    (hg : ∀ v, (g v : CPFVtx Q.B) = act Q.cs u v) (k : ℕ) :
    Module.End ℚ (LCTRO.Z (Vt Q) (Xc Q) (k+1)) :=
  HXTROAux.zMap g (HXLTJAux.xc_isCx Q) (action_preserves Q u g hg) (k+1)

private theorem cycleAction_apply_val (Q : CoxFactor) (u : Q.G) (g : Equiv.Perm (Vt Q))
    (hg : ∀ v, (g v : CPFVtx Q.B) = act Q.cs u v) (k : ℕ)
    (z : LCTRO.Z (Vt Q) (Xc Q) (k+1)) :
    (cpfCycleAction Q u g hg k z).val = LCTRO.gC (Xc Q) g (k+1) z.val := rfl

private theorem cycleLift_action (Q : CoxFactor) (ρ : (Q.B →₀ ℝ) × ℕ → ℕ)
    (hρ : IsLabOrd Q.cs (paperColor Q) 1 ρ) (u : Q.G) (g : Equiv.Perm (Vt Q))
    (hg : ∀ v, (g v : CPFVtx Q.B) = act Q.cs u v) (k : ℕ)
    (z : LCTRO.Z (Vt Q) (Xc Q) (k+1)) :
    P1HOM.actCh Q.cs u (cycleLift Q ρ k z) = cycleLift Q ρ k (cpfCycleAction Q u g hg k z) := by
  simp only [cycleLift_apply, cycleAction_apply_val]
  exact liftChain_action Q ρ hρ u g hg (k+1) z.val

private theorem trace_cycles (Q : CoxFactor) (ρ ρ' : (Q.B →₀ ℝ) × ℕ → ℕ)
    (hρ : IsLabOrd Q.cs (paperColor Q) 1 ρ) (hρ' : IsLabOrd Q.cs (P1T51B.swapC (paperColor Q)) 1 ρ')
    (u : Q.G) (g : Equiv.Perm (Vt Q)) (hg : ∀ v, (g v : CPFVtx Q.B) = act Q.cs u v)
    {k : ℕ} (hk : Fintype.card Q.B = k+1) :
    LinearMap.trace ℚ _ (cpfCycleAction Q u g hg k) = (-1 : ℚ) ^ Q.cs.length u *
      ((Q.chi.order : ℚ) + 1) ^
        Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs u - LinearMap.id)) := by
  classical
  let Z := LCTRO.Z (Vt Q) (Xc Q) (k+1)
  let T : Z →ₗ[ℚ] Z := cpfCycleAction Q u g hg k
  let b := Module.finBasis ℚ Z
  let β := cycleLift Q ρ k ∘ b
  let A := LinearMap.toMatrix b b T
  have hmat (j) : P1HOM.actCh Q.cs u (β j) = ∑ i, A i j • β i := by
    calc
      P1HOM.actCh Q.cs u (β j) = cycleLift Q ρ k (T (b j)) :=
        cycleLift_action Q ρ hρ u g hg k (b j)
      _ = ∑ i, A i j • β i := by
        calc
          _ = cycleLift Q ρ k (∑ i, b.repr (T (b j)) i • b i) :=
            congrArg (cycleLift Q ρ k) (b.sum_repr (T (b j))).symm
          _ = _ := by simp only [map_sum, map_smul, β, Function.comp_apply, A, LinearMap.toMatrix_apply]
  have hcap := (CAP43Z.unitProof_CAP43Z Q.B Q.G Q.M Q.cs Q.irr
    (paperColor Q) 1 (by decide) ρ hρ ρ' hρ').1
  have hA := (hcap _ β (fun j => liftCycle Q ρ hρ hk (b j))
    (b.linearIndependent.map' (cycleLift Q ρ k) (LinearMap.ker_eq_bot.mpr (cycleLift_injective Q ρ k)))
    (cycleLift_span Q ρ hρ hk b)).2 u A hmat
  have hcox : P2L2.hC (paperColor Q) = Q.chi.order := HXP4RKZAux.coxeterNumber_swap Q
  rw [LinearMap.trace_eq_matrix_trace ℚ b]
  change A.trace = _
  simpa [hcox] using hA

theorem character : ODDSPH.DJCHAR := by
  classical
  intro Q u g hg φ hφ
  let _ : Nonempty Q.B := Q.irr.1
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := Q.B)).ne'
  obtain ⟨ρ, hρ⟩ := HXP4RKZAux.orderAtOne Q (paperColor Q)
  obtain ⟨ρ', hρ'⟩ := HXP4RKZAux.orderAtOne Q (P1T51B.swapC (paperColor Q))
  obtain ⟨E, hE⟩ := HXP4THIVAux.rationalTop Q k hk
  let T := cpfCycleAction Q u g hg k
  have hconj : E.conj (φ (k+1)) = T := by
    apply LinearMap.ext
    intro z
    apply E.symm.injective
    change E.symm (E (φ (k+1) (E.symm z))) = E.symm (T z)
    rw [LinearEquiv.symm_apply_apply, hE, hE]
    exact hφ (k+1) z (T z) (cycleAction_apply_val Q u g hg k z)
  have hkTrace : LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) = LinearMap.trace ℚ _ (φ (k+1)) :=
    congrArg (fun j => LinearMap.trace ℚ (LCTRO.H (Vt Q) (Xc Q) j) (φ j)) hk
  rw [hkTrace, ← LinearMap.trace_conj' (φ (k+1)) E, hconj]
  have htr := trace_cycles Q ρ ρ' hρ hρ' u g hg hk
  change ((LinearMap.trace ℚ _ (cpfCycleAction Q u g hg k) : ℚ) : ℝ) = _
  rw [htr, det_length Q u]
  push_cast
  change (-1 : ℝ) ^ Q.cs.length u * ((Q.chi.order : ℝ) + 1) ^
      Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs u - LinearMap.id)) =
    (-1 : ℝ) ^ Q.cs.length u * ((Q.chi.order : ℝ) + 1) ^
      ((Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs u - LinearMap.id)) : ℕ) : ℤ)
  rw [zpow_natCast]
  rfl

end
end HXP4DJZAux

theorem P4DJZ.unitProof_P4DJZ : P4DJZ.UNIT_P4DJZ := by
  exact ⟨HXP4DJZAux.character, P4L37F.unitProof_P4L37F HXP4DJZAux.character,
    P4C66.unitProof_P4C66 HXP4DJZAux.character, P4EVH.unitProof_P4EVH HXP4DJZAux.character⟩
