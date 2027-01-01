/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1blc
public import Library.Steps.P1blk

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CAP41R

open F1 F16 FUSS P1OF

open Classical in
/-- Theorem 4.1, the clause `φ_Y = ∑_{X ⊆ Y} B_X reg(X, Y)`, for the full and the positive parking complex. -/
def PROP41R : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W),
    F16.IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
    ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ' →
    ∀ Y : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs Y →
      (((cpfL cs χ m).filter fun S => P1BLC.spanPts S = Y).card : ℤ) =
        ∑ᶠ (X : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs X ∧ X ≤ Y),
          ((P1BLC.blkF cs χ m ρ (fun Z => Z = X)).ncard : ℤ) * (P1FLM.rXY cs X Y : ℤ) ∧
      (((P1T51B.cpfPos cs χ m).filter fun S => P1BLC.spanPts S = Y).card : ℤ) =
        ∑ᶠ (X : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs X ∧ X ≤ Y),
          ((P1BLC.blkP cs χ m ρ' (fun Z => Z = X)).ncard : ℤ) * (P1FLM.rXY cs X Y : ℤ)

/-- Theorem 4.1, the clause `φ_Y = ∑ B_X reg(X, Y)`. -/
def UNIT_CAP41R : Prop := PROP41R

end CAP41R

namespace HXCAP41RAux

open F1 F16 F16.Glue FUSS P1OF P1BLK P1C53B P1BLC
open scoped BigOperators

set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

-- The region bijection and its transport through the half-step are adapted

section Geometry

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "V" => B →₀ ℝ
local notation "Λ" => V × ℕ
local notation "σ" => CoxeterSystem.geometricRepresentation cs

private theorem spanPF (f : Finset Λ) (u : W) :
    spanPts (pf χ f u) = Submodule.span ℝ (Set.range fun a : f => σ u (lamL χ a.1)) := by
  classical
  unfold spanPts
  apply congrArg (Submodule.span ℝ)
  ext x
  constructor
  · intro hx
    obtain ⟨v, hv, rfl⟩ := P1FCP.mem_image_any.1 (Finset.mem_coe.1 hx)
    obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.1 hv
    exact ⟨⟨a, ha⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    exact Finset.mem_coe.2 (P1FCP.mem_image_any.2 ⟨_, P1FCP.mem_image_any.2 ⟨a, a.property, rfl⟩, rfl⟩)

private theorem memFix (w : W) (x : V) : x ∈ PRINTBR.fixSp cs w ↔ σ w x = x := by
  change x ∈ LinearMap.ker (σ w - LinearMap.id) ↔ _
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

end Geometry

section Flats

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "V" => B →₀ ℝ
local notation "Λ" => V × ℕ
local notation "σ" => CoxeterSystem.geometricRepresentation cs

private theorem spanPF_flat (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m)
    {C f : Finset Λ} (hC : IsCl χ m C) (hf : f ⊆ C) (u : W) :
    P2T1.IsFlat cs (spanPts (pf χ f u)) := by
  classical
  let r (a : Λ) := σ u (wallR cs (lamL χ) C a)
  let refl (a : Λ) := rootRefl cs (r a)
  let p (a : Λ) := σ u (lamL χ a)
  let form := F16.CoxeterMatrix.geometricForm M
  have walls (a) (ha : a ∈ C) := P1MIN2.l44_proved B W M cs hir χ m hm C hC a ha
  have hr (a) (ha : a ∈ C) : r a ∈ roots cs :=
    geometricRepresentation_mem_roots cs u (walls a ha).1.1
  have pair (a b : Λ) : form (r a) (p b) = form (wallR cs (lamL χ) C a) (lamL χ b) :=
    geometricForm_geometricRepresentation cs u _ _
  let A := (C \ f).image refl
  refine ⟨A, ?_, ?_⟩
  · intro w hw
    obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.1 hw
    exact F73.RootApi.isReflection_rootRefl cs (hr a (Finset.mem_sdiff.1 ha).1)
  have hli : LinearIndependent ℝ (fun a : C => p a.1) :=
    ((P1L44S.unitProof_P1L44S B W M cs hir χ m hm).1 C hC.1).map' (σ u)
      (LinearMap.ker_eq_bot.mpr (geometricRepresentation_apply_injective cs u))
  have ht : Submodule.span ℝ (Set.range fun a : C => p a.1) = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top, Module.finrank_finsupp_self, finrank_span_eq_card hli, Fintype.card_coe, hC.2]
  let basis := Module.Basis.mk hli ht.ge
  have hb (a : C) : basis a = p a.1 := Module.Basis.mk_apply _ _ a
  have orth (x : V) : x ∈ (⨅ w ∈ A, PRINTBR.fixSp cs w) ↔ ∀ a ∈ C \ f, form (r a) x = 0 := by
    simp only [Submodule.mem_iInf]
    constructor
    · intro h a ha
      exact (F73.RootApi.rootRefl_fix_iff cs (hr a (Finset.mem_sdiff.1 ha).1) x).1
        ((memFix cs _ _).1 (h _ (P1FCP.mem_image_any.2 ⟨a, ha, rfl⟩)))
    · intro h w hw
      obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.1 hw
      exact (memFix cs _ _).2 ((F73.RootApi.rootRefl_fix_iff cs (hr a (Finset.mem_sdiff.1 ha).1) x).2 (h a ha))
  rw [spanPF]
  apply le_antisymm
  · rw [Submodule.span_le, Set.range_subset_iff]
    intro a
    apply (orth _).2
    intro b hbf
    obtain ⟨hbC, hbn⟩ := Finset.mem_sdiff.1 hbf
    rw [pair]
    exact (walls b hbC).2.1 a (hf a.property) (fun e => hbn (e ▸ a.property))
  · intro x hx
    have he : ∑ a : C, basis.repr x a • p a.1 = x := by
      simpa only [hb] using basis.sum_repr x
    have hz (a : C) (ha : a.1 ∉ f) : basis.repr x a = 0 := by
      have h0 := (orth x).1 hx a (Finset.mem_sdiff.2 ⟨a.property, ha⟩)
      rw [← he, map_sum, Finset.sum_eq_single a] at h0
      · rw [map_smul, smul_eq_mul, pair] at h0
        exact (mul_eq_zero.mp h0).resolve_right (walls a a.property).2.2
      · intro b _ hba
        rw [map_smul, pair, (walls a a.property).2.1 b b.property (fun h => hba (Subtype.ext h)), smul_zero]
      · simp
    have hxsum : ∑ a : C, basis.repr x a • p a.1 ∈ Submodule.span ℝ (Set.range fun a : f => p a.1) := by
      apply Submodule.sum_mem
      intro a _
      by_cases ha : a.1 ∈ f
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩)
      · simp [hz a ha]
    exact he ▸ hxsum

end Flats

section BlockSums

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "Space" => Submodule ℝ (B →₀ ℝ)
local notation "Λ" => (B →₀ ℝ) × ℕ
local notation "Face" => Finset (FussVtx B)
local notation "Block" => Finset Face

private theorem spanPts_mono {S T : Face} (h : S ⊆ T) : spanPts S ≤ spanPts T := by
  classical
  unfold spanPts
  apply Submodule.span_mono
  intro x hx
  obtain ⟨v, hv, rfl⟩ := P1FCP.mem_image_any.1 (Finset.mem_coe.1 hx)
  exact Finset.mem_coe.2 (P1FCP.mem_image_any.2 ⟨v, h hv, rfl⟩)

open Classical in
private theorem sumOfBlockRegions (Δ : Finset Face) (Q : Finset Λ → Prop)
    (D : Finset Λ → Finset Λ)
    (included : ∀ C u, Q C → parkBlock cs χ (D C) C u ⊆ Δ)
    (cover : ∀ S ∈ Δ, ∃ C u, Q C ∧ S ∈ parkBlock cs χ (D C) C u)
    (unique : ∀ C C' u u' S, Q C → Q C' → S ∈ parkBlock cs χ (D C) C u →
      S ∈ parkBlock cs χ (D C') C' u' → C = C' ∧ parkBlock cs χ (D C) C u = parkBlock cs χ (D C') C' u')
    (least : ∀ C u, Q C → pf χ (D C) u ∈ parkBlock cs χ (D C) C u ∧
      ∀ S ∈ parkBlock cs χ (D C) C u, pf χ (D C) u ⊆ S)
    (flat : ∀ C u, Q C → P2T1.IsFlat cs (spanPts (pf χ (D C) u)))
    (regions : ∀ C u, Q C → ∀ Y, spanPts (pf χ (D C) u) ≤ Y → P2T1.IsFlat cs Y →
      ((parkBlock cs χ (D C) C u).filter fun S => spanPts S = Y).card = P1FLM.rXY cs (spanPts (pf χ (D C) u)) Y) :
    P1FLM.HTRI cs (fun X => (({S : Block | ∃ C u, Q C ∧ S = parkBlock cs χ (D C) C u ∧
      spanPts (pf χ (D C) u) = X}).ncard : ℤ)) (fun Y => ((Δ.filter (fun S => spanPts S = Y)).card : ℤ)) := by
  classical
  intro Y hY
  dsimp only
  let flats := (HXP1FLMAux.flats_finite cs).toFinset.filter (fun X => X ≤ Y)
  have memFlats (X : Space) : X ∈ flats ↔ P2T1.IsFlat cs X ∧ X ≤ Y := by
    simp [flats]
  let I := Δ.powerset.filter (fun S => ∃ C u, Q C ∧ S = parkBlock cs χ (D C) C u)
  let commonFace (S : Block) : Face :=
    (S.biUnion id).filter (fun a => ∀ f ∈ S, a ∈ f)
  have commonFace_eq {S : Block} {L : Face} (hL : L ∈ S) (hmin : ∀ f ∈ S, L ⊆ f) :
      commonFace S = L := by
    ext a
    simp only [commonFace, Finset.mem_filter, Finset.mem_biUnion, id_eq]
    exact ⟨fun ⟨_, ha⟩ => ha L hL, fun ha => ⟨⟨L, hL, ha⟩, fun f hf => hmin f hf ha⟩⟩
  let key (S : Block) := spanPts (commonFace S)
  let slice (S : Block) := S.filter (fun T => spanPts T = Y)
  have memI (S : Block) : S ∈ I ↔ ∃ C u, Q C ∧ S = parkBlock cs χ (D C) C u := by
    rw [Finset.mem_filter]
    refine ⟨And.right, ?_⟩
    rintro ⟨C, u, hC, rfl⟩
    exact ⟨Finset.mem_powerset.2 (included C u hC), C, u, hC, rfl⟩
  have hkey (C u) (hC : Q C) : key (parkBlock cs χ (D C) C u) = spanPts (pf χ (D C) u) := by
    unfold key
    rw [commonFace_eq (least C u hC).1 (least C u hC).2]
  have disj : (↑I : Set Block).PairwiseDisjoint slice := by
    intro S hS T hT ne
    obtain ⟨C, u, hC, rfl⟩ := (memI S).1 hS
    obtain ⟨C', u', hC', rfl⟩ := (memI T).1 hT
    apply Finset.disjoint_left.2
    intro s hs ht
    exact ne (unique C C' u u' s hC hC' (P1FCP.mem_filter_any.1 hs).1 (P1FCP.mem_filter_any.1 ht).1).2
  have covered : Δ.filter (fun T => spanPts T = Y) = I.biUnion slice := by
    ext T
    rw [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hT, ht⟩
      obtain ⟨C, u, hC, hmem⟩ := cover T hT
      exact ⟨_, (memI _).2 ⟨C, u, hC, rfl⟩, P1FCP.mem_filter_any.2 ⟨hmem, ht⟩⟩
    · rintro ⟨S, hS, hT⟩
      obtain ⟨C, u, hC, rfl⟩ := (memI S).1 hS
      exact ⟨included C u hC (P1FCP.mem_filter_any.1 hT).1, (P1FCP.mem_filter_any.1 hT).2⟩
  let J := I.filter (fun S => key S ≤ Y)
  have each (S : Block) (hS : S ∈ I) : (slice S).card = if key S ≤ Y then P1FLM.rXY cs (key S) Y else 0 := by
    obtain ⟨C, u, hC, rfl⟩ := (memI S).1 hS
    rw [hkey C u hC]
    split_ifs with hy
    · exact regions C u hC Y hy hY
    · apply Finset.card_eq_zero.2
      apply Finset.eq_empty_iff_forall_notMem.2
      intro T ht
      obtain ⟨ht, he⟩ := P1FCP.mem_filter_any.1 ht
      exact hy (he ▸ spanPts_mono ((least C u hC).2 T ht))
  have maps (S : Block) (hS : S ∈ J) : key S ∈ flats := by
    obtain ⟨hI, hle⟩ := Finset.mem_filter.1 hS
    obtain ⟨C, u, hC, rfl⟩ := (memI S).1 hI
    exact (memFlats _).2 ⟨(hkey C u hC).symm ▸ flat C u hC, hle⟩
  have fiber (X : Space) (hX : X ∈ flats) : (↑(J.filter (fun S => key S = X)) : Set Block) =
      {S | ∃ C u, Q C ∧ S = parkBlock cs χ (D C) C u ∧ spanPts (pf χ (D C) u) = X} := by
    ext S
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, memI, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨⟨C, u, hC, rfl⟩, _⟩, hx⟩
      exact ⟨C, u, hC, rfl, (hkey C u hC).symm.trans hx⟩
    · rintro ⟨C, u, hC, rfl, hx⟩
      have h := (hkey C u hC).trans hx
      exact ⟨⟨⟨C, u, hC, rfl⟩, h.symm ▸ ((memFlats _).1 hX).2⟩, h⟩
  rw [covered, Finset.card_biUnion disj]
  have hsum : (∑ S ∈ I, (slice S).card) = ∑ S ∈ J, P1FLM.rXY cs (key S) Y := by
    calc
      _ = ∑ S ∈ I, (if key S ≤ Y then P1FLM.rXY cs (key S) Y else 0) := Finset.sum_congr rfl each
      _ = _ := (Finset.sum_filter ..).symm
  rw [hsum, Nat.cast_sum, finsum_cond_eq_sum_of_cond_iff _ (fun {X} _ => (memFlats X).symm),
    ← Finset.sum_fiberwise_of_maps_to maps (fun S => (P1FLM.rXY cs (key S) Y : ℤ))]
  apply Finset.sum_congr rfl
  intro X hX
  rw [← fiber X hX, Set.ncard_coe_finset]
  calc
    _ = ∑ _ ∈ J.filter (fun S => key S = X), (P1FLM.rXY cs X Y : ℤ) := by
      exact Finset.sum_congr rfl fun S hs => by rw [(Finset.mem_filter.1 hs).2]
    _ = _ := by simp

end BlockSums

section RegionGeometry

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "V" => B →₀ ℝ
local notation "Λ" => V × ℕ
local notation "σ" => CoxeterSystem.geometricRepresentation cs
local notation "β" => F16.CoxeterMatrix.geometricForm M

private theorem memWF {f : Finset Λ} {v : W} :
    v ∈ WF cs χ f ↔ ∀ a ∈ f, σ v (lamL χ a) = lamL χ a := by
  classical
  simp only [WF, P1FCP.mem_filter_any, P1FCP.mem_univ_any, true_and]

private theorem wfMultiply {f : Finset Λ} {v w : W} (hv : v ∈ WF cs χ f) (hw : w ∈ WF cs χ f) :
    v * w ∈ WF cs χ f := (memWF cs χ).2 fun a ha => by
  rw [geometricRepresentation_mul_apply, (memWF cs χ).1 hw a ha, (memWF cs χ).1 hv a ha]

private theorem orientedSheet (hir : IsIrreducible M) (D : Finset Λ) (u : W) (y : V) :
    ∃ v ∈ WF cs χ D, ∀ r ∈ PhiP cs χ D,
      0 ≤ β (σ (u*v) r) y ∧ (β (σ (u*v) r) y = 0 → σ (u*v) r ∈ positiveRoots cs) := by
  classical
  let d := HXP2CFACEAux.pt cs Finset.univ
  have hd := HXP2CFACEAux.pt_InC cs (Finset.univ : Finset B)
  have pos {r : V} (hr : r ∈ positiveRoots cs) : 0 < β r d := by
    apply lt_of_le_of_ne (HXP2CFACEAux.bf_nonneg r d hr.2 hd.nonneg)
    intro h
    have hz := (HXP2CFACEAux.zero_iff hd hr.2).1 h.symm
    exact root_ne_zero cs hr.1 (Finsupp.ext fun i => hz i (Finset.mem_univ _))
  let height (v : W) := β (σ (u*v) d) y
  let G := WF cs χ D
  have oneG : (1 : W) ∈ G := (memWF cs χ).2 fun _ _ => geometricRepresentation_one_apply _ _
  obtain ⟨v₀, h₀, max₀⟩ := Finset.exists_max_image G height ⟨1, oneG⟩
  let A := G.filter fun w => height w = height v₀
  obtain ⟨v, hv, minv⟩ := Finset.exists_min_image A (fun w => cs.length (u*w))
    ⟨v₀, Finset.mem_filter.2 ⟨h₀,rfl⟩⟩
  obtain ⟨hvG, hev⟩ := Finset.mem_filter.1 hv
  refine ⟨v, hvG, ?_⟩
  intro r hr
  let t := rootRefl cs r
  have ht : t ∈ G := (memWF cs χ).2 fun a ha => (F73.RootApi.rootRefl_fix_iff cs hr.1.1 _).2 (hr.2 a ha)
  have hv' : v*t ∈ G := wfMultiply cs χ hvG ht
  have diff : height (v*t) = height v - 2 * β r d * β (σ (u*v) r) y := by
    change β (σ (u * (v * t)) d) y = _
    rw [← mul_assoc, geometricRepresentation_mul_apply, show t = rootRefl cs r from rfl,
      F48.RootApi.rootRefl_apply cs hr.1.1, map_sub, map_smul, map_sub, LinearMap.sub_apply,
      map_smul, LinearMap.smul_apply, smul_eq_mul]
  have lim := (max₀ _ hv').trans_eq hev.symm
  rw [diff] at lim
  refine ⟨by nlinarith [pos hr.1], ?_⟩
  intro hz
  by_contra hn
  have ha : v*t ∈ A := Finset.mem_filter.2 ⟨hv', by rw [diff, hz]; simpa using hev⟩
  have lt := HXFUSS.shorter (F18.CoxFactor.mk B M W cs χ hir) (u*v) hr.1 hn
  exact (not_lt_of_ge (minv _ ha)) (by simpa only [mul_assoc] using lt)

private theorem spanOrth (f : Finset Λ) (z : W) (r : V) :
    spanPts (pf χ f z) ≤ LinearMap.ker (β r) ↔ ∀ a ∈ f, β (σ z⁻¹ r) (lamL χ a) = 0 := by
  rw [spanPF, Submodule.span_le, Set.range_subset_iff]
  change (∀ a : f, β r (σ z (lamL χ a.val)) = 0) ↔ _
  simp only [← HXP2CFACEAux.bf_inv cs, Subtype.forall]

private theorem flatByRoots {X Y : Submodule ℝ V} (hY : P2T1.IsFlat cs Y)
    (h : ∀ r ∈ roots cs, Y ≤ LinearMap.ker (β r) → X ≤ LinearMap.ker (β r)) : X ≤ Y := by
  obtain ⟨A, refl, he⟩ := hY
  intro x hx
  rw [he]
  simp only [Submodule.mem_iInf]
  intro t ht
  obtain ⟨w, i, rfl⟩ := refl t ht
  rw [HXP2CFACEAux.mem_fixSp_conj]
  apply h _ ⟨w, i, rfl⟩ _ hx
  intro y hy
  rw [he] at hy
  simp only [Submodule.mem_iInf] at hy
  exact (HXP2CFACEAux.mem_fixSp_conj cs w i y).1 (hy _ ht)

private theorem sameBaseFace {D : Finset Λ} (u : W) {v : W} (hv : v ∈ WF cs χ D) :
    pf χ D (u*v) = pf χ D u := by
  have he (a : Λ) (ha : a ∈ D) : σ (u*v) (lamL χ a) = σ u (lamL χ a) := by
    rw [geometricRepresentation_mul_apply, (memWF cs χ).1 hv a ha]
  exact Finset.Subset.antisymm
    ((HXP1T51BAux.P1MIN3.pf_sub_iff2 χ D D _ _).2 ⟨subset_refl _, fun a ha => (he a ha).symm⟩)
    ((HXP1T51BAux.P1MIN3.pf_sub_iff2 χ D D _ _).2 ⟨subset_refl _, he⟩)

private theorem wallSupport (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m) {ρ : Λ → ℕ}
    (hρ : IsLabOrd cs χ m ρ) {C f : Finset Λ} (hC : IsCl χ m C)
    (hf : f ⊆ C) (z : W) (y : V)
    (inside : ∀ a ∈ C \ Dset χ m ρ C, 0 ≤ β (σ z (wallR cs (lamL χ) C a)) y)
    (active : ∀ a ∈ C \ Dset χ m ρ C, a ∈ f ↔ β (σ z (wallR cs (lamL χ) C a)) y ≠ 0) :
    ∀ r ∈ PhiP cs χ (Dset χ m ρ C), 0 ≤ β (σ z r) y ∧ (β (σ z r) y = 0 ↔ r ∈ PhiP cs χ f) := by
  classical
  let D := Dset χ m ρ C
  let w := wallR cs (lamL χ) C
  have geom := HXP1T51BAux.P1MIN5.minimal_cluster_data hir χ hm hρ hC (P1F3R.Dset_sub' χ m ρ C)
    (P1F3R.minimal_of_D χ m ρ hρ C D hC (subset_refl _))
  intro r hr
  obtain ⟨c, hc, repr⟩ := geom.2.2.2 r hr
  have wall (a) (ha : a ∈ C) := P1MIN2.l44_proved B W M cs hir χ m hm C hC a ha
  have coeff (a) (ha : a ∈ C \ D) : β r (lamL χ a) = c a * β (w a) (lamL χ a) := by
    rw [repr, map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    apply Finset.sum_eq_single_of_mem a ha
    intro b hb hne
    rw [(wall b (Finset.mem_sdiff.1 hb).1).2.1 a (Finset.mem_sdiff.1 ha).1 hne.symm, mul_zero]
  have eqn : β (σ z r) y = ∑ a ∈ C \ D, c a * β (σ z (w a)) y := by
    rw [repr]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, w, D]
  have hn (a) (ha : a ∈ C \ D) := mul_nonneg (hc a ha) (inside a ha)
  rw [eqn]
  refine ⟨Finset.sum_nonneg hn, ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg hn]
  constructor
  · intro h
    refine ⟨hr.1, ?_⟩
    intro a ha
    by_cases hd : a ∈ D
    · exact hr.2 a hd
    · have hfree := Finset.mem_sdiff.2 ⟨hf ha, hd⟩
      have hz := (mul_eq_zero.mp (h a hfree)).resolve_right ((active a hfree).1 ha)
      rw [coeff a hfree, hz, zero_mul]
  · intro h a ha
    by_cases haf : a ∈ f
    · have hz := h.2 a haf
      rw [coeff a ha] at hz
      rw [(mul_eq_zero.mp hz).resolve_right (wall a (hf haf)).2.2, zero_mul]
    · rw [not_ne_iff.1 (fun hn => haf ((active a ha).2 hn)), mul_zero]

private theorem supportOrth {D f : Finset Λ} (z : W) (y r : V) (hr : r ∈ roots cs)
    (hx : spanPts (pf χ D z) ≤ LinearMap.ker (β r))
    (support : ∀ t ∈ PhiP cs χ D, β (σ z t) y = 0 ↔ t ∈ PhiP cs χ f) :
    spanPts (pf χ f z) ≤ LinearMap.ker (β r) ↔ β r y = 0 := by
  rw [spanOrth]
  let t := σ z⁻¹ r
  have hrt := geometricRepresentation_mem_roots cs z⁻¹ hr
  have hd := (spanOrth cs χ D z r).1 hx
  rcases F73.RootApi.pos_or_neg_mem_positiveRoots cs hrt with hp | hn
  · have q := support t ⟨hp, hd⟩
    rw [show σ z t = r from geometricRepresentation_apply_inv_apply cs z r] at q
    exact ⟨fun h => q.2 ⟨hp, h⟩, fun h => (q.1 h).2⟩
  · have q := support (-t) ⟨hn, fun a ha => by simp only [map_neg, LinearMap.neg_apply, t, hd a ha, neg_zero]⟩
    rw [map_neg, show σ z t = r from geometricRepresentation_apply_inv_apply cs z r,
      map_neg, LinearMap.neg_apply, neg_eq_zero] at q
    constructor
    · intro h
      exact q.2 ⟨hn, fun a ha => by simp only [map_neg, LinearMap.neg_apply, t, h a ha, neg_zero]⟩
    · intro h a ha
      simpa only [map_neg, LinearMap.neg_apply, neg_eq_zero, t] using (q.1 h).2 a ha

private theorem spanFromSupport (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m)
    {D C f : Finset Λ} (hC : IsCl χ m C) (hf : f ⊆ C) (hD : D ⊆ f) (z : W)
    {Y : Submodule ℝ V} (hY : P2T1.IsFlat cs Y) (hbase : spanPts (pf χ D z) ≤ Y) (y : V) (hy : y ∈ Y)
    (generic : ∀ r, P1FLM.CutsXY cs (spanPts (pf χ D z)) Y r → β r y ≠ 0)
    (support : ∀ r ∈ PhiP cs χ D, β (σ z r) y = 0 ↔ r ∈ PhiP cs χ f) :
    spanPts (pf χ f z) = Y := by
  let X := spanPts (pf χ D z)
  let T := spanPts (pf χ f z)
  have hXT : X ≤ T := spanPts_mono ((HXP1T51BAux.P1MIN3.pf_sub_iff2 χ D f z z).2 ⟨hD, fun _ _ => rfl⟩)
  have test (r : V) (hr : r ∈ roots cs) (hx : X ≤ LinearMap.ker (β r)) :
      T ≤ LinearMap.ker (β r) ↔ Y ≤ LinearMap.ker (β r) := by
    have yg : Y ≤ LinearMap.ker (β r) ↔ β r y = 0 :=
      ⟨fun h => h hy, fun h => by
        by_contra hn
        exact generic r ⟨hr, fun x hx' => hx hx', fun hall => hn (fun x hx' => hall x hx')⟩ h⟩
    rw [yg]
    exact supportOrth cs χ z y r hr hx support
  exact le_antisymm (flatByRoots cs hY fun r hr he => (test r hr (hbase.trans he)).2 he)
    (flatByRoots cs (spanPF_flat cs χ hir hm hC hf z) fun r hr he => (test r hr (hXT.trans he)).1 he)

open Classical in
private theorem faceForPoint (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m) {ρ : Λ → ℕ}
    (hρ : IsLabOrd cs χ m ρ) {C : Finset Λ} (hC : IsCl χ m C) (u : W)
    {Y : Submodule ℝ V} (hY : P2T1.IsFlat cs Y) (hle : spanPts (pf χ (Dset χ m ρ C) u) ≤ Y)
    (y : V) (hy : y ∈ Y) (hgen : ∀ r, P1FLM.CutsXY cs (spanPts (pf χ (Dset χ m ρ C) u)) Y r → β r y ≠ 0) :
    let D := Dset χ m ρ C
    ∃ (f : Finset Λ) (v : W), D ⊆ f ∧ f ⊆ C ∧ v ∈ WF cs χ D ∧ spanPts (pf χ f (u*v)) = Y ∧
      ∀ r ∈ PhiP cs χ D, 0 ≤ β (σ (u*v) r) y ∧ (β (σ (u*v) r) y = 0 → σ (u*v) r ∈ positiveRoots cs) := by
  classical
  let D := Dset χ m ρ C
  obtain ⟨v, hv, oriented⟩ := orientedSheet cs χ hir D u y
  let z := u*v
  let w := wallR cs (lamL χ) C
  let f := C.filter fun a => a ∈ D ∨ β (σ z (w a)) y ≠ 0
  have subD := P1F3R.Dset_sub' χ m ρ C
  have sub : D ⊆ f := fun a ha => Finset.mem_filter.2 ⟨subD ha, Or.inl ha⟩
  have subC : f ⊆ C := Finset.filter_subset _ _
  have walls := (HXP1T51BAux.P1MIN5.minimal_cluster_data hir χ hm hρ hC subD
    (P1F3R.minimal_of_D χ m ρ hρ C D hC (subset_refl _))).2.2.1
  have support := wallSupport cs χ hir hm hρ hC subC z y
    (fun a ha => (oriented _ (walls a ha)).1) (fun a ha => by
      have h : a ∈ C ∧ a ∉ D := Finset.mem_sdiff.1 ha
      simp only [f, Finset.mem_filter, h.1, h.2, false_or, true_and, w])
  refine ⟨f, v, sub, subC, hv, ?_, oriented⟩
  apply spanFromSupport cs χ hir hm hC subC sub z hY _ y hy _ (fun r hr => (support r hr).2)
  · rwa [show z = u*v from rfl, sameBaseFace cs χ u hv]
  · rwa [show z = u*v from rfl, sameBaseFace cs χ u hv]

private theorem pointForFace (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m) {ρ : Λ → ℕ}
    (hρ : IsLabOrd cs χ m ρ) {C f : Finset Λ} (hC : IsCl χ m C) (hf : f ⊆ C)
    (z : W) (pos : ∀ r ∈ PhiP cs χ f, σ z r ∈ positiveRoots cs) :
    let D := Dset χ m ρ C
    let Y := spanPts (pf χ f z)
    ∃ y ∈ Y, (∀ r, P1FLM.CutsXY cs (spanPts (pf χ D z)) Y r → β r y ≠ 0) ∧
      ∀ r ∈ PhiP cs χ D, 0 ≤ β (σ z r) y ∧ (β (σ z r) y = 0 → σ z r ∈ positiveRoots cs) := by
  classical
  let w := wallR cs (lamL χ) C
  let y := ∑ a ∈ f, (β (w a) (lamL χ a))⁻¹ • σ z (lamL χ a)
  have wall (a) (ha : a ∈ C) := P1MIN2.l44_proved B W M cs hir χ m hm C hC a ha
  have value (a : Λ) (ha : a ∈ C) : β (σ z (w a)) y = if a ∈ f then 1 else 0 := by
    simp only [y, map_sum, map_smul, smul_eq_mul, geometricForm_geometricRepresentation]
    have off (b : Λ) (hb : b ∈ f) (hn : b ≠ a) : (β (w b) (lamL χ b))⁻¹ * β (w a) (lamL χ b) = 0 := by
      rw [(wall a ha).2.1 b (hf hb) hn, mul_zero]
    split_ifs with h
    · rw [Finset.sum_eq_single_of_mem a h off, inv_mul_cancel₀ (wall a ha).2.2]
    · exact Finset.sum_eq_zero (fun b hb => off b hb (fun eq => h (eq ▸ hb)))
  have support := wallSupport cs χ hir hm hρ hC hf z y
    (fun a ha => by rw [value a (Finset.mem_sdiff.1 ha).1]; split <;> norm_num)
    (fun a ha => by rw [value a (Finset.mem_sdiff.1 ha).1]; by_cases h : a ∈ f <;> simp [h])
  refine ⟨y, ?_, ?_, fun r hr => ⟨(support r hr).1, fun he => pos r ((support r hr).2.1 he)⟩⟩
  · rw [spanPF]
    apply Submodule.sum_mem
    intro a ha
    exact Submodule.smul_mem _ _ (Submodule.subset_span (s := Set.range fun i : f => σ z (lamL χ i.val))
      (Set.mem_range_self (⟨a,ha⟩ : f)))
  · intro r hr he
    have ht := (supportOrth cs χ z y r hr.1 (fun x hx => hr.2.1 x hx) (fun t ht => (support t ht).2)).2 he
    exact hr.2.2 fun x hx => ht hx

private theorem sheetCriterion {D : Finset Λ} (z : W) (y r : V) (hr : r ∈ roots cs)
    (hx : spanPts (pf χ D z) ≤ LinearMap.ker (β r))
    (orient : ∀ t ∈ PhiP cs χ D, 0 ≤ β (σ z t) y ∧ (β (σ z t) y = 0 → σ z t ∈ positiveRoots cs)) :
    σ z⁻¹ r ∈ positiveRoots cs ↔ 0 < β r y ∨ β r y = 0 ∧ r ∈ positiveRoots cs := by
  have hd := (spanOrth cs χ D z r).1 hx
  have trim (s : V) (hs : s ∈ positiveRoots cs) (hn : -s ∈ positiveRoots cs) : False :=
    root_ne_zero cs hs.1 (Finsupp.ext fun i => le_antisymm (by simpa using hn.2 i) (hs.2 i))
  constructor
  · intro hp
    have hh := orient _ ⟨hp, hd⟩
    rw [geometricRepresentation_apply_inv_apply] at hh
    rcases eq_or_lt_of_le hh.1 with e | h
    · exact Or.inr ⟨e.symm, hh.2 e.symm⟩
    · exact Or.inl h
  · intro h
    by_contra hp
    have hn := (F73.RootApi.pos_or_neg_mem_positiveRoots cs (geometricRepresentation_mem_roots cs z⁻¹ hr)).resolve_left hp
    have hh := orient _ ⟨hn, fun a ha => by rw [map_neg, LinearMap.neg_apply, hd a ha, neg_zero]⟩
    rw [map_neg, geometricRepresentation_apply_inv_apply, map_neg, LinearMap.neg_apply] at hh
    rcases h with h | ⟨e,h⟩
    · linarith [hh.1]
    · exact trim r h (hh.2 (by rw [e, neg_zero]))

private theorem sheetEquality (hir : IsIrreducible M) {D : Finset Λ} {z z' : W}
    (he : pf χ D z = pf χ D z')
    (hpos : ∀ r ∈ roots cs, spanPts (pf χ D z') ≤ LinearMap.ker (β r) →
      (σ z⁻¹ r ∈ positiveRoots cs ↔ σ z'⁻¹ r ∈ positiveRoots cs)) : z = z' := by
  let g := z⁻¹*z'
  have points := ((HXP1T51BAux.P1MIN3.pf_sub_iff2 χ D D z z').1 he.subset).2
  have fix (a) (ha : a ∈ D) : σ g (lamL χ a) = lamL χ a := by
    rw [show g = z⁻¹*z' from rfl, geometricRepresentation_mul_apply, points a ha,
      geometricRepresentation_inv_apply_apply]
  have preserve (r) (hr : r ∈ PhiP cs χ D) : σ g r ∈ positiveRoots cs := by
    rw [show g = z⁻¹*z' from rfl, geometricRepresentation_mul_apply]
    apply (hpos _ (geometricRepresentation_mem_roots cs z' hr.1.1) ((spanOrth cs χ D z' _).2 (by
      simpa only [geometricRepresentation_inv_apply_apply] using hr.2))).2
    simpa only [geometricRepresentation_inv_apply_apply] using hr.1
  have cmp := HXFUSS.coset_min (F18.CoxFactor.mk B M W cs χ hir) (lamL χ '' (↑D : Set Λ)) g
    (fun r hr hp => preserve r ⟨hp, fun a ha => hr.2 _ ⟨a,ha,rfl⟩⟩) 1 (by
      rintro _ ⟨a,ha,rfl⟩
      change σ 1 (lamL χ a) = σ g (lamL χ a)
      rw [geometricRepresentation_one_apply, fix a ha])
  rcases cmp with e | lt
  · exact (inv_mul_eq_one.mp e.symm)
  · simp at lt

private theorem labelsOfSpan (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m) {C f f' : Finset Λ}
    (hC : IsCl χ m C) (hf : f ⊆ C) (hf' : f' ⊆ C) (z : W)
    (he : spanPts (pf χ f z) = spanPts (pf χ f' z)) : f = f' := by
  have incl (I J : Finset Λ) (hi : I ⊆ C) (hj : J ⊆ C)
      (eq : spanPts (pf χ I z) = spanPts (pf χ J z)) : I ⊆ J := by
    intro a ha
    by_contra hn
    let t := wallR cs (lamL χ) C a
    have wall := P1MIN2.l44_proved B W M cs hir χ m hm C hC a (hi ha)
    have hz : spanPts (pf χ J z) ≤ LinearMap.ker (β (σ z t)) := (spanOrth cs χ J z _).2 (by
      intro b hb
      rw [geometricRepresentation_inv_apply_apply]
      exact wall.2.1 b (hj hb) (fun e => hn (e ▸ hb)))
    rw [← eq] at hz
    have q := (spanOrth cs χ I z _).1 hz a ha
    rw [geometricRepresentation_inv_apply_apply] at q
    exact wall.2.2 q
  exact Finset.Subset.antisymm (incl _ _ hf hf' he) (incl _ _ hf' hf he.symm)

open Classical in
private theorem blockRegionCard (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m) {ρ : Λ → ℕ}
    (hρ : IsLabOrd cs χ m ρ) {C : Finset Λ} (hC : IsCl χ m C) (u : W)
    {Y : Submodule ℝ V} (hY : P2T1.IsFlat cs Y) (hle : spanPts (pf χ (Dset χ m ρ C) u) ≤ Y) :
    let D := Dset χ m ρ C
    ((parkBlock cs χ D C u).filter fun S => spanPts S = Y).card = P1FLM.rXY cs (spanPts (pf χ D u)) Y := by
  classical
  let D := Dset χ m ρ C
  let X := spanPts (pf χ D u)
  let A := (parkBlock cs χ D C u).filter fun S => spanPts S = Y
  let R := P1FLM.regionSignsXY cs X Y
  let code (z : W) (r : V) : SignType := if P1FLM.CutsXY cs X Y r then
    if σ z⁻¹ r ∈ positiveRoots cs then 1 else -1 else 0
  let tie (z : W) := ∀ r ∈ roots cs, Y ≤ LinearMap.ker (β r) →
    (σ z⁻¹ r ∈ positiveRoots cs ↔ r ∈ positiveRoots cs)
  have encode (z : W) (base : pf χ D z = pf χ D u) (y : V) (hy : y ∈ Y)
      (gen : ∀ r, P1FLM.CutsXY cs X Y r → β r y ≠ 0)
      (ori : ∀ t ∈ PhiP cs χ D, 0 ≤ β (σ z t) y ∧ (β (σ z t) y = 0 → σ z t ∈ positiveRoots cs)) :
      tie z ∧ ∀ r, code z r = if P1FLM.CutsXY cs X Y r then SignType.sign (β r y) else 0 := by
    have crit (r : V) (hr : r ∈ roots cs) (hx : X ≤ LinearMap.ker (β r)) :=
      sheetCriterion cs χ z y r hr (by rwa [base]) ori
    constructor
    · intro r hr hh
      have zero : β r y = 0 := hh hy
      simpa only [zero, lt_irrefl, true_and, false_or] using crit r hr (hle.trans hh)
    · intro r
      by_cases hc : P1FLM.CutsXY cs X Y r
      · have he := crit r hc.1 (fun x hx => hc.2.1 x hx)
        have ne := gen r hc
        simp only [ne, false_and, or_false] at he
        rcases lt_or_gt_of_ne ne with hn | hp
        · have hpos : ¬ σ z⁻¹ r ∈ positiveRoots cs := fun h => (not_lt_of_ge hn.le) (he.1 h)
          simp [code, hc, hpos, sign_neg hn]
        · simp [code, hc, he.2 hp, sign_pos hp]
      · simp [code, hc]
  have dataForFace (S : Finset (FussVtx B)) (hs : S ∈ A) :
      ∃ (f : Finset Λ) (z : W), f ⊆ C ∧ pf χ D z = pf χ D u ∧ pf χ f z = S ∧ tie z ∧ code z ∈ R := by
    obtain ⟨hs, hspan⟩ := Finset.mem_filter.1 hs
    obtain ⟨⟨f,v⟩, hfv, he⟩ := P1FCP.mem_image_any.1 hs
    obtain ⟨hf, hv⟩ := Finset.mem_product.1 hfv
    obtain ⟨hf,hD⟩ := P1FCP.mem_filter_any.1 hf
    have sub : f ⊆ C := Finset.mem_powerset.1 hf
    obtain ⟨w,hw,hwpos⟩ := orientedSheet cs χ hir f (u*v) 0
    let z := (u*v)*w
    have base : pf χ D z = pf χ D u := by
      have hwD : w ∈ WF cs χ D := (memWF cs χ).2 fun a ha => (memWF cs χ).1 hw a (hD ha)
      exact (sameBaseFace cs χ (u*v) hwD).trans (sameBaseFace cs χ u hv)
    have face : pf χ f z = S := (sameBaseFace cs χ (u*v) hw).trans he
    obtain ⟨y, hy, gen, ori⟩ := pointForFace cs χ hir hm hρ hC sub z
      (fun r hr => (hwpos r hr).2 (map_zero _))
    have spanEq := (congrArg spanPts face).trans hspan
    rw [spanEq] at hy gen
    rw [base] at gen
    obtain ⟨hz,hcode⟩ := encode z base y hy gen ori
    exact ⟨f, z, sub, base, face, hz, y, hy, gen, hcode⟩
  choose f z hsub hbase hface htie hregion using dataForFace
  have sameFace (S : Finset (FussVtx B)) (hs : S ∈ A) (f' : Finset Λ) (z' : W)
      (hS : pf χ f' z' = S) (ht : tie z') : z S hs = z' := by
    have eq := (hface S hs).trans hS.symm
    have lab : f S hs = f' := Finset.Subset.antisymm
      (((HXP1T51BAux.P1MIN3.pf_sub_iff2 χ _ _ _ _).1 eq.subset).1)
      (((HXP1T51BAux.P1MIN3.pf_sub_iff2 χ _ _ _ _).1 eq.symm.subset).1)
    subst f'
    refine sheetEquality cs χ hir eq (fun r hr hx => ?_)
    rw [hS, (Finset.mem_filter.1 hs).2] at hx
    exact (htie S hs r hr hx).trans (ht r hr hx).symm
  change A.card = R.ncard
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun S hs => code (z S hs)) (fun S hs => hregion S hs)
  · intro S T hs ht hc
    have sheets : z S hs = z T ht := by
      refine sheetEquality cs χ hir ((hbase S hs).trans (hbase T ht).symm) (fun r hr hx => ?_)
      rw [hbase T ht] at hx
      by_cases cut : P1FLM.CutsXY cs X Y r
      · have one (w : W) : code w r = 1 ↔ σ w⁻¹ r ∈ positiveRoots cs := by
          by_cases h : σ w⁻¹ r ∈ positiveRoots cs <;> simp [code, cut, h]
        rw [← one, ← one, congrFun hc r]
      · have hy : Y ≤ LinearMap.ker (β r) := by
          by_contra hn
          exact cut ⟨hr, fun x hx' => hx hx', fun h => hn (fun x hx' => h x hx')⟩
        exact (htie S hs r hr hy).trans (htie T ht r hr hy).symm
    have spans : spanPts (pf χ (f S hs) (z S hs)) = spanPts (pf χ (f T ht) (z S hs)) := by
      rw [hface S hs, sheets, hface T ht, (Finset.mem_filter.1 hs).2, (Finset.mem_filter.1 ht).2]
    have labels := labelsOfSpan cs χ hir hm hC (hsub S hs) (hsub T ht) _ spans
    rw [← hface S hs, ← hface T ht, labels, sheets]
  · intro s hs
    obtain ⟨y,hy,gen,hcode⟩ := hs
    obtain ⟨f', v, hd, hfc, hv, hspan, ori⟩ := faceForPoint cs χ hir hm hρ hC u hY hle y hy gen
    let S := pf χ f' (u*v)
    have mem : S ∈ A := Finset.mem_filter.2 ⟨P1FCP.mem_image_any.2
      ⟨(f',v), Finset.mem_product.2 ⟨P1FCP.mem_filter_any.2 ⟨Finset.mem_powerset.2 hfc, hd⟩,hv⟩,rfl⟩, hspan⟩
    obtain ⟨tie', eq⟩ := encode (u*v) (sameBaseFace cs χ u hv) y hy gen ori
    refine ⟨S, mem, ?_⟩
    rw [sameFace S mem f' (u*v) rfl tie']
    exact funext fun r => (eq r).trans (hcode r).symm

end RegionGeometry

section PositiveTransport

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "Space" => Submodule ℝ (B →₀ ℝ)
local notation "Λ" => (B →₀ ℝ) × ℕ
local notation "Face" => Finset (FussVtx B)
local notation "Block" => Finset Face
local notation "σ" => CoxeterSystem.geometricRepresentation cs

private theorem dposSubset (m : ℕ) (ρ : Λ → ℕ) (C : Finset Λ) : Dpos χ m ρ C ⊆ C :=
  fun _ ha => (P1FCP.mem_filter_any.1 ha).1

open Classical in
private theorem positiveSpan {m : ℕ} (f : Finset Λ) (hp : ∀ a ∈ f, a.1 ∈ positiveRoots cs) (z : W) :
    spanPts (pf χ f z) = spanPts (pf (P1T51B.swapC χ) (f.image (P1T51B.H χ m)) (z * χ.prod false)) := by
  classical
  let H := P1T51B.H χ m
  let ψ := P1T51B.swapC χ
  let k := χ.prod false
  have point (a : Λ) (ha : a ∈ f) :
      σ (z * k) (lamL ψ (H a)) = σ z (lamL χ a) ∨
      σ (z * k) (lamL ψ (H a)) = -σ z (lamL χ a) := by
    have cancel (v : B →₀ ℝ) : σ (z * k) (σ k v) = σ z v := by
      rw [← geometricRepresentation_mul_apply, mul_assoc, HXP1T51BAux.Half.prod_mul_self, mul_one]
    rcases HXP1T51BAux.positive_halfStep χ (m := m) (hp a ha) with he | he
    · exact Or.inl (by rw [show lamL ψ (H a) = σ k (lamL χ a) from he, cancel])
    · exact Or.inr (by rw [show lamL ψ (H a) = -σ k (lamL χ a) from he, map_neg, cancel])
  rw [spanPF, spanPF]
  apply le_antisymm
  · rw [Submodule.span_le, Set.range_subset_iff]
    intro a
    have b : H a.1 ∈ f.image H := Finset.mem_image_of_mem _ a.property
    have h := Submodule.subset_span (R := ℝ) (s := Set.range (fun i : f.image H => σ (z*k) (lamL ψ i.1)))
      (Set.mem_range_self (⟨H a.1, b⟩ : f.image H))
    change σ (z*k) (lamL ψ (H a.1)) ∈ _ at h
    rcases point a a.property with he | he
    · rwa [he] at h
    · rw [he] at h
      exact (Submodule.neg_mem_iff _).1 h
  · rw [Submodule.span_le, Set.range_subset_iff]
    intro b
    obtain ⟨a, ha, he⟩ := Finset.mem_image.1 b.property
    have h := Submodule.subset_span (R := ℝ) (s := Set.range (fun i : f => σ z (lamL χ i.1)))
      (Set.mem_range_self (⟨a, ha⟩ : f))
    change σ (z*k) (lamL ψ b.val) ∈ _
    rw [← he]
    rcases point a ha with eq | eq
    · rw [eq]; exact h
    · rw [eq]; exact Submodule.neg_mem _ h

open Classical in
private theorem equicardSlices {ι α γ : Type} [DecidableEq α] [DecidableEq γ] (A : Finset ι) (g : ι → α) (h : ι → γ)
    (P : α → Prop) (Q : γ → Prop) (agree : ∀ i ∈ A, P (g i) ↔ Q (h i))
    (kernel : ∀ i ∈ A, ∀ j ∈ A, g i = g j ↔ h i = h j) :
    ((A.image g).filter P).card = ((A.image h).filter Q).card := by
  classical
  let I := A.filter fun p => P (g p)
  have filterEq : A.filter (fun p => Q (h p)) = I := Finset.filter_congr fun p hp => (agree p hp).symm
  rw [Finset.filter_image, Finset.filter_image, filterEq]
  change (I.image g).card = (I.image h).card
  choose rep hrep hval using fun x : I.image g => Finset.mem_image.1 x.property
  have hA (x : I.image g) := (Finset.mem_filter.1 (hrep x)).1
  apply Finset.card_bij (fun x hx => h (rep ⟨x, hx⟩))
  · intro x hx
    exact Finset.mem_image_of_mem h (hrep ⟨x, hx⟩)
  · intro x hx y hy he
    exact (hval ⟨x, hx⟩).symm.trans (((kernel _ (hA ⟨x,hx⟩) _ (hA ⟨y,hy⟩)).2 he).trans (hval ⟨y, hy⟩))
  · intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
    have hx := Finset.mem_image_of_mem g hp
    exact ⟨g p, hx, (kernel _ (hA ⟨_,hx⟩) p (Finset.mem_filter.1 hp).1).1 (hval ⟨_, hx⟩)⟩

set_option maxHeartbeats 1100000 in
open Classical in
private theorem positiveRegionTransfer (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m) (ρ : Λ → ℕ)
    (hρ : IsLabOrd cs (P1T51B.swapC χ) m ρ) (C : Finset Λ) (u : W)
    (hC : IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) (Y : Space) :
    let H := P1T51B.H χ m
    let ψ := P1T51B.swapC χ
    let C' := C.image H
    let D := Dpos χ m ρ C
    let D' := Dset ψ m ρ C'
    spanPts (pf χ D u) = spanPts (pf ψ D' (u * χ.prod false)) ∧
    ((parkBlock cs χ D C u).filter fun s => spanPts s = Y).card =
      ((parkBlock cs ψ D' C' (u * χ.prod false)).filter fun s => spanPts s = Y).card := by
  classical
  dsimp only
  let H := P1T51B.H χ m
  let ψ := P1T51B.swapC χ
  let D := Dpos χ m ρ C
  let k := χ.prod false
  have hL := HXP1T51BAux.P1MIN3.cl_sub_labels hC.1
  have hD : D ⊆ C := dposSubset cs χ m ρ C
  have imgD : D.image H = Dset ψ m ρ (C.image H) := by
    have im : ∀ {d d' : DecidableEq Λ}, @Finset.image _ _ d H C = @Finset.image _ _ d' H C :=
      fun {d d'} => by cases Subsingleton.elim d d'; rfl
    have memD (a : Λ) : a ∈ D ↔ a ∈ C ∧ H a ∈ Dset ψ m ρ (C.image H) := by
      unfold D Dpos
      rw [P1FCP.mem_filter_any]
      exact and_congr_right fun _ => Iff.of_eq (congrArg (fun A => H a ∈ Dset ψ m ρ A) im)
    ext b
    constructor
    · intro hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      exact ((memD a).1 ha).2
    · intro hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (P1F3R.Dset_sub' ψ m ρ (C.image H) hb)
      exact Finset.mem_image.2 ⟨a, (memD a).2 ⟨ha, hb⟩, rfl⟩
  constructor
  · exact (positiveSpan cs χ (m := m) D (fun a ha => hC.2 a (hD ha)) u).trans
      (congrArg (fun f => spanPts (pf ψ f (u*k))) imgD)
  let A := (C.powerset.filter fun f => D ⊆ f) ×ˢ WF cs χ D
  let g (p : Finset Λ × W) := pf χ p.1 (u * p.2)
  let g' (p : Finset Λ × W) := pf ψ (p.1.image H) (u * p.2 * k)
  have full : parkBlock cs χ D C u = A.image g := by
    ext s
    simp only [parkBlock, A, g, P1FCP.mem_image_any, Finset.mem_product, P1FCP.mem_filter_any]
  have exchanged : parkBlock cs ψ (Dset ψ m ρ (C.image H)) (C.image H) (u*k) = A.image g' := by
    refine ((P1BLK.unitProof_P1BLK.2.2 B W M cs hir χ m hm ρ hρ).2.1 C u hC).symm.trans ?_
    ext s
    simp only [A, g', D, k, ψ, H, P1FCP.mem_image_any, Finset.mem_product, P1FCP.mem_filter_any]
  have sub (p) (hp : p ∈ A) : p.1 ⊆ C :=
    Finset.mem_powerset.1 (P1FCP.mem_filter_any.1 (Finset.mem_product.1 hp).1).1
  have hs (p) (hp : p ∈ A) : spanPts (g p) = spanPts (g' p) :=
    positiveSpan cs χ (m := m) p.1 (fun a ha => hC.2 a (sub p hp ha)) _
  apply (congrArg (fun S : Block => (S.filter fun s => spanPts s = Y).card) full).trans
  apply Eq.trans _ (congrArg (fun S : Block => (S.filter fun s => spanPts s = Y).card) exchanged.symm)
  apply equicardSlices A g g' (fun s => spanPts s = Y) (fun s => spanPts s = Y)
  · exact fun p hp => by rw [hs p hp]
  · intro p hp q hq
    have incl (i j : Finset Λ × W) (hi : i ∈ A) (hj : j ∈ A) : g i ⊆ g j ↔ g' i ⊆ g' j :=
      HXP1T51BAux.transported_subset χ hm ((sub i hi).trans hL) ((sub j hj).trans hL)
        (fun a ha => hC.2 a (sub i hi ha)) _ _
    exact ⟨fun h => Finset.Subset.antisymm ((incl p q hp hq).1 h.subset) ((incl q p hq hp).1 h.symm.subset),
      fun h => Finset.Subset.antisymm ((incl p q hp hq).2 h.subset) ((incl q p hq hp).2 h.symm.subset)⟩

end PositiveTransport

section Complexes

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "Space" => Submodule ℝ (B →₀ ℝ)
local notation "Λ" => (B →₀ ℝ) × ℕ

open Classical in
theorem fullFaceCount (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m)
    {ρ : Λ → ℕ} (hρ : IsLabOrd cs χ m ρ) :
    P1FLM.HTRI cs (fun X => ((blkF cs χ m ρ (fun Z => Z = X)).ncard : ℤ))
      (fun Y : Space => (((cpfL cs χ m).filter (fun S => spanPts S = Y)).card : ℤ)) := by
  classical
  obtain ⟨included, cover, unique, _, _, least, _, _, _, _⟩ :=
    P1BLK.unitProof_P1BLK.2.1 B W M cs hir χ m hm ρ hρ
  exact sumOfBlockRegions cs χ _ (IsCl χ m) (Dset χ m ρ) included cover unique least
    (fun C u hC => spanPF_flat cs χ hir hm hC (P1F3R.Dset_sub' χ m ρ C) u)
    (fun _ u hC _ hle hY => blockRegionCard cs χ hir hm hρ hC u hY hle)

open Classical in
theorem positiveFaceCount (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m)
    {ρ : Λ → ℕ} (hρ : IsLabOrd cs (P1T51B.swapC χ) m ρ) :
    P1FLM.HTRI cs (fun X => ((blkP cs χ m ρ (fun Z => Z = X)).ncard : ℤ))
      (fun Y : Space => (((P1T51B.cpfPos cs χ m).filter (fun S => spanPts S = Y)).card : ℤ)) := by
  classical
  let Q (C : Finset Λ) := IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs
  obtain ⟨_, _, included, cover, unique, _, _, least, _, _, _, _⟩ :=
    P1BLK.unitProof_P1BLK.2.2 B W M cs hir χ m hm ρ hρ
  refine sumOfBlockRegions cs χ _ Q (Dpos χ m ρ) included cover unique least
    (fun C u hC => spanPF_flat cs χ hir hm hC.1 (dposSubset cs χ m ρ C) u) ?_
  intro C u hC Y hle hY
  obtain ⟨base, card⟩ := positiveRegionTransfer cs χ hir hm ρ hρ C u hC Y
  rw [card, base]
  have hC' := (HXP1T51BAux.halfStep_cluster_iff χ hm
    (HXP1T51BAux.P1MIN3.cl_sub_labels hC.1)).2 hC.1
  exact blockRegionCard cs (P1T51B.swapC χ) hir hm hρ hC' (u * χ.prod false) hY (base ▸ hle)

end Complexes

end HXCAP41RAux

theorem CAP41R.unitProof_CAP41R : CAP41R.UNIT_CAP41R := by
  classical
  intro B W _ _ M _ _ _ cs hir χ m hm ρ hρ ρ' hρ' Y hY
  exact ⟨HXCAP41RAux.fullFaceCount cs χ hir hm hρ Y hY,
    HXCAP41RAux.positiveFaceCount cs χ hir hm hρ' Y hY⟩
