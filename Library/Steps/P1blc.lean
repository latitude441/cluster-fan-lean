/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1blk
public import Library.Steps.P1flm
public import Library.StepsTwo.P2wfr
public import Library.StepsTwo.P2l6bn

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1BLC

open F1 F16 FUSS P1OF

open Classical in
/-- The span of the points of a parking face. -/
noncomputable def spanPts {B : Type} (S : Finset (FussVtx B)) : Submodule ℝ (B →₀ ℝ) :=
  Submodule.span ℝ ((S.image FussVtx.pt : Finset (B →₀ ℝ)) : Set (B →₀ ℝ))

/-- The blocks `B(C, uG)` of the full complex (`C` an m-cluster, `u ∈ W`, `D = D(C)`) whose base flat (the span of the points of the
least face `[D, u]`) satisfies `P`. -/
def blkF {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (P : Submodule ℝ (B →₀ ℝ) → Prop) : Set (Finset (Finset (FussVtx B))) :=
  {S | ∃ (C : Finset ((B →₀ ℝ) × ℕ)) (u : W), IsCl χ m C ∧ S = P1BLK.parkBlock cs χ (Dset χ m ρ C) C u ∧
    P (spanPts (pf χ (Dset χ m ρ C) u))}

/-- The blocks of the positive complex (`C` a positive m-cluster, `D = H⁻¹ D'(HC)`) whose base flat satisfies `P`. -/
def blkP {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (m : ℕ) (ρ' : (B →₀ ℝ) × ℕ → ℕ) (P : Submodule ℝ (B →₀ ℝ) → Prop) : Set (Finset (Finset (FussVtx B))) :=
  {S | ∃ (C : Finset ((B →₀ ℝ) × ℕ)) (u : W), (IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) ∧
    S = P1BLK.parkBlock cs χ (P1BLK.Dpos χ m ρ' C) C u ∧ P (spanPts (pf χ (P1BLK.Dpos χ m ρ' C) u))}

/-- `V^Γ`: the common fixed space of the elements of `Γ`. -/
noncomputable def fixGam {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (Γ : Subgroup W) :
    Submodule ℝ (B →₀ ℝ) :=
  ⨅ g : Γ, LinearMap.ker (CoxeterSystem.geometricRepresentation cs (g : W) - LinearMap.id)

open Classical in
/-- The block `S` (a set of faces) is fixed by every element of `Γ` under the vertex action `(a, y) ↦ (a, g y)`. -/
def FixedBy {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (Γ : Subgroup W)
    (S : Finset (Finset (FussVtx B))) : Prop :=
  ∀ g ∈ Γ, S.image (fun T => T.image (P1BLK.actVtx cs g)) = S

/-- **Theorem 5.3 for the actual blocks**: the number of blocks with base flat `X` is `χ(A^X, mh + 1)` (full) and `χ(A^X, mh - 1)`
(positive). -/
def THM53D : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W),
    F16.IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
    ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ' →
    ∀ μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ, P2T1.IsMobius cs μ →
    ∀ X : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs X →
      ((blkF cs χ m ρ (fun Y => Y = X)).ncard : ℤ) = P2T1.chiX cs μ X ((m : ℤ) * (P2L2.hC χ : ℤ) + 1) ∧
      ((blkP cs χ m ρ' (fun Y => Y = X)).ncard : ℤ) = P2T1.chiX cs μ X ((m : ℤ) * (P2L2.hC χ : ℤ) - 1)

/-- **Proposition 5.6 (local counts)**, both complexes. -/
def LOC56 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W),
    F16.IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
    ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ' →
      -- (1) the blocks whose base flat lies in Y
      (∀ Y : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs Y →
        ((blkF cs χ m ρ (fun X => X ≤ Y)).ncard : ℤ) = ((m : ℤ) * (P2L2.hC χ : ℤ) + 1) ^ Module.finrank ℝ Y ∧
        ((blkP cs χ m ρ' (fun X => X ≤ Y)).ncard : ℤ) = ((m : ℤ) * (P2L2.hC χ : ℤ) - 1) ^ Module.finrank ℝ Y) ∧
      -- (2) V^Γ is a flat; the blocks fixed by every element of Γ
      (∀ Γ : Subgroup W, P2T1.IsFlat cs (fixGam cs Γ) ∧
        (({S | S ∈ blkF cs χ m ρ (fun _ => True) ∧ FixedBy cs Γ S}).ncard : ℤ) =
          ((m : ℤ) * (P2L2.hC χ : ℤ) + 1) ^ Module.finrank ℝ (fixGam cs Γ) ∧
        (({S | S ∈ blkP cs χ m ρ' (fun _ => True) ∧ FixedBy cs Γ S}).ncard : ℤ) =
          ((m : ℤ) * (P2L2.hC χ : ℤ) - 1) ^ Module.finrank ℝ (fixGam cs Γ))

open Classical in
/-- **Corollary 5.8, the W-set and the counts**, both complexes. -/
def PARK58 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W),
    F16.IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
    ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ' →
      -- B = ∐_C W/W_{D(C)} (full complex)
      (∃ φ : (Σ C : {C : Finset ((B →₀ ℝ) × ℕ) // IsCl χ m C},
          W ⧸ Subgroup.closure ((P1C53B.WF cs χ (Dset χ m ρ C.1) : Finset W) : Set W)) → Finset (Finset (FussVtx B)),
        Function.Injective φ ∧ Set.range φ = blkF cs χ m ρ (fun _ => True) ∧
        ∀ (w : W) (x : Σ C : {C : Finset ((B →₀ ℝ) × ℕ) // IsCl χ m C},
            W ⧸ Subgroup.closure ((P1C53B.WF cs χ (Dset χ m ρ C.1) : Finset W) : Set W)),
          φ ⟨x.1, w • x.2⟩ = (φ x).image (fun T => T.image (P1BLK.actVtx cs w))) ∧
      -- B = ∐_C W/W'_{D'(HC)} over the positive m-clusters (positive complex)
      (∃ φ : (Σ C : {C : Finset ((B →₀ ℝ) × ℕ) // IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs},
          W ⧸ Subgroup.closure ((P1C53B.WF cs (P1T51B.swapC χ)
            (Dset (P1T51B.swapC χ) m ρ' (C.1.image (P1T51B.H χ m))) : Finset W) : Set W)) → Finset (Finset (FussVtx B)),
        Function.Injective φ ∧ Set.range φ = blkP cs χ m ρ' (fun _ => True) ∧
        ∀ (w : W) (x : Σ C : {C : Finset ((B →₀ ℝ) × ℕ) // IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs},
            W ⧸ Subgroup.closure ((P1C53B.WF cs (P1T51B.swapC χ)
              (Dset (P1T51B.swapC χ) m ρ' (C.1.image (P1T51B.H χ m))) : Finset W) : Set W)),
          φ ⟨x.1, w • x.2⟩ = (φ x).image (fun T => T.image (P1BLK.actVtx cs w))) ∧
      -- |B| = t^n
      ((blkF cs χ m ρ (fun _ => True)).ncard : ℤ) = ((m : ℤ) * (P2L2.hC χ : ℤ) + 1) ^ Fintype.card B ∧
      ((blkP cs χ m ρ' (fun _ => True)).ncard : ℤ) = ((m : ℤ) * (P2L2.hC χ : ℤ) - 1) ^ Fintype.card B ∧
      -- |B^Γ| = t^(dim V^Γ)
      (∀ Γ : Subgroup W,
        (({S | S ∈ blkF cs χ m ρ (fun _ => True) ∧ FixedBy cs Γ S}).ncard : ℤ) =
          ((m : ℤ) * (P2L2.hC χ : ℤ) + 1) ^ Module.finrank ℝ (fixGam cs Γ) ∧
        (({S | S ∈ blkP cs χ m ρ' (fun _ => True) ∧ FixedBy cs Γ S}).ncard : ℤ) =
          ((m : ℤ) * (P2L2.hC χ : ℤ) - 1) ^ Module.finrank ℝ (fixGam cs Γ))

open Classical in
/-- **Theorem 1.2, the contribution clause**: the block `B(C, uG)` contributes `q^(dim X) Des(W_X; q)`, `X` its base flat, to the
restriction-face generating polynomial (the sum of `q^|T(C,z)|` over its facets `[C, z]`, `z ∈ uG`), both complexes. -/
def CONTR : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W),
    F16.IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
    ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ' →
      (∀ (C : Finset ((B →₀ ℝ) × ℕ)) (u : W), IsCl χ m C →
        ∑ z ∈ (P1C53B.WF cs χ (Dset χ m ρ C)).image (fun v => u * v),
            (Polynomial.X : Polynomial ℤ) ^ (Tset cs χ m ρ C z).card =
          Polynomial.X ^ Module.finrank ℝ (spanPts (pf χ (Dset χ m ρ C) u)) * P1C53B.DesF cs χ (Dset χ m ρ C)) ∧
      (∀ (C : Finset ((B →₀ ℝ) × ℕ)) (u : W), (IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) →
        ∑ z ∈ (P1C53B.WF cs χ (P1BLK.Dpos χ m ρ' C)).image (fun v => u * v),
            (Polynomial.X : Polynomial ℤ) ^ (C.filter (fun a => P1T51B.H χ m a ∈
              Tset cs (P1T51B.swapC χ) m ρ' (C.image (P1T51B.H χ m)) (z * χ.prod false))).card =
          Polynomial.X ^ Module.finrank ℝ (spanPts (pf χ (P1BLK.Dpos χ m ρ' C) u)) * P1C53B.DesF cs χ (P1BLK.Dpos χ m ρ' C))

def UNIT_P1BLC : Prop := (P1FLM.HKZ → THM53D ∧ LOC56 ∧ PARK58) ∧ CONTR

end P1BLC

namespace P1BLC2

def UNIT_P1BLC2 : Prop := P1FLM.HKZ → P1BLC.THM53D

end P1BLC2

namespace HXP1BLC2Aux

open F1 F16 F16.Glue FUSS P1OF P1BLK P1C53B P1BLC
open scoped BigOperators

set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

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

private theorem finrankPF (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m)
    {f : Finset Λ} (hf : f ∈ gammaP χ m) (u : W) :
    Module.finrank ℝ (spanPts (pf χ f u)) = f.card := by
  have hf' := (P1L44S.unitProof_P1L44S B W M cs hir χ m hm).1 f hf
  have h : LinearIndependent ℝ (fun a : f => σ u (lamL χ a.1)) :=
    hf'.map' (σ u) (LinearMap.ker_eq_bot.mpr (geometricRepresentation_apply_injective cs u))
  rw [spanPF, finrank_span_eq_card h]
  simp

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

section Blocks

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "Λ" => (B →₀ ℝ) × ℕ
local notation "Face" => Finset (FussVtx B)
local notation "Block" => Finset Face

private theorem dposSubset (m : ℕ) (ρ : Λ → ℕ) (C : Finset Λ) : Dpos χ m ρ C ⊆ C :=
  fun _ ha => (P1FCP.mem_filter_any.1 ha).1

end Blocks

section Incidence

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "Space" => Submodule ℝ (B →₀ ℝ)
local notation "Λ" => (B →₀ ℝ) × ℕ
local notation "Face" => Finset (FussVtx B)
local notation "Block" => Finset Face

private noncomputable def flatsBelow (Y : Space) : Finset Space := by
  classical
  exact (HXP1FLMAux.flats_finite cs).toFinset.filter (fun X => X ≤ Y)

private theorem memFlatsBelow (X Y : Space) : X ∈ flatsBelow cs Y ↔ P2T1.IsFlat cs X ∧ X ≤ Y := by
  classical
  simp [flatsBelow]

private noncomputable def commonFace (S : Block) : Face := by
  classical
  exact (S.biUnion id).filter (fun a => ∀ f ∈ S, a ∈ f)

private theorem commonFace_eq {S : Block} {L : Face} (hL : L ∈ S) (hmin : ∀ f ∈ S, L ⊆ f) :
    commonFace S = L := by
  classical
  ext a
  simp only [commonFace, Finset.mem_filter, Finset.mem_biUnion, id_eq]
  exact ⟨fun ⟨_, ha⟩ => ha L hL, fun ha => ⟨⟨L, hL, ha⟩, fun f hf => hmin f hf ha⟩⟩

end Incidence

section FaceCounts

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "Space" => Submodule ℝ (B →₀ ℝ)
local notation "Λ" => (B →₀ ℝ) × ℕ
local notation "Face" => Finset (FussVtx B)
local notation "Block" => Finset Face
local notation "σ" => CoxeterSystem.geometricRepresentation cs

private noncomputable def facesBySpan (Δ : Finset Face) (Y : Space) : ℤ := by
  classical
  exact ((Δ.filter fun S => spanPts S = Y).card : ℤ)

private theorem spanPts_mono {S T : Face} (h : S ⊆ T) : spanPts S ≤ spanPts T := by
  classical
  unfold spanPts
  apply Submodule.span_mono
  intro x hx
  obtain ⟨v, hv, rfl⟩ := P1FCP.mem_image_any.1 (Finset.mem_coe.1 hx)
  exact Finset.mem_coe.2 (P1FCP.mem_image_any.2 ⟨v, h hv, rfl⟩)

open Classical in
private theorem regionAtBase (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m) {C D : Finset Λ}
    (hC : IsCl χ m C) (hD : D ⊆ C) (u : W)
    (least : pf χ D u ∈ parkBlock cs χ D C u ∧ ∀ S ∈ parkBlock cs χ D C u, pf χ D u ⊆ S) :
    ((parkBlock cs χ D C u).filter fun S => spanPts S = spanPts (pf χ D u)).card =
      P1FLM.rXY cs (spanPts (pf χ D u)) (spanPts (pf χ D u)) := by
  rw [HXP1FLMAux.rXY_self]
  have hf : ((parkBlock cs χ D C u).filter fun S => spanPts S = spanPts (pf χ D u)) = {pf χ D u} := by
    ext S
    rw [Finset.mem_singleton]
    constructor
    · intro h
      obtain ⟨hmem, he⟩ := P1FCP.mem_filter_any.1 h
      have hsub := least.2 S hmem
      obtain ⟨⟨f, v⟩, hf, rfl⟩ := P1FCP.mem_image_any.1 hmem
      have hfc := Finset.mem_powerset.1 (P1FCP.mem_filter_any.1 (Finset.mem_product.1 hf).1).1
      have e := congrArg (fun X : Space => Module.finrank ℝ X) he
      have hr : f.card = D.card := (finrankPF cs χ hir hm (P1FCP.gammaP_sub χ m hC.1 hfc) (u * v)).symm.trans
        (e.trans (finrankPF cs χ hir hm (P1FCP.gammaP_sub χ m hC.1 hD) u))
      apply (Finset.eq_of_subset_of_card_le hsub _).symm
      rw [P1FCP.pf_card, P1FCP.pf_card]
      exact hr.le
    · rintro rfl
      exact P1FCP.mem_filter_any.2 ⟨least.1, rfl⟩
  rw [hf, Finset.card_singleton]

private theorem triangular_of_regions (Δ : Finset Face) (Q : Finset Λ → Prop)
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
      spanPts (pf χ (D C) u) = X}).ncard : ℤ)) (facesBySpan Δ) := by
  classical
  intro Y hY
  let I := Δ.powerset.filter (fun S => ∃ C u, Q C ∧ S = parkBlock cs χ (D C) C u)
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
  have maps (S : Block) (hS : S ∈ J) : key S ∈ flatsBelow cs Y := by
    obtain ⟨hI, hle⟩ := Finset.mem_filter.1 hS
    obtain ⟨C, u, hC, rfl⟩ := (memI S).1 hI
    exact (memFlatsBelow cs _ _).2 ⟨(hkey C u hC).symm ▸ flat C u hC, hle⟩
  have fiber (X : Space) (hX : X ∈ flatsBelow cs Y) : (↑(J.filter (fun S => key S = X)) : Set Block) =
      {S | ∃ C u, Q C ∧ S = parkBlock cs χ (D C) C u ∧ spanPts (pf χ (D C) u) = X} := by
    ext S
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, memI, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨⟨C, u, hC, rfl⟩, _⟩, hx⟩
      exact ⟨C, u, hC, rfl, (hkey C u hC).symm.trans hx⟩
    · rintro ⟨C, u, hC, rfl, hx⟩
      have h := (hkey C u hC).trans hx
      exact ⟨⟨⟨C, u, hC, rfl⟩, h.symm ▸ ((memFlatsBelow cs _ _).1 hX).2⟩, h⟩
  rw [facesBySpan, covered, Finset.card_biUnion disj]
  have hsum : (∑ S ∈ I, (slice S).card) = ∑ S ∈ J, P1FLM.rXY cs (key S) Y := by
    calc
      _ = ∑ S ∈ I, (if key S ≤ Y then P1FLM.rXY cs (key S) Y else 0) := Finset.sum_congr rfl each
      _ = _ := (Finset.sum_filter ..).symm
  rw [hsum, Nat.cast_sum, finsum_cond_eq_sum_of_cond_iff _ (fun {X} _ => (memFlatsBelow cs X Y).symm),
    ← Finset.sum_fiberwise_of_maps_to maps (fun S => (P1FLM.rXY cs (key S) Y : ℤ))]
  apply Finset.sum_congr rfl
  intro X hX
  dsimp only
  rw [← fiber X hX, Set.ncard_coe_finset]
  calc
    _ = ∑ _ ∈ J.filter (fun S => key S = X), (P1FLM.rXY cs X Y : ℤ) := by
      exact Finset.sum_congr rfl fun S hs => by rw [(Finset.mem_filter.1 hs).2]
    _ = _ := by simp [nsmul_eq_mul]

open Classical in
private theorem spanShift (f : Finset Λ) (u : W) :
    spanPts (pf χ f u) = (spanPts (pf χ f 1)).map (σ u) := by
  rw [spanPF, spanPF, Submodule.map_span, ← Set.range_comp]
  simp only [geometricRepresentation_one_apply] <;> rfl

private theorem pfCoset (f : Finset Λ) (u v : W) :
    pf χ f v = pf χ f u ↔ ∀ x ∈ spanPts (pf χ f u), σ (v * u⁻¹) x = x := by
  have point : pf χ f v = pf χ f u ↔ ∀ a ∈ f, σ v (lamL χ a) = σ u (lamL χ a) := by
    refine ⟨fun he => ((HXP1T51BAux.P1MIN3.pf_sub_iff2 χ f f u v).1 he.symm.subset).2, ?_⟩
    intro h
    exact Finset.Subset.antisymm
      ((HXP1T51BAux.P1MIN3.pf_sub_iff2 χ f f v u).2 ⟨subset_refl _, fun a ha => (h a ha).symm⟩)
      ((HXP1T51BAux.P1MIN3.pf_sub_iff2 χ f f u v).2 ⟨subset_refl _, h⟩)
  have hfix : (∀ x ∈ spanPts (pf χ f u), σ (v * u⁻¹) x = x) ↔
      spanPts (pf χ f u) ≤ PRINTBR.fixSp cs (v * u⁻¹) :=
    ⟨fun h _ hx => (memFix cs _ _).2 (h _ hx), fun h _ hx => (memFix cs _ _).1 (h hx)⟩
  rw [point, hfix, spanPF, Submodule.span_le, Set.range_subset_iff]
  constructor
  · intro h a
    apply (memFix cs _ _).2
    change σ (v * u⁻¹) (σ u (lamL χ a.1)) = σ u (lamL χ a.1)
    rw [geometricRepresentation_mul_apply, geometricRepresentation_inv_apply_apply]
    exact h a a.property
  · intro h a ha
    have e := (memFix cs _ _).1 (h ⟨a, ha⟩)
    change σ (v * u⁻¹) (σ u (lamL χ a)) = σ u (lamL χ a) at e
    rwa [geometricRepresentation_mul_apply, geometricRepresentation_inv_apply_apply] at e

private noncomputable def labelTypeCount (L : Finset (Finset Λ)) (Y : Space) : ℕ := by
  classical
  exact (L.filter (fun f => P2L2.SameType cs Y (spanPts (pf χ f 1)))).card

private theorem type_of_labels (Δ : Finset Face) (L : Finset (Finset Λ))
    (hΔ : ∀ S : Face, S ∈ Δ ↔ ∃ f ∈ L, ∃ u : W, pf χ f u = S) :
    P1FLM.HTYPE cs (facesBySpan Δ) (labelTypeCount cs χ L) := by
  classical
  intro Y hY
  let J := Δ.filter (fun S => spanPts S = Y)
  let A := (L ×ˢ (Finset.univ : Finset W)).filter fun p => spanPts (pf χ p.1 p.2) = Y
  let k (p : Finset Λ × W) := pf χ p.1 p.2
  let N := (Finset.univ : Finset W).filter (fun w => ∀ x ∈ Y, σ w x = x)
  have memA (p : Finset Λ × W) : p ∈ A ↔ p.1 ∈ L ∧ spanPts (k p) = Y := by
    simp [A, k]
  have maps (p : Finset Λ × W) (hp : p ∈ A) : k p ∈ J := by
    obtain ⟨hf, hspan⟩ := (memA p).1 hp
    exact Finset.mem_filter.2 ⟨(hΔ _).2 ⟨p.1, hf, p.2, rfl⟩, hspan⟩
  have fcard (S : Face) (hS : S ∈ J) : (A.filter (fun p => k p = S)).card = N.card := by
    obtain ⟨hS, hspan⟩ := Finset.mem_filter.1 hS
    obtain ⟨f, hf, u, rfl⟩ := (hΔ _).1 hS
    let e (g : W) := (f, g * u)
    have e_inj : Function.Injective e := fun _ _ he => mul_right_cancel (congrArg Prod.snd he)
    have ej : A.filter (fun p => k p = pf χ f u) = N.image e := by
      ext p
      rcases p with ⟨f', v⟩
      rw [Finset.mem_filter, memA]
      constructor
      · rintro ⟨_, he⟩
        change pf χ f' v = pf χ f u at he
        have hEq := Finset.Subset.antisymm ((HXP1T51BAux.P1MIN3.pf_sub_iff2 χ f' f v u).1 he.subset).1
          ((HXP1T51BAux.P1MIN3.pf_sub_iff2 χ f f' u v).1 he.symm.subset).1
        subst f'
        refine Finset.mem_image.2 ⟨v * u⁻¹, ?_, by simp [e]⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hspan ▸ (pfCoset cs χ f u v).1 he⟩
      · intro hp
        obtain ⟨g, hg, he⟩ := Finset.mem_image.1 hp
        have he' : k (e g) = pf χ f u := (pfCoset cs χ f u (g * u)).2 (by
          rw [mul_inv_cancel_right, hspan]
          exact (Finset.mem_filter.1 hg).2)
        rw [← he, he']
        exact ⟨⟨hf, hspan⟩, rfl⟩
    rw [ej, Finset.card_image_of_injective N e_inj]
  have hcard : A.card = J.card * N.card := by
    rw [Finset.card_eq_sum_card_fiberwise maps]
    rw [Finset.sum_congr rfl fcard]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hn : P2T1.cardWX cs Y = (N.card : ℤ) := by
    unfold P2T1.cardWX
    rw [← Set.ncard_coe_finset]
    congr 2
    ext w
    simp [N]
  have hfst (p : Finset Λ × W) (hp : p ∈ A) : p.1 ∈ L := ((memA p).1 hp).1
  have hfilter (f : Finset Λ) (hf : f ∈ L) :
      A.filter (fun p => p.1 = f) = ((Finset.univ : Finset W).filter (fun w => spanPts (pf χ f w) = Y)).image
        (fun w => (f, w)) := by
    ext p
    rcases p with ⟨f', v⟩
    simp only [Finset.mem_filter, memA, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨_, hx⟩, rfl⟩
      exact ⟨v, hx, rfl, rfl⟩
    · rintro ⟨_, hx, rfl, rfl⟩
      exact ⟨⟨hf, hx⟩, rfl⟩
  have trans (f : Finset Λ) :
      (((Finset.univ : Finset W).filter (fun w => spanPts (pf χ f w) = Y)).card : ℚ) =
        if P2L2.SameType cs Y (spanPts (pf χ f 1)) then (P2T1.cardN cs Y : ℚ) else 0 := by
    have h := HXP2T1AAux.HXP2CSAux.FlatKernel.transporter_count cs (spanPts (pf χ f 1)) Y
    change (∑ g : W, if (spanPts (pf χ f 1)).map (σ g) = Y then (1 : ℚ) else 0) = _ at h
    simp only [← spanShift cs χ] at h
    rw [← h, ← Finset.sum_filter]
    simp
  have hcount : (A.card : ℚ) = (labelTypeCount cs χ L Y : ℚ) * (P2T1.cardN cs Y : ℚ) := by
    rw [Finset.card_eq_sum_card_fiberwise hfst, Nat.cast_sum]
    calc
      _ = ∑ f ∈ L, if P2L2.SameType cs Y (spanPts (pf χ f 1)) then (P2T1.cardN cs Y : ℚ) else 0 := by
        apply Finset.sum_congr rfl
        intro f hf
        rw [hfilter f hf, Finset.card_image_of_injective _ (fun x y e => congrArg Prod.snd e)]
        exact trans f
      _ = _ := by rw [← Finset.sum_filter]; simp [labelTypeCount, nsmul_eq_mul]
  have hz : (J.card : ℤ) * P2T1.cardWX cs Y = (labelTypeCount cs χ L Y : ℤ) * P2T1.cardN cs Y := by
    rw [hn]
    have h : (A.card : ℤ) = (labelTypeCount cs χ L Y : ℤ) * P2T1.cardN cs Y := by exact_mod_cast hcount
    have h' : (A.card : ℤ) = (J.card : ℤ) * (N.card : ℤ) := by exact_mod_cast hcard
    exact h'.symm.trans h
  exact hz

open Classical in
private theorem labelCount_image {ι : Type} [Fintype ι] (e : ι → Λ) (inj : Function.Injective e)
    (L : Finset (Finset Λ)) (P : Finset ι → Prop) (Y : Space)
    (lift : ∀ s ∈ L, ∀ a ∈ s, ∃ i, e i = a)
    (test : ∀ f : Finset ι, (f.image e ∈ L ∧ P2L2.SameType cs Y (spanPts (pf χ (f.image e) 1))) ↔ P f) :
    labelTypeCount cs χ L Y = {f | P f}.ncard := by
  classical
  let A := (Finset.univ : Finset (Finset ι)).filter P
  let T := L.filter fun s => P2L2.SameType cs Y (spanPts (pf χ s 1))
  have image_eq : A.image (fun f => f.image e) = T := by
    ext s
    constructor
    · intro hs
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hs
      exact Finset.mem_filter.2 ((test f).2 (Finset.mem_filter.1 hf).2)
    · intro hs
      obtain ⟨hsL, ht⟩ := Finset.mem_filter.1 hs
      let f := Finset.univ.filter fun i => e i ∈ s
      have he : f.image e = s := by
        ext a
        constructor
        · intro h
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
          exact (Finset.mem_filter.1 hi).2
        · intro ha
          obtain ⟨i, rfl⟩ := lift s hsL a ha
          exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩, rfl⟩
      exact Finset.mem_image.2 ⟨f, Finset.mem_filter.2 ⟨Finset.mem_univ _, (test f).1 (he ▸ ⟨hsL, ht⟩)⟩, he⟩
  have hA : (A : Set (Finset ι)) = {f | P f} := by ext f; simp [A]
  change T.card = _
  rw [← hA, Set.ncard_coe_finset, ← image_eq, Finset.card_image_of_injective _ (Finset.image_injective inj)]

open Classical in
private theorem wordSpan (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m)
    (e : Fin (P2L2.word (P1T51B.swapC χ) m).length → Λ) (inj : Function.Injective e)
    (root : ∀ k, (e k).1 ∈ roots cs)
    (letter : ∀ k, rootRefl cs (e k).1 = ((P2L2.word (P1T51B.swapC χ) m).get k).2)
    (f : Finset (Fin (P2L2.word (P1T51B.swapC χ) m).length))
    (hf : P2L2.IsFace (P1T51B.swapC χ) m f) (hl : f.image e ∈ gammaP χ m) :
    spanPts (pf χ (f.image e) ((P1T51B.swapC χ).prod false)) =
      PRINTBR.fixSp cs ((P2L2.prodL (P1T51B.swapC χ) m f)⁻¹ * PRINTBR.coxC (P1T51B.swapC χ)) := by
  classical
  let ψ := P1T51B.swapC χ
  let w := P2L2.word ψ m
  let ks := (List.finRange w.length).filter (fun k => decide (k ∈ f))
  let rs := ks.map fun k => (e k).1
  have mem (k : Fin w.length) : k ∈ ks ↔ k ∈ f := by simp [ks]
  have hr : ∀ r ∈ rs, r ∈ roots cs := by
    intro r h
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 h
    exact root k
  have hp : (rs.map (rootRefl cs)).prod = P2L2.prodL ψ m f := by
    change ((ks.map _).map _).prod = (ks.map _).prod
    rw [List.map_map]
    exact congrArg List.prod (List.map_congr_left fun k _ => letter k)
  have hlen : rs.length = f.card := by
    have eqs : ks.toFinset = f := by ext k; simpa using mem k
    rw [← eqs, List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    exact List.length_map _
  have pair := (HXP2WFRAux.reduced_prefix_iff_ordered_pairings cs ψ rs hr).1
    (by rw [hp, hlen]; exact hf)
  have frame (a : Λ) : σ (ψ.prod false) (lamL χ a) = -F16.xv ψ a.1 := by
    have neg : TWU.lamV ψ a.1 = -TWU.lamV χ a.1 := by
      unfold TWU.lamV
      rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp), ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      cases hc : χ.colour i <;> simp [ψ, P1T51B.swapC, TWU.epsCol, hc]
    have eqv := congrArg (σ (ψ.prod false)) (LD1Aux.lam_eq_cw_xv cs ψ a.1)
    rw [neg, map_neg, LD1Aux.colour_twice] at eqv
    exact neg_eq_iff_eq_neg.mp eqv
  apply Submodule.eq_of_le_of_finrank_le
  · rw [spanPF, Submodule.span_le, Set.range_subset_iff]
    intro a
    obtain ⟨k, hk, he⟩ := Finset.mem_image.1 a.property
    rw [← he, frame]
    apply Submodule.neg_mem
    apply (memFix cs _ _).2
    have fix := F48.Bw39.fix_xv cs ψ rs hr pair (e k).1
      (List.mem_map.2 ⟨k, (mem k).2 hk, rfl⟩)
    rw [hp] at fix
    change σ ((P2L2.prodL ψ m f)⁻¹ * (ψ.prod true * ψ.prod false)) _ = _
    rw [geometricRepresentation_mul_apply, ← fix, geometricRepresentation_inv_apply_apply]
  · rw [finrankPF cs χ hir hm hl, Finset.card_image_of_injective _ inj]
    have hcox : PRINTBR.reflLen cs (PRINTBR.coxC ψ) = Fintype.card B := F48.Ncc.reflLength_cox cs ψ
    have hcar := F48.RlApi.reflLength_add_finrank_ker cs ((P2L2.prodL ψ m f)⁻¹ * PRINTBR.coxC ψ)
    change PRINTBR.reflLen cs ((P2L2.prodL ψ m f)⁻¹ * PRINTBR.coxC ψ) +
      Module.finrank ℝ (PRINTBR.fixSp cs ((P2L2.prodL ψ m f)⁻¹ * PRINTBR.coxC ψ)) = Fintype.card B at hcar
    obtain ⟨hred, hnc⟩ := hf
    change PRINTBR.reflLen cs (P2L2.prodL ψ m f) + PRINTBR.reflLen cs ((P2L2.prodL ψ m f)⁻¹ * PRINTBR.coxC ψ) =
      PRINTBR.reflLen cs (PRINTBR.coxC ψ) at hnc
    change PRINTBR.reflLen cs (P2L2.prodL ψ m f) = f.card at hred
    change Module.finrank ℝ (PRINTBR.fixSp cs ((P2L2.prodL ψ m f)⁻¹ * PRINTBR.coxC ψ)) ≤ _
    omega

open Classical in
private theorem wordTypeCounts (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m) (Y : Space) :
    labelTypeCount cs χ (gammaP χ m) Y = P2L3.Fall cs (P1T51B.swapC χ) Y m ∧
    labelTypeCount cs χ ((gammaP χ m).filter (fun s => ∀ a ∈ s, a.1 ∈ positiveRoots cs)) Y =
      P2L2.Fpos cs (P1T51B.swapC χ) Y m := by
  classical
  let Q : F18.CoxFactor := ⟨B, M, W, cs, P1T51B.swapC χ, hir⟩
  let w := P2L2.word Q.chi m
  obtain ⟨c, hc, ci, onto⟩ := HXP2WFRAux.word_vertex_codes Q m
  let e (k : Fin w.length) := HXFUSS.icode Q m (c k)
  have code (k) : HXFUSS.Cod Q m (e k) (c k) := HXFUSS.icode_cod Q m (hc k).1
  have decode (k) := HXFUSS.cod_code Q m (code k)
  have inj : Function.Injective e := fun i j he => ci (by rw [← decode i, ← decode j, he])
  have label (k) : e k ∈ labelsM cs m := (HXFUSS.mem_labels Q m hm).2 (decode k ▸ code k)
  have lift (s) (hs : s ∈ gammaP χ m) (a) (ha : a ∈ s) : ∃ k, e k = a := by
    have h := (HXFUSS.mem_labels Q m hm).1 (Finset.mem_powerset.1 (P1FCP.mem_filter_any.1 hs).1 ha)
    obtain ⟨k, he⟩ := onto _ (HXFUSS.cod_lab Q m h)
    exact ⟨k, (congrArg (HXFUSS.icode Q m) he).trans (HXFUSS.cod_icode Q m h)⟩
  have face (f : Finset (Fin w.length)) : P2L2.IsFace Q.chi m f ↔ f.image e ∈ gammaP χ m := by
    rw [P1MKB.gammaP_eq_gammaM_swap]
    change _ ↔ f.image e ∈ gammaM Q.chi m
    rw [HXP2WFRAux.word_face_iff_related Q m c hc ci f, HXFUSS.mem_gammaM]
    constructor
    · intro h
      refine ⟨fun a ha => ?_, fun a ha b hb hn => ?_⟩
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 ha
        exact label k
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hb
        exact (HXFUSS.compat_rel Q m hm (code i) (code j) hn).2 (h i hi j hj (fun he => hn (congrArg e he)))
    · intro h i hi j hj hn
      exact (HXFUSS.compat_rel Q m hm (code i) (code j) (inj.ne hn)).1
        (h.2 _ (Finset.mem_image_of_mem e hi) _ (Finset.mem_image_of_mem e hj) (inj.ne hn))
  have pos (f : Finset (Fin w.length)) : P2L2.IsPos Q.chi m f ↔ ∀ a ∈ f.image e, a.1 ∈ positiveRoots cs := by
    have iffpos (k) : (e k).1 ∈ positiveRoots cs ↔
        (w.get k).1 ≠ 0 ∧ (w.get k).1 ≠ m * P2L2.hC Q.chi + 1 := by
      rw [← show HXFUSS.pos Q true (c k) = (w.get k).1 from congrArg Prod.fst (hc k).2]
      exact HXP2WFRAux.label_positive_iff_interior Q m (hc k).1
    constructor
    · intro h a ha
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ha
      exact (iffpos k).2 (h k hk)
    · intro h k hk
      exact (iffpos k).1 (h _ (Finset.mem_image_of_mem e hk))
  have letters (k : Fin w.length) : (e k).1 ∈ roots cs ∧ rootRefl cs (e k).1 = (w.get k).2 := by
    have hr := (HXFUSS.lab_pos Q m (hc k).1).1
    have he := congrArg Prod.snd (hc k).2
    by_cases hint : 1 ≤ (c k).2 ∧ (c k).2 ≤ m
    · simpa only [e, HXFUSS.icode, if_pos hint] using And.intro hr he
    · simp only [e, HXFUSS.icode, if_neg hint, neg_mem_roots_iff, F48.RootApi.rootRefl_neg cs hr]
      exact ⟨hr, he⟩
  have type (f : Finset (Fin w.length)) (hf : P2L2.IsFace Q.chi m f) :
      P2L2.SameType cs Y (spanPts (pf χ (f.image e) 1)) ↔
      P2L2.SameType cs Y (PRINTBR.fixSp cs ((P2L2.prodL Q.chi m f)⁻¹ * PRINTBR.coxC Q.chi)) := by
    have h := wordSpan cs χ hir hm e inj (fun k => (letters k).1) (fun k => (letters k).2) f hf ((face f).1 hf)
    rw [spanShift] at h
    rw [← h]
    exact (HXP2L6BSAux.st_tr cs Y _ _).symm
  constructor
  · apply labelCount_image cs χ e inj _ _ Y lift
    intro f
    rw [← face]
    exact and_congr_right fun hf => type f hf
  · apply labelCount_image cs χ e inj _ _ Y (fun s hs => lift s (P1FCP.mem_filter_any.1 hs).1)
    intro f
    rw [P1FCP.mem_filter_any, ← face, ← pos]
    constructor
    · rintro ⟨⟨hf, hp⟩, ht⟩
      exact ⟨hf, hp, (type f hf).1 ht⟩
    · rintro ⟨hf, hp, ht⟩
      exact ⟨⟨hf, hp⟩, (type f hf).2 ht⟩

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

end FaceCounts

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
    (hf : f ⊆ C) (hD : Dset χ m ρ C ⊆ f) (z : W) (y : V)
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
  have support := wallSupport cs χ hir hm hρ hC subC sub z y
    (fun a ha => (oriented _ (walls a ha)).1) (fun a ha => by
      have h : a ∈ C ∧ a ∉ D := Finset.mem_sdiff.1 ha
      simp only [f, Finset.mem_filter, h.1, h.2, false_or, true_and, w])
  refine ⟨f, v, sub, subC, hv, ?_, oriented⟩
  apply spanFromSupport cs χ hir hm hC subC sub z hY _ y hy _ (fun r hr => (support r hr).2)
  · rwa [show z = u*v from rfl, sameBaseFace cs χ u hv]
  · rwa [show z = u*v from rfl, sameBaseFace cs χ u hv]

private theorem pointForFace (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m) {ρ : Λ → ℕ}
    (hρ : IsLabOrd cs χ m ρ) {C f : Finset Λ} (hC : IsCl χ m C) (hf : f ⊆ C)
    (hD : Dset χ m ρ C ⊆ f) (z : W) (pos : ∀ r ∈ PhiP cs χ f, σ z r ∈ positiveRoots cs) :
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
  have support := wallSupport cs χ hir hm hρ hC hf hD z y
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
  · simpa using lt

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
        · simp only [code, if_pos hc, if_neg (fun h => (not_lt_of_ge hn.le) (he.1 h)), sign_neg hn]
        · simp only [code, if_pos hc, if_pos (he.2 hp), sign_pos hp]
      · simp only [code, if_neg hc]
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
    obtain ⟨y, hy, gen, ori⟩ := pointForFace cs χ hir hm hρ hC sub hD z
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

end HXP1BLC2Aux

set_option maxHeartbeats 1200000 in
open F1 F16 F16.Glue FUSS P1OF P1BLK P1C53B P1BLC HXP1BLC2Aux in
theorem P1BLC2.unitProof_P1BLC2 : P1BLC2.UNIT_P1BLC2 := by
  classical
  intro hkz B W _ _ M _ _ _ cs hir χ m hm ρ hρ ρ' hρ' μ hμ
  let Q (C : Finset ((B →₀ ℝ) × ℕ)) := IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs
  let L := gammaP χ m
  let Lp := L.filter (fun f => ∀ a ∈ f, a.1 ∈ positiveRoots cs)
  let b (X : Submodule ℝ (B →₀ ℝ)) : ℤ := (blkF cs χ m ρ (fun Y => Y = X)).ncard
  let bp (X : Submodule ℝ (B →₀ ℝ)) : ℤ := (blkP cs χ m ρ' (fun Y => Y = X)).ncard
  let F := facesBySpan (cpfL cs χ m)
  let Fp := facesBySpan (P1T51B.cpfPos cs χ m)
  let R (D C : Finset ((B →₀ ℝ) × ℕ)) (u : W) := ∀ Y, spanPts (pf χ D u) < Y → P2T1.IsFlat cs Y →
    ((parkBlock cs χ D C u).filter fun S => spanPts S = Y).card = P1FLM.rXY cs (spanPts (pf χ D u)) Y
  have fullBlockRegions : ∀ (ψ : Bicolouring cs) (r : (B →₀ ℝ) × ℕ → ℕ), IsLabOrd cs ψ m r →
      ∀ C u, IsCl ψ m C → ∀ Y, spanPts (pf ψ (Dset ψ m r C) u) < Y → P2T1.IsFlat cs Y →
        ((parkBlock cs ψ (Dset ψ m r C) C u).filter fun S => spanPts S = Y).card =
          P1FLM.rXY cs (spanPts (pf ψ (Dset ψ m r C) u)) Y := by
    intro ψ r hr C u hC Y hlt hY
    exact blockRegionCard cs ψ hir hm hr hC u hY hlt.le
  let ψ := P1T51B.swapC χ
  have rPos (C u) (hC : Q C) : R (Dpos χ m ρ' C) C u := by
    intro Y hlt hY
    obtain ⟨base, card⟩ := positiveRegionTransfer cs χ hir hm ρ' hρ' C u hC Y
    rw [card, base]
    exact fullBlockRegions ψ ρ' hρ' _ _
      ((HXP1T51BAux.halfStep_cluster_iff χ hm (HXP1T51BAux.P1MIN3.cl_sub_labels hC.1)).2 hC.1)
      Y (base ▸ hlt) hY
  obtain ⟨fullIn, fullCover, fullUnique, _, _, fullLeast, _, _, _, _⟩ :=
    P1BLK.unitProof_P1BLK.2.1 B W M cs hir χ m hm ρ hρ
  obtain ⟨_, _, posIn, posCover, posUnique, _, _, posLeast, _, _, _, _⟩ :=
    P1BLK.unitProof_P1BLK.2.2 B W M cs hir χ m hm ρ' hρ'
  have triF : P1FLM.HTRI cs b F := triangular_of_regions cs χ _ (IsCl χ m) (Dset χ m ρ)
    fullIn fullCover fullUnique fullLeast
    (fun C u hC => spanPF_flat cs χ hir hm hC (P1F3R.Dset_sub' χ m ρ C) u) (by
      intro C u hC Y hle hY
      rcases eq_or_lt_of_le hle with e | hlt
      · subst Y
        exact regionAtBase cs χ hir hm hC (P1F3R.Dset_sub' χ m ρ C) u (fullLeast C u hC)
      · exact fullBlockRegions χ ρ hρ C u hC Y hlt hY)
  have triP : P1FLM.HTRI cs bp Fp := triangular_of_regions cs χ _ Q (Dpos χ m ρ')
    posIn posCover posUnique posLeast
    (fun C u hC => spanPF_flat cs χ hir hm hC.1 (dposSubset cs χ m ρ' C) u) (by
      intro C u hC Y hle hY
      rcases eq_or_lt_of_le hle with e | hlt
      · subst Y
        exact regionAtBase cs χ hir hm hC.1 (dposSubset cs χ m ρ' C) u (posLeast C u hC)
      · exact rPos C u hC Y hlt hY)
  have tyF : P1FLM.HTYPE cs F (fun Y => P2L3.Fall cs ψ Y m) := by
    have count := type_of_labels cs χ (cpfL cs χ m) L (by
      intro S
      simp only [cpfL, P1FCP.mem_image_any, Finset.mem_product, P1FCP.mem_univ_any, and_true]
      exact ⟨fun ⟨⟨f, w⟩, h, e⟩ => ⟨f, h, w, e⟩, fun ⟨f, h, w, e⟩ => ⟨(f, w), h, e⟩⟩)
    intro Y hY
    have h := count Y hY
    rwa [(wordTypeCounts cs χ hir hm Y).1] at h
  have tyP : P1FLM.HTYPE cs Fp (fun Y => P2L2.Fpos cs ψ Y m) := by
    have count := type_of_labels cs χ (P1T51B.cpfPos cs χ m) Lp (by
      intro S
      rw [HXP1T51BAux.mem_cpfPos_iff χ]
      simp only [Lp, Finset.mem_filter]
      exact ⟨fun ⟨f, w, hf, hp, e⟩ => ⟨f, ⟨hf, hp⟩, w, e⟩,
        fun ⟨f, ⟨hf, hp⟩, w, e⟩ => ⟨f, w, hf, hp, e⟩⟩)
    intro Y hY
    have h := count Y hY
    rwa [(wordTypeCounts cs χ hir hm Y).2] at h
  intro X hX
  have period : P2L2.hC ψ = P2L2.hC χ := by
    unfold P2L2.hC PRINTBR.coxC
    simp only [ψ, HXP1T51BAux.Half.swap_prod, Bool.not_true, Bool.not_false]
    have e : χ.prod false * χ.prod true = (χ.prod true * χ.prod false)⁻¹ := by
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_left (HXP1T51BAux.Half.prod_mul_self χ false),
        inv_eq_of_mul_eq_one_left (HXP1T51BAux.Half.prod_mul_self χ true)]
    rw [e, orderOf_inv]
  have h := P1FLM.unitProof_P1FLM hkz B W M cs ψ hir μ hμ m hm b F bp Fp triF tyF triP tyP X hX
  rw [period] at h
  exact ⟨h.2.1, h.2.2.2⟩

namespace P1BLCA

def UNIT_P1BLCA : Prop := (P1BLC.THM53D → P1BLC.LOC56 ∧ P1BLC.PARK58) ∧ P1BLC.CONTR

end P1BLCA

namespace HXP1BLCAAux

open F1 F16 F16.Glue FUSS P1OF P1BLK P1C53B P1BLC
open scoped BigOperators

set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

section Geometry

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "V" => B →₀ ℝ
local notation "Λ" => V × ℕ
local notation "σ" => CoxeterSystem.geometricRepresentation cs

private theorem memWF {f : Finset Λ} {v : W} :
    v ∈ WF cs χ f ↔ ∀ a ∈ f, σ v (lamL χ a) = lamL χ a := by
  classical
  simp only [WF, P1FCP.mem_filter_any, P1FCP.mem_univ_any, true_and]

private theorem memClosureWF (f : Finset Λ) (v : W) :
    v ∈ Subgroup.closure ((WF cs χ f : Finset W) : Set W) ↔ v ∈ WF cs χ f := by
  refine ⟨?_, fun h => Subgroup.subset_closure h⟩
  intro hv
  induction hv using Subgroup.closure_induction with
  | mem w hw => exact hw
  | one => exact (memWF cs χ).2 fun a _ => geometricRepresentation_one_apply cs _
  | mul x y _ _ hx hy =>
    apply (memWF cs χ).2
    intro a ha
    rw [geometricRepresentation_mul_apply, (memWF cs χ).1 hy a ha, (memWF cs χ).1 hx a ha]
  | inv x _ hx =>
    apply (memWF cs χ).2
    intro a ha
    conv_lhs => rw [← (memWF cs χ).1 hx a ha]
    exact geometricRepresentation_inv_apply_apply cs x _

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

private theorem finrankPF (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m)
    {f : Finset Λ} (hf : f ∈ gammaP χ m) (u : W) :
    Module.finrank ℝ (spanPts (pf χ f u)) = f.card := by
  have hf' := (P1L44S.unitProof_P1L44S B W M cs hir χ m hm).1 f hf
  have h : LinearIndependent ℝ (fun a : f => σ u (lamL χ a.1)) :=
    hf'.map' (σ u) (LinearMap.ker_eq_bot.mpr (geometricRepresentation_apply_injective cs u))
  rw [spanPF, finrank_span_eq_card h]
  simp

private theorem memFix (w : W) (x : V) : x ∈ PRINTBR.fixSp cs w ↔ σ w x = x := by
  change x ∈ LinearMap.ker (σ w - LinearMap.id) ↔ _
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

private theorem spanPF_le_fix (f : Finset Λ) (u g : W) :
    spanPts (pf χ f u) ≤ PRINTBR.fixSp cs g ↔ u⁻¹ * (g * u) ∈ WF cs χ f := by
  rw [spanPF, Submodule.span_le, Set.range_subset_iff, memWF]
  constructor
  · intro h a ha
    rw [geometricRepresentation_mul_apply, geometricRepresentation_mul_apply,
      (memFix cs _ _).1 (h ⟨a, ha⟩), geometricRepresentation_inv_apply_apply]
  · intro h a
    have e := congrArg (σ u) (h a a.property)
    rw [geometricRepresentation_mul_apply, geometricRepresentation_apply_inv_apply,
      geometricRepresentation_mul_apply] at e
    exact (memFix cs _ _).2 e

private theorem memFixGam (Γ : Subgroup W) (x : V) :
    x ∈ fixGam cs Γ ↔ ∀ g : Γ, x ∈ PRINTBR.fixSp cs (g : W) := by
  exact Submodule.mem_iInf _

end Geometry

section Flats

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "V" => B →₀ ℝ
local notation "Λ" => V × ℕ
local notation "σ" => CoxeterSystem.geometricRepresentation cs

private theorem flatFixGam (Γ : Subgroup W) : P2T1.IsFlat cs (fixGam cs Γ) := by
  classical
  letI : Fintype Γ := Fintype.ofFinite Γ
  choose A hA he using fun g : Γ => HXP2T1AAux.HXP2CSAux.isFlat_fixSp cs (g : W)
  refine ⟨Finset.univ.biUnion A, ?_, ?_⟩
  · intro w hw
    obtain ⟨g, _, hg⟩ := Finset.mem_biUnion.mp hw
    exact hA g w hg
  · ext x
    simp only [memFixGam, he, Submodule.mem_iInf, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun h w ⟨g, hg⟩ => h g w hg, fun h g w hw => h w ⟨g, hw⟩⟩

private theorem flatTop : P2T1.IsFlat cs ⊤ := by
  exact ⟨∅, by simp, by simp⟩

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

section Blocks

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "Λ" => (B →₀ ℝ) × ℕ
local notation "Face" => Finset (FussVtx B)
local notation "Block" => Finset Face

private theorem actImageEq (w : W) (S : Block) {d₁ d₂ : DecidableEq (FussVtx B)}
    {e₁ e₂ : DecidableEq Face} :
    @Finset.image Face Face e₁ (fun T => @Finset.image _ _ d₁ (actVtx cs w) T) S =
    @Finset.image Face Face e₂ (fun T => @Finset.image _ _ d₂ (actVtx cs w) T) S := by
  cases Subsingleton.elim d₁ d₂
  cases Subsingleton.elim e₁ e₂
  rfl

private theorem imageDecEq {A E : Type} (g : A → E) (s : Finset A) {d d' : DecidableEq E} :
    @Finset.image A E d g s = @Finset.image A E d' g s := by
  cases Subsingleton.elim d d'
  rfl

private theorem dposSubset (m : ℕ) (ρ : Λ → ℕ) (C : Finset Λ) : Dpos χ m ρ C ⊆ C :=
  fun _ ha => (P1FCP.mem_filter_any.1 ha).1

open Classical in
private theorem fixedBlock (Γ : Subgroup W) {D C : Finset Λ} (u : W)
    (coset : ∀ v, (parkBlock cs χ D C u = parkBlock cs χ D C v ↔ u⁻¹ * v ∈ WF cs χ D))
    (act : ∀ g, parkBlock cs χ D C (g * u) =
      (parkBlock cs χ D C u).image (fun S => S.image (actVtx cs g))) :
    FixedBy cs Γ (parkBlock cs χ D C u) ↔ spanPts (pf χ D u) ≤ fixGam cs Γ := by
  classical
  change (∀ g ∈ Γ, _) ↔ _
  calc
    _ ↔ ∀ g : Γ, u⁻¹ * ((g : W) * u) ∈ WF cs χ D := by
      constructor
      · intro h g
        exact (coset _).1 ((act _).trans (h g g.property)).symm
      · intro h g hg
        exact (act g).symm.trans ((coset _).2 (h ⟨g, hg⟩)).symm
    _ ↔ _ := by
      simp only [← spanPF_le_fix cs χ]
      exact ⟨fun h x hx => (memFixGam cs Γ x).2 (fun g => h g hx),
        fun h g x hx => (memFixGam cs Γ x).1 (h hx) g⟩

open Classical in
private theorem quotientBlocks {Q : Finset Λ → Prop} {D : Finset Λ → Finset Λ}
    (E : Finset Λ → Subgroup W) (k : W)
    (hcoset : ∀ C, Q C → ∀ u v, parkBlock cs χ (D C) C (u * k) =
      parkBlock cs χ (D C) C (v * k) ↔ u⁻¹ * v ∈ E C)
    (hcluster : ∀ C C' u v, Q C → Q C' → parkBlock cs χ (D C) C u =
      parkBlock cs χ (D C') C' v → C = C')
    (hact : ∀ C, Q C → ∀ u w, parkBlock cs χ (D C) C (w * u) =
      (parkBlock cs χ (D C) C u).image (fun T => T.image (actVtx cs w))) :
    ∃ φ : (Σ C : {C // Q C}, W ⧸ E C.1) → Block,
      Function.Injective φ ∧ Set.range φ = {S | ∃ C u, Q C ∧ S = parkBlock cs χ (D C) C u} ∧
      ∀ (w : W) (x : Σ C : {C // Q C}, W ⧸ E C.1),
        φ ⟨x.1, w • x.2⟩ = (φ x).image (fun T => T.image (actVtx cs w)) := by
  classical
  let qp (C : {C // Q C}) : W ⧸ E C.1 → Block :=
    Quotient.lift (fun u => parkBlock cs χ (D C.1) C.1 (u * k))
      (fun u v h => (hcoset C.1 C.2 u v).2 ((QuotientGroup.leftRel_apply).1 h))
  refine ⟨fun x => qp x.1 x.2, ?_, ?_, ?_⟩
  · rintro ⟨C, a⟩ ⟨C', b⟩ eq
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective b
    change parkBlock cs χ (D C.1) C.1 (u * k) = parkBlock cs χ (D C'.1) C'.1 (v * k) at eq
    have h : C = C' := Subtype.ext (hcluster _ _ _ _ C.2 C'.2 eq)
    subst C'
    exact congrArg (Sigma.mk C) (QuotientGroup.eq.2 ((hcoset C.1 C.2 u v).1 eq))
  · ext S
    constructor
    · rintro ⟨⟨C, a⟩, rfl⟩
      obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective a
      exact ⟨C.1, u * k, C.2, rfl⟩
    · rintro ⟨C, u, hC, rfl⟩
      refine ⟨⟨⟨C, hC⟩, QuotientGroup.mk (u * k⁻¹)⟩, ?_⟩
      change parkBlock cs χ (D C) C (u * k⁻¹ * k) = _
      simp
  · rintro w ⟨C, a⟩
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective a
    change parkBlock cs χ (D C.1) C.1 ((w * u) * k) = _
    rw [mul_assoc]
    exact hact C.1 C.2 _ w

theorem park58_of_loc56 (localCounts : LOC56) : PARK58 := by
  classical
  intro B W _ _ M _ _ _ cs hir χ m hm ρ hρ ρ' hρ'
  obtain ⟨_, _, fullDisj, fullCoset, fullAct, fullLeast, _, _, _, _⟩ :=
    P1BLK.unitProof_P1BLK.2.1 B W M cs hir χ m hm ρ hρ
  obtain ⟨posG, _, _, _, posDisj, posCoset, posAct, posLeast, _, _, _, _⟩ :=
    P1BLK.unitProof_P1BLK.2.2 B W M cs hir χ m hm ρ' hρ'
  obtain ⟨below, fixed⟩ := localCounts B W M cs hir χ m hm ρ hρ ρ' hρ'
  have hall := below ⊤ (flatTop cs)
  have hdim : Module.finrank ℝ (⊤ : Submodule ℝ (B →₀ ℝ)) = Fintype.card B := by
    rw [finrank_top, Module.finrank_finsupp_self]
  have fullTop : blkF cs χ m ρ (fun X => X ≤ ⊤) = blkF cs χ m ρ (fun _ => True) := by
    ext S
    simp only [blkF, Set.mem_ofPred_eq, le_top, and_true]
  have posTop : blkP cs χ m ρ' (fun X => X ≤ ⊤) = blkP cs χ m ρ' (fun _ => True) := by
    ext S
    simp only [blkP, Set.mem_ofPred_eq, le_top, and_true]
  rw [fullTop, posTop, hdim] at hall
  refine ⟨?_, ?_, hall.1, hall.2, fun Γ => (fixed Γ).2⟩
  · let E (C : Finset ((B →₀ ℝ) × ℕ)) := Subgroup.closure ((WF cs χ (Dset χ m ρ C) : Finset W) : Set W)
    have h := quotientBlocks cs χ (Q := IsCl χ m) (D := Dset χ m ρ) E 1
      (fun C hC u v => by simpa only [E, mul_one, memClosureWF] using fullCoset C u v hC)
      (fun C C' u v hC hC' eq =>
        (fullDisj C C' u v _ hC hC' (fullLeast C u hC).1 (eq ▸ (fullLeast C u hC).1)).1)
      (fun C hC u w => (fullAct C u w hC).trans (actImageEq cs w _))
    simpa only [blkF, and_true, E] using h
  · let D := Dpos χ m ρ'
    let Q (C : Finset ((B →₀ ℝ) × ℕ)) := IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs
    let D' (C : Finset ((B →₀ ℝ) × ℕ)) := Dset (P1T51B.swapC χ) m ρ' (C.image (P1T51B.H χ m))
    let E (C : Finset ((B →₀ ℝ) × ℕ)) := Subgroup.closure ((WF cs (P1T51B.swapC χ) (D' C) : Finset W) : Set W)
    let k := χ.prod false
    have kk : k * k = 1 := HXP1T51BAux.Half.prod_mul_self χ false
    have ki : k⁻¹ = k := inv_eq_of_mul_eq_one_right kk
    have h := quotientBlocks cs χ (Q := Q) (D := D) E k
      (fun C hC u v => by
        rw [posCoset C _ _ hC]
        rw [posG C hC, show (u * k)⁻¹ * (v * k) = k * (u⁻¹ * v) * k by rw [mul_inv_rev, ki]; group]
        simp only [E, memClosureWF, P1FCP.mem_image_any]
        exact ⟨fun ⟨g, hg, eq⟩ => (mul_left_cancel (mul_right_cancel eq)) ▸ hg,
          fun hg => ⟨_, hg, rfl⟩⟩)
      (fun C C' u v hC hC' eq =>
        (posDisj C C' u v _ hC hC' (posLeast C u hC).1 (eq ▸ (posLeast C u hC).1)).1)
      (fun C hC u w => (posAct C u w hC).trans (actImageEq cs w _))
    simpa only [blkP, and_true, D, D', Q, E] using h

end Blocks

section Incidence

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "Space" => Submodule ℝ (B →₀ ℝ)
local notation "Λ" => (B →₀ ℝ) × ℕ
local notation "Face" => Finset (FussVtx B)
local notation "Block" => Finset Face

private noncomputable def flatsBelow (Y : Space) : Finset Space := by
  classical
  exact (HXP1FLMAux.flats_finite cs).toFinset.filter (fun X => X ≤ Y)

private theorem memFlatsBelow (X Y : Space) : X ∈ flatsBelow cs Y ↔ P2T1.IsFlat cs X ∧ X ≤ Y := by
  classical
  simp [flatsBelow]

private theorem characteristicSum : ∃ μ, P2T1.IsMobius cs μ ∧
    ∀ Y : Space, P2T1.IsFlat cs Y → ∀ t : ℤ,
      ∑ X ∈ flatsBelow cs Y, P2T1.chiX cs μ X t = t ^ Module.finrank ℝ Y := by
  classical
  let F := {X : Space // P2T1.IsFlat cs X}
  letI : Fintype F := (HXP1FLMAux.flats_finite cs).fintype
  letI : LocallyFiniteOrder F := LocallyFiniteOrder.ofFiniteIcc fun _ _ => Set.toFinite _
  let μ (X Y : Space) := if hX : P2T1.IsFlat cs X then if hY : P2T1.IsFlat cs Y then
    IncidenceAlgebra.mu ℤ (⟨Y, hY⟩ : F) (⟨X, hX⟩ : F) else 0 else 0
  have val (X Y : F) : μ X.1 Y.1 = IncidenceAlgebra.mu ℤ Y X := by
    simp [μ, X.property, Y.property]
  have mob : P2T1.IsMobius cs μ := by
    refine ⟨fun X hX => (val ⟨X, hX⟩ ⟨X, hX⟩).trans (IncidenceAlgebra.mu_self _), ?_⟩
    intro X Y hX hY _ hn
    let a : F := ⟨X, hX⟩
    let b : F := ⟨Y, hY⟩
    have mem (Z : Space) : P2T1.IsFlat cs Z ∧ Y ≤ Z ∧ Z ≤ X ↔
        Z ∈ (Finset.Icc b a).image Subtype.val := by
      constructor
      · rintro ⟨hZ, h1, h2⟩
        exact Finset.mem_image.2 ⟨⟨Z, hZ⟩, Finset.mem_Icc.2 ⟨h1, h2⟩, rfl⟩
      · intro hz
        obtain ⟨z, hz', e⟩ := Finset.mem_image.1 hz
        have hle : b ≤ z ∧ z ≤ a := Finset.mem_Icc.1 hz'
        exact e ▸ ⟨z.property, hle⟩
    rw [finsum_cond_eq_sum_of_cond_iff _ (fun {Z} _ => mem Z),
      Finset.sum_image Subtype.val_injective.injOn]
    change (∑ z ∈ Finset.Icc b a, μ a.1 z.1) = 0
    simp only [val, IncidenceAlgebra.sum_Icc_mu_left, ite_eq_right (fun he : b = a => hn (congrArg Subtype.val he))]
  refine ⟨μ, mob, ?_⟩
  intro Y hY t
  let y : F := ⟨Y, hY⟩
  let I (x : F) := Finset.univ.filter fun z : F => z ≤ x
  have filterEq (x : F) : flatsBelow cs x.1 = (I x).image Subtype.val := by
    ext X
    rw [memFlatsBelow]
    simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hX, hle⟩ => ⟨⟨X, hX⟩, hle, rfl⟩, fun ⟨z, hz, he⟩ => he ▸ ⟨z.property, hz⟩⟩
  have row (x : F) : P2T1.chiX cs μ x.1 t =
      ∑ z ∈ I x, IncidenceAlgebra.mu ℤ z x * t ^ Module.finrank ℝ z.1 := by
    unfold P2T1.chiX
    rw [finsum_cond_eq_sum_of_cond_iff _ (fun {Z} _ => (memFlatsBelow cs Z x.1).symm), filterEq,
      Finset.sum_image Subtype.val_injective.injOn]
    apply Finset.sum_congr rfl
    intro z _
    rw [val x z]
  change (∑ X ∈ flatsBelow cs y.1, P2T1.chiX cs μ X t) = _
  rw [filterEq, Finset.sum_image Subtype.val_injective.injOn]
  calc
    _ = ∑ x : F, ∑ z : F, if z ≤ x ∧ x ≤ y then
        IncidenceAlgebra.mu ℤ z x * t ^ Module.finrank ℝ z.1 else 0 := by
      rw [show I y = Finset.univ.filter (· ≤ y) from rfl, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ≤ y
      · rw [ite_eq_left hx, row, show I x = Finset.univ.filter (· ≤ x) from rfl, Finset.sum_filter]
        simp only [hx, and_true]
      · simp [hx]
    _ = ∑ z : F, ∑ x : F, if z ≤ x ∧ x ≤ y then
        IncidenceAlgebra.mu ℤ z x * t ^ Module.finrank ℝ z.1 else 0 := Finset.sum_comm
    _ = ∑ z : F, (if z = y then 1 else 0) * t ^ Module.finrank ℝ z.1 := by
      apply Finset.sum_congr rfl
      intro z _
      rw [← IncidenceAlgebra.sum_Icc_mu_right (𝕜 := ℤ) z y, Finset.sum_mul]
      have he : Finset.Icc z y = Finset.univ.filter (fun x : F => z ≤ x ∧ x ≤ y) := by ext x; simp
      rw [he, Finset.sum_filter]
    _ = _ := by simp [y]

private noncomputable def commonFace (S : Block) : Face := by
  classical
  exact (S.biUnion id).filter (fun a => ∀ f ∈ S, a ∈ f)

private theorem commonFace_eq {S : Block} {L : Face} (hL : L ∈ S) (hmin : ∀ f ∈ S, L ⊆ f) :
    commonFace S = L := by
  classical
  ext a
  simp only [commonFace, Finset.mem_filter, Finset.mem_biUnion, id_eq]
  exact ⟨fun ⟨_, ha⟩ => ha L hL, fun ha => ⟨⟨L, hL, ha⟩, fun f hf => hmin f hf ha⟩⟩

private theorem ncardBelow {m : ℕ} {Q : Finset Λ → Prop} {D : Finset Λ → Finset Λ}
    (present : ∀ C, Q C → C ∈ gammaP χ m)
    (least : ∀ C u, Q C → pf χ (D C) u ∈ parkBlock cs χ (D C) C u ∧
      ∀ S ∈ parkBlock cs χ (D C) C u, pf χ (D C) u ⊆ S)
    (flat : ∀ C u, Q C → P2T1.IsFlat cs (spanPts (pf χ (D C) u))) (Y : Space) :
    (({S : Block | ∃ C u, Q C ∧ S = parkBlock cs χ (D C) C u ∧ spanPts (pf χ (D C) u) ≤ Y}).ncard : ℤ) =
      ∑ X ∈ flatsBelow cs Y,
        (({S : Block | ∃ C u, Q C ∧ S = parkBlock cs χ (D C) C u ∧ spanPts (pf χ (D C) u) = X}).ncard : ℤ) := by
  classical
  let key (S : Block) := spanPts (commonFace S)
  let A : Finset Block := ((gammaP χ m) ×ˢ (Finset.univ : Finset W)).image fun p =>
    parkBlock cs χ (D p.1) p.1 p.2
  let S := A.filter fun S => ∃ C u, Q C ∧ S = parkBlock cs χ (D C) C u ∧ key S ≤ Y
  have k (C u) (h : Q C) : key (parkBlock cs χ (D C) C u) = spanPts (pf χ (D C) u) := by
    unfold key
    rw [commonFace_eq (least C u h).1 (least C u h).2]
  have memS (s : Block) : s ∈ S ↔ ∃ C u, Q C ∧ s = parkBlock cs χ (D C) C u ∧ spanPts (pf χ (D C) u) ≤ Y := by
    simp only [S, Finset.mem_filter]
    constructor
    · rintro ⟨_, C, u, hC, rfl, hY⟩
      exact ⟨C, u, hC, rfl, (k C u hC) ▸ hY⟩
    · rintro ⟨C, u, hC, rfl, hY⟩
      have hm : (C, u) ∈ (gammaP χ m) ×ˢ (Finset.univ : Finset W) :=
        Finset.mem_product.2 ⟨present C hC, Finset.mem_univ _⟩
      have ha : parkBlock cs χ (D C) C u ∈ A := P1FCP.mem_image_any.2 ⟨(C, u), hm, rfl⟩
      refine ⟨ha, C, u, hC, rfl, ?_⟩
      rwa [k C u hC]
  have maps : ∀ s ∈ S, key s ∈ flatsBelow cs Y := by
    intro s hs
    obtain ⟨C, u, hC, rfl, hY⟩ := (memS s).1 hs
    rw [k C u hC, memFlatsBelow]
    exact ⟨flat C u hC, hY⟩
  have fiber (X : Space) (hX : X ∈ flatsBelow cs Y) :
      (↑(S.filter (fun s => key s = X)) : Set Block) =
        {s | ∃ C u, Q C ∧ s = parkBlock cs χ (D C) C u ∧ spanPts (pf χ (D C) u) = X} := by
    ext s
    rw [Finset.mem_coe, Finset.mem_filter, memS, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨C, u, hC, rfl, _⟩, hx⟩
      exact ⟨C, u, hC, rfl, (k C u hC).symm.trans hx⟩
    · rintro ⟨C, u, hC, rfl, hx⟩
      exact ⟨⟨C, u, hC, rfl, hx.symm ▸ ((memFlatsBelow cs X Y).1 hX).2⟩, (k C u hC).trans hx⟩
  have eS : (↑S : Set Block) = {s | ∃ C u, Q C ∧ s = parkBlock cs χ (D C) C u ∧
      spanPts (pf χ (D C) u) ≤ Y} := Set.ext memS
  rw [← eS, Set.ncard_coe_finset, Finset.card_eq_sum_card_fiberwise maps, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro X hX
  rw [← fiber X hX, Set.ncard_coe_finset]

theorem loc56_of_thm53d (flatCounts : THM53D) : LOC56 := by
  classical
  intro B W _ _ M _ _ _ cs hir χ m hm ρ hρ ρ' hρ'
  obtain ⟨μ, hμ, hsum⟩ := characteristicSum cs
  have hc := flatCounts B W M cs hir χ m hm ρ hρ ρ' hρ' μ hμ
  obtain ⟨_, _, _, fullCoset, fullAct, fullLeast, _, _, _, _⟩ :=
    P1BLK.unitProof_P1BLK.2.1 B W M cs hir χ m hm ρ hρ
  obtain ⟨_, _, _, _, _, posCoset, posAct, posLeast, _, _, _, _⟩ :=
    P1BLK.unitProof_P1BLK.2.2 B W M cs hir χ m hm ρ' hρ'
  have below (Y) (hY : P2T1.IsFlat cs Y) :
      ((blkF cs χ m ρ (fun X => X ≤ Y)).ncard : ℤ) = ((m : ℤ) * (P2L2.hC χ : ℤ) + 1) ^ Module.finrank ℝ Y ∧
      ((blkP cs χ m ρ' (fun X => X ≤ Y)).ncard : ℤ) = ((m : ℤ) * (P2L2.hC χ : ℤ) - 1) ^ Module.finrank ℝ Y := by
    have ef := ncardBelow cs χ (m := m) (Q := IsCl χ m) (D := Dset χ m ρ)
      (fun _ hC => hC.1) fullLeast
      (fun C u hC => spanPF_flat cs χ hir hm hC (P1F3R.Dset_sub' χ m ρ C) u) Y
    have ep := ncardBelow cs χ (m := m) (Q := fun C => IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs)
      (D := Dpos χ m ρ') (fun _ hC => hC.1.1) posLeast
      (fun C u hC => spanPF_flat cs χ hir hm hC.1 (dposSubset cs χ m ρ' C) u) Y
    refine ⟨ef.trans (?_ : (∑ X ∈ flatsBelow cs Y, ((blkF cs χ m ρ (fun Z => Z = X)).ncard : ℤ)) = _),
      ep.trans (?_ : (∑ X ∈ flatsBelow cs Y, ((blkP cs χ m ρ' (fun Z => Z = X)).ncard : ℤ)) = _)⟩
    · rw [← hsum Y hY]
      exact Finset.sum_congr rfl fun X hX => (hc X ((memFlatsBelow cs X Y).1 hX).1).1
    · rw [← hsum Y hY]
      exact Finset.sum_congr rfl fun X hX => (hc X ((memFlatsBelow cs X Y).1 hX).1).2
  refine ⟨below, ?_⟩
  intro Γ
  have hf := flatFixGam cs Γ
  have eF : {S | S ∈ blkF cs χ m ρ (fun _ => True) ∧ FixedBy cs Γ S} =
      blkF cs χ m ρ (fun X => X ≤ fixGam cs Γ) := by
    ext S
    constructor
    · rintro ⟨⟨C, u, hC, rfl, _⟩, hw⟩
      exact ⟨C, u, hC, rfl, (fixedBlock cs χ Γ u (fun v => fullCoset C u v hC)
        (fun g => (fullAct C u g hC).trans (actImageEq cs g _))).1 hw⟩
    · rintro ⟨C, u, hC, rfl, hle⟩
      exact ⟨⟨C, u, hC, rfl, trivial⟩,
        (fixedBlock cs χ Γ u (fun v => fullCoset C u v hC)
          (fun g => (fullAct C u g hC).trans (actImageEq cs g _))).2 hle⟩
  have eP : {S | S ∈ blkP cs χ m ρ' (fun _ => True) ∧ FixedBy cs Γ S} =
      blkP cs χ m ρ' (fun X => X ≤ fixGam cs Γ) := by
    ext S
    constructor
    · rintro ⟨⟨C, u, hC, rfl, _⟩, hw⟩
      exact ⟨C, u, hC, rfl, (fixedBlock cs χ Γ u (fun v => posCoset C u v hC)
        (fun g => (posAct C u g hC).trans (actImageEq cs g _))).1 hw⟩
    · rintro ⟨C, u, hC, rfl, hle⟩
      exact ⟨⟨C, u, hC, rfl, trivial⟩,
        (fixedBlock cs χ Γ u (fun v => posCoset C u v hC)
          (fun g => (posAct C u g hC).trans (actImageEq cs g _))).2 hle⟩
  rw [eF, eP]
  exact ⟨hf, below (fixGam cs Γ) hf⟩

end Incidence

section Contribution

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "V" => B →₀ ℝ
local notation "Λ" => V × ℕ
local notation "σ" => CoxeterSystem.geometricRepresentation cs
local notation "β" => F16.CoxeterMatrix.geometricForm M
local notation "q" => (Polynomial.X : Polynomial ℤ)

private theorem wfMul {f : Finset Λ} {v w : W} (hv : v ∈ WF cs χ f) (hw : w ∈ WF cs χ f) :
    v * w ∈ WF cs χ f :=
  (memClosureWF cs χ f _).1 ((Subgroup.closure ((WF cs χ f : Finset W) : Set W)).mul_mem
    ((memClosureWF cs χ f _).2 hv) ((memClosureWF cs χ f _).2 hw))

private theorem wfInv {f : Finset Λ} {v : W} (hv : v ∈ WF cs χ f) : v⁻¹ ∈ WF cs χ f :=
  (memClosureWF cs χ f _).1 ((Subgroup.closure ((WF cs χ f : Finset W) : Set W)).inv_mem
    ((memClosureWF cs χ f _).2 hv))

private theorem shortestTranslate (hir : IsIrreducible M) (f : Finset Λ) (u : W) :
    ∃ v ∈ WF cs χ f, ∀ r ∈ PhiP cs χ f, σ (u * v) r ∈ positiveRoots cs := by
  classical
  let Q := F18.CoxFactor.mk B M W cs χ hir
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image (WF cs χ f) (fun v => cs.length (u * v))
    ⟨1, (memWF cs χ).2 fun a ha => geometricRepresentation_one_apply cs _⟩
  refine ⟨v, hv, fun r hr => ?_⟩
  have hfix : rootRefl cs r ∈ WF cs χ f :=
    (memWF cs χ).2 fun a ha => (F73.RootApi.rootRefl_fix_iff cs hr.1.1 _).2 (hr.2 a ha)
  by_contra hn
  exact (not_lt_of_ge (hmin (v * rootRefl cs r) (wfMul cs χ hv hfix)))
    (by simpa only [mul_assoc] using HXFUSS.shorter Q (u * v) hr.1 hn)

private theorem onlyPositive {r : V} (hp : r ∈ positiveRoots cs) (hn : -r ∈ positiveRoots cs) : False := by
  apply root_ne_zero cs hp.1
  ext i
  exact le_antisymm (by simpa using hn.2 i) (hp.2 i)

private theorem wfOrth {f : Finset Λ} {r : V} {v : W} (hv : v ∈ WF cs χ f)
    (h : ∀ a ∈ f, β r (lamL χ a) = 0) : ∀ a ∈ f, β (σ v r) (lamL χ a) = 0 := by
  intro a ha
  rw [← (memWF cs χ).1 hv a ha, geometricForm_geometricRepresentation]
  exact h a ha

private theorem sheetSigns {f : Finset Λ} {w v : W}
    (hw : ∀ r ∈ PhiP cs χ f, σ w r ∈ positiveRoots cs) (hv : v ∈ WF cs χ f)
    {r : V} (hr : r ∈ PhiP cs χ f) : IsNegRoot cs (σ (w * v) r) ↔ IsNegRoot cs (σ v r) := by
  have horth := wfOrth cs χ hv hr.2
  have hroot := geometricRepresentation_mem_roots cs v hr.1.1
  rw [geometricRepresentation_mul_apply]
  constructor
  · intro hn
    apply (F73.RootApi.pos_or_neg_mem_positiveRoots cs hroot).resolve_left
    intro hp
    exact onlyPositive cs (hw _ ⟨hp, horth⟩) hn
  · intro hn
    have h := hw (-(σ v r)) ⟨hn, fun a ha => by rw [map_neg, LinearMap.neg_apply, horth a ha, neg_zero]⟩
    simpa only [IsNegRoot, map_neg] using h

open Classical in
private noncomputable def descentCount (f : Finset Λ) (v : W) : ℕ :=
  ((aPos cs).filter fun r => r ∈ PiF cs χ f ∧ IsNegRoot cs (σ v r)).card

private theorem restrictionCard {m : ℕ} (ρ : Λ → ℕ) (C : Finset Λ) (z : W)
    (walls : (↑((C \ Dset χ m ρ C).image (wallR cs (lamL χ) C)) : Set V) = PiF cs χ (Dset χ m ρ C))
    (inj : Set.InjOn (wallR cs (lamL χ) C) (↑C : Set Λ)) :
    (Tset cs χ m ρ C z).card = (Dset χ m ρ C).card + descentCount cs χ (Dset χ m ρ C) z := by
  classical
  let D := Dset χ m ρ C
  let g := wallR cs (lamL χ) C
  let N := (C \ D).filter fun k => IsNegRoot cs (σ z (g k))
  have hu : Tset cs χ m ρ C z = D ∪ N := by
    ext k
    simp only [P1FCP.mem_Tset, N, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, D, g]
    tauto
  have hd : Disjoint D N := Finset.disjoint_of_subset_right (Finset.filter_subset _ _) Finset.disjoint_sdiff
  have himage : N.image g = (aPos cs).filter fun r => r ∈ PiF cs χ D ∧ IsNegRoot cs (σ z r) := by
    ext r
    rw [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨hkd, hn⟩ := Finset.mem_filter.mp hk
      have hp : g k ∈ PiF cs χ D := walls ▸ Finset.mem_image_of_mem g hkd
      exact ⟨(F16.mem_aPos cs _).2 (Or.inl hp.1.1), hp, hn⟩
    · rintro ⟨_, hp, hn⟩
      have hr : r ∈ (↑((C \ D).image g) : Set V) := by rw [walls]; exact hp
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
      exact ⟨k, Finset.mem_filter.mpr ⟨hk, hn⟩, rfl⟩
  rw [hu, Finset.card_union_of_disjoint hd, descentCount, ← himage, Finset.card_image_of_injOn]
  exact inj.mono (fun _ hk => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hk).1).1)

open Classical in
private theorem repCoset (f : Finset Λ) {u v : W} (hv : v ∈ WF cs χ f) :
    (WF cs χ f).image (fun w => u * w) = (WF cs χ f).image (fun w => (u * v) * w) := by
  ext z
  simp only [Finset.mem_image]
  exact ⟨fun ⟨w, hw, he⟩ => ⟨v⁻¹ * w, wfMul cs χ (wfInv cs χ hv) hw, by simpa [mul_assoc] using he⟩,
    fun ⟨w, hw, he⟩ => ⟨v * w, wfMul cs χ hv hw, by simpa [mul_assoc] using he⟩⟩

open Classical in
private theorem fullPolynomial (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m)
    {ρ : Λ → ℕ} (hρ : IsLabOrd cs χ m ρ) (C : Finset Λ) (u : W) (hC : IsCl χ m C) :
    ∑ z ∈ (WF cs χ (Dset χ m ρ C)).image (fun v => u * v), q ^ (Tset cs χ m ρ C z).card =
      q ^ (Dset χ m ρ C).card * DesF cs χ (Dset χ m ρ C) := by
  let f := Dset χ m ρ C
  have hf : f ⊆ C := P1F3R.Dset_sub' χ m ρ C
  have walls := (P1MIN5.lem45_proved B W M cs hir χ m hm ρ hρ C f hC hf
    (P1F3R.minimal_of_D χ m ρ hρ C f hC (subset_refl _))).2
  have hinj : Set.InjOn (wallR cs (lamL χ) C) (↑C : Set Λ) := by
    intro a ha b hb eq
    by_contra hab
    have h1 := P1MIN2.l44_proved B W M cs hir χ m hm C hC a ha
    have h2 := P1MIN2.l44_proved B W M cs hir χ m hm C hC b hb
    exact h1.2.2 (eq ▸ h2.2.1 a ha hab)
  obtain ⟨v, hv, hpos⟩ := shortestTranslate cs χ hir f u
  change (∑ z ∈ (WF cs χ f).image (fun v => u * v), q ^ (Tset cs χ m ρ C z).card) = _
  rw [repCoset cs χ f hv, Finset.sum_image (mul_right_injective (u * v)).injOn,
    DesF, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  rw [restrictionCard cs χ ρ C ((u * v) * w) walls hinj, pow_add]
  change q ^ f.card * q ^ descentCount cs χ f ((u * v) * w) = q ^ f.card * q ^ descentCount cs χ f w
  congr 2
  unfold descentCount
  congr 1
  ext r
  simp only [Finset.mem_filter]
  exact and_congr_right fun _ => and_congr_right fun hr => sheetSigns cs χ hpos hw hr.1

private def nonnegativeCombination (S : Set V) (r : V) : Prop :=
  ∃ (s : Finset V) (c : V → ℝ), (↑s : Set V) ⊆ S \ {r} ∧ (∀ x ∈ s, 0 ≤ c x) ∧
    r = ∑ x ∈ s, c x • x

private theorem combinationMap (w : W) {S T : Set V} (h : ∀ x, x ∈ S ↔ σ w x ∈ T) (r : V) :
    nonnegativeCombination S r → nonnegativeCombination T (σ w r) := by
  classical
  rintro ⟨s, c, hs, hc, hr⟩
  refine ⟨s.image (σ w), fun x => c (σ w⁻¹ x), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.1 (Finset.mem_coe.1 hx)
    exact ⟨(h a).1 (hs ha).1, fun he => (hs ha).2 ((geometricRepresentation_apply_injective cs w) he)⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.1 hx
    simpa only [geometricRepresentation_inv_apply_apply] using hc a ha
  · rw [Finset.sum_image (geometricRepresentation_apply_injective cs w).injOn]
    conv_lhs => rw [hr, map_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp only [map_smul, geometricRepresentation_inv_apply_apply]

private theorem piMap (w : W) {ψ : Bicolouring cs} {f f' : Finset Λ}
    (h : ∀ r, r ∈ PhiP cs χ f ↔ σ w r ∈ PhiP cs ψ f') (r : V) :
    r ∈ PiF cs χ f ↔ σ w r ∈ PiF cs ψ f' := by
  change (_ ∧ ¬ nonnegativeCombination (PhiP cs χ f) r) ↔
    (_ ∧ ¬ nonnegativeCombination (PhiP cs ψ f') (σ w r))
  rw [h r]
  apply and_congr_right
  intro _
  have h' (a : V) : a ∈ PhiP cs ψ f' ↔ σ w⁻¹ a ∈ PhiP cs χ f := by
    rw [h, geometricRepresentation_apply_inv_apply]
  refine not_congr ⟨combinationMap cs w h r, fun hr => ?_⟩
  simpa only [geometricRepresentation_inv_apply_apply] using combinationMap cs w⁻¹ h' _ hr

private theorem phiMap (w : W) {ψ : Bicolouring cs} {f f' : Finset Λ}
    (ortho : ∀ r : V, (∀ a ∈ f, β r (lamL χ a) = 0) ↔ (∀ a ∈ f', β (σ w r) (lamL ψ a) = 0))
    (pos : ∀ r ∈ PhiP cs χ f, σ w r ∈ positiveRoots cs) (r : V) :
    r ∈ PhiP cs χ f ↔ σ w r ∈ PhiP cs ψ f' := by
  refine ⟨fun hr => ⟨pos r hr, (ortho r).1 hr.2⟩, fun hr => ⟨?_, (ortho r).2 hr.2⟩⟩
  have hroot := geometricRepresentation_mem_roots cs w⁻¹ hr.1.1
  rw [geometricRepresentation_inv_apply_apply] at hroot
  apply (F73.RootApi.pos_or_neg_mem_positiveRoots cs hroot).resolve_right
  intro hn
  have hp := pos (-r) ⟨hn, fun a ha => by
    rw [map_neg, LinearMap.neg_apply, (ortho r).2 hr.2 a ha, neg_zero]⟩
  rw [map_neg] at hp
  exact onlyPositive cs hr.1 hp

open Classical in
private theorem descentMap (w : W) {ψ : Bicolouring cs} {f f' : Finset Λ}
    (ortho : ∀ r : V, (∀ a ∈ f, β r (lamL χ a) = 0) ↔ (∀ a ∈ f', β (σ w r) (lamL ψ a) = 0))
    (pos : ∀ r ∈ PhiP cs χ f, σ w r ∈ positiveRoots cs)
    (gv : ∀ v, v ∈ WF cs χ f ↔ MulAut.conj w v ∈ WF cs ψ f') : DesF cs χ f = DesF cs ψ f' := by
  let e := MulAut.conj w
  have hG : (WF cs χ f).image e = WF cs ψ f' := by
    ext v
    constructor
    · intro hv
      obtain ⟨u, hu, rfl⟩ := P1FCP.mem_image_any.1 hv
      exact (gv u).1 hu
    · intro hv
      exact P1FCP.mem_image_any.2 ⟨e.symm v, (gv _).2 (show e (e.symm v) ∈ _ from
        (e.apply_symm_apply v).symm ▸ hv), e.apply_symm_apply v⟩
  unfold DesF
  rw [← hG, Finset.sum_image e.injective.injOn]
  apply Finset.sum_congr rfl
  intro v hv
  let A := (aPos cs).filter (fun r => r ∈ PiF cs χ f ∧ IsNegRoot cs (σ v r))
  let A' := (aPos cs).filter (fun r => r ∈ PiF cs ψ f' ∧ IsNegRoot cs (σ (e v) r))
  have neg (r : V) (hr : r ∈ PiF cs χ f) :
      IsNegRoot cs (σ v r) ↔ IsNegRoot cs (σ (e v) (σ w r)) := by
    change IsNegRoot cs (σ v r) ↔ IsNegRoot cs (σ (w * v * w⁻¹) (σ w r))
    rw [geometricRepresentation_mul_apply, geometricRepresentation_mul_apply,
      geometricRepresentation_inv_apply_apply]
    have ho (a) (ha : a ∈ f) : β (-(σ v r)) (lamL χ a) = 0 := by
      rw [map_neg, LinearMap.neg_apply, wfOrth cs χ hv hr.1.2 a ha, neg_zero]
    change -(σ v r) ∈ positiveRoots cs ↔ -(σ w (σ v r)) ∈ positiveRoots cs
    calc
      _ ↔ σ w (-(σ v r)) ∈ positiveRoots cs :=
        ⟨fun h => (phiMap cs χ w ortho pos (-(σ v r))).1 ⟨h, ho⟩ |>.1,
          fun h => (phiMap cs χ w ortho pos (-(σ v r))).2 ⟨h, (ortho _).1 ho⟩ |>.1⟩
      _ ↔ _ := by rw [map_neg]
  have key (r : V) : r ∈ A ↔ σ w r ∈ A' := by
    constructor
    · intro h
      obtain ⟨_, hp, hn⟩ := P1FCP.mem_filter_any.1 h
      have hp' := (piMap cs χ w (phiMap cs χ w ortho pos) r).1 hp
      exact P1FCP.mem_filter_any.2 ⟨(F16.mem_aPos cs _).2 (Or.inl hp'.1.1), hp', (neg r hp).1 hn⟩
    · intro h
      obtain ⟨_, hp, hn⟩ := P1FCP.mem_filter_any.1 h
      have hp' := (piMap cs χ w (phiMap cs χ w ortho pos) r).2 hp
      exact P1FCP.mem_filter_any.2 ⟨(F16.mem_aPos cs _).2 (Or.inl hp'.1.1), hp', (neg r hp').2 hn⟩
  have hA : A.image (σ w) = A' := by
    ext r
    constructor
    · intro h
      obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.1 h
      exact (key a).1 ha
    · intro h
      have he := geometricRepresentation_apply_inv_apply cs w r
      exact P1FCP.mem_image_any.2 ⟨σ w⁻¹ r, (key _).2 (he.symm ▸ h), he⟩
  have hcard := (Finset.card_image_of_injective A (geometricRepresentation_apply_injective cs w)).symm.trans
    (congrArg Finset.card hA)
  exact congrArg (fun n => q ^ n) hcard

open Classical in
private theorem pullbackCard {m : ℕ} (hm : 1 ≤ m) {C K : Finset Λ}
    (hC : C ⊆ labelsM cs m) (hK : K ⊆ C.image (P1T51B.H χ m)) :
    (C.filter (fun a => P1T51B.H χ m a ∈ K)).card = K.card := by
  let H := P1T51B.H χ m
  let R := C.filter (fun a => H a ∈ K)
  have img : R.image H = K := by
    ext b
    constructor
    · intro hb
      obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.1 hb
      exact (P1FCP.mem_filter_any.1 ha).2
    · intro hb
      obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.1 (hK hb)
      exact P1FCP.mem_image_any.2 ⟨a, P1FCP.mem_filter_any.2 ⟨ha, hb⟩, rfl⟩
  have inj : Set.InjOn H (↑R : Set Λ) := by
    intro a ha b hb e
    exact HXP1T51BAux.halfStep_injOn χ hm (hC (P1FCP.mem_filter_any.1 ha).1)
      (hC (P1FCP.mem_filter_any.1 hb).1) e
  exact (Finset.card_image_of_injOn inj).symm.trans (congrArg Finset.card img)

open Classical in
private theorem positivePolynomial (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m)
    {ρ : Λ → ℕ} (hρ : IsLabOrd cs (P1T51B.swapC χ) m ρ) (C : Finset Λ) (u : W)
    (hC : IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) :
    ∑ z ∈ (WF cs χ (Dpos χ m ρ C)).image (fun v => u * v),
        q ^ (C.filter (fun a => P1T51B.H χ m a ∈
          Tset cs (P1T51B.swapC χ) m ρ (C.image (P1T51B.H χ m)) (z * χ.prod false))).card =
      q ^ (Dpos χ m ρ C).card * DesF cs χ (Dpos χ m ρ C) := by
  let ψ := P1T51B.swapC χ
  let H := P1T51B.H χ m
  let C' := C.image H
  let f := Dpos χ m ρ C
  let f' := Dset ψ m ρ C'
  let k := χ.prod false
  have kk : k * k = 1 := HXP1T51BAux.Half.prod_mul_self χ false
  have hL := HXP1T51BAux.P1MIN3.cl_sub_labels hC.1
  have hC' := (HXP1T51BAux.halfStep_cluster_iff χ hm hL).2 hC.1
  have hf : f ⊆ C := dposSubset cs χ m ρ C
  have hf' : f' ⊆ C' := P1F3R.Dset_sub' ψ m ρ C'
  have key (a : Λ) : a ∈ f ↔ a ∈ C ∧ H a ∈ f' := by
    rw [show f = Dpos χ m ρ C from rfl, Dpos, P1FCP.mem_filter_any]
    exact and_congr_right fun _ => Iff.of_eq (congrArg (fun S => H a ∈ Dset ψ m ρ S) (imageDecEq H C))
  have fimage : f.image H = f' := by
    ext b
    constructor
    · intro hb
      obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.1 hb
      exact ((key a).1 ha).2
    · intro hb
      obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.1 (hf' hb)
      exact P1FCP.mem_image_any.2 ⟨a, (key a).2 ⟨ha, hb⟩, rfl⟩
  have hinj : Set.InjOn H (↑f : Set Λ) := by
    intro a ha b hb e
    exact HXP1T51BAux.halfStep_injOn χ hm (hL (hf ha)) (hL (hf hb)) e
  have hcard : f.card = f'.card :=
    (Finset.card_image_of_injOn hinj).symm.trans (congrArg Finset.card fimage)
  obtain ⟨v, hv, hpos⟩ := shortestTranslate cs χ hir f k
  let w := k * v
  have point (a) (ha : a ∈ f) :
      lamL ψ (H a) = σ w (lamL χ a) ∨ lamL ψ (H a) = -σ w (lamL χ a) := by
    rw [show w = k * v from rfl, geometricRepresentation_mul_apply, (memWF cs χ).1 hv a ha]
    exact HXP1T51BAux.positive_halfStep χ (hC.2 a (hf ha))
  have horth (r : V) : (∀ a ∈ f, β r (lamL χ a) = 0) ↔ (∀ a ∈ f', β (σ w r) (lamL ψ a) = 0) := by
    have eq (a) (ha : a ∈ f) : β r (lamL χ a) = 0 ↔ β (σ w r) (lamL ψ (H a)) = 0 := by
      rcases point a ha with h | h
      · rw [h, geometricForm_geometricRepresentation]
      · rw [h, map_neg, geometricForm_geometricRepresentation, neg_eq_zero]
    refine ⟨?_, fun h a ha => (eq a ha).2 (h _ (fimage ▸ Finset.mem_image_of_mem H ha))⟩
    intro h b hb
    obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.1 (fimage.symm ▸ hb)
    exact (eq a ha).1 (h a ha)
  have hg (g : W) : g ∈ WF cs χ f ↔ MulAut.conj w g ∈ WF cs ψ f' := by
    rw [memWF, memWF]
    have eq (a) (ha : a ∈ f) : σ g (lamL χ a) = lamL χ a ↔
        σ (MulAut.conj w g) (lamL ψ (H a)) = lamL ψ (H a) := by
      change _ ↔ σ (w * g * w⁻¹) (lamL ψ (H a)) = lamL ψ (H a)
      rcases point a ha with h | h
      · rw [h, geometricRepresentation_mul_apply, geometricRepresentation_mul_apply,
          geometricRepresentation_inv_apply_apply,
          (geometricRepresentation_apply_injective cs w).eq_iff]
      · rw [h, map_neg, neg_inj, geometricRepresentation_mul_apply, geometricRepresentation_mul_apply,
          geometricRepresentation_inv_apply_apply,
          (geometricRepresentation_apply_injective cs w).eq_iff]
    refine ⟨?_, fun h a ha => (eq a ha).2 (h _ (fimage ▸ Finset.mem_image_of_mem H ha))⟩
    intro h b hb
    obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.1 (fimage.symm ▸ hb)
    exact (eq a ha).1 (h a ha)
  have hDes := descentMap cs χ w horth hpos hg
  have hG : WF cs χ f = (WF cs ψ f').image (fun g => k * g * k) :=
    P1BLK.unitProof_P1BLK.2.2 B W M cs hir χ m hm ρ hρ |>.1 C hC
  have tcard (z : W) : (C.filter (fun a => H a ∈ Tset cs ψ m ρ C' (z * k))).card =
      (Tset cs ψ m ρ C' (z * k)).card := pullbackCard cs χ hm hL (P1FCP.Tset_sub cs ψ m ρ C' _)
  change (∑ z ∈ (WF cs χ f).image (fun v => u * v), q ^ (C.filter (fun a => H a ∈ Tset cs ψ m ρ C' (z * k))).card) = _
  calc
    _ = ∑ z ∈ (WF cs χ f).image (fun v => u * v), q ^ (Tset cs ψ m ρ C' (z * k)).card := by
      exact Finset.sum_congr rfl fun z _ => congrArg (fun n => q ^ n) (tcard z)
    _ = ∑ z ∈ (WF cs ψ f').image (fun g => (u * k) * g), q ^ (Tset cs ψ m ρ C' z).card := by
      rw [hG, Finset.image_image, Finset.sum_image (mul_right_injective (u * k)).injOn, Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro g _
        have e : (u * (k * g * k)) * k = (u * k) * g := by
          calc
            _ = (u * k) * g * (k * k) := by group
            _ = _ := by rw [kk, mul_one]
        rw [Function.comp_apply, e]
      · intro a _ b _ eq
        exact mul_left_cancel (mul_right_cancel (mul_left_cancel eq))
    _ = _ := by
      rw [hcard, hDes]
      exact fullPolynomial cs ψ hir hm hρ C' (u * k) hC'

theorem blockContribution : CONTR := by
  classical
  intro B W _ _ M _ _ _ cs hir χ m hm ρ hρ ρ' hρ'
  constructor
  · intro C u hC
    rw [finrankPF cs χ hir hm (P1FCP.gammaP_sub χ m hC.1 (P1F3R.Dset_sub' χ m ρ C))]
    rw [imageDecEq (fun v : W => u * v) (WF cs χ (Dset χ m ρ C)) (d' := Classical.decEq W)]
    exact fullPolynomial cs χ hir hm hρ C u hC
  · intro C u hC
    rw [finrankPF cs χ hir hm (P1FCP.gammaP_sub χ m hC.1.1 (dposSubset cs χ m ρ' C))]
    rw [imageDecEq (fun v : W => u * v) (WF cs χ (Dpos χ m ρ' C)) (d' := Classical.decEq W)]
    exact positivePolynomial cs χ hir hm hρ' C u hC

end Contribution

end HXP1BLCAAux

theorem P1BLCA.unitProof_P1BLCA : P1BLCA.UNIT_P1BLCA := by
  refine ⟨?_, HXP1BLCAAux.blockContribution⟩
  intro flatCounts
  have localCounts := HXP1BLCAAux.loc56_of_thm53d flatCounts
  exact ⟨localCounts, HXP1BLCAAux.park58_of_loc56 localCounts⟩

theorem P1BLC.unitProof_P1BLC : P1BLC.UNIT_P1BLC := by
  have h2 : P1FLM.HKZ → P1BLC.THM53D := P1BLC2.unitProof_P1BLC2
  have hA : (P1BLC.THM53D → P1BLC.LOC56 ∧ P1BLC.PARK58) ∧ P1BLC.CONTR := P1BLCA.unitProof_P1BLCA
  unfold P1BLC.UNIT_P1BLC
  exact ⟨fun hkz => ⟨h2 hkz, hA.1 (h2 hkz)⟩, hA.2⟩
