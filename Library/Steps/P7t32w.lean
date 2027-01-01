/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P7t32
public import Library.Steps.P1c75ars

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7T32W

open F1 F16 FUSS P1OF P1HOM P1REL

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- `G = W_{X_D}`, `D = D(C)`: -/
noncomputable def Gsub (cs : CoxeterSystem M W) (κ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (C : Finset ((B →₀ ℝ) × ℕ)) : Subgroup W :=
  Subgroup.closure ((P1C53B.WF cs κ (Dset κ m ρ C) : Finset W) : Set W)

/-- The induced module `Ind_G^W det`. -/
abbrev IndDet (cs : CoxeterSystem M W) (G : Subgroup W) : Type :=
  Representation.IndV G.subtype (P1FILT.detRep cs G)

/-- The action of `W` on `Ind_G^W det`. -/
noncomputable abbrev indAct (cs : CoxeterSystem M W) (G : Subgroup W) (w : W) : IndDet cs G →ₗ[ℤ] IndDet cs G :=
  Representation.ind G.subtype (P1FILT.detRep cs G) w

/-- (c): the relative homology of `(Σ_k, Σ_{k-1})` over `ℤ` is concentrated in degree `n - 1`, where it is
`Ind_G^W det`, one generator for each block. -/
def RELC (cs : CoxeterSystem M W) (κ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop) : Prop :=
  ∀ C : Finset ((B →₀ ℝ) × ℕ), Fam C →
    -- the relative boundary squares to zero
    (∀ d, relBdy cs κ m ρ Fam C (relBdy cs κ m ρ Fam C d) = 0) ∧
    -- every relative cycle outside degree n - 1 is a relative boundary
    (∀ k : ℤ, k ≠ (Fintype.card B : ℤ) - 1 → ∀ c, IsRelCh κ ρ Fam C k c → relBdy cs κ m ρ Fam C c = 0 →
      ∃ d, IsRelCh κ ρ Fam C (k + 1) d ∧ relBdy cs κ m ρ Fam C d = c) ∧
    -- there are no relative n-chains, so in degree n - 1 the homology is the group of relative cycles
    (∀ d, IsRelCh κ ρ Fam C (Fintype.card B : ℤ) d → d = 0) ∧
    -- the group of relative (n-1)-cycles is stable under W and is Ind_G^W det
    ∃ Z : Submodule ℤ (Finset (FussVtx B) → ℚ),
      (∀ c, c ∈ Z ↔ IsRelCh κ ρ Fam C ((Fintype.card B : ℤ) - 1) c ∧ relBdy cs κ m ρ Fam C c = 0) ∧
      (∀ (w : W), ∀ c ∈ Z, actCh cs w c ∈ Z) ∧
      ∃ e : Z ≃ₗ[ℤ] IndDet cs (Gsub cs κ m ρ C),
        (∀ (w : W) (z z' : Z), (z' : Finset (FussVtx B) → ℚ) = actCh cs w z →
          e z' = indAct cs (Gsub cs κ m ρ C) w (e z)) ∧
        (∀ (u : W) (z : Z), (z : Finset (FussVtx B) → ℚ) = aB cs κ m ρ C u →
          e z = ((-1 : ℤ) ^ cs.length u) •
            Representation.IndV.mk (Gsub cs κ m ρ C).subtype (P1FILT.detRep cs (Gsub cs κ m ρ C)) u⁻¹ 1)

/-- The index of the blocks: a cluster of the family and a left coset of its group `G`. -/
abbrev Blocks (cs : CoxeterSystem M W) (κ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop) : Type _ :=
  (C : {C : Finset ((B →₀ ℝ) × ℕ) // Fam C}) × (W ⧸ Gsub cs κ m ρ C.1)

/-- (d): the homology of `Σ` over `ℤ` is free, concentrated in degree `n - 1`, of rank the number of blocks, with a
`W`-stable filtration whose subquotients are the modules `Ind_{G_k}^W det`. -/
def TOPD (cs : CoxeterSystem M W) (κ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop) : Prop :=
  -- the boundary squares to zero, and every face of Σ is a face of the complex `cpfL` whose boundary `bdCh` is
  (∀ d, bdCh cs κ m ρ (bdCh cs κ m ρ d) = 0) ∧
  (∀ S, InAll κ Fam S → S ∈ cpfL cs κ m) ∧
  -- every cycle of Σ outside degree n - 1 is a boundary
  (∀ k : ℤ, k ≠ (Fintype.card B : ℤ) - 1 → ∀ c, IsSigCh κ Fam k c → bdCh cs κ m ρ c = 0 →
    ∃ d, IsSigCh κ Fam (k + 1) d ∧ bdCh cs κ m ρ d = c) ∧
  -- there are no n-chains, so in degree n - 1 the homology is the group of top cycles
  (∀ d, IsSigCh κ Fam (Fintype.card B : ℤ) d → d = 0) ∧
  -- the blocks: (C, uG) indexes them, without repetition
  (∀ (C C' : Finset ((B →₀ ℝ) × ℕ)) (u u' : W), Fam C → Fam C' →
    (P1BLK.parkBlock cs κ (Dset κ m ρ C) C u = P1BLK.parkBlock cs κ (Dset κ m ρ C') C' u' ↔
      C = C' ∧ u⁻¹ * u' ∈ Gsub cs κ m ρ C)) ∧
  -- the label order is a strict total order on the family, with a last cluster
  (∀ C C', Fam C → Fam C' → C ≠ C' → lexLt ρ C C' ∨ lexLt ρ C' C) ∧
  ∃ Z : Submodule ℤ (Finset (FussVtx B) → ℚ),
    (∀ c, c ∈ Z ↔ IsSigCh κ Fam ((Fintype.card B : ℤ) - 1) c ∧ bdCh cs κ m ρ c = 0) ∧
    (∀ (w : W), ∀ c ∈ Z, actCh cs w c ∈ Z) ∧
    -- free of rank the number of blocks, with w β_B = det(w) β_{wB}
    Module.Free ℤ Z ∧ Module.Finite ℤ Z ∧ Module.finrank ℤ Z = Nat.card (Blocks cs κ m ρ Fam) ∧
    (∃ b : Module.Basis (Blocks cs κ m ρ Fam) ℤ Z,
      ∀ (w : W) (C : {C // Fam C}) (q : W ⧸ Gsub cs κ m ρ C.1),
        actCh cs w (b ⟨C, q⟩ : Finset (FussVtx B) → ℚ) =
          ((-1 : ℚ) ^ cs.length w) • (b ⟨C, w • q⟩ : Finset (FussVtx B) → ℚ)) ∧
    -- the filtration: F C the top cycles of Σ_k, P C those of Σ_{k-1}
    ∃ F P : Finset ((B →₀ ℝ) × ℕ) → Submodule ℤ Z,
      (∀ C (z : Z), z ∈ F C ↔ ∀ S, (z : Finset (FussVtx B) → ℚ) S ≠ 0 → InSig κ ρ Fam C S) ∧
      (∀ C (z : Z), z ∈ P C ↔ ∀ S, (z : Finset (FussVtx B) → ℚ) S ≠ 0 → InPrev κ ρ Fam C S) ∧
      (∃ Cs, Fam Cs ∧ (∀ C, Fam C → C ≠ Cs → lexLt ρ C Cs) ∧ F Cs = ⊤) ∧
      ∀ C : Finset ((B →₀ ℝ) × ℕ), Fam C →
        P C ≤ F C ∧
        (∀ (w : W) (z z' : Z), (z' : Finset (FussVtx B) → ℚ) = actCh cs w z →
          (z ∈ F C → z' ∈ F C) ∧ (z ∈ P C → z' ∈ P C)) ∧
        (∀ C', Fam C' → lexLt ρ C' C → F C' ≤ P C) ∧
        (∀ C', Fam C' → lexLt ρ C' C → (∀ E, Fam E → lexLt ρ E C → E = C' ∨ lexLt ρ E C') → P C = F C') ∧
        ((∀ C', Fam C' → ¬ lexLt ρ C' C) → P C = ⊥) ∧
        -- F C / P C is Ind_G^W det
        ∃ f : F C →ₗ[ℤ] IndDet cs (Gsub cs κ m ρ C),
          Function.Surjective f ∧ (∀ z : F C, f z = 0 ↔ (z : Z) ∈ P C) ∧
          (∀ (w : W) (z z' : F C),
            ((z' : Z) : Finset (FussVtx B) → ℚ) = actCh cs w ((z : Z) : Finset (FussVtx B) → ℚ) →
              f z' = indAct cs (Gsub cs κ m ρ C) w (f z))

/-- Theorem 3.2, (a) to (d), for one frame `(κ, ρ, Fam)`. -/
def WHOLE (cs : CoxeterSystem M W) (κ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop) : Prop :=
  P7T32.ATT cs κ m ρ Fam ∧ RELC cs κ m ρ Fam ∧ TOPD cs κ m ρ Fam

/-- **Theorem 3.2 of the earlier paper on parabolic geometry and homology**, whole, both complexes (the positive one in the exchanged frame), irreducible `W`. -/
def UNIT_P7T32W : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
    ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ' →
      (∀ S, InAll χ (IsCl χ m) S ↔ S ∈ cpfL cs χ m) ∧
      WHOLE cs χ m ρ (IsCl χ m) ∧ WHOLE cs (P1T51B.swapC χ) m ρ' (P1HOM.Fam χ m)

end P7T32W

namespace HXP7T32W

open F1 F16 FUSS P1OF P1HOM P1REL P7T32W
open private positive_admissible boundary_square from Library.Steps.P1hom
open private restr_boundary from Library.Steps.P1rel
open private memBlock pfLe meetingBlock wfMul from Library.Steps.P1blk

attribute [local instance] FUSS.FussVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
variable {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {κ : Bicolouring cs}
variable {m : ℕ} {ρ : (B →₀ ℝ) × ℕ → ℕ} {Fam : Finset ((B →₀ ℝ) × ℕ) → Prop}

/-! ### signs -/

private noncomputable def sg (cs : CoxeterSystem M W) (w : W) : ℤ := (-1) ^ cs.length w

private theorem sg_mul (x y : W) : sg cs (x * y) = sg cs x * sg cs y := by
  unfold sg
  have hm : cs.length (x * y) % 2 = (cs.length x + cs.length y) % 2 := cs.length_mul_mod_two _ _
  rw [← pow_add, neg_one_pow_eq_pow_mod_two (n := cs.length (x * y)), hm, ← neg_one_pow_eq_pow_mod_two]

private theorem sg_inv (x : W) : sg cs x⁻¹ = sg cs x := by
  unfold sg
  rw [cs.length_inv]

private theorem sg_sq (x : W) : sg cs x * sg cs x = 1 := by
  unfold sg
  rw [← pow_add]
  exact Even.neg_one_pow ⟨_, rfl⟩

private theorem sg_cast (x : W) : ((sg cs x : ℤ) : ℚ) = (-1 : ℚ) ^ cs.length x := by
  simp [sg]

private theorem detRep_apply (G : Subgroup W) (g : G) (n : ℤ) : P1FILT.detRep cs G g n = sg cs (g : W) * n := by
  change (-1 : ℤ) ^ cs.length (g : W) • n = sg cs g * n
  rw [smul_eq_mul]
  rfl

/-! ### the group `G` -/

private theorem memGsub {C : Finset ((B →₀ ℝ) × ℕ)} {g : W} :
    g ∈ Gsub cs κ m ρ C ↔ g ∈ P1C53B.WF cs κ (Dset κ m ρ C) := by
  constructor
  · intro h
    refine Subgroup.closure_induction (p := fun x _ => x ∈ P1C53B.WF cs κ (Dset κ m ρ C))
      (fun x hx => hx) ?_ ?_ ?_ h
    · simp [P1C53B.WF]
    · intro x y _ _ hx hy
      exact wfMul κ hx hy
    · intro x _ hx
      simp only [P1C53B.WF, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      intro a ha
      have h1 := congrArg (CoxeterSystem.geometricRepresentation cs x⁻¹) (hx a ha)
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one] at h1
      exact h1.symm
  · intro h
    exact Subgroup.subset_closure h

/-! ### the label order -/

private theorem lexTrans {A C D : Finset ((B →₀ ℝ) × ℕ)} (h : lexLt ρ A C) (g : lexLt ρ C D) :
    lexLt ρ A D := by
  unfold lexLt at *
  exact List.lex_lt.mpr ((List.lex_lt.mp h).trans (List.lex_lt.mp g))

/-! ### what the family needs -/

private structure Good (cs : CoxeterSystem M W) (κ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop) : Prop where
  lab : IsLabOrd cs κ m ρ
  cl : ∀ C, Fam C → IsCl κ m C
  fac : FAC711 cs κ m ρ Fam
  rel : REL713 cs κ m ρ Fam
  law : REL712 cs κ m ρ Fam
  red : RED714 cs κ m ρ Fam
  intb : P1INTB.INTBAS cs κ m ρ Fam
  xf : P1FILTX.XFILT cs κ m ρ Fam

private theorem total (h : Good cs κ m ρ Fam) {C C' : Finset ((B →₀ ℝ) × ℕ)} (hC : Fam C) (hC' : Fam C')
    (hne : C ≠ C') : lexLt ρ C C' ∨ lexLt ρ C' C :=
  HXP1T51BAux.P1MIN3.lexLt_total h.lab (HXP1T51BAux.P1MIN3.cl_sub_labels (h.cl C hC))
    (HXP1T51BAux.P1MIN3.cl_sub_labels (h.cl C' hC')) hne

private theorem famFinite (h : Good cs κ m ρ Fam) : Finite {C : Finset ((B →₀ ℝ) × ℕ) // Fam C} := by
  have : Set.Finite {C : Finset ((B →₀ ℝ) × ℕ) | Fam C} :=
    Set.Finite.subset (labelsM cs m).powerset.finite_toSet fun C hC => by
      simpa using HXP1T51BAux.P1MIN3.cl_sub_labels (h.cl C hC)
  exact this.to_subtype

private theorem facetCard (h : Good cs κ m ρ Fam) {C : Finset ((B →₀ ℝ) × ℕ)} (hC : Fam C) (z : W) :
    (pf κ C z).card = Fintype.card B := by
  rw [P1FCP.pf_card]
  exact (h.cl C hC).2

private theorem inAllCard (h : Good cs κ m ρ Fam) {S : Finset (FussVtx B)} (hS : InAll κ Fam S) :
    S.card ≤ Fintype.card B := by
  obtain ⟨C, z, hC, hSC⟩ := hS
  exact (Finset.card_le_card hSC).trans_eq (facetCard h hC z)

private theorem sigAll {C : Finset ((B →₀ ℝ) × ℕ)} {S : Finset (FussVtx B)} (hS : InSig κ ρ Fam C S) :
    InAll κ Fam S := by
  obtain ⟨A, z, hA, _, hs⟩ := hS
  exact ⟨A, z, hA, hs⟩

private theorem prevIff {C : Finset ((B →₀ ℝ) × ℕ)} {T : Finset (FussVtx B)} :
    InPrev κ ρ Fam C T ↔ ∃ A : Finset ((B →₀ ℝ) × ℕ), ∃ z : W, Fam A ∧ lexLt ρ A C ∧ T ⊆ pf κ A z := by
  constructor
  · rintro ⟨_, ⟨A, z, hA, hAC, rfl⟩, hT⟩
    exact ⟨A, z, hA, hAC, hT⟩
  · rintro ⟨A, z, hA, hAC, hT⟩
    exact ⟨pf κ A z, ⟨A, z, hA, hAC, rfl⟩, hT⟩

private theorem prevSig {C : Finset ((B →₀ ℝ) × ℕ)} {T : Finset (FussVtx B)} (hT : InPrev κ ρ Fam C T) :
    InSig κ ρ Fam C T := by
  obtain ⟨A, z, hA, hAC, hs⟩ := prevIff.mp hT
  exact ⟨A, z, hA, Or.inr hAC, hs⟩

private theorem sigPrev {C' C : Finset ((B →₀ ℝ) × ℕ)} (hlt : lexLt ρ C' C) {T : Finset (FussVtx B)}
    (hT : InSig κ ρ Fam C' T) : InPrev κ ρ Fam C T := by
  obtain ⟨A, z, hA, hAC, hs⟩ := hT
  refine prevIff.mpr ⟨A, z, hA, ?_, hs⟩
  rcases hAC with rfl | hAC
  · exact hlt
  · exact lexTrans hAC hlt

/-! ### the action on faces -/

private theorem actCh_eq (w : W) (c : Finset (FussVtx B) → ℚ) (S : Finset (FussVtx B)) :
    actCh cs w c S = c (S.image (P1BLK.actVtx cs w⁻¹)) := by
  unfold actCh
  refine congrArg c ?_
  ext x
  simp only [Finset.mem_image]
  rfl

private theorem actImage (w : W) (S : Finset (FussVtx B)) :
    (S.image (P1BLK.actVtx cs w⁻¹)).image (P1BLK.actVtx cs w) = S := by
  rw [Finset.image_image]
  refine (Finset.image_congr ?_).trans Finset.image_id
  intro x _
  obtain ⟨r, c, p⟩ := x
  simp only [Function.comp, P1BLK.actVtx, id]
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl

private theorem pfAct (w z : W) (f : Finset ((B →₀ ℝ) × ℕ)) :
    pf κ f (w * z) = (pf κ f z).image (P1BLK.actVtx cs w) :=
  P1FCP.pf_mul cs κ f w z

private theorem sigAct (w : W) {C : Finset ((B →₀ ℝ) × ℕ)} {S : Finset (FussVtx B)}
    (hS : InSig κ ρ Fam C (S.image (P1BLK.actVtx cs w⁻¹))) : InSig κ ρ Fam C S := by
  obtain ⟨A, z, hA, hAC, hs⟩ := hS
  refine ⟨A, w * z, hA, hAC, ?_⟩
  rw [pfAct, ← actImage (cs := cs) w S]
  exact Finset.image_subset_image hs

private theorem prevAct (w : W) {C : Finset ((B →₀ ℝ) × ℕ)} {S : Finset (FussVtx B)}
    (hS : InPrev κ ρ Fam C (S.image (P1BLK.actVtx cs w⁻¹))) : InPrev κ ρ Fam C S := by
  obtain ⟨A, z, hA, hAC, hs⟩ := prevIff.mp hS
  refine prevIff.mpr ⟨A, w * z, hA, hAC, ?_⟩
  rw [pfAct, ← actImage (cs := cs) w S]
  exact Finset.image_subset_image hs

private theorem prevActIff (w : W) {C : Finset ((B →₀ ℝ) × ℕ)} {S : Finset (FussVtx B)} :
    InPrev κ ρ Fam C (S.image (P1BLK.actVtx cs w⁻¹)) ↔ InPrev κ ρ Fam C S := by
  refine ⟨prevAct w, fun h => ?_⟩
  apply prevAct (cs := cs) w⁻¹
  rw [inv_inv, actImage]
  exact h

/-! ### linearity -/

private theorem bdCh_add (c d : Finset (FussVtx B) → ℚ) :
    bdCh cs κ m ρ (c + d) = bdCh cs κ m ρ c + bdCh cs κ m ρ d := by
  funext T
  simp only [bdCh, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

private theorem bdCh_zsmul (a : ℤ) (c : Finset (FussVtx B) → ℚ) :
    bdCh cs κ m ρ (a • c) = a • bdCh cs κ m ρ c := by
  funext T
  simp only [bdCh, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · simp only [zsmul_eq_mul]; ring
  · simp

private theorem bdCh_zero : bdCh cs κ m ρ (0 : Finset (FussVtx B) → ℚ) = 0 := by
  have := bdCh_zsmul (cs := cs) (κ := κ) (m := m) (ρ := ρ) 0 (0 : Finset (FussVtx B) → ℚ)
  simpa using this

private theorem relBdy_add (C : Finset ((B →₀ ℝ) × ℕ)) (c d : Finset (FussVtx B) → ℚ) :
    relBdy cs κ m ρ Fam C (c + d) = relBdy cs κ m ρ Fam C c + relBdy cs κ m ρ Fam C d := by
  funext T
  simp only [relBdy, Pi.add_apply, bdCh_add]
  split_ifs <;> simp

private theorem relBdy_zsmul (C : Finset ((B →₀ ℝ) × ℕ)) (a : ℤ) (c : Finset (FussVtx B) → ℚ) :
    relBdy cs κ m ρ Fam C (a • c) = a • relBdy cs κ m ρ Fam C c := by
  funext T
  simp only [relBdy, Pi.smul_apply, bdCh_zsmul]
  split_ifs <;> simp

private theorem relBdy_zero (C : Finset ((B →₀ ℝ) × ℕ)) :
    relBdy cs κ m ρ Fam C (0 : Finset (FussVtx B) → ℚ) = 0 := by
  funext T
  simp [relBdy, bdCh_zero]

private theorem int_add {c d : Finset (FussVtx B) → ℚ} (hc : IsIntCh c) (hd : IsIntCh d) : IsIntCh (c + d) := by
  intro S
  obtain ⟨a, ha⟩ := hc S
  obtain ⟨b, hb⟩ := hd S
  exact ⟨a + b, by simp [ha, hb]⟩

private theorem int_zsmul (a : ℤ) {c : Finset (FussVtx B) → ℚ} (hc : IsIntCh c) : IsIntCh (a • c) := by
  intro S
  obtain ⟨b, hb⟩ := hc S
  exact ⟨a * b, by simp [hb]⟩

private theorem int_zero : IsIntCh (0 : Finset (FussVtx B) → ℚ) := fun _ => ⟨0, by simp⟩

/-- A support condition is closed under sums and integer multiples. -/
private theorem supp_add {Q : Finset (FussVtx B) → Prop} {c d : Finset (FussVtx B) → ℚ}
    (hc : ∀ S, c S ≠ 0 → Q S) (hd : ∀ S, d S ≠ 0 → Q S) : ∀ S, (c + d) S ≠ 0 → Q S := by
  intro S hS
  by_cases h : c S = 0
  · exact hd S (by simpa [h] using hS)
  · exact hc S h

private theorem supp_zsmul {Q : Finset (FussVtx B) → Prop} (a : ℤ) {c : Finset (FussVtx B) → ℚ}
    (hc : ∀ S, c S ≠ 0 → Q S) : ∀ S, (a • c) S ≠ 0 → Q S := by
  intro S hS
  apply hc S
  intro h
  exact hS (by simp [h])

private def relCyc (cs : CoxeterSystem M W) (κ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop) (C : Finset ((B →₀ ℝ) × ℕ)) : Submodule ℤ (Finset (FussVtx B) → ℚ) where
  carrier := {c | IsRelCh κ ρ Fam C ((Fintype.card B : ℤ) - 1) c ∧ relBdy cs κ m ρ Fam C c = 0}
  zero_mem' := ⟨⟨int_zero, fun S h => (h rfl).elim⟩, relBdy_zero C⟩
  add_mem' := by
    rintro c d ⟨hc, hc0⟩ ⟨hd, hd0⟩
    exact ⟨⟨int_add hc.1 hd.1, supp_add hc.2 hd.2⟩, by rw [relBdy_add, hc0, hd0, add_zero]⟩
  smul_mem' := by
    rintro a c ⟨hc, hc0⟩
    exact ⟨⟨int_zsmul a hc.1, supp_zsmul a hc.2⟩, by rw [relBdy_zsmul, hc0, smul_zero]⟩

private def topCyc (cs : CoxeterSystem M W) (κ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop) : Submodule ℤ (Finset (FussVtx B) → ℚ) where
  carrier := {c | IsSigCh κ Fam ((Fintype.card B : ℤ) - 1) c ∧ bdCh cs κ m ρ c = 0}
  zero_mem' := ⟨⟨int_zero, fun S h => (h rfl).elim⟩, bdCh_zero⟩
  add_mem' := by
    rintro c d ⟨hc, hc0⟩ ⟨hd, hd0⟩
    exact ⟨⟨int_add hc.1 hd.1, supp_add hc.2 hd.2⟩, by rw [bdCh_add, hc0, hd0, add_zero]⟩
  smul_mem' := by
    rintro a c ⟨hc, hc0⟩
    exact ⟨⟨int_zsmul a hc.1, supp_zsmul a hc.2⟩, by rw [bdCh_zsmul, hc0, smul_zero]⟩

/-! ### (c) -/

private theorem aB_block (h : Good cs κ m ρ Fam) {C : Finset ((B →₀ ℝ) × ℕ)} (hC : Fam C) (u u' : W)
    (hu : u⁻¹ * u' ∈ Gsub cs κ m ρ C) : aB cs κ m ρ C u = aB cs κ m ρ C u' :=
  ((h.rel C hC).2.2.1 u u').mpr (memGsub.mp hu)

/-- The map `Ind_G^W det → relative cycles`, `u⁻¹ ⊗ 1 ↦ det(u) a_u`. -/
private theorem indToCyc (h : Good cs κ m ρ Fam) {C : Finset ((B →₀ ℝ) × ℕ)} (hC : Fam C) :
    ∃ e : relCyc cs κ m ρ Fam C ≃ₗ[ℤ] IndDet cs (Gsub cs κ m ρ C),
      (∀ (w : W), ∀ c ∈ relCyc cs κ m ρ Fam C, actCh cs w c ∈ relCyc cs κ m ρ Fam C) ∧
      (∀ (w : W) (z z' : relCyc cs κ m ρ Fam C), (z' : Finset (FussVtx B) → ℚ) = actCh cs w z →
        e z' = indAct cs (Gsub cs κ m ρ C) w (e z)) ∧
      (∀ (u : W) (z : relCyc cs κ m ρ Fam C), (z : Finset (FussVtx B) → ℚ) = aB cs κ m ρ C u →
        e z = ((-1 : ℤ) ^ cs.length u) •
          Representation.IndV.mk (Gsub cs κ m ρ C).subtype (P1FILT.detRep cs (Gsub cs κ m ρ C)) u⁻¹ 1) := by
  classical
  set G := Gsub cs κ m ρ C with hG
  set Z := relCyc cs κ m ρ Fam C with hZ
  obtain ⟨_, haB, hblock, hindep, hspan⟩ := h.rel C hC
  let a : W → Z := fun u => ⟨aB cs κ m ρ C u, haB u⟩
  let φ : MonoidAlgebra ℤ W →ₗ[ℤ] Z :=
    (Finsupp.linearCombination ℤ fun x : W => sg cs x⁻¹ • a x⁻¹).comp
      (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap
  have hφ : ∀ x : W, φ (MonoidAlgebra.single x 1) = sg cs x⁻¹ • a x⁻¹ := by
    intro x
    simp [φ]
  let β : TensorProduct ℤ (MonoidAlgebra ℤ W) ℤ →ₗ[ℤ] Z :=
    TensorProduct.lift ((LinearMap.lsmul ℤ Z).flip.comp φ)
  have hβ : ∀ (x : W) (n : ℤ), β (TensorProduct.tmul ℤ (MonoidAlgebra.single x 1) n) = n • (sg cs x⁻¹ • a x⁻¹) := by
    intro x n
    refine (TensorProduct.lift.tmul _ _).trans ?_
    rw [LinearMap.comp_apply, hφ]
    rfl
  have hinv : ∀ g : G, β.comp ((Representation.tprod ((Representation.leftRegular ℤ W).comp G.subtype)
      (P1FILT.detRep cs G)) g) = β := by
    intro g
    refine TensorProduct.ext (MonoidAlgebra.lhom_ext' fun x => LinearMap.ext_ring (LinearMap.ext_ring ?_))
    have hg : (g : W)⁻¹ ∈ G := G.inv_mem g.2
    have hab : a (x⁻¹ * (g : W)⁻¹) = a x⁻¹ := by
      apply Subtype.ext
      refine (aB_block h hC x⁻¹ (x⁻¹ * (g : W)⁻¹) ?_).symm
      rw [← mul_assoc, inv_mul_cancel, one_mul]
      exact hg
    have e1 : (Representation.leftRegular ℤ W) (g : W) (MonoidAlgebra.single x 1) =
        MonoidAlgebra.single ((g : W) * x) 1 := by
      simp
    change β (TensorProduct.tmul ℤ ((Representation.leftRegular ℤ W) (g : W) (MonoidAlgebra.single x 1))
      (P1FILT.detRep cs G g 1)) = β (TensorProduct.tmul ℤ (MonoidAlgebra.single x 1) 1)
    rw [e1, detRep_apply, hβ, hβ, mul_inv_rev, hab, mul_one, one_smul, smul_smul, sg_mul, sg_inv (g : W),
      show sg cs (g : W) * (sg cs x⁻¹ * sg cs (g : W)) = sg cs x⁻¹ * (sg cs (g : W) * sg cs (g : W)) by ring,
      sg_sq, mul_one]
  let F : IndDet cs G →ₗ[ℤ] Z := Representation.Coinvariants.lift _ β hinv
  have hF : ∀ (x : W) (n : ℤ),
      F (Representation.IndV.mk G.subtype (P1FILT.detRep cs G) x n) = n • (sg cs x⁻¹ • a x⁻¹) := by
    intro x n
    exact hβ x n
  -- normal form: every element of Ind is a combination of one generator per coset
  let gen : W ⧸ G → IndDet cs G := fun q => Representation.IndV.mk G.subtype (P1FILT.detRep cs G) q.out⁻¹ 1
  have htop : ∀ y : IndDet cs G, y ∈ Submodule.span ℤ (Set.range gen) := by
    have hmk : ∀ (x : W) (n : ℤ),
        Representation.IndV.mk G.subtype (P1FILT.detRep cs G) x n ∈ Submodule.span ℤ (Set.range gen) := by
      intro x n
      have hn : n = n • (1 : ℤ) := by simp
      rw [hn, map_smul]
      refine Submodule.smul_mem _ _ ?_
      set q : W ⧸ G := QuotientGroup.mk x⁻¹ with hq
      have hmem : q.out⁻¹ * x⁻¹ ∈ G := by
        have : (QuotientGroup.mk q.out : W ⧸ G) = QuotientGroup.mk x⁻¹ := by
          rw [QuotientGroup.out_eq', hq]
        exact QuotientGroup.eq.mp this
      have hx : x = (q.out⁻¹ * x⁻¹)⁻¹ * q.out⁻¹ := by group
      let g : G := ⟨(q.out⁻¹ * x⁻¹)⁻¹, G.inv_mem hmem⟩
      have hrel : Representation.IndV.mk G.subtype (P1FILT.detRep cs G) ((g : W) * q.out⁻¹)
          (P1FILT.detRep cs G g 1) = gen q := by
        refine (Representation.Coinvariants.mk_eq_iff _).mpr ?_
        refine Representation.Coinvariants.mem_ker_of_eq g
          (TensorProduct.tmul ℤ (MonoidAlgebra.single q.out⁻¹ 1) 1) _ ?_
        change TensorProduct.tmul ℤ ((Representation.leftRegular ℤ W) (g : W) (MonoidAlgebra.single q.out⁻¹ 1))
            (P1FILT.detRep cs G g 1) - TensorProduct.tmul ℤ (MonoidAlgebra.single q.out⁻¹ 1) 1 = _
        simp
      rw [detRep_apply, mul_one] at hrel
      have hg : (g : W) * q.out⁻¹ = x := hx.symm
      rw [hg] at hrel
      have hs : Representation.IndV.mk G.subtype (P1FILT.detRep cs G) x (sg cs (g : W)) =
          sg cs (g : W) • Representation.IndV.mk G.subtype (P1FILT.detRep cs G) x 1 := by
        rw [← map_smul]; simp
      rw [hs] at hrel
      have : Representation.IndV.mk G.subtype (P1FILT.detRep cs G) x 1 = sg cs (g : W) • gen q := by
        rw [← hrel, smul_smul, sg_sq, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)
    intro y
    obtain ⟨t, rfl⟩ := Representation.Coinvariants.mk_surjective _ y
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => rw [map_add]; exact Submodule.add_mem _ hs ht
    | tmul s n =>
      induction s using MonoidAlgebra.induction_linear with
      | zero => simp
      | add f g hf hg =>
        rw [TensorProduct.add_tmul, map_add]
        exact Submodule.add_mem _ hf hg
      | single x r =>
        have : (MonoidAlgebra.single x r : MonoidAlgebra ℤ W) = r • MonoidAlgebra.single x 1 := by
          simp
        rw [this, TensorProduct.smul_tmul, show r • n = r * n from rfl]
        exact hmk x (r * n)
  have hinj : Function.Injective F := by
    refine (injective_iff_map_eq_zero F).mpr fun y hy => ?_
    letI : Fintype (W ⧸ G) := Fintype.ofFinite _
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp (htop y)
    have hsum : ∑ q : W ⧸ G, c q • (sg cs q.out • a q.out) = 0 := by
      rw [← hc, map_sum] at hy
      refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) hy
      rw [map_smul]
      simp only [gen, hF, inv_inv, one_smul]
    have hout : Function.Injective (Quotient.out : W ⧸ G → W) := Quotient.out_injective
    let s : Finset W := (Finset.univ : Finset (W ⧸ G)).image Quotient.out
    let x : W → ℤ := fun u => c (QuotientGroup.mk u) * sg cs u
    have hdist : ∀ u ∈ s, ∀ u' ∈ s, u ≠ u' → u⁻¹ * u' ∉ P1C53B.WF cs κ (Dset κ m ρ C) := by
      intro u hu u' hu' hne hmem
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨q', _, rfl⟩ := Finset.mem_image.mp hu'
      apply hne
      have : (QuotientGroup.mk q.out : W ⧸ G) = QuotientGroup.mk q'.out :=
        QuotientGroup.eq.mpr (memGsub.mpr hmem)
      rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this
      rw [this]
    have hzero : ∑ u ∈ s, (x u : ℚ) • aB cs κ m ρ C u = 0 := by
      have h1 := congrArg (Subtype.val : Z → (Finset (FussVtx B) → ℚ)) hsum
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero] at h1
      rw [Finset.sum_image fun q _ q' _ e => hout e]
      refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) h1
      simp only [x, a, QuotientGroup.out_eq', Submodule.coe_smul_of_tower]
      rw [Int.cast_smul_eq_zsmul, mul_smul]
    have hx := hindep s x hdist hzero
    have hc0 : ∀ q : W ⧸ G, c q = 0 := by
      intro q
      have h1 : c (QuotientGroup.mk q.out) * sg cs q.out = 0 :=
        hx q.out (Finset.mem_image_of_mem _ (Finset.mem_univ q))
      rw [QuotientGroup.out_eq'] at h1
      have h2 := congrArg (· * sg cs q.out) h1
      simpa [mul_assoc, sg_sq] using h2
    rw [← hc]
    simp [hc0]
  have hFa : ∀ u : W, F (sg cs u • Representation.IndV.mk G.subtype (P1FILT.detRep cs G) u⁻¹ 1) = a u := by
    intro u
    rw [map_smul, hF, inv_inv, one_smul, smul_smul, sg_sq, one_smul]
  have hsurj : Function.Surjective F := by
    rintro ⟨c, hc⟩
    obtain ⟨s, x, hx⟩ := hspan c hc.1 hc.2
    refine ⟨∑ u ∈ s, x u • (sg cs u • Representation.IndV.mk G.subtype (P1FILT.detRep cs G) u⁻¹ 1), ?_⟩
    apply Subtype.ext
    rw [map_sum, Submodule.coe_sum]
    refine Eq.trans (Finset.sum_congr rfl fun u _ => ?_) hx.symm
    rw [map_smul, hFa, Int.cast_smul_eq_zsmul]
    rfl
  -- the action
  have hact : ∀ (w u : W), actCh cs w (aB cs κ m ρ C u) = sg cs w • aB cs κ m ρ C (w * u) := by
    intro w u
    rw [(h.law C u hC).2 w, ← sg_cast, Int.cast_smul_eq_zsmul]
  let T : W → ((Finset (FussVtx B) → ℚ) →ₗ[ℤ] (Finset (FussVtx B) → ℚ)) := fun w =>
    { toFun := actCh cs w
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hstable : ∀ (w : W), ∀ c ∈ Z, actCh cs w c ∈ Z := by
    intro w c hc
    obtain ⟨s, x, hx⟩ := hspan c hc.1 hc.2
    have : actCh cs w c = ∑ u ∈ s, x u • (sg cs w • (a (w * u) : Finset (FussVtx B) → ℚ)) := by
      change T w c = _
      rw [hx, map_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Int.cast_smul_eq_zsmul, map_smul]
      exact congrArg (x u • ·) (hact w u)
    rw [this]
    exact Submodule.sum_mem _ fun u _ => Z.smul_mem _ (Z.smul_mem _ (a (w * u)).2)
  have hFeq : ∀ (w : W) (y : IndDet cs G),
      (F (indAct cs G w y) : Finset (FussVtx B) → ℚ) = actCh cs w (F y : Finset (FussVtx B) → ℚ) := by
    intro w
    have : (Z.subtype.comp F).comp (indAct cs G w) = (T w).comp (Z.subtype.comp F) := by
      refine Representation.IndV.hom_ext _ _ fun x => LinearMap.ext_ring ?_
      change (F (indAct cs G w (Representation.IndV.mk G.subtype (P1FILT.detRep cs G) x 1)) :
          Finset (FussVtx B) → ℚ) =
        actCh cs w (F (Representation.IndV.mk G.subtype (P1FILT.detRep cs G) x 1) : Finset (FussVtx B) → ℚ)
      rw [show indAct cs G w (Representation.IndV.mk G.subtype (P1FILT.detRep cs G) x 1) =
          Representation.IndV.mk G.subtype (P1FILT.detRep cs G) (x * w⁻¹) 1 from
        Representation.ind_mk _ _ _ _ _, hF, hF, one_smul, one_smul]
      have e1 : (x * w⁻¹)⁻¹ = w * x⁻¹ := by group
      rw [e1, sg_mul, mul_comm, mul_smul, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower]
      change _ = T w (sg cs x⁻¹ • aB cs κ m ρ C x⁻¹)
      rw [map_smul]
      change _ = sg cs x⁻¹ • actCh cs w (aB cs κ m ρ C x⁻¹)
      rw [hact, smul_comm]
    intro y
    exact LinearMap.congr_fun this y
  let e := (LinearEquiv.ofBijective F ⟨hinj, hsurj⟩).symm
  have heF : ∀ z : Z, F (e z) = z := fun z => (LinearEquiv.ofBijective F ⟨hinj, hsurj⟩).apply_symm_apply z
  have hFe : ∀ (y : IndDet cs G) (z : Z), F y = z → e z = y := by
    intro y z hyz
    apply hinj
    rw [heF, hyz]
  refine ⟨e, hstable, ?_, ?_⟩
  · intro w z z' hz
    refine hFe _ _ (Subtype.ext ?_)
    rw [hFeq, heF, hz]
  · intro u z hz
    refine hFe _ _ ?_
    change F (sg cs u • Representation.IndV.mk G.subtype (P1FILT.detRep cs G) u⁻¹ 1) = z
    rw [hFa]
    exact Subtype.ext hz.symm

private theorem relc (h : Good cs κ m ρ Fam) : RELC cs κ m ρ Fam := by
  intro C hC
  refine ⟨fun d => ?_, (h.rel C hC).1, ?_, ?_⟩
  · have e : ∀ c, relBdy cs κ m ρ Fam C c = restrOut κ ρ Fam C (bdCh cs κ m ρ c) := fun c => rfl
    rw [e d, restr_boundary, boundary_square h.lab]
    funext T
    simp [restrOut]
  · intro d hd
    funext S
    by_contra hne
    obtain ⟨hsig, _, hcard⟩ := hd.2 S hne
    have := inAllCard h (sigAll hsig)
    omega
  · obtain ⟨e, hstable, heq, hgen⟩ := indToCyc h hC
    exact ⟨relCyc cs κ m ρ Fam C, fun c => Iff.rfl, hstable, e, heq, hgen⟩

/-! ### (d) -/

private theorem allCpf (h : Good cs κ m ρ Fam) {S : Finset (FussVtx B)} (hS : InAll κ Fam S) :
    S ∈ cpfL cs κ m := by
  classical
  obtain ⟨C, z, hC, hSC⟩ := hS
  refine (P1FCP.cpfL_isComplex cs κ m).2 (pf κ C z) ?_ S hSC
  unfold cpfL
  exact P1FCP.mem_image_any.mpr
    ⟨(C, z), Finset.mem_product.mpr ⟨(h.cl C hC).1, P1FCP.mem_univ_any z⟩, rfl⟩

private theorem noTop (h : Good cs κ m ρ Fam) {k : ℤ} (hk : (Fintype.card B : ℤ) ≤ k)
    {d : Finset (FussVtx B) → ℚ} (hd : IsSigCh κ Fam k d) : d = 0 := by
  funext S
  by_contra hne
  obtain ⟨hall, hcard⟩ := hd.2 S hne
  have := inAllCard h hall
  omega

private theorem blocksIff (h : Good cs κ m ρ Fam) (C C' : Finset ((B →₀ ℝ) × ℕ)) (u u' : W)
    (hC : Fam C) (hC' : Fam C') :
    P1BLK.parkBlock cs κ (Dset κ m ρ C) C u = P1BLK.parkBlock cs κ (Dset κ m ρ C') C' u' ↔
      C = C' ∧ u⁻¹ * u' ∈ Gsub cs κ m ρ C := by
  have hmem : ∀ (A : Finset ((B →₀ ℝ) × ℕ)) (x : W), pf κ A x ∈ P1BLK.parkBlock cs κ (Dset κ m ρ A) A x := by
    intro A x
    refine (memBlock κ).mpr ⟨A, 1, by classical (unfold Dset; exact Finset.filter_subset _ _), Finset.Subset.refl _, ?_, by rw [mul_one]⟩
    exact memGsub.mp (one_mem (Gsub cs κ m ρ A))
  constructor
  · intro heq
    have hCC : C = C' := by
      by_contra hne
      have key : ∀ (A A' : Finset ((B →₀ ℝ) × ℕ)) (x x' : W), Fam A → Fam A' → lexLt ρ A A' →
          P1BLK.parkBlock cs κ (Dset κ m ρ A) A x = P1BLK.parkBlock cs κ (Dset κ m ρ A') A' x' → False := by
        intro A A' x x' hA hA' hlt e
        have h1 := (h.fac A hA (pf κ A x)).mpr ⟨x, hmem A x⟩
        have h2 := (h.fac A' hA' (pf κ A x)).mpr ⟨x', e ▸ hmem A x⟩
        exact h2.2 (sigPrev hlt h1.1)
      rcases total h hC hC' hne with hlt | hlt
      · exact key C C' u u' hC hC' hlt heq
      · exact key C' C u' u hC' hC hlt heq.symm
    subst hCC
    refine ⟨rfl, memGsub.mpr ?_⟩
    have h1 : pf κ C u ∈ P1BLK.parkBlock cs κ (Dset κ m ρ C) C u' := heq ▸ hmem C u
    exact meetingBlock κ (hmem C u) h1
  · rintro ⟨rfl, hg⟩
    have key : ∀ (x y : W), x⁻¹ * y ∈ Gsub cs κ m ρ C →
        P1BLK.parkBlock cs κ (Dset κ m ρ C) C x ⊆ P1BLK.parkBlock cs κ (Dset κ m ρ C) C y := by
      intro x y hxy T hT
      obtain ⟨g, v, hDg, hg, hv, rfl⟩ := (memBlock κ).mp hT
      refine (memBlock κ).mpr ⟨g, (x⁻¹ * y)⁻¹ * v, hDg, hg, ?_, by group⟩
      exact wfMul κ (memGsub.mp (Subgroup.inv_mem _ hxy)) hv
    refine Finset.Subset.antisymm (key u u' hg) (key u' u ?_)
    have := Subgroup.inv_mem _ hg
    rwa [mul_inv_rev, inv_inv] at this

private theorem topd (h : Good cs κ m ρ Fam) : TOPD cs κ m ρ Fam := by
  classical
  refine ⟨boundary_square h.lab, fun S => allCpf h, ?_, fun d hd => noTop h le_rfl hd, blocksIff h,
    fun C C' => total h, ?_⟩
  · intro k hk c hc hb
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · exact h.red.1 k hlt c hc hb
    · have h0 : c = 0 := noTop h (by omega) hc
      exact ⟨0, ⟨int_zero, fun S hS => (hS rfl).elim⟩, by rw [h0, bdCh_zero]⟩
  set Z := topCyc cs κ m ρ Fam with hZ
  have := famFinite h
  letI : Fintype {C : Finset ((B →₀ ℝ) × ℕ) // Fam C} := Fintype.ofFinite _
  letI : ∀ C : {C : Finset ((B →₀ ℝ) × ℕ) // Fam C}, Fintype (W ⧸ Gsub cs κ m ρ C.1) :=
    fun _ => Fintype.ofFinite _
  -- the basis
  obtain ⟨β, hint, hblock, htri, hcyc, hlaw, hind, hspanB⟩ := h.intb
  have hfacet : ∀ (C : Finset ((B →₀ ℝ) × ℕ)) (u : W) (S : Finset (FussVtx B)), Fam C → β C u S ≠ 0 →
      ∃ (A : Finset ((B →₀ ℝ) × ℕ)) (z : W), Fam A ∧ S = pf κ A z := by
    intro C u S hC hS
    by_cases ha : aB cs κ m ρ C u S = 0
    · obtain ⟨A, z, hA, _, rfl⟩ := htri C u S hC (by rwa [ha, sub_zero])
      exact ⟨A, z, hA, rfl⟩
    · obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
      refine ⟨C, z, hC, ?_⟩
      by_contra hne
      exact hz (if_neg hne)
  have hβZ : ∀ (C : Finset ((B →₀ ℝ) × ℕ)) (u : W), Fam C → β C u ∈ Z := by
    intro C u hC
    refine ⟨⟨fun S => hint C u S hC, fun S hS => ?_⟩, hcyc C u hC⟩
    obtain ⟨A, z, hA, rfl⟩ := hfacet C u S hC hS
    refine ⟨⟨A, z, hA, Finset.Subset.refl _⟩, ?_⟩
    rw [facetCard h hA z]
    omega
  let v : Blocks cs κ m ρ Fam → Z := fun p => ⟨β p.1.1 p.2.out, hβZ _ _ p.1.2⟩
  have hrep : ∀ (C : Finset ((B →₀ ℝ) × ℕ)) (hC : Fam C) (u : W),
      β C u = (v ⟨⟨C, hC⟩, QuotientGroup.mk u⟩ : Finset (FussVtx B) → ℚ) := by
    intro C hC u
    refine hblock C u _ hC (memGsub.mp ?_)
    refine QuotientGroup.eq.mp ?_
    rw [QuotientGroup.out_eq']
  have hli : LinearIndependent ℤ v := by
    refine Fintype.linearIndependent_iff.mpr fun g hg p => ?_
    let ι : Blocks cs κ m ρ Fam → Finset ((B →₀ ℝ) × ℕ) × W := fun p => (p.1.1, p.2.out)
    have hι : Function.Injective ι := by
      rintro ⟨⟨C, hC⟩, q⟩ ⟨⟨C', hC'⟩, q'⟩ e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      simp only at e1 e2
      subst e1
      rw [Quotient.out_injective e2]
    let x : Finset ((B →₀ ℝ) × ℕ) × W → ℤ := fun t =>
      if ht : Fam t.1 then g ⟨⟨t.1, ht⟩, QuotientGroup.mk t.2⟩ else 0
    have hx : ∀ p : Blocks cs κ m ρ Fam, x (ι p) = g p := by
      rintro ⟨⟨C, hC⟩, q⟩
      simp only [x, ι, dif_pos hC, QuotientGroup.out_eq']
    have h1 := hind (Finset.univ.image ι) x (by
      intro t ht
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ht
      exact p.1.2) (by
      intro s hs t ht hne hh
      obtain ⟨⟨⟨C, hC⟩, q⟩, _, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨⟨⟨C', hC'⟩, q'⟩, _, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨e1, e2⟩ := hh
      simp only [ι] at e1 e2
      subst e1
      apply hne
      have : (QuotientGroup.mk q.out : W ⧸ Gsub cs κ m ρ C) = QuotientGroup.mk q'.out :=
        QuotientGroup.eq.mpr (memGsub.mpr e2)
      rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this
      rw [this]) (by
      rw [Finset.sum_image fun a _ b _ e => hι e]
      have h2 := congrArg (Subtype.val : Z → (Finset (FussVtx B) → ℚ)) hg
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero] at h2
      refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) h2
      rw [hx, Int.cast_smul_eq_zsmul]
      rfl)
    have := h1 (ι p) (Finset.mem_image_of_mem _ (Finset.mem_univ p))
    rwa [hx] at this
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    rintro ⟨z, hz⟩ _
    have htop : IsTopCyc cs κ m ρ Fam z := by
      refine ⟨fun S hS => ?_, hz.2⟩
      obtain ⟨⟨A, y, hA, hs⟩, hcard⟩ := hz.1.2 S hS
      refine ⟨A, y, hA, Finset.eq_of_subset_of_card_le hs ?_⟩
      rw [facetCard h hA y]
      omega
    obtain ⟨s, x, hs, hx⟩ := hspanB z htop hz.1.1
    have : (⟨z, hz⟩ : Z) = ∑ p ∈ s.attach, x p.1 • v ⟨⟨p.1.1, hs p.1 p.2⟩, QuotientGroup.mk p.1.2⟩ := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      change z = _
      rw [hx, ← Finset.sum_attach s]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Int.cast_smul_eq_zsmul, Submodule.coe_smul_of_tower, ← hrep p.1.1 (hs p.1 p.2) p.1.2]
    rw [this]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  let b : Module.Basis (Blocks cs κ m ρ Fam) ℤ Z := Module.Basis.mk hli hsp
  have hb : ∀ p, b p = v p := fun p => Module.Basis.mk_apply hli hsp p
  have hbact : ∀ (w : W) (C : {C // Fam C}) (q : W ⧸ Gsub cs κ m ρ C.1),
      actCh cs w (b ⟨C, q⟩ : Finset (FussVtx B) → ℚ) =
        ((-1 : ℚ) ^ cs.length w) • (b ⟨C, w • q⟩ : Finset (FussVtx B) → ℚ) := by
    intro w C q
    rw [hb, hb]
    change actCh cs w (β C.1 q.out) = _
    rw [hlaw C.1 q.out w C.2, hrep C.1 C.2 (w * q.out)]
    have : (QuotientGroup.mk (w * q.out) : W ⧸ Gsub cs κ m ρ C.1) = w • q := by
      conv_rhs => rw [← QuotientGroup.out_eq' q]
      rfl
    rw [this]
  let T : W → ((Finset (FussVtx B) → ℚ) →ₗ[ℤ] (Finset (FussVtx B) → ℚ)) := fun w =>
    { toFun := actCh cs w
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hstable : ∀ (w : W), ∀ c ∈ Z, actCh cs w c ∈ Z := by
    intro w c hc
    have key : ∀ y : Z, actCh cs w (y : Finset (FussVtx B) → ℚ) ∈ Z := by
      intro y
      have hy : y ∈ Submodule.span ℤ (Set.range v) := hsp trivial
      refine Submodule.span_induction (p := fun (y : Z) _ => actCh cs w (y : Finset (FussVtx B) → ℚ) ∈ Z)
        ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨⟨C, q⟩, rfl⟩
        rw [← hb, hbact]
        have : ((-1 : ℚ) ^ cs.length w) • (b ⟨C, w • q⟩ : Finset (FussVtx B) → ℚ) =
            sg cs w • (b ⟨C, w • q⟩ : Finset (FussVtx B) → ℚ) := by
          rw [← sg_cast, Int.cast_smul_eq_zsmul]
        rw [this]
        exact Z.smul_mem _ (b ⟨C, w • q⟩).2
      · change T w 0 ∈ Z
        rw [map_zero]
        exact Z.zero_mem
      · intro x y _ _ hx hy
        change T w ((x : Finset (FussVtx B) → ℚ) + (y : Finset (FussVtx B) → ℚ)) ∈ Z
        rw [map_add]
        exact Z.add_mem hx hy
      · intro a x _ hx
        change T w (a • (x : Finset (FussVtx B) → ℚ)) ∈ Z
        rw [map_smul]
        exact Z.smul_mem _ hx
    exact key ⟨c, hc⟩
  refine ⟨Z, fun c => Iff.rfl, hstable, Module.Free.of_basis b, Module.Finite.of_basis b,
    Module.finrank_eq_nat_card_basis b, ⟨b, hbact⟩, ?_⟩
  -- the filtration
  let supp : (Finset (FussVtx B) → Prop) → Submodule ℤ Z := fun Q =>
    { carrier := {z | ∀ S, (z : Finset (FussVtx B) → ℚ) S ≠ 0 → Q S}
      zero_mem' := fun S hS => (hS rfl).elim
      add_mem' := fun hc hd => supp_add hc hd
      smul_mem' := fun a _ hc => supp_zsmul a hc }
  let F : Finset ((B →₀ ℝ) × ℕ) → Submodule ℤ Z := fun C => supp (InSig κ ρ Fam C)
  let P : Finset ((B →₀ ℝ) × ℕ) → Submodule ℤ Z := fun C => supp (InPrev κ ρ Fam C)
  refine ⟨F, P, fun C z => Iff.rfl, fun C z => Iff.rfl, ?_, ?_⟩
  · obtain ⟨Cs, hCs, hlast, _⟩ := h.xf.2.1
    refine ⟨Cs, hCs, hlast, eq_top_iff.mpr ?_⟩
    rintro z _ S hS
    obtain ⟨A, y, hA, hs⟩ := (z.2.1.2 S hS).1
    refine ⟨A, y, hA, ?_, hs⟩
    by_cases hAC : A = Cs
    · exact Or.inl hAC
    · exact Or.inr (hlast A hA hAC)
  intro C hC
  have hsupp : ∀ (w : W) (z z' : Z), (z' : Finset (FussVtx B) → ℚ) = actCh cs w z →
      (z ∈ F C → z' ∈ F C) ∧ (z ∈ P C → z' ∈ P C) := by
    intro w z z' hz
    constructor
    · intro hmem S hS
      rw [hz, actCh_eq] at hS
      exact sigAct (cs := cs) w (hmem _ hS)
    · intro hmem S hS
      rw [hz, actCh_eq] at hS
      exact prevAct (cs := cs) w (hmem _ hS)
  refine ⟨fun z hz S hS => prevSig (hz S hS), hsupp, ?_, ?_, ?_, ?_⟩
  · intro C' _ hlt z hz S hS
    exact sigPrev hlt (hz S hS)
  · intro C' hC' hlt himm
    refine le_antisymm (fun z hz S hS => ?_) (fun z hz S hS => sigPrev hlt (hz S hS))
    obtain ⟨A, y, hA, hAC, hs⟩ := prevIff.mp (hz S hS)
    exact ⟨A, y, hA, himm A hA hAC, hs⟩
  · intro hfirst
    refine (Submodule.eq_bot_iff _).mpr fun z hz => ?_
    apply Subtype.ext
    funext S
    by_contra hS
    obtain ⟨A, y, hA, hAC, _⟩ := prevIff.mp (hz S hS)
    exact hfirst A hA hAC
  · obtain ⟨e, _, heq, _⟩ := indToCyc h hC
    -- restriction to the faces outside Σ_{k-1}
    have hres : ∀ z : F C, restrOut κ ρ Fam C ((z : Z) : Finset (FussVtx B) → ℚ) ∈ relCyc cs κ m ρ Fam C := by
      intro z
      have hz := (z : Z).2
      refine ⟨⟨fun S => ?_, fun S hS => ?_⟩, ?_⟩
      · unfold restrOut
        split_ifs
        · exact ⟨0, by simp⟩
        · exact hz.1.1 S
      · by_cases hp : InPrev κ ρ Fam C S
        · exact (hS (by simp [restrOut, hp])).elim
        · have hne : ((z : Z) : Finset (FussVtx B) → ℚ) S ≠ 0 := by
            simpa [restrOut, hp] using hS
          exact ⟨z.2 S hne, hp, (hz.1.2 S hne).2⟩
      · rw [restr_boundary]
        have : bdCh cs κ m ρ ((z : Z) : Finset (FussVtx B) → ℚ) = 0 := hz.2
        rw [this]
        funext T
        simp [restrOut]
    let r : F C →ₗ[ℤ] relCyc cs κ m ρ Fam C :=
      { toFun := fun z => ⟨_, hres z⟩
        map_add' := fun x y => by
          apply Subtype.ext
          funext S
          change restrOut κ ρ Fam C (((x : Z) : Finset (FussVtx B) → ℚ) + ((y : Z) : Finset (FussVtx B) → ℚ)) S =
            restrOut κ ρ Fam C ((x : Z) : Finset (FussVtx B) → ℚ) S +
              restrOut κ ρ Fam C ((y : Z) : Finset (FussVtx B) → ℚ) S
          unfold restrOut
          split_ifs <;> simp
        map_smul' := fun a x => by
          apply Subtype.ext
          funext S
          change restrOut κ ρ Fam C (a • ((x : Z) : Finset (FussVtx B) → ℚ)) S =
            a • restrOut κ ρ Fam C ((x : Z) : Finset (FussVtx B) → ℚ) S
          unfold restrOut
          split_ifs <;> simp }
    refine ⟨e.toLinearMap.comp r, ?_, ?_, ?_⟩
    · refine e.surjective.comp ?_
      rintro ⟨c, hc⟩
      obtain ⟨z, hz, hzc⟩ := (h.red.2 C hC).2 c hc.1 hc.2
      have hzZ : z ∈ Z := by
        refine ⟨⟨hz.1, fun S hS => ?_⟩, hz.2.2⟩
        obtain ⟨hsig, hcard⟩ := hz.2.1 S hS
        refine ⟨sigAll hsig, ?_⟩
        rw [hcard]
        omega
      refine ⟨⟨⟨z, hzZ⟩, fun S hS => (hz.2.1 S hS).1⟩, Subtype.ext hzc⟩
    · intro z
      change e (r z) = 0 ↔ _
      rw [e.map_eq_zero_iff]
      constructor
      · intro h0 S hS
        by_contra hp
        have := congrFun (congrArg Subtype.val h0) S
        change restrOut κ ρ Fam C ((z : Z) : Finset (FussVtx B) → ℚ) S = 0 at this
        exact hS (by simpa [restrOut, hp] using this)
      · intro hmem
        apply Subtype.ext
        funext S
        change restrOut κ ρ Fam C ((z : Z) : Finset (FussVtx B) → ℚ) S = 0
        by_cases hp : InPrev κ ρ Fam C S
        · simp [restrOut, hp]
        · have : ((z : Z) : Finset (FussVtx B) → ℚ) S = 0 := by
            by_contra hne
            exact hp (hmem S hne)
          simp [restrOut, this]
    · intro w z z' hz
      refine heq w (r z) (r z') ?_
      funext S
      change restrOut κ ρ Fam C ((z' : Z) : Finset (FussVtx B) → ℚ) S =
        actCh cs w (restrOut κ ρ Fam C ((z : Z) : Finset (FussVtx B) → ℚ)) S
      rw [actCh_eq]
      unfold restrOut
      rw [hz]
      simp only [prevActIff, actCh_eq]

private theorem whole : P7T32W.UNIT_P7T32W := by
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ ρ' hρ'
  obtain ⟨⟨hA, ⟨hR, hH⟩, hRed, hI, _, hX⟩, ⟨hA', ⟨hR', hH'⟩, hRed', hI', _, hX'⟩⟩ :=
    P7T32.unitProof_P7T32 B W M cs hirr χ m hm ρ hρ ρ' hρ'
  obtain ⟨⟨hFac, _, _⟩, ⟨hFac', _, _⟩⟩ := P1REL.unitProof_P1REL B W M cs hirr χ m hm ρ hρ ρ' hρ'
  have g : Good cs χ m ρ (IsCl χ m) := ⟨hρ, fun _ h => h, hFac, hR, hH, hRed, hI, hX⟩
  have g' : Good cs (P1T51B.swapC χ) m ρ' (P1HOM.Fam χ m) :=
    ⟨hρ', (positive_admissible (κ := χ) hirr hm hρ').1, hFac', hR', hH', hRed', hI', hX'⟩
  refine ⟨fun S => ⟨allCpf g, fun hS => ?_⟩, ⟨hA, relc g, topd g⟩, ⟨hA', relc g', topd g'⟩⟩
  classical
  unfold cpfL at hS
  obtain ⟨⟨f, w⟩, hfw, rfl⟩ := P1FCP.mem_image_any.mp hS
  obtain ⟨C, hC, hfC⟩ := HXP1C75AAux.P1MIN4.lem43b_proved B W M cs hirr χ m hm f
    (Finset.mem_product.mp hfw).1
  exact ⟨C, w, hC, (P1FCP.pf_sub_iff χ f C w).mpr hfC⟩

end HXP7T32W

theorem P7T32W.unitProof_P7T32W : P7T32W.UNIT_P7T32W :=
  HXP7T32W.whole
