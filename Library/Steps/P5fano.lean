/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P5p63

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P5FANO

open F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- `ω` is a family of fundamental weights: `B(α_j, ω_i) = δ_ij`. -/
def IsFundW (M : CoxeterMatrix B) (ω : B → (B →₀ ℝ)) : Prop :=
  ∀ i j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0

/-- The ray `g ω_j` of the vertex `(j, g W_(I - {j}))` of the coset Coxeter complex (any representative `g`). -/
noncomputable def fanPt (cs : CoxeterSystem M W) (ω : B → (B →₀ ℝ)) (v : F2.CoxVertex cs) : B →₀ ℝ :=
  CoxeterSystem.geometricRepresentation cs (Classical.choose (QuotientGroup.mk_surjective (s := F2.maxParabolic cs v.1) v.2)) (ω v.1)

open Classical in
/-- The faces of the Coxeter complex all of whose vertices have colour `b` and whose rays are fixed by `-σ(w)`. -/
noncomputable def fixedSliceNeg [Finite B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → (B →₀ ℝ)) (b : Bool) (w : W) :
    Finset (Finset (F2.CoxVertex cs)) :=
  (F2.coxeterComplex cs).filter fun σ =>
    ∀ v ∈ σ, χ.colour v.1 = b ∧ -(CoxeterSystem.geometricRepresentation cs w (fanPt cs ω v)) = fanPt cs ω v

/-- The sanity of the object. -/
def FANO : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ ω : B → (B →₀ ℝ), IsFundW M ω →
      (∀ (j : B) (g : W), fanPt cs ω ⟨j, (QuotientGroup.mk g : W ⧸ F2.maxParabolic cs j)⟩ =
          CoxeterSystem.geometricRepresentation cs g (ω j)) ∧
      (∀ (j : B) (g g' : W), CoxeterSystem.geometricRepresentation cs g (ω j) = CoxeterSystem.geometricRepresentation cs g' (ω j) ↔
          (QuotientGroup.mk g : W ⧸ F2.maxParabolic cs j) = QuotientGroup.mk g') ∧
      (∀ (i j : B) (g g' : W), CoxeterSystem.geometricRepresentation cs g (ω i) = CoxeterSystem.geometricRepresentation cs g' (ω j) → i = j)

def UNIT_P5FANO : Prop := FANO

end P5FANO

namespace HXP5FANOAux

open F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B} {ω : B → (B →₀ ℝ)}

local notation "ρ" => CoxeterSystem.geometricRepresentation

private theorem weight_mem_closedChamber (hω : P5FANO.IsFundW M ω) (j : B) :
    ω j ∈ F9.closedChamber M := by
  change ∀ i, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot i) (ω j)
  intro i
  rw [hω j i]
  split <;> norm_num

private theorem weight_stabilizer [Finite W] (cs : CoxeterSystem M W)
    (hω : P5FANO.IsFundW M ω) (j : B) (w : W) :
    ρ cs w (ω j) = ω j ↔ w ∈ F2.maxParabolic cs j := by
  have hwalls : F9.wallIndices M (ω j) = ({j}ᶜ : Set B) := by
    ext i
    change (CoxeterMatrix.geometricForm M (simpleRoot i) (ω j) = 0) ↔ i ∉ ({j} : Set B)
    simp [hω j i]
  have hfix := F9.Glue.fix_iff_mem_parabolic cs (weight_mem_closedChamber hω j) w
  rw [hwalls] at hfix
  exact hfix

private theorem relative_image_eq_iff (cs : CoxeterSystem M W) (g g' : W)
    (x y : B →₀ ℝ) : ρ cs (g⁻¹ * g') y = x ↔ ρ cs g x = ρ cs g' y := by
  rw [Glue.geometricRepresentation_mul_apply]
  constructor
  · intro h
    calc
      ρ cs g x = ρ cs g (ρ cs g⁻¹ (ρ cs g' y)) := congrArg (ρ cs g) h.symm
      _ = ρ cs g' y := Glue.geometricRepresentation_apply_inv_apply cs g _
  · intro h
    rw [← h, Glue.geometricRepresentation_inv_apply_apply]

private theorem weight_image_eq_iff_coset_eq [Finite W] (cs : CoxeterSystem M W)
    (hω : P5FANO.IsFundW M ω) (j : B) (g g' : W) :
    ρ cs g (ω j) = ρ cs g' (ω j) ↔
      (QuotientGroup.mk g : W ⧸ F2.maxParabolic cs j) = QuotientGroup.mk g' := by
  rw [QuotientGroup.eq]
  exact (relative_image_eq_iff cs g g' (ω j) (ω j)).symm.trans
    (weight_stabilizer cs hω j (g⁻¹ * g'))

private theorem fanPt_mk [Finite W] (cs : CoxeterSystem M W) (hω : P5FANO.IsFundW M ω)
    (j : B) (g : W) :
    P5FANO.fanPt cs ω ⟨j, (QuotientGroup.mk g : W ⧸ F2.maxParabolic cs j)⟩ =
      ρ cs g (ω j) := by
  dsimp only [P5FANO.fanPt]
  apply (weight_image_eq_iff_coset_eq cs hω j _ g).2
  exact Classical.choose_spec
    (QuotientGroup.mk_surjective (s := F2.maxParabolic cs j) (QuotientGroup.mk g))

private theorem eq_type_of_weight_image_eq [Finite W] (cs : CoxeterSystem M W)
    (hω : P5FANO.IsFundW M ω) (i j : B) (g g' : W)
    (h : ρ cs g (ω i) = ρ cs g' (ω j)) : i = j := by
  have htranslate : ρ cs (g'⁻¹ * g) (ω i) = ω j :=
    (relative_image_eq_iff cs g' g (ω j) (ω i)).2 h.symm
  have hmem : ρ cs (g'⁻¹ * g) (ω i) ∈ F9.closedChamber M := by
    rw [htranslate]
    exact weight_mem_closedChamber hω j
  have hfixed := F9.Glue.eq_of_mem_closedChamber cs (weight_mem_closedChamber hω i) hmem
  have hweights : ω i = ω j := hfixed.symm.trans htranslate
  by_contra hne
  have hpair := congrArg (CoxeterMatrix.geometricForm M (simpleRoot i)) hweights
  norm_num [hω i i, hω j i, hne] at hpair

end HXP5FANOAux

theorem P5FANO.unitProof_P5FANO : P5FANO.UNIT_P5FANO := by
  unfold P5FANO.UNIT_P5FANO P5FANO.FANO
  intro B W _ _ M _ _ cs _ ω hω
  exact ⟨HXP5FANOAux.fanPt_mk cs hω, HXP5FANOAux.weight_image_eq_iff_coset_eq cs hω,
    HXP5FANOAux.eq_type_of_weight_image_eq cs hω⟩
