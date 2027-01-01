/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P7t32w
public import Library.Steps.P7dict
public import Library.Steps.P7t21
public import Library.Steps.P1frt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The earlier paper on parabolic geometry and homology, Theorem 3.2, relative attachment.

The canonical real reflection representation uses simple-root coordinates.
`capFace` uses the Wall points `x(a) = B* a`. In the full complex a face
`capFace χ f z` is `pf χ f (z * c_{J'})`. For the positive complex the
half-step identifies `capFace χ f z` with `pf (swapC χ) (H f) z`.
Both face identifications preserve the left action of `W`.

Stages are indexed by the cluster itself in its shelling order. `InSig C`
includes its stage and `InPrev C` uses strictly earlier clusters, so the
first predecessor is void. The integral chain model uses integer-valued
coefficients supported on faces of cardinality `k + 1` in degree `k`.
-/

namespace PaperVII.RelativeAttachment

open F1 F16 FUSS P1OF P1BLK P1REL P7DICT

attribute [local instance] FUSS.FussVtx.linearOrder

abbrev Label (B : Type) := (B →₀ ℝ) × ℕ
abbrev Face (B : Type) := Finset (FussVtx B)
abbrev Family (B : Type) := Finset (Label B) → Prop
abbrev Chain (B : Type) := Face B → ℚ

section Statement

variable {B W : Type} [Fintype B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The join and its attaching subcomplex in one parking face presentation. -/
def BlockAttachment (κ : Bicolouring cs) (m : ℕ) (order : Label B → ℕ)
    (family : Family B) : Prop :=
  ∀ (C : Finset (Label B)) (u : W), family C →
    let D := Dset κ m order C
    let apex := pf κ D u
    let closure := P7T32.blockCl cs κ D C u
    -- (a) The closure is the join with the simplex on the lifted D.
    (∃ L : Finset (Face B), P7T32.IsDown L ∧ (∀ a ∈ L, Disjoint a apex) ∧
      closure = P7T32.joinFull apex L ∧
      -- The Coxeter faces are cosets, with face order given by reverse inclusion.
      (∃ ψ : Face B → Set W,
        (∀ a ∈ L, ψ a ∈ coxFaces cs κ D C) ∧
        (∀ X ∈ coxFaces cs κ D C, ∃ a ∈ L, ψ a = X) ∧
        (∀ a ∈ L, ∀ b ∈ L, (a ⊆ b ↔ ψ b ⊆ ψ a)) ∧
        (∀ v ∈ P1C53B.WF cs κ D, ∀ a ∈ L,
          (a.image (actVtx cs (u * v * u⁻¹))) ∈ L ∧
            ψ (a.image (actVtx cs (u * v * u⁻¹))) = (fun g => v * g) '' ψ a)) ∧
      -- (b) The intersection with the preceding stage is the boundary join.
      (∀ T : Face B, (T ∈ closure ∧ InPrev κ order family C T) ↔
        T ∈ P7T32.joinRim apex L)) ∧
    -- Distinct cosets of the same cluster meet only in the preceding stage.
    (∀ u' : W, u⁻¹ * u' ∉ P1C53B.WF cs κ D → ∀ T : Face B,
      T ∈ closure → T ∈ P7T32.blockCl cs κ D C u' → InPrev κ order family C T)

/-- (c). Relative augmented chains have integral coefficients and are supported
on the faces in the current stage outside its predecessor. -/
def StageHomology (κ : Bicolouring cs) (m : ℕ) (order : Label B → ℕ) (family : Family B) : Prop :=
  -- The integral relative classes a_B are a basis indexed by the blocks of C.
  REL713 cs κ m order family ∧
  ∀ C : Finset (Label B), family C →
    let n : ℤ := Fintype.card B
    let rel := IsRelCh κ order family C
    let boundary := relBdy cs κ m order family C
    let G := P7T32W.Gsub cs κ m order C
    (∀ c, boundary (boundary c) = 0) ∧
    -- Every relative cycle in a degree different from n - 1 bounds.
    (∀ k : ℤ, k ≠ n - 1 → ∀ c, rel k c → boundary c = 0 →
      ∃ d, rel (k + 1) d ∧ boundary d = c) ∧
    -- There are no boundaries into degree n - 1.
    (∀ d, rel n d → d = 0) ∧
    ∃ Z : Submodule ℤ (Chain B),
      (∀ c, c ∈ Z ↔ rel (n - 1) c ∧ boundary c = 0) ∧
      (∀ (w : W), ∀ c ∈ Z, P1HOM.actCh cs w c ∈ Z) ∧
      -- The induced-module identification is equivariant for W.
      ∃ e : Z ≃ₗ[ℤ] P7T32W.IndDet cs G,
        (∀ (w : W) (x y : Z), (y : Chain B) = P1HOM.actCh cs w x →
          e y = P7T32W.indAct cs G w (e x)) ∧
        (∀ u : W, ∃ x : Z, (x : Chain B) = P1HOM.aB cs κ m order C u ∧
          e x = ((-1 : ℤ) ^ cs.length u) •
            Representation.IndV.mk G.subtype (P1FILT.detRep cs G) u⁻¹ 1)

/-- (d). The successive stages are ordered by `lexLt`. The two modules
at `C` are the integral top cycles through `C` and strictly before `C`. -/
def FilteredHomology (κ : Bicolouring cs) (m : ℕ) (order : Label B → ℕ) (family : Family B) : Prop :=
  let n : ℤ := Fintype.card B
  let boundary := P1HOM.bdCh cs κ m order
  (∀ c, boundary (boundary c) = 0) ∧
  (∀ k : ℤ, k ≠ n - 1 → ∀ c, IsSigCh κ family k c → boundary c = 0 →
    ∃ d, IsSigCh κ family (k + 1) d ∧ boundary d = c) ∧
  (∀ d, IsSigCh κ family n d → d = 0) ∧
  -- The indices for the rank count are precisely the distinct blocks.
  (∀ (C C' : Finset (Label B)) (u u' : W), family C → family C' →
    (parkBlock cs κ (Dset κ m order C) C u = parkBlock cs κ (Dset κ m order C') C' u' ↔
      C = C' ∧ u⁻¹ * u' ∈ P7T32W.Gsub cs κ m order C)) ∧
  ∃ Z : Submodule ℤ (Chain B),
    (∀ c, c ∈ Z ↔ IsSigCh κ family (n - 1) c ∧ boundary c = 0) ∧
    (∀ (w : W), ∀ c ∈ Z, P1HOM.actCh cs w c ∈ Z) ∧
    Module.Free ℤ Z ∧ Module.finrank ℤ Z = Nat.card (P7T32W.Blocks cs κ m order family) ∧
    ∃ F P : Finset (Label B) → Submodule ℤ Z,
      (∀ C (x : Z), x ∈ F C ↔ ∀ S, (x : Chain B) S ≠ 0 → InSig κ order family C S) ∧
      (∀ C (x : Z), x ∈ P C ↔ ∀ S, (x : Chain B) S ≠ 0 → InPrev κ order family C S) ∧
      (∃ C, family C ∧ (∀ A, family A → A ≠ C → lexLt order A C) ∧ F C = ⊤) ∧
      ∀ C : Finset (Label B), family C →
        let G := P7T32W.Gsub cs κ m order C
        P C ≤ F C ∧
        (∀ (w : W) (x y : Z), (y : Chain B) = P1HOM.actCh cs w x →
          (x ∈ F C → y ∈ F C) ∧ (x ∈ P C → y ∈ P C)) ∧
        (∀ A, family A → lexLt order A C → F A ≤ P C) ∧
        (∀ A, family A → lexLt order A C →
          (∀ E, family E → lexLt order E C → E = A ∨ lexLt order E A) → P C = F A) ∧
        ((∀ A, family A → ¬ lexLt order A C) → P C = ⊥) ∧
        -- An equivariant surjection with kernel P C presents the subquotient.
        ∃ f : F C →ₗ[ℤ] P7T32W.IndDet cs G,
          Function.Surjective f ∧ (∀ x : F C, f x = 0 ↔ (x : Z) ∈ P C) ∧
          ∀ (w : W) (x y : F C), ((y : Z) : Chain B) = P1HOM.actCh cs w ((x : Z) : Chain B) →
            f y = P7T32W.indAct cs G w (f x)

/-- All cosets of a cluster enter at its stage. The strict predecessor
formula makes the stage before the first cluster void. -/
def ClusterFiltration (κ : Bicolouring cs) (m : ℕ) (order : Label B → ℕ)
    (family : Family B) : Prop :=
  ∀ C : Finset (Label B), family C → ∀ S : Face B,
    (InSig κ order family C S ↔ ∃ A u, family A ∧ (A = C ∨ lexLt order A C) ∧
      S ∈ P7T32.blockCl cs κ (Dset κ m order A) A u) ∧
    (InPrev κ order family C S ↔ ∃ A u, family A ∧ lexLt order A C ∧
      S ∈ P7T32.blockCl cs κ (Dset κ m order A) A u)

/-- The four clauses in the face presentation whose cluster order is lexicographic. -/
def AttachmentInFrame (κ : Bicolouring cs) (m : ℕ) (order : Label B → ℕ)
    (family : Family B) : Prop :=
  BlockAttachment cs κ m order family ∧ StageHomology cs κ m order family ∧
  FilteredHomology cs κ m order family ∧ ClusterFiltration cs κ m order family

/-- The block in the printed coordinates, with its pointwise stabiliser. -/
def WallBlock (χ : Bicolouring cs) (D C : Finset (Label B)) (z : W) : Set (Face B) :=
  {S | ∃ f ⊆ C, D ⊆ f ∧ ∃ v ∈ ptStab cs (xSpan χ D), S = capFace χ f (z * v)}

/-- The group `W_X` in the printed relative homology and subquotients. -/
def WallStabilizer (X : Submodule ℝ (B →₀ ℝ)) : Subgroup W where
  carrier := ptStab cs X
  one_mem' := by
    intro x _
    exact F16.Glue.geometricRepresentation_one_apply cs x
  mul_mem' := by
    intro g h hg hh x hx
    rw [F16.Glue.geometricRepresentation_mul_apply, hh x hx, hg x hx]
  inv_mem' := by
    intro g hg x hx
    have he := congrArg (CoxeterSystem.geometricRepresentation cs g⁻¹) (hg x hx)
    rw [← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel,
      F16.Glue.geometricRepresentation_one_apply] at he
    exact he.symm

/-- A change of stabiliser coordinates for the induced determinant module. -/
def InducedIdentification (G K : Subgroup W) : Prop :=
  ∃ e : P7T32W.IndDet cs G ≃ₗ[ℤ] P7T32W.IndDet cs K,
    ∀ w x, e (P7T32W.indAct cs G w x) = P7T32W.indAct cs K w (e x)

open Classical in
/-- The original positive parking complex, with its exchanged-word face chart.
On faces, the chart sends a label to its half-step and preserves the degree. -/
def PositiveChart [DecidableEq B] (χ : Bicolouring cs) (m : ℕ) (order' : Label B → ℕ) : Prop :=
  let χ' := P1T51B.swapC χ
  let K := P1T51B.cpfPos cs χ m
  let H := P1T51B.H χ m
  ∃ Φ : Face B → Face B,
    Set.BijOn Φ (K : Set (Face B)) {S | InAll χ' (P1HOM.Fam χ m) S} ∧
    (∀ S ∈ K, ∀ T ∈ K, S ⊆ T ↔ Φ S ⊆ Φ T) ∧
    (∀ S ∈ K, (Φ S).card = S.card) ∧
    (∀ S ∈ K, ∀ w : W, Φ (S.image (actVtx cs w)) = (Φ S).image (actVtx cs w)) ∧
    (∀ f ∈ gammaP χ m, (∀ a ∈ f, a.1 ∈ positiveRoots cs) → ∀ z : W,
      Φ (capFace χ f z) = pf χ' (f.image H) z) ∧
    ∀ C, IsCl χ m C → (∀ a ∈ C, a.1 ∈ positiveRoots cs) → ∀ z : W,
      let D := Dpos χ m order' C
      let C' := C.image H
      let D' := Dset χ' m order' C'
      Φ (capFace χ D z) = pf χ' D' z ∧
      Φ '' WallBlock cs χ D C z = (parkBlock cs χ' D' C' z : Set (Face B)) ∧
      WallStabilizer cs (xSpan χ D) = P7T32W.Gsub cs χ' m order' C'

/-- Identifies the library labels and determinant character with the Wall
form and reflection action in the paper. -/
def WallModel (χ : Bicolouring cs) (m : ℕ) (order : Label B → ℕ) : Prop :=
  IsAdjB cs (gamC χ) (Bstar cs (gamC χ)) ∧
  (∀ f ⊆ labelsM cs m, f ∈ gammaP χ m ↔ ∀ a ∈ f, ∀ b ∈ f, order a < order b →
    CAP11CX.Eform cs (gamC χ) a.1 b.1 = 0) ∧
  ∀ w : W, LinearMap.det (CoxeterSystem.geometricRepresentation cs w) = (-1 : ℝ) ^ cs.length w

/-- Theorem 3.2 of the earlier paper on parabolic geometry and homology, with both parking complexes in their shelling
orders. `IsLabOrd` records the position order and the choice among ties. -/
def Theorem32 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)
    [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    ∀ (order order' : Label B → ℕ), IsLabOrd cs χ m order →
    IsLabOrd cs (P1T51B.swapC χ) m order' →
      WallModel cs χ m order ∧
      -- Full complex, in word order.
      AttachmentInFrame cs χ m order (IsCl χ m) ∧
      -- Positive complex, in the exchanged word pulled back by the half-step.
      AttachmentInFrame cs (P1T51B.swapC χ) m order' (P1HOM.Fam χ m) ∧
      -- The vertices and blocks in the paper's point coordinates.
      (∀ S, InAll χ (IsCl χ m) S ↔ S ∈ cpfL cs χ m) ∧
      (∀ f ∈ gammaP χ m, ∀ z : W, capFace χ f z = pf χ f (z * χ.prod false)) ∧
      (∀ C, IsCl χ m C → ∀ z : W,
        let D := Dset χ m order C
        let G := P7T32W.Gsub cs χ m order C
        let K := WallStabilizer cs (xSpan χ D)
        BlockDict χ D C z ∧
        (K : Set W) = (fun g => χ.prod false * g * (χ.prod false)⁻¹) '' (G : Set W) ∧
        InducedIdentification cs G K) ∧
      PositiveChart cs χ m order'

end Statement

section Proof

open private dposImage dposSubset memBlock from Library.Steps.P1blk
open private memGsub prevIff sg sg_mul sg_inv sg_sq detRep_apply from Library.Steps.P7t32w
open private wf_one from Library.Steps.P1hom

variable {B W : Type} [Fintype B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

private theorem filtration_by_closures (κ : Bicolouring cs) (m : ℕ) (order : Label B → ℕ)
    (family : Family B) : ClusterFiltration cs κ m order family := by
  classical
  intro C _ S
  have closure (A : Finset (Label B)) : (∃ z : W, S ⊆ pf κ A z) ↔
      ∃ u : W, S ∈ P7T32.blockCl cs κ (Dset κ m order A) A u := by
    constructor
    · rintro ⟨z, hz⟩
      have hD : Dset κ m order A ⊆ A := fun _ ha => (P1FCP.mem_filter_any.mp ha).1
      have hW : (1 : W) ∈ P1C53B.WF cs κ (Dset κ m order A) := wf_one (κ := κ) _
      have full : pf κ A z ∈ parkBlock cs κ (Dset κ m order A) A z :=
        (memBlock κ).mpr ⟨A, 1, hD, Finset.Subset.refl _, hW, by rw [mul_one]⟩
      exact ⟨z, Finset.mem_biUnion.mpr ⟨pf κ A z, full, Finset.mem_powerset.mpr hz⟩⟩
    · rintro ⟨u, hS⟩
      obtain ⟨T, hT, hST⟩ := Finset.mem_biUnion.mp hS
      obtain ⟨f, v, _, hf, _, rfl⟩ := (memBlock κ).mp hT
      exact ⟨u * v, (Finset.mem_powerset.mp hST).trans ((P1FCP.pf_sub_iff κ f A (u * v)).mpr hf)⟩
  rw [prevIff]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨A, z, hA, hOrder, hz⟩
    obtain ⟨u, hu⟩ := (closure A).mp ⟨z, hz⟩
    exact ⟨A, u, hA, hOrder, hu⟩
  · rintro ⟨A, u, hA, hOrder, hu⟩
    obtain ⟨z, hz⟩ := (closure A).mpr ⟨u, hu⟩
    exact ⟨A, z, hA, hOrder, hz⟩
  · rintro ⟨A, z, hA, hOrder, hz⟩
    obtain ⟨u, hu⟩ := (closure A).mp ⟨z, hz⟩
    exact ⟨A, u, hA, hOrder, hu⟩
  · rintro ⟨A, u, hA, hOrder, hu⟩
    obtain ⟨z, hz⟩ := (closure A).mpr ⟨u, hu⟩
    exact ⟨A, z, hA, hOrder, hz⟩

private theorem fromFrame {κ : Bicolouring cs} {m : ℕ} {order : Label B → ℕ}
    {family : Family B} (h : P7T32W.WHOLE cs κ m order family)
    (relative : REL713 cs κ m order family) : AttachmentInFrame cs κ m order family := by
  refine ⟨?_, ⟨relative, ?_⟩, ?_, filtration_by_closures κ m order family⟩
  · intro C u hC
    obtain ⟨⟨L, down, disjoint, join, rim, equiv⟩, meeting⟩ :=
      h.1 C (Dset κ m order C) u hC rfl
    exact ⟨⟨L, down, disjoint, join, equiv, rim⟩, meeting⟩
  · intro C hC
    obtain ⟨square, vanishing, noChainsAbove, Z, cycles, stable, e, equiv, gens⟩ := h.2.1 C hC
    refine ⟨square, vanishing, noChainsAbove, Z, cycles, stable, e, equiv, ?_⟩
    intro u
    let x : Z := ⟨P1HOM.aB cs κ m order C u, (cycles _).mpr ((relative C hC).2.1 u)⟩
    exact ⟨x, rfl, gens u x rfl⟩
  · obtain ⟨square, _, vanishing, noChainsAbove, blocks, _, Z, cycles, stable, free, _, rank, _, filtration⟩ := h.2.2
    exact ⟨square, vanishing, noChainsAbove, blocks, Z, cycles, stable, free, rank, filtration⟩

private theorem stabilizer_carrier (κ : Bicolouring cs) (m : ℕ) (order : Label B → ℕ)
    (C : Finset (Label B)) :
    (P7T32W.Gsub cs κ m order C : Set W) = (P1C53B.WF cs κ (Dset κ m order C) : Set W) := by
  classical
  ext w
  exact memGsub

private theorem translate_induced {G K : Subgroup W} (c : W)
    (maps : ∀ g ∈ G, c * g * c⁻¹ ∈ K) :
    ∃ f : P7T32W.IndDet cs G →ₗ[ℤ] P7T32W.IndDet cs K,
      ∀ x a, f (Representation.IndV.mk G.subtype (P1FILT.detRep cs G) x a) =
        Representation.IndV.mk K.subtype (P1FILT.detRep cs K) (c * x) a := by
  classical
  let lin : MonoidAlgebra ℤ W →ₗ[ℤ] ℤ →ₗ[ℤ] P7T32W.IndDet cs K :=
    (Finsupp.linearCombination ℤ fun x : W =>
      Representation.IndV.mk K.subtype (P1FILT.detRep cs K) (c * x)).comp
      (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap
  have lin_single (x : W) : lin (MonoidAlgebra.single x 1) =
      Representation.IndV.mk K.subtype (P1FILT.detRep cs K) (c * x) := by
    change Finsupp.linearCombination ℤ (fun t : W =>
      Representation.IndV.mk K.subtype (P1FILT.detRep cs K) (c * t)) (Finsupp.single x 1) = _
    exact (Finsupp.linearCombination_single ℤ (1 : ℤ) x).trans (one_smul ℤ _)
  let lift := TensorProduct.lift lin
  have lift_single (x : W) (a : ℤ) : lift (TensorProduct.tmul ℤ (MonoidAlgebra.single x 1) a) =
      Representation.IndV.mk K.subtype (P1FILT.detRep cs K) (c * x) a := by
    exact (TensorProduct.lift.tmul _ _).trans
      (congrArg (fun L : ℤ →ₗ[ℤ] P7T32W.IndDet cs K => L a) (lin_single x))
  let source := Representation.tprod ((Representation.leftRegular ℤ W).comp G.subtype) (P1FILT.detRep cs G)
  let target := Representation.tprod ((Representation.leftRegular ℤ W).comp K.subtype) (P1FILT.detRep cs K)
  have regular_single (v x : W) : (Representation.leftRegular ℤ W) v (MonoidAlgebra.single x 1) =
      MonoidAlgebra.single (v * x) 1 := by simp
  have invariant (g : G) : lift.comp (source g) = lift := by
    refine TensorProduct.ext (MonoidAlgebra.lhom_ext' fun x => LinearMap.ext_ring (LinearMap.ext_ring ?_))
    let k : K := ⟨c * (g : W) * c⁻¹, maps g g.property⟩
    have same_sign : sg cs (k : W) = sg cs (g : W) := by
      change sg cs (c * (g : W) * c⁻¹) = _
      rw [sg_mul, sg_mul, sg_inv]
      calc
        (sg cs c * sg cs (g : W)) * sg cs c = sg cs (g : W) * (sg cs c * sg cs c) := by ring
        _ = sg cs (g : W) := by rw [sg_sq, mul_one]
    have same_det : P1FILT.detRep cs G g 1 = P1FILT.detRep cs K k 1 := by
      rw [detRep_apply, detRep_apply, same_sign]
    have same_index : (k : W) * (c * x) = c * ((g : W) * x) := by
      change (c * (g : W) * c⁻¹) * (c * x) = _
      group
    change lift (TensorProduct.tmul ℤ ((Representation.leftRegular ℤ W) (g : W) (MonoidAlgebra.single x 1))
      (P1FILT.detRep cs G g 1)) = lift (TensorProduct.tmul ℤ (MonoidAlgebra.single x 1) 1)
    rw [regular_single, lift_single, lift_single, ← same_index, same_det]
    have coinv := Representation.Coinvariants.mk_self_apply target k
      (TensorProduct.tmul ℤ (MonoidAlgebra.single (c * x) 1) (1 : ℤ))
    change Representation.Coinvariants.mk target (TensorProduct.tmul ℤ
      ((Representation.leftRegular ℤ W) (k : W) (MonoidAlgebra.single (c * x) 1))
      (P1FILT.detRep cs K k 1)) = _ at coinv
    rw [regular_single] at coinv
    exact coinv
  exact ⟨Representation.Coinvariants.lift source lift invariant, lift_single⟩

private theorem induced_conjugate {G K : Subgroup W} (c : W)
    (carrier : (K : Set W) = (fun g => c * g * c⁻¹) '' (G : Set W)) : InducedIdentification cs G K := by
  have forward : ∀ g ∈ G, c * g * c⁻¹ ∈ K := by
    intro g hg
    change c * g * c⁻¹ ∈ (K : Set W)
    rw [carrier]
    exact ⟨g, hg, rfl⟩
  have reverse : ∀ k ∈ K, c⁻¹ * k * (c⁻¹)⁻¹ ∈ G := by
    intro k hk
    have hk' : k ∈ (K : Set W) := hk
    rw [carrier] at hk'
    obtain ⟨g, hg, rfl⟩ := hk'
    have eq : c⁻¹ * (c * g * c⁻¹) * (c⁻¹)⁻¹ = g := by group
    rwa [eq]
  obtain ⟨f, hf⟩ := translate_induced (cs := cs) c forward
  obtain ⟨g, hg⟩ := translate_induced (cs := cs) c⁻¹ reverse
  have gf : g.comp f = LinearMap.id := by
    apply Representation.IndV.hom_ext
    intro x
    apply LinearMap.ext
    intro a
    change g (f (Representation.IndV.mk G.subtype (P1FILT.detRep cs G) x a)) =
      Representation.IndV.mk G.subtype (P1FILT.detRep cs G) x a
    rw [hf, hg]
    exact congrArg (fun t => Representation.IndV.mk G.subtype (P1FILT.detRep cs G) t a) (by group)
  have fg : f.comp g = LinearMap.id := by
    apply Representation.IndV.hom_ext
    intro x
    apply LinearMap.ext
    intro a
    change f (g (Representation.IndV.mk K.subtype (P1FILT.detRep cs K) x a)) =
      Representation.IndV.mk K.subtype (P1FILT.detRep cs K) x a
    rw [hg, hf]
    exact congrArg (fun t => Representation.IndV.mk K.subtype (P1FILT.detRep cs K) t a) (by group)
  let e := LinearEquiv.ofBijective f ⟨Function.LeftInverse.injective (fun x => LinearMap.congr_fun gf x),
    fun y => ⟨g y, LinearMap.congr_fun fg y⟩⟩
  refine ⟨e, fun w x => ?_⟩
  have equiv : f.comp (P7T32W.indAct cs G w) = (P7T32W.indAct cs K w).comp f := by
    apply Representation.IndV.hom_ext
    intro t
    apply LinearMap.ext
    intro a
    change f (Representation.ind G.subtype (P1FILT.detRep cs G) w
      (Representation.IndV.mk G.subtype (P1FILT.detRep cs G) t a)) =
      Representation.ind K.subtype (P1FILT.detRep cs K) w
        (f (Representation.IndV.mk G.subtype (P1FILT.detRep cs G) t a))
    simp only [Representation.ind_mk, hf, mul_assoc]
  exact LinearMap.congr_fun equiv x

open scoped InnerProductSpace in
private theorem determinant_character [DecidableEq B] (χ : Bicolouring cs)
    (hirr : IsIrreducible M) (w : W) :
    LinearMap.det (CoxeterSystem.geometricRepresentation cs w) = (-1 : ℝ) ^ cs.length w := by
  let realization : F18.CoxFactor := F18.CoxFactor.mk B M W cs χ hirr
  obtain ⟨core, geometricInner, _⟩ := EUCLV.unitProof_EUCLV realization
  let : InnerProductSpace.Core ℝ (B →₀ ℝ) := core
  let : NormedAddCommGroup (B →₀ ℝ) := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ (B →₀ ℝ) := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ _)
  let σ := CoxeterSystem.geometricRepresentation cs
  have inner_eq (x y : B →₀ ℝ) : ⟪x, y⟫_ℝ = CoxeterMatrix.geometricForm M x y := geometricInner x y
  have simple_det (i : B) : LinearMap.det (σ (cs.simple i)) = -1 := by
    let a : B →₀ ℝ := simpleRoot i
    have root_norm : CoxeterMatrix.geometricForm M a a = 1 := by
      simpa only [a, F16.Glue.geometricRepresentation_one_apply] using
        F16.Glue.geometricForm_root_self cs (1 : W) i
    have root_ne : a ≠ 0 := by
      intro h
      rw [h, map_zero] at root_norm
      exact zero_ne_one root_norm
    have norm_sq : ‖a‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, inner_eq, root_norm]
    have reflection : (RSV2.tR a).toLinearEquiv.toLinearMap = σ (cs.simple i) := by
      apply LinearMap.ext
      intro x
      change RSV2.tR a x = σ (cs.simple i) x
      rw [RSV2.tR_apply, inner_eq, norm_sq, div_one]
      simpa only [a, σ, one_mul, inv_one, mul_one, F16.Glue.geometricRepresentation_one_apply] using
        (F16.Glue.geometricRepresentation_conj_apply cs (1 : W) i x).symm
    rw [← reflection, RSV2.tR, Submodule.det_reflection, Submodule.orthogonal_orthogonal,
      finrank_span_singleton root_ne, pow_one]
  obtain ⟨word, reduced, rfl⟩ := cs.exists_isReduced w
  rw [reduced.eq]
  clear reduced
  induction word with
  | nil =>
    rw [CoxeterSystem.wordProd_nil, map_one]
    exact LinearMap.det_id
  | cons i word ih =>
    rw [CoxeterSystem.wordProd_cons, map_mul]
    change LinearMap.det ((σ (cs.simple i)).comp (σ (cs.wordProd word))) = _
    rw [LinearMap.det_comp, simple_det, ih, List.length_cons, pow_succ, mul_comm]

set_option maxHeartbeats 800000 in
private theorem positiveChart [DecidableEq B] (hirr : IsIrreducible M) (χ : Bicolouring cs)
    {m : ℕ} (hm : 1 ≤ m) {order order' : Label B → ℕ} (horder : IsLabOrd cs χ m order)
    (horder' : IsLabOrd cs (P1T51B.swapC χ) m order')
    (allCpf : ∀ S, InAll (P1T51B.swapC χ) (P1HOM.Fam χ m) S → S ∈ cpfL cs (P1T51B.swapC χ) m) :
    PositiveChart cs χ m order' := by
  classical
  let χ' := P1T51B.swapC χ
  let c := χ.prod false
  have hc : c * c = 1 := HXP1T51BAux.Half.prod_mul_self χ false
  have hinv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
  obtain ⟨_, wallFaces, wallSpans, _, wallPos, _⟩ := P7DICT.unitProof_P7DICT
  have wallFace := wallFaces B W M cs hirr χ m hm
  obtain ⟨Φ, bij, inclusion, card, equiv, formula, _, _⟩ :=
    P1FRT.unitProof_P1FRT B W M cs hirr χ m hm order horder order' horder'
  have faces : (P1S84BP.famFaces cs χ' m (P1HOM.Fam χ m) : Set (Face B)) =
      {S | InAll χ' (P1HOM.Fam χ m) S} := by
    ext S
    change S ∈ P1S84BP.famFaces cs χ' m (P1HOM.Fam χ m) ↔ InAll χ' (P1HOM.Fam χ m) S
    rw [P1S84BP.famFaces, Finset.mem_filter]
    constructor
    · rintro ⟨_, f, C, z, hC, hf, rfl⟩
      exact ⟨C, z, hC, (P1FCP.pf_sub_iff χ' f C z).mpr hf⟩
    · intro hS
      have hCpf := allCpf S hS
      obtain ⟨C, z, hC, hSZ⟩ := hS
      obtain ⟨f, hf, rfl⟩ := P1FCP.sub_pf χ' C z S hSZ
      exact ⟨hCpf, f, C, z, hC, hf, rfl⟩
  have wallFormula (f : Finset (Label B)) (hf : f ∈ gammaP χ m)
      (hp : ∀ a ∈ f, a.1 ∈ positiveRoots cs) (z : W) :
      Φ (capFace χ f z) = pf χ' (f.image (P1T51B.H χ m)) z := by
    calc
      Φ (capFace χ f z) = Φ (pf χ f (z * c)) := congrArg Φ (wallFace f hf z).1
      _ = pf χ' (f.image (P1T51B.H χ m)) ((z * c) * c) := formula f (z * c) hf hp
      _ = pf χ' (f.image (P1T51B.H χ m)) z :=
        congrArg (pf χ' (f.image (P1T51B.H χ m))) (by rw [mul_assoc, hc, mul_one])
  refine ⟨Φ, faces ▸ bij, inclusion, card, equiv, wallFormula, ?_⟩
  obtain ⟨cosetGroups, transportBlocks, _⟩ := P1BLK.unitProof_P1BLK.2.2 B W M cs hirr χ m hm order' horder'
  intro C hC hPositive z
  let D := Dpos χ m order' C
  let C' := C.image (P1T51B.H χ m)
  let D' := Dset χ' m order' C'
  have hD : D ⊆ C := dposSubset χ m order' C
  have hImage : D.image (P1T51B.H χ m) = D' := dposImage χ m order' C
  have hDf : D ∈ gammaP χ m := P1FCP.gammaP_sub χ m hC.1 hD
  refine ⟨(wallFormula D hDf (fun a ha => hPositive a (hD ha)) z).trans (congrArg (fun f => pf χ' f z) hImage), ?_, ?_⟩
  · have blockEq : WallBlock cs χ D C z = (parkBlock cs χ D C (z * c) : Set (Face B)) :=
      (wallPos B W M cs hirr χ m hm order' horder' C hC hPositive z).1
    have hz : (z * c) * c = z := by rw [mul_assoc, hc, mul_one]
    have transported := (transportBlocks C (z * c) ⟨hC, hPositive⟩).trans
      (congrArg (parkBlock cs χ' D' C') hz)
    rw [blockEq, ← transported]
    ext S
    constructor
    · rintro ⟨T, hT, rfl⟩
      obtain ⟨f, v, hDf, hfC, hv, rfl⟩ := (memBlock χ).mp hT
      refine P1FCP.mem_image_any.mpr ⟨(f, v), Finset.mem_product.mpr
        ⟨P1FCP.mem_filter_any.mpr ⟨Finset.mem_powerset.mpr hfC, hDf⟩, hv⟩, ?_⟩
      exact (formula f ((z * c) * v) (P1FCP.gammaP_sub χ m hC.1 hfC)
        (fun a ha => hPositive a (hfC ha))).symm
    · intro hS
      obtain ⟨⟨f, v⟩, hfV, rfl⟩ := P1FCP.mem_image_any.mp hS
      obtain ⟨hf, hv⟩ := Finset.mem_product.mp hfV
      obtain ⟨hfC, hDf⟩ := P1FCP.mem_filter_any.mp hf
      have hf' := Finset.mem_powerset.mp hfC
      exact ⟨pf χ f ((z * c) * v), (memBlock χ).mpr ⟨f, v, hDf, hf', hv, rfl⟩,
        formula f ((z * c) * v) (P1FCP.gammaP_sub χ m hC.1 hf') (fun a ha => hPositive a (hf' ha))⟩
  · have hSpan := (wallSpans B W M cs hirr χ m hm D hDf).2
    have hGroups : P1C53B.WF cs χ D = (P1C53B.WF cs χ' D').image (fun v => c * v * c) :=
      cosetGroups C ⟨hC, hPositive⟩
    apply SetLike.coe_injective
    change ptStab cs (xSpan χ D) = (P7T32W.Gsub cs χ' m order' C' : Set W)
    rw [stabilizer_carrier, hSpan, hGroups, Finset.coe_image, ← Set.image_comp, hinv]
    have compose : (fun g => c * g * c) ∘ (fun g => c * g * c) = id := by
      funext g
      change c * (c * g * c) * c = g
      calc
        c * (c * g * c) * c = (c * c) * g * (c * c) := by simp only [mul_assoc]
        _ = g := by rw [hc, one_mul, mul_one]
    rw [compose, Set.image_id]

theorem relative_attachment : Theorem32 := by
  classical
  intro B W _ _ M _ _ cs hirr χ m hm order order' horder horder'
  obtain ⟨fullFaces, hFull, hPos⟩ := P7T32W.unitProof_P7T32W B W M cs hirr χ m hm order horder order' horder'
  obtain ⟨⟨_, rFull, _⟩, ⟨_, rPos, _⟩⟩ :=
    P1REL.unitProof_P1REL B W M cs hirr χ m hm order horder order' horder'
  obtain ⟨wallAdj, wallFaces, wallSpans, wallFull, _, _⟩ := P7DICT.unitProof_P7DICT
  have wallFace := wallFaces B W M cs hirr χ m hm
  have wallModel : WallModel cs χ m order :=
    ⟨(wallAdj B W M cs hirr χ m hm).1,
      fun f hf => (P7T21.unitProof_P7T21 B W M cs hirr χ m hm order horder (gamC χ) rfl f hf).2,
      determinant_character χ hirr⟩
  refine ⟨wallModel, fromFrame hFull rFull, fromFrame hPos rPos, fullFaces, fun f hf z => (wallFace f hf z).1, ?_,
    positiveChart hirr χ hm horder horder' hPos.2.2.2.1⟩
  intro C hC z
  have hD : Dset χ m order C ⊆ C := fun _ ha => (P1FCP.mem_filter_any.mp ha).1
  have hG : (WallStabilizer cs (xSpan χ (Dset χ m order C)) : Set W) =
      (fun g => χ.prod false * g * (χ.prod false)⁻¹) '' (P7T32W.Gsub cs χ m order C : Set W) := by
    rw [stabilizer_carrier]
    exact (wallSpans B W M cs hirr χ m hm _ (P1FCP.gammaP_sub χ m hC.1 hD)).2
  exact ⟨wallFull B W M cs hirr χ m hm order horder C hC z, hG, induced_conjugate (χ.prod false) hG⟩

end Proof
end PaperVII.RelativeAttachment
