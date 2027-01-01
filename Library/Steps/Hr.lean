/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P7ratt
public import Library.Steps.Cap33
public import Library.Steps.P7c36r
public import Library.Steps.Vii410

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace ParkingHomology

noncomputable section

section Quotient
variable {R A : Type*} [Ring R] [AddCommGroup A] [Module R A]

/-- Cycles in one homogeneous chain group, viewed inside the ambient module. -/
abbrev Cycles (d : A →ₗ[R] A) (chains : Submodule R A) : Submodule R A :=
  chains ⊓ LinearMap.ker d

/-- The image of the incoming boundary inside the cycle module. -/
def boundaries (d : A →ₗ[R] A) (chains incoming : Submodule R A) :
    Submodule R (Cycles d chains) :=
  (incoming.map d).comap (Cycles d chains).subtype

/-- Augmented homology in the degree belonging to the given chain group. -/
abbrev Homology (d : A →ₗ[R] A) (chains incoming : Submodule R A) :=
  Cycles d chains ⧸ boundaries d chains incoming

abbrev classOf (d : A →ₗ[R] A) (chains incoming : Submodule R A) :
    Cycles d chains →ₗ[R] Homology d chains incoming :=
  (boundaries d chains incoming).mkQ

private theorem boundaries_eq_bot (d : A →ₗ[R] A) (chains incoming : Submodule R A)
    (h : incoming = ⊥) : boundaries d chains incoming = ⊥ := by
  simp [boundaries, h]

/-- The canonical identification when there are no incoming chains. -/
def topIso (d : A →ₗ[R] A) (chains incoming : Submodule R A)
    (h : incoming = ⊥) : Homology d chains incoming ≃ₗ[R] Cycles d chains :=
  (boundaries d chains incoming).quotEquivOfEqBot (boundaries_eq_bot d chains incoming h)

@[simp] theorem topIso_classOf (d : A →ₗ[R] A) (chains incoming : Submodule R A)
    (h : incoming = ⊥) (z : Cycles d chains) :
    topIso d chains incoming h (classOf d chains incoming z) = z :=
  rfl

private theorem homology_subsingleton (d : A →ₗ[R] A)
    (chains incoming : Submodule R A)
    (h : ∀ z : Cycles d chains, ∃ x ∈ incoming, d x = (z : A)) :
    Subsingleton (Homology d chains incoming) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨z, rfl⟩ := (boundaries d chains incoming).mkQ_surjective a
  obtain ⟨z', rfl⟩ := (boundaries d chains incoming).mkQ_surjective b
  have hzero (y : Cycles d chains) : classOf d chains incoming y = 0 := by
    obtain ⟨x, hx, hdx⟩ := h y
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, hx, hdx⟩
  exact (hzero z).trans (hzero z').symm

/-- An ambient action descends to the indicated map on homology. -/
def InducedAction (d : A →ₗ[R] A) (chains incoming : Submodule R A)
    (f : A → A) (F : Module.End R (Homology d chains incoming)) : Prop :=
  ∀ z : Cycles d chains, ∃ z' : Cycles d chains,
    (z' : A) = f (z : A) ∧
      F (classOf d chains incoming z) = classOf d chains incoming z'

end Quotient

section AbstractSimplicial
variable {V : Type*}

/-- The summand in reduced degree k - 1, in the increasing orientation.
A void complex has no summand even at k = 0. -/
def simplicialChains (K : Set (Finset V)) (k : ℕ) :
    Submodule ℤ (Finset V →₀ ℤ) :=
  Finsupp.supported ℤ ℤ {s | s ∈ K ∧ s.card = k}

/-- The augmented boundary deletes each vertex with its orientation sign. -/
def simplicialBoundary [LinearOrder V] : (Finset V →₀ ℤ) →ₗ[ℤ] (Finset V →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun s =>
    ∑ v ∈ s, Finsupp.single (s.erase v) ((-1 : ℤ) ^ (s.filter (· < v)).card)

/-- The class map in reduced degree n - 1 is an isomorphism. Its inverse
is natural for the actions of a group on the cycles and their classes. -/
def TopCycleStatement : Prop :=
  ∀ (V : Type*) [LinearOrder V] (K : Set (Finset V)),
    (∀ s ∈ K, ∀ t ⊆ s, t ∈ K) →
    ∀ n : ℕ, (∀ s ∈ K, s.card ≤ n) →
      let d := simplicialBoundary (V := V)
      let chains := simplicialChains K n
      let incoming := simplicialChains K (n + 1)
      ∃ e : Homology d chains incoming ≃ₗ[ℤ] Cycles d chains,
        (∀ z, e (classOf d chains incoming z) = z) ∧
        ∀ (G : Type*) [Group G]
          (cycleAction : G →* Module.End ℤ (Cycles d chains))
          (homologyAction : G →* Module.End ℤ (Homology d chains incoming)),
          (∀ w z, homologyAction w (classOf d chains incoming z) =
            classOf d chains incoming (cycleAction w z)) →
          ∀ w x, e (homologyAction w x) = cycleAction w (e x)

theorem topCycles : TopCycleStatement := by
  intro V _ K _ n hdim
  have h : simplicialChains K (n + 1) = ⊥ := by
    apply eq_bot_iff.mpr
    intro c hc
    rw [Submodule.mem_bot]
    ext s
    by_contra hs
    have hs' : s ∈ ({t | t ∈ K ∧ t.card = n + 1} : Set (Finset V)) :=
      (Finsupp.mem_supported ℤ c).mp hc (Finsupp.mem_support_iff.mpr hs)
    exact (Nat.not_succ_le_self n) (by simpa only [hs'.2] using hdim s hs'.1)
  refine ⟨topIso _ _ _ h, fun _ => rfl, ?_⟩
  intro G _ gZ gH hAct w x
  obtain ⟨z, rfl⟩ := (boundaries _ _ _).mkQ_surjective x
  change topIso _ _ _ h (gH w (classOf _ _ _ z)) = gZ w (topIso _ _ _ h (classOf _ _ _ z))
  rw [hAct, topIso_classOf, topIso_classOf]

end AbstractSimplicial

section Parking

open F1 F16 FUSS P1OF P1HOM P1REL
open PaperVII.RelativeAttachment
open private HXP1HOMAux.boundary HXP1HOMAux.bd_act HXP1HOMAux.act_apply
  HXP1HOMAux.move HXP1HOMAux.move_pf HXP1HOMAux.move_inv from Library.Steps.P1hom

attribute [local instance] FUSS.FussVtx.linearOrder

abbrev ParkingFace (B : Type) := Finset (FussVtx B)
abbrev Coefficients (B : Type) := ParkingFace B → ℚ

/-- Coefficient functions supported on the stated faces. -/
def supported (R : Type) [Ring R] [Module R ℚ] {B : Type}
    (p : ParkingFace B → Prop) : Submodule R (Coefficients B) where
  carrier := {c | ∀ S, c S ≠ 0 → p S}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy S hS
    by_contra hp
    have hx0 : x S = 0 := by by_contra hn; exact hp (hx S hn)
    have hy0 : y S = 0 := by by_contra hn; exact hp (hy S hn)
    exact hS (by simp [hx0, hy0])
  smul_mem' := by
    intro r x hx S hS
    apply hx S
    intro h
    exact hS (by simp [h])

/-- The integral coefficient lattice inside the rational coordinate space. -/
def integralCoefficients (B : Type) : Submodule ℤ (Coefficients B) where
  carrier := {c | IsIntCh c}
  zero_mem' := fun _ => ⟨0, by simp⟩
  add_mem' := by
    intro a b ha hb S
    obtain ⟨x, hx⟩ := ha S
    obtain ⟨y, hy⟩ := hb S
    exact ⟨x + y, by simp [hx, hy]⟩
  smul_mem' := by
    intro a c hc S
    obtain ⟨x, hx⟩ := hc S
    exact ⟨a * x, by simp [Pi.smul_apply, hx, zsmul_eq_mul]⟩

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

def relativeChains (κ : Bicolouring cs) (order : Label B → ℕ)
    (family : Family B) (C : Finset (Label B)) (j : ℤ) :
    Submodule ℤ (Coefficients B) :=
  integralCoefficients B ⊓ supported ℤ
    (fun S => InSig κ order family C S ∧ ¬ InPrev κ order family C S ∧ (S.card : ℤ) = j + 1)

def relativeBoundary (κ : Bicolouring cs) (m : ℕ) (order : Label B → ℕ)
    (family : Family B) (C : Finset (Label B)) :
    Coefficients B →ₗ[ℤ] Coefficients B where
  toFun := relBdy cs κ m order family C
  map_add' x y := by
    classical
    funext S
    have hbd : bdCh cs κ m order (x + y) = bdCh cs κ m order x + bdCh cs κ m order y :=
      (HXP1HOMAux.boundary (cs := cs) (κ := κ) (m := m) order).map_add x y
    by_cases h : InPrev κ order family C S <;> simp only [relBdy, h, ite_true, ite_false,
      hbd, Pi.add_apply, add_zero]
  map_smul' r x := by
    classical
    funext S
    have hbd : bdCh cs κ m order (r • x) = r • bdCh cs κ m order x :=
      ((HXP1HOMAux.boundary (cs := cs) (κ := κ) (m := m) order).restrictScalars ℤ).map_smul r x
    by_cases h : InPrev κ order family C S <;> simp only [relBdy, h, ite_true, ite_false,
      hbd, Pi.smul_apply, smul_zero, RingHom.id_apply]

/-- Relative attachment in the word presentation of either family. The
generator represented by the alternating chamber chain belongs to its coset. -/
def RelativeAttachment (κ : Bicolouring cs) (m : ℕ) (order : Label B → ℕ)
    (family : Family B) : Prop :=
  ∀ C, family C →
    let n : ℤ := Fintype.card B
    let d := relativeBoundary cs κ m order family C
    let A := relativeChains cs κ order family C
    let G := P7T32W.Gsub cs κ m order C
    (∀ j : ℤ, j ≠ n - 1 → Subsingleton (Homology d (A j) (A (j + 1)))) ∧
    ∃ e : Homology d (A (n - 1)) (A n) ≃ₗ[ℤ] P7T32W.IndDet cs G,
      (∀ w, InducedAction d (A (n - 1)) (A n) (actCh cs w)
        (e.symm.conj (P7T32W.indAct cs G w))) ∧
      (∀ u : W, ∃ z : Cycles d (A (n - 1)),
        (z : Coefficients B) = aB cs κ m order C u ∧
        e (classOf d (A (n - 1)) (A n) z) =
          ((-1 : ℤ) ^ cs.length u) •
            Representation.IndV.mk G.subtype (P1FILT.detRep cs G) u⁻¹ 1)

def parkingChainsQ (κ : Bicolouring cs) (family : Family B) (j : ℕ) :
    Submodule ℚ (Coefficients B) :=
  supported ℚ (fun S => InAll κ family S ∧ S.card = j)

abbrev parkingBoundary (κ : Bicolouring cs) (m : ℕ) (order : Label B → ℕ) :
    Coefficients B →ₗ[ℚ] Coefficients B :=
  HXP1HOMAux.boundary (cs := cs) (κ := κ) (m := m) order

/-- Reduced rational homology in degree n - 1. -/
abbrev ParkingTopQ (κ : Bicolouring cs) (m : ℕ) (order : Label B → ℕ)
    (family : Family B) :=
  Homology (parkingBoundary cs κ m order)
    (parkingChainsQ cs κ family (Fintype.card B))
    (parkingChainsQ cs κ family (Fintype.card B + 1))

/-- The trace on rational homology. The determinant is (-1) to Coxeter
length, and the fixed blocks are counted by pointwise fixed base flats. -/
def BlockCharacter (κ : Bicolouring cs) (m : ℕ) (order : Label B → ℕ)
    (family : Family B) : Prop :=
  ∀ w : W, ∃ F : Module.End ℚ (ParkingTopQ cs κ m order family),
    InducedAction (parkingBoundary cs κ m order)
      (parkingChainsQ cs κ family (Fintype.card B))
      (parkingChainsQ cs κ family (Fintype.card B + 1)) (actCh cs w) F ∧
    LinearMap.trace ℚ _ F = (-1 : ℚ) ^ cs.length w * (CAP33.fixBlk cs κ m order family w : ℚ)

/-- There is no block-indexed basis whose representatives are supported
on the facets of their own block closures. -/
def NoIncidenceBasis (κ : Bicolouring cs) (m : ℕ) (order : Label B → ℕ)
    (family : Family B) : Prop :=
  (∃ C, family C ∧ (Dset κ m order C).Nonempty) →
    ¬ ∃ b : Module.Basis (P7T32W.Blocks cs κ m order family) ℚ
        (ParkingTopQ cs κ m order family),
      ∀ (C : {C // family C}) (u : W)
        (z : Cycles (parkingBoundary cs κ m order)
          (parkingChainsQ cs κ family (Fintype.card B))),
        classOf (parkingBoundary cs κ m order) _
          (parkingChainsQ cs κ family (Fintype.card B + 1)) z =
          b ⟨C, QuotientGroup.mk u⟩ →
        ∀ S, (z : Coefficients B) S ≠ 0 → S ∈ CAP36.blkFac cs κ m order C.1 u

private theorem relativeAttachment_of_stage (κ : Bicolouring cs) (m : ℕ)
    (order : Label B → ℕ) (family : Family B)
    (stage : StageHomology cs κ m order family) :
    RelativeAttachment cs κ m order family := by
  classical
  intro C hC
  obtain ⟨_, exactOffTop, noIncoming, Z, hZ, stable, e, intertwines, generators⟩ := stage.2 C hC
  let n : ℤ := Fintype.card B
  let d := relativeBoundary cs κ m order family C
  let A := relativeChains cs κ order family C
  have hIn : A n = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    exact (Submodule.mem_bot ℤ).mpr (noIncoming x hx)
  have hCyc (c : Coefficients B) : c ∈ Cycles d (A (n - 1)) ↔ c ∈ Z := (hZ c).symm
  let q := topIso d (A (n - 1)) (A n) hIn
  let i : Cycles d (A (n - 1)) ≃ₗ[ℤ] Z :=
    { toFun := fun z => ⟨z.1, (hCyc z.1).mp z.2⟩
      invFun := fun z => ⟨z.1, (hCyc z.1).mpr z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let E := q.trans (i.trans e)
  constructor
  · intro j hj
    apply homology_subsingleton
    intro z
    exact exactOffTop j hj z z.2.1 z.2.2
  · refine ⟨E, ?_, ?_⟩
    · intro w z
      let z' : Cycles d (A (n - 1)) :=
        ⟨actCh cs w z.1, (hCyc _).mpr (stable w _ (i z).2)⟩
      refine ⟨z', rfl, E.injective ?_⟩
      change E (E.symm.conj (P7T32W.indAct cs _ w) (classOf d _ _ z)) =
        E (classOf d _ _ z')
      rw [LinearEquiv.conj_apply_apply, E.apply_symm_apply]
      change P7T32W.indAct cs _ w (e (i (q (classOf d _ _ z)))) =
        e (i (q (classOf d _ _ z')))
      simp only [q, topIso_classOf]
      exact (intertwines w (i z) (i z') rfl).symm
    · intro u
      obtain ⟨z' : Z, hz, he⟩ := generators u
      refine ⟨i.symm z', ?_, ?_⟩
      · exact hz
      · change e (i (q (classOf d _ _ (i.symm z')))) = _
        simpa only [q, topIso_classOf, LinearEquiv.apply_symm_apply] using he

private theorem facet_card (κ : Bicolouring cs) (m : ℕ) (family : Family B)
    (hFam : ∀ C, family C → IsCl κ m C)
    {C : Finset (Label B)} (hC : family C) (u : W) :
    (pf κ C u).card = Fintype.card B :=
  (P1FCP.pf_card κ C u).trans (hFam C hC).2

private theorem no_rational_incoming (κ : Bicolouring cs) (m : ℕ) (family : Family B)
    (hFam : ∀ C, family C → IsCl κ m C) :
    parkingChainsQ cs κ family (Fintype.card B + 1) = ⊥ := by
  rw [eq_bot_iff]
  intro c hc
  rw [Submodule.mem_bot]
  funext S
  by_contra hS
  obtain ⟨⟨C, u, hC, hSU⟩, hCard⟩ := hc S (by simpa using hS)
  have hle := Finset.card_le_card hSU
  rw [facet_card cs κ m family hFam hC u, hCard] at hle
  omega

private theorem mem_parking_cycles (κ : Bicolouring cs) (m : ℕ) (order : Label B → ℕ)
    (family : Family B) (hFam : ∀ C, family C → IsCl κ m C) (c : Coefficients B) :
    c ∈ Cycles (parkingBoundary cs κ m order) (parkingChainsQ cs κ family (Fintype.card B)) ↔
      IsTopCyc cs κ m order family c := by
  change ((∀ S, c S ≠ 0 → InAll κ family S ∧ S.card = Fintype.card B) ∧
    bdCh cs κ m order c = 0) ↔ _
  constructor
  · rintro ⟨hc, hz⟩
    refine ⟨fun S hS => ?_, hz⟩
    obtain ⟨⟨C, u, hC, hSU⟩, hCard⟩ := hc S hS
    rw [← facet_card cs κ m family hFam hC u] at hCard
    exact ⟨C, u, hC, Finset.eq_of_subset_of_card_le hSU hCard.ge⟩
  · rintro ⟨hc, hz⟩
    refine ⟨fun S hS => ?_, hz⟩
    obtain ⟨C, u, hC, rfl⟩ := hc S hS
    exact ⟨⟨C, u, hC, Finset.Subset.refl _⟩, facet_card cs κ m family hFam hC u⟩

private theorem blockCharacter_of_cycles (κ : Bicolouring cs) (m : ℕ)
    (order : Label B → ℕ) (family : Family B)
    (hFam : ∀ C, family C → IsCl κ m C)
    (hAll : ∀ S, InAll κ family S → S ∈ cpfL cs κ m)
    (hChar : ∀ w : W, CAP33.CHARB cs κ m order family w) :
    BlockCharacter cs κ m order family := by
  classical
  let n := Fintype.card B
  let d := parkingBoundary cs κ m order
  let A := parkingChainsQ cs κ family n
  let incoming := parkingChainsQ cs κ family (n + 1)
  let Z := Cycles d A
  let q := topIso d A incoming (no_rational_incoming cs κ m family hFam)
  have memZ (c : Coefficients B) : c ∈ Z ↔ IsTopCyc cs κ m order family c :=
    mem_parking_cycles cs κ m order family hFam c
  let coord : Z →ₗ[ℚ] (↥(cpfL cs κ m) → ℚ) :=
    { toFun := fun c S => (c : Coefficients B) S
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hcoord : Function.Injective coord := by
    intro x y hxy
    apply Subtype.ext
    funext S
    by_cases hS : S ∈ cpfL cs κ m
    · exact congrFun hxy ⟨S, hS⟩
    · have hzero (c : Z) : (c : Coefficients B) S = 0 := by
        by_contra hn
        exact hS (hAll S (c.2.1 S hn).1)
      exact (hzero x).trans (hzero y).symm
  let : Module.Finite ℚ Z := Module.Finite.of_injective coord hcoord
  intro w
  have hAct (c : Z) : actCh cs w (c : Coefficients B) ∈ Z := by
    obtain ⟨hc, hz⟩ := (memZ _).mp c.2
    apply (memZ _).mpr
    constructor
    · intro S hS
      rw [HXP1HOMAux.act_apply] at hS
      obtain ⟨C, u, hC, he⟩ := hc _ hS
      refine ⟨C, w * u, hC, ?_⟩
      rw [← HXP1HOMAux.move_pf, ← he]
      simpa only [inv_inv, HXP1HOMAux.move] using (HXP1HOMAux.move_inv (cs := cs) w⁻¹ S).symm
    · rw [HXP1HOMAux.bd_act, hz]
      rfl
  let L : Module.End ℚ Z :=
    { toFun := fun c => ⟨actCh cs w (c : Coefficients B), hAct c⟩
      map_add' := by intros; apply Subtype.ext; rfl
      map_smul' := by intros; apply Subtype.ext; rfl }
  let b := Module.finBasis ℚ Z
  let β := fun i => (b i : Coefficients B)
  let T := LinearMap.toMatrix b b L
  have hβ : LinearIndependent ℚ β :=
    b.linearIndependent.map' Z.subtype (by simp)
  have hspan (c : Coefficients B) (hc : IsTopCyc cs κ m order family c) :
      c ∈ Submodule.span ℚ (Set.range β) := by
    let z : Z := ⟨c, (memZ c).mpr hc⟩
    have hrepr := congrArg Z.subtype (b.sum_repr z)
    simp only [map_sum, map_smul, Submodule.subtype_apply] at hrepr
    change (∑ i, (b.repr z i) • β i) = c at hrepr
    rw [← hrepr]
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
  have hT (j : Fin (Module.finrank ℚ Z)) :
      actCh cs w (β j) = ∑ i, T i j • β i := by
    have hrepr := congrArg Z.subtype (b.sum_repr (L (b j)))
    simp only [map_sum, map_smul, Submodule.subtype_apply] at hrepr
    change (∑ i, (b.repr (L (b j)) i) • β i) = actCh cs w (β j) at hrepr
    simpa [T, LinearMap.toMatrix_apply] using hrepr.symm
  refine ⟨q.symm.conj L, ?_, ?_⟩
  · intro z
    refine ⟨L z, rfl, ?_⟩
    apply q.injective
    change q (q.symm.conj L (classOf d A incoming z)) = q (classOf d A incoming (L z))
    rw [LinearEquiv.conj_apply_apply, q.apply_symm_apply]
    simp only [LinearEquiv.symm_symm, q, topIso_classOf]
  · rw [LinearMap.trace_conj', LinearMap.trace_eq_matrix_trace ℚ b]
    exact hChar w _ β (fun i => (memZ _).mp (b i).2) hβ hspan T hT

private theorem noIncidenceBasis_of_cone (κ : Bicolouring cs) (m : ℕ)
    (order : Label B → ℕ) (family : Family B)
    (hFam : ∀ C, family C → IsCl κ m C)
    (hCone : P7C36R.CONE cs κ m order family) :
    NoIncidenceBasis cs κ m order family := by
  classical
  rintro ⟨C, hC, hD⟩ ⟨b, hb⟩
  let q := topIso (parkingBoundary cs κ m order) (parkingChainsQ cs κ family (Fintype.card B))
    (parkingChainsQ cs κ family (Fintype.card B + 1)) (no_rational_incoming cs κ m family hFam)
  let index : P7T32W.Blocks cs κ m order family := ⟨⟨C, hC⟩, QuotientGroup.mk 1⟩
  let z := q (b index)
  have hclass : classOf _ _ _ z = b index := q.symm_apply_apply _
  have hz : (z : Coefficients B) = 0 :=
    hCone C 1 z hC hD ((mem_parking_cycles cs κ m order family hFam z).mp z.2)
      (hb ⟨C, hC⟩ 1 z hclass)
  have hz' : z = 0 := Subtype.ext hz
  exact b.ne_zero index (q.injective (hz'.trans q.map_zero.symm))

end Parking

section ParkingInstances

open F1 F16 FUSS P1OF P1HOM P1REL
open PaperVII.RelativeAttachment
open private HXP1HOMAux.positive_admissible from Library.Steps.P1hom

attribute [local instance] FUSS.FussVtx.linearOrder

abbrev FamilyClauses {B W : Type} [Fintype B] [Group W] [Finite W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (κ : Bicolouring cs)
    (m : ℕ) (order : Label B → ℕ) (family : Family B) : Prop :=
  RelativeAttachment cs κ m order family ∧
    BlockCharacter cs κ m order family ∧ NoIncidenceBasis cs κ m order family ∧
    ClusterFiltration cs κ m order family

/-- Both parking complexes, using the exchanged-word chart for the positive one.
The two label orders may break ties arbitrarily. -/
def ParkingFrameStatements : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)
    [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    ∀ order order' : Label B → ℕ, IsLabOrd cs χ m order →
      IsLabOrd cs (P1T51B.swapC χ) m order' →
      FamilyClauses cs χ m order (IsCl χ m) ∧
      FamilyClauses cs (P1T51B.swapC χ) m order' (P1HOM.Fam χ m) ∧
      WallModel cs χ m order ∧ PositiveChart cs χ m order' ∧
      (∀ C, IsCl χ m C → ∀ z : W,
        P7DICT.BlockDict χ (Dset χ m order C) C z ∧
        InducedIdentification cs (P7T32W.Gsub cs χ m order C)
          (WallStabilizer cs (P7DICT.xSpan χ (Dset χ m order C))))

set_option maxHeartbeats 1500000 in
theorem parkingFrames : ParkingFrameStatements := by
  classical
  intro B W _ _ M _ _ cs hirr χ m hm order order' horder horder'
  obtain ⟨wall, full, positive, hfull, _, hblocks, hpos⟩ :=
    PaperVII.RelativeAttachment.relative_attachment B W M cs hirr χ m hm order order' horder horder'
  have hFam : ∀ C, P1HOM.Fam χ m C → IsCl (P1T51B.swapC χ) m C :=
    (HXP1HOMAux.positive_admissible hirr hm horder').1
  have hAll := (P7T32W.unitProof_P7T32W B W M cs hirr χ m hm order horder order' horder').2.2.2.2.2.1
  have hChar := CAP33.unitProof_CAP33 B W M cs hirr χ m hm order horder order' horder'
  obtain ⟨coneFull, conePos⟩ :=
    P7C36R.unitProof_P7C36R B W M cs hirr χ m hm order horder order' horder'
  refine ⟨⟨relativeAttachment_of_stage cs _ _ _ _ full.2.1,
      blockCharacter_of_cycles cs _ _ _ _ (fun _ h => h) (fun S => (hfull S).mp)
        (fun w => (hChar w).1),
      noIncidenceBasis_of_cone cs _ _ _ _ (fun _ h => h) coneFull, full.2.2.2⟩,
    ⟨relativeAttachment_of_stage cs _ _ _ _ positive.2.1,
      blockCharacter_of_cycles cs _ _ _ _ hFam hAll (fun w => (hChar w).2),
      noIncidenceBasis_of_cone cs _ _ _ _ hFam conePos, positive.2.2.2⟩, wall, hpos, ?_⟩
  intro C hC z
  exact ⟨(hblocks C hC z).1, (hblocks C hC z).2.2⟩

end ParkingInstances

section FlatMeasure

open F1 F16 F18 FUSS P7P410M CharacterValuedFlatMeasure
open private CharacterValuedFlatMeasure.vertexAction_spec
  CharacterValuedFlatMeasure.flatOrigin CharacterValuedFlatMeasure.empty_mem_Xm
  HXP7P410MAux.dw_face HXP7P410MAux.mem_XY HXP7P410MAux.xy_complex
  HXP7P410MAux.rational_vanish HXP7P410MAux.aX_eq_sum HXP7P410MAux.span_flat_rank
  HXP7P410MAux.aX_bot HXP7P410MAux.action_count from Library.Steps.Vii410

attribute [local instance] FUSS.FussVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

set_option maxHeartbeats 4000000 in
open Classical in
/-- Character-valued flat measure in the full complex, with the origin
in reduced degree -1. IndY specifies the maps on homology classes. -/
def FlatMeasureStatement : Prop :=
  ∀ (Q : CoxFactor) (χ : Bicolouring Q.cs) (m : ℕ), 1 ≤ m →
    XY Q χ m (⊥ : Submodule ℝ (Q.B →₀ ℝ)) = {∅} ∧
    ∀ w : Q.G,
      (∀ d : SpanPreservingAut Q χ m,
        let g : Equiv.Perm (Vt Q χ m) := (vertexAction Q χ m w).trans d.perm
        ∃ F : (Y : P7P410.StableFlat Q w) → HomologyAction Q χ m Y.val,
          (∀ (Y : P7P410.StableFlat Q w), P7P410M.IndY Q χ m Y.val g (F Y)) ∧
          let Λ : P7P410.StableFlat Q w → ℚ := fun Y => topTrace Q χ m Y.val (F Y)
          (∀ Y : P7P410.StableFlat Q w, (-1 : ℚ) ^ Module.finrank ℝ Y.val * Λ Y =
            ∑ X ∈ Finset.univ.filter (fun X : P7P410.StableFlat Q w => X ≤ Y),
              (-1 : ℚ) ^ Module.finrank ℝ X.val * aX Q χ m X.val g) ∧
          (∀ Y : P7P410.StableFlat Q w, aX Q χ m Y.val g =
            ∑ X ∈ Finset.univ.filter (fun X : P7P410.StableFlat Q w => X ≤ Y),
              (-1 : ℚ) ^ (Module.finrank ℝ Y.val + Module.finrank ℝ X.val) *
                IncidenceAlgebra.mu ℚ X Y * Λ X) ∧
          (∀ Y : P7P410.StableFlat Q w, Y.val = ⊥ → aX Q χ m Y.val g = 1 ∧ Λ Y = 1)) ∧
      (∀ X : Submodule ℝ (Q.B →₀ ℝ), P2T1.IsFlat Q.cs X →
        aX Q χ m X (vertexAction Q χ m w) =
          if X ≤ PRINTBR.fixSp Q.cs w then (phi Q χ m X : ℚ) else 0)

set_option maxHeartbeats 1500000 in
theorem flatMeasure : FlatMeasureStatement := by
  classical
  intro Q χ m hm
  refine ⟨CharacterValuedFlatMeasure.flatOrigin Q χ m hm, fun w => ⟨?_, ?_⟩⟩
  · intro d
    let e := vertexAction Q χ m w
    let g := e.trans d.perm
    have he := CharacterValuedFlatMeasure.vertexAction_spec Q χ m w
    have hface s hs := HXP7P410MAux.dw_face Q χ m w d.perm e he
      d.simplicial d.span_preserving (s := s) hs
    have hgY (Y : P7P410.StableFlat Q w) :
        ∀ s ∈ XY Q χ m Y.val, s.map g.toEmbedding ∈ XY Q χ m Y.val := by
      intro s hs
      obtain ⟨hs, hle⟩ := (HXP7P410MAux.mem_XY Q χ m).1 hs
      obtain ⟨hmap, hsp⟩ := hface s hs
      refine (HXP7P410MAux.mem_XY Q χ m).2 ⟨hmap, ?_⟩
      rw [hsp]
      exact (Submodule.map_mono hle).trans (le_of_eq Y.property.2)
    have hmaps (Y : P7P410.StableFlat Q w) := (LCTRO.unitProof_TRO (Vt Q χ m)
      (XY Q χ m Y.val) g (HXP7P410MAux.xy_complex Q χ m Y.val) (hgY Y)).1
    choose F hF using hmaps
    let Λ (Y : P7P410.StableFlat Q w) := topTrace Q χ m Y.val (F Y)
    have htrace (Y : P7P410.StableFlat Q w) :
        (-1 : ℚ) ^ Module.finrank ℝ Y.val * Λ Y =
          ∑ X ∈ (Finset.univ : Finset (P7P410.StableFlat Q w)).filter (fun X => X ≤ Y),
            (-1 : ℚ) ^ Module.finrank ℝ X.val * aX Q χ m X.val g := by
      refine (HXP7P410MCore.top_trace (XY Q χ m Y.val) (HXP7P410MAux.xy_complex Q χ m Y.val) _
        (HXP7P410MAux.rational_vanish Q χ m hm Y.val Y.property.1) g
        (hgY Y) (F Y) (hF Y)).trans ?_
      simp only [HXP7P410MAux.aX_eq_sum]
      refine HXP7P410MCore.group_by_span (Xm Q χ m) (XY Q χ m Y.val) (spanF Q χ m)
        (fun X : P7P410.StableFlat Q w => X.val) Subtype.val_injective (fun _ _ => Iff.rfl) Y
        (fun s => HXP7P410MAux.mem_XY Q χ m) g ?_
        (fun s hs => (HXP7P410MAux.span_flat_rank Q χ m hm hs).2)
      intro s hs hfix
      have hmap : s.map g.toEmbedding = s := by
        refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by rw [Finset.card_map])
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
        exact (hfix y).2 hy
      refine ⟨⟨spanF Q χ m s, (HXP7P410MAux.span_flat_rank Q χ m hm hs).1, ?_⟩, rfl⟩
      rw [← (hface s hs).2, hmap]
    have hinv := (P7V.unitProof_P7MOEB (P7P410.StableFlat Q w)
      (fun X => Module.finrank ℝ X.val) Λ (fun X => aX Q χ m X.val g)).mp htrace
    refine ⟨F, hF, htrace, hinv, fun Y hY => ?_⟩
    have hcount : aX Q χ m Y.val g = 1 := by
      rw [hY]
      exact HXP7P410MAux.aX_bot Q χ m hm g (CharacterValuedFlatMeasure.empty_mem_Xm Q χ m)
    refine ⟨hcount, ?_⟩
    have hinterval : (Finset.univ : Finset (P7P410.StableFlat Q w)).filter
        (fun X => X ≤ Y) = {Y} := by
      ext X
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h⟩
        have hX : X.val ≤ Y.val := h
        rw [hY, le_bot_iff] at hX
        exact Subtype.ext (hX.trans hY.symm)
      · rintro rfl
        exact ⟨Finset.mem_univ _, le_rfl⟩
    have h := htrace Y
    rw [hinterval, Finset.sum_singleton, hcount] at h
    exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℚ) ≠ 0)) h
  · intro X _
    exact HXP7P410MAux.action_count Q χ m w (vertexAction Q χ m w)
      (CharacterValuedFlatMeasure.vertexAction_spec Q χ m w) X

end FlatMeasure

section Links

open F1 F16 FUSS P1OF P1HOM P1REL
open PaperVII.RelativeAttachment

attribute [local instance] FUSS.FussVtx.linearOrder

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

def parkingLink (K : Finset (ParkingFace B)) (σ : ParkingFace B) :
    Finset (ParkingFace B) := by
  classical
  exact K.filter (fun τ => Disjoint τ σ ∧ τ ∪ σ ∈ K)

def parkingCostar (K : Finset (ParkingFace B)) (σ : ParkingFace B) :
    Finset (ParkingFace B) := by
  classical
  exact K.filter (fun τ => ¬ σ ⊆ τ)

def localChains (K : Finset (ParkingFace B)) (k : ℕ) :
    Submodule ℤ (Coefficients B) :=
  integralCoefficients B ⊓ supported ℤ (fun S => S ∈ K ∧ S.card = k)

/-- The oriented augmented differential on a parking subcomplex. -/
def localBoundary (order : Label B → ℕ) (K : Finset (ParkingFace B)) :
    Coefficients B →ₗ[ℤ] Coefficients B := by
  classical
  let d : Coefficients B →ₗ[ℚ] Coefficients B :=
    ∑ S ∈ K, ∑ v ∈ S,
      (LinearMap.proj S : Coefficients B →ₗ[ℚ] ℚ).smulRight
        (Pi.single (S.erase v) (sgnV order S v))
  exact d.restrictScalars ℤ

abbrev LocalCycles (order : Label B → ℕ) (K : Finset (ParkingFace B)) (k : ℕ) :=
  Cycles (localBoundary order K) (localChains K k)

/-- The grading is by face size, so H at k denotes reduced degree k - 1. -/
abbrev LocalH (order : Label B → ℕ) (K : Finset (ParkingFace B)) (k : ℕ) :=
  Homology (localBoundary order K) (localChains K k) (localChains K (k + 1))

abbrev LocalAction (order : Label B → ℕ) (K : Finset (ParkingFace B)) (k : ℕ)
    (w : W) (L : Module.End ℤ (LocalH order K k)) : Prop :=
  InducedAction (localBoundary order K) (localChains K k) (localChains K (k + 1))
    (actCh cs w) L

/-- The equivariant lattice isomorphism for each nonempty face. -/
def LinkCostar (order : Label B → ℕ) (K : Finset (ParkingFace B)) : Prop :=
  ∀ σ ∈ K, σ.Nonempty →
    let n := Fintype.card B
    let H := LocalH order K n
    let Hlk := LocalH order (parkingLink K σ) (n - σ.card)
    let Hcost := LocalH order (parkingCostar K σ) n
    Module.Free ℤ H ∧ Module.Finite ℤ H ∧
    Module.Free ℤ Hlk ∧ Module.Finite ℤ Hlk ∧
    Module.Free ℤ Hcost ∧ Module.Finite ℤ Hcost ∧
    ∃ e : H ≃ₗ[ℤ] Hlk × Hcost,
      ∀ w : W, σ.image (P1BLK.actVtx cs w) = σ →
        ∃ (f : Module.End ℤ H) (g : Module.End ℤ Hlk) (h : Module.End ℤ Hcost),
          LocalAction cs order K n w f ∧
          LocalAction cs order (parkingLink K σ) (n - σ.card) w g ∧
          LocalAction cs order (parkingCostar K σ) n w h ∧
          ∀ x, e (f x) = (g (e x).1, h (e x).2)

def LinkCostarStatement : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)
    [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    ∀ order order' : Label B → ℕ, IsLabOrd cs χ m order →
      IsLabOrd cs (P1T51B.swapC χ) m order' →
      LinkCostar cs order (cpfL cs χ m) ∧ LinkCostar cs order (P1T51B.cpfPos cs χ m)

/-- The equivariant splitting expressed before passage from cycles to classes. -/
def LinkCostarCycles (order : Label B → ℕ) (K : Finset (ParkingFace B)) : Prop :=
  ∀ σ ∈ K, σ.Nonempty →
    let n := Fintype.card B
    let Z := LocalCycles order K n
    let Zlk := LocalCycles order (parkingLink K σ) (n - σ.card)
    let Zcost := LocalCycles order (parkingCostar K σ) n
    ∃ e : Z ≃ₗ[ℤ] Zlk × Zcost,
      ∀ w : W, σ.image (P1BLK.actVtx cs w) = σ →
        ∃ (f : Module.End ℤ Z) (g : Module.End ℤ Zlk) (h : Module.End ℤ Zcost),
          (∀ x, (f x : Coefficients B) = actCh cs w x) ∧
          (∀ x, (g x : Coefficients B) = actCh cs w x) ∧
          (∀ x, (h x : Coefficients B) = actCh cs w x) ∧
          ∀ x, e (f x) = (g (e x).1, h (e x).2)

omit [Fintype B] in
private theorem local_no_incoming (K : Finset (ParkingFace B)) (k : ℕ)
    (h : ∀ S ∈ K, S.card ≤ k) : localChains K (k + 1) = ⊥ := by
  rw [eq_bot_iff]
  intro c hc
  rw [Submodule.mem_bot]
  funext S
  by_contra hS
  obtain ⟨hK, hj⟩ := hc.2 S (by simpa using hS)
  have hle := h S hK
  omega

omit [Fintype B] in
private theorem local_top_is_lattice (order : Label B → ℕ) (K : Finset (ParkingFace B)) (k : ℕ)
    (h : localChains K (k + 1) = ⊥) :
    Module.Free ℤ (LocalH order K k) ∧ Module.Finite ℤ (LocalH order K k) := by
  classical
  let Z := LocalCycles order K k
  let coord (c : Z) (S : ↥K) : ℤ := (c.2.1.1 S.1).choose
  have hcoord (c : Z) (S : ↥K) : (coord c S : ℚ) = (c : Coefficients B) S.1 :=
    (c.2.1.1 S.1).choose_spec.symm
  let f : Z →ₗ[ℤ] (↥K → ℤ) :=
    { toFun := coord
      map_add' := by
        intro x y
        funext S
        apply (Int.cast_injective (α := ℚ))
        change ((coord (x + y) S : ℤ) : ℚ) = ((coord x S + coord y S : ℤ) : ℚ)
        rw [Int.cast_add, hcoord, hcoord, hcoord]
        rfl
      map_smul' := by
        intro r x
        funext S
        apply (Int.cast_injective (α := ℚ))
        change ((coord (r • x) S : ℤ) : ℚ) = ((r * coord x S : ℤ) : ℚ)
        rw [Int.cast_mul, hcoord, hcoord]
        simp [zsmul_eq_mul] }
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    funext S
    by_cases hS : S ∈ K
    · have he : coord x ⟨S, hS⟩ = coord y ⟨S, hS⟩ := congrFun hxy ⟨S, hS⟩
      simpa only [hcoord] using congrArg (fun a : ℤ => (a : ℚ)) he
    · have hz (z : Z) : (z : Coefficients B) S = 0 := by
        by_contra hn
        exact hS (z.2.1.2 S hn).1
      exact (hz x).trans (hz y).symm
  let : Module.Finite ℤ Z := Module.Finite.of_injective f hf
  let e := topIso (localBoundary order K) (localChains K k) (localChains K (k + 1)) h
  exact ⟨Module.Free.of_equiv e.symm, Module.Finite.of_injective e.toLinearMap e.injective⟩

private theorem induced_of_top {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (d : A →ₗ[R] A) (C I : Submodule R A) (hI : I = ⊥)
    (act : A → A) (F : Module.End R (Cycles d C)) (hF : ∀ z, (F z : A) = act z.1) :
    InducedAction d C I act ((topIso d C I hI).symm.conj F) := by
  intro z
  refine ⟨F z, hF z, ?_⟩
  apply (topIso d C I hI).injective
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.apply_symm_apply, LinearEquiv.symm_symm,
    topIso_classOf, topIso_classOf]

omit [Finite W] in
/-- Passage from an equivariant splitting of cycles to one of lattices of
homology classes. Every comparison is the inverse of the class map. -/
theorem linkCostar_of_cycles (order : Label B → ℕ) (K : Finset (ParkingFace B))
    (hK : ∀ S ∈ K, S.card ≤ Fintype.card B) (h : LinkCostarCycles cs order K) :
    LinkCostar cs order K := by
  classical
  intro σ hσ hn
  let n := Fintype.card B
  let k := n - σ.card
  let KL := parkingLink K σ
  let KC := parkingCostar K σ
  have hL (S : ParkingFace B) (hS : S ∈ KL) : S.card ≤ k := by
    have ht := (Finset.mem_filter.mp hS).2
    have htotal := hK _ ht.2
    rw [Finset.card_union_of_disjoint ht.1] at htotal
    omega
  have hC (S : ParkingFace B) (hS : S ∈ KC) : S.card ≤ n :=
    hK S (Finset.mem_filter.mp hS).1
  have h0 := local_no_incoming K n hK
  have h1 := local_no_incoming KL k hL
  have h2 := local_no_incoming KC n hC
  let q := topIso (localBoundary order K) (localChains K n) (localChains K (n + 1)) h0
  let qL := topIso (localBoundary order KL) (localChains KL k) (localChains KL (k + 1)) h1
  let qC := topIso (localBoundary order KC) (localChains KC n) (localChains KC (n + 1)) h2
  obtain ⟨hf0, hfin0⟩ := local_top_is_lattice order K n h0
  obtain ⟨hf1, hfin1⟩ := local_top_is_lattice order KL k h1
  obtain ⟨hf2, hfin2⟩ := local_top_is_lattice order KC n h2
  obtain ⟨e, he⟩ := h σ hσ hn
  refine ⟨hf0, hfin0, hf1, hfin1, hf2, hfin2, q.trans (e.trans (qL.symm.prodCongr qC.symm)), ?_⟩
  intro w hw
  obtain ⟨f, g, l, hf, hg, hl, hcomm⟩ := he w hw
  exact ⟨q.symm.conj f, qL.symm.conj g, qC.symm.conj l,
    induced_of_top _ _ _ h0 _ f hf, induced_of_top _ _ _ h1 _ g hg,
    induced_of_top _ _ _ h2 _ l hl, fun x => by
      simp only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
        LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply, hcomm]⟩

/-- The remaining parking-complex input, before passing to the homology quotient. -/
def LinkCostarCycleStatement : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)
    [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    ∀ order order' : Label B → ℕ, IsLabOrd cs χ m order →
      IsLabOrd cs (P1T51B.swapC χ) m order' →
      LinkCostarCycles cs order (cpfL cs χ m) ∧
      LinkCostarCycles cs order (P1T51B.cpfPos cs χ m)

theorem parkingLinks_of_cycles (h : LinkCostarCycleStatement) : LinkCostarStatement := by
  classical
  intro B W _ _ M _ _ cs hirr χ m hm order order' horder horder'
  obtain ⟨hF, hP⟩ := h B W M cs hirr χ m hm order order' horder horder'
  have hfull := (PaperVII.RelativeAttachment.relative_attachment B W M cs hirr χ m hm
    order order' horder horder').2.2.2.1
  have hBound (S : ParkingFace B) (hS : S ∈ cpfL cs χ m) : S.card ≤ Fintype.card B := by
    obtain ⟨C, u, hC, hsub⟩ := (hfull S).mpr hS
    exact (Finset.card_le_card hsub).trans_eq (facet_card cs χ m (IsCl χ m) (fun _ hC => hC) hC u)
  refine ⟨linkCostar_of_cycles cs order _ hBound hF, linkCostar_of_cycles cs order _ ?_ hP⟩
  intro S hS
  obtain ⟨f, z, hf, _, rfl⟩ := (HXP1T51BAux.mem_cpfPos_iff χ).mp hS
  apply hBound
  unfold cpfL
  exact P1FCP.mem_image_any.mpr ⟨(f, z), Finset.mem_product.mpr ⟨hf, P1FCP.mem_univ_any _⟩, rfl⟩

end Links

universe u v

/-- The top-cycle identification and the five homology clauses. -/
def Statement : Prop :=
  TopCycleStatement.{u, v} ∧ ParkingFrameStatements ∧ LinkCostarStatement ∧ FlatMeasureStatement

/-- The four parking clauses for relative attachments, traces, incidence bases,
and flat measures, together with the general top-degree comparison. -/
theorem checkedClauses : TopCycleStatement.{u, v} ∧ ParkingFrameStatements ∧ FlatMeasureStatement :=
  ⟨topCycles, parkingFrames, flatMeasure⟩

theorem statement_iff_linkCostar : Statement.{u, v} ↔ LinkCostarStatement :=
  ⟨fun h => h.2.2.1, fun h => ⟨topCycles, parkingFrames, h, flatMeasure⟩⟩

theorem statement_of_linkCostarCycles (h : LinkCostarCycleStatement) : Statement.{u, v} :=
  statement_iff_linkCostar.mpr (parkingLinks_of_cycles h)

end

end ParkingHomology
