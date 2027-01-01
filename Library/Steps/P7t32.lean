/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1rel
public import Library.Steps.P1filt
public import Library.Steps.P1filtx
public import Library.Steps.P1intb
public import Library.Steps.P1hom
public import Library.Steps.P1blk

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7T32

open F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

/-- A set of faces closed under taking subsets. -/
def IsDown {B : Type} (L : Finset (Finset (FussVtx B))) : Prop :=
  ∀ s ∈ L, ∀ t : Finset (FussVtx B), t ⊆ s → t ∈ L

open Classical in
/-- The join `Δ(T) * L` of the full simplex on the vertex set `T` with `L`: the sets `s ∪ a`, `s ⊆ T`, `a ∈ L`. -/
noncomputable def joinFull {B : Type} (T : Finset (FussVtx B)) (L : Finset (Finset (FussVtx B))) : Finset (Finset (FussVtx B)) :=
  (T.powerset ×ˢ L).image fun p => p.1 ∪ p.2

open Classical in
/-- The join `∂Δ(T) * L` of the boundary of the simplex on `T` with `L`: the sets `s ∪ a`, `s ⊂ T` proper, `a ∈ L` (void when `T = ∅`). -/
noncomputable def joinRim {B : Type} (T : Finset (FussVtx B)) (L : Finset (Finset (FussVtx B))) : Finset (Finset (FussVtx B)) :=
  (T.ssubsets ×ˢ L).image fun p => p.1 ∪ p.2

open Classical in
/-- The closure of the block `B(C, uG)`: all subsets of its faces. -/
noncomputable def blockCl {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (κ : Bicolouring cs) (D C : Finset ((B →₀ ℝ) × ℕ)) (u : W) : Finset (Finset (FussVtx B)) :=
  (P1BLK.parkBlock cs κ D C u).biUnion fun S => S.powerset

/-- Clauses (a), (b1), (b2) of Theorem 3.2 for one frame `(κ, ρ, Fam)`. -/
def ATT {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (κ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop) : Prop :=
  ∀ (C D : Finset ((B →₀ ℝ) × ℕ)) (u : W), Fam C → D = Dset κ m ρ C →
    -- (a), (b1)
    (∃ L : Finset (Finset (FussVtx B)),
      IsDown L ∧ (∀ a ∈ L, Disjoint a (pf κ D u)) ∧ blockCl cs κ D C u = joinFull (pf κ D u) L ∧
      (∀ T : Finset (FussVtx B), (T ∈ blockCl cs κ D C u ∧ P1REL.InPrev κ ρ Fam C T) ↔ T ∈ joinRim (pf κ D u) L) ∧
      ∃ ψ : Finset (FussVtx B) → Set W,
        (∀ a ∈ L, ψ a ∈ P1BLK.coxFaces cs κ D C) ∧ (∀ X ∈ P1BLK.coxFaces cs κ D C, ∃ a ∈ L, ψ a = X) ∧
        (∀ a ∈ L, ∀ a' ∈ L, (a ⊆ a' ↔ ψ a' ⊆ ψ a)) ∧
        ∀ v ∈ P1C53B.WF cs κ D, ∀ a ∈ L,
          a.image (P1BLK.actVtx cs (u * v * u⁻¹)) ∈ L ∧
            ψ (a.image (P1BLK.actVtx cs (u * v * u⁻¹))) = (fun g => v * g) '' ψ a) ∧
    -- (b2)
    (∀ u' : W, u⁻¹ * u' ∉ P1C53B.WF cs κ D →
      ∀ T : Finset (FussVtx B), T ∈ blockCl cs κ D C u → T ∈ blockCl cs κ D C u' → P1REL.InPrev κ ρ Fam C T)

/-- All of Theorem 3.2 for one frame: -/
def FRAME {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (κ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop) : Prop :=
  ATT cs κ m ρ Fam ∧
  (P1REL.REL713 cs κ m ρ Fam ∧ P1HOM.REL712 cs κ m ρ Fam) ∧
  (P1REL.RED714 cs κ m ρ Fam ∧ P1INTB.INTBAS cs κ m ρ Fam ∧ P1FILT.FILT cs κ m ρ Fam ∧ P1FILTX.XFILT cs κ m ρ Fam)

/-- **Theorem 3.2 of the earlier paper on parabolic geometry and homology** (relative attachment), both complexes (the positive one in the exchanged frame), irreducible `W`. -/
def UNIT_P7T32 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
    ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ' →
      FRAME cs χ m ρ (IsCl χ m) ∧ FRAME cs (P1T51B.swapC χ) m ρ' (P1HOM.Fam χ m)

end P7T32

namespace HXP7T32Aux

open F1 F16 FUSS P1OF P7T32 P1BLK P1REL
open private memBlock pfLe pfShift meetingBlock wfMul from Library.Steps.P1blk
open private positive_admissible from Library.Steps.P1hom

attribute [local instance] FUSS.FussVtx.linearOrder

private theorem attachment {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
    {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    {κ : Bicolouring cs} {m : ℕ} {ρ : (B →₀ ℝ) × ℕ → ℕ}
    {Fam : Finset ((B →₀ ℝ) × ℕ) → Prop}
    (hirr : IsIrreducible M) (hm : 1 ≤ m) (hρ : IsLabOrd cs κ m ρ)
    (hfamily : ∀ C, Fam C → IsCl κ m C) (hfac : FAC711 cs κ m ρ Fam) :
    ATT cs κ m ρ Fam := by
  classical
  obtain ⟨_, _, _, _, _, leastFace, coxeterMap, _, _, _⟩ :=
    HXP1BLKAux.fullBlocks B W M cs hirr κ m hm ρ hρ
  intro C D u hC hD
  subst D
  let D := Dset κ m ρ C
  let P := pf κ D u
  let block := parkBlock cs κ D C
  let closure := blockCl cs κ D C
  let L := (closure u).filter fun a => Disjoint a P
  have hCluster := hfamily C hC
  have memClosure {x : W} {T : Finset (FussVtx B)} :
      T ∈ closure x ↔ ∃ S ∈ block x, T ⊆ S := by
    simp only [closure, block, blockCl, Finset.mem_biUnion, Finset.mem_powerset]
  have baseSubset {x : W} {S : Finset (FussVtx B)} (hS : S ∈ block x) :
      pf κ D x ⊆ S :=
    (leastFace C x hCluster).2 S hS
  have faceInSheet {x : W} {T : Finset (FussVtx B)} (hT : T ∈ closure x) :
      ∃ f v, f ⊆ C ∧ v ∈ P1C53B.WF cs κ D ∧ pf κ f (x * v) = T := by
    obtain ⟨S, hS, hTS⟩ := memClosure.mp hT
    obtain ⟨g, v, _, hg, hv, rfl⟩ := (memBlock κ).mp hS
    obtain ⟨f, hf, he⟩ := P1FCP.sub_pf κ g (x * v) T hTS
    exact ⟨f, v, hf.trans hg, hv, he⟩
  have blockIff {x : W} {T : Finset (FussVtx B)} :
      T ∈ block x ↔ T ∈ closure x ∧ pf κ D x ⊆ T := by
    constructor
    · intro hT
      exact ⟨memClosure.mpr ⟨T, hT, Finset.Subset.refl _⟩, baseSubset hT⟩
    · rintro ⟨hT, hbase⟩
      obtain ⟨f, v, hf, hv, rfl⟩ := faceInSheet hT
      exact (memBlock κ).mpr ⟨f, v, ((pfLe κ).mp hbase).1, hf, hv, rfl⟩
  have previousIff {T : Finset (FussVtx B)} (hT : T ∈ closure u) :
      InPrev κ ρ Fam C T ↔ ¬ P ⊆ T := by
    constructor
    · intro hPrev hbase
      exact ((hfac C hC T).mpr ⟨u, blockIff.mpr ⟨hT, hbase⟩⟩).2 hPrev
    · intro hMissing
      by_contra hNotPrev
      obtain ⟨f, v, hf, hv, rfl⟩ := faceInSheet hT
      have hCurrent : InSig κ ρ Fam C (pf κ f (u * v)) :=
        ⟨C, u * v, hC, Or.inl rfl, (P1FCP.pf_sub_iff κ f C (u * v)).mpr hf⟩
      obtain ⟨x, hx⟩ := (hfac C hC _).mp ⟨hCurrent, hNotPrev⟩
      obtain ⟨g, w, hDg, _, _, he⟩ := (memBlock κ).mp hx
      have hgf := ((pfLe κ).mp (le_of_eq he)).1
      exact hMissing ((pfLe κ).mpr ⟨hDg.trans hgf, by simpa using hv⟩)
  have memLink {a : Finset (FussVtx B)} :
      a ∈ L ↔ a ∈ closure u ∧ Disjoint a P := by
    simp only [L, P1FCP.mem_filter_any]
  have closureDown : IsDown (closure u) := by
    intro S hS T hTS
    obtain ⟨U, hU, hSU⟩ := memClosure.mp hS
    exact memClosure.mpr ⟨U, hU, hTS.trans hSU⟩
  have differenceInLink {T : Finset (FussVtx B)} (hT : T ∈ closure u) : T \ P ∈ L :=
    memLink.mpr ⟨closureDown T hT _ Finset.sdiff_subset, Finset.sdiff_disjoint⟩
  have unionInClosure {s a : Finset (FussVtx B)} (hs : s ⊆ P) (ha : a ∈ L) :
      s ∪ a ∈ closure u := by
    obtain ⟨S, hS, haS⟩ := memClosure.mp (memLink.mp ha).1
    exact memClosure.mpr ⟨S, hS, Finset.union_subset (hs.trans (baseSubset hS)) haS⟩
  have splitFace (T : Finset (FussVtx B)) : (T ∩ P) ∪ (T \ P) = T := by
    rw [Finset.union_comm, Finset.sdiff_union_inter]
  have blockOfLink {a : Finset (FussVtx B)} (ha : a ∈ L) : P ∪ a ∈ block u :=
    blockIff.mpr ⟨unionInClosure (Finset.Subset.refl _) ha, Finset.subset_union_left⟩
  refine ⟨⟨L, ?_, fun a ha => (memLink.mp ha).2, ?_, ?_, ?_⟩, ?_⟩
  · intro a ha t ht
    obtain ⟨haCl, haDisj⟩ := memLink.mp ha
    exact memLink.mpr ⟨closureDown a haCl t ht, Finset.disjoint_of_subset_left ht haDisj⟩
  · change closure u = joinFull P L
    ext T
    simp only [joinFull, P1FCP.mem_image_any, Finset.mem_product, Finset.mem_powerset]
    constructor
    · intro hT
      exact ⟨(T ∩ P, T \ P), ⟨Finset.inter_subset_right, differenceInLink hT⟩, splitFace T⟩
    · rintro ⟨⟨s, a⟩, ⟨hs, ha⟩, rfl⟩
      exact unionInClosure hs ha
  · intro T
    change (T ∈ closure u ∧ InPrev κ ρ Fam C T) ↔ T ∈ joinRim P L
    simp only [joinRim, P1FCP.mem_image_any, Finset.mem_product, Finset.mem_ssubsets]
    constructor
    · rintro ⟨hT, hPrev⟩
      have hs : T ∩ P ⊂ P := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, ?_⟩
        intro he
        apply (previousIff hT).mp hPrev
        rw [← he]
        exact Finset.inter_subset_left
      exact ⟨(T ∩ P, T \ P), ⟨hs, differenceInLink hT⟩, splitFace T⟩
    · rintro ⟨⟨s, a⟩, ⟨hs, ha⟩, rfl⟩
      obtain ⟨hsP, hne⟩ := Finset.ssubset_iff_subset_ne.mp hs
      have hT := unionInClosure hsP ha
      refine ⟨hT, (previousIff hT).mpr ?_⟩
      intro hP
      apply hne
      apply Finset.Subset.antisymm hsP
      intro x hx
      rcases Finset.mem_union.mp (hP hx) with hs' | ha'
      · exact hs'
      · exact (Finset.disjoint_left.mp (memLink.mp ha).2 ha' hx).elim
  · obtain ⟨φ, hMember, hOnto, hOrder, _, hCoset⟩ := coxeterMap C u hCluster
    refine ⟨fun a => φ (P ∪ a), ?_, ?_, ?_, ?_⟩
    · intro a ha
      exact hMember _ (blockOfLink ha)
    · intro X hX
      obtain ⟨S, hS, hφ⟩ := hOnto X hX
      refine ⟨S \ P, differenceInLink (blockIff.mp hS).1, ?_⟩
      change φ (P ∪ (S \ P)) = X
      rw [Finset.union_sdiff_of_subset (baseSubset hS), hφ]
    · intro a ha b hb
      change a ⊆ b ↔ φ (P ∪ b) ⊆ φ (P ∪ a)
      rw [← hOrder _ (blockOfLink ha) _ (blockOfLink hb)]
      constructor
      · exact Finset.union_subset_union_right
      · intro h x hx
        rcases Finset.mem_union.mp (h (Finset.mem_union.mpr (Or.inr hx))) with hP | hb'
        · exact (Finset.disjoint_left.mp (memLink.mp ha).2 hx hP).elim
        · exact hb'
    · intro v hv a ha
      let w := u * v * u⁻¹
      change a.image (actVtx cs w) ∈ L ∧
        φ (P ∪ a.image (actVtx cs w)) = (fun g => v * g) '' φ (P ∪ a)
      have hfix : P.image (actVtx cs w) = P := calc
        _ = pf κ D (w * u) := (P1FCP.pf_mul cs κ D w u).symm
        _ = pf κ D (u * v) := congrArg (pf κ D) (by dsimp [w]; group)
        _ = P := (pfShift κ (u := u) (z := u * v) (by simpa using hv)).symm
      obtain ⟨f, t, hDf, hf, ht, he⟩ := (memBlock κ).mp (blockOfLink ha)
      have hMove : P ∪ a.image (actVtx cs w) = pf κ f (u * (v * t)) := calc
        _ = (P ∪ a).image (actVtx cs w) := by rw [Finset.image_union, hfix]
        _ = pf κ f (w * (u * t)) := by
          rw [← he]
          exact (P1FCP.pf_mul cs κ f w (u * t)).symm
        _ = pf κ f (u * (v * t)) := congrArg (pf κ f) (by dsimp [w]; group)
      have hvt := wfMul κ hv ht
      have hMovedBlock : P ∪ a.image (actVtx cs w) ∈ block u := by
        rw [hMove]
        exact (memBlock κ).mpr ⟨f, v * t, hDf, hf, hvt, rfl⟩
      refine ⟨memLink.mpr ⟨memClosure.mpr ⟨_, hMovedBlock, Finset.subset_union_right⟩, ?_⟩, ?_⟩
      · rw [← hfix]
        exact (Finset.disjoint_image (P1FCP.tk_inj cs w)).mpr (memLink.mp ha).2
      · rw [hMove, ← he, hCoset f (v * t) hDf hf hvt, hCoset f t hDf hf ht, Set.image_image]
        simp only [mul_assoc]
  · intro u' hDistinct T hT hT'
    by_contra hNotPrev
    have hbase : P ⊆ T := by
      by_contra hMissing
      exact hNotPrev ((previousIff hT).mpr hMissing)
    have hIn : T ∈ block u := blockIff.mpr ⟨hT, hbase⟩
    obtain ⟨f, v, hDf, _, _, he⟩ := (memBlock κ).mp hIn
    obtain ⟨g, t, _, ht, he'⟩ := faceInSheet hT'
    have hfg := ((pfLe κ).mp (le_of_eq (he.trans he'.symm))).1
    have hbase' : pf κ D u' ⊆ T := by
      rw [← he']
      exact (pfLe κ).mpr ⟨hDf.trans hfg, by simpa using ht⟩
    exact hDistinct (meetingBlock κ hIn (blockIff.mpr ⟨hT', hbase'⟩))

private theorem bothFrames : P7T32.UNIT_P7T32 := by
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ ρ' hρ'
  obtain ⟨⟨hFac, hRel, hRed⟩, ⟨hFac', hRel', hRed'⟩⟩ :=
    P1REL.unitProof_P1REL B W M cs hirr χ m hm ρ hρ ρ' hρ'
  obtain ⟨hHom, hHom'⟩ :=
    P1HOM.unitProof_P1HOM.2 B W M cs hirr χ m hm ρ hρ ρ' hρ'
  obtain ⟨hInt, hInt'⟩ := P1INTB.unitProof_P1INTB B W M cs hirr χ m hm ρ hρ ρ' hρ'
  obtain ⟨hFilt, hFilt'⟩ := P1FILT.unitProof_P1FILT B W M cs hirr χ m hm ρ hρ ρ' hρ'
  obtain ⟨hExhaust, hExhaust'⟩ := P1FILTX.unitProof_P1FILTX B W M cs hirr χ m hm ρ hρ ρ' hρ'
  have hFull := attachment hirr hm hρ (fun _ h => h) hFac
  have hPositive := attachment hirr hm hρ' (positive_admissible (κ := χ) hirr hm hρ').1 hFac'
  exact ⟨⟨hFull, ⟨hRel, hHom⟩, hRed, hInt, hFilt, hExhaust⟩,
    ⟨hPositive, ⟨hRel', hHom'⟩, hRed', hInt', hFilt', hExhaust'⟩⟩

end HXP7T32Aux

theorem P7T32.unitProof_P7T32 : P7T32.UNIT_P7T32 := by
  exact HXP7T32Aux.bothFrames
