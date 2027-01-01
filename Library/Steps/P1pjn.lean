/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1fc1p
public import Library.Steps.Brg
public import Library.Steps.Fspl
public import Library.Steps.Jshr
public import Library.Steps.P1listx
public import Library.Steps.P1t51brs
public import Library.Steps.P1t73

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1PJN

open F1 F16 FUSS P1OF

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder

def PJOIN_A : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (p : B → Prop) [DecidablePred p] (hp : HXBRGAux.Split (M := M) (p := p))
    [Finite (HXBRGAux.restr M p).Group] [Finite (HXBRGAux.restr M (fun b => ¬ p b)).Group] (χ : Bicolouring cs) (m : ℕ),
    1 ≤ m →
      P1T51B.cpfPos cs χ m =
        (F2.join (P1T51B.cpfPos (HXBRGAux.restr M p).toCoxeterSystem (HXBRGAux.chiR cs hp χ) m)
          (P1T51B.cpfPos (HXBRGAux.restr M (fun b => ¬ p b)).toCoxeterSystem (HXBRGAux.chiR cs hp.neg χ) m)).image
            (Finset.image (FSPL.PhiF p))

def PJOIN_B : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (p : B → Prop) [DecidablePred p] (hp : HXBRGAux.Split (M := M) (p := p))
    [Finite (HXBRGAux.restr M p).Group] [Finite (HXBRGAux.restr M (fun b => ¬ p b)).Group] (χ : Bicolouring cs) (m : ℕ),
    1 ≤ m →
      ∀ S ∈ F2.join (P1T51B.cpfPos (HXBRGAux.restr M p).toCoxeterSystem (HXBRGAux.chiR cs hp χ) m)
          (P1T51B.cpfPos (HXBRGAux.restr M (fun b => ¬ p b)).toCoxeterSystem (HXBRGAux.chiR cs hp.neg χ) m),
        ∀ S' ∈ F2.join (P1T51B.cpfPos (HXBRGAux.restr M p).toCoxeterSystem (HXBRGAux.chiR cs hp χ) m)
          (P1T51B.cpfPos (HXBRGAux.restr M (fun b => ¬ p b)).toCoxeterSystem (HXBRGAux.chiR cs hp.neg χ) m),
        ∀ x ∈ S, ∀ y ∈ S', FSPL.PhiF p x = FSPL.PhiF p y → x = y

/-- with the same data, interval shellings of the two parts' positive
parts by facets of `|p|` and `|¬ p|` vertices give an interval shelling of the positive part of `W` by facets of `|B|`
vertices. -/
def PJOIN_C : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (p : B → Prop) [DecidablePred p] (hp : HXBRGAux.Split (M := M) (p := p))
    [Finite (HXBRGAux.restr M p).Group] [Finite (HXBRGAux.restr M (fun b => ¬ p b)).Group] (χ : Bicolouring cs) (m : ℕ),
    1 ≤ m →
      SHL.IvShell (P1T51B.cpfPos (HXBRGAux.restr M p).toCoxeterSystem (HXBRGAux.chiR cs hp χ) m)
          (Fintype.card {b // p b}) →
      SHL.IvShell (P1T51B.cpfPos (HXBRGAux.restr M (fun b => ¬ p b)).toCoxeterSystem (HXBRGAux.chiR cs hp.neg χ) m)
          (Fintype.card {b // ¬ p b}) →
      SHL.IvShell (P1T51B.cpfPos cs χ m) (Fintype.card B)

/-- all three. -/
def UNIT_P1PJN : Prop := PJOIN_A ∧ PJOIN_B ∧ PJOIN_C

end P1PJN

namespace HXP1PJNAux

open F1 F16 FUSS P1OF HXBRGAux

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FussVtx.linearOrder

/-- A face is in the positive part iff it is in the whole complex and all its vertices have positive roots. -/
theorem mem_cpfPos_iff_whole {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (S : Finset (FussVtx B)) :
    S ∈ P1T51B.cpfPos cs χ m ↔ S ∈ cpfL cs χ m ∧ ∀ v ∈ S, v.root ∈ positiveRoots cs := by
  classical
  let : Fintype W := Fintype.ofFinite W
  rw [HXP1T51BAux.mem_cpfPos_iff χ]
  constructor
  · rintro ⟨f, w, hf, hpos, rfl⟩
    refine ⟨?_, ?_⟩
    · unfold cpfL
      exact P1FCP.mem_image_any.mpr ⟨(f, w), Finset.mem_product.mpr ⟨hf, P1FCP.mem_univ_any w⟩, rfl⟩
    · intro v hv
      unfold pf at hv
      obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.mp hv
      exact hpos a ha
  · rintro ⟨hS, hpos⟩
    unfold cpfL at hS
    obtain ⟨⟨f, z⟩, hfz, rfl⟩ := P1FCP.mem_image_any.mp hS
    refine ⟨f, z, (Finset.mem_product.mp hfz).1, ?_, rfl⟩
    intro a ha
    unfold pf at hpos
    exact hpos _ (P1FCP.mem_image_any.mpr ⟨a, ha, rfl⟩)

/-- The empty face lies in the positive part. -/
theorem empty_mem_cpfPos {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) :
    (∅ : Finset (FussVtx B)) ∈ P1T51B.cpfPos cs χ m := by
  classical
  rw [HXP1T51BAux.mem_cpfPos_iff χ]
  refine ⟨∅, 1, ?_, fun a ha => absurd ha (Finset.notMem_empty a), ?_⟩
  · rw [HXP1T51BAux.face_iff χ]
    exact ⟨Finset.empty_subset _, fun a ha => absurd ha (Finset.notMem_empty a)⟩
  · unfold pf
    exact Finset.image_empty _

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
variable (cs : CoxeterSystem M W) {p : B → Prop} [DecidablePred p]

/-- The image of a join face has only positive roots iff both sides have only positive roots in their parts. -/
theorem pos_join_iff (hp : Split (M := M) (p := p)) (s : Finset (FussVtx {b // p b}))
    (t : Finset (FussVtx {b // ¬ p b})) :
    (∀ v ∈ (F2.joinFace s t).image (FSPL.PhiF p), v.root ∈ positiveRoots cs) ↔
      (∀ v ∈ s, v.root ∈ positiveRoots (restr M p).toCoxeterSystem) ∧
        (∀ v ∈ t, v.root ∈ positiveRoots (restr M (fun b => ¬ p b)).toCoxeterSystem) := by
  rw [HXFSPLAux.pad_join_face]
  constructor
  · intro h
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · exact (HXFSPLAux.positive_pad cs hp v.root).mp
        (h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv)))
    · exact (HXFSPLAux.positive_pad cs hp.neg v.root).mp
        (h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)))
  · rintro ⟨h1, h2⟩ v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      exact (HXFSPLAux.positive_pad cs hp x.root).mpr (h1 x hx)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      exact (HXFSPLAux.positive_pad cs hp.neg y.root).mpr (h2 y hy)

variable [Finite W]

/-- (A): the positive part of `W` is the image of the join of the positive parts. -/
theorem pos_join (hp : Split (M := M) (p := p)) [Finite (restr M p).Group]
    [Finite (restr M (fun b => ¬ p b)).Group] (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) :
    P1T51B.cpfPos cs χ m =
      (F2.join (P1T51B.cpfPos (restr M p).toCoxeterSystem (chiR cs hp χ) m)
        (P1T51B.cpfPos (restr M (fun b => ¬ p b)).toCoxeterSystem (chiR cs hp.neg χ) m)).image
          (Finset.image (FSPL.PhiF p)) := by
  ext S
  rw [mem_cpfPos_iff_whole, FSPL.unitProof_FSPL.1 B W M cs p hp χ m hm]
  constructor
  · rintro ⟨hS, hpos⟩
    obtain ⟨T, hT, rfl⟩ := P1FCP.mem_image_any.mp hS
    obtain ⟨⟨s, t⟩, hst, e⟩ := P1FCP.mem_image_any.mp hT
    change F2.joinFace s t = T at e
    subst T
    obtain ⟨hs, ht⟩ := Finset.mem_product.mp hst
    obtain ⟨h1, h2⟩ := (pos_join_iff cs hp s t).mp hpos
    refine P1FCP.mem_image_any.mpr ⟨F2.joinFace s t, ?_, rfl⟩
    exact P1FCP.mem_image_any.mpr ⟨(s, t), Finset.mem_product.mpr
      ⟨(mem_cpfPos_iff_whole _ _ _ _).mpr ⟨hs, h1⟩, (mem_cpfPos_iff_whole _ _ _ _).mpr ⟨ht, h2⟩⟩, rfl⟩
  · intro hS
    obtain ⟨T, hT, rfl⟩ := P1FCP.mem_image_any.mp hS
    obtain ⟨⟨s, t⟩, hst, e⟩ := P1FCP.mem_image_any.mp hT
    change F2.joinFace s t = T at e
    subst T
    obtain ⟨hs, ht⟩ := Finset.mem_product.mp hst
    obtain ⟨hs1, hs2⟩ := (mem_cpfPos_iff_whole _ _ _ _).mp hs
    obtain ⟨ht1, ht2⟩ := (mem_cpfPos_iff_whole _ _ _ _).mp ht
    exact ⟨P1FCP.mem_image_any.mpr ⟨F2.joinFace s t,
      P1FCP.mem_image_any.mpr ⟨(s, t), Finset.mem_product.mpr ⟨hs1, ht1⟩, rfl⟩, rfl⟩,
      (pos_join_iff cs hp s t).mpr ⟨hs2, ht2⟩⟩

/-- A face of the positive join is a face of the whole join. -/
theorem pos_join_sub (hp : Split (M := M) (p := p)) [Finite (restr M p).Group]
    [Finite (restr M (fun b => ¬ p b)).Group] (χ : Bicolouring cs) (m : ℕ) {S}
    (hS : S ∈ F2.join (P1T51B.cpfPos (restr M p).toCoxeterSystem (chiR cs hp χ) m)
      (P1T51B.cpfPos (restr M (fun b => ¬ p b)).toCoxeterSystem (chiR cs hp.neg χ) m)) :
    S ∈ F2.join (cpfL (restr M p).toCoxeterSystem (chiR cs hp χ) m)
      (cpfL (restr M (fun b => ¬ p b)).toCoxeterSystem (chiR cs hp.neg χ) m) := by
  obtain ⟨⟨s, t⟩, hst, e⟩ := P1FCP.mem_image_any.mp hS
  obtain ⟨hs, ht⟩ := Finset.mem_product.mp hst
  exact P1FCP.mem_image_any.mpr ⟨(s, t), Finset.mem_product.mpr
    ⟨((mem_cpfPos_iff_whole _ _ _ _).mp hs).1, ((mem_cpfPos_iff_whole _ _ _ _).mp ht).1⟩, e⟩

theorem pos_join_inj (hp : Split (M := M) (p := p)) [Finite (restr M p).Group]
    [Finite (restr M (fun b => ¬ p b)).Group] (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) :
    ∀ S ∈ F2.join (P1T51B.cpfPos (restr M p).toCoxeterSystem (chiR cs hp χ) m)
        (P1T51B.cpfPos (restr M (fun b => ¬ p b)).toCoxeterSystem (chiR cs hp.neg χ) m),
      ∀ S' ∈ F2.join (P1T51B.cpfPos (restr M p).toCoxeterSystem (chiR cs hp χ) m)
        (P1T51B.cpfPos (restr M (fun b => ¬ p b)).toCoxeterSystem (chiR cs hp.neg χ) m),
      ∀ x ∈ S, ∀ y ∈ S', FSPL.PhiF p x = FSPL.PhiF p y → x = y := by
  intro S hS S' hS' x hx y hy e
  exact FSPL.unitProof_FSPL.2 B W M cs p hp χ m hm S (pos_join_sub cs hp χ m hS) S'
    (pos_join_sub cs hp χ m hS') x hx y hy e

/-- (C): interval shellings of the parts' positive parts give one of the positive part of `W`. -/
theorem pos_join_shell (hp : Split (M := M) (p := p)) [Finite (restr M p).Group]
    [Finite (restr M (fun b => ¬ p b)).Group] (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m)
    (h1 : SHL.IvShell (P1T51B.cpfPos (restr M p).toCoxeterSystem (chiR cs hp χ) m) (Fintype.card {b // p b}))
    (h2 : SHL.IvShell (P1T51B.cpfPos (restr M (fun b => ¬ p b)).toCoxeterSystem (chiR cs hp.neg χ) m)
      (Fintype.card {b // ¬ p b})) :
    SHL.IvShell (P1T51B.cpfPos cs χ m) (Fintype.card B) := by
  obtain ⟨N₁, F₁, τ₁, hiv₁⟩ := h1
  obtain ⟨N₂, F₂, τ₂, hiv₂⟩ := h2
  let K₁ := P1T51B.cpfPos (restr M p).toCoxeterSystem (chiR cs hp χ) m
  let K₂ := P1T51B.cpfPos (restr M (fun b => ¬ p b)).toCoxeterSystem (chiR cs hp.neg χ) m
  have hiv := JSHR.unitProof_JSHR.1 _ _ K₁ K₂ _ _ N₁ N₂ F₁ τ₁ F₂ τ₂ hiv₁ hiv₂
  have hpres := JSHR.unitProof_JSHR.2 _ _ K₁ K₂ _ _ N₁ N₂ F₁ τ₁ F₂ τ₂ hiv₁ hiv₂ ∅ ∅
    (fun _ _ _ => Finset.empty_subset _) (fun _ _ _ => Finset.empty_subset _)
  have hle := Fintype.card_subtype_le p
  have hcard : Fintype.card {b // p b} + Fintype.card {b // ¬ p b} = Fintype.card B := by
    rw [Fintype.card_subtype_compl p]
    omega
  rw [hcard] at hiv
  have hσ : F2.joinFace (∅ : Finset (FussVtx {b // p b})) (∅ : Finset (FussVtx {b // ¬ p b})) ∈ F2.join K₁ K₂ :=
    P1FCP.mem_image_any.mpr ⟨(∅, ∅), Finset.mem_product.mpr
      ⟨empty_mem_cpfPos _ _ _, empty_mem_cpfPos _ _ _⟩, rfl⟩
  rw [pos_join cs hp χ m hm]
  exact ⟨N₁ * N₂, _, _, (HXP1T73Aux.prescribed_image (FSPL.PhiF p) (pos_join_inj cs hp χ m hm)
    hiv hσ hpres).1⟩

end HXP1PJNAux

theorem P1PJN.unitProof_P1PJN : P1PJN.UNIT_P1PJN := by
  refine ⟨?_, ?_, ?_⟩
  · intro B W _ _ M _ _ cs p _ hp _ _ χ m hm
    exact HXP1PJNAux.pos_join cs hp χ m hm
  · intro B W _ _ M _ _ cs p _ hp _ _ χ m hm
    exact HXP1PJNAux.pos_join_inj cs hp χ m hm
  · intro B W _ _ M _ _ cs p _ hp _ _ χ m hm h1 h2
    exact HXP1PJNAux.pos_join_shell cs hp χ m hm h1 h2
