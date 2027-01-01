/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Fspl
public import Library.Steps.P1pjn
public import Library.Steps.P1kun
public import Library.Steps.P1comp
public import Library.Steps.P1hom
public import Library.Steps.P1t73np

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1RED14S

open F1 F16 FUSS P1OF

/-- A label of the part `p` as a label of the whole system: -/
noncomputable def padLab {B : Type} (p : B → Prop) (a : ({b // p b} →₀ ℝ) × ℕ) : (B →₀ ℝ) × ℕ := (HXBRGAux.emb p a.1, a.2)

/-- The action of `w ∈ W` on the vertices of the join of the parts' vertex types, through `ψ_p w` on the left part and `ψ_¬p w` on the right part. -/
noncomputable def actJ {B W : Type} [DecidableEq B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (p : B → Prop) [DecidablePred p]
    (hp : HXBRGAux.Split (M := M) (p := p)) (w : W) :
    FussVtx {b // p b} ⊕ₗ FussVtx {b // ¬ p b} → FussVtx {b // p b} ⊕ₗ FussVtx {b // ¬ p b} :=
  fun z => toLex (Sum.elim
    (fun v => Sum.inl (P1BLK.actVtx (HXBRGAux.restr M p).toCoxeterSystem (HXBRGAux.psi cs hp w) v))
    (fun v => Sum.inr (P1BLK.actVtx (HXBRGAux.restr M (fun b => ¬ p b)).toCoxeterSystem (HXBRGAux.psi cs hp.neg w) v)) (ofLex z))

open Classical in
/-- The orientation sign of the join of a face `S₁` of the first part and a face `S₂` of the second: `(-1)^N`, `N` the number of pairs `(x, y)`, `x ∈ S₁`, `y ∈ S₂`, whose padded labels are
in the order `ρ(y) < ρ(x)` (the reordering of the concatenation "first part, then second part" into the label order `ρ` of the whole system). -/
noncomputable def sgnJ {B : Type} [DecidableEq B] (p : B → Prop) [DecidablePred p] (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (S₁ : Finset (FussVtx {b // p b})) (S₂ : Finset (FussVtx {b // ¬ p b})) : ℚ :=
  (-1 : ℚ) ^ ((S₁ ×ˢ S₂).filter fun xy =>
    ρ (P1HOM.labV (FSPL.padV (fun b => ¬ p b) xy.2)) < ρ (P1HOM.labV (FSPL.padV p xy.1))).card

open Classical in
/-- on the face `T = padV S₁ ∪ padV S₂` it takes the value `sgnJ * c₁(S₁) * c₂(S₂)`, summed over the faces `S₁ ∈ K₁`, `S₂ ∈ K₂` of the parts' complexes. -/
noncomputable def joinChain {B : Type} [DecidableEq B] (p : B → Prop) [DecidablePred p] (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (K₁ : Finset (Finset (FussVtx {b // p b}))) (K₂ : Finset (Finset (FussVtx {b // ¬ p b})))
    (c₁ : Finset (FussVtx {b // p b}) → ℚ) (c₂ : Finset (FussVtx {b // ¬ p b}) → ℚ) : Finset (FussVtx B) → ℚ :=
  fun T => ∑ S₁ ∈ K₁, ∑ S₂ ∈ K₂,
    if T = S₁.image (FSPL.padV p) ∪ S₂.image (FSPL.padV (fun b => ¬ p b)) then sgnJ p ρ S₁ S₂ * (c₁ S₁ * c₂ S₂) else 0

open Classical in

noncomputable def bdFc {B : Type} (K : Finset (Finset (FussVtx B))) (ρ : (B →₀ ℝ) × ℕ → ℕ) (c : Finset (FussVtx B) → ℚ) :
    Finset (FussVtx B) → ℚ :=
  fun T => ∑ S ∈ K, ∑ x ∈ S, if S.erase x = T then P1HOM.sgnV ρ S x * c S else 0

/-- An integral top cycle of the complex `K` of rank `n`: an integer-valued chain on the faces of `K` with `n` elements, with boundary `0`. -/
def IntTopK {B : Type} (K : Finset (Finset (FussVtx B))) (n : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (z : Finset (FussVtx B) → ℚ) : Prop :=
  (∀ S, z S ≠ 0 → S ∈ K ∧ S.card = n) ∧ bdFc K ρ z = 0 ∧ ∀ S, ∃ k : ℤ, z S = (k : ℚ)

/-- `β` is a `ℤ`-basis of the integral top cycles of `K`: integral top cycles, linearly independent over `ℤ`, spanning every integral top cycle over `ℤ`. -/
def ZBasisK {B ι : Type} (K : Finset (Finset (FussVtx B))) (n : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (β : ι → Finset (FussVtx B) → ℚ) : Prop :=
  (∀ i, IntTopK K n ρ (β i)) ∧
  (∀ (s : Finset ι) (x : ι → ℤ), ∑ i ∈ s, (x i : ℚ) • β i = 0 → ∀ i ∈ s, x i = 0) ∧
  (∀ z, IntTopK K n ρ z → ∃ (s : Finset ι) (x : ι → ℤ), z = ∑ i ∈ s, (x i : ℚ) • β i)

def EQUIV : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (p : B → Prop) [DecidablePred p] (hp : HXBRGAux.Split (M := M) (p := p))
    [Finite (HXBRGAux.restr M p).Group] [Finite (HXBRGAux.restr M (fun b => ¬ p b)).Group] (w : W)
    (z : FussVtx {b // p b} ⊕ₗ FussVtx {b // ¬ p b}),
      FSPL.PhiF p (actJ cs p hp w z) = P1BLK.actVtx cs w (FSPL.PhiF p z)

/-- **The join of integral block bases is an integral block basis** for the complexes `K` (whole system) and `K₁`, `K₂` (the parts), all with the orders induced by `ρ`. -/
def JB {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (p : B → Prop) [DecidablePred p] (hp : HXBRGAux.Split (M := M) (p := p))
    [Finite (HXBRGAux.restr M p).Group] [Finite (HXBRGAux.restr M (fun b => ¬ p b)).Group]
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (K : Finset (Finset (FussVtx B))) (K₁ : Finset (Finset (FussVtx {b // p b})))
    (K₂ : Finset (Finset (FussVtx {b // ¬ p b}))) : Prop :=
  ∀ (ι₁ ι₂ : Type) [MulAction (HXBRGAux.restr M p).Group ι₁] [MulAction (HXBRGAux.restr M (fun b => ¬ p b)).Group ι₂]
    (β₁ : ι₁ → Finset (FussVtx {b // p b}) → ℚ) (β₂ : ι₂ → Finset (FussVtx {b // ¬ p b}) → ℚ),
    ZBasisK K₁ (Fintype.card {b // p b}) (fun a => ρ (padLab p a)) β₁ →
    (∀ (w : (HXBRGAux.restr M p).Group) (i : ι₁), P1HOM.actCh (HXBRGAux.restr M p).toCoxeterSystem w (β₁ i) =
      (-1 : ℚ) ^ (HXBRGAux.restr M p).toCoxeterSystem.length w • β₁ (w • i)) →
    ZBasisK K₂ (Fintype.card {b // ¬ p b}) (fun a => ρ (padLab (fun b => ¬ p b) a)) β₂ →
    (∀ (w : (HXBRGAux.restr M (fun b => ¬ p b)).Group) (i : ι₂),
      P1HOM.actCh (HXBRGAux.restr M (fun b => ¬ p b)).toCoxeterSystem w (β₂ i) =
        (-1 : ℚ) ^ (HXBRGAux.restr M (fun b => ¬ p b)).toCoxeterSystem.length w • β₂ (w • i)) →
    ZBasisK K (Fintype.card B) ρ (fun b : ι₁ × ι₂ => joinChain p ρ K₁ K₂ (β₁ b.1) (β₂ b.2)) ∧
    ∀ (w : W) (b : ι₁ × ι₂), P1HOM.actCh cs w (joinChain p ρ K₁ K₂ (β₁ b.1) (β₂ b.2)) =
      (-1 : ℚ) ^ cs.length w • joinChain p ρ K₁ K₂ (β₁ (HXBRGAux.psi cs hp w • b.1)) (β₂ (HXBRGAux.psi cs hp.neg w • b.2))

/-- The split step of Theorem 1.4 for reducible `W`: the full complex `cpfL` and the positive part `cpfPos`. -/
def UNIT_P1RED14S : Prop :=
  EQUIV ∧
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (p : B → Prop) [DecidablePred p] (hp : HXBRGAux.Split (M := M) (p := p))
    [Finite (HXBRGAux.restr M p).Group] [Finite (HXBRGAux.restr M (fun b => ¬ p b)).Group] (χ : Bicolouring cs) (m : ℕ),
    1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
      JB cs p hp ρ (cpfL cs χ m) (cpfL (HXBRGAux.restr M p).toCoxeterSystem (HXBRGAux.chiR cs hp χ) m)
        (cpfL (HXBRGAux.restr M (fun b => ¬ p b)).toCoxeterSystem (HXBRGAux.chiR cs hp.neg χ) m) ∧
      JB cs p hp ρ (P1T51B.cpfPos cs χ m) (P1T51B.cpfPos (HXBRGAux.restr M p).toCoxeterSystem (HXBRGAux.chiR cs hp χ) m)
        (P1T51B.cpfPos (HXBRGAux.restr M (fun b => ¬ p b)).toCoxeterSystem (HXBRGAux.chiR cs hp.neg χ) m)

end P1RED14S

namespace HXP1RED14SAux

open F1 F16 FUSS P1OF P1HOM HXBRGAux P1RED14S
open Classical

noncomputable section

section Action

variable {B W : Type} [DecidableEq B] [Group W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) {p : B → Prop} [DecidablePred p] (hp : Split (M := M) (p := p))

private theorem pad_act (w : W) (x : FussVtx {b // p b}) :
    FSPL.padV p (P1BLK.actVtx (restr M p).toCoxeterSystem (psi cs hp w) x) =
      P1BLK.actVtx cs w (FSPL.padV p x) := by
  simp only [FSPL.padV, P1BLK.actVtx, grep_emb cs hp]

theorem equivariance : EQUIV := by
  intro B W _ _ M _ _ cs p _ hp _ _ w z
  let : LinearOrder (FussVtx {b // p b}) := FussVtx.linearOrder _
  let : LinearOrder (FussVtx {b // ¬ p b}) := FussVtx.linearOrder _
  rcases HXREDJAux.lex_cases' z with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact pad_act cs hp w x
  · exact pad_act cs hp.neg w x

private theorem length_sign_mul {C G : Type} [Group G] {N : CoxeterMatrix C}
    (s : CoxeterSystem N G) (u v : G) :
    (-1 : ℚ) ^ s.length (u * v) = (-1 : ℚ) ^ s.length u * (-1 : ℚ) ^ s.length v := by
  have parity (k : ℕ) : (-1 : ℚ) ^ k = (-1 : ℚ) ^ (k % 2) := by
    conv_lhs => rw [← Nat.mod_add_div k 2]
    rw [pow_add, pow_mul]
    norm_num
  rw [← pow_add, parity (s.length (u * v)), s.length_mul_mod_two, ← parity]

theorem split_length_sign (w : W) :
    (-1 : ℚ) ^ cs.length w =
      (-1 : ℚ) ^ (restr M p).toCoxeterSystem.length (psi cs hp w) *
        (-1 : ℚ) ^ (restr M (fun b => ¬ p b)).toCoxeterSystem.length (psi cs hp.neg w) := by
  refine cs.simple_induction_left (p := fun g => (-1 : ℚ) ^ cs.length g =
    (-1 : ℚ) ^ (restr M p).toCoxeterSystem.length (psi cs hp g) *
      (-1 : ℚ) ^ (restr M (fun b => ¬ p b)).toCoxeterSystem.length (psi cs hp.neg g)) w ?_ ?_
  · simp only [map_one, CoxeterSystem.length_one, pow_zero, mul_one]
  intro u b hu
  simp only [map_mul, length_sign_mul, hu]
  have hs :
      (-1 : ℚ) ^ (restr M p).toCoxeterSystem.length (psi cs hp (cs.simple b)) *
        (-1 : ℚ) ^ (restr M (fun b => ¬ p b)).toCoxeterSystem.length
          (psi cs hp.neg (cs.simple b)) = -1 := by
    by_cases hb : p b <;>
      simp [psi_simple, fC, hb, ← CoxeterMatrix.toCoxeterSystem_simple]
  rw [cs.length_simple, pow_one]
  nth_rw 1 [← hs]
  ring

end Action

section Faces

variable {B : Type} [DecidableEq B] (p : B → Prop) [DecidablePred p]

local notation "V₁" => FussVtx {b // p b}
local notation "V₂" => FussVtx {b // ¬ p b}
local notation "L" => FSPL.padV p
local notation "R" => FSPL.padV (fun b => ¬ p b)
local notation "Face₁" => Finset V₁
local notation "Face₂" => Finset V₂
local notation "Face" => Finset (FussVtx B)

private def padded (U : Face₁) (V : Face₂) : Face :=
  U.image L ∪ V.image R

private def faceVertexSet {A : Type} (K : Finset (Finset A)) : Set A :=
  {x | ∃ S ∈ K, x ∈ S}

private theorem face_vertices {A : Type} {K : Finset (Finset A)} {S : Finset A}
    (h : S ∈ K) : (↑S : Set A) ⊆ faceVertexSet K :=
  fun _ hx => ⟨S, h, hx⟩

attribute [local instance] FussVtx.linearOrder in
private theorem padded_mem_iff {K₁ : Finset Face₁} {K₂ : Finset Face₂} {K : Finset Face}
    (h : K = (F2.join K₁ K₂).image (Finset.image (FSPL.PhiF p))) (S : Face) :
    S ∈ K ↔ ∃ U ∈ K₁, ∃ V ∈ K₂, S = padded p U V := by
  have hf (U : Face₁) (V : Face₂) :
      (F2.joinFace U V).image (FSPL.PhiF p) = padded p U V := by
    rw [HXFSPLAux.pad_join_face]
    ext x
    simp only [padded, Finset.mem_union, P1FCP.mem_image_any]
  rw [h]
  constructor
  · intro hs
    obtain ⟨T, hT, rfl⟩ := P1FCP.mem_image_any.mp hs
    obtain ⟨U, hU, V, hV, rfl⟩ := (HXREDJAux.mem_jn _ _ _).1 hT
    exact ⟨U, hU, V, hV, hf U V⟩
  · rintro ⟨U, hU, V, hV, rfl⟩
    exact P1FCP.mem_image_any.mpr ⟨F2.joinFace U V,
      (HXREDJAux.mem_jn _ _ _).2 ⟨U, hU, V, hV, rfl⟩, hf U V⟩

variable {A₁ : Set (FussVtx {b // p b})} {A₂ : Set (FussVtx {b // ¬ p b})}
variable (hsep : ∀ x ∈ A₁, ∀ y ∈ A₂, FSPL.padV p x ≠ FSPL.padV (fun b => ¬ p b) y)

include hsep in
private theorem padded_disjoint {U : Face₁} {V : Face₂}
    (hu : ↑U ⊆ A₁) (hv : ↑V ⊆ A₂) : Disjoint (U.image L) (V.image R) := by
  refine Finset.disjoint_left.mpr ?_
  intro z hz hz'
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨y, hy, e⟩ := Finset.mem_image.mp hz'
  exact hsep x (hu hx) y (hv hy) e.symm

include hsep in
private theorem padded_card {U : Face₁} {V : Face₂}
    (hu : ↑U ⊆ A₁) (hv : ↑V ⊆ A₂) : (padded p U V).card = U.card + V.card := by
  rw [padded, Finset.card_union_of_disjoint (padded_disjoint p hsep hu hv),
    Finset.card_image_of_injective _ HXFSPLAux.pad_vertex_injective,
    Finset.card_image_of_injective _ HXFSPLAux.pad_vertex_injective]

include hsep in
private theorem padded_eq {U U' : Face₁} {V V' : Face₂}
    (hu : ↑U ⊆ A₁) (hu' : ↑U' ⊆ A₁) (hv : ↑V ⊆ A₂) (hv' : ↑V' ⊆ A₂) :
    padded p U V = padded p U' V' ↔ U = U' ∧ V = V' := by
  have le {X X' : Face₁} {Y' : Face₂} (hx : ↑X ⊆ A₁) (hy' : ↑Y' ⊆ A₂)
      (e : X.image L ⊆ padded p X' Y') : X ⊆ X' := by
    intro x h
    rcases Finset.mem_union.mp (e (Finset.mem_image_of_mem L h)) with hh | hh
    · obtain ⟨x', hx', ee⟩ := Finset.mem_image.mp hh
      exact HXFSPLAux.pad_vertex_injective ee ▸ hx'
    · obtain ⟨y', hy, ee⟩ := Finset.mem_image.mp hh
      exact (hsep x (hx h) y' (hy' hy) ee.symm).elim
  have re {X' : Face₁} {Y Y' : Face₂} (hx' : ↑X' ⊆ A₁) (hy : ↑Y ⊆ A₂)
      (e : Y.image R ⊆ padded p X' Y') : Y ⊆ Y' := by
    intro y h
    rcases Finset.mem_union.mp (e (Finset.mem_image_of_mem R h)) with hh | hh
    · obtain ⟨x', hx, ee⟩ := Finset.mem_image.mp hh
      exact (hsep x' (hx' hx) y (hy h) ee).elim
    · obtain ⟨y', hy', ee⟩ := Finset.mem_image.mp hh
      exact HXFSPLAux.pad_vertex_injective ee ▸ hy'
  constructor
  · intro e
    refine ⟨Finset.Subset.antisymm (le hu hv' ?_) (le hu' hv ?_),
      Finset.Subset.antisymm (re hu' hv ?_) (re hu hv' ?_)⟩
    · rw [← e]; exact Finset.subset_union_left
    · rw [e]; exact Finset.subset_union_left
    · rw [← e]; exact Finset.subset_union_right
    · rw [e]; exact Finset.subset_union_right
  · rintro ⟨rfl, rfl⟩
    rfl

include hsep in
private theorem padded_erase_left {U : Face₁} {V : Face₂}
    (hu : ↑U ⊆ A₁) (hv : ↑V ⊆ A₂) {x : V₁} (hx : x ∈ U) :
    (padded p U V).erase (L x) = padded p (U.erase x) V := by
  have h := Finset.disjoint_left.mp (padded_disjoint p hsep hu hv)
    (Finset.mem_image_of_mem L hx)
  simp only [padded, Finset.erase_union_distrib, Finset.erase_eq_of_notMem h,
    ← Finset.image_erase HXFSPLAux.pad_vertex_injective]

include hsep in
private theorem padded_erase_right {U : Face₁} {V : Face₂}
    (hu : ↑U ⊆ A₁) (hv : ↑V ⊆ A₂) {y : V₂} (hy : y ∈ V) :
    (padded p U V).erase (R y) = padded p U (V.erase y) := by
  have h := Finset.disjoint_left.mp (padded_disjoint p hsep hu hv).symm
    (Finset.mem_image_of_mem R hy)
  simp only [padded, Finset.erase_union_distrib, Finset.erase_eq_of_notMem h,
    ← Finset.image_erase HXFSPLAux.pad_vertex_injective]

variable (ρ : (B →₀ ℝ) × ℕ → ℕ)

local notation "r" => fun x : FussVtx B => ρ (labV x)
local notation "r₁" => fun x : V₁ => ρ (labV (L x))
local notation "r₂" => fun x : V₂ => ρ (labV (R x))

private def inversions (U : Face₁) (V : Face₂) : ℕ :=
  ((U ×ˢ V).filter fun xy => r₂ xy.2 < r₁ xy.1).card

private theorem inversions_left (U : Face₁) (V : Face₂) :
    inversions p ρ U V = ∑ x ∈ U, (V.filter fun y => r₂ y < r₁ x).card := by
  simp only [inversions, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]

private theorem inversions_right (U : Face₁) (V : Face₂) :
    inversions p ρ U V = ∑ y ∈ V, (U.filter fun x => r₂ y < r₁ x).card := by
  simp only [inversions, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]

private theorem signed_square (n : ℕ) : (-1 : ℚ) ^ n * (-1 : ℚ) ^ n = 1 := by
  rw [← mul_pow]
  norm_num

private theorem sgnJ_square (U : Face₁) (V : Face₂) :
    sgnJ p ρ U V * sgnJ p ρ U V = 1 := signed_square _

private theorem sgnJ_ne_zero (U : Face₁) (V : Face₂) : sgnJ p ρ U V ≠ 0 :=
  pow_ne_zero _ (by norm_num)

private theorem padded_filter_card {U : Face₁} {V : Face₂}
    (hd : Disjoint (U.image L) (V.image R)) (z : FussVtx B) :
    ((padded p U V).filter fun x => r x < r z).card =
      (U.filter fun x => r₁ x < r z).card + (V.filter fun y => r₂ y < r z).card := by
  rw [padded, Finset.filter_union, Finset.card_union_of_disjoint
    (hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), Finset.filter_image,
    Finset.filter_image, Finset.card_image_of_injective _ HXFSPLAux.pad_vertex_injective,
    Finset.card_image_of_injective _ HXFSPLAux.pad_vertex_injective]

private theorem sgn_erase_left {U : Face₁} {V : Face₂}
    (hd : Disjoint (U.image L) (V.image R)) {x : V₁} (hx : x ∈ U) :
    sgnV ρ (padded p U V) (L x) * sgnJ p ρ U V =
      sgnJ p ρ (U.erase x) V * sgnV (fun a => ρ (padLab p a)) U x := by
  have he :
      inversions p ρ U V = inversions p ρ (U.erase x) V +
        (V.filter fun y => r₂ y < r₁ x).card := by
    simp only [inversions_left]
    exact (Finset.sum_erase_add _ _ hx).symm
  change (-1 : ℚ) ^ ((padded p U V).filter fun y => r y < r₁ x).card *
      (-1 : ℚ) ^ inversions p ρ U V =
    (-1 : ℚ) ^ inversions p ρ (U.erase x) V *
      (-1 : ℚ) ^ (U.filter fun y => r₁ y < r₁ x).card
  rw [padded_filter_card p ρ hd (L x), he, pow_add, pow_add]
  calc
    _ = ((-1 : ℚ) ^ inversions p ρ (U.erase x) V *
          (-1 : ℚ) ^ (U.filter fun y => r₁ y < r₁ x).card) *
        ((-1 : ℚ) ^ (V.filter fun y => r₂ y < r₁ x).card *
          (-1 : ℚ) ^ (V.filter fun y => r₂ y < r₁ x).card) := by ring
    _ = _ := by rw [signed_square, mul_one]

private theorem sgn_erase_right {U : Face₁} {V : Face₂}
    (hd : Disjoint (U.image L) (V.image R)) {y : V₂} (hy : y ∈ V)
    (hne : ∀ x ∈ U, r₁ x ≠ r₂ y) :
    sgnV ρ (padded p U V) (R y) * sgnJ p ρ U V =
      sgnJ p ρ U (V.erase y) *
        ((-1 : ℚ) ^ U.card * sgnV (fun a => ρ (padLab (fun b => ¬ p b) a)) V y) := by
  have he :
      inversions p ρ U V = inversions p ρ U (V.erase y) +
        (U.filter fun x => r₂ y < r₁ x).card := by
    simp only [inversions_right]
    exact (Finset.sum_erase_add _ _ hy).symm
  have hc : (U.filter fun x => r₁ x < r₂ y).card +
      (U.filter fun x => r₂ y < r₁ x).card = U.card := by
    have hf : (U.filter fun x => r₂ y < r₁ x) =
        U.filter (fun x => ¬ r₁ x < r₂ y) := by
      apply Finset.filter_congr
      intro x hx
      have h := hne x hx
      omega
    rw [hf, Finset.card_filter_add_card_filter_not]
  change (-1 : ℚ) ^ ((padded p U V).filter fun x => r x < r₂ y).card *
      (-1 : ℚ) ^ inversions p ρ U V =
    (-1 : ℚ) ^ inversions p ρ U (V.erase y) *
      ((-1 : ℚ) ^ U.card * (-1 : ℚ) ^ (V.filter fun x => r₂ x < r₂ y).card)
  rw [padded_filter_card p ρ hd (R y), he]
  simp only [← pow_add]
  congr 1
  dsimp only at hc ⊢
  omega

section Boundary

variable {K₁ : Finset (Finset (FussVtx {b // p b}))}
  {K₂ : Finset (Finset (FussVtx {b // ¬ p b}))} {K : Finset (Finset (FussVtx B))}

local notation "ρ₁" => fun a => ρ (padLab p a)
local notation "ρ₂" => fun a => ρ (padLab (fun b => ¬ p b) a)
local notation "MatrixCh" => Face₁ → Face₂ → ℚ

private def pack (K₁ : Finset Face₁) (K₂ : Finset Face₂) (c : MatrixCh) : Face → ℚ :=
  fun T => ∑ U ∈ K₁, ∑ V ∈ K₂, if T = padded p U V then sgnJ p ρ U V * c U V else 0

private def unpack (K₁ : Finset Face₁) (K₂ : Finset Face₂) (z : Face → ℚ) : MatrixCh :=
  fun U V => if U ∈ K₁ ∧ V ∈ K₂ then sgnJ p ρ U V * z (padded p U V) else 0

private theorem pack_apply
    (hsep : ∀ x ∈ faceVertexSet K₁, ∀ y ∈ faceVertexSet K₂, L x ≠ R y)
    (c : MatrixCh) {X : Face₁} {Y : Face₂} (hx : X ∈ K₁) (hy : Y ∈ K₂) :
    pack p ρ K₁ K₂ c (padded p X Y) = sgnJ p ρ X Y * c X Y := by
  unfold pack
  rw [Finset.sum_eq_single X]
  · rw [Finset.sum_eq_single Y]
    · rw [ite_eq_left rfl]
    · intro V hv hv'
      refine ite_eq_right ?_
      intro e
      exact hv' ((padded_eq p hsep (face_vertices hx) (face_vertices hx)
        (face_vertices hy) (face_vertices hv)).mp e).2.symm
    · exact fun h => (h hy).elim
  · intro U hu hu'
    apply Finset.sum_eq_zero
    intro V hv
    refine ite_eq_right ?_
    intro e
    exact hu' ((padded_eq p hsep (face_vertices hx) (face_vertices hu)
      (face_vertices hy) (face_vertices hv)).mp e).1.symm
  · exact fun h => (h hx).elim

private theorem pack_outside
    (hK : ∀ T, T ∈ K ↔ ∃ U ∈ K₁, ∃ V ∈ K₂, T = padded p U V)
    (c : MatrixCh) {T : Face} (ht : T ∉ K) :
    pack p ρ K₁ K₂ c T = 0 := by
  unfold pack
  refine Finset.sum_eq_zero fun U hu => Finset.sum_eq_zero fun V hv => ite_eq_right ?_
  exact fun e => ht ((hK T).mpr ⟨U, hu, V, hv, e⟩)

private theorem unpack_recover
    (hK : ∀ T, T ∈ K ↔ ∃ U ∈ K₁, ∃ V ∈ K₂, T = padded p U V)
    (hsep : ∀ x ∈ faceVertexSet K₁, ∀ y ∈ faceVertexSet K₂, L x ≠ R y)
    {z : Face → ℚ} (hz : ∀ T, z T ≠ 0 → T ∈ K) :
    pack p ρ K₁ K₂ (unpack p ρ K₁ K₂ z) = z := by
  funext T
  by_cases ht : T ∈ K
  · obtain ⟨X, hx, Y, hy, rfl⟩ := (hK T).mp ht
    rw [pack_apply p ρ hsep _ hx hy, unpack, ite_eq_left ⟨hx, hy⟩, ← mul_assoc,
      sgnJ_square, one_mul]
  · exact (pack_outside p ρ hK _ ht).trans (not_ne_iff.mp fun h => ht (hz T h)).symm

private theorem bdFc_zero_of_terms {C : Type} {J : Finset (Finset (FussVtx C))}
    {τ : (C →₀ ℝ) × ℕ → ℕ} {c : Finset (FussVtx C) → ℚ} {T : Finset (FussVtx C)}
    (h : ∀ S ∈ J, ∀ x ∈ S, S.erase x = T → c S = 0) : bdFc J τ c T = 0 := by
  unfold bdFc
  refine Finset.sum_eq_zero fun S hs => Finset.sum_eq_zero fun x hx => ?_
  split_ifs with he
  · rw [h S hs x hx he, mul_zero]
  · rfl

private theorem bdFc_sum_smul {C I : Type} (J : Finset (Finset (FussVtx C)))
    (τ : (C →₀ ℝ) × ℕ → ℕ) (s : Finset I) (a : I → ℚ)
    (c : I → Finset (FussVtx C) → ℚ) (T : Finset (FussVtx C)) :
    bdFc J τ (∑ i ∈ s, a i • c i) T = ∑ i ∈ s, a i * bdFc J τ (c i) T := by
  unfold bdFc
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := s)]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Finset.sum_comm (s := s)]
  refine Finset.sum_congr rfl fun x hx => ?_
  split_ifs
  · exact Finset.sum_congr rfl fun i _ => by ring
  · simp only [mul_zero, Finset.sum_const_zero]

private theorem bdFc_mul_right {C : Type} (J : Finset (Finset (FussVtx C)))
    (τ : (C →₀ ℝ) × ℕ → ℕ) (c : Finset (FussVtx C) → ℚ) (a : ℚ)
    (T : Finset (FussVtx C)) :
    bdFc J τ (fun S => c S * a) T = bdFc J τ c T * a := by
  unfold bdFc
  simp_rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp [mul_assoc]

private theorem bdFc_mul_left {C : Type} (J : Finset (Finset (FussVtx C)))
    (τ : (C →₀ ℝ) × ℕ → ℕ) (c : Finset (FussVtx C) → ℚ) (a : ℚ)
    (T : Finset (FussVtx C)) :
    bdFc J τ (fun S => a * c S) T = a * bdFc J τ c T := by
  simpa only [mul_comm a] using bdFc_mul_right J τ c a T

private theorem bd_pack_expand
    (hK : ∀ T, T ∈ K ↔ ∃ U ∈ K₁, ∃ V ∈ K₂, T = padded p U V)
    (hrank : ∀ x ∈ faceVertexSet K₁, ∀ y ∈ faceVertexSet K₂, r₁ x ≠ r₂ y)
    (c : MatrixCh) (T : Face) :
    bdFc K ρ (pack p ρ K₁ K₂ c) T =
      (∑ U ∈ K₁, ∑ V ∈ K₂, ∑ x ∈ U,
        if padded p (U.erase x) V = T then
          sgnJ p ρ (U.erase x) V * (sgnV ρ₁ U x * c U V) else 0) +
      (∑ U ∈ K₁, ∑ V ∈ K₂, ∑ y ∈ V,
        if padded p U (V.erase y) = T then
          sgnJ p ρ U (V.erase y) * ((-1 : ℚ) ^ U.card * (sgnV ρ₂ V y * c U V)) else 0) := by
  have hsep (x) (hx : x ∈ faceVertexSet K₁) (y) (hy : y ∈ faceVertexSet K₂) : L x ≠ R y :=
    fun h => hrank x hx y hy (congrArg r h)
  have he : K = (K₁ ×ˢ K₂).image (fun uv : Face₁ × Face₂ => padded p uv.1 uv.2) := by
    ext S
    simp only [hK, Finset.mem_image, Prod.exists, Finset.mem_product]
    constructor
    · rintro ⟨U, hu, V, hv, e⟩
      exact ⟨U, V, ⟨hu, hv⟩, e.symm⟩
    · rintro ⟨U, V, ⟨hu, hv⟩, e⟩
      exact ⟨U, hu, V, hv, e.symm⟩
  unfold bdFc
  conv_lhs => rw [he]
  rw [Finset.sum_image, Finset.sum_product, ← Finset.sum_add_distrib]
  · apply Finset.sum_congr rfl
    intro U hu
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro V hv
    simp only
    rw [pack_apply p ρ hsep c hu hv]
    have hd := padded_disjoint p hsep (face_vertices hu) (face_vertices hv)
    have hsplit {f : FussVtx B → ℚ} :
        (∑ z ∈ padded p U V, f z) = (∑ x ∈ U, f (L x)) + (∑ y ∈ V, f (R y)) := by
      rw [padded, Finset.sum_union hd,
        Finset.sum_image (fun _ _ _ _ h => HXFSPLAux.pad_vertex_injective h),
        Finset.sum_image (fun _ _ _ _ h => HXFSPLAux.pad_vertex_injective h)]
    rw [hsplit]
    congr 1
    · refine Finset.sum_congr rfl fun x hx => ?_
      rw [padded_erase_left p hsep (face_vertices hu) (face_vertices hv) hx]
      split_ifs
      · rw [← mul_assoc, sgn_erase_left p ρ hd hx, mul_assoc]
      · rfl
    · refine Finset.sum_congr rfl fun y hy => ?_
      rw [padded_erase_right p hsep (face_vertices hu) (face_vertices hv) hy]
      split_ifs
      · rw [← mul_assoc, sgn_erase_right p ρ hd hy
          (fun x hx => hrank x (face_vertices hu hx) y (face_vertices hv hy))]
        ring
      · rfl
  · intro a ha b hb e
    have ha' := Finset.mem_product.mp ha
    have hb' := Finset.mem_product.mp hb
    exact Prod.ext_iff.mpr ((padded_eq p hsep (face_vertices ha'.1) (face_vertices hb'.1)
      (face_vertices ha'.2) (face_vertices hb'.2)).mp e)

private theorem bd_pack
    (hK : ∀ T, T ∈ K ↔ ∃ U ∈ K₁, ∃ V ∈ K₂, T = padded p U V)
    (hd₁ : ∀ U ∈ K₁, ∀ x, U.erase x ∈ K₁)
    (hd₂ : ∀ V ∈ K₂, ∀ y, V.erase y ∈ K₂)
    (hrank : ∀ x ∈ faceVertexSet K₁, ∀ y ∈ faceVertexSet K₂, r₁ x ≠ r₂ y)
    (c : MatrixCh) {X : Face₁} {Y : Face₂} (hx : X ∈ K₁) (hy : Y ∈ K₂) :
    bdFc K ρ (pack p ρ K₁ K₂ c) (padded p X Y) =
      sgnJ p ρ X Y * (bdFc K₁ ρ₁ (fun U => c U Y) X +
        (-1 : ℚ) ^ X.card * bdFc K₂ ρ₂ (c X) Y) := by
  have hsep (x) (hx : x ∈ faceVertexSet K₁) (y) (hy : y ∈ faceVertexSet K₂) : L x ≠ R y :=
    fun h => hrank x hx y hy (congrArg r h)
  rw [bd_pack_expand p ρ hK hrank, mul_add]
  congr 1
  · unfold bdFc
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun U hu => ?_
    rw [Finset.sum_eq_single Y, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun x _ => ?_
      simp only [padded_eq p hsep (face_vertices (hd₁ U hu x)) (face_vertices hx)
        (face_vertices hy) (face_vertices hy), and_true]
      split_ifs with h <;> simp [h]
    · intro V hv hv'
      refine Finset.sum_eq_zero fun x _ => ite_eq_right ?_
      rw [padded_eq p hsep (face_vertices (hd₁ U hu x)) (face_vertices hx)
        (face_vertices hv) (face_vertices hy)]
      exact fun h => hv' h.2
    · exact fun h => (h hy).elim
  · unfold bdFc
    rw [Finset.sum_eq_single X]
    · simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun V hv => Finset.sum_congr rfl fun y _ => ?_
      simp only [padded_eq p hsep (face_vertices hx) (face_vertices hx)
        (face_vertices (hd₂ V hv y)) (face_vertices hy), true_and]
      split_ifs with h
      · rw [h]
      · simp
    · intro U hu hu'
      refine Finset.sum_eq_zero fun V hv => Finset.sum_eq_zero fun y _ => ite_eq_right ?_
      rw [padded_eq p hsep (face_vertices hu) (face_vertices hx)
        (face_vertices (hd₂ V hv y)) (face_vertices hy)]
      exact fun h => hu' h.1
    · exact fun h => (h hx).elim

/-- At the top bidegree the two outgoing boundary terms have distinct bidegrees, so
    vanishing of the boundary can be checked in each row and each column. -/
private theorem bd_pack_iff
    {n₁ n₂ : ℕ} {c : MatrixCh}
    (hK : ∀ T, T ∈ K ↔ ∃ U ∈ K₁, ∃ V ∈ K₂, T = padded p U V)
    (hd : ∀ S ∈ K, ∀ x, S.erase x ∈ K)
    (hd₁ : ∀ U ∈ K₁, ∀ x, U.erase x ∈ K₁)
    (hd₂ : ∀ V ∈ K₂, ∀ y, V.erase y ∈ K₂)
    (hrank : ∀ x ∈ faceVertexSet K₁, ∀ y ∈ faceVertexSet K₂, r₁ x ≠ r₂ y)
    (hc : ∀ U V, c U V ≠ 0 → (U ∈ K₁ ∧ U.card = n₁) ∧ (V ∈ K₂ ∧ V.card = n₂)) :
    bdFc K ρ (pack p ρ K₁ K₂ c) = 0 ↔
      (∀ V, bdFc K₁ ρ₁ (fun U => c U V) = 0) ∧ (∀ U, bdFc K₂ ρ₂ (c U) = 0) := by
  constructor
  · intro hz
    constructor
    · intro Y
      funext X
      change bdFc K₁ ρ₁ (fun U => c U Y) X = 0
      by_cases hy : Y ∈ K₂ ∧ Y.card = n₂
      · by_cases hx : X ∈ K₁
        · have hr : bdFc K₂ ρ₂ (c X) Y = 0 := by
            apply bdFc_zero_of_terms
            intro V hv y hy' he
            by_contra hn
            have hcard := (hc X V hn).2.2
            have he' := congrArg Finset.card he
            have hdrop := Finset.card_erase_add_one hy'
            omega
          have he := congrFun hz (padded p X Y)
          rw [bd_pack p ρ hK hd₁ hd₂ hrank c hx hy.1, hr, mul_zero, add_zero] at he
          exact (mul_eq_zero.mp he).resolve_left (sgnJ_ne_zero p ρ X Y)
        · exact bdFc_zero_of_terms fun U hU x _ e => (hx (e ▸ hd₁ U hU x)).elim
      · exact bdFc_zero_of_terms fun U _ _ _ _ => by
          by_contra hn
          exact hy (hc U Y hn).2
    · intro X
      funext Y
      change bdFc K₂ ρ₂ (c X) Y = 0
      by_cases hx : X ∈ K₁ ∧ X.card = n₁
      · by_cases hy : Y ∈ K₂
        · have hl : bdFc K₁ ρ₁ (fun U => c U Y) X = 0 := by
            apply bdFc_zero_of_terms
            intro U hu x hx' he
            by_contra hn
            have hcard := (hc U Y hn).1.2
            have he' := congrArg Finset.card he
            have hdrop := Finset.card_erase_add_one hx'
            omega
          have he := congrFun hz (padded p X Y)
          rw [bd_pack p ρ hK hd₁ hd₂ hrank c hx.1 hy, hl, zero_add] at he
          exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sgnJ_ne_zero p ρ X Y))).resolve_left
            (pow_ne_zero _ (by norm_num))
        · exact bdFc_zero_of_terms fun V hV y _ e => (hy (e ▸ hd₂ V hV y)).elim
      · exact bdFc_zero_of_terms fun V _ _ _ _ => by
          by_contra hn
          exact hx (hc X V hn).1
  · rintro ⟨hl, hr⟩
    funext T
    change bdFc K ρ (pack p ρ K₁ K₂ c) T = 0
    by_cases ht : T ∈ K
    · obtain ⟨X, hx, Y, hy, rfl⟩ := (hK T).mp ht
      rw [bd_pack p ρ hK hd₁ hd₂ hrank c hx hy, hl, hr]
      simp
    · exact bdFc_zero_of_terms fun S hS x _ e => (ht (e ▸ hd S hS x)).elim

private theorem sign_integral (U : Face₁) (V : Face₂) {z : ℚ} (hz : ∃ a : ℤ, z = (a : ℚ)) :
    ∃ a : ℤ, sgnJ p ρ U V * z = (a : ℚ) := by
  obtain ⟨a, rfl⟩ := hz
  refine ⟨(-1 : ℤ) ^ inversions p ρ U V * a, ?_⟩
  push_cast
  rfl

private theorem pack_top {n₁ n₂ : ℕ} {c : MatrixCh}
    (hK : ∀ T, T ∈ K ↔ ∃ U ∈ K₁, ∃ V ∈ K₂, T = padded p U V)
    (hd : ∀ S ∈ K, ∀ x, S.erase x ∈ K)
    (hd₁ : ∀ U ∈ K₁, ∀ x, U.erase x ∈ K₁)
    (hd₂ : ∀ V ∈ K₂, ∀ y, V.erase y ∈ K₂)
    (hrank : ∀ x ∈ faceVertexSet K₁, ∀ y ∈ faceVertexSet K₂, r₁ x ≠ r₂ y)
    (hl : ∀ V, IntTopK K₁ n₁ ρ₁ (fun U => c U V))
    (hr : ∀ U, IntTopK K₂ n₂ ρ₂ (c U)) :
    IntTopK K (n₁ + n₂) ρ (pack p ρ K₁ K₂ c) := by
  have hsep (x) (hx : x ∈ faceVertexSet K₁) (y) (hy : y ∈ faceVertexSet K₂) : L x ≠ R y :=
    fun h => hrank x hx y hy (congrArg r h)
  have hc (U V) (h : c U V ≠ 0) :
      (U ∈ K₁ ∧ U.card = n₁) ∧ (V ∈ K₂ ∧ V.card = n₂) :=
    ⟨(hl V).1 U h, (hr U).1 V h⟩
  refine ⟨?_, (bd_pack_iff p ρ hK hd hd₁ hd₂ hrank hc).mpr
    ⟨fun V => (hl V).2.1, fun U => (hr U).2.1⟩, ?_⟩
  · intro T hT
    have ht : T ∈ K := by
      by_contra ht
      exact hT (pack_outside p ρ hK _ ht)
    refine ⟨ht, ?_⟩
    obtain ⟨U, hu, V, hv, rfl⟩ := (hK T).mp ht
    rw [pack_apply p ρ hsep c hu hv] at hT
    obtain ⟨hU, hV⟩ := hc U V (mul_ne_zero_iff.mp hT).2
    rw [padded_card p hsep (face_vertices hu) (face_vertices hv), hU.2, hV.2]
  · intro T
    by_cases ht : T ∈ K
    · obtain ⟨U, hu, V, hv, rfl⟩ := (hK T).mp ht
      rw [pack_apply p ρ hsep c hu hv]
      exact sign_integral p ρ U V ((hl V).2.2 U)
    · exact ⟨0, by rw [pack_outside p ρ hK c ht, Int.cast_zero]⟩

private theorem unpack_top {n₁ n₂ : ℕ} {z : Face → ℚ}
    (hK : ∀ T, T ∈ K ↔ ∃ U ∈ K₁, ∃ V ∈ K₂, T = padded p U V)
    (hd : ∀ S ∈ K, ∀ x, S.erase x ∈ K)
    (hd₁ : ∀ U ∈ K₁, ∀ x, U.erase x ∈ K₁)
    (hd₂ : ∀ V ∈ K₂, ∀ y, V.erase y ∈ K₂)
    (hrank : ∀ x ∈ faceVertexSet K₁, ∀ y ∈ faceVertexSet K₂, r₁ x ≠ r₂ y)
    (hn₁ : ∀ U ∈ K₁, U.card ≤ n₁) (hn₂ : ∀ V ∈ K₂, V.card ≤ n₂)
    (hz : IntTopK K (n₁ + n₂) ρ z) :
    (∀ V, IntTopK K₁ n₁ ρ₁ (fun U => unpack p ρ K₁ K₂ z U V)) ∧
    (∀ U, IntTopK K₂ n₂ ρ₂ (unpack p ρ K₁ K₂ z U)) := by
  have hsep (x) (hx : x ∈ faceVertexSet K₁) (y) (hy : y ∈ faceVertexSet K₂) : L x ≠ R y :=
    fun h => hrank x hx y hy (congrArg r h)
  have hc (U V) (h : unpack p ρ K₁ K₂ z U V ≠ 0) :
      (U ∈ K₁ ∧ U.card = n₁) ∧ (V ∈ K₂ ∧ V.card = n₂) := by
    unfold unpack at h
    split_ifs at h with hUV
    · obtain ⟨hu, hv⟩ := hUV
      have hcard := (hz.1 _ (mul_ne_zero_iff.mp h).2).2
      rw [padded_card p hsep (face_vertices hu) (face_vertices hv)] at hcard
      have h₁ := hn₁ U hu
      have h₂ := hn₂ V hv
      exact ⟨⟨hu, by omega⟩, ⟨hv, by omega⟩⟩
    · exact (h rfl).elim
  have hi (U V) : ∃ a : ℤ, unpack p ρ K₁ K₂ z U V = (a : ℚ) := by
    unfold unpack
    split_ifs
    · exact sign_integral p ρ U V (hz.2.2 _)
    · exact ⟨0, by simp⟩
  have hz' : bdFc K ρ (pack p ρ K₁ K₂ (unpack p ρ K₁ K₂ z)) = 0 := by
    rw [unpack_recover p ρ hK hsep (fun T h => (hz.1 T h).1)]
    exact hz.2.1
  obtain ⟨hl, hr⟩ := (bd_pack_iff p ρ hK hd hd₁ hd₂ hrank hc).mp hz'
  exact ⟨fun V => ⟨fun U h => (hc U V h).1, hl V, fun U => hi U V⟩,
    fun U => ⟨fun V h => (hc U V h).2, hr U, hi U⟩⟩

end Boundary

section Bases

variable {K₁ : Finset (Finset (FussVtx {b // p b}))}
  {K₂ : Finset (Finset (FussVtx {b // ¬ p b}))} {K : Finset (Finset (FussVtx B))}
  {n₁ n₂ : ℕ} {I J : Type}
  {β₁ : I → Finset (FussVtx {b // p b}) → ℚ}
  {β₂ : J → Finset (FussVtx {b // ¬ p b}) → ℚ}

local notation "ρ₁" => fun a => ρ (padLab p a)
local notation "ρ₂" => fun a => ρ (padLab (fun b => ¬ p b) a)

private theorem sum_extend {I E : Type} [Fintype I] [AddCommMonoid E] [Module ℚ E]
    (s : Finset I) (a : I → ℤ) (b : I → E) :
    (∑ i, ((if i ∈ s then a i else 0 : ℤ) : ℚ) • b i) =
      ∑ i ∈ s, (a i : ℚ) • b i := by
  calc
    _ = ∑ i, if i ∈ s then (a i : ℚ) • b i else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ s <;> simp [hi]
    _ = _ := by
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp

private theorem basis_finite {C I : Type} {D : Finset (Finset (FussVtx C))}
    {n : ℕ} {τ : (C →₀ ℝ) × ℕ → ℕ} {b : I → Finset (FussVtx C) → ℚ}
    (hb : ZBasisK D n τ b) : Finite I := by
  let c (i : I) (S : ↥D) : ℤ := ((hb.1 i).2.2 S).choose
  have hcoe (i : I) (S : ↥D) : ((c i S : ℤ) : ℚ) = b i S := ((hb.1 i).2.2 S).choose_spec.symm
  have hi : LinearIndependent ℤ c := by
    apply linearIndependent_iff'.mpr
    intro s a ha i hi
    apply hb.2.1 s a _ i hi
    funext S
    by_cases hS : S ∈ D
    · have he := congrArg (fun x : ℤ => (x : ℚ)) (congrFun ha ⟨S, hS⟩)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Int.cast_sum, Int.cast_mul, Int.cast_zero, hcoe] at he ⊢
      exact he
    · have hzero (j : I) : b j S = 0 := by
        by_contra h
        exact hS ((hb.1 j).1 S h).1
      simp [Finset.sum_apply, hzero]
  exact hi.finite

private theorem basis_sum {C I : Type} [Fintype I] {D : Finset (Finset (FussVtx C))}
    {n : ℕ} {τ : (C →₀ ℝ) × ℕ → ℕ} {b : I → Finset (FussVtx C) → ℚ}
    (hb : ZBasisK D n τ b) {z} (hz : IntTopK D n τ z) :
    ∃ a : I → ℤ, z = ∑ i, (a i : ℚ) • b i := by
  obtain ⟨s, a, ha⟩ := hb.2.2 z hz
  refine ⟨fun i => if i ∈ s then a i else 0, ?_⟩
  rw [sum_extend s a b, ha]

private theorem bd_integral {C : Type} (D : Finset (Finset (FussVtx C)))
    (τ : (C →₀ ℝ) × ℕ → ℕ) {c : Finset (FussVtx C) → ℚ}
    (hc : ∀ S, ∃ a : ℤ, c S = (a : ℚ)) (T : Finset (FussVtx C)) :
    ∃ d : ℤ, bdFc D τ c T = (d : ℚ) := by
  choose j hj using hc
  refine ⟨∑ S ∈ D, ∑ x ∈ S, if S.erase x = T then
    (-1 : ℤ) ^ (S.filter (fun y => τ (labV y) < τ (labV x))).card * j S else 0, ?_⟩
  unfold bdFc sgnV
  push_cast
  simp only [hj]

private theorem join_indep [Fintype I] [Fintype J]
    (hsep : ∀ x ∈ faceVertexSet K₁, ∀ y ∈ faceVertexSet K₂, L x ≠ R y)
    (h₁ : ZBasisK K₁ n₁ ρ₁ β₁) (h₂ : ZBasisK K₂ n₂ ρ₂ β₂)
    (s : Finset (I × J)) (x : I × J → ℤ)
    (hz : (∑ b ∈ s, (x b : ℚ) • joinChain p ρ K₁ K₂ (β₁ b.1) (β₂ b.2)) = 0) :
    ∀ b ∈ s, x b = 0 := by
  let a (b : I × J) : ℤ := if b ∈ s then x b else 0
  have hz' : (∑ b : I × J, (a b : ℚ) •
      pack p ρ K₁ K₂ (fun U V => β₁ b.1 U * β₂ b.2 V)) = 0 := by
    calc
      _ = ∑ b ∈ s, (a b : ℚ) • pack p ρ K₁ K₂ (fun U V => β₁ b.1 U * β₂ b.2 V) :=
        (Finset.sum_subset (Finset.subset_univ s) (fun b _ hb => by simp [a, hb])).symm
      _ = ∑ b ∈ s, (x b : ℚ) • joinChain p ρ K₁ K₂ (β₁ b.1) (β₂ b.2) := by
        refine Finset.sum_congr rfl fun b hb => ?_
        simp only [a, ite_eq_left hb]
        rfl
      _ = 0 := hz
  have he (U : Face₁) (V : Face₂) :
      (∑ i, ∑ j, (a (i, j) : ℚ) * (β₁ i U * β₂ j V)) = 0 := by
    by_cases hu : U ∈ K₁
    · by_cases hv : V ∈ K₂
      · have hp := congrFun hz' (padded p U V)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          pack_apply p ρ hsep _ hu hv, Fintype.sum_prod_type] at hp
        have fac : sgnJ p ρ U V * (∑ i, ∑ j, (a (i, j) : ℚ) * (β₁ i U * β₂ j V)) = 0 := by
          simp_rw [Finset.mul_sum]
          simpa only [mul_left_comm (sgnJ p ρ U V)] using hp
        exact (mul_eq_zero.mp fac).resolve_left (sgnJ_ne_zero p ρ U V)
      · have hzero (j : J) : β₂ j V = 0 := by
          by_contra hn
          exact hv ((h₂.1 j).1 V hn).1
        simp [hzero]
    · have hzero (i : I) : β₁ i U = 0 := by
        by_contra hn
        exact hu ((h₁.1 i).1 U hn).1
      simp [hzero]
  let b (U : Face₁) (j : J) : ℤ :=
    ∑ i, a (i, j) * ((h₁.1 i).2.2 U).choose
  have hcoe (i : I) (U : Face₁) :
      ((((h₁.1 i).2.2 U).choose : ℤ) : ℚ) = β₁ i U := ((h₁.1 i).2.2 U).choose_spec.symm
  have hb (U : Face₁) (j : J) :
      (b U j : ℚ) = ∑ i, (a (i, j) : ℚ) * β₁ i U := by
    simp only [b, Int.cast_sum, Int.cast_mul, hcoe]
  have hb0 (U : Face₁) (j : J) : b U j = 0 := by
    apply h₂.2.1 Finset.univ (b U) _ j (Finset.mem_univ j)
    funext V
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hb]
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    exact he U V
  intro ij hij
  have ha : a ij = 0 := by
    apply h₁.2.1 Finset.univ (fun i => a (i, ij.2)) _ ij.1 (Finset.mem_univ ij.1)
    funext U
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ← hb]
    simp [hb0]
  simpa [a, hij] using ha

/-- Expand each column in the first basis. The row boundary equations and independence
    of the first basis make each coefficient row a cycle in the second complex. -/
private theorem join_span [Fintype I] [Fintype J]
    (hK : ∀ T, T ∈ K ↔ ∃ U ∈ K₁, ∃ V ∈ K₂, T = padded p U V)
    (hsep : ∀ x ∈ faceVertexSet K₁, ∀ y ∈ faceVertexSet K₂, L x ≠ R y)
    (h₁ : ZBasisK K₁ n₁ ρ₁ β₁) (h₂ : ZBasisK K₂ n₂ ρ₂ β₂)
    {z : Face → ℚ} (hz : ∀ T, z T ≠ 0 → T ∈ K)
    (hl : ∀ V, IntTopK K₁ n₁ ρ₁ (fun U => unpack p ρ K₁ K₂ z U V))
    (hr : ∀ U, IntTopK K₂ n₂ ρ₂ (unpack p ρ K₁ K₂ z U)) :
    ∃ (s : Finset (I × J)) (a : I × J → ℤ),
      z = ∑ b ∈ s, (a b : ℚ) • joinChain p ρ K₁ K₂ (β₁ b.1) (β₂ b.2) := by
  let m := unpack p ρ K₁ K₂ z
  choose a ha using fun V => basis_sum h₁ (hl V)
  let A (i : I) (V : Face₂) : ℚ := (a V i : ℚ)
  have he (U : Face₁) (V : Face₂) : m U V = ∑ i, A i V * β₁ i U := by
    simpa only [m, A, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun (ha V) U
  have he' (U : Face₁) : m U = ∑ i, β₁ i U • A i := by
    funext V
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using he U V
  have hA (i : I) : IntTopK K₂ n₂ ρ₂ (A i) := by
    refine ⟨?_, ?_, fun V => ⟨a V i, rfl⟩⟩
    · intro V hV
      by_contra hn
      have hm : (fun U => m U V) = 0 := by
        funext U
        by_contra h
        exact hn ((hr U).1 V h)
      have ha0 : (∑ i, (a V i : ℚ) • β₁ i) = 0 := (ha V).symm.trans hm
      exact hV (by simp [A, h₁.2.1 Finset.univ (a V) ha0 i (Finset.mem_univ i)])
    · funext T
      choose d hd using fun j : I => bd_integral K₂ ρ₂ (c := A j) (fun V => ⟨a V j, rfl⟩) T
      have hd0 : (∑ j, (d j : ℚ) • β₁ j) = 0 := by
        funext U
        have h := congrFun (hr U).2.1 T
        change bdFc K₂ ρ₂ (m U) T = 0 at h
        rw [he' U, bdFc_sum_smul] at h
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          ← hd, mul_comm] using h
      change bdFc K₂ ρ₂ (A i) T = 0
      rw [hd, h₁.2.1 Finset.univ d hd0 i (Finset.mem_univ i), Int.cast_zero]
  choose b hb using fun i => basis_sum h₂ (hA i)
  refine ⟨Finset.univ, fun ij => b ij.1 ij.2, ?_⟩
  funext T
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change z T = ∑ ij : I × J, (b ij.1 ij.2 : ℚ) *
    pack p ρ K₁ K₂ (fun U V => β₁ ij.1 U * β₂ ij.2 V) T
  by_cases ht : T ∈ K
  · obtain ⟨X, hx, Y, hy, rfl⟩ := (hK T).mp ht
    calc
      z (padded p X Y) = sgnJ p ρ X Y * m X Y :=
        (congrFun (unpack_recover p ρ hK hsep hz) _).symm.trans (pack_apply p ρ hsep m hx hy)
      _ = _ := by
        simp only [Fintype.sum_prod_type, pack_apply p ρ hsep _ hx hy]
        rw [he X Y, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hui := congrFun (hb i) Y
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hui
        rw [hui, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
  · have hz0 : z T = 0 := by by_contra hn; exact ht (hz T hn)
    simp only [hz0, pack_outside p ρ hK _ ht, mul_zero, Finset.sum_const_zero]

private theorem join_basis
    (hK : ∀ T, T ∈ K ↔ ∃ U ∈ K₁, ∃ V ∈ K₂, T = padded p U V)
    (hd : ∀ S ∈ K, ∀ x, S.erase x ∈ K)
    (hd₁ : ∀ U ∈ K₁, ∀ x, U.erase x ∈ K₁)
    (hd₂ : ∀ V ∈ K₂, ∀ y, V.erase y ∈ K₂)
    (hn₁ : ∀ U ∈ K₁, U.card ≤ n₁) (hn₂ : ∀ V ∈ K₂, V.card ≤ n₂)
    (hrank : ∀ x ∈ faceVertexSet K₁, ∀ y ∈ faceVertexSet K₂, r₁ x ≠ r₂ y)
    (h₁ : ZBasisK K₁ n₁ ρ₁ β₁) (h₂ : ZBasisK K₂ n₂ ρ₂ β₂) :
    ZBasisK K (n₁ + n₂) ρ (fun ij : I × J => joinChain p ρ K₁ K₂ (β₁ ij.1) (β₂ ij.2)) := by
  let : Finite I := basis_finite h₁
  let : Finite J := basis_finite h₂
  let : Fintype I := Fintype.ofFinite I
  let : Fintype J := Fintype.ofFinite J
  have hsep (x) (hx : x ∈ faceVertexSet K₁) (y) (hy : y ∈ faceVertexSet K₂) : L x ≠ R y :=
    fun h => hrank x hx y hy (congrArg r h)
  refine ⟨?_, join_indep p ρ hsep h₁ h₂, ?_⟩
  · intro ij
    apply pack_top p ρ hK hd hd₁ hd₂ hrank
    · intro V
      refine ⟨fun U h => (h₁.1 ij.1).1 U (mul_ne_zero_iff.mp h).1, ?_, ?_⟩
      · funext T
        rw [bdFc_mul_right, (h₁.1 ij.1).2.1]
        simp
      · intro U
        obtain ⟨a, ha⟩ := (h₁.1 ij.1).2.2 U
        obtain ⟨b, hb⟩ := (h₂.1 ij.2).2.2 V
        exact ⟨a * b, by simp only [Int.cast_mul, ha, hb]⟩
    · intro U
      refine ⟨fun V h => (h₂.1 ij.2).1 V (mul_ne_zero_iff.mp h).2, ?_, ?_⟩
      · funext T
        rw [bdFc_mul_left, (h₂.1 ij.2).2.1]
        simp
      · intro V
        obtain ⟨a, ha⟩ := (h₁.1 ij.1).2.2 U
        obtain ⟨b, hb⟩ := (h₂.1 ij.2).2.2 V
        exact ⟨a * b, by simp only [Int.cast_mul, ha, hb]⟩
  · intro z hz
    obtain ⟨hl, hr⟩ := unpack_top p ρ hK hd hd₁ hd₂ hrank hn₁ hn₂ hz
    exact join_span p ρ hK hsep h₁ h₂ (fun T h => (hz.1 T h).1) hl hr

end Bases

section Translations

variable {W : Type} [Group W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (hp : Split (M := M) (p := p))

local notation "cs₁" => CoxeterMatrix.toCoxeterSystem (restr M p)
local notation "cs₂" => CoxeterMatrix.toCoxeterSystem (restr M (fun b => ¬ p b))

private theorem padded_translate (w : W) (U : Face₁) (V : Face₂) :
    (padded p U V).image (P1BLK.actVtx cs w) =
      padded p (U.image (P1BLK.actVtx cs₁ (psi cs hp w)))
        (V.image (P1BLK.actVtx cs₂ (psi cs hp.neg w))) := by
  simp only [padded, Finset.image_union, Finset.image_image]
  congr 1
  · exact Finset.image_congr (fun x _ => (pad_act cs hp w x).symm)
  · exact Finset.image_congr (fun y _ => (pad_act cs hp.neg w y).symm)

private theorem sign_translate (w : W) (U : Face₁) (V : Face₂) :
    sgnJ p ρ (U.image (P1BLK.actVtx cs₁ (psi cs hp w)))
        (V.image (P1BLK.actVtx cs₂ (psi cs hp.neg w))) = sgnJ p ρ U V := by
  change (-1 : ℚ) ^ inversions p ρ _ _ = (-1 : ℚ) ^ inversions p ρ U V
  congr 1
  simp only [inversions_left]
  have hi : Function.Injective (P1BLK.actVtx cs₁ (psi cs hp w)) :=
    P1FCP.tk_inj cs₁ (psi cs hp w)
  have hj : Function.Injective (P1BLK.actVtx cs₂ (psi cs hp.neg w)) :=
    P1FCP.tk_inj cs₂ (psi cs hp.neg w)
  rw [Finset.sum_image hi.injOn]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.filter_image, Finset.card_image_of_injective _ hj]
  apply congrArg Finset.card
  exact Finset.filter_congr (fun _ _ => Iff.rfl)

private theorem join_translate (w : W)
    {K₁ : Finset Face₁} {K₂ : Finset Face₂}
    (h₁ : K₁.image (fun U => U.image (P1BLK.actVtx cs₁ (psi cs hp w))) = K₁)
    (h₂ : K₂.image (fun V => V.image (P1BLK.actVtx cs₂ (psi cs hp.neg w))) = K₂)
    (c : Face₁ → ℚ) (d : Face₂ → ℚ) (T : Face) :
    joinChain p ρ K₁ K₂ c d (T.image (P1BLK.actVtx cs w)) =
      joinChain p ρ K₁ K₂ (fun U => c (U.image (P1BLK.actVtx cs₁ (psi cs hp w))))
        (fun V => d (V.image (P1BLK.actVtx cs₂ (psi cs hp.neg w)))) T := by
  change pack p ρ K₁ K₂ (fun U V => c U * d V) (T.image (P1BLK.actVtx cs w)) =
    pack p ρ K₁ K₂ (fun U V => c (U.image (P1BLK.actVtx cs₁ (psi cs hp w))) *
      d (V.image (P1BLK.actVtx cs₂ (psi cs hp.neg w)))) T
  unfold pack
  conv_lhs => rw [← h₁]
  have hi : Function.Injective (fun U : Face₁ => U.image (P1BLK.actVtx cs₁ (psi cs hp w))) :=
    Finset.image_injective (P1FCP.tk_inj cs₁ (psi cs hp w))
  rw [Finset.sum_image hi.injOn]
  refine Finset.sum_congr rfl fun U _ => ?_
  conv_lhs => rw [← h₂]
  have hj : Function.Injective (fun V : Face₂ => V.image (P1BLK.actVtx cs₂ (psi cs hp.neg w))) :=
    Finset.image_injective (P1FCP.tk_inj cs₂ (psi cs hp.neg w))
  rw [Finset.sum_image hj.injOn]
  refine Finset.sum_congr rfl fun V _ => ?_
  have he :
      T.image (P1BLK.actVtx cs w) = padded p
          (U.image (P1BLK.actVtx cs₁ (psi cs hp w))) (V.image (P1BLK.actVtx cs₂ (psi cs hp.neg w))) ↔
        T = padded p U V := by
    rw [← padded_translate p cs hp w U V]
    exact (Finset.image_injective (P1FCP.tk_inj cs w)).eq_iff
  simp only [he, sign_translate p ρ cs hp]

private theorem join_action (w : W)
    {K₁ : Finset Face₁} {K₂ : Finset Face₂}
    (h₁ : ∀ u, K₁.image (fun U => U.image (P1BLK.actVtx cs₁ u)) = K₁)
    (h₂ : ∀ u, K₂.image (fun V => V.image (P1BLK.actVtx cs₂ u)) = K₂)
    (c : Face₁ → ℚ) (d : Face₂ → ℚ) :
    actCh cs w (joinChain p ρ K₁ K₂ c d) =
      joinChain p ρ K₁ K₂ (actCh cs₁ (psi cs hp w) c) (actCh cs₂ (psi cs hp.neg w) d) := by
  funext T
  change joinChain p ρ K₁ K₂ c d (T.image (P1BLK.actVtx cs w⁻¹)) =
    joinChain p ρ K₁ K₂
      (fun U => c (U.image (P1BLK.actVtx cs₁ (psi cs hp w)⁻¹)))
      (fun V => d (V.image (P1BLK.actVtx cs₂ (psi cs hp.neg w)⁻¹))) T
  rw [← map_inv, ← map_inv]
  exact join_translate p ρ cs hp w⁻¹ (h₁ _) (h₂ _) c d T

private theorem join_smul (K₁ : Finset Face₁) (K₂ : Finset Face₂)
    (a b : ℚ) (c : Face₁ → ℚ) (d : Face₂ → ℚ) :
    joinChain p ρ K₁ K₂ (a • c) (b • d) = (a * b) • joinChain p ρ K₁ K₂ c d := by
  funext T
  simp only [joinChain, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun V _ => ?_
  split_ifs <;> ring

end Translations

section Parking

variable {C G : Type} [Fintype C] [DecidableEq C] [Group G] [Finite G] {N : CoxeterMatrix C}
  (sys : CoxeterSystem N G) (χ : Bicolouring sys) (m : ℕ)

private theorem full_bound (hm : 1 ≤ m) (S : Finset (FussVtx C)) (hS : S ∈ cpfL sys χ m) :
    S.card ≤ Fintype.card C := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨Nf, Fc, τ, hiv, _⟩ :=
      (P1T73NP.unitProof_P1T73NP C G N sys χ m hm S hS hne).1
    obtain ⟨i, hi, hsub⟩ := hiv.2 S hS
    exact (Finset.card_le_card hsub).trans_eq (hiv.1 i hi).1

omit [DecidableEq C] in
private theorem full_label {S : Finset (FussVtx C)} (hS : S ∈ cpfL sys χ m)
    {x : FussVtx C} (hx : x ∈ S) : labV x ∈ labelsM sys m := by
  unfold cpfL at hS
  obtain ⟨⟨f, z⟩, hf, rfl⟩ := P1FCP.mem_image_any.mp hS
  have hg := (Finset.mem_product.mp hf).1
  have hf' : f ⊆ labelsM sys m := by
    unfold gammaP at hg
    exact Finset.mem_powerset.mp (P1FCP.mem_filter_any.mp hg).1
  unfold pf at hx
  obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.mp hx
  exact hf' ha

omit [DecidableEq C] in
private theorem lab_ne_zero {a : (C →₀ ℝ) × ℕ} (ha : a ∈ labelsM sys m) : a.1 ≠ 0 := by
  unfold labelsM at ha
  exact aPos_ne_zero sys (Finset.mem_product.mp (P1FCP.mem_filter_any.mp ha).1).1

private theorem full_erase (S : Finset (FussVtx C)) (hS : S ∈ cpfL sys χ m) (x : FussVtx C) :
    S.erase x ∈ cpfL sys χ m :=
  (P1FCP.cpfL_isComplex sys χ m).2 S hS _ (Finset.erase_subset _ _)

private theorem pos_erase (S : Finset (FussVtx C)) (hS : S ∈ P1T51B.cpfPos sys χ m) (x : FussVtx C) :
    S.erase x ∈ P1T51B.cpfPos sys χ m := by
  have h := (HXP1PJNAux.mem_cpfPos_iff_whole sys χ m S).mp hS
  exact (HXP1PJNAux.mem_cpfPos_iff_whole sys χ m _).mpr
    ⟨full_erase sys χ m S h.1 x, fun y hy => h.2 y (Finset.mem_of_mem_erase hy)⟩

omit [Fintype C] [DecidableEq C] [Finite G] in
private theorem translates_of_preserves (K : Finset (Finset (FussVtx C))) (w : G)
    (h : ∀ S ∈ K, S.image (P1BLK.actVtx sys w) ∈ K) :
    K.image (fun S => S.image (P1BLK.actVtx sys w)) = K := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro S hS
    obtain ⟨T, ht, rfl⟩ := Finset.mem_image.mp hS
    exact h T ht
  · have hi : Function.Injective (P1BLK.actVtx sys w) := P1FCP.tk_inj sys w
    exact (Finset.card_image_of_injective K (Finset.image_injective hi)).ge

omit [DecidableEq C] in
private theorem full_translate_mem (w : G) (S : Finset (FussVtx C)) (hS : S ∈ cpfL sys χ m) :
    S.image (P1BLK.actVtx sys w) ∈ cpfL sys χ m := by
  have he : S.image (P1BLK.actVtx sys w) =
      @Finset.image _ _ (FussVtx.linearOrder C).toDecidableEq (P1FCP.tk sys w) S := by
    ext x
    simp only [P1FCP.mem_image_any]
    rfl
  rw [he]
  exact (P1FCP.cpfL_tk sys χ m w S).mp hS

omit [DecidableEq C] in
private theorem full_translates (w : G) :
    (cpfL sys χ m).image (fun S => S.image (P1BLK.actVtx sys w)) = cpfL sys χ m :=
  translates_of_preserves sys _ w (full_translate_mem sys χ m w)

omit [DecidableEq C] in
private theorem pos_translates (w : G) :
    (P1T51B.cpfPos sys χ m).image (fun S => S.image (P1BLK.actVtx sys w)) =
      P1T51B.cpfPos sys χ m := by
  apply translates_of_preserves sys _ w
  intro S hS
  have h := (HXP1PJNAux.mem_cpfPos_iff_whole sys χ m S).mp hS
  refine (HXP1PJNAux.mem_cpfPos_iff_whole sys χ m _).mpr
    ⟨full_translate_mem sys χ m w S h.1, ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  exact h.2 y hy

end Parking

section SplitParking

variable [Fintype B] {W : Type} [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (hp : Split (M := M) (p := p))
  [Finite (restr M p).Group] [Finite (restr M (fun b => ¬ p b)).Group]
  (χ : Bicolouring cs) (m : ℕ)

local notation "cs₁" => CoxeterMatrix.toCoxeterSystem (restr M p)
local notation "cs₂" => CoxeterMatrix.toCoxeterSystem (restr M (fun b => ¬ p b))

omit [DecidableEq B] in
private theorem card_split : Fintype.card {b // p b} + Fintype.card {b // ¬ p b} = Fintype.card B := by
  have h := Fintype.card_subtype_compl p
  have hle := Fintype.card_le_of_injective (Subtype.val : {b // p b} → B) Subtype.val_injective
  omega

omit [Finite (restr M p).Group] [Finite (restr M (fun b => ¬ p b)).Group] in
private theorem cross_rank {K₁ : Finset Face₁} {K₂ : Finset Face₂}
    (hpair : ∀ U ∈ K₁, ∀ V ∈ K₂, padded p U V ∈ cpfL cs χ m)
    (hρ : IsLabOrd cs χ m ρ) :
    ∀ x ∈ faceVertexSet K₁, ∀ y ∈ faceVertexSet K₂, r₁ x ≠ r₂ y := by
  rintro x ⟨U, hu, hx⟩ y ⟨V, hv, hy⟩ e
  have hS := hpair U hu V hv
  have hx' : L x ∈ padded p U V := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
  have hy' : R y ∈ padded p U V := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)
  have hL := full_label cs χ m hS hx'
  have hR := full_label cs χ m hS hy'
  have hab := hρ.1 hL hR e
  exact lab_ne_zero cs m hL (emb_eq_emb_neg (congrArg Prod.fst hab))

private theorem jb_of_faces {K₁ : Finset Face₁} {K₂ : Finset Face₂} {K : Finset Face}
    (hK : ∀ T, T ∈ K ↔ ∃ U ∈ K₁, ∃ V ∈ K₂, T = padded p U V)
    (hd : ∀ S ∈ K, ∀ x, S.erase x ∈ K)
    (hd₁ : ∀ U ∈ K₁, ∀ x, U.erase x ∈ K₁)
    (hd₂ : ∀ V ∈ K₂, ∀ y, V.erase y ∈ K₂)
    (hn₁ : ∀ U ∈ K₁, U.card ≤ Fintype.card {b // p b})
    (hn₂ : ∀ V ∈ K₂, V.card ≤ Fintype.card {b // ¬ p b})
    (hrank : ∀ x ∈ faceVertexSet K₁, ∀ y ∈ faceVertexSet K₂, r₁ x ≠ r₂ y)
    (h₁ : ∀ w, K₁.image (fun U => U.image (P1BLK.actVtx cs₁ w)) = K₁)
    (h₂ : ∀ w, K₂.image (fun V => V.image (P1BLK.actVtx cs₂ w)) = K₂) :
    JB cs p hp ρ K K₁ K₂ := by
  intro I J _ _ a b ha hacta hb hactb
  constructor
  · rw [← card_split p]
    exact join_basis p ρ hK hd hd₁ hd₂ hn₁ hn₂ hrank ha hb
  · intro w ij
    rw [join_action p ρ cs hp w h₁ h₂, hacta, hactb, join_smul, split_length_sign cs hp w]

theorem full_join_basis (hm : 1 ≤ m) (hρ : IsLabOrd cs χ m ρ) :
    JB cs p hp ρ (cpfL cs χ m) (cpfL cs₁ (chiR cs hp χ) m) (cpfL cs₂ (chiR cs hp.neg χ) m) := by
  have hK := padded_mem_iff p (FSPL.unitProof_FSPL.1 B W M cs p hp χ m hm)
  exact jb_of_faces p ρ cs hp hK (full_erase cs χ m)
    (full_erase cs₁ (chiR cs hp χ) m) (full_erase cs₂ (chiR cs hp.neg χ) m)
    (full_bound cs₁ (chiR cs hp χ) m hm) (full_bound cs₂ (chiR cs hp.neg χ) m hm)
    (cross_rank p ρ cs χ m (fun U hu V hv => (hK _).mpr ⟨U, hu, V, hv, rfl⟩) hρ)
    (full_translates cs₁ (chiR cs hp χ) m) (full_translates cs₂ (chiR cs hp.neg χ) m)

theorem positive_join_basis (hm : 1 ≤ m) (hρ : IsLabOrd cs χ m ρ) :
    JB cs p hp ρ (P1T51B.cpfPos cs χ m) (P1T51B.cpfPos cs₁ (chiR cs hp χ) m)
      (P1T51B.cpfPos cs₂ (chiR cs hp.neg χ) m) := by
  have hK := padded_mem_iff p (P1PJN.unitProof_P1PJN.1 B W M cs p hp χ m hm)
  have hsub (S) (hS : S ∈ P1T51B.cpfPos cs χ m) :=
    ((HXP1PJNAux.mem_cpfPos_iff_whole cs χ m S).mp hS).1
  exact jb_of_faces p ρ cs hp hK (pos_erase cs χ m)
    (pos_erase cs₁ (chiR cs hp χ) m) (pos_erase cs₂ (chiR cs hp.neg χ) m)
    (fun U hu => full_bound cs₁ (chiR cs hp χ) m hm U
      ((HXP1PJNAux.mem_cpfPos_iff_whole cs₁ (chiR cs hp χ) m U).mp hu).1)
    (fun V hv => full_bound cs₂ (chiR cs hp.neg χ) m hm V
      ((HXP1PJNAux.mem_cpfPos_iff_whole cs₂ (chiR cs hp.neg χ) m V).mp hv).1)
    (cross_rank p ρ cs χ m (fun U hu V hv => hsub _ ((hK _).mpr ⟨U, hu, V, hv, rfl⟩)) hρ)
    (pos_translates cs₁ (chiR cs hp χ) m) (pos_translates cs₂ (chiR cs hp.neg χ) m)

end SplitParking

end Faces

end

end HXP1RED14SAux

theorem P1RED14S.unitProof_P1RED14S : P1RED14S.UNIT_P1RED14S := by
  refine ⟨HXP1RED14SAux.equivariance, ?_⟩
  intro B W _ _ M _ _ cs p _ hp _ _ χ m hm ρ hρ
  exact ⟨HXP1RED14SAux.full_join_basis p ρ cs hp χ m hm hρ,
    HXP1RED14SAux.positive_join_basis p ρ cs hp χ m hm hρ⟩
