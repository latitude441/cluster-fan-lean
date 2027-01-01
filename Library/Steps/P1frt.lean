/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1frb
public import Library.Steps.P1hom
public import Library.Steps.P1t51brs
public import Library.Steps.P1s84bp

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1FRT

open F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

open Classical in
/-- The orientation sign of a face `S`: the parity of the number of pairs of vertices of `S` that the label order `ρ` puts in one order and the
order `ρ'` of the half-step images `H` of their labels reverses. -/
noncomputable def orientSgn {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ)
    (ρ ρ' : (B →₀ ℝ) × ℕ → ℕ) (S : Finset (FussVtx B)) : ℚ :=
  (-1 : ℚ) ^ ((S ×ˢ S).filter fun p => ρ (P1HOM.labV p.1) < ρ (P1HOM.labV p.2) ∧
    ρ' (P1T51B.H χ m (P1HOM.labV p.2)) < ρ' (P1T51B.H χ m (P1HOM.labV p.1))).card

open Classical in
/-- The induced map on chains: `(Φ_* c)(T) = Σ_{S ∈ cpfPos, Φ S = T} ε(S) c(S)`. -/
noncomputable def pushCh {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ) (Φ : Finset (FussVtx B) → Finset (FussVtx B)) (ε : Finset (FussVtx B) → ℚ)
    (c : Finset (FussVtx B) → ℚ) : Finset (FussVtx B) → ℚ :=
  fun T => ∑ S ∈ P1T51B.cpfPos cs χ m, if Φ S = T then ε S * c S else 0

/-- An integral top cycle of the positive part `cpfPos` of the original frame: an integral chain supported on its faces with `n` vertices, with boundary `0`. -/
def IsIntTopPos {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (c : Finset (FussVtx B) → ℚ) : Prop :=
  (∀ S, ∃ k : ℤ, c S = (k : ℚ)) ∧ (∀ S, c S ≠ 0 → S ∈ P1T51B.cpfPos cs χ m ∧ S.card = Fintype.card B) ∧
    P1HOM.bdCh cs χ m ρ c = 0

/-- An integral top cycle of the positive complex in the exchanged frame. -/
def IsIntTopFam {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ) (ρ' : (B →₀ ℝ) × ℕ → ℕ) (c : Finset (FussVtx B) → ℚ) : Prop :=
  (∀ S, ∃ k : ℤ, c S = (k : ℚ)) ∧ P1HOM.IsTopCyc cs (P1T51B.swapC χ) m ρ' (P1HOM.Fam χ m) c

open Classical in
/-- **The face-level frame transport, positive complex.** -/
def FRAMEFACE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
    ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ' →
      ∃ Φ : Finset (FussVtx B) → Finset (FussVtx B),
        Set.BijOn Φ (↑(P1T51B.cpfPos cs χ m)) (↑(P1S84BP.famFaces cs (P1T51B.swapC χ) m (P1HOM.Fam χ m))) ∧
        (∀ S ∈ P1T51B.cpfPos cs χ m, ∀ T ∈ P1T51B.cpfPos cs χ m, (S ⊆ T ↔ Φ S ⊆ Φ T)) ∧
        (∀ S ∈ P1T51B.cpfPos cs χ m, (Φ S).card = S.card) ∧
        (∀ S ∈ P1T51B.cpfPos cs χ m, ∀ w : W, Φ (S.image (P1BLK.actVtx cs w)) = (Φ S).image (P1BLK.actVtx cs w)) ∧
        (∀ (f : Finset ((B →₀ ℝ) × ℕ)) (z : W), f ∈ gammaP χ m → (∀ a ∈ f, a.1 ∈ positiveRoots cs) →
          Φ (pf χ f z) = pf (P1T51B.swapC χ) (f.image (P1T51B.H χ m)) (z * χ.prod false)) ∧
        Set.BijOn (pushCh cs χ m Φ (orientSgn χ m ρ ρ')) {c | IsIntTopPos cs χ m ρ c} {c | IsIntTopFam cs χ m ρ' c} ∧
        (∀ c, IsIntTopPos cs χ m ρ c → ∀ w : W,
          pushCh cs χ m Φ (orientSgn χ m ρ ρ') (P1HOM.actCh cs w c) = P1HOM.actCh cs w (pushCh cs χ m Φ (orientSgn χ m ρ ρ') c))

/-- the face-level frame transport of the positive complex. -/
def UNIT_P1FRT : Prop := FRAMEFACE

end P1FRT

namespace HXP1FRTAux

open F1 F16 FUSS P1OF P1T51B P1HOM P1FRT Classical
open HXP1T51BAux

attribute [local instance] FUSS.FussVtx.linearOrder

noncomputable section

private def invCount {α : Type*} (r t : α → ℕ) (S : Finset α) : ℕ :=
  ((S ×ˢ S).filter fun p => r p.1 < r p.2 ∧ t p.2 < t p.1).card

private theorem invCount_image {α β : Type*} [DecidableEq β] (r t : β → ℕ)
    (S : Finset α) (g : α → β) (hg : Set.InjOn g (S : Set α)) :
    invCount r t (S.image g) = invCount (r ∘ g) (t ∘ g) S := by
  unfold invCount
  rw [← Finset.prodMap_image_product, Finset.filter_image, Finset.card_image_of_injOn]
  · rfl
  · intro a ha b hb h
    have ha' := Finset.mem_product.mp (Finset.mem_filter.mp ha).1
    have hb' := Finset.mem_product.mp (Finset.mem_filter.mp hb).1
    exact Prod.ext (hg ha'.1 hb'.1 (congrArg Prod.fst h)) (hg ha'.2 hb'.2 (congrArg Prod.snd h))

/-- Deleting a vertex changes the inversion parity by the sum of its two ranks. -/
private theorem inversion_delete {α : Type*} [DecidableEq α] (r t : α → ℕ)
    (S : Finset α) (x : α) (hx : x ∈ S) (hr : Set.InjOn r (S : Set α))
    (ht : Set.InjOn t (S : Set α)) :
    (-1 : ℚ) ^ invCount r t S * (-1) ^ (S.filter fun a => t a < t x).card =
    (-1 : ℚ) ^ (S.filter fun a => r a < r x).card * (-1) ^ invCount r t (S.erase x) := by
  let E := S.erase x
  let w (a b : α) : ℕ := if r a < r b ∧ t b < t a then 1 else 0
  let l (a : α) : ℕ := if r a < r x then 1 else 0
  let l' (a : α) : ℕ := if t a < t x then 1 else 0
  let d (a : α) : ℕ := if r a < r x ∧ t a < t x then 1 else 0
  have splitSum (f : α → ℕ) : (∑ a ∈ S, f a) = (∑ a ∈ E, f a) + f x :=
    (Finset.sum_erase_add S f hx).symm
  have count (U : Finset α) : invCount r t U = ∑ a ∈ U, ∑ b ∈ U, w a b := by
    calc
      _ = ∑ p ∈ U ×ˢ U, w p.1 p.2 := (Finset.sum_boole (R := ℕ) _ _).symm
      _ = _ := Finset.sum_product _ _ _
  have pairs : invCount r t S = invCount r t E + ∑ a ∈ E, (w a x + w x a) := by
    rw [count S, count E]
    calc
      _ = (∑ a ∈ E, ((∑ b ∈ E, w a b) + w a x)) + ((∑ b ∈ E, w x b) + w x x) := by
        rw [splitSum (fun a => ∑ b ∈ S, w a b)]
        simp_rw [splitSum (w _)]
      _ = _ := by simp only [Finset.sum_add_distrib, show w x x = 0 by simp [w], add_zero, add_assoc]
  have leftCount : (S.filter fun a => r a < r x).card = ∑ a ∈ E, l a := by
    have h : (∑ a ∈ S, l a) = (S.filter fun a => r a < r x).card :=
      Finset.sum_boole (R := ℕ) _ _
    rw [splitSum, show l x = 0 by simp [l], add_zero] at h
    exact h.symm
  have rightCount : (S.filter fun a => t a < t x).card = ∑ a ∈ E, l' a := by
    have h : (∑ a ∈ S, l' a) = (S.filter fun a => t a < t x).card :=
      Finset.sum_boole (R := ℕ) _ _
    rw [splitSum, show l' x = 0 by simp [l'], add_zero] at h
    exact h.symm
  have counts : (∑ a ∈ E, (w a x + w x a)) + 2 * (∑ a ∈ E, d a) =
      (∑ a ∈ E, l a) + (∑ a ∈ E, l' a) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    have hax := Finset.mem_erase.mp ha
    have nr : r a ≠ r x := fun h => hax.1 (hr hax.2 hx h)
    have nt : t a ≠ t x := fun h => hax.1 (ht hax.2 hx h)
    have er : r x < r a ↔ ¬ r a < r x := by omega
    have et : t x < t a ↔ ¬ t a < t x := by omega
    by_cases ar : r a < r x <;> by_cases at' : t a < t x <;>
      simp [w, l, l', d, er, et, ar, at']
  have parity : (invCount r t S + (S.filter fun a => t a < t x).card) % 2 =
      ((S.filter fun a => r a < r x).card + invCount r t (S.erase x)) % 2 := by
    rw [leftCount, rightCount, pairs]
    change (_ + _) % 2 = (_ + invCount r t E) % 2
    omega
  have powMod (n : ℕ) : (-1 : ℚ) ^ n = (-1) ^ (n % 2) := by
    conv_lhs => rw [← Nat.mod_add_div n 2]
    norm_num [pow_add, pow_mul]
  rw [← pow_add, ← pow_add, powMod (_ + _), powMod (_ + _)]
  exact congrArg (fun n : ℕ => (-1 : ℚ) ^ n) parity

section Frames

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ)

local notation "Label" => (B →₀ ℝ) × ℕ
local notation "Vertex" => FussVtx B
local notation "Face" => Finset (FussVtx B)
local notation "Chain" => Finset (FussVtx B) → ℚ
local notation "κ" => swapC χ
local notation "k" => χ.prod false
local notation "σ" => CoxeterSystem.geometricRepresentation cs
local notation "Δ" => cpfPos cs χ m
local notation "Δ'" => P1S84BP.famFaces cs κ m (Fam χ m)

/-- Choose the point sign by comparing the two label vectors in a common frame. -/
private def signedPoint (a : Label) (y : B →₀ ℝ) : B →₀ ℝ :=
  if lamL κ (H χ m a) = σ k (lamL χ a) then y else -y

private def frameVertex (x : Vertex) : Vertex :=
  ⟨(H χ m (labV x)).1, (H χ m (labV x)).2, signedPoint χ m (labV x) x.pt⟩

local notation "g" => frameVertex χ m
local notation "Φ" => Finset.image g

private theorem vertex_formula {a : Label} (ha : a.1 ∈ positiveRoots cs) (z : W) :
    g (P1FCP.vtxL cs χ z a) = P1FCP.vtxL cs κ (z * k) (H χ m a) := by
  classical
  have undo (y : B →₀ ℝ) : σ (z * k) (σ k y) = σ z y := by
    rw [← Glue.geometricRepresentation_mul_apply, mul_assoc, Half.prod_mul_self, mul_one]
  change FussVtx.mk (H χ m a).1 (H χ m a).2 (signedPoint χ m a (σ z (lamL χ a))) =
    FussVtx.mk (H χ m a).1 (H χ m a).2 (σ (z * k) (lamL κ (H χ m a)))
  congr 1
  unfold signedPoint
  split
  · rename_i h
    rw [h, undo]
  · rename_i h
    rw [(positive_halfStep χ (m := m) ha).resolve_left h, map_neg, undo]

private theorem face_formula [DecidableEq B] (f : Finset Label) (z : W) (hp : ∀ a ∈ f, a.1 ∈ positiveRoots cs) :
    Φ (pf χ f z) = pf κ (f.image (H χ m)) (z * k) := by
  change (f.image (P1FCP.vtxL cs χ z)).image g =
    (f.image (H χ m)).image (P1FCP.vtxL cs κ (z * k))
  rw [Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun a ha => vertex_formula χ m (hp a ha) z

private theorem frameVertex_inj (hm : 1 ≤ m) {x y : Vertex}
    (hx : labV x ∈ labelsM cs m) (hy : labV y ∈ labelsM cs m) (h : g x = g y) : x = y := by
  have hl : labV x = labV y := halfStep_injOn χ hm hx hy (congrArg labV h)
  have hp := congrArg FussVtx.pt h
  change signedPoint χ m (labV x) x.pt = signedPoint χ m (labV y) y.pt at hp
  rw [← hl] at hp
  have hp' : x.pt = y.pt := by
    unfold signedPoint at hp
    split at hp <;> simpa only [neg_inj] using hp
  cases x
  cases y
  simp_all only [labV, Prod.mk.injEq]

omit [Fintype B] [Finite W] in
private theorem rank_on_pf {f : Finset Label} (z : W) {r : Label → ℕ}
    (hr : Set.InjOn r (f : Set Label)) : Set.InjOn (fun x => r (labV x)) (pf χ f z : Set Vertex) := by
  intro x hx y hy e
  change x ∈ pf χ f z at hx
  change y ∈ pf χ f z at hy
  obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.mp hx
  obtain ⟨b, hb, rfl⟩ := P1FCP.mem_image_any.mp hy
  exact congrArg (P1FCP.vtxL cs χ z) (hr ha hb e)

private theorem labels_of_source {S : Face} (hS : S ∈ Δ) {x : Vertex} (hx : x ∈ S) :
    labV x ∈ labelsM cs m := by
  obtain ⟨f, z, hf, _, rfl⟩ := (mem_cpfPos_iff χ).1 hS
  obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.mp hx
  exact ((face_iff χ).1 hf).1 ha

private theorem source_vertex_inj (hm : 1 ≤ m) {S : Face} (hS : S ∈ Δ) :
    Set.InjOn g (S : Set Vertex) :=
  fun _ ha _ hb e => frameVertex_inj χ m hm (labels_of_source χ m hS ha) (labels_of_source χ m hS hb) e

private theorem source_in_full : Δ ⊆ cpfL cs χ m := by
  intro S hS
  obtain ⟨f, z, hf, _, rfl⟩ := (mem_cpfPos_iff χ).1 hS
  simp only [cpfL, P1FCP.mem_image_any, Finset.mem_product, P1FCP.mem_univ_any, and_true]
  exact ⟨(f, z), hf, rfl⟩

private theorem source_closed {S T : Face} (hS : S ∈ Δ) (hT : T ⊆ S) : T ∈ Δ := by
  obtain ⟨f, z, hf, hp, rfl⟩ := (mem_cpfPos_iff χ).1 hS
  obtain ⟨f', hf', rfl⟩ := P1FCP.sub_pf χ f z T hT
  exact (mem_cpfPos_iff χ).2 ⟨f', z, P1FCP.gammaP_sub χ m hf hf', fun a ha => hp a (hf' ha), rfl⟩

private theorem face_subset_iff (hm : 1 ≤ m) {S T : Face} (hS : S ∈ Δ) (hT : T ∈ Δ) :
    S ⊆ T ↔ Φ S ⊆ Φ T := by
  refine ⟨Finset.image_subset_image, ?_⟩
  intro h x hx
  obtain ⟨y, hy, eq⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem g hx))
  exact frameVertex_inj χ m hm (labels_of_source χ m hT hy) (labels_of_source χ m hS hx) eq ▸ hy

private theorem frame_erase (hm : 1 ≤ m) {S : Face} (hS : S ∈ Δ) {x : Vertex} (hx : x ∈ S) :
    Φ (S.erase x) = (Φ S).erase (g x) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨a, ⟨han, ha⟩, rfl⟩
    exact ⟨fun eq => han (frameVertex_inj χ m hm (labels_of_source χ m hS ha)
      (labels_of_source χ m hS hx) eq), a, ha, rfl⟩
  · rintro ⟨hne, a, ha, rfl⟩
    exact ⟨a, ⟨fun eq => hne (congrArg g eq), ha⟩, rfl⟩

private theorem family_cluster [DecidableEq B] (hm : 1 ≤ m) {C' : Finset Label}
    (hC' : Fam χ m C') : IsCl κ m C' := by
  obtain ⟨C, ⟨hC, _⟩, rfl⟩ := hC'
  have h := (halfStep_cluster_iff χ hm (P1MIN3.cl_sub_labels hC)).2 hC
  convert h using 2

private theorem target_facet [DecidableEq B] (hm : 1 ≤ m) (T : Face) :
    (T ∈ Δ' ∧ T.card = Fintype.card B) ↔ ∃ C z, Fam χ m C ∧ T = pf κ C z := by
  constructor
  · rintro ⟨hT, hn⟩
    obtain ⟨f, C, z, hC, hf, rfl⟩ := (P1FCP.mem_filter_any.mp hT).2
    have hsub := (P1FCP.pf_sub_iff κ f C z).2 hf
    have hcard := (P1FCP.pf_card κ C z).trans (family_cluster χ m hm hC).2
    exact ⟨C, z, hC, Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hn])⟩
  · rintro ⟨C, z, hC, rfl⟩
    have hc := family_cluster χ m hm hC
    refine ⟨P1FCP.mem_filter_any.mpr ⟨?_, C, C, z, hC, Finset.Subset.rfl, rfl⟩,
      (P1FCP.pf_card κ C z).trans hc.2⟩
    simp only [cpfL, P1FCP.mem_image_any, Finset.mem_product, P1FCP.mem_univ_any, and_true]
    exact ⟨(C, z), hc.1, rfl⟩

set_option maxHeartbeats 800000 in
private theorem face_bij [DecidableEq B] (hirr : IsIrreducible M) (hm : 1 ≤ m)
    {ρ' : Label → ℕ} (hρ' : IsLabOrd cs κ m ρ') :
    Set.BijOn Φ (Δ : Set Face) (Δ' : Set Face) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨f, z, hf, hp, rfl⟩ := (mem_cpfPos_iff χ).1 hS
    obtain ⟨C, hc, hcpos, hfc, _⟩ := firstPositiveLift χ hirr hm hρ' hf hp
    let F := f.image (H χ m)
    let C' := C.image (H χ m)
    have hf' := (halfStep_face_iff χ hm ((face_iff χ).1 hf).1).2 hf
    have hmem : pf κ F (z * k) ∈ cpfL cs κ m := by
      simp only [cpfL, P1FCP.mem_image_any, Finset.mem_product, P1FCP.mem_univ_any, and_true]
      exact ⟨(F, z * k), hf', rfl⟩
    have hFam : Fam χ m C' := ⟨C, ⟨hc, hcpos⟩, by ext a; simp only [C', P1FCP.mem_image_any]⟩
    have hsub : F ⊆ C' := Finset.image_subset_image hfc
    have htarget : pf κ F (z * k) ∈ Δ' :=
      P1FCP.mem_filter_any.mpr ⟨hmem, F, C', z * k, hFam, hsub, rfl⟩
    change Φ (pf χ f z) ∈ Δ'
    rwa [face_formula χ m f z hp]
  · intro S hS T hT e
    exact Finset.Subset.antisymm ((face_subset_iff χ m hm hS hT).2 (le_of_eq e))
      ((face_subset_iff χ m hm hT hS).2 (le_of_eq e.symm))
  · intro T hT
    obtain ⟨f', C', z, hC', hf', rfl⟩ := (P1FCP.mem_filter_any.mp hT).2
    obtain ⟨C, ⟨hc, hpos⟩, rfl⟩ := hC'
    let f := C.filter fun a => H χ m a ∈ f'
    have hfc : f ⊆ C := Finset.filter_subset _ _
    have hp : ∀ a ∈ f, a.1 ∈ positiveRoots cs := fun a ha => hpos a (hfc ha)
    have hi : f.image (H χ m) = f' := by
      ext a
      constructor
      · intro ha
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
        exact (Finset.mem_filter.mp hb).2
      · intro ha
        obtain ⟨b, hb, rfl⟩ := P1FCP.mem_image_any.mp (hf' ha)
        exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, ha⟩, rfl⟩
    refine ⟨pf χ f (z * k), (mem_cpfPos_iff χ).2 ⟨f, z * k, P1FCP.gammaP_sub χ m hc.1 hfc, hp, rfl⟩, ?_⟩
    rw [face_formula χ m f (z * k) hp, hi, mul_assoc, Half.prod_mul_self, mul_one]

private theorem vertex_sign_delete (hm : 1 ≤ m) {ρ ρ' : Label → ℕ}
    (hρ : IsLabOrd cs χ m ρ) (hρ' : IsLabOrd cs κ m ρ')
    {S : Face} (hS : S ∈ Δ) {x : Vertex} (hx : x ∈ S) :
    orientSgn χ m ρ ρ' S * sgnV ρ' (Φ S) (g x) =
      sgnV ρ S x * orientSgn χ m ρ ρ' (S.erase x) := by
  let r (y : Vertex) := ρ (labV y)
  let t (y : Vertex) := ρ' (H χ m (labV y))
  have hr : Set.InjOn r (S : Set Vertex) := by
    obtain ⟨f, z, hf, _, rfl⟩ := (mem_cpfPos_iff χ).1 hS
    have hfl := ((face_iff χ).1 hf).1
    exact rank_on_pf χ z (fun _ ha _ hb e => hρ.1 (hfl ha) (hfl hb) e)
  have ht : Set.InjOn t (S : Set Vertex) := by
    obtain ⟨f, z, hf, _, rfl⟩ := (mem_cpfPos_iff χ).1 hS
    have hfl := ((face_iff χ).1 hf).1
    refine rank_on_pf χ z (r := fun a => ρ' (H χ m a))
      (fun a ha b hb e => halfStep_injOn χ hm (hfl ha) (hfl hb) ?_)
    exact hρ'.1 (Half.halfStep_mem_labels χ m hm a (hfl ha))
      (Half.halfStep_mem_labels χ m hm b (hfl hb)) e
  have hsgn : sgnV ρ' (Φ S) (g x) = (-1 : ℚ) ^ (S.filter fun y => t y < t x).card := by
    unfold sgnV
    rw [Finset.filter_image, Finset.card_image_of_injOn]
    · rfl
    · exact (source_vertex_inj χ m hm hS).mono (fun _ ha => (Finset.mem_filter.mp ha).1)
  rw [hsgn]
  exact inversion_delete r t S x hx hr ht

omit [Finite W] in
private theorem frame_act (w : W) (S : Face) :
    Φ (S.image (P1BLK.actVtx cs w)) = (Φ S).image (P1BLK.actVtx cs w) := by
  rw [Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro x _
  change FussVtx.mk (H χ m (labV x)).1 (H χ m (labV x)).2 (signedPoint χ m (labV x) (σ w x.pt)) =
    FussVtx.mk (H χ m (labV x)).1 (H χ m (labV x)).2 (σ w (signedPoint χ m (labV x) x.pt))
  congr 1
  unfold signedPoint
  split <;> simp only [map_neg]

private theorem source_act (w : W) {S : Face} (hS : S ∈ Δ) : S.image (P1BLK.actVtx cs w) ∈ Δ := by
  obtain ⟨f, z, hf, hp, rfl⟩ := (mem_cpfPos_iff χ).1 hS
  have e : (pf χ f z).image (P1BLK.actVtx cs w) = pf χ f (w * z) := (P1FCP.pf_mul cs χ f w z).symm
  rw [e]
  exact (mem_cpfPos_iff χ).2 ⟨f, w * z, hf, hp, rfl⟩

omit [Fintype B] [Finite W] in
private theorem action_inverse (w : W) (S : Face) :
    (S.image (P1BLK.actVtx cs w)).image (P1BLK.actVtx cs w⁻¹) = S := by
  rw [Finset.image_image]
  calc
    _ = S.image id := by
      apply Finset.image_congr
      intro v _
      change FussVtx.mk v.root v.colour (σ w⁻¹ (σ w v.pt)) = v
      rw [Glue.geometricRepresentation_inv_apply_apply]
    _ = S := Finset.image_id

omit [Finite W] in
private theorem sign_act (ρ ρ' : Label → ℕ) (w : W) (S : Face) :
    orientSgn χ m ρ ρ' (S.image (P1BLK.actVtx cs w)) = orientSgn χ m ρ ρ' S := by
  let r (v : Vertex) := ρ (labV v)
  let t (v : Vertex) := ρ' (H χ m (labV v))
  change (-1 : ℚ) ^ invCount r t (S.image (P1BLK.actVtx cs w)) = (-1) ^ invCount r t S
  rw [invCount_image r t S (P1BLK.actVtx cs w) (P1FCP.tk_inj cs w).injOn]
  rfl

section Chains

local notation "ε[" r "," t "]" => orientSgn χ m r t
local notation "pushFrame[" r "," t "]" => pushCh cs χ m Φ (orientSgn χ m r t)

private theorem target_erase (hm : 1 ≤ m) (hb : Set.BijOn Φ (Δ : Set Face) (Δ' : Set Face))
    {S : Face} (hS : S ∈ Δ') {x : Vertex} (hx : x ∈ S) : S.erase x ∈ Δ' := by
  obtain ⟨T, hT, rfl⟩ := hb.surjOn hS
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  rw [← frame_erase χ m hm hT ha]
  exact hb.mapsTo (source_closed χ m hT (Finset.erase_subset a T))

omit [Finite W] in
private theorem frame_sign_square (ρ ρ' : Label → ℕ) (S : Face) : ε[ρ, ρ'] S * ε[ρ, ρ'] S = 1 := by
  norm_num [orientSgn, ← mul_pow]

omit [Finite W] in
private theorem frame_sign_integral (ρ ρ' : Label → ℕ) (S : Face) (q : ℚ) (hq : ∃ i : ℤ, q = (i : ℚ)) :
    ∃ i : ℤ, ε[ρ, ρ'] S * q = (i : ℚ) := by
  obtain ⟨i, rfl⟩ := hq
  refine ⟨(-1 : ℤ) ^ invCount (fun x => ρ (labV x)) (fun x => ρ' (H χ m (labV x))) S * i, ?_⟩
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, invCount, orientSgn]

private theorem push_at (ρ ρ' : Label → ℕ) (hb : Set.BijOn Φ (Δ : Set Face) (Δ' : Set Face))
    (c : Chain) {S : Face} (hS : S ∈ Δ) : pushFrame[ρ, ρ'] c (Φ S) = ε[ρ, ρ'] S * c S := by
  unfold pushCh
  rw [Finset.sum_eq_single_of_mem S hS]
  · simp
  · intro U hU hne
    exact ite_eq_right fun e => hne (hb.injOn hU hS e)

private theorem push_off (ρ ρ' : Label → ℕ) (hb : Set.BijOn Φ (Δ : Set Face) (Δ' : Set Face))
    (c : Chain) {T : Face} (hT : T ∉ Δ') : pushFrame[ρ, ρ'] c T = 0 := by
  unfold pushCh
  apply Finset.sum_eq_zero
  intro S hS
  have hne : Φ S ≠ T := fun e => hT (e ▸ hb.mapsTo hS)
  exact ite_eq_right hne

private theorem push_zero (ρ ρ' : Label → ℕ) : pushFrame[ρ, ρ'] 0 = 0 := by
  funext T
  unfold pushCh
  exact Finset.sum_eq_zero fun _ _ => by simp

private theorem push_inj_supported (ρ ρ' : Label → ℕ) (hb : Set.BijOn Φ (Δ : Set Face) (Δ' : Set Face))
    {c d : Chain} (hc : ∀ S, c S ≠ 0 → S ∈ Δ) (hd : ∀ S, d S ≠ 0 → S ∈ Δ)
    (e : pushFrame[ρ, ρ'] c = pushFrame[ρ, ρ'] d) : c = d := by
  funext S
  by_cases hS : S ∈ Δ
  · have h := congrFun e (Φ S)
    rw [push_at χ m ρ ρ' hb c hS, push_at χ m ρ ρ' hb d hS] at h
    simpa only [← mul_assoc, frame_sign_square χ m ρ ρ', one_mul] using
      congrArg (fun a : ℚ => ε[ρ, ρ'] S * a) h
  · rw [not_ne_iff.mp (mt (hc S) hS), not_ne_iff.mp (mt (hd S) hS)]

private theorem boundary_sum_on (χ₀ : Bicolouring cs) (r : Label → ℕ)
    (D : Finset Face) (hD : D ⊆ cpfL cs χ₀ m) (c : Chain) (hc : ∀ S, c S ≠ 0 → S ∈ D) (T : Face) :
    bdCh cs χ₀ m r c T = ∑ S ∈ D, ∑ x ∈ S, if S.erase x = T then sgnV r S x * c S else 0 := by
  let term (S : Face) : ℚ := ∑ x ∈ S, if S.erase x = T then sgnV r S x * c S else 0
  change bdCh cs χ₀ m r c T = ∑ S ∈ D, term S
  calc
    _ = ∑ S ∈ cpfL cs χ₀ m, term S := by
      unfold bdCh
      apply Finset.sum_congr rfl
      intro S _
      apply Finset.sum_congr rfl
      intro x _
      congr 1
      apply congrArg (fun U : Face => U = T)
      ext y
      simp only [Finset.mem_erase]
    _ = _ := by
      symm
      refine Finset.sum_subset hD (fun S _ hn => ?_)
      simp [term, not_ne_iff.mp (mt (hc S) hn)]

private theorem boundary_support (χ₀ : Bicolouring cs) (r : Label → ℕ)
    (D : Finset Face) (hD : D ⊆ cpfL cs χ₀ m) (hclosed : ∀ S ∈ D, ∀ x ∈ S, S.erase x ∈ D)
    (c : Chain) (hc : ∀ S, c S ≠ 0 → S ∈ D) (T : Face) (h : bdCh cs χ₀ m r c T ≠ 0) : T ∈ D := by
  by_contra hn
  apply h
  rw [boundary_sum_on m χ₀ r D hD c hc]
  refine Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun x hx => ?_
  have hne : S.erase x ≠ T := fun eq => hn (eq ▸ hclosed S hS x hx)
  exact ite_eq_right hne

set_option maxHeartbeats 800000 in
private theorem boundary_at_image (ρ ρ' : Label → ℕ) (hm : 1 ≤ m)
    (hρ : IsLabOrd cs χ m ρ) (hρ' : IsLabOrd cs κ m ρ')
    (hb : Set.BijOn Φ (Δ : Set Face) (Δ' : Set Face))
    (c : Chain) (hc : ∀ S, c S ≠ 0 → S ∈ Δ) {T : Face} (hT : T ∈ Δ) :
    bdCh cs κ m ρ' (pushFrame[ρ, ρ'] c) (Φ T) = ε[ρ, ρ'] T * bdCh cs χ m ρ c T := by
  have hc' : ∀ S, pushFrame[ρ, ρ'] c S ≠ 0 → S ∈ Δ' :=
    fun S h => by_contra fun hn => h (push_off χ m ρ ρ' hb c hn)
  rw [boundary_sum_on m κ ρ' Δ' (Finset.filter_subset _ _) _ hc',
    boundary_sum_on m χ ρ Δ (source_in_full χ m) c hc]
  let term (U : Face) := ∑ y ∈ U, if U.erase y = Φ T then sgnV ρ' U y * pushFrame[ρ, ρ'] c U else 0
  change (∑ U ∈ Δ', term U) = _
  calc
    _ = ∑ S ∈ Δ, term (Φ S) :=
      (Finset.sum_nbij Φ hb.mapsTo hb.injOn hb.surjOn (fun _ _ => rfl)).symm
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S hS
      dsimp only [term]
      rw [Finset.sum_image (source_vertex_inj χ m hm hS), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      rw [← frame_erase χ m hm hS hx]
      have hErase : S.erase x ∈ Δ := source_closed χ m hS (Finset.erase_subset x S)
      have he : Φ (S.erase x) = Φ T ↔ S.erase x = T :=
        ⟨hb.injOn hErase hT, congrArg Φ⟩
      by_cases eq : S.erase x = T
      · rw [ite_eq_left (he.2 eq), ite_eq_left eq, push_at χ m ρ ρ' hb c hS, ← eq]
        calc
          _ = (ε[ρ, ρ'] S * sgnV ρ' (Φ S) (g x)) * c S := by ring
          _ = _ := by rw [vertex_sign_delete χ m hm hρ hρ' hS hx]; ring
      · rw [ite_eq_right (mt he.1 eq), ite_eq_right eq, mul_zero]

private theorem boundary_push (ρ ρ' : Label → ℕ) (hm : 1 ≤ m)
    (hρ : IsLabOrd cs χ m ρ) (hρ' : IsLabOrd cs κ m ρ')
    (hb : Set.BijOn Φ (Δ : Set Face) (Δ' : Set Face)) (c : Chain) (hc : ∀ S, c S ≠ 0 → S ∈ Δ) :
    bdCh cs κ m ρ' (pushFrame[ρ, ρ'] c) = pushFrame[ρ, ρ'] (bdCh cs χ m ρ c) := by
  funext T
  by_cases hT : T ∈ Δ'
  · obtain ⟨S, hS, rfl⟩ := hb.surjOn hT
    rw [push_at χ m ρ ρ' hb _ hS, boundary_at_image χ m ρ ρ' hm hρ hρ' hb c hc hS]
  · rw [push_off χ m ρ ρ' hb _ hT]
    by_contra hn
    exact hT (boundary_support m κ ρ' Δ' (Finset.filter_subset _ _)
      (fun _ hS _ hx => target_erase χ m hm hb hS hx) (pushFrame[ρ, ρ'] c)
      (fun _ h => by_contra fun hs => h (push_off χ m ρ ρ' hb c hs)) T hn)

private theorem source_size (hm : 1 ≤ m) {S : Face} (hS : S ∈ Δ) : (Φ S).card = S.card :=
  Finset.card_image_of_injOn (source_vertex_inj χ m hm hS)

set_option maxHeartbeats 800000 in
private theorem top_cycles [DecidableEq B] (ρ ρ' : Label → ℕ) (hm : 1 ≤ m) (hρ : IsLabOrd cs χ m ρ)
    (hρ' : IsLabOrd cs κ m ρ') (hb : Set.BijOn Φ (Δ : Set Face) (Δ' : Set Face)) :
    Set.BijOn pushFrame[ρ, ρ'] {c | IsIntTopPos cs χ m ρ c} {c | IsIntTopFam cs χ m ρ' c} := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    have hc' : IsIntTopPos cs χ m ρ c := hc
    have hsupp : ∀ S, c S ≠ 0 → S ∈ Δ := fun S h => (hc'.2.1 S h).1
    refine ⟨?_, ?_, ?_⟩
    · intro T
      by_cases hT : T ∈ Δ'
      · obtain ⟨S, hS, rfl⟩ := hb.surjOn hT
        rw [push_at χ m ρ ρ' hb c hS]
        exact frame_sign_integral χ m ρ ρ' S (c S) (hc'.1 S)
      · exact ⟨0, by simpa using push_off χ m ρ ρ' hb c hT⟩
    · intro T h
      have hT : T ∈ Δ' := by_contra fun hn => h (push_off χ m ρ ρ' hb c hn)
      obtain ⟨S, hS, rfl⟩ := hb.surjOn hT
      have hn : c S ≠ 0 := fun e => h (by rw [push_at χ m ρ ρ' hb c hS, e, mul_zero])
      exact (target_facet χ m hm (Φ S)).1 ⟨hT, (source_size χ m hm hS).trans (hc'.2.1 S hn).2⟩
    · rw [boundary_push χ m ρ ρ' hm hρ hρ' hb c hsupp, hc'.2.2, push_zero χ m ρ ρ']
  · intro c hc d hd h
    have hc' : IsIntTopPos cs χ m ρ c := hc
    have hd' : IsIntTopPos cs χ m ρ d := hd
    exact push_inj_supported χ m ρ ρ' hb (fun S hS => (hc'.2.1 S hS).1)
      (fun S hS => (hd'.2.1 S hS).1) h
  · intro d hd
    have hd' : IsIntTopFam cs χ m ρ' d := hd
    -- The inverse reads the target coefficient and multiplies by the same sign.
    let c : Chain := fun S => if S ∈ Δ then ε[ρ, ρ'] S * d (Φ S) else 0
    have hsupp (S : Face) (h : c S ≠ 0) : S ∈ Δ ∧ S.card = Fintype.card B := by
      have hS : S ∈ Δ := by_contra fun hn => h (ite_eq_right hn)
      have hdS : d (Φ S) ≠ 0 := fun e => h (by simp [c, hS, e])
      have hsize := ((target_facet χ m hm (Φ S)).2 (hd'.2.1 _ hdS)).2
      exact ⟨hS, (source_size χ m hm hS).symm.trans hsize⟩
    have he : pushFrame[ρ, ρ'] c = d := by
      funext T
      by_cases hT : T ∈ Δ'
      · obtain ⟨S, hS, rfl⟩ := hb.surjOn hT
        have hS' : S ∈ Δ := hS
        have hcS : c S = ε[ρ, ρ'] S * d (Φ S) := ite_eq_left hS'
        rw [push_at χ m ρ ρ' hb c hS', hcS, ← mul_assoc, frame_sign_square χ m ρ ρ', one_mul]
      · rw [push_off χ m ρ ρ' hb c hT]
        exact (not_ne_iff.mp (mt (fun h => ((target_facet χ m hm T).2 (hd'.2.1 T h)).1) hT)).symm
    refine ⟨c, ⟨?_, hsupp, ?_⟩, he⟩
    · intro S
      by_cases hS : S ∈ Δ
      · change ∃ i : ℤ, (if S ∈ Δ then ε[ρ, ρ'] S * d (Φ S) else 0) = (i : ℚ)
        rw [ite_eq_left hS]
        exact frame_sign_integral χ m ρ ρ' S (d (Φ S)) (hd'.1 _)
      · exact ⟨0, by simp [c, hS]⟩
    · have hc : ∀ S, c S ≠ 0 → S ∈ Δ := fun S h => (hsupp S h).1
      have hbd : pushFrame[ρ, ρ'] (bdCh cs χ m ρ c) = pushFrame[ρ, ρ'] 0 := by
        rw [← boundary_push χ m ρ ρ' hm hρ hρ' hb c hc, he, hd'.2.2, push_zero χ m ρ ρ']
      exact push_inj_supported χ m ρ ρ' hb
        (boundary_support m χ ρ Δ (source_in_full χ m)
          (fun S hS x _ => source_closed χ m hS (Finset.erase_subset x S)) c hc)
        (by simp) hbd

private theorem push_act (ρ ρ' : Label → ℕ) (hb : Set.BijOn Φ (Δ : Set Face) (Δ' : Set Face))
    (c : Chain) (w : W) :
    pushFrame[ρ, ρ'] (actCh cs w c) = actCh cs w (pushFrame[ρ, ρ'] c) := by
  have action (d : Chain) (S : Face) : actCh cs w d S = d (S.image (P1BLK.actVtx cs w⁻¹)) := by
    unfold actCh
    congr 1
    ext v
    simp only [P1FCP.mem_image_any, P1BLK.actVtx]
  funext T
  rw [action]
  by_cases hT : T ∈ Δ'
  · obtain ⟨S, hS, rfl⟩ := hb.surjOn hT
    rw [push_at χ m ρ ρ' hb _ hS, ← frame_act χ m w⁻¹ S,
      push_at χ m ρ ρ' hb c (source_act χ m w⁻¹ hS), sign_act χ m ρ ρ', action]
  · have hT' : T.image (P1BLK.actVtx cs w⁻¹) ∉ Δ' := by
      intro hm
      obtain ⟨S, hS, h⟩ := hb.surjOn hm
      have hEq : Φ (S.image (P1BLK.actVtx cs w)) = T := by
        rw [frame_act, h]
        simpa only [inv_inv] using action_inverse (cs := cs) w⁻¹ T
      exact hT (hEq ▸ hb.mapsTo (source_act χ m w hS))
    rw [push_off χ m ρ ρ' hb _ hT, push_off χ m ρ ρ' hb _ hT']

end Chains

end Frames

private theorem frameface : P1FRT.FRAMEFACE := by
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ ρ' hρ'
  let φ : Finset (FussVtx B) → Finset (FussVtx B) := Finset.image (frameVertex χ m)
  have h := face_bij χ m hirr hm hρ'
  refine ⟨φ, h, ?_, ?_, ?_, ?_, top_cycles χ m ρ ρ' hm hρ hρ' h, ?_⟩
  · exact fun _ hS _ hT => face_subset_iff χ m hm hS hT
  · exact fun _ hS => source_size χ m hm hS
  · exact fun S _ w => frame_act χ m w S
  · exact fun f z _ hp => face_formula χ m f z hp
  · exact fun c _ w => push_act χ m ρ ρ' h c w

end

end HXP1FRTAux

theorem P1FRT.unitProof_P1FRT : P1FRT.UNIT_P1FRT := by
  exact HXP1FRTAux.frameface
