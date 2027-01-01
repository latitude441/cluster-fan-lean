/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1blc
public import Library.Steps.P1hom
public import Library.Steps.P1t73np
public import Library.Steps.P1c63p
public import Library.Steps.P1c14t
public import Library.Steps.P1trsl
public import Library.Steps.P1blcz

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7P39

open F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

open Classical in
/-- The costar of `σ` in `K`: the faces of `K` that do not contain `σ`. -/
noncomputable def costarOf {V : Type} (K : Finset (Finset V)) (σ : Finset V) : Finset (Finset V) :=
  K.filter fun τ => ¬ σ ⊆ τ

open Classical in
/-- The setwise stabiliser of the face `σ`: `w σ = σ` under the vertex action. -/
noncomputable def stab {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (σ : Finset (FussVtx B)) : Set W :=
  {w | σ.image (P1BLK.actVtx cs w) = σ}

open Classical in
/-- The action of `w` on a block (a set of faces): the image under the vertex action. -/
noncomputable def actB {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W)
    (b : Finset (Finset (FussVtx B))) : Finset (Finset (FussVtx B)) :=
  b.image fun T => T.image (P1BLK.actVtx cs w)

/-- `σ` lies in the closure of the block `b`: `σ` is contained in a face of `b`. -/
def InClosure {B : Type} (σ : Finset (FussVtx B)) (b : Finset (Finset (FussVtx B))) : Prop :=
  ∃ S ∈ b, σ ⊆ S

open Classical in
/-- The boundary of a chain inside the complex `L`, oriented by the label order `ρ`. -/
noncomputable def bdOn {B : Type} (ρ : (B →₀ ℝ) × ℕ → ℕ) (L : Finset (Finset (FussVtx B)))
    (z : Finset (FussVtx B) → ℚ) : Finset (FussVtx B) → ℚ :=
  fun T => ∑ S ∈ L, ∑ x ∈ S, if S.erase x = T then P1HOM.sgnV ρ S x * z S else 0

/-- `z` is an integral top cycle of `L` with `k` vertices per face: integer values, supported on the faces of `L` with `k` vertices,
boundary `0` in `L`. -/
def IsTopCycOn {B : Type} (ρ : (B →₀ ℝ) × ℕ → ℕ) (L : Finset (Finset (FussVtx B))) (k : ℕ)
    (z : Finset (FussVtx B) → ℚ) : Prop :=
  (∀ S, z S ≠ 0 → S ∈ L ∧ S.card = k) ∧ bdOn ρ L z = 0 ∧ ∀ S, ∃ c : ℤ, z S = c

open Classical in
/-- The twisted lattice isomorphism for the blocks selected by `P`: a `ℤ`-linear `ψ` from `ℤ[blocks]` to chains, injective on the
combinations of the selected blocks, with image exactly the integral top cycles of `L`, and `ψ(det(w) · w t) = w ψ(t)` for `w ∈ W_σ`;
and `W_σ` keeps the selected set of blocks. -/
def LATT {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (σ : Finset (FussVtx B)) (L : Finset (Finset (FussVtx B))) (k : ℕ)
    (P : Finset (Finset (FussVtx B)) → Prop) : Prop :=
  (∀ w ∈ stab cs σ, ∀ b, P b → P (actB cs w b)) ∧
  ∃ ψ : (Finset (Finset (FussVtx B)) →₀ ℤ) →ₗ[ℤ] (Finset (FussVtx B) → ℚ),
    Set.InjOn ψ (Finsupp.supported ℤ ℤ {b | P b} : Submodule ℤ (Finset (Finset (FussVtx B)) →₀ ℤ)) ∧
    (∀ z, z ∈ ψ '' (Finsupp.supported ℤ ℤ {b | P b} : Submodule ℤ (Finset (Finset (FussVtx B)) →₀ ℤ)) ↔
        IsTopCycOn ρ L k z) ∧
    ∀ w ∈ stab cs σ, ∀ t ∈ (Finsupp.supported ℤ ℤ {b | P b} : Submodule ℤ (Finset (Finset (FussVtx B)) →₀ ℤ)),
      ψ (((-1 : ℤ) ^ cs.length w) • Finsupp.mapDomain (actB cs w) t) = P1HOM.actCh cs w (ψ t)

open Classical in
/-- Proposition 3.9 for one complex `K` with its set of blocks `blocks`. -/
def LOCAL {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (K : Finset (Finset (FussVtx B))) (blocks : Set (Finset (Finset (FussVtx B)))) : Prop :=
  ∀ σ ∈ K,
    ((∀ i : ℤ, Module.Free ℤ (homology (link K σ) i) ∧
        (i ≠ (Fintype.card B : ℤ) - (σ.card : ℤ) - 1 → Subsingleton (homology (link K σ) i))) ∧
      LATT cs ρ σ (link K σ) (Fintype.card B - σ.card) (fun b => b ∈ blocks ∧ InClosure σ b)) ∧
    (σ ≠ ∅ →
      (∀ i : ℤ, Module.Free ℤ (homology (costarOf K σ) i) ∧
        (i ≠ (Fintype.card B : ℤ) - 1 → Subsingleton (homology (costarOf K σ) i))) ∧
      LATT cs ρ σ (costarOf K σ) (Fintype.card B) (fun b => b ∈ blocks ∧ ¬ InClosure σ b))

/-- **Proposition 3.9 of the earlier paper on parabolic geometry and homology**, both parking complexes, every finite irreducible Coxeter system. -/
def UNIT_P7P39 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
    ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ' →
      LOCAL cs ρ (cpfL cs χ m) (P1BLC.blkF cs χ m ρ (fun _ => True)) ∧
      LOCAL cs ρ (P1T51B.cpfPos cs χ m) (P1BLC.blkP cs χ m ρ' (fun _ => True))

end P7P39

namespace HXP7P39Aux

open F1 F16 FUSS P1OF P7P39

attribute [local instance] FUSS.FussVtx.linearOrder

theorem costar_bridge {V : Type} [LinearOrder V] (K : Finset (Finset V)) (σ : Finset V) :
    costarOf K σ = LFR2A1.costar K σ := by
  classical
  ext S
  simp only [costarOf, LFR2A1.costar, Finset.mem_filter]

private theorem emptyFacesAbove {V : Type} [LinearOrder V]
    (K : Finset (Finset V)) {i : ℤ} (hi : dim K < i) : IsEmpty (faces K i) := by
  refine ⟨fun ⟨S, hS⟩ => ?_⟩
  rw [faces, Finset.mem_filter] at hS
  have h := Finset.le_sup (f := Finset.card) hS.1
  unfold dim at hi
  omega

private theorem vanishingAbove {V : Type} [LinearOrder V]
    (K : Finset (Finset V)) {i : ℤ} (hi : dim K < i) : Subsingleton (homology K i) := by
  letI := emptyFacesAbove K hi
  constructor
  intro a b
  induction a using Submodule.Quotient.induction_on
  induction b using Submodule.Quotient.induction_on
  congr 1
  exact Subtype.ext (funext fun x => isEmptyElim x)

private theorem freeAtDimension {V : Type} [LinearOrder V] (K : Finset (Finset V)) :
    Module.Free ℤ (homology K (dim K)) := by
  let i := dim K
  letI := emptyFacesAbove K (show dim K < i + 1 by dsimp [i]; omega)
  have hr : LinearMap.range (bd K (i + 1) i) = ⊥ := by
    apply LinearMap.range_eq_bot.mpr
    apply LinearMap.ext
    intro c
    have hc : c = 0 := funext fun t => isEmptyElim t
    simp [hc]
  let Z := LinearMap.ker (bd K i (i - 1))
  have hbot : (LinearMap.range (bd K (i + 1) i)).comap Z.subtype = ⊥ := by
    rw [hr]
    ext z
    simp only [Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_bot]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  exact Module.Free.of_equiv (Submodule.quotEquivOfEqBot _ hbot).symm

private theorem concentrated {V : Type} [LinearOrder V] {K : Finset (Finset V)}
    (hK : IsCM K) : ∀ i : ℤ, Module.Free ℤ (homology K i) ∧
    (i ≠ dim K → Subsingleton (homology K i)) := by
  intro i
  have hbelow := hK.2 ∅ hK.1.1
  have he : link K ∅ = K := by ext S; simp [link]
  rw [he] at hbelow
  by_cases hi : i = dim K
  · subst i
    exact ⟨freeAtDimension K, fun h => (h rfl).elim⟩
  · have hs : Subsingleton (homology K i) := by
      rcases lt_or_gt_of_ne hi with h | h
      · exact hbelow i h
      · exact vanishingAbove K h
    letI := hs
    exact ⟨inferInstance, fun _ => hs⟩

private theorem linkDimension {V : Type} [LinearOrder V] {K : Finset (Finset V)}
    (hK : IsComplex K) {n N : ℕ} {F R : ℕ → Finset V} (hsh : LFR2A1.IvData K n N F R)
    {σ : Finset V} (hσ : σ ∈ K) : dim (link K σ) = (n : ℤ) - σ.card - 1 := by
  classical
  obtain ⟨j, hj, hsub⟩ := hsh.2 σ hσ
  have hjcard := (hsh.1 j hj).1
  have hσn : σ.card ≤ n := hjcard ▸ Finset.card_le_card hsub
  have hbound (S : Finset V) (hS : S ∈ K) : S.card ≤ n := by
    obtain ⟨l, hl, hSl⟩ := hsh.2 S hS
    exact (hsh.1 l hl).1 ▸ Finset.card_le_card hSl
  have hF : F j ∈ K := (((hsh.1 j hj).2.2 _ (Finset.Subset.refl _)).2 (hsh.1 j hj).2.1).1
  have hmem : F j \ σ ∈ link K σ := by
    refine Finset.mem_filter.mpr ⟨hK.2 _ hF _ Finset.sdiff_subset, Finset.disjoint_sdiff.symm, ?_⟩
    rwa [Finset.sdiff_union_of_subset hsub]
  have hlow := Finset.le_sup (f := Finset.card) hmem
  rw [Finset.card_sdiff_of_subset hsub, hjcard] at hlow
  have hhigh : (link K σ).sup Finset.card ≤ n - σ.card := by
    apply Finset.sup_le
    intro S hS
    obtain ⟨_, hd, hu⟩ := Finset.mem_filter.mp hS
    have hh := hbound _ hu
    rw [Finset.card_union_of_disjoint hd] at hh
    omega
  unfold dim
  omega

private theorem localHomology {V : Type} [LinearOrder V] {K : Finset (Finset V)}
    (hK : IsComplex K) {n N : ℕ} {F R : ℕ → Finset V} (hsh : LFR2A1.IvData K n N F R)
    {σ : Finset V} (hσ : σ ∈ K) (hp : ∀ i < N, σ ⊆ F i → σ ⊆ R i) :
    (∀ i : ℤ, Module.Free ℤ (homology (link K σ) i) ∧
      (i ≠ (n : ℤ) - σ.card - 1 → Subsingleton (homology (link K σ) i))) ∧
    (σ ≠ ∅ → ∀ i : ℤ, Module.Free ℤ (homology (costarOf K σ) i) ∧
      (i ≠ (n : ℤ) - 1 → Subsingleton (homology (costarOf K σ) i))) := by
  have hs := HXSHCMAux.interval_shellable V K n hK ⟨N, F, R, hsh⟩
  have hcm := HXP1C75AAux.isCM_of_shellable K hs.1
  have hd := linkDimension hK hsh hσ
  constructor
  · intro i
    have hbelow := hcm.2 σ hσ
    by_cases hi : i = (n : ℤ) - σ.card - 1
    · subst i
      exact ⟨hd ▸ freeAtDimension (link K σ), fun h => (h rfl).elim⟩
    · have hz : Subsingleton (homology (link K σ) i) := by
        rcases lt_or_gt_of_ne hi with h | h
        · exact hbelow i (hd.symm ▸ h)
        · exact vanishingAbove _ (hd.symm ▸ h)
      letI := hz
      exact ⟨inferInstance, fun _ => hz⟩
  · intro hne
    rw [costar_bridge]
    obtain ⟨_, hcm', he⟩ := HXP1C75AAux.prescribed_costar hK hsh
      (Finset.nonempty_iff_ne_empty.mpr hne) hp
    have hd' : dim (LFR2A1.costar K σ) = (n : ℤ) - 1 := by omega
    simpa only [hd'] using concentrated hcm'

private theorem closure_image {B W : Type} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {σ : Finset (FussVtx B)} {w : W} (hw : w ∈ stab cs σ)
    (b : Finset (Finset (FussVtx B))) : InClosure σ (actB cs w b) ↔ InClosure σ b := by
  classical
  change σ.image (P1BLK.actVtx cs w) = σ at hw
  constructor
  · rintro ⟨S, hS, hsub⟩
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
    have hi : Function.Injective (P1BLK.actVtx cs w) := P1FCP.tk_inj cs w
    refine ⟨T, hT, ?_⟩
    rw [← hw] at hsub
    intro x hx
    have h := hsub (Finset.mem_image_of_mem (P1BLK.actVtx cs w) hx)
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
    exact (hi he) ▸ hy
  · rintro ⟨S, hS, hsub⟩
    refine ⟨S.image (P1BLK.actVtx cs w), Finset.mem_image_of_mem _ hS, ?_⟩
    rw [← hw]
    exact Finset.image_subset_image hsub

private theorem fullBlocksStable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hir : IsIrreducible M) (χ : Bicolouring cs)
    (m : ℕ) (hm : 1 ≤ m) (ρ : (B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd cs χ m ρ) :
    ∀ w b, b ∈ P1BLC.blkF cs χ m ρ (fun _ => True) →
      actB cs w b ∈ P1BLC.blkF cs χ m ρ (fun _ => True) := by
  intro w b hb
  obtain ⟨C, u, hC, rfl, _⟩ := hb
  have ha := (P1BLK.unitProof_P1BLK.2.1 B W M cs hir χ m hm ρ hρ).2.2.2.2.1 C u w hC
  exact ⟨C, w * u, hC, ha.symm, trivial⟩

private theorem posBlocksStable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hir : IsIrreducible M) (χ : Bicolouring cs)
    (m : ℕ) (hm : 1 ≤ m) (ρ' : (B →₀ ℝ) × ℕ → ℕ)
    (hρ' : IsLabOrd cs (P1T51B.swapC χ) m ρ') :
    ∀ w b, b ∈ P1BLC.blkP cs χ m ρ' (fun _ => True) →
      actB cs w b ∈ P1BLC.blkP cs χ m ρ' (fun _ => True) := by
  intro w b hb
  obtain ⟨C, u, hC, rfl, _⟩ := hb
  have ha := (P1BLK.unitProof_P1BLK.2.2 B W M cs hir χ m hm ρ' hρ').2.2.2.2.2.2.1 C u w hC
  exact ⟨C, w * u, hC, ha.symm, trivial⟩

theorem fullHomology {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hir : IsIrreducible M) (χ : Bicolouring cs)
    (m : ℕ) (hm : 1 ≤ m) {σ : Finset (FussVtx B)} (hσ : σ ∈ cpfL cs χ m) :
    (∀ i : ℤ, Module.Free ℤ (homology (link (cpfL cs χ m) σ) i) ∧
      (i ≠ (Fintype.card B : ℤ) - σ.card - 1 → Subsingleton (homology (link (cpfL cs χ m) σ) i))) ∧
    (σ ≠ ∅ → ∀ i : ℤ, Module.Free ℤ (homology (costarOf (cpfL cs χ m) σ) i) ∧
      (i ≠ (Fintype.card B : ℤ) - 1 → Subsingleton (homology (costarOf (cpfL cs χ m) σ) i))) := by
  classical
  obtain ⟨N, F, R, hsh, hp⟩ := HXP1T73Aux.prescribed_irreducible
    P1MIN6.thm52_proved P1MIN4.lem43b_proved P1MIN2.l44_proved P1SIGN.unitProof_P1SIGN
    P1LISTX.unitProof_P1LISTX cs hir χ m hm σ hσ
  exact localHomology (P1FCP.cpfL_isComplex cs χ m) hsh hσ hp

theorem positiveHomology {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hir : IsIrreducible M) (χ : Bicolouring cs)
    (m : ℕ) (hm : 1 ≤ m) {σ : Finset (FussVtx B)} (hσ : σ ∈ P1T51B.cpfPos cs χ m) :
    (∀ i : ℤ, Module.Free ℤ (homology (link (P1T51B.cpfPos cs χ m) σ) i) ∧
      (i ≠ (Fintype.card B : ℤ) - σ.card - 1 → Subsingleton (homology (link (P1T51B.cpfPos cs χ m) σ) i))) ∧
    (σ ≠ ∅ → ∀ i : ℤ, Module.Free ℤ (homology (costarOf (P1T51B.cpfPos cs χ m) σ) i) ∧
      (i ≠ (Fintype.card B : ℤ) - 1 → Subsingleton (homology (costarOf (P1T51B.cpfPos cs χ m) σ) i))) := by
  classical
  obtain ⟨N, F, R, hsh, hp⟩ := HXP1C63PAux.irreduciblePrescription χ hir hm hσ
  exact localHomology (HXP1C63PAux.positiveComplex χ m) hsh hσ hp

section RelativeChains

variable {B : Type}

private abbrev Face (B : Type) := Finset (FussVtx B)
private abbrev Chain (B : Type) := Face B → ℚ
private abbrev LabelOrder (B : Type) := (B →₀ ℝ) × ℕ → ℕ

open Classical in
private def relativeTop (ρ : LabelOrder B) (K : Finset (Face B)) (σ : Face B) (n : ℕ)
    (c : Chain B) : Prop :=
  (∀ S, c S ≠ 0 → S ∈ K ∧ S.card = n ∧ σ ⊆ S) ∧
    (∀ T, σ ⊆ T → bdOn ρ (K.filter fun S => σ ⊆ S) c T = 0) ∧ ∀ S, ∃ z : ℤ, c S = z

open Classical in
private noncomputable def restrictTo (σ : Face B) : Chain B →ₗ[ℤ] Chain B where
  toFun c S := if σ ⊆ S then c S else 0
  map_add' c d := by
    funext S
    by_cases h : σ ⊆ S <;> simp [h]
  map_smul' r c := by
    funext S
    by_cases h : σ ⊆ S <;> simp [h]

private theorem restrictTo_apply (σ : Face B) (c : Chain B) (S : Face B) [Decidable (σ ⊆ S)] :
    restrictTo σ c S = if σ ⊆ S then c S else 0 := by
  by_cases h : σ ⊆ S <;> simp [restrictTo, h]

private theorem restrictTop (ρ : LabelOrder B) {K : Finset (Face B)} (σ : Face B)
    {n : ℕ} {c : Chain B} (hc : IsTopCycOn ρ K n c) : relativeTop ρ K σ n (restrictTo σ c) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    rw [restrictTo_apply] at hS
    split at hS
    next h => exact ⟨(hc.1 S hS).1, (hc.1 S hS).2, h⟩
    next => contradiction
  · intro T hT
    calc
      _ = bdOn ρ (K.filter fun S => σ ⊆ S) c T := by
        unfold bdOn
        apply Finset.sum_congr rfl
        intro S hS
        have h := (Finset.mem_filter.mp hS).2
        simp only [restrictTo_apply, if_pos h]
      _ = bdOn ρ K c T := by
        unfold bdOn
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro S hS hnot
        apply Finset.sum_eq_zero
        intro x hx
        apply if_neg
        intro he
        exact hnot (Finset.mem_filter.mpr ⟨hS, hT.trans (he ▸ Finset.erase_subset x S)⟩)
      _ = 0 := congrFun hc.2.1 T
  · intro S
    rw [restrictTo_apply]
    split
    · exact hc.2.2 S
    · exact ⟨0, by simp⟩

private theorem memCostar {K : Finset (Face B)} {σ S : Face B} :
    S ∈ costarOf K σ ↔ S ∈ K ∧ ¬ σ ⊆ S := by
  simp only [costarOf, Finset.mem_filter]

theorem costarCycles (ρ : LabelOrder B) (K : Finset (Face B)) (σ : Face B)
    (n : ℕ) (c : Chain B) :
    IsTopCycOn ρ (costarOf K σ) n c ↔ IsTopCycOn ρ K n c ∧ restrictTo σ c = 0 := by
  classical
  have hbd (h : restrictTo σ c = 0) : bdOn ρ (costarOf K σ) c = bdOn ρ K c := by
    funext T
    unfold bdOn
    apply Finset.sum_subset (fun S hS => (memCostar.mp hS).1)
    intro S hS hnot
    have hsub : σ ⊆ S := by
      by_contra hno
      exact hnot (memCostar.mpr ⟨hS, hno⟩)
    have hz := congrFun h S
    rw [restrictTo_apply, if_pos hsub] at hz
    simp [show c S = 0 from hz]
  constructor
  · intro hc
    have hzero : restrictTo σ c = 0 := by
      funext S
      by_cases h : σ ⊆ S
      · rw [restrictTo_apply, if_pos h]
        by_contra hn
        exact (memCostar.mp (hc.1 S hn).1).2 h
      · simp [restrictTo_apply, h]
    refine ⟨⟨fun S hS => ⟨(memCostar.mp (hc.1 S hS).1).1, (hc.1 S hS).2⟩, ?_, hc.2.2⟩, hzero⟩
    exact (hbd hzero).symm.trans hc.2.1
  · rintro ⟨hc, hzero⟩
    refine ⟨?_, (hbd hzero).trans hc.2.1, hc.2.2⟩
    intro S hS
    refine ⟨memCostar.mpr ⟨(hc.1 S hS).1, ?_⟩, (hc.1 S hS).2⟩
    intro h
    exact hS (by simpa only [restrictTo_apply, if_pos h, Pi.zero_apply] using congrFun hzero S)

open Classical in
private noncomputable def linkWeight (ρ : LabelOrder B) (σ S : Face B) : ℚ :=
  (-1 : ℚ) ^ ∑ x ∈ S, (σ.filter fun y => ρ (P1HOM.labV y) < ρ (P1HOM.labV x)).card

private theorem weightSquare (ρ : LabelOrder B) (σ S : Face B) :
    linkWeight ρ σ S * linkWeight ρ σ S = 1 := by
  unfold linkWeight
  rw [← mul_pow]
  norm_num

private theorem weightIntegral (ρ : LabelOrder B) (σ S : Face B) :
    ∃ z : ℤ, linkWeight ρ σ S = z := by
  classical
  refine ⟨(-1 : ℤ) ^ ∑ x ∈ S, (σ.filter fun y => ρ (P1HOM.labV y) < ρ (P1HOM.labV x)).card, ?_⟩
  simp [linkWeight]

private theorem linkSign (ρ : LabelOrder B) {σ S : Face B} (hd : Disjoint S σ)
    {x : FussVtx B} (hx : x ∈ S) :
    P1HOM.sgnV ρ S x * linkWeight ρ σ S = linkWeight ρ σ (S.erase x) * P1HOM.sgnV ρ (S ∪ σ) x := by
  classical
  let p (x y : FussVtx B) : Prop := ρ (P1HOM.labV y) < ρ (P1HOM.labV x)
  change (-1 : ℚ) ^ (S.filter (p x)).card * (-1 : ℚ) ^ (∑ v ∈ S, (σ.filter (p v)).card) =
    (-1 : ℚ) ^ (∑ v ∈ S.erase x, (σ.filter (p v)).card) * (-1 : ℚ) ^ ((S ∪ σ).filter (p x)).card
  have hdis : Disjoint (S.filter (p x)) (σ.filter (p x)) :=
    hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [Finset.filter_union, Finset.card_union_of_disjoint hdis,
    ← Finset.sum_erase_add S (fun v => (σ.filter (p v)).card) hx, ← pow_add, ← pow_add]
  congr 1
  omega

open Classical in
private noncomputable def dropToLink (ρ : LabelOrder B) (K : Finset (Face B)) (σ : Face B) :
    Chain B →ₗ[ℤ] Chain B where
  toFun c T := if T ∈ link K σ then linkWeight ρ σ T * c (T ∪ σ) else 0
  map_add' c d := by
    funext T
    by_cases h : T ∈ link K σ <;> simp [h, mul_add]
  map_smul' r c := by
    funext T
    by_cases h : T ∈ link K σ <;> simp [h, zsmul_eq_mul, mul_left_comm]

private theorem dropToLink_apply (ρ : LabelOrder B) (K : Finset (Face B)) (σ : Face B)
    (c : Chain B) (T : Face B) [Decidable (T ∈ link K σ)] :
    dropToLink ρ K σ c T = if T ∈ link K σ then linkWeight ρ σ T * c (T ∪ σ) else 0 := by
  by_cases h : T ∈ link K σ <;> simp [dropToLink, h]

private theorem linkBoundary (ρ : LabelOrder B) {K : Finset (Face B)} (hK : IsComplex K)
    (σ : Face B) (c : Chain B) (T : Face B) (hT : Disjoint T σ) :
    bdOn ρ (link K σ) (dropToLink ρ K σ c) T =
      linkWeight ρ σ T * bdOn ρ (K.filter fun S => σ ⊆ S) c (T ∪ σ) := by
  classical
  have hd (U : Face B) (hU : U ∈ link K σ) : Disjoint U σ := (Finset.mem_filter.mp hU).2.1
  have hinj : Set.InjOn (fun U : Face B => U ∪ σ) (↑(link K σ) : Set (Face B)) := by
    intro U hU V hV he
    have hh := congrArg (fun S : Face B => S \ σ) he
    simpa only [Finset.union_sdiff_cancel_right (hd U hU), Finset.union_sdiff_cancel_right (hd V hV)] using hh
  have himage : (link K σ).image (fun U => U ∪ σ) = K.filter fun S => σ ⊆ S := by
    ext S
    constructor
    · intro hS
      obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hS
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hU).2.2, Finset.subset_union_right⟩
    · intro hS
      obtain ⟨hSK, hsub⟩ := Finset.mem_filter.mp hS
      have he := Finset.sdiff_union_of_subset hsub
      exact Finset.mem_image.mpr ⟨S \ σ, Finset.mem_filter.mpr
        ⟨hK.2 S hSK _ Finset.sdiff_subset, Finset.disjoint_sdiff.symm, he.symm ▸ hSK⟩, he⟩
  unfold bdOn
  rw [← himage, Finset.sum_image hinj, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro U hU
  rw [← Finset.sum_subset (Finset.subset_union_left : U ⊆ U ∪ σ) (fun x hx hn => ?_), Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro x hx
    have hxσ : x ∉ σ := Finset.disjoint_left.mp (hd U hU) hx
    have herr : (U ∪ σ).erase x = U.erase x ∪ σ := by
      rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hxσ]
    have heq : (U ∪ σ).erase x = T ∪ σ ↔ U.erase x = T := by
      rw [herr]
      constructor
      · intro he
        have hh := congrArg (fun S : Face B => S \ σ) he
        simpa only [Finset.union_sdiff_cancel_right ((hd U hU).mono_left (Finset.erase_subset x U)),
          Finset.union_sdiff_cancel_right hT] using hh
      · intro h
        rw [h]
    rw [dropToLink_apply, if_pos hU]
    by_cases he : U.erase x = T
    · simp only [ite_eq_left (heq.mpr he), ← mul_assoc, linkSign ρ (hd U hU) hx, he, if_true]
    · simp only [if_neg he, if_neg (mt heq.mp he), mul_zero]
  · apply if_neg
    intro he
    have hxσ := (Finset.mem_union.mp hx).resolve_left hn
    exact Finset.notMem_erase x _ (he ▸ Finset.mem_union_right T hxσ)

private theorem dropRelativeTop (ρ : LabelOrder B) {K : Finset (Face B)} (hK : IsComplex K)
    (σ : Face B) {n : ℕ} {c : Chain B} (hc : relativeTop ρ K σ n c) :
    IsTopCycOn ρ (link K σ) (n - σ.card) (dropToLink ρ K σ c) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro T hT
    rw [dropToLink_apply] at hT
    split at hT
    next hmem =>
      have hsize := (hc.1 _ (right_ne_zero_of_mul hT)).2.1
      rw [Finset.card_union_of_disjoint (Finset.mem_filter.mp hmem).2.1] at hsize
      exact ⟨hmem, by omega⟩
    next => contradiction
  · funext T
    by_cases hd : Disjoint T σ
    · rw [linkBoundary ρ hK σ c T hd, hc.2.1 _ Finset.subset_union_right, mul_zero, Pi.zero_apply]
    · unfold bdOn
      change _ = 0
      apply Finset.sum_eq_zero
      intro S hS
      apply Finset.sum_eq_zero
      intro x _
      apply if_neg
      intro he
      exact hd (he ▸ (Finset.mem_filter.mp hS).2.1.mono_left (Finset.erase_subset x S))
  · intro T
    rw [dropToLink_apply]
    split
    · obtain ⟨a, ha⟩ := weightIntegral ρ σ T
      obtain ⟨b, hb⟩ := hc.2.2 (T ∪ σ)
      exact ⟨a * b, by rw [ha, hb, Int.cast_mul]⟩
    · exact ⟨0, by simp⟩

private theorem dropInjective (ρ : LabelOrder B) {K : Finset (Face B)} (hK : IsComplex K)
    (σ : Face B) {c d : Chain B} (hc : ∀ S, c S ≠ 0 → S ∈ K ∧ σ ⊆ S)
    (hd : ∀ S, d S ≠ 0 → S ∈ K ∧ σ ⊆ S)
    (he : dropToLink ρ K σ c = dropToLink ρ K σ d) : c = d := by
  classical
  funext S
  by_cases hs : S ∈ K ∧ σ ⊆ S
  · have hU : S \ σ ∈ link K σ := Finset.mem_filter.mpr
      ⟨hK.2 S hs.1 _ Finset.sdiff_subset, Finset.disjoint_sdiff.symm,
        (Finset.sdiff_union_of_subset hs.2).symm ▸ hs.1⟩
    have h := congrFun he (S \ σ)
    rw [dropToLink_apply, dropToLink_apply, ite_eq_left hU, ite_eq_left hU,
      Finset.sdiff_union_of_subset hs.2] at h
    have hw : linkWeight ρ σ (S \ σ) ≠ 0 := by
      intro hz
      have := weightSquare ρ σ (S \ σ)
      rw [hz, zero_mul] at this
      exact zero_ne_one this
    exact mul_left_cancel₀ hw h
  · rw [not_ne_iff.mp (mt (hc S) hs), not_ne_iff.mp (mt (hd S) hs)]

private theorem liftLinkTop (ρ : LabelOrder B) {K : Finset (Face B)} (hK : IsComplex K)
    (σ : Face B) {n : ℕ} (hσn : σ.card ≤ n) {z : Chain B}
    (hz : IsTopCycOn ρ (link K σ) (n - σ.card) z) :
    ∃ c, relativeTop ρ K σ n c ∧ dropToLink ρ K σ c = z := by
  classical
  let c (S : Face B) := if σ ⊆ S then linkWeight ρ σ (S \ σ) * z (S \ σ) else 0
  have he : dropToLink ρ K σ c = z := by
    funext T
    rw [dropToLink_apply]
    by_cases hT : T ∈ link K σ
    · have hd := (Finset.mem_filter.mp hT).2.1
      simp only [ite_eq_left hT, c, ite_eq_left Finset.subset_union_right,
        Finset.union_sdiff_cancel_right hd, ← mul_assoc, weightSquare, one_mul]
    · rw [ite_eq_right hT]
      exact (not_ne_iff.mp (fun hn => hT (hz.1 T hn).1)).symm
  refine ⟨c, ⟨?_, ?_, ?_⟩, he⟩
  · intro S hS
    by_cases hs : σ ⊆ S
    · have h := hz.1 (S \ σ) (right_ne_zero_of_mul (by simpa only [c, ite_eq_left hs] using hS))
      have hmem := (Finset.mem_filter.mp h.1).2.2
      rw [Finset.sdiff_union_of_subset hs] at hmem
      have hsize := h.2
      rw [Finset.card_sdiff_of_subset hs] at hsize
      have hle := Finset.card_le_card hs
      exact ⟨hmem, by omega, hs⟩
    · exact (hS (by simp [c, hs])).elim
  · intro S hs
    have h := linkBoundary ρ hK σ c (S \ σ) Finset.disjoint_sdiff.symm
    rw [he, hz.2.1, Pi.zero_apply, Finset.sdiff_union_of_subset hs] at h
    have hw : linkWeight ρ σ (S \ σ) ≠ 0 := by
      unfold linkWeight
      exact pow_ne_zero _ (by norm_num)
    exact (mul_eq_zero.mp h.symm).resolve_left hw
  · intro S
    dsimp [c]
    split
    · obtain ⟨a, ha⟩ := weightIntegral ρ σ (S \ σ)
      obtain ⟨b, hb⟩ := hz.2.2 (S \ σ)
      exact ⟨a * b, by rw [ha, hb, Int.cast_mul]⟩
    · exact ⟨0, by simp⟩

section Action

variable {W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private noncomputable def actFace (w : W) (S : Face B) : Face B :=
  S.image (P1BLK.actVtx cs w)

private theorem actFace_inverse (w : W) (S : Face B) : actFace cs w⁻¹ (actFace cs w S) = S := by
  unfold actFace
  rw [Finset.image_image]
  calc
    _ = S.image id := by
      apply Finset.image_congr
      intro x _
      simp only [Function.comp_apply, id_eq, P1BLK.actVtx, F16.Glue.geometricRepresentation_inv_apply_apply]
    _ = S := Finset.image_id

private theorem actChain_apply (w : W) (c : Chain B) (S : Face B) :
    P1HOM.actCh cs w c S = c (actFace cs w⁻¹ S) := by
  unfold P1HOM.actCh actFace P1BLK.actVtx
  congr 1 <;> ext x <;> simp only [Finset.mem_image]

private theorem actFace_subset_iff (w : W) (S T : Face B) :
    actFace cs w S ⊆ actFace cs w T ↔ S ⊆ T := by
  refine ⟨fun h => ?_, Finset.image_subset_image⟩
  have h' := Finset.image_subset_image (f := P1BLK.actVtx cs w⁻¹) h
  change actFace cs w⁻¹ (actFace cs w S) ⊆ actFace cs w⁻¹ (actFace cs w T) at h'
  simpa only [actFace_inverse] using h'

private theorem stabilisesInverse {σ : Face B} {w : W} (hw : w ∈ stab cs σ) :
    actFace cs w⁻¹ σ = σ := by
  change actFace cs w σ = σ at hw
  simpa only [hw] using actFace_inverse cs w σ

private theorem restrictAction {σ : Face B} {w : W} (hw : w ∈ stab cs σ) (c : Chain B) :
    restrictTo σ (P1HOM.actCh cs w c) = P1HOM.actCh cs w (restrictTo σ c) := by
  classical
  funext S
  rw [actChain_apply]
  rw [restrictTo_apply, restrictTo_apply]
  have hiff := actFace_subset_iff cs w⁻¹ σ S
  rw [stabilisesInverse cs hw] at hiff
  rw [actChain_apply]
  by_cases h : σ ⊆ S
  · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mp h)]

private theorem dropAction (ρ : LabelOrder B) (K : Finset (Face B)) (σ : Face B) {w : W}
    (hw : w ∈ stab cs σ) (hK : ∀ S, actFace cs w⁻¹ S ∈ K ↔ S ∈ K) (c : Chain B) :
    dropToLink ρ K σ (P1HOM.actCh cs w c) = P1HOM.actCh cs w (dropToLink ρ K σ c) := by
  classical
  let g := P1BLK.actVtx cs w⁻¹
  have hg : Function.Injective g := P1FCP.tk_inj cs w⁻¹
  have hm : σ.image g = σ := stabilisesInverse cs hw
  have hu (S : Face B) : (S ∪ σ).image g = S.image g ∪ σ := by rw [Finset.image_union, hm]
  have hmem (S : Face B) : S.image g ∈ link K σ ↔ S ∈ link K σ := by
    rw [link, Finset.mem_filter, Finset.mem_filter]
    have hd : Disjoint (S.image g) σ ↔ Disjoint S σ := by
      calc
        _ ↔ Disjoint (S.image g) (σ.image g) := by rw [hm]
        _ ↔ _ := Finset.disjoint_image hg
    have hU := hK (S ∪ σ)
    change (S ∪ σ).image g ∈ K ↔ S ∪ σ ∈ K at hU
    rw [hu] at hU
    exact and_congr (hK S) (and_congr hd hU)
  have hweight (S : Face B) : linkWeight ρ σ (S.image g) = linkWeight ρ σ S := by
    unfold linkWeight
    rw [Finset.sum_image (hg.injOn)]
    congr 1
  funext S
  rw [actChain_apply, dropToLink_apply, dropToLink_apply]
  change (if S ∈ link K σ then linkWeight ρ σ S * P1HOM.actCh cs w c (S ∪ σ) else 0) =
    if S.image g ∈ link K σ then linkWeight ρ σ (S.image g) * c (S.image g ∪ σ) else 0
  rw [hweight, actChain_apply, show actFace cs w⁻¹ (S ∪ σ) = S.image g ∪ σ from hu S]
  by_cases h : S ∈ link K σ
  · rw [ite_eq_left h, ite_eq_left ((hmem S).mpr h)]
  · rw [ite_eq_right h, ite_eq_right (mt (hmem S).mp h)]

end Action

end RelativeChains

section BlockLattices

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

private abbrev Block (B : Type) := Finset (Face B)

private theorem latticeOfIndices {I : Type} (cs : CoxeterSystem M W) (ρ : LabelOrder B)
    (σ : Face B) (K : Finset (Face B)) (n : ℕ) (P : Block B → Prop)
    (f : I → Block B) (hf : Function.Injective f) (hr : Set.range f = {b | P b})
    (a : W → I → I) (ha : ∀ w i, f (a w i) = actB cs w (f i))
    (L : (I →₀ ℤ) →ₗ[ℤ] Chain B) (hi : Function.Injective L)
    (hL : ∀ c, c ∈ Set.range L ↔ IsTopCycOn ρ K n c)
    (he : ∀ w ∈ stab cs σ, ∀ x,
      L (((-1 : ℤ) ^ cs.length w) • Finsupp.mapDomain (a w) x) = P1HOM.actCh cs w (L x)) :
    LATT cs ρ σ K n P := by
  classical
  let S := Finsupp.supported ℤ ℤ {b | P b}
  let F : (I →₀ ℤ) →ₗ[ℤ] (Block B →₀ ℤ) := Finsupp.lmapDomain ℤ ℤ f
  have hF : Function.Injective F := Finsupp.mapDomain_injective hf
  have hrange : LinearMap.range F = S := by
    change LinearMap.range (Finsupp.lmapDomain ℤ ℤ f) = Finsupp.supported ℤ ℤ {b | P b}
    rw [← Submodule.map_top, ← Finsupp.supported_univ, Finsupp.lmapDomain_supported, Set.image_univ, hr]
  let e : (I →₀ ℤ) ≃ₗ[ℤ] S :=
    (LinearEquiv.ofInjective F hF).trans (LinearEquiv.ofEq _ _ hrange)
  let p := L.comp (e.symm.toLinearMap.comp (Finsupp.restrictDom ℤ ℤ {b | P b}))
  have hFmem (x : I →₀ ℤ) : F x ∈ S := by rw [← hrange]; exact ⟨x, rfl⟩
  have hEval (x : I →₀ ℤ) : p (F x) = L x := by
    change L (e.symm (Finsupp.restrictDom ℤ ℤ {b | P b} (F x))) = L x
    congr 1
    apply e.symm_apply_eq.mpr
    apply Subtype.ext
    change (F x).filter (fun b => P b) = F x
    ext b
    by_cases h : P b
    · simp [Finsupp.filter_apply, h]
    · have hz := (Finsupp.mem_supported' ℤ (F x)).mp (hFmem x) b h
      simp [Finsupp.filter_apply, h, hz]
  have lift (y : Block B →₀ ℤ) (hy : y ∈ S) : ∃ x, F x = y := by
    rw [← hrange] at hy
    exact hy
  refine ⟨?_, p, ?_, ?_, ?_⟩
  · intro w _ b hb
    have hb' : b ∈ Set.range f := hr.symm ▸ hb
    obtain ⟨i, rfl⟩ := hb'
    have hh : actB cs w (f i) ∈ Set.range f := ⟨a w i, ha w i⟩
    change actB cs w (f i) ∈ {b | P b}
    rwa [← hr]
  · intro t ht u hu hh
    obtain ⟨x, rfl⟩ := lift t ht
    obtain ⟨y, rfl⟩ := lift u hu
    rw [hEval, hEval] at hh
    rw [hi hh]
  · intro c
    rw [← hL]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨x, rfl⟩ := lift t ht
      exact ⟨x, (hEval x).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨F x, hFmem x, hEval x⟩
  · intro w hw t ht
    obtain ⟨x, rfl⟩ := lift t ht
    have hact : F (Finsupp.mapDomain (a w) x) = Finsupp.mapDomain (actB cs w) (F x) := by
      change Finsupp.mapDomain f (Finsupp.mapDomain (a w) x) =
        Finsupp.mapDomain (actB cs w) (Finsupp.mapDomain f x)
      rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
      exact Finsupp.mapDomain_congr (fun i _ => ha w i)
    rw [← hact, ← F.map_smul, hEval, hEval]
    exact he w hw x

open scoped TensorProduct in
private theorem latticeFromTensor (cs : CoxeterSystem M W) (κ : Bicolouring cs) (m : ℕ)
    (r : LabelOrder B) (fam : Finset ((B →₀ ℝ) × ℕ) → Prop) (ρ : LabelOrder B)
    (σ : Face B) (K : Finset (Face B)) (P : Block B → Prop)
    (f : P1MDET.blockSet cs κ m r fam → Block B) (hf : Function.Injective f) (hr : Set.range f = {b | P b})
    (ha : ∀ w i, f ⟨i.1, w • i.2⟩ = actB cs w (f i))
    (ψ : ℤ ⊗[ℤ] (P1MDET.blockSet cs κ m r fam →₀ ℤ) →ₗ[ℤ] Chain B)
    (hi : Function.Injective ψ) (hL : ∀ c, c ∈ Set.range ψ ↔ IsTopCycOn ρ K (Fintype.card B) c)
    (he : ∀ w t, ψ (Representation.tprod (P1MDET.detRepW cs) (P1MDET.permRep cs κ m r fam) w t) =
      P1HOM.actCh cs w (ψ t)) : LATT cs ρ σ K (Fintype.card B) P := by
  let I := P1MDET.blockSet cs κ m r fam
  let e := TensorProduct.lid ℤ (I →₀ ℤ)
  let L := ψ.comp e.symm.toLinearMap
  have hmul (a : ℤ) (x : I →₀ ℤ) : e.symm (a • x) = a ⊗ₜ[ℤ] x := by
    apply e.injective
    simp [e, TensorProduct.lid_tmul]
  have hone (x : I →₀ ℤ) : e.symm x = (1 : ℤ) ⊗ₜ[ℤ] x := by simpa only [one_smul] using hmul 1 x
  refine latticeOfIndices cs ρ σ K _ P f hf hr (fun w i => ⟨i.1, w • i.2⟩) ha L (hi.comp e.symm.injective) ?_ ?_
  · intro c
    rw [← hL]
    exact ⟨fun ⟨x, hx⟩ => ⟨e.symm x, hx⟩, fun ⟨t, ht⟩ => ⟨e t, by
      change ψ (e.symm (e t)) = c
      rwa [e.symm_apply_apply]⟩⟩
  · intro w _ x
    have hh := he w ((1 : ℤ) ⊗ₜ[ℤ] x)
    rw [Representation.tprod_apply, TensorProduct.map_tmul] at hh
    have hd : P1MDET.detRepW cs w 1 = (-1 : ℤ) ^ cs.length w := by
      change (-1 : ℤ) ^ cs.length w • (1 : ℤ) = _
      simp
    change ψ (e.symm _) = P1HOM.actCh cs w (ψ (e.symm x))
    rw [hd] at hh
    rw [hmul, hone]
    exact hh

private theorem cardParkingFace {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (C : Finset ((B →₀ ℝ) × ℕ)) (w : W) :
    (pf χ C w).card = C.card := by
  unfold pf
  exact Finset.card_image_of_injective _ (fun _ _ h => congrArg P1HOM.labV h)

theorem fullBoundary_bridge (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)
    (ρ : LabelOrder B) (c : Chain B) : bdOn ρ (cpfL cs χ m) c = P1HOM.bdCh cs χ m ρ c := by
  funext T
  unfold bdOn P1HOM.bdCh
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun x _ => ?_
  congr 1
  apply congrArg (fun U : Face B => U = T)
  ext y
  simp only [Finset.mem_erase]

private theorem fullCycleBridge (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)
    (ρ : LabelOrder B) (c : Chain B) :
    (P1HOM.IsTopCyc cs χ m ρ (IsCl χ m) c ∧ ∀ S, ∃ a : ℤ, c S = a) ↔
      IsTopCycOn ρ (cpfL cs χ m) (Fintype.card B) c := by
  unfold IsTopCycOn P1HOM.IsTopCyc
  rw [fullBoundary_bridge]
  constructor
  · rintro ⟨⟨hs, hb⟩, hi⟩
    refine ⟨?_, hb, hi⟩
    intro S hS
    obtain ⟨C, w, hC, rfl⟩ := hs S hS
    refine ⟨?_, (cardParkingFace χ C w).trans hC.2⟩
    unfold cpfL
    exact P1FCP.mem_image_any.mpr ⟨(C, w), Finset.mem_product.mpr ⟨hC.1, P1FCP.mem_univ_any w⟩, rfl⟩
  · rintro ⟨hs, hb, hi⟩
    refine ⟨⟨?_, hb⟩, hi⟩
    intro S hS
    obtain ⟨hS', hcard⟩ := hs S hS
    unfold cpfL at hS'
    obtain ⟨⟨C, w⟩, hC, rfl⟩ := P1FCP.mem_image_any.mp hS'
    exact ⟨C, w, ⟨(Finset.mem_product.mp hC).1, (cardParkingFace χ C w).symm.trans hcard⟩, rfl⟩

private theorem linkEmpty {V : Type} [LinearOrder V] (K : Finset (Finset V)) : link K ∅ = K := by
  ext S
  simp [link]

theorem fullEmptyLattice [DecidableEq B] (cs : CoxeterSystem M W) (hir : IsIrreducible M) (χ : Bicolouring cs)
    (m : ℕ) (hm : 1 ≤ m) (ρ ρ' : LabelOrder B) (hρ : IsLabOrd cs χ m ρ)
    (hρ' : IsLabOrd cs (P1T51B.swapC χ) m ρ') :
    LATT cs ρ ∅ (link (cpfL cs χ m) ∅) (Fintype.card B - (∅ : Face B).card)
      (fun b => b ∈ P1BLC.blkF cs χ m ρ (fun _ => True) ∧ InClosure ∅ b) := by
  classical
  letI := Fintype.ofFinite W
  obtain ⟨f, hf, hr, ha⟩ := (P1BLCZ.unitProof_P1BLCZ.1.2.2 B W M cs hir χ m hm ρ hρ ρ' hρ').1
  obtain ⟨ψ, hi, hL, he⟩ := (P1MDET.unitProof_P1MDET B W M cs hir χ m hm ρ hρ ρ' hρ').1
  rw [linkEmpty, Finset.card_empty, Nat.sub_zero]
  refine latticeFromTensor cs χ m ρ (IsCl χ m) ρ ∅ _ _ f hf ?_ (fun w i => ?_) ψ hi
    (fun c => (hL c).trans (fullCycleBridge cs χ m ρ c)) he
  · rw [hr]
    ext b
    change (b ∈ P1BLC.blkF cs χ m ρ (fun _ => True)) ↔ _
    refine ⟨fun hb => ⟨hb, ?_⟩, And.left⟩
    obtain ⟨C, w, hC, rfl, _⟩ := hb
    have hs := (P1BLK.unitProof_P1BLK.2.1 B W M cs hir χ m hm ρ hρ).2.2.2.2.2.1 C w hC
    exact ⟨_, hs.1, Finset.empty_subset _⟩
  · rw [ha]
    unfold actB
    ext S
    simp only [Finset.mem_image]
    congr! 4
    ext x
    simp only [Finset.mem_image]

private theorem positiveCycleBridge (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)
    (ρ : LabelOrder B) (c : Chain B) :
    P1FRT.IsIntTopPos cs χ m ρ c ↔ IsTopCycOn ρ (P1T51B.cpfPos cs χ m) (Fintype.card B) c := by
  have hsub : P1T51B.cpfPos cs χ m ⊆ cpfL cs χ m := by
    intro S hS
    obtain ⟨f, z, hf, _, rfl⟩ := (HXP1T51BAux.mem_cpfPos_iff χ).mp hS
    unfold cpfL
    exact P1FCP.mem_image_any.mpr ⟨(f, z), Finset.mem_product.mpr ⟨hf, P1FCP.mem_univ_any z⟩, rfl⟩
  have hb (hs : ∀ S, c S ≠ 0 → S ∈ P1T51B.cpfPos cs χ m ∧ S.card = Fintype.card B) :
      bdOn ρ (P1T51B.cpfPos cs χ m) c = P1HOM.bdCh cs χ m ρ c := by
    rw [← fullBoundary_bridge]
    funext T
    unfold bdOn
    apply Finset.sum_subset hsub
    intro S _ hS
    have hz : c S = 0 := not_ne_iff.mp (fun hn => hS (hs S hn).1)
    simp [hz]
  exact ⟨fun ⟨hi, hs, h⟩ => ⟨hs, (hb hs).trans h, hi⟩,
    fun ⟨hs, h, hi⟩ => ⟨hi, hs, (hb hs).symm.trans h⟩⟩

theorem positiveEmptyLattice [DecidableEq B] (cs : CoxeterSystem M W) (hir : IsIrreducible M) (χ : Bicolouring cs)
    (m : ℕ) (hm : 1 ≤ m) (ρ ρ' : LabelOrder B) (hρ : IsLabOrd cs χ m ρ)
    (hρ' : IsLabOrd cs (P1T51B.swapC χ) m ρ') :
    LATT cs ρ ∅ (link (P1T51B.cpfPos cs χ m) ∅) (Fintype.card B - (∅ : Face B).card)
      (fun b => b ∈ P1BLC.blkP cs χ m ρ' (fun _ => True) ∧ InClosure ∅ b) := by
  classical
  letI := Fintype.ofFinite W
  obtain ⟨f, hf, hr, ha⟩ := (P1BLCZ.unitProof_P1BLCZ.1.2.2 B W M cs hir χ m hm ρ hρ ρ' hρ').2.1
  obtain ⟨_, _, _, ⟨ψ, hi, hL, he⟩, _, _⟩ := P1C14T.unitProof_P1C14T B W M cs hir χ m hm ρ hρ ρ' hρ'
  let κ := P1T51B.swapC χ
  let I := (C : {C : Finset ((B →₀ ℝ) × ℕ) // IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs}) ×
    W ⧸ Subgroup.closure ((P1C53B.WF cs κ (Dset κ m ρ' (C.1.image (P1T51B.H χ m))) : Finset W) : Set W)
  let J := P1MDET.blockSet cs κ m ρ' (P1HOM.Fam χ m)
  let g (i : I) : J := ⟨⟨i.1.1.image (P1T51B.H χ m), i.1.1, i.1.2, by
    ext a
    simp only [Finset.mem_image]⟩, i.2⟩
  have hgi : Function.Injective g := by
    rintro ⟨x, u⟩ ⟨y, v⟩ h
    have himg := congrArg (fun i : J => i.1.1) h
    have hx := HXP1T51BAux.P1MIN3.cl_sub_labels x.2.1
    have hy := HXP1T51BAux.P1MIN3.cl_sub_labels y.2.1
    have hxy : x = y := by
      apply Subtype.ext
      exact le_antisymm ((HXP1T51BAux.halfStep_image_subset χ hm hx hy).mp (le_of_eq himg))
        ((HXP1T51BAux.halfStep_image_subset χ hm hy hx).mp (le_of_eq himg.symm))
    subst y
    have huv : u = v := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    subst v
    rfl
  have hgs : Function.Surjective g := by
    rintro ⟨C, u⟩
    obtain ⟨A, hA, hCA⟩ := C.2
    let a := (g ⟨⟨A, hA⟩, ((1 : W) : W ⧸ _)⟩).1
    have ha' : a = C := by
      apply Subtype.ext
      dsimp [a, g]
      rw [hCA]
      ext x
      simp only [Finset.mem_image]
    let v : W ⧸ Subgroup.closure ((P1C53B.WF cs κ (Dset κ m ρ' a.1) : Finset W) : Set W) := ha'.symm ▸ u
    refine ⟨⟨⟨A, hA⟩, v⟩, ?_⟩
    change (⟨a, v⟩ : J) = ⟨C, u⟩
    subst C
    rfl
  let e := Equiv.ofBijective g ⟨hgi, hgs⟩
  let F : J → Block B := f ∘ e.symm
  rw [linkEmpty, Finset.card_empty, Nat.sub_zero]
  refine latticeFromTensor cs κ m ρ' (P1HOM.Fam χ m) ρ ∅ _ _ F (hf.comp e.symm.injective) ?_ ?_ ψ hi
    (fun c => (hL c).trans (positiveCycleBridge cs χ m ρ c)) he
  · have hF : Set.range F = Set.range f := by
      ext b
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨e.symm i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨e i, by simp [F]⟩
    rw [hF, hr]
    ext b
    change (b ∈ P1BLC.blkP cs χ m ρ' (fun _ => True)) ↔ _
    refine ⟨fun hb => ⟨hb, ?_⟩, And.left⟩
    obtain ⟨C, w, hC, rfl, _⟩ := hb
    have hs := (P1BLK.unitProof_P1BLK.2.2 B W M cs hir χ m hm ρ' hρ').2.2.2.2.2.2.2.1 C w hC
    exact ⟨_, hs.1, Finset.empty_subset _⟩
  · intro w i
    let j := e.symm i
    have hj : e j = i := e.apply_symm_apply _
    have hj' : e.symm (⟨i.1, w • i.2⟩ : J) = ⟨j.1, w • j.2⟩ := by
      apply e.injective
      rw [e.apply_symm_apply, ← hj]
      rfl
    change f (e.symm _) = _
    rw [hj', ha]
    unfold F actB
    ext S
    simp only [Finset.mem_image]
    congr! 4
    ext x
    simp only [Finset.mem_image]

end BlockLattices

section ShellingLift

variable {B : Type}

private theorem bdOnAgreement [LinearOrder (FussVtx B)] (ρ : LabelOrder B) {K : Finset (Face B)}
    (hsgn : ∀ S ∈ K, ∀ x ∈ S, P1HOM.sgnV ρ S x = (sign S x : ℚ))
    {n : ℤ} (z : Chains K n) (c : Chain B)
    (hz : ∀ S : faces K n, c S = (z S : ℚ))
    (hc : ∀ S, c S ≠ 0 → S ∈ faces K n) (T : faces K (n - 1)) :
    bdOn ρ K c T = (bd K n (n - 1) z T : ℚ) := by
  classical
  have hsub : faces K n ⊆ K := Finset.filter_subset _ _
  unfold bdOn
  rw [← Finset.sum_subset hsub (by
    intro S _ hS
    have hh : c S = 0 := not_ne_iff.mp (mt (hc S) hS)
    simp [hh])]
  rw [← Finset.sum_coe_sort (faces K n)]
  simp only [bd, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, bdMatrix]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.sum_mul, hz S]
  apply Finset.sum_congr rfl
  intro x hx
  have hsg := hsgn S (hsub S.2) x hx
  simp only [Int.cast_ite, Int.cast_zero, hsg, ite_mul, zero_mul]
  congr 1
  apply congrArg (fun U : Face B => U = (T : Face B))
  ext y
  simp only [Finset.mem_erase]

private theorem boundaryHasDegree (ρ : LabelOrder B) {K : Finset (Face B)} (hK : IsComplex K)
    {n : ℤ} {c : Chain B} (hc : ∀ S, c S ≠ 0 → S ∈ faces K n) {T : Face B}
    (hT : bdOn ρ K c T ≠ 0) : T ∈ faces K (n - 1) := by
  classical
  obtain ⟨S, _, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
  obtain ⟨x, hx, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
  by_cases h : S.erase x = T
  · have hs := Finset.mem_filter.mp (hc S (right_ne_zero_of_mul (by simpa only [ite_eq_left h] using hn)))
    have hcard := Finset.card_erase_add_one hx
    rw [h] at hcard
    exact Finset.mem_filter.mpr ⟨hK.2 S hs.1 T (h ▸ Finset.erase_subset x S), by omega⟩
  · exact (hn (ite_eq_right h)).elim

private theorem relativeBoundaryZero (ρ : LabelOrder B) {K : Finset (Face B)} {σ : Face B}
    {n : ℕ} {c : Chain B} (hc : relativeTop ρ K σ n c) (T : Face B) (hT : σ ⊆ T) :
    bdOn ρ K c T = 0 := by
  classical
  have he : bdOn ρ (K.filter fun S => σ ⊆ S) c T = bdOn ρ K c T := by
    unfold bdOn
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro S hSK hS
    have hzero := not_ne_iff.mp (fun hn => hS (Finset.mem_filter.mpr ⟨hSK, (hc.1 S hn).2.2⟩))
    simp [hzero]
  exact he.symm.trans (hc.2.1 T hT)

private theorem relativeLiftsInShelling (ρ : LabelOrder B) {K : Finset (Face B)} (hK : IsComplex K)
    {n N : ℕ} {F R : ℕ → Face B} (hsh : LFR2A1.IvData K n N F R)
    {σ : Face B} (hne : σ.Nonempty) (hp : ∀ i < N, σ ⊆ F i → σ ⊆ R i)
    (hr : ∀ S ∈ K, Set.InjOn (fun x => ρ (P1HOM.labV x)) (↑S : Set (FussVtx B)))
    {c : Chain B} (hc : relativeTop ρ K σ n c) :
    ∃ z, IsTopCycOn ρ K n z ∧ restrictTo σ z = c := by
  classical
  let key (x : FussVtx B) : ℕ ×ₗ FussVtx B := toLex (ρ (P1HOM.labV x), x)
  let old := FUSS.FussVtx.linearOrder B
  let keyOrder := @Prod.Lex.instLinearOrder ℕ (FussVtx B) (inferInstance : LinearOrder ℕ) old
  let o : LinearOrder (FussVtx B) := @LinearOrder.lift' _ _ keyOrder key
    (fun _ _ h => congrArg (fun z => (ofLex z).2) h)
  have hlt (y x : FussVtx B) : @LT.lt _ o.toLT y x ↔
      ρ (P1HOM.labV y) < ρ (P1HOM.labV x) ∨
        ρ (P1HOM.labV y) = ρ (P1HOM.labV x) ∧ @LT.lt _ old.toLT y x := by
    change @LT.lt _ keyOrder.toLT (key y) (key x) ↔ _
    exact @Prod.Lex.toLex_lt_toLex ℕ (FussVtx B) _ old.toLT
      (ρ (P1HOM.labV y), y) (ρ (P1HOM.labV x), x)
  letI := o
  have hsgn (S : Face B) (hS : S ∈ K) (x : FussVtx B) (hx : x ∈ S) :
      P1HOM.sgnV ρ S x = (@sign _ o S x : ℚ) := by
    have hf : S.filter (fun y => ρ (P1HOM.labV y) < ρ (P1HOM.labV x)) =
        S.filter (fun y => @LT.lt _ o.toLT y x) := by
      ext y
      simp only [Finset.mem_filter]
      apply and_congr_right
      intro hy
      rw [hlt]
      refine ⟨Or.inl, ?_⟩
      rintro (h | ⟨he, hlt⟩)
      · exact h
      · have hyx : y = x := hr S hS hy hx he
        subst hyx
        exact absurd hlt (@lt_irrefl _ old.toPreorder y)
    unfold P1HOM.sgnV sign
    rw [hf]
    simp
  let k : ℤ := (n : ℤ) - 1
  let d : Chains K k := fun S => (hc.2.2 S).choose
  have hd : ∀ S : faces K k, c S = (d S : ℚ) := fun S => (hc.2.2 S).choose_spec
  have hcdeg : ∀ S, c S ≠ 0 → S ∈ faces K k := by
    intro S hS
    obtain ⟨hS', hs, _⟩ := hc.1 S hS
    exact Finset.mem_filter.mpr ⟨hS', by simp [k, hs]⟩
  have hrel (T : faces K (k - 1)) (hT : (T : Face B) ∉ LFR2A1.costar K σ) :
      bd K k (k - 1) d T = 0 := by
    have hσT : σ ⊆ (T : Face B) := by
      by_contra h
      apply hT
      rw [← costar_bridge]
      exact memCostar.mpr ⟨(Finset.mem_filter.mp T.2).1, h⟩
    have hbd := (bdOnAgreement ρ hsgn d c hd hcdeg T).symm.trans (relativeBoundaryZero ρ hc T hσT)
    exact_mod_cast hbd
  obtain ⟨z, hz, y, e, hey, he⟩ := HXP1C63PAux.relativeCycle hK hsh hne hp d hrel
  have hupper : ∀ S ∈ K, S.card ≤ n := by
    intro S hS
    obtain ⟨i, hi, hSi⟩ := hsh.2 S hS
    exact (hsh.1 i hi).1 ▸ Finset.card_le_card hSi
  have hy : y = 0 := by
    funext x
    obtain ⟨hx, hsize⟩ := Finset.mem_filter.mp x.2
    have := hupper _ hx
    omega
  let q : Chain B := fun S => if hS : S ∈ faces K k then (z ⟨S, hS⟩ : ℚ) else 0
  have hq (S : faces K k) : q S = (z S : ℚ) := dif_pos S.2
  have hqdeg : ∀ S, q S ≠ 0 → S ∈ faces K k := by
    intro S hS
    by_contra h
    exact hS (dif_neg h)
  refine ⟨q, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro S hS
    obtain ⟨hm, hs⟩ := Finset.mem_filter.mp (hqdeg S hS)
    exact ⟨hm, by dsimp [k] at hs; omega⟩
  · funext T
    by_contra ht
    have hFace : T ∈ faces K (k - 1) := boundaryHasDegree ρ hK hqdeg ht
    exact ht ((bdOnAgreement ρ hsgn z q hq hqdeg ⟨T, hFace⟩).trans (by simp [hz]))
  · intro S
    by_cases hS : S ∈ faces K k
    · exact ⟨z ⟨S, hS⟩, dif_pos hS⟩
    · exact ⟨0, by simp [q, hS]⟩
  · funext S
    rw [restrictTo_apply]
    by_cases hs : σ ⊆ S
    · rw [ite_eq_left hs]
      by_cases hS : S ∈ faces K k
      · let s : faces K k := ⟨S, hS⟩
        have hnot : S ∉ LFR2A1.costar K σ := by
          rw [← costar_bridge]
          exact fun h => (memCostar.mp h).2 hs
        have h := congrFun he s
        rw [hy, map_zero, Pi.add_apply, Pi.add_apply, Pi.zero_apply, add_zero, hey s hnot, add_zero] at h
        rw [hq s, hd s, h]
      · rw [show q S = 0 from dif_neg hS, not_ne_iff.mp (mt (hcdeg S) hS)]
    · rw [ite_eq_right hs, not_ne_iff.mp (fun h => hs (hc.1 S h).2.2)]

private theorem liftOnRetainedFacets (ρ : LabelOrder B) {K : Finset (Face B)}
    (hK : IsComplex K) {n N : ℕ} {F R : ℕ → Face B} (hsh : LFR2A1.IvData K n N F R)
    {σ : Face B} (hne : σ.Nonempty) (hp : ∀ i < N, σ ⊆ F i → σ ⊆ R i)
    (hr : ∀ S ∈ K, Set.InjOn (fun x => ρ (P1HOM.labV x)) (↑S : Set (FussVtx B)))
    (keep : ℕ → Prop)
    (hkeep : ∀ i < N, ∀ j < N, keep j → ∀ S, R i ⊆ S → S ⊆ F i → S ⊆ F j → keep i)
    {c : Chain B} (hc : relativeTop ρ K σ n c)
    (hsupp : ∀ S, c S ≠ 0 → ∃ i < N, keep i ∧ S ⊆ F i) :
    ∃ z, IsTopCycOn ρ K n z ∧ restrictTo σ z = c ∧
      ∀ S, z S ≠ 0 → ∃ i < N, keep i ∧ S ⊆ F i := by
  classical
  by_cases hz : c = 0
  · subst c
    refine ⟨0, ⟨fun _ h => (h rfl).elim, ?_, fun _ => ⟨0, by simp⟩⟩, map_zero _, fun _ h => (h rfl).elim⟩
    funext T
    simp [bdOn]
  let X := K.filter (fun S => ∃ i < N, keep i ∧ S ⊆ F i)
  let J := (Finset.range N).filter keep
  have hJ (j : ℕ) : j ∈ J ↔ j < N ∧ keep j := by simp [J]
  have hX (S : Face B) : S ∈ X ↔ S ∈ K ∧ ∃ i < N, keep i ∧ S ⊆ F i := Finset.mem_filter
  have hsub : X ⊆ K := fun _ h => ((hX _).mp h).1
  have hsX (S : Face B) (h : c S ≠ 0) : S ∈ X := (hX S).mpr ⟨(hc.1 S h).1, hsupp S h⟩
  have hXc : IsComplex X := by
    have hh : ∃ S, c S ≠ 0 := by
      by_contra h
      push_neg at h
      exact hz (funext h)
    obtain ⟨S, hS⟩ := hh
    obtain ⟨i, hi, hi', _⟩ := hsupp S hS
    refine ⟨(hX ∅).mpr ⟨hK.1, i, hi, hi', Finset.empty_subset _⟩, ?_⟩
    intro T hT U hUT
    obtain ⟨hTK, j, hj, hj', hTF⟩ := (hX T).mp hT
    exact (hX U).mpr ⟨hK.2 _ hTK _ hUT, j, hj, hj', hUT.trans hTF⟩
  have owner (S : Face B) (hS : S ∈ X) :
      ∃ i ∈ J, R i ⊆ S ∧ S ⊆ F i ∧ ∀ j < i, ¬ S ⊆ F j := by
    obtain ⟨hSK, j, hj, hj', hSj⟩ := (hX S).mp hS
    obtain ⟨i, hi, hRi, hSi, hmin⟩ := LFR2A1.first_interval hsh hSK
    exact ⟨i, (hJ i).mpr ⟨hi, hkeep i hi j hj hj' S hRi hSi hSj⟩, hRi, hSi, hmin⟩
  have hshX : LFR2A1.IvData X n J.card (fun a => F (LFR2A1.enum J a)) (fun a => R (LFR2A1.enum J a)) := by
    constructor
    · intro a ha
      have hi := (hJ _).mp (LFR2A1.enum_mem ha)
      refine ⟨(hsh.1 _ hi.1).1, (hsh.1 _ hi.1).2.1, ?_⟩
      intro S hS
      constructor
      · rintro ⟨hSX, hfresh⟩
        apply ((hsh.1 _ hi.1).2.2 S hS).mp
        refine ⟨hsub hSX, ?_⟩
        intro j hj hSj
        obtain ⟨i, hi', hRi, hSi, hmin⟩ := owner S hSX
        have hij : i ≤ j := le_of_not_gt (fun h => hmin j h hSj)
        obtain ⟨b, hb, he⟩ := LFR2A1.exists_enum hi'
        apply hfresh b (LFR2A1.lt_of_enum_lt hb (he.symm ▸ (hij.trans_lt hj)))
        change S ⊆ F (LFR2A1.enum J b)
        rwa [he]
      · intro hR
        have h := LFR2A1.mem_of_interval hsh hi.1 hR hS
        exact ⟨(hX S).mpr ⟨h.1, _, hi.1, hi.2, hS⟩, fun b hb => h.2 _ (LFR2A1.enum_lt hb ha)⟩
    · intro S hS
      obtain ⟨i, hi, _, hSi, _⟩ := owner S hS
      obtain ⟨a, ha, he⟩ := LFR2A1.exists_enum hi
      refine ⟨a, ha, ?_⟩
      change S ⊆ F (LFR2A1.enum J a)
      rwa [he]
  have hc' : relativeTop ρ X σ n c := by
    refine ⟨fun S h => ⟨hsX S h, (hc.1 S h).2⟩, ?_, hc.2.2⟩
    intro T hT
    have he : bdOn ρ (X.filter fun S => σ ⊆ S) c T = bdOn ρ K c T := by
      unfold bdOn
      apply Finset.sum_subset (fun _ h => hsub (Finset.mem_filter.mp h).1)
      intro S _ hS
      have hh : c S = 0 := not_ne_iff.mp (fun h => hS (Finset.mem_filter.mpr ⟨hsX S h, (hc.1 S h).2.2⟩))
      simp [hh]
    exact he.trans (relativeBoundaryZero ρ hc T hT)
  obtain ⟨z, hz', he⟩ := relativeLiftsInShelling ρ hXc hshX hne
    (fun i hi => hp _ ((hJ _).mp (LFR2A1.enum_mem hi)).1) (fun S hS => hr S (hsub hS)) hc'
  have hb : bdOn ρ X z = bdOn ρ K z := by
    funext T
    unfold bdOn
    apply Finset.sum_subset hsub
    intro S _ hS
    have hh : z S = 0 := not_ne_iff.mp (fun h => hS (hz'.1 S h).1)
    simp [hh]
  exact ⟨z, ⟨fun S h => ⟨hsub (hz'.1 S h).1, (hz'.1 S h).2⟩, hb.symm.trans hz'.2.1, hz'.2.2⟩,
    he, fun S h => ((hX S).mp (hz'.1 S h).1).2⟩

end ShellingLift

section ClusterPrefixes

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

private theorem rankOnFullFace {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
    {ρ : LabelOrder B} (hρ : IsLabOrd cs χ m ρ) {S : Face B} (hS : S ∈ cpfL cs χ m) :
    Set.InjOn (fun x => ρ (P1HOM.labV x)) (↑S : Set (FussVtx B)) := by
  classical
  simp only [cpfL, P1FCP.mem_image_any, Finset.mem_product, P1FCP.mem_univ_any, and_true] at hS
  obtain ⟨⟨f, z⟩, hf, rfl⟩ := hS
  have hfl := ((HXP1T51BAux.face_iff χ).mp hf).1
  intro x hx y hy he
  obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.mp hx
  obtain ⟨b, hb, rfl⟩ := P1FCP.mem_image_any.mp hy
  have hab : a = b := hρ.1 (hfl ha) (hfl hb) he
  rw [hab]

theorem fullPrefixLift (cs : CoxeterSystem M W) (hir : IsIrreducible M) (χ : Bicolouring cs)
    (m : ℕ) (hm : 1 ≤ m) (ρ : LabelOrder B) (hρ : IsLabOrd cs χ m ρ)
    (C₀ : Finset ((B →₀ ℝ) × ℕ)) {σ : Face B} (hσ : σ ∈ cpfL cs χ m) (hne : σ.Nonempty)
    {c : Chain B} (hc : relativeTop ρ (cpfL cs χ m) σ (Fintype.card B) c)
    (hprefix : ∀ S, c S ≠ 0 → ∃ C w, IsCl χ m C ∧ lexLt ρ C C₀ ∧ S ⊆ pf χ C w) :
    ∃ z, IsTopCycOn ρ (cpfL cs χ m) (Fintype.card B) z ∧ restrictTo σ z = c ∧
      ∀ S, z S ≠ 0 → ∃ C w, IsCl χ m C ∧ lexLt ρ C C₀ ∧ S ⊆ pf χ C w := by
  classical
  obtain ⟨⟨N, C, w, hlist⟩, hall⟩ := P1TRSL.unitProof_P1TRSL.1 B W M cs χ m hm ρ hρ
  obtain ⟨⟨k, hsh, hp⟩, _⟩ := (hall N C w hlist).2 σ hσ hne
  let keep (i : ℕ) := lexLt ρ (C i) C₀
  have hkeep (i : ℕ) (hi : i < N) (j : ℕ) (hj : j < N) (hj' : keep j)
      (S : Face B) (hR : pf χ (Tset cs χ m ρ (C i) (w i)) (k * w i) ⊆ S)
      (hi' : S ⊆ pf χ (C i) (k * w i)) (hSj : S ⊆ pf χ (C j) (k * w j)) : keep i := by
    obtain ⟨f, hf, rfl⟩ := P1FCP.sub_pf χ _ _ S hi'
    have hTi := (P1FCP.pf_sub_iff χ _ _ _).mp hR
    have hDi : Dset χ m ρ (C i) ⊆ f := fun a ha =>
      hTi ((P1FCP.mem_Tset cs χ m ρ (C i) (w i) a).mpr (Or.inl ha))
    have hf' := ((HXP1T51BAux.P1MIN3.pf_sub_iff2 χ _ _ _ _).mp hSj).1
    have hfirst := ((P1MIN6.cor46_proved B W M cs hir χ m hm ρ hρ _ (hlist.1 i hi)).1 f hf).mpr hDi
    by_cases h : C j = C i
    · simpa only [keep, h] using hj'
    · exact List.lex_lt.mpr (lt_trans (List.lex_lt.mp (hfirst.2.2 _ (hlist.1 j hj) hf' h))
        (List.lex_lt.mp hj'))
  obtain ⟨z, hz, he, hs⟩ := liftOnRetainedFacets ρ (P1FCP.cpfL_isComplex cs χ m) hsh hne hp
    (fun _ h => rankOnFullFace hρ h) keep hkeep hc (by
      intro S hS
      obtain ⟨D, u, hD, hlt, hu⟩ := hprefix S hS
      obtain ⟨i, hi, hCi, hwi⟩ := hlist.2.1 D (k⁻¹ * u) hD
      exact ⟨i, hi, by simpa only [keep, hCi] using hlt, by simpa only [hCi, hwi, mul_inv_cancel_left] using hu⟩)
  refine ⟨z, hz, he, ?_⟩
  intro S hS
  obtain ⟨i, hi, hki, hSi⟩ := hs S hS
  exact ⟨C i, k * w i, hlist.1 i hi, hki, hSi⟩

private theorem positiveSubsetFull (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) :
    P1T51B.cpfPos cs χ m ⊆ cpfL cs χ m := by
  intro S hS
  obtain ⟨f, z, hf, _, rfl⟩ := (HXP1T51BAux.mem_cpfPos_iff χ).mp hS
  exact HXP1TRSLAux.fullFace cs χ hf z

theorem positivePrefixLift (cs : CoxeterSystem M W) (hir : IsIrreducible M) (χ : Bicolouring cs)
    (m : ℕ) (hm : 1 ≤ m) (ρ ρ' : LabelOrder B) (hρ : IsLabOrd cs χ m ρ)
    (hρ' : IsLabOrd cs (P1T51B.swapC χ) m ρ') (C₀ : Finset ((B →₀ ℝ) × ℕ))
    {σ : Face B} (hσ : σ ∈ P1T51B.cpfPos cs χ m) (hne : σ.Nonempty)
    {c : Chain B} (hc : relativeTop ρ (P1T51B.cpfPos cs χ m) σ (Fintype.card B) c)
    (hprefix : ∀ S, c S ≠ 0 → ∃ C w, (IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) ∧
      lexLt ρ' (C.image (P1T51B.H χ m)) C₀ ∧ S ⊆ pf χ C w) :
    ∃ z, IsTopCycOn ρ (P1T51B.cpfPos cs χ m) (Fintype.card B) z ∧ restrictTo σ z = c ∧
      ∀ S, z S ≠ 0 → ∃ C w, (IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) ∧
        lexLt ρ' (C.image (P1T51B.H χ m)) C₀ ∧ S ⊆ pf χ C w := by
  classical
  obtain ⟨⟨N, C, w, hlist⟩, hall⟩ := P1TRSL.unitProof_P1TRSL.2 B W M cs χ m hm ρ' hρ'
  obtain ⟨⟨k, hsh, hp⟩, _⟩ := (hall N C w hlist).2 σ hσ hne
  let κ := P1T51B.swapC χ
  let H := P1T51B.H χ m
  let D (i : ℕ) := (C i).image H
  let R (i : ℕ) := P1T51BT.Tplus cs χ m ρ' (C i) (w i)
  let keep (i : ℕ) := lexLt ρ' (D i) C₀
  have hD (i : ℕ) (hi : i < N) : IsCl κ m (D i) :=
    (HXP1T51BAux.halfStep_cluster_iff χ hm
      (HXP1T51BAux.P1MIN3.cl_sub_labels (hlist.1 i hi).1)).mpr (hlist.1 i hi).1
  have hkeep (i : ℕ) (hi : i < N) (j : ℕ) (hj : j < N) (hj' : keep j)
      (S : Face B) (hR : pf χ (R i) (k * w i) ⊆ S)
      (hi' : S ⊆ pf χ (C i) (k * w i)) (hSj : S ⊆ pf χ (C j) (k * w j)) : keep i := by
    obtain ⟨f, hf, rfl⟩ := P1FCP.sub_pf χ _ _ S hi'
    have hRi := (P1FCP.pf_sub_iff χ _ _ _).mp hR
    have hDi : Dset κ m ρ' (D i) ⊆ f.image H := by
      intro a ha
      have hT := (P1FCP.mem_Tset cs κ m ρ' (D i) (w i * χ.prod false) a).mpr (Or.inl ha)
      have ha' := P1FCP.Tset_sub cs κ m ρ' (D i) (w i * χ.prod false) hT
      obtain ⟨x, hx, rfl⟩ := P1FCP.mem_image_any.mp ha'
      refine Finset.mem_image.mpr ⟨x, hRi ?_, rfl⟩
      unfold R P1T51BT.Tplus
      exact P1FCP.mem_filter_any.mpr ⟨hx, by
        convert hT using 2 <;> ext b <;> simp only [D, H, Finset.mem_image]⟩
    have hf' := ((HXP1T51BAux.P1MIN3.pf_sub_iff2 χ _ _ _ _).mp hSj).1
    have hfirst := ((P1MIN6.cor46_proved B W M cs hir κ m hm ρ' hρ' _ (hD i hi)).1
      (f.image H) (Finset.image_subset_image hf)).mpr hDi
    by_cases h : D j = D i
    · simpa only [keep, h] using hj'
    · exact List.lex_lt.mpr (lt_trans (List.lex_lt.mp (hfirst.2.2 _ (hD j hj) (Finset.image_subset_image hf') h))
        (List.lex_lt.mp hj'))
  obtain ⟨z, hz, he, hs⟩ := liftOnRetainedFacets ρ (HXP1C63PAux.positiveComplex χ m) hsh hne hp
    (fun _ h => rankOnFullFace hρ (positiveSubsetFull cs χ m h)) keep hkeep hc (by
      intro S hS
      obtain ⟨A, u, hA, hlt, hu⟩ := hprefix S hS
      obtain ⟨i, hi, hCi, hwi⟩ := hlist.2.1 A (k⁻¹ * u) hA.1 hA.2
      exact ⟨i, hi, by simpa only [keep, D, H, hCi] using hlt,
        by simpa only [hCi, hwi, mul_inv_cancel_left] using hu⟩)
  refine ⟨z, hz, he, ?_⟩
  intro S hS
  obtain ⟨i, hi, hki, hSi⟩ := hs S hS
  exact ⟨C i, k * w i, hlist.1 i hi, hki, hSi⟩

end ClusterPrefixes

section ProjectionLattices

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

private noncomputable def twistBlocks (cs : CoxeterSystem M W) (w : W) :
    (Block B →₀ ℤ) →ₗ[ℤ] (Block B →₀ ℤ) :=
  (-1 : ℤ) ^ cs.length w • Finsupp.lmapDomain ℤ ℤ (actB cs w)

private theorem twistBlocks_apply (cs : CoxeterSystem M W) (w : W) (t : Block B →₀ ℤ) :
    twistBlocks cs w t = (-1 : ℤ) ^ cs.length w • Finsupp.mapDomain (actB cs w) t := rfl

private theorem twistSupported (cs : CoxeterSystem M W) (w : W) {P : Set (Block B)}
    (hP : ∀ b ∈ P, actB cs w b ∈ P) {t : Block B →₀ ℤ} (ht : t ∈ Finsupp.supported ℤ ℤ P) :
    twistBlocks cs w t ∈ Finsupp.supported ℤ ℤ P := by
  classical
  rw [twistBlocks_apply]
  apply Submodule.smul_mem
  rw [Finsupp.mem_supported] at ht ⊢
  intro b hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hb)
  exact hP a (ht ha)

private noncomputable def actOnChain (cs : CoxeterSystem M W) (w : W) : Chain B →ₗ[ℤ] Chain B where
  toFun := P1HOM.actCh cs w
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem latticesOfProjection (cs : CoxeterSystem M W) (ρ : LabelOrder B) {K : Finset (Face B)}
    (hK : IsComplex K) (σ : Face B) (hσ : σ.card ≤ Fintype.card B)
    (blocks : Set (Block B)) (hb : ∀ w b, b ∈ blocks → actB cs w b ∈ blocks)
    (hactK : ∀ w S, actFace cs w S ∈ K ↔ S ∈ K)
    (L : (Block B →₀ ℤ) →ₗ[ℤ] Chain B)
    (hLi : Set.InjOn L (Finsupp.supported ℤ ℤ blocks : Set (Block B →₀ ℤ)))
    (hL : ∀ z, z ∈ L '' (Finsupp.supported ℤ ℤ blocks : Set (Block B →₀ ℤ)) ↔
      IsTopCycOn ρ K (Fintype.card B) z)
    (hLa : ∀ w t, t ∈ Finsupp.supported ℤ ℤ blocks → L (twistBlocks cs w t) = P1HOM.actCh cs w (L t))
    (hπi : Set.InjOn ((restrictTo σ).comp L)
      (Finsupp.supported ℤ ℤ {b | b ∈ blocks ∧ InClosure σ b} : Set (Block B →₀ ℤ)))
    (hπ : ∀ z, relativeTop ρ K σ (Fintype.card B) z →
      z ∈ ((restrictTo σ).comp L) '' (Finsupp.supported ℤ ℤ {b | b ∈ blocks ∧ InClosure σ b} : Set (Block B →₀ ℤ))) :
    LATT cs ρ σ (link K σ) (Fintype.card B - σ.card) (fun b => b ∈ blocks ∧ InClosure σ b) ∧
    LATT cs ρ σ (costarOf K σ) (Fintype.card B) (fun b => b ∈ blocks ∧ ¬ InClosure σ b) := by
  classical
  let A := Finsupp.supported ℤ ℤ blocks
  let U := Finsupp.supported ℤ ℤ {b | b ∈ blocks ∧ InClosure σ b}
  let V := Finsupp.supported ℤ ℤ {b | b ∈ blocks ∧ ¬ InClosure σ b}
  let R := (restrictTo σ).comp L
  let D := dropToLink ρ K σ
  have hUA : U ≤ A := Finsupp.supported_mono (fun _ h => h.1)
  have hVA : V ≤ A := Finsupp.supported_mono (fun _ h => h.1)
  have hpU (w) (hw : w ∈ stab cs σ) (b) (h : b ∈ blocks ∧ InClosure σ b) :
      actB cs w b ∈ blocks ∧ InClosure σ (actB cs w b) :=
    ⟨hb w b h.1, (closure_image cs hw b).mpr h.2⟩
  have hpV (w) (hw : w ∈ stab cs σ) (b) (h : b ∈ blocks ∧ ¬ InClosure σ b) :
      actB cs w b ∈ blocks ∧ ¬ InClosure σ (actB cs w b) :=
    ⟨hb w b h.1, fun h' => h.2 ((closure_image cs hw b).mp h')⟩
  have htop (t : Block B →₀ ℤ) (ht : t ∈ A) : IsTopCycOn ρ K (Fintype.card B) (L t) :=
    (hL _).mp ⟨t, ht, rfl⟩
  have hrel (t : Block B →₀ ℤ) (ht : t ∈ A) : relativeTop ρ K σ (Fintype.card B) (R t) :=
    restrictTop ρ σ (htop t ht)
  have hRact (w) (hw : w ∈ stab cs σ) (t : Block B →₀ ℤ) (ht : t ∈ A) :
      R (twistBlocks cs w t) = P1HOM.actCh cs w (R t) := by
    change restrictTo σ (L (twistBlocks cs w t)) = _
    rw [hLa w t ht, restrictAction cs hw]
    rfl
  constructor
  · refine ⟨hpU, D.comp R, ?_, ?_, ?_⟩
    · intro t ht u hu he
      apply hπi ht hu
      apply dropInjective ρ hK σ (c := R t) (d := R u) ?_ ?_ he
      · exact fun S h => ⟨((hrel t (hUA ht)).1 S h).1, ((hrel t (hUA ht)).1 S h).2.2⟩
      · exact fun S h => ⟨((hrel u (hUA hu)).1 S h).1, ((hrel u (hUA hu)).1 S h).2.2⟩
    · intro z
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact dropRelativeTop ρ hK σ (hrel t (hUA ht))
      · intro hz
        obtain ⟨c, hc, rfl⟩ := liftLinkTop ρ hK σ hσ hz
        obtain ⟨t, ht, rfl⟩ := hπ c hc
        exact ⟨t, ht, rfl⟩
    · intro w hw t ht
      change D (R (twistBlocks cs w t)) = P1HOM.actCh cs w (D (R t))
      rw [hRact w hw t (hUA ht)]
      exact dropAction cs ρ K σ hw (hactK w⁻¹) (R t)
  · let q : U →ₗ[ℤ] Chain B := R.comp U.subtype
    have hqi : Function.Injective q := by
      intro u v hh
      exact Subtype.ext (hπi u.2 v.2 hh)
    let e := LinearEquiv.ofInjective q hqi
    have hqR (t : A) : R t.1 ∈ LinearMap.range q := by
      obtain ⟨u, hu, he⟩ := hπ _ (hrel t.1 t.2)
      exact ⟨⟨u, hu⟩, he⟩
    let p : A →ₗ[ℤ] U := e.symm.toLinearMap.comp ((R.comp A.subtype).codRestrict _ hqR)
    have hp (t : A) : R (p t).1 = R t.1 := by
      exact congrArg Subtype.val (e.apply_symm_apply ⟨R t.1, hqR t⟩)
    let j : V →ₗ[ℤ] A := V.inclusion hVA
    let m : V →ₗ[ℤ] (Block B →₀ ℤ) := V.subtype - U.subtype.comp (p.comp j)
    let l : (Block B →₀ ℤ) →ₗ[ℤ] Chain B := (L.comp m).comp (Finsupp.restrictDom ℤ ℤ _)
    have hm (t : V) : m t = t.1 - (p (j t)).1 := rfl
    have hmA (t : V) : m t ∈ A := A.sub_mem (hVA t.2) (hUA (p (j t)).2)
    have hmR (t : V) : R (m t) = 0 := by rw [hm, map_sub, hp]; exact sub_self _
    have hfilter (u : U) : Finsupp.restrictDom ℤ ℤ {b | b ∈ blocks ∧ ¬ InClosure σ b} u.1 = 0 := by
      apply Subtype.ext
      ext b
      change u.1.filter (fun b => b ∈ blocks ∧ ¬ InClosure σ b) b = 0
      rw [Finsupp.filter_apply]
      split
      next h => exact (Finsupp.mem_supported' ℤ u.1).mp u.2 b (fun hu => h.2 hu.2)
      next => rfl
    have hleft (t : V) : Finsupp.restrictDom ℤ ℤ {b | b ∈ blocks ∧ ¬ InClosure σ b} (m t) = t := by
      rw [hm, map_sub, hfilter, sub_zero]
      exact LinearMap.congr_fun (Finsupp.restrictDom_comp_subtype _) t
    have hl (t : V) : l t.1 = L (m t) := by
      change L (m (Finsupp.restrictDom ℤ ℤ _ t.1)) = L (m t)
      rw [show Finsupp.restrictDom ℤ ℤ {b | b ∈ blocks ∧ ¬ InClosure σ b} t.1 = t from
        LinearMap.congr_fun (Finsupp.restrictDom_comp_subtype _) t]
    refine ⟨hpV, l, ?_, ?_, ?_⟩
    · intro t ht u hu he
      let tv : V := ⟨t, ht⟩
      let uv : V := ⟨u, hu⟩
      have h' : L (m tv) = L (m uv) := (hl tv).symm.trans (he.trans (hl uv))
      have h'' := hLi (hmA tv) (hmA uv) h'
      exact congrArg Subtype.val ((hleft tv).symm.trans ((congrArg _ h'').trans (hleft uv)))
    · intro c
      rw [costarCycles]
      constructor
      · rintro ⟨t, ht, rfl⟩
        let v : V := ⟨t, ht⟩
        change IsTopCycOn ρ K _ (l v.1) ∧ restrictTo σ (l v.1) = 0
        rw [hl]
        exact ⟨htop _ (hmA v), hmR v⟩
      · rintro ⟨hc, hzero⟩
        obtain ⟨t, ht, rfl⟩ := (hL c).mpr hc
        let u : U := Finsupp.restrictDom ℤ ℤ _ t
        let v : V := Finsupp.restrictDom ℤ ℤ _ t
        have hsplit : u.1 + v.1 = t := by
          ext b
          change (t.filter (fun b => b ∈ blocks ∧ InClosure σ b)) b +
            (t.filter (fun b => b ∈ blocks ∧ ¬ InClosure σ b)) b = t b
          by_cases hb : b ∈ blocks
          · by_cases hh : InClosure σ b <;> simp [hb, hh]
          · simp [hb, (Finsupp.mem_supported' ℤ t).mp ht b hb]
        have hqv : R (u.1 + (p (j v)).1) = 0 := by
          rw [map_add, hp, ← map_add]
          change R (u.1 + v.1) = 0
          rw [hsplit]
          exact hzero
        have hu : u = - p (j v) := by
          apply hqi
          rw [map_neg]
          change R u.1 = -R (p (j v)).1
          rw [map_add] at hqv
          exact eq_neg_of_add_eq_zero_left hqv
        refine ⟨v.1, v.2, ?_⟩
        rw [hl, hm, ← hsplit, hu]
        congr 1
        change v.1 - (p (j v)).1 = -(p (j v)).1 + v.1
        abel
    · intro w hw t ht
      let v : V := ⟨t, ht⟩
      let v' : V := ⟨twistBlocks cs w t, twistSupported cs w (hpV w hw) ht⟩
      have he : (p (j v')).1 = twistBlocks cs w (p (j v)).1 := by
        apply hπi (p (j v')).2 (twistSupported cs w (hpU w hw) (p (j v)).2)
        change R (p (j v')).1 = R (twistBlocks cs w (p (j v)).1)
        rw [hp, hRact w hw _ (hUA (p (j v)).2), hp]
        exact hRact w hw _ (hVA v.2)
      have hm' : m v' = twistBlocks cs w (m v) := by
        rw [hm, hm, map_sub, he]
      change l v'.1 = P1HOM.actCh cs w (l v.1)
      rw [hl, hl, hm', hLa w (m v) (hmA v)]

end ProjectionLattices

section Filtration

variable {B : Type} (ρ : LabelOrder B) (K : Finset (Face B)) (σ : Face B) (n : ℕ)
  (blocks : Set (Block B)) (L : (Block B →₀ ℤ) →ₗ[ℤ] Chain B) (rank : Block B → ℕ)

private theorem sumBlockCycles (t : Block B →₀ ℤ) :
    L t = ∑ b ∈ t.support, t b • L (Finsupp.single b 1) := by
  classical
  calc
    L t = L (∑ b ∈ t.support, Finsupp.single b (t b)) := congrArg L t.sum_single.symm
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [← map_smul]
      congr 1
      simp [Finsupp.smul_single]

theorem projectionOfFiltration
    (hL : ∀ z, z ∈ L '' (Finsupp.supported ℤ ℤ blocks : Set (Block B →₀ ℤ)) ↔ IsTopCycOn ρ K n z)
    (hdiag : ∀ b ∈ blocks, ∀ S ∈ b, S.card = n → L (Finsupp.single b 1) S ≠ 0)
    (hfacet : ∀ b ∈ blocks, ∀ S ∈ b, ∃ U ∈ b, U.card = n ∧ S ⊆ U)
    (hproper : ∀ b ∈ blocks, b.Nonempty)
    (htri : ∀ b ∈ blocks, ∀ a ∈ blocks, b ≠ a → rank b ≤ rank a →
      ∀ S ∈ a, S.card = n → L (Finsupp.single b 1) S = 0)
    (hfull : ∀ c, relativeTop ρ K σ n c → ∃ z, IsTopCycOn ρ K n z ∧ restrictTo σ z = c)
    (hstage : ∀ b ∈ blocks, ∀ c, relativeTop ρ K σ n c →
      (∀ a ∈ blocks, rank b ≤ rank a → ∀ S ∈ a, S.card = n → c S = 0) →
      ∃ z, IsTopCycOn ρ K n z ∧ restrictTo σ z = c ∧
        ∀ a ∈ blocks, rank b ≤ rank a → ∀ S ∈ a, S.card = n → z S = 0) :
    Set.InjOn ((restrictTo σ).comp L)
        (Finsupp.supported ℤ ℤ {b | b ∈ blocks ∧ InClosure σ b} : Set (Block B →₀ ℤ)) ∧
      ∀ c, relativeTop ρ K σ n c →
        c ∈ ((restrictTo σ).comp L) ''
          (Finsupp.supported ℤ ℤ {b | b ∈ blocks ∧ InClosure σ b} : Set (Block B →₀ ℤ)) := by
  classical
  let A := Finsupp.supported ℤ ℤ blocks
  let U := Finsupp.supported ℤ ℤ {b | b ∈ blocks ∧ InClosure σ b}
  let P := (restrictTo σ).comp L
  let I := U.map P
  have lead (t : Block B →₀ ℤ) (ht : t ∈ A) (b : Block B) (hb : b ∈ t.support)
      (hmax : ∀ a ∈ t.support, rank a ≤ rank b) (S : Face B) (hSb : S ∈ b) (hS : S.card = n) : L t S ≠ 0 := by
    have htb := (Finsupp.mem_supported ℤ t).mp ht
    have he : L t S = (t b : ℚ) * L (Finsupp.single b 1) S := by
      rw [sumBlockCycles L]
      simp only [Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul]
      exact Finset.sum_eq_single_of_mem b hb (fun a ha hne => by
        change (t a : ℚ) * L (Finsupp.single a 1) S = 0
        rw [htri a (htb ha) b (htb hb) hne (hmax a ha) S hSb hS, mul_zero])
    rw [he]
    exact mul_ne_zero (Int.cast_ne_zero.mpr (Finsupp.mem_support_iff.mp hb)) (hdiag b (htb hb) S hSb hS)
  have below (t : Block B →₀ ℤ) (ht : t ∈ A) {r : ℕ}
      (hz : ∀ b ∈ blocks, r ≤ rank b → ∀ S ∈ b, S.card = n → L t S = 0) :
      ∀ b ∈ t.support, rank b < r := by
    intro b hb
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image t.support rank ⟨b, hb⟩
    have ha' := (Finsupp.mem_supported ℤ t).mp ht ha
    obtain ⟨S, hS⟩ := hproper a ha'
    obtain ⟨T, hTa, hT, _⟩ := hfacet a ha' S hS
    by_contra h
    exact lead t ht a ha hmax T hTa hT (hz a ha' ((Nat.le_of_not_gt h).trans (hmax b hb)) T hTa hT)
  have hsingle (b : Block B) (hb : b ∈ blocks) : Finsupp.single b (1 : ℤ) ∈ A :=
    Finsupp.single_mem_supported ℤ 1 hb
  have htop (t : Block B →₀ ℤ) (ht : t ∈ A) : IsTopCycOn ρ K n (L t) := (hL _).mp ⟨t, ht, rfl⟩
  have hsummem (t : Block B →₀ ℤ)
      (h : ∀ b ∈ t.support, P (Finsupp.single b 1) ∈ I) : P t ∈ I := by
    change restrictTo σ (L t) ∈ I
    rw [sumBlockCycles L, map_sum]
    apply Submodule.sum_mem
    intro b hb
    rw [map_smul]
    exact I.smul_mem _ (h b hb)
  have spans (b : Block B) (hb : b ∈ blocks) : P (Finsupp.single b 1) ∈ I := by
    induction b using (measure rank).wf.induction with
    | h b ih =>
      by_cases hσb : InClosure σ b
      · exact ⟨_, Finsupp.single_mem_supported ℤ 1 ⟨hb, hσb⟩, rfl⟩
      · have hc := restrictTop ρ σ (htop _ (hsingle b hb))
        have hzero (a : Block B) (ha : a ∈ blocks) (hra : rank b ≤ rank a)
            (S : Face B) (hSa : S ∈ a) (hS : S.card = n) :
            P (Finsupp.single b 1) S = 0 := by
          change restrictTo σ (L (Finsupp.single b 1)) S = 0
          rw [restrictTo_apply]
          split
          next h =>
            have hne : b ≠ a := fun he => hσb ⟨S, he.symm ▸ hSa, h⟩
            exact htri b hb a ha hne hra S hSa hS
          next => rfl
        obtain ⟨z, hz, hP, hbefore⟩ := hstage b hb _ hc hzero
        obtain ⟨t, ht, rfl⟩ := (hL z).mpr hz
        change P t = P (Finsupp.single b 1) at hP
        rw [← hP]
        exact hsummem t (fun a ha => ih a (below t ht hbefore a ha) ((Finsupp.mem_supported ℤ t).mp ht ha))
  constructor
  · intro t ht u hu he
    change P t = P u at he
    have hz : P (t - u) = 0 := by rw [map_sub, he, sub_self]
    have htu : t - u ∈ U := U.sub_mem ht hu
    by_contra hne
    have hn : (t - u).support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
      (fun h => hne (sub_eq_zero.mp (Finsupp.support_eq_empty.mp h)))
    obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image (t - u).support rank hn
    have hbu := (Finsupp.mem_supported ℤ (t - u)).mp htu hb
    obtain ⟨S, hSb, hS⟩ := hbu.2
    obtain ⟨T, hTb, hT, hST⟩ := hfacet b hbu.1 S hSb
    have he' := congrFun hz T
    change restrictTo σ (L (t - u)) T = 0 at he'
    rw [restrictTo_apply, ite_eq_left (hS.trans hST)] at he'
    have hUA : U ≤ A := Finsupp.supported_mono
      (show {b : Block B | b ∈ blocks ∧ InClosure σ b} ⊆ blocks from fun _ h => h.1)
    exact lead (t - u) (hUA htu) b hb hmax T hTb hT he'
  · intro c hc
    obtain ⟨z, hz, rfl⟩ := hfull c hc
    obtain ⟨t, ht, rfl⟩ := (hL z).mpr hz
    exact hsummem t (fun b hb => spans b ((Finsupp.mem_supported ℤ t).mp ht hb))

end Filtration

section LocalAssemblies

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

private theorem shellFaceCard {K : Finset (Face B)} {n N : ℕ} {F R : ℕ → Face B}
    (hsh : LFR2A1.IvData K n N F R) {σ : Face B} (hσ : σ ∈ K) : σ.card ≤ n := by
  obtain ⟨i, hi, hs⟩ := hsh.2 σ hσ
  exact (hsh.1 i hi).1 ▸ Finset.card_le_card hs

private theorem actionFromBlocks (cs : CoxeterSystem M W) (K : Finset (Face B)) (blocks : Set (Block B))
    (hcover : ∀ S ∈ K, ∃ b ∈ blocks, S ∈ b) (hsub : ∀ b ∈ blocks, b ⊆ K)
    (hstable : ∀ w b, b ∈ blocks → actB cs w b ∈ blocks) (w : W) (S : Face B) :
    actFace cs w S ∈ K ↔ S ∈ K := by
  classical
  have forward (v : W) (T : Face B) (hT : T ∈ K) : actFace cs v T ∈ K := by
    obtain ⟨b, hb, hTb⟩ := hcover T hT
    apply hsub _ (hstable v b hb)
    unfold actFace actB
    exact P1FCP.mem_image_any.mpr ⟨T, hTb, by ext x; simp only [Finset.mem_image]⟩
  exact ⟨fun h => (actFace_inverse cs w S) ▸ forward w⁻¹ _ h, forward w S⟩

private theorem latticesFromBlockProjection (cs : CoxeterSystem M W) (ρ : LabelOrder B)
    {K : Finset (Face B)} (hK : IsComplex K) (σ : Face B) (hσn : σ.card ≤ Fintype.card B)
    (blocks : Set (Block B)) (hcover : ∀ S ∈ K, ∃ b ∈ blocks, S ∈ b) (hsub : ∀ b ∈ blocks, b ⊆ K)
    (hstable : ∀ w b, b ∈ blocks → actB cs w b ∈ blocks)
    (hdata : ∃ L : (Block B →₀ ℤ) →ₗ[ℤ] Chain B,
      Set.InjOn L (Finsupp.supported ℤ ℤ blocks : Set (Block B →₀ ℤ)) ∧
      (∀ z, z ∈ L '' (Finsupp.supported ℤ ℤ blocks : Set (Block B →₀ ℤ)) ↔
        IsTopCycOn ρ K (Fintype.card B) z) ∧
      (∀ w t, t ∈ Finsupp.supported ℤ ℤ blocks → L (twistBlocks cs w t) = P1HOM.actCh cs w (L t)) ∧
      Set.InjOn ((restrictTo σ).comp L)
        (Finsupp.supported ℤ ℤ {b | b ∈ blocks ∧ InClosure σ b} : Set (Block B →₀ ℤ)) ∧
      (∀ z, relativeTop ρ K σ (Fintype.card B) z → z ∈ ((restrictTo σ).comp L) ''
        (Finsupp.supported ℤ ℤ {b | b ∈ blocks ∧ InClosure σ b} : Set (Block B →₀ ℤ)))) :
    LATT cs ρ σ (link K σ) (Fintype.card B - σ.card) (fun b => b ∈ blocks ∧ InClosure σ b) ∧
    LATT cs ρ σ (costarOf K σ) (Fintype.card B) (fun b => b ∈ blocks ∧ ¬ InClosure σ b) := by
  obtain ⟨L, hLi, hL, hLa, hπi, hπ⟩ := hdata
  exact latticesOfProjection cs ρ hK σ hσn blocks hstable (actionFromBlocks cs K blocks hcover hsub hstable)
    L hLi hL hLa hπi hπ

private theorem fullBlockCover (cs : CoxeterSystem M W) (hir : IsIrreducible M) (χ : Bicolouring cs)
    (m : ℕ) (hm : 1 ≤ m) (ρ : LabelOrder B) (hρ : IsLabOrd cs χ m ρ) :
    (∀ S ∈ cpfL cs χ m, ∃ b ∈ P1BLC.blkF cs χ m ρ (fun _ => True), S ∈ b) ∧
    (∀ b ∈ P1BLC.blkF cs χ m ρ (fun _ => True), b ⊆ cpfL cs χ m) := by
  have h := P1BLK.unitProof_P1BLK.2.1 B W M cs hir χ m hm ρ hρ
  constructor
  · intro S hS
    obtain ⟨C, u, hC, hSu⟩ := h.2.1 S hS
    exact ⟨_, ⟨C, u, hC, rfl, trivial⟩, hSu⟩
  · rintro b ⟨C, u, hC, rfl, _⟩
    exact h.1 C u hC

private theorem posBlockCover (cs : CoxeterSystem M W) (hir : IsIrreducible M) (χ : Bicolouring cs)
    (m : ℕ) (hm : 1 ≤ m) (ρ' : LabelOrder B) (hρ' : IsLabOrd cs (P1T51B.swapC χ) m ρ') :
    (∀ S ∈ P1T51B.cpfPos cs χ m, ∃ b ∈ P1BLC.blkP cs χ m ρ' (fun _ => True), S ∈ b) ∧
    (∀ b ∈ P1BLC.blkP cs χ m ρ' (fun _ => True), b ⊆ P1T51B.cpfPos cs χ m) := by
  have h := (P1BLK.unitProof_P1BLK.2.2 B W M cs hir χ m hm ρ' hρ').2.2
  constructor
  · intro S hS
    obtain ⟨C, u, hC, hSu⟩ := h.2.1 S hS
    exact ⟨_, ⟨C, u, hC, rfl, trivial⟩, hSu⟩
  · rintro b ⟨C, u, hC, rfl, _⟩
    exact h.1 C u hC

private theorem fullFaceCard (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m)
    (ρ : LabelOrder B) (hρ : IsLabOrd cs χ m ρ) {σ : Face B} (hσ : σ ∈ cpfL cs χ m) :
    σ.card ≤ Fintype.card B := by
  obtain ⟨⟨N, C, w, hlist⟩, hall⟩ := P1TRSL.unitProof_P1TRSL.1 B W M cs χ m hm ρ hρ
  exact shellFaceCard (hall N C w hlist).1 hσ

private theorem posFaceCard (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m)
    (ρ' : LabelOrder B) (hρ' : IsLabOrd cs (P1T51B.swapC χ) m ρ') {σ : Face B}
    (hσ : σ ∈ P1T51B.cpfPos cs χ m) : σ.card ≤ Fintype.card B := by
  obtain ⟨⟨N, C, w, hlist⟩, hall⟩ := P1TRSL.unitProof_P1TRSL.2 B W M cs χ m hm ρ' hρ'
  exact shellFaceCard (hall N C w hlist).1 hσ

private theorem assembleFace (cs : CoxeterSystem M W) (ρ : LabelOrder B) (K : Finset (Face B))
    (σ : Face B) (blocks : Set (Block B))
    (hlink : ∀ i : ℤ, Module.Free ℤ (homology (link K σ) i) ∧
      (i ≠ (Fintype.card B : ℤ) - σ.card - 1 → Subsingleton (homology (link K σ) i)))
    (hcost : σ ≠ ∅ → ∀ i : ℤ, Module.Free ℤ (homology (costarOf K σ) i) ∧
      (i ≠ (Fintype.card B : ℤ) - 1 → Subsingleton (homology (costarOf K σ) i)))
    (hlat : LATT cs ρ σ (link K σ) (Fintype.card B - σ.card) (fun b => b ∈ blocks ∧ InClosure σ b) ∧
      LATT cs ρ σ (costarOf K σ) (Fintype.card B) (fun b => b ∈ blocks ∧ ¬ InClosure σ b)) :
    ((∀ i : ℤ, Module.Free ℤ (homology (link K σ) i) ∧
        (i ≠ (Fintype.card B : ℤ) - σ.card - 1 → Subsingleton (homology (link K σ) i))) ∧
      LATT cs ρ σ (link K σ) (Fintype.card B - σ.card) (fun b => b ∈ blocks ∧ InClosure σ b)) ∧
    (σ ≠ ∅ →
      (∀ i : ℤ, Module.Free ℤ (homology (costarOf K σ) i) ∧
        (i ≠ (Fintype.card B : ℤ) - 1 → Subsingleton (homology (costarOf K σ) i))) ∧
      LATT cs ρ σ (costarOf K σ) (Fintype.card B) (fun b => b ∈ blocks ∧ ¬ InClosure σ b)) :=
  ⟨⟨hlink, hlat.1⟩, fun hn => ⟨hcost hn, hlat.2⟩⟩

end LocalAssemblies

section ChainAlgebra

variable {B : Type}

private theorem bdOn_add (ρ : LabelOrder B) (L : Finset (Face B)) (x y : Chain B) :
    bdOn ρ L (x + y) = bdOn ρ L x + bdOn ρ L y := by
  funext T
  simp only [bdOn, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

private theorem bdOn_zsmul (ρ : LabelOrder B) (L : Finset (Face B)) (k : ℤ) (x : Chain B) :
    bdOn ρ L (k • x) = k • bdOn ρ L x := by
  funext T
  simp only [bdOn, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · simp only [zsmul_eq_mul]
    ring
  · simp

private theorem topCyc_zero (ρ : LabelOrder B) (L : Finset (Face B)) (k : ℕ) :
    IsTopCycOn ρ L k (0 : Chain B) := by
  refine ⟨fun S hS => (hS rfl).elim, ?_, fun S => ⟨0, by simp⟩⟩
  funext T
  simp [bdOn]

private theorem topCyc_add (ρ : LabelOrder B) {L : Finset (Face B)} {k : ℕ} {x y : Chain B}
    (hx : IsTopCycOn ρ L k x) (hy : IsTopCycOn ρ L k y) : IsTopCycOn ρ L k (x + y) := by
  refine ⟨fun S hS => ?_, ?_, fun S => ?_⟩
  · by_cases h : x S = 0
    · refine hy.1 S ?_
      intro h'
      apply hS
      simp [h, h']
    · exact hx.1 S h
  · rw [bdOn_add, hx.2.1, hy.2.1, add_zero]
  · obtain ⟨a, ha⟩ := hx.2.2 S
    obtain ⟨b, hb⟩ := hy.2.2 S
    exact ⟨a + b, by simp [ha, hb]⟩

private theorem topCyc_zsmul (ρ : LabelOrder B) {L : Finset (Face B)} {k : ℕ} (c : ℤ) {x : Chain B}
    (hx : IsTopCycOn ρ L k x) : IsTopCycOn ρ L k (c • x) := by
  refine ⟨fun S hS => hx.1 S (fun h => hS (by simp [h])), ?_, fun S => ?_⟩
  · rw [bdOn_zsmul, hx.2.1, smul_zero]
  · obtain ⟨a, ha⟩ := hx.2.2 S
    exact ⟨c * a, by simp [ha, zsmul_eq_mul]⟩

private theorem topCyc_sum {ι : Type} (ρ : LabelOrder B) {L : Finset (Face B)} {k : ℕ}
    (s : Finset ι) (c : ι → ℤ) (f : ι → Chain B) (hf : ∀ i ∈ s, IsTopCycOn ρ L k (f i)) :
    IsTopCycOn ρ L k (∑ i ∈ s, c i • f i) := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simpa using topCyc_zero ρ L k
  | insert a s ha ih =>
    intro hf
    rw [Finset.sum_insert ha]
    exact topCyc_add ρ (topCyc_zsmul ρ _ (hf a (Finset.mem_insert_self a s)))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem zsmulChain (k : ℤ) (c : Chain B) : k • c = (k : ℚ) • c := by
  funext S
  simp [zsmul_eq_mul]

end ChainAlgebra

section BasisData

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- From a block-indexed integral basis with the triangular property to the data of the projection lemma. -/
private theorem dataOfBasis {ι : Type} [Nonempty ι] (cs : CoxeterSystem M W) (ρ : LabelOrder B)
    {K : Finset (Face B)} (σ : Face B) (n : ℕ) (blocks : Set (Block B))
    (hsub : ∀ b ∈ blocks, b ⊆ K) (hcover : ∀ S ∈ K, ∃ b ∈ blocks, S ∈ b)
    (hdisj : ∀ a ∈ blocks, ∀ b ∈ blocks, ∀ S, S ∈ a → S ∈ b → a = b)
    (good : ι → Prop) (blk : ι → Block B) (β : ι → Chain B) (act : W → ι → ι)
    (key : Block B → List ℕ)
    (hblk : ∀ i, good i → blk i ∈ blocks)
    (hsurj : ∀ b ∈ blocks, ∃ i, good i ∧ blk i = b)
    (hwd : ∀ i j, good i → good j → blk i = blk j → β i = β j)
    (htop : ∀ i, good i → IsTopCycOn ρ K n (β i))
    (hind : ∀ (s : Finset ι) (y : ι → ℤ), (∀ i ∈ s, good i) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → blk i ≠ blk j) → ∑ i ∈ s, (y i : ℚ) • β i = 0 → ∀ i ∈ s, y i = 0)
    (hspan : ∀ z, IsTopCycOn ρ K n z →
      ∃ (s : Finset ι) (y : ι → ℤ), (∀ i ∈ s, good i) ∧ z = ∑ i ∈ s, (y i : ℚ) • β i)
    (hact_good : ∀ w i, good i → good (act w i))
    (hact_blk : ∀ w i, good i → blk (act w i) = actB cs w (blk i))
    (hlaw : ∀ w i, good i → P1HOM.actCh cs w (β i) = (-1 : ℚ) ^ cs.length w • β (act w i))
    (hdiag : ∀ i, good i → ∀ S ∈ blk i, S.card = n → β i S ≠ 0)
    (htri : ∀ i, good i → ∀ a ∈ blocks, a ≠ blk i → ¬ key a < key (blk i) →
      ∀ S ∈ a, S.card = n → β i S = 0)
    (hfacet : ∀ b ∈ blocks, ∀ S ∈ b, ∃ U ∈ b, U.card = n ∧ S ⊆ U)
    (hproper : ∀ b ∈ blocks, b.Nonempty)
    (hfull : ∀ c, relativeTop ρ K σ n c → ∃ z, IsTopCycOn ρ K n z ∧ restrictTo σ z = c)
    (hpre : ∀ b ∈ blocks, ∀ c, relativeTop ρ K σ n c →
      (∀ S, c S ≠ 0 → ∃ a ∈ blocks, S ∈ a ∧ key a < key b) →
      ∃ z, IsTopCycOn ρ K n z ∧ restrictTo σ z = c ∧
        ∀ S, z S ≠ 0 → ∃ a ∈ blocks, S ∈ a ∧ key a < key b) :
    ∃ L : (Block B →₀ ℤ) →ₗ[ℤ] Chain B,
      Set.InjOn L (Finsupp.supported ℤ ℤ blocks : Set (Block B →₀ ℤ)) ∧
      (∀ z, z ∈ L '' (Finsupp.supported ℤ ℤ blocks : Set (Block B →₀ ℤ)) ↔ IsTopCycOn ρ K n z) ∧
      (∀ w t, t ∈ Finsupp.supported ℤ ℤ blocks → L (twistBlocks cs w t) = P1HOM.actCh cs w (L t)) ∧
      Set.InjOn ((restrictTo σ).comp L)
        (Finsupp.supported ℤ ℤ {b | b ∈ blocks ∧ InClosure σ b} : Set (Block B →₀ ℤ)) ∧
      (∀ z, relativeTop ρ K σ n z → z ∈ ((restrictTo σ).comp L) ''
        (Finsupp.supported ℤ ℤ {b | b ∈ blocks ∧ InClosure σ b} : Set (Block B →₀ ℤ))) := by
  classical
  choose! idx hidx using hsurj
  let v : Block B → Chain B := fun b => β (idx b)
  let L : (Block B →₀ ℤ) →ₗ[ℤ] Chain B := Finsupp.linearCombination ℤ v
  have hvb (i : ι) (hi : good i) : v (blk i) = β i := by
    have h := hidx (blk i) (hblk i hi)
    exact hwd _ _ h.1 hi h.2
  have hLs (b : Block B) : L (Finsupp.single b 1) = v b := by
    simp [L, Finsupp.linearCombination_single]
  have hLt (t : Block B →₀ ℤ) : L t = ∑ b ∈ t.support, t b • v b := by
    simp [L, Finsupp.linearCombination_apply, Finsupp.sum]
  have hvtop (b : Block B) (hb : b ∈ blocks) : IsTopCycOn ρ K n (v b) := htop _ (hidx b hb).1
  -- the image of the supported combinations is the group of integral top cycles
  have hL : ∀ z, z ∈ L '' (Finsupp.supported ℤ ℤ blocks : Set (Block B →₀ ℤ)) ↔ IsTopCycOn ρ K n z := by
    intro z
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [hLt]
      exact topCyc_sum ρ _ _ _ (fun b hb => hvtop b ((Finsupp.mem_supported ℤ t).mp ht hb))
    · intro hz
      obtain ⟨s, y, hs, rfl⟩ := hspan z hz
      refine ⟨∑ i ∈ s, Finsupp.single (blk i) (y i), ?_, ?_⟩
      · exact Submodule.sum_mem _ fun i hi => Finsupp.single_mem_supported ℤ (y i) (hblk i (hs i hi))
      · rw [map_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have e : L (Finsupp.single (blk i) (y i)) = y i • v (blk i) := by
          simp only [L, Finsupp.linearCombination_single]
        rw [e, hvb i (hs i hi)]
        funext S
        simp [zsmul_eq_mul]
  -- injectivity on the supported combinations
  have hLi : Set.InjOn L (Finsupp.supported ℤ ℤ blocks : Set (Block B →₀ ℤ)) := by
    intro t ht u hu he
    have hd : t - u ∈ Finsupp.supported ℤ ℤ blocks := Submodule.sub_mem _ ht hu
    have h0 : L (t - u) = 0 := by rw [map_sub, he, sub_self]
    suffices hz : t - u = 0 from sub_eq_zero.mp hz
    generalize t - u = d at hd h0
    have hdb : ∀ b ∈ d.support, b ∈ blocks := fun b hb => (Finsupp.mem_supported ℤ d).mp hd hb
    have hinj : Set.InjOn idx (d.support : Set (Block B)) := by
      intro a ha b hb hab
      have h1 := (hidx a (hdb a ha)).2
      have h2 := (hidx b (hdb b hb)).2
      rw [← h1, ← h2, hab]
    have hsum : ∑ i ∈ d.support.image idx, ((d (blk i) : ℤ) : ℚ) • β i = 0 := by
      rw [Finset.sum_image hinj]
      have e : ∑ b ∈ d.support, ((d (blk (idx b)) : ℤ) : ℚ) • β (idx b) = L d := by
        rw [hLt]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [(hidx b (hdb b hb)).2]
        funext S
        simp [v, zsmul_eq_mul]
      rw [e, h0]
    have hgood : ∀ i ∈ d.support.image idx, good i := by
      intro i hi
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hi
      exact (hidx b (hdb b hb)).1
    have hdist : ∀ i ∈ d.support.image idx, ∀ j ∈ d.support.image idx, i ≠ j → blk i ≠ blk j := by
      intro i hi j hj hij hbl
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
      apply hij
      rw [(hidx a (hdb a ha)).2, (hidx b (hdb b hb)).2] at hbl
      rw [hbl]
    have hy := hind (d.support.image idx) (fun i => d (blk i)) hgood hdist hsum
    ext b
    by_contra hne
    have hb : b ∈ d.support := Finsupp.mem_support_iff.mpr (by simpa using hne)
    have h1 : d (blk (idx b)) = 0 := hy (idx b) (Finset.mem_image_of_mem idx hb)
    rw [(hidx b (hdb b hb)).2] at h1
    exact hne (by simpa using h1)
  -- equivariance
  have hLa : ∀ w t, t ∈ Finsupp.supported ℤ ℤ blocks →
      L (twistBlocks cs w t) = P1HOM.actCh cs w (L t) := by
    intro w t ht
    have htb : ∀ b ∈ t.support, b ∈ blocks := fun b hb => (Finsupp.mem_supported ℤ t).mp ht hb
    have e0 : L (twistBlocks cs w t) = (-1 : ℤ) ^ cs.length w • L (Finsupp.mapDomain (actB cs w) t) := by
      rw [twistBlocks_apply]
      exact L.map_smul _ _
    have e1 : L (Finsupp.mapDomain (actB cs w) t) = ∑ b ∈ t.support, t b • v (actB cs w b) := by
      show Finsupp.linearCombination ℤ v (Finsupp.mapDomain (actB cs w) t) = _
      rw [Finsupp.linearCombination_mapDomain]
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, Function.comp_apply]
    rw [e0, e1, hLt]
    funext S
    simp only [P1HOM.actCh, Pi.smul_apply, Finset.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    obtain ⟨hg, hbl⟩ := hidx b (htb b hb)
    have h1 : v (actB cs w b) = β (act w (idx b)) := by
      have h := hvb _ (hact_good w _ hg)
      rw [hact_blk w _ hg, hbl] at h
      exact h
    have h2 : P1HOM.actCh cs w (v b) = (-1 : ℚ) ^ cs.length w • β (act w (idx b)) := hlaw w _ hg
    have h3 := congrFun h2 S
    simp only [P1HOM.actCh, Pi.smul_apply] at h3
    rw [h1, h3]
    simp only [zsmul_eq_mul, smul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    ring
  -- the rank of a block: the number of blocks with a smaller key
  let rank : Block B → ℕ := fun b => ((K.powerset).filter fun a => a ∈ blocks ∧ key a < key b).card
  have hmemK (a : Block B) (ha : a ∈ blocks) : a ∈ K.powerset := Finset.mem_powerset.mpr (hsub a ha)
  have R1 : ∀ a ∈ blocks, ∀ b ∈ blocks, key a < key b → rank a < rank b := by
    intro a ha b hb hab
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro c hc
      obtain ⟨hcK, hc1, hc2⟩ := Finset.mem_filter.mp hc
      exact Finset.mem_filter.mpr ⟨hcK, hc1, lt_trans hc2 hab⟩
    · intro e
      have h : a ∈ (K.powerset).filter fun c => c ∈ blocks ∧ key c < key b :=
        Finset.mem_filter.mpr ⟨hmemK a ha, ha, hab⟩
      rw [← e] at h
      exact lt_irrefl _ (Finset.mem_filter.mp h).2.2
  have R3 : ∀ a ∈ blocks, ∀ b ∈ blocks, ¬ key a < key b → rank b ≤ rank a := by
    intro a ha b hb hab
    apply Finset.card_le_card
    intro c hc
    obtain ⟨hcK, hc1, hc2⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨hcK, hc1, lt_of_lt_of_le hc2 (not_lt.mp hab)⟩
  have hdiag' : ∀ b ∈ blocks, ∀ S ∈ b, S.card = n → L (Finsupp.single b 1) S ≠ 0 := by
    intro b hb S hS hc
    rw [hLs]
    obtain ⟨hg, hbl⟩ := hidx b hb
    exact hdiag _ hg S (by rw [hbl]; exact hS) hc
  have htri' : ∀ b ∈ blocks, ∀ a ∈ blocks, b ≠ a → rank b ≤ rank a →
      ∀ S ∈ a, S.card = n → L (Finsupp.single b 1) S = 0 := by
    intro b hb a ha hne hr S hS hc
    rw [hLs]
    obtain ⟨hg, hbl⟩ := hidx b hb
    refine htri _ hg a ha (by rw [hbl]; exact fun h => hne h.symm) ?_ S hS hc
    rw [hbl]
    exact fun h => absurd (R1 a ha b hb h) (not_lt.mpr hr)
  have hstage' : ∀ b ∈ blocks, ∀ c, relativeTop ρ K σ n c →
      (∀ a ∈ blocks, rank b ≤ rank a → ∀ S ∈ a, S.card = n → c S = 0) →
      ∃ z, IsTopCycOn ρ K n z ∧ restrictTo σ z = c ∧
        ∀ a ∈ blocks, rank b ≤ rank a → ∀ S ∈ a, S.card = n → z S = 0 := by
    intro b hb c hc hzero
    obtain ⟨z, hz, hres, hsupp⟩ := hpre b hb c hc (by
      intro S hS
      obtain ⟨hSK, hcard, _⟩ := hc.1 S hS
      obtain ⟨a, ha, hSa⟩ := hcover S hSK
      refine ⟨a, ha, hSa, ?_⟩
      by_contra hlt
      exact hS (hzero a ha (R3 a ha b hb hlt) S hSa hcard))
    refine ⟨z, hz, hres, ?_⟩
    intro a ha hr S hSa hcard
    by_contra hS
    obtain ⟨a', ha', hSa', hlt⟩ := hsupp S hS
    have e := hdisj a ha a' ha' S hSa hSa'
    subst e
    exact absurd (R1 a ha b hb hlt) (not_lt.mpr hr)
  obtain ⟨hπi, hπ⟩ := projectionOfFiltration ρ K σ n blocks L rank hL hdiag' hfacet hproper htri' hfull hstage'
  exact ⟨L, hLi, hL, hLa, hπi, hπ⟩

end BasisData

section FullData

open private HXP1HOMAux.aB_on_facet HXP1HOMAux.aB_other_cluster from Library.Steps.P1hom

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

private theorem pfLabels {cs : CoxeterSystem M W} (χ : Bicolouring cs) (f : Finset ((B →₀ ℝ) × ℕ)) (z : W) :
    (pf χ f z).image P1HOM.labV = f := by
  classical
  ext a
  simp only [pf, Finset.mem_image]
  constructor
  · rintro ⟨x, ⟨b, hb, rfl⟩, rfl⟩
    exact hb
  · intro ha
    exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩

private theorem pfLabels_eq {cs : CoxeterSystem M W} {χ : Bicolouring cs} {f g : Finset ((B →₀ ℝ) × ℕ)}
    {x y : W} (h : pf χ f x = pf χ g y) : f = g := by
  rw [← pfLabels χ f x, ← pfLabels χ g y, h]

private theorem facetOfBlock {cs : CoxeterSystem M W} (χ : Bicolouring cs) {D C : Finset ((B →₀ ℝ) × ℕ)}
    {u : W} (hC : C.card = Fintype.card B) {S : Face B} (hS : S ∈ P1BLK.parkBlock cs χ D C u)
    (hcard : S.card = Fintype.card B) : ∃ v ∈ P1C53B.WF cs χ D, S = pf χ C (u * v) := by
  classical
  unfold P1BLK.parkBlock at hS
  obtain ⟨⟨f, v⟩, hp, rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨hf, hv⟩ := Finset.mem_product.mp hp
  have hfC : f ⊆ C := Finset.mem_powerset.mp (Finset.mem_filter.mp hf).1
  have hfc : f = C := Finset.eq_of_subset_of_card_le hfC (le_of_eq (by rw [hC, ← hcard, cardParkingFace]))
  exact ⟨v, hv, by rw [hfc]⟩

private theorem faceInFacet {cs : CoxeterSystem M W} (χ : Bicolouring cs) {D C : Finset ((B →₀ ℝ) × ℕ)}
    {u : W} (hDC : D ⊆ C) {S : Face B} (hS : S ∈ P1BLK.parkBlock cs χ D C u) :
    ∃ v ∈ P1C53B.WF cs χ D, S ⊆ pf χ C (u * v) ∧ pf χ C (u * v) ∈ P1BLK.parkBlock cs χ D C u := by
  classical
  unfold P1BLK.parkBlock at hS ⊢
  obtain ⟨⟨f, v⟩, hp, rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨hf, hv⟩ := Finset.mem_product.mp hp
  have hfC : f ⊆ C := Finset.mem_powerset.mp (Finset.mem_filter.mp hf).1
  refine ⟨v, hv, ?_, Finset.mem_image.mpr ⟨(C, v), Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl C), hDC⟩, hv⟩, rfl⟩⟩
  unfold pf
  exact Finset.image_subset_image hfC

private theorem fullData [DecidableEq B] (cs : CoxeterSystem M W) (hir : IsIrreducible M)
    (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (ρ ρ' : LabelOrder B) (hρ : IsLabOrd cs χ m ρ)
    (hρ' : IsLabOrd cs (P1T51B.swapC χ) m ρ') {σ : Face B} (hσ : σ ∈ cpfL cs χ m) (hne : σ.Nonempty) :
    ∃ L : (Block B →₀ ℤ) →ₗ[ℤ] Chain B,
      Set.InjOn L (Finsupp.supported ℤ ℤ (P1BLC.blkF cs χ m ρ (fun _ => True)) : Set (Block B →₀ ℤ)) ∧
      (∀ z, z ∈ L '' (Finsupp.supported ℤ ℤ (P1BLC.blkF cs χ m ρ (fun _ => True)) : Set (Block B →₀ ℤ)) ↔
        IsTopCycOn ρ (cpfL cs χ m) (Fintype.card B) z) ∧
      (∀ w t, t ∈ Finsupp.supported ℤ ℤ (P1BLC.blkF cs χ m ρ (fun _ => True)) →
        L (twistBlocks cs w t) = P1HOM.actCh cs w (L t)) ∧
      Set.InjOn ((restrictTo σ).comp L)
        (Finsupp.supported ℤ ℤ {b | b ∈ P1BLC.blkF cs χ m ρ (fun _ => True) ∧ InClosure σ b} :
          Set (Block B →₀ ℤ)) ∧
      (∀ z, relativeTop ρ (cpfL cs χ m) σ (Fintype.card B) z → z ∈ ((restrictTo σ).comp L) ''
        (Finsupp.supported ℤ ℤ {b | b ∈ P1BLC.blkF cs χ m ρ (fun _ => True) ∧ InClosure σ b} :
          Set (Block B →₀ ℤ))) := by
  classical
  have hB := P1BLK.unitProof_P1BLK.2.1 B W M cs hir χ m hm ρ hρ
  obtain ⟨⟨d0, d, xx, β, hspec⟩, hallZ⟩ := (P1I72.unitProof_P1I72 B W M cs hir χ m hm ρ hρ ρ' hρ').1
  have hZ := hallZ d0 d xx β hspec
  have hcov := fullBlockCover cs hir χ m hm ρ hρ
  have hDC (C : Finset ((B →₀ ℝ) × ℕ)) : Dset χ m ρ C ⊆ C := Finset.filter_subset _ _
  have hmin : ∀ C u, IsCl χ m C → pf χ (Dset χ m ρ C) u ∈ P1BLK.parkBlock cs χ (Dset χ m ρ C) C u :=
    fun C u hC => (hB.2.2.2.2.2.1 C u hC).1
  have hsame : ∀ C C' u u', IsCl χ m C → IsCl χ m C' →
      P1BLK.parkBlock cs χ (Dset χ m ρ C) C u = P1BLK.parkBlock cs χ (Dset χ m ρ C') C' u' →
      C = C' ∧ u⁻¹ * u' ∈ P1C53B.WF cs χ (Dset χ m ρ C) := by
    intro C C' u u' hC hC' h
    have h1 := (hB.2.2.1 C C' u u' _ hC hC' (hmin C u hC) (h ▸ hmin C u hC)).1
    subst h1
    exact ⟨rfl, (hB.2.2.2.1 C u u' hC).mp h⟩
  let clOf : Block B → Finset ((B →₀ ℝ) × ℕ) := fun b =>
    if h : ∃ p : Finset ((B →₀ ℝ) × ℕ) × W, IsCl χ m p.1 ∧
        P1BLK.parkBlock cs χ (Dset χ m ρ p.1) p.1 p.2 = b then h.choose.1 else ∅
  have hclOf : ∀ C u, IsCl χ m C → clOf (P1BLK.parkBlock cs χ (Dset χ m ρ C) C u) = C := by
    intro C u hC
    have h : ∃ p : Finset ((B →₀ ℝ) × ℕ) × W, IsCl χ m p.1 ∧
        P1BLK.parkBlock cs χ (Dset χ m ρ p.1) p.1 p.2 = P1BLK.parkBlock cs χ (Dset χ m ρ C) C u :=
      ⟨(C, u), hC, rfl⟩
    simp only [clOf, dif_pos h]
    exact (hsame _ _ _ _ h.choose_spec.1 hC h.choose_spec.2).1
  have hnotBefore : ∀ (C C' : Finset ((B →₀ ℝ) × ℕ)) (z : W), ¬ lexLt ρ C' C →
      pf χ C' z ∉ P1HOM.facBefore χ ρ (IsCl χ m) C := by
    intro C C' z hnlt hmem
    obtain ⟨C'', z', _, hlt, he⟩ := hmem
    have e := pfLabels_eq he
    subst e
    exact hnlt hlt
  have hβa : ∀ C u (C' : Finset ((B →₀ ℝ) × ℕ)) (z : W), IsCl χ m C → ¬ lexLt ρ C' C →
      β C u (pf χ C' z) = P1HOM.aB cs χ m ρ C u (pf χ C' z) := by
    intro C u C' z hC hnlt
    by_contra hne'
    exact hnotBefore C C' z hnlt ((hZ.1 C hC).2.2.1 u (pf χ C' z) (sub_ne_zero.mpr hne'))
  refine dataOfBasis (ι := Finset ((B →₀ ℝ) × ℕ) × W) cs ρ σ (Fintype.card B)
    (P1BLC.blkF cs χ m ρ (fun _ => True)) hcov.2 hcov.1 ?hdisj
    (fun p => IsCl χ m p.1) (fun p => P1BLK.parkBlock cs χ (Dset χ m ρ p.1) p.1 p.2)
    (fun p => β p.1 p.2) (fun w p => (p.1, w * p.2)) (fun b => ((clOf b).image ρ).sort (· ≤ ·))
    ?hblk ?hsurj ?hwd ?htop ?hind ?hspan ?hactg ?hactb ?hlaw ?hdiag ?htri ?hfacet ?hproper ?hfull ?hpre
  case hdisj =>
    rintro a ⟨C, u, hC, rfl, -⟩ b ⟨C', u', hC', rfl, -⟩ S hSa hSb
    exact (hB.2.2.1 C C' u u' S hC hC' hSa hSb).2
  case hblk =>
    rintro ⟨C, u⟩ hC
    exact ⟨C, u, hC, rfl, trivial⟩
  case hsurj =>
    rintro b ⟨C, u, hC, rfl, -⟩
    exact ⟨(C, u), hC, rfl⟩
  case hwd =>
    rintro ⟨C, u⟩ ⟨C', u'⟩ hC hC' h
    replace hC : IsCl χ m C := hC
    obtain ⟨h1, h2⟩ := hsame C C' u u' hC hC' h
    subst h1
    exact (hZ.1 C hC).2.1 u u' h2
  case htop =>
    rintro ⟨C, u⟩ hC
    have h := (hZ.1 C hC).2.2.2.1 u
    exact (fullCycleBridge cs χ m ρ _).mp ⟨h.2, h.1⟩
  case hind =>
    intro s y hs hdist hsum
    refine hZ.2.1 s y hs ?_ hsum
    rintro ⟨C, u⟩ hp ⟨C', u'⟩ hq hpq ⟨h1, h2⟩
    apply hdist _ hp _ hq hpq
    replace h1 : C = C' := h1
    replace h2 : u⁻¹ * u' ∈ P1C53B.WF cs χ (Dset χ m ρ C) := h2
    show P1BLK.parkBlock cs χ (Dset χ m ρ C) C u = P1BLK.parkBlock cs χ (Dset χ m ρ C') C' u'
    subst h1
    exact (hB.2.2.2.1 C u u' (hs _ hp)).mpr h2
  case hspan =>
    intro z hz
    have h := (fullCycleBridge cs χ m ρ z).mpr hz
    obtain ⟨s, y, hs, he⟩ := hZ.2.2 z h.2 h.1
    exact ⟨s, y, hs, he⟩
  case hactg =>
    intro w p hp
    exact hp
  case hactb =>
    rintro w ⟨C, u⟩ hC
    exact hB.2.2.2.2.1 C u w hC
  case hlaw =>
    rintro w ⟨C, u⟩ hC
    exact (hZ.1 C hC).2.2.2.2 u w
  case hdiag =>
    rintro ⟨C, u⟩ hC S hS hcard
    replace hC : IsCl χ m C := hC
    replace hS : S ∈ P1BLK.parkBlock cs χ (Dset χ m ρ C) C u := hS
    show β C u S ≠ 0
    obtain ⟨v, hv, rfl⟩ := facetOfBlock χ hC.2 hS hcard
    rw [hβa C u C (u * v) hC (fun h => lt_irrefl _ (List.lex_lt.mp h)),
      HXP1HOMAux.aB_on_facet hir hm hρ hC u (u * v)]
    simp [hv]
  case htri =>
    rintro ⟨C, u⟩ hC a ⟨C', u', hC', rfl, -⟩ hne' hkey S hS hcard
    replace hC : IsCl χ m C := hC
    replace hne' : P1BLK.parkBlock cs χ (Dset χ m ρ C') C' u' ≠ P1BLK.parkBlock cs χ (Dset χ m ρ C) C u := hne'
    replace hkey : ¬ ((clOf (P1BLK.parkBlock cs χ (Dset χ m ρ C') C' u')).image ρ).sort (· ≤ ·) <
        ((clOf (P1BLK.parkBlock cs χ (Dset χ m ρ C) C u)).image ρ).sort (· ≤ ·) := hkey
    show β C u S = 0
    rw [hclOf C' u' hC', hclOf C u hC] at hkey
    have hnlt : ¬ lexLt ρ C' C := fun h => hkey (List.lex_lt.mp h)
    obtain ⟨v', hv', rfl⟩ := facetOfBlock χ hC'.2 hS hcard
    rw [hβa C u C' (u' * v') hC hnlt]
    by_cases hCC : C' = C
    · subst C'
      rw [HXP1HOMAux.aB_on_facet hir hm hρ hC u (u' * v'), if_neg]
      intro hin
      apply hne'
      have e1 := (hB.2.2.2.1 C u (u' * v') hC).mpr hin
      have e2 := (hB.2.2.2.1 C u' (u' * v') hC).mpr (by rw [inv_mul_cancel_left]; exact hv')
      exact e2.trans e1.symm
    · exact HXP1HOMAux.aB_other_cluster hCC u (u' * v')
  case hfacet =>
    rintro b ⟨C, u, hC, rfl, -⟩ S hS
    obtain ⟨v, -, hsub, hmem⟩ := faceInFacet χ (hDC C) hS
    exact ⟨_, hmem, (cardParkingFace χ C (u * v)).trans hC.2, hsub⟩
  case hproper =>
    rintro b ⟨C, u, hC, rfl, -⟩
    exact ⟨_, hmin C u hC⟩
  case hfull =>
    intro c hc
    obtain ⟨⟨N, Cs, ws, hlist⟩, hall⟩ := P1TRSL.unitProof_P1TRSL.1 B W M cs χ m hm ρ hρ
    obtain ⟨⟨k, hsh, hp⟩, _⟩ := (hall N Cs ws hlist).2 σ hσ hne
    exact relativeLiftsInShelling ρ (P1FCP.cpfL_isComplex cs χ m) hsh hne hp
      (fun _ h => rankOnFullFace hρ h) hc
  case hpre =>
    rintro b ⟨C₀, u₀, hC₀, rfl, -⟩ c hc hsupp
    obtain ⟨z, hz, hres, hzs⟩ := fullPrefixLift cs hir χ m hm ρ hρ C₀ hσ hne hc (by
      intro S hS
      obtain ⟨a, ⟨C', u', hC', rfl, -⟩, hSa, hlt⟩ := hsupp S hS
      replace hlt : ((clOf (P1BLK.parkBlock cs χ (Dset χ m ρ C') C' u')).image ρ).sort (· ≤ ·) <
          ((clOf (P1BLK.parkBlock cs χ (Dset χ m ρ C₀) C₀ u₀)).image ρ).sort (· ≤ ·) := hlt
      rw [hclOf C' u' hC', hclOf C₀ u₀ hC₀] at hlt
      obtain ⟨v, -, hsub, -⟩ := faceInFacet χ (hDC C') hSa
      exact ⟨C', u' * v, hC', List.lex_lt.mpr hlt, hsub⟩)
    refine ⟨z, hz, hres, ?_⟩
    intro S hS
    obtain ⟨C, w, hC, hlt, hsub⟩ := hzs S hS
    have hcard := (hz.1 S hS).2
    have hSeq : S = pf χ C w :=
      Finset.eq_of_subset_of_card_le hsub (le_of_eq (by rw [cardParkingFace, hC.2, hcard]))
    obtain ⟨a, ha, hSa⟩ := hcov.1 S (hz.1 S hS).1
    obtain ⟨C', u', hC', rfl, -⟩ := ha
    obtain ⟨v', -, he⟩ := facetOfBlock χ hC'.2 hSa hcard
    have hCC : C = C' := pfLabels_eq (hSeq.symm.trans he)
    refine ⟨_, ⟨C', u', hC', rfl, trivial⟩, hSa, ?_⟩
    show ((clOf (P1BLK.parkBlock cs χ (Dset χ m ρ C') C' u')).image ρ).sort (· ≤ ·) <
      ((clOf (P1BLK.parkBlock cs χ (Dset χ m ρ C₀) C₀ u₀)).image ρ).sort (· ≤ ·)
    rw [hclOf C' u' hC', hclOf C₀ u₀ hC₀, ← hCC]
    exact List.lex_lt.mp hlt

private theorem posData (cs : CoxeterSystem M W) (hir : IsIrreducible M)
    (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (ρ ρ' : LabelOrder B) (hρ : IsLabOrd cs χ m ρ)
    (hρ' : IsLabOrd cs (P1T51B.swapC χ) m ρ') {σ : Face B} (hσ : σ ∈ P1T51B.cpfPos cs χ m)
    (hne : σ.Nonempty) :
    ∃ L : (Block B →₀ ℤ) →ₗ[ℤ] Chain B,
      Set.InjOn L (Finsupp.supported ℤ ℤ (P1BLC.blkP cs χ m ρ' (fun _ => True)) : Set (Block B →₀ ℤ)) ∧
      (∀ z, z ∈ L '' (Finsupp.supported ℤ ℤ (P1BLC.blkP cs χ m ρ' (fun _ => True)) : Set (Block B →₀ ℤ)) ↔
        IsTopCycOn ρ (P1T51B.cpfPos cs χ m) (Fintype.card B) z) ∧
      (∀ w t, t ∈ Finsupp.supported ℤ ℤ (P1BLC.blkP cs χ m ρ' (fun _ => True)) →
        L (twistBlocks cs w t) = P1HOM.actCh cs w (L t)) ∧
      Set.InjOn ((restrictTo σ).comp L)
        (Finsupp.supported ℤ ℤ {b | b ∈ P1BLC.blkP cs χ m ρ' (fun _ => True) ∧ InClosure σ b} :
          Set (Block B →₀ ℤ)) ∧
      (∀ z, relativeTop ρ (P1T51B.cpfPos cs χ m) σ (Fintype.card B) z → z ∈ ((restrictTo σ).comp L) ''
        (Finsupp.supported ℤ ℤ {b | b ∈ P1BLC.blkP cs χ m ρ' (fun _ => True) ∧ InClosure σ b} :
          Set (Block B →₀ ℤ))) := by
  classical
  have hc2 : χ.prod false * χ.prod false = 1 := HXP1T51BAux.Half.prod_mul_self χ false
  have hcinv : (χ.prod false)⁻¹ = χ.prod false := inv_eq_of_mul_eq_one_right hc2
  have hcc : ∀ y : W, χ.prod false * (χ.prod false * y) = y := fun y => by
    rw [← mul_assoc, hc2, one_mul]
  have hconj : ∀ x y : W, (x * χ.prod false)⁻¹ * (y * χ.prod false) =
      χ.prod false * (x⁻¹ * y) * χ.prod false := by
    intro x y
    rw [mul_inv_rev, hcinv]
    simp only [mul_assoc]
  have hBP := P1BLK.unitProof_P1BLK.2.2 B W M cs hir χ m hm ρ' hρ'
  obtain ⟨Φ, hFr, ⟨β, -, hwdP, htriP, htopP, hlawP, hindP, hspanP⟩, -, -, -⟩ :=
    P1C14T.unitProof_P1C14T B W M cs hir χ m hm ρ hρ ρ' hρ'
  have hcov := posBlockCover cs hir χ m hm ρ' hρ'
  have hDP (C : Finset ((B →₀ ℝ) × ℕ)) : P1BLK.Dpos χ m ρ' C ⊆ C :=
    fun x hx => (Finset.mem_filter.mp hx).1
  have hFamOf : ∀ C, (IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) →
      P1HOM.Fam χ m (C.image (P1T51B.H χ m)) :=
    fun C hC => ⟨C, hC, by ext a; simp only [Finset.mem_image]⟩
  have hΦpf : ∀ C z, (IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) →
      Φ (pf χ C z) = pf (P1T51B.swapC χ) (C.image (P1T51B.H χ m)) (z * χ.prod false) := by
    intro C z hC
    rw [hFr.2 C z hC.1.1 hC.2]
    congr 1
    first
    | (ext a; simp only [Finset.mem_image])
    | skip
  have hminP : ∀ C u, (IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) →
      pf χ (P1BLK.Dpos χ m ρ' C) u ∈ P1BLK.parkBlock cs χ (P1BLK.Dpos χ m ρ' C) C u :=
    fun C u hC => (hBP.2.2.2.2.2.2.2.1 C u hC).1
  have hsameP : ∀ C C' u u', (IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) →
      (IsCl χ m C' ∧ ∀ a ∈ C', a.1 ∈ positiveRoots cs) →
      P1BLK.parkBlock cs χ (P1BLK.Dpos χ m ρ' C) C u = P1BLK.parkBlock cs χ (P1BLK.Dpos χ m ρ' C') C' u' →
      C = C' ∧ u⁻¹ * u' ∈ P1C53B.WF cs χ (P1BLK.Dpos χ m ρ' C) := by
    intro C C' u u' hC hC' h
    have h1 := (hBP.2.2.2.2.1 C C' u u' _ hC hC' (hminP C u hC) (h ▸ hminP C u hC)).1
    subst h1
    exact ⟨rfl, (hBP.2.2.2.2.2.1 C u u' hC).mp h⟩
  have hWF : ∀ C, (IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) → ∀ x : W,
      x ∈ P1C53B.WF cs χ (P1BLK.Dpos χ m ρ' C) ↔
        χ.prod false * x * χ.prod false ∈
          P1C53B.WF cs (P1T51B.swapC χ) (Dset (P1T51B.swapC χ) m ρ' (C.image (P1T51B.H χ m))) := by
    intro C hC x
    rw [hBP.1 C hC, Finset.mem_image]
    constructor
    · rintro ⟨g, hg, rfl⟩
      simpa only [mul_assoc, hcc, hc2, mul_one] using hg
    · intro h
      exact ⟨_, h, by simp only [mul_assoc, hcc, hc2, mul_one]⟩
  have Hinj : ∀ {C₁ C : Finset ((B →₀ ℝ) × ℕ)}, (IsCl χ m C₁ ∧ ∀ a ∈ C₁, a.1 ∈ positiveRoots cs) →
      (IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) →
      C₁.image (P1T51B.H χ m) = C.image (P1T51B.H χ m) → C₁ = C := by
    intro C₁ C h1 h2 he
    have hx := HXP1T51BAux.P1MIN3.cl_sub_labels h1.1
    have hy := HXP1T51BAux.P1MIN3.cl_sub_labels h2.1
    exact le_antisymm ((HXP1T51BAux.halfStep_image_subset χ hm hx hy).mp (le_of_eq he))
      ((HXP1T51BAux.halfStep_image_subset χ hm hy hx).mp (le_of_eq he.symm))
  have hClK : ∀ C, (IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) →
      IsCl (P1T51B.swapC χ) m (C.image (P1T51B.H χ m)) := fun C hC =>
    (HXP1T51BAux.halfStep_cluster_iff χ hm (HXP1T51BAux.P1MIN3.cl_sub_labels hC.1)).mpr hC.1
  have orientNe : ∀ S, P1FRT.orientSgn χ m ρ ρ' S ≠ 0 := by
    intro S
    unfold P1FRT.orientSgn
    exact pow_ne_zero _ (by norm_num)
  have hnotBeforeK : ∀ (C C' : Finset ((B →₀ ℝ) × ℕ)) (z : W), ¬ lexLt ρ' C' C →
      pf (P1T51B.swapC χ) C' z ∉ P1HOM.facBefore (P1T51B.swapC χ) ρ' (P1HOM.Fam χ m) C := by
    intro C C' z hnlt hmem
    obtain ⟨C'', z', _, hlt, he⟩ := hmem
    have e := pfLabels_eq he
    subst e
    exact hnlt hlt
  have hβpull : ∀ C u S, (IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) → S ∈ P1T51B.cpfPos cs χ m →
      Φ S ∉ P1HOM.facBefore (P1T51B.swapC χ) ρ' (P1HOM.Fam χ m) (C.image (P1T51B.H χ m)) →
      β (C.image (P1T51B.H χ m)) u S =
        P1FRT.orientSgn χ m ρ ρ' S *
          P1HOM.aB cs (P1T51B.swapC χ) m ρ' (C.image (P1T51B.H χ m)) u (Φ S) := by
    intro C u S hC hS hnot
    have hfam : P1HOM.Fam χ m (C.image (P1T51B.H χ m)) := hFamOf C hC
    have h1 : β (C.image (P1T51B.H χ m)) u S =
        P1C14T.pullCh cs χ m Φ (P1FRT.orientSgn χ m ρ ρ')
          (P1HOM.aB cs (P1T51B.swapC χ) m ρ' (C.image (P1T51B.H χ m)) u) S := by
      by_contra hne'
      exact hnot (htriP _ u S hfam (sub_ne_zero.mpr hne')).2
    rw [h1]
    simp only [P1C14T.pullCh, if_pos hS]
  let clOfP : Block B → Finset ((B →₀ ℝ) × ℕ) := fun b =>
    if h : ∃ p : Finset ((B →₀ ℝ) × ℕ) × W, (IsCl χ m p.1 ∧ ∀ a ∈ p.1, a.1 ∈ positiveRoots cs) ∧
        P1BLK.parkBlock cs χ (P1BLK.Dpos χ m ρ' p.1) p.1 p.2 = b then h.choose.1 else ∅
  have hclOfP : ∀ C u, (IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) →
      clOfP (P1BLK.parkBlock cs χ (P1BLK.Dpos χ m ρ' C) C u) = C := by
    intro C u hC
    have h : ∃ p : Finset ((B →₀ ℝ) × ℕ) × W, (IsCl χ m p.1 ∧ ∀ a ∈ p.1, a.1 ∈ positiveRoots cs) ∧
        P1BLK.parkBlock cs χ (P1BLK.Dpos χ m ρ' p.1) p.1 p.2 =
          P1BLK.parkBlock cs χ (P1BLK.Dpos χ m ρ' C) C u := ⟨(C, u), hC, rfl⟩
    simp only [clOfP, dif_pos h]
    exact (hsameP _ _ _ _ h.choose_spec.1 hC h.choose_spec.2).1
  refine dataOfBasis (ι := Finset ((B →₀ ℝ) × ℕ) × W) cs ρ σ (Fintype.card B)
    (P1BLC.blkP cs χ m ρ' (fun _ => True)) hcov.2 hcov.1 ?hdisj
    (fun p => IsCl χ m p.1 ∧ ∀ a ∈ p.1, a.1 ∈ positiveRoots cs)
    (fun p => P1BLK.parkBlock cs χ (P1BLK.Dpos χ m ρ' p.1) p.1 p.2)
    (fun p => β (p.1.image (P1T51B.H χ m)) (p.2 * χ.prod false)) (fun w p => (p.1, w * p.2))
    (fun b => (((clOfP b).image (P1T51B.H χ m)).image ρ').sort (· ≤ ·))
    ?hblk ?hsurj ?hwd ?htop ?hind ?hspan ?hactg ?hactb ?hlaw ?hdiag ?htri ?hfacet ?hproper ?hfull ?hpre
  case hdisj =>
    rintro a ⟨C, u, hC, rfl, -⟩ b ⟨C', u', hC', rfl, -⟩ S hSa hSb
    exact (hBP.2.2.2.2.1 C C' u u' S hC hC' hSa hSb).2
  case hblk =>
    rintro ⟨C, u⟩ hC
    exact ⟨C, u, hC, rfl, trivial⟩
  case hsurj =>
    rintro b ⟨C, u, hC, rfl, -⟩
    exact ⟨(C, u), hC, rfl⟩
  case hwd =>
    rintro ⟨C, u⟩ ⟨C', u'⟩ hC hC' h
    replace hC : IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs := hC
    obtain ⟨h1, h2⟩ := hsameP C C' u u' hC hC' h
    subst h1
    show β (C.image (P1T51B.H χ m)) (u * χ.prod false) = β (C.image (P1T51B.H χ m)) (u' * χ.prod false)
    apply hwdP (C.image (P1T51B.H χ m)) _ _ (hFamOf C hC)
    rw [hconj]
    exact (hWF C hC _).mp h2
  case htop =>
    rintro ⟨C, u⟩ hC
    replace hC : IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs := hC
    exact (positiveCycleBridge cs χ m ρ _).mp
      (htopP (C.image (P1T51B.H χ m)) (u * χ.prod false) (hFamOf C hC))
  case hind =>
    intro s y hs hdist hsum
    let e : Finset ((B →₀ ℝ) × ℕ) × W → Finset ((B →₀ ℝ) × ℕ) × W :=
      fun p => (p.1.image (P1T51B.H χ m), p.2 * χ.prod false)
    have hinj : Set.InjOn e s := by
      rintro ⟨C, u⟩ hi ⟨C', u'⟩ hj he
      have h1 : C.image (P1T51B.H χ m) = C'.image (P1T51B.H χ m) := congrArg Prod.fst he
      have h2 : u * χ.prod false = u' * χ.prod false := congrArg Prod.snd he
      rw [Hinj (C₁ := C) (C := C') (hs _ hi) (hs _ hj) h1, mul_right_cancel h2]
    let y' : Finset ((B →₀ ℝ) × ℕ) × W → ℤ := fun p => ∑ i ∈ s, if e i = p then y i else 0
    have hy' : ∀ i ∈ s, y' (e i) = y i := by
      intro i hi
      simp only [y']
      rw [Finset.sum_eq_single i]
      · simp
      · intro j hj hji
        rw [if_neg]
        intro h
        exact hji (hinj hj hi h)
      · intro h
        exact absurd hi h
    have hfam : ∀ p ∈ s.image e, P1HOM.Fam χ m p.1 := by
      intro p hp
      obtain ⟨⟨C, u⟩, hi, rfl⟩ := Finset.mem_image.mp hp
      exact hFamOf C (hs _ hi)
    have hdist' : ∀ p ∈ s.image e, ∀ q ∈ s.image e, p ≠ q →
        ¬ (p.1 = q.1 ∧ p.2⁻¹ * q.2 ∈
          P1C53B.WF cs (P1T51B.swapC χ) (Dset (P1T51B.swapC χ) m ρ' p.1)) := by
      intro p hp q hq hpq hbe
      obtain ⟨⟨C, u⟩, hi, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨⟨C', u'⟩, hj, rfl⟩ := Finset.mem_image.mp hq
      have hij : (C, u) ≠ (C', u') := fun h => hpq (by rw [h])
      apply hdist _ hi _ hj hij
      obtain ⟨h1, h2⟩ := hbe
      replace h1 : C.image (P1T51B.H χ m) = C'.image (P1T51B.H χ m) := h1
      have hCC := Hinj (C₁ := C) (C := C') (hs _ hi) (hs _ hj) h1
      subst hCC
      replace h2 : (u * χ.prod false)⁻¹ * (u' * χ.prod false) ∈
          P1C53B.WF cs (P1T51B.swapC χ) (Dset (P1T51B.swapC χ) m ρ' (C.image (P1T51B.H χ m))) := h2
      rw [hconj] at h2
      show P1BLK.parkBlock cs χ (P1BLK.Dpos χ m ρ' C) C u = P1BLK.parkBlock cs χ (P1BLK.Dpos χ m ρ' C) C u'
      exact (hBP.2.2.2.2.2.1 C u u' (hs _ hi)).mpr ((hWF C (hs _ hi) _).mpr h2)
    have hsum' : ∑ p ∈ s.image e, (y' p : ℚ) • β p.1 p.2 = 0 := by
      rw [Finset.sum_image hinj]
      refine Eq.trans ?_ hsum
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hy' i hi]
    intro i hi
    rw [← hy' i hi]
    exact hindP (s.image e) y' hfam hdist' hsum' (e i) (Finset.mem_image_of_mem e hi)
  case hspan =>
    intro z hz
    obtain ⟨s', x, hs', he⟩ := hspanP z ((positiveCycleBridge cs χ m ρ z).mpr hz)
    have hs'' : ∀ p ∈ s', ∃ C, (IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) ∧
        p.1 = C.image (P1T51B.H χ m) := by
      intro p hp
      obtain ⟨C, hC, he⟩ := hs' p hp
      exact ⟨C, hC, he.trans (by ext a; simp only [Finset.mem_image])⟩
    choose! g hg using hs''
    let f : Finset ((B →₀ ℝ) × ℕ) × W → Finset ((B →₀ ℝ) × ℕ) × W := fun p => (g p, p.2 * χ.prod false)
    have hef : ∀ p ∈ s', (f p).1.image (P1T51B.H χ m) = p.1 ∧ (f p).2 * χ.prod false = p.2 := by
      intro p hp
      refine ⟨(hg p hp).2.symm, ?_⟩
      show p.2 * χ.prod false * χ.prod false = p.2
      rw [mul_assoc, hc2, mul_one]
    have hfinj : Set.InjOn f s' := by
      intro p hp q hq hpq
      have h1 := hef p hp
      have h2 := hef q hq
      rw [hpq] at h1
      exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)
    refine ⟨s'.image f, fun i => x (i.1.image (P1T51B.H χ m), i.2 * χ.prod false), ?_, ?_⟩
    · intro i hi
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
      exact (hg p hp).1
    · rw [Finset.sum_image hfinj, he]
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨h1, h2⟩ := hef p hp
      show (x p : ℚ) • β p.1 p.2 = (x ((f p).1.image (P1T51B.H χ m), (f p).2 * χ.prod false) : ℚ) •
        β ((f p).1.image (P1T51B.H χ m)) ((f p).2 * χ.prod false)
      rw [h1, h2]
  case hactg =>
    intro w p hp
    exact hp
  case hactb =>
    rintro w ⟨C, u⟩ hC
    exact hBP.2.2.2.2.2.2.1 C u w hC
  case hlaw =>
    rintro w ⟨C, u⟩ hC
    replace hC : IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs := hC
    show P1HOM.actCh cs w (β (C.image (P1T51B.H χ m)) (u * χ.prod false)) =
      (-1 : ℚ) ^ cs.length w • β (C.image (P1T51B.H χ m)) (w * u * χ.prod false)
    rw [hlawP (C.image (P1T51B.H χ m)) (u * χ.prod false) w (hFamOf C hC), mul_assoc]
  case hdiag =>
    rintro ⟨C, u⟩ hC S hS hcard
    replace hC : IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs := hC
    replace hS : S ∈ P1BLK.parkBlock cs χ (P1BLK.Dpos χ m ρ' C) C u := hS
    show β (C.image (P1T51B.H χ m)) (u * χ.prod false) S ≠ 0
    have hSpos : S ∈ P1T51B.cpfPos cs χ m := hBP.2.2.1 C u hC hS
    obtain ⟨v, hv, rfl⟩ := facetOfBlock χ hC.1.2 hS hcard
    have hΦ : Φ (pf χ C (u * v)) =
        pf (P1T51B.swapC χ) (C.image (P1T51B.H χ m)) (u * v * χ.prod false) :=
      hΦpf C (u * v) hC
    rw [hβpull C (u * χ.prod false) _ hC hSpos (by
        rw [hΦ]; exact hnotBeforeK _ _ _ (fun h => lt_irrefl _ (List.lex_lt.mp h))),
      hΦ, HXP1HOMAux.aB_on_facet hir hm hρ' (hClK C hC) (u * χ.prod false) (u * v * χ.prod false)]
    have hg : (u * χ.prod false)⁻¹ * (u * v * χ.prod false) ∈
        P1C53B.WF cs (P1T51B.swapC χ) (Dset (P1T51B.swapC χ) m ρ' (C.image (P1T51B.H χ m))) := by
      rw [hconj, inv_mul_cancel_left]
      exact (hWF C hC v).mp hv
    rw [if_pos hg]
    exact mul_ne_zero (orientNe _) (by simp)
  case htri =>
    rintro ⟨C, u⟩ hC a ⟨C₁, u₁, hC₁, rfl, -⟩ hne' hkey S hS hcard
    replace hC : IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs := hC
    replace hne' : P1BLK.parkBlock cs χ (P1BLK.Dpos χ m ρ' C₁) C₁ u₁ ≠
        P1BLK.parkBlock cs χ (P1BLK.Dpos χ m ρ' C) C u := hne'
    replace hkey : ¬ (((clOfP (P1BLK.parkBlock cs χ (P1BLK.Dpos χ m ρ' C₁) C₁ u₁)).image
          (P1T51B.H χ m)).image ρ').sort (· ≤ ·) <
        (((clOfP (P1BLK.parkBlock cs χ (P1BLK.Dpos χ m ρ' C) C u)).image
          (P1T51B.H χ m)).image ρ').sort (· ≤ ·) := hkey
    show β (C.image (P1T51B.H χ m)) (u * χ.prod false) S = 0
    rw [hclOfP C₁ u₁ hC₁, hclOfP C u hC] at hkey
    have hnlt : ¬ lexLt ρ' (C₁.image (P1T51B.H χ m)) (C.image (P1T51B.H χ m)) :=
      fun h => hkey (List.lex_lt.mp h)
    have hSpos : S ∈ P1T51B.cpfPos cs χ m := hBP.2.2.1 C₁ u₁ hC₁ hS
    obtain ⟨v₁, hv₁, rfl⟩ := facetOfBlock χ hC₁.1.2 hS hcard
    have hΦ : Φ (pf χ C₁ (u₁ * v₁)) =
        pf (P1T51B.swapC χ) (C₁.image (P1T51B.H χ m)) (u₁ * v₁ * χ.prod false) :=
      hΦpf C₁ (u₁ * v₁) hC₁
    rw [hβpull C (u * χ.prod false) _ hC hSpos (by rw [hΦ]; exact hnotBeforeK _ _ _ hnlt), hΦ]
    by_cases hCC : C₁.image (P1T51B.H χ m) = C.image (P1T51B.H χ m)
    · have hC1C : C₁ = C := Hinj hC₁ hC hCC
      subst hC1C
      rw [HXP1HOMAux.aB_on_facet hir hm hρ' (hClK C₁ hC₁) (u * χ.prod false) (u₁ * v₁ * χ.prod false),
        if_neg, mul_zero]
      intro hin
      apply hne'
      rw [hconj] at hin
      have h1 : u⁻¹ * (u₁ * v₁) ∈ P1C53B.WF cs χ (P1BLK.Dpos χ m ρ' C₁) := (hWF C₁ hC₁ _).mpr hin
      have e1 := (hBP.2.2.2.2.2.1 C₁ u (u₁ * v₁) hC₁).mpr h1
      have e2 := (hBP.2.2.2.2.2.1 C₁ u₁ (u₁ * v₁) hC₁).mpr (by rw [inv_mul_cancel_left]; exact hv₁)
      exact e2.trans e1.symm
    · rw [HXP1HOMAux.aB_other_cluster hCC (u * χ.prod false) (u₁ * v₁ * χ.prod false), mul_zero]
  case hfacet =>
    rintro b ⟨C, u, hC, rfl, -⟩ S hS
    obtain ⟨v, -, hsub, hmem⟩ := faceInFacet χ (hDP C) hS
    exact ⟨_, hmem, (cardParkingFace χ C (u * v)).trans hC.1.2, hsub⟩
  case hproper =>
    rintro b ⟨C, u, hC, rfl, -⟩
    exact ⟨_, hminP C u hC⟩
  case hfull =>
    intro c hc
    obtain ⟨⟨N, Cs, ws, hlist⟩, hall⟩ := P1TRSL.unitProof_P1TRSL.2 B W M cs χ m hm ρ' hρ'
    obtain ⟨⟨k, hsh, hp⟩, _⟩ := (hall N Cs ws hlist).2 σ hσ hne
    exact relativeLiftsInShelling ρ (HXP1C63PAux.positiveComplex χ m) hsh hne hp
      (fun _ h => rankOnFullFace hρ (positiveSubsetFull cs χ m h)) hc
  case hpre =>
    rintro b ⟨C₀, u₀, hC₀, rfl, -⟩ c hc hsupp
    obtain ⟨z, hz, hres, hzs⟩ := positivePrefixLift cs hir χ m hm ρ ρ' hρ hρ'
      (C₀.image (P1T51B.H χ m)) hσ hne hc (by
      intro S hS
      obtain ⟨a, ⟨C', u', hC', rfl, -⟩, hSa, hlt⟩ := hsupp S hS
      replace hlt : (((clOfP (P1BLK.parkBlock cs χ (P1BLK.Dpos χ m ρ' C') C' u')).image
            (P1T51B.H χ m)).image ρ').sort (· ≤ ·) <
          (((clOfP (P1BLK.parkBlock cs χ (P1BLK.Dpos χ m ρ' C₀) C₀ u₀)).image
            (P1T51B.H χ m)).image ρ').sort (· ≤ ·) := hlt
      rw [hclOfP C' u' hC', hclOfP C₀ u₀ hC₀] at hlt
      obtain ⟨v, -, hsub, -⟩ := faceInFacet χ (hDP C') hSa
      exact ⟨C', u' * v, hC', List.lex_lt.mpr hlt, hsub⟩)
    refine ⟨z, hz, hres, ?_⟩
    intro S hS
    obtain ⟨C, w, hC, hlt, hsub⟩ := hzs S hS
    have hcard := (hz.1 S hS).2
    have hSeq : S = pf χ C w :=
      Finset.eq_of_subset_of_card_le hsub (le_of_eq (by rw [cardParkingFace, hC.1.2, hcard]))
    obtain ⟨a, ha, hSa⟩ := hcov.1 S (hz.1 S hS).1
    obtain ⟨C', u', hC', rfl, -⟩ := ha
    obtain ⟨v', -, he⟩ := facetOfBlock χ hC'.1.2 hSa hcard
    have hCC : C = C' := pfLabels_eq (hSeq.symm.trans he)
    refine ⟨_, ⟨C', u', hC', rfl, trivial⟩, hSa, ?_⟩
    show (((clOfP (P1BLK.parkBlock cs χ (P1BLK.Dpos χ m ρ' C') C' u')).image
          (P1T51B.H χ m)).image ρ').sort (· ≤ ·) <
        (((clOfP (P1BLK.parkBlock cs χ (P1BLK.Dpos χ m ρ' C₀) C₀ u₀)).image
          (P1T51B.H χ m)).image ρ').sort (· ≤ ·)
    rw [hclOfP C' u' hC', hclOfP C₀ u₀ hC₀, ← hCC]
    exact List.lex_lt.mp hlt

end FullData

end HXP7P39Aux

theorem P7P39.unitProof_P7P39 : P7P39.UNIT_P7P39 := by
  classical
  intro B W _ _ M _ _ cs hir χ m hm ρ hρ ρ' hρ'
  constructor
  · intro σ hσ
    obtain ⟨hlink, hcost⟩ := HXP7P39Aux.fullHomology cs hir χ m hm hσ
    by_cases h : σ = ∅
    · subst σ
      exact ⟨⟨hlink, HXP7P39Aux.fullEmptyLattice cs hir χ m hm ρ ρ' hρ hρ'⟩, fun hn => (hn rfl).elim⟩
    · obtain ⟨hcover, hsub⟩ := HXP7P39Aux.fullBlockCover cs hir χ m hm ρ hρ
      apply HXP7P39Aux.assembleFace cs ρ _ σ _ hlink hcost
      apply HXP7P39Aux.latticesFromBlockProjection cs ρ (P1FCP.cpfL_isComplex cs χ m) σ
        (HXP7P39Aux.fullFaceCard cs χ m hm ρ hρ hσ) _ hcover hsub
        (HXP7P39Aux.fullBlocksStable cs hir χ m hm ρ hρ)
      exact HXP7P39Aux.fullData cs hir χ m hm ρ ρ' hρ hρ' hσ (Finset.nonempty_iff_ne_empty.mpr h)
  · intro σ hσ
    obtain ⟨hlink, hcost⟩ := HXP7P39Aux.positiveHomology cs hir χ m hm hσ
    by_cases h : σ = ∅
    · subst σ
      exact ⟨⟨hlink, HXP7P39Aux.positiveEmptyLattice cs hir χ m hm ρ ρ' hρ hρ'⟩, fun hn => (hn rfl).elim⟩
    · obtain ⟨hcover, hsub⟩ := HXP7P39Aux.posBlockCover cs hir χ m hm ρ' hρ'
      apply HXP7P39Aux.assembleFace cs ρ _ σ _ hlink hcost
      apply HXP7P39Aux.latticesFromBlockProjection cs ρ (HXP1C63PAux.positiveComplex χ m) σ
        (HXP7P39Aux.posFaceCard cs χ m hm ρ' hρ' hσ) _ hcover hsub
        (HXP7P39Aux.posBlocksStable cs hir χ m hm ρ' hρ')
      exact HXP7P39Aux.posData cs hir χ m hm ρ ρ' hρ hρ' hσ (Finset.nonempty_iff_ne_empty.mpr h)
