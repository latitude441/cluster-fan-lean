/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1red14s
public import Library.Steps.P1c14t
public import Library.Steps.P1intb
public import Library.Steps.P1mdet
public import Library.Steps.P1comp
public import Library.Steps.P1comps

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1RED14

open F1 F16 FUSS P1OF
open private matrix_entry_eq_two_of_mem_not_mem from Library.Steps.P1comp
open scoped Classical TensorProduct

/-- The nodes of the component `c` of the Coxeter graph. -/
def pc {B : Type} (M : CoxeterMatrix B) (c : (F16.coxeterGraph M).ConnectedComponent) : B → Prop := fun b => b ∈ c.supp

/-- No edge of the Coxeter graph leaves a component. -/
theorem compSplit {B : Type} [DecidableEq B] (M : CoxeterMatrix B) (c : (F16.coxeterGraph M).ConnectedComponent) :
    HXBRGAux.Split (M := M) (p := pc M c) :=
  fun _ _ hb hb' => matrix_entry_eq_two_of_mem_not_mem c hb hb'

/-- The blocks of the full parking complex: a tuple of one block of each component. -/
abbrev tupBlkF {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    [∀ c : (F16.coxeterGraph M).ConnectedComponent, Finite (HXBRGAux.restr M (pc M c)).Group] (χ : Bicolouring cs) (m : ℕ)
    (ρc : ∀ c : (F16.coxeterGraph M).ConnectedComponent, ({b // pc M c b} →₀ ℝ) × ℕ → ℕ) : Type :=
  ∀ c : (F16.coxeterGraph M).ConnectedComponent,
    P1MDET.blockSet (HXBRGAux.restr M (pc M c)).toCoxeterSystem (HXBRGAux.chiR cs (compSplit M c) χ) m (ρc c)
      (IsCl (HXBRGAux.chiR cs (compSplit M c) χ) m)

/-- The blocks of the positive parking complex: a tuple of one positive block of each component. -/
abbrev tupBlkP {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    [∀ c : (F16.coxeterGraph M).ConnectedComponent, Finite (HXBRGAux.restr M (pc M c)).Group] (χ : Bicolouring cs) (m : ℕ)
    (ρc : ∀ c : (F16.coxeterGraph M).ConnectedComponent, ({b // pc M c b} →₀ ℝ) × ℕ → ℕ) : Type :=
  ∀ c : (F16.coxeterGraph M).ConnectedComponent,
    P1MDET.blockSet (HXBRGAux.restr M (pc M c)).toCoxeterSystem (P1T51B.swapC (HXBRGAux.chiR cs (compSplit M c) χ)) m (ρc c)
      (P1HOM.Fam (HXBRGAux.chiR cs (compSplit M c) χ) m)

/-- `W` acts on the blocks component by component, through the projections `psi`. -/
noncomputable def tupActF {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    [∀ c : (F16.coxeterGraph M).ConnectedComponent, Finite (HXBRGAux.restr M (pc M c)).Group] (χ : Bicolouring cs) (m : ℕ)
    (ρc : ∀ c : (F16.coxeterGraph M).ConnectedComponent, ({b // pc M c b} →₀ ℝ) × ℕ → ℕ) (w : W) (b : tupBlkF cs χ m ρc) :
    tupBlkF cs χ m ρc :=
  fun c => ⟨(b c).1, HXBRGAux.psi cs (compSplit M c) w • (b c).2⟩

/-- The same for the positive blocks. -/
noncomputable def tupActP {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    [∀ c : (F16.coxeterGraph M).ConnectedComponent, Finite (HXBRGAux.restr M (pc M c)).Group] (χ : Bicolouring cs) (m : ℕ)
    (ρc : ∀ c : (F16.coxeterGraph M).ConnectedComponent, ({b // pc M c b} →₀ ℝ) × ℕ → ℕ) (w : W) (b : tupBlkP cs χ m ρc) :
    tupBlkP cs χ m ρc :=
  fun c => ⟨(b c).1, HXBRGAux.psi cs (compSplit M c) w • (b c).2⟩

/-- **The block basis**: `T` is a finite `W`-set through `act`, the integral top cycles of the face set `K` have a `Z`-basis indexed by `T` with `w β_b = det(w) β_{wb}`, and they are `det ⊗ ℤ[T]`. -/
def BASIS {B W T : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (K : Finset (Finset (FussVtx B))) (act : W → T → T) : Prop :=
  Finite T ∧ (∀ b, act 1 b = b) ∧ (∀ v w b, act (v * w) b = act v (act w b)) ∧
  (∃ β : T → Finset (FussVtx B) → ℚ, P1RED14S.ZBasisK K (Fintype.card B) ρ β ∧
    ∀ (w : W) (b : T), P1HOM.actCh cs w (β b) = (-1 : ℚ) ^ cs.length w • β (act w b)) ∧
  ∃ ψ : ℤ ⊗[ℤ] (T →₀ ℤ) →ₗ[ℤ] (Finset (FussVtx B) → ℚ), Function.Injective ψ ∧
    (∀ z : Finset (FussVtx B) → ℚ, z ∈ Set.range ψ ↔ P1RED14S.IntTopK K (Fintype.card B) ρ z) ∧
    ∀ (w : W) (n : ℤ) (f : T →₀ ℤ),
      ψ (((-1 : ℤ) ^ cs.length w * n) ⊗ₜ[ℤ] Finsupp.mapDomain (act w) f) = P1HOM.actCh cs w (ψ (n ⊗ₜ[ℤ] f))

/-- **Theorem 1.4, first two sentences, every finite Coxeter system**: both parking complexes have a block basis of the integral top cycles indexed by the product of the component block sets. -/
def UNIT_P1RED14 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    [∀ c : (F16.coxeterGraph M).ConnectedComponent, Finite (HXBRGAux.restr M (pc M c)).Group] (χ : Bicolouring cs) (m : ℕ),
    1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
      (∀ ρc : ∀ c : (F16.coxeterGraph M).ConnectedComponent, ({b // pc M c b} →₀ ℝ) × ℕ → ℕ,
        (∀ c, IsLabOrd (HXBRGAux.restr M (pc M c)).toCoxeterSystem (HXBRGAux.chiR cs (compSplit M c) χ) m (ρc c)) →
          BASIS cs ρ (cpfL cs χ m) (tupActF cs χ m ρc)) ∧
      (∀ ρc : ∀ c : (F16.coxeterGraph M).ConnectedComponent, ({b // pc M c b} →₀ ℝ) × ℕ → ℕ,
        (∀ c, IsLabOrd (HXBRGAux.restr M (pc M c)).toCoxeterSystem (P1T51B.swapC (HXBRGAux.chiR cs (compSplit M c) χ)) m (ρc c)) →
          BASIS cs ρ (P1T51B.cpfPos cs χ m) (tupActP cs χ m ρc))

end P1RED14

namespace HXP1RED14Aux

open F1 F16 FUSS P1OF P1HOM P1RED14 P1RED14S HXBRGAux
open scoped TensorProduct BigOperators
open Classical
open private boundary_sum_on inversion_delete invCount invCount_image from Library.Steps.P1frt
open private rank_inj from Library.Steps.P1hom
open private padded padded_mem_iff faceVertexSet full_bound full_label lab_ne_zero
  full_translates pos_translates translates_of_preserves pad_act cross_rank
  join_basis join_translate join_smul length_sign_mul bdFc_sum_smul
  padded_card face_vertices
  from Library.Steps.P1red14s

noncomputable section

private theorem coordinates {I : Type} (s : Finset I) (a : I → ℤ) (i : I) :
    (∑ j ∈ s, Finsupp.single j (a j) : I →₀ ℤ) i = if i ∈ s then a i else 0 := by
  classical
  change Finsupp.applyAddHom i (∑ j ∈ s, Finsupp.single j (a j)) = _
  rw [map_sum]
  change (∑ j ∈ s, (Finsupp.single j (a j) : I →₀ ℤ) i) = _
  simp [Finsupp.single_apply, eq_comm]

private theorem linear_basis {B I : Type} {K : Finset (Finset (FussVtx B))} {n : ℕ}
    {r : (B →₀ ℝ) × ℕ → ℕ} (L : (I →₀ ℤ) →ₗ[ℤ] (Finset (FussVtx B) → ℚ))
    (hinj : Function.Injective L) (hrange : ∀ z, z ∈ Set.range L ↔ IntTopK K n r z) :
    ZBasisK K n r (fun i => L (Finsupp.single i 1)) := by
  classical
  have hs (s : Finset I) (a : I → ℤ) :
      L (∑ i ∈ s, Finsupp.single i (a i)) =
        ∑ i ∈ s, (a i : ℚ) • L (Finsupp.single i 1) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Int.cast_smul_eq_zsmul, ← map_smul]
    congr 1
    simp [Finsupp.smul_single]
  refine ⟨fun i => (hrange _).mp ⟨_, rfl⟩, ?_, ?_⟩
  · intro s a h i hi
    rw [← hs, ← L.map_zero] at h
    have e := congrArg (fun f : I →₀ ℤ => f i) (hinj h)
    simpa only [coordinates, ite_eq_left hi, Finsupp.zero_apply] using e
  · intro z hz
    obtain ⟨f, rfl⟩ := (hrange _).mpr hz
    refine ⟨f.support, f, ?_⟩
    rw [← hs]
    congr 1
    ext i
    rw [coordinates]
    split_ifs with h
    · rfl
    · exact Finsupp.notMem_support_iff.mp h

private theorem module_basis {B W : Type} [Fintype B] [Group W] [Finite W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)
    (r : (B →₀ ℝ) × ℕ → ℕ) (family : Finset ((B →₀ ℝ) × ℕ) → Prop)
    (K : Finset (Finset (FussVtx B))) (t : (B →₀ ℝ) × ℕ → ℕ)
    (ψ : ℤ ⊗[ℤ] (P1MDET.blockSet cs χ m r family →₀ ℤ) →ₗ[ℤ] (Finset (FussVtx B) → ℚ))
    (hi : Function.Injective ψ)
    (hr : ∀ z, z ∈ Set.range ψ ↔ IntTopK K (Fintype.card B) t z)
    (he : ∀ w v, ψ (Representation.tprod (P1MDET.detRepW cs) (P1MDET.permRep cs χ m r family) w v) =
      actCh cs w (ψ v)) :
    ∃ β : P1MDET.blockSet cs χ m r family → Finset (FussVtx B) → ℚ,
      ZBasisK K (Fintype.card B) t β ∧
      ∀ w b, actCh cs w (β b) = (-1 : ℚ) ^ cs.length w • β ⟨b.1, w • b.2⟩ := by
  let I := P1MDET.blockSet cs χ m r family
  let E := TensorProduct.lid ℤ (I →₀ ℤ)
  let L := ψ.comp E.symm.toLinearMap
  have ht (a : ℤ) (x : I →₀ ℤ) : E.symm (a • x) = a ⊗ₜ[ℤ] x := by
    apply E.injective
    simp [E, TensorProduct.lid_tmul]
  have hL : ∀ z, z ∈ Set.range L ↔ IntTopK K (Fintype.card B) t z := by
    intro z
    rw [← hr z]
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨E.symm f, rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨E v, by change ψ (E.symm (E v)) = ψ v; rw [E.symm_apply_apply]⟩
  refine ⟨fun b => L (Finsupp.single b 1), linear_basis L (hi.comp E.symm.injective) hL, ?_⟩
  intro w b
  have hb (f : I →₀ ℤ) : E.symm f = (1 : ℤ) ⊗ₜ[ℤ] f := by simpa only [one_smul] using ht 1 f
  have h := he w ((1 : ℤ) ⊗ₜ[ℤ] Finsupp.single b 1)
  rw [Representation.tprod_apply, TensorProduct.map_tmul] at h
  have hd : P1MDET.detRepW cs w 1 = (-1 : ℤ) ^ cs.length w := by
    change (-1 : ℤ) ^ cs.length w • (1 : ℤ) = _
    simp
  have hp : P1MDET.permRep cs χ m r family w (Finsupp.single b 1) =
      Finsupp.single (⟨b.1, w • b.2⟩ : I) 1 := Finsupp.mapDomain_single
  rw [hd, hp, ← ht, ← hb] at h
  change L ((-1 : ℤ) ^ cs.length w • Finsupp.single (⟨b.1, w • b.2⟩ : I) 1) = _ at h
  rw [map_smul, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_pow, Int.cast_neg, Int.cast_one] at h
  exact h.symm

section Irreducible

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)

local notation "Face" => Finset (FussVtx B)
local notation "Lab" => (B →₀ ℝ) × ℕ

private theorem full_cycle_bridge (r : Lab → ℕ) (z : Face → ℚ) :
    (IsTopCyc cs χ m r (IsCl χ m) z ∧ ∀ S, ∃ a : ℤ, z S = (a : ℚ)) ↔
      IntTopK (cpfL cs χ m) (Fintype.card B) r z := by
  have hc (C : Finset Lab) (w : W) : (pf χ C w).card = C.card := by
    letI : DecidableEq (FussVtx B) := (FussVtx.linearOrder B).toDecidableEq
    unfold pf
    exact Finset.card_image_of_injective _ fun a b h => congrArg labV h
  constructor
  · rintro ⟨⟨hs, hb⟩, hi⟩
    refine ⟨?_, hb, hi⟩
    intro S hS
    obtain ⟨C, w, hC, rfl⟩ := hs S hS
    refine ⟨?_, (hc C w).trans hC.2⟩
    unfold cpfL
    exact P1FCP.mem_image_any.mpr ⟨(C, w), Finset.mem_product.mpr
      ⟨hC.1, P1FCP.mem_univ_any w⟩, rfl⟩
  · rintro ⟨hs, hb, hi⟩
    refine ⟨⟨?_, hb⟩, hi⟩
    intro S hS
    obtain ⟨hS', hcard⟩ := hs S hS
    unfold cpfL at hS'
    obtain ⟨⟨C, w⟩, hC, rfl⟩ := P1FCP.mem_image_any.mp hS'
    exact ⟨C, w, ⟨(Finset.mem_product.mp hC).1, (hc C w).symm.trans hcard⟩, rfl⟩

private theorem positive_cycle_bridge (r : Lab → ℕ) (z : Face → ℚ) :
    P1FRT.IsIntTopPos cs χ m r z ↔ IntTopK (P1T51B.cpfPos cs χ m) (Fintype.card B) r z := by
  have sub : P1T51B.cpfPos cs χ m ⊆ cpfL cs χ m :=
    fun S hS => ((HXP1PJNAux.mem_cpfPos_iff_whole cs χ m S).mp hS).1
  have eq (hs : ∀ S, z S ≠ 0 → S ∈ P1T51B.cpfPos cs χ m ∧ S.card = Fintype.card B) :
      bdCh cs χ m r z = bdFc (P1T51B.cpfPos cs χ m) r z := by
    funext T
    rw [boundary_sum_on (cs := cs) (m := m) χ r _ sub z (fun S hS => (hs S hS).1) T]
    unfold bdFc
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun x _ => ?_
    congr 1
    apply congrArg (fun U : Face => U = T)
    ext y
    simp only [Finset.mem_erase]
  exact ⟨fun ⟨hi, hs, hb⟩ => ⟨hs, (eq hs).symm.trans hb, hi⟩,
    fun ⟨hs, hb, hi⟩ => ⟨hi, hs, (eq hs).trans hb⟩⟩

private theorem irreducible_full (hirr : IsIrreducible M) (hm : 1 ≤ m)
    {r t : Lab → ℕ} (hr : IsLabOrd cs χ m r) (ht : IsLabOrd cs (P1T51B.swapC χ) m t) :
    ∃ β : P1MDET.blockSet cs χ m r (IsCl χ m) → Face → ℚ,
      ZBasisK (cpfL cs χ m) (Fintype.card B) r β ∧
      ∀ w b, actCh cs w (β b) = (-1 : ℚ) ^ cs.length w • β ⟨b.1, w • b.2⟩ := by
  obtain ⟨ψ, hi, hrange, he⟩ := (P1MDET.unitProof_P1MDET B W M cs hirr χ m hm r hr t ht).1
  exact module_basis cs χ m r (IsCl χ m) (cpfL cs χ m) r ψ hi
    (fun z => (hrange z).trans (full_cycle_bridge cs χ m r z)) he

private theorem irreducible_positive (hirr : IsIrreducible M) (hm : 1 ≤ m)
    {r t : Lab → ℕ} (hr : IsLabOrd cs χ m r) (ht : IsLabOrd cs (P1T51B.swapC χ) m t) :
    ∃ β : P1MDET.blockSet cs (P1T51B.swapC χ) m t (Fam χ m) → Face → ℚ,
      ZBasisK (P1T51B.cpfPos cs χ m) (Fintype.card B) r β ∧
      ∀ w b, actCh cs w (β b) = (-1 : ℚ) ^ cs.length w • β ⟨b.1, w • b.2⟩ := by
  obtain ⟨Φ, _, _, hmodule, _, _⟩ := P1C14T.unitProof_P1C14T B W M cs hirr χ m hm r hr t ht
  obtain ⟨ψ, hi, hrange, he⟩ := hmodule
  exact module_basis cs (P1T51B.swapC χ) m t (Fam χ m) (P1T51B.cpfPos cs χ m) r ψ hi
    (fun z => (hrange z).trans (positive_cycle_bridge cs χ m r z)) he

end Irreducible

section ChainMaps

variable {A B I : Type}
local notation:max "F" A:arg => Finset (FussVtx A)
local notation:max "Ch" A:arg => (Finset (FussVtx A) → ℚ)
local notation:max "Rk" A:arg => ((A →₀ ℝ) × ℕ → ℕ)

private theorem sum_top {K : Finset (F A)} {n : ℕ} {r : Rk A}
    (s : Finset I) (a : I → ℤ) (z : I → Ch A) (hz : ∀ i ∈ s, IntTopK K n r (z i)) :
    IntTopK K n r (∑ i ∈ s, (a i : ℚ) • z i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    by_contra h
    apply hS
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_eq_zero
    intro i hi
    rw [not_ne_iff.mp (mt ((hz i hi).1 S) h), mul_zero]
  · funext T
    rw [bdFc_sum_smul]
    exact Finset.sum_eq_zero fun i hi =>
      by rw [(hz i hi).2.1, Pi.zero_apply, mul_zero]
  · intro S
    have h (i : I) : ∃ k : ℤ, i ∈ s → z i S = (k : ℚ) := by
      by_cases hi : i ∈ s
      · obtain ⟨k, hk⟩ := (hz i hi).2.2 S
        exact ⟨k, fun _ => hk⟩
      · exact ⟨0, fun h => (hi h).elim⟩
    choose k hk using h
    refine ⟨∑ i ∈ s, a i * k i, ?_⟩
    push_cast
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i hi => by rw [hk i hi]

private theorem map_basis
    {J : Finset (F A)} {K : Finset (F B)} {n : ℕ} {r : Rk A} {t : Rk B}
    {β : I → Ch A} (hβ : ZBasisK J n r β) (L : Ch A →ₗ[ℚ] Ch B)
    (hmap : ∀ z, IntTopK J n r z → IntTopK K n t (L z))
    (hker : ∀ z, IntTopK J n r z → L z = 0 → z = 0)
    (honto : ∀ z, IntTopK K n t z → ∃ x, IntTopK J n r x ∧ L x = z) :
    ZBasisK K n t (fun i => L (β i)) := by
  refine ⟨fun i => hmap _ (hβ.1 i), ?_, ?_⟩
  · intro s a h
    apply hβ.2.1 s a
    refine hker _ (sum_top s a β (fun i _ => hβ.1 i)) ?_
    simpa only [map_sum, map_smul] using h
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := honto z hz
    obtain ⟨s, a, e⟩ := hβ.2.2 x hx
    exact ⟨s, a, by simp only [e, map_sum, map_smul]⟩

private theorem reorient_basis {W : Type} [Group W] {M : CoxeterMatrix A}
    (cs : CoxeterSystem M W) (K : Finset (F A)) (n : ℕ) (r t : Rk A)
    (hr : ∀ S ∈ K, Set.InjOn (r ∘ labV) (S : Set (FussVtx A)))
    (ht : ∀ S ∈ K, Set.InjOn (t ∘ labV) (S : Set (FussVtx A)))
    (action : W → I → I) {β : I → Ch A} (hβ : ZBasisK K n r β)
    (ha : ∀ w i, actCh cs w (β i) = (-1 : ℚ) ^ cs.length w • β (action w i)) :
    ∃ γ : I → Ch A, ZBasisK K n t γ ∧
      ∀ w i, actCh cs w (γ i) = (-1 : ℚ) ^ cs.length w • γ (action w i) := by
  classical
  let d (S : F A) : ℕ := invCount (r ∘ labV) (t ∘ labV) S
  let ε (S : F A) : ℚ := (-1) ^ d S
  let L : Ch A →ₗ[ℚ] Ch A :=
    { toFun z := fun S => ε S * z S
      map_add' z z' := by ext S; exact mul_add _ _ _
      map_smul' a z := by ext S; exact mul_left_comm _ _ _ }
  have hinv (z : Ch A) : L (L z) = z := by
    funext S
    change ε S * (ε S * z S) = z S
    rw [← mul_assoc]
    have h : ε S * ε S = 1 := by dsimp [ε]; rw [← mul_pow]; norm_num
    rw [h, one_mul]
  have hi : Function.Injective L := fun z x h => by
    simpa only [hinv] using congrArg L h
  have he (z : Ch A) : bdFc K t (L z) = L (bdFc K r z) := by
    funext T
    change bdFc K t (L z) T = ε T * bdFc K r z T
    simp only [bdFc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun x hx => ?_
    split_ifs with e
    · have h := inversion_delete (r ∘ labV) (t ∘ labV) S x hx (hr S hS) (ht S hS)
      change ε S * sgnV t S x = sgnV r S x * ε (S.erase x) at h
      rw [e] at h
      change sgnV t S x * (ε S * z S) = ε T * (sgnV r S x * z S)
      calc
        _ = (ε S * sgnV t S x) * z S := by ring
        _ = _ := by rw [h]; ring
    · exact (mul_zero _).symm
  have hsupport (z : Ch A) (S : F A) : L z S ≠ 0 ↔ z S ≠ 0 := by
    change ε S * z S ≠ 0 ↔ z S ≠ 0
    exact mul_ne_zero_iff.trans (and_iff_right (pow_ne_zero _ (by norm_num)))
  have hInt (z : Ch A) (h : ∀ S, ∃ k : ℤ, z S = (k : ℚ)) (S : F A) :
      ∃ k : ℤ, L z S = (k : ℚ) := by
    obtain ⟨k, hk⟩ := h S
    exact ⟨(-1 : ℤ) ^ d S * k, by change ε S * z S = _; push_cast; rw [hk]⟩
  refine ⟨fun i => L (β i), map_basis hβ L ?_ (fun z _ h => hi (h.trans L.map_zero.symm)) ?_, ?_⟩
  · intro z hz
    exact ⟨fun S hS => hz.1 S ((hsupport z S).mp hS), by rw [he, hz.2.1, map_zero], hInt z hz.2.2⟩
  · intro z hz
    refine ⟨L z, ⟨fun S hS => hz.1 S ((hsupport z S).mp hS), ?_, hInt z hz.2.2⟩, hinv z⟩
    apply hi
    rw [← he, hinv, hz.2.1, map_zero]
  · intro w i
    funext S
    let f := P1BLK.actVtx cs w⁻¹
    have hsign : ε (S.image f) = ε S := by
      unfold ε d
      congr 1
      have hf : Function.Injective f := P1FCP.tk_inj cs w⁻¹
      rw [invCount_image _ _ S f hf.injOn]
      rfl
    have h := congrFun (ha w i) S
    change β i (S.image f) = (-1 : ℚ) ^ cs.length w * β (action w i) S at h
    change ε (S.image f) * β i (S.image f) = (-1 : ℚ) ^ cs.length w * (ε S * β (action w i) S)
    rw [hsign, h]
    ring

private theorem pull_basis (e : FussVtx A → FussVtx B) (he : Function.Injective e)
    (J : Finset (F A)) (n : ℕ) (r : Rk A) (t : Rk B)
    (hr : ∀ x, r (labV x) = t (labV (e x)))
    {β : I → Ch B} (hβ : ZBasisK (J.image (Finset.image e)) n t β) :
    ZBasisK J n r (fun i S => β i (S.image e)) := by
  classical
  let f := Finset.image e
  let K := J.image f
  let L : Ch B →ₗ[ℚ] Ch A :=
    { toFun z := z ∘ f
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hf : Function.Injective f := Finset.image_injective he
  have hb (z : Ch B) (T : F A) : bdFc K t z (f T) = bdFc J r (L z) T := by
    unfold bdFc
    change (∑ S ∈ J.image f, _) = _
    rw [Finset.sum_image hf.injOn]
    refine Finset.sum_congr rfl fun S _ => ?_
    change (∑ y ∈ S.image e, _) = _
    rw [Finset.sum_image he.injOn]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hs : sgnV t (f S) (e x) = sgnV r S x := by
      unfold sgnV
      congr 1
      change ((S.image e).filter _).card = _
      rw [Finset.filter_image, Finset.card_image_of_injective _ he]
      simp only [hr]
    have hd : (f S).erase (e x) = f (S.erase x) := (Finset.image_erase he S x).symm
    simp only [hs, hd, hf.eq_iff, show L z S = z (f S) from rfl]
  have hoff (z : Ch B) (T : F B) (hT : T ∉ Set.range f) : bdFc K t z T = 0 := by
    unfold bdFc
    refine Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun y hy => ?_
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    have hne : (f U).erase (e x) ≠ T := fun h => hT ⟨U.erase x, (Finset.image_erase he U x).trans h⟩
    simp [hne]
  refine map_basis (J := K) hβ L ?_ ?_ ?_
  · intro z hz
    refine ⟨?_, funext fun T => (hb z T).symm.trans (congrFun hz.2.1 (f T)), fun T => hz.2.2 (f T)⟩
    intro S hS
    obtain ⟨hm, hn⟩ := hz.1 (f S) hS
    exact ⟨by simpa only [K, Finset.mem_image, hf.eq_iff, exists_eq_right] using hm,
      (Finset.card_image_of_injective S he).symm.trans hn⟩
  · intro z hz h
    funext S
    by_contra hn
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp (hz.1 S hn).1
    exact hn (congrFun h T)
  · intro z hz
    let x (S : F B) : ℚ := if h : S ∈ Set.range f then z (Classical.choose h) else 0
    have hx (T : F A) : x (f T) = z T := by
      have hm : f T ∈ Set.range f := ⟨T, rfl⟩
      dsimp only [x]
      rw [dite_eq_left hm, hf (Classical.choose_spec hm)]
    have h0 (S : F B) (hS : S ∉ Set.range f) : x S = 0 := dite_eq_right hS
    have hL : L x = z := funext hx
    refine ⟨x, ⟨?_, ?_, ?_⟩, hL⟩
    · intro S hS
      by_cases hs : S ∈ Set.range f
      · obtain ⟨T, rfl⟩ := hs
        obtain ⟨hT, hn⟩ := hz.1 T (hx T ▸ hS)
        exact ⟨Finset.mem_image_of_mem f hT, (Finset.card_image_of_injective T he).trans hn⟩
      · exact (hS (h0 S hs)).elim
    · funext T
      by_cases hT : T ∈ Set.range f
      · obtain ⟨U, rfl⟩ := hT
        rw [hb, hL, hz.2.1]
        rfl
      · exact hoff x T hT
    · intro S
      by_cases hS : S ∈ Set.range f
      · obtain ⟨T, rfl⟩ := hS
        rw [hx]
        exact hz.2.2 T
      · exact ⟨0, by rw [h0 S hS, Int.cast_zero]⟩

end ChainMaps

section ComponentFaces

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)

local notation "Face" => Finset (FussVtx B)
local notation "Comp" => SimpleGraph.ConnectedComponent (F16.coxeterGraph M)
local notation "compOf" => SimpleGraph.connectedComponentMk (F16.coxeterGraph M)

private def parking {D G : Type} [Fintype D] [Group G] [Finite G] {N : CoxeterMatrix D}
    (sys : CoxeterSystem N G) (κ : Bicolouring sys) (m : ℕ) (pos : Bool) :
    Finset (Finset (FussVtx D)) :=
  if pos then P1T51B.cpfPos sys κ m else cpfL sys κ m

variable (pos : Bool)

private theorem parking_full : parking cs χ m pos ⊆ cpfL cs χ m := by
  cases pos
  · exact fun _ h => h
  · exact fun S h => ((HXP1PJNAux.mem_cpfPos_iff_whole cs χ m S).mp h).1

private theorem parking_empty : (∅ : Face) ∈ parking cs χ m pos := by
  have h := HXP1PJNAux.empty_mem_cpfPos cs χ m
  cases pos
  · exact ((HXP1PJNAux.mem_cpfPos_iff_whole cs χ m ∅).mp h).1
  · exact h

private theorem parking_subset {S T : Face} (h : S ∈ parking cs χ m pos) (hT : T ⊆ S) :
    T ∈ parking cs χ m pos := by
  cases pos
  · exact (P1FCP.cpfL_isComplex cs χ m).2 _ h _ hT
  · have hs := (HXP1PJNAux.mem_cpfPos_iff_whole cs χ m S).mp h
    exact (HXP1PJNAux.mem_cpfPos_iff_whole cs χ m T).mpr
      ⟨(P1FCP.cpfL_isComplex cs χ m).2 _ hs.1 _ hT, fun x hx => hs.2 x (hT hx)⟩

private theorem parking_act (w : W) :
    (parking cs χ m pos).image (Finset.image (P1BLK.actVtx cs w)) = parking cs χ m pos := by
  cases pos
  · exact full_translates cs χ m w
  · exact pos_translates cs χ m w

private theorem pc_iff {c : Comp} {i : B} : pc M c i ↔ compOf i = c :=
  SimpleGraph.ConnectedComponent.mem_supp_iff _ _

private theorem comp_surjective (M : CoxeterMatrix B) :
    Function.Surjective (F16.coxeterGraph M).connectedComponentMk := by
  intro c
  obtain ⟨i, hi⟩ := c.nonempty_supp
  exact ⟨i, (pc_iff (M := M)).mp hi⟩

private theorem vertex_coordinate (x : FussVtx B) (hx : x.root ≠ 0) :
    ∃ i, x.root i ≠ 0 := by
  by_contra! h
  exact hx (Finsupp.ext fun i => h i)

/-- Ambient faces whose roots have support in the selected components. -/
private def componentFaces (K : Finset Face) (s : Finset Comp) : Finset Face :=
  K.filter fun S => ∀ x ∈ S, ∀ i, x.root i ≠ 0 → compOf i ∈ s

private theorem componentFaces_mem {K : Finset Face} {s : Finset Comp} {S : Face} :
    S ∈ componentFaces (M := M) K s ↔ S ∈ K ∧ ∀ x ∈ S, ∀ i, x.root i ≠ 0 → compOf i ∈ s :=
  Finset.mem_filter

private theorem componentFaces_subset {s : Finset Comp} {S T : Face}
    (h : S ∈ componentFaces (M := M) (parking cs χ m pos) s) (hT : T ⊆ S) :
    T ∈ componentFaces (M := M) (parking cs χ m pos) s := by
  obtain ⟨hK, hS⟩ := componentFaces_mem.mp h
  exact componentFaces_mem.mpr ⟨parking_subset cs χ m pos hK hT, fun x hx => hS x (hT hx)⟩

private theorem componentFaces_act {s : Finset Comp} {S : Face}
    (h : S ∈ componentFaces (M := M) (parking cs χ m pos) s) (w : W) :
    S.image (P1BLK.actVtx cs w) ∈ componentFaces (M := M) (parking cs χ m pos) s := by
  obtain ⟨hK, hS⟩ := componentFaces_mem.mp h
  refine componentFaces_mem.mpr ⟨?_, ?_⟩
  · rw [← parking_act cs χ m pos w]
    exact Finset.mem_image_of_mem _ hK
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hS y hy

private theorem componentFaces_empty :
    componentFaces (M := M) (parking cs χ m pos) ∅ = {∅} := by
  refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩
  · exact componentFaces_mem.mpr ⟨parking_empty cs χ m pos, by simp⟩
  · intro S hS
    obtain ⟨hK, hs⟩ := componentFaces_mem.mp hS
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨i, hi⟩ := vertex_coordinate x
      (lab_ne_zero cs m (full_label cs χ m (parking_full cs χ m pos hK) hx))
    exact Finset.notMem_empty _ (hs x hx i hi)

private theorem padding_support {p : B → Prop} [DecidablePred p]
    (x : FussVtx {b // p b}) {i : B} (hi : (FSPL.padV p x).root i ≠ 0) : p i := by
  by_contra hn
  exact hi (emb_apply_not x.root hn)

private theorem padding_act {p : B → Prop} [DecidablePred p]
    (hp : Split (M := M) (p := p)) (w : W) (V : Finset (FussVtx {b // p b})) :
    (V.image (P1BLK.actVtx (restr M p).toCoxeterSystem (psi cs hp w))).image (FSPL.padV p) =
      (V.image (FSPL.padV p)).image (P1BLK.actVtx cs w) := by
  simp only [Finset.image_image]
  exact Finset.image_congr fun x _ => pad_act cs hp w x

variable (c : (F16.coxeterGraph M).ConnectedComponent)
local notation "P" => pc M c
local notation "Q" => (fun i => ¬ pc M c i)
local notation "pL" => FSPL.padV P
local notation "pR" => FSPL.padV Q
local notation "sysL" => CoxeterMatrix.toCoxeterSystem (restr M P)
local notation "sysR" => CoxeterMatrix.toCoxeterSystem (restr M Q)
local notation "hyp" => compSplit M c
local notation "K" => parking cs χ m pos
local notation "Kcut" => componentFaces (M := M) K

variable [∀ d : (F16.coxeterGraph M).ConnectedComponent, Finite (restr M (pc M d)).Group]
  [Finite (restr M (fun i => ¬ pc M c i)).Group]

local notation "KL" => parking sysL (chiR cs hyp χ) m pos
local notation "KR" => parking sysR (chiR cs (Split.neg hyp) χ) m pos

private def rightFaces (s : Finset Comp) : Finset (Finset (FussVtx {b // Q b})) :=
  Finset.filter (fun V => V.image pR ∈ Kcut s) KR

local notation "J" => rightFaces cs χ m pos c

private theorem parking_split (hm : 1 ≤ m) (T : Face) :
    T ∈ K ↔ ∃ U ∈ KL, ∃ V ∈ KR, T = padded P U V := by
  cases pos
  · exact padded_mem_iff P (FSPL.unitProof_FSPL.1 B W M cs P hyp χ m hm) T
  · exact padded_mem_iff P (P1PJN.unitProof_P1PJN.1 B W M cs P hyp χ m hm) T

private theorem rightFaces_image (hm : 1 ≤ m) {s : Finset Comp} (hc : c ∉ s) :
    (J s).image (Finset.image pR) = Kcut s := by
  ext T
  constructor
  · intro h
    obtain ⟨V, hv, rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hv).2
  · intro h
    obtain ⟨U, hu, V, hv, e⟩ := (parking_split cs χ m pos c hm T).mp (componentFaces_mem.mp h).1
    have hU : U = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hxT : pL x ∈ T := by
        rw [e]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem pL hx)
      obtain ⟨i, hi⟩ := vertex_coordinate (pL x)
        (lab_ne_zero cs m (full_label cs χ m
          (parking_full cs χ m pos (componentFaces_mem.mp h).1) hxT))
      have hci : compOf i = c := pc_iff.mp (padding_support x hi)
      exact hc (hci ▸ (componentFaces_mem.mp h).2 (pL x) hxT i hi)
    have he : T = V.image pR := by simpa [hU, padded] using e
    exact Finset.mem_image.mpr ⟨V, Finset.mem_filter.mpr ⟨hv, he ▸ h⟩, he.symm⟩

private theorem insertFaces (hm : 1 ≤ m) (s : Finset Comp) (T : Face) :
    T ∈ Kcut (insert c s) ↔ ∃ U ∈ KL, ∃ V ∈ J s, T = padded P U V := by
  constructor
  · intro h
    obtain ⟨hK, hS⟩ := componentFaces_mem.mp h
    obtain ⟨U, hu, V, hv, rfl⟩ := (parking_split cs χ m pos c hm T).mp hK
    refine ⟨U, hu, V, Finset.mem_filter.mpr ⟨hv, componentFaces_mem.mpr ⟨?_, ?_⟩⟩, rfl⟩
    · exact parking_subset cs χ m pos hK (Finset.subset_union_right)
    · intro x hx i hi
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have hne : compOf i ≠ c := fun e => padding_support y hi (pc_iff.mpr e)
      exact (Finset.mem_insert.mp (hS _ (Finset.mem_union_right _ (Finset.mem_image_of_mem pR hy)) i hi)).resolve_left hne
  · rintro ⟨U, hu, V, hv, rfl⟩
    obtain ⟨hv, hv'⟩ := Finset.mem_filter.mp hv
    refine componentFaces_mem.mpr ⟨(parking_split cs χ m pos c hm _).mpr ⟨U, hu, V, hv, rfl⟩, ?_⟩
    intro x hx i hi
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_insert.mpr (Or.inl (pc_iff.mp (padding_support y hi)))
    · exact Finset.mem_insert_of_mem ((componentFaces_mem.mp hv').2 x hx i hi)

private theorem rightFaces_erase (s : Finset Comp) (V : Finset (FussVtx {b // Q b}))
    (hv : V ∈ J s) (y : FussVtx {b // Q b}) : V.erase y ∈ J s := by
  obtain ⟨hV, hcut⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr
    ⟨parking_subset sysR (chiR cs (Split.neg hyp) χ) m pos hV (Finset.erase_subset _ _),
      componentFaces_subset cs χ m pos hcut (Finset.image_subset_image (Finset.erase_subset _ _))⟩

private theorem rightFaces_act (s : Finset Comp) (w : W) :
    (J s).image (Finset.image (P1BLK.actVtx sysR (psi cs (Split.neg hyp) w))) = J s := by
  apply translates_of_preserves sysR _ (psi cs (Split.neg hyp) w)
  intro V hv
  obtain ⟨hV, hcut⟩ := Finset.mem_filter.mp hv
  refine Finset.mem_filter.mpr ⟨?_, ?_⟩
  · rw [← parking_act sysR (chiR cs (Split.neg hyp) χ) m pos (psi cs (Split.neg hyp) w)]
    exact Finset.mem_image_of_mem _ hV
  · rw [padding_act cs (Split.neg hyp) w V]
    exact componentFaces_act cs χ m pos hcut w

end ComponentFaces

private def insertTuples {D : Type} [DecidableEq D] (I : D → Type)
    (c : D) (s : Finset D) (hc : c ∉ s) :
    ((d : ↥(insert c s)) → I d.1) ≃ (I c × ((d : ↥s) → I d.1)) where
  toFun b := (b ⟨c, Finset.mem_insert_self _ _⟩, fun d => b ⟨d, Finset.mem_insert_of_mem d.2⟩)
  invFun b d :=
    if h : d.1 = c then h.symm ▸ b.1 else b.2 ⟨d.1, (Finset.mem_insert.mp d.2).resolve_left h⟩
  left_inv b := by
    funext d
    obtain ⟨d, hd⟩ := d
    by_cases h : d = c
    · subst d
      simp
    · simp [h]
  right_inv b := by
    apply Prod.ext
    · simp
    · funext d
      have h : d.1 ≠ c := fun e => hc (e ▸ d.2)
      simp [h]

private theorem basis_reindex {B I J : Type} {K : Finset (Finset (FussVtx B))}
    {n : ℕ} {r : (B →₀ ℝ) × ℕ → ℕ} (e : I ≃ J)
    {β : J → Finset (FussVtx B) → ℚ} (hβ : ZBasisK K n r β) :
    ZBasisK K n r (fun i => β (e i)) := by
  refine ⟨fun i => hβ.1 (e i), ?_, ?_⟩
  · intro s a h i hi
    let a' (j : J) := a (e.symm j)
    have hs : ∑ j ∈ s.map e.toEmbedding, (a' j : ℚ) • β j = 0 := by
      simpa only [Finset.sum_map, Equiv.coe_toEmbedding, a', e.symm_apply_apply] using h
    have hzero := hβ.2.1 _ a' hs (e i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
    simpa only [a', e.symm_apply_apply] using hzero
  · intro z hz
    obtain ⟨s, a, h⟩ := hβ.2.2 z hz
    refine ⟨s.map e.symm.toEmbedding, a ∘ e, ?_⟩
    simpa only [Finset.sum_map, Equiv.coe_toEmbedding, Function.comp_apply, e.apply_symm_apply] using h

private def emptyChain {B : Type} (S : Finset (FussVtx B)) : ℚ :=
  if S = ∅ then 1 else 0

private theorem empty_face_basis {B I : Type} [Subsingleton I] (i₀ : I)
    (r : (B →₀ ℝ) × ℕ → ℕ) :
    ZBasisK {∅} 0 r (fun _ : I => emptyChain) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · intro S h
      by_cases e : S = ∅
      · simp [e]
      · exact (h (ite_eq_right e)).elim
    · funext T
      simp [bdFc]
    · intro S
      by_cases h : S = ∅
      · exact ⟨1, by simp [emptyChain, h]⟩
      · exact ⟨0, by simp [emptyChain, h]⟩
  · intro s a h i hi
    have e : s = {i} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hi, fun j _ => Subsingleton.elim j i⟩
    have hz := congrFun h ∅
    have ha : (a i : ℚ) = 0 := by simpa [e, emptyChain] using hz
    exact_mod_cast ha
  · intro z hz
    obtain ⟨a, ha⟩ := hz.2.2 ∅
    refine ⟨{i₀}, fun _ => a, ?_⟩
    funext S
    by_cases h : S = ∅
    · subst S
      simpa [emptyChain] using ha
    · have hz0 : z S = 0 := not_ne_iff.mp (fun hn => h (Finset.mem_singleton.mp (hz.1 S hn).1))
      simp [emptyChain, h, hz0]

section ComponentBasis

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)

local notation "Face" => Finset (FussVtx B)
local notation "Comp" => SimpleGraph.ConnectedComponent (F16.coxeterGraph M)
local notation "compOf" => SimpleGraph.connectedComponentMk (F16.coxeterGraph M)
local notation:max "Nodes" c:arg => {i // pc M c i}
local notation "crank" => (fun c : Comp => Fintype.card (Nodes c))

private def partSign (c : Comp) (w : W) : ℚ :=
  (-1 : ℚ) ^ (restr M (pc M c)).toCoxeterSystem.length (psi cs (compSplit M c) w)

private theorem rank_sum [Fintype Comp] :
    (∑ c : Comp, crank c) = Fintype.card B := by
  let e (c : Comp) : {i : B // compOf i = c} ≃ Nodes c :=
    Equiv.subtypeEquivRight fun _ => pc_iff.symm
  calc
    (∑ c : Comp, crank c) = Fintype.card (Σ c : Comp, Nodes c) := Fintype.card_sigma.symm
    _ = Fintype.card B :=
      Fintype.card_congr ((Equiv.sigmaCongrRight (fun c => (e c).symm)).trans (Equiv.sigmaFiberEquiv compOf))

private theorem sign_product [Fintype Comp] (w : W) :
    (-1 : ℚ) ^ cs.length w = ∏ c : Comp, partSign cs c w := by
  refine cs.simple_induction_left (p := fun w => (-1 : ℚ) ^ cs.length w =
    ∏ c : Comp, partSign cs c w) w ?_ ?_
  · simp [partSign]
  · intro u b h
    have hs : (∏ c : Comp, partSign cs c (cs.simple b)) = -1 := by
      rw [Finset.prod_eq_single_of_mem (compOf b) (Finset.mem_univ _)]
      · have hb : pc M (compOf b) b := pc_iff.mpr rfl
        simp [partSign, psi_simple, fC, hb, ← CoxeterMatrix.toCoxeterSystem_simple]
      · intro c _ hc
        have hb : ¬ pc M c b := fun h => hc (pc_iff.mp h).symm
        simp [partSign, psi_simple, fC, hb]
    rw [length_sign_mul, cs.length_simple, pow_one, h, ← hs, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun c _ => by simp only [partSign, map_mul, length_sign_mul]

variable [∀ c : (F16.coxeterGraph M).ConnectedComponent, Finite (restr M (pc M c)).Group]
  (pos : Bool) (ρ : (B →₀ ℝ) × ℕ → ℕ)

local notation "K" => parking cs χ m pos
local notation "Kcut" => componentFaces (M := M) K
local notation "cp" c => pc M c
local notation "csComp" c => CoxeterMatrix.toCoxeterSystem (restr M (cp c))
local notation "χComp" c => chiR cs (compSplit M c) χ

-- Join the component bases over a finite set of components of the ambient graph.
set_option maxHeartbeats 1200000 in
private theorem component_basis (hm : 1 ≤ m) (hρ : IsLabOrd cs χ m ρ)
    (I : Comp → Type) (act : ∀ c, W → I c → I c)
    (β : ∀ c, I c → Finset (FussVtx (Nodes c)) → ℚ)
    (hβ : ∀ c, ZBasisK (parking (csComp c) (χComp c) m pos) (crank c)
      (fun a => ρ (padLab (cp c) a)) (β c))
    (hAct : ∀ c w b, actCh (csComp c) (psi cs (compSplit M c) w) (β c b) =
      partSign cs c w • β c (act c w b)) (s : Finset Comp) :
    (∀ S ∈ Kcut s, S.card ≤ ∑ c ∈ s, crank c) ∧
    ∃ γ : ((d : ↥s) → I d.1) → Face → ℚ,
      ZBasisK (Kcut s) (∑ c ∈ s, crank c) ρ γ ∧
      ∀ w b, actCh cs w (γ b) = (∏ c ∈ s, partSign cs c w) • γ (fun d => act d.1 w (b d)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let i₀ : (d : ↥(∅ : Finset Comp)) → I d.1 := fun d => (Finset.notMem_empty _ d.2).elim
    letI : Subsingleton ((d : ↥(∅ : Finset Comp)) → I d.1) :=
      ⟨fun a b => funext fun d => (Finset.notMem_empty _ d.2).elim⟩
    simp only [componentFaces_empty cs χ m pos, Finset.sum_empty, Finset.prod_empty]
    refine ⟨?_, fun _ => emptyChain, empty_face_basis i₀ ρ, ?_⟩
    · intro S hS
      rw [Finset.mem_singleton.mp hS]
      simp
    · intro w b
      funext S
      simp [actCh, emptyChain]
  | insert c s hc ih =>
    obtain ⟨hnum, γ, hγ, hγact⟩ := ih
    let p := pc M c
    let q : B → Prop := fun i => ¬ p i
    have hp : Split (M := M) (p := p) := compSplit M c
    letI : Finite (restr M q).Group := finite_restr cs hp.neg
    let cs₁ := (restr M p).toCoxeterSystem
    let cs₂ := (restr M q).toCoxeterSystem
    let χ₁ := chiR cs hp χ
    let χ₂ := chiR cs hp.neg χ
    let K₁ := parking cs₁ χ₁ m pos
    let K₂ := rightFaces cs χ m pos c s
    let e := FSPL.padV q
    have he : Function.Injective e := HXFSPLAux.pad_vertex_injective
    let γ₂ (b : (d : ↥s) → I d.1) (V : Finset (FussVtx {i // q i})) := γ b (V.image e)
    have hImage : K₂.image (Finset.image e) = Kcut s := rightFaces_image cs χ m pos c hm hc
    have hJoin : ∀ T, T ∈ Kcut (insert c s) ↔ ∃ U ∈ K₁, ∃ V ∈ K₂, T = padded p U V :=
      insertFaces cs χ m pos c hm s
    have hRight : ZBasisK K₂ (∑ d ∈ s, crank d) (fun a => ρ (padLab q a)) γ₂ :=
      pull_basis e he K₂ _ _ ρ (fun x => rfl) (by rw [hImage]; exact hγ)
    have hAct₂ (w : W) (b : (d : ↥s) → I d.1) :
        actCh cs₂ (psi cs hp.neg w) (γ₂ b) =
          (∏ d ∈ s, partSign cs d w) • γ₂ (fun d => act d.1 w (b d)) := by
      funext V
      change γ b ((V.image (P1BLK.actVtx cs₂ (psi cs hp.neg w)⁻¹)).image e) = _
      rw [← map_inv, padding_act cs hp.neg]
      exact congrFun (hγact w b) (V.image e)
    have hn₁ (U) (hu : U ∈ K₁) : U.card ≤ crank c :=
      full_bound cs₁ χ₁ m hm U (parking_full cs₁ χ₁ m pos hu)
    have hn₂ (V) (hv : V ∈ K₂) : V.card ≤ ∑ d ∈ s, crank d := by
      rw [← Finset.card_image_of_injective V he]
      apply hnum
      rw [← hImage]
      exact Finset.mem_image_of_mem _ hv
    have hCross : ∀ x ∈ faceVertexSet K₁, ∀ y ∈ faceVertexSet K₂,
        ρ (labV (FSPL.padV p x)) ≠ ρ (labV (e y)) := by
      apply cross_rank p ρ cs χ m _ hρ
      intro U hu V hv
      exact parking_full cs χ m pos
        (componentFaces_mem.mp ((hJoin _).mpr ⟨U, hu, V, hv, rfl⟩)).1
    let βpair (b : I c × ((d : ↥s) → I d.1)) := joinChain p ρ K₁ K₂ (β c b.1) (γ₂ b.2)
    have hPair : ZBasisK (Kcut (insert c s)) (crank c + ∑ d ∈ s, crank d) ρ βpair :=
      join_basis p ρ hJoin
        (fun S hS x => componentFaces_subset cs χ m pos hS (Finset.erase_subset _ _))
        (fun U hu x => parking_subset cs₁ χ₁ m pos hu (Finset.erase_subset _ _))
        (rightFaces_erase cs χ m pos c s) hn₁ hn₂ hCross (hβ c) hRight
    have hPairAct (w : W) (b : I c × ((d : ↥s) → I d.1)) :
        actCh cs w (βpair b) = joinChain p ρ K₁ K₂
          (actCh cs₁ (psi cs hp w) (β c b.1)) (actCh cs₂ (psi cs hp.neg w) (γ₂ b.2)) := by
      funext T
      change joinChain p ρ K₁ K₂ (β c b.1) (γ₂ b.2) (T.image (P1BLK.actVtx cs w⁻¹)) =
        joinChain p ρ K₁ K₂
          (fun U => β c b.1 (U.image (P1BLK.actVtx cs₁ (psi cs hp w)⁻¹)))
          (fun V => γ₂ b.2 (V.image (P1BLK.actVtx cs₂ (psi cs hp.neg w)⁻¹))) T
      rw [← map_inv, ← map_inv]
      exact join_translate p ρ cs hp w⁻¹ (parking_act cs₁ χ₁ m pos (psi cs hp w⁻¹))
        (rightFaces_act cs χ m pos c s w⁻¹) (β c b.1) (γ₂ b.2) T
    refine ⟨?_, fun b => βpair (insertTuples I c s hc b), ?_, ?_⟩
    · intro T hT
      obtain ⟨U, hu, V, hv, rfl⟩ := (hJoin T).mp hT
      have hSep (x) (hx : x ∈ faceVertexSet K₁) (y) (hy : y ∈ faceVertexSet K₂) :
          FSPL.padV p x ≠ FSPL.padV q y :=
        fun h => hCross x hx y hy (congrArg (ρ ∘ labV) h)
      rw [padded_card p hSep (face_vertices hu) (face_vertices hv), Finset.sum_insert hc]
      exact Nat.add_le_add (hn₁ U hu) (hn₂ V hv)
    · rw [Finset.sum_insert hc]
      exact basis_reindex (insertTuples I c s hc) hPair
    · intro w b
      rw [hPairAct, hAct, hAct₂, join_smul, Finset.prod_insert hc]
      rfl

end ComponentBasis

private theorem signed_module {B W I : Type} [Fintype B] [Group W] [Finite W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (K : Finset (Finset (FussVtx B))) (act : W → I → I) (hf : Finite I)
    (hOne : ∀ i, act 1 i = i) (hMul : ∀ v w i, act (v * w) i = act v (act w i))
    (β : I → Finset (FussVtx B) → ℚ) (hβ : ZBasisK K (Fintype.card B) ρ β)
    (ha : ∀ w i, actCh cs w (β i) = (-1 : ℚ) ^ cs.length w • β (act w i)) :
    BASIS cs ρ K act := by
  classical
  let L := Finsupp.linearCombination ℤ β
  have hexp (f : I →₀ ℤ) : L f = ∑ i ∈ f.support, (f i : ℚ) • β i := by
    simpa only [Finsupp.sum, Int.cast_smul_eq_zsmul] using (Finsupp.linearCombination_apply (v := β) ℤ f)
  have hzero (f : I →₀ ℤ) (h : L f = 0) : f = 0 := by
    have hz := hβ.2.1 f.support f ((hexp f).symm.trans h)
    ext i
    change f i = 0
    by_cases hi : i ∈ f.support
    · exact hz i hi
    · exact Finsupp.notMem_support_iff.mp hi
  have hinj : Function.Injective L := by
    intro f g e
    exact sub_eq_zero.mp (hzero (f - g) (by rw [map_sub, e, sub_self]))
  let A (w : W) : (Finset (FussVtx B) → ℚ) →ₗ[ℤ] (Finset (FussVtx B) → ℚ) :=
    { toFun := actCh cs w, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let P (w : W) := Finsupp.lmapDomain ℤ ℤ (act w)
  have hL (w : W) (f : I →₀ ℤ) :
      (-1 : ℤ) ^ cs.length w • L (P w f) = A w (L f) := by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g h₁ h₂ => simp only [map_add, smul_add, h₁, h₂]
    | single i n =>
      have hP : P w (Finsupp.single i n) = Finsupp.single (act w i) n := Finsupp.mapDomain_single
      rw [hP]
      simp only [L, Finsupp.linearCombination_single, map_smul]
      rw [show A w (β i) = (-1 : ℤ) ^ cs.length w • β (act w i) by
        rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_pow, Int.cast_neg, Int.cast_one]
        exact ha w i]
      exact smul_comm _ _ _
  let E := TensorProduct.lid ℤ (I →₀ ℤ)
  refine ⟨hf, hOne, hMul, ⟨β, hβ, ha⟩, L.comp E.toLinearMap, hinj.comp E.injective, ?_, ?_⟩
  · intro z
    constructor
    · rintro ⟨t, rfl⟩
      change IntTopK K (Fintype.card B) ρ (L (E t))
      rw [hexp]
      exact sum_top _ _ β (fun i _ => hβ.1 i)
    · intro hz
      obtain ⟨s, a, h⟩ := hβ.2.2 z hz
      refine ⟨E.symm (∑ i ∈ s, Finsupp.single i (a i)), ?_⟩
      change L (E (E.symm (∑ i ∈ s, Finsupp.single i (a i)))) = z
      rw [E.apply_symm_apply, map_sum, h]
      simp only [L, Finsupp.linearCombination_single, Int.cast_smul_eq_zsmul]
  · intro w n f
    change L (E (((-1 : ℤ) ^ cs.length w * n) ⊗ₜ[ℤ] P w f)) =
      A w (L (E (n ⊗ₜ[ℤ] f)))
    simp only [E, TensorProduct.lid_tmul]
    calc
      _ = n • ((-1 : ℤ) ^ cs.length w • L (P w f)) := by
        rw [mul_comm, mul_smul, map_smul, map_smul]
      _ = _ := by rw [hL w f, map_smul, map_smul]

section Assembly

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W)
  [∀ c : (F16.coxeterGraph M).ConnectedComponent, Finite (restr M (pc M c)).Group]
  (χ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ)

local notation "Face" => Finset (FussVtx B)
local notation "Comp" => SimpleGraph.ConnectedComponent (F16.coxeterGraph M)
local notation:max "Nodes" c:arg => {i // pc M c i}
local notation "sys" c => CoxeterMatrix.toCoxeterSystem (restr M (pc M c))
local notation "κ" c => chiR cs (compSplit M c) χ

private theorem tuple_basis (pos : Bool) (hm : 1 ≤ m) (hρ : IsLabOrd cs χ m ρ)
    (I : Comp → Type) (act : ∀ c, W → I c → I c) (fin : ∀ c, Finite (I c))
    (hOne : ∀ c b, act c 1 b = b) (hMul : ∀ c v w b, act c (v * w) b = act c v (act c w b))
    (hPart : ∀ c, ∃ β : I c → Finset (FussVtx (Nodes c)) → ℚ,
      ZBasisK (parking (sys c) (κ c) m pos) (Fintype.card (Nodes c)) (fun a => ρ (padLab (pc M c) a)) β ∧
      ∀ w b, actCh (sys c) (psi cs (compSplit M c) w) (β b) = partSign cs c w • β (act c w b)) :
    BASIS cs ρ (parking cs χ m pos) (fun w (b : (c : Comp) → I c) c => act c w (b c)) := by
  classical
  letI : Finite Comp := Finite.of_surjective _ (comp_surjective M)
  letI : Fintype Comp := Fintype.ofFinite _
  letI (c : Comp) : Finite (I c) := fin c
  choose β hb ha using hPart
  obtain ⟨_, γ, hγ, hγact⟩ := component_basis cs χ m pos ρ hm hρ I act β hb ha Finset.univ
  have hK : componentFaces (M := M) (parking cs χ m pos) Finset.univ = parking cs χ m pos := by
    ext S
    simp [componentFaces_mem]
  let e : ((c : Comp) → I c) ≃ ((c : ↥(Finset.univ : Finset Comp)) → I c.1) :=
    { toFun := fun b c => b c.1
      invFun := fun b c => b ⟨c, Finset.mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [hK, rank_sum (M := M)] at hγ
  refine signed_module cs ρ _ _ (inferInstance : Finite ((c : Comp) → I c))
    (fun b => funext fun c => hOne c (b c)) (fun v w b => funext fun c => hMul c v w (b c))
    (fun b => γ (e b)) (basis_reindex e hγ) ?_
  intro w b
  rw [hγact, sign_product cs]
  rfl

private theorem component_rank_inj (hρ : IsLabOrd cs χ m ρ) (c : Comp)
    {r : (Nodes c →₀ ℝ) × ℕ → ℕ} (hr : IsLabOrd (sys c) (κ c) m r)
    {S : Finset (FussVtx (Nodes c))} (hS : S ∈ cpfL (sys c) (κ c) m) :
    Set.InjOn ((ρ ∘ padLab (pc M c)) ∘ labV) (S : Set (FussVtx (Nodes c))) := by
  intro x hx y hy e
  have hlabel (x : FussVtx (Nodes c)) (hx : x ∈ S) :
      padLab (pc M c) (labV x) ∈ labelsM cs m := by
    have h := full_label (sys c) (κ c) m hS hx
    have hroot : (labV x).1 ∈ aPos (sys c) := by
      unfold labelsM at h
      exact (Finset.mem_product.mp (P1FCP.mem_filter_any.mp h).1).1
    exact (HXFSPLAux.label_pad_iff cs (compSplit M c) m (labV x) hroot).mpr h
  have hpad := hρ.1 (hlabel x hx) (hlabel y hy) e
  have hcolour : (labV x).2 = (labV y).2 :=
    congrArg (fun a : (B →₀ ℝ) × ℕ => a.2) hpad
  have hl : labV x = labV y :=
    Prod.ext (emb_injective (congrArg Prod.fst hpad)) hcolour
  exact rank_inj hr hS hx hy (congrArg r hl)

private theorem component_orientation (hρ : IsLabOrd cs χ m ρ) (pos : Bool) (c : Comp)
    {r : (Nodes c →₀ ℝ) × ℕ → ℕ} (hr : IsLabOrd (sys c) (κ c) m r)
    {I : Type} (act : (restr M (pc M c)).Group → I → I)
    (h : ∃ β : I → Finset (FussVtx (Nodes c)) → ℚ,
      ZBasisK (parking (sys c) (κ c) m pos) (Fintype.card (Nodes c)) r β ∧
      ∀ w b, actCh (sys c) w (β b) = (-1 : ℚ) ^ (sys c).length w • β (act w b)) :
    ∃ β : I → Finset (FussVtx (Nodes c)) → ℚ,
      ZBasisK (parking (sys c) (κ c) m pos) (Fintype.card (Nodes c)) (fun a => ρ (padLab (pc M c) a)) β ∧
      ∀ w b, actCh (sys c) (psi cs (compSplit M c) w) (β b) =
        partSign cs c w • β (act (psi cs (compSplit M c) w) b) := by
  obtain ⟨β, hb, he⟩ := h
  have full (S) (hS : S ∈ parking (sys c) (κ c) m pos) := parking_full (sys c) (κ c) m pos hS
  obtain ⟨γ, hg, ha⟩ := reorient_basis (sys c) _ _ r (ρ ∘ padLab (pc M c))
    (fun S hS => rank_inj hr (full S hS)) (fun S hS => component_rank_inj cs χ m ρ hρ c hr (full S hS))
    act hb he
  exact ⟨γ, hg, fun w b => ha (psi cs (compSplit M c) w) b⟩

private theorem order_pair {D G : Type} [Fintype D] [Group G] [Finite G] {N : CoxeterMatrix D}
    {cs' : CoxeterSystem N G} (χ' : Bicolouring cs') (m : ℕ) :
    (∃ r, IsLabOrd cs' χ' m r) ∧ (∃ r, IsLabOrd cs' (P1T51B.swapC χ') m r) := by
  have h (κ' : Bicolouring cs') : ∃ r, IsLabOrd cs' κ' m r := by
    first
    | exact HXP1H12CAux.label_order_exists κ' m
    | classical
      let L := labelsM cs' m
      let E := Fintype.equivFin ↥L
      let N := Fintype.card ↥L
      let t (a : (D →₀ ℝ) × ℕ) := if ha : a ∈ L then (E ⟨a, ha⟩).val else 0
      let r (a : (D →₀ ℝ) × ℕ) := P1OF.pos κ' m a * N + t a
      have ht (a) (ha : a ∈ L) : t a = (E ⟨a, ha⟩).val := dite_eq_left ha
      have hp (a b) (ha : a ∈ L) (hab : P1OF.pos κ' m a < P1OF.pos κ' m b) : r a < r b := by
        have hta : t a < N := (ht a ha).trans_lt (E ⟨a, ha⟩).isLt
        calc
          r a < P1OF.pos κ' m a * N + N := Nat.add_lt_add_left hta _
          _ = (P1OF.pos κ' m a + 1) * N := (Nat.succ_mul _ _).symm
          _ ≤ P1OF.pos κ' m b * N := Nat.mul_le_mul_right _ hab
          _ ≤ r b := Nat.le_add_right _ _
      refine ⟨r, ?_, fun a ha b _ hab => hp a b ha hab⟩
      intro a ha b hb e
      have eq : P1OF.pos κ' m a = P1OF.pos κ' m b :=
        le_antisymm (le_of_not_gt (fun h => (hp b a hb h).ne e.symm))
          (le_of_not_gt (fun h => (hp a b ha h).ne e))
      have et : t a = t b := Nat.add_left_cancel (by simpa only [r, eq] using e)
      rw [ht a ha, ht b hb] at et
      exact congrArg Subtype.val (E.injective (Fin.ext et))
  exact ⟨h χ', h (P1T51B.swapC χ')⟩

private theorem finite_blocks {D G : Type} [Fintype D] [Group G] [Finite G] {N : CoxeterMatrix D}
    (sys' : CoxeterSystem N G) (κ' : Bicolouring sys') (m : ℕ) (r : (D →₀ ℝ) × ℕ → ℕ)
    (family : Finset ((D →₀ ℝ) × ℕ) → Prop) (L : Finset (Finset ((D →₀ ℝ) × ℕ)))
    (h : ∀ C, family C → C ∈ L) : Finite (P1MDET.blockSet sys' κ' m r family) := by
  letI : Finite {C // family C} :=
    Finite.of_injective (fun C : {C // family C} => (⟨C.1, h C.1 C.2⟩ : ↥L))
      (fun _ _ e => Subtype.ext (congrArg (fun C : ↥L => C.1) e))
  infer_instance

private theorem full_assembly (hm : 1 ≤ m) (hρ : IsLabOrd cs χ m ρ)
    (ρc : ∀ c : Comp, (Nodes c →₀ ℝ) × ℕ → ℕ)
    (hρc : ∀ c, IsLabOrd (sys c) (κ c) m (ρc c)) :
    BASIS cs ρ (cpfL cs χ m) (tupActF cs χ m ρc) := by
  let I (c : Comp) := P1MDET.blockSet (sys c) (κ c) m (ρc c) (IsCl (κ c) m)
  let act (c : Comp) (w : (restr M (pc M c)).Group) (b : I c) : I c := ⟨b.1, w • b.2⟩
  refine tuple_basis cs χ m ρ false hm hρ I (fun c w => act c (psi cs (compSplit M c) w)) ?_ ?_ ?_ ?_
  · intro c
    exact finite_blocks (sys c) (κ c) m (ρc c) _ (gammaP (κ c) m) fun C hC => hC.1
  · intro c b
    simp [act]
  · intro c v w b
    simp [act, map_mul, mul_smul]
  · intro c
    obtain ⟨t, ht⟩ := (order_pair (κ c) m).2
    exact component_orientation cs χ m ρ hρ false c (hρc c) (act c)
      (irreducible_full (sys c) (κ c) m (HXP1COMPSAux.component_irreducible M c) hm (hρc c) ht)

set_option maxHeartbeats 1000000 in
private theorem positive_assembly (hm : 1 ≤ m) (hρ : IsLabOrd cs χ m ρ)
    (ρc : ∀ c : Comp, (Nodes c →₀ ℝ) × ℕ → ℕ)
    (hρc : ∀ c, IsLabOrd (sys c) (P1T51B.swapC (κ c)) m (ρc c)) :
    BASIS cs ρ (P1T51B.cpfPos cs χ m) (tupActP cs χ m ρc) := by
  let I (c : Comp) := P1MDET.blockSet (sys c) (P1T51B.swapC (κ c)) m (ρc c) (Fam (κ c) m)
  let act (c : Comp) (w : (restr M (pc M c)).Group) (b : I c) : I c := ⟨b.1, w • b.2⟩
  refine tuple_basis cs χ m ρ true hm hρ I (fun c w => act c (psi cs (compSplit M c) w)) ?_ ?_ ?_ ?_
  · intro c
    refine finite_blocks (sys c) (P1T51B.swapC (κ c)) m (ρc c) _
      ((gammaP (κ c) m).image (fun C => C.image (P1T51B.H (κ c) m))) ?_
    intro C' hC'
    change Fam (κ c) m C' at hC'
    obtain ⟨C, hC, e⟩ := hC'
    apply P1FCP.mem_image_any.mpr
    refine ⟨C, hC.1.1, ?_⟩
    rw [e]
    ext a
    simp only [P1FCP.mem_image_any]
  · intro c b
    simp [act]
  · intro c v w b
    simp [act, map_mul, mul_smul]
  · intro c
    obtain ⟨r, hr⟩ := (order_pair (κ c) m).1
    exact component_orientation cs χ m ρ hρ true c hr (act c)
      (irreducible_positive (sys c) (κ c) m (HXP1COMPSAux.component_irreducible M c) hm hr (hρc c))

end Assembly

end

end HXP1RED14Aux

theorem P1RED14.unitProof_P1RED14 : P1RED14.UNIT_P1RED14 := by
  intro B W _ _ M _ _ cs _ χ m hm ρ hρ
  exact ⟨fun ρc hρc => HXP1RED14Aux.full_assembly cs χ m ρ hm hρ ρc hρc,
    fun ρc hρc => HXP1RED14Aux.positive_assembly cs χ m ρ hm hρ ρc hρc⟩
