/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1hom
public import Library.Steps.P1i72

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1MDET

open F1 F16 FUSS P1OF

/-- The determinant `det(g) = (-1)^ℓ(g)` as a representation of `W` on `ℤ`. -/
noncomputable def detRepW {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) : Representation ℤ W ℤ where
  toFun g := ((-1 : ℤ) ^ cs.length g) • LinearMap.id
  map_one' := by ext; simp
  map_mul' g h := by
    ext
    have hm : cs.length (g * h) % 2 = (cs.length g + cs.length h) % 2 := cs.length_mul_mod_two _ _
    have e : (-1 : ℤ) ^ cs.length (g * h) = (-1 : ℤ) ^ cs.length g * (-1 : ℤ) ^ cs.length h := by
      rw [← pow_add, neg_one_pow_eq_pow_mod_two (n := cs.length (g * h)), hm, ← neg_one_pow_eq_pow_mod_two]
    simp [e, mul_assoc]

/-- The `W`-set of the blocks of the family `Fam`: `∐_C W / G_C`. -/
abbrev blockSet {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (κ : Bicolouring cs) (m : ℕ)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop) : Type :=
  Σ C : {C : Finset ((B →₀ ℝ) × ℕ) // Fam C}, W ⧸ Subgroup.closure ((P1C53B.WF cs κ (Dset κ m ρ C.1) : Finset W) : Set W)

/-- The permutation representation of `W` on `ℤ[B]`. -/
noncomputable def permRep {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (κ : Bicolouring cs) (m : ℕ)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop) : Representation ℤ W (blockSet cs κ m ρ Fam →₀ ℤ) where
  toFun w := Finsupp.lmapDomain ℤ ℤ (fun x : blockSet cs κ m ρ Fam => (⟨x.1, w • x.2⟩ : blockSet cs κ m ρ Fam))
  map_one' := by
    refine LinearMap.ext (fun l => ?_)
    change Finsupp.mapDomain (fun x : blockSet cs κ m ρ Fam => (⟨x.1, (1 : W) • x.2⟩ : blockSet cs κ m ρ Fam)) l = l
    have h : (fun x : blockSet cs κ m ρ Fam => (⟨x.1, (1 : W) • x.2⟩ : blockSet cs κ m ρ Fam)) = id := by
      funext x
      simp
    rw [h]
    exact Finsupp.mapDomain_id
  map_mul' w₁ w₂ := by
    refine LinearMap.ext (fun l => ?_)
    change Finsupp.mapDomain (fun x : blockSet cs κ m ρ Fam => (⟨x.1, (w₁ * w₂) • x.2⟩ : blockSet cs κ m ρ Fam)) l =
      Finsupp.mapDomain (fun x : blockSet cs κ m ρ Fam => (⟨x.1, w₁ • x.2⟩ : blockSet cs κ m ρ Fam))
        (Finsupp.mapDomain (fun x : blockSet cs κ m ρ Fam => (⟨x.1, w₂ • x.2⟩ : blockSet cs κ m ρ Fam)) l)
    rw [← Finsupp.mapDomain_comp]
    congr 1
    funext x
    simp [mul_smul]

open Classical in
/-- `H̃_{n-1}(Σ; ℤ) ≅ det ⊗ ℤ[B]` for one frame `(κ, ρ, Fam)`. -/
def MODDET {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (κ : Bicolouring cs) (m : ℕ)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop) : Prop :=
  ∃ ψ : TensorProduct ℤ ℤ (blockSet cs κ m ρ Fam →₀ ℤ) →ₗ[ℤ] (Finset (FussVtx B) → ℚ),
    Function.Injective ψ ∧
    (∀ z : Finset (FussVtx B) → ℚ, z ∈ Set.range ψ ↔ (P1HOM.IsTopCyc cs κ m ρ Fam z ∧ ∀ S, ∃ k : ℤ, z S = (k : ℚ))) ∧
    ∀ (w : W) (t : TensorProduct ℤ ℤ (blockSet cs κ m ρ Fam →₀ ℤ)),
      ψ (Representation.tprod (detRepW cs) (permRep cs κ m ρ Fam) w t) = P1HOM.actCh cs w (ψ t)

/-- Theorem 1.4, `H̃_{n-1}(Σ; ℤ) ≅ det ⊗ ℤ[B]`, both complexes, irreducible `W`. -/
def UNIT_P1MDET : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
    ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ' →
      MODDET cs χ m ρ (IsCl χ m) ∧ MODDET cs (P1T51B.swapC χ) m ρ' (P1HOM.Fam χ m)

end P1MDET

namespace HXP1MDETAux

open F1 F16 FUSS P1OF P1MDET
open scoped BigOperators TensorProduct

open private wf_one wf_mul wf_inv from Library.Steps.P1hom
open private sum_integral sum_support sum_cycle from Library.Steps.P1i72

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} {κ : Bicolouring cs}

local notation "Cl" => Finset ((B →₀ ℝ) × ℕ)
local notation "Chain" => Finset (FussVtx B) → ℚ

private theorem mem_wf_of_mem_closure (D : Cl) {g : W}
    (hg : g ∈ Subgroup.closure ((P1C53B.WF cs κ D : Finset W) : Set W)) :
    g ∈ P1C53B.WF cs κ D :=
  Subgroup.closure_induction (p := fun v _ => v ∈ P1C53B.WF cs κ D)
    (fun _ hv => hv) (wf_one D) (fun _ _ _ _ hv hw => wf_mul hv hw)
    (fun _ _ hv => wf_inv hv) hg

variable {m : ℕ} {ρ : (B →₀ ℝ) × ℕ → ℕ}

local notation "G" => fun C : Cl =>
  Subgroup.closure ((P1C53B.WF cs κ (Dset κ m ρ C) : Finset W) : Set W)

/-- Extend the integral block basis to the determinant-twisted permutation module. -/
theorem moddet_of_prop72F {family : Cl → Prop} (h : P1I72.PROP72F cs κ m ρ family) :
    MODDET cs κ m ρ family := by
  classical
  let Idx := blockSet cs κ m ρ family
  obtain ⟨d0, d, x, β, hspec⟩ := h.1
  obtain ⟨hβ, hIndependent, hSpan⟩ := h.2 d0 d x β hspec
  let mkBlock (C : {C : Cl // family C}) (u : W) : Idx := ⟨C, QuotientGroup.mk u⟩
  let b (i : Idx) : Chain := β i.1.1 i.2.out
  have b_mk (C : {C : Cl // family C}) (u : W) : b (mkBlock C u) = β C.1 u := by
    let q : W ⧸ G C.1 := QuotientGroup.mk u
    have hq : q.out⁻¹ * u ∈ G C.1 := QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
    exact (hβ C.1 C.2).2.1 q.out u (mem_wf_of_mem_closure _ hq)
  have b_cycle (i : Idx) : P1REL.IsIntCh (b i) ∧ P1HOM.IsTopCyc cs κ m ρ family (b i) :=
    (hβ i.1.1 i.1.2).2.2.2.1 i.2.out
  have b_act (w : W) (i : Idx) :
      P1HOM.actCh cs w (b i) = (-1 : ℤ) ^ cs.length w • b ⟨i.1, w • i.2⟩ := by
    obtain ⟨C, q⟩ := i
    refine QuotientGroup.induction_on q ?_
    intro u
    change P1HOM.actCh cs w (b (mkBlock C u)) =
      (-1 : ℤ) ^ cs.length w • b (mkBlock C (w * u))
    rw [b_mk, b_mk, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_pow, Int.cast_neg, Int.cast_one]
    exact (hβ C.1 C.2).2.2.2.2 u w

  -- Distinct cosets give distinct block representatives in the independence clause.
  have block_eq (i j : Idx) (he : P1I72.BlkEq cs κ m ρ (i.1.1, i.2.out) (j.1.1, j.2.out)) :
      i = j := by
    obtain ⟨C, q⟩ := i
    obtain ⟨D, r⟩ := j
    have eCD : C = D := Subtype.ext he.1
    subst D
    have hqr : (QuotientGroup.mk q.out : W ⧸ G C.1) = QuotientGroup.mk r.out :=
      QuotientGroup.eq.mpr (Subgroup.subset_closure he.2)
    exact congrArg (fun t => (⟨C, t⟩ : Idx))
      ((QuotientGroup.out_eq' q).symm.trans (hqr.trans (QuotientGroup.out_eq' r)))
  let rep : Idx ↪ Cl × W :=
    ⟨fun i => (i.1.1, i.2.out), by
      intro i j hij
      apply block_eq
      change (i.1.1, i.2.out) = (j.1.1, j.2.out) at hij
      rw [hij]
      exact ⟨rfl, by simpa only [inv_mul_cancel] using
        (wf_one (cs := cs) (κ := κ) (Dset κ m ρ j.1.1))⟩⟩

  let toChains := Finsupp.linearCombination ℤ b
  have expansion (f : Idx →₀ ℤ) : toChains f = ∑ i ∈ f.support, (f i : ℚ) • b i := by
    simpa only [Finsupp.sum, Int.cast_smul_eq_zsmul] using
      (Finsupp.linearCombination_apply (v := b) ℤ f)
  have zero_coeffs (f : Idx →₀ ℤ) (hf : toChains f = 0) : f = 0 := by
    let y := Finsupp.embDomain rep f
    have hsum : ∑ p ∈ f.support.map rep, (y p : ℚ) • β p.1 p.2 = 0 := by
      rw [Finset.sum_map]
      simp only [y, Finsupp.embDomain_apply_self]
      exact (expansion f).symm.trans hf
    have hy := hIndependent (f.support.map rep) y
      (fun p hp => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp
        exact i.1.2)
      (fun p hp q hq hne he => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hq
        exact hne (congrArg rep (block_eq i j he)))
      hsum
    ext i
    by_cases hi : i ∈ f.support
    · simpa only [y, Finsupp.embDomain_apply_self, Finsupp.zero_apply] using
        hy (rep i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
    · exact Finsupp.notMem_support_iff.mp hi
  have injective : Function.Injective toChains := by
    intro f g hfg
    apply sub_eq_zero.mp (zero_coeffs (f - g) ?_)
    rw [map_sub, hfg, sub_self]

  have image_cycle (f : Idx →₀ ℤ) :
      P1HOM.IsTopCyc cs κ m ρ family (toChains f) ∧ P1REL.IsIntCh (toChains f) := by
    rw [expansion]
    refine ⟨⟨?_, ?_⟩, sum_integral _ _ _ (fun i _ => (b_cycle i).1)⟩
    · intro S hS
      obtain ⟨i, _, hi⟩ := sum_support _ _ _ hS
      exact (b_cycle i).2.1 S hi
    · exact sum_cycle (cs := cs) (κ := κ) (m := m) (ρ := ρ)
        f.support f b (fun i _ => (b_cycle i).2.2)
  have cycle_in_image (z : Chain) (hz : P1HOM.IsTopCyc cs κ m ρ family z)
      (hzInt : P1REL.IsIntCh z) : ∃ f, toChains f = z := by
    obtain ⟨s, y, hs, he⟩ := hSpan z hzInt hz
    let f : Idx →₀ ℤ := ∑ p ∈ s.attach,
      Finsupp.single (mkBlock ⟨p.1.1, hs p.1 p.2⟩ p.1.2) (y p.1)
    refine ⟨f, ?_⟩
    calc
      toChains f = ∑ p ∈ s.attach, (y p.1 : ℚ) • β p.1.1 p.1.2 := by
        simp only [f, map_sum, toChains, Finsupp.linearCombination_single,
          b_mk, Int.cast_smul_eq_zsmul]
      _ = z := (Finset.sum_attach s (fun p => (y p : ℚ) • β p.1 p.2)).trans he.symm

  let act (w : W) : Chain →ₗ[ℤ] Chain :=
    { toFun := P1HOM.actCh cs w
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have equivariant (w : W) (f : Idx →₀ ℤ) :
      (-1 : ℤ) ^ cs.length w • toChains (permRep cs κ m ρ family w f) = act w (toChains f) := by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, smul_add, hf, hg]
    | single i n =>
      have hperm : permRep cs κ m ρ family w (Finsupp.single i n) =
          Finsupp.single (⟨i.1, w • i.2⟩ : Idx) n := by
        change Finsupp.mapDomain _ (Finsupp.single i n) = _
        exact Finsupp.mapDomain_single
      rw [hperm]
      simp only [toChains, Finsupp.linearCombination_single, map_smul]
      rw [show act w (b i) = _ from b_act w i]
      exact smul_comm _ _ _

  let lid := TensorProduct.lid ℤ (Idx →₀ ℤ)
  refine ⟨toChains.comp lid.toLinearMap, injective.comp lid.injective, ?_, ?_⟩
  · intro z
    constructor
    · rintro ⟨t, rfl⟩
      exact image_cycle (lid t)
    · rintro ⟨hz, hzInt⟩
      obtain ⟨f, hf⟩ := cycle_in_image z hz hzInt
      refine ⟨lid.symm f, ?_⟩
      change toChains (lid (lid.symm f)) = z
      rw [lid.apply_symm_apply, hf]
  · intro w t
    obtain ⟨f, rfl⟩ := lid.symm.surjective t
    change toChains (lid (Representation.tprod (detRepW cs) (permRep cs κ m ρ family) w
      (lid.symm f))) = act w (toChains (lid (lid.symm f)))
    rw [lid.apply_symm_apply]
    change toChains (lid (Representation.tprod (detRepW cs) (permRep cs κ m ρ family) w
      ((1 : ℤ) ⊗ₜ[ℤ] f))) = act w (toChains f)
    have hdet : detRepW cs w (1 : ℤ) = (-1 : ℤ) ^ cs.length w := by
      change (-1 : ℤ) ^ cs.length w • (1 : ℤ) = _
      simp
    rw [Representation.tprod_apply, TensorProduct.map_tmul, hdet, TensorProduct.lid_tmul, map_smul]
    exact equivariant w f

end HXP1MDETAux

theorem P1MDET.unitProof_P1MDET : P1MDET.UNIT_P1MDET := by
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ ρ' hρ'
  have h72 : P1I72.PROP72 := P1I72.unitProof_P1I72
  obtain ⟨hFull, hPositive⟩ := h72 B W M cs hirr χ m hm ρ hρ ρ' hρ'
  exact ⟨HXP1MDETAux.moddet_of_prop72F hFull, HXP1MDETAux.moddet_of_prop72F hPositive⟩
