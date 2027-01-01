/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1pfo
public import Library.Steps.P1blc
public import Library.Steps.P1c58lz

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1C74S

open F1 F16 FUSS P1OF

open Classical in
/-- Corollary 7.4, the matching of the procedure exists (full complex). -/
def UNIT_P1C74S : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ) (hm : 0 < m), ∀ (ρ : (B →₀ ℝ) × ℕ → ℕ), IsLabOrd cs χ m ρ →
      ∃ σ : (Fin m → W) → Finset ((B →₀ ℝ) × ℕ), Set.BijOn σ (P1PF.chainsNC cs χ m) {C | IsCl χ m C} ∧
        ∃ u : (Fin m → W) → W, ∀ w, w ∈ P1PF.chainsNC cs χ m →
          Submodule.map (CoxeterSystem.geometricRepresentation cs (u w)) (P1BLC.spanPts (pf χ (Dset χ m ρ (σ w)) (1 : W))) =
            PRINTBR.fixSp cs (w ⟨0, hm⟩)

end P1C74S

namespace HXP1C74SAux

open F1 F16 FUSS P1OF
open F16.Glue (geometricRepresentation_mul_apply geometricRepresentation_inv_apply_apply
  geometricRepresentation_apply_inv_apply)

section Geometry

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "V" => B →₀ ℝ
local notation "geom" => CoxeterSystem.geometricRepresentation cs

private theorem stabilizer_iff_le_fix (X : Submodule ℝ V) (g : W) :
    g ∈ P1C58L.stabX cs X ↔ X ≤ PRINTBR.fixSp cs g := by
  let : MulAction W V := MulAction.compHom V geom
  have hset : {a : W | ∀ x ∈ X, geom a x = x} =
      (fixingSubgroup W (X : Set V) : Set W) := by
    ext a
    exact (mem_fixingSubgroup_iff (s := (X : Set V)) (m := a)).symm
  rw [P1C58L.stabX, hset, Subgroup.closure_eq, mem_fixingSubgroup_iff]
  exact ⟨fun h _ hx => HXPRINTBR.mem_fix.mpr (h _ hx),
    fun h _ hx => HXPRINTBR.mem_fix.mp (h hx)⟩

private theorem translated_le_fix_iff (X : Submodule ℝ V) (u g : W) :
    X.map (geom u) ≤ PRINTBR.fixSp cs g ↔ X ≤ PRINTBR.fixSp cs (u⁻¹ * (g * u)) := by
  constructor
  · intro h x hx
    have he := HXPRINTBR.mem_fix.mp (h (Submodule.mem_map_of_mem hx))
    apply HXPRINTBR.mem_fix.mpr
    simp only [geometricRepresentation_mul_apply, he, geometricRepresentation_inv_apply_apply]
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    have he := congrArg (geom u) (HXPRINTBR.mem_fix.mp (h hx))
    apply HXPRINTBR.mem_fix.mpr
    simpa only [geometricRepresentation_mul_apply, geometricRepresentation_apply_inv_apply] using he

private theorem label_span_le_fix_iff [Fintype B] [Finite W] (χ : Bicolouring cs)
    (D : Finset (V × ℕ)) (g : W) :
    Submodule.span ℝ {x : V | ∃ a ∈ D, x = lamL χ a} ≤ PRINTBR.fixSp cs g ↔
      g ∈ P1C53B.WF cs χ D := by
  rw [Submodule.span_le]
  simp only [P1C53B.WF, P1FCP.mem_filter_any, P1FCP.mem_univ_any, true_and]
  constructor
  · intro h a ha
    exact HXPRINTBR.mem_fix.mp (h ⟨a, ha, rfl⟩)
  · rintro h x ⟨a, ha, rfl⟩
    exact HXPRINTBR.mem_fix.mpr (h a ha)

private theorem translated_span_eq_fix [Fintype B] [DecidableEq B] [Finite W]
    (hir : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m)
    {C D : Finset (V × ℕ)} (hC : IsCl χ m C) (hD : D ⊆ C) (u w : W)
    (hfix : ∀ g : W, PRINTBR.fixSp cs w ≤ PRINTBR.fixSp cs g ↔
      (Submodule.span ℝ {x : V | ∃ a ∈ D, x = lamL χ a}).map (geom u) ≤ PRINTBR.fixSp cs g) :
    (Submodule.span ℝ {x : V | ∃ a ∈ D, x = lamL χ a}).map (geom u) = PRINTBR.fixSp cs w := by
  classical
  let X := Submodule.span ℝ {x : V | ∃ a ∈ D, x = lamL χ a}
  apply le_antisymm ((hfix w).mp le_rfl)
  intro y hy
  let x := geom u⁻¹ y
  refine Submodule.mem_map.mpr ⟨x, ?_, geometricRepresentation_apply_inv_apply cs u y⟩
  change x ∈ X
  have hli : LinearIndependent ℝ (fun a : C => lamL χ a.1) :=
    (P1L44S.unitProof_P1L44S B W M cs hir χ m hm).1 C hC.1
  have hfull : Submodule.span ℝ (Set.range fun a : C => lamL χ a.1) = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top, Module.finrank_finsupp_self, finrank_span_eq_card hli, Fintype.card_coe, hC.2]
  let basis := Module.Basis.mk hli hfull.ge
  have hbasis (a : C) : basis a = lamL χ a.1 := Module.Basis.mk_apply _ _ a
  have expansion : ∑ a : C, basis.repr x a • lamL χ a.1 = x := by
    simpa only [hbasis] using basis.sum_repr x
  -- A wall opposite a label outside D detects the coefficient of that label.
  have hcoeff (a : C) (ha : a.1 ∉ D) : basis.repr x a = 0 := by
    let r := wallR cs (lamL χ) C a.1
    let t := rootRefl cs r
    have wall := P1MIN2.l44_proved B W M cs hir χ m hm C hC a.1 a.2
    have ht : X ≤ PRINTBR.fixSp cs t := by
      apply Submodule.span_le.mpr
      rintro v ⟨b, hb, rfl⟩
      exact HXPRINTBR.mem_fix.mpr
        ((F73.RootApi.rootRefl_fix_iff cs wall.1.1 _).mpr
          (wall.2.1 b (hD hb) (fun e => ha (e ▸ hb))))
    have hconj : u⁻¹ * ((u * t * u⁻¹) * u) = t := by group
    have htranslate : X.map (geom u) ≤ PRINTBR.fixSp cs (u * t * u⁻¹) := by
      rw [translated_le_fix_iff, hconj]
      exact ht
    have h := HXPRINTBR.mem_fix.mp ((hfix _).mpr htranslate hy)
    have horth : F16.CoxeterMatrix.geometricForm M r x = 0 := by
      apply (F73.RootApi.rootRefl_fix_iff cs wall.1.1 _).mp
      simpa only [x, geometricRepresentation_mul_apply, geometricRepresentation_inv_apply_apply] using
        congrArg (geom u⁻¹) h
    rw [← expansion, map_sum, Finset.sum_eq_single a] at horth
    · rw [map_smul, smul_eq_mul] at horth
      exact (mul_eq_zero.mp horth).resolve_right wall.2.2
    · intro b _ hba
      rw [map_smul, wall.2.1 b.1 b.2 (fun e => hba (Subtype.ext e)), smul_zero]
    · simp
  rw [← expansion]
  apply Submodule.sum_mem
  intro a _
  by_cases ha : a.1 ∈ D
  · exact Submodule.smul_mem X _ (Submodule.subset_span ⟨a.1, ha, rfl⟩)
  · simp [hcoeff a ha]

end Geometry

private theorem match_chains {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}
    [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W) (hir : IsIrreducible M)
    (χ : Bicolouring cs) (k : ℕ) (hm : 0 < k + 1) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (hρ : IsLabOrd cs χ (k + 1) ρ) :
    ∃ σ : (Fin (k + 1) → W) → Finset ((B →₀ ℝ) × ℕ),
      Set.BijOn σ (P1PF.chainsNC cs χ (k + 1)) {C | IsCl χ (k + 1) C} ∧
      ∃ u : (Fin (k + 1) → W) → W, ∀ w, w ∈ P1PF.chainsNC cs χ (k + 1) →
        Submodule.map (CoxeterSystem.geometricRepresentation cs (u w))
          (P1BLC.spanPts (pf χ (Dset χ (k + 1) ρ (σ w)) (1 : W))) =
          PRINTBR.fixSp cs (w ⟨0, hm⟩) := by
  classical
  obtain ⟨φ, hφinj, hφrange, hφact⟩ := P1C58LZ.unitProof_P1C58LZ B W M cs hir χ k ρ hρ
  obtain ⟨_, _, hmeet, hcoset, hact, hleast, _⟩ :=
    P1BLK.unitProof_P1BLK.2.1 B W M cs hir χ (k + 1) hm ρ hρ
  let Chain := P1C58L.MC cs χ k
  let Labels := Finset ((B →₀ ℝ) × ℕ)
  let firstFix (c : Chain) := PRINTBR.fixSp cs (c.1 0).1
  let H (c : Chain) := P1C58L.stabX cs (firstFix c)
  let origin (c : Chain) : Σ c : Chain, W ⧸ H c := ⟨c, QuotientGroup.mk 1⟩
  let D (C : Labels) := Dset χ (k + 1) ρ C
  let block (C : Labels) (u : W) := P1BLK.parkBlock cs χ (D C) C u
  have hrep (c : Chain) : ∃ (C : Labels) (u : W), IsCl χ (k + 1) C ∧
      φ (origin c) = block C u := by
    have h : φ (origin c) ∈ P1BLC.blkF cs χ (k + 1) ρ (fun _ => True) :=
      hφrange ▸ Set.mem_range_self (origin c)
    obtain ⟨C, u, hC, he, _⟩ := h
    exact ⟨C, u, hC, he⟩
  choose cluster sheet hcluster hsheet using hrep
  have hmove (c : Chain) (g : W) :
      φ ⟨c, QuotientGroup.mk g⟩ = block (cluster c) (g * sheet c) := by
    have he := hφact g (origin c)
    change φ ⟨c, QuotientGroup.mk (g * 1)⟩ = _ at he
    rw [mul_one] at he
    refine he.trans ?_
    have hb := hact (cluster c) (sheet c) g (hcluster c)
    change block (cluster c) (g * sheet c) = _ at hb
    rw [hsheet c, hb]
    apply Finset.ext
    intro T
    simp only [Finset.mem_image]
    constructor <;> rintro ⟨S, hS, rfl⟩
    all_goals
      refine ⟨S, hS, Finset.ext fun v => ?_⟩
      simp only [Finset.mem_image]
  have hcluster_inj : Function.Injective cluster := by
    intro a b hab
    let g := sheet b * (sheet a)⁻¹
    have hg : g * sheet a = sheet b := by simp [g]
    have he : φ ⟨a, QuotientGroup.mk g⟩ = φ (origin b) := by
      rw [hmove, hg, hab, hsheet]
    exact congrArg Sigma.fst (hφinj he)
  have hcluster_surj (C : Labels) (hC : IsCl χ (k + 1) C) : ∃ c, cluster c = C := by
    have hb : block C 1 ∈ P1BLC.blkF cs χ (k + 1) ρ (fun _ => True) :=
      ⟨C, 1, hC, rfl, trivial⟩
    rw [← hφrange] at hb
    obtain ⟨⟨c, q⟩, hq⟩ := hb
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have he : block (cluster c) (g * sheet c) = block C 1 := (hmove c g).symm.trans hq
    have hf : pf χ (D C) 1 ∈ block C 1 := (hleast C 1 hC).1
    have hf' : pf χ (D C) 1 ∈ block (cluster c) (g * sheet c) := he.symm ▸ hf
    exact ⟨c, (hmeet _ _ _ _ _ (hcluster c) hC hf' hf).1⟩
  have hstabilizer (c : Chain) (g : W) : g ∈ H c ↔
      (sheet c)⁻¹ * (g * sheet c) ∈ P1C53B.WF cs χ (D (cluster c)) := by
    have hq : QuotientGroup.mk (s := H c) (1 : W) = QuotientGroup.mk g ↔ g ∈ H c := by
      simpa only [inv_one, one_mul] using
        (QuotientGroup.eq (s := H c) (a := (1 : W)) (b := g))
    have he : g ∈ H c ↔ φ (origin c) = φ ⟨c, QuotientGroup.mk g⟩ := by
      constructor
      · intro hg
        exact congrArg (fun q : W ⧸ H c => φ ⟨c, q⟩) (hq.mpr hg)
      · intro hg
        exact hq.mp (eq_of_heq (Sigma.mk.inj_iff.mp (hφinj hg)).2)
    rw [he, hsheet, hmove]
    exact hcoset _ _ _ (hcluster c)
  have hflat_match (c : Chain) :
      (P1BLC.spanPts (pf χ (D (cluster c)) (1 : W))).map
        (CoxeterSystem.geometricRepresentation cs (sheet c)) = firstFix c := by
    let f := D (cluster c)
    have hf : f ⊆ cluster c := P1F3R.Dset_sub' χ (k + 1) ρ (cluster c)
    have hspan : P1BLC.spanPts (pf χ f (1 : W)) =
        Submodule.span ℝ {x : B →₀ ℝ | ∃ a ∈ f, x = lamL χ a} := by
      unfold P1BLC.spanPts pf
      apply congrArg (Submodule.span ℝ)
      ext x
      constructor
      · intro hx
        obtain ⟨v, hv, rfl⟩ := P1FCP.mem_image_any.1 (Finset.mem_coe.1 hx)
        obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.1 hv
        exact ⟨a, ha, F16.Glue.geometricRepresentation_one_apply cs _⟩
      · rintro ⟨a, ha, rfl⟩
        refine Finset.mem_coe.2 (P1FCP.mem_image_any.2
          ⟨_, P1FCP.mem_image_any.2 ⟨a, ha, rfl⟩, ?_⟩)
        exact F16.Glue.geometricRepresentation_one_apply cs _
    change (P1BLC.spanPts (pf χ f (1 : W))).map
      (CoxeterSystem.geometricRepresentation cs (sheet c)) = _
    rw [hspan]
    apply translated_span_eq_fix cs hir χ hm (hcluster c) hf (sheet c) (c.1 0).1
    intro g
    rw [translated_le_fix_iff, label_span_le_fix_iff]
    exact (stabilizer_iff_le_fix cs (firstFix c) g).symm.trans (hstabilizer c g)

  let unpack (c : Chain) : Fin (k + 1) → W := fun i => (c.1 i).1
  have unpack_mem (c : Chain) : unpack c ∈ P1PF.chainsNC cs χ (k + 1) :=
    ⟨fun i => (c.1 i).2, c.2⟩
  let pack (w : Fin (k + 1) → W) (hw : w ∈ P1PF.chainsNC cs χ (k + 1)) : Chain :=
    ⟨fun i => ⟨w i, hw.1 i⟩, hw.2⟩
  have pack_unpack (c : Chain) : pack (unpack c) (unpack_mem c) = c := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    rfl
  let σ (w : Fin (k + 1) → W) : Labels :=
    if hw : w ∈ P1PF.chainsNC cs χ (k + 1) then cluster (pack w hw) else ∅
  let u (w : Fin (k + 1) → W) : W :=
    if hw : w ∈ P1PF.chainsNC cs χ (k + 1) then sheet (pack w hw) else 1
  have hσ (w) (hw : w ∈ P1PF.chainsNC cs χ (k + 1)) : σ w = cluster (pack w hw) :=
    dite_eq_left hw
  have hu (w) (hw : w ∈ P1PF.chainsNC cs χ (k + 1)) : u w = sheet (pack w hw) :=
    dite_eq_left hw
  refine ⟨σ, ⟨?_, ?_, ?_⟩, u, ?_⟩
  · intro w hw
    change IsCl χ (k + 1) (σ w)
    rw [hσ w hw]
    exact hcluster _
  · intro a ha b hb he
    rw [hσ a ha, hσ b hb] at he
    exact congrArg unpack (hcluster_inj he)
  · intro C hC
    obtain ⟨c, hc⟩ := hcluster_surj C hC
    refine ⟨unpack c, unpack_mem c, ?_⟩
    rw [hσ (unpack c) (unpack_mem c), pack_unpack, hc]
  · intro w hw
    rw [hσ w hw, hu w hw]
    have hzero : (0 : Fin (k + 1)) = ⟨0, hm⟩ := by
      apply Fin.ext
      simp
    simpa only [firstFix, pack, hzero] using hflat_match (pack w hw)

end HXP1C74SAux

theorem P1C74S.unitProof_P1C74S : P1C74S.UNIT_P1C74S := by
  intro B W _ _ M _ _ _ cs hir χ m hm ρ hρ
  cases m with
  | zero => exact (Nat.not_lt_zero _ hm).elim
  | succ k => exact HXP1C74SAux.match_chains cs hir χ k hm ρ hρ
