/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Carter
public import Library.Base048.Main
public import Library.Base044.OptApi
public import Library.Base044.Vert
public import Library.Base049.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1A

open F1 F16 FUSS PRINTBR

/-- the faces of JV's cluster complex (defined through the absolute order) are the cluster
faces. -/
def FACES : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ χ : Bicolouring cs, F48.gammaJV χ = gammaC χ

/-- for every cluster face `f`, `Fix((∏ f)⁻¹ c) = span{x_b : b ∈ f}`. -/
def FIXSPAN1 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ χ : Bicolouring cs, ∀ f ∈ gammaC χ,
      fixSp cs ((F48.jvProd χ f)⁻¹ * (χ.prod true * χ.prod false)) =
        Submodule.span ℝ (xv χ '' (f : Set (B →₀ ℝ)))

def AT23ONE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs), ∀ f ∈ gammaM χ 1,
      ∃ (l : List ((B →₀ ℝ) × ℕ)) (ts : List W), l.Nodup ∧ l.toFinset = f ∧
        List.Forall₂ (fun a t => IsRootReflection cs a.1 t) l ts ∧
        absOrd cs ts.prod (χ.prod false * χ.prod true) ∧ reflLen cs ts.prod = f.card

def UNIT_P1A : Prop := FACES ∧ FIXSPAN1 ∧ AT23ONE

end P1A

namespace HXP1AAux

open F1 F16 FUSS PRINTBR HXPRINTBR

attribute [local instance high] Finset.decidableDforallFinset

section A

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem mem_gammaM [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (f : Finset ((B →₀ ℝ) × ℕ)) :
    f ∈ gammaM χ m ↔ f ⊆ labelsM cs m ∧ ∀ a ∈ f, ∀ b ∈ f, a ≠ b → CompatM χ m a b := by
  unfold gammaM
  simp only [Finset.mem_filter, Finset.mem_powerset]

theorem rot_one [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (n : ℕ) (a : B →₀ ℝ) : (rotM χ 1)^[n] (a, 1) = ((Rphi χ)^[n] a, 1) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    exact ite_eq_right fun h => lt_irrefl _ h.2

theorem compat_one [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a b : B →₀ ℝ) : CompatM χ 1 (a, 1) (b, 1) ↔ Compat χ a b := by
  unfold CompatM Compat
  simp only [rot_one, Prod.mk.injEq, and_true]

theorem label_one [Fintype B] [Finite W] (cs : CoxeterSystem M W) (a : (B →₀ ℝ) × ℕ) : a ∈ labelsM cs 1 ↔ a.1 ∈ aPos cs ∧ a.2 = 1 := by
  unfold labelsM
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, _⟩
    exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, by omega, by omega⟩, Or.inr h2⟩

open Classical in
theorem gamma_one [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : gammaM χ 1 = (gammaC χ).image (fun f => f.image fun a => (a, 1)) := by
  ext f
  rw [mem_gammaM, Finset.mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' (a) (ha : a ∈ f) : a.1 ∈ aPos cs ∧ a = (a.1, 1) := by
      have := (label_one cs a).1 (h1 ha)
      exact ⟨this.1, Prod.ext rfl this.2⟩
    refine ⟨f.image Prod.fst, (CpfApi.mem_gammaC_iff χ _).2 ⟨fun b hb => ?_, fun b hb b' hb' hne => ?_⟩, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      exact (h1' a ha).1
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hb'
      have := h2 a ha a' ha' (fun h => hne (h ▸ rfl))
      rw [(h1' a ha).2, (h1' a' ha').2, compat_one] at this
      exact this
    · rw [Finset.image_image]
      conv_rhs => rw [← Finset.image_id (s := f)]
      exact Finset.image_congr fun a ha => (h1' a ha).2.symm
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨h1, h2⟩ := (CpfApi.mem_gammaC_iff χ g).1 hg
    refine ⟨fun a ha => ?_, fun a ha b hb hne => ?_⟩
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ha
      exact (label_one cs _).2 ⟨h1 hc, rfl⟩
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hb
      exact (compat_one χ c c').2 (h2 c hc c' hc' fun h => hne (h ▸ rfl))

end A

section B

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem hL [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) :
    F48.LevelsL1 χ :=
  F44.OptApi.levelsL1_at cs hirr χ

theorem hC1 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : F48.CompatC1 χ :=
  F49.compat_c1 cs χ

theorem facesJV [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) :
    F48.gammaJV χ = gammaC χ :=
  F48.gammaJV_eq cs hirr χ (hL cs hirr χ) (hC1 cs χ)

theorem rl (cs : CoxeterSystem M W) (w : W) : F48.reflLength cs w = reflLen cs w := rfl

open Classical in
/-- The labels of `f` read level by level, from level `h + 1` down to level `0`. -/
noncomputable def levList [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (f : Finset (B →₀ ℝ)) :
    List (B →₀ ℝ) :=
  ((List.range (χ.order + 2)).reverse).flatMap (fun i => (f.filter (fun a => a ∈ lev χ i)).toList)

open Classical in
theorem prod_flat [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (f : Finset (B →₀ ℝ)) (R : List ℕ) :
    (R.map (F48.levProd χ f)).prod =
      ((R.flatMap (fun i => (f.filter (fun a => a ∈ lev χ i)).toList)).map (rootRefl cs)).prod := by
  induction R with
  | nil => simp
  | cons i R ih =>
    rw [List.map_cons, List.prod_cons, ih, List.flatMap_cons, List.map_append, List.prod_append]
    congr 1

theorem jv_eq [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (f : Finset (B →₀ ℝ)) :
    F48.jvProd χ f = ((levList χ f).map (rootRefl cs)).prod := by
  unfold F48.jvProd levList
  exact prod_flat cs χ f _

theorem levList_mem [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} (hL : F48.LevelsL1 χ)
    {f : Finset (B →₀ ℝ)} (hf : ∀ a ∈ f, a ∈ aPos cs) (a : B →₀ ℝ) : a ∈ levList χ f ↔ a ∈ f := by
  unfold levList
  simp only [List.mem_flatMap, List.mem_reverse, List.mem_range, Finset.mem_toList, Finset.mem_filter]
  constructor
  · rintro ⟨i, -, ha, -⟩
    exact ha
  · intro ha
    obtain ⟨i, ⟨hi, hai⟩, -⟩ := hL.2.1 a (hf a ha)
    exact ⟨i, by omega, ha, hai⟩

theorem levList_nodup [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} (hL : F48.LevelsL1 χ)
    {f : Finset (B →₀ ℝ)} (hf : ∀ a ∈ f, a ∈ aPos cs) : (levList χ f).Nodup := by
  unfold levList
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => Finset.nodup_toList _, ?_⟩
  have hnd : ((List.range (χ.order + 2)).reverse).Nodup := List.nodup_reverse.2 List.nodup_range
  refine List.Pairwise.imp_of_mem ?_ hnd
  intro i j hi hj hij
  simp only [Function.onFun]
  intro a hai haj
  simp only [Finset.mem_toList, Finset.mem_filter] at hai haj
  simp only [List.mem_reverse, List.mem_range] at hi hj
  obtain ⟨k, -, hk⟩ := hL.2.1 a (hf a hai.1)
  exact hij ((hk i ⟨by omega, hai.2⟩).trans (hk j ⟨by omega, haj.2⟩).symm)

theorem sub_aPos [Fintype B] [DecidableEq B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
    {f : Finset (B →₀ ℝ)} (hf : f ∈ gammaC χ) : ∀ a ∈ f, a ∈ aPos cs :=
  fun a ha => ((CpfApi.mem_gammaC_iff χ f).1 hf).1 ha

theorem forall2 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (L : List (B →₀ ℝ)) (hL : ∀ a ∈ L, a ∈ aPos cs) :
    List.Forall₂ (fun a t => IsRootReflection cs a.1 t) (L.map fun a => (a, (1 : ℕ))) (L.map (rootRefl cs)) := by
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  intro a ha
  exact F48.RootApi.isRootReflection_rootRefl cs (F44.Vert.mem_roots_of_mem_aPos cs (hL a ha))

/-- For a cluster face `f`, JV's product is in `NC` with reflection length `|f|`, read as a product of the list. -/
theorem jv_data [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {f : Finset (B →₀ ℝ)} (hf : f ∈ gammaC χ) :
    reflLen cs (F48.jvProd χ f) + reflLen cs ((F48.jvProd χ f)⁻¹ * (χ.prod true * χ.prod false)) =
        reflLen cs (χ.prod true * χ.prod false) ∧ reflLen cs (F48.jvProd χ f) = f.card := by
  classical
  have hf' : f ∈ F48.gammaJV χ := (facesJV cs hirr χ).symm ▸ hf
  unfold F48.gammaJV at hf'
  exact (Finset.mem_filter.1 hf').2

theorem mem_prodF [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {f : Finset (B →₀ ℝ)} (hf : f ∈ gammaC χ) :
    F48.jvProd χ f ∈ prodF cs χ (f.image fun a => (a, (1 : ℕ))) := by
  have hsub := sub_aPos hf
  have hl := hL cs hirr χ
  have hd := jv_data cs hirr χ hf
  have hinj : Function.Injective (fun a : B →₀ ℝ => (a, (1 : ℕ))) := fun a b h => (Prod.mk.inj h).1
  refine ⟨(levList χ f).map fun a => (a, (1 : ℕ)), (levList χ f).map (rootRefl cs),
    (levList_nodup hl hsub).map hinj, ?_, forall2 cs _ (fun a ha => hsub a ((levList_mem hl hsub a).1 ha)),
    jv_eq cs χ f, hd.1, ?_⟩
  · ext x
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, levList_mem hl hsub]
  · rw [Finset.card_image_of_injective _ hinj]
    exact hd.2

theorem partFACES : P1A.FACES := by
  intro B W _ _ M _ _ cs hirr χ
  exact facesJV cs hirr χ

theorem partFIX : P1A.FIXSPAN1 := by
  intro B W _ _ M _ _ cs hirr χ f hf
  have hk := keyfix CARTER.unitProof_CARTER.1 cs χ (mem_prodF cs hirr χ hf)
  show fixSp cs ((F48.jvProd χ f)⁻¹ * coxC χ) = _
  rw [hk, Finset.coe_image, Set.image_image]

theorem partAT : P1A.AT23ONE := by
  intro B W _ _ M _ _ cs hirr χ f hf
  rw [gamma_one] at hf
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hf
  have hsub := sub_aPos hg
  have hl := hL cs hirr χ
  have hd := jv_data cs hirr χ hg
  have hinj : Function.Injective (fun a : B →₀ ℝ => (a, (1 : ℕ))) := fun a b h => (Prod.mk.inj h).1
  have hfa := forall2 cs (levList χ g) (fun a ha => hsub a ((levList_mem hl hsub a).1 ha))
  have hrev := prod_reverse cs hfa
  set p := F48.jvProd χ g with hp
  have hpe : ((levList χ g).map (rootRefl cs)).prod = p := (jv_eq cs χ g).symm
  refine ⟨((levList χ g).map fun a => (a, (1 : ℕ))).reverse, ((levList χ g).map (rootRefl cs)).reverse,
    List.nodup_reverse.2 ((levList_nodup hl hsub).map hinj), ?_, List.forall₂_reverse_iff.2 hfa, ?_, ?_⟩
  · ext x
    simp only [List.toFinset_reverse, List.mem_toFinset, List.mem_map, Finset.mem_image, levList_mem hl hsub]
  · rw [hrev, hpe]
    unfold absOrd
    have e1 : reflLen cs (χ.prod false * χ.prod true) = reflLen cs (χ.prod true * χ.prod false) := by
      rw [← reflLen_inv, mul_inv_rev, prod_inv_self, prod_inv_self]
    have e2 : reflLen cs (p⁻¹⁻¹ * (χ.prod false * χ.prod true)) =
        reflLen cs (p⁻¹ * (χ.prod true * χ.prod false)) := by
      rw [← reflLen_inv, inv_inv, mul_inv_rev, mul_inv_rev, prod_inv_self, prod_inv_self,
        ← reflLen_conj cs p⁻¹ (χ.prod true * χ.prod false * p⁻¹)]
      congr 1; group
    rw [e1, e2, reflLen_inv]
    exact hd.1
  · rw [hrev, hpe, reflLen_inv, Finset.card_image_of_injective _ hinj]
    exact hd.2

end B

end HXP1AAux

theorem P1A.unitProof_P1A : P1A.UNIT_P1A :=
  ⟨HXP1AAux.partFACES, HXP1AAux.partFIX, HXP1AAux.partAT⟩
