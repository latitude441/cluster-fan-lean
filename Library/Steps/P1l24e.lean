/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1l61
public import Library.Steps.Carter
public import Library.Steps.P1t51brs
public import Library.Base048.Ncc
public import Library.Base048.RlApi
public import Library.Base048.RootApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1L24E

open F1 F16 FUSS P1OF

/-- **Lemma 2.4 of the earlier paper on shellings, first sentence**: `Fix(γ u(f)⁻¹) = span {x(a) : a ∈ f}` for every face `f` of the
`m`-cluster complex, every finite irreducible `W`, colouring, `m ≥ 1` and label order `ρ`. -/
def L24E : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
      ∀ f ∈ gammaP χ m,
        PRINTBR.fixSp cs (P1L61.gam χ * (P1L61.uf cs ρ f)⁻¹) =
          Submodule.span ℝ ((fun a => P1L61.xv χ a) '' (↑f : Set ((B →₀ ℝ) × ℕ)))

def UNIT_P1L24E : Prop := L24E

end P1L24E

namespace HXP1L24EAux

open F1 F16 FUSS P1OF

theorem label_root {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    {m : ℕ} {a : (B →₀ ℝ) × ℕ} (ha : a ∈ FUSS.labelsM cs m) : a.1 ∈ roots cs := by
  classical
  have hap := (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).1
  change a.1 ∈ aPos cs at hap
  unfold aPos at hap
  rcases Finset.mem_union.mp hap with hp | hn
  · obtain ⟨⟨g, i⟩, _, he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hp).1
    exact ⟨g, i, he⟩
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hn
    rw [← hi]
    exact (F16.Glue.neg_mem_roots_iff cs _).2 (F16.Glue.simpleRoot_mem_roots cs i)

end HXP1L24EAux

open F1 F16 FUSS P1OF in
theorem P1L24E.unitProof_P1L24E : P1L24E.UNIT_P1L24E := by
  classical
  intro B W _ _ M _ _ cs hir χ m hm ρ ho f hf
  have hp := HXP1L61Aux.face_pairing cs hir χ m hm ρ ho (by convert hf)
  have hfix := (P1L61.unitProof_P1L61 B W M cs hir χ m hm ρ ho f (by convert hf)).1
  have hli := HXP1L61Aux.independent_of_ordered_pairing cs χ m ρ ho f (by convert hf) hp
  have key : ∀ {p : Finset ((B →₀ ℝ) × ℕ) → Prop} {inst : DecidablePred p}
      {s : Finset (Finset ((B →₀ ℝ) × ℕ))} {x : Finset ((B →₀ ℝ) × ℕ)}, x ∈ @Finset.filter _ p inst s → x ∈ s :=
    fun {p} {inst} {s} {x} h => ((@Finset.mem_filter _ p inst s x).mp h).1
  have hfl : f ⊆ FUSS.labelsM cs m := Finset.mem_powerset.mp (key hf)
  let u := P1L61.uf cs ρ f
  let g := P1L61.gam χ * u⁻¹
  have hle : Submodule.span ℝ ((fun a => P1L61.xv χ a) '' (↑f : Set ((B →₀ ℝ) × ℕ))) ≤ PRINTBR.fixSp cs g := by
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    show P1L61.xv χ a ∈ LinearMap.ker (CoxeterSystem.geometricRepresentation cs g - LinearMap.id)
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    exact hfix a ha
  have hspan : Module.finrank ℝ (Submodule.span ℝ ((fun a => P1L61.xv χ a) '' (↑f : Set ((B →₀ ℝ) × ℕ)))) =
      f.card := by
    have he : (fun a => P1L61.xv χ a) '' (↑f : Set ((B →₀ ℝ) × ℕ)) =
        Set.range (fun a : f => P1L61.xv χ a.val) := by
      ext x
      simp
    rw [he, finrank_span_eq_card hli]
    simp
  have hcarter : F48.reflLength cs g + Module.finrank ℝ (PRINTBR.fixSp cs g) = Fintype.card B :=
    F48.RlApi.reflLength_add_finrank_ker cs g
  have hcox : F48.reflLength cs (P1L61.gam χ) = Fintype.card B := by
    have h := F48.Ncc.reflLength_cox cs (P1T51B.swapC χ)
    rw [HXP1T51BAux.Half.swap_prod, HXP1T51BAux.Half.swap_prod] at h
    simpa [P1L61.gam] using h
  have htri : F48.reflLength cs (P1L61.gam χ) ≤ F48.reflLength cs g + F48.reflLength cs u := by
    have h := F48.RlApi.reflLength_mul_le cs g u
    simpa [g] using h
  have hu : F48.reflLength cs u ≤ f.card := by
    let l := f.toList.mergeSort (fun a b => decide (ρ a ≤ ρ b))
    have hts : ∀ t ∈ l.map (fun a => rootRefl cs a.1), cs.IsReflection t := by
      intro t ht
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
      have haf : a ∈ f := Finset.mem_toList.1 ((List.mergeSort_perm _ _).mem_iff.1 ha)
      exact F48.RootApi.isReflection_rootRefl cs (HXP1L24EAux.label_root cs (hfl haf))
    have h := F48.RlApi.reflLength_le_length cs _ hts
    simpa [u, P1L61.uf, l, List.length_mergeSort] using h
  have hdim : Module.finrank ℝ (PRINTBR.fixSp cs g) ≤
      Module.finrank ℝ (Submodule.span ℝ ((fun a => P1L61.xv χ a) '' (↑f : Set ((B →₀ ℝ) × ℕ)))) := by
    rw [hspan]
    omega
  exact (Submodule.eq_of_le_of_finrank_le hle hdim).symm
