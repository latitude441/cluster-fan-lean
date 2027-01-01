/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1m6
public import Library.Steps.P1shle

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1T51AS

open F1 F16 FUSS P1OF SHL

attribute [local instance] FUSS.FussVtx.linearOrder

/-- **Theorem 5.1 (A) of the earlier paper on shellings as printed**: the listing by length, then LEX, is a shelling of `CPF^(m)(W)` with facets
of `n` vertices. -/
def UNIT_P1T51AS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
      ∀ (N : ℕ) (Cs : ℕ → Finset ((B →₀ ℝ) × ℕ)) (zs : ℕ → W), IsPaperList cs χ m ρ N Cs zs →
        IsShelling (cpfL cs χ m) N (fun i => pf χ (Cs i) (zs i)) ∧
          dim (cpfL cs χ m) + 1 = (Fintype.card B : ℤ)

end P1T51AS

namespace HXP1T51ASAux

open F1 F16 FUSS P1OF SHL

attribute [local instance] FUSS.FussVtx.linearOrder

/-- `CPF^(m)(W)` is a simplicial complex: it holds the empty face, and with a face `[f, z]` every subset, which is
`[f', z]` for a subset `f'` of `f`. -/
theorem cpfL_complex {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ) : IsComplex (cpfL cs χ m) := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  constructor
  · unfold cpfL
    refine Finset.mem_image.mpr ⟨(∅, 1), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
      unfold gammaP
      refine Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, ?_⟩
      intro a ha
      exact absurd ha (Finset.notMem_empty a)
    · simp [pf]
  · intro s hs t ht
    unfold cpfL at hs ⊢
    obtain ⟨⟨f, z⟩, hp, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hf, -⟩ := Finset.mem_product.mp hp
    unfold pf at ht
    obtain ⟨g, hg, rfl⟩ := Finset.subset_image_iff.mp ht
    refine Finset.mem_image.mpr ⟨(g, z), Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
    unfold gammaP at hf ⊢
    obtain ⟨hf1, hf2⟩ := Finset.mem_filter.mp hf
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hg.trans (Finset.mem_powerset.mp hf1)), ?_⟩
    intro a ha b hb hab
    exact hf2 a (hg ha) b (hg hb) hab

end HXP1T51ASAux

section Main

open F1 F16 FUSS P1OF SHL

attribute [local instance] FUSS.FussVtx.linearOrder

theorem P1T51AS.unitProof_P1T51AS : P1T51AS.UNIT_P1T51AS := by
  classical
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ N Cs zs hlist
  obtain ⟨hint, hcov⟩ := P1MIN6.thm51a_proved B W M cs hirr χ m hm ρ hρ N Cs zs hlist
  have hK := HXP1T51ASAux.cpfL_complex cs χ m
  have hmem : ∀ i < N, pf χ (Cs i) (zs i) ∈ cpfL cs χ m := fun i hi =>
    (((hint i hi).2.2 _ Finset.Subset.rfl).2 (hint i hi).2.1).1
  have hd : (Fintype.card B : ℤ) = dim (cpfL cs χ m) + 1 := by
    obtain ⟨a, ha, _⟩ := hcov ∅ hK.1
    have hsup : (cpfL cs χ m).sup Finset.card = Fintype.card B := by
      apply le_antisymm
      · apply Finset.sup_le
        intro s hs
        obtain ⟨i, hi, hf⟩ := hcov s hs
        exact (Finset.card_le_card hf).trans (hint i hi).1.le
      · rw [← (hint a ha).1]
        exact Finset.le_sup (f := Finset.card) (hmem a ha)
    simp [dim, hsup]
  have hnew : ∀ i < N, ∀ S, S ⊆ pf χ (Cs i) (zs i) → (∀ j < i, ¬ S ⊆ pf χ (Cs j) (zs j)) →
      pf χ (Tset cs χ m ρ (Cs i) (zs i)) (zs i) ⊆ S := fun i hi S hS hS' =>
    ((hint i hi).2.2 S hS).1 ⟨hK.2 _ (hmem i hi) S hS, hS'⟩
  have hcover : ∀ S, S ∈ cpfL cs χ m ↔ ∃ i < N, S ⊆ pf χ (Cs i) (zs i) := fun S =>
    ⟨hcov S, fun ⟨i, hi, h⟩ => hK.2 _ (hmem i hi) S h⟩
  have hcard : ∀ i < N, ((pf χ (Cs i) (zs i)).card : ℤ) = dim (cpfL cs χ m) + 1 := fun i hi => by
    rw [(hint i hi).1, ← hd]
  have hdist : ∀ i j, i < j → j < N → pf χ (Cs i) (zs i) ≠ pf χ (Cs j) (zs j) := by
    intro i j hij hj he
    exact (((hint j hj).2.2 _ Finset.Subset.rfl).2 (hint j hj).2.1).2 i hij (he ▸ Finset.Subset.rfl)
  have hleast : ∀ j < N, ∃ τ, τ ⊆ pf χ (Cs j) (zs j) ∧ (∀ i < j, ¬ τ ⊆ pf χ (Cs i) (zs i)) ∧
      ∀ S, S ⊆ pf χ (Cs j) (zs j) → (∀ i < j, ¬ S ⊆ pf χ (Cs i) (zs i)) → τ ⊆ S := fun j hj =>
    ⟨_, (hint j hj).2.1, (((hint j hj).2.2 _ (hint j hj).2.1).2 Finset.Subset.rfl).2, hnew j hj⟩
  exact ⟨(P1SHLE.unitProof_P1SHLE.{0} (FUSS.FussVtx B) (cpfL cs χ m) N (fun i => pf χ (Cs i) (zs i)) hK hcover hcard
    hdist).2 hleast, hd.symm⟩

end Main
