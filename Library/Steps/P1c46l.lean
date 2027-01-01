/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1fc1p
public import Library.Steps.O3rb
public import Library.Steps.M5b
public import Library.Steps.M6cb

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1C46L

open F1 F16 FUSS P1OF

/-- for `i < N` the `Cs i` run through all `m`-clusters, each once, and an
earlier cluster comes first in LEX. -/
def IsCluList {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (N : ℕ) (Cs : ℕ → Finset ((B →₀ ℝ) × ℕ)) : Prop :=
  (∀ i < N, IsCl χ m (Cs i)) ∧
  (∀ C, IsCl χ m C → ∃ i < N, Cs i = C) ∧
  (∀ i < N, ∀ j < N, Cs i = Cs j → i = j) ∧
  ∀ i j, i < j → j < N → lexLt ρ (Cs i) (Cs j)

/-- **Corollary 4.6 of the earlier paper on shellings, "LEX shells the m-cluster complex with the least new faces D(C)"**. -/
def LEX46 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
      ∀ (N : ℕ) (Cs : ℕ → Finset ((B →₀ ℝ) × ℕ)), IsCluList χ m ρ N Cs →
        (∀ i < N, ∀ S, S ⊆ Cs i → ((∀ j < i, ¬ S ⊆ Cs j) ↔ Dset χ m ρ (Cs i) ⊆ S)) ∧
          ∀ S ∈ gammaP χ m, ∃ i < N, S ⊆ Cs i

/-- Corollary 4.6 of the earlier paper on shellings, the LEX-shelling sentence. -/
def UNIT_P1C46L : Prop := LEX46

end P1C46L

namespace HXP1C46LAux

namespace P1MIN4

open F1 F16 F18 HXRF DIMC FUSS P1OF

/-- every face of the paper's `m`-cluster complex lies in an `m`-cluster; -/
theorem lem43b_proved : P1FCP.LEM43B := by
  intro B W _ _ M _ _ cs hirr χ m hm f hf
  classical
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr
  rw [P1MKB.gammaP_eq_gammaM_swap] at hf
  have hf' : f ∈ gammaM Q.chi m := hf
  obtain ⟨hlab, hface⟩ := (P1MK.mem_gamma Q m hm).1 hf'
  obtain ⟨C', hC', hC'card, hsub⟩ := P1MK.pure Q m hm _ true _ hface rfl
  have hcod : ∀ x ∈ C', P1MK.Cod Q m (P1MK.icode Q m x) x := fun x hx => P1MK.icode_cod Q m (hC'.1 x hx)
  have hci : ∀ x ∈ C', P1MK.code Q m (P1MK.icode Q m x) = x := fun x hx => P1MK.cod_code Q m (hcod x hx)
  have hinj : Set.InjOn (P1MK.icode Q m) ↑C' := by
    intro x hx y hy he
    rw [← hci x hx, ← hci y hy, he]
  have himg : (C'.image (P1MK.icode Q m)).image (P1MK.code Q m) = C' := by
    rw [Finset.image_image]
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      rw [Function.comp_apply, hci y hy]
      exact hy
    · intro hx
      exact Finset.mem_image.2 ⟨x, hx, by rw [Function.comp_apply, hci x hx]⟩
  refine ⟨C'.image (P1MK.icode Q m), ⟨?_, ?_⟩, ?_⟩
  · rw [P1MKB.gammaP_eq_gammaM_swap]
    show C'.image (P1MK.icode Q m) ∈ gammaM Q.chi m
    refine (P1MK.mem_gamma Q m hm).2 ⟨fun a ha => ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      refine (P1MK.mem_labels Q m hm).2 ?_
      rw [hci x hx]
      exact hcod x hx
    · rw [himg]
      exact hC'
  · rw [Finset.card_image_of_injOn hinj]
    exact hC'card
  · intro a ha
    have hca : P1MK.Cod Q m a (P1MK.code Q m a) := (P1MK.mem_labels Q m hm).1 (hlab a ha)
    have hx : P1MK.code Q m a ∈ C' := hsub (Finset.mem_image_of_mem _ ha)
    exact Finset.mem_image.2 ⟨_, hx, P1MK.cod_icode Q m hca⟩

end P1MIN4

end HXP1C46LAux

theorem P1C46L.unitProof_P1C46L : P1C46L.UNIT_P1C46L := by
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ N Cs hlist
  obtain ⟨hcl, hlisted, hunique, hlex⟩ := hlist
  constructor
  · intro i hi S hS
    have hfirst := (P1MIN6C.cor46_proved B W M cs hirr χ m hm ρ hρ (Cs i) (hcl i hi)).1 S hS
    constructor
    · intro hnew
      apply hfirst.mp
      refine ⟨hcl i hi, hS, ?_⟩
      intro C hC hSC hne
      obtain ⟨j, hj, rfl⟩ := hlisted C hC
      rcases lt_trichotomy j i with hji | rfl | hij
      · exact (hnew j hji hSC).elim
      · exact (hne rfl).elim
      · exact hlex i j hij hj
    · intro hD j hji hSj
      have hj := lt_trans hji hi
      have hne : Cs j ≠ Cs i := fun he => (ne_of_lt hji) (hunique j hj i hi he)
      have hij := (hfirst.mpr hD).2.2 (Cs j) (hcl j hj) hSj hne
      exact P1F3R.lex_asymm_nat (hlex j i hji hi) hij
  · intro S hS
    obtain ⟨C, hC, hSC⟩ := HXP1C46LAux.P1MIN4.lem43b_proved B W M cs hirr χ m hm S hS
    obtain ⟨i, hi, rfl⟩ := hlisted C hC
    exact ⟨i, hi, hSC⟩
