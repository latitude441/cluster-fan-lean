/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1signrs
public import Library.Steps.P1c46l

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1L33K

open F1 F16 FUSS P1OF

open Classical in
/-- **Lemma 3.3 of the earlier paper on shellings**: a free label is not a positive simple root of `K` and not a negative simple root
of `J`. -/
def L33K : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
      ∀ C : Finset ((B →₀ ℝ) × ℕ), IsCl χ m C → ∀ a ∈ C, a ∉ Dset χ m ρ C →
        (¬ ∃ i, χ.colour i = false ∧ a.1 = simpleRoot i) ∧
        (¬ ∃ j, χ.colour j = true ∧ a.1 = -simpleRoot j)

/-- Lemma 3.3 (two extra clauses) of the earlier paper on shellings. -/
def UNIT_P1L33K : Prop := L33K

end P1L33K

namespace P1L33KAux

open F1 F16 FUSS P1OF

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- `2 (r, λ(x)) = Σ_k r_k x_k ε_k`. -/
theorem pairExpand (r x : B →₀ ℝ) :
    2 * F16.CoxeterMatrix.geometricForm M r (TWU.lamV χ x) = ∑ k, r k * (x k * TWU.epsCol χ k) := by
  classical
  conv_lhs => rw [← Finsupp.univ_sum_single r]
  rw [map_sum, LinearMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finsupp.smul_single_one, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have h := LD1Aux.lam_pair cs χ x k
  simp only [F16.simpleRoot] at h
  linear_combination (r k) * h

/-- A free label pairs positively with its wall root, and the wall root of a free label is a positive root. -/
theorem freeFacts [DecidableEq B] (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m) {ρ : (B →₀ ℝ) × ℕ → ℕ}
    (hρ : IsLabOrd cs χ m ρ) {C : Finset ((B →₀ ℝ) × ℕ)} (hC : IsCl χ m C) {a : (B →₀ ℝ) × ℕ} (ha : a ∈ C)
    (haD : a ∉ Dset χ m ρ C) :
    0 < F16.CoxeterMatrix.geometricForm M (wallR cs (lamL χ) C a) (TWU.lamV χ a.1) ∧
      ∀ k, 0 ≤ (wallR cs (lamL χ) C a) k := by
  classical
  have hsign := (P1SIGN.unitProof_P1SIGN B W M cs hir χ m hm ρ hρ).2 C hC a ha haD
  simp only [one_smul] at hsign
  have hwall := (P1MIN6C.cor46_proved B W M cs hir χ m hm ρ hρ C hC).2
  have hmem : wallR cs (lamL χ) C a ∈ PiF cs χ (Dset χ m ρ C) := by
    rw [← hwall]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨ha, haD⟩))
  exact ⟨hsign, hmem.1.1.2⟩

end P1L33KAux

theorem P1L33K.unitProof_P1L33K : P1L33K.UNIT_P1L33K := by
  classical
  intro B W _ _ M _ _ cs hir χ m hm ρ hρ C hC a ha haD
  obtain ⟨hsign, hpos⟩ := P1L33KAux.freeFacts cs χ hir hm hρ hC ha haD
  set g := P1OF.wallR cs (P1OF.lamL χ) C a
  have hsr : ∀ i : B, (F16.simpleRoot i : B →₀ ℝ) = Finsupp.single i 1 := fun _ => rfl
  constructor
  · rintro ⟨i, hi, hr⟩
    have he := P1L33KAux.pairExpand cs χ g a.1
    rw [hr, hsr] at he
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [Finsupp.single_apply, Ne.symm hk]) (by simp)] at he
    simp [TWU.epsCol, hi] at he
    have := hpos i
    rw [hr, hsr] at hsign
    linarith
  · rintro ⟨j, hj, hr⟩
    have he := P1L33KAux.pairExpand cs χ g a.1
    rw [hr, hsr] at he
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [Finsupp.single_apply, Ne.symm hk]) (by simp)] at he
    simp [TWU.epsCol, hj] at he
    have := hpos j
    rw [hr, hsr] at hsign
    linarith
