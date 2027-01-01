/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.E2
public import Library.Steps.E1
public import Library.Steps.Lyr
public import Library.Steps.W4b
public import Library.Steps.W4e
public import Library.Steps.Slu

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace W5

open F26

/--  If `ly(γ) ≤ sl(b)`,
then `(γ, λ_b) ≤ 0`; if `ly(γ) > sl(b)`, then `(γ, λ_b) ≥ 0`. -/
def UNIT_W5 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (e : Bool) (b : B →₀ ℝ),
      (b ∈ positiveRoots cs ∨ ∃ i : B, b = -simpleRoot i) →
      ∀ γ ∈ positiveRoots cs, ∀ s t : ℕ, W4B.InSlice χ e b s → W4B.IsLayer χ e γ t →
        (t ≤ s → E1.formP M γ (E1.lamP (Glue.toF16 χ) e b) ≤ 0) ∧
        (s < t → 0 ≤ E1.formP M γ (E1.lamP (Glue.toF16 χ) e b))

end W5

namespace HXW5Aux

open F26

section Gen

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- `(y, λ_b) = Σ_k ± b_k y_k` (sign `+` on the colour class `e`). -/
theorem pair_lam {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (b y : B →₀ ℝ) :
    E1.formP M y (E1.lamP (Glue.toF16 χ) e b) =
      ∑ k, (if χ.colour k = e then b k * y k else -(b k * y k)) := by
  rw [HXE1Aux.fsymm]
  exact HXE1Aux.lamPair (Glue.toF16 χ) e b y

/-- Lemma 2.5 (signs) for a positive root `b` of layer `u` (slice `h + 1 - u`): -/
theorem sharp_pos {cs : CoxeterSystem M W} (hirr : IsIrreducible M) (χ : Bicolouring cs) (e : Bool)
    {b : B →₀ ℝ} (hpos : b ∈ positiveRoots cs) {u : ℕ} (hu : W4B.IsLayer χ e b u) :
    ∀ δ ∈ positiveRoots cs, ∀ s : ℕ, W4B.IsLayer χ e δ s →
      (s ≤ χ.order + 1 - u → E1.formP M δ (E1.lamP (Glue.toF16 χ) e b) ≤ 0) ∧
      (χ.order + 1 - u < s → 0 ≤ E1.formP M δ (E1.lamP (Glue.toF16 χ) e b)) := by
  obtain ⟨-, -, -, -, hEpos, -, -, -, -, -, hc2, -, -, -⟩ := E1.unitProof_E1 B W M cs (Glue.toF16 χ) e
  have hlyr := (LYR.unitProof_LYR B W M cs hirr χ e).2.2.1
  have hα1 := (W4B.unitProof_W4B B W M cs hirr χ e).2.1
  have hc' := (W4E.unitProof_W4E B W M cs hirr χ e).2.2.2
  have huniq : ∀ y, W4B.IsLayer χ e b y → y = u := fun y hy => (hlyr b hpos).unique hy hu
  have hu1 : 1 ≤ u := hu.1
  have hu2 : u ≤ χ.order := hu.2.1
  intro δ hδ s hs
  have hs1 : 1 ≤ s := hs.1
  have hs2 : s ≤ χ.order := hs.2.1
  by_cases hδ' : ∃ i, χ.colour i = !e ∧ δ = simpleRoot i
  · obtain ⟨i, hi, rfl⟩ := hδ'
    have hs' : s = 1 := (hlyr (simpleRoot i) hδ).unique hs (hα1 i hi)
    subst hs'
    have hne : ¬ χ.colour i = e := by rw [hi]; cases e <;> simp
    have hsum : E1.formP M (simpleRoot i) (E1.lamP (Glue.toF16 χ) e b) = -b i := by
      rw [pair_lam, Finset.sum_eq_single i]
      · simp [simpleRoot, hne]
      · intro j _ hj
        simp [simpleRoot, Finsupp.single_apply, Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    refine ⟨fun _ => ?_, fun h => by omega⟩
    rw [hsum]; linarith [hpos.2 i]
  · push_neg at hδ'
    obtain ⟨hδ'pos, hδ'lay⟩ := hc' δ hδ hδ'
    have hlay := hδ'lay s hs
    have hE : E1.Eform (Glue.toF16 χ) e (CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) δ) b =
        E1.formP M (E1.lamP (Glue.toF16 χ) e b) δ := hc2 b δ
    have hsw : E1.formP M δ (E1.lamP (Glue.toF16 χ) e b) =
        E1.Eform (Glue.toF16 χ) e (CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) δ) b := by
      rw [HXE1Aux.fsymm]; exact hE.symm
    rw [hsw]
    generalize CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) δ = δ' at hδ'pos hlay ⊢
    refine ⟨fun hsm => ?_, fun hms => ?_⟩
    · have hne : b ≠ δ' := by
        intro heq
        have := huniq (χ.order + 2 - s) (by rw [heq]; exact hlay)
        omega
      exact (E2.unitProof_E2 B W M cs hirr χ e b hpos δ' hδ'pos hne u (χ.order + 2 - s) hu hlay (by omega)).2
    · by_cases heq : δ' = b
      · rw [heq]; exact (hEpos b (Glue.root_ne_zero cs hpos.1)).le
      · exact (E2.unitProof_E2 B W M cs hirr χ e δ' hδ'pos b hpos heq (χ.order + 2 - s) u hlay hu
          (by omega)).1

end Gen

end HXW5Aux

theorem W5.unitProof_W5 : W5.UNIT_W5 := by
  intro B W _ M _ _ cs hirr χ e b hb γ hγ s t hs ht
  have hslu := SLU.unitProof_SLU B W M cs hirr χ e
  rcases hb with hpos | ⟨k, rfl⟩
  · obtain ⟨u, hu, huniq⟩ := (LYR.unitProof_LYR B W M cs hirr χ e).2.2.1 b hpos
    have hs12 := (hslu.1 b hpos).2 s hs
    have hbl : W4B.IsLayer χ e b (χ.order + 1 - s) := (W4B.unitProof_W4B B W M cs hirr χ e).1 b hpos s hs
    have hu' : χ.order + 1 - s = u := huniq _ hbl
    have key := HXW5Aux.sharp_pos hirr χ e hpos hu γ hγ t ht
    have hm : χ.order + 1 - u = s := by omega
    rw [hm] at key
    exact key
  · have hlab : (-F26.simpleRoot k : B →₀ ℝ) ∈ F26.positiveRoots cs ∨ ∃ i : B, -F26.simpleRoot k = -F26.simpleRoot i :=
      Or.inr ⟨k, rfl⟩
    have ht2 : t ≤ χ.order := ht.2.1
    have ht1 : 1 ≤ t := ht.1
    by_cases hk : χ.colour k = e
    · have h1 : W4B.InSlice χ e (-F26.simpleRoot k) (χ.order + 1) := Or.inr (Or.inr ⟨rfl, k, hk, rfl⟩)
      have hseq : s = χ.order + 1 := (hslu.2 _ hlab).unique hs h1
      refine ⟨fun _ => ?_, fun hlt => absurd hlt (by omega)⟩
      rw [HXW5Aux.pair_lam, Finset.sum_eq_single k]
      · simp [F26.simpleRoot, hk]
        linarith [hγ.2 k]
      · intro j _ hj
        simp [F26.simpleRoot, Finsupp.single_apply, Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ k) h
    · have hk' : χ.colour k = !e := by cases h : χ.colour k <;> cases e <;> simp_all
      have h0 : W4B.InSlice χ e (-F26.simpleRoot k) 0 := Or.inl ⟨rfl, k, hk', rfl⟩
      have hseq : s = 0 := (hslu.2 _ hlab).unique hs h0
      refine ⟨fun h => absurd h (by omega), fun _ => ?_⟩
      rw [HXW5Aux.pair_lam, Finset.sum_eq_single k]
      · simp [F26.simpleRoot, hk]
        exact hγ.2 k
      · intro j _ hj
        simp [F26.simpleRoot, Finsupp.single_apply, Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ k) h
