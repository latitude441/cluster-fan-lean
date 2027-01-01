/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P6c54c
public import Library.Steps.P6ju
public import Library.StepsL3s.Ordf

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P6LF

end P6LF

namespace HXP6LXAux

open F16 P6V

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)
local notation "G" => F16.CoxeterMatrix.geometricForm M

omit [DecidableEq B] in
private theorem mem_gammaC_of_cluster {χ : Bicolouring cs} {C : Finset V}
    (hC : C ∈ clusters χ) : C ∈ gammaC χ := by
  unfold clusters F1.facets at hC
  simp only [Finset.mem_filter] at hC
  exact hC.1

private theorem cluster_support_points (hirr : IsIrreducible M) (χ : Bicolouring cs) :
    ∃ (p : Finset V → V) (support : V → ℝ), ∀ C ∈ clusters χ, ∀ b ∈ aPos cs,
      (b ∈ C → G (p C) (lpt χ b) = support b) ∧
      (b ∉ C → G (p C) (lpt χ b) < support b) := by
  classical
  let Q : F18.CoxFactor :=
    @F18.CoxFactor.mk B inferInstance inferInstance M W inferInstance inferInstance cs χ hirr
  obtain ⟨p, support, hp⟩ := HXORDFAux.support_points Q
  let point (C : Finset V) : V := if h : C ∈ gammaC χ then p ⟨C, h⟩ else 0
  refine ⟨point, support, ?_⟩
  intro C hC b hb
  have hface := mem_gammaC_of_cluster hC
  have hs := hp ⟨C, hface⟩ b hb
  change (b ∈ C → G (p ⟨C, hface⟩) (lpt χ b) = support b) ∧
    (b ∉ C → G (p ⟨C, hface⟩) (lpt χ b) < support b) at hs
  simpa only [point, dite_eq_left hface] using hs

omit [DecidableEq B] in
/-- The support points agree on the ridge. Their difference pairs positively with the
outgoing ray, so it is a positive multiple of the wall root. -/
private theorem flip_support_points_sub (hirr : IsIrreducible M) {χ : Bicolouring cs}
    {p : Finset V → V} {support : V → ℝ}
    (hp : ∀ C ∈ clusters χ, ∀ b ∈ aPos cs,
      (b ∈ C → G (p C) (lpt χ b) = support b) ∧
      (b ∉ C → G (p C) (lpt χ b) < support b))
    {C D : Finset V} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ)
    (hflip : P6LF.flipLT χ C D) :
    ∃ r ∈ positiveRoots cs, ∃ t : ℝ, 0 < t ∧ p C - p D = t • r := by
  classical
  let : DecidableEq B := Classical.typeDecidableEq B
  obtain ⟨r, ⟨_, hcard, hr, hridge⟩, hsign⟩ := hflip
  have hOff : (C \ D).card = 1 := by
    have hparts : (C ∩ D).card + (C \ D).card = C.card :=
      Finset.card_inter_add_card_sdiff C D
    exact Nat.add_left_cancel (hparts.trans hcard.symm)
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hOff
  have hxmem : x ∈ C \ D := by simp [hx]
  have labels : C ⊆ aPos cs :=
    ((F16.CpfApi.mem_gammaC_iff χ C).mp (mem_gammaC_of_cluster hC)).1
  have hxC := (Finset.mem_sdiff.mp hxmem).1
  have hxD := (Finset.mem_sdiff.mp hxmem).2
  have hxA := labels hxC
  have hpos : 0 < G (p C) (lpt χ x) - G (p D) (lpt χ x) := by
    rw [(hp C hC x hxA).1 hxC]
    exact sub_pos.mpr ((hp D hD x hxA).2 hxD)
  have hnormal := hsign x hxmem
  let t : ℝ := (G (p C) (lpt χ x) - G (p D) (lpt χ x)) / G r (lpt χ x)
  refine ⟨r, hr, t, div_pos hpos hnormal, ?_⟩
  apply HXP6JUAux.eq_of_cluster_pairings hirr hC
  intro b hb
  rw [F16.Glue.geometricForm_comm (lpt χ b) (p C - p D),
    F16.Glue.geometricForm_comm (lpt χ b) (t • r)]
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  by_cases hbD : b ∈ D
  · have hbr := hridge b (Finset.mem_inter.mpr ⟨hb, hbD⟩)
    rw [(hp C hC b (labels hb)).1 hb, (hp D hD b (labels hb)).1 hbD,
      F16.Glue.geometricForm_comm r (lpt χ b), hbr, mul_zero, sub_self]
  · have hbx : b = x := by
      have hmem : b ∈ C \ D := Finset.mem_sdiff.mpr ⟨hb, hbD⟩
      simpa only [hx, Finset.mem_singleton] using hmem
    subst b
    exact (div_mul_cancel₀ _ (ne_of_gt hnormal)).symm

/-- A linear order on the elements breaks ties of the potential. The rank counts predecessors. -/
private theorem exists_rank_of_potential {α : Type*} (s : Finset α) (f : α → ℝ) :
    ∃ rk : α → ℕ, (∀ a ∈ s, ∀ b ∈ s, rk a = rk b → a = b) ∧
      (∀ a ∈ s, ∀ b ∈ s, f a < f b → rk a < rk b) := by
  classical
  let : LinearOrder α := IsWellOrder.linearOrder WellOrderingRel
  let key (a : α) : ℝ ×ₗ α := toLex (f a, a)
  let rk (a : α) := (s.filter (fun b => key b < key a)).card
  have hinc {a b : α} (ha : a ∈ s) (hab : key a < key b) : rk a < rk b := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro c hc
      obtain ⟨hcs, hca⟩ := Finset.mem_filter.mp hc
      exact Finset.mem_filter.mpr ⟨hcs, hca.trans hab⟩
    · intro heq
      have hamem : a ∈ s.filter (fun c => key c < key b) := Finset.mem_filter.mpr ⟨ha, hab⟩
      rw [← heq] at hamem
      exact (lt_irrefl (key a)) (Finset.mem_filter.mp hamem).2
  refine ⟨rk, ?_, ?_⟩
  · intro a ha b hb heq
    rcases lt_trichotomy (key a) (key b) with h | h | h
    · exact False.elim (ne_of_lt (hinc ha h) heq)
    · exact congrArg (fun z : ℝ ×ₗ α => (ofLex z).2) h
    · exact False.elim (ne_of_gt (hinc hb h) heq)
  · intro a ha b _ hab
    exact hinc ha (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hab))

omit [DecidableEq B] [Finite W] in
private theorem pairing_pos_of_positive_root {θ r : V}
    (hθ : ∀ i : B, 0 < G θ (Finsupp.single i 1)) (hr : r ∈ positiveRoots cs) :
    0 < G r θ := by
  classical
  have hr0 := F16.Glue.root_ne_zero cs hr.1
  have hn : ∃ i : B, r i ≠ 0 := by
    by_contra! h
    apply hr0
    ext i
    simpa using h i
  obtain ⟨i, hi⟩ := hn
  have decomp : ∑ j : B, r j • (simpleRoot j : V) = r :=
    (Finsupp.basisSingleOne (R := ℝ) (ι := B)).sum_repr r
  change 0 < LinearMap.flip G θ r
  rw [← decomp, map_sum]
  simp only [map_smul, smul_eq_mul]
  have hpair (j : B) : 0 < LinearMap.flip G θ (simpleRoot j) := by
    change 0 < G (simpleRoot j) θ
    rw [F16.Glue.geometricForm_comm]
    exact hθ j
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hr.2 j) (hpair j).le)
    ⟨i, Finset.mem_univ i, mul_pos (lt_of_le_of_ne (hr.2 i) (Ne.symm hi)) (hpair i)⟩

private theorem exists_flip_rank (hirr : IsIrreducible M) (χ : Bicolouring cs)
    {θ : V} (hθ : ∀ i : B, 0 < G θ (Finsupp.single i 1)) :
    ∃ rk : Finset V → ℕ,
      (∀ C ∈ clusters χ, ∀ D ∈ clusters χ, rk C = rk D → C = D) ∧
      (∀ C ∈ clusters χ, ∀ D ∈ clusters χ, P6LF.flipLT χ C D → rk C < rk D) := by
  obtain ⟨p, _, hp⟩ := cluster_support_points hirr χ
  let f (C : Finset V) : ℝ := -G (p C) θ
  obtain ⟨rk, hinj, hinc⟩ := exists_rank_of_potential (clusters χ) f
  refine ⟨rk, hinj, ?_⟩
  intro C hC D hD hflip
  apply hinc C hC D hD
  obtain ⟨r, hr, t, ht, heq⟩ := flip_support_points_sub hirr hp hC hD hflip
  have hpos : 0 < G (p C - p D) θ := by
    rw [heq]
    change 0 < LinearMap.flip G θ (t • r)
    rw [map_smul, smul_eq_mul]
    exact mul_pos ht (pairing_pos_of_positive_root hθ hr)
  change -G (p C) θ < -G (p D) θ
  rw [map_sub, LinearMap.sub_apply] at hpos
  linarith only [hpos]

private theorem exists_unit_simple_pairings (cs : CoxeterSystem M W) :
    ∃ θ : V, ∀ i : B, G θ (Finsupp.single i 1) = 1 := by
  classical
  obtain ⟨ω, hω⟩ := F73.Bridge.exists_fundamentalWeights cs
  refine ⟨∑ j : B, ω j, fun i => ?_⟩
  rw [F16.Glue.geometricForm_comm]
  change G (simpleRoot i) (∑ j : B, ω j) = 1
  rw [map_sum]
  simp [hω]

omit [DecidableEq B] in
/-- Start with nonzero pairings, then translate along a strictly dominant ray. A sufficiently
large translate is dominant and lies beyond every translate with a zero pairing. -/
private theorem exists_dominant_avoiding (cs : CoxeterSystem M W) {ι : Type*} [Finite ι]
    {θ : V} (hθ : ∀ i : B, G θ (Finsupp.single i 1) = 1)
    (d : ι → V) (hd : ∀ i, d i ≠ 0) :
    ∃ η : V, (∀ i : B, 0 < G η (Finsupp.single i 1)) ∧ ∀ i, G (d i) η ≠ 0 := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨u, hu⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun i => G (d i)) (fun i => ⟨d i, ne_of_gt (F16.Glue.geometricForm_pos cs _ (hd i))⟩)
  let A : ℝ := ∑ j : B, |G u (Finsupp.single j 1)|
  let D : ℝ := ∑ i : ι, |G (d i) u / G (d i) θ|
  let t : ℝ := 1 + A + D
  have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hD : 0 ≤ D := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨u + t • θ, ?_, ?_⟩
  · intro j
    have hj : |G u (Finsupp.single j 1)| ≤ A :=
      Finset.single_le_sum (f := fun k : B => |G u (Finsupp.single k 1)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hθ, mul_one]
    dsimp [t]
    linarith only [hj, hD, neg_abs_le (G u (Finsupp.single j 1))]
  · intro i hi
    have hi' : G (d i) u + t * G (d i) θ = 0 := by
      simpa only [map_add, map_smul, smul_eq_mul] using hi
    by_cases hz : G (d i) θ = 0
    · rw [hz, mul_zero, add_zero] at hi'
      exact hu i hi'
    have ht : -(G (d i) u / G (d i) θ) = t := by
      rw [← neg_div, div_eq_iff hz]
      linarith only [hi']
    have hiD : |G (d i) u / G (d i) θ| ≤ D :=
      Finset.single_le_sum (f := fun k : ι => |G (d k) u / G (d k) θ|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have htD : t ≤ D := by
      rw [← ht]
      exact (neg_le_abs _).trans hiD
    dsimp [t] at htD
    linarith only [htD, hA]

omit [DecidableEq B] in
private theorem exists_generic_pair (cs : CoxeterSystem M W) {θ : V}
    (hθ : ∀ i : B, G θ (Finsupp.single i 1) = 1) :
    ∃ η : V, (∀ i : B, 0 < G η (Finsupp.single i 1)) ∧
      Function.Injective (fun z : W => G (CoxeterSystem.geometricRepresentation cs z⁻¹ θ) η) := by
  let ρ := CoxeterSystem.geometricRepresentation cs
  have hdom (i : B) : 0 < G (simpleRoot i) θ := by
    rw [F16.Glue.geometricForm_comm]
    change 0 < G θ (Finsupp.single i 1)
    rw [hθ]
    exact zero_lt_one
  have horbit : Function.Injective (fun z : W => ρ z⁻¹ θ) := by
    intro z w h
    have hfix : ρ (z * w⁻¹) θ = θ := by
      change ρ z⁻¹ θ = ρ w⁻¹ θ at h
      rw [F16.Glue.geometricRepresentation_mul_apply, ← h,
        F16.Glue.geometricRepresentation_apply_inv_apply]
    have hone : z * w⁻¹ = 1 :=
      F73.Bridge.eq_one_of_mem_openChamber cs hdom (fun i => by rw [hfix]; exact hdom i)
    calc
      z = (z * w⁻¹) * w := by simp
      _ = w := by rw [hone, one_mul]
  let d (p : {p : W × W // p.1 ≠ p.2}) : V := ρ p.1.1⁻¹ θ - ρ p.1.2⁻¹ θ
  have hd (p : {p : W × W // p.1 ≠ p.2}) : d p ≠ 0 := by
    intro h
    exact p.property (horbit (sub_eq_zero.mp h))
  obtain ⟨η, hη, havoid⟩ := exists_dominant_avoiding cs hθ d hd
  refine ⟨η, hη, ?_⟩
  intro z w h
  by_contra hne
  apply havoid ⟨(z, w), hne⟩
  change G (ρ z⁻¹ θ - ρ w⁻¹ θ) η = 0
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  exact h

end HXP6LXAux

theorem P6LF.unitProof_P6LX : P6LF.UNIT_P6LX := by
  intro B W _ _ M _ _ cs hirr _ χ
  obtain ⟨θ, hθ⟩ := HXP6LXAux.exists_unit_simple_pairings cs
  have hθpos (i : B) : 0 < F16.CoxeterMatrix.geometricForm M θ (Finsupp.single i 1) := by
    rw [hθ]
    exact zero_lt_one
  obtain ⟨η, hη, hinj⟩ := HXP6LXAux.exists_generic_pair cs hθ
  exact ⟨HXP6LXAux.exists_flip_rank hirr χ hθpos, θ, η, hθpos, hη, hinj⟩
