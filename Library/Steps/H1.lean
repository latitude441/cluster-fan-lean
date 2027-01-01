/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.G5
public import Library.Steps.W3
public import Library.Steps.F4a
public import Library.Steps.E3a

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace H1

open F26

/-- `χ.colour j = e`; `J'` = the other class.  The label `-α_j` is `-simpleRoot j`;
(a) For `j ∈ J`: `(α_j, y) < 0` iff `-α_j ∈ S(y)`.  In this case `γ_j = 0` for all `γ ∈ Ro(y)`.  If `(α_j, y) = 0`, then
`α_j ∈ Ro(y)` and `S(y) ∪ {-α_j}` is a cluster face.
(b) For `i ∈ J'`: `(α_i, y) > 0` iff `-α_i ∈ S(y)`.  In this case `γ_i = 0` for all `γ ∈ Ro(y)`.  If `(α_i, y) = 0`, then
`α_i ∈ Ro(y)` and `S(y) ∪ {-α_i}` is a cluster face. -/
def UNIT_H1 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (y : B →₀ ℝ) (S : Finset (B →₀ ℝ)), G4.IsCarrier χ e y S →
    -- (a)
    (∀ j : B, χ.colour j = e →
      (E1.formP M (simpleRoot j) y < 0 ↔ -simpleRoot j ∈ S) ∧
      (E1.formP M (simpleRoot j) y < 0 → ∀ γ ∈ G5.Ro χ e y, γ j = 0) ∧
      (E1.formP M (simpleRoot j) y = 0 →
        simpleRoot j ∈ G5.Ro χ e y ∧ insert (-simpleRoot j) S ∈ F16.gammaC (Glue.toF16 χ))) ∧
    -- (b)
    (∀ i : B, χ.colour i = !e →
      (0 < E1.formP M (simpleRoot i) y ↔ -simpleRoot i ∈ S) ∧
      (0 < E1.formP M (simpleRoot i) y → ∀ γ ∈ G5.Ro χ e y, γ i = 0) ∧
      (E1.formP M (simpleRoot i) y = 0 →
        simpleRoot i ∈ G5.Ro χ e y ∧ insert (-simpleRoot i) S ∈ F16.gammaC (Glue.toF16 χ)))

end H1

namespace HXH1Aux

open F26

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem pair_J (χ : F16.Bicolouring cs) (e : Bool) (b : B →₀ ℝ) (j : B) (hj : χ.colour j = e) :
    E1.formP M (simpleRoot j) (E1.lamP χ e b) = b j :=
  (W3.unitProof_W3 B W M cs χ e).2.2.2.2.2.2.2.1 b j hj

theorem pair_K (χ : F16.Bicolouring cs) (e : Bool) (b : B →₀ ℝ) (i : B) (hi : χ.colour i = !e) :
    E1.formP M (simpleRoot i) (E1.lamP χ e b) = -b i :=
  (W3.unitProof_W3 B W M cs χ e).2.2.2.2.2.2.2.2.1 b i hi

/-- `⟨⟨-α_j, γ⟩⟩ = 0` iff `γ_j = 0`. -/
theorem eps_neg (c : B → Bool) (j : B) (γ : B →₀ ℝ) (h : F26.epsForm c (-simpleRoot j) γ = 0) : γ j = 0 := by
  classical
  unfold F26.epsForm at h
  rw [Finset.sum_eq_single j] at h
  · simp [simpleRoot] at h
    split_ifs at h <;> linarith
  · intro k _ hk
    simp [simpleRoot, Ne.symm hk]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- The sign analysis of `y = ∑ t_b λ_b` at a node `j` with `(α_j, λ_b) = ε b_j`, `ε = ±1`. -/
theorem core (χ : Bicolouring cs) (e : Bool) (y : B →₀ ℝ) (S : Finset (B →₀ ℝ))
    (hS : G4.IsCarrier χ e y S) (j : B) (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (hp : ∀ b : B →₀ ℝ, E1.formP M (simpleRoot j) (E1.lamP (Glue.toF16 χ) e b) = ε * b j) :
    (-simpleRoot j ∈ S → ε * E1.formP M (simpleRoot j) y < 0) ∧
    (-simpleRoot j ∉ S → 0 ≤ ε * E1.formP M (simpleRoot j) y) ∧
    (E1.formP M (simpleRoot j) y = 0 → ∀ b ∈ S, b j = 0) := by
  classical
  obtain ⟨hSg, t, ht, hy⟩ := hS
  have hSa : S ⊆ F16.aPos cs := HXG4aAux.gamma_sub (Glue.toF16 χ) hSg
  have hεsq : ε * ε = 1 := by rcases hε with h | h <;> subst h <;> norm_num
  have hF : ε * E1.formP M (simpleRoot j) y = ∑ b ∈ S, t b * b j := by
    rw [hy, HXG4aAux.formP_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hp b]
    have : ε * (t b * (ε * b j)) = t b * b j * (ε * ε) := by ring
    rw [this, hεsq, mul_one]
  have hcoef : ∀ b ∈ S, b ≠ -simpleRoot j → 0 ≤ b j := fun b hb hne =>
    HXE3AAux.coeff_nonneg j (hSa hb) hne
  have hcomp : -simpleRoot j ∈ S → ∀ b ∈ S, b ≠ -simpleRoot j → b j = 0 := by
    intro hm b hb hne
    have hSg' := hSg
    unfold F16.gammaC at hSg'
    have hc : F16.Compat (Glue.toF16 χ) (-simpleRoot j) b :=
      (Finset.mem_filter.1 hSg').2 _ hm b hb (Ne.symm hne)
    exact ((E3A.unitProof_E3A B W M cs (Glue.toF16 χ) e).1.2.2.2 j b (hSa hb) hne).1 hc
  have R1 : -simpleRoot j ∈ S → ε * E1.formP M (simpleRoot j) y < 0 := by
    intro hm
    rw [hF, Finset.sum_eq_single (-simpleRoot j)]
    · have hc : (-simpleRoot j : B →₀ ℝ) j = -1 := by simp [simpleRoot]
      rw [hc]
      have := ht _ hm
      linarith
    · intro b hb hne
      rw [hcomp hm b hb hne, mul_zero]
    · intro hn
      exact absurd hm hn
  have R2 : -simpleRoot j ∉ S → 0 ≤ ε * E1.formP M (simpleRoot j) y := by
    intro hn
    rw [hF]
    refine Finset.sum_nonneg fun b hb => mul_nonneg (ht b hb).le (hcoef b hb ?_)
    rintro rfl
    exact hn hb
  refine ⟨R1, R2, ?_⟩
  intro h0
  have hn : -simpleRoot j ∉ S := fun hm => by
    have := R1 hm
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this
  have hsum : ∑ b ∈ S, t b * b j = 0 := by rw [← hF, h0, mul_zero]
  have hnn : ∀ b ∈ S, 0 ≤ t b * b j := fun b hb =>
    mul_nonneg (ht b hb).le (hcoef b hb (by rintro rfl; exact hn hb))
  intro b hb
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum b hb
  rcases mul_eq_zero.1 h1 with h | h
  · exact absurd h (ht b hb).ne'
  · exact h

/-- The three sentences for one node `j` with `(α_j, λ_b) = ε b_j`. -/
theorem parts (χ : Bicolouring cs) (e : Bool) (y : B →₀ ℝ) (S : Finset (B →₀ ℝ))
    (hS : G4.IsCarrier χ e y S) (j : B) (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (hp : ∀ b : B →₀ ℝ, E1.formP M (simpleRoot j) (E1.lamP (Glue.toF16 χ) e b) = ε * b j) :
    (ε * E1.formP M (simpleRoot j) y < 0 ↔ -simpleRoot j ∈ S) ∧
    (ε * E1.formP M (simpleRoot j) y < 0 → ∀ γ ∈ G5.Ro χ e y, γ j = 0) ∧
    (E1.formP M (simpleRoot j) y = 0 →
      simpleRoot j ∈ G5.Ro χ e y ∧ insert (-simpleRoot j) S ∈ F16.gammaC (Glue.toF16 χ)) := by
  classical
  have hG4 : ∀ γ ∈ positiveRoots cs, (γ ∈ G3.PhiS χ e S ↔ y ∈ G2.Wall χ e γ) := fun γ hγ =>
    (G4.unitProof_G4 B W M cs χ e γ hγ).1 y S hS
  obtain ⟨hR1, hR2, hR3⟩ := core χ e y S hS j ε hε hp
  have hiff : ε * E1.formP M (simpleRoot j) y < 0 ↔ -simpleRoot j ∈ S :=
    ⟨fun h => by_contra fun hn => absurd (hR2 hn) (not_le.2 h), hR1⟩
  refine ⟨hiff, ?_, ?_⟩
  · intro h γ hγ
    have hm := hiff.1 h
    have hγ1 : γ ∈ G3.PhiS χ e S := (hG4 γ hγ.1).2 hγ.2
    have h0 := hγ1.2 (-simpleRoot j) hm
    exact eps_neg χ.colour j γ ((HXF1CAux.pair_iff (Glue.toF16 χ) e (-simpleRoot j) γ).1 h0)
  · intro h0
    have hb := hR3 h0
    have hpb : ∀ b ∈ S, E1.formP M (simpleRoot j) (E1.lamP (Glue.toF16 χ) e b) = 0 := fun b hbS => by
      rw [hp b, hb b hbS, mul_zero]
    have hpos : simpleRoot j ∈ positiveRoots cs := Glue.simpleRoot_mem_positiveRoots cs j
    have hPhi : simpleRoot j ∈ G3.PhiS χ e S := ⟨Glue.simpleRoot_mem_roots cs j, hpb⟩
    refine ⟨⟨hpos, (hG4 _ hpos).1 hPhi⟩, ?_⟩
    exact (F4A.unitProof_F4A B W M cs (Glue.toF16 χ) e S hS.1 j ⟨Glue.simpleRoot_mem_roots cs j, hpb⟩).2

end HXH1Aux

open F26 in
theorem H1.unitProof_H1 : H1.UNIT_H1 := by
  intro B W _ M _ _ cs χ e y S hS
  refine ⟨fun j hj => ?_, fun i hi => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := HXH1Aux.parts χ e y S hS j 1 (Or.inl rfl)
      (fun b => by rw [HXH1Aux.pair_J (Glue.toF16 χ) e b j hj, one_mul])
    refine ⟨by simpa using h1, fun h => h2 (by simpa using h), h3⟩
  · obtain ⟨h1, h2, h3⟩ := HXH1Aux.parts χ e y S hS i (-1) (Or.inr rfl)
      (fun b => by rw [HXH1Aux.pair_K (Glue.toF16 χ) e b i hi, neg_one_mul])
    refine ⟨by simpa using h1, fun h => h2 (by simpa using h), h3⟩
