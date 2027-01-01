/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.F1c
public import Library.Base049.C1Api
public import Library.Base016.CpfApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F4B

open F16

/-- `Φ_S = {γ ∈ Φ : (γ, λ_b) = 0 for all b ∈ S}`, for the order `e` of the colour classes. -/
def PhiS {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {γ | γ ∈ roots cs ∧ ∀ b ∈ S, E1.formP M γ (E1.lamP χ e b) = 0}

/-- `Π_S`, the simple roots of the positive system `Φ_S ∩ Φ⁺` of the root system `Φ_S`, written as the
indecomposable elements: `γ ∈ Φ_S ∩ Φ⁺` that is no combination with coefficients `≥ 0` of elements of `Φ_S ∩ Φ⁺` other
than `γ` (in a finite root system the simple roots of a positive system are exactly these). -/
def PiS {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {γ | γ ∈ PhiS χ e S ∧ γ ∈ positiveRoots cs ∧
    ¬ ∃ (T : Finset (B →₀ ℝ)) (c : (B →₀ ℝ) → ℝ),
      (∀ β ∈ T, β ∈ PhiS χ e S ∧ β ∈ positiveRoots cs ∧ β ≠ γ ∧ 0 ≤ c β) ∧ γ = ∑ β ∈ T, c β • β}

/--  Then `α_i ∈ Π_S`, and
`γ_i = 0` for every `γ ∈ Π_S` with `γ ≠ α_i`. -/
def UNIT_F4B : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool), ∀ S ∈ gammaC χ, ∀ i : B,
      simpleRoot i ∈ PhiS χ e S →
        simpleRoot i ∈ PiS χ e S ∧ ∀ γ ∈ PiS χ e S, γ ≠ simpleRoot i → γ i = 0

end F4B

open scoped NNReal

namespace HXF4BAux

section Abs

open Classical

variable {ι : Type} [Fintype ι]

def Nn (x : ι →₀ ℝ) : Prop := ∀ k, 0 ≤ x k

noncomputable def htL : (ι →₀ ℝ) →ₗ[ℝ] ℝ := ∑ k : ι, (Finsupp.lapply k : (ι →₀ ℝ) →ₗ[ℝ] ℝ)

theorem htL_apply (x : ι →₀ ℝ) : htL x = ∑ k, x k := by
  simp [htL, LinearMap.sum_apply]

theorem htL_nn {x : ι →₀ ℝ} (h : Nn x) : 0 ≤ htL x := by
  rw [htL_apply]; exact Finset.sum_nonneg (fun k _ => h k)

theorem zero_of_ht {x : ι →₀ ℝ} (h : Nn x) (h0 : htL x = 0) : x = 0 := by
  rw [htL_apply] at h0
  ext k
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => h k)).1 h0 k (Finset.mem_univ k)
  simpa using this

theorem htL_pos {x : ι →₀ ℝ} (h : Nn x) (hx : x ≠ 0) : 0 < htL x := by
  rcases (htL_nn h).lt_or_eq with h1 | h1
  · exact h1
  · exact absurd (zero_of_ht h h1.symm) hx

theorem nn_add {x y : ι →₀ ℝ} (hx : Nn x) (hy : Nn y) : Nn (x + y) := fun k => by
  simpa using add_nonneg (hx k) (hy k)

theorem nn_smul {c : ℝ} (hc : 0 ≤ c) {x : ι →₀ ℝ} (hx : Nn x) : Nn (c • x) := fun k => by
  simpa using mul_nonneg hc (hx k)

theorem nn_of_mem_span {Q : Set (ι →₀ ℝ)} (hQ : ∀ q ∈ Q, Nn q) {x : ι →₀ ℝ}
    (hx : x ∈ Submodule.span ℝ≥0 Q) : Nn x := by
  induction hx using Submodule.span_induction with
  | mem x h => exact hQ x h
  | zero => intro k; simp
  | add x y _ _ hx hy => exact nn_add hx hy
  | smul a x _ hx =>
    rw [NNReal.smul_def]; exact nn_smul (NNReal.coe_nonneg a) hx

theorem cone_key (R : Set (ι →₀ ℝ)) (hR : ∀ q ∈ R, Nn q) (δ g : ι →₀ ℝ) (hδ : Nn δ) (hδ0 : δ ≠ 0)
    (h1 : g ∈ Submodule.span ℝ≥0 (insert δ R)) (h2 : δ ∈ Submodule.span ℝ≥0 (insert g R)) :
    δ ∈ Submodule.span ℝ≥0 R ∨ ∃ t : ℝ, 0 < t ∧ g = t • δ := by
  obtain ⟨a, r, hr, hgr⟩ := Submodule.mem_span_insert.1 h1
  obtain ⟨b, z, hz, hdz⟩ := Submodule.mem_span_insert.1 h2
  have hrn : Nn r := nn_of_mem_span hR hr
  have hzn : Nn z := nn_of_mem_span hR hz
  obtain ⟨w, hw⟩ : ∃ w : ι →₀ ℝ, w = (b : ℝ) • r + z := ⟨_, rfl⟩
  have hwn : Nn w := by rw [hw]; exact nn_add (nn_smul (NNReal.coe_nonneg b) hrn) hzn
  have hwspan : w ∈ Submodule.span ℝ≥0 R := by
    have : w = b • r + z := by rw [hw, NNReal.smul_def]
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hr) hz
  have e : δ = ((b : ℝ) * (a : ℝ)) • δ + w := by
    have h3 := hdz
    rw [hgr] at h3
    simp only [NNReal.smul_def, smul_add, smul_smul] at h3
    rw [hw]
    rw [← add_assoc]
    exact h3
  have hh : htL δ = ((b : ℝ) * (a : ℝ)) * htL δ + htL w := by
    have := congrArg htL e
    simpa [map_add, map_smul] using this
  have hp := htL_pos hδ hδ0
  have hwn' := htL_nn hwn
  have hc0 : 0 ≤ (b : ℝ) * (a : ℝ) := mul_nonneg (NNReal.coe_nonneg b) (NNReal.coe_nonneg a)
  by_cases hc : (b : ℝ) * (a : ℝ) < 1
  · left
    have hk : 0 ≤ (1 - (b : ℝ) * (a : ℝ))⁻¹ := inv_nonneg.2 (by linarith)
    have h3 : (1 - (b : ℝ) * (a : ℝ)) • δ = w := by
      rw [sub_smul, one_smul]; exact sub_eq_of_eq_add' e
    have h4 : δ = ((1 - (b : ℝ) * (a : ℝ))⁻¹).toNNReal • w := by
      rw [NNReal.smul_def, Real.coe_toNNReal _ hk]
      rw [← h3, smul_smul, inv_mul_cancel₀ (ne_of_gt (sub_pos.2 hc)), one_smul]
    rw [h4]
    exact Submodule.smul_mem _ _ hwspan
  · right
    push_neg at hc
    have hc1 : (b : ℝ) * (a : ℝ) = 1 := by nlinarith
    have hw0 : htL w = 0 := by nlinarith
    have hw00 : w = 0 := zero_of_ht hwn hw0
    have hbne : (b : ℝ) ≠ 0 := by intro h; rw [h] at hc1; simp at hc1
    have hapos : 0 < (a : ℝ) := by
      rcases (NNReal.coe_nonneg a).lt_or_eq with h | h
      · exact h
      · rw [← h] at hc1; simp at hc1
    have hbr : htL ((b : ℝ) • r) = 0 := by
      have hs : htL w = htL ((b : ℝ) • r) + htL z := by rw [hw, map_add]
      have h1' : 0 ≤ htL ((b : ℝ) • r) := htL_nn (nn_smul (NNReal.coe_nonneg b) hrn)
      have h2' : 0 ≤ htL z := htL_nn hzn
      linarith
    have hbr0 : (b : ℝ) • r = 0 := zero_of_ht (nn_smul (NNReal.coe_nonneg b) hrn) hbr
    have hr0 : r = 0 := (smul_eq_zero.1 hbr0).resolve_left hbne
    refine ⟨a, hapos, ?_⟩
    rw [hgr, hr0, add_zero, NNReal.smul_def]

theorem gen (n : ℕ) : ∀ (Q : Finset (ι →₀ ℝ)), Q.card = n → (∀ q ∈ Q, Nn q ∧ q ≠ 0) →
    (∀ β ∈ Q, ∀ γ ∈ Q, ∀ t : ℝ, 0 < t → β = t • γ → β = γ) →
    ∀ γ ∈ Q, γ ∈ Submodule.span ℝ≥0
      ((Q.filter (fun δ => δ ∉ Submodule.span ℝ≥0 ((Q.erase δ : Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ))) :
        Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Q hn hQ hnp γ hγ
  by_cases hall : ∀ δ ∈ Q, δ ∉ Submodule.span ℝ≥0 ((Q.erase δ : Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ))
  · apply Submodule.subset_span
    simp only [Finset.coe_filter, Set.mem_setOf_eq]
    exact ⟨hγ, hall γ hγ⟩
  · push_neg at hall
    obtain ⟨g, hgQ, hg⟩ := hall
    have hcard : (Q.erase g).card < n := by
      rw [← hn]; exact Finset.card_erase_lt_of_mem hgQ
    have ih' := ih (Q.erase g).card hcard (Q.erase g) rfl
      (fun q hq => hQ q (Finset.mem_of_mem_erase hq))
      (fun β hβ γ' hγ' t ht h => hnp β (Finset.mem_of_mem_erase hβ) γ' (Finset.mem_of_mem_erase hγ') t ht h)
    have hsub : ((Q.erase g).filter (fun δ => δ ∉ Submodule.span ℝ≥0
          (((Q.erase g).erase δ : Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ)))) ⊆
        Q.filter (fun δ => δ ∉ Submodule.span ℝ≥0 ((Q.erase δ : Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ))) := by
      intro δ hδ
      rw [Finset.mem_filter] at hδ ⊢
      obtain ⟨hδ1, hδ2⟩ := hδ
      have hδg : δ ≠ g := Finset.ne_of_mem_erase hδ1
      have hδQ : δ ∈ Q := Finset.mem_of_mem_erase hδ1
      refine ⟨hδQ, fun hcon => ?_⟩
      have e1 : ((Q.erase g : Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ)) =
          insert δ (((Q.erase g).erase δ : Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ)) := by
        rw [← Finset.coe_insert, Finset.insert_erase hδ1]
      have e2 : ((Q.erase δ : Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ)) =
          insert g (((Q.erase g).erase δ : Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ)) := by
        rw [← Finset.coe_insert, Finset.erase_right_comm,
          Finset.insert_erase (Finset.mem_erase.2 ⟨hδg.symm, hgQ⟩)]
      rw [e1] at hg
      rw [e2] at hcon
      have hR : ∀ q ∈ (((Q.erase g).erase δ : Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ)), Nn q := by
        intro q hq
        exact (hQ q (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))).1
      rcases cone_key _ hR δ g (hQ δ hδQ).1 (hQ δ hδQ).2 hg hcon with h | ⟨t, ht, hgt⟩
      · exact hδ2 h
      · have := hnp g hgQ δ hδQ t ht hgt
        exact hδg this.symm
    have hmono : Submodule.span ℝ≥0
          ((((Q.erase g).filter (fun δ => δ ∉ Submodule.span ℝ≥0
              (((Q.erase g).erase δ : Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ)))) : Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ)) ≤
        Submodule.span ℝ≥0
          ((Q.filter (fun δ => δ ∉ Submodule.span ℝ≥0 ((Q.erase δ : Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ))) :
            Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ)) :=
      Submodule.span_mono (Finset.coe_subset.2 hsub)
    by_cases hγg : γ = g
    · subst hγg
      have : Submodule.span ℝ≥0 ((Q.erase γ : Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ)) ≤
          Submodule.span ℝ≥0
          ((Q.filter (fun δ => δ ∉ Submodule.span ℝ≥0 ((Q.erase δ : Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ))) :
            Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ)) := by
        rw [Submodule.span_le]
        intro q hq
        exact hmono (ih' q hq)
      exact this hg
    · exact hmono (ih' γ (Finset.mem_erase.2 ⟨hγg, hγ⟩))

/-- indecomposable element of `P`. -/
def IndP (P : Finset (ι →₀ ℝ)) (γ : ι →₀ ℝ) : Prop :=
  γ ∈ P ∧ γ ∉ Submodule.span ℝ≥0 ((P.erase γ : Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ))

theorem neg_pair (G : LinearMap.BilinForm ℝ (ι →₀ ℝ)) (hsym : ∀ x y, G x y = G y x)
    (P : Finset (ι →₀ ℝ)) (hP : ∀ q ∈ P, Nn q ∧ q ≠ 0)
    (hnp : ∀ β ∈ P, ∀ γ ∈ P, ∀ t : ℝ, 0 < t → β = t • γ → β = γ)
    (hrefl : ∀ p ∈ P, ∀ q ∈ P, q - G q p • p ∈ P ∨ -(q - G q p • p) ∈ P)
    {p q : ι →₀ ℝ} (hp : IndP P p) (hq : IndP P q) (hpq : p ≠ q) : G p q ≤ 0 := by
  by_contra hcon
  push_neg at hcon
  have hc : 0 < G q p := by rw [hsym]; exact hcon
  have hpP := hp.1
  have hqP := hq.1
  have h := hrefl p hpP q hqP
  generalize G q p = c at hc h
  rcases h with h | h
  · apply hq.2
    have hr : q - c • p ∈ P.erase q := by
      refine Finset.mem_erase.2 ⟨?_, h⟩
      intro h0
      have h1 : c • p = 0 := by
        have h2 : q - c • p = q := h0
        exact sub_eq_self.1 h2
      exact (hP p hpP).2 ((smul_eq_zero.1 h1).resolve_left hc.ne')
    have hp' : p ∈ P.erase q := Finset.mem_erase.2 ⟨hpq, hpP⟩
    have h5 : q = (1 : ℝ≥0) • (q - c • p) + c.toNNReal • p := by
      rw [NNReal.smul_def, NNReal.smul_def, Real.coe_toNNReal _ hc.le]
      simp
    have h6 : (1 : ℝ≥0) • (q - c • p) + c.toNNReal • p ∈
        Submodule.span ℝ≥0 ((P.erase q : Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ)) :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span hr))
        (Submodule.smul_mem _ _ (Submodule.subset_span hp'))
    rwa [← h5] at h6
  · apply hp.2
    have hr : -(q - c • p) ∈ P.erase p := by
      refine Finset.mem_erase.2 ⟨?_, h⟩
      intro h0
      rw [neg_sub] at h0
      have hq' : q = (c - 1) • p := by
        rw [sub_smul, one_smul]
        exact (sub_eq_of_eq_add' (sub_eq_iff_eq_add.1 h0)).symm
      by_cases hc1 : 0 < c - 1
      · exact hpq (hnp q hqP p hpP (c - 1) hc1 hq').symm
      · push_neg at hc1
        apply (hP q hqP).2
        ext k
        have h6 : q k = (c - 1) * p k := by rw [hq']; simp
        have h7 := (hP p hpP).1 k
        have h8 := (hP q hqP).1 k
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        nlinarith
    have hq'' : q ∈ P.erase p := Finset.mem_erase.2 ⟨hpq.symm, hqP⟩
    have hk : 0 ≤ c⁻¹ := inv_nonneg.2 hc.le
    have h1 : c⁻¹ • (-(q - c • p)) = p - c⁻¹ • q := by
      rw [smul_neg, smul_sub, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      abel
    have h5 : p = c⁻¹.toNNReal • q + c⁻¹.toNNReal • (-(q - c • p)) := by
      rw [NNReal.smul_def, NNReal.smul_def, Real.coe_toNNReal _ hk, h1]
      abel
    have h6 : c⁻¹.toNNReal • q + c⁻¹.toNNReal • (-(q - c • p)) ∈
        Submodule.span ℝ≥0 ((P.erase p : Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ)) :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span hq''))
        (Submodule.smul_mem _ _ (Submodule.subset_span hr))
    rwa [← h5] at h6

theorem indep_core (G : LinearMap.BilinForm ℝ (ι →₀ ℝ))
    (hpos : ∀ x : ι →₀ ℝ, x ≠ 0 → 0 < G x x) (D : Finset (ι →₀ ℝ))
    (hD : ∀ p ∈ D, Nn p ∧ p ≠ 0) (hneg : ∀ p ∈ D, ∀ q ∈ D, p ≠ q → G p q ≤ 0) :
    LinearIndepOn ℝ id (D : Set (ι →₀ ℝ)) := by
  rw [linearIndepOn_finset_iff]
  intro f hf i hi
  have hf' : ∑ j ∈ D, f j • j = 0 := by simpa using hf
  have hsplit : ∀ j, f j = max (f j) 0 - max (-f j) 0 := by
    intro j
    rcases le_total 0 (f j) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hxy : ∑ j ∈ D, max (f j) 0 • j = ∑ j ∈ D, max (-f j) 0 • j := by
    have h1 : ∑ j ∈ D, (max (f j) 0 • j - max (-f j) 0 • j) = 0 := by
      rw [← hf']
      apply Finset.sum_congr rfl
      intro j _
      rw [← sub_smul, ← hsplit j]
    rw [Finset.sum_sub_distrib] at h1
    exact sub_eq_zero.1 h1
  obtain ⟨x, hx⟩ : ∃ x : ι →₀ ℝ, x = ∑ j ∈ D, max (f j) 0 • j := ⟨_, rfl⟩
  have hx2 : x = ∑ j ∈ D, max (-f j) 0 • j := by rw [hx]; exact hxy
  have hGxx : G x x = ∑ j ∈ D, max (f j) 0 * ∑ k ∈ D, max (-f k) 0 * G j k := by
    have h1 : G x x = G x (∑ k ∈ D, max (-f k) 0 • k) := by
      rw [← hx2]
    rw [h1, hx]
    rw [map_sum G (fun j => max (f j) 0 • j) D, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, LinearMap.smul_apply, map_sum, smul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul, smul_eq_mul]
  have hle : G x x ≤ 0 := by
    rw [hGxx]
    apply Finset.sum_nonpos
    intro j hj
    by_cases hj0 : max (f j) 0 = 0
    · rw [hj0, zero_mul]
    · have hfj : 0 < f j := by
        by_contra hh
        push_neg at hh
        exact hj0 (max_eq_right hh)
      have hinner : ∑ k ∈ D, max (-f k) 0 * G j k ≤ 0 := by
        apply Finset.sum_nonpos
        intro k hk
        by_cases hk0 : max (-f k) 0 = 0
        · rw [hk0, zero_mul]
        · have hfk : f k < 0 := by
            by_contra hh
            push_neg at hh
            exact hk0 (max_eq_right (by linarith))
          have hjk : j ≠ k := by
            intro h; rw [h] at hfj; linarith
          have h1 := hneg j hj k hk hjk
          have h2 : 0 ≤ max (-f k) 0 := le_max_right _ _
          nlinarith
      have h2 : 0 ≤ max (f j) 0 := le_max_right _ _
      nlinarith
  have hx0 : x = 0 := by
    by_contra hne
    have := hpos x hne
    linarith
  have hsa : ∑ j ∈ D, max (f j) 0 * htL j = 0 := by
    have : htL x = 0 := by rw [hx0]; simp
    rw [hx] at this
    simpa [map_sum, map_smul] using this
  have hsb : ∑ j ∈ D, max (-f j) 0 * htL j = 0 := by
    have : htL x = 0 := by rw [hx0]; simp
    rw [hx2] at this
    simpa [map_sum, map_smul] using this
  have hpi : 0 < htL i := htL_pos (hD i hi).1 (hD i hi).2
  have ha := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j hj => mul_nonneg (le_max_right _ _) (htL_nn (hD j hj).1))).1 hsa i hi
  have hb := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j hj => mul_nonneg (le_max_right _ _) (htL_nn (hD j hj).1))).1 hsb i hi
  have ha' : max (f i) 0 = 0 := (mul_eq_zero.1 ha).resolve_right hpi.ne'
  have hb' : max (-f i) 0 = 0 := (mul_eq_zero.1 hb).resolve_right hpi.ne'
  have := hsplit i
  rw [ha', hb'] at this
  linarith

theorem restrict_span (D : Finset (ι →₀ ℝ)) (hD : ∀ p ∈ D, Nn p) (i : ι) {x : ι →₀ ℝ}
    (hx : x ∈ Submodule.span ℝ≥0 (D : Set (ι →₀ ℝ))) (hxi : x i = 0) :
    x ∈ Submodule.span ℝ≥0 ((D.filter (fun δ => δ i = 0) : Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ)) := by
  obtain ⟨f, hsupp, hfx⟩ := Submodule.mem_span_finset.1 hx
  have hzero : ∀ δ ∈ D, δ i ≠ 0 → f δ = 0 := by
    intro δ hδ hne
    have h1 : ∑ δ' ∈ D, ((f δ' : ℝ) * δ' i) = 0 := by
      have := congrArg (fun y : ι →₀ ℝ => y i) hfx
      simpa [Finsupp.finsetSum_apply, NNReal.smul_def, hxi] using this
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun δ' hδ' => mul_nonneg (NNReal.coe_nonneg (f δ')) (hD δ' hδ' i))).1 h1 δ hδ
    have h3 : (f δ : ℝ) = 0 := (mul_eq_zero.1 h2).resolve_right hne
    exact_mod_cast h3
  rw [Submodule.mem_span_finset]
  refine ⟨f, ?_, ?_⟩
  · intro δ hδ
    have hfδ : f δ ≠ 0 := hδ
    have hδD : δ ∈ D := hsupp hδ
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨hδD, ?_⟩
    by_contra hne
    exact hfδ (hzero δ hδD hne)
  · rw [Finset.sum_filter_of_ne, hfx]
    intro δ hδ hne
    by_contra hh
    apply hne
    rw [hzero δ hδ hh, zero_smul]

theorem ai_ind (P : Finset (ι →₀ ℝ)) (hP : ∀ q ∈ P, Nn q ∧ q ≠ 0)
    (hnp : ∀ β ∈ P, ∀ γ ∈ P, ∀ t : ℝ, 0 < t → β = t • γ → β = γ) (i : ι)
    (hai : Finsupp.single i (1 : ℝ) ∈ P) : IndP P (Finsupp.single i 1) := by
  refine ⟨hai, fun hmem => ?_⟩
  obtain ⟨f, hsupp, hsum⟩ := Submodule.mem_span_finset.1 hmem
  have hcoord : ∀ j, ∑ β ∈ P.erase (Finsupp.single i 1), (f β : ℝ) * β j =
      (Finsupp.single i (1 : ℝ)) j := by
    intro j
    have := congrArg (fun y : ι →₀ ℝ => y j) hsum
    simpa [Finsupp.finsetSum_apply, NNReal.smul_def] using this
  have hnn : ∀ j, ∀ β ∈ P.erase (Finsupp.single i 1), 0 ≤ (f β : ℝ) * β j := fun j β hβ =>
    mul_nonneg (NNReal.coe_nonneg _) ((hP β (Finset.mem_of_mem_erase hβ)).1 j)
  have hex : ∃ β ∈ P.erase (Finsupp.single i 1), (f β : ℝ) * β i ≠ 0 := by
    by_contra hh
    push_neg at hh
    have h0 := hcoord i
    rw [Finset.sum_eq_zero hh] at h0
    simp at h0
  obtain ⟨β, hβ, hne⟩ := hex
  have hfβ : (f β : ℝ) ≠ 0 := left_ne_zero_of_mul hne
  have hβi : β i ≠ 0 := right_ne_zero_of_mul hne
  have hβj : ∀ j, j ≠ i → β j = 0 := by
    intro j hj
    have h0 := hcoord j
    have hs : (Finsupp.single i (1 : ℝ)) j = 0 := by simp [Finsupp.single_apply, Ne.symm hj]
    rw [hs] at h0
    have := (Finset.sum_eq_zero_iff_of_nonneg (hnn j)).1 h0 β hβ
    exact (mul_eq_zero.1 this).resolve_left hfβ
  have hβP : β ∈ P := Finset.mem_of_mem_erase hβ
  have hpos : 0 < β i := lt_of_le_of_ne ((hP β hβP).1 i) (Ne.symm hβi)
  have hβeq : β = (β i) • Finsupp.single i (1 : ℝ) := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · rw [hβj j hj]; simp [Finsupp.single_apply, Ne.symm hj]
  have := hnp β hβP _ hai (β i) hpos hβeq
  exact (Finset.mem_erase.1 hβ).1 this

theorem final_abs (G : LinearMap.BilinForm ℝ (ι →₀ ℝ)) (hsym : ∀ x y, G x y = G y x)
    (hpos : ∀ x : ι →₀ ℝ, x ≠ 0 → 0 < G x x) (P : Finset (ι →₀ ℝ))
    (hP : ∀ q ∈ P, Nn q ∧ q ≠ 0) (hnorm : ∀ p ∈ P, G p p = 2)
    (hrefl : ∀ p ∈ P, ∀ q ∈ P, q - G q p • p ∈ P ∨ -(q - G q p • p) ∈ P) (i : ι)
    (hai : Finsupp.single i (1 : ℝ) ∈ P) (d : ℕ)
    (hd : Module.finrank ℝ (Submodule.span ℝ (P : Set (ι →₀ ℝ))) = d)
    (hd' : Module.finrank ℝ (Submodule.span ℝ
      ((P.filter (fun γ => γ i = 0) : Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ))) + 1 = d)
    {γ : ι →₀ ℝ} (hγ : IndP P γ) (hne : γ ≠ Finsupp.single i 1) : γ i = 0 := by
  have hnp : ∀ β ∈ P, ∀ γ ∈ P, ∀ t : ℝ, 0 < t → β = t • γ → β = γ := by
    intro β hβ γ' hγ' t ht h
    have h1 := hnorm β hβ
    have h2 := hnorm γ' hγ'
    rw [h] at h1
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
    rw [h2] at h1
    have ht1 : t = 1 := by nlinarith
    rw [h, ht1, one_smul]
  have haiInd := ai_ind P hP hnp i hai
  obtain ⟨D, hD⟩ : ∃ D : Finset (ι →₀ ℝ), D = P.filter (fun δ => δ ∉ Submodule.span ℝ≥0
      ((P.erase δ : Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ))) := ⟨_, rfl⟩
  have hmemD : ∀ δ, δ ∈ D ↔ IndP P δ := fun δ => by rw [hD, Finset.mem_filter]; rfl
  have hDnn : ∀ p ∈ D, Nn p ∧ p ≠ 0 := fun p hp => hP p ((hmemD p).1 hp).1
  have hneg : ∀ p ∈ D, ∀ q ∈ D, p ≠ q → G p q ≤ 0 := fun p hp q hq hpq =>
    neg_pair G hsym P hP hnp hrefl ((hmemD p).1 hp) ((hmemD q).1 hq) hpq
  have hli := indep_core G hpos D hDnn hneg
  have hDP : D ⊆ P := fun x hx => ((hmemD x).1 hx).1
  have hcardD : D.card ≤ d := by
    have h1 := finrank_span_finset_eq_card hli
    calc D.card = Module.finrank ℝ (Submodule.span ℝ (D : Set (ι →₀ ℝ))) := h1.symm
      _ ≤ Module.finrank ℝ (Submodule.span ℝ (P : Set (ι →₀ ℝ))) :=
        Submodule.finrank_mono (Submodule.span_mono (Finset.coe_subset.2 hDP))
      _ = d := hd
  obtain ⟨D0, hD0⟩ : ∃ D0 : Finset (ι →₀ ℝ), D0 = D.filter (fun δ => δ i = 0) := ⟨_, rfl⟩
  have hP'D0 : ∀ p ∈ P.filter (fun γ => γ i = 0), p ∈ Submodule.span ℝ≥0 (D0 : Set (ι →₀ ℝ)) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have h1 := gen P.card P rfl hP hnp p hp.1
    rw [← hD] at h1
    rw [hD0]
    exact restrict_span D (fun q hq => (hDnn q hq).1) i h1 hp.2
  have hle : Module.finrank ℝ (Submodule.span ℝ
      ((P.filter (fun γ => γ i = 0) : Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ))) ≤ D0.card := by
    calc _ ≤ Module.finrank ℝ (Submodule.span ℝ (D0 : Set (ι →₀ ℝ))) :=
          Submodule.finrank_mono (Submodule.span_le.2 (fun p hp =>
            Submodule.span_subset_span ℝ≥0 ℝ _ (hP'D0 p (Finset.mem_coe.1 hp))))
      _ ≤ D0.card := finrank_span_finset_le_card D0
  by_contra hγi
  have hγD : γ ∈ D := (hmemD γ).2 hγ
  have haiD : Finsupp.single i (1 : ℝ) ∈ D := (hmemD _).2 haiInd
  have hsub : insert γ (insert (Finsupp.single i (1 : ℝ)) D0) ⊆ D := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hγD
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact haiD
      · rw [hD0] at hx
        exact (Finset.mem_filter.1 hx).1
  have hai0 : Finsupp.single i (1 : ℝ) ∉ D0 := by
    intro h
    rw [hD0] at h
    have := (Finset.mem_filter.1 h).2
    simp at this
  have hγ0 : γ ∉ insert (Finsupp.single i (1 : ℝ)) D0 := by
    intro h
    rcases Finset.mem_insert.1 h with h | h
    · exact hne h
    · rw [hD0] at h
      exact hγi (Finset.mem_filter.1 h).2
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hγ0, Finset.card_insert_of_notMem hai0] at hc
  omega

end Abs

section Conc

open F16
open Classical

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- twice the geometric form as a bilinear form: -/
noncomputable def Gf (M : CoxeterMatrix B) : LinearMap.BilinForm ℝ (B →₀ ℝ) :=
  (2 : ℝ) • F16.CoxeterMatrix.geometricForm M

theorem Gf_apply (M : CoxeterMatrix B) (x y : B →₀ ℝ) : Gf M x y = E1.formP M x y := by
  simp [Gf, E1.formP]

theorem Gf_symm (M : CoxeterMatrix B) (x y : B →₀ ℝ) : Gf M x y = Gf M y x := by
  rw [Gf_apply, Gf_apply]; exact HXE1Aux.fsymm x y

theorem Gf_pos (cs : CoxeterSystem M W) (x : B →₀ ℝ) (hx : x ≠ 0) : 0 < Gf M x x := by
  rw [Gf_apply]
  unfold E1.formP
  have := F16.Glue.geometricForm_pos cs x hx
  linarith

theorem roots_finite (cs : CoxeterSystem M W) : (roots cs).Finite := by
  have h : Set.Finite (Set.range (fun p : W × B =>
      F16.CoxeterSystem.geometricRepresentation cs p.1 (simpleRoot p.2))) := Set.finite_range _
  refine h.subset ?_
  rintro β ⟨w, j, h⟩
  exact ⟨(w, j), h⟩

theorem root_norm (cs : CoxeterSystem M W) {p : B →₀ ℝ} (hp : p ∈ roots cs) : Gf M p p = 2 := by
  obtain ⟨w, j, rfl⟩ := hp
  rw [Gf_apply]
  unfold E1.formP
  rw [F16.Glue.geometricForm_root_self cs w j]
  norm_num

theorem PhiS_neg (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) {γ : B →₀ ℝ}
    (h : γ ∈ F4B.PhiS χ e S) : -γ ∈ F4B.PhiS χ e S := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨(F16.Glue.neg_mem_roots_iff cs γ).2 h1, fun b hb => ?_⟩
  have := h2 b hb
  rw [HXE1Aux.formP_neg, this, neg_zero]

theorem pos_finite (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) :
    {γ | γ ∈ F4B.PhiS χ e S ∧ γ ∈ positiveRoots cs}.Finite :=
  (roots_finite cs).subset (fun γ h => h.1.1)

noncomputable def PosF (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) : Finset (B →₀ ℝ) :=
  (pos_finite χ e S).toFinset

theorem mem_PosF (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) {γ : B →₀ ℝ} :
    γ ∈ PosF χ e S ↔ γ ∈ F4B.PhiS χ e S ∧ γ ∈ positiveRoots cs :=
  Set.Finite.mem_toFinset _

theorem formP_sub_smul (M : CoxeterMatrix B) (x y z : B →₀ ℝ) (c : ℝ) :
    E1.formP M (x - c • y) z = E1.formP M x z - c * E1.formP M y z := by
  simp only [← Gf_apply M]
  simp

theorem refl_PF (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) {p q : B →₀ ℝ}
    (hp : p ∈ PosF χ e S) (hq : q ∈ PosF χ e S) :
    q - Gf M q p • p ∈ PosF χ e S ∨ -(q - Gf M q p • p) ∈ PosF χ e S := by
  rw [mem_PosF] at hp hq
  rw [mem_PosF, mem_PosF]
  obtain ⟨w, j, hpw⟩ := hp.1.1
  have hc := F16.Glue.geometricRepresentation_conj_apply cs w j q
  rw [hpw] at hc
  have e1 : Gf M q p = 2 * F16.CoxeterMatrix.geometricForm M p q := by
    rw [Gf_apply]
    unfold E1.formP
    rw [F16.Glue.geometricForm_comm]
  have hr : q - Gf M q p • p ∈ roots cs := by
    rw [e1, ← hc]
    exact F16.Glue.geometricRepresentation_mem_roots cs _ hq.1.1
  have hr2 : ∀ b ∈ S, E1.formP M (q - Gf M q p • p) (E1.lamP χ e b) = 0 := by
    intro b hb
    rw [formP_sub_smul, hp.1.2 b hb, hq.1.2 b hb]
    ring
  rcases (F9.Glue.root_nonneg_or_nonpos cs _ hr).1 with h | h
  · exact Or.inl ⟨⟨hr, hr2⟩, hr, h⟩
  · right
    refine ⟨PhiS_neg χ e S ⟨hr, hr2⟩, (F16.Glue.neg_mem_roots_iff cs _).2 hr, fun k => ?_⟩
    rw [Finsupp.neg_apply]
    linarith [h k]

theorem simple_pos (i : B) : simpleRoot i ∈ positiveRoots cs := by
  refine ⟨F16.Glue.simpleRoot_mem_roots cs i, fun k => ?_⟩
  unfold simpleRoot
  rw [Finsupp.single_apply]
  split_ifs <;> norm_num

theorem span_pos (cs : CoxeterSystem M W) (Φ : Set (B →₀ ℝ)) (hΦ : ∀ γ ∈ Φ, γ ∈ roots cs)
    (hneg : ∀ γ ∈ Φ, -γ ∈ Φ) :
    Submodule.span ℝ Φ = Submodule.span ℝ {γ | γ ∈ Φ ∧ γ ∈ positiveRoots cs} := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro γ hγ
    rcases (F9.Glue.root_nonneg_or_nonpos cs γ (hΦ γ hγ)).1 with h | h
    · exact Submodule.subset_span ⟨hγ, hΦ γ hγ, h⟩
    · have hn : -γ ∈ {γ | γ ∈ Φ ∧ γ ∈ positiveRoots cs} :=
        ⟨hneg γ hγ, (F16.Glue.neg_mem_roots_iff cs γ).2 (hΦ γ hγ), fun k => by
          rw [Finsupp.neg_apply]; linarith [h k]⟩
      have h3 := neg_mem (Submodule.subset_span (R := ℝ) hn)
      simpa using h3
  · exact Submodule.span_mono (fun γ h => h.1)

theorem eps_simple (c : B → Bool) (b : B →₀ ℝ) (i : B) :
    F26.epsForm c b (simpleRoot i) = (if c i then (1 : ℝ) else -1) * b i := by
  classical
  unfold F26.epsForm simpleRoot
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    rw [Finsupp.single_apply, if_neg (Ne.symm hk)]
    ring
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem coord_zero (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) (i : B)
    (h : ∀ b ∈ S, E1.formP M (simpleRoot i) (E1.lamP χ e b) = 0) : ∀ b ∈ S, b i = 0 := by
  intro b hb
  have h1 := (HXF1CAux.pair_iff χ e b (simpleRoot i)).1 (h b hb)
  rw [eps_simple] at h1
  split_ifs at h1 <;> linarith

theorem neg_simple_coord (i : B) : (-simpleRoot i : B →₀ ℝ) i = -1 := by
  simp [simpleRoot]

theorem face_insert (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) (hS : S ∈ gammaC χ) (i : B)
    (h : ∀ b ∈ S, E1.formP M (simpleRoot i) (E1.lamP χ e b) = 0) :
    -simpleRoot i ∉ S ∧ insert (-simpleRoot i) S ∈ gammaC χ := by
  have hz := coord_zero χ e S i h
  rw [F16.CpfApi.mem_gammaC_iff] at hS
  have hS' := hS
  have hsub : S ⊆ F16.aPos cs := hS'.1
  have hneg : -F16.simpleRoot i ∈ F16.aPos cs := (F16.mem_aPos cs _).2 (Or.inr ⟨i, rfl⟩)
  have hnot : -F16.simpleRoot i ∉ S := by
    intro hm
    have h1 := hz _ hm
    rw [neg_simple_coord] at h1
    norm_num at h1
  refine ⟨hnot, ?_⟩
  have hc : ∀ b ∈ F16.aPos cs, F16.Compat χ (-F16.simpleRoot i) b ↔ b i = 0 := fun b hb =>
    (F49.C1Api.compat_c1 cs χ).2 _ hneg b hb 0 i rfl
  rw [F16.CpfApi.mem_gammaC_iff]
  refine ⟨Finset.insert_subset hneg hsub, ?_⟩
  intro a ha b hb hab
  rcases Finset.mem_insert.1 ha with rfl | ha
  · rcases Finset.mem_insert.1 hb with rfl | hb
    · exact absurd rfl hab
    · exact (hc b (hsub hb)).2 (hz b hb)
  · rcases Finset.mem_insert.1 hb with rfl | hb
    · exact ((F49.C1Api.compat_c1 cs χ).1 _ hneg a (hsub ha)).1 ((hc a (hsub ha)).2 (hz a ha))
    · exact hS'.2 a ha b hb hab

theorem PiS_iff (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) {γ : B →₀ ℝ} :
    γ ∈ F4B.PiS χ e S ↔ IndP (PosF χ e S) γ := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(mem_PosF χ e S).2 ⟨h1, h2⟩, fun hmem => h3 ?_⟩
    obtain ⟨f, hsupp, hsum⟩ := Submodule.mem_span_finset.1 hmem
    refine ⟨PosF χ e S |>.erase γ, fun β => (f β : ℝ), ?_, ?_⟩
    · intro β hβ
      have hβ1 := Finset.mem_erase.1 hβ
      have hβ2 := (mem_PosF χ e S).1 hβ1.2
      exact ⟨hβ2.1, hβ2.2, hβ1.1, NNReal.coe_nonneg _⟩
    · exact hsum.symm.trans (Finset.sum_congr rfl (fun a _ => by rw [NNReal.smul_def]))
  · rintro ⟨h1, h2⟩
    have h1' := (mem_PosF χ e S).1 h1
    refine ⟨h1'.1, h1'.2, ?_⟩
    rintro ⟨T, c, hT, hsum⟩
    apply h2
    have hmem : ∑ β ∈ T, c β • β ∈ Submodule.span ℝ≥0 ((PosF χ e S |>.erase γ : Finset (B →₀ ℝ)) : Set (B →₀ ℝ)) := by
      apply Submodule.sum_mem
      intro β hβ
      obtain ⟨hb1, hb2, hb3, hb4⟩ := hT β hβ
      have hmem' : β ∈ ((PosF χ e S |>.erase γ : Finset (B →₀ ℝ)) : Set (B →₀ ℝ)) :=
        Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hb3, (mem_PosF χ e S).2 ⟨hb1, hb2⟩⟩)
      have : c β • β = (c β).toNNReal • β := by
        rw [NNReal.smul_def, Real.coe_toNNReal _ hb4]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hmem')
    rwa [← hsum] at hmem

end Conc

end HXF4BAux

namespace HXF4BAux

section Main

open F16
open Classical

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

theorem main (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ))
    (hS : S ∈ gammaC χ) (i : B) (hi : simpleRoot i ∈ F4B.PhiS χ e S) :
    simpleRoot i ∈ F4B.PiS χ e S ∧ ∀ γ ∈ F4B.PiS χ e S, γ ≠ simpleRoot i → γ i = 0 := by
  have hsr : simpleRoot i = Finsupp.single i (1 : ℝ) := rfl
  have hPnn : ∀ q ∈ PosF χ e S, Nn q ∧ q ≠ 0 := fun q hq =>
    ⟨fun k => ((mem_PosF χ e S).1 hq).2.2 k, F16.Glue.root_ne_zero cs ((mem_PosF χ e S).1 hq).1.1⟩
  have hnorm : ∀ p ∈ PosF χ e S, Gf M p p = 2 := fun p hp => root_norm cs ((mem_PosF χ e S).1 hp).1.1
  have hrefl : ∀ p ∈ PosF χ e S, ∀ q ∈ PosF χ e S,
      q - Gf M q p • p ∈ PosF χ e S ∨ -(q - Gf M q p • p) ∈ PosF χ e S :=
    fun p hp q hq => refl_PF χ e S hp hq
  have haiP : Finsupp.single i (1 : ℝ) ∈ PosF χ e S := by
    rw [← hsr]; exact (mem_PosF χ e S).2 ⟨hi, simple_pos i⟩
  have hF1S := F1C.unitProof_F1C B W M cs χ e S hS
  obtain ⟨hnot, hS'⟩ := face_insert χ e S hS i hi.2
  have hF1S' := F1C.unitProof_F1C B W M cs χ e (insert (-simpleRoot i) S) hS'
  rw [Finset.card_insert_of_notMem hnot] at hF1S'
  have hA : Submodule.span ℝ {γ : B →₀ ℝ | γ ∈ roots cs ∧ ∀ b ∈ S, E1.formP M γ (E1.lamP χ e b) = 0} =
      Submodule.span ℝ ((PosF χ e S : Finset (B →₀ ℝ)) : Set (B →₀ ℝ)) := by
    have h1 := span_pos cs (F4B.PhiS χ e S) (fun γ h => h.1) (fun γ h => PhiS_neg χ e S h)
    refine h1.trans ?_
    congr 1
    ext γ
    rw [Finset.mem_coe, mem_PosF]
    exact Iff.rfl
  have hA' : Submodule.span ℝ {γ : B →₀ ℝ | γ ∈ roots cs ∧
        ∀ b ∈ insert (-simpleRoot i) S, E1.formP M γ (E1.lamP χ e b) = 0} =
      Submodule.span ℝ (((PosF χ e S).filter (fun γ => γ i = 0) : Finset (B →₀ ℝ)) : Set (B →₀ ℝ)) := by
    have h1 := span_pos cs {γ : B →₀ ℝ | γ ∈ roots cs ∧
        ∀ b ∈ insert (-simpleRoot i) S, E1.formP M γ (E1.lamP χ e b) = 0} (fun γ h => h.1)
      (fun γ h => ⟨(F16.Glue.neg_mem_roots_iff cs γ).2 h.1, fun b hb => by
        rw [HXE1Aux.formP_neg, h.2 b hb, neg_zero]⟩)
    refine h1.trans ?_
    congr 1
    ext γ
    rw [Finset.mem_coe, Finset.mem_filter, mem_PosF]
    constructor
    · rintro ⟨⟨hrt, hall⟩, hpos⟩
      refine ⟨⟨⟨hrt, fun b hb => hall b (Finset.mem_insert_of_mem hb)⟩, hpos⟩, ?_⟩
      have h2 := hall (-simpleRoot i) (Finset.mem_insert_self _ _)
      exact (HXF1CAux.eps_neg_simple_iff χ.colour i γ).1 ((HXF1CAux.pair_iff χ e _ γ).1 h2)
    · rintro ⟨⟨⟨hrt, hall⟩, hpos⟩, hγi⟩
      refine ⟨⟨hrt, fun b hb => ?_⟩, hpos⟩
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact (HXF1CAux.pair_iff χ e _ γ).2 ((HXF1CAux.eps_neg_simple_iff χ.colour i γ).2 hγi)
      · exact hall b hb
  rw [hA] at hF1S
  rw [hA'] at hF1S'
  have hd' : Module.finrank ℝ (Submodule.span ℝ
      (((PosF χ e S).filter (fun γ => γ i = 0) : Finset (B →₀ ℝ)) : Set (B →₀ ℝ))) + 1 =
      Module.finrank ℝ (Submodule.span ℝ ((PosF χ e S : Finset (B →₀ ℝ)) : Set (B →₀ ℝ))) := by
    omega
  refine ⟨?_, ?_⟩
  · rw [PiS_iff, hsr]
    exact ai_ind (PosF χ e S) hPnn (fun β hβ γ' hγ' t ht h => by
      have h1 := hnorm β hβ
      have h2 := hnorm γ' hγ'
      rw [h] at h1
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
      rw [h2] at h1
      have ht1 : t = 1 := by nlinarith
      rw [h, ht1, one_smul]) i haiP
  · intro γ hγ hne
    exact final_abs (Gf M) (Gf_symm M) (fun x hx => Gf_pos cs x hx) (PosF χ e S) hPnn hnorm hrefl i haiP _ rfl
      hd' ((PiS_iff χ e S).1 hγ) (by rw [← hsr]; exact hne)

end Main

end HXF4BAux

theorem F4B.unitProof_F4B : F4B.UNIT_F4B := by
  intro B W _ M _ _ cs χ e S hS i hi
  exact HXF4BAux.main cs χ e S hS i hi
