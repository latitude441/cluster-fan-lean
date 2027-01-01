/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.F1c
public import Library.Base049.C1Api
public import Library.Base016.CpfApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F4A

open F16

/--  Then `-α_i ∉ S` and `S ∪ {-α_i}` is a cluster face. -/
def UNIT_F4A : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool), ∀ S ∈ gammaC χ, ∀ i : B,
      (simpleRoot i ∈ roots cs ∧ ∀ b ∈ S, E1.formP M (simpleRoot i) (E1.lamP χ e b) = 0) →
        -simpleRoot i ∉ S ∧ insert (-simpleRoot i) S ∈ gammaC χ

end F4A

namespace HXF4AAux

open F16

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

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

/-- `α_i ∈ Φ_S` forces `b_i = 0` for every label `b ∈ S` (`(α_i, λ_b) = ± b_i`). -/
theorem coord_zero (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) (i : B)
    (h : ∀ b ∈ S, E1.formP M (simpleRoot i) (E1.lamP χ e b) = 0) : ∀ b ∈ S, b i = 0 := by
  intro b hb
  have h1 := (HXF1CAux.pair_iff χ e b (simpleRoot i)).1 (h b hb)
  rw [eps_simple] at h1
  split_ifs at h1 <;> linarith

theorem neg_simple_coord (i : B) : (-simpleRoot i : B →₀ ℝ) i = -1 := by
  simp [simpleRoot]

end HXF4AAux

theorem F4A.unitProof_F4A : F4A.UNIT_F4A := by
  intro B W _ M _ _ cs χ e S hS i hi
  have hz := HXF4AAux.coord_zero χ e S i hi.2
  rw [F16.CpfApi.mem_gammaC_iff] at hS
  have hS' := hS
  have hsub : S ⊆ F16.aPos cs := hS'.1
  have hneg : -F16.simpleRoot i ∈ F16.aPos cs := (F16.mem_aPos cs _).2 (Or.inr ⟨i, rfl⟩)
  have hnot : -F16.simpleRoot i ∉ S := by
    intro hm
    have h1 := hz _ hm
    rw [HXF4AAux.neg_simple_coord] at h1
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
