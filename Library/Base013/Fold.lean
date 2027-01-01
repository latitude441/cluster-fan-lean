/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base013.Glue
public import Library.Base013.FoldAuxVec

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F13.Fold

attribute [local instance high] Finset.decidableDforallFinset

open Real

variable {B : Type*}

/-- **The half is a path** (export; pure, no group). Let `T` be connected, `u ∈ T`, `m₀ ≥ 3` odd, and suppose the folded
form `Q₊(v) = B(v, v) - cos (π / m₀) (v u)²` is positive on the nonzero vectors supported on `T`. Then `T` is a
label-3 path `t 0 = u, t 1, …, t n`, and `m₀ = 3` or `n = 0`. -/
theorem half_path (M : CoxeterMatrix B) (u : B) (T : Finset B) (m₀ : ℕ) (hu : u ∈ T) (hodd : Odd m₀)
    (h3 : 3 ≤ m₀) (hconnT : IsConnectedOn M T)
    (hpos : ∀ v : B →₀ ℝ, v.support ⊆ T → v ≠ 0 →
      0 < CoxeterMatrix.geometricForm M v v - Real.cos (Real.pi / (m₀ : ℝ)) * v u ^ 2) :
    ∃ (n : ℕ) (t : Fin (n + 1) → B), IsLabel3Path M t ∧ t 0 = u ∧ Set.range t = (T : Set B) ∧
      (m₀ = 3 ∨ n = 0) := by
  have hγ : 1 / 2 ≤ Real.cos (Real.pi / (m₀ : ℝ)) := FoldAuxVec.half_le_cos m₀ h3
  have hQ : ∀ v : B →₀ ℝ, v.support ⊆ T → v u = 1 →
      Real.cos (Real.pi / (m₀ : ℝ)) < CoxeterMatrix.geometricForm M v v := by
    intro v hv hvu
    have hne : v ≠ 0 := by
      intro h
      rw [h, Finsupp.zero_apply] at hvu
      exact zero_ne_one hvu
    have h := hpos v hv hne
    rw [hvu, one_pow, mul_one] at h
    linarith
  obtain ⟨k, p, hc, hp0, hpT, hfull⟩ :=
    FoldAuxVec.exists_full M u T _ hγ hu hconnT hQ T.card 0 (fun _ => u) (by omega)
      (FoldAuxVec.chain_zero M _) rfl (fun _ _ => hu)
  refine ⟨k, fun l => p l, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a b hab
    exact Fin.ext (hc.1 a b (by omega) (by omega) hab)
  · intro a b hab
    show M (p a) (p b) = 3
    rw [← hab]
    exact hc.2.1 a (by omega)
  · intro a b hne h1 h2
    have hne' : (a : ℕ) ≠ b := fun h => hne (Fin.ext h)
    show M (p a) (p b) = 2
    rcases Nat.lt_or_ge (a : ℕ) b with hlt | hge
    · exact hc.2.2 a b (by omega) (by omega) (by omega)
    · rw [M.symmetric]
      exact hc.2.2 b a (by omega) (by omega) (by omega)
  · show p ((0 : Fin (k + 1)) : ℕ) = u
    rw [Fin.val_zero]
    exact hp0
  · ext x
    simp only [Set.mem_range, Finset.mem_coe]
    constructor
    · rintro ⟨l, rfl⟩
      exact hpT l (by omega)
    · intro hx
      obtain ⟨l, hl, rfl⟩ := hfull x hx
      exact ⟨⟨l, by omega⟩, rfl⟩
  · by_contra hcon
    rw [not_or] at hcon
    obtain ⟨hm3, hk⟩ := hcon
    have h5 : 5 ≤ m₀ := by
      obtain ⟨r, hr⟩ := hodd
      omega
    have hγ5 := FoldAuxVec.three_quarters_lt_cos m₀ h5
    -- `v = α_u + (1/2) α_{t 1}`: `B(v, v) = 3/4 < cos (π / m₀)`, `v u = 1`
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    have hS := FoldAuxVec.form_pathSum_self M p k hc 0 (Nat.zero_le _)
    have hS1 := FoldAuxVec.form_pathSum_right M p 0 (p 1) (fun l hl => absurd hl (Nat.not_lt_zero l))
    have h01 : CoxeterMatrix.geometricForm M (simpleRoot (p 0)) (simpleRoot (p 1)) = -(1 / 2) :=
      Glue.geometricForm_simpleRoot_of_eq_three (hc.2.1 0 hk1)
    have hp1u : p 1 ≠ u := fun h => absurd (hc.1 1 0 hk1 (Nat.zero_le _) (h.trans hp0.symm)) (by omega)
    have hvv : CoxeterMatrix.geometricForm M (FoldAuxVec.pathSum p 0 + (1 / 2 : ℝ) • simpleRoot (p 1))
        (FoldAuxVec.pathSum p 0 + (1 / 2 : ℝ) • simpleRoot (p 1)) = 3 / 4 := by
      rw [FoldAuxVec.form_add_smul, hS, hS1, h01, Glue.geometricForm_simpleRoot_self]
      norm_num
    have hsupp := FoldAuxVec.support_pathSum_add p 0 T (fun l hl => hpT l (by omega)) (1 / 2 : ℝ) _
      (FoldAuxVec.support_simpleRoot_subset (hpT 1 hk1))
    have hvu : (FoldAuxVec.pathSum p 0 + (1 / 2 : ℝ) • simpleRoot (p 1)) u = 1 := by
      rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, FoldAuxVec.simpleRoot_apply_of_ne hp1u.symm,
        ← hp0, FoldAuxVec.pathSum_apply_zero p 0 (fun l hl hl0 => absurd (Nat.le_zero.mp hl) hl0)]
      norm_num
    have := hQ _ hsupp hvu
    linarith

end F13.Fold
