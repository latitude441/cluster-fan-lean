/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base070.Ncp
public import Library.Base044.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F70.Top

open F1 F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem top_pivot_single_node [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool)
    (hcrys : ∀ x ∈ F16.roots cs, ∀ y ∈ F16.roots cs,
      ∃ k : ℤ, 4 * (F16.CoxeterMatrix.geometricForm M x y) ^ 2 = (k : ℝ))
    (u : B →₀ ℝ) (hu : u ∈ F16.roots cs)
    (hmove : F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) u ≠ u)
    (htop : 0 < F16.CoxeterMatrix.geometricForm M u (F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) u)) :
    ∃ n : B, χ.colour n = b ∧ 4 * (F16.CoxeterMatrix.geometricForm M u (F16.simpleRoot n)) ^ 2 = 1 ∧
      ∀ m : B, χ.colour m = b → m ≠ n → F16.CoxeterMatrix.geometricForm M u (F16.simpleRoot m) = 0 := by
  classical
  set S := Finset.univ.filter (fun i => χ.colour i = b) with hSdef
  set f : B → ℝ := fun m => 4 * (F16.CoxeterMatrix.geometricForm M u (F16.simpleRoot m)) ^ 2 with hfdef
  have hcomm : ∀ m, F16.CoxeterMatrix.geometricForm M (F16.simpleRoot m) u =
      F16.CoxeterMatrix.geometricForm M u (F16.simpleRoot m) :=
    fun m => F16.Glue.geometricForm_comm _ _
  -- the class formula paired with `u`
  have key : F16.CoxeterMatrix.geometricForm M u (F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) u) =
      1 - (1 / 2) * ∑ m ∈ S, f m := by
    rw [F44.Bridge.prod_apply, map_sub, map_sum, F70.Ncp.form_root_self cs hu, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    rw [map_smul, smul_eq_mul, hcomm m, hfdef]
    ring
  have hsum : ∑ m ∈ S, f m < 2 := by linarith
  have hfnn : ∀ m, 0 ≤ f m := fun m => by positivity
  -- each term is an integer
  have hint : ∀ m, f m = 0 ∨ (1 ≤ f m ∧ (f m < 2 → f m = 1)) := by
    intro m
    have hm : F16.simpleRoot m ∈ F16.roots cs := ⟨1, m, F16.Glue.geometricRepresentation_one_apply cs _⟩
    obtain ⟨k, hk⟩ := hcrys u hu (F16.simpleRoot m) hm
    have hk' : f m = (k : ℝ) := hk
    have h0 : (0 : ℝ) ≤ k := hk' ▸ hfnn m
    have h0' : 0 ≤ k := by exact_mod_cast h0
    rcases (show k = 0 ∨ 1 ≤ k by omega) with h | h
    · left; rw [hk', h, Int.cast_zero]
    · right
      refine ⟨by rw [hk']; exact_mod_cast h, fun h2 => ?_⟩
      rw [hk'] at h2 ⊢
      have : k < 2 := by exact_mod_cast h2
      have : k = 1 := by omega
      rw [this, Int.cast_one]
  -- some simple root of colour `b` meets `u`
  have hex : ∃ n ∈ S, f n ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hmove
    rw [F44.Bridge.prod_apply]
    have hz : ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = b),
        (2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) u) • F16.simpleRoot i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have h1 := hcon i hi
      rw [hfdef] at h1
      have h2 : F16.CoxeterMatrix.geometricForm M u (F16.simpleRoot i) = 0 := by
        have : (F16.CoxeterMatrix.geometricForm M u (F16.simpleRoot i)) ^ 2 = 0 := by
          simp only at h1; linarith
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      rw [hcomm i, h2, mul_zero, zero_smul]
    rw [hz, sub_zero]
  obtain ⟨n, hnS, hn0⟩ := hex
  have hle : ∀ m ∈ S, f m ≤ ∑ m ∈ S, f m := fun m hm =>
    Finset.single_le_sum (fun i _ => hfnn i) hm
  have hfn : f n = 1 := by
    rcases hint n with h | ⟨_, h⟩
    · exact absurd h hn0
    · exact h (lt_of_le_of_lt (hle n hnS) hsum)
  refine ⟨n, (Finset.mem_filter.mp hnS).2, hfn, fun m hm hmn => ?_⟩
  have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
  have hfm : f m = 0 := by
    rcases hint m with h | ⟨h1, _⟩
    · exact h
    · exfalso
      have hsub : ({n, m} : Finset B) ⊆ S := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hnS
        · rw [Finset.mem_singleton.mp hx]; exact hmS
      have h2 : ∑ x ∈ ({n, m} : Finset B), f x ≤ ∑ x ∈ S, f x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hfnn i)
      rw [Finset.sum_pair (Ne.symm hmn)] at h2
      linarith
  have : (F16.CoxeterMatrix.geometricForm M u (F16.simpleRoot m)) ^ 2 = 0 := by
    have := hfm
    simp only [hfdef] at this
    linarith
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this

end F70.Top
