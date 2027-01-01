/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base007.Basic
public import Library.Base002.Basic
public import Library.Base002.CoxParabolicPort

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F7.Bridge

open F1
open DoubleCoset

attribute [local instance high] Finset.decidableDforallFinset

section Coxeter

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem parabolic_eq_port (cs : CoxeterSystem M W) (J : Set B) :
    parabolic cs J = F2.CoxParabolic.parabolic cs J := rfl

/-- `W_{S-t}` unfolds to `W_{{t}ᶜ}`. -/
theorem maxParabolic_eq (cs : CoxeterSystem M W) (t : B) :
    maxParabolic cs t = parabolic cs {t}ᶜ := rfl

theorem isMinRep_iff_port (cs : CoxeterSystem M W) (J : Set B) (u : W) :
    IsMinRep cs J u ↔ F2.CoxParabolic.IsMinimalCosetRep cs J u := Iff.rfl

theorem isMinRepLeft_iff_inv (cs : CoxeterSystem M W) (J : Set B) (u : W) :
    IsMinRepLeft cs J u ↔ IsMinRep cs J u⁻¹ := by
  constructor
  · intro h v hv
    rw [cs.length_inv, ← cs.length_inv (u⁻¹ * v), mul_inv_rev, inv_inv]
    exact h v⁻¹ (inv_mem hv)
  · intro h v hv
    have h' := h v⁻¹ (inv_mem hv)
    rw [cs.length_inv, ← cs.length_inv (u⁻¹ * v⁻¹), mul_inv_rev] at h'
    simpa only [inv_inv] using h'

/-- `longest cs K` meets its defining predicate whenever some element does (always, for finite `W_K`). -/
theorem longest_spec_of_exists (cs : CoxeterSystem M W) (K : Set B)
    (h : ∃ u : W, u ∈ parabolic cs K ∧ ∀ s ∈ K, cs.length (u * cs.simple s) < cs.length u) :
    longest cs K ∈ parabolic cs K ∧
      ∀ s ∈ K, cs.length (longest cs K * cs.simple s) < cs.length (longest cs K) :=
  Classical.epsilon_spec h

theorem opp_spec_of_exists (cs : CoxeterSystem M W) (K : Set B) (i : B)
    (h : ∃ j, longest cs K * cs.simple i * longest cs K = cs.simple j) :
    longest cs K * cs.simple i * longest cs K = cs.simple (opp cs K i) := by
  unfold opp
  exact Classical.epsilon_spec h

end Coxeter

theorem doubleCoset_eq_iff {G : Type*} [Group G] (H K : Subgroup G) (y y' : G) :
    doubleCoset y (H : Set G) (K : Set G) = doubleCoset y' (H : Set G) (K : Set G) ↔
      ∃ a ∈ H, ∃ b ∈ K, y' = a * y * b := by
  constructor
  · intro h
    have hm : y' ∈ doubleCoset y (H : Set G) (K : Set G) := by
      rw [h]; exact mem_doubleCoset_self H K y'
    exact mem_doubleCoset.mp hm
  · intro h
    exact (doubleCoset_eq_of_mem (mem_doubleCoset.mpr h)).symm

/-- Inversion exchanges the two sides of a double coset: `H y K = H y' K ↔ K y⁻¹ H = K y'⁻¹ H`. -/
theorem doubleCoset_eq_inv_iff {G : Type*} [Group G] (H K : Subgroup G) (y y' : G) :
    doubleCoset y (H : Set G) (K : Set G) = doubleCoset y' (H : Set G) (K : Set G) ↔
      doubleCoset y⁻¹ (K : Set G) (H : Set G) = doubleCoset y'⁻¹ (K : Set G) (H : Set G) := by
  rw [doubleCoset_eq_iff, doubleCoset_eq_iff]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨b⁻¹, inv_mem hb, a⁻¹, inv_mem ha, by rw [h]; group⟩
  · rintro ⟨b, hb, a, ha, h⟩
    refine ⟨a⁻¹, inv_mem ha, b⁻¹, inv_mem hb, ?_⟩
    rw [← inv_inv y', h]
    group

theorem altProd_two_mul {G : Type*} [Monoid G] (x y : G) (k : ℕ) :
    altProd x y (2 * k) = (x * y) ^ k := by
  induction k with
  | zero => simp [altProd]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
    simp only [altProd, ih, pow_succ', mul_assoc]

/-- `altProd x y (2 k + 1) = x (y x)^k`. -/
theorem altProd_two_mul_add_one {G : Type*} [Monoid G] (x y : G) (k : ℕ) :
    altProd x y (2 * k + 1) = x * (y * x) ^ k := by
  show x * altProd y x (2 * k) = _
  rw [altProd_two_mul]

/-- The Coxeter graph: -/
theorem coxeterGraph_adj_iff {B : Type*} (M : CoxeterMatrix B) (i j : B) :
    (coxeterGraph M).Adj i j ↔ i ≠ j ∧ M i j ≠ 2 := by
  unfold coxeterGraph
  rw [SimpleGraph.fromRel_adj, M.symmetric j i, or_self]

section Join

variable {V V' : Type*} [LinearOrder V] [LinearOrder V']

omit [LinearOrder V] [LinearOrder V'] in

theorem joinFace_eq_port (s : Finset V) (t : Finset V') : joinFace s t = F2.joinFace s t := rfl

theorem join_eq_port (K : Finset (Finset V)) (L : Finset (Finset V')) : join K L = F2.join K L := rfl

end Join

end F7.Bridge
