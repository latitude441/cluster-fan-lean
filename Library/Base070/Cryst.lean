/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base070.Basic
public import Library.Base014.Main
public import Library.Base036.Main
public import Library.Base016.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F70.Cryst

open F1 F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem crys_root_pairing [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hcr : F14.IsCrystallographic M) :
    ∀ x ∈ F16.roots cs, ∀ y ∈ F16.roots cs,
      ∃ k : ℤ, 4 * (F16.CoxeterMatrix.geometricForm M x y) ^ 2 = (k : ℝ) := by
  classical

  have hlab : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3 ∨ M i j = 4 ∨ M i j = 6 := by
    intro i j hij
    have h := F14.isCrystallographic_label_mem_of_finite cs hcr hij
    simpa using h
  obtain ⟨-, ℓ, hpos, hk⟩ := F36.crystPred cs hlab
  -- integral Cartan entries for the lengths `ℓ`, the diagonal included
  have hℓ : ∀ i j, ∃ k : ℤ, 2 * ℓ i * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (F16.simpleRoot j) =
      k * ℓ j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      exact ⟨2, by rw [F16.Glue.geometricForm_simpleRoot_self]; push_cast; ring⟩
    · obtain ⟨k, -, hk'⟩ := hk i j hij
      exact ⟨k, hk'⟩

  have hL : ∀ (w : W), ∀ v ∈ AddSubgroup.closure (Set.range fun j => ℓ j • F16.simpleRoot j),
      F16.CoxeterSystem.geometricRepresentation cs w v ∈
        AddSubgroup.closure (Set.range fun j => ℓ j • F16.simpleRoot j) :=
    fun w v hv => F36.crystLattice cs ℓ hℓ w v hv
  -- coordinates of lattice vectors
  have hcoord : ∀ v ∈ AddSubgroup.closure (Set.range fun j => ℓ j • F16.simpleRoot j),
      ∀ m, ∃ n : ℤ, v m = n * ℓ m := by
    intro v hv
    induction hv using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      intro m
      by_cases h : j = m
      · subst h
        exact ⟨1, by simp [F16.simpleRoot]⟩
      · exact ⟨0, by simp [F16.simpleRoot, h]⟩
    | zero => intro m; exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      intro m
      obtain ⟨a, ha⟩ := hx m
      obtain ⟨b, hb⟩ := hy m
      exact ⟨a + b, by rw [Finsupp.add_apply, ha, hb]; push_cast; ring⟩
    | neg x _ hx =>
      intro m
      obtain ⟨a, ha⟩ := hx m
      exact ⟨-a, by rw [Finsupp.neg_apply, ha]; push_cast; ring⟩
  -- a lattice vector pairs with `α_j` into `ℤ ℓ_j / 2`
  have hA : ∀ z ∈ AddSubgroup.closure (Set.range fun j => ℓ j • F16.simpleRoot j), ∀ j,
      ∃ n : ℤ, 2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot j) z = n * ℓ j := by
    intro z hz j
    have h1 := hL (cs.simple j) z hz
    have h2 := AddSubgroup.sub_mem _ hz h1
    rw [F16.Glue.geometricRepresentation_simple_apply, sub_sub_cancel] at h2
    obtain ⟨n, hn⟩ := hcoord _ h2 j
    refine ⟨n, ?_⟩
    rw [← hn]
    simp [F16.simpleRoot]
  -- the pairing of two roots, one way
  have hR : ∀ (v v' : W) (i j : B), ∃ n : ℤ,
      2 * ℓ i * F16.CoxeterMatrix.geometricForm M
        (F16.CoxeterSystem.geometricRepresentation cs v (F16.simpleRoot i))
        (F16.CoxeterSystem.geometricRepresentation cs v' (F16.simpleRoot j)) = n * ℓ j := by
    intro v v' i j
    have hz : ℓ i • F16.CoxeterSystem.geometricRepresentation cs (v'⁻¹ * v) (F16.simpleRoot i) ∈
        AddSubgroup.closure (Set.range fun j => ℓ j • F16.simpleRoot j) := by
      rw [← (F16.CoxeterSystem.geometricRepresentation cs (v'⁻¹ * v)).map_smul (ℓ i) (F16.simpleRoot i)]
      exact hL _ _ (AddSubgroup.subset_closure ⟨i, rfl⟩)
    obtain ⟨n, hn⟩ := hA _ hz j
    refine ⟨n, ?_⟩
    rw [← F16.Glue.geometricForm_geometricRepresentation cs v'⁻¹,
      ← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply,
      inv_mul_cancel, F16.Glue.geometricRepresentation_one_apply, ← hn, map_smul, smul_eq_mul,
      F16.Glue.geometricForm_comm (F16.simpleRoot j)]
    ring
  rintro x ⟨v, i, rfl⟩ y ⟨v', j, rfl⟩
  obtain ⟨n1, h1⟩ := hR v v' i j
  obtain ⟨n2, h2⟩ := hR v' v j i
  rw [F16.Glue.geometricForm_comm (F16.CoxeterSystem.geometricRepresentation cs v' (F16.simpleRoot j))] at h2
  refine ⟨n1 * n2, ?_⟩
  have hi := hpos i
  have hj := hpos j
  set b := F16.CoxeterMatrix.geometricForm M (F16.CoxeterSystem.geometricRepresentation cs v (F16.simpleRoot i))
    (F16.CoxeterSystem.geometricRepresentation cs v' (F16.simpleRoot j)) with hb
  have hij : ℓ i * ℓ j ≠ 0 := by positivity
  push_cast
  apply mul_right_cancel₀ hij
  linear_combination (2 * ℓ j * b) * h1 + ((n1 : ℝ) * ℓ j) * h2

end F70.Cryst
