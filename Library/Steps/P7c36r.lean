/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Cap36

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7C36R

open F1 F16 FUSS P1OF

/-- The cone sentence for one family `(κ, ρ, Fam)`: if the cluster `C` of the family has a nonempty `D`, a top cycle supported on the facets of the closure of the block `(C, u W_D)` is `0`. -/
def CONE {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (κ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop) : Prop :=
  ∀ (C : Finset ((B →₀ ℝ) × ℕ)) (u : W) (c : Finset (FussVtx B) → ℚ),
    Fam C → (Dset κ m ρ C).Nonempty →
    P1HOM.IsTopCyc cs κ m ρ Fam c → (∀ S, c S ≠ 0 → S ∈ CAP36.blkFac cs κ m ρ C u) → c = 0

def UNIT_P7C36R : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
    ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ' →
      CONE cs χ m ρ (IsCl χ m) ∧ CONE cs (P1T51B.swapC χ) m ρ' (P1HOM.Fam χ m)

end P7C36R

namespace HXP7C36RAux

open F1 F16 FUSS P1OF P1HOM
open scoped BigOperators

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} {κ : Bicolouring cs} {m : ℕ}

local notation "Label" => (B →₀ ℝ) × ℕ
local notation "Face" => Finset (FussVtx B)

private theorem block_common_vertex {ρ : Label → ℕ} {C : Finset Label} {u : W}
    (hD : (Dset κ m ρ C).Nonempty) :
    ∃ v : FussVtx B, ∀ S ∈ CAP36.blkFac cs κ m ρ C u, v ∈ S := by
  classical
  obtain ⟨a, ha⟩ := hD
  have haC : a ∈ C := Finset.filter_subset _ _ ha
  refine ⟨P1FCP.vtxL cs κ u a, ?_⟩
  intro S hS
  obtain ⟨z, hz, rfl⟩ := hS
  obtain ⟨w, hw, rfl⟩ := P1FCP.mem_image_any.mp hz
  simp only [P1C53B.WF, P1FCP.mem_filter_any, P1FCP.mem_univ_any, true_and] at hw
  unfold pf
  refine P1FCP.mem_image_any.mpr ⟨a, haC, ?_⟩
  change P1FCP.vtxL cs κ (u * w) a = P1FCP.vtxL cs κ u a
  unfold P1FCP.vtxL
  rw [F16.Glue.geometricRepresentation_mul_apply, hw a ha]

open Classical in
private theorem boundary_at_erasure {ρ : Label → ℕ} {c : Face → ℚ}
    {v : FussVtx B} {S : Face} (hS : S ∈ cpfL cs κ m) (hv : v ∈ S)
    (hvertex : ∀ R, c R ≠ 0 → v ∈ R) :
    bdCh cs κ m ρ c (S.erase v) = sgnV ρ S v * c S := by
  classical
  have removes_vertex {R : Face} {x : FussVtx B} (hRv : v ∈ R)
      (h : R.erase x = S.erase v) : x = v := by
    have hnot : v ∉ R.erase x := by
      rw [h]
      exact Finset.notMem_erase v S
    exact (Finset.eq_of_mem_of_notMem_erase hRv hnot).symm
  unfold bdCh
  rw [Finset.sum_eq_single_of_mem S hS]
  · rw [Finset.sum_eq_single_of_mem v hv]
    · simp
    · intro x _ hx
      exact ite_eq_right (fun h => hx (removes_vertex hv h))
  · intro R _ hRS
    apply Finset.sum_eq_zero
    intro x _
    by_cases hR : c R = 0
    · simp [hR]
    · refine ite_eq_right ?_
      intro h
      have hx := removes_vertex (hvertex R hR) h
      subst x
      apply hRS
      simpa only [Finset.insert_erase (hvertex R hR), Finset.insert_erase hv] using
        congrArg (insert v) h

private theorem cone_for_family {ρ : Label → ℕ} {Fam : Finset Label → Prop}
    (hcluster : ∀ C, Fam C → IsCl κ m C) : P7C36R.CONE cs κ m ρ Fam := by
  classical
  intro C u c hC hD hcycle hblock
  obtain ⟨v, hcommon⟩ := block_common_vertex (cs := cs) (u := u) hD
  have hvertex (R : Face) (hR : c R ≠ 0) : v ∈ R := hcommon R (hblock R hR)
  funext S
  change c S = 0
  by_contra hS
  have hfacet : S ∈ cpfL cs κ m := by
    obtain ⟨z, _, rfl⟩ := hblock S hS
    simp only [cpfL, P1FCP.mem_image_any, Finset.mem_product, P1FCP.mem_univ_any, and_true]
    exact ⟨(C, z), (hcluster C hC).1, rfl⟩
  have hcoeff := congrFun hcycle.2 (S.erase v)
  rw [boundary_at_erasure (ρ := ρ) hfacet (hvertex S hS) hvertex] at hcoeff
  have hsign : sgnV ρ S v ≠ 0 := pow_ne_zero _ (by norm_num)
  exact mul_ne_zero hsign hS hcoeff

end HXP7C36RAux

theorem P7C36R.unitProof_P7C36R : P7C36R.UNIT_P7C36R := by
  intro B W _ _ M _ _ cs _ χ m hm ρ _ ρ' _
  refine ⟨HXP7C36RAux.cone_for_family (fun _ h => h), HXP7C36RAux.cone_for_family ?_⟩
  rintro C ⟨A, ⟨hA, _⟩, rfl⟩
  have h := (HXP1T51BAux.halfStep_cluster_iff χ hm
    (HXP1T51BAux.P1MIN3.cl_sub_labels hA)).2 hA
  convert h using 2
