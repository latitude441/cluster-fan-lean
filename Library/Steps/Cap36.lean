/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1hom

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CAP36

open F1 F16 FUSS P1OF

open Classical in
/-- The facets `[C, z]`, `z ∈ uW_D`, of the closure of the block `B(C, uW_D)`. -/
def blkFac {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (κ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (C : Finset ((B →₀ ℝ) × ℕ)) (u : W) : Set (Finset (FussVtx B)) :=
  {S | ∃ z ∈ (P1C53B.WF cs κ (Dset κ m ρ C)).image (fun v => u * v), S = pf κ C z}

/-- Proposition 3.6 for one family `(κ, ρ, Fam)`. -/
def NOINC {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (κ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop) : Prop :=
  (∃ C, Fam C ∧ (Dset κ m ρ C).Nonempty) →
  ¬ ∃ β : Finset ((B →₀ ℝ) × ℕ) → W → Finset (FussVtx B) → ℚ,
      (∀ C (u v : W), Fam C → u⁻¹ * v ∈ P1C53B.WF cs κ (Dset κ m ρ C) → β C u = β C v) ∧
      (∀ C (u : W), Fam C →
        P1HOM.IsTopCyc cs κ m ρ Fam (β C u) ∧ ∀ S, β C u S ≠ 0 → S ∈ blkFac cs κ m ρ C u) ∧
      (∀ (s : Finset (Finset ((B →₀ ℝ) × ℕ) × W)) (x : Finset ((B →₀ ℝ) × ℕ) × W → ℚ),
        (∀ p ∈ s, Fam p.1) →
        (∀ p ∈ s, ∀ q ∈ s, p ≠ q → ¬ (p.1 = q.1 ∧ p.2⁻¹ * q.2 ∈ P1C53B.WF cs κ (Dset κ m ρ p.1))) →
        ∑ p ∈ s, x p • β p.1 p.2 = 0 → ∀ p ∈ s, x p = 0) ∧
      (∀ z, P1HOM.IsTopCyc cs κ m ρ Fam z →
        ∃ (s : Finset (Finset ((B →₀ ℝ) × ℕ) × W)) (x : Finset ((B →₀ ℝ) × ℕ) × W → ℚ),
          (∀ p ∈ s, Fam p.1) ∧ z = ∑ p ∈ s, x p • β p.1 p.2)

/-- **Proposition 3.6** (no incidence basis), both parking complexes. -/
def UNIT_CAP36 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
    ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ' →
      NOINC cs χ m ρ (IsCl χ m) ∧ NOINC cs (P1T51B.swapC χ) m ρ' (P1HOM.Fam χ m)

end CAP36

namespace HXCAP36Aux

open F1 F16 FUSS P1OF P1HOM

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} {κ : Bicolouring cs} {m : ℕ}

local notation "Λ" => (B →₀ ℝ) × ℕ
local notation "Face" => Finset (FussVtx B)

private theorem vertex_mem_blkFac {ρ : Λ → ℕ} {a : Λ} {C : Finset Λ} {u : W} {S : Face}
    (ha : a ∈ Dset κ m ρ C) (hS : S ∈ CAP36.blkFac cs κ m ρ C u) :
    P1FCP.vtxL cs κ u a ∈ S := by
  classical
  obtain ⟨z, hz, rfl⟩ := hS
  obtain ⟨w, hw, rfl⟩ := P1FCP.mem_image_any.mp hz
  have haC : a ∈ C := Finset.filter_subset _ _ ha
  simp only [P1C53B.WF, P1FCP.mem_filter_any, P1FCP.mem_univ_any, true_and] at hw
  unfold pf
  refine P1FCP.mem_image_any.mpr ⟨a, haC, ?_⟩
  change P1FCP.vtxL cs κ (u * w) a = P1FCP.vtxL cs κ u a
  unfold P1FCP.vtxL
  rw [F16.Glue.geometricRepresentation_mul_apply, hw a ha]

private theorem cycle_eq_zero_of_common_vertex {ρ : Λ → ℕ} {c : Face → ℚ} {v : FussVtx B}
    (hsupport : ∀ S, c S ≠ 0 → S ∈ cpfL cs κ m ∧ v ∈ S)
    (hcycle : bdCh cs κ m ρ c = 0) : c = 0 := by
  classical
  funext S
  change c S = 0
  by_contra hS
  obtain ⟨hface, hv⟩ := hsupport S hS
  -- A supported face incident to `S.erase v` must delete `v` and hence equal `S`.
  have incident {R : Face} {x : FussVtx B} (hRv : v ∈ R)
      (h : R.erase x = S.erase v) : R = S ∧ x = v := by
    have he : x = v := by
      by_contra hne
      have hin : v ∈ R.erase x := Finset.mem_erase.mpr ⟨Ne.symm hne, hRv⟩
      rw [h] at hin
      exact Finset.notMem_erase v S hin
    subst x
    refine ⟨?_, rfl⟩
    calc
      R = insert v (R.erase v) := (Finset.insert_erase hRv).symm
      _ = insert v (S.erase v) := congrArg (insert v) h
      _ = S := Finset.insert_erase hv
  have hboundary : bdCh cs κ m ρ c (S.erase v) = sgnV ρ S v * c S := by
    unfold bdCh
    rw [Finset.sum_eq_single_of_mem S hface]
    · rw [Finset.sum_eq_single_of_mem v hv]
      · simp
      · intro x _ hne
        split
        · rename_i h
          exact (hne (incident hv h).2).elim
        · rfl
    · intro R _ hne
      apply Finset.sum_eq_zero
      intro x _
      by_cases hR : c R = 0
      · simp [hR]
      · split
        · rename_i h
          exact (hne (incident (hsupport R hR).2 h).1).elim
        · rfl
  have hcoeff := congrFun hcycle (S.erase v)
  rw [hboundary] at hcoeff
  have hsign : sgnV ρ S v ≠ 0 := pow_ne_zero _ (by norm_num)
  exact mul_ne_zero hsign hS hcoeff

private theorem no_incidence {ρ : Λ → ℕ} {Fam : Finset Λ → Prop}
    (hCl : ∀ C, Fam C → IsCl κ m C) : CAP36.NOINC cs κ m ρ Fam := by
  classical
  rintro ⟨C, hC, a, ha⟩ ⟨β, _, hcycle, hindependent, _⟩
  have hβ := hcycle C (1 : W) hC
  have hzero : β C (1 : W) = 0 := by
    refine cycle_eq_zero_of_common_vertex (v := P1FCP.vtxL cs κ 1 a) ?_ hβ.1.2
    intro S hS
    have hblk := hβ.2 S hS
    refine ⟨?_, vertex_mem_blkFac ha hblk⟩
    obtain ⟨z, _, rfl⟩ := hblk
    simp only [cpfL, P1FCP.mem_image_any, Finset.mem_product, P1FCP.mem_univ_any, and_true]
    exact ⟨(C, z), (hCl C hC).1, rfl⟩
  -- The member indexed by `(C, 1)` alone violates independence.
  have hone := hindependent {(C, (1 : W))} (fun _ => 1)
    (by
      intro p hp
      rcases Finset.mem_singleton.mp hp with rfl
      exact hC)
    (by
      intro p hp q hq hpq
      exact (hpq ((Finset.mem_singleton.mp hp).trans (Finset.mem_singleton.mp hq).symm)).elim)
    (by simp [hzero]) (C, (1 : W)) (by simp)
  exact one_ne_zero hone

end HXCAP36Aux

theorem CAP36.unitProof_CAP36 : CAP36.UNIT_CAP36 := by
  intro B W _ _ M _ _ cs _ χ m hm ρ _ ρ' _
  refine ⟨HXCAP36Aux.no_incidence (fun _ h => h), HXCAP36Aux.no_incidence ?_⟩
  rintro C ⟨A, ⟨hA, _⟩, rfl⟩
  have h := (HXP1T51BAux.halfStep_cluster_iff χ hm
    (HXP1T51BAux.P1MIN3.cl_sub_labels hA)).2 hA
  convert h using 2
