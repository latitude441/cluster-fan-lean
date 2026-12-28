/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ThirdParty.TauCeti.Topology.CWComplex.Classical.Skeleton.Compression

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti. Changed here: the module names, and what the Lean version of this repository needs. -/

-- The original project sets these two options for all its files.
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The last block of the newer `Skeleton.Compression`. -/

@[expose] public section

noncomputable section

open Set Metric Topology Topology.RelCWComplex Module
open scoped unitInterval

universe w

namespace TauCeti

variable {X : Type w} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]

/-- **Points of `C` are joined to the `n`-skeleton.** If `A` is the `n`-skeleton
`skeletonLT C (n + 1)` of a relative CW complex `C`, then every point of `C` is joined by a path in
`C` to a point of `A`. -/
theorem exists_joined_skeletonLT {n : ℕ} {A : Set X}
    (hA : (skeletonLT C (n + 1) : Set X) = A) (hAC : A ⊆ C)
    (x : C) : ∃ a : A, Joined (inclusion hAC a) x := by
  -- Compress the constant map at `x` from a point into the skeleton.
  obtain ⟨g, ⟨H⟩, hg⟩ := exists_homotopicRel_skeletonLT_finrank (C := C) (K := univ)
    (isCompact_univ (X := Fin 0 → ℝ)) (by simp) (ContinuousMap.const _ x)
  let z : (univ : Set (Fin 0 → ℝ)) := ⟨0, mem_univ _⟩
  exact ⟨⟨_, hA ▸ hg z⟩, ⟨Path.mk ⟨fun t => H (unitInterval.symm t, z), by fun_prop⟩
    (by change H (unitInterval.symm 0, z) = _; rw [unitInterval.symm_zero]; exact (H.apply_one z).trans (Subtype.ext rfl))
    (by change H (unitInterval.symm 1, z) = _; rw [unitInterval.symm_one]; exact H.apply_zero z)⟩⟩

/-- **The zero-skeleton of a nonempty relative CW complex is nonempty**: every point of the complex
is joined to it by a path (`TauCeti.exists_joined_skeletonLT`). -/
theorem nonempty_skeletonLT_one (hC : C.Nonempty) : (skeletonLT C 1 : Set X).Nonempty := by
  obtain ⟨x, hx⟩ := hC
  obtain ⟨a, -⟩ := exists_joined_skeletonLT (C := C) (n := 0) (by simp)
    (skeletonLT C ((1 : ℕ) : ℕ∞)).subset_complex ⟨x, hx⟩
  exact ⟨a.val, a.property⟩

/-- The zero-skeleton of a nonempty relative CW complex is a nonempty type. -/
instance zeroSkeletonNonempty [Nonempty C] : Nonempty (↑(skeletonLT C ((1 : ℕ) : ℕ∞))) :=
  let ⟨x⟩ := ‹Nonempty C›
  (nonempty_skeletonLT_one (C := C) ⟨x.val, x.property⟩).to_subtype

/-- Paths in `C` between points of the `n`-skeleton compress into it, for `n ≥ 1`. -/
theorem exists_path_skeletonLT {n : ℕ} {A : Set X} (hn : 0 < n)
    (hA : (skeletonLT C (n + 1) : Set X) = A) (hAC : A ⊆ C) {a b : A}
    (γ : Path (inclusion hAC a) (inclusion hAC b)) : Nonempty (Path a b) := by
  obtain ⟨g, hγg, hg⟩ := exists_homotopicRel_skeletonLT_finrank (C := C) (K := I)
    isCompact_Icc (by simpa using Nat.one_le_iff_ne_zero.2 hn.ne') γ.toContinuousMap
  have hend : ({0, 1} : Set I) ⊆ {t | ((γ t : C) : X) ∈ skeletonLT C (n + 1)} := by
    rintro t (rfl | rfl)
    · change ((γ 0 : C) : X) ∈ skeletonLT C (n + 1)
      rw [γ.source, ← SetLike.mem_coe, hA]
      exact a.property
    · change ((γ 1 : C) : X) ∈ skeletonLT C (n + 1)
      rw [γ.target, ← SetLike.mem_coe, hA]
      exact b.property
  have h₀ : g 0 = inclusion hAC a := (hγg.fst_eq_snd (hend (by simp))).symm.trans γ.source
  have h₁ : g 1 = inclusion hAC b := (hγg.fst_eq_snd (hend (by simp))).symm.trans γ.target
  exact ⟨{ toFun t := ⟨g t, hA ▸ hg t⟩
           continuous_toFun := by fun_prop
           source' := by ext; exact congrArg (fun c : C ↦ (c : X)) h₀
           target' := by ext; exact congrArg (fun c : C ↦ (c : X)) h₁ }⟩

/-- **Paths in `C` between points of the `n`-skeleton compress into it**, for `n ≥ 1`. If `A` is
the `n`-skeleton `skeletonLT C (n + 1)` of a relative CW complex `C`, then two points of `A` are
joined by a path in `A` exactly when they are joined by a path in `C`. -/
theorem joined_skeletonLT_iff {n : ℕ} {A : Set X} (hn : 0 < n)
    (hA : (skeletonLT C (n + 1) : Set X) = A) (hAC : A ⊆ C) {a b : A} :
    Joined (inclusion hAC a) (inclusion hAC b) ↔ Joined a b :=
  ⟨fun ⟨γ⟩ ↦ exists_path_skeletonLT hn hA hAC γ,
    fun h ↦ h.map (continuous_inclusion hAC)⟩

end TauCeti
