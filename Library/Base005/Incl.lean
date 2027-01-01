/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base005.Defs
public import Library.Base001.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F5.Incl

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type} [LinearOrder V] [Fintype V]

omit [Fintype V] in
/-- (suggested): extension by zero along `A ⊆ B` followed by `extZ B` is `extZ A`. -/
theorem extZ_extZero (A B : Finset (Finset V)) (hAB : A ⊆ B) (m : ℤ) (x : Chains A m) :
    F1.Bridge.extZ B m (extZero A B m x) = F1.Bridge.extZ A m x := by
  funext s
  by_cases hs : s ∈ faces A m
  · have hsB : s ∈ faces B m := by
      rw [F1.Bridge.mem_faces'] at hs ⊢
      exact ⟨hAB hs.1, hs.2⟩
    rw [F1.Bridge.extZ_of_mem _ hsB, F1.Bridge.extZ_of_mem _ hs]
    simp only [extZero, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left hs]
  · rw [F1.Bridge.extZ_of_notMem _ hs]
    by_cases hsB : s ∈ faces B m
    · rw [F1.Bridge.extZ_of_mem _ hsB]
      simp only [extZero, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_right hs]
    · rw [F1.Bridge.extZ_of_notMem _ hsB]

/-- Auxiliary statement. -/
theorem extZ_bd' (K : Finset (Finset V)) (hdown : ∀ s ∈ K, ∀ t, t ⊆ s → t ∈ K) (m n : ℤ)
    (hmn : m = n + 1) (c : Chains K m) :
    F1.Bridge.extZ K n (bd K m n c) = gbd (F1.Bridge.extZ K m c) := by
  funext t
  by_cases ht : t ∈ faces K n
  · rw [F1.Bridge.extZ_of_mem _ ht, F1.Bridge.bd_apply', F1.Bridge.gbd_eq_sum]
    rw [← F1.Bridge.sum_faces_eq K m
      (fun s => (∑ v ∈ s, if s.erase v = t then sign s v else 0) * F1.Bridge.extZ K m c s)
      (fun s hs => by simp only [F1.Bridge.extZ_of_notMem c hs, mul_zero])]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [F1.Bridge.extZ_of_mem c s.2]
    rfl
  · rw [F1.Bridge.extZ_of_notMem _ ht, F1.Bridge.gbd_apply]
    symm
    refine Finset.sum_eq_zero (fun v hv => ?_)
    rw [F1.Bridge.extZ_of_notMem c, mul_zero]
    intro hins
    apply ht
    rw [F1.Bridge.mem_faces'] at hins ⊢
    rw [Finset.mem_compl] at hv
    rw [Finset.card_insert_of_notMem hv] at hins
    refine ⟨hdown _ hins.1 t (Finset.subset_insert v t), ?_⟩
    push_cast at hins
    omega

omit [Fintype V] in
/-- `res K m` is a right inverse of `extZ K m` on the chains supported on the `m`-faces of `K`. -/
theorem ext_res' (K : Finset (Finset V)) (m : ℤ) (z : Finset V → ℤ) (hz : z ∈ supp K ⊓ gradeC V m) :
    F1.Bridge.extZ K m (res K m z) = z :=
  F1.Bridge.extZ_surj hz

omit [Fintype V] in
/-- `res K m` is a left inverse of `extZ K m`. -/
theorem res_ext' (K : Finset (Finset V)) (m : ℤ) (x : Chains K m) :
    res K m (F1.Bridge.extZ K m x) = x := by
  funext t
  show F1.Bridge.extZ K m x t.1 = x t
  rw [F1.Bridge.extZ_of_mem x t.2]

/-- the dictionary `homology ↔ global chains` for every down-closed `K`. -/
theorem homDict : HomDict V := by
  intro K hdown m
  have h1 : m = m - 1 + 1 := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- ext_cyc
    intro x
    have hm := F1.Bridge.extZ_mem K m (x : Chains K m)
    rw [Submodule.mem_inf] at hm
    simp only [cyc, Submodule.mem_inf, LinearMap.mem_ker]
    refine ⟨⟨hm.1, hm.2⟩, ?_⟩
    rw [← extZ_bd' K hdown m (m - 1) h1, LinearMap.mem_ker.1 x.2, map_zero]
  · -- res_ker
    intro z hz
    simp only [cyc, Submodule.mem_inf, LinearMap.mem_ker] at hz
    obtain ⟨⟨hs, hg⟩, h0⟩ := hz
    rw [LinearMap.mem_ker]
    apply F1.Bridge.extZ_injective K (m - 1)
    rw [extZ_bd' K hdown m (m - 1) h1, ext_res' K m z (Submodule.mem_inf.2 ⟨hs, hg⟩), h0, map_zero]
  · -- ext_res
    exact fun z hz => ext_res' K m z hz
  · -- res_ext
    exact fun x => res_ext' K m x
  · -- mk_eq_zero
    intro x
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply, LinearMap.mem_range]
    simp only [bdy, Submodule.mem_map]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨F1.Bridge.extZ K (m + 1) y, F1.Bridge.extZ_mem K (m + 1) y, ?_⟩
      rw [← extZ_bd' K hdown (m + 1) m rfl y, hy]
    · rintro ⟨w, hw, hgw⟩
      refine ⟨res K (m + 1) w, ?_⟩
      apply F1.Bridge.extZ_injective K m
      rw [extZ_bd' K hdown (m + 1) m rfl, ext_res' K (m + 1) w hw, hgw]

/-- `inclHom` on the class of a cycle, for a complex `A ⊆ B`. -/
theorem inclDict : InclDict V := by
  intro A B hA hAB m x
  have hx : extZero A B m x ∈ LinearMap.ker (bd B m (m - 1)) := by
    rw [LinearMap.mem_ker, bd_extZero hA.2 hAB, LinearMap.mem_ker.1 x.2, map_zero]
  refine ⟨⟨extZero A B m x, hx⟩, extZ_extZero A B hAB m x, ?_⟩
  unfold inclHom
  rw [dite_eq_left ⟨hA, hAB⟩]
  rfl

end F5.Incl
