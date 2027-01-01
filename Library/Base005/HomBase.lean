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

namespace F5.HomBase

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type} [LinearOrder V] [Fintype V]

/-- (suggested): `σ_n` on a family of classes. -/
theorem capSum_apply (Δ : Finset (Finset V)) (C : Finset V) (n : ℤ)
    (f : (c : C) → homology (link Δ {(c : V)}) n) :
    capSum Δ C n f = ∑ c : C, inclHom (link Δ {(c : V)}) (induced Δ Cᶜ) n (f c) := by
  simp only [capSum, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]

omit [LinearOrder V] [Fintype V] in
/-- a complex or the void `Finset` is closed under subsets. -/
theorem down_of {K : Finset (Finset V)} (hK : IsComplex K ∨ K = ∅) :
    ∀ s ∈ K, ∀ t, t ⊆ s → t ∈ K := by
  rcases hK with hK | rfl
  · exact hK.2
  · intro s hs
    exact absurd hs (Finset.notMem_empty s)

omit [Fintype V] in
/-- for `A ⊆ B` with `A` a complex or void, `inclHom` sends the class of a cycle of `A` to the class of
a cycle of `B` with the same global chain (`InclDict` for a complex; for the void `A` every cycle is `0`). -/
theorem incl_class (hI : InclDict V) {A B : Finset (Finset V)} (hA : IsComplex A ∨ A = ∅) (hAB : A ⊆ B)
    (m : ℤ) (x : LinearMap.ker (bd A m (m - 1))) :
    ∃ x' : LinearMap.ker (bd B m (m - 1)), F1.Bridge.extZ B m x' = F1.Bridge.extZ A m x ∧
      inclHom A B m (Submodule.Quotient.mk x) = Submodule.Quotient.mk x' := by
  rcases hA with hA | rfl
  · exact hI A B hA hAB m x
  · have hx : x = 0 := by
      apply Subtype.ext
      funext t
      exact absurd t.2 (by simp [faces])
    subst hx
    exact ⟨0, by simp, by simp⟩

theorem capExactBaseProp_of (hS : CapSubProp V) (hD : HomDict V) (hI : InclDict V)
    (hE : ExactBaseChain V) : CapExactBaseProp V := by
  intro Δ C hΔ hC n
  obtain ⟨hK0, hK0Δ, hL⟩ := hS Δ C hΔ hC
  have hLc : ∀ c : C, IsComplex (link Δ {(c : V)}) ∨ link Δ {(c : V)} = ∅ := by
    intro c
    by_cases h : ({(c : V)} : Finset V) ∈ Δ
    · exact Or.inl ((hL c c.2).2.1 h)
    · exact Or.inr ((hL c c.2).2.2 h)
  have hDL : ∀ c : C, HomDictAt (link Δ {(c : V)}) n := fun c => hD _ (down_of (hLc c)) n
  have hD0 : HomDictAt (induced Δ Cᶜ) n := hD _ hK0.2 n
  have hDΔ : HomDictAt Δ n := hD _ hΔ.2 n

  have hsum : ∀ x : (c : C) → LinearMap.ker (bd (link Δ {(c : V)}) n (n - 1)),
      ∃ X : LinearMap.ker (bd (induced Δ Cᶜ) n (n - 1)),
        F1.Bridge.extZ (induced Δ Cᶜ) n X = ∑ c : C, F1.Bridge.extZ (link Δ {(c : V)}) n (x c) ∧
        capSum Δ C n (fun c => Submodule.Quotient.mk (x c)) = Submodule.Quotient.mk X := by
    intro x
    choose x' hx'1 hx'2 using fun c : C => incl_class hI (hLc c) (hL c c.2).1 n (x c)
    refine ⟨∑ c : C, x' c, ?_, ?_⟩
    · rw [Submodule.coe_sum, map_sum]
      exact Finset.sum_congr rfl fun c _ => hx'1 c
    · rw [capSum_apply]
      simp only [hx'2]
      exact (map_sum (Submodule.mkQ _) x' Finset.univ).symm
  apply le_antisymm
  · intro z hz
    obtain ⟨f, rfl⟩ := LinearMap.mem_range.1 hz
    choose x hx using fun c : C => Submodule.Quotient.mk_surjective _ (f c)
    obtain ⟨X, hX1, hX2⟩ := hsum x
    have hf : (fun c => Submodule.Quotient.mk (x c)) = f := funext hx
    rw [LinearMap.mem_ker, ← hf, hX2]
    obtain ⟨X'', hX''1, hX''2⟩ := hI _ _ hK0 hK0Δ n X
    rw [hX''2, hDΔ.mk_eq_zero, hX''1, hX1]
    have hcyc : ∑ c : C, F1.Bridge.extZ (link Δ {(c : V)}) n (x c) ∈ cyc (induced Δ Cᶜ) n := by
      rw [← hX1]
      exact hD0.ext_cyc X
    refine (hE Δ C hΔ hC n _ hcyc).2 ⟨fun c => F1.Bridge.extZ (link Δ {(c : V)}) n (x c),
      fun c => (hDL c).ext_cyc (x c), ?_⟩
    rw [sub_self]
    exact Submodule.zero_mem _
  · intro h hh
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ h
    rw [LinearMap.mem_ker] at hh
    obtain ⟨x'', hx''1, hx''2⟩ := hI _ _ hK0 hK0Δ n x
    rw [hx''2, hDΔ.mk_eq_zero, hx''1] at hh
    obtain ⟨y, hy, hxy⟩ := (hE Δ C hΔ hC n _ (hD0.ext_cyc x)).1 hh
    have hy' : ∀ c : C, y c ∈ supp (link Δ {(c : V)}) ⊓ gradeC V n := by
      intro c
      have h1 := hy c
      simp only [cyc, Submodule.mem_inf] at h1
      exact Submodule.mem_inf.2 h1.1
    let r : (c : C) → LinearMap.ker (bd (link Δ {(c : V)}) n (n - 1)) :=
      fun c => ⟨res (link Δ {(c : V)}) n (y c), (hDL c).res_ker _ (hy c)⟩
    obtain ⟨X, hX1, hX2⟩ := hsum r
    refine LinearMap.mem_range.2 ⟨fun c => Submodule.Quotient.mk (r c), ?_⟩
    rw [hX2]
    have hXe : F1.Bridge.extZ (induced Δ Cᶜ) n X = ∑ c : C, y c := by
      rw [hX1]
      exact Finset.sum_congr rfl fun c _ => (hDL c).ext_res _ (hy' c)
    have h0 : (Submodule.Quotient.mk (x - X) : homology (induced Δ Cᶜ) n) = 0 := by
      rw [hD0.mk_eq_zero, Submodule.coe_sub, map_sub, hXe]
      exact hxy
    rw [Submodule.Quotient.mk_sub, sub_eq_zero] at h0
    exact h0.symm

end F5.HomBase
