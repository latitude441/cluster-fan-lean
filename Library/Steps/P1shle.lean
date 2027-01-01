/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.Shend

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

universe u

namespace P1SHLE

open F1 SHL

/-- An order of the facets of a pure complex is a shelling iff the faces that each facet adds have a least element. -/
def UNIT_P1SHLE.{v} : Prop :=
  ∀ (V : Type v) [LinearOrder V] (K : Finset (Finset V)) (N : ℕ) (Fc : ℕ → Finset V),
    IsComplex K →
    (∀ S, S ∈ K ↔ ∃ i < N, S ⊆ Fc i) →
    (∀ i < N, ((Fc i).card : ℤ) = dim K + 1) →
    (∀ i j, i < j → j < N → Fc i ≠ Fc j) →
    (IsShelling K N Fc ↔
      ∀ j < N, ∃ τ, τ ⊆ Fc j ∧ (∀ i < j, ¬ τ ⊆ Fc i) ∧
        ∀ S, S ⊆ Fc j → (∀ i < j, ¬ S ⊆ Fc i) → τ ⊆ S)

end P1SHLE

namespace HXP1SHLEAux

open F1 SHL

/-- In a shelling, the faces that `Fc j` adds have a least element: the restriction face, the vertices `x` of `Fc j` with
`Fc j` minus `x` inside an earlier facet. -/
theorem forward {V : Type*} [LinearOrder V] {K : Finset (Finset V)} {N : ℕ} {Fc : ℕ → Finset V}
    (h : IsShelling K N Fc) {j : ℕ} (hj : j < N) :
    ∃ τ, τ ⊆ Fc j ∧ (∀ i < j, ¬ τ ⊆ Fc i) ∧ ∀ S, S ⊆ Fc j → (∀ i < j, ¬ S ⊆ Fc i) → τ ⊆ S := by
  classical
  let τ := (Fc j).filter (fun x => ∃ k < j, (Fc j).erase x ⊆ Fc k)
  have key : ∀ t, t ⊆ Fc j → τ ⊆ t → ∀ i < j, ¬ t ⊆ Fc i := by
    intro t ht hτ i hi hti
    obtain ⟨_, k, hk, hijk, x, hx, he⟩ := h.2.2.2 i j hi hj
    have hxr : x ∈ τ := Finset.mem_filter.mpr ⟨hx, k, hk, by rw [← he]; exact Finset.inter_subset_left⟩
    have hxt := hτ hxr
    have hmem : x ∈ Fc k ∩ Fc j :=
      Finset.mem_inter.mpr ⟨hijk (Finset.mem_inter.mpr ⟨hti hxt, ht hxt⟩), hx⟩
    exact Finset.notMem_erase x (Fc j) (he ▸ hmem)
  refine ⟨τ, Finset.filter_subset _ _, key τ (Finset.filter_subset _ _) Finset.Subset.rfl, ?_⟩
  intro S hS hnew x hx
  obtain ⟨_, k, hk, he⟩ := Finset.mem_filter.mp hx
  by_contra hxS
  exact hnew k hk (fun y hy => he (Finset.mem_erase.mpr ⟨fun e => hxS (e ▸ hy), hS hy⟩))

/-- If the faces that each facet adds have a least element, the listing is a shelling. -/
theorem backward {V : Type*} [LinearOrder V] {K : Finset (Finset V)} {N : ℕ} {Fc : ℕ → Finset V}
    (hK : IsComplex K) (hcov : ∀ S, S ∈ K ↔ ∃ i < N, S ⊆ Fc i)
    (hcard : ∀ i < N, ((Fc i).card : ℤ) = dim K + 1)
    (hdist : ∀ i j, i < j → j < N → Fc i ≠ Fc j)
    (hl : ∀ j < N, ∃ τ, τ ⊆ Fc j ∧ (∀ i < j, ¬ τ ⊆ Fc i) ∧
        ∀ S, S ⊆ Fc j → (∀ i < j, ¬ S ⊆ Fc i) → τ ⊆ S) :
    IsShelling K N Fc := by
  classical
  obtain ⟨a, ha, _⟩ := (hcov ∅).1 hK.1
  refine ⟨by omega, hcov, hcard, ?_⟩
  intro i j hij hj
  refine ⟨hdist i j hij hj, ?_⟩
  obtain ⟨τ, hτ, hτnew, hleast⟩ := hl j hj
  have up : ∀ S, τ ⊆ S → ∀ k < j, ¬ S ⊆ Fc k := fun S hS k hk hSk => hτnew k hk (hS.trans hSk)
  have fresh : ∀ k < j, ¬ Fc j ⊆ Fc k := up (Fc j) hτ
  have miss : ¬ τ ⊆ Fc i ∩ Fc j := fun h => up _ h i hij Finset.inter_subset_left
  obtain ⟨x, hx, hxs⟩ := Finset.not_subset.mp miss
  have hxj := hτ hx
  have he := Finset.erase_subset x (Fc j)
  have old : ∃ k < j, (Fc j).erase x ⊆ Fc k := by
    by_contra! hn
    exact Finset.notMem_erase x (Fc j) (hleast _ he hn hx)
  obtain ⟨k, hk, hsub⟩ := old
  have hxk : x ∉ Fc k := fun h => fresh k hk (by
    rw [← Finset.insert_erase hxj]
    exact Finset.insert_subset h hsub)
  refine ⟨k, hk, ?_, x, hxj, ?_⟩
  · intro y hy
    exact hsub (Finset.mem_erase.mpr ⟨fun h => hxs (h ▸ hy), Finset.inter_subset_right hy⟩)
  · ext y
    rw [Finset.mem_inter, Finset.mem_erase]
    exact ⟨fun h => ⟨fun e => hxk (e ▸ h.1), h.2⟩,
      fun h => ⟨hsub (Finset.mem_erase.mpr h), h.2⟩⟩

end HXP1SHLEAux

theorem P1SHLE.unitProof_P1SHLE : P1SHLE.UNIT_P1SHLE.{u} := by
  intro V _ K N Fc hK hcov hcard hdist
  exact ⟨fun h j hj => HXP1SHLEAux.forward h hj, HXP1SHLEAux.backward hK hcov hcard hdist⟩
