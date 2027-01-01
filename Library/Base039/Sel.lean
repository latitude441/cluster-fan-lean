/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base039.Basic
public import Library.Base039.Shared

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F39

namespace Sel

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

variable {V : Type*} [LinearOrder V]

/-- for a complex `K`, a face of `K[X]` is a face of `K` all of whose vertices (atoms) have a kind in `X`. -/
theorem mem_kindSel (K : Finset (Finset (AtomOf V))) (hK : IsComplex K) (T : V → V) (E : V → ℝ → Prop)
    (X : Set Kind) (s : Finset (AtomOf V)) :
    s ∈ kindSel K T E X ↔ s ∈ K ∧ ∀ a ∈ s, ∃ k ∈ X, HasKind T E a.val k := by
  rw [F39.Shared.mem_kindSel_iff]
  constructor
  · rintro ⟨hs, h⟩
    exact ⟨hs, fun a ha => (h a ha).2⟩
  · rintro ⟨hs, h⟩
    exact ⟨hs, fun a ha => ⟨F39.Shared.mem_verts_of_mem hK hs ha, h a ha⟩⟩

/-- `K[X] ⊆ K` (no hypothesis). -/
theorem kindSel_subset (K : Finset (Finset (AtomOf V))) (T : V → V) (E : V → ℝ → Prop) (X : Set Kind) :
    kindSel K T E X ⊆ K := by
  intro s hs
  exact ((F39.Shared.mem_kindSel_iff K T E X s).1 hs).1

/-- `K[X]` is a complex for every complex `K`. -/
theorem kindSel_isComplex (K : Finset (Finset (AtomOf V))) (hK : IsComplex K) (T : V → V)
    (E : V → ℝ → Prop) (X : Set Kind) : IsComplex (kindSel K T E X) := by
  refine ⟨?_, ?_⟩
  · rw [F39.Shared.mem_kindSel_iff]
    exact ⟨hK.1, fun a ha => by simp at ha⟩
  · intro s hs t hts
    rw [F39.Shared.mem_kindSel_iff] at hs ⊢
    exact ⟨hK.2 s hs.1 t hts, fun a ha => hs.2 a (hts ha)⟩

/-- the selection is monotone in the set of kinds, `X ⊆ X'` gives
`K[X] ⊆ K[X']` (no hypothesis). -/
theorem kindSel_mono (K : Finset (Finset (AtomOf V))) (T : V → V) (E : V → ℝ → Prop) {X X' : Set Kind}
    (h : X ⊆ X') : kindSel K T E X ⊆ kindSel K T E X' := by
  intro s hs
  rw [F39.Shared.mem_kindSel_iff] at hs ⊢
  refine ⟨hs.1, fun a ha => ⟨(hs.2 a ha).1, ?_⟩⟩
  obtain ⟨k, hk, hk'⟩ := (hs.2 a ha).2
  exact ⟨k, h hk, hk'⟩

/-- `Φ(∅) = P(K)` (no hypothesis: `lk_K(∅) = K`). -/
theorem phi_empty (K : Finset (Finset (AtomOf V))) (T : V → V) (E : V → ℝ → Prop) :
    Phi K T E ∅ = posPart K T E := by
  unfold F39.Phi F39.posPart
  rw [F39.Shared.link_empty]

/-- `depth(K) ≥ 0` (no hypothesis:
`P(K) ⊆ K`). -/
theorem depth_nonneg (K : Finset (Finset (AtomOf V))) (T : V → V) (E : V → ℝ → Prop) :
    0 ≤ depth K T E := by
  have h := F39.Shared.dim_mono (F39.Sel.kindSel_subset K T E {Kind.B, Kind.C})
  unfold F39.depth F39.posPart
  exact sub_nonneg.mpr h

end Exports

end Sel

end F39
