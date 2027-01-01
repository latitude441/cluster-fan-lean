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

namespace LinkSel

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

variable {V : Type*} [LinearOrder V]

/-- for a complex `K` and a face `σ` of `K[X]`, `lk_{K[X]}(σ) = (lk_K σ)[X]`. -/
theorem link_kindSel (K : Finset (Finset (AtomOf V))) (hK : IsComplex K) (T : V → V) (E : V → ℝ → Prop)
    (X : Set Kind) (σ : Finset (AtomOf V)) (hσ : σ ∈ kindSel K T E X) :
    link (kindSel K T E X) σ = kindSel (link K σ) T E X := by
  have hσ' := (F39.Shared.mem_kindSel_iff K T E X σ).1 hσ
  ext t
  rw [F39.Shared.mem_link, F39.Shared.mem_kindSel_iff, F39.Shared.mem_kindSel_iff,
    F39.Shared.mem_kindSel_iff, F39.Shared.mem_link]
  constructor
  · rintro ⟨⟨htK, ht⟩, hdisj, ⟨huK, -⟩⟩
    refine ⟨⟨htK, hdisj, huK⟩, fun a ha => ⟨?_, (ht a ha).2⟩⟩
    rw [F39.Shared.mem_verts_iff, F39.Shared.mem_link]
    refine ⟨hK.2 t htK {a} (Finset.singleton_subset_iff.2 ha), ?_, ?_⟩
    · exact Finset.disjoint_of_subset_left (Finset.singleton_subset_iff.2 ha) hdisj
    · exact hK.2 _ huK _ (Finset.union_subset_union (Finset.singleton_subset_iff.2 ha) (Finset.Subset.refl σ))
  · rintro ⟨⟨htK, hdisj, huK⟩, ht⟩
    have hverts : ∀ a ∈ t, a ∈ verts K := fun a ha => F39.Shared.mem_verts_of_mem hK htK ha
    refine ⟨⟨htK, fun a ha => ⟨hverts a ha, (ht a ha).2⟩⟩, hdisj, huK, ?_⟩
    intro a ha
    rcases Finset.mem_union.1 ha with ha | ha
    · exact ⟨hverts a ha, (ht a ha).2⟩
    · exact hσ'.2 a ha

end Exports

end LinkSel

end F39
