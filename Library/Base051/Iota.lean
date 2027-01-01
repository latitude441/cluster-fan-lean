/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base051.Basic
public import Library.Base044.MainOpt
public import Library.Base047.Main
public import Library.Base047.MainOpt
public import Library.Base020.Main
public import Library.Base020.Glue
public import Library.Base016.Main
public import Library.Base018.Main
public import Library.Base009.Main
public import Library.Base009.Glue
public import Library.Base008.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F51

namespace Iota

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `-σ(w₀)` maps `Φ_{≥-1}` into itself, is an involution, and sends `-α_i` to `-α_{ι i}`. -/
theorem negLongest [Fintype B] [Finite W] (cs : CoxeterSystem M W) :
    (∀ a ∈ aPos cs, -(F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) a) ∈ aPos cs) ∧
      (∀ a : B →₀ ℝ, -(F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ)
        (-(F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) a))) = a) ∧
      ∀ i : B, -(F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (-simpleRoot i)) =
        -simpleRoot (F16.opp cs Set.univ i) := by
  refine ⟨fun a ha => ?_, fun a => ?_, fun i => ?_⟩
  · rcases (F16.mem_aPos cs a).1 ha with hpos | ⟨i, rfl⟩
    · have hR : (fun β => F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) β) ''
          F16.positiveRoots cs = {β | β ∈ F16.roots cs ∧ ∀ i, β i ≤ 0} :=
        (F20.Glue.longest_roots_univ cs).1
      have hmem : F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) a ∈
          {β | β ∈ F16.roots cs ∧ ∀ i, β i ≤ 0} := by
        rw [← hR]
        exact ⟨a, hpos, rfl⟩
      refine (F16.mem_aPos cs _).2 (Or.inl ⟨(F16.Glue.neg_mem_roots_iff cs _).2 hmem.1, fun j => ?_⟩)
      rw [Finsupp.neg_apply]
      exact neg_nonneg.mpr (hmem.2 j)
    · have h : F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) =
          -simpleRoot (F16.opp cs Set.univ i) := F20.Glue.longest_simpleRoot cs i
      rw [map_neg, neg_neg, h]
      exact F47.Shared.neg_simpleRoot_mem_aPos' cs _
  · have h0 : F16.longest cs Set.univ * F16.longest cs Set.univ = 1 := F20.Glue.longest_mul_self cs
    rw [map_neg, neg_neg, ← F16.Glue.geometricRepresentation_mul_apply, h0,
      F16.Glue.geometricRepresentation_one_apply]
  · rw [map_neg, neg_neg]
    exact F20.Glue.longest_simpleRoot cs i

/-- `h` is even iff `ι` preserves the
colours; for odd `h`, `ι` reverses every colour. -/
theorem opp_colour [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) :
    (Even χ.order ↔ ∀ i, χ.colour (F16.opp cs Set.univ i) = χ.colour i) ∧
      (Odd χ.order → ∀ i, χ.colour (F16.opp cs Set.univ i) = !χ.colour i) := by
  have h := F20.path_COR cs hirr (F20.Glue.ofF16 χ)
  refine ⟨h.2.1, fun hodd i => ?_⟩
  have hne : χ.colour (F16.opp cs Set.univ i) ≠ χ.colour i := h.2.2.2 hodd i
  revert hne
  cases χ.colour (F16.opp cs Set.univ i) <;> cases χ.colour i <;> simp

/-- `ι ι = id`,
`M (ι i) (ι j) = M i j`, and `w₀ s_i w₀ = s_{ι i}`. -/
theorem opp_spec [Finite W] (cs : CoxeterSystem M W) :
    (∀ i, F16.opp cs Set.univ (F16.opp cs Set.univ i) = i) ∧
      (∀ i j, M (F16.opp cs Set.univ i) (F16.opp cs Set.univ j) = M i j) ∧
      ∀ i, F16.longest cs Set.univ * cs.simple i * F16.longest cs Set.univ = cs.simple (F16.opp cs Set.univ i) := by
  obtain ⟨h1, h2, h3⟩ := F20.Glue.opp_univ_spec cs
  exact ⟨fun i => h1 i, h3, h2⟩

end Exports

end Iota

end F51
