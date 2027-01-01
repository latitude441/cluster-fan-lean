/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base031.Main
public import Mathlib.LinearAlgebra.Finsupp.Supported

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F31

attribute [local instance high] Finset.decidableDforallFinset

open F1

section OPT

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- s in S'). Then -1 is an eigenvalue of u'"; for
finite irreducible `W`, every bicolouring `χ` with `h = χ.order` odd and every `u` whose fixed space
`ker (σ(u) - 1)` has dimension one, `σ(u)` has an eigenvector of eigenvalue `-1`. no hypothesis here. -/
theorem oddEig [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hodd : Odd χ.order) (u : W)
    (hfix : Module.finrank ℝ
      (LinearMap.ker (CoxeterSystem.geometricRepresentation cs u - LinearMap.id)) = 1) :
    ∃ v : B →₀ ℝ, v ≠ 0 ∧ CoxeterSystem.geometricRepresentation cs u v = -v := by
  by_contra hcon
  push Not at hcon
  have hneg : ∀ v, CoxeterSystem.geometricRepresentation cs u v = -v → v = 0 := by
    intro v hv
    by_contra hv0
    exact hcon v hv0 hv
  have hev := (Glue.par_isometry cs hirr χ (CoxeterSystem.geometricRepresentation cs u)
    (fun a b => RootGlue.geometricForm_geometricRepresentation cs u a b) hfix hneg).2.1
  exact (Nat.not_even_iff_odd.mpr hodd) hev

/-- Proof: `compat x z` = the labels of `x` and `z` are compatible; `P_A = range tA`,
`P_B = range tB` (the types that occur); `Γ_F` = the type pairs `(a, b)` such that every type-`a` A vertex and every
type-`b` B vertex have incompatible labels; ∃ b ∈ P_B, (a, b) ∈ Γ_F}`; `T_A^G = tA '' M_A`. Statement: (Labels determined by types are the
special case `compat x z = compat' (tA x) (tB z)`.) -/
theorem sigT {UA UB PA PB : Type*} (tA : UA → PA) (tB : UB → PB) (compat good : UA → UB → Prop)
    (hgood : ∀ x z, good x z → compat x z) :
    {a | a ∈ Set.range tA ∧ ∃ b ∈ Set.range tB,
        (a, b) ∈ {p : PA × PB | ∀ x z, tA x = p.1 → tB z = p.2 → ¬ compat x z}} ⊆
      tA '' {x | ∃ z, ¬ good x z} := by
  intro a ha
  obtain ⟨⟨x, rfl⟩, b, ⟨z, rfl⟩, hab⟩ := ha
  simp only [Set.mem_ofPred_eq] at hab
  exact ⟨x, ⟨z, fun hg => hab x z rfl rfl (hgood x z hg)⟩, rfl⟩

/--
Phi n span(Delta_J) = Phi_J"; for finite `W` and every `J ⊆ B`, the roots
in the span of the simple roots `α_j`, `j ∈ J`, are exactly the `σ(u) α_j`, `u ∈ W_J`, `j ∈ J`. -/
theorem parSub [Finite W] (cs : CoxeterSystem M W) (J : Set B) :
    {β | β ∈ roots cs ∧ β ∈ Submodule.span ℝ (simpleRoot '' J)} =
      {β | ∃ u ∈ parabolic cs J, ∃ j ∈ J,
        CoxeterSystem.geometricRepresentation cs u (simpleRoot j) = β} := by
  refine Eq.trans ?_ (Glue.supp_a cs J)
  ext β
  simp only [Set.mem_ofPred_eq]
  have hspan : Submodule.span ℝ (simpleRoot '' J) = Finsupp.supported ℝ ℝ J :=
    (Finsupp.supported_eq_span_single ℝ J).symm
  rw [hspan, Finsupp.mem_supported']
  constructor
  · rintro ⟨hr, hs⟩
    exact ⟨hr, fun i hi => Classical.byContradiction fun hJ => hi (hs i hJ)⟩
  · rintro ⟨hr, hs⟩
    exact ⟨hr, fun i hJ => Classical.byContradiction fun hi => hJ (hs i hi)⟩

end OPT

end F31
