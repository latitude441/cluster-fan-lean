/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base073.Basic
public import Library.Base073.Defs
public import Library.Base073.Witness
public import Library.Base073.Fix
public import Library.Base073.Dom
public import Library.Base073.Supp
public import Library.Base073.Canon
public import Library.Base073.All3

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F73

open F1 F16

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- membership is "fixes `U` pointwise". -/
theorem mem_fixer (cs : CoxeterSystem M W) (U : Submodule ℝ (B →₀ ℝ)) (g : W) :
    g ∈ fixer cs U ↔ ∀ x ∈ U, F16.CoxeterSystem.geometricRepresentation cs g x = x := by
  exact Defs.mem_fixer cs U g

/-- the roots of the whole group are all the roots. -/
theorem rootsIn_top (cs : CoxeterSystem M W) : rootsIn cs ⊤ = roots cs := by
  exact Defs.rootsIn_top cs

/-- for finite `W` the canonical simple roots of `W`
itself are exactly the simple roots (the ambient simple system). -/
theorem canonSimple_top [Fintype B] [Finite W] (cs : CoxeterSystem M W) :
    canonSimple cs ⊤ = Set.range (simpleRoot : B → B →₀ ℝ) := by
  exact Defs.canonSimple_top cs

end Defs

section CORE1

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- Thus W_x=W_U ... conjugate W_U to a standard parabolic. Its roots are exactly ambient roots perpendicular to U:
a root reflection fixes U iff its root is perpendicular to U"; for finite `W` and every
subspace `U`, the pointwise fixer `W_U` is a conjugate `x W_K x⁻¹` of a standard parabolic subgroup, and a root reflection `s_b`
lies in `W_U` iff `b` is orthogonal to `U`. -/
theorem fixer_conj_parabolic [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (U : Submodule ℝ (B →₀ ℝ)) :
    (∃ (x : W) (K : Set B), fixer cs U = (parabolic cs K).map (MulAut.conj x).toMonoidHom) ∧
      ∀ b ∈ roots cs, (rootRefl cs b ∈ fixer cs U ↔
        ∀ y ∈ U, F16.CoxeterMatrix.geometricForm M b y = 0) := by
  exact Fix.fixer_conj_parabolic cs U

/-- The root span
is then U^perp, because an intersection of reflecting hyperplanes has orthogonal complement the span of their normals"; for finite `W`, every `a ∈ W` and `U = Fix(a)`: the common fixed space of `W_U` is `U`, and the
roots of `W_U` span `U^⊥`. -/
theorem fixer_rootspan [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (a : W) :
    (∀ y, (∀ g ∈ fixer cs (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs a - 1)),
        F16.CoxeterSystem.geometricRepresentation cs g y = y) ↔
      y ∈ LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs a - 1)) ∧
    Submodule.span ℝ (rootsIn cs (fixer cs (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs a - 1)))) =
      LinearMap.BilinForm.orthogonal (F16.CoxeterMatrix.geometricForm M)
        (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs a - 1)) := by
  exact Fix.fixer_rootspan cs a

/-- Such generators fix every y_i, so W_y is their common fixer"; for finite
`W` and a finite family `ys` of dominant vectors (`B(α_i, y) ≥ 0`), `g` fixes every `y ∈ ys` iff `g` lies in the standard
parabolic subgroup of the common zero walls. -/
theorem common_dominant_fixer [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (ys : Finset (B →₀ ℝ))
    (hdom : ∀ y ∈ ys, ∀ i, 0 ≤ F16.CoxeterMatrix.geometricForm M (simpleRoot i) y) (g : W) :
    (∀ y ∈ ys, F16.CoxeterSystem.geometricRepresentation cs g y = y) ↔
      g ∈ parabolic cs {i | ∀ y ∈ ys, F16.CoxeterMatrix.geometricForm M (simpleRoot i) y = 0} := by
  exact Dom.common_dominant_fixer cs ys hdom g

/-- for finite `W`, a root `b` is supported on `J` iff its
reflection lies in the standard parabolic subgroup `W_J`. -/
theorem root_support_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (J : Set B) (b : B →₀ ℝ)
    (hb : b ∈ roots cs) :
    (∀ i, i ∉ J → b i = 0) ↔ b ∈ rootsIn cs (parabolic cs J) := by
  exact Supp.root_support_iff cs J b hb

/-- its coefficient ray is extremal in the ambient positive cone"; for
finite `W` and every subgroup `P`, a simple root that is a root of `P` is a canonical simple root of `P`. -/
theorem simple_mem_canonSimple [Finite W] (cs : CoxeterSystem M W) (P : Subgroup W) (i : B)
    (hi : simpleRoot i ∈ rootsIn cs P) :
    simpleRoot i ∈ canonSimple cs P := by
  exact Supp.simple_mem_canonSimple cs P i hi

/-- roots of two different root components of `P` are orthogonal. -/
theorem rootComponent_orth (cs : CoxeterSystem M W) (P : Subgroup W) (C C' : Set (B →₀ ℝ))
    (hC : IsRootComponent cs P C) (hC' : IsRootComponent cs P C') (hne : C ≠ C')
    (b c : B →₀ ℝ) (hb : b ∈ C) (hc : c ∈ C') :
    F16.CoxeterMatrix.geometricForm M b c = 0 := by
  exact Supp.rootComponent_orth cs P C C' hC hC' hne b c hb hc

/-- for finite `W`, the support
`{i : b i ≠ 0}` of a root `b` induces a connected subgraph of the Coxeter graph. -/
theorem root_support_connected [Fintype B] [Finite W] (cs : CoxeterSystem M W) (b : B →₀ ℝ) (hb : b ∈ roots cs) :
    ((coxeterGraph M).induce {i | b i ≠ 0}).Connected := by
  exact Supp.root_support_connected cs b hb

end CORE1

section CORE2

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- Chamber transitivity inside the parabolic ... transports a simple system to this canonical one.
Therefore its canonical diagram is isomorphic to the appropriate standard subdiagram"; for finite `W` and every subspace `U` there are `x`, `K` with `W_U = x W_K x⁻¹` and canonical simple roots of `W_U`
exactly `σ(x) α_k`, `k ∈ K`. -/
theorem canon_simple_conj [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (U : Submodule ℝ (B →₀ ℝ)) :
    ∃ (x : W) (K : Set B), fixer cs U = (parabolic cs K).map (MulAut.conj x).toMonoidHom ∧
      canonSimple cs (fixer cs U) =
        (⇑(F16.CoxeterSystem.geometricRepresentation cs x)) '' (simpleRoot '' K) := by
  exact Canon.canon_simple_conj cs U

/-- for finite `W`, an element of
`W_U` that maps every ambient-positive root of `W_U` to a positive root is `1`. -/
theorem inner_pos_preserving_trivial [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (U : Submodule ℝ (B →₀ ℝ)) (g : W) (hg : g ∈ fixer cs U)
    (hpos : ∀ b ∈ rootsIn cs (fixer cs U), b ∈ positiveRoots cs →
      F16.CoxeterSystem.geometricRepresentation cs g b ∈ positiveRoots cs) :
    g = 1 := by
  exact Canon.inner_pos_preserving_trivial cs U g hg hpos

/-- Every root ... therefore has integer coefficients"; for finite `W` and a node set `J` on which every two distinct nodes have `m_ij ∈ {2, 3}`, every
root supported on `J` has integer coefficients. -/
theorem all3_integral [Fintype B] [Finite W] (cs : CoxeterSystem M W) (J : Set B)
    (h3 : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → M i j = 2 ∨ M i j = 3)
    (b : B →₀ ℝ) (hb : b ∈ roots cs) (hsupp : ∀ i, i ∉ J → b i = 0) (i : B) :
    ∃ n : ℤ, b i = n := by
  exact All3.all3_integral cs J h3 b hb hsupp i

/-- Norm2 then forces precisely one upward step1 and one downward step1: a positive root is an
interval of ones"; for finite `W` and an all-3 path `p 0 - p 1 - ... - p (m-1)` (`m = 3` on
consecutive nodes, `m = 2` on the others), a positive root supported on the path is `1` on an interval and `0` elsewhere. -/
theorem all3_path_interval [Fintype B] [Finite W] (cs : CoxeterSystem M W) (m : ℕ) (p : Fin m → B)
    (hp : Function.Injective p)
    (hadj : ∀ k l : Fin m, k.val + 1 = l.val → M (p k) (p l) = 3)
    (hfar : ∀ k l : Fin m, k.val + 1 < l.val → M (p k) (p l) = 2)
    (b : B →₀ ℝ) (hb : b ∈ positiveRoots cs) (hsupp : ∀ i, i ∉ Set.range p → b i = 0) :
    ∃ s t : ℕ, s ≤ t ∧ t < m ∧ ∀ k : Fin m, b (p k) = if s ≤ k.val ∧ k.val ≤ t then 1 else 0 := by
  exact All3.all3_path_interval cs m p hp hadj hfar b hb hsupp

end CORE2

section Witness

/-- `s₀` fixes `Fix(s₀)` pointwise and `s₁` does
not. -/
theorem wit_fixer_A2 :
    (CoxeterMatrix.A 2).toCoxeterSystem.simple 0 ∈ fixer (CoxeterMatrix.A 2).toCoxeterSystem
        (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation (CoxeterMatrix.A 2).toCoxeterSystem
          ((CoxeterMatrix.A 2).toCoxeterSystem.simple 0) - 1)) ∧
      (CoxeterMatrix.A 2).toCoxeterSystem.simple 1 ∉ fixer (CoxeterMatrix.A 2).toCoxeterSystem
        (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation (CoxeterMatrix.A 2).toCoxeterSystem
          ((CoxeterMatrix.A 2).toCoxeterSystem.simple 0) - 1)) := by
  exact Witness.wit_fixer_A2

/-- the canonical simple roots of `W` are `α₀`, `α₁`
(not `α₀ + α₁`, a positive root of `W`). -/
theorem wit_canonSimple_A2 :
    simpleRoot 0 ∈ canonSimple (CoxeterMatrix.A 2).toCoxeterSystem ⊤ ∧
      simpleRoot 0 + simpleRoot 1 ∈ rootsIn (CoxeterMatrix.A 2).toCoxeterSystem ⊤ ∧
      simpleRoot 0 + simpleRoot 1 ∈ positiveRoots (CoxeterMatrix.A 2).toCoxeterSystem ∧
      simpleRoot 0 + simpleRoot 1 ∉ canonSimple (CoxeterMatrix.A 2).toCoxeterSystem ⊤ := by
  exact Witness.wit_canonSimple_A2

/-- `{α₀, -α₀}` and `{α₁, -α₁}`
are two different root components of `W`. -/
theorem wit_rootComponent_A1A1 :
    IsRootComponent (CoxeterMatrix.I 0).toCoxeterSystem ⊤ {simpleRoot 0, -simpleRoot 0} ∧
      IsRootComponent (CoxeterMatrix.I 0).toCoxeterSystem ⊤ {simpleRoot 1, -simpleRoot 1} ∧
      ({simpleRoot 0, -simpleRoot 0} : Set (Fin 2 →₀ ℝ)) ≠ {simpleRoot 1, -simpleRoot 1} := by
  exact Witness.wit_rootComponent_A1A1

end Witness

end F73
