/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base067.Basic
public import Library.Base016.Main
public import Library.Base016.MainOpt
public import Library.Base044.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F67.Fix

open F1 F16 F18 F65

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- FIX (a): the Coxeter element `c = c_b c_w` of a factor moves every vertex of `CPF(Q)` (`σ(c)` has no nonzero
fixed vector: `v.pt = σ(u) x_a ≠ 0` as `a ≠ 0`). -/
theorem act_cox_ne (Q : CoxFactor) (v : CPFVtx Q.B) (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    act Q.cs (Q.chi.prod true * Q.chi.prod false) v ≠ v := by
  intro h
  -- a vertex: `v.root ∈ Φ_{≥-1}` and `v.pt = σ(u) x_{v.root}`
  obtain ⟨hroot, u, hu⟩ := (F44.Vert.mem_verts_cpf Q.cs Q.chi v).1 hv

  have hpt : F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod true * Q.chi.prod false) v.pt = v.pt :=
    congrArg CPFVtx.pt h
  have h0 : v.pt = 0 := F16.Glue.lemma0_fix Q.cs Q.chi v.pt hpt
  -- hence `x_{v.root} = σ(u⁻¹) v.pt = 0`
  have hx0 : xv Q.chi v.root = 0 := by
    have h1 : F16.CoxeterSystem.geometricRepresentation Q.cs u (xv Q.chi v.root) = 0 := by
      rw [← hu, h0]
    have h2 := congrArg (F16.CoxeterSystem.geometricRepresentation Q.cs u⁻¹) h1
    rwa [Representation.inv_self_apply, map_zero] at h2
  -- hence `v.root = x - σ(c) x = 0` (`x = x_{v.root}`), against `v.root` being a root
  have ha0 : v.root = 0 := by
    have h3 := F44.Bridge.xv_sub Q.cs Q.chi v.root
    rw [hx0, map_zero, sub_zero] at h3
    exact h3.symm
  exact F16.Glue.root_ne_zero Q.cs (F44.Vert.mem_roots_of_mem_aPos Q.cs hroot) ha0

/-- FIX (b): some simple reflection of the factor moves `v` (else every element fixes `v`:
`CoxeterSystem.simple_induction`, contradicting FIX (a)). -/
theorem exists_simple_act_ne (Q : CoxFactor) (v : CPFVtx Q.B) (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    ∃ i : Q.B, act Q.cs (Q.cs.simple i) v ≠ v := by
  by_contra hcon0
  have hcon : ∀ i : Q.B, act Q.cs (Q.cs.simple i) v = v := fun i => by
    by_contra hi
    exact hcon0 ⟨i, hi⟩
  -- every element of the factor fixes `v` (the simple reflections generate it)
  have hall : ∀ w : Q.G, act Q.cs w v = v := by
    intro w
    refine Q.cs.simple_induction (p := fun w => act Q.cs w v = v) w hcon ?_ ?_
    · show CPFVtx.mk v.root (F16.CoxeterSystem.geometricRepresentation Q.cs 1 v.pt) = v
      rw [map_one, Module.End.one_apply]
    · intro w w' (hw : act Q.cs w v = v) (hw' : act Q.cs w' v = v)
      have hmul : act Q.cs (w * w') v = act Q.cs w (act Q.cs w' v) := by
        show CPFVtx.mk v.root (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w') v.pt) =
          CPFVtx.mk v.root (F16.CoxeterSystem.geometricRepresentation Q.cs w
            (F16.CoxeterSystem.geometricRepresentation Q.cs w' v.pt))
        rw [map_mul, Module.End.mul_apply]
      show act Q.cs (w * w') v = v
      rw [hmul, hw', hw]
  exact act_cox_ne Q v hv (hall _)

end F67.Fix
