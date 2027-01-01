/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base061.Basic
public import Library.Base061.LinkTr
public import Library.Base061.VLink
public import Library.Base061.MLink
public import Library.Base016.Main
public import Library.Base018.Main
public import Library.Base018.MainOpt
public import Library.Base043.Main
public import Library.Base053.Shared

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F61

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace FLink

/-- an element of `W` fixing a vertex `v` carries the vertices of `lk(v)` to vertices of `lk(v)`. -/
theorem act_verts_link (Q : CoxFactor) (v : CPFVtx Q.B) (w : Q.G) (hwv : act Q.cs w v = v) (x : CPFVtx Q.B)
    (hx : x ∈ verts (link (cpf Q.cs Q.chi) {v})) : act Q.cs w x ∈ verts (link (cpf Q.cs Q.chi) {v}) := by
  rw [OptApi.mem_verts_iff_singleton, F1.Sphere.mem_link] at hx ⊢
  obtain ⟨hx1, hx2, hx3⟩ := hx
  refine ⟨?_, ?_, ?_⟩
  · have h := F16.act_mem_cpf Q.cs Q.chi _ hx1 w
    rwa [Finset.image_singleton] at h
  · rw [Finset.disjoint_singleton_left, Finset.mem_singleton]
    intro h
    rw [Finset.disjoint_singleton_left, Finset.mem_singleton] at hx2
    apply hx2
    have h2 : act Q.cs w x = act Q.cs w v := by rw [h, hwv]
    have h3 := congrArg (act Q.cs w⁻¹) h2
    rwa [OptApi.act_inv_act, OptApi.act_inv_act] at h3
  · have h := F16.act_mem_cpf Q.cs Q.chi _ hx3 w
    rwa [Finset.image_union, Finset.image_singleton, Finset.image_singleton, hwv] at h

/-- the tuple of ones gives `1`. -/
theorem pelt_one {B W : Type} [Group W] (pres : ParaPres B W) : pelt pres (fun _ => 1) = 1 := by
  simp [pelt]

end FLink

end F61
