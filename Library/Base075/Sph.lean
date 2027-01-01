/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base075.Basic
public import Library.Base002.Main
public import Library.Base016.Main
public import Library.Base016.Glue
public import Library.Base037.Glue
public import Library.Tools022.Main
public import Library.Tools028.Main
public import Library.Tools029.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F75

namespace Sph

open F1 F2 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- for any diagram automorphism `d` and any `u`,
`Sg = O_{coxAct u d}(Σ(W))` is a `ℤ`-homology sphere of dimension `dim Fix(σ(u) ∘ d) - 1`, given `FanSphere`.  The
record's statement of `fixedFan_isHomologySphere`, token for token, with the hypothesis `hS : FanSphere` first. -/
theorem fixedFan_of_fanSphere (hS : FanSphere) {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) [LinearOrder (CoxVertex cs)] (u : W) (d : Equiv.Perm B)
    (hd : ∀ i j, M (d i) (d j) = M i j) :
    IsHomologySphere (orbitC (coxeterComplex cs) (coxAct cs u d hd))
      ((Module.finrank ℝ (LinearMap.ker
        ((CoxeterSystem.geometricRepresentation cs u).comp (Finsupp.lmapDomain ℝ ℝ d) - LinearMap.id)) : ℤ) - 1) := by

  obtain ⟨ω, hω⟩ := F37.Glue.exists_isFundamentalWeights cs
  have hω28 : HXT28.IsFundamentalWeights M ω := hω
  have hω29 : HXT29.IsFundamentalWeights M ω := hω

  have hF : HXT22.IsCompleteFan (⊤ : Submodule ℝ (B →₀ ℝ)) (HXT28.coxRay cs ω) (coxeterComplex cs) :=
    HXT28.coxeterFan_isCompleteFan cs ω hω28

  have hρ : ∀ c ∈ coxeterComplex cs, ∀ a ∈ c,
      HXT28.coxRay cs ω (Equiv.ofBijective (HXT29.coxAct cs u d hd) (HXT29.coxAct_bijective cs u d hd) a) =
        ((CoxeterSystem.geometricRepresentation cs u).comp (Finsupp.lmapDomain ℝ ℝ d))
          (HXT28.coxRay cs ω a) := by
    intro c _ a _
    rw [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Equiv.ofBijective_apply]
    exact HXT29.coxAct_ray cs u d hd ω hω29 a

  have hΦ : ∀ c ∈ coxeterComplex cs,
      c.image (Equiv.ofBijective (HXT29.coxAct cs u d hd) (HXT29.coxAct_bijective cs u d hd)) ∈
        coxeterComplex cs := by
    intro c hc
    exact HXT29.coxAct_face cs u d hd c hc

  have hS22 : HXT22.FanSphere := hS
  have key := HXT22.isHomologySphere_trace hS22 hF
    ((CoxeterSystem.geometricRepresentation cs u).comp (Finsupp.lmapDomain ℝ ℝ d))
    (Equiv.ofBijective (HXT29.coxAct cs u d hd) (HXT29.coxAct_bijective cs u d hd)) hρ hΦ
  -- (7) `fixIn ⊤ σ = ⊤ ⊓ ker (σ - 1) = ker (σ - id)` (`top_inf_eq`; `1 = LinearMap.id` by `rfl`); then `⇑π` is

  have hfix : HXT22.fixIn (⊤ : Submodule ℝ (B →₀ ℝ))
      ((CoxeterSystem.geometricRepresentation cs u).comp (Finsupp.lmapDomain ℝ ℝ d)) =
      LinearMap.ker ((CoxeterSystem.geometricRepresentation cs u).comp (Finsupp.lmapDomain ℝ ℝ d) -
        LinearMap.id) :=
    top_inf_eq _
  rw [hfix] at key
  exact key

end Sph

end F75
