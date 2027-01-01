/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base078.Basic
public import Library.Tools036.Main
public import Library.Tools037.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F78.FanPlug

open F1 F16 F74 F76
open HXT41 (levIdx kDec)
open HXT61 (chainU chainV labelY GramLabel IsFlip FlipConnected ClusterSpans LabelsAdjacent LabelsOfCluster
  RidgeReflection LabelUnique)
open HXT63 (ClusterPairwise BaseAdjacent)
open HXT64 (ClusterPure)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Transport

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι]

/-- Auxiliary statement. -/
def toT36 {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)} (h : F76.FanCert E ρ Φ) : HXT36.FanCert E ρ Φ :=
  ⟨h.complex, h.card_eq, h.indep, h.mem, h.closed, h.sep, h.p, h.p_mem, h.p_generic, h.cover⟩

/-- Auxiliary statement. -/
def toT37 {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)} (h : F76.FanCert E ρ Φ) : HXT37.FanCert E ρ Φ :=
  ⟨h.complex, h.card_eq, h.indep, h.mem, h.closed, h.sep, h.p, h.p_mem, h.p_generic, h.cover⟩

end Transport

section Glue

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- the certificate transported field for field. -/
theorem fanCert_plug : T36ExistsUniqueCone ∧ T36ExistsCone ∧ T37IsCompleteFanOfFanCert := by
  refine ⟨?_, ?_, ?_⟩
  · intro U _ _ ι _ E _ ρ Φ h
    exact HXT36.existsUnique_cone (toT36 h)
  · intro U _ _ ι _ E _ ρ Φ h
    exact HXT36.exists_cone (toT36 h)
  · intro U _ _ ι _ E _ ρ Φ h hN1 hcov hCI
    exact HXT37.isCompleteFan_of_fanCert (toT37 h) hN1 hcov hCI

end Glue

end F78.FanPlug
