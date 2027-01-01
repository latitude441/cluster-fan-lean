/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base076.Main
public import Library.Base076.CertSound
public import Library.Base076.Flag
public import Library.Base076.OneSheet

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F76

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Statements

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

end Statements

-- (the lemma `xi_of_checksAll` belongs here)

theorem fanCertSound (h36u : T36ExistsUniqueCone) (h36c : T36ExistsCone) (h37 : T37IsCompleteFanOfFanCert) :
    FanCertSound := by
  exact F76.CertSound.fanCertSound_core h36u h36c h37

theorem coxFlag : CoxFlag := by
  exact F76.Flag.coxFlag

/-- then every ridge lies in exactly two facets. -/
theorem xiClosed_of_oneSheet {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k)
    (hU1 : XiOneSheet cs χ ω k) : XiClosed cs χ ω k := by
  exact F76.OneSheet.xiClosed_of_oneSheet cs hM χ ω hω k hk hU1

end F76
