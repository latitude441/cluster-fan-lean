/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base076.StarFork
public import Library.Base076.FanCertXi
public import Library.Base076.CertSound

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F76.Checks

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Statements

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem xi_of_checks (h36u : T36ExistsUniqueCone) (h36c : T36ExistsCone) (h37 : T37IsCompleteFanOfFanCert)
    (hFlag : CoxFlag) [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hC0 : XiClosed cs χ ω k) (hC1 : XiUnfolded cs χ ω k) (hC3 : XiPointed cs χ ω k)
    (hST : XiRealStar cs χ ω k) (hRP : XiRealPairs cs χ ω k) :
    XIAt cs χ ω k := by
  obtain ⟨h⟩ := F76.FanCertXi.xi_fanCert hFlag cs χ ω hω k hC0 hC1 hC3 hST hRP
  exact F76.CertSound.fanCertSound_core h36u h36c h37 _ _ _ _ _ h

end Statements

theorem xi_of_checksAll (h36u : T36ExistsUniqueCone) (h36c : T36ExistsCone) (h37 : T37IsCompleteFanOfFanCert)
    (hFlag : CoxFlag) (hX : XiChecks) : XI := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk
  obtain ⟨h0, h1, h3, hS, hR, hrp⟩ := hX B W M cs hM χ ω hω k hk
  exact xi_of_checks h36u h36c h37 hFlag cs χ ω hω k h0 h1 h3
    (F76.StarFork.xiRealStar_of_star cs χ ω k hS hR) hrp

end F76.Checks
