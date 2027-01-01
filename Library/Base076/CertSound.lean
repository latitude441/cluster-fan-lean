/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base076.Basic
public import Library.Tools013.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F76.CertSound

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

theorem fanCertSound_core (h36u : T36ExistsUniqueCone) (h36c : T36ExistsCone) (h37 : T37IsCompleteFanOfFanCert) :
    FanCertSound := by
  intro U _ _ ι _ E _ ρ Φ h
  exact h37 U ι E ρ Φ h (h36u U ι E ρ Φ h) (h36c U ι E ρ Φ h)
    (fun hGU => HXT13.coneOf_inter_of_global_unique hGU)

end F76.CertSound
