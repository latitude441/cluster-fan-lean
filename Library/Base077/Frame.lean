/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base077.Basic
public import Library.Tools035.Main
public import Library.Tools040.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F77.Fr

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Frames

variable (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B)))

def to35 (fr : HXT50.FaceFrame Q w s) : HXT35.FaceFrame Q w s := ⟨fr.u, fr.f, fr.hf, fr.hsheet⟩

def of35 (fr : HXT35.FaceFrame Q w s) : HXT50.FaceFrame Q w s := ⟨fr.u, fr.f, fr.hf, fr.hsheet⟩

def to40 (fr : HXT50.FaceFrame Q w s) : HXT40.FaceFrame Q w s := ⟨fr.u, fr.f, fr.hf, fr.hsheet⟩

def to53 (fr : HXT50.FaceFrame Q w s) : HXT53.FaceFrame Q w s := ⟨fr.u, fr.f, fr.hf, fr.hsheet⟩

def to54 (fr : HXT50.FaceFrame Q w s) : HXT54.FaceFrame Q w s := ⟨fr.u, fr.f, fr.hf, fr.hsheet⟩

def of54 (fr : HXT54.FaceFrame Q w s) : HXT50.FaceFrame Q w s := ⟨fr.u, fr.f, fr.hf, fr.hsheet⟩

end Frames

end F77.Fr
