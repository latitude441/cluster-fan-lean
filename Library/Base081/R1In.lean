/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base081.Basic
public import Library.Base077.Main
public import Library.Tools100.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F81.R1In

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

theorem r1Tripod_in : F77.R1Tripod := by
  have h56fix : HXT100.T56_fix_conj := by
    intro B W _ M cs x y
    exact F77.t56_fix_conj cs x y
  have h56comp : HXT100.T56_conj_component := by
    intro B W _ M _ _ _ cs x U C hC
    exact F77.t56_conj_component cs x U C hC
  have hR1 : HXT100.R1Tripod := HXT100.r1Tripod h56fix h56comp
    (fun Q w s hs fr => (F77.frames_t40 Q w).1 s hs ⟨fr.u, fr.f, fr.hf, fr.hsheet⟩)
    (fun Q w s hs fr => (F77.frames_t40 Q w).2.2.1 s hs ⟨fr.u, fr.f, fr.hf, fr.hsheet⟩)
  intro Q w s hs fr C0 hsat s' hs' fr' x hx
  exact hR1 Q w s hs ⟨fr.u, fr.f, fr.hf, fr.hsheet⟩ C0 hsat s' hs' ⟨fr'.u, fr'.f, fr'.hf, fr'.hsheet⟩ x hx

end F81.R1In
