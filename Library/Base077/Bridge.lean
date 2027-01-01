/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base077.Frame

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F77

open F1 F16 F18 HXT50 HXT39

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace Br

/--  Proof: -/
theorem t53_frameH_isCompl : T53_frameH_isCompl := by
  exact fun Q w s fr => HXT53.frameH_isCompl Q w s (Fr.to53 Q w s fr)

theorem t53_comp_vanish_A : T53_comp_vanish_A := by
  exact fun Q w s fr b hb => HXT53.comp_vanish_A Q w s (Fr.to53 Q w s fr) b hb

theorem t53_face_components : T53_face_components := by
  exact fun Q w s fr htH hz => HXT53.face_components Q w s (Fr.to53 Q w s fr) htH hz

theorem t53_kept_comp : T53_kept_comp := by
  exact fun Q w s fr htH hz C hC hk => HXT53.kept_comp Q w s (Fr.to53 Q w s fr) htH hz C hC hk

theorem t54_frame_gd2 : T54_frame_gd2 := by
  intro Q w h40keep h40tg h40sq h40e h53compl h53comp h53kept h52top h52bound h19pair h19sup h19inv h38even h39nr
    hpath htrip s hs fr
  exact HXT54.frame_gd2 Q w
    (fun s hs fr => h40keep s hs (Fr.of54 Q w s fr))
    (fun s hs fr => h40tg s hs (Fr.of54 Q w s fr))
    (fun s hs fr => h40sq s hs (Fr.of54 Q w s fr))
    (fun s fr => h40e s (Fr.of54 Q w s fr))
    (fun s fr => h53compl s (Fr.of54 Q w s fr))
    (fun s fr htH hz => h53comp s (Fr.of54 Q w s fr) htH hz)
    (fun s fr htH hz C hC hk => h53kept s (Fr.of54 Q w s fr) htH hz C hC hk)
    h52top h52bound h19pair h19sup h19inv h38even h39nr
    (fun s hs fr C hC hCt hdeg => hpath s hs (Fr.of54 Q w s fr) C hC hCt hdeg)
    (fun s hs fr C hC hCt => htrip s hs (Fr.of54 Q w s fr) C hC hCt)
    s hs (Fr.to54 Q w s fr)

theorem t54_frame_exact : T54_frame_exact := by
  intro Q w h40keep h40tg h40sq h40e h53compl h53comp h53kept h52top h52bound h19pair h19sup h19inv h38even h39nr
    hpath hopp s hs fr
  exact HXT54.frame_exact Q w
    (fun s hs fr => h40keep s hs (Fr.of54 Q w s fr))
    (fun s hs fr => h40tg s hs (Fr.of54 Q w s fr))
    (fun s hs fr => h40sq s hs (Fr.of54 Q w s fr))
    (fun s fr => h40e s (Fr.of54 Q w s fr))
    (fun s fr => h53compl s (Fr.of54 Q w s fr))
    (fun s fr htH hz => h53comp s (Fr.of54 Q w s fr) htH hz)
    (fun s fr htH hz C hC hk => h53kept s (Fr.of54 Q w s fr) htH hz C hC hk)
    h52top h52bound h19pair h19sup h19inv h38even h39nr
    (fun s hs fr C hC hCt hdeg => hpath s hs (Fr.of54 Q w s fr) C hC hCt hdeg)
    (fun s hs fr C hC hCt htri => hopp s hs (Fr.of54 Q w s fr) C hC hCt htri)
    s hs (Fr.to54 Q w s fr)

end Br

end F77
