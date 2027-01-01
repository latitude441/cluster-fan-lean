/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base081.Basic
public import Library.Base081.Core1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F81.AsmG2

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-- the final glue. -/
theorem mainTheorem_asm_g2 (hORG : F79.OrGAll) (hFZF : F79.FlipSignAll)
    (hmulti : F77.MultiAFace) (hR1 : F77.R1Tripod) (hR2 : F77.R2Inner) (hR3 : F77.R3Bipart)
    (hT77 : F79.HX77) (hT79 : F79.HX79)
    (hT91 : F78.HX91) (hT92 : F78.HX92) (hT93 : F78.HX93) (hT94 : F78.HX94) (hT95 : F78.HX95)
    (hT96 : F78.HX96) (hT97 : F78.HX97)
    (hT84 : HX84) (hT85 : HX85) (hT86 : HX86) (hT87 : HX87) (hT88 : HX88) (hT89 : HX89)
    (hT103 : HX103) (hT104 : HX104) (hT105 : HX105) (hT106 : HX106) (hT107 : HX107) (hT108 : HX108)
    (hT120 : HX120) (hT121 : HX121) (hT122 : HX122) (hT123 : HX123) (hT124 : HX124)
    (hF78 : HXF78) (hF79 : HXF79) (hF80 : HXF80) :
    MainTheorem := by
  exact hF80 hORG hFZF (F81.Core1.g2MiddleAll_rel hT84 hT85 hT86 hT87 hT88 hT89 hT103 hT104 hT105 hT106
    hT107 hT108 hT120 hT121 hT122 hT123 hT124) hmulti hR1 hR2 hR3 hT77 hT79 hT91 hT92 hT93 hT94 hT95 hT96 hT97
    hF78 hF79

end F81.AsmG2
