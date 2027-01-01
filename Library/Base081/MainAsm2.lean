/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base081.Basic
public import Library.Base081.AsmG2
public import Library.Base081.MultiA
public import Library.Base081.R1In
public import Library.Base081.R23In

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F81.MainAsm2

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-- the final glue).  Proof: -/
theorem mainTheorem_asm2 (hORG : F79.OrGAll) (hFZF : F79.FlipSignAll)
    (hT77 : F79.HX77) (hT79 : F79.HX79)
    (hT91 : F78.HX91) (hT92 : F78.HX92) (hT93 : F78.HX93) (hT94 : F78.HX94) (hT95 : F78.HX95)
    (hT96 : F78.HX96) (hT97 : F78.HX97)
    (hT84 : HX84) (hT85 : HX85) (hT86 : HX86) (hT87 : HX87) (hT88 : HX88) (hT89 : HX89)
    (hT103 : HX103) (hT104 : HX104) (hT105 : HX105) (hT106 : HX106) (hT107 : HX107) (hT108 : HX108)
    (hT120 : HX120) (hT121 : HX121) (hT122 : HX122) (hT123 : HX123) (hT124 : HX124)
    (hF78 : HXF78) (hF79 : HXF79) (hF80 : HXF80) :
    MainTheorem := by
  exact F81.AsmG2.mainTheorem_asm_g2 hORG hFZF F81.MultiA.multiAFace_in F81.R1In.r1Tripod_in
    F81.R23In.r2Inner_in F81.R23In.r3Bipart_in hT77 hT79 hT91 hT92 hT93 hT94 hT95 hT96 hT97 hT84 hT85 hT86 hT87
    hT88 hT89 hT103 hT104 hT105 hT106 hT107 hT108 hT120 hT121 hT122 hT123 hT124 hF78 hF79 hF80

end F81.MainAsm2
