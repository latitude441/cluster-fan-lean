/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base081.Basic
public import Library.Base081.Core1
public import Library.Base081.AsmG2
public import Library.Base081.MultiA
public import Library.Base081.R1In
public import Library.Base081.R23In
public import Library.Base081.MainAsm2

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F81

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section CORE1

/-- Ceballos-Labbé-Stump Thm 2.2 for
`c` bipartite: for every finite irreducible `(W, χ)` and every cluster `C`, the letters of `Q = ρ_0 ρ_1 ⋯ ρ_(h+1)` kept
by `C` form a reduced word of `w₀`.
`IsIrreducible` is needed: -/
theorem clusterIsFacet_all (hT84 : HX84) (hT85 : HX85) (hT86 : HX86) (hT87 : HX87) (hT89 : HX89)
    (hT103 : HX103) (hT104 : HX104) (hT105 : HX105) (hT106 : HX106) (hT107 : HX107) (hT108 : HX108)
    (hT120 : HX120) (hT121 : HX121) (hT122 : HX122) (hT123 : HX123) (hT124 : HX124) :
    ClusterIsFacetAll := by
  exact F81.Core1.clusterIsFacet_all hT84 hT85 hT86 hT87 hT89 hT103 hT104 hT105 hT106 hT107 hT108 hT120 hT121 hT122
      hT123 hT124

/-- for a cluster `C`, a window `[j, k)` with `2 ≤ k - j ≤ h`, `k ≤ h + 2`, `tp` of the colour of `j`
and the Euler form `B(α_tp, ρ_j ⋯ ρ_(k-1) ω_tq) = 0`: `B(ω_tp, τ_j ⋯ τ_(k-1) ω_tq) = B(ω_tp, ρ_j ⋯ ρ_(k-1) ω_tq)`.
Proof: -/
theorem windowEuler_all (hT84 : HX84) (hT85 : HX85) (hT86 : HX86) (hT87 : HX87) (hT88 : HX88) (hT89 : HX89)
    (hT103 : HX103) (hT104 : HX104) (hT105 : HX105) (hT106 : HX106) (hT107 : HX107) (hT108 : HX108)
    (hT120 : HX120) (hT121 : HX121) (hT122 : HX122) (hT123 : HX123) (hT124 : HX124) :
    WindowEulerAll := by
  exact F81.Core1.windowEuler_all hT84 hT85 hT86 hT87 hT88 hT89 hT103 hT104 hT105 hT106 hT107 hT108 hT120 hT121 hT122
      hT123 hT124

/--  Proof: -/
theorem g2MiddleAll_rel (hT84 : HX84) (hT85 : HX85) (hT86 : HX86) (hT87 : HX87) (hT88 : HX88) (hT89 : HX89)
    (hT103 : HX103) (hT104 : HX104) (hT105 : HX105) (hT106 : HX106) (hT107 : HX107) (hT108 : HX108)
    (hT120 : HX120) (hT121 : HX121) (hT122 : HX122) (hT123 : HX123) (hT124 : HX124) :
    F78.G2MiddleAll := by
  exact F81.Core1.g2MiddleAll_rel hT84 hT85 hT86 hT87 hT88 hT89 hT103 hT104 hT105 hT106 hT107 hT108 hT120 hT121 hT122
      hT123 hT124

end CORE1

section CORE2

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
  exact F81.AsmG2.mainTheorem_asm_g2 hORG hFZF hmulti hR1 hR2 hR3 hT77 hT79 hT91 hT92 hT93 hT94 hT95 hT96 hT97 hT84
      hT85 hT86 hT87 hT88 hT89 hT103 hT104 hT105 hT106 hT107 hT108 hT120 hT121 hT122 hT123 hT124 hF78 hF79 hF80

theorem multiAFace_in : F77.MultiAFace := by
  exact F81.MultiA.multiAFace_in

theorem r1Tripod_in : F77.R1Tripod := by
  exact F81.R1In.r1Tripod_in

theorem r2Inner_in : F77.R2Inner := by
  exact F81.R23In.r2Inner_in

/-- in the Comparator queue. -/
theorem r3Bipart_in : F77.R3Bipart := by
  exact F81.R23In.r3Bipart_in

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
  exact F81.MainAsm2.mainTheorem_asm2 hORG hFZF hT77 hT79 hT91 hT92 hT93 hT94 hT95 hT96 hT97 hT84 hT85 hT86 hT87 hT88
      hT89 hT103 hT104 hT105 hT106 hT107 hT108 hT120 hT121 hT122 hT123 hT124 hF78 hF79 hF80

end CORE2

end F81
