/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base084.Plugs
public import Library.Base078.Main
public import Library.Base079.Main
public import Library.Base080.MainOpt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F84.Glue

open F1 F16

theorem goBundles :
    F82.FRWFAll ∧ F82.HX192 ∧ F82.HX193 ∧ F82.HX194 ∧ F82.HX195 ∧ F82.HX196 ∧ F82.HX115 ∧ F82.HX197 :=
  F84.Plugs.go_plugs

theorem mainTheorem_close0 (hND : F82.NondegCosAllU3) (hT81 : F82.HX81) : MainTheorem := by
  obtain ⟨hFRWF, h192, h193, h194, h195, h196, h115, h197⟩ := goBundles
  exact F82.mainTheorem_close hND F84.Plugs.ec_plug hT81 hFRWF h192 h193 h194 h195 h196 h115 h197

theorem nondegCosAllU3_of_open0 (hOpen : F83.NondegCosOpenClasses) (hDet : F83.DetU3All) (hW3 : F83.WindowRangeU3) :
    F83.NondegCosAllU3 := by
  have hP := F84.Plugs.f83_plugs
  unfold F83.F83Plugs at hP
  obtain ⟨h141, h145, h199, h200, h202, h203, h204⟩ := hP
  exact F83.nondegCosAllU3_of_open hOpen hDet hW3 h141 h145 h199 h200 h202 h203 h204

theorem goDetAll_of_middle (hMID : F78.G2MiddleAll) : F83.GoDetAll := by
  obtain ⟨hFRWF, h192, h193, h194, h195, h196, -, -⟩ := goBundles
  unfold F82.HX192 at h192
  unfold F82.HX193 at h193
  unfold F82.HX196 at h196
  obtain ⟨t192g, t192s, t192c⟩ := h192
  obtain ⟨t193d, -, t193o⟩ := h193
  obtain ⟨t196d, -⟩ := h196
  have t194 : F82.T194SCG := h194
  have t195 : F82.T195Mut := h195
  have hEC : F82.EulerCompatAll := F84.Plugs.ec_plug
  have hG2 : F82.GramLabelAll := F82.gramLabelAll_of_middle hMID
  intro B W _ _ M _ _ cs hM χ
  obtain ⟨hLP, hBELT, hWRAP, hSP, hLW⟩ := F82.projAll_holds B W M cs hM χ
  obtain ⟨hFR, hXV, hLO, hCF, hWF, hWE⟩ := hFRWF B W M cs hM χ
  have hEC1 := hEC B W M cs hM χ
  have hG21 := hG2 B W M cs hM χ
  have hPG := t192g B W M cs χ hBELT hWRAP hLP
  have hSG := t192s B W M cs hM χ hEC1 hBELT hWRAP hFR hWF hCF hLO hLP
  have hCL := t192c B W M cs hM χ hEC1 hBELT hWRAP hFR hWF hCF hLO hLP
  have hOS := t193o B W M cs hM χ hCL hFR hXV hWF hCF hLO hLP
  have hFD := t193d B W M cs hM χ hSG hPG hWF hLO hLP
  have hSCG := t194 B W M cs hM χ hWF hCF hLO hLP hSP hLW hOS hPG hG21
  have hMUT := t195 B W M cs hM χ hSG hPG hWF hCF hLO hLP hWE hSP
  exact t196d B W M cs hM χ hSCG hOS hMUT hFD hPG hWE hSP

theorem detU3All_of_middle (hMID : F78.G2MiddleAll) : F83.DetU3All := by
  exact F84.Plugs.route_plugs.2 (goDetAll_of_middle hMID) F84.Plugs.clusterSpansAll

theorem nondegCosAllU3_of_classes (hOpen : F83.NondegCosOpenClasses) (hMID : F78.G2MiddleAll) :
    F82.NondegCosAllU3 := by
  exact nondegCosAllU3_of_open0 hOpen (detU3All_of_middle hMID) F84.Plugs.windowRangeU3_holds

theorem flipSignAll_holds : F79.FlipSignAll := by
  obtain ⟨hFRWF, h192, h193, -, -, -, -, h197⟩ := goBundles
  exact F82.flipSignAll_rel F84.Plugs.ec_plug hFRWF h192 h193 h197

theorem orGAll_of_classes (hOpen : F83.NondegCosOpenClasses) (hMID : F78.G2MiddleAll) : F79.OrGAll := by
  obtain ⟨hFRWF, h192, h193, h194, h195, h196, h115, h197⟩ := goBundles
  exact F82.orGAll_rel (nondegCosAllU3_of_classes hOpen hMID) F84.Plugs.ec_plug hMID hFRWF
    h192 h193 h194 h195 h196 h115 h197

theorem mainTheorem_of_classes (hOpen : F83.NondegCosOpenClasses) (hT81 : F82.HX81) : MainTheorem := by
  have h81 : F82.F81_mainTheorem_asm2 ∧ F78.G2MiddleAll := hT81
  exact mainTheorem_close0 (nondegCosAllU3_of_classes hOpen h81.2) hT81

theorem mainTheorem_of_openClasses_rel (hOpen : F83.NondegCosOpenClasses) (hMID : F78.G2MiddleAll)
    (hmulti : F77.MultiAFace) (hR1 : F77.R1Tripod) (hR2 : F77.R2Inner) (hR3 : F77.R3Bipart) : MainTheorem := by
  exact F80.mainTheorem_open (orGAll_of_classes hOpen hMID) flipSignAll_holds hMID hmulti hR1 hR2 hR3
    F78.mainTheorem_sph F79.xiUnfoldedAll_rel

end F84.Glue
