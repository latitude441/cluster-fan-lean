/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base084.Basic
public import Library.Base084.Plugs
public import Library.Base084.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F84

open F1 F16

theorem go_plugs : F82.GoPlugs := by
  exact F84.Plugs.go_plugs

theorem ec_plug : F82.HX198 := by
  exact F84.Plugs.ec_plug

theorem f83_plugs : F83.F83Plugs := by
  exact F84.Plugs.f83_plugs

theorem route_plugs : F83.HX206 ∧ F83.HX207 := by
  exact F84.Plugs.route_plugs

theorem t65_inputs : F83.T65_elapsed_mem ∧ F83.T65_window_support_sine_pos ∧ F83.T65Inputs := by
  exact F84.Plugs.t65_inputs

theorem clusterSpansAll : F83.ClusterSpansAll := by
  exact F84.Plugs.clusterSpansAll

theorem windowRangeU3_holds : F83.WindowRangeU3 := by
  exact F84.Plugs.windowRangeU3_holds

theorem mainTheorem_close0 (hND : F82.NondegCosAllU3) (hT81 : F82.HX81) : MainTheorem := by
  exact F84.Glue.mainTheorem_close0 hND hT81

theorem nondegCosAllU3_of_open0 (hOpen : F83.NondegCosOpenClasses) (hDet : F83.DetU3All) (hW3 : F83.WindowRangeU3) :
    F83.NondegCosAllU3 := by
  exact F84.Glue.nondegCosAllU3_of_open0 hOpen hDet hW3

theorem goDetAll_of_middle (hMID : F78.G2MiddleAll) : F83.GoDetAll := by
  exact F84.Glue.goDetAll_of_middle hMID

theorem detU3All_of_middle (hMID : F78.G2MiddleAll) : F83.DetU3All := by
  exact F84.Glue.detU3All_of_middle hMID

theorem nondegCosAllU3_of_classes (hOpen : F83.NondegCosOpenClasses) (hMID : F78.G2MiddleAll) :
    F82.NondegCosAllU3 := by
  exact F84.Glue.nondegCosAllU3_of_classes hOpen hMID

theorem flipSignAll_holds : F79.FlipSignAll := by
  exact F84.Glue.flipSignAll_holds

theorem orGAll_of_classes (hOpen : F83.NondegCosOpenClasses) (hMID : F78.G2MiddleAll) : F79.OrGAll := by
  exact F84.Glue.orGAll_of_classes hOpen hMID

theorem mainTheorem_of_classes (hOpen : F83.NondegCosOpenClasses) (hT81 : F82.HX81) : MainTheorem := by
  exact F84.Glue.mainTheorem_of_classes hOpen hT81

theorem mainTheorem_of_openClasses_rel (hOpen : F83.NondegCosOpenClasses) (hMID : F78.G2MiddleAll)
    (hmulti : F77.MultiAFace) (hR1 : F77.R1Tripod) (hR2 : F77.R2Inner) (hR3 : F77.R3Bipart) : MainTheorem := by
  exact F84.Glue.mainTheorem_of_openClasses_rel hOpen hMID hmulti hR1 hR2 hR3

end F84
