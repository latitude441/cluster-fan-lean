/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base077.Bridge
public import Library.Base077.FaceGlue
public import Library.Base077.Dim
public import Library.Base077.BridgeQ3
public import Library.Base077.Trace
public import Library.Base077.Opp
public import Library.Base077.Gd2
public import Library.Base077.Comp

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F77

open F1 F16 F18 HXT50 HXT39

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section CORE1

/--  Proof: -/
theorem t53_frameH_isCompl : T53_frameH_isCompl := by
  exact Br.t53_frameH_isCompl

theorem t53_comp_vanish_A : T53_comp_vanish_A := by
  exact Br.t53_comp_vanish_A

theorem t53_face_components : T53_face_components := by
  exact Br.t53_face_components

theorem t53_kept_comp : T53_kept_comp := by
  exact Br.t53_kept_comp

theorem t54_frame_gd2 : T54_frame_gd2 := by
  exact Br.t54_frame_gd2

theorem t54_frame_exact : T54_frame_exact := by
  exact Br.t54_frame_exact

/--  Glue:
`aNodes`, `frameT`, `.g`, `.H` agree by unfolding. -/
theorem frames_t40 (Q : CoxFactor) (w : Q.G) :
    (∀ s ∈ Kfw Q.cs Q.chi Refl.S w, ∀ fr : FaceFrame Q w s,
      ∀ x ∈ fr.H, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) x ∈ fr.H) ∧
    (∀ s ∈ Kfw Q.cs Q.chi Refl.S w, ∀ fr : FaceFrame Q w s,
      ∀ x ∈ fr.H, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s * fr.g) x = x) ∧
    (∀ s ∈ Kfw Q.cs Q.chi Refl.S w, ∀ fr : FaceFrame Q w s,
      ∀ x ∈ fr.H, F16.CoxeterSystem.geometricRepresentation Q.cs (fr.g * fr.g) x = x) ∧
    (∀ (s : Finset (AtomOf (CPFVtx Q.B))) (fr : FaceFrame Q w s),
      Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (fr.g * fr.g) - 1)) =
        Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w) - 1))) := by
  exact Glue.frames_t40 Q w

theorem frames_t35 :
    (∀ (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B)))
      (hs : s ∈ Kfw Q.cs Q.chi Refl.S w), Nonempty (FaceFrame Q w s)) ∧
    (∀ (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B)))
      (hs : s ∈ Kfw Q.cs Q.chi Refl.S w)
      (hkind : ∀ s ∈ atoms (cpf Q.cs Q.chi) (Tmap Q.chi Refl.S w),
        (s.card = 1 ∨ s.card = 2) ∧
          ∃! k : F39.Kind, F39.HasKind (Tmap Q.chi Refl.S w) (F39.eigW Q.cs w) s k)
      (fr : FaceFrame Q w s),
      Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) + 1) ⊓
          (F16.CoxeterMatrix.geometricForm Q.M).orthogonal fr.H : Submodule ℝ (Q.B →₀ ℝ)) + s.card =
        nCol Q.chi false) := by
  exact Glue.frames_t35

theorem dim_upper_rel {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
    (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) (w : W)
    (hGD2 : ∀ (Q : CoxFactor) (w : Q.G), FrameGD2 Q w)
    (hComp : ∀ (Q : CoxFactor) (w : Q.G), FrameComp Q w) :
    (dim (Kfw cs χ Refl.S w) + 1) + (dim (Kfw cs χ Refl.SR w) + 1) ≤
      (Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs (w * w) - 1)) : ℤ) := by
  exact DimL.dim_upper_rel cs hirr χ w hGD2 hComp

theorem hD_of_frames
    (hGD2 : ∀ (Q : CoxFactor) (w : Q.G), FrameGD2 Q w)
    (hComp : ∀ (Q : CoxFactor) (w : Q.G), FrameComp Q w) :
    ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M →
        ∀ (χ : Bicolouring cs) (w : W), F71.BothEig cs w → F71.DimLe cs χ w ((F71.eDim cs w : ℤ) - 1) := by
  exact DimL.hD_of_frames hGD2 hComp

end CORE1

section CORE2

theorem trace_frames (hmulti : MultiAFace) (Q : CoxFactor) (w : Q.G) :
    PathTr Q w ∧ TripTr Q w := by
  exact Tr.trace_frames hmulti Q w

/-- `c0` black;
the canonical diagram of `fixer H` is a subdiagram of the Coxeter diagram, the form being `σ`-invariant. -/
theorem opp_frames (hmulti : MultiAFace) (Q : CoxFactor) (w : Q.G)
    (hbr : BranchCol Q true) : OppTr Q w := by
  exact Op.opp_frames hmulti Q w hbr

theorem gd2_all (h52top : T52_nonreal_top_le) (h52bound : T52_orbit_bound) (hmulti : MultiAFace)
    (Q : CoxFactor) (w : Q.G) : FrameGD2 Q w := by
  exact G2.gd2_all h52top h52bound hmulti Q w

/--
Case 1, every node of degree `≥ 3` black:  Case
2, such a node white: -/
theorem frame_comp (h55sat : T55_sat_component) (h55int : T55_intrinsic_comp) (h56fix : T56_fix_conj)
    (h56comp : T56_conj_component) (h56conj : T56_frame_conj) (h56zero : T56_exact_zero)
    (h52top : T52_nonreal_top_le) (h52sum : T52_orbit_sum) (h52bound : T52_orbit_bound) (hmulti : MultiAFace)
    (hR1 : R1Tripod) (hR2 : R2Inner) (hR3 : R3Bipart) (Q : CoxFactor) (w : Q.G) : FrameComp Q w := by
  exact Cp.frame_comp h55sat h55int h56fix h56comp h56conj h56zero h52top h52sum h52bound hmulti
    hR1 hR2 hR3 Q w

/--  `hD_of_frames` with `gd2_all`, `frame_comp`. -/
theorem hD_multiA (h55sat : T55_sat_component) (h55int : T55_intrinsic_comp) (h56fix : T56_fix_conj)
    (h56comp : T56_conj_component) (h56conj : T56_frame_conj) (h56zero : T56_exact_zero)
    (h52top : T52_nonreal_top_le) (h52sum : T52_orbit_sum) (h52bound : T52_orbit_bound)
    (hmulti : MultiAFace) (hR1 : R1Tripod) (hR2 : R2Inner) (hR3 : R3Bipart) :
    ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M →
        ∀ (χ : Bicolouring cs) (w : W), F71.BothEig cs w → F71.DimLe cs χ w ((F71.eDim cs w : ℤ) - 1) := by
  exact hD_of_frames (fun Q w => gd2_all h52top h52bound hmulti Q w)
    (fun Q w => frame_comp h55sat h55int h56fix h56comp h56conj h56zero h52top h52sum h52bound hmulti
      hR1 hR2 hR3 Q w)

end CORE2

section Q3

theorem t52_nonreal_top_le : T52_nonreal_top_le := by
  exact Q3.t52_nonreal_top_le

theorem t52_orbit_sum : T52_orbit_sum := by
  exact Q3.t52_orbit_sum

theorem t52_orbit_bound : T52_orbit_bound := by
  exact Q3.t52_orbit_bound

theorem t55_intrinsic_comp : T55_intrinsic_comp := by
  exact Q3.t55_intrinsic_comp

theorem t55_sat_component : T55_sat_component := by
  exact Q3.t55_sat_component

theorem t56_fix_conj : T56_fix_conj := by
  exact Q3.t56_fix_conj

theorem t56_conj_component : T56_conj_component := by
  exact Q3.t56_conj_component

theorem t56_frame_conj : T56_frame_conj := by
  exact Q3.t56_frame_conj

theorem t56_exact_zero : T56_exact_zero := by
  exact Q3.t56_exact_zero

end Q3

section Q3Top

/-- it uses `hD_multiA`; -/
theorem hD_multiA_inproj (hmulti : MultiAFace) (hR1 : R1Tripod) (hR2 : R2Inner) (hR3 : R3Bipart) :
    ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M →
        ∀ (χ : Bicolouring cs) (w : W), F71.BothEig cs w → F71.DimLe cs χ w ((F71.eDim cs w : ℤ) - 1) := by
  exact hD_multiA t55_sat_component t55_intrinsic_comp t56_fix_conj t56_conj_component t56_frame_conj t56_exact_zero
    t52_nonreal_top_le t52_orbit_sum t52_orbit_bound hmulti hR1 hR2 hR3

end Q3Top

end F77
