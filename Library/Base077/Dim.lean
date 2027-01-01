/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base077.FaceGlue
public import Library.Tools002.Main
public import Library.Tools005.Main
public import Library.Tools034.Main
public import Library.Base071.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F77

open F1 F16 F18 HXT50 HXT39

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace DimL

theorem dim_upper_rel {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
    (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) (w : W)
    (hGD2 : ∀ (Q : CoxFactor) (w : Q.G), FrameGD2 Q w)
    (hComp : ∀ (Q : CoxFactor) (w : Q.G), FrameComp Q w) :
    (dim (Kfw cs χ Refl.S w) + 1) + (dim (Kfw cs χ Refl.SR w) + 1) ≤
      (Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs (w * w) - 1)) : ℤ) := by
  exact HXT50.dim_upper cs hirr χ w hGD2 hComp (fun Q F w => HXT34.atom_kind_Kfw Q F w) Glue.frames_t35.1
    Glue.frames_t35.2 (fun χ w hE h1 h2 h3 h4 hsw => HXT5.dim_upper_of_bounds cs hirr χ w hE h1 h2 h3 h4 hsw)
    (fun χ w => HXT5.swap_simpIso cs hirr χ w) (HXT2.finrank_fix_sq cs) (HXT2.eplus_add_eminus_mod_two cs)

theorem hD_of_frames
    (hGD2 : ∀ (Q : CoxFactor) (w : Q.G), FrameGD2 Q w)
    (hComp : ∀ (Q : CoxFactor) (w : Q.G), FrameComp Q w) :
    ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M →
        ∀ (χ : Bicolouring cs) (w : W), F71.BothEig cs w → F71.DimLe cs χ w ((F71.eDim cs w : ℤ) - 1) := by
  exact fun B W _ _ M _ _ cs hirr χ w _ =>
    F71.dimLe_of_fixSq cs χ w (HXT2.finrank_fix_sq cs w) (dim_upper_rel cs hirr χ w hGD2 hComp)

end DimL

end F77
