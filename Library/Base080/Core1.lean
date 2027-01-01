/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base071.Main
public import Library.Base074.Main
public import Library.Base075.Main
public import Library.Tools032.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F80.Core1

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

theorem ridgeColourEq : F75.RidgeColourEq := by
  intro B W _ _ _ _ M cs χ ω hω K g hg d hd hdK hmap hneg hfix ta tb hta htb y hy ha hb hab
  exact HXT32.ridge_colour_eq cs χ ω hω K g hg d hd hdK hmap hneg hfix ta tb hta htb y hy ha hb hab

theorem edge_all :
    ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M →
        ∀ (χ : Bicolouring cs) (F : Refl) (w : W), ¬ F71.BothEig cs w → IsCM (Kfw cs χ F w) := by
  intro B W _ _ M _ _ cs hirr χ F w h
  exact F75.edge_isCM ridgeColourEq cs hirr χ F w h

theorem mainTheorem_of_sph_dim
    (hS : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M →
        ∀ (χ : Bicolouring cs) (w : W), F71.BothEig cs w → F71.SphAt cs χ w ((F71.eDim cs w : ℤ) - 1))
    (hD : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M →
        ∀ (χ : Bicolouring cs) (w : W), F71.BothEig cs w → F71.DimLe cs χ w ((F71.eDim cs w : ℤ) - 1)) :
    MainTheorem := by
  exact F71.mainTheorem_of_sph hS hD edge_all

theorem mainTheorem_of_xi_dim (hXI : F74.XI) (hDec : F74.DecorationExists) (hU1 : F74.U1E) (hSym : F74.XiSym)
    (hD : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M →
        ∀ (χ : Bicolouring cs) (w : W), F71.BothEig cs w → F71.DimLe cs χ w ((F71.eDim cs w : ℤ) - 1)) :
    MainTheorem := by
  exact F74.mainTheorem_of_xi_named hXI hDec hU1 hSym hD edge_all

end F80.Core1
