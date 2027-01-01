/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsTwo.P2c2pf

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P2FCS

open Finset F1 F16

/-- `Y_U`: the intersection of the fixed hyperplanes of the simple reflections `s_i`, `i ∉ U`. -/
noncomputable def YU {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (U : Finset B) :
    Submodule ℝ (B →₀ ℝ) :=
  ⨅ (i : B) (_ : i ∉ U), PRINTBR.fixSp cs (cs.simple i)

open Classical in
/-- **The face count by span** (Zaslavsky's count of the regions of the arrangement cut out on `Y`, with the faces of the
Coxeter complex that span `Y` counted by their type `U` and coset). -/
def HFACE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ), P2T1.IsMobius cs μ →
    ∀ (Y : Submodule ℝ (B →₀ ℝ)), P2T1.IsFlat cs Y →
      ∑ U : Finset B, (((Finset.univ.filter
          (fun u : W => (YU cs U).map (CoxeterSystem.geometricRepresentation cs u) = Y)).card : ℚ) /
            (P2T1.cardWX cs (YU cs U) : ℚ)) =
        ∑ᶠ (Z : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs Z ∧ Z ≤ Y), (|μ Y Z| : ℚ)

end P2FCS

namespace P2FSPL

/-- `β` is a root whose hyperplane `β^⊥` (the fixed hyperplane of its reflection) does not contain `Y`. -/
def CutsY {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (Y : Submodule ℝ (B →₀ ℝ))
    (β : B →₀ ℝ) : Prop :=
  β ∈ F16.roots cs ∧ ¬ ∀ y ∈ Y, F16.CoxeterMatrix.geometricForm M β y = 0

open Classical in
/-- The regions of the arrangement cut out on `Y`, each given by its sign vector: the sign functions on vectors realised by the
points `x ∈ Y` that lie on none of its hyperplanes (`β ↦ sign B(β, x)` on the roots that cut `Y`, `0` elsewhere). -/
def regionSigns {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (Y : Submodule ℝ (B →₀ ℝ)) :
    Set ((B →₀ ℝ) → SignType) :=
  {f | ∃ x ∈ Y, (∀ β, CutsY cs Y β → F16.CoxeterMatrix.geometricForm M β x ≠ 0) ∧
    ∀ β, f β = if CutsY cs Y β then SignType.sign (F16.CoxeterMatrix.geometricForm M β x) else 0}

/-- `reg(Y)`: the number of regions of the arrangement cut out on `Y`. -/
noncomputable def reg {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (Y : Submodule ℝ (B →₀ ℝ)) : ℕ :=
  (regionSigns cs Y).ncard

/-- Zaslavsky 1975, Theorem A, as printed in Wachs, Poset topology, Theorem 1.3.5 (1.3.1), for
the arrangement cut out on `Y`, whose intersection lattice is the interval of the flats inside `Y`): the number of regions is the
sum of `|μ(Y, Z)|` over the flats `Z` inside `Y`. -/
def HZASL : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ), P2T1.IsMobius cs μ →
    ∀ (Y : Submodule ℝ (B →₀ ℝ)), P2T1.IsFlat cs Y →
      (reg cs Y : ℚ) = ∑ᶠ (Z : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs Z ∧ Z ≤ Y), (|μ Y Z| : ℚ)

open Classical in
/-- Bourbaki, Lie Groups Ch. V Section 3, Humphreys 1.12-1.15: the faces of the Coxeter
complex that span the flat `Y` are the regions of the arrangement cut out on `Y`; they are the `u F_U` with `u Y_U = Y`, one for
each coset `u W_(Y_U)`, so their number `sum_U #{u : u Y_U = Y} / |W_(Y_U)|` is `reg(Y)`. -/
def HCOXFACE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W), ∀ (Y : Submodule ℝ (B →₀ ℝ)), P2T1.IsFlat cs Y →
      ∑ U : Finset B, (((Finset.univ.filter
          (fun u : W => (P2FCS.YU cs U).map (F16.CoxeterSystem.geometricRepresentation cs u) = Y)).card : ℚ) /
            (P2T1.cardWX cs (P2FCS.YU cs U) : ℚ)) = (reg cs Y : ℚ)

def UNIT_P2FSPL : Prop := HZASL → HCOXFACE → P2FCS.HFACE

end P2FSPL

theorem P2FSPL.unitProof_P2FSPL : P2FSPL.UNIT_P2FSPL := by
  intro hZ hC B W _ _ _ _ _ M cs μ hμ Y hY
  exact (hC B W M cs Y hY).trans (hZ B W M cs μ hμ Y hY)
