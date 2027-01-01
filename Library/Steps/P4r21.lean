/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.StepsL3s.Endt
public import Library.Steps.P4dimb
public import Library.Steps.P4l32w

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4R21

open Finset F1 F16 F18 HXT486 HXRF RSIDE DIMC RHOP

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `r_J(w) = |J| - p(w) + eps_J b(w)`: `|J|` the size of the colour class that goes with `F`, `p(w)` half the number of
non-real eigenvalues, `eps_J = 1` if the Coxeter graph has a branch node in `J` and `-1` if not, `b(w)` the parabolic
outer-action obstruction. -/
noncomputable def rJ (Q : CoxFactor) (F : Refl) (w : Q.G) : ℤ :=
  sizeJ Q F - ((nonreal Q w / 2 : ℕ) : ℤ) + P4DIMB.epsJ Q F * (P4L32U.bP Q w : ℤ)

/-- **Theorem 2.1 of the earlier paper on fixed complexes and reflection traces**, whole. -/
def UNIT_P4R21 : Prop :=
  ∀ (Q : CoxFactor) (F : Refl) (w : Q.G),
    -- K(F, w) is pure and shellable, hence Cohen-Macaulay over the integers
    IsPure (Kfw Q.cs Q.chi F w) ∧ SHL.Shellable (Kfw Q.cs Q.chi F w) ∧ IsCM (Kfw Q.cs Q.chi F w) ∧
    -- its facets have r_J(w) vertices, and dim K(F, w) = r_J(w) - 1
    (∀ s ∈ facets (Kfw Q.cs Q.chi F w), (s.card : ℤ) = rJ Q F w) ∧
    dim (Kfw Q.cs Q.chi F w) = rJ Q F w - 1

end P4R21

namespace HXP4R21Aux

open Finset F1 F16 F18 HXT486 HXRF RSIDE DIMC RHOP

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

private theorem bw_eq (Q : CoxFactor) (w : Q.G) : bw Q w = P4L32U.bP Q w := by
  obtain ⟨h1, h2⟩ := (P4L32W.unitProof_P4L32W Q w).2.2.1
  have h3 : P4L32U.bP Q w = 0 ∨ P4L32U.bP Q w = 1 := by
    unfold P4L32U.bP
    split_ifs <;> simp
  omega

private theorem pure_of_shellable {V : Type*} [LinearOrder V] (K : Finset (Finset V)) (h : SHL.Shellable K) :
    IsPure K := by
  obtain ⟨N, Fc, -, h2, h3, -⟩ := h
  intro s hs
  obtain ⟨hsK, hmax⟩ := Finset.mem_filter.mp hs
  obtain ⟨i, hi, hsi⟩ := (h2 s).mp hsK
  have he : s = Fc i := hmax (Fc i) ((h2 _).mpr ⟨i, hi, Finset.Subset.rfl⟩) hsi
  have hc := h3 i hi
  rw [he]
  omega

theorem main : P4R21.UNIT_P4R21 := by
  intro Q F w
  have hsh : SHL.Shellable (F16.Kfw Q.cs Q.chi F w) := ENDT.unitProof_ENDT.1 _ _ Q.M Q.cs Q.irr Q.chi F w
  have hcm : F1.IsCM (F16.Kfw Q.cs Q.chi F w) := ENDT.unitProof_ENDT.2 _ _ Q.M Q.cs Q.irr Q.chi F w
  have hpure := pure_of_shellable _ hsh
  have hdim : F1.dim (F16.Kfw Q.cs Q.chi F w) = P4R21.rJ Q F w - 1 := by
    have h := (P4DIMB.unitProof_P4DIMB Q F w).1
    rw [bw_eq Q w] at h
    unfold P4R21.rJ
    rw [h]
    ring
  refine ⟨hpure, hsh, hcm, fun s hs => ?_, hdim⟩
  have h := hpure s hs
  rw [hdim] at h
  linarith

end HXP4R21Aux

theorem P4R21.unitProof_P4R21 : P4R21.UNIT_P4R21 := HXP4R21Aux.main
