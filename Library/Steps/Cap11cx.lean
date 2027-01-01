/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Cap12cw

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CAP11CX

/-- `B = (1 - ρ(γ))⁻¹`, the ring inverse in the endomorphisms of `ℝ^B`. -/
noncomputable def Bres {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (γ : W) : Module.End ℝ (B →₀ ℝ) :=
  Ring.inverse (LinearMap.id - F16.CoxeterSystem.geometricRepresentation cs γ)

/-- `E(x, y) = (B x, y)` for the canonical form. -/
noncomputable def Eform {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (γ : W) (x y : B →₀ ℝ) : ℝ :=
  F16.CoxeterMatrix.geometricForm M (Bres cs γ x) y

/-- Theorem 1.1 (a) in the Coxeter frame: -/
def UNIT_CAP11CX : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (γ : W),
    CAP12CW.IsCoxElt cs γ →
      IsUnit (LinearMap.id - F16.CoxeterSystem.geometricRepresentation cs γ) ∧
      ∀ x y : B →₀ ℝ,
        (Eform cs γ x y + Eform cs γ y x = F16.CoxeterMatrix.geometricForm M x y) ∧
        (Eform cs γ x x = F16.CoxeterMatrix.geometricForm M x x / 2) ∧
        (Eform cs γ (F16.CoxeterSystem.geometricRepresentation cs γ x) y = -Eform cs γ y x)

end CAP11CX

namespace HXCAP11CXAux

private theorem one_sub_surjective {B W : Type} [Fintype B] [DecidableEq B]
    {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (γ : W)
    (hγ : CAP12CW.IsCoxElt cs γ) :
    Function.Surjective ((LinearMap.id : Module.End ℝ (B →₀ ℝ)) -
      F16.CoxeterSystem.geometricRepresentation cs γ) := by
  have hlen : PRINTBR.reflLen cs (1 : W) = 0 := F9.Carter.reflLength_one cs
  have horder : PRINTBR.absOrd cs 1 γ := by
    simp only [PRINTBR.absOrd, hlen, inv_one, one_mul, zero_add]
  have hcap := CAP12CW.unitProof_CAP12CW B W M cs γ hγ 0
    Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)
  have hrank := (hcap.mpr (by
    simpa only [List.ofFn_zero, List.prod_nil] using And.intro hlen horder)).2
  have hrep : F16.CoxeterSystem.geometricRepresentation cs
      (List.ofFn (Fin.elim0 : Fin 0 → W)).prod = LinearMap.id := by
    simp only [List.ofFn_zero, List.prod_nil, map_one, Module.End.one_eq_id]
  have hrank_eq := congrArg (fun f : Module.End ℝ (B →₀ ℝ) =>
    Module.finrank ℝ (LinearMap.range (f - F16.CoxeterSystem.geometricRepresentation cs γ))) hrep
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [← hrank_eq, Module.finrank_finsupp_self]
  simpa only [Nat.add_zero] using hrank

end HXCAP11CXAux

theorem CAP11CX.unitProof_CAP11CX : CAP11CX.UNIT_CAP11CX := by
  intro B W _ _ M _ _ cs γ hγ
  let ρ := F16.CoxeterSystem.geometricRepresentation cs γ
  let A : Module.End ℝ (B →₀ ℝ) := LinearMap.id - ρ
  let R := CAP11CX.Bres cs γ
  let G := F16.CoxeterMatrix.geometricForm M
  have hsurj : Function.Surjective A := HXCAP11CXAux.one_sub_surjective cs γ hγ
  have hunit : IsUnit A :=
    (Module.End.isUnit_iff A).mpr ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
  have hA (v : B →₀ ℝ) : A v = v - ρ v := rfl
  have hleft (v : B →₀ ℝ) : R (A v) = v := by
    change (Ring.inverse A * A) v = v
    rw [Ring.inverse_mul_cancel A hunit, Module.End.one_apply]
  have hsymm (x y : B →₀ ℝ) :
      CAP11CX.Eform cs γ x y + CAP11CX.Eform cs γ y x = G x y := by
    obtain ⟨u, rfl⟩ := hsurj x
    obtain ⟨v, rfl⟩ := hsurj y
    change G (R (A u)) (A v) + G (R (A v)) (A u) = G (A u) (A v)
    have hswap : G v (A u) = G (A u) v := F16.Glue.geometricForm_comm v (A u)
    have hinv : G (ρ u) (ρ v) = G u v :=
      F16.Glue.geometricForm_geometricRepresentation cs γ u v
    rw [hleft u, hleft v, hswap]
    simp only [hA, map_sub, LinearMap.sub_apply, hinv]
    ring
  refine ⟨hunit, fun x y => ⟨hsymm x y, ?_, ?_⟩⟩
  · linarith only [hsymm x x]
  · change G (R (ρ x)) y = -CAP11CX.Eform cs γ y x
    have hdiff : G (R x) y - G (R (ρ x)) y = G x y := by
      simpa only [hA, map_sub, LinearMap.sub_apply] using
        congrArg (fun v => G v y) (hleft x)
    have hsum : G (R x) y + CAP11CX.Eform cs γ y x = G x y := hsymm x y
    linarith only [hdiff, hsum]
