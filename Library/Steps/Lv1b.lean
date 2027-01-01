/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsTwo.Fbfrm
public import Library.Steps.P1c75r

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace LV1B

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open Classical in

def THM162B : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (w : Q.G),
    (∃ v, {v} ∈ Kfw Q.cs Q.chi F w) →
    (∀ σ ∈ Kfw Q.cs Q.chi F w, σ.Nonempty → LFFBCOST.FREEAT Q F w σ) →
      (P1C75RH.IsDCM (Kfw Q.cs Q.chi F w) ∧ ∀ (k : Type) [Field k], P1C75RH.IsDCMK k (Kfw Q.cs Q.chi F w)) ∧
      ∀ σ ∈ Kfw Q.cs Q.chi F w,
        P1C75RH.IsDCM (link (Kfw Q.cs Q.chi F w) σ) ∧
        ∀ (k : Type) [Field k], P1C75RH.IsDCMK k (link (Kfw Q.cs Q.chi F w) σ)

/-- Theorem 16.2 (b), relative to the named hypothesis (FF) at every nonempty face (no other hypothesis). -/
def UNIT_LV1B : Prop := THM162B

end LV1B

namespace HXLV1BAux

/-!
Library: SHL.Shellable
-/

open F1 F16 F18 P1C75RH

/-- Deleting a vertex removes precisely the faces containing its singleton. -/
theorem del_eq_singleton_costar {V : Type*} [DecidableEq V] (K : Finset (Finset V)) (v : V) :
    del K v = LFFBCOST.costar K {v} := by
  ext s
  simp [del, LFFBCOST.costar]

/-- A shellable complex with shellable vertex costars of full dimension is doubly CM. -/
theorem dcm_of_shellable_vertex_costars {V : Type*} [LinearOrder V] {K : Finset (Finset V)}
    (hK : SHL.Shellable K)
    (hcost : ∀ v : V, {v} ∈ K → SHL.Shellable (LFFBCOST.costar K {v}) ∧
      dim (LFFBCOST.costar K {v}) = dim K) : IsDCM K := by
  refine ⟨HXSHCMAux.shellable_cm _ _ hK, ?_⟩
  intro v hv
  rw [del_eq_singleton_costar]
  obtain ⟨hsh, hdim⟩ := hcost v hv
  exact ⟨HXSHCMAux.shellable_cm _ _ hsh, hdim⟩

/-- Integral double CM gives double CM over every field for the complex and every face link. -/
theorem dcm_fields_and_links {V : Type} [LinearOrder V] {K : Finset (Finset V)} (hK : IsDCM K) :
    (IsDCM K ∧ ∀ (k : Type) [Field k], IsDCMK k K) ∧
    ∀ σ ∈ K, IsDCM (link K σ) ∧ ∀ (k : Type) [Field k], IsDCMK k (link K σ) := by
  refine ⟨⟨hK, fun k _ => HXP1C75RAux.dcm_over_field k hK⟩, ?_⟩
  intro σ hσ
  have hlink := HXP1C75RAux.dcm_link hK hσ
  exact ⟨hlink, fun k _ => HXP1C75RAux.dcm_over_field k hlink⟩

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The interval data at one nonempty face give a shelling of the whole complex. -/
theorem kfw_shellable_of_freeat (Q : CoxFactor) (F : F16.Refl) (w : Q.G)
    (σ : Finset (AtomOf (CPFVtx Q.B))) (hσ : σ ∈ Kfw Q.cs Q.chi F w) (hne : σ.Nonempty)
    (hfree : LFFBCOST.FREEAT Q F w σ) : SHL.Shellable (Kfw Q.cs Q.chi F w) := by
  obtain ⟨m, N, Fc, τ, hiv, _⟩ := (LFFBCOST.COSTAR3 Q F w σ hσ hne hfree).1
  exact (HXSHCMAux.interval_shellable _ _ m (F16.Kfw_isComplex Q.cs Q.chi F w)
    ⟨N, Fc, τ, hiv⟩).1

/-- Free forcing at the vertices suffices for integral double CM when a vertex exists. -/
theorem kfw_dcm_of_vertex_freeat (Q : CoxFactor) (F : F16.Refl) (w : Q.G)
    (hvertex : ∃ v, {v} ∈ Kfw Q.cs Q.chi F w)
    (hfree : ∀ v, {v} ∈ Kfw Q.cs Q.chi F w → LFFBCOST.FREEAT Q F w {v}) :
    IsDCM (Kfw Q.cs Q.chi F w) := by
  obtain ⟨v, hv⟩ := hvertex
  apply dcm_of_shellable_vertex_costars
  · exact kfw_shellable_of_freeat Q F w {v} hv (Finset.singleton_nonempty v) (hfree v hv)
  · intro u hu
    exact (LFFBCOST.COSTAR3 Q F w {u} hu (Finset.singleton_nonempty u) (hfree u hu)).2.2

end HXLV1BAux

theorem LV1B.unitProof_LV1B : LV1B.UNIT_LV1B := by
  intro Q F w hvertex hfree
  let := F16.AtomOf.linearOrder (F16.CPFVtx Q.B)
  exact HXLV1BAux.dcm_fields_and_links (HXLV1BAux.kfw_dcm_of_vertex_freeat Q F w hvertex
    (fun v hv => hfree {v} hv (Finset.singleton_nonempty v)))
