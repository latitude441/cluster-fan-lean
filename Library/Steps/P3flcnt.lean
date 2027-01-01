/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P3t95h
public import Library.Steps.P7pflat
public import Library.Steps.P4t22s
public import Library.Steps.P7p410m

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P3FLCNT

open F1 F16 F18
open scoped ContinuousMap

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- **The number of spheres of `Δ_X`.** For every flat `X`, with `d = dim X` and `h` the Coxeter number:
`Δ_X` is homotopy equivalent to a wedge of `(h + 1)^d` spheres of dimension `d - 1`; for `d ≥ 1` no other number of
spheres is possible; and the reduced integral homology of `Δ_X` is free of rank `(h + 1)^d` in degree `d - 1` and zero in
every other degree. -/
def COUNT : Prop :=
  ∀ (Q : CoxFactor) (X : Submodule ℝ (Q.B →₀ ℝ)), CXA96.IsFlat Q.cs X →
    let Δ := P3FLAT.CPFX Q.cs Q.chi X
    let d := Module.finrank ℝ X
    let h := Q.chi.order
    Nonempty (P3T95H.Realization Δ ≃ₕ P3T95H.SphereWedge ((d : ℤ) - 1) ((h + 1) ^ d)) ∧
    (1 ≤ d → ∀ N : ℕ, Nonempty (P3T95H.Realization Δ ≃ₕ P3T95H.SphereWedge ((d : ℤ) - 1) N) → N = (h + 1) ^ d) ∧
    Module.Free ℤ (homology Δ ((d : ℤ) - 1)) ∧ Module.Finite ℤ (homology Δ ((d : ℤ) - 1)) ∧
    Module.finrank ℤ (homology Δ ((d : ℤ) - 1)) = (h + 1) ^ d ∧
    ∀ i : ℤ, i ≠ (d : ℤ) - 1 → Subsingleton (homology Δ i)

/-- **The trace of `u` with `Fix(u) = X`.** Every flat `X` is `Fix(u)` for some `u ∈ W`. For every `u ∈ W` with `Fix(u) = X`
the reflection length of `u` is `n - dim X`, and the trace of `u` on the reduced rational homology of `CPF(W)` in degree
`n - 1` is `(-1)^(n - dim X) (h + 1)^(dim X)`. -/
def TRACE : Prop :=
  ∀ (Q : CoxFactor) (X : Submodule ℝ (Q.B →₀ ℝ)), CXA96.IsFlat Q.cs X →
    let n := Fintype.card Q.B
    let d := Module.finrank ℝ X
    let h := Q.chi.order
    (∃ u : Q.G, P3FLAT.FixS Q.cs u = X) ∧
    ∀ u : Q.G, P3FLAT.FixS Q.cs u = X →
      F48.reflLength Q.cs u + d = n ∧
      LinearMap.trace ℚ _ (PaperIV.homologyAction Q u (n - 1)) = (-1) ^ (n - d) * ((h : ℚ) + 1) ^ d

/-- the answer to the question of the remark on the number of spheres of `Δ_X` (the earlier paper on the shellability of reflection-fixed complexes, Section 9). -/
def UNIT_P3FLCNT : Prop := COUNT ∧ TRACE

end P3FLCNT

namespace HXP3FLCNT

open F1 F16 F18
open scoped ContinuousMap

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open private HXODDSPHAux.vertexAction HXODDSPHAux.action_face from Library.Steps.Oddsph
open private HXTROAux.hMap HXTROAux.zMap from Library.Steps.Ltj
open private shelling_euler from Library.Steps.P7pflat

/-- The number of spheres of a shelling is the rank of the top reduced homology. -/
theorem nsph_eq {V : Type} [LinearOrder V] (K : Finset (Finset V)) (N : ℕ) (C : ℕ → Finset V)
    (hS : SHL.IsShelling K N C) (r : ℕ)
    (hr : LCTRE.rchi K = (((-1 : ℤˣ) ^ F1.dim K : ℤˣ) : ℤ) * r) :
    LCTRE.Nsph (fun k : Fin N => C k) = r := by
  obtain ⟨hinj, hcard, hcover, htre⟩ := HXLTJAux.tre_hyps K N C hS
  have h := @LCTRE.unitProof_TRE V LinearOrder.toDecidableEq N (fun k : Fin N => C k) K (F1.dim K)
    hS.1 hinj hcard hcover htre
  rw [hr] at h
  exact_mod_cast (mul_left_cancel₀ (Units.ne_zero _) h).symm

/-- The rank of the reduced rational singular homology of a wedge of spheres is the number of the spheres. -/
theorem wedge_rank (m : ℕ) (N : ℕ) :
    Module.finrank ℚ ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) m).obj
      (TopCat.sphereWedge.{0} (fun _ : ULift.{0} (Fin N) => m))) = N := by
  rw [TopCat.finrank_reducedSingularHomology_sphereWedge]
  simp

theorem wedge_unique (d : ℤ) (hd : 0 ≤ d) (N N' : ℕ)
    (e : P3T95H.SphereWedge d N ≃ₕ P3T95H.SphereWedge d N') : N = N' := by
  have hw : ∀ k, P3T95H.sphereWedgeTop d k = TopCat.sphereWedge.{0} (fun _ : ULift.{0} (Fin k) => d.toNat) := fun k => by
    unfold P3T95H.sphereWedgeTop
    rw [ite_eq_right (by omega)]
  unfold P3T95H.SphereWedge at e
  rw [hw N, hw N'] at e
  have i := (ContinuousMap.HomotopyEquiv.reducedSingularHomologyIso (ModuleCat.of ℚ ℚ) e d.toNat).toLinearEquiv.finrank_eq
  exact (wedge_rank _ N).symm.trans (i.trans (wedge_rank _ N'))

theorem count : P3FLCNT.COUNT := by
  intro Q X hX
  obtain ⟨hs, hd, -⟩ := (P3FLAT.unitProof_P3T95 Q).1 X hX
  obtain ⟨h1, h2, h3, h4⟩ := P7PFLAT.unitProof_P7PFLAT Q X hX
  have hK : P7PFLAT.cpfFlat Q X = P3FLAT.CPFX Q.cs Q.chi X := rfl
  rw [hK] at h1 h2 h3 h4
  have hd' : F1.dim (P3FLAT.CPFX Q.cs Q.chi X) = (Module.finrank ℝ X : ℤ) - 1 := by omega
  have hw : Nonempty (P3T95H.Realization (P3FLAT.CPFX Q.cs Q.chi X) ≃ₕ
      P3T95H.SphereWedge ((Module.finrank ℝ X : ℤ) - 1) ((Q.chi.order + 1) ^ Module.finrank ℝ X)) := by
    by_cases h0 : 0 ≤ F1.dim (P3FLAT.CPFX Q.cs Q.chi X)
    · have he := shelling_euler _ hs
      obtain ⟨N, C, hC⟩ := hs
      have hn := nsph_eq _ N C hC _ he
      rw [hd', h4] at hn
      have hw := HXP3T95HW.wedge_from_shelling _ N C hC h0
      rw [hn, hd'] at hw
      exact hw
    · obtain ⟨N, hN⟩ := HXP3T95HC.wedge hs
      rw [hd'] at hN h0
      have e : ∀ k, P3T95H.sphereWedgeTop ((Module.finrank ℝ X : ℤ) - 1) k = TopCat.of Empty := fun k => by
        unfold P3T95H.sphereWedgeTop
        rw [ite_eq_left (by omega)]
      unfold P3T95H.SphereWedge at hN ⊢
      rw [e] at hN ⊢
      exact hN
  refine ⟨hw, fun h0 N ⟨e⟩ => ?_, h2, h3, h4, h1⟩
  obtain ⟨e'⟩ := hw
  exact wedge_unique _ (by omega) _ _ (e.symm.trans e')

set_option maxHeartbeats 2500000 in
theorem trace : P3FLCNT.TRACE := by
  intro Q X hX
  dsimp only
  refine ⟨?_, ?_⟩
  · obtain ⟨g, P, -, h⟩ := (P3FLAT.unitProof_P3P87 Q).2 X hX
    exact ⟨_, h P.toList P.nodup_toList P.toList_toFinset⟩
  · rintro u rfl
    have hl := F48.RlApi.reflLength_add_finrank_ker Q.cs u
    refine ⟨hl, ?_⟩
    let g := HXODDSPHAux.vertexAction Q u
    have preserves : ∀ s ∈ LTJ.Xc Q, s.map g.toEmbedding ∈ LTJ.Xc Q :=
      fun _ hs => HXODDSPHAux.action_face Q u hs
    let φ := HXTROAux.hMap g (HXLTJAux.xc_isCx Q) preserves
    have induced : LTJ.Induced Q g φ := by
      intro k z z' hz
      have hz' : z' = HXTROAux.zMap g (HXLTJAux.xc_isCx Q) preserves k z := Subtype.ext hz
      subst z'
      rfl
    have ht := P4DJZ.unitProof_P4DJZ.1 Q u g (fun _ => rfl) φ induced
    have hpos : 1 ≤ Fintype.card Q.B := by
      have := Q.irr.1
      exact Fintype.card_pos
    have hn : Fintype.card Q.B - 1 + 1 = Fintype.card Q.B := Nat.sub_add_cancel hpos
    have hdet : LinearMap.det (F16.CoxeterSystem.geometricRepresentation Q.cs u) =
        (-1 : ℝ) ^ (Fintype.card Q.B - Module.finrank ℝ (P3FLAT.FixS Q.cs u)) := by
      let : Fintype Q.G := Fintype.ofFinite Q.G
      obtain ⟨β, hsym, hp, hinv⟩ := HXP7P410TAux.exists_form
        (fun g : Q.G => F16.CoxeterSystem.geometricRepresentation Q.cs g)
        (fun x => HXPRINTBR.mem_fix.mp (HXPRINTBR.fix_one Q.cs x)) (fun a b x => by rw [map_mul]; rfl)
      have h := HXP7P410TAux.det_orth_fix (F16.CoxeterSystem.geometricRepresentation Q.cs u) β hsym hp (hinv u)
        (P3FLAT.FixS Q.cs u) (fun x => by
          unfold P3FLAT.FixS
          rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
          rfl)
      rw [h, Module.finrank_finsupp_self]
    change LinearMap.trace ℚ _ (φ (Fintype.card Q.B - 1 + 1)) = _
    rw [hn]
    rw [hdet] at ht
    simp only [RHOP.fixP, HXRF.grp, zpow_natCast] at ht
    have hq : ((LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) : ℚ) : ℝ) =
        (((-1) ^ (Fintype.card Q.B - Module.finrank ℝ (P3FLAT.FixS Q.cs u)) *
          ((Q.chi.order : ℚ) + 1) ^ Module.finrank ℝ (P3FLAT.FixS Q.cs u) : ℚ) : ℝ) := by
      push_cast
      exact ht
    exact_mod_cast hq

end HXP3FLCNT

theorem P3FLCNT.unitProof_P3FLCNT : P3FLCNT.UNIT_P3FLCNT := ⟨HXP3FLCNT.count, HXP3FLCNT.trace⟩
