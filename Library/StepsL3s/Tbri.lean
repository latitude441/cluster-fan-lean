/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.Tvoc
public import Library.StepsL3s.Tchart
public import Library.StepsL3s.Tdim
public import Library.StepsL3s.Tlift
public import Library.StepsL3s.Tpiece
public import Library.StepsL3s.Tmain

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace TBRI

open F1 F16 F18 HXT486 HXRF THMT

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `dim K + 1 = ρ(u, L)` for every untwisted member in normal form. -/
def DIMRHO : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 → dim (piece Q (some F) u 1) + 1 = (rhoL Q F L u : ℤ)

def BRI_A : Prop := ∀ Q : CoxFactor, CHT.StarAt Q → TMAIN.STARAt Q

def BRI_B : Prop := DIMCH.DIMCH_A → DIMRHO → ∀ Q : CoxFactor, TMAIN.DIMCHAt Q

def UNIT_TBRI : Prop := TLIFT.LIFT → CHT.CHT_C → BRI_A ∧ BRI_B

end TBRI

namespace HXTBRIAux

open F1 F16 F18 HXT486 HXRF THMT

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

variable {Q : CoxFactor} {F : F16.Refl} {h g0 : Q.G} {q d : Q.B →₀ ℝ}
  {n k : ℕ} {r : Fin n → (Q.B →₀ ℝ)} {ρ : Fin k → (Q.B →₀ ℝ)}

private theorem chartIndices (hr : Function.Injective r) (hρ : LinearIndependent ℝ ρ)
    (hrange : Set.range r = {x | ∃ i, x = ρ i ∧ CHT.ChartRay Q F h k ρ i}) :
    ∃ e : Fin n ↪ Fin k, (∀ j, ρ (e j) = r j) ∧
      Set.range e = {i | CHT.ChartRay Q F h k ρ i} := by
  classical
  have hex (j : Fin n) : ∃ i, r j = ρ i ∧ CHT.ChartRay Q F h k ρ i := by
    have hj : r j ∈ Set.range r := ⟨j, rfl⟩
    rwa [hrange] at hj
  choose f hf hc using hex
  let e : Fin n ↪ Fin k := ⟨f, fun a b hab => hr ((hf a).trans ((congrArg ρ hab).trans (hf b).symm))⟩
  refine ⟨e, fun j => (hf j).symm, ?_⟩
  ext i
  constructor
  · rintro ⟨j, rfl⟩
    exact hc j
  · intro hi
    have hmem : ρ i ∈ Set.range r := by rw [hrange]; exact ⟨i, rfl, hi⟩
    obtain ⟨j, hj⟩ := hmem
    exact ⟨j, hρ.injective ((hf j).symm.trans hj)⟩

private theorem restrictComb (e : Fin n ↪ Fin k) (he : ∀ j, ρ (e j) = r j)
    (t : Fin k → ℝ) (hz : ∀ i, i ∉ Set.range e → t i = 0) :
    comb Q r (fun j => t (e j)) = comb Q ρ t := by
  apply Fintype.sum_of_injective e e.injective
  · intro i hi
    rw [hz i hi, zero_smul]
  · intro j
    rw [he]

private theorem extendComb (e : Fin n ↪ Fin k) (he : ∀ j, ρ (e j) = r j)
    (s : Fin n → ℝ) : ∃ t : Fin k → ℝ, (∀ j, t (e j) = s j) ∧
      (∀ i, i ∉ Set.range e → t i = 0) ∧ comb Q r s = comb Q ρ t := by
  let t := Function.extend e s (fun _ => (0 : ℝ))
  have ht (j) : t (e j) = s j := e.injective.extend_apply _ _ _
  have hz (i) (hi : i ∉ Set.range e) : t i = 0 := Function.extend_apply' _ _ _ hi
  exact ⟨t, ht, hz, by simpa only [ht] using restrictComb e he t hz⟩

private theorem chartCone_eq (hc : CHT.CHT_C) (hq : FRC.QJ0 Q F q) (hell : FRC.Ell Q q g0)
    (hd : CHT.RegE Q q g0 d) (hf : CHT.Frame Q F q g0 d h) (hrays : CHT.IsRays Q q g0 d k ρ)
    (e : Fin n ↪ Fin k) (he : ∀ j, ρ (e j) = r j)
    (hchart : Set.range e = {i | CHT.ChartRay Q F h k ρ i}) :
    KA Q h r = CHT.KD Q F q g0 d h := by
  classical
  have hsupport := (hc Q F q g0 hq hell d hd).2 k ρ hrays h hf.1 hf.2
  ext y
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨t, ht, hz, hsum⟩ := extendComb e he s
    have hpos (i) : 0 ≤ t i := by
      by_cases hi : i ∈ Set.range e
      · obtain ⟨j, rfl⟩ := hi
        rw [ht]; exact hs j
      · rw [hz i hi]
    refine ⟨grp Q h⁻¹ (comb Q r s), rfl, ?_, ?_⟩
    · rw [grp_inv_apply, hrays.2]
      exact ⟨t, hpos, hsum⟩
    · rw [hsum]
      apply (hsupport t hpos).2
      intro i hi
      change i ∈ {i | CHT.ChartRay Q F h k ρ i}
      rw [← hchart]
      by_contra hn
      exact hi.ne' (hz i hn)
  · rintro ⟨v, rfl, hv, hC⟩
    rw [hrays.2] at hv
    obtain ⟨t, ht, hsum⟩ := hv
    have hinv : grp Q h⁻¹ (comb Q ρ t) = v := by
      change grp Q h⁻¹ (∑ i, t i • ρ i) = v
      rw [← hsum]
      simpa only [inv_inv] using grp_inv_apply Q h⁻¹ v
    have hpos := (hsupport t ht).1 (show grp Q h⁻¹ (comb Q ρ t) ∈ FRC.C0v Q F from hinv.symm ▸ hC)
    have hz (i) (hi : i ∉ Set.range e) : t i = 0 := by
      apply le_antisymm _ (ht i)
      apply le_of_not_gt
      intro hti
      exact hi (hchart.symm ▸ (show i ∈ {i | CHT.ChartRay Q F h k ρ i} from hpos i hti))
    refine ⟨fun j => t (e j), fun j => ht (e j), ?_⟩
    simp only [ptc, restrictComb e he t hz, hinv]

private theorem onWall_iff (hρ : LinearIndependent ℝ ρ) (e : Fin n ↪ Fin k)
    (he : ∀ j, ρ (e j) = r j) (s : Fin n → ℝ) (j : Fin n) :
    CHT.OnWall Q h k ρ (e j) (ptc Q h r s) ↔ s j = 0 := by
  obtain ⟨t, ht, _, hsum⟩ := extendComb e he s
  constructor
  · rintro ⟨u, hu, hpt⟩
    have heq : grp Q h⁻¹ (comb Q r s) = grp Q h⁻¹ (comb Q ρ u) := DFunLike.coe_injective hpt
    have hv := congrArg (grp Q h) heq
    simp only [grp_inv_apply] at hv
    have htu := (Fintype.linearIndependent_iffₛ.mp hρ) t u (hsum.symm.trans hv) (e j)
    exact (ht j).symm.trans (htu.trans hu)
  · intro hj
    refine ⟨t, (ht j).trans hj, ?_⟩
    exact congrArg (fun v : Q.B →₀ ℝ => ⇑(grp Q h⁻¹ v)) hsum

theorem starBridge (lift : TLIFT.LIFT) (hc : CHT.CHT_C) : TBRI.BRI_A := by
  classical
  intro Q star F u L hnf _ tb ho b z hm hcore hz hnew h n r htop s0 hstart hreal
  obtain ⟨hfix, hr, d, k, ρ, hd, hrays, hD, hrange⟩ := htop
  obtain ⟨e, he, hchart⟩ := chartIndices hr hrays.1 hrange
  obtain ⟨hq, hell, _⟩ := lift Q F u L hnf tb ho b z hm hcore hnew
  have hf : CHT.Frame Q F (qv Q L z) (vpr Q u z) d h := ⟨hfix, hD⟩
  have hcones := chartCone_eq hc hq hell hd hf hrays e he hchart
  obtain ⟨γ, hγ, hneg⟩ := U09b2Aux.exists_negative_pair Q L hm hz
  have hN : (HXU06.Nq Q (qv Q L z)).Nonempty := ⟨γ, hγ, hneg⟩
  obtain ⟨T, hcell, hreal⟩ := hreal
  have hT := hstart.2 _ T rfl hcell
  have hbase := hstart.1
  rw [hcones] at hbase
  obtain ⟨y, hy, hwall⟩ := star F _ _ hq hN hell d hd h hf k ρ hrays _ T hbase hcell hT hreal
  rw [← hcones] at hy hwall
  have hyKA : y ∈ KA Q h r := (connectedComponentIn_subset _ _ hy).1
  obtain ⟨p, _, rfl⟩ := hyKA
  refine ⟨p, hy, ?_⟩
  intro j hmeet
  obtain ⟨s, hzero, hcomp⟩ := hmeet
  have hchartj : e j ∈ {i | CHT.ChartRay Q F h k ρ i} := by
    rw [← hchart]
    exact ⟨j, rfl⟩
  apply (onWall_iff hrays.1 e he p j).mp
  exact hwall (e j) hchartj ⟨_, hcomp, (onWall_iff hrays.1 e he s j).mpr hzero⟩

theorem dimBridge (lift : TLIFT.LIFT) : TBRI.BRI_B := by
  classical
  intro hdim hrho Q F u L hnf _ tb ho b z hm hcore _ hnew h n r htop T hreal hT a ha s hs hsum
  obtain ⟨hfix, hr, d, k, ρ, hd, hrays, hD, hrange⟩ := htop
  obtain ⟨e, he, hchart⟩ := chartIndices hr hrays.1 hrange
  obtain ⟨t, ht, hz, hcomb⟩ := extendComb e he s
  have hmem : grp Q h (∑ x ∈ T, a x • Mv Q F x) ∈ CHT.ChE Q (qv Q L z) (vpr Q u z) d := by
    rw [hrays.2]
    refine ⟨t, ?_, ?_⟩
    · intro i
      by_cases hi : i ∈ Set.range e
      · obtain ⟨j, rfl⟩ := hi
        rw [ht]; exact hs j
      · rw [hz i hi]
    · simpa only [map_sum, map_smul, comb] using hsum.trans hcomb
  have hq := (lift Q F u L hnf tb ho b z hm hcore hnew).1
  have count := hdim Q F L u z hnf hq d hd h ⟨hfix, hD⟩ h hfix T hreal.2.1 hreal.2.2 hT a ha hmem k ρ hrays
  rw [← hchart, Set.ncard_range_of_injective e.injective, Nat.card_fin] at count
  rw [hrho Q F u L hnf, count]

end HXTBRIAux

theorem TBRI.unitProof_TBRI : TBRI.UNIT_TBRI := by
  intro lift hc
  exact ⟨HXTBRIAux.starBridge lift hc, HXTBRIAux.dimBridge lift⟩
