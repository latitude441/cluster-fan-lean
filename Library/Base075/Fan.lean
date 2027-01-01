/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base075.Basic
public import Library.Tools006.Main
public import Library.Tools008.Main
public import Library.Tools011.Main
public import Library.Tools012.Main
public import Library.Tools013.Main
public import Library.Tools014.Main
public import Library.Tools015.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F75

namespace Fan

open F1

/-- induction on the list. -/
private theorem stellarValid_hxt15_hxt11 {V : Type} [LinearOrder V] (Δ : Finset (Finset V))
    (L : List (Finset V × V)) (h : HXT15.StellarValid Δ L) : HXT11.StellarValid Δ L := by
  induction L generalizing Δ with
  | nil => trivial
  | cons p L ih =>
    obtain ⟨τ, n⟩ := p
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨h1, h2, h3, ih (F10.stellar Δ τ n) h4⟩

/-- induction on the list. -/
private theorem stellarValid_hxt14_hxt15 {V : Type} [LinearOrder V] (Δ : Finset (Finset V))
    (L : List (Finset V × V)) (h : HXT14.StellarValid Δ L) : HXT15.StellarValid Δ L := by
  induction L generalizing Δ with
  | nil => trivial
  | cons p L ih =>
    obtain ⟨τ, n⟩ := p
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨h1, h2, h3, ih (F10.stellar Δ τ n) h4⟩

/-- induction on the derivation. -/
private theorem isBSP_hxt15_hxt12 {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι]
    {ρ : ι → U} {C : Finset (Finset ι)} (h : HXT15.IsBSP ρ C) : HXT12.IsBSP ρ C := by
  induction h with
  | small C hC => exact HXT12.IsBSP.small C hC
  | split C Cp Cm g hC hp hm _ _ ih1 ih2 => exact HXT12.IsBSP.split C Cp Cm g hC hp hm ih1 ih2

/-- induction on the derivation. -/
private theorem isBSP_hxt14_hxt15 {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι]
    {ρ : ι → U} {C : Finset (Finset ι)} (h : HXT14.IsBSP ρ C) : HXT15.IsBSP ρ C := by
  induction h with
  | small C hC => exact HXT15.IsBSP.small C hC
  | split C Cp Cm g hC hp hm _ _ ih1 ih2 => exact HXT15.IsBSP.split C Cp Cm g hC hp hm ih1 ih2

private theorem edgeStepKeepsFan (U : Type) [AddCommGroup U] [Module ℝ U] (ι : Type) [LinearOrder ι] :
    HXT14.EdgeStepKeepsFan U ι := by
  intro E ρ Φ hF a b n hab he hn al be hal hbe
  exact HXT13.isCompleteFan_stellar_edge (E := E) (ρ := ρ) (Φ := Φ) hF a b n hab he hn al be hal hbe

theorem fanSphere : FanSphere := by
  have hS : HXT15.SweepFanSphere := by
    intro U _ _ ι _ E _ ρ Φ p rk hF hp hrk
    exact HXT8.sweepFanSphere (E := E) (ρ := ρ) (Φ := Φ) hF (p := p) hp (rk := rk) hrk
  have hR : HXT15.StellarSeqReflect := by
    intro V _ Δ d hD L hL h
    exact HXT11.stellarSeq_reflect Δ d hD L (stellarValid_hxt15_hxt11 Δ L hL) h
  have hB : HXT15.SweepRankOfBSP := by
    intro U _ _ ι _ E _ ρ Φ hF hb p hp
    exact HXT12.sweepRank_of_bsp (E := E) (ρ := ρ) (Φ := Φ) hF (isBSP_hxt15_hxt12 hb) (p := p) hp
  have hC : HXT15.ExistsCut := by
    intro U _ _ ι _ E _ ρ Φ hF fresh hinj hfresh
    obtain ⟨L, ρ', hL, hag, hF', hB'⟩ :=
      HXT14.exists_cut (E := E) (ρ := ρ) (Φ := Φ) (edgeStepKeepsFan U ι) hF fresh hinj hfresh
    exact ⟨L, ρ', stellarValid_hxt14_hxt15 Φ L hL, hag, hF', isBSP_hxt14_hxt15 hB'⟩
  have hG : HXT15.ExistsGeneric := by
    intro U _ _ ι _ E _ ρ Φ hF
    obtain ⟨p, hp⟩ := HXT6.exists_generic (E := E) (ρ := ρ) (Φ := Φ) hF
    exact ⟨p, hp⟩
  exact HXT15.fanSphere_of_sweepFanSphere hS hR hB hC hG

end Fan

end F75
