/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base074.Basic
public import Library.Tools006.Main
public import Library.Tools008.Main
public import Library.Tools011.Main
public import Library.Tools012.Main
public import Library.Tools013.Main
public import Library.Tools014.Main
public import Library.Tools015.Main
public import Library.Tools022.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F74.Disch

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

theorem sv_15_11 {V : Type} [LinearOrder V] (L : List (Finset V × V)) :
    ∀ Δ : Finset (Finset V), HXT15.StellarValid Δ L → HXT11.StellarValid Δ L := by
  induction L with
  | nil => intro Δ _; simp only [HXT11.StellarValid]
  | cons p L ih =>
    obtain ⟨τ, n⟩ := p
    intro Δ h
    simp only [HXT15.StellarValid] at h
    simp only [HXT11.StellarValid]
    exact ⟨h.1, h.2.1, h.2.2.1, ih _ h.2.2.2⟩

theorem sv_14_15 {V : Type} [LinearOrder V] (L : List (Finset V × V)) :
    ∀ Δ : Finset (Finset V), HXT14.StellarValid Δ L → HXT15.StellarValid Δ L := by
  induction L with
  | nil => intro Δ _; simp only [HXT15.StellarValid]
  | cons p L ih =>
    obtain ⟨τ, n⟩ := p
    intro Δ h
    simp only [HXT14.StellarValid] at h
    simp only [HXT15.StellarValid]
    exact ⟨h.1, h.2.1, h.2.2.1, ih _ h.2.2.2⟩

theorem bsp_15_12 {U : Type} [AddCommGroup U] [Module ℝ U] {ι : Type} [LinearOrder ι] {ρ : ι → U}
    {C : Finset (Finset ι)} (h : HXT15.IsBSP ρ C) : HXT12.IsBSP ρ C := by
  induction h with
  | small C h => exact HXT12.IsBSP.small C h
  | split C Cp Cm g hC hp hm _ _ ih1 ih2 => exact HXT12.IsBSP.split C Cp Cm g hC hp hm ih1 ih2

theorem bsp_14_15 {U : Type} [AddCommGroup U] [Module ℝ U] {ι : Type} [LinearOrder ι] {ρ : ι → U}
    {C : Finset (Finset ι)} (h : HXT14.IsBSP ρ C) : HXT15.IsBSP ρ C := by
  induction h with
  | small C h => exact HXT15.IsBSP.small C h
  | split C Cp Cm g hC hp hm _ _ ih1 ih2 => exact HXT15.IsBSP.split C Cp Cm g hC hp hm ih1 ih2

theorem traceFan : F74.TraceFan :=
  fun _ _ _ _ _ _ _ _ hF σ π hρ hΦ => HXT22.isCompleteFan_trace hF σ π hρ hΦ

theorem fanSphere : F74.FanSphere :=
  HXT15.fanSphere_of_sweepFanSphere
    (fun _ _ _ _ _ _ _ _ _ _ _ hF hp hrk => HXT8.sweepFanSphere hF hp hrk)
    (fun _ _ Δ d hD L hL h => HXT11.stellarSeq_reflect Δ d hD L (sv_15_11 L Δ hL) h)
    (fun _ _ _ _ _ _ _ _ _ hF hB _ hp => HXT12.sweepRank_of_bsp hF (bsp_15_12 hB) hp)
    (fun _ _ _ _ _ _ _ _ _ hF fresh hinj hfresh => by
      obtain ⟨L, ρ', h1, h2, h3, h4⟩ := HXT14.exists_cut (fun _ _ _ hF' a b n hab he hn al be hal hbe =>
        HXT13.isCompleteFan_stellar_edge hF' a b n hab he hn al be hal hbe) hF fresh hinj hfresh
      exact ⟨L, ρ', sv_14_15 L _ h1, h2, h3, bsp_14_15 h4⟩)
    (fun _ _ _ _ _ _ _ _ _ hF => HXT6.exists_generic hF)

end F74.Disch
