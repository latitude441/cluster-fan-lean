/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base081.Basic
public import Library.Base077.Main
public import Library.Tools039.Main
public import Library.Tools051.Main
public import Library.Tools101.Main
public import Library.Tools102.Main
public import Library.Base081.MultiA

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F81.R23In

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

theorem r2Inner_in : F77.R2Inner := by
  have h39moved : HXT101.T39_trace_moved := by
    intro B W _ M _ _ _
    exact HXT39.trace_moved
  have h39basis : HXT101.T39_canon_basis := by
    intro B W _ M _ _ _
    exact HXT39.canon_basis
  have hN34 : HXT101.T39_N34 := by
    intro B W _ M _ _ _
    exact F77.Ext.n34
  have hspan26 : HXT101.T39_span26 := by
    intro B W _ M _ _ _
    exact F77.Ext.span26
  have htree26 : HXT101.T39_tree26 := by
    intro B W _ M _ _ _
    exact F77.Ext.tree26
  have hdeg26 : HXT101.T39_deg26 := by
    intro B W _ M _ _ _
    exact F77.Ext.deg26
  have hcancel : HXT101.T39_cancel := by
    intro B W _ M _ _ _ cs χ w0 J0 Y U hY hJ0U hneg hU
    exact HXT19.cancel_trace cs χ w0 J0 Y U hY hJ0U hneg hU
  have hpos20 : HXT101.T39_pos20 := by
    intro B W _ M _ _ _
    exact F77.Ext.pos20
  have hfix20 : HXT101.T39_fix20 := by
    intro B W _ M _ _ _
    exact F77.Ext.fix20
  have htrace38 : HXT101.T39_trace38 := by
    intro V _ _ U S hS hli hspan f hfS hU
    exact HXT38.trace_perm_on U S hS hli hspan f hfS hU
  have hcls38 : HXT101.T39_cls38 := by
    intro V _ _ G _ hT c hc hdeg φ hφ s t hst hdisj hs ht
    exact HXT38.fixed_classes_trace G hT c hc hdeg φ hφ s t hst hdisj hs ht
  have hmulti : HXT101.MultiAFace := by
    intro Q w s hs fr C hC hkept J0 hJ0 b hb hbC hne j hj
    exact F81.MultiA.multiAFace_in Q w s hs ⟨fr.u, fr.f, fr.hf, fr.hsheet⟩ C hC hkept J0 hJ0 b hb hbC hne j hj
  have h53 : HXT101.T53_comp_vanish_A := by
    intro Q w s fr b hb
    exact F77.t53_comp_vanish_A Q w s ⟨fr.u, fr.f, fr.hf, fr.hsheet⟩ b hb
  have hR2 : HXT101.R2Inner := HXT101.r2Inner h39moved h39basis hN34 hspan26 htree26 hdeg26 hcancel hpos20
    hfix20 htrace38 hcls38 hmulti h53
    (fun Q w s hs fr => (F77.frames_t40 Q w).2.1 s hs ⟨fr.u, fr.f, fr.hf, fr.hsheet⟩)
  intro Q w s hs fr C0 hsat s' hs' fr' x hx hC' hCt'
  exact hR2 Q w s hs ⟨fr.u, fr.f, fr.hf, fr.hsheet⟩ C0 hsat s' hs' ⟨fr'.u, fr'.f, fr'.hf, fr'.hsheet⟩ x hx hC' hCt'

/-- in the Comparator queue. -/
theorem r3Bipart_in : F77.R3Bipart := by
  have h39count : HXT102.T39_trace_fixed_count := by
    intro B W _ M _ _ _
    exact HXT39.trace_fixed_count
  have h39bip : HXT102.T39_fixed_bipartition := by
    intro B W _ M _ _ _
    exact HXT39.fixed_bipartition
  have h39all : HXT102.T39_trace_fixed_all := by
    intro B W _ M _ _ _
    exact HXT39.trace_fixed_all
  have h39basis : HXT102.T39_canon_basis := by
    intro B W _ M _ _ _
    exact HXT39.canon_basis
  have h51centre : HXT102.T51_centre_not_J0 := by
    intro B W _ M _ _ _
    exact HXT51.centre_not_J0
  have hN34 : HXT102.T39_N34 := by
    intro B W _ M _ _ _
    exact F77.Ext.n34
  have hspan26 : HXT102.T39_span26 := by
    intro B W _ M _ _ _
    exact F77.Ext.span26
  have htree26 : HXT102.T39_tree26 := by
    intro B W _ M _ _ _
    exact F77.Ext.tree26
  have hdeg26 : HXT102.T39_deg26 := by
    intro B W _ M _ _ _
    exact F77.Ext.deg26
  have hno222 : HXT102.T39_no222 := by
    intro B W _ M _ _ _
    exact F77.Ext.no222
  have hcancel : HXT102.T39_cancel := by
    intro B W _ M _ _ _ cs χ w0 J0 Y U hY hJ0U hneg hU
    exact HXT19.cancel_trace cs χ w0 J0 Y U hY hJ0U hneg hU
  have hpos20 : HXT102.T39_pos20 := by
    intro B W _ M _ _ _
    exact F77.Ext.pos20
  have htrace38 : HXT102.T39_trace38 := by
    intro V _ _ U S hS hli hspan f hfS hU
    exact HXT38.trace_perm_on U S hS hli hspan f hfS hU
  have hpath24 : HXT102.T39_path24 := by
    intro V _ _ G _ hT s t h hst hdeg
    exact F77.Ext.path24 G hT s t h hst hdeg
  have htwo24 : HXT102.T39_two24 := by
    intro V _ _ G _ hT s t h hst c hc hdeg
    exact F77.Ext.two24 G hT s t h hst c hc hdeg
  have hcentre24 : HXT102.T39_centre24 := by
    intro V _ _ G _ hT s t h hst c hc hdeg hct h222
    exact F77.Ext.centre24 G hT s t h hst c hc hdeg hct h222
  have h21 : HXT102.T51_21 := by
    intro B W _ M _ _ _
    exact F77.Ext.three21
  have h25 : HXT102.T51_25 := by
    intro B W _ M _ _ _
    exact F77.Ext.split25
  have hmulti : HXT102.MultiAFace := by
    intro Q w s hs fr C hC hkept J0 hJ0 b hb hbC hne j hj
    exact F81.MultiA.multiAFace_in Q w s hs ⟨fr.u, fr.f, fr.hf, fr.hsheet⟩ C hC hkept J0 hJ0 b hb hbC hne j hj
  have h53 : HXT102.T53_comp_vanish_A := by
    intro Q w s fr b hb
    exact F77.t53_comp_vanish_A Q w s ⟨fr.u, fr.f, fr.hf, fr.hsheet⟩ b hb
  have hR3 : HXT102.R3Bipart := HXT102.r3Bipart h39count h39bip h39all h39basis h51centre hN34 hspan26 htree26
    hdeg26 hno222 hcancel hpos20 htrace38 hpath24 htwo24 hcentre24 h21 h25 hmulti h53
  intro Q w s hs fr C0 hsat s' hs' fr' x hx hC' hCt' hbr hinn hinn'
  exact hR3 Q w s hs ⟨fr.u, fr.f, fr.hf, fr.hsheet⟩ C0 hsat s' hs' ⟨fr'.u, fr'.f, fr'.hf, fr'.hsheet⟩ x hx hC'
    hCt' hbr hinn hinn'

end F81.R23In
