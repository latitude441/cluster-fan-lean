/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base077.Trace
public import Library.Tools002.Main
public import Library.Tools019.Main
public import Library.Tools038.Main
public import Library.Base069.TwoBranch

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F77

open F1 F16 F18 HXT50 HXT39

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace CpA

/-- every diagram node of degree `≥ 3` is black,
or every one is white (there is at most one such node). -/
theorem branch_split (Q : CoxFactor) : BranchCol Q true ∨ BranchCol Q false := by
  by_cases h : ∃ c : Q.B, 3 ≤ (Finset.univ.filter fun t => t ≠ c ∧ Q.M c t ≠ 2).card
  · obtain ⟨c, hc⟩ := h
    have key : ∀ c' : Q.B, 3 ≤ (Finset.univ.filter fun t => t ≠ c' ∧ Q.M c' t ≠ 2).card → c' = c := by
      intro c' hc'
      by_contra hne
      exact F69.TwoBranch.two_branch_false Q hne hc' hc
    cases hcol : Q.chi.colour c
    · refine Or.inr fun c' hc' => ?_
      rw [key c' hc']
      exact hcol
    · refine Or.inl fun c' hc' => ?_
      rw [key c' hc']
      exact hcol
  · exact Or.inl fun c hc => (h ⟨c, hc⟩).elim

/-- `colour := !colour` and keeps the diagram. -/
theorem branchCol_qSwap (Q : CoxFactor) (Y : Bool) : BranchCol (F62.qSwap Q) Y ↔ BranchCol Q (!Y) := by
  constructor
  · intro h c hc
    have h1 : (!Q.chi.colour c) = Y := h c hc
    rw [← h1, Bool.not_not]
  · intro h c hc
    show (!Q.chi.colour c) = Y
    rw [h c hc, Bool.not_not]

/-- under `OppTr P w`, `rho ≤ 2 frameInd` at every framed face of
`K(S, w)` (`Br.t54_frame_exact`; `hpath` from `Tr.trace_frames`). -/
theorem opp_bound (h52top : T52_nonreal_top_le) (h52bound : T52_orbit_bound) (hmulti : MultiAFace)
    (P : CoxFactor) (w : P.G) (hopp : OppTr P w) :
    ∀ s ∈ Kfw P.cs P.chi Refl.S w, ∀ fr : FaceFrame P w s, rho P.cs w ≤ 2 * (frameInd P w s fr : ℤ) := by
  obtain ⟨hpath, -⟩ := Tr.trace_frames hmulti P w
  obtain ⟨h40keep, h40tg, h40sq, h40e⟩ := Glue.frames_t40 P w
  exact Br.t54_frame_exact P w h40keep h40tg h40sq h40e
    (Br.t53_frameH_isCompl P w) (Br.t53_face_components P w) (Br.t53_kept_comp P w)
    (fun g H K hHK hfix => h52top g H K hHK hfix)
    (fun t g ht 𝒞 hind htC k m hk hm hp hs => h52bound t g ht 𝒞 hind htC k m hk hm hp hs)
    (fun t ht U1 U2 hd hmap => HXT19.exch_pair_on t ht U1 U2 hd hmap)
    (fun f U1 U2 hd h1 h2 => HXT19.indOn_sup f U1 U2 hd h1 h2)
    (fun t ht U hU => HXT19.inv_trace_on t ht U hU)
    (fun Bf hcomm hpos g hg U hU => HXT38.nonreal_even Bf hcomm hpos g hg U hU)
    (fun t g U k ht hUt hUg htr heven38 hinv19 => HXT39.nonreal_le P.cs t g U k ht hUt hUg htr heven38 hinv19)
    hpath hopp

theorem comp_eq_of_subset {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (P : Subgroup W)
    (C C' : Set (B →₀ ℝ)) (hC : F73.IsRootComponent cs P C) (hC' : F73.IsRootComponent cs P C') (hsub : C ⊆ C') :
    C = C' :=
  hC'.2.2.2 C hsub hC.1 (fun b hb c hc hbc => hC.2.2.1 b hb c (hC'.2.1 hc) hbc)

theorem conj_fixE (h56fix : T56_fix_conj) (h56comp : T56_conj_component) (Q : CoxFactor) (g g' x : Q.G)
    (hx : g' = x * g * x⁻¹) (C0 : Set (Q.B →₀ ℝ))
    (hC0 : F73.IsRootComponent Q.cs
      (F73.fixer Q.cs (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (g * g) - 1))) C0) :
    F73.IsRootComponent Q.cs
      (F73.fixer Q.cs (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (g' * g') - 1)))
      (⇑(sig Q.cs x) '' C0) := by
  have h1 := h56comp Q.cs x _ C0 hC0
  have h2 : g' * g' = x * (g * g) * x⁻¹ := by
    rw [hx]
    group
  have h4 : LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (x * (g * g) * x⁻¹) - 1) =
      (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (g * g) - 1)).map (sig Q.cs x) :=
    h56fix Q.cs x (g * g)
  rw [h2, h4]
  exact h1

/-- `rho ≤ 2 n` leaves
`rho + 2 ≤ 2 n` or `rho = 2 n`. -/
theorem even_split (Q : CoxFactor) (w : Q.G) (n : ℤ) (hle : rho Q.cs w ≤ 2 * n) :
    rho Q.cs w + 2 ≤ 2 * n ∨ rho Q.cs w = 2 * n := by
  obtain ⟨k, hk⟩ := HXT50.even_rho Q.cs w (HXT2.finrank_fix_sq Q.cs) (HXT2.eplus_add_eminus_mod_two Q.cs)
  omega

end CpA

end F77
