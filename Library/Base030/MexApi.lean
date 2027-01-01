/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base030.Glue
public import Library.Base030.Shared

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F30

namespace MexApi

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

open Glue Shared

section MexHelpers

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- A point `σ(u) (t • σ(g) z)` (`t ≠ 0`) of the orbit of `t • σ(g) z` is fixed by `σ(w)` for some `u` iff a point of
the orbit of `z` is. -/
theorem mex_orbit_fix_iff (cs : CoxeterSystem M W) (w g : W) (c : ℝ) (hc : c ≠ 0) (z : B →₀ ℝ) :
    (∃ u : W, CoxeterSystem.geometricRepresentation cs w
        (CoxeterSystem.geometricRepresentation cs u (c • CoxeterSystem.geometricRepresentation cs g z)) =
      CoxeterSystem.geometricRepresentation cs u (c • CoxeterSystem.geometricRepresentation cs g z)) ↔
    ∃ u : W, CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs u z) =
      CoxeterSystem.geometricRepresentation cs u z := by
  have key : ∀ u : W, CoxeterSystem.geometricRepresentation cs u
      (c • CoxeterSystem.geometricRepresentation cs g z) =
      c • CoxeterSystem.geometricRepresentation cs (u * g) z := by
    intro u
    rw [map_smul, geometricRepresentation_mul_apply]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u * g, ?_⟩
    rw [key, map_smul] at hu
    have h2 := congrArg (fun x : B →₀ ℝ => c⁻¹ • x) hu
    simp only [inv_smul_smul₀ hc] at h2
    exact h2
  · rintro ⟨u, hu⟩
    refine ⟨u * g⁻¹, ?_⟩
    rw [key, inv_mul_cancel_right, map_smul, hu]

/-- `κ(F^) = !F.colour` (`F^ = dualF χ F`): for `L` even `F^ = F` and `κ(F) = !F.colour`; for `L` odd `F^ = F.swap`
and `κ(F.swap) = F.swap.colour = !F.colour`. -/
theorem mex_kapF_dualF [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (F : Refl) :
    kapF χ (dualF χ F) = !F.colour := by
  unfold kapF dualF
  rcases Nat.mod_two_eq_zero_or_one ((χ.order + 2) / 2) with h | h
  · have h1 : ¬ ((χ.order + 2) / 2 % 2 = 1) := by omega
    rw [ite_eq_left h, ite_eq_right h1]
  · have h0 : ¬ ((χ.order + 2) / 2 % 2 = 0) := by omega
    rw [ite_eq_left h, ite_eq_right h0, refl_swap_colour]

/-- With `ι = id`, `m_F(t) = q_L(t)` for both reflections. -/
theorem mex_mF_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (hneg : ∀ v, CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) v = -v)
    (χ : Bicolouring cs) (G : Refl) (t : B) : mF χ G t = qMid χ t := by
  cases G with
  | S =>
    show qMid χ (opp cs Set.univ t) = qMid χ t
    rw [opp_eq_self_of_neg cs hneg t]
  | SR => rfl

/-- The A vertices: `x_{-α_s}` is a nonzero multiple of a point of the orbit of `ω_s` (`Glue.baseVec`). -/
theorem mex_base [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (s : B) :
    ∃ (c : ℝ) (g : W), c ≠ 0 ∧
      xv χ (-simpleRoot s) = c • CoxeterSystem.geometricRepresentation cs g (ω s) := by
  cases hs : χ.colour s with
  | false =>
    exact ⟨1 / 2, χ.prod false, by norm_num, ((baseVec cs χ ω hω).1 s hs).1⟩
  | true =>
    refine ⟨-(1 / 2 : ℝ), 1, by norm_num, ?_⟩
    rw [geometricRepresentation_one_apply, neg_smul]
    exact ((baseVec cs χ ω hω).2 s hs).1

theorem mex_ua_iff [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (F : Refl) (w : W) :
    (UA cs χ F w).Nonempty ↔ ∃ s, χ.colour s = !F.colour ∧ ∃ u : W,
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs u (ω s)) =
        CoxeterSystem.geometricRepresentation cs u (ω s) := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨hroot, ⟨u, hpt⟩, hfix⟩ := hv
    obtain ⟨s, hs, hvs⟩ := (mem_Aset_iff χ F v.root).1 hroot
    refine ⟨s, hs, ?_⟩
    obtain ⟨c, g, hc, hx⟩ := mex_base cs χ ω hω s
    refine (mex_orbit_fix_iff cs w g c hc (ω s)).1 ⟨u, ?_⟩
    rw [← hx, ← hvs, ← hpt]
    exact hfix
  · rintro ⟨s, hs, hP⟩
    obtain ⟨c, g, hc, hx⟩ := mex_base cs χ ω hω s
    obtain ⟨u, hu⟩ := (mex_orbit_fix_iff cs w g c hc (ω s)).2 hP
    refine ⟨⟨-simpleRoot s, CoxeterSystem.geometricRepresentation cs u (xv χ (-simpleRoot s))⟩, ?_⟩
    show _ ∧ _ ∧ _
    refine ⟨(mem_Aset_iff χ F _).2 ⟨s, hs, rfl⟩, ⟨u, rfl⟩, ?_⟩
    show CoxeterSystem.geometricRepresentation cs w
        (CoxeterSystem.geometricRepresentation cs u (xv χ (-simpleRoot s))) =
      CoxeterSystem.geometricRepresentation cs u (xv χ (-simpleRoot s))
    rw [hx]
    exact hu

/-- The B roots of `G` (with `κ(G) = X`, `σ(w₀) = -1`, `W` irreducible) are the `q_L(t)` with `colour t = κ(G)`
(`Glue.twLabels`; `Glue.bch`: `Mid_G ⊆ Φ⁺` and `G q_L(t) = q_L(ι t) = q_L(t)`). -/
theorem mex_isBRoot_iff [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hneg : ∀ v, CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) v = -v)
    (G : Refl) (b : B →₀ ℝ) :
    IsBRoot χ G b ↔ ∃ t, χ.colour t = kapF χ G ∧ qMid χ t = b := by
  have heven : Even χ.order := order_even_of_neg cs hirr χ hneg
  have hmod : χ.order % 2 = 0 := Nat.even_iff.mp heven
  obtain ⟨_hinj, _hcard, hpos, hflab, _hx, _hcomp, _hminj⟩ := bch cs hirr χ heven G
  have hBset : ∀ a, a ∈ Bset χ (Equiv.refl B) G ↔ ∃ t, χ.colour t = kapF χ G ∧ qMid χ t = a := by
    intro a
    unfold Bset
    rw [ite_eq_left hmod]
    constructor
    · rintro ⟨t, ⟨ht, -⟩, rfl⟩
      exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ⟨ht, (opp_eq_self_of_neg cs hneg t).symm⟩, rfl⟩
  constructor
  · rintro ⟨hb, hfix, hnA⟩
    rcases (twLabels cs hirr χ G b hb).1 hfix with hA | hBs
    · exact absurd hA hnA
    · exact (hBset b).1 hBs
  · rintro ⟨t, ht, rfl⟩
    have hmid : qMid χ t ∈ midF χ G := ⟨t, ht, rfl⟩
    have hposr : qMid χ t ∈ positiveRoots cs := hpos hmid
    show _ ∧ _ ∧ _
    refine ⟨(mem_aPos cs _).2 (Or.inl hposr), ?_, ?_⟩
    · rw [hflab t ht, opp_eq_self_of_neg cs hneg t]
    · intro hA
      obtain ⟨i, -, hi⟩ := (mem_Aset_iff χ G _).1 hA
      have h0 : 0 ≤ (qMid χ t) i := hposr.2 i
      rw [hi] at h0
      norm_num [simpleRoot] at h0

theorem mex_ub_iff [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hneg : ∀ v, CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) v = -v)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (G : Refl) (X : Bool) (hkap : kapF χ G = X) (w : W) :
    (UB cs χ G (longest cs Set.univ * w)).Nonempty ↔ ∃ s, χ.colour s = X ∧ ∃ u : W,
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs u (ω s)) =
        CoxeterSystem.geometricRepresentation cs u (ω s) := by
  have heven : Even χ.order := order_even_of_neg cs hirr χ hneg
  obtain ⟨_hinj, _hcard, _hpos, _hflab, hx, _hcomp, _hminj⟩ := bch cs hirr χ heven G
  have hxq : ∀ t, χ.colour t = kapF χ G →
      xv χ (qMid χ t) = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs (ZF χ G) (ω t) := by
    intro t ht
    rw [← mex_mF_eq cs hneg χ G t]
    exact hx ω hω t ht
  have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨hroot, ⟨u, hpt⟩, hnegv⟩ := hv
    obtain ⟨t, ht, hb⟩ := (mex_isBRoot_iff cs hirr χ hneg G v.root).1 hroot
    refine ⟨t, ht.trans hkap, ?_⟩
    refine (mex_orbit_fix_iff cs w (ZF χ G) (1 / 2 : ℝ) hhalf (ω t)).1 ⟨u, ?_⟩
    rw [← hxq t ht, hb, ← hpt]
    exact (w0_mul_neg_iff cs hneg w v.pt).1 hnegv
  · rintro ⟨s, hs, hP⟩
    have ht : χ.colour s = kapF χ G := hs.trans hkap.symm
    obtain ⟨u, hu⟩ := (mex_orbit_fix_iff cs w (ZF χ G) (1 / 2 : ℝ) hhalf (ω s)).2 hP
    refine ⟨⟨qMid χ s, CoxeterSystem.geometricRepresentation cs u (xv χ (qMid χ s))⟩, ?_⟩
    show _ ∧ _ ∧ _
    refine ⟨(mex_isBRoot_iff cs hirr χ hneg G _).2 ⟨s, ht, rfl⟩, ⟨u, rfl⟩, ?_⟩
    show CoxeterSystem.geometricRepresentation cs (longest cs Set.univ * w)
        (CoxeterSystem.geometricRepresentation cs u (xv χ (qMid χ s))) =
      -CoxeterSystem.geometricRepresentation cs u (xv χ (qMid χ s))
    rw [w0_mul_neg_iff cs hneg, hxq s ht]
    exact hu

end MexHelpers

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- no named hypothesis: for `W` irreducible with `-1 ∈ W`,
`U_A(F, w) ≠ ∅ ↔ U_B(F^, -w) ≠ ∅`. -/
theorem m_ex [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (hneg : ∀ v, CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) v = -v) (F : Refl) (w : W) :
    (UA cs χ F w).Nonempty ↔ (UB cs χ (dualF χ F) (longest cs Set.univ * w)).Nonempty := by
  classical
  obtain ⟨ω, hω⟩ := exists_isFundamentalWeights cs
  rw [mex_ua_iff cs χ ω hω F w,
    mex_ub_iff cs hirr χ hneg ω hω (dualF χ F) (!F.colour) (mex_kapF_dualF χ F) w]

end Exports

end MexApi

end F30
