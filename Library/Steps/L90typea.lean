/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base079.MainOpt
public import Library.Base084.MainOpt
public import Library.Steps.L73winx

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace L90A

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

theorem goSign (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (hM : IsIrreducible M) (χ : Bicolouring cs) : F79.GoSign cs χ := by
  obtain ⟨hFRWF, hT192, hT193, hT194, hT195, hT196, -, hT197⟩ := F84.Glue.goBundles
  exact hT197.2.2 cs hM χ (F84.ec_plug B W M cs hM χ) (F82.gramLabelAll_of_middle F84.Opt.g2MiddleAll B W M cs hM χ)
    (F82.projAll_holds B W M cs hM χ) (hFRWF B W M cs hM χ)
    hT192.1 hT192.2.1 hT192.2.2 hT193.1 hT193.2.2 hT194 hT195 hT196.1 hT196.2

/-- **The sign law at one `(W, χ)` gives the complete doubled cluster fan of that `(W, χ)`.** -/
theorem xiAt_of_mSign {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (hM : IsIrreducible M) (χ : Bicolouring cs) (h : F79.MSign cs χ) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) : XIAt cs χ ω k := by
  obtain ⟨h91, h92, h93, h94, h95, h96, h97⟩ := F80.Opt9x.hx9x
  have hU : F76.XiUnfolded cs χ ω k :=
    F79.U3Main.xiUnfolded_rel F80.Opt77.hx77 F80.Opt79.hx79 cs hM χ ω hω k hk
      (F79.orG_of_go_m cs χ (goSign B W M cs hM χ) h) (F84.flipSignAll_holds B W M cs hM χ)
  have hSR : F76.XiStarRays cs χ ω k :=
    h96 cs hM χ hω k (HXT41.eq_kDec_of_isDecoration cs hM χ hk) (HXT41.levIdx_spec cs hM χ) (HXT41.levIdx_eq cs hM χ)
  have hRP : F76.XiRealPairs cs χ ω k :=
    h97 cs hM χ hω k (HXT41.eq_kDec_of_isDecoration cs hM χ hk) (HXT41.levIdx_spec cs hM χ) (HXT41.levIdx_eq cs hM χ)
      (fun ha hb g g' => HXT43.mixedAdj_iff cs χ hω k (HXT41.eq_kDec_of_isDecoration cs hM χ hk)
        (HXT41.levIdx_spec cs hM χ) (HXT42.lev_even cs hM χ hω) (HXT42.lev_odd cs hM χ hω) ha hb g g')
  exact F76.xi_of_checks F78.FanPlug.fanCert_plug.1 F78.FanPlug.fanCert_plug.2.1 F78.FanPlug.fanCert_plug.2.2 h95 cs χ ω hω k
    (F78.ClosedGlue.xiClosed_glue cs hM χ ω hω k hk
      (F78.OneSheetGlue.oneSheet_glue h91 h92 h93 h94 F84.Opt.g2MiddleAll cs hM χ ω hω k hk))
    hU (F78.PointedGlue.xiPointed_glue cs hM χ ω hω k hk)
    (F76.StarFork.xiRealStar_of_star cs χ ω k (F78.StarGlue.xiStar_glue cs hM χ ω hω k hk) hSR) hRP

/-- **The sign law at one `(W, χ)` gives the complementary spheres of every `w` in that `W`.** -/
theorem colours_of_mSign {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
    (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (h : F79.MSign cs χ) (w : W)
    (hw : F71.BothEig cs w) :
    F71.SphAt cs χ w ((F71.eDim cs w : ℤ) - 1) ∧ F71.DimEq cs χ w ((F71.eDim cs w : ℤ) - 1) ∧
      IsCM (Kfw cs χ Refl.S w) ∧ IsCM (Kfw cs χ Refl.SR w) := by
  obtain ⟨h91, h92, h93, h94, -, -, -⟩ := F80.Opt9x.hx9x
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨k, hk⟩ := F78.decorationExists_glue B W M cs hM χ
  have hX : XIAt cs χ ω k := xiAt_of_mSign cs hM χ h ω hω k hk
  have hS : XiSymAt cs χ ω k w := F78.xiSym_glue B W M cs hM χ ω hω k hk w
  obtain ⟨π, hπ⟩ := F74.SphPerm.exists_perm_xiT cs χ ω k w hS
  have hfan := F74.Fan.xi_trace_fan F74.traceFan cs χ ω k hk hX w hS π hπ
  have hrow := F74.RowIso.traceIsRowAt cs χ ω k
    ((F78.u1e_glue h91 h92 h93 h94 F84.Opt.g2MiddleAll) B W M cs hM χ ω hω k hk) w π hπ
  have hsph := F74.fanSphere ((B →₀ ℝ) × (B →₀ ℝ)) (AtomOf (XiVtx B)) (fixSigma cs w) (orbitSum (xiRay χ k))
    (orbitC (Xi cs χ ω k) π) hfan
  rw [F74.Def.finrank_fixSigma cs w] at hsph
  have hSph : F71.SphAt cs χ w ((F71.eDim cs w : ℤ) - 1) :=
    F74.Sph.sphAt_of_sphere cs χ w (orbitC (Xi cs χ ω k) π) _ hsph _ _ (F74.Sph.verts_trace_subset cs χ ω k w π hπ)
      (F74.Sph.disjoint_halfAtoms _ _) hrow.1 hrow.2
  have hD := F80.Dim.hD_named F81.multiAFace_in F81.r1Tripod_in F81.r2Inner_in F81.r3Bipart_in B W M cs hM χ w hw
  exact ⟨hSph, F71.dimEq_of_sphAt cs χ w _ hSph hD, F71.isCM_of_sphAt cs χ w _ hSph hD⟩

theorem irr_typeA {n : ℕ} (hn : 0 < n) : IsIrreducible (CoxeterMatrix.A n) := by
  let o : Fin n := ⟨0, hn⟩
  have adj : ∀ {i j : Fin n}, i.val + 1 = j.val → (coxeterGraph (CoxeterMatrix.A n)).Adj i j := by
    intro i j h
    have hij : i ≠ j := fun e => by have := congrArg Fin.val e; omega
    exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨hij, Or.inl (by simp [CoxeterMatrix.A, hij, h])⟩
  have reach : ∀ z : Fin n, (coxeterGraph (CoxeterMatrix.A n)).Reachable o z := by
    rintro ⟨z, hz⟩
    induction z with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ z ih =>
      have hz' : z < n := by omega
      exact (ih hz').trans (adj (i := ⟨z, hz'⟩) (j := ⟨z + 1, hz⟩) rfl).reachable
  letI : Nonempty (Fin n) := ⟨o⟩
  exact ⟨inferInstance, { preconnected := fun u v => (reach u).symm.trans (reach v) }⟩

/-- **Type A, the doubled cluster fan is complete**, every `n >= 1`, both colourings, no hypothesis. -/
theorem xiAt_typeA (n : ℕ) (hn : 0 < n) (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A n) W)
    (χ : Bicolouring cs) (ω : Fin n → Fin n →₀ ℝ)
    (hω : IsFundamentalWeights (CoxeterMatrix.A n) ω) (k : (Fin n →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hk : IsDecoration cs χ k) : XIAt cs χ ω k :=
  xiAt_of_mSign cs (irr_typeA hn) χ (EarLimit.mSign_typeA n W cs χ) ω hω k hk

/-- **Type A, complementary spheres**: every `n`, both colourings, every `w` with both eigenvalues, no hypothesis. -/
theorem complementary_typeA (n : ℕ) (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A n) W)
    (χ : Bicolouring cs) (w : W) (hw : F71.BothEig cs w) :
    F71.SphAt cs χ w ((F71.eDim cs w : ℤ) - 1) ∧ F71.DimEq cs χ w ((F71.eDim cs w : ℤ) - 1) ∧
      IsCM (Kfw cs χ Refl.S w) ∧ IsCM (Kfw cs χ Refl.SR w) := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨⟨v, hv, -⟩, -⟩ := hw
      exact absurd (Subsingleton.elim v 0) hv
    · exact hn
  exact colours_of_mSign cs (irr_typeA hn) χ (EarLimit.mSign_typeA n W cs χ) w hw

end L90A
