/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base074.SphPerm
public import Library.Base074.Fan
public import Library.Base074.RowIso
public import Library.Base009.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F74.Sph

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] XiVtx.linearOrder

section Transport

variable {V : Type} [LinearOrder V]

theorem simpIso_induced_res (Φ : Finset (Finset V)) (hΦ : IsComplex Φ) (hres : IsComplex (F11.Iso.res Φ))
    (A : Finset {x // x ∈ F11.verts Φ}) (A' : Finset V)
    (hA : ∀ x : {x // x ∈ F11.verts Φ}, x ∈ A ↔ x.1 ∈ A') :
    SimpIso (induced (F11.Iso.res Φ) A) (induced Φ A') := by
  have hsub : ∀ s ∈ Φ, s ⊆ F11.verts Φ := F11.Iso.subset_verts_of_isComplex Φ hΦ
  have hX : IsComplex (induced (F11.Iso.res Φ) A) := by
    refine ⟨(F10.Stellar.mem_induced_iff _ _ _).2 ⟨hres.1, Finset.empty_subset _⟩, fun s hs t hts => ?_⟩
    obtain ⟨hs1, hs2⟩ := (F10.Stellar.mem_induced_iff _ _ _).1 hs
    exact (F10.Stellar.mem_induced_iff _ _ _).2 ⟨hres.2 s hs1 t hts, hts.trans hs2⟩
  have himg : (induced (F11.Iso.res Φ) A).image
      (Finset.map (Function.Embedding.subtype (fun x => x ∈ F11.verts Φ))) = induced Φ A' := by
    ext t
    rw [Finset.mem_image, F10.Stellar.mem_induced_iff]
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨hs1, hs2⟩ := (F10.Stellar.mem_induced_iff _ _ _).1 hs
      refine ⟨(F11.Iso.mem_res Φ hsub s).1 hs1, ?_⟩
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
      exact (hA y).1 (hs2 hy)
    · rintro ⟨ht1, ht2⟩
      refine ⟨t.subtype (fun x => x ∈ F11.verts Φ), (F10.Stellar.mem_induced_iff _ _ _).2 ⟨?_, ?_⟩,
        F11.Iso.map_subtype_of_subset (hsub t ht1)⟩
      · rw [F11.Iso.mem_res Φ hsub, F11.Iso.map_subtype_of_subset (hsub t ht1)]
        exact ht1
      · intro y hy
        exact (hA y).2 (ht2 (Finset.mem_subtype.1 hy))
  have h := F11.Iso.simpIso_image (Function.Embedding.subtype (fun x => x ∈ F11.verts Φ)) _ hX
  rw [himg] at h
  exact (F16.Glue.simpIso_iff_F11 _ _).2 h

/-- `Finset.mem_compl` read at a subtype would synthesize the `Subtype`
decidable equality instead, which is a different term. -/
theorem mem_compl_of_linearOrder {α : Type} [LinearOrder α] [Fintype α] (s : Finset α) (x : α) :
    x ∈ sᶜ ↔ x ∉ s :=
  Finset.mem_compl

end Transport

section Sph

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem sphAt_of_sphere (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W) {V : Type} [LinearOrder V]
    (Φ : Finset (Finset V)) (N : ℤ) (hΦ : IsHomologySphere Φ N) (A₀ A₁ : Finset V)
    (hcov : verts Φ ⊆ A₀ ∪ A₁) (hdisj : Disjoint A₀ A₁)
    (h₀ : SimpIso (induced Φ A₀) (Kfw cs χ Refl.S w)) (h₁ : SimpIso (induced Φ A₁) (Kfw cs χ Refl.SR w)) :
    F71.SphAt cs χ w N := by
  have hsub : ∀ s ∈ Φ, s ⊆ F11.verts Φ := F11.Iso.subset_verts_of_isComplex Φ hΦ.1
  have hpush := F11.Iso.push_res Φ hsub
  -- the sphere moved to the finite vertex subtype
  have hS : IsHomologySphere (F11.Iso.res Φ) N := by
    have h := hΦ
    rw [← hpush] at h
    exact (F10.Stellar.push_isHomologySphere_iff _ _ N).1 h
  refine ⟨{x // x ∈ F11.verts Φ}, inferInstance, inferInstance, F11.Iso.res Φ,
    A₀.subtype (fun x => x ∈ F11.verts Φ), hS, ?_, ?_⟩
  · exact F16.Glue.simpIso_trans _ _ _
      (simpIso_induced_res Φ hΦ.1 hS.1 _ A₀ (fun x => Finset.mem_subtype)) h₀
  · refine F16.Glue.simpIso_trans _ _ _ (simpIso_induced_res Φ hΦ.1 hS.1 _ A₁ (fun x => ?_)) h₁
    rw [mem_compl_of_linearOrder, Finset.mem_subtype]
    have hx : x.1 ∈ A₀ ∪ A₁ := hcov x.2
    constructor
    · intro h
      rcases Finset.mem_union.1 hx with h' | h'
      · exact absurd h' h
      · exact h'
    · intro h h'
      exact Finset.disjoint_left.1 hdisj h' h

/--  Every vertex (atom) of the trace lies in one copy. -/
theorem verts_trace_subset (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (w : W) (π : XiVtx B ≃ XiVtx B)
    (hπ : ∀ c ∈ Xi cs χ ω k, ∀ v ∈ c, π v = xiT χ w v) :
    verts (orbitC (Xi cs χ ω k) π) ⊆
      halfAtoms (orbitC (Xi cs χ ω k) π) false ∪ halfAtoms (orbitC (Xi cs χ ω k) π) true := by
  intro A hA
  have hA' := hA
  rw [F16.verts_orbitC] at hA'
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hA'
  obtain ⟨haY, -, hinv, hmin⟩ := F16.OrbitApi.mem_atoms_iff.1 ha
  -- the part of the atom in the copy `X+` is a `π`-invariant face of `Ξ`
  have ha0Y : a.filter (fun v => v.half = false) ∈ Xi cs χ ω k :=
    F74.SphPerm.mem_Xi_of_subset cs χ ω k haY (Finset.filter_subset _ a)
  have ha0inv : (a.filter (fun v => v.half = false)).image π = a.filter (fun v => v.half = false) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨hva, hvh⟩ := Finset.mem_filter.1 hv
      refine Finset.mem_filter.2 ⟨?_, ?_⟩
      · rw [← hinv]
        exact Finset.mem_image_of_mem _ hva
      · rw [hπ a haY v hva, F74.Def.xiT_half cs χ w v]
        exact hvh
    · exact (Finset.card_image_of_injective _ π.injective).ge
  by_cases h0 : (a.filter (fun v => v.half = false)).Nonempty
  · -- by minimality the whole atom is in `X+`
    have heq := hmin _ ha0Y (Finset.filter_subset _ a) h0 ha0inv
    refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hA, fun v hv => ?_⟩)
    have hv' : v ∈ a.filter (fun v => v.half = false) := by
      rw [heq]
      exact hv
    exact (Finset.mem_filter.1 hv').2
  · -- no vertex of the atom is in `X+`
    refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hA, fun v hv => ?_⟩)
    have hvh : ¬ v.half = false := fun h => h0 ⟨v, Finset.mem_filter.2 ⟨hv, h⟩⟩
    cases hb : v.half
    · exact absurd hb hvh
    · rfl

end Sph

/--  The two classes of an orbit complex on `XiVtx B` are disjoint. -/
theorem disjoint_halfAtoms {B : Type} (Y : Finset (Finset (XiVtx B))) (T : XiVtx B → XiVtx B) :
    Disjoint (halfAtoms (orbitC Y T) false) (halfAtoms (orbitC Y T) true) := by
  unfold halfAtoms
  rw [Finset.disjoint_filter]
  intro A hA h0 h1
  rw [F16.verts_orbitC] at hA
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hA
  obtain ⟨v, hv⟩ := (F16.atoms_spec Y T a ha).2.1
  have e0 : v.half = false := h0 v hv
  have e1 : v.half = true := h1 v hv
  rw [e0] at e1
  exact Bool.false_ne_true e1

theorem sph_of_xi (hXI : XI) (hDec : DecorationExists) (hTr : TraceFan) (hFS : FanSphere) (hU1 : U1E)
    (hSym : XiSym) :
    ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M →
        ∀ (χ : Bicolouring cs) (w : W), F71.BothEig cs w → F71.SphAt cs χ w ((F71.eDim cs w : ℤ) - 1) := by
  intro B W _ _ M _ _ cs hM χ w _
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨k, hk⟩ := hDec B W M cs hM χ
  have hX : XIAt cs χ ω k := hXI B W M cs hM χ ω hω k hk
  have hS : XiSymAt cs χ ω k w := hSym B W M cs hM χ ω hω k hk w
  obtain ⟨π, hπ⟩ := F74.SphPerm.exists_perm_xiT cs χ ω k w hS
  have hfan := F74.Fan.xi_trace_fan hTr cs χ ω k hk hX w hS π hπ
  have hrow := F74.RowIso.traceIsRowAt cs χ ω k (hU1 B W M cs hM χ ω hω k hk) w π hπ
  have hsph := hFS ((B →₀ ℝ) × (B →₀ ℝ)) (AtomOf (XiVtx B)) (fixSigma cs w) (orbitSum (xiRay χ k))
    (orbitC (Xi cs χ ω k) π) hfan
  rw [F74.Def.finrank_fixSigma cs w] at hsph
  exact sphAt_of_sphere cs χ w (orbitC (Xi cs χ ω k) π) _ hsph _ _ (verts_trace_subset cs χ ω k w π hπ)
    (disjoint_halfAtoms _ _) hrow.1 hrow.2

end F74.Sph
