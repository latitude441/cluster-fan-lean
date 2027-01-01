/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P5c511c
public import Library.Steps.P5c511d
public import Library.Steps.P5p63t
public import Library.Steps.P5p63
public import Library.Steps.Sg3n
public import Library.Steps.P3htop

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P5C511I

open F1 F2 F16 F18 F75 Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `Σ_w`: the orbit complex of the action of `w` on the coset Coxeter complex. -/
noncomputable def SigW (Q : CoxFactor) (w : Q.G) [LinearOrder (CoxVertex Q.cs)] :
    Finset (Finset (AtomOf (CoxVertex Q.cs))) :=
  orbitC (coxeterComplex Q.cs) (coxAct Q.cs w (1 : Equiv.Perm Q.B) (fun _ _ => rfl))

/-- The vertices of `Σ_w` whose type has colour `b`. -/
noncomputable def atomsC (Q : CoxFactor) (w : Q.G) [LinearOrder (CoxVertex Q.cs)] (b : Bool) :
    Finset (AtomOf (CoxVertex Q.cs)) :=
  ((SigW Q w).biUnion id).filter fun a => ∀ v ∈ a.val, Q.chi.colour v.1 = b

/-- **Corollary 5.11 of the earlier paper on fixed complexes and folded associahedra, the regime without the eigenvalue `-1`.** -/
def UNIT_P5C511I : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G), P5P63.NoMinusOne Q.cs w → ∀ [LinearOrder (CoxVertex Q.cs)],
    (∀ F : Refl, SimpIso (Kfw Q.cs Q.chi F w) (induced (SigW Q w) (atomsC Q w (P5P63.jcol F)))) ∧
    Disjoint (atomsC Q w (P5P63.jcol Refl.S)) (atomsC Q w (P5P63.jcol Refl.SR)) ∧
    (∀ s ∈ SigW Q w, s ⊆ atomsC Q w (P5P63.jcol Refl.S) ∪ atomsC Q w (P5P63.jcol Refl.SR)) ∧
    (1 ≤ P5C511C.fixDim Q.cs w 1 →
      IsHomologySphere (SigW Q w) (P5C511C.fixDim Q.cs w 1 - 1) ∧
      (∀ i : ℤ, Nonempty (homology (Kfw Q.cs Q.chi Refl.S w) i ≃ₗ[ℤ]
        cohomology (Kfw Q.cs Q.chi Refl.SR w) (P5C511C.fixDim Q.cs w 1 - 2 - i))) ∧
      LCTRE.rchi (Kfw Q.cs Q.chi Refl.S w) =
        (-1 : ℤ) ^ (P5C511C.fixDim Q.cs w 1).toNat * LCTRE.rchi (Kfw Q.cs Q.chi Refl.SR w) ∧
      SG3N.NF Q Refl.S w = SG3N.NF Q Refl.SR w) ∧
    (P5C511C.fixDim Q.cs w 1 = 0 → ∀ F : Refl, Kfw Q.cs Q.chi F w = {∅})

end P5C511I

namespace HXP5C511IAux

open F1 F2 F16 F18 P5C511I

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

private theorem coxAct_one (Q : CoxFactor) (w : Q.G) (v : CoxVertex Q.cs) :
    F75.coxAct Q.cs w (1 : Equiv.Perm Q.B) (fun _ _ => rfl) v = ⟨v.1, w • v.2⟩ := by
  have hd : F75.diagHom Q.cs (1 : Equiv.Perm Q.B) (fun _ _ => rfl) = MonoidHom.id Q.G := by
    apply Q.cs.ext_simple
    intro i
    simp [F75.diagHom]
  rcases v with ⟨j, q⟩
  calc
    _ = (⟨j, QuotientGroup.mk (w * F75.diagHom Q.cs 1 (fun _ _ => rfl) q.out)⟩ : CoxVertex Q.cs) := rfl
    _ = (⟨j, QuotientGroup.mk (w * q.out)⟩ : CoxVertex Q.cs) :=
      congrArg (fun z : Q.G => (⟨j, QuotientGroup.mk (w * z)⟩ : CoxVertex Q.cs))
        (DFunLike.congr_fun hd q.out)
    _ = _ := congrArg (fun c : Q.G ⧸ maxParabolic Q.cs j => (⟨j, w • c⟩ : CoxVertex Q.cs))
      (Quotient.out_eq q)

private theorem sig_atom (Q : CoxFactor) (w : Q.G) [LinearOrder (CoxVertex Q.cs)]
    {s : Finset (CoxVertex Q.cs)}
    (hs : s ∈ atoms (coxeterComplex Q.cs)
      (F75.coxAct Q.cs w (1 : Equiv.Perm Q.B) (fun _ _ => rfl))) :
    ∃ v, s = {v} ∧ w • v.2 = v.2 := by
  classical
  let : DecidableEq (CoxVertex Q.cs) := (inferInstance : LinearOrder (CoxVertex Q.cs)).toDecidableEq
  obtain ⟨hsC, ⟨v, hv⟩, hstable, hmin⟩ := OrbitApi.mem_atoms_iff.mp hs
  have ht := OrbitApi.mem_of_image_eq hstable hv
  have hf : F75.coxAct Q.cs w (1 : Equiv.Perm Q.B) (fun _ _ => rfl) v = v := by
    apply coxeterComplex_colour_injective Q.cs s hsC _ ht _ hv
    rw [coxAct_one]
  have hsing := (coxeterComplex_isComplex Q.cs).2 s hsC {v} (Finset.singleton_subset_iff.mpr hv)
  have hs_eq : ({v} : Finset (CoxVertex Q.cs)) = s :=
    hmin {v} hsing (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
      (by rw [Finset.image_singleton, hf])
  rw [coxAct_one] at hf
  rcases v with ⟨j, q⟩
  exact ⟨⟨j, q⟩, hs_eq.symm, eq_of_heq (Sigma.mk.inj hf).2⟩

private theorem singleton_atom (Q : CoxFactor) (w : Q.G) [LinearOrder (CoxVertex Q.cs)]
    {v : CoxVertex Q.cs} (hv : ({v} : Finset (CoxVertex Q.cs)) ∈ coxeterComplex Q.cs)
    (hfix : w • v.2 = v.2) :
    ({v} : Finset (CoxVertex Q.cs)) ∈ atoms (coxeterComplex Q.cs)
      (F75.coxAct Q.cs w (1 : Equiv.Perm Q.B) (fun _ _ => rfl)) := by
  classical
  let : DecidableEq (CoxVertex Q.cs) := (inferInstance : LinearOrder (CoxVertex Q.cs)).toDecidableEq
  apply OrbitApi.mem_atoms_iff.mpr
  refine ⟨hv, Finset.singleton_nonempty v, ?_, ?_⟩
  · rw [Finset.image_singleton, coxAct_one, hfix]
  · intro t _ hsub hne _
    obtain ⟨x, hx⟩ := hne
    have hxv := Finset.mem_singleton.mp (hsub hx)
    exact le_antisymm hsub (Finset.singleton_subset_iff.mpr (hxv ▸ hx))

private theorem sig_vertex (Q : CoxFactor) (w : Q.G) [LinearOrder (CoxVertex Q.cs)]
    {s : Finset (AtomOf (CoxVertex Q.cs))} (hs : s ∈ SigW Q w)
    {a : AtomOf (CoxVertex Q.cs)} (ha : a ∈ s) :
    ∃ v, a.val = {v} ∧ w • v.2 = v.2 := by
  obtain ⟨t, ht, hta⟩ := Finset.mem_map.mp ((OrbitApi.mem_orbitC_iff.mp hs).1 ha)
  have he : t = a.val := congrArg AtomOf.val hta
  exact sig_atom Q w (he ▸ ht)

private theorem mem_colour (Q : CoxFactor) (w : Q.G) [LinearOrder (CoxVertex Q.cs)]
    {a : AtomOf (CoxVertex Q.cs)} {b : Bool} :
    a ∈ atomsC Q w b ↔ a ∈ (SigW Q w).biUnion id ∧ ∀ v ∈ a.val, Q.chi.colour v.1 = b := by
  unfold atomsC
  exact Finset.mem_filter

private theorem fixedSlice_iso (Q : CoxFactor) (w : Q.G) [LinearOrder (CoxVertex Q.cs)]
    (F : Refl) :
    SimpIso (P5P63.fixedSlice Q.cs Q.chi F w) (induced (SigW Q w) (atomsC Q w (P5P63.jcol F))) := by
  classical
  let : DecidableEq (CoxVertex Q.cs) := (inferInstance : LinearOrder (CoxVertex Q.cs)).toDecidableEq
  let e : CoxVertex Q.cs ↪ AtomOf (CoxVertex Q.cs) :=
    ⟨fun v => ⟨{v}⟩, fun _ _ h => Finset.singleton_inj.mp (AtomOf.mk.inj h)⟩
  let X := P5P63.fixedSlice Q.cs Q.chi F w
  have hX (s : Finset (CoxVertex Q.cs)) :
      s ∈ X ↔ (s ∈ coxeterComplex Q.cs ∧ ∀ v ∈ s, Q.chi.colour v.1 = P5P63.jcol F) ∧
        ∀ v ∈ s, w • v.2 = v.2 := by
    simp only [X, P5P63.fixedSlice, P5P63.sliceP63, Finset.mem_filter]
  have hCX := coxeterComplex_isComplex Q.cs
  have hcomplex : IsComplex X := by
    refine ⟨(hX _).mpr ⟨⟨hCX.1, by simp⟩, by simp⟩, ?_⟩
    intro s hs t hts
    obtain ⟨⟨hsC, hsCol⟩, hsFix⟩ := (hX s).mp hs
    exact (hX t).mpr ⟨⟨hCX.2 s hsC t hts, fun v hv => hsCol v (hts hv)⟩,
      fun v hv => hsFix v (hts hv)⟩
  have hfaces : X.image (Finset.map e) = induced (SigW Q w) (atomsC Q w (P5P63.jcol F)) := by
    ext A
    rw [Finset.mem_image, F1.induced, Finset.mem_filter]
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨⟨hsC, hsCol⟩, hsFix⟩ := (hX s).mp hs
      have hUnion : (s.map e).biUnion AtomOf.val = s := by
        ext v
        constructor
        · intro hv
          obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.mp hv
          obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
          change v ∈ ({x} : Finset (CoxVertex Q.cs)) at hva
          rw [Finset.mem_singleton.mp hva]
          exact hx
        · intro hv
          exact Finset.mem_biUnion.mpr ⟨e v, Finset.mem_map.mpr ⟨v, hv, rfl⟩,
            Finset.mem_singleton_self v⟩
      have hSig : s.map e ∈ SigW Q w := by
        apply OrbitApi.mem_orbitC_iff.mpr
        refine ⟨?_, ?_⟩
        · intro a ha
          obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ha
          have hvC := hCX.2 s hsC {v} (Finset.singleton_subset_iff.mpr hv)
          exact Finset.mem_map.mpr ⟨{v}, singleton_atom Q w hvC (hsFix v hv), rfl⟩
        · rw [hUnion]
          exact hsC
      refine ⟨hSig, fun a ha => (mem_colour Q w).mpr ⟨Finset.mem_biUnion.mpr ⟨_, hSig, ha⟩, ?_⟩⟩
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ha
      intro x hx
      change x ∈ ({v} : Finset (CoxVertex Q.cs)) at hx
      rw [Finset.mem_singleton.mp hx]
      exact hsCol v hv
    · rintro ⟨hSig, hCol⟩
      let s := A.biUnion AtomOf.val
      have hsing (a : AtomOf (CoxVertex Q.cs)) (ha : a ∈ A) :=
        sig_vertex Q w hSig ha
      refine ⟨s, (hX s).mpr ⟨⟨(OrbitApi.mem_orbitC_iff.mp hSig).2, ?_⟩, ?_⟩, ?_⟩
      · intro v hv
        obtain ⟨a, ha, hv⟩ := Finset.mem_biUnion.mp hv
        exact ((mem_colour Q w).mp (hCol ha)).2 v hv
      · intro v hv
        obtain ⟨a, ha, hv⟩ := Finset.mem_biUnion.mp hv
        obtain ⟨x, hx, hfix⟩ := hsing a ha
        rw [hx, Finset.mem_singleton] at hv
        subst v
        exact hfix
      · ext a
        rw [Finset.mem_map]
        constructor
        · rintro ⟨v, hv, rfl⟩
          obtain ⟨b, hb, hv⟩ := Finset.mem_biUnion.mp hv
          obtain ⟨x, hx, _⟩ := hsing b hb
          rw [hx, Finset.mem_singleton] at hv
          subst v
          have he : e x = b := (congrArg AtomOf.mk hx).symm
          rw [he]
          exact hb
        · intro ha
          obtain ⟨x, hx, _⟩ := hsing a ha
          exact ⟨x, Finset.mem_biUnion.mpr ⟨a, ha, hx.symm ▸ Finset.mem_singleton_self x⟩,
            (congrArg AtomOf.mk hx).symm⟩
  rw [← hfaces]
  exact F11.Iso.simpIso_image e X hcomplex

theorem colour_iso (Q : CoxFactor) (w : Q.G) [LinearOrder (CoxVertex Q.cs)]
    (hw : P5P63.NoMinusOne Q.cs w) (F : Refl) :
    SimpIso (Kfw Q.cs Q.chi F w) (induced (SigW Q w) (atomsC Q w (P5P63.jcol F))) := by
  obtain ⟨e, he, _⟩ := P5P63T.unitProof_P5P63T Q.B Q.G Q.M Q.cs Q.irr Q.chi F w hw
  exact Glue.simpIso_trans _ _ _ ⟨e, he⟩ (fixedSlice_iso Q w F)

theorem colour_disjoint (Q : CoxFactor) (w : Q.G) [LinearOrder (CoxVertex Q.cs)] :
    Disjoint (atomsC Q w (P5P63.jcol Refl.S)) (atomsC Q w (P5P63.jcol Refl.SR)) := by
  refine Finset.disjoint_left.mpr fun a ha hb => ?_
  obtain ⟨hverts, ha⟩ := (mem_colour Q w).mp ha
  obtain ⟨s, hs, has⟩ := Finset.mem_biUnion.mp hverts
  obtain ⟨v, hv, _⟩ := sig_vertex Q w hs has
  have hmem : v ∈ a.val := hv.symm ▸ Finset.mem_singleton_self v
  have hn := ha v hmem
  have hp := ((mem_colour Q w).mp hb).2 v hmem
  rw [hn] at hp
  contradiction

theorem colour_cover (Q : CoxFactor) (w : Q.G) [LinearOrder (CoxVertex Q.cs)] :
    ∀ s ∈ SigW Q w, s ⊆ atomsC Q w (P5P63.jcol Refl.S) ∪ atomsC Q w (P5P63.jcol Refl.SR) := by
  intro s hs a ha
  obtain ⟨v, hv, _⟩ := sig_vertex Q w hs ha
  have hverts : a ∈ (SigW Q w).biUnion id := Finset.mem_biUnion.mpr ⟨s, hs, ha⟩
  cases hc : Q.chi.colour v.1
  · exact Finset.mem_union_left _ ((mem_colour Q w).mpr ⟨hverts, by simp [hv, P5P63.jcol, hc]⟩)
  · exact Finset.mem_union_right _ ((mem_colour Q w).mpr ⟨hverts, by simp [hv, P5P63.jcol, hc]⟩)

theorem fixed_sphere (Q : CoxFactor) (w : Q.G) [LinearOrder (CoxVertex Q.cs)] :
    IsHomologySphere (SigW Q w) (P5C511C.fixDim Q.cs w 1 - 1) :=
  F75.fixedFan_isHomologySphere Q.cs w 1 (fun _ _ => rfl)

private theorem push_cohomology {V W : Type} [LinearOrder V] [LinearOrder W] (f : V ↪o W)
    (X : Finset (Finset V)) (i : ℤ) :
    Nonempty (cohomology (F10.push f X) i ≃ₗ[ℤ] cohomology X i) := by
  let e (j : ℤ) := F10.Stellar.pchainEquiv f X j
  have h (m n : ℤ) (φ : Cochains (F10.push f X) m) :
      (e n).symm.dualMap (cobd (F10.push f X) m n φ) = cobd X m n ((e m).symm.dualMap φ) := by
    refine LinearMap.ext fun x => ?_
    simp only [LinearEquiv.dualMap_apply, cobd, LinearMap.dualMap_apply]
    have he : e m (bd (F10.push f X) n m ((e n).symm x)) = bd X n m x := by
      simpa only [e, LinearEquiv.apply_symm_apply] using
        F10.Stellar.bd_pchainEquiv f X n m ((e n).symm x)
    rw [← he, LinearEquiv.symm_apply_apply]
  exact F4.RelChain.homologyLike_equiv _ _ _ _ ((e (i - 1)).symm.dualMap)
    ((e i).symm.dualMap) ((e (i + 1)).symm.dualMap) (h (i - 1) i) (h i (i + 1))

private theorem simpIso_cohomology {V W : Type} [LinearOrder V] [LinearOrder W]
    {X : Finset (Finset V)} {Y : Finset (Finset W)} (h : SimpIso X Y) (i : ℤ) :
    Nonempty (cohomology X i ≃ₗ[ℤ] cohomology Y i) := by
  obtain ⟨e, he⟩ := (Glue.simpIso_iff_F11 X Y).mp h
  obtain ⟨hX, hY, he⟩ := (F11.Iso.isSimpIsoMap_iff_relabel X Y e).mp he
  have h₁ := push_cohomology (OrderEmbedding.subtype (· ∈ F11.verts X)) (F11.Iso.res X) i
  have h₃ := push_cohomology (OrderEmbedding.subtype (· ∈ F11.verts Y)) (F11.Iso.res Y) i
  have h₂ := F4.RelChain.relabel_cohomology' e (F11.Iso.res X) i
  rw [F11.Iso.push_res X hX] at h₁
  rw [F11.Iso.push_res Y hY] at h₃
  rw [he] at h₂
  obtain ⟨e₁⟩ := h₁
  obtain ⟨e₂⟩ := h₂
  obtain ⟨e₃⟩ := h₃
  exact ⟨e₁.trans (e₂.trans e₃.symm)⟩

theorem colour_duality (Q : CoxFactor) (w : Q.G) [LinearOrder (CoxVertex Q.cs)]
    (hw : P5P63.NoMinusOne Q.cs w) (hd : 1 ≤ P5C511C.fixDim Q.cs w 1) (i : ℤ) :
    Nonempty (homology (Kfw Q.cs Q.chi Refl.S w) i ≃ₗ[ℤ]
      cohomology (Kfw Q.cs Q.chi Refl.SR w) (P5C511C.fixDim Q.cs w 1 - 2 - i)) := by
  have hs := Glue.simpIso_homIso _ _ (colour_iso Q w hw Refl.S)
  obtain ⟨e₁⟩ := hs.2 i
  obtain ⟨e₂⟩ := P5C511C.unitProof_P5C511C.2.2 Q.B Q.G Q.M Q.cs w 1 (fun _ _ => rfl) hd
    (atomsC Q w (P5P63.jcol Refl.S)) (atomsC Q w (P5P63.jcol Refl.SR))
    (colour_disjoint Q w) (colour_cover Q w) i
  obtain ⟨e₃⟩ := simpIso_cohomology (colour_iso Q w hw Refl.SR)
    (P5C511C.fixDim Q.cs w 1 - 2 - i)
  exact ⟨e₁.trans (e₂.trans e₃.symm)⟩

theorem colour_face_card (Q : CoxFactor) (w : Q.G) [LinearOrder (CoxVertex Q.cs)]
    (hw : P5P63.NoMinusOne Q.cs w) (F : Refl) :
    ∀ s ∈ Kfw Q.cs Q.chi F w, (s.card : ℤ) ≤ P5C511C.fixDim Q.cs w 1 := by
  have h := colour_iso Q w hw F
  obtain ⟨e, he⟩ := (Glue.simpIso_iff_F11 _ _).mp h
  intro s hs
  obtain ⟨ht, hcard⟩ := (F11.Iso.faces_onto_of_map _ _ e he).1 s hs
  have htSig : F11.imageFace _ _ e s ∈ SigW Q w := (Finset.mem_filter.mp ht).1
  have hmax := F1.Sphere.sphere_card_le _ _ (fixed_sphere Q w) _ htSig
  rw [hcard] at hmax
  omega

theorem colour_zero (Q : CoxFactor) (w : Q.G) [LinearOrder (CoxVertex Q.cs)]
    (hw : P5P63.NoMinusOne Q.cs w) (hd : P5C511C.fixDim Q.cs w 1 = 0) (F : Refl) :
    Kfw Q.cs Q.chi F w = {∅} := by
  have h := colour_iso Q w hw F
  have hK := (Glue.simpIso_isComplex _ _ h).mpr
    (F1.Sphere.isComplex_induced _ _ (fixed_sphere Q w).1)
  ext s
  rw [Finset.mem_singleton]
  constructor
  · intro hs
    have hb := colour_face_card Q w hw F s hs
    exact Finset.card_eq_zero.mp (by omega)
  · rintro rfl
    exact hK.1

section Euler

open Module
open scoped BigOperators

variable {V : Type} [LinearOrder V]

private theorem finrank_middle {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module.Finite ℤ B] (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C) (h : ∀ x, g (f x) = 0) :
    finrank ℤ B = finrank ℤ (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype) +
      (finrank ℤ (LinearMap.range f) + finrank ℤ (LinearMap.range g)) := by
  have hfg : LinearMap.range f ≤ LinearMap.ker g := by
    rintro _ ⟨x, rfl⟩
    exact LinearMap.mem_ker.mpr (h x)
  have hg := (LinearMap.ker g).finrank_quotient_add_finrank
  rw [g.quotKerEquivRange.finrank_eq] at hg
  have hf := ((LinearMap.range f).comap (LinearMap.ker g).subtype).finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe hfg).finrank_eq] at hf
  omega

private theorem endpoint_boundaries (X : Finset (Finset V)) (N : ℕ)
    (hX : ∀ s ∈ X, s.card ≤ N) :
    bd X (-1) (-2) = 0 ∧ bd X (N : ℤ) ((N : ℤ) - 1) = 0 := by
  constructor
  · apply LinearMap.ext
    intro x
    funext t
    have := F1.Sphere.isEmpty_faces_of_lt X (-2) (by omega)
    exact isEmptyElim t
  · apply LinearMap.ext
    intro x
    have : IsEmpty (faces X (N : ℤ)) := ⟨fun s => by
      obtain ⟨hs, hc⟩ := Finset.mem_filter.mp s.property
      have hb := hX s.val hs
      omega⟩
    rw [show x = 0 from Subsingleton.elim _ _, map_zero, LinearMap.zero_apply]

omit [LinearOrder V] in
private theorem rchi_faces (X : Finset (Finset V)) (N : ℕ) (hX : ∀ s ∈ X, s.card ≤ N) :
    LCTRE.rchi X = ∑ k ∈ Finset.range (N + 1), -((-1 : ℤ) ^ k) * (faces X ((k : ℤ) - 1)).card := by
  classical
  have hin : ∀ s ∈ X, s.card ∈ Finset.range (N + 1) :=
    fun s hs => Finset.mem_range.mpr (Nat.lt_succ_of_le (hX s hs))
  unfold LCTRE.rchi
  rw [← Finset.sum_fiberwise_of_maps_to hin (fun s => -((-1 : ℤ) ^ s.card))]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hfaces : X.filter (fun s => s.card = k) = faces X ((k : ℤ) - 1) := by
    ext s
    simp [F1.faces]
  calc
    _ = ∑ _s ∈ X.filter (fun s => s.card = k), -((-1 : ℤ) ^ k) := by
      exact Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).2]
    _ = _ := by rw [Finset.sum_const, hfaces, nsmul_eq_mul, mul_comm]

private theorem alternating_pairs (r : ℕ → ℤ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (r k + r (k + 1))) =
      r 0 - (-1 : ℤ) ^ n * r n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

omit [LinearOrder V] in
private theorem rchi_of_middle_ranks (X : Finset (Finset V)) (N : ℕ)
    (hX : ∀ s ∈ X, s.card ≤ N) (b r : ℕ → ℤ) (h₀ : r 0 = 0) (hN : r (N + 1) = 0)
    (h : ∀ k : ℕ, ((faces X ((k : ℤ) - 1)).card : ℤ) = b k + (r k + r (k + 1))) :
    LCTRE.rchi X = ∑ k ∈ Finset.range (N + 1), -((-1 : ℤ) ^ k) * b k := by
  rw [rchi_faces X N hX]
  have hz := alternating_pairs r (N + 1)
  rw [h₀, hN, mul_zero, sub_zero] at hz
  have hsum : (∑ k ∈ Finset.range (N + 1), -((-1 : ℤ) ^ k) * (r k + r (k + 1))) = 0 := by
    simp only [neg_mul, Finset.sum_neg_distrib, hz, neg_zero]
  calc
    _ = ∑ k ∈ Finset.range (N + 1), -((-1 : ℤ) ^ k) * (b k + (r k + r (k + 1))) :=
      Finset.sum_congr rfl fun k _ => by rw [h k]
    _ = (∑ k ∈ Finset.range (N + 1), -((-1 : ℤ) ^ k) * b k) +
        (∑ k ∈ Finset.range (N + 1), -((-1 : ℤ) ^ k) * (r k + r (k + 1))) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => mul_add _ _ _
    _ = _ := by rw [hsum, add_zero]

private theorem rchi_homology (X : Finset (Finset V)) (hC : IsComplex X) (N : ℕ)
    (hX : ∀ s ∈ X, s.card ≤ N) :
    LCTRE.rchi X = ∑ k ∈ Finset.range (N + 1), -((-1 : ℤ) ^ k) *
      (finrank ℤ (homology X ((k : ℤ) - 1)) : ℤ) := by
  obtain ⟨hb, ht⟩ := endpoint_boundaries X N hX
  let r (i : ℤ) : ℕ := finrank ℤ (LinearMap.range (bd X i (i - 1)))
  refine rchi_of_middle_ranks X N hX _ (fun k => (r ((k : ℤ) - 1) : ℤ)) ?_ ?_ ?_
  · change (r (-1) : ℤ) = 0
    simp [r, hb]
  · have he : ((N + 1 : ℕ) : ℤ) - 1 = N := by omega
    rw [he]
    simp [r, ht]
  · intro k
    have he : ((k + 1 : ℕ) : ℤ) - 1 = ((k : ℤ) - 1) + 1 := by omega
    rw [he]
    let i : ℤ := (k : ℤ) - 1
    change _ = (finrank ℤ (homology X i) : ℤ) + (r i + r (i + 1) : ℤ)
    have hr := finrank_middle (bd X (i + 1) i) (bd X i (i - 1))
      (F8.BR.bdBd X hC.2 (i + 1) i (i - 1))
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hr
    have hR : r (i + 1) = finrank ℤ (LinearMap.range (bd X (i + 1) i)) :=
      congrArg (fun j : ℤ => finrank ℤ (LinearMap.range (bd X (i + 1) j))) (by omega : i + 1 - 1 = i)
    have hr' : (faces X i).card = finrank ℤ (homology X i) + (r (i + 1) + r i) := by
      rw [hR]
      exact hr
    exact_mod_cast (show (faces X i).card = finrank ℤ (homology X i) + (r i + r (i + 1)) from by omega)

private theorem rchi_cohomology (X : Finset (Finset V)) (hC : IsComplex X) (N : ℕ)
    (hX : ∀ s ∈ X, s.card ≤ N) :
    LCTRE.rchi X = ∑ k ∈ Finset.range (N + 1), -((-1 : ℤ) ^ k) *
      (finrank ℤ (cohomology X ((k : ℤ) - 1)) : ℤ) := by
  obtain ⟨hb, ht⟩ := endpoint_boundaries X N hX
  have hdual_zero {A B : Type} [AddCommGroup A] [AddCommGroup B] :
      (0 : A →ₗ[ℤ] B).dualMap = 0 := by
    refine LinearMap.ext fun f => LinearMap.ext fun x => ?_
    simp [LinearMap.dualMap_apply]
  let r (i : ℤ) : ℕ := finrank ℤ (LinearMap.range (cobd X (i - 1) i))
  refine rchi_of_middle_ranks X N hX _ (fun k => (r ((k : ℤ) - 1) : ℤ)) ?_ ?_ ?_
  · change (finrank ℤ (LinearMap.range (bd X (-1) (-2)).dualMap) : ℤ) = 0
    rw [hb, hdual_zero]
    simp
  · have he : ((N + 1 : ℕ) : ℤ) - 1 = N := by omega
    rw [he]
    change (finrank ℤ (LinearMap.range (bd X (N : ℤ) ((N : ℤ) - 1)).dualMap) : ℤ) = 0
    rw [ht, hdual_zero]
    simp
  · intro k
    have he : ((k + 1 : ℕ) : ℤ) - 1 = ((k : ℤ) - 1) + 1 := by omega
    rw [he]
    let i : ℤ := (k : ℤ) - 1
    change _ = (finrank ℤ (cohomology X i) : ℤ) + (r i + r (i + 1) : ℤ)
    have hzero (f : Cochains X (i - 1)) : cobd X i (i + 1) (cobd X (i - 1) i f) = 0 := by
      refine LinearMap.ext fun x => ?_
      simp only [cobd, LinearMap.dualMap_apply, F8.BR.bdBd X hC.2, map_zero, LinearMap.zero_apply]
    have hr := finrank_middle (cobd X (i - 1) i) (cobd X i (i + 1)) hzero
    rw [F4.TopDual.finrank_dual_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hr
    have hR : r (i + 1) = finrank ℤ (LinearMap.range (cobd X i (i + 1))) :=
      congrArg (fun j : ℤ => finrank ℤ (LinearMap.range (cobd X j (i + 1)))) (by omega : i + 1 - 1 = i)
    rw [hR]
    exact_mod_cast hr

private theorem rchi_duality {W : Type} [LinearOrder W] (X : Finset (Finset V)) (Y : Finset (Finset W))
    (hX : IsComplex X) (hY : IsComplex Y) (N : ℕ) (hXN : ∀ s ∈ X, s.card ≤ N)
    (hYN : ∀ s ∈ Y, s.card ≤ N)
    (h : ∀ i : ℤ, Nonempty (homology X i ≃ₗ[ℤ] cohomology Y ((N : ℤ) - 2 - i))) :
    LCTRE.rchi X = (-1 : ℤ) ^ N * LCTRE.rchi Y := by
  rw [rchi_homology X hX N hXN, rchi_cohomology Y hY N hYN]
  let f (k : ℕ) := -((-1 : ℤ) ^ k) * (finrank ℤ (cohomology Y ((k : ℤ) - 1)) : ℤ)
  change _ = (-1 : ℤ) ^ N * ∑ k ∈ Finset.range (N + 1), f k
  rw [← Finset.sum_range_reflect f (N + 1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkN : k ≤ N := by
    have := Finset.mem_range.mp hk
    omega
  obtain ⟨e⟩ := h ((k : ℤ) - 1)
  have hdeg : (N : ℤ) - 2 - ((k : ℤ) - 1) = ((N - k : ℕ) : ℤ) - 1 := by omega
  rw [hdeg] at e
  rw [e.finrank_eq, Nat.add_sub_cancel]
  have hp : (-1 : ℤ) ^ N = (-1 : ℤ) ^ k * (-1 : ℤ) ^ (N - k) := by
    rw [← pow_add, add_comm k, Nat.sub_add_cancel hkN]
  have hsq : (-1 : ℤ) ^ (N - k) * (-1 : ℤ) ^ (N - k) = 1 := by
    rw [← mul_pow]
    norm_num
  unfold f
  rw [hp]
  linear_combination ((-1 : ℤ) ^ k * (finrank ℤ (cohomology Y (((N - k : ℕ) : ℤ) - 1)) : ℤ)) * hsq

theorem colour_rchi (Q : CoxFactor) (w : Q.G) [LinearOrder (CoxVertex Q.cs)]
    (hw : P5P63.NoMinusOne Q.cs w) (hd : 1 ≤ P5C511C.fixDim Q.cs w 1) :
    LCTRE.rchi (Kfw Q.cs Q.chi Refl.S w) =
      (-1 : ℤ) ^ (P5C511C.fixDim Q.cs w 1).toNat * LCTRE.rchi (Kfw Q.cs Q.chi Refl.SR w) := by
  have hcomplex (F : Refl) : IsComplex (Kfw Q.cs Q.chi F w) := by
    exact (Glue.simpIso_isComplex _ _ (colour_iso Q w hw F)).mpr
      (F1.Sphere.isComplex_induced _ _ (fixed_sphere Q w).1)
  let N := (P5C511C.fixDim Q.cs w 1).toNat
  have hN : (N : ℤ) = P5C511C.fixDim Q.cs w 1 := Int.toNat_of_nonneg (by omega)
  have hcard (F : Refl) (s) (hs : s ∈ Kfw Q.cs Q.chi F w) : s.card ≤ N := by
    have hb := colour_face_card Q w hw F s hs
    omega
  refine rchi_duality _ _ (hcomplex Refl.S) (hcomplex Refl.SR) N (hcard Refl.S) (hcard Refl.SR) ?_
  intro i
  rw [hN]
  exact colour_duality Q w hw hd i

private theorem nf_eq_abs (Q : CoxFactor) (F : Refl) (w : Q.G) :
    SG3N.NF Q F w = |(LCTRE.rchi (Kfw Q.cs Q.chi F w) : ℚ)| := by
  have h := SG3N.unitProof_SG3N.2 Q F w
  rw [← abs_of_nonneg h]
  have hsg : |LTJ.sg (SG3N.rJ Q F w - 1)| = 1 := by
    rcases mul_self_eq_one_iff.mp (HXLTJAux.sg_sq (SG3N.rJ Q F w - 1)) with hs | hs <;>
      rw [hs] <;> norm_num
  unfold SG3N.NF
  rw [abs_mul, hsg, one_mul]

theorem colour_nf (Q : CoxFactor) (w : Q.G) [LinearOrder (CoxVertex Q.cs)]
    (hw : P5P63.NoMinusOne Q.cs w) (hd : 1 ≤ P5C511C.fixDim Q.cs w 1) :
    SG3N.NF Q Refl.S w = SG3N.NF Q Refl.SR w := by
  rw [nf_eq_abs, nf_eq_abs]
  have h := congrArg (fun z : ℤ => (z : ℚ)) (colour_rchi Q w hw hd)
  push_cast at h
  rw [h, abs_mul, abs_pow]
  simp

end Euler

end HXP5C511IAux

theorem P5C511I.unitProof_P5C511I : P5C511I.UNIT_P5C511I := by
  intro Q w hw _
  refine ⟨HXP5C511IAux.colour_iso Q w hw, HXP5C511IAux.colour_disjoint Q w, HXP5C511IAux.colour_cover Q w,
    ?_, fun h => HXP5C511IAux.colour_zero Q w hw h⟩
  intro h
  exact ⟨HXP5C511IAux.fixed_sphere Q w, HXP5C511IAux.colour_duality Q w hw h,
    HXP5C511IAux.colour_rchi Q w hw h, HXP5C511IAux.colour_nf Q w hw h⟩
