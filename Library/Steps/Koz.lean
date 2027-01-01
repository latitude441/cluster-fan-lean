/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.ThirdParty.PaperLib.AlgebraicTopology.SimplicialComplex.ShellableHomotopy
import all Library.ThirdParty.PaperLib.AlgebraicTopology.SimplicialComplex.Shellability
public import Library.ThirdParty.PaperLib.AlgebraicTopology.SimplicialComplex.ShellableHomotopy
public import Library.Steps.P1lvb2
public import Library.Steps.Sphk
public import Library.Steps.P4rkz

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped ContinuousMap

namespace KOZ

open F1 F16

/-- this number is the rank of the top reduced integral homology of `Y`; and such an `M` exists. -/
def SHELLWEDGE : Prop :=
  ∀ (V : Type) [LinearOrder V] (Y : Finset (Finset V)) (N : ℕ) (Fc : ℕ → Finset V) (d : ℕ),
    SHL.IsShelling Y N Fc → (d : ℤ) = dim Y →
      (∃ M : AbstractSimplicialComplex (P1LVB2.Vtx Y), P1LVB2.FacesAgree Y M) ∧
      LCTRE.Nsph (fun k : Fin N => Fc k) = Module.finrank ℤ (homology Y (dim Y)) ∧
      ∀ M : AbstractSimplicialComplex (P1LVB2.Vtx Y), P1LVB2.FacesAgree Y M →
        Nonempty (M.Realization ≃ₕ TopCat.sphereBouquet (LCTRE.Nsph (fun k : Fin N => Fc k)) d)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- (T) the earlier paper on fixed complexes and reflection traces, Theorem 2.2 (a), homotopy form: and such an abstract simplicial complex exists. -/
def CPFWEDGE : Prop :=
  ∀ Q : F18.CoxFactor,
    (∃ M : AbstractSimplicialComplex (P1LVB2.Vtx (cpf Q.cs Q.chi)), P1LVB2.FacesAgree (cpf Q.cs Q.chi) M) ∧
    ∀ M : AbstractSimplicialComplex (P1LVB2.Vtx (cpf Q.cs Q.chi)), P1LVB2.FacesAgree (cpf Q.cs Q.chi) M →
      Nonempty (M.Realization ≃ₕ
        TopCat.sphereBouquet ((orderOf (Q.chi.prod true * Q.chi.prod false) + 1) ^ Fintype.card Q.B)
          (Fintype.card Q.B - 1))

/-- (S) the earlier paper on fixed complexes and reflection traces, the sphere count of the paragraph on `N_F(w)`: for every finite irreducible Coxeter system with a
bicolouring, `F` and `w`, `K(F, w)` has a shelling, and for every shelling, when `dim K(F, w) = d ≥ 0`, the realization of
`K(F, w)` read on its vertices is homotopy equivalent to a wedge of `N_F(w)` spheres of dimension `d`, `N_F(w)` read off the
shelling (`Nsph`: the facets whose least new face is the whole facet); and `K(F, w)` read on its vertices exists. -/
def KFWWEDGE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M →
    ∀ (χ : Bicolouring cs) (F : Refl) (w : W),
      (∃ (N : ℕ) (Fc : ℕ → Finset (AtomOf (CPFVtx B))), SHL.IsShelling (Kfw cs χ F w) N Fc) ∧
      ∀ (N : ℕ) (Fc : ℕ → Finset (AtomOf (CPFVtx B))), SHL.IsShelling (Kfw cs χ F w) N Fc →
        (∃ K : AbstractSimplicialComplex (P1LVB2.Vtx (Kfw cs χ F w)), P1LVB2.FacesAgree (Kfw cs χ F w) K) ∧
        ∀ d : ℕ, (d : ℤ) = dim (Kfw cs χ F w) →
          ∀ K : AbstractSimplicialComplex (P1LVB2.Vtx (Kfw cs χ F w)), P1LVB2.FacesAgree (Kfw cs χ F w) K →
            Nonempty (K.Realization ≃ₕ TopCat.sphereBouquet (LCTRE.Nsph (fun k : Fin N => Fc k)) d)

def UNIT_KOZ : Prop := SHELLWEDGE ∧ CPFWEDGE ∧ KFWWEDGE

end KOZ

namespace HXKOZAux

open F1 F16

section Generic

variable {V : Type} [LinearOrder V]

/-- The facets of a shelling, read on the vertex type of the complex. -/
noncomputable def fac (Y : Finset (Finset V)) (N : ℕ) (Fc : ℕ → Finset V) (k : Fin N) : Finset (P1LVB2.Vtx Y) := by
  classical
  exact (Fc k).subtype (fun v => ({v} : Finset V) ∈ Y)

theorem mem_fac {Y : Finset (Finset V)} {N : ℕ} {Fc : ℕ → Finset V} {k : Fin N} {a : P1LVB2.Vtx Y} :
    a ∈ fac Y N Fc k ↔ (a : V) ∈ Fc k := by
  classical
  unfold fac
  simp [Finset.mem_subtype]

theorem verts_of_shelling {Y : Finset (Finset V)} {N : ℕ} {Fc : ℕ → Finset V} (h : SHL.IsShelling Y N Fc)
    (k : ℕ) (hk : k < N) : ∀ v ∈ Fc k, ({v} : Finset V) ∈ Y := by
  intro v hv
  exact (h.2.1 {v}).2 ⟨k, hk, Finset.singleton_subset_iff.mpr hv⟩

theorem map_fac {Y : Finset (Finset V)} {N : ℕ} {Fc : ℕ → Finset V} (h : SHL.IsShelling Y N Fc) (k : Fin N) :
    (fac Y N Fc k).map (Function.Embedding.subtype _) = Fc k := by
  ext v
  simp only [Finset.mem_map, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact mem_fac.mp ha
  · intro hv
    exact ⟨⟨v, verts_of_shelling h k k.2 v hv⟩, mem_fac.mpr hv, rfl⟩

theorem card_fac {Y : Finset (Finset V)} {N : ℕ} {Fc : ℕ → Finset V} (h : SHL.IsShelling Y N Fc) (k : Fin N) :
    (fac Y N Fc k).card = (Fc k).card := by
  rw [← map_fac h k, Finset.card_map]

theorem subset_fac_iff {Y : Finset (Finset V)} {N : ℕ} {Fc : ℕ → Finset V} (h : SHL.IsShelling Y N Fc)
    (k : Fin N) (s : Finset (P1LVB2.Vtx Y)) :
    s ⊆ fac Y N Fc k ↔ s.map (Function.Embedding.subtype _) ⊆ Fc k := by
  rw [← map_fac h k, Finset.map_subset_map]

/-- The shelling, read on the vertices, is a shelling order of PaperLib. -/
theorem isShellingOrder {Y : Finset (Finset V)} {N : ℕ} {Fc : ℕ → Finset V} (h : SHL.IsShelling Y N Fc) (d : ℕ)
    (hd : (d : ℤ) = dim Y) : PreAbstractSimplicialComplex.IsShellingOrder d (fac Y N Fc) := by
  refine ⟨fun j => ?_, fun i j hij => ?_⟩
  · have hc := h.2.2.1 j j.2
    rw [card_fac h j]
    omega
  · obtain ⟨_, k, hk, hsub, x, hx, heq⟩ := (h.2.2.2 i j hij j.2)
    have hkN : k < N := lt_trans hk j.2
    refine ⟨⟨k, hkN⟩, ⟨x, verts_of_shelling h j j.2 x hx⟩, ?_, mem_fac.mpr hx, ?_, ?_⟩
    · exact Fin.mk_lt_of_lt_val hk
    · intro a ha
      have hi : (a : V) ∈ Fc i := mem_fac.mp ha.1
      have hj : (a : V) ∈ Fc j := mem_fac.mp ha.2
      exact ⟨mem_fac.mpr (hsub (Finset.mem_inter.mpr ⟨hi, hj⟩)), ha.2⟩
    · ext a
      simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_sdiff, Set.mem_singleton_iff]
      rw [mem_fac, mem_fac]
      have key : (a : V) ∈ Fc k ∩ Fc j ↔ (a : V) ∈ (Fc j).erase x := by rw [heq]
      rw [Finset.mem_inter, Finset.mem_erase] at key
      rw [key]
      constructor
      · rintro ⟨hne, hj⟩
        exact ⟨hj, fun hax => hne (by rw [hax])⟩
      · rintro ⟨hj, hne⟩
        exact ⟨fun hax => hne (Subtype.ext hax), hj⟩

/-- The complex read on its vertices is generated by the facets of the shelling. -/
theorem eq_ofFacets {Y : Finset (Finset V)} {N : ℕ} {Fc : ℕ → Finset V} (h : SHL.IsShelling Y N Fc)
    (M : AbstractSimplicialComplex (P1LVB2.Vtx Y)) (hM : P1LVB2.FacesAgree Y M) :
    M.toPreAbstractSimplicialComplex = PreAbstractSimplicialComplex.ofFacets (fac Y N Fc) := by
  cases M with
  | mk P hsing =>
    cases P with
    | mk fcs hlow =>
      have hM' : ∀ σ, σ ∈ fcs ↔ σ.Nonempty ∧ σ.map (Function.Embedding.subtype _) ∈ Y := hM
      show PreAbstractSimplicialComplex.mk fcs hlow = _
      have hf : fcs = (PreAbstractSimplicialComplex.ofFacets (fac Y N Fc)).faces := by
        ext σ
        rw [hM', PreAbstractSimplicialComplex.ofFacets_def]
        show _ ↔ σ.Nonempty ∧ ∃ j : Fin N, σ ⊆ fac Y N Fc j
        rw [h.2.1]
        constructor
        · rintro ⟨hne, i, hi, hs⟩
          exact ⟨hne, ⟨i, hi⟩, (subset_fac_iff h ⟨i, hi⟩ σ).mpr hs⟩
        · rintro ⟨hne, j, hs⟩
          exact ⟨hne, j, j.2, (subset_fac_iff h j σ).mp hs⟩
      subst hf
      rfl

/-- Existence of the complex read on its vertices. -/
theorem exists_faces {Y : Finset (Finset V)} {N : ℕ} {Fc : ℕ → Finset V} (h : SHL.IsShelling Y N Fc) :
    ∃ M : AbstractSimplicialComplex (P1LVB2.Vtx Y), P1LVB2.FacesAgree Y M := by
  classical
  let e : P1LVB2.Vtx Y ↪ V := Function.Embedding.subtype _
  have down : ∀ s t : Finset V, s ∈ Y → t ⊆ s → t ∈ Y := by
    intro s t hs hts
    obtain ⟨i, hi, hsi⟩ := (h.2.1 s).1 hs
    exact (h.2.1 t).2 ⟨i, hi, hts.trans hsi⟩
  let M : AbstractSimplicialComplex (P1LVB2.Vtx Y) :=
    { faces := {s | s.Nonempty ∧ s.map e ∈ Y}
      isRelLowerSet_faces := by
        intro s hs
        refine ⟨hs.1, ?_⟩
        intro t hts ht
        exact ⟨ht, down _ _ hs.2 (Finset.map_subset_map.mpr hts)⟩
      singleton_mem := by
        intro v
        refine ⟨Finset.singleton_nonempty v, ?_⟩
        rw [Finset.map_singleton]
        exact v.property }
  exact ⟨M, fun _ => Iff.rfl⟩

/-- The spanning facets of PaperLib are the facets of TRE's `Nsph`. -/
theorem spanning_iff {Y : Finset (Finset V)} {N : ℕ} {Fc : ℕ → Finset V} (h : SHL.IsShelling Y N Fc) (k : Fin N) :
    PaperLib.PreAbstractSimplicialComplex.IsSpanningFacet (fac Y N Fc) k ↔
      IsLeast (LCTRE.New (fun j : Fin N => Fc j) k) (Fc k) := by
  classical
  rw [PaperLib.PreAbstractSimplicialComplex.isSpanningFacet_iff,
    PreAbstractSimplicialComplex.restrictionSet_def]
  have hfilt : (@Finset.filter _ (fun x ↦ ∃ i < k, (fac Y N Fc k : Set (P1LVB2.Vtx Y)) \ {x} ⊆ (fac Y N Fc i : Set _))
      (Classical.decPred _) (fac Y N Fc k) = fac Y N Fc k) ↔
      ∀ x ∈ fac Y N Fc k, ∃ i < k, (fac Y N Fc k : Set (P1LVB2.Vtx Y)) \ {x} ⊆ (fac Y N Fc i : Set _) := by
    constructor
    · intro hf x hx
      rw [← hf] at hx
      exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx |>.2
    · intro hall
      ext x
      rw [@Finset.mem_filter _ _ (Classical.decPred _)]
      exact ⟨fun hx => hx.1, fun hx => ⟨hx, hall x hx⟩⟩
  rw [hfilt]
  -- the facets of the shelling are pairwise not contained in each other
  have notsub : ∀ j : Fin N, j < k → ¬ Fc k ⊆ Fc j := by
    intro j hj hsub
    have hne := (h.2.2.2 j k hj k.2).1
    have hcj := h.2.2.1 j j.2
    have hck := h.2.2.1 k k.2
    have hle : (Fc j).card ≤ (Fc k).card := by omega
    exact hne (Finset.eq_of_subset_of_card_le hsub hle).symm
  constructor
  · intro hall
    refine ⟨⟨subset_rfl, notsub⟩, ?_⟩
    rintro τ ⟨hτk, hτnew⟩
    by_contra hns
    obtain ⟨y, hyk, hyτ⟩ := Finset.not_subset.mp hns
    let y' : P1LVB2.Vtx Y := ⟨y, verts_of_shelling h k k.2 y hyk⟩
    obtain ⟨i, hik, hsub⟩ := hall y' (mem_fac.mpr hyk)
    apply hτnew i hik
    intro a ha
    have hak : a ∈ Fc k := hτk ha
    let a' : P1LVB2.Vtx Y := ⟨a, verts_of_shelling h k k.2 a hak⟩
    have hmem : a' ∈ (fac Y N Fc k : Set (P1LVB2.Vtx Y)) \ {y'} := by
      refine ⟨mem_fac.mpr hak, ?_⟩
      intro hay
      have : a = y := congrArg Subtype.val hay
      exact hyτ (this ▸ ha)
    exact mem_fac.mp (hsub hmem)
  · rintro ⟨_, hleast⟩ x hx
    by_contra hno
    push Not at hno
    have hnew : (Fc k).erase (x : V) ∈ LCTRE.New (fun j : Fin N => Fc j) k := by
      refine ⟨Finset.erase_subset _ _, ?_⟩
      intro j hj hsub
      apply hno j hj
      intro a ha
      refine mem_fac.mpr (hsub (Finset.mem_erase.mpr ⟨?_, mem_fac.mp ha.1⟩))
      intro hax
      exact ha.2 (Subtype.ext hax)
    have := hleast hnew (mem_fac.mp hx)
    exact (Finset.notMem_erase _ _) this

theorem count_eq {Y : Finset (Finset V)} {N : ℕ} {Fc : ℕ → Finset V} (h : SHL.IsShelling Y N Fc) :
    PaperLib.PreAbstractSimplicialComplex.spanningFacetCount (fac Y N Fc) = LCTRE.Nsph (fun k : Fin N => Fc k) := by
  classical
  rw [PaperLib.PreAbstractSimplicialComplex.spanningFacetCount_def]
  unfold PaperLib.PreAbstractSimplicialComplex.spanningFacets LCTRE.Nsph
  congr 1
  exact Finset.filter_congr (fun k _ => spanning_iff h k)

theorem shellWedge : KOZ.SHELLWEDGE := by
  intro V _ Y N Fc d h hd
  refine ⟨exists_faces h, (HXSPHKAux.rank_of_shelling Y N Fc h).symm, fun M hM => ?_⟩
  rw [← count_eq h]
  exact ⟨PaperLib.AbstractSimplicialComplex.realizationHomotopyEquivSphereBouquet M h.1
    (isShellingOrder h d hd) (eq_ofFacets h M hM)⟩

end Generic

end HXKOZAux

open F1 F16 in
attribute [local instance high] Finset.decidableDforallFinset in
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder in
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite in
theorem KOZ.unitProof_KOZ : KOZ.UNIT_KOZ := by
  refine ⟨HXKOZAux.shellWedge, ?_, ?_⟩
  · intro Q
    obtain ⟨⟨N, Fc, hsh⟩, hcard⟩ := HXCPFSAux.whole Q
    have hne : Nonempty Q.B := Q.irr.1
    have hpos : 0 < Fintype.card Q.B := Fintype.card_pos
    have hd : ((Fintype.card Q.B - 1 : ℕ) : ℤ) = dim (cpf Q.cs Q.chi) := by
      rw [Nat.cast_sub hpos]
      push_cast
      omega
    obtain ⟨hex, hrk, hw⟩ := HXKOZAux.shellWedge _ (cpf Q.cs Q.chi) N Fc _ hsh hd
    refine ⟨hex, fun M hM => ?_⟩
    have hrank : LCTRE.Nsph (fun k : Fin N => Fc k) =
        (orderOf (Q.chi.prod true * Q.chi.prod false) + 1) ^ Fintype.card Q.B := by
      rw [hrk, (HXSPHHAux.topEquiv (cpf Q.cs Q.chi)).finrank_eq]
      exact P4RKZ.unitProof_P4RKZ Q
    rw [← hrank]
    exact hw M hM
  · intro B W _ _ M _ _ cs hirr χ F w
    refine ⟨(SPHK.unitProof_SPHK B W M cs hirr χ F w).1, fun N Fc hsh => ⟨HXKOZAux.exists_faces hsh, ?_⟩⟩
    intro d hd K hK
    exact (HXKOZAux.shellWedge _ (Kfw cs χ F w) N Fc d hsh hd).2.2 K hK
