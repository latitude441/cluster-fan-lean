/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.M5b
public import Library.Base001.Basic
public import Library.Base016.Basic
public import Library.Base049.Basic
public import Library.Steps.P1fc1p
public import Library.StepsTwo.R2a1
public import Library.Steps.P1t73
public import Library.Steps.P1c75ars

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1C75RH

open F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

/-- The deletion `Σ - v`: the faces of `Σ` that do not contain `v`. -/
def del {V : Type*} [DecidableEq V] (Δ : Finset (Finset V)) (v : V) : Finset (Finset V) :=
  Δ.filter fun s => v ∉ s

/-- Doubly Cohen--Macaulay over `ℤ`: Cohen--Macaulay, and every deletion of a vertex is Cohen--Macaulay of the same
dimension. -/
def IsDCM {V : Type*} [LinearOrder V] (Δ : Finset (Finset V)) : Prop :=
  IsCM Δ ∧ ∀ v : V, {v} ∈ Δ → IsCM (del Δ v) ∧ dim (del Δ v) = dim Δ

/-- The chain space `C~_n(Δ; K)`: coefficients in the field `K` on the `n`-faces. -/
abbrev ChainsK (K : Type*) [Field K] {V : Type*} (Δ : Finset (Finset V)) (n : ℤ) : Type _ :=
  (faces Δ n) → K

/-- The boundary map `C~_m(Δ; K) → C~_n(Δ; K)` (used with `m = n + 1`): -/
def bdK (K : Type*) [Field K] {V : Type*} [LinearOrder V] (Δ : Finset (Finset V)) (m n : ℤ) :
    ChainsK K Δ m →ₗ[K] ChainsK K Δ n :=
  ((bdMatrix Δ m n).map (Int.cast : ℤ → K)).mulVecLin

/-- Reduced simplicial homology `H~_n(Δ; K)`: -/
abbrev homologyK (K : Type*) [Field K] {V : Type*} [LinearOrder V] (Δ : Finset (Finset V)) (n : ℤ) : Type _ :=
  LinearMap.ker (bdK K Δ n (n - 1)) ⧸
    (LinearMap.range (bdK K Δ (n + 1) n)).comap (LinearMap.ker (bdK K Δ n (n - 1))).subtype

/-- Cohen--Macaulay over `K` (Reisner's condition with coefficients in `K`). -/
def IsCMK (K : Type*) [Field K] {V : Type*} [LinearOrder V] (Δ : Finset (Finset V)) : Prop :=
  IsComplex Δ ∧ ∀ s ∈ Δ, ∀ i : ℤ, i < dim (link Δ s) → Subsingleton (homologyK K (link Δ s) i)

def IsDCMK (K : Type*) [Field K] {V : Type*} [LinearOrder V] (Δ : Finset (Finset V)) : Prop :=
  IsCMK K Δ ∧ ∀ v : V, {v} ∈ Δ → IsCMK K (del Δ v) ∧ dim (del Δ v) = dim Δ

/-- for every finite
system, colouring, `m ≥ 1` and nonempty face `σ` of `CPF^(m)(W)` there are interval-shelling data with `σ` prescribed, and the
costar of `σ` is a complex with interval-shelling data, shellable, of the dimension of `CPF^(m)(W)`. -/
def T73ALL : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ σ : Finset (FussVtx B), σ ∈ cpfL cs χ m → σ.Nonempty →
      (∃ (N : ℕ) (Fc τ : ℕ → Finset (FussVtx B)), LFR2A1.IvData (cpfL cs χ m) (Fintype.card B) N Fc τ ∧
        ∀ i < N, σ ⊆ Fc i → σ ⊆ τ i) ∧
      IsComplex (LFR2A1.costar (cpfL cs χ m) σ) ∧
      (∃ (N' : ℕ) (Fc' τ' : ℕ → Finset (FussVtx B)),
        LFR2A1.IvData (LFR2A1.costar (cpfL cs χ m) σ) (Fintype.card B) N' Fc' τ') ∧
      SHL.Shellable (LFR2A1.costar (cpfL cs χ m) σ) ∧
      dim (LFR2A1.costar (cpfL cs χ m) σ) = dim (cpfL cs χ m)

end P1C75RH

namespace P1C75R

open F1 F16 FUSS P1OF P1C75RH

attribute [local instance] FUSS.FussVtx.linearOrder

open Classical in
/-- **Corollary 7.5 (a) of the earlier paper on shellings over `ℤ`, every finite Coxeter system**: `X = CPF^(m)(W)` is doubly Cohen--Macaulay over
`ℤ`, and so is the link of each of its faces. -/
def C75A_ALL : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      IsDCM (cpfL cs χ m) ∧ ∀ σ ∈ cpfL cs χ m, IsDCM (link (cpfL cs χ m) σ)

open Classical in
/-- **Corollary 7.5 (a) of the earlier paper on shellings over every field, every finite Coxeter system**. -/
def C75F_ALL : Prop :=
  ∀ (K : Type) [Field K] (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      IsDCMK K (cpfL cs χ m) ∧ ∀ σ ∈ cpfL cs χ m, IsDCMK K (link (cpfL cs χ m) σ)

open Classical in
/-- **Corollary 7.5 (b) of the earlier paper on shellings, every finite Coxeter system**: for every nonempty face `σ` of `X = CPF^(m)(W)` the map
`H~_{n-1}(X; ℤ) → H_{n-1}(X, cost σ; ℤ)` is onto, written out on chains. -/
def C75B_ALL : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      ∀ σ ∈ cpfL cs χ m, σ.Nonempty →
        ∀ c : Chains (cpfL cs χ m) ((Fintype.card B : ℤ) - 1),
          (∀ t : faces (cpfL cs χ m) ((Fintype.card B : ℤ) - 1 - 1),
              (t : Finset (FussVtx B)) ∉ LFR2A1.costar (cpfL cs χ m) σ →
                bd (cpfL cs χ m) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 - 1) c t = 0) →
          ∃ z : Chains (cpfL cs χ m) ((Fintype.card B : ℤ) - 1),
            bd (cpfL cs χ m) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 - 1) z = 0 ∧
            ∃ (d : Chains (cpfL cs χ m) (Fintype.card B : ℤ)) (e : Chains (cpfL cs χ m) ((Fintype.card B : ℤ) - 1)),
              (∀ s : faces (cpfL cs χ m) ((Fintype.card B : ℤ) - 1),
                (s : Finset (FussVtx B)) ∉ LFR2A1.costar (cpfL cs χ m) σ → e s = 0) ∧
              c = z + bd (cpfL cs χ m) (Fintype.card B : ℤ) ((Fintype.card B : ℤ) - 1) d + e

def UNIT_P1C75R : Prop := P1C75RH.T73ALL → C75A_ALL ∧ C75F_ALL ∧ C75B_ALL

end P1C75R

namespace HXP1C75RAux

open F1 P1C75RH
open scoped Matrix

private theorem homology_vanishes_iff {R A B C : Type} [CommRing R]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Module R A] [Module R B] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) :
    Subsingleton (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype) ↔
      LinearMap.ker g ≤ LinearMap.range f :=
  Submodule.Quotient.subsingleton_iff.trans Submodule.comap_subtype_eq_top

/-- Split the differentials at two consecutive exact terms of an integral chain complex. -/
private theorem split_differentials {A B C D : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [Module.Free ℤ B] [Module.Free ℤ C] [Module.Finite ℤ D] [Module.IsTorsionFree ℤ D]
    (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C) (k : C →ₗ[ℤ] D)
    (hB : LinearMap.ker g ≤ LinearMap.range f) (hC : LinearMap.ker k ≤ LinearMap.range g)
    (hkg : ∀ x, k (g x) = 0) :
    ∃ (s : B →ₗ[ℤ] A) (t : C →ₗ[ℤ] B), f.comp s + t.comp g = LinearMap.id := by
  obtain ⟨u, hu⟩ := k.rangeRestrict.exists_rightInverse_of_surjective k.range_rangeRestrict
  let p : C →ₗ[ℤ] C := LinearMap.id - u.comp k.rangeRestrict
  have hp (x : C) : p x ∈ LinearMap.range g := by
    apply hC
    change k (x - u (k.rangeRestrict x)) = 0
    rw [map_sub, sub_eq_zero]
    exact (congrArg Subtype.val (LinearMap.congr_fun hu (k.rangeRestrict x))).symm
  obtain ⟨t, ht⟩ := Module.projective_lifting_property g.rangeRestrict
    (p.codRestrict _ hp) g.surjective_rangeRestrict
  have hgt (x : B) : g (t (g x)) = g x := by
    have hz : k.rangeRestrict (g x) = 0 := Subtype.ext (hkg x)
    calc
      g (t (g x)) = p (g x) := congrArg Subtype.val (LinearMap.congr_fun ht (g x))
      _ = g x := by
        change g x - u (k.rangeRestrict (g x)) = g x
        rw [hz, map_zero, sub_zero]
  let q : B →ₗ[ℤ] B := LinearMap.id - t.comp g
  have hq (x : B) : q x ∈ LinearMap.range f := by
    apply hB
    change g (x - t (g x)) = 0
    rw [map_sub, hgt, sub_self]
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict
    (q.codRestrict _ hq) f.surjective_rangeRestrict
  refine ⟨s, t, LinearMap.ext fun x => ?_⟩
  have he : f (s x) = x - t (g x) := congrArg Subtype.val (LinearMap.congr_fun hs x)
  change f (s x) + t (g x) = x
  rw [he, sub_add_cancel]

/-- Cast the integral homotopy identity to the field and apply it to a cycle. -/
private theorem exact_of_cast_homotopy (K : Type) [Field K] {a b c : Type}
    [Fintype a] [Fintype b] [Fintype c] (F : Matrix b a ℤ) (G : Matrix c b ℤ)
    (s : (b → ℤ) →ₗ[ℤ] a → ℤ) (t : (c → ℤ) →ₗ[ℤ] b → ℤ)
    (h : F.mulVecLin.comp s + t.comp G.mulVecLin = LinearMap.id) :
    LinearMap.ker (G.map (Int.cast : ℤ → K)).mulVecLin ≤
      LinearMap.range (F.map (Int.cast : ℤ → K)).mulVecLin := by
  classical
  have hZ : F * LinearMap.toMatrix' s + LinearMap.toMatrix' t * G = 1 := by
    change (Matrix.toLin' F).comp s + t.comp (Matrix.toLin' G) = LinearMap.id at h
    simpa only [map_add, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin',
      LinearMap.toMatrix'_id] using congrArg LinearMap.toMatrix' h
  let φ := Int.castRingHom K
  have hK := congrArg (fun U : Matrix b b ℤ => U.map φ) hZ
  simp only [Matrix.map_add _ (map_add φ), Matrix.map_mul,
    Matrix.map_one _ (map_zero φ) (map_one φ)] at hK
  intro x hx
  change (G.map φ) *ᵥ x = 0 at hx
  refine ⟨((LinearMap.toMatrix' s).map φ) *ᵥ x, ?_⟩
  change (F.map φ) *ᵥ (((LinearMap.toMatrix' s).map φ) *ᵥ x) = x
  simpa only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero,
    add_zero, Matrix.one_mulVec] using congrArg (fun U : Matrix b b K => U *ᵥ x) hK

theorem cm_over_field (K : Type) [Field K] {V : Type} [LinearOrder V]
    {X : Finset (Finset V)} (h : IsCM X) : IsCMK K X := by
  classical
  refine ⟨h.1, ?_⟩
  intro σ hσ i hi
  let L := link X σ
  have hL := F1.Sphere.isComplex_link X σ h.1 hσ
  have exactAt (j : ℤ) (hj : j < dim L) :
      LinearMap.ker (bd L j (j - 1)) ≤ LinearMap.range (bd L (j + 1) j) :=
    (homology_vanishes_iff _ _).1 (h.2 σ hσ j hj)
  have hprev := exactAt (i - 1) (lt_trans (by omega) hi)
  rw [sub_add_cancel] at hprev
  obtain ⟨s, t, hst⟩ := split_differentials
    (bd L (i + 1) i) (bd L i (i - 1)) (bd L (i - 1) (i - 1 - 1)) (exactAt i hi) hprev
    (F6.RelChain.bdBd L hL.2 i (i - 1) (i - 1 - 1))
  exact (homology_vanishes_iff _ _).2
    (exact_of_cast_homotopy K (bdMatrix L (i + 1) i) (bdMatrix L i (i - 1)) s t hst)

theorem dcm_over_field (K : Type) [Field K] {V : Type} [LinearOrder V]
    {X : Finset (Finset V)} (h : IsDCM X) : IsDCMK K X :=
  ⟨cm_over_field K h.1, fun v hv => ⟨cm_over_field K (h.2 v hv).1, (h.2 v hv).2⟩⟩

private theorem cm_link_dimension {V : Type} [LinearOrder V] {X : Finset (Finset V)}
    (h : IsCM X) {σ : Finset V} (hσ : σ ∈ X) : dim (link X σ) = dim X - σ.card := by
  obtain ⟨F, hF, hσF⟩ := F10.PureConn.facet_above hσ
  have hFX := (F10.PureConn.mem_facets'.mp hF).1
  have hsize := F10.isPure_of_isCM X h F hF
  have hd : F \ σ ∈ link X σ := (F1.Sphere.mem_link _ _ _).2
    ⟨h.1.2 _ hFX _ Finset.sdiff_subset, Finset.sdiff_disjoint,
      by rwa [Finset.sdiff_union_of_subset hσF]⟩
  apply F10.PureConn.dim_eq_of hd
  · have := Finset.card_sdiff_add_card_eq_card hσF
    omega
  · intro t ht
    obtain ⟨_, hdisj, hu⟩ := (F1.Sphere.mem_link _ _ _).1 ht
    have hle := F10.PureConn.card_le_dim hu
    rw [Finset.card_union_of_disjoint hdisj] at hle
    omega

theorem dcm_link {V : Type} [LinearOrder V] {X : Finset (Finset V)} (h : IsDCM X)
    {σ : Finset V} (hσ : σ ∈ X) : IsDCM (link X σ) := by
  refine ⟨F10.PureConn.isCM_link h.1 hσ, ?_⟩
  intro v hv
  obtain ⟨hvX, hdisj, _⟩ := (F1.Sphere.mem_link X σ {v}).1 hv
  have hvs := Finset.disjoint_singleton_left.mp hdisj
  have hσdel : σ ∈ del X v := Finset.mem_filter.mpr ⟨hσ, hvs⟩
  obtain ⟨hdel, hdim⟩ := h.2 v hvX
  have comm : del (link X σ) v = link (del X v) σ := by
    ext t
    simp only [del, link, Finset.mem_filter, Finset.mem_union, not_or]
    tauto
  rw [comm]
  refine ⟨F10.PureConn.isCM_link hdel hσdel, ?_⟩
  rw [cm_link_dimension hdel hσdel, cm_link_dimension h.1 hσ, hdim]

private theorem cm_of_no_vertices {V : Type} [LinearOrder V] {X : Finset (Finset V)}
    (hc : IsComplex X) (hn : ¬ ∃ v : V, {v} ∈ X) : IsCM X := by
  have hX : X = {∅} := by
    ext s
    rw [Finset.mem_singleton]
    constructor
    · intro hs
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      exact hn ⟨v, hc.2 s hs {v} (Finset.singleton_subset_iff.mpr hv)⟩
    · rintro rfl
      exact hc.1
  subst X
  refine ⟨hc, ?_⟩
  intro σ hσ i hi
  obtain rfl := Finset.mem_singleton.mp hσ
  rw [F1.Sphere.link_empty] at hi ⊢
  have hlt : i < -1 := by simpa [dim] using hi
  let := F1.Sphere.isEmpty_faces_of_lt ({∅} : Finset (Finset V)) i hlt
  apply (homology_vanishes_iff _ _).2
  intro c _
  have hz : c = 0 := funext fun t => isEmptyElim t
  rw [hz]
  exact Submodule.zero_mem _

open F16 FUSS P1OF
attribute [local instance] FUSS.FussVtx.linearOrder

theorem parking_dcm_of_t73 (h73 : T73ALL) {B W : Type} [Fintype B] [DecidableEq B]
    {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) : IsDCM (cpfL cs χ m) := by
  classical
  have hc := P1FCP.cpfL_isComplex cs χ m
  constructor
  · by_cases hv : ∃ v : FussVtx B, {v} ∈ cpfL cs χ m
    · obtain ⟨v, hv⟩ := hv
      obtain ⟨N, Fc, τ, iv, _⟩ :=
        (h73 B W M cs χ m hm {v} hv (Finset.singleton_nonempty v)).1
      have hsh := (HXSHCMAux.interval_shellable _ _ _ hc ⟨N, Fc, τ, iv⟩).1
      exact HXSHCMAux.shellable_cm _ _ hsh
    · exact cm_of_no_vertices hc hv
  · intro v hv
    obtain ⟨_, _, _, hsh, hdim⟩ := h73 B W M cs χ m hm {v} hv (Finset.singleton_nonempty v)
    have hcost : LFR2A1.costar (cpfL cs χ m) {v} = del (cpfL cs χ m) v := by
      ext s
      simp [LFR2A1.costar, del]
    rw [← hcost]
    exact ⟨HXSHCMAux.shellable_cm _ _ hsh, hdim⟩

/-- A boundary supported in an acyclic degree of a subcomplex can be filled there. -/
private theorem fill_supported_boundary {V : Type} [LinearOrder V] {X A : Finset (Finset V)}
    (hX : IsComplex X) (hA : IsComplex A) (hAX : A ⊆ X) (k : ℤ)
    (hfill : LinearMap.ker (bd A (k - 1) (k - 1 - 1)) ≤ LinearMap.range (bd A k (k - 1)))
    (c : Chains X k)
    (hc : ∀ t : faces X (k - 1), (t : Finset V) ∉ A → bd X k (k - 1) c t = 0) :
    ∃ e : Chains X k, (∀ s : faces X k, (s : Finset V) ∉ A → e s = 0) ∧
      bd X k (k - 1) (c - e) = 0 := by
  classical
  let b := F6.extZero X A (k - 1) (bd X k (k - 1) c)
  have hproj : F6.relProj X A (k - 1) (bd X k (k - 1) c) = 0 := by
    funext t
    rw [F6.RelChain.relProj_apply, Pi.zero_apply]
    exact hc _ (Finset.mem_sdiff.mp (Finset.mem_filter.mp t.2).1).2
  have hext : F6.extZero A X (k - 1) b = bd X k (k - 1) c :=
    ((F6.RelChain.sesFacts (V := V)).ker_proj A X _ _ hproj).symm
  have hcycle : bd A (k - 1) (k - 1 - 1) b = 0 := by
    apply (F6.RelChain.sesFacts (V := V)).ext_injective A X hAX (k - 1 - 1)
    rw [map_zero, ← F6.bd_extZero hA.2 hAX, hext]
    exact F6.RelChain.bdBd X hX.2 _ _ _ c
  obtain ⟨a, ha⟩ := hfill hcycle
  refine ⟨F6.extZero A X k a, ?_, ?_⟩
  · intro s hs
    exact F6.RelChain.extZero_apply_of_not_mem A X k a s
      (fun h => hs (Finset.mem_filter.mp h).1)
  · rw [map_sub, F6.bd_extZero hA.2 hAX, ha, hext, sub_self]

theorem costar_surjectivity_of_t73 (h73 : T73ALL) : P1C75R.C75B_ALL := by
  classical
  intro B W _ _ M _ _ cs χ m hm σ hσ hne c hc
  obtain ⟨_, hcost, hiv, hsh, _⟩ := h73 B W M cs χ m hm σ hσ hne
  have hrank := (HXSHCMAux.interval_shellable _ _ (Fintype.card B) hcost hiv).2
  have hvan := (HXSHCMAux.shellable_cm _ _ hsh).2 ∅ hcost.1
  rw [F1.Sphere.link_empty] at hvan
  let k : ℤ := (Fintype.card B : ℤ) - 1
  have hexact := (homology_vanishes_iff _ _).1 (hvan (k - 1) (by dsimp [k]; omega))
  rw [sub_add_cancel] at hexact
  obtain ⟨e, he, hz⟩ := fill_supported_boundary (P1FCP.cpfL_isComplex cs χ m)
    hcost (Finset.filter_subset _ _) k hexact c hc
  exact ⟨c - e, hz, 0, e, he, by simp⟩

end HXP1C75RAux

theorem P1C75R.unitProof_P1C75R : P1C75R.UNIT_P1C75R := by
  classical
  intro h73
  have hA : P1C75R.C75A_ALL := by
    intro B W _ _ M _ _ cs χ m hm
    let := FUSS.FussVtx.linearOrder B
    have hX := HXP1C75RAux.parking_dcm_of_t73 h73 cs χ m hm
    exact ⟨hX, fun _ hσ => HXP1C75RAux.dcm_link hX hσ⟩
  refine ⟨hA, ?_, HXP1C75RAux.costar_surjectivity_of_t73 h73⟩
  intro K _ B W _ _ M _ _ cs χ m hm
  let := FUSS.FussVtx.linearOrder B
  obtain ⟨hX, hlinks⟩ := hA B W M cs χ m hm
  exact ⟨HXP1C75RAux.dcm_over_field K hX,
    fun σ hσ => HXP1C75RAux.dcm_over_field K (hlinks σ hσ)⟩

theorem P1C75RH.T73ALL_bridge : @P1C75RH.T73ALL = @P1T73.T73ALL := rfl

theorem P1C75RH.del_bridge : @P1C75RH.del = @P1C75A.del := rfl
theorem P1C75RH.IsDCM_bridge : @P1C75RH.IsDCM = @P1C75A.IsDCM := rfl
