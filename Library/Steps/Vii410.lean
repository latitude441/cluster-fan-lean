/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P7p37
public import Library.Steps.P7p410
public import Library.StepsTwo.P2cs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

noncomputable section

open Classical
open scoped BigOperators

namespace P7P410M

open Finset F1 F16 F18 FUSS P1OF

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open Classical in
/-- The vertices of `CPF^(m)`: the vertices of its faces. -/
noncomputable def verts (Q : CoxFactor) (χ : Bicolouring Q.cs) (m : ℕ) : Finset (FussVtx Q.B) :=
  (cpfL Q.cs χ m).biUnion id

/-- The vertex type of `CPF^(m)`. -/
abbrev Vt (Q : CoxFactor) (χ : Bicolouring Q.cs) (m : ℕ) : Type := {v : FussVtx Q.B // v ∈ verts Q χ m}

open Classical in
/-- `CPF^(m)` on its vertex type. -/
noncomputable def Xm (Q : CoxFactor) (χ : Bicolouring Q.cs) (m : ℕ) : Finset (Finset (Vt Q χ m)) :=
  (Finset.univ : Finset (Finset (Vt Q χ m))).filter (fun s => s.map (Function.Embedding.subtype _) ∈ cpfL Q.cs χ m)

open Classical in
/-- `CPF^(m)_Y`: -/
noncomputable def XY (Q : CoxFactor) (χ : Bicolouring Q.cs) (m : ℕ) (Y : Submodule ℝ (Q.B →₀ ℝ)) :
    Finset (Finset (Vt Q χ m)) :=
  (Finset.univ : Finset (Finset (Vt Q χ m))).filter
    (fun s => s.map (Function.Embedding.subtype _) ∈ P7P37.cpfFlatM Q.cs χ m Y)

/-- The span of the vertex vectors of a face. -/
noncomputable def spanF (Q : CoxFactor) (χ : Bicolouring Q.cs) (m : ℕ) (s : Finset (Vt Q χ m)) :
    Submodule ℝ (Q.B →₀ ℝ) :=
  P1BLC.spanPts (s.map (Function.Embedding.subtype _))

/-- `phi` is the family of maps induced on the reduced rational homology of `CPF^(m)_Y` by the vertex permutation `g`
(index `k` = number of vertices of a chain, so reduced degree `k - 1`). -/
def IndY (Q : CoxFactor) (χ : Bicolouring Q.cs) (m : ℕ) (Y : Submodule ℝ (Q.B →₀ ℝ)) (g : Equiv.Perm (Vt Q χ m))
    (φ : (k : ℕ) → (LCTRO.H (Vt Q χ m) (XY Q χ m Y) k →ₗ[ℚ] LCTRO.H (Vt Q χ m) (XY Q χ m Y) k)) : Prop :=
  ∀ (k : ℕ) (z z' : LCTRO.Z (Vt Q χ m) (XY Q χ m Y) k),
    (z' : LCTRO.Fc (Vt Q χ m) (XY Q χ m Y) k → ℚ) = LCTRO.gC (XY Q χ m Y) g k z →
      φ k (LCTRO.hcls (Vt Q χ m) (XY Q χ m Y) k z) = LCTRO.hcls (Vt Q χ m) (XY Q χ m Y) k z'

open Classical in
/-- `a_X(d, w)` for the vertex map `g = d w`: the sum, over the faces of span exactly `X` mapped onto themselves by `g`,
of the sign of the permutation `g` induces on their vertices. -/
noncomputable def aX (Q : CoxFactor) (χ : Bicolouring Q.cs) (m : ℕ) (X : Submodule ℝ (Q.B →₀ ℝ))
    (g : Equiv.Perm (Vt Q χ m)) : ℚ :=
  ∑ s ∈ (Xm Q χ m).filter (fun s => spanF Q χ m s = X),
    if h : ∀ x, g x ∈ s ↔ x ∈ s then (((Equiv.Perm.sign (g.subtypePerm (p := fun x => x ∈ s) h) : ℤˣ) : ℤ) : ℚ) else 0

end P7P410M

namespace HXP7P410MAux

open Finset F1 F16 F18 FUSS P1OF P7P410M

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open private face_model face_span from Library.Steps.P7p37
open private HXP7P410Aux.faceSign HXP7P410Aux.sign_independent from Library.Steps.P7p410

local notation:max "ρ" Q:max => F16.CoxeterSystem.geometricRepresentation (CoxFactor.cs Q)

variable (Q : CoxFactor) (χ : Bicolouring Q.cs) (m : ℕ)

private theorem act_face (w : Q.G) {S : Finset (FussVtx Q.B)} (hS : S ∈ cpfL Q.cs χ m) :
    S.image (P1BLK.actVtx Q.cs w) ∈ cpfL Q.cs χ m := by
  classical
  obtain ⟨f, hf, u, rfl⟩ := (face_model (Q := Q)).1 hS
  exact (face_model (Q := Q)).2 ⟨f, hf, w * u, P1FCP.pf_mul Q.cs χ f w u⟩

private theorem exists_action (w : Q.G) :
    ∃ e : Equiv.Perm (Vt Q χ m), ∀ v, (e v : FussVtx Q.B) = P1BLK.actVtx Q.cs w v := by
  classical
  have hmem : ∀ v : Vt Q χ m, P1BLK.actVtx Q.cs w (v : FussVtx Q.B) ∈ verts Q χ m := by
    intro v
    obtain ⟨S, hS, hv⟩ := Finset.mem_biUnion.mp v.property
    exact Finset.mem_biUnion.mpr ⟨_, act_face Q χ m w hS, Finset.mem_image_of_mem _ hv⟩
  let f (v : Vt Q χ m) : Vt Q χ m := ⟨_, hmem v⟩
  have hf : Function.Injective f := by
    intro u v huv
    apply Subtype.ext
    have h : P1BLK.actVtx Q.cs w (u : FussVtx Q.B) = P1BLK.actVtx Q.cs w (v : FussVtx Q.B) :=
      congrArg Subtype.val huv
    have h1 := congrArg FussVtx.root h
    have h2 := congrArg FussVtx.colour h
    have h3 := F16.Glue.geometricRepresentation_apply_injective Q.cs w (congrArg FussVtx.pt h)
    rcases u with ⟨⟨a, b, x⟩, _⟩
    rcases v with ⟨⟨a', b', x'⟩, _⟩
    change a = a' at h1
    change b = b' at h2
    change x = x' at h3
    subst h1 h2 h3
    rfl
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), fun _ => rfl⟩

theorem exists_action' (w : Q.G) :
    ∃ e : Equiv.Perm (Vt Q χ m), ∀ v, (e v : FussVtx Q.B) = P1BLK.actVtx Q.cs w v := exists_action Q χ m w

end HXP7P410MAux

namespace CharacterValuedFlatMeasure

open F16 F18 FUSS P7P410M

attribute [local instance] FUSS.FussVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- Simplicial automorphisms that commute with the group action and preserve each face span. -/
structure SpanPreservingAut (Q : CoxFactor) (χ : Bicolouring Q.cs) (m : ℕ) where
  perm : Equiv.Perm (Vt Q χ m)
  simplicial : ∀ s : Finset (Vt Q χ m),
    s ∈ Xm Q χ m ↔ s.map perm.toEmbedding ∈ Xm Q χ m
  commutes : ∀ (u : Q.G) (v v' : Vt Q χ m),
    (v' : FussVtx Q.B) = P1BLK.actVtx Q.cs u v →
    (perm v' : FussVtx Q.B) = P1BLK.actVtx Q.cs u (perm v)
  span_preserving : ∀ s ∈ Xm Q χ m, spanF Q χ m (s.map perm.toEmbedding) = spanF Q χ m s

/-- The action of `w` on the labelled vertices of the full complex. -/
def vertexAction (Q : CoxFactor) (χ : Bicolouring Q.cs) (m : ℕ) (w : Q.G) :
    Equiv.Perm (Vt Q χ m) :=
  (HXP7P410MAux.exists_action' Q χ m w).choose

abbrev HomologyAction (Q : CoxFactor) (χ : Bicolouring Q.cs) (m : ℕ)
    (Y : Submodule ℝ (Q.B →₀ ℝ)) :=
  (k : ℕ) → LCTRO.H (Vt Q χ m) (XY Q χ m Y) k →ₗ[ℚ] LCTRO.H (Vt Q χ m) (XY Q χ m Y) k

/-- The trace on reduced rational homology of degree `dim Y - 1`, using cardinality grading. -/
def topTrace (Q : CoxFactor) (χ : Bicolouring Q.cs) (m : ℕ) (Y : Submodule ℝ (Q.B →₀ ℝ))
    (F : HomologyAction Q χ m Y) : ℚ :=
  LinearMap.trace ℚ _ (F (Module.finrank ℝ Y))

/-- Number of faces of exact span `X`. -/
def phi (Q : CoxFactor) (χ : Bicolouring Q.cs) (m : ℕ) (X : Submodule ℝ (Q.B →₀ ℝ)) : ℕ :=
  ((Xm Q χ m).filter (fun s => spanF Q χ m s = X)).card

/-- Determinant on the stable subspace, using its inclusion in the reflection representation. -/
def detOn (Q : CoxFactor) {w : Q.G} (Y : P7P410.StableFlat Q w) : ℝ :=
  LinearMap.det (A := ℝ) (M := Y.val)
    ((F16.CoxeterSystem.geometricRepresentation Q.cs w).restrict (fun _x hx =>
      Y.property.2 ▸ Submodule.mem_map_of_mem hx))

set_option maxHeartbeats 1500000 in
/-- Proposition 4.10, including the origin convention and the closing ordinary trace formula. -/
def Proposition410 : Prop :=
  ∀ (Q : CoxFactor) (χ : Bicolouring Q.cs) (m : ℕ), 2 ≤ m →
    XY Q χ m (⊥ : Submodule ℝ (Q.B →₀ ℝ)) = {∅} ∧
    ∀ w : Q.G,
      (∀ d : SpanPreservingAut Q χ m,
        let g : Equiv.Perm (Vt Q χ m) := (vertexAction Q χ m w).trans d.perm
        ∃ F : (Y : P7P410.StableFlat Q w) → HomologyAction Q χ m Y.val,
          (∀ Y : P7P410.StableFlat Q w, IndY Q χ m Y.val g (F Y)) ∧
          let Λ : P7P410.StableFlat Q w → ℚ := fun Y => topTrace Q χ m Y.val (F Y)
          (∀ Y : P7P410.StableFlat Q w,
            (-1 : ℚ) ^ Module.finrank ℝ Y.val * Λ Y =
              ∑ X ∈ Finset.univ.filter (fun X : P7P410.StableFlat Q w => X ≤ Y),
                (-1 : ℚ) ^ Module.finrank ℝ X.val * aX Q χ m X.val g) ∧
          (∀ Y : P7P410.StableFlat Q w,
            aX Q χ m Y.val g =
              ∑ X ∈ Finset.univ.filter (fun X : P7P410.StableFlat Q w => X ≤ Y),
                (-1 : ℚ) ^ (Module.finrank ℝ Y.val + Module.finrank ℝ X.val) *
                  IncidenceAlgebra.mu ℚ X Y * Λ X) ∧
          (∀ Y : P7P410.StableFlat Q w, Y.val = ⊥ → aX Q χ m Y.val g = 1 ∧ Λ Y = 1)) ∧
      (∀ X : Submodule ℝ (Q.B →₀ ℝ), P2T1.IsFlat Q.cs X →
        aX Q χ m X (vertexAction Q χ m w) =
          if X ≤ PRINTBR.fixSp Q.cs w then (phi Q χ m X : ℚ) else 0) ∧
      (∀ Y : P7P410.StableFlat Q w, ∃ F : HomologyAction Q χ m Y.val,
        IndY Q χ m Y.val (vertexAction Q χ m w) F ∧
        (topTrace Q χ m Y.val F : ℝ) = detOn Q Y *
          ((m : ℝ) * (P2L2.hC χ : ℝ) + 1) ^
            Module.finrank ℝ (Y.val ⊓ PRINTBR.fixSp Q.cs w : Submodule ℝ (Q.B →₀ ℝ)))

private theorem vertexAction_spec (Q : CoxFactor) (χ : Bicolouring Q.cs) (m : ℕ) (w : Q.G)
    (v : Vt Q χ m) :
    (vertexAction Q χ m w v : FussVtx Q.B) = P1BLK.actVtx Q.cs w v :=
  (HXP7P410MAux.exists_action' Q χ m w).choose_spec v

end CharacterValuedFlatMeasure

/-! ## Reusable core: the two identities for any finite complex with concentrated flat subcomplexes -/
namespace HXP7P410MCore

open Finset

open private HXP7P410Aux.faceSign HXP7P410Aux.chain_sum HXP7P410Aux.trace_high from Library.Steps.P7p410
open private HXTROAux.hopf HXTROAux.invariant_iff from Library.Steps.Ltj

/-- Hopf trace formula on a complex whose rational homology is concentrated at chain size `n`. -/
theorem top_trace {V : Type} [Fintype V] [LinearOrder V] (K : Finset (Finset V)) (hK : LCTRO.IsCx K) (n : ℕ)
    (hvan : ∀ k, k ≠ n → Subsingleton (LCTRO.H V K k)) (g : Equiv.Perm V)
    (hg : ∀ s ∈ K, s.map g.toEmbedding ∈ K)
    (φ : (k : ℕ) → LCTRO.H V K k →ₗ[ℚ] LCTRO.H V K k)
    (hφ : ∀ (k : ℕ) (z z' : LCTRO.Z V K k), (z' : LCTRO.Fc V K k → ℚ) = LCTRO.gC K g k z →
      φ k (LCTRO.hcls V K k z) = LCTRO.hcls V K k z') :
    (-1 : ℚ) ^ n * LinearMap.trace ℚ _ (φ n) =
      ∑ s ∈ K, (-1 : ℚ) ^ s.card * HXP7P410Aux.faceSign g s := by
  classical
  have ht : (∑ k ∈ range (Fintype.card V + 1), (-1 : ℚ) ^ (k + 1) * LinearMap.trace ℚ _ (φ k)) =
      (-1 : ℚ) ^ (n + 1) * LinearMap.trace ℚ _ (φ n) := by
    rw [Finset.sum_eq_single n]
    · intro k _ hk
      have := hvan k hk
      rw [HXLTJAux.trace_zero_of_sub, mul_zero]
    · intro hn
      rw [Finset.mem_range, not_lt] at hn
      rw [HXP7P410Aux.trace_high (by omega) (φ n), mul_zero]
  have h := (HXTROAux.hopf g hK hg φ hφ).trans (HXP7P410Aux.chain_sum K g)
  rw [ht, pow_succ, mul_neg_one, neg_mul, Finset.sum_neg_distrib, neg_inj] at h
  exact h

open Classical in
/-- Grouping the fixed faces of the flat subcomplex by their span. -/
theorem group_by_span {E : Type} [AddCommGroup E] [Module ℝ E] {V ι : Type} [Fintype V] [DecidableEq V]
    [Fintype ι] [PartialOrder ι] (K KY : Finset (Finset V)) (sp : Finset V → Submodule ℝ E)
    (val : ι → Submodule ℝ E) (hinj : Function.Injective val) (hle : ∀ a b : ι, a ≤ b ↔ val a ≤ val b)
    (Y : ι) (hKY : ∀ s, s ∈ KY ↔ s ∈ K ∧ sp s ≤ val Y) (g : Equiv.Perm V)
    (hflat : ∀ s ∈ K, (∀ x, g x ∈ s ↔ x ∈ s) → ∃ X : ι, val X = sp s)
    (hrank : ∀ s ∈ K, Module.finrank ℝ (sp s) = s.card) :
    (∑ s ∈ KY, (-1 : ℚ) ^ s.card * HXP7P410Aux.faceSign g s) =
      ∑ X ∈ (Finset.univ : Finset ι).filter (fun X => X ≤ Y),
        (-1 : ℚ) ^ Module.finrank ℝ (val X) *
          ∑ s ∈ K.filter (fun s => sp s = val X), HXP7P410Aux.faceSign g s := by
  classical
  let fixed (s : Finset V) := ∀ x, g x ∈ s ↔ x ∈ s
  let S := KY.filter fixed
  let D := (Finset.univ : Finset ι).filter (fun X => X ≤ Y)
  let weight (s : Finset V) := (-1 : ℚ) ^ s.card * HXP7P410Aux.faceSign g s
  have hs_data {s} (hs : s ∈ S) : s ∈ K ∧ sp s ≤ val Y ∧ fixed s := by
    obtain ⟨h, hf⟩ := Finset.mem_filter.mp hs
    exact ⟨((hKY s).1 h).1, ((hKY s).1 h).2, hf⟩
  let key (s : Finset V) : ι :=
    if hs : s ∈ S then Classical.choose (hflat s (hs_data hs).1 (hs_data hs).2.2) else Y
  have hkey {s} (hs : s ∈ S) : val (key s) = sp s := by
    simp only [key, dite_eq_left hs]
    exact Classical.choose_spec (hflat s (hs_data hs).1 (hs_data hs).2.2)
  have hto : ∀ s ∈ S, key s ∈ D := by
    intro s hs
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hle _ _).2 ?_⟩
    rw [hkey hs]
    exact (hs_data hs).2.1
  have hfiber (X : ι) (hX : X ∈ D) :
      S.filter (fun s => key s = X) = (K.filter (fun s => sp s = val X)).filter fixed := by
    ext s
    constructor
    · intro hs
      obtain ⟨hS, hk⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨(hs_data hS).1, (hkey hS).symm.trans (congrArg val hk)⟩, (hs_data hS).2.2⟩
    · intro hs
      obtain ⟨h, hf⟩ := Finset.mem_filter.mp hs
      obtain ⟨hK, hsp⟩ := Finset.mem_filter.mp h
      have hXY : val X ≤ val Y := (hle _ _).1 (Finset.mem_filter.mp hX).2
      have hS : s ∈ S := Finset.mem_filter.mpr ⟨(hKY s).2 ⟨hK, by rw [hsp]; exact hXY⟩, hf⟩
      exact Finset.mem_filter.mpr ⟨hS, hinj ((hkey hS).trans hsp)⟩
  have hrestrict (T : Finset (Finset V)) : ∑ s ∈ T.filter fixed, weight s = ∑ s ∈ T, weight s := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hf : fixed s
    · rw [ite_eq_left hf]
    · have hz : weight s = 0 := by
        simp only [weight, HXP7P410Aux.faceSign, dite_eq_right (show ¬ ∀ x, g x ∈ s ↔ x ∈ s from hf), mul_zero]
      rw [ite_eq_right hf, hz]
  calc
    _ = ∑ s ∈ S, weight s := (hrestrict KY).symm
    _ = ∑ X ∈ D, ∑ s ∈ S.filter (fun s => key s = X), weight s :=
      (Finset.sum_fiberwise_of_maps_to hto weight).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun X hX => ?_
      rw [hfiber X hX, hrestrict, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      obtain ⟨hs, he⟩ := Finset.mem_filter.mp hs
      have hr := hrank s hs
      rw [he] at hr
      simp only [weight, hr]

end HXP7P410MCore

namespace HXP7P410MAux

open Finset F1 F16 F18 FUSS P1OF P7P410M

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open private face_model face_span from Library.Steps.P7p37
open private HXP7P410Aux.faceSign HXP7P410Aux.sign_independent from Library.Steps.P7p410

local notation:max "ρ" Q:max => F16.CoxeterSystem.geometricRepresentation (CoxFactor.cs Q)

variable (Q : CoxFactor) (χ : Bicolouring Q.cs) (m : ℕ)

private theorem mem_Xm {s : Finset (Vt Q χ m)} :
    s ∈ Xm Q χ m ↔ s.map (Function.Embedding.subtype _) ∈ cpfL Q.cs χ m := by
  simp only [Xm, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem sub_face {S T : Finset (FussVtx Q.B)} (hS : S ∈ cpfL Q.cs χ m) (hT : T ⊆ S) :
    T ∈ cpfL Q.cs χ m := by
  classical
  obtain ⟨f, hf, u, rfl⟩ := (face_model (Q := Q)).1 hS
  refine (face_model (Q := Q)).2 ⟨f.filter (fun a => (⟨a.1, a.2, ρ Q u (lamL χ a)⟩ : FussVtx Q.B) ∈ T),
    P1FCP.gammaP_sub χ m hf (Finset.filter_subset _ _), u, ?_⟩
  ext x
  unfold pf
  constructor
  · intro hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp ha).2
  · intro hx
    have hxS := hT hx
    unfold pf at hxS
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxS
    exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hx⟩, rfl⟩

private theorem labels_inj {S : Finset (FussVtx Q.B)} (hS : S ∈ cpfL Q.cs χ m)
    {x y : FussVtx Q.B} (hx : x ∈ S) (hy : y ∈ S) (hr : x.root = y.root) (hc : x.colour = y.colour) : x = y := by
  classical
  obtain ⟨f, _, u, rfl⟩ := (face_model (Q := Q)).1 hS
  unfold pf at hx hy
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
  have h : a = b := Prod.ext hr hc
  subst h
  rfl

private theorem spanPts_act (w : Q.G) (S : Finset (FussVtx Q.B)) :
    P1BLC.spanPts (S.image (P1BLK.actVtx Q.cs w)) = (P1BLC.spanPts S).map (ρ Q w) := by
  classical
  unfold P1BLC.spanPts
  rw [Submodule.map_span]
  simp only [Finset.image_image, Finset.coe_image, Set.image_image]
  rfl

private theorem spanF_le_iff (s : Finset (Vt Q χ m)) (Y : Submodule ℝ (Q.B →₀ ℝ)) :
    spanF Q χ m s ≤ Y ↔ ∀ v ∈ s, (v : FussVtx Q.B).pt ∈ Y := by
  classical
  unfold spanF P1BLC.spanPts
  rw [Submodule.span_le]
  constructor
  · intro h v hv
    exact h (Finset.mem_coe.mpr (P1FCP.mem_image_any.mpr ⟨_, Finset.mem_map.mpr ⟨v, hv, rfl⟩, rfl⟩))
  · intro h x hx
    obtain ⟨v, hv, rfl⟩ := P1FCP.mem_image_any.mp (Finset.mem_coe.mp hx)
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
    exact h u hu

private theorem mem_XY {Y : Submodule ℝ (Q.B →₀ ℝ)} {s : Finset (Vt Q χ m)} :
    s ∈ XY Q χ m Y ↔ s ∈ Xm Q χ m ∧ spanF Q χ m s ≤ Y := by
  classical
  rw [mem_Xm, spanF_le_iff]
  simp only [XY, P7P37.cpfFlatM, Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h v hv
    exact h v (Finset.mem_map.mpr ⟨v, hv, rfl⟩)
  · intro h v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
    exact h u hu

private theorem xy_complex (Y : Submodule ℝ (Q.B →₀ ℝ)) : LCTRO.IsCx (XY Q χ m Y) := by
  intro s hs t ht
  obtain ⟨hs, hspan⟩ := (mem_XY Q χ m).1 hs
  refine (mem_XY Q χ m).2 ⟨(mem_Xm Q χ m).2 (sub_face Q χ m ((mem_Xm Q χ m).1 hs) (Finset.map_subset_map.2 ht)),
    (spanF_le_iff Q χ m t Y).2 (fun v hv => (spanF_le_iff Q χ m s Y).1 hspan v (ht hv))⟩

private theorem span_flat_rank (hm : 1 ≤ m) {s : Finset (Vt Q χ m)} (hs : s ∈ Xm Q χ m) :
    P2T1.IsFlat Q.cs (spanF Q χ m s) ∧ Module.finrank ℝ (spanF Q χ m s) = s.card := by
  have h := face_span (Q := Q) (χ := χ) hm ((mem_Xm Q χ m).1 hs)
  unfold spanF
  exact ⟨h.1, h.2.trans (Finset.card_map _)⟩

private theorem exists_order (_hm : 1 ≤ m) : ∃ r : (Q.B →₀ ℝ) × ℕ → ℕ, IsLabOrd Q.cs χ m r := by
  classical
  let S := labelsM Q.cs m
  let idx : (Q.B →₀ ℝ) × ℕ → ℕ := fun a => if h : a ∈ S then (S.equivFin ⟨a, h⟩ : ℕ) else 0
  have hidx : ∀ a, idx a < S.card + 1 := by
    intro a
    by_cases h : a ∈ S
    · simp only [idx, dite_eq_left h]
      exact Nat.lt_succ_of_lt (S.equivFin ⟨a, h⟩).isLt
    · simp only [idx, dite_eq_right h]
      exact Nat.succ_pos _
  refine ⟨fun a => idx a + (S.card + 1) * pos χ m a, ?_, ?_⟩
  · intro a ha b hb hab
    have h1 := congrArg (fun n => n % (S.card + 1)) hab
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hidx _)] at h1
    have ha' : a ∈ S := ha
    have hb' : b ∈ S := hb
    simp only [idx, dite_eq_left ha', dite_eq_left hb'] at h1
    exact congrArg Subtype.val (S.equivFin.injective (Fin.ext h1))
  · intro a _ b _ hab
    calc idx a + (S.card + 1) * pos χ m a < (S.card + 1) + (S.card + 1) * pos χ m a :=
          Nat.add_lt_add_right (hidx a) _
      _ = (S.card + 1) * (pos χ m a + 1) := by ring
      _ ≤ (S.card + 1) * pos χ m b := Nat.mul_le_mul_left _ hab
      _ ≤ idx b + (S.card + 1) * pos χ m b := Nat.le_add_left _ _

private theorem xy_image (Y : Submodule ℝ (Q.B →₀ ℝ)) :
    (XY Q χ m Y).image (Finset.map (Function.Embedding.subtype _)) = P7P37.cpfFlatM Q.cs χ m Y := by
  classical
  ext t
  rw [Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    simpa only [XY, Finset.mem_filter, Finset.mem_univ, true_and] using hs
  · intro ht
    have ht' : t ∈ cpfL Q.cs χ m := (Finset.mem_filter.mp ht).1
    have hv : ∀ x ∈ t, x ∈ verts Q χ m := fun x hx =>
      Finset.mem_biUnion.mpr ⟨t, ht', hx⟩
    let s := t.subtype (fun x => x ∈ verts Q χ m)
    have he : s.map (Function.Embedding.subtype _) = t := Finset.subtype_map_of_mem hv
    refine ⟨s, ?_, he⟩
    simp only [XY, Finset.mem_filter, Finset.mem_univ, true_and, he]
    exact ht

private theorem rational_vanish (hm : 1 ≤ m) (Y : Submodule ℝ (Q.B →₀ ℝ))
    (hY : P2T1.IsFlat Q.cs Y) (k : ℕ) (hk : k ≠ Module.finrank ℝ Y) :
    Subsingleton (LCTRO.H (Vt Q χ m) (XY Q χ m Y) k) := by
  classical
  let e : Vt Q χ m ↪o FussVtx Q.B :=
    { toFun := Subtype.val, inj' := Subtype.val_injective, map_rel_iff' := Iff.rfl }
  obtain ⟨iso⟩ := HXSHCMAux.push_homology_equiv e (XY Q χ m Y) ((k : ℤ) - 1)
  have he : (XY Q χ m Y).image (Finset.map e.toEmbedding) = P7P37.cpfFlatM Q.cs χ m Y := xy_image Q χ m Y
  obtain ⟨r, hr⟩ := exists_order Q χ m hm
  let : Fintype Q.G := Fintype.ofFinite Q.G
  have hZ := (HXP7P37Aux.flat_homology Q.cs Q.irr χ m hm r hr Y hY).1 ((k : ℤ) - 1) (by omega)
  have : Subsingleton (F1.homology ((XY Q χ m Y).image (Finset.map e.toEmbedding)) ((k : ℤ) - 1)) :=
    he.symm ▸ hZ
  exact HXG1DAux.hq_of_hz (XY Q χ m Y) k iso.symm.injective.subsingleton

private theorem action_image (w : Q.G) (e : Equiv.Perm (Vt Q χ m))
    (he : ∀ v, (e v : FussVtx Q.B) = P1BLK.actVtx Q.cs w v) (s : Finset (Vt Q χ m)) :
    (s.map e.toEmbedding).map (Function.Embedding.subtype _) =
      (s.map (Function.Embedding.subtype _)).image (P1BLK.actVtx Q.cs w) := by
  classical
  rw [Finset.map_map, Finset.map_eq_image, Finset.map_eq_image, Finset.image_image]
  exact Finset.image_congr (fun v _ => he v)

private theorem dw_face (w : Q.G) (d e : Equiv.Perm (Vt Q χ m))
    (he : ∀ v, (e v : FussVtx Q.B) = P1BLK.actVtx Q.cs w v)
    (hd : ∀ s : Finset (Vt Q χ m), s ∈ Xm Q χ m ↔ s.map d.toEmbedding ∈ Xm Q χ m)
    (hspan : ∀ s ∈ Xm Q χ m, spanF Q χ m (s.map d.toEmbedding) = spanF Q χ m s)
    {s : Finset (Vt Q χ m)} (hs : s ∈ Xm Q χ m) :
    s.map (e.trans d).toEmbedding ∈ Xm Q χ m ∧
      spanF Q χ m (s.map (e.trans d).toEmbedding) = (spanF Q χ m s).map (ρ Q w) := by
  have hse : s.map e.toEmbedding ∈ Xm Q χ m := by
    rw [mem_Xm, action_image Q χ m w e he]
    exact act_face Q χ m w ((mem_Xm Q χ m).1 hs)
  have hm' : s.map (e.trans d).toEmbedding = (s.map e.toEmbedding).map d.toEmbedding := by
    rw [Finset.map_map]
    rfl
  refine ⟨by rw [hm']; exact (hd _).mp hse, ?_⟩
  rw [hm', hspan _ hse]
  unfold spanF
  rw [action_image Q χ m w e he, spanPts_act]

private theorem aX_eq_sum (X : Submodule ℝ (Q.B →₀ ℝ)) (g : Equiv.Perm (Vt Q χ m)) :
    aX Q χ m X g = ∑ s ∈ (Xm Q χ m).filter (fun s => spanF Q χ m s = X), HXP7P410Aux.faceSign g s := by
  classical
  unfold aX
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold HXP7P410Aux.faceSign
  by_cases h : ∀ x, g x ∈ s ↔ x ∈ s
  · simp only [dite_eq_left h]
    congr 3
    exact HXP7P410Aux.sign_independent _ _
  · simp only [dite_eq_right h]

open Classical in
private theorem action_face_sign (w : Q.G) (g : Equiv.Perm (Vt Q χ m))
    (hg : ∀ v, (g v : FussVtx Q.B) = P1BLK.actVtx Q.cs w v) {s : Finset (Vt Q χ m)}
    (hs : s ∈ Xm Q χ m) :
    HXP7P410Aux.faceSign g s = if spanF Q χ m s ≤ PRINTBR.fixSp Q.cs w then 1 else 0 := by
  classical
  have pointwise (h : ∀ x, g x ∈ s ↔ x ∈ s) (v : Vt Q χ m) (hv : v ∈ s) : g v = v := by
    apply Subtype.ext
    exact labels_inj Q χ m ((mem_Xm Q χ m).1 hs)
      (Finset.mem_map.mpr ⟨g v, (h v).mpr hv, rfl⟩) (Finset.mem_map.mpr ⟨v, hv, rfl⟩)
      (by rw [hg v]; rfl) (by rw [hg v]; rfl)
  by_cases h : spanF Q χ m s ≤ PRINTBR.fixSp Q.cs w
  · have hfix (v : Vt Q χ m) (hv : v ∈ s) : g v = v := by
      have hp := HXPRINTBR.mem_fix.mp ((spanF_le_iff Q χ m s _).mp h v hv)
      apply Subtype.ext
      rw [hg v]
      rcases v with ⟨⟨a, b, x⟩, _⟩
      change ρ Q w x = x at hp
      exact congrArg (FussVtx.mk a b) hp
    have hset (x : Vt Q χ m) : g x ∈ s ↔ x ∈ s := by
      constructor
      · intro hx
        simpa only [g.injective (hfix (g x) hx)] using hx
      · intro hx
        rwa [hfix x hx]
    have hperm : g.subtypePerm (p := fun x => x ∈ s) hset = 1 := by
      apply Equiv.ext
      intro v
      exact Subtype.ext (hfix v.1 v.2)
    rw [HXP7P410Aux.faceSign, dite_eq_left hset, hperm, ite_eq_left h]
    simp
  · have hn : ¬ ∀ x, g x ∈ s ↔ x ∈ s := by
      intro hset
      apply h
      apply (spanF_le_iff Q χ m s _).mpr
      intro v hv
      exact HXPRINTBR.mem_fix.mpr (congrArg FussVtx.pt ((hg v).symm.trans
        (congrArg Subtype.val (pointwise hset v hv))))
    rw [HXP7P410Aux.faceSign, dite_eq_right hn, ite_eq_right h]

open Classical in
private theorem action_count (w : Q.G) (g : Equiv.Perm (Vt Q χ m))
    (hg : ∀ v, (g v : FussVtx Q.B) = P1BLK.actVtx Q.cs w v) (X : Submodule ℝ (Q.B →₀ ℝ)) :
    aX Q χ m X g = if X ≤ PRINTBR.fixSp Q.cs w then
      (((Xm Q χ m).filter (fun s => spanF Q χ m s = X)).card : ℚ) else 0 := by
  classical
  rw [aX_eq_sum]
  by_cases h : X ≤ PRINTBR.fixSp Q.cs w
  · rw [ite_eq_left h, Finset.cast_card]
    refine Finset.sum_congr rfl fun s hs => ?_
    obtain ⟨hc, he⟩ := Finset.mem_filter.mp hs
    rw [action_face_sign Q χ m w g hg hc, he, ite_eq_left h]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun s hs => ?_
    obtain ⟨hc, he⟩ := Finset.mem_filter.mp hs
    rw [action_face_sign Q χ m w g hg hc, he, ite_eq_right h]

/-- The only face of span `0` is the empty face, and it has sign `1`. -/
private theorem aX_bot (hm : 1 ≤ m) (g : Equiv.Perm (Vt Q χ m))
    (h0 : ∅ ∈ Xm Q χ m) : aX Q χ m ⊥ g = 1 := by
  classical
  have hF : (Xm Q χ m).filter (fun s => spanF Q χ m s = ⊥) = {∅} := by
    ext s
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hs, he⟩
      have hr := (span_flat_rank Q χ m hm hs).2
      rw [he, finrank_bot] at hr
      exact Finset.card_eq_zero.mp hr.symm
    · rintro rfl
      refine ⟨h0, le_bot_iff.mp ((spanF_le_iff Q χ m ∅ ⊥).2 (by simp))⟩
  rw [aX_eq_sum, hF, Finset.sum_singleton]
  have hs : ∀ x, g x ∈ (∅ : Finset (Vt Q χ m)) ↔ x ∈ (∅ : Finset (Vt Q χ m)) := by simp
  have hperm : g.subtypePerm (p := fun x => x ∈ (∅ : Finset (Vt Q χ m))) hs = 1 := by
    apply Equiv.ext
    intro v
    exact absurd v.2 (Finset.notMem_empty _)
  rw [HXP7P410Aux.faceSign, dite_eq_left hs, hperm]
  simp

end HXP7P410MAux

namespace HXP7P410TAux

open Finset

/-- A linear map of a finite-dimensional real space that preserves a positive symmetric form has determinant
`(-1)^(codimension of its fixed space)` — first when it has no fixed vector. -/
theorem det_no_fixed {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (A : E →ₗ[ℝ] E) (β : LinearMap.BilinForm ℝ E) (hpos : ∀ x, x ≠ 0 → 0 < β x x)
    (hinv : ∀ x y, β (A x) (A y) = β x y) (hfix : ∀ x, A x = x → x = 0) :
    LinearMap.det A = (-1 : ℝ) ^ Module.finrank ℝ E := by
  classical
  let b := Module.finBasis ℝ E
  let M := LinearMap.toMatrix b b A
  let G := LinearMap.BilinForm.toMatrix b β
  have hG : G.det ≠ 0 := by
    have hn : β.Nondegenerate := by
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;>
      · by_contra h
        exact absurd (hx x) (hpos x h).ne'
    exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1 hn
  have hMGM : M.transpose * G * M = G := by
    have h : β.comp A A = β := by
      apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
      exact hinv x y
    have h' := LinearMap.BilinForm.toMatrix_comp b b β A A
    rw [h] at h'
    exact h'.symm
  have hM1 : (M - 1).det ≠ 0 := by
    have e : M - 1 = LinearMap.toMatrix b b (A - 1) := by
      rw [map_sub, LinearMap.toMatrix_one]
    rw [e, LinearMap.det_toMatrix]
    refine (LinearMap.det_eq_zero_iff_ker_ne_bot.not).2 (not_not.2 ?_)
    refine LinearMap.ker_eq_bot'.2 fun x hx => hfix x ?_
    exact sub_eq_zero.1 hx
  have hkey : M.transpose * G * (M - 1) = (1 - M).transpose * G := by
    rw [Matrix.mul_sub, hMGM, Matrix.mul_one, Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul,
      Matrix.one_mul]
  have h := congrArg Matrix.det hkey
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_transpose,
    show 1 - M = -(M - 1) by abel, Matrix.det_neg, Fintype.card_fin] at h
  have hd : M.det = (-1 : ℝ) ^ Module.finrank ℝ E := by
    refine mul_right_cancel₀ (mul_ne_zero hG hM1) ?_
    linear_combination h
  rw [← LinearMap.det_toMatrix b]
  exact hd

/-- The same with a fixed space: `det A = (-1)^(dim E - dim (ker (A - 1)))`. -/
theorem det_orth {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (A : E →ₗ[ℝ] E) (β : LinearMap.BilinForm ℝ E) (hsym : ∀ x y, β x y = β y x)
    (hpos : ∀ x, x ≠ 0 → 0 < β x x) (hinv : ∀ x y, β (A x) (A y) = β x y) :
    LinearMap.det A = (-1 : ℝ) ^ (Module.finrank ℝ E - Module.finrank ℝ (LinearMap.ker (A - 1))) := by
  classical
  let F := LinearMap.ker (A - 1)
  let P := β.orthogonal F
  have hF : ∀ x ∈ F, A x = x := fun x hx => sub_eq_zero.1 (LinearMap.mem_ker.1 hx)
  have hrefl : β.IsRefl := fun x y h => (hsym y x).trans h
  have hdis : Disjoint F P := by
    rw [Submodule.disjoint_def]
    intro x hx hxP
    by_contra h
    exact absurd (hxP x hx) (hpos x h).ne'
  have hres : (β.restrict F).Nondegenerate := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;>
    · by_contra h
      exact absurd (hx x) (hpos x.1 (fun e => h (Subtype.ext e))).ne'
  have hc : IsCompl F P := LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hrefl hres
  have hAP : ∀ x ∈ P, A x ∈ P := by
    intro x hx f hf
    have h := hinv f x
    rw [hF f hf] at h
    exact h.trans (hx f hf)
  let e := Submodule.prodEquivOfIsCompl F P hc
  have hconj : A = (e : (F × P) →ₗ[ℝ] E) ∘ₗ (LinearMap.prodMap LinearMap.id (A.restrict hAP)) ∘ₗ
      (e.symm : E →ₗ[ℝ] (F × P)) := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    simp only [e, Submodule.coe_prodEquivOfIsCompl', LinearMap.prodMap_apply, LinearMap.id_apply, map_add]
    rw [hF _ y.1.2]
    rfl
  have hPfix : ∀ x : P, A.restrict hAP x = x → x = 0 := by
    intro x hx
    have h1 : A x.1 = x.1 := congrArg Subtype.val hx
    have h2 : x.1 ∈ F := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, h1]
      exact sub_self _
    exact Subtype.ext (Submodule.disjoint_def.1 hdis _ h2 x.2)
  have hP := det_no_fixed (A.restrict hAP) (β.restrict P)
    (fun x hx => hpos x.1 (fun e => hx (Subtype.ext e))) (fun x y => hinv x.1 y.1) hPfix
  have hdim : Module.finrank ℝ E - Module.finrank ℝ F = Module.finrank ℝ P := by
    have := Submodule.finrank_add_eq_of_isCompl hc
    omega
  change _ = (-1 : ℝ) ^ (Module.finrank ℝ E - Module.finrank ℝ F)
  rw [hdim, ← hP]
  conv_lhs => rw [hconj]
  rw [LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, one_mul]

/-- `det_orth` with the fixed space given as any subspace with the right members. -/
theorem det_orth_fix {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (A : E →ₗ[ℝ] E) (β : LinearMap.BilinForm ℝ E) (hsym : ∀ x y, β x y = β y x)
    (hpos : ∀ x, x ≠ 0 → 0 < β x x) (hinv : ∀ x y, β (A x) (A y) = β x y)
    (F : Submodule ℝ E) (hF : ∀ x, x ∈ F ↔ A x = x) :
    LinearMap.det A = (-1 : ℝ) ^ (Module.finrank ℝ E - Module.finrank ℝ F) := by
  have h : LinearMap.ker (A - 1) = F := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, hF]
    rfl
  rw [← h]
  exact det_orth A β hsym hpos hinv

/-- An invariant positive symmetric form for a finite group acting on `B →₀ ℝ`: the average of the dot product. -/
theorem exists_form {B G : Type} [Fintype B] [Group G] [Fintype G] (ρ : G → (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ))
    (h1 : ∀ x, ρ 1 x = x) (hmul : ∀ a b x, ρ (a * b) x = ρ a (ρ b x)) :
    ∃ β : LinearMap.BilinForm ℝ (B →₀ ℝ), (∀ x y, β x y = β y x) ∧ (∀ x, x ≠ 0 → 0 < β x x) ∧
      ∀ w x y, β (ρ w x) (ρ w y) = β x y := by
  classical
  let dot : LinearMap.BilinForm ℝ (B →₀ ℝ) := LinearMap.mk₂ ℝ (fun x y => ∑ i, x i * y i)
    (fun a b c => by simp only [Finsupp.add_apply, add_mul, Finset.sum_add_distrib])
    (fun r a b => by simp only [Finsupp.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (fun a b c => by simp only [Finsupp.add_apply, mul_add, Finset.sum_add_distrib])
    (fun r a b => by simp only [Finsupp.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum])
  have hdot : ∀ x y, dot x y = ∑ i, x i * y i := fun _ _ => rfl
  refine ⟨∑ g : G, dot.compl₁₂ (ρ g) (ρ g), ?_, ?_, ?_⟩
  · intro x y
    simp only [LinearMap.sum_apply, LinearMap.compl₁₂_apply, hdot]
    exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
  · intro x hx
    simp only [LinearMap.sum_apply, LinearMap.compl₁₂_apply, hdot]
    refine Finset.sum_pos' (fun g _ => Finset.sum_nonneg fun i _ => mul_self_nonneg _) ⟨1, Finset.mem_univ _, ?_⟩
    rw [h1]
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hx
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.2 hi⟩
  · intro w x y
    simp only [LinearMap.sum_apply, LinearMap.compl₁₂_apply, ← hmul]
    exact Equiv.sum_comp (Equiv.mulRight w) (fun g => dot (ρ g x) (ρ g y))

end HXP7P410TAux

namespace HXP7P410MAux

open Finset F1 F16 F18 FUSS P1OF P7P410M

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

open private flat_alternating from Library.Steps.P7p37
open private HXP7P410Aux.faceSign from Library.Steps.P7p410

local notation:max "ρ" Q:max => F16.CoxeterSystem.geometricRepresentation (CoxFactor.cs Q)

variable (Q : CoxFactor) (χ : Bicolouring Q.cs) (m : ℕ)

theorem det_flat (w : Q.G) (Y : Submodule ℝ (Q.B →₀ ℝ)) (hY : ∀ x ∈ Y, ρ Q w x ∈ Y) :
    LinearMap.det (A := ℝ) (M := Y) ((ρ Q w).restrict hY) =
      (-1 : ℝ) ^ (Module.finrank ℝ Y - Module.finrank ℝ (Y ⊓ PRINTBR.fixSp Q.cs w : Submodule ℝ (Q.B →₀ ℝ))) := by
  classical
  let : Fintype Q.G := Fintype.ofFinite Q.G
  obtain ⟨β, hsym, hpos, hinv⟩ := HXP7P410TAux.exists_form (fun g : Q.G => ρ Q g)
    (fun x => HXPRINTBR.mem_fix.mp (HXPRINTBR.fix_one Q.cs x)) (fun a b x => by rw [map_mul]; rfl)
  obtain ⟨A, hAdef⟩ : ∃ A, A = (ρ Q w).restrict hY := ⟨_, rfl⟩
  rw [← hAdef]
  let C : LinearMap.BilinForm ℝ Y := β.compl₁₂ Y.subtype Y.subtype
  have hAv : ∀ x : Y, (A x).1 = ρ Q w x.1 := fun x => by rw [hAdef]; rfl
  have hA : ∀ x y : Y, C (A x) (A y) = C x y := fun x y => by
    change β (A x).1 (A y).1 = β x.1 y.1
    rw [hAv, hAv]
    exact hinv w x.1 y.1
  have hS : ∀ x y : Y, C x y = C y x := fun x y => hsym x.1 y.1
  have hP : ∀ x : Y, x ≠ 0 → 0 < C x x := fun x hx => hpos x.1 (fun e => hx (Subtype.ext e))
  have hF : ∀ x : Y, x ∈ Submodule.comap Y.subtype (PRINTBR.fixSp Q.cs w) ↔ A x = x := fun x => by
    rw [Submodule.mem_comap]
    change x.1 ∈ PRINTBR.fixSp Q.cs w ↔ A x = x
    rw [HXPRINTBR.mem_fix, Subtype.ext_iff, hAv]
  have h := @HXP7P410TAux.det_orth_fix Y (Submodule.addCommGroup Y) (Submodule.module Y) inferInstance A C hS hP hA
    (Submodule.comap Y.subtype (PRINTBR.fixSp Q.cs w)) hF
  have hfr : Module.finrank ℝ (Submodule.comap Y.subtype (PRINTBR.fixSp Q.cs w)) =
      Module.finrank ℝ (Y ⊓ PRINTBR.fixSp Q.cs w : Submodule ℝ (Q.B →₀ ℝ)) := by
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]
  rw [hfr] at h
  exact h

private theorem flat_inf {X Z : Submodule ℝ (Q.B →₀ ℝ)} (hX : P2T1.IsFlat Q.cs X) (hZ : P2T1.IsFlat Q.cs Z) :
    P2T1.IsFlat Q.cs (X ⊓ Z) := by
  classical
  obtain ⟨A, hA, rfl⟩ := hX
  obtain ⟨B, hB, rfl⟩ := hZ
  refine ⟨A ∪ B, fun t ht => ?_, (Finset.iInf_union).symm⟩
  rcases Finset.mem_union.mp ht with h | h
  · exact hA t h
  · exact hB t h

private theorem hC_swap : P2L2.hC (P1T51B.swapC χ) = P2L2.hC χ := by
  unfold P2L2.hC PRINTBR.coxC
  simp only [HXP1T51BAux.Half.swap_prod, Bool.not_true, Bool.not_false]
  have e' : χ.prod false * χ.prod true = (χ.prod true * χ.prod false)⁻¹ := by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_left (HXP1T51BAux.Half.prod_mul_self χ false),
      inv_eq_of_mul_eq_one_left (HXP1T51BAux.Half.prod_mul_self χ true)]
  rw [e', orderOf_inv]

/-- The alternating face count of `CPF^(m)_Z` on a flat `Z`. -/
private theorem xy_alternating (hm : 1 ≤ m) (Z : Submodule ℝ (Q.B →₀ ℝ)) (hZ : P2T1.IsFlat Q.cs Z) :
    (∑ s ∈ XY Q χ m Z, (-1 : ℚ) ^ s.card) =
      (-((m : ℚ) * (P2L2.hC χ : ℚ)) - 1) ^ Module.finrank ℝ Z := by
  classical
  have h := flat_alternating Q χ hm Z hZ
  rw [hC_swap] at h
  have h' : (∑ S ∈ P7P37.cpfFlatM Q.cs χ m Z, (-1 : ℤ) ^ S.card) =
      (-((m : ℤ) * (P2L2.hC χ : ℤ)) - 1) ^ Module.finrank ℝ Z := by
    refine Eq.trans (Finset.sum_congr ?_ fun _ _ => rfl) h
    ext S
    simp only [P7P37.cpfFlatM, Finset.mem_filter]
  rw [← xy_image Q χ m Z, Finset.sum_image (fun a _ b _ hab => Finset.map_injective _ hab)] at h'
  simp only [Finset.card_map] at h'
  have := congrArg (fun z : ℤ => (z : ℚ)) h'
  push_cast at this
  exact this

theorem plain_trace (hm : 1 ≤ m) (w : Q.G) (g : Equiv.Perm (Vt Q χ m))
    (hg : ∀ v, (g v : FussVtx Q.B) = P1BLK.actVtx Q.cs w v) (Y : P7P410.StableFlat Q w) :
    (∀ s ∈ XY Q χ m Y.1, s.map g.toEmbedding ∈ XY Q χ m Y.1) ∧
    ∀ φ, IndY Q χ m Y.1 g φ →
      (-1 : ℚ) ^ Module.finrank ℝ Y.1 * LinearMap.trace ℚ _ (φ (Module.finrank ℝ Y.1)) =
        (-((m : ℚ) * (P2L2.hC χ : ℚ)) - 1) ^
          Module.finrank ℝ (Y.1 ⊓ PRINTBR.fixSp Q.cs w : Submodule ℝ (Q.B →₀ ℝ)) := by
  classical
  have hface : ∀ s ∈ Xm Q χ m, s.map g.toEmbedding ∈ Xm Q χ m ∧
      spanF Q χ m (s.map g.toEmbedding) = (spanF Q χ m s).map (ρ Q w) := by
    intro s hs
    have h := dw_face Q χ m w (Equiv.refl _) g hg
      (fun t => by rw [show t.map (Equiv.refl (Vt Q χ m)).toEmbedding = t by ext; simp])
      (fun t _ => by rw [show t.map (Equiv.refl (Vt Q χ m)).toEmbedding = t by ext; simp]) hs
    simpa only [Equiv.trans_refl] using h
  have hgY : ∀ s ∈ XY Q χ m Y.1, s.map g.toEmbedding ∈ XY Q χ m Y.1 := by
    intro s hs
    obtain ⟨hs, hle⟩ := (mem_XY Q χ m).1 hs
    obtain ⟨hmap, hsp⟩ := hface s hs
    refine (mem_XY Q χ m).2 ⟨hmap, ?_⟩
    rw [hsp]
    exact (Submodule.map_mono hle).trans (le_of_eq Y.2.2)
  refine ⟨hgY, fun φ hφ => ?_⟩
  let : Fintype Q.G := Fintype.ofFinite Q.G
  have hfixflat : P2T1.IsFlat Q.cs (PRINTBR.fixSp Q.cs w) := HXP2CSAux.isFlat_fixSp Q.cs w
  rw [HXP7P410MCore.top_trace (XY Q χ m Y.1) (xy_complex Q χ m Y.1) _
    (rational_vanish Q χ m hm Y.1 Y.2.1) g hgY φ hφ,
    ← xy_alternating Q χ m hm _ (flat_inf Q Y.2.1 hfixflat)]
  have hset : XY Q χ m (Y.1 ⊓ PRINTBR.fixSp Q.cs w) =
      (XY Q χ m Y.1).filter (fun s => spanF Q χ m s ≤ PRINTBR.fixSp Q.cs w) := by
    ext s
    rw [Finset.mem_filter, mem_XY, mem_XY, le_inf_iff, and_assoc]
  rw [hset, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [action_face_sign Q χ m w g hg ((mem_XY Q χ m).1 hs).1]
  split_ifs <;> simp

end HXP7P410MAux

namespace CharacterValuedFlatMeasure

open F1 F16 F18 FUSS P1OF P7P410M HXP7P410MAux

attribute [local instance] FUSS.FussVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

open private face_model from Library.Steps.P7p37

private theorem empty_mem_Xm (Q : CoxFactor) (χ : Bicolouring Q.cs) (m : ℕ) :
    (∅ : Finset (Vt Q χ m)) ∈ Xm Q χ m := by
  refine (mem_Xm Q χ m).2 ?_
  rw [Finset.map_empty]
  refine (face_model (Q := Q)).2 ⟨∅, ?_, 1, by simp [P1OF.pf]⟩
  exact P1FCP.mem_filter_any.mpr ⟨Finset.empty_mem_powerset _, by simp⟩

private theorem flatOrigin (Q : CoxFactor) (χ : Bicolouring Q.cs) (m : ℕ) (hm : 1 ≤ m) :
    XY Q χ m (⊥ : Submodule ℝ (Q.B →₀ ℝ)) = {∅} := by
  ext s
  rw [mem_XY Q χ m, Finset.mem_singleton]
  constructor
  · rintro ⟨hs, hspan⟩
    have hr := (span_flat_rank Q χ m hm hs).2
    rw [le_bot_iff.mp hspan, finrank_bot] at hr
    exact Finset.card_eq_zero.mp hr.symm
  · rintro rfl
    exact ⟨empty_mem_Xm Q χ m, (spanF_le_iff Q χ m ∅ ⊥).2 (by simp)⟩

private lemma remove_dimension_sign (e f : ℕ) (T t : ℝ) (hf : f ≤ e)
    (h : (-1 : ℝ) ^ e * T = (-t - 1) ^ f) :
    T = (-1 : ℝ) ^ (e - f) * (t + 1) ^ f := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hf
  rw [Nat.add_sub_cancel_left]
  rw [show -t - 1 = (-1) * (t + 1) by ring, mul_pow, pow_add, mul_assoc] at h
  have hs := mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)) h
  rw [← hs, ← mul_assoc, ← mul_pow]
  simp

set_option maxHeartbeats 2200000 in
theorem proposition410 : Proposition410 := by
  classical
  intro Q χ m hm
  have hm' : 1 ≤ m := by omega
  refine ⟨flatOrigin Q χ m hm', fun w => ⟨?_, ?_, ?_⟩⟩
  · intro d
    let e := vertexAction Q χ m w
    let g := e.trans d.perm
    have hface s hs := dw_face Q χ m w d.perm e (vertexAction_spec Q χ m w)
      d.simplicial d.span_preserving (s := s) hs
    have hgY (Y : P7P410.StableFlat Q w) :
        ∀ s ∈ XY Q χ m Y.val, s.map g.toEmbedding ∈ XY Q χ m Y.val := by
      intro s hs
      obtain ⟨hs, hle⟩ := (mem_XY Q χ m).1 hs
      obtain ⟨hmap, hsp⟩ := hface s hs
      refine (mem_XY Q χ m).2 ⟨hmap, ?_⟩
      rw [hsp]
      exact (Submodule.map_mono hle).trans (le_of_eq Y.property.2)
    have hmaps (Y : P7P410.StableFlat Q w) := (LCTRO.unitProof_TRO (Vt Q χ m)
      (XY Q χ m Y.val) g (xy_complex Q χ m Y.val) (hgY Y)).1
    choose F hF using hmaps
    let Λ (Y : P7P410.StableFlat Q w) := topTrace Q χ m Y.val (F Y)
    have htrace (Y : P7P410.StableFlat Q w) :
        (-1 : ℚ) ^ Module.finrank ℝ Y.val * Λ Y =
          ∑ X ∈ (Finset.univ : Finset (P7P410.StableFlat Q w)).filter (fun X => X ≤ Y),
            (-1 : ℚ) ^ Module.finrank ℝ X.val * aX Q χ m X.val g := by
      refine (HXP7P410MCore.top_trace (XY Q χ m Y.val) (xy_complex Q χ m Y.val) _
        (rational_vanish Q χ m hm' Y.val Y.property.1) g (hgY Y) (F Y) (hF Y)).trans ?_
      simp only [aX_eq_sum]
      refine HXP7P410MCore.group_by_span (Xm Q χ m) (XY Q χ m Y.val) (spanF Q χ m)
        (fun X : P7P410.StableFlat Q w => X.val) Subtype.val_injective (fun _ _ => Iff.rfl) Y
        (fun s => mem_XY Q χ m) g ?_ (fun s hs => (span_flat_rank Q χ m hm' hs).2)
      intro s hs hfix
      have hmap : s.map g.toEmbedding = s := by
        refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by rw [Finset.card_map])
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
        exact (hfix y).2 hy
      refine ⟨⟨spanF Q χ m s, (span_flat_rank Q χ m hm' hs).1, ?_⟩, rfl⟩
      rw [← (hface s hs).2, hmap]
    have hinv := (P7V.unitProof_P7MOEB (P7P410.StableFlat Q w)
      (fun X => Module.finrank ℝ X.val) Λ (fun X => aX Q χ m X.val g)).mp htrace
    refine ⟨F, hF, htrace, hinv, fun Y hY => ?_⟩
    have hcount : aX Q χ m Y.val g = 1 := by
      rw [hY]
      exact aX_bot Q χ m hm' g (empty_mem_Xm Q χ m)
    refine ⟨hcount, ?_⟩
    have hinterval : (Finset.univ : Finset (P7P410.StableFlat Q w)).filter
        (fun X => X ≤ Y) = {Y} := by
      ext X
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h⟩
        have hX : X.val ≤ Y.val := h
        rw [hY, le_bot_iff] at hX
        exact Subtype.ext (hX.trans hY.symm)
      · rintro rfl
        exact ⟨Finset.mem_univ _, le_rfl⟩
    have h := htrace Y
    rw [hinterval, Finset.sum_singleton, hcount] at h
    exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℚ) ≠ 0)) h
  · intro X _
    exact action_count Q χ m w (vertexAction Q χ m w) (vertexAction_spec Q χ m w) X
  · intro Y
    let e := vertexAction Q χ m w
    obtain ⟨hgY, ht⟩ := plain_trace Q χ m hm' w e (vertexAction_spec Q χ m w) Y
    obtain ⟨F, hF⟩ := (LCTRO.unitProof_TRO (Vt Q χ m)
      (XY Q χ m Y.val) e (xy_complex Q χ m Y.val) hgY).1
    refine ⟨F, hF, ?_⟩
    have hr := congrArg (fun q : ℚ => (q : ℝ)) (ht F hF)
    push_cast at hr
    unfold detOn
    rw [det_flat]
    exact remove_dimension_sign _ _ _ _ (Submodule.finrank_mono inf_le_left) hr

end CharacterValuedFlatMeasure
