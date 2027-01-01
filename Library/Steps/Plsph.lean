/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fansphere
public import Library.Base001.Sphere

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace PLSPH

open F1 F74

/-- The closed simplex of the face `s` in the geometric realization: barycentric coordinates on `s`. -/
def closedSimplex {ι : Type} (s : Finset ι) : Set (ι → ℝ) := {t | (∀ i, 0 ≤ t i) ∧ (∀ i ∉ s, t i = 0) ∧ ∑ i ∈ s, t i = 1}

/-- The relative interior of the convex hull of the points `a q`, `q ∈ c` (used for affinely independent points): all convex combinations with positive coefficients. It is
empty for `c = ∅`. -/
def openHull {κ ι : Type} (a : κ → ι → ℝ) (c : Finset κ) : Set (ι → ℝ) := {t | ∃ l : κ → ℝ, (∀ q ∈ c, 0 < l q) ∧ ∑ q ∈ c, l q = 1 ∧ t = ∑ q ∈ c, l q • a q}

/-- `Δ'` is a complex and `a` places its vertices in `|Δ|` such that (i) the points of each face are affinely independent and lie in one
closed simplex of `|Δ|`; (ii) each point of `|Δ|` is in the relative interior of the simplex of exactly one face of `Δ'`. -/
def IsSubdivision {κ ι : Type} [LinearOrder κ] (Δ' : Finset (Finset κ)) (a : κ → ι → ℝ) (Δ : Finset (Finset ι)) : Prop :=
  IsComplex Δ' ∧ (∀ c ∈ Δ', AffineIndependent ℝ (fun q : c => a (q : κ)) ∧ (c.Nonempty → ∃ s ∈ Δ, ∀ q ∈ c, a q ∈ closedSimplex s)) ∧
    ∀ t ∈ P5C511S.Realization Δ, ∃! c, c ∈ Δ' ∧ t ∈ openHull a c

/-- the two complexes have a common subdivision (one complex `Δ'`, placed in `|Δ|` by `a` and in `|Γ|` by `b`). -/
def PLHomeo {ι ι' : Type} (Δ : Finset (Finset ι)) (Γ : Finset (Finset ι')) : Prop :=
  ∃ (κ : Type) (_ : LinearOrder κ) (Δ' : Finset (Finset κ)) (a : κ → ι → ℝ) (b : κ → ι' → ℝ), IsSubdivision Δ' a Δ ∧ IsSubdivision Δ' b Γ

/-- PL homeomorphic, equivariantly for a group `G` that acts on the three sets of vertices. -/
def PLHomeoG (G : Type) [Group G] {ι ι' : Type} [MulAction G ι] [MulAction G ι'] (Δ : Finset (Finset ι)) (Γ : Finset (Finset ι')) : Prop :=
  ∃ (κ : Type) (_ : LinearOrder κ) (_ : MulAction G κ) (Δ' : Finset (Finset κ)) (a : κ → ι → ℝ) (b : κ → ι' → ℝ), IsSubdivision Δ' a Δ ∧ IsSubdivision Δ' b Γ ∧
    (∀ g : G, ∀ c ∈ Δ', c.image (fun q => g • q) ∈ Δ') ∧
    ∀ g : G, ∀ c ∈ Δ', ∀ q ∈ c, (∀ i, a (g • q) (g • i) = a q i) ∧ ∀ j, b (g • q) (g • j) = b q j

/-- The boundary of the `d`-simplex: all proper subsets of a set with `d + 1` elements. For `d = 0` it is `{∅}`. -/
def bdry (d : ℕ) : Finset (Finset (Fin (d + 1))) := (Finset.univ : Finset (Fin (d + 1))).ssubsets

/-- it is PL homeomorphic to the boundary of the `d`-simplex, and the link of each face with `m` vertices is PL
homeomorphic to the boundary of the `(d - m)`-simplex (so `m ≤ d`). -/
def IsCombSphere {ι : Type} [LinearOrder ι] (Δ : Finset (Finset ι)) (d : ℕ) : Prop :=
  IsComplex Δ ∧ PLHomeo Δ (bdry d) ∧ ∀ s ∈ Δ, ∃ k, k + s.card = d ∧ PLHomeo (link Δ s) (bdry k)

/-- Two complete simplicial fans in one space `E` have a common refinement that is a complete simplicial fan in `E`: each of its
cones lies in a cone of the first fan and in a cone of the second fan. -/
def REFINE : Prop :=
  ∀ (U ι ι' : Type) [AddCommGroup U] [Module ℝ U] [LinearOrder ι] [LinearOrder ι'] (E : Submodule ℝ U) (ρ : ι → U) (Φ : Finset (Finset ι)) (σ : ι' → U)
    (Ψ : Finset (Finset ι')), IsCompleteFan E ρ Φ → IsCompleteFan E σ Ψ →
      ∃ (κ : Type) (_ : LinearOrder κ) (χ : κ → U) (Θ : Finset (Finset κ)), IsCompleteFan E χ Θ ∧
        ∀ c ∈ Θ, (∃ A ∈ Φ, coneOf χ c ⊆ coneOf ρ A) ∧ ∃ B ∈ Ψ, coneOf χ c ⊆ coneOf σ B

/-- If each cone of the complete simplicial fan `(χ, Θ)` lies in a cone of the complete simplicial fan `(ρ, Φ)` of the same
space, then `Θ` is a subdivision of the complex `Φ`; the place of a vertex `q` is the point of the realization of `Φ` on the ray of `χ q`. -/
def SUBDIV : Prop :=
  ∀ (U ι κ : Type) [AddCommGroup U] [Module ℝ U] [LinearOrder ι] [LinearOrder κ] (E : Submodule ℝ U) (ρ : ι → U) (Φ : Finset (Finset ι)) (χ : κ → U)
    (Θ : Finset (Finset κ)), IsCompleteFan E ρ Φ → IsCompleteFan E χ Θ → (∀ c ∈ Θ, ∃ A ∈ Φ, coneOf χ c ⊆ coneOf ρ A) →
      ∃ a : κ → ι → ℝ, (∀ c ∈ Θ, ∀ q ∈ c, a q ∈ P5C511S.Realization Φ ∧ ∃ r : ℝ, 0 < r ∧ FANSPHERE.fanPt ρ (a q) = r • χ q) ∧ IsSubdivision Θ a Φ

/-- (3) Theorem 4.3 (a): the complexes of two complete simplicial fans in one space are PL homeomorphic. -/
def SAMESPACE : Prop :=
  ∀ (U ι ι' : Type) [AddCommGroup U] [Module ℝ U] [LinearOrder ι] [LinearOrder ι'] (E : Submodule ℝ U) (ρ : ι → U) (Φ : Finset (Finset ι)) (σ : ι' → U)
    (Ψ : Finset (Finset ι')), IsCompleteFan E ρ Φ → IsCompleteFan E σ Ψ → PLHomeo Φ Ψ

/-- A finite group `G` acts on both sets of vertices and by linear maps `τ g` on the space; it maps faces to faces and moves the
vectors of both fans as `τ` says. Then the PL homeomorphism of (3) can be chosen equivariant for `G`. -/
def SYMMETRIC : Prop :=
  ∀ (U ι ι' G : Type) [AddCommGroup U] [Module ℝ U] [LinearOrder ι] [LinearOrder ι'] [Group G] [Finite G] [MulAction G ι] [MulAction G ι'] (τ : G →* Module.End ℝ U)
    (E : Submodule ℝ U) (ρ : ι → U) (Φ : Finset (Finset ι)) (σ : ι' → U) (Ψ : Finset (Finset ι')), IsCompleteFan E ρ Φ → IsCompleteFan E σ Ψ →
      (∀ g : G, ∀ c ∈ Φ, c.image (fun v => g • v) ∈ Φ) → (∀ g : G, ∀ c ∈ Φ, ∀ v ∈ c, ρ (g • v) = τ g (ρ v)) →
      (∀ g : G, ∀ c ∈ Ψ, c.image (fun v => g • v) ∈ Ψ) → (∀ g : G, ∀ c ∈ Ψ, ∀ v ∈ c, σ (g • v) = τ g (σ v)) → PLHomeoG G Φ Ψ

/-- Let `A` be a face of the complex of a complete simplicial fan in `E`, and `N` the span of its vectors. The classes in `U / N` of the vectors of
the link of `A` form a complete simplicial fan on the link of `A`, in the image of `E`; the dimension of this image is `dim E - |A|`. -/
def LINKS : Prop :=
  ∀ (U ι : Type) [AddCommGroup U] [Module ℝ U] [LinearOrder ι] (E : Submodule ℝ U) (ρ : ι → U) (Φ : Finset (Finset ι)), IsCompleteFan E ρ Φ → ∀ A ∈ Φ,
    IsCompleteFan (E.map (Submodule.span ℝ (ρ '' (A : Set ι))).mkQ) (fun v => (Submodule.span ℝ (ρ '' (A : Set ι))).mkQ (ρ v)) (link Φ A) ∧
      Module.finrank ℝ (E.map (Submodule.span ℝ (ρ '' (A : Set ι))).mkQ) + A.card = Module.finrank ℝ E

/-- the space `E` has finite dimension.

Source: the paper "Cluster parking functions and the doubled cluster fan", Lemma 7.12: the complex of a complete
simplicial fan is a combinatorial sphere.

Hand proof: Let E have dimension d. It has finite dimension, because finitely many rays span it.

Two complete simplicial fans in E have a common refinement that is again a complete simplicial fan. Its cones come
from the chains of the pairs of coordinate vectors with a common support. A cone of the refinement lies in a cone of
each fan. So the realization of each of the two complexes is subdivided by the same complex: a vertex of the
refinement is placed at the point of the realization on its ray. So the two complexes are piecewise linearly
homeomorphic.

Take as the second fan the fan of the simplex, with the rays of a basis and of minus the sum of the basis. Its complex
is the boundary of the simplex of dimension d. So the complex of the first fan is piecewise linearly homeomorphic to
this boundary.

Let A be a face with k vertices. The images of the rays of the link of A in the quotient of E by the span of the rays
of A give a complete simplicial fan on the link of A, in a space of dimension d-k. So the link is piecewise linearly
homeomorphic to the boundary of the simplex of dimension d-k.

Fidelity: "Piecewise linearly homeomorphic" means that the two complexes have a common subdivision. For d = 0 the
complex is {empty set}, and so is the boundary of the simplex of dimension 0. The statement is for every complete
simplicial fan in a subspace of a real vector space, not only for the fans of the paper. Each face is included in the
condition on links, also the empty one. -/
def SPHERE : Prop :=
  ∀ (U ι : Type) [AddCommGroup U] [Module ℝ U] [LinearOrder ι] (E : Submodule ℝ U) (ρ : ι → U) (Φ : Finset (Finset ι)), IsCompleteFan E ρ Φ →
    FiniteDimensional ℝ E ∧ IsCombSphere Φ (Module.finrank ℝ E)

def UNIT_PLSPH : Prop := REFINE ∧ SUBDIV ∧ SAMESPACE ∧ SYMMETRIC ∧ LINKS ∧ SPHERE

end PLSPH

namespace PLSPH

open F1 F74 FANSPHERE P5C511S

section Coord

variable {U ι : Type} [AddCommGroup U] [Module ℝ U]

/-- Nonnegative coordinates with support in a face. -/
def Adm (Φ : Finset (Finset ι)) (x : ι → ℝ) : Prop := (∀ a, 0 ≤ x a) ∧ ∃ c ∈ Φ, ∀ a ∉ c, x a = 0

/-- Extension by zero. -/
noncomputable def ez [DecidableEq ι] (c : Finset ι) (l : ι → ℝ) : ι → ℝ := fun a => if a ∈ c then l a else 0

theorem ez_in [DecidableEq ι] {c : Finset ι} {l : ι → ℝ} {a : ι} (h : a ∈ c) : ez c l a = l a := by unfold ez; simp [h]
theorem ez_out [DecidableEq ι] {c : Finset ι} {l : ι → ℝ} {a : ι} (h : a ∉ c) : ez c l a = 0 := by unfold ez; simp [h]
theorem ez_nonneg [DecidableEq ι] {c : Finset ι} {l : ι → ℝ} (h : ∀ a ∈ c, 0 ≤ l a) (a : ι) : 0 ≤ ez c l a := by
  by_cases ha : a ∈ c
  · rw [ez_in ha]; exact h a ha
  · rw [ez_out ha]
theorem fanPt_ez [DecidableEq ι] (ρ : ι → U) (c : Finset ι) (l : ι → ℝ) : fanPt ρ (ez c l) = ∑ a ∈ c, l a • ρ a := by
  rw [fanPt_eq ρ (s := c) (fun a ha => ez_out ha)]
  exact Finset.sum_congr rfl fun a ha => by rw [ez_in ha]

variable [LinearOrder ι] {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)}

theorem mem_cone {c : Finset ι} {z : U} : z ∈ coneOf ρ c ↔ ∃ x : ι → ℝ, (∀ a, 0 ≤ x a) ∧ (∀ a ∉ c, x a = 0) ∧ fanPt ρ x = z := by
  constructor
  · rintro ⟨l, h0, rfl⟩
    exact ⟨ez c l, ez_nonneg h0, fun a ha => ez_out ha, fanPt_ez ρ c l⟩
  · rintro ⟨x, h0, h1, rfl⟩
    exact ⟨x, fun a _ => h0 a, fanPt_eq ρ h1⟩

theorem exists_adm (h : IsCompleteFan E ρ Φ) {z : U} (hz : z ∈ E) : ∃ x, Adm Φ x ∧ fanPt ρ x = z := by
  obtain ⟨c, hc, hm⟩ := h.2.2.2.2 z hz
  obtain ⟨x, h0, h1, h2⟩ := mem_cone.1 hm
  exact ⟨x, ⟨h0, c, hc, h1⟩, h2⟩

theorem adm_inj (h : IsCompleteFan E ρ Φ) {x y : ι → ℝ} (hx : Adm Φ x) (hy : Adm Φ y) (he : fanPt ρ x = fanPt ρ y) : x = y := by
  obtain ⟨hx0, c, hc, hxc⟩ := hx
  obtain ⟨hy0, d, hd, hyd⟩ := hy
  exact coord_eq h hc hd hx0 hy0 hxc hyd he

theorem adm_mem (h : IsCompleteFan E ρ Φ) {x : ι → ℝ} (hx : Adm Φ x) : fanPt ρ x ∈ E := by
  obtain ⟨-, c, hc, hxc⟩ := hx
  exact fanPt_mem h hc hxc

/-- A complex with vectors in `E` such that each point of `E` has exactly one admissible coordinate vector is a complete simplicial fan. -/
theorem fan_of_unique (hΦ : IsComplex Φ) (hE : ∀ c ∈ Φ, ∀ a ∈ c, ρ a ∈ E) (hex : ∀ z ∈ E, ∃ x, Adm Φ x ∧ fanPt ρ x = z)
    (huniq : ∀ x y, Adm Φ x → Adm Φ y → fanPt ρ x = fanPt ρ y → x = y) : IsCompleteFan E ρ Φ := by
  refine ⟨hΦ, hE, fun c hc => ?_, fun c hc c' hc' => ?_, fun z hz => ?_⟩
  · have key : LinearIndepOn ℝ ρ (c : Set ι) := by
      rw [linearIndepOn_finset_iffₛ]
      intro f g hfg i hi
      let m : ℝ := ∑ j ∈ c, (|f j| + |g j|)
      have hm : ∀ j ∈ c, |f j| + |g j| ≤ m := fun j hj => Finset.single_le_sum (f := fun j => |f j| + |g j|) (fun b _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) hj
      have e := huniq (ez c fun j => f j + m) (ez c fun j => g j + m)
        ⟨ez_nonneg fun j hj => by have := hm j hj; have := neg_abs_le (f j); have := abs_nonneg (g j); linarith, c, hc, fun a ha => ez_out ha⟩
        ⟨ez_nonneg fun j hj => by have := hm j hj; have := neg_abs_le (g j); have := abs_nonneg (f j); linarith, c, hc, fun a ha => ez_out ha⟩
        (by rw [fanPt_ez, fanPt_ez]; simp only [add_smul, Finset.sum_add_distrib]; rw [hfg])
      have := congrFun e i
      rw [ez_in hi, ez_in hi] at this
      linarith
    exact key
  · ext z
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨x, hx0, hx1, hx2⟩ := mem_cone.1 h1
      obtain ⟨y, hy0, hy1, hy2⟩ := mem_cone.1 h2
      have e := huniq x y ⟨hx0, c, hc, hx1⟩ ⟨hy0, c', hc', hy1⟩ (hx2.trans hy2.symm)
      refine mem_cone.2 ⟨x, hx0, fun a ha => ?_, hx2⟩
      by_cases hac : a ∈ c
      · rw [e]; exact hy1 a fun h => ha (Finset.mem_inter.2 ⟨hac, h⟩)
      · exact hx1 a hac
    · intro h
      obtain ⟨x, hx0, hx1, hx2⟩ := mem_cone.1 h
      exact ⟨mem_cone.2 ⟨x, hx0, fun a ha => hx1 a fun h => ha (Finset.mem_inter.1 h).1, hx2⟩, mem_cone.2 ⟨x, hx0, fun a ha => hx1 a fun h => ha (Finset.mem_inter.1 h).2, hx2⟩⟩
  · obtain ⟨x, ⟨hx0, c, hc, hx1⟩, hx2⟩ := hex z hz
    exact ⟨c, hc, mem_cone.2 ⟨x, hx0, hx1, hx2⟩⟩

end Coord

/-! ## The common refinement -/

/-- A cell of the common refinement, given by the set of its nonzero coordinates. -/
@[ext] structure Cell (J : Type) where
  s : Set J

noncomputable instance (J : Type) : LinearOrder (Cell J) := IsWellOrder.linearOrder WellOrderingRel

section Chains

variable {J : Type} (W : Set (J → ℝ))

/-- The support set of a point of `W`. -/
def Good (K : Cell J) : Prop := K.s.Nonempty ∧ ∃ w ∈ W, Function.support w = K.s

/-- The chains of good cells. -/
def IsCh (c : Finset (Cell J)) : Prop := (∀ K ∈ c, Good W K) ∧ ∀ K ∈ c, ∀ K' ∈ c, K.s ⊆ K'.s ∨ K'.s ⊆ K.s

variable {W}

theorem IsCh.sub {c d : Finset (Cell J)} (h : IsCh W c) (hd : d ⊆ c) : IsCh W d := ⟨fun K hK => h.1 K (hd hK), fun K hK K' hK' => h.2 K (hd hK) K' (hd hK')⟩

variable {x : Cell J → J → ℝ} (hW0 : ∀ w ∈ W, ∀ j, 0 ≤ w j) (hfin : ∀ w ∈ W, (Function.support w).Finite)
  (hx : ∀ K, Good W K → x K ∈ W ∧ Function.support (x K) = K.s)

include hfin in
theorem exists_top {c : Finset (Cell J)} (hc : IsCh W c) (hne : c.Nonempty) : ∃ T ∈ c, ∀ K ∈ c, K.s ⊆ T.s := by
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image c (fun K => K.s.ncard) hne
  refine ⟨T, hT, fun K hK => ?_⟩
  rcases hc.2 K hK T hT with h | h
  · exact h
  · obtain ⟨-, w, hw, hs⟩ := hc.1 K hK
    exact (Set.eq_of_subset_of_ncard_le h (hmax K hK) (hs ▸ hfin w hw)).ge

include hW0 hx in
theorem x_nonneg {K : Cell J} (hK : Good W K) (j : J) : 0 ≤ x K j := hW0 _ (hx K hK).1 j

include hx in
theorem x_ne {K : Cell J} (hK : Good W K) {j : J} : x K j ≠ 0 ↔ j ∈ K.s := by
  rw [← (hx K hK).2]; exact Function.mem_support.symm

include hx in
theorem x_zero {K : Cell J} (hK : Good W K) {j : J} (hj : j ∉ K.s) : x K j = 0 := by
  by_contra h; exact hj ((x_ne hx hK).1 h)

include hW0 hx in
theorem x_pos {K : Cell J} (hK : Good W K) {j : J} (hj : j ∈ K.s) : 0 < x K j :=
  lt_of_le_of_ne (x_nonneg hW0 hx hK j) ((x_ne hx hK).2 hj).symm

include hW0 hfin hx in
/-- The top of a chain and its coefficient, read off from the sum. -/
theorem top_char {c : Finset (Cell J)} (hc : IsCh W c) (hne : c.Nonempty) {l : Cell J → ℝ} (hl : ∀ K ∈ c, 0 < l K) :
    ∃ T ∈ c, (∀ K ∈ c, K.s ⊆ T.s) ∧ (∀ j, j ∈ T.s ↔ (∑ K ∈ c, l K • x K) j ≠ 0) ∧ (∀ j, l T * x T j ≤ (∑ K ∈ c, l K • x K) j) ∧
      ∃ j ∈ T.s, (∑ K ∈ c, l K • x K) j = l T * x T j := by
  obtain ⟨T, hT, htop⟩ := exists_top hfin hc hne
  have hval : ∀ j, (∑ K ∈ c, l K • x K) j = ∑ K ∈ c, l K * x K j := fun j => by simp [Finset.sum_apply]
  have hge : ∀ j, l T * x T j ≤ (∑ K ∈ c, l K • x K) j := fun j => by
    rw [hval]
    exact Finset.single_le_sum (f := fun K => l K * x K j) (fun K hK => mul_nonneg (hl K hK).le (x_nonneg hW0 hx (hc.1 K hK) j)) hT
  refine ⟨T, hT, htop, fun j => ⟨fun hj => ?_, fun hj => ?_⟩, hge, ?_⟩
  · exact (lt_of_lt_of_le (mul_pos (hl T hT) (x_pos hW0 hx (hc.1 T hT) hj)) (hge j)).ne'
  · by_contra hn
    refine hj ?_
    rw [hval]
    exact Finset.sum_eq_zero fun K hK => by rw [x_zero hx (hc.1 K hK) fun h => hn (htop K hK h), mul_zero]
  · have : ∃ j ∈ T.s, ∀ K ∈ c.erase T, j ∉ K.s := by
      by_cases he : (c.erase T).Nonempty
      · obtain ⟨T1, hT1, htop1⟩ := exists_top hfin (hc.sub (Finset.erase_subset _ _)) he
        have hsub := htop T1 (Finset.mem_of_mem_erase hT1)
        have hnot : ¬ T.s ⊆ T1.s := fun h => (Finset.ne_of_mem_erase hT1) (Cell.ext (Set.Subset.antisymm hsub h))
        obtain ⟨j, hj, hj1⟩ := Set.not_subset.1 hnot
        exact ⟨j, hj, fun K hK h => hj1 (htop1 K hK h)⟩
      · obtain ⟨j, hj⟩ := (hc.1 T hT).1
        exact ⟨j, hj, fun K hK => absurd ⟨K, hK⟩ he⟩
    obtain ⟨j, hj, hj0⟩ := this
    refine ⟨j, hj, ?_⟩
    rw [hval, ← Finset.add_sum_erase _ _ hT, Finset.sum_eq_zero fun K hK => by rw [x_zero hx (hc.1 K (Finset.mem_of_mem_erase hK)) (hj0 K hK), mul_zero], add_zero]

include hW0 hfin hx in
/-- Uniqueness of the expression along a chain. -/
theorem chain_unique : ∀ (n : ℕ) {c c' : Finset (Cell J)}, c.card ≤ n → IsCh W c → IsCh W c' → ∀ {l l' : Cell J → ℝ}, (∀ K ∈ c, 0 < l K) → (∀ K ∈ c', 0 < l' K) →
    ∑ K ∈ c, l K • x K = ∑ K ∈ c', l' K • x K → c = c' ∧ ∀ K ∈ c, l K = l' K := by
  intro n
  induction n with
  | zero =>
    intro c c' hn hc hc' l l' hl hl' he
    have h0 : c = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hn)
    subst h0
    refine ⟨?_, fun K hK => absurd hK (Finset.notMem_empty K)⟩
    by_contra hne
    obtain ⟨T, hT, -, h1, -⟩ := top_char hW0 hfin hx hc' (Finset.nonempty_iff_ne_empty.2 (Ne.symm hne)) hl'
    obtain ⟨j, hj⟩ := (hc'.1 T hT).1
    exact (h1 j).1 hj (by rw [← he]; simp)
  | succ n ih =>
    intro c c' hn hc hc' l l' hl hl' he
    rcases c.eq_empty_or_nonempty with h0 | hne
    · subst h0
      refine ⟨?_, fun K hK => absurd hK (Finset.notMem_empty K)⟩
      by_contra hne
      obtain ⟨T, hT, -, h1, -⟩ := top_char hW0 hfin hx hc' (Finset.nonempty_iff_ne_empty.2 (Ne.symm hne)) hl'
      obtain ⟨j, hj⟩ := (hc'.1 T hT).1
      exact (h1 j).1 hj (by rw [← he]; simp)
    · obtain ⟨T, hT, -, h1, h2, i, hi, h3⟩ := top_char hW0 hfin hx hc hne hl
      have hne' : c'.Nonempty := by
        by_contra hn'
        rw [Finset.not_nonempty_iff_eq_empty] at hn'
        subst hn'
        exact (h1 i).1 hi (by rw [he]; simp)
      obtain ⟨T', hT', -, h1', h2', i', hi', h3'⟩ := top_char hW0 hfin hx hc' hne' hl'
      have hTT : T = T' := Cell.ext (Set.ext fun j => by rw [h1 j, h1' j, he])
      subst hTT
      have hlt : l T = l' T := by
        apply le_antisymm
        · have := h2 i'
          rw [he, h3'] at this
          exact le_of_mul_le_mul_right this (x_pos hW0 hx (hc.1 T hT) hi')
        · have := h2' i
          rw [← he, h3] at this
          exact le_of_mul_le_mul_right this (x_pos hW0 hx (hc.1 T hT) hi)
      have he' : ∑ K ∈ c.erase T, l K • x K = ∑ K ∈ c'.erase T, l' K • x K := by
        rw [← Finset.add_sum_erase _ _ hT, ← Finset.add_sum_erase _ _ hT', hlt] at he
        exact add_left_cancel he
      obtain ⟨e1, e2⟩ := ih (by rw [Finset.card_erase_of_mem hT]; omega) (hc.sub (Finset.erase_subset _ _)) (hc'.sub (Finset.erase_subset _ _))
        (fun K hK => hl K (Finset.mem_of_mem_erase hK)) (fun K hK => hl' K (Finset.mem_of_mem_erase hK)) he'
      refine ⟨by rw [← Finset.insert_erase hT, ← Finset.insert_erase hT', e1], fun K hK => ?_⟩
      by_cases hKT : K = T
      · rw [hKT]; exact hlt
      · exact e2 K (Finset.mem_erase.2 ⟨hKT, hK⟩)

include hW0 hfin hx in
/-- Existence of the expression along a chain. -/
theorem chain_exists (hdiff : ∀ w ∈ W, ∀ y ∈ W, Function.support y ⊆ Function.support w → ∀ μ : ℝ, (∀ j, 0 ≤ w j - μ * y j) → (w - μ • y) ∈ W) :
    ∀ (n : ℕ), ∀ w ∈ W, (Function.support w).ncard ≤ n → ∃ c, IsCh W c ∧ (∀ K ∈ c, K.s ⊆ Function.support w) ∧ ∃ l : Cell J → ℝ, (∀ K ∈ c, 0 < l K) ∧
      w = ∑ K ∈ c, l K • x K := by
  intro n
  induction n with
  | zero =>
    intro w hw hn
    have h0 : Function.support w = ∅ := (Set.ncard_eq_zero (hfin w hw)).1 (Nat.le_zero.1 hn)
    exact ⟨∅, ⟨by simp, by simp⟩, by simp, 0, by simp, by simpa using Function.support_eq_empty_iff.1 h0⟩
  | succ n ih =>
    intro w hw hn
    rcases (Function.support w).eq_empty_or_nonempty with h0 | hne
    · exact ⟨∅, ⟨by simp, by simp⟩, by simp, 0, by simp, by simpa using Function.support_eq_empty_iff.1 h0⟩
    · let T : Cell J := ⟨Function.support w⟩
      have hT : Good W T := ⟨hne, w, hw, rfl⟩
      obtain ⟨i, hi, hmin⟩ := Set.exists_min_image (Function.support w) (fun j => w j / x T j) (hfin w hw) hne
      have hxi : ∀ j ∈ Function.support w, 0 < x T j := fun j hj => x_pos hW0 hx hT hj
      have hwpos : ∀ j ∈ Function.support w, 0 < w j := fun j hj => lt_of_le_of_ne (hW0 w hw j) (Ne.symm hj)
      let μ : ℝ := w i / x T i
      have hμ : 0 < μ := div_pos (hwpos i hi) (hxi i hi)
      have hnn : ∀ j, 0 ≤ w j - μ * x T j := fun j => by
        by_cases hj : j ∈ Function.support w
        · have h1 : μ ≤ w j / x T j := hmin j hj
          rw [le_div_iff₀ (hxi j hj)] at h1
          linarith
        · rw [x_zero hx hT hj, mul_zero, sub_zero]; exact hW0 w hw j
      have hw' := hdiff w hw (x T) (hx T hT).1 (hx T hT).2.le μ hnn
      have hi0 : (w - μ • x T) i = 0 := by
        have : μ * x T i = w i := div_mul_cancel₀ _ (hxi i hi).ne'
        simp [this]
      have hsub : Function.support (w - μ • x T) ⊆ Function.support w \ {i} := by
        intro j hj
        refine ⟨fun h => hj ?_, fun h => hj ?_⟩
        · have h' : w j = 0 := h
          have : x T j = 0 := x_zero hx hT fun hn => hn h'
          simp [h', this]
        · rw [Set.mem_singleton_iff.1 h]; exact hi0
      have hcard : (Function.support (w - μ • x T)).ncard ≤ n := by
        have h1 := Set.ncard_le_ncard hsub ((hfin w hw).subset Set.diff_subset)
        have h2 := Set.ncard_diff_singleton_lt_of_mem hi (hfin w hw)
        omega
      obtain ⟨c, hc, hcs, l, hl, hs⟩ := ih _ hw' hcard
      have hTc : T ∉ c := fun h => (hsub (hcs T h hi)).2 rfl
      have hcs' : ∀ K ∈ c, K.s ⊆ T.s := fun K hK j hj => (hsub (hcs K hK hj)).1
      refine ⟨insert T c, ⟨fun K hK => ?_, fun K hK K' hK' => ?_⟩, fun K hK => ?_, fun K => if K = T then μ else l K, fun K hK => ?_, ?_⟩
      · rcases Finset.mem_insert.1 hK with rfl | h
        · exact hT
        · exact hc.1 K h
      · rcases Finset.mem_insert.1 hK with rfl | h
        · rcases Finset.mem_insert.1 hK' with rfl | h'
          · exact Or.inl subset_rfl
          · exact Or.inr (hcs' K' h')
        · rcases Finset.mem_insert.1 hK' with rfl | h'
          · exact Or.inl (hcs' K h)
          · exact hc.2 K h K' h'
      · rcases Finset.mem_insert.1 hK with rfl | h
        · exact subset_rfl
        · exact hcs' K h
      · rcases Finset.mem_insert.1 hK with rfl | h
        · simpa using hμ
        · have : K ≠ T := fun e => hTc (e ▸ h)
          simpa [this] using hl K h
      · rw [Finset.sum_insert hTc]
        have : ∑ K ∈ c, (if K = T then μ else l K) • x K = ∑ K ∈ c, l K • x K :=
          Finset.sum_congr rfl fun K hK => by rw [show (if K = T then μ else l K) = l K from by simp [show K ≠ T from fun e => hTc (e ▸ hK)]]
        rw [this, ← hs]
        simp

end Chains

end PLSPH

namespace PLSPH

open F1 F74 FANSPHERE P5C511S

section Ev

variable {U ι : Type} [AddCommGroup U] [Module ℝ U]

/-- The linear map `x ↦ ∑ a ∈ T, x a • ρ a`. -/
noncomputable def ev (ρ : ι → U) (T : Finset ι) : (ι → ℝ) →ₗ[ℝ] U := ∑ a ∈ T, (LinearMap.proj a : (ι → ℝ) →ₗ[ℝ] ℝ).smulRight (ρ a)

theorem ev_apply (ρ : ι → U) (T : Finset ι) (x : ι → ℝ) : ev ρ T x = ∑ a ∈ T, x a • ρ a := by
  simp [ev, LinearMap.sum_apply]

theorem ev_eq (ρ : ι → U) {T : Finset ι} {x : ι → ℝ} (h : ∀ a ∉ T, x a = 0) : ev ρ T x = fanPt ρ x := by
  rw [ev_apply, fanPt_eq ρ h]

theorem sum_zero_off {s t : Finset ι} {x : ι → ℝ} (hs : ∀ a ∉ s, x a = 0) (ht : ∀ a ∉ t, x a = 0) : ∑ a ∈ s, x a = ∑ a ∈ t, x a := by
  classical
  have h1 : ∑ a ∈ s ∩ t, x a = ∑ a ∈ s, x a := Finset.sum_subset Finset.inter_subset_left fun a ha hn => ht a fun h => hn (Finset.mem_inter.2 ⟨ha, h⟩)
  have h2 : ∑ a ∈ s ∩ t, x a = ∑ a ∈ t, x a := Finset.sum_subset Finset.inter_subset_right fun a ha hn => hs a fun h => hn (Finset.mem_inter.2 ⟨h, ha⟩)
  rw [← h1, h2]

theorem adm_pos [LinearOrder ι] {Φ : Finset (Finset ι)} (hΦ : IsComplex Φ) {x : ι → ℝ} (hx : Adm Φ x) : ∃ c ∈ Φ, (∀ a ∈ c, 0 < x a) ∧ ∀ a ∉ c, x a = 0 := by
  classical
  obtain ⟨h0, c, hc, h1⟩ := hx
  refine ⟨c.filter fun a => 0 < x a, hΦ.2 c hc _ (Finset.filter_subset _ _), fun a ha => (Finset.mem_filter.1 ha).2, fun a ha => ?_⟩
  by_cases hac : a ∈ c
  · by_contra hn
    exact ha (Finset.mem_filter.2 ⟨hac, lt_of_le_of_ne (h0 a) (Ne.symm hn)⟩)
  · exact h1 a hac

theorem adm_sub {Φ : Finset (Finset ι)} (ρ : ι → U) {x y : ι → ℝ} (hx : Adm Φ x) (hxy : ∀ a, x a = 0 → y a = 0) {μ : ℝ} (hnn : ∀ a, 0 ≤ x a - μ * y a) :
    Adm Φ (x - μ • y) ∧ fanPt ρ (x - μ • y) = fanPt ρ x - μ • fanPt ρ y := by
  obtain ⟨h0, c, hc, h1⟩ := hx
  have h2 : ∀ a ∉ c, y a = 0 := fun a ha => hxy a (h1 a ha)
  have h3 : ∀ a ∉ c, (x - μ • y) a = 0 := fun a ha => by simp [h1 a ha, h2 a ha]
  refine ⟨⟨fun a => by simpa using hnn a, c, hc, h3⟩, ?_⟩
  rw [← ev_eq ρ h3, ← ev_eq ρ h1, ← ev_eq ρ h2, map_sub, map_smul]

end Ev

section Refine

variable {U ι ι' : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder ι] [LinearOrder ι'] {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)} {σ : ι' → U}
  {Ψ : Finset (Finset ι')}

/-- The pairs of coordinate vectors of one point in the two fans. -/
def WW (ρ : ι → U) (Φ : Finset (Finset ι)) (σ : ι' → U) (Ψ : Finset (Finset ι')) : Set (ι ⊕ ι' → ℝ) :=
  {w | Adm Φ (w ∘ Sum.inl) ∧ Adm Ψ (w ∘ Sum.inr) ∧ fanPt ρ (w ∘ Sum.inl) = fanPt σ (w ∘ Sum.inr)}

theorem WW_nonneg : ∀ w ∈ WW ρ Φ σ Ψ, ∀ j, 0 ≤ w j := by
  rintro w ⟨h1, h2, -⟩ (a | b)
  · exact h1.1 a
  · exact h2.1 b

theorem WW_support {w : ι ⊕ ι' → ℝ} (hw : w ∈ WW ρ Φ σ Ψ) :
    Function.support w ⊆ Sum.inl '' ((Φ.biUnion id : Finset ι) : Set ι) ∪ Sum.inr '' ((Ψ.biUnion id : Finset ι') : Set ι') := by
  obtain ⟨⟨-, c, hc, h1⟩, ⟨-, d, hd, h2⟩, -⟩ := hw
  rintro (a | b) h
  · refine Or.inl ⟨a, Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨c, hc, ?_⟩), rfl⟩
    by_contra hn; exact h (h1 a hn)
  · refine Or.inr ⟨b, Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨d, hd, ?_⟩), rfl⟩
    by_contra hn; exact h (h2 b hn)

theorem WW_box_finite : (Sum.inl '' ((Φ.biUnion id : Finset ι) : Set ι) ∪ Sum.inr '' ((Ψ.biUnion id : Finset ι') : Set ι') : Set (ι ⊕ ι')).Finite :=
  ((Finset.finite_toSet _).image _).union ((Finset.finite_toSet _).image _)

theorem WW_finite : ∀ w ∈ WW ρ Φ σ Ψ, (Function.support w).Finite := fun _ hw => WW_box_finite.subset (WW_support hw)

theorem WW_diff : ∀ w ∈ WW ρ Φ σ Ψ, ∀ y ∈ WW ρ Φ σ Ψ, Function.support y ⊆ Function.support w → ∀ μ : ℝ, (∀ j, 0 ≤ w j - μ * y j) → (w - μ • y) ∈ WW ρ Φ σ Ψ := by
  rintro w ⟨h1, h2, h3⟩ y ⟨-, -, k3⟩ hs μ hnn
  have hz : ∀ j, w j = 0 → y j = 0 := fun j hj => by by_contra hn; exact hs hn hj
  obtain ⟨a1, a2⟩ := adm_sub ρ h1 (y := y ∘ Sum.inl) (fun a ha => hz _ ha) (fun a => hnn (Sum.inl a))
  obtain ⟨b1, b2⟩ := adm_sub σ h2 (y := y ∘ Sum.inr) (fun a ha => hz _ ha) (fun a => hnn (Sum.inr a))
  exact ⟨a1, b1, by change fanPt ρ (w ∘ Sum.inl - μ • (y ∘ Sum.inl)) = fanPt σ (w ∘ Sum.inr - μ • (y ∘ Sum.inr)); rw [a2, b2, h3, k3]⟩

theorem exists_chainSet (ρ : ι → U) (Φ : Finset (Finset ι)) (σ : ι' → U) (Ψ : Finset (Finset ι')) :
    ∃ Θ : Finset (Finset (Cell (ι ⊕ ι'))), ∀ c, c ∈ Θ ↔ IsCh (WW ρ Φ σ Ψ) c := by
  classical
  have hG : {K : Cell (ι ⊕ ι') | Good (WW ρ Φ σ Ψ) K}.Finite := by
    refine Set.Finite.subset (Set.Finite.preimage (f := Cell.s) (fun K _ K' _ h => Cell.ext h) (WW_box_finite (Φ := Φ) (Ψ := Ψ)).finite_subsets) ?_
    rintro K ⟨-, w, hw, hs⟩
    change K.s ⊆ _
    rw [← hs]; exact WW_support hw
  refine ⟨hG.toFinset.powerset.filter fun c => IsCh (WW ρ Φ σ Ψ) c, fun c => ?_⟩
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨fun K hK => hG.mem_toFinset.2 (h.1 K hK), h⟩⟩

variable {x : Cell (ι ⊕ ι') → ι ⊕ ι' → ℝ} (hx : ∀ K, Good (WW ρ Φ σ Ψ) K → x K ∈ WW ρ Φ σ Ψ ∧ Function.support (x K) = K.s)

include hx in
/-- The cells of a chain lie in one cone of each fan. -/
theorem chain_faces (hΦ : IsComplex Φ) (hΨ : IsComplex Ψ) {c : Finset (Cell (ι ⊕ ι'))} (hc : IsCh (WW ρ Φ σ Ψ) c) :
    ∃ A ∈ Φ, ∃ B ∈ Ψ, ∀ K ∈ c, (∀ a ∉ A, x K (Sum.inl a) = 0) ∧ ∀ b ∉ B, x K (Sum.inr b) = 0 := by
  rcases c.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, hΦ.1, ∅, hΨ.1, by simp⟩
  · obtain ⟨T, hT, htop⟩ := exists_top WW_finite hc hne
    obtain ⟨⟨⟨-, A, hA, h1⟩, ⟨-, B, hB, h2⟩, -⟩, hs⟩ := hx T (hc.1 T hT)
    have key : ∀ K ∈ c, ∀ j, x T j = 0 → x K j = 0 := fun K hK j hj => x_zero hx (hc.1 K hK) fun h => by
      have := htop K hK h
      rw [← hs] at this; exact this hj
    exact ⟨A, hA, B, hB, fun K hK => ⟨fun a ha => key K hK _ (h1 a ha), fun b hb => key K hK _ (h2 b hb)⟩⟩

include hx in
theorem chain_sum (hΦ : IsComplex Φ) (hΨ : IsComplex Ψ) {c : Finset (Cell (ι ⊕ ι'))} (hc : IsCh (WW ρ Φ σ Ψ) c) {l : Cell (ι ⊕ ι') → ℝ} (hl : ∀ K ∈ c, 0 ≤ l K) :
    (Adm Φ ((∑ K ∈ c, l K • x K) ∘ Sum.inl) ∧ fanPt ρ ((∑ K ∈ c, l K • x K) ∘ Sum.inl) = ∑ K ∈ c, l K • fanPt ρ (x K ∘ Sum.inl)) ∧
      (Adm Ψ ((∑ K ∈ c, l K • x K) ∘ Sum.inr) ∧ fanPt σ ((∑ K ∈ c, l K • x K) ∘ Sum.inr) = ∑ K ∈ c, l K • fanPt ρ (x K ∘ Sum.inl)) := by
  obtain ⟨A, hA, B, hB, h⟩ := chain_faces hx hΦ hΨ hc
  have hval : ∀ j, (∑ K ∈ c, l K • x K) j = ∑ K ∈ c, l K * x K j := fun j => by simp [Finset.sum_apply]
  have h0 : ∀ j, 0 ≤ (∑ K ∈ c, l K • x K) j := fun j => by
    rw [hval]; exact Finset.sum_nonneg fun K hK => mul_nonneg (hl K hK) (WW_nonneg _ (hx K (hc.1 K hK)).1 j)
  have hzA : ∀ a ∉ A, ((∑ K ∈ c, l K • x K) ∘ Sum.inl) a = 0 := fun a ha => by
    rw [Function.comp_apply, hval]; exact Finset.sum_eq_zero fun K hK => by rw [(h K hK).1 a ha, mul_zero]
  have hzB : ∀ b ∉ B, ((∑ K ∈ c, l K • x K) ∘ Sum.inr) b = 0 := fun b hb => by
    rw [Function.comp_apply, hval]; exact Finset.sum_eq_zero fun K hK => by rw [(h K hK).2 b hb, mul_zero]
  have eA : (∑ K ∈ c, l K • x K) ∘ Sum.inl = ∑ K ∈ c, l K • (x K ∘ Sum.inl) := by funext a; simp [Finset.sum_apply]
  have eB : (∑ K ∈ c, l K • x K) ∘ Sum.inr = ∑ K ∈ c, l K • (x K ∘ Sum.inr) := by funext a; simp [Finset.sum_apply]
  refine ⟨⟨⟨fun a => h0 _, A, hA, hzA⟩, ?_⟩, ⟨fun a => h0 _, B, hB, hzB⟩, ?_⟩
  · rw [← ev_eq ρ hzA, eA, map_sum]
    exact Finset.sum_congr rfl fun K hK => by rw [map_smul, ev_eq ρ (x := x K ∘ Sum.inl) (h K hK).1]
  · rw [← ev_eq σ hzB, eB, map_sum]
    exact Finset.sum_congr rfl fun K hK => by rw [map_smul, ev_eq σ (x := x K ∘ Sum.inr) (h K hK).2, (hx K (hc.1 K hK)).1.2.2]

include hx in
/-- the chain fan is complete and refines both fans. -/
theorem refine_core (h : IsCompleteFan E ρ Φ) (h' : IsCompleteFan E σ Ψ) {Θ : Finset (Finset (Cell (ι ⊕ ι')))} (hΘ : ∀ c, c ∈ Θ ↔ IsCh (WW ρ Φ σ Ψ) c) :
    IsCompleteFan E (fun K => fanPt ρ (x K ∘ Sum.inl)) Θ ∧
      ∀ c ∈ Θ, (∃ A ∈ Φ, coneOf (fun K => fanPt ρ (x K ∘ Sum.inl)) c ⊆ coneOf ρ A) ∧ ∃ B ∈ Ψ, coneOf (fun K => fanPt ρ (x K ∘ Sum.inl)) c ⊆ coneOf σ B := by
  have hcx : IsComplex Θ := ⟨(hΘ _).2 ⟨by simp, by simp⟩, fun s hs t hts => (hΘ _).2 (((hΘ _).1 hs).sub hts)⟩
  refine ⟨fan_of_unique hcx (fun c hc K hK => ?_) (fun z hz => ?_) (fun m m' hm hm' he => ?_), fun c hc => ?_⟩
  · exact adm_mem h (hx K (((hΘ _).1 hc).1 K hK)).1.1
  · obtain ⟨p, hp, hpz⟩ := exists_adm h hz
    obtain ⟨q, hq, hqz⟩ := exists_adm h' hz
    have hw : Sum.elim p q ∈ WW ρ Φ σ Ψ := ⟨by simpa using hp, by simpa using hq, by simpa using hpz.trans hqz.symm⟩
    obtain ⟨c, hc, -, l, hl, hs⟩ := chain_exists WW_nonneg WW_finite hx WW_diff _ _ hw le_rfl
    refine ⟨ez c l, ⟨ez_nonneg fun K hK => (hl K hK).le, c, (hΘ _).2 hc, fun K hK => ez_out hK⟩, ?_⟩
    rw [fanPt_ez, ← (chain_sum hx h.1 h'.1 hc fun K hK => (hl K hK).le).1.2, ← hs]
    simpa using hpz
  · obtain ⟨c, hc, hpos, hz⟩ := adm_pos hcx hm
    obtain ⟨c', hc', hpos', hz'⟩ := adm_pos hcx hm'
    have ec := chain_sum hx h.1 h'.1 ((hΘ _).1 hc) fun K hK => (hpos K hK).le
    have ec' := chain_sum hx h.1 h'.1 ((hΘ _).1 hc') fun K hK => (hpos' K hK).le
    rw [fanPt_eq _ hz, fanPt_eq _ hz'] at he
    have e1 := adm_inj h ec.1.1 ec'.1.1 (by rw [ec.1.2, ec'.1.2]; exact he)
    have e2 := adm_inj h' ec.2.1 ec'.2.1 (by rw [ec.2.2, ec'.2.2]; exact he)
    have e : ∑ K ∈ c, m K • x K = ∑ K ∈ c', m' K • x K := by
      funext j
      rcases j with a | b
      · exact congrFun e1 a
      · exact congrFun e2 b
    obtain ⟨e3, e4⟩ := chain_unique WW_nonneg WW_finite hx _ le_rfl ((hΘ _).1 hc) ((hΘ _).1 hc') hpos hpos' e
    funext K
    by_cases hK : K ∈ c
    · exact e4 K hK
    · rw [hz K hK, hz' K (e3 ▸ hK)]
  · obtain ⟨A, hA, B, hB, hAB⟩ := chain_faces hx h.1 h'.1 ((hΘ _).1 hc)
    refine ⟨⟨A, hA, ?_⟩, B, hB, ?_⟩
    · rintro _ ⟨l, hl, rfl⟩
      have e := (chain_sum hx h.1 h'.1 ((hΘ _).1 hc) hl).1
      refine mem_cone.2 ⟨_, e.1.1, fun a ha => ?_, e.2⟩
      simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_eq_zero fun K hK => by rw [(hAB K hK).1 a ha, mul_zero]
    · rintro _ ⟨l, hl, rfl⟩
      have e := (chain_sum hx h.1 h'.1 ((hΘ _).1 hc) hl).2
      refine mem_cone.2 ⟨_, e.1.1, fun a ha => ?_, e.2⟩
      simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_eq_zero fun K hK => by rw [(hAB K hK).2 a ha, mul_zero]

theorem exists_points (W : Set (ι ⊕ ι' → ℝ)) : ∃ x : Cell (ι ⊕ ι') → ι ⊕ ι' → ℝ, ∀ K, Good W K → x K ∈ W ∧ Function.support (x K) = K.s := by
  classical
  have : ∀ K : Cell (ι ⊕ ι'), ∃ w : ι ⊕ ι' → ℝ, Good W K → w ∈ W ∧ Function.support w = K.s := fun K => by
    by_cases hK : Good W K
    · obtain ⟨-, w, hw, hs⟩ := hK
      exact ⟨w, fun _ => ⟨hw, hs⟩⟩
    · exact ⟨0, fun h => absurd h hK⟩
  choose x hx using this
  exact ⟨x, hx⟩

/-- two complete simplicial fans in one space have a common refinement that is a complete simplicial fan. -/
theorem refinement (h : IsCompleteFan E ρ Φ) (h' : IsCompleteFan E σ Ψ) :
    ∃ (κ : Type) (_ : LinearOrder κ) (χ : κ → U) (Θ : Finset (Finset κ)), IsCompleteFan E χ Θ ∧
      ∀ c ∈ Θ, (∃ A ∈ Φ, coneOf χ c ⊆ coneOf ρ A) ∧ ∃ B ∈ Ψ, coneOf χ c ⊆ coneOf σ B := by
  obtain ⟨x, hx⟩ := exists_points (WW ρ Φ σ Ψ)
  obtain ⟨Θ, hΘ⟩ := exists_chainSet ρ Φ σ Ψ
  exact ⟨_, inferInstance, _, Θ, refine_core hx h h' hΘ⟩

end Refine

section Subdiv

variable {U ι κ : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder ι] [LinearOrder κ] {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)} {χ : κ → U}
  {Θ : Finset (Finset κ)}

theorem real_adm {t : ι → ℝ} (ht : t ∈ Realization Φ) : Adm Φ t := by
  obtain ⟨h0, s, hs, h1, -⟩ := ht
  exact ⟨h0, s, hs, h1⟩

theorem real_sum {t : ι → ℝ} (ht : t ∈ Realization Φ) {A : Finset ι} (hA : ∀ a ∉ A, t a = 0) : ∑ a ∈ A, t a = 1 := by
  obtain ⟨-, s, hs, h1, h2⟩ := ht
  rw [← h2]; exact sum_zero_off hA h1

theorem ray_mem_cone {c : Finset κ} {q : κ} (hq : q ∈ c) : χ q ∈ coneOf χ c :=
  ⟨fun b => if b = q then 1 else 0, fun b _ => by dsimp only; split_ifs <;> norm_num, by simp [hq]⟩

theorem smul_mem_cone {c : Finset κ} {z : U} (hz : z ∈ coneOf χ c) {r : ℝ} (hr : 0 ≤ r) : r • z ∈ coneOf χ c := by
  obtain ⟨l, hl, rfl⟩ := hz
  exact ⟨fun a => r * l a, fun a ha => mul_nonneg hr (hl a ha), by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun a _ => (mul_smul _ _ _).symm⟩

/-- if `a q` is the point of `|Φ|` on the ray of `χ q`, then `(Θ, a)` is a subdivision of `Φ`. -/
theorem subdiv_of_place (h : IsCompleteFan E ρ Φ) (hQ : IsCompleteFan E χ Θ) (href : ∀ c ∈ Θ, ∃ A ∈ Φ, coneOf χ c ⊆ coneOf ρ A) {a : κ → ι → ℝ} {r : κ → ℝ}
    (ha : ∀ c ∈ Θ, ∀ q ∈ c, a q ∈ Realization Φ ∧ 0 < r q ∧ fanPt ρ (a q) = r q • χ q) : IsSubdivision Θ a Φ := by
  have hface : ∀ c ∈ Θ, ∃ A ∈ Φ, ∀ q ∈ c, ∀ i ∉ A, a q i = 0 := fun c hc => by
    obtain ⟨A, hA, hcA⟩ := href c hc
    refine ⟨A, hA, fun q hq => ?_⟩
    obtain ⟨h1, h2, h3⟩ := ha c hc q hq
    obtain ⟨h0, s, hs, h4, -⟩ := h1
    exact coord_inter h hs hA h0 h4 (h3 ▸ smul_mem_cone (hcA (ray_mem_cone hq)) h2.le)
  have hcomb : ∀ c ∈ Θ, ∀ l : κ → ℝ, (∀ q ∈ c, 0 ≤ l q) → Adm Φ (∑ q ∈ c, l q • a q) ∧ fanPt ρ (∑ q ∈ c, l q • a q) = ∑ q ∈ c, (l q * r q) • χ q := fun c hc l hl => by
    obtain ⟨A, hA, hz⟩ := hface c hc
    have h1 : ∀ i ∉ A, (∑ q ∈ c, l q • a q) i = 0 := fun i hi => by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_eq_zero fun q hq => by rw [hz q hq i hi, mul_zero]
    refine ⟨⟨fun i => ?_, A, hA, h1⟩, ?_⟩
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg fun q hq => mul_nonneg (hl q hq) ((ha c hc q hq).1.1 i)
    · rw [← ev_eq ρ h1, map_sum]
      exact Finset.sum_congr rfl fun q hq => by rw [map_smul, ev_eq ρ (hz q hq), (ha c hc q hq).2.2, smul_smul]
  refine ⟨hQ.1, fun c hc => ?_, fun t ht => ?_⟩
  · obtain ⟨A, hA, hz⟩ := hface c hc
    refine ⟨LinearIndependent.affineIndependent ℝ ?_, fun _ => ⟨A, hA, fun q hq => ⟨(ha c hc q hq).1.1, hz q hq, real_sum (ha c hc q hq).1 (hz q hq)⟩⟩⟩
    refine LinearIndependent.of_comp (ev ρ A) ?_
    have h2 := (hQ.2.2.1 c hc).units_smul fun q : c => Units.mk0 (r q) (ha c hc q q.2).2.1.ne'
    have h3 : (ev ρ A ∘ fun q : c => a (q : κ)) = (fun q : c => Units.mk0 (r q) (ha c hc q q.2).2.1.ne') • fun q : c => χ (q : κ) := by
      funext q
      simp only [Function.comp_apply, Pi.smul_apply', Units.smul_mk0]
      rw [ev_eq ρ (hz q q.2), (ha c hc q q.2).2.2]
    rw [h3]; exact h2
  · obtain ⟨m, hm, hmz⟩ := exists_adm hQ (adm_mem h (real_adm ht))
    obtain ⟨c, hc, hpos, hz⟩ := adm_pos hQ.1 hm
    have hr : ∀ q ∈ c, 0 < r q := fun q hq => (ha c hc q hq).2.1
    have hl : ∀ q ∈ c, 0 < m q / r q := fun q hq => div_pos (hpos q hq) (hr q hq)
    obtain ⟨k1, k2⟩ := hcomb c hc (fun q => m q / r q) fun q hq => (hl q hq).le
    have ht1 : t = ∑ q ∈ c, (m q / r q) • a q := by
      refine adm_inj h (real_adm ht) k1 ?_
      rw [k2, ← hmz, fanPt_eq _ hz]
      exact Finset.sum_congr rfl fun q hq => by rw [div_mul_cancel₀ _ (hr q hq).ne']
    refine ⟨c, ⟨hc, fun q => m q / r q, hl, ?_, ht1⟩, ?_⟩
    · obtain ⟨A, hA, hzA⟩ := hface c hc
      have h1 : ∀ i ∉ A, t i = 0 := fun i hi => by
        rw [ht1]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_eq_zero fun q hq => by rw [hzA q hq i hi, mul_zero]
      have h2 := real_sum ht h1
      rw [ht1] at h2
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
      rw [Finset.sum_comm] at h2
      rw [← h2]
      exact Finset.sum_congr rfl fun q hq => by rw [← Finset.mul_sum, real_sum (ha c hc q hq).1 (hzA q hq), mul_one]
    · rintro c' ⟨hc', l, hl', -, ht'⟩
      have hr' : ∀ q ∈ c', 0 < r q := fun q hq => (ha c' hc' q hq).2.1
      have e : m = ez c' fun q => l q * r q := by
        refine adm_inj hQ hm ⟨ez_nonneg fun q hq => (mul_pos (hl' q hq) (hr' q hq)).le, c', hc', fun q hq => ez_out hq⟩ ?_
        rw [hmz, fanPt_ez, ← (hcomb c' hc' l fun q hq => (hl' q hq).le).2, ← ht']
      ext q
      constructor
      · intro hq
        by_contra hn
        have := hz q hn
        rw [e, ez_in hq] at this
        exact (mul_pos (hl' q hq) (hr' q hq)).ne' this
      · intro hq
        by_contra hn
        have := hpos q hq
        rw [e, ez_out hn] at this
        exact lt_irrefl _ this

/-- The places exist: each ray of `Θ` meets `|Φ|`. -/
theorem exists_place (h : IsCompleteFan E ρ Φ) (hQ : IsCompleteFan E χ Θ) :
    ∃ (a : κ → ι → ℝ) (r : κ → ℝ), ∀ c ∈ Θ, ∀ q ∈ c, a q ∈ Realization Φ ∧ 0 < r q ∧ fanPt ρ (a q) = r q • χ q := by
  have : ∀ q : κ, ∃ p : (ι → ℝ) × ℝ, ∀ c ∈ Θ, q ∈ c → p.1 ∈ Realization Φ ∧ 0 < p.2 ∧ fanPt ρ p.1 = p.2 • χ q := fun q => by
    by_cases hq : ∃ c ∈ Θ, q ∈ c
    · obtain ⟨c, hc, hqc⟩ := hq
      obtain ⟨y, ⟨hy0, s, hs, hy1⟩, hyz⟩ := exists_adm h (hQ.2.1 c hc q hqc)
      have hne : χ q ≠ 0 := (hQ.2.2.1 c hc).ne_zero (⟨q, hqc⟩ : c)
      have hS : 0 < ∑ i ∈ s, y i := by
        refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hy0 i) fun h0 => hne ?_
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hy0 i).1 h0.symm
        rw [← hyz, fanPt_eq ρ hy1]
        exact Finset.sum_eq_zero fun i hi => by rw [h1 i hi, zero_smul]
      refine ⟨(fun i => (∑ i ∈ s, y i)⁻¹ * y i, (∑ i ∈ s, y i)⁻¹), fun _ _ _ => ⟨⟨fun i => mul_nonneg (inv_pos.2 hS).le (hy0 i), s, hs, fun i hi => ?_, ?_⟩, inv_pos.2 hS, ?_⟩⟩
      · simp only [hy1 i hi, mul_zero]
      · rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hS.ne'
      · rw [fanPt_smul _ hy1, hyz]
    · exact ⟨0, fun c hc hqc => absurd ⟨c, hc, hqc⟩ hq⟩
  choose p hp using this
  exact ⟨fun q => (p q).1, fun q => (p q).2, fun c hc q hq => hp q c hc hq⟩

/-- a refinement gives a subdivision; the place of a vertex is the point of the realization on its ray. -/
theorem subdivision (h : IsCompleteFan E ρ Φ) (hQ : IsCompleteFan E χ Θ) (href : ∀ c ∈ Θ, ∃ A ∈ Φ, coneOf χ c ⊆ coneOf ρ A) :
    ∃ a : κ → ι → ℝ, (∀ c ∈ Θ, ∀ q ∈ c, a q ∈ Realization Φ ∧ ∃ r : ℝ, 0 < r ∧ fanPt ρ (a q) = r • χ q) ∧ IsSubdivision Θ a Φ := by
  obtain ⟨a, r, ha⟩ := exists_place h hQ
  exact ⟨a, fun c hc q hq => ⟨(ha c hc q hq).1, r q, (ha c hc q hq).2⟩, subdiv_of_place h hQ href ha⟩

end Subdiv

/-- Theorem 4.3 (a): the complexes of two complete simplicial fans in one space are PL homeomorphic. -/
theorem plHomeo_of_fans {U ι ι' : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder ι] [LinearOrder ι'] {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)}
    {σ : ι' → U} {Ψ : Finset (Finset ι')} (h : IsCompleteFan E ρ Φ) (h' : IsCompleteFan E σ Ψ) : PLHomeo Φ Ψ := by
  obtain ⟨κ, _, χ, Θ, hQ, href⟩ := refinement h h'
  obtain ⟨a, -, ha⟩ := subdivision h hQ fun c hc => (href c hc).1
  obtain ⟨b, -, hb⟩ := subdivision h' hQ fun c hc => (href c hc).2
  exact ⟨κ, _, Θ, a, b, ha, hb⟩

/-! ## The fan of the simplex -/
section Simplex

variable {U : Type} [AddCommGroup U] [Module ℝ U] {E : Submodule ℝ U} {d : ℕ}

theorem mem_bdry {c : Finset (Fin (d + 1))} : c ∈ bdry d ↔ c ≠ Finset.univ := by
  unfold bdry; rw [Finset.mem_ssubsets, Finset.ssubset_univ_iff]

theorem adm_bdry {x : Fin (d + 1) → ℝ} : Adm (bdry d) x ↔ (∀ i, 0 ≤ x i) ∧ ∃ i, x i = 0 := by
  constructor
  · rintro ⟨h0, c, hc, h1⟩
    obtain ⟨i, hi⟩ : ∃ i, i ∉ c := by
      by_contra hn; push Not at hn
      exact mem_bdry.1 hc (Finset.eq_univ_iff_forall.2 hn)
    exact ⟨h0, i, h1 i hi⟩
  · rintro ⟨h0, i, hi⟩
    refine ⟨h0, Finset.univ.erase i, mem_bdry.2 fun h => ?_, fun a ha => ?_⟩
    · have := h ▸ Finset.mem_univ i
      exact Finset.notMem_erase i _ this
    · have : a = i := by by_contra hn; exact ha (Finset.mem_erase.2 ⟨hn, Finset.mem_univ a⟩)
      rw [this]; exact hi

/-- The rays of the fan of the simplex: minus the sum of a basis, and the basis. -/
noncomputable def simplexRay (b : Module.Basis (Fin d) ℝ E) : Fin (d + 1) → U := Fin.cons (-∑ j, (b j : U)) fun j => (b j : U)

theorem simplex_pt (b : Module.Basis (Fin d) ℝ E) (x : Fin (d + 1) → ℝ) :
    fanPt (simplexRay b) x = ((∑ j, (x j.succ - x 0) • b j : E) : U) := by
  rw [fanPt_eq _ (s := Finset.univ) (fun a ha => absurd (Finset.mem_univ a) ha), Fin.sum_univ_succ]
  simp only [simplexRay, Fin.cons_zero, Fin.cons_succ, sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
  push_cast
  rw [smul_neg]; abel

theorem simplexFan (b : Module.Basis (Fin d) ℝ E) : IsCompleteFan E (simplexRay b) (bdry d) := by
  refine fan_of_unique ⟨mem_bdry.2 fun h => ?_, fun s hs t hts => mem_bdry.2 fun h => ?_⟩ (fun c _ i _ => ?_) (fun z hz => ?_) fun x y hx hy he => ?_
  · exact absurd (h ▸ Finset.mem_univ (0 : Fin (d + 1))) (Finset.notMem_empty _)
  · exact mem_bdry.1 hs (Finset.eq_univ_iff_forall.2 fun i => hts (h ▸ Finset.mem_univ i))
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp only [simplexRay, Fin.cons_zero]
      exact E.neg_mem (E.sum_mem fun j _ => (b j).2)
    · simp only [simplexRay, Fin.cons_succ]
      exact (b j).2
  · let v : Fin (d + 1) → ℝ := Fin.cons 0 (b.repr ⟨z, hz⟩)
    obtain ⟨i, hi⟩ := Finite.exists_min v
    refine ⟨fun k => v k - v i, adm_bdry.2 ⟨fun k => sub_nonneg.2 (hi k), i, sub_self _⟩, ?_⟩
    rw [simplex_pt]
    have : ∑ j, ((v j.succ - v i) - (v 0 - v i)) • b j = ∑ j, b.repr ⟨z, hz⟩ j • b j := Finset.sum_congr rfl fun j _ => by
      congr 1
      simp only [v, Fin.cons_succ, Fin.cons_zero]; ring
    rw [this, b.sum_repr]
  · rw [simplex_pt, simplex_pt] at he
    have h1 := congrArg b.repr (Subtype.ext he)
    have h2 : ∀ j : Fin d, x j.succ - x 0 = y j.succ - y 0 := fun j => by
      have e1 := b.repr_sum_self fun j => x j.succ - x 0
      have e2 := b.repr_sum_self fun j => y j.succ - y 0
      rw [h1] at e1
      exact (congrFun e1 j).symm.trans (congrFun e2 j)
    obtain ⟨hx0, i, hi⟩ := adm_bdry.1 hx
    obtain ⟨hy0, k, hk⟩ := adm_bdry.1 hy
    have h3 : ∀ j : Fin (d + 1), x j - y j = x 0 - y 0 := fun j => by
      refine Fin.cases rfl (fun j => ?_) j
      have := h2 j; linarith
    have h4 : x 0 - y 0 = 0 := by
      have a1 := h3 i; have a2 := h3 k; have a3 := hy0 i; have a4 := hx0 k
      rw [hi] at a1; rw [hk] at a2
      linarith
    funext j
    have := h3 j; linarith

end Simplex

theorem plHomeo_bdry {U ι : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder ι] {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)}
    (h : IsCompleteFan E ρ Φ) : PLHomeo Φ (bdry (Module.finrank ℝ E)) := by
  have := finite_of_fan h
  exact plHomeo_of_fans h (simplexFan (Module.finBasis ℝ E))

end PLSPH

namespace PLSPH

open F1 F74 FANSPHERE P5C511S

/-! ## Lemma 4.4: the link of a face is the complex of a complete simplicial fan in the quotient -/
section Link

variable {U ι : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder ι] {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)}

theorem ray_mem_span {A : Finset ι} {a : ι} (ha : a ∈ A) : ρ a ∈ Submodule.span ℝ (ρ '' (A : Set ι)) := Submodule.subset_span ⟨a, ha, rfl⟩

theorem mem_span_exists {A : Finset ι} {z : U} (hz : z ∈ Submodule.span ℝ (ρ '' (A : Set ι))) : ∃ m : ι → ℝ, z = ∑ a ∈ A, m a • ρ a := by
  have h : Submodule.span ℝ (ρ '' (A : Set ι)) ≤ LinearMap.range (ev ρ A) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    have ha' : a ∈ A := ha
    exact ⟨ez {a} fun _ => 1, by rw [ev_eq ρ (fun b hb => ez_out fun h => hb (Finset.mem_singleton.1 h ▸ ha')), fanPt_ez]; simp⟩
  obtain ⟨m, hm⟩ := h hz
  exact ⟨m, by rw [← hm, ev_apply]⟩

theorem span_le_of_face (h : IsCompleteFan E ρ Φ) {A : Finset ι} (hA : A ∈ Φ) : Submodule.span ℝ (ρ '' (A : Set ι)) ≤ E := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, ha, rfl⟩
  exact h.2.1 A hA a ha

/-- For each `u` in `E` there are a face `c` that contains `A` and coordinates over `c` of a point `n q + u`, where `q` is the sum of the vectors of `A`. -/
theorem exists_big_face (h : IsCompleteFan E ρ Φ) {A : Finset ι} (hA : A ∈ Φ) {u : U} (hu : u ∈ E) :
    ∃ (n : ℕ) (c : Finset ι) (y : ι → ℝ), c ∈ Φ ∧ A ⊆ c ∧ (∀ a, 0 ≤ y a) ∧ (∀ a ∉ c, y a = 0) ∧ fanPt ρ y = (n : ℝ) • (∑ a ∈ A, ρ a) + u := by
  let q : U := ∑ a ∈ A, ρ a
  have hq : q ∈ E := E.sum_mem fun a ha => h.2.1 A hA a ha
  have h1 : ∀ n : ℕ, ∃ p : (ι → ℝ) × ↥Φ, (∀ a, 0 ≤ p.1 a) ∧ (∀ a ∉ p.2.1, p.1 a = 0) ∧ fanPt ρ p.1 = (n : ℝ) • q + u := fun n => by
    obtain ⟨y, ⟨h0, c, hc, h1⟩, h2⟩ := exists_adm h (E.add_mem (E.smul_mem (n : ℝ) hq) hu)
    exact ⟨(y, ⟨c, hc⟩), h0, h1, h2⟩
  choose p hp0 hp1 hp2 using h1
  obtain ⟨⟨c, hc⟩, hinf⟩ := Finite.exists_infinite_fiber fun n => (p n).2
  have hS : ((fun n => (p n).2) ⁻¹' {(⟨c, hc⟩ : ↥Φ)}).Infinite := Set.infinite_coe_iff.1 hinf
  have hSc : ∀ n ∈ (fun n => (p n).2) ⁻¹' {(⟨c, hc⟩ : ↥Φ)}, ∀ a ∉ c, (p n).1 a = 0 := fun n hn a ha => by
    have e : (p n).2 = ⟨c, hc⟩ := hn
    exact hp1 n a (by rw [e]; exact ha)
  obtain ⟨n0, hn0⟩ := hS.nonempty
  obtain ⟨n1, hn1, h01⟩ := hS.exists_gt n0
  have hpos : (0 : ℝ) < (n1 : ℝ) - n0 := sub_pos.2 (Nat.cast_lt.2 h01)
  let P : ι → ℝ := ((n1 : ℝ) - n0)⁻¹ • ((p n1).1 - (p n0).1)
  have hPc : ∀ a ∉ c, P a = 0 := fun a ha => by simp [P, hSc n1 hn1 a ha, hSc n0 hn0 a ha]
  have hPq : ev ρ c P = q := by
    have : ev ρ c P = ((n1 : ℝ) - n0)⁻¹ • (ev ρ c (p n1).1 - ev ρ c (p n0).1) := by rw [← map_sub, ← map_smul]
    rw [this, ev_eq ρ (hSc n1 hn1), ev_eq ρ (hSc n0 hn0), hp2, hp2]
    have e : (n1 : ℝ) • q + u - ((n0 : ℝ) • q + u) = ((n1 : ℝ) - n0) • q := by rw [sub_smul]; abel
    rw [e, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  have hline : ∀ m ∈ (fun n => (p n).2) ⁻¹' {(⟨c, hc⟩ : ↥Φ)}, ∀ a, (p m).1 a = (p n0).1 a + ((m : ℝ) - n0) * P a := fun m hm a => by
    have hz : ∀ a ∉ c, ((p n0).1 + ((m : ℝ) - n0) • P) a = 0 := fun a ha => by simp [hSc n0 hn0 a ha, hPc a ha]
    have e : (p m).1 = (p n0).1 + ((m : ℝ) - n0) • P := by
      refine coord_unique h hc (hSc m hm) hz ?_
      rw [← ev_eq ρ hz, map_add, map_smul, hPq, ev_eq ρ (hSc n0 hn0), hp2, hp2, sub_smul]
      abel
    have := congrFun e a
    simpa using this
  have hP0 : ∀ a, 0 ≤ P a := fun a => by
    by_contra hn
    push Not at hn
    obtain ⟨k, hk⟩ := exists_nat_gt ((n0 : ℝ) + (p n0).1 a / (-P a))
    obtain ⟨m, hm, hkm⟩ := hS.exists_gt k
    have h2 : (n0 : ℝ) + (p n0).1 a / (-P a) < m := hk.trans (Nat.cast_lt.2 hkm)
    have h3 : (p n0).1 a / (-P a) < (m : ℝ) - n0 := by linarith
    rw [div_lt_iff₀ (neg_pos.2 hn)] at h3
    have h4 := hline m hm a
    have h5 := hp0 m a
    linarith
  have hP1 : P = ez A fun _ => 1 := by
    refine adm_inj h ⟨hP0, c, hc, hPc⟩ ⟨ez_nonneg fun _ _ => zero_le_one, A, hA, fun a ha => ez_out ha⟩ ?_
    rw [← ev_eq ρ hPc, hPq, fanPt_ez]
    simp [q]
  refine ⟨n0, c, (p n0).1, hc, fun a ha => ?_, hp0 n0, hSc n0 hn0, hp2 n0⟩
  by_contra hn
  have e1 := hPc a hn
  rw [hP1, ez_in ha] at e1
  exact one_ne_zero e1

/-- Lemma 4.4: the images of the vectors of the link of `A` in the quotient by the span of the vectors of `A` give a complete simplicial fan on the link of `A`. -/
theorem linkFan (h : IsCompleteFan E ρ Φ) {A : Finset ι} (hA : A ∈ Φ) :
    IsCompleteFan (E.map (Submodule.span ℝ (ρ '' (A : Set ι))).mkQ) (fun v => (Submodule.span ℝ (ρ '' (A : Set ι))).mkQ (ρ v)) (link Φ A) := by
  let N := Submodule.span ℝ (ρ '' (A : Set ι))
  have hmem : ∀ t, t ∈ link Φ A ↔ t ∈ Φ ∧ Disjoint t A ∧ t ∪ A ∈ Φ := fun t => by unfold link; rw [Finset.mem_filter]
  have hN0 : ∀ a ∈ A, N.mkQ (ρ a) = 0 := fun a ha => (Submodule.Quotient.mk_eq_zero N).2 (ray_mem_span ha)
  have hpt : ∀ (B : Finset ι) (x : ι → ℝ), (∀ a ∉ B, x a = 0) → fanPt (fun v => N.mkQ (ρ v)) x = N.mkQ (fanPt ρ x) := fun B x hx => by
    rw [fanPt_eq _ hx, fanPt_eq _ hx, map_sum]
    exact Finset.sum_congr rfl fun a _ => (map_smul _ _ _).symm
  refine fan_of_unique (F1.Sphere.isComplex_link Φ A h.1 hA) (fun c hc a ha => ?_) (fun z hz => ?_) fun x y hx hy he => ?_
  · exact Submodule.mem_map_of_mem (h.2.1 c ((hmem c).1 hc).1 a ha)
  · obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.1 hz
    obtain ⟨n, c, y, hc, hAc, hy0, hy1, hy2⟩ := exists_big_face h hA hu
    refine ⟨ez (c \ A) y, ⟨ez_nonneg fun a _ => hy0 a, c \ A, (hmem _).2 ⟨h.1.2 c hc _ Finset.sdiff_subset, Finset.sdiff_disjoint, ?_⟩, fun a ha => ez_out ha⟩, ?_⟩
    · rw [Finset.sdiff_union_of_subset hAc]; exact hc
    · have e1 : ∑ a ∈ c, y a • N.mkQ (ρ a) = ∑ a ∈ c \ A, y a • N.mkQ (ρ a) := by
        refine (Finset.sum_subset Finset.sdiff_subset fun a ha hn => ?_).symm
        have : a ∈ A := by by_contra h'; exact hn (Finset.mem_sdiff.2 ⟨ha, h'⟩)
        rw [hN0 a this, smul_zero]
      change fanPt (fun v => N.mkQ (ρ v)) _ = N.mkQ u
      rw [fanPt_ez, ← e1, ← fanPt_eq (fun v => N.mkQ (ρ v)) hy1, hpt c y hy1, hy2, map_add, map_smul, map_sum, Finset.sum_eq_zero hN0, smul_zero, zero_add]
  · obtain ⟨hx0, B, hB, hx1⟩ := hx
    obtain ⟨hy0, B', hB', hy1⟩ := hy
    have he' : N.mkQ (fanPt ρ x) = N.mkQ (fanPt ρ y) := by rw [← hpt B x hx1, ← hpt B' y hy1]; exact he
    obtain ⟨m, hm⟩ := mem_span_exists ((Submodule.Quotient.eq N).1 he')
    let r : ℝ := ∑ a ∈ A, |m a|
    have hr : ∀ a ∈ A, |m a| ≤ r := fun a ha => Finset.single_le_sum (f := fun a => |m a|) (fun b _ => abs_nonneg _) ha
    have hr0 : 0 ≤ r := Finset.sum_nonneg fun b _ => abs_nonneg _
    have key : ∀ (D : Finset ι) (w l : ι → ℝ), D ∈ link Φ A → (∀ a, 0 ≤ w a) → (∀ a ∉ D, w a = 0) → (∀ a ∈ A, 0 ≤ l a) →
        Adm Φ (w + ez A l) ∧ fanPt ρ (w + ez A l) = fanPt ρ w + ∑ a ∈ A, l a • ρ a := fun D w l hD hw0 hw1 hl => by
      have z1 : ∀ a ∉ D ∪ A, w a = 0 := fun a ha => hw1 a fun h' => ha (Finset.mem_union_left _ h')
      have z2 : ∀ a ∉ D ∪ A, ez A l a = 0 := fun a ha => ez_out fun h' => ha (Finset.mem_union_right _ h')
      have z3 : ∀ a ∉ D ∪ A, (w + ez A l) a = 0 := fun a ha => by rw [Pi.add_apply, z1 a ha, z2 a ha, add_zero]
      refine ⟨⟨fun a => add_nonneg (hw0 a) (ez_nonneg hl a), D ∪ A, ((hmem D).1 hD).2.2, z3⟩, ?_⟩
      rw [← ev_eq ρ z3, map_add, ev_eq ρ z1, ev_eq ρ z2, fanPt_ez]
    obtain ⟨a1, a2⟩ := key B x (fun _ => r) hB hx0 hx1 fun _ _ => hr0
    obtain ⟨b1, b2⟩ := key B' y (fun a => m a + r) hB' hy0 hy1 fun a ha => by have := hr a ha; have := neg_abs_le (m a); linarith
    have e : x + ez A (fun _ => r) = y + ez A fun a => m a + r := by
      refine adm_inj h a1 b1 ?_
      rw [a2, b2]
      simp only [add_smul, Finset.sum_add_distrib]
      rw [← hm]; abel
    funext a
    by_cases ha : a ∈ A
    · rw [hx1 a fun h' => Finset.disjoint_left.1 ((hmem B).1 hB).2.1 h' ha, hy1 a fun h' => Finset.disjoint_left.1 ((hmem B').1 hB').2.1 h' ha]
    · have := congrFun e a
      rw [Pi.add_apply, Pi.add_apply, ez_out ha, ez_out ha, add_zero, add_zero] at this
      exact this

/-- The dimension of the space of the link fan. -/
theorem finrank_link (h : IsCompleteFan E ρ Φ) {A : Finset ι} (hA : A ∈ Φ) :
    Module.finrank ℝ (E.map (Submodule.span ℝ (ρ '' (A : Set ι))).mkQ) + A.card = Module.finrank ℝ E := by
  have := finite_of_fan h
  let N := Submodule.span ℝ (ρ '' (A : Set ι))
  have h1 := LinearMap.finrank_range_add_finrank_ker (N.mkQ ∘ₗ E.subtype)
  have h2 : LinearMap.range (N.mkQ ∘ₗ E.subtype) = E.map N.mkQ := by rw [LinearMap.range_comp, Submodule.range_subtype]
  have h3 : LinearMap.ker (N.mkQ ∘ₗ E.subtype) = Submodule.comap E.subtype N := by rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have h4 : Module.finrank ℝ (Submodule.comap E.subtype N) = A.card := by
    rw [(Submodule.comapSubtypeEquivOfLe (span_le_of_face h hA)).finrank_eq]
    have e : ρ '' (A : Set ι) = Set.range fun a : A => ρ (a : ι) := by ext z; simp
    change Module.finrank ℝ (Submodule.span ℝ (ρ '' (A : Set ι))) = _
    rw [e, finrank_span_eq_card (h.2.2.1 A hA), Fintype.card_coe]
  rw [h2, h3, h4] at h1
  exact h1

/-- Theorem 4.3 (b): the complex of a complete simplicial fan is a combinatorial sphere. -/
theorem isCombSphere_of_fan (h : IsCompleteFan E ρ Φ) : IsCombSphere Φ (Module.finrank ℝ E) :=
  ⟨h.1, plHomeo_bdry h, fun _ hs => ⟨_, finrank_link h hs, plHomeo_bdry (linkFan h hs)⟩⟩

end Link

end PLSPH

namespace PLSPH

open F1 F74 FANSPHERE P5C511S

/-! ## The equivariant form of Theorem 4.3 (a) -/

section CellAct

variable {J G : Type} [Group G] [MulAction G J]

/-- The action on cells: the image of the set of coordinates. -/
instance cellAct : MulAction G (Cell J) where
  smul g K := ⟨{j | g⁻¹ • j ∈ K.s}⟩
  one_smul K := Cell.ext (by ext j; change (1 : G)⁻¹ • j ∈ K.s ↔ j ∈ K.s; rw [inv_one, one_smul])
  mul_smul g h K := Cell.ext (by ext j; change (g * h)⁻¹ • j ∈ K.s ↔ h⁻¹ • g⁻¹ • j ∈ K.s; rw [mul_inv_rev, mul_smul])

theorem mem_act {g : G} {K : Cell J} {j : J} : j ∈ (g • K).s ↔ g⁻¹ • j ∈ K.s := Iff.rfl

theorem smul_mem_act {g : G} {K : Cell J} {j : J} : g • j ∈ (g • K).s ↔ j ∈ K.s := by rw [mem_act, inv_smul_smul]

variable {W : Set (J → ℝ)}

theorem good_act (hWG : ∀ w ∈ W, ∀ g : G, (fun j => w (g • j)) ∈ W) {K : Cell J} (hK : Good W K) (g : G) : Good W (g • K) := by
  obtain ⟨⟨j, hj⟩, w, hw, hs⟩ := hK
  refine ⟨⟨g • j, smul_mem_act.2 hj⟩, fun j => w (g⁻¹ • j), hWG w hw g⁻¹, ?_⟩
  ext i
  rw [mem_act, ← hs]
  exact Iff.rfl

theorem isCh_act (hWG : ∀ w ∈ W, ∀ g : G, (fun j => w (g • j)) ∈ W) {c : Finset (Cell J)} (hc : IsCh W c) (g : G) : IsCh W (c.image fun K => g • K) := by
  constructor
  · intro L hL
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.1 hL
    exact good_act hWG (hc.1 K hK) g
  · intro L hL L' hL'
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.1 hL
    obtain ⟨K', hK', rfl⟩ := Finset.mem_image.1 hL'
    rcases hc.2 K hK K' hK' with h | h
    · exact Or.inl fun j hj => h hj
    · exact Or.inr fun j hj => h hj

/-- Points in the cells that the group permutes: the sum over the group. -/
theorem exists_points_act [Finite G] (hW0 : ∀ w ∈ W, ∀ j, 0 ≤ w j)
    (hdiff : ∀ w ∈ W, ∀ y ∈ W, Function.support y ⊆ Function.support w → ∀ μ : ℝ, (∀ j, 0 ≤ w j - μ * y j) → (w - μ • y) ∈ W)
    (hWG : ∀ w ∈ W, ∀ g : G, (fun j => w (g • j)) ∈ W) {x₀ : Cell J → J → ℝ} (hx₀ : ∀ K, Good W K → x₀ K ∈ W ∧ Function.support (x₀ K) = K.s) :
    ∃ x : Cell J → J → ℝ, (∀ K, Good W K → x K ∈ W ∧ Function.support (x K) = K.s) ∧ ∀ (g : G) (K : Cell J) (j : J), x (g • K) (g • j) = x K j := by
  have := Fintype.ofFinite G
  refine ⟨fun K => ∑ g : G, fun j => x₀ (g • K) (g • j), fun K hK => ?_, fun h K j => ?_⟩
  · refine Finset.sum_induction_nonempty (fun (g : G) j => x₀ (g • K) (g • j)) (fun w => w ∈ W ∧ Function.support w = K.s) ?_ ⟨1, Finset.mem_univ _⟩ ?_
    · rintro w y ⟨hw, hws⟩ ⟨hy, hys⟩
      have e : w + y = w - (-1 : ℝ) • y := by rw [neg_one_smul, sub_neg_eq_add]
      have hnn : ∀ j, 0 ≤ w j - (-1) * y j := fun j => by have := hW0 w hw j; have := hW0 y hy j; linarith
      refine ⟨by rw [e]; exact hdiff w hw y hy (by rw [hws, hys]) (-1) hnn, ?_⟩
      ext j
      rw [Function.mem_support, Pi.add_apply]
      constructor
      · intro hj
        by_contra hn
        have h1 : w j = 0 := by by_contra h'; exact hn (hws ▸ (Function.mem_support.2 h'))
        have h2 : y j = 0 := by by_contra h'; exact hn (hys ▸ (Function.mem_support.2 h'))
        exact hj (by rw [h1, h2, add_zero])
      · intro hj
        have h1 : w j ≠ 0 := by rw [← hws] at hj; exact hj
        have h2 : 0 < w j := lt_of_le_of_ne (hW0 w hw j) h1.symm
        have h3 := hW0 y hy j
        exact (by linarith : 0 < w j + y j).ne'
    · intro g _
      obtain ⟨h1, h2⟩ := hx₀ (g • K) (good_act hWG hK g)
      refine ⟨hWG _ h1 g, ?_⟩
      ext j
      have h3 : g • j ∈ Function.support (x₀ (g • K)) ↔ j ∈ K.s := by rw [h2]; exact smul_mem_act
      exact h3
  · simp only [Finset.sum_apply]
    have e := Equiv.sum_comp (Equiv.mulRight h) fun g : G => x₀ (g • K) (g • j)
    rw [← e]
    exact Finset.sum_congr rfl fun g _ => by rw [Equiv.coe_mulRight, mul_smul, mul_smul]

end CellAct

section FanAct

variable {U ι G : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder ι] {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)} [Group G] [MulAction G ι]
  {τ : G →* Module.End ℝ U}

theorem act_adm (hΦ : ∀ g : G, ∀ c ∈ Φ, c.image (fun a => g • a) ∈ Φ) (hρ : ∀ g : G, ∀ c ∈ Φ, ∀ a ∈ c, ρ (g • a) = τ g (ρ a)) {x : ι → ℝ} (hx : Adm Φ x) (g : G) :
    Adm Φ (fun a => x (g • a)) ∧ fanPt ρ (fun a => x (g • a)) = τ g⁻¹ (fanPt ρ x) := by
  obtain ⟨h0, c, hc, h1⟩ := hx
  have h2 : ∀ a ∉ c.image (fun a => g⁻¹ • a), x (g • a) = 0 := fun a ha => h1 _ fun h => ha (Finset.mem_image.2 ⟨g • a, h, inv_smul_smul g a⟩)
  refine ⟨⟨fun a => h0 _, _, hΦ g⁻¹ c hc, h2⟩, ?_⟩
  rw [fanPt_eq ρ h2, fanPt_eq ρ h1, Finset.sum_image fun a _ b _ hab => (MulAction.injective g⁻¹) hab, map_sum]
  exact Finset.sum_congr rfl fun a ha => by rw [smul_inv_smul, map_smul, hρ g⁻¹ c hc a ha]

theorem act_real (hΦ : ∀ g : G, ∀ c ∈ Φ, c.image (fun a => g • a) ∈ Φ) {t : ι → ℝ} (ht : t ∈ Realization Φ) (g : G) : (fun a => t (g • a)) ∈ Realization Φ := by
  obtain ⟨h0, c, hc, h1, h3⟩ := ht
  refine ⟨fun a => h0 _, c.image (fun a => g⁻¹ • a), hΦ g⁻¹ c hc, fun a ha => h1 _ fun h => ha (Finset.mem_image.2 ⟨g • a, h, inv_smul_smul g a⟩), ?_⟩
  rw [Finset.sum_image fun a _ b _ hab => (MulAction.injective g⁻¹) hab, ← h3]
  exact Finset.sum_congr rfl fun a _ => by rw [smul_inv_smul]

/-- Two points of the realization on one ray are equal. -/
theorem real_ray (h : IsCompleteFan E ρ Φ) {s t : ι → ℝ} (hs : s ∈ Realization Φ) (ht : t ∈ Realization Φ) {z : U} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (e1 : fanPt ρ s = r • z) (e2 : fanPt ρ t = r' • z) : s = t := by
  obtain ⟨hs0, c, hc, hs1, hs2⟩ := hs
  obtain ⟨ht0, d, hd, ht1, ht2⟩ := ht
  have z1 : ∀ a ∉ c, r' * s a = 0 := fun a ha => by rw [hs1 a ha, mul_zero]
  have z2 : ∀ a ∉ d, r * t a = 0 := fun a ha => by rw [ht1 a ha, mul_zero]
  have e : (fun a => r' * s a) = fun a => r * t a :=
    adm_inj h ⟨fun a => mul_nonneg hr'.le (hs0 a), c, hc, z1⟩ ⟨fun a => mul_nonneg hr.le (ht0 a), d, hd, z2⟩
      (by rw [fanPt_smul _ hs1, fanPt_smul _ ht1, e1, e2, smul_smul, smul_smul, mul_comm])
  have hsum : r' = r := by
    have h1 := sum_zero_off (s := c) (t := d) (x := fun a => r' * s a) z1 fun a ha => (congrFun e a).trans (z2 a ha)
    have h2 : ∑ a ∈ d, r' * s a = ∑ a ∈ d, r * t a := Finset.sum_congr rfl fun a _ => congrFun e a
    rw [h2, ← Finset.mul_sum, ← Finset.mul_sum, hs2, ht2, mul_one, mul_one] at h1
    exact h1
  funext a
  have := congrFun e a
  simp only [hsum] at this
  exact mul_left_cancel₀ hr.ne' this

/-- The places of a subdivision are equivariant when the vectors are. -/
theorem place_act {κ : Type} [LinearOrder κ] [MulAction G κ] {χ : κ → U} {Θ : Finset (Finset κ)} (h : IsCompleteFan E ρ Φ)
    (hΦ : ∀ g : G, ∀ c ∈ Φ, c.image (fun a => g • a) ∈ Φ) (hρ : ∀ g : G, ∀ c ∈ Φ, ∀ a ∈ c, ρ (g • a) = τ g (ρ a))
    (hΘ : ∀ g : G, ∀ c ∈ Θ, c.image (fun a => g • a) ∈ Θ) (hχ : ∀ g : G, ∀ c ∈ Θ, ∀ q ∈ c, χ q = τ g⁻¹ (χ (g • q))) {a : κ → ι → ℝ}
    (ha : ∀ c ∈ Θ, ∀ q ∈ c, a q ∈ Realization Φ ∧ ∃ r : ℝ, 0 < r ∧ fanPt ρ (a q) = r • χ q) (g : G) :
    ∀ c ∈ Θ, ∀ q ∈ c, ∀ i, a (g • q) (g • i) = a q i := by
  intro c hc q hq i
  obtain ⟨h1, r, hr, h2⟩ := ha c hc q hq
  obtain ⟨k1, r', hr', k2⟩ := ha _ (hΘ g c hc) (g • q) (Finset.mem_image_of_mem _ hq)
  have k3 := (act_adm hΦ hρ (real_adm k1) g).2
  rw [k2, map_smul, ← hχ g c hc q hq] at k3
  exact congrFun (real_ray h (act_real hΦ k1 g) h1 hr' hr k3 h2) i

end FanAct

section Equivariant

variable {U ι ι' G : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder ι] [LinearOrder ι'] {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)} {σ : ι' → U}
  {Ψ : Finset (Finset ι')} [Group G] [MulAction G ι] [MulAction G ι'] {τ : G →* Module.End ℝ U}

theorem WW_act (hΦ : ∀ g : G, ∀ c ∈ Φ, c.image (fun a => g • a) ∈ Φ) (hρ : ∀ g : G, ∀ c ∈ Φ, ∀ a ∈ c, ρ (g • a) = τ g (ρ a))
    (hΨ : ∀ g : G, ∀ c ∈ Ψ, c.image (fun a => g • a) ∈ Ψ) (hσ : ∀ g : G, ∀ c ∈ Ψ, ∀ a ∈ c, σ (g • a) = τ g (σ a)) :
    ∀ w ∈ WW ρ Φ σ Ψ, ∀ g : G, (fun j => w (g • j)) ∈ WW ρ Φ σ Ψ := by
  rintro w ⟨h1, h2, h3⟩ g
  obtain ⟨a1, a2⟩ := act_adm hΦ hρ h1 g
  obtain ⟨b1, b2⟩ := act_adm hΨ hσ h2 g
  exact ⟨a1, b1, by rw [h3] at a2; exact a2.trans b2.symm⟩

/-- Theorem 4.3 (a) with a finite group: if the group acts by linear maps on the space and permutes the vectors and the cones of both fans, then the two complexes have
a common subdivision on which the group acts, and both placements are equivariant. -/
theorem plHomeoG_of_fans [Finite G] (h : IsCompleteFan E ρ Φ) (h' : IsCompleteFan E σ Ψ)
    (hΦ : ∀ g : G, ∀ c ∈ Φ, c.image (fun a => g • a) ∈ Φ) (hρ : ∀ g : G, ∀ c ∈ Φ, ∀ a ∈ c, ρ (g • a) = τ g (ρ a))
    (hΨ : ∀ g : G, ∀ c ∈ Ψ, c.image (fun a => g • a) ∈ Ψ) (hσ : ∀ g : G, ∀ c ∈ Ψ, ∀ a ∈ c, σ (g • a) = τ g (σ a)) : PLHomeoG G Φ Ψ := by
  have hWG := WW_act hΦ hρ hΨ hσ
  obtain ⟨x₀, hx₀⟩ := exists_points (WW ρ Φ σ Ψ)
  obtain ⟨x, hx, hxG⟩ := exists_points_act WW_nonneg WW_diff hWG hx₀
  obtain ⟨Θ, hΘ⟩ := exists_chainSet ρ Φ σ Ψ
  obtain ⟨hQ, href⟩ := refine_core hx h h' hΘ
  obtain ⟨a, ha, ha'⟩ := subdivision h hQ fun c hc => (href c hc).1
  obtain ⟨b, hb, hb'⟩ := subdivision h' hQ fun c hc => (href c hc).2
  have hΘG : ∀ g : G, ∀ c ∈ Θ, c.image (fun q => g • q) ∈ Θ := fun g c hc => (hΘ _).2 (isCh_act hWG ((hΘ c).1 hc) g)
  have hχ : ∀ g : G, ∀ c ∈ Θ, ∀ q ∈ c, fanPt ρ (x q ∘ Sum.inl) = τ g⁻¹ (fanPt ρ (x (g • q) ∘ Sum.inl)) := fun g c hc q hq => by
    have k := hx (g • q) (good_act hWG (((hΘ c).1 hc).1 q hq) g)
    rw [← (act_adm hΦ hρ k.1.1 g).2]
    congr 1
    funext i
    exact (hxG g q (Sum.inl i)).symm
  exact ⟨_, inferInstance, inferInstance, Θ, a, b, ha', hb', hΘG,
    fun g c hc q hq => ⟨place_act h hΦ hρ hΘG hχ ha g c hc q hq, place_act h' hΨ hσ hΘG hχ hb g c hc q hq⟩⟩

end Equivariant

end PLSPH

namespace PLSPH

open F1 F74 FANSPHERE P5C511S

theorem unitProof_PLSPH : UNIT_PLSPH := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro U ι ι' _ _ _ _ E ρ Φ σ Ψ h h'
    exact refinement h h'
  · intro U ι κ _ _ _ _ E ρ Φ χ Θ h h' href
    exact subdivision h h' href
  · intro U ι ι' _ _ _ _ E ρ Φ σ Ψ h h'
    exact plHomeo_of_fans h h'
  · intro U ι ι' G _ _ _ _ _ _ _ _ τ E ρ Φ σ Ψ h h' h1 h2 h3 h4
    exact plHomeoG_of_fans h h' h1 h2 h3 h4
  · intro U ι _ _ _ E ρ Φ h A hA
    exact ⟨linkFan h hA, finrank_link h hA⟩
  · intro U ι _ _ _ E ρ Φ h
    exact ⟨finite_of_fan h, isCombSphere_of_fan h⟩

end PLSPH
