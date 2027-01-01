/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.G2
public import Mathlib
public import Library.Steps.F2a
public import Library.Steps.F2bc
public import Library.Steps.G4
public import Library.Steps.G5
public import Library.Steps.E1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace C1

open F26

/-- a set `N` of positive roots is co-closed in planes: -/
def IsCoClosed {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W)
    (N : Set (B →₀ ℝ)) : Prop :=
  N ⊆ positiveRoots cs ∧
    ∀ (Ψ : Set (B →₀ ℝ)) (γ : B →₀ ℝ), G1.IsPlane (cs := cs) Ψ → γ ∈ N → G1.IsNonBasic cs Ψ γ →
      ∃ β, G1.IsBasic cs Ψ β ∧ β ∈ N

/-- Auxiliary statement. -/
def ON {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (N : Set (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  ⋃ γ ∈ N, G2.Wall χ e γ

/-- let `N` be co-closed in planes.  Every connected component of `V ∖ O(N)` is open and convex.
Topology and convexity are taken in `B → ℝ` (product topology, the Euclidean topology of `V`): for every `x ∉ O(N)` the
connected component of the coordinate vector of `x` in the image of `V ∖ O(N)` is open and convex. -/
def UNIT_C1 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (N : Set (B →₀ ℝ)), IsCoClosed cs N →
    ∀ x : B →₀ ℝ, x ∉ ON χ e N →
      IsOpen (connectedComponentIn ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (ON χ e N)ᶜ) (x : B → ℝ)) ∧
      Convex ℝ (connectedComponentIn ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (ON χ e N)ᶜ) (x : B → ℝ))

end C1

namespace C1S

open F26

/-- `Σ_γ^S` (paper proof of Theorem 8.1, first paragraph): the `x` with `(γ, x) = 0` and `(β₁, x) ≤ 0` for every plane
`Ψ ⊆ Φ_S` in which `γ` is non-basic, `β₁` its first basic root. -/
def WallS {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) (γ : B →₀ ℝ) : Set (B →₀ ℝ) :=
  {x | E1.formP M γ x = 0 ∧ ∀ Ψ : Set (B →₀ ℝ), G1.IsPlane (cs := cs) Ψ → Ψ ⊆ G3.PhiS χ e S →
        G1.IsNonBasic cs Ψ γ → ∀ β₁ : B →₀ ℝ, G2.IsFirst χ e Ψ β₁ → E1.formP M β₁ x ≤ 0}

/-- `O_S = ⋃_{γ ∈ N ∩ Φ_S} Σ_γ^S` (paper proof of Theorem 8.1, first paragraph). -/
def OS {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (N : Set (B →₀ ℝ)) (S : Finset (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  ⋃ γ ∈ N ∩ G3.PhiS χ e S, WallS χ e S γ

end C1S

namespace C1k

open F26

/-- Theorem 8.1, proof, first paragraph: the sets `Σ_γ^S` are cones and do not change if a vector orthogonal to `Φ_S`
is added; so `O_S` is stable under positive factors and under adding such vectors, and if `N ∩ Φ_S ≠ ∅` it contains every
vector orthogonal to `Φ_S`. -/
def UNIT_C1k : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (N : Set (B →₀ ℝ)) (S : Finset (B →₀ ℝ)),
      (∀ x ∈ C1S.OS χ e N S, ∀ t : ℝ, 0 < t → t • x ∈ C1S.OS χ e N S) ∧
      (∀ x ∈ C1S.OS χ e N S, ∀ u : B →₀ ℝ, (∀ δ ∈ G3.PhiS χ e S, E1.formP M δ u = 0) →
        x + u ∈ C1S.OS χ e N S) ∧
      ((N ∩ G3.PhiS χ e S).Nonempty → ∀ u : B →₀ ℝ, (∀ δ ∈ G3.PhiS χ e S, E1.formP M δ u = 0) →
        u ∈ C1S.OS χ e N S)

end C1k

namespace HXC1kAux

theorem fadd {B : Type} [Fintype B] {M : CoxeterMatrix B} (β x u : B →₀ ℝ) :
    E1.formP M β (x + u) = E1.formP M β x + E1.formP M β u := by
  rw [HXE1Aux.expandR β (x + u), HXE1Aux.expandR β x, HXE1Aux.expandR β u, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Finsupp.coe_add, Pi.add_apply]
  ring

theorem fsmul {B : Type} [Fintype B] {M : CoxeterMatrix B} (β x : B →₀ ℝ) (t : ℝ) :
    E1.formP M β (t • x) = t * E1.formP M β x := by
  rw [HXE1Aux.expandR β (t • x), HXE1Aux.expandR β x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

end HXC1kAux

theorem C1k.unitProof_C1k : C1k.UNIT_C1k := by
  intro B W _ M _ _ cs χ e N S
  refine ⟨?_, ?_, ?_⟩
  · intro x hx t ht
    simp only [C1S.OS, Set.mem_iUnion, exists_prop] at hx ⊢
    obtain ⟨γ, hγ, h1, h2⟩ := hx
    refine ⟨γ, hγ, ?_, fun Ψ hP hS hNB β₁ hF => ?_⟩
    · rw [HXC1kAux.fsmul, h1, mul_zero]
    · rw [HXC1kAux.fsmul]
      exact mul_nonpos_of_nonneg_of_nonpos ht.le (h2 Ψ hP hS hNB β₁ hF)
  · intro x hx u hu
    simp only [C1S.OS, Set.mem_iUnion, exists_prop] at hx ⊢
    obtain ⟨γ, hγ, h1, h2⟩ := hx
    refine ⟨γ, hγ, ?_, fun Ψ hP hS hNB β₁ hF => ?_⟩
    · rw [HXC1kAux.fadd, h1, hu γ hγ.2, add_zero]
    · rw [HXC1kAux.fadd, hu β₁ (hS hF.1.1), add_zero]
      exact h2 Ψ hP hS hNB β₁ hF
  · rintro ⟨γ, hγ⟩ u hu
    simp only [C1S.OS, Set.mem_iUnion, exists_prop]
    refine ⟨γ, hγ, hu γ hγ.2, fun Ψ hP hS hNB β₁ hF => ?_⟩
    rw [hu β₁ (hS hF.1.1)]

namespace C1o

open F26

/-- if `N` is a set of positive roots, every connected component
of `V ∖ O(N)` (coordinate vectors in `B → ℝ`) is open. -/
def UNIT_C1o : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (N : Set (B →₀ ℝ)), N ⊆ positiveRoots cs →
    ∀ x : B →₀ ℝ,
      IsOpen (connectedComponentIn ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ) (x : B → ℝ))

end C1o

namespace HXC1oAux

open F26

theorem cont_formP {B : Type} [Fintype B] {M : CoxeterMatrix B} (β : B →₀ ℝ) :
    Continuous (fun f : B → ℝ => E1.formP M β (Finsupp.equivFunOnFinite.symm f)) := by
  have h : (fun f : B → ℝ => E1.formP M β (Finsupp.equivFunOnFinite.symm f)) =
      fun f => ∑ l, f l * E1.formP M β (F16.simpleRoot l) := by
    funext f
    rw [HXE1Aux.expandR]
    rfl
  rw [h]
  fun_prop

theorem wall_closed {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (γ : B →₀ ℝ) :
    IsClosed ((Finsupp.equivFunOnFinite.symm : (B → ℝ) → (B →₀ ℝ)) ⁻¹' G2.Wall χ e γ) := by
  have h : (Finsupp.equivFunOnFinite.symm : (B → ℝ) → (B →₀ ℝ)) ⁻¹' G2.Wall χ e γ =
      {f | E1.formP M γ (Finsupp.equivFunOnFinite.symm f) = 0} ∩
        ⋂ Ψ : Set (B →₀ ℝ), ⋂ β₁ : B →₀ ℝ,
          {f | (G1.IsPlane (cs := cs) Ψ ∧ G1.IsNonBasic cs Ψ γ ∧ G2.IsFirst χ e Ψ β₁) →
            E1.formP M β₁ (Finsupp.equivFunOnFinite.symm f) ≤ 0} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq, G2.Wall]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun Ψ β₁ ⟨hP, hN, hF⟩ => h2 Ψ hP hN β₁ hF⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun Ψ hP hN β₁ hF => h2 Ψ β₁ ⟨hP, hN, hF⟩⟩
  rw [h]
  refine (isClosed_eq (cont_formP γ) continuous_const).inter (isClosed_iInter fun Ψ => isClosed_iInter fun β₁ => ?_)
  by_cases hp : G1.IsPlane (cs := cs) Ψ ∧ G1.IsNonBasic cs Ψ γ ∧ G2.IsFirst χ e Ψ β₁
  · simp only [hp, and_self, true_implies]
    exact isClosed_le (cont_formP β₁) continuous_const
  · simp only [hp, false_implies, Set.ofPred_true]
    exact isClosed_univ

end HXC1oAux

theorem C1o.unitProof_C1o : C1o.UNIT_C1o := by
  intro B W _ M _ _ cs χ e N hN x
  have hfin : N.Finite := by
    refine (HXG5Aux.roots_fin cs).subset ?_
    intro β hβ
    have h2 : β ∈ F16.positiveRoots cs := hN hβ
    exact (show β ∈ F16.roots cs ∧ _ from h2).1
  have himg : (fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ =
      ((Finsupp.equivFunOnFinite.symm : (B → ℝ) → (B →₀ ℝ)) ⁻¹' C1.ON χ e N)ᶜ := by
    ext f
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
    · intro hf
      exact ⟨Finsupp.equivFunOnFinite.symm f, hf, by simp⟩
  have hcl : IsClosed ((Finsupp.equivFunOnFinite.symm : (B → ℝ) → (B →₀ ℝ)) ⁻¹' C1.ON χ e N) := by
    unfold C1.ON
    rw [Set.preimage_iUnion₂]
    exact hfin.isClosed_biUnion fun γ _ => HXC1oAux.wall_closed χ e γ
  rw [himg]
  exact hcl.isOpen_compl.connectedComponentIn

namespace C1z

open F26

/-- Theorem 8.1, proof, first paragraph: "For `S = ∅` this is `O(N)`": if `N` is a set of positive roots, `O_∅ = O(N)`. -/
def UNIT_C1z : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (N : Set (B →₀ ℝ)), N ⊆ positiveRoots cs →
      C1S.OS χ e N ∅ = C1.ON χ e N

end C1z

theorem C1z.unitProof_C1z : C1z.UNIT_C1z := by
  intro B W _ M _ _ cs χ e N hN
  have hroot : ∀ β ∈ N, β ∈ F16.roots cs := fun β hβ => by
    have h2 : β ∈ F16.positiveRoots cs := hN hβ
    exact (show β ∈ F16.roots cs ∧ _ from h2).1
  have hphi : ∀ β, β ∈ F16.roots cs → β ∈ G3.PhiS χ e ∅ := fun β hβ =>
    ⟨hβ, fun b hb => absurd hb (Finset.notMem_empty b)⟩
  ext x
  simp only [C1S.OS, C1.ON, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
  constructor
  · rintro ⟨γ, ⟨hγN, _⟩, h1, h2⟩
    refine ⟨γ, hγN, h1, fun Ψ hP hNB β₁ hF => h2 Ψ hP ?_ hNB β₁ hF⟩
    obtain ⟨U, _, _, rfl⟩ := hP
    exact fun δ hδ => hphi δ hδ.1
  · rintro ⟨γ, hγN, h1, h2⟩
    refine ⟨γ, ⟨hγN, hphi γ (hroot γ hγN)⟩, h1, fun Ψ hP _ hNB β₁ hF => h2 Ψ hP hNB β₁ hF⟩

namespace C1l

open F26

/-- Theorem 8.1, proof step 2 ("near a point"): let `N` be a set of positive roots, `S` a cluster face and `x₀` a vector
not orthogonal to `Φ_S`.  There is a cluster face `S₁` with `Φ_{S₁} ⊊ Φ_S` such that, near `x₀`, `O_S` agrees with
`x₀ + O_{S₁}`: every `x` with `|x_i - x₀_i| < ε` for all `i` has `x ∈ O_S ↔ x - x₀ ∈ O_{S₁}`. -/
def UNIT_C1l : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (N : Set (B →₀ ℝ)), N ⊆ positiveRoots cs →
    ∀ S ∈ F16.gammaC (Glue.toF16 χ), ∀ x₀ : B →₀ ℝ, (∃ δ ∈ G3.PhiS χ e S, E1.formP M δ x₀ ≠ 0) →
      ∃ S₁ ∈ F16.gammaC (Glue.toF16 χ), G3.PhiS χ e S₁ ⊆ G3.PhiS χ e S ∧
        (∃ δ ∈ G3.PhiS χ e S, δ ∉ G3.PhiS χ e S₁) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ x : B →₀ ℝ, (∀ i : B, |x i - x₀ i| < ε) →
          (x ∈ C1S.OS χ e N S ↔ x - x₀ ∈ C1S.OS χ e N S₁)

end C1l

namespace HXC1lAux

open F26

theorem fin_eps {B α : Type} [Fintype B] (s : Set α) (hs : s.Finite) (y : B →₀ ℝ) (Q : α → (B →₀ ℝ) → Prop)
    (h : ∀ a ∈ s, ∃ ε : ℝ, 0 < ε ∧ ∀ x : B →₀ ℝ, (∀ i, |x i - y i| < ε) → Q a x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ s, ∀ x : B →₀ ℝ, (∀ i, |x i - y i| < ε) → Q a x := by
  classical
  choose! f hf0 hf using h
  obtain ⟨ε, hε, hlt⟩ := HXG5Aux.pos_min hs.toFinset f (fun a ha => hf0 a ((Set.Finite.mem_toFinset hs).1 ha))
  exact ⟨ε, hε, fun a ha x hx => hf a ha x fun i => (hx i).trans (hlt a ((Set.Finite.mem_toFinset hs).2 ha))⟩

theorem near_not {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (γ y : B →₀ ℝ) (hy : y ∉ G2.Wall χ e γ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : B →₀ ℝ, (∀ i, |x i - y i| < ε) → x ∉ G2.Wall χ e γ := by
  have ho := (HXC1oAux.wall_closed χ e γ).isOpen_compl
  have hy' : (⇑y : B → ℝ) ∈ ((Finsupp.equivFunOnFinite.symm : (B → ℝ) → (B →₀ ℝ)) ⁻¹' G2.Wall χ e γ)ᶜ := by
    simpa [Set.mem_compl_iff, Set.mem_preimage] using hy
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ho _ hy'
  refine ⟨ε, hε, fun x hx hxw => ?_⟩
  have hd : dist (⇑x : B → ℝ) ⇑y < ε := (dist_pi_lt_iff hε).2 fun i => by rw [Real.dist_eq]; exact hx i
  have h2 := hball (Metric.mem_ball.2 hd)
  exact h2 (by simpa using hxw)

theorem near_gamma {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (γ y : B →₀ ℝ) (T : Finset (B →₀ ℝ)) (hγ : γ ∈ positiveRoots cs)
    (hT : G4.IsCarrier χ e y T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : B →₀ ℝ, (∀ i, |x i - y i| < ε) →
      (x ∈ G2.Wall χ e γ ↔ γ ∈ G3.PhiS χ e T ∧ x ∈ C1S.WallS χ e T γ) := by
  have h4 := (G4.unitProof_G4 B W M cs χ e γ hγ).1 y T hT
  by_cases hγT : γ ∈ G3.PhiS χ e T
  · have hyW : y ∈ G2.Wall χ e γ := h4.1 hγT
    obtain ⟨ε, hε, h⟩ := (G5.unitProof_G5 B W M cs χ e y T hT).2.2 γ ⟨hγ, hyW⟩
    refine ⟨ε, hε, fun x hx => ?_⟩
    rw [(h x hx).1]
    exact ⟨fun h' => ⟨hγT, h'⟩, fun h' => h'.2⟩
  · have hyW : y ∉ G2.Wall χ e γ := fun h => hγT (h4.2 h)
    obtain ⟨ε, hε, h⟩ := near_not χ e γ y hyW
    exact ⟨ε, hε, fun x hx => ⟨fun hw => absurd hw (h x hx), fun h' => absurd h'.1 hγT⟩⟩

theorem localA {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (N : Set (B →₀ ℝ)) (hN : N ⊆ positiveRoots cs) (y : B →₀ ℝ)
    (T : Finset (B →₀ ℝ)) (hT : G4.IsCarrier χ e y T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : B →₀ ℝ, (∀ i, |x i - y i| < ε) → (x ∈ C1.ON χ e N ↔ x ∈ C1S.OS χ e N T) := by
  have hfin : N.Finite := by
    refine (HXG5Aux.roots_fin cs).subset ?_
    intro β hβ
    have h2 : β ∈ F16.positiveRoots cs := hN hβ
    exact (show β ∈ F16.roots cs ∧ _ from h2).1
  obtain ⟨ε, hε, h⟩ := fin_eps N hfin y
    (fun γ x => x ∈ G2.Wall χ e γ ↔ γ ∈ G3.PhiS χ e T ∧ x ∈ C1S.WallS χ e T γ)
    (fun γ hγ => near_gamma χ e γ y T (hN hγ) hT)
  refine ⟨ε, hε, fun x hx => ?_⟩
  simp only [C1.ON, C1S.OS, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
  constructor
  · rintro ⟨γ, hγN, hw⟩
    obtain ⟨h1, h2⟩ := (h γ hγN x hx).1 hw
    exact ⟨γ, ⟨hγN, h1⟩, h2⟩
  · rintro ⟨γ, ⟨hγN, h1⟩, h2⟩
    exact ⟨γ, hγN, (h γ hγN x hx).2 ⟨h1, h2⟩⟩

theorem car_orth {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (y : B →₀ ℝ) (T : Finset (B →₀ ℝ)) (hT : G4.IsCarrier χ e y T) :
    ∀ δ ∈ G3.PhiS χ e T, E1.formP M δ y = 0 := by
  obtain ⟨_, t, _, rfl⟩ := hT
  intro δ hδ
  rw [HXG5Aux.formP_sum]
  exact Finset.sum_eq_zero fun b hb => by rw [hδ.2 b hb, mul_zero]

theorem shift {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (N : Set (B →₀ ℝ)) (T : Finset (B →₀ ℝ)) (y : B →₀ ℝ)
    (hy : ∀ δ ∈ G3.PhiS χ e T, E1.formP M δ y = 0) (x : B →₀ ℝ) :
    x ∈ C1S.OS χ e N T ↔ x - y ∈ C1S.OS χ e N T := by
  have hk := (C1k.unitProof_C1k B W M cs χ e N T).2.1
  constructor
  · intro hx
    have h2 := hk x hx (-y) (fun δ hδ => by rw [← neg_one_smul ℝ y, HXC1kAux.fsmul, hy δ hδ, mul_zero])
    rwa [← sub_eq_add_neg] at h2
  · intro hx
    have h2 := hk (x - y) hx y hy
    rwa [sub_add_cancel] at h2

theorem cone {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (N : Set (B →₀ ℝ)) (T : Finset (B →₀ ℝ)) (t : ℝ) (ht : 0 < t)
    (x : B →₀ ℝ) : x ∈ C1S.OS χ e N T ↔ t • x ∈ C1S.OS χ e N T := by
  have hk := (C1k.unitProof_C1k B W M cs χ e N T).1
  refine ⟨fun hx => hk x hx t ht, fun hx => ?_⟩
  have h2 := hk _ hx t⁻¹ (inv_pos.2 ht)
  rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at h2

end HXC1lAux

theorem C1l.unitProof_C1l : C1l.UNIT_C1l := by
  intro B W _ M _ _ cs χ e N hN S hS x₀ ⟨δ₀, hδ₀, hδx⟩
  classical
  obtain ⟨z0, hz0⟩ : ∃ z0 : B →₀ ℝ, z0 = ∑ b ∈ S, (fun _ => (1 : ℝ)) b • E1.lamP (F26.Glue.toF16 χ) e b := ⟨_, rfl⟩
  have hcar0 : G4.IsCarrier χ e z0 S := ⟨hS, fun _ => 1, fun _ _ => one_pos, hz0⟩
  obtain ⟨ε0, hε0, hA0⟩ := HXC1lAux.localA χ e N hN z0 S hcar0
  obtain ⟨εF, hεF, hF⟩ :=
    (F2BC.unitProof_F2BC B W M cs (F26.Glue.toF16 χ) e).2.2 z0 S hS (fun _ => 1) (fun _ _ => one_pos) hz0
  -- the step t
  set ρ0 : ℝ := min ε0 εF / 2 with hρ0
  have hρ0pos : 0 < ρ0 := by positivity
  set K : ℝ := ∑ i, |x₀ i| + 1 with hK
  have hKpos : 0 < K := by positivity
  set t : ℝ := ρ0 / K with ht
  have htpos : 0 < t := div_pos hρ0pos hKpos
  have htx : ∀ i, |t * x₀ i| < ρ0 := by
    intro i
    have hle : |x₀ i| ≤ ∑ j, |x₀ j| :=
      Finset.single_le_sum (f := fun j => |x₀ j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    rw [abs_mul, abs_of_pos htpos]
    calc t * |x₀ i| ≤ t * (K - 1) := by
            apply mul_le_mul_of_nonneg_left _ htpos.le; rw [hK]; linarith
      _ < t * K := by nlinarith
      _ = ρ0 := by rw [ht]; field_simp
  set z : B →₀ ℝ := z0 + t • x₀ with hz
  have hzz0 : ∀ i, |z i - z0 i| < ρ0 := by
    intro i
    have : z i - z0 i = t * x₀ i := by
      simp only [hz, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [this]; exact htx i
  have hρ0F : ρ0 ≤ εF := by
    have := min_le_right ε0 εF; rw [hρ0]; linarith [hε0, hεF]
  have hρ00 : 2 * ρ0 ≤ ε0 := by
    have := min_le_left ε0 εF; rw [hρ0]; linarith
  obtain ⟨S1, hS1, t1, ht1, hz1⟩ := (F2A.unitProof_F2A B W M cs (F26.Glue.toF16 χ) e).1 z
  have hcar1 : G4.IsCarrier χ e z S1 := ⟨hS1, t1, ht1, hz1⟩
  have hsub : S ⊆ S1 := hF z (fun i => (hzz0 i).trans_le hρ0F) S1 hS1 t1 ht1 hz1
  refine ⟨S1, hS1, fun δ hδ => ⟨hδ.1, fun b hb => hδ.2 b (hsub hb)⟩, ⟨δ₀, hδ₀, fun hδ1 => hδx ?_⟩, ?_⟩
  · have h1 := HXC1lAux.car_orth χ e z S1 hcar1 δ₀ hδ1
    have h0 := HXC1lAux.car_orth χ e z0 S hcar0 δ₀ hδ₀
    rw [hz, HXC1kAux.fadd, HXC1kAux.fsmul, h0, zero_add] at h1
    exact (mul_eq_zero.1 h1).resolve_left htpos.ne'
  · obtain ⟨ε1, hε1, hA1⟩ := HXC1lAux.localA χ e N hN z S1 hcar1
    set ρ : ℝ := min ε1 ρ0 with hρ
    have hρpos : 0 < ρ := lt_min hε1 hρ0pos
    refine ⟨ρ / t, div_pos hρpos htpos, fun w hw => ?_⟩
    set x : B →₀ ℝ := z0 + t • w with hx
    have hxz : ∀ i, |x i - z i| < ρ := by
      intro i
      have : x i - z i = t * (w i - x₀ i) := by
        simp only [hx, hz, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [this, abs_mul, abs_of_pos htpos]
      have := hw i
      calc t * |w i - x₀ i| < t * (ρ / t) := mul_lt_mul_of_pos_left this htpos
        _ = ρ := by field_simp
    have hxz0 : ∀ i, |x i - z0 i| < ε0 := by
      intro i
      have h1 := hxz i
      have h2 := hzz0 i
      have h3 : ρ ≤ ρ0 := min_le_right _ _
      calc |x i - z0 i| = |(x i - z i) + (z i - z0 i)| := by ring_nf
        _ ≤ |x i - z i| + |z i - z0 i| := abs_add_le _ _
        _ < ε0 := by linarith
    have hxz1 : ∀ i, |x i - z i| < ε1 := fun i => (hxz i).trans_le (min_le_left _ _)
    have e1 : x - z0 = t • w := by rw [hx]; abel
    have e2 : x - z = t • (w - x₀) := by rw [hx, hz, smul_sub]; abel
    rw [HXC1lAux.cone χ e N S t htpos w, ← e1, ← HXC1lAux.shift χ e N S z0 (HXC1lAux.car_orth χ e z0 S hcar0) x,
      ← hA0 x hxz0, hA1 x hxz1, HXC1lAux.shift χ e N S1 z (HXC1lAux.car_orth χ e z S1 hcar1) x, e2,
      ← HXC1lAux.cone χ e N S1 t htpos (w - x₀)]

namespace C1g

/-- Theorem 8.1, proof steps 3 and 5 (the geometric core, abstract): let `O` be a closed set in `B → ℝ` and `P` a convex
set such that at every point `p ∈ P`, near `p`, `O` agrees with `p + O'` for a closed set `O'` whose complement has
convex components.  Then every component of the complement of `O` that lies inside `P` is convex. -/
def UNIT_C1g : Prop :=
  ∀ (B : Type) [Fintype B] (O P : Set (B → ℝ)), IsClosed O → Convex ℝ P →
    (∀ p ∈ P, ∃ r : ℝ, 0 < r ∧ ∃ O' : Set (B → ℝ), IsClosed O' ∧
        (∀ y, y ∉ O' → Convex ℝ (connectedComponentIn O'ᶜ y)) ∧
        ∀ y ∈ Metric.ball p r, (y ∈ O ↔ y - p ∈ O')) →
    ∀ x, x ∉ O → connectedComponentIn Oᶜ x ⊆ P → Convex ℝ (connectedComponentIn Oᶜ x)

end C1g

namespace HXC1gAux

theorem seg_pt {B : Type} (a d : B → ℝ) (τ1 τ2 : ℝ) (w : B → ℝ) (hw : w ∈ segment ℝ (a + τ1 • d) (a + τ2 • d)) :
    ∃ τ, min τ1 τ2 ≤ τ ∧ τ ≤ max τ1 τ2 ∧ w = a + τ • d := by
  obtain ⟨θ1, θ2, h1, h2, h12, rfl⟩ := hw
  refine ⟨θ1 * τ1 + θ2 * τ2, ?_, ?_, ?_⟩
  · have e : min τ1 τ2 = θ1 * min τ1 τ2 + θ2 * min τ1 τ2 := by rw [← add_mul, h12, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left τ1 τ2) h1, mul_le_mul_of_nonneg_left (min_le_right τ1 τ2) h2]
  · have e : max τ1 τ2 = θ1 * max τ1 τ2 + θ2 * max τ1 τ2 := by rw [← add_mul, h12, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left τ1 τ2) h1, mul_le_mul_of_nonneg_left (le_max_right τ1 τ2) h2]
  · funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : θ1 = 1 - θ2 := by linarith
    subst this
    ring

theorem tri {B : Type} [Fintype B] (O P : Set (B → ℝ)) (hO : IsClosed O) (hP : Convex ℝ P)
    (hLP : ∀ p ∈ P, ∃ r : ℝ, 0 < r ∧ ∃ O' : Set (B → ℝ), IsClosed O' ∧
        (∀ y, y ∉ O' → Convex ℝ (connectedComponentIn O'ᶜ y)) ∧ ∀ y ∈ Metric.ball p r, (y ∈ O ↔ y - p ∈ O'))
    (a c b : B → ℝ) (ha : a ∈ P) (hc : c ∈ P) (hb : b ∈ P)
    (hac : segment ℝ a c ⊆ Oᶜ) (hcb : segment ℝ c b ⊆ Oᶜ) : segment ℝ a b ⊆ Oᶜ := by
  -- the points of the triangle
  let pt : ℝ → ℝ → (B → ℝ) := fun s τ => a + τ • ((c + s • (b - c)) - a)
  have hpt_cont : Continuous (fun q : ℝ × ℝ => pt q.1 q.2) := by
    simp only [pt]; fun_prop
  have hpt0 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, pt 0 τ ∉ O := by
    intro τ hτ hO'
    apply hac _ hO'
    refine ⟨1 - τ, τ, by linarith [hτ.2], hτ.1, by ring, ?_⟩
    funext i; simp only [pt, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hptA : ∀ s ∈ Set.Icc (0 : ℝ) 1, pt s 0 ∉ O := by
    intro s _ hO'
    apply hac (left_mem_segment ℝ a c)
    have : pt s 0 = a := by simp [pt]
    rwa [this] at hO'
  have hpt1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, pt s 1 ∉ O := by
    intro s hs hO'
    apply hcb _ hO'
    refine ⟨1 - s, s, by linarith [hs.2], hs.1, by ring, ?_⟩
    funext i; simp only [pt, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hptP : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ τ ∈ Set.Icc (0 : ℝ) 1, pt s τ ∈ P := by
    intro s hs τ hτ
    exact hP.add_smul_sub_mem ha (hP.add_smul_sub_mem hc hb hs) hτ
  intro w hw hwO
  -- w is a point of the side s = 1
  obtain ⟨θ1, θ2, h1, h2, h12, rfl⟩ := hw
  have hw1 : pt 1 θ2 = θ1 • a + θ2 • b := by
    funext i; simp only [pt, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have : θ1 = 1 - θ2 := by linarith
    subst this; ring
  -- the compact set of bad parameters
  let K : Set (ℝ × ℝ) := (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∩ (fun q : ℝ × ℝ => pt q.1 q.2) ⁻¹' O
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right (hO.preimage hpt_cont)
  have hKne : K.Nonempty := ⟨(1, θ2), ⟨⟨⟨zero_le_one, le_refl _⟩, ⟨h2, by linarith⟩⟩, by
    show pt 1 θ2 ∈ O; rw [hw1]; exact hwO⟩⟩
  obtain ⟨q0, hq0K, hq0min⟩ := hK.exists_isMinOn hKne continuous_fst.continuousOn
  set s0 := q0.1 with hs0
  have hs0I : s0 ∈ Set.Icc (0 : ℝ) 1 := hq0K.1.1
  let K0 : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ (fun τ => pt s0 τ) ⁻¹' O
  have hc0 : Continuous (fun τ : ℝ => pt s0 τ) := by simp only [pt]; fun_prop
  have hK0 : IsCompact K0 := isCompact_Icc.inter_right (hO.preimage hc0)
  have hK0ne : K0.Nonempty := ⟨q0.2, hq0K.1.2, hq0K.2⟩
  obtain ⟨τ0, hτ0K, hτ0min⟩ := hK0.exists_isMinOn hK0ne continuous_id.continuousOn
  have hτ0I : τ0 ∈ Set.Icc (0 : ℝ) 1 := hτ0K.1
  have hzO : pt s0 τ0 ∈ O := hτ0K.2
  -- s0 > 0, 0 < τ0 < 1
  have hs0pos : 0 < s0 := by
    rcases hs0I.1.eq_or_lt with h | h
    · exfalso; apply hpt0 τ0 hτ0I; rw [h]; exact hzO
    · exact h
  have hτ0pos : 0 < τ0 := by
    rcases hτ0I.1.eq_or_lt with h | h
    · exfalso; apply hptA s0 hs0I; rw [h]; exact hzO
    · exact h
  have hτ01 : τ0 < 1 := by
    rcases hτ0I.2.eq_or_lt with h | h
    · exfalso; apply hpt1 s0 hs0I; rw [← h]; exact hzO
    · exact h
  -- below s0 no bad point
  have hbelow : ∀ s ∈ Set.Icc (0 : ℝ) 1, s < s0 → ∀ τ ∈ Set.Icc (0 : ℝ) 1, pt s τ ∉ O := by
    intro s hs hss τ hτ hO'
    have := isMinOn_iff.mp hq0min (s, τ) ⟨⟨hs, hτ⟩, hO'⟩
    simp only at this
    linarith
  have hbefore : ∀ τ ∈ Set.Icc (0 : ℝ) 1, τ < τ0 → pt s0 τ ∉ O := by
    intro τ hτ hττ hO'
    have := isMinOn_iff.mp hτ0min τ ⟨hτ, hO'⟩
    simp only [id] at this
    linarith
  -- the local picture at z
  set z := pt s0 τ0 with hz
  obtain ⟨r, hr, O', hO'c, hconv, hagree⟩ := hLP z (hptP s0 hs0I τ0 hτ0I)
  set d : B → ℝ := (c + s0 • (b - c)) - a with hd
  have hptd : ∀ τ, pt s0 τ = a + τ • d := fun τ => rfl
  set η : ℝ := min (min τ0 (1 - τ0)) (r / (2 * (‖d‖ + 1))) / 2 with hη
  have hDpos : 0 < ‖d‖ + 1 := by positivity
  have hηpos : 0 < η := by
    have : 0 < min (min τ0 (1 - τ0)) (r / (2 * (‖d‖ + 1))) :=
      lt_min (lt_min hτ0pos (by linarith)) (by positivity)
    linarith
  have hητ : η < τ0 := by
    have := min_le_left (min τ0 (1 - τ0)) (r / (2 * (‖d‖ + 1)))
    have := min_le_left τ0 (1 - τ0); linarith
  have hητ1 : η < 1 - τ0 := by
    have := min_le_left (min τ0 (1 - τ0)) (r / (2 * (‖d‖ + 1)))
    have := min_le_right τ0 (1 - τ0); linarith
  have hηd : η * ‖d‖ < r / 2 := by
    have h3 : η ≤ r / (2 * (‖d‖ + 1)) / 2 := by
      have := min_le_right (min τ0 (1 - τ0)) (r / (2 * (‖d‖ + 1))); linarith
    have h4 : r / (2 * (‖d‖ + 1)) / 2 * (‖d‖ + 1) = r / 4 := by field_simp; ring
    nlinarith [norm_nonneg d, mul_le_mul_of_nonneg_right h3 hDpos.le]
  set a1 := pt s0 (τ0 - η) with ha1
  set a2 := pt s0 (τ0 + η) with ha2
  have ha1z : a1 - z = -(η • d) := by
    funext i; simp only [ha1, hz, pt, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul, hd]; ring
  have ha2z : a2 - z = η • d := by
    funext i; simp only [ha2, hz, pt, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hd]; ring
  have hnηd : ‖η • d‖ = η * ‖d‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hηpos]
  have ha1ball : a1 ∈ Metric.ball z r := by
    rw [Metric.mem_ball, dist_eq_norm, ha1z, norm_neg, hnηd]; linarith
  have ha1O : a1 ∉ O := hbefore (τ0 - η) ⟨by linarith, by linarith⟩ (by linarith)
  have ha1O' : a1 - z ∉ O' := fun h => ha1O ((hagree a1 ha1ball).2 h)
  set C := connectedComponentIn O'ᶜ (a1 - z) with hC
  have hCo : IsOpen C := hO'c.isOpen_compl.connectedComponentIn
  have hCc : Convex ℝ C := hconv _ ha1O'
  have ha1C : a1 - z ∈ C := mem_connectedComponentIn ha1O'
  -- a2 - z is in the closure of C
  have hclos : a2 - z ∈ closure C := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨ρ, hρ, hρC⟩ := Metric.isOpen_iff.1 hCo _ ha1C
    set κ : ℝ := min (min ρ ε) (r / 2) / (‖b - c‖ + 1) with hκ
    have hκpos : 0 < κ := by
      have : 0 < min (min ρ ε) (r / 2) := lt_min (lt_min hρ hε) (by linarith)
      positivity
    set μ : ℝ := min s0 κ / 2 with hμ
    have hμpos : 0 < μ := by have := lt_min hs0pos hκpos; linarith
    have hμs0 : μ < s0 := by have := min_le_left s0 κ; linarith
    have hμκ : μ < κ := by have := min_le_right s0 κ; linarith
    set s := s0 - μ with hs
    have hsI : s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hs0I.2]⟩
    have hmove : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖pt s τ - pt s0 τ‖ < min (min ρ ε) (r / 2) := by
      intro τ hτ
      have heq : pt s τ - pt s0 τ = (-(τ * μ)) • (b - c) := by
        funext i; simp only [pt, hs, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      rw [heq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg hτ.1 hμpos.le)]
      have hbc : 0 < ‖b - c‖ + 1 := by positivity
      have h5 : κ * (‖b - c‖ + 1) = min (min ρ ε) (r / 2) := by rw [hκ, div_mul_cancel₀]; exact hbc.ne'
      have h6 : τ * μ ≤ μ := by nlinarith [hτ.2]
      nlinarith [norm_nonneg (b - c), mul_le_mul_of_nonneg_right h6 (norm_nonneg (b - c)),
        mul_lt_mul_of_pos_right hμκ hbc]
    have hI1 : τ0 - η ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hI2 : τ0 + η ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    set b1 := pt s (τ0 - η) with hb1
    set b2 := pt s (τ0 + η) with hb2
    have hm1 := hmove _ hI1
    have hm2 := hmove _ hI2
    have hb1C : b1 - z ∈ C := by
      apply hρC
      rw [Metric.mem_ball, dist_eq_norm]
      have : b1 - z - (a1 - z) = pt s (τ0 - η) - pt s0 (τ0 - η) := by rw [hb1, ha1]; abel
      rw [this]
      exact hm1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hball2 : segment ℝ b1 b2 ⊆ Metric.ball z r := by
      apply (convex_ball z r).segment_subset
      · rw [Metric.mem_ball, dist_eq_norm]
        have : b1 - z = (pt s (τ0 - η) - pt s0 (τ0 - η)) + (a1 - z) := by rw [hb1, ha1]; abel
        rw [this]
        calc ‖(pt s (τ0 - η) - pt s0 (τ0 - η)) + (a1 - z)‖
            ≤ ‖pt s (τ0 - η) - pt s0 (τ0 - η)‖ + ‖a1 - z‖ := norm_add_le _ _
          _ < r / 2 + r / 2 := by
              apply add_lt_add (hm1.trans_le (min_le_right _ _))
              rw [ha1z, norm_neg, hnηd]; exact hηd
          _ = r := by ring
      · rw [Metric.mem_ball, dist_eq_norm]
        have : b2 - z = (pt s (τ0 + η) - pt s0 (τ0 + η)) + (a2 - z) := by rw [hb2, ha2]; abel
        rw [this]
        calc ‖(pt s (τ0 + η) - pt s0 (τ0 + η)) + (a2 - z)‖
            ≤ ‖pt s (τ0 + η) - pt s0 (τ0 + η)‖ + ‖a2 - z‖ := norm_add_le _ _
          _ < r / 2 + r / 2 := by
              apply add_lt_add (hm2.trans_le (min_le_right _ _))
              rw [ha2z, hnηd]; exact hηd
          _ = r := by ring
    have hsegO : ∀ w ∈ segment ℝ b1 b2, w ∉ O := by
      intro w hw
      have hw' : w ∈ segment ℝ (a + (τ0 - η) • ((c + s • (b - c)) - a)) (a + (τ0 + η) • ((c + s • (b - c)) - a)) := hw
      obtain ⟨τ, hτ1, hτ2, rfl⟩ := seg_pt a _ _ _ w hw'
      have hmin : min (τ0 - η) (τ0 + η) = τ0 - η := min_eq_left (by linarith)
      have hmax : max (τ0 - η) (τ0 + η) = τ0 + η := max_eq_right (by linarith)
      rw [hmin] at hτ1; rw [hmax] at hτ2
      exact hbelow s hsI (by linarith) τ ⟨by linarith, by linarith⟩
    have hshift : (fun w => w - z) '' segment ℝ b1 b2 ⊆ C := by
      have hpre : IsPreconnected ((fun w => w - z) '' segment ℝ b1 b2) :=
        (convex_segment b1 b2).isPreconnected.image _ (continuous_sub_right z).continuousOn
      have hsub : (fun w => w - z) '' segment ℝ b1 b2 ⊆ O'ᶜ := by
        rintro _ ⟨w, hw, rfl⟩ h
        exact hsegO w hw ((hagree w (hball2 hw)).2 h)
      have := hpre.subset_connectedComponentIn ⟨b1, left_mem_segment ℝ b1 b2, rfl⟩ hsub
      rwa [← connectedComponentIn_eq hb1C] at this
    refine ⟨b2 - z, hshift ⟨b2, right_mem_segment ℝ b1 b2, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have : a2 - z - (b2 - z) = -(pt s (τ0 + η) - pt s0 (τ0 + η)) := by rw [hb2, ha2]; abel
    rw [this, norm_neg]
    exact hm2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  -- 0 is between a1 - z and a2 - z, so it is in C
  have h0seg : (0 : B → ℝ) ∈ openSegment ℝ (a1 - z) (a2 - z) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [ha1z, ha2z]
    funext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul]; ring
  have h0C : (0 : B → ℝ) ∈ C := by
    have := hCc.openSegment_interior_closure_subset_interior (by rw [hCo.interior_eq]; exact ha1C) hclos h0seg
    rwa [hCo.interior_eq] at this
  have h0O' : (0 : B → ℝ) ∉ O' := connectedComponentIn_subset _ _ h0C
  apply h0O'
  have := (hagree z (Metric.mem_ball_self hr)).1 hzO
  rwa [sub_self] at this

end HXC1gAux

theorem C1g.unitProof_C1g : C1g.UNIT_C1g := by
  intro B _ O P hO hP hLP x hx hXP
  have hXo : IsOpen (connectedComponentIn Oᶜ x) := hO.isOpen_compl.connectedComponentIn
  have key : ∀ y ∈ connectedComponentIn Oᶜ x, ∀ w ∈ connectedComponentIn Oᶜ x, segment ℝ y w ⊆ Oᶜ := by
    intro y hy w hw
    refine (isPreconnected_connectedComponentIn (F := Oᶜ) (x := x)).induction₂
      (fun y w => segment ℝ y w ⊆ Oᶜ) ?_ ?_ ?_ hy hw
    · intro p hp
      obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hXo p hp
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds p hρ)] with q hq
      exact ((convex_ball p ρ).segment_subset (Metric.mem_ball_self hρ) hq).trans
        (hball.trans (connectedComponentIn_subset _ _))
    · intro y1 y2 y3 h1 h2 h3 h12 h23
      exact HXC1gAux.tri O P hO hP hLP y1 y2 y3 (hXP h1) (hXP h2) (hXP h3) h12 h23
    · intro y1 y2 _ _ h
      rwa [segment_symm]
  refine convex_iff_segment_subset.2 fun y hy w hw => ?_
  have hs := (convex_segment y w).isPreconnected.subset_connectedComponentIn (left_mem_segment ℝ y w) (key y hy w hw)
  rwa [← connectedComponentIn_eq hy] at hs

namespace C1h

open F26

/-- Theorem 8.1, proof step 4 (the form the assembly uses): if `N` is co-closed in planes and meets `Φ_S`, some
`β ∈ N ∩ Φ_S` is non-basic in no plane inside `Φ_S` (so `Σ_β^S` is the whole hyperplane of `β`). -/
def UNIT_C1h : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (N : Set (B →₀ ℝ)) (S : Finset (B →₀ ℝ)), C1.IsCoClosed cs N →
      (N ∩ G3.PhiS χ e S).Nonempty →
      ∃ β ∈ N ∩ G3.PhiS χ e S, ∀ Ψ : Set (B →₀ ℝ), G1.IsPlane (cs := cs) Ψ → Ψ ⊆ G3.PhiS χ e S →
        ¬ G1.IsNonBasic cs Ψ β

end C1h

namespace C1W

def UNIT_C1W : Prop := C1h.UNIT_C1h → C1.UNIT_C1

end C1W

namespace HXC1WAux

open F26

theorem wallS_closed {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) (γ : B →₀ ℝ) :
    IsClosed ((Finsupp.equivFunOnFinite.symm : (B → ℝ) → (B →₀ ℝ)) ⁻¹' C1S.WallS χ e S γ) := by
  have h : (Finsupp.equivFunOnFinite.symm : (B → ℝ) → (B →₀ ℝ)) ⁻¹' C1S.WallS χ e S γ =
      {f | E1.formP M γ (Finsupp.equivFunOnFinite.symm f) = 0} ∩
        ⋂ Ψ : Set (B →₀ ℝ), ⋂ β₁ : B →₀ ℝ,
          {f | (G1.IsPlane (cs := cs) Ψ ∧ Ψ ⊆ G3.PhiS χ e S ∧ G1.IsNonBasic cs Ψ γ ∧ G2.IsFirst χ e Ψ β₁) →
            E1.formP M β₁ (Finsupp.equivFunOnFinite.symm f) ≤ 0} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq, C1S.WallS]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun Ψ β₁ ⟨hP, hS, hN, hF⟩ => h2 Ψ hP hS hN β₁ hF⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun Ψ hP hS hN β₁ hF => h2 Ψ β₁ ⟨hP, hS, hN, hF⟩⟩
  rw [h]
  refine (isClosed_eq (HXC1oAux.cont_formP γ) continuous_const).inter
    (isClosed_iInter fun Ψ => isClosed_iInter fun β₁ => ?_)
  by_cases hp : G1.IsPlane (cs := cs) Ψ ∧ Ψ ⊆ G3.PhiS χ e S ∧ G1.IsNonBasic cs Ψ γ ∧ G2.IsFirst χ e Ψ β₁
  · simp only [hp, and_self, true_implies]
    exact isClosed_le (HXC1oAux.cont_formP β₁) continuous_const
  · simp only [hp, false_implies, Set.ofPred_true]
    exact isClosed_univ

theorem os_closed {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (N : Set (B →₀ ℝ)) (hN : N ⊆ positiveRoots cs) (S : Finset (B →₀ ℝ)) :
    IsClosed ((Finsupp.equivFunOnFinite.symm : (B → ℝ) → (B →₀ ℝ)) ⁻¹' C1S.OS χ e N S) := by
  have hfin : (N ∩ G3.PhiS χ e S).Finite := by
    refine (HXG5Aux.roots_fin cs).subset ?_
    intro β hβ
    have h2 : β ∈ F16.positiveRoots cs := hN hβ.1
    exact (show β ∈ F16.roots cs ∧ _ from h2).1
  unfold C1S.OS
  rw [Set.preimage_iUnion₂]
  exact hfin.isClosed_biUnion fun γ _ => wallS_closed χ e S γ

theorem img_compl {B : Type} [Fintype B] (A : Set (B →₀ ℝ)) :
    (fun z : B →₀ ℝ => (z : B → ℝ)) '' Aᶜ = ((Finsupp.equivFunOnFinite.symm : (B → ℝ) → (B →₀ ℝ)) ⁻¹' A)ᶜ := by
  ext f
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa using hz
  · intro hf
    exact ⟨Finsupp.equivFunOnFinite.symm f, hf, by simp⟩

theorem symm_sub {B : Type} [Fintype B] (y p : B → ℝ) :
    (Finsupp.equivFunOnFinite.symm (y - p) : B →₀ ℝ) =
      Finsupp.equivFunOnFinite.symm y - Finsupp.equivFunOnFinite.symm p := by
  ext i; simp

theorem lin {B : Type} [Fintype B] {M : CoxeterMatrix B} (β : B →₀ ℝ) (f : B → ℝ) :
    E1.formP M β (Finsupp.equivFunOnFinite.symm f) = ∑ l, f l * E1.formP M β (F16.simpleRoot l) := by
  rw [HXE1Aux.expandR]
  rfl

theorem conv_S {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (hC : C1h.UNIT_C1h) (χ : Bicolouring cs) (e : Bool) (N : Set (B →₀ ℝ)) (hN : C1.IsCoClosed cs N) :
    ∀ (n : ℕ) (S : Finset (B →₀ ℝ)), S ∈ F16.gammaC (Glue.toF16 χ) → (G3.PhiS χ e S).ncard = n →
      ∀ y : B → ℝ, y ∉ (Finsupp.equivFunOnFinite.symm : (B → ℝ) → (B →₀ ℝ)) ⁻¹' C1S.OS χ e N S →
        Convex ℝ (connectedComponentIn
          ((Finsupp.equivFunOnFinite.symm : (B → ℝ) → (B →₀ ℝ)) ⁻¹' C1S.OS χ e N S)ᶜ y) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro S hS hn y hy
  set O := (Finsupp.equivFunOnFinite.symm : (B → ℝ) → (B →₀ ℝ)) ⁻¹' C1S.OS χ e N S with hO
  have hOc : IsClosed O := os_closed χ e N hN.1 S
  by_cases hne : (N ∩ G3.PhiS χ e S).Nonempty
  · obtain ⟨β, hβ, hβpl⟩ := hC B W M cs χ e N S hN hne
    have hH : ∀ x : B →₀ ℝ, E1.formP M β x = 0 → x ∈ C1S.OS χ e N S := by
      intro x hx
      simp only [C1S.OS, Set.mem_iUnion, exists_prop]
      exact ⟨β, hβ, hx, fun Ψ hP hS hNB => absurd hNB (hβpl Ψ hP hS)⟩
    let L : (B → ℝ) → ℝ := fun f => E1.formP M β (Finsupp.equivFunOnFinite.symm f)
    have hLc : Continuous L := HXC1oAux.cont_formP β
    have hL0 : ∀ f, L f = 0 → f ∈ O := fun f hf => hH _ hf
    have hLy : L y ≠ 0 := fun h => hy (hL0 y h)
    set P : Set (B → ℝ) := {f | 0 < L y * L f} with hP
    have hLlin : ∀ (f g : B → ℝ) (θ1 θ2 : ℝ), L (θ1 • f + θ2 • g) = θ1 * L f + θ2 * L g := by
      intro f g θ1 θ2
      simp only [L, lin]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hPc : Convex ℝ P := by
      intro f hf g hg θ1 θ2 h1 h2 h12
      show 0 < L y * L (θ1 • f + θ2 • g)
      rw [hLlin]
      have hf' : 0 < L y * L f := hf
      have hg' : 0 < L y * L g := hg
      rcases h1.eq_or_lt with h | h
      · subst h
        have h3 : θ2 = 1 := by linarith
        subst h3
        simpa using hg'
      · nlinarith [mul_pos h hf', mul_nonneg h2 hg'.le]
    have hXP : connectedComponentIn Oᶜ y ⊆ P := by
      intro f hf
      have hpre : IsPreconnected (connectedComponentIn Oᶜ y) := isPreconnected_connectedComponentIn
      have hyX : y ∈ connectedComponentIn Oᶜ y := mem_connectedComponentIn hy
      have hsubO : connectedComponentIn Oᶜ y ⊆ Oᶜ := connectedComponentIn_subset _ _
      simp only [hP, Set.mem_setOf_eq]
      by_contra hneg
      push_neg at hneg
      rcases lt_or_gt_of_ne hLy with hlt | hgt
      · have hLf : 0 ≤ L f := by nlinarith
        obtain ⟨g, hg, hg0⟩ := hpre.intermediate_value hyX hf hLc.continuousOn ⟨hlt.le, hLf⟩
        exact hsubO hg (hL0 g hg0)
      · have hLf : L f ≤ 0 := by nlinarith
        obtain ⟨g, hg, hg0⟩ := hpre.intermediate_value hf hyX hLc.continuousOn ⟨hLf, hgt.le⟩
        exact hsubO hg (hL0 g hg0)
    refine C1g.unitProof_C1g B O P hOc hPc ?_ y hy hXP
    intro p hp
    have hLp : L p ≠ 0 := by
      intro h; simp only [hP, Set.mem_setOf_eq, h, mul_zero, lt_irrefl] at hp
    obtain ⟨S1, hS1, hsub, ⟨δ, hδS, hδS1⟩, ε, hε, hagree⟩ :=
      C1l.unitProof_C1l B W M cs χ e N hN.1 S hS (Finsupp.equivFunOnFinite.symm p) ⟨β, hβ.2, hLp⟩
    have hfinS : (G3.PhiS χ e S).Finite := (HXG5Aux.roots_fin cs).subset fun γ hγ => hγ.1
    have hlt : (G3.PhiS χ e S1).ncard < n := by
      rw [← hn]
      exact Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.2 ⟨hsub, fun h => hδS1 (h ▸ hδS)⟩) hfinS
    refine ⟨ε, hε, (Finsupp.equivFunOnFinite.symm : (B → ℝ) → (B →₀ ℝ)) ⁻¹' C1S.OS χ e N S1,
      os_closed χ e N hN.1 S1, fun y' hy' => IH _ hlt S1 hS1 rfl y' hy', fun y' hy' => ?_⟩
    have hco : ∀ i, |(Finsupp.equivFunOnFinite.symm y') i - (Finsupp.equivFunOnFinite.symm p) i| < ε := by
      intro i
      have := (dist_pi_lt_iff hε).1 (Metric.mem_ball.1 hy') i
      rw [Real.dist_eq] at this
      simpa using this
    have := hagree _ hco
    simp only [Set.mem_preimage, hO]
    rw [this, symm_sub]
  · have hempty : C1S.OS χ e N S = ∅ := by
      ext x
      simp only [C1S.OS, Set.mem_iUnion, exists_prop, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro γ hγ _
      exact hne ⟨γ, hγ⟩
    have hO0 : O = ∅ := by rw [hO, hempty, Set.preimage_empty]
    rw [hO0, Set.compl_empty]
    have huniv : connectedComponentIn (Set.univ : Set (B → ℝ)) y = Set.univ :=
      Set.Subset.antisymm (Set.subset_univ _)
        (convex_univ.isPreconnected.subset_connectedComponentIn (Set.mem_univ y) (Set.Subset.refl _))
    rw [huniv]
    exact convex_univ

end HXC1WAux

theorem C1W.unitProof_C1W : C1W.UNIT_C1W := by
  intro hC B W _ M _ _ cs χ e N hN x hx
  refine ⟨C1o.unitProof_C1o B W M cs χ e N hN.1 x, ?_⟩
  have hz := C1z.unitProof_C1z B W M cs χ e N hN.1
  have h0 : (∅ : Finset (B →₀ ℝ)) ∈ F16.gammaC (F26.Glue.toF16 χ) := by
    classical
    unfold F16.gammaC
    exact Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, by simp⟩
  rw [HXC1WAux.img_compl, ← hz]
  refine HXC1WAux.conv_S hC χ e N hN _ ∅ h0 rfl (x : B → ℝ) ?_
  simpa [hz] using hx

namespace HXC1hAux

open F26

theorem ht_pos {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    {γ : B →₀ ℝ} (hr : γ ∈ roots cs) (hn : F16.IsNonneg γ) : 0 < ∑ i, γ i := by
  have hne := F26.Glue.root_ne_zero cs hr
  obtain ⟨i, hi⟩ : ∃ i, γ i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hne (Finsupp.ext h)
  exact Finset.sum_pos' (fun j _ => hn j) ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hn i) (Ne.symm hi)⟩

theorem indep {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    {b1 b2 : B →₀ ℝ} (hr1 : b1 ∈ roots cs) (hn1 : F16.IsNonneg b1) (hr2 : b2 ∈ roots cs) (hn2 : F16.IsNonneg b2)
    (hne : b1 ≠ b2) {x y : ℝ} (h : x • b1 + y • b2 = 0) : x = 0 ∧ y = 0 := by
  have h1 := F26.Glue.root_ne_zero cs hr1
  have h2 := F26.Glue.root_ne_zero cs hr2
  by_cases hx : x = 0
  · subst hx
    simp only [zero_smul, zero_add, smul_eq_zero] at h
    exact ⟨rfl, h.resolve_right h2⟩
  · exfalso
    have hb1 : b1 = (-y / x) • b2 := by
      ext i
      have := congrArg (fun v => v i) h
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply] at this
      simp only [Finsupp.smul_apply, smul_eq_mul]
      field_simp
      linarith
    by_cases hc : 0 ≤ -y / x
    · exact hne (HXG1Aux.prop_eq (cs := cs) hr2 hr1 hc hb1)
    · push_neg at hc
      obtain ⟨i, hi⟩ : ∃ i, b2 i ≠ 0 := by
        by_contra hh
        push_neg at hh
        exact h2 (Finsupp.ext hh)
      have hpos : 0 < b2 i := lt_of_le_of_ne (hn2 i) (Ne.symm hi)
      have := hn1 i
      rw [hb1, Finsupp.smul_apply, smul_eq_mul] at this
      nlinarith [mul_neg_of_neg_of_pos hc hpos]

/-- The coefficients of a positive root of a plane in its two basic roots are `≥ 0`. -/
theorem cnn {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    {U : Submodule ℝ (B →₀ ℝ)} {b1 b2 : B →₀ ℝ} (hb1 : b1 ∈ HXG1Aux.PosIn cs U) (hb2 : b2 ∈ HXG1Aux.PosIn cs U)
    (hne : b1 ≠ b2)
    (hbasic : ∀ γ, G1.IsBasic cs {γ | γ ∈ roots cs ∧ γ ∈ U} γ ↔ γ = b1 ∨ γ = b2)
    {δ : B →₀ ℝ} (hδ : δ ∈ HXG1Aux.PosIn cs U) {x y : ℝ} (h : δ = x • b1 + y • b2) : 0 ≤ x ∧ 0 ≤ y := by
  -- the claim for the first coefficient, for either order of the two basic roots
  have key : ∀ (c1 c2 : B →₀ ℝ), c1 ∈ HXG1Aux.PosIn cs U → c2 ∈ HXG1Aux.PosIn cs U → c1 ≠ c2 →
      G1.IsBasic cs {γ | γ ∈ roots cs ∧ γ ∈ U} c2 → ∀ p q : ℝ, δ = p • c1 + q • c2 → 0 ≤ p := by
    intro c1 c2 hc1 hc2 hc12 hbas p q hpq
    by_contra hp
    push_neg at hp
    by_cases hq : q ≤ 0
    · apply F26.Glue.root_ne_zero cs hδ.1
      ext i
      have h1 := hδ.2.2 i
      have h2 := hc1.2.2 i
      have h3 := hc2.2.2 i
      rw [hpq] at h1 ⊢
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply] at h1 ⊢
      nlinarith [mul_nonneg (neg_nonneg.2 hp.le) h2, mul_nonneg (neg_nonneg.2 hq) h3]
    · push_neg at hq
      have hδ1 : δ ≠ c1 := by
        intro he
        have : (p - 1) • c1 + q • c2 = 0 := by
          rw [sub_smul, one_smul, sub_add_eq_add_sub, ← hpq, he, sub_self]
        exact hq.ne' (indep hc1.1 hc1.2.2 hc2.1 hc2.2.2 hc12 this).2
      have hδ2 : δ ≠ c2 := by
        intro he
        have : p • c1 + (q - 1) • c2 = 0 := by
          rw [sub_smul, one_smul, ← add_sub_assoc, ← hpq, he, sub_self]
        exact hp.ne (indep hc1.1 hc1.2.2 hc2.1 hc2.2.2 hc12 this).1
      apply hbas.2.2
      refine ⟨{δ, c1}, fun β => if β = δ then 1 / q else -p / q, ?_, ?_⟩
      · intro β hβ
        rcases Finset.mem_insert.1 hβ with hb | hb
        · rw [hb]
          refine ⟨⟨hδ.1, hδ.2.1⟩, ⟨hδ.1, hδ.2.2⟩, hδ2, ?_⟩
          show 0 ≤ (if δ = δ then 1 / q else -p / q)
          rw [if_pos rfl]; exact div_nonneg zero_le_one hq.le
        · rw [Finset.mem_singleton] at hb
          rw [hb]
          refine ⟨⟨hc1.1, hc1.2.1⟩, ⟨hc1.1, hc1.2.2⟩, hc12, ?_⟩
          show 0 ≤ (if c1 = δ then 1 / q else -p / q)
          rw [if_neg (Ne.symm hδ1)]
          exact div_nonneg (by linarith) hq.le
      · rw [Finset.sum_pair hδ1]
        show c2 = (if δ = δ then 1 / q else -p / q) • δ + (if c1 = δ then 1 / q else -p / q) • c1
        rw [if_pos rfl, if_neg (Ne.symm hδ1)]
        have hq0 : q ≠ 0 := hq.ne'
        ext i
        rw [hpq]
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        field_simp
        ring
  have hb1B : G1.IsBasic cs {γ | γ ∈ roots cs ∧ γ ∈ U} b1 := (hbasic b1).2 (Or.inl rfl)
  have hb2B : G1.IsBasic cs {γ | γ ∈ roots cs ∧ γ ∈ U} b2 := (hbasic b2).2 (Or.inr rfl)
  refine ⟨key b1 b2 hb1 hb2 hne hb2B x y h, key b2 b1 hb2 hb1 (Ne.symm hne) hb1B y x (by rw [h, add_comm])⟩

theorem formP_left {B : Type} [Fintype B] {M : CoxeterMatrix B} (x y v : B →₀ ℝ) (s t : ℝ) :
    E1.formP M (s • x + t • y) v = s * E1.formP M x v + t * E1.formP M y v := by
  rw [HXE1Aux.fsymm, HXC1kAux.fadd, HXC1kAux.fsmul, HXC1kAux.fsmul, HXE1Aux.fsymm v x, HXE1Aux.fsymm v y]

theorem formP_self {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    {γ : B →₀ ℝ} (h : γ ∈ roots cs) : E1.formP M γ γ = 2 := by
  have := HXG1Aux.root_self (cs := cs) h
  show 2 * F16.CoxeterMatrix.geometricForm M γ γ = 2
  rw [show F16.CoxeterMatrix.geometricForm M γ γ = F26.CoxeterMatrix.geometricForm M γ γ from rfl, this, mul_one]

/-- A non-basic root of a plane has a larger height than each basic root of the plane. -/
theorem plane_ht {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (Ψ : Set (B →₀ ℝ)) (hpl : G1.IsPlane (cs := cs) Ψ) (γ : B →₀ ℝ) (hγ : G1.IsNonBasic cs Ψ γ)
    (β : B →₀ ℝ) (hβ : G1.IsBasic cs Ψ β) : ∑ i, β i < ∑ i, γ i := by
  obtain ⟨U, hU2, ⟨α, hα, α2, hα2, hαU, hα2U, hli⟩, hΨeq⟩ := hpl
  have hspan := HXG1Aux.plane_span U hU2 hαU hα2U hli
  obtain ⟨i, j, hD⟩ := HXG1Aux.exists_ij (F26.Glue.root_ne_zero cs hα) hli
  have hz := HXG1Aux.zero2 hspan hD
  obtain ⟨α', hα', hαe⟩ := HXG1Aux.pos_rep (cs := cs) hα hαU
  obtain ⟨β', hβ', hβe⟩ := HXG1Aux.pos_rep (cs := cs) hα2 hα2U
  have hdet : α' i * β' j - α' j * β' i ≠ 0 := by
    rcases hαe with h1 | h1 <;> rcases hβe with h2 | h2 <;> rw [h1, h2] <;>
      (try simp only [Finsupp.neg_apply]) <;> intro h <;> apply hD <;> linarith
  subst hΨeq
  obtain ⟨b1, b2, hb1, hb2, hb12, hbasic, hG, hspan2⟩ := HXG1Aux.plane_core hz hα' hβ' hdet ⟨γ, hγ⟩
  obtain ⟨⟨hγr, hγU⟩, hγpos, hγnb⟩ := hγ
  have hγP : γ ∈ HXG1Aux.PosIn cs U := ⟨hγr, hγU, hγpos.2⟩
  obtain ⟨a, a', hγe⟩ := hspan2 γ hγU
  obtain ⟨ha, ha'⟩ := cnn hb1 hb2 hb12 hbasic hγP hγe
  obtain ⟨g, hg⟩ : ∃ g, g = E1.formP M b1 b2 := ⟨_, rfl⟩
  have hgneg : g < 0 := by
    rw [hg]
    show 2 * F16.CoxeterMatrix.geometricForm M b1 b2 < 0
    have : F16.CoxeterMatrix.geometricForm M b1 b2 = F26.CoxeterMatrix.geometricForm M b1 b2 := rfl
    rw [this]; linarith
  have h11 := formP_self (cs := cs) hb1.1
  have h22 := formP_self (cs := cs) hb2.1
  have h12 : E1.formP M b1 b2 = g := hg.symm
  have h21 : E1.formP M b2 b1 = g := by rw [HXE1Aux.fsymm, hg]
  -- a and a' are positive
  have hγb1 : γ ≠ b1 := fun h => hγnb ((hbasic γ).2 (Or.inl h))
  have hγb2 : γ ≠ b2 := fun h => hγnb ((hbasic γ).2 (Or.inr h))
  have ha'pos : 0 < a' := by
    rcases ha'.eq_or_lt with h | h
    · exfalso; apply hγb1
      apply HXG1Aux.prop_eq (cs := cs) hb1.1 hγr ha
      rw [hγe, ← h, zero_smul, add_zero]
    · exact h
  have hapos : 0 < a := by
    rcases ha.eq_or_lt with h | h
    · exfalso; apply hγb2
      apply HXG1Aux.prop_eq (cs := cs) hb2.1 hγr ha'
      rw [hγe, ← h, zero_smul, zero_add]
    · exact h
  -- reflections in b1 and b2
  have hrefl : ∀ (c1 c2 : B →₀ ℝ) (p q : ℝ), c1 ∈ HXG1Aux.PosIn cs U → c2 ∈ HXG1Aux.PosIn cs U → c1 ≠ c2 →
      (∀ γ, G1.IsBasic cs {γ | γ ∈ roots cs ∧ γ ∈ U} γ ↔ γ = c1 ∨ γ = c2) → γ = p • c1 + q • c2 → 0 < q →
      E1.formP M c1 c1 = 2 → E1.formP M c1 c2 = g → 0 ≤ -p - q * g := by
    intro c1 c2 p q hc1 hc2 hc12 hbas hpq hq hs1 hs12
    have hρ := HXG1Aux.refl_root (cs := cs) hc1.1 hγr
    set ρ := γ - (2 * F26.CoxeterMatrix.geometricForm M c1 γ) • c1 with hρdef
    have hfγ : 2 * F26.CoxeterMatrix.geometricForm M c1 γ = 2 * p + q * g := by
      have : 2 * F26.CoxeterMatrix.geometricForm M c1 γ = E1.formP M c1 γ := rfl
      rw [this, hpq]
      simp only [HXC1kAux.fadd, HXC1kAux.fsmul, hs1, hs12]; ring
    have hρe : ρ = (-p - q * g) • c1 + q • c2 := by
      rw [hρdef, hfγ, hpq]
      ext k; simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring
    have hρU : ρ ∈ U := by
      rw [hρe]; exact U.add_mem (U.smul_mem _ hc1.2.1) (U.smul_mem _ hc2.2.1)
    rcases HXG1Aux.pos_or_neg (cs := cs) hρ with hn | hn
    · exact (cnn hc1 hc2 hc12 hbas ⟨hρ, hρU, hn⟩ hρe).1
    · exfalso
      have hnr : -ρ ∈ roots cs := by
        have := HXG1Aux.refl_root (cs := cs) hρ hρ
        have h2 := formP_self (cs := cs) hρ
        have h3 : 2 * F26.CoxeterMatrix.geometricForm M ρ ρ = 2 := h2
        rw [h3, two_smul] at this
        rwa [show ρ - (ρ + ρ) = -ρ by abel] at this
      have hne : -ρ = (p + q * g) • c1 + (-q) • c2 := by
        rw [hρe]; ext k; simp only [Finsupp.neg_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring
      have := (cnn hc1 hc2 hc12 hbas ⟨hnr, U.neg_mem hρU, hn⟩ hne).2
      linarith
  have hbas' : ∀ γ, G1.IsBasic cs {γ | γ ∈ roots cs ∧ γ ∈ U} γ ↔ γ = b2 ∨ γ = b1 := fun γ => by
    rw [hbasic γ, or_comm]
  have hr1 := hrefl b1 b2 a a' hb1 hb2 hb12 hbasic hγe ha'pos h11 h12
  have hr2 := hrefl b2 b1 a' a hb2 hb1 (Ne.symm hb12) hbas' (by rw [hγe, add_comm]) hapos h22 h21
  -- the norm of γ
  have hnorm : E1.formP M γ γ = 2 := formP_self (cs := cs) hγr
  have hexp : E1.formP M γ γ = 2 * a ^ 2 + 2 * a' ^ 2 + 2 * a * a' * g := by
    rw [hγe, formP_left]
    simp only [HXC1kAux.fadd, HXC1kAux.fsmul, h11, h22, h12, h21]
    ring
  have hsq1 : 1 ≤ a ^ 2 := by nlinarith [mul_nonneg ha'pos.le hr2]
  have hsq2 : 1 ≤ a' ^ 2 := by nlinarith [mul_nonneg hapos.le hr1]
  have ha1 : 1 ≤ a := by nlinarith
  have ha'1 : 1 ≤ a' := by nlinarith
  have hh1 := ht_pos hb1.1 hb1.2.2
  have hh2 := ht_pos hb2.1 hb2.2.2
  have hγh : ∑ k, γ k = a * ∑ k, b1 k + a' * ∑ k, b2 k := by
    rw [hγe, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  rcases (hbasic β).1 hβ with hb | hb
  · rw [hb, hγh]; nlinarith [mul_le_mul_of_nonneg_right ha1 hh1.le, mul_pos ha'pos hh2]
  · rw [hb, hγh]; nlinarith [mul_le_mul_of_nonneg_right ha'1 hh2.le, mul_pos hapos hh1]

end HXC1hAux

theorem C1h.unitProof_C1h : C1h.UNIT_C1h := by
  intro B W _ M _ _ cs χ e N S hN hne
  have hfin : (N ∩ G3.PhiS χ e S).Finite := by
    refine (HXG5Aux.roots_fin cs).subset ?_
    intro β hβ
    exact hβ.2.1
  obtain ⟨γ, hγ, hmin⟩ := Set.exists_min_image _ (fun v : B →₀ ℝ => ∑ i, v i) hfin hne
  refine ⟨γ, hγ, fun Ψ hP hS hNB => ?_⟩
  obtain ⟨β, hβB, hβN⟩ := hN.2 Ψ γ hP hγ.1 hNB
  have h1 := hmin β ⟨hβN, hS hβB.1⟩
  have h2 := HXC1hAux.plane_ht Ψ hP γ hNB β hβB
  linarith

theorem C1.unitProof_C1 : C1.UNIT_C1 := by
  exact C1W.unitProof_C1W C1h.unitProof_C1h
