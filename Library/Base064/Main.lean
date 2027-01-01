/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base064.Basic
public import Library.Base064.Xv
public import Library.Base064.Plane
public import Library.Base064.PlaneRoots
public import Library.Base064.SimplePlane
public import Library.Base064.RefOrbit
public import Library.Base064.TwPair
public import Library.Base064.PerpRoot

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F64

open F1 F16 F18 F39 F59

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section CORE1

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- for every finite Coxeter system and every
bicolouring, `v ↦ x_v` is linear ("linear since 1 - c is bijective"), and with `E(v, w) := B(x_v, w)`: -/
theorem xv_algebra [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ v w : B →₀ ℝ, F16.xv χ (v + w) = F16.xv χ v + F16.xv χ w) ∧
      (∀ (s : ℝ) (v : B →₀ ℝ), F16.xv χ (s • v) = s • F16.xv χ v) ∧
      (∀ v w : B →₀ ℝ, F16.CoxeterMatrix.geometricForm M (F16.xv χ v) w +
          F16.CoxeterMatrix.geometricForm M (F16.xv χ w) v = F16.CoxeterMatrix.geometricForm M v w) ∧
      ∀ v : B →₀ ℝ, F16.CoxeterMatrix.geometricForm M (F16.xv χ v) v = F16.CoxeterMatrix.geometricForm M v v / 2 := by
  exact F64.Xv.xv_algebra cs χ

end CORE1

theorem xv_theta (Q : CoxFactor) (θ : Equiv.Perm Q.B) (hθ : IsColDiag Q θ) :
    (∀ v : Q.B →₀ ℝ, F16.xv Q.chi (Finsupp.mapDomain θ v) = Finsupp.mapDomain θ (F16.xv Q.chi v)) ∧
      ∀ v : Q.B →₀ ℝ,
        F16.xv Q.chi (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod true) (Finsupp.mapDomain θ v)) =
          -F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false)
            (Finsupp.mapDomain θ (F16.xv Q.chi v)) := by
  exact F64.Xv.xv_theta Q θ hθ

open Classical in
/-- L a finite set of lines of a
2-dimensional real inner product space, closed under the reflections in its members, |L| >= 1.  Stmt: L is the orbit of one
line under the rotations by pi/|L|": `R` a finite nonempty set of nonzero vectors of an oriented Euclidean plane, closed under
the reflections `b ↦ b - (2 ⟪a, b⟫ / ⟪a, a⟫) a` in its members; `L` = its set of lines `ℝ a`, `q = |L|`.  Then `L` is the set of
the `q` lines `ℝ (rotation (k π / q) v)`, `k < q`, for one nonzero `v`. -/
theorem plane_lines {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
    (o : Orientation ℝ E (Fin 2)) (R : Finset E) (hR0 : ∀ a ∈ R, a ≠ 0)
    (hrefl : ∀ a ∈ R, ∀ b ∈ R, b - (2 * @inner ℝ E _ a b / @inner ℝ E _ a a) • a ∈ R) (hne : R.Nonempty) :
    ∃ v : E, v ≠ 0 ∧
      R.image (fun a => Submodule.span ℝ {a}) =
        (Finset.range (R.image (fun a => Submodule.span ℝ {a})).card).image fun k : ℕ =>
          Submodule.span ℝ {(o.rotation (Real.Angle.coe
            ((k : ℝ) * Real.pi / ((R.image (fun a => Submodule.span ℝ {a})).card : ℝ))) v)} := by
  exact F64.Plane.plane_lines o R hR0 hrefl hne

section CORE1b

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- "Let P be a 2-plane of V spanned by two roots and L(P) the set of
lines R beta, beta in Phi n P.  Then q := |L(P)| >= 2 and, for some angle a0, the lines of L(P) are exactly the lines at the
angles a0 + k pi/q (k = 0, .., q - 1) of the Euclidean plane (P, B).  Each line of L(P) carries exactly two roots, +-beta"
"the instance: for every finite `W` and two linearly independent roots `a`, `b`
there are a `B`-orthonormal basis `e₁, e₂` of `P = span {a, b}`, an angle `a₀` and `q ≥ 2` such that the roots in `P` are
exactly `±(cos (a₀ + k π / q) e₁ + sin (a₀ + k π / q) e₂)`, `k < q`. -/
theorem plane_lines_roots [Finite W] (cs : CoxeterSystem M W) (a b : B →₀ ℝ) (ha : a ∈ F16.roots cs)
    (hb : b ∈ F16.roots cs) (hab : LinearIndependent ℝ ![a, b]) :
    ∃ (e₁ e₂ : B →₀ ℝ) (a₀ : ℝ) (q : ℕ), 2 ≤ q ∧
      e₁ ∈ Submodule.span ℝ {a, b} ∧ e₂ ∈ Submodule.span ℝ {a, b} ∧
      F16.CoxeterMatrix.geometricForm M e₁ e₁ = 1 ∧ F16.CoxeterMatrix.geometricForm M e₂ e₂ = 1 ∧
      F16.CoxeterMatrix.geometricForm M e₁ e₂ = 0 ∧
      ∀ β : B →₀ ℝ, (β ∈ F16.roots cs ∧ β ∈ Submodule.span ℝ {a, b}) ↔
        ∃ k : ℕ, k < q ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
          β = s • (Real.cos (a₀ + k * Real.pi / q) • e₁ + Real.sin (a₀ + k * Real.pi / q) • e₂) := by
  exact F64.PlaneRoots.plane_lines_roots cs a b ha hb hab

/-- Q : CoxFactor, t :  Stmt (a)-(d)": `t` a node, `r` a positive root with `r_t = 0`, `P = span (α_t, r)`, `q = |L(P)|` (the number of
root lines of `P`), `m = -<r, α_t^v> = -2 B(r, α_t)`.  (a) every positive root of `P` is `x α_t + y r` with `x, y ≥ 0`;
(b) `q ≥ 2`, `B(α_t, r) = -cos (π / q)` (the angle is `π - π/q`), `s_t s_r` has order `q`, `m = 0 ↔ q = 2`, `m = 1 ↔ q = 3`;
(c) `q` even: a positive multiple of `2 r + m α_t` (of `r + s_t r`) is a positive root (on the line `⊥ α_t`); (d) `q` odd:
`m < 2` and `(2 - m)^(-1/2) (α_t + r)` is a positive root (on the bisector). "t a node, C a component
of S - t, r* a positive root with support in C"; `r_t = 0` is "support in S - t", one component as a root's support is
connected. -/
theorem simple_plane [Finite W] (cs : CoxeterSystem M W) (t : B) (r : B →₀ ℝ) (hr : r ∈ F16.positiveRoots cs)
    (hrt : r t = 0) :
    (∀ β ∈ F16.positiveRoots cs, β ∈ Submodule.span ℝ {F16.simpleRoot t, r} →
        ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ β = x • F16.simpleRoot t + y • r) ∧
      2 ≤ ((fun β => Submodule.span ℝ {β}) ''
          {β | β ∈ F16.roots cs ∧ β ∈ Submodule.span ℝ {F16.simpleRoot t, r}}).ncard ∧
      F16.CoxeterMatrix.geometricForm M (F16.simpleRoot t) r =
        -Real.cos (Real.pi / ((fun β => Submodule.span ℝ {β}) ''
          {β | β ∈ F16.roots cs ∧ β ∈ Submodule.span ℝ {F16.simpleRoot t, r}}).ncard) ∧
      orderOf (cs.simple t * F16.rootRefl cs r) = ((fun β => Submodule.span ℝ {β}) ''
          {β | β ∈ F16.roots cs ∧ β ∈ Submodule.span ℝ {F16.simpleRoot t, r}}).ncard ∧
      (-(2 * F16.CoxeterMatrix.geometricForm M r (F16.simpleRoot t)) = 0 ↔ ((fun β => Submodule.span ℝ {β}) ''
          {β | β ∈ F16.roots cs ∧ β ∈ Submodule.span ℝ {F16.simpleRoot t, r}}).ncard = 2) ∧
      (-(2 * F16.CoxeterMatrix.geometricForm M r (F16.simpleRoot t)) = 1 ↔ ((fun β => Submodule.span ℝ {β}) ''
          {β | β ∈ F16.roots cs ∧ β ∈ Submodule.span ℝ {F16.simpleRoot t, r}}).ncard = 3) ∧
      (Even ((fun β => Submodule.span ℝ {β}) ''
          {β | β ∈ F16.roots cs ∧ β ∈ Submodule.span ℝ {F16.simpleRoot t, r}}).ncard →
        ∃ β ∈ F16.positiveRoots cs, ∃ c : ℝ, 0 < c ∧
          β = c • ((2 : ℝ) • r + (-(2 * F16.CoxeterMatrix.geometricForm M r (F16.simpleRoot t))) • F16.simpleRoot t)) ∧
      (Odd ((fun β => Submodule.span ℝ {β}) ''
          {β | β ∈ F16.roots cs ∧ β ∈ Submodule.span ℝ {F16.simpleRoot t, r}}).ncard →
        -(2 * F16.CoxeterMatrix.geometricForm M r (F16.simpleRoot t)) < 2 ∧
          (Real.sqrt (2 - -(2 * F16.CoxeterMatrix.geometricForm M r (F16.simpleRoot t))))⁻¹ •
            (F16.simpleRoot t + r) ∈ F16.positiveRoots cs) := by
  exact F64.SimplePlane.simple_plane cs t r hr hrt

end CORE1b

/--  `F = S`, `t` white, `θ t = t`, `S - t` presented by `(cs', χ', e)`.
(i) every `(S, θ)`-B label `b`: `B(x_{-α_t}, x_b) = -b_t / 4` and `B(om_t, x_b) = b_t / 4`;
(iii) the lift: `x_{e γ'} = x'_{γ'} - B(x'_{γ'}, α_t) ω_t` for every `γ'` of `V_{S-t}` (`= x' - <x', α_t^v> om_t`); a B label
`b'` with `b'_t = 0` has `x_{b'} = x'_{b'}` in `V_{S-t}` and `s_t x_{b'} = x_{b'}`;
(iv), its part over proj's objects: `s_t x_{-α_t} = om_t`, and for such `b'` the orbit `W_{S-t} x_{b'}` lies in `V_{S-t}` and
contains a positive multiple of ONE `ω^P_j` (its dominant point). -/
theorem ref_orbit (Q : CoxFactor) (θ : Equiv.Perm Q.B) (hθ : IsColDiag Q θ) (hθ2 : θ * θ = 1)
    (ω : Q.B → Q.B →₀ ℝ) (hω : IsFundWt Q.M ω) (t : Q.B) (htw : Q.chi.colour t = false) (hθt : θ t = t)
    {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'} (cs' : CoxeterSystem M' W')
    (χ' : Bicolouring cs') (e : B' → Q.B) (he : Function.Injective e) (hrange : ∀ k, k ≠ t ↔ ∃ k', e k' = k)
    (hM : ∀ k l, M' k l = Q.M (e k) (e l)) (hc : ∀ k, χ'.colour k = Q.chi.colour (e k)) :
    (∀ b : Q.B →₀ ℝ, IsBLabel Q.cs Q.chi Refl.S θ b →
        F16.CoxeterMatrix.geometricForm Q.M (F16.xv Q.chi (-F16.simpleRoot t)) (F16.xv Q.chi b) = -(b t) / 4 ∧
          F16.CoxeterMatrix.geometricForm Q.M ((1 / 2 : ℝ) • ω t) (F16.xv Q.chi b) = b t / 4) ∧
      (∀ γ' : B' →₀ ℝ, F16.xv Q.chi (Finsupp.mapDomain e γ') =
          Finsupp.mapDomain e (F16.xv χ' γ') -
            F16.CoxeterMatrix.geometricForm Q.M (Finsupp.mapDomain e (F16.xv χ' γ')) (F16.simpleRoot t) • ω t) ∧
      (∀ b' : Q.B →₀ ℝ, IsBLabel Q.cs Q.chi Refl.S θ b' → b' t = 0 →
        ∃ b'' : B' →₀ ℝ, Finsupp.mapDomain e b'' = b' ∧
          F16.xv Q.chi b' = Finsupp.mapDomain e (F16.xv χ' b'') ∧
          F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple t) (F16.xv Q.chi b') = F16.xv Q.chi b') ∧
      F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple t) (F16.xv Q.chi (-F16.simpleRoot t)) =
        (1 / 2 : ℝ) • ω t ∧
      ∀ b' : Q.B →₀ ℝ, IsBLabel Q.cs Q.chi Refl.S θ b' → b' t = 0 →
        (∀ u ∈ F16.parabolic Q.cs ({t}ᶜ : Set Q.B),
          (F16.CoxeterSystem.geometricRepresentation Q.cs u (F16.xv Q.chi b')) t = 0) ∧
        ∃ u ∈ F16.parabolic Q.cs ({t}ᶜ : Set Q.B), ∃ j : Q.B, j ≠ t ∧ ∃ c : ℝ, 0 < c ∧
          F16.CoxeterSystem.geometricRepresentation Q.cs u (F16.xv Q.chi b') = c • omP Q.M ω t j := by
  exact F64.RefOrbit.ref_orbit Q θ hθ hθ2 ω hω t htw hθt cs' χ' e he hrange hM hc

/-- `F = S`, `θ` a
colour-preserving diagram involution, `t` white, `θ t = t`, `S - t` presented by `(cs', χ', e)` with `θ'`; "r* the tau_w^C theta-fixed positive root of the stretch of j
(not white simple, so c_w^C theta r* = r*)"; `r = e r'`, `X = x^C_{r*}`, `Y = c_w^C X`, `m = -<r*, α_t^v>`, `ρ = s_t r*`,
`d = R r*`.  (i) `c_b^C θ Y = -Y`, `c_C X = -θ Y`, `r* = X + θ Y`, `<X, α_t^v> = <Y, α_t^v> = -m/2`;
(iii) `x_{r*} = X + (m/2) om_t`; `x_ρ = X - (m/2) om_t + m α_t`; `x_d = -θ Y + (m/2) om_t`; `x_{S θ r*} = -θ Y - (m/2) om_t`;
`x_ρ - x_d = r* - m s_t om_t`. -/
theorem tw_wrong_pair (Q : CoxFactor) (θ : Equiv.Perm Q.B) (hθ : IsColDiag Q θ) (hθ2 : θ * θ = 1)
    (ω : Q.B → Q.B →₀ ℝ) (hω : IsFundWt Q.M ω) (t : Q.B) (htw : Q.chi.colour t = false) (hθt : θ t = t)
    {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'} (cs' : CoxeterSystem M' W')
    (χ' : Bicolouring cs') (e : B' → Q.B) (he : Function.Injective e) (hrange : ∀ k, k ≠ t ↔ ∃ k', e k' = k)
    (hM : ∀ k l, M' k l = Q.M (e k) (e l)) (hc : ∀ k, χ'.colour k = Q.chi.colour (e k))
    (θ' : Equiv.Perm B') (hθ' : ∀ k, e (θ' k) = θ (e k))
    (r' : B' →₀ ℝ) (hr' : r' ∈ F16.positiveRoots cs')
    (hfix : F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) (Finsupp.mapDomain θ' r') = r')
    (r X Y : Q.B →₀ ℝ) (hr : r = Finsupp.mapDomain e r') (hX : X = Finsupp.mapDomain e (F16.xv χ' r'))
    (hY : Y = Finsupp.mapDomain e (F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) (F16.xv χ' r')))
    (m : ℝ) (hm : m = -(2 * F16.CoxeterMatrix.geometricForm Q.M r (F16.simpleRoot t))) :
    F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod true)
        (Finsupp.mapDomain θ' (F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) (F16.xv χ' r'))) =
      -F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) (F16.xv χ' r') ∧
    F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod true * χ'.prod false) (F16.xv χ' r') =
      -Finsupp.mapDomain θ' (F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) (F16.xv χ' r')) ∧
    r = X + Finsupp.mapDomain θ Y ∧
    2 * F16.CoxeterMatrix.geometricForm Q.M X (F16.simpleRoot t) = -(m / 2) ∧
    2 * F16.CoxeterMatrix.geometricForm Q.M Y (F16.simpleRoot t) = -(m / 2) ∧
    F16.xv Q.chi r = X + (m / 2) • ((1 / 2 : ℝ) • ω t) ∧
    F16.xv Q.chi (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple t) r) =
      X - (m / 2) • ((1 / 2 : ℝ) • ω t) + m • F16.simpleRoot t ∧
    F16.xv Q.chi (F16.Rphi Q.chi r) = -Finsupp.mapDomain θ Y + (m / 2) • ((1 / 2 : ℝ) • ω t) ∧
    F16.xv Q.chi (Fp Q.chi Refl.S θ r) = -Finsupp.mapDomain θ Y - (m / 2) • ((1 / 2 : ℝ) • ω t) ∧
    F16.xv Q.chi (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple t) r) - F16.xv Q.chi (F16.Rphi Q.chi r) =
      r - m • F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple t) ((1 / 2 : ℝ) • ω t) := by
  exact F64.TwPair.tw_wrong_pair Q θ hθ hθ2 ω hω t htw hθt cs' χ' e he hrange hM hc θ' hθ' r' hr' hfix r X Y hr hX hY m hm

/-- `F = S` side, `θ` a
colour-preserving diagram involution, `t` white, `θ t = t`, `S - t` presented by `(cs', χ', e)` with `θ'`; `r'` a positive root of
the parabolic with `c_w^C θ r* = r*`, `r = e r'`, `X = x^C_{r*}`;  Then `β` is a positive root, a B label of the row `(SR, θ)`, and `x_β = l s_t X`.  (L's
hypothesis `Fp SR θ r = s_t r` is this kit's `c_w^C θ r* = r*` read in `W`: the model checks the two agree, PR-hyp-forms-agree.
-/
theorem perp_root (Q : CoxFactor) (θ : Equiv.Perm Q.B) (hθ : IsColDiag Q θ) (hθ2 : θ * θ = 1)
    (t : Q.B) (htw : Q.chi.colour t = false) (hθt : θ t = t)
    {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'} (cs' : CoxeterSystem M' W')
    (χ' : Bicolouring cs') (e : B' → Q.B) (he : Function.Injective e) (hrange : ∀ k, k ≠ t ↔ ∃ k', e k' = k)
    (hM : ∀ k l, M' k l = Q.M (e k) (e l)) (hc : ∀ k, χ'.colour k = Q.chi.colour (e k))
    (θ' : Equiv.Perm B') (hθ' : ∀ k, e (θ' k) = θ (e k))
    (r' : B' →₀ ℝ) (hr' : r' ∈ F16.positiveRoots cs')
    (hfix : F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) (Finsupp.mapDomain θ' r') = r')
    (k l : ℝ) (hl : 0 < l) (β : Q.B →₀ ℝ) (hβr : β ∈ F16.roots Q.cs)
    (hβ : β = k • F16.simpleRoot t + l • Finsupp.mapDomain e r')
    (hperp : F16.CoxeterMatrix.geometricForm Q.M β (F16.simpleRoot t) = 0) :
    β ∈ F16.positiveRoots Q.cs ∧ IsBLabel Q.cs Q.chi Refl.SR θ β ∧
      F16.xv Q.chi β = l • F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple t)
        (Finsupp.mapDomain e (F16.xv χ' r')) := by
  exact F64.PerpRoot.perp_root Q θ hθ hθ2 t htw hθt cs' χ' e he hrange hM hc θ' hθ' r' hr' hfix k l hl β hβr hβ hperp

end F64
