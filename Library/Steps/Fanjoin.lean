/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanind
public import Library.Steps.P4r21
public import Library.Steps.P4t23
public import Library.Steps.Fanplace
public import Library.Steps.X76v46
public import Library.Steps.Fanexw

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FANJOIN

open F1 F16 F74 FANPLACE

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Defs
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- `st` is the permutation `i ↦ i*` of the nodes: `w₀ α_i = -α_{i*}`. -/
def IsStar (cs : CoxeterSystem M W) (st : B → B) : Prop :=
  ∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)

/-- The vector `β(x) = c_0 d_x` of a place `x`. -/
noncomputable def bt (χ : Bicolouring cs) (x : ℤ × B) : B →₀ ℝ :=
  F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (dd χ x)

/-- The power `σ^m` of the shift `σ(t, i) = (t + h + 2, i*)`: as `i** = i`, the node is `i` for even `m` and `i*` for odd `m`. -/
noncomputable def shf (χ : Bicolouring cs) (st : B → B) (m : ℤ) (x : ℤ × B) : ℤ × B :=
  (x.1 + m * (χ.order + 2), if m % 2 = 0 then x.2 else st x.2)

/-- The number `m` with `x = σ^m x₀`, where `x₀` is the lift of the label of `x` with `0 ≤ t ≤ h + 1`. -/
noncomputable def num (χ : Bicolouring cs) (x : ℤ × B) : ℤ := x.1 / (χ.order + 2)

/-- The almost positive root of the label of the place `x`: `β(x₀)` for the lift `x₀` of the label of `x` with `0 ≤ t ≤ h + 1`. -/
noncomputable def lab (χ : Bicolouring cs) (st : B → B) (x : ℤ × B) : B →₀ ℝ := bt χ (shf χ st (-num χ x) x)

/-- The class `[x; y]` as a pair (almost positive root, vector). As `[σ x; -y] = [x; y]`, the class of `(x, y)` with `x = σ^m x₀` is that of
`(x₀, (-1)^m y)`, and this is the pair `(β(x₀), (-1)^m y)`. -/
noncomputable def cl (χ : Bicolouring cs) (st : B → B) (x : ℤ × B) (y : B →₀ ℝ) : CPFVtx B := ⟨lab χ st x, ((-1 : ℝ) ^ num χ x) • y⟩

/-- The linear map `λ` with `α_i ↦ -ω_i` for `i ∈ I_0` and `α_j ↦ ω_j` for `j ∈ I_1` (`(1/2) • ω i` is the printed weight `ω_i`). -/
noncomputable def lamb (χ : Bicolouring cs) (ω : B → B →₀ ℝ) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) :=
  Finsupp.linearCombination ℝ fun i => if χ.colour i = false then -((1 / 2 : ℝ) • ω i) else (1 / 2 : ℝ) • ω i

/-- `p` is the position on the almost positive roots: `p(-α_i) = 0` for `i ∈ I_0`, `p(-α_j) = h + 1` for `j ∈ I_1`, and `p(b) = s` for
`b = c_1 c_0 c_1 ⋯ α_i` with `s - 1` factors, `1 ≤ s ≤ h`, `i ∈ I_s`. -/
def IsPosition (χ : Bicolouring cs) (p : (B →₀ ℝ) → ℤ) : Prop :=
  (∀ i, χ.colour i = false → p (-simpleRoot i) = 0) ∧ (∀ j, χ.colour j = true → p (-simpleRoot j) = χ.order + 1) ∧
    ∀ s : ℕ, 1 ≤ s → s ≤ χ.order → ∀ i, χ.colour i = decide (s % 2 = 1) →
      p (F16.CoxeterSystem.geometricRepresentation cs (F7.altProd (χ.prod true) (χ.prod false) (s - 1)) (simpleRoot i)) = s

/-- `C` is the compatibility relation of Fomin and Zelevinsky for two different almost positive roots: -/
def IsFZ [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : (B →₀ ℝ) → (B →₀ ℝ) → Prop) : Prop :=
  (∀ e : Bool, ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, a ≠ b → (C (F49.tauC χ e a) (F49.tauC χ e b) ↔ C a b)) ∧
    ∀ i, ∀ b ∈ aPos cs, b ≠ -simpleRoot i → (C (-simpleRoot i) b ↔ b i = 0)

/-- The vector `ζ^m y` of `V ⊕ iV` for a real vector `y`, `ζ = exp(iπ/(h+2))`. -/
noncomputable def zy (χ : Bicolouring cs) (m : ℤ) (y : B →₀ ℝ) : (B →₀ ℝ) × (B →₀ ℝ) := FANREAL.zpw χ m (y, 0)

end Defs

/-- The notation that Theorem C and Example 6.5 use, for places and classes.
(1) `[x; y]` is well defined: for a place `x` with `0 ≤ t_x ≤ h + 1` it is the pair `(β(x), y)`, and `[σ x; -y] = [x; y]`.
(2) The vertices of `CPF(W)` are the pairs `(b, y)` with an almost positive root `b` and `y ∈ W λ_b`; its faces are the sets `{(b, g λ_b) : b ∈ f}` for `g ∈ W`
and the sets `f` of pairwise compatible almost positive roots (`gammaC χ`), so the facets belong to the clusters; and the vertices are the classes `[x; y]`
with `y ∈ W l_x`.
(3) The vectors `ρ_1(v)` and `ρ_2(v)` are `ζ^(p(b)) y` and `ζ^(p(b)+1) y` for `v = (b, y)` with the position `p`; for `v = [x; y]` they are `ζ^(t_x) y` and
`ζ^(t_x+1) y`.
(4) The maps `R`, `S_1`, `S_2` of the library (`Rx`, `Sx`, `SRx`) are the printed maps: `R[x; y] = [x⁺; y]`, `S_1[(t,i); y] = [(-t,i); y]`,
`S_2[(t,i); y] = [(-t-2,i); y]`; they map vertices to vertices; `ζ² ρ_ν(v) = ρ_ν(R v)`, `conj ρ_ν(v) = ρ_ν(S_ν v)`, and `S_2 = R⁻¹ S_1`;
and `ρ_ν(S_ν(w v)) = w conj(ρ_ν(v))` for each `w` in `W` (`Tmap χ F w` is `F ∘ w`, and `sigmaW cs w` is `z ↦ w (conj z)`).

Source: part (2) of Lemma 5.1 and the formulas of Remark 5.15 of "Cluster parking functions and the doubled cluster
fan" (Lemma 2.8 of "Convex polytopes and cluster stability spaces from doubled cluster fans"), for m = 1.

Hand proof: (1) The shift by h + 2 changes the sign of the vector of a lift and adds one full turn to its number. (2)
The vector of a vertex over the root b is g c_0 lambda_b up to the choice of g; so vertices and faces can be written
with lambda_b after g is replaced by g c_0. A face is then a compatible family of roots with one element g, and by
Lemma 2.4 it lifts to a compatible family of places. (3) The ray of a vertex has the angle k pi/(h + 2), where k is
the position of its root; since zeta^(h+2) = -1, the ray does not depend on the lift. (4) For R, S_1 and S_2 both
sides of each formula are vertices with the same vector in the same copy, because zeta^2 times the ray of v is the ray
of R v and the conjugate of the ray of v is the ray of S v. Different vertices of one copy have different rays, so the
two sides are equal. The relation S_1 = R S_2 is checked on a vertex.

Fidelity: Only m = 1 is here. Parts (1) and (3) of Lemma 5.1, the formula for S_2 in the other coordinates and the
comparison with the literature in the remark are not stated here. -/
def NOTATION : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ st : B → B, IsStar cs st → ∀ k, IsDecoration cs χ k →
      (∀ x, Pl χ x → ∀ y, (0 ≤ x.1 → x.1 ≤ χ.order + 1 → cl χ st x y = ⟨bt χ x, y⟩) ∧ cl χ st (x.1 + χ.order + 2, st x.2) (-y) = cl χ st x y) ∧
      ((∀ v : CPFVtx B, v ∈ verts (cpf cs χ) ↔ v.root ∈ aPos cs ∧ ∃ g : W, v.pt = F16.CoxeterSystem.geometricRepresentation cs g (lamb χ ω v.root)) ∧
        (∀ s : Finset (CPFVtx B), s ∈ cpf cs χ ↔ ∃ f ∈ gammaC χ, ∃ g : W,
          (s : Set (CPFVtx B)) = (fun b => ⟨b, F16.CoxeterSystem.geometricRepresentation cs g (lamb χ ω b)⟩) '' (f : Set (B →₀ ℝ))) ∧
        ∀ v : CPFVtx B, v ∈ verts (cpf cs χ) ↔
          ∃ x, Pl χ x ∧ ∃ g : W, v = cl χ st x (F16.CoxeterSystem.geometricRepresentation cs g (ll χ ω x))) ∧
      ((∀ p, IsPosition χ p → ∀ v ∈ verts (cpf cs χ), xiRay χ k ⟨false, v⟩ = zy χ (p v.root) v.pt ∧ xiRay χ k ⟨true, v⟩ = zy χ (p v.root + 1) v.pt) ∧
        ∀ x, Pl χ x → ∀ y, xiRay χ k ⟨false, cl χ st x y⟩ = zy χ x.1 y ∧ xiRay χ k ⟨true, cl χ st x y⟩ = zy χ (x.1 + 1) y) ∧
      (∀ x, Pl χ x → ∀ (g : W) (y : B →₀ ℝ), y = F16.CoxeterSystem.geometricRepresentation cs g (ll χ ω x) →
        Rx χ (cl χ st x y) = cl χ st (x.1 + 2, x.2) y ∧ Sx χ (cl χ st x y) = cl χ st (-x.1, x.2) y ∧ SRx χ (cl χ st x y) = cl χ st (-x.1 - 2, x.2) y) ∧
      ∀ v ∈ verts (cpf cs χ), Rx χ v ∈ verts (cpf cs χ) ∧ Sx χ v ∈ verts (cpf cs χ) ∧ SRx χ v ∈ verts (cpf cs χ) ∧
        (∀ b, xiRay χ k ⟨b, Rx χ v⟩ = FANREAL.zpw χ 2 (xiRay χ k ⟨b, v⟩)) ∧
        xiRay χ k ⟨false, Sx χ v⟩ = FANZETA.conj (xiRay χ k ⟨false, v⟩) ∧ xiRay χ k ⟨true, SRx χ v⟩ = FANZETA.conj (xiRay χ k ⟨true, v⟩) ∧
        Rx χ (SRx χ v) = Sx χ v ∧
        ∀ (w : W) (b : Bool), xiRay χ k ⟨b, Tmap χ (if b then Refl.SR else Refl.S) w v⟩ = sigmaW cs w (xiRay χ k ⟨b, v⟩)

/-- **Theorem C**, whole. `d = dim ker(w² - 1)`.
(1) There is a complete simplicial fan `Φ` in a real space `E` of dimension `d` whose set of rays is the disjoint union of `P₁` and `P₂`, and the subcomplex
induced on `P_ν` is isomorphic to the orbit complex of `S_ν ∘ w`.
(2) `H~_i(K_1; ℤ) ≅ H~^(d-2-i)(K_2; ℤ)` for all `i`.
(3) Both orbit complexes are pure and Cohen-Macaulay over `ℤ`, and the sum of their dimensions is `d - 2`.

Source: Theorem C and Corollary 7.10 of "Cluster parking functions and the doubled cluster fan", for the products S_1
w and S_2 w. The duality in Example 13.6 is a case of it; the table of numbers in that example is not stated here.

Hand proof: Let T be the real linear map z -> w conj(z) of V + iV. It maps the doubled cluster fan to itself, and it
acts on the vertices of the copy 1 as S_1 w and on those of the copy 2 as S_2 w. Apply the result on groups of
symmetries (Proposition 7.2) with no flat condition and with the one map T. The orbits of rays that are faces are the
rays of a complete simplicial fan in the fixed space of T. Write z = p + i q; then T z = z says w p = p and w q = -q,
so the dimension of the fixed space is dim ker(w^2 - 1) = d. An orbit has all its rays in one copy, so the rays fall
into two classes, and the subcomplex on the class of the copy nu is the image of K_nu = Orb(S_nu w) under O -> (nu,
O), hence isomorphic to it. The two classes are complementary sets of vertices of a simplicial sphere of dimension d -
1, so Alexander duality gives H~_i(K_1) = H~^(d-2-i)(K_2). A theorem of this library for one reflection and one
element of W says that each of the two complexes is pure and shellable, so it is Cohen-Macaulay, and gives its
dimension. A separate theorem gives the sum of the two dimensions, dim ker(w^2 - 1) - 2.

Fidelity: The two complexes, the duality, the Cohen-Macaulay property and the dimension formula are those of Theorem
C. W is given by a Coxeter system with irreducible diagram and any two-colouring; V + iV is the space of pairs of real
vectors, and the fan lies in a real subspace of it. Homology is reduced, the coefficients are the integers, and the
isomorphism is stated for each integer i. Corollary 7.10 has all products R^k S_1 w; here only S_1 w and S_2 w occur.
For part (3) the route differs from the print: Theorem 7.8 shows that all maximal cones have the same number of rays
of each copy, and then uses Lemma 7.6; here the complexes are shellable. -/
def THMC : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (w : W) (d : ℕ), d = Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w ^ 2 - 1)) →
      (∃ (ι : Type) (_ : LinearOrder ι) (E : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (r : ι → (B →₀ ℝ) × (B →₀ ℝ)) (Φ : Finset (Finset ι)) (P₁ P₂ : Finset ι),
        Module.finrank ℝ E = d ∧ IsCompleteFan E r Φ ∧ Disjoint P₁ P₂ ∧ P₁ ∪ P₂ = verts Φ ∧
        SimpIso (induced Φ P₁) (Kfw cs χ Refl.S w) ∧ SimpIso (induced Φ P₂) (Kfw cs χ Refl.SR w)) ∧
      (∀ i : ℤ, Nonempty (homology (Kfw cs χ Refl.S w) i ≃ₗ[ℤ] cohomology (Kfw cs χ Refl.SR w) ((d : ℤ) - 2 - i))) ∧
      (IsPure (Kfw cs χ Refl.S w) ∧ IsCM (Kfw cs χ Refl.S w)) ∧ (IsPure (Kfw cs χ Refl.SR w) ∧ IsCM (Kfw cs χ Refl.SR w)) ∧
      dim (Kfw cs χ Refl.S w) + dim (Kfw cs χ Refl.SR w) = (d : ℤ) - 2

/-- **Lemma 2.4**, whole.
(1) `β` is a bijection from the places with `0 ≤ t_x ≤ h + 1` onto the almost positive roots.
(2) The position is well defined, and `t_x` is the position of `β(x)`.
(3) `l_x = λ_{β(x)}`.
(4) Compatibility. Let `x` and `y` be lifts of two labels with `0 ≤ t_x - t_y ≤ h + 1` and `x ≠ y` (so the labels are different). The labels are compatible,
that is `⟨d_y, l_x⟩ = 0`, if and only if their almost positive roots are compatible in the sense of Fomin and Zelevinsky (in both orders). Such a relation
exists: `Compat χ`, the relation in the definition of `CPF(W)`.
(5) The map `x ↦ x⁺` on the labels goes to the product `τ_1 τ_0`.

Source: Lemmas 2.4 and 2.7 of "Cluster parking functions and the doubled cluster fan" (Lemmas 2.5 and 2.7 of "Convex
polytopes and cluster stability spaces from doubled cluster fans"), for m = 1.

Hand proof: (1) The lifts of the root beta are the places of the map beta(t, i), which starts with -alpha_i and is
moved by the factors c_0 and c_1 alternately. The library shows that this map is a bijection from the places in the
window onto the almost positive roots, and that t = h + 1 gives -alpha_(i*). A position function has the value t at
beta(t, i) by its rules, so it is unique; the level function of the library is one. (3) The vector of a lift in the
window is the vector lambda of its root; this is the window formula. (4) The pairing of two lifts and the
compatibility degree do not change under the common shift by h + 2 with the sign, so move y into the window. If x is
in the window too, use the formula of the window. If not, replace x by its shift before y and use the antisymmetry
<d_y, l_x> = -<d_x, l_y> for the shifted pair. A relation that is invariant under tau_0 and tau_1 and is "coefficient
0" for a negative simple root is unique, because a power of the rotation tau_1 tau_0 moves each root to a negative
simple root. Its existence and symmetry are proved in the library. (5) For a time in the first part of the window the
formula is the window formula; for the last two times use the shift.

Fidelity: Only m = 1 is here, and the second part of Lemma 2.7 is not here. The compatibility relation is described by
its invariance under tau_0 and tau_1 and by the coefficient rule for different roots. Roots have length 1, so the
fundamental weights of the library are twice the printed ones. -/
def LEM24 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ st : B → B, IsStar cs st →
      Set.BijOn (bt χ) {x | Pl χ x ∧ 0 ≤ x.1 ∧ x.1 ≤ χ.order + 1} (aPos cs) ∧
      ((∃ p, IsPosition χ p) ∧ ∀ p, IsPosition χ p → ∀ x, Pl χ x → 0 ≤ x.1 → x.1 ≤ χ.order + 1 → p (bt χ x) = x.1) ∧
      (∀ x, Pl χ x → 0 ≤ x.1 → x.1 ≤ χ.order + 1 → ll χ ω x = lamb χ ω (bt χ x)) ∧
      ((∀ C, IsFZ cs χ C → ∀ x y, Pl χ x → Pl χ y → x ≠ y → 0 ≤ x.1 - y.1 → x.1 - y.1 ≤ χ.order + 1 →
          (C (lab χ st x) (lab χ st y) ↔ ip M (dd χ y) (ll χ ω x) = 0) ∧ (C (lab χ st y) (lab χ st x) ↔ ip M (dd χ y) (ll χ ω x) = 0)) ∧
        IsFZ cs χ (Compat χ)) ∧
      ∀ x, Pl χ x → lab χ st (x.1 + 2, x.2) = F49.tauC χ true (F49.tauC χ false (lab χ st x))

/-- **Example 6.5**, whole (`w = 1`;
(1) The fixed space of `z ↦ conj z` is `V`.
(2) The cones of the doubled cluster fan in `V` form the Coxeter fan (the cones `chamberFace cs ω g J` spanned by the `g ω_i`, `i ∈ J`), they cover `V`, and this
is the fixed fan (the fan of the orbit complex of `z ↦ conj z` on the doubled fan, with the sums of the rays of the atoms).
(3) The rays of the Coxeter fan are spanned by the vectors `g ω_i`.
(4) For `i ∈ I_0` the class `[(0,i); g ω_i]` is a vertex of `CPF(W)`, it is a ray of the first copy, and `ρ_1([(0,i); g ω_i]) = g ω_i`.
(5) For `i ∈ I_1` the class `[(-1,i); g ω_i]` is a vertex of `CPF(W)`, it is a ray of the second copy, and `ρ_2([(-1,i); g ω_i]) = g ω_i`.
(6) The orbit complex of `S_1` (`b = false`) and of `S_2` (`b = true`) is the subcomplex of the Coxeter complex of the types `I_0` (`I_1`): the map that sends a
face `A` to the cone of the vectors `∑_{v ∈ O} ρ_ν(v)`, `O ∈ A`, is a bijection onto the faces of the Coxeter fan with types in the class, and it keeps
and reflects inclusion.

Source: Example 7.5 of "Cluster parking functions and the doubled cluster fan", all sentences except the one on the
Springer number and the Euler characteristic. The general statement contains the cube picture of Example 13.6; the
counts there are not stated here.

Hand proof: Take w = 1. The point z = p + i q is fixed by conjugation if and only if q = 0, so the fixed space is V.
The cones of the doubled fan that lie in V are the cones of the Coxeter fan (Corollary 5.13 for the exponent 0). An
invariant face of the fan for conjugation has only fixed vertices, so its cone is in V; so the fan of the fixed points
is the Coxeter fan. It is complete, since the fan of the fixed points is complete. A ray of it is spanned by w omega_i
for one node i, and the vertex is in the copy that belongs to the colour of i: at the place (0, i) or (-1, i) the
vector lies in the orbit of omega_i, and its ray is this vector itself. So each of the two orbit complexes is the part
of the Coxeter complex on the vertices with types of one colour, and the bijection keeps inclusion.

Fidelity: The type-selected subcomplex is stated as an inclusion-preserving bijection from the orbit complex onto the
cones of the Coxeter fan with types of one colour. The fundamental weights of the library are twice the printed ones,
which does not change a cone. -/
def EX65 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ st : B → B, IsStar cs st → ∀ k, IsDecoration cs χ k →
      {z | FANZETA.conj z = z} = FANREAL.realPart B ∧
      ({K | K ∈ FANZETA.cones cs χ ω k ∧ K ⊆ FANREAL.realPart B} = {K | ∃ (g : W) (J : Finset B), K = FANREAL.chamberFace cs ω g J} ∧
        (∀ z ∈ FANREAL.realPart B, ∃ (g : W) (J : Finset B), z ∈ FANREAL.chamberFace cs ω g J) ∧
        {K | ∃ A ∈ orbitC (Xi cs χ ω k) (xiT χ 1), K = coneOf (orbitSum (xiRay χ k)) A} = {K | ∃ (g : W) (J : Finset B), K = FANREAL.chamberFace cs ω g J}) ∧
      {K | ∃ v, {v} ∈ Xi cs χ ω k ∧ K = coneOf (xiRay χ k) {v} ∧ K ⊆ FANREAL.realPart B} =
        {K | ∃ (g : W) (i : B), K = {z | ∃ t : ℝ, 0 ≤ t ∧ z = t • (F16.CoxeterSystem.geometricRepresentation cs g ((1 / 2 : ℝ) • ω i), 0)}} ∧
      (∀ (g : W) (i : B), χ.colour i = false →
        cl χ st (0, i) (F16.CoxeterSystem.geometricRepresentation cs g ((1 / 2 : ℝ) • ω i)) ∈ verts (cpf cs χ) ∧
        {⟨false, cl χ st (0, i) (F16.CoxeterSystem.geometricRepresentation cs g ((1 / 2 : ℝ) • ω i))⟩} ∈ Xi cs χ ω k ∧
        xiRay χ k ⟨false, cl χ st (0, i) (F16.CoxeterSystem.geometricRepresentation cs g ((1 / 2 : ℝ) • ω i))⟩ =
          (F16.CoxeterSystem.geometricRepresentation cs g ((1 / 2 : ℝ) • ω i), 0)) ∧
      (∀ (g : W) (i : B), χ.colour i = true →
        cl χ st (-1, i) (F16.CoxeterSystem.geometricRepresentation cs g ((1 / 2 : ℝ) • ω i)) ∈ verts (cpf cs χ) ∧
        {⟨true, cl χ st (-1, i) (F16.CoxeterSystem.geometricRepresentation cs g ((1 / 2 : ℝ) • ω i))⟩} ∈ Xi cs χ ω k ∧
        xiRay χ k ⟨true, cl χ st (-1, i) (F16.CoxeterSystem.geometricRepresentation cs g ((1 / 2 : ℝ) • ω i))⟩ =
          (F16.CoxeterSystem.geometricRepresentation cs g ((1 / 2 : ℝ) • ω i), 0)) ∧
      ∀ b : Bool,
        Set.BijOn (fun A => coneOf (fun O : AtomOf (CPFVtx B) => ∑ v ∈ O.val, xiRay χ k ⟨b, v⟩) A)
          (Kfw cs χ (if b then Refl.SR else Refl.S) 1 : Set (Finset (AtomOf (CPFVtx B))))
          {K | ∃ (g : W) (J : Finset B), (∀ i ∈ J, χ.colour i = b) ∧ K = FANREAL.chamberFace cs ω g J} ∧
        ∀ A ∈ Kfw cs χ (if b then Refl.SR else Refl.S) 1, ∀ A' ∈ Kfw cs χ (if b then Refl.SR else Refl.S) 1,
          (A ⊆ A' ↔ coneOf (fun O : AtomOf (CPFVtx B) => ∑ v ∈ O.val, xiRay χ k ⟨b, v⟩) A ⊆
            coneOf (fun O : AtomOf (CPFVtx B) => ∑ v ∈ O.val, xiRay χ k ⟨b, v⟩) A')

def UNIT_FANJOIN : Prop := NOTATION ∧ THMC ∧ LEM24 ∧ EX65

end FANJOIN

namespace FANJOIN

open F1 F16 F74 FANPLACE

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

set_option linter.unusedSectionVars false

/-- the cone of a face that is moved by an embedding of the vertices -/
theorem cone_map {U : Type} [AddCommGroup U] [Module ℝ U] {ι κ : Type} [LinearOrder ι] [LinearOrder κ] (r : ι → U) (e : κ ↪ ι) (A : Finset κ) :
    coneOf r (A.map e) = coneOf (fun x => r (e x)) A := by
  rw [Finset.map_eq_image, FANREAL.cone_image (ρ := r) e e.injective A (fun x => r (e x)) (fun _ => 1) (fun _ => one_pos) (fun _ => (one_smul _ _).symm)]
  rfl

section Places
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

variable (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {st : B → B} (hst : IsStar cs st)

/-- the shift -/
noncomputable def T (χ : Bicolouring cs) (st : B → B) (x : ℤ × B) : ℤ × B := (x.1 + χ.order + 2, st x.2)

include hst in
theorem stst (i : B) : st (st i) = i := st_inv cs hst i

include hM hst in
theorem pl_T {x : ℤ × B} (hx : Pl χ x) : Pl χ (T cs χ st x) := by
  have := pl_2 cs χ (pl_h cs χ hM hst (t := x.1) (i := x.2) hx)
  exact this

theorem shf_zero (x : ℤ × B) : shf χ st 0 x = x := by unfold shf; simp

include hst in
theorem shf_succ (m : ℤ) (x : ℤ × B) : shf χ st (m + 1) x = T cs χ st (shf χ st m x) := by
  unfold shf T
  refine Prod.ext (by simp only; ring) ?_
  simp only
  by_cases h : m % 2 = 0
  · rw [ite_eq_left h, ite_eq_right (by omega)]
  · rw [ite_eq_right h, ite_eq_left (by omega), stst cs hst]

include hst in
theorem shf_add (m n : ℤ) (x : ℤ × B) : shf χ st m (shf χ st n x) = shf χ st (m + n) x := by
  unfold shf
  refine Prod.ext (by simp only; ring) ?_
  simp only
  by_cases h : m % 2 = 0 <;> by_cases h' : n % 2 = 0
  · rw [ite_eq_left h, ite_eq_left h', ite_eq_left (by omega)]
  · rw [ite_eq_left h, ite_eq_right h', ite_eq_right (by omega)]
  · rw [ite_eq_right h, ite_eq_left h', ite_eq_right (by omega)]
  · rw [ite_eq_right h, ite_eq_right h', ite_eq_left (by omega), stst cs hst]

include hM hst in
theorem pl_shf {x : ℤ × B} (hx : Pl χ x) (m : ℤ) : Pl χ (shf χ st m x) := by
  unfold shf Pl at *
  by_cases h : m % 2 = 0
  · rw [ite_eq_left h]
    obtain ⟨q, rfl⟩ := Int.dvd_of_emod_eq_zero h
    simp only at hx ⊢
    rw [hx]; congr 1
    have : (x.1 + 2 * q * ((χ.order : ℤ) + 2)) % 2 = x.1 % 2 := by
      rw [show x.1 + 2 * q * ((χ.order : ℤ) + 2) = x.1 + 2 * (q * ((χ.order : ℤ) + 2)) by ring, Int.add_mul_emod_self_left]
    rw [this]
  · rw [ite_eq_right h]
    have h1 : χ.colour (st x.2) = decide ((x.1 + χ.order + 2) % 2 = 1) := pl_T cs χ hM hst hx
    simp only
    rw [h1]; congr 1
    obtain ⟨q, hq⟩ : ∃ q, m = 2 * q + 1 := ⟨m / 2, by omega⟩
    have : (x.1 + m * ((χ.order : ℤ) + 2)) % 2 = (x.1 + χ.order + 2) % 2 := by
      rw [hq, show x.1 + (2 * q + 1) * ((χ.order : ℤ) + 2) = x.1 + χ.order + 2 + 2 * (q * ((χ.order : ℤ) + 2)) by ring, Int.add_mul_emod_self_left]
    rw [this]

include hM hst in
/-- a function that the shift keeps is kept by all powers of the shift -/
theorem shf_ind {α : Type} (f : ℤ × B → α) (hf : ∀ x, Pl χ x → f (T cs χ st x) = f x) {x : ℤ × B} (hx : Pl χ x) (m : ℤ) : f (shf χ st m x) = f x := by
  induction m using Int.induction_on with
  | zero => rw [shf_zero]
  | succ n ih => rw [shf_succ cs χ hst, hf _ (pl_shf cs χ hM hst hx _), ih]
  | pred n ih =>
    rw [← ih, ← hf _ (pl_shf cs χ hM hst hx _), ← shf_succ cs χ hst]
    congr 2; ring

theorem L_pos : (0 : ℤ) < (χ.order : ℤ) + 2 := by omega

theorem rep_time (x : ℤ × B) : (shf χ st (-num χ x) x).1 = x.1 % (χ.order + 2) := by
  unfold shf num
  simp only
  have := Int.emod_add_mul_ediv x.1 ((χ.order : ℤ) + 2)
  linarith [mul_comm ((χ.order : ℤ) + 2) (x.1 / ((χ.order : ℤ) + 2))]

theorem rep_range (x : ℤ × B) : 0 ≤ (shf χ st (-num χ x) x).1 ∧ (shf χ st (-num χ x) x).1 ≤ χ.order + 1 := by
  rw [rep_time]
  have h1 := Int.emod_nonneg x.1 (L_pos cs χ).ne'
  have h2 := Int.emod_lt_of_pos x.1 (L_pos cs χ)
  omega

theorem num_window {x : ℤ × B} (h0 : 0 ≤ x.1) (h1 : x.1 ≤ χ.order + 1) : num χ x = 0 := Int.ediv_eq_zero_of_lt h0 (by omega)

theorem num_T (x : ℤ × B) : num χ (T cs χ st x) = num χ x + 1 := by
  unfold num T
  simp only
  rw [show x.1 + (χ.order : ℤ) + 2 = x.1 + 1 * ((χ.order : ℤ) + 2) by ring, Int.add_mul_ediv_right _ _ (L_pos cs χ).ne']

theorem lab_window {x : ℤ × B} (h0 : 0 ≤ x.1) (h1 : x.1 ≤ χ.order + 1) : lab χ st x = bt χ x := by
  unfold lab; rw [num_window cs χ h0 h1, neg_zero, shf_zero]

include hst in
theorem lab_T (x : ℤ × B) : lab χ st (T cs χ st x) = lab χ st x := by
  unfold lab
  rw [num_T, show T cs χ st x = shf χ st 1 x by rw [← zero_add (1 : ℤ), shf_succ cs χ hst, shf_zero], shf_add cs χ hst]
  congr 2; ring

include hM hst in
theorem lab_shf {x : ℤ × B} (hx : Pl χ x) (m : ℤ) : lab χ st (shf χ st m x) = lab χ st x := shf_ind cs χ hM hst _ (fun _ _ => lab_T cs χ hst _) hx m

include hst in
theorem cl_T (x : ℤ × B) (y : B →₀ ℝ) : cl χ st (T cs χ st x) (-y) = cl χ st x y := by
  unfold cl
  rw [lab_T cs χ hst, num_T, zpow_add_one₀ (by norm_num), mul_neg_one, neg_smul_neg]

theorem cl_window {x : ℤ × B} (h0 : 0 ≤ x.1) (h1 : x.1 ≤ χ.order + 1) (y : B →₀ ℝ) : cl χ st x y = ⟨bt χ x, y⟩ := by
  unfold cl; rw [lab_window cs χ h0 h1, num_window cs χ h0 h1, zpow_zero, one_smul]

theorem lamb_simple (i : B) : lamb χ ω (simpleRoot i) = if χ.colour i = false then -((1 / 2 : ℝ) • ω i) else (1 / 2 : ℝ) • ω i := by
  unfold lamb simpleRoot; rw [Finsupp.linearCombination_single, one_smul]

include hM hω in
theorem lam_bt {x : ℤ × B} (hx : Pl χ x) : ll χ ω x = lamb χ ω (bt χ x) := lam_l cs χ hM hω hx _ (lamb_simple cs χ)

theorem bt_rt (x : ℤ × B) : bt χ x = SGINST.rt cs χ x.1 x.2 := by unfold bt; rw [dd_rt, c0c0]

theorem bt_zero {i : B} (h : χ.colour i = false) : bt χ (0, i) = -simpleRoot i := by
  unfold bt dd
  rw [Fs_zero, F16.Glue.geometricRepresentation_one_apply]
  exact HXT190.colour_prod_simple cs χ h

theorem bt_one (i : B) : bt χ (1, i) = simpleRoot i := by
  unfold bt dd
  rw [show (1 : ℤ) = 0 + 1 by norm_num, Fs_succ, Fs_zero, one_mul]
  exact c0c0 cs χ _

include hM hst in
theorem bt_top (i : B) : bt χ ((χ.order : ℤ) + 1, i) = -simpleRoot (st i) := by
  have h := dd_h cs χ hM hst (1, st i)
  rw [stst cs hst, show ((1 : ℤ), st i).1 + (χ.order : ℤ) = χ.order + 1 by simp only; ring] at h
  unfold bt
  rw [h, map_neg]
  exact congrArg Neg.neg (bt_one cs χ (st i))

theorem alt_right {G : Type*} [Monoid G] : ∀ (n : ℕ) (x y : G), F7.altProd x y (n + 1) = F7.altProd x y n * (if n % 2 = 0 then x else y)
  | 0, x, y => by simp [F7.altProd]
  | n + 1, x, y => by
    rw [show F7.altProd x y (n + 1 + 1) = x * F7.altProd y x (n + 1) from rfl, alt_right n y x, ← mul_assoc]
    change F7.altProd x y (n + 1) * _ = _
    congr 1
    by_cases h : n % 2 = 0
    · rw [ite_eq_left h, ite_eq_right (by omega)]
    · rw [ite_eq_right h, ite_eq_left (by omega)]

theorem gT_alt (n : ℕ) : HXT190.gT χ ((n : ℤ) + 1) = F7.altProd (χ.prod true) (χ.prod false) n := by
  induction n with
  | zero => simp [HXT190.gT, F7.altProd]
  | succ n ih =>
    rw [HXT190.gT_succ]
    push_cast
    rw [ih, alt_right]
    congr 1
    by_cases h : n % 2 = 0
    · rw [ite_eq_left h, show decide (((n : ℤ) + 1) % 2 = 1) = true from decide_eq_true (by omega)]
    · rw [ite_eq_right h, show decide (((n : ℤ) + 1) % 2 = 1) = false from decide_eq_false (by omega)]

theorem bt_mid {s : ℕ} (hs : 1 ≤ s) (i : B) : bt χ ((s : ℤ), i) = ρ (F7.altProd (χ.prod true) (χ.prod false) (s - 1)) (simpleRoot i) := by
  rw [bt_rt]
  unfold SGINST.rt
  rw [← gT_alt cs χ (s - 1)]
  congr 3; simp only; omega

include hM hst in
theorem pos_bt {p : (B →₀ ℝ) → ℤ} (hp : IsPosition χ p) {x : ℤ × B} (hx : Pl χ x) (h0 : 0 ≤ x.1) (h1 : x.1 ≤ χ.order + 1) : p (bt χ x) = x.1 := by
  obtain ⟨t, i⟩ := x
  simp only at h0 h1 ⊢
  rcases (show t = 0 ∨ (1 ≤ t ∧ t ≤ χ.order) ∨ t = χ.order + 1 by omega) with rfl | ⟨h2, h3⟩ | rfl
  · have hc : χ.colour i = false := by simpa [Pl] using hx
    rw [bt_zero cs χ hc, hp.1 i hc]
  · obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hs : 1 ≤ s := by omega
    rw [bt_mid cs χ hs]
    refine hp.2.2 s hs (by omega) i ?_
    have : χ.colour i = decide ((s : ℤ) % 2 = 1) := hx
    rw [this]; congr 1; exact propext (by omega)
  · have hc : χ.colour (st i) = true := by
      have h := pl_hb cs χ hM hst hx
      simpa [Pl] using h
    rw [bt_top cs χ hM hst, hp.2.1 _ hc]

include hM hω hst in
theorem lev_pos : IsPosition χ (fun b => (HXT41.levIdx χ b : ℤ)) := by
  have hR := fun x hx h0 h1 => ((roots B W M cs hM χ ω hω st hst (bt χ) (fun _ => rfl)).2.1 x hx h0 h1).1
  refine ⟨fun i hi => ?_, fun j hj => ?_, fun s hs hs' i hi => ?_⟩
  · have := hR (0, i) (by simpa [Pl] using hi) le_rfl (by simp only; omega)
    rwa [bt_zero cs χ hi] at this
  · have hP : Pl χ ((χ.order : ℤ) + 1, st j) := by
      have := pl_h cs χ hM hst (t := 1) (i := j) (by simpa [Pl] using hj)
      rwa [add_comm] at this
    have := hR _ hP (by simp only; omega) le_rfl
    rwa [bt_top cs χ hM hst, stst cs hst] at this
  · have hP : Pl χ ((s : ℤ), i) := by
      unfold Pl; simp only; rw [hi]; congr 1; exact propext (by omega)
    have := hR _ hP (by simp only; omega) (by simp only; omega)
    rwa [bt_mid cs χ hs] at this

/-! The pairing and the labels: Lemma 2.4. -/

include hM hst in
theorem dd_T (x : ℤ × B) : dd χ (T cs χ st x) = -ρ (gam χ) (dd χ x) := by
  have h1 := dd_2 cs χ (x.1 + χ.order, st x.2)
  unfold T
  rw [h1, dd_h cs χ hM hst x, map_neg]

include hM hω hst in
theorem ll_T (x : ℤ × B) : ll χ ω (T cs χ st x) = -ρ (gam χ) (ll χ ω x) := by
  have h1 := ll_2 cs χ (ω := ω) (x.1 + χ.order, st x.2)
  unfold T
  rw [h1, ll_h cs χ hM hω hst x, map_neg]

include hM hω hst in
theorem ip_shf (x y : ℤ × B) (m : ℤ) : ip M (dd χ (shf χ st m y)) (ll χ ω (shf χ st m x)) = ip M (dd χ y) (ll χ ω x) := by
  induction m using Int.induction_on with
  | zero => rw [shf_zero, shf_zero]
  | succ n ih =>
    rw [shf_succ cs χ hst, shf_succ cs χ hst, dd_T cs χ hM hst, ll_T cs χ hM hω hst, ip_neg, ip_neg', neg_neg, ip_rep, ih]
  | pred n ih =>
    have e : ∀ z : ℤ × B, shf χ st (-(n : ℤ)) z = T cs χ st (shf χ st (-(n : ℤ) - 1) z) := fun z => by
      rw [← shf_succ cs χ hst]; congr 1; ring
    rw [← ih, e x, e y, dd_T cs χ hM hst, ll_T cs χ hM hω hst, ip_neg, ip_neg', neg_neg, ip_rep]

/-- `Compat` is a relation of Fomin and Zelevinsky and is symmetric -/
theorem compat_props (hM : IsIrreducible M) : IsFZ cs χ (Compat χ) ∧ ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, Compat χ a b ↔ Compat χ b a := by
  have h := (PaperV.compatibility46 B W M cs hM χ).1 (Compat χ)
  have h' := h.2 fun a _ b _ => Iff.rfl
  exact ⟨⟨fun e a ha b hb _ => h'.2.1 e a ha b hb, fun i b hb _ => h'.2.2 i b hb⟩, h'.1⟩

/-- a relation of Fomin and Zelevinsky agrees with `Compat` on two different almost positive roots -/
theorem fz_unique {C : (B →₀ ℝ) → (B →₀ ℝ) → Prop} (hC : IsFZ cs χ C) {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (hab : a ≠ b) :
    C a b ↔ Compat χ a b := by
  have rotation := F49.BaseApi.tau_eq16 cs χ
  have maps := (F49.BaseApi.tau_aPos16 cs χ).1
  have hinj := (F49.BaseApi.tau_aPos16 cs χ).2.injOn
  have tinj : ∀ e, ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, F49.tauC χ e a = F49.tauC χ e b → a = b := fun e a ha b hb h => by
    rw [← rotation.2.2.2 e a ha, h, rotation.2.2.2 e b hb]
  have rot : ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, a ≠ b → (C (Rphi χ a) (Rphi χ b) ↔ C a b) := fun a ha b hb hab => by
    rw [rotation.2.1 a, rotation.2.1 b]
    exact (hC.1 true _ (maps false a ha) _ (maps false b hb) fun h => hab (tinj _ a ha b hb h)).trans (hC.1 false a ha b hb hab)
  have iter : ∀ n : ℕ, (Rphi χ)^[n] a ≠ (Rphi χ)^[n] b ∧ (C ((Rphi χ)^[n] a) ((Rphi χ)^[n] b) ↔ C a b) := fun n => by
    induction n with
    | zero => exact ⟨hab, Iff.rfl⟩
    | succ n ih =>
      have ma := F49.C1Api.iterate_mem cs χ ha n
      have mb := F49.C1Api.iterate_mem cs χ hb n
      simp only [Function.iterate_succ_apply']
      exact ⟨fun h => ih.1 (hinj ma mb h), (rot _ ma _ mb ih.1).trans ih.2⟩
  obtain ⟨n, i, hi⟩ := F49.C1Api.iterate_neg cs χ a ha
  have h1 := iter n
  rw [hi] at h1
  rw [← h1.2, hC.2 i _ (F49.C1Api.iterate_mem cs χ hb n) h1.1.symm]
  exact ((F49.C1Api.compat_c1 cs χ).2 a ha b hb n i hi).symm

include hM hω hst in
theorem bt_mem {x : ℤ × B} (hx : Pl χ x) (h0 : 0 ≤ x.1) (h1 : x.1 ≤ χ.order + 1) : bt χ x ∈ aPos cs :=
  (roots B W M cs hM χ ω hω st hst (bt χ) (fun _ => rfl)).1.mapsTo ⟨hx, h0, h1⟩

include hM hω hst in
theorem lab_mem {x : ℤ × B} (hx : Pl χ x) : lab χ st x ∈ aPos cs :=
  bt_mem cs χ hM hω hst (pl_shf cs χ hM hst hx _) (rep_range cs χ x).1 (rep_range cs χ x).2

include hM hω hst in
/-- compatibility of two labels, by any lifts with `0 ≤ t_x - t_y ≤ h + 1` -/
theorem compat_lab {x y : ℤ × B} (hx : Pl χ x) (hy : Pl χ y) (hne : x ≠ y) (h0 : 0 ≤ x.1 - y.1) (h1 : x.1 - y.1 ≤ χ.order + 1) :
    lab χ st x ≠ lab χ st y ∧ (Compat χ (lab χ st x) (lab χ st y) ↔ ip M (dd χ y) (ll χ ω x) = 0) := by
  have hR := roots B W M cs hM χ ω hω st hst (bt χ) (fun _ => rfl)
  have hsym := (compat_props cs χ hM).2
  -- move `y` into the window `[0, h+1]`
  obtain ⟨m, hm⟩ : ∃ m, m = -num χ y := ⟨_, rfl⟩
  have hy' := pl_shf cs χ hM hst hy m
  have hx' := pl_shf cs χ hM hst hx m
  have hr := rep_range cs χ (st := st) y
  rw [← hm] at hr
  have hd : (shf χ st m x).1 - (shf χ st m y).1 = x.1 - y.1 := by unfold shf; simp only; ring
  have hne' : shf χ st m x ≠ shf χ st m y := fun h => hne (by
    have := congrArg (shf χ st (-m)) h
    rwa [shf_add cs χ hst, shf_add cs χ hst, neg_add_cancel, shf_zero, shf_zero] at this)
  rw [← lab_shf cs χ hM hst hx m, ← lab_shf cs χ hM hst hy m, ← ip_shf cs χ hM hω hst x y m]
  generalize shf χ st m x = u at *
  generalize shf χ st m y = v at *
  rw [lab_window cs χ (x := v) hr.1 hr.2]
  rcases le_or_gt u.1 (χ.order + 1) with hu | hu
  · rw [lab_window cs χ (x := u) (by omega) hu]
    refine ⟨fun h => hne' (hR.1.injOn ⟨hx', by omega, hu⟩ ⟨hy', hr.1, hr.2⟩ h), hR.2.2 u v hx' hy' hr.1 (by omega) hu hne'⟩
  · -- `u` is the shift of a place `u₁` before `v`
    obtain ⟨u₁, hu₁⟩ : ∃ u₁, u₁ = shf χ st (-1) u := ⟨_, rfl⟩
    have e : u = T cs χ st u₁ := by rw [hu₁, ← shf_succ cs χ hst, neg_add_cancel, shf_zero]
    have hp : Pl χ u₁ := hu₁ ▸ pl_shf cs χ hM hst hx' _
    have ht : u₁.1 = u.1 - (χ.order + 2) := by rw [e]; unfold T; simp only; ring
    have hne1 : v ≠ u₁ := fun h => by have := congrArg Prod.fst h; omega
    rw [e, lab_T cs χ hst, lab_window cs χ (x := u₁) (by omega) (by omega), ll_T cs χ hM hω hst, ip_neg']
    have h5 : ip M (dd χ v) (ρ (gam χ) (ll χ ω u₁)) = -ip M (dd χ u₁) (ll χ ω v) := by
      have h6 := n4b cs χ hM hω hy' hp
      rw [ll_2] at h6
      exact h6
    rw [h5, neg_neg, hsym _ (bt_mem cs χ hM hω hst hp (by omega) (by omega)) _ (bt_mem cs χ hM hω hst hy' hr.1 hr.2)]
    refine ⟨fun h => hne1 (hR.1.injOn ⟨hy', hr.1, hr.2⟩ ⟨hp, by omega, by omega⟩ h.symm), hR.2.2 v u₁ hy' hp (by omega) (by omega) hr.2 hne1⟩

include hM hω hst in
theorem lab_plus {x : ℤ × B} (hx : Pl χ x) : lab χ st (x.1 + 2, x.2) = F49.tauC χ true (F49.tauC χ false (lab χ st x)) := by
  have hR := roots B W M cs hM χ ω hω st hst (bt χ) (fun _ => rfl)
  rw [← (F49.BaseApi.tau_eq16 cs χ).2.1]
  obtain ⟨m, hm⟩ : ∃ m, m = -num χ x := ⟨_, rfl⟩
  have hu := pl_shf cs χ hM hst hx m
  have hr := rep_range cs χ (st := st) x
  rw [← hm] at hr
  have e : shf χ st m (x.1 + 2, x.2) = ((shf χ st m x).1 + 2, (shf χ st m x).2) := by unfold shf; exact Prod.ext (by simp only; ring) rfl
  rw [← lab_shf cs χ hM hst (pl_2 cs χ hx) m, ← lab_shf cs χ hM hst hx m, e]
  generalize shf χ st m x = u at *
  rw [lab_window cs χ (x := u) hr.1 hr.2]
  obtain ⟨-, -, h1, h2⟩ := hR.2.1 u hu hr.1 hr.2
  rcases le_or_gt u.1 (χ.order - 1) with h | h
  · rw [lab_window cs χ (by simp only; omega) (by simp only; omega), h1 h]
  · have h3 := (h2 (by omega)).1
    have e2 : ((u.1 + 2, u.2) : ℤ × B) = T cs χ st (u.1 - χ.order, st u.2) := by
      unfold T; exact Prod.ext (by simp only; ring) (by simp only; rw [stst cs hst])
    rw [e2, lab_T cs χ hst, lab_window cs χ (by simp only; omega) (by simp only; have := hr.2; omega), h3]

theorem lem24 : LEM24 := by
  intro B W _ _ M _ _ cs hM χ ω hω st hst
  have hR := roots B W M cs hM χ ω hω st hst (bt χ) (fun _ => rfl)
  refine ⟨hR.1, ⟨⟨_, lev_pos cs χ hM hω hst⟩, fun p hp x hx h0 h1 => pos_bt cs χ hM hst hp hx h0 h1⟩, fun x hx _ _ => lam_bt cs χ hM hω hx,
    ⟨fun C hC x y hx hy hne h0 h1 => ?_, (compat_props cs χ hM).1⟩, fun x hx => lab_plus cs χ hM hω hst hx⟩
  obtain ⟨hl, h⟩ := compat_lab cs χ hM hω hst hx hy hne h0 h1
  have mx := lab_mem cs χ hM hω hst hx
  have my := lab_mem cs χ hM hω hst hy
  exact ⟨(fz_unique cs χ hC mx my hl).trans h, (fz_unique cs χ hC my mx hl.symm).trans (((compat_props cs χ hM).2 _ my _ mx).trans h)⟩

/-! Vertices, classes and rays. -/

theorem zy_eq (m : ℤ) (y : B →₀ ℝ) :
    zy χ m y = (Real.cos (m * (Real.pi / ((χ.order : ℝ) + 2))) • y, Real.sin (m * (Real.pi / ((χ.order : ℝ) + 2))) • y) := by
  unfold zy FANREAL.zpw
  simp only [smul_zero, sub_zero, add_zero]

theorem zy_zero (y : B →₀ ℝ) : zy χ 0 y = (y, 0) := by rw [zy_eq]; simp

theorem zy_neg (m : ℤ) (y : B →₀ ℝ) : FANZETA.conj (zy χ m y) = zy χ (-m) y := by
  rw [zy_eq, zy_eq]
  unfold FANZETA.conj
  simp only [Int.cast_neg, neg_mul, Real.cos_neg, Real.sin_neg, neg_smul]

theorem zy_add (m n : ℤ) (y : B →₀ ℝ) : FANREAL.zpw χ m (zy χ n y) = zy χ (m + n) y := by
  unfold zy; exact (FANREAL.zpw_add cs χ m n (y, 0)).symm

theorem zy_shift (a m : ℤ) (y : B →₀ ℝ) : zy χ (a + m * (χ.order + 2)) y = zy χ a (((-1 : ℝ) ^ m) • y) := by
  have hL : ((χ.order : ℝ) + 2) ≠ 0 := by positivity
  have e : ((a + m * ((χ.order : ℤ) + 2) : ℤ) : ℝ) * (Real.pi / ((χ.order : ℝ) + 2)) = (a : ℝ) * (Real.pi / ((χ.order : ℝ) + 2)) + (m : ℝ) * Real.pi := by
    push_cast; field_simp
  rw [zy_eq, zy_eq, e, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi]
  simp only [smul_smul, mul_comm]

variable {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

include hM hω hst hk in
theorem ray_window {u : ℤ × B} (hu : Pl χ u) (h0 : 0 ≤ u.1) (h1 : u.1 ≤ χ.order + 1) (b : Bool) (y : B →₀ ℝ) :
    xiRay χ k ⟨b, ⟨bt χ u, y⟩⟩ = zy χ (u.1 + if b then 1 else 0) y := by
  have hl : (HXT41.levIdx χ (bt χ u) : ℤ) = u.1 := pos_bt cs χ hM hst (lev_pos cs χ hM hω hst) hu h0 h1
  have e1 : k (bt χ u) = ((HXT41.levIdx χ (bt χ u) : ℕ) : ZMod (2 * (χ.order + 2))) :=
    HXT41.eq_kDec_of_isDecoration cs hM χ hk _ (bt_mem cs χ hM hω hst hu h0 h1)
  have e2 : (k (bt χ u)).val = HXT41.levIdx χ (bt χ u) := by rw [e1]; exact ZMod.val_natCast_of_lt (by omega)
  have e3 : ((HXT41.levIdx χ (bt χ u) : ℕ) : ℝ) = (u.1 : ℝ) := by rw [← hl]; push_cast; rfl
  have e4 : xiAngle χ k ⟨b, ⟨bt χ u, y⟩⟩ = ((u.1 + if b then 1 else 0 : ℤ) : ℝ) * (Real.pi / ((χ.order : ℝ) + 2)) := by
    unfold xiAngle
    simp only
    rw [e2, e3]
    cases b <;> simp <;> ring
  rw [zy_eq, ← e4]; rfl

include hM hω hst hk in
theorem ray_cl {x : ℤ × B} (hx : Pl χ x) (b : Bool) (y : B →₀ ℝ) : xiRay χ k ⟨b, cl χ st x y⟩ = zy χ (x.1 + if b then 1 else 0) y := by
  have hr := rep_range cs χ (st := st) x
  have h := ray_window cs χ hM hω hst hk (pl_shf cs χ hM hst hx (-num χ x)) hr.1 hr.2 b (((-1 : ℝ) ^ num χ x) • y)
  refine h.trans ?_
  rw [← zy_shift]
  congr 1
  unfold shf; simp only; ring

include hM hω hst in
theorem xv_lam {a : B →₀ ℝ} (ha : a ∈ aPos cs) : xv χ a = ρ (χ.prod false) (lamb χ ω a) := by
  obtain ⟨u, ⟨hu, h0, h1⟩, rfl⟩ := (roots B W M cs hM χ ω hω st hst (bt χ) (fun _ => rfl)).1.surjOn ha
  rw [← lam_bt cs χ hM hω hu]
  refine (F49.BaseApi.xv_eq_iff16 cs χ _ _).2 ?_
  unfold bt
  rw [n4a cs χ hM hω hu, map_sub, gam, mulA, mulA, c0c0, c0c0]

include hM hω hst in
theorem verts_iff (v : CPFVtx B) : v ∈ verts (cpf cs χ) ↔ v.root ∈ aPos cs ∧ ∃ g : W, v.pt = ρ g (lamb χ ω v.root) := by
  rw [F44.Vert.mem_verts_cpf]
  refine and_congr_right fun ha => ?_
  rw [xv_lam cs χ hM hω hst ha]
  constructor
  · rintro ⟨u, hu⟩; exact ⟨u * χ.prod false, by rw [hu, mulA]⟩
  · rintro ⟨g, hg⟩; exact ⟨g * χ.prod false, by rw [hg, mulA, c0c0]⟩

include hM hω hst in
theorem faces_iff (s : Finset (CPFVtx B)) : s ∈ cpf cs χ ↔ ∃ f ∈ gammaC χ, ∃ g : W,
    (s : Set (CPFVtx B)) = (fun b => ⟨b, ρ g (lamb χ ω b)⟩) '' (f : Set (B →₀ ℝ)) := by
  classical
  have key : ∀ f ∈ gammaC χ, ∀ u : W, (fun a => (⟨a, ρ u (xv χ a)⟩ : CPFVtx B)) '' (f : Set (B →₀ ℝ)) =
      (fun b => ⟨b, ρ (u * χ.prod false) (lamb χ ω b)⟩) '' (f : Set (B →₀ ℝ)) := fun f hf u =>
    Set.image_congr fun a ha => by rw [xv_lam cs χ hM hω hst (((F16.CpfApi.mem_gammaC_iff _ _).1 hf).1 ha), mulA]
  unfold cpf
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists]
  constructor
  · rintro ⟨f, u, hf, rfl⟩
    exact ⟨f, hf, u * χ.prod false, by rw [← key f hf u, Finset.coe_image]⟩
  · rintro ⟨f, hf, g, h⟩
    refine ⟨f, g * χ.prod false, hf, Finset.coe_injective ?_⟩
    rw [h, Finset.coe_image, key f hf, mul_assoc, HXT190.colour_prod_sq, mul_one]

include hM hω hst in
theorem ll_shf (x : ℤ × B) (m : ℤ) : ∃ g : W, ll χ ω (shf χ st m x) = ((-1 : ℝ) ^ m) • ρ g (ll χ ω x) := by
  induction m using Int.induction_on with
  | zero => exact ⟨1, by rw [shf_zero, zpow_zero, one_smul, F16.Glue.geometricRepresentation_one_apply]⟩
  | succ n ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨gam χ * g, ?_⟩
    rw [shf_succ cs χ hst, ll_T cs χ hM hω hst, hg, map_smul, mulA, zpow_add_one₀ (by norm_num), mul_neg_one, neg_smul]
  | pred n ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨(gam χ)⁻¹ * g, ?_⟩
    have e : shf χ st (-(n : ℤ)) x = T cs χ st (shf χ st (-(n : ℤ) - 1) x) := by rw [← shf_succ cs χ hst]; congr 1; ring
    rw [e, ll_T cs χ hM hω hst] at hg
    have h2 : ll χ ω (shf χ st (-(n : ℤ) - 1) x) = -ρ (gam χ)⁻¹ (-ρ (gam χ) (ll χ ω (shf χ st (-(n : ℤ) - 1) x))) := by
      rw [map_neg, neg_neg, F16.Glue.geometricRepresentation_inv_apply_apply]
    rw [h2, hg, map_smul, ← mulA, zpow_sub_one₀ (by norm_num), inv_neg_one, mul_neg_one, neg_smul]

include hM hω hst in
theorem cl_mem {x : ℤ × B} (hx : Pl χ x) (g : W) : cl χ st x (ρ g (ll χ ω x)) ∈ verts (cpf cs χ) := by
  rw [verts_iff cs χ hM hω hst]
  refine ⟨lab_mem cs χ hM hω hst hx, ?_⟩
  have hu := pl_shf cs χ hM hst hx (-num χ x)
  obtain ⟨g', hg'⟩ := ll_shf cs χ hM hω hst (shf χ st (-num χ x) x) (num χ x)
  rw [shf_add cs χ hst, add_neg_cancel, shf_zero] at hg'
  refine ⟨g * g', ?_⟩
  change ((-1 : ℝ) ^ num χ x) • ρ g (ll χ ω x) = ρ (g * g') (lamb χ ω (bt χ (shf χ st (-num χ x) x)))
  rw [← lam_bt cs χ hM hω hu, hg', map_smul, smul_smul, ← mul_zpow, mulA]
  norm_num

include hM hω hst in
theorem vert_cl {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) : ∃ x, Pl χ x ∧ 0 ≤ x.1 ∧ x.1 ≤ χ.order + 1 ∧ v.root = bt χ x ∧ ∃ g : W, v.pt = ρ g (ll χ ω x) := by
  obtain ⟨ha, g, hg⟩ := (verts_iff cs χ hM hω hst v).1 hv
  obtain ⟨u, ⟨hu, h0, h1⟩, e⟩ := (roots B W M cs hM χ ω hω st hst (bt χ) (fun _ => rfl)).1.surjOn ha
  exact ⟨u, hu, h0, h1, e.symm, g, by rw [hg, ← e, ← lam_bt cs χ hM hω hu]⟩

/-- the orbit `W l_(t,i) = W ω_i` does not depend on `t` -/
theorem orb_time (t t' : ℤ) (i : B) (g : W) : ∃ g' : W, ρ g (ll χ ω (t, i)) = ρ g' (ll χ ω (t', i)) :=
  ⟨g * Fs χ t * (Fs χ t')⁻¹, by unfold ll; simp only; rw [← mulA, ← mulA, inv_mul_cancel_right]⟩

include hM hω hk in
theorem half_faces (b : Bool) (s : Finset (CPFVtx B)) : s.image (XiVtx.mk b) ∈ Xi cs χ ω k ↔ s ∈ cpf cs χ :=
  F74.xi_half_faces cs χ ω k (L90SPH.u1e B W M cs hM χ ω hω k hk) b s

include hM hω hk in
theorem single_mem {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) (b : Bool) : ({⟨b, v⟩} : Finset (XiVtx B)) ∈ Xi cs χ ω k := by
  have := (half_faces cs χ hM hω hk b {v}).2 ((L90SPH.mem_verts_iff _ _).1 hv)
  rwa [Finset.image_singleton] at this

include hM hω hk in
/-- two vertices with the same vector in one copy are equal -/
theorem ray_inj (b : Bool) {v v' : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) (hv' : v' ∈ verts (cpf cs χ)) (h : xiRay χ k ⟨b, v⟩ = xiRay χ k ⟨b, v'⟩) : v = v' := by
  have hF := SIGN1FAN.unitProof_SIGN1FAN.2.2.1 B W M cs hM χ ω hω k hk
  have := FANREAL.cone_inj hF (single_mem cs χ hM hω hk hv b) (single_mem cs χ hM hω hk hv' b) (FANEXW.ray_cone h)
  exact (XiVtx.mk.inj (Finset.singleton_injective this)).2

include hM hω hst hk in
theorem sym_cl {x : ℤ × B} (hx : Pl χ x) (g : W) :
    Rx χ (cl χ st x (ρ g (ll χ ω x))) = cl χ st (x.1 + 2, x.2) (ρ g (ll χ ω x)) ∧
    Sx χ (cl χ st x (ρ g (ll χ ω x))) = cl χ st (-x.1, x.2) (ρ g (ll χ ω x)) ∧
    SRx χ (cl χ st x (ρ g (ll χ ω x))) = cl χ st (-x.1 - 2, x.2) (ρ g (ll χ ω x)) := by
  have hv := cl_mem cs χ hM hω hst hx g
  obtain ⟨-, ⟨r1, r2, r3⟩, s1, s2, s3, s4⟩ := (FANZETA.unitProof_FANZETA B W M cs hM χ ω hω k hk).2 _ hv
  have hc : χ.colour x.2 = decide (x.1 % 2 = 1) := hx
  have p1 : Pl χ (x.1 + 2, x.2) := pl_2 cs χ hx
  have p2 : Pl χ (-x.1, x.2) := by unfold Pl; simp only; rw [hc]; congr 1; exact propext (by omega)
  have p3 : Pl χ (-x.1 - 2, x.2) := by unfold Pl; simp only; rw [hc]; congr 1; exact propext (by omega)
  have mem : ∀ t : ℤ, Pl χ (t, x.2) → cl χ st (t, x.2) (ρ g (ll χ ω x)) ∈ verts (cpf cs χ) := fun t ht => by
    obtain ⟨g', hg'⟩ := orb_time cs χ (ω := ω) x.1 t x.2 g
    have := cl_mem cs χ hM hω hst ht g'
    rwa [← hg'] at this
  refine ⟨ray_inj cs χ hM hω hk false r1 (mem _ p1) ?_, ray_inj cs χ hM hω hk false s1 (mem _ p2) ?_, ray_inj cs χ hM hω hk true s2 (mem _ p3) ?_⟩
  · rw [← r3, ray_cl cs χ hM hω hst hk hx, ray_cl cs χ hM hω hst hk p1, ← FANREAL.zpw_one, zy_add]
    congr 1; simp only [ite_true, Bool.false_eq_true, ite_false]; ring
  · rw [← s3, ray_cl cs χ hM hω hst hk hx, ray_cl cs χ hM hω hst hk p2, zy_neg]
    congr 1; simp
  · rw [← s4, ray_cl cs χ hM hω hst hk hx, ray_cl cs χ hM hω hst hk p3, zy_neg]
    congr 1; simp only [ite_true]; ring

theorem notation_proof : NOTATION := by
  intro B W _ _ M _ _ cs hM χ ω hω st hst k hk
  have hZ := (FANZETA.unitProof_FANZETA B W M cs hM χ ω hω k hk).2
  refine ⟨fun x _ y => ⟨fun h0 h1 => cl_window cs χ h0 h1 y, cl_T cs χ hst x y⟩, ⟨verts_iff cs χ hM hω hst, faces_iff cs χ hM hω hst, fun v => ⟨fun hv => ?_, ?_⟩⟩,
    ⟨fun p hp v hv => ?_, fun x hx y => ⟨?_, ray_cl cs χ hM hω hst hk hx true y⟩⟩, fun x hx g y hy => hy ▸ sym_cl cs χ hM hω hst hk hx g, fun v hv => ?_⟩
  · obtain ⟨x, hx, h0, h1, e, g, hg⟩ := vert_cl cs χ hM hω hst hv
    exact ⟨x, hx, g, by rw [cl_window cs χ h0 h1, ← e, ← hg]⟩
  · rintro ⟨x, hx, g, rfl⟩; exact cl_mem cs χ hM hω hst hx g
  · obtain ⟨x, hx, h0, h1, e, -⟩ := vert_cl cs χ hM hω hst hv
    obtain ⟨a, y⟩ := v
    simp only at e ⊢
    subst e
    have h2 := ray_window cs χ hM hω hst hk hx h0 h1 false y
    have h3 := ray_window cs χ hM hω hst hk hx h0 h1 true y
    simp only [Bool.false_eq_true, ite_false, ite_true, add_zero] at h2 h3
    rw [pos_bt cs χ hM hst hp hx h0 h1]
    exact ⟨h2, h3⟩
  · simpa using ray_cl cs χ hM hω hst hk hx false y
  · obtain ⟨-, ⟨r1, r2, r3⟩, s1, s2, s3, s4⟩ := hZ v hv
    have two : ∀ z, FANREAL.zpw χ 2 z = FANZETA.zmul χ (FANZETA.zmul χ z) := fun z => by
      rw [show (2 : ℤ) = 1 + 1 by norm_num, FANREAL.zpw_add, FANREAL.zpw_one]
    have r4 := (hZ (Rx χ v) r1).2.1.2.1
    refine ⟨r1, s1, s2, fun b => ?_, s3.symm, s4.symm, ?_, fun w b => F74.Equivar.xiRay_xiT_vtx cs χ k hk w ⟨b, v⟩ hv⟩
    · cases b
      · rw [two, r2, r3]
      · rw [two, r3, r4]
    · obtain ⟨x, hx, h0, h1, e, g, hg⟩ := vert_cl cs χ hM hω hst hv
      have ev : v = cl χ st x (F16.CoxeterSystem.geometricRepresentation cs g (ll χ ω x)) := (congrArg₂ CPFVtx.mk e hg).trans (cl_window cs χ h0 h1 _).symm
      obtain ⟨-, q2, q3⟩ := sym_cl cs χ hM hω hst hk hx g
      have p3 : Pl χ (-x.1 - 2, x.2) := by
        have hc : χ.colour x.2 = decide (x.1 % 2 = 1) := hx
        unfold Pl; simp only; rw [hc]; congr 1; exact propext (by omega)
      obtain ⟨g', hg'⟩ := orb_time cs χ (ω := ω) x.1 (-x.1 - 2) x.2 g
      have q4 := (sym_cl cs χ hM hω hst hk p3 g').1
      rw [← hg'] at q4
      rw [ev, q3, q2]
      refine q4.trans ?_
      congr 2; simp only; ring

/-! Theorem C. -/

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

open F18 ROTCM FANIND in
theorem KY_empty (Q : CoxFactor) (F : Refl) (w : Q.G) : KY Q.cs Q.chi ∅ F w = Kfw Q.cs Q.chi F w := by
  classical
  have : cpfOn Q.cs Q.chi (fixSet Q.cs (∅ : Set Q.G)) = cpf Q.cs Q.chi := by
    unfold cpfOn
    exact Finset.filter_true_of_mem fun s _ v _ => (mem_fixSet Q ∅ _).2 fun g hg => absurd hg (Set.notMem_empty g)
  unfold KY; rw [this]; rfl

open F18 ROTCM FANIND in
theorem sqFix_empty (Q : CoxFactor) (w : Q.G) :
    sqFix Q.cs ∅ w = LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs w ^ 2 - 1) := by
  have h : fixSet Q.cs (∅ : Set Q.G) = ⊤ := eq_top_iff.2 fun x _ => (mem_fixSet Q ∅ x).2 fun g hg => absurd hg (Set.notMem_empty g)
  unfold sqFix; rw [h, inf_top_eq, pow_two]

theorem thmC : THMC := by
  intro B W _ _ M _ _ cs hM χ w d hd
  let Q : F18.CoxFactor := { B := B, M := M, G := W, cs := cs, chi := χ, irr := hM }
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨k, hk⟩ := F78.decorationExists_glue B W M cs hM χ
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, ⟨h6, -⟩, -⟩ := FANIND.unitProof_FANIND.2 Q ω hω k hk ∅ w (fun y _ => (ROTCM.mem_fixSet Q ∅ _).2 fun g hg => absurd hg (Set.notMem_empty g))
  have hsq : Module.finrank ℝ (FANIND.sqFix Q.cs ∅ w) = d := by rw [sqFix_empty Q w]; exact hd.symm
  have hiso : ∀ b : Bool, SimpIso (induced (FANIND.TR Q.cs Q.chi ω k ∅ {(0, true, w)}) (halfAtoms (FANIND.TR Q.cs Q.chi ω k ∅ {(0, true, w)}) b))
      (Kfw cs χ (if b then Refl.SR else Refl.S) w) := by
    intro b
    rw [h5 b, KY_empty Q]
    exact Glue.simpIso_symm _ _ ((Glue.simpIso_iff_F11 _ _).2
      (F11.Iso.simpIso_image (F74.RowIso.atomEmb b) (Kfw cs χ (if b then Refl.SR else Refl.S) w) (Kfw_isComplex cs χ (if b then Refl.SR else Refl.S) w)))
  have hP := fun F => P4R21.unitProof_P4R21 Q F w
  refine ⟨⟨AtomOf (XiVtx B), inferInstance, _, _, _, _, _, h2.trans hsq, h1, h3, h4, hiso false, hiso true⟩, fun i => ?_,
    ⟨(hP Refl.S).1, (hP Refl.S).2.2.1⟩, ⟨(hP Refl.SR).1, (hP Refl.SR).2.2.1⟩, ?_⟩
  · have := h6 i
    rw [KY_empty Q, KY_empty Q, hsq] at this
    exact this
  · have := (P4T23.unitProof_P4T23.1 Q Refl.S w).2.2
    refine this.trans ?_
    rw [hd, pow_two, ← map_mul]

/-! Example 6.5. -/

theorem face_one (ω : B → B →₀ ℝ) (g : W) (i : B) : FANREAL.chamberFace cs ω g {i} =
    {z | ∃ t : ℝ, 0 ≤ t ∧ z = t • (ρ g ((1 / 2 : ℝ) • ω i), 0)} := by
  unfold FANREAL.chamberFace
  ext z
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨2 * a i, by have := ha i (Finset.mem_singleton_self i); linarith, ?_⟩
    rw [Finset.sum_singleton, map_smul, Prod.smul_mk, smul_smul, smul_zero]
    congr 2; ring
  · rintro ⟨t, ht, rfl⟩
    refine ⟨fun _ => t / 2, fun _ _ => by linarith, ?_⟩
    rw [Finset.sum_singleton, map_smul, Prod.smul_mk, smul_smul, smul_zero]
    congr 2; ring

theorem ex65 : EX65 := by
  intro B W _ _ M _ _ cs hM χ ω hω st hst k hk
  let Q : F18.CoxFactor := { B := B, M := M, G := W, cs := cs, chi := χ, irr := hM }
  obtain ⟨e1, e2, e3⟩ := FANEXW.unitProof_FANEXW Q ω hω k hk
  obtain ⟨hb, hb0, hface⟩ := FANEXW.real_face cs hM χ hω hk
  have hF := (FANIND.unitProof_FANIND.1 Q ω hω k hk ∅ {(0, true, 1)}).1
  have hTR : FANIND.TR Q.cs Q.chi ω k ∅ {(0, true, (1 : W))} = orbitC (Xi cs χ ω k) (xiT χ 1) := by
    unfold FANIND.TR FANIND.els
    rw [Set.image_empty, Set.empty_union, Set.image_singleton, ROTCM.orbitS_singleton]; rfl
  have hreal := (FANREAL.unitProof_FANREAL B W M cs hM χ ω hω k hk).2.1 0
  have cone_eq : ∀ (b : Bool) (A : Finset (AtomOf (CPFVtx B))),
      coneOf (orbitSum (xiRay χ k)) (A.map (F74.RowIso.atomEmb b)) = coneOf (fun O : AtomOf (CPFVtx B) => ∑ v ∈ O.val, xiRay χ k ⟨b, v⟩) A := fun b A => by
    rw [cone_map]
    congr 1
    funext O
    exact (FANIND.unitProof_FANIND.1 Q ω hω k hk ∅ {(0, true, 1)}).2.2.2.2 b O
  have orb : ∀ (g : W) (i : B) (t : ℤ), ∃ g' : W, F16.CoxeterSystem.geometricRepresentation cs g ((1 / 2 : ℝ) • ω i) = F16.CoxeterSystem.geometricRepresentation cs g' (ll χ ω (t, i)) := fun g i t =>
    ⟨g * (Fs χ t)⁻¹, by unfold ll; simp only; rw [← mulA cs, inv_mul_cancel_right]⟩
  refine ⟨?_, ⟨?_, fun z hz => ?_, ?_⟩, ?_, fun g i hi => ?_, fun g i hi => ?_, fun b => ?_⟩
  · ext z
    simp only [Set.mem_ofPred_eq, FANREAL.realPart, FANZETA.conj]
    exact ⟨fun h => neg_eq_self.1 (congrArg Prod.snd h), fun h => Prod.ext rfl (by simp only; rw [h, neg_zero])⟩
  · have h0 := FANREAL.zpw_image_zero cs χ
    simp only [h0] at hreal
    exact hreal
  · obtain ⟨A, hA, hz'⟩ := hF.2.2.2.2 z (by have : z ∈ (FANIND.fixU Q.chi ∅ {(0, true, (1 : W))} : Set _) := e1 ▸ hz; exact this)
    obtain ⟨g, J, h⟩ := e2.subset ⟨A, hA, rfl⟩
    exact ⟨g, J, h ▸ hz'⟩
  · rw [← hTR]; exact e2
  · ext K
    constructor
    · rintro ⟨v, hv, rfl, hK⟩
      have h2 : (xiRay χ k v).2 = 0 := hK ⟨fun _ => 1, fun _ _ => zero_le_one, by rw [Finset.sum_singleton, one_smul]⟩
      obtain ⟨g, J, h⟩ := hface _ hv (by rw [Finset.sum_singleton, one_smul]; exact h2)
      have hJ : J.card = 1 := by rw [← Finset.card_image_of_injective J (FANREAL.base_inj cs χ g), ← h, Finset.card_singleton]
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hJ
      exact ⟨g, i, by rw [h, (hb g {i}).2, face_one]⟩
    · rintro ⟨g, i, rfl⟩
      obtain ⟨m1, m2⟩ := hb g {i}
      rw [Finset.image_singleton] at m1 m2
      refine ⟨_, m1, by rw [m2, face_one], ?_⟩
      rintro z ⟨t, -, rfl⟩
      exact smul_zero t
  · have hP : Pl χ ((0 : ℤ), i) := by simpa [Pl] using hi
    obtain ⟨g', hg'⟩ := orb g i 0
    have hm := cl_mem cs χ hM hω hst hP g'
    rw [← hg'] at hm
    refine ⟨hm, single_mem cs χ hM hω hk hm false, ?_⟩
    rw [ray_cl cs χ hM hω hst hk hP, ← zy_zero cs χ]
    congr 1
  · have hP : Pl χ ((-1 : ℤ), i) := by simpa [Pl] using hi
    obtain ⟨g', hg'⟩ := orb g i (-1)
    have hm := cl_mem cs χ hM hω hst hP g'
    rw [← hg'] at hm
    refine ⟨hm, single_mem cs χ hM hω hk hm true, ?_⟩
    rw [ray_cl cs χ hM hω hst hk hP, ← zy_zero cs χ]
    congr 1
  · obtain ⟨h1, h2⟩ := e3 b
    refine ⟨h1.congr fun A _ => cone_eq b A, fun A hA A' hA' => ?_⟩
    rw [← cone_eq, ← cone_eq]
    exact h2 A hA A' hA'

theorem unitProof_FANJOIN : UNIT_FANJOIN := ⟨notation_proof, thmC, lem24, ex65⟩

end Places

end FANJOIN
