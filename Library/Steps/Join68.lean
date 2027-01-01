/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P6p23
public import Library.Steps.P6sec8
public import Library.Steps.Conj86full
public import Library.Steps.P6lkgen
public import Library.Steps.P6thad
public import Library.Steps.P6mod51
public import Library.Steps.P6herdfull
public import Batteries.Tactic.OpenPrivate
public import Library.Steps.P1t63
public import Library.Steps.P1t64
public import Library.Steps.L93prod
public import Library.Steps.P1flm
public import Library.Steps.Fussray
public import Library.Steps.Fussa1
public import Library.Steps.Fussi2
public import Library.Steps.Fanind
public import Library.Steps.Faneqk
public import Library.Base078.Main
public import Library.Steps.Vi96mod
public import Library.Steps.Ncfull
public import Library.StepsTwo.P2el
public import Library.Steps.P2blk
public import Library.Steps.P6s3
public import Library.Steps.Vi97
public import Library.Steps.Viii10a
public import Library.Steps.Clspace

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace JOIN68

section
open F1 F16 F18
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- **The earlier paper on twisted integral duality, Proposition 2.6** -/
def VI_2_6 : Prop :=
  ∀ (Q : CoxFactor) (ho : Odd Q.chi.order) (u : Q.G),
       (∃ e : verts (Kfw Q.cs Q.chi Refl.S u) ≃ verts (Kfw Q.cs Q.chi Refl.SR u),
      IsSimpIsoMap (Kfw Q.cs Q.chi Refl.S u) (Kfw Q.cs Q.chi Refl.SR u) e ∧
        ∀ A, (e A).1.val = A.1.val.image ((Rx Q.chi)^[(Q.chi.order + 1) / 2])) ∧
    LCTRE.rchi (Kfw Q.cs Q.chi Refl.S u) = LCTRE.rchi (Kfw Q.cs Q.chi Refl.SR u) ∧
    SG3N.NF Q Refl.S u = SG3N.NF Q Refl.SR u
end

section
open F1 F16 F18 P6V P6HLAY P6P34 P6DOM CategoryTheory
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
/-- `Ω(C₀)`: the labels `k` of `C₀` such that `C₀` lies in the half-space `(r_k, ·) ≥ 0`, where `r_k` is the positive root of the wall of
`C₀` opposite to `k` (the cluster stands for the cone on the points `l_b`, `b ∈ C₀`). -/
def InOmega {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (C₀ : Finset (B →₀ ℝ)) (k : B →₀ ℝ) : Prop :=
  k ∈ C₀ ∧ ∃ r ∈ positiveRoots cs, (∀ b ∈ C₀, b ≠ k → F16.CoxeterMatrix.geometricForm M r (lpt χ b) = 0) ∧
    ∀ b ∈ C₀, 0 ≤ F16.CoxeterMatrix.geometricForm M r (lpt χ b)

/-- **The earlier paper on twisted integral duality, Lemma 5.7** -/
def VI_5_7 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (hM : IsIrreducible M) (hc : IsCryst M) (χ : Bicolouring cs),
       Nonempty (HerdModel χ) ∧ ∀ (h : HerdModel χ), ∀ C₀ ∈ clusters χ, ∀ Ω : Finset (B →₀ ℝ), (∀ k, k ∈ Ω ↔ InOmega χ C₀ k) →
      (∀ N : ModuleCat.{0} h.H, Module.Finite h.H N → (TCl h C₀ N ↔ HomZero N (ModuleCat.of h.H ((k : modC χ Ω) → h.Mo k.1)))) ∧
      (∀ N : ModuleCat.{0} h.H, Module.Finite h.H N → (InF h C₀ N ↔ SubU h (modC χ Ω) N)) ∧
      ∀ C ∈ clusters χ, (∀ k ∈ Ω, ModLab χ k → torRad h C (h.Mo k) = ⊥) ↔
        ∀ N : ModuleCat.{0} h.H, Module.Finite h.H N → TCl h C N → TCl h C₀ N
end

section
open F1 F16 F18 P6V
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
/-- `M` is the Coxeter matrix of `H₃` or of `H₄`, up to the names of the nodes. -/
def IsH3H4 {B : Type} (M : CoxeterMatrix B) : Prop :=
  (∃ σ : B ≃ Fin 3, M.reindex σ = CoxeterMatrix.H₃) ∨ ∃ σ : B ≃ Fin 4, M.reindex σ = CoxeterMatrix.H₄

/-- **The earlier paper on twisted integral duality, Theorem 7.5**, without the table -/
def VI_7_5 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (hM : IsH3H4 M) (χ : Bicolouring cs) (e : B ≃ Fin (Fintype.card B)),
       (∃ o, P6THAD.IsDetOrientation χ e o) ∧ ∀ o, P6THAD.IsDetOrientation χ e o →
      (P6THAD.LinkCycles χ o ∧
        Submodule.span ℤ {x : homology (cpf cs χ) ((Fintype.card B : ℤ) - 1) |
          ∃ D ∈ clusters χ, ∃ (z : W) (c : LinearMap.ker (bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 - 1))),
            c.1 = P6LKGEN.linkChain χ o D z ∧ x = Submodule.Quotient.mk c} = ⊤) ∧
      P6THAD.LinkMapIso χ o
end

section
open F1 F16 F18
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- **The earlier paper on twisted integral duality, Lemma 8.10** -/
def VI_8_10 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (hM : IsIrreducible M) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (hC : C ∈ P6V.clusters χ),
       (∀ a ∈ aPos cs, ∃! g, P6DOM.IsG χ C a g) ∧
    ∀ g : (B →₀ ℝ) → (B →₀ ℝ), (∀ a ∈ aPos cs, P6DOM.IsG χ C a (g a)) →
      (∀ a ∈ aPos cs, (χ.order ≤ P6V.col χ a → g a = P6V.lpt χ a) ∧
        (¬ χ.order ≤ P6V.col χ a → ∀ i, P6V.lpt χ (Rphi χ a) i ≤ g a i ∧ g a i ≤ P6V.lpt χ a i)) ∧
      (∀ a ∈ aPos cs, ∀ b ∈ aPos cs, a ≠ b →
        F16.CoxeterMatrix.geometricForm M (P6V.lpt χ a) (P6V.lpt χ b) ≤ F16.CoxeterMatrix.geometricForm M (g a) (g b)) ∧
      ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, P6V.col χ a + 2 ≤ P6V.col χ b →
        F16.CoxeterMatrix.geometricForm M (g a) (g b) ≤ F16.CoxeterMatrix.geometricForm M (P6V.lpt χ (Rphi χ a)) (P6V.lpt χ b)
end

section
open MvPolynomial Module Matrix NCCount C86 VI96

/-- **The earlier paper on twisted integral duality, Theorem 9.4**

Source: fan paper, Theorem 8.14.

Hand proof: Put L = m ord(c), where ord(c) = h, and omega = exp(2 pi i/L). A theorem of this library gives n homogeneous polynomials theta_1, ...,
theta_n of degree L + 1 with the following properties: the set of the zeros of the equations theta_j(x) = x_j has (L+1)^n points, the group W and the
multiplication by omega act on it, and a bijection Phi carries this set to the parking functions such that W acts as given and the multiplication by
omega becomes the generator of the rotation. The rotation g is the image of the multiplication by omega. So g^L = 1.

For w in W and an integer v, the parking functions a with w g^v a = a correspond to the points x with omega^v w x = x. The number of these points is
the trace of the permutation x -> omega^v w x on the space with the basis of the points. By the last part of the same theorem, this representation is
isomorphic to the quotient of the polynomial ring by the ideal of the polynomials theta_j - x_j, and the trace of this element is (L+1)^delta with
delta = dim ker(w - omega^v). This is the claim.

Fidelity: W is a finite irreducible reflection group in R^n and c is any Coxeter element of W, so h is written as the order of c. The parameter m is
the printed M. The action of the generator of the rotation on the parking functions is the printed kappa. The exponent v is any integer. The statement
contains also that the rotation is a permutation and that its power with the exponent m ord(c) is 1. -/
def VI_9_4 : Prop :=
  ∀ (n : ℕ) (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (hW : IsFinIrrRefl W)
    (c : W) (hc : IsCoxeterElt W c) (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : m = k + 1),
       ∃ g : Equiv.Perm (RPark W c (k + 1)), (∀ a, (g a).1 = Rgen W c a.1) ∧ g ^ (m * orderOf c) = 1 ∧
      ∀ (w : W) (v : ℤ), Nat.card {a : RPark W c (k + 1) // Ract W w ((g ^ v) a).1 = a.1} =
        (m * orderOf c + 1) ^ finrank ℂ (LinearMap.ker (Matrix.toLin' (cM W w -
          (Complex.exp (2 * Real.pi * Complex.I / ((m : ℂ) * orderOf c))) ^ v • (1 : Matrix (Fin n) (Fin n) ℂ))))
end

section
open F1 F16
variable {B W : Type} [Fintype B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} in
/-- `T_i`: the reflections `t_a` in the roots `± a` of the labels `a` of the column `i`. -/
def colT (χ : Bicolouring cs) (i : ℕ) : Set W :=
  {t | ∃ a ∈ aPos cs, P6V.col χ a = i ∧ ∀ v, CoxeterSystem.geometricRepresentation cs t v = P6V.reflectIn M a v}

variable {W : Type} [Group W] in
/-- the product of a finite set of (commuting) elements -/
noncomputable def varpi (Y : Finset W) : W := Y.toList.prod

/-- **The earlier paper on twisted integral duality, Lemma 9.27** -/
def VI_9_27 : Prop :=
  ∀ (B W : Type) [Fintype B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W) [DecidableEq B] (hM : IsIrreducible M) (χ : Bicolouring cs),
       (∀ i ≤ χ.order + 1, ∀ s ∈ colT χ i, ∀ t ∈ colT χ i, s * t = t * s) ∧
    ∀ v : W, PRINTBR.absOrd cs v (χ.prod true * χ.prod false) →
      ∃! Y : Fin χ.order → Finset W, (∀ i, ∀ t ∈ Y i, t ∈ colT χ (i + 1)) ∧
        v = (List.ofFn fun i => varpi (Y i)).prod ∧ ∑ i, (Y i).card = PRINTBR.reflLen cs v
end

section
open F1 F16 F18
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- **The earlier paper on twisted integral duality, Lemma 9.39** -/
def VI_9_39 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (_hM : IsIrreducible M) (χ : Bicolouring cs) (N : ℕ) (μ ν : ℂ) (hμ : IsPrimitiveRoot μ N) (hν : IsPrimitiveRoot ν N)
    (hN : N ∣ χ.order + 2) (w : W),
       Module.finrank ℂ (Module.End.eigenspace (LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs w)) μ) =
      Module.finrank ℂ (Module.End.eigenspace (LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs w)) ν)
end

section
open MvPolynomial Matrix F16 F18
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
noncomputable local instance instFQ68s (Q : F18.CoxFactor) : Fintype Q.G := Fintype.ofFinite _

/-- For the linear coordinates `x_j = ∑_k A j k X_k` the linear map `x_j ↦ θ_j` commutes with the group: whenever
`g x_j = ∑_k c_k x_k`, also `g θ_j = ∑_k c_k θ_k`. -/
def CoordMap {G : Type} [Group G] {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℂ)
    (θ : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ g j (c : Fin n → ℂ), FCKOSZ.pact ρ g (∑ k, C (A j k) * X k) = ∑ l, C (c l) * ∑ k, C (A l k) * X k →
    FCKOSZ.pact ρ g (θ j) = ∑ l, C (c l) * θ l

/-- **The earlier paper on twisted integral duality, Proposition 9.40** -/
def VI_9_40 : Prop :=
  ∀ (Q : CoxFactor) [LinearOrder (VI96.La Q)],
       (∀ f ∈ VI96.Ga Q, ∀ j, j ≠ Fintype.card Q.B - f.card → Subsingleton (LCTRO.H (VI96.La Q) (VI96.lkG f) j)) ∧
    ∀ (θ : Fin (Fintype.card Q.B) → MvPolynomial (Fin (Fintype.card Q.B)) ℂ) (A : Matrix (Fin (Fintype.card Q.B)) (Fin (Fintype.card Q.B)) ℂ),
      (∀ i, (θ i).IsHomogeneous (Q.chi.order + 1)) → FCKOSZ.IsReg θ → IsUnit A.det → CoordMap (VI96.rF Q) A θ →
      ∃ hs : ∀ g, VI96.Id θ ≤ (VI96.Id θ).comap (FCKOSZ.pact (VI96.rF Q) g), ∀ k i, i ≤ Fintype.card Q.B →
        ((LinearMap.trace ℚ (VI96.UU Q i) (VI96.RU k i) : ℚ) : ℂ) =
          VI96.mu Q k ^ (Fintype.card Q.B - i) * VI96.kirk Q θ hs i (VI96.mu Q k) ∧
        (Nat.card Q.G : ℂ)⁻¹ * ∑ w : Q.G, (VI96.extR Q i).character w * ((LinearMap.trace ℚ _ (VI97.hw Q k w) : ℚ) : ℂ) =
          VI96.mu Q k ^ i * ((LinearMap.trace ℚ (VI96.UU Q i) (VI96.RU k i) : ℚ) : ℂ) ∧
        VI96.mu Q k ^ i * ((LinearMap.trace ℚ (VI96.UU Q i) (VI96.RU k i) : ℚ) : ℂ) =
          VI96.mu Q k ^ Fintype.card Q.B * VI96.kirk Q θ hs i (VI96.mu Q k)
end

section
open F1 F16 F18 F74 ROTCM FANIND
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
/-- Source: fan paper, Theorem 7.3.

Hand proof: The proof joins two theorems of this library. Let Y be the space fixed by the set D, let w keep Y, let theta(z) = w conj(z), and let U be
the fixed space of theta in Y + iY. For z = p + i q this is w p = p and w q = -q, so dim U = d.

(1) The first theorem is the one on the traces of the doubled cluster fan. The cones of the fan in the fixed space of W_Y and theta form a complete
simplicial fan in U. Its rays come from the orbits of vertices. The orbits in the first copy and those in the second copy give the sets P_1 and P_2,
and the subcomplexes induced on them are K_1 and K_2. An element u that commutes with w and keeps Y is orthogonal, commutes with theta and keeps U. It
permutes the cones of the fan and the orbits in each copy.

(2), (3) The complex of the fan is a sphere of the dimension d - 1, and K_1, K_2 are the subcomplexes induced on complementary sets of vertices. The
second theorem gives the duality H_i(K_1) = H^(d-2-i)(K_2), such that u acts on the two sides with the factor delta = det(u on Y with ker(w^2 - 1)) =
1 or -1. For the Euler characteristics this gives the sign (-1)^d. The eigenvalues of w on Y that are not 1 or -1 come in conjugate pairs, so (-1)^d =
(-1)^(dim Y).

Fidelity: All three parts are stated for a finite irreducible coloured system Q. The flat Y is the space fixed by a set D of elements of W. The two
maps S_1 and S_2 are the maps S and S R. The isomorphism depends on the degree i, and one isomorphism serves for all u, as printed. The actions on
homology and cohomology are given by their values on cycles and cocycles. The integrality, homology with the group Z, is kept. -/
def VIII_6_3 : Prop :=
  ∀ (Q : CoxFactor) (D : Set Q.G) (w : Q.G)
    (hw : ∀ y ∈ fixSet Q.cs D, F16.CoxeterSystem.geometricRepresentation Q.cs w y ∈ fixSet Q.cs D)
    (K₁ K₂ : Finset (Finset (AtomOf (CPFVtx Q.B)))) (h₁ : K₁ = KY Q.cs Q.chi D Refl.S w) (h₂ : K₂ = KY Q.cs Q.chi D Refl.SR w)
    (d : ℕ) (hd : d = Module.finrank ℝ (sqFix Q.cs D w)),
       (∃ (U : Submodule ℝ ((Q.B →₀ ℝ) × (Q.B →₀ ℝ))) (ρ : AtomOf (XiVtx Q.B) → (Q.B →₀ ℝ) × (Q.B →₀ ℝ))
        (Φ : Finset (Finset (AtomOf (XiVtx Q.B)))) (P₁ P₂ : Finset (AtomOf (XiVtx Q.B))),
      (IsCompleteFan U ρ Φ ∧ Module.finrank ℝ U = d ∧ Disjoint P₁ P₂ ∧ P₁ ∪ P₂ = verts Φ ∧
        induced Φ P₁ = K₁.image (Finset.map (F74.RowIso.atomEmb false)) ∧
        induced Φ P₂ = K₂.image (Finset.map (F74.RowIso.atomEmb true))) ∧
      ∀ u : Q.G, u * w = w * u → (∀ y ∈ fixSet Q.cs D, F16.CoxeterSystem.geometricRepresentation Q.cs u y ∈ fixSet Q.cs D) →
        (∀ z ∈ U, L90SPH.cAct Q.cs u z ∈ U) ∧
        (∀ z z', L90SPH.cForm Q.M (L90SPH.cAct Q.cs u z) (L90SPH.cAct Q.cs u z') = L90SPH.cForm Q.M z z') ∧
        Φ.image (Finset.image (L90SPH.xiAtomAct Q.cs u)) = Φ ∧
        P₁.image (L90SPH.xiAtomAct Q.cs u) = P₁ ∧ P₂.image (L90SPH.xiAtomAct Q.cs u) = P₂ ∧
        ∀ A, ρ (L90SPH.xiAtomAct Q.cs u A) = L90SPH.cAct Q.cs u (ρ A)) ∧
    LCTRE.rchi K₁ = (-1 : ℤ) ^ Module.finrank ℝ (fixSet Q.cs D) * LCTRE.rchi K₂ ∧
    ∀ i j : ℤ, j = (d : ℤ) - 2 - i →
      ∃ e : homology K₁ i ≃ₗ[ℤ] cohomology K₂ j, ∀ u : Q.G, u * w = w * u →
        (∀ y ∈ fixSet Q.cs D, F16.CoxeterSystem.geometricRepresentation Q.cs u y ∈ fixSet Q.cs D) →
        (K₁.image (Finset.image (P6KCONJ.atomAct Q.cs u)) = K₁ ∧ K₂.image (Finset.image (P6KCONJ.atomAct Q.cs u)) = K₂) ∧
        ∃ hs : ∀ y ∈ sqFix Q.cs D w, F16.CoxeterSystem.geometricRepresentation Q.cs u y ∈ sqFix Q.cs D w,
        ∃ δ : ℤ, (δ = 1 ∨ δ = -1) ∧
        FANEQV.dt (sqFix Q.cs D w) (F16.CoxeterSystem.geometricRepresentation Q.cs u) hs = (δ : ℝ) ∧
        ∃ (U : homology K₁ i →ₗ[ℤ] homology K₁ i) (U' : cohomology K₂ j →ₗ[ℤ] cohomology K₂ j),
          (∀ z : LinearMap.ker (bd K₁ i (i - 1)), ∃ z' : LinearMap.ker (bd K₁ i (i - 1)),
            z'.1 = FANEQV.push K₁ i (P6KCONJ.atomAct Q.cs u) z.1 ∧ U (Submodule.Quotient.mk z) = Submodule.Quotient.mk z') ∧
          (∀ φ : LinearMap.ker (cobd K₂ j (j + 1)), ∃ φ' : LinearMap.ker (cobd K₂ j (j + 1)),
            φ'.1 = φ.1 ∘ₗ FANEQV.push K₂ j (P6KCONJ.atomAct Q.cs u⁻¹) ∧ U' (Submodule.Quotient.mk φ) = Submodule.Quotient.mk φ') ∧
          ∀ x, e (U x) = δ • U' (e x)
end

section
open F1 F16 F18 F74 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSRED FUSSA1
attribute [local instance] FUSS.FussVtx.linearOrder Cop.linearOrder
/-- Source: fan paper, Corollary 12.1, together with the fan on which it counts the cones (Section 12 for n <= 2).

Hand proof: The dimension of V + iV is 2n. For n = 1 and for n = 2 a separate theorem of this library gives a complete fan Phi on the vectors
rho_nu(v), with CPF^(m)(W) induced on each copy, with the invariance under W, zeta and complex conjugation as rules for the vertices, and with the
number of its maximal cones: 4m+4 for n = 1, and 2h(mh+2)(2m+h) for n = 2.

The other claims follow for any fan with these rules. A vertex is a face, so each vertex gives a ray. The vectors are not 0, and two different
vertices never give the same ray. Let A be a set of vertices of one copy whose cone is the cone of a face c. Each ray of A is in cone(c) and in its
own cone, so it is in the cone of the intersection. This intersection is not empty, because the vector is not 0. So A is contained in c, and A is a
face. If a linear bijection T maps the vectors of the vertices to those of the vertices f(a), and f maps faces to faces, then T maps cone(c) to
cone(f(c)). This gives the invariance under w, zeta and complex conjugation.

Fidelity: The count of Corollary 12.1 is as printed, with either colouring and m >= 1. Added: the fan itself with its rays, its induced subcomplexes
and its symmetries. The number for n = 2 comes from another file; the printed count uses the pairs of compatible m-labels. -/
def VIII_9_4 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (hM : IsIrreducible M) (hn : Fintype.card B ≤ 2) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m),
       let ρ : Cop Bool (FussVtx B) → (B →₀ ℝ) × (B →₀ ℝ) := fun a => ray χ m a.cp a.vx
    Module.finrank ℝ ((B →₀ ℝ) × (B →₀ ℝ)) = 2 * Fintype.card B ∧
    ∃ Φ : Finset (Finset (Cop Bool (FussVtx B))), IsCompleteFan ⊤ ρ Φ ∧
      ((∀ a, {a} ∈ Φ ↔ a.vx ∈ verts (cpfL cs χ m)) ∧
        ∀ a, a.vx ∈ verts (cpfL cs χ m) → ρ a ≠ 0 ∧ ∀ a', a'.vx ∈ verts (cpfL cs χ m) → ∀ t : ℝ, 0 < t → ρ a = t • ρ a' → a = a') ∧
      (∀ (ν : Bool) (A : Finset (FussVtx B)), A ⊆ verts (cpfL cs χ m) →
        ((∃ c ∈ Φ, coneOf ρ (A.image (Cop.mk ν)) = coneOf ρ c) ↔ A ∈ cpfL cs χ m)) ∧
      ((∀ w : W, ∀ c ∈ Φ, ∃ c' ∈ Φ, wL cs w '' coneOf ρ c = coneOf ρ c') ∧
        (∀ c ∈ Φ, ∃ c' ∈ Φ, rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) '' coneOf ρ c = coneOf ρ c') ∧
        ∀ c ∈ Φ, ∃ c' ∈ Φ, cj '' coneOf ρ c = coneOf ρ c') ∧
      (Fintype.card B = 1 → (facets Φ).card = 4 * m + 4) ∧
      (Fintype.card B = 2 → (facets Φ).card = 2 * χ.order * (m * χ.order + 2) * (2 * m + χ.order))
end

section
open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A
open FANCHAR (Lists lft time num IsWindow)
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

/-- the function on the labels with the value `x j` at the label `b j` and the value 0 at all other labels -/
noncomputable def labFun (b : B → B →₀ ℝ) (x : B → ℝ) : Lbl cs → ℝ := fun v => ∑ j, if b j = v.1 then x j else 0

/-- `Π`: the point of the maximal cone `τ(C, D, g)` with the coefficients `y` on the vertices of the first copy (over the cluster `C`, list `a`) and `x` on
those of the second copy (over the cluster `D`, list `b`) goes to `(φ, ψ)`, `φ` = the coefficients of the second copy, `ψ` = those of the first copy. -/
def IsPi (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (P : VC cs → TT χ × TT χ) : Prop :=
  ∀ (g : W) (a b : B → B →₀ ℝ) (r : W) (y x : B → ℝ), Lists χ a → Lists χ b → IsTrans χ a b r → (∀ i, 0 ≤ y i) → (∀ j, 0 ≤ x j) →
    (P (toVC cs (CLSTAB.act cs g (pt cs χ k a b r y x)))).1.1 = labFun cs b x ∧
    (P (toVC cs (CLSTAB.act cs g (pt cs χ k a b r y x)))).2.1 = labFun cs a y

/-- `ϑ`: the homeomorphism with `φ(κ₀) ∘ ϑ = q_O`, for the cluster `O` of the negative simple roots -/
def IsTheta (χ : Bicolouring cs) (A : TropAtlas) (s₀ : A.V) (e : B ≃ A.I s₀) (T : TT χ ≃ₜ A.X) : Prop :=
  ∀ G : B → Lbl cs → ℝ, IsG χ CLCHART.O G → ∀ (φ : TT χ) (i : B), (T φ).1 s₀ (e i) = qC G φ.1 i
/-- Source: geometry paper, Main Theorem C and Theorem 7.2.

Hand proof: A decoration exists by a theorem of this library. Fix the cluster O of the negative simple roots. The chart q of the space T of the first
copy (the functions on the labels that are supported on a cluster and are nonnegative) that belongs to O is a homeomorphism of T onto R^n. A theorem
of this library gives a map p from V_C onto R^n x R^n with these properties: it is a proper quotient map, its fibres are the orbits of W, the points
that no reflection fixes are exactly the preimage of the open set that defines the cluster stability space in this chart, and on them p is a covering
map with the group W, and W acts freely on them. The set of these points is path connected.

Put Pi = (q^-1 x q^-1) o p. On the point of the maximal cone (C, D, g) with the coefficients y in the first copy and x in the second copy, the formula
for p in a chart gives the function with the values x on D and the function with the values y on C. So Pi is a map as in the statement. The maximal
cones cover V_C, so Pi is the only such map. Pi is continuous, proper and onto, and its fibres are the orbits, because p has these properties and q^-1
x q^-1 is a homeomorphism.

Now let an atlas with a chart at s_0 be given whose exchange matrix is the one of O. Its chart c is a homeomorphism onto R^n, and theta = c^-1 o q is
the one homeomorphism with the stated property. As the stability space is given by the same inequalities in the chart, (theta x theta) o Pi maps the
regular points onto it. The quotient map factors through the orbits, so it gives homeomorphisms of V_C/W and of V_C^reg/W. The regular points are
open, because they are the complement of finitely many hyperplanes. So the stability space is open, and it is path connected as an image of a path
connected space. The action of W on the regular points is free, and the map onto the stability space is a covering map.

Fidelity: Main Theorem C and Theorem 7.2 for each irreducible W and either colouring. The exchange graph with its atlas is given by the data of an
atlas and one vertex with the exchange matrix of O; the statement is for every such atlas. Theta is given by its value in the chart at O. All claims
of Theorem 7.2 are stated, and also the uniqueness of Pi and of theta. -/
def VIII_10_5 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs),
       (∃ k, IsDecoration cs χ k) ∧ ∀ k, IsDecoration cs χ k →
      (∃! P : VC cs → TT χ × TT χ, IsPi cs χ k P) ∧ ∀ P : VC cs → TT χ × TT χ, IsPi cs χ k P →
        (Continuous P ∧ IsProperMap P ∧ Function.Surjective P ∧ ∀ u v, P u = P v ↔ ∃ g : W, g • v = u) ∧
        ∀ (A : TropAtlas) (s₀ : A.V) (e : B ≃ A.I s₀), (∀ i j, A.v s₀ (e i) (e j) = v0 χ i j) →
          (∃! T : TT χ ≃ₜ A.X, IsTheta cs χ A s₀ e T) ∧ ∀ T : TT χ ≃ₜ A.X, IsTheta cs χ A s₀ e T →
            (∃ Ψ : MulAction.orbitRel.Quotient W (VC cs) ≃ₜ A.X × A.X, (∀ u, Ψ (Quotient.mk _ u) = (T (P u).1, T (P u).2)) ∧
              Ψ '' (Quotient.mk _ '' Reg cs) = A.S) ∧
            Nonempty (MulAction.orbitRel.Quotient W (Reg cs) ≃ₜ A.S) ∧ IsOpen A.S ∧ IsPathConnected A.S ∧
            (∀ u ∈ Reg cs, ∀ w : W, w • u = u → w = 1) ∧
            ∃ h : Set.MapsTo (fun u => (T (P u).1, T (P u).2)) (Reg cs) A.S,
              IsQuotientCoveringMap (h.restrict (fun u => (T (P u).1, T (P u).2)) (Reg cs) A.S) W ∧
              IsCoveringMap (h.restrict (fun u => (T (P u).1, T (P u).2)) (Reg cs) A.S)
end

section
open F1 F16 F18 FUSS P1OF
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

open Classical in
/-- **The earlier paper on shellings, Theorem E** -/
def I_E : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W]
    (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m),
       (∃ ρ, IsLabOrd cs χ m ρ) ∧ ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
      (∀ C : Finset ((B →₀ ℝ) × ℕ), IsCl χ m C → ∀ π : W, π = P1T63.piC cs χ m ρ C →
        P1T64.leT cs π (P1L61.gam χ) ∧ F9.reflLength cs π + (Dset χ m ρ C).card = Fintype.card B ∧
        (Polynomial.X : Polynomial ℤ) ^ (Dset χ m ρ C).card *
            (((Nat.card W / (P1C53B.WF cs χ (Dset χ m ρ C)).card : ℕ) : Polynomial ℤ) * P1C53B.DesF cs χ (Dset χ m ρ C)) =
          Polynomial.X ^ (Fintype.card B - F9.reflLength cs π) *
            ((P1T63.idx cs (PRINTBR.fixSp cs π) : Polynomial ℤ) * P1H12.DesX cs (PRINTBR.fixSp cs π))) ∧
      (∀ π : W, P1T64.leT cs π (P1L61.gam χ) →
        ((gammaP χ m).filter fun C => IsCl χ m C ∧ P1T63.piC cs χ m ρ C = π).card = P1T64.Nm cs χ m π) ∧
      P1OD3.hX (cpfL cs χ m) (Fintype.card B) =
        ∑ π ∈ Finset.univ.filter (fun π : W => P1T64.leT cs π (P1L61.gam χ)), (P1T64.Nm cs χ m π : Polynomial ℤ) *
          (Polynomial.X ^ (Fintype.card B - F9.reflLength cs π) *
            ((P1T63.idx cs (PRINTBR.fixSp cs π) : Polynomial ℤ) * P1H12.DesX cs (PRINTBR.fixSp cs π)))
end

section
open F1 F16 F18 FUSS P1OF
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

open Classical in

def I_6_3 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W]
    (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd cs χ m ρ),
       (∃ μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ, P2T1.IsMobius cs μ) ∧
    ∀ μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ, P2T1.IsMobius cs μ →
      (∃ b : (X : Submodule ℝ (B →₀ ℝ)) → Fin (Module.finrank ℝ X) → ℕ, P1T63.IsExp cs μ b) ∧
      ∀ b : (X : Submodule ℝ (B →₀ ℝ)) → Fin (Module.finrank ℝ X) → ℕ, P1T63.IsExp cs μ b →
        (∀ X : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs X →
          ((∑ C ∈ P1T63.clO cs χ m ρ X, Nat.card W / (P1C53B.WF cs χ (Dset χ m ρ C)).card : ℕ) : ℤ) =
            ((P1T63.orb cs X).ncard : ℤ) * ∏ i : Fin (Module.finrank ℝ X), ((m : ℤ) * (P2L2.hC χ : ℤ) + 1 - (b X i : ℤ)) ∧
          ∑ C ∈ P1T63.clO cs χ m ρ X, (Polynomial.X : Polynomial ℤ) ^ (Dset χ m ρ C).card *
              (((Nat.card W / (P1C53B.WF cs χ (Dset χ m ρ C)).card : ℕ) : Polynomial ℤ) * P1C53B.DesF cs χ (Dset χ m ρ C)) =
            ∑ᶠ (Y : Submodule ℝ (B →₀ ℝ)) (_ : Y ∈ P1T63.orb cs X),
              Polynomial.C (∏ i : Fin (Module.finrank ℝ Y), ((m : ℤ) * (P2L2.hC χ : ℤ) + 1 - (b Y i : ℤ))) *
                Polynomial.X ^ Module.finrank ℝ Y * P1H12.DesX cs Y ∧
          ((∑ π ∈ Finset.univ.filter (fun π : W => P1T63.InNC cs χ π ∧ PRINTBR.fixSp cs π ∈ P1T63.orb cs X),
              P1T63.phi cs χ m ρ π : ℕ) : ℚ) =
            (∏ i : Fin (Module.finrank ℝ X), ((m : ℚ) * (P2L2.hC χ : ℚ) + 1 - (b X i : ℚ))) /
              ((P2T1.cardN cs X : ℚ) / (P2T1.cardWX cs X : ℚ))) ∧
        -- the two sums, whole and grouped by the orbits
        (∀ C, IsCl χ m C → P2T1.IsFlat cs (PRINTBR.fixSp cs (P1T63.piC cs χ m ρ C))) ∧
        P1OD3.hX (cpfL cs χ m) (Fintype.card B) =
          ∑ C ∈ (gammaP χ m).filter (fun C => IsCl χ m C), (Polynomial.X : Polynomial ℤ) ^ (Dset χ m ρ C).card *
            (((Nat.card W / (P1C53B.WF cs χ (Dset χ m ρ C)).card : ℕ) : Polynomial ℤ) * P1C53B.DesF cs χ (Dset χ m ρ C)) ∧
        ∑ C ∈ (gammaP χ m).filter (fun C => IsCl χ m C), (Polynomial.X : Polynomial ℤ) ^ (Dset χ m ρ C).card *
            (((Nat.card W / (P1C53B.WF cs χ (Dset χ m ρ C)).card : ℕ) : Polynomial ℤ) * P1C53B.DesF cs χ (Dset χ m ρ C)) =
          ∑ᶠ (Y : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs Y),
            Polynomial.C (∏ i : Fin (Module.finrank ℝ Y), ((m : ℤ) * (P2L2.hC χ : ℤ) + 1 - (b Y i : ℤ))) *
              Polynomial.X ^ Module.finrank ℝ Y * P1H12.DesX cs Y
end

/-- the thirteen printed statements. -/
def UNIT_JOIN68 : Prop :=
  VI_2_6 ∧ VI_5_7 ∧ VI_7_5 ∧ VI_8_10 ∧ VI_9_4 ∧ VI_9_27 ∧ VI_9_39 ∧ VI_9_40 ∧ VIII_6_3 ∧ VIII_9_4 ∧ VIII_10_5 ∧ I_E ∧ I_6_3

end JOIN68

/-! ## Part 1 of the proof -/
section
namespace JOIN68
open F1 F16 F18
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Odd
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- from an image equality and a simplicial isomorphism: the map of the image equality is an isomorphism -/
theorem iso_of_image {V : Type*} [LinearOrder V] {X Y : Finset (Finset V)} (f : V → V)
    (h1 : Y = X.image (fun A => A.image f)) (h2 : SimpIso X Y) :
    ∃ e : verts X ≃ verts Y, IsSimpIsoMap X Y e ∧ ∀ v, (e v).1 = f v.1 := by
  classical
  obtain ⟨e0, hX, hY, -⟩ := h2
  have hm : ∀ v ∈ verts X, f v ∈ verts Y := by
    intro v hv
    have hs : ({v} : Finset V) ∈ X := (Finset.mem_filter.1 hv).2
    have : ({f v} : Finset V) ∈ Y := by
      rw [h1]; exact Finset.mem_image.2 ⟨{v}, hs, by simp⟩
    exact hY _ this (Finset.mem_singleton_self _)
  have hs : ∀ y ∈ verts Y, ∃ v ∈ verts X, f v = y := by
    intro y hy
    have : ({y} : Finset V) ∈ Y := (Finset.mem_filter.1 hy).2
    rw [h1] at this
    obtain ⟨s, hsX, e⟩ := Finset.mem_image.1 this
    have hy' : y ∈ s.image f := by rw [e]; exact Finset.mem_singleton_self _
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy'
    exact ⟨v, hX s hsX hv, rfl⟩
  let g : verts X → verts Y := fun v => ⟨f v.1, hm v.1 v.2⟩
  have hsur : Function.Surjective g := fun y => by
    obtain ⟨v, hv, e⟩ := hs y.1 y.2
    exact ⟨⟨v, hv⟩, Subtype.ext e⟩
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_surjective_and_card g).2 ⟨hsur, Fintype.card_congr e0⟩
  refine ⟨Equiv.ofBijective g hbij, ⟨hX, hY, fun s => ?_⟩, fun v => rfl⟩
  have key : ∀ s : Finset (verts X), (s.map (Equiv.ofBijective g hbij).toEmbedding).map (Function.Embedding.subtype (· ∈ verts Y))
      = (s.map (Function.Embedding.subtype (· ∈ verts X))).image f := by
    intro s; ext y
    simp only [Finset.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨b.1, ⟨b, hb, rfl⟩, rfl⟩
    · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨g b, ⟨b, hb, rfl⟩, rfl⟩
  rw [key, h1]
  constructor
  · intro h; exact Finset.mem_image.2 ⟨_, h, rfl⟩
  · intro h
    obtain ⟨t, ht, e⟩ := Finset.mem_image.1 h
    have : t = s.map (Function.Embedding.subtype (· ∈ verts X)) := by
      ext v
      constructor
      · intro hv
        have : f v ∈ t.image f := Finset.mem_image_of_mem f hv
        rw [show t.image f = _ from e] at this
        obtain ⟨w, hw, hfw⟩ := Finset.mem_image.1 this
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hw
        have := hbij.1 (a₁ := ⟨v, hX t ht hv⟩) (a₂ := b) (Subtype.ext hfw.symm)
        rw [← this] at hb
        exact Finset.mem_map.2 ⟨_, hb, rfl⟩
      · intro hv
        have hv' : f v ∈ (s.map (Function.Embedding.subtype (· ∈ verts X))).image f := Finset.mem_image_of_mem f hv
        rw [← show t.image f = _ from e] at hv'
        obtain ⟨w, hw, hfw⟩ := Finset.mem_image.1 hv'
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hv
        have := hbij.1 (a₁ := ⟨w, hX t ht hw⟩) (a₂ := b) (Subtype.ext hfw)
        rw [← this]; exact hw
    rw [← this]; exact ht
end Odd

/-- VI 2.6 -/
theorem vi_2_6 (Q : CoxFactor) (ho : Odd Q.chi.order) (u : Q.G) :
    (∃ e : verts (Kfw Q.cs Q.chi Refl.S u) ≃ verts (Kfw Q.cs Q.chi Refl.SR u),
      IsSimpIsoMap (Kfw Q.cs Q.chi Refl.S u) (Kfw Q.cs Q.chi Refl.SR u) e ∧
        ∀ A, (e A).1.val = A.1.val.image ((Rx Q.chi)^[(Q.chi.order + 1) / 2])) ∧
    LCTRE.rchi (Kfw Q.cs Q.chi Refl.S u) = LCTRE.rchi (Kfw Q.cs Q.chi Refl.SR u) ∧
    SG3N.NF Q Refl.S u = SG3N.NF Q Refl.SR u := by
  obtain ⟨h1, h2, h3⟩ := P6P23.unitProof_P6P23
  obtain ⟨e, he, hv⟩ := iso_of_image _ (h2 Q.B Q.G Q.M Q.cs Q.irr Q.chi ho u) (h1 Q.B Q.G Q.M Q.cs Q.irr Q.chi ho u)
  exact ⟨⟨e, he, fun A => congrArg AtomOf.val (hv A)⟩, h3 Q ho u⟩

section Irr
variable {B : Type} {M : CoxeterMatrix B}

theorem irr_of_path {m : ℕ} (σ : B ≃ Fin (m + 1)) (h : ∀ i : Fin m, (M.reindex σ).M i.castSucc i.succ ≠ 2) : IsIrreducible M := by
  have hr : ∀ i : Fin (m + 1), (coxeterGraph M).Reachable (σ.symm 0) (σ.symm i) := by
    intro i
    induction i using Fin.induction with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ i ih =>
      refine ih.trans (SimpleGraph.Adj.reachable ?_)
      refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun e => ?_, Or.inl (h i)⟩
      exact (Fin.castSucc_lt_succ (i := i)).ne (σ.symm.injective e)
  refine ⟨⟨σ.symm 0⟩, ?_⟩
  have : Nonempty B := ⟨σ.symm 0⟩
  refine ⟨fun x y => ?_⟩
  have hx := hr (σ x); have hy := hr (σ y)
  rw [σ.symm_apply_apply] at hx hy
  exact hx.symm.trans hy

theorem irr_H (h : IsH3H4 M) : IsIrreducible M := by
  rcases h with ⟨σ, e⟩ | ⟨σ, e⟩
  · refine irr_of_path (m := 2) σ fun i => ?_
    rw [e]; revert i; decide
  · refine irr_of_path (m := 3) σ fun i => ?_
    rw [e]; revert i; decide

theorem card_H [Fintype B] (h : IsH3H4 M) : 2 ≤ Fintype.card B := by
  rcases h with ⟨σ, -⟩ | ⟨σ, -⟩ <;> · rw [Fintype.card_congr σ]; simp
end Irr

open P6V in
/-- VI 7.5 -/
theorem vi_7_5 (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (hM : IsH3H4 M) (χ : Bicolouring cs) (e : B ≃ Fin (Fintype.card B)) :
    (∃ o, P6THAD.IsDetOrientation χ e o) ∧ ∀ o, P6THAD.IsDetOrientation χ e o →
      (P6THAD.LinkCycles χ o ∧
        Submodule.span ℤ {x : homology (cpf cs χ) ((Fintype.card B : ℤ) - 1) |
          ∃ D ∈ clusters χ, ∃ (z : W) (c : LinearMap.ker (bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 1 - 1))),
            c.1 = P6LKGEN.linkChain χ o D z ∧ x = Submodule.Quotient.mk c} = ⊤) ∧
      P6THAD.LinkMapIso χ o := by
  obtain ⟨-, h1, h2⟩ := P6THAD.unitProof_P6THAD B W M cs (irr_H hM) (card_H hM) χ e
  refine ⟨h1, fun o ho => ?_⟩
  obtain ⟨a, b, -, c, d⟩ := h2 o ho
  exact ⟨⟨c, ((P6LKGEN.unitProof_P6LKGEN B W M cs (irr_H hM) (card_H hM) χ).2.2.2 o a b).1.2.2⟩, d⟩

/-- VI 8.10 -/
theorem vi_8_10 (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (hM : IsIrreducible M) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (hC : C ∈ P6V.clusters χ) :
    (∀ a ∈ aPos cs, ∃! g, P6DOM.IsG χ C a g) ∧
    ∀ g : (B →₀ ℝ) → (B →₀ ℝ), (∀ a ∈ aPos cs, P6DOM.IsG χ C a (g a)) →
      (∀ a ∈ aPos cs, (χ.order ≤ P6V.col χ a → g a = P6V.lpt χ a) ∧
        (¬ χ.order ≤ P6V.col χ a → ∀ i, P6V.lpt χ (Rphi χ a) i ≤ g a i ∧ g a i ≤ P6V.lpt χ a i)) ∧
      (∀ a ∈ aPos cs, ∀ b ∈ aPos cs, a ≠ b →
        F16.CoxeterMatrix.geometricForm M (P6V.lpt χ a) (P6V.lpt χ b) ≤ F16.CoxeterMatrix.geometricForm M (g a) (g b)) ∧
      ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, P6V.col χ a + 2 ≤ P6V.col χ b →
        F16.CoxeterMatrix.geometricForm M (g a) (g b) ≤ F16.CoxeterMatrix.geometricForm M (P6V.lpt χ (Rphi χ a)) (P6V.lpt χ b) := by
  obtain ⟨⟨ν, L, hL⟩, hg, h⟩ := P6SEC8.unitProof_P6SEC8 B W M cs hM χ
  obtain ⟨-, -, -, h1, -⟩ := h ν L hL
  refine ⟨fun a ha => ⟨_, (hg C hC a ha).1, (hg C hC a ha).2⟩, fun g hG => ?_⟩
  have e : ∀ a ∈ aPos cs, g a = P6SEC8.gv χ C a := fun a ha => (hg C hC a ha).2 _ (hG a ha)
  obtain ⟨a1, a2, a3⟩ := h1 C hC
  refine ⟨fun a ha => by rw [e a ha]; exact a1 a ha, fun a ha b hb hab => by rw [e a ha, e b hb]; exact a2 a ha b hb hab,
    fun a ha b hb hab => by rw [e a ha, e b hb]; exact a3 a ha b hb hab⟩

/-- VI 9.39 -/
theorem vi_9_39 (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (_hM : IsIrreducible M) (χ : Bicolouring cs) (N : ℕ) (μ ν : ℂ) (hμ : IsPrimitiveRoot μ N) (hν : IsPrimitiveRoot ν N)
    (hN : N ∣ χ.order + 2) (w : W) :
    Module.finrank ℂ (Module.End.eigenspace (LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs w)) μ) =
      Module.finrank ℂ (Module.End.eigenspace (LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs w)) ν) :=
  C86.gal χ w μ ν ((hμ.pow_eq_one_iff_dvd _).2 hN) (hμ.eq_orderOf.symm.trans hν.eq_orderOf)

section Mod
open P6V P6HLAY P6P34 P6DOM CategoryTheory
open private HXP6DOMAux.cluster_labels HXP6DOMAux.wall_at_label HXP6DOMAux.single_wall_pair from Library.Steps.P6dom

theorem inOmega_iff {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (hM : IsIrreducible M) (χ : Bicolouring cs) {C₀ : Finset (B →₀ ℝ)} (hC : C₀ ∈ clusters χ) (k : B →₀ ℝ) :
    k ∈ Kset χ C₀ ↔ InOmega χ C₀ k := by
  classical
  constructor
  · intro hk
    obtain ⟨hkC, C, hC', r, hr, hkn, hpos⟩ := Finset.mem_filter.1 hk
    have hs : ∀ b ∈ C₀, b ≠ k → b ∈ C := by
      intro b hb hbk
      by_contra hn
      have h2 : ({b, k} : Finset (B →₀ ℝ)) ⊆ C₀ \ C := by
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact Finset.mem_sdiff.2 ⟨hb, hn⟩
        · rw [Finset.mem_singleton.1 hx]; exact Finset.mem_sdiff.2 ⟨hkC, hkn⟩
      have h3 := Finset.card_le_card h2
      rw [Finset.card_pair hbk] at h3
      have h4 := Finset.card_sdiff_add_card_inter C₀ C
      have := hr.2.1
      omega
    have h0 : ∀ b ∈ C₀, b ≠ k → F16.CoxeterMatrix.geometricForm M r (lpt χ b) = 0 := fun b hb hbk =>
      (Glue.geometricForm_comm _ _).trans (hr.2.2.2 b (Finset.mem_inter.2 ⟨hb, hs b hb hbk⟩))
    refine ⟨hkC, r, hr.2.2.1, h0, fun b hb => ?_⟩
    by_cases hbk : b = k
    · rw [hbk]; exact hpos.le
    · exact (h0 b hb hbk).ge
  · rintro ⟨hkC, r, hr, h0, hnn⟩
    obtain ⟨D, hD, r', hr', hoff⟩ := HXP6DOMAux.wall_at_label hC hkC
    have hkD : k ∉ D := (Finset.mem_sdiff.1 (hoff.symm ▸ Finset.mem_singleton_self k)).2
    have h0' : ∀ b ∈ C₀, b ≠ k → F16.CoxeterMatrix.geometricForm M r' (lpt χ b) = 0 := fun b hb hbk => by
      have : b ∈ D := by
        by_contra hn
        exact hbk (Finset.mem_singleton.1 (hoff ▸ Finset.mem_sdiff.2 ⟨hb, hn⟩))
      exact (Glue.geometricForm_comm _ _).trans (hr'.2.2.2 b (Finset.mem_inter.2 ⟨hb, this⟩))
    have hne' := HXP6DOMAux.single_wall_pair hM hC hr' hoff
    have hne : F16.CoxeterMatrix.geometricForm M r (lpt χ k) ≠ 0 := by
      intro hz
      apply Glue.root_ne_zero cs hr.1
      apply HXP6S3Aux.eq_of_cluster_pairings hM hC
      intro b hb
      rw [map_zero, LinearMap.zero_apply]
      by_cases hbk : b = k
      · rw [hbk]; exact hz
      · exact h0 b hb hbk
    have hpos := lt_of_le_of_ne (hnn k hkC) hne.symm
    set t := F16.CoxeterMatrix.geometricForm M r' (lpt χ k) / F16.CoxeterMatrix.geometricForm M r (lpt χ k) with ht
    have e : r' = t • r := by
      apply HXP6S3Aux.eq_of_cluster_pairings hM hC
      intro b hb
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      by_cases hbk : b = k
      · rw [hbk, ht, div_mul_cancel₀ _ hne]
      · rw [h0 b hb hbk, h0' b hb hbk, mul_zero]
    have hrne := Glue.root_ne_zero cs hr.1
    obtain ⟨i, hi⟩ : ∃ i, r i ≠ 0 := by
      by_contra hn; push Not at hn; exact hrne (Finsupp.ext hn)
    have hi0 : 0 < r i := lt_of_le_of_ne (hr.2 i) hi.symm
    have hi' : 0 ≤ t * r i := by have := hr'.2.2.1.2 i; rw [e] at this; exact this
    have ht0 : 0 ≤ t := by
      by_contra hn; push Not at hn; exact absurd hi' (not_le.2 (mul_neg_of_neg_of_pos hn hi0))
    refine Finset.mem_filter.2 ⟨hkC, D, hD, r', hr', hkD, lt_of_le_of_ne ?_ hne'.symm⟩
    have : F16.CoxeterMatrix.geometricForm M r' (lpt χ k) = t * F16.CoxeterMatrix.geometricForm M r (lpt χ k) := by
      rw [ht, div_mul_cancel₀ _ hne]
    rw [this]; exact mul_nonneg ht0 hpos.le

/-- VI 5.7 -/
theorem vi_5_7 (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (hM : IsIrreducible M) (hc : IsCryst M) (χ : Bicolouring cs) :
    Nonempty (HerdModel χ) ∧ ∀ (h : HerdModel χ), ∀ C₀ ∈ clusters χ, ∀ Ω : Finset (B →₀ ℝ), (∀ k, k ∈ Ω ↔ InOmega χ C₀ k) →
      (∀ N : ModuleCat.{0} h.H, Module.Finite h.H N → (TCl h C₀ N ↔ HomZero N (ModuleCat.of h.H ((k : modC χ Ω) → h.Mo k.1)))) ∧
      (∀ N : ModuleCat.{0} h.H, Module.Finite h.H N → (InF h C₀ N ↔ SubU h (modC χ Ω) N)) ∧
      ∀ C ∈ clusters χ, (∀ k ∈ Ω, ModLab χ k → torRad h C (h.Mo k) = ⊥) ↔
        ∀ N : ModuleCat.{0} h.H, Module.Finite h.H N → TCl h C N → TCl h C₀ N := by
  classical
  refine ⟨P6HERDFULL.herdFull B W M cs hM hc χ, fun h C₀ hC Ω hΩ => ?_⟩
  obtain rfl : Ω = Kset χ C₀ := Finset.ext fun k => (hΩ k).trans (inOmega_iff hM χ hC k).symm
  obtain ⟨h1, h2, h3⟩ := (P6MOD51.unitProof_P6MOD51 B W M cs hM χ h C₀ hC).1
  refine ⟨fun N hN => (h1 N hN).trans ⟨fun hz f => ?_, fun hz b hb hm f => ?_⟩, h2, h3⟩
  · refine LinearMap.ext fun x => funext fun k => ?_
    have hk := Finset.mem_filter.1 k.2
    exact LinearMap.congr_fun (hz k.1 hk.1 hk.2 ((LinearMap.proj k).comp f)) x
  · have hk : b ∈ modC χ (Kset χ C₀) := Finset.mem_filter.2 ⟨hb, hm⟩
    have h4 := hz (LinearMap.pi fun k : modC χ (Kset χ C₀) => if e : k = ⟨b, hk⟩ then e ▸ f else 0)
    refine LinearMap.ext fun x => ?_
    have h5 := congrFun (LinearMap.congr_fun h4 x) ⟨b, hk⟩
    have h6 : (LinearMap.pi fun k : modC χ (Kset χ C₀) => if e : k = ⟨b, hk⟩ then e ▸ f else (0 : N →ₗ[h.H] h.Mo k.1)) x ⟨b, hk⟩ = f x := by simp
    exact h6.symm.trans h5
end Mod
end JOIN68
end

/-! ## Part 2 of the proof -/
section
namespace JOIN68
open F1 F16 F18

section PaperI
open FUSS P1OF
open scoped Classical in
theorem exists_labOrd {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ) : ∃ ρ, IsLabOrd cs χ m ρ := by
  let e := (labelsM cs m).equivFin
  let N := (labelsM cs m).card
  let ρ : (B →₀ ℝ) × ℕ → ℕ := fun a => if h : a ∈ labelsM cs m then pos χ m a * N + (e ⟨a, h⟩).1 else 0
  have hρ : ∀ a (h : a ∈ labelsM cs m), ρ a = pos χ m a * N + (e ⟨a, h⟩).1 := fun a h => dite_eq_left h
  have hlt : ∀ a (h : a ∈ labelsM cs m), (e ⟨a, h⟩).1 < N := fun a h => (e ⟨a, h⟩).2
  have hmono : ∀ a ∈ labelsM cs m, ∀ b ∈ labelsM cs m, pos χ m a < pos χ m b → ρ a < ρ b := by
    intro a ha b hb h
    rw [hρ a ha, hρ b hb]
    have h1 := hlt a ha
    have h2 : (pos χ m a + 1) * N ≤ pos χ m b * N := Nat.mul_le_mul_right _ h
    rw [Nat.add_mul, one_mul] at h2
    omega
  refine ⟨ρ, fun a ha b hb hab => ?_, hmono⟩
  have ha' := Finset.mem_coe.1 ha; have hb' := Finset.mem_coe.1 hb
  have hp : pos χ m a = pos χ m b := by
    rcases lt_trichotomy (pos χ m a) (pos χ m b) with h | h | h
    · exact absurd hab (hmono a ha' b hb' h).ne
    · exact h
    · exact absurd hab (hmono b hb' a ha' h).ne'
  rw [hρ a ha', hρ b hb', hp] at hab
  have := e.injective (Fin.ext (Nat.add_left_cancel hab))
  exact congrArg Subtype.val this

open Classical in
/-- The earlier paper on shellings, Theorem E -/
theorem i_E (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W]
    (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) :
    (∃ ρ, IsLabOrd cs χ m ρ) ∧ ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
      (∀ C : Finset ((B →₀ ℝ) × ℕ), IsCl χ m C → ∀ π : W, π = P1T63.piC cs χ m ρ C →
        P1T64.leT cs π (P1L61.gam χ) ∧ F9.reflLength cs π + (Dset χ m ρ C).card = Fintype.card B ∧
        (Polynomial.X : Polynomial ℤ) ^ (Dset χ m ρ C).card *
            (((Nat.card W / (P1C53B.WF cs χ (Dset χ m ρ C)).card : ℕ) : Polynomial ℤ) * P1C53B.DesF cs χ (Dset χ m ρ C)) =
          Polynomial.X ^ (Fintype.card B - F9.reflLength cs π) *
            ((P1T63.idx cs (PRINTBR.fixSp cs π) : Polynomial ℤ) * P1H12.DesX cs (PRINTBR.fixSp cs π))) ∧
      (∀ π : W, P1T64.leT cs π (P1L61.gam χ) →
        ((gammaP χ m).filter fun C => IsCl χ m C ∧ P1T63.piC cs χ m ρ C = π).card = P1T64.Nm cs χ m π) ∧
      P1OD3.hX (cpfL cs χ m) (Fintype.card B) =
        ∑ π ∈ Finset.univ.filter (fun π : W => P1T64.leT cs π (P1L61.gam χ)), (P1T64.Nm cs χ m π : Polynomial ℤ) *
          (Polynomial.X ^ (Fintype.card B - F9.reflLength cs π) *
            ((P1T63.idx cs (PRINTBR.fixSp cs π) : Polynomial ℤ) * P1H12.DesX cs (PRINTBR.fixSp cs π))) := by
  refine ⟨exists_labOrd cs χ m, fun ρ hρ => ?_⟩
  obtain ⟨h1, -⟩ := P1T63.unitProof_P1T63.1 B W M cs hM χ m hm ρ hρ
  obtain ⟨-, -, h2, h3, -⟩ := P1T64.unitProof_P1T64 B W M cs hM χ m hm ρ hρ
  refine ⟨?_, fun π hπ => by rw [← h2 π hπ]; unfold P1T63.phi; congr!, h3⟩
  rintro C hC π rfl
  obtain ⟨⟨a1, a2⟩, -, a3⟩ := h1 C hC
  exact ⟨a1, a2, a3⟩

open Classical in
/-- the sum over all the flats, grouped by the orbits -/
theorem sum_by_orbits {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {ι : Type} (K : Finset ι) (F : ι → Submodule ℝ (B →₀ ℝ)) (hF : ∀ C ∈ K, P2T1.IsFlat cs (F C))
    (t : ι → Polynomial ℤ) (s : Submodule ℝ (B →₀ ℝ) → Polynomial ℤ)
    (h : ∀ X, P2T1.IsFlat cs X → ∑ C ∈ K.filter (fun C => F C ∈ P1T63.orb cs X), t C =
      ∑ᶠ (Y : Submodule ℝ (B →₀ ℝ)) (_ : Y ∈ P1T63.orb cs X), s Y) :
    ∑ C ∈ K, t C = ∑ᶠ (Y : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs Y), s Y := by
  have hfin := HXP1FLMAux.flats_finite cs
  have hself : ∀ X, X ∈ P1T63.orb cs X := fun X => ⟨1, by rw [map_one]; exact (Submodule.map_id X).symm⟩
  have horb : ∀ X Y, P1T63.orb cs Y = P1T63.orb cs X ↔ Y ∈ P1T63.orb cs X := fun X Y =>
    ⟨fun e => e ▸ hself Y, fun e => HXP1T63Aux.orb_eq cs e⟩
  have hR : ∑ᶠ (Y : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs Y), s Y = ∑ Y ∈ hfin.toFinset, s Y :=
    finsum_mem_eq_finite_toFinset_sum s hfin
  rw [hR]
  have hK : ∀ C ∈ K, P1T63.orb cs (F C) ∈ hfin.toFinset.image (P1T63.orb cs) := fun C hC =>
    Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 (hF C hC))
  have hL : ∀ Y ∈ hfin.toFinset, P1T63.orb cs Y ∈ hfin.toFinset.image (P1T63.orb cs) := fun Y hY =>
    Finset.mem_image_of_mem _ hY
  rw [← Finset.sum_fiberwise_of_maps_to hK, ← Finset.sum_fiberwise_of_maps_to hL]
  refine Finset.sum_congr rfl fun O hO => ?_
  obtain ⟨X, hX, rfl⟩ := Finset.mem_image.1 hO
  have hX' : P2T1.IsFlat cs X := hfin.mem_toFinset.1 hX
  have e1 : K.filter (fun C => P1T63.orb cs (F C) = P1T63.orb cs X) = K.filter (fun C => F C ∈ P1T63.orb cs X) :=
    Finset.filter_congr fun C _ => horb X (F C)
  rw [e1, h X hX', finsum_mem_eq_finite_toFinset_sum s (HXP1T63Aux.orb_fin cs X)]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext Y
  rw [Set.Finite.mem_toFinset, Finset.mem_filter, hfin.mem_toFinset, horb]
  exact ⟨fun hY => ⟨HXP1T63Aux.flat_map cs hX' hY, hY⟩, fun hY => hY.2⟩

open Classical in
/-- The earlier paper on shellings, Theorem 6.3 -/
theorem i_6_3 (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W]
    (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd cs χ m ρ) :
    (∃ μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ, P2T1.IsMobius cs μ) ∧
    ∀ μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ, P2T1.IsMobius cs μ →
      (∃ b : (X : Submodule ℝ (B →₀ ℝ)) → Fin (Module.finrank ℝ X) → ℕ, P1T63.IsExp cs μ b) ∧
      ∀ b : (X : Submodule ℝ (B →₀ ℝ)) → Fin (Module.finrank ℝ X) → ℕ, P1T63.IsExp cs μ b →
        (∀ X : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs X →
          ((∑ C ∈ P1T63.clO cs χ m ρ X, Nat.card W / (P1C53B.WF cs χ (Dset χ m ρ C)).card : ℕ) : ℤ) =
            ((P1T63.orb cs X).ncard : ℤ) * ∏ i : Fin (Module.finrank ℝ X), ((m : ℤ) * (P2L2.hC χ : ℤ) + 1 - (b X i : ℤ)) ∧
          ∑ C ∈ P1T63.clO cs χ m ρ X, (Polynomial.X : Polynomial ℤ) ^ (Dset χ m ρ C).card *
              (((Nat.card W / (P1C53B.WF cs χ (Dset χ m ρ C)).card : ℕ) : Polynomial ℤ) * P1C53B.DesF cs χ (Dset χ m ρ C)) =
            ∑ᶠ (Y : Submodule ℝ (B →₀ ℝ)) (_ : Y ∈ P1T63.orb cs X),
              Polynomial.C (∏ i : Fin (Module.finrank ℝ Y), ((m : ℤ) * (P2L2.hC χ : ℤ) + 1 - (b Y i : ℤ))) *
                Polynomial.X ^ Module.finrank ℝ Y * P1H12.DesX cs Y ∧
          ((∑ π ∈ Finset.univ.filter (fun π : W => P1T63.InNC cs χ π ∧ PRINTBR.fixSp cs π ∈ P1T63.orb cs X),
              P1T63.phi cs χ m ρ π : ℕ) : ℚ) =
            (∏ i : Fin (Module.finrank ℝ X), ((m : ℚ) * (P2L2.hC χ : ℚ) + 1 - (b X i : ℚ))) /
              ((P2T1.cardN cs X : ℚ) / (P2T1.cardWX cs X : ℚ))) ∧
        -- the two sums, whole and grouped by the orbits
        (∀ C, IsCl χ m C → P2T1.IsFlat cs (PRINTBR.fixSp cs (P1T63.piC cs χ m ρ C))) ∧
        P1OD3.hX (cpfL cs χ m) (Fintype.card B) =
          ∑ C ∈ (gammaP χ m).filter (fun C => IsCl χ m C), (Polynomial.X : Polynomial ℤ) ^ (Dset χ m ρ C).card *
            (((Nat.card W / (P1C53B.WF cs χ (Dset χ m ρ C)).card : ℕ) : Polynomial ℤ) * P1C53B.DesF cs χ (Dset χ m ρ C)) ∧
        ∑ C ∈ (gammaP χ m).filter (fun C => IsCl χ m C), (Polynomial.X : Polynomial ℤ) ^ (Dset χ m ρ C).card *
            (((Nat.card W / (P1C53B.WF cs χ (Dset χ m ρ C)).card : ℕ) : Polynomial ℤ) * P1C53B.DesF cs χ (Dset χ m ρ C)) =
          ∑ᶠ (Y : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs Y),
            Polynomial.C (∏ i : Fin (Module.finrank ℝ Y), ((m : ℤ) * (P2L2.hC χ : ℤ) + 1 - (b Y i : ℤ))) *
              Polynomial.X ^ Module.finrank ℝ Y * P1H12.DesX cs Y := by
  obtain ⟨-, -, hE, hU⟩ := L93PROD.unitProof_L93PROD
  obtain ⟨h1, h2⟩ := hE B W M cs hM
  refine ⟨h1, fun μ hμ => ⟨h2 μ hμ, fun b hb => ?_⟩⟩
  have h3 := hU.2.2.1 B W M cs hM χ m hm ρ hρ μ hμ b hb
  have hfl : ∀ C, IsCl χ m C → P2T1.IsFlat cs (PRINTBR.fixSp cs (P1T63.piC cs χ m ρ C)) :=
    fun C _ => HXP2T1AAux.HXP2CSAux.isFlat_fixSp cs _
  refine ⟨h3, hfl, P1C53B.unitProof_P1C53B B W M cs hM χ m hm ρ hρ, ?_⟩
  refine sum_by_orbits cs _ (fun C => PRINTBR.fixSp cs (P1T63.piC cs χ m ρ C)) (fun C hC => hfl C (Finset.mem_filter.1 hC).2) _ _
    fun X hX => ?_
  rw [← (h3 X hX).2.1]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  unfold P1T63.clO
  rw [Finset.filter_filter]
end PaperI
end JOIN68
end

/-! ## Part 3 of the proof -/
section
namespace JOIN68
open F1 F16 F18

section Fuss
open F74 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSRED FUSSA1
attribute [local instance] FUSS.FussVtx.linearOrder Cop.linearOrder

theorem cone_image {U ι : Type*} [AddCommGroup U] [Module ℝ U] [DecidableEq ι] (ρ : ι → U) (T : U →ₗ[ℝ] U) (f : ι → ι) (c : Finset ι)
    (hf : ∀ a ∈ c, ρ (f a) = T (ρ a)) (hi : Set.InjOn f ↑c) : T '' coneOf ρ c = coneOf ρ (c.image f) := by
  ext x
  constructor
  · rintro ⟨y, ⟨l, hl, rfl⟩, rfl⟩
    by_cases hc : c.Nonempty
    · obtain ⟨a0, ha0⟩ := hc
      have : Nonempty ι := ⟨a0⟩
      refine ⟨fun b => l (Function.invFunOn f ↑c b), fun b hb => ?_, ?_⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
        exact hl _ (Function.invFunOn_mem ⟨a, ha, rfl⟩)
      · rw [map_sum, Finset.sum_image hi]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [map_smul, hf a ha]; exact congrArg (fun z => l z • T (ρ a)) (hi.leftInvOn_invFunOn ha).symm
    · rw [Finset.not_nonempty_iff_eq_empty.1 hc]
      exact ⟨fun _ => 0, by simp, by simp⟩
  · rintro ⟨l, hl, rfl⟩
    refine ⟨∑ a ∈ c, l (f a) • ρ a, ⟨fun a => l (f a), fun a ha => hl _ (Finset.mem_image_of_mem f ha), rfl⟩, ?_⟩
    rw [map_sum, Finset.sum_image hi]
    exact Finset.sum_congr rfl fun a ha => by rw [map_smul, hf a ha]

/-- complex conjugation as a linear map -/
noncomputable def cjLin (B : Type) : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)) := LinearMap.prodMap LinearMap.id (-LinearMap.id)

theorem fuss_core (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m)
    (hz : ∀ a : Cop Bool (FussVtx B), a.vx ∈ verts (cpfL cs χ m) →
        ray χ m (zt χ m a).cp (zt χ m a).vx = rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) (ray χ m a.cp a.vx))
    (Φ : Finset (Finset (Cop Bool (FussVtx B)))) (h1 : IsFussFan cs χ m Φ) (h2 : ConjInv χ m Φ) (h3 : ∀ c ∈ Φ, c.image (zt χ m) ∈ Φ) :
    let ρ : Cop Bool (FussVtx B) → (B →₀ ℝ) × (B →₀ ℝ) := fun a => ray χ m a.cp a.vx
    (∀ a, {a} ∈ Φ ↔ a.vx ∈ verts (cpfL cs χ m)) ∧
    (∀ a, a.vx ∈ verts (cpfL cs χ m) → ρ a ≠ 0 ∧ ∀ a', a'.vx ∈ verts (cpfL cs χ m) → ∀ t : ℝ, 0 < t → ρ a = t • ρ a' → a = a') ∧
    (∀ (ν : Bool) (A : Finset (FussVtx B)), A ⊆ verts (cpfL cs χ m) →
      ((∃ c ∈ Φ, coneOf ρ (A.image (Cop.mk ν)) = coneOf ρ c) ↔ A ∈ cpfL cs χ m)) ∧
    (∀ w : W, ∀ c ∈ Φ, ∃ c' ∈ Φ, wL cs w '' coneOf ρ c = coneOf ρ c') ∧
    (∀ c ∈ Φ, ∃ c' ∈ Φ, rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) '' coneOf ρ c = coneOf ρ c') ∧
    (∀ c ∈ Φ, ∃ c' ∈ Φ, cj '' coneOf ρ c = coneOf ρ c') := by
  intro ρ
  obtain ⟨hF, hcp, hw, -⟩ := h1
  obtain ⟨r1, r2, -⟩ := unitProof_FUSSRAY B W M cs hM χ m hm
  have hv : ∀ a : Cop Bool (FussVtx B), {a} ∈ Φ ↔ a.vx ∈ verts (cpfL cs χ m) := by
    rintro ⟨b, v⟩
    have := hcp b {v}
    rw [Finset.image_singleton] at this
    rw [this]
    constructor
    · intro h
      exact Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨_, h, Finset.mem_singleton_self v⟩, h⟩
    · intro h; exact (Finset.mem_filter.1 h).2
  have hvc : ∀ c ∈ Φ, ∀ a ∈ c, a.vx ∈ verts (cpfL cs χ m) := fun c hc a ha =>
    (hv a).1 (hF.1.2 c hc {a} (Finset.singleton_subset_iff.2 ha))
  have hd : ∀ a : Cop Bool (FussVtx B), a.vx ∈ verts (cpfL cs χ m) →
      ρ a ≠ 0 ∧ ∀ a' : Cop Bool (FussVtx B), a'.vx ∈ verts (cpfL cs χ m) → ∀ t : ℝ, 0 < t → ρ a = t • ρ a' → a = a' := by
    rintro ⟨b, v⟩ ha
    refine ⟨(r2 v ha b).1, ?_⟩
    rintro ⟨b', v'⟩ ha' t ht e
    obtain ⟨rfl, rfl⟩ := (r2 v ha b).2 v' ha' b' t ht e
    rfl
  have key : ∀ (T : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ))) (f : Cop Bool (FussVtx B) → Cop Bool (FussVtx B)),
      Function.Injective T → (∀ a, a.vx ∈ verts (cpfL cs χ m) → ρ (f a) = T (ρ a)) → (∀ c ∈ Φ, c.image f ∈ Φ) →
      ∀ c ∈ Φ, ∃ c' ∈ Φ, T '' coneOf ρ c = coneOf ρ c' := by
    intro T f hT hf hi c hc
    refine ⟨c.image f, hi c hc, ?_⟩
    rw [cone_image ρ T f c (fun a ha => hf a (hvc c hc a ha))]
    intro a ha a' ha' e
    refine (hd a (hvc c hc a ha)).2 a' (hvc c hc a' ha') 1 one_pos ?_
    rw [one_smul]
    apply hT
    rw [← hf a (hvc c hc a ha), ← hf a' (hvc c hc a' ha')]
    exact congrArg ρ e
  refine ⟨hv, hd, fun ν A hA => ⟨?_, fun h => ⟨_, (hcp ν A).2 h, rfl⟩⟩, fun w => ?_, ?_, ?_⟩
  · rintro ⟨c, hc, e⟩
    rw [← hcp ν A]
    refine hF.1.2 c hc _ fun a ha => ?_
    by_contra hn
    have hav : a.vx ∈ verts (cpfL cs χ m) := by
      obtain ⟨v, hv', rfl⟩ := Finset.mem_image.1 ha; exact hA hv'
    have h4 : ρ a ∈ coneOf ρ c := by
      rw [← e]
      refine ⟨fun x => if x = a then 1 else 0, fun x _ => by dsimp only; split_ifs <;> norm_num, ?_⟩
      simp [ha]
    have h5 : ρ a ∈ coneOf ρ {a} := ⟨fun _ => 1, fun _ _ => zero_le_one, by simp⟩
    have h6 : ρ a ∈ coneOf ρ (c ∩ {a}) := by
      rw [← hF.2.2.2.1 c hc {a} ((hv a).2 hav)]; exact ⟨h4, h5⟩
    rw [Finset.inter_singleton_of_notMem hn] at h6
    obtain ⟨l, -, hl⟩ := h6
    exact (hd a hav).1 (by simpa using hl)
  · refine key (wL cs w) (lft fun _ => fuAct cs w) ?_ ?_ (hw w)
    · intro x y e
      have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e
      exact Prod.ext (F16.Glue.geometricRepresentation_apply_injective cs w e1) (F16.Glue.geometricRepresentation_apply_injective cs w e2)
    · rintro ⟨b, v⟩ ha; exact ((r1 v ha).1 w).2 b
  · refine key (rotL B _) (zt χ m) ?_ (fun a ha => hz a ha) h3
    refine Function.LeftInverse.injective (g := rotL B (-(Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)))) fun z => ?_
    rw [← rotL_add, neg_add_cancel, rotL_apply]; simp
  · have := key (cjLin B) (lft (S12 χ m)) ?_ ?_ h2
    · exact this
    · intro x y e
      have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e
      exact Prod.ext e1 (neg_injective e2)
    · rintro ⟨b, v⟩ ha
      obtain ⟨-, -, -, -, -, c1, c2⟩ := r1 v ha
      cases b
      · exact c1.symm
      · exact c2.symm

theorem viii_9_4 (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (hM : IsIrreducible M) (hn : Fintype.card B ≤ 2) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) :
    let ρ : Cop Bool (FussVtx B) → (B →₀ ℝ) × (B →₀ ℝ) := fun a => ray χ m a.cp a.vx
    Module.finrank ℝ ((B →₀ ℝ) × (B →₀ ℝ)) = 2 * Fintype.card B ∧
    ∃ Φ : Finset (Finset (Cop Bool (FussVtx B))), IsCompleteFan ⊤ ρ Φ ∧
      ((∀ a, {a} ∈ Φ ↔ a.vx ∈ verts (cpfL cs χ m)) ∧
        ∀ a, a.vx ∈ verts (cpfL cs χ m) → ρ a ≠ 0 ∧ ∀ a', a'.vx ∈ verts (cpfL cs χ m) → ∀ t : ℝ, 0 < t → ρ a = t • ρ a' → a = a') ∧
      (∀ (ν : Bool) (A : Finset (FussVtx B)), A ⊆ verts (cpfL cs χ m) →
        ((∃ c ∈ Φ, coneOf ρ (A.image (Cop.mk ν)) = coneOf ρ c) ↔ A ∈ cpfL cs χ m)) ∧
      ((∀ w : W, ∀ c ∈ Φ, ∃ c' ∈ Φ, wL cs w '' coneOf ρ c = coneOf ρ c') ∧
        (∀ c ∈ Φ, ∃ c' ∈ Φ, rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) '' coneOf ρ c = coneOf ρ c') ∧
        ∀ c ∈ Φ, ∃ c' ∈ Φ, cj '' coneOf ρ c = coneOf ρ c') ∧
      (Fintype.card B = 1 → (facets Φ).card = 4 * m + 4) ∧
      (Fintype.card B = 2 → (facets Φ).card = 2 * χ.order * (m * χ.order + 2) * (2 * m + χ.order)) := by
  intro ρ
  refine ⟨by rw [Module.finrank_prod, Module.finrank_finsupp_self, two_mul], ?_⟩
  have hpos : 0 < Fintype.card B := Fintype.card_pos_iff.2 hM.1
  rcases (show Fintype.card B = 1 ∨ Fintype.card B = 2 by omega) with h | h
  · obtain ⟨-, hz, Φ, h1, h2, h3, h4, -⟩ := unitProof_FUSSA1 B W M cs hM h χ m hm
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := fuss_core B W M cs hM χ m hm hz Φ h1 h2 h3
    exact ⟨Φ, h1.1, ⟨a1, a2⟩, a3, ⟨a4, a5, a6⟩, fun _ => h4, fun h' => by omega⟩
  · obtain ⟨-, hz, e, pt, Φ, -, -, -, -, h1, h2, h3, h4, -⟩ := FUSSI2.unitProof_FUSSI2.1 B W M cs hM h χ m hm
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := fuss_core B W M cs hM χ m hm hz Φ h1 h2 h3
    exact ⟨Φ, h1.1, ⟨a1, a2⟩, a3, ⟨a4, a5, a6⟩, fun h' => by omega, fun _ => h4⟩
end Fuss
end JOIN68
end

/-! ## Part 4 of the proof -/
section
namespace JOIN68
open F1 F16 F18

section Refl63
open F74 ROTCM FANIND
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

theorem viii_6_3 (Q : CoxFactor) (D : Set Q.G) (w : Q.G)
    (hw : ∀ y ∈ fixSet Q.cs D, F16.CoxeterSystem.geometricRepresentation Q.cs w y ∈ fixSet Q.cs D)
    (K₁ K₂ : Finset (Finset (AtomOf (CPFVtx Q.B)))) (h₁ : K₁ = KY Q.cs Q.chi D Refl.S w) (h₂ : K₂ = KY Q.cs Q.chi D Refl.SR w)
    (d : ℕ) (hd : d = Module.finrank ℝ (sqFix Q.cs D w)) :
    (∃ (U : Submodule ℝ ((Q.B →₀ ℝ) × (Q.B →₀ ℝ))) (ρ : AtomOf (XiVtx Q.B) → (Q.B →₀ ℝ) × (Q.B →₀ ℝ))
        (Φ : Finset (Finset (AtomOf (XiVtx Q.B)))) (P₁ P₂ : Finset (AtomOf (XiVtx Q.B))),
      (IsCompleteFan U ρ Φ ∧ Module.finrank ℝ U = d ∧ Disjoint P₁ P₂ ∧ P₁ ∪ P₂ = verts Φ ∧
        induced Φ P₁ = K₁.image (Finset.map (F74.RowIso.atomEmb false)) ∧
        induced Φ P₂ = K₂.image (Finset.map (F74.RowIso.atomEmb true))) ∧
      ∀ u : Q.G, u * w = w * u → (∀ y ∈ fixSet Q.cs D, F16.CoxeterSystem.geometricRepresentation Q.cs u y ∈ fixSet Q.cs D) →
        (∀ z ∈ U, L90SPH.cAct Q.cs u z ∈ U) ∧
        (∀ z z', L90SPH.cForm Q.M (L90SPH.cAct Q.cs u z) (L90SPH.cAct Q.cs u z') = L90SPH.cForm Q.M z z') ∧
        Φ.image (Finset.image (L90SPH.xiAtomAct Q.cs u)) = Φ ∧
        P₁.image (L90SPH.xiAtomAct Q.cs u) = P₁ ∧ P₂.image (L90SPH.xiAtomAct Q.cs u) = P₂ ∧
        ∀ A, ρ (L90SPH.xiAtomAct Q.cs u A) = L90SPH.cAct Q.cs u (ρ A)) ∧
    LCTRE.rchi K₁ = (-1 : ℤ) ^ Module.finrank ℝ (fixSet Q.cs D) * LCTRE.rchi K₂ ∧
    ∀ i j : ℤ, j = (d : ℤ) - 2 - i →
      ∃ e : homology K₁ i ≃ₗ[ℤ] cohomology K₂ j, ∀ u : Q.G, u * w = w * u →
        (∀ y ∈ fixSet Q.cs D, F16.CoxeterSystem.geometricRepresentation Q.cs u y ∈ fixSet Q.cs D) →
        (K₁.image (Finset.image (P6KCONJ.atomAct Q.cs u)) = K₁ ∧ K₂.image (Finset.image (P6KCONJ.atomAct Q.cs u)) = K₂) ∧
        ∃ hs : ∀ y ∈ sqFix Q.cs D w, F16.CoxeterSystem.geometricRepresentation Q.cs u y ∈ sqFix Q.cs D w,
        ∃ δ : ℤ, (δ = 1 ∨ δ = -1) ∧
        FANEQV.dt (sqFix Q.cs D w) (F16.CoxeterSystem.geometricRepresentation Q.cs u) hs = (δ : ℝ) ∧
        ∃ (U : homology K₁ i →ₗ[ℤ] homology K₁ i) (U' : cohomology K₂ j →ₗ[ℤ] cohomology K₂ j),
          (∀ z : LinearMap.ker (bd K₁ i (i - 1)), ∃ z' : LinearMap.ker (bd K₁ i (i - 1)),
            z'.1 = FANEQV.push K₁ i (P6KCONJ.atomAct Q.cs u) z.1 ∧ U (Submodule.Quotient.mk z) = Submodule.Quotient.mk z') ∧
          (∀ φ : LinearMap.ker (cobd K₂ j (j + 1)), ∃ φ' : LinearMap.ker (cobd K₂ j (j + 1)),
            φ'.1 = φ.1 ∘ₗ FANEQV.push K₂ j (P6KCONJ.atomAct Q.cs u⁻¹) ∧ U' (Submodule.Quotient.mk φ) = Submodule.Quotient.mk φ') ∧
          ∀ x, e (U x) = δ • U' (e x) := by
  obtain ⟨ω, hω⟩ : ∃ ω : Q.B → Q.B →₀ ℝ, IsFundamentalWeights Q.M ω := F20.Glue.exists_isFundamentalWeights Q.cs
  obtain ⟨k, hk⟩ := F78.decorationExists_glue Q.B Q.G Q.M Q.cs Q.irr Q.chi
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨-, b2⟩, c⟩ := unitProof_FANIND.2 Q ω hω k hk D w hw
  refine ⟨⟨_, _, _, _, _, ⟨a1, a2.trans hd.symm, a3, a4, ?_, ?_⟩, fun u hu hY => ?_⟩, ?_, fun i j hj => ?_⟩
  · rw [h₁]; exact a5 false
  · rw [h₂]; exact a5 true
  · obtain ⟨c1, c2, c3, c4, c5⟩ := c u hu hY
    exact ⟨c1, c2, c3, c4 false, c4 true, c5⟩
  · rw [h₁, h₂]; exact b2
  · subst hd; exact FANEQK.unitProof_FANEQK Q D w hw K₁ K₂ h₁ h₂ i j hj
end Refl63
end JOIN68
end

/-! ## Part 5 of the proof -/
section
namespace JOIN68
open MvPolynomial Module Matrix NCCount C86 VI96

/-- VI 9.4 -/
theorem vi_9_4 (n : ℕ) (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (hW : IsFinIrrRefl W)
    (c : W) (hc : IsCoxeterElt W c) (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : m = k + 1) :
    ∃ g : Equiv.Perm (RPark W c (k + 1)), (∀ a, (g a).1 = Rgen W c a.1) ∧ g ^ (m * orderOf c) = 1 ∧
      ∀ (w : W) (v : ℤ), Nat.card {a : RPark W c (k + 1) // Ract W w ((g ^ v) a).1 = a.1} =
        (m * orderOf c + 1) ^ finrank ℂ (LinearMap.ker (Matrix.toLin' (cM W w -
          (Complex.exp (2 * Real.pi * Complex.I / ((m : ℂ) * orderOf c))) ^ v • (1 : Matrix (Fin n) (Fin n) ℂ)))) := by
  classical
  subst hk
  have hfin : Finite W := hW.fin
  obtain ⟨θ, hS, ⟨Φ, hB, hw, hg⟩, hM⟩ := unit_VI96MOD n W c k hW hc
  have hm' : ((k + 1 : ℕ) : ℂ) = ((k : ℂ) + 1) := by push_cast; rfl
  set ω : ℂ := om W c k with hω
  have hωe : Complex.exp (2 * Real.pi * Complex.I / (((k + 1 : ℕ) : ℂ) * orderOf c)) = ω := rfl
  rw [hωe]
  have hc0 : 0 < orderOf c := orderOf_pos c
  have hL : 0 < (k + 1) * orderOf c := by positivity
  have h0 : (((k + 1 : ℕ) : ℂ) * orderOf c) ≠ 0 := mul_ne_zero (by exact_mod_cast (by omega : k + 1 ≠ 0)) (by exact_mod_cast hc0.ne')
  have hωL : ω ^ ((k + 1) * orderOf c) = 1 := by
    rw [hω, om, ← Complex.exp_nat_mul]
    have e : (((k + 1) * orderOf c : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (((k + 1 : ℕ) : ℂ) * orderOf c)) = 2 * Real.pi * Complex.I := by
      rw [Nat.cast_mul, mul_div_cancel₀ _ h0]
    rw [e, Complex.exp_two_pi_mul_I]
  have hω0 : ω ≠ 0 := Complex.exp_ne_zero _
  have hpow : ∀ (j : ℕ), ∀ x ∈ VT θ, ω ^ j • x ∈ VT θ := by
    intro j x hx
    induction j with
    | zero => rw [pow_zero, one_smul]; exact hx
    | succ j ih => rw [pow_succ', mul_smul]; exact (hg _ ih).1
  have hinv : ω⁻¹ = ω ^ ((k + 1) * orderOf c - 1) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_succ', Nat.sub_add_cancel hL]; exact hωL
  let mω : Equiv.Perm (VT θ) :=
    { toFun := fun x => ⟨ω • x.1, (hg x.1 x.2).1⟩
      invFun := fun x => ⟨ω⁻¹ • x.1, by rw [hinv]; exact hpow _ x.1 x.2⟩
      left_inv := fun x => Subtype.ext (inv_smul_smul₀ hω0 x.1)
      right_inv := fun x => Subtype.ext (smul_inv_smul₀ hω0 x.1) }
  have hmn : ∀ (j : ℕ) (x : VT θ), ((mω ^ j) x).1 = ω ^ j • x.1 := by
    intro j x
    induction j with
    | zero => rw [pow_zero, pow_zero, one_smul]; rfl
    | succ j ih => rw [pow_succ', pow_succ', mul_smul, ← ih]; rfl
  have hmz : ∀ (v : ℤ) (x : VT θ), ((mω ^ v) x).1 = ω ^ v • x.1 := by
    intro v x
    cases v with
    | ofNat j => rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast]; exact hmn j x
    | negSucc j =>
      rw [zpow_negSucc, zpow_negSucc]
      have h := hmn (j + 1) ((mω ^ (j + 1))⁻¹ x)
      rw [show (mω ^ (j + 1)) ((mω ^ (j + 1))⁻¹ x) = x from (mω ^ (j + 1)).apply_symm_apply x] at h
      rw [h, inv_smul_smul₀ (pow_ne_zero _ hω0)]
  let e : VT θ ≃ RPark W c (k + 1) := hB.equiv Φ
  have he : ∀ x, (e x).1 = Φ x.1 := fun x => rfl
  have hgz : ∀ (v : ℤ) (x : VT θ), ((e.permCongrHom mω) ^ v) (e x) = e ((mω ^ v) x) := by
    intro v x
    rw [← map_zpow]
    change e ((mω ^ v) (e.symm (e x))) = _
    rw [e.symm_apply_apply]
  refine ⟨e.permCongrHom mω, fun a => ?_, ?_, fun w v => ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective a
    have := hgz 1 x
    rw [zpow_one, zpow_one] at this
    rw [this, he, he]
    exact (hg x.1 x.2).2
  · rw [← map_pow]
    have : mω ^ ((k + 1) * orderOf c) = 1 := by
      ext x : 2
      rw [hmn, hωL, one_smul]; rfl
    rw [this, map_one]
  · have hVf : Finite (VT θ) := by
      refine Set.finite_coe_iff.2 (Set.finite_of_ncard_ne_zero ?_)
      rw [hS.2.2.2.2.1]; positivity
    have hLz : (((k + 1) * orderOf c : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hL.ne'
    obtain ⟨j, hj⟩ : ∃ j : ℕ, ω ^ v = ω ^ j := by
      refine ⟨(v % (((k + 1) * orderOf c : ℕ) : ℤ)).toNat, ?_⟩
      rw [← zpow_natCast ω, Int.toNat_of_nonneg (Int.emod_nonneg _ hLz)]
      conv_lhs => rw [← Int.emod_add_mul_ediv v (((k + 1) * orderOf c : ℕ) : ℤ)]
      rw [zpow_add₀ hω0, _root_.zpow_mul, zpow_natCast ω ((k + 1) * orderOf c), hωL, _root_.one_zpow, mul_one]
    let F : VT θ → VT θ := fun x => ⟨ω ^ j • (cM W w *ᵥ x.1), hpow j _ (hw w x.1 x.2).1⟩
    have hcard : Nat.card {a : RPark W c (k + 1) // Ract W w (((e.permCongrHom mω) ^ v) a).1 = a.1} = Set.ncard {x | F x = x} := by
      rw [← Nat.card_coe_set_eq]
      refine Nat.card_congr (e.subtypeEquiv fun x => ?_).symm
      rw [hgz, he, he, hmz, ← (hw w (ω ^ v • x.1) (by rw [hj]; exact hpow j _ x.2)).2, hj]
      have hm1 : cM W w *ᵥ (ω ^ j • x.1) = (F x).1 := Matrix.mulVec_smul _ _ _
      rw [hm1]
      exact ⟨fun h => congrArg (fun z : VT θ => Φ z.1) h, fun h => Subtype.ext (hB.injOn (F x).2 x.2 h)⟩
    rw [hcard, hj]
    obtain ⟨ρ, σ, -, hσ, ⟨E, hE⟩, htr⟩ := hM
    have hσF : σ (w, Multiplicative.ofAdd (j : ZMod ((k + 1) * orderOf c))) = Finsupp.lmapDomain ℂ ℂ F := by
      refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
      obtain ⟨y, hy, h⟩ := hσ w j x
      have hyF : y = F x := Subtype.ext hy
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, h, hyF, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    have hconj : σ (w, Multiplicative.ofAdd (j : ZMod ((k + 1) * orderOf c))) = E.conj (ρ (w, Multiplicative.ofAdd (j : ZMod ((k + 1) * orderOf c)))) := by
      refine LinearMap.ext fun x => ?_
      rw [LinearEquiv.conj_apply_apply, hE, E.apply_symm_apply]
    have h1 := htr w j
    rw [← LinearMap.trace_conj' _ E, ← hconj, hσF, trace_perm'] at h1
    exact_mod_cast h1
end JOIN68
end

/-! ## Part 6 of the proof -/
section
namespace JOIN68
open F1 F16

section Rising
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {B W : Type} [Fintype B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- the colouring with the two colours exchanged -/
def swp (χ : Bicolouring cs) : Bicolouring cs where
  colour i := !χ.colour i
  comm i j h := χ.comm i j (by simpa using h)

theorem swp_prod (χ : Bicolouring cs) (b : Bool) : (swp χ).prod b = χ.prod (!b) := by
  unfold Bicolouring.prod
  refine Finset.noncommProd_congr ?_ (fun _ _ => rfl) _
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, swp]
  rcases h : χ.colour i <;> cases b <;> simp [h]

theorem prod_inv (χ : Bicolouring cs) (b : Bool) : (χ.prod b)⁻¹ = χ.prod b := inv_eq_of_mul_eq_one_left (F47.OptApi.prod_mul_self' cs χ b)

theorem coxC_swp (χ : Bicolouring cs) : PRINTBR.coxC (swp χ) = (PRINTBR.coxC χ)⁻¹ := by
  unfold PRINTBR.coxC
  rw [swp_prod, swp_prod, mul_inv_rev, prod_inv, prod_inv]; rfl

theorem hC_swp (χ : Bicolouring cs) : P2L2.hC (swp χ) = χ.order := by
  unfold P2L2.hC
  rw [coxC_swp, orderOf_inv]; rfl

/-- `t` is the reflection in the root `± a` -/
def ReflAt (cs : CoxeterSystem M W) (a : B →₀ ℝ) (t : W) : Prop :=
  ∀ v, CoxeterSystem.geometricRepresentation cs t v = P6V.reflectIn M a v

theorem reflAt_simple (i : B) : ReflAt cs (simpleRoot i) (cs.simple i) := by
  intro v
  rw [Glue.geometricRepresentation_simple_apply, P6V.reflectIn, Glue.geometricForm_simpleRoot_self, div_one, Glue.geometricForm_comm]

theorem reflectIn_neg (a v : B →₀ ℝ) : P6V.reflectIn M (-a) v = P6V.reflectIn M a v := by
  unfold P6V.reflectIn
  simp only [map_neg, LinearMap.neg_apply, neg_neg, smul_neg, mul_neg, neg_div, neg_smul]

theorem reflAt_unique {a : B →₀ ℝ} {s t : W} (hs : ReflAt cs a s) (ht : ReflAt cs a t) : s = t :=
  Glue.geometricRepresentation_injective cs (LinearMap.ext fun v => (hs v).trans (ht v).symm)

theorem reflAt_conj (g : W) {a : B →₀ ℝ} {t : W} (ht : ReflAt cs a t) :
    ReflAt cs (CoxeterSystem.geometricRepresentation cs g a) (g * t * g⁻¹) := by
  intro v
  rw [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_mul_apply, ht]
  unfold P6V.reflectIn
  have e : v = CoxeterSystem.geometricRepresentation cs g (CoxeterSystem.geometricRepresentation cs g⁻¹ v) :=
    (Glue.geometricRepresentation_apply_inv_apply cs g v).symm
  conv_rhs => rw [e]
  rw [map_sub, map_smul, Glue.geometricForm_geometricRepresentation, Glue.geometricForm_geometricRepresentation]

theorem blk_iff [DecidableEq B] (hM : IsIrreducible M) (χ : Bicolouring cs) :
    ∀ i, i ≤ χ.order + 1 → ∀ t, t ∈ P2L2.blk (swp χ) i ↔ ∃ a ∈ lev χ i, ReflAt cs a t := by
  have hL := F72.Rot.levelsL1_of cs hM χ
  intro i
  induction i using Nat.twoStepInduction with
  | zero =>
    intro _ t
    have e : lev χ 0 = {a | ∃ j, χ.colour j = false ∧ a = -simpleRoot j} := by simp [lev]
    rw [e]
    simp only [P2L2.blk, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, swp]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨_, ⟨j, by simpa using hj, rfl⟩, fun v => (reflAt_simple j v).trans (reflectIn_neg _ _).symm⟩
    · rintro ⟨a, ⟨j, hj, rfl⟩, h⟩
      exact ⟨j, by simpa using hj, reflAt_unique (reflAt_simple j) fun v => (h v).trans (reflectIn_neg _ _)⟩
  | one =>
    intro _ t
    have e : lev χ 1 = {a | ∃ j, χ.colour j = true ∧ a = simpleRoot j} := by simp [lev]
    rw [e]
    simp only [P2L2.blk, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, swp]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨_, ⟨j, by simpa using hj, rfl⟩, reflAt_simple j⟩
    · rintro ⟨a, ⟨j, hj, rfl⟩, h⟩
      exact ⟨j, by simpa using hj, reflAt_unique (reflAt_simple j) h⟩
  | more i ih _ =>
    intro hi t
    have ih' := ih (by omega)
    obtain ⟨htop, hlast⟩ := F44.top_levels cs χ hL
    have hR : ∀ a ∈ lev χ i, Rphi χ a = CoxeterSystem.geometricRepresentation cs (PRINTBR.coxC χ) a := by
      intro a ha
      unfold Rphi
      rw [ite_eq_right, ite_eq_right]
      · rfl
      · rintro ⟨j, hj, e⟩
        have : a ∈ lev χ (χ.order + 1) := by rw [hlast]; exact ⟨j, hj, e⟩
        have := F72.Lev.lev_unique cs hM χ ha this (by omega) le_rfl
        omega
      · rintro ⟨j, hj, e⟩
        have : a ∈ lev χ χ.order := by rw [htop]; exact ⟨j, hj, e⟩
        have := F72.Lev.lev_unique cs hM χ ha this (by omega) (by omega)
        omega
    have hlev : lev χ (i + 2) = Rphi χ '' lev χ i := F47.Shared.lev_add_two χ i
    rw [hlev, P2L2.blk]
    simp only [List.mem_map, coxC_swp, inv_inv]
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨a, ha, h⟩ := (ih' s).1 hs
      exact ⟨_, ⟨a, ha, rfl⟩, by rw [hR a ha]; exact reflAt_conj _ h⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, h⟩
      rw [hR a ha] at h
      refine ⟨(PRINTBR.coxC χ)⁻¹ * t * PRINTBR.coxC χ, (ih' _).2 ⟨a, ha, ?_⟩, by group⟩
      have h1 := reflAt_conj (PRINTBR.coxC χ)⁻¹ h
      rwa [Glue.geometricRepresentation_inv_apply_apply, inv_inv] at h1

theorem colT_eq [DecidableEq B] (hM : IsIrreducible M) (χ : Bicolouring cs) {i : ℕ} (hi : i ≤ χ.order + 1) (t : W) :
    t ∈ colT χ i ↔ t ∈ P2L2.blk (swp χ) i := by
  have hL := F72.Rot.levelsL1_of cs hM χ
  rw [blk_iff hM χ i hi]
  constructor
  · rintro ⟨a, ha, hc, h⟩
    obtain ⟨p, ⟨hp, hal⟩, -⟩ := hL.2.1 a ha
    have := HXP6S3Aux.col_eq_at_level hM hp hal
    have e : p = i := this.symm.trans hc
    subst e
    exact ⟨a, hal, h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨a, hL.1 i hi ha, HXP6S3Aux.col_eq_at_level hM hi ha, h⟩

theorem blk_comm (χ : Bicolouring cs) : ∀ i, ∀ s ∈ P2L2.blk χ i, ∀ t ∈ P2L2.blk χ i, s * t = t * s := by
  intro i
  induction i using Nat.twoStepInduction with
  | zero | one =>
    intro s hs t ht
    simp only [P2L2.blk, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hs ht
    obtain ⟨j, hj, rfl⟩ := hs; obtain ⟨k, hk, rfl⟩ := ht
    exact χ.comm j k (hj.trans hk.symm)
  | more i ih _ =>
    intro s hs t ht
    simp only [P2L2.blk, List.mem_map] at hs ht
    obtain ⟨s, hs, rfl⟩ := hs; obtain ⟨t, ht, rfl⟩ := ht
    have := ih s hs t ht
    calc _ = (PRINTBR.coxC χ)⁻¹ * (s * t) * PRINTBR.coxC χ := by group
      _ = _ := by rw [this]; group

theorem blk_sq (χ : Bicolouring cs) : ∀ i, ∀ s ∈ P2L2.blk χ i, s⁻¹ = s := by
  intro i
  induction i using Nat.twoStepInduction with
  | zero | one =>
    intro s hs
    simp only [P2L2.blk, List.mem_map] at hs
    obtain ⟨j, -, rfl⟩ := hs
    exact cs.inv_simple j
  | more i ih _ =>
    intro s hs
    simp only [P2L2.blk, List.mem_map] at hs
    obtain ⟨s, hs, rfl⟩ := hs
    rw [mul_inv_rev, mul_inv_rev, inv_inv, ih s hs, mul_assoc]

theorem prod_flatMap_eq {G : Type*} [Group G] (l : List ℕ) (f : ℕ → List G) : (l.flatMap f).prod = (l.map fun i => (f i).prod).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.prod_append, ih, List.map_cons, List.prod_cons]

theorem varpi_filter (χ : Bicolouring cs) (i : ℕ) (hnd : (P2L2.blk χ i).Nodup) (S Y : Finset W)
    (hY : ∀ t, t ∈ Y ↔ t ∈ S ∧ t ∈ P2L2.blk χ i) :
    varpi Y = ((P2L2.blk χ i).filter (fun t => decide (t ∈ S))).prod ∧
      Y.card = ((P2L2.blk χ i).filter (fun t => decide (t ∈ S))).length := by
  have hp : List.Perm Y.toList ((P2L2.blk χ i).filter (fun t => decide (t ∈ S))) := by
    refine (List.perm_ext_iff_of_nodup Y.nodup_toList (hnd.filter _)).2 fun t => ?_
    rw [Finset.mem_toList, hY, List.mem_filter, decide_eq_true_iff, and_comm]
  refine ⟨hp.prod_eq' ?_, by rw [← hp.length_eq, Finset.length_toList]⟩
  refine List.Pairwise.imp_of_mem (R := fun _ _ => True) (fun ha hb _ => ?_) (List.pairwise_of_forall (fun _ _ => trivial))
  rw [Finset.mem_toList, hY] at ha hb
  exact blk_comm χ i _ ha.2 _ hb.2

/-- VI 9.27 -/
theorem vi_9_27 [DecidableEq B] (hM : IsIrreducible M) (χ : Bicolouring cs) :
    (∀ i ≤ χ.order + 1, ∀ s ∈ colT χ i, ∀ t ∈ colT χ i, s * t = t * s) ∧
    ∀ v : W, PRINTBR.absOrd cs v (χ.prod true * χ.prod false) →
      ∃! Y : Fin χ.order → Finset W, (∀ i, ∀ t ∈ Y i, t ∈ colT χ (i + 1)) ∧
        v = (List.ofFn fun i => varpi (Y i)).prod ∧ ∑ i, (Y i).card = PRINTBR.reflLen cs v := by
  refine ⟨fun i hi s hs t ht => blk_comm (swp χ) i s ((colT_eq hM χ hi s).1 hs) t ((colT_eq hM χ hi t).1 ht), fun v hv => ?_⟩
  set h := χ.order with hh
  set bl := P2L2.blk (swp χ) with hbl
  set L₀ := (List.range' 1 h).flatMap bl with hL₀
  have hnd : L₀.Nodup := by
    have := (P2BLK.unitProof_P2BLK B W M cs (swp χ) hM).1
    unfold P2BLK.BLOCKS_A at this
    rwa [hC_swp] at this
  have hndi : ∀ i, 1 ≤ i → i ≤ h → (bl i).Nodup := by
    intro i h1 h2
    exact (List.nodup_flatMap.1 hnd).1 i (List.mem_range'_1.2 ⟨h1, by omega⟩)
  have hdis : ∀ i j, 1 ≤ i → i ≤ h → 1 ≤ j → j ≤ h → ∀ t, t ∈ bl i → t ∈ bl j → i = j := by
    intro i j h1 h2 h3 h4 t hi hj
    by_contra hne
    have hpw := (List.nodup_flatMap.1 hnd).2
    have hsym : ∀ a ∈ List.range' 1 h, ∀ b ∈ List.range' 1 h, a ≠ b → List.Disjoint (bl a) (bl b) := by
      intro a ha b hb hab
      have hq : List.Pairwise (fun a b => a ≠ b → List.Disjoint (bl a) (bl b)) (List.range' 1 h) := List.Pairwise.imp (S := fun a b => a ≠ b → List.Disjoint (bl a) (bl b)) (fun hab _ => hab) hpw
      have hq' : List.Pairwise (flip fun a b => a ≠ b → List.Disjoint (bl a) (bl b)) (List.range' 1 h) :=
        List.Pairwise.imp (S := flip fun a b => a ≠ b → List.Disjoint (bl a) (bl b)) (fun hab _ => (List.disjoint_comm.1 hab)) hpw
      exact List.Pairwise.forall_of_forall_of_flip (R := fun a b => a ≠ b → List.Disjoint (bl a) (bl b))
        (fun x _ hx => absurd rfl hx) hq hq' ha hb hab
    exact hsym i (List.mem_range'_1.2 ⟨h1, by omega⟩) j (List.mem_range'_1.2 ⟨h3, by omega⟩) hne hi hj
  have hcol : ∀ (i : Fin h) (t : W), t ∈ colT χ ((i : ℕ) + 1) ↔ t ∈ bl ((i : ℕ) + 1) := fun i t =>
    colT_eq hM χ (by have := i.2; omega) t
  -- the product and the size for a set of letters
  have key : ∀ (S : Finset W) (Y : Fin h → Finset W), (∀ i t, t ∈ Y i ↔ t ∈ S ∧ t ∈ bl ((i : ℕ) + 1)) →
      (List.ofFn fun i => varpi (Y i)).prod = ((L₀.reverse.filter fun t => decide (t ∈ S)).prod)⁻¹ ∧
        ∑ i, (Y i).card = (L₀.reverse.filter fun t => decide (t ∈ S)).length := by
    intro S Y hY
    have hr : List.range' 1 h = List.ofFn fun i : Fin h => (i : ℕ) + 1 := by
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      rw [List.getElem_range', List.getElem_ofFn]; simp [add_comm]
    have hv1 := fun i : Fin h => varpi_filter (swp χ) ((i : ℕ) + 1) (hndi _ (by omega) (by have := i.2; omega)) S (Y i) (hY i)
    have e1 : (L₀.filter fun t => decide (t ∈ S)) = (List.range' 1 h).flatMap fun i => (bl i).filter fun t => decide (t ∈ S) := by
      rw [hL₀, List.filter_flatMap]
    have hinv : ∀ t ∈ L₀.filter (fun t => decide (t ∈ S)), t⁻¹ = t := by
      intro t ht
      obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 (List.mem_filter.1 ht).1
      exact blk_sq (swp χ) i t hi
    constructor
    · rw [List.filter_reverse, List.prod_reverse_noncomm, inv_inv, List.map_congr_left hinv, List.map_id', e1, prod_flatMap_eq, hr,
        List.map_ofFn]
      exact congrArg List.prod (congrArg List.ofFn (funext fun i => (hv1 i).1))
    · rw [List.filter_reverse, List.length_reverse, e1, List.length_flatMap, hr, List.map_ofFn, List.sum_ofFn]
      exact Finset.sum_congr rfl fun i _ => (hv1 i).2
  have hvi : PRINTBR.absOrd cs v⁻¹ (PRINTBR.coxC (swp χ)) := by
    unfold PRINTBR.absOrd at hv ⊢
    rw [coxC_swp]
    unfold PRINTBR.coxC
    rw [HXPRINTBR.reflLen_inv, HXPRINTBR.reflLen_inv, ← hv]
    congr 1
    rw [← HXPRINTBR.reflLen_inv cs (v⁻¹ * _), ← HXPRINTBR.reflLen_conj cs v (((v⁻¹ * _)⁻¹))]
    congr 1; group
  have hP := P2EL.unitProof_P2EL B W M cs (swp χ) hM ⟨v⁻¹, hvi⟩
  rw [hC_swp] at hP
  change ∃! f : Finset (Fin L₀.reverse.length), _ at hP
  have hndr : L₀.reverse.Nodup := List.nodup_reverse.2 hnd
  have hget : Function.Injective L₀.reverse.get := List.nodup_iff_injective_get.1 hndr
  have hsel : ∀ (f : Finset (Fin L₀.reverse.length)) (S : Finset W), (∀ k, L₀.reverse.get k ∈ S ↔ k ∈ f) →
      ((List.finRange L₀.reverse.length).filter (fun k => decide (k ∈ f))).map L₀.reverse.get = L₀.reverse.filter fun t => decide (t ∈ S) := by
    intro f S hS
    conv_rhs => rw [← List.map_get_finRange L₀.reverse]
    rw [List.filter_map]
    congr 1
    refine List.filter_congr fun k _ => ?_
    simp only [Function.comp_apply, decide_eq_decide]
    exact (hS k).symm
  have hlen : ∀ (f : Finset (Fin L₀.reverse.length)) (S : Finset W), (∀ k, L₀.reverse.get k ∈ S ↔ k ∈ f) →
      (L₀.reverse.filter fun t => decide (t ∈ S)).length = f.card := by
    intro f S hS
    rw [← hsel f S hS, List.length_map]
    have : ((List.finRange L₀.reverse.length).filter (fun k => decide (k ∈ f))).toFinset = f := by
      ext k; simp
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _), this]
  obtain ⟨f, ⟨hf1, hf2⟩, huniq⟩ := hP
  have hmemL : ∀ t (i : Fin h), t ∈ bl ((i : ℕ) + 1) → t ∈ L₀.reverse := fun t i ht =>
    List.mem_reverse.2 (List.mem_flatMap.2 ⟨_, List.mem_range'_1.2 ⟨by omega, by have := i.2; omega⟩, ht⟩)
  let S : Finset W := f.image L₀.reverse.get
  have hS : ∀ k, L₀.reverse.get k ∈ S ↔ k ∈ f := fun k => Finset.mem_image.trans
    ⟨fun ⟨j, hj, e⟩ => hget e ▸ hj, fun hk => ⟨k, hk, rfl⟩⟩
  have hYm : ∀ (i : Fin h) t, t ∈ S.filter (fun t => t ∈ bl ((i : ℕ) + 1)) ↔ t ∈ S ∧ t ∈ bl ((i : ℕ) + 1) := fun i t => Finset.mem_filter
  refine ⟨fun i => S.filter (fun t => t ∈ bl ((i : ℕ) + 1)), ⟨fun i t ht => (hcol i t).2 (Finset.mem_filter.1 ht).2, ?_, ?_⟩, ?_⟩
  · rw [(key S _ hYm).1, ← hsel f S hS, hf1, inv_inv]
  · rw [(key S _ hYm).2, hlen f S hS, hf2, HXPRINTBR.reflLen_inv]
  · rintro Y' ⟨h1, h2, h3⟩
    let S' : Finset W := Finset.univ.biUnion Y'
    have hYm' : ∀ i t, t ∈ Y' i ↔ t ∈ S' ∧ t ∈ bl ((i : ℕ) + 1) := by
      intro i t
      constructor
      · intro ht; exact ⟨Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ht⟩, (hcol i t).1 (h1 i t ht)⟩
      · rintro ⟨ht, hti⟩
        obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 ht
        have := hdis _ _ (by omega) (by have := j.2; omega) (by omega) (by have := i.2; omega) t ((hcol j t).1 (h1 j t hj)) hti
        have e : j = i := Fin.ext (by omega)
        exact e ▸ hj
    let f' : Finset (Fin L₀.reverse.length) := Finset.univ.filter fun k => L₀.reverse.get k ∈ S'
    have hS' : ∀ k, L₀.reverse.get k ∈ S' ↔ k ∈ f' := fun k => by simp [f']
    have hff : f' = f := by
      refine huniq f' ⟨?_, ?_⟩
      · rw [hsel f' S' hS', ← inv_inv (List.prod _), ← (key S' Y' hYm').1, ← h2]
      · rw [← hlen f' S' hS', ← (key S' Y' hYm').2, h3, HXPRINTBR.reflLen_inv]
    funext i
    ext t
    rw [hYm', hYm]
    refine and_congr_left fun hti => ?_
    obtain ⟨k, rfl⟩ := List.mem_iff_get.1 (hmemL t i hti)
    rw [hS', hS, hff]

end Rising
end JOIN68
end

/-! ## Part 7 of the proof -/
section
namespace JOIN68
open MvPolynomial Matrix F16 F18
section Links
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
noncomputable local instance instFQ68 (Q : F18.CoxFactor) : Fintype Q.G := Fintype.ofFinite _

theorem coordMap_dual {G : Type} [Group G] {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (hA : IsUnit A.det)
    (θ : Fin n → MvPolynomial (Fin n) ℂ) (h : CoordMap ρ A θ) : FCKOSZ.IsDual ρ θ := by
  have hA1 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
  have hA2 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  refine ⟨A⁻¹, (Matrix.isUnit_nonsing_inv_det_iff).2 hA, fun g i => ?_⟩
  set R := (ρ g⁻¹).map (algebraMap ℝ ℂ) with hR
  have h1 : ∀ j, FCKOSZ.pact ρ g (θ j) = FCKOSZ.comb (A * R * A⁻¹) θ j := by
    intro j
    refine h g j (fun l => (A * R * A⁻¹) j l) ?_
    change FCKOSZ.pact ρ g (FCKOSZ.comb A X j) = FCKOSZ.comb (A * R * A⁻¹) (FCKOSZ.comb A X) j
    rw [FCKOSZ.map_comb, FCKOSZ.comb_comb, Matrix.mul_assoc, hA1, Matrix.mul_one, ← FCKOSZ.comb_comb]
    exact congrArg (fun f => FCKOSZ.comb A f j) (funext fun i => FCKOSZ.pact_X ρ g i)
  rw [FCKOSZ.map_comb, FCKOSZ.comb_comb, show (fun j => FCKOSZ.pact ρ g (θ j)) = FCKOSZ.comb (A * R * A⁻¹) θ from funext h1,
    FCKOSZ.comb_comb, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hA1, Matrix.one_mul]

/-- VI 9.40 -/
theorem vi_9_40 (Q : CoxFactor) [LinearOrder (VI96.La Q)] :
    (∀ f ∈ VI96.Ga Q, ∀ j, j ≠ Fintype.card Q.B - f.card → Subsingleton (LCTRO.H (VI96.La Q) (VI96.lkG f) j)) ∧
    ∀ (θ : Fin (Fintype.card Q.B) → MvPolynomial (Fin (Fintype.card Q.B)) ℂ) (A : Matrix (Fin (Fintype.card Q.B)) (Fin (Fintype.card Q.B)) ℂ),
      (∀ i, (θ i).IsHomogeneous (Q.chi.order + 1)) → FCKOSZ.IsReg θ → IsUnit A.det → CoordMap (VI96.rF Q) A θ →
      ∃ hs : ∀ g, VI96.Id θ ≤ (VI96.Id θ).comap (FCKOSZ.pact (VI96.rF Q) g), ∀ k i, i ≤ Fintype.card Q.B →
        ((LinearMap.trace ℚ (VI96.UU Q i) (VI96.RU k i) : ℚ) : ℂ) =
          VI96.mu Q k ^ (Fintype.card Q.B - i) * VI96.kirk Q θ hs i (VI96.mu Q k) ∧
        (Nat.card Q.G : ℂ)⁻¹ * ∑ w : Q.G, (VI96.extR Q i).character w * ((LinearMap.trace ℚ _ (VI97.hw Q k w) : ℚ) : ℂ) =
          VI96.mu Q k ^ i * ((LinearMap.trace ℚ (VI96.UU Q i) (VI96.RU k i) : ℚ) : ℂ) ∧
        VI96.mu Q k ^ i * ((LinearMap.trace ℚ (VI96.UU Q i) (VI96.RU k i) : ℚ) : ℂ) =
          VI96.mu Q k ^ Fintype.card Q.B * VI96.kirk Q θ hs i (VI96.mu Q k) := by
  refine ⟨fun f hf j hj => VI96.lk_vanish hf j hj, fun θ A h1 h2 hA h3 => ?_⟩
  have hp : VI96.Par1 Q θ := ⟨h1, h2, coordMap_dual _ A hA θ h3⟩
  obtain ⟨h, hh⟩ := VI96.unit_VI96TR Q θ hp
  obtain ⟨h', hh'⟩ := VI96.unit_VI96MEAN Q θ hp
  refine ⟨h, fun k i hi => ⟨hh k i hi, ?_⟩⟩
  have h4 := hh' k i hi (VI97.gw Q k) (VI97.gw_val Q k) (fun w m => VI96.puH (VI97.gw Q k w) (VI97.gw_iff Q k w) m) (VI97.hw_induced Q k)
  exact ⟨h4.1, h4.1.symm.trans h4.2⟩

/-- the numbers of the statement: the rotation of the labels, `μ`, the graded multiplicity. -/
theorem vi_9_40_defs (Q : CoxFactor) (k : ℕ) (a : VI96.La Q) :
    ((VI96.th Q k a).1 = (Rphi Q.chi)^[k] a.1) ∧ VI96.mu Q k = Complex.exp (2 * Real.pi * Complex.I * k / (Q.chi.order + 2)) := ⟨rfl, rfl⟩
end Links
end JOIN68
end

/-! ## Part 8 of the proof -/
section
namespace JOIN68
open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A
open FANCHAR (Lists lft time num IsWindow)

section Stab
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

theorem ofF_labFun {χ : Bicolouring cs} {b : B → B →₀ ℝ} (hb : Lists χ b) (x : B → ℝ) : ofF cs (labFun cs b x) = vec b x := by
  ext y
  by_cases hy : y ∈ aPos cs
  · rw [show y = (⟨y, hy⟩ : Lbl cs).1 from rfl, ofF_apply]
    unfold labFun vec
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finsupp.single_apply]
  · rw [ofF_out cs _ hy]
    symm
    by_contra h
    have : ¬ ∀ j, b j ≠ y := fun hc => h (vec_out x hc)
    push Not at this
    obtain ⟨j, rfl⟩ := this
    exact hy (FANCHAR.mem_ap cs χ hb j)

theorem labFun_TT {χ : Bicolouring cs} {b : B → B →₀ ℝ} (hb : Lists χ b) {x : B → ℝ} (hx : ∀ j, 0 ≤ x j) : labFun cs b x ∈ TT χ := by
  have h0 : ∀ v, 0 ≤ labFun cs b x v := fun v => Finset.sum_nonneg fun j _ => by split_ifs; exacts [hx j, le_rfl]
  have h1 : ∀ v : Lbl cs, labFun cs b x v ≠ 0 → ∃ j, b j = v.1 := by
    intro v hv
    by_contra hc; push Not at hc
    exact hv (Finset.sum_eq_zero fun j _ => ite_eq_right (hc j))
  exact ((TTD_iff cs χ hb).2 ⟨h0, h1⟩).1

theorem viii_10_5 (hM : IsIrreducible M) (χ : Bicolouring cs) :
    (∃ k, IsDecoration cs χ k) ∧ ∀ k, IsDecoration cs χ k →
      (∃! P : VC cs → TT χ × TT χ, IsPi cs χ k P) ∧ ∀ P : VC cs → TT χ × TT χ, IsPi cs χ k P →
        (Continuous P ∧ IsProperMap P ∧ Function.Surjective P ∧ ∀ u v, P u = P v ↔ ∃ g : W, g • v = u) ∧
        ∀ (A : TropAtlas) (s₀ : A.V) (e : B ≃ A.I s₀), (∀ i j, A.v s₀ (e i) (e j) = v0 χ i j) →
          (∃! T : TT χ ≃ₜ A.X, IsTheta cs χ A s₀ e T) ∧ ∀ T : TT χ ≃ₜ A.X, IsTheta cs χ A s₀ e T →
            (∃ Ψ : MulAction.orbitRel.Quotient W (VC cs) ≃ₜ A.X × A.X, (∀ u, Ψ (Quotient.mk _ u) = (T (P u).1, T (P u).2)) ∧
              Ψ '' (Quotient.mk _ '' Reg cs) = A.S) ∧
            Nonempty (MulAction.orbitRel.Quotient W (Reg cs) ≃ₜ A.S) ∧ IsOpen A.S ∧ IsPathConnected A.S ∧
            (∀ u ∈ Reg cs, ∀ w : W, w • u = u → w = 1) ∧
            ∃ h : Set.MapsTo (fun u => (T (P u).1, T (P u).2)) (Reg cs) A.S,
              IsQuotientCoveringMap (h.restrict (fun u => (T (P u).1, T (P u).2)) (Reg cs) A.S) W ∧
              IsCoveringMap (h.restrict (fun u => (T (P u).1, T (P u).2)) (Reg cs) A.S) := by
  obtain ⟨ω, hω⟩ := F20.Glue.exists_isFundamentalWeights cs
  refine ⟨F78.PointedGlue.decorationExists_glue B W M cs hM χ, fun k hk => ?_⟩
  obtain ⟨⟨p, hp, -⟩, h2⟩ := unitProof_CLCHART.2 B W M cs hM χ ω hω k hk |>.imp id And.left
  obtain ⟨hq, hpr, hf, hpre, hstab, hpc, hm, hcov, -⟩ := h2 p hp
  have hO : Lists χ (CLCHART.O (B := B)) := lists_O cs χ
  let q : TT χ ≃ₜ (B → ℝ) := (homeo cs χ hM hO).homeomorph
  have hqv : ∀ φ, q φ = qC (GG cs χ CLCHART.O) φ.1 := fun _ => rfl
  let P₀ : VC cs → TT χ × TT χ := fun u => (q.symm (p u).1, q.symm (p u).2)
  have hqp : ∀ (b : B → B →₀ ℝ) (hb : Lists χ b) (x : B → ℝ) (hx : ∀ j, 0 ≤ x j), q.symm (CLSTAB.Q cs χ CLCHART.O (vec b x)) = ⟨labFun cs b x, labFun_TT cs hb hx⟩ := by
    intro b hb x hx
    rw [Homeomorph.symm_apply_eq, hqv, ← Q_ofF cs χ, ofF_labFun cs hb]
  have hP₀ : IsPi cs χ k P₀ := by
    intro g a b r y x ha hb hr hy hx
    have := forget_eq cs χ hM hp (g := g) ha hb hr hy hx
    constructor
    · show (q.symm (p _).1).1 = _; rw [this]; exact congrArg Subtype.val (hqp b hb x hx)
    · show (q.symm (p _).2).1 = _; rw [this]; exact congrArg Subtype.val (hqp a ha y hy)
  have huniq : ∀ P, IsPi cs χ k P → P = P₀ := by
    intro P hP
    funext u
    obtain ⟨g, a, b, r, y, x, ha, hb, hr, hy, hx, rfl⟩ := cover cs χ hM hω hk u
    have h1 := hP g a b r y x ha hb hr hy hx
    have h3 := hP₀ g a b r y x ha hb hr hy hx
    exact Prod.ext (Subtype.ext (h1.1.trans h3.1.symm)) (Subtype.ext (h1.2.trans h3.2.symm))
  refine ⟨⟨P₀, hP₀, huniq⟩, fun P hP => ?_⟩
  obtain rfl := huniq P hP
  let qq : TT χ × TT χ ≃ₜ (B → ℝ) × (B → ℝ) := q.prodCongr q
  have hPp : P₀ = qq.symm ∘ p := rfl
  refine ⟨⟨by rw [hPp]; exact qq.symm.continuous.comp hq.continuous, by rw [hPp]; exact qq.symm.isProperMap.comp hpr,
    by rw [hPp]; exact qq.symm.surjective.comp hq.surjective, fun u v => by rw [hPp]; exact (qq.symm.injective.eq_iff.trans (hf u v))⟩, ?_⟩
  intro A s₀ e he
  have hA := (atlas_S A e he).2
  let c : A.X ≃ₜ (B → ℝ) := (chartH A s₀).trans (Homeomorph.piCongrLeft (Y := fun _ : B => ℝ) e.symm)
  have hc : ∀ x i, c x i = x.1 s₀ (e i) := fun x i => by
    show (Homeomorph.piCongrLeft (Y := fun _ : B => ℝ) e.symm) (x.1 s₀) i = _
    have := Equiv.piCongrLeft_apply_apply (P := fun _ : B => ℝ) e.symm (x.1 s₀) (e i)
    rw [Equiv.symm_apply_apply] at this
    exact this
  have hTc : ∀ T : TT χ ≃ₜ A.X, IsTheta cs χ A s₀ e T ↔ T = q.trans c.symm := by
    intro T
    constructor
    · intro h
      ext1 φ
      show T φ = c.symm (q φ)
      rw [Homeomorph.eq_symm_apply]
      funext i
      rw [hc]
      exact h _ ((isG_GG cs χ hM hO).2 rfl) φ i
    · rintro rfl G hG φ i
      obtain rfl := (isG_GG cs χ hM hO).1 hG
      show (c.symm (q φ)).1 s₀ (e i) = _
      rw [← hc, Homeomorph.apply_symm_apply, hqv]
  refine ⟨⟨q.trans c.symm, (hTc _).2 rfl, fun T h => (hTc T).1 h⟩, fun T hT => ?_⟩
  obtain rfl := (hTc T).1 hT
  let C : A.X × A.X ≃ₜ (B → ℝ) × (B → ℝ) := c.prodCongr c
  have hC : ∀ z, C z ∈ S (v0 χ) ↔ z ∈ A.S := fun z => by
    rw [hA z]
    have : C z = ((fun i => z.1.1 s₀ (e i), fun i => z.2.1 s₀ (e i)) : (B → ℝ) × (B → ℝ)) := Prod.ext (funext fun i => hc z.1 i) (funext fun i => hc z.2 i)
    rw [this]
  have hF : (fun u => ((q.trans c.symm) (P₀ u).1, (q.trans c.symm) (P₀ u).2)) = C.symm ∘ p := by
    funext u
    exact Prod.ext (congrArg c.symm (q.apply_symm_apply _)) (congrArg c.symm (q.apply_symm_apply _))
  rw [hF]
  have hF' : ∀ u, ((q.trans c.symm) (P₀ u).1, (q.trans c.symm) (P₀ u).2) = (C.symm ∘ p) u := fun u => congrFun hF u
  simp only [hF']
  have hq' : Topology.IsQuotientMap (C.symm ∘ p) := C.symm.isQuotientMap.comp hq
  have hmem : ∀ u, (C.symm ∘ p) u ∈ A.S ↔ u ∈ Reg cs := fun u => by
    rw [← hC, ← hpre]; show C (C.symm (p u)) ∈ S (v0 χ) ↔ p u ∈ S (v0 χ); rw [Homeomorph.apply_symm_apply]
  have hpre' : (C.symm ∘ p) ⁻¹' A.S = Reg cs := Set.ext hmem
  have him : (C.symm ∘ p) '' Reg cs = A.S := by rw [← hpre']; exact Set.image_preimage_eq _ hq'.surjective
  have hf' : ∀ u v, (C.symm ∘ p) u = (C.symm ∘ p) v ↔ (MulAction.orbitRel W (VC cs)) u v := fun u v => (C.symm.injective.eq_iff.trans (hf u v)).trans Iff.rfl
  have hopen : IsOpen (Reg cs) := by
    have : Reg cs = ⋂ t : {t : W // cs.IsReflection t}, {e | t.1 • e ≠ e} := by ext u; simp [Reg]
    rw [this]
    exact isOpen_iInter_of_finite fun t => isOpen_ne_fun (cont_smul cs t.1) continuous_id
  have hm' : Set.MapsTo (C.symm ∘ p) (Reg cs) A.S := fun u hu => (hmem u).2 hu
  let D : S (v0 χ) ≃ₜ A.S := C.symm.subtype fun z => by rw [← hC, Homeomorph.apply_symm_apply]
  have hr : hm'.restrict (C.symm ∘ p) (Reg cs) A.S = D ∘ hm.restrict p (Reg cs) (S (v0 χ)) := rfl
  have hqc : IsQuotientCoveringMap (hm'.restrict (C.symm ∘ p) (Reg cs) A.S) W := by
    rw [hr]
    refine { toIsQuotientMap := D.isQuotientMap.comp hcov.toIsQuotientMap, continuous_const_smul := hcov.continuous_const_smul, apply_eq_iff_mem_orbit := fun {u v} => ?_, disjoint := hcov.disjoint }
    exact D.injective.eq_iff.trans hcov.apply_eq_iff_mem_orbit
  obtain ⟨Ψ, hΨ⟩ := orbH hq' hf'
  obtain ⟨Θ, -⟩ := orbH hqc.toIsQuotientMap fun u v => hqc.apply_eq_iff_mem_orbit
  refine ⟨⟨Ψ, hΨ, ?_⟩, ⟨Θ⟩, ?_, ?_, fun u hu => (hstab u).1 hu, hm', hqc, hqc.isCoveringMap⟩
  · rw [Set.image_image, ← him]
    exact Set.image_congr fun u _ => hΨ u
  · rw [← hq'.isOpen_preimage, hpre']; exact hopen
  · rw [← him]; exact hpc.image hq'.continuous
end Stab
end JOIN68
end

namespace JOIN68
open F1 F16 F18
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
/-- **The final theorem.** -/
theorem unitProof_JOIN68 : UNIT_JOIN68 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Q ho u
    exact vi_2_6 Q ho u
  · intro B W _ _ M _ _ cs hM hc χ
    exact vi_5_7 B W M cs hM hc χ
  · intro B W _ _ M _ _ cs hM χ e
    exact vi_7_5 B W M cs hM χ e
  · intro B W _ M _ _ cs hM χ C hC
    exact vi_8_10 B W M cs hM χ C hC
  · intro n W hW c hc m hm k hk
    exact vi_9_4 n W hW c hc m hm k hk
  · intro B W _ _ _ _ M cs _ hM χ
    exact vi_9_27 hM χ
  · intro B W _ _ M _ _ cs hM χ N μ ν hμ hν hN w
    exact vi_9_39 B W M cs hM χ N μ ν hμ hν hN w
  · intro Q _
    exact vi_9_40 Q
  · intro Q D w hw K₁ K₂ h₁ h₂ d hd
    exact viii_6_3 Q D w hw K₁ K₂ h₁ h₂ d hd
  · intro B W _ _ M _ _ cs hM hn χ m hm
    exact viii_9_4 B W M cs hM hn χ m hm
  · intro B W _ _ M _ _ cs hM χ
    exact viii_10_5 cs hM χ
  · intro B W _ _ M _ _ _ cs hM χ m hm
    exact i_E B W M cs hM χ m hm
  · intro B W _ _ M _ _ _ cs hM χ m hm ρ hρ
    exact i_6_3 B W M cs hM χ m hm ρ hρ
end JOIN68
