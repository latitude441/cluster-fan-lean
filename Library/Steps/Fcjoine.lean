/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fcjoina
public import Library.Steps.Fanelem
public import Library.Steps.Fancuts
public import Library.Steps.Rem8
public import Library.Steps.Clockcoef
public import Library.Steps.Viii10a
public import Library.Steps.Fanpairs
public import Library.Steps.Fanweight
public import Library.Steps.Fanexb
public import Library.Steps.P3flcnt
public import Library.Steps.Rem3b
public import Library.ThirdParty.TauCeti.AlgebraicTopology.Singular.Sphere
public import Library.Steps.Reflx
public import Library.Steps.Rothty
public import Library.Steps.P3p214n
public import Library.Steps.P7refl
public import Library.Steps.Rem6
public import Library.Steps.Rowdim4
public import Library.Steps.Fangapb
public import Library.Steps.Exa3
public import Library.Steps.Rem1
public import Library.Steps.Brg
public import Library.Steps.Rotlinks
public import Library.Steps.Fusslink
public import Library.Steps.Flevm
public import Library.Steps.Viii11j
public import Library.Steps.Fussi2
public import Library.Steps.L85real
public import Library.Steps.N3cor
public import Library.Steps.Fcjoinb
public import Library.Steps.Viii1step
public import Library.Steps.Fanreal
public import Library.Steps.Twrot
public import Library.Steps.Linkfull
public import Library.Steps.Join68
public import Library.Steps.Fcjoind

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.all false

namespace FCJOINE

section SE1
open F1 F16 F74 FANCHAR FANELEM Polynomial
open HXT41 (levIdx)

section DefsMo
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- `u` is the projection of `w` to the cut space at `s`, along the span of the lifts of `D` before `s` and the lifts of `C` from `s` on. -/
def IsPrj (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (s : ℤ) (w u : HH B) : Prop :=
  u ∈ cut χ a a' G s ∧ w - u ∈ spB χ a a' G (Set.Iio s) ⊔ spA χ a (Set.Ici s)

/-- `Mo = Up + Dn` on the quotient `V` of the sum of all cut spaces by the image of `sh - 1`: the class of `w` at `s` goes to the class of the projection of `w` at `s + 1` plus
the class of the projection of `w` at `s - 1`. -/
def IsMo (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (T : Module.End ℝ (CutSum χ a a' G)) (X : Module.End ℝ (Quo χ a a' G T)) : Prop :=
  ∀ (s : ℤ) (w : cut χ a a' G s) (u : cut χ a a' G (s + 1)) (v : cut χ a a' G (s - 1)), IsPrj χ a a' G (s + 1) w u → IsPrj χ a a' G (s - 1) w v →
    X (cl χ a a' G T s w) = cl χ a a' G T (s + 1) u + cl χ a a' G T (s - 1) v
end DefsMo

/-- `a`, `a'` list the clusters `C`, `D`; `G` is the matrix `(G_ab)`; `Quo` is the printed quotient `V` of the sum of the cut spaces by the image of `sh - 1`; `X` is the printed operator `Mo = Up + Dn` on it. `G` and `X` exist and are unique, and `det G ≠ 0`. With `[k]_x = Chebyshev.S (k - 1)`: `det([E_ab]_x G_ab) = det(G) det(x - Mo)` as polynomials, and for each real number `m`. For each `θ` with `sin θ ≠ 0`: `det((sin(θ E_ab)/sin θ) G_ab) = det(G) det(2 cos θ - Mo)` and `det(sin(θ E_ab) G_ab) = (sin θ)^n det(G) det(2 cos θ - Mo)`; the operator does not depend on `θ`. Each complex eigenvalue `z` of `Mo` has `|z| ≤ 2 cos(π/(h + 1))`.

Source. The fan paper, Proposition 4.4, first formula, for m = 1; and Theorem 4.10.

Hand proof. For a periodic sequence w = (w_s) of vectors in the cut spaces, w_(s+h+2) = sh(w_s), put (U w)_s = Up w_(s-1) and (D w)_s = Dn w_(s+1). The determinant formula for this space is `unitProof_FANCHAR`:
det([E_ab]_x G_ab) = det(G) det(x - U - D); and det G is not 0 (`unitProof_CLOCKCOEF`). Here V is the printed quotient of the direct sum of the cut spaces by the image of sh - 1. The map that sends the class of w in the cut space at s to the periodic
sequence with the entry w at s and 0 at the other times modulo h + 2 is an isomorphism e of V onto the space of sequences. It satisfies e Up = U e and e Dn = D e on each class, so the operator Mo = Up + Dn on V exists, is unique, and is
conjugate to U + D. So the characteristic polynomials agree. This gives the formula for each real number, hence as polynomials.
For x = 2 cos(theta) with sin(theta) not 0 we have [k]_x = sin(k theta)/sin(theta); multiply the n rows by sin(theta) for the last form. The eigenvalues of Mo and of U + D agree, and |z| <= 2 cos(pi/(h+1)) for those of U + D is a part of
`unitProof_FANCHAR`: the coordinates of the r-th iterate of U + D at a vector grow at most like (2 cos(pi/(h+1)))^r times a linear function of r, and an eigenvector for a larger |z| would grow like |z|^r. The print
bounds the eigenvalues with the cones K_s and a weight on them instead.

Fidelity. Only m = 1, and only the first formula; the formula with the parameter q for m >= 2 is not here. [k]_x is the Chebyshev polynomial S_(k-1). Eigenvalues are complex, as in the print. The matrix G and the operators are proved to exist and to be
unique. The two forms with sines are extra. -/
def CHAR : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → (∃! G : Matrix B B ℝ, IsWindow χ a a' G) ∧ ∀ G : Matrix B B ℝ, IsWindow χ a a' G → G.det ≠ 0 ∧
      (∃! T : Module.End ℝ (CutSum χ a a' G), IsShift χ a a' G T) ∧ ∀ T : Module.End ℝ (CutSum χ a a' G), IsShift χ a a' G T →
        ∃ _ : Module.Finite ℝ (Quo χ a a' G T), (∃! X : Module.End ℝ (Quo χ a a' G T), IsMo χ a a' G T X) ∧ ∀ X : Module.End ℝ (Quo χ a a' G T), IsMo χ a a' G T X →
          (Matrix.of fun i j => Chebyshev.S ℝ (Eab χ a a' i j - 1) * C (G i j) : Matrix B B ℝ[X]).det = C G.det * X.charpoly ∧
          (∀ m : ℝ, (brM χ a a' G m).det = G.det * LinearMap.det (m • (1 : Module.End ℝ (Quo χ a a' G T)) - X)) ∧
          (∀ θ : ℝ, Real.sin θ ≠ 0 →
            (Matrix.of fun i j => Real.sin (θ * (Eab χ a a' i j : ℝ)) / Real.sin θ * G i j : Matrix B B ℝ).det =
              G.det * LinearMap.det ((2 * Real.cos θ) • (1 : Module.End ℝ (Quo χ a a' G T)) - X) ∧
            (Matrix.of fun i j => Real.sin (θ * (Eab χ a a' i j : ℝ)) * G i j : Matrix B B ℝ).det =
              Real.sin θ ^ Fintype.card B * G.det * LinearMap.det ((2 * Real.cos θ) • (1 : Module.End ℝ (Quo χ a a' G T)) - X)) ∧
          ∀ z : ℂ, Module.End.HasEigenvalue (X.baseChange ℂ) z → ‖z‖ ≤ 2 * Real.cos (Real.pi / ((χ.order : ℝ) + 1))

end SE1

section SE2
open F1 F16 F74 FANCHAR FANELEM FANCUTS FANCONE FANPLACE Polynomial Module
open HXT41 (levIdx)
open FANWEIGHT (Wt)

/-- A cluster exists. `C` is any cluster (list `a`), and `D` is the cluster of the labels of the places `x` with `x⁺ = (t + 2, i) ∈ C`; For this pair `(C, D)`: `det(x - Mo) = ([h + 1]_x)^n`. The largest real zero is `2 cos(π/(h + 1))`, and this number is an eigenvalue of `Mo`; so the bound is attained for each `W`: the matrix `G`, the shift `T` and the operator `X = Mo` of this pair exist, and `X` has this eigenvalue.

Source. The fan paper, Remark 4.12.

Hand proof. For a cluster C let D be the set of the labels of the places x with x^+ in C. D is a cluster, because x -> x^+ keeps compatibility. For this pair each lift of C is minus one lift of D with the time difference
E_ab = h + 1, so G is minus a permutation matrix and det([E_ab]_x G_ab) = det(G) ([h+1]_x)^n; by the determinant formula the characteristic polynomial of Mo is ([h+1]_x)^n. At x = 2 cos(pi/(h+1)) the value [h+1]_x = sin((h+1) theta)/sin(theta) with theta = pi/(h+1) is 0, so x is a root, and a root of the characteristic
polynomial is an eigenvalue. By `CHAR` no root is larger. The matrix G, the shift and the operator exist by `CHAR`.

Fidelity. Same content as the remark. It is stated for every cluster C, and the existence of all the objects is a separate clause, so the statement is not empty. -/
def KAPPA : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    (∃ a : B → B →₀ ℝ, Lists χ a) ∧ ∀ a : B → B →₀ ℝ, Lists χ a → ∃ k : B → B →₀ ℝ, (∀ k', MOALLPAIRS.IsK χ a k' ↔ k' = k) ∧ Lists χ k ∧
      (∃ (G : Matrix B B ℝ) (T : Module.End ℝ (CutSum χ a k G)) (X : Module.End ℝ (Quo χ a k G T)), IsWindow χ a k G ∧ IsShift χ a k G T ∧ IsMo χ a k G T X ∧
        Module.End.HasEigenvalue X (2 * Real.cos (Real.pi / ((χ.order : ℝ) + 1)))) ∧
      ∀ G : Matrix B B ℝ, IsWindow χ a k G → ∀ T : Module.End ℝ (CutSum χ a k G), IsShift χ a k G T →
        ∃ _ : Module.Finite ℝ (Quo χ a k G T), ∀ X : Module.End ℝ (Quo χ a k G T), IsMo χ a k G T X →
          X.charpoly = Chebyshev.S ℝ (((χ.order : ℤ) + 1) - 1) ^ Fintype.card B ∧
          X.charpoly.IsRoot (2 * Real.cos (Real.pi / ((χ.order : ℝ) + 1))) ∧ (∀ r : ℝ, X.charpoly.IsRoot r → r ≤ 2 * Real.cos (Real.pi / ((χ.order : ℝ) + 1))) ∧
          Module.End.HasEigenvalue X (2 * Real.cos (Real.pi / ((χ.order : ℝ) + 1)))

/-- `spA S` is the span of the lifts of `C` with times in `S`, `spB S` the same for `D`; `cut s` is the cut space. `H = ⊕ A_t = ⊕ B_t`, and each `spA S`, `spB S` is the sum of its parts. `pA S`, `pB S` are the projections of the two gradings. `cut s = A_(<s) ∩ B_(≥s)`, `H = B_(<s) ⊕ cut s ⊕ A_(≥s)`, and the projection to `cut s` is `π^A_(<s) π^B_(≥s) = π^B_(≥s) π^A_(<s)`. `Up w = w - π^B_s w`, `Dn w = w - π^A_(s-1) w`, `Up^k w = π^B_(≥s+k) w`, `Dn^k w = π^A_(<s-k) w`. `cut s` is in the span of the lifts of `C` with `s - h ≤ t ≤ s - 1`, it has finite dimension, and `ϱ` is one-to-one on it. The shift maps `cut s` onto `cut (s + h + 2)` and commutes with `Up` and `Dn`. -/
def CUTS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → ∀ G : Matrix B B ℝ, IsWindow χ a a' G →
      (DirectSum.IsInternal (fun t : ℤ => spA χ a {t}) ∧ DirectSum.IsInternal (fun t : ℤ => spB χ a a' G {t})) ∧
      ((∀ S : Set ℤ, spA χ a S = ⨆ t ∈ S, spA χ a {t}) ∧ ∀ S : Set ℤ, spB χ a a' G S = ⨆ t ∈ S, spB χ a a' G {t}) ∧
      ((∀ T : ℤ, spB χ a a' G {T} ≤ spA χ a (Set.Icc (T - χ.order) T)) ∧ ∀ t : ℤ, spA χ a {t} ≤ spB χ a a' G (Set.Icc t (t + χ.order))) ∧
      ∃ pA pB : Set ℤ → HH B →ₗ[ℝ] HH B,
        (∀ S, (∀ z ∈ spA χ a S, pA S z = z) ∧ ∀ z ∈ spA χ a Sᶜ, pA S z = 0) ∧ (∀ S, (∀ z ∈ spB χ a a' G S, pB S z = z) ∧ ∀ z ∈ spB χ a a' G Sᶜ, pB S z = 0) ∧
        ∀ s : ℤ, cut χ a a' G s = spA χ a (Set.Iio s) ⊓ spB χ a a' G (Set.Ici s) ∧
          (spB χ a a' G (Set.Iio s) ≤ spA χ a (Set.Iio s) ∧ spA χ a (Set.Ici s) ≤ spB χ a a' G (Set.Ici s)) ∧
          (spB χ a a' G (Set.Iio s) ⊔ cut χ a a' G s = spA χ a (Set.Iio s) ∧ Disjoint (spB χ a a' G (Set.Iio s)) (cut χ a a' G s)) ∧
          (∀ z : HH B, ∃! p : HH B × HH B × HH B, p.1 ∈ spB χ a a' G (Set.Iio s) ∧ p.2.1 ∈ cut χ a a' G s ∧ p.2.2 ∈ spA χ a (Set.Ici s) ∧ z = p.1 + p.2.1 + p.2.2) ∧
          (∀ z u : HH B, IsPrj χ a a' G s z u ↔ u = pA (Set.Iio s) (pB (Set.Ici s) z)) ∧ pA (Set.Iio s) ∘ₗ pB (Set.Ici s) = pB (Set.Ici s) ∘ₗ pA (Set.Iio s) ∧
          cut χ a a' G s ≤ spA χ a (Set.Icc (s - χ.order) (s - 1)) ∧ Module.Finite ℝ (cut χ a a' G s) ∧ Set.InjOn (rhoV χ a) (cut χ a a' G s) ∧
          (∀ w ∈ cut χ a a' G s,
            (∀ u, IsPrj χ a a' G (s + 1) w u ↔ u = w - pB {s} w) ∧ (∀ u, IsPrj χ a a' G (s - 1) w u ↔ u = w - pA {s - 1} w) ∧
            (∀ u : ℕ → HH B, u 0 = w → (∀ k : ℕ, IsPrj χ a a' G (s + (k + 1 : ℕ)) (u k) (u (k + 1))) → ∀ k : ℕ, u k = pB (Set.Ici (s + k)) w) ∧
            (∀ u : ℕ → HH B, u 0 = w → (∀ k : ℕ, IsPrj χ a a' G (s - (k + 1 : ℕ)) (u k) (u (k + 1))) → ∀ k : ℕ, u k = pA (Set.Iio (s - k)) w) ∧
            (∀ u, IsPrj χ a a' G (s + 1) w u → IsPrj χ a a' G (s + ((χ.order : ℤ) + 2) + 1) (shft B w) (shft B u)) ∧
            ∀ u, IsPrj χ a a' G (s - 1) w u → IsPrj χ a a' G (s + ((χ.order : ℤ) + 2) - 1) (shft B w) (shft B u)) ∧
          Submodule.map (shft B) (cut χ a a' G s) = cut χ a a' G (s + ((χ.order : ℤ) + 2))

/-- The quotient of `⊕_s cut s` by the image of `sh - 1` is isomorphic to `cut 1 ⊕ … ⊕ cut (h + 2)`, by the classes. For the numbers `[k]`: `(z^k - z^(-k))/(z - z⁻¹)` is the value of the polynomial `Chebyshev.S (k - 1)` at `z + z⁻¹`, and at `2 cos θ` its value is `sin(kθ)/sin θ`. -/
def QUOTK : Prop :=
  (∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → ∀ G : Matrix B B ℝ, IsWindow χ a a' G → (∃! T : Module.End ℝ (CutSum χ a a' G), IsShift χ a a' G T) ∧
      ∀ T : Module.End ℝ (CutSum χ a a' G), IsShift χ a a' G T →
        ∃ f : (DirectSum {s : ℤ // 1 ≤ s ∧ s ≤ (χ.order : ℤ) + 2} fun s => cut χ a a' G s.1) ≃ₗ[ℝ] Quo χ a a' G T,
          ∀ s w, f (DirectSum.lof ℝ _ (fun s : {s : ℤ // 1 ≤ s ∧ s ≤ (χ.order : ℤ) + 2} => cut χ a a' G s.1) s w) = cl χ a a' G T s.1 w) ∧
  (∀ (K : Type) [Field K] (z : K), z ≠ 0 → z ^ 2 ≠ 1 → ∀ k : ℤ, (z ^ k - z ^ (-k)) / (z - z⁻¹) = (Chebyshev.S K (k - 1)).eval (z + z⁻¹)) ∧
  ∀ (θ : ℝ), Real.sin θ ≠ 0 → ∀ k : ℤ, (Chebyshev.S ℝ (k - 1)).eval (2 * Real.cos θ) = Real.sin (k * θ) / Real.sin θ

/-- `Ks` is the cone `K_s`, `ll` and `dd` are the vectors `l_x` and `d_x`, and `Wt` is the weight. `K_s` is in the cut space and spans it. Each `d_x`, `x ∈ X_s`, is in the cut space, and the projections `Up w`, `Dn w` of a vector `w` of the cut space exist and are unique. For `w` in the cut space at `s`, `u = Up w` and `v = Dn w`: the coordinates of `u` in frame `s + 1` are those of `w`, with `0` at `(s, i)⁺` for `(s, i) ∈ D`; the coordinates of `v` in frame `s - 1` are those of `w`, with `0` at `(s - 1, i)` for `(s - 1, i) ∈ C`. If `w = d_x`, `x ∈ X_s`: `t_x = s` gives `x ∈ D` and `Up d_x = 0`, and `t_x = s + h - 1` gives `Dn d_x = 0`. If `w ∈ K_s`: `Up w ∈ K_(s+1)`, `Dn w ∈ K_(s-1)`, and `W_(s+1)(Up w) + W_(s-1)(Dn w) ≤ 2 cos(π/(h + 1)) W_s(w)`.

Source. The fan paper, for m = 1: Lemma 4.6 (1), (2) and Proposition 4.7 (1); and, as a step towards Theorem 4.10, the coordinates of Up w and Dn w and the inequality for the weight.

Hand proof. The map rho from the space of the lifts to V is injective on each cut space, so a vector of K_s, which is a cone in V spanned by the d_x, x in X_s, has exactly one preimage in the cut space at s, and these preimages span
the cut space, because the d_x, x in X_s, span its image. Up and Dn are the projections of w to the cut spaces at s + 1 and s - 1; they exist and are unique by the direct decomposition of the space. After rho they become maps on the
subspaces of V, and for these maps the remaining claims are parts of `unitProof_FANCONE`:
- Up w - w is a combination of the d_b with b in D at the time s. So the pairings of Up w with l_y agree with those of w at the time s + 1, and for y at the time s the pairing with l_(y^+) agrees if y is not in D and is 0 if y is in D. The claim for Dn is the
same with the time reversed.
- If t_x = s, then x is in D and Up d_x = 0; if t_x = s + h - 1, then Dn d_x = 0.
- Up maps K_s to K_(s+1) and Dn maps K_s to K_(s-1), and W_(s+1)(Up w) + W_(s-1)(Dn w) <= 2 cos(pi/(h+1)) W_s(w), where W is made from a positive vector p with Gamma p = 2 cos(pi/h) p, Gamma the adjacency matrix with the entries 2 cos(pi/m_ij).

Fidelity. Only m = 1. Lemma 4.6 (3) is for m >= 2 and is not here, and neither are parts (2) and (3) of Proposition 4.7, on the canonical decomposition. The inequality for the weight is the last step of the proof of
Theorem 4.10 and has no number of its own. -/
def CUTOPS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → ∀ G : Matrix B B ℝ, IsWindow χ a a' G → ∀ s : ℤ,
      -- the cone in the cut space
      ((∀ v, Ks χ ω a a' s v → ∃! w, w ∈ cut χ a a' G s ∧ rhoV χ a w = v) ∧ cut χ a a' G s = Submodule.span ℝ {w | w ∈ cut χ a a' G s ∧ Ks χ ω a a' s (rhoV χ a w)}) ∧
      (∀ x, Xs χ ω a a' s x → ∃! w, w ∈ cut χ a a' G s ∧ rhoV χ a w = dd χ x) ∧
      -- `Up` and `Dn` are maps on the cut space
      (∀ w ∈ cut χ a a' G s, (∃! u, IsPrj χ a a' G (s + 1) w u) ∧ ∃! v, IsPrj χ a a' G (s - 1) w v) ∧
      ∀ w ∈ cut χ a a' G s, ∀ u v : HH B, IsPrj χ a a' G (s + 1) w u → IsPrj χ a a' G (s - 1) w v →
        -- Lemma coord
        ((∀ y, Pl χ y →
          (y.1 = s + 1 → ip M (rhoV χ a u) (ll χ ω y) = ip M (rhoV χ a w) (ll χ ω y)) ∧
          (y.1 = s → (Lif χ a' y → ip M (rhoV χ a u) (ll χ ω (y.1 + 2, y.2)) = 0) ∧
            (¬ Lif χ a' y → ip M (rhoV χ a u) (ll χ ω (y.1 + 2, y.2)) = ip M (rhoV χ a w) (ll χ ω (y.1 + 2, y.2))))) ∧
         ∀ y, Pl χ y →
          (y.1 = s → ip M (rhoV χ a v) (ll χ ω y) = ip M (rhoV χ a w) (ll χ ω y)) ∧
          (y.1 = s - 1 → (Lif χ a y → ip M (rhoV χ a v) (ll χ ω y) = 0) ∧ (¬ Lif χ a y → ip M (rhoV χ a v) (ll χ ω y) = ip M (rhoV χ a w) (ll χ ω y)))) ∧
        -- Lemma ends
        (∀ x, Xs χ ω a a' s x → rhoV χ a w = dd χ x → (x.1 = s → Lif χ a' x ∧ u = 0) ∧ (x.1 = s + χ.order - 1 → v = 0)) ∧
        -- Proposition cones, Proposition contract
        (Ks χ ω a a' s (rhoV χ a w) → (Ks χ ω a a' (s + 1) (rhoV χ a u) ∧ Ks χ ω a a' (s - 1) (rhoV χ a v)) ∧
          ∀ p : B → ℝ, (∀ i, 0 < p i) → (FANPERRON.Gam M).mulVec p = (2 * Real.cos (Real.pi / (χ.order : ℝ))) • p →
            Wt χ p (s + 1) (rhoV χ a u) + Wt χ p (s - 1) (rhoV χ a v) ≤ 2 * Real.cos (Real.pi / ((χ.order : ℝ) + 1)) * Wt χ p s (rhoV χ a w))

end SE2

section SE3
open F1 F16 F74 FANCHAR FANPLACE
open HXT41 (levIdx)
open VIII1STEP (IsLift)

/-- `sh (t, i) = (t + h + 2, i*)` is a permutation of the places. Each window of `h + 2` consecutive times has exactly one lift of each label. The labels (the orbits of the places under `sh`) correspond one-to-one to the almost positive roots, by `β(x) = c_0 d_x` for `0 ≤ t_x ≤ h + 1`; compatible labels go to compatible roots. The clusters are the maximal sets of pairwise compatible labels, and each cluster has `n` labels. -/
def LABEL : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) →
      Set.BijOn (REM8.sh χ st) {x | Pl χ x} {x | Pl χ x} ∧
      (∀ x, Pl χ x → ∀ s : ℤ, ∃! x', Pl χ x' ∧ REM8.SameLabel χ st x x' ∧ s ≤ x'.1 ∧ x'.1 ≤ s + χ.order + 1) ∧
      ∃ β : ℤ × B → B →₀ ℝ, (∀ x, Pl χ x → β x ∈ aPos cs) ∧ (∀ b ∈ aPos cs, ∃ x, Pl χ x ∧ β x = b) ∧ (∀ x y, Pl χ x → Pl χ y → (β x = β y ↔ REM8.SameLabel χ st x y)) ∧
        (∀ x, Pl χ x → 0 ≤ x.1 → x.1 ≤ χ.order + 1 → β x = F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (dd χ x)) ∧
        (∀ x y, Pl χ x → Pl χ y → x ≠ y → y.1 ≤ x.1 → x.1 ≤ y.1 + χ.order + 1 → (Compat χ (β x) (β y) ↔ ip M (dd χ y) (ll χ ω x) = 0)) ∧
        ∀ C : Finset (B →₀ ℝ), (IsCluster χ C ↔ (C ⊆ aPos cs ∧ ∀ a ∈ C, ∀ b ∈ C, a ≠ b → Compat χ a b) ∧
          ∀ D : Finset (B →₀ ℝ), D ⊆ aPos cs → (∀ a ∈ D, ∀ b ∈ D, a ≠ b → Compat χ a b) → C ⊆ D → C = D) ∧ (IsCluster χ C → C.card = Fintype.card B)

/-- `c t` is the product of the class `I_t`, `Fs t` is `F_t`, `gam` is `γ`, `st` is `i ↦ i*`. `F_2 = γ F_0`, `F_1 = c_0 = γ c_1 = γ F_(-1)`, `F_(t+2) = γ F_t`, `w_0 = c_t ⋯ c_(t+h-1)`, `c_t w_0 = w_0 c_(t+h)`. The map `i ↦ i*` carries `I_(t+h)` one-to-one onto `I_t`, and `x[1] = (t + h, i*)` and `sh x` are places. -/
def STARK : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) →
      ∀ c : ℤ → W, (∀ t, c t = χ.prod (decide (t % 2 = 1))) →
        (Fs χ 0 = 1 ∧ ∀ t, Fs χ (t + 1) = Fs χ t * c t) ∧ (Fs χ 2 = gam χ * Fs χ 0 ∧ Fs χ 1 = c 0 ∧ c 0 = gam χ * c 1 ∧ gam χ * c 1 = gam χ * Fs χ (-1)) ∧
        (∀ t, Fs χ (t + 2) = gam χ * Fs χ t) ∧
        (∀ t : ℤ, F16.longest cs Set.univ = ((List.range χ.order).map fun j : ℕ => c (t + j)).prod) ∧
        (∀ t, c t * F16.longest cs Set.univ = F16.longest cs Set.univ * c (t + χ.order)) ∧
        (∀ t : ℤ, Set.BijOn st {i | Pl χ (t + χ.order, i)} {i | Pl χ (t, i)}) ∧
        ∀ x : ℤ × B, Pl χ x → Pl χ (x.1 + χ.order, st x.2) ∧ Pl χ (x.1 + χ.order + 2, st x.2)

/-- `l_(sh x) = -γ l_x`, and `(x, y) ↦ (sh x, -y)` is a permutation of the pairs of a place `x` and a vector `y ∈ W l_x`. -/
def PAIRP : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) →
      (∀ x, Pl χ x → ll χ ω (x.1 + χ.order + 2, st x.2) = -F16.CoxeterSystem.geometricRepresentation cs (gam χ) (ll χ ω x)) ∧
      Set.BijOn (fun p : (ℤ × B) × (B →₀ ℝ) => (((p.1.1 + χ.order + 2, st p.1.2) : ℤ × B), -p.2))
        {p | Pl χ p.1 ∧ ∃ g : W, p.2 = F16.CoxeterSystem.geometricRepresentation cs g (ll χ ω p.1)} {p | Pl χ p.1 ∧ ∃ g : W, p.2 = F16.CoxeterSystem.geometricRepresentation cs g (ll χ ω p.1)}

/-- `Λ` is the linear map of formula (4.5) with `Λ(d_x) = ρ_x exp(π i t_x/h)`; there is exactly one. `Λ₁(v) = Im(e^(-π i s/h) Λ(v))` and `Λ₂(v) = Im(e^(-π i (s-1)/h) Λ(v))` are linear, and `Λ₁(d_z) = ρ_z sin(π k/h)`, `Λ₂(d_z) = ρ_z sin(π (k + 1)/h)` for `k = t_z - s`. -/
def LAMTWO : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ p : B → ℝ, (∀ i, 0 < p i) → (FANPERRON.Gam M).mulVec p = (2 * Real.cos (Real.pi / (χ.order : ℝ))) • p →
      (∃! Λ : (B →₀ ℝ) →ₗ[ℝ] ℂ, ∀ x, Pl χ x → Λ (dd χ x) = p x.2 * Complex.exp (Real.pi * Complex.I * x.1 / χ.order)) ∧
      ∀ Λ : (B →₀ ℝ) →ₗ[ℝ] ℂ, (∀ x, Pl χ x → Λ (dd χ x) = p x.2 * Complex.exp (Real.pi * Complex.I * x.1 / χ.order)) → ∀ s : ℤ, ∀ Λ₁ Λ₂ : (B →₀ ℝ) → ℝ, (∀ v, Λ₁ v = (Complex.exp (-(Real.pi * Complex.I * s / χ.order)) * Λ v).im) →
          (∀ v, Λ₂ v = (Complex.exp (-(Real.pi * Complex.I * (s - 1) / χ.order)) * Λ v).im) → IsLinearMap ℝ Λ₁ ∧ IsLinearMap ℝ Λ₂ ∧
            ∀ (z : ℤ × B) (k : ℤ), Pl χ z → k = z.1 - s →
              Λ₁ (dd χ z) = p z.2 * Real.sin (Real.pi * k / χ.order) ∧ Λ₂ (dd χ z) = p z.2 * Real.sin (Real.pi * (k + 1) / χ.order)

open Classical in
/-- the places `e` that are lifts of the labels of `E` with `s < t_e < t`, for the label `v` -/
noncomputable def opn {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (v : B →₀ ℝ) (s t : ℤ) : Finset (ℤ × B) :=
  ((Finset.Ioo s t) ×ˢ Finset.univ).filter fun e => IsLift χ v e

/-- `c`, `c'` list two clusters that differ by the flip of the label number `k`; `x`, `x'` are lifts of the two labels with `t_x < t_x' < t_(sh x)`. `opn` is the set of the lifts of a label in an open interval of times; it has at most one element here. There are numbers `m_e`, `m'_e` with `m_e = 0` or `m'_e = 0` for a label without a lift in the interval, `l_x + l_x' = ∑ m_e l_e`, `l_x' + l_(sh x) = ∑ m'_e l_e`, `m_e m'_e = 0`, and the same two equations with `d` in place of `l`.

Source. The geometry paper, Lemma 3.1, and the fan paper, Lemma 3.14 and Proposition 3.15 (the exchange relations), without the sign claim.

Hand proof. The exchange relations are proved in `unitProof_VIII10A` for lifts that are given by a label and a number. The lift with the number p of the label b is the place x with this label and this time; on the labels the change is
the reflection product c_0, a linear isometry, which carries the vectors of the lifts to d_x and l_x. For a fixed label the time is a strictly increasing function of the number, so numbers and places correspond one to one. The interval between t_x and t_(sh x) = t_x + h + 2 has
at most one lift of each label. The number p + 1 of the label of x is the place sh x = (t + h + 2, i*). With these translations the two equations for l and for d, the vanishing of m_e for a label without a lift in the interval, and m_e m'_e = 0 are those of
`unitProof_VIII10A`.

Fidelity. The claim m_e >= 0, m'_e >= 0 of the printed lemma is not a clause here; it is in `unitProof_VIII10A`. The uniqueness of the numbers is also only there. The bound 2 <= t_x' - t_x <= h is not a clause here. -/
def EXCHP : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) →
      ∀ (c c' : B → B →₀ ℝ) (k : B), CLJUMP.IsFlipAt χ c c' k → ∀ x x' : ℤ × B, IsLift χ (c k) x → IsLift χ (c' k) x' → x.1 < x'.1 → x'.1 < x.1 + χ.order + 2 →
        (∀ e, (opn χ (c e) x.1 (x.1 + χ.order + 2)).card ≤ 1) ∧
        ∃ m m' : B → ℝ, (∀ e, e ≠ k → opn χ (c e) x.1 x'.1 = ∅ → m e = 0) ∧ (∀ e, e ≠ k → opn χ (c e) x'.1 (x.1 + χ.order + 2) = ∅ → m' e = 0) ∧
          ll χ ω x + ll χ ω x' = ∑ e ∈ Finset.univ.erase k, ∑ y ∈ opn χ (c e) x.1 x'.1, m e • ll χ ω y ∧
          ll χ ω x' + ll χ ω (x.1 + χ.order + 2, st x.2) = ∑ e ∈ Finset.univ.erase k, ∑ y ∈ opn χ (c e) x'.1 (x.1 + χ.order + 2), m' e • ll χ ω y ∧
          (∀ e, e ≠ k → m e * m' e = 0) ∧
          dd χ x + dd χ x' = ∑ e ∈ Finset.univ.erase k, ∑ y ∈ opn χ (c e) x.1 x'.1, m e • dd χ y ∧
          dd χ x' + dd χ (x.1 + χ.order + 2, st x.2) = ∑ e ∈ Finset.univ.erase k, ∑ y ∈ opn χ (c e) x'.1 (x.1 + χ.order + 2), m' e • dd χ y

end SE3

section SE4
open F1 F16 F74 FANCHAR FANPLACE
open HXT41 (levIdx)
open VIII1STEP (IsLift)
open scoped ContinuousMap
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- `ζ = exp(πi/(h+2))`, `V ⊗ ℂ = V × V`. The data of the cone `τ(C, D, g)`: `a`, `a'` list the clusters `C`, `D`, with the matrix `G`; `x i`, `y j` are the lifts in `[0, h + 1]`; `u_a = ζ^(t_a) g l_a` and `v_b = ζ^(t_b + 1) g r_0(C, D) l_b`. -/
def IsTau {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ)
    (r g : W) (x y : B → ℤ × B) (u v : B → (B →₀ ℝ) × (B →₀ ℝ)) : Prop :=
  (Lists χ a ∧ Lists χ a' ∧ IsWindow χ a a' G ∧ FANTWO.IsTrans χ a a' G 0 r) ∧
  (∀ i, IsLift χ (a i) (x i) ∧ 0 ≤ (x i).1 ∧ (x i).1 ≤ χ.order + 1) ∧ (∀ j, IsLift χ (a' j) (y j) ∧ 0 ≤ (y j).1 ∧ (y j).1 ≤ χ.order + 1) ∧
  (∀ i, u i = FANREAL.zpw χ (x i).1 (F16.CoxeterSystem.geometricRepresentation cs g (ll χ ω (x i)), 0)) ∧
  ∀ j, v j = FANREAL.zpw χ ((y j).1 + 1) (F16.CoxeterSystem.geometricRepresentation cs (g * (χ.prod false * r * χ.prod false)) (ll χ ω (y j)), 0)

/-- For each two clusters `C`, `D` and each `g ∈ W` the data of the cone `τ(C, D, g)` exist. The maximal cones of the doubled cluster fan of Definition 1.2 are exactly the cones `τ(C, D, g)`, and the `2n` vertices of such a cone are the pairs of a label of `C` or of `D` and its vector. -/
def TAUC : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
      (∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → ∀ g : W, ∃ G r x y u v, IsTau χ ω a a' G r g x y u v) ∧
      (∀ a a' G r g x y u v, IsTau χ ω a a' G r g x y u v → ∃ f ∈ facets (Xi cs χ ω k), xiRay χ k '' f = Set.range u ∪ Set.range v ∧
        f = Finset.univ.image (fun i => (⟨false, ⟨a i, F16.CoxeterSystem.geometricRepresentation cs g (ll χ ω (x i))⟩⟩ : XiVtx B)) ∪
          Finset.univ.image fun j => (⟨true, ⟨a' j, F16.CoxeterSystem.geometricRepresentation cs (g * (χ.prod false * r * χ.prod false)) (ll χ ω (y j))⟩⟩ : XiVtx B)) ∧
      (∀ f ∈ facets (Xi cs χ ω k), ∃ a a' G r g x y u v, IsTau χ ω a a' G r g x y u v ∧ xiRay χ k '' f = Set.range u ∪ Set.range v ∧
        f = Finset.univ.image (fun i => (⟨false, ⟨a i, F16.CoxeterSystem.geometricRepresentation cs g (ll χ ω (x i))⟩⟩ : XiVtx B)) ∪
          Finset.univ.image fun j => (⟨true, ⟨a' j, F16.CoxeterSystem.geometricRepresentation cs (g * (χ.prod false * r * χ.prod false)) (ll χ ω (y j))⟩⟩ : XiVtx B)) ∧
      {K | ∃ f ∈ facets (Xi cs χ ω k), K = coneOf (xiRay χ k) f} =
        {K | ∃ a a' G r g x y u v, IsTau χ ω a a' G r g x y u v ∧ K = {z | ∃ p q : B → ℝ, (∀ i, 0 ≤ p i) ∧ (∀ j, 0 ≤ q j) ∧ z = ∑ i, p i • u i + ∑ j, q j • v j}}

/-- `v_b = ∑_a G_ab ζ^(E_ab) u_a`. The vectors `u_a`, `i u_a` are a real basis of `V ⊗ ℂ`; in this basis the determinant of the vectors `u_a`, `v_b` is `det(sin(π E_ab/(h + 2)) G_ab)`. The angle `π/(h + 2)` is smaller than `π/(h + 1)`, the determinant is not `0`, and the `2n` vectors are linearly independent, so the cone is simplicial of dimension `2n`. -/
def UVDET : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ a a' G r g x y u v, IsTau χ ω a a' G r g x y u v →
      (∀ j, v j = ∑ i, G i j • FANREAL.zpw χ (Eab χ a a' i j) (u i)) ∧
      ∃ β : Module.Basis (B ⊕ B) ℝ ((B →₀ ℝ) × (B →₀ ℝ)), (∀ i, β (Sum.inl i) = u i) ∧ (∀ i, β (Sum.inr i) = (-(u i).2, (u i).1)) ∧
        β.det (Sum.elim u v) = (Matrix.of fun i j => Real.sin (Real.pi * (Eab χ a a' i j : ℝ) / ((χ.order : ℝ) + 2)) * G i j : Matrix B B ℝ).det ∧
        (0 < Real.pi / ((χ.order : ℝ) + 2) ∧ Real.pi / ((χ.order : ℝ) + 2) < Real.pi / ((χ.order : ℝ) + 1)) ∧
        (Matrix.of fun i j => Real.sin (Real.pi * (Eab χ a a' i j : ℝ) / ((χ.order : ℝ) + 2)) * G i j : Matrix B B ℝ).det ≠ 0 ∧
        LinearIndependent ℝ (Sum.elim u v) ∧ Module.finrank ℝ (Submodule.span ℝ (Set.range (Sum.elim u v))) = 2 * Fintype.card B

/-- Type `A_2`, the nodes `1`, `2` of the print are `0`, `1` here. `C` has the places `(0, 1)`, `(1, 2)` and `D` has the places `(2, 1)`, `(3, 2)`. The data exist, `h = 3`, `v_b = -ζ³ u_a + ζ² u_a'`, `v_b' = -ζ⁴ u_a`, and the determinant is `sin(2π/5) sin(4π/5) > 0`. -/
def UVATWO : Prop :=
  ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I 1) W) (χ : Bicolouring cs), χ.colour 0 = false → χ.colour 1 = true →
    ∀ ω : Fin 2 → Fin 2 →₀ ℝ, IsFundamentalWeights (CoxeterMatrix.I 1) ω → ∀ (a a' : Fin 2 → Fin 2 →₀ ℝ) (x y : Fin 2 → ℤ × Fin 2), x = ![(0, 0), (1, 1)] → y = ![(2, 0), (3, 1)] →
      (∀ i, a i ∈ aPos cs ∧ IsLift χ (a i) (x i)) → (∀ j, a' j ∈ aPos cs ∧ IsLift χ (a' j) (y j)) →
      (∀ g : W, ∃ G r u v, IsTau χ ω a a' G r g x y u v) ∧ ∀ G r g u v, IsTau χ ω a a' G r g x y u v → χ.order = 3 ∧
        v 0 = -FANREAL.zpw χ 3 (u 0) + FANREAL.zpw χ 2 (u 1) ∧ v 1 = -FANREAL.zpw χ 4 (u 0) ∧
        ∃ β : Module.Basis (Fin 2 ⊕ Fin 2) ℝ ((Fin 2 →₀ ℝ) × (Fin 2 →₀ ℝ)), (∀ i, β (Sum.inl i) = u i) ∧ (∀ i, β (Sum.inr i) = (-(u i).2, (u i).1)) ∧
          β.det (Sum.elim u v) = Real.sin (2 * Real.pi / 5) * Real.sin (4 * Real.pi / 5) ∧ 0 < Real.sin (2 * Real.pi / 5) * Real.sin (4 * Real.pi / 5)

/-- `CPF(W)` has the same dimension as the cluster complex, `n - 1`. It is homotopy equivalent to a wedge of `(h + 1)^n ≥ 3` spheres of dimension `n - 1`; the number of the spheres is determined. It is not homotopy equivalent to a sphere of any dimension. -/
def WEDGE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    (dim (cpf cs χ) = (Fintype.card B : ℤ) - 1 ∧ dim (gammaC χ) = (Fintype.card B : ℤ) - 1) ∧
    Nonempty (P3T95H.Realization (cpf cs χ) ≃ₕ P3T95H.SphereWedge ((Fintype.card B : ℤ) - 1) ((χ.order + 1) ^ Fintype.card B)) ∧ 3 ≤ (χ.order + 1) ^ Fintype.card B ∧
    (∀ N : ℕ, Nonempty (P3T95H.Realization (cpf cs χ) ≃ₕ P3T95H.SphereWedge ((Fintype.card B : ℤ) - 1) N) → N = (χ.order + 1) ^ Fintype.card B) ∧
    ∀ e : ℕ, ¬ Nonempty (P3T95H.Realization (cpf cs χ) ≃ₕ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin e)) 1))

end SE4

section SE5
open F1 F16 F74 F18 FANPLACE
open scoped ContinuousMap
open FANGAPB (rowZ Eig KZ)
open REFLX (Vt KF)
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- First part: the numbers `e^(± 2π i j/(h + 2))` have the same multiplicity `s` in `w`, and part (1) of the Main Theorem holds for `R^j ∘ w` and for `R^(-j) ∘ w` with the same `s`. Second part: for each reflection `F` of the dihedral group, part (2) of the Main Theorem holds for the pair `F`, `R'⁻¹ F` with `R' = R` and with `R' = R⁻¹`: a triangulated sphere of dimension `d - 1` whose vertex set is `P₁ ∪ P₂`, the two induced complexes, the duality of homology and cohomology, and the Cohen-Macaulay property. -/
def BOTHROT : Prop :=
  (∀ (Q : CoxFactor) (j : ℤ) (w : Q.G) (s : ℕ), s = Module.finrank ℂ (Eig Q.chi (j, w)) →
    Module.finrank ℂ (Module.End.eigenspace (LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation Q.cs w)) (Complex.exp (2 * Real.pi * Complex.I * j / ((Q.chi.order : ℂ) + 2)))) =
        Module.finrank ℂ (Module.End.eigenspace (LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation Q.cs w)) (Complex.exp (-(2 * Real.pi * Complex.I * j) / ((Q.chi.order : ℂ) + 2)))) ∧
    ∀ j' : ℤ, j' = j ∨ j' = -j → IsPure (KZ Q (j', w)) ∧ IsCM (KZ Q (j', w)) ∧ dim (KZ Q (j', w)) = (s : ℤ) - 1 ∧
      Nonempty (P7C55S.Realization (KZ Q (j', w)) ≃ₕ P7C55S.SphereWedge ((s : ℤ) - 1) ((Q.chi.order + 1) ^ s)) ∧
      Module.Free ℤ (homology (KZ Q (j', w)) ((s : ℤ) - 1)) ∧ Module.finrank ℤ (homology (KZ Q (j', w)) ((s : ℤ) - 1)) = (Q.chi.order + 1) ^ s) ∧
  ∀ Q : CoxFactor, ∃ R S : Equiv.Perm (Vt Q), (∀ v, (R v).1 = Rx Q.chi v.1) ∧ (∀ v, (S v).1 = Sx Q.chi v.1) ∧
    ∀ F ∈ Subgroup.closure ({R, S} : Set (Equiv.Perm (Vt Q))), F ∉ Subgroup.zpowers R → ∀ (w : Q.G) (d : ℕ),
      d = Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs w ^ 2 - 1)) → ∀ R', R' = R ∨ R' = R⁻¹ →
      (∃ (V : Type) (_ : LinearOrder V) (Δ : Finset (Finset V)) (P₁ P₂ : Finset V), IsComplex Δ ∧
        Nonempty (↥(P5C511S.Realization Δ) ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) ∧
        Disjoint P₁ P₂ ∧ verts Δ = P₁ ∪ P₂ ∧ SimpIso (induced Δ P₁) (KF Q F w) ∧ SimpIso (induced Δ P₂) (KF Q (R'⁻¹ * F) w)) ∧
      (∀ i : ℤ, Nonempty (homology (KF Q F w) i ≃ₗ[ℤ] cohomology (KF Q (R'⁻¹ * F) w) ((d : ℤ) - 2 - i))) ∧
      (IsPure (KF Q F w) ∧ IsCM (KF Q F w)) ∧ (IsPure (KF Q (R'⁻¹ * F) w) ∧ IsCM (KF Q (R'⁻¹ * F) w)) ∧
      dim (KF Q F w) + dim (KF Q (R'⁻¹ * F) w) = (d : ℤ) - 2

/-- Lemma 6.6, all sentences. `ρ`, `Δ` is a complete simplicial fan in a real space `E` of dimension `d`; the vertex set is the disjoint union of `P 1` and `P 2`; each face of the induced complex `Δ_ν` has at most `n_ν` vertices, and `n_1 + n_2 ≤ d`. Then `n_1 + n_2 = d`, and `Δ_ν` is pure of dimension `n_ν - 1` and Cohen-Macaulay over `ℤ`. For each face `A` of `Δ_ν` with `m` vertices the link is homotopy equivalent to a wedge of `|χ~(lk A)|` spheres of dimension `n_ν - m - 1`, and `Δ_ν` is homotopy Cohen-Macaulay.

Source. The fan paper, Lemma 7.6, all clauses.

Hand proof. The theorem joins two results. `L66` gives n_1 + n_2 = d and that both halves are pure of dimension n_nu - 1 and Cohen-Macaulay over Z. The homotopy statement (`unitProof_ROTHTY`, first part) says for a complete simplicial fan and two complementary vertex sets with these bounds
that the link of each face A with m vertices in the half P is a wedge of spheres of dimension n - m - 1 and that the half is homotopy Cohen-Macaulay. Its argument is the printed one: a map of a sphere of small dimension into the half can be moved in the open set of the
points with a positive coordinate in P to a point outside finitely many proper subspaces, and this open set retracts to the half. Apply it to (P_1, P_2) and to (P_2, P_1); links reduce to the case of the empty face. The number of the spheres is the rank of the top homology, which is the absolute
value of the reduced Euler number.

Fidelity. Same statement as the print. The fan is in a finite-dimensional subspace E of a real space. -/
def BALANCED : Prop :=
  ∀ (U ι : Type) [AddCommGroup U] [Module ℝ U] [LinearOrder ι] (E : Submodule ℝ U) [FiniteDimensional ℝ E] (ρ : ι → U) (Δ : Finset (Finset ι)), IsCompleteFan E ρ Δ →
    ∀ (P : Bool → Finset ι) (n : Bool → ℤ), Disjoint (P false) (P true) → verts Δ = P false ∪ P true → n false + n true ≤ Module.finrank ℝ E →
      (∀ b, ∀ s ∈ induced Δ (P b), (s.card : ℤ) ≤ n b) →
      n false + n true = Module.finrank ℝ E ∧ ∀ b, (IsPure (induced Δ (P b)) ∧ dim (induced Δ (P b)) = n b - 1 ∧ IsCM (induced Δ (P b))) ∧
        (∀ A ∈ induced Δ (P b), Nonempty (P7C55S.Realization (link (induced Δ (P b)) A) ≃ₕ P7C55S.SphereWedge (n b - A.card - 1) (LCTRE.rchi (link (induced Δ (P b)) A)).natAbs)) ∧
        REM8.IsHCM (induced Δ (P b))

/-- `sJV` and `srJV` are its maps `S` and `SR` (products of the reflections of a face). There is an isomorphism `Φ` of the face posets onto `CPF(W)` that commutes with `W` and carries `S`, `SR` and the product `S ∘ SR` to `S_1`, `S_2` and `R`. With the map `(b, y) ↦ (b, -y)` it is an isomorphism onto `CPF(W)` for the other colouring, and `S`, `SR` go to `S_2`, `S_1`, and the product goes to `R⁻¹`. For each colouring `R` and `S_1` generate a dihedral group of order `2(h + 2)`, `S_1 S_2 = R`, `S_2 S_1 = R⁻¹`, and `S_1`, `S_2` generate the same group. The rank is any `n ≥ 1`.

Source. The fan paper, Remark 5.15.

Hand proof. The cited source writes CPF(W) as the set of pairs (cluster face, coset) and defines S and S R by products of the reflections of a face. There is an isomorphism Phi of these face posets with the simplicial complex of the pairs (b, y) (`unitProof_P3P214N`), which commutes with W, and under Phi the two maps become: fix (b, y) if b is a negative
simple root of one colour, and send it to (c b, -y) otherwise, where c is the product of the simple reflections of the other colour. A comparison by cases on b shows that these are S_1 and S_2 on each vertex, hence on each face. The composite of S and S R goes to S_1 S_2 = R. With (b, y) -> (b, -y) one gets the complex for the exchanged colouring; there the same maps
are S_2 and S_1, so the composite becomes S_2 S_1 = R^(-1).
The permutations R and S_1 generate a dihedral group of order 2(h + 2): R has order h + 2, S_1 is an involution and S_1 R S_1 = R^(-1). As S_2 = S_1 R, the two reflections generate the same group.

Fidelity. The print says this for rank at least 2 and defines R and S for rank one separately; here the rank is any n >= 1. The formulas for S_1 and S_2 on the pairs (b, y) are used in the proof and are stated in another module (`FLIB`). -/
def SRCMAPS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    (∃ Φ : Finset (B →₀ ℝ) × Set W → Finset (CPFVtx B),
      (Set.BijOn Φ (P1B.cpfJV cs χ) (↑(cpf cs χ) : Set (Finset (CPFVtx B))) ∧ (∀ x ∈ P1B.cpfJV cs χ, ∀ y ∈ P1B.cpfJV cs χ, (Φ x ⊆ Φ y ↔ P1B.LeJV x y)) ∧
        ∀ u : W, ∀ x ∈ P1B.cpfJV cs χ, Φ (x.1, PRINTBR.coset u x.2) = (Φ x).image (act cs u)) ∧
      (∀ x ∈ P1B.cpfJV cs χ, P1C.sJV χ x ∈ P1B.cpfJV cs χ ∧ P1C.srJV χ x ∈ P1B.cpfJV cs χ ∧
        Φ (P1C.sJV χ x) = (Φ x).image (Sx χ) ∧ Φ (P1C.srJV χ x) = (Φ x).image (SRx χ) ∧ Φ (P1C.sJV χ (P1C.srJV χ x)) = (Φ x).image (Rx χ)) ∧
      Set.BijOn (fun x => (Φ x).image P1C.negV) (P1B.cpfJV cs χ) (↑(cpf cs (P1C.swapC χ)) : Set (Finset (CPFVtx B))) ∧
      ∀ x ∈ P1B.cpfJV cs χ, (Φ (P1C.sJV χ x)).image P1C.negV = ((Φ x).image P1C.negV).image (SRx (P1C.swapC χ)) ∧
        (Φ (P1C.srJV χ x)).image P1C.negV = ((Φ x).image P1C.negV).image (Sx (P1C.swapC χ)) ∧
        ((Φ (P1C.sJV χ (P1C.srJV χ x))).image P1C.negV).image (Rx (P1C.swapC χ)) = (Φ x).image P1C.negV) ∧
    ∀ χ' : Bicolouring cs, ∃ R S₁ S₂ : Equiv.Perm {v // v ∈ verts (cpf cs χ')}, (∀ v, (R v).1 = Rx χ' v.1) ∧ (∀ v, (S₁ v).1 = Sx χ' v.1) ∧ (∀ v, (S₂ v).1 = SRx χ' v.1) ∧
      REM8.IsDih (χ'.order + 2) R S₁ S₂ ∧ S₁ * S₂ = R ∧ S₂ * S₁ = R⁻¹ ∧
      Subgroup.closure ({S₁, S₂} : Set (Equiv.Perm {v // v ∈ verts (cpf cs χ')})) = Subgroup.closure {R, S₁}

/-- for `d = 0` it is `{∅}`. for `m = d` it is `{∅}`. -/
def LINKSPH : Prop :=
  ∀ (U ι : Type) [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] [LinearOrder ι] (ρ : ι → U) (Φ : Finset (Finset ι)), IsCompleteFan (⊤ : Submodule ℝ U) ρ Φ →
    Nonempty (↥(P5C511S.Realization Φ) ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ U))) 1)) ∧ (Module.finrank ℝ U = 0 → Φ = {∅}) ∧
    ∀ A ∈ Φ, A.card ≤ Module.finrank ℝ U ∧ Nonempty (↥(P5C511S.Realization (link Φ A)) ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ U - A.card))) 1)) ∧
      (A.card = Module.finrank ℝ U → link Φ A = {∅})

/-- `RC` is a map with the rule of the companion paper: `(b, y)` with `b = β(x)` goes to `(b', y)` with `λ_b' = γ λ_b` if `t_x ≤ h - 1`, and to `(b', -y)` with `λ_b' = -λ_b` if `t_x ≥ h`. A map has this rule if and only if it is `[x; y] ↦ [x⁺; y]`, the map `R` of formula (5.6). -/
def COMPR : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ st : B → B, FANJOIN.IsStar cs st → ∀ RC : CPFVtx B → CPFVtx B,
      (∀ v ∈ verts (cpf cs χ), ∀ x, Pl χ x → 0 ≤ x.1 → x.1 ≤ χ.order + 1 → v.root = FANJOIN.bt χ x → (RC v).root ∈ aPos cs ∧
        (x.1 ≤ (χ.order : ℤ) - 1 → FANJOIN.lamb χ ω (RC v).root = F16.CoxeterSystem.geometricRepresentation cs (gam χ) (FANJOIN.lamb χ ω v.root) ∧ (RC v).pt = v.pt) ∧
        ((χ.order : ℤ) ≤ x.1 → FANJOIN.lamb χ ω (RC v).root = -FANJOIN.lamb χ ω v.root ∧ (RC v).pt = -v.pt)) ↔
      ∀ x, Pl χ x → ∀ g : W, RC (FANJOIN.cl χ st x (F16.CoxeterSystem.geometricRepresentation cs g (ll χ ω x))) =
        FANJOIN.cl χ st (x.1 + 2, x.2) (F16.CoxeterSystem.geometricRepresentation cs g (ll χ ω x))

/-- If the multiplicity `s` of Maintheorem D is at most `2`, then the complex `Orb_(R^j ∘ w)(CPF(W))` has the dimension at most `1`, and it is shellable.

Source. A partial answer to the fan paper, Question 13.4: the case s <= 2. It is not a numbered result of the print.

Hand proof. By the theorem on the rotations the orbit complex K of R^j o w is Cohen-Macaulay over Z of dimension s - 1. If s <= 2, then the dimension is at most 1. A Cohen-Macaulay complex of dimension at most 1 is the complex {empty set}, a finite non-empty set of points or a connected graph, and each of these is
shellable: for a graph, add the edges one at a time so that each new edge meets the part before it.

Fidelity. j is an integer, W is given with its colouring and irreducible. The question itself, for all s, stays open here. -/
def SMALLS : Prop :=
  ∀ (Q : CoxFactor) (j : ℤ) (w : Q.G), Module.finrank ℂ (Eig Q.chi (j, w)) ≤ 2 → dim (KZ Q (j, w)) ≤ 1 ∧ SHL.Shellable (KZ Q (j, w))

end SE5

section SE6
open F1 F16 F74 F18 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSPL FUSSLEM FUSSRED EXA3
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

/-- Type `A_3`, `W = S_4`. For the first cluster `C` of the print the triangles of the triangulation are `012`, `025`, `235`, `345`. `D` is the dictionary of the vertices and the labelled diagonals. The facets `[C, g]_0`, `g ∈ W`, are the labellings of the four triangles by the labels `1, …, 4`, each labelling belongs to exactly one `g`, and there are `24`.

Source. The fan paper, Example 13.6: the paragraph on the facets [C, g]_0 as the 24 labellings of a triangulation. Only the first of the four listed clusters is in this statement.

Hand proof. For C = {(0,2), (1,1), (1,3)} the diagonals are {2,5}, {0,2}, {3,5}, and l_x = e_12, e_1, e_123. A check of the subsets of the hexagon shows that the polygons cut out by these three diagonals are the triangles 012, 025, 235, 345, and that the three pairings that decide compatibility vanish. The dictionary D sends the
class [(t,i); e_A] to the diagonal of the place with the labels of A on the side of the corners from (t-i)/2 to (t+i)/2 + 1; it is one to one on the vertices. For g in W the facet with the vertices [x; g l_x], x in C, goes to the
labelled dissection in which the triangle number c has the label g(c): the sides of the three diagonals have the labels {g1, g2}, {g1}, {g1, g2, g3}, and these sets determine one label for each triangle. Each distribution of one label to each triangle is a permutation, so g -> labelling is
a bijection onto the labellings, and their number is 4! = 24. As D is one to one, different g give different facets.

Fidelity. The nodes are 0, 1, 2 and the labels 0, ..., 3 in the formal text, and 1, 2, 3 and 1, ..., 4 in the print. The compatibility of the other thirteen clusters is not in this statement. -/
def LABTWF : Prop :=
  ∀ (cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))) (χ : Bicolouring cs), IsA3 cs χ →
    ∀ (C : Fin 3 → ℤ × Fin 3) (A : Fin 3 → Finset (Fin 4)) (𝒟 : Finset (Finset (Finset (ZMod 6)))) (T : Fin 4 → Finset (ZMod 6)),
      C = ![(0, 1), (1, 0), (1, 2)] → A = ![{0, 1}, {0}, {0, 1, 2}] → 𝒟 = Finset.univ.image (fun i => dg (C i)) → T = ![{0, 1, 2}, {0, 2, 5}, {2, 3, 5}, {3, 4, 5}] →
      Cmp χ 1 0 (Finset.univ.image C) ∧ (∀ i, lv χ (C i) = eA (A i)) ∧ (∀ X, Poly 𝒟 X ↔ ∃ c, X = T c) ∧
      ∃ D : FussVtx (Fin 3) → Finset (Finset (ZMod 6) × Finset (Fin 4)), Set.InjOn D (verts (cpfL cs χ 1)) ∧
        (∀ x, IsPl χ x → ∀ A' : Finset (Fin 4), A'.card = (x.2 : ℕ) + 1 → ∀ v, IsCl χ v x A' → D v = ldg x A') ∧
        ∃ f : Equiv.Perm (Fin 4) → Finset (FussVtx (Fin 3)),
          (∀ g, f g ∈ facets (cpfL cs χ 1) ∧ ∀ v, v ∈ f g ↔ ∃ i, IsCl χ v (C i) ((A i).image g)) ∧
          (∀ g, LDis 𝒟 (fun c => T (g⁻¹ c)) ∧ (f g).image D = ldd 𝒟 fun c => T (g⁻¹ c)) ∧
          (∀ t, LDis 𝒟 t ↔ ∃ g : Equiv.Perm (Fin 4), t = fun c => T (g⁻¹ c)) ∧
          Function.Injective f ∧ Set.BijOn (fun g : Equiv.Perm (Fin 4) => fun c => T (g⁻¹ c)) Set.univ {t | LDis 𝒟 t} ∧ {t | LDis 𝒟 t}.ncard = 24

end SE6

section SE7
open F1 F16 F74 F18 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSPL FUSSLEM FUSSRED EXA3
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

/-- the column of the ranks. Type `A_3`; `KS χ false w` is `K_1` and `KS χ true w` is `K_2` for the element `w`; `tb` lists the values by the cycle type `1`, `(12)`, `(12)(34)`, `(123)`, `(1234)`. The numbers `d` are `3, 3, 3, 1, 1`, and the ranks for `K_1` and `K_2` are `5, 3, 5, 1, 1`. For `d = 3` the rank for `K_1` is the number of the points minus `1`, and `K_2` is connected. For `d = 1`, `K_1 = {∅}` and `K_2` is a pair of points. For `w = 1` the graph `K_2` is connected with `8` vertices and `12` edges, it has `5` independent cycles, and `H~_0(K_1; ℤ)` and `H~^1(K_2; ℤ)` are `ℤ^5`.

Source. The fan paper, Example 13.6: the numbers d and the column of the ranks in the left part of Table 1, and the paragraph on w = 1.

Hand proof. d = dim ker(w^2 - 1) and the numbers of the vertices and edges of K_1 and K_2 are computed for one element of each cycle type, by the count of the labelled diagonals that the reflection keeps; conjugate elements have isomorphic orbit complexes. By Main Theorem (2) both complexes are Cohen-Macaulay and their homology is dual,
H_i(K_1) = H^(d-2-i)(K_2), so the ranks agree. The rank in the top degree is the reduced Euler number up to the sign. For d = 3, K_1 is a set of 6, 4 or 6 points, so the rank is the number of points minus 1: 5, 3, 5. K_2 is a graph. As a Cohen-Macaulay complex of
dimension 1 it is connected. For d = 1, K_1 = {empty set} and K_2 is a pair of points, so both ranks are 1. For w = 1 the graph K_2 has 8 vertices and 12 edges and is connected, so it has 12 - 8 + 1 = 5 independent cycles. The top homology groups are free, hence H_0(K_1) = Z^5, and by the
duality H^1(K_2) = H_0(K_1) = Z^5.

Fidelity. The table is given as a function of the cycle type, for every w and not only for the representatives. Most of the numbers of faces of the table are in another theorem. -/
def TABLEFT : Prop :=
  ∀ (cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))) (χ : Bicolouring cs), IsA3 cs χ → ∀ (w : Equiv.Perm (Fin 4)) (d : ℕ),
    d = Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w ^ 2 - 1)) →
      d = tb 3 3 3 1 1 w ∧ (IsCM (KS χ false w) ∧ IsCM (KS χ true w)) ∧
      (∀ b, Module.Free ℤ (homology (KS χ b w) (dim (KS χ b w))) ∧ Module.finrank ℤ (homology (KS χ b w) (dim (KS χ b w))) = tb 5 3 5 1 1 w ∧
        ∀ i, i ≠ dim (KS χ b w) → Subsingleton (homology (KS χ b w) i)) ∧
      (d = 3 → dim (KS χ false w) = 0 ∧ dim (KS χ true w) = 1 ∧
        Module.finrank ℤ (homology (KS χ false w) 0) + 1 = ((KS χ false w).filter fun A => A.card = 1).card ∧ (P1CONN.gr (KS χ true w) ∅).Connected) ∧
      (d = 1 → KS χ false w = {∅} ∧ ((KS χ true w).filter fun A => A.card = 1).card = 2 ∧ ∀ A ∈ KS χ true w, A.card ≤ 1) ∧
      (w = 1 → (P1CONN.gr (KS χ true w) ∅).Connected ∧ ((KS χ true w).filter fun A => A.card = 1).card = 8 ∧ ((KS χ true w).filter fun A => A.card = 2).card = 12 ∧
        Module.finrank ℤ (homology (KS χ true w) 1) = 5 ∧ Nonempty (homology (KS χ false w) 0 ≃ₗ[ℤ] (Fin 5 → ℤ)) ∧ Nonempty (cohomology (KS χ true w) 1 ≃ₗ[ℤ] (Fin 5 → ℤ)))

/-- The column of the ranks. Type `A_3`, `h = 4`; `KR χ j w` is the orbit complex of `R^j ∘ w`, `s` its number of Theorem 7.1. The dimension is `s - 1`, the reduced homology is `0` below the top degree, the rank is the reduced Euler number up to the sign, and it is `5^s = (h + 1)^s`. The values are `125, 25, 25, 5, 5, 5, 5, 5` in the rows of the table; for all other pairs `s = 0` and the complex is `{∅}`.

Source. The fan paper, Example 13.6: the number s and the column of the ranks in the right part of Table 1, with the sentence on 5^s.

Hand proof. s is the multiplicity of the eigenvalue exp(-2 pi i j/6) of w on V_C. It depends on j modulo 6 and on the cycle type of w, and the characteristic polynomial of the permutation gives the listed values. By the theorem on the rotations the orbit complex is Cohen-Macaulay of dimension s - 1. So its reduced homology is 0
below the top degree and free in the top degree, and its rank there is the reduced Euler number up to the sign (-1)^(s+1). The numbers of faces of each row give 125 = -1 + 42 - 252 + 336, 25 = 1 - 18 + 42, 25 = 1 - 24 + 48, and 6 - 1 = 5 in the other rows. In each row this is 5^s, and h + 1 = 5. For
s = 0 the dimension is -1, so the complex is {empty set}, and its rank is 1.

Fidelity. All pairs (j, w), j in Z, are in the statement, also those with s = 0 that the table does not list. The numbers of faces are used through the clause on `HasF` and are listed in another theorem. -/
def TABRIGHT : Prop :=
  ∀ (cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))) (χ : Bicolouring cs), IsA3 cs χ → ∀ (j : ℤ) (w : Equiv.Perm (Fin 4)) (s : ℕ),
    s = Module.finrank ℂ (LinearMap.ker (AP cs χ 1 (j, w) - 1)) →
      (s = if j % 6 = 0 then tb 3 2 1 1 0 w else if j % 6 = 3 then tb 0 1 2 0 1 w else if j % 6 = 2 ∨ j % 6 = 4 then tb 0 0 0 1 0 w else 0) ∧
      IsCM (KR χ j w) ∧ dim (KR χ j w) = (s : ℤ) - 1 ∧ (∀ i, i ≠ (s : ℤ) - 1 → Subsingleton (homology (KR χ j w) i)) ∧ Module.Free ℤ (homology (KR χ j w) ((s : ℤ) - 1)) ∧
      Module.finrank ℤ (homology (KR χ j w) ((s : ℤ) - 1)) = 5 ^ s ∧ Module.finrank ℤ (homology (KR χ j w) ((s : ℤ) - 1)) = (χ.order + 1) ^ s ∧
      (∀ F, HasF (KR χ j w) F → (Module.finrank ℤ (homology (KR χ j w) ((s : ℤ) - 1)) : ℤ) = (-1) ^ (s + 1) * (-1 + F.1 - F.2.1 + F.2.2)) ∧
      Module.finrank ℤ (homology (KR χ j w) ((s : ℤ) - 1)) =
        (if j % 6 = 0 then tb 125 25 5 5 1 w else if j % 6 = 3 then tb 1 5 25 1 5 w else if j % 6 = 2 ∨ j % 6 = 4 then tb 1 1 1 5 1 w else 1) ∧
      (s = 0 → KR χ j w = {∅})

end SE7

section SE9
section
open F1 F16 FUSS P1OF VIII11J VIII1STEP
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

/-- the number `exp(-2πi k/(mh + 2))` -/
noncomputable def muM {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ)) / ((m : ℂ) * (χ.order : ℂ) + 2))

/-- `ker(u - μ) ⊆ V ⊗ ℂ` -/
noncomputable def kerC {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (u : W) (μ : ℂ) : Submodule ℂ (TensorProduct ℝ ℂ (B →₀ ℝ)) :=
  Module.End.eigenspace ((F16.CoxeterSystem.geometricRepresentation cs u).baseChange ℂ) μ

/-- `θ` is the map `R^j ∘ w` on the vertices of `CPF^(m)(W)` -/
def IsRw {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (R : Equiv.Perm (VS (cpfL cs χ m))) (q : ℤ × W)
    (θ : Equiv.Perm (VS (cpfL cs χ m))) : Prop :=
  ∀ v u : VS (cpfL cs χ m), u.1 = R3EVEN.fuAct cs q.2 v.1 → (θ v).1 = ((R ^ q.1) u).1

/-- `R` satisfies `ζ² ρ_ν(v) = ρ_ν(R v)`, `ν = 1, 2` -/
def IsRr {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (R : Equiv.Perm (VS (cpfL cs χ m))) : Prop :=
  ∀ v b, ROTCM.rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) (ROTCM.rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) (FUSSRAY.ray χ m b v.1)) = FUSSRAY.ray χ m b (R v).1

/-- Theorem 11.27. `m ≥ 2`, `R` is the rotation of formula (11.13), `Y` a flat, `H` a set of pairs `(j, w)` with `j ∈ ℤ`, `w Y = Y`; `K` is the orbit complex of the group generated by the `R^j ∘ w` on the part over `Y`, `s = dim E`. `HOM`: `K` is pure of dimension `s - 1` and Cohen-Macaulay, the reduced homology is free of rank `(mh + 1)^s` in the degree `s - 1` and `0` in all other degrees, and `χ~(K) = -(-mh - 1)^s`. `K` is a wedge of `(mh + 1)^s` spheres of dimension `s - 1`. for `g = R^k ∘ u` with the printed condition, `g` induces a map on the homology with the trace `(-1)^s (-mh - 1)^(dim (E ∩ ker(u - μ_k)))`.

Source. The fan paper, Theorem 8.1, parts (1) to (3), for m >= 2.

Hand proof. The rotation R of the print is the inverse of the rotation r of the library, and r has order mh + 2 on the vertices. So R^j, j in Z, is a power of r with a non-negative exponent, and the group generated by the maps R^j o w, (j, w) in H, has the same invariant faces as the set of these maps.
Hence K is the orbit complex of a set of pairs with non-negative exponents, and the printed eigenspace is the one of these pairs. For such sets the claims are proved in two theorems.
Homology and traces (`unitProof_ROTLEV`): K is pure of dimension s - 1 and Cohen-Macaulay because it is one of two equal halves of the fixed fan in a space of real dimension 2s. One pair q has the same orbit complex (Lemma 8.4), and the reduced Euler number of this one is
-(-mh - 1)^s by the count of the invariant faces. So the rank is (mh + 1)^s. For g as in (3), Lefschetz' formula gives the trace as an alternating sum over the faces that g keeps, and this is the reduced Euler number of the orbit complex for H together with g; its exponent is d.
Wedge (`unitProof_ROTHTY`): the link argument for complementary halves shows that K is (s - 2)-connected, so it is a wedge of (mh + 1)^s spheres of dimension s - 1.

Fidelity. m = 1 is in another theorem, and part (4) is not here. The words "homotopy Cohen-Macaulay" of (1) do not occur: the statement has "Cohen-Macaulay over Z" and the wedge for K itself, not for its links. The trace is over Q, and the clause on the condition of (3) is the printed one. -/
def FUSSHOM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m →
    (∃! st : B → B, A3EASY.IsStar χ st) ∧ ∀ st : B → B, A3EASY.IsStar χ st →
      (∃ p : (B →₀ ℝ) × ℕ → ℤ × B, ∀ a ∈ labelsM cs m, VIII11M.PlOf χ m a (p a)) ∧
      ∀ p : (B →₀ ℝ) × ℕ → ℤ × B, (∀ a ∈ labelsM cs m, VIII11M.PlOf χ m a (p a)) → (∃! R, IsRp χ st m p R) ∧
        ∀ R, IsRp χ st m p R → ∀ (D : Set W) (Y : Submodule ℝ (B →₀ ℝ)), (∀ t ∈ D, cs.IsReflection t) → Y = ROTCM.fixSet cs D →
          ∀ H : Set (ℤ × W), (∀ q ∈ H, Y.map (F16.CoxeterSystem.geometricRepresentation cs q.2) = Y) →
            (∀ q ∈ H, ∃! θ, IsResm χ m R Y q θ) ∧
            let K := OrbG (FUSSRAY.cpfmOn cs χ m Y) (ThetaR χ m R Y H)
            let s := Module.finrank ℂ (eigR χ m Y H)
            ROTHOM.HOM K s (m * χ.order) ∧ ROTHTY.WEDGES K s (m * χ.order) ∧
            ∀ (k : ℤ) (u : W), Y.map (F16.CoxeterSystem.geometricRepresentation cs u) = Y → (∃! g, IsResm χ m R Y (k, u) g) ∧ ∀ g, IsResm χ m R Y (k, u) g →
              (∀ q ∈ H, ∃ q' ∈ H, ∀ θ θ', IsResm χ m R Y q θ → IsResm χ m R Y q' θ' → θ * g = g * θ') →
              ∀ T : FussVtx B → FussVtx B, (∀ v, T v.1 = (g v).1) →
                ROTHOM.TRACE K T s (Module.finrank ℂ (eigR χ m Y H ⊓ kerC cs u (muM χ m k) : Submodule ℂ (TensorProduct ℝ ℂ (B →₀ ℝ)))) (m * χ.order)

/-- Corollary 11.28 and Proposition 11.30. `m ≥ 2`. `R` is the rotation of formula (11.13); it exists. The top homology of `CPF^(m)(W)` is free of rank `(mh + 1)^n`, and the trace of `R^k ∘ u` is `(-1)^n (-mh - 1)^(dim ker(u - μ_k))`, for all `k ∈ ℤ`, `u ∈ W`, over `ℤ` and over `ℚ`. For one map `R^j ∘ w` and `s = dim ker(w - μ_j)` the top homology of its orbit complex is free of rank `(mh + 1)^s`, the reduced Euler number is `-(-mh - 1)^(dim ker(A_q - 1))`, and for `u w = w u` the trace of `R^k ∘ u` is the printed one.

Source. The fan paper, Theorem 8.1 (2) and (3) for one pair or no pair and Y = V, and Proposition 8.9 with delta = 1; all for m >= 2.

Hand proof. As in the theorem before this one, R^j is replaced by a non-negative power of the inverse rotation. For H empty, K = CPF^(m)(W), E = V_C and s = n. So the top homology has the rank (mh + 1)^n, and the trace of R^k o u is (-1)^n (-mh - 1)^d with d = dim ker(u - mu_k), mu_k = exp(-2 pi i k/(mh+2)). The trace
over Z of a map of free groups is the trace over Q after extension of the coefficients. For one pair (j, w) the complex K is the orbit complex of the cyclic group of R^j o w, and s = dim ker(w - mu_j). The homology claims are again those of `unitProof_ROTLEV`. The reduced Euler number of a complex with free homology only in degree s - 1, of rank
(mh+1)^s, is (-1)^(s-1) (mh+1)^s = -(-mh-1)^s, and ker(A_q - 1) = ker(w - mu_j) for q = (j, w). If u w = w u, then R^k o u commutes with R^j o w, so the condition of part (3) holds with the pair itself.

Fidelity. In Proposition 8.9 the print has an isometry delta that normalises W; here delta = 1. The case m = 1 is not here. -/
def FUSSTWO : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m →
    (∃ st p R, A3EASY.IsStar χ st ∧ (∀ a ∈ labelsM cs m, VIII11M.PlOf χ m a (p a)) ∧ IsRp χ st m p R) ∧
    ∀ st : B → B, A3EASY.IsStar χ st → ∀ p : (B →₀ ℝ) × ℕ → ℤ × B, (∀ a ∈ labelsM cs m, VIII11M.PlOf χ m a (p a)) → ∀ R, IsRp χ st m p R →
      (∀ q, ∃! θ, IsRw χ m R q θ) ∧
      (ROTHOM.HOM (cpfL cs χ m) (Fintype.card B) (m * χ.order) ∧
        ∀ (k : ℤ) (u : W) (g : Equiv.Perm (VS (cpfL cs χ m))), IsRw χ m R (k, u) g →
          (∀ T : FussVtx B → FussVtx B, (∀ v, T v.1 = (g v).1) → ROTHOM.TRACEZ (cpfL cs χ m) T (Fintype.card B) (Module.finrank ℂ (kerC cs u (muM χ m k))) (m * χ.order)) ∧
          (∃ φ, ROTHOM.IndMap (cpfL cs χ m) g φ) ∧ ∀ φ, ROTHOM.IndMap (cpfL cs χ m) g φ →
            LinearMap.trace ℚ _ (φ (Fintype.card B)) = (-1 : ℚ) ^ Fintype.card B * (-((m * χ.order : ℕ) : ℚ) - 1) ^ Module.finrank ℂ (kerC cs u (muM χ m k))) ∧
      ∀ (j : ℤ) (w : W) (θ : Equiv.Perm (VS (cpfL cs χ m))), IsRw χ m R (j, w) θ →
        let K := OrbG (cpfL cs χ m) (Subgroup.zpowers θ)
        let s := Module.finrank ℂ (kerC cs w (muM χ m j))
        ROTHOM.HOM K s (m * χ.order) ∧ LCTRE.rchi K = -(-((m * χ.order : ℕ) : ℤ) - 1) ^ Module.finrank ℂ (LinearMap.ker (FUSSLEM.AP cs χ m (j, w) - 1)) ∧
        ∀ (k : ℤ) (u : W), u * w = w * u → ∀ g, IsRw χ m R (k, u) g → ∀ T : FussVtx B → FussVtx B, (∀ v, T v.1 = (g v).1) →
          ROTHOM.TRACE K T s (Module.finrank ℂ (kerC cs w (muM χ m j) ⊓ kerC cs u (muM χ m k) : Submodule ℂ (TensorProduct ℝ ℂ (B →₀ ℝ)))) (m * χ.order)

/-- Corollary 9.5 (1). `n ≤ 2` and `m ≥ 1`. `R` is the map with `ζ² ρ_ν(v) = ρ_ν(R v)`; `Θ_H` is generated by the `R^j ∘ w`, `(j, w) ∈ H`. The orbit complex on the part over the flat `Y` is pure of dimension `s - 1` and Cohen-Macaulay over `ℤ`.

Source. The case n <= 2 of the fan paper, Theorem 8.1 (1), for all m >= 1. It is not stated separately in the print.

Hand proof. R is the map with zeta^2 rho_nu(v) = rho_nu(R v). It is unique, because different vertices have different vectors, and the inverse of the rotation of the library satisfies the equation. So R^j is a power of this rotation with a non-negative exponent, and the orbit complex is the one of a set of pairs with
non-negative exponents. For n <= 2 purity, the dimension and the Cohen-Macaulay property are the second part of `unitProof_FUSSI2`, whose proof uses only the fan in real dimension at most 4. The complex dimension of the printed eigenspace is half the real dimension of the space there.

Fidelity. The conclusion is "Cohen-Macaulay over Z" and not "homotopy Cohen-Macaulay". The results for all n contain this one. -/
def RANKTWO : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → Fintype.card B ≤ 2 → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    (∃! R, IsRr χ m R) ∧ ∀ R, IsRr χ m R → ∀ (D : Set W) (Y : Submodule ℝ (B →₀ ℝ)), (∀ t ∈ D, cs.IsReflection t) → Y = ROTCM.fixSet cs D →
      ∀ H : Set (ℤ × W), (∀ q ∈ H, Y.map (F16.CoxeterSystem.geometricRepresentation cs q.2) = Y) →
        (∀ q ∈ H, ∃! θ, IsResm χ m R Y q θ) ∧
        let K := OrbG (FUSSRAY.cpfmOn cs χ m Y) (ThetaR χ m R Y H)
        IsPure K ∧ dim K = (Module.finrank ℂ (eigR χ m Y H) : ℤ) - 1 ∧ IsCM K
end

section
open F1 F16 F74 F18
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-- If the number `e^(2π i j/(h + 2))` is real, then the orbit complex `Orb_(R^j ∘ w)(CPF(W))` is shellable. Its faces are the faces of `CPF(W)` that `R^j ∘ w` keeps.

Source. A partial answer to the fan paper, Question 13.4: the case of a real eigenvalue, that is, R^j o w with exp(2 pi i j/(h+2)) = 1 or -1. It is not a numbered result of the print.

Hand proof. The map R has order h + 2 on the vertices, so R^j depends only on j modulo h + 2, and exp(2 pi i j/(h+2)) has the same property. Replace j by its residue in [0, h + 1]. For a non-negative exponent the claim is the theorem on shellability for a
real eigenvalue (`unitProof_L85REAL`). The first clause is general: the faces of an orbit complex are the sets of orbits whose union is a face, and the union gives an isomorphism of the face poset of the orbit complex onto the poset of the invariant faces.

Fidelity. Only the real case; the question asks for all j. The first clause restates the definition of the orbit complex as a poset of invariant faces. -/
def REALSH : Prop :=
  ∀ (Q : CoxFactor) (j : ℤ) (w : Q.G),
    FANGAPB.PosetIso (cpf Q.cs Q.chi) {FANGAPB.rowZ Q.chi (j, w)} (FANGAPB.KZ Q (j, w)) ∧
    ((Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / ((Q.chi.order : ℂ) + 2))).im = 0 → SHL.Shellable (FANGAPB.KZ Q (j, w)))
end

end SE9

section SE10
section
open F1 F16 FUSS P1OF
attribute [local instance] FUSS.FussVtx.linearOrder

open Classical in
/-- the rotation of the labels of `CPF^(m)(W)`: `b^k ↦ b^(k+1)` for `k < m`; `b^m` and `-α_i` go to the images of `b` and of `-α_i` under `τ_0 τ_1`, with the colour `1`; a label is a pair (root, colour), and `-α_i` has the colour `1` -/
noncomputable def rotLab {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (a : (B →₀ ℝ) × ℕ) : (B →₀ ℝ) × ℕ :=
  if a.1 ∈ positiveRoots cs ∧ a.2 < m then (a.1, a.2 + 1) else (F49.tauC χ false (F49.tauC χ true a.1), 1)

/-- the label `a` of a vertex `(a, y)` -/
def labV {B : Type} (v : FussVtx B) : (B →₀ ℝ) × ℕ := (v.root, v.colour)

/-- Section 9.2. `m ≥ 1`, `p` is the position of a label, `L = mh + 2`. The positions are in `0, …, mh + 1`, and the rotation of the labels adds `h` modulo `L`. For `m = 1`: `τ_1 τ_0` adds `2` modulo `h + 2`, and `τ_0 τ_1` maps the position `p` to `p + h` for `p ≤ 1` and to `p - 2` for `p ≥ 2`. The label `b^m` with `p(b) ≥ 2` goes from `p(b) + (m - 1) h` to `p(b) - 2 ≡ p(b) + mh`. `R` and `S_1` are given by `ζ² ρ_ν(v) = ρ_ν(R v)` and by the complex conjugation on the first copy. On the labels `R⁻¹` is the rotation, `S_1` maps `p` to `-p`, and `S' = R^(-m) S_1` maps `p` to `-2 - p`. `R⁻¹` and `S'` are the two maps `fuR`, `fuS` of the source on the vertices. -/
def POSN : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    let h : ℤ := χ.order
    let L : ℤ := m * h + 2
    let p : (B →₀ ℝ) × ℕ → ℤ := fun a => (pos χ m a : ℤ)
    (∀ a ∈ labelsM cs m, 0 ≤ p a ∧ p a ≤ m * h + 1 ∧ rotLab χ m a ∈ labelsM cs m ∧ p (rotLab χ m a) ≡ p a + h [ZMOD L]) ∧
    (m = 1 → (∀ a ∈ aPos cs, (F49.tauC χ true (F49.tauC χ false a), 1) ∈ labelsM cs m ∧ p (F49.tauC χ true (F49.tauC χ false a), 1) ≡ p (a, 1) + 2 [ZMOD h + 2]) ∧
      ∀ a ∈ aPos cs, (p (a, 1) ≤ 1 → p (F49.tauC χ false (F49.tauC χ true a), 1) = p (a, 1) + h) ∧ (2 ≤ p (a, 1) → p (F49.tauC χ false (F49.tauC χ true a), 1) = p (a, 1) - 2)) ∧
    (∀ b ∈ positiveRoots cs, 2 ≤ p (b, 1) → p (b, m) = p (b, 1) + (m - 1) * h ∧ rotLab χ m (b, m) = (F49.tauC χ false (F49.tauC χ true b), 1) ∧
      p (rotLab χ m (b, m)) = p (b, 1) - 2 ∧ p (b, 1) - 2 ≡ p (b, 1) + m * h [ZMOD L]) ∧
    (∃! R, IsRr χ m R) ∧ (∃! S₁ : Equiv.Perm (VIII1STEP.VS (cpfL cs χ m)), ∀ v, FUSSRAY.cj (FUSSRAY.ray χ m false v.1) = FUSSRAY.ray χ m false (S₁ v).1) ∧
    ∀ R S₁ : Equiv.Perm (VIII1STEP.VS (cpfL cs χ m)), IsRr χ m R → (∀ v, FUSSRAY.cj (FUSSRAY.ray χ m false v.1) = FUSSRAY.ray χ m false (S₁ v).1) →
      (∀ v, labV (R⁻¹ v).1 = rotLab χ m (labV v.1)) ∧ (∀ v, p (labV (S₁ v).1) ≡ -p (labV v.1) [ZMOD L]) ∧
      (∀ v, p (labV (((R ^ m)⁻¹ * S₁) v).1) ≡ -2 - p (labV v.1) [ZMOD L]) ∧
      (∀ v, (R⁻¹ v).1 = R3EVEN.fuR χ m v.1) ∧ ∀ v, (((R ^ m)⁻¹ * S₁) v).1 = R3EVEN.fuS χ m v.1
end

end SE10

section SE11
section Lk
open F1 Classical LINKG LINKC
variable {U V : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder V]

/-- the cycles `x = ∑_σ x_σ σ` of dimension `s - 1`, `σ` in the facets of `K` -/
abbrev Zc (K : Finset (Finset V)) (s : ℕ) : Type := LinearMap.ker (F1.bd K ((s : ℤ) - 1) ((s : ℤ) - 2))

/-- the printed signed count, for a point `q` -/
noncomputable def cnt {s : ℕ} (β : Module.Basis (Fin (s + s)) ℝ U) (ρ : Bool ×ₗ V → U) (K : Finset (Finset V)) (q : U) (x z : Zc K s) : ℤ :=
  (-1) ^ s * ∑ σ ∈ topX K s, ∑ τ ∈ topX K s,
    if Hit s ρ q (σ.image (mkL false)) (τ.image (mkL true)) then sgJ β ρ (σ.image (mkL false)) (τ.image (mkL true)) * ex x.1 σ * ex z.1 τ else 0

/-- `q` is in general position: it is in no space spanned by fewer than `2 s` of the vectors `ρ_ν(O)` -/
def GenPos (s : ℕ) (ρ : Bool ×ₗ V → U) (K : Finset (Finset V)) (q : U) : Prop := Gen s ρ (AX mkL K false ∪ AX mkL K true) q
end Lk

section Rows
open F1 F16 F74 ROTCM VIII1STEP Classical LINKG LINKC
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Defs
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- `K = Orb_{Θ_H}(CPF(W)_Y)` -/
noncomputable def KP (χ : Bicolouring cs) (Y : Submodule ℝ (B →₀ ℝ)) (H : Set (ℤ × W)) : Finset (Finset (AtomOf (CPFVtx B))) := OrbG (cpfOn cs χ Y) (ThetaH χ Y H)

/-- `E` as a real space: the pairs `(x, y)` with `x + i y ∈ E` -/
noncomputable def ER (χ : Bicolouring cs) (Y : Submodule ℝ (B →₀ ℝ)) (H : Set (ℤ × W)) : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ)) := ((eigE χ Y H).restrictScalars ℝ).comap (cx (B →₀ ℝ))

/-- the vectors `ρ_ν(O)`, `ν = false, true`, in a real subspace `E` -/
noncomputable def rhoP (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (E : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) : Bool ×ₗ AtomOf (CPFVtx B) → E :=
  rhoE E (orbitSum (xiRay χ k)) F74.RowIso.atomEmb
end Defs

/-- the signed count of formula (7.3) does not depend on the point `q` in general position. Such points exist, and `K` and `E` are as in Theorem 7.1 (`dim K = s - 1`, `dim_ℝ E = 2 s`, `ρ_ν(O) = ∑_{v ∈ O} ρ_ν(v)`). -/
def SIGNCNT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
    ∀ (D : Set W) (Y : Submodule ℝ (B →₀ ℝ)), (∀ t ∈ D, cs.IsReflection t) → Y = fixSet cs D →
    ∀ H : Set (ℤ × W), (∀ p ∈ H, Y.map (F16.CoxeterSystem.geometricRepresentation cs p.2) = Y) →
    ∀ s : ℕ, s = Module.finrank ℂ (eigE χ Y H) → 1 ≤ s →
      IsPure (KP χ Y H) ∧ dim (KP χ Y H) = (s : ℤ) - 1 ∧ Module.finrank ℝ (ER χ Y H) = s + s ∧
      (∀ O ∈ verts (KP χ Y H), ∀ ν, ((rhoP χ k (ER χ Y H) (mkL ν O) : ER χ Y H) : (B →₀ ℝ) × (B →₀ ℝ)) = ∑ v ∈ O.val, xiRay χ k ⟨ν, v⟩) ∧
      (∃ q, GenPos s (rhoP χ k (ER χ Y H)) (KP χ Y H) q) ∧
      ∀ (β : Module.Basis (Fin (s + s)) ℝ (ER χ Y H)) (x z : Zc (KP χ Y H) s) (q q' : ER χ Y H), GenPos s (rhoP χ k (ER χ Y H)) (KP χ Y H) q → GenPos s (rhoP χ k (ER χ Y H)) (KP χ Y H) q' →
        cnt β (rhoP χ k (ER χ Y H)) (KP χ Y H) q x z = cnt β (rhoP χ k (ER χ Y H)) (KP χ Y H) q' x z
end Rows

end SE11

section SE12
section Prk
open F1 F16 FANPLACE
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- `ℓ(x) = n - dim Fix(x)` -/
noncomputable def ell (cs : CoxeterSystem M W) (x : W) : ℕ := Fintype.card B - Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs x - 1))

noncomputable def cEl (χ : Bicolouring cs) : W := (gam χ)⁻¹

/-- `(C; v_0, …, v_N)` is in `Park_c(N)`: `v_0 v_1 ⋯ v_N = c`, `∑ ℓ(v_i) = n`, and `C = g P` for the group `P` of the elements of `W` that fix `Fix(v_0)` pointwise -/
def IsPk (χ : Bicolouring cs) (N : ℕ) (p : Set W × (Fin (N + 1) → W)) : Prop :=
  (List.ofFn p.2).prod = cEl χ ∧ ∑ i, ell cs (p.2 i) = Fintype.card B ∧
    ∃ g : W, p.1 = {x | ∃ u : W, (∀ y : B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs (p.2 0) y = y → F16.CoxeterSystem.geometricRepresentation cs u y = y) ∧ x = g * u}

/-- the rotation `κ(C; v_0, …, v_N) = (C b⁻¹; b v_0 b⁻¹, b, v_1, …, v_(N-1))`, `b = c v_N c⁻¹` -/
noncomputable def kap (χ : Bicolouring cs) (N : ℕ) (p : Set W × (Fin (N + 1) → W)) : Set W × (Fin (N + 1) → W) :=
  let b := cEl χ * p.2 (Fin.last N) * (cEl χ)⁻¹
  ((fun x => x * b⁻¹) '' p.1, fun i => if (i : ℕ) = 0 then b * p.2 0 * b⁻¹ else if (i : ℕ) = 1 then b else p.2 ⟨i - 1, by omega⟩)

/-- the action of `δ` by the conjugation `φ` of all entries -/
def dpk {G : Type} (φ : G → G) {N : ℕ} (p : Set G × (Fin (N + 1) → G)) : Set G × (Fin (N + 1) → G) := (φ '' p.1, fun i => φ (p.2 i))

/-- `δ` permutes the simple roots, `δ α_i = α_(δ i)`, is an isometry of `V` and keeps the classes `I_0`, `I_1` (`δ` on `V` is `Finsupp.mapDomain δ`). It commutes with each `c_t` and with `γ`. Conjugation by `δ` is an automorphism `φ` of `W`,
and for `N ≥ 1` the map `δ(C; v_0, …, v_N) = (δ C δ⁻¹; δ v_0 δ⁻¹, …, δ v_N δ⁻¹)` maps `Park_c(N)` one-to-one onto itself and commutes with `κ`. -/
def DELPARK : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (δ : Equiv.Perm B),
    (∀ i j, ip M (simpleRoot (δ i)) (simpleRoot (δ j)) = ip M (simpleRoot i) (simpleRoot j)) → (∀ i, χ.colour (δ i) = χ.colour i) →
    let D : (B →₀ ℝ) → (B →₀ ℝ) := Finsupp.mapDomain δ
    (∀ i, D (simpleRoot i) = simpleRoot (δ i)) ∧
    (∀ e v, D (F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) v) = F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) (D v)) ∧
    (∀ v, D (F16.CoxeterSystem.geometricRepresentation cs (gam χ) v) = F16.CoxeterSystem.geometricRepresentation cs (gam χ) (D v)) ∧
    ∃! φ : W ≃* W, (∀ w v, F16.CoxeterSystem.geometricRepresentation cs (φ w) (D v) = D (F16.CoxeterSystem.geometricRepresentation cs w v)) ∧
      ∀ N : ℕ, 1 ≤ N → Set.BijOn (dpk φ) {p | IsPk χ N p} {p | IsPk χ N p} ∧ (∀ p, IsPk χ N p → dpk φ (kap χ N p) = kap χ N (dpk φ p))
end Prk

end SE12

section SE13
section Lnk
open F1 F16 F18 ROTCM ROTHOM ROTLINKS FANGAPB
open scoped TensorProduct
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-- Theorem 7.16. `j ∈ ℤ`, `u ∈ W`, `T = R^j ∘ u`, `K = Orb_T(CPF(W))`, `s = dim ker(θ - 1)`, `A` a face of `K` with `m` atoms, `τ` the union of these atoms.
`(pres, Φ)` is a splitting of the link of `τ` as in Lemma 7.10; one exists. `W_k`, `V_k`, `h_k`, `X_k`, `π`, `r_k` and `δ_k = dl …` are as in Theorem 7.11, and `R` is the printed `Q`, a set with exactly one element of each cycle of `π`.
For each `k` the reduced homology of `Orb_(T^(r_k))(X_k)` is free of rank `(h_k + 1)^(δ_k)` in the degree `δ_k - 1` and `0` in all other degrees; so each number `n_k` of Theorem 7.11 (2) is `(h_k + 1)^(δ_k)`.
The complex `lk_K(A)` is pure of dimension `s - m - 1` and Cohen-Macaulay over `ℤ`; `H~_(s-m-1)(lk_K(A); ℤ)` is free of rank `∏_(k ∈ R) (h_k + 1)^(δ_k)`, and the other reduced homology groups are `0`.

Source. The fan paper, Theorem 9.7, with the splitting of links on which it depends.

Hand proof. Let K be the orbit complex of T = R^j o u and A a face of K with m atoms; let F be the union of A, a face of CPF(W). The link of F in CPF(W) is the join of the complexes X_1, ..., X_r of the irreducible components of a parabolic subgroup W_F, and T acts on this join: it maps X_k to X_(pi(k)), where u W_k u^(-1) = W_(pi(k)).
So the link of A in K is the orbit complex of T on the join. For an orbit of pi of length r_k an invariant face is determined by its part in X_k, which is a face that T^(r_k) keeps. So the link of A in K is the join over a set Q of representatives of the orbit complexes of T^(r_k) on X_k.
Each factor is of the kind of Theorem 8.1 for the component W_k. It is pure of dimension delta_k - 1 and Cohen-Macaulay, and its reduced Euler number is -(-h_k - 1)^(delta_k), so the rank n_k of its top homology is (h_k + 1)^(delta_k). The rank determines n_k, so any number with the property of n_k is this
one. The homology of a join of Cohen-Macaulay complexes is concentrated in the top degree and its rank is the product of the ranks. The dimensions give m + sum of delta_k = s.

Fidelity. The splitting is given by data `pres`, `Phi`, whose existence is the first clause; the rest is proved for all such data and for every permutation pi and every set Q of representatives. The dimension s - m - 1 and the vanishing of the other groups, which the print has in an
earlier theorem, are part of the statement. The last sentence of the theorem, for j = 0, is not a separate clause. -/
def ALLLINKS : Prop :=
  ∀ (Q : CoxFactor) (j : ℤ) (u : Q.G) (A : Finset (AtomOf (CPFVtx Q.B))), A ∈ KZ Q (j, u) →
    (∃ (pres : ParaPres Q.B Q.G) (Φ : PVtx pres → CPFVtx Q.B), LinkSplit Q (A.biUnion AtomOf.val) pres Φ) ∧
    ∀ (pres : ParaPres Q.B Q.G) (Φ : PVtx pres → CPFVtx Q.B), LinkSplit Q (A.biUnion AtomOf.val) pres Φ → ∀ s : ℕ, s = Module.finrank ℂ (LinearMap.ker (thZ Q.chi (j, u) - 1)) →
      (∃ π : Equiv.Perm (Fin pres.r), ∀ k, (Wc Q pres k).map (MulAut.conj u).toMonoidHom = Wc Q pres (π k)) ∧
      ∀ π : Equiv.Perm (Fin pres.r), (∀ k, (Wc Q pres k).map (MulAut.conj u).toMonoidHom = Wc Q pres (π k)) →
        (∃ R, IsReps π R) ∧
        (∀ k, Top (orbitC (lkPart Q (A.biUnion AtomOf.val) pres k) ((rowZ Q.chi (j, u))^[Function.minimalPeriod π k])) ((dl Q pres (j, u) (Function.minimalPeriod π k) k : ℤ) - 1)
          (((pres.Q k).chi.order + 1) ^ dl Q pres (j, u) (Function.minimalPeriod π k) k)) ∧
        (∀ k n, Top (orbitC (lkPart Q (A.biUnion AtomOf.val) pres k) ((rowZ Q.chi (j, u))^[Function.minimalPeriod π k])) ((dl Q pres (j, u) (Function.minimalPeriod π k) k : ℤ) - 1) n →
          n = ((pres.Q k).chi.order + 1) ^ dl Q pres (j, u) (Function.minimalPeriod π k) k) ∧
        ∀ R : Finset (Fin pres.r), IsReps π R →
          A.card + ∑ k ∈ R, dl Q pres (j, u) (Function.minimalPeriod π k) k = s ∧
          Top (link (KZ Q (j, u)) A) ((s : ℤ) - A.card - 1) (∏ k ∈ R, ((pres.Q k).chi.order + 1) ^ dl Q pres (j, u) (Function.minimalPeriod π k) k)
end Lnk

end SE13

section SE14
section Lin
open F1 F16 F18 F74 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSRED REM8
attribute [local instance] FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

/-- the vector `ρ_ν(v)` of the vertex `v` in the copy `ν`; `V ⊗ ℂ` is written as the pairs of real and imaginary parts -/
noncomputable def rhoC {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (a : Cop Bool (FussVtx B)) : (B →₀ ℝ) × (B →₀ ℝ) := ray χ m a.cp a.vx

/-- the set of the cones of the fan `Φ` -/
def conesF {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (Φ : Finset (Finset (Cop Bool (FussVtx B)))) : Set (Set ((B →₀ ℝ) × (B →₀ ℝ))) :=
  {c | ∃ s ∈ Φ, c = coneOf (rhoC χ m) s}

/-- `n = 2`, `m ≥ 1`. `Φ` is the fan of Theorem 9.4: complete and simplicial, its rays are those of the vectors `ρ_ν(v)`, and the vectors of a set `A` in one copy span a cone if and only if `A` is a face.
`R'` and `S'` are automorphisms of `CPF^(m)(W)` that commute with `W` and act on the labels as the two maps of [JosuatVerges2026, Section 3]; `R⁻¹` and `R^(-m) S₁` are such a pair, for the maps `R`, `S₁` of Section 9.2.
For each map `F` of the group generated by `R'`, `S'` and the action of `W`, and for each copy `ν`, there is an invertible linear map `L` of `V ⊗ ℂ` with `L(ρ_ν(v)) = ρ_ν(F(v))` for all vertices `v`, and `L` permutes the cones of `Φ`. -/
def LINMAPS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → Fintype.card B = 2 → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    ∃ Φ : Finset (Finset (Cop Bool (FussVtx B))), IsCompleteFan ⊤ (rhoC χ m) Φ ∧ (∀ a, {a} ∈ Φ ↔ a.vx ∈ verts (cpfL cs χ m)) ∧
      (∀ (ν : Bool) (A : Finset (FussVtx B)), A ⊆ verts (cpfL cs χ m) → (coneOf (rhoC χ m) (A.image (Cop.mk ν)) ∈ conesF χ m Φ ↔ A ∈ cpfL cs χ m)) ∧
      (∃ R' S' : Equiv.Perm {v // v ∈ verts (cpfL cs χ m)}, IsAutV (cpfL cs χ m) R' ∧ IsAutV (cpfL cs χ m) S' ∧ ComW cs _ R' ∧ ComW cs _ S' ∧
        (∀ v, fLab (R' v).1 = fLab (fuR χ m v.1)) ∧ (∀ v, fLab (S' v).1 = fLab (fuS χ m v.1)) ∧
        ∀ R S₁ : Equiv.Perm {v // v ∈ verts (cpfL cs χ m)}, IsRr χ m R → (∀ v, cj (ray χ m false v.1) = ray χ m false (S₁ v).1) → R' = R⁻¹ ∧ S' = (R ^ m)⁻¹ * S₁) ∧
      ∀ R' S' : Equiv.Perm {v // v ∈ verts (cpfL cs χ m)}, IsAutV (cpfL cs χ m) R' → IsAutV (cpfL cs χ m) S' → ComW cs _ R' → ComW cs _ S' →
        (∀ v, fLab (R' v).1 = fLab (fuR χ m v.1)) → (∀ v, fLab (S' v).1 = fLab (fuS χ m v.1)) →
        ∀ F ∈ Subgroup.closure ({R', S'} ∪ {T | ∃ w : W, ∀ v, (T v).1 = fuAct cs w v.1}), ∀ ν : Bool,
          ∃ L : ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)), (∀ v, L (ray χ m ν v.1) = ray χ m ν (F v).1) ∧ (fun c => L '' c) '' conesF χ m Φ = conesF χ m Φ
end Lin

end SE14

section SE15
section Pth

/-- the adjacency matrix of a path with `n` nodes -/
def pathM (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if (j : ℕ) = i + 1 ∨ (j : ℕ) + 1 = i then 1 else 0

/-- `2 cos(π/(h + 1))` is the largest eigenvalue of the adjacency matrix of a path with `h` nodes, `h ≥ 1`. -/
def PATHEV : Prop :=
  ∀ h : ℕ, 1 ≤ h → Module.End.HasEigenvalue (Matrix.toLin' (pathM h)) (2 * Real.cos (Real.pi / ((h : ℝ) + 1))) ∧
    ∀ r : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (pathM h)) r → r ≤ 2 * Real.cos (Real.pi / ((h : ℝ) + 1))
end Pth

end SE15

/-- all clauses. -/
def UNIT_FCJOINE : Prop :=
  CHAR ∧ KAPPA ∧ CUTS ∧ QUOTK ∧ CUTOPS ∧ PATHEV ∧ LABEL ∧ STARK ∧ PAIRP ∧ LAMTWO ∧ EXCHP ∧ TAUC ∧ UVDET ∧ UVATWO ∧ WEDGE ∧ BOTHROT ∧ BALANCED ∧ SRCMAPS ∧ LINKSPH ∧ COMPR ∧ SMALLS ∧ LABTWF ∧ TABLEFT ∧ TABRIGHT ∧ FUSSHOM ∧ FUSSTWO ∧ RANKTWO ∧ REALSH ∧ POSN ∧ SIGNCNT ∧ DELPARK ∧ ALLLINKS ∧ LINMAPS

end FCJOINE

namespace FCJOINE

section PE1
open F1 F16 F74 FANCHAR FANELEM Polynomial
open HXT41 (levIdx)

theorem mo_iff {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a a' G) {T : Module.End ℝ (CutSum χ a a' G)} (hT : IsShift χ a a' G T) :
    ∃ (e : Quo χ a a' G T ≃ₗ[ℝ] cutSeq χ a a' G) (U D : Module.End ℝ (cutSeq χ a a' G)), IsUp χ a a' G U ∧ IsDn χ a a' G D ∧
      ∀ X : Module.End ℝ (Quo χ a a' G T), IsMo χ a a' G T X ↔ X = e.symm.conj (U + D) := by
  obtain ⟨-, ⟨hfin, ⟨U, hU, -⟩, ⟨D, hD, -⟩⟩, -⟩ := ((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a a' ha ha').2 G hG
  obtain ⟨-, -, hQ⟩ := FANELEM.unitProof_FANELEM.2.2.2.1 B W M cs hM χ a a' ha ha' G hG
  obtain ⟨-, e, he, heU, heD⟩ := hQ T hT
  refine ⟨e, U, D, hU, hD, ?_⟩
  have pU : ∀ (s : ℤ) (w : cut χ a a' G s), ∃ u : cut χ a a' G (s + 1), IsPrj χ a a' G (s + 1) w u := fun s w => by
    refine ⟨⟨(U (e (cl χ a a' G T s w))).1 (s + 1), (U (e (cl χ a a' G T s w))).2.1 _⟩, (U (e (cl χ a a' G T s w))).2.1 _, ?_⟩
    have := hU (e (cl χ a a' G T s w)) (s + 1)
    rwa [show s + 1 - 1 = s by ring, (he s w).1] at this
  have pD : ∀ (s : ℤ) (w : cut χ a a' G s), ∃ u : cut χ a a' G (s - 1), IsPrj χ a a' G (s - 1) w u := fun s w => by
    refine ⟨⟨(D (e (cl χ a a' G T s w))).1 (s - 1), (D (e (cl χ a a' G T s w))).2.1 _⟩, (D (e (cl χ a a' G T s w))).2.1 _, ?_⟩
    have := hD (e (cl χ a a' G T s w)) (s - 1)
    rwa [show s - 1 + 1 = s by ring, (he s w).1] at this
  have h0 : IsMo χ a a' G T (e.symm.conj (U + D)) := fun s w u v hu hv => by
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, LinearMap.add_apply, heU U hU s w u hu.2, heD D hD s w v hv.2, ← map_add, LinearEquiv.symm_apply_apply]
  refine fun X => ⟨fun hX => ?_, fun h => h ▸ h0⟩
  refine Submodule.linearMap_qext _ (DirectSum.linearMap_ext ℝ fun s => LinearMap.ext fun w => ?_)
  obtain ⟨u, hu⟩ := pU s w
  obtain ⟨v, hv⟩ := pD s w
  exact (hX s w u v hu hv).trans (h0 s w u v hu hv).symm

theorem char_proof : CHAR := by
  intro B W _ _ M _ _ cs hM χ a a' ha ha'
  refine ⟨((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a a' ha ha').1, fun G hG => ?_⟩
  have hd := (CLOCKCOEF.unitProof_CLOCKCOEF B W M cs hM χ a a' ha ha' G hG).1
  refine ⟨hd, (FANELEM.unitProof_FANELEM.2.2.2.1 B W M cs hM χ a a' ha ha' G hG).2.1, fun T hT => ?_⟩
  obtain ⟨-, ⟨hfin, -, -⟩, hm⟩ := ((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a a' ha ha').2 G hG
  obtain ⟨e, U, D, hU, hD, hX⟩ := mo_iff cs hM χ ha ha' hG hT
  obtain ⟨hdet, heig⟩ := hm U D hU hD
  have hf : Module.Finite ℝ (Quo χ a a' G T) := Module.Finite.equiv e.symm
  refine ⟨hf, ⟨_, (hX _).2 rfl, fun X h => (hX X).1 h⟩, fun X h => ?_⟩
  have hc : X.charpoly = (U + D).charpoly := by rw [(hX X).1 h]; exact LinearEquiv.charpoly_conj _ _
  have hev : ∀ m : ℝ, LinearMap.det (m • (1 : Module.End ℝ (Quo χ a a' G T)) - X) = X.charpoly.eval m := fun m => by
    rw [LinearMap.eval_charpoly]; rfl
  have h1 : ∀ m : ℝ, (brM χ a a' G m).det = G.det * LinearMap.det (m • (1 : Module.End ℝ (Quo χ a a' G T)) - X) := fun m => by
    rw [hdet, hev, hc, LinearMap.eval_charpoly]; rfl
  have h3 : ∀ θ : ℝ, Real.sin θ ≠ 0 → (Matrix.of fun i j => Real.sin (θ * (Eab χ a a' i j : ℝ)) / Real.sin θ * G i j : Matrix B B ℝ) = brM χ a a' G (2 * Real.cos θ) := fun θ h => by
    ext i j
    rw [Matrix.of_apply, brM, Matrix.of_apply, REM8.unitProof_REM8.2.2.2.2.2.1.2 θ h, mul_comm θ]
  refine ⟨?_, h1, fun θ h => ⟨by rw [h3 θ h, h1], ?_⟩, fun z hz => ?_⟩
  · refine Polynomial.funext fun m => ?_
    rw [eval_mul, eval_C, ← hev, ← h1, ← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [RingHom.mapMatrix_apply, brM]
  · have h4 : (Matrix.of fun i j => Real.sin (θ * (Eab χ a a' i j : ℝ)) * G i j : Matrix B B ℝ) = Real.sin θ • brM χ a a' G (2 * Real.cos θ) := by
      rw [← h3 θ h]; ext i j; simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; field_simp
    rw [h4, Matrix.det_smul, h1]; ring
  · refine heig z ?_
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, LinearMap.charpoly_baseChange] at hz ⊢
    rwa [← hc]

end PE1

section PE2
open F1 F16 F74 FANCHAR FANELEM FANCUTS FANCONE FANPLACE Polynomial Module
open HXT41 (levIdx)
open FANWEIGHT (Wt)

theorem quotk_proof : QUOTK :=
  ⟨fun B W _ _ M _ _ cs hM χ a a' ha ha' G hG => ⟨(FANELEM.unitProof_FANELEM.2.2.2.1 B W M cs hM χ a a' ha ha' G hG).2.1, fun T hT =>
    ((FANELEM.unitProof_FANELEM.2.2.2.1 B W M cs hM χ a a' ha ha' G hG).2.2 T hT).1⟩, REM8.unitProof_REM8.2.2.2.2.2.1⟩

theorem kappa_proof : KAPPA := by
  intro B W _ _ M _ _ cs hM χ
  refine ⟨(CLSTAB.list_of_face cs χ (f := ∅) (by unfold gammaC; classical simp)).imp fun _ h => h.1, fun a ha => ?_⟩
  obtain ⟨-, -, k, hk, hlk, hP⟩ := FCJOINA.unitProof_FCJOINA.2.2.2.2.1 B W M cs hM χ a ha
  refine ⟨k, hk, hlk, ?_⟩
  suffices H : _ by
    refine ⟨?_, H⟩
    obtain ⟨⟨G, hG, -⟩, h⟩ := char_proof B W M cs hM χ a k ha hlk
    obtain ⟨-, ⟨T, hT, -⟩, h⟩ := h G hG
    obtain ⟨-, ⟨X, hX, -⟩, -⟩ := h T hT
    obtain ⟨hf', h'⟩ := H G hG T hT
    exact ⟨G, T, X, hG, hT, hX, (h' X hX).2.2.2⟩
  intro G hG T hT
  obtain ⟨hd, -, h⟩ := (char_proof B W M cs hM χ a k ha hlk).2 G hG
  obtain ⟨hf, -, h⟩ := h T hT
  refine ⟨hf, fun X hX => ?_⟩
  obtain ⟨-, h1, -, h3⟩ := h X hX
  have e : X.charpoly = Chebyshev.S ℝ (χ.order : ℤ) ^ Fintype.card B := by
    refine (hP _).1 fun G' hG' U D hU hD m => ?_
    obtain rfl := ((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a k ha hlk).1.unique hG hG'
    have h4 := ((((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a k ha hlk).2 G hG).2.2 U D hU hD).1 m
    rw [h1 m] at h4
    rw [← mul_left_cancel₀ hd h4, LinearMap.eval_charpoly]; rfl
  have hh : (0 : ℝ) < (χ.order : ℝ) + 1 := by positivity
  have hr : X.charpoly.IsRoot (2 * Real.cos (Real.pi / ((χ.order : ℝ) + 1))) := by
    have hn : Fintype.card B ≠ 0 := by have := hM.1; exact Fintype.card_ne_zero
    have h2 : 2 ≤ χ.order := SGINST.two_le_order cs χ hM
    have h2' : (2 : ℝ) ≤ χ.order := by exact_mod_cast h2
    have hs : Real.sin (Real.pi / ((χ.order : ℝ) + 1)) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hh) (div_lt_self Real.pi_pos (by linarith))).ne'
    rw [e, IsRoot.def, eval_pow, pow_eq_zero_iff hn]
    have := REM8.unitProof_REM8.2.2.2.2.2.1.2 _ hs ((χ.order : ℤ) + 1)
    rw [add_sub_cancel_right] at this
    rw [this]; push_cast
    rw [mul_div_cancel₀ _ hh.ne', Real.sin_pi, zero_div]
  refine ⟨by rw [add_sub_cancel_right]; exact e, hr, fun r hr' => ?_, (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).2 hr⟩
  have := h3 (r : ℂ) (by rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, LinearMap.charpoly_baseChange]; exact Polynomial.IsRoot.map (f := algebraMap ℝ ℂ) hr')
  rw [Complex.norm_real] at this
  exact (le_abs_self _).trans this

section Aux
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

theorem sp_iSup {ι H : Type} [AddCommGroup H] [Module ℝ H] (b : ι → H) (τ : ι → ℤ) (S : Set ℤ) :
    Submodule.span ℝ (b '' {p | τ p ∈ S}) = ⨆ t ∈ S, Submodule.span ℝ (b '' {p | τ p ∈ ({t} : Set ℤ)}) := by
  rw [← Submodule.span_iUnion₂, ← Set.image_iUnion₂]
  congr 2; ext p; simp

theorem sp_internal {ι H : Type} [AddCommGroup H] [Module ℝ H] (b : Basis ι ℝ H) (τ : ι → ℤ) :
    DirectSum.IsInternal (fun t : ℤ => Submodule.span ℝ (b '' {p | τ p ∈ ({t} : Set ℤ)})) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · intro t
    have h := sp_iSup b τ {t' | t' ≠ t}
    simp only [Set.mem_setOf_eq] at h
    rw [← h]
    exact b.linearIndependent.disjoint_span_image (Set.disjoint_left.2 fun p h1 h2 => h2 h1)
  · have h := sp_iSup b τ Set.univ
    simp only [Set.mem_univ, iSup_pos, Set.setOf_true, Set.image_univ, b.span_eq] at h
    exact h.symm
end Aux

theorem cuts_proof : CUTS := by
  intro B W _ _ M _ _ cs hM χ a a' ha ha' G hG
  obtain ⟨bA, bB, S⟩ := FANCUTS.setup cs χ hM ha ha' hG
  have eAb : (eA : B × ℤ → HH B) = bA := funext fun p => (S.hA p).symm
  have eBb : eB χ a a' G = bB := funext fun p => (S.hB p).symm
  have hd := S.hd
  have iA : ∀ S' : Set ℤ, spA χ a S' = ⨆ t ∈ S', spA χ a {t} := fun S' => sp_iSup _ (fun p : B × ℤ => time χ (a p.1) p.2) S'
  have iB : ∀ S' : Set ℤ, spB χ a a' G S' = ⨆ t ∈ S', spB χ a a' G {t} := fun S' => sp_iSup _ (fun p : B × ℤ => time χ (a' p.1) p.2) S'
  refine ⟨⟨?_, ?_⟩, ⟨iA, iB⟩, ⟨fun T w hw => ?_, fun t w hw => ?_⟩, ?_⟩
  · have := sp_internal bA (fun p : B × ℤ => time χ (a p.1) p.2)
    rw [← eAb] at this; exact this
  · have := sp_internal bB (fun p : B × ℤ => time χ (a' p.1) p.2)
    rw [← eBb] at this; exact this
  · rw [S.spa]; rw [S.spb] at hw
    exact hw.trans fun q hq => (hd.BA q).mono fun t ht => by
      rw [Set.mem_singleton_iff] at hq; rw [hq] at ht; exact ⟨ht.2, ht.1⟩
  · rw [S.spb]; rw [S.spa] at hw
    exact hw.trans fun q hq => (hd.AB q).mono fun t ht => by
      rw [Set.mem_singleton_iff] at hq; rw [hq] at ht; exact ht
  refine ⟨fun S' => tr bA (tm (fun i => (levIdx χ (a i) : ℤ)) ((χ.order : ℤ) + 2)) (fun t => t ∈ S'), fun S' => tr bB (tm (fun j => (levIdx χ (a' j) : ℤ)) ((χ.order : ℤ) + 2)) (fun t => t ∈ S'),
    fun S' => ⟨fun z hz => tr_eq_self ((S.spa _ _).1 hz), fun z hz => tr_eq_zero ((S.spa _ _).1 hz)⟩,
    fun S' => ⟨fun z hz => tr_eq_self ((S.spb _ _).1 hz), fun z hz => tr_eq_zero ((S.spb _ _).1 hz)⟩, ?_⟩
  set pA := fun S' : Set ℤ => tr bA (tm (fun i => (levIdx χ (a i) : ℤ)) ((χ.order : ℤ) + 2)) (fun t => t ∈ S') with hpA
  set pB := fun S' : Set ℤ => tr bB (tm (fun j => (levIdx χ (a' j) : ℤ)) ((χ.order : ℤ) + 2)) (fun t => t ∈ S') with hpB
  have mA : ∀ S' z, pA S' z ∈ spA χ a S' := fun S' z => (S.spa _ _).2 (sup_tr _ _ _ _)
  have mB : ∀ S' z, pB S' z ∈ spB χ a a' G S' := fun S' z => (S.spb _ _).2 (sup_tr _ _ _ _)
  have cA : ∀ s z, z - pA (Set.Iio s) z ∈ spA χ a (Set.Ici s) := fun s z => by
    have := tr_true bA (tm (fun i => (levIdx χ (a i) : ℤ)) ((χ.order : ℤ) + 2)) (S := fun t => t ∈ Set.Iio s) z
    rw [sub_eq_iff_eq_add'.2 this]
    exact (S.spa _ _).2 ((sup_tr _ _ _ _).mono fun t ht => Set.mem_Ici.2 (not_lt.1 fun h => ht (Set.mem_Iio.2 h)))
  have cB : ∀ s z, z - pB (Set.Ici s) z ∈ spB χ a a' G (Set.Iio s) := fun s z => by
    have := tr_true bB (tm (fun j => (levIdx χ (a' j) : ℤ)) ((χ.order : ℤ) + 2)) (S := fun t => t ∈ Set.Ici s) z
    rw [sub_eq_iff_eq_add'.2 this]
    exact (S.spb _ _).2 ((sup_tr _ _ _ _).mono fun t ht => Set.mem_Iio.2 (not_le.1 fun h => ht (Set.mem_Ici.2 h)))
  have lBA : ∀ s, spB χ a a' G (Set.Iio s) ≤ spA χ a (Set.Iio s) := fun s w hw => (S.spa _ _).2 (B_lt hd ((S.spb _ _).1 hw))
  have lAB : ∀ s, spA χ a (Set.Ici s) ≤ spB χ a a' G (Set.Ici s) := fun s w hw => (S.spb _ _).2 (A_ge hd ((S.spa _ _).1 hw))
  have dA : ∀ s z, z ∈ spA χ a (Set.Iio s) → z ∈ spA χ a (Set.Ici s) → z = 0 := fun s z h1 h2 =>
    Sup.disj ((S.spa _ _).1 h1) (((S.spa _ _).1 h2).mono fun t ht h => absurd (Set.mem_Iio.1 h) (not_lt.2 (Set.mem_Ici.1 ht)))
  have dB : ∀ s z, z ∈ spB χ a a' G (Set.Iio s) → z ∈ spB χ a a' G (Set.Ici s) → z = 0 := fun s z h1 h2 =>
    Sup.disj ((S.spb _ _).1 h1) (((S.spb _ _).1 h2).mono fun t ht h => absurd (Set.mem_Iio.1 h) (not_lt.2 (Set.mem_Ici.1 ht)))
  have uq : ∀ s d, d ∈ cut χ a a' G s → d ∈ spB χ a a' G (Set.Iio s) ⊔ spA χ a (Set.Ici s) → d = 0 := fun s d h1 h2 => by
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 h2
    have hy0 : y = 0 := dA s y (by have := sub_mem h1.1 (lBA s hx); rwa [add_sub_cancel_left] at this) hy
    subst hy0; rw [add_zero] at h1 ⊢
    exact dB s x hx h1.2
  have pj1 : ∀ s z, IsPrj χ a a' G s z (pA (Set.Iio s) (pB (Set.Ici s) z)) := fun s z => by
    refine ⟨⟨mA _ _, ?_⟩, ?_⟩
    · have := sub_mem (mB (Set.Ici s) z) (lAB s (cA s (pB (Set.Ici s) z)))
      rwa [sub_sub_cancel] at this
    · rw [← sub_add_sub_cancel z (pB (Set.Ici s) z)]
      exact Submodule.add_mem_sup (cB s z) (cA s _)
  have pj2 : ∀ s z, IsPrj χ a a' G s z (pB (Set.Ici s) (pA (Set.Iio s) z)) := fun s z => by
    refine ⟨⟨?_, mB _ _⟩, ?_⟩
    · have := sub_mem (mA (Set.Iio s) z) (lBA s (cB s (pA (Set.Iio s) z)))
      rwa [sub_sub_cancel] at this
    · rw [show z - pB (Set.Ici s) (pA (Set.Iio s) z) = (pA (Set.Iio s) z - pB (Set.Ici s) (pA (Set.Iio s) z)) + (z - pA (Set.Iio s) z) by abel]
      exact Submodule.add_mem_sup (cB s _) (cA s _)
  have pju : ∀ s z u v, IsPrj χ a a' G s z u → IsPrj χ a a' G s z v → u = v := fun s z u v hu hv => by
    refine sub_eq_zero.1 (uq s _ (sub_mem hu.1 hv.1) ?_)
    have := sub_mem hv.2 hu.2
    rwa [sub_sub_sub_cancel_left] at this
  have pU : ∀ s, ∀ w ∈ cut χ a a' G s, ∀ s', s ≤ s' → IsPrj χ a a' G s' w (pB (Set.Ici s') w) := fun s w hw s' h => by
    refine ⟨⟨?_, mB _ _⟩, Submodule.mem_sup_left (cB s' w)⟩
    have h1 : w ∈ spA χ a (Set.Iio s') := (S.spa _ _).2 (((S.spa _ _).1 hw.1).mono fun t ht => lt_of_lt_of_le ht h)
    have := sub_mem h1 (lBA s' (cB s' w))
    rwa [sub_sub_cancel] at this
  have pD : ∀ s, ∀ w ∈ cut χ a a' G s, ∀ s', s' ≤ s → IsPrj χ a a' G s' w (pA (Set.Iio s') w) := fun s w hw s' h => by
    refine ⟨⟨mA _ _, ?_⟩, Submodule.mem_sup_right (cA s' w)⟩
    have h1 : w ∈ spB χ a a' G (Set.Ici s') := (S.spb _ _).2 (((S.spb _ _).1 hw.2).mono fun t ht => le_trans h ht)
    have := sub_mem h1 (lAB s' (cA s' w))
    rwa [sub_sub_cancel] at this
  have hQ := (FANELEM.unitProof_FANELEM.2.2.2.1 B W M cs hM χ a a' ha ha' G hG).1
  have sh1 : ∀ s z, z ∈ spB χ a a' G (Set.Iio s) ⊔ spA χ a (Set.Ici s) → ∀ s', s' = s + ((χ.order : ℤ) + 2) → shft B z ∈ spB χ a a' G (Set.Iio s') ⊔ spA χ a (Set.Ici s') := by
    rintro s z hz s' rfl
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hz
    rw [map_add]
    exact Submodule.add_mem_sup ((S.spb _ _).2 (sup_sh hd.shB ((S.spb _ _).1 hx) fun t ht => by simp only [Set.mem_Iio] at ht ⊢; linarith))
      ((S.spa _ _).2 (sup_sh hd.shA ((S.spa _ _).1 hy) fun t ht => by simp only [Set.mem_Ici] at ht ⊢; linarith))
  have sh2 : ∀ s w u, IsPrj χ a a' G s w u → ∀ s', s' = s + ((χ.order : ℤ) + 2) → IsPrj χ a a' G s' (shft B w) (shft B u) := by
    rintro s w u h s' rfl
    refine ⟨by rw [← hQ]; exact Submodule.mem_map_of_mem h.1, ?_⟩
    rw [← map_sub]; exact sh1 s _ h.2 _ rfl
  refine fun s => ⟨rfl, ⟨lBA s, lAB s⟩, ⟨le_antisymm (sup_le (lBA s) fun w hw => hw.1) fun w hw => ?_, ?_⟩, fun z => ?_, fun z u => ⟨fun h => pju s z _ _ h (pj1 s z), fun h => h ▸ pj1 s z⟩,
    LinearMap.ext fun z => pju s z _ _ (pj1 s z) (pj2 s z), fun w hw => ?_, FANELEM.unitProof_FANELEM.2.2.1 B W M cs hM χ a a' ha ha' G hG s, fun w hw w' hw' e => ?_, fun w hw => ⟨fun u => ?_, fun u => ?_, fun u h0 hu => ?_, fun u h0 hu => ?_,
      fun u hu => sh2 _ _ _ hu _ (by ring), fun u hu => sh2 _ _ _ hu _ (by ring)⟩, hQ s⟩
  · rw [← sub_add_cancel w (pB (Set.Ici s) w)]
    refine Submodule.add_mem_sup (cB s w) ⟨?_, mB _ _⟩
    have := sub_mem hw (lBA s (cB s w))
    rwa [sub_sub_cancel] at this
  · exact Submodule.disjoint_def.2 fun x h1 h2 => dB s x h1 h2.2
  · obtain ⟨h1, h2⟩ := pj1 s z
    obtain ⟨x, hx, y, hy, e⟩ := Submodule.mem_sup.1 h2
    refine ⟨(x, _, y), ⟨hx, h1, hy, by dsimp only; rw [add_right_comm, e, sub_add_cancel]⟩, ?_⟩
    rintro ⟨x', u, y'⟩ ⟨hx', hu, hy', e'⟩
    dsimp only at hx' hu hy' e'
    have hu' : IsPrj χ a a' G s z u := ⟨hu, by rw [e', add_right_comm, add_sub_cancel_right]; exact Submodule.add_mem_sup hx' hy'⟩
    obtain rfl := pju s z _ _ hu' (pj1 s z)
    have h3 : x + y = x' + y' := by rw [e]; nth_rw 1 [e']; abel
    have h4 : x' - x = y - y' := by rw [sub_eq_sub_iff_add_eq_add, ← h3, add_comm]
    have h5 : x' - x = 0 := dA s _ (sub_mem (lBA s hx') (lBA s hx)) (h4 ▸ sub_mem hy hy')
    have h6 : x' = x := sub_eq_zero.1 h5
    subst h6
    rw [add_left_cancel h3]
  · refine (S.spa _ _).2 fun p hp => ?_
    have h1 := (S.spa _ _).1 hw.1 p hp
    have h2 := B_ge hd ((S.spb _ _).1 hw.2) p hp
    simp only [Set.mem_Iio] at h1
    exact ⟨h2, by linarith⟩
  · refine sub_eq_zero.1 ((FANCUTS.unitProof_FANCUTS.1 B W M cs hM χ a a' ha ha' G hG).2 s _ (sub_mem hw hw') ?_)
    rw [map_sub, e, sub_self]
  · have h1 := pU s w hw (s + 1) (by linarith)
    have h2 : pB (Set.Ici (s + 1)) w = w - pB {s} w := by
      rw [eq_sub_iff_add_eq']
      refine (tr_split bB _ (S := fun t => t ∈ Set.Ici s) w (fun t => ?_) fun t ht => ?_).symm.trans (tr_eq_self ((S.spb _ _).1 hw.2))
      · simp only [Set.mem_Ici, Set.mem_singleton_iff]; constructor
        · intro h; rcases eq_or_lt_of_le h with h | h
          · exact Or.inl h.symm
          · exact Or.inr h
        · rintro (h | h) <;> linarith
      · simp only [Set.mem_Ici, Set.mem_singleton_iff] at ht ⊢; linarith
    rw [← h2]; exact ⟨fun h => pju _ _ _ _ h h1, fun h => h ▸ h1⟩
  · have h1 := pD s w hw (s - 1) (by linarith)
    have h2 : pA (Set.Iio (s - 1)) w = w - pA {s - 1} w := by
      rw [eq_sub_iff_add_eq]
      refine (tr_split bA _ (S := fun t => t ∈ Set.Iio s) w (fun t => ?_) fun t ht => ?_).symm.trans (tr_eq_self ((S.spa _ _).1 hw.1))
      · simp only [Set.mem_Iio, Set.mem_singleton_iff]; constructor
        · intro h; rcases eq_or_lt_of_le (Int.le_sub_one_of_lt h) with h | h
          · exact Or.inr h
          · exact Or.inl h
        · rintro (h | h) <;> linarith
      · simp only [Set.mem_Iio, Set.mem_singleton_iff] at ht ⊢; linarith
    rw [← h2]; exact ⟨fun h => pju _ _ _ _ h h1, fun h => h ▸ h1⟩
  · intro k
    suffices h : u k = pB (Set.Ici (s + k)) w ∧ u k ∈ cut χ a a' G (s + k) from h.1
    induction k with
    | zero => rw [h0]; simp only [Nat.cast_zero, add_zero]; exact ⟨(tr_eq_self ((S.spb _ _).1 hw.2)).symm, hw⟩
    | succ k ih =>
      have h1 := pU _ _ ih.2 (s + (k + 1 : ℕ)) (by push_cast; linarith)
      refine ⟨?_, (hu k).1⟩
      rw [pju _ _ _ _ (hu k) h1, ih.1]
      exact tr_tr _ _ (fun t ht => by simp only [Set.mem_Ici] at ht ⊢; push_cast at ht; linarith) _
  · intro k
    suffices h : u k = pA (Set.Iio (s - k)) w ∧ u k ∈ cut χ a a' G (s - k) from h.1
    induction k with
    | zero => rw [h0]; simp only [Nat.cast_zero, sub_zero]; exact ⟨(tr_eq_self ((S.spa _ _).1 hw.1)).symm, hw⟩
    | succ k ih =>
      have h1 := pD _ _ ih.2 (s - (k + 1 : ℕ)) (by push_cast; linarith)
      refine ⟨?_, (hu k).1⟩
      rw [pju _ _ _ _ (hu k) h1, ih.1]
      exact tr_tr _ _ (fun t ht => by simp only [Set.mem_Iio] at ht ⊢; push_cast at ht; linarith) _

theorem up_rho {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a a' G) (s : ℤ) {w : HH B}
    (hw : w ∈ cut χ a a' G s) (u : HH B) : (IsPrj χ a a' G (s + 1) w u → rhoV χ a u = upV χ ω a' s (rhoV χ a w)) ∧
      (IsPrj χ a a' G (s - 1) w u → rhoV χ a u = dnV χ ω a s (rhoV χ a w)) := by
  obtain ⟨-, ⟨T, hT, -⟩, hQ⟩ := FANELEM.unitProof_FANELEM.2.2.2.1 B W M cs hM χ a a' ha ha' G hG
  obtain ⟨-, e, he, heU, heD⟩ := hQ T hT
  obtain ⟨-, ⟨-, ⟨U, hU, -⟩, ⟨D, hD, -⟩⟩, -⟩ := ((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a a' ha ha').2 G hG
  obtain ⟨o1, o2⟩ := FANCUTS.unitProof_FANCUTS.2.1 B W M cs hM χ ω hω a a' ha ha' G hG
  constructor
  · intro h
    have := o1 U hU (e (cl χ a a' G T s ⟨w, hw⟩)) s
    rwa [heU U hU s ⟨w, hw⟩ ⟨u, h.1⟩ h.2, (he _ _).1, (he _ _).1] at this
  · intro h
    have := o2 D hD (e (cl χ a a' G T s ⟨w, hw⟩)) s
    rwa [heD D hD s ⟨w, hw⟩ ⟨u, h.1⟩ h.2, (he _ _).1, (he _ _).1] at this

theorem cutops_proof : CUTOPS := by
  intro B W _ _ M _ _ cs hM χ ω hω a a' ha ha' G hG s
  have inj := (FANCUTS.unitProof_FANCUTS.1 B W M cs hM χ a a' ha ha' G hG).2
  have inj' : ∀ s, ∀ w ∈ cut χ a a' G s, ∀ w' ∈ cut χ a a' G s, rhoV χ a w = rhoV χ a w' → w = w' := fun s w hw w' hw' h =>
    sub_eq_zero.1 (inj s _ (sub_mem hw hw') (by rw [map_sub, h, sub_self]))
  have spn := FANCUTS.unitProof_FANCUTS.2.2.2 B W M cs hM χ ω hω a a' ha ha' G hG s
  have ex : ∀ v, Ks χ ω a a' s v → ∃ w ∈ cut χ a a' G s, rhoV χ a w = v := by
    rintro v ⟨c, -, hc, rfl⟩
    have : ∑ x ∈ FANWEIGHT.Win χ s, c x • dd χ x ∈ Submodule.span ℝ (dd χ '' {x | Xs χ ω a a' s x}) := by
      refine Submodule.sum_mem _ fun x _ => ?_
      by_cases h : c x = 0
      · rw [h, zero_smul]; exact zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hc x h, rfl⟩)
    rw [← spn] at this; exact this
  have ks1 : ∀ x, Xs χ ω a a' s x → Ks χ ω a a' s (dd χ x) := fun x hx => by
    classical
    refine ⟨Pi.single x 1, fun y => ?_, fun y hy => ?_, ?_⟩
    · by_cases h : y = x
      · subst h; rw [Pi.single_eq_same]; exact zero_le_one
      · rw [Pi.single_eq_of_ne h]
    · by_cases h : y = x
      · rwa [h]
      · exact absurd (Pi.single_eq_of_ne h _) hy
    · have hm : x ∈ FANWEIGHT.Win χ s := by
        unfold FANWEIGHT.Win
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨hx.2.1, hx.2.2.1⟩, Finset.mem_univ _⟩, hx.1⟩
      rw [Finset.sum_eq_single x (fun y _ h => by rw [Pi.single_eq_of_ne h, zero_smul]) (fun h => absurd hm h), Pi.single_eq_same, one_smul]
  refine ⟨⟨fun v hv => ?_, le_antisymm (fun w hw => ?_) (Submodule.span_le.2 fun w hw => hw.1)⟩, fun x hx => ?_, fun w hw => ?_, fun w hw u v hu hv => ?_⟩
  · obtain ⟨w, hw, e⟩ := ex v hv
    exact ⟨w, ⟨hw, e⟩, fun w' h => inj' s _ h.1 _ hw (h.2.trans e.symm)⟩
  · have h1 : rhoV χ a w ∈ Submodule.map (rhoV χ a) (Submodule.span ℝ {w | w ∈ cut χ a a' G s ∧ Ks χ ω a a' s (rhoV χ a w)}) := by
      have h2 : rhoV χ a w ∈ Submodule.map (rhoV χ a) (cut χ a a' G s) := Submodule.mem_map_of_mem hw
      rw [spn] at h2
      refine Submodule.span_le.2 ?_ h2
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨w', hw', e⟩ := ex _ (ks1 x hx)
      exact ⟨w', Submodule.subset_span ⟨hw', by rw [e]; exact ks1 x hx⟩, e⟩
    obtain ⟨w', hw', e⟩ := h1
    have h3 : Submodule.span ℝ {w | w ∈ cut χ a a' G s ∧ Ks χ ω a a' s (rhoV χ a w)} ≤ cut χ a a' G s := Submodule.span_le.2 fun w hw => hw.1
    rw [← inj' s w' (h3 hw') w hw e]; exact hw'
  · obtain ⟨w, hw, e⟩ := ex _ (ks1 x hx)
    exact ⟨w, ⟨hw, e⟩, fun w' h => inj' s _ h.1 _ hw (h.2.trans e.symm)⟩
  · obtain ⟨-, -, -, pA, pB, -, -, h⟩ := cuts_proof B W M cs hM χ a a' ha ha' G hG
    obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := h s
    obtain ⟨h1, h2, -⟩ := h w hw
    exact ⟨⟨_, (h1 _).2 rfl, fun u hu => (h1 u).1 hu⟩, ⟨_, (h2 _).2 rfl, fun u hu => (h2 u).1 hu⟩⟩
  have eu := (up_rho cs hM χ hω ha ha' hG s hw u).1 hu
  have ev := (up_rho cs hM χ hω ha ha' hG s hw v).2 hv
  rw [eu, ev]
  refine ⟨⟨(FANCONE.unitProof_FANCONE.2.2.1 B W M cs hM χ ω hω a' ha' s _).1, (FANCONE.unitProof_FANCONE.2.2.1 B W M cs hM χ ω hω a ha s _).2⟩, fun x hx e => ?_, fun hk =>
    ⟨FANCONE.unitProof_FANCONE.2.2.2.2.1 B W M cs hM χ ω hω a a' ha ha' s _ hk, fun p hp hp' => FANCONE.unitProof_FANCONE.2.2.2.2.2 B W M cs hM χ ω hω p hp hp' a a' ha ha' s _ hk⟩⟩
  obtain ⟨h1, h2⟩ := FANCONE.unitProof_FANCONE.2.2.2.1 B W M cs hM χ ω hω a a' ha ha' s x hx
  exact ⟨fun h => ⟨(h1 h).1, inj _ _ hu.1 (by rw [eu, e]; exact (h1 h).2)⟩, fun h => inj _ _ hv.1 (by rw [ev, e]; exact h2 h)⟩

end PE2

section PE3
open F1 F16 F74 FANCHAR FANPLACE
open HXT41 (levIdx)
open VIII1STEP (IsLift)

section P
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {ω : B → B →₀ ℝ}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

theorem rmul (u v : W) (x : B →₀ ℝ) : ρ (u * v) x = ρ u (ρ v x) := F16.Glue.geometricRepresentation_mul_apply cs u v x

theorem rone (v : B →₀ ℝ) : ρ 1 v = v := F16.Glue.geometricRepresentation_one_apply cs v

omit [DecidableEq B] in
theorem mem_gam {f : Finset (B →₀ ℝ)} : f ∈ gammaC χ ↔ f ⊆ aPos cs ∧ ∀ a ∈ f, ∀ b ∈ f, a ≠ b → Compat χ a b := by
  classical
  simp only [gammaC, Finset.mem_filter, Finset.mem_powerset]

include hM in
theorem compat_ip (hω : IsFundamentalWeights M ω) {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (hne : a ≠ b) (hab : Compat χ a b) (hba : Compat χ b a) {x y : ℤ × B} (hx : IsLift χ a x)
    (hy : IsLift χ b y) (h0 : y.1 ≤ x.1) (h1 : x.1 ≤ y.1 + χ.order + 1) : ip M (dd χ y) (ll χ ω x) = 0 := by
  have hf : ({a, b} : Finset (B →₀ ℝ)) ∈ gammaC χ := by
    rw [mem_gam cs]
    refine ⟨fun v hv => ?_, fun u hu v hv h => ?_⟩
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · exact ha
      · rw [Finset.mem_singleton.1 hv]; exact hb
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl h
      · exact hab
      · exact hba
      · exact absurd rfl h
  obtain ⟨l, hl, hlb⟩ := CLSTAB.list_of_face cs χ hf
  obtain ⟨i, hi⟩ := hlb a (by simp)
  obtain ⟨j, hj⟩ := hlb b (by simp)
  obtain ⟨X, hX, -⟩ := FCJOINA.win_lifts cs χ hM hl y.1
  have e1 : X i = x := FCJOINA.win_unique cs χ hM y.1 (hX i).1 (by rw [hi]; exact hx) (hX i).2.1 (hX i).2.2 h0 (by linarith)
  have e2 : X j = y := FCJOINA.win_unique cs χ hM y.1 (hX j).1 (by rw [hj]; exact hy) (hX j).2.1 (hX j).2.2 le_rfl (by have := Int.natCast_nonneg χ.order; linarith)
  have := FCJOINA.lift_ip cs χ hM hω hl hX (i := j) (j := i) (by rw [e1, e2]; exact h0)
  rw [e1, e2, ite_eq_right (fun h => hne (by rw [← hi, ← hj, h]))] at this
  exact this
end P

theorem label_proof : LABEL := by
  intro B W _ _ M _ _ cs hM χ ω hω st hst
  have hR := REM8.unitProof_REM8.1 B W M cs hM χ ω hω st hst
  have est : st = F16.opp cs Set.univ := funext fun i => by
    have h1 := (hst i).symm.trans (VIII1STEP.opp_spec cs i)
    exact Finsupp.single_left_injective one_ne_zero (neg_injective h1)
  subst est
  have ex : ∀ x, Pl χ x → IsLift χ (FANJOIN.lab χ (F16.opp cs Set.univ) x) x ∧ FANJOIN.lab χ (F16.opp cs Set.univ) x ∈ aPos cs := fun x hx => by
    obtain ⟨b, hb, h⟩ := MOPOLY.label_exists cs χ hM hx
    have h' : IsLift χ b x := h
    rw [FCJOINA.lab_of_lift cs χ hM hω hb h']; exact ⟨h', hb⟩
  have inv : ∀ x, FANJOIN.lab χ (F16.opp cs Set.univ) (REM8.sh χ (F16.opp cs Set.univ) x) = FANJOIN.lab χ (F16.opp cs Set.univ) x := fun x => FANJOIN.lab_T cs χ hst x
  have inv' : ∀ (n : ℕ) x, FANJOIN.lab χ (F16.opp cs Set.univ) ((REM8.sh χ (F16.opp cs Set.univ))^[n] x) = FANJOIN.lab χ (F16.opp cs Set.univ) x := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun x => by rw [Function.iterate_succ_apply, ih, inv]
  have cmp : ∀ x y, Pl χ x → Pl χ y → x ≠ y → y.1 ≤ x.1 → x.1 ≤ y.1 + χ.order + 1 → FANJOIN.lab χ (F16.opp cs Set.univ) x ≠ FANJOIN.lab χ (F16.opp cs Set.univ) y := fun x y hx hy h h0 h1 e =>
    h (FCJOINA.win_unique cs χ hM y.1 (ex x hx).1 (by rw [e]; exact (ex y hy).1) h0 (by linarith) le_rfl (by have := Int.natCast_nonneg χ.order; linarith))
  refine ⟨hR.1, hR.2.1, FANJOIN.lab χ (F16.opp cs Set.univ), fun x hx => (ex x hx).2, fun b hb => ?_, fun x y hx hy => ⟨fun e => ?_, ?_⟩, fun x hx h0 h1 => FANJOIN.lab_window cs χ h0 h1,
    fun x y hx hy hne h0 h1 => ⟨fun h => ?_, fun h => ?_⟩, fun C => ⟨?_, fun hC => ?_⟩⟩
  · obtain ⟨x, hx, -⟩ := FCJOINA.win_lift cs χ hM hb 0
    exact ⟨x, hx.1, FCJOINA.lab_of_lift cs χ hM hω hb hx⟩
  · obtain ⟨x', ⟨hx', hs, h0, h1⟩, -⟩ := hR.2.1 x hx y.1
    have e' : FANJOIN.lab χ (F16.opp cs Set.univ) x' = FANJOIN.lab χ (F16.opp cs Set.univ) x := by
      obtain ⟨n, h | h⟩ := hs
      · rw [← h, inv']
      · rw [← h, inv']
    have : x' = y := by
      by_contra hne
      exact cmp x' y hx' hy hne h0 h1 (e'.trans e)
    rw [← this]; exact hs
  · rintro ⟨n, h | h⟩
    · rw [← h, inv']
    · rw [← h, inv']
  · exact compat_ip cs hM χ hω (ex x hx).2 (ex y hy).2 (cmp x y hx hy hne h0 h1) h (((F49.compat_c1 cs χ).1 _ (ex x hx).2 _ (ex y hy).2).1 h) (ex x hx).1 (ex y hy).1 h0 h1
  · exact MOPOLY.compat_at cs χ hM hω (ex x hx).2 (ex y hy).2 (ex x hx).1 (ex y hy).1 h0 h1 (cmp x y hx hy hne h0 h1) h
  · unfold IsCluster
    simp only [mem_gam cs]
    exact ⟨fun h => ⟨h.1, fun D h1 h2 h3 => h.2 D ⟨h1, h2⟩ h3⟩, fun h => ⟨h.1, fun D h1 h3 => h.2 D h1.1 h1.2 h3⟩⟩
  · obtain ⟨l, hl, rfl⟩ := CLSTAB.list_of_cluster cs χ hC
    rw [Finset.card_image_of_injective _ hl.1, Finset.card_univ]

theorem stark_proof : STARK := by
  intro B W _ _ M _ _ cs hM χ st hst c hc
  obtain ⟨ω, -, hω, -⟩ := (FANCOUNT.unitProof_FANCOUNT B W M cs hM χ).1
  obtain ⟨n0, n1, n2, n3, n4, -, n6⟩ := FANPLACE.unitProof_FANPLACE.1 B W M cs hM χ ω hω st hst
  have hc' : ∀ t, Fs χ (t + 1) = Fs χ t * c t := fun t => by rw [n1, hc]
  have sq := HXT190.colour_prod_sq cs χ
  have e0 : c 0 = χ.prod false := by rw [hc]; rfl
  have e1 : c 1 = χ.prod true := by rw [hc]; rfl
  have f1 : Fs χ 1 = c 0 := by have := hc' 0; rwa [zero_add, n0, one_mul] at this
  have g1 : gam χ * c 1 = c 0 := by unfold gam; rw [e1, e0, mul_assoc, sq, mul_one]
  have fm : Fs χ 1 = gam χ * Fs χ (-1) := by have h := n2 (-1); rwa [show (-1 : ℤ) + 2 = 1 by norm_num] at h
  have pr : ∀ (t : ℤ) (k : ℕ), Fs χ (t + k) = Fs χ t * ((List.range k).map fun j : ℕ => c (t + j)).prod := fun t k => by
    induction k with
    | zero => simp
    | succ k ih => rw [List.range_succ, List.map_append, List.prod_append, ← mul_assoc, ← ih, Nat.cast_succ, ← add_assoc, hc']; simp
  have pl : ∀ (t : ℤ) i, Pl χ (t + χ.order, i) → Pl χ (t, st i) := fun t i h => by
    have h1 := (n6 _ _ h).2.1
    unfold Pl at h1 ⊢; dsimp only at h1 ⊢; rw [h1]; congr 1; rw [eq_iff_iff]; constructor <;> intro <;> omega
  refine ⟨⟨n0, hc'⟩, ⟨by have := n2 0; rwa [zero_add] at this, f1, g1.symm, by rw [g1, ← f1, fm]⟩, n2, fun t => ?_, fun t => ?_, fun t => ⟨fun i hi => pl t i hi, n4.injective.injOn, fun i hi => ⟨st i, (n6 _ _ hi).2.1, n4 i⟩⟩,
    fun x hx => (n6 _ _ hx).2⟩
  · exact mul_left_cancel ((n3 t).symm.trans (pr t χ.order))
  · refine mul_left_cancel (a := Fs χ t) ?_
    rw [← mul_assoc, ← hc', ← n3, ← mul_assoc, ← n3, ← hc']; congr 1; ring

theorem pairp_proof : PAIRP := by
  intro B W _ _ M _ _ cs hM χ ω hω st hst
  have h1 : ∀ x, Pl χ x → ll χ ω (x.1 + χ.order + 2, st x.2) = -F16.CoxeterSystem.geometricRepresentation cs (gam χ) (ll χ ω x) := fun x hx =>
    (FANPLACE.unitProof_FANPLACE.2.1 B W M cs hM χ ω hω st hst x x hx hx).2.1.1.2.2.2.2.2
  obtain ⟨b1, b2, b3⟩ := (REM8.unitProof_REM8.1 B W M cs hM χ ω hω st hst).1
  refine ⟨h1, ?_, ?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨hx, g, hg⟩
    dsimp only at hx hg
    refine ⟨b1 hx, g * (gam χ)⁻¹, ?_⟩
    dsimp only
    rw [h1 x hx, map_neg, ← rmul, inv_mul_cancel_right, hg]
  · rintro ⟨x, y⟩ ⟨hx, -⟩ ⟨x', y'⟩ ⟨hx', -⟩ h
    have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    exact Prod.ext (b2 hx hx' e1) (neg_injective e2)
  · rintro ⟨x', y'⟩ ⟨hx', g, hg⟩
    obtain ⟨x, hx, rfl⟩ := b3 hx'
    refine ⟨(x, -y'), ⟨hx, g * gam χ, ?_⟩, Prod.ext rfl (neg_neg _)⟩
    dsimp only at hg ⊢
    rw [hg, show REM8.sh χ st x = (x.1 + χ.order + 2, st x.2) from rfl, h1 x hx, map_neg, neg_neg, rmul]

theorem lamtwo_proof : LAMTWO := by
  intro B W _ _ M _ _ cs hM χ p hp hp'
  obtain ⟨ω, -, hω, -⟩ := (FANCOUNT.unitProof_FANCOUNT B W M cs hM χ).1
  obtain ⟨C, S, h⟩ := FANWEIGHT.unitProof_FANWEIGHT.2.1 B W M cs hM χ p hp'
  have hh : (χ.order : ℂ) ≠ 0 := by
    have := SGINST.two_le_order cs χ hM
    exact Nat.cast_ne_zero.2 (by omega)
  have key : ∀ Λ : (B →₀ ℝ) →ₗ[ℝ] ℂ, (∀ x, Pl χ x → Λ (dd χ x) = p x.2 * Complex.exp (Real.pi * Complex.I * x.1 / χ.order)) → ∀ (s : ℤ) (z : ℤ × B), Pl χ z →
      (Complex.exp (-(Real.pi * Complex.I * s / χ.order)) * Λ (dd χ z)).im = p z.2 * Real.sin (Real.pi * ((z.1 - s : ℤ) : ℝ) / χ.order) := fun Λ hΛ s z hz => by
    rw [hΛ z hz, mul_left_comm, ← Complex.exp_add,
      show -(Real.pi * Complex.I * (s : ℂ) / χ.order) + Real.pi * Complex.I * (z.1 : ℂ) / χ.order = ((Real.pi * ((z.1 - s : ℤ) : ℝ) / χ.order : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have lin : ∀ (Λ : (B →₀ ℝ) →ₗ[ℝ] ℂ) (a : ℂ) (f : (B →₀ ℝ) → ℝ), (∀ v, f v = (a * Λ v).im) → IsLinearMap ℝ f := fun Λ a f hf => by
    refine ⟨fun x y => ?_, fun r x => ?_⟩
    · rw [hf, hf, hf, map_add, mul_add, Complex.add_im]
    · rw [hf, hf, map_smul, mul_smul_comm, Complex.smul_im]
  refine ⟨⟨C.smulRight (1 : ℂ) + S.smulRight Complex.I, fun x hx => ?_, fun Λ' h' => ?_⟩, fun Λ hΛ s Λ₁ Λ₂ h1 h2 => ⟨lin Λ _ _ h1, lin Λ _ _ h2, fun z k hz hk => ⟨?_, ?_⟩⟩⟩
  · beta_reduce
    rw [LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.smulRight_apply, (h x hx).1, (h x hx).2,
      show (Real.pi * Complex.I * (x.1 : ℂ) / χ.order) = ((Real.pi * x.1 / χ.order : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.real_smul]; push_cast; ring
  · refine LinearMap.ext fun v => ?_
    obtain ⟨Z, e, hZ, -, rfl⟩ := (FANPLACE.unitProof_FANPLACE.2.2.2.2.2.1 B W M cs hM χ ω hω 0 v).1
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := (hZ.1 x hx).1
    rw [map_smul, map_smul, h' x hx']
    congr 1
    rw [LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.smulRight_apply, (h x hx').1, (h x hx').2,
      show (Real.pi * Complex.I * (x.1 : ℂ) / χ.order) = ((Real.pi * x.1 / χ.order : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.real_smul]; push_cast; ring
  · rw [h1, key Λ hΛ s z hz, hk]
  · have := key Λ hΛ (s - 1) z hz
    rw [h2]; push_cast at this ⊢; rw [this, hk]; push_cast; ring_nf

theorem mem_opn {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {v : B →₀ ℝ} {s t : ℤ} {y : ℤ × B} :
    y ∈ opn χ v s t ↔ (s < y.1 ∧ y.1 < t) ∧ IsLift χ v y := by
  classical
  simp only [opn, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo, Finset.mem_univ, and_true]

theorem exchp_proof : EXCHP := by
  intro B W _ _ M _ _ cs hM χ ω hω st hst c c' k hf x x' hx hx' h0 h1
  have est : st = F16.opp cs Set.univ := funext fun i => by
    have h1 := (hst i).symm.trans (VIII1STEP.opp_spec cs i)
    exact Finsupp.single_left_injective one_ne_zero (neg_injective h1)
  subst est
  obtain ⟨hPx, p, hp, hdp⟩ := hx
  obtain ⟨hPx', q, hq, hdq⟩ := hx'
  have ts : ∀ (v : B →₀ ℝ) (n : ℤ), time χ v (n + 1) = time χ v n + χ.order + 2 := fun v n => by unfold time; ring
  obtain ⟨⟨⟨m, m'⟩, hm, -⟩, hsub, hE⟩ := (VIII10A.unitProof_VIII10A B W M cs hM χ).1 c c' k hf p q (by rw [← hp, ← hq]; exact h0) (by rw [← hp, ← hq]; exact h1)
  dsimp only at hm
  obtain ⟨h2, h3, h4⟩ := hE m m' hm
  obtain ⟨-, -, z1, z2, e1, e2⟩ := hm
  rw [ts, ← hp] at hsub z2 e2 h4
  rw [← hp, ← hq] at z1 e1 h3
  rw [← hq] at z2 e2 h4
  have hca : ∀ e, c e ∈ aPos cs := fun e => FANCHAR.mem_ap cs χ hf.1 e
  -- lifts by numbers and by places
  have bij : ∀ (e : B) (s t : ℤ), ∃ g : ℤ → ℤ × B, (∀ n, dd χ (g n) = F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (lft χ n (c e)) ∧ Pl χ (g n)) ∧
      Set.BijOn g (VIII10A.lifts χ (c e) s t) (opn χ (c e) s t) := fun e s t => by
    choose g g1 g2 g3 using VIII1STEP.lift_exists cs χ hM (hca e)
    refine ⟨g, fun n => ⟨g3 n, g1 n⟩, fun n hn => ?_, fun n hn n' hn' h => ?_, fun y hy => ?_⟩
    · have hn' : s < time χ (c e) n ∧ time χ (c e) n < t := hn
      rw [Finset.mem_coe, mem_opn, g2]
      exact ⟨hn', g1 n, n, g2 n, g3 n⟩
    · have h5 := congrArg Prod.fst h
      rw [g2, g2] at h5; unfold time at h5
      have hp : (0 : ℤ) < (χ.order : ℤ) + 2 := by positivity
      exact mul_right_cancel₀ hp.ne' (add_left_cancel h5)
    · rw [Finset.mem_coe, mem_opn] at hy
      obtain ⟨hy1, -, n, hn, hd⟩ := hy
      exact ⟨n, by change s < time χ (c e) n ∧ time χ (c e) n < t; rwa [← hn], VIII1STEP.place_ext cs χ hM ((g2 n).trans hn.symm) ((g3 n).trans hd.symm)⟩
  have tr : ∀ (mm : B → ℝ) (s t : ℤ), F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (VIII10A.openSum χ c k mm (xv χ) s t) = ∑ e ∈ Finset.univ.erase k, ∑ y ∈ opn χ (c e) s t, mm e • ll χ ω y ∧
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (VIII10A.openSum χ c k mm id s t) = ∑ e ∈ Finset.univ.erase k, ∑ y ∈ opn χ (c e) s t, mm e • dd χ y := fun mm s t => by
    unfold VIII10A.openSum
    constructor
    · rw [map_sum]; refine Finset.sum_congr rfl fun e _ => ?_
      obtain ⟨g, g1, g2⟩ := bij e s t
      rw [map_smul, ← Finset.smul_sum]; congr 1
      have hfin : (VIII10A.lifts χ (c e) s t).Finite := g2.finite_iff_finite.2 (Finset.finite_toSet _)
      rw [← finsum_mem_coe_finset]
      refine ((F16.CoxeterSystem.geometricRepresentation cs (χ.prod false)).toAddMonoidHom.map_finsum_mem _ hfin).trans ?_
      exact finsum_mem_eq_of_bijOn g g2 fun n _ => (MOPOLY.ll_lift cs χ hω (g1 n).2 (g1 n).1).symm
    · rw [map_sum]; refine Finset.sum_congr rfl fun e _ => ?_
      obtain ⟨g, g1, g2⟩ := bij e s t
      rw [map_smul, ← Finset.smul_sum]; congr 1
      have hfin : (VIII10A.lifts χ (c e) s t).Finite := g2.finite_iff_finite.2 (Finset.finite_toSet _)
      rw [← finsum_mem_coe_finset]
      refine ((F16.CoxeterSystem.geometricRepresentation cs (χ.prod false)).toAddMonoidHom.map_finsum_mem _ hfin).trans ?_
      exact finsum_mem_eq_of_bijOn g g2 fun n _ => (g1 n).1.symm
  have emp : ∀ e s t, opn χ (c e) s t = ∅ → VIII10A.lifts χ (c e) s t = ∅ := fun e s t h => by
    obtain ⟨g, -, g2⟩ := bij e s t
    rw [Set.eq_empty_iff_forall_notMem]
    intro n hn
    have := g2.1 hn; rw [h] at this; exact absurd this (by simp)
  obtain ⟨s1, s2, s3⟩ := VIII1STEP.sh_lift cs χ hM hPx hp hdp
  have es : VIII1STEP.shP χ x = (x.1 + χ.order + 2, F16.opp cs Set.univ x.2) := Prod.ext (by unfold VIII1STEP.shP; dsimp only; ring) rfl
  rw [es] at s1 s3
  have lx := MOPOLY.ll_lift cs χ hω hPx hdp
  have lx' := MOPOLY.ll_lift cs χ hω hPx' hdq
  have ls := MOPOLY.ll_lift cs χ hω s1 s3
  refine ⟨fun e => ?_, m, m', fun e he h => z1 e he (emp _ _ _ h), fun e he h => z2 e he (emp _ _ _ h), ?_, ?_, fun e _ => h2 e, ?_, ?_⟩
  · obtain ⟨g, -, g2⟩ := bij e x.1 (x.1 + χ.order + 2)
    refine Finset.card_le_one.2 fun y hy y' hy' => ?_
    obtain ⟨n, hn, rfl⟩ := g2.2.2 hy
    obtain ⟨n', hn', rfl⟩ := g2.2.2 hy'
    rw [hsub e hn hn']
  · rw [← (tr m _ _).1, ← e1, map_add, lx, lx']
  · rw [← (tr m' _ _).1, ← e2, map_add, lx', ls]
  · rw [← (tr m _ _).2, ← h3, map_add, hdp, hdq]
  · rw [← (tr m' _ _).2, ← h4, map_add, hdq, s3]

end PE3

section PE4
open F1 F16 F74 FANCHAR FANPLACE
open HXT41 (levIdx)
open VIII1STEP (IsLift)
open scoped ContinuousMap
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section P
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {ω : B → B →₀ ℝ}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

theorem sqf : χ.prod false * χ.prod false = 1 := HXT190.colour_prod_sq cs χ false

include hM in
/-- a lift in `[0, h + 1]` has the number 0 -/
theorem lift0 (hω : IsFundamentalWeights M ω) {b : B →₀ ℝ} (hb : b ∈ aPos cs) {x : ℤ × B} (h : IsLift χ b x) (h0 : 0 ≤ x.1) (h1 : x.1 ≤ χ.order + 1) :
    x.1 = levIdx χ b ∧ ll χ ω x = ρ (χ.prod false) (xv χ b) := by
  obtain ⟨hp, m, h2, h3⟩ := h
  obtain ⟨rb, rl, -⟩ := FANPLACE.unitProof_FANPLACE.2.2.2.1 B W M cs hM χ ω hω _ (VIII1STEP.opp_spec cs) (fun x => ρ (χ.prod false) (dd χ x)) (fun _ => rfl)
  have hb' : (levIdx χ b : ℤ) ≤ χ.order + 1 := by
    obtain ⟨y, ⟨hy, hy0, hy1⟩, rfl⟩ := rb.2.2 hb
    rw [(rl y hy hy0 hy1).1]; exact hy1
  have hm : m = 0 := by
    unfold time at h2
    have h4 : (0 : ℤ) ≤ levIdx χ b := Int.natCast_nonneg _
    have h5 : (0 : ℤ) ≤ χ.order := Int.natCast_nonneg _
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · nlinarith
    · nlinarith
  subst hm
  refine ⟨by rw [h2]; unfold time; ring, ?_⟩
  rw [MOPOLY.ll_lift cs χ hω hp h3, FANPAIRS.lft_zero]

include hM in
theorem vtx_mem {b : B →₀ ℝ} (hb : b ∈ aPos cs) (w : W) : (⟨b, ρ w (xv χ b)⟩ : CPFVtx B) ∈ verts (cpf cs χ) := by
  rw [(FANPAIRS.unitProof_FANPAIRS.1 B W M cs hM χ).2.1.1]
  exact ⟨b, hb, 0, w, by simp [FANPAIRS.cls, FANPAIRS.lft_zero]⟩

include hM in
theorem tau_ray (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {a a' G r g x y u v} (h : IsTau χ ω a a' G r g x y u v) :
    (∀ i, ρ g (ll χ ω (x i)) = ρ (g * χ.prod false) (xv χ (a i))) ∧
    (∀ j, ρ (g * (χ.prod false * r * χ.prod false)) (ll χ ω (y j)) = ρ (g * χ.prod false * r) (xv χ (a' j))) ∧
    (∀ i, xiRay χ k ⟨false, ⟨a i, ρ (g * χ.prod false) (xv χ (a i))⟩⟩ = u i) ∧
    ∀ j, xiRay χ k ⟨true, ⟨a' j, ρ (g * χ.prod false * r) (xv χ (a' j))⟩⟩ = v j := by
  obtain ⟨⟨ha, ha', -, -⟩, hx, hy, hu, hv⟩ := h
  have h1 : ∀ i, ρ g (ll χ ω (x i)) = ρ (g * χ.prod false) (xv χ (a i)) := fun i => by rw [(lift0 cs hM χ hω (FANCHAR.mem_ap cs χ ha i) (hx i).1 (hx i).2.1 (hx i).2.2).2, rmul]
  have h2 : ∀ j, ρ (g * (χ.prod false * r * χ.prod false)) (ll χ ω (y j)) = ρ (g * χ.prod false * r) (xv χ (a' j)) := fun j => by
    rw [(lift0 cs hM χ hω (FANCHAR.mem_ap cs χ ha' j) (hy j).1 (hy j).2.1 (hy j).2.2).2, ← rmul]; congr 2
    rw [mul_assoc g, mul_assoc (χ.prod false * r), sqf, mul_one, mul_assoc]
  have hv' : ∀ (b : B →₀ ℝ) (w : W), b ∈ aPos cs → (⟨b, ρ w (xv χ b)⟩ : CPFVtx B) ∈ verts (cpf cs χ) := fun b w hb => vtx_mem cs hM χ hb w
  refine ⟨h1, h2, fun i => ?_, fun j => ?_⟩
  · rw [FANEXB.ray_zpw cs χ hM hk false (hv' _ _ (FANCHAR.mem_ap cs χ ha i)), hu, h1, (lift0 cs hM χ hω (FANCHAR.mem_ap cs χ ha i) (hx i).1 (hx i).2.1 (hx i).2.2).1]
    simp
  · rw [FANEXB.ray_zpw cs χ hM hk true (hv' _ _ (FANCHAR.mem_ap cs χ ha' j)), hv, h2, (lift0 cs hM χ hω (FANCHAR.mem_ap cs χ ha' j) (hy j).1 (hy j).2.1 (hy j).2.2).1]
    simp

include hM in
theorem tau_ex (hω : IsFundamentalWeights M ω) {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') (g : W) : ∃ G r x y u v, IsTau χ ω a a' G r g x y u v := by
  obtain ⟨G, hG, -⟩ := ((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a a' ha ha').1
  obtain ⟨r, hr⟩ := FANTWO.trans_exists cs χ hM ha ha' hG 0
  obtain ⟨x, hx, -⟩ := FCJOINA.win_lifts cs χ hM ha 0
  obtain ⟨y, hy, -⟩ := FCJOINA.win_lifts cs χ hM ha' 0
  simp only [zero_add] at hx hy
  exact ⟨G, r, x, y, _, _, ⟨ha, ha', hG, hr⟩, hx, hy, fun _ => rfl, fun _ => rfl⟩

/-- the vertices of the cone -/
noncomputable def tv (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (a a' : B → B →₀ ℝ) (r g : W) (x y : B → ℤ × B) : B ⊕ B → XiVtx B :=
  Sum.elim (fun i => ⟨false, ⟨a i, ρ g (ll χ ω (x i))⟩⟩) fun j => ⟨true, ⟨a' j, ρ (g * (χ.prod false * r * χ.prod false)) (ll χ ω (y j))⟩⟩

theorem tv_image (a a' : B → B →₀ ℝ) (r g : W) (x y : B → ℤ × B) : Finset.univ.image (tv cs χ ω a a' r g x y) =
    Finset.univ.image (fun i => (⟨false, ⟨a i, ρ g (ll χ ω (x i))⟩⟩ : XiVtx B)) ∪
          Finset.univ.image fun j => (⟨true, ⟨a' j, ρ (g * (χ.prod false * r * χ.prod false)) (ll χ ω (y j))⟩⟩ : XiVtx B) := by
  ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, Sum.exists]; rfl

theorem tv_inj {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') (r g : W) (x y : B → ℤ × B) : Function.Injective (tv cs χ ω a a' r g x y) := by
  rintro (i | i) (j | j) h
  · exact congrArg _ (ha.1 (congrArg (fun v : XiVtx B => v.vtx.root) h))
  · exact absurd (show false = true from congrArg (fun v : XiVtx B => v.half) h) (by decide)
  · exact absurd (show true = false from congrArg (fun v : XiVtx B => v.half) h) (by decide)
  · exact congrArg _ (ha'.1 (congrArg (fun v : XiVtx B => v.vtx.root) h))

include hM in
theorem tv_ray (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {a a' G r g x y u v} (h : IsTau χ ω a a' G r g x y u v) (i : B ⊕ B) :
    xiRay χ k (tv cs χ ω a a' r g x y i) = Sum.elim u v i := by
  obtain ⟨h1, h2, h3, h4⟩ := tau_ray cs hM χ hω hk h
  rcases i with i | i
  · change xiRay χ k ⟨false, ⟨a i, ρ g (ll χ ω (x i))⟩⟩ = u i; rw [h1, h3]
  · change xiRay χ k ⟨true, ⟨a' i, ρ (g * (χ.prod false * r * χ.prod false)) (ll χ ω (y i))⟩⟩ = v i; rw [h2, h4]

include hM in
theorem tv_cone (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {a a' G r g x y u v} (h : IsTau χ ω a a' G r g x y u v) :
    coneOf (xiRay χ k) (Finset.univ.image (tv cs χ ω a a' r g x y)) = {z | ∃ p q : B → ℝ, (∀ i, 0 ≤ p i) ∧ (∀ j, 0 ≤ q j) ∧ z = ∑ i, p i • u i + ∑ j, q j • v j} := by
  have inj := tv_inj cs χ (ω := ω) h.1.1 h.1.2.1 r g x y
  ext z; constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨fun i => l (tv cs χ ω a a' r g x y (Sum.inl i)), fun i => l (tv cs χ ω a a' r g x y (Sum.inr i)), fun i => hl _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
      fun i => hl _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩
    rw [Finset.sum_image inj.injOn, Fintype.sum_sum_type]
    simp only [tv_ray cs hM χ hω hk h, Sum.elim_inl, Sum.elim_inr]
  · rintro ⟨p, q, hp, hq, rfl⟩
    refine ⟨Function.extend (tv cs χ ω a a' r g x y) (Sum.elim p q) 0, fun v hv => ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      rw [inj.extend_apply]; rcases i with i | i
      · exact hp i
      · exact hq i
    · rw [Finset.sum_image inj.injOn, Fintype.sum_sum_type]
      simp only [tv_ray cs hM χ hω hk h, inj.extend_apply, Sum.elim_inl, Sum.elim_inr]

include hM in
theorem tau_facet (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) (f : Finset (XiVtx B)) :
    f ∈ facets (Xi cs χ ω k) ↔ ∃ a a' G r g x y u v, IsTau χ ω a a' G r g x y u v ∧ f = Finset.univ.image (tv cs χ ω a a' r g x y) := by
  have im : ∀ {a a' G r g x y u v}, IsTau χ ω a a' G r g x y u v → Finset.univ.image (tv cs χ ω a a' r g x y) =
      (Finset.univ.image a).image (fun a => (⟨false, ⟨a, ρ (g * χ.prod false) (xv χ a)⟩⟩ : XiVtx B)) ∪
        (Finset.univ.image a').image (fun b => (⟨true, ⟨b, ρ (g * χ.prod false * r) (xv χ b)⟩⟩ : XiVtx B)) := fun h => by
    obtain ⟨h1, h2, -, -⟩ := tau_ray cs hM χ hω hk h
    rw [tv_image, Finset.image_image, Finset.image_image]
    congr 1
    · exact Finset.image_congr fun i _ => by simp only [Function.comp, h1]
    · exact Finset.image_congr fun i _ => by simp only [Function.comp, h2]
  rw [F79.mem_facets_xi_iff]
  constructor
  · rintro ⟨C, C', hC, hC', w, r, hr, rfl⟩
    obtain ⟨a, ha, rfl⟩ := CLSTAB.list_of_cluster cs χ hC
    obtain ⟨a', ha', rfl⟩ := CLSTAB.list_of_cluster cs χ hC'
    obtain ⟨G, r', x, y, u, v, h⟩ := tau_ex cs hM χ hω ha ha' (w * χ.prod false)
    have e : r' = r := FANTWO.trans_unique cs χ hM ha' h.1.2.2.2 (FANPAIRS.sheet_trans cs χ hM ha ha' h.1.2.2.1 hω hk hr)
    subst e
    refine ⟨a, a', G, r', _, x, y, u, v, h, ?_⟩
    rw [im h, mul_assoc w, sqf, mul_one]
  · rintro ⟨a, a', G, r, g, x, y, u, v, h, rfl⟩
    exact ⟨_, _, h.1.1.2, h.1.2.1.2, _, r, FANPAIRS.trans_sheet cs χ hM h.1.1 h.1.2.1 h.1.2.2.1 hω hk h.1.2.2.2, im h⟩
end P

theorem tauc_proof : TAUC := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk
  have rg : ∀ {a a' G r g x y u v}, IsTau χ ω a a' G r g x y u v → xiRay χ k '' (Finset.univ.image (tv cs χ ω a a' r g x y) : Finset (XiVtx B)) = Set.range u ∪ Set.range v := fun h => by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp, ← Set.Sum.elim_range]
    exact congrArg Set.range (funext fun i => tv_ray cs hM χ hω hk h i)
  refine ⟨fun a a' ha ha' g => tau_ex cs hM χ hω ha ha' g, fun a a' G r g x y u v h => ⟨_, (tau_facet cs hM χ hω hk _).2 ⟨a, a', G, r, g, x, y, u, v, h, rfl⟩, rg h, tv_image cs χ a a' r g x y⟩, fun f hf => ?_, ?_⟩
  · obtain ⟨a, a', G, r, g, x, y, u, v, h, rfl⟩ := (tau_facet cs hM χ hω hk _).1 hf
    exact ⟨a, a', G, r, g, x, y, u, v, h, rg h, tv_image cs χ a a' r g x y⟩
  · ext K; constructor
    · rintro ⟨f, hf, rfl⟩
      obtain ⟨a, a', G, r, g, x, y, u, v, h, rfl⟩ := (tau_facet cs hM χ hω hk _).1 hf
      exact ⟨a, a', G, r, g, x, y, u, v, h, tv_cone cs hM χ hω hk h⟩
    · rintro ⟨a, a', G, r, g, x, y, u, v, h, rfl⟩
      exact ⟨_, (tau_facet cs hM χ hω hk _).2 ⟨a, a', G, r, g, x, y, u, v, h, rfl⟩, (tv_cone cs hM χ hω hk h).symm⟩

theorem uvdet_proof : UVDET := by
  intro B W _ _ M _ _ cs hM χ ω hω a a' G r g x y u v h
  obtain ⟨-, k, -, hk⟩ := (FANCOUNT.unitProof_FANCOUNT B W M cs hM χ).1
  obtain ⟨-, -, h3, h4⟩ := tau_ray cs hM χ hω hk h
  obtain ⟨ha, ha', hG, hr⟩ := h.1
  have vb : ∀ j, v j = ∑ i, G i j • FANREAL.zpw χ (Eab χ a a' i j) (u i) := fun j => by
    rw [← h4, FANEXB.unitProof_FANEXB.1 B W M cs hM χ k hk a a' G ha ha' hG r hr (g * χ.prod false) j]
    exact Finset.sum_congr rfl fun i _ => by rw [h3]
  refine ⟨vb, ?_⟩
  set S : Matrix B B ℝ := Matrix.of fun i j => Real.sin (Real.pi * (Eab χ a a' i j : ℝ) / ((χ.order : ℝ) + 2)) * G i j with hS
  set D : Matrix B B ℝ := Matrix.of fun i j => Real.cos (Real.pi * (Eab χ a a' i j : ℝ) / ((χ.order : ℝ) + 2)) * G i j with hD
  have b0 : Module.Basis (B ⊕ B) ℝ ((B →₀ ℝ) × (B →₀ ℝ)) := (Finsupp.basisSingleOne).prod (Finsupp.basisSingleOne)
  have hfr : Module.finrank ℝ ((B →₀ ℝ) × (B →₀ ℝ)) = Fintype.card (B ⊕ B) := Module.finrank_eq_card_basis b0
  have : FiniteDimensional ℝ ((B →₀ ℝ) × (B →₀ ℝ)) := Module.Finite.of_basis b0
  have hne : b0.det (Sum.elim u v) ≠ 0 := by
    obtain ⟨_, _, hdd⟩ := FANPAIRS.unitProof_FANPAIRS.2.2.1 B b0
    have := (hdd W M cs hM χ k hk a a' G ha ha' hG r hr (g * χ.prod false)).1
    simp only [h3, h4] at this; exact this
  obtain ⟨li, sp⟩ := (b0.is_basis_iff_det).2 (Ne.isUnit hne)
  set w : B ⊕ B → (B →₀ ℝ) × (B →₀ ℝ) := Sum.elim u fun i => (-(u i).2, (u i).1) with hw
  have vw : ∀ j, v j = ∑ i, (D i j • w (Sum.inl i) + S i j • w (Sum.inr i)) := fun j => by
    rw [vb j]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : (Eab χ a a' i j : ℝ) * (Real.pi / ((χ.order : ℝ) + 2)) = Real.pi * (Eab χ a a' i j : ℝ) / ((χ.order : ℝ) + 2) := by ring
    simp only [hw, Sum.elim_inl, Sum.elim_inr, hD, hS, Matrix.of_apply, FANREAL.zpw, e]
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_fst, Prod.fst_add, smul_neg, smul_sub, smul_smul]; rw [sub_eq_add_neg, mul_comm (G i j), mul_comm (G i j)]
    · simp only [Prod.smul_snd, Prod.snd_add, smul_add, smul_smul]; rw [add_comm, mul_comm (G i j), mul_comm (G i j)]
  have sw : ⊤ ≤ Submodule.span ℝ (Set.range w) := by
    rw [← sp, Submodule.span_le]
    rintro _ ⟨i | j, rfl⟩
    · exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
    · rw [Sum.elim_inr, vw j]
      exact Submodule.sum_mem _ fun i _ => add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  set β := basisOfTopLeSpanOfCardEqFinrank w sw hfr.symm with hβ
  have eβ : ∀ i, β i = w i := fun i => by rw [hβ, coe_basisOfTopLeSpanOfCardEqFinrank]
  have mt : β.toMatrix (Sum.elim u v) = Matrix.fromBlocks 1 D 0 S := by
    have e1 : ∀ i, β.repr (w i) = Finsupp.single i 1 := fun i => by rw [← eβ, Module.Basis.repr_self]
    ext p q
    rw [Module.Basis.toMatrix_apply]
    rcases q with q | q
    · rw [Sum.elim_inl, show u q = w (Sum.inl q) from rfl, e1]
      rcases p with p | p
      · rw [Matrix.fromBlocks_apply₁₁, Finsupp.single_apply, Matrix.one_apply]; simp [eq_comm]
      · rw [Matrix.fromBlocks_apply₂₁, Finsupp.single_apply]; simp
    · rw [Sum.elim_inr, vw q]
      simp only [map_sum, map_add, map_smul, e1, Finsupp.finsetSum_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      rcases p with p | p
      · rw [Matrix.fromBlocks_apply₁₂]; simp
      · rw [Matrix.fromBlocks_apply₂₂]; simp
  have dt : β.det (Sum.elim u v) = S.det := by rw [Module.Basis.det_apply, mt, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  have hh : (0 : ℝ) ≤ χ.order := Nat.cast_nonneg _
  refine ⟨β, fun i => eβ _, fun i => eβ _, dt, ⟨by positivity, div_lt_div_of_pos_left Real.pi_pos (by linarith) (by linarith)⟩, ?_, li, ?_⟩
  · rw [← dt]; exact ((β.is_basis_iff_det).1 ⟨li, sp⟩).ne_zero
  · rw [sp, finrank_top, hfr, Fintype.card_sum, two_mul]

theorem uvatwo_proof : UVATWO := by
  intro W _ _ cs χ h0 h1 ω hω a a' x y hx hy ha ha'
  have hM := FANEXB.irr2 cs χ
  obtain ⟨-, k, -, hk⟩ := (FANCOUNT.unitProof_FANCOUNT (Fin 2) W _ cs hM χ).1
  obtain ⟨⟨ho, -, hap, hl⟩, l, l', G₀, e1, e2, e3, hl1, hl2, hG₀, -, hs, -⟩ := FANEXB.unitProof_FANEXB.2.2 W cs χ h0 h1 ω hω k hk
  have key : ∀ {b : Fin 2 →₀ ℝ} {t : Fin 5} {z : ℤ × Fin 2}, b ∈ aPos cs → IsLift χ b z → z = FCJOINA.pt t → b = FANEXB.lab t := fun {b t z} hb h1' e => by
    have hm : FANEXB.lab t ∈ aPos cs := by rw [hap]; exact Finset.mem_image_of_mem _ (Finset.mem_univ t)
    rw [← FCJOINA.lab_of_lift cs χ hM hω hb h1', e, FCJOINA.lab_of_lift cs χ hM hω hm (FCJOINA.lift_pt cs χ h0 h1 t)]
  have a0 : a 0 = FANEXB.lab 0 := key (ha 0).1 (ha 0).2 (by rw [hx]; rfl)
  have a1 : a 1 = FANEXB.lab 1 := key (ha 1).1 (ha 1).2 (by rw [hx]; rfl)
  have b0 : a' 0 = FANEXB.lab 2 := key (ha' 0).1 (ha' 0).2 (by rw [hy]; rfl)
  have b1 : a' 1 = FANEXB.lab 3 := key (ha' 1).1 (ha' 1).2 (by rw [hy]; rfl)
  have ea : l = a := by rw [e1]; funext i; fin_cases i; exacts [a0.symm, a1.symm]
  have ea' : l' = a' := by rw [e2]; funext i; fin_cases i; exacts [b0.symm, b1.symm]
  subst ea ea'
  have l0 : (levIdx χ (l 0) : ℤ) = 0 := by rw [a0, (hl 0).1]; rfl
  have l1 : (levIdx χ (l 1) : ℤ) = 1 := by rw [a1, (hl 1).1]; rfl
  have l2 : (levIdx χ (l' 0) : ℤ) = 2 := by rw [b0, (hl 2).1]; rfl
  have l3 : (levIdx χ (l' 1) : ℤ) = 3 := by rw [b1, (hl 3).1]; rfl
  have E00 : Eab χ l l' 0 0 = 3 := by unfold Eab time num; rw [l0, l2, ho]; norm_num
  have E10 : Eab χ l l' 1 0 = 2 := by unfold Eab time num; rw [l1, l2, ho]; norm_num
  have E01 : Eab χ l l' 0 1 = 4 := by unfold Eab time num; rw [l0, l3, ho]; norm_num
  have hpos : 0 < Real.sin (2 * Real.pi / 5) * Real.sin (4 * Real.pi / 5) :=
    mul_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])) (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
  refine ⟨fun g => ?_, fun G r g u v h => ⟨ho, ?_⟩⟩
  · obtain ⟨r, hr⟩ := FANTWO.trans_exists cs χ hM hl1 hl2 hG₀ 0
    refine ⟨G₀, r, _, _, ⟨hl1, hl2, hG₀, hr⟩, fun i => ⟨(ha i).2, ?_⟩, fun i => ⟨(ha' i).2, ?_⟩, fun _ => rfl, fun _ => rfl⟩
    · rw [hx, ho]; fin_cases i <;> simp
    · rw [hy, ho]; fin_cases i <;> simp
  · obtain rfl := ((FANCHAR.unitProof_FANCHAR (Fin 2) W _ cs hM χ).1 l l' hl1 hl2).1.unique hG₀ h.1.2.2.1
    obtain ⟨vb, β, b1', b2', b3', -⟩ := uvdet_proof (Fin 2) W _ cs hM χ ω hω l l' G₀ r g x y u v h
    refine ⟨?_, ?_, β, b1', b2', ?_, hpos⟩
    · rw [vb 0, Fin.sum_univ_two, E00, E10, e3]; simp; module
    · rw [vb 1, Fin.sum_univ_two, E01, e3]; simp; module
    · have e : (Matrix.of fun i j => Real.sin (Real.pi * (Eab χ l l' i j : ℝ) / ((χ.order : ℝ) + 2)) * G₀ i j : Matrix (Fin 2) (Fin 2) ℝ) =
          Matrix.of fun i j => Real.sin (Real.pi / 5 * (Eab χ l l' i j : ℝ)) * G₀ i j := by
        ext i j; rw [Matrix.of_apply, Matrix.of_apply, ho]; congr 2; push_cast; ring
      rw [b3', e, (hs _).2]
      rw [show 2 * (Real.pi / 5) = 2 * Real.pi / 5 by ring, show 4 * (Real.pi / 5) = 4 * Real.pi / 5 by ring]

theorem wedge_proof : WEDGE := by
  intro B W _ _ M _ _ cs hM χ
  have hn : Fintype.card B ≠ 0 := by have := hM.1; exact Fintype.card_ne_zero
  obtain ⟨n, hn'⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h2 : 2 ≤ χ.order := SGINST.two_le_order cs χ hM
  let Q : F18.CoxFactor := ⟨B, M, W, cs, χ, hM⟩
  have hf : CXA96.IsFlat cs (⊤ : Submodule ℝ (B →₀ ℝ)) := ⟨∅, by simp, by simp⟩
  have hc := P3FLCNT.unitProof_P3FLCNT.1 Q ⊤ hf
  have e1 : P3FLAT.CPFX cs χ ⊤ = cpf cs χ := by
    ext s; rw [HXP3FLAT.mem_CPFX (Q := Q)]; exact ⟨fun h => h.1, fun h => ⟨h, fun _ _ => Submodule.mem_top⟩⟩
  have e2 : Module.finrank ℝ (⊤ : Submodule ℝ (B →₀ ℝ)) = Fintype.card B := by rw [finrank_top, Module.finrank_finsupp_self]
  simp only at hc
  change Nonempty (P3T95H.Realization (P3FLAT.CPFX cs χ ⊤) ≃ₕ _) ∧ _ at hc
  obtain ⟨c1, c2, -⟩ := hc
  rw [e1, e2] at c1
  have c1' : Nonempty (P3T95H.Realization (cpf cs χ) ≃ₕ P3T95H.SphereWedge ((Fintype.card B : ℤ) - 1) ((χ.order + 1) ^ Fintype.card B)) := c1
  have c3 : 3 ≤ (χ.order + 1) ^ Fintype.card B := le_trans (by omega : 3 ≤ χ.order + 1) (Nat.le_self_pow hn _)
  refine ⟨⟨?_, ?_⟩, c1', c3, fun N hN => ?_, fun e he => ?_⟩
  · have := (REM8.unitProof_REM8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 B W M cs hM χ).2.1
    linarith
  · unfold dim
    congr 2
    have hg := F60.gamma_pure cs χ
    refine le_antisymm (Finset.sup_le fun f hf => (hg f hf).1) ?_
    obtain ⟨g, hg1, -, hg2⟩ := (hg ∅ (by rw [mem_gam cs]; simp)).2
    rw [← hg2]; exact Finset.le_sup (f := Finset.card) hg1
  · have := c2 (by change 1 ≤ Module.finrank ℝ (⊤ : Submodule ℝ (B →₀ ℝ)); rw [e2]; omega) N
    change Nonempty (P3T95H.Realization (P3FLAT.CPFX cs χ ⊤) ≃ₕ P3T95H.SphereWedge ((Module.finrank ℝ (⊤ : Submodule ℝ (B →₀ ℝ)) : ℤ) - 1) N) → N = (χ.order + 1) ^ Module.finrank ℝ (⊤ : Submodule ℝ (B →₀ ℝ)) at this
    rw [e1, e2] at this
    exact this hN
  · obtain ⟨w⟩ := c1'
    obtain ⟨φ⟩ := he
    have hk : ((Fintype.card B : ℤ) - 1) = (n : ℤ) := by rw [hn']; push_cast; ring
    rw [hk] at w
    have r1 := REM3B.hom_rank (X := P3T95H.Realization (cpf cs χ)) (k := n) (N := (χ.order + 1) ^ Fintype.card B) w n
    rw [ite_eq_left rfl] at r1
    have r2 := (φ.reducedSingularHomologyIso (ModuleCat.of ℚ ℚ) n).toLinearEquiv.finrank_eq
    have r3 : Module.finrank ℚ ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) n).obj (TopCat.of ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin e)) 1))) ≤ 1 := by
      rcases e with _ | e
      · exfalso
        obtain ⟨z, hz⟩ : Nonempty ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) := by
          obtain ⟨y⟩ := REM3B.wedge_ne n ((χ.order + 1) ^ Fintype.card B)
          exact ⟨φ (w.invFun y)⟩
        rw [mem_sphere_zero_iff_norm, Subsingleton.elim z 0, norm_zero] at hz
        exact zero_ne_one hz
      · by_cases h : n = e
        · subst h
          rw [(TauCeti.reducedSingularHomologySphereIso (ModuleCat.of ℚ ℚ) (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)).toLinearEquiv.finrank_eq]
          exact (Module.finrank_self ℚ).le
        · have hz := TauCeti.isZero_reducedSingularHomologyFunctor_sphere_of_ne (ModuleCat.of ℚ ℚ) (E := EuclideanSpace ℝ (Fin (e + 1))) (n := e) (k := n) (by simp) h
          have := ModuleCat.subsingleton_of_isZero hz
          rw [Module.finrank_zero_of_subsingleton]; exact zero_le_one
    rw [← r2, r1] at r3
    omega

end PE4

section PE5
open F1 F16 F74 F18 FANPLACE
open scoped ContinuousMap
open FANGAPB (rowZ Eig KZ)
open REFLX (Vt KF)
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

theorem smalls_proof : SMALLS := by
  intro Q j w hs
  obtain ⟨-, -, -, h1, h2, -⟩ := FANGAPB.main1_proof Q j w
  have h3 : dim (KZ Q (j, w)) ≤ 1 := by rw [h2]; have : (Module.finrank ℂ (Eig Q.chi (j, w)) : ℤ) ≤ 2 := by exact_mod_cast hs
                                        linarith
  refine ⟨h3, UniA.unitProof_ROWDIM4.1 _ _ h1 fun s hs' => ?_⟩
  have := Finset.le_sup (f := Finset.card) hs'
  unfold dim at h3; omega

theorem linksph_proof : LINKSPH := by
  intro U ι _ _ _ _ ρ Φ h
  have al := (REM8.unitProof_REM8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).1
  have a1 := al U ι ⊤ ρ Φ h
  rw [finrank_top] at a1
  refine ⟨a1.1, a1.2.1, fun A hA => ?_⟩
  obtain ⟨l1, l2⟩ := REM8.unitProof_REM8.2.2.2.1 U ι ρ Φ h A hA
  have a2 := al _ ι ⊤ _ _ l2
  rw [finrank_top, show Module.finrank ℝ (U ⧸ Submodule.span ℝ (ρ '' (A : Set ι))) = Module.finrank ℝ U - A.card by omega] at a2
  exact ⟨by omega, a2.1, fun e => a2.2.1 (by omega)⟩

theorem balanced_proof : BALANCED := by
  intro U ι _ _ _ E _ ρ Δ h P n hd hv hn hc
  obtain ⟨e, h1, h2⟩ := REFLX.unitProof_REFLX.2.1 U ι E ρ Δ h (P false) (P true) hd hv (n false) (n true) hn (hc false) (hc true)
  have he : ∀ b, ∅ ∈ induced Δ (P b) := fun b => Finset.mem_filter.2 ⟨h.1.1, Finset.empty_subset _⟩
  have h0 : ∀ b, 0 ≤ n b := fun b => by simpa using hc b ∅ (he b)
  have cov : ∀ c ∈ Δ, c ⊆ P false ∪ P true := fun c hc' a ha => by
    rw [← hv]; exact Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨c, hc', ha⟩, h.1.2 c hc' _ (Finset.singleton_subset_iff.2 ha)⟩
  have key : ∀ b, (∀ A ∈ induced Δ (P b), Nonempty (P7C55S.Realization (link (induced Δ (P b)) A) ≃ₕ P7C55S.SphereWedge (n b - A.card - 1) (LCTRE.rchi (link (induced Δ (P b)) A)).natAbs)) ∧
        REM8.IsHCM (induced Δ (P b)) := fun b => by
    have hc' : ∀ b, ∀ c ∈ Δ, c ⊆ P b → c.card ≤ (n b).toNat := fun b c h1 h2 => by
      have := hc b c (Finset.mem_filter.2 ⟨h1, h2⟩); have := h0 b; omega
    have := ROTHTY.unitProof_ROTHTY.1 U ι E ρ Δ h (P b) (P !b) (n b).toNat (n !b).toNat (by cases b; exacts [cov, by simpa [Finset.union_comm] using cov])
      (by cases b; exacts [hd, hd.symm]) (hc' b) (hc' _) (by have := h0 false; have := h0 true; cases b <;> simp only [Bool.not_false, Bool.not_true] <;> omega)
    refine ⟨fun A hA => ?_, this.2⟩
    have h3 := (this.1 A hA).2.2
    rwa [Int.toNat_of_nonneg (h0 b)] at h3
  exact ⟨e, fun b => ⟨by cases b; exacts [h1, h2], key b⟩⟩

theorem wedgeZ (Q : CoxFactor) (p : ℤ × Q.G) : Nonempty (P7C55S.Realization (KZ Q p) ≃ₕ P7C55S.SphereWedge ((Module.finrank ℂ (Eig Q.chi p) : ℤ) - 1) ((Q.chi.order + 1) ^ Module.finrank ℂ (Eig Q.chi p))) := by
  have h := (ROTHTY.unitProof_ROTHTY.2.1 Q ∅ (FANGAPB.np Q '' {p})).1
  have e0 : ROTCM.fixSet Q.cs ∅ = ⊤ := by ext y; simp [ROTCM.mem_fixSet]
  rw [← FANGAPB.EY_eq, e0, FANGAPB.EY_top, FANGAPB.on_top, ← FANGAPB.im_eq, Set.image_singleton, ← FANGAPB.KZ_single] at h
  have e1 : FANGAPB.EH Q.chi {p} = Eig Q.chi p := by unfold FANGAPB.EH; simp
  rwa [e1] at h

theorem bothrot_proof : BOTHROT := by
  refine ⟨fun Q j w s hs => ?_, fun Q => ?_⟩
  · have cm := ((REM6.unitProof_REM6.1 Q.B Q.G Q.M Q.cs Q.chi Q.irr).2.2.2.2.2.1) w
    have cj : Module.finrank ℂ (Module.End.eigenspace (LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation Q.cs w)) (Complex.exp (2 * Real.pi * Complex.I * j / ((Q.chi.order : ℂ) + 2)))) =
        Module.finrank ℂ (Module.End.eigenspace (LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation Q.cs w)) (Complex.exp (-(2 * Real.pi * Complex.I * j) / ((Q.chi.order : ℂ) + 2)))) := by
      have h := cm (Complex.exp (2 * Real.pi * Complex.I * j / ((Q.chi.order : ℂ) + 2)))
      rw [← Complex.exp_conj] at h
      have e : (starRingEnd ℂ) (2 * Real.pi * Complex.I * j / ((Q.chi.order : ℂ) + 2)) = -(2 * Real.pi * Complex.I * j) / ((Q.chi.order : ℂ) + 2) := by
        have h2 : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
        simp [Complex.conj_ofReal, h2]
      rw [e] at h
      rw [Module.End.eigenspace_def, Module.End.eigenspace_def]; exact h
    refine ⟨cj, fun j' hj' => ?_⟩
    have hs' : s = Module.finrank ℂ (Eig Q.chi (j', w)) := by
      rcases hj' with rfl | rfl
      · exact hs
      · rw [hs]
        change Module.finrank ℂ (Module.End.eigenspace _ (FANGAPB.mu Q.chi j)) = Module.finrank ℂ (Module.End.eigenspace _ (FANGAPB.mu Q.chi (-j)))
        have e : FANGAPB.mu Q.chi (-j) = Complex.exp (2 * Real.pi * Complex.I * j / ((Q.chi.order : ℂ) + 2)) := by unfold FANGAPB.mu; congr 1; push_cast; ring
        rw [e]; exact cj.symm
    subst hs'
    obtain ⟨-, -, h1, h2, h3, h4, -, h5⟩ := FANGAPB.main1_proof Q j' w
    exact ⟨h1, h2, h3, wedgeZ Q (j', w), h4, h5⟩
  · obtain ⟨R, S, hR, hS, H⟩ := REFLX.unitProof_REFLX.1 Q
    refine ⟨R, S, hR, hS, fun F hF hFR w d hd R' hR' => ?_⟩
    obtain ⟨m1, m2, m3, m4, m5, -⟩ := H F hF hFR w d hd
    rcases hR' with rfl | rfl
    · exact ⟨m1, m2, m3, m4, m5⟩
    · have hR0 : R ∈ Subgroup.closure ({R, S} : Set (Equiv.Perm (Vt Q))) := Subgroup.subset_closure (by simp)
      have hG : R * F ∉ Subgroup.zpowers R := fun h => hFR (by
        have := mul_mem (inv_mem (Subgroup.mem_zpowers R)) h; rwa [inv_mul_cancel_left] at this)
      obtain ⟨⟨V, o, Δ, P₁, P₂, n1, n2, n3, n4, n5, n6⟩, -, k3, k4, k5, -⟩ := H (R * F) (mul_mem hR0 hF) hG w d hd
      rw [inv_mul_cancel_left] at n6 k4 k5
      rw [inv_inv]
      refine ⟨⟨V, o, Δ, P₂, P₁, n1, n2, n3.symm, by rw [n4, Finset.union_comm], n6, n5⟩, fun i => ?_, k4, k3, by linarith⟩
      -- `K(R⁻¹ F, w)` and `K(R F, w)` are isomorphic: conjugation with `R`
      obtain ⟨R₀, S₀, S₂, r1, r2, r3, r4, r5⟩ := REM8.unitProof_REM8.2.2.2.2.2.2.2.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi
      obtain rfl : R₀ = R := Equiv.ext fun v => Subtype.ext ((r1 v).trans (hR v).symm)
      obtain rfl : S₀ = S := Equiv.ext fun v => Subtype.ext ((r2 v).trans (hS v).symm)
      obtain ⟨k, rfl⟩ := r4.2.2.2.2.2.2.1 F hF hFR
      have e1 : S₀ * R₀ = R₀⁻¹ * S₀ := by
        rw [← r4.2.2.1]; exact Equiv.ext fun v => Subtype.ext (by rw [r3, Equiv.Perm.mul_apply, r2, r1]; rfl)
      have e2 : R₀ * (R₀⁻¹ * (R₀ ^ k * S₀)) = R₀ * (R₀ ^ k * S₀) * R₀ := by
        rw [mul_inv_cancel_left, mul_assoc, mul_assoc, e1, ← mul_assoc (R₀ ^ k), ← zpow_neg_one, ← zpow_add, ← mul_assoc, ← zpow_one_add]; congr 2; ring
      obtain ⟨hw, r5, -⟩ := r5 w
      have mpe : ∀ (G : Equiv.Perm (Vt Q)) (v) (hv : v ∈ verts (cpf Q.cs Q.chi)), REFLX.mp Q G w v = (G ⟨act Q.cs w v, hw v hv⟩).1 := fun G v hv => by
        unfold REFLX.mp; rw [dif_pos (hw v hv)]
      have iso : SimpIso (KF Q (R₀⁻¹ * (R₀ ^ k * S₀)) w) (KF Q (R₀ * (R₀ ^ k * S₀)) w) := by
        refine (F56.orbit_conj (cpf Q.cs Q.chi) (F16.cpf_isComplex Q.cs Q.chi) (Rx Q.chi) _ _ (by simpa using F56.Rot.iterate_rx_isSimpAut Q 1) (fun v hv => ?_) fun v hv => ?_).2
        · rw [mpe _ v hv]; exact Subtype.prop _
        · have hv' : Rx Q.chi v ∈ verts (cpf Q.cs Q.chi) := by have := (R₀ ⟨v, hv⟩).2; rwa [hR] at this
          rw [mpe _ v hv, mpe _ _ hv', ← hR, ← Equiv.Perm.mul_apply, e2, Equiv.Perm.mul_apply]
          congr 2
          refine Subtype.ext ?_
          rw [r5 R₀ hR0 ⟨v, hv⟩]
          change act Q.cs w (R₀ ⟨v, hv⟩).1 = _
          rw [hR]
      obtain ⟨a⟩ := m2 i
      obtain ⟨b⟩ := FUSSRED.simpIso_cohomology iso ((d : ℤ) - 2 - i)
      exact ⟨a.trans b⟩

section Src
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)

include hM in
theorem srx_fpt {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) : SRx χ v = P1C.Fpt χ v := by
  have h := (P7REFL.unitProof_P7REFL ⟨B, M, W, cs, χ, hM⟩).2.1 Refl.SR v hv
  change SRx χ v = _ at h
  rw [h]
  unfold P1C.Fpt
  by_cases hc : ∃ i, χ.colour i = true ∧ v.root = -simpleRoot i
  · exact (if_pos hc).trans (if_pos hc).symm
  · exact (if_neg hc).trans (if_neg hc).symm

theorem neg_neg' (v : CPFVtx B) : P1C.negV (P1C.negV v) = v := by unfold P1C.negV; simp

theorem swap2 : P1C.swapC (P1C.swapC χ) = χ := by
  cases χ; unfold P1C.swapC; simp

include hM in
theorem sx_fpt {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) : Sx χ v = P1C.negV (P1C.Fpt (P1C.swapC χ) (P1C.negV v)) := by
  classical
  have h := (P7REFL.unitProof_P7REFL ⟨B, M, W, cs, χ, hM⟩).2.1 Refl.S v hv
  change Sx χ v = _ at h
  rw [h]
  unfold P1C.Fpt
  have e : (∃ j, (P1C.swapC χ).colour j = true ∧ (P1C.negV v).root = -simpleRoot j) ↔ ∃ i, χ.colour i = false ∧ v.root = -simpleRoot i := by
    constructor
    · rintro ⟨j, h1, h2⟩; exact ⟨j, by simpa [P1C.swapC] using h1, h2⟩
    · rintro ⟨j, h1, h2⟩; exact ⟨j, by simpa [P1C.swapC] using h1, h2⟩
  by_cases hc : ∃ i, χ.colour i = false ∧ v.root = -simpleRoot i
  · rw [if_pos (e.2 hc), neg_neg']; exact if_pos hc
  · rw [if_neg (fun h => hc (e.1 h)), HXP1CAux.swap_prod]
    refine (if_neg hc).trans ?_
    unfold P1C.negV; simp [P7REFL.fixCls]
end Src

theorem vext {B : Type} {u v : CPFVtx B} (h1 : u.root = v.root) (h2 : u.pt = v.pt) : u = v := by
  cases u; cases v; simp only at h1 h2; rw [h1, h2]

theorem srcmaps_proof : SRCMAPS := by
  intro B W _ _ M _ _ cs hM χ
  classical
  refine ⟨?_, fun χ' => ?_⟩
  · obtain ⟨-, -, Φ, ⟨-, b2, b3, b4⟩, c1, ⟨n1, -, n3⟩, -⟩ := P3P214N.unitProof_P3P214N B W M cs hM χ
    have fv : ∀ (χ : Bicolouring cs) {s} (_ : s ∈ cpf cs χ) {v} (_ : v ∈ s), v ∈ verts (cpf cs χ) := fun χ s hs v hv =>
      Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨s, hs, hv⟩, (F16.cpf_isComplex cs χ).2 s hs _ (Finset.singleton_subset_iff.2 hv)⟩
    have hR : ∀ (χ : Bicolouring cs), ∀ v ∈ verts (cpf cs χ), Rx χ v = Sx χ (SRx χ v) := fun χ v hv =>
      (((REM6.unitProof_REM6.1 B W M cs χ hM).1.2.1).2.2.2.1 v hv).1
    have hSS : ∀ (χ : Bicolouring cs), ∀ v ∈ verts (cpf cs χ), Sx χ (Sx χ v) = v := fun χ v hv => ((P7REFL.unitProof_P7REFL ⟨B, M, W, cs, χ, hM⟩).2.2.1 Refl.S).2.1 v hv
    have hSS' : ∀ (χ : Bicolouring cs), ∀ v ∈ verts (cpf cs χ), SRx χ (SRx χ v) = v := fun χ v hv => ((P7REFL.unitProof_P7REFL ⟨B, M, W, cs, χ, hM⟩).2.2.1 Refl.SR).2.1 v hv
    have mS : ∀ (χ : Bicolouring cs), ∀ v ∈ verts (cpf cs χ), Sx χ v ∈ verts (cpf cs χ) := fun χ v hv => F52.Shared.sx_mem_verts ⟨B, M, W, cs, χ, hM⟩ hv
    have mSR : ∀ (χ : Bicolouring cs), ∀ v ∈ verts (cpf cs χ), SRx χ v ∈ verts (cpf cs χ) := fun χ v hv => mS χ _ (F52.Shared.rx_mem_verts ⟨B, M, W, cs, χ, hM⟩ hv)
    have nn : ∀ s : Finset (CPFVtx B), (s.image P1C.negV).image P1C.negV = s := fun s => by
      rw [Finset.image_image]; conv_rhs => rw [← Finset.image_id (s := s)]
      exact Finset.image_congr fun v _ => neg_neg' v
    have hs : ∀ x ∈ P1B.cpfJV cs χ, Φ (P1C.sJV χ x) = (Φ x).image (Sx χ) := fun x hx => by
      rw [← nn (Φ (P1C.sJV χ x)), (n3 x hx).2, Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun v hv => (sx_fpt cs hM χ (fv χ (b2.1 hx) hv)).symm
    have hsr : ∀ x ∈ P1B.cpfJV cs χ, Φ (P1C.srJV χ x) = (Φ x).image (SRx χ) := fun x hx => by
      rw [(c1 x hx).2]; exact Finset.image_congr fun v hv => (srx_fpt cs hM χ (fv χ (b2.1 hx) hv)).symm
    have hn : ∀ x ∈ P1B.cpfJV cs χ, (Φ x).image P1C.negV ∈ cpf cs (P1C.swapC χ) := fun x hx => n1.1 (b2.1 hx)
    have ks : ∀ x ∈ P1B.cpfJV cs χ, (Φ (P1C.sJV χ x)).image P1C.negV = ((Φ x).image P1C.negV).image (SRx (P1C.swapC χ)) := fun x hx => by
      rw [(n3 x hx).2]; exact Finset.image_congr fun v hv => (srx_fpt cs hM _ (fv _ (hn x hx) hv)).symm
    have ksr : ∀ x ∈ P1B.cpfJV cs χ, (Φ (P1C.srJV χ x)).image P1C.negV = ((Φ x).image P1C.negV).image (Sx (P1C.swapC χ)) := fun x hx => by
      rw [(c1 x hx).2, Finset.image_image, Finset.image_image]
      refine Finset.image_congr fun v hv => ?_
      simp only [Function.comp]
      rw [sx_fpt cs hM _ (fv _ (hn x hx) (Finset.mem_image_of_mem _ hv)), neg_neg', swap2]
    refine ⟨Φ, ⟨b2, b3, fun u x hx => (b4 u x hx).2⟩, fun x hx => ⟨(n3 x hx).1, (c1 x hx).1, hs x hx, hsr x hx, ?_⟩, n1.comp b2, fun x hx => ⟨ks x hx, ksr x hx, ?_⟩⟩
    · rw [hs _ (c1 x hx).1, hsr x hx, Finset.image_image]
      exact Finset.image_congr fun v hv => (hR χ v (fv χ (b2.1 hx) hv)).symm
    · rw [ks _ (c1 x hx).1, ksr x hx, Finset.image_image, Finset.image_image]
      conv_rhs => rw [← Finset.image_id (s := (Φ x).image P1C.negV)]
      refine Finset.image_congr fun v hv => ?_
      have hv' := fv _ (hn x hx) hv
      simp only [Function.comp, id]
      rw [hR _ _ (mSR _ _ (mS _ _ hv')), hSS' _ _ (mS _ _ hv'), hSS _ _ hv']
  · obtain ⟨R, S₁, S₂, h1, h2, h3, h4, -⟩ := REM8.unitProof_REM8.2.2.2.2.2.2.2.1 B W M cs hM χ'
    have e1 : S₂ = S₁ * R := Equiv.ext fun v => Subtype.ext (by rw [h3, Equiv.Perm.mul_apply, h2, h1]; rfl)
    have e2 : S₁ * S₂ = R := by rw [e1, ← mul_assoc, h4.2.1, one_mul]
    have e3 : S₂ * S₁ = R⁻¹ := by rw [h4.2.2.1, mul_assoc, h4.2.1, mul_one]
    refine ⟨R, S₁, S₂, h1, h2, h3, h4, e2, e3, le_antisymm ?_ ?_⟩
    · rw [Subgroup.closure_le]
      rintro _ (rfl | rfl)
      · exact Subgroup.subset_closure (by simp)
      · rw [e1]; exact mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
    · rw [Subgroup.closure_le]
      rintro _ (rfl | rfl)
      · rw [← e2]; exact mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
      · exact Subgroup.subset_closure (by simp)

theorem compr_proof : COMPR := by
  intro B W _ _ M _ _ cs hM χ ω hω st hst RC
  obtain ⟨k, hk⟩ := F78.decorationExists_glue B W M cs hM χ
  obtain ⟨N1, ⟨N2, -, -⟩, -, N4, -⟩ := FANJOIN.unitProof_FANJOIN.1 B W M cs hM χ ω hω st hst k hk
  obtain ⟨L1, -, L3, -, -⟩ := FANJOIN.unitProof_FANJOIN.2.2.1 B W M cs hM χ ω hω st hst
  have cc : ∀ y, F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) y) = y := fun y => by
    rw [← rmul, sqf, rone]
  have hinj : ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, FANJOIN.lamb χ ω a = FANJOIN.lamb χ ω b → a = b := fun a ha b hb h => by
    have h1 : xv χ a = xv χ b := by rw [FANJOIN.xv_lam cs χ hM hω hst ha, FANJOIN.xv_lam cs χ hM hω hst hb, h]
    obtain ⟨l1, l2, -⟩ := (REM6.unitProof_REM6.1 B W M cs χ hM).1.1
    rw [(l1 a).1, (l1 b).1] at h1
    exact l2 (by rw [← cc (P6V.lpt χ a), h1, cc])
  -- the values of the library map
  have core : ∀ v ∈ verts (cpf cs χ), ∀ x, Pl χ x → 0 ≤ x.1 → x.1 ≤ χ.order + 1 → v.root = FANJOIN.bt χ x →
      (∃ g : W, v = FANJOIN.cl χ st x (F16.CoxeterSystem.geometricRepresentation cs g (ll χ ω x))) ∧ (Rx χ v).root ∈ aPos cs ∧
        (x.1 ≤ (χ.order : ℤ) - 1 → FANJOIN.lamb χ ω (Rx χ v).root = F16.CoxeterSystem.geometricRepresentation cs (gam χ) (FANJOIN.lamb χ ω v.root) ∧ (Rx χ v).pt = v.pt) ∧
        ((χ.order : ℤ) ≤ x.1 → FANJOIN.lamb χ ω (Rx χ v).root = -FANJOIN.lamb χ ω v.root ∧ (Rx χ v).pt = -v.pt) := fun v hv x hx h0 h1 hr => by
    obtain ⟨-, g, hg⟩ := (N2 v).1 hv
    rw [hr, ← L3 x hx h0 h1] at hg
    have ev : v = FANJOIN.cl χ st x (F16.CoxeterSystem.geometricRepresentation cs g (ll χ ω x)) := by
      rw [(N1 x hx _).1 h0 h1]; exact vext hr hg
    have r1 := (N4 x hx g _ rfl).1
    rw [← ev, ← hg] at r1
    have mem : (Rx χ v).root ∈ aPos cs := ((N2 _).1 (F52.Shared.rx_mem_verts ⟨B, M, W, cs, χ, hM⟩ hv)).1
    have le := fun z hz => (FANPLACE.unitProof_FANPLACE.2.1 B W M cs hM χ ω hω st hst z z hz hz).2.1.1
    refine ⟨⟨g, ev⟩, mem, fun ht => ?_, fun ht => ?_⟩
    · have h2 : Pl χ (x.1 + 2, x.2) := by unfold Pl at hx ⊢; dsimp only; rw [hx]; congr 1; rw [eq_iff_iff]; constructor <;> intro <;> omega
      rw [(N1 _ h2 _).1 (by dsimp only; omega) (by dsimp only; omega)] at r1
      refine ⟨?_, by rw [r1]⟩
      rw [r1, hr]
      dsimp only
      rw [← L3 _ h2 (by dsimp only; omega) (by dsimp only; omega), ← L3 x hx h0 h1]
      exact (le x hx).2.2.2.1
    · have h2 : Pl χ (x.1 - χ.order, st x.2) := (stark_proof B W M cs hM χ st hst _ fun _ => rfl).2.2.2.2.2.1 (x.1 - χ.order) |>.1 (by simpa using hx)
      have e : ((x.1 + 2, x.2) : ℤ × B) = (x.1 - χ.order + χ.order + 2, st (st x.2)) := by
        rw [(FANPLACE.unitProof_FANPLACE.1 B W M cs hM χ ω hω st hst).2.2.2.2.1 x.2]; congr 1; ring
      have r2 := (N1 _ h2 (-v.pt)).2
      rw [neg_neg, ← e, ← r1, (N1 _ h2 _).1 (by dsimp only; omega) (by dsimp only; omega)] at r2
      refine ⟨?_, by rw [r2]⟩
      have l2 := (le _ h2).2.2.2.2.2
      rw [← e, (le x hx).2.2.2.1] at l2
      have l3 : ll χ ω (x.1 - χ.order, st x.2) = -ll χ ω x := by
        have := congrArg (F16.CoxeterSystem.geometricRepresentation cs (gam χ)⁻¹) l2
        rw [map_neg, ← rmul, ← rmul, inv_mul_cancel, rone, rone] at this
        rw [this, neg_neg]
      rw [r2, hr]; dsimp only
      rw [← L3 _ h2 (by dsimp only; omega) (by dsimp only; omega), ← L3 x hx h0 h1, l3]
  have win : ∀ v ∈ verts (cpf cs χ), ∃ x, Pl χ x ∧ 0 ≤ x.1 ∧ x.1 ≤ χ.order + 1 ∧ v.root = FANJOIN.bt χ x := fun v hv => by
    obtain ⟨x, ⟨h1, h2, h3⟩, h4⟩ := L1.2.2 ((N2 v).1 hv).1
    exact ⟨x, h1, h2, h3, h4.symm⟩
  constructor
  · intro h x hx g
    have hv : FANJOIN.cl χ st x (F16.CoxeterSystem.geometricRepresentation cs g (ll χ ω x)) ∈ verts (cpf cs χ) :=
      ((FANJOIN.unitProof_FANJOIN.1 B W M cs hM χ ω hω st hst k hk).2.1.2.2 _).2 ⟨x, hx, g, rfl⟩
    rw [← (N4 x hx g _ rfl).1]
    generalize FANJOIN.cl χ st x (F16.CoxeterSystem.geometricRepresentation cs g (ll χ ω x)) = v at hv
    obtain ⟨z, z1, z2, z3, z4⟩ := win v hv
    obtain ⟨-, a1, a2, a3⟩ := core v hv z z1 z2 z3 z4
    obtain ⟨b1, b2, b3⟩ := h v hv z z1 z2 z3 z4
    rcases le_or_gt (χ.order : ℤ) z.1 with ht | ht
    · exact vext (hinj _ b1 _ a1 ((b3 ht).1.trans (a3 ht).1.symm)) ((b3 ht).2.trans (a3 ht).2.symm)
    · exact vext (hinj _ b1 _ a1 ((b2 (by omega)).1.trans (a2 (by omega)).1.symm)) ((b2 (by omega)).2.trans (a2 (by omega)).2.symm)
  · intro h v hv x hx h0 h1 hr
    obtain ⟨⟨g, hg⟩, c⟩ := core v hv x hx h0 h1 hr
    have e : RC v = Rx χ v := by rw [hg, h x hx g, (N4 x hx g _ rfl).1]
    rw [e]; exact c

end PE5

section PE6
open F1 F16 F74 F18 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSPL FUSSLEM FUSSRED EXA3
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

theorem ev_poly : ∀ m ∈ pm {0, 1, 2}, ∃ c : Fin 4, ums m = (![{0, 1, 2}, {0, 2, 5}, {2, 3, 5}, {3, 4, 5}] : Fin 4 → Finset (ZMod 6)) c := by decide +kernel

theorem ev_poly' : ∀ c : Fin 4, msk ((![{0, 1, 2}, {0, 2, 5}, {2, 3, 5}, {3, 4, 5}] : Fin 4 → Finset (ZMod 6)) c) ∈ pm {0, 1, 2} := by decide +kernel

theorem ev_perm : ∀ a ∈ pm {0, 1, 2}, ∀ b ∈ pm {0, 1, 2}, ∀ c ∈ pm {0, 1, 2}, ∀ d ∈ pm {0, 1, 2}, cnd {0, 1, 2} ![a, b, c, d] →
    ∃ g : Equiv.Perm (Fin 4), ∀ z, (![a, b, c, d] : Fin 4 → ℕ) z = msk ((![{0, 1, 2}, {0, 2, 5}, {2, 3, 5}, {3, 4, 5}] : Fin 4 → Finset (ZMod 6)) (g⁻¹ z)) := by decide +kernel

theorem ev_cnd : ∀ g : Equiv.Perm (Fin 4), cnd {0, 1, 2} (fun z => msk ((![{0, 1, 2}, {0, 2, 5}, {2, 3, 5}, {3, 4, 5}] : Fin 4 → Finset (ZMod 6)) (g⁻¹ z))) := by decide +kernel

theorem ev_cok : cok {0, 1, 2} := by decide +kernel

theorem ev_ldd : ∀ g : Equiv.Perm (Fin 4), ldd {dg (0, 1), dg (1, 0), dg (1, 2)} (fun z => (![{0, 1, 2}, {0, 2, 5}, {2, 3, 5}, {3, 4, 5}] : Fin 4 → Finset (ZMod 6)) (g⁻¹ z)) =
    {ldg (0, 1) (({0, 1} : Finset (Fin 4)).image g), ldg (1, 0) (({0} : Finset (Fin 4)).image g), ldg (1, 2) (({0, 1, 2} : Finset (Fin 4)).image g)} := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem labtwf_proof : LABTWF := by
  classical
  rintro cs χ h3 C A 𝒟 T rfl rfl h𝒟 rfl
  have e𝒟 : 𝒟 = {dg (0, 1), dg (1, 0), dg (1, 2)} := by rw [h𝒟]; decide +kernel
  have eK : 𝒟 = ({0, 1, 2} : Finset (Fin 9)).image dgp := by rw [e𝒟, ev_e]
  have eC : (Finset.univ.image ![((0, 1) : ℤ × Fin 3), (1, 0), (1, 2)]) = {(0, 1), (1, 0), (1, 2)} := by decide +kernel
  obtain ⟨-, H, -⟩ := unitProof_EXA3.2.2.2.1
  obtain ⟨-, c1, -⟩ := H cs χ h3
  obtain ⟨D, d1, -, d2, d3, -, -⟩ := unitProof_EXA3.2.2.1 cs χ h3
  obtain ⟨-, -, -, -, -, -, -, v1, v2, v3, -⟩ := unitProof_EXA3.2.1.2.2 cs χ h3
  have ldis : ∀ t, LDis 𝒟 t ↔ ∃ g : Equiv.Perm (Fin 4), t = fun c => (![{0, 1, 2}, {0, 2, 5}, {2, 3, 5}, {3, 4, 5}] : Fin 4 → Finset (ZMod 6)) (g⁻¹ c) := fun t => by
    rw [eK, ldis_iff]
    constructor
    · rintro ⟨-, h1, h2⟩
      obtain ⟨g, hg⟩ := ev_perm _ (h1 0) _ (h1 1) _ (h1 2) _ (h1 3) (by rw [vec4 fun c => msk (t c)]; exact h2)
      rw [vec4 fun c => msk (t c)] at hg
      exact ⟨g, funext fun c => msk_inj (hg c)⟩
    · rintro ⟨g, rfl⟩
      exact ⟨ev_cok, fun c => ev_poly' _, ev_cnd g⟩
  have pls : ∀ i, IsPl χ (![((0, 1) : ℤ × Fin 3), (1, 0), (1, 2)] i) := fun i => by fin_cases i; exacts [pl_P h3 0, pl_P h3 1, pl_P h3 2]
  have crds : ∀ (g : Equiv.Perm (Fin 4)) i, ((![{0, 1}, {0}, {0, 1, 2}] : Fin 3 → Finset (Fin 4)) i |>.image g).card = ((![((0, 1) : ℤ × Fin 3), (1, 0), (1, 2)] i).2 : ℕ) + 1 := by decide +kernel
  -- the vertices
  choose v hv using fun (g : Equiv.Perm (Fin 4)) i => (d1 _ (pls i) _ (crds g i)).1
  have hD : ∀ (g : Equiv.Perm (Fin 4)) i u, IsCl χ u (![((0, 1) : ℤ × Fin 3), (1, 0), (1, 2)] i) ((![{0, 1}, {0}, {0, 1, 2}] : Fin 3 → Finset (Fin 4)) i |>.image g) → D u = ldg (![((0, 1) : ℤ × Fin 3), (1, 0), (1, 2)] i) ((![{0, 1}, {0}, {0, 1, 2}] : Fin 3 → Finset (Fin 4)) i |>.image g) :=
    fun g i u hu => (d1 _ (pls i) _ (crds g i)).2 u hu
  have hv' : ∀ (g : Equiv.Perm (Fin 4)) i u, IsCl χ u (![((0, 1) : ℤ × Fin 3), (1, 0), (1, 2)] i) ((![{0, 1}, {0}, {0, 1, 2}] : Fin 3 → Finset (Fin 4)) i |>.image g) ↔ u = v g i := fun g i u =>
    ⟨fun h => d2.2.1 h.1 (hv g i).1 ((hD g i u h).trans (hD g i _ (hv g i)).symm), fun h => h ▸ hv g i⟩
  have im : ∀ g, (Finset.univ.image (v g)).image D = ldd 𝒟 fun c => (![{0, 1, 2}, {0, 2, 5}, {2, 3, 5}, {3, 4, 5}] : Fin 4 → Finset (ZMod 6)) (g⁻¹ c) := fun g => by
    rw [e𝒟, ev_ldd g, Finset.image_image]
    ext L
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      rw [hD g i _ (hv g i)]; fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, hD g 0 _ (hv g 0)⟩
      · exact ⟨1, hD g 1 _ (hv g 1)⟩
      · exact ⟨2, hD g 2 _ (hv g 2)⟩
  have vinj : ∀ g, Function.Injective (v g) := fun g i j h => by
    have h1 := (hD g i _ (hv g i)).symm.trans ((congrArg D h).trans (hD g j _ (hv g j)))
    have h2 : dg (![((0, 1) : ℤ × Fin 3), (1, 0), (1, 2)] i) = dg (![((0, 1) : ℤ × Fin 3), (1, 0), (1, 2)] j) := by rw [dg_ldg, dg_ldg, h1]
    clear h h1; revert i j; decide +kernel
  have fc : ∀ g, Finset.univ.image (v g) ∈ cpfL cs χ 1 := fun g => by
    obtain ⟨f, hf, he⟩ := (d3 _).2 ⟨𝒟, _, (ldis _).2 ⟨g, rfl⟩, rfl⟩
    have hsub : ∀ s ∈ cpfL cs χ 1, ∀ u ∈ s, u ∈ verts (cpfL cs χ 1) := fun s hs u hu => (ROTHOM.mem_verts_iff (isC h3)).2 ((isC h3).2 s hs _ (Finset.singleton_subset_iff.2 hu))
    have : f = Finset.univ.image (v g) := by
      ext u
      constructor
      · intro hu
        have h1 : D u ∈ (Finset.univ.image (v g)).image D := by rw [im g, he]; exact Finset.mem_image_of_mem _ hu
        obtain ⟨u', h2, h3'⟩ := Finset.mem_image.1 h1
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h2
        rw [← d2.2.1 (hv g i).1 (hsub f hf u hu) h3']; exact h2
      · intro hu
        have h1 : D u ∈ f.image D := by rw [← he, ← im g]; exact Finset.mem_image_of_mem _ hu
        obtain ⟨u', h2, h3'⟩ := Finset.mem_image.1 h1
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
        rw [← d2.2.1 (hsub f hf u' h2) (hv g i).1 h3']; exact h2
    rw [← this]; exact hf
  have tinj : Function.Injective fun g : Equiv.Perm (Fin 4) => fun c => (![{0, 1, 2}, {0, 2, 5}, {2, 3, 5}, {3, 4, 5}] : Fin 4 → Finset (ZMod 6)) (g⁻¹ c) := by
    have hT : Function.Injective (![{0, 1, 2}, {0, 2, 5}, {2, 3, 5}, {3, 4, 5}] : Fin 4 → Finset (ZMod 6)) := by decide +kernel
    exact fun g g' h => inv_injective (Equiv.ext fun c => hT (congrFun h c))
  refine ⟨by rw [eC]; exact c1, fun i => ?_, fun X => ?_, D, d2.2.1, fun x hx A' hA' u hu => (d1 x hx A' hA').2 u hu, fun g => Finset.univ.image (v g), fun g => ⟨?_, fun u => ?_⟩, fun g => ⟨(ldis _).2 ⟨g, rfl⟩, im g⟩, ldis, fun g g' h => ?_, ?_⟩
  · fin_cases i; exacts [v1, v2, v3]
  · rw [eK, poly_iff]
    constructor
    · intro h
      obtain ⟨c, hc⟩ := ev_poly _ h
      exact ⟨c, by rw [← hc, ums_msk]⟩
    · rintro ⟨c, rfl⟩; exact ev_poly' c
  · refine F1.Glue.mem_facets_iff.2 ⟨fc g, fun t ht hst => Finset.eq_of_subset_of_card_le hst ?_⟩
    rw [Finset.card_image_of_injective _ (vinj g), Finset.card_univ, Fintype.card_fin]
    exact ((unitProof_EXA3.2.2.2.2.2.1 cs χ h3 1).1).2.2.2.2 t ht
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, hv']
    exact ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩
  · have h1 := congrArg (fun s => s.image D) h
    simp only [im] at h1
    exact tinj ((unitProof_EXA3.2.2.1 cs χ h3).choose_spec.2.2.2.2.1 _ _ _ _ ((ldis _).2 ⟨g, rfl⟩) ((ldis _).2 ⟨g', rfl⟩) h1).2
  · have b : Set.BijOn (fun g : Equiv.Perm (Fin 4) => fun c => (![{0, 1, 2}, {0, 2, 5}, {2, 3, 5}, {3, 4, 5}] : Fin 4 → Finset (ZMod 6)) (g⁻¹ c)) Set.univ {t | LDis 𝒟 t} :=
      ⟨fun g _ => (ldis _).2 ⟨g, rfl⟩, tinj.injOn, fun t ht => by obtain ⟨g, rfl⟩ := (ldis t).1 ht; exact ⟨g, trivial, rfl⟩⟩
    refine ⟨b, ?_⟩
    rw [← b.image_eq, Set.ncard_image_of_injective _ tinj, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl

end PE6

section PE7
open F1 F16 F74 F18 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSPL FUSSLEM FUSSRED EXA3
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

/-- the vertex map `(a, y) ↦ (a, 1, y)` carries orbit complexes to orbit complexes -/
theorem xfer {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs)
    {T : CPFVtx B → CPFVtx B} {T' : FussVtx B → FussVtx B} (h1 : ∀ v ∈ verts (cpf cs χ), T v ∈ verts (cpf cs χ)) (h2 : ∀ v ∈ verts (cpf cs χ), T' (N3Mixed.jv v) = N3Mixed.jv (T v)) :
    SimpIso (orbitC (cpf cs χ) T) (orbitC (cpfL cs χ 1) T') := by
  classical
  obtain ⟨ji, je, -⟩ := unitProof_EXA3.1 B W M cs hM χ
  have hR : ∀ s ∈ cpf cs χ, ∀ v ∈ s, v ∈ (↑(verts (cpf cs χ)) : Set (CPFVtx B)) := fun s hs v hv =>
    Finset.mem_coe.2 ((ROTHOM.mem_verts_iff (F16.cpf_isComplex cs χ)).2 ((F16.cpf_isComplex cs χ).2 s hs _ (Finset.singleton_subset_iff.2 hv)))
  have e := HXBRGAux.orbitC_image (cpf cs χ) T T' N3Mixed.jv (↑(verts (cpf cs χ)) : Set (CPFVtx B)) hR (fun s hs v hv => h1 v (hR s hs v hv)) ji.injOn (fun s hs v hv => h2 v (hR s hs v hv))
  let em : AtomOf (CPFVtx B) ↪ AtomOf (FussVtx B) := ⟨HXBRGAux.atomMap N3Mixed.jv, fun a b h => by
    cases a; cases b; congr 1; exact Finset.image_injective ji (congrArg AtomOf.val h)⟩
  have e' : orbitC (cpfL cs χ 1) T' = (orbitC (cpf cs χ) T).image (Finset.map em) := by
    rw [← je]
    refine Eq.trans ?_ (e.trans ?_)
    · congr 1
    · refine Finset.ext fun A => ?_
      simp only [Finset.mem_image, Finset.map_eq_image]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, Finset.ext fun x => by simp only [Finset.mem_image]; rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, Finset.ext fun x => by simp only [Finset.mem_image]; rfl⟩
  rw [e']
  exact (F16.Glue.simpIso_iff_F11 _ _).2 (F11.Iso.simpIso_image em _ (F16.orbitC_isComplex _ _ (F16.cpf_isComplex cs χ)))

section Maps
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs)
include hM

theorem jv_vert {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) : N3Mixed.jv v ∈ verts (cpfL cs χ 1) := by
  obtain ⟨-, je, -⟩ := unitProof_EXA3.1 B W M cs hM χ
  rw [ROTHOM.mem_verts_iff (cpf_cx (QQ cs hM χ) (χ := χ) rfl le_rfl), ← je]
  exact Finset.mem_image.2 ⟨{v}, (ROTHOM.mem_verts_iff (F16.cpf_isComplex cs χ)).1 hv, Finset.image_singleton _ _⟩

theorem jv_S {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) : S12 χ 1 false (N3Mixed.jv v) = N3Mixed.jv (Sx χ v) ∧ S12 χ 1 true (N3Mixed.jv v) = N3Mixed.jv (SRx χ v) := by
  let Q : CoxFactor := ⟨B, M, W, cs, χ, hM⟩
  obtain ⟨k, hk⟩ := F78.decorationExists_glue B W M cs hM χ
  obtain ⟨ω, -, hω, -⟩ := (FANCOUNT.unitProof_FANCOUNT B W M cs hM χ).1
  obtain ⟨-, -, -, -, N5⟩ := FANJOIN.unitProof_FANJOIN.1 B W M cs hM χ ω hω _ (VIII1STEP.opp_spec cs) k hk
  have hS := F52.Shared.sx_mem_verts Q hv
  have ry : ∀ u ∈ verts (cpf cs χ), ray χ 1 false (N3Mixed.jv u) = xiRay χ k ⟨false, u⟩ := fun u hu => by
    obtain ⟨-, je, -⟩ := unitProof_EXA3.1 B W M cs hM χ
    have h1 : ({N3Mixed.jv u} : Finset (FussVtx B)) ∈ cpfL cs χ 1 := (ROTHOM.mem_verts_iff (cpf_cx (QQ cs hM χ) (χ := χ) rfl le_rfl)).1 (jv_vert cs hM χ hu)
    obtain ⟨s, hs, h, h5⟩ := N3Mixed.one_face (QQ cs hM χ) (χ := χ) rfl (F44.OptApi.levelsL1_at cs hM χ) (SGINST.two_le_order cs χ hM) hk h1
    obtain ⟨v', hv', h6⟩ := (h _).1 (Finset.mem_singleton_self _)
    rw [← N3Mixed.jv_inj h6]; exact h5 v' hv'
  obtain ⟨U1, U2, -⟩ := FUSSRAY.unitProof_FUSSRAY B W M cs hM χ 1 le_rfl
  have it : ∀ (n : ℕ) (u : FussVtx B), u ∈ verts (cpfL cs χ 1) → (fuR χ 1)^[n] u ∈ verts (cpfL cs χ 1) := fun n => by
    induction n with
    | zero => exact fun u h => h
    | succ n ih => exact fun u h => by rw [Function.iterate_succ_apply]; exact ih _ (U1 u h).2.1
  have hj := jv_vert cs hM χ hv
  have e1 : S12 χ 1 false (N3Mixed.jv v) = N3Mixed.jv (Sx χ v) := by
    have h1 : cj (ray χ 1 false (N3Mixed.jv v)) = ray χ 1 false (S12 χ 1 false (N3Mixed.jv v)) := (U1 _ hj).2.2.2.2.2.1
    have h2 : S12 χ 1 false (N3Mixed.jv v) ∈ verts (cpfL cs χ 1) := it _ _ (U1 _ hj).2.2.1
    refine ((U2 _ h2 false).2 _ (jv_vert cs hM χ hS) false 1 one_pos ?_).2
    rw [one_smul, ← h1, ry _ hv, ry _ hS, (N5 v hv).2.2.2.2.1]; rfl
  refine ⟨e1, ?_⟩
  have hSR : SRx χ v ∈ verts (cpf cs χ) := (N5 v hv).2.2.1
  have e2 : S12 χ 1 true (N3Mixed.jv v) = fuR χ 1 (S12 χ 1 false (N3Mixed.jv v)) := Function.iterate_succ_apply' _ _ _
  have e3 := (unitProof_EXA3.1 B W M cs hM χ).2.2 _ hSR 1 1
  have e4 : rowT χ (1, (1 : W)) (SRx χ v) = Sx χ v := by
    have h := FANGAPB.rowZ_R Q (SRx χ v)
    have h' := FANGAPB.rowZ_nat Q (j := 1) (n := 1) (by simp) 1 hSR
    rw [← h']
    exact h.trans (N5 v hv).2.2.2.2.2.2.1
  rw [e4] at e3
  rw [e2, e1, ← e3]
  exact ((FUSSLEM.unitProof_FUSSLEM.1 B W M cs hM χ 1 le_rfl).2 _ (jv_vert cs hM χ hSR)).1.2

/-- `K_ν` in the two models -/
theorem iso_K (b : Bool) (w : W) : SimpIso (Kfw cs χ (if b then Refl.SR else Refl.S) w) (orbitS (cpfL cs χ 1) {fun v => S12 χ 1 b (fuAct cs w v)}) := by
  let Q : CoxFactor := ⟨B, M, W, cs, χ, hM⟩
  rw [orbitS_singleton]
  have hw : ∀ v ∈ verts (cpf cs χ), act cs w v ∈ verts (cpf cs χ) := fun v hv => F44.Vert.act_mem_verts cs χ w hv
  refine xfer cs hM χ (fun v hv => ?_) fun v hv => ?_
  · cases b
    · exact F52.Shared.sx_mem_verts Q (hw v hv)
    · exact F52.Shared.sx_mem_verts Q (F52.Shared.rx_mem_verts Q (hw v hv))
  · cases b
    · exact (jv_S cs hM χ (hw v hv)).1
    · exact (jv_S cs hM χ (hw v hv)).2

/-- the orbit complex of `R^j ∘ w` in the two models -/
theorem iso_R (j : ℤ) (w : W) : SimpIso (FANGAPB.KZ ⟨B, M, W, cs, χ, hM⟩ (j, w)) (orbitS (cpfL cs χ 1) {thP χ 1 (j, w)}) := by
  let Q : CoxFactor := ⟨B, M, W, cs, χ, hM⟩
  rw [orbitS_singleton]
  refine xfer cs hM χ (fun v hv => FANGAPB.rowZ_mem Q (j, w) hv) fun v hv => ?_
  have h := (unitProof_EXA3.1 B W M cs hM χ).2.2 v hv (FANGAPB.nz Q j) w
  refine Eq.trans ?_ h
  have hp := ((FUSSLEM.unitProof_FUSSLEM.1 B W M cs hM χ 1 le_rfl).2 _ (jv_vert cs hM χ hv)).2.2.2.1
  have hL : (LL χ 1) = (χ.order : ℤ) + 2 := by unfold LL; push_cast; ring
  have e : j = (FANGAPB.nz Q j : ℤ) + (j / ((χ.order : ℤ) + 2)) * LL χ 1 := by
    rw [hL, FANGAPB.nz_cast]; have := Int.emod_add_mul_ediv j ((χ.order : ℤ) + 2); linarith [mul_comm ((χ.order : ℤ) + 2) (j / ((χ.order : ℤ) + 2))]
  conv_lhs => rw [e]
  exact hp _ _ w

theorem ker_AP (j : ℤ) (w : W) : Module.finrank ℂ (LinearMap.ker (AP cs χ 1 (j, w) - 1)) = Module.finrank ℂ (FANGAPB.Eig χ (j, w)) := by
  have e : LinearMap.ker (AP cs χ 1 (j, w) - 1) = FANGAPB.Eig χ (j, w) := by
    ext z
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    unfold FANGAPB.Eig
    rw [Module.End.mem_eigenspace_iff]
    refine ((FUSSLEM.unitProof_FUSSLEM.1 B W M cs hM χ 1 le_rfl).1.1 (j, w) z).trans ?_
    unfold FANGAPB.mu; push_cast; rw [one_mul]
  rw [e]
end Maps

theorem ev_tb1 : ∀ w : Equiv.Perm (Fin 4), (tb 3 3 3 1 1 w = 3 ∧ (tb 6 4 6 0 0 w = tb 5 3 5 1 1 w + 1) ∧ 0 < tb 6 4 6 0 0 w ∧ 0 < tb 12 10 16 0 0 w ∧ (-1 : ℤ) + tb 8 8 12 2 2 w - tb 12 10 16 0 0 w = - tb 5 3 5 1 1 w) ∨
    (tb 3 3 3 1 1 w = 1 ∧ tb 5 3 5 1 1 w = 1 ∧ tb (6, 0, 0) (4, 0, 0) (6, 0, 0) (0, 0, 0) (0, 0, 0) w = (0, 0, 0) ∧ tb (8, 12, 0) (8, 10, 0) (12, 16, 0) (2, 0, 0) (2, 0, 0) w = (2, 0, 0)) := by decide +kernel

end PE7

section PE8
open F1 F16 F74 F18 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSPL FUSSLEM FUSSRED EXA3
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

theorem cnt_F {V : Type} [LinearOrder V] {K : Finset (Finset V)} {F : ℕ × ℕ × ℕ} (h : HasF K F) {n : ℤ} {s : ℕ} (hn : 1 - (F.1 : ℤ) + F.2.1 - F.2.2 = n)
    (hs : (0 < F.2.2 ∧ s = 3) ∨ (F.2.2 = 0 ∧ 0 < F.2.1 ∧ s = 2) ∨ (F.2.2 = 0 ∧ F.2.1 = 0 ∧ 0 < F.1 ∧ s = 1) ∨ (F.2.2 = 0 ∧ F.2.1 = 0 ∧ F.1 = 0 ∧ s = 0)) : ROTLINKS.Cnt K n s := by
  have h0 := h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have ex : ∀ {k f : ℕ}, (K.filter fun A => A.card = k).card = f → 0 < f → ∃ A ∈ K, A.card = k := fun hk hf => by
    obtain ⟨A, hA⟩ := Finset.card_pos.1 (hk ▸ hf)
    exact ⟨A, (Finset.mem_filter.1 hA).1, (Finset.mem_filter.1 hA).2⟩
  have no : ∀ {k f : ℕ}, (K.filter fun A => A.card = k).card = f → f = 0 → ∀ A ∈ K, A.card ≠ k := fun {k f} hk hf A hA hc => by
    rw [hf, Finset.card_eq_zero] at hk
    have h7 : A ∈ K.filter fun A => A.card = k := Finset.mem_filter.2 ⟨hA, hc⟩
    rw [hk] at h7; exact absurd h7 (Finset.notMem_empty _)
  refine ⟨⟨∅, h1⟩, ?_, ?_⟩
  · rw [hasF_sum h0 fun k => ((-1 : ℤ)) ^ k, ← hn]; simp only [nsmul_eq_mul]; ring
  · have up : ∀ {k}, (∃ A ∈ K, A.card = k) → (∀ A ∈ K, A.card ≤ k) → K.sup Finset.card = k := fun ⟨A, hA, hc⟩ hb => le_antisymm (Finset.sup_le hb) (hc ▸ Finset.le_sup (f := Finset.card) hA)
    rcases hs with ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, c, rfl⟩ | ⟨a, b, c, rfl⟩
    · exact up (ex h4 a) h5
    · exact up (ex h3 b) fun A hA => by have := h5 A hA; have := no h4 a A hA; omega
    · exact up (ex h2 c) fun A hA => by have := h5 A hA; have := no h4 a A hA; have := no h3 b A hA; omega
    · exact up ⟨∅, h1, rfl⟩ fun A hA => by have := h5 A hA; have := no h4 a A hA; have := no h3 b A hA; have := no h2 c A hA; omega

theorem dim_of {V : Type} [LinearOrder V] {K : Finset (Finset V)} {s : ℕ} (h : ∅ ∈ K) (hd : dim K = (s : ℤ) - 1) (h0 : s = 0) : K = {∅} := by
  subst h0
  unfold dim at hd
  have h1 : K.sup Finset.card = 0 := by omega
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨h, fun A hA => Finset.card_eq_zero.1 (Nat.le_zero.1 (h1 ▸ Finset.le_sup (f := Finset.card) hA))⟩

theorem tabright_proof : TABRIGHT := by
  classical
  intro cs χ h3 j w s hs
  obtain ⟨-, D⟩ := unitProof_EXA3.2.2.2.2.2.2.1 cs χ h3 w
  obtain ⟨D1, D2⟩ := D j
  rw [← hs] at D1 D2
  have hM := EXA3.irr h3
  have iso : SimpIso _ (KR χ j w) := iso_R cs hM χ j w
  obtain ⟨-, M2, -, M4, M5, -⟩ := FANGAPB.main1_proof ⟨Fin 3, _, _, cs, χ, hM⟩ j w
  have cx : IsComplex (KR χ j w) := ROTCM.orbitS_isComplex (isC h3)
  have cm : IsCM (KR χ j w) := (F16.Glue.simpIso_isCM _ _ iso).1 M4
  have hd : dim (KR χ j w) = (s : ℤ) - 1 := by
    rw [← FUSSLINK.iso_dim M2 cx iso, M5, hs, ker_AP cs hM χ j w]
  have C := ROTLINKS.cmr_of_cm cm hd
  have rk : Module.finrank ℤ (homology (KR χ j w) ((s : ℤ) - 1)) = 5 ^ s := ROTLINKS.rank_of_rchi (h := 4) C (by rw [D1]; norm_num)
  have em : ∅ ∈ KR χ j w := cx.1
  refine ⟨D2, cm, hd, C.2.2.2, C.2.2.1.1, rk, by rw [rk, EXA3.ord h3], fun F hF => ?_, ?_, dim_of em hd⟩
  · have h1 := C.2.1
    rw [rchi_F hF] at h1
    rw [pow_succ]
    have h2 : ((-1 : ℤ) ^ s) * (-1) ^ s = 1 := by rw [← mul_pow]; norm_num
    rw [h1]; linear_combination (-(Module.finrank ℤ (homology (KR χ j w) ((s : ℤ) - 1)) : ℤ)) * h2
  · rw [rk, D2]
    have t : ∀ a b c d e : ℕ, 5 ^ (tb a b c d e w) = tb (5 ^ a) (5 ^ b) (5 ^ c) (5 ^ d) (5 ^ e) w := fun a b c d e => by unfold tb; split_ifs <;> rfl
    split_ifs
    · rw [t]; norm_num
    · rw [t]; norm_num
    · rw [t]; norm_num
    · rfl

theorem ev_tb2 : ∀ w : Equiv.Perm (Fin 4), (tb 3 3 3 1 1 w = 3 ∧ tb (6, 0, 0) (4, 0, 0) (6, 0, 0) (0, 0, 0) (0, 0, 0) w = (tb 5 3 5 1 1 w + 1, 0, 0) ∧
      ∃ v e : ℕ, tb (8, 12, 0) (8, 10, 0) (12, 16, 0) (2, 0, 0) (2, 0, 0) w = (v, e, 0) ∧ 0 < e ∧ e + 1 = v + tb 5 3 5 1 1 w) ∨
    (tb 3 3 3 1 1 w = 1 ∧ tb 5 3 5 1 1 w = 1 ∧ tb (6, 0, 0) (4, 0, 0) (6, 0, 0) (0, 0, 0) (0, 0, 0) w = (0, 0, 0) ∧ tb (8, 12, 0) (8, 10, 0) (12, 16, 0) (2, 0, 0) (2, 0, 0) w = (2, 0, 0)) := by
  intro w; unfold tb; split_ifs <;> simp

theorem cmr_out {V : Type} [LinearOrder V] {K : Finset (Finset V)} {s n : ℕ} (h : ROTLINKS.CMR K s n) :
    Module.Free ℤ (homology K (dim K)) ∧ Module.finrank ℤ (homology K (dim K)) = n ∧ ∀ i, i ≠ dim K → Subsingleton (homology K i) := by
  rw [h.1.2.2]; exact ⟨h.2.2.1.1, h.2.2.1.2.2, h.2.2.2⟩

theorem tableft_proof : TABLEFT := by
  classical
  intro cs χ h3 w d hd
  obtain ⟨D1, -⟩ := unitProof_EXA3.2.2.2.2.2.2.1 cs χ h3 w
  rw [← hd] at D1
  have hM := EXA3.irr h3
  obtain ⟨-, F1, F1', F2, F2', -, -⟩ := unitProof_EXA3.2.2.2.2.2.1 cs χ h3 w
  obtain ⟨-, T2, ⟨-, T3⟩, ⟨-, T4⟩, T5⟩ := FANJOIN.thmC (Fin 3) _ _ cs hM χ w d hd
  have i1 : SimpIso (Kfw cs χ Refl.S w) (KS χ false w) := iso_K cs hM χ false w
  have i2 : SimpIso (Kfw cs χ Refl.SR w) (KS χ true w) := iso_K cs hM χ true w
  have c1 : IsCM (KS χ false w) := (F16.Glue.simpIso_isCM _ _ i1).1 T3
  have c2 : IsCM (KS χ true w) := (F16.Glue.simpIso_isCM _ _ i2).1 T4
  have hF1 := F1'
  have hF2 := F2'
  have gr2 : dim (KS χ true w) = 1 → (P1CONN.gr (KS χ true w) ∅).Connected := fun h => by
    refine (((HXREM1Aux.graphC _ _ c2.1 fun s hs => ?_).1).1 ⟨c2, h⟩).1
    have h1 : s.card ≤ (KS χ true w).sup Finset.card := Finset.le_sup (f := Finset.card) hs
    unfold dim at h; omega
  have w1 : ∀ {α : Type} (a b c d e : α), w = 1 → tb a b c d e w = a := fun a b c d e h => by subst h; unfold tb; exact if_pos (by decide)
  rcases ev_tb2 w with ⟨t1, t2, v, e, t3, t4, t5⟩ | ⟨t1, t2, t3, t4⟩
  · rw [t2] at F1'; rw [t3] at F2'
    have C1 : ROTLINKS.CMR (KS χ false w) 1 (tb 5 3 5 1 1 w) := ROTLINKS.cmr_of_cnt c1 (cnt_F F1' (by push_cast; ring) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Nat.succ_pos _, rfl⟩))))
    have C2 : ROTLINKS.CMR (KS χ true w) 2 (tb 5 3 5 1 1 w) := ROTLINKS.cmr_of_cnt c2 (cnt_F F2' (n := (-1) ^ 2 * ((tb 5 3 5 1 1 w : ℕ) : ℤ)) (by dsimp only; have h9 : (e : ℤ) + 1 = v + ((tb 5 3 5 1 1 w : ℕ) : ℤ) := by { exact_mod_cast t5 }; push_cast; linarith) (Or.inr (Or.inl ⟨rfl, t4, rfl⟩)))
    have d1 : dim (KS χ false w) = 0 := by rw [C1.1.2.2]; norm_num
    have d2 : dim (KS χ true w) = 1 := by rw [C2.1.2.2]; norm_num
    refine ⟨D1, ⟨c1, c2⟩, fun b => ?_, fun _ => ⟨d1, d2, ?_, gr2 d2⟩, fun h => by omega, fun h => ?_⟩
    · cases b
      exacts [cmr_out C1, cmr_out C2]
    · have := (cmr_out C1).2.1; rw [d1] at this
      rw [this, F1'.2.1]
    · rw [w1 _ _ _ _ _ h] at hF2 C1 C2
      have r1 := C1.2.2.1
      have r2 := C2.2.2.1
      rw [show ((1 : ℕ) : ℤ) - 1 = 0 by norm_num] at r1
      rw [show ((2 : ℕ) : ℤ) - 1 = 1 by norm_num] at r2
      haveI := r1.1; haveI := r1.2.1
      have ℓ1 : Nonempty (homology (KS χ false w) 0 ≃ₗ[ℤ] (Fin 5 → ℤ)) := ⟨LinearEquiv.ofFinrankEq _ _ (by rw [r1.2.2]; simp)⟩
      refine ⟨gr2 d2, hF2.2.1, hF2.2.2.1, r2.2.2, ℓ1, ?_⟩
      obtain ⟨a1⟩ := T2 0
      obtain ⟨a2⟩ := (F16.Glue.simpIso_homIso _ _ i1).2 0
      obtain ⟨a3⟩ := FUSSRED.simpIso_cohomology i2 1
      obtain ⟨a4⟩ := ℓ1
      have hd3 : (d : ℤ) - 2 - 0 = 1 := by rw [D1, t1]; norm_num
      rw [hd3] at a1
      exact ⟨a3.symm.trans (a1.symm.trans (a2.trans a4))⟩
  · rw [t3] at F1'; rw [t4] at F2'
    have C1 : ROTLINKS.CMR (KS χ false w) 0 (tb 5 3 5 1 1 w) := ROTLINKS.cmr_of_cnt c1 (cnt_F F1' (by rw [t2]; norm_num) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))))
    have C2 : ROTLINKS.CMR (KS χ true w) 1 (tb 5 3 5 1 1 w) := ROTLINKS.cmr_of_cnt c2 (cnt_F F2' (by rw [t2]; norm_num) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by norm_num, rfl⟩))))
    refine ⟨D1, ⟨c1, c2⟩, fun b => ?_, fun h => by omega, fun h => ⟨hasF_zero F1', F2'.2.1, fun A hA => ?_⟩, fun h => ?_⟩
    · cases b
      exacts [cmr_out C1, cmr_out C2]
    · have h1 : A.card ≤ (KS χ true w).sup Finset.card := Finset.le_sup (f := Finset.card) hA
      have := C2.1.2.2; unfold dim at this; push_cast at this; omega
    · exact absurd (t1.symm.trans (w1 _ _ _ _ _ h)) (by norm_num)

end PE8

section PE9
section
open F1 F16 FUSS P1OF R3EVEN FUSSRAY FUSSLEM VIII11J VIII1STEP
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section Tr
variable {V : Type} [LinearOrder V]

theorem push_congr {K : Finset (Finset V)} {f f' : V → V} (h : ∀ s ∈ K, ∀ v ∈ s, f v = f' v) (n : ℤ) : FANEQV.push K n f = FANEQV.push K n f' := by
  unfold FANEQV.push
  congr 1
  ext t s
  have hs := h s.1 (Finset.mem_filter.1 s.2).1
  rw [Finset.image_congr (fun v hv => hs v hv)]
  have : FANEQV.isg f s.1 = FANEQV.isg f' s.1 := by
    unfold FANEQV.isg
    exact Finset.prod_congr rfl fun x hx => Finset.prod_congr rfl fun y hy => by rw [hs x hx, hs y hy]
  rw [this]

theorem tracez_congr {K : Finset (Finset V)} {f f' : V → V} (h : ∀ s ∈ K, ∀ v ∈ s, f v = f' v) {s d N : ℕ} (H : ROTHOM.TRACEZ K f s d N) : ROTHOM.TRACEZ K f' s d N := by
  unfold ROTHOM.TRACEZ ROTHOM.IndZ at *
  rw [push_congr h] at H; exact H

theorem trace_congr {X : Finset (Finset V)} {K : Finset (Finset (AtomOf V))} (hK : ∀ s ∈ K, ∀ a ∈ s, a.val ∈ X) {f f' : V → V} (h : ∀ s ∈ X, ∀ v ∈ s, f v = f' v) (hc : IsComplex K)
    {s d N : ℕ} (H : ROTHOM.TRACE K f s d N) : ROTHOM.TRACE K f' s d N := by
  have hi : ∀ s ∈ K, ∀ a ∈ s, a.val.image f = a.val.image f' := fun s hs a ha => Finset.image_congr fun v hv => h _ (hK s hs a ha) v hv
  have hA : ∀ γ, ROTHOM.ActsBy K f γ ↔ ROTHOM.ActsBy K f' γ := fun γ => forall_congr' fun a => by
    rw [hi {a.1} ((ROTHOM.mem_verts_iff hc).1 a.2) a.1 (Finset.mem_singleton_self _)]
  obtain ⟨h1, h2, h3⟩ := H
  exact ⟨tracez_congr (fun s hs a ha => by unfold ROTHOM.imA; rw [hi s hs a ha]) h1, by obtain ⟨γ, hγ⟩ := h2; exact ⟨γ, (hA γ).1 hγ⟩, fun γ hγ => h3 γ ((hA γ).2 hγ)⟩
end Tr

section Main
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m)

include hM hm in
theorem cxL : IsComplex (cpfL cs χ m) := cpf_cx (QQ cs hM χ) (χ := χ) rfl hm

include hM hm in
theorem maps_v {v : FussVtx B} (hv : v ∈ verts (cpfL cs χ m)) :
    (thP χ m (1, 1) (fuR χ m v) = v ∧ fuR χ m (thP χ m (1, 1) v) = v) ∧
      (∀ p q : ℤ × W, thP χ m q v ∈ verts (cpfL cs χ m) ∧ thP χ m (p.1 + q.1, p.2 * q.2) v = thP χ m p (thP χ m q v)) ∧ (∀ w : W, thP χ m (0, w) v = fuAct cs w v) :=
  let h := (FUSSLEM.unitProof_FUSSLEM.1 B W M cs hM χ m hm).2 v hv
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- `R` is the inverse of the rotation of the library -/
def IsInv (χ : Bicolouring cs) (m : ℕ) (R : Equiv.Perm (VS (cpfL cs χ m))) : Prop := ∀ v, (R v).1 = thP χ m (1, 1) v.1

include hM in
theorem inv_rp (hm2 : 2 ≤ m) {st : B → B} (hst : A3EASY.IsStar χ st) {p : (B →₀ ℝ) × ℕ → ℤ × B} (hp : ∀ a ∈ labelsM cs m, VIII11M.PlOf χ m a (p a)) {R : Equiv.Perm (VS (cpfL cs χ m))}
    (hR : IsRp χ st m p R) : IsInv χ m R := fun v => by
  have hm : 1 ≤ m := by omega
  obtain rfl := (R_uniq hM χ hst hp hm2 R).1 hR
  have h1 : (Pf cs χ m ((Pf cs χ m)⁻¹ v)).1 = v.1 := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  rw [Pf_val hM χ hm2] at h1
  rw [← h1, (maps_v hM χ hm ((Pf cs χ m)⁻¹ v).2).1.1]

include hM hm in
theorem inv_rr : (∃! R, IsRr χ m R) ∧ ∀ R, IsRr χ m R → IsInv χ m R := by
  obtain ⟨R0, S0, h1, -, -, -, -, -, -, h2, -⟩ := REM8.unitProof_REM8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 B W M cs hM χ m hm
  have hI : IsInv χ m R0 := fun v => by
    have h3 := h2 (R0 v)
    rw [show (R0⁻¹ (R0 v)) = v from Equiv.symm_apply_apply _ _] at h3
    rw [h3, (maps_v hM χ hm (R0 v).2).1.1]
  have hu : ∀ R, IsRr χ m R → R = R0 := fun R hR => Equiv.ext fun v => Subtype.ext
    (((FUSSRAY.unitProof_FUSSRAY B W M cs hM χ m hm).2.1 _ (R v).2 false).2 _ (R0 v).2 false 1 one_pos (by rw [one_smul, ← hR v false, ← h1 v false])).2
  exact ⟨⟨R0, h1, hu⟩, fun R hR => hu R hR ▸ hI⟩

include hM hm in
theorem inv_pw {R : Equiv.Perm (VS (cpfL cs χ m))} (hR : IsInv χ m R) (j : ℤ) (v : VS (cpfL cs χ m)) : ((R ^ j) v).1 = thP χ m (j, 1) v.1 := by
  have hT : ∀ (p q : ℤ) (u : VS (cpfL cs χ m)), thP χ m (p + q, 1) u.1 = thP χ m (p, 1) (thP χ m (q, 1) u.1) := fun p q u => by
    have := ((maps_v hM χ hm u.2).2.1 (p, 1) (q, 1)).2; simpa using this
  have h0 : ∀ u : VS (cpfL cs χ m), thP χ m (0, 1) u.1 = u.1 := fun u => by
    rw [(maps_v hM χ hm u.2).2.2]; unfold fuAct; simp
  have hi : ∀ u, (R⁻¹ u).1 = thP χ m (-1, 1) u.1 := fun u => by
    have h1 := hR (R⁻¹ u)
    rw [show R (R⁻¹ u) = u from Equiv.apply_symm_apply _ _] at h1
    rw [h1, ← hT]; exact (h0 _).symm
  induction j using Int.induction_on generalizing v with
  | zero => rw [zpow_zero]; exact (h0 v).symm
  | succ j ih => rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hR, ← hT]
  | pred j ih => rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, hi, ← hT]; rfl

include hM hm in
theorem th_comp {v : FussVtx B} (hv : v ∈ verts (cpfL cs χ m)) (j : ℤ) (w : W) : thP χ m (j, 1) (fuAct cs w v) = thP χ m (j, w) v := by
  have h1 := ((maps_v hM χ hm hv).2.1 (j, 1) (0, w)).2
  rw [(maps_v hM χ hm hv).2.2] at h1
  rw [← h1]; simp

include hM hm in
theorem act_v {v : FussVtx B} (hv : v ∈ verts (cpfL cs χ m)) (w : W) : fuAct cs w v ∈ verts (cpfL cs χ m) := by
  rw [← (maps_v hM χ hm hv).2.2 w]; exact ((maps_v hM χ hm hv).2.1 (0, 1) (0, w)).1

include hM hm in
theorem isRw_iff {R : Equiv.Perm (VS (cpfL cs χ m))} (hR : IsInv χ m R) {q : ℤ × W} {θ : Equiv.Perm (VS (cpfL cs χ m))} : IsRw χ m R q θ ↔ ∀ v, (θ v).1 = thP χ m q v.1 := by
  constructor
  · intro h v
    rw [h v ⟨_, act_v hM χ hm v.2 q.2⟩ rfl, inv_pw hM χ hm hR]; exact th_comp hM χ hm v.2 _ _
  · intro h v u hu
    rw [h, inv_pw hM χ hm hR, hu]; exact (th_comp hM χ hm v.2 _ _).symm

include hM hm in
theorem isRes_iff {R : Equiv.Perm (VS (cpfL cs χ m))} (hR : IsInv χ m R) {Y : Submodule ℝ (B →₀ ℝ)} {q : ℤ × W} {θ : Equiv.Perm (VS (cpfmOn cs χ m Y))} :
    IsResm χ m R Y q θ ↔ ∀ v, (θ v).1 = thP χ m q v.1 := by
  have hV : ∀ v : VS (cpfmOn cs χ m Y), v.1 ∈ verts (cpfL cs χ m) := fun v => ((mem_on χ (cxL hM χ hm) Y v.1).1 v.2).1
  constructor
  · intro h v
    rw [h v ⟨_, act_v hM χ hm (hV v) q.2⟩ rfl, inv_pw hM χ hm hR]; exact th_comp hM χ hm (hV v) _ _
  · intro h v u hu
    rw [h, inv_pw hM χ hm hR, hu]; exact (th_comp hM χ hm (hV v) _ _).symm

include hM hm in
theorem th_on {Y : Submodule ℝ (B →₀ ℝ)} {w : W} (hw : Y.map (F16.CoxeterSystem.geometricRepresentation cs w) = Y) (j : ℤ) {v : FussVtx B} (hv : v ∈ verts (cpfmOn cs χ m Y)) :
    thP χ m (j, w) v ∈ verts (cpfmOn cs χ m Y) := by
  obtain ⟨h1, h2⟩ := (mem_on χ (cxL hM χ hm) Y v).1 hv
  refine (mem_on χ (cxL hM χ hm) Y _).2 ⟨((maps_v hM χ hm h1).2.1 (0, 1) (j, w)).1, ?_⟩
  refine (FLEVM.fuRk_pt χ Y _ _).2 ?_
  have := Submodule.mem_map_of_mem (f := F16.CoxeterSystem.geometricRepresentation cs w) h2
  rwa [hw] at this

omit [Finite W] in
theorem map_inv {Y : Submodule ℝ (B →₀ ℝ)} {w : W} (hw : Y.map (F16.CoxeterSystem.geometricRepresentation cs w) = Y) : Y.map (F16.CoxeterSystem.geometricRepresentation cs w⁻¹) = Y := by
  conv_lhs => rw [← hw]
  rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; exact Submodule.map_id Y

include hM hm in
theorem res_ex {R : Equiv.Perm (VS (cpfL cs χ m))} (hR : IsInv χ m R) {Y : Submodule ℝ (B →₀ ℝ)} {q : ℤ × W} (hw : Y.map (F16.CoxeterSystem.geometricRepresentation cs q.2) = Y) :
    ∃! θ, IsResm χ m R Y q θ := by
  have hV : ∀ v : VS (cpfmOn cs χ m Y), v.1 ∈ verts (cpfL cs χ m) := fun v => ((mem_on χ (cxL hM χ hm) Y v.1).1 v.2).1
  have h0 : ∀ u ∈ verts (cpfL cs χ m), thP χ m (0, 1) u = u := fun u hu => by rw [(maps_v hM χ hm hu).2.2]; unfold fuAct; simp
  refine ⟨⟨fun v => ⟨thP χ m q v.1, th_on hM χ hm hw q.1 v.2⟩, fun v => ⟨thP χ m (-q.1, q.2⁻¹) v.1, th_on hM χ hm (map_inv hw) _ v.2⟩, fun v => Subtype.ext ?_, fun v => Subtype.ext ?_⟩,
    (isRes_iff hM χ hm hR).2 fun v => rfl, fun θ hθ => Equiv.ext fun v => Subtype.ext ((isRes_iff hM χ hm hR).1 hθ v)⟩
  · have h1 := ((maps_v hM χ hm (hV v)).2.1 (-q.1, q.2⁻¹) q).2
    dsimp only at h1 ⊢; rw [← h1, neg_add_cancel, inv_mul_cancel]; exact h0 _ (hV v)
  · have h1 := ((maps_v hM χ hm (hV v)).2.1 q (-q.1, q.2⁻¹)).2
    dsimp only at h1 ⊢; rw [← h1, add_neg_cancel, mul_inv_cancel]; exact h0 _ (hV v)

/-- the natural exponents -/
noncomputable def nH (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (H : Set (ℤ × W)) : Set (ℕ × W) := (fun q : ℤ × W => (nk cs χ m q.1, q.2)) '' H

include hM hm in
theorem orb_th {R : Equiv.Perm (VS (cpfL cs χ m))} (hR : IsInv χ m R) {Y : Submodule ℝ (B →₀ ℝ)} {H : Set (ℤ × W)} (hH : ∀ q ∈ H, Y.map (F16.CoxeterSystem.geometricRepresentation cs q.2) = Y) :
    OrbG (cpfmOn cs χ m Y) (ThetaR χ m R Y H) = ROTCM.orbitS (cpfmOn cs χ m Y) (rotT χ m '' nH cs χ m H) := by
  have hYc := on_complex χ (cxL hM χ hm) Y
  refine OrbG_eq hYc _ _ (inv_gen hYc ?_ ?_)
  · rintro θ ⟨q, hq, hθ⟩
    exact ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, (isRes_iff hM χ hm hR).1 hθ⟩
  · rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    obtain ⟨θ, hθ, -⟩ := res_ex hM χ hm hR (hH q hq)
    exact ⟨θ, ⟨q, hq, hθ⟩, (isRes_iff hM χ hm hR).1 hθ⟩

include hM in
theorem dimE (D : Set W) (H : Set (ℤ × W)) : Module.finrank ℂ (ROTLEV.EM cs χ m D (nH cs χ m H)) = Module.finrank ℂ (eigR χ m (ROTCM.fixSet cs D) H) := by
  have e1 := ROTLEV.finrank_EM cs χ m D (nH cs χ m H)
  have e2 := eig_dim (cs := cs) χ (m := m) (ROTCM.fixSet cs D) H
  unfold nH at e1 ⊢
  omega

omit [Finite W] [DecidableEq B] in
theorem eigR_ins (Y : Submodule ℝ (B →₀ ℝ)) (H : Set (ℤ × W)) (k : ℤ) (u : W) : eigR χ m Y (insert (k, u) H) = eigR χ m Y H ⊓ kerC cs u (muM χ m k) := by
  unfold eigR
  rw [iInf_insert, inf_comm (Module.End.eigenspace _ _), ← inf_assoc]; rfl

omit [Finite W] [DecidableEq B] in
theorem eigR_emp (Y : Submodule ℝ (B →₀ ℝ)) : eigR χ m Y ∅ = Y.baseChange ℂ := by unfold eigR; simp

theorem nH_ins (H : Set (ℤ × W)) (k : ℤ) (u : W) : nH cs χ m (insert (k, u) H) = insert (nk cs χ m k, u) (nH cs χ m H) := Set.image_insert_eq

theorem EM_ins (D : Set W) (H : Set (ℕ × W)) (g : ℕ × W) : ROTLEV.EM cs χ m D (insert g H) = ROTLEV.EM cs χ m D H ⊓ ROTLEV.EigC cs χ m g := by
  unfold ROTLEV.EM
  rw [iInf_insert, inf_comm (ROTLEV.EigC cs χ m g), ← inf_assoc]

include hM in
theorem dimE2 (D : Set W) (H : Set (ℤ × W)) (k : ℤ) (u : W) : Module.finrank ℂ (ROTLEV.EM cs χ m D (nH cs χ m H) ⊓ ROTLEV.EigC cs χ m (nk cs χ m k, u) : Submodule ℂ (ROTHOM.VC B)) =
    Module.finrank ℂ (eigR χ m (ROTCM.fixSet cs D) H ⊓ kerC cs u (muM χ m k) : Submodule ℂ (TensorProduct ℝ ℂ (B →₀ ℝ))) := by
  rw [← EM_ins, ← nH_ins, dimE hM, eigR_ins]

set_option maxHeartbeats 1000000 in
theorem fusshom_proof : FUSSHOM := by
  intro B W _ _ M _ _ cs hM χ m hm2
  have hm : 1 ≤ m := by omega
  refine ⟨(A3EASY.unitProof_A3EASY.1 B W M cs hM χ m hm2).1, fun st hst => ⟨FLEVM.p_ex hM χ hm2 hst, fun p hp => ?_⟩⟩
  refine ⟨(c112 hM χ hst hm2 p hp).1, fun R hRp D Y hD hY H hH => ?_⟩
  have hR := inv_rp hM χ hm2 hst hp hRp
  refine ⟨fun q hq => res_ex hM χ hm hR (hH q hq), ?_⟩
  have hO := orb_th hM χ hm hR hH
  subst hY
  dsimp only
  rw [hO, ← dimE hM]
  obtain ⟨c1, c2⟩ := ROTLEV.unitProof_ROTLEV.1 B W M cs hM χ m hm2 D (nH cs χ m H)
  refine ⟨c1, ROTHTY.unitProof_ROTHTY.2.2.1 B W M cs hM χ m hm2 D _, fun k u hu => ⟨res_ex hM χ hm hR hu, fun g hg hn T hT => ?_⟩⟩
  have hg' := (isRes_iff hM χ hm hR).1 hg
  have h1 := c2 (nk cs χ m k) u (fun q' hq' => by
    obtain ⟨q, hq, rfl⟩ := hq'
    obtain ⟨r, hr, h2⟩ := hn q hq
    obtain ⟨θ, hθ, -⟩ := res_ex hM χ hm hR (hH q hq)
    obtain ⟨θ', hθ', -⟩ := res_ex hM χ hm hR (hH r hr)
    refine ⟨_, ⟨r, hr, rfl⟩, fun v hv => ?_⟩
    have h3 := congrArg Subtype.val (congrArg (fun e : Equiv.Perm _ => e ⟨v, hv⟩) (h2 θ θ' hθ hθ'))
    simp only [Equiv.Perm.mul_apply] at h3
    rw [(isRes_iff hM χ hm hR).1 hθ, hg', hg', (isRes_iff hM χ hm hR).1 hθ'] at h3
    exact h3) (fun y hy => by
      have := Submodule.mem_map_of_mem (f := F16.CoxeterSystem.geometricRepresentation cs u) hy
      rwa [hu] at this)
  rw [dimE2 hM] at h1
  have hcx := on_complex χ (cxL hM χ hm) (ROTCM.fixSet cs D)
  refine trace_congr (X := cpfmOn cs χ m (ROTCM.fixSet cs D)) (fun s hs a ha => ?_) (fun s hs v hv => ?_) (ROTCM.orbitS_isComplex hcx) h1
  · exact (ROTCM.mem_atomsS.1 (ROTCM.atom_val ((ROTCM.mem_orbitS.1 hs).1 ha))).1
  · exact ((hg' ⟨v, mem_verts_of hcx hs hv⟩).symm.trans (hT ⟨v, mem_verts_of hcx hs hv⟩).symm)

theorem eigC_eq (j : ℤ) (u : W) : ROTLEV.EigC cs χ m (nk cs χ m j, u) = kerC cs u (muM χ m j) := by
  have h := exp_nk (cs := cs) χ (m := m) j
  unfold ROTLEV.EigC kerC muM
  rw [← h]
  congr 2
  push_cast; ring

include hM hm in
theorem kerAP (j : ℤ) (w : W) : LinearMap.ker (AP cs χ m (j, w) - 1) = kerC cs w (muM χ m j) := by
  ext z
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  unfold kerC
  rw [Module.End.mem_eigenspace_iff]
  exact (FUSSLEM.unitProof_FUSSLEM.1 B W M cs hM χ m hm).1.1 (j, w) z

theorem fusstwo_proof : FUSSTWO := by
  intro B W _ _ M _ _ cs hM χ m hm2
  refine ⟨?_, fun st hst p hp R hRp => ?_⟩
  · obtain ⟨⟨st, hst, -⟩, h⟩ := fusshom_proof B W M cs hM χ m hm2
    obtain ⟨⟨p, hp⟩, h⟩ := h st hst
    obtain ⟨⟨R, hR, -⟩, -⟩ := h p hp
    exact ⟨st, p, R, hst, hp, hR⟩
  have hm : 1 ≤ m := by omega
  have hR := inv_rp hM χ hm2 hst hp hRp
  have hcx := cxL (cs := cs) hM χ hm
  have h0 : ∀ u ∈ verts (cpfL cs χ m), thP χ m (0, 1) u = u := fun u hu => by rw [(maps_v hM χ hm hu).2.2]; unfold fuAct; simp
  refine ⟨fun q => ?_, ?_, ?_⟩
  · refine ⟨⟨fun v => ⟨thP χ m q v.1, ((maps_v hM χ hm v.2).2.1 (0, 1) q).1⟩, fun v => ⟨thP χ m (-q.1, q.2⁻¹) v.1, ((maps_v hM χ hm v.2).2.1 (0, 1) _).1⟩, fun v => Subtype.ext ?_, fun v => Subtype.ext ?_⟩,
      (isRw_iff hM χ hm hR).2 fun v => rfl, fun θ hθ => Equiv.ext fun v => Subtype.ext ((isRw_iff hM χ hm hR).1 hθ v)⟩
    · have h1 := ((maps_v hM χ hm v.2).2.1 (-q.1, q.2⁻¹) q).2
      dsimp only at h1 ⊢; rw [← h1, neg_add_cancel, inv_mul_cancel]; exact h0 _ v.2
    · have h1 := ((maps_v hM χ hm v.2).2.1 q (-q.1, q.2⁻¹)).2
      dsimp only at h1 ⊢; rw [← h1, add_neg_cancel, mul_inv_cancel]; exact h0 _ v.2
  · obtain ⟨w1, w2⟩ := ROTLEV.unitProof_ROTLEV.2.2.1 B W M cs hM χ m hm2
    refine ⟨w1, fun k u g hg => ?_⟩
    have hg' := (isRw_iff hM χ hm hR).1 hg
    obtain ⟨a1, -, a3⟩ := w2 (nk cs χ m k) u
    rw [eigC_eq] at a1 a3
    refine ⟨fun T hT => tracez_congr (fun s hs v hv => ?_) a1, a3 g hg'⟩
    exact ((hg' ⟨v, mem_verts_of hcx hs hv⟩).symm.trans (hT ⟨v, mem_verts_of hcx hs hv⟩).symm)
  · intro j w θ hθ
    have hθ' := (isRw_iff hM χ hm hR).1 hθ
    have hO : OrbG (cpfL cs χ m) (Subgroup.zpowers θ) = ROTCM.orbitS (cpfL cs χ m) {rotT χ m (nk cs χ m j, w)} := by
      rw [Subgroup.zpowers_eq_closure]
      exact OrbG_eq hcx _ _ (inv_gen hcx (fun θ' h' => ⟨_, rfl, fun v => by rw [Set.mem_singleton_iff.1 h']; exact hθ' v⟩) fun T' h' => ⟨θ, rfl, fun v => by rw [Set.mem_singleton_iff.1 h']; exact hθ' v⟩)
    obtain ⟨w1, w2⟩ := ROTLEV.unitProof_ROTLEV.2.1 B W M cs hM χ m hm2 (nk cs χ m j) w
    dsimp only
    rw [hO, kerAP hM χ hm, ← eigC_eq]
    refine ⟨w1, w1.2.1, fun k u hu g hg T hT => ?_⟩
    have hg' := (isRw_iff hM χ hm hR).1 hg
    have h1 := w2 (nk cs χ m k) u hu.symm
    rw [← eigC_eq χ k u]
    refine trace_congr (X := cpfL cs χ m) (fun s hs a ha => ?_) (fun s hs v hv => ?_) (ROTCM.orbitS_isComplex hcx) h1
    · exact (ROTCM.mem_atomsS.1 (ROTCM.atom_val ((ROTCM.mem_orbitS.1 hs).1 ha))).1
    · exact ((hg' ⟨v, mem_verts_of hcx hs hv⟩).symm.trans (hT ⟨v, mem_verts_of hcx hs hv⟩).symm)

theorem ranktwo_proof : RANKTWO := by
  intro B W _ _ M _ _ cs hM hn χ m hm
  obtain ⟨u1, u2⟩ := inv_rr (cs := cs) hM χ hm
  refine ⟨u1, fun R hRr D Y hD hY H hH => ?_⟩
  have hR := u2 R hRr
  refine ⟨fun q hq => res_ex hM χ hm hR (hH q hq), ?_⟩
  have hO := orb_th hM χ hm hR hH
  subst hY
  obtain ⟨c1, c2, c3⟩ := (FUSSI2.unitProof_FUSSI2.2 B W M cs hM hn χ m hm D).1 (nH cs χ m H)
  have e2 := eig_dim (cs := cs) χ (m := m) (ROTCM.fixSet cs D) H
  dsimp only
  rw [hO]
  refine ⟨c1, ?_, c2⟩
  unfold nH at c3 ⊢
  rw [e2] at c3
  push_cast at c3; linarith
end Main
end

section
open F1 F16 F74 F18
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

theorem realsh_proof : REALSH := by
  intro Q j w
  refine ⟨(FANGAPB.main1_proof Q j w).1, fun h => ?_⟩
  refine L85REAL.unitProof_L85REAL.2.2.1 Q (FANGAPB.nz Q j) ?_ w
  rw [← h]
  congr 1
  have hL : ((Q.chi.order : ℂ) + 2) ≠ 0 := by
    have : ((Q.chi.order + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    push_cast at this; exact this
  have e : ((FANGAPB.nz Q j : ℕ) : ℂ) = (j : ℂ) - ((Q.chi.order : ℂ) + 2) * ((j / ((Q.chi.order : ℤ) + 2) : ℤ) : ℂ) := by
    have h1 := FANGAPB.nz_cast Q j
    have h2 := Int.emod_add_mul_ediv j ((Q.chi.order : ℤ) + 2)
    have h3 : ((FANGAPB.nz Q j : ℕ) : ℤ) = j - ((Q.chi.order : ℤ) + 2) * (j / ((Q.chi.order : ℤ) + 2)) := by rw [h1]; linarith
    exact_mod_cast h3
  rw [e, show 2 * (Real.pi : ℂ) * Complex.I * ((j : ℂ) - ((Q.chi.order : ℂ) + 2) * ((j / ((Q.chi.order : ℤ) + 2) : ℤ) : ℂ)) / ((Q.chi.order : ℂ) + 2) =
    2 * Real.pi * Complex.I * j / ((Q.chi.order : ℂ) + 2) - ((j / ((Q.chi.order : ℤ) + 2) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by field_simp]
  exact Complex.exp_periodic.sub_int_mul_eq _
end

end PE9

section PE10
section
open F1 F16 F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSS P1OF R3EVEN FUSSRAY FUSSPL VIII1STEP VIII11J
attribute [local instance] FUSS.FussVtx.linearOrder
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- `v` is a vertex `[x; y]` with `x` at the time `t` -/
def At (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (v : FussVtx B) (t : ℤ) : Prop :=
  ∃ (x : ℤ × B) (g : W), IsPl χ x ∧ x.1 = t ∧ v = VV (F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) χ m x (HXRF.grp (F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) g (lq (F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) x))
variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m)
local notation "QX" => F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM

include hM hm in
theorem at_pos {v : FussVtx B} {t : ℤ} (h : At hM χ m v t) :
    v ∈ verts (cpfL cs χ m) ∧ 0 ≤ (P1OF.pos χ m (labV v) : ℤ) ∧ (P1OF.pos χ m (labV v) : ℤ) ≤ m * χ.order + 1 ∧ (P1OF.pos χ m (labV v) : ℤ) ≡ t [ZMOD (m * χ.order + 2 : ℤ)] := by
  have hho := FUSSRAY.hh_order QX (χ := χ) rfl
  obtain ⟨x, g, hx, rfl, rfl⟩ := h
  have hx' := (Pl_iff QX (χ := χ) rfl x).1 hx
  have hv := (VV_spec QX (χ := χ) rfl hm hx' g).1
  refine ⟨hv, ?_⟩
  obtain ⟨x0, g0, hx0, h0, h1, e⟩ := (VIII11M.vert_VV hM χ hm _).1 hv
  obtain ⟨a, ha, hc, hp⟩ := VIII11M.pl_lab hM χ hm hx0 h0 h1
  have hi := P1MK.cod_icode QX m ((P1MK.mem_labels QX m hm).1 ha)
  have hl : labV (VV QX χ m x (HXRF.grp QX g (lq QX x))) = a := by
    rw [e, PC_VV QX (χ := χ) rfl hm hc g0]; exact hi
  have hL : VIII11M.Lp χ m = m * χ.order + 2 := rfl
  rw [hl, ← hp.2.1]
  refine ⟨h0, by omega, ?_⟩
  obtain ⟨k, hk, -⟩ := (VV_fib QX (χ := χ) rfl hm hx' ((Pl_iff QX (χ := χ) rfl x0).1 hx0) g g0).1 e
  rw [hk, sh_fst, hho]
  exact (Int.modEq_iff_dvd.2 ⟨-k, by ring⟩)

include hM hm in
theorem at_ex {v : FussVtx B} (hv : v ∈ verts (cpfL cs χ m)) : ∃ t, At hM χ m v t := by
  obtain ⟨x0, g0, hx0, -, -, e⟩ := (VIII11M.vert_VV hM χ hm _).1 hv
  exact ⟨_, x0, g0, hx0, rfl, e⟩

include hM hm in
theorem at_R {v : FussVtx B} {t : ℤ} (h : At hM χ m v t) : At hM χ m (fuR χ m v) (t + χ.order) := by
  have hho := FUSSRAY.hh_order QX (χ := χ) rfl
  obtain ⟨x, g, hx, rfl, rfl⟩ := h
  have hx' := (Pl_iff QX (χ := χ) rfl x).1 hx
  refine ⟨(x.1 + P1MK.hh QX, pe QX x.2), g, (Pl_iff QX (χ := χ) rfl _).2 (up_pl QX hx'), by rw [hho], ?_⟩
  rw [(VV_grp QX (χ := χ) rfl hm hx' g).2.1, up_l, map_neg]

include hM hm in
theorem at_Rn {v : FussVtx B} {t : ℤ} (h : At hM χ m v t) (n : ℕ) : At hM χ m ((fuR χ m)^[n] v) (t + n * χ.order) := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [Function.iterate_succ_apply']; have := at_R hM χ hm ih; rwa [show t + ((n + 1 : ℕ) : ℤ) * χ.order = t + n * χ.order + χ.order by push_cast; ring]

include hM hm in
theorem at_S {v : FussVtx B} {t : ℤ} (h : At hM χ m v t) : At hM χ m ((fuR χ m)^[m * χ.order + 2 - m] (fuS χ m v)) (-t) := by
  obtain ⟨x, g, hx, rfl, rfl⟩ := h
  have hx' := (Pl_iff QX (χ := χ) rfl x).1 hx
  refine ⟨(-x.1, x.2), g * FZ QX x.1 * (FZ QX (-x.1))⁻¹, ?_, rfl, ?_⟩
  · unfold IsPl at hx ⊢; dsimp only; rw [hx]; congr 1; apply propext; omega
  · rw [(VV_grp QX (χ := χ) rfl hm hx' g).2.2]
    congr 1
    unfold lq
    dsimp only
    rw [← grp_mul, ← grp_mul, inv_mul_cancel_right]

theorem rot_lab (v : FussVtx B) : labV (R3EVEN.fuR χ m v) = rotLab χ m (labV v) := by
  classical
  have c1 : ∀ i, χ.colour i = true → F49.tauC χ true (simpleRoot i) = -simpleRoot i := fun i hi =>
    (F20.TauApi.TauInt.tauC_of_nonneg cs (F20.Glue.ofF16 χ) true _ (F20.TauApi.TauInt.simpleRoot_nonneg i)).trans (F20.TauApi.TauInt.prod_simpleRoot_self cs (F20.Glue.ofF16 χ) hi)
  have c2 : ∀ e i, χ.colour i ≠ e → F49.tauC χ e (-simpleRoot i) = -simpleRoot i := fun e i hi => F20.TauApi.TauInt.tauC_neg_simpleRoot_of_ne (cs := cs) (F20.Glue.ofF16 χ) hi
  have c3 : ∀ e i, χ.colour i = e → F49.tauC χ e (-simpleRoot i) = simpleRoot i := fun e i hi => F20.TauApi.TauInt.tauC_neg_simpleRoot_self (cs := cs) (F20.Glue.ofF16 χ) hi
  have c4 : ∀ e a, F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) (F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) a) = a := fun e a => F20.TauApi.TauInt.prod_prod_apply cs (F20.Glue.ofF16 χ) e a
  have c5 : ∀ i, χ.colour i = true → F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot i) = -simpleRoot i := fun i hi => F20.TauApi.TauInt.prod_simpleRoot_self cs (F20.Glue.ofF16 χ) hi
  unfold R3EVEN.fuR rotLab labV
  dsimp only
  split_ifs with h1 h2
  · rfl
  · rcases h2 with ⟨j, hj, e⟩ | ⟨i, hi, e⟩
    · rw [e, c1 j hj, c2 false j (by rw [hj]; decide)]
    · rw [e, c2 true i (by rw [hi]; decide), c3 false i hi, neg_neg]
  · push Not at h2
    have n1 : ¬ ∃ i, χ.colour i ≠ true ∧ v.root = -simpleRoot i := fun ⟨i, hi, e⟩ => h2.2 i (by simpa using hi) e
    have n2 : ¬ ∃ i, χ.colour i ≠ false ∧ F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) v.root = -simpleRoot i := fun ⟨i, hi, e⟩ => by
      have hi' : χ.colour i = true := by simpa using hi
      refine h2.1 i hi' ?_
      have h3 := c4 true v.root
      rw [e, map_neg, c5 i hi', neg_neg] at h3
      exact h3.symm
    unfold F49.tauC
    rw [if_neg n1, if_neg n2, map_mul]; rfl

include hM hm in
/-- each label has a vertex -/
theorem lab_vx {a : (B →₀ ℝ) × ℕ} (ha : a ∈ labelsM cs m) : ∃ v ∈ verts (cpfL cs χ m), labV v = a :=
  ⟨N3Cor.bas cs χ a 1, (N3Cor.mem_vx cs hM χ hm _).2 ⟨a, ha, 1, rfl⟩, rfl⟩

include hM hm in
theorem rot_all {a : (B →₀ ℝ) × ℕ} (ha : a ∈ labelsM cs m) : 0 ≤ (P1OF.pos χ m a : ℤ) ∧ (P1OF.pos χ m a : ℤ) ≤ m * χ.order + 1 ∧ rotLab χ m a ∈ labelsM cs m ∧
    (P1OF.pos χ m (rotLab χ m a) : ℤ) ≡ P1OF.pos χ m a + χ.order [ZMOD (m * χ.order + 2 : ℤ)] := by
  obtain ⟨v, hv, rfl⟩ := lab_vx hM χ hm ha
  obtain ⟨t, ht⟩ := at_ex hM χ hm hv
  obtain ⟨-, h1, h2, h3⟩ := at_pos hM χ hm ht
  obtain ⟨g0, -, -, g3⟩ := at_pos hM χ hm (at_R hM χ hm ht)
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [← rot_lab]; exact VIII11M.vert_lab hM χ hm g0
  · rw [← rot_lab]; exact g3.trans (h3.symm.add_right _)

/-- a number modulo `L` is given by its class in the window -/
theorem win_eq {L a b : ℤ} (ha : 0 ≤ a) (ha' : a < L) (hb : 0 ≤ b) (hb' : b < L) (h : a ≡ b [ZMOD L]) : a = b := by
  rw [← Int.emod_eq_of_lt ha ha', ← Int.emod_eq_of_lt hb hb']; exact h

theorem pos_one {b : B →₀ ℝ} (hb : b ∈ positiveRoots cs) (k : ℕ) (hk : 1 ≤ k) : (P1OF.pos χ m (b, k) : ℤ) = P1OF.pos χ m (b, 1) + (k - 1) * χ.order := by
  classical
  have n : ∀ i, b ≠ -simpleRoot i := fun i h => by
    have : ((simpleRoot i : B →₀ ℝ)) i ≤ 0 := by have := hb.2 i; rw [h] at this; simpa using this
    unfold simpleRoot at this; simp at this; linarith
  unfold P1OF.pos
  dsimp only
  rw [if_neg (fun ⟨i, _, h⟩ => n i h), if_neg (fun ⟨i, _, h⟩ => n i h), if_neg (fun ⟨i, _, h⟩ => n i h), if_neg (fun ⟨i, _, h⟩ => n i h)]
  push_cast [Nat.cast_sub hk]; ring

theorem posn_proof : POSN := by
  classical
  intro B W _ _ M _ _ cs hM χ m hm h L p
  have ho := SGINST.two_le_order cs χ hM
  have ho' : (2 : ℤ) ≤ h := by show (2 : ℤ) ≤ (χ.order : ℤ); exact_mod_cast ho
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have hhm : h ≤ m * h := by nlinarith
  have hL : L = m * h + 2 := rfl
  have A : ∀ a ∈ labelsM cs m, 0 ≤ p a ∧ p a ≤ m * h + 1 ∧ rotLab χ m a ∈ labelsM cs m ∧ p (rotLab χ m a) ≡ p a + h [ZMOD L] := fun a ha => rot_all hM χ hm ha
  have ml : ∀ a, a ∈ labelsM cs m ↔ (a.1 ∈ aPos cs ∧ 1 ≤ a.2 ∧ a.2 ≤ m) ∧ (a.1 ∈ positiveRoots cs ∨ a.2 = 1) := fun a => by
    unfold labelsM; rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  have mpos : ∀ b ∈ positiveRoots cs, b ∈ aPos cs := fun b hb => (F16.mem_aPos cs b).2 (Or.inl hb)
  have maps := (F49.BaseApi.tau_aPos16 cs χ).1
  have inv := (F49.BaseApi.tau_eq16 cs χ).2.2.2
  refine ⟨A, fun h1 => ?_, fun b hb hp => ?_, (inv_rr hM χ hm).1, ?_, ?_⟩
  · subst h1
    have hr : ∀ a, rotLab χ 1 (a, 1) = (F49.tauC χ false (F49.tauC χ true a), 1) := fun a => by unfold rotLab; rw [if_neg (by simp)]
    have la : ∀ a ∈ aPos cs, (a, 1) ∈ labelsM cs 1 := fun a ha => (ml _).2 ⟨⟨ha, le_rfl, le_rfl⟩, Or.inr rfl⟩
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · have ha' := maps true _ (maps false a ha)
      refine ⟨la _ ha', ?_⟩
      obtain ⟨-, -, -, k⟩ := A _ (la _ ha')
      rw [hr, inv true _ (maps false a ha), inv false a ha] at k
      have e : L = h + 2 := by rw [hL]; push_cast; ring
      rw [e] at k
      have k2 := (k.symm.add_right 2)
      refine Int.ModEq.trans ?_ k2
      exact Int.modEq_iff_dvd.2 ⟨1, by ring⟩
    · obtain ⟨k0, k1, k2, k3⟩ := A _ (la _ ha)
      obtain ⟨j0, j1, -, -⟩ := A _ k2
      rw [hr] at k3 j0 j1
      push_cast at k1 j1 hL
      refine ⟨fun hp => win_eq j0 (by linarith) (by linarith) (by linarith) k3, fun hp => win_eq j0 (by linarith) (by linarith) (by linarith) (k3.trans (Int.modEq_iff_dvd.2 ⟨-1, by rw [hL]; ring⟩))⟩
  · have e1 : p (b, m) = p (b, 1) + (m - 1) * h := pos_one χ hb m hm
    have hr : rotLab χ m (b, m) = (F49.tauC χ false (F49.tauC χ true b), 1) := by unfold rotLab; rw [if_neg (by simp)]
    have lm : (b, m) ∈ labelsM cs m := (ml _).2 ⟨⟨mpos b hb, hm, le_rfl⟩, Or.inl hb⟩
    obtain ⟨k0, k1, k2, k3⟩ := A _ lm
    obtain ⟨j0, j1, -, -⟩ := A _ k2
    have e2 : p (b, 1) - 2 ≡ p (b, 1) + m * h [ZMOD L] := Int.modEq_iff_dvd.2 ⟨1, by rw [hL]; ring⟩
    refine ⟨e1, hr, ?_, e2⟩
    refine win_eq j0 (by linarith) (by linarith) (by nlinarith) (k3.trans ?_)
    rw [e1, show p (b, 1) + ((m : ℤ) - 1) * h + h = p (b, 1) + m * h by ring]
    exact e2.symm
  all_goals
    obtain ⟨R0, S0, hR0, hS0, -, -, -, -, -, h2, h3, -⟩ := REM8.unitProof_REM8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 B W M cs hM χ m hm
    have ij := fun (v u : VS (cpfL cs χ m)) (e : FUSSRAY.ray χ m false v.1 = FUSSRAY.ray χ m false u.1) =>
      (((FUSSRAY.unitProof_FUSSRAY B W M cs hM χ m hm).2.1 _ v.2 false).2 _ u.2 false 1 one_pos (by rw [one_smul]; exact e)).2
    have uS : ∀ S₁ : Equiv.Perm (VIII1STEP.VS (cpfL cs χ m)), (∀ v, FUSSRAY.cj (FUSSRAY.ray χ m false v.1) = FUSSRAY.ray χ m false (S₁ v).1) → S₁ = S0 := fun S₁ hS =>
      Equiv.ext fun v => Subtype.ext (ij _ _ ((hS v).symm.trans (hS0 v)))
  · exact ⟨S0, hS0, uS⟩
  · intro R S₁ hR hS
    obtain rfl := uS S₁ hS
    obtain rfl : R = R0 := Equiv.ext fun v => Subtype.ext (ij _ _ ((hR v false).symm.trans (hR0 v false)))
    refine ⟨fun v => ?_, fun v => ?_, fun v => ?_, h2, h3⟩
    · rw [h2]; exact rot_lab χ _
    · obtain ⟨t, ht⟩ := at_ex hM χ hm v.2
      obtain ⟨-, -, -, g1⟩ := at_pos hM χ hm ht
      have hs := at_S hM χ hm ht
      obtain ⟨g0, -, -, g2⟩ := at_pos hM χ hm hs
      have e : (S₁ v).1 = (R3EVEN.fuR χ m)^[m * χ.order + 2 - m] (R3EVEN.fuS χ m v.1) :=
        ij (S₁ v) ⟨_, g0⟩ ((hS v).symm.trans ((FUSSRAY.unitProof_FUSSRAY B W M cs hM χ m hm).1 _ v.2).2.2.2.2.2.1)
      rw [e]
      exact g2.trans g1.symm.neg
    · obtain ⟨t, ht⟩ := at_ex hM χ hm v.2
      obtain ⟨-, -, -, g1⟩ := at_pos hM χ hm ht
      have hs := at_S hM χ hm ht
      obtain ⟨g0, -, -, g2⟩ := at_pos hM χ hm hs
      rw [h3]
      have hv := ((FUSSRAY.unitProof_FUSSRAY B W M cs hM χ m hm).1 _ v.2).2.2.1
      obtain ⟨u, hu⟩ := at_ex hM χ hm hv
      obtain ⟨-, -, -, g3⟩ := at_pos hM χ hm hu
      obtain ⟨-, -, -, g4⟩ := at_pos hM χ hm (at_Rn hM χ hm hu (m * χ.order + 2 - m))
      have hle : m ≤ m * χ.order + 2 := by nlinarith
      have h5 := g2.symm.trans g4
      push_cast [Nat.cast_sub hle] at h5
      refine g3.trans ?_
      have h6 : u ≡ -t - ((m * χ.order + 2 : ℤ) - m) * χ.order [ZMOD (m * χ.order + 2 : ℤ)] := by
        have := h5.symm.add_right (-(((m * χ.order + 2 : ℤ) - m) * χ.order)); simpa [sub_eq_add_neg] using this
      refine h6.trans ?_
      refine Int.ModEq.trans (b := -2 - t) (Int.modEq_iff_dvd.2 ⟨χ.order - 1, by ring⟩) ?_
      exact (g1.symm.neg.add_left (-2))
end

end PE10

section PE11
section Rows
open F1 F16 F74 ROTCM VIII1STEP Classical LINKG LINKC
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Proof
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
  {ω : B → B →₀ ℝ} {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} {H : Set (ℕ × W)} {s : ℕ}

theorem ex_cy {V : Type} [LinearOrder V] {K : Finset (Finset V)} (x : Zc K s) : CycX K s (ex (n := s) x.1) := (ex_cyc _).2 x.2

set_option maxHeartbeats 2000000 in
/-- the claim for the complex and the fixed space of a set of maps `R^j w`, `j ≥ 0` -/
theorem signcnt_core (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) (hs : 1 ≤ s) (hf : Module.finrank ℝ (rowFix χ H) = s + s) :
    (∀ O ∈ verts (KH cs χ H), ∀ ν, ((rhoP χ k (rowFix χ H) (mkL ν O) : rowFix χ H) : (B →₀ ℝ) × (B →₀ ℝ)) = ∑ v ∈ O.val, xiRay χ k ⟨ν, v⟩) ∧
    (∃ q, GenPos s (rhoP χ k (rowFix χ H)) (KH cs χ H) q) ∧
    ∀ (β : Module.Basis (Fin (s + s)) ℝ (rowFix χ H)) (x z : Zc (KH cs χ H) s) (q q' : rowFix χ H), GenPos s (rhoP χ k (rowFix χ H)) (KH cs χ H) q → GenPos s (rhoP χ k (rowFix χ H)) (KH cs χ H) q' →
      cnt β (rhoP χ k (rowFix χ H)) (KH cs χ H) q x z = cnt β (rhoP χ k (rowFix χ H)) (KH cs χ H) q' x z := by
  have T := orb_copies (H := H) hM hω hk hf
  have hval : ∀ (β : Module.Basis (Fin (s + s)) ℝ (rowFix χ H)) (x z : Zc (KH cs χ H) s) (q), GenPos s (rhoP χ k (rowFix χ H)) (KH cs χ H) q →
      VX s β mkL (rH χ k H) (KH cs χ H) (FH cs χ ω k H) (ex x.1) (ex z.1) = cnt β (rhoP χ k (rowFix χ H)) (KH cs χ H) q x z := by
    intro β x z q hq
    rw [(FCJOINB.VX_count (β := β) hs T (ex_cy x) (ex_cy z)).2 q hq]
    unfold cnt
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_ite, mul_zero]
    refine if_congr Iff.rfl ?_ rfl
    simp only [mul_assoc]; rfl
  haveI : Module.Free ℝ (rowFix χ H) := Module.Free.of_basis (R := ℝ) (M := ↥(rowFix χ H)) (Module.Basis.ofVectorSpace ℝ ↥(rowFix χ H))
  have hq : ∃ q, GenPos s (rhoP χ k (rowFix χ H)) (KH cs χ H) q := (FCJOINB.VX_count (β := Module.finBasisOfFinrankEq ℝ _ hf) hs T (ex_cy 0) (ex_cy 0)).1
  exact ⟨fun O hO ν => rH_val hM hω hk (Finset.mem_filter.1 hO).1 ν, hq, fun β x z q q' h h' => (hval β x z q h).symm.trans (hval β x z q' h')⟩

theorem signcnt_proof : SIGNCNT := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk D Y hD hY H hH s hs hs1
  let Q : F18.CoxFactor := @F18.CoxFactor.mk B _ _ M W _ _ cs χ hM
  let H' : Set (ℕ × W) := (fun p : ℤ × W => (nj cs χ p.1, p.2)) '' H
  let H2 : Set (ℕ × W) := ((fun g => ((0 : ℕ), g)) '' D) ∪ H'
  obtain ⟨-, -, l1, l2, -⟩ := l71 cs χ hM D Y hD hY H hH
  have hK : KP χ Y H = KH cs χ H2 := by
    have h1 : OrbG (cpfOn cs χ Y) (ThetaH χ Y H) = orbitS (cpfOn cs χ Y) (rowT χ '' H') := by
      refine OrbG_eq (cpfOn_complex cs χ Y) _ _ (inv_gen (cpfOn_complex cs χ Y) ?_ ?_)
      · rintro θ ⟨p, hp, hθ⟩
        exact ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, (VIII1STEP.isRes_iff cs χ hM).1 hθ⟩
      · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        obtain ⟨θ, hθ, -⟩ := res_exists cs χ hM (hH p hp)
        exact ⟨θ, ⟨p, hp, hθ⟩, (VIII1STEP.isRes_iff cs χ hM).1 hθ⟩
    exact h1.trans (by rw [hY]; exact (LINKC.flat_eq Q D H').1)
  have hz : ∀ z, z ∈ rowFix χ H2 ↔ cx (B →₀ ℝ) z ∈ eigE χ Y H := fun z => by
    rw [← (LINKC.flat_eq Q D H').2, Submodule.mem_inf, Submodule.mem_prod]
    unfold eigE
    rw [Submodule.mem_inf, cx_mem, hY]
    refine and_congr_right fun _ => ?_
    rw [ROTCM.mem_rowFix Q H' z]
    simp only [Submodule.mem_iInf]
    constructor
    · intro h p hp; exact (eig_iff cs χ hM p z).1 (h _ ⟨p, hp, rfl⟩)
    · rintro h _ ⟨p, hp, rfl⟩; exact (eig_iff cs χ hM p z).2 (h p hp)
  have hE : ER χ Y H = rowFix χ H2 := Submodule.ext fun z => (hz z).symm
  have hf : Module.finrank ℝ (rowFix χ H2) = s + s := by rw [cx_dim (eigE χ Y H) _ hz, ← hs, two_mul]
  have hc := signcnt_core (cs := cs) (χ := χ) (H := H2) hM hω hk hs1 hf
  refine ⟨l1, l2.trans (by rw [hs]), ?_⟩
  rw [hK, hE]
  exact ⟨hf, hc⟩
end Proof
end Rows

end PE11

section PE12
section Prk
open F1 F16 FANPLACE
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem ell_eq (w : W) : ell cs w = F48.reflLength cs w := by
  have := F48.RlApi.reflLength_add_finrank_ker cs w
  unfold ell
  change _ - Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w - LinearMap.id)) = _
  omega

theorem isom_M {δ : Equiv.Perm B} (h : ∀ i j, ip M (simpleRoot (δ i)) (simpleRoot (δ j)) = ip M (simpleRoot i) (simpleRoot j)) (i j : B) : M (δ i) (δ j) = M i j := by
  have h1 := h i j
  unfold ip simpleRoot at h1
  rw [F16.Glue.geometricForm_single_single, F16.Glue.geometricForm_single_single] at h1
  have h2 : Real.cos (Real.pi / (M (δ i) (δ j) : ℝ)) = Real.cos (Real.pi / (M i j : ℝ)) := by linarith
  have r : ∀ n : ℕ, Real.pi / (n : ℝ) ∈ Set.Icc 0 Real.pi := fun n => by
    refine ⟨by positivity, ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.pi_pos.le]
    · exact div_le_self Real.pi_pos.le (by exact_mod_cast hn)
  have h3 := Real.injOn_cos (r _) (r _) h2
  rw [div_eq_mul_inv, div_eq_mul_inv] at h3
  exact_mod_cast inv_injective (mul_left_cancel₀ Real.pi_ne_zero h3)

theorem isPk_iff {χ : Bicolouring cs} {φ : W ≃* W} (hc : φ (cEl χ) = cEl χ) (hl : ∀ w, ell cs (φ w) = ell cs w)
    (hP : ∀ x u : W, (∀ y : B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs x y = y → F16.CoxeterSystem.geometricRepresentation cs u y = y) ↔
      ∀ y : B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs (φ x) y = y → F16.CoxeterSystem.geometricRepresentation cs (φ u) y = y) {N : ℕ} (p : Set W × (Fin (N + 1) → W)) :
    IsPk χ N (dpk φ p) ↔ IsPk χ N p := by
  unfold IsPk dpk
  dsimp only
  have e1 : (List.ofFn fun i => φ (p.2 i)).prod = φ (List.ofFn p.2).prod := by rw [map_list_prod, List.map_ofFn]; rfl
  rw [e1]
  refine and_congr ?_ (and_congr (by simp only [hl]) ?_)
  · conv_lhs => rw [← hc]
    exact φ.injective.eq_iff
  · constructor
    · rintro ⟨g, h⟩
      refine ⟨φ.symm g, Set.ext fun x => ?_⟩
      have h1 := Set.ext_iff.1 h (φ x)
      rw [φ.injective.mem_set_image] at h1
      rw [h1]
      constructor
      · rintro ⟨u, hu, e⟩
        refine ⟨φ.symm u, (hP _ _).2 (by rw [φ.apply_symm_apply]; exact hu), φ.injective ?_⟩
        rw [e, map_mul, φ.apply_symm_apply, φ.apply_symm_apply]
      · rintro ⟨u, hu, e⟩
        exact ⟨φ u, (hP _ _).1 hu, by rw [e, map_mul, φ.apply_symm_apply]⟩
    · rintro ⟨g, h⟩
      refine ⟨φ g, Set.ext fun x => ?_⟩
      obtain ⟨x, rfl⟩ := φ.surjective x
      rw [φ.injective.mem_set_image, h]
      constructor
      · rintro ⟨u, hu, e⟩
        exact ⟨φ u, (hP _ _).1 hu, by rw [e, map_mul]⟩
      · rintro ⟨u, hu, e⟩
        refine ⟨φ.symm u, (hP _ _).2 (by rw [φ.apply_symm_apply]; exact hu), φ.injective ?_⟩
        rw [e, map_mul, φ.apply_symm_apply]

theorem dpk_kap {χ : Bicolouring cs} {φ : W ≃* W} (hc : φ (cEl χ) = cEl χ) (N : ℕ) (p : Set W × (Fin (N + 1) → W)) : dpk φ (kap χ N p) = kap χ N (dpk φ p) := by
  have hb : φ (cEl χ * p.2 (Fin.last N) * (cEl χ)⁻¹) = cEl χ * φ (p.2 (Fin.last N)) * (cEl χ)⁻¹ := by rw [map_mul, map_mul, _root_.map_inv, hc]
  refine Prod.ext ?_ (funext fun i => ?_)
  · unfold dpk kap
    dsimp only
    rw [Set.image_image, Set.image_image]
    refine Set.image_congr fun x _ => ?_
    rw [map_mul, _root_.map_inv, hb]
  · unfold dpk kap
    dsimp only
    split_ifs
    · rw [map_mul, map_mul, _root_.map_inv, hb]
    · exact hb
    · rfl

theorem delpark_proof : DELPARK := by
  intro B W _ _ M _ _ cs hM χ δ hi hδc
  have hδM := isom_M hi
  have ce := F47.Shared.l0_cox cs χ δ hδM hδc
  have cg : ∀ v, Finsupp.mapDomain δ (F16.CoxeterSystem.geometricRepresentation cs (gam χ) v) = F16.CoxeterSystem.geometricRepresentation cs (gam χ) (Finsupp.mapDomain δ v) := fun v => by
    unfold gam
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, ce, ce]
  refine ⟨fun i => by unfold simpleRoot; exact Finsupp.mapDomain_single, ce, cg, ?_⟩
  haveI := Fintype.ofFinite W
  obtain ⟨φ, hφ⟩ := RT.exists_phi cs hδM
  have act := RT.phi_act hδM hδc hφ
  have hg : φ (gam χ) = gam χ := by
    apply F16.Glue.geometricRepresentation_injective cs
    refine LinearMap.ext fun y => ?_
    obtain ⟨y, rfl⟩ := RT.mapDomain_surj δ y
    rw [← act, cg]
  have hc : φ (cEl χ) = cEl χ := by unfold cEl; rw [_root_.map_inv, hg]
  have hl : ∀ w, ell cs (φ w) = ell cs w := fun w => by rw [ell_eq, ell_eq]; exact RT.phi_len hδM hδc hφ w
  refine ⟨φ, ⟨fun w v => (act w v).symm, fun N _ => ⟨⟨?_, ?_, ?_⟩, fun p _ => dpk_kap hc N p⟩⟩, fun ψ hψ => ?_⟩
  · intro p hp; exact (isPk_iff hc hl (fun x u => RT.phi_Par hδM hδc hφ x u) p).2 hp
  · intro p _ q _ h
    refine Prod.ext (φ.injective.image_injective (congrArg Prod.fst h)) (funext fun i => φ.injective (congrFun (congrArg Prod.snd h) i))
  · intro p hp
    have e : dpk φ (dpk φ.symm p) = p := by
      refine Prod.ext ?_ (funext fun i => φ.apply_symm_apply _)
      unfold dpk
      dsimp only
      rw [Set.image_image]; simp
    refine ⟨dpk φ.symm p, (isPk_iff hc hl (fun x u => RT.phi_Par hδM hδc hφ x u) _).1 ?_, e⟩
    rw [e]; exact hp
  · refine MulEquiv.ext fun w => ?_
    apply F16.Glue.geometricRepresentation_injective cs
    refine LinearMap.ext fun y => ?_
    obtain ⟨y, rfl⟩ := RT.mapDomain_surj δ y
    rw [← act, hψ.1]
end Prk

end PE12

section PE13
section Lnk
open F1 F16 F18 ROTCM ROTHOM ROTLINKS FANGAPB
open scoped TensorProduct
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

theorem alllinks_proof : ALLLINKS := by
  intro Q j u A hA
  have hA' : A ∈ orbitC (cpf Q.cs Q.chi) (rowT Q.chi (nz Q j, u)) := hA
  obtain ⟨ht, hT⟩ := mem_orbit hA'
  have hsp := unitProof_ROTLINKS.2.1 Q _ ht
  refine ⟨by obtain ⟨pres, Φ, h, -⟩ := hsp; exact ⟨pres, Φ, h⟩, fun pres Φ h s hs => ?_⟩
  obtain ⟨hex, hall, -⟩ := unitProof_FANGAPB.2.2.2.2.2.1 Q j u A hA pres Φ h s hs
  refine ⟨hex, fun π hπ => ?_⟩
  have hπ' := compPerm_of_eq Q hπ
  have key : ∀ k, Top (orbitC (lkPart Q (A.biUnion AtomOf.val) pres k) ((rowZ Q.chi (j, u))^[Function.minimalPeriod π k])) ((dl Q pres (j, u) (Function.minimalPeriod π k) k : ℤ) - 1)
      (((pres.Q k).chi.order + 1) ^ dl Q pres (j, u) (Function.minimalPeriod π k) k) := fun k => by
    obtain ⟨n, hn, -⟩ := unitProof_ROTLINKS.2.2.1 Q (nz Q j) u A hA' pres Φ h π hπ'
    have h1 := onecomp Q _ _ _ pres Φ h (image_pow _ _ ht hT) k (conj_period hπ' k)
    have h2 := rank_of_rchi (hn k) (by rw [part_congr]; exact h1)
    rw [dl_eq]
    exact h2 ▸ top_of_cmr (hn k)
  have hsn : s = Module.finrank ℂ (LinearMap.ker (linC Q.chi (nz Q j, u) - 1)) := by rw [hs, thZ_eq]; rfl
  refine ⟨?_, key, fun k n hn => hn.2.2.2.1.2.2.symm.trans (key k).2.2.2.1.2.2, fun R hR => ?_⟩
  · exact exists_reps π
  · obtain ⟨h1, h2⟩ := linkform Q (nz Q j) u A hA' pres Φ h π hπ' R hR
    rw [← hsn] at h1 h2
    have e : ∀ k, dl Q pres (j, u) (Function.minimalPeriod π k) k = sC Q pres k (powP (nz Q j, u) (Function.minimalPeriod π k)) := fun k => dl_eq Q pres (j, u) _ k
    simp only [e]
    have hdeg : ((s - A.card : ℕ) : ℤ) - 1 = (s : ℤ) - A.card - 1 := by
      have : A.card ≤ s := by omega
      push_cast [this]; ring
    refine ⟨h1, ?_⟩
    rw [← hdeg]
    exact top_of_cmr h2
end Lnk

end PE13

section PE14
section Lin
open F1 F16 F18 F74 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSRED REM8
attribute [local instance] FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

section Prf
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

/-- the permutations of the vertices that are induced on the copy `ν` by linear maps that keep the fan -/
def linG (χ : Bicolouring cs) (m : ℕ) (Φ : Finset (Finset (Cop Bool (FussVtx B)))) (ν : Bool) : Subgroup (Equiv.Perm {v // v ∈ verts (cpfL cs χ m)}) where
  carrier := {F | ∃ L : ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)), (∀ v, L (ray χ m ν v.1) = ray χ m ν (F v).1) ∧ (fun c => L '' c) '' conesF χ m Φ = conesF χ m Φ}
  one_mem' := ⟨LinearEquiv.refl ℝ _, fun v => rfl, by
    refine (Set.image_congr fun c _ => ?_).trans (Set.image_id _)
    exact Set.image_id _⟩
  mul_mem' := by
    rintro F G ⟨L, h1, h2⟩ ⟨L', h1', h2'⟩
    refine ⟨L'.trans L, fun v => ?_, ?_⟩
    · rw [LinearEquiv.trans_apply, h1', h1]; rfl
    · conv_rhs => rw [← h2, ← h2', Set.image_image]
      refine Set.image_congr fun c _ => ?_
      rw [Set.image_image]; rfl
  inv_mem' := by
    rintro F ⟨L, h1, h2⟩
    refine ⟨L.symm, fun v => ?_, ?_⟩
    · rw [LinearEquiv.symm_apply_eq, h1, ← Equiv.Perm.mul_apply, mul_inv_cancel]; rfl
    · conv_lhs => rw [← h2, Set.image_image]
      convert Set.image_id _ using 1
      refine Set.image_congr fun c _ => ?_
      rw [Set.image_image]; simp

theorem linG_mk {Φ : Finset (Finset (Cop Bool (FussVtx B)))} {ν : Bool} {F : Equiv.Perm {v // v ∈ verts (cpfL cs χ m)}} (L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)))
    (hi : Function.Injective L) (h1 : ∀ v, L (ray χ m ν v.1) = ray χ m ν (F v).1) (h2 : ∀ s ∈ Φ, ∃ s' ∈ Φ, L '' coneOf (rhoC χ m) s = coneOf (rhoC χ m) s') : F ∈ linG χ m Φ ν := by
  refine ⟨LinearEquiv.ofInjectiveEndo L hi, fun v => h1 v, ?_⟩
  have hf : (conesF χ m Φ).Finite := by
    have : conesF χ m Φ = (fun s => coneOf (rhoC χ m) s) '' (Φ : Set _) := Set.ext fun c => ⟨fun ⟨s, h, e⟩ => ⟨s, h, e.symm⟩, fun ⟨s, h, e⟩ => ⟨s, h, e.symm⟩⟩
    rw [this]; exact Φ.finite_toSet.image _
  refine Set.eq_of_subset_of_ncard_le ?_ (le_of_eq (Set.ncard_image_of_injective _ (Set.image_injective.2 (LinearEquiv.ofInjectiveEndo L hi).injective)).symm) hf
  rintro _ ⟨c, ⟨s, hs, rfl⟩, rfl⟩
  obtain ⟨s', hs', e⟩ := h2 s hs
  exact ⟨s', hs', e⟩

theorem rotL_injv (θ : ℝ) : Function.Injective (rotL B θ) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨x, y⟩ h
  have h1 : Real.cos θ • x - Real.sin θ • y = 0 := congrArg Prod.fst h
  have h2 : Real.sin θ • x + Real.cos θ • y = 0 := congrArg Prod.snd h
  have hs := Real.sin_sq_add_cos_sq θ
  refine Prod.ext (Finsupp.ext fun i => ?_) (Finsupp.ext fun i => ?_)
  all_goals
    have e1 := DFunLike.congr_fun h1 i
    have e2 := DFunLike.congr_fun h2 i
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply] at e1 e2 ⊢
  · show x i = 0
    linear_combination Real.cos θ * e1 + Real.sin θ * e2 - x i * hs
  · show y i = 0
    linear_combination -Real.sin θ * e1 + Real.cos θ * e2 - y i * hs

theorem rotL2_injv (θ : ℝ) : Function.Injective (rotL B θ ∘ₗ rotL B θ) := by
  rw [LinearMap.coe_comp]; exact (rotL_injv θ).comp (rotL_injv θ)

/-- complex conjugation as a linear map -/
noncomputable def cjl (B : Type) : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)) := LinearMap.prodMap LinearMap.id (-LinearMap.id)

set_option maxHeartbeats 1000000 in
theorem linmaps_proof : LINMAPS := by
  intro B W _ _ M _ _ cs hM hn χ m hm
  obtain ⟨-, Φ, h1, ⟨h2, -⟩, h3, ⟨hw, hr, hc⟩, -, -⟩ := (JOIN68.unitProof_JOIN68).2.2.2.2.2.2.2.2.2.1 B W M cs hM hn.le χ m hm
  obtain ⟨R0, S0, hR0, hS0, hS2, aR, aS, cR, cS, h5, h6, -, -, -, hU⟩ := REM8.unitProof_REM8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 B W M cs hM χ m hm
  obtain ⟨-, hU⟩ := hU hn.ge
  have hR := FUSSRAY.unitProof_FUSSRAY B W M cs hM χ m hm
  have ij : ∀ v u : {v // v ∈ verts (cpfL cs χ m)}, ray χ m false v.1 = ray χ m false u.1 → v.1 = u.1 := fun v u e => by
    have h7 := (hR.2.1 v.1 v.2 false).2 u.1 u.2 false 1 one_pos
    rw [one_smul] at h7
    exact (h7 e).2
  have hrot : ∀ ν, R0 ∈ linG χ m Φ ν := fun ν => by
    refine linG_mk (rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) ∘ₗ rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2))) (rotL2_injv (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2))) (fun v => hR0 v ν) fun s hs => ?_
    obtain ⟨s', hs', e⟩ := hr s hs
    obtain ⟨s'', hs'', e'⟩ := hr s' hs'
    refine ⟨s'', hs'', ?_⟩
    rw [LinearMap.coe_comp, Set.image_comp]
    exact (congrArg _ e).trans e'
  have hcj : Function.Injective (cjl B) := fun x y h => by
    have a := congrArg Prod.fst h
    have b := congrArg Prod.snd h
    exact Prod.ext a (neg_injective b)
  have hS : ∀ ν, S0 ∈ linG χ m Φ ν := fun ν => by
    cases ν
    · exact linG_mk (cjl B) hcj (fun v => hS0 v) fun s hs => hc s hs
    · have : R0⁻¹ * S0 ∈ linG χ m Φ true := linG_mk (cjl B) hcj (fun v => hS2 v) fun s hs => hc s hs
      have h := Subgroup.mul_mem _ (hrot true) this
      rwa [mul_inv_cancel_left] at h
  have hact : ∀ (w : W) (T : Equiv.Perm {v // v ∈ verts (cpfL cs χ m)}), (∀ v, (T v).1 = fuAct cs w v.1) → ∀ ν, T ∈ linG χ m Φ ν := fun w T hT ν => by
    refine linG_mk (wL cs w) (fun x y h => FUSSFAN.wL_inj cs w h) (fun v => ?_) fun s hs => hw w s hs
    rw [hT]; exact (((hR.1 _ v.2).1 w).2 ν).symm
  have hcen : ∀ (z : W) (T T' : Equiv.Perm {v // v ∈ verts (cpfL cs χ m)}), (∀ v, (T' v).1 = fuAct cs z (T v).1) → ∀ ν, T ∈ linG χ m Φ ν → T' ∈ linG χ m Φ ν := fun z T T' h ν hT => by
    have : T' * T⁻¹ ∈ linG χ m Φ ν := hact z _ (fun v => by rw [Equiv.Perm.mul_apply, h, ← Equiv.Perm.mul_apply, mul_inv_cancel]; rfl) ν
    have h2 := Subgroup.mul_mem _ this hT
    rwa [inv_mul_cancel_right] at h2
  refine ⟨Φ, h1, h2, fun ν A hA => ?_, ⟨R0⁻¹, (R0 ^ m)⁻¹ * S0, ?_⟩, ?_⟩
  · rw [← h3 ν A hA]; exact Iff.rfl
  · have aP : ∀ k : ℕ, IsAutV (cpfL cs χ m) (R0 ^ k) := fun k => by
      induction k with
      | zero => intro f; exact Iff.rfl
      | succ k ih => rw [pow_succ]; exact autV_mul ih aR
    have cinv : ∀ {T : Equiv.Perm {v // v ∈ verts (cpfL cs χ m)}}, ComW cs _ T → ComW cs _ T⁻¹ := by
      intro T hT w v h
      have h1 : R3EVEN.fuAct cs w (T⁻¹ v).1 ∈ verts (cpfL cs χ m) := ((hR.1 _ (T⁻¹ v).2).1 w).1
      have h2 := hT w (T⁻¹ v) h1
      have h3 : T (T⁻¹ v) = v := Equiv.apply_symm_apply T v
      rw [h3] at h2
      have h4 : T ⟨_, h1⟩ = ⟨_, h⟩ := Subtype.ext h2
      rw [← h4]
      exact congrArg Subtype.val (Equiv.symm_apply_apply T _)
    have cmul : ∀ {T T' : Equiv.Perm {v // v ∈ verts (cpfL cs χ m)}}, ComW cs _ T → ComW cs _ T' → ComW cs _ (T * T') := by
      intro T T' hT hT' w v h
      have h1 : R3EVEN.fuAct cs w (T' v).1 ∈ verts (cpfL cs χ m) := ((hR.1 _ (T' v).2).1 w).1
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← hT w (T' v) h1]
      exact congrArg (fun u => (T u).1) (Subtype.ext (hT' w v h))
    have cP : ∀ k : ℕ, ComW cs _ (R0 ^ k) := fun k => by
      induction k with
      | zero => intro w v h; rfl
      | succ k ih => rw [pow_succ]; exact cmul ih cR
    refine ⟨autV_inv aR, autV_mul (autV_inv (aP m)) aS, cinv cR, cmul (cinv (cP m)) cS, fun v => by rw [h5], fun v => by rw [h6], fun R S₁ hR' hS => ?_⟩
    obtain rfl : R = R0 := Equiv.ext fun v => Subtype.ext (ij _ _ ((hR' v false).symm.trans (hR0 v false)))
    obtain rfl : S₁ = S0 := Equiv.ext fun v => Subtype.ext (ij _ _ ((hS v).symm.trans (hS0 v)))
    exact ⟨rfl, rfl⟩
  · intro R' S' a1 a2 a3 a4 a5 a6 F hF ν
    obtain ⟨z, -, z', -, e1, e2⟩ := hU R' S' a1 a2 a3 a4 a5 a6
    have hle : Subgroup.closure ({R', S'} ∪ {T | ∃ w : W, ∀ v, (T v).1 = fuAct cs w v.1}) ≤ linG χ m Φ ν := by
      refine (Subgroup.closure_le _).2 ?_
      rintro T ((rfl | rfl) | ⟨w, hT⟩)
      · exact hcen z R0⁻¹ _ (fun v => by rw [e1, h5]) ν (Subgroup.inv_mem _ (hrot ν))
      · exact hcen z' ((R0 ^ m)⁻¹ * S0) _ (fun v => by rw [e2, h6]) ν (Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _ (hrot ν) _)) (hS ν))
      · exact hact w T hT ν
    exact hle hF
end Prf
end Lin

end PE14

section PE15
section Pth

theorem path_vec {h : ℕ} (hh : 1 ≤ h) (i : Fin h) : ∑ j, pathM h i j * Real.sin (Real.pi * ((j : ℕ) + 1) / ((h : ℝ) + 1)) =
    2 * Real.cos (Real.pi / ((h : ℝ) + 1)) * Real.sin (Real.pi * ((i : ℕ) + 1) / ((h : ℝ) + 1)) := by
  have h0 : ((h : ℝ) + 1) ≠ 0 := by positivity
  let s : ℕ → ℝ := fun k => Real.sin (Real.pi * k / ((h : ℝ) + 1))
  have e1 : ∑ j, pathM h i j * Real.sin (Real.pi * ((j : ℕ) + 1) / ((h : ℝ) + 1)) = ∑ j ∈ Finset.range h, ((if j = i + 1 then s (j + 1) else 0) + if j + 1 = i then s (j + 1) else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => (if j = i + 1 then s (j + 1) else 0) + if j + 1 = i then s (j + 1) else 0)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : s ((j : ℕ) + 1) = Real.sin (Real.pi * ((j : ℕ) + 1) / ((h : ℝ) + 1)) := by simp [s]
    unfold pathM
    rw [Matrix.of_apply, ← this]
    split_ifs <;> first | omega | simp
  have a1 : ∑ j ∈ Finset.range h, (if j = i + 1 then s (j + 1) else 0) = s (i + 2) := by
    rw [Finset.sum_ite_eq' (Finset.range h) ((i : ℕ) + 1) (fun j => s (j + 1))]
    split_ifs with hi
    · rfl
    · have : (i : ℕ) + 2 = h + 1 := by have := i.2; rw [Finset.mem_range] at hi; omega
      show 0 = Real.sin _
      rw [this]; push_cast; rw [mul_div_assoc, div_self h0, mul_one, Real.sin_pi]
  have a2 : ∑ j ∈ Finset.range h, (if j + 1 = i then s (j + 1) else 0) = s i := by
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
    · rw [hi]; simp [s]
    · rw [Finset.sum_eq_single ((i : ℕ) - 1)]
      · rw [if_pos (by omega), Nat.sub_add_cancel hi]
      · intro j _ hj; rw [if_neg (by omega)]
      · intro hj; exact absurd (Finset.mem_range.2 (by have := i.2; omega)) hj
  rw [e1, Finset.sum_add_distrib, a1, a2]
  show Real.sin _ + Real.sin _ = _
  push_cast
  have b1 : Real.pi * ((i : ℕ) + 2 : ℝ) / ((h : ℝ) + 1) = Real.pi * ((i : ℕ) + 1) / ((h : ℝ) + 1) + Real.pi / ((h : ℝ) + 1) := by ring
  have b2 : Real.pi * ((i : ℕ) : ℝ) / ((h : ℝ) + 1) = Real.pi * ((i : ℕ) + 1) / ((h : ℝ) + 1) - Real.pi / ((h : ℝ) + 1) := by ring
  rw [b1, b2, Real.sin_add, Real.sin_sub]; ring

theorem pathev_proof : PATHEV := by
  intro h hh
  have h0 : (0 : ℝ) < (h : ℝ) + 1 := by positivity
  let p : Fin h → ℝ := fun j => Real.sin (Real.pi * ((j : ℕ) + 1) / ((h : ℝ) + 1))
  have hp : ∀ j, 0 < p j := fun j => by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ h0]
    have : ((j : ℕ) : ℝ) < h := by exact_mod_cast j.2
    nlinarith [Real.pi_pos]
  have key : ∀ i, ∑ j, pathM h i j * p j = 2 * Real.cos (Real.pi / ((h : ℝ) + 1)) * p i := path_vec hh
  constructor
  · refine Module.End.hasEigenvalue_of_hasEigenvector (x := p) ⟨Module.End.mem_eigenspace_iff.2 (funext fun i => ?_), fun e => ?_⟩
    · rw [Matrix.toLin'_apply]; exact key i
    · have := hp ⟨0, hh⟩; rw [e] at this; exact lt_irrefl _ this
  · intro r hr
    obtain ⟨x, hx, hx0⟩ := hr.exists_hasEigenvector
    have hx' : ∀ i, ∑ j, pathM h i j * x j = r * x i := fun i => by
      have := congrFun (Module.End.mem_eigenspace_iff.1 hx) i
      rw [Matrix.toLin'_apply] at this; exact this
    haveI : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |x j| / p j) Finset.univ_nonempty
    have hle : ∀ j, |x j| ≤ |x i| / p i * p j := fun j => by
      have := hi j (Finset.mem_univ _); rwa [div_le_iff₀ (hp j)] at this
    have hxi : 0 < |x i| := by
      rw [abs_pos]; intro e
      refine hx0 (funext fun j => ?_)
      have := hle j; rw [e] at this; simpa using this
    have h1 : r * |x i| ≤ 2 * Real.cos (Real.pi / ((h : ℝ) + 1)) * |x i| := by
      calc r * |x i| ≤ |r| * |x i| := mul_le_mul_of_nonneg_right (le_abs_self r) (abs_nonneg _)
        _ = |∑ j, pathM h i j * x j| := by rw [hx', abs_mul]
        _ ≤ ∑ j, |pathM h i j * x j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, pathM h i j * (|x i| / p i * p j) := Finset.sum_le_sum fun j _ => by
            have hn : 0 ≤ pathM h i j := by unfold pathM; rw [Matrix.of_apply]; split_ifs <;> norm_num
            rw [abs_mul, abs_of_nonneg hn]; exact mul_le_mul_of_nonneg_left (hle j) hn
        _ = |x i| / p i * ∑ j, pathM h i j * p j := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = _ := by rw [key]; field_simp [(hp i).ne']
    exact le_of_mul_le_mul_right h1 hxi
end Pth

end PE15

/-- bridge: -/
theorem Zc_bridge : @FCJOINE.Zc = @FCJOIND.Zc := rfl
/-- bridge: -/
theorem cnt_bridge : @FCJOINE.cnt = @FCJOIND.cnt := rfl
/-- bridge: -/
theorem GenPos_bridge : @FCJOINE.GenPos = @FCJOIND.GenPos := rfl
/-- bridge: -/
theorem KP_bridge : @FCJOINE.KP = @FCJOIND.KP := rfl
/-- bridge: -/
theorem ER_bridge : @FCJOINE.ER = @FCJOIND.ER := rfl
/-- bridge: -/
theorem rhoP_bridge : @FCJOINE.rhoP = @FCJOIND.rhoP := rfl
/-- bridge: -/
theorem ex_cy_bridge : @FCJOINE.ex_cy = @FCJOIND.ex_cy := rfl

/-- Source. The fan paper: Proposition 4.4 and Theorem 4.10 for m = 1, Remark 4.12, Lemma 4.6, Proposition 4.7, Lemma 7.6, Remark 5.15, Theorem 8.1, Theorem 9.7 and Example 13.6, with other statements of the text.

Hand proof. The theorem only assembles the statements of this file; each clause is proved on its own. The clauses for the results named above are `CHAR`, `KAPPA`, `CUTOPS`, `BALANCED`, `SRCMAPS`, `FUSSHOM`, `ALLLINKS`, `LABTWF`, `TABLEFT` and `TABRIGHT`, and the argument for each of them is in its own comment.

Fidelity. See the comments of the clauses. -/
theorem unitProof_FCJOINE : UNIT_FCJOINE :=
  ⟨char_proof, kappa_proof, cuts_proof, quotk_proof, cutops_proof, pathev_proof, label_proof, stark_proof, pairp_proof, lamtwo_proof, exchp_proof, tauc_proof, uvdet_proof, uvatwo_proof, wedge_proof, bothrot_proof, balanced_proof, srcmaps_proof, linksph_proof, compr_proof, smalls_proof, labtwf_proof, tableft_proof, tabright_proof, fusshom_proof, fusstwo_proof, ranktwo_proof, realsh_proof, posn_proof, signcnt_proof, delpark_proof, alllinks_proof, linmaps_proof⟩

end FCJOINE
