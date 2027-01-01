/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fussnp
public import Library.Steps.Fantrunc

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace FUSSARM

open F1 F16 FUSSPL
open FUSSRED (Cop)
open FANTRUNC (ip)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

section Defs
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W]

/-- `Γ_ij = -⟨α_i, α_j⟩` for `i ≠ j`, and `Γ_ii = 0` -/
noncomputable def Gam (M : CoxeterMatrix B) (i j : B) : ℝ := if i = j then 0 else -ip M (simpleRoot i) (simpleRoot j)

/-- `{i, j}` is an edge of the diagram; its label is `M i j`; it is simple if the label is `3` -/
def Edge (M : CoxeterMatrix B) (i j : B) : Prop := i ≠ j ∧ M i j ≠ 2

/-- the node `i` is big: `∑_j Γ_ij² ≥ 3` -/
def BigN (M : CoxeterMatrix B) (i : B) : Prop := 3 ≤ ∑ j, Gam M i j ^ 2

/-- `e_1, …, e_(r+1)` is an arm of length `r ≥ 1`: the nodes are different, and for `1 ≤ k ≤ r` the edge `{e_k, e_(k+1)}` is simple and `e_k` has no neighbours except `e_(k+1)` and,
for `k ≥ 2`, `e_(k-1)` -/
structure IsArm (M : CoxeterMatrix B) (r : ℕ) (e : ℕ → B) : Prop where
  one : 1 ≤ r
  inj : ∀ k l, 1 ≤ k → k ≤ r + 1 → 1 ≤ l → l ≤ r + 1 → e k = e l → k = l
  edge : ∀ k, 1 ≤ k → k ≤ r → M (e k) (e (k + 1)) = 3
  nbr : ∀ k, 1 ≤ k → k ≤ r → ∀ j, Edge M (e k) j → j = e (k + 1) ∨ (2 ≤ k ∧ j = e (k - 1))

/-- `ξ` is a positive eigenvector of `Γ` -/
def IsXi (M : CoxeterMatrix B) (ξ : B → ℝ) : Prop := (∀ i, 0 < ξ i) ∧ ∃ κ : ℝ, ∀ i, ∑ j, Gam M i j * ξ j = κ * ξ i

/-- `st` is the map `i ↦ i*`: `w_0 α_i = -α_(i*)`, `w_0 = F_h` -/
def IsStar {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (st : B → B) : Prop :=
  ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)

end Defs

/-! ### The numbers of the print, for `h` and `m` -/

/-- `φ = π / (mh + 2)` (the angle of `ζ`) -/
noncomputable def ph (h m : ℕ) : ℝ := Real.pi / ((m : ℝ) * h + 2)
/-- `θ = m φ = mπ / (mh + 2)` -/
noncomputable def th (h m : ℕ) : ℝ := (m : ℝ) * Real.pi / ((m : ℝ) * h + 2)

noncomputable def ps (h : ℕ) : ℝ := Real.pi / h
/-- `λ = 2 - 2 cos(ψ - θ)` -/
noncomputable def la (h m : ℕ) : ℝ := 2 - 2 * Real.cos (ps h - th h m)
/-- `T_k = sin(kθ + φ)`, `k ∈ ℤ` -/
noncomputable def T (h m : ℕ) (k : ℤ) : ℝ := Real.sin ((k : ℝ) * th h m + ph h m)
/-- `U_k = sin(kψ)`, `k ∈ ℤ` -/
noncomputable def U (h : ℕ) (k : ℤ) : ℝ := Real.sin ((k : ℝ) * ps h)
/-- `B_j = sin(θ + φ/2) sin(jθ) + j sin θ sin(φ/2) cos(jθ + φ)` -/
noncomputable def Bj (h m j : ℕ) : ℝ :=
  Real.sin (th h m + ph h m / 2) * Real.sin ((j : ℝ) * th h m) + (j : ℝ) * Real.sin (th h m) * Real.sin (ph h m / 2) * Real.cos ((j : ℝ) * th h m + ph h m)
/-- `P_j = (h/2) sin(jθ) + j sin φ cos(jθ + φ)` -/
noncomputable def Pj (h m j : ℕ) : ℝ := (h : ℝ) / 2 * Real.sin ((j : ℝ) * th h m) + (j : ℝ) * Real.sin (ph h m) * Real.cos ((j : ℝ) * th h m + ph h m)
/-- `δ = cos ψ cos(φ/2) - cos(θ + φ/2)` -/
noncomputable def del (h m : ℕ) : ℝ := Real.cos (ps h) * Real.cos (ph h m / 2) - Real.cos (th h m + ph h m / 2)
/-- `g = δ / cos(θ + φ/2)` -/
noncomputable def gg (h m : ℕ) : ℝ := del h m / Real.cos (th h m + ph h m / 2)

/-! ### The set `X`, the numbers `q_x`, `p_ij`, `N_ij` -/

section Carrier
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- **The set `X` with the numbers `b_x`** for the time `t` and the node `i`: the elements of `X` are places at times in `[t - h, t + 1]`; they are lifts of different and pairwise
compatible labels, that is, `⟨d_x, l_y⟩ = 0` for all different `x, y ∈ X` with `t_x ≤ t_y` (two different places in a window of `h + 2` consecutive times are lifts of different labels);
`b_x > 0`; and `l_(t-1,i) - l_(t+1,i) = ∑_(x ∈ X) b_x l_x`. -/
structure Car (χ : Bicolouring cs) (t : ℤ) (i : B) (X : Finset (ℤ × B)) (b : ℤ × B → ℝ) : Prop where
  plc : ∀ x ∈ X, IsPl χ x
  win : ∀ x ∈ X, t - χ.order ≤ x.1 ∧ x.1 ≤ t + 1
  cmp : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → x.1 ≤ y.1 → ip M (dv χ x) (lv χ y) = 0
  pos : ∀ x ∈ X, 0 < b x
  eq : lv χ (t - 1, i) - lv χ (t + 1, i) = ∑ x ∈ X, b x • lv χ x

/-- `θ_x = k_x θ + φ`, `k_x = t - t_x` -/
noncomputable def tx (h m : ℕ) (t : ℤ) (x : ℤ × B) : ℝ := ((t - x.1 : ℤ) : ℝ) * th h m + ph h m

/-- `q_x = (sin θ / sin θ_x) b_x` -/
noncomputable def qx (h m : ℕ) (t : ℤ) (b : ℤ × B → ℝ) (x : ℤ × B) : ℝ := Real.sin (th h m) / Real.sin (tx h m t x) * b x

/-- `p_ij = cos θ Γ_ij - sin θ ∑_(x ∈ X) b_x cot θ_x ⟨d_(t,j), l_x⟩` (used for `j ∈ I_t`) -/
noncomputable def pij (χ : Bicolouring cs) (m : ℕ) (t : ℤ) (X : Finset (ℤ × B)) (b : ℤ × B → ℝ) (i j : B) : ℝ :=
  Real.cos (th χ.order m) * Gam M i j - Real.sin (th χ.order m) * ∑ x ∈ X, b x * Real.cot (tx χ.order m t x) * ip M (dv χ (t, j)) (lv χ x)

open Classical in
/-- `N_ij = p_ij + ∑ q_x`, the sum over the `x ∈ X` with the node `j`; here `p_ij` counts as `0` for `j ∉ I_t` -/
noncomputable def Nent (χ : Bicolouring cs) (m : ℕ) (t : ℤ) (X : Finset (ℤ × B)) (b : ℤ × B → ℝ) (i j : B) : ℝ :=
  (if IsPl χ (t, j) then pij χ m t X b i j else 0) + ∑ x ∈ X with x.2 = j, qx χ.order m t b x

/-- **`N` is the matrix `(N_ij)`**: for each node `i` and each `t` with `i ∈ I_(t-1)` the row `i` of `N` is given by the set `X` and the numbers `b_x` for `t` and `i` -/
def IsNM (χ : Bicolouring cs) (m : ℕ) (N : Matrix B B ℝ) : Prop :=
  ∀ (t : ℤ) (i : B), IsPl χ (t - 1, i) → ∃ X b, Car χ t i X b ∧ ∀ j, N i j = Nent χ m t X b i j

/-- multiplication by `ζ^n`, `ζ = exp(πi/(mh+2))`, on `V_ℂ = V ⊕ iV`; a vector of `V_ℂ` is the pair (real part, imaginary part) -/
noncomputable def zp (χ : Bicolouring cs) (m : ℕ) (n : ℤ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : (B →₀ ℝ) × (B →₀ ℝ) :=
  ROTCM.rotL B ((n : ℝ) * ph χ.order m) z

/-- the vectors of an arm: `l_(s, e_k)` for `k ≥ 1`, and `l_(s, e_0) = 0` -/
noncomputable def le (χ : Bicolouring cs) (e : ℕ → B) (s : ℤ) (k : ℕ) : B →₀ ℝ := if k = 0 then 0 else lv χ (s, e k)

end Carrier

/-! ### The clauses -/

/-- `θ = mφ`, `hθ + 2φ = π` and `0 < 2φ ≤ θ < ψ` for `m ≥ 2`. -/
def ANGLES : Prop :=
  ∀ h m : ℕ, 2 ≤ h → 2 ≤ m → th h m = m * ph h m ∧ (h : ℝ) * th h m + 2 * ph h m = Real.pi ∧ 0 < 2 * ph h m ∧ 2 * ph h m ≤ th h m ∧ th h m < ps h

/-- There is exactly one map `i ↦ i*`. There is a positive eigenvector of `Γ`; for each
one, `∑_j Γ_ij ξ_j = 2 cos ψ ξ_i` and `ξ_(i*) = ξ_i`. For `i ∈ I_(t-1)`: `l_(t-1,i) + l_(t+1,i) = ∑_j Γ_ij l_(t,j)`. -/
def WAVE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    (∃! st : B → B, IsStar χ st) ∧ (∃ ξ, IsXi M ξ) ∧
    (∀ ξ, IsXi M ξ → (∀ i, ∑ j, Gam M i j * ξ j = 2 * Real.cos (ps χ.order) * ξ i) ∧ ∀ st, IsStar χ st → ∀ i, ξ (st i) = ξ i) ∧
    ∀ (t : ℤ) (i : B), IsPl χ (t - 1, i) → lv χ (t - 1, i) + lv χ (t + 1, i) = ∑ j, Gam M i j • lv χ (t, j)

/-- (1) There are exactly one set `X` and exactly one family `b_x > 0`, `x ∈ X`, as in `Car`. (2) `1 ≤ k_x ≤ h - 1` for `x ∈ X`, `k_x = t - t_x`. There is
an involution `x ↦ x'` of `X` with `k_(x') = h - k_x` and `b_(x') = b_x`. If `a ∈ X` has the latest time in `X`, then `b_a = -⟨d_(t+1,i), d_a⟩`.

Source. Lemma 4.2 of "Convex polytopes and cluster stability spaces from doubled cluster fans", for `m >= 2`.

Hand proof. Write `gamma` for the Coxeter element, `d_x` for the root and `l_x` for the weight vector of the place `x = (t_x, i_x)`. A power of `gamma` moves all places to times where the lemmas for
natural times apply.
(1) `(1 - gamma)(u - u')` has a canonical decomposition in the window from `t-h` to `t+1`; its places form the set `X` and its coefficients are the `b_x`. The decomposition exists and is unique.
(2) The bounds for the times come from the window and from the two equations. The map `x -> x' = (2t-h-s, j*)` for `x = (s, j)` is given by minus the element of `W` that maps `l_(s,j)` to
`l_(2t-s,j)`; it takes the equation to itself, so by uniqueness it permutes `X` and keeps the coefficients.
(3) Let `a` be the latest place of `X`. The places of `X` are compatible and `<d_a, l_a> = 1`, so `b_a = sum_x b_x <d_x, l_a>`. The products are antisymmetric, `<d_x, l_a> = -<d_a, l_(x+)>`, where `x+` is two
steps later, and `sum_x b_x l_(x+) = gamma(u - u') = d_(t+1,i)`. So `b_a = -<d_(t+1,i), d_a>`.

Fidelity. As printed, but for `m >= 2`; the case `m = 1` is `SEC9X.L98`. The coefficients are a function on all pairs, and the uniqueness is claimed on `X` only. The form is normalised by
`<alpha, alpha> = 1`; the bracket used here is twice this form, which agrees with the printed bracket. -/
def L1136 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ (t : ℤ) (i : B), IsPl χ (t - 1, i) →
      (∃ X b, Car χ t i X b ∧ ∀ X' b', Car χ t i X' b' → X' = X ∧ ∀ x ∈ X, b' x = b x) ∧
      ∀ X b, Car χ t i X b →
        (∀ x ∈ X, 1 ≤ t - x.1 ∧ t - x.1 ≤ (χ.order : ℤ) - 1) ∧
        (∃ σ : ℤ × B → ℤ × B, ∀ x ∈ X, σ x ∈ X ∧ σ (σ x) = x ∧ t - (σ x).1 = χ.order - (t - x.1) ∧ b (σ x) = b x) ∧
        ∀ a ∈ X, (∀ x ∈ X, x.1 ≤ a.1) → b a = -ip M (dv χ (t + 1, i)) (dv χ a)

/-- `θ + φ ≤ θ_x ≤ π - θ - φ`, `sin θ_x > 0`, `q_x > 0`. The relation is
`ζ^(m(t-1)+1) u + ζ^(m(t+1)+1) u' = ∑_(j ∈ I_t) p_ij ζ^(mt+1) l_(t,j) + ∑_(x ∈ X) q_x ζ^(m t_x) l_x`, `u = l_(t-1,i)`, `u' = l_(t+1,i)`. For `j ∈ I_t`: `p_ij ≥ 0`; `p_ij > 0` if `i` and `j` are
joined by an edge; and if `k_x = h/2` for all `x ∈ X`, then `p_ij = cos θ Γ_ij`.

Source. Lemma 4.3 of "Convex polytopes and cluster stability spaces from doubled cluster fans", for `m >= 2`.

Hand proof. Let `theta = pi/(mh+2)` and `h theta + 2 phi = pi`, and `theta_x = k_x theta + phi`. From `1 <= k_x <= h-1` we get `theta + phi <= theta_x <= pi - theta - phi`, so `sin theta_x > 0` and
`q_x > 0`. The exchange relation for the two ray vectors is the relation of `FUSSARM.L1136` after an injective linear map (an element of `W` and a rotation of the plane). So the coefficients
of the relation are `q_x`. The matrix entry is `p_ij = sum_x b_x g_x sin(theta_x - theta)/sin theta_x` with `g_x >= 0`. Each term is nonnegative. The sum `sum_x b_x g_x` is the entry `Gamma_ij` of
the diagram, so at an edge some `g_x b_x > 0` and `p_ij > 0`. If `k_x = h/2`, then `theta_x = pi/2` and the cotangent is zero.

Fidelity. `m >= 2`; the printed lemma has every `m >= 1`, and `m = 1` is `SEC9X.L98`. The range of `theta_x` and the positivity of `sin theta_x` and `q_x`, which are in the text of the paper, are part
of the statement. -/
def L1137 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m →
    ∀ (t : ℤ) (i : B), IsPl χ (t - 1, i) → ∀ X b, Car χ t i X b →
      (∀ x ∈ X, th χ.order m + ph χ.order m ≤ tx χ.order m t x ∧ tx χ.order m t x ≤ Real.pi - th χ.order m - ph χ.order m ∧ 0 < Real.sin (tx χ.order m t x) ∧ 0 < qx χ.order m t b x) ∧
      (∀ S : Finset B, (∀ j, j ∈ S ↔ IsPl χ (t, j)) →
        zp χ m (m * (t - 1) + 1) (lv χ (t - 1, i), 0) + zp χ m (m * (t + 1) + 1) (lv χ (t + 1, i), 0) =
          ∑ j ∈ S, pij χ m t X b i j • zp χ m (m * t + 1) (lv χ (t, j), 0) + ∑ x ∈ X, qx χ.order m t b x • zp χ m (m * x.1) (lv χ x, 0)) ∧
      ∀ j, IsPl χ (t, j) → 0 ≤ pij χ m t X b i j ∧ (Edge M i j → 0 < pij χ m t X b i j) ∧
        ((∀ x ∈ X, 2 * (t - x.1) = χ.order) → pij χ m t X b i j = Real.cos (th χ.order m) * Gam M i j)

/-- The shift of the times by `2k` carries the set `X` and the numbers `b_x` for `t` to those for `t + 2k`; so the numbers
`k_x` and `b_x` do not depend on `t`. There is exactly one matrix `N`; `N_ij ≥ p_ij ≥ 0`, and `N_ij > 0` if `i` and `j` are joined by an edge. -/
def NMAT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    (∀ (t k : ℤ) (i : B), IsPl χ (t - 1, i) → ∀ X b, Car χ t i X b → Car χ (t + 2 * k) i (X.image fun x => (x.1 + 2 * k, x.2)) fun x => b (x.1 - 2 * k, x.2)) ∧
    ∀ m : ℕ, 2 ≤ m → (∃! N : Matrix B B ℝ, IsNM χ m N) ∧ ∀ N, IsNM χ m N →
      (∀ i j, 0 ≤ N i j ∧ (Edge M i j → 0 < N i j)) ∧
      ∀ (t : ℤ) (i : B), IsPl χ (t - 1, i) → ∀ X b, Car χ t i X b → ∀ j, IsPl χ (t, j) → 0 ≤ pij χ m t X b i j ∧ pij χ m t X b i j ≤ N i j

/-- Then `f_i ≥ 0` and
`∑_j N_ij f_j ≤ 2 f_i`.

Source. Lemma 4.4 of "Convex polytopes and cluster stability spaces from doubled cluster fans", for `m >= 2`.

Hand proof. `f` is convex and positively homogeneous, so `f(z+z') <= f(z) + f(z')`. The number `zeta` has a power equal to `-1`, so `f(-z) = f(z)` and `2 f(z) >= f(0) = 0`. The vector `l_x` of a place `x = (s, j)`
is in the orbit of the weight of `j`, so `f(zeta^k l_x) = f_j` for every integer `k`. Take the relation of `FUSSARM.L1137` for the node `i`. One cone of the fan contains all the vectors on its right side: they come
from two linked facets, one with the lifts of a cluster that contains the labels of `X`, and one with the places at the times `t` and `t+1`. The coefficients are nonnegative, so `f` has the value
`sum_j N_ij f_j` on the right side. The left side is a sum of two vectors with the value `f_i` each, so the value there is at most `2 f_i`.

Fidelity. `m >= 2`; the case `m = 1` is `SEC9X.L99`. The invariance of `f` is a hypothesis, as in the paper. The fan is any set of cones on the ray vectors that satisfies the definition of the fan of level `m`. -/
def L1138 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m →
    ∀ Φ, FUSSNP.IsClusterFan cs χ m Φ → ∀ f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ, FUSSNP.LinearOnFan (FUSSNP.rays χ m) Φ f → ConvexOn ℝ Set.univ f →
      (∀ (w : W) z, f (F16.CoxeterSystem.geometricRepresentation cs w z.1, F16.CoxeterSystem.geometricRepresentation cs w z.2) = f z) → (∀ z, f (zp χ m 1 z) = f z) →
      ∀ N, IsNM χ m N → ∀ i, 0 ≤ f (TWM.fundW M i, 0) ∧ ∑ j, N i j * f (TWM.fundW M j, 0) ≤ 2 * f (TWM.fundW M i, 0)

/-- (2) If `g ≥ 0`, `y_j ≥ ξ_j` for all `j`, and `y_j ≥ (1 + g) ξ_j` if there is a place
`(t_x, j)` in `X_i`, then `∑_j N_ij y_j ≥ (2 - λ + 2g sin θ sin ψ) ξ_i`. (3) If `h` is even and `ξ_j ≤ ξ_i` for all `j` with `α_j ∈ W α_i`, then `k_x = h/2` for all `x ∈ X_i`.

Source. Lemma 4.5 of "Convex polytopes and cluster stability spaces from doubled cluster fans", for `m >= 2`.

Hand proof. Let `xi` be the positive eigenvector of the diagram, `psi = pi/h`, and let `M` be the real linear map to the plane with `M(l_x) = xi_x exp(i psi (t_x - t))`; then `|M(d_x)| = 2 sin(psi) xi_x`.
(1) Apply `M` to the relation `u - u' = sum_x b_x l_x` and to the vector relation with the coefficients `p_ij`. This gives `2 sin(psi) xi_i = sum_x b_x xi_x sin(k_x psi)` and
`2 cos(theta) cos(psi) xi_i = sum_j p_ij xi_j + sin(theta) sum_x b_x xi_x cot(theta_x) cos(k_x psi)`. Multiply the first by `sin(theta)` and add. With `sin(theta) b_x = q_x sin(theta_x)` the
difference `sum_j N_ij xi_j - (2 - lambda) xi_i` is `sum_x q_x xi_x (1 - cos(theta_x - k_x psi)) >= 0`.
(2) The first equation gives `sum_x b_x xi_x >= 2 sin(psi) xi_i`. Since `p_ij >= 0` and `q_x >= sin(theta) b_x`, `sum_j N_ij (y_j - xi_j) >= sum_x q_x g xi_x >= 2 g sin(theta) sin(psi) xi_i`. Now use (1).
(3) Let `a` be the latest place of `X` and `d = d_(t+1,i)`. The reflection in `d_a` maps `d` to `d + b_a d_a`, a root in the orbit of `alpha_i`, up to the sign the root of a place with a node `j`, and `xi_j <= xi_i`.
So `|M(d) + b_a M(d_a)| <= |M(d)|` with `b_a > 0`, and `M(d)`, `M(d_a)` have a negative inner product. The angle between them is `(k_a + 1) psi <= pi`, so `k_a + 1 > h/2`, and `k_a >= h/2` as `h` is even. All
`k_x >= k_a`, and the involution `k -> h - k` of `FUSSARM.L1136` gives equality.

Fidelity. `m >= 2` for (1) and (2); part (3) has no `m`. The case `m = 1` of (1) and (3) is in `SEC9X.L910`. "`k_x = h/2`" is written as `2 (t - t_x) = h`. -/
def L1139 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ξ, IsXi M ξ → ∀ (t : ℤ) (i : B), IsPl χ (t - 1, i) → ∀ X b, Car χ t i X b →
      (∀ m : ℕ, 2 ≤ m → ∀ N, IsNM χ m N →
        (∑ j, N i j * ξ j = (2 - la χ.order m) * ξ i + ∑ x ∈ X, qx χ.order m t b x * ξ x.2 * (1 - Real.cos (tx χ.order m t x - ((t - x.1 : ℤ) : ℝ) * ps χ.order)) ∧
          (2 - la χ.order m) * ξ i ≤ ∑ j, N i j * ξ j) ∧
        ∀ (g : ℝ) (y : B → ℝ), 0 ≤ g → (∀ j, ξ j ≤ y j) → (∀ j, (∃ x ∈ X, x.2 = j) → (1 + g) * ξ j ≤ y j) →
          (2 - la χ.order m + 2 * g * Real.sin (th χ.order m) * Real.sin (ps χ.order)) * ξ i ≤ ∑ j, N i j * y j) ∧
      (Even χ.order → (∀ j, (∃ w : W, F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot i) = simpleRoot j) → ξ j ≤ ξ i) → ∀ x ∈ X, 2 * (t - x.1) = χ.order)

/-- (1) `∑_j Γ_ij² < 4`, and the label of each edge is `3`, `4` or `5`; if `i` is not big and has an edge that is not simple, then `i` has only one
neighbour, and this neighbour is big. (2) If `b` is big, then `b* = b`, `h` is even, and `k_x = h/2` for all `x ∈ X_b`. (3) If `b` is big, there is an arm with `e_(r+1) = b`; for each
such arm `h ≥ 2r + 4` and `ξ_(e_k) U_(r+1) = ξ_b U_k` for `1 ≤ k ≤ r + 1`. (4) If some node is big, and `i` is not big and has only simple edges, there are exactly one arm with a big node
`e_(r+1)` and exactly one `k ≤ r` with `i = e_k`. (5) If no node is big, then all edges are simple, the diagram is a path with `n` nodes, and `h = n + 1`.

Source. Lemma 4.6 of "Convex polytopes and cluster stability spaces from doubled cluster fans".

Hand proof. A node `i` is big if `D_i = sum_j Gamma_ij^2 >= 3`. Let `kappa = 2 cos(psi)`, `psi = pi/h`; the positive eigenvector satisfies `sum_j Gamma_ij xi_j = kappa xi_i`.
(1) From `kappa xi_j >= Gamma_ij xi_i` we get `D_i <= kappa^2 < 4`. As `n >= 3`, one node of each edge has a second neighbour, so `Gamma_ij^2 + 1 < 4` and the label is 3, 4 or 5. If `D_i < 3` and `i` has an edge
with `Gamma^2 >= 2`, there is no room for a second neighbour of `i`; so its neighbour has another one and is big.
(2) If `b` is big and `j <> b` is joined to `b` by edges with odd labels, then `xi_j < xi_b`: the first step from `b` decreases `xi` because `D_b >= 3`, and the equation of the eigenvector makes the entries go on
decreasing. The node `b*` is joined to `b` by odd edges and `xi_(b*) = xi_b`, so `b* = b`. The times of the places of `b` and `b*` then show that `h` is even, and `FUSSARM.L1139` (3) gives `k_x = h/2`.
(3) A big node has a simple edge, and this edge is the last edge of an arm. On an arm the equation of the eigenvector gives `xi_(e_k) U_1 = xi_(e_1) U_k`, `U_k = sin(k psi)`. The inequality for `D_b >= 3` at the
last node gives `cos((r+2) psi) >= 0`, so `h >= 2r+4`.
(4) Remove the big nodes and the nodes with an edge that is not simple. A remaining component is a path with simple edges, and exactly one edge leaves it, because `xi` increases along an arm to its big end. So the
component with the big node is an arm, and two arms through one of its nodes are equal.
(5) With no big node all edges are simple and each node has at most two neighbours. The diagram is a tree, so it is a path, and `U_(n+1) = 0` with `U_k > 0` for `k <= n` gives `h = n+1`.

Fidelity. `n >= 3`, as in the paper, and the same five parts. An arm is a map from the natural numbers to the nodes of which only the values at `1, ..., r+1` count; so "exactly one arm" is stated as equality
of the lengths and of these values. `k_x = h/2` is written as `2 (t - t_x) = h`. -/
def L1140 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs, 3 ≤ Fintype.card B →
    ((∀ i, ∑ j, Gam M i j ^ 2 < 4) ∧ (∀ i j, Edge M i j → M i j = 3 ∨ M i j = 4 ∨ M i j = 5) ∧
      ∀ i j, ¬ BigN M i → Edge M i j → M i j ≠ 3 → BigN M j ∧ ∀ k, Edge M i k → k = j) ∧
    (∀ b, BigN M b → (∀ st, IsStar χ st → st b = b) ∧ Even χ.order ∧ ∀ (t : ℤ) X c, IsPl χ (t - 1, b) → Car χ t b X c → ∀ x ∈ X, 2 * (t - x.1) = χ.order) ∧
    (∀ b, BigN M b → (∃ r e, IsArm M r e ∧ e (r + 1) = b) ∧ ∀ r e, IsArm M r e → e (r + 1) = b →
      2 * r + 4 ≤ χ.order ∧ ∀ ξ, IsXi M ξ → ∀ k : ℕ, 1 ≤ k → k ≤ r + 1 → ξ (e k) * U χ.order (r + 1) = ξ b * U χ.order k) ∧
    ((∃ b, BigN M b) → ∀ i, ¬ BigN M i → (∀ j, Edge M i j → M i j = 3) →
      ∃ r e, IsArm M r e ∧ BigN M (e (r + 1)) ∧ (∃! k, 1 ≤ k ∧ k ≤ r ∧ e k = i) ∧
        ∀ r' e', IsArm M r' e' → BigN M (e' (r' + 1)) → (∃ k, 1 ≤ k ∧ k ≤ r' ∧ e' k = i) → r' = r ∧ ∀ k, 1 ≤ k → k ≤ r + 1 → e' k = e k) ∧
    ((∀ b, ¬ BigN M b) → (∀ i j, Edge M i j → M i j = 3) ∧ χ.order = Fintype.card B + 1 ∧
      ∃ e : ℕ → B, (∀ i, ∃! k, 1 ≤ k ∧ k ≤ Fintype.card B ∧ e k = i) ∧
        ∀ k l, 1 ≤ k → k ≤ Fintype.card B → 1 ≤ l → l ≤ Fintype.card B → (Edge M (e k) (e l) ↔ l = k + 1 ∨ k = l + 1))

/-- `a_s = l_(s,e_1)` and `l_(s,e_0) = 0`. (1) For `0 ≤ k ≤ r`: `l_(s+k,e_(k+1)) - l_(s+k+1,e_k) = a_s` if `e_1 ∈ I_s`, and
`l_(s+1,e_(k+1)) - l_(s,e_k) = a_(s+k+1)` if `e_1 ∈ I_(s+k+1)`. (2) For `1 ≤ k ≤ r`, `2k ≤ h` and all real `y_j`:
`T_k ∑_j N_(e_k j) y_j = T_(k-1) y_(e_(k+1)) + T_(k+1) y_(e_(k-1)) + sin θ (y_(e_1) + y_(e_1*))`, without the term with `y_(e_0)` for `k = 1`. (3) Let `h ≥ 2r + 4`; let `i` be a node that is not in
the arm, `e_(r+1)` the only neighbour of `i`, `e_r` and `i` the only neighbours of `e_(r+1)`, and the label of `{i, e_(r+1)}` be `4` or `5`. Then each place in `X_i` is of the form
`(s, e_1)` or `(s, e_1*)`.

Source. Lemma 4.7 of "Convex polytopes and cluster stability spaces from doubled cluster fans"; part (2) for `m >= 2`.

Hand proof. (1) Induction on `k`. For `k = 0` both formulas are clear. The wave relation `l_(s-1,e_k) + l_(s+1,e_k) = l_(s,e_(k-1)) + l_(s,e_(k+1))` changes the left sides for `k` into the left sides for `k-1`.
(2) Let `i = e_k`, and let `t` be a time with `i` in `I_(t-1)`. By (1), `u - u' = l_x + l_(x')` with `x = (t-k, e_1)` and `x' = (t+k-h, e_1*)`. These places are equal, or they are different and compatible; so by the
uniqueness in `FUSSARM.L1136` they form the set `X`, with the coefficients 1 (or 2 if they are equal). Both sines `sin(theta_x)` are `T_k = sin(k theta + phi)`, so the numbers `q_x` contribute
`sin(theta) (y_(e_1) + y_(e_1*))/T_k`. The numbers `p_(e_k j)` are the coefficients of `cos(theta) (u + u') - sin(theta) cot(theta_x) (l_x - l_(x'))`, that is, `T_(k-1)/T_k` at `e_(k+1)`, `T_(k+1)/T_k` at `e_(k-1)`, and
0 at the other nodes. Multiply the row by `T_k`.
(3) Let `g = Gamma` for the edge from `i` to `e_(r+1)`. The wave relations at `i` and at `e_(r+1)`, with (1) for `k = r`, give `g (u - u') = l_x + l_(x')` with `x = (t-r-2, e_1)` and `x' = (t+r+2-h, e_1*)`. As `h >= 2r+4`, both
are in the window. The product of `d_(x')` and `l_x` is `-(g^4 - 3 g^2 + 1)`. For the label 5 it is 0, so the two places are compatible; for the label 4 it is 1, and then the places are equal. The uniqueness of `X`
gives the claim.

Fidelity. Part (2) is for `m >= 2`; the printed part has every `m >= 1`, and `m = 1` is `SEC9X.L911`. Parts (1) and (3) are as printed. The vector `l_(s,e_0) = 0` is a convention of the definition. -/
def L1141 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ r e, IsArm M r e →
      (∀ k : ℕ, k ≤ r → ∀ s : ℤ, (IsPl χ (s, e 1) → le χ e (s + k) (k + 1) - le χ e (s + k + 1) k = lv χ (s, e 1)) ∧
        (IsPl χ (s + k + 1, e 1) → le χ e (s + 1) (k + 1) - le χ e s k = lv χ (s + k + 1, e 1))) ∧
      ∀ st, IsStar χ st →
        (∀ m : ℕ, 2 ≤ m → ∀ N, IsNM χ m N → ∀ k : ℕ, 1 ≤ k → k ≤ r → 2 * k ≤ χ.order → ∀ y : B → ℝ,
          T χ.order m k * ∑ j, N (e k) j * y j =
            T χ.order m (k - 1) * y (e (k + 1)) + (if k = 1 then 0 else T χ.order m (k + 1) * y (e (k - 1))) + Real.sin (th χ.order m) * (y (e 1) + y (st (e 1)))) ∧
        (2 * r + 4 ≤ χ.order → ∀ i, (∀ k, 1 ≤ k → k ≤ r + 1 → e k ≠ i) → (∀ j, Edge M i j ↔ j = e (r + 1)) → (∀ j, Edge M (e (r + 1)) j ↔ j = e r ∨ j = i) →
          (M i (e (r + 1)) = 4 ∨ M i (e (r + 1)) = 5) → ∀ (t : ℤ) X b, IsPl χ (t - 1, i) → Car χ t i X b → ∀ x ∈ X, x.2 = e 1 ∨ x.2 = st (e 1))

/-- `h ≥ 2` and `m ≥ 2` are integers. (1) `B_0 = 0`, `B_j > 0` for `1 ≤ j ≤ h/2`, and `T_(k-1) B_(k+1) + T_(k+1) B_(k-1) + 2 sin θ B_1 = 2 T_k B_k` for `k ≥ 1`.
(2) `P_(h-j) = P_j` for `0 ≤ j ≤ h`, `P_0 = 0`, `P_j > 0` for `1 ≤ j ≤ h - 1`; if `h ≥ 5`, then `T_(k-1) P_(k+1) + T_(k+1) P_(k-1) + 2 sin θ P_1 > 2 T_k P_k` for `k ≥ 1`.

Source. Lemma 4.8 of "Convex polytopes and cluster stability spaces from doubled cluster fans", for `m >= 2`.

Hand proof. Let `H_j = c sin(j theta) + c' j cos(j theta + phi)`; `B_j` and `P_j` have this form. The product formulas for sine and cosine give, for `k >= 1`,
`T_(k-1) H_(k+1) + T_(k+1) H_(k-1) + 2 sin(theta) H_1 - 2 T_k H_k = 2 sin(theta) (c sin(theta) (1 - cos(phi)) - c' (cos(theta) - cos(theta + phi)))`.
(1) For `B_j`, `c = sin(theta + phi/2)` and `c' = sin(theta) sin(phi/2)`, and the right side is 0. For `1 <= j <= h/2` we have `0 < j theta + phi <= pi/2`, so both terms of `B_j` are nonnegative and the first one is
positive.
(2) From `h theta + 2 phi = pi`: `sin((h-j) theta) = sin(j theta + 2 phi)` and `cos((h-j) theta + phi) = -cos(j theta + phi)`. This gives `P_(h-j) = P_j`. So `P_j > 0` for `j <= h/2`, as in (1), and for the other `j`
by the symmetry. For `c = h/2`, `c' = sin(phi)` the right side of the formula is `4 sin(theta) sin(phi/2)^2 ((h/2 - 1) sin(theta) - sin(theta + phi))`. As `phi <= theta/2`,
`sin(theta + phi) < (3/2) sin(theta) <= (h/2 - 1) sin(theta)` for `h >= 5`.

Fidelity. `m >= 2`. The printed lemma also has `m = 1`, with `h >= 6` for the strict inequality; this case is not in this statement. `h >= 2` is any integer; no group occurs. -/
def L1142 : Prop :=
  ∀ h m : ℕ, 2 ≤ h → 2 ≤ m →
    (Bj h m 0 = 0 ∧ (∀ j, 1 ≤ j → 2 * j ≤ h → 0 < Bj h m j) ∧
      ∀ k : ℕ, 1 ≤ k → T h m (k - 1) * Bj h m (k + 1) + T h m (k + 1) * Bj h m (k - 1) + 2 * Real.sin (th h m) * Bj h m 1 = 2 * T h m k * Bj h m k) ∧
    (∀ j, j ≤ h → Pj h m (h - j) = Pj h m j) ∧ Pj h m 0 = 0 ∧ (∀ j, 1 ≤ j → j ≤ h - 1 → 0 < Pj h m j) ∧
      (5 ≤ h → ∀ k : ℕ, 1 ≤ k → 2 * T h m k * Pj h m k < T h m (k - 1) * Pj h m (k + 1) + T h m (k + 1) * Pj h m (k - 1) + 2 * Real.sin (th h m) * Pj h m 1)

/-- Then `θ + φ/2 ≤ (5/4) θ < π/2`, and (1) `g > 0` and `λ ≤ 2g sin θ sin ψ`; (2) `B_k / B_(r+1) ≥ U_k / U_(r+1)` for
`1 ≤ k ≤ r + 1`, and `B_1 / B_(r+1) ≥ (1 + g) U_1 / U_(r+1)`; (3) `cos θ (B_r / B_(r+1) - U_r / U_(r+1)) > λ`.

Source. Lemma 4.9 of "Convex polytopes and cluster stability spaces from doubled cluster fans".

Hand proof. The bound for the angles follows from `2 phi <= theta` and `h >= 6`.
(1) `delta > 0`, and `lambda = 2 - 2 cos(psi - theta) <= (psi - theta)^2`, where `h (psi - theta) = 2 phi <= theta`. Elementary bounds for sine and cosine give `lambda cos(theta + phi/2) <= 2 delta sin(theta) sin(psi)`.
(2) Let `Z_j = B_j U_(j+1) - B_(j+1) U_j`. The recursions of the two sequences give
`Z_(j+1) - Z_j = 2 U_(j+1) (sin(theta)^2 sin(phi/2) T_(j+1) - (cos(theta) - cos(psi)) B_(j+1)) >= 0` in the range `2(j+1)+4 <= h`, and `Z_1 = 2 delta sin(theta) sin(theta + phi) sin(psi) > 0`. So `Z_j > 0` for
`1 <= j <= r`, and `B_j/U_j` decreases. This is the first claim. As `(1 + g) B_2/U_2 = B_1/U_1` and `B_(r+1)/U_(r+1) <= B_2/U_2`, the second claim follows.
(3) `B_r/B_(r+1) - U_r/U_(r+1) = Z_r/(B_(r+1) U_(r+1)) >= Z_1/(B_(r+1) U_(r+1))`. With `U_(r+1) <= cos(psi)`, the case `k = 2` of (2), the claim (1) and `sin(theta) cos(psi) < cos(theta) sin(psi)`, this number times
`cos(theta)` is larger than `lambda`.

Fidelity. The same range `m >= 2`, `r >= 1`, `h >= 2r+4`. The bound for the angles, which is a sentence of the printed lemma, is the first clause. -/
def L1143 : Prop :=
  ∀ r h m : ℕ, 1 ≤ r → 2 * r + 4 ≤ h → 2 ≤ m →
    (th h m + ph h m / 2 ≤ 5 / 4 * th h m ∧ 5 / 4 * th h m < Real.pi / 2) ∧
    (0 < gg h m ∧ la h m ≤ 2 * gg h m * Real.sin (th h m) * Real.sin (ps h)) ∧
    ((∀ k : ℕ, 1 ≤ k → k ≤ r + 1 → U h k / U h (r + 1) ≤ Bj h m k / Bj h m (r + 1)) ∧ (1 + gg h m) * (U h 1 / U h (r + 1)) ≤ Bj h m 1 / Bj h m (r + 1)) ∧
    la h m < Real.cos (th h m) * (Bj h m r / Bj h m (r + 1) - U h r / U h (r + 1))

/-- **The test vector.** There is a vector `y` with positive entries, `2 y <= N y`, and strict inequality in at least one entry.

Source. Proposition 4.10 of "Convex polytopes and cluster stability spaces from doubled cluster fans", for `m >= 2`.

Hand proof. Case 1, no big node. By `FUSSARM.L1140` (5) the diagram is a path with simple edges and `h = n+1`; put `y_k = P_k`. By the symmetry `P_(h-k) = P_k` it is enough to look at `2k <= h`. The row of `FUSSARM.L1141` (2)
and the strict inequality of `FUSSARM.L1142` (2) give `2 y_k < sum_j N_kj y_j`.
Case 2, there is a big node. On each arm `e_1, ..., e_(r+1) = b` with a big node `b` put `y_(e_k) = xi_b B_k/B_(r+1)`, and `y = xi` at all other nodes. By `FUSSARM.L1143` (2), `y >= xi`, and `y >= (1 + g) xi` at the first node of
an arm. The rows at `e_1, ..., e_r` are equalities by the recursion of `B`. At a big node `b` all `k_x = h/2`, so `p_bj = cos(theta) Gamma_bj`, and the gain `cos(theta) (y_(e_r) - xi_(e_r))` is larger than the loss
`lambda xi_b` by `FUSSARM.L1143` (3); this row is strict. At a node behind an edge with the label 4 or 5 the places of `X` are at the first node of the arm or its image under the star map, so
`FUSSARM.L1139` (2) and `FUSSARM.L1143` (1) give the row.
In both cases `y >= 0`, `2 y <= N y` and one inequality is strict. The formal proof keeps only this and then removes zeros: replace `y` by `y + N y`; since `N` has nonnegative entries and
`N_ij > 0` at each edge of the connected diagram, the two properties stay and the number of the zeros decreases, until all entries are positive.

Fidelity. `m >= 2`, `h > 4` and `n >= 3`. The printed proposition also has `m = 1` for groups with more than ten reflections; this case is not in this statement. The removal of zeros is not in the printed proof,
which has `y > 0` at once. -/
def P1144 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs, 3 ≤ Fintype.card B → 4 < χ.order →
    ∀ m : ℕ, 2 ≤ m → ∀ N, IsNM χ m N → ∃ y : B → ℝ, (∀ i, 0 < y i) ∧ (∀ i, 2 * y i ≤ ∑ j, N i j * y j) ∧ ∃ i, 2 * y i < ∑ j, N i j * y j

/-- if `n ≥ 3`, `h > 4`, `m ≥ 2`, and `f_i ≥ 0` are numbers with `∑_j N_ij f_j ≤ 2 f_i` for all `i`, then `f_i = 0` for all `i`. -/
def ALLZERO : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs, 3 ≤ Fintype.card B → 4 < χ.order →
    ∀ m : ℕ, 2 ≤ m → ∀ N, IsNM χ m N → ∀ f : B → ℝ, (∀ i, 0 ≤ f i) → (∀ i, ∑ j, N i j * f j ≤ 2 * f i) → ∀ i, f i = 0

/-- "For `n ≥ 3` the condition `h > 4` excludes only the type `A_3`". The type `A_3`: the nodes are three different nodes `a, b, c`, the labels of `{a, b}`
and `{b, c}` are `3`, and `a`, `c` are not joined. -/
def ONLYA3 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs, 3 ≤ Fintype.card B →
    (¬ 4 < χ.order ↔ ∃ a b c : B, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ (∀ i, i = a ∨ i = b ∨ i = c) ∧ M a b = 3 ∧ M b c = 3 ∧ M a c = 2)

def UNIT_FUSSARM : Prop :=
  ANGLES ∧ WAVE ∧ L1136 ∧ L1137 ∧ NMAT ∧ L1138 ∧ L1139 ∧ L1140 ∧ L1141 ∧ L1142 ∧ L1143 ∧ P1144 ∧ ALLZERO ∧ ONLYA3

end FUSSARM

namespace FUSSARM

open FANTRUNC (ip)

open F1 F16 F74 VIII93U
open FANPOLY (bit)

section Bridge
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

/-- `2 ω_i` -/
noncomputable def om (M : CoxeterMatrix B) (i : B) : B →₀ ℝ := (2 : ℝ) • TWM.fundW M i

include cs in
theorem om_wt : IsFundamentalWeights M (om M) := by
  obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights cs
  intro i j
  have key : ∀ j : B, TWM.corootPair M (TWM.fundW M i) j = if j = i then 1 else 0 := by
    have h : ∃ x : B →₀ ℝ, ∀ j : B, TWM.corootPair M x j = if j = i then 1 else 0 := by
      refine ⟨(1 / 2 : ℝ) • ω i, fun j => ?_⟩
      unfold TWM.corootPair
      rw [F16.Glue.geometricForm_simpleRoot_self, map_smul, LinearMap.smul_apply, F16.Glue.geometricForm_comm, hω i j, smul_eq_mul]
      split_ifs <;> norm_num
    unfold TWM.fundW
    convert Classical.epsilon_spec h
  have h1 := key j
  unfold TWM.corootPair at h1
  rw [F16.Glue.geometricForm_simpleRoot_self, div_one] at h1
  unfold om
  rw [map_smul, smul_eq_mul, F16.Glue.geometricForm_comm]
  exact h1

theorem Fw_add (t k : ℤ) : FUSSPL.Fw χ (t + 2 * k) = (χ.prod false * χ.prod true) ^ k * FUSSPL.Fw χ t := by
  unfold FUSSPL.Fw
  rw [show (t + 2 * k) / 2 = k + t / 2 by omega, show (t + 2 * k) % 2 = t % 2 by omega, zpow_add, mul_assoc]

noncomputable def el (k : ℤ) : W := χ.prod false * (χ.prod false * χ.prod true) ^ k

theorem xw_el {k : ℤ} (q : ℕ) : xw cs χ q = el cs χ k * FUSSPL.Fw χ ((q : ℤ) - 2 * k) := by
  rw [← FUSSNP.gT_xw, FUSSFAN.gT_F]
  have h := Fw_add cs χ ((q : ℤ) - 2 * k) k
  rw [sub_add_cancel] at h
  rw [h]; unfold el; rw [mul_assoc]

/-- `(q, j) ↦ (q - 2k, j)` -/
def em (k : ℤ) (y : ℕ × B) : ℤ × B := ((y.1 : ℤ) - 2 * k, y.2)

omit [Fintype B] [DecidableEq B] in
theorem em_inj (k : ℤ) : Function.Injective (em k : ℕ × B → ℤ × B) := fun x y h => by
  have h1 : (x.1 : ℤ) - 2 * k = y.1 - 2 * k := congrArg Prod.fst h
  have h2 : x.2 = y.2 := (congrArg Prod.snd h : (em k x).2 = (em k y).2)
  exact Prod.ext (by omega) h2

theorem lv_em (k : ℤ) (y : ℕ × B) : FANRHO.lv cs χ (om M) y = (2 : ℝ) • ϱ (el cs χ k) (FUSSPL.lv χ (em k y)) := by
  unfold FANRHO.lv FUSSPL.lv om em
  rw [map_smul, xw_el cs χ (k := k), F16.Glue.geometricRepresentation_mul_apply]

theorem rt_em (k : ℤ) (y : ℕ × B) : FANRHO.rt cs χ y = ϱ (el cs χ k) (FUSSPL.dv χ (em k y)) := by
  unfold FANRHO.rt FUSSPL.dv em
  rw [xw_el cs χ (k := k), F16.Glue.geometricRepresentation_mul_apply]

theorem ip_em (k : ℤ) (x y : ℕ × B) : ip M (FUSSPL.dv χ (em k x)) (FUSSPL.lv χ (em k y)) = ⟪FANRHO.rt cs χ x, FANRHO.lv cs χ (om M) y⟫ := by
  rw [rt_em cs χ k, lv_em cs χ k, map_smul, F16.Glue.geometricForm_geometricRepresentation]; rfl

theorem ip_dd (k : ℤ) (x y : ℕ × B) : ip M (FUSSPL.dv χ (em k x)) (FUSSPL.dv χ (em k y)) = 2 * ⟪FANRHO.rt cs χ x, FANRHO.rt cs χ y⟫ := by
  rw [rt_em cs χ k, rt_em cs χ k, F16.Glue.geometricForm_geometricRepresentation]; rfl

omit [Finite W] [DecidableEq B] in
theorem pl_em (k : ℤ) (y : ℕ × B) : FUSSPL.IsPl χ (em k y) ↔ bit χ y.2 = y.1 % 2 := by
  unfold FUSSPL.IsPl em FANPOLY.bit
  dsimp only
  cases χ.colour y.2
  · constructor
    · intro h; have := of_decide_eq_false h.symm; simp; omega
    · intro h; exact (decide_eq_false (by simp at h; omega)).symm
  · constructor
    · intro h; have := of_decide_eq_true h.symm; simp; omega
    · intro h; exact (decide_eq_true (by simp at h; omega)).symm

theorem Gam_eq (i j : B) : Gam M i j = FANRAD.Gm M i j := by
  rw [← FANRAD.Gm_form]; unfold Gam ip; rfl

theorem le2 {v w : B →₀ ℝ} (g : W) (h : (2 : ℝ) • ϱ g v = (2 : ℝ) • ϱ g w) : v = w :=
  F16.Glue.geometricRepresentation_apply_injective cs g (smul_right_injective _ (two_ne_zero (α := ℝ)) h)

/-- **the carriers agree** -/
theorem car_em {k t : ℤ} {s : ℕ} (ht : t + 2 * k = s + 1) (hs : χ.order ≤ s + 1) {i : B} (Y : Finset (ℕ × B)) (b : ℤ × B → ℝ) :
    Car χ t i (Y.image (em k)) b ↔ FANRHO.CarrierAt cs χ (om M) (s + 1) i Y fun y => b (em k y) := by
  have e1 : (t - 1, i) = em k (s, i) := Prod.ext (by show t - 1 = (s : ℤ) - 2 * k; omega) rfl
  have e2 : (t + 1, i) = em k (s + 1 + 1, i) := Prod.ext (by show t + 1 = ((s + 1 + 1 : ℕ) : ℤ) - 2 * k; push_cast; omega) rfl
  have key : FUSSPL.lv χ (t - 1, i) - FUSSPL.lv χ (t + 1, i) = ∑ x ∈ Y.image (em k), b x • FUSSPL.lv χ x ↔
      FANRHO.lv cs χ (om M) (s + 1 - 1, i) - FANRHO.lv cs χ (om M) (s + 1 + 1, i) = ∑ y ∈ Y, b (em k y) • FANRHO.lv cs χ (om M) y := by
    have a1 : FANRHO.lv cs χ (om M) (s + 1 - 1, i) - FANRHO.lv cs χ (om M) (s + 1 + 1, i) = (2 : ℝ) • ϱ (el cs χ k) (FUSSPL.lv χ (t - 1, i) - FUSSPL.lv χ (t + 1, i)) := by
      rw [Nat.add_sub_cancel, lv_em cs χ k, lv_em cs χ k, e1, e2, map_sub, smul_sub]
    have a2 : ∑ y ∈ Y, b (em k y) • FANRHO.lv cs χ (om M) y = (2 : ℝ) • ϱ (el cs χ k) (∑ x ∈ Y.image (em k), b x • FUSSPL.lv χ x) := by
      rw [Finset.sum_image (em_inj k).injOn, map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun y _ => by rw [lv_em cs χ k, map_smul, smul_comm]
    rw [a1, a2]
    exact ⟨fun h => by rw [h], fun h => le2 cs _ h⟩
  have fs : ∀ y : ℕ × B, (em k y).1 = (y.1 : ℤ) - 2 * k := fun _ => rfl
  constructor
  · intro C
    refine ⟨fun y hy => ?_, fun y hy => ?_, fun x hx y hy hne hle => ?_, fun y hy => C.pos _ (Finset.mem_image_of_mem _ hy), key.1 C.eq⟩
    · have := C.win _ (Finset.mem_image_of_mem (em k) hy)
      rw [fs] at this; omega
    · exact (pl_em cs χ k y).1 (C.plc _ (Finset.mem_image_of_mem (em k) hy))
    · rw [← ip_em cs χ k]
      exact C.cmp _ (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy) (fun h => hne (em_inj k h)) (by rw [fs, fs]; omega)
  · intro C
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx y hy hne hle => ?_, fun x hx => ?_, key.2 C.eq⟩
    · obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
      exact (pl_em cs χ k x).2 (C.plc _ hx')
    · obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
      have := C.win _ hx'
      rw [fs]; omega
    · obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hy
      rw [ip_em cs χ k]
      exact C.cmp _ hx' _ hy' (fun h => hne (by rw [h])) (by rw [fs, fs] at hle; omega)
    · obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
      exact C.pos _ hx'

/-- each set of places of a carrier is an image -/
theorem car_down {k t : ℤ} {s : ℕ} (ht : t + 2 * k = s + 1) (hs : χ.order ≤ s + 1) {i : B} {X : Finset (ℤ × B)} {b : ℤ × B → ℝ} (C : Car χ t i X b) :
    ∃ Y : Finset (ℕ × B), X = Y.image (em k) := by
  refine ⟨X.image fun x => ((x.1 + 2 * k).toNat, x.2), ?_⟩
  rw [Finset.image_image]
  conv_lhs => rw [← Finset.image_id (s := X)]
  refine Finset.image_congr fun x hx => ?_
  have := (C.win x hx).1
  exact Prod.ext (by show x.1 = ((x.1 + 2 * k).toNat : ℤ) - 2 * k; omega) rfl

variable (hM : IsIrreducible M)

include hM in
/-- the time `t` of a node is moved to `h` or `h + 1` -/
theorem red {t : ℤ} {i : B} (hp : FUSSPL.IsPl χ (t - 1, i)) : ∃ (k : ℤ) (s : ℕ), t + 2 * k = s + 1 ∧ bit χ i = s % 2 ∧ s ≤ χ.order ∧ χ.order ≤ s + 1 := by
  obtain ⟨s, h1, h2, h3⟩ := FANRHO.first cs χ hM i
  have h4 : (t - 1) % 2 = (s : ℤ) % 2 := by
    have h5 : FUSSPL.IsPl χ (em 0 (s, i)) := (pl_em cs χ 0 (s, i)).2 h1
    unfold FUSSPL.IsPl at h5 hp
    unfold em at h5
    dsimp only at h5 hp
    rw [hp] at h5
    have := decide_eq_decide.1 h5
    omega
  exact ⟨((s : ℤ) + 1 - t) / 2, s, by omega, h1, h2, h3⟩

include hM in
/-- the full transfer of one carrier -/
theorem down {t : ℤ} {i : B} (hp : FUSSPL.IsPl χ (t - 1, i)) {X : Finset (ℤ × B)} {b : ℤ × B → ℝ} (C : Car χ t i X b) :
    ∃ (k : ℤ) (s : ℕ) (Y : Finset (ℕ × B)), t + 2 * k = s + 1 ∧ bit χ i = s % 2 ∧ s ≤ χ.order ∧ χ.order ≤ s + 1 ∧ X = Y.image (em k) ∧
      FANRHO.CarrierAt cs χ (om M) (s + 1) i Y fun y => b (em k y) := by
  obtain ⟨k, s, h1, h2, h3, h4⟩ := red cs χ hM hp
  obtain ⟨Y, rfl⟩ := car_down cs χ h1 h4 C
  exact ⟨k, s, Y, h1, h2, h3, h4, rfl, (car_em cs χ h1 h4 Y b).1 C⟩

include hM in
theorem car_ex {t : ℤ} {i : B} (hp : FUSSPL.IsPl χ (t - 1, i)) : ∃ X b, Car χ t i X b := by
  obtain ⟨k, s, h1, h2, h3, h4⟩ := red cs χ hM hp
  obtain ⟨Y, b, C⟩ := FANRHO.carrier_ex (om_wt cs) hM h2 h3 h4
  refine ⟨Y.image (em k), fun x => b ((x.1 + 2 * k).toNat, x.2), (car_em cs χ h1 h4 Y _).2 ?_⟩
  convert C using 2 with y
  exact congrArg b (Prod.ext (by show ((y.1 : ℤ) - 2 * k + 2 * k).toNat = y.1; omega) rfl)

include hM in
theorem car_un {t : ℤ} {i : B} (hp : FUSSPL.IsPl χ (t - 1, i)) {X X' : Finset (ℤ × B)} {b b' : ℤ × B → ℝ} (C : Car χ t i X b) (C' : Car χ t i X' b') :
    X' = X ∧ ∀ x ∈ X, b' x = b x := by
  obtain ⟨k, s, h1, h2, h3, h4⟩ := red cs χ hM hp
  obtain ⟨Y, rfl⟩ := car_down cs χ h1 h4 C
  obtain ⟨Y', rfl⟩ := car_down cs χ h1 h4 C'
  obtain ⟨h5, h6⟩ := FANRHO.carrier_unique (om_wt cs) hM h2 h3 ((car_em cs χ h1 h4 Y' b').1 C') ((car_em cs χ h1 h4 Y b).1 C)
  subst h5
  refine ⟨rfl, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
  exact h6 y hy

/-! ### The star map and the eigenvector -/

omit [Finite W] [Fintype B] [DecidableEq B] in
theorem sr_inj {i j : B} (h : (simpleRoot i : B →₀ ℝ) = simpleRoot j) : i = j := by
  have := DFunLike.congr_fun h j
  by_contra hne
  simp [simpleRoot, Finsupp.single_apply, hne] at this

include hM in
theorem star_all : ∃ st : B → B, IsStar χ st ∧ (∀ j, (bit χ j + bit χ (st j) + χ.order) % 2 = 0) ∧
    ∀ j q, bit χ j = (q + χ.order) % 2 → FANRHO.lv cs χ (om M) (q + χ.order, j) = -FANRHO.lv cs χ (om M) (q, st j) := by
  obtain ⟨st, V, h0, h1, -⟩ := FUSSPL.unitProof_FUSSPL B W M cs hM χ 1 le_rfl
  have hup : ∀ j (q : ℕ), FUSSPL.up χ st (em 0 (q, j)) = em 0 (q + χ.order, st j) := fun j q =>
    Prod.ext (by show ((q : ℤ) - 2 * 0) + χ.order = ((q + χ.order : ℕ) : ℤ) - 2 * 0; push_cast; ring) rfl
  have hs1 : ∀ j, (bit χ j + bit χ (st j) + χ.order) % 2 = 0 := fun j => by
    have h2 := (h1 (em 0 (bit χ j, j)) ((pl_em cs χ 0 _).2 (by have := bit_le χ j; show bit χ j = bit χ j % 2; omega))).1.1
    rw [hup, pl_em] at h2
    have h3 : bit χ (st j) = (bit χ j + χ.order) % 2 := h2
    omega
  refine ⟨st, fun i => (h0 i).2, hs1, fun j q hq => ?_⟩
  have h2 := hs1 j
  have h3 := bit_le χ (st j)
  have h4 := (h1 (em 0 (q, st j)) ((pl_em cs χ 0 _).2 (by show bit χ (st j) = q % 2; omega))).1.2.2
  rw [hup, (h0 j).1] at h4
  rw [lv_em cs χ 0, lv_em cs χ 0, h4, map_neg, smul_neg]

theorem star_un {st st' : B → B} (h : IsStar χ st) (h' : IsStar χ st') : st = st' := funext fun i =>
  sr_inj (neg_injective ((h i).symm.trans (h' i)))

include hM in

theorem xi_eig {ξ : B → ℝ} (h : IsXi M ξ) : ∀ i, ∑ j, F9.cosMatrix M i j * ξ j = Real.cos (Real.pi / χ.order) * ξ i := by
  obtain ⟨h0, κ, h1⟩ := h
  obtain ⟨v, hv, he⟩ := perron cs χ hM
  have g1 : ∀ i, ∑ j, Gam M i j * v j = 2 * Real.cos (Real.pi / χ.order) * v i := fun i => by
    rw [mul_assoc, ← he i, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [Gam_eq]; unfold FANRAD.Gm; ring
  have a : ∑ i, ∑ j, v i * (Gam M i j * ξ j) = ∑ i, ∑ j, ξ i * (Gam M i j * v j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [Gam_eq, Gam_eq, FANRAD.Gm_symm]; ring
  simp only [← Finset.mul_sum, h1, g1] at a
  have b : κ * ∑ i, v i * ξ i = 2 * Real.cos (Real.pi / χ.order) * ∑ i, v i * ξ i := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (a.trans (Finset.sum_congr rfl fun i _ => ?_)) <;> ring
  have : Nonempty B := hM.1
  have p : 0 < ∑ i, v i * ξ i := Finset.sum_pos (fun i _ => mul_pos (hv i) (h0 i)) Finset.univ_nonempty
  have hκ := mul_right_cancel₀ p.ne' b
  intro i
  have h2 := h1 i
  rw [hκ] at h2
  have h3 : ∑ j, Gam M i j * ξ j = 2 * ∑ j, F9.cosMatrix M i j * ξ j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [Gam_eq]; unfold FANRAD.Gm; ring
  rw [h3] at h2; linarith

theorem xi_gam {ξ : B → ℝ} {c : ℝ} (h : ∀ i, ∑ j, F9.cosMatrix M i j * ξ j = c * ξ i) (i : B) : ∑ j, Gam M i j * ξ j = 2 * c * ξ i := by
  rw [mul_assoc, ← h i, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [Gam_eq]; unfold FANRAD.Gm; ring

theorem proof_WAVE : WAVE := by
  intro B W _ _ M _ _ cs hM χ
  obtain ⟨st, h1, h2, h3⟩ := star_all cs χ hM
  have hω := om_wt cs
  refine ⟨⟨st, h1, fun st' h' => star_un cs χ h' h1⟩, ?_, fun ξ hξ => ⟨xi_gam (xi_eig cs χ hM hξ), fun st' h' i => ?_⟩, fun t i hp => ?_⟩
  · obtain ⟨v, hv, he⟩ := perron cs χ hM
    exact ⟨v, hv, _, xi_gam he⟩
  · rw [star_un cs χ h' h1]
    exact FANRAD.v_star hω h2 h3 (xi_eig cs χ hM hξ) (FANRHO.ord_pos cs χ) i
  · obtain ⟨k, s, a1, a2, -, -⟩ := red cs χ hM hp
    have w := FANRAD.wave hω a2
    rw [lv_em cs χ k, lv_em cs χ k, ← smul_add, ← map_add] at w
    have e : ∑ j, FANRAD.Gm M i j • FANRHO.lv cs χ (om M) (s + 1, j) = (2 : ℝ) • F16.CoxeterSystem.geometricRepresentation cs (el cs χ k) (∑ j, Gam M i j • FUSSPL.lv χ (t, j)) := by
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [lv_em cs χ k, map_smul, smul_comm, Gam_eq]
      congr 4
      exact Prod.ext (by show ((s + 1 : ℕ) : ℤ) - 2 * k = t; push_cast; omega) rfl
    rw [e] at w
    have w' := le2 cs _ w
    rw [← w']
    congr 2
    · exact Prod.ext (by show t - 1 = (s : ℤ) - 2 * k; omega) rfl
    · exact Prod.ext (by show t + 1 = ((s + 2 : ℕ) : ℤ) - 2 * k; push_cast; omega) rfl

end Bridge

end FUSSARM

/-! ## 2. The numbers: formula (11.39), Lemmas 11.42 and 11.43 -/

namespace FUSSARM

open FANTRUNC (ip)

theorem th_eq (h m : ℕ) : th h m = m * ph h m := by unfold th ph; ring

theorem par {h m : ℕ} (hm : 1 ≤ m) : FUSSNP.Par h (th h m) (ph h m) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hπ := Real.pi_pos
  refine ⟨?_, ?_, ?_⟩
  · unfold th; positivity
  · unfold ph; positivity
  · unfold th ph; field_simp

theorem two_ph {h m : ℕ} (hm : 2 ≤ m) : 2 * ph h m ≤ th h m := by
  rw [th_eq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (par (h := h) (show 1 ≤ m by omega)).ph.le

theorem proof_ANGLES : ANGLES := by
  intro h m hh hm
  have P := par (h := h) (show 1 ≤ m by omega)
  refine ⟨th_eq h m, P.sum, by linarith [P.ph], two_ph hm, ?_⟩
  have h0 : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  unfold ps
  rw [lt_div_iff₀ h0]
  linarith [P.sum, P.ph]

theorem Bj_eq (h m j : ℕ) : Bj h m j = FUSSNP.ar (th h m) (ph h m) j := by unfold Bj FUSSNP.ar FUSSNP.gs; ring
theorem Pj_eq (h m j : ℕ) : Pj h m j = FUSSNP.pk h (th h m) (ph h m) j := by unfold Pj FUSSNP.pk FUSSNP.gs; ring

theorem T_nat (h m k : ℕ) : T h m (k : ℤ) = Real.sin ((k : ℝ) * th h m + ph h m) := by unfold T; push_cast; rfl
theorem U_nat (h k : ℕ) : U h (k : ℤ) = Real.sin ((k : ℝ) * ps h) := by unfold U; push_cast; rfl

theorem proof_L1142 : L1142 := by
  intro h m hh hm
  have P := par (h := h) (show 1 ≤ m by omega)
  have hπ := Real.pi_pos
  have h2 : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hmu := mul_le_mul_of_nonneg_right h2 P.mu.le
  have := P.sum; have := P.mu; have := P.ph
  have e1 : ∀ k : ℕ, T h m (((k + 1 : ℕ) : ℤ) - 1) = Real.sin ((k : ℝ) * th h m + ph h m) := fun k => by unfold T; push_cast; ring_nf
  have e2 : ∀ k : ℕ, T h m (((k + 1 : ℕ) : ℤ) + 1) = Real.sin (((k : ℝ) + 2) * th h m + ph h m) := fun k => by unfold T; push_cast; ring_nf
  have e3 : ∀ k : ℕ, T h m ((k + 1 : ℕ) : ℤ) = Real.sin (((k : ℝ) + 1) * th h m + ph h m) := fun k => by unfold T; push_cast; ring_nf
  refine ⟨⟨by unfold Bj; simp, fun j h1 h3 => ?_, fun k hk => ?_⟩, fun j hj => ?_, by unfold Pj; simp, fun j h1 h3 => ?_, fun h5 k hk => ?_⟩
  · rw [Bj_eq]
    refine FUSSNP.gs_pos P (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) (mul_pos ?_ ?_).le h1 h3
    · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [e1, e2, e3, Bj_eq, Bj_eq, Bj_eq, Bj_eq, Nat.add_sub_cancel]
    exact FUSSNP.ar_rec _ _ k
  · rw [Pj_eq, Pj_eq]; exact FUSSNP.pk_symm P hj
  · rw [Pj_eq]; exact FUSSNP.pk_pos P hh h1 (by omega)
  · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [e1, e2, e3, Pj_eq, Pj_eq, Pj_eq, Pj_eq, Nat.add_sub_cancel]
    have a := FUSSNP.pk_rec h (th h m) (ph h m) k
    have b := FUSSNP.pk_gain P (two_ph hm) h5
    rw [show k + 1 + 1 = k + 2 from rfl]
    linarith

theorem la_eq (h m : ℕ) : la h m = FANRAD.lam (th h m) (ps h) := by unfold la; rw [FANRAD.lam_eq]; ring

theorem proof_L1143 : L1143 := by
  intro r h m hr hrh hm
  have P := par (h := h) (show 1 ≤ m by omega)
  have h0 : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
  have hψ : (h : ℝ) * ps h = Real.pi := by unfold ps; field_simp
  have hle := two_ph (h := h) hm
  have F := FUSSNP.mkAF P hψ (by omega) hle
  have hπ := Real.pi_pos
  have b0 : ∀ j, 1 ≤ j → 2 * j ≤ h → 0 < Bj h m j := fun j h1 h2 => by rw [Bj_eq]; exact FUSSNP.ar_pos P F h1 h2
  have u0 : ∀ j : ℕ, 1 ≤ j → j < h → 0 < U h j := fun j h1 h2 => by rw [U_nat]; exact FANRAD.sψ_pos hψ h1 h2
  have b1 := b0 (r + 1) (by omega) (by omega)
  have u1 := u0 (r + 1) (by omega) (by omega)
  have g0 : 0 < gg h m := div_pos F.DD_pos F.cq
  push_cast at u1
  refine ⟨⟨by linarith, ?_⟩, ⟨g0, ?_⟩, ⟨fun k h1 h2 => ?_, ?_⟩, ?_⟩
  · have := F.d0; have := F.ψ6; have := F.μ0; linarith
  · have := F.gain0.2
    rw [la_eq]
    refine this.trans (le_of_eq ?_)
    unfold gg del FUSSNP.DD; ring
  · have q := FUSSNP.quot_anti P hle F h1 h2 (by omega)
    rw [← Bj_eq, ← Bj_eq] at q
    rw [div_le_div_iff₀ u1 b1, U_nat, show ((r : ℤ) + 1) = ((r + 1 : ℕ) : ℤ) by push_cast; rfl, U_nat]
    linarith
  · have q := FUSSNP.gain_end P hle F hr hrh
    rw [← Bj_eq, ← Bj_eq] at q
    have e : U h (r + 1) = Real.sin (((r : ℝ) + 1) * ps h) := by unfold U; push_cast; rfl
    have e1 : U h 1 = Real.sin (ps h) := by unfold U; push_cast; rw [one_mul]
    rw [← mul_div_assoc, div_le_div_iff₀ u1 b1, e, e1]
    refine le_trans (le_of_eq ?_) q
    unfold gg del FUSSNP.DD; ring
  · have q := FUSSNP.gain_big P hle F hr hrh
    rw [← Bj_eq, ← Bj_eq] at q
    have e : U h (r + 1) = Real.sin (((r : ℝ) + 1) * ps h) := by unfold U; push_cast; rfl
    rw [la_eq, e, U_nat]; exact q

end FUSSARM

/-! ## 3. The set `X`, the relation, the matrix, and the eigenvector: Lemmas 11.36, 11.37 and 11.39 -/

namespace FUSSARM

open FANTRUNC (ip)

open F1 F16 F74 VIII93U
open FANPOLY (bit)

section Rows
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v
local notation "VC" => (B →₀ ℝ) × (B →₀ ℝ)

/-- the coefficient of the latest place -/
theorem latest {s : ℕ} {i : B} {Y : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : FANRHO.CarrierAt cs χ (om M) (s + 1) i Y b) (hi : bit χ i = s % 2)
    {a : ℕ × B} (ha : a ∈ Y) (hl : ∀ y ∈ Y, y.1 ≤ a.1) : b a = -(2 * ⟪FANRHO.rt cs χ (s + 2, i), FANRHO.rt cs χ a⟫) := by
  have hω := om_wt cs
  have h1 : ∑ y ∈ Y, b y * ⟪FANRHO.rt cs χ y, FANRHO.lv cs χ (om M) a⟫ = b a := by
    rw [Finset.sum_eq_single a (fun y hy hne => by rw [C.cmp y hy a ha hne (hl y hy), mul_zero]) (fun h => absurd ha h)]
    have := FANRHO.pr_same cs χ hω a.1 a.2 a.2
    rw [ite_eq_left rfl] at this
    rw [show a = (a.1, a.2) from rfl, this, mul_one]
  have h2 : ∑ y ∈ Y, b y * ⟪FANRHO.rt cs χ y, FANRHO.lv cs χ (om M) a⟫ = -⟪FANRHO.rt cs χ a, ∑ y ∈ Y, b y • FANRHO.lv cs χ (om M) (y.1 + 2, y.2)⟫ := by
    rw [map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y hy => ?_
    have := FANRHO.antisym cs χ hω (C.plc y hy) (C.plc a ha)
    rw [map_smul, smul_eq_mul, ← mul_neg]
    exact congrArg _ this
  have h3 : ∑ y ∈ Y, b y • FANRHO.lv cs χ (om M) (y.1 + 2, y.2) = (2 : ℝ) • FANRHO.rt cs χ (s + 2, i) := by
    rw [FANRHO.two_rt cs χ hω (q := s + 2) (by omega)]
    have h4 := C.eq
    rw [Nat.add_sub_cancel] at h4
    have h5 := congrArg (ϱ (χ.prod true * χ.prod false)) h4
    rw [map_sub, ← FANRHO.lv_two, ← FANRHO.lv_two, map_sum] at h5
    rw [show s + 2 + 2 = s + 1 + 1 + 2 from rfl, h5]
    exact Finset.sum_congr rfl fun y _ => by rw [FANRHO.lv_two, map_smul]
  rw [← h1, h2, h3, map_smul, smul_eq_mul, F16.Glue.geometricForm_comm]

/-- the inverse of `em` -/
def un (k : ℤ) (x : ℤ × B) : ℕ × B := ((x.1 + 2 * k).toNat, x.2)

omit [Fintype B] [DecidableEq B] in
theorem un_em (k : ℤ) (y : ℕ × B) : un k (em k y) = y := Prod.ext (by show ((y.1 : ℤ) - 2 * k + 2 * k).toNat = y.1; omega) rfl

theorem proof_L1136 : L1136 := by
  intro B W _ _ M _ _ cs hM χ t i hp
  have hω := om_wt cs
  obtain ⟨X₀, b₀, C₀⟩ := car_ex cs χ hM hp
  refine ⟨⟨X₀, b₀, C₀, fun X' b' C' => car_un cs χ hM hp C₀ C'⟩, fun X b C => ?_⟩
  obtain ⟨k, s, Y, h1, h2, h3, h4, rfl, D⟩ := down cs χ hM hp C
  have hT := D.times hω hM h2 h3 h4
  obtain ⟨st, -, hs1, hs2⟩ := star_all cs χ hM
  obtain ⟨m1, m2, m3, -, -⟩ := D.mirror hω hM hs1 hs2 h2 h3 h4
  have fs : ∀ y : ℕ × B, (em k y).1 = (y.1 : ℤ) - 2 * k := fun _ => rfl
  refine ⟨fun x hx => ?_, ⟨fun x => em k (FANRHO.mir χ st s (un k x)), fun x hx => ?_⟩, fun a ha hl => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    have := hT y hy
    rw [fs]; omega
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    dsimp only
    rw [un_em, un_em, m3 y hy]
    refine ⟨Finset.mem_image_of_mem _ (m1 y hy), rfl, ?_, m2 y hy⟩
    have := hT y hy
    rw [fs, fs]
    show t - (((2 * (s + 1) - χ.order - y.1 : ℕ) : ℤ) - 2 * k) = _
    omega
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ha
    have h5 := latest cs χ D h2 hy fun z hz => by
      have := hl _ (Finset.mem_image_of_mem (em k) hz)
      rw [fs, fs] at this; omega
    rw [show (t + 1, i) = em k (s + 2, i) from Prod.ext (by show t + 1 = ((s + 2 : ℕ) : ℤ) - 2 * k; push_cast; omega) rfl, ip_dd cs χ k]
    exact h5

/-! ### The entries -/

omit [Finite W] [Fintype B] [DecidableEq B] in
theorem tx_em {h m : ℕ} {k t : ℤ} {s : ℕ} (ht : t + 2 * k = s + 1) (y : ℕ × B) : tx h m t (em k y) = FUSSNP.tu (th h m) (ph h m) (s + 1) y := by
  unfold tx FUSSNP.tu em
  have : ((t - ((y.1 : ℤ) - 2 * k) : ℤ) : ℝ) = ((s + 1 : ℕ) : ℝ) - y.1 := by
    rw [show t - ((y.1 : ℤ) - 2 * k) = ((s + 1 : ℕ) : ℤ) - y.1 by push_cast; omega]; push_cast; ring
  dsimp only
  rw [this]

omit [Finite W] [Fintype B] [DecidableEq B] in
theorem qx_em {h m : ℕ} {k t : ℤ} {s : ℕ} (ht : t + 2 * k = s + 1) (b : ℤ × B → ℝ) (y : ℕ × B) :
    qx h m t b (em k y) = Real.sin (th h m) * b (em k y) / Real.sin (FUSSNP.tu (th h m) (ph h m) (s + 1) y) := by
  unfold qx; rw [tx_em ht]; ring

theorem pij_em {m : ℕ} {k t : ℤ} {s : ℕ} (ht : t + 2 * k = s + 1) {i : B} (hi : bit χ i = s % 2) (Y : Finset (ℕ × B)) (b : ℤ × B → ℝ) (j : B) :
    pij χ m t (Y.image (em k)) b i j = FUSSNP.pcM cs χ (th χ.order m) (ph χ.order m) (om M) s Y (fun y => b (em k y)) i j := by
  have e : (t, j) = em k (s + 1, j) := Prod.ext (by show t = ((s + 1 : ℕ) : ℤ) - 2 * k; push_cast; omega) rfl
  unfold pij FUSSNP.pcM
  rw [map_sub, map_smul, map_smul, FANRHO.up_eq (om_wt cs) hi, smul_eq_mul, smul_eq_mul, FANRAD.Gm_form, Gam_eq, Finset.sum_image (em_inj k).injOn]
  congr 2
  unfold FUSSNP.wvM
  rw [map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [tx_em ht, e, ip_em cs χ k, map_smul, smul_eq_mul]

theorem pl_t {k t : ℤ} {s : ℕ} (ht : t + 2 * k = s + 1) (j : B) : FUSSPL.IsPl χ (t, j) ↔ bit χ j = (s + 1) % 2 := by
  rw [show (t, j) = em k (s + 1, j) from Prod.ext (by show t = ((s + 1 : ℕ) : ℤ) - 2 * k; push_cast; omega) rfl]
  exact pl_em cs χ k (s + 1, j)

variable (hM : IsIrreducible M)

include hM in
theorem Nent_em {m : ℕ} (hm : 1 ≤ m) {k t : ℤ} {s : ℕ} (ht : t + 2 * k = s + 1) {i : B} (hi : bit χ i = s % 2) (hs : s ≤ χ.order) (hs' : χ.order ≤ s + 1) {Y : Finset (ℕ × B)} {b : ℤ × B → ℝ}
    (D : FANRHO.CarrierAt cs χ (om M) (s + 1) i Y fun y => b (em k y)) (j : B) :
    Nent χ m t (Y.image (em k)) b i j = FUSSNP.entM cs χ (th χ.order m) (ph χ.order m) (om M) (s + 1) Y (fun y => b (em k y)) i j := by
  classical
  have h1 := FUSSNP.pc_eq (par hm) (om_wt cs) hM D hi hs hs' j
  unfold Nent FUSSNP.entM
  rw [← h1.2.2.2, pij_em cs χ ht hi]
  congr 1
  · split_ifs with h
    · rfl
    · refine (h1.1 ?_).symm
      have := bit_le χ j
      by_contra h'
      exact h ((pl_t cs χ ht j).2 (by omega))
  · rw [Finset.sum_filter, Finset.sum_image (em_inj k).injOn, Finset.sum_filter]
    exact Finset.sum_congr rfl fun y _ => by rw [qx_em ht]; rfl

include hM in
theorem nm_of {m : ℕ} (hm : 1 ≤ m) {N : Matrix B B ℝ} (h : FUSSNP.IsAngleMatrix cs χ (th χ.order m) (ph χ.order m) (om M) N) : IsNM χ m N := by
  intro t i hp
  obtain ⟨X, b, C⟩ := car_ex cs χ hM hp
  obtain ⟨k, s, Y, h1, h2, h3, h4, rfl, D⟩ := down cs χ hM hp C
  obtain ⟨Y', b', D', hN⟩ := h i (s + 1) h4 (by omega)
  obtain ⟨rfl, h6⟩ := FANRHO.carrier_unique (om_wt cs) hM h2 h3 D' D
  refine ⟨_, b, C, fun j => ?_⟩
  rw [hN j, Nent_em cs χ hM hm h1 h2 h3 h4 D]
  exact FUSSNP.entM_congr h6 i j

include hM in
theorem nm_un {m : ℕ} {N N' : Matrix B B ℝ} (h : IsNM χ m N) (h' : IsNM χ m N') : N = N' := by
  classical
  funext i j
  obtain ⟨t, hp⟩ : ∃ t : ℤ, FUSSPL.IsPl χ (t - 1, i) := ⟨(bit χ i : ℤ) + 1, by
    have := (pl_em cs χ 0 (bit χ i, i)).2 (by have := bit_le χ i; show bit χ i = bit χ i % 2; omega)
    rwa [show em 0 (bit χ i, i) = ((bit χ i : ℤ) + 1 - 1, i) from Prod.ext (by show (bit χ i : ℤ) - 2 * 0 = (bit χ i : ℤ) + 1 - 1; ring) rfl] at this⟩
  obtain ⟨X, b, C, e⟩ := h t i hp
  obtain ⟨X', b', C', e'⟩ := h' t i hp
  obtain ⟨rfl, hb⟩ := car_un cs χ hM hp C C'
  rw [e, e']
  have h1 : ∀ x ∈ X', qx χ.order m t b x = qx χ.order m t b' x := fun x hx => by unfold qx; rw [hb x hx]
  have h2 : pij χ m t X' b i j = pij χ m t X' b' i j := by
    have h3 : ∑ x ∈ X', b x * Real.cot (tx χ.order m t x) * ip M (FUSSPL.dv χ (t, j)) (FUSSPL.lv χ x) = ∑ x ∈ X', b' x * Real.cot (tx χ.order m t x) * ip M (FUSSPL.dv χ (t, j)) (FUSSPL.lv χ x) :=
      Finset.sum_congr rfl fun x hx => by rw [hb x hx]
    unfold pij; rw [h3]
  unfold Nent
  rw [h2, Finset.sum_congr rfl fun x hx => h1 x (Finset.mem_filter.1 hx).1]

include hM in
/-- **the two matrices agree** -/
theorem nm_iff {m : ℕ} (hm : 1 ≤ m) {N : Matrix B B ℝ} : IsNM χ m N ↔ FUSSNP.IsAngleMatrix cs χ (th χ.order m) (ph χ.order m) (om M) N := by
  refine ⟨fun h => ?_, nm_of cs χ hM hm⟩
  obtain ⟨N₀, h0, -⟩ := FUSSNP.angle_unique (χ := χ) (om_wt cs) hM (th χ.order m) (ph χ.order m)
  rw [nm_un cs χ hM h (nm_of cs χ hM hm h0)]; exact h0

include hM in
/-- a row of `N` from any carrier -/
theorem nm_row {m : ℕ} (hm : 1 ≤ m) {N : Matrix B B ℝ} (h : IsNM χ m N) {k t : ℤ} {s : ℕ} (ht : t + 2 * k = s + 1) {i : B} (hi : bit χ i = s % 2) (hs : s ≤ χ.order) (hs' : χ.order ≤ s + 1)
    {Y : Finset (ℕ × B)} {b : ℤ × B → ℝ} (D : FANRHO.CarrierAt cs χ (om M) (s + 1) i Y fun y => b (em k y)) (j : B) :
    N i j = FUSSNP.entM cs χ (th χ.order m) (ph χ.order m) (om M) (s + 1) Y (fun y => b (em k y)) i j := by
  obtain ⟨Y', b', D', hN⟩ := (nm_iff cs χ hM hm).1 h i (s + 1) hs' (by omega)
  obtain ⟨rfl, h6⟩ := FANRHO.carrier_unique (om_wt cs) hM hi hs D' D
  rw [hN j]; exact FUSSNP.entM_congr h6 i j

/-! ### Lemma 11.37 -/

/-- the map that carries the relation at the time `t` to the time `s + 1` -/
noncomputable def Psi (h m : ℕ) (k : ℤ) : VC →ₗ[ℝ] VC := (2 : ℝ) • (ROTCM.rotL B (2 * k * th h m) ∘ₗ FUSSRAY.wL cs (el cs χ k))

theorem Psi_Z (h m : ℕ) (k : ℤ) (a : ℝ) (y : ℕ × B) :
    Psi cs χ h m k (ROTCM.rotL B a (FUSSPL.lv χ (em k y), 0)) = FUSSNP.Z (a + 2 * k * th h m) (FANRHO.lv cs χ (om M) y) := by
  unfold Psi
  rw [LinearMap.smul_apply, LinearMap.comp_apply, ← FUSSNP.rot_wL, ← ROTCM.rotL_add, lv_em cs χ k, FUSSNP.Z_smul]
  unfold FUSSNP.Z
  have : FUSSRAY.wL cs (el cs χ k) (FUSSPL.lv χ (em k y), 0) = (ϱ (el cs χ k) (FUSSPL.lv χ (em k y)), 0) := by
    show (ϱ _ _, ϱ _ 0) = _
    exact Prod.ext rfl (map_zero _)
  rw [this, add_comm]

theorem Psi_inj (h m : ℕ) (k : ℤ) {z z' : VC} (e : Psi cs χ h m k z = Psi cs χ h m k z') : z = z' := by
  unfold Psi at e
  rw [LinearMap.smul_apply, LinearMap.smul_apply] at e
  have e1 := smul_right_injective _ (two_ne_zero (α := ℝ)) e
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at e1
  have e2 := congrArg (ROTCM.rotL B (-(2 * k * th h m))) e1
  rw [← ROTCM.rotL_add, ← ROTCM.rotL_add, neg_add_cancel] at e2
  have z0 : ∀ z : VC, ROTCM.rotL B 0 z = z := fun z => by
    rw [ROTCM.rotL_apply, Real.cos_zero, Real.sin_zero, one_smul, one_smul, zero_smul, zero_smul, sub_zero, zero_add]
  rw [z0, z0] at e2
  exact FUSSFAN.wL_inj cs _ e2

theorem wvM_zero {μ φ : ℝ} {s : ℕ} {Y : Finset (ℕ × B)} {b : ℕ × B → ℝ} {j : B} (h : ∀ y ∈ Y, FUSSNP.tu μ φ (s + 1) y = Real.pi / 2) :
    ⟪FANRHO.rt cs χ (s + 1, j), FUSSNP.wvM cs χ μ φ (om M) (s + 1) Y b⟫ = 0 := by
  unfold FUSSNP.wvM
  rw [map_sum]
  exact Finset.sum_eq_zero fun y hy => by rw [h y hy, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div, mul_zero, zero_smul, map_zero]

theorem proof_L1137 : L1137 := by
  intro B W _ _ M _ _ cs hM χ m hm t i hp X b C
  have hω := om_wt cs
  have hm1 : 1 ≤ m := by omega
  have P := par (h := χ.order) hm1
  obtain ⟨k, s, Y, h1, h2, h3, h4, rfl, D⟩ := down cs χ hM hp C
  have hT := D.times hω hM h2 h3 h4
  have s0 := (P.sin_mu (FANRHO.ord_two cs χ hω hM)).1
  refine ⟨fun x hx => ?_, fun S hS => ?_, fun j hj => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    have h5 := hT y hy
    have h6 := (FUSSNP.sin_tu P h5.1 h5.2).1
    have a1 : ((s : ℝ) + 2) ≤ y.1 + χ.order := by exact_mod_cast h5.1
    have a2 : (y.1 : ℝ) ≤ s := by exact_mod_cast h5.2
    have a3 : 0 ≤ ((s : ℝ) - y.1) * th χ.order m := mul_nonneg (by linarith) P.mu.le
    have a4 : 0 ≤ ((y.1 : ℝ) + χ.order - s - 2) * th χ.order m := mul_nonneg (by linarith) P.mu.le
    have a5 := P.sum
    refine ⟨?_, ?_, by rw [tx_em h1]; exact h6, by rw [qx_em h1]; exact div_pos (mul_pos s0 (D.pos y hy)) h6⟩
    · rw [tx_em h1, FUSSNP.tu_succ]; linarith
    · rw [tx_em h1, FUSSNP.tu_succ]; linarith
  · refine Psi_inj cs χ χ.order m k ?_
    have hk : ((t : ℤ) : ℝ) = (s : ℝ) + 1 - 2 * k := by
      have : ((t + 2 * k : ℤ) : ℝ) = ((s + 1 : ℤ) : ℝ) := by rw [h1]
      push_cast at this; linarith
    have q1 : ∀ (n : ℤ) (y : ℕ × B) (x : ℤ × B) (c : ℝ), x = em k y → (n : ℝ) * ph χ.order m + 2 * k * th χ.order m = c →
        Psi cs χ χ.order m k (zp χ m n (FUSSPL.lv χ x, 0)) = FUSSNP.Z c (FANRHO.lv cs χ (om M) y) := fun n y x c hx hc => by
      rw [hx, ← hc]; exact Psi_Z cs χ χ.order m k _ y
    have t1 := q1 (m * (t - 1) + 1) (s, i) (t - 1, i) ((s : ℝ) * th χ.order m + ph χ.order m) (Prod.ext (by show t - 1 = (s : ℤ) - 2 * k; omega) rfl) (by rw [th_eq]; push_cast; rw [hk]; ring)
    have t2 := q1 (m * (t + 1) + 1) (s + 2, i) (t + 1, i) (((s : ℝ) + 2) * th χ.order m + ph χ.order m) (Prod.ext (by show t + 1 = ((s + 2 : ℕ) : ℤ) - 2 * k; push_cast; omega) rfl)
      (by rw [th_eq]; push_cast; rw [hk]; ring)
    have t3 := fun j => q1 (m * t + 1) (s + 1, j) (t, j) (((s : ℝ) + 1) * th χ.order m + ph χ.order m) (Prod.ext (by show t = ((s + 1 : ℕ) : ℤ) - 2 * k; push_cast; omega) rfl)
      (by rw [th_eq]; push_cast; rw [hk]; ring)
    have t4 := fun y : ℕ × B => q1 (m * (em k y).1) y (em k y) ((y.1 : ℝ) * th χ.order m) rfl (by rw [th_eq]; show ((m * ((y.1 : ℤ) - 2 * k) : ℤ) : ℝ) * _ + _ = _; push_cast; ring)
    rw [map_add, map_add, map_sum, map_sum, t1, t2, FUSSNP.rel_row cs χ hω P hM D h2 h3 h4, Finset.sum_image (em_inj k).injOn]
    congr 1
    · symm
      rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_]
      · exact Finset.sum_congr rfl fun j _ => by rw [map_smul, t3 j, pij_em cs χ h1 h2]
      · have h5 := bit_le χ j
        have h6 : ¬ bit χ j = (s + 1) % 2 := fun h => hj ((hS j).2 ((pl_t cs χ h1 j).2 h))
        rw [(FUSSNP.pc_eq P hω hM D h2 h3 h4 j).1 (by omega), zero_smul]
    · exact Finset.sum_congr rfl fun y _ => by rw [map_smul, t4 y, qx_em h1]
  · obtain ⟨-, h51, h52, -⟩ := FUSSNP.pc_eq P hω hM D h2 h3 h4 j
    have h53 := pij_em cs χ (m := m) h1 h2 Y b j
    refine ⟨by rw [h53]; exact h51, fun h => by rw [h53]; exact h52 h, fun hh => ?_⟩
    rw [h53]
    have ang : ∀ y ∈ Y, FUSSNP.tu (th χ.order m) (ph χ.order m) (s + 1) y = Real.pi / 2 := by
      intro y hy
      have h7 : 2 * (t - ((y.1 : ℤ) - 2 * k)) = χ.order := hh _ (Finset.mem_image_of_mem (em k) hy)
      have h8 : (χ.order : ℤ) = 2 * ((s : ℤ) + 1 - y.1) := by omega
      have h8' : (χ.order : ℝ) = 2 * ((s : ℝ) + 1 - y.1) := by exact_mod_cast h8
      have h9 := P.sum
      rw [h8'] at h9
      rw [FUSSNP.tu_succ]; linarith
    have w0 := wvM_zero cs χ (s := s) (j := j) (b := fun y => b (em k y)) ang
    unfold FUSSNP.pcM
    rw [map_sub, map_smul, map_smul, FANRHO.up_eq hω h2, w0, smul_zero, sub_zero, smul_eq_mul, FANRAD.Gm_form, Gam_eq]

theorem proof_NMAT : NMAT := by
  intro B W _ _ M _ _ cs hM χ
  have hω := om_wt cs
  refine ⟨fun t k i hp X b C => ?_, fun m hm => ?_⟩
  · -- the shift of a carrier
    have sl : ∀ x : ℤ × B, FUSSPL.lv χ (x.1 + 2 * k, x.2) = F16.CoxeterSystem.geometricRepresentation cs ((χ.prod false * χ.prod true) ^ k) (FUSSPL.lv χ x) := fun x => by
      unfold FUSSPL.lv; dsimp only; rw [Fw_add, F16.Glue.geometricRepresentation_mul_apply]
    have sd : ∀ x : ℤ × B, FUSSPL.dv χ (x.1 + 2 * k, x.2) = F16.CoxeterSystem.geometricRepresentation cs ((χ.prod false * χ.prod true) ^ k) (FUSSPL.dv χ x) := fun x => by
      unfold FUSSPL.dv; dsimp only; rw [Fw_add, F16.Glue.geometricRepresentation_mul_apply]
    have inj : Function.Injective fun x : ℤ × B => (x.1 + 2 * k, x.2) := fun x y h => by
      have h1 : x.1 + 2 * k = y.1 + 2 * k := congrArg Prod.fst h
      have h2 : x.2 = y.2 := (congrArg Prod.snd h : (x.1 + 2 * k, x.2).2 = (y.1 + 2 * k, y.2).2)
      exact Prod.ext (by omega) h2
    have bk : ∀ x : ℤ × B, b (x.1 + 2 * k - 2 * k, x.2) = b x := fun x => by rw [add_sub_cancel_right]
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx y hy hne hle => ?_, fun x hx => ?_, ?_⟩
    · obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
      have := C.plc x hx'
      unfold FUSSPL.IsPl at this ⊢
      rw [this]; exact decide_eq_decide.2 (by show x.1 % 2 = 1 ↔ (x.1 + 2 * k) % 2 = 1; omega)
    · obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
      have := C.win x hx'
      show t + 2 * k - χ.order ≤ x.1 + 2 * k ∧ x.1 + 2 * k ≤ t + 2 * k + 1
      omega
    · obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hy
      have := C.cmp x hx' y hy' (fun h => hne (by rw [h])) (by have : x.1 + 2 * k ≤ y.1 + 2 * k := hle; omega)
      unfold ip at this ⊢
      rwa [sd, sl, F16.Glue.geometricForm_geometricRepresentation]
    · obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
      show 0 < b (x.1 + 2 * k - 2 * k, x.2)
      rw [bk]; exact C.pos x hx'
    · rw [Finset.sum_image inj.injOn]
      have e1 := sl (t - 1, i)
      have e2 := sl (t + 1, i)
      dsimp only at e1 e2
      rw [show t + 2 * k - 1 = t - 1 + 2 * k by ring, show t + 2 * k + 1 = t + 1 + 2 * k by ring, e1, e2, ← map_sub, C.eq, map_sum]
      exact Finset.sum_congr rfl fun x _ => by dsimp only; rw [bk, sl, map_smul]
  · have hm1 : 1 ≤ m := by omega
    have P := par (h := χ.order) hm1
    obtain ⟨N₀, h0, h0'⟩ := FUSSNP.angle_unique (χ := χ) hω hM (th χ.order m) (ph χ.order m)
    refine ⟨⟨N₀, (nm_iff cs χ hM hm1).2 h0, fun N h => nm_un cs χ hM h ((nm_iff cs χ hM hm1).2 h0)⟩, fun N hN => ⟨fun i j => ?_, fun t i hp X b C j hj => ?_⟩⟩
    · have := FUSSNP.N_pos P hω hM ((nm_iff cs χ hM hm1).1 hN)
      exact ⟨this.1 i j, fun h => this.2 i j h.1 h.2⟩
    · obtain ⟨k, s, Y, h1, h2, h3, h4, rfl, D⟩ := down cs χ hM hp C
      have h5 := FUSSNP.pc_eq P hω hM D h2 h3 h4 j
      have hT := D.times hω hM h2 h3 h4
      have s0 := (P.sin_mu (FANRHO.ord_two cs χ hω hM)).1
      rw [pij_em cs χ h1 h2]
      refine ⟨h5.2.1, ?_⟩
      rw [nm_row cs χ hM hm1 hN h1 h2 h3 h4 D j]
      unfold FUSSNP.entM
      rw [← h5.2.2.2]
      refine le_add_of_nonneg_right (Finset.sum_nonneg fun y hy => ?_)
      have hy := (Finset.mem_filter.1 hy).1
      exact div_nonneg (mul_nonneg s0.le (D.pos y hy).le) (FUSSNP.sin_tu P (hT y hy).1 (hT y hy).2).1.le

theorem proof_L1139 : L1139 := by
  intro B W _ _ M _ _ cs hM χ ξ hξ t i hp X b C
  have hω := om_wt cs
  obtain ⟨k, s, Y, h1, h2, h3, h4, rfl, D⟩ := down cs χ hM hp C
  have he := xi_eig cs χ hM hξ
  have hT := D.times hω hM h2 h3 h4
  refine ⟨fun m hm N hN => ?_, fun hev hdom x hx => ?_⟩
  · have hm1 : 1 ≤ m := by omega
    have P := par (h := χ.order) hm1
    have row : ∀ y : B → ℝ, ∑ j, N i j * y j = ∑ j, FUSSNP.entM cs χ (th χ.order m) (ph χ.order m) (om M) (s + 1) Y (fun y => b (em k y)) i j * y j := fun y =>
      Finset.sum_congr rfl fun j _ => by rw [nm_row cs χ hM hm1 hN h1 h2 h3 h4 D j]
    have e0 : 2 - la χ.order m = 2 * Real.cos (th χ.order m) * Real.cos (Real.pi / χ.order) + 2 * Real.sin (th χ.order m) * Real.sin (Real.pi / χ.order) := by
      unfold la ps; rw [Real.cos_sub]; ring
    refine ⟨⟨?_, ?_⟩, fun g y g0 hy hg => ?_⟩
    · rw [row, FUSSNP.row_perron P hω hM hξ.1 he D h2 h3 h4, e0, Finset.sum_image (em_inj k).injOn]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [qx_em h1, tx_em h1]
      have : ((t - (em k y).1 : ℤ) : ℝ) = (s : ℝ) + 1 - y.1 := by
        have : t - (em k y).1 = (s : ℤ) + 1 - y.1 := by show t - ((y.1 : ℤ) - 2 * k) = _; omega
        rw [this]; push_cast; ring
      rw [this]; rfl
    · have := FUSSNP.gain_row hω hM P hξ.1 he D h2 h3 h4 (y := ξ) (fun j => le_rfl) (G := 0) le_rfl (fun x _ => by rw [add_zero, one_mul])
      rw [mul_zero, add_zero] at this
      rw [row, la_eq]; exact this
    · have := FUSSNP.gain_row hω hM P hξ.1 he D h2 h3 h4 hy g0 fun x hx => hg x.2 ⟨em k x, Finset.mem_image_of_mem _ hx, rfl⟩
      rw [row, la_eq]
      refine le_trans (le_of_eq ?_) this
      unfold ps; ring
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    have h5 := FANRAD.dom_times hω hM hξ.1 he D h2 h3 h4 (fun j hj => by
      obtain ⟨g, hg | hg⟩ := hj
      · exact hdom j ⟨g, hg⟩
      · refine hdom j ⟨cs.simple j * g, ?_⟩
        rw [F16.Glue.geometricRepresentation_mul_apply, hg, map_neg, F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricForm_simpleRoot_self, mul_one, two_smul]
        abel) y hy
    have h6 := hT y hy
    obtain ⟨n, hn⟩ := hev
    show 2 * (t - ((y.1 : ℤ) - 2 * k)) = χ.order
    omega

end Rows

end FUSSARM

/-! ## 4. The diagram and the arms: Lemmas 11.40 and 11.41 -/

namespace FUSSARM

open FANTRUNC (ip)

open F1 F16 F74 VIII93U
open FANPOLY (bit)
open FANRAD (Gm Dg Big Simp Full)

section Diag
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

theorem edge_gm {i j : B} (h : Gm M i j ≠ 0) : Edge M i j := FANRAD.adj_of_Gm h

include cs in
theorem gm_edge {i j : B} (h : Edge M i j) : 0 < Gm M i j :=
  mul_pos two_pos (F9.Plane.cosMatrix_pos_of_adj cs (show (coxeterGraph M).Adj i j from (SimpleGraph.fromRel_adj _ _ _).2 ⟨h.1, Or.inl h.2⟩))

theorem gm_lab {i j : B} (h : i ≠ j) : Gm M i j = 2 * Real.cos (Real.pi / M i j) := by
  unfold FANRAD.Gm; rw [F9.Plane.cosMatrix_apply, ite_eq_right h]

theorem ne_lab {i j : B} (h : M i j ≠ 1) : i ≠ j := fun e => h (by rw [e, M.diagonal])

theorem gm_three {i j : B} (h : M i j = 3) : Gm M i j = 1 := by
  rw [gm_lab (ne_lab (by rw [h]; norm_num)), h, Nat.cast_ofNat, Real.cos_pi_div_three]; norm_num

theorem gm_four {i j : B} (h : M i j = 4) : Gm M i j ^ 2 = 2 := by
  rw [gm_lab (ne_lab (by rw [h]; norm_num)), h, Nat.cast_ofNat, Real.cos_pi_div_four, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem gm_five {i j : B} (h : M i j = 5) : Gm M i j ^ 2 = Gm M i j + 1 := by
  rw [gm_lab (ne_lab (by rw [h]; norm_num)), h, Nat.cast_ofNat, Real.cos_pi_div_five]
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  linear_combination this / 4

include cs in
theorem lab_three {i j : B} (h : Gm M i j = 1) : M i j = 3 := by
  rcases FANRAD.Gm_val cs i j with h1 | h1 | h1 | h1 | h1
  · rw [h] at h1; norm_num at h1
  · exact h1.2
  · rw [h] at h1; norm_num at h1
  · rw [h] at h1; norm_num at h1
  · rw [h] at h1; norm_num at h1

omit [Finite W] in
theorem big_iff (i : B) : BigN M i ↔ Big M i := by
  unfold BigN FANRAD.Big FANRAD.Dq
  rw [Finset.sum_congr rfl fun j _ => by rw [Gam_eq]]

include cs in
theorem simp_iff (i : B) : (∀ j, Edge M i j → M i j = 3) ↔ Simp M i := by
  constructor
  · intro h j
    by_cases h1 : Gm M i j = 0
    · exact Or.inl h1
    · exact Or.inr (gm_three (h j (edge_gm h1)))
  · intro h j hj
    exact lab_three cs ((h j).resolve_left (gm_edge cs hj).ne')

theorem arm_of {r : ℕ} {e : ℕ → B} (A : IsArm M r e) : FANRAD.Arm M e r := by
  intro k h1 hk j
  by_cases a : j = e (k + 1)
  · rw [ite_eq_left a, a, gm_three (A.edge k h1 hk), ite_eq_right, add_zero]
    rintro ⟨h2, h3⟩
    have := A.inj (k + 1) (k - 1) (by omega) (by omega) (by omega) (by omega) h3
    omega
  · rw [ite_eq_right a, zero_add]
    by_cases b : 2 ≤ k ∧ j = e (k - 1)
    · rw [ite_eq_left b, b.2, FANRAD.Gm_symm]
      have := A.edge (k - 1) (by omega) (by omega)
      rw [show k - 1 + 1 = k by omega] at this
      exact gm_three this
    · rw [ite_eq_right b]
      by_contra h
      rcases A.nbr k h1 hk j (edge_gm h) with h2 | h2
      · exact a h2
      · exact b h2

variable {v : B → ℝ} {κ : ℝ} (G : Dg M v κ)

include G in
/-- **the nodes of an arm are different** -/
theorem arm_inj {r : ℕ} {e : ℕ → B} (A : FANRAD.Arm M e r) : ∀ b, b ≤ r + 1 → ∀ a, 1 ≤ a → a < b → e a ≠ e b := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro hb a ha hab h
    rcases Nat.lt_or_ge (a + 1) b with h1 | h1
    · have h2 := A.next (k := b - 1) (by omega) (by omega)
      rw [show b - 1 + 1 = b by omega, ← h, FANRAD.Gm_symm, A a ha (by omega)] at h2
      by_cases h3 : e (b - 1) = e (a + 1)
      · rcases Nat.lt_or_ge (a + 1) (b - 1) with h4 | h4
        · exact ih (b - 1) (by omega) (by omega) (a + 1) (by omega) h4 h3.symm
        · have h5 := A.ne2 G (k := a + 1) (by omega) (by omega)
          rw [show a + 1 + 1 = b by omega, Nat.add_sub_cancel] at h5
          exact h5 h.symm
      · rw [ite_eq_right h3, zero_add] at h2
        by_cases h4 : 2 ≤ a ∧ e (b - 1) = e (a - 1)
        · exact ih (b - 1) (by omega) (by omega) (a - 1) (by omega) (by omega) h4.2.symm
        · rw [ite_eq_right h4] at h2; exact h2 rfl
    · obtain rfl : b = a + 1 := by omega
      exact (FANRAD.adj_of_Gm (A.next ha (by omega))).1 h

include G cs in
theorem isArm {r : ℕ} (hr : 1 ≤ r) {e : ℕ → B} (A : FANRAD.Arm M e r) : IsArm M r e where
  one := hr
  inj k l h1 h2 h3 h4 h := by
    rcases Nat.lt_trichotomy k l with h5 | h5 | h5
    · exact absurd h (arm_inj G A l h4 k h1 h5)
    · exact h5
    · exact absurd h.symm (arm_inj G A k h2 l h3 h5)
  edge k h1 hk := lab_three cs (A.one G h1 hk)
  nbr k h1 hk j hj := by
    have h := (gm_edge cs hj).ne'
    rw [A k h1 hk j] at h
    by_cases a : j = e (k + 1)
    · exact Or.inl a
    · rw [ite_eq_right a, zero_add] at h
      by_cases b : 2 ≤ k ∧ j = e (k - 1)
      · exact Or.inr b
      · rw [ite_eq_right b] at h; exact absurd rfl h

variable {h : ℕ} (hh : 2 ≤ h) (hk : κ = 2 * Real.cos (Real.pi / h))

include G hh hk in
/-- the big nodes are ends of arms -/
theorem big_arm {b : B} (hb : Big M b) : ∃ (e : ℕ → B) (m : ℕ), 1 ≤ m ∧ FANRAD.Arm M e m ∧ e (m + 1) = b := by
  obtain ⟨a, hab⟩ := G.big_nbr hb
  have hab' : Gm M a b = 1 := by rw [G.symm]; exact hab
  have ha := G.big_simple hb hab
  obtain ⟨e, m, k, h1, hkm, hek, A, hB⟩ := G.arm_big hh hk hb ha (G.simp_of ha hab')
  have row := A k h1 hkm b
  rw [hek, hab'] at row
  have h3 : b = e (k + 1) := by
    by_contra h4
    rw [ite_eq_right h4, zero_add] at row
    by_cases h5 : 2 ≤ k ∧ b = e (k - 1)
    · exact A.Dle G (k := k - 1) (by omega) (by omega) (h5.2 ▸ hb)
    · rw [ite_eq_right h5] at row; norm_num at row
  have h4 : k = m := by
    by_contra h5
    exact A.Dle G (k := k + 1) (by omega) (by omega) (h3 ▸ hb)
  subst h4
  exact ⟨e, k, h1, A, h3.symm⟩

include G hh hk in
/-- **the eigenvector increases on an arm with a big end** -/
theorem arm_mono {r : ℕ} {e : ℕ → B} (hr : 1 ≤ r) (A : FANRAD.Arm M e r) (hB : Big M (e (r + 1))) {k : ℕ} (h1 : 1 ≤ k) (hkr : k ≤ r) : v (e k) < v (e (k + 1)) := by
  have hl := A.len G hh hk hr hB
  have a1 := A.sin G hk k h1 (by omega)
  have a2 := A.sin G hk (k + 1) (by omega) (by omega)
  have hπ := Real.pi_pos
  have h0 : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have p0 : 0 < Real.pi / h := by positivity
  have s0 : 0 < Real.sin (Real.pi / h) := Real.sin_pos_of_pos_of_lt_pi p0 (by rw [div_lt_iff₀ (by linarith)]; nlinarith)
  have hl' : 2 * ((k : ℝ) + 1) ≤ h := by exact_mod_cast (by omega : 2 * (k + 1) ≤ h)
  have b1 : ((k + 1 : ℕ) : ℝ) * (Real.pi / h) ≤ Real.pi / 2 := by
    push_cast
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]; nlinarith
  have k0 : (1 : ℝ) ≤ k := by exact_mod_cast h1
  have b2 : Real.sin ((k : ℝ) * (Real.pi / h)) < Real.sin (((k + 1 : ℕ) : ℝ) * (Real.pi / h)) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by have : 0 ≤ (k : ℝ) * (Real.pi / h) := by positivity
                                               linarith) b1 (by push_cast; linarith)
  refine lt_of_mul_lt_mul_right ?_ s0.le
  rw [a1, a2]; exact mul_lt_mul_of_pos_left b2 (G.pos _)

include G hh hk in
/-- **the arm of a node is unique** -/
theorem arm_unique {r r' : ℕ} {e e' : ℕ → B} (hr : 1 ≤ r) (hr' : 1 ≤ r') (A : FANRAD.Arm M e r) (A' : FANRAD.Arm M e' r') (hB : Big M (e (r + 1))) (hB' : Big M (e' (r' + 1)))
    {k k' : ℕ} (h1 : 1 ≤ k) (hkr : k ≤ r) (h1' : 1 ≤ k') (hkr' : k' ≤ r') (he : e k = e' k') : k' = k ∧ r' = r ∧ ∀ j, 1 ≤ j → j ≤ r + 1 → e' j = e j := by
  -- the larger neighbour
  have up : ∀ {l l'}, 1 ≤ l → l ≤ r → 1 ≤ l' → l' ≤ r' → e l = e' l' → e (l + 1) = e' (l' + 1) := by
    intro l l' a1 a2 a3 a4 a5
    have b1 := A.next a1 a2
    rw [a5, A' l' a3 a4] at b1
    by_contra b2
    rw [ite_eq_right b2, zero_add] at b1
    by_cases b3 : 2 ≤ l' ∧ e (l + 1) = e' (l' - 1)
    · have c1 := arm_mono G hh hk hr A hB a1 a2
      have c2 := arm_mono G hh hk hr' A' hB' (k := l' - 1) (by omega) (by omega)
      rw [show l' - 1 + 1 = l' by omega, ← a5, ← b3.2] at c2
      exact absurd c1 (not_lt.2 c2.le)
    · rw [ite_eq_right b3] at b1; exact b1 rfl
  -- the smaller neighbour
  have down : ∀ {l l'}, 2 ≤ l → l ≤ r → 1 ≤ l' → l' ≤ r' → e l = e' l' → 2 ≤ l' ∧ e (l - 1) = e' (l' - 1) := by
    intro l l' a1 a2 a3 a4 a5
    have b1 := A.next (k := l - 1) (by omega) (by omega)
    rw [show l - 1 + 1 = l by omega, FANRAD.Gm_symm, a5, A' l' a3 a4] at b1
    have b2 : e (l - 1) ≠ e' (l' + 1) := fun b2 => by
      have c1 := arm_mono G hh hk hr A hB (k := l - 1) (by omega) (by omega)
      have c2 := arm_mono G hh hk hr' A' hB' a3 a4
      rw [show l - 1 + 1 = l by omega, a5, b2] at c1
      exact absurd c1 (not_lt.2 c2.le)
    rw [ite_eq_right b2, zero_add] at b1
    by_contra b3
    rw [ite_eq_right b3] at b1; exact b1 rfl
  have kk : ∀ l, 1 ≤ l → l ≤ r → ∀ l', 1 ≤ l' → l' ≤ r' → e l = e' l' → l' = l ∧ ∀ j, 1 ≤ j → j ≤ l → e j = e' j := by
    intro l a1
    induction l, a1 using Nat.le_induction with
    | base =>
      intro a2 l' a3 a4 a5
      have : l' = 1 := by
        by_contra b1
        have b2 := A'.next (k := l' - 1) (by omega) (by omega)
        rw [show l' - 1 + 1 = l' by omega, FANRAD.Gm_symm, ← a5, A 1 le_rfl a2, ite_eq_right (fun h => by omega : ¬ (2 ≤ 1 ∧ _)), add_zero] at b2
        have b3 : e' (l' - 1) = e (1 + 1) := by by_contra b3; rw [ite_eq_right b3] at b2; exact b2 rfl
        have c1 := arm_mono G hh hk hr A hB le_rfl a2
        have c2 := arm_mono G hh hk hr' A' hB' (k := l' - 1) (by omega) (by omega)
        rw [show l' - 1 + 1 = l' by omega, ← a5, b3] at c2
        exact absurd c1 (not_lt.2 c2.le)
      subst this
      exact ⟨rfl, fun j j1 j2 => by obtain rfl : j = 1 := by omega
                                    exact a5⟩
    | succ l a1 ih =>
      intro a2 l' a3 a4 a5
      obtain ⟨b1, b2⟩ := down (by omega) a2 a3 a4 a5
      rw [Nat.add_sub_cancel] at b2
      obtain ⟨b3, b4⟩ := ih (by omega) (l' - 1) (by omega) (by omega) b2
      obtain rfl : l' = l + 1 := by omega
      refine ⟨rfl, fun j j1 j2 => ?_⟩
      rcases (by omega : j ≤ l ∨ j = l + 1) with h | rfl
      · exact b4 j j1 h
      · exact a5
  obtain ⟨rfl, low⟩ := kk k h1 hkr k' h1' hkr' he
  have hi : ∀ j, k' ≤ j → j ≤ r + 1 → j ≤ r' + 1 → e j = e' j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _ _; exact he
    | succ j hj ih => intro a1 a2; exact up (by omega) (by omega) (by omega) (by omega) (ih (by omega) (by omega))
  have rr : r' = r := by
    rcases Nat.lt_trichotomy r r' with h | h | h
    · exact absurd (hi (r + 1) (by omega) le_rfl (by omega) ▸ hB) (A'.Dle G (by omega) (by omega))
    · exact h.symm
    · exact absurd ((hi (r' + 1) (by omega) (by omega) le_rfl).symm ▸ hB') (A.Dle G (by omega) (by omega))
  refine ⟨rfl, rr, fun j j1 j2 => ?_⟩
  rcases Nat.le_total j k' with h | h
  · exact (low j j1 h).symm
  · exact (hi j h j2 (by omega)).symm

variable (hM : IsIrreducible M)

include hM in
theorem dg (hc : 3 ≤ Fintype.card B) {ξ : B → ℝ} (hξ : IsXi M ξ) : Dg M ξ (2 * Real.cos (Real.pi / χ.order)) :=
  FANRAD.mkDg cs hM hc (FANRHO.ord_two cs χ (om_wt cs) hM) hξ.1 (xi_eig cs χ hM hξ)

/-- the node `i*` is joined to `i` by odd edges -/
theorem star_odd {st : B → B} (h : IsStar χ st) (i : B) : F13.OddJoined M i (st i) :=
  FANRAD.orbit_odd (cs := cs) ⟨_, Or.inr (h i)⟩

theorem proof_L1140 : L1140 := by
  intro B W _ _ M _ _ cs hM χ hc
  obtain ⟨-, ⟨ξ, hξ⟩, hx, -⟩ := proof_WAVE B W M cs hM χ
  have G := dg cs χ hM hc hξ
  have h2 := FANRHO.ord_two cs χ (om_wt cs) hM
  have hψ : (χ.order : ℝ) * (Real.pi / χ.order) = Real.pi := by
    have : (χ.order : ℝ) ≠ 0 := by exact_mod_cast (by omega : χ.order ≠ 0)
    field_simp
  obtain ⟨st₀, hst₀, hs1, -⟩ := star_all cs χ hM
  have bst : ∀ b, Big M b → ∀ st, IsStar χ st → st b = b := fun b hb st h => by
    rcases G.big_max hb (star_odd cs χ h b) with h1 | h1
    · exact h1
    · rw [(hx ξ hξ).2 st h b] at h1; exact absurd h1 (lt_irrefl _)
  have hev : ∀ b, Big M b → Even χ.order := fun b hb => by
    have := hs1 b
    rw [bst b hb st₀ hst₀] at this
    exact Nat.even_iff.2 (by omega)
  refine ⟨⟨fun i => ?_, fun i j h => ?_, fun i j hi h h3 => ?_⟩, fun b hb => ⟨bst b ((big_iff b).1 hb), hev b ((big_iff b).1 hb), fun t X c hp C => ?_⟩, fun b hb => ⟨?_, fun r e A he => ⟨?_, fun ζ hζ k h1 hk => ?_⟩⟩,
    fun ⟨b, hb⟩ i hi hs => ?_, fun hB => ?_⟩
  · have := G.D_lt i
    unfold FANRAD.Dq at this
    rw [Finset.sum_congr rfl fun j _ => by rw [Gam_eq]]; exact this
  · rcases G.val i j with h1 | h1 | h1 | h1
    · exact absurd h1.1 (gm_edge cs h).ne'
    · exact Or.inl h1.2
    · exact Or.inr (Or.inl h1.2)
    · exact Or.inr (Or.inr h1.2)
  · have hs : ¬ Simp M i := fun hs => h3 ((simp_iff cs i).2 hs j h)
    obtain ⟨p, -, h4, h5⟩ := G.leaf (fun h => hi ((big_iff i).2 h)) hs
    have only : ∀ k, Edge M i k → k = p := fun k hk => by
      by_contra h6; exact (gm_edge cs hk).ne' (h4 k h6)
    exact ⟨by rw [only j h]; exact (big_iff p).2 h5, fun k hk => (only k hk).trans (only j h).symm⟩
  · refine (proof_L1139 B W M cs hM χ ξ hξ t b hp X c C).2 (hev b ((big_iff b).1 hb)) fun j ⟨g, hg⟩ => ?_
    rcases G.big_max ((big_iff b).1 hb) (FANRAD.orbit_odd (cs := cs) ⟨g, Or.inl hg⟩) with h | h
    · rw [h]
    · exact h.le
  · obtain ⟨e, m, h1, A, h3⟩ := big_arm G h2 rfl ((big_iff b).1 hb)
    exact ⟨m, e, isArm cs G h1 A, h3⟩
  · exact (arm_of A).len G h2 rfl A.one (by rw [he]; exact (big_iff b).1 hb)
  · have G' := dg cs χ hM hc hζ
    have a1 := (arm_of A).sin G' rfl k h1 hk
    have a2 := (arm_of A).sin G' rfl (r + 1) (by omega) le_rfl
    rw [he] at a2
    have s0 : 0 < Real.sin (Real.pi / χ.order) := by
      have := FANRAD.sψ_pos hψ (j := 1) le_rfl (by omega)
      rwa [Nat.cast_one, one_mul] at this
    have e1 : U χ.order (r + 1) = Real.sin (((r + 1 : ℕ) : ℝ) * (Real.pi / χ.order)) := by unfold U ps; push_cast; rfl
    rw [e1, U_nat]
    unfold ps
    refine mul_right_cancel₀ s0.ne' ?_
    linear_combination Real.sin (((r + 1 : ℕ) : ℝ) * (Real.pi / χ.order)) * a1 - Real.sin ((k : ℝ) * (Real.pi / χ.order)) * a2
  · have hi' : ¬ Big M i := fun h => hi ((big_iff i).2 h)
    obtain ⟨e, m, k, h1, hkm, hek, A, hBe⟩ := G.arm_big h2 rfl ((big_iff b).1 hb) hi' ((simp_iff cs i).1 hs)
    have hm : 1 ≤ m := by omega
    have A' := isArm cs G hm A
    refine ⟨m, e, A', (big_iff _).2 hBe, ⟨k, ⟨h1, hkm, hek⟩, fun l ⟨l1, l2, l3⟩ => A'.inj l k l1 (by omega) h1 (by omega) (l3.trans hek.symm)⟩, ?_⟩
    rintro r' e' A'' hB'' ⟨k', k1, k2, k3⟩
    obtain ⟨-, h5, h6⟩ := arm_unique G h2 rfl hm A''.one A (arm_of A'') hBe ((big_iff _).1 hB'') h1 hkm k1 k2 (hek.trans k3.symm)
    exact ⟨h5, h6⟩
  · have hB' : ∀ b, ¬ Big M b := fun b h => hB b ((big_iff b).2 h)
    have hs : ∀ i, Simp M i := fun i => by
      by_contra h
      obtain ⟨p, -, -, hp⟩ := G.leaf (hB' i) h
      exact hB' p hp
    obtain ⟨i₀⟩ : Nonempty B := hM.1
    obtain ⟨e₀, m₀, hm₀, A₀, -, -⟩ := G.arm (hB' i₀) (hs i₀)
    obtain ⟨e, m, h1, -, -, h3⟩ := FANRAD.Arm.up G h2 rfl χ.order e₀ m₀ hm₀ A₀ (by omega)
    have hm : 1 ≤ m := by omega
    have F : Full M e m := h3.resolve_left (hB' _)
    have ord := F.order G h2 hψ hm
    have A := isArm cs G hm F.1
    have card : Fintype.card B = m + 1 := by
      have h5 : (Finset.Icc 1 (m + 1)).image e = Finset.univ := Finset.eq_univ_of_forall fun j => by
        obtain ⟨k, k1, k2, k3⟩ := F.all G hm j
        exact Finset.mem_image.2 ⟨k, Finset.mem_Icc.2 ⟨k1, k2⟩, k3⟩
      have h6 := Finset.card_image_of_injOn (s := Finset.Icc 1 (m + 1)) (f := e) fun k hk l hl h => by
        have hk := Finset.mem_Icc.1 (Finset.mem_coe.1 hk)
        have hl := Finset.mem_Icc.1 (Finset.mem_coe.1 hl)
        exact A.inj k l hk.1 hk.2 hl.1 hl.2 h
      rw [h5, Finset.card_univ, Nat.card_Icc] at h6
      omega
    rw [card]
    refine ⟨fun i => (simp_iff cs i).2 (hs i), by omega, e, fun i => ?_, fun k l k1 k2 l1 l2 => ?_⟩
    · obtain ⟨k, k1, k2, k3⟩ := F.all G hm i
      exact ⟨k, ⟨k1, k2, k3⟩, fun l ⟨l1, l2, l3⟩ => A.inj l k l1 l2 k1 k2 (l3.trans k3.symm)⟩
    · have ee : Edge M (e k) (e l) ↔ Gm M (e k) (e l) ≠ 0 := ⟨fun h => (gm_edge cs h).ne', edge_gm⟩
      rw [ee]
      rcases Nat.lt_or_ge m k with h4 | h4
      · obtain rfl : k = m + 1 := by omega
        rw [F.2]
        constructor
        · intro h
          have h5 : e l = e m := by by_contra h5; rw [ite_eq_right h5] at h; exact h rfl
          have := A.inj l m l1 l2 hm (by omega) h5
          omega
        · rintro (h | h)
          · omega
          · obtain rfl : l = m := by omega
            rw [ite_eq_left rfl]; norm_num
      · constructor
        · intro h
          rcases A.nbr k k1 h4 _ (edge_gm h) with h5 | ⟨h5, h6⟩
          · exact Or.inl (A.inj _ _ l1 l2 (by omega) (by omega) h5)
          · have := A.inj _ _ l1 l2 (by omega) (by omega) h6
            omega
        · rintro (rfl | rfl)
          · exact F.1.next k1 h4
          · rw [FANRAD.Gm_symm]; exact F.1.next l1 (by omega)

/-! ### Lemma 11.41 -/

theorem Lk_em (k₀ : ℤ) (e : ℕ → B) (k q : ℕ) {s : ℤ} (hs : s = (q : ℤ) - 2 * k₀) :
    FANRAD.Lk χ (om M) e k q = (2 : ℝ) • F16.CoxeterSystem.geometricRepresentation cs (el cs χ k₀) (le χ e s k) := by
  unfold FANRAD.Lk le
  split_ifs with h
  · rw [map_zero, smul_zero]
  · rw [lv_em cs χ k₀, hs]; rfl

theorem proof_L1141 : L1141 := by
  intro B W _ _ M _ _ cs hM χ r e A
  have hω := om_wt cs
  have A' := arm_of A
  refine ⟨fun k hk s => ⟨fun hp => ?_, fun hp => ?_⟩, fun st hst => ⟨fun m hm N hN k h1 hk hkh y => ?_, fun hrh i hi hj1 hj2 hl t X b hp C => ?_⟩⟩
  · -- first formula
    obtain ⟨k₀, q, hq⟩ : ∃ (k₀ : ℤ) (q : ℕ), s = (q : ℤ) - 2 * k₀ := ⟨|s|, (s + 2 * |s|).toNat, by have := neg_abs_le s; have := abs_nonneg s; omega⟩
    have hb : bit χ (e 1) = q % 2 := (pl_em cs χ k₀ (q, e 1)).1 (by unfold em; dsimp only; rw [← hq]; exact hp)
    have h := A'.I (χ := χ) hω k hk q hb
    rw [Lk_em cs χ k₀ e (k + 1) (q + k) (s := s + k) (by push_cast; omega), Lk_em cs χ k₀ e k (q + k + 1) (s := s + k + 1) (by push_cast; omega), lv_em cs χ k₀, ← smul_sub, ← map_sub] at h
    rw [le2 cs _ h, hq]; rfl
  · obtain ⟨k₀, q, hq⟩ : ∃ (k₀ : ℤ) (q : ℕ), s = (q : ℤ) - 2 * k₀ := ⟨|s|, (s + 2 * |s|).toNat, by have := neg_abs_le s; have := abs_nonneg s; omega⟩
    have e0 : (s + k + 1, e 1) = em k₀ (q + 1 + k, e 1) := Prod.ext (by show s + k + 1 = ((q + 1 + k : ℕ) : ℤ) - 2 * k₀; push_cast; omega) rfl
    rw [e0] at hp
    have h := A'.II (χ := χ) hω k hk q ((pl_em cs χ k₀ _).1 hp)
    rw [Lk_em cs χ k₀ e (k + 1) (q + 1) (s := s + 1) (by push_cast; omega), Lk_em cs χ k₀ e k q hq, lv_em cs χ k₀, ← smul_sub, ← map_sub] at h
    rw [le2 cs _ h, e0]
  · obtain ⟨st₀, h0, hs1, hs2⟩ := star_all cs χ hM
    obtain rfl := star_un cs χ hst h0
    obtain ⟨v, hv, he⟩ := perron cs χ hM
    have F := FUSSNP.mkNfM (par (show 1 ≤ m by omega)) hω hM ((nm_iff cs χ hM (by omega)).1 hN) hv he hs1 hs2
    have R := F.arm e r A' k h1 hk hkh y
    have e1 : T χ.order m ((k : ℤ) - 1) = Real.sin (((k : ℝ) - 1) * th χ.order m + ph χ.order m) := by unfold T; push_cast; rfl
    have e2 : T χ.order m ((k : ℤ) + 1) = Real.sin (((k : ℝ) + 1) * th χ.order m + ph χ.order m) := by unfold T; push_cast; rfl
    rw [T_nat, e1, e2, R]
    by_cases h : k = 1
    · rw [ite_eq_left h, ite_eq_right (by omega)]
    · rw [ite_eq_right h, ite_eq_left (by omega)]
  · obtain ⟨st₀, h0, hs1, hs2⟩ := star_all cs χ hM
    obtain rfl := star_un cs χ hst h0
    obtain ⟨k, s, Y, h1, h2, h3, h4, rfl, D⟩ := down cs χ hM hp C
    have hed : Edge M i (e (r + 1)) := (hj1 _).2 rfl
    have zero : ∀ {a j : B}, ¬ Edge M a j → Gm M a j = 0 := fun h => by by_contra h'; exact h (edge_gm h')
    obtain ⟨Y', b', D', hY'⟩ := FUSSNP.leaf_carrier hω hM hs1 hs2 A' A.one (gm_edge cs hed) rfl (fun j hj => zero fun h => hj ((hj1 j).1 h))
      (by rw [FANRAD.Gm_symm]; exact gm_three (A.edge r A.one le_rfl)) (fun j a1 a2 => zero fun h => ((hj2 j).1 h).elim a1 a2)
      (hl.imp gm_four gm_five) hrh h2 h4
    obtain ⟨rfl, -⟩ := FANRHO.carrier_unique hω hM h2 h3 D D'
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact hY' y hy

end Diag

end FUSSARM

/-! ## 5. Proposition 11.44, the step "all `f_i` are 0", and Lemma 11.38 -/

namespace FUSSARM

open FANTRUNC (ip)

open F1 F16 F74 VIII93U
open FANPOLY (bit)
open FANRAD (Gm Dg Big)

section Mat
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι ℝ}

/-- a nonnegative test vector of a matrix that is positive on the edges of a connected graph can be made positive -/
theorem make_pos (h0 : ∀ i j, 0 ≤ N i j) {G : SimpleGraph ι} (hG : G.Connected) (hE : ∀ i j, G.Adj i j → 0 < N i j) :
    ∀ (n : ℕ) (y : ι → ℝ), (Finset.univ.filter fun i => y i = 0).card ≤ n → (∀ i, 0 ≤ y i) → (∀ i, 2 * y i ≤ ∑ j, N i j * y j) → (∃ i, 2 * y i < ∑ j, N i j * y j) →
      ∃ y : ι → ℝ, (∀ i, 0 < y i) ∧ (∀ i, 2 * y i ≤ ∑ j, N i j * y j) ∧ ∃ i, 2 * y i < ∑ j, N i j * y j := by
  intro n
  induction n with
  | zero =>
    intro y hc y0 hy hb
    refine ⟨y, fun i => lt_of_le_of_ne (y0 i) fun h => ?_, hy, hb⟩
    have h1 : i ∈ Finset.univ.filter fun i => y i = 0 := Finset.mem_filter.2 ⟨Finset.mem_univ _, h.symm⟩
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hc)] at h1
    exact absurd h1 (Finset.notMem_empty _)
  | succ n ih =>
    intro y hc y0 hy ⟨b, hb⟩
    by_cases hz : ∃ i, y i = 0
    · obtain ⟨i₀, hi₀⟩ := hz
      obtain ⟨j₀, hj₀⟩ : ∃ j, y j ≠ 0 := by
        by_contra h
        push Not at h
        rw [Finset.sum_eq_zero fun j _ => by rw [h j, mul_zero], h b, mul_zero] at hb
        exact lt_irrefl _ hb
      obtain ⟨p, q, hpq, hp, hq⟩ : ∃ p q, G.Adj p q ∧ y p = 0 ∧ y q ≠ 0 := by
        by_contra h
        push Not at h
        obtain ⟨w⟩ := hG.preconnected i₀ j₀
        have : ∀ {a c : ι} (w : G.Walk a c), y a = 0 → y c = 0 := fun w => by
          induction w with
          | nil => exact id
          | cons h1 _ ih => exact fun h2 => ih (h _ _ h1 h2)
        exact hj₀ (this w hi₀)
      have s0 : ∀ i, 0 ≤ ∑ j, N i j * y j := fun i => Finset.sum_nonneg fun j _ => mul_nonneg (h0 i j) (y0 j)
      have e : ∀ i, ∑ j, N i j * (y j + ∑ l, N j l * y l) - 2 * (y i + ∑ l, N i l * y l) =
          (∑ j, N i j * y j - 2 * y i) + ∑ j, N i j * (∑ l, N j l * y l - 2 * y j) := fun i => by
        simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have : ∑ j, N i j * (2 * y j) = 2 * ∑ j, N i j * y j := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [this]; ring
      have p0 : ∀ i, 0 ≤ ∑ j, N i j * (∑ l, N j l * y l - 2 * y j) := fun i => Finset.sum_nonneg fun j _ => mul_nonneg (h0 i j) (sub_nonneg.2 (hy j))
      refine ih (fun i => y i + ∑ l, N i l * y l) ?_ (fun i => add_nonneg (y0 i) (s0 i)) (fun i => ?_) ⟨b, ?_⟩
      · refine Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card ?_) hc)
        refine (Finset.ssubset_iff_of_subset fun i hi => ?_).2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩, fun h => ?_⟩
        · have h1 : y i + ∑ l, N i l * y l = 0 := (Finset.mem_filter.1 hi).2
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by linarith [y0 i, s0 i]⟩
        · have h1 : y p + ∑ l, N p l * y l = 0 := (Finset.mem_filter.1 h).2
          have h2 := Finset.single_le_sum (f := fun l => N p l * y l) (fun l _ => mul_nonneg (h0 p l) (y0 l)) (Finset.mem_univ q)
          have h3 : 0 < N p q * y q := mul_pos (hE p q hpq) (lt_of_le_of_ne (y0 q) (Ne.symm hq))
          linarith [y0 p]
      · have := e i; have := p0 i; have := hy i; linarith
      · have := e b; have := p0 b; linarith
    · push Not at hz
      exact ⟨y, fun i => lt_of_le_of_ne (y0 i) (Ne.symm (hz i)), hy, b, hb⟩

end Mat

section Last
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
variable (hM : IsIrreducible M)

include hM in
theorem nm_adj {m : ℕ} (hm : 1 ≤ m) {N : Matrix B B ℝ} (hN : IsNM χ m N) : (∀ i j, 0 ≤ N i j) ∧ ∀ i j, (coxeterGraph M).Adj i j → 0 < N i j := by
  obtain ⟨h0, hE⟩ := FUSSNP.N_pos (par hm) (om_wt cs) hM ((nm_iff cs χ hM hm).1 hN)
  refine ⟨h0, fun i j h => ?_⟩
  obtain ⟨h3, h4⟩ := (SimpleGraph.fromRel_adj _ i j).1 h
  exact hE i j h3 (h4.elim id fun h5 => by rwa [M.symmetric i j])

theorem proof_P1144 : P1144 := by
  intro B W _ _ M _ _ cs hM χ hc h4 m hm N hN
  have hω := om_wt cs
  have hm1 : 1 ≤ m := by omega
  have P := par (h := χ.order) hm1
  have h2 := FANRHO.ord_two cs χ hω hM
  obtain ⟨v, hv, he⟩ := perron cs χ hM
  obtain ⟨st, hs1, hs2⟩ := FANRHO.star_ex cs χ hω hM
  have G := FANRAD.mkDg cs hM hc h2 hv he
  have F := FUSSNP.mkNfM P hω hM ((nm_iff cs χ hM hm1).1 hN) hv he hs1 hs2
  have hψ : (χ.order : ℝ) * (Real.pi / χ.order) = Real.pi := by
    have : (χ.order : ℝ) ≠ 0 := by exact_mod_cast (by omega : χ.order ≠ 0)
    field_simp
  obtain ⟨y, b, y0, hy, hb⟩ : ∃ (y : B → ℝ) (b : B), (∀ i, 0 ≤ y i) ∧ (∀ i, 2 * y i ≤ ∑ j, N i j * y j) ∧ 2 * y b < ∑ j, N b j * y j := by
    by_cases hB : ∃ b, Big M b
    · exact FUSSNP.big_case G F h2 P (two_ph hm) hψ hB
    · exact FUSSNP.path_case G F h4 P (two_ph hm) hψ (fun b hb => hB ⟨b, hb⟩)
  obtain ⟨h0, hE⟩ := nm_adj cs χ hM hm1 hN
  exact make_pos h0 hM.2 hE _ y le_rfl y0 hy ⟨b, hb⟩

theorem proof_ALLZERO : ALLZERO := by
  intro B W _ _ M _ _ cs hM χ hc h4 m hm N hN f f0 hf
  obtain ⟨y, yp, hy, b, hb⟩ := proof_P1144 B W M cs hM χ hc h4 m hm N hN
  obtain ⟨h0, hE⟩ := nm_adj cs χ hM (show 1 ≤ m by omega) hN
  by_contra hne
  push Not at hne
  obtain ⟨i₁, hi₁⟩ := hne
  have fp : ∀ i, 0 < f i := fun i => lt_of_le_of_ne (f0 i) fun h => hi₁ (FANRHO.zero_spread h0 hM.2 hE f0 hf h.symm i₁)
  -- the largest quotient
  have : Nonempty B := hM.1
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (fun i => y i / f i) Finset.univ_nonempty
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = y a / f a := ⟨_, rfl⟩
  have z0 : ∀ i, 0 ≤ μ * f i - y i := fun i => by
    have := ha i (Finset.mem_univ i)
    rw [← hμ, div_le_iff₀ (fp i)] at this
    linarith
  have za : μ * f a - y a = 0 := by rw [hμ, div_mul_cancel₀ _ (fp a).ne', sub_self]
  have μ0 : 0 < μ := by rw [hμ]; exact div_pos (yp a) (fp a)
  have sz : ∀ i, ∑ j, N i j * (μ * f j - y j) = μ * ∑ j, N i j * f j - ∑ j, N i j * y j := fun i => by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  have hz : ∀ i, ∑ j, N i j * (μ * f j - y j) ≤ 2 * (μ * f i - y i) := fun i => by
    rw [sz]
    have := mul_le_mul_of_nonneg_left (hf i) μ0.le
    linarith [hy i]
  have hb0 := FANRHO.zero_spread h0 hM.2 hE z0 hz za b
  have h1 := sz b
  rw [Finset.sum_eq_zero fun j _ => by rw [FANRHO.zero_spread h0 hM.2 hE z0 hz za j, mul_zero]] at h1
  have := mul_le_mul_of_nonneg_left (hf b) μ0.le
  linarith

end Last

end FUSSARM

/-! ### Lemma 11.38 -/

namespace FUSSARM

open FANTRUNC (ip)

section Ineq
open F1 F16 F74 VIII93U FANRHO
open FANPOLY (bit)
open FANRAD (lv_skip)
open FUSSRAY (ray wL)
open FUSSRED (Cop)
open FUSSNP (Z Z_eq Z_smul sy sy_apply syms mem_syms syms_sym cone_smul cone_ray lin_comb ray_vp one_cone rel_row pcM pc_eq row_sum sin_tu tu tp_time entM LinearOnFan rays vp tp LR_pos Good N_data IsAngleMatrix Par)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "VC" => (B →₀ ℝ) × (B →₀ ℝ)

variable {m : ℕ} {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B} (hM : IsIrreducible M) (hV : FUSSFAN.Mdl cs χ m vt) (hm : 1 ≤ m)
variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

include hM hV hω hm in
/-- **the inequality of a row**, for an invariant function that is subadditive and linear on the cones -/
theorem row_good {N : Matrix B B ℝ} (hN : IsAngleMatrix cs χ ((m : ℝ) * Real.pi / ((m : ℝ) * χ.order + 2)) (Real.pi / ((m : ℝ) * χ.order + 2)) ω N) {F : VC → ℝ}
    (G : Good (rays χ m) (FUSSFAN.Xi cs χ m vt) (syms cs χ m) F) (i : B) : ∑ j, N i j * F (ω j, 0) ≤ 2 * F (ω i, 0) := by
  classical
  have hL := LR_pos cs χ m
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (m : ℝ) * Real.pi / ((m : ℝ) * χ.order + 2) := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = Real.pi / ((m : ℝ) * χ.order + 2) := ⟨_, rfl⟩
  have hμφ : μ = m * φ := by rw [hμ, hφ]; ring
  have P0 : Par χ.order μ φ := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hμ]; positivity
    · rw [hφ]; positivity
    · rw [hμ, hφ]; field_simp
  rw [← hμ, ← hφ] at hN
  obtain ⟨y, hy⟩ : ∃ y : B → ℝ, y = fun j => F (ω j, 0) := ⟨_, rfl⟩
  have orb : ∀ (n : ℕ) (g : W) (j : B), F (Z ((n : ℝ) * φ) (ϱ g (ω j))) = y j := fun n g j => by
    have h1 : Z ((n : ℝ) * φ) (ϱ g (ω j)) = sy cs χ m n g (ω j, 0) := by
      rw [sy_apply, ← hφ]
      show _ = ROTCM.rotL B _ (ϱ g (ω j), ϱ g 0)
      rw [map_zero]; rfl
    rw [h1, G.inv _ ((mem_syms cs χ).2 ⟨n, g, rfl⟩), hy]
  have goal : ∑ j, N i j * y j ≤ 2 * y i := by
    obtain ⟨s, X, b, hi, hs, hs', C, hX⟩ := N_data hM hN i
    have hT := C.times hω hM hi hs hs'
    have R := rel_row cs χ hω P0 hM C hi hs hs'
    obtain ⟨c, hc, c1, c2⟩ := one_cone cs χ hM hV hm hω C hi hs
    have s0 := (P0.sin_mu (ord_two cs χ hω hM)).1
    have e1 : ∑ j, pcM cs χ μ φ ω s X b i j • Z (((s : ℝ) + 1) * μ + φ) (lv cs χ ω (s + 1, j)) =
        ∑ j with bit χ j = (s + 1) % 2, pcM cs χ μ φ ω s X b i j • Z (((s : ℝ) + 1) * μ + φ) (lv cs χ ω (s + 1, j)) := by
      symm
      refine Finset.sum_filter_of_ne fun j _ h => ?_
      by_contra h'
      have := bit_le χ j
      exact h (by rw [(pc_eq P0 hω hM C hi hs hs' j).1 (by omega), zero_smul])
    have e2 : ∑ j with bit χ j = (s + 1) % 2, pcM cs χ μ φ ω s X b i j * y j = ∑ j, pcM cs χ μ φ ω s X b i j * y j := by
      refine Finset.sum_filter_of_ne fun j _ h => ?_
      by_contra h'
      have := bit_le χ j
      exact h (by rw [(pc_eq P0 hω hM C hi hs hs' j).1 (by omega), zero_mul])
    have I := lin_comb G.pl hc ((Finset.univ.filter fun j => bit χ j = (s + 1) % 2).disjSum X)
      (Sum.elim (fun j => pcM cs χ μ φ ω s X b i j) fun x => Real.sin μ * b x / Real.sin (tu μ φ (s + 1) x))
      (Sum.elim (fun j => Z (((s : ℝ) + 1) * μ + φ) (lv cs χ ω (s + 1, j))) fun x => Z ((x.1 : ℝ) * μ) (lv cs χ ω x))
      (by
        intro x hx
        rcases Finset.mem_disjSum.1 hx with ⟨j, -, rfl⟩ | ⟨x, hx', rfl⟩
        · exact (pc_eq P0 hω hM C hi hs hs' j).2.1
        · exact div_nonneg (mul_nonneg s0.le (C.pos x hx').le) (sin_tu P0 (hT x hx').1 (hT x hx').2).1.le)
      (by
        intro x hx
        rcases Finset.mem_disjSum.1 hx with ⟨j, hj, rfl⟩ | ⟨x, hx', rfl⟩
        · have hj' := (Finset.mem_filter.1 hj).2
          have h1 := ray_vp cs χ hM hV hω (x := (s + 1, j)) hj' true
          rw [← hμ, ← hφ] at h1
          push_cast at h1
          rw [ite_eq_left rfl] at h1
          show Z (((s : ℝ) + 1) * μ + φ) (lv cs χ ω (s + 1, j)) ∈ _
          rw [h1, ← tp_time cs χ hs' (by omega) hj']
          exact cone_smul zero_le_two (cone_ray (c2 j))
        · have h1 := ray_vp cs χ hM hV hω (C.plc x hx') false
          rw [← hμ, ite_eq_right (by decide), add_zero] at h1
          show Z ((x.1 : ℝ) * μ) (lv cs χ ω x) ∈ _
          rw [h1]
          exact cone_smul zero_le_two (cone_ray (c1 x hx')))
    rw [Finset.sum_disjSum, Finset.sum_disjSum] at I
    simp only [Sum.elim_inl, Sum.elim_inr] at I
    rw [← e1, ← R] at I
    have v1 : ∀ j, F (Z (((s : ℝ) + 1) * μ + φ) (lv cs χ ω (s + 1, j))) = y j := fun j => by
      have := orb ((s + 1) * m + 1) (xw cs χ (s + 1)) j
      rw [← this]; congr 2; rw [hμφ]; push_cast; ring
    have v2 : ∀ x : ℕ × B, F (Z ((x.1 : ℝ) * μ) (lv cs χ ω x)) = y x.2 := fun x => by
      have := orb (x.1 * m) (xw cs χ x.1) x.2
      rw [← this]; congr 2; rw [hμφ]; push_cast; ring
    have v3 : F (Z ((s : ℝ) * μ + φ) (lv cs χ ω (s, i))) = y i := by
      have := orb (s * m + 1) (xw cs χ s) i
      rw [← this]; congr 2; rw [hμφ]; push_cast; ring
    have v4 : F (Z (((s : ℝ) + 2) * μ + φ) (lv cs χ ω (s + 2, i))) = y i := by
      have := orb ((s + 2) * m + 1) (xw cs χ (s + 2)) i
      rw [← this]; congr 2; rw [hμφ]; push_cast; ring
    simp only [v1, v2] at I
    rw [e2, ← row_sum P0 hω hM C hi hs hs' y] at I
    have I2 := G.sub (Z ((s : ℝ) * μ + φ) (lv cs χ ω (s, i))) (Z (((s : ℝ) + 2) * μ + φ) (lv cs χ ω (s + 2, i)))
    rw [I, v3, v4] at I2
    have E : ∑ j, N i j * y j = ∑ j, entM cs χ μ φ ω (s + 1) X b i j * y j := Finset.sum_congr rfl fun j _ => by rw [hX j]
    rw [E]; linarith
  rw [hy] at goal; exact goal

theorem proof_L1138 : L1138 := by
  intro B W _ _ M _ _ cs hM χ m hm Φ hΦ f hf hc hW hz N hN i
  obtain ⟨vt, hV, rfl⟩ := hΦ
  have hω := om_wt cs
  have hm1 : 1 ≤ m := by omega
  have hF : IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (rays χ m) (FUSSFAN.Xi cs χ m vt) := (FUSSNP.xi_fuss hM hV hm).1.1
  have rot : ∀ (n : ℕ) z, f (ROTCM.rotL B ((n : ℝ) * (Real.pi / ((m : ℝ) * χ.order + 2))) z) = f z := fun n => by
    induction n with
    | zero => intro z; rw [Nat.cast_zero, zero_mul, ROTCM.rotL_apply, Real.cos_zero, Real.sin_zero, one_smul, one_smul, zero_smul, zero_smul, sub_zero, zero_add]
    | succ n ih =>
      intro z
      have h1 := hz (ROTCM.rotL B ((n : ℝ) * (Real.pi / ((m : ℝ) * χ.order + 2))) z)
      unfold zp ph at h1
      rw [← ROTCM.rotL_add, ih, Int.cast_one, one_mul] at h1
      rw [← h1]; congr 2; push_cast; ring_nf
  have G : Good (rays χ m) (FUSSFAN.Xi cs χ m vt) (syms cs χ m) f := by
    refine ⟨hf, FUSSNP.subadd_of_convex hF hf hc, fun g hg z => ?_⟩
    obtain ⟨n, w, rfl⟩ := (mem_syms cs χ).1 hg
    rw [sy_apply, rot]; exact hW w z
  have two : ∀ z, f ((2 : ℝ) • z) = 2 * f z := fun z => by
    obtain ⟨c, hcΦ, h1⟩ := hF.2.2.2.2 z trivial
    obtain ⟨L, hL⟩ := hf c hcΦ
    rw [hL _ (cone_smul zero_le_two h1), hL _ h1, map_smul, smul_eq_mul]
  have e : ∀ j, f (om M j, 0) = 2 * f (TWM.fundW M j, 0) := fun j => by
    rw [← two]; unfold om; congr 1; exact Prod.ext rfl (smul_zero _).symm
  refine ⟨?_, ?_⟩
  · have h0 := two 0
    rw [smul_zero] at h0
    have h1 := G.sub (TWM.fundW M i, 0) (-(TWM.fundW M i, 0))
    have h2 : f (-(TWM.fundW M i, 0)) = f (TWM.fundW M i, 0) := G.inv _ (syms_sym cs χ hM hV hm1).neg _
    rw [add_neg_cancel, h2] at h1
    linarith
  · have h1 := row_good cs χ hM hV hm1 hω ((nm_iff cs χ hM hm1).1 hN) G i
    simp only [e] at h1
    have h2 : ∑ j, N i j * (2 * f (TWM.fundW M j, 0)) = 2 * ∑ j, N i j * f (TWM.fundW M j, 0) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2] at h1; linarith

end Ineq

/-! ### The type `A_3` -/

theorem proof_ONLYA3 : ONLYA3 := by
  intro B W _ _ M _ _ cs hM χ hc
  obtain ⟨-, -, h3, -, h5⟩ := proof_L1140 B W M cs hM χ hc
  constructor
  · intro h4
    have hB : ∀ b, ¬ BigN M b := fun b hb => by
      obtain ⟨⟨r, e, A, he⟩, h⟩ := h3 b hb
      have := (h r e A he).1
      have := A.one
      omega
    obtain ⟨a1, a2, e, a3, a4⟩ := h5 hB
    have hn : Fintype.card B = 3 := by omega
    rw [hn] at a3 a4
    have ne : ∀ k l, 1 ≤ k → k ≤ 3 → 1 ≤ l → l ≤ 3 → k ≠ l → e k ≠ e l := fun k l k1 k2 l1 l2 hkl h =>
      hkl ((a3 (e l)).unique ⟨k1, k2, h⟩ ⟨l1, l2, rfl⟩)
    refine ⟨e 1, e 2, e 3, ne 1 2 (by omega) (by omega) (by omega) (by omega) (by omega), ne 2 3 (by omega) (by omega) (by omega) (by omega) (by omega),
      ne 1 3 (by omega) (by omega) (by omega) (by omega) (by omega), fun i => ?_, a1 _ _ ((a4 1 2 (by omega) (by omega) (by omega) (by omega)).2 (Or.inl rfl)),
      a1 _ _ ((a4 2 3 (by omega) (by omega) (by omega) (by omega)).2 (Or.inl rfl)), ?_⟩
    · obtain ⟨k, ⟨k1, k2, k3⟩, -⟩ := a3 i
      rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
      · exact Or.inl k3.symm
      · exact Or.inr (Or.inl k3.symm)
      · exact Or.inr (Or.inr k3.symm)
    · by_contra h
      have := (a4 1 3 (by omega) (by omega) (by omega) (by omega)).1 ⟨ne 1 3 (by omega) (by omega) (by omega) (by omega) (by omega), h⟩
      omega
  · rintro ⟨a, b, c, hab, hbc, hac, all, l1, l2, l3⟩
    have un : (Finset.univ : Finset B) = {a, b, c} := by
      ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]; exact all i
    have cd : Fintype.card B = 3 := by
      rw [← Finset.card_univ, un, Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
    have g1 : Gam M a b = 1 := by rw [Gam_eq]; exact gm_three l1
    have g2 : Gam M b c = 1 := by rw [Gam_eq]; exact gm_three l2
    have g3 : Gam M a c = 0 := by
      rw [Gam_eq]; by_contra h; exact (edge_gm h).2 l3
    have sy : ∀ i j, Gam M i j = Gam M j i := fun i j => by rw [Gam_eq, Gam_eq, FANRAD.Gm_symm]
    have dg : ∀ i, Gam M i i = 0 := fun i => by unfold Gam; rw [ite_eq_left rfl]
    have sm : ∀ i, ∑ j, Gam M i j ^ 2 = Gam M i a ^ 2 + (Gam M i b ^ 2 + Gam M i c ^ 2) := fun i => by
      rw [un, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]
    have hB : ∀ i, ¬ BigN M i := fun i hi => by
      unfold BigN at hi
      rw [sm] at hi
      rcases all i with rfl | rfl | rfl
      · rw [dg, g1, g3] at hi; norm_num at hi
      · rw [dg, g2, sy, g1] at hi; norm_num at hi
      · rw [dg, sy _ a, sy _ b, g2, g3] at hi; norm_num at hi
    have := (h5 hB).2.1
    omega

theorem unitProof_FUSSARM : UNIT_FUSSARM :=
  ⟨proof_ANGLES, proof_WAVE, proof_L1136, proof_L1137, proof_NMAT, proof_L1138, proof_L1139, proof_L1140, proof_L1141, proof_L1142, proof_L1143, proof_P1144, proof_ALLZERO, proof_ONLYA3⟩

end FUSSARM
