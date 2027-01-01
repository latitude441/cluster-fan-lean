/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanrad
public import Library.Steps.Moorders

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.all false

namespace SEC9X

open F1 F16 F74 FANCHAR Polynomial
open FANPLACE (Pl dd ll ip Gm Fam)
open FANPOLY (LinearOnCones)

section Defs
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- The angle `θ = π/(h + 2)`. -/
noncomputable def th (χ : Bicolouring cs) : ℝ := Real.pi / ((χ.order : ℝ) + 2)
/-- The angle `ψ = π/h`. -/
noncomputable def ps (χ : Bicolouring cs) : ℝ := Real.pi / (χ.order : ℝ)
/-- The number `τ_x = t + 1 - t_x`. -/
def tau (t : ℤ) (x : ℤ × B) : ℤ := t + 1 - x.1
/-- `exp(ia) v` in `V ⊕ iV`, for `v ∈ V`. -/
noncomputable def ez (a : ℝ) (v : B →₀ ℝ) : (B →₀ ℝ) × (B →₀ ℝ) := (Real.cos a • v, Real.sin a • v)

/-- `X` with the numbers `b_x` is the set of Lemma 9.8 (1) for the node `i` and the time `t`: the elements of `X` are places at times in `[t - h, t + 1]` that are lifts of different and pairwise compatible
labels (`Fam`), all `b_x` are positive, and `u - u' = Σ b_x l_x` for `u = l_(t-1,i)`, `u' = l_(t+1,i)`. -/
def Carr (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (t : ℤ) (i : B) (X : Finset (ℤ × B)) (b : ℤ × B → ℝ) : Prop :=
  Fam χ ω (t - χ.order) X ∧ (∀ x ∈ X, 0 < b x) ∧ ll χ ω (t - 1, i) - ll χ ω (t + 1, i) = ∑ x ∈ X, b x • ll χ ω x

/-- The number `p_ij = c Γ_ij - s Σ b_x cot(τ_x θ) ⟨d_(t,j), l_x⟩`. -/
noncomputable def pij (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (t : ℤ) (X : Finset (ℤ × B)) (b : ℤ × B → ℝ) (i j : B) : ℝ :=
  Real.cos (th χ) * Gm M i j - Real.sin (th χ) * ∑ x ∈ X, b x * Real.cot ((tau t x : ℝ) * th χ) * ip M (dd χ (t, j)) (ll χ ω x)

/-- The number `r_x = s b_x / sin(τ_x θ)`. -/
noncomputable def rx (χ : Bicolouring cs) (t : ℤ) (b : ℤ × B → ℝ) (x : ℤ × B) : ℝ := Real.sin (th χ) * b x / Real.sin ((tau t x : ℝ) * th χ)

open Classical in
/-- `N` is the matrix `(N_ij)` of Section 9.4: `N_ij = p_ij + Σ r_x`, with `p_ij = 0` for `j ∉ I_t` and the sum over the places `x = (t_x, j)` in `X_i`; for each node `i` and each `t` with `i ∈ I_(t-1)`. -/
def IsN (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (N : Matrix B B ℝ) : Prop :=
  ∀ (i : B) (t : ℤ), Pl χ (t - 1, i) → ∀ X b, Carr χ ω t i X b → ∀ j, N i j = (if Pl χ (t, j) then pij χ ω t X b i j else 0) + ∑ x ∈ X with x.2 = j, rx χ t b x

/-- `ρ` is a positive eigenvector of `Γ`: `Σ_j Γ_ij ρ_j = 2 cos(π/h) ρ_i`. -/
def IsEig (χ : Bicolouring cs) (v : B → ℝ) : Prop := (∀ i, 0 < v i) ∧ ∀ i, ∑ j, Gm M i j * v j = 2 * Real.cos (ps χ) * v i

end Defs

open Classical in
/-- **Lemma 9.8.** `t` is an integer, `i ∈ I_(t-1)`, `u = l_(t-1,i)`, `u' = l_(t+1,i)`. (1) There are exactly one set `X` and exactly one family `b_x > 0`, `x ∈ X`, as in `Carr`. (2) `2 ≤ τ_x ≤ h` for `x ∈ X`; there
is an involution `x ↦ x'` of `X` with `τ_x' = h + 2 - τ_x` and `b_x' = b_x`; if `a ∈ X` has the latest time in `X`, then `b_a = -⟨d_(t+1,i), d_a⟩`. (3) For `j ∈ I_t`: `p_ij ≥ Γ_ij/(2c)`, and `p_ij = c Γ_ij` if
`τ_x = (h + 2)/2` for all `x ∈ X`; `r_x > 0`; and `ζ⁻¹ u + ζ u' = Σ_(j ∈ I_t) p_ij l_(t,j) + Σ_(x ∈ X) r_x ζ^(-τ_x) l_x`.

Source. Lemmas 4.2 and 4.3 of "Convex polytopes and cluster stability spaces from doubled cluster fans", the case `m = 1`.

Hand proof. Here `theta = pi/(h+2)` and `tau_x = t+1-t_x`, which is `k_x + 1`. The two rays are divided by `zeta^(t+1)`. The canonical decomposition of `(1 - gamma) d_(t-1,i)` gives the places `x` and the
coefficients `b_x`; they are unique, and `x -> x'` permutes them, as for `m >= 2`. The coefficient at the latest place `a` is `b_a = <z, l_a>`, `z = (1 - gamma) d_(t-1,i)`, because all other places have
the product zero with `l_a`; the antisymmetry of the products turns it into minus the product of two roots. The equation in `V` and the same equation one step later are the real and imaginary parts of
the relation between the rays; the coefficients are `b_x sin(theta)/sin(theta_x)`. The entry `p_ij` is a sum of `b_x g_x sin(theta_x - theta)/sin(theta_x)`, and each quotient is at least
`1/(2 cos theta)`; since `sum b_x g_x = Gamma_ij`, we get `p_ij >= Gamma_ij/(2 cos theta)`.

Fidelity. `m = 1` only. The time variable is `tau`, and the lower bound is explicit where the paper says that the entry is positive at an edge. -/
def L98 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ (t : ℤ) (i : B), Pl χ (t - 1, i) →
      (∃ X b, Carr χ ω t i X b ∧ ∀ X' b', Carr χ ω t i X' b' → X' = X ∧ ∀ x ∈ X, b' x = b x) ∧
      ∀ X b, Carr χ ω t i X b →
        ((∀ x ∈ X, 2 ≤ tau t x ∧ tau t x ≤ χ.order) ∧
          (∃ m : ℤ × B → ℤ × B, ∀ x ∈ X, m x ∈ X ∧ m (m x) = x ∧ tau t (m x) = χ.order + 2 - tau t x ∧ b (m x) = b x) ∧
          ∀ a ∈ X, (∀ x ∈ X, x.1 ≤ a.1) → b a = -ip M (dd χ (t + 1, i)) (dd χ a)) ∧
        (∀ j, Pl χ (t, j) → Gm M i j / (2 * Real.cos (th χ)) ≤ pij χ ω t X b i j ∧
          ((∀ x ∈ X, 2 * tau t x = χ.order + 2) → pij χ ω t X b i j = Real.cos (th χ) * Gm M i j)) ∧
        (∀ x ∈ X, 0 < rx χ t b x) ∧
        ez (-th χ) (ll χ ω (t - 1, i)) + ez (th χ) (ll χ ω (t + 1, i)) =
          ∑ j with Pl χ (t, j), pij χ ω t X b i j • ez 0 (ll χ ω (t, j)) + ∑ x ∈ X, rx χ t b x • ez (-((tau t x : ℝ) * th χ)) (ll χ ω x)

/-- **The matrix `N` (text before Lemma 9.9).** There is exactly one matrix `N` as in `IsN`: its numbers do not depend on `t`. The numbers `τ_x` do not depend on `t`: if `X`, `b` are the data of Lemma 9.8 (1) for `i` and `t`,
and `X'`, `b'` are the data for `i` and `t'`, then `X'` is `X` with all times moved by `t' - t`, and the moved place `x'` of `x ∈ X` has `b'_x' = b_x` and `τ_x' = τ_x` (for `t'`, `t`). For the matrix `N`: `N_ij ≥ 0`; `N_ij ≥ Γ_ij/(2c)`; and `N_ij ≥ c Γ_ij` if `τ_x = (h + 2)/2` for all `x ∈ X_i`. -/
def NMAT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → (∃! N : Matrix B B ℝ, IsN χ ω N) ∧
      (∀ (i : B) (t t' : ℤ), Pl χ (t - 1, i) → Pl χ (t' - 1, i) → ∀ X b, Carr χ ω t i X b → ∀ X' b', Carr χ ω t' i X' b' →
        X' = X.image (fun x => (x.1 + (t' - t), x.2)) ∧ ∀ x ∈ X, b' (x.1 + (t' - t), x.2) = b x ∧ tau t' (x.1 + (t' - t), x.2) = tau t x) ∧
      ∀ N : Matrix B B ℝ, IsN χ ω N → (∀ i j, 0 ≤ N i j ∧ Gm M i j / (2 * Real.cos (th χ)) ≤ N i j) ∧
      ∀ (i : B) (t : ℤ), Pl χ (t - 1, i) → ∀ X b, Carr χ ω t i X b → (∀ x ∈ X, 2 * tau t x = χ.order + 2) → ∀ j, Real.cos (th χ) * Gm M i j ≤ N i j

/-- **Lemma 9.9.** `f` is a convex function on `V ⊕ iV` that is linear on each cone of the doubled cluster fan and invariant under `W` and under `z ↦ ζ z`; `f_i = f(ω_i)`. Then `f_i ≥ 0` and `Σ_j N_ij f_j ≤ 2 f_i`.
(The printed weight `ω_i` is one half of the vector `ω i` of the library.)

Source. Lemma 4.4 of "Convex polytopes and cluster stability spaces from doubled cluster fans", the case `m = 1`.

Hand proof. `f` is convex and positively homogeneous, so it is subadditive. A power of `zeta` is `-1`, so `f(-z) = f(z)` and `2 f(z) >= f(0) = 0`. By the invariance `f(zeta^k l_x)` is the number `f_j` of the node `j` of the place
`x`. All vectors on the right side of the relation of `SEC9X.L98` lie in one cone of the fan and have nonnegative coefficients, so `f` has the value `sum_j N_ij f_j` there. The left side is a sum of two vectors with
the value `f_i` each, so its value is at most `2 f_i`.

Fidelity. `m = 1` only. The invariance of `f` is a hypothesis, as in the paper. The library weight is twice the printed one, so `f_i` is the value at one half of the library weight. -/
def L99 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → ∀ N : Matrix B B ℝ, IsN χ ω N →
      ∀ f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ, ConvexOn ℝ Set.univ f → LinearOnCones cs χ ω k f →
        (∀ (w : W) z, f (F16.CoxeterSystem.geometricRepresentation cs w z.1, F16.CoxeterSystem.geometricRepresentation cs w z.2) = f z) → (∀ z, f (ROTCM.rotL B (th χ) z) = f z) →
        ∀ i, 0 ≤ f ((1 / 2 : ℝ) • ω i, 0) ∧ ∑ j, N i j * f ((1 / 2 : ℝ) • ω j, 0) ≤ 2 * f ((1 / 2 : ℝ) • ω i, 0)

/-- **Lemma 9.10.** `(ρ_i)` is a positive eigenvector of `Γ` (one exists), `λ = 2 - 2cc' - 2ss'`. (1) `Σ_j N_ij ρ_j ≥ (2 - λ) ρ_i`, with equality if `τ_x = (h + 2)/2` for all `x ∈ X_i`. (2) If `h` is even and
`ρ_j ≤ ρ_i` for all `j` with `α_j ∈ W α_i`, then `τ_x = (h + 2)/2` for all `x ∈ X_i`.

Source. Lemma 4.5, parts (1) and (3), of "Convex polytopes and cluster stability spaces from doubled cluster fans", the case `m = 1`.

Hand proof. The diagram is connected with nonnegative weights, so there is a positive eigenvector `v` with the eigenvalue `2 cos(psi)`, `psi = pi/h`. Let `M` be the real linear map to the plane with
`M(l_x) = v_x exp(i psi t_x)` up to a constant factor. Apply it to the relation of `SEC9X.L98`. This gives `sum_j N_ij v_j = (2 - lambda) v_i + (a sum over X of nonnegative terms)`; the term of `x` is zero if `tau_x = (h+2)/2`.
For the last clause compare `|M|` at the root `d = d_(t+1,i)` and at its image `d + b_a d_a` under the reflection in the root of the latest place `a`. As `v_i` is largest in its class, the second number is not larger; so
the angle between `M(d)` and `M(d_a)` is more than `pi/2`, and `tau_a >= (h+2)/2` since `h` is even. The involution `tau -> h + 2 - tau` gives equality for all places.

Fidelity. `m = 1` only. The printed part (1) is an exact formula; here it is the inequality, with equality if all `tau_x = (h+2)/2`. Part (2) of the printed lemma, the lower bound for the gain, is not in this
statement. The existence of the eigenvector is part of the statement. `tau_x = k_x + 1` in the notation of the paper. -/
def L910 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    (∃ v : B → ℝ, IsEig χ v) ∧ ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ N : Matrix B B ℝ, IsN χ ω N → ∀ v : B → ℝ, IsEig χ v → ∀ lam : ℝ,
      lam = 2 - 2 * Real.cos (th χ) * Real.cos (ps χ) - 2 * Real.sin (th χ) * Real.sin (ps χ) → ∀ i : B,
        ((2 - lam) * v i ≤ ∑ j, N i j * v j) ∧
        ∀ t : ℤ, Pl χ (t - 1, i) → ∀ X b, Carr χ ω t i X b →
          ((∀ x ∈ X, 2 * tau t x = χ.order + 2) → ∑ j, N i j * v j = (2 - lam) * v i) ∧
          (Even χ.order → (∀ j, (∃ w : W, F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot i) = simpleRoot j) → v j ≤ v i) → ∀ x ∈ X, 2 * tau t x = χ.order + 2)

/-- An arm of length `m ≥ 1`: different nodes `e_1, …, e_(m+1)` such that for `1 ≤ k ≤ m` the edge `{e_k, e_(k+1)}` has the label 3 and `e_k` has no neighbours except `e_(k+1)` and, for `k ≥ 2`, `e_(k-1)`. -/
def IsArm {B : Type} (M : CoxeterMatrix B) (e : ℕ → B) (m : ℕ) : Prop :=
  1 ≤ m ∧ (∀ k l, 1 ≤ k → k ≤ m + 1 → 1 ≤ l → l ≤ m + 1 → e k = e l → k = l) ∧
    ∀ k, 1 ≤ k → k ≤ m → M (e k) (e (k + 1)) = 3 ∧ ∀ j, j ≠ e k → M (e k) j ≠ 2 → j = e (k + 1) ∨ (2 ≤ k ∧ j = e (k - 1))

/-- **Lemma 9.11.** `e_1, …, e_(m+1)` is an arm, `1 ≤ k ≤ m`, `2k ≤ h`, `T_k = sin(kθ)/sin θ`, and `i*` is the node with `w_0 α_i = -α_(i*)`. For all real numbers `y_j`:
`T_(k+1) Σ_j N_(e_k j) y_j = T_k y_(e_(k+1)) + T_(k+2) y_(e_(k-1)) + y_(e_1) + y_(e_1*)`, where the term with `e_0` is `0` for `k = 1`.

Source. Lemma 4.7, part (2), of "Convex polytopes and cluster stability spaces from doubled cluster fans", the case `m = 1`.

Hand proof. The wave relation on the arm gives `l_(t-1,e_k) - l_(t+1,e_k) = l_x + l_(x')` with the places `x = (t-k, e_1)` and `x' = (t+k-h, e_1*)`. They are equal, or different and compatible, so they are the places of
`X` by the uniqueness in `SEC9X.L98`. For both, `sin(tau_x theta) = sin((k+1) theta)`. So the terms of `X` contribute `(y_(e_1) + y_(e_1*))/T_(k+1)` with `T_k = sin(k theta)/sin(theta)`. The numbers `p` of the row are
`T_k/T_(k+1)` at `e_(k+1)`, `T_(k+2)/T_(k+1)` at `e_(k-1)`, and 0 at the other nodes. Multiply by `T_(k+1)`.

Fidelity. `m = 1` only. Here `phi = theta`, so the printed `T_k = sin(k theta + phi)` is `sin(theta)` times the number `T_(k+1)` of this statement. Parts (1) and (3) of the printed lemma are not in this statement. -/
def L911 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ N : Matrix B B ℝ, IsN χ ω N →
      ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) →
      ∀ T : ℕ → ℝ, (∀ k, T k = Real.sin ((k : ℝ) * th χ) / Real.sin (th χ)) →
      ∀ (e : ℕ → B) (m : ℕ), IsArm M e m → ∀ k, 1 ≤ k → k ≤ m → 2 * k ≤ χ.order → ∀ y : B → ℝ,
        T (k + 1) * ∑ j, N (e k) j * y j = T k * y (e (k + 1)) + (if 2 ≤ k then T (k + 2) * y (e (k - 1)) else 0) + y (e 1) + y (st (e 1))

/-- **Corollary 9.14.** `s` and `y` are places with `⟨d_y, l_s⟩ = 1` and `0 ≤ g ≤ h - 2`, `g = t_y - t_s`. Then each of `[g+1]_m` and `[g+3]_m` divides `P_(C,D)` for some clusters `C` and `D`.
(`[k]_m` is the Chebyshev polynomial `S_(k-1)`.)

Source. Corollary 12.5 of "Cluster parking functions and the doubled cluster fan".

Hand proof. The pair lemma (Lemma 12.4 of the paper) says: if two places have the product `-1` and the time difference `q` in its range, then each of `[q+1]_m` and `[h-q+1]_m`
divides `P_(C,D)` for some clusters `C`, `D`.
For `[g+3]_m`: let `x` be the place two steps before `s`. Then `<d_x, l_y> = -<d_y, l_s> = -1` and `t_y - t_x = g+2`. The first claim for `(x, y)` gives the number `[g+3]_m`.
For `[g+1]_m`: let `s[1]` be the lift of `s` that is `h` steps later up to the sign of the vector, so `<d_y, l_(s[1])> = -1` and `t_(s[1]) - t_y = h - g`. The second claim for `(y, s[1])` gives the number `[g+1]_m`.

Fidelity. As printed. `[k]_m` is written as the Chebyshev polynomial `S` with the index `k-1`; "divides `P_(C,D)` for some clusters" is a named predicate. -/
def C914 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ (s y : ℤ × B) (g : ℤ), Pl χ s → Pl χ y → ip M (dd χ y) (ll χ ω s) = 1 → g = y.1 - s.1 → 0 ≤ g → g ≤ χ.order - 2 →
      MOORDERS.DividesSome χ (Chebyshev.S ℝ ((g + 1) - 1)) ∧ MOORDERS.DividesSome χ (Chebyshev.S ℝ ((g + 3) - 1))

section Lat
variable {B : Type} [Fintype B] [DecidableEq B]

/-- The nodes that are joined to `p` by a path in the diagram without the edge `{p, q}`. -/
def side (M : CoxeterMatrix B) (p q : B) : Set B := {i | ((coxeterGraph M).deleteEdges {s(p, q)}).Reachable p i}

/-- The number `r` and the part `N` of the diagram (the other part is `N' = Nᶜ`). Either there is an edge `{p, q}` of an order larger than 3 with `p ∈ N`, `q ∉ N`; then `r = Γ_pq²`, both parts are connected, and
`{p, q}` is the only edge between them. Or there is no such edge; then `r = 2`, `N` is the set of all nodes. -/
def IsParts (M : CoxeterMatrix B) (r : ℕ) (N : Set B) : Prop :=
  (∃ p q, p ∈ N ∧ q ∉ N ∧ 3 < M p q ∧ Gm M p q ^ 2 = r ∧ ((coxeterGraph M).induce N).Connected ∧ ((coxeterGraph M).induce Nᶜ).Connected ∧
    ∀ i ∈ N, ∀ j ∉ N, M i j ≠ 2 → i = p ∧ j = q) ∨ ((∀ i j, M i j ≤ 3) ∧ r = 2 ∧ N = Set.univ)

open Classical in
/-- The lattice `Q = ⊕_(i ∈ N) ℤ α_i ⊕ ⊕_(i ∉ N) ℤ √r α_i`. The lattice `Q'` is `Qlat r Nᶜ`. -/
noncomputable def Qlat (r : ℕ) (N : Set B) : Submodule ℤ (B →₀ ℝ) := Submodule.span ℤ (Set.range fun i => (if i ∈ N then (1 : ℝ) else √r) • (simpleRoot i : B →₀ ℝ))

end Lat

/-- **Two lattices (text before Lemma 9.15).** `W` is crystallographic (each edge has the order 3, 4 or 6). (a) The diagram has at most one edge of an order larger than 3. (b) If `{p, q}` is such an edge, then without
this edge the diagram has the two connected parts `N` (with `p`) and `N'` (with `q`), and `r = Γ_pq²` is 2 or 3. (c) For each choice of `r` and `N` as in `IsParts`: `r` is 2 or 3; `Γ_ij ∈ {0, 1}` for two nodes in the same part
and `Γ_ij ∈ {0, √r}` for nodes in different parts; `Q` is the direct sum, that is, `v ∈ Q` if and only if the coordinates of `v` are integers (for `i ∈ N`) and integer multiples of `√r` (for `i ∉ N`); `W` keeps `Q` and `Q'`;
`√r Q ⊂ Q'` and `√r Q' ⊂ Q`; and for `v ∈ Q` the product `⟨v, α_i⟩` is an integer for `i ∈ N` and an integer multiple of `√r` for `i ∉ N`. -/
def LATT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → P6V.IsCryst M →
    (∀ p q p' q' : B, 3 < M p q → 3 < M p' q' → s(p, q) = s(p', q')) ∧
    (∀ p q : B, 3 < M p q → side M q p = (side M p q)ᶜ ∧ ∃ r : ℕ, (r = 2 ∨ r = 3) ∧ IsParts M r (side M p q)) ∧
    (∃ r N, IsParts M r N) ∧
    ∀ (r : ℕ) (N : Set B), IsParts M r N → (r = 2 ∨ r = 3) ∧
      (∀ i j, i ≠ j → ((i ∈ N ↔ j ∈ N) → Gm M i j = 0 ∨ Gm M i j = 1) ∧ (¬(i ∈ N ↔ j ∈ N) → Gm M i j = 0 ∨ Gm M i j = √r)) ∧
      (∀ v, v ∈ Qlat r N ↔ (∀ i ∈ N, ∃ m : ℤ, v i = m) ∧ ∀ i ∉ N, ∃ m : ℤ, v i = m * √r) ∧
      (∀ w : W, (∀ v ∈ Qlat r N, F16.CoxeterSystem.geometricRepresentation cs w v ∈ Qlat r N) ∧ ∀ v ∈ Qlat r Nᶜ, F16.CoxeterSystem.geometricRepresentation cs w v ∈ Qlat r Nᶜ) ∧
      ((∀ v ∈ Qlat r N, √r • v ∈ Qlat r Nᶜ) ∧ ∀ v ∈ Qlat r Nᶜ, √r • v ∈ Qlat r N) ∧
      ∀ v ∈ Qlat r N, (∀ i ∈ N, ∃ m : ℤ, ip M v (simpleRoot i) = m) ∧ ∀ i ∉ N, ∃ m : ℤ, ip M v (simpleRoot i) = m * √r

/-- **Lemma 9.15.** `W` is crystallographic, `N` contains an edge `{e₀, e₁}` of the order 3, and `R` is the set of the roots `w α_i`, `w ∈ W`, `i ∈ N`. (1) For `β ∈ R` the coordinates `β_i`, `i ∈ N`, are integers, and at least one of
them is not 0. (2) There are a node `e ∈ N` and a root `ϑ ∈ R` with `β_e ∈ {0, 1}` for each positive root `β ∈ R`, `β ≠ ϑ`.

Source. Lemma 12.6 of "Cluster parking functions and the doubled cluster fan".

Hand proof. Let `Q` be the lattice of the vectors whose coordinate at `i` is an integer for `i` in `N` and an integer multiple of `sqrt(r)` for the other `i`. The group keeps `Q`, and `r` is 2 or 3.
(1) A root `beta` of `R` is in `Q`, so its coordinates in `N` are integers. Suppose that there is a root of `R` whose coordinates in `N` are all zero. Up to the sign its other coordinates are not negative. Take such a root `y` with the least sum of coordinates. As `2 = <y, y>` is the sum of `y_i <alpha_i, y>`, there is a node
`i`, outside `N`, with `y_i > 0` and `<alpha_i, y> > 0`. The reflection of `alpha_i` changes only the coordinate at `i` and makes it smaller. So it gives a root of `R` whose coordinates in `N` are zero and whose sum of coordinates is smaller. By the choice of `y` this root is negative. So all coordinates of `y` except the
one at `i` are zero, and `y = alpha_i`, because `<y, y> = 2`. Then the lattice `Q` and the lattice of the dual roots say that `1/sqrt(r)` and `sqrt(r)` are integers. This is false for `r = 2` and `r = 3`. (The paper has another argument: it divides the root by `sqrt(r)` and uses that the square of an integral vector is even.)
(2) Let `theta` be a root in the orbit of `alpha_(e_0)` with the largest sum of coordinates; then `<theta, alpha_i> >= 0` for all `i`. As `e_0` and `e_1` are joined by an edge of order 3, there is a root `beta` in `R` with
`<beta, theta> = 1`. In `1 = sum_i beta_i <alpha_i, theta>` the terms with `i` outside `N` are integer multiples of `r >= 2`. So some node `e` of `N` has `<alpha_e, theta> <> 0`, and then `<alpha_e, theta> >= 1`. Let now `beta <> theta` be a
positive root of `R`. Then `<beta, theta>` is an integer smaller than 2, and all terms of the sum are nonnegative, so `0 <= beta_e <= beta_e <alpha_e, theta> <= 1`.

Fidelity. The same statement. The choice of `r` and `N` is written as a predicate with its two cases (an edge of order larger than 3, or none). -/
def L915 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → P6V.IsCryst M →
    ∀ (r : ℕ) (N : Set B), IsParts M r N → ∀ e₀ ∈ N, ∀ e₁ ∈ N, M e₀ e₁ = 3 →
      ∀ R : Set (B →₀ ℝ), R = {x | ∃ w : W, ∃ i ∈ N, x = F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot i)} →
        (∀ β ∈ R, (∀ i ∈ N, ∃ m : ℤ, β i = m) ∧ ∃ i ∈ N, β i ≠ 0) ∧
        ∃ e ∈ N, ∃ ϑ ∈ R, ∀ β ∈ R, (∀ i, 0 ≤ β i) → β ≠ ϑ → β e = 0 ∨ β e = 1

/-- **Lemma 9.16.** `W` is crystallographic with an edge of the order 3, and `3 ≤ k ≤ h - 1`. There are places `s` and `y` with `t_y - t_s ∈ {k - 1, k - 3}` and `⟨d_y, l_s⟩ = 1`.

Source. Lemma 12.7 of "Cluster parking functions and the doubled cluster fan".

Hand proof. Take the part `N` with the edge of order 3 and the node `e` of `SEC9X.L915` (2). Choose a place `a = (t, e)` and put `f(y) = <d_y, l_a>`. For the places `y` with a node in `N` in the frame that starts at `t`, `f(y)` is the coordinate
at `e` of a positive root of `R`; so it is 0 or 1 with at most one exception. If the lemma is false, then `f` is zero at all these places at the times `t+k-1` and `t+k-3`, except at most one place.
Case 1: `f(z) <> 0` for some such place `z` at the time `t+k-2`. The node of `z` has a neighbour in `N` by an edge of order 3. Let `y` and `y^-` be the places of this neighbour at the times `t+k-1` and `t+k-3`. Then
`f(y) + f(y^-) >= f(z) > 0`. So one of the two numbers is the exception, it is at least 2, and the other one is 0. But `f(y) - f(y^-) = <d_y, d_a>`, so `|<d_y, d_a>| >= 2` and `d_y = d_a` or `d_y = -d_a`. This is impossible for
these times.
Case 2: `f = 0` at all these places at the time `t+k-2`. Up to signs, the values of `f` at the times `t+k-1, t+k-2` and at the times `t+k-2, t+k-3` are the coordinates in `N` of the root `d_a` in two frames. By
`SEC9X.L915` (1) each of the two families has a nonzero member. So `f` is not zero at both times `t+k-1` and `t+k-3`, at two different places. This contradicts the first paragraph.

Fidelity. The same statement; `k` is an integer with `3 <= k <= h-1`. -/
def L916 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → P6V.IsCryst M → (∃ i j, M i j = 3) → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ k : ℤ, 3 ≤ k → k ≤ χ.order - 1 →
      ∃ s y : ℤ × B, Pl χ s ∧ Pl χ y ∧ (y.1 - s.1 = k - 1 ∨ y.1 - s.1 = k - 3) ∧ ip M (dd χ y) (ll χ ω s) = 1

/-- Lemmas 9.8 to 9.11 with the matrix `N`, Corollary 9.14, the two lattices, Lemmas 9.15 and 9.16. -/
def UNIT_SEC9X : Prop := L98 ∧ NMAT ∧ L99 ∧ L910 ∧ L911 ∧ C914 ∧ LATT ∧ L915 ∧ L916

end SEC9X

namespace SEC9X

open F1 F16 F74 FANCHAR FANRHO VIII93U
open FANPLACE (Pl dd ll ip Gm Fam Fs)
open FANPOLY (LinearOnCones bit)

section Br
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

theorem rm (a b : W) (v : B →₀ ℝ) : ϱ (a * b) v = ϱ a (ϱ b v) := F16.Glue.geometricRepresentation_mul_apply cs a b v

theorem Fs_nat (q : ℕ) : Fs χ (q : ℤ) = χ.prod false * xw cs χ q := by
  induction q with
  | zero => rw [Nat.cast_zero, FANPLACE.Fs_zero]; exact (F44.Bridge.prod_mul_self cs χ false).symm
  | succ q ih =>
    rw [Nat.cast_succ, FANPLACE.Fs_succ, ih, mul_assoc]
    have : decide ((q : ℤ) % 2 = 1) = decide (q % 2 = 1) := by rw [decide_eq_decide]; omega
    rw [this]; rfl

theorem Fs_even (t m : ℤ) : Fs χ (t + 2 * m) = FANPLACE.gam χ ^ m * Fs χ t := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih => rw [show t + 2 * ((n : ℤ) + 1) = t + 2 * n + 2 by ring, FANPLACE.Fs_two, ih, ← mul_assoc, ← zpow_one_add, add_comm]
  | pred n ih =>
    have h := FANPLACE.Fs_two cs χ (t + 2 * (-(n : ℤ) - 1))
    rw [show t + 2 * (-(n : ℤ) - 1) + 2 = t + 2 * (-(n : ℤ)) by ring, ih] at h
    rw [zpow_sub_one, mul_assoc, ← mul_left_cancel_iff (a := FANPLACE.gam χ), ← h, ← mul_assoc, ← mul_assoc, (Commute.refl (FANPLACE.gam χ)).zpow_right (-(n : ℤ)), mul_inv_cancel_right]

noncomputable def am (m : ℤ) : W := FANPLACE.gam χ ^ m * χ.prod false

/-- the place with the time `q + 2m` -/
def up (m : ℤ) (x : ℕ × B) : ℤ × B := ((x.1 : ℤ) + 2 * m, x.2)

theorem up_inj (m : ℤ) : Function.Injective (up m : ℕ × B → ℤ × B) := fun x y h => by
  have h1 : (x.1 : ℤ) + 2 * m = y.1 + 2 * m := congrArg Prod.fst h
  have h2 : (up m x).2 = (up m y).2 := by rw [h]
  exact Prod.ext (by omega) h2

theorem dd_up (m : ℤ) (x : ℕ × B) : dd χ (up m x) = ϱ (am cs χ m) (rt cs χ x) := by
  unfold dd up am rt; dsimp only
  rw [Fs_even, Fs_nat, ← rm, mul_assoc]

theorem ll_up (ω : B → B →₀ ℝ) (m : ℤ) (x : ℕ × B) : ll χ ω (up m x) = (1 / 2 : ℝ) • ϱ (am cs χ m) (lv cs χ ω x) := by
  unfold ll up am lv; dsimp only
  rw [Fs_even, Fs_nat, map_smul, ← rm, mul_assoc]

theorem ip_up (ω : B → B →₀ ℝ) (m : ℤ) (x y : ℕ × B) : ip M (dd χ (up m x)) (ll χ ω (up m y)) = ⟪rt cs χ x, lv cs χ ω y⟫ := by
  rw [dd_up, ll_up]; unfold ip
  rw [map_smul, F16.Glue.geometricForm_geometricRepresentation, smul_eq_mul]; ring

theorem pl_up (m : ℤ) (x : ℕ × B) : Pl χ (up m x) ↔ bit χ x.2 = x.1 % 2 := by
  rw [← col_iff cs χ]
  unfold Pl up; dsimp only
  have : decide (((x.1 : ℤ) + 2 * m) % 2 = 1) = decide (x.1 % 2 = 1) := by rw [decide_eq_decide]; omega
  rw [this]

variable {cs χ}
variable {ω : B → B →₀ ℝ}

theorem carr_up {s : ℕ} {m : ℤ} {i : B} {X : Finset (ℕ × B)} {b : ℤ × B → ℝ} :
    CarrierAt cs χ ω (s + 1) i X (fun x => b (up m x)) ↔ Carr χ ω ((s : ℤ) + 1 + 2 * m) i (X.image (up m)) b := by
  have e0 : ((s : ℤ) + 1 + 2 * m - 1, i) = up m (s, i) := by unfold up; ext <;> simp; ring
  have e1 : ((s : ℤ) + 1 + 2 * m + 1, i) = up m (s + 2, i) := by unfold up; ext <;> simp; ring
  have esum : ∑ x ∈ X.image (up m), b x • ll χ ω x = (1 / 2 : ℝ) • ϱ (am cs χ m) (∑ x ∈ X, b (up m x) • lv cs χ ω x) := by
    rw [Finset.sum_image (up_inj m).injOn, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [ll_up, map_smul, smul_comm]
  have ediff : ll χ ω ((s : ℤ) + 1 + 2 * m - 1, i) - ll χ ω ((s : ℤ) + 1 + 2 * m + 1, i) = (1 / 2 : ℝ) • ϱ (am cs χ m) (lv cs χ ω (s + 1 - 1, i) - lv cs χ ω (s + 1 + 1, i)) := by
    rw [e0, e1, ll_up, ll_up, ← smul_sub, ← map_sub]; rfl
  constructor
  · intro C
    refine ⟨⟨fun x hx => ?_, fun x hx y hy hne hle => ?_⟩, fun x hx => ?_, ?_⟩
    · obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 hx
      have h1 := C.win x₀ hx₀
      refine ⟨(pl_up cs χ m x₀).2 (C.plc x₀ hx₀), ?_, ?_⟩ <;> simp only [up] <;> push_cast <;> omega
    · obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.1 hy
      rw [ip_up]
      exact C.cmp y₀ hy₀ x₀ hx₀ (fun h => hne (by rw [h])) (by simp only [up] at hle; omega)
    · obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 hx; exact C.pos x₀ hx₀
    · rw [ediff, esum, C.eq]
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨fun x hx => ?_, fun x hx => (pl_up cs χ m x).1 (h1 _ (Finset.mem_image_of_mem _ hx)).1, fun x hx y hy hne hle => ?_, fun x hx => h3 _ (Finset.mem_image_of_mem _ hx), ?_⟩
    · obtain ⟨-, a1, a2⟩ := h1 _ (Finset.mem_image_of_mem (up m) hx)
      simp only [up] at a1 a2
      omega
    · rw [← ip_up cs χ ω m]
      exact h2 _ (Finset.mem_image_of_mem _ hy) _ (Finset.mem_image_of_mem _ hx) (fun h => hne (up_inj m h).symm) (by simp only [up]; omega)
    · rw [ediff, esum] at h4
      exact F16.Glue.geometricRepresentation_apply_injective cs _ (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) h4)

/-- each set of Lemma 9.8 is the image of a carrier -/
theorem carr_down {s : ℕ} {m : ℤ} {i : B} (hs : χ.order ≤ s + 1) {X : Finset (ℤ × B)} {b : ℤ × B → ℝ} (h : Carr χ ω ((s : ℤ) + 1 + 2 * m) i X b) :
    ∃ X₀ : Finset (ℕ × B), X = X₀.image (up m) ∧ CarrierAt cs χ ω (s + 1) i X₀ (fun x => b (up m x)) := by
  have hX : X = (X.image fun x => ((x.1 - 2 * m).toNat, x.2)).image (up m) := by
    rw [Finset.image_image]
    conv_lhs => rw [← Finset.image_id (s := X)]
    refine Finset.image_congr fun x hx => ?_
    have := (h.1.1 x hx).2.1
    exact Prod.ext (by simp only [up, Function.comp, id]; omega) rfl
  exact ⟨_, hX, carr_up.2 (hX ▸ h)⟩

variable (cs χ) in

theorem times_ex (hM : IsIrreducible M) {i : B} {t : ℤ} (h : Pl χ (t - 1, i)) : ∃ (s : ℕ) (m : ℤ), bit χ i = s % 2 ∧ s ≤ χ.order ∧ χ.order ≤ s + 1 ∧ t = (s : ℤ) + 1 + 2 * m := by
  obtain ⟨s, h1, h2, h3⟩ := first cs χ hM i
  have h4 := (pl_up cs χ 0 (s, i)).2 h1
  have h5 : (t - 1) % 2 = 1 ↔ ((s : ℤ) + 2 * 0) % 2 = 1 := decide_eq_decide.1 (Eq.trans (Eq.symm h) h4)
  exact ⟨s, (t - 1 - s) / 2, h1, h2, h3, by omega⟩

theorem tau_up (s : ℕ) (m : ℤ) (x : ℕ × B) : tau ((s : ℤ) + 1 + 2 * m) (up m x) = (s : ℤ) + 2 - x.1 := by unfold tau up; ring

theorem ang_up (s : ℕ) (m : ℤ) (x : ℕ × B) : ((tau ((s : ℤ) + 1 + 2 * m) (up m x) : ℤ) : ℝ) * th χ = ta χ (s + 1) x := by
  rw [tau_up]; unfold ta; change _ * ang χ = _; push_cast; ring

theorem gm_eq (i j : B) : Gm M i j = if i = j then 0 else -(2 * ⟪simpleRoot i, simpleRoot j⟫) := rfl

theorem gm_rad (i j : B) : Gm M i j = FANRAD.Gm M i j := by rw [gm_eq, FANRAD.Gm_form]

theorem pij_up (hω : IsFundamentalWeights M ω) {s : ℕ} {m : ℤ} {i : B} (hi : bit χ i = s % 2) (X : Finset (ℕ × B)) (b : ℤ × B → ℝ) (j : B) :
    pij χ ω ((s : ℤ) + 1 + 2 * m) (X.image (up m)) b i j = pc χ ω s X (fun x => b (up m x)) i j := by
  have ej : ((s : ℤ) + 1 + 2 * m, j) = up m (s + 1, j) := by unfold up; ext <;> simp
  unfold pij pc wv
  rw [Finset.sum_image (up_inj m).injOn, map_sub, map_smul, map_smul, up_eq hω hi, map_sum, smul_eq_mul, smul_eq_mul, gm_eq]
  congr 2
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ang_up, ej, ip_up, map_smul, smul_eq_mul]

theorem rx_up (s : ℕ) (m : ℤ) (b : ℤ × B → ℝ) (x : ℕ × B) : rx χ ((s : ℤ) + 1 + 2 * m) b (up m x) = Real.sin (ang χ) * b (up m x) / Real.sin (ta χ (s + 1) x) := by
  unfold rx; rw [ang_up]; rfl

open Classical in
/-- the entry of `N` -/
theorem ent_up' (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M) {s : ℕ} {m : ℤ} {i : B} {X : Finset (ℕ × B)} {b : ℤ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X (fun x => b (up m x)))
    (hi : bit χ i = s % 2) (hs : s ≤ χ.order) (hs' : χ.order ≤ s + 1) (j : B) :
    (if Pl χ ((s : ℤ) + 1 + 2 * m, j) then pij χ ω ((s : ℤ) + 1 + 2 * m) (X.image (up m)) b i j else 0) + ∑ x ∈ X.image (up m) with x.2 = j, rx χ ((s : ℤ) + 1 + 2 * m) b x =
      ent cs χ ω (s + 1) X (fun x => b (up m x)) i j := by
  have ej : ((s : ℤ) + 1 + 2 * m, j) = up m (s + 1, j) := by unfold up; ext <;> simp
  have e1 : (if Pl χ ((s : ℤ) + 1 + 2 * m, j) then pij χ ω ((s : ℤ) + 1 + 2 * m) (X.image (up m)) b i j else 0) = pc χ ω s X (fun x => b (up m x)) i j := by
    rw [pij_up hω hi]
    split_ifs with h
    · rfl
    · rw [ej, pl_up] at h
      have := bit_le χ j
      exact ((C.pc_eq hω hM hi hs hs' j).1 (by simp only at h; omega)).symm
  have e2 : ∑ x ∈ X.image (up m) with x.2 = j, rx χ ((s : ℤ) + 1 + 2 * m) b x = ∑ x ∈ X with x.2 = j, Real.sin (ang χ) * b (up m x) / Real.sin (ta χ (s + 1) x) := by
    rw [Finset.filter_image, Finset.sum_image (up_inj m).injOn]
    exact Finset.sum_congr rfl fun x _ => rx_up s m b x
  rw [e1, e2, (C.pc_eq hω hM hi hs hs' j).2.2.2]
  rfl

end Br
end SEC9X

/-! ### Lemmas 9.8 to 9.11 -/
namespace SEC9X

open F1 F16 F74 FANCHAR FANRHO VIII93U
open FANPLACE (Pl dd ll ip Gm Fam Fs)
open FANPOLY (LinearOnCones bit)

section Low
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
  {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

include hω hM in

theorem pc_low
    {s : ℕ} {i : B} {X : Finset (ℕ × B)} {b : ℕ × B → ℝ} (C : CarrierAt cs χ ω (s + 1) i X b) (hi : bit χ i = s % 2) (hs : s ≤ χ.order) (hs' : χ.order ≤ s + 1)
    (hc : 0 < Real.cos (ang χ)) (j : B) :
    Gm M i j ≤ 2 * Real.cos (ang χ) * pc χ ω s X b i j ∧ ((∀ x ∈ X, ta χ (s + 1) x = Real.pi / 2) → pc χ ω s X b i j = Real.cos (ang χ) * Gm M i j) := by
  have hT := C.times hω hM hi hs hs'
  have ha := ang_pos χ
  have hL := ang_mul χ
  have hb := bit_le χ j
  by_cases hj : bit χ j = s % 2
  · have hc' : χ.colour i = χ.colour j := by rw [(col_iff cs χ i s).2 hi, (col_iff cs χ j s).2 hj]
    have hG : Gm M i j = 0 := by
      rw [gm_eq]
      by_cases h : i = j
      · rw [ite_eq_left h]
      · rw [ite_eq_right h, F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ h hc']; ring
    rw [(C.pc_eq hω hM hi hs hs' j).1 hj, hG]; simp
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  have g0 : ∀ x ∈ X, 0 ≤ b x * ⟪rt cs χ (s + 1, j), lv cs χ ω x⟫ := fun x hx => by
    have h1 := hT x hx
    exact mul_nonneg (C.pos x hx).le (sgn cs χ hω hM (x := (s + 1, j)) (y := x) (by show bit χ j = (s + 1) % 2; omega) (C.plc x hx) (by show x.1 < s + 1; omega) (by show s + 1 + 1 ≤ _; omega))
  have P := C.pair hω (j := j) hi
  have hG : Gm M i j = ∑ x ∈ X, b x * ⟪rt cs χ (s + 1, j), lv cs χ ω x⟫ := by rw [P, gm_eq, ite_eq_right hij]
  have e2 : pc χ ω s X b i j = ∑ x ∈ X, b x * ⟪rt cs χ (s + 1, j), lv cs χ ω x⟫ * (Real.cos (ang χ) - Real.sin (ang χ) * Real.cot (ta χ (s + 1) x)) := by
    unfold pc
    rw [map_sub, map_smul, map_smul, up_eq hω hi, smul_eq_mul, smul_eq_mul, ← gm_eq, hG]
    unfold wv
    rw [map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, smul_eq_mul]; ring
  refine ⟨?_, fun h => ?_⟩
  · rw [hG, e2, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have h1 := (sin_ta (χ := χ) (hT x hx).1 (hT x hx).2).1
    have h3 : 1 ≤ 2 * Real.cos (ang χ) * (Real.cos (ang χ) - Real.sin (ang χ) * Real.cot (ta χ (s + 1) x)) := by
      have h4 : 0 ≤ Real.sin (ta χ (s + 1) x - 2 * ang χ) := by
        have t1 : ((s : ℝ) + 2) ≤ x.1 + χ.order := by exact_mod_cast (hT x hx).1
        have t2 : (x.1 : ℝ) ≤ s := by exact_mod_cast (hT x hx).2
        refine Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_
        · unfold ta; push_cast
          have := mul_nonneg (sub_nonneg.2 t2) ha.le
          linarith
        · unfold ta; push_cast
          have : ((s : ℝ) + 1 + 1 - x.1) * ang χ ≤ (χ.order + 2) * ang χ := mul_le_mul_of_nonneg_right (by linarith) ha.le
          linarith
      rw [Real.sin_sub, Real.sin_two_mul, Real.cos_two_mul] at h4
      rw [Real.cot_eq_cos_div_sin]
      refine le_of_mul_le_mul_right ?_ h1
      have e5 : 2 * Real.cos (ang χ) * (Real.cos (ang χ) - Real.sin (ang χ) * (Real.cos (ta χ (s + 1) x) / Real.sin (ta χ (s + 1) x))) * Real.sin (ta χ (s + 1) x) =
          2 * Real.cos (ang χ) * (Real.cos (ang χ) * Real.sin (ta χ (s + 1) x) - Real.sin (ang χ) * Real.cos (ta χ (s + 1) x)) := by field_simp
      rw [e5]; linarith
    have := mul_le_mul_of_nonneg_left h3 (g0 x hx)
    linarith
  · rw [hG, e2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [h x hx, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div]; ring

include hω hM in
theorem cs_pos : 0 < Real.sin (th χ) ∧ 0 < Real.cos (th χ) := FANRAD.ang_range hω hM

theorem half_pi {s : ℕ} {m : ℤ} {x : ℕ × B} (h : 2 * tau ((s : ℤ) + 1 + 2 * m) (up m x) = χ.order + 2) : ta χ (s + 1) x = Real.pi / 2 := by
  rw [← ang_up s m x, ← ang_mul χ]
  have : (2 : ℝ) * ((tau ((s : ℤ) + 1 + 2 * m) (up m x) : ℤ) : ℝ) = (χ.order : ℝ) + 2 := by exact_mod_cast h
  change _ * ang χ = _
  linear_combination (ang χ / 2) * this

noncomputable def Lz (χ : Bicolouring cs) (s : ℕ) (m : ℤ) : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)) :=
  (1 / 2 : ℝ) • (LinearMap.prodMap (ϱ (am cs χ m)) (ϱ (am cs χ m)) ∘ₗ ROTCM.rotL B (-(((s : ℝ) + 3) * ang χ)))

theorem Lz_z (s : ℕ) (m : ℤ) (n : ℤ) (v : B →₀ ℝ) : Lz χ s m (zL χ n v) = ez (((n : ℝ) - (s + 3)) * ang χ) ((1 / 2 : ℝ) • ϱ (am cs χ m) v) := by
  have e : ((n : ℝ) - (s + 3)) * ang χ = n * ang χ + -(((s : ℝ) + 3) * ang χ) := by ring
  unfold Lz ez
  rw [LinearMap.smul_apply, LinearMap.comp_apply, zL_apply, ROTCM.rotL_apply, e, Real.cos_add, Real.sin_add]
  simp only [LinearMap.prodMap_apply, map_sub, map_add, map_smul]
  refine Prod.ext ?_ ?_
  · dsimp only [Prod.smul_mk]; module
  · dsimp only [Prod.smul_mk]; module

open Classical in
include hω hM in
/-- the entries of a matrix `N` from a set of Lemma 9.8 -/
theorem n_ent {N : Matrix B B ℝ} (hN : IsN χ ω N) (i : B) : ∃ (s : ℕ) (X : Finset (ℕ × B)) (b : ℕ × B → ℝ), bit χ i = s % 2 ∧ s ≤ χ.order ∧ χ.order ≤ s + 1 ∧
    CarrierAt cs χ ω (s + 1) i X b ∧ ∀ j, N i j = ent cs χ ω (s + 1) X b i j := by
  obtain ⟨s, h1, h2, h3⟩ := first cs χ hM i
  obtain ⟨X, b, C⟩ := carrier_ex hω hM h1 h2 h3
  let b' : ℤ × B → ℝ := fun z => b ((z.1 - 2 * 0).toNat, z.2)
  have hb : (fun x => b' (up 0 x)) = b := by funext x; simp [b', up]
  have C' : CarrierAt cs χ ω (s + 1) i X (fun x => b' (up 0 x)) := by rw [hb]; exact C
  refine ⟨s, X, b, h1, h2, h3, C, fun j => ?_⟩
  have h4 := hN i ((s : ℤ) + 1 + 2 * 0) (by have := (pl_up cs χ 0 (s, i)).2 h1; unfold up at this; convert this using 2; ring) _ b' (carr_up.1 C') j
  rw [h4, ent_up' hω hM C' h1 h2 h3 j, hb]

include hω hM in
theorem isN_of {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N) : IsN χ ω N := by
  intro i t hP X b hC j
  obtain ⟨s, m, h1, h2, h3, rfl⟩ := times_ex cs χ hM hP
  obtain ⟨X₀, rfl, C⟩ := carr_down h3 hC
  obtain ⟨X₁, b₁, C₁, he⟩ := hN i (s + 1) h3 (by omega)
  obtain ⟨hX, hb⟩ := carrier_unique hω hM h1 h2 C C₁
  subst hX
  rw [he j, ent_up' hω hM C h1 h2 h3 j]
  exact (ent_congr hb i j).symm

end Low

theorem l98 : L98 := by
  classical
  intro B W _ _ M _ _ cs hM χ ω hω t i hP
  obtain ⟨s, m, hi, hs, hs', rfl⟩ := times_ex cs χ hM hP
  have h2 := ord_two cs χ hω hM
  refine ⟨?_, fun X b hC => ?_⟩
  · obtain ⟨X, b, C⟩ := carrier_ex hω hM hi hs hs'
    let b' : ℤ × B → ℝ := fun z => b ((z.1 - 2 * m).toNat, z.2)
    have hb : (fun x => b' (up m x)) = b := by funext x; simp [b', up]
    have C' : CarrierAt cs χ ω (s + 1) i X (fun x => b' (up m x)) := by rw [hb]; exact C
    refine ⟨X.image (up m), b', carr_up.1 C', fun X' b'' hC => ?_⟩
    obtain ⟨X₀, rfl, C₀⟩ := carr_down hs' hC
    obtain ⟨h1, h3⟩ := carrier_unique hω hM hi hs C' C₀
    subst h1
    refine ⟨rfl, fun x hx => ?_⟩
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 hx
    exact (h3 x₀ hx₀).symm
  · have hC0 := hC
    obtain ⟨X₀, rfl, C⟩ := carr_down hs' hC
    have hT := C.times hω hM hi hs hs'
    obtain ⟨st, hs1, hs2⟩ := star_ex cs χ hω hM
    obtain ⟨m1, m2, m3, -, -⟩ := C.mirror hω hM hs1 hs2 hi hs hs'
    refine ⟨⟨fun x hx => ?_, ?_, fun a ha hlast => ?_⟩, fun j hj => ⟨?_, fun h => ?_⟩, fun x hx => ?_, ?_⟩
    · obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 hx
      have := hT x₀ hx₀; rw [tau_up]; omega
    · refine ⟨fun z => up m (mir χ st s ((z.1 - 2 * m).toNat, z.2)), fun x hx => ?_⟩
      obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 hx
      have down : ∀ x : ℕ × B, (((up m x).1 - 2 * m).toNat, (up m x).2) = x := fun x => by simp only [up]; ext <;> simp
      dsimp only
      rw [down, down]
      refine ⟨Finset.mem_image_of_mem _ (m1 x₀ hx₀), by rw [m3 x₀ hx₀], ?_, m2 x₀ hx₀⟩
      have := hT x₀ hx₀
      rw [tau_up, tau_up]; simp only [mir]; omega
    · have e1 : ((s : ℤ) + 1 + 2 * m + 1, i) = ((s : ℤ) + 1 + 2 * m - 1 + 2, i) := by ext <;> simp; ring
      have hd := FANPLACE.n4a cs χ hM hω hP
      have hv : dd χ ((s : ℤ) + 1 + 2 * m - 1, i) - F16.CoxeterSystem.geometricRepresentation cs (FANPLACE.gam χ) (dd χ ((s : ℤ) + 1 + 2 * m - 1, i)) = ∑ x ∈ X₀.image (up m), b x • dd χ x := by
        have h3 := hC0.2.2
        have h4 : dd χ ((s : ℤ) + 1 + 2 * m - 1, i) = ∑ x ∈ X₀.image (up m), b x • ll χ ω x := by
          rw [← h3, e1]; rw [FANPLACE.ll_2 cs χ ((s : ℤ) + 1 + 2 * m - 1, i)]; exact hd
        conv_lhs => rw [h4]
        rw [map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [map_smul, ← smul_sub, ← FANPLACE.n4a cs χ hM hω (hC0.1.1 x hx).1]
      have h5 := FANPLACE.tri1 cs χ hM hω hC0.1 b hv ha (fun z hz h => absurd (hlast z hz) (not_le.2 h))
      have hda := FANPLACE.n4a cs χ hM hω (hC0.1.1 a ha).1
      rw [h5, FANPLACE.ip_sub, e1, FANPLACE.dd_2 cs χ ((s : ℤ) + 1 + 2 * m - 1, i), hda]
      have h6 : ∀ u v w : B →₀ ℝ, ip M u (v - w) = ip M u v - ip M u w := fun u v w => by unfold ip; rw [map_sub]; ring
      rw [h6, FANPLACE.ip_rep]; ring
    · rw [pij_up hω hi]
      have hc := (cs_pos (χ := χ) hω hM).2
      rw [div_le_iff₀ (by linarith), mul_comm]
      exact (pc_low hω hM C hi hs hs' hc j).1
    · rw [pij_up hω hi]
      exact (pc_low hω hM C hi hs hs' (cs_pos (χ := χ) hω hM).2 j).2 fun x hx => half_pi (h _ (Finset.mem_image_of_mem _ hx))
    · obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 hx
      rw [rx_up]
      have := hT x₀ hx₀
      exact div_pos (mul_pos (cs_pos (χ := χ) hω hM).1 (C.pos x₀ hx₀)) (sin_ta (χ := χ) this.1 this.2).1
    · have R := congrArg (Lz χ s m) (C.rel hω hT)
      simp only [map_add, map_sum, map_smul, Lz_z] at R
      have a1 : ((s : ℤ) + 1 + 2 * m - 1, i) = up m (s, i) := by unfold up; ext <;> simp; ring
      have a2 : ((s : ℤ) + 1 + 2 * m + 1, i) = up m (s + 2, i) := by unfold up; ext <;> simp; ring
      have a3 : ∀ j : B, ((s : ℤ) + 1 + 2 * m, j) = up m (s + 1, j) := fun j => by unfold up; ext <;> simp
      simp only [← ll_up] at R
      rw [a1, a2]
      have t1 : (((s + 2 : ℕ) : ℤ) : ℝ) - (s + 3) = -1 := by push_cast; ring
      have t2 : (((s + 4 : ℕ) : ℤ) : ℝ) - (s + 3) = 1 := by push_cast; ring
      have t3 : (((s + 3 : ℕ) : ℤ) : ℝ) - (s + 3) = 0 := by push_cast; ring
      rw [t1, t2, t3, neg_one_mul, one_mul, zero_mul] at R
      refine R.trans ?_
      congr 1
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [a3 j]
        split_ifs with h
        · rw [pij_up hω hi]
        · rw [pl_up] at h
          have := bit_le χ j
          rw [(C.pc_eq hω hM hi hs hs' j).1 (by simp only at h; omega), zero_smul]
      · rw [Finset.sum_image (up_inj m).injOn]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [rx_up, ang_up]
        congr 2
        unfold ta; push_cast; ring

/-- the data of Lemma 9.8 (1) for the times `t` and `t'` differ by a move of all times by `t' - t` -/
theorem carr_shift {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M) {i : B} {t t' : ℤ} (hP : Pl χ (t - 1, i)) (hP' : Pl χ (t' - 1, i)) {X X' : Finset (ℤ × B)} {b b' : ℤ × B → ℝ}
    (hC : Carr χ ω t i X b) (hC' : Carr χ ω t' i X' b') :
    X' = X.image (fun x => (x.1 + (t' - t), x.2)) ∧ ∀ x ∈ X, b' (x.1 + (t' - t), x.2) = b x ∧ tau t' (x.1 + (t' - t), x.2) = tau t x := by
  obtain ⟨s, m, h1, h2, h3, rfl⟩ := times_ex cs χ hM hP
  obtain ⟨s', m', h1', h2', h3', rfl⟩ := times_ex cs χ hM hP'
  obtain rfl : s = s' := by omega
  obtain ⟨X₀, rfl, C⟩ := carr_down h3 hC
  obtain ⟨X₁, rfl, C₁⟩ := carr_down h3 hC'
  obtain ⟨hX, hb⟩ := carrier_unique hω hM h1 h2 C C₁
  subst hX
  have mv : ∀ x : ℕ × B, ((up m x).1 + ((s : ℤ) + 1 + 2 * m' - ((s : ℤ) + 1 + 2 * m)), (up m x).2) = up m' x := fun x => Prod.ext (by simp only [up]; ring) rfl
  refine ⟨?_, fun x hx => ?_⟩
  · rw [Finset.image_image]
    exact Finset.image_congr fun x _ => (mv x).symm
  · obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨by rw [mv]; exact (hb x₀ hx₀).symm, by rw [mv, tau_up, tau_up]⟩

theorem nmat : NMAT := by
  intro B W _ _ M _ _ cs hM χ ω hω
  obtain ⟨-, ⟨N, hN, -⟩, h3⟩ := unitProof_FANRHO B W M cs hM χ ω hω
  have hIs := isN_of hω hM hN
  have hc := (cs_pos (χ := χ) hω hM).2
  have uni : ∀ N', IsN χ ω N' → N' = N := fun N' hN' => by
    funext i j
    obtain ⟨s, X, b, h1, h2, h4, C, he⟩ := n_ent hω hM hN' i
    obtain ⟨s', X', b', h1', h2', h4', C', he'⟩ := n_ent hω hM hIs i
    have : s = s' := by omega
    subst this
    obtain ⟨hX, hb⟩ := carrier_unique hω hM h1 h2 C C'
    subst hX
    rw [he j, he' j]; exact ent_congr hb i j
  refine ⟨⟨N, hIs, uni⟩, fun i t t' hP hP' X b hC X' b' hC' => carr_shift hω hM hP hP' hC hC', fun N' hN' => ?_⟩
  obtain rfl := uni N' hN'
  refine ⟨fun i j => ⟨(h3 _ hN).2.1 i j, ?_⟩, fun i t hP X b hC h j => ?_⟩
  · obtain ⟨s, X, b, h1, h2, h4, C, he⟩ := n_ent hω hM hIs i
    rw [he j, gm_rad, div_le_iff₀ (by linarith), mul_comm]
    exact (FANRAD.ent_low hω hM C h1 h2 h4 hc j).1
  · classical
    have he := hIs i t hP X b hC j
    obtain ⟨s, m, h1, h2, h4, rfl⟩ := times_ex cs χ hM hP
    obtain ⟨X₀, rfl, C⟩ := carr_down h4 hC
    rw [ent_up' hω hM C h1 h2 h4 j] at he
    rw [he, gm_rad]
    exact (FANRAD.ent_low hω hM C h1 h2 h4 hc j).2 fun x hx => half_pi (h _ (Finset.mem_image_of_mem _ hx))

theorem l99 : L99 := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk N hN f hconv hlin hW hz i
  have hG : FANPOLY.Good cs χ ω k f := ⟨hlin, subadd_of_convex cs χ hM hω hk hlin hconv, fun g z => hW g z, fun z => by
    have : FANREAL.zpw χ 1 z = ROTCM.rotL B (th χ) z := by unfold FANREAL.zpw; rw [Int.cast_one, one_mul]; exact (ROTCM.rotL_apply _ z).symm
    rw [this]; exact hz z⟩
  have hh : ∀ j, f ((1 / 2 : ℝ) • ω j, 0) = 1 / 2 * ht f ω j := fun j => by
    have := FANPOLY.homog cs χ hM hω hk hG (r := 1 / 2) (by norm_num) (ω j, 0)
    rw [Prod.smul_mk, smul_zero] at this; exact this
  obtain ⟨s, X, b, h1, h2, h4, C, he⟩ := n_ent hω hM hN i
  refine ⟨FANPOLY.nonneg cs χ hM hω hk hG _, ?_⟩
  have hI := C.ineq hω hM hk hG h1 h2 h4
  simp only [hh, he]
  have : ∑ j, ent cs χ ω (s + 1) X b i j * (1 / 2 * ht f ω j) = 1 / 2 * ∑ j, ent cs χ ω (s + 1) X b i j * ht f ω j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]; linarith

theorem eig_iff {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (v : B → ℝ) :
    IsEig χ v ↔ (∀ i, 0 < v i) ∧ ∀ i, ∑ j, F9.cosMatrix M i j * v j = Real.cos (Real.pi / χ.order) * v i := by
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  have : ∑ j, Gm M i j * v j = 2 * ∑ j, F9.cosMatrix M i j * v j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [gm_rad]; unfold FANRAD.Gm; ring
  rw [this]; unfold ps
  constructor <;> intro h <;> linarith

theorem l910 : L910 := by
  intro B W _ _ M _ _ cs hM χ
  refine ⟨?_, fun ω hω N hN v hv lam hlam i => ?_⟩
  · obtain ⟨v, h1, h2⟩ := VIII93U.perron cs χ hM
    exact ⟨v, (eig_iff χ v).2 ⟨h1, h2⟩⟩
  obtain ⟨hv, he⟩ := (eig_iff χ v).1 hv
  have hl : 2 - lam = 2 * Real.cos (ang χ) * Real.cos (Real.pi / χ.order) + 2 * Real.sin (ang χ) * Real.sin (Real.pi / χ.order) := by rw [hlam]; change _ = 2 * Real.cos (th χ) * Real.cos (ps χ) + 2 * Real.sin (th χ) * Real.sin (ps χ); ring
  constructor
  · obtain ⟨s, X, b, h1, h2, h4, C, hN'⟩ := n_ent hω hM hN i
    simp only [hN']
    rw [FANRAD.row_perron hω hM hv he C h1 h2 h4, hl]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun x hx => ?_)
    have hT := C.times hω hM h1 h2 h4 x hx
    exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (cs_pos (χ := χ) hω hM).1.le (C.pos x hx).le) (sin_ta (χ := χ) hT.1 hT.2).1.le) (hv x.2).le) (sub_nonneg.2 (Real.cos_le_one _))
  · intro t hP X b hC
    classical
    have hN' := fun j => hN i t hP X b hC j
    obtain ⟨s, m, h1, h2, h4, rfl⟩ := times_ex cs χ hM hP
    obtain ⟨X₀, rfl, C⟩ := carr_down h4 hC
    have h0 := ord_two cs χ hω hM
    constructor
    · intro h
      have hE : ∀ j, N i j = ent cs χ ω (s + 1) X₀ (fun x => b (up m x)) i j := fun j => (hN' j).trans (ent_up' hω hM C h1 h2 h4 j)
      simp only [hE]
      rw [FANRAD.row_perron hω hM hv he C h1 h2 h4, hl, add_eq_left]
      refine Finset.sum_eq_zero fun x hx => ?_
      have h5 := h _ (Finset.mem_image_of_mem (up m) hx)
      have h6 : ((s : ℝ) + 1 - x.1) * (Real.pi / χ.order) = Real.pi / 2 := by
        rw [tau_up] at h5
        have h7 : (2 : ℝ) * ((s : ℝ) + 2 - x.1) = χ.order + 2 := by exact_mod_cast h5
        have h8 : (χ.order : ℝ) ≠ 0 := by exact_mod_cast (by omega : χ.order ≠ 0)
        field_simp; linarith
      rw [half_pi h5, h6, sub_self, Real.cos_zero, sub_self, mul_zero]
    · intro hev hdom x hx
      obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 hx
      have hD := FANRAD.dom_times hω hM hv he C h1 h2 h4 (fun j ⟨g, hg⟩ => hdom j (hg.elim (fun h => ⟨g, h⟩) fun h => ⟨cs.simple j * g, by
        rw [rm, h, map_neg, F16.Glue.geometricRepresentation_simple_simpleRoot, neg_neg]⟩)) x₀ hx₀
      obtain ⟨n, hn⟩ := hev
      rw [tau_up]; omega

theorem l911 : L911 := by
  intro B W _ _ M _ _ cs hM χ ω hω N hN st hst T hT e m hA k h1 hk hkh y
  obtain ⟨hm, hinj, hed⟩ := hA
  have gm3 : ∀ {i j : B}, M i j = 3 → FANRAD.Gm M i j = 1 := fun {i j} h => by
    have hne : i ≠ j := fun e => by rw [e, M.diagonal] at h; omega
    rw [← FANRAD.Gm_form, if_neg hne, F16.Glue.geometricForm_simpleRoot_simpleRoot, h]
    push_cast; rw [Real.cos_pi_div_three]; norm_num
  have gm0 : ∀ {i j : B}, i = j ∨ M i j = 2 → FANRAD.Gm M i j = 0 := fun {i j} h => by
    rw [← FANRAD.Gm_form]
    split_ifs with h'
    · rfl
    · rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, h.resolve_left h']; simp
  have A : FANRAD.Arm M e m := by
    intro k h1 hk j
    obtain ⟨h3, h4⟩ := hed k h1 hk
    have n1 : ∀ h2 : 2 ≤ k, e (k + 1) ≠ e (k - 1) := fun h2 h => by have := hinj _ _ (by omega) (by omega) (by omega) (by omega) h; omega
    by_cases hj : j = e (k + 1)
    · subst hj
      rw [gm3 h3, if_pos rfl, if_neg fun h => n1 h.1 h.2, add_zero]
    · rw [if_neg hj, zero_add]
      by_cases hj' : 2 ≤ k ∧ j = e (k - 1)
      · rw [if_pos hj', hj'.2]
        have := (hed (k - 1) (by omega) (by omega)).1
        rw [show k - 1 + 1 = k by omega, M.symmetric] at this
        exact gm3 this
      · rw [if_neg hj']
        refine gm0 ?_
        by_contra hc
        obtain ⟨c1, c2⟩ := not_or.1 hc
        exact (h4 j (fun h => c1 h.symm) c2).elim hj hj'
  have hbit : ∀ (q : ℕ) (j : B), bit χ j = q % 2 ↔ Pl χ ((q : ℤ), j) := fun q j => by
    have := pl_up cs χ 0 (q, j); unfold up at this; simpa using this.symm
  have hll : ∀ (q : ℕ) (j : B), ll χ ω ((q : ℤ), j) = (1 / 2 : ℝ) • F16.CoxeterSystem.geometricRepresentation cs (am cs χ 0) (lv cs χ ω (q, j)) := fun q j => by
    have := ll_up cs χ ω 0 (q, j); unfold up at this; simpa using this
  have inv := FANPLACE.st_inv cs hst
  have hs1 : ∀ j, (bit χ j + bit χ (st j) + χ.order) % 2 = 0 := fun j => by
    have a := bit_le χ j
    have b := bit_le χ (st j)
    have h := FANPLACE.pl_h cs χ hM hst ((hbit (bit χ j) j).1 (by omega))
    have h' := (hbit (bit χ j + χ.order) (st j)).2 (by push_cast; exact h)
    omega
  have hs2 : ∀ j q, bit χ j = (q + χ.order) % 2 → lv cs χ ω (q + χ.order, j) = -lv cs χ ω (q, st j) := fun j q _ => by
    have h := FANPLACE.ll_h cs χ hM hω hst ((q : ℤ), st j)
    dsimp only at h
    rw [inv j, show ((q : ℤ) + χ.order) = ((q + χ.order : ℕ) : ℤ) by push_cast; rfl, hll, hll, ← smul_neg, ← map_neg] at h
    exact F16.Glue.geometricRepresentation_apply_injective cs _ (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) h)
  obtain ⟨s, X, b, a1, a2, a4, C, he⟩ := n_ent hω hM hN (e k)
  have hrow := A.row hω hM hs1 hs2 h1 hk hkh C a1 a2 a4 y
  have s0 : Real.sin (th χ) ≠ 0 := (cs_pos (χ := χ) hω hM).1.ne'
  simp only [he, hT]
  change Real.sin (((k : ℝ) + 1) * th χ) * _ = Real.sin ((k : ℝ) * th χ) * _ + (if 2 ≤ k then Real.sin (((k : ℝ) + 2) * th χ) * _ else 0) + Real.sin (th χ) * _ at hrow
  push_cast
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, hrow]
  split_ifs <;> field_simp <;> ring

end SEC9X

/-! ### Corollary 9.14, the two lattices, Lemmas 9.15 and 9.16 -/
namespace SEC9X

open F1 F16 F74 FANCHAR
open FANPLACE (Pl dd ll ip Gm Fam)
open MOORDERS (Len Lat Lg)

theorem c914 : C914 := by
  intro B W _ _ M _ _ cs hM χ ω hω s y g hs hy hm hg h0 h1
  subst hg
  obtain ⟨h2, h3⟩ := MOORDERS.cor1 cs χ hM hω hs hy h0 (by omega) hm
  rw [show y.1 - s.1 + 1 - 1 = y.1 - s.1 by ring, show y.1 - s.1 + 3 - 1 = y.1 - s.1 + 2 by ring]
  exact ⟨h2, h3⟩

theorem l916 : L916 := by
  intro B W _ _ M _ _ cs hM hcr ⟨i, j, h3⟩ χ ω hω k hk hk'
  exact MOORDERS.lemma4 cs χ hM hω hcr (MOORDERS.lab.2.1 h3) hk hk'

section Edges
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (hcr : P6V.IsCryst M)

theorem big_ne {i j : B} (h : 3 < M i j) : i ≠ j := fun e => by rw [e, M.diagonal] at h; omega

theorem gm_ip {i j : B} (h : i ≠ j) : Gm M i j = -ip M (simpleRoot i) (simpleRoot j) := by unfold Gm; rw [if_neg h]

theorem gm_sym (i j : B) : Gm M i j = Gm M j i := by unfold Gm; rw [FANPLACE.ip_symm]; simp only [eq_comm]

/-- the values of `Γ` by the order of the edge -/
theorem gm_lab {i j : B} (h : i ≠ j) : (M i j = 2 → Gm M i j = 0) ∧ (M i j = 3 → Gm M i j = 1) ∧ (M i j = 4 → Gm M i j = √2) ∧ (M i j = 6 → Gm M i j = √3) := by
  obtain ⟨a, b, c, d⟩ := MOORDERS.lab (M := M) (i := i) (j := j)
  rw [gm_ip h]
  exact ⟨fun h => by rw [a h, neg_zero], fun h => by rw [b h, neg_neg], fun h => by rw [c h, neg_neg], fun h => by rw [d h, neg_neg]⟩

include hcr in
theorem big_cases {i j : B} (h : 3 < M i j) : (M i j = 4 ∧ Gm M i j ^ 2 = 2) ∨ (M i j = 6 ∧ Gm M i j ^ 2 = 3) := by
  have hne := big_ne h
  obtain ⟨-, -, c, d⟩ := gm_lab hne
  rcases hcr i j hne with h' | h' | h' | h'
  · have : M i j = 2 := h'; omega
  · have : M i j = 3 := h'; omega
  · exact Or.inl ⟨h', by rw [c h']; exact Real.sq_sqrt (by norm_num)⟩
  · exact Or.inr ⟨h', by rw [d h']; exact Real.sq_sqrt (by norm_num)⟩

theorem odd_first {r : B → B → Prop} {b c : B} (h : Relation.ReflTransGen r b c) : b ≠ c → ∃ x, x ≠ b ∧ r b x := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro h; exact absurd rfl h
  | @head a z h1 _ ih =>
    intro hne
    by_cases hz : z = a
    · subst hz; exact ih hne
    · exact ⟨z, hz, h1⟩

theorem odd_symm {b c : B} (h : F13.OddJoined M b c) : F13.OddJoined M c b := by
  unfold F13.OddJoined at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h2 ih => exact Relation.ReflTransGen.head (by have h3 := h2; rw [M.symmetric] at h3; exact h3) ih

include cs hM hcr in
/-- **(a)** the diagram has at most one edge of an order larger than 3 -/
theorem one_edge {p q p' q' : B} (h : 3 < M p q) (h' : 3 < M p' q') : s(p, q) = s(p', q') := by
  by_contra hs
  have hc : 3 ≤ Fintype.card B := by
    have key : ∀ x, x ≠ p → x ≠ q → 3 ≤ Fintype.card B := fun x h1 h2 => by
      have : ({x, p, q} : Finset B).card = 3 := Finset.card_eq_three.2 ⟨x, p, q, h1, h2, big_ne h, rfl⟩
      rw [← this]; exact Finset.card_le_univ _
    by_cases a1 : p' = p
    · refine key q' (fun e => big_ne h' (a1.trans e.symm)) fun e => hs (by rw [a1, e])
    · by_cases a2 : p' = q
      · refine key q' (fun e => hs (by rw [a2, e]; exact Sym2.eq_swap)) fun e => big_ne h' (a2.trans e.symm)
      · exact key p' a1 a2
  obtain ⟨χ, -⟩ := F16.Opt.bicolouring_two cs hM
  obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights cs
  obtain ⟨v, hv, he⟩ := VIII93U.perron cs χ hM
  have G := FANRAD.mkDg cs hM hc (FANRHO.ord_two cs χ hω hM) hv he
  have sq2 : ∀ {i j : B}, 3 < M i j → 2 ≤ FANRAD.Gm M i j ^ 2 := fun {i j} h => by
    rw [← gm_rad]; rcases big_cases hcr h with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]; norm_num
  have A : ∀ {b a d : B}, 3 < M b a → 3 < M b d → a ≠ d → False := fun {b a d} h1 h2 hne => by
    have := FANRAD.D2 (M := M) b hne
    have := G.D_lt b
    have := sq2 h1; have := sq2 h2
    linarith
  have Bg : ∀ {b a c : B}, 3 < M b a → F13.OddJoined M b c → b ≠ c → FANRAD.Big M b := fun {b a c} h1 h2 hne => by
    obtain ⟨x, hx, ho⟩ := odd_first h2 hne
    have hM3 : M b x = 3 := by
      rcases hcr b x hx.symm with h | h | h | h
      · rw [h] at ho; exact absurd ho (by decide)
      · exact h
      · rw [h] at ho; exact absurd ho (by decide)
      · rw [h] at ho; exact absurd ho (by decide)
    have hax : a ≠ x := fun e => by rw [e, hM3] at h1; omega
    have h3 := FANRAD.D2 (M := M) b hax
    have h4 := sq2 h1
    have h5 : FANRAD.Gm M b x = 1 := by rw [← gm_rad]; exact (gm_lab hx.symm).2.1 hM3
    rw [h5] at h3
    unfold FANRAD.Big; linarith
  have core1 : ∀ {b a x y : B}, 3 < M b a → 3 < M x y → s(b, a) ≠ s(x, y) → F13.OddJoined M b x → False := fun {b a x y} h1 h2 hne ho => by
    by_cases hbx : b = x
    · subst hbx
      exact A h1 h2 fun e => hne (by rw [e])
    · have b1 := Bg h1 ho hbx
      have b2 := Bg h2 (odd_symm ho) (Ne.symm hbx)
      have l1 := (G.big_max b1 ho).resolve_left (Ne.symm hbx)
      have l2 := (G.big_max b2 (odd_symm ho)).resolve_left hbx
      linarith
  have hsym : 3 < M q p := by rw [M.symmetric]; exact h
  have core : ∀ {x y : B}, 3 < M x y → s(p, q) ≠ s(x, y) → (F13.OddJoined M p x ∨ F13.OddJoined M q x) → False := fun {x y} h2 hne ho => by
    rcases ho with ho | ho
    · exact core1 h h2 hne ho
    · exact core1 hsym h2 (by rw [Sym2.eq_swap]; exact hne) ho
  by_cases hp' : F13.OddJoined M p p' ∨ F13.OddJoined M q p'
  · exact core h' hs hp'
  · obtain ⟨x, y, hadj, hx, hy⟩ := MOORDERS.leave hM (S := {x | F13.OddJoined M p x ∨ F13.OddJoined M q x}) (u := p) (v := p') (Or.inl Relation.ReflTransGen.refl) hp'
    obtain ⟨n1, n2⟩ := MOORDERS.adj_iff.1 hadj
    have hbig : 3 < M x y := by
      rcases hcr x y n1 with h | h | h | h
      · exact absurd h n2
      · refine absurd ?_ hy
        have ho : Odd (M x y) := by rw [show M x y = 3 from h]; decide
        exact hx.imp (fun h => Relation.ReflTransGen.tail h ho) fun h => Relation.ReflTransGen.tail h ho
      · rw [show M x y = 4 from h]; norm_num
      · rw [show M x y = 6 from h]; norm_num
    refine core hbig (fun e => hy ?_) hx
    rcases Sym2.eq_iff.1 e with ⟨-, h2⟩ | ⟨h1, -⟩
    · rw [← h2]; exact Or.inr Relation.ReflTransGen.refl
    · rw [← h1]; exact Or.inl Relation.ReflTransGen.refl

theorem side_adj {p q i j : B} : ((coxeterGraph M).deleteEdges {s(p, q)}).Adj i j ↔ (coxeterGraph M).Adj i j ∧ s(i, j) ≠ s(p, q) := by
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]

theorem side_step {p q i j : B} (hi : i ∈ side M p q) (h : (coxeterGraph M).Adj i j) (hne : s(i, j) ≠ s(p, q)) : j ∈ side M p q :=
  SimpleGraph.Reachable.trans hi (SimpleGraph.Adj.reachable (side_adj.2 ⟨h, hne⟩))

/-- the part of a node is connected -/
theorem side_conn (p q : B) : ((coxeterGraph M).induce (side M p q)).Connected := by
  have hp : p ∈ side M p q := SimpleGraph.Reachable.refl p
  have key : ∀ i, Relation.ReflTransGen ((coxeterGraph M).deleteEdges {s(p, q)}).Adj p i → ∃ h : i ∈ side M p q, ((coxeterGraph M).induce (side M p q)).Reachable ⟨p, hp⟩ ⟨i, h⟩ := by
    intro i h
    induction h with
    | refl => exact ⟨hp, SimpleGraph.Reachable.refl _⟩
    | tail _ h2 ih =>
      obtain ⟨hb, hr⟩ := ih
      obtain ⟨a1, a2⟩ := side_adj.1 h2
      exact ⟨side_step hb a1 a2, hr.trans (SimpleGraph.Adj.reachable (by simpa using a1))⟩
  have hne : Nonempty (side M p q) := ⟨⟨p, hp⟩⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  obtain ⟨ha, h1⟩ := key a.1 ((SimpleGraph.reachable_iff_reflTransGen _ _).1 a.2)
  obtain ⟨hb, h2⟩ := key b.1 ((SimpleGraph.reachable_iff_reflTransGen _ _).1 b.2)
  exact h1.symm.trans h2

include cs hM hcr in
/-- **(b)** the two parts are complementary -/
theorem side_compl {p q : B} (h : 3 < M p q) : side M q p = (side M p q)ᶜ := by
  have hsw : side M q p = {i | ((coxeterGraph M).deleteEdges {s(p, q)}).Reachable q i} := by unfold side; rw [Sym2.eq_swap]
  obtain ⟨ℓ, hl⟩ := MOORDERS.len_ex cs hcr
  have hconst : ∀ {a b : B}, ((coxeterGraph M).deleteEdges {s(p, q)}).Reachable a b → ℓ a = ℓ b := fun {a b} hr => by
    obtain ⟨w⟩ := hr
    induction w with
    | nil => rfl
    | cons h' _ ih =>
      obtain ⟨a1, a2⟩ := side_adj.1 h'
      obtain ⟨n1, n2⟩ := MOORDERS.adj_iff.1 a1
      refine Eq.trans ?_ ih
      refine MOORDERS.len_eq hl (MOORDERS.lab.2.1 ?_)
      rcases hcr _ _ n1 with h | h | h | h
      · exact absurd h n2
      · exact h
      · exact absurd (one_edge cs hM hcr (by rw [show M _ _ = 4 from h]; norm_num) ‹3 < M p q›) a2
      · exact absurd (one_edge cs hM hcr (by rw [show M _ _ = 6 from h]; norm_num) ‹3 < M p q›) a2
  have hpq : ¬ ((coxeterGraph M).deleteEdges {s(p, q)}).Reachable p q := fun hr => by
    have e := hconst hr
    obtain ⟨n, hn⟩ := hl.2 p q
    rw [e] at hn
    have hn := mul_right_cancel₀ (hl.1 q).ne' hn
    rcases big_cases hcr h with ⟨h4, -⟩ | ⟨h6, -⟩
    · rw [MOORDERS.lab.2.2.1 h4] at hn
      exact irrational_sqrt_two.ne_int (-n) (by push_cast; linarith)
    · rw [MOORDERS.lab.2.2.2 h6] at hn
      exact (Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 3)).ne_int (-n) (by push_cast; linarith)
  ext i
  rw [hsw]
  constructor
  · intro h1 h2
    exact hpq (SimpleGraph.Reachable.trans h2 (SimpleGraph.Reachable.symm h1))
  · intro h1
    by_contra h2
    obtain ⟨a, b, hadj, ha, hb⟩ := MOORDERS.leave hM (S := side M p q ∪ {i | ((coxeterGraph M).deleteEdges {s(p, q)}).Reachable q i}) (u := p) (v := i)
      (Or.inl (SimpleGraph.Reachable.refl p)) (fun h => h.elim h1 h2)
    by_cases hs : s(a, b) = s(p, q)
    · refine hb ?_
      rcases Sym2.eq_iff.1 hs with ⟨-, h3⟩ | ⟨-, h3⟩
      · rw [h3]; exact Or.inr (SimpleGraph.Reachable.refl q)
      · rw [h3]; exact Or.inl (SimpleGraph.Reachable.refl p)
    · have hr := SimpleGraph.Adj.reachable (side_adj.2 ⟨hadj, hs⟩)
      exact hb (ha.imp (fun h => SimpleGraph.Reachable.trans h hr) fun h => SimpleGraph.Reachable.trans h hr)

include cs hM hcr in
theorem parts_side {p q : B} (h : 3 < M p q) : ∃ r : ℕ, (r = 2 ∨ r = 3) ∧ IsParts M r (side M p q) := by
  have hc := side_compl cs hM hcr h
  have hp : p ∈ side M p q := SimpleGraph.Reachable.refl p
  have hq : q ∉ side M p q := by
    have : q ∈ side M q p := SimpleGraph.Reachable.refl q
    rw [hc] at this; exact this
  have rest : ∀ i ∈ side M p q, ∀ j ∉ side M p q, M i j ≠ 2 → i = p ∧ j = q := fun i hi j hj h2 => by
    have hij : i ≠ j := fun e => hj (e ▸ hi)
    by_contra hne
    refine hj (side_step hi (MOORDERS.adj_iff.2 ⟨hij, h2⟩) fun e => ?_)
    rcases Sym2.eq_iff.1 e with h3 | ⟨h3, -⟩
    · exact hne h3
    · exact hq (h3 ▸ hi)
  rcases big_cases hcr h with ⟨-, h4⟩ | ⟨-, h4⟩
  · exact ⟨2, Or.inl rfl, Or.inl ⟨p, q, hp, hq, h, by rw [h4]; norm_num, side_conn p q, hc ▸ side_conn q p, rest⟩⟩
  · exact ⟨3, Or.inr rfl, Or.inl ⟨p, q, hp, hq, h, by rw [h4]; norm_num, side_conn p q, hc ▸ side_conn q p, rest⟩⟩

variable {r : ℕ} {N : Set B}

include hcr in
theorem parts_r (hP : IsParts M r N) : r = 2 ∨ r = 3 := by
  rcases hP with ⟨p, q, -, -, h, hr, -⟩ | ⟨-, h, -⟩
  · rcases big_cases hcr h with ⟨-, h4⟩ | ⟨-, h4⟩
    · left; rw [h4] at hr; exact_mod_cast hr.symm
    · right; rw [h4] at hr; exact_mod_cast hr.symm
  · exact Or.inl h

/-- the values of `Γ` for the two parts -/
def GmV (M : CoxeterMatrix B) (r : ℕ) (N : Set B) : Prop :=
  ∀ i j, i ≠ j → ((i ∈ N ↔ j ∈ N) → Gm M i j = 0 ∨ Gm M i j = 1) ∧ (¬(i ∈ N ↔ j ∈ N) → Gm M i j = 0 ∨ Gm M i j = √r)

include cs hM hcr in
theorem parts_gm (hP : IsParts M r N) : GmV M r N := by
  have small : ∀ i j, i ≠ j → ¬ 3 < M i j → Gm M i j = 0 ∨ Gm M i j = 1 := fun i j hij h => by
    obtain ⟨a, b, -, -⟩ := gm_lab (M := M) hij
    rcases hcr i j hij with h' | h' | h' | h'
    · exact Or.inl (a h')
    · exact Or.inr (b h')
    · exact absurd (show 3 < M i j by rw [show M i j = 4 from h']; norm_num) h
    · exact absurd (show 3 < M i j by rw [show M i j = 6 from h']; norm_num) h
  rcases hP with ⟨p, q, hp, hq, h, hr, -, -, hrest⟩ | ⟨h3, -, rfl⟩
  · have cross : ∀ i ∈ N, ∀ j ∉ N, i ≠ j → Gm M i j = 0 ∨ Gm M i j = √r := fun i hi j hj hij => by
      by_cases h2 : M i j = 2
      · exact Or.inl ((gm_lab hij).1 h2)
      · obtain ⟨rfl, rfl⟩ := hrest i hi j hj h2
        right
        rw [← hr, Real.sqrt_sq (MOPOLY.gm_nonneg _ _)]
    refine fun i j hij => ⟨fun hs => small i j hij fun hb => ?_, fun hs => ?_⟩
    · rcases Sym2.eq_iff.1 (one_edge cs hM hcr hb h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hq (hs.1 hp)
      · exact hq (hs.2 hp)
    · by_cases hi : i ∈ N
      · exact cross i hi j (fun hj => hs ⟨fun _ => hj, fun _ => hi⟩) hij
      · have hj : j ∈ N := by by_contra hj; exact hs ⟨fun h => absurd h hi, fun h => absurd h hj⟩
        rw [gm_sym]; exact cross j hj i hi hij.symm
  · exact fun i j hij => ⟨fun _ => small i j hij (by have := h3 i j; omega), fun h => absurd ⟨fun _ => trivial, fun _ => trivial⟩ h⟩

theorem gm_compl (h : GmV M r N) : GmV M r Nᶜ := fun i j hij => by
  have e : (i ∈ Nᶜ ↔ j ∈ Nᶜ) ↔ (i ∈ N ↔ j ∈ N) := by rw [Set.mem_compl_iff, Set.mem_compl_iff, not_iff_not]
  rw [e]; exact h i j hij

open Classical in
/-- the lengths of the print -/
noncomputable def el (r : ℕ) (N : Set B) (i : B) : ℝ := if i ∈ N then 1 else √r

theorem el_in {i : B} (h : i ∈ N) : el r N i = 1 := by unfold el; rw [if_pos h]
theorem el_out {i : B} (h : i ∉ N) : el r N i = √r := by unfold el; rw [if_neg h]

include cs in
theorem len_el (hr : 0 < r) (h : GmV M r N) : Len M (el r N) := by
  have hr0 : (0 : ℝ) < √r := Real.sqrt_pos.2 (by exact_mod_cast hr)
  have hrr : √(r : ℝ) * √(r : ℝ) = r := Real.mul_self_sqrt (Nat.cast_nonneg r)
  refine ⟨fun i => by unfold el; split_ifs; exacts [one_pos, hr0], fun i j => ?_⟩
  by_cases hij : i = j
  · subst hij; exact ⟨2, by have := MOORDERS.ip_self cs 1 i; simp only [map_one, Module.End.one_apply] at this; rw [this]; norm_num⟩
  have e : ip M (simpleRoot i) (simpleRoot j) = -Gm M i j := by rw [gm_ip hij, neg_neg]
  rw [e]
  obtain ⟨h1, h2⟩ := h i j hij
  by_cases hi : i ∈ N <;> by_cases hj : j ∈ N
  · rw [el_in hi, el_in hj]
    rcases h1 (iff_of_true hi hj) with h | h <;> rw [h]
    · exact ⟨0, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
  · rw [el_in hi, el_out hj]
    rcases h2 (fun h => hj (h.1 hi)) with h | h <;> rw [h]
    · exact ⟨0, by norm_num⟩
    · exact ⟨-1, by push_cast; ring⟩
  · rw [el_out hi, el_in hj]
    rcases h2 (fun h => hi (h.2 hj)) with h | h <;> rw [h]
    · exact ⟨0, by norm_num⟩
    · exact ⟨-(r : ℤ), by push_cast; linarith⟩
  · rw [el_out hi, el_out hj]
    rcases h1 (iff_of_false hi hj) with h | h <;> rw [h]
    · exact ⟨0, by norm_num⟩
    · exact ⟨-1, by push_cast; ring⟩

/-- the lattice in coordinates -/
theorem mem_Q (v : B →₀ ℝ) : v ∈ Qlat r N ↔ Lat (el r N) v := by
  classical
  constructor
  · intro h
    unfold Qlat at h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      intro i
      change ∃ m : ℤ, (el r N j • (simpleRoot j : B →₀ ℝ)) i = m * el r N i
      rw [Finsupp.smul_apply]
      by_cases hij : j = i
      · subst hij; exact ⟨1, by simp [simpleRoot]⟩
      · exact ⟨0, by simp [simpleRoot, hij]⟩
    | zero => exact fun i => ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      intro i
      obtain ⟨a, ha⟩ := hx i; obtain ⟨b, hb⟩ := hy i
      exact ⟨a + b, by rw [Finsupp.add_apply, ha, hb]; push_cast; ring⟩
    | smul n x _ hx =>
      intro i
      obtain ⟨a, ha⟩ := hx i
      exact ⟨n * a, by rw [Finsupp.smul_apply, ha, zsmul_eq_mul]; push_cast; ring⟩
  · intro h
    choose m hm using h
    have e : v = ∑ i, m i • ((if i ∈ N then (1 : ℝ) else √r) • (simpleRoot i : B →₀ ℝ)) := by
      conv_lhs => rw [← Finsupp.univ_sum_single v]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hm i, ← Int.cast_smul_eq_zsmul ℝ, smul_smul, simpleRoot, Finsupp.smul_single, smul_eq_mul, mul_one]; rfl
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem lat_iff (v : B →₀ ℝ) : Lat (el r N) v ↔ (∀ i ∈ N, ∃ m : ℤ, v i = m) ∧ ∀ i ∉ N, ∃ m : ℤ, v i = m * √r := by
  constructor
  · intro h
    exact ⟨fun i hi => by obtain ⟨m, hm⟩ := h i; exact ⟨m, by rw [hm, el_in hi, mul_one]⟩, fun i hi => by obtain ⟨m, hm⟩ := h i; exact ⟨m, by rw [hm, el_out hi]⟩⟩
  · rintro ⟨h1, h2⟩ i
    by_cases hi : i ∈ N
    · obtain ⟨m, hm⟩ := h1 i hi; exact ⟨m, by rw [hm, el_in hi, mul_one]⟩
    · obtain ⟨m, hm⟩ := h2 i hi; exact ⟨m, by rw [hm, el_out hi]⟩

theorem sqrt_Q {v : B →₀ ℝ} (h : v ∈ Qlat r N) : √r • v ∈ Qlat r Nᶜ := by
  have hrr : √(r : ℝ) * √(r : ℝ) = r := Real.mul_self_sqrt (Nat.cast_nonneg r)
  rw [mem_Q, lat_iff] at h ⊢
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨m, hm⟩ := h.2 i hi
    exact ⟨m * r, by rw [Finsupp.smul_apply, hm, smul_eq_mul]; push_cast; linear_combination (m : ℝ) * hrr⟩
  · obtain ⟨m, hm⟩ := h.1 i (Set.notMem_compl_iff.1 hi)
    exact ⟨m, by rw [Finsupp.smul_apply, hm, smul_eq_mul]; ring⟩

include cs in
theorem int_Q (hl : Len M (el r N)) {v : B →₀ ℝ} (h : v ∈ Qlat r N) (i : B) : ∃ m : ℤ, ip M v (simpleRoot i) = m * el r N i := by
  rw [mem_Q] at h
  choose m hm using h
  choose k hk using fun j => hl.2 j i
  refine ⟨∑ j, m j * k j, ?_⟩
  rw [MOORDERS.ip_expand]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hm j]; linear_combination (m j : ℝ) * hk j

end Edges

theorem latt : LATT := by
  intro B W _ _ M _ _ cs hM hcr
  refine ⟨fun p q p' q' h h' => one_edge cs hM hcr h h', fun p q h => ⟨side_compl cs hM hcr h, parts_side cs hM hcr h⟩, ?_, fun r N hP => ?_⟩
  · by_cases h : ∃ p q, 3 < M p q
    · obtain ⟨p, q, h⟩ := h
      obtain ⟨r, -, h2⟩ := parts_side cs hM hcr h
      exact ⟨r, _, h2⟩
    · push Not at h
      exact ⟨2, Set.univ, Or.inr ⟨h, rfl, rfl⟩⟩
  · have hr := parts_r hcr hP
    have hr0 : 0 < r := by omega
    have hG := parts_gm cs hM hcr hP
    have l1 := len_el cs hr0 hG
    have l2 := len_el cs hr0 (gm_compl hG)
    refine ⟨hr, hG, fun v => (mem_Q v).trans (lat_iff v), fun w => ⟨fun v hv => (mem_Q _).2 (MOORDERS.lat_act cs l1 ((mem_Q v).1 hv) w), fun v hv => (mem_Q _).2 (MOORDERS.lat_act cs l2 ((mem_Q v).1 hv) w)⟩,
      ⟨fun v hv => sqrt_Q hv, fun v hv => by have := sqrt_Q hv; rwa [compl_compl] at this⟩, fun v hv => ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
    · obtain ⟨m, hm⟩ := int_Q cs l1 hv i; exact ⟨m, by rw [hm, el_in hi, mul_one]⟩
    · obtain ⟨m, hm⟩ := int_Q cs l1 hv i; exact ⟨m, by rw [hm, el_out hi]⟩

theorem l915 : L915 := by
  intro B W _ _ M _ _ cs hM hcr r N hP e₀ h₀ e₁ h₁ h3 R hR
  have hr := parts_r hcr hP
  have hl := len_el cs (by omega : 0 < r) (parts_gm cs hM hcr hP)
  have hne : √(r : ℝ) ≠ 1 := fun h => by
    have : (r : ℝ) = 1 := by have := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) r); rw [h] at this; linarith
    have : r = 1 := by exact_mod_cast this
    omega
  have hin : ∀ i, el r N i = el r N e₀ ↔ i ∈ N := fun i => by
    rw [el_in h₀]
    exact ⟨fun h => by by_contra hi; exact hne (by rw [← el_out (r := r) hi, h]), fun h => el_in h⟩
  have hLg : ∀ x, x ∈ R ↔ Lg cs (el r N) e₀ x := fun x => by
    rw [hR]
    exact ⟨fun ⟨w, i, hi, h⟩ => ⟨w, i, (hin i).2 hi, h⟩, fun ⟨w, i, hi, h⟩ => ⟨w, i, (hin i).1 hi, h⟩⟩
  refine ⟨fun β hβ => ⟨fun i hi => (MOORDERS.lg_int cs hl ((hLg β).1 hβ) ((hin i).2 hi)).1, ?_⟩, ?_⟩
  · by_contra hc
    push Not at hc
    exact MOORDERS.lg_supp cs hl ((hLg β).1 hβ) fun i hi => hc i ((hin i).1 hi)
  · obtain ⟨w, hd⟩ := MOORDERS.dom_ex cs e₀
    obtain ⟨e, he, he1⟩ := MOORDERS.node_ex cs hl ((hin e₁).2 h₁) (MOORDERS.lab.2.1 h3) hd
    have hθ : Lg cs (el r N) e₀ (F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot e₀)) := ⟨w, e₀, rfl, rfl⟩
    exact ⟨e, (hin e).1 he, _, (hLg _).2 hθ, fun β hβ hp hne => MOORDERS.coef_le cs hl hθ hd he he1 ((hLg β).1 hβ) hp hne⟩

theorem unitProof_SEC9X : UNIT_SEC9X := ⟨l98, nmat, l99, l910, l911, c914, latt, l915, l916⟩

end SEC9X
