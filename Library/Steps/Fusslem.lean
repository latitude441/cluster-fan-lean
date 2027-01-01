/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Rotlev
public import Library.Steps.Fusspl

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace FUSSLEM

open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSPL
open scoped TensorProduct

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section Defs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B}

/-! ### The length `ℓ` and the order `≼` of Section 11.8 -/

/-- `Fix(x) ⊆ V`: the fixed vectors of `x` -/
noncomputable def Fx (cs : CoxeterSystem M W) (x : W) : Submodule ℝ (B →₀ ℝ) :=
  LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs x - 1)

/-- `ℓ(x) = n - dim Fix(x)`, `n` the rank -/
noncomputable def ell (cs : CoxeterSystem M W) (x : W) : ℕ := Fintype.card B - Module.finrank ℝ (Fx cs x)

/-- `x ≼ v`: `ℓ(x) + ℓ(x⁻¹ v) = ℓ(v)` -/
def Le (cs : CoxeterSystem M W) (x v : W) : Prop := ell cs x + ell cs (x⁻¹ * v) = ell cs v

/-- the orthogonal complement in `V` -/
def perp (M : CoxeterMatrix B) (U : Submodule ℝ (B →₀ ℝ)) : Submodule ℝ (B →₀ ℝ) where
  carrier := {v | ∀ y ∈ U, F16.CoxeterMatrix.geometricForm M v y = 0}
  add_mem' := fun ha hb y hy => by rw [map_add, LinearMap.add_apply, ha y hy, hb y hy, add_zero]
  zero_mem' := fun y _ => by rw [map_zero, LinearMap.zero_apply]
  smul_mem' := fun c v hv y hy => by rw [map_smul, LinearMap.smul_apply, hv y hy, smul_zero]

/-! ### Places, `m`-labels, the reflections at one time -/

/-- the Coxeter element `γ = c_0 c_1` of the print -/
noncomputable def gam {cs : CoxeterSystem M W} (χ : Bicolouring cs) : W := χ.prod false * χ.prod true

/-- `L = mh + 2` -/
noncomputable def LL {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) : ℤ := (m : ℤ) * χ.order + 2

/-- the reflection `s_x` in `d_x` -/
noncomputable def sx {cs : CoxeterSystem M W} (χ : Bicolouring cs) (x : ℤ × B) : W := F16.rootRefl cs (dv χ x)

/-- `i ↦ i*`: the map of the nodes with `F_h α_i = -α_(i*)` -/
def IsStar {cs : CoxeterSystem M W} (χ : Bicolouring cs) (st : B → B) : Prop :=
  ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)

/-- a set of `m`-labels, given by the set `S` of all lifts of its members: `S` is a set of places and a union of orbits of `sh_m` -/
def IsLab {cs : CoxeterSystem M W} (χ : Bicolouring cs) (st : B → B) (m : ℕ) (S : Set (ℤ × B)) : Prop :=
  ∀ x ∈ S, IsPl χ x ∧ ∀ k : ℤ, shk χ st m k x ∈ S

/-- the lifts in the window `[s, s + L - 1]` -/
def win {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (S : Set (ℤ × B)) (s : ℤ) : Set (ℤ × B) := {x ∈ S | s ≤ x.1 ∧ x.1 ≤ s + LL χ m - 1}

/-- the `m`-labels of `S` are pairwise compatible: `⟨d_y, l_x⟩ = 0` for lifts `x`, `y` of two different `m`-labels with `0 ≤ t_x - t_y ≤ L - 1` -/
def Compat {cs : CoxeterSystem M W} (χ : Bicolouring cs) (st : B → B) (m : ℕ) (S : Set (ℤ × B)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, (∀ k : ℤ, y ≠ shk χ st m k x) → 0 ≤ x.1 - y.1 → x.1 - y.1 ≤ LL χ m - 1 →
    F16.CoxeterMatrix.geometricForm M (dv χ y) (lv χ x) = 0

/-- `B_t`: the reflections `s_a` of the lifts `a ∈ S` at the time `t`; for the set of all places this is `𝒯_t` -/
noncomputable def slot [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (S : Set (ℤ × B)) (t : ℤ) : Finset W :=
  (Set.toFinite {r : W | ∃ a ∈ S, a.1 = t ∧ sx χ a = r}).toFinset

/-- `𝒯_t`: the reflections `s_x` of the places `x` at the time `t` -/
noncomputable def TT [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (t : ℤ) : Finset W := slot χ {x | IsPl χ x} t

/-- `ϖ(X)`: the product of the elements of `X` (used only for sets of commuting elements) -/
noncomputable def vp (X : Finset W) : W := X.toList.prod

/-- `f(s + n - 1) ⋯ f(s + 1) f(s)` -/
def dprod (f : ℤ → W) (s : ℤ) : ℕ → W
  | 0 => 1
  | n + 1 => f (s + n) * dprod f s n

/-- `q_s(B) = ϖ(B_(s+L-1)) ⋯ ϖ(B_(s+1)) ϖ(B_s)` -/
noncomputable def qs [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (S : Set (ℤ × B)) (s : ℤ) : W :=
  dprod (fun t => vp (slot χ S t)) s (m * χ.order + 2)

/-! ### Pairs `(j, w) ∈ ℤ × W`, with the signs of the print -/

/-- the map `θ_p = R^j ∘ w`, `p = (j, w)`, `j ∈ ℤ`, on the vertices, `R` the rotation of the print: `R[x; y] = [x[-1]; -y]`. The rotation `fuR` of the library is
`[x; y] ↦ [x[1]; -y]`, the inverse map, and it has the order `L`; so `R^j` is the power of `fuR` with the exponent `(-j) mod L`. -/
noncomputable def thP {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (p : ℤ × W) : FussVtx B → FussVtx B := rotT χ m (((-p.1) % LL χ m).toNat, p.2)

/-- `ζ = exp(πi/L)` -/
noncomputable def zet {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) : ℂ := Complex.exp (Real.pi * Complex.I / ((m : ℂ) * χ.order + 2))

/-- `A_p z = ζ^(2j) w z` on `V_ℂ = ℂ ⊗ V`, `p = (j, w)` -/
noncomputable def AP (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (p : ℤ × W) : ROTHOM.VC B →ₗ[ℂ] ROTHOM.VC B :=
  (zet χ m ^ (2 * p.1)) • LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs p.2)

/-- `ρ_1(v) ∈ V_ℂ`; `ray χ m false v` is the pair (real part, imaginary part) -/
noncomputable def rho1 {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (v : FussVtx B) : ROTHOM.VC B := (ROTHOM.thE B).symm (ray χ m false v)

/-- `E = { z ∈ Y ⊗ ℂ : w z = exp(-2πi j/L) z for all (j, w) ∈ H }` -/
noncomputable def EP (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (Y : Submodule ℝ (B →₀ ℝ)) (H : Set (ℤ × W)) : Submodule ℂ (ROTHOM.VC B) :=
  Submodule.baseChange ℂ Y ⊓ ⨅ p ∈ H, Module.End.eigenspace (LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs p.2))
    (Complex.exp (-(2 * Real.pi * Complex.I * p.1) / ((m : ℂ) * χ.order + 2)))

end Defs

/-- On `V_ℂ`: `A_p z = z` if and only if `w z = exp(-2πi j/L) z`, for `p = (j, w)`; `p ↦ A_p` is a homomorphism (`A_(p+q) = A_p ∘ A_q`,
`A_(0,1) = 1`); `A_p` depends on `j` modulo `L` only. On the vertices: `θ_(1,1)` is the inverse of `[x; y] ↦ [x[1]; -y]`; `p ↦ θ_p` is a homomorphism; `θ_(0,w) = w`;
`θ_p` depends on `j` modulo `L` only; and `ρ_1(θ_p v) = A_p ρ_1(v)`.

Source. A step towards the fan paper, Theorem 8.1 and Proposition 8.9: the maps theta_p and A_p for the pairs p = (j, w) that the proofs use.

Hand proof. Let L = mh + 2 and zeta = exp(pi i/L), so A_(j,w) z = zeta^(2j) w z. As zeta^(2j) exp(-2 pi i j/L) = 1, A_p z = z means w z = exp(-2 pi i j/L) z. The formula
zeta^(2(j+k)) w u = (zeta^(2j) w)(zeta^(2k) u) shows that p -> A_p is a homomorphism, and zeta^(2L) = 1 shows that A_p depends only on j modulo L.
On the vertices theta_(j,w) = R^j o w, where R^j is the power of the inverse rotation r with exponent -j modulo L. The rotation r has order L on the vertices and commutes with W. So
theta_(1,1) is the inverse of r, p -> theta_p is a homomorphism and depends on j modulo L only, and theta_(0,w) = w. Last, the rotation r moves rho_1(v) by the
angle -2 pi/L, so rho_1(theta_p v) = zeta^(2j) w rho_1(v) = A_p rho_1(v).

Fidelity. This is the content of the two displayed formulas on theta_p and A_p before Lemma 8.4, for each m >= 1 and each pair in Z x W. All statements on theta_p are
on the vertices of the complex; outside this set the maps have no meaning. -/
def MAPS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      ((∀ (p : ℤ × W) (z : ROTHOM.VC B), AP cs χ m p z = z ↔
          LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs p.2) z = Complex.exp (-(2 * Real.pi * Complex.I * p.1) / ((m : ℂ) * χ.order + 2)) • z) ∧
        (∀ p q : ℤ × W, AP cs χ m (p.1 + q.1, p.2 * q.2) = AP cs χ m p ∘ₗ AP cs χ m q) ∧ AP cs χ m (0, 1) = LinearMap.id ∧
        ∀ (j k : ℤ) (w : W), AP cs χ m (j + k * LL χ m, w) = AP cs χ m (j, w)) ∧
      ∀ v ∈ verts (cpfL cs χ m),
      (thP χ m (1, 1) (fuR χ m v) = v ∧ fuR χ m (thP χ m (1, 1) v) = v) ∧
      (∀ p q : ℤ × W, thP χ m q v ∈ verts (cpfL cs χ m) ∧ thP χ m (p.1 + q.1, p.2 * q.2) v = thP χ m p (thP χ m q v)) ∧
      (∀ w : W, thP χ m (0, w) v = fuAct cs w v) ∧
      (∀ (j k : ℤ) (w : W), thP χ m (j + k * LL χ m, w) v = thP χ m (j, w) v) ∧
      ∀ p : ℤ × W, rho1 χ m (thP χ m p v) = AP cs χ m p (rho1 χ m v)

/-- `ker(A_q - 1) = E`; for each face `τ` of `CPF^(m)(W)`, `θ_q`
keeps `τ` if and only if `τ` is a face of `CPF^(m)(W)_Y` that all `θ_p`, `p ∈ H`, keep; and `K = Orb_(θ_q)(CPF^(m)(W))`, with `K` the orbit complex of the `θ_p`, `p ∈ H`, on
`CPF^(m)(W)_Y`.

Source. The fan paper, Lemma 8.4.

Hand proof. For a pair p let A_p = zeta^(2j) w on V_C. The given set H together with the pairs (0, g), g in D, generates a subgroup G of (Z/L) x W. The image of G in the
cyclic group Z/L is cyclic. Let t in G map to a generator, and let D' = {g : (0, g) in G}. So G is generated by t and D'.
Let X be the fixed space of D' in V. There is an element x of W that fixes X pointwise, such that each fixed vector of A_t x is in X (x) C. To find it, take x in the group that fixes X pointwise such that the fixed space
of A_t x has the least dimension. Suppose that a fixed vector z of A_t x is not in X (x) C. The group that fixes X is generated by reflections, so it has a reflection s with a root beta such that s z is not z. Let v be a fixed
vector of A_t x s. The map A_t x keeps the inner product; the products of v = A_t x s v with z = A_t x z and with i z show that v is orthogonal to beta. So s v = v, and v is a fixed vector of A_t x. Hence the fixed space of
A_t x s is contained in that of A_t x, and it does not contain z. Its dimension is smaller, against the choice of x. (The paper finds x another way: it averages a determinant over the group that fixes X, with the exterior powers.)
Put q = t (0, x). On X (x) C we have A_q = A_t. So A_q z = z means: z is fixed by D' and by A_t, that is, by A_p for all p in H and by all g in D. This is
ker(A_q - 1) = E.
For the faces put z_tau = sum of rho_1(v) over v in tau. Then A_p z_tau = z_(theta_p(tau)). The point z_tau is in the relative interior of the cone of tau, and different faces have different cones, so theta_p
keeps tau exactly if A_p z_tau = z_tau. Hence theta_q keeps tau exactly if all theta_p, p in H, and all g in D keep tau. A face contains at most one vertex over each label, so all g in D
keep tau exactly if they fix every point of tau, that is, if all these points are in Y. An orbit complex depends only on the set of the invariant faces, so the two orbit complexes are equal.

Fidelity. A flat is given as the fixed space of an arbitrary set D of elements of W, and this is more general in form than a flat. The condition w Y = Y for the pairs in H is not
needed and is not assumed. The orbit complex on the left is the one of the set of maps {theta_p : p in H}, not of the group they generate; the two have the same invariant faces.
The last sentence of the print is the case Y = V, D empty. -/
def L1129 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ (D : Set W) (H : Set (ℤ × W)), ∃ q : ℤ × W,
      LinearMap.ker (AP cs χ m q - 1) = EP cs χ m (fixSet cs D) H ∧
      (∀ τ ∈ cpfL cs χ m, τ.image (thP χ m q) = τ ↔ τ ∈ cpfmOn cs χ m (fixSet cs D) ∧ ∀ p ∈ H, τ.image (thP χ m p) = τ) ∧
      orbitS (cpfmOn cs χ m (fixSet cs D)) (thP χ m '' H) = orbitS (cpfL cs χ m) {thP χ m q}

/-- Then `ℓ(x) ≤ r`; and if `ℓ(x) = r`, then `b_1, …, b_r` is a basis of the
orthogonal complement of `Fix(x)`. (2) Each `x ∈ W` is a product of `ℓ(x)` reflections.

Source. The fan paper, Lemma 8.11.

Hand proof. l(x) is the codimension of Fix(x), and it is the least number of reflections with product x (Carter). This is the first claim of (1) and the claim (2).
Let x be a product of r reflections with the roots b_1, ..., b_r and l(x) = r. The image of x - 1 is in the span of the b_i, because x v - v is a sum of multiples of the roots. The image has
dimension r and the span has dimension at most r. So they are equal, and the b_i are linearly independent. As x is an isometry, the image of x - 1 is the orthogonal complement of Fix(x).

Fidelity. Same statement. The product is that of a list of roots, in the order of the list. The formal proof uses the image of x - 1, and the print uses the intersection of the hyperplanes;
the two are orthogonal complements of each other. -/
def L1131 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    (∀ (x : W) (l : List (B →₀ ℝ)), (∀ b ∈ l, b ∈ roots cs) → (l.map (F16.rootRefl cs)).prod = x →
      ell cs x ≤ l.length ∧ (ell cs x = l.length →
        LinearIndependent ℝ (fun i : Fin l.length => l.get i) ∧ Submodule.span ℝ (Set.range fun i : Fin l.length => l.get i) = perp M (Fx cs x))) ∧
    ∀ x : W, ∃ l : List (B →₀ ℝ), (∀ b ∈ l, b ∈ roots cs) ∧ (l.map (F16.rootRefl cs)).prod = x ∧ l.length = ell cs x

/-- There is exactly one map `i ↦ i*`. For a set `S` of `m`-labels: each lift has
exactly one shift in each window of length `L`, so the number of the `m`-labels is the number of the lifts in one window, and this set is finite. The elements of `𝒯_t` commute, and
a place at the time `t` is determined by its reflection. -/
def LABELS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      (∃! st : B → B, IsStar χ st) ∧
      (∀ st, IsStar χ st → ∀ S, IsLab χ st m S → ∀ s : ℤ, (win χ m S s).Finite ∧ ∀ x ∈ S, ∃! k : ℤ, shk χ st m k x ∈ win χ m S s) ∧
      ∀ t : ℤ, (∀ r ∈ TT χ t, ∀ r' ∈ TT χ t, Commute r r') ∧ ∀ x x' : ℤ × B, IsPl χ x → IsPl χ x' → x.1 = t → x'.1 = t → sx χ x = sx χ x' → x = x'

/-- (2) A set `S` of `m`-labels is pairwise compatible if and only if
`q_s(S) ≼ γ` and `ℓ(q_s(S)) = |S|`, for each `s ∈ ℤ`. (3) Let `S` be pairwise compatible and `s ≤ t ≤ s + L`. For the lifts `a` in `[s, s + L - 1]`,
`ϖ(S_(t-1)) ⋯ ϖ(S_s) l_a` is `γ l_a` if `t_a < t` and `l_a` if `t_a ≥ t`; and the `l_a` form a basis of `Fix(q_s(S)⁻¹ γ)`.

Source. The fan paper, Lemma 8.12.

Hand proof. (1) For two roots a, b with a different from b and -b, s_b s_a is below gamma in the absolute order exactly if the pairing of a with the weight vector l of b is 0. The case
d_a = d_b or d_a = -d_b is excluded, since then s_b s_a = 1 has length 0. So <d_a, l_b> = 0.
(2) and (3). Take the lifts of S in the window [s, s + L - 1]; each m-label has exactly one lift there. Order their roots by time, the latest first. The product of the reflections in this order is q_s(S), because
the reflections of one time commute.
If S is compatible, then <d_y, l_x> = 0 for each two different lifts x, y in the window with t_y <= t_x. A list of roots with this property has a product below gamma, and its length is the number
of its members. This gives one direction of (2). Conversely, if the product is below gamma and has full length, each product of two members in the same order is below gamma with length 2, so
the pairings are 0; for equal times they are always 0. This is compatibility.
(3) Let x be a lift in the window. The reflections of the times < t applied to l_x: if t_x >= t, all of them fix l_x, since <d_y, l_x> = 0 for t_y <= t_x, y different from x. If t_x < t, those with
t_y <= t_x other than x fix l_x, s_x carries l_x to l_x - d_x = gamma l_x, and the later ones fix gamma l_x, since <d_y, gamma l_x> = -<d_x, l_y> = 0. For t = s + L we get q_s(S) l_x = gamma l_x, so l_x is in
Fix(q_s(S)^(-1) gamma). The l_x are linearly independent, their number is |S| = l(q_s(S)), and dim Fix(q_s(S)^(-1) gamma) = n - l(q_s(S)^(-1) gamma) = n - (n - |S|) = |S|. So they form a basis.

Fidelity. A set of m-labels is given by the set S of all lifts, closed under the shifts, and |S| is the number of the lifts in the window. In (3), t = s + n with 0 <= n <= L. The formal
proof of (2) uses two statements on lists of roots (a list with vanishing pairings has a product below gamma of full length, and the converse); the print proves (2) from (1) and (3). -/
def L1132 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      (∀ a b : ℤ × B, IsPl χ a → IsPl χ b → Le cs (sx χ b * sx χ a) (gam χ) → ell cs (sx χ b * sx χ a) = 2 →
        F16.CoxeterMatrix.geometricForm M (dv χ a) (lv χ b) = 0) ∧
      ∀ st, IsStar χ st → ∀ S, IsLab χ st m S → ∀ s : ℤ,
        (Compat χ st m S ↔ Le cs (qs χ m S s) (gam χ) ∧ ell cs (qs χ m S s) = (win χ m S s).ncard) ∧
        (Compat χ st m S →
          (∀ n : ℕ, (n : ℤ) ≤ LL χ m → ∀ a ∈ win χ m S s, F16.CoxeterSystem.geometricRepresentation cs (dprod (fun t => vp (slot χ S t)) s n) (lv χ a) =
            if a.1 < s + n then F16.CoxeterSystem.geometricRepresentation cs (gam χ) (lv χ a) else lv χ a) ∧
          LinearIndependent ℝ (fun a : win χ m S s => lv χ (a : ℤ × B)) ∧
          Submodule.span ℝ (lv χ '' win χ m S s) = Fx cs ((qs χ m S s)⁻¹ * gam χ))

/-- `ϖ(X) ≼ γ` and `ℓ(ϖ(X)) = |X|` for `X ⊆ 𝒯_t`. -/
def ONETIME : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (t : ℤ) (X : Finset W), X ⊆ TT χ t → Le cs (vp X) (gam χ) ∧ ell cs (vp X) = X.card

/-- There is exactly one family of sets `X_t ⊆ 𝒯_t`, `1 ≤ t ≤ h`, with `v = ϖ(X_1) ϖ(X_2) ⋯ ϖ(X_h)` and `ℓ(v) = ∑ |X_t|`. (The index `i : Fin h` stands for
`t = i + 1`.)

Source. The fan paper, Lemma 8.13.

Hand proof. Conjugation by a fixed element of W carries gamma to the bipartite Coxeter element c of the library, keeps the length, and carries the set of the reflections at the time t, 1 <= t <= h, to the
set T_t of the reflections of the level t. So the claim is a claim on an element below c, with the levels in the reverse order. For the order of the reflections by levels, each element below c has exactly one
factorisation into l(v) reflections that is increasing (Athanasiadis, Brady and Watt). The reflections of one level commute, so an increasing factorisation is the same as a family of sets, one in each level, with
v the product of the products of the sets and l(v) the sum of the numbers of elements. Conjugate back.

Fidelity. Same statement; the index i in Fin h stands for t = i + 1. The existence and uniqueness of the rising factorisation is itself proved in the library, for the levels of a bipartite Coxeter element
(`rising_family`), and not taken from the literature. -/
def L1133 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (v : W), Le cs v (gam χ) →
      ∃! X : Fin χ.order → Finset W, (∀ i, X i ⊆ TT χ ((i : ℕ) + 1 : ℤ)) ∧ v = (List.ofFn fun i => vp (X i)).prod ∧ ell cs v = ∑ i, (X i).card

def UNIT_FUSSLEM : Prop := MAPS ∧ L1129 ∧ L1131 ∧ LABELS ∧ L1132 ∧ ONETIME ∧ L1133

end FUSSLEM

/-! ## Part 1: the length, the lists of roots (Lemma 11.31) -/

namespace FUSSLEM

open F1 F16 F48 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSPL

local notation "σr" => F16.CoxeterSystem.geometricRepresentation
local notation "bM" => F16.CoxeterMatrix.geometricForm

section Len

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

theorem mem_Fx (x : W) (v : B →₀ ℝ) : v ∈ Fx cs x ↔ σr cs x v = v := by
  unfold Fx; rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]

/-- `ℓ` is the reflection length of the library -/
theorem ell_add (x : W) : F48.reflLength cs x + Module.finrank ℝ (Fx cs x) = Fintype.card B := RlApi.reflLength_add_finrank_ker cs x

theorem ell_eq (x : W) : ell cs x = F48.reflLength cs x := by
  have := ell_add cs x; unfold ell; omega

theorem Le_iff (x v : W) : Le cs x v ↔ F48.absLe cs x v := by
  unfold Le; rw [RlApi.absLe_iff, ell_eq, ell_eq, ell_eq]

theorem gam_eq (χ : Bicolouring cs) : gam χ = (P1MKB.swapC χ).prod true * (P1MKB.swapC χ).prod false := by
  rw [P1MKB.swapC_prod, P1MKB.swapC_prod]; rfl

theorem range_perp (x : W) : LinearMap.range (σr cs x - LinearMap.id) = perp M (Fx cs x) := by
  have h1 : LinearMap.range (σr cs x - LinearMap.id) ≤ perp M (Fx cs x) := by
    rintro _ ⟨v, rfl⟩ y hy
    have hy' := (mem_Fx cs x y).1 hy
    rw [LinearMap.sub_apply, LinearMap.id_apply, map_sub, LinearMap.sub_apply]
    nth_rewrite 1 [← hy']
    rw [F16.Glue.geometricForm_geometricRepresentation, sub_self]
  have h0 : ∀ f, f ∈ perp M (Fx cs x) → f ∈ Fx cs x → f = 0 := by
    intro f hf hf'
    by_contra hne
    have := F16.Glue.geometricForm_pos cs f hne
    rw [hf f hf'] at this
    exact lt_irrefl _ this
  refine le_antisymm h1 fun v hv => ?_
  have hdis : Disjoint (LinearMap.range (σr cs x - LinearMap.id)) (Fx cs x) := by
    rw [Submodule.disjoint_def]
    exact fun f hf hf' => h0 f (h1 hf) hf'
  have hdim : Module.finrank ℝ (LinearMap.range (σr cs x - LinearMap.id)) + Module.finrank ℝ (Fx cs x) = Module.finrank ℝ (B →₀ ℝ) := by
    have h3 : Fx cs x = LinearMap.ker (σr cs x - LinearMap.id) := rfl
    rw [h3]; exact LinearMap.finrank_range_add_finrank_ker _
  have htop := Submodule.eq_top_of_disjoint _ _ hdim.ge hdis
  obtain ⟨r, hr, f, hf, hrf⟩ := Submodule.mem_sup.1 (htop ▸ (Submodule.mem_top : v ∈ (⊤ : Submodule ℝ (B →₀ ℝ))))
  have hf0 : f = 0 := by
    refine h0 f ?_ hf
    have : f = v - r := by rw [← hrf]; abel
    rw [this]; exact sub_mem hv (h1 hr)
  rw [← hrf, hf0, add_zero]; exact hr

theorem list_refl (l : List (B →₀ ℝ)) (hl : ∀ b ∈ l, b ∈ roots cs) : ∀ t ∈ l.map (F16.rootRefl cs), cs.IsReflection t := by
  intro t ht
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ht
  exact RootApi.isReflection_rootRefl cs (hl b hb)

theorem list_roots (ts : List W) (h : ∀ t ∈ ts, cs.IsReflection t) : ∃ l : List (B →₀ ℝ), (∀ b ∈ l, b ∈ roots cs) ∧ l.map (F16.rootRefl cs) = ts := by
  induction ts with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons t ts ih =>
    obtain ⟨l, h1, h2⟩ := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    obtain ⟨r, hr, hrt⟩ := RootApi.exists_root_of_isReflection cs (h t List.mem_cons_self)
    refine ⟨r :: l, ?_, by rw [List.map_cons, hrt, h2]⟩
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hr
    · exact h1 b hb

theorem prove_1131 : L1131 := by
  intro B W _ _ M _ _ cs hI
  constructor
  · rintro x l hl rfl
    have h1 : F48.reflLength cs (l.map (F16.rootRefl cs)).prod ≤ l.length := by
      have := RlApi.reflLength_le_length cs _ (list_refl cs l hl)
      rwa [List.length_map] at this
    refine ⟨by rw [ell_eq]; exact h1, fun h => ?_⟩
    rw [ell_eq, RlApi.reflLength_eq_finrank] at h
    have h2 := RT.range_le_span cs l hl
    have e : {a : B →₀ ℝ | a ∈ l} = Set.range fun i : Fin l.length => l.get i := by
      ext a; rw [Set.mem_ofPred_eq, List.mem_iff_get]; rfl
    rw [e] at h2
    have h3 : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin l.length => l.get i)) ≤ l.length := by
      have := finrank_range_le_card (R := ℝ) (fun i : Fin l.length => l.get i)
      rwa [Fintype.card_fin] at this
    have h4 := Submodule.eq_of_le_of_finrank_le h2 (by omega)
    constructor
    · rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
      change _ = Module.finrank ℝ (Submodule.span ℝ _)
      rw [← h4, h]
    · rw [← h4, range_perp]
  · intro x
    obtain ⟨ts, h1, h2, h3⟩ := RlApi.exists_list_reflLength cs x
    obtain ⟨l, h4, h5⟩ := list_roots cs ts h2
    refine ⟨l, h4, by rw [h5, h3], ?_⟩
    rw [ell_eq, ← h1, ← h5, List.length_map]

end Len

/-! ## Part 2: places, windows, lists of places (Lemma 11.32) -/

section Pl

open F18 HXRF F16.Glue P1MK HXR3EVENAux

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hI : IsIrreducible M) (χ : Bicolouring cs)

/-- the factor of the library with the exchanged colouring -/
noncomputable abbrev QQ : CoxFactor := CoxFactor.mk B M W cs (P1MKB.swapC χ) hI

theorem dv_root (x : ℤ × B) : dv χ x ∈ roots cs := ⟨_, _, rfl⟩

include hI in
theorem lv_step {x : ℤ × B} (hx : IsPl χ x) : lv χ x - σr cs (gam χ) (lv χ x) = dv χ x := by
  have hx' := (Pl_iff (QQ cs hI χ) (χ := χ) rfl x).1 hx
  have h := d_l (QQ cs hI χ) hx'
  have h2 := l_gam (QQ cs hI χ) x
  rw [h2] at h
  rw [gam_eq, lv_eq (QQ cs hI χ) (χ := χ) rfl (m := 1) le_rfl, dv_eq (QQ cs hI χ) (χ := χ) rfl]
  exact h.symm

include hI in
theorem xv_dv {x : ℤ × B} (hx : IsPl χ x) : xv (P1MKB.swapC χ) (dv χ x) = lv χ x := by
  rw [F44.Bridge.xv_eq_iff, ← gam_eq]; exact lv_step cs hI χ hx

include hI in
theorem orth {x y : ℤ × B} (ht : x.1 = y.1) (hne : x ≠ y) : bM M (dv χ x) (lv χ y) = 0 := by
  have h2 : bM M (simpleRoot x.2) (TWM.fundW M y.2) = 0 := by
    have h := bf_om (QQ cs hI χ) x.2 y.2
    rw [ite_eq_right (fun h => hne (Prod.ext ht h))] at h
    rw [fund_eq (QQ cs hI χ) (χ := χ) rfl (m := 1) le_rfl]
    exact h
  unfold dv lv
  rw [ht, F16.Glue.geometricForm_geometricRepresentation, h2]

theorem sx_conj (x : ℤ × B) : sx χ x = Fw χ x.1 * cs.simple x.2 * (Fw χ x.1)⁻¹ := by
  unfold sx dv
  rw [RootApi.rootRefl_conj cs (F16.Glue.simpleRoot_mem_roots cs x.2), RootApi.rootRefl_simpleRoot]

theorem sx_comm {x y : ℤ × B} (hx : IsPl χ x) (hy : IsPl χ y) (ht : x.1 = y.1) : Commute (sx χ x) (sx χ y) := by
  rw [sx_conj, sx_conj, ht]
  have h : Commute (cs.simple x.2) (cs.simple y.2) := χ.comm _ _ (by unfold IsPl at hx hy; rw [hx, hy, ht])
  have key : ∀ a b f : W, f * a * f⁻¹ * (f * b * f⁻¹) = f * (a * b) * f⁻¹ := fun a b f => by group
  change _ * _ = _ * _
  rw [key, key, h.eq]

include hI in
theorem sx_inj {x y : ℤ × B} (ht : x.1 = y.1) (h : sx χ x = sx χ y) : x = y := by
  rcases RootApi.rootRefl_inj cs (dv_root cs χ x) (dv_root cs χ y) h with h1 | h1
  · by_contra hne
    have h2 := orth cs hI χ ht hne
    have h3 := bf_om (QQ cs hI χ) y.2 y.2
    rw [ite_eq_left rfl] at h3
    rw [h1] at h2
    unfold dv lv at h2
    rw [F16.Glue.geometricForm_geometricRepresentation, fund_eq (QQ cs hI χ) (χ := χ) rfl (m := 1) le_rfl] at h2
    have : (1 / 2 : ℝ) = 0 := h3.symm.trans h2
    norm_num at this
  · exfalso
    have h2 : bM M (dv χ x) (lv χ y) = -(1 / 2) := by
      have h3 := bf_om (QQ cs hI χ) y.2 y.2
      rw [ite_eq_left rfl] at h3
      rw [h1, map_neg, LinearMap.neg_apply]
      unfold dv lv
      rw [F16.Glue.geometricForm_geometricRepresentation, fund_eq (QQ cs hI χ) (χ := χ) rfl (m := 1) le_rfl]
      exact congrArg Neg.neg h3
    by_cases hne : x = y
    · subst hne
      have h4 : dv χ x = 0 := by
        have h5 : (2 : ℝ) • dv χ x = 0 := by rw [two_smul]; nth_rewrite 1 [h1]; abel
        exact (smul_eq_zero.1 h5).resolve_left two_ne_zero
      exact F16.Glue.root_ne_zero cs (dv_root cs χ x) h4
    · rw [orth cs hI χ ht hne] at h2; norm_num at h2

theorem mem_slot (S : Set (ℤ × B)) (t : ℤ) (r : W) : r ∈ slot χ S t ↔ ∃ a ∈ S, a.1 = t ∧ sx χ a = r := by
  unfold slot; rw [Set.Finite.mem_toFinset]; rfl

theorem vp_list {X : Finset W} (hc : ∀ s ∈ X, ∀ t ∈ X, Commute s t) (l : List W) (hl : l.Nodup) (h : ∀ x, x ∈ l ↔ x ∈ X) : l.prod = vp X := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  exact RT.pi_of_list hc l hl h

/-- the roots of the places of `C` at the times `s, …, s + n - 1`, latest first -/
noncomputable def lp (C : Finset (ℤ × B)) (s : ℤ) : ℕ → List (B →₀ ℝ)
  | 0 => []
  | n + 1 => ((C.filter fun x => x.1 = s + n).toList.map (dv χ)) ++ lp C s n

variable {C : Finset (ℤ × B)} {s : ℤ}

theorem mem_lp (hC : ∀ x ∈ C, s ≤ x.1) {n : ℕ} {a : B →₀ ℝ} : a ∈ lp cs χ C s n ↔ ∃ x ∈ C, x.1 < s + n ∧ dv χ x = a := by
  induction n with
  | zero =>
    simp only [lp, List.not_mem_nil, false_iff]
    rintro ⟨x, hx, h, _⟩; have := hC x hx; push_cast at h; omega
  | succ n ih =>
    rw [lp, List.mem_append, ih, List.mem_map]
    simp only [Finset.mem_toList, Finset.mem_filter]
    constructor
    · rintro (⟨x, ⟨h1, h2⟩, h3⟩ | ⟨x, h1, h2, h3⟩)
      · exact ⟨x, h1, by push_cast; omega, h3⟩
      · exact ⟨x, h1, by push_cast; omega, h3⟩
    · rintro ⟨x, h1, h2, h3⟩
      push_cast at h2
      rcases (show x.1 = s + n ∨ x.1 < s + n by omega) with h | h
      · exact Or.inl ⟨x, ⟨h1, h⟩, h3⟩
      · exact Or.inr ⟨x, h1, h, h3⟩

theorem lp_root (n : ℕ) : ∀ a ∈ lp cs χ C s n, a ∈ roots cs := by
  induction n with
  | zero => intro a ha; simp [lp] at ha
  | succ n ih =>
    intro a ha
    rw [lp, List.mem_append, List.mem_map] at ha
    rcases ha with ⟨x, _, rfl⟩ | ha
    · exact dv_root cs χ x
    · exact ih a ha

theorem lp_split (a b : ℕ) : ∃ H, lp cs χ C s (a + b) = H ++ lp cs χ C s a := by
  induction b with
  | zero => exact ⟨[], by simp⟩
  | succ b ih => obtain ⟨H, hH⟩ := ih; exact ⟨_ ++ H, by rw [← add_assoc, lp, hH, List.append_assoc]⟩

theorem lp_len (hC : ∀ x ∈ C, s ≤ x.1) (n : ℕ) : (lp cs χ C s n).length = (C.filter fun x => x.1 < s + n).card := by
  classical
  induction n with
  | zero =>
    rw [lp, List.length_nil, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx; have := hC x hx; push_cast; omega
  | succ n ih =>
    rw [lp, List.length_append, List.length_map, Finset.length_toList, ih, ← Finset.card_union_of_disjoint]
    · congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; push_cast
      constructor
      · rintro (⟨h, h'⟩ | ⟨h, h'⟩) <;> exact ⟨h, by omega⟩
      · rintro ⟨h, h'⟩
        rcases (show x.1 = s + n ∨ x.1 < s + n by omega) with h2 | h2
        · exact Or.inl ⟨h, h2⟩
        · exact Or.inr ⟨h, h2⟩
    · rw [Finset.disjoint_filter]; intro x _ h1 h2; omega

include hI in
theorem lp_prod (hP : ∀ x ∈ C, IsPl χ x) (n : ℕ) :
    ((lp cs χ C s n).map (F16.rootRefl cs)).prod = dprod (fun t => vp (slot χ (C : Set (ℤ × B)) t)) s n := by
  induction n with
  | zero => simp [lp, dprod]
  | succ n ih =>
    rw [lp, List.map_append, List.prod_append, ih, dprod]
    congr 1
    rw [List.map_map]
    apply vp_list
    · intro r hr t ht
      obtain ⟨a, ha, h1, rfl⟩ := (mem_slot cs χ _ _ _).1 hr
      obtain ⟨b, hb, h2, rfl⟩ := (mem_slot cs χ _ _ _).1 ht
      exact sx_comm cs χ (hP a ha) (hP b hb) (h1.trans h2.symm)
    · refine List.Nodup.map_on ?_ (Finset.nodup_toList _)
      intro x hx y hy h
      have hx := Finset.mem_filter.1 (Finset.mem_toList.1 hx); have hy := Finset.mem_filter.1 (Finset.mem_toList.1 hy)
      exact sx_inj cs hI χ (hx.2.trans hy.2.symm) h
    · intro r
      rw [mem_slot]
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_coe, Function.comp, and_assoc]
      rfl

/-- compatible places of one window -/
def Cm (C : Finset (ℤ × B)) : Prop := ∀ x ∈ C, ∀ y ∈ C, x ≠ y → x.1 ≤ y.1 → bM M (dv χ x) (lv χ y) = 0

include hI in
theorem lp_pair (hC : ∀ x ∈ C, s ≤ x.1) (hP : ∀ x ∈ C, IsPl χ x) (hc : Cm cs χ C) (n : ℕ) :
    (lp cs χ C s n).Pairwise fun a b => bM M (xv (P1MKB.swapC χ) a) b = 0 := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    rw [lp, List.pairwise_append]
    refine ⟨?_, ih, ?_⟩
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ (Finset.nodup_toList _)
      intro x y hx hy hne
      have hx := Finset.mem_filter.1 (Finset.mem_toList.1 hx); have hy := Finset.mem_filter.1 (Finset.mem_toList.1 hy)
      rw [xv_dv cs hI χ (hP x hx.1), F16.Glue.geometricForm_comm]
      exact hc y hy.1 x hx.1 (Ne.symm hne) (hy.2.trans hx.2.symm).le
    · intro a ha b hb
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      have hx := Finset.mem_filter.1 (Finset.mem_toList.1 hx)
      obtain ⟨y, hy, h1, rfl⟩ := (mem_lp cs χ hC).1 hb
      rw [xv_dv cs hI χ (hP x hx.1), F16.Glue.geometricForm_comm]
      exact hc y hy x hx.1 (fun h => by rw [h] at h1; omega) (by omega)

include hI in
theorem cm_of (hC : ∀ x ∈ C, s ≤ x.1) (hP : ∀ x ∈ C, IsPl χ x) {N : ℕ} (hN : ∀ x ∈ C, x.1 < s + N)
    (h : (lp cs χ C s N).Pairwise fun a b => bM M (xv (P1MKB.swapC χ) a) b = 0) : Cm cs χ C := by
  intro x hx y hy hne hle
  rcases hle.eq_or_lt with h1 | h1
  · exact orth cs hI χ h1 hne
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, y.1 = s + n := ⟨(y.1 - s).toNat, by have := hC y hy; omega⟩
    have h3 := hN y hy
    have h4 : n + 1 ≤ N := by omega
    obtain ⟨H, hH⟩ := lp_split cs χ (C := C) (s := s) (n + 1) (N - (n + 1))
    rw [show n + 1 + (N - (n + 1)) = N by omega] at hH
    rw [hH, List.pairwise_append, lp, List.pairwise_append] at h
    have := h.2.1.2.2 (dv χ y) (List.mem_map.2 ⟨y, Finset.mem_toList.2 (Finset.mem_filter.2 ⟨hy, hn⟩), rfl⟩) (dv χ x) ((mem_lp cs χ hC).2 ⟨x, hx, by omega, rfl⟩)
    rwa [xv_dv cs hI χ (hP y hy), F16.Glue.geometricForm_comm] at this

include hI in
/-- a set of places in a window is compatible if and only if the product is below `γ` and has full length -/
theorem cm_iff (hC : ∀ x ∈ C, s ≤ x.1) (hP : ∀ x ∈ C, IsPl χ x) {N : ℕ} (hN : ∀ x ∈ C, x.1 < s + N) :
    Cm cs χ C ↔ Le cs (dprod (fun t => vp (slot χ (C : Set (ℤ × B)) t)) s N) (gam χ) ∧
      ell cs (dprod (fun t => vp (slot χ (C : Set (ℤ × B)) t)) s N) = C.card := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  have hlen : (lp cs χ C s N).length = C.card := by
    rw [lp_len cs χ hC, Finset.filter_true_of_mem hN]
  rw [Le_iff, ell_eq, gam_eq, ← lp_prod cs hI χ hP N, ← hlen]
  constructor
  · intro hc; exact Bw39.bw39 cs (P1MKB.swapC χ) _ (lp_root cs χ N) (lp_pair cs hI χ hC hP hc N)
  · rintro ⟨h3, h4⟩
    exact cm_of cs hI χ hC hP hN (RT.list_pair (lp_root cs χ N) h3 h4)

include hI in
/-- the action of a part of the product -/
theorem act_part (hC : ∀ x ∈ C, s ≤ x.1) (hP : ∀ x ∈ C, IsPl χ x) (hc : Cm cs χ C) (n : ℕ) {x : ℤ × B} (hx : x ∈ C) :
    σr cs (dprod (fun t => vp (slot χ (C : Set (ℤ × B)) t)) s n) (lv χ x) = if x.1 < s + n then σr cs (gam χ) (lv χ x) else lv χ x := by
  rw [← lp_prod cs hI χ hP n]
  split_ifs with h1
  · have := Bw39.fix_xv cs (P1MKB.swapC χ) _ (lp_root cs χ n) (lp_pair cs hI χ hC hP hc n) _ ((mem_lp cs χ hC).2 ⟨x, hx, h1, rfl⟩)
    rwa [xv_dv cs hI χ (hP x hx), ← gam_eq] at this
  · apply Bw39.prod_fix_of_perp cs _ (lp_root cs χ n)
    intro b hb
    obtain ⟨y, hy, h3, rfl⟩ := (mem_lp cs χ hC).1 hb
    exact hc y hy x hx (fun h => by rw [h] at h3; exact h1 h3) (by omega)

end Pl

end FUSSLEM

namespace FUSSLEM

open F1 F16 F48 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSPL

local notation "σr" => F16.CoxeterSystem.geometricRepresentation
local notation "bM" => F16.CoxeterMatrix.geometricForm

section Lab

open F18 HXRF F16.Glue P1MK HXR3EVENAux

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hI : IsIrreducible M) (χ : Bicolouring cs)

/-- the node map `i ↦ i*` of the library -/
noncomputable abbrev pp : B → B := pe (QQ cs hI χ)

theorem star_pp : IsStar χ (pp cs hI χ) := by
  intro i
  have h := FZ_h (QQ cs hI χ) 0
  rw [zero_add, show FZ (QQ cs hI χ) 0 = 1 by unfold FZ; simp, one_mul] at h
  rw [Fw_eq (QQ cs hI χ) (χ := χ) rfl, ← hh_order (QQ cs hI χ) (χ := χ) rfl, h]
  have h2 := pe_spec (QQ cs hI χ) i
  rw [eo_apply] at h2
  exact neg_eq_iff_eq_neg.1 h2

theorem star_unique {st : B → B} (h : IsStar χ st) : st = pp cs hI χ := by
  funext i
  have h1 := (h i).symm.trans (star_pp cs hI χ i)
  exact N3Mixed.simple_inj' (QQ cs hI χ) (neg_inj.1 h1)

variable (m : ℕ)

/-- the shifts of the library -/
theorem shk_Q (k : ℤ) (x : ℤ × B) : shk χ (pp cs hI χ) m k x = shQ (QQ cs hI χ) m k x := shk_eq (QQ cs hI χ) (χ := χ) rfl k x

theorem shk_fst (st : B → B) (k : ℤ) (x : ℤ × B) : (shk χ st m k x).1 = x.1 + k * LL χ m := rfl

theorem shk_shk (a b : ℤ) (x : ℤ × B) : shk χ (pp cs hI χ) m a (shk χ (pp cs hI χ) m b x) = shk χ (pp cs hI χ) m (a + b) x := by
  rw [shk_Q, shk_Q, shk_Q]; exact sh_sh (QQ cs hI χ) a b x

theorem shk_zero (x : ℤ × B) : shk χ (pp cs hI χ) m 0 x = x := by rw [shk_Q]; exact sh_zero (QQ cs hI χ) x

theorem LL_pos : 0 < LL χ m := by unfold LL; positivity

theorem win_ex (s t : ℤ) : ∃ k : ℤ, s ≤ t + k * LL χ m ∧ t + k * LL χ m ≤ s + LL χ m - 1 := by
  have hL := LL_pos cs χ m
  refine ⟨-((t - s) / LL χ m), ?_⟩
  have h1 := Int.emod_add_mul_ediv (t - s) (LL χ m)
  have h2 := Int.emod_nonneg (t - s) hL.ne'
  have h3 := Int.emod_lt_of_pos (t - s) hL
  constructor <;> nlinarith

theorem win_k {s t k : ℤ} (h1 : s ≤ t ∧ t ≤ s + LL χ m - 1) (h2 : s ≤ t + k * LL χ m ∧ t + k * LL χ m ≤ s + LL χ m - 1) : k = 0 := by
  have hL := LL_pos cs χ m
  by_contra hk
  rcases lt_or_gt_of_ne hk with h | h
  · have : k * LL χ m ≤ -1 * LL χ m := mul_le_mul_of_nonneg_right (by omega) hL.le
    omega
  · have : 1 * LL χ m ≤ k * LL χ m := mul_le_mul_of_nonneg_right (by omega) hL.le
    omega

theorem win_fin (S : Set (ℤ × B)) (s : ℤ) : (win χ m S s).Finite := by
  refine ((Set.finite_Icc s (s + LL χ m - 1)).prod (Set.finite_univ (α := B))).subset ?_
  rintro x ⟨-, h1, h2⟩
  exact ⟨⟨h1, h2⟩, Set.mem_univ _⟩

theorem prove_labels : LABELS := by
  intro B W _ _ M _ _ cs hI χ m hm
  refine ⟨⟨pp cs hI χ, star_pp cs hI χ, fun st h => star_unique cs hI χ h⟩, ?_, ?_⟩
  · intro st hst S hS s
    obtain rfl := star_unique cs hI χ hst
    refine ⟨win_fin cs χ m S s, fun x hx => ?_⟩
    obtain ⟨k, hk⟩ := win_ex cs χ m s x.1
    refine ⟨k, ⟨(hS x hx).2 k, hk⟩, ?_⟩
    rintro k' ⟨-, h1⟩
    rw [shk_fst] at h1
    have h2 : s ≤ (x.1 + k * LL χ m) + (k' - k) * LL χ m ∧ (x.1 + k * LL χ m) + (k' - k) * LL χ m ≤ s + LL χ m - 1 := by
      rw [show (x.1 + k * LL χ m) + (k' - k) * LL χ m = x.1 + k' * LL χ m by ring]; exact h1
    have := win_k cs χ m hk h2
    omega
  · intro t
    constructor
    · intro r hr r' hr'
      obtain ⟨a, ha, h1, rfl⟩ := (mem_slot cs χ _ _ _).1 hr
      obtain ⟨b, hb, h2, rfl⟩ := (mem_slot cs χ _ _ _).1 hr'
      exact sx_comm cs χ ha hb (h1.trans h2.symm)
    · intro x x' _ _ h1 h2 h
      exact sx_inj cs hI χ (h1.trans h2.symm) h

/-- pairings of two shifted places -/
theorem pair_kk (k : ℤ) (x y : ℤ × B) :
    bM M (dv χ (shk χ (pp cs hI χ) m k x)) (lv χ (shk χ (pp cs hI χ) m k y)) = 0 ↔ bM M (dv χ x) (lv χ y) = 0 := by
  have h := pair_sh_sh (QQ cs hI χ) (m := m) k x y
  rw [shk_Q, shk_Q, dv_eq (QQ cs hI χ) (χ := χ) rfl, dv_eq (QQ cs hI χ) (χ := χ) rfl, lv_eq (QQ cs hI χ) (χ := χ) rfl (m := 1) le_rfl,
    lv_eq (QQ cs hI χ) (χ := χ) rfl (m := 1) le_rfl]
  exact h

theorem pair_1 {x y : ℤ × B} (hx : IsPl χ x) (hy : IsPl χ y) :
    bM M (dv χ y) (lv χ (shk χ (pp cs hI χ) m 1 x)) = 0 ↔ bM M (dv χ x) (lv χ y) = 0 := by
  have h := pair_sh (QQ cs hI χ) (m := m) ((Pl_iff (QQ cs hI χ) (χ := χ) rfl x).1 hx) ((Pl_iff (QQ cs hI χ) (χ := χ) rfl y).1 hy)
  rw [shk_Q, dv_eq (QQ cs hI χ) (χ := χ) rfl, dv_eq (QQ cs hI χ) (χ := χ) rfl, lv_eq (QQ cs hI χ) (χ := χ) rfl (m := 1) le_rfl,
    lv_eq (QQ cs hI χ) (χ := χ) rfl (m := 1) le_rfl]
  exact h

/-- the lifts in a window as a finite set -/
noncomputable def wf (S : Set (ℤ × B)) (s : ℤ) : Finset (ℤ × B) := (win_fin cs χ m S s).toFinset

theorem mem_wf {S : Set (ℤ × B)} {s : ℤ} {x : ℤ × B} : x ∈ wf cs χ m S s ↔ x ∈ S ∧ s ≤ x.1 ∧ x.1 ≤ s + LL χ m - 1 := by
  unfold wf; rw [Set.Finite.mem_toFinset]; rfl

/-- pairwise compatible `m`-labels and compatible places of one window -/
theorem compat_iff {S : Set (ℤ × B)} (hS : IsLab χ (pp cs hI χ) m S) (s : ℤ) : Compat χ (pp cs hI χ) m S ↔ Cm cs χ (wf cs χ m S s) := by
  have hL := LL_pos cs χ m
  constructor
  · intro h x hx y hy hne hle
    obtain ⟨hx1, hx2⟩ := (mem_wf cs χ m).1 hx
    obtain ⟨hy1, hy2⟩ := (mem_wf cs χ m).1 hy
    refine h y hy1 x hx1 (fun k hk => hne ?_) (by omega) (by omega)
    have h3 := hx2
    rw [hk, shk_fst] at h3
    obtain rfl := win_k cs χ m hy2 h3
    rw [hk, shk_zero]
  · intro h x hx y hy hne h0 h1
    obtain ⟨k, hk⟩ := win_ex cs χ m s y.1
    rw [← pair_kk cs hI χ m k]
    set y' := shk χ (pp cs hI χ) m k y with hy'
    have hyS : y' ∈ S := (hS y hy).2 k
    have hyw : y' ∈ wf cs χ m S s := (mem_wf cs χ m).2 ⟨hyS, hk⟩
    have ht : y'.1 = y.1 + k * LL χ m := rfl
    have hxk : (shk χ (pp cs hI χ) m k x).1 = x.1 + k * LL χ m := rfl
    by_cases hw : x.1 + k * LL χ m ≤ s + LL χ m - 1
    · refine h y' hyw (shk χ (pp cs hI χ) m k x) ((mem_wf cs χ m).2 ⟨(hS x hx).2 k, by rw [hxk]; omega⟩) (fun he => hne 0 ?_) (by rw [hxk]; omega)
      have := congrArg (shk χ (pp cs hI χ) m (-k)) he
      rw [hy', shk_shk, shk_shk, neg_add_cancel, shk_zero, shk_zero] at this
      rw [shk_zero, this]
    · have hx' : shk χ (pp cs hI χ) m k x = shk χ (pp cs hI χ) m 1 (shk χ (pp cs hI χ) m (k - 1) x) := by rw [shk_shk]; congr 1; ring
      have hxS := (hS x hx).2 (k - 1)
      have hf : (shk χ (pp cs hI χ) m (k - 1) x).1 = x.1 + k * LL χ m - LL χ m := by rw [shk_fst]; ring
      rw [hx', pair_1 cs hI χ m (hS _ hxS).1 (hS _ hyS).1]
      refine h _ ((mem_wf cs χ m).2 ⟨hxS, by rw [hf]; omega⟩) y' hyw (fun he => hne (-1) ?_) (by rw [hf]; omega)
      have := congrArg (shk χ (pp cs hI χ) m (-k)) he
      rw [hy', shk_shk, shk_shk, neg_add_cancel, shk_zero, show -k + (k - 1) = -1 by ring] at this
      exact this.symm

/-- in the window the slots of `S` are those of its lifts in the window -/
theorem qs_wf (S : Set (ℤ × B)) (s : ℤ) (n : ℕ) (hn : (n : ℤ) ≤ LL χ m) :
    dprod (fun t => vp (slot χ S t)) s n = dprod (fun t => vp (slot χ (wf cs χ m S s : Set (ℤ × B)) t)) s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    push_cast at hn
    rw [dprod, dprod, ih (by omega)]
    congr 2
    ext r
    rw [mem_slot, mem_slot]
    constructor
    · rintro ⟨a, ha, h1, h2⟩; exact ⟨a, Finset.mem_coe.2 ((mem_wf cs χ m).2 ⟨ha, by omega⟩), h1, h2⟩
    · rintro ⟨a, ha, h1, h2⟩; exact ⟨a, ((mem_wf cs χ m).1 (Finset.mem_coe.1 ha)).1, h1, h2⟩

theorem ell_gam : ell cs (gam χ) = Fintype.card B := by rw [ell_eq, gam_eq]; exact Ncc.reflLength_cox cs _

theorem prove_1132 : L1132 := by
  intro B W _ _ M _ _ cs hI χ m hm
  classical
  constructor
  · intro a b ha hb h1 h2
    rw [Le_iff, gam_eq] at h1
    rw [ell_eq] at h2
    have hra := dv_root cs χ a
    have hrb := dv_root cs χ b
    have hne : dv χ a ≠ dv χ b := by
      intro h
      unfold sx at h2
      rw [h, RootApi.rootRefl_mul_self cs hrb, RlApi.reflLength_one] at h2; omega
    have hneg : dv χ a ≠ -dv χ b := by
      intro h
      unfold sx at h2
      rw [h, RootApi.rootRefl_neg cs hrb, RootApi.rootRefl_mul_self cs hrb, RlApi.reflLength_one] at h2; omega
    have h3 := (Ec.ec cs (P1MKB.swapC χ) (dv χ a) (dv χ b) hra hrb hne hneg).1 h1
    rwa [xv_dv cs hI χ hb, F16.Glue.geometricForm_comm] at h3
  · intro st hst S hS s
    obtain rfl := star_unique cs hI χ hst
    set C := wf cs χ m S s with hCdef
    have hC : ∀ x ∈ C, s ≤ x.1 := fun x hx => ((mem_wf cs χ m).1 hx).2.1
    have hP : ∀ x ∈ C, IsPl χ x := fun x hx => (hS x ((mem_wf cs χ m).1 hx).1).1
    have hcast : ((m * χ.order + 2 : ℕ) : ℤ) = LL χ m := by unfold LL; push_cast; ring
    have hN : ∀ x ∈ C, x.1 < s + (m * χ.order + 2 : ℕ) := fun x hx => by have := ((mem_wf cs χ m).1 hx).2.2; rw [hcast]; omega
    have hq : qs χ m S s = dprod (fun t => vp (slot χ (C : Set (ℤ × B)) t)) s (m * χ.order + 2) := qs_wf cs χ m S s _ hcast.le
    have hcard : (win χ m S s).ncard = C.card := Set.ncard_eq_toFinset_card _ (win_fin cs χ m S s)
    have hiff : Compat χ (pp cs hI χ) m S ↔ Le cs (qs χ m S s) (gam χ) ∧ ell cs (qs χ m S s) = (win χ m S s).ncard := by
      rw [compat_iff cs hI χ m hS s, hcard, hq]; exact cm_iff cs hI χ hC hP hN
    refine ⟨hiff, fun hcomp => ?_⟩
    have hc := (compat_iff cs hI χ m hS s).1 hcomp
    have hact : ∀ n : ℕ, (n : ℤ) ≤ LL χ m → ∀ a ∈ win χ m S s, σr cs (dprod (fun t => vp (slot χ S t)) s n) (lv χ a) =
        if a.1 < s + n then σr cs (gam χ) (lv χ a) else lv χ a := by
      intro n hn a ha
      rw [qs_wf cs χ m S s n hn]
      exact act_part cs hI χ hC hP hc n ((mem_wf cs χ m).2 ha)
    have hli : LinearIndependent ℝ (fun a : win χ m S s => lv χ (a : ℤ × B)) := by
      have hCmp : FUSSPL.Cmp χ m s C := ⟨fun x hx => ⟨hP x hx, hC x hx, by have := ((mem_wf cs χ m).1 hx).2.2; unfold LL at this; omega⟩, hc⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, h7⟩ := FUSSPL.unitProof_FUSSPL B W M cs hI χ m hm
      have h8 := (h7 s C hCmp).2
      exact h8.comp (fun a : win χ m S s => (⟨a, (mem_wf cs χ m).2 a.2⟩ : C)) fun a b hab => Subtype.ext (congrArg (fun z : C => (z : ℤ × B)) hab)
    refine ⟨hact, hli, ?_⟩
    obtain ⟨h1, h2⟩ := hiff.1 hcomp
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      rintro _ ⟨a, ha, rfl⟩
      have h3 := hact (m * χ.order + 2) hcast.le a ha
      have h4 := ha.2.2
      rw [ite_eq_left (by rw [hcast]; omega)] at h3
      change lv χ a ∈ Fx cs _
      rw [mem_Fx, F16.Glue.geometricRepresentation_mul_apply, ← h3]
      exact F16.Glue.geometricRepresentation_inv_apply_apply cs _ _
    · have h5 : Module.finrank ℝ (Submodule.span ℝ (lv χ '' win χ m S s)) = (win χ m S s).ncard := by
        let _ : Fintype (win χ m S s) := (win_fin cs χ m S s).fintype
        have h6 := finrank_span_eq_card hli
        rw [Set.ncard_eq_toFinset_card' (win χ m S s), Set.toFinset_card, ← h6, Set.image_eq_range]
      unfold Le at h1
      rw [ell_gam] at h1
      have h7 := ell_add cs ((qs χ m S s)⁻¹ * gam χ)
      rw [← ell_eq] at h7
      rw [h5]; omega

theorem prove_onetime : ONETIME := by
  intro B W _ _ M _ _ cs hI χ t X hX
  classical
  have h1 : ∀ r : W, ∃ a : ℤ × B, r ∈ X → IsPl χ a ∧ a.1 = t ∧ sx χ a = r := by
    intro r
    by_cases h : r ∈ X
    · obtain ⟨a, ha⟩ := (mem_slot cs χ _ _ _).1 (hX h); exact ⟨a, fun _ => ha⟩
    · have hne : Nonempty (ℤ × B) := by
        by_contra hne
        have : IsEmpty B := ⟨fun b => hne ⟨(0, b)⟩⟩
        obtain ⟨b⟩ := hI.1
        exact this.false b
      exact ⟨hne.some, fun h' => absurd h' h⟩
  choose ρ hρ using h1
  have hm : ∀ r ∈ X.toList, r ∈ X := fun r hr => Finset.mem_toList.1 hr
  have e1 : (X.toList.map fun r => dv χ (ρ r)).map (F16.rootRefl cs) = X.toList := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id X.toList]
    exact List.map_congr_left fun r hr => (hρ r (hm r hr)).2.2
  have h2 := Bw39.bw39 cs (P1MKB.swapC χ) (X.toList.map fun r => dv χ (ρ r)) (by
    intro a ha; obtain ⟨r, _, rfl⟩ := List.mem_map.mp ha; exact dv_root cs χ _) (by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ X.nodup_toList
    intro r r' hr hr' hne
    obtain ⟨a1, a2, a3⟩ := hρ r (hm r hr)
    obtain ⟨b1, b2, b3⟩ := hρ r' (hm r' hr')
    rw [xv_dv cs hI χ a1, F16.Glue.geometricForm_comm]
    exact orth cs hI χ (b2.trans a2.symm) fun h => hne (by rw [← a3, ← b3, h]))
  rw [e1, List.length_map, Finset.length_toList] at h2
  rw [Le_iff, ell_eq, gam_eq]
  exact h2

end Lab

/-! ## Part 3: the increasing factorisation (Lemma 11.33) -/

section Fact

open F18 HXRF F16.Glue P1MK HXR3EVENAux

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hI : IsIrreducible M) (χ : Bicolouring cs)

noncomputable def cj (r : W) : W := χ.prod false * r * (χ.prod false)⁻¹

theorem cj_inj : Function.Injective (cj cs χ) := fun a b h => by unfold cj at h; exact mul_left_cancel (mul_right_cancel h)

theorem cj_mul (a b : W) : cj cs χ (a * b) = cj cs χ a * cj cs χ b := by unfold cj; group

theorem cj_len (a : W) : F48.reflLength cs (cj cs χ a) = F48.reflLength cs a := RlApi.reflLength_conj cs _ _

theorem cj_gam : cj cs χ (gam χ) = RT.cox χ := by
  unfold cj gam
  rw [← mul_assoc, F44.Bridge.prod_mul_self cs χ false, one_mul, inv_eq_of_mul_eq_one_right (F44.Bridge.prod_mul_self cs χ false)]

theorem cj_vp {X : Finset W} (hc : ∀ s ∈ X, ∀ t ∈ X, Commute s t) [DecidableEq W] : vp (X.image (cj cs χ)) = cj cs χ (vp X) := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  have h := RT.pi_conj X hc (χ.prod false)
  unfold cj
  refine Eq.trans ?_ h
  unfold vp RT.pi
  congr!

include hI in
theorem cj_TT [Fintype W] [DecidableEq W] (t : ℕ) : (TT χ (t : ℤ)).image (cj cs χ) = RT.Ts χ t := by
  classical
  have hL := F44.OptApi.levelsL1_at cs hI χ
  have h2 : 2 ≤ χ.order := F59.Orb.order_ge_two (CoxFactor.mk B M W cs χ hI)
  have hk : ∀ x : ℤ × B, N3Mixed.dd (QQ cs hI χ) x = σr cs (χ.prod false) (dv χ x) := by
    intro x
    unfold N3Mixed.dd N3Mixed.kp
    rw [← dv_eq (QQ cs hI χ) (χ := χ) rfl, pr_K (QQ cs hI χ) (χ := χ) rfl]
    rfl
  have hr : ∀ x : ℤ × B, F16.rootRefl cs (N3Mixed.dd (QQ cs hI χ) x) = cj cs χ (sx χ x) := by
    intro x; rw [hk, RootApi.rootRefl_conj cs (dv_root cs χ x)]; rfl
  ext r
  rw [Finset.mem_image]
  constructor
  · rintro ⟨r, hr', rfl⟩
    obtain ⟨⟨t', i⟩, ha, h1, rfl⟩ := (mem_slot cs χ _ _ _).1 hr'
    dsimp only at h1; subst h1
    rw [← hr]
    have := N3Mixed.s_mem' (QQ cs hI χ) (χ := χ) rfl hL h2 t i ((Pl_iff (QQ cs hI χ) (χ := χ) rfl _).1 ha)
    convert this
  · intro h
    obtain ⟨i, h1, h3⟩ := N3Mixed.s_sur' (QQ cs hI χ) (χ := χ) rfl hL h2 t r (by convert h)
    refine ⟨sx χ ((t : ℤ), i), (mem_slot cs χ _ _ _).2 ⟨_, (Pl_iff (QQ cs hI χ) (χ := χ) rfl _).2 h1, rfl, rfl⟩, ?_⟩
    rw [← hr]; exact h3

theorem rpr_rev {n : ℕ} (y : Fin n → W) : RT.rpr y = (List.ofFn fun i => y (Fin.rev i)).prod := by
  unfold RT.rpr
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_reverse, List.length_ofFn] at h1
    rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
    congr 1
    ext
    simp only [List.length_ofFn, Fin.val_rev]
    omega

theorem cj_list (l : List W) : cj cs χ l.prod = (l.map (cj cs χ)).prod := by
  induction l with
  | nil => unfold cj; simp
  | cons a l ih => rw [List.prod_cons, cj_mul, ih, List.map_cons, List.prod_cons]

theorem prove_1133 : L1133 := by
  intro B W _ _ M _ _ cs hI χ v hv
  classical
  let _ : Fintype W := Fintype.ofFinite W
  have hL := F44.OptApi.levelsL1_at cs hI χ
  have h2 : 2 ≤ χ.order := F59.Orb.order_ge_two (CoxFactor.mk B M W cs χ hI)
  have hv' : F48.absLe cs (cj cs χ v) (RT.cox χ) := by
    rw [Le_iff, RlApi.absLe_iff] at hv
    rw [RlApi.absLe_iff, ← cj_gam]
    have e : (cj cs χ v)⁻¹ * cj cs χ (gam χ) = cj cs χ (v⁻¹ * gam χ) := by unfold cj; group
    rw [e, cj_len, cj_len, cj_len, hv]
  have hrev : ∀ i : Fin χ.order, χ.order - (Fin.rev i : ℕ) = (i : ℕ) + 1 := fun i => by rw [Fin.val_rev]; have := i.2; omega
  have hTT : ∀ i : Fin χ.order, (TT χ ((i : ℕ) + 1 : ℤ)).image (cj cs χ) = RT.Ts χ (χ.order - (Fin.rev i : ℕ)) := by
    intro i; rw [hrev, ← cj_TT cs hI χ]; push_cast; rfl
  have hcomm : ∀ {t : ℤ} {X : Finset W}, X ⊆ TT χ t → ∀ r ∈ X, ∀ r' ∈ X, Commute r r' := by
    intro t X hX r hr r' hr'
    obtain ⟨a, ha, h1, rfl⟩ := (mem_slot cs χ _ _ _).1 (hX hr)
    obtain ⟨b, hb, h2, rfl⟩ := (mem_slot cs χ _ _ _).1 (hX hr')
    exact sx_comm cs χ ha hb (h1.trans h2.symm)
  obtain ⟨Y, ⟨hY1, hY2, hY3⟩, hYu⟩ := RT.rising_family (cs := cs) hL h2 hv'
  -- the family of the print and the family of the library
  have key : ∀ X : Fin χ.order → Finset W, (∀ i, X i ⊆ TT χ ((i : ℕ) + 1 : ℤ)) →
      (((RT.rpr fun j => RT.pi ((X (Fin.rev j)).image (cj cs χ))) = cj cs χ v ↔ v = (List.ofFn fun i => vp (X i)).prod) ∧
        ∑ j, ((X (Fin.rev j)).image (cj cs χ)).card = ∑ i, (X i).card) := by
    intro X hX
    constructor
    · rw [rpr_rev]
      have e : (List.ofFn fun i : Fin χ.order => RT.pi ((X (Fin.rev (Fin.rev i))).image (cj cs χ))) = (List.ofFn fun i => vp (X i)).map (cj cs χ) := by
        rw [List.map_ofFn]
        congr 1
        funext i
        rw [Fin.rev_rev]
        exact cj_vp cs χ (hcomm (hX i))
      rw [e, ← cj_list]
      exact ⟨fun h => (cj_inj cs χ h).symm, fun h => by rw [← h]⟩
    · rw [← Equiv.sum_comp Fin.revPerm fun i => (X i).card]
      exact Finset.sum_congr rfl fun j _ => Finset.card_image_of_injective _ (cj_inj cs χ)
  let X : Fin χ.order → Finset W := fun i => (TT χ ((i : ℕ) + 1 : ℤ)).filter fun r => cj cs χ r ∈ Y (Fin.rev i)
  have hX1 : ∀ i, X i ⊆ TT χ ((i : ℕ) + 1 : ℤ) := fun i => Finset.filter_subset _ _
  have hXY : (fun j => (X (Fin.rev j)).image (cj cs χ)) = Y := by
    funext j
    ext r
    rw [Finset.mem_image]
    constructor
    · rintro ⟨r', hr', rfl⟩
      have := (Finset.mem_filter.1 hr').2
      rwa [Fin.rev_rev] at this
    · intro hr
      have h3 := hY1 j hr
      have h4 := hTT (Fin.rev j)
      rw [Fin.rev_rev] at h4
      rw [← h4, Finset.mem_image] at h3
      obtain ⟨r', hr', rfl⟩ := h3
      exact ⟨r', Finset.mem_filter.2 ⟨hr', by rw [Fin.rev_rev]; exact hr⟩, rfl⟩
  have hXj : ∀ j, (X (Fin.rev j)).image (cj cs χ) = Y j := fun j => congrFun hXY j
  refine ⟨X, ⟨hX1, ?_, ?_⟩, ?_⟩
  · refine (key X hX1).1.1 ?_
    simp only [hXj]; exact hY2
  · rw [← (key X hX1).2, ell_eq, ← cj_len cs χ v, ← hY3]
    simp only [hXj]
  · rintro X' ⟨h3, h4, h5⟩
    have h6 := hYu (fun j => (X' (Fin.rev j)).image (cj cs χ)) ⟨?_, (key X' h3).1.2 h4, ?_⟩
    · funext i
      have h7 := congrFun h6 (Fin.rev i)
      rw [Fin.rev_rev, ← hXj, Fin.rev_rev] at h7
      exact Finset.image_injective (cj_inj cs χ) h7
    · intro j
      have h7 := hTT (Fin.rev j)
      rw [Fin.rev_rev] at h7
      rw [← h7]
      exact Finset.image_subset_image (h3 _)
    · rw [(key X' h3).2, cj_len, ← ell_eq, h5]

end Fact

end FUSSLEM

/-! ## Part 4: one pair for a set of pairs (Lemma 11.29) -/

namespace FUSSLEM

open F1 F16 F48 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSPL
open scoped TensorProduct

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

local notation "σr" => F16.CoxeterSystem.geometricRepresentation
local notation "bM" => F16.CoxeterMatrix.geometricForm

section One

open F18 HXRF F16.Glue P1MK

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hI : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ)

theorem rotL_per (θ : ℝ) (k : ℤ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : rotL B (θ + k * (2 * Real.pi)) z = rotL B θ z := by
  rw [rotL_apply, rotL_apply, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem rotL_zero (z : (B →₀ ℝ) × (B →₀ ℝ)) : rotL B 0 z = z := by rw [rotL_apply]; simp

theorem rotL_inv (θ : ℝ) (z z' : (B →₀ ℝ) × (B →₀ ℝ)) : rotL B θ z = z' ↔ z = rotL B (-θ) z' := by
  constructor
  · rintro rfl; rw [← rotL_add, neg_add_cancel, rotL_zero]
  · rintro rfl; rw [← rotL_add, add_neg_cancel, rotL_zero]

theorem wL_rotL (w : W) (θ : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : wL cs w (rotL B θ z) = rotL B θ (wL cs w z) := by
  rw [N3Mixed.wL_app, N3Mixed.wL_app, rotL_apply, rotL_apply]
  simp only [map_sub, map_add, map_smul]

/-- the angle of `j` -/
noncomputable def an (j : ℝ) : ℝ := 2 * Real.pi * j / ((m : ℝ) * (χ.order : ℝ) + 2)

theorem den_pos : (0 : ℝ) < (m : ℝ) * (χ.order : ℝ) + 2 := by positivity

theorem an_add (a b : ℝ) : an cs χ m (a + b) = an cs χ m a + an cs χ m b := by unfold an; ring
theorem an_neg (a : ℝ) : an cs χ m (-a) = -an cs χ m a := by unfold an; ring

theorem an_LL (k : ℤ) : an cs χ m (((k * LL χ m : ℤ)) : ℝ) = k * (2 * Real.pi) := by
  have h := den_pos cs χ m
  unfold an LL; push_cast; field_simp

theorem an_mod {a b : ℤ} (h : a ≡ b [ZMOD LL χ m]) (z : (B →₀ ℝ) × (B →₀ ℝ)) : rotL B (an cs χ m a) z = rotL B (an cs χ m b) z := by
  obtain ⟨k, hk⟩ := h.symm.dvd
  have : a = b + k * LL χ m := by rw [mul_comm]; omega
  rw [this, Int.cast_add, an_add, an_LL, rotL_per]

/-- the exponent of the library rotation for `j ∈ ℤ` -/
noncomputable def np (j : ℤ) : ℕ := ((-j) % LL χ m).toNat

theorem np_mod (j : ℤ) : ((np cs χ m j : ℕ) : ℤ) ≡ -j [ZMOD LL χ m] := by
  unfold np
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (LL_pos cs χ m).ne')]
  exact Int.mod_modEq _ _

theorem nat_mod {a b : ℕ} (h : (a : ℤ) ≡ b [ZMOD LL χ m]) : a % (m * χ.order + 2) = b % (m * χ.order + 2) := by
  have e : LL χ m = ((m * χ.order + 2 : ℕ) : ℤ) := by unfold LL; push_cast; ring
  rw [e] at h
  exact Int.natCast_modEq_iff.1 h

/-- the pair `(a, w)`, `a ∈ ℕ` an exponent of the library rotation, fixes the vector `z` -/
def fixN (p : ℕ × W) (z : (B →₀ ℝ) × (B →₀ ℝ)) : Prop := wL cs p.2 z = rotL B (an cs χ m p.1) z

theorem fixN_mod {a b : ℕ} (h : (a : ℤ) ≡ b [ZMOD LL χ m]) (w : W) (z : (B →₀ ℝ) × (B →₀ ℝ)) : fixN cs χ m (a, w) z ↔ fixN cs χ m (b, w) z := by
  unfold fixN
  have := an_mod cs χ m h z
  push_cast at this
  dsimp only; rw [this]

theorem fixN_zero (g : W) (z : (B →₀ ℝ) × (B →₀ ℝ)) : fixN cs χ m (0, g) z ↔ σr cs g z.1 = z.1 ∧ σr cs g z.2 = z.2 := by
  unfold fixN
  dsimp only
  rw [Nat.cast_zero, show an cs χ m 0 = 0 by unfold an; simp, rotL_zero, N3Mixed.wL_app, Prod.ext_iff]

theorem fixN_mul {p q : ℕ × W} {z : (B →₀ ℝ) × (B →₀ ℝ)} (hp : fixN cs χ m p z) (hq : fixN cs χ m q z) : fixN cs χ m (p.1 + q.1, p.2 * q.2) z := by
  unfold fixN at hp hq ⊢
  dsimp only
  rw [N3Mixed.wL_mul, hq, wL_rotL, hp, ← rotL_add, Nat.cast_add, an_add, add_comm]

include hI in
/-- the members of `ℤ/L × W` that fix a vector form a subgroup -/
theorem exists_stz (z : (B →₀ ℝ) × (B →₀ ℝ)) :
    ∃ S : Subgroup (ROTLEV.GM (QQ cs hI χ) χ m), ∀ q, q ∈ S ↔ fixN cs χ m (ROTLEV.toP (QQ cs hI χ) q) z := by
  classical
  have hmul : ∀ a b : ROTLEV.GM (QQ cs hI χ) χ m, fixN cs χ m (ROTLEV.toP (QQ cs hI χ) a) z → fixN cs χ m (ROTLEV.toP (QQ cs hI χ) b) z →
      fixN cs χ m (ROTLEV.toP (QQ cs hI χ) (a * b)) z := by
    intro a b ha hb
    have hval : (ROTLEV.toP (QQ cs hI χ) (a * b)).1 = ((ROTLEV.toP (QQ cs hI χ) a).1 + (ROTLEV.toP (QQ cs hI χ) b).1) % (m * χ.order + 2) := by
      unfold ROTLEV.toP
      rw [Prod.fst_mul, toAdd_mul, ZMod.val_add]
    have e2 : ROTLEV.toP (QQ cs hI χ) (a * b) =
        (((ROTLEV.toP (QQ cs hI χ) a).1 + (ROTLEV.toP (QQ cs hI χ) b).1) % (m * χ.order + 2), (ROTLEV.toP (QQ cs hI χ) a).2 * (ROTLEV.toP (QQ cs hI χ) b).2) := Prod.ext hval rfl
    rw [e2]
    have e : LL χ m = ((m * χ.order + 2 : ℕ) : ℤ) := by unfold LL; push_cast; ring
    have h3 := fixN_mul cs χ m ha hb
    generalize (ROTLEV.toP (QQ cs hI χ) a).1 + (ROTLEV.toP (QQ cs hI χ) b).1 = n at h3 ⊢
    generalize (ROTLEV.toP (QQ cs hI χ) a).2 * (ROTLEV.toP (QQ cs hI χ) b).2 = u at h3 ⊢
    refine (fixN_mod cs χ m ?_ u z).2 h3
    rw [e]
    exact Int.natCast_modEq_iff.2 (Nat.mod_modEq _ _)
  have hone : fixN cs χ m (ROTLEV.toP (QQ cs hI χ) (1 : ROTLEV.GM (QQ cs hI χ) χ m)) z := by
    have e : ROTLEV.toP (QQ cs hI χ) (1 : ROTLEV.GM (QQ cs hI χ) χ m) = (0, 1) := ROTLEV.toP_one (QQ cs hI χ) 1
    rw [e, fixN_zero]
    exact ⟨F16.Glue.geometricRepresentation_one_apply cs _, F16.Glue.geometricRepresentation_one_apply cs _⟩
  let S : Submonoid (ROTLEV.GM (QQ cs hI χ) χ m) := { carrier := {q | fixN cs χ m (ROTLEV.toP (QQ cs hI χ) q) z}, mul_mem' := fun {a b} ha hb => hmul a b ha hb, one_mem' := hone }
  have hinv : ∀ a ∈ S, a⁻¹ ∈ S := by
    intro a ha
    have : NeZero (m * χ.order + 2) := ⟨by omega⟩
    have hf : Finite (ROTLEV.GM (QQ cs hI χ) χ m) := by
      have : Finite (Multiplicative (ZMod (m * χ.order + 2))) := Finite.of_equiv _ Multiplicative.ofAdd
      exact Finite.instProd
    obtain ⟨n, hn⟩ : ∃ n : ℕ, a ^ n = a⁻¹ := by
      have h1 := orderOf_pos a
      refine ⟨orderOf a - 1, eq_inv_of_mul_eq_one_left ?_⟩
      rw [← pow_succ, Nat.sub_add_cancel h1, pow_orderOf_eq_one]
    rw [← hn]; exact S.pow_mem ha n
  exact ⟨{ S with inv_mem' := fun {a} ha => hinv a ha }, fun q => Iff.rfl⟩

include hI in
/-- **the linear part**: one pair has the common fixed vectors of a set of pairs -/
theorem core (H : Set (ℕ × W)) : ∃ q : ℕ × W, ∀ z : (B →₀ ℝ) × (B →₀ ℝ), fixN cs χ m q z ↔ ∀ p ∈ H, fixN cs χ m p z := by
  classical
  let K : Subgroup (ROTLEV.GM (QQ cs hI χ) χ m) := Subgroup.closure (ROTLEV.ofP (QQ cs hI χ) χ m '' H)
  obtain ⟨t, -, ht⟩ := ROTLEV.div_gen K
  let D : Set W := {g | ((1, g) : ROTLEV.GM (QQ cs hI χ) χ m) ∈ K}
  obtain ⟨x, hx, hsol⟩ := N3Mixed.exists_p cs D (ROTLEV.toP (QQ cs hI χ) t).2 (an cs χ m ((ROTLEV.toP (QQ cs hI χ) t).1 : ℕ))
  refine ⟨((ROTLEV.toP (QQ cs hI χ) t).1, (ROTLEV.toP (QQ cs hI χ) t).2 * x), fun z => ?_⟩
  obtain ⟨S, hS⟩ := exists_stz cs hI χ m z
  have h1 : (∀ p ∈ H, fixN cs χ m p z) ↔ K ≤ S := by
    rw [Subgroup.closure_le]
    have e : ∀ q : ℕ × W, ROTLEV.ofP (QQ cs hI χ) χ m q ∈ S ↔ fixN cs χ m q z := fun q => by
      rw [hS]
      refine fixN_mod cs χ m ?_ q.2 z
      have e : LL χ m = ((m * χ.order + 2 : ℕ) : ℤ) := by unfold LL; push_cast; ring
      rw [e]
      refine Int.natCast_modEq_iff.2 ?_
      unfold ROTLEV.ofP
      dsimp only
      rw [toAdd_ofAdd, ZMod.val_natCast]
      exact Nat.mod_modEq _ _
    constructor
    · rintro h _ ⟨q, hq, rfl⟩; exact (e q).2 (h q hq)
    · intro h q hq; exact (e q).1 (h ⟨q, hq, rfl⟩)
  have hD : (∀ g : W, ((1, g) : ROTLEV.GM (QQ cs hI χ) χ m) ∈ K → ((1, g) : ROTLEV.GM (QQ cs hI χ) χ m) ∈ S) ↔ z.1 ∈ N3Mixed.flatOf cs D ∧ z.2 ∈ N3Mixed.flatOf cs D := by
    rw [N3Mixed.mem_flat, N3Mixed.mem_flat, ← forall₂_and]
    refine forall₂_congr fun g _ => ?_
    rw [hS]
    have e : ROTLEV.toP (QQ cs hI χ) ((1, g) : ROTLEV.GM (QQ cs hI χ) χ m) = (0, g) := ROTLEV.toP_one (QQ cs hI χ) g
    rw [e, fixN_zero]
  have hxz : z.1 ∈ N3Mixed.flatOf cs D → z.2 ∈ N3Mixed.flatOf cs D → (fixN cs χ m ((ROTLEV.toP (QQ cs hI χ) t).1, (ROTLEV.toP (QQ cs hI χ) t).2 * x) z ↔
      fixN cs χ m (ROTLEV.toP (QQ cs hI χ) t) z) := by
    intro h3 h4
    unfold fixN
    dsimp only
    rw [N3Mixed.wL_mul, show wL cs x z = z by rw [N3Mixed.wL_app, hx _ h3, hx _ h4]]
  rw [h1, ht S, hD, hS t]
  constructor
  · intro h
    have h3 := hsol z h
    exact ⟨h3, (hxz h3.1 h3.2).1 h⟩
  · rintro ⟨h3, h4⟩; exact (hxz h3.1 h3.2).2 h4

variable (hm : 1 ≤ m)

include hI hm in
/-- **the faces**: a map keeps a face if and only if it fixes the sum of the rays of the face -/
theorem keep_iff (p : ℕ × W) {s : Finset (FussVtx B)} (hs : s ∈ cpfL cs χ m) :
    s.image (rotT χ m p) = s ↔ fixN cs χ m p (∑ v ∈ s, ray χ m false v) := by
  have hvert : ∀ v ∈ s, v ∈ verts (cpfL cs χ m) := fun v hv => face_vert (QQ cs hI χ) (χ := χ) rfl hm hs hv
  have hinj : Set.InjOn (rotT χ m p) s := fun a ha b hb hab => ROTLEV.rot_injOn (QQ cs hI χ) (χ := χ) rfl hm p (hvert a ha) (hvert b hb) hab
  have key : rotL B (an cs χ m p.1) (∑ v ∈ s.image (rotT χ m p), ray χ m false v) = wL cs p.2 (∑ v ∈ s, ray χ m false v) := by
    rw [Finset.sum_image fun a ha b hb hab => hinj ha hb hab, map_sum, map_sum]
    exact Finset.sum_congr rfl fun v hv => ray_row (QQ cs hI χ) (χ := χ) rfl hm p (hvert v hv)
  unfold fixN
  rw [← key]
  constructor
  · intro h; rw [h]
  · intro h
    have h1 : ∑ v ∈ s.image (rotT χ m p), ray χ m false v = ∑ v ∈ s, ray χ m false v := by
      have := (rotL_inv _ _ _).1 h
      rwa [← rotL_add, neg_add_cancel, rotL_zero] at this
    have h2 : s.image (rotT χ m p) ∈ cpfL cs χ m := FCHSIXW.rot_face (QQ cs hI χ) (χ := χ) rfl hm p hs
    exact Finset.Subset.antisymm (N3Mixed.fanP cs hI χ m hm _ h2 _ hs h1) (N3Mixed.fanP cs hI χ m hm _ hs _ h2 h1.symm)

/-! ### The complex spaces -/

theorem thE_same (x : ROTHOM.VC B) : ROTHOM.thE B x = N3Mixed.thE B x := rfl

theorem thE_exp (θ : ℝ) (x : ROTHOM.VC B) : ROTHOM.thE B (Complex.exp (θ * Complex.I) • x) = rotL B θ (ROTHOM.thE B x) := N3Mixed.thE_mul θ x

theorem mem_base (Y : Submodule ℝ (B →₀ ℝ)) (z : ROTHOM.VC B) : z ∈ Submodule.baseChange ℂ Y ↔ (ROTHOM.thE B z).1 ∈ Y ∧ (ROTHOM.thE B z).2 ∈ Y := by
  constructor
  · intro h
    unfold Submodule.baseChange at h
    obtain ⟨t, rfl⟩ := h
    induction t using TensorProduct.inductionOn with
    | tmul c y =>
      rw [LinearMap.baseChange_tmul, ROTHOM.thE_tmul]
      exact ⟨Y.smul_mem _ y.2, Y.smul_mem _ y.2⟩
    | add a b ha hb =>
      rw [map_add, map_add]
      exact ⟨Y.add_mem ha.1 hb.1, Y.add_mem ha.2 hb.2⟩
  · rintro ⟨h1, h2⟩
    have e : z = (1 : ℂ) ⊗ₜ[ℝ] (ROTHOM.thE B z).1 + Complex.I ⊗ₜ[ℝ] (ROTHOM.thE B z).2 := by
      apply (ROTHOM.thE B).injective
      rw [map_add, ROTHOM.thE_tmul, ROTHOM.thE_tmul]
      simp
    rw [e]
    exact add_mem (Submodule.tmul_mem_baseChange_of_mem _ h1) (Submodule.tmul_mem_baseChange_of_mem _ h2)

theorem thE_wL (w : W) (x : ROTHOM.VC B) : ROTHOM.thE B (LinearMap.baseChange ℂ (σr cs w) x) = wL cs w (ROTHOM.thE B x) := by
  let _ : Fintype W := Fintype.ofFinite W
  exact N3Mixed.thE_w w x

/-- the vectors with `w x = exp(-2πi j/L) x` in the real picture -/
theorem fixZ_iff (j : ℤ) (w : W) (x : (B →₀ ℝ) × (B →₀ ℝ)) : wL cs w x = rotL B (-an cs χ m j) x ↔ fixN cs χ m (np cs χ m j, w) x := by
  unfold fixN
  have h := an_mod cs χ m (np_mod cs χ m j) x
  rw [Int.cast_neg, an_neg, Int.cast_natCast] at h
  dsimp only; rw [h]

theorem mem_EP (Y : Submodule ℝ (B →₀ ℝ)) (H : Set (ℤ × W)) (z : ROTHOM.VC B) : z ∈ EP cs χ m Y H ↔
    ((ROTHOM.thE B z).1 ∈ Y ∧ (ROTHOM.thE B z).2 ∈ Y) ∧ ∀ p ∈ H, fixN cs χ m (np cs χ m p.1, p.2) (ROTHOM.thE B z) := by
  unfold EP
  rw [Submodule.mem_inf, mem_base]
  refine and_congr_right fun _ => ?_
  simp only [Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
  refine forall₂_congr fun p _ => ?_
  have e : Complex.exp (-(2 * Real.pi * Complex.I * p.1) / ((m : ℂ) * χ.order + 2)) = Complex.exp (((-an cs χ m p.1 : ℝ) : ℂ) * Complex.I) := by
    congr 1; unfold an; push_cast; ring
  rw [e, ← fixZ_iff, ← thE_wL, ← thE_exp, (ROTHOM.thE B).injective.eq_iff]

theorem AP_thE (p : ℤ × W) (z : ROTHOM.VC B) : ROTHOM.thE B (AP cs χ m p z) = rotL B (an cs χ m p.1) (wL cs p.2 (ROTHOM.thE B z)) := by
  have e : zet χ m ^ (2 * p.1) = Complex.exp ((an cs χ m p.1 : ℝ) * Complex.I) := by
    unfold zet; rw [← Complex.exp_int_mul]; congr 1; unfold an; push_cast; ring
  unfold AP
  rw [LinearMap.smul_apply, e, thE_exp, thE_wL]

theorem mem_kerA (p : ℤ × W) (z : ROTHOM.VC B) : z ∈ LinearMap.ker (AP cs χ m p - 1) ↔ fixN cs χ m (np cs χ m p.1, p.2) (ROTHOM.thE B z) := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero, ← (ROTHOM.thE B).injective.eq_iff, AP_thE, rotL_inv, fixZ_iff]

end One

theorem prove_1129 : L1129 := by
  intro B W _ _ M _ _ cs hI χ m hm D H
  classical
  let H0 : Set (ℕ × W) := (fun p : ℤ × W => (np cs χ m p.1, p.2)) '' H
  let HH : Set (ℕ × W) := (fun g : W => ((0 : ℕ), g)) '' D ∪ H0
  obtain ⟨q0, hq0⟩ := core cs hI χ m HH
  have hnp : ((np cs χ m (-(q0.1 : ℤ)) : ℕ) : ℤ) ≡ q0.1 [ZMOD LL χ m] := by have := np_mod cs χ m (-(q0.1 : ℤ)); rwa [neg_neg] at this
  have hfix : ∀ z, fixN cs χ m (np cs χ m (-(q0.1 : ℤ)), q0.2) z ↔ (∀ g ∈ D, σr cs g z.1 = z.1 ∧ σr cs g z.2 = z.2) ∧ ∀ p ∈ H, fixN cs χ m (np cs χ m p.1, p.2) z := by
    intro z
    rw [fixN_mod cs χ m hnp q0.2 z, hq0 z]
    constructor
    · intro h
      exact ⟨fun g hg => (fixN_zero cs χ m g z).1 (h _ (Or.inl ⟨g, hg, rfl⟩)), fun p hp => h _ (Or.inr ⟨p, hp, rfl⟩)⟩
    · rintro ⟨h1, h2⟩ _ (⟨g, hg, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact (fixN_zero cs χ m g z).2 (h1 g hg)
      · exact h2 p hp
  have hface : ∀ τ ∈ cpfL cs χ m, τ.image (thP χ m (-(q0.1 : ℤ), q0.2)) = τ ↔ τ ∈ cpfmOn cs χ m (fixSet cs D) ∧ ∀ p ∈ H, τ.image (thP χ m p) = τ := by
    intro τ hτ
    have h1 := keep_iff cs hI χ m hm (np cs χ m (-(q0.1 : ℤ)), q0.2) hτ
    change τ.image (rotT χ m (np cs χ m (-(q0.1 : ℤ)), q0.2)) = τ ↔ _
    rw [h1, hfix]
    have h2 := FUSSRED.mem_on (QQ cs hI χ) (χ := χ) rfl hm D τ
    refine Iff.trans (and_congr ?_ ?_) (and_congr_left' (Iff.symm h2))
    · rw [and_iff_right (show τ ∈ cpfL cs χ m from hτ)]
      constructor
      · rintro h _ ⟨g, hg, rfl⟩
        exact (keep_iff cs hI χ m hm (0, g) hτ).2 ((fixN_zero cs χ m g _).2 (h g hg))
      · intro h g hg
        exact (fixN_zero cs χ m g _).1 ((keep_iff cs hI χ m hm (0, g) hτ).1 (h _ ⟨g, hg, rfl⟩))
    · exact forall₂_congr fun p _ => (keep_iff cs hI χ m hm (np cs χ m p.1, p.2) hτ).symm
  refine ⟨(-(q0.1 : ℤ), q0.2), ?_, hface, ?_⟩
  · ext z
    rw [mem_kerA, hfix, mem_EP, ROTLEV.mem_fix, ROTLEV.mem_fix, ← forall₂_and]
  · have e : thP χ m '' H = rotT χ m '' H0 := by rw [Set.image_image]; rfl
    have h3 := ROTLEV.on_all (QQ cs hI χ) (χ := χ) rfl hm D H0
    rw [e]
    refine h3.trans (ROTHOM.orbitS_congr fun τ hτ => ?_)
    have h4 := hface τ hτ
    rw [FUSSRED.mem_on (QQ cs hI χ) (χ := χ) rfl hm D τ, and_iff_right (show τ ∈ cpfL cs χ m from hτ)] at h4
    refine Iff.trans ?_ (Iff.trans h4.symm ?_)
    · constructor
      · intro h
        exact ⟨by rintro _ ⟨g, hg, rfl⟩; exact h _ ⟨_, Or.inl ⟨g, hg, rfl⟩, rfl⟩, fun p hp => h _ ⟨_, Or.inr ⟨p, hp, rfl⟩, rfl⟩⟩
      · rintro ⟨h1, h2⟩ _ ⟨_, (⟨g, hg, rfl⟩ | ⟨p, hp, rfl⟩), rfl⟩
        · exact h1 _ ⟨g, hg, rfl⟩
        · exact h2 p hp
    · exact ROTCM.inv_singleton.symm

/-! ### The three facts on `A_p` -/

section APfacts

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]

theorem LLc (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) : ((m : ℂ) * χ.order + 2) ≠ 0 := by
  have h : ((m * χ.order + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  push_cast at h; exact h

theorem zet_ne (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) : zet χ m ≠ 0 := Complex.exp_ne_zero _

/-- `ζ^(2j) exp(-2πi j/L) = 1` -/
theorem zet_exp (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (j : ℤ) :
    zet χ m ^ (2 * j) * Complex.exp (-(2 * Real.pi * Complex.I * j) / ((m : ℂ) * χ.order + 2)) = 1 := by
  unfold zet
  rw [← Complex.exp_int_mul, ← Complex.exp_add, ← Complex.exp_zero]
  congr 1; push_cast; ring

/-- `ζ^(2L) = 1` -/
theorem zet_per (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) : zet χ m ^ (2 * LL χ m) = 1 := by
  unfold zet LL
  rw [← Complex.exp_int_mul, ← Complex.exp_two_pi_mul_I]
  congr 1
  have h := LLc cs χ m
  push_cast; field_simp

theorem AP_fix (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (p : ℤ × W) (z : ROTHOM.VC B) : AP cs χ m p z = z ↔
    LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs p.2) z = Complex.exp (-(2 * Real.pi * Complex.I * p.1) / ((m : ℂ) * χ.order + 2)) • z := by
  have h := zet_exp cs χ m p.1
  unfold AP
  rw [LinearMap.smul_apply]
  constructor
  · intro e
    conv_rhs => rw [← e]
    rw [smul_smul, mul_comm, h, one_smul]
  · intro e
    rw [e, smul_smul, h, one_smul]

theorem AP_mul (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (p q : ℤ × W) : AP cs χ m (p.1 + q.1, p.2 * q.2) = AP cs χ m p ∘ₗ AP cs χ m q := by
  unfold AP
  dsimp only
  rw [map_mul, mul_add, zpow_add₀ (zet_ne cs χ m), Module.End.mul_eq_comp, LinearMap.baseChange_comp, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]

theorem AP_one (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) : AP cs χ m (0, 1) = LinearMap.id := by
  unfold AP
  dsimp only
  rw [map_one, mul_zero, zpow_zero, one_smul, Module.End.one_eq_id, LinearMap.baseChange_id]

theorem AP_per (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (j k : ℤ) (w : W) : AP cs χ m (j + k * LL χ m, w) = AP cs χ m (j, w) := by
  unfold AP
  dsimp only
  rw [show 2 * (j + k * LL χ m) = 2 * j + 2 * LL χ m * k by ring, zpow_add₀ (zet_ne cs χ m), zpow_mul _ (2 * LL χ m) k, zet_per, one_zpow, mul_one]

end APfacts

theorem prove_maps : MAPS := by
  intro B W _ _ M _ _ cs hI χ m hm
  refine ⟨⟨AP_fix cs χ m, AP_mul cs χ m, AP_one cs χ m, AP_per cs χ m⟩, fun v hv => ?_⟩
  classical
  let Q := QQ cs hI χ
  have hR : ∀ v : FussVtx B, fuR χ m v = rotT χ m (1, 1) v := fun v => by
    change _ = fuR χ m (fuAct cs 1 v)
    rw [show fuAct cs 1 v = v from ROTLEV.rot_one Q (χ := χ) (m := m) v]
  have hmul : ∀ (p q : ℕ × W) {v : FussVtx B}, v ∈ verts (cpfL cs χ m) → rotT χ m (p.1 + q.1, p.2 * q.2) v = rotT χ m p (rotT χ m q v) := fun p q _ hv =>
    ROTLEV.rot_mul Q (χ := χ) rfl hm p q hv
  have hmod : ∀ {a b : ℕ}, (a : ℤ) ≡ b [ZMOD LL χ m] → ∀ (u : W) {v : FussVtx B}, v ∈ verts (cpfL cs χ m) → rotT χ m (a, u) v = rotT χ m (b, u) v := fun h u _ hv =>
    ROTLEV.rot_mod Q (χ := χ) rfl hm (nat_mod cs χ m h) u hv
  have hvert : ∀ (p : ℕ × W) {v : FussVtx B}, v ∈ verts (cpfL cs χ m) → rotT χ m p v ∈ verts (cpfL cs χ m) := fun p _ hv => ROTLEV.rot_vert Q (χ := χ) rfl hm p hv
  have h1 : ∀ v ∈ verts (cpfL cs χ m), rotT χ m (0, (1 : W)) v = v := fun v _ => ROTLEV.rot_one Q (χ := χ) (m := m) v
  have hneg := np_mod cs χ m 1
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hR]
    change rotT χ m (np cs χ m 1, 1) (rotT χ m (1, 1) v) = v
    rw [← hmul _ _ hv, mul_one]
    refine (hmod (b := 0) ?_ 1 hv).trans (h1 v hv)
    push_cast
    simpa using hneg.add_right 1
  · rw [hR]
    change rotT χ m (1, 1) (rotT χ m (np cs χ m 1, 1) v) = v
    rw [← hmul _ _ hv, mul_one]
    refine (hmod (b := 0) ?_ 1 hv).trans (h1 v hv)
    push_cast
    simpa using hneg.add_left 1
  · intro p q
    refine ⟨hvert _ hv, ?_⟩
    change rotT χ m (np cs χ m (p.1 + q.1), p.2 * q.2) v = rotT χ m (np cs χ m p.1, p.2) (rotT χ m (np cs χ m q.1, q.2) v)
    rw [← hmul _ _ hv]
    refine hmod ?_ _ hv
    refine (np_mod cs χ m (p.1 + q.1)).trans ?_
    push_cast
    rw [neg_add]
    exact ((np_mod cs χ m p.1).add (np_mod cs χ m q.1)).symm
  · intro w
    change rotT χ m (np cs χ m 0, w) v = rotT χ m (0, w) v
    exact hmod (by have := np_mod cs χ m 0; rwa [neg_zero] at this) w hv
  · intro j k w
    change rotT χ m (np cs χ m (j + k * LL χ m), w) v = rotT χ m (np cs χ m j, w) v
    refine hmod ?_ w hv
    refine (np_mod cs χ m _).trans (Int.ModEq.trans ?_ (np_mod cs χ m j).symm)
    refine Int.ModEq.neg ?_
    have : k * LL χ m ≡ 0 [ZMOD LL χ m] := Int.modEq_zero_iff_dvd.2 (dvd_mul_left _ _)
    have h3 := this.add_left j
    rwa [add_zero] at h3
  · intro p
    apply (ROTHOM.thE B).injective
    rw [AP_thE]
    unfold rho1
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    have h2 : rotL B (an cs χ m (np cs χ m p.1 : ℕ)) (ray χ m false (thP χ m p v)) = wL cs p.2 (ray χ m false v) := ray_row Q (χ := χ) rfl hm (np cs χ m p.1, p.2) hv
    rw [← h2, ← rotL_add, ← an_add]
    have h3 : rotL B (an cs χ m ((p.1 + (np cs χ m p.1 : ℕ) : ℤ) : ℝ)) (ray χ m false (thP χ m p v)) = rotL B (an cs χ m ((0 : ℤ) : ℝ)) (ray χ m false (thP χ m p v)) :=
      an_mod cs χ m (by simpa using (np_mod cs χ m p.1).add_left p.1) _
    push_cast at h3
    rw [h3, show an cs χ m 0 = 0 by unfold an; simp, rotL_zero]

/-- Source. A step towards the fan paper, Proposition 8.9 and Theorem 8.1: Lemma 8.4, Lemmas 8.11 to 8.13 and the facts on m-labels that their proofs use.

Hand proof. The theorem assembles seven statements: `MAPS`, `L1129` (Lemma 8.4), `L1131` (Lemma 8.11), `LABELS`, `L1132` (Lemma 8.12), `ONETIME` and `L1133` (Lemma 8.13). The proofs of the lemmas are in their own comments.
`LABELS`: i -> i* is unique because the simple roots are a basis; the shift by L moves each time by L, so each lift has exactly one shift in each window of length L, and a window contains finitely many places; the roots of
two places at one time are orthogonal, so the reflections commute, and a place is determined by its time and its reflection, because F_t s_i F_t^(-1) = F_t s_j F_t^(-1) gives i = j.
`ONETIME`: for a set X of places at one time the roots are pairwise orthogonal to the weights of the others, so by the statement on lists of roots with vanishing pairings the product is below gamma and its length is |X|.

Fidelity. See the comments of the seven statements. `LABELS` and `ONETIME` are statements of the text and not numbered results. -/
theorem unitProof_FUSSLEM : UNIT_FUSSLEM := ⟨prove_maps, prove_1129, prove_1131, prove_labels, prove_1132, prove_onetime, prove_1133⟩

end FUSSLEM
