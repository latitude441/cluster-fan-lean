/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fusslem
public import Library.Steps.Fanone
public import Library.Steps.Viii11j
public import Library.Steps.Vi1step
public import Library.Steps.Join68
public import Library.Steps.Fancount

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedFintypeInType false

namespace FANGAPC

open F1 F16 F74 FUSS FUSSPL FUSSRAY FUSSRED

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

/-- `Fix(xy) ⊇ Fix(x) ∩ Fix(y)` and `ℓ(xy) ≤ ℓ(x) + ℓ(y)`; `ℓ(x⁻¹) = ℓ(x)`; `ℓ` is constant on the conjugacy classes; if `x ≼ y ≼ v`, then `x ≼ v`;
`x ≼ v` is equivalent to `ℓ(v x⁻¹) + ℓ(x) = ℓ(v)`. For each finite Coxeter group `W`. -/
def LENGTH : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    (∀ x y : W, FUSSLEM.Fx cs x ⊓ FUSSLEM.Fx cs y ≤ FUSSLEM.Fx cs (x * y) ∧ FUSSLEM.ell cs (x * y) ≤ FUSSLEM.ell cs x + FUSSLEM.ell cs y) ∧
    (∀ x : W, FUSSLEM.ell cs x⁻¹ = FUSSLEM.ell cs x) ∧
    (∀ x y : W, IsConj x y → FUSSLEM.ell cs x = FUSSLEM.ell cs y) ∧
    (∀ x y v : W, FUSSLEM.Le cs x y → FUSSLEM.Le cs y v → FUSSLEM.Le cs x v) ∧
    ∀ x v : W, FUSSLEM.Le cs x v ↔ FUSSLEM.ell cs (v * x⁻¹) + FUSSLEM.ell cs x = FUSSLEM.ell cs v

/-- Let `v = x_1 ⋯ x_r` and `ℓ(v) = ∑ ℓ(x_i)`. (1) `x_i ≼ v` for each `i`. (2) Let `i < j`. The two factors `x_i`, `x_j` can be moved to the left end by conjugation of the other factors:
`v = x_i x_j v'`, where `v'` is the product, in the old order, of conjugates `x'_k` of the other factors `x_k`, `k ≠ i, j`; and `ℓ(v') = ℓ(v) - ℓ(x_i) - ℓ(x_j)`. (3) `x_i x_j ≼ v` and
`ℓ(x_i x_j) = ℓ(x_i) + ℓ(x_j)`. For each finite Coxeter group `W`. -/
def MOVE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (r : ℕ) (x : Fin r → W) (v : W),
    v = (List.ofFn x).prod → FUSSLEM.ell cs v = ∑ i, FUSSLEM.ell cs (x i) →
      (∀ i, FUSSLEM.Le cs (x i) v) ∧
      ∀ i j : Fin r, i < j →
        (∃ x' : Fin r → W, (∀ k, IsConj (x k) (x' k)) ∧ ∃ v' : W, v' = (((List.finRange r).filter fun k => k ≠ i ∧ k ≠ j).map x').prod ∧ v = x i * x j * v' ∧
          FUSSLEM.ell cs v' + FUSSLEM.ell cs (x i) + FUSSLEM.ell cs (x j) = FUSSLEM.ell cs v) ∧
        FUSSLEM.Le cs (x i * x j) v ∧ FUSSLEM.ell cs (x i * x j) = FUSSLEM.ell cs (x i) + FUSSLEM.ell cs (x j)

/-- **Display (11.25)** with the sentence before it: `d_(x[1]) = -d_x` and `d_(x⁺) = γ d_x`, `x⁺ = (t + 2, i)`; `𝒯_(t+h) = 𝒯_t` and `𝒯_(t+2) = γ 𝒯_t γ⁻¹` for each `t ∈ ℤ`.
There is exactly one map `i ↦ i*`. -/
def SLICES : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    (∃! st, FUSSLEM.IsStar χ st) ∧
    (∀ st, FUSSLEM.IsStar χ st → ∀ x, IsPl χ x → (IsPl χ (up χ st x) ∧ dv χ (up χ st x) = -dv χ x) ∧
      IsPl χ (x.1 + 2, x.2) ∧ dv χ (x.1 + 2, x.2) = F16.CoxeterSystem.geometricRepresentation cs (FUSSLEM.gam χ) (dv χ x)) ∧
    ∀ t : ℤ, FUSSLEM.TT χ (t + χ.order) = FUSSLEM.TT χ t ∧
      (FUSSLEM.TT χ (t + 2) : Set W) = (fun s => FUSSLEM.gam χ * s * (FUSSLEM.gam χ)⁻¹) '' (FUSSLEM.TT χ t : Set W)

/-- `B_t ⊆ 𝒯_t`; a place is determined by its time and its reflection; the sets `B_t` determine `B` (two sets of `m`-labels with the same `B_t` for all `t` are equal);
`B_(t+L) = γ B_t γ⁻¹` for each `t ∈ ℤ`. For each `m ≥ 1`. -/
def LABELSETS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    (∀ x x', IsPl χ x → IsPl χ x' → x.1 = x'.1 → FUSSLEM.sx χ x = FUSSLEM.sx χ x' → x = x') ∧
    ∀ m : ℕ, 1 ≤ m → ∀ st, FUSSLEM.IsStar χ st →
      (∀ S, FUSSLEM.IsLab χ st m S → ∀ t : ℤ, FUSSLEM.slot χ S t ⊆ FUSSLEM.TT χ t) ∧
      (∀ S S', FUSSLEM.IsLab χ st m S → FUSSLEM.IsLab χ st m S' → (∀ t : ℤ, FUSSLEM.slot χ S t = FUSSLEM.slot χ S' t) → S = S') ∧
      ∀ S, FUSSLEM.IsLab χ st m S → ∀ t : ℤ,
        (FUSSLEM.slot χ S (t + FUSSLEM.LL χ m) : Set W) = (fun s => FUSSLEM.gam χ * s * (FUSSLEM.gam χ)⁻¹) '' (FUSSLEM.slot χ S t : Set W)

/-! ### Section 11.9: the rotation of the Fuss noncrossing parking functions commutes with `W` -/

section Park
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B}

/-- `Park_c(N)`: the tuples `(C; v_0, …, v_N)` with `v_0 v_1 ⋯ v_N = c`, `∑ ℓ(v_i) = n` and `C = gP` a coset, `g ∈ W`, of the group `P` of the elements of `W` that fix `Fix(v_0)` pointwise. -/
def Park (cs : CoxeterSystem M W) (c : W) (N : ℕ) : Set (Set W × (Fin (N + 1) → W)) :=
  {p | (List.ofFn p.2).prod = c ∧ ∑ i, FUSSLEM.ell cs (p.2 i) = Fintype.card B ∧
    ∃ g : W, p.1 = {x | ∃ u : W, (∀ v ∈ FUSSLEM.Fx cs (p.2 0), F16.CoxeterSystem.geometricRepresentation cs u v = v) ∧ x = g * u}}

/-- `w (C; v_0, …, v_N) = (wC; v_0, …, v_N)` -/
def act (w : W) {N : ℕ} (p : Set W × (Fin (N + 1) → W)) : Set W × (Fin (N + 1) → W) := ({x | ∃ y ∈ p.1, x = w * y}, p.2)

end Park

/-- `κ(C; v_0, …, v_N) = (C b⁻¹; b v_0 b⁻¹, b, v_1, …, v_(N-1))` with `b = c v_N c⁻¹`. (2) `κ` and each `w ∈ W` map `Park_c(N)` to itself, and
`κ(w p) = w κ(p)`. For each finite Coxeter group `W`, each `c ∈ W` (so for each Coxeter element) and each `N ≥ 1`. -/
def KAPPA : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (c : W) (N : ℕ), 1 ≤ N →
    (∀ (p : Set W × (Fin (N + 1) → W)) (b : W), b = c * p.2 (Fin.last N) * c⁻¹ → (VI1STEP.parkGen c p).1 = {x | ∃ y ∈ p.1, x = y * b⁻¹} ∧
      ∀ i : Fin (N + 1), (i.val = 0 → (VI1STEP.parkGen c p).2 i = b * p.2 0 * b⁻¹) ∧ (i.val = 1 → (VI1STEP.parkGen c p).2 i = b) ∧
        ∀ j : Fin (N + 1), 1 ≤ j.val → i.val = j.val + 1 → (VI1STEP.parkGen c p).2 i = p.2 j) ∧
    ∀ p ∈ Park cs c N, VI1STEP.parkGen c p ∈ Park cs c N ∧ ∀ w : W, act w p ∈ Park cs c N ∧ VI1STEP.parkGen c (act w p) = act w (VI1STEP.parkGen c p)

/-! ### Section 11.2: linked facets -/

/-- Let `A` be a facet over the `m`-cluster `C`, and let `A₁` and `A₂` be facets over one `m`-cluster `D`. If the pairs `(A, A₁)` and `(A, A₂)` are linked, then `A₁ = A₂`: `A'` is determined by
`A` and `D`. For each `m ≥ 1`. -/
def LINKDET : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    ∀ st, FUSSLEM.IsStar χ st → ∀ C D, VIII11M.IsCl χ st m C → VIII11M.IsCl χ st m D → ∀ A A₁ A₂,
      (∃ g s, A = VIII11M.fac χ st m C g s) → (∃ g s, A₁ = VIII11M.fac χ st m D g s) → (∃ g s, A₂ = VIII11M.fac χ st m D g s) →
        VIII11M.Linked χ st m A A₁ → VIII11M.Linked χ st m A A₂ → A₁ = A₂

/-! ### Section 9.2: the fans `Fan^(m)`, `Fan(W)` and `Fan_m` -/

section Fan
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- A cone is given by the set of its rays; the index `⟨ν, v⟩` stands for the
vector `ρ_1(v)` (`ν = false`) or `ρ_2(v)` (`ν = true`). (1) The rays of `Φ` are the vectors `ρ_ν(v)` for the vertices `v` of `CPF^(m)(W)`, and they span pairwise different rays.
(2) The vectors `ρ_ν(v)`, `v ∈ A`, span a cone of `Φ` if and only if `A` is a face of `CPF^(m)(W)`. -/
def P12 (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (Φ : Finset (Finset (Cop Bool (FussVtx B)))) : Prop :=
  let ρ : Cop Bool (FussVtx B) → (B →₀ ℝ) × (B →₀ ℝ) := fun a => ray χ m a.cp a.vx
  F75.IsCompleteFan ⊤ ρ Φ ∧
    ((∀ a, {a} ∈ Φ ↔ a.vx ∈ verts (P1OF.cpfL cs χ m)) ∧
      ∀ a, a.vx ∈ verts (P1OF.cpfL cs χ m) → ρ a ≠ 0 ∧ ∀ a', a'.vx ∈ verts (P1OF.cpfL cs χ m) → ∀ t : ℝ, 0 < t → ρ a = t • ρ a' → a = a') ∧
    ∀ (ν : Bool) (A : Finset (FussVtx B)), A ⊆ verts (P1OF.cpfL cs χ m) → ((∃ c ∈ Φ, F75.coneOf ρ (A.image (Cop.mk ν)) = F75.coneOf ρ c) ↔ A ∈ P1OF.cpfL cs χ m)

/-- The property (3) of Theorem 9.4: `W`, the multiplication by `ζ = exp(πi/(mh + 2))` and the complex conjugation map cones of `Φ` to cones of `Φ`. -/
def P3 (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (Φ : Finset (Finset (Cop Bool (FussVtx B)))) : Prop :=
  let ρ : Cop Bool (FussVtx B) → (B →₀ ℝ) × (B →₀ ℝ) := fun a => ray χ m a.cp a.vx
  (∀ w : W, ∀ c ∈ Φ, ∃ c' ∈ Φ, wL cs w '' F75.coneOf ρ c = F75.coneOf ρ c') ∧
    (∀ c ∈ Φ, ∃ c' ∈ Φ, ROTCM.rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) '' F75.coneOf ρ c = F75.coneOf ρ c') ∧ ∀ c ∈ Φ, ∃ c' ∈ Φ, cj '' F75.coneOf ρ c = F75.coneOf ρ c'

/-- The property (4) of Theorem 9.4: the number of the maximal cones. -/
def P4 {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (Φ : Finset (Finset (Cop Bool (FussVtx B)))) : Prop :=
  (Fintype.card B = 1 → (facets Φ).card = 4 * m + 4) ∧ (Fintype.card B = 2 → (facets Φ).card = 2 * χ.order * (m * χ.order + 2) * (2 * m + χ.order))

/-- The set of the cones of `Φ`, as sets of points of `V_ℂ`. -/
def conesOf {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (Φ : Finset (Finset (Cop Bool (FussVtx B)))) : Set (Set ((B →₀ ℝ) × (B →₀ ℝ))) :=
  {σ | ∃ c ∈ Φ, σ = F75.coneOf (fun a : Cop Bool (FussVtx B) => ray χ m a.cp a.vx) c}

end Fan

/-- Let `W` be finite and irreducible, with either colouring, and `m ≥ 1`. (o) The vectors `ray` are the printed vectors (9.6): (i) For the rank `n ≤ 2` there is a complete simplicial fan with the properties (1) to (4) of Theorem 9.4: this is `Fan^(m)`. (ii) For `m ≥ 2` and each rank there
is one with the properties (1), (2) and (3). (iii) Let `Φ` be a complete simplicial fan with the properties (1) and (2), for example `Fan^(m)`. the cones `τ(A, A')` of the linked pairs of facets and all their faces). the cones of the doubled cluster fan; `ω` is
the family of the fundamental weights and `k` is the decoration with the positions; both exist).

Source. Corollary 12.1 of the paper on the doubled cluster fan; a step towards Main Theorem B and Theorem 4.1 of the
paper on its geometry.

Hand proof. (o) The formal ray vectors are the printed ones. (i) In rank 1 and in rank 2 the fan is constructed
explicitly, for all m >= 1: it is complete and simplicial, its rays rho_1(v) and rho_2(v) are pairwise different, each
copy induces CPF^(m)(W), and W, zeta and conjugation keep it. The number of its maximal cones is 4m + 4 in rank 1 and
2h(mh+2)(2m+h) in rank 2. (ii) For m >= 2 and each rank, the theorem on the fan Fan_m gives a fan with the first three
properties. (iii) Uniqueness: a complete simplicial fan with these rays in which each copy induces CPF^(m)(W) has the
same cones as Fan_m for m >= 2, and as the doubled cluster fan for m = 1. So the counts of (i) are the counts for the
fans of the paper.

Fidelity. The count of Corollary 12.1 is stated for the explicit fan and passes to Fan_m by (iii). For Main Theorem B
and Theorem 4.1 the statement only identifies the fan; the claims on convexity are other theorems.
-/
def FANS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    (∀ (b : Bool), ∀ v ∈ verts (P1OF.cpfL cs χ m), ray χ m b v = VIII11J.rp χ m b v) ∧
    (Fintype.card B ≤ 2 → ∃ Φ, P12 cs χ m Φ ∧ P3 cs χ m Φ ∧ P4 χ m Φ) ∧
    (2 ≤ m → ∃ Φ, P12 cs χ m Φ ∧ P3 cs χ m Φ) ∧
    ∀ Φ, P12 cs χ m Φ →
      (2 ≤ m → ∀ st, FUSSLEM.IsStar χ st → conesOf χ m Φ = VIII11M.Fanm χ st m) ∧
      (m = 1 → (∃ ω k, IsFundamentalWeights M ω ∧ IsDecoration cs χ k) ∧
        ∀ ω, IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → conesOf χ m Φ = FANZETA.cones cs χ ω k)

/-- Source. Corollary 12.1 of the paper on the doubled cluster fan, through its part FANS; the other parts are steps
towards the facts on reflection length, slices and label sets that the paper uses.

Hand proof. The unit assembles FANS with six statements that are proved below, each on its own. LENGTH: the reflection
length l(w) is the codimension of the fixed space of w; it is subadditive, and invariant under inversion and
conjugation. MOVE: in a product w = a_1 ... a_k with l(w) = l(a_1) + ... + l(a_k), two chosen factors can be moved to
the left end when the factors that they pass are conjugated. SLICES: a shift by one period changes the sign of d_x, a
shift by one time step applies gamma, and the slices satisfy T_(t+h) = T_t and T_(t+2) = gamma T_t gamma^-1.
LABELSETS: the sets B_t determine B, and B_(t+L) = gamma B_t gamma^-1. KAPPA: the generator of the cyclic action on
parking tuples keeps the set of tuples and commutes with W. LINKDET: in a linked pair the second facet is determined
by the first facet and the cluster of the second. Corollary 12.1 follows from FANS alone, as its text says.

Fidelity. For Corollary 12.1 see FANS. The six other parts are auxiliary; only their assertions are described here,
and no numbered statement is claimed for them.
-/
def UNIT_FANGAPC : Prop := FANS ∧ LENGTH ∧ MOVE ∧ SLICES ∧ LABELSETS ∧ KAPPA ∧ LINKDET

end FANGAPC

/-! ## Part 1. The length and the products with `ℓ(v) = ∑ ℓ(x_i)` -/

namespace FANGAPC

open F1 F16 F74 FUSS FUSSPL FUSSRAY FUSSRED

section Len
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "ℓ" => FUSSLEM.ell cs

theorem l_mul (x y : W) : ℓ (x * y) ≤ ℓ x + ℓ y := by
  rw [FUSSLEM.ell_eq, FUSSLEM.ell_eq, FUSSLEM.ell_eq]; exact F48.RlApi.reflLength_mul_le cs x y

theorem l_inv (x : W) : ℓ x⁻¹ = ℓ x := by
  rw [FUSSLEM.ell_eq, FUSSLEM.ell_eq]; exact F48.RlApi.reflLength_inv cs x

theorem l_conj (g x : W) : ℓ (g * x * g⁻¹) = ℓ x := by
  rw [FUSSLEM.ell_eq, FUSSLEM.ell_eq]; exact F48.RlApi.reflLength_conj cs g x

theorem l_isConj {x y : W} (h : IsConj x y) : ℓ x = ℓ y := by
  obtain ⟨g, rfl⟩ := isConj_iff.1 h; exact (l_conj cs g x).symm

theorem l_one : ℓ (1 : W) = 0 := by
  have h : FUSSLEM.Fx cs 1 = ⊤ := by
    rw [eq_top_iff]; intro v _; rw [FUSSLEM.mem_Fx]; exact VIII11M.rho_one cs v
  have h2 := FUSSLEM.ell_add cs 1
  rw [← FUSSLEM.ell_eq, h, finrank_top, Module.finrank_finsupp_self] at h2
  omega

theorem l_list (l : List W) : ℓ l.prod ≤ (l.map ℓ).sum := by
  induction l with
  | nil => rw [List.prod_nil, l_one]; exact Nat.zero_le _
  | cons a l ih => rw [List.prod_cons, List.map_cons, List.sum_cons]; exact (l_mul cs a _).trans (Nat.add_le_add_left ih _)

theorem le_iff (x v : W) : FUSSLEM.Le cs x v ↔ ℓ x + ℓ (x⁻¹ * v) = ℓ v := Iff.rfl

theorem le_swap (x v : W) : FUSSLEM.Le cs x v ↔ ℓ (v * x⁻¹) + ℓ x = ℓ v := by
  have h : ℓ (v * x⁻¹) = ℓ (x⁻¹ * v) := by
    rw [← l_conj cs x (x⁻¹ * v)]; congr 1; group
  rw [le_iff, h, add_comm]

theorem length : LENGTH := by
  intro B W _ _ M _ _ cs
  refine ⟨fun x y => ⟨fun v hv => ?_, l_mul cs x y⟩, l_inv cs, fun x y h => l_isConj cs h, fun x y v h1 h2 => ?_, le_swap cs⟩
  · obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hv
    rw [FUSSLEM.mem_Fx] at h1 h2 ⊢
    rw [VIII11M.rho_mul, h2, h1]
  · rw [le_iff] at h1 h2 ⊢
    have h3 := l_mul cs x (x⁻¹ * v)
    have h4 := l_mul cs (x⁻¹ * y) (y⁻¹ * v)
    rw [mul_inv_cancel_left] at h3
    rw [show x⁻¹ * y * (y⁻¹ * v) = x⁻¹ * v by group] at h4
    omega

/-- a factor can be moved to the left end by conjugation of the factors that stand before it -/
theorem mv {G ι : Type} [Group G] (f : ι → G) (j : ι) : ∀ L₁ L₂ : List ι, (L₁ ++ j :: L₂).Nodup →
    ∃ f' : ι → G, (∀ k, IsConj (f k) (f' k)) ∧ (∀ k ∈ L₁, f' k = (f j)⁻¹ * f k * f j) ∧ ((L₁ ++ j :: L₂).map f).prod = f j * ((L₁ ++ L₂).map f').prod := by
  classical
  intro L₁ L₂ hn
  refine ⟨fun k => if k ∈ L₁ then (f j)⁻¹ * f k * f j else f k, fun k => ?_, fun k hk => ite_eq_left hk, ?_⟩
  · dsimp only; split_ifs
    · exact isConj_iff.2 ⟨(f j)⁻¹, by rw [inv_inv]⟩
    · exact IsConj.refl _
  · have h2 : L₂.map (fun k => if k ∈ L₁ then (f j)⁻¹ * f k * f j else f k) = L₂.map f := by
      refine List.map_congr_left fun k hk => ite_eq_right fun h => ?_
      exact (List.nodup_append.1 hn).2.2 k h k (List.mem_cons_of_mem _ hk) rfl
    have h1 : L₁.map (fun k => if k ∈ L₁ then (f j)⁻¹ * f k * f j else f k) = L₁.map fun k => (f j)⁻¹ * f k * f j :=
      List.map_congr_left fun k hk => ite_eq_left hk
    have h3 : ∀ L : List ι, (L.map fun k => (f j)⁻¹ * f k * f j).prod = (f j)⁻¹ * (L.map f).prod * f j := by
      intro L
      induction L with
      | nil => simp
      | cons a L ih => rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons]; group
    rw [List.map_append, List.map_append, h1, h2, List.prod_append, List.prod_append, h3, List.map_cons, List.prod_cons]
    group

theorem move : MOVE := by
  classical
  intro B W _ _ M _ _ cs r x v hv hl
  have hn := List.nodup_finRange r
  have hv' : v = ((List.finRange r).map x).prod := by rw [hv, List.ofFn_eq_map]
  have hs : ((List.finRange r).map fun i => FUSSLEM.ell cs (x i)).sum = FUSSLEM.ell cs v := by
    rw [hl, ← List.ofFn_eq_map, List.sum_ofFn]
  have hle : ∀ (f : Fin r → W), (∀ k, IsConj (x k) (f k)) → ∀ L : List (Fin r), FUSSLEM.ell cs (L.map f).prod ≤ (L.map fun k => FUSSLEM.ell cs (x k)).sum := by
    intro f hf L
    refine (l_list cs _).trans (le_of_eq ?_)
    rw [List.map_map]
    exact congrArg List.sum (List.map_congr_left fun k _ => (l_isConj cs (hf k)).symm)
  constructor
  · intro i
    obtain ⟨L₁, L₂, e⟩ := List.append_of_mem (List.mem_finRange i)
    rw [e] at hn hv' hs
    obtain ⟨f, hf, -, hp⟩ := mv x i L₁ L₂ hn
    rw [hp] at hv'
    have h1 := hle f hf (L₁ ++ L₂)
    have h2 := l_mul cs (x i) ((L₁ ++ L₂).map f).prod
    rw [← hv'] at h2
    rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at hs
    rw [List.map_append (f := fun k => FUSSLEM.ell cs (x k)), List.sum_append] at h1
    rw [le_iff, hv', inv_mul_cancel_left, ← hv']
    omega
  · intro i j hij
    obtain ⟨L₁, L₂, e⟩ := List.append_of_mem (List.mem_finRange j)
    have hi : i ∈ L₁ := by
      have h1 : i ∈ L₁ ++ j :: L₂ := e ▸ List.mem_finRange i
      rcases List.mem_append.1 h1 with h | h
      · exact h
      · exfalso
        have hp := List.pairwise_lt_finRange r
        rw [e] at hp
        have h3 := (List.pairwise_cons.1 (List.pairwise_append.1 hp).2.1).1
        rcases List.mem_cons.1 h with h | h
        · exact absurd h hij.ne
        · exact lt_asymm hij (h3 i h)
    obtain ⟨K₁, K₂, rfl⟩ := List.append_of_mem hi
    have hn1 := hn
    rw [e] at hn1 hv' hs
    obtain ⟨f, hf, hf1, hp⟩ := mv x j _ L₂ hn1
    have e2 : K₁ ++ i :: K₂ ++ L₂ = K₁ ++ i :: (K₂ ++ L₂) := by simp
    have hn2 : (K₁ ++ i :: (K₂ ++ L₂)).Nodup := by
      rw [← e2]
      exact hn1.sublist (List.Sublist.append_left (List.sublist_cons_self j L₂) _)
    obtain ⟨f', hf', -, hp'⟩ := mv f i K₁ (K₂ ++ L₂) hn2
    have hc : ∀ k, IsConj (x k) (f' k) := fun k => (hf k).trans (hf' k)
    have hfl : ((List.finRange r).filter fun k => k ≠ i ∧ k ≠ j) = K₁ ++ (K₂ ++ L₂) := by
      have hj1 : ∀ k ∈ K₁ ++ (K₂ ++ L₂), k ≠ i ∧ k ≠ j := by
        intro k hk
        have hj : j ∉ K₁ ++ i :: K₂ ∧ j ∉ L₂ := by
          have := List.nodup_middle.1 hn1
          rw [List.nodup_cons, List.mem_append, not_or] at this
          exact this.1
        have hi2 : i ∉ K₁ ++ (K₂ ++ L₂) := (List.nodup_cons.1 (List.nodup_middle.1 hn2)).1
        refine ⟨fun h => hi2 (h ▸ hk), fun h => ?_⟩
        subst h
        rcases List.mem_append.1 hk with h | h
        · exact hj.1 (List.mem_append.2 (Or.inl h))
        · rcases List.mem_append.1 h with h | h
          · exact hj.1 (List.mem_append.2 (Or.inr (List.mem_cons_of_mem _ h)))
          · exact hj.2 h
      rw [e, List.filter_append, List.filter_append, List.filter_cons, List.filter_cons, ite_eq_right (by simp), ite_eq_right (by simp),
        List.filter_eq_self.2 (fun k hk => decide_eq_true (hj1 k (List.mem_append.2 (Or.inl hk)))),
        List.filter_eq_self.2 (fun k hk => decide_eq_true (hj1 k (List.mem_append.2 (Or.inr (List.mem_append.2 (Or.inl hk)))))),
        List.filter_eq_self.2 (fun k hk => decide_eq_true (hj1 k (List.mem_append.2 (Or.inr (List.mem_append.2 (Or.inr hk)))))), List.append_assoc]
    have hv2 : v = x i * x j * ((K₁ ++ (K₂ ++ L₂)).map f').prod := by
      rw [hv', hp, e2, hp', hf1 i hi]; group
    have h1 := hle f' hc (K₁ ++ (K₂ ++ L₂))
    have h2 := l_mul cs (x i * x j) ((K₁ ++ (K₂ ++ L₂)).map f').prod
    have h3 := l_mul cs (x i) (x j)
    rw [← hv2] at h2
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at hs h1
    have h4 : (x i * x j)⁻¹ * v = ((K₁ ++ (K₂ ++ L₂)).map f').prod := by rw [hv2, inv_mul_cancel_left]
    refine ⟨⟨f', hc, _, rfl, by rw [hfl]; exact hv2, ?_⟩, ?_, ?_⟩
    · rw [hfl, List.map_append, List.map_append]
      simp only [List.map_append] at h2
      omega
    · rw [le_iff, h4, List.map_append, List.map_append]
      simp only [List.map_append] at h2
      omega
    · simp only [List.map_append] at h2
      omega

end Len

/-! ## Part 2. The sets `𝒯_t` and `B_t` -/

section Slo
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (hM : IsIrreducible M) (χ : Bicolouring cs)

theorem sx_neg {x x' : ℤ × B} (h : dv χ x' = -dv χ x) : FUSSLEM.sx χ x' = FUSSLEM.sx χ x := by
  unfold FUSSLEM.sx; rw [h]; exact F48.RootApi.rootRefl_neg cs (FUSSLEM.dv_root cs χ x)

theorem sx_rho {x x' : ℤ × B} (g : W) (h : dv χ x' = F16.CoxeterSystem.geometricRepresentation cs g (dv χ x)) : FUSSLEM.sx χ x' = g * FUSSLEM.sx χ x * g⁻¹ := by
  unfold FUSSLEM.sx; rw [h]; exact F48.RootApi.rootRefl_conj cs (FUSSLEM.dv_root cs χ x) g

theorem sx_sgv {x x' : ℤ × B} (g : W) (n : ℤ) (h : dv χ x' = sgv n (F16.CoxeterSystem.geometricRepresentation cs g (dv χ x))) : FUSSLEM.sx χ x' = g * FUSSLEM.sx χ x * g⁻¹ := by
  unfold sgv at h
  split_ifs at h
  · exact sx_rho χ g h
  · unfold FUSSLEM.sx
    rw [h, F48.RootApi.rootRefl_neg cs (F16.Glue.geometricRepresentation_mem_roots cs g (FUSSLEM.dv_root cs χ x))]
    exact F48.RootApi.rootRefl_conj cs (FUSSLEM.dv_root cs χ x) g

theorem Fw_two (t : ℤ) : Fw χ (t + 2) = FUSSLEM.gam χ * Fw χ t := by
  unfold Fw FUSSLEM.gam
  rw [show (t + 2) / 2 = 1 + t / 2 by omega, show (t + 2) % 2 = t % 2 by omega, zpow_add, zpow_one, mul_assoc]

theorem dv_two (x : ℤ × B) : dv χ (x.1 + 2, x.2) = F16.CoxeterSystem.geometricRepresentation cs (FUSSLEM.gam χ) (dv χ x) := by
  unfold dv; dsimp only; rw [Fw_two, VIII11M.rho_mul]

theorem pl_two {x : ℤ × B} (h : IsPl χ x) : IsPl χ (x.1 + 2, x.2) := by
  unfold IsPl at h ⊢; dsimp only; rw [h, show (x.1 + 2) % 2 = x.1 % 2 by omega]

theorem pl_two' {x : ℤ × B} (h : IsPl χ x) : IsPl χ (x.1 - 2, x.2) := by
  unfold IsPl at h ⊢; dsimp only; rw [h, show (x.1 - 2) % 2 = x.1 % 2 by omega]

include hM in
theorem tt_h (t : ℤ) : FUSSLEM.TT χ (t + χ.order) = FUSSLEM.TT χ t := by
  obtain ⟨st, hst, -⟩ := VIII11M.st_ex (cs := cs) hM χ
  ext r
  unfold FUSSLEM.TT
  rw [FUSSLEM.mem_slot, FUSSLEM.mem_slot]
  constructor
  · rintro ⟨x, hx, h1, rfl⟩
    exact ⟨VIII11M.dn χ st x, VIII11M.dn_pl hM χ hst hx, by unfold VIII11M.dn; dsimp only; omega, sx_neg χ (VIII11M.dv_dn hM χ hst x)⟩
  · rintro ⟨x, hx, h1, rfl⟩
    exact ⟨up χ st x, VIII11M.up_pl' hM χ hst hx, by unfold up; dsimp only; omega, sx_neg χ (VIII11M.dv_up hM χ hst x)⟩

theorem tt_two (t : ℤ) : (FUSSLEM.TT χ (t + 2) : Set W) = (fun s => FUSSLEM.gam χ * s * (FUSSLEM.gam χ)⁻¹) '' (FUSSLEM.TT χ t : Set W) := by
  ext r
  rw [Set.mem_image, Finset.mem_coe]
  unfold FUSSLEM.TT
  rw [FUSSLEM.mem_slot]
  constructor
  · rintro ⟨x, hx, h1, rfl⟩
    refine ⟨FUSSLEM.sx χ (x.1 - 2, x.2), Finset.mem_coe.2 ((FUSSLEM.mem_slot cs χ _ _ _).2 ⟨_, pl_two' χ hx, by dsimp only; omega, rfl⟩), ?_⟩
    refine (sx_rho χ _ ?_).symm
    have h2 := dv_two χ (x.1 - 2, x.2)
    dsimp only at h2
    rwa [sub_add_cancel] at h2
  · rintro ⟨_, h, rfl⟩
    obtain ⟨x, hx, h1, rfl⟩ := (FUSSLEM.mem_slot cs χ _ _ _).1 (Finset.mem_coe.1 h)
    exact ⟨_, pl_two χ hx, by dsimp only; omega, sx_rho χ _ (dv_two χ x)⟩

theorem slices : SLICES := by
  intro B W _ _ M _ _ cs hM χ
  refine ⟨⟨FUSSLEM.pp cs hM χ, FUSSLEM.star_pp cs hM χ, fun st h => FUSSLEM.star_unique cs hM χ h⟩, ?_⟩
  exact ⟨fun st hst x hx => ⟨⟨VIII11M.up_pl' hM χ hst hx, VIII11M.dv_up hM χ hst x⟩, pl_two χ hx, dv_two χ x⟩, fun t => ⟨tt_h hM χ t, tt_two χ t⟩⟩

theorem labelsets : LABELSETS := by
  intro B W _ _ M _ _ cs hM χ
  refine ⟨fun x x' _ _ h1 h2 => FUSSLEM.sx_inj cs hM χ h1 h2, fun m hm st hst => ⟨fun S hS t r hr => ?_, ?_, fun S hS t => ?_⟩⟩
  · obtain ⟨x, hx, h1, h2⟩ := (FUSSLEM.mem_slot cs χ _ _ _).1 hr
    exact (FUSSLEM.mem_slot cs χ _ _ _).2 ⟨x, (hS x hx).1, h1, h2⟩
  · have key : ∀ S S', FUSSLEM.IsLab χ st m S → FUSSLEM.IsLab χ st m S' → (∀ t : ℤ, FUSSLEM.slot χ S t = FUSSLEM.slot χ S' t) → S ⊆ S' := by
      intro S S' _ _ h x hx
      have h1 : FUSSLEM.sx χ x ∈ FUSSLEM.slot χ S x.1 := (FUSSLEM.mem_slot cs χ _ _ _).2 ⟨x, hx, rfl, rfl⟩
      rw [h] at h1
      obtain ⟨y, hy, h2, h3⟩ := (FUSSLEM.mem_slot cs χ _ _ _).1 h1
      exact FUSSLEM.sx_inj cs hM χ h2 h3 ▸ hy
    exact fun S S' h h' e => Set.Subset.antisymm (key S S' h h' e) (key S' S h' h fun t => (e t).symm)
  · have e : ∀ x, FUSSLEM.sx χ (shk χ st m 1 x) = FUSSLEM.gam χ * FUSSLEM.sx χ x * (FUSSLEM.gam χ)⁻¹ := fun x => by
      refine sx_sgv χ (FUSSLEM.gam χ) (m * 1) ?_
      have := VIII11M.dv_sh hM χ (m := m) hst 1 x
      rwa [zpow_one] at this
    have e1 : ∀ (k : ℤ) (x : ℤ × B), (shk χ st m k x).1 = x.1 + k * FUSSLEM.LL χ m := fun _ _ => rfl
    ext r
    rw [Set.mem_image, Finset.mem_coe, FUSSLEM.mem_slot]
    constructor
    · rintro ⟨x, hx, h1, rfl⟩
      refine ⟨FUSSLEM.sx χ (shk χ st m (-1) x), Finset.mem_coe.2 ((FUSSLEM.mem_slot cs χ _ _ _).2 ⟨_, (hS x hx).2 (-1), by rw [e1]; linarith, rfl⟩), ?_⟩
      rw [← e, VIII11M.sh_sh' hM χ hst, add_neg_cancel, VIII11M.sh_zero']
    · rintro ⟨_, h, rfl⟩
      obtain ⟨x, hx, h1, rfl⟩ := (FUSSLEM.mem_slot cs χ _ _ _).1 (Finset.mem_coe.1 h)
      exact ⟨_, (hS x hx).2 1, by rw [e1]; linarith, e x⟩

end Slo

/-! ## Part 3. The rotation `κ` -/

section Kap
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

theorem ofFn_gen (c : W) {n : ℕ} (v : Fin (n + 2) → W) (C : Set W) :
    (VI1STEP.parkGen c (C, v)).2 = Fin.cons (c * v (Fin.last _) * c⁻¹ * v 0 * (c * v (Fin.last _) * c⁻¹)⁻¹) (Fin.cons (c * v (Fin.last _) * c⁻¹) fun i : Fin n => v i.succ.castSucc) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · rw [Fin.cons_succ, Fin.cons_succ]
      unfold VI1STEP.parkGen
      dsimp only
      rw [ite_eq_right (by simp), ite_eq_right (by simp)]
      congr 1

theorem act_mem {c : W} {N : ℕ} {p : Set W × (Fin (N + 1) → W)} (hp : p ∈ Park cs c N) (w : W) : act w p ∈ Park cs c N := by
  obtain ⟨h1, h2, g, h3⟩ := hp
  refine ⟨h1, h2, w * g, ?_⟩
  unfold act
  dsimp only
  rw [h3]
  ext x
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, (mul_assoc _ _ _).symm⟩
  · rintro ⟨u, hu, rfl⟩; exact ⟨g * u, ⟨u, hu, rfl⟩, mul_assoc _ _ _⟩

theorem gen_mem {c : W} {N : ℕ} (hN : 1 ≤ N) {p : Set W × (Fin (N + 1) → W)} (hp : p ∈ Park cs c N) : VI1STEP.parkGen c p ∈ Park cs c N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨C, v⟩ := p
  obtain ⟨h1, h2, g, h3⟩ := hp
  dsimp only at h1 h2 h3
  have hv := ofFn_gen c v C
  set b := c * v (Fin.last _) * c⁻¹ with hb
  have h4 : c = v 0 * (List.ofFn fun i : Fin n => v i.succ.castSucc).prod * v (Fin.last _) := by
    conv_lhs => rw [← h1, List.ofFn_succ, List.prod_cons, List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
    rw [← mul_assoc]; rfl
  refine ⟨?_, ?_, g * b⁻¹, ?_⟩
  · rw [hv, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have h5 : v 0 * (List.ofFn fun i : Fin n => v i.succ.castSucc).prod = c * (v (Fin.last _))⁻¹ := eq_mul_inv_of_mul_eq h4.symm
    calc b * v 0 * b⁻¹ * (b * (List.ofFn fun i : Fin n => v i.succ.castSucc).prod) = b * (v 0 * (List.ofFn fun i : Fin n => v i.succ.castSucc).prod) := by group
      _ = c := by rw [h5, hb]; group
  · rw [hv, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [l_conj, hb, l_conj, ← h2, Fin.sum_univ_succ, Fin.sum_univ_castSucc (n := n)]
    have : (Fin.last n).succ = Fin.last (n + 1) := rfl
    have h7 : ∀ i : Fin n, v i.succ.castSucc = v i.castSucc.succ := fun _ => rfl
    simp only [this, h7]; ring
  · have h0 : (VI1STEP.parkGen c (C, v)).2 0 = b * v 0 * b⁻¹ := by rw [hv, Fin.cons_zero]
    rw [h0]
    change {x | ∃ t ∈ C, x = t * b⁻¹} = _
    rw [h3]
    ext x
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨b * u * b⁻¹, fun y hy => ?_, by group⟩
      rw [FUSSLEM.mem_Fx, VIII11M.rho_mul, VIII11M.rho_mul] at hy
      have h6 : F16.CoxeterSystem.geometricRepresentation cs b⁻¹ y ∈ FUSSLEM.Fx cs (v 0) := by
        rw [FUSSLEM.mem_Fx]
        have := congrArg (F16.CoxeterSystem.geometricRepresentation cs b⁻¹) hy
        rwa [VIII11M.rho_inv] at this
      rw [VIII11M.rho_mul, VIII11M.rho_mul, hu _ h6, VIII11M.rho_inv']
    · rintro ⟨u, hu, rfl⟩
      refine ⟨g * (b⁻¹ * u * b), ⟨b⁻¹ * u * b, fun y hy => ?_, rfl⟩, by group⟩
      rw [FUSSLEM.mem_Fx] at hy
      have h6 : F16.CoxeterSystem.geometricRepresentation cs b y ∈ FUSSLEM.Fx cs (b * v 0 * b⁻¹) := by
        rw [FUSSLEM.mem_Fx, VIII11M.rho_mul, VIII11M.rho_mul, VIII11M.rho_inv, hy]
      rw [VIII11M.rho_mul, VIII11M.rho_mul, hu _ h6, VIII11M.rho_inv]

theorem gen_act (c w : W) {N : ℕ} (p : Set W × (Fin (N + 1) → W)) : VI1STEP.parkGen c (act w p) = act w (VI1STEP.parkGen c p) := by
  unfold VI1STEP.parkGen act
  refine Prod.ext ?_ rfl
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨_, ⟨y, hy, rfl⟩, mul_assoc _ _ _⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨_, ⟨y, hy, rfl⟩, (mul_assoc _ _ _).symm⟩

theorem kappa : KAPPA := by
  intro B W _ _ M _ _ cs c N hN
  refine ⟨?_, fun p hp => ⟨gen_mem cs hN hp, fun w => ⟨act_mem cs hp w, gen_act c w p⟩⟩⟩
  rintro p b rfl
  unfold VI1STEP.parkGen
  refine ⟨rfl, fun i => ⟨fun h => ite_eq_left h, fun h => ?_, fun j hj h => ?_⟩⟩
  · dsimp only; rw [ite_eq_right (by omega), ite_eq_left h]
  · dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact congrArg p.2 (Fin.ext (by dsimp only; omega))

end Kap

/-! ## Part 4. The facet `A'` is determined by `A` and `D` -/

theorem linkdet : LINKDET := by
  intro B W _ _ M _ _ cs hM χ m hm st hst C D hC hD A A₁ A₂ hA h₁ h₂ l₁ l₂
  obtain ⟨g, s, rfl⟩ := hA
  obtain ⟨g₁, s₁, rfl⟩ := h₁
  obtain ⟨g₂, s₂, rfl⟩ := h₂
  obtain ⟨y, f, k, -⟩ := VIII11M.fct_ex hM χ hm hst hC g s
  obtain ⟨y₁, f₁, k₁, -⟩ := VIII11M.fct_ex hM χ hm hst hD g₁ s₁
  obtain ⟨y₂, f₂, k₂, -⟩ := VIII11M.fct_ex hM χ hm hst hD g₂ s₂
  have e : ∀ b ∈ D, y₁ b = y₂ b := fun b hb => (VIII11M.ml2 hM χ hm hst k k₁ l₁ hb).trans (VIII11M.ml2 hM χ hm hst k k₂ l₂ hb).symm
  ext v
  rw [k₁.vec, k₂.vec]
  constructor
  · rintro ⟨b, hb, rfl⟩; exact ⟨b, hb, by rw [e b hb]⟩
  · rintro ⟨b, hb, rfl⟩; exact ⟨b, hb, by rw [e b hb]⟩

end FANGAPC

/-! ## Part 5. The fans -/

namespace FANGAPC

open F1 F16 F74 FUSS FUSSPL FUSSRAY FUSSRED

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

section Fans
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m)

local notation "Vx" => FUSS.FussVtx B
local notation "QQ" => F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM
set_option quotPrecheck false in
local notation "RR" => fun a : Cop Bool Vx => ray χ m a.cp a.vx

include hM hm in

theorem ray_print (b : Bool) {v : Vx} (hv : v ∈ verts (P1OF.cpfL cs χ m)) : ray χ m b v = VIII11J.rp χ m b v := by
  obtain ⟨st, hst, -⟩ := VIII11M.st_ex (cs := cs) hM χ
  obtain ⟨p, hp⟩ := VIII11M.plab_ex hM χ hm
  have hp' : ∀ a ∈ FUSS.labelsM cs m, VIII11M.PlOf χ m a (p a) := fun a ha =>
    (VIII11M.lab_pc hM χ hm ((P1MK.mem_labels QQ m hm).1 ha) (hp a ha)).1
  rw [← VIII11J.rv_Th hM χ hst hm hp' b hv]
  obtain ⟨x, g, hx, h0, h1, rfl⟩ := (VIII11M.vert_VV hM χ hm v).1 hv
  rw [VIII11M.Th_VV hM χ hm hst hp' hx h0 h1, VIII11M.rv_cl χ, VIII11M.rr_phv]
  have hx' := (Pl_iff QQ (χ := χ) rfl x).1 hx
  have hh := hh_order QQ (χ := χ) rfl
  have h3 := (VV_spec QQ (χ := χ) rfl hm hx' g).2
  have e : HXRF.grp QQ g (lq QQ x) = F16.CoxeterSystem.geometricRepresentation cs g (lv χ x) := by rw [lv_eq QQ (χ := χ) rfl hm]; rfl
  rw [e, hh] at h3
  rw [e]
  cases b
  · rw [h3]; exact phv_same (by simp [bt]) _
  · rw [ray_tt QQ (χ := χ) rfl, h3, hh]; exact (rotL_phv _ _ _ _).trans (phv_same (by simp [bt]) _)

include hM hm in

theorem isFan_of {Φ : Finset (Finset (Cop Bool Vx))} (h : P12 cs χ m Φ) : FANONE.IsFan cs χ m Φ := by
  obtain ⟨hF, ⟨h1, h1'⟩, h2⟩ := h
  refine ⟨hF, fun b s => ?_⟩
  constructor
  · intro hs
    refine (h2 b s fun v hv => ?_).1 ⟨_, hs, rfl⟩
    exact (h1 ⟨b, v⟩).1 (VIII11J.down hF hs (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ hv)))
  · intro hs
    have hv : s ⊆ verts (P1OF.cpfL cs χ m) := fun v hv => face_vert QQ (χ := χ) rfl hm hs hv
    obtain ⟨c, hc, e⟩ := (h2 b s hv).2 hs
    refine VIII11J.down hF hc fun a ha => ?_
    obtain ⟨v, h3, rfl⟩ := Finset.mem_image.1 ha
    have h4 := (h1 ⟨b, v⟩).2 (hv h3)
    exact (VIII11J.sub_iff hF h4 hc).1 (e ▸ VIII11J.cone_mono' (Finset.singleton_subset_iff.2 ha)) (Finset.mem_singleton_self _)

omit [DecidableEq B] in
theorem vert_iff (v : Vx) : v ∈ verts (P1OF.cpfL cs χ m) ↔ {v} ∈ P1OF.cpfL cs χ m := by
  unfold verts
  rw [Finset.mem_filter, Finset.mem_biUnion]
  exact ⟨fun h => h.2, fun h => ⟨⟨_, h, Finset.mem_singleton_self v⟩, h⟩⟩

include hM hm in

theorem p12_of {Φ : Finset (Finset (Cop Bool Vx))} (h : FANONE.IsFan cs χ m Φ) : P12 cs χ m Φ := by
  have h1 : ∀ a : Cop Bool Vx, {a} ∈ Φ ↔ a.vx ∈ verts (P1OF.cpfL cs χ m) := fun a => by
    rw [vert_iff, ← h.2 a.cp {a.vx}, Finset.image_singleton]
  have hr := (unitProof_FUSSRAY B W M cs hM χ m hm).2.1
  refine ⟨h.1, ⟨h1, fun a ha => ⟨(hr a.vx ha a.cp).1, fun a' ha' t ht e => ?_⟩⟩, fun b A hA => ⟨?_, fun hs => ⟨_, (h.2 b A).2 hs, rfl⟩⟩⟩
  · obtain ⟨e1, e2⟩ := (hr a.vx ha a.cp).2 a'.vx ha' a'.cp t ht e
    cases a; cases a'; dsimp only at e1 e2; rw [e1, e2]
  · rintro ⟨c, hc, e⟩
    refine (h.2 b A).1 (VIII11J.down h.1 hc fun a ha => ?_)
    obtain ⟨v, h3, rfl⟩ := Finset.mem_image.1 ha
    exact (VIII11J.sub_iff h.1 ((h1 ⟨b, v⟩).2 (hA h3)) hc).1 (e ▸ VIII11J.cone_mono' (Finset.singleton_subset_iff.2 ha)) (Finset.mem_singleton_self _)

include hM in
/-- for `m ≥ 2` the fan is the printed fan `Fan_m` -/
theorem fan_two (hm2 : 2 ≤ m) {st : B → B} (hst : FUSSLEM.IsStar χ st) {Φ : Finset (Finset (Cop Bool Vx))} (h : FANONE.IsFan cs χ m Φ) : conesOf χ m Φ = VIII11M.Fanm χ st m := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨vt, hV⟩ := FUSSFAN.mdl_ex cs hM χ (m := m) hm1
  obtain ⟨hcert⟩ := FUSSFAN.cert cs χ hM hV hm2
  have hF : F75.IsCompleteFan ⊤ RR (FUSSFAN.Xi cs χ m vt) :=
    F76.CertSound.fanCertSound_core F78.FanPlug.fanCert_plug.1 F78.FanPlug.fanCert_plug.2.1 F78.FanPlug.fanCert_plug.2.2 _ _ _ _ _ hcert
  have hX : FANONE.IsFan cs χ m (FUSSFAN.Xi cs χ m vt) := ⟨hF, FUSSFAN.halves cs χ hM hV hm1⟩
  have e : Φ = FUSSFAN.Xi cs χ m vt := (FANONE.exactlyone B W M cs hM χ m hm1).1.unique h hX
  rw [VIII11J.Fanm_pts hM χ hst hm2 hV hF, e]; rfl

include hM in
/-- for `m = 1` the fan is the doubled cluster fan `Fan(W)` -/
theorem fan_one {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {Φ : Finset (Finset (Cop Bool Vx))}
    (h : FANONE.IsFan cs χ 1 Φ) : conesOf χ 1 Φ = FANZETA.cones cs χ ω k :=
  (FANONE.atone B W M cs hM χ ω hω k hk).2.2.1 _ Φ ((FANONE.exactlyone B W M cs hM χ 1 le_rfl).2.1 Φ h)

include hM in
/-- for `m ≥ 2` the fan has the property (3) -/
theorem p3_of (hm2 : 2 ≤ m) {Φ : Finset (Finset (Cop Bool Vx))} (h : FANONE.IsFan cs χ m Φ) : P3 cs χ m Φ := by
  obtain ⟨st, hst, -⟩ := VIII11M.st_ex (cs := cs) hM χ
  have e := fan_two hM χ hm2 hst h
  obtain ⟨-, -, -, ⟨h1, h2, h3⟩, -⟩ := VIII11J.t111 hM χ hst hm2
  have key : ∀ φ : (B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ), (fun σ => φ '' σ) '' VIII11M.Fanm χ st m = VIII11M.Fanm χ st m →
      ∀ c ∈ Φ, ∃ c' ∈ Φ, φ '' F75.coneOf RR c = F75.coneOf RR c' := by
    intro φ hφ c hc
    have h4 : F75.coneOf RR c ∈ VIII11M.Fanm χ st m := by rw [← e]; exact ⟨c, hc, rfl⟩
    have h5 : φ '' F75.coneOf RR c ∈ VIII11M.Fanm χ st m := by rw [← hφ]; exact ⟨_, h4, rfl⟩
    rw [← e] at h5
    exact h5
  exact ⟨fun w => key _ (h1 w), key _ h2, key _ h3⟩

end Fans

theorem fans : FANS := by
  intro B W _ _ M _ _ cs hM χ m hm
  refine ⟨fun b v hv => ray_print hM χ hm b hv, fun hn => ?_, fun hm2 => ?_, fun Φ h => ⟨fun hm2 st hst => fan_two hM χ hm2 hst (isFan_of hM χ hm h), ?_⟩⟩
  ·
    obtain ⟨-, Φ, h0, h1, h2, h3, h4, h5⟩ := JOIN68.viii_9_4 B W M cs hM hn χ m hm
    exact ⟨Φ, ⟨h0, h1, h2⟩, h3, h4, h5⟩
  · obtain ⟨Φ, h, -⟩ := (FANONE.exactlyone B W M cs hM χ m hm).1
    exact ⟨Φ, p12_of hM χ hm h, p3_of hM χ hm2 h⟩
  · rintro rfl
    refine ⟨(FANCOUNT.unitProof_FANCOUNT B W M cs hM χ).1, fun ω hω k hk => ?_⟩
    exact fan_one hM χ hω hk (isFan_of hM χ hm h)

theorem unitProof_FANGAPC : UNIT_FANGAPC := ⟨fans, length, move, slices, labelsets, kappa, linkdet⟩

end FANGAPC
