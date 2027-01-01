/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fantwo
public import Library.Steps.Fanlink
public import Library.Steps.Fandet
public import Library.Steps.Fanex

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FANPAIRS

open F1 F16 F74 FANCHAR FANTRUNC FANCUTF FANTWO
open HXT41 (levIdx)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Defs
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- The class `[x; y]` of a place `x` over the label `b` with the lift number `m` and a vector `y`: the pair (label, `(-1)^m y`). -/
noncomputable def cls (b : B →₀ ℝ) (m : ℤ) (y : B →₀ ℝ) : CPFVtx B := ⟨b, ((-1 : ℝ) ^ m) • y⟩

/-- The set `[C, g]_s` of the classes `[a; g l_a]` for the lifts `a` of the cluster `C` (listed by `a`) with times in `[s, s+h+1]`. -/
def vset (χ : Bicolouring cs) (a : B → B →₀ ℝ) (g : W) (s : ℤ) : Set (CPFVtx B) :=
  {v | ∃ i m, s ≤ time χ (a i) m ∧ time χ (a i) m ≤ s + χ.order + 1 ∧
    v = cls (a i) m (F16.CoxeterSystem.geometricRepresentation cs g (lft χ m (xv χ (a i))))}

end Defs

/-- (1) `[C, g]_s = [C, g C_s]_{s+1}`. (2) The classes `[x; y]` with `y` in the orbit of
`l_x` are the vertices of `CPF(W)`; two pairs have the same class only if the labels are equal and `y' = (-1)^(m' - m) y`; and for each `s` the sets
`[C, g]_s` are the facets. (3) `[C, g]_s = [C', g']_s` only if `C = C'` and `g = g'`.

Source: in the paper on the doubled fan, the passage before Theorem B that describes the vertices
and the facets of CPF(W) by classes [b;y] of lifts, and Lemma 5.1; in the paper on the geometry,
Theorem 2.13 and Lemma 2.8. This is a step towards those statements, for m = 1.

Hand proof: The class of the lift number m of a label b, with a point y, is the pair (b, (-1)^m y).
Let C_s be the product of the reflections in the roots of the lifts of the cluster C at the time s,
and let l be the weight vector of a lift at the time t. If s < t <= s+h+1, then C_s fixes l. If t =
s, then C_s l = gamma l, and gamma l is the negative of the vector of the next lift. So the class of
the next lift at the point g C_s l' is the class of the old lift at the point g l, and the set of
classes for (C,g) in the window from s is the set for (C, g C_s) in the window from s+1. For s = 0
all lifts in the window have the number m = 0, and the set of classes is the definition of a facet
of CPF(W). By induction on s, upwards and downwards, the sets for each s are exactly the facets. For
the vertices: m = 0 gives every vertex, and conversely (-1)^m times the vector of the lift number m
is gamma^m x_b, which is in the orbit of x_b. Two classes are equal if and only if the labels agree
and the signs (-1)^m y agree, which is the rule for the shift. If (C,g) and (C',g') give the same
set at the same s, then the labels agree, so C = C'; each label has one lift in the window, so g and
g' have the same values on all vectors of these lifts; these vectors span V, and the reflection
representation is faithful, so g = g'.

Fidelity: Only m = 1 is stated. The printed Theorem B also says that the cones form a complete
simplicial fan; that part is not in this statement. The parts of Lemma 5.1 for general m and for the
rays are not here. The weight vector x_b of the code solves x - gamma x = b, as the printed l_x
does, so the weight vectors are the printed ones, up to the convention for the labels: the labels of
the code are beta(x) = c_0 d_x, and gamma in the code is c_1 c_0. -/
def CLASSES : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    (∀ a : B → B →₀ ℝ, Lists χ a → ∀ s : ℤ, ∃ c : W, (∀ v, F16.CoxeterSystem.geometricRepresentation cs c v = CR χ a s v) ∧
      ∀ g : W, vset χ a g s = vset χ a (g * c) (s + 1)) ∧
    ((∀ v : CPFVtx B, v ∈ verts (cpf cs χ) ↔ ∃ b ∈ aPos cs, ∃ (m : ℤ) (g : W), v = cls b m (F16.CoxeterSystem.geometricRepresentation cs g (lft χ m (xv χ b)))) ∧
      (∀ (b b' y y' : B →₀ ℝ) (m m' : ℤ), cls b m y = cls b' m' y' ↔ b = b' ∧ y' = ((-1 : ℝ) ^ (m' - m)) • y) ∧
      ∀ (s : ℤ) (F : Finset (CPFVtx B)), F ∈ facets (cpf cs χ) ↔ ∃ a g, Lists χ a ∧ (F : Set (CPFVtx B)) = vset χ a g s) ∧
    ∀ (a a' : B → B →₀ ℝ), Lists χ a → Lists χ a' → ∀ (g g' : W) (s : ℤ), vset χ a g s = vset χ a' g' s → Finset.univ.image a = Finset.univ.image a' ∧ g = g'

/-- All pairs of a vertex of `[C, g]_s` and a vertex of `[D, g']_s` are linked if and only if
`g' = g r_s(C, D)`.

Source: Proposition 5.7 of the paper on the doubled fan and Proposition 2.26 of the paper on the
geometry (when two facets span a maximal cone).

Hand proof: First take s = 0. The two facets are linked (each vertex of one is in the linked
relation mixedAdj with each vertex of the other; this relation is equal to the printed one by the
theorem on linked pairs, UNIT_FANLINK) if and only if the triple (C, D, r0), r0 = g^(-1) g',
satisfies all mixed adjacencies. By the description of linked pairs through lifts, this says that
the inner product of r0 l_b with each l_a, a in C, is <l_a,l_b> if t_a <= t_b+1 and <l_a, gamma l_b>
otherwise. The vector y(b) = (sum of G_ab l_a over t_a >= 0, with gamma l_a for the terms before the
cut) has the same inner products: one moves the cut step by step with the elements C_s and uses that
C_s fixes the lifts after s and acts as gamma on those at s. The l_a span V, so r0 l_b = y(b) for
all b in D, and this is the defining property of the transition element. Conversely, for each pair
(C,D) an element with all mixed adjacencies exists (an earlier theorem of the library), and it is
the transition element by the same argument. For general s one uses r_(s+1) = C_s r_s D_s, C_s^2 =
D_s^2 = 1, and the equality of the facets for (C,g) at s and (C, g C_s) at s+1; induction on s in
both directions gives the claim.

Fidelity: Same criterion, for m = 1. The base step differs from the printed proof, which does not
use the existence of a linked element as an earlier theorem. The matrix G and the transition element
enter through their defining properties, not as chosen objects. The times are taken modulo 2(h+2),
through any decoration of the labels. -/
def PAIRS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
      ∀ (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ), Lists χ a → Lists χ a' → IsWindow χ a a' G → ∀ (s : ℤ) (r : W), IsTrans χ a a' G s r → ∀ g g' : W,
        (∀ v ∈ vset χ a g s, ∀ v' ∈ vset χ a' g' s, mixedAdj cs χ ω k v v') ↔ g' = g * r

/-- For each basis `β` of the real vector space `V ⊕ iV` there is a sign `ε`, not 0, such that for every finite
irreducible Coxeter system with the node set `B`, all clusters `C`, `D` (listed by `a`, `a'`) and every `g`, the determinant of the vectors
`u_a = ρ₁[a; g l_a]`, `v_b = ρ₂[b; g r_0 l_b]` is not 0 and has the sign `ε o(C) o(D)`.

Source: Proposition 5.8 of the paper on the doubled fan (the sign of the determinant of the
generators of a maximal cone).

Hand proof: Let S be the double of the basis of the simple roots of V, a basis of the real space V +
iV, and let eps be the sign of the determinant of S in the basis beta of V + iV. The element g acts
on both copies of V, so it multiplies the determinant by det(g)^2 = 1 > 0; we may take g = 1. The
change of the basis of V to the vectors l_a, a in C, acts on both copies and multiplies the
determinant by a square, which is positive. In this basis the generators of the first kind are cos
and sin multiples of the basis vectors, and after elimination the determinant is, up to a positive
factor, det( sin(pi E_ab/(h+2)) G_ab ). As 0 < pi/(h+2) < pi/(h+1), the sign law says that this is
not zero and has the sign of det G. The sign of det G is the product of the orientations o(C) o(D)
of the two lists.

Fidelity: The statement is for s = 0. The common sign depends on beta only through the orientation
of V + iV (the printed V_C), and on the set of the nodes. The clusters are given as lists, so the
order of the generators is fixed by the lists. Otherwise the statement is the printed one for m = 1. -/
def DET : Prop :=
  ∀ (B : Type) [Fintype B] [DecidableEq B] (β : Module.Basis (B ⊕ B) ℝ ((B →₀ ℝ) × (B →₀ ℝ))), ∃ ε : SignType, ε ≠ 0 ∧
    ∀ (W : Type) (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
      ∀ k, IsDecoration cs χ k → ∀ (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ), Lists χ a → Lists χ a' → IsWindow χ a a' G → ∀ r : W, IsTrans χ a a' G 0 r →
        ∀ g : W, β.det (Sum.elim (fun i => xiRay χ k ⟨false, ⟨a i, F16.CoxeterSystem.geometricRepresentation cs g (xv χ (a i))⟩⟩)
            fun j => xiRay χ k ⟨true, ⟨a' j, F16.CoxeterSystem.geometricRepresentation cs (g * r) (xv χ (a' j))⟩⟩) ≠ 0 ∧
          SignType.sign (β.det (Sum.elim (fun i => xiRay χ k ⟨false, ⟨a i, F16.CoxeterSystem.geometricRepresentation cs g (xv χ (a i))⟩⟩)
            fun j => xiRay χ k ⟨true, ⟨a' j, F16.CoxeterSystem.geometricRepresentation cs (g * r) (xv χ (a' j))⟩⟩)) = ε * FANDET.ori a * FANDET.ori a'

/-- Let `c` be the vertex set of a maximal cone and `v ∈ c`. There are exactly two maximal cones whose sets of vertices
contain `c \ {v}`: `c` and one more, `c'`; and a linear form that is 0 on the wall is positive on the ray of `v` and negative on the ray of each vertex of
`c'` that is not in `c`.

Source: Proposition 5.9 of the paper on the doubled fan and Proposition 2.28 of the paper on the
geometry (each wall is in exactly two maximal cones, on opposite sides).

Hand proof: Let c be a facet of the complex of the doubled fan and v in c. The closedness of the
complex (each face of codimension one is in exactly two facets) gives exactly one other facet c'
that contains c without v. The generators of c are linearly independent, so there is a linear form l
that is 1 on the ray of v and 0 on the other rays of c. By the theorem that the two cones lie on
opposite sides of their wall, l is negative on each ray of c' that is not in c. As c and c' have the
same number of rays and are different, c' has such a ray.

Fidelity: Same content for m = 1. The formal proof takes closedness and the opposite sides from
earlier theorems of the library; the printed proof derives them from the flips and from the sign of
the determinant. -/
def WALLS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → ∀ c ∈ facets (Xi cs χ ω k), ∀ v ∈ c,
      ∃ c' ∈ facets (Xi cs χ ω k), c' ≠ c ∧ (∀ d ∈ facets (Xi cs χ ω k), c.erase v ⊆ d ↔ d = c ∨ d = c') ∧
        ∃ l : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, (∀ u ∈ c.erase v, l (xiRay χ k u) = 0) ∧ 0 < l (xiRay χ k v) ∧ (∃ u ∈ c', u ∉ c) ∧ ∀ u ∈ c', u ∉ c → l (xiRay χ k u) < 0

/-- Let `r = r_0(C, D)`. If a combination with coefficients `≥ 0` of the vectors `l_a`, `a ∈ C`, `t_a ≥ 1`, and `r l_b`, `b ∈ D`,
`t_b ≤ h` (lifts in `[0, h+1]`), is 0, then all coefficients are 0.

Source: a step towards Lemma 5.12 of the paper on the doubled fan; it is not that lemma itself.

Hand proof: In a maximal cone the rays of the first kind have the imaginary part sin(pi t_a/(h+2))
l_a, and those of the second kind sin(pi (t_b+1)/(h+2)) r l_b. All these sines are positive, except
those for t_a = 0 and for t_b = h+1, which are zero. Suppose that a combination of the l_a and r l_b
with coefficients c >= 0, taken over the rays with a non-zero sine, is zero. Divide each coefficient
by its sine. The new coefficients are again >= 0, and the imaginary part of the combination of the
rays is the given sum, so it is zero. The pointedness theorem for a maximal cone says that a
non-negative combination of the rays with imaginary part zero has the coefficient zero at each ray
whose sine is not zero. So all c are zero.

Fidelity: The printed lemma determines the maximal cones that contain a generic real point p, for
all m. This is a related statement for m = 1, the pointedness of the cone of the vectors l_a and r
l_b; the printed proof of Lemma 5.12 uses Proposition 5.10 in its place. -/
def POINTED : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ), Lists χ a → Lists χ a' → IsWindow χ a a' G → ∀ r : W, IsTrans χ a a' G 0 r →
      ∀ c c' : B → ℝ, (∀ i, 0 ≤ c i) → (∀ j, 0 ≤ c' j) → (∀ i, levIdx χ (a i) = 0 → c i = 0) → (∀ j, levIdx χ (a' j) = χ.order + 1 → c' j = 0) →
        ∑ i, c i • xv χ (a i) + F16.CoxeterSystem.geometricRepresentation cs r (∑ j, c' j • xv χ (a' j)) = 0 → (∀ i, c i = 0) ∧ ∀ j, c' j = 0

def UNIT_FANPAIRS : Prop := CLASSES ∧ PAIRS ∧ DET ∧ WALLS ∧ POINTED

end FANPAIRS

namespace FANPAIRS

open F1 F16 F74 FANCHAR FANTRUNC FANCUTF FANTWO SGAL SGAL.Gal
open HXT41 (levIdx)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem neg1_mul {B : Type} (m n : ℤ) (v : B →₀ ℝ) : ((-1 : ℝ) ^ m) • ((-1 : ℝ) ^ n) • v = ((-1 : ℝ) ^ (m + n)) • v := by
  rw [smul_smul, zpow_add₀ (by norm_num)]

theorem even_add_self (m : ℤ) : Even (m + m) := ⟨m, rfl⟩

theorem cls_iff {B : Type} (b b' y y' : B →₀ ℝ) (m m' : ℤ) : cls b m y = cls b' m' y' ↔ b = b' ∧ y' = ((-1 : ℝ) ^ (m' - m)) • y := by
  unfold cls
  rw [CPFVtx.mk.injEq]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := congrArg (fun v => ((-1 : ℝ) ^ m') • v) h
    simp only [neg1_mul] at h1
    rw [show ((-1 : ℝ) ^ (m' + m')) = 1 from (even_add_self m').neg_one_zpow, one_smul] at h1
    rw [← h1, show m' + m = (m' - m) + (m + m) by ring, zpow_add₀ (by norm_num), (even_add_self m).neg_one_zpow, mul_one]
  · rw [h, neg1_mul, show m' + (m' - m) = (m' + m') + (-(m + m)) + m by ring, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), (even_add_self m').neg_one_zpow,
      (even_add_self m).neg.neg_one_zpow, one_mul, one_mul]

section
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

variable {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a a' G)

/-- the class of a lift at the point `g l` -/
theorem cls_eq (b : B →₀ ℝ) (m : ℤ) (g : W) : cls b m (ρ g (lft χ m (xv χ b))) = ⟨b, ρ g (ρ ((χ.prod true * χ.prod false) ^ m) (xv χ b))⟩ := by
  unfold cls lft
  rw [map_smul, neg1_mul, (even_add_self m).neg_one_zpow, one_smul]

include hM ha in
theorem lev_range (i : B) : (0 : ℤ) ≤ levIdx χ (a i) ∧ (levIdx χ (a i) : ℤ) ≤ χ.order + 1 := by
  have := FANFLIP.ap cs χ hM ha i
  constructor <;> linarith

theorem time_zero (v : B →₀ ℝ) : time χ v 0 = levIdx χ v := by unfold time; ring

theorem lft_zero (v : B →₀ ℝ) : lft χ 0 v = v := FANFLIP.lft_zero cs χ v

include hM ha in
theorem vset_zero (g : W) : vset χ a g 0 = {v | ∃ i, v = ⟨a i, ρ g (xv χ (a i))⟩} := by
  ext v
  have key : ∀ i, cls (a i) 0 (ρ g (lft χ 0 (xv χ (a i)))) = ⟨a i, ρ g (xv χ (a i))⟩ := fun i => by unfold cls; rw [zpow_zero, one_smul, lft_zero]
  have hl := lev_range cs χ hM ha
  constructor
  · rintro ⟨i, m, h1, h2, rfl⟩
    have : m = 0 := time_inj cs χ h1 h2 (by rw [time_zero]; exact (hl i).1) (by rw [time_zero, zero_add]; exact (hl i).2)
    subst this
    exact ⟨i, key i⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, 0, by rw [time_zero]; exact (hl i).1, by rw [time_zero, zero_add]; exact (hl i).2, (key i).symm⟩

theorem lft_next (m : ℤ) (v : B →₀ ℝ) : lft χ (m + 1) v = -gam χ (lft χ m v) := by rw [lft_gam, neg_neg]

theorem cls_next (b : B →₀ ℝ) (m : ℤ) (y : B →₀ ℝ) : cls b (m + 1) (-y) = cls b m y := by
  rw [cls_iff]; exact ⟨rfl, by rw [show m - (m + 1) = -1 by ring]; simp⟩

include hM ha in
theorem vset_step {s : ℤ} {c : W} (hc : ∀ v, ρ c v = CR χ a s v) (g : W) : vset χ a g s = vset χ a (g * c) (s + 1) := by
  ext v
  have e1 : ∀ i m, s < time χ (a i) m → time χ (a i) m ≤ s + χ.order + 1 → ρ (g * c) (lft χ m (xv χ (a i))) = ρ g (lft χ m (xv χ (a i))) := fun i m h1 h2 => by
    rw [FANFLIP.mul_ap, hc, CR_low cs χ hM ha h1 (by omega)]
  have e2 : ∀ i m, time χ (a i) m = s → cls (a i) (m + 1) (ρ (g * c) (lft χ (m + 1) (xv χ (a i)))) = cls (a i) m (ρ g (lft χ m (xv χ (a i)))) := fun i m h => by
    rw [FANFLIP.mul_ap, hc, lft_next, CR_neg cs χ hM ha, ← h, CR_at' cs χ hM ha, map_neg, cls_next]
  constructor
  · rintro ⟨i, m, h1, h2, rfl⟩
    rcases h1.eq_or_lt with h | h
    · exact ⟨i, m + 1, by rw [time_succ]; omega, by rw [time_succ]; omega, (e2 i m h.symm).symm⟩
    · exact ⟨i, m, h, by omega, by rw [e1 i m h h2]⟩
  · rintro ⟨i, m, h1, h2, rfl⟩
    by_cases h : time χ (a i) m ≤ s + χ.order + 1
    · exact ⟨i, m, by omega, h, by rw [e1 i m (by omega) h]⟩
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by ring⟩
      have ht := time_succ cs χ (a i) n
      exact ⟨i, n, by omega, by omega, e2 i n (by omega)⟩

include hM ha in
/-- an element of the group that agrees with another one on the weight vectors of one window -/
theorem elt_eq {g g' : W} (s : ℤ) (h : ∀ i m, s ≤ time χ (a i) m → time χ (a i) m ≤ s + χ.order + 1 → ρ g (lft χ m (xv χ (a i))) = ρ g' (lft χ m (xv χ (a i)))) : g = g' := by
  refine F16.Glue.geometricRepresentation_injective cs (LinearMap.ext fun v => ?_)
  have key : ρ g'⁻¹ (ρ g v) - v = 0 := by
    refine sep cs χ hM ha s fun i m h1 h2 => ?_
    have e1 : ip M (lft χ m (xv χ (a i))) (ρ g'⁻¹ (ρ g v)) = ip M (ρ g' (lft χ m (xv χ (a i)))) (ρ g v) := by
      rw [← gfi cs g' (lft χ m (xv χ (a i))), ← FANFLIP.mul_ap, mul_inv_cancel, map_one]; rfl
    rw [ip_sub, e1, ← h i m h1 h2, gfi, sub_self]
  have := congrArg (ρ g') (sub_eq_zero.1 key)
  rwa [← FANFLIP.mul_ap, mul_inv_cancel, map_one] at this

include hM ha ha' in
theorem vset_inj {g g' : W} {s : ℤ} (h : vset χ a g s = vset χ a' g' s) : Finset.univ.image a = Finset.univ.image a' ∧ g = g' := by
  have h1 : ∀ i m, s ≤ time χ (a i) m → time χ (a i) m ≤ s + χ.order + 1 → ∃ j, a i = a' j ∧ ρ g (lft χ m (xv χ (a i))) = ρ g' (lft χ m (xv χ (a i))) := by
    intro i m h1 h2
    have : cls (a i) m (ρ g (lft χ m (xv χ (a i)))) ∈ vset χ a' g' s := h ▸ ⟨i, m, h1, h2, rfl⟩
    obtain ⟨j, m', h3, h4, h5⟩ := this
    obtain ⟨h6, h7⟩ := (cls_iff _ _ _ _ _ _).1 h5
    rw [← h6] at h3 h4 h7
    obtain rfl := time_inj cs χ h1 h2 h3 h4
    refine ⟨j, h6, ?_⟩
    rw [h7, sub_self, zpow_zero, one_smul]
  have h2 : ∀ j, ∃ i, a i = a' j := by
    intro j
    obtain ⟨m, hm1, hm2⟩ := winnum cs χ hM ha' s j
    have : cls (a' j) m (ρ g' (lft χ m (xv χ (a' j)))) ∈ vset χ a g s := h ▸ ⟨j, m, hm1, hm2, rfl⟩
    obtain ⟨i, m', -, -, h5⟩ := this
    exact ⟨i, ((cls_iff _ _ _ _ _ _).1 h5).1.symm⟩
  constructor
  · ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨m, hm1, hm2⟩ := winnum cs χ hM ha s i
      obtain ⟨j, hj, -⟩ := h1 i m hm1 hm2
      exact ⟨j, hj.symm⟩
    · rintro ⟨j, rfl⟩; exact h2 j
  · exact elt_eq cs χ hM ha s fun i m h3 h4 => (h1 i m h3 h4).choose_spec.2

include hM in
theorem facet_iff (s : ℤ) (F : Finset (CPFVtx B)) : F ∈ facets (cpf cs χ) ↔ ∃ a g, Lists χ a ∧ (F : Set (CPFVtx B)) = vset χ a g s := by
  induction s using Int.induction_on with
  | zero =>
    rw [F74.Act.mem_facets_cpf_iff]
    constructor
    · rintro ⟨C, hC, u, rfl⟩
      obtain ⟨a, ha, rfl⟩ := FANDET.exists_list cs χ hC
      refine ⟨a, u, ha, ?_⟩
      rw [vset_zero cs χ hM ha]
      ext v; simp [eq_comm]
    · rintro ⟨a, g, ha, h⟩
      refine ⟨_, ha.2, g, ?_⟩
      rw [vset_zero cs χ hM ha] at h
      apply Finset.coe_injective
      rw [h]; ext v; simp [eq_comm]
  | succ n ih =>
    rw [ih]
    constructor
    · rintro ⟨a, g, ha, h⟩
      obtain ⟨c, hc⟩ := CR_W cs χ hM ha n
      exact ⟨a, g * c, ha, by rw [h, vset_step cs χ hM ha hc]⟩
    · rintro ⟨a, g, ha, h⟩
      obtain ⟨c, hc⟩ := CR_W cs χ hM ha n
      exact ⟨a, g * c⁻¹, ha, by rw [h, vset_step cs χ hM ha hc, inv_mul_cancel_right]⟩
  | pred n ih =>
    rw [ih]
    constructor
    · rintro ⟨a, g, ha, h⟩
      obtain ⟨c, hc⟩ := CR_W cs χ hM ha (-(n : ℤ) - 1)
      exact ⟨a, g * c⁻¹, ha, by rw [h, vset_step cs χ hM ha hc, inv_mul_cancel_right, sub_add_cancel]⟩
    · rintro ⟨a, g, ha, h⟩
      obtain ⟨c, hc⟩ := CR_W cs χ hM ha (-(n : ℤ) - 1)
      exact ⟨a, g * c, ha, by rw [h, vset_step cs χ hM ha hc, sub_add_cancel]⟩

theorem winLift_eq (v b : B →₀ ℝ) (h0 : ¬ (levIdx χ v : ℤ) < levIdx χ b - χ.order) : F79.winLift χ (levIdx χ b + 1) v = lft χ (num χ v b) v := by
  unfold F79.winLift num
  rw [ite_eq_right h0]
  by_cases h : levIdx χ v ≤ levIdx χ b + 1
  · rw [ite_eq_left h, ite_eq_left (by omega), lft_zero]
  · rw [ite_eq_right h, ite_eq_right (by omega)]
    unfold lft; rw [zpow_neg_one, zpow_neg_one, inv_neg_one, neg_one_smul]

include hM ha ha' hG in

theorem win_det : FANDET.IsWindow χ a a' G := by
  obtain ⟨G', hG', -⟩ := (FANDET.unitProof_FANDET B W M cs hM χ).2.1 a a' ha ha'
  have hP := FANDET.pair cs χ hM ha ha' hG'
  have h1 : IsWindow χ a a' G' := fun j => by
    conv_lhs => rw [hG' j]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : (levIdx χ (a i) : ℤ) < levIdx χ (a' j) - χ.order
    · rw [show G' i j = 0 from hP.G_far h, zero_smul, zero_smul]
    · rw [winLift_eq cs χ _ _ h]
  obtain ⟨G0, -, hu⟩ := ((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a a' ha ha').1
  rwa [show G = G' by rw [hu G hG, hu G' h1]]

/-! the pairs of facets -/

include hM ha ha' hG in
/-- the inner products of the weight vectors of `C` with the vectors `y` -/
theorem ip_yG {s : ℤ} {i j : B} {m n : ℤ} (hi1 : s ≤ time χ (a i) m) (hi2 : time χ (a i) m ≤ s + χ.order + 1) (hj1 : s ≤ time χ (a' j) n)
    (hj2 : time χ (a' j) n ≤ s + χ.order + 1) :
    ip M (lft χ m (xv χ (a i))) (yG χ a a' G s j n) = ip M (lft χ m (xv χ (a i))) (if time χ (a i) m ≤ time χ (a' j) n + 1 then lft χ n (xv χ (a' j)) else gam χ (lft χ n (xv χ (a' j)))) := by
  have step : ∀ k : ℕ, s + k ≤ time χ (a i) m → s + k ≤ time χ (a' j) n + 1 → ip M (lft χ m (xv χ (a i))) (yG χ a a' G s j n) = ip M (lft χ m (xv χ (a i))) (yG χ a a' G (s + k) j n) := by
    intro k
    induction k with
    | zero => intro _ _; simp
    | succ k ih =>
      intro h1 h2
      push_cast at h1 h2
      rw [ih (by omega) (by omega), ← yG_step cs χ hM ha ha' hG (by omega) (by omega)]
      obtain ⟨c, hc⟩ := CR_W cs χ hM ha (s + k)
      have : lft χ m (xv χ (a i)) = CR χ a (s + k) (lft χ m (xv χ (a i))) := (CR_low cs χ hM ha (by omega) (by omega)).symm
      conv_lhs => rw [this, ← hc, ← hc, gfi]
      push_cast; rw [add_assoc]
  have hC := clu cs χ hM ha
  split_ifs with hle
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, s + k = time χ (a i) m := ⟨(time χ (a i) m - s).toNat, by rw [Int.toNat_of_nonneg (by omega)]; ring⟩
    rw [step k (by omega) (by omega), hk]
    have e2 := ((FANCUTF.unitProof_FANCUTF B W M cs hM χ a ha).2.2 (a' j) (mem_ap cs χ ha' j) n _ (fun i => G i j) (fun i => numwin cs χ hM ha ha' i j n)
      (expl cs χ hG j n) (time χ (a i) m) (by omega) (by omega)).2.1
    change ip M _ (yv χ a _ _ _) = _
    rw [e2, ip_sub, ip_sum, Finset.sum_eq_zero, sub_zero]
    intro i' _
    split_ifs with hlt
    · have h3 := (numwin cs χ hM ha ha' i' j n).1
      have := hC.van _ _ _ _ (mC cs χ hM ha i' (n + num χ (a i') (a' j))) (mC cs χ hM ha i m) (by omega) (by rw [SGINST.gal_h]; omega)
      rw [ip_smul, lX cs χ hM]
      exact mul_eq_zero_of_right _ this
    · unfold ip; simp
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, s + k = time χ (a' j) n + 1 := ⟨(time χ (a' j) n + 1 - s).toNat, by rw [Int.toNat_of_nonneg (by omega)]; ring⟩
    rw [step k (by omega) (by omega), hk, yG_top cs χ hM ha ha' hG rfl]

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

include hM ha ha' hG hω hk in
/-- a sheet of the library is the transition element at the time 0 -/
theorem sheet_trans {r0 : W} (h : SheetAdj cs χ ω k (Finset.univ.image a) (Finset.univ.image a') r0) : IsTrans χ a a' G 0 r0 := by
  have hl := lev_range cs χ hM ha
  have hl' := lev_range cs χ hM ha'
  intro j m h1 h2
  obtain rfl : m = 0 := time_inj cs χ h1 h2 (by rw [time_zero]; exact (hl' j).1) (by rw [time_zero, zero_add]; exact (hl' j).2)
  refine sub_eq_zero.1 (sep cs χ hM ha 0 fun i m h3 h4 => ?_)
  obtain rfl : m = 0 := time_inj cs χ h3 h4 (by rw [time_zero]; exact (hl i).1) (by rw [time_zero, zero_add]; exact (hl i).2)
  rw [ip_sub, ip_yG cs χ hM ha ha' hG h3 h4 h1 h2, sub_eq_zero]
  have hadj := h (a i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)) (a' j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hlink := (FANLINK.unitProof_FANLINK B W M cs hM χ ω hω k hk (a i) (mem_ap cs χ ha i) (a' j) (mem_ap cs χ ha' j)).2 (xv χ (a i)) (ρ r0 (xv χ (a' j))) ⟨1, by rw [map_one]; rfl⟩ ⟨r0, rfl⟩
  rw [time_zero, time_zero, lft_zero, lft_zero]
  have hh1 := hl i; have hh2 := hl' j
  split_ifs with hle
  · obtain ⟨g, hg1, hg2⟩ := (hlink 0 0 (by simp only [FANLINK.time]; omega) (by simp only [FANLINK.time]; omega)).1 hadj
    change ρ g (lft χ 0 _) = _ at hg1
    change ρ g (lft χ 0 _) = _ at hg2
    rw [lft_zero, zpow_zero, one_smul] at hg1 hg2
    rw [← hg2]
    conv_lhs => rw [← hg1, gfi]
  · obtain ⟨g, hg1, hg2⟩ := (hlink 0 1 (by simp only [FANLINK.time]; omega) (by simp only [FANLINK.time]; omega)).1 hadj
    change ρ g (lft χ 0 _) = _ at hg1
    change ρ g (lft χ 1 _) = _ at hg2
    rw [lft_zero, zpow_zero, one_smul] at hg1
    rw [show (1 : ℤ) = 0 + 1 by ring, lft_next, lft_zero, map_neg, zero_add, zpow_one, neg_one_smul, neg_inj] at hg2
    rw [← hg2]
    conv_lhs => rw [← hg1, gfi]

include hM ha ha' hG hω hk in
theorem trans_sheet {r : W} (h : IsTrans χ a a' G 0 r) : SheetAdj cs χ ω k (Finset.univ.image a) (Finset.univ.image a') r := by
  obtain ⟨r0, hr0⟩ := ROTCM.u1e B W M cs hM χ ω hω k hk _ _ ha.2 ha'.2
  rwa [trans_unique cs χ hM ha' h (sheet_trans cs χ hM ha ha' hG hω hk hr0)]

include hM ha ha' hG hω hk in
theorem pairs_iff (s : ℤ) : ∀ r : W, IsTrans χ a a' G s r → ∀ g g' : W, (∀ v ∈ vset χ a g s, ∀ v' ∈ vset χ a' g' s, mixedAdj cs χ ω k v v') ↔ g' = g * r := by
  have inv : ∀ {b : B → B →₀ ℝ} (hb : Lists χ b) {s : ℤ} {c : W}, (∀ v, ρ c v = CR χ b s v) → c * c = 1 := by
    intro b hb s c hc
    refine F16.Glue.geometricRepresentation_injective cs (LinearMap.ext fun v => ?_)
    rw [FANFLIP.mul_ap, hc, hc, CR_inv cs χ hM hb, map_one]; rfl
  have step : ∀ s, (∀ r : W, IsTrans χ a a' G s r → ∀ g g' : W, (∀ v ∈ vset χ a g s, ∀ v' ∈ vset χ a' g' s, mixedAdj cs χ ω k v v') ↔ g' = g * r) ↔
      ∀ r : W, IsTrans χ a a' G (s + 1) r → ∀ g g' : W, (∀ v ∈ vset χ a g (s + 1), ∀ v' ∈ vset χ a' g' (s + 1), mixedAdj cs χ ω k v v') ↔ g' = g * r := by
    intro s
    obtain ⟨c, hc⟩ := CR_W cs χ hM ha s
    obtain ⟨d, hd⟩ := CR_W cs χ hM ha' s
    have hcc := inv ha hc
    have hdd := inv ha' hd
    have key : ∀ r r', IsTrans χ a a' G s r → IsTrans χ a a' G (s + 1) r' → r' = c * r * d := fun r r' hr hr' =>
      F16.Glue.geometricRepresentation_injective cs (LinearMap.ext fun v => by rw [FANFLIP.mul_ap, FANFLIP.mul_ap, hc, hd]; exact r2 cs χ hM ha ha' hG hr hr' v)
    constructor
    · intro ih r' hr' g g'
      obtain ⟨r, hr⟩ := trans_exists cs χ hM ha ha' hG s
      have h1 := ih r hr (g * c) (g' * d)
      rw [vset_step cs χ hM ha hc, vset_step cs χ hM ha' hd, mul_assoc g, hcc, mul_assoc g', hdd, mul_one, mul_one] at h1
      rw [h1, key r r' hr hr']
      constructor
      · intro h; rw [← mul_one g', ← hdd, ← mul_assoc, h]; group
      · intro h; rw [h]; simp only [mul_assoc, hdd, mul_one]
    · intro ih r hr g g'
      obtain ⟨r', hr'⟩ := trans_exists cs χ hM ha ha' hG (s + 1)
      rw [vset_step cs χ hM ha hc, vset_step cs χ hM ha' hd, ih r' hr', key r r' hr hr']
      constructor
      · intro h; rw [← mul_one g', ← hdd, ← mul_assoc, h]
        calc g * c * (c * r * d) * d = g * (c * c) * r * (d * d) := by group
          _ = g * r := by rw [hcc, hdd, mul_one, mul_one]
      · intro h; rw [h]
        calc g * r * d = g * (c * c) * r * d := by rw [hcc, mul_one]
          _ = _ := by group
  induction s using Int.induction_on with
  | zero =>
    intro r hr g g'
    rw [vset_zero cs χ hM ha, vset_zero cs χ hM ha']
    have h1 : (∀ v ∈ {v : CPFVtx B | ∃ i, v = ⟨a i, ρ g (xv χ (a i))⟩}, ∀ v' ∈ {v : CPFVtx B | ∃ i, v = ⟨a' i, ρ g' (xv χ (a' i))⟩}, mixedAdj cs χ ω k v v') ↔
        SheetAdj cs χ ω k (Finset.univ.image a) (Finset.univ.image a') (g⁻¹ * g') := by
      have h2 : ∀ i j, mixedAdj cs χ ω k ⟨a i, ρ g (xv χ (a i))⟩ ⟨a' j, ρ g' (xv χ (a' j))⟩ ↔ mixedAdj cs χ ω k ⟨a i, xv χ (a i)⟩ ⟨a' j, ρ (g⁻¹ * g') (xv χ (a' j))⟩ := fun i j => by
        rw [← F74.Act.mixedAdj_act cs χ ω k g ⟨a i, xv χ (a i)⟩]
        unfold act
        simp only
        rw [← FANFLIP.mul_ap, mul_inv_cancel_left]
      constructor
      · intro h x hx y hy
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
        exact (h2 i j).1 (h _ ⟨i, rfl⟩ _ ⟨j, rfl⟩)
      · rintro h _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
        exact (h2 i j).2 (h _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    rw [h1]
    constructor
    · intro h
      rw [← trans_unique cs χ hM ha' (sheet_trans cs χ hM ha ha' hG hω hk h) hr, mul_inv_cancel_left]
    · rintro rfl
      rw [inv_mul_cancel_left]; exact trans_sheet cs χ hM ha ha' hG hω hk hr
  | succ n ih => exact (step n).1 ih
  | pred n ih => exact (step (-(n : ℤ) - 1)).2 (by rwa [sub_add_cancel])

end

theorem classes : CLASSES := by
  intro B W _ _ M _ _ cs hM χ
  refine ⟨fun a ha s => ?_, ⟨fun v => ?_, cls_iff, facet_iff cs χ hM⟩, fun a a' ha ha' g g' s h => vset_inj cs χ hM ha ha' h⟩
  · obtain ⟨c, hc⟩ := CR_W cs χ hM ha s
    exact ⟨c, hc, vset_step cs χ hM ha hc⟩
  · rw [F44.Vert.mem_verts_cpf]
    constructor
    · rintro ⟨h1, g, h2⟩
      refine ⟨v.root, h1, 0, g, ?_⟩
      rw [cls_eq, zpow_zero, map_one, Module.End.one_apply]
      cases v; simp only [CPFVtx.mk.injEq, true_and]; exact h2
    · rintro ⟨b, hb, m, g, rfl⟩
      rw [cls_eq]
      exact ⟨hb, g * (χ.prod true * χ.prod false) ^ m, (FANFLIP.mul_ap cs _ _ _).symm⟩

theorem pairs : PAIRS := fun B W _ _ M _ _ cs hM χ ω hω k hk a a' G ha ha' hG s r hr => pairs_iff cs χ hM ha ha' hG hω hk s r hr

theorem det : DET := by
  intro B _ _ β
  let S : Module.Basis B ℝ (B →₀ ℝ) := Finsupp.basisSingleOne
  refine ⟨SignType.sign (β.det (S.prod S)), ?_, ?_⟩
  · rw [ne_eq, sign_eq_zero_iff]; exact (β.isUnit_det (S.prod S)).ne_zero
  intro W M _ _ cs hM χ k hk a a' G ha ha' hG r hr g
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  have hsh := trans_sheet cs χ hM ha ha' hG hω hk hr
  have hlin : LinearIndependent ℝ fun i => xv χ (a i) := by
    rw [Fintype.linearIndependent_iff]
    have hl := lev_range cs χ hM ha
    intro c hc
    refine indepX cs χ hM ha (fun _ => 0) 0 (fun i => by rw [time_zero]; exact (hl i).1) (fun i => by rw [time_zero, zero_add]; exact (hl i).2) c ?_
    simpa only [lft_zero] using hc
  let b : Module.Basis B ℝ (B →₀ ℝ) := basisOfLinearIndependentOfCardEqFinrank' (fun i => xv χ (a i)) hlin (by simp)
  have hb : ∀ i, b i = xv χ (a i) := fun i => by simp [b]
  have hdet := F79.facet_det F80.Opt77.hx77 F80.Opt79.hx79 cs hM χ ω hω k hk a a' ha.1 ha'.1 ha.2 ha'.2 r hsh b hb G (win_det cs χ hM ha ha' hG)
  have h3 := (FANDET.unitProof_FANDET B W M cs hM χ).2.2.1 a a' ha ha' G (win_det cs χ hM ha ha' hG)
  have hs := h3.2.2.1 (Real.pi / ((χ.order : ℝ) + 2)) (by positivity) (div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith))
  have hsame : Matrix.det (Matrix.of fun i j => Real.sin (Real.pi * (F79.elapsed χ (levIdx χ (a' j) + 1) (a i) : ℝ) / ((χ.order : ℝ) + 2)) * G i j) =
      (FANDET.sinM χ a a' G (Real.pi / ((χ.order : ℝ) + 2))).det := by
    congr 1; ext i j; simp only [Matrix.of_apply, FANDET.sinM, FANDET.E]; congr 2; ring
  rw [hsame] at hdet
  set F := Sum.elim (fun i => xiRay χ k ⟨false, ⟨a i, xv χ (a i)⟩⟩) (fun j => xiRay χ k ⟨true, ⟨a' j, F16.CoxeterSystem.geometricRepresentation cs r (xv χ (a' j))⟩⟩) with hF
  have hmove : (Sum.elim (fun i => xiRay χ k ⟨false, ⟨a i, F16.CoxeterSystem.geometricRepresentation cs g (xv χ (a i))⟩⟩)
      fun j => xiRay χ k ⟨true, ⟨a' j, F16.CoxeterSystem.geometricRepresentation cs (g * r) (xv χ (a' j))⟩⟩) =
      (LinearMap.prodMap (F16.CoxeterSystem.geometricRepresentation cs g) (F16.CoxeterSystem.geometricRepresentation cs g)) ∘ F := by
    funext x
    rcases x with i | j
    · exact F79.Rays.xiRay_act cs χ k g false ⟨a i, xv χ (a i)⟩
    · have := F79.Rays.xiRay_act cs χ k g true ⟨a' j, F16.CoxeterSystem.geometricRepresentation cs r (xv χ (a' j))⟩
      rw [Function.comp_apply, hF, Sum.elim_inr, Sum.elim_inr, FANFLIP.mul_ap]; exact this
  have e1 : ∀ f : B ⊕ B → (B →₀ ℝ) × (B →₀ ℝ), β.det f = β.det (S.prod S) * ((S.det b) ^ 2 * (b.prod b).det f) := fun f => by
    have t1 := congrArg (fun q => q f) (β.det.eq_smul_basis_det (S.prod S))
    have t2 := congrArg (fun q => q f) ((S.prod S).det.eq_smul_basis_det (b.prod b))
    simp only [smul_apply, smul_eq_mul] at t1 t2
    rw [t1, t2, HXT79.prod_det_basis]
  have hgdet : LinearMap.det (F16.CoxeterSystem.geometricRepresentation cs g) ≠ 0 := by
    intro h0
    have : LinearMap.det (F16.CoxeterSystem.geometricRepresentation cs (g * g⁻¹)) = 0 := by rw [map_mul, map_mul, h0, zero_mul]
    rw [mul_inv_cancel, map_one, map_one] at this
    exact one_ne_zero this
  have hSb : S.det b ≠ 0 := (S.isUnit_det b).ne_zero
  have e2 : β.det ((LinearMap.prodMap (F16.CoxeterSystem.geometricRepresentation cs g) (F16.CoxeterSystem.geometricRepresentation cs g)) ∘ F) =
      β.det (S.prod S) * ((S.det b) ^ 2 * (LinearMap.det (F16.CoxeterSystem.geometricRepresentation cs g) ^ 2 * (FANDET.sinM χ a a' G (Real.pi / ((χ.order : ℝ) + 2))).det)) := by
    rw [e1, HXT79.prod_det_map, hF, hdet]
  rw [hmove, e2]
  constructor
  · exact mul_ne_zero (β.isUnit_det (S.prod S)).ne_zero (mul_ne_zero (pow_ne_zero 2 hSb) (mul_ne_zero (pow_ne_zero 2 hgdet) hs.1))
  · rw [sign_mul, sign_mul, sign_mul, sign_pos (by positivity : (0 : ℝ) < S.det b ^ 2), sign_pos (by positivity : (0 : ℝ) < LinearMap.det (F16.CoxeterSystem.geometricRepresentation cs g) ^ 2),
      one_mul, one_mul, hs.2, h3.2.2.2.1, mul_assoc]

theorem walls : WALLS := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk c hc v hv
  obtain ⟨c', ⟨h1, h2, h3⟩, h4⟩ := FANEX.closed cs χ hM hω k hk c hc v hv
  have hU := (SIGN1FAN.unitProof_SIGN1FAN.2.1 B W M cs hM χ ω hω k hk).2
  refine ⟨c', h1, h2, fun d hd => ⟨fun h => ?_, ?_⟩, ?_⟩
  · by_cases h' : d = c
    · exact Or.inl h'
    · exact Or.inr (h4 d ⟨hd, h', h⟩)
  · rintro (rfl | rfl)
    · exact Finset.erase_subset _ _
    · exact h3
  · obtain ⟨l, hl1, hl2, hl3⟩ := hU c hc v hv c' h1 h2 h3
    refine ⟨l, hl2, by rw [hl1]; exact one_pos, ?_, hl3⟩
    by_contra hn
    push Not at hn
    exact h2 (Finset.eq_of_subset_of_card_le hn (by rw [F79.Kit.card_facet cs χ ω k hc, F79.Kit.card_facet cs χ ω k h1]))

theorem pointed : POINTED := by
  classical
  intro B W _ _ M _ _ cs hM χ a a' G ha ha' hG r hr c c' hc hc' h0 h0' hsum
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨k, hk⟩ := F78.decorationExists_glue B W M cs hM χ
  have hsh := trans_sheet cs χ hM ha ha' hG hω hk hr
  let L : ℝ := (χ.order : ℝ) + 2
  let sn : ℝ → ℝ := fun t => Real.sin (Real.pi * t / L)
  let u : B → XiVtx B := fun i => ⟨false, ⟨a i, xv χ (a i)⟩⟩
  let w : B → XiVtx B := fun j => ⟨true, ⟨a' j, F16.CoxeterSystem.geometricRepresentation cs r (xv χ (a' j))⟩⟩
  have hu : Function.Injective u := fun i j h => ha.1 (congrArg (fun x : XiVtx B => x.vtx.root) h)
  have hw : Function.Injective w := fun i j h => ha'.1 (congrArg (fun x : XiVtx B => x.vtx.root) h)
  let F : Finset (XiVtx B) := Finset.univ.image u ∪ Finset.univ.image w
  have hF : F ∈ xiFacets cs χ ω k := by
    unfold xiFacets
    rw [Finset.mem_image]
    refine ⟨((Finset.univ.image a).image (fun a => (⟨a, F16.CoxeterSystem.geometricRepresentation cs 1 (xv χ a)⟩ : CPFVtx B)),
      (Finset.univ.image a').image (fun a => (⟨a, F16.CoxeterSystem.geometricRepresentation cs r (xv χ a)⟩ : CPFVtx B))), Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨(F74.Act.mem_facets_cpf_iff cs χ _).2 ⟨_, ha.2, 1, rfl⟩, (F74.Act.mem_facets_cpf_iff cs χ _).2 ⟨_, ha'.2, r, rfl⟩⟩, ?_⟩, ?_⟩
    · intro x hx y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
      have := hsh p hp q hq
      rwa [map_one]
    · simp only [F, u, w, Finset.image_image, map_one]; rfl
  have hdis : Disjoint (Finset.univ.image u) (Finset.univ.image w) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, h⟩ := Finset.mem_image.1 hy
    exact absurd (congrArg XiVtx.half h) (by simp [u, w])
  have hang : ∀ i, F79.Rays.xiRay_eq_rayOf χ k (u i) = F79.Rays.xiRay_eq_rayOf χ k (u i) := fun _ => rfl
  have hau : ∀ i, Real.sin (xiAngle χ k (u i)) = sn (levIdx χ (a i)) := fun i => by
    rw [F79.Rays.xiAngle_of_isDecoration cs hM χ k hk false _ (mem_ap cs χ ha i)]; simp [sn, L]
  have haw : ∀ j, Real.sin (xiAngle χ k (w j)) = sn ((levIdx χ (a' j) : ℝ) + 1) := fun j => by
    rw [F79.Rays.xiAngle_of_isDecoration cs hM χ k hk true _ (mem_ap cs χ ha' j)]; simp [sn, L]
  have hpos : ∀ t : ℝ, 0 < t → t < L → 0 < sn t := fun t h1 h2 => by
    have hL : 0 < L := by positivity
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ hL]; exact mul_lt_mul_of_pos_left h2 Real.pi_pos
  have hpu : ∀ i, levIdx χ (a i) ≠ 0 → 0 < sn (levIdx χ (a i)) := fun i h => by
    have := (lev_range cs χ hM ha i).2
    refine hpos _ (by exact_mod_cast Nat.pos_of_ne_zero h) ?_
    have h2 : (levIdx χ (a i) : ℝ) ≤ χ.order + 1 := by exact_mod_cast this
    simp only [L]; linarith
  have hpw : ∀ j, levIdx χ (a' j) ≠ χ.order + 1 → 0 < sn ((levIdx χ (a' j) : ℝ) + 1) := fun j h => by
    have := (lev_range cs χ hM ha' j).2
    refine hpos _ (by positivity) ?_
    have h1 : levIdx χ (a' j) + 1 < χ.order + 2 := by omega
    have h2 : (levIdx χ (a' j) : ℝ) + 1 < χ.order + 2 := by exact_mod_cast h1
    exact h2
  let l : XiVtx B → ℝ := fun x => if x.half then (if h : ∃ j, w j = x then c' h.choose / sn ((levIdx χ (a' h.choose) : ℝ) + 1) else 0)
    else (if h : ∃ i, u i = x then c h.choose / sn (levIdx χ (a h.choose)) else 0)
  have hlu : ∀ i, l (u i) = c i / sn (levIdx χ (a i)) := fun i => by
    have hex : ∃ i', u i' = u i := ⟨i, rfl⟩
    have := hu hex.choose_spec
    simp only [l]
    rw [ite_eq_right (by simp [u]), dite_eq_left hex, this]
  have hlw : ∀ j, l (w j) = c' j / sn ((levIdx χ (a' j) : ℝ) + 1) := fun j => by
    have hex : ∃ j', w j' = w j := ⟨j, rfl⟩
    have := hw hex.choose_spec
    simp only [l]
    rw [ite_eq_left (by simp [w]), dite_eq_left hex, this]
  have hcu : ∀ i, c i / sn (levIdx χ (a i)) * sn (levIdx χ (a i)) = c i := fun i => by
    by_cases h : levIdx χ (a i) = 0
    · rw [h0 i h]; simp
    · exact div_mul_cancel₀ _ (hpu i h).ne'
  have hcw : ∀ j, c' j / sn ((levIdx χ (a' j) : ℝ) + 1) * sn ((levIdx χ (a' j) : ℝ) + 1) = c' j := fun j => by
    by_cases h : levIdx χ (a' j) = χ.order + 1
    · rw [h0' j h]; simp
    · exact div_mul_cancel₀ _ (hpw j h).ne'
  have hP := F78.PointedGlue.xiPointed_glue cs hM χ ω hω k hk F hF l (by
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
        rw [hlu]
        by_cases h1 : levIdx χ (a i) = 0
        · rw [h0 i h1]; simp
        · exact div_nonneg (hc i) (hpu i h1).le
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
        rw [hlw]
        by_cases h1 : levIdx χ (a' j) = χ.order + 1
        · rw [h0' j h1]; simp
        · exact div_nonneg (hc' j) (hpw j h1).le) (by
      rw [Finset.sum_union hdis, Finset.sum_image (fun _ _ _ _ h => hu h), Finset.sum_image (fun _ _ _ _ h => hw h), ← hsum, map_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [hlu, hau, hcu]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [hlw, haw, hcw, map_smul])
  constructor
  · intro i
    by_cases h : levIdx χ (a i) = 0
    · exact h0 i h
    · have := hP (u i) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) (by rw [hau]; exact (hpu i h).ne')
      rw [← hcu i, ← hlu, this, zero_mul]
  · intro j
    by_cases h : levIdx χ (a' j) = χ.order + 1
    · exact h0' j h
    · have := hP (w j) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))) (by rw [haw]; exact (hpw j h).ne')
      rw [← hcw j, ← hlw, this, zero_mul]

theorem unitProof_FANPAIRS : UNIT_FANPAIRS := ⟨classes, pairs, det, walls, pointed⟩

end FANPAIRS
