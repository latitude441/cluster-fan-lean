/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Viii11m
public import Library.Steps.Viii11c
public import Library.Steps.E1
public import Library.Steps.Viii1step
public import Library.Steps.Join68
public import Library.Steps.Rem8

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace VIII11J

open F1 F16 F74 FUSSPL
open scoped TensorProduct

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedFintypeInType false

section FanDefs
variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- The cone spanned by a set `X` of vectors: all finite sums with coefficients `≥ 0`. -/
def cone (X : Set E) : Set E := (Submodule.span NNReal X : Set E)

/-- it is finite; each cone is simplicial (spanned by linearly independent vectors);
each face of a cone of `F` is in `F`; two cones of `F` meet in a common face; the cones cover `E`. -/
def IsCSFan (F : Set (Set E)) : Prop :=
  F.Finite ∧ (∀ σ ∈ F, ∃ d, VIII11M.IsSimp σ d) ∧ (∀ σ ∈ F, ∀ τ, VIII11M.IsFaceOf τ σ → τ ∈ F) ∧
    (∀ σ ∈ F, ∀ σ' ∈ F, VIII11M.IsFaceOf (σ ∩ σ') σ ∧ VIII11M.IsFaceOf (σ ∩ σ') σ') ∧ ⋃₀ F = Set.univ

/-- The maximal cones of a set `F` of cones. -/
def maxC (F : Set (Set E)) : Set (Set E) := {T | Maximal (fun σ => σ ∈ F) T}

/-- no face of a maximal cone, except this cone, contains `z`. -/
def NoWall (F : Set (Set E)) (z : E) : Prop := ∀ T ∈ maxC F, ∀ σ, VIII11M.IsFaceOf σ T → z ∈ σ → σ = T

end FanDefs

section StA
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The printed vectors (9.fussrays) of a vertex `v = (a, y)` of `CPF^(m)(W)`: `ρ_1(v) = ε(a) ζ^(m p(a)) y` (`b = false`) and `ρ_2(v) = ζ ρ_1(v)` (`b = true`), `ζ = exp(πi/(mh + 2))`. -/
noncomputable def rp (χ : Bicolouring cs) (m : ℕ) (b : Bool) (v : FUSS.FussVtx B) : (B →₀ ℝ) × (B →₀ ℝ) :=
  ROTCM.rotL B (Real.pi * ((m : ℝ) * (P1OF.pos χ m (v.root, v.colour) : ℝ) + if b then 1 else 0) / ((m : ℝ) * χ.order + 2)) (VIII11M.eps χ m (v.root, v.colour) • v.pt, 0)

/-- The printed weight `ω_i` as a point of `V ⊗ ℂ`. -/
noncomputable def wC (M : CoxeterMatrix B) (i : B) : (B →₀ ℝ) × (B →₀ ℝ) := (TWM.fundW M i, 0)

/-- Multiplication by `ζ⁻¹`. -/
noncomputable def zi (χ : Bicolouring cs) (m : ℕ) : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)) := ROTCM.rotL B (-(Real.pi / ((m : ℝ) * χ.order + 2)))

end StA

section StC
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The space `ℋ` with the basis `ã`, `a` a lift of `C`. -/
abbrev HC (C : Set (ℤ × B)) : Type := ↥(Finsupp.supported ℝ ℝ C)

/-- `A_t ⊆ ℋ`: the span of the `ã` with `t_a = t`. -/
noncomputable def At (C : Set (ℤ × B)) (t : ℤ) : Submodule ℝ (HC C) := (VIII11M.Asp C {t}).comap (Finsupp.supported ℝ ℝ C).subtype

/-- `B_t ⊆ ℋ`: the span of the `b̃ = ∑ G_ab ã`, `b` a lift of `D`, with `t_b = t`. -/
noncomputable def Bt (χ : Bicolouring cs) (m : ℕ) (C D : Set (ℤ × B)) (G : ℤ × B → ℤ × B → ℝ) (t : ℤ) : Submodule ℝ (HC C) :=
  (VIII11M.Bsp χ m C D G {t}).comap (Finsupp.supported ℝ ℝ C).subtype

/-- The linear map `ϱ : ℋ → V`, `ϱ(ã) = d_a`. -/
noncomputable def rhoC (χ : Bicolouring cs) (C : Set (ℤ × B)) : HC C →ₗ[ℝ] (B →₀ ℝ) := Finsupp.linearCombination ℝ (dv χ) ∘ₗ (Finsupp.supported ℝ ℝ C).subtype

/-- The gradings of `ℋ` and **the inclusions (4.AB)** for a linked pair; -/
def AB4 (χ : Bicolouring cs) (m : ℕ) (C D : Set (ℤ × B)) (G : ℤ × B → ℤ × B → ℝ) : Prop :=
  DirectSum.IsInternal (At C) ∧ DirectSum.IsInternal (Bt χ m C D G) ∧
  (∀ T : ℤ, Bt χ m C D G T ≤ ⨆ t ∈ Set.Icc (T - χ.order) T, At C t) ∧ (∀ t : ℤ, At C t ≤ ⨆ T ∈ Set.Icc t (t + χ.order), Bt χ m C D G T) ∧
  ∀ s : ℤ, (REM8.cutS (H := HC C) (At C) (Bt χ m C D G) s).map (Finsupp.supported ℝ ℝ C).subtype = VIII11M.Cut χ m C D G s

open Classical in
/-- `α s`, `β s`, `P s` are the projections `π^A_{<s}`, `π^B_{≥s}` and the projection of `ℋ` onto
`𝒱_s = A_{<s} ∩ B_{≥s}` along `B_{<s} ⊕ A_{≥s}`; on `𝒱_s`, `Up = P (s + 1)` and `Dn = P (s - 1)`; `σ` is the shift `sh_m`. -/
def UD4 (χ : Bicolouring cs) (st : B → B) (m : ℕ) (C D : Set (ℤ × B)) (G : ℤ × B → ℤ × B → ℝ) : Prop :=
  ∃ (α β P : ℤ → HC C →ₗ[ℝ] HC C) (σ : HC C ≃ₗ[ℝ] HC C),
    (∀ w : HC C, ((σ w : HC C) : ℤ × B →₀ ℝ) = VIII11M.shH χ st m w) ∧
    (∀ s, (∀ z ∈ REM8.prt (H := HC C) (At C) (Set.Iio s), α s z = z) ∧ (∀ z ∈ REM8.prt (H := HC C) (At C) (Set.Ici s), α s z = 0) ∧
      (∀ z ∈ REM8.prt (H := HC C) (Bt χ m C D G) (Set.Ici s), β s z = z) ∧ ∀ z ∈ REM8.prt (H := HC C) (Bt χ m C D G) (Set.Iio s), β s z = 0) ∧
    ∀ s, REM8.prt (H := HC C) (Bt χ m C D G) (Set.Iio s) ≤ REM8.prt (H := HC C) (At C) (Set.Iio s) ∧ REM8.prt (H := HC C) (At C) (Set.Ici s) ≤ REM8.prt (H := HC C) (Bt χ m C D G) (Set.Ici s) ∧
      REM8.prt (H := HC C) (Bt χ m C D G) (Set.Iio s) ⊔ REM8.cutS (H := HC C) (At C) (Bt χ m C D G) s = REM8.prt (H := HC C) (At C) (Set.Iio s) ∧
      Disjoint (REM8.prt (H := HC C) (Bt χ m C D G) (Set.Iio s)) (REM8.cutS (H := HC C) (At C) (Bt χ m C D G) s) ∧
      IsCompl (REM8.cutS (H := HC C) (At C) (Bt χ m C D G) s) (REM8.prt (H := HC C) (Bt χ m C D G) (Set.Iio s) ⊔ REM8.prt (H := HC C) (At C) (Set.Ici s)) ∧
      -- `𝒱_s` is in the span of the `ã` with `s - h ≤ t_a ≤ s - 1`, and `ϱ` is injective on it
      REM8.cutS (H := HC C) (At C) (Bt χ m C D G) s ≤ REM8.prt (H := HC C) (At C) (Set.Icc (s - χ.order) (s - 1)) ∧ Set.InjOn (rhoC χ C) (REM8.cutS (H := HC C) (At C) (Bt χ m C D G) s) ∧
      (∀ z, P s z ∈ REM8.cutS (H := HC C) (At C) (Bt χ m C D G) s ∧ z - P s z ∈ REM8.prt (H := HC C) (Bt χ m C D G) (Set.Iio s) ⊔ REM8.prt (H := HC C) (At C) (Set.Ici s)) ∧
      P s = α s ∘ₗ β s ∧ P s = β s ∘ₗ α s ∧

      (∀ w ∈ REM8.cutS (H := HC C) (At C) (Bt χ m C D G) s, w - P (s + 1) w ∈ Bt χ m C D G s ∧ w - P (s - 1) w ∈ At C (s - 1) ∧
        ∀ k : ℕ, Nat.rec w (fun i u => P (s + i + 1) u) k = β (s + k) w ∧ Nat.rec w (fun i u => P (s - i - 1) u) k = α (s - k) w) ∧
      -- the shift
      (REM8.cutS (H := HC C) (At C) (Bt χ m C D G) s).map (σ : HC C →ₗ[ℝ] HC C) = REM8.cutS (H := HC C) (At C) (Bt χ m C D G) (s + VIII11M.Lp χ m) ∧ (∀ z, P (s + VIII11M.Lp χ m) (σ z) = σ (P s z)) ∧
      -- Lemma 4.4 for `m`: the coordinates of `Up w` in frame `s + 1` and of `Dn w` in frame `s - 1`
      ∀ w ∈ REM8.cutS (H := HC C) (At C) (Bt χ m C D G) s,
        (∀ y, IsPl χ y → y.1 = s + 1 ∨ y.1 = s + 2 → VIII11M.ip M (rhoC χ C (P (s + 1) w)) (lv χ y) = if y.1 = s + 2 ∧ (s, y.2) ∈ D then 0 else VIII11M.ip M (rhoC χ C w) (lv χ y)) ∧
        ∀ y, IsPl χ y → y.1 = s - 1 ∨ y.1 = s → VIII11M.ip M (rhoC χ C (P (s - 1) w)) (lv χ y) = if y.1 = s - 1 ∧ y ∈ C then 0 else VIII11M.ip M (rhoC χ C w) (lv χ y)

/-- **Corollary 3.11 for `m`**: `G(z) K(z⁻¹) = 1`, `det (G_ab) ≠ 0` and `det G(z) = det(G_ab) z^e`, with `G(z) = (G_ab z^(E_ab))` and `K(z) = (K_ba z^(E_ab))`; `x` and `z` list the `m`-labels of `C` and `D`. -/
def GKZ [DecidableEq B] (χ : Bicolouring cs) (st : B → B) (m : ℕ) (G K : ℤ × B → ℤ × B → ℝ) (x z : B → ℤ × B) : Prop :=
  (Matrix.of fun i j => LaurentPolynomial.C (VIII11M.Gm χ st m G x z i j) * LaurentPolynomial.T (VIII11M.Eab χ st m (x i) (z j)) : Matrix B B (LaurentPolynomial ℝ)) *
      (Matrix.of fun j i => LaurentPolynomial.C (VIII11M.Km χ st m K x z j i) * LaurentPolynomial.T (-VIII11M.Eab χ st m (x i) (z j))) = 1 ∧
    (VIII11M.Gm χ st m G x z).det ≠ 0 ∧
    ∃ e : ℤ, (Matrix.of fun i j => LaurentPolynomial.C (VIII11M.Gm χ st m G x z i j) * LaurentPolynomial.T (VIII11M.Eab χ st m (x i) (z j)) : Matrix B B (LaurentPolynomial ℝ)).det =
      LaurentPolynomial.C (VIII11M.Gm χ st m G x z).det * LaurentPolynomial.T e

variable (cs) in
/-- **Section 11.3 for each linked pair**: -/
def S4M [DecidableEq B] (χ : Bicolouring cs) (st : B → B) (m : ℕ) : Prop :=
  ∀ C y f A D y' f' A' G K, VIII11M.Fct χ st m C y f A → VIII11M.Fct χ st m D y' f' A' → VIII11M.Linked χ st m A A' → VIII11M.IsG χ m C D G → VIII11M.IsK χ m C D K →
    AB4 χ m C D G ∧ UD4 χ st m C D G ∧ ∀ x z, VIII11M.Enu χ st m C x → VIII11M.Enu χ st m D z → GKZ χ st m G K x z

end StC

section StD
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The class `[x; y]` for `m = 1`, as the print defines it in Section 3: the relation `[sh x; -y] = [x; y]`, `sh = sh_1`, `sh x = x[1]⁺ = (t + h + 2, i*)`. -/
def cl1 (χ : Bicolouring cs) (st : B → B) (x : ℤ × B) (y : B →₀ ℝ) : Set ((ℤ × B) × (B →₀ ℝ)) :=
  {q | Relation.EqvGen (fun p p' : (ℤ × B) × (B →₀ ℝ) => p' = (((up χ st p.1).1 + 2, (up χ st p.1).2), -p.2)) (x, y) q}

/-- **The remark after (11.mRS)**: for `m = 1` the maps `R`, `S_1`, `S_2` of (11.mRS), on the classes `[x; y]`, are the maps (5.RS): `R[x; y] = [x⁺; y]`, `S_1[(t,i); y] = [(-t,i); y]`,
`S_2[(t,i); y] = [(-t-2,i); y]`; and the classes for `m = 1` are the classes of Section 3. -/
def REM1 (χ : Bicolouring cs) (st : B → B) : Prop :=
  ∀ (x : ℤ × B) (y : B →₀ ℝ), VIII11M.cl χ st 1 x y = cl1 χ st x y ∧
    VIII11M.cl χ st 1 (VIII11M.dn χ st x) (-y) = VIII11M.cl χ st 1 (x.1 + 2, x.2) y ∧
    VIII11M.Rm χ st (VIII11M.cl χ st 1 x y) = VIII11M.cl χ st 1 (x.1 + 2, x.2) y ∧
    VIII11M.S1 (VIII11M.cl χ st 1 x y) = VIII11M.cl χ st 1 (-x.1, x.2) y ∧
    VIII11M.S2 χ st (VIII11M.cl χ st 1 x y) = VIII11M.cl χ st 1 (-x.1 - 2, x.2) y

end StD

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

section StA2
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ)

/-- Source. The fan paper, Theorem 6.1 (the fan of the m-cluster parking complex, m >= 2), all four parts; the last two clauses are the remark on
general points after it.

Hand proof. Let L = mh + 2, zeta = exp(pi i/L), and let Xi be the complex whose facets are the unions A x {1} + A' x {2} for the linked
pairs (A, A') of facets of CPF^(m)(W). The ray of a vertex v in copy nu is rho_nu(v). First Xi with these rays is a complete simplicial fan in
V_C = R^(2n). This follows from the criterion for a pure complex of simplicial cones of full dimension: (a) for each linked pair the 2n rays
are linearly independent; (b) each wall of a facet is in exactly one other facet, and there is a linear form that is 0 on the wall, positive on the removed
ray and negative on the new ray, so the two cones are on different sides; (c) one point is in exactly one maximal cone. In (b) the rotation by
zeta exchanges the two copies, so a wall in the second copy is enough. In (c) the point is a sum of fundamental weights, and a chamber argument
finds the only cone that contains it.
The set Fan_m of the statement is the set of the faces of the cones tau(A, A') of the linked pairs, and these are the cones of Xi. So Fan_m is
a complete simplicial fan and its maximal cones are the tau(A, A').
(1) Each {v} in one copy is a face of Xi exactly if v is a vertex of the complex, so its ray is in Fan_m; each ray of Fan_m has this form. Different
pairs (nu, v) give different rays, because rho_nu(v) determines the copy, the label and the vector (`unitProof_FUSSRAY`).
(2) A set A of vertices in one copy is a face of Xi exactly if A is a face of CPF^(m)(W). If the vectors of A span a cone of the fan, all of them are in
one cone of the fan, so A is a face of Xi. The converse is clear.
(3) The maps w, multiplication by zeta and complex conjugation carry linked pairs to linked pairs, so they permute the maximal cones.
(4) Let T = tau(A, A') contain the sum of the omega_i. By the chamber lemma (a positive combination of weights that is this sum has only fundamental
weights as terms) the 2n vectors of T are the omega_i and, for each i, one of zeta omega_i and zeta^(-1) omega_i.
A point in no wall is in some maximal cone by completeness, and two different maximal cones meet only in walls. A finite set of walls does not
contain a whole segment in a suitable direction d, and this gives the points p + eps d in no wall.

Fidelity. The theorem of the print, for every finite irreducible W, every colouring and every m >= 2; m = 1 is the doubled cluster fan, in another
module. V_C is written as V x V (real part, imaginary part). The rays are the printed vectors. "Its rays" in (4) are the one-dimensional faces of the cone. The
last two clauses are extra. -/
def T111 : Prop :=
  -- `Fan_m` is a complete simplicial fan in `V_ℂ ≅ ℝ^(2n)`, and its maximal cones are the cones `τ(A, A')` of the linked pairs of facets
  (Module.finrank ℝ ((B →₀ ℝ) × (B →₀ ℝ)) = 2 * Fintype.card B ∧ IsCSFan (VIII11M.Fanm χ st m) ∧ maxC (VIII11M.Fanm χ st m) = VIII11M.Cns χ st m ∧
    ∀ T ∈ maxC (VIII11M.Fanm χ st m), VIII11M.IsSimp T (2 * Fintype.card B)) ∧
  -- (1) the vectors `ρ_1(v)`, `ρ_2(v)` span pairwise different rays, and these are the rays of `Fan_m`
  ((∀ (b : Bool), ∀ v ∈ verts (P1OF.cpfL cs χ m), rp χ m b v ≠ 0 ∧ ∀ (b' : Bool), ∀ v' ∈ verts (P1OF.cpfL cs χ m), cone {rp χ m b v} = cone {rp χ m b' v'} → b = b' ∧ v = v') ∧
    {σ | σ ∈ VIII11M.Fanm χ st m ∧ VIII11M.IsSimp σ 1} = {σ | ∃ (b : Bool), ∃ v ∈ verts (P1OF.cpfL cs χ m), σ = cone {rp χ m b v}}) ∧
  -- (2)
  (∀ (b : Bool) (A : Finset (FUSS.FussVtx B)), A ⊆ verts (P1OF.cpfL cs χ m) → (cone (rp χ m b '' (A : Set (FUSS.FussVtx B))) ∈ VIII11M.Fanm χ st m ↔ A ∈ P1OF.cpfL cs χ m)) ∧
  -- (3)
  ((∀ w : W, (fun σ => FUSSRAY.wL cs w '' σ) '' VIII11M.Fanm χ st m = VIII11M.Fanm χ st m) ∧ (fun σ => VIII11M.ze χ m '' σ) '' VIII11M.Fanm χ st m = VIII11M.Fanm χ st m ∧
    (fun σ => VIII11M.cjL B '' σ) '' VIII11M.Fanm χ st m = VIII11M.Fanm χ st m) ∧
  -- (4)
  (∀ T ∈ maxC (VIII11M.Fanm χ st m), ∑ i, wC M i ∈ T → (∀ i, VIII11M.IsFaceOf (cone {wC M i}) T ∧ VIII11M.IsSimp (cone {wC M i}) 1) ∧
    ∀ σ, VIII11M.IsFaceOf σ T → VIII11M.IsSimp σ 1 → ∃ i, σ = cone {wC M i} ∨ σ = cone {VIII11M.ze χ m (wC M i)} ∨ σ = cone {zi χ m (wC M i)}) ∧
  -- the remark after the theorem: a general point (a point in no wall) lies in only one maximal cone; there are such points near each point
  (∀ z, NoWall (VIII11M.Fanm χ st m) z → ∃! T, T ∈ maxC (VIII11M.Fanm χ st m) ∧ z ∈ T) ∧
  ∀ p, ∃ d, ∀ ε : ℝ, 0 < ε → NoWall (VIII11M.Fanm χ st m) (p + ε • d)

end StA2

section StB
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- y] = [x[-1]; -y]`, as a permutation of the vertices `(a, y)` of `CPF^(m)(W)`: the vertex `(a, y)` has the class
`Th (a, y) = [x; -/
def IsRp (χ : Bicolouring cs) (st : B → B) (m : ℕ) (p : (B →₀ ℝ) × ℕ → ℤ × B) (R : Equiv.Perm (VIII1STEP.VS (P1OF.cpfL cs χ m))) : Prop :=
  ∀ v, VIII11M.Th χ st m p (R v).1 = VIII11M.Rm χ st (VIII11M.Th χ st m p v.1)

/-- `θ` is the restriction of `R^j ∘ w` to `CPF^(m)(W)_Y`, `q = (j, w)`, `w (a, y) = (a, w y)`. -/
def IsResm (χ : Bicolouring cs) (m : ℕ) (R : Equiv.Perm (VIII1STEP.VS (P1OF.cpfL cs χ m))) (Y : Submodule ℝ (B →₀ ℝ)) (q : ℤ × W)
    (θ : Equiv.Perm (VIII1STEP.VS (FUSSRAY.cpfmOn cs χ m Y))) : Prop :=
  ∀ (v : VIII1STEP.VS (FUSSRAY.cpfmOn cs χ m Y)) (u : VIII1STEP.VS (P1OF.cpfL cs χ m)), u.1 = R3EVEN.fuAct cs q.2 v.1 → (θ v).1 = ((R ^ q.1) u).1

/-- `Θ_H`: the group of permutations of the vertices of `CPF^(m)(W)_Y` that the restrictions of the `R^j ∘ w`, `(j, w) ∈ H`, generate. -/
def ThetaR (χ : Bicolouring cs) (m : ℕ) (R : Equiv.Perm (VIII1STEP.VS (P1OF.cpfL cs χ m))) (Y : Submodule ℝ (B →₀ ℝ)) (H : Set (ℤ × W)) :
    Subgroup (Equiv.Perm (VIII1STEP.VS (FUSSRAY.cpfmOn cs χ m Y))) := Subgroup.closure {θ | ∃ q ∈ H, IsResm χ m R Y q θ}

/-- `{z ∈ Y ⊗ ℂ : w z = exp(-2πij/(mh+2)) z for all (j, w) ∈ H}`, a complex subspace of `V ⊗ ℂ`. -/
noncomputable def eigR (χ : Bicolouring cs) (m : ℕ) (Y : Submodule ℝ (B →₀ ℝ)) (H : Set (ℤ × W)) : Submodule ℂ (ℂ ⊗[ℝ] (B →₀ ℝ)) :=
  Y.baseChange ℂ ⊓ ⨅ q ∈ H, Module.End.eigenspace ((F16.CoxeterSystem.geometricRepresentation cs q.2).baseChange ℂ) (Complex.exp (-(2 * Real.pi * Complex.I * (q.1 : ℂ)) / ((m : ℂ) * (χ.order : ℂ) + 2)))

variable (cs) in
/-- **Corollary 11.2 (1)**, with the printed rotation `R`. A flat is the fixed space of a set `D` of reflections.

Source. The fan paper, Corollary 8.3 (1).

Hand proof. For m >= 2 the vertices (a, y) of CPF^(m)(W) correspond to the classes [x; y], where x is a place over the label a. The map
R [x; y] = [x[-1]; -y] is the inverse of the rotation (a, y) -> [x[1]; -y], which is a permutation of the vertices; so R exists and is unique, and both
R and the action of W carry facets to facets. Let theta_q, q = (j, w), be the restriction of R^j o w to the part over Y; it exists because wY = Y, and
it is an automorphism of this part, and so is each element of the group Theta_H that these maps generate.
An orbit complex depends only on the set of generators, so we may replace each R^j by a non-negative power of the inverse rotation, with exponent
-j modulo mh + 2. For non-negative exponents the claim is the theorem on Fan_m: the maps z -> zeta^(2j) w z permute the cones of Fan_m, and the fixed fan
of the group they generate is a complete simplicial fan in a complex space E with dim_C E = s. Both copies of the complex give the same orbit complex K, each
face of K has at most s atoms, and s + s = dim_R E. By the lemma on complementary halves, K is pure of dimension s - 1 and Cohen-Macaulay.
Last, the real space of the pairs (x, y) in Y x Y with (w - rotation by the angle 2 pi (-j mod L)/L)(x, y) = 0 for all q in H is the real form of
the printed eigenspace {z in Y (x) C : w z = exp(-2 pi i j/L) z}, so its real dimension is 2s with the printed s.

Fidelity. The printed statement says "homotopy Cohen-Macaulay"; here the conclusion is "Cohen-Macaulay over Z". The wedges of
spheres are in another module. A flat is the fixed space of a set of reflections. Parts (2) and (3) of the corollary, on the reflections, are not in this
statement. The existence and uniqueness of R and of the restrictions are extra. -/
def C112 (χ : Bicolouring cs) (st : B → B) (m : ℕ) : Prop :=
  ∀ p : (B →₀ ℝ) × ℕ → ℤ × B, (∀ a ∈ FUSS.labelsM cs m, VIII11M.PlOf χ m a (p a)) →
    (∃! R, IsRp χ st m p R) ∧
    (∀ (w : W), ∀ v ∈ verts (P1OF.cpfL cs χ m), R3EVEN.fuAct cs w v ∈ verts (P1OF.cpfL cs χ m) ∧ VIII11M.Th χ st m p (R3EVEN.fuAct cs w v) = VIII11M.Wa cs w (VIII11M.Th χ st m p v)) ∧
    ∀ R, IsRp χ st m p R → VIII1STEP.IsAutP (P1OF.cpfL cs χ m) R ∧
      ∀ (D : Set W) (Y : Submodule ℝ (B →₀ ℝ)), (∀ t ∈ D, cs.IsReflection t) → Y = ROTCM.fixSet cs D →
        ∀ H : Set (ℤ × W), (∀ q ∈ H, Y.map (F16.CoxeterSystem.geometricRepresentation cs q.2) = Y) →
          (∀ q ∈ H, ∃! θ, IsResm χ m R Y q θ) ∧ (∀ θ ∈ ThetaR χ m R Y H, VIII1STEP.IsAutP (FUSSRAY.cpfmOn cs χ m Y) θ) ∧
          IsPure (VIII1STEP.OrbG (FUSSRAY.cpfmOn cs χ m Y) (ThetaR χ m R Y H)) ∧
          dim (VIII1STEP.OrbG (FUSSRAY.cpfmOn cs χ m Y) (ThetaR χ m R Y H)) = (Module.finrank ℂ (eigR χ m Y H) : ℤ) - 1 ∧
          IsCM (VIII1STEP.OrbG (FUSSRAY.cpfmOn cs χ m Y) (ThetaR χ m R Y H))

end StB

section StM
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ)

/-- the printed weights are `ω_i = fundW M i`, the basis dual to the simple roots. -/
def MATCH : Prop :=
  (∀ i j, VIII11M.ip M (simpleRoot j) (TWM.fundW M i) = if j = i then 1 else 0) ∧ F16.longest cs Set.univ = Fw χ χ.order ∧
  ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → (∀ i, (1 / 2 : ℝ) • ω i = TWM.fundW M i) ∧
    (∀ x, FANPLACE.dd χ x = dv χ x ∧ FANPLACE.ll χ ω x = lv χ x ∧ (FANPLACE.Pl χ x ↔ IsPl χ x)) ∧
    (∀ C, VIII11C.MCl χ ω st m C ↔ VIII11M.IsCl χ st m C) ∧
    (∀ C g s, VIII11C.MCl χ ω st m C → VIII11C.Fct χ ω st m C g s ∈ VIII11M.Fcs χ st m) ∧
    (∀ v v', VIII11C.Lkd χ ω st m v v' ↔ VIII11M.LkV χ st m v v') ∧
    (∀ A A', (∃ C D, VIII11C.LkP χ ω st m C D A A') ↔ A ∈ VIII11M.Fcs χ st m ∧ A' ∈ VIII11M.Fcs χ st m ∧ VIII11M.Linked χ st m A A') ∧
    ∀ A A', VIII11C.Cn χ m (VIII11C.Vs A A') = (VIII11M.tau χ m A A' : Set ((B →₀ ℝ) × (B →₀ ℝ)))

end StM

/-- `st` is `i ↦ i*`, given by `F_h α_i = -α_{i*}`: -/
def UNIT_VIII11J : Prop :=
  ∀ {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m →
    (∃! st : B → B, ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) ∧
    ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) →
      MATCH cs χ st m ∧ T111 cs χ st m ∧ C112 cs χ st m ∧ S4M cs χ st m ∧ REM1 χ st

end VIII11J

namespace VIII11J

open F1 F16 F74 FUSSPL

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedFintypeInType false

/-! ### The match of the two models of Section 11 -/

section Br
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

noncomputable def om (M : CoxeterMatrix B) (i : B) : B →₀ ℝ := (2 : ℝ) • TWM.fundW M i

include cs in
theorem om_fw : IsFundamentalWeights M (om M) := by
  intro i j
  have h := HXE1Aux.weight_pair cs i (simpleRoot j)
  unfold E1.formP at h
  unfold om
  rw [map_smul, F16.Glue.geometricForm_comm, smul_eq_mul, h]
  unfold simpleRoot
  rw [Finsupp.single_apply]

theorem om_half (i : B) : (1 / 2 : ℝ) • om M i = TWM.fundW M i := by unfold om; rw [smul_smul]; norm_num

theorem Fs_Fw (t : ℤ) : FANPLACE.Fs χ t = Fw χ t := by
  unfold FANPLACE.Fs
  rw [FUSSFAN.gT_F cs χ t, ← mul_assoc, HXT190.colour_prod_sq, one_mul]

theorem dd_dv : FANPLACE.dd χ = dv χ := by
  funext x; unfold FANPLACE.dd dv; rw [Fs_Fw]

theorem ll_lv : FANPLACE.ll χ (om M) = lv χ := by
  funext x; unfold FANPLACE.ll lv; rw [Fs_Fw, om_half]

theorem Pl_Is (x : ℤ × B) : FANPLACE.Pl χ x ↔ IsPl χ x := Iff.rfl

theorem ip_ip (u v : V) : FANPLACE.ip M u v = VIII11M.ip M u v := rfl

include hM in
/-- the two descriptions of `i ↦ i*` agree -/
theorem lon_Fw : F16.longest cs Set.univ = Fw χ χ.order := by
  have h := FANPLACE.Fs_h cs χ hM 0
  rw [zero_add, Fs_Fw, Fs_Fw] at h
  have h0 : Fw χ 0 = 1 := by unfold Fw; simp
  rw [h0, one_mul] at h
  exact h.symm

theorem per_Lp : VIII11C.per χ m = VIII11M.Lp χ m := rfl
theorem cls_cl (x : ℤ × B) (y : V) : VIII11C.cls χ st m x y = VIII11M.cl χ st m x y := rfl

theorem rv_rv (b : Bool) (v : Cl) : VIII11C.rv χ m (b, v) = VIII11M.rv χ m b v := by
  unfold VIII11C.rv VIII11M.rv VIII11M.rr
  rfl

theorem lkd_lkv (v v' : Cl) : VIII11C.Lkd χ (om M) st m v v' ↔ VIII11M.LkV χ st m v v' := by
  unfold VIII11C.Lkd VIII11M.LkV VIII11M.bk
  rw [ll_lv, dd_dv]; rfl

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst in
theorem comp_pc (hm : 1 ≤ m) (C : Set (ℤ × B)) : VIII11C.Comp χ (om M) st m C ↔ VIII11M.IsPC χ st m C := by
  have hL := VIII11M.L_pos hM χ (m := m)
  unfold VIII11C.Comp
  rw [ll_lv, dd_dv]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => (h1 x hx).1, fun x hx => (h1 x hx).2, fun x hx y hy hne x' y' hx' hy' h3 h4 => ?_⟩
    obtain ⟨k, rfl⟩ := hx'
    obtain ⟨l, rfl⟩ := hy'
    refine h2 _ ((h1 x hx).2 k) _ ((h1 y hy).2 l) (fun e => hne ?_) h3 h4
    exact VIII11M.SL_trans hM χ hst ⟨k, rfl⟩ (e ▸ VIII11M.SL_symm hM χ hst ⟨l, rfl⟩)
  · intro h
    refine ⟨fun x hx => ⟨h.pl x hx, h.sh x hx⟩, fun x hx y hy hne h3 h4 => ?_⟩
    refine h.cp x hx y hy (fun e => hne ?_) x y (VIII11M.SL_refl χ x) (VIII11M.SL_refl χ y) h3 h4
    have h4' : x.1 - y.1 ≤ VIII11M.Lp χ m - 1 := h4
    exact VIII11M.SL_win hM χ e (by omega) (by omega)

include hM hst in
theorem mcl_cl (hm : 1 ≤ m) (C : Set (ℤ × B)) : VIII11C.MCl χ (om M) st m C ↔ VIII11M.IsCl χ st m C := by
  unfold VIII11C.MCl VIII11M.IsCl
  rw [maximal_iff, comp_pc hM χ hst hm]
  refine and_congr_right fun _ => ⟨fun h C' h1 h2 => (h C' ((comp_pc hM χ hst hm C').2 h1) h2).symm, fun h C' h1 h2 => (h ((comp_pc hM χ hst hm C').1 h1) h2).symm⟩

theorem fct_fac (C : Set (ℤ × B)) (g : W) (s : ℤ) : VIII11C.Fct χ (om M) st m C g s = VIII11M.fac χ st m C g s := by
  unfold VIII11C.Fct VIII11M.fac
  rw [ll_lv]
  ext v
  constructor
  · rintro ⟨a, h1, h2, h3, h4⟩; exact ⟨a, (VIII11M.mem_Wn χ).2 ⟨h1, h2, h3⟩, h4⟩
  · rintro ⟨a, h1, h4⟩; obtain ⟨h1, h2, h3⟩ := (VIII11M.mem_Wn χ).1 h1; exact ⟨a, h1, h2, h3, h4⟩

include hM hst in
/-- **the two definitions of a linked pair of facets agree** -/
theorem lkp_iff (hm : 1 ≤ m) (A A' : Set Cl) :
    (∃ C D, VIII11C.LkP χ (om M) st m C D A A') ↔ A ∈ VIII11M.Fcs χ st m ∧ A' ∈ VIII11M.Fcs χ st m ∧ VIII11M.Linked χ st m A A' := by
  constructor
  · rintro ⟨C, D, h1, h2, ⟨g, s, rfl⟩, ⟨g', s', rfl⟩, h⟩
    rw [mcl_cl hM χ hst hm] at h1 h2
    rw [fct_fac, fct_fac] at h ⊢
    exact ⟨VIII11M.fac_mem hM χ hm hst h1 g s, VIII11M.fac_mem hM χ hm hst h2 g' s', fun v hv v' hv' => (lkd_lkv χ v v').1 (h v hv v' hv')⟩
  · rintro ⟨⟨C, g, h1, rfl⟩, ⟨D, g', h2, rfl⟩, h⟩
    exact ⟨C, D, (mcl_cl hM χ hst hm C).2 h1, (mcl_cl hM χ hst hm D).2 h2, ⟨g, 0, (fct_fac χ C g 0).symm⟩, ⟨g', 0, (fct_fac χ D g' 0).symm⟩,
      fun v hv v' hv' => (lkd_lkv χ v v').2 (h v hv v' hv')⟩

end Br
end VIII11J

namespace VIII11J

open F1 F16

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section Fan
variable {E : Type} [AddCommGroup E] [Module ℝ E] {ι : Type} [LinearOrder ι] {r : ι → E} {Φ : Finset (Finset ι)}

theorem coneOf_cone (c : Finset ι) : F75.coneOf r c = cone (r '' (c : Set ι)) := by
  classical
  unfold cone
  rw [show r '' (c : Set ι) = Set.range fun a : c => r a from by rw [Set.image_eq_range]; rfl]
  ext z
  rw [VIII11M.mem_cone]
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨fun a => l a, fun a => hl a a.2, (Finset.sum_coe_sort c fun a => l a • r a).symm⟩
  · rintro ⟨l, hl, rfl⟩
    refine ⟨fun a => if h : a ∈ c then l ⟨a, h⟩ else 0, fun a ha => by dsimp only; rw [dite_eq_left ha]; exact hl _, ?_⟩
    rw [← Finset.sum_coe_sort c]
    exact Finset.sum_congr rfl fun a _ => by dsimp only; rw [dite_eq_left a.2]

theorem ray_sub {c c' : Finset ι} (li : LinearIndependent ℝ (fun a : c => r (a : ι))) (hc : c' ⊆ c) {a : ι} (ha : a ∈ c) (h : r a ∈ F75.coneOf r c') : a ∈ c' := by
  classical
  by_contra hn
  obtain ⟨l, -, e⟩ := h
  have h1 : ∑ b ∈ c, (if b = a then (1:ℝ) else if b ∈ c' then -l b else 0) • r b = 0 := by
    rw [← Finset.add_sum_erase c _ ha, ite_eq_left rfl, one_smul]
    have h2 : ∑ x ∈ c.erase a, (if x = a then (1:ℝ) else if x ∈ c' then -l x else 0) • r x = ∑ x ∈ c', (-l x) • r x := by
      symm
      rw [← Finset.sum_subset (show c' ⊆ c.erase a from fun x hx => Finset.mem_erase.2 ⟨fun e => hn (e ▸ hx), hc hx⟩)]
      · exact Finset.sum_congr rfl fun x hx => by rw [ite_eq_right (fun e : x = a => hn (e ▸ hx)), ite_eq_left hx]
      · intro x hx hx'; rw [ite_eq_right (Finset.mem_erase.1 hx).1, ite_eq_right hx', zero_smul]
    rw [h2, e, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun x _ => by rw [neg_smul, add_neg_cancel]
  rw [← Finset.sum_coe_sort c fun b => (if b = a then (1:ℝ) else if b ∈ c' then -l b else 0) • r b] at h1
  have h3 := Fintype.linearIndependent_iff.1 li _ h1 ⟨a, ha⟩
  simp at h3

/-- the set of the cones of `Φ` -/
def pts (r : ι → E) (Φ : Finset (Finset ι)) : Set (Set E) := {σ | ∃ c ∈ Φ, σ = F75.coneOf r c}

theorem ray_mem' {c : Finset ι} {a : ι} (ha : a ∈ c) : r a ∈ F75.coneOf r c :=
  VIII1STEP.ray_mem ha

theorem cone_mono' {c c' : Finset ι} (h : c ⊆ c') : F75.coneOf r c ⊆ F75.coneOf r c' := by
  rw [coneOf_cone, coneOf_cone]; exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.2 h))

variable (hF : F75.IsCompleteFan ⊤ r Φ)
include hF

theorem sub_iff {c c' : Finset ι} (hc : c ∈ Φ) (hc' : c' ∈ Φ) : F75.coneOf r c ⊆ F75.coneOf r c' ↔ c ⊆ c' := by
  refine ⟨fun h a ha => ?_, cone_mono'⟩
  have h1 : r a ∈ F75.coneOf r (c ∩ c') := by
    rw [← hF.2.2.2.1 c hc c' hc']; exact ⟨ray_mem' ha, h (ray_mem' ha)⟩
  exact (Finset.mem_inter.1 (ray_sub (hF.2.2.1 c hc) Finset.inter_subset_left ha h1)).2

theorem eq_iff {c c' : Finset ι} (hc : c ∈ Φ) (hc' : c' ∈ Φ) : F75.coneOf r c = F75.coneOf r c' ↔ c = c' := by
  rw [Set.Subset.antisymm_iff, sub_iff hF hc hc', sub_iff hF hc' hc, Finset.Subset.antisymm_iff]

theorem face_iff {c : Finset ι} (hc : c ∈ Φ) (σ : Set E) : VIII11M.IsFaceOf σ (F75.coneOf r c) ↔ ∃ c' ⊆ c, σ = F75.coneOf r c' :=
  VIII1STEP.faces_cone (hF.2.2.1 c hc) σ

theorem simp_iff {c : Finset ι} (hc : c ∈ Φ) (d : ℕ) : VIII11M.IsSimp (F75.coneOf r c) d ↔ c.card = d := by
  have li := hF.2.2.1 c hc
  have e1 : F75.coneOf r c = (Submodule.span NNReal (Set.range fun a : c => r a) : Set E) := by
    rw [coneOf_cone]; unfold cone; rw [Set.image_eq_range]; rfl
  have key : ∀ {κ : Type} [Fintype κ] (w : κ → E), LinearIndependent ℝ w →
      Module.finrank ℝ (Submodule.span ℝ (Submodule.span NNReal (Set.range w) : Set E)) = Fintype.card κ := by
    intro κ _ w hw
    rw [show Submodule.span ℝ (Submodule.span NNReal (Set.range w) : Set E) = Submodule.span ℝ (Set.range w) from Submodule.span_span_of_tower _ _ _]
    exact finrank_span_eq_card hw
  constructor
  · rintro ⟨w, hw, e⟩
    have h1 := key w hw
    have h2 := key (fun a : c => r a) li
    rw [← e, e1] at h1
    rw [h1, Fintype.card_fin, Fintype.card_coe] at h2
    exact h2.symm
  · rintro rfl
    let e : Fin c.card ≃ c := c.equivFin.symm
    refine ⟨fun i => r (e i), li.comp _ e.injective, ?_⟩
    rw [e1]
    have := e.surjective.range_comp fun a : c => r a
    rw [← this]; rfl

theorem down {c c' : Finset ι} (hc : c ∈ Φ) (h : c' ⊆ c) : c' ∈ Φ := hF.1.2 c hc _ h

/-- a complete fan of vertex sets gives a complete simplicial fan of point sets -/
theorem csfan : IsCSFan (pts r Φ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (Φ.finite_toSet.image (F75.coneOf r)).subset ?_
    rintro _ ⟨c, hc, rfl⟩; exact ⟨c, hc, rfl⟩
  · rintro _ ⟨c, hc, rfl⟩; exact ⟨_, (simp_iff hF hc _).2 rfl⟩
  · rintro _ ⟨c, hc, rfl⟩ τ h
    obtain ⟨c', h1, rfl⟩ := (face_iff hF hc τ).1 h
    exact ⟨c', down hF hc h1, rfl⟩
  · rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩
    rw [hF.2.2.2.1 c hc c' hc']
    exact ⟨(face_iff hF hc _).2 ⟨_, Finset.inter_subset_left, rfl⟩, (face_iff hF hc' _).2 ⟨_, Finset.inter_subset_right, rfl⟩⟩
  · refine Set.eq_univ_of_forall fun z => ?_
    obtain ⟨c, hc, h⟩ := hF.2.2.2.2 z trivial
    exact ⟨_, ⟨c, hc, rfl⟩, h⟩

theorem max_iff (σ : Set E) : σ ∈ maxC (pts r Φ) ↔ ∃ c ∈ facets Φ, σ = F75.coneOf r c := by
  constructor
  · rintro ⟨⟨c, hc, rfl⟩, h⟩
    refine ⟨c, ?_, rfl⟩
    unfold facets
    refine Finset.mem_filter.2 ⟨hc, fun c' hc' hs => ?_⟩
    have h1 := h ⟨c', hc', rfl⟩ (cone_mono' hs)
    exact Finset.Subset.antisymm hs ((sub_iff hF hc' hc).1 h1)
  · rintro ⟨c, hc, rfl⟩
    unfold facets at hc
    obtain ⟨hc, h⟩ := Finset.mem_filter.1 hc
    refine ⟨⟨c, hc, rfl⟩, ?_⟩
    rintro _ ⟨c', hc', rfl⟩ hs
    have h2 := (sub_iff hF hc hc').1 hs
    have h3 := h c' hc' h2
    exact cone_mono' h3.symm.subset

/-- a point in no wall is in exactly one maximal cone; near each point there are such points -/
theorem general (hne : ∀ c ∈ Φ, ∃ c' ∈ facets Φ, c ⊆ c') :
    (∀ z, NoWall (pts r Φ) z → ∃! T, T ∈ maxC (pts r Φ) ∧ z ∈ T) ∧ ∀ p : E, ∃ d : E, ∀ ε : ℝ, 0 < ε → NoWall (pts r Φ) (p + ε • d) := by
  have mf : ∀ {c}, c ∈ facets Φ → c ∈ Φ := fun h => by unfold facets at h; exact (Finset.mem_filter.1 h).1
  have cov : ∀ z : E, ∃ c ∈ facets Φ, z ∈ F75.coneOf r c := fun z => by
    obtain ⟨c, hc, h⟩ := hF.2.2.2.2 z trivial
    obtain ⟨c', h1, h2⟩ := hne c hc
    exact ⟨c', h1, cone_mono' h2 h⟩
  constructor
  · intro z hz
    obtain ⟨c, hc, h⟩ := cov z
    have m1 := (max_iff hF _).2 ⟨c, hc, rfl⟩
    refine ⟨_, ⟨m1, h⟩, ?_⟩
    rintro T' ⟨h1, h2⟩
    obtain ⟨c', hc', rfl⟩ := (max_iff hF T').1 h1
    have e := hF.2.2.2.1 c (mf hc) c' (mf hc')
    have e1 := hz _ m1 _ ((face_iff hF (mf hc) _).2 ⟨_, Finset.inter_subset_left, rfl⟩) (by rw [← e]; exact ⟨h, h2⟩)
    have e2 := hz _ h1 _ ((face_iff hF (mf hc') _).2 ⟨_, Finset.inter_subset_right, rfl⟩) (by rw [← e]; exact ⟨h, h2⟩)
    exact e2.symm.trans e1
  · intro p
    obtain ⟨c, hc, l, hl, rfl⟩ := cov p
    refine ⟨∑ a ∈ c, r a, fun ε hε T hT σ hσ hz => ?_⟩
    obtain ⟨c', hc', rfl⟩ := (max_iff hF T).1 hT
    obtain ⟨c'', h1, rfl⟩ := (face_iff hF (mf hc') σ).1 hσ
    have hc'' := down hF (mf hc') h1
    -- all generators of `c` are in `c''`
    have hz' : (∑ a ∈ c, l a • r a) + ε • ∑ a ∈ c, r a ∈ F75.coneOf r (c ∩ c'') := by
      rw [← hF.2.2.2.1 c (mf hc) c'' hc'']
      refine ⟨⟨fun a => l a + ε, fun a ha => add_nonneg (hl a ha) hε.le, ?_⟩, hz⟩
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => (add_smul _ _ _).symm
    have hs : c ⊆ c'' := by
      obtain ⟨k, hk, e⟩ := hz'
      have e' : ∑ a ∈ c, (l a + ε) • r a = ∑ a ∈ c, (if a ∈ c'' then k a else 0) • r a := by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib] at e
        rw [show ∑ a ∈ c, (l a + ε) • r a = ∑ a ∈ c, (l a • r a + ε • r a) from Finset.sum_congr rfl fun a _ => add_smul _ _ _, e, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
        exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
      intro a ha
      have := VIII1STEP.ind hF (mf hc) e' ha
      by_contra hn
      rw [ite_eq_right hn] at this
      linarith [hl a ha]
    have h3 : c = c'' := by
      unfold facets at hc
      have h5 := (Finset.mem_filter.1 hc).2 c'' hc'' hs
      exact h5
    have h4 : c = c' := by
      unfold facets at hc
      have h5 := (Finset.mem_filter.1 hc).2 c' (mf hc') (h3 ▸ h1)
      exact h5
    rw [← h3, ← h4]

end Fan
end VIII11J

namespace VIII11J

open F1 F16 F74 FUSSPL

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedFintypeInType false

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

section PfA
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
local notation "QQ" => F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM
set_option quotPrecheck false in
local notation "RR" => fun a : FUSSRED.Cop Bool (FUSS.FussVtx B) => FUSSRAY.ray χ m a.cp a.vx

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst in
/-- the vectors of a vertex, computed from its class -/
theorem rv_Th (hm : 1 ≤ m) {p : V × ℕ → ℤ × B} (hp : ∀ a ∈ FUSS.labelsM cs m, VIII11M.PlOf χ m a (p a)) (b : Bool) {v : FUSS.FussVtx B} (hv : v ∈ verts (P1OF.cpfL cs χ m)) :
    VIII11M.rv χ m b (VIII11M.Th χ st m p v) = rp χ m b v := by
  unfold VIII11M.Th rp
  rw [VIII11M.rv_cl χ]
  unfold VIII11M.rr
  dsimp only
  rw [(hp _ (VIII11M.vert_lab hM χ hm hv)).2.1]
  push_cast; rfl

include hM in

theorem ray_rp (hm : 2 ≤ m) (b : Bool) {v : FUSS.FussVtx B} (hv : v ∈ verts (P1OF.cpfL cs χ m)) : FUSSRAY.ray χ m b v = rp χ m b v := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨⟨st, hst, -⟩, h⟩ := VIII11M.unitProof_VIII11M cs hM χ m hm
  obtain ⟨⟨p, hp, -⟩, -⟩ := (h st hst).1
  have hp' : ∀ a ∈ FUSS.labelsM cs m, VIII11M.PlOf χ m a (p a) := fun a ha => (hp a ha).1
  rw [← rv_Th hM χ hst hm1 hp' b hv]
  obtain ⟨x, g, hx, h0, h1, rfl⟩ := (VIII11M.vert_VV hM χ hm1 v).1 hv
  rw [VIII11M.Th_VV hM χ hm1 hst hp' hx h0 h1, VIII11M.rv_cl χ, VIII11M.rr_phv]
  have hx' := (Pl_iff QQ (χ := χ) rfl x).1 hx
  have hh := FUSSRAY.hh_order QQ (χ := χ) rfl
  have h3 := (VV_spec QQ (χ := χ) rfl hm1 hx' g).2
  have e : HXRF.grp QQ g (lq QQ x) = ρ cs g (lv χ x) := by rw [lv_eq QQ (χ := χ) rfl hm1]; rfl
  rw [e, hh] at h3
  rw [e]
  cases b
  · rw [h3]; exact FUSSRAY.phv_same (by simp [FUSSRAY.bt]) _
  · rw [FUSSRAY.ray_tt QQ (χ := χ) rfl, h3, hh]; exact (FUSSRAY.rotL_phv _ _ _ _).trans (FUSSRAY.phv_same (by simp [FUSSRAY.bt]) _)

/-! #### images of cones and of faces under a linear bijection -/

theorem img_face {E : Type} [AddCommGroup E] [Module ℝ E] {φ : E →ₗ[ℝ] E} (hφ : Function.Bijective φ) {σ T : Set E} : VIII11M.IsFaceOf (φ '' σ) (φ '' T) ↔ VIII11M.IsFaceOf σ T := by
  let e := LinearEquiv.ofBijective φ hφ
  have he : ∀ z, e.symm (φ z) = z := fun z => e.symm_apply_apply z
  constructor
  · rintro ⟨l, h1, h2⟩
    refine ⟨l ∘ₗ φ, fun z hz => h1 _ ⟨z, hz, rfl⟩, ?_⟩
    ext z
    have h3 := Set.ext_iff.1 h2 (φ z)
    rw [hφ.1.mem_set_image] at h3
    rw [h3]
    exact and_congr_left fun _ => hφ.1.mem_set_image
  · rintro ⟨l, h1, rfl⟩
    refine ⟨l ∘ₗ (e.symm : E →ₗ[ℝ] E), ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      change 0 ≤ l (e.symm (φ z)); rw [he]; exact h1 z hz
    · ext z; constructor
      · rintro ⟨y, ⟨hy, h0⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, by change l (e.symm (φ y)) = 0; rw [he]; exact h0⟩
      · rintro ⟨⟨y, hy, rfl⟩, h0⟩; exact ⟨y, ⟨hy, by change l (e.symm (φ y)) = 0 at h0; rwa [he] at h0⟩, rfl⟩

theorem inv_fan {φ : (V × V) →ₗ[ℝ] (V × V)} (hφ : Function.Bijective φ) (h : Set.BijOn (fun T => φ '' T) (VIII11M.Cns χ st m) (VIII11M.Cns χ st m)) :
    (fun σ => φ '' σ) '' VIII11M.Fanm χ st m = VIII11M.Fanm χ st m := by
  ext σ; constructor
  · rintro ⟨τ, ⟨T, hT, hf⟩, rfl⟩
    exact ⟨_, h.1 hT, (img_face hφ).2 hf⟩
  · rintro ⟨T, hT, hf⟩
    obtain ⟨T', hT', rfl⟩ := h.2.2 hT
    have e : φ '' (φ ⁻¹' σ) = σ := Set.image_preimage_eq σ hφ.2
    refine ⟨φ ⁻¹' σ, ⟨T', hT', (img_face hφ).1 ?_⟩, e⟩
    rw [e]; exact hf

theorem bij_rot (θ : ℝ) : Function.Bijective (ROTCM.rotL B θ) := by
  have h : ∀ (a : ℝ) (z : V × V), ROTCM.rotL B (-a) (ROTCM.rotL B a z) = z := fun a z => by rw [← ROTCM.rotL_add, neg_add_cancel, ROTCM.rotL_apply]; simp
  refine ⟨Function.LeftInverse.injective (h θ), fun z => ⟨ROTCM.rotL B (-θ) z, ?_⟩⟩
  have := h (-θ) z; rwa [neg_neg] at this

theorem bij_wL (w : W) : Function.Bijective (FUSSRAY.wL cs w) := by
  have h : ∀ (a : W) (z : V × V), FUSSRAY.wL cs a⁻¹ (FUSSRAY.wL cs a z) = z := fun a z => Prod.ext (VIII11M.rho_inv cs a z.1) (VIII11M.rho_inv cs a z.2)
  refine ⟨Function.LeftInverse.injective (h w), fun z => ⟨FUSSRAY.wL cs w⁻¹ z, ?_⟩⟩
  have := h w⁻¹ z; rwa [inv_inv] at this

theorem bij_cj : Function.Bijective (VIII11M.cjL B) :=
  Function.Involutive.bijective fun z => Prod.ext rfl (neg_neg z.2)

variable {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B}

theorem tau_cone (A A' : Set Cl) : (VIII11M.tau χ m A A' : Set (V × V)) = cone (VIII11C.rv χ m '' VIII11C.Vs A A') := by
  unfold VIII11M.tau cone
  congr 2
  ext z; constructor
  · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact ⟨(false, v), Or.inl ⟨rfl, hv⟩, rv_rv χ _ _⟩
    · exact ⟨(true, v), Or.inr ⟨rfl, hv⟩, rv_rv χ _ _⟩
  · rintro ⟨⟨b, v⟩, ⟨hb, hv⟩ | ⟨hb, hv⟩, rfl⟩
    · dsimp only at hb; subst hb; exact Or.inl ⟨v, hv, (rv_rv χ _ _).symm⟩
    · dsimp only at hb; subst hb; exact Or.inr ⟨v, hv, (rv_rv χ _ _).symm⟩

theorem cone_Cn (S : Set (Bool × Cl)) : cone (VIII11C.rv χ m '' S) = VIII11C.Cn χ m S := by
  ext z; constructor
  · intro h
    obtain ⟨l, h1, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination NNReal).1 h
    refine ⟨l.mapRange (fun x : NNReal => (x : ℝ)) NNReal.coe_zero, fun a => by rw [Finsupp.mapRange_apply]; exact (l a).2, fun a ha => ?_, ?_⟩
    · exact h1 (Finset.mem_coe.2 (Finsupp.support_mapRange ha))
    · rw [Finsupp.linearCombination_apply]
      exact (Finsupp.sum_mapRange_index (h := fun a (c : ℝ) => c • VIII11C.rv χ m a) (fun a => zero_smul ℝ _)).symm
  · rintro ⟨l, h1, h2, rfl⟩
    refine Submodule.sum_mem _ fun a ha => ?_
    have := Submodule.smul_mem (Submodule.span NNReal (VIII11C.rv χ m '' S)) (⟨l a, h1 a⟩ : NNReal) (Submodule.subset_span ⟨a, h2 a ha, rfl⟩)
    exact this

include hM hst in

theorem Cns_fac (hm : 2 ≤ m) (hV : FUSSFAN.Mdl cs χ m vt) : VIII11M.Cns χ st m = {σ | ∃ c ∈ facets (FUSSFAN.Xi cs χ m vt), σ = F75.coneOf RR c} := by
  have hm1 : 1 ≤ m := by omega
  have hω : IsFundamentalWeights M (om M) := om_fw (cs := cs)
  have hst' : ∀ i, ρ cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i) := by rw [lon_Fw hM χ]; exact hst
  have key : ∀ {A A' : Set Cl} {A0 A0' : Finset (FUSS.FussVtx B)}, VIII11C.Co cs χ (om M) st m vt A A0 → VIII11C.Co cs χ (om M) st m vt A' A0' →
      (VIII11M.tau χ m A A' : Set (V × V)) = F75.coneOf RR (FUSSFAN.cc A0 A0') := fun k1 k2 => by
    rw [tau_cone, (k1.cw k2).im hM hω hst' hV, coneOf_cone]
  ext σ; constructor
  · rintro ⟨A, hA, A', hA', hl, rfl⟩
    obtain ⟨C, D, h⟩ := (lkp_iff hM χ hst hm1 A A').2 ⟨hA, hA', hl⟩
    obtain ⟨A0, A0', hP, k1, k2⟩ := VIII11C.lkp_pr cs χ hM hω hst' hm hV h
    exact ⟨_, (FUSSFAN.fac_iff cs χ).2 ⟨A0, A0', hP, rfl⟩, key k1 k2⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨A0, A0', hP, rfl⟩ := (FUSSFAN.fac_iff cs χ).1 hc
    obtain ⟨C, D, A, A', h, k1, k2⟩ := VIII11C.pr_lkp cs χ hM hω hst' hm hV hP
    obtain ⟨hA, hA', hl⟩ := (lkp_iff hM χ hst hm1 A A').1 ⟨C, D, h⟩
    exact ⟨A, hA, A', hA', hl, (key k1 k2).symm⟩

include hM hst in

theorem Fanm_pts (hm : 2 ≤ m) (hV : FUSSFAN.Mdl cs χ m vt) (hF : F75.IsCompleteFan ⊤ RR (FUSSFAN.Xi cs χ m vt)) : VIII11M.Fanm χ st m = pts RR (FUSSFAN.Xi cs χ m vt) := by
  unfold VIII11M.Fanm
  rw [Cns_fac hM χ hst hm hV]
  have mf : ∀ {c}, c ∈ facets (FUSSFAN.Xi cs χ m vt) → c ∈ FUSSFAN.Xi cs χ m vt := fun h => by unfold facets at h; exact (Finset.mem_filter.1 h).1
  ext σ; constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, h⟩
    obtain ⟨c', h1, rfl⟩ := (face_iff hF (mf hc) σ).1 h
    exact ⟨c', down hF (mf hc) h1, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨A, A', hP, h1⟩ := (FUSSFAN.mem_Xi cs χ).1 hc
    have h2 := (FUSSFAN.fac_iff cs χ).2 ⟨A, A', hP, rfl⟩
    exact ⟨_, ⟨_, h2, rfl⟩, (face_iff hF (mf h2) _).2 ⟨c, h1, rfl⟩⟩

theorem cone_one {E : Type} [AddCommGroup E] [Module ℝ E] {ι : Type} [LinearOrder ι] (r : ι → E) (a : ι) : F75.coneOf r {a} = cone {r a} := by
  rw [coneOf_cone, Finset.coe_singleton, Set.image_singleton]

theorem cone_ray {E : Type} [AddCommGroup E] [Module ℝ E] {u v : E} (hu : u ≠ 0) (h : cone {u} = cone {v}) : ∃ c : ℝ, 0 < c ∧ u = c • v := by
  have h1 : u ∈ cone {v} := h ▸ Submodule.subset_span rfl
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
  refine ⟨c, lt_of_le_of_ne c.2 fun e => hu ?_, hc.symm⟩
  rw [← hc]
  have : c = 0 := NNReal.coe_eq_zero.1 e.symm
  rw [this, zero_smul]

include hM hst in
/-- **Theorem 11.1** -/
theorem t111 (hm : 2 ≤ m) : T111 cs χ st m := by
  classical
  have hm1 : 1 ≤ m := by omega
  have hω : IsFundamentalWeights M (om M) := om_fw (cs := cs)
  have hst' : ∀ i, ρ cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i) := by rw [lon_Fw hM χ]; exact hst
  obtain ⟨vt, hV⟩ := FUSSFAN.mdl_ex cs hM χ (m := m) hm1
  obtain ⟨hcert⟩ := FUSSFAN.cert cs χ hM hV hm
  have hF : F75.IsCompleteFan ⊤ RR (FUSSFAN.Xi cs χ m vt) :=
    F76.CertSound.fanCertSound_core F78.FanPlug.fanCert_plug.1 F78.FanPlug.fanCert_plug.2.1 F78.FanPlug.fanCert_plug.2.2 _ _ _ _ _ hcert
  have hcp := FUSSFAN.halves cs χ hM hV hm1
  have hFan := Fanm_pts hM χ hst hm hV hF
  have hCns := Cns_fac hM χ hst hm hV
  have hmax : maxC (VIII11M.Fanm χ st m) = VIII11M.Cns χ st m := by
    rw [hFan, hCns]; ext σ; exact max_iff hF σ
  have mf : ∀ {c}, c ∈ facets (FUSSFAN.Xi cs χ m vt) → c ∈ FUSSFAN.Xi cs χ m vt := fun h => by unfold facets at h; exact (Finset.mem_filter.1 h).1
  have hfin : Module.finrank ℝ (V × V) = 2 * Fintype.card B := by rw [Module.finrank_prod, Module.finrank_finsupp_self, two_mul]
  have hv : ∀ (b : Bool) (v : FUSS.FussVtx B), ({⟨b, v⟩} : Finset (FUSSRED.Cop Bool (FUSS.FussVtx B))) ∈ FUSSFAN.Xi cs χ m vt ↔ v ∈ verts (P1OF.cpfL cs χ m) := by
    intro b v
    have := hcp b {v}
    rw [Finset.image_singleton] at this
    rw [this]
    exact ⟨fun h => Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨_, h, Finset.mem_singleton_self v⟩, h⟩, fun h => (Finset.mem_filter.1 h).2⟩
  have hr := (FUSSRAY.unitProof_FUSSRAY B W M cs hM χ m hm1).2.1
  have hrp : ∀ b, ∀ v ∈ verts (P1OF.cpfL cs χ m), FUSSRAY.ray χ m b v = rp χ m b v := fun b v h => ray_rp hM χ hm b h
  obtain ⟨-, -, -, -, -, -, -, -, s19, -⟩ := (VIII11M.unitProof_VIII11M cs hM χ m hm).2 st hst
  obtain ⟨-, -, -, -, -, -, -, -, iW, iz, ic, -⟩ := s19
  refine ⟨⟨hfin, hFan ▸ csfan hF, hmax, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨fun w => inv_fan χ (bij_wL w) (iW w), inv_fan χ (bij_rot _) iz, inv_fan χ bij_cj ic⟩, ?_, ?_⟩
  · intro T hT
    rw [hmax, hCns] at hT
    obtain ⟨c, hc, rfl⟩ := hT
    obtain ⟨A, A', hP, rfl⟩ := (FUSSFAN.fac_iff cs χ).1 hc
    exact (simp_iff hF (mf hc) _).2 (VIII11C.pr_card cs χ hP)
  · intro b v hv1
    rw [← hrp b v hv1]
    refine ⟨(hr v hv1 b).1, fun b' v' hv2 h => ?_⟩
    rw [← hrp b' v' hv2] at h
    obtain ⟨c, hc, e⟩ := cone_ray (hr v hv1 b).1 h
    exact (hr v hv1 b).2 v' hv2 b' c hc e
  · rw [hFan]; ext σ; constructor
    · rintro ⟨⟨c, hc, rfl⟩, h⟩
      obtain ⟨⟨b, v⟩, rfl⟩ := Finset.card_eq_one.1 ((simp_iff hF hc 1).1 h)
      have h1 := (hv b v).1 hc
      exact ⟨b, v, h1, by rw [cone_one, ← hrp b v h1]⟩
    · rintro ⟨b, v, h1, rfl⟩
      have h2 := (hv b v).2 h1
      have e : cone {rp χ m b v} = F75.coneOf RR {⟨b, v⟩} := by rw [cone_one, ← hrp b v h1]
      rw [e]
      exact ⟨⟨_, h2, rfl⟩, (simp_iff hF h2 1).2 (Finset.card_singleton _)⟩
  · intro b A hA
    have e : cone (rp χ m b '' (A : Set (FUSS.FussVtx B))) = F75.coneOf RR (A.image (FUSSRED.Cop.mk b)) := by
      rw [coneOf_cone, Finset.coe_image, Set.image_image]
      exact congrArg cone (Set.image_congr fun v h => (hrp b v (hA h)).symm)
    rw [e, hFan, ← hcp b A]
    constructor
    · rintro ⟨c, hc, h⟩
      refine down hF hc fun a ha => ?_
      have hav : ({a} : Finset _) ∈ FUSSFAN.Xi cs χ m vt := by
        obtain ⟨v, h1, rfl⟩ := Finset.mem_image.1 ha; exact (hv b v).2 (hA h1)
      exact (sub_iff hF hav hc).1 (h ▸ cone_mono' (Finset.singleton_subset_iff.2 ha)) (Finset.mem_singleton_self a)
    · exact fun h => ⟨_, h, rfl⟩
  · intro T hT hp
    rw [hmax] at hT
    obtain ⟨A, hA, A', hA', hl, rfl⟩ := hT
    obtain ⟨C, D, h⟩ := (lkp_iff hM χ hst hm1 A A').2 ⟨hA, hA', hl⟩
    obtain ⟨A0, A0', hP, k1, k2⟩ := VIII11C.lkp_pr cs χ hM hω hst' hm hV h
    have cw := k1.cw k2
    have hc : FUSSFAN.cc A0 A0' ∈ FUSSFAN.Xi cs χ m vt := (FUSSFAN.mem_Xi cs χ).2 ⟨A0, A0', hP, subset_rfl⟩
    have eT : (VIII11M.tau χ m A A' : Set (V × V)) = F75.coneOf RR (FUSSFAN.cc A0 A0') := by rw [tau_cone, cw.im hM hω hst' hV, coneOf_cone]
    have e1 : (∑ i, wC M i : V × V) = (∑ i, (1:ℝ) • (1 / 2 : ℝ) • om M i, 0) := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]; exact Finset.sum_congr rfl fun i _ => by rw [one_smul, om_half]; rfl
      · rw [Prod.snd_sum]; exact Finset.sum_eq_zero fun i _ => rfl
    rw [e1, tau_cone, cone_Cn] at hp
    obtain ⟨ε, -, -, hS⟩ := VIII11C.star_ex cs χ hM hω hst' hm h (fun _ => one_pos) hp
    rw [cw.im hM hω hst' hV] at hS
    have e2 : ∀ i, (((1 / 2 : ℝ) • om M i, 0) : V × V) = wC M i := fun i => by rw [om_half]; rfl
    rw [eT]
    refine ⟨fun i => ?_, fun σ hσ h1 => ?_⟩
    · have h3 : wC M i ∈ RR '' (↑(FUSSFAN.cc A0 A0') : Set _) := by rw [hS]; exact Or.inl ⟨i, e2 i⟩
      obtain ⟨a, ha, h4⟩ := h3
      have e3 : cone {wC M i} = F75.coneOf RR {a} := by rw [cone_one]; exact congrArg (fun z => cone {z}) h4.symm
      have ha' := Finset.singleton_subset_iff.2 (Finset.mem_coe.1 ha)
      rw [e3]
      exact ⟨(face_iff hF hc _).2 ⟨_, ha', rfl⟩, (simp_iff hF (down hF hc ha') 1).2 (Finset.card_singleton _)⟩
    · obtain ⟨c', hs, rfl⟩ := (face_iff hF hc σ).1 hσ
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 ((simp_iff hF (down hF hc hs) 1).1 h1)
      have h3 : RR a ∈ RR '' (↑(FUSSFAN.cc A0 A0') : Set _) := ⟨a, Finset.mem_coe.2 (Finset.singleton_subset_iff.1 hs), rfl⟩
      rw [hS] at h3
      rw [cone_one]
      rcases h3 with ⟨i, h4⟩ | ⟨i, h4⟩
      · exact ⟨i, Or.inl (congrArg (fun z => cone {z}) (h4.symm.trans (e2 i)))⟩
      · refine ⟨i, Or.inr ?_⟩
        unfold VIII11C.zw at h4
        rw [e2] at h4
        cases hε : ε i
        · right
          rw [hε, ite_eq_right (by decide), neg_one_mul] at h4
          exact congrArg (fun z => cone {z}) h4.symm
        · left
          rw [hε, ite_eq_left rfl, one_mul] at h4
          exact congrArg (fun z => cone {z}) h4.symm
  · rw [hFan]
    refine general hF fun c hc => ?_
    obtain ⟨A, A', hP, h1⟩ := (FUSSFAN.mem_Xi cs χ).1 hc
    exact ⟨_, (FUSSFAN.fac_iff cs χ).2 ⟨A, A', hP, rfl⟩, h1⟩

end PfA
end VIII11J

namespace VIII11J

open F1 F16 F74 FUSSPL
open scoped TensorProduct

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedFintypeInType false

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

section PfB
open VIII1STEP
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "Vx" => FUSS.FussVtx B

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {p : (B →₀ ℝ) × ℕ → ℤ × B} (hp : ∀ a ∈ FUSS.labelsM cs m, VIII11M.PlOf χ m a (p a))

include hM hst hp in
/-- a class with the vector `ρ_b` of the vertex `v` is the class of `v` -/
theorem cls_of (hm : 2 ≤ m) (b : Bool) {v : Vx} (hv : v ∈ verts (P1OF.cpfL cs χ m)) {u : Set ((ℤ × B) × V)} (hu : u ∈ VIII11M.Vtx χ st m) (h : VIII11M.rv χ m b u = FUSSRAY.ray χ m b v) :
    u = VIII11M.Th χ st m p v := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨a, ha, rfl⟩ := (VIII11M.Th_bij hM χ hm1 hst hp).2.2 hu
  rw [rv_Th hM χ hst hm1 hp b ha, ← ray_rp hM χ hm b ha] at h
  rw [((FUSSRAY.unitProof_FUSSRAY B W M cs hM χ m hm1).2.1 a ha b).2 v hv b 1 one_pos (by rw [one_smul]; exact h) |>.2]

include hM hst hp in
/-- **the signs**: the rotation `fuR` of the library is `[x; y] ↦ [x[1]; -y]`, the inverse of the printed `R` -/
theorem Th_fuR (hm : 2 ≤ m) {v : Vx} (hv : v ∈ verts (P1OF.cpfL cs χ m)) : VIII11M.Rm χ st (VIII11M.Th χ st m p (R3EVEN.fuR χ m v)) = VIII11M.Th χ st m p v := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨-, r2, -, -, r5, -⟩ := (FUSSRAY.unitProof_FUSSRAY B W M cs hM χ m hm1).1 v hv
  have h1 := (VIII11M.Th_bij hM χ hm1 hst hp).1 r2
  refine cls_of hM χ hst hp hm false hv (VIII11M.vR hM χ hst h1) ?_
  rw [← VIII11M.ze_2 hM χ hst h1, rv_Th hM χ hst hm1 hp true r2, ← ray_rp hM χ hm true r2]
  exact r5

include hM hst hp in
theorem Th_act (hm : 2 ≤ m) (w : W) {v : Vx} (hv : v ∈ verts (P1OF.cpfL cs χ m)) :
    R3EVEN.fuAct cs w v ∈ verts (P1OF.cpfL cs χ m) ∧ VIII11M.Th χ st m p (R3EVEN.fuAct cs w v) = VIII11M.Wa cs w (VIII11M.Th χ st m p v) := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨r1, -⟩ := (FUSSRAY.unitProof_FUSSRAY B W M cs hM χ m hm1).1 v hv
  have h1 := (VIII11M.Th_bij hM χ hm1 hst hp).1 hv
  refine ⟨(r1 w).1, (cls_of hM χ hst hp hm false (r1 w).1 ?_ ?_).symm⟩
  · obtain ⟨x, g, hx, e⟩ := h1
    exact ⟨x, w * g, hx, by rw [e, VIII11M.Wa_cl, ← VIII11M.rho_mul]⟩
  · rw [← VIII11M.W_rv χ w false h1, rv_Th hM χ hst hm1 hp false hv, ← ray_rp hM χ hm false hv]
    exact ((r1 w).2 false).symm

/-! #### the automorphisms -/

theorem isAut_of {Δ : Finset (Finset Vx)} {f g : Vx → Vx} (hf : ∀ v ∈ verts Δ, f v ∈ verts Δ) (hg : ∀ v ∈ verts Δ, g v ∈ verts Δ)
    (hgf : ∀ v ∈ verts Δ, g (f v) = v) (hfg : ∀ v ∈ verts Δ, f (g v) = v) (hF : ∀ A ∈ Δ, A.image f ∈ Δ) (hG : ∀ A ∈ Δ, A.image g ∈ Δ) :
    Set.BijOn f (verts Δ : Set Vx) (verts Δ : Set Vx) ∧ ∀ A : Finset Vx, A ⊆ verts Δ → (A ∈ Δ ↔ A.image f ∈ Δ) := by
  refine ⟨⟨hf, fun v hv v' hv' h => by rw [← hgf v hv, h, hgf v' hv'], fun v hv => ⟨g v, hg v hv, hfg v hv⟩⟩, fun A hA => ⟨hF A, fun h => ?_⟩⟩
  have := hG _ h
  rwa [Finset.image_image, show A.image (g ∘ f) = A by
    conv_rhs => rw [← Finset.image_id (s := A)]
    exact Finset.image_congr fun v hv => hgf v (hA hv)] at this

include hM in
theorem cplx (hm : 2 ≤ m) : IsComplex (P1OF.cpfL cs χ m) := by
  obtain ⟨vt, hV⟩ := FUSSFAN.mdl_ex cs hM χ (m := m) (by omega)
  exact FUSSFAN.cpx cs χ hM hV (by omega)

include hM in
theorem faces_im (hm : 2 ≤ m) : (∀ A ∈ P1OF.cpfL cs χ m, A.image (R3EVEN.fuR χ m) ∈ P1OF.cpfL cs χ m) ∧ ∀ w : W, ∀ A ∈ P1OF.cpfL cs χ m, A.image (R3EVEN.fuAct cs w) ∈ P1OF.cpfL cs χ m := by
  obtain ⟨Φ, ⟨-, h1, h2, h3⟩, -⟩ := FUSSFAN.unitProof_FUSSFAN.1 B W M cs hM χ m hm
  refine ⟨fun A hA => (h1 false _).1 ?_, fun w A hA => (h1 false _).1 ?_⟩
  · have := h3 _ ((h1 false A).2 hA); rwa [FUSSRED.lft_mk] at this
  · have := h2 w _ ((h1 false A).2 hA); rwa [FUSSRED.lft_mk] at this

include hM in
theorem R_aut (hm : 2 ≤ m) : Set.BijOn (R3EVEN.fuR χ m) (verts (P1OF.cpfL cs χ m) : Set Vx) (verts (P1OF.cpfL cs χ m) : Set Vx) ∧
    ∀ A : Finset Vx, A ⊆ verts (P1OF.cpfL cs χ m) → (A ∈ P1OF.cpfL cs χ m ↔ A.image (R3EVEN.fuR χ m) ∈ P1OF.cpfL cs χ m) := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨r1, -, -, r4, -⟩ := FUSSRAY.unitProof_FUSSRAY B W M cs hM χ m hm1
  have h1 : ∀ v ∈ verts (P1OF.cpfL cs χ m), R3EVEN.fuR χ m v ∈ verts (P1OF.cpfL cs χ m) := fun v hv => (r1 v hv).2.1
  have hF := (faces_im (cs := cs) hM χ hm).1
  have h2 : ∀ n : ℕ, ∀ v ∈ verts (P1OF.cpfL cs χ m), (R3EVEN.fuR χ m)^[n] v ∈ verts (P1OF.cpfL cs χ m) := by
    intro n; induction n with
    | zero => exact fun v hv => hv
    | succ n ih => intro v hv; rw [Function.iterate_succ_apply]; exact ih _ (h1 v hv)
  have h3 : ∀ n : ℕ, ∀ A ∈ P1OF.cpfL cs χ m, A.image (R3EVEN.fuR χ m)^[n] ∈ P1OF.cpfL cs χ m := by
    intro n; induction n with
    | zero => intro A hA; rw [Function.iterate_zero, Finset.image_id]; exact hA
    | succ n ih => intro A hA; rw [Function.iterate_succ, ← Finset.image_image]; exact ih _ (hF A hA)
  refine isAut_of (g := (R3EVEN.fuR χ m)^[m * χ.order + 1]) h1 (h2 _) (fun v hv => ?_) (fun v hv => ?_) hF (h3 _)
  · rw [← Function.iterate_succ_apply]; exact (r4 v hv).1
  · exact (Function.iterate_succ_apply' (R3EVEN.fuR χ m) _ v).symm.trans (r4 v hv).1

theorem act_mul' (a b : W) (v : Vx) : R3EVEN.fuAct cs a (R3EVEN.fuAct cs b v) = R3EVEN.fuAct cs (a * b) v := by
  unfold R3EVEN.fuAct; rw [VIII11M.rho_mul]
theorem act_one' (v : Vx) : R3EVEN.fuAct cs (1 : W) v = v := by unfold R3EVEN.fuAct; rw [VIII11M.rho_one]

include hM in
theorem W_aut (hm : 2 ≤ m) (w : W) : Set.BijOn (R3EVEN.fuAct cs w) (verts (P1OF.cpfL cs χ m) : Set Vx) (verts (P1OF.cpfL cs χ m) : Set Vx) ∧
    ∀ A : Finset Vx, A ⊆ verts (P1OF.cpfL cs χ m) → (A ∈ P1OF.cpfL cs χ m ↔ A.image (R3EVEN.fuAct cs w) ∈ P1OF.cpfL cs χ m) := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨r1, -⟩ := FUSSRAY.unitProof_FUSSRAY B W M cs hM χ m hm1
  have hF := (faces_im (cs := cs) hM χ hm).2
  exact isAut_of (g := R3EVEN.fuAct cs w⁻¹) (fun v hv => ((r1 v hv).1 w).1) (fun v hv => ((r1 v hv).1 w⁻¹).1)
    (fun v _ => by rw [act_mul', inv_mul_cancel, act_one']) (fun v _ => by rw [act_mul', mul_inv_cancel, act_one']) (hF w) (hF w⁻¹)

/-- the rotation of the library as a permutation -/
noncomputable def Pf (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) : Equiv.Perm (VS (P1OF.cpfL cs χ m)) := permOf (P1OF.cpfL cs χ m) (R3EVEN.fuR χ m)

include hM in
theorem Pf_val (hm : 2 ≤ m) (v : VS (P1OF.cpfL cs χ m)) : (Pf cs χ m v).1 = R3EVEN.fuR χ m v.1 := permOf_apply (R_aut hM χ hm).1 v

include hM hst hp in
theorem R_uniq (hm : 2 ≤ m) (R : Equiv.Perm (VS (P1OF.cpfL cs χ m))) : IsRp χ st m p R ↔ R = (Pf cs χ m)⁻¹ := by
  have hm1 : 1 ≤ m := by omega
  have key : IsRp χ st m p (Pf cs χ m)⁻¹ := fun v => by
    have h1 := Th_fuR hM χ hst hp hm ((Pf cs χ m)⁻¹ v).2
    rw [← Pf_val hM χ hm] at h1
    have h2 : Pf cs χ m ((Pf cs χ m)⁻¹ v) = v := (Pf cs χ m).apply_symm_apply v
    rw [h2] at h1
    exact h1.symm
  constructor
  · intro h
    refine Equiv.ext fun v => Subtype.ext ?_
    exact (VIII11M.Th_bij hM χ hm1 hst hp).2.1 (R v).2 ((Pf cs χ m)⁻¹ v).2 ((h v).trans (key v).symm)
  · rintro rfl; exact key

/-- the exponent `-j mod (mh + 2)` -/
noncomputable def nk (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (j : ℤ) : ℕ := ((-j) % ((m : ℤ) * χ.order + 2)).toNat

theorem nk_spec (j : ℤ) : (nk cs χ m j : ℤ) = (-j) % ((m : ℤ) * χ.order + 2) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

include hM in
theorem Rj_val (hm : 2 ≤ m) (j : ℤ) (v : VS (P1OF.cpfL cs χ m)) : (((Pf cs χ m)⁻¹ ^ j) v).1 = (R3EVEN.fuR χ m)^[nk cs χ m j] v.1 := by
  have hm1 : 1 ≤ m := by omega
  have h2 : ∀ (n : ℕ) (v : VS (P1OF.cpfL cs χ m)), ((Pf cs χ m ^ n) v).1 = (R3EVEN.fuR χ m)^[n] v.1 := by
    intro n
    induction n with
    | zero => intro v; rfl
    | succ n ih => intro v; rw [pow_succ, Function.iterate_succ_apply, Equiv.Perm.mul_apply, ih, Pf_val hM χ hm]
  have h3 : Pf cs χ m ^ (m * χ.order + 2) = 1 := Equiv.ext fun v => Subtype.ext (by rw [h2]; exact ((FUSSRAY.unitProof_FUSSRAY B W M cs hM χ m hm1).2.2.2.1 v.1 v.2).1)
  have h4 : (Pf cs χ m)⁻¹ ^ j = Pf cs χ m ^ nk cs χ m j := by
    rw [← zpow_natCast, nk_spec, Int.emod_def, zpow_sub, zpow_mul, inv_zpow, zpow_neg]
    have : Pf cs χ m ^ ((m : ℤ) * χ.order + 2) = 1 := by exact_mod_cast h3
    rw [this, one_zpow, inv_one, mul_one]
  rw [h4, h2]

theorem R_pt' (Y : Submodule ℝ (B →₀ ℝ)) (v : Vx) : (R3EVEN.fuR χ m v).pt ∈ Y ↔ v.pt ∈ Y := by
  unfold R3EVEN.fuR
  split_ifs
  · exact Iff.rfl
  · exact neg_mem_iff
  · exact Iff.rfl

theorem on_complex (hc : IsComplex (P1OF.cpfL cs χ m)) (Y : Submodule ℝ (B →₀ ℝ)) : IsComplex (FUSSRAY.cpfmOn cs χ m Y) := by
  classical
  unfold FUSSRAY.cpfmOn
  refine ⟨Finset.mem_filter.2 ⟨hc.1, fun v hv => absurd hv (Finset.notMem_empty v)⟩, fun s hs t hts => ?_⟩
  rw [Finset.mem_filter] at hs ⊢
  exact ⟨hc.2 s hs.1 t hts, fun v hv => hs.2 v (hts hv)⟩

theorem mem_on (hc : IsComplex (P1OF.cpfL cs χ m)) (Y : Submodule ℝ (B →₀ ℝ)) (v : Vx) : v ∈ verts (FUSSRAY.cpfmOn cs χ m Y) ↔ v ∈ verts (P1OF.cpfL cs χ m) ∧ v.pt ∈ Y := by
  classical
  constructor
  · intro h
    have h1 := mem_verts' h
    unfold FUSSRAY.cpfmOn at h1
    rw [Finset.mem_filter] at h1
    exact ⟨mem_verts_of hc h1.1 (Finset.mem_singleton_self v), h1.2 v (Finset.mem_singleton_self v)⟩
  · rintro ⟨h1, h2⟩
    have h3 : ({v} : Finset Vx) ∈ FUSSRAY.cpfmOn cs χ m Y := by
      unfold FUSSRAY.cpfmOn
      rw [Finset.mem_filter]
      exact ⟨mem_verts' h1, fun u hu => by rw [Finset.mem_singleton.1 hu]; exact h2⟩
    unfold verts
    rw [Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨⟨_, h3, Finset.mem_singleton_self v⟩, h3⟩

include hM in
/-- the vertex map of `R^j ∘ w` on the part over `Y` -/
theorem row_on' (hm : 2 ≤ m) {Y : Submodule ℝ (B →₀ ℝ)} {w : W} (hw : Y.map (ρ cs w) = Y) (n : ℕ) :
    Set.BijOn (FUSSRAY.rotT χ m (n, w)) (verts (FUSSRAY.cpfmOn cs χ m Y) : Set Vx) (verts (FUSSRAY.cpfmOn cs χ m Y) : Set Vx) ∧
      ∀ A : Finset Vx, A ⊆ verts (FUSSRAY.cpfmOn cs χ m Y) → (A ∈ FUSSRAY.cpfmOn cs χ m Y ↔ A.image (FUSSRAY.rotT χ m (n, w)) ∈ FUSSRAY.cpfmOn cs χ m Y) := by
  classical
  have hm1 : 1 ≤ m := by omega
  have hc := cplx (cs := cs) hM χ hm
  have hR := R_aut (cs := cs) hM χ hm
  have hW := W_aut (cs := cs) hM χ hm w
  have it : ∀ n : ℕ, Set.BijOn (R3EVEN.fuR χ m)^[n] (verts (P1OF.cpfL cs χ m) : Set Vx) (verts (P1OF.cpfL cs χ m) : Set Vx) := fun n => hR.1.iterate n
  have ip : ∀ (n : ℕ) (v : Vx), ((R3EVEN.fuR χ m)^[n] v).pt ∈ Y ↔ v.pt ∈ Y := by
    intro n; induction n with
    | zero => exact fun v => Iff.rfl
    | succ n ih => intro v; rw [Function.iterate_succ_apply, ih, R_pt']
  have hwY : ∀ y, ρ cs w y ∈ Y ↔ y ∈ Y := fun y => by
    constructor
    · intro h; rw [← hw] at h; obtain ⟨y', h1, h2⟩ := h
      rwa [← F16.Glue.geometricRepresentation_apply_injective cs w h2]
    · intro h; rw [← hw]; exact ⟨y, h, rfl⟩
  have ap : ∀ v : Vx, (FUSSRAY.rotT χ m (n, w) v).pt ∈ Y ↔ v.pt ∈ Y := fun v => by
    unfold FUSSRAY.rotT; rw [ip]; exact hwY v.pt
  have hb : Set.BijOn (FUSSRAY.rotT χ m (n, w)) (verts (P1OF.cpfL cs χ m) : Set Vx) (verts (P1OF.cpfL cs χ m) : Set Vx) := (it n).comp hW.1
  have hfc : ∀ (n : ℕ) (A : Finset Vx), A ⊆ verts (P1OF.cpfL cs χ m) → (A ∈ P1OF.cpfL cs χ m ↔ A.image (R3EVEN.fuR χ m)^[n] ∈ P1OF.cpfL cs χ m) := by
    intro n; induction n with
    | zero => intro A _; rw [Function.iterate_zero, Finset.image_id]
    | succ n ih =>
      intro A hA
      rw [Function.iterate_succ, ← Finset.image_image, ← ih, ← hR.2 A hA]
      intro x hx; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx; exact hR.1.1 (hA hu)
  refine ⟨⟨fun v hv => ?_, fun v hv v' hv' h => ?_, fun v hv => ?_⟩, fun A hA => ?_⟩
  · have h1 := (mem_on χ hc Y v).1 hv
    exact (mem_on χ hc Y _).2 ⟨hb.1 h1.1, (ap v).2 h1.2⟩
  · exact hb.2.1 ((mem_on χ hc Y v).1 hv).1 ((mem_on χ hc Y v').1 hv').1 h
  · have h1 := (mem_on χ hc Y v).1 hv
    obtain ⟨u, hu, rfl⟩ := hb.2.2 h1.1
    exact ⟨u, (mem_on χ hc Y u).2 ⟨hu, (ap u).1 h1.2⟩, rfl⟩
  · have hA' : A ⊆ verts (P1OF.cpfL cs χ m) := fun v hv => ((mem_on χ hc Y v).1 (hA hv)).1
    have e : A ∈ P1OF.cpfL cs χ m ↔ A.image (FUSSRAY.rotT χ m (n, w)) ∈ P1OF.cpfL cs χ m := by
      rw [hW.2 A hA', hfc n, Finset.image_image]; rfl
      intro x hx; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx; exact hW.1.1 (hA' hu)
    unfold FUSSRAY.cpfmOn
    rw [Finset.mem_filter, Finset.mem_filter, e]
    refine and_congr_right fun _ => ⟨fun h v hv => ?_, fun h v hv => (ap v).1 (h _ (Finset.mem_image_of_mem _ hv))⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv; exact (ap u).2 (h u hu)

include hM in
theorem isRes_iff' (hm : 2 ≤ m) {Y : Submodule ℝ (B →₀ ℝ)} {q : ℤ × W} {θ : Equiv.Perm (VS (FUSSRAY.cpfmOn cs χ m Y))} :
    IsResm χ m (Pf cs χ m)⁻¹ Y q θ ↔ ∀ v, (θ v).1 = FUSSRAY.rotT χ m (nk cs χ m q.1, q.2) v.1 := by
  have hc := cplx (cs := cs) hM χ hm
  constructor
  · intro h v
    have h1 := (W_aut (cs := cs) hM χ hm q.2).1.1 ((mem_on χ hc Y v.1).1 v.2).1
    rw [h v ⟨_, h1⟩ rfl, Rj_val hM χ hm]; rfl
  · intro h v u e
    rw [h v, Rj_val hM χ hm, e]; rfl

include hM in
theorem res_ex' (hm : 2 ≤ m) {Y : Submodule ℝ (B →₀ ℝ)} {q : ℤ × W} (hq : Y.map (ρ cs q.2) = Y) : ∃! θ, IsResm χ m (Pf cs χ m)⁻¹ Y q θ := by
  have hb := (row_on' hM χ hm hq (nk cs χ m q.1)).1
  refine ⟨permOf _ (FUSSRAY.rotT χ m (nk cs χ m q.1, q.2)), (isRes_iff' hM χ hm).2 (permOf_apply hb), fun θ hθ => Equiv.ext fun v => Subtype.ext ?_⟩
  rw [(isRes_iff' hM χ hm).1 hθ, permOf_apply hb]

theorem exp_nk (j : ℤ) : Complex.exp (((2 * Real.pi * (nk cs χ m j : ℝ) / ((m : ℝ) * (χ.order : ℝ) + 2) : ℝ) : ℂ) * Complex.I) =
    Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ)) / ((m : ℂ) * (χ.order : ℂ) + 2)) := by
  have h0 : ((m : ℂ) * (χ.order : ℂ) + 2) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (m : ℝ) * (χ.order : ℝ) + 2).ne'
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-((-j) / ((m : ℤ) * (χ.order : ℤ) + 2)), ?_⟩
  have h1 : ((nk cs χ m j : ℕ) : ℂ) = -(j : ℂ) - ((m : ℂ) * (χ.order : ℂ) + 2) * (((-j) / ((m : ℤ) * (χ.order : ℤ) + 2) : ℤ) : ℂ) := by
    have := nk_spec (cs := cs) (m := m) χ j
    rw [Int.emod_def] at this
    have h := congrArg (fun z : ℤ => (z : ℂ)) this
    push_cast at h
    exact h
  push_cast
  rw [h1]
  field_simp
  ring

/-- the real form of the printed eigenspace -/
theorem eig_iff' (q : ℤ × W) (z : V × V) : z ∈ LinearMap.ker (FUSSRAY.wL cs q.2 - ROTCM.rotL B (2 * Real.pi * (nk cs χ m q.1 : ℝ) / ((m : ℝ) * (χ.order : ℝ) + 2))) ↔
    cx _ z ∈ Module.End.eigenspace ((ρ cs q.2).baseChange ℂ) (Complex.exp (-(2 * Real.pi * Complex.I * (q.1 : ℂ)) / ((m : ℂ) * (χ.order : ℂ) + 2))) := by
  rw [Module.End.mem_eigenspace_iff, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, ← cx_inj.eq_iff, cx_map, ← exp_nk, ← cx_smul]
  rfl

theorem eig_dim (Y : Submodule ℝ (B →₀ ℝ)) (H : Set (ℤ × W)) :
    Module.finrank ℝ (FUSSRAY.eigS χ m Y ((fun q : ℤ × W => (nk cs χ m q.1, q.2)) '' H)) = 2 * Module.finrank ℂ (eigR χ m Y H) := by
  refine cx_dim (eigR χ m Y H) _ fun z => ?_
  unfold eigR FUSSRAY.eigS
  rw [Submodule.mem_inf, Submodule.mem_inf, Submodule.mem_prod, cx_mem]
  refine and_congr_right fun _ => ?_
  simp only [Submodule.mem_iInf]
  constructor
  · intro h q hq; exact (eig_iff' χ q z).1 (h (nk cs χ m q.1, q.2) ⟨q, hq, rfl⟩)
  · intro h r hr
    obtain ⟨q, hq, rfl⟩ := hr
    exact (eig_iff' χ q z).2 (h q hq)

include hM hst in
/-- **Corollary 11.2 (1)** -/
theorem c112 (hm : 2 ≤ m) : C112 cs χ st m := by
  classical
  intro p hp
  have hm1 : 1 ≤ m := by omega
  have hc := cplx (cs := cs) hM χ hm
  refine ⟨⟨_, (R_uniq hM χ hst hp hm _).2 rfl, fun R hR => (R_uniq hM χ hst hp hm R).1 hR⟩, fun w v hv => Th_act hM χ hst hp hm w hv, fun R hR => ?_⟩
  obtain rfl := (R_uniq hM χ hst hp hm R).1 hR
  refine ⟨(autG (P1OF.cpfL cs χ m)).inv_mem (isAutP_of (R_aut hM χ hm) (Pf_val hM χ hm)), fun D Y hD hY H hH => ?_⟩
  let H' : Set (ℕ × W) := (fun q : ℤ × W => (nk cs χ m q.1, q.2)) '' H
  have h1 := FUSSFAN.unitProof_FUSSFAN.2.1 B W M cs hM χ m hm D H'
  have hYc := on_complex χ hc Y
  have hE : OrbG (FUSSRAY.cpfmOn cs χ m Y) (ThetaR χ m (Pf cs χ m)⁻¹ Y H) = ROTCM.orbitS (FUSSRAY.cpfmOn cs χ m Y) (FUSSRAY.rotT χ m '' H') := by
    refine OrbG_eq hYc _ _ (inv_gen hYc ?_ ?_)
    · rintro θ ⟨q, hq, hθ⟩
      exact ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, (isRes_iff' hM χ hm).1 hθ⟩
    · rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      obtain ⟨θ, hθ, -⟩ := res_ex' hM χ hm (hH q hq)
      exact ⟨θ, ⟨q, hq, hθ⟩, (isRes_iff' hM χ hm).1 hθ⟩
  have hdim := eig_dim (cs := cs) χ (m := m) Y H
  refine ⟨fun q hq => res_ex' hM χ hm (hH q hq), fun θ hθ => ?_, ?_⟩
  · have : ThetaR χ m (Pf cs χ m)⁻¹ Y H ≤ autG (FUSSRAY.cpfmOn cs χ m Y) :=
      (Subgroup.closure_le _).2 fun θ ⟨q, hq, hθ⟩ => isAutP_of (row_on' hM χ hm (hH q hq) _) ((isRes_iff' hM χ hm).1 hθ)
    exact this hθ
  · rw [hE]
    subst hY
    refine ⟨h1.1, ?_, h1.2.1⟩
    have h2 := h1.2.2
    rw [hdim] at h2
    push_cast at h2
    linarith

end PfB
end VIII11J

namespace VIII11J

open F1 F16 F74 FUSSPL

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedFintypeInType false

section PfC
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "LL" => VIII11M.Lp χ m
local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

/-- the parts of a grading that a basis gives -/
theorem internal_basis {ι H : Type} [AddCommGroup H] [Module ℝ H] (b : Module.Basis ι ℝ H) (f : ι → ℤ) : DirectSum.IsInternal fun t : ℤ => Submodule.span ℝ (b '' {p | f p = t}) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · intro t
    have h : (⨆ (t') (_ : t' ≠ t), Submodule.span ℝ (b '' {p | f p = t'})) ≤ Submodule.span ℝ (b '' {p | f p ≠ t}) :=
      iSup₂_le fun t' ht' => Submodule.span_mono (Set.image_mono fun p (hp : f p = t') => by change f p ≠ t; rw [hp]; exact ht')
    exact (b.linearIndependent.disjoint_span_image (Set.disjoint_left.2 fun p (h1 : f p = t) (h2 : f p ≠ t) => h2 h1)).mono_right h
  · refine top_le_iff.1 (b.span_eq.symm.trans_le (Submodule.span_le.2 ?_))
    rintro _ ⟨p, rfl⟩
    exact le_iSup (fun t : ℤ => Submodule.span ℝ (b '' {p | f p = t})) (f p) (Submodule.subset_span ⟨p, rfl, rfl⟩)

theorem Asp_le (C : Set (ℤ × B)) (S : Set ℤ) : VIII11M.Asp C S ≤ Finsupp.supported ℝ ℝ C := Submodule.span_le.2 (by
  rintro _ ⟨a, ha, -, rfl⟩; exact Finsupp.single_mem_supported ℝ _ ha)

theorem tb_mem {C : Set (ℤ × B)} (G : ℤ × B → ℤ × B → ℝ) (b : ℤ × B) : VIII11M.tb χ m C G b ∈ Finsupp.supported ℝ ℝ C :=
  Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (Finsupp.single_mem_supported ℝ _ ((VIII11M.mem_Wn χ).1 ha).1)

theorem Bsp_le (C D : Set (ℤ × B)) (G : ℤ × B → ℤ × B → ℝ) (S : Set ℤ) : VIII11M.Bsp χ m C D G S ≤ Finsupp.supported ℝ ℝ C := Submodule.span_le.2 (by
  rintro _ ⟨b, hb, -, rfl⟩; exact tb_mem χ G b)

theorem map_comap {C : Set (ℤ × B)} {N : Submodule ℝ (ℤ × B →₀ ℝ)} (h : N ≤ Finsupp.supported ℝ ℝ C) :
    (N.comap (Finsupp.supported ℝ ℝ C).subtype).map (Finsupp.supported ℝ ℝ C).subtype = N := by
  rw [Submodule.map_comap_subtype]; exact inf_eq_right.2 h

theorem Asp_iSup (C : Set (ℤ × B)) (S : Set ℤ) : (⨆ t ∈ S, VIII11M.Asp C {t}) = VIII11M.Asp C S := by
  apply le_antisymm
  · exact iSup₂_le fun t ht => Submodule.span_mono (by rintro _ ⟨a, h1, h2, rfl⟩; exact ⟨a, h1, by rw [Set.mem_singleton_iff.1 h2]; exact ht, rfl⟩)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨a, h1, h2, rfl⟩
    exact (le_iSup₂ (f := fun (t : ℤ) (_ : t ∈ S) => VIII11M.Asp C {t}) a.1 h2) (Submodule.subset_span ⟨a, h1, rfl, rfl⟩)

theorem Bsp_iSup (C D : Set (ℤ × B)) (G : ℤ × B → ℤ × B → ℝ) (S : Set ℤ) : (⨆ t ∈ S, VIII11M.Bsp χ m C D G {t}) = VIII11M.Bsp χ m C D G S := by
  apply le_antisymm
  · exact iSup₂_le fun t ht => Submodule.span_mono (by rintro _ ⟨a, h1, h2, rfl⟩; exact ⟨a, h1, by rw [Set.mem_singleton_iff.1 h2]; exact ht, rfl⟩)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨a, h1, h2, rfl⟩
    exact (le_iSup₂ (f := fun (t : ℤ) (_ : t ∈ S) => VIII11M.Bsp χ m C D G {t}) a.1 h2) (Submodule.subset_span ⟨a, h1, rfl, rfl⟩)

theorem prt_A (C : Set (ℤ × B)) (S : Set ℤ) : (REM8.prt (H := HC C) (At C) S).map (Finsupp.supported ℝ ℝ C).subtype = VIII11M.Asp C S := by
  unfold REM8.prt
  rw [Submodule.map_iSup, ← Asp_iSup]
  refine iSup_congr fun t => ?_
  rw [Submodule.map_iSup]
  exact iSup_congr fun _ => map_comap (Asp_le C {t})

theorem prt_B (C D : Set (ℤ × B)) (G : ℤ × B → ℤ × B → ℝ) (S : Set ℤ) : (REM8.prt (H := HC C) (Bt χ m C D G) S).map (Finsupp.supported ℝ ℝ C).subtype = VIII11M.Bsp χ m C D G S := by
  unfold REM8.prt
  rw [Submodule.map_iSup, ← Bsp_iSup]
  refine iSup_congr fun t => ?_
  rw [Submodule.map_iSup]
  exact iSup_congr fun _ => map_comap (Bsp_le χ C D G {t})

theorem le_of_map {C : Set (ℤ × B)} {N N' : Submodule ℝ (HC C)} (h : N.map (Finsupp.supported ℝ ℝ C).subtype ≤ N'.map (Finsupp.supported ℝ ℝ C).subtype) : N ≤ N' :=
  (Submodule.map_le_map_iff_of_injective (Submodule.subtype_injective _) N N').1 h

theorem cut_map (C D : Set (ℤ × B)) (G : ℤ × B → ℤ × B → ℝ) (s : ℤ) : (REM8.cutS (H := HC C) (At C) (Bt χ m C D G) s).map (Finsupp.supported ℝ ℝ C).subtype = VIII11M.Cut χ m C D G s := by
  unfold REM8.cutS VIII11M.Cut
  rw [Submodule.map_inf _ (Submodule.subtype_injective _), prt_A, prt_B]

variable {C D : Set (ℤ × B)} {G K : ℤ × B → ℤ × B → ℝ}

include hM hst in
/-- the gradings and the inclusions -/
theorem ab4 (hm2 : 2 ≤ m) (hC : VIII11M.IsCl χ st m C) (hD : VIII11M.IsCl χ st m D) (h1 : VIII11M.Ml1 χ m C D) (hG : VIII11M.IsG χ m C D G) (hK : VIII11M.IsK χ m C D K) : AB4 χ m C D G := by
  have hm : 1 ≤ m := by omega
  obtain ⟨li, sp⟩ := VIII11M.tb_basis χ hM hm2 hC.prop hD.prop h1 hG hK
  have int : ∀ {S : Set (ℤ × B)} (v : ℤ × B → ℤ × B →₀ ℝ), LinearIndependent ℝ (fun a : S => v a) → Submodule.span ℝ (Set.range fun a : S => v a) = Finsupp.supported ℝ ℝ C →
      DirectSum.IsInternal fun t : ℤ => (Submodule.span ℝ {u | ∃ a ∈ S, a.1 ∈ ({t} : Set ℤ) ∧ u = v a}).comap (Finsupp.supported ℝ ℝ C).subtype := fun {S} v l1 l2 => by
    let b : Module.Basis S ℝ (HC C) := (Module.Basis.span l1).map (LinearEquiv.ofEq _ _ l2)
    have hb : ∀ a : S, ((b a : HC C) : ℤ × B →₀ ℝ) = v a := fun a => by
      change ((LinearEquiv.ofEq _ _ l2 (Module.Basis.span l1 a) : HC C) : ℤ × B →₀ ℝ) = v a
      rw [LinearEquiv.coe_ofEq_apply, Module.Basis.span_apply]
    have h := internal_basis (H := HC C) b fun a : S => a.1.1
    convert h using 1
    funext t
    refine Submodule.map_injective_of_injective (Submodule.subtype_injective _) ?_
    rw [map_comap (Submodule.span_le.2 (by rintro _ ⟨a, h1, -, rfl⟩; rw [← l2]; exact Submodule.subset_span ⟨⟨a, h1⟩, rfl⟩)), Submodule.map_span]
    congr 1
    ext u; constructor
    · rintro ⟨a, h1, h2, rfl⟩; exact ⟨_, ⟨⟨a, h1⟩, h2, rfl⟩, hb _⟩
    · rintro ⟨_, ⟨a, h2, rfl⟩, rfl⟩; exact ⟨a.1, a.2, h2, hb _⟩
  refine ⟨?_, int _ li sp, fun T => le_of_map ?_, fun t => le_of_map ?_, cut_map χ C D G⟩
  · refine int (fun a => Finsupp.single a 1) ((Finsupp.linearIndependent_single_one ℝ (ℤ × B)).comp _ Subtype.val_injective) ?_
    rw [Finsupp.supported_eq_span_single]; congr 1; ext v; simp
  · have e := prt_A C (Set.Icc (T - χ.order) T)
    unfold REM8.prt at e
    unfold Bt
    rw [e, map_comap (Bsp_le χ C D G _)]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨b, hb, h2, rfl⟩
    refine Submodule.sum_mem _ fun a ha => ?_
    by_cases h0 : G a b = 0
    · rw [h0, zero_smul]; exact zero_mem _
    · have h3 := VIII11M.G_rng hM χ hC.prop h1 hD.prop.pl hG hb ha h0
      have h4 : b.1 = T := h2
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ((VIII11M.mem_Wn χ).1 ha).1, ⟨by omega, by omega⟩, rfl⟩)
  · have e := prt_B χ (m := m) C D G (Set.Icc t (t + χ.order))
    unfold REM8.prt at e
    unfold At
    rw [e, map_comap (Asp_le C _)]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, ha, h2, rfl⟩
    rw [SetLike.mem_coe, VIII11M.K_inv χ hM hm2 hC.prop hD.prop h1 hG hK ha]
    refine Submodule.sum_mem _ fun b hb => ?_
    by_cases h0 : K b a = 0
    · rw [h0, zero_smul]; exact zero_mem _
    · have h3 := VIII11M.K_rng hM χ hD.prop h1 hK ha hb h0
      have h4 : a.1 = t := h2
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, ((VIII11M.mem_Wn χ).1 hb).1, ⟨by omega, by omega⟩, rfl⟩)

end PfC
end VIII11J

namespace VIII11J

open F1 F16 F74 FUSSPL

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedFintypeInType false

section PfC2
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "LL" => VIII11M.Lp χ m

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {C D : Set (ℤ × B)} {G K : ℤ × B → ℤ × B → ℝ}

theorem As_Asp (C : Set (ℤ × B)) (I : ℤ → Prop) : VIII11C.As C I = VIII11M.Asp C {t | I t} := by
  unfold VIII11C.As VIII11M.Asp
  rw [Finsupp.supported_eq_span_single]
  congr 1
  ext v; constructor
  · rintro ⟨a, ⟨h1, h2⟩, rfl⟩; exact ⟨a, h1, h2, rfl⟩
  · rintro ⟨a, h1, h2, rfl⟩; exact ⟨a, ⟨h1, h2⟩, rfl⟩

theorem Rh_tb (hG : VIII11M.IsG χ m C D G) {b : ℤ × B} (hb : b ∈ D) : Finsupp.linearCombination ℝ (dv χ) (VIII11M.tb χ m C G b) = dv χ b := by
  unfold VIII11M.tb
  rw [map_sum, hG b hb]
  exact Finset.sum_congr rfl fun a _ => by rw [map_smul, Finsupp.linearCombination_single, one_smul]

include hM hst in
theorem cuts (hm2 : 2 ≤ m) (hC : VIII11M.IsCl χ st m C) (hD : VIII11M.IsCl χ st m D) (h1 : VIII11M.Ml1 χ m C D) : VIII11C.CUTS χ (om M) m C D := by
  have hm : 1 ≤ m := by omega
  have hst' : ∀ i, ρ cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i) := by rw [lon_Fw hM χ]; exact hst
  refine VIII11C.c_cuts cs χ hM (om_fw (cs := cs)) hst' hm2 ((mcl_cl hM χ hst hm C).2 hC) ((mcl_cl hM χ hst hm D).2 hD) fun a ha b hb => ?_
  rw [dd_dv, ll_lv]
  exact ⟨h1 a ha b hb, VIII11M.ml3 hM χ hm hst hC.prop hD.prop h1 ha hb⟩

include hM hst in
theorem Tl_tb (hm2 : 2 ≤ m) (hC : VIII11M.IsCl χ st m C) (hD : VIII11M.IsCl χ st m D) (h1 : VIII11M.Ml1 χ m C D) (hG : VIII11M.IsG χ m C D G) {b : ℤ × B} (hb : b ∈ D) (w : ℤ × B →₀ ℝ) :
    VIII11C.Tl χ m C b w ↔ w = VIII11M.tb χ m C G b := by
  have h : VIII11C.Tl χ m C b (VIII11M.tb χ m C G b) := by
    refine ⟨Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (Finsupp.single_mem_supported ℝ _ ?_), ?_⟩
    · obtain ⟨h2, h3, h4⟩ := (VIII11M.mem_Wn χ).1 ha
      exact ⟨h2, by omega, by rw [per_Lp]; omega⟩
    · unfold VIII11C.Rh; rw [dd_dv]; exact Rh_tb χ hG hb
  constructor
  · intro hw; exact ((cuts hM χ hst hm2 hC hD h1).1 b hb).unique hw h
  · rintro rfl; exact h

include hM hst in
theorem Bs_Bsp (hm2 : 2 ≤ m) (hC : VIII11M.IsCl χ st m C) (hD : VIII11M.IsCl χ st m D) (h1 : VIII11M.Ml1 χ m C D) (hG : VIII11M.IsG χ m C D G) (I : ℤ → Prop) :
    VIII11C.Bs χ m C D I = VIII11M.Bsp χ m C D G {t | I t} := by
  unfold VIII11C.Bs VIII11M.Bsp
  congr 1
  ext w; constructor
  · rintro ⟨b, hb, h2, h3⟩; exact ⟨b, hb, h2, (Tl_tb hM χ hst hm2 hC hD h1 hG hb w).1 h3⟩
  · rintro ⟨b, hb, h2, h3⟩; exact ⟨b, hb, h2, (Tl_tb hM χ hst hm2 hC hD h1 hG hb w).2 h3⟩

include hM hst in

theorem Prj_Pr (hm2 : 2 ≤ m) (hC : VIII11M.IsCl χ st m C) (hD : VIII11M.IsCl χ st m D) (h1 : VIII11M.Ml1 χ m C D) (hG : VIII11M.IsG χ m C D G) (r : ℤ) (w w' : ℤ × B →₀ ℝ) :
    (VIII11C.Cut χ m C D r = VIII11M.Cut χ m C D G r) ∧ (VIII11C.Prj χ m C D r w w' ↔ VIII11M.IsPr χ m C D G r w w') := by
  have e : VIII11C.Cut χ m C D r = VIII11M.Cut χ m C D G r := by
    unfold VIII11C.Cut VIII11M.Cut; rw [As_Asp, Bs_Bsp hM χ hst hm2 hC hD h1 hG]; rfl
  refine ⟨e, ?_⟩
  unfold VIII11C.Prj VIII11M.IsPr
  rw [e, As_Asp, Bs_Bsp hM χ hst hm2 hC hD h1 hG]; rfl

/-! #### coordinates -/

theorem ip_sub' (u u' v : V) : VIII11M.ip M (u - u') v = VIII11M.ip M u v - VIII11M.ip M u' v := by rw [map_sub, LinearMap.sub_apply]

include hM in
theorem co_up {s : ℤ} (hD : ∀ x ∈ D, IsPl χ x) (v : V) {y : ℤ × B} (hy : IsPl χ y) (h : y.1 = s + 1 ∨ y.1 = s + 2) [Decidable (y.1 = s + 2 ∧ (s, y.2) ∈ D)] :
    VIII11M.ip M (VIII11C.upm χ (om M) D s v) (lv χ y) = if y.1 = s + 2 ∧ (s, y.2) ∈ D then 0 else VIII11M.ip M v (lv χ y) := by
  classical
  have key : ∀ j, VIII11M.ip M (if (s, j) ∈ D then VIII11C.upm χ (om M) D s v - VIII11C.upm χ (om M) D s v + (FANPLACE.ip M v (FANPLACE.ll χ (om M) (s + 2, j)) • FANPLACE.dd χ (s, j)) else 0) (lv χ y) =
      if (s, j) ∈ D then VIII11M.ip M v (lv χ (s + 2, j)) * (if y.1 = s + 2 ∧ y.2 = j then -1 else 0) else 0 := by
    intro j
    by_cases hj : (s, j) ∈ D
    · rw [ite_eq_left hj, ite_eq_left hj, sub_self, zero_add, map_smul, LinearMap.smul_apply, smul_eq_mul, ip_ip, ll_lv, dd_dv]
      congr 1
      have hp := hD _ hj
      rcases h with h | h
      · rw [ite_eq_right (by omega)]
        have := FANPLACE.n3 cs χ hM (om_fw (cs := cs)) (x := (s, j)) (y := y) hp hy (Or.inl (by dsimp only; omega))
        rwa [dd_dv, ll_lv] at this
      · have hy' : IsPl χ (s, y.2) := by
          unfold IsPl at hy ⊢; rw [hy, h]; exact decide_eq_decide.2 (by dsimp only; omega)
        have e : y = ((s, y.2).1 + 2, (s, y.2).2) := Prod.ext h rfl
        rw [e, VIII11M.lv_plus hM χ, VIII11M.e3 hM χ hy' hp, VIII11M.e1 hM χ (x := (s, j)) (y := (s, y.2)) rfl]
        by_cases hij : y.2 = j
        · rw [ite_eq_left (by rw [hij]), ite_eq_left ⟨rfl, hij⟩]
        · rw [ite_eq_right (fun e => hij (Prod.mk.inj e).2), ite_eq_right (fun e => hij e.2), neg_zero]
    · rw [ite_eq_right hj, ite_eq_right hj, map_zero, LinearMap.zero_apply]
  have h2 : VIII11C.upm χ (om M) D s v = v + ∑ j, (if (s, j) ∈ D then VIII11C.upm χ (om M) D s v - VIII11C.upm χ (om M) D s v + (FANPLACE.ip M v (FANPLACE.ll χ (om M) (s + 2, j)) • FANPLACE.dd χ (s, j)) else 0) := by
    conv_lhs => unfold VIII11C.upm
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [sub_self, zero_add]
  rw [h2, map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun j _ => key j]
  rw [Finset.sum_eq_single y.2 (fun j _ hj => by rw [ite_eq_right (fun e => hj e.2.symm : ¬ (y.1 = s + 2 ∧ y.2 = j)), mul_zero, ite_self]) fun h => absurd (Finset.mem_univ _) h]
  by_cases h3 : y.1 = s + 2
  · by_cases h4 : (s, y.2) ∈ D
    · rw [ite_eq_left h4, ite_eq_left ⟨h3, rfl⟩, ite_eq_left ⟨h3, h4⟩, ← h3]; ring
    · rw [ite_eq_right h4, ite_eq_right (fun e => h4 e.2), add_zero]
  · rw [ite_eq_right (fun e => h3 e.1 : ¬ (y.1 = s + 2 ∧ y.2 = y.2)), mul_zero, ite_self, add_zero, ite_eq_right (fun e => h3 e.1)]

include hM in
theorem co_dn {s : ℤ} (hC : ∀ x ∈ C, IsPl χ x) (v : V) {y : ℤ × B} (hy : IsPl χ y) (h : y.1 = s - 1 ∨ y.1 = s) [Decidable (y.1 = s - 1 ∧ y ∈ C)] :
    VIII11M.ip M (VIII11C.dnm χ (om M) C s v) (lv χ y) = if y.1 = s - 1 ∧ y ∈ C then 0 else VIII11M.ip M v (lv χ y) := by
  classical
  have key : ∀ j, VIII11M.ip M (if (s - 1, j) ∈ C then (VIII11M.ip M v (lv χ (s - 1, j)) • dv χ (s - 1, j)) else 0) (lv χ y) =
      if (s - 1, j) ∈ C then VIII11M.ip M v (lv χ (s - 1, j)) * (if y.1 = s - 1 ∧ y.2 = j then 1 else 0) else 0 := by
    intro j
    by_cases hj : (s - 1, j) ∈ C
    · rw [ite_eq_left hj, ite_eq_left hj, map_smul, LinearMap.smul_apply, smul_eq_mul]
      congr 1
      have hp := hC _ hj
      rcases h with h | h
      · have := VIII11M.e1 hM χ (x := y) (y := (s - 1, j)) h
        unfold VIII11M.bk at this
        rw [this]
        by_cases hij : y.2 = j
        · rw [ite_eq_left (show (s - 1, j) = y from Prod.ext h.symm hij.symm), ite_eq_left ⟨h, hij⟩]
        · rw [ite_eq_right (fun e : (s - 1, j) = y => hij (congrArg Prod.snd e).symm), ite_eq_right (fun e => hij e.2)]
      · rw [ite_eq_right (by omega)]
        have := FANPLACE.n3 cs χ hM (om_fw (cs := cs)) (x := (s - 1, j)) (y := y) hp hy (Or.inl (by dsimp only; omega))
        rwa [dd_dv, ll_lv] at this
    · rw [ite_eq_right hj, ite_eq_right hj, map_zero, LinearMap.zero_apply]
  have h2 : VIII11C.dnm χ (om M) C s v = v - ∑ j, (if (s - 1, j) ∈ C then (VIII11M.ip M v (lv χ (s - 1, j)) • dv χ (s - 1, j)) else 0) := by
    unfold VIII11C.dnm
    rw [ll_lv, dd_dv]
    congr 1
  rw [h2, map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun j _ => key j]
  rw [Finset.sum_eq_single y.2 (fun j _ hj => by rw [ite_eq_right (fun e => hj e.2.symm : ¬ (y.1 = s - 1 ∧ y.2 = j)), mul_zero, ite_self]) fun h => absurd (Finset.mem_univ _) h]
  by_cases h3 : y.1 = s - 1
  · have e : ((s - 1, y.2) : ℤ × B) = y := Prod.ext h3.symm rfl
    rw [e]
    by_cases h4 : y ∈ C
    · rw [ite_eq_left h4, ite_eq_left ⟨h3, rfl⟩, ite_eq_left ⟨h3, h4⟩]; ring
    · rw [ite_eq_right h4, ite_eq_right (fun e => h4 e.2), sub_zero]
  · rw [ite_eq_right (fun e => h3 e.1 : ¬ (y.1 = s - 1 ∧ y.2 = y.2)), mul_zero, ite_self, sub_zero, ite_eq_right (fun e => h3 e.1)]

/-! #### the shift on `ℋ` -/

include hM hst in
theorem shk_inj (k : ℤ) : Function.Injective (shk χ st m k) := fun a b h => by
  have := congrArg (shk χ st m (-k)) h
  rwa [VIII11M.sh_sh' hM χ hst, VIII11M.sh_sh' hM χ hst, neg_add_cancel, VIII11M.sh_zero', VIII11M.sh_zero'] at this

include hM hst in
theorem shH_tb (hm2 : 2 ≤ m) (hC : VIII11M.IsCl χ st m C) (hD : VIII11M.IsCl χ st m D) (hG : VIII11M.IsG χ m C D G) {b : ℤ × B} (hb : b ∈ D) (k : ℤ) :
    Finsupp.lmapDomain ℝ ℝ (shk χ st m k) (VIII11M.tb χ m C G b) = VIII11M.tb χ m C G (shk χ st m k b) := by
  obtain ⟨x, hx⟩ := VIII11M.enu_ex hM χ (by omega) hst hC
  have h0 := VIII11M.tb_sh χ hM hst hm2 hC.prop hD.prop hG hx hb 0
  rw [VIII11M.sh_zero'] at h0
  rw [h0, VIII11M.tb_sh χ hM hst hm2 hC.prop hD.prop hG hx hb k, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, VIII11M.sh_zero']

include hM hst in
/-- the shift as a linear bijection of `ℋ` -/
theorem sig_ex (hC : VIII11M.IsCl χ st m C) : ∃ σ : HC C ≃ₗ[ℝ] HC C, ∀ w : HC C, ((σ w : HC C) : ℤ × B →₀ ℝ) = VIII11M.shH χ st m w := by
  have mp : ∀ k : ℤ, ∀ w ∈ Finsupp.supported ℝ ℝ C, Finsupp.lmapDomain ℝ ℝ (shk χ st m k) w ∈ Finsupp.supported ℝ ℝ C := fun k w hw => by
    rw [Finsupp.supported_eq_span_single] at hw
    induction hw using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨a, ha, rfl⟩ := h
      rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]; exact Finsupp.single_mem_supported ℝ _ (hC.prop.sh a ha k)
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ h h' => rw [map_add]; exact add_mem h h'
    | smul r _ _ h => rw [map_smul]; exact Submodule.smul_mem _ r h
  have cmp : ∀ k l : ℤ, k + l = 0 → ∀ w : ℤ × B →₀ ℝ, Finsupp.lmapDomain ℝ ℝ (shk χ st m k) (Finsupp.lmapDomain ℝ ℝ (shk χ st m l) w) = w := fun k l h w => by
    rw [Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
    have : (shk χ st m k ∘ shk χ st m l) = id := funext fun a => by rw [Function.comp_apply, VIII11M.sh_sh' hM χ hst, h, VIII11M.sh_zero']; rfl
    rw [this, Finsupp.mapDomain_id]
  exact ⟨LinearEquiv.ofLinearMap ((Finsupp.lmapDomain ℝ ℝ (shk χ st m 1)).restrict (mp 1)) ((Finsupp.lmapDomain ℝ ℝ (shk χ st m (-1))).restrict (mp (-1)))
    (LinearMap.ext fun w => Subtype.ext (cmp 1 (-1) (by norm_num) w)) (LinearMap.ext fun w => Subtype.ext (cmp (-1) 1 (by norm_num) w)), fun w => rfl⟩

include hM hst in
theorem sigA (hC : VIII11M.IsCl χ st m C) (σ : HC C ≃ₗ[ℝ] HC C) (hσ : ∀ w : HC C, ((σ w : HC C) : ℤ × B →₀ ℝ) = VIII11M.shH χ st m w) (t : ℤ) :
    (At C t).map (σ : HC C →ₗ[ℝ] HC C) = At C (t + LL) := by
  have hh : (Finsupp.supported ℝ ℝ C).subtype ∘ₗ (σ : HC C →ₗ[ℝ] HC C) = VIII11M.shH χ st m ∘ₗ (Finsupp.supported ℝ ℝ C).subtype := LinearMap.ext hσ
  refine Submodule.map_injective_of_injective (Submodule.subtype_injective _) ?_
  rw [← Submodule.map_comp, hh, Submodule.map_comp]
  unfold At
  rw [map_comap (Asp_le C _), map_comap (Asp_le C _)]
  unfold VIII11M.Asp
  rw [Submodule.map_span]
  congr 1
  ext v; constructor
  · rintro ⟨_, ⟨a, ha, h5, rfl⟩, rfl⟩
    exact ⟨_, hC.prop.sh a ha 1, by rw [Set.mem_singleton_iff] at h5 ⊢; rw [VIII11M.sh_fst', h5, one_mul], VIII11M.shH_s χ a⟩
  · rintro ⟨a, ha, h5, rfl⟩
    refine ⟨_, ⟨_, hC.prop.sh a ha (-1), ?_, rfl⟩, ?_⟩
    · rw [Set.mem_singleton_iff] at h5 ⊢; rw [VIII11M.sh_fst', h5]; ring
    · rw [VIII11M.shH_s, VIII11M.sh_sh' hM χ hst, add_neg_cancel, VIII11M.sh_zero']

include hM hst in
theorem sigB (hm2 : 2 ≤ m) (hC : VIII11M.IsCl χ st m C) (hD : VIII11M.IsCl χ st m D) (hG : VIII11M.IsG χ m C D G) (σ : HC C ≃ₗ[ℝ] HC C)
    (hσ : ∀ w : HC C, ((σ w : HC C) : ℤ × B →₀ ℝ) = VIII11M.shH χ st m w) (t : ℤ) : (Bt χ m C D G t).map (σ : HC C →ₗ[ℝ] HC C) = Bt χ m C D G (t + LL) := by
  have hh : (Finsupp.supported ℝ ℝ C).subtype ∘ₗ (σ : HC C →ₗ[ℝ] HC C) = VIII11M.shH χ st m ∘ₗ (Finsupp.supported ℝ ℝ C).subtype := LinearMap.ext hσ
  have ht : ∀ b ∈ D, VIII11M.shH χ st m (VIII11M.tb χ m C G b) = VIII11M.tb χ m C G (shk χ st m 1 b) := fun b hb => shH_tb hM χ hst hm2 hC hD hG hb 1
  refine Submodule.map_injective_of_injective (Submodule.subtype_injective _) ?_
  rw [← Submodule.map_comp, hh, Submodule.map_comp]
  unfold Bt
  rw [map_comap (Bsp_le χ C D G _), map_comap (Bsp_le χ C D G _)]
  unfold VIII11M.Bsp
  rw [Submodule.map_span]
  congr 1
  ext v; constructor
  · rintro ⟨_, ⟨a, ha, h5, rfl⟩, rfl⟩
    exact ⟨_, hD.prop.sh a ha 1, by rw [Set.mem_singleton_iff] at h5 ⊢; rw [VIII11M.sh_fst', h5, one_mul], ht a ha⟩
  · rintro ⟨a, ha, h5, rfl⟩
    refine ⟨_, ⟨_, hD.prop.sh a ha (-1), ?_, rfl⟩, ?_⟩
    · rw [Set.mem_singleton_iff] at h5 ⊢; rw [VIII11M.sh_fst', h5]; ring
    · rw [ht _ (hD.prop.sh a ha (-1)), VIII11M.sh_sh' hM χ hst, add_neg_cancel, VIII11M.sh_zero']

set_option maxHeartbeats 2000000 in
include hM hst in

theorem ud4 (hm2 : 2 ≤ m) (hC : VIII11M.IsCl χ st m C) (hD : VIII11M.IsCl χ st m D) (h1 : VIII11M.Ml1 χ m C D) (hG : VIII11M.IsG χ m C D G) (hK : VIII11M.IsK χ m C D K) : UD4 χ st m C D G := by
  classical
  obtain ⟨i1, i2, i3, i4, i5⟩ := ab4 hM χ hst hm2 hC hD h1 hG hK
  obtain ⟨α, β, P, h2, h3, h4, -⟩ := REM8.cutspaces (HC C) V (At C) (Bt χ m C D G) χ.order i1 i2 i3 i4
  obtain ⟨σ, hσ⟩ := sig_ex hM χ hst (m := m) hC
  have hcut := cuts hM χ hst hm2 hC hD h1
  have hCe : ∀ s, VIII11C.Cut χ m C D s = VIII11M.Cut χ m C D G s := fun s => (Prj_Pr hM χ hst hm2 hC hD h1 hG s 0 0).1
  have memc : ∀ {s : ℤ} {w : HC C}, w ∈ REM8.cutS (H := HC C) (At C) (Bt χ m C D G) s → (w : ℤ × B →₀ ℝ) ∈ VIII11C.Cut χ m C D s := fun {s w} hw => by
    rw [hCe, ← i5 s]; exact ⟨w, hw, rfl⟩
  have sA := sigA hM χ hst hC σ hσ
  have sB := sigB hM χ hst hm2 hC hD hG σ hσ
  have h5 := h4 LL σ sA sB
  refine ⟨α, β, P, σ, hσ, h2, fun s => ?_⟩
  obtain ⟨j1, j2, j3, j4, j5, j6, j7, j8, j9, j10⟩ := h3 s
  have isP : ∀ (r : ℤ) (z : HC C), VIII11C.Prj χ m C D r z (P r z) := fun r z => by
    refine (Prj_Pr hM χ hst hm2 hC hD h1 hG r _ _).2.2 ?_
    obtain ⟨-, -, -, -, -, -, k7, -⟩ := h3 r
    refine ⟨by rw [← i5 r]; exact ⟨_, (k7 z).1, rfl⟩, ?_⟩
    rw [← prt_A, ← prt_B, ← Submodule.map_sup]
    exact ⟨_, (k7 z).2, rfl⟩
  have eR : ∀ z : HC C, rhoC χ C z = VIII11C.Rh χ (z : ℤ × B →₀ ℝ) := fun z => by unfold rhoC VIII11C.Rh; rw [dd_dv]; rfl
  refine ⟨j1, j2, j3, j4, j5, j6, ?_, j7, j8, j9, j10, (h5 s).1, (h5 s).2, fun w hw => ⟨fun y hy hy' => ?_, fun y hy hy' => ?_⟩⟩
  · intro z hz z' hz' e
    rw [eR, eR] at e
    exact Subtype.ext ((hcut.2 s).1 (memc hz) (memc hz') e)
  · obtain ⟨-, k2, -⟩ := (hcut.2 s).2 w (memc hw)
    rw [eR, k2 _ (isP (s + 1) w), ← eR, co_up hM χ hD.prop.pl _ hy hy']
  · obtain ⟨-, -, -, k2⟩ := (hcut.2 s).2 w (memc hw)
    rw [eR, k2 _ (isP (s - 1) w), ← eR, co_dn hM χ hC.prop.pl _ hy hy']

end PfC2
end VIII11J

namespace VIII11J

open F1 F16 F74 FUSSPL

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedFintypeInType false

section PfC3
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "LL" => VIII11M.Lp χ m

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {C D : Set (ℤ × B)} {G K : ℤ × B → ℤ × B → ℝ}

/-- the number of the lift of the label of `a` in the window of `b` -/
noncomputable def nn (χ : Bicolouring cs) (m : ℕ) (a b : ℤ × B) : ℤ := -((a.1 - (b.1 - VIII11M.Lp χ m + 1)) / VIII11M.Lp χ m)

include hM hst in
theorem lif_k (hm : 1 ≤ m) (a b : ℤ × B) : VIII11M.lif χ st m a.1 b = shk χ st m (-nn χ m a b) b := by
  have hL := VIII11M.L_pos hM χ (m := m)
  have h1 := VIII11M.lif_win hM χ (st := st) (m := m) (b.1 - LL + 1) a
  refine VIII11M.lif_eq hM χ hst ⟨_, rfl⟩ ?_
  have h2 : (VIII11M.lif χ st m (b.1 - LL + 1) a).1 = a.1 + nn χ m a b * LL := rfl
  rw [h2] at h1
  rw [VIII11M.sh_fst']
  constructor <;> nlinarith [h1.1, h1.2]

include hM hst in
/-- `G(z) K(z⁻¹) = 1` -/
theorem gkz (hm2 : 2 ≤ m) (hC : VIII11M.IsCl χ st m C) (hD : VIII11M.IsCl χ st m D) (h1 : VIII11M.Ml1 χ m C D) (hG : VIII11M.IsG χ m C D G) (hK : VIII11M.IsK χ m C D K)
    {x z : B → ℤ × B} (hx : VIII11M.Enu χ st m C x) (hz : VIII11M.Enu χ st m D z) : GKZ χ st m G K x z := by
  classical
  have hm : 1 ≤ m := by omega
  have hL := VIII11M.L_pos hM χ (m := m)
  refine REM8.laurent B (VIII11M.Gm χ st m G x z) (VIII11M.Km χ st m K x z) (fun i => (x i).1) (fun j => (z j).1) (fun i j => nn χ m (x i) (z j)) (fun i j => VIII11M.Eab χ st m (x i) (z j)) LL
    (fun i j => rfl) (fun j l => ∑ i, VIII11M.Gm χ st m G x z i j • Finsupp.single (i, l + nn χ m (x i) (z j)) 1) (fun j l => rfl) fun i l => ?_
  -- the coordinates (label, lift number) are the coordinates by the lifts
  let e := VIII11M.lev χ hM hst hC.prop hx
  have hinj : Function.Injective fun q : B × ℤ => (e q : ℤ × B) := Subtype.val_injective.comp e.injective
  have he : ∀ i l, ((e (i, l) : C) : ℤ × B) = shk χ st m l (x i) := fun i l => rfl
  refine Finsupp.mapDomain_injective hinj ?_
  change Finsupp.lmapDomain ℝ ℝ (fun q : B × ℤ => (e q : ℤ × B)) _ = Finsupp.lmapDomain ℝ ℝ (fun q : B × ℤ => (e q : ℤ × B)) _
  have hs : ∀ i l, Finsupp.lmapDomain ℝ ℝ (fun q : B × ℤ => (e q : ℤ × B)) (Finsupp.single (i, l) 1) = Finsupp.single (shk χ st m l (x i)) 1 := fun i l => by
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, he]
  have hb : ∀ j l, Finsupp.lmapDomain ℝ ℝ (fun q : B × ℤ => (e q : ℤ × B)) (∑ i, VIII11M.Gm χ st m G x z i j • Finsupp.single (i, l + nn χ m (x i) (z j)) 1) = VIII11M.tb χ m C G (shk χ st m l (z j)) := fun j l => by
    rw [VIII11M.tb_sh χ hM hst hm2 hC.prop hD.prop hG hx (hz.1 j), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hs]
    have : VIII11M.lif χ st m ((z j).1 - LL + 1) (x i) = shk χ st m (nn χ m (x i) (z j)) (x i) := rfl
    rw [this, VIII11M.sh_sh' hM χ hst, ← this]; rfl
  have ha := hC.prop.sh _ (hx.1 i) l
  rw [hs, map_sum, VIII11M.K_inv χ hM hm2 hC.prop hD.prop h1 hG hK ha, VIII11M.sum_Wn hM χ hst hD.prop hz]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, hb]
  have h2 : VIII11M.lif χ st m (shk χ st m l (x i)).1 (z j) = shk χ st m l (VIII11M.lif χ st m (x i).1 (z j)) := by
    have := VIII11M.lif_sh hM χ hst (m := m) l 0 (x i).1 (z j)
    rwa [VIII11M.sh_zero'] at this
  rw [h2, VIII11M.K_sh hM χ hm hst hC.prop hD.prop hK l (hx.1 i) (VIII11M.lif_mem hM χ hD.prop _ (hz.1 j)), lif_k hM χ hst hm, VIII11M.sh_sh' hM χ hst]
  rw [show l + -nn χ m (x i) (z j) = l - nn χ m (x i) (z j) from rfl]
  unfold VIII11M.Km
  rw [Matrix.of_apply, lif_k hM χ hst hm]

include hM hst in
/-- **Section 11.3 for each linked pair, with no premise** -/
theorem s4m (hm2 : 2 ≤ m) : S4M cs χ st m := by
  intro C y f A D y' f' A' G K hA hA' h hG hK
  have h1 := VIII11M.lk_ml1 hM χ (by omega) hst hA hA' h
  exact ⟨ab4 hM χ hst hm2 hA.clu hA'.clu h1 hG hK, ud4 hM χ hst hm2 hA.clu hA'.clu h1 hG hK, fun x z hx hz => gkz hM χ hst hm2 hA.clu hA'.clu h1 hG hK hx hz⟩

end PfC3

section PfD
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst in
theorem sh1 (x : ℤ × B) : shk χ st 1 1 x = ((up χ st x).1 + 2, (up χ st x).2) := by
  unfold shk up
  refine Prod.ext (by dsimp only; push_cast; ring) ?_
  dsimp only; rw [ite_eq_right (by decide)]

include hM hst in
theorem rem1 : REM1 χ st := by
  have key : ∀ (x : ℤ × B) (y : B →₀ ℝ), VIII11M.cl χ st 1 (VIII11M.dn χ st x) (-y) = VIII11M.cl χ st 1 (x.1 + 2, x.2) y := fun x y => by
    have h := VIII11M.cl_sh hM χ hst (m := 1) 1 (VIII11M.dn χ st x) (-y)
    rw [sh1 hM χ hst, VIII11M.up_dn hM χ hst] at h
    rw [← h, sgv_odd (by decide), neg_neg]
  refine fun x y => ⟨?_, key x y, ?_, ?_, ?_⟩
  · -- the relation that `sh` generates has the orbits of `sh` as classes
    have stp : ∀ (q : (ℤ × B) × (B →₀ ℝ)), VIII11M.cl χ st 1 ((up χ st q.1).1 + 2, (up χ st q.1).2) (-q.2) = VIII11M.cl χ st 1 q.1 q.2 := fun q => by
      have h := VIII11M.cl_sh hM χ hst (m := 1) 1 q.1 q.2
      rwa [sh1 hM χ hst, sgv_odd (by decide)] at h
    ext q; constructor
    · rintro ⟨k, rfl⟩
      unfold cl1
      have f : ∀ (n : ℕ) (p : (ℤ × B) × (B →₀ ℝ)), Relation.EqvGen (fun p p' : (ℤ × B) × (B →₀ ℝ) => p' = (((up χ st p.1).1 + 2, (up χ st p.1).2), -p.2)) p
          (shk χ st 1 n p.1, sgv n p.2) := by
        intro n
        induction n with
        | zero => intro p; rw [Nat.cast_zero, VIII11M.sh_zero', sgv_even (by decide)]; exact Relation.EqvGen.refl _
        | succ n ih =>
          intro p
          refine Relation.EqvGen.trans _ _ _ (ih p) (Relation.EqvGen.rel _ _ ?_)
          dsimp only
          rw [← sh1 hM χ hst, VIII11M.sh_sh' hM χ hst, add_comm 1 (n : ℤ), Nat.cast_succ]
          refine Prod.ext rfl ?_
          dsimp only
          rcases Int.even_or_odd (n : ℤ) with h | h
          · rw [sgv_even h, sgv_odd (Int.not_even_iff_odd.2 h.add_one)]
          · rw [sgv_odd (Int.not_even_iff_odd.2 h), sgv_even h.add_one, neg_neg]
      rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
      · have := f n (x, y); rwa [Nat.cast_one, one_mul]
      · have h := f n (shk χ st 1 (-n) x, sgv (-n : ℤ) y)
        dsimp only at h
        rw [VIII11M.sh_sh' hM χ hst, add_neg_cancel, VIII11M.sh_zero'] at h
        have e : sgv (n : ℤ) (sgv (-n : ℤ) y) = y := by
          rw [VIII11M.sgv_neg']
          rcases Int.even_or_odd (n : ℤ) with h | h
          · rw [sgv_even h, sgv_even h]
          · rw [sgv_odd (Int.not_even_iff_odd.2 h), sgv_odd (Int.not_even_iff_odd.2 h), neg_neg]
        rw [e] at h
        rw [Nat.cast_one, one_mul]; exact h.symm
    · intro h
      have e : ∀ p p' : (ℤ × B) × (B →₀ ℝ), Relation.EqvGen (fun p p' : (ℤ × B) × (B →₀ ℝ) => p' = (((up χ st p.1).1 + 2, (up χ st p.1).2), -p.2)) p p' →
          VIII11M.cl χ st 1 p.1 p.2 = VIII11M.cl χ st 1 p'.1 p'.2 := by
        intro p p' h
        induction h with
        | rel p p' h => subst h; exact (stp p).symm
        | refl p => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
      rw [show VIII11M.cl χ st 1 x y = VIII11M.cl χ st 1 q.1 q.2 from e _ _ h]
      exact VIII11M.cl_self χ q.1 q.2
  · rw [VIII11M.Rm_cl hM χ hst, key]
  · exact VIII11M.S1_cl χ x y
  · rw [VIII11M.S2_cl hM χ hst]
    have h := key (up χ st (VIII11M.br (-x.1 - 2, x.2))) y
    have h2 := VIII11M.cl_sh hM χ hst (m := 1) (-1) (up χ st (VIII11M.br x)) (-y)
    rw [sgv_odd (by decide), neg_neg] at h2
    rw [← h2]
    congr 1
    have h3 := sh1 hM χ hst (VIII11M.dn χ st (-x.1, x.2))
    have h4 : shk χ st 1 (-1) (shk χ st 1 1 ((-x.1 - 2, x.2) : ℤ × B)) = (-x.1 - 2, x.2) := by rw [VIII11M.sh_sh' hM χ hst, neg_add_cancel, VIII11M.sh_zero']
    rw [← h4, sh1 hM χ hst]
    congr 1
    unfold up VIII11M.br
    exact Prod.ext (by dsimp only; ring) rfl

end PfD
end VIII11J

namespace VIII11J

open F1 F16 F74 FUSSPL

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedFintypeInType false

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

section Fin
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

theorem om_uniq (cs : CoxeterSystem M W) (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) : ω = om M := by
  funext i
  refine FANPLACE.om_ext cs hω fun j => ?_
  rw [hω i j, om_fw (cs := cs) i j]

theorem c_match (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 2 ≤ m) {st : B → B}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) : MATCH cs χ st m := by
  have hm1 : 1 ≤ m := by omega
  refine ⟨fun i j => ?_, lon_Fw hM χ, fun ω hω => ?_⟩
  · have h := om_fw (cs := cs) i j
    unfold om at h
    rw [map_smul, smul_eq_mul] at h
    exact h
  · obtain rfl := om_uniq cs χ hω
    refine ⟨om_half, fun x => ⟨by rw [dd_dv], by rw [ll_lv], Iff.rfl⟩, mcl_cl hM χ hst hm1, fun C g s hC => ?_, lkd_lkv χ, lkp_iff hM χ hst hm1, fun A A' => ?_⟩
    · rw [fct_fac]; exact VIII11M.fac_mem hM χ hm1 hst ((mcl_cl hM χ hst hm1 C).1 hC) g s
    · rw [tau_cone, cone_Cn]

end Fin

/-- the final theorem

Source. The fan paper, Theorem 6.1 and Corollary 8.3 (1), with Definition 5.4 (linked pairs), and the geometry paper, Theorem 2.14 with
Definition 2.9.

Hand proof. The theorem assembles five results for m >= 2. The map i -> i* with F_h alpha_i = -alpha_(i*) exists and is unique, because F_h is the longest
element and -w_0 permutes the simple roots. `T111` is the fan theorem and `C112` is the corollary on the orbit complexes; their proofs are in
their own comments. `MATCH` compares two ways to write the same objects: a family omega with 2<omega_i, alpha_j> = 2 delta_ij in one form is twice the dual basis in the
other, hence d_x, l_x, the places, the m-clusters, the facets, the relation "linked" and the cones tau(A, A') agree in the two. `S4M` says that the
gradings, the cut spaces, the maps Up and Dn, and the identity G(z) K(1/z) = 1 with det G(z) = det(G_ab) z^e hold for the two m-clusters of each linked
pair; a linked pair satisfies the hypothesis under which the general results on gradings were proved. `REM1` says that for m = 1 the maps R, S_1, S_2 on classes are
R [x; y] = [x^+; y], S_1 [(t,i); y] = [(-t,i); y], S_2 [(t,i); y] = [(-t-2,i); y]; it follows from [sh x; -y] = [x; y] with sh x = x[1]^+.

Fidelity. The definition of a linked pair is the printed one: lifts x, x' with 0 <= t_x' - t_x <= L - 1 and one g with v = [x; g l_x], v' = [x'; g l_x'], and
t_x' - t_x <= h or <d_x, l_x'> = 0. In the first form of `MATCH` the weights are normalised by the form of the library, and `MATCH` states the factor. The
differences for the theorem and the corollary are listed at `T111` and `C112`. -/
theorem unitProof_VIII11J : UNIT_VIII11J := by
  intro B W _ _ _ _ M cs hM χ m hm
  exact ⟨VIII11M.st_ex hM χ, fun st hst => ⟨c_match hM χ hm hst, t111 hM χ hst hm, c112 hM χ hst hm, s4m hM χ hst hm, rem1 hM χ hst⟩⟩

end VIII11J
