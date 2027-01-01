/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Ncfull

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MvPolynomial Module Matrix Topology Filter
open scoped RealInnerProductSpace

namespace VI9KAP

section K0part
/-- The Euclidean space `V = ℝ^n`. -/
abbrev EV (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The complex-linear extension of a real linear map of `V` to `V_ℂ = ℂ^n`. -/
noncomputable def cx {n : ℕ} (A : EV n →ₗ[ℝ] EV n) (x : Fin n → ℂ) : Fin n → ℂ := fun i =>
  (A (WithLp.toLp 2 fun j => (x j).re) i : ℂ) + Complex.I * (A (WithLp.toLp 2 fun j => (x j).im) i : ℂ)

/-- The action of an isometry of `V` on `V_ℂ`. -/
noncomputable def gx {n : ℕ} (g : EV n ≃ₗᵢ[ℝ] EV n) (x : Fin n → ℂ) : Fin n → ℂ :=
  cx (g.toLinearEquiv : EV n →ₗ[ℝ] EV n) x

/-- The gradient of a polynomial function at `x`. -/
noncomputable def grad {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : Fin n → ℂ := fun s => eval x (pderiv s f)

/-- The map `π = (p_1, …, p_n) : V_ℂ → ℂ^n`. -/
noncomputable def piMap {n : ℕ} (p : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : Fin n → ℂ := fun j => eval x (p j)

/-! auxiliary -/
section aux
variable {n : ℕ}
noncomputable def mtx (A : EV n →ₗ[ℝ] EV n) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix' ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap ∘ₗ A ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap)
theorem mtx_mulVec (A : EV n →ₗ[ℝ] EV n) (x : Fin n → ℝ) : mtx A *ᵥ x = (A (WithLp.toLp 2 x)).ofLp := by
  rw [mtx, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl
theorem mtx_ofLp (A : EV n →ₗ[ℝ] EV n) (x : EV n) : mtx A *ᵥ x.ofLp = (A x).ofLp := by rw [mtx_mulVec]
theorem mtx_iso (g : EV n ≃ₗᵢ[ℝ] EV n) : mtx (g.toLinearEquiv : EV n →ₗ[ℝ] EV n) = NCL.mat g := rfl
noncomputable def cm (A : EV n →ₗ[ℝ] EV n) : Matrix (Fin n) (Fin n) ℂ := (mtx A).map (algebraMap ℝ ℂ)
theorem cm_cr (A : EV n →ₗ[ℝ] EV n) (x : Fin n → ℝ) : cm A *ᵥ NCL.cr x = NCL.cr (mtx A *ᵥ x) := by
  funext i; simp [cm, NCL.cr, mulVec, dotProduct]
theorem cx_eq (A : EV n →ₗ[ℝ] EV n) (x : Fin n → ℂ) : cx A x = cm A *ᵥ x := by
  conv_rhs => rw [NCL.re_im x]
  rw [mulVec_add, mulVec_smul, cm_cr, cm_cr, mtx_mulVec, mtx_mulVec]
  funext i; rfl
theorem gx_eq (g : EV n ≃ₗᵢ[ℝ] EV n) (x : Fin n → ℂ) : gx g x = NCL.cmat g *ᵥ x := cx_eq _ x
theorem mtx_ext {A B : EV n →ₗ[ℝ] EV n} (h : mtx A = mtx B) : A = B :=
  LinearMap.ext fun x => WithLp.ofLp_injective 2 (by rw [← mtx_ofLp, ← mtx_ofLp, h])
theorem mtx_comp (A B : EV n →ₗ[ℝ] EV n) : mtx (A ∘ₗ B) = mtx A * mtx B :=
  NCL.mext fun x => by rw [← mulVec_mulVec, mtx_ofLp, mtx_ofLp, mtx_ofLp]; rfl
theorem mtx_id : mtx (LinearMap.id : EV n →ₗ[ℝ] EV n) = 1 := NCL.mext fun x => by rw [mtx_ofLp, one_mulVec]; rfl
theorem mtx_add (A B : EV n →ₗ[ℝ] EV n) : mtx (A + B) = mtx A + mtx B :=
  NCL.mext fun x => by rw [add_mulVec, mtx_ofLp, mtx_ofLp, mtx_ofLp]; rfl
theorem mtx_sum {ι : Type} (s : Finset ι) (A : ι → EV n →ₗ[ℝ] EV n) : mtx (∑ i ∈ s, A i) = ∑ i ∈ s, mtx (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact NCL.mext fun x => by rw [mtx_ofLp, zero_mulVec]; rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mtx_add, ih]
theorem cm_comp (A B : EV n →ₗ[ℝ] EV n) : cm (A ∘ₗ B) = cm A * cm B := by
  rw [cm, mtx_comp, Matrix.map_mul]; rfl
theorem cm_id : cm (LinearMap.id : EV n →ₗ[ℝ] EV n) = 1 := by rw [cm, mtx_id]; simp
theorem cm_add (A B : EV n →ₗ[ℝ] EV n) : cm (A + B) = cm A + cm B := by
  rw [cm, mtx_add]; ext i j; simp [cm]
theorem cm_sum {ι : Type} (s : Finset ι) (A : ι → EV n →ₗ[ℝ] EV n) : cm (∑ i ∈ s, A i) = ∑ i ∈ s, cm (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact by
              rw [cm, show mtx (0 : EV n →ₗ[ℝ] EV n) = 0 from NCL.mext fun x => by rw [mtx_ofLp, zero_mulVec]; rfl]; simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cm_add, ih]
theorem gx_mul (g h : EV n ≃ₗᵢ[ℝ] EV n) (x : Fin n → ℂ) : gx (g * h) x = gx g (gx h x) := by
  rw [gx, gx, gx, cx_eq, cx_eq, cx_eq, mulVec_mulVec, ← cm_comp]; rfl
theorem gx_one (x : Fin n → ℂ) : gx (1 : EV n ≃ₗᵢ[ℝ] EV n) x = x := by rw [gx, cx_eq, show ((1 : EV n ≃ₗᵢ[ℝ] EV n).toLinearEquiv : EV n →ₗ[ℝ] EV n) = LinearMap.id from rfl, cm_id, one_mulVec]
theorem gx_inv {g : EV n ≃ₗᵢ[ℝ] EV n} {x : Fin n → ℂ} (h : gx g x = x) : gx g⁻¹ x = x := by
  conv_lhs => rw [← h]
  rw [← gx_mul, inv_mul_cancel, gx_one]
end aux

/-! ### The invariants of `W` and the pencil -/
variable {r : ℕ}

/-- basic invariants `p_1, …, p_n` of `W` (`n = r + 1`), homogeneous of the degrees `d_1 ≤ … ≤ d_n`, with `p_1 = (x,x)/2`. -/
structure IsBasic (W : Subgroup (EV (r + 1) ≃ₗᵢ[ℝ] EV (r + 1))) (p : Fin (r + 1) → MvPolynomial (Fin (r + 1)) ℂ)
    (d : Fin (r + 1) → ℕ) : Prop where
  hom : ∀ j, (p j).IsHomogeneous (d j)
  pos : ∀ j, 0 < d j
  inv : ∀ g ∈ W, ∀ x j, eval (gx g x) (p j) = eval x (p j)
  alg : AlgebraicIndependent ℂ p
  gen : ∀ f : MvPolynomial (Fin (r + 1)) ℂ, (∀ g ∈ W, ∀ x, eval (gx g x) f = eval x f) →
    ∃ q : MvPolynomial (Fin (r + 1)) ℂ, f = aeval p q
  mono : Monotone d
  quad : ∀ x, eval x (p 0) = (x ⬝ᵥ x) / 2

/-- `B` is the symmetric matrix of polynomials on `ℂ^n` with `B_ij ∘ π = (grad p_i, grad p_j)`. -/
def IsGram (p : Fin (r + 1) → MvPolynomial (Fin (r + 1)) ℂ) (B : Matrix (Fin (r + 1)) (Fin (r + 1)) (MvPolynomial (Fin (r + 1)) ℂ)) : Prop :=
  ∀ i j x, eval (piMap p x) (B i j) = grad (p i) x ⬝ᵥ grad (p j) x

/-- `ε = (0, …, 0, 1)`. -/
def eps : Fin (r + 1) → ℂ := Pi.single (Fin.last r) 1

/-- The covector `dp_1` (a row `a` stands for the covector `∑ a_j dp_j`). -/
def dp1 : Fin (r + 1) → ℂ := Pi.single 0 1

variable (B : Matrix (Fin (r + 1)) (Fin (r + 1)) (MvPolynomial (Fin (r + 1)) ℂ))

noncomputable def Bat (s : Fin (r + 1) → ℂ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := Matrix.of fun i j => eval s (B i j)

/-- `η(s) = (∂B/∂p_n)(s)`. -/
noncomputable def etaAt (s : Fin (r + 1) → ℂ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  Matrix.of fun i j => eval s (pderiv (Fin.last r) (B i j))

/-- `U(s) = η(s)⁻¹ B(s)`, an operator on covectors. -/
noncomputable def Uat (s : Fin (r + 1) → ℂ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := (etaAt B s)⁻¹ * Bat B s

/-- `z` is a root of `s`: an eigenvalue of `U(s)`. -/
def IsRoot (s : Fin (r + 1) → ℂ) (z : ℂ) : Prop := ∃ a, a ≠ 0 ∧ Uat B s *ᵥ a = z • a

/-- `K`: the kernel of `U(s) - z`. -/
noncomputable def Kat (s : Fin (r + 1) → ℂ) (z : ℂ) : Submodule ℂ (Fin (r + 1) → ℂ) := LinearMap.ker (Uat B s - z • 1).mulVecLin

/-- `κ` is the component of `dp_1` in the kernel `K` of `U(s) - z`, along the sum of the kernels for the other roots. -/
def IsComponent (s : Fin (r + 1) → ℂ) (z : ℂ) (κ : Fin (r + 1) → ℂ) : Prop :=
  κ ∈ Kat B s z ∧ dp1 - κ ∈ ⨆ w, ⨆ (_ : w ≠ z), Kat B s w

/-! ### Local invariants -/

variable {n : ℕ}

/-- `W_y`: the stabiliser of `y ∈ V_ℂ` in `W`. -/
def stab (W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) (y : Fin n → ℂ) : Subgroup (EV n ≃ₗᵢ[ℝ] EV n) where
  carrier := {g | g ∈ W ∧ gx g y = y}
  one_mem' := ⟨W.one_mem, gx_one y⟩
  mul_mem' := fun {a b} ha hb => ⟨W.mul_mem ha.1 hb.1, by rw [gx_mul, hb.2, ha.2]⟩
  inv_mem' := fun {a} ha => ⟨W.inv_mem ha.1, gx_inv ha.2⟩

/-- The space of the vectors of `V` that a group `G` of isometries fixes. -/
def fixedSpace (G : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) : Submodule ℝ (EV n) where
  carrier := {x | ∀ g ∈ G, g x = x}
  zero_mem' := fun g _ => map_zero g
  add_mem' := fun {a b} ha hb g hg => by rw [map_add, ha g hg, hb g hg]
  smul_mem' := fun t a ha g hg => by rw [map_smul, ha g hg]

/-- `V` is the orthogonal sum of the space fixed by `G` and of the irreducible parts `V_1, …, V_k` of `G`. -/
structure IsDecomp (G : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) {k : ℕ} (V : Fin k → Submodule ℝ (EV n)) : Prop where
  stable : ∀ a, ∀ g ∈ G, ∀ x ∈ V a, g x ∈ V a
  ne_bot : ∀ a, V a ≠ ⊥
  irr : ∀ a, ∀ E : Submodule ℝ (EV n), E ≤ V a → (∀ g ∈ G, ∀ x ∈ E, g x ∈ E) → E = ⊥ ∨ E = V a
  orth : ∀ a b, a ≠ b → V a ⟂ V b
  orthFix : ∀ a, V a ⟂ fixedSpace G
  sum : fixedSpace G ⊔ ⨆ a, V a = ⊤

/-- `W_α`: the elements of `G` that fix every vector orthogonal to `V_α`. -/
def factor (G : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) (V : Submodule ℝ (EV n)) : Subgroup (EV n ≃ₗᵢ[ℝ] EV n) where
  carrier := {g | g ∈ G ∧ ∀ x ∈ Vᗮ, g x = x}
  one_mem' := ⟨G.one_mem, fun _ _ => rfl⟩
  mul_mem' := fun {a b} ha hb => ⟨G.mul_mem ha.1 hb.1, fun x hx => by
    change a (b x) = x; rw [hb.2 x hx, ha.2 x hx]⟩
  inv_mem' := fun {a} ha => ⟨G.inv_mem ha.1, fun x hx => by
    have h : a x = x := ha.2 x hx
    have h1 : a⁻¹ (a x) = x := by change (a⁻¹ * a) x = x; rw [inv_mul_cancel]; rfl
    rwa [h] at h1⟩

/-- The component in (the complexification of) the subspace `V_α` of a vector of `V_ℂ`. -/
noncomputable def comp (V : Submodule ℝ (EV n)) (x : Fin n → ℂ) : Fin n → ℂ := cx (V.starProjection : EV n →ₗ[ℝ] EV n) x

/-- `f_1, …, f_(m+1)` are basic invariants of `W_α` on `V_α`, of the degrees `2 = d_1 < d_2 ≤ … ≤ d_(m+1)`, with
`f_1 = (x_α, x_α)/2`. A polynomial on `V_α` is a polynomial on `V` that depends on the component `x_α` only. -/
structure IsLocalBasic (G : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) (V : Submodule ℝ (EV n)) {m : ℕ}
    (f : Fin (m + 1) → MvPolynomial (Fin n) ℂ) (d : Fin (m + 1) → ℕ) : Prop where
  dim : finrank ℝ V = m + 1
  onV : ∀ l x, eval (comp V x) (f l) = eval x (f l)
  hom : ∀ l, (f l).IsHomogeneous (d l)
  inv : ∀ g ∈ factor G V, ∀ x l, eval (gx g x) (f l) = eval x (f l)
  alg : AlgebraicIndependent ℂ f
  gen : ∀ q : MvPolynomial (Fin n) ℂ, (∀ x, eval (comp V x) q = eval x q) →
    (∀ g ∈ factor G V, ∀ x, eval (gx g x) q = eval x q) → ∃ t : MvPolynomial (Fin (m + 1)) ℂ, q = aeval f t
  quad : ∀ x, eval x (f 0) = (comp V x ⬝ᵥ comp V x) / 2
  two : d 0 = 2
  lt : ∀ l, l ≠ 0 → 2 < d l
  mono : Monotone d

/-- `F` is the local function on `ℂ^n` near `π(y)` that the function `x ↦ f(x - y)` near `y` defines:
`F` is analytic at `π(y)` and `F(π(x)) = f(x - y)` for `x` near `y`. -/
structure IsDescent (p : Fin n → MvPolynomial (Fin n) ℂ) (y : Fin n → ℂ) (f : MvPolynomial (Fin n) ℂ)
    (F : (Fin n → ℂ) → ℂ) : Prop where
  an : AnalyticAt ℂ F (piMap p y)
  eq : ∀ᶠ x in 𝓝 y, F (piMap p x) = eval (x - y) f

/-- The covector `dF` at `q`. -/
noncomputable def dAt (F : (Fin n → ℂ) → ℂ) (q : Fin n → ℂ) : Fin n → ℂ := fun j => fderiv ℂ F q (Pi.single j 1)

/-- Local invariants at `y`: the irreducible parts `V_α` of `W_y`, basic invariants `f_(α,l)` of `W_α` on `V_α` with the degrees
`d_(α,l)`, and the local functions on `ℂ^n` near `π(y)` that they define. -/
structure IsLocalSystem (W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) (p : Fin n → MvPolynomial (Fin n) ℂ) (y : Fin n → ℂ) {k : ℕ}
    (V : Fin k → Submodule ℝ (EV n)) {m : Fin k → ℕ} (f : ∀ a, Fin (m a + 1) → MvPolynomial (Fin n) ℂ)
    (d : ∀ a, Fin (m a + 1) → ℕ) (F : ∀ a, Fin (m a + 1) → (Fin n → ℂ) → ℂ) : Prop where
  dec : IsDecomp (stab W y) V
  basic : ∀ a, IsLocalBasic (stab W y) (V a) (f a) (d a)
  desc : ∀ a l, IsDescent p y (f a l) (F a l)
end K0part

section K1part
variable {r : ℕ} {W : Subgroup (EV (r + 1) ≃ₗᵢ[ℝ] EV (r + 1))} {p : Fin (r + 1) → MvPolynomial (Fin (r + 1)) ℂ} {d : Fin (r + 1) → ℕ}
  {B : Matrix (Fin (r + 1)) (Fin (r + 1)) (MvPolynomial (Fin (r + 1)) ℂ)}

theorem IsBasic.toNCL (h : IsBasic W p d) : NCL.BasicInv W p d :=
  ⟨h.hom, h.pos, fun g hg x j => by rw [← gx_eq]; exact h.inv g hg x j, h.alg, fun f hf => h.gen f fun g hg x => by rw [gx_eq]; exact hf g hg x⟩

theorem last_eq {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (h : IsBasic W p d) :
    d (Fin.last r) = orderOf c ∧ ∀ j, j ≠ Fin.last r → d j < orderOf c := by
  obtain ⟨⟨last, l1, l2⟩, -⟩ := NCL.coxeterThm (r + 1) W c p d hW hc h.toNCL
  have : last = Fin.last r := by
    by_contra hne
    have h1 := l2 (Fin.last r) (Ne.symm hne)
    have h2 := h.mono (Fin.le_last last)
    omega
  subst this; exact ⟨l1, l2⟩

theorem exists_dat {c : W} [Fintype W] (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (h : IsBasic W p d) :
    ∃ D : NCL.Dat (Fin (r + 1)) W, D.ρ = NCL.matH W ∧ D.p = p ∧ D.one = 0 ∧ D.last = Fin.last r ∧ D.h = orderOf c := by
  have hp := h.toNCL
  obtain ⟨l1, l2⟩ := last_eq hW hc h
  obtain ⟨-, hs, v, v1, v2, v3⟩ := NCL.coxeterThm (r + 1) W c p d hW hc hp
  refine ⟨{ ρ := NCL.matH W, orth := fun w => ?_, inj := fun g g' h => ?_, p := p, d := d, one := 0, last := Fin.last r, h := orderOf c, hom := hp.hom,
            inv := fun w x j => hp.inv w.1 w.2 x j, gen := fun f hf => hp.gen f fun g hg x => hf ⟨g, hg⟩ x, p_one := h.quad, d_ge := NCL.d_ge_two hc hp, d_last := l1, d_lt := l2,
            d_sum := by simpa using hs, c := c, v := v, cv := v1, v_reg := fun w hw => Subtype.ext (v2 w.1 w.2 hw), c_mult := v3, c_fix := NCL.cox_fixC hc, c_ord := rfl,
            stab := fun y g hg => ?_ }, rfl, rfl, rfl, rfl, rfl⟩
  · refine NCL.mext fun x => ?_
    refine dotProduct_eq _ _ fun y => ?_
    rw [← mulVec_mulVec, one_mulVec, mulVec_transpose, ← dotProduct_mulVec]
    change NCL.mat w.1 *ᵥ x.ofLp ⬝ᵥ NCL.mat w.1 *ᵥ y = _
    rw [show y = (WithLp.toLp 2 y).ofLp from rfl, NCL.mat_ofLp, NCL.mat_ofLp, ← NCL.inner_dot, ← NCL.inner_dot, LinearIsometryEquiv.inner_map_map]
  · refine Subtype.ext (LinearIsometryEquiv.ext fun x => WithLp.ofLp_injective 2 ?_)
    rw [← NCL.mat_ofLp, ← NCL.mat_ofLp]; exact congrArg (· *ᵥ x.ofLp) h
  · have h4 := NCL.steinbergW hW hc y g.1 g.2 hg
    have h5 : ∀ s, s ∈ Subgroup.closure {s | s ∈ W ∧ NCCount.IsRefl s ∧ NCL.cmat s *ᵥ y = y} → ∃ hs : s ∈ W, (⟨s, hs⟩ : W) ∈ Subgroup.closure {s : W | (NCL.matH W s).map (algebraMap ℝ ℂ) *ᵥ y = y ∧
        ∃ α : Fin (r + 1) → ℝ, α ≠ 0 ∧ ∀ x, NCL.matH W s *ᵥ x = x - (2 * (α ⬝ᵥ x) / (α ⬝ᵥ α)) • α} := by
      intro s hs
      induction hs using Subgroup.closure_induction with
      | mem s hs => exact ⟨hs.1, Subgroup.subset_closure ⟨hs.2.2, NCL.isRefl_mat.mp hs.2.1⟩⟩
      | one => exact ⟨W.one_mem, Subgroup.one_mem _⟩
      | mul a b _ _ ha hb => obtain ⟨a1, a2⟩ := ha; obtain ⟨b1, b2⟩ := hb; exact ⟨W.mul_mem a1 b1, Subgroup.mul_mem _ a2 b2⟩
      | inv a _ ha => obtain ⟨a1, a2⟩ := ha; exact ⟨W.inv_mem a1, Subgroup.inv_mem _ a2⟩
    exact (h5 g.1 h4).2

section bridge
variable [Fintype W] (D : NCL.Dat (Fin (r + 1)) W)
theorem act_eq (hρ : D.ρ = NCL.matH W) (w : W) (x : Fin (r + 1) → ℂ) : D.act w x = gx w.1 x := by
  rw [NCL.Dat.act_apply, NCL.Dat.R, hρ, gx_eq]; rfl
theorem P_eq (hp : D.p = p) (x : Fin (r + 1) → ℂ) : D.P x = piMap p x := by subst hp; rfl
theorem Bp_eq (hp : D.p = p) (hB : IsGram p B) (i j : Fin (r + 1)) : D.Bp i j = B i j := by
  subst hp
  refine MvPolynomial.funext fun z => ?_
  obtain ⟨x, rfl⟩ := D.P_surj z
  have h1 := congrFun (congrFun (D.B_P x) i) j
  rw [Matrix.mul_apply] at h1
  exact h1.trans (hB i j x).symm
theorem Bat_eq (hp : D.p = p) (hB : IsGram p B) (s : Fin (r + 1) → ℂ) : Bat B s = D.B s := by
  ext i j; change eval s (B i j) = eval s (D.Bp i j); rw [Bp_eq D hp hB]
theorem eta_eq (hp : D.p = p) (hl : D.last = Fin.last r) (hB : IsGram p B) (s : Fin (r + 1) → ℂ) : etaAt B s = D.eta s := by
  ext i j; rw [← D.grad_last, Bp_eq D hp hB, hl]; rfl
theorem K_eq (hp : D.p = p) (hl : D.last = Fin.last r) (hB : IsGram p B) (s : Fin (r + 1) → ℂ) (z : ℂ) : Kat B s z = D.K s z := by
  ext a
  rw [NCL.Dat.mem_K, Kat, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, Uat, Bat_eq D hp hB, eta_eq D hp hl hB]; rfl
theorem exists_gram (hp : D.p = p) : ∃ B, IsGram p B := by
  subst hp
  refine ⟨Matrix.of D.Bp, fun i j x => ?_⟩
  have h1 := congrFun (congrFun (D.B_P x) i) j
  rw [Matrix.mul_apply] at h1
  exact h1

theorem component (hp : D.p = p) (hl : D.last = Fin.last r) (hB : IsGram p B) (s : Fin (r + 1) → ℂ) (z : ℂ) : ∃! κ, IsComponent B s z κ := by
  have hK : ∀ w, Kat B s w = D.K s w := K_eq D hp hl hB s
  simp only [IsComponent, hK]
  have h1 : (dp1 : Fin (r + 1) → ℂ) ∈ D.K s z ⊔ ⨆ w, ⨆ (_ : w ≠ z), D.K s w := by
    have : (⨆ w, D.K s w) ≤ D.K s z ⊔ ⨆ w, ⨆ (_ : w ≠ z), D.K s w := iSup_le fun w => by
      by_cases h : w = z
      · subst h; exact le_sup_left
      · exact le_sup_of_le_right (le_iSup₂_of_le w h le_rfl)
    rw [D.diagonalizable s] at this; exact this trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
  refine ⟨a, ⟨ha, by rwa [← hab, add_sub_cancel_left]⟩, fun a' ⟨h2, h3⟩ => ?_⟩
  have h4 := (D.K_indep s) z
  rw [Submodule.disjoint_def] at h4
  have h5 := h4 (a - a') (Submodule.sub_mem _ ha h2) (by
    have : a - a' = (dp1 - a') - b := by rw [← hab]; abel
    rw [this]; exact Submodule.sub_mem _ h3 hb)
  exact (sub_eq_zero.mp h5).symm

theorem kap_pair (h1 : D.one = 0) {s : Fin (r + 1) → ℂ} {z : ℂ} {κ : Fin (r + 1) → ℂ}
    (h3 : dp1 - κ ∈ ⨆ w, ⨆ (_ : w ≠ z), D.K s w) {b : Fin (r + 1) → ℂ} (hb : b ∈ D.K s z) : κ ⬝ᵥ (D.eta s *ᵥ b) = D.h * b D.last := by
  have h4 : ∀ a ∈ ⨆ w, ⨆ (_ : w ≠ z), D.K s w, a ⬝ᵥ (D.eta s *ᵥ b) = 0 := by
    let N : Submodule ℂ (Fin (r + 1) → ℂ) := LinearMap.ker ((dotProductBilin ℂ ℂ).flip (D.eta s *ᵥ b))
    have : (⨆ w, ⨆ (_ : w ≠ z), D.K s w) ≤ N := iSup₂_le fun w hw a ha => by
      change a ⬝ᵥ (D.eta s *ᵥ b) = 0; exact D.K_orth hw ha hb
    exact fun a ha => this ha
  have h5 := h4 _ h3
  rw [sub_dotProduct, sub_eq_zero] at h5
  rw [← h5, ← D.eta_one s b, NCL.Dat.e1, h1]; rfl
end bridge
end K1part

section K2part
theorem O_line {n k : ℕ} {v : MvPolynomial (Fin n) ℂ} (hv : v ∈ NCL.O (Fin n) k) (b : Fin n → ℂ) :
    ∃ w : Polynomial ℂ, ∀ t : ℂ, eval (t • b) v = t ^ k * w.eval t := by
  let φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Polynomial ℂ := aeval fun i => Polynomial.C ((0 : Fin n → ℂ) i) + Polynomial.X * Polynomial.C (b i)
  have h1 : φ v ∈ (Ideal.span {(Polynomial.X : Polynomial ℂ)}) ^ k := by
    have h2 := Ideal.mem_map_of_mem φ.toRingHom hv
    rw [NCL.O, Ideal.map_pow] at h2
    refine Ideal.pow_right_mono ?_ k h2
    rw [MvPolynomial.idealOfVars, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    refine Ideal.mem_span_singleton.mpr ⟨Polynomial.C (b i), ?_⟩
    change φ (X i) = _
    simp [φ]
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h1
  obtain ⟨w, hw⟩ := h1
  refine ⟨w, fun t => ?_⟩
  have h3 := NCL.lin1_eval (0 : Fin n → ℂ) b v t
  rw [zero_add] at h3
  rw [← h3, show NCL.lin1 0 b v = φ v from rfl, hw]; simp

variable {r : ℕ} {W : Subgroup (EV (r + 1) ≃ₗᵢ[ℝ] EV (r + 1))} {p : Fin (r + 1) → MvPolynomial (Fin (r + 1)) ℂ} {d : Fin (r + 1) → ℕ}

theorem fderiv_apply_sum {n : ℕ} (L : (Fin n → ℂ) →L[ℂ] ℂ) (v : Fin n → ℂ) : L v = ∑ j, v j * L (Pi.single j 1) := by
  conv_lhs => rw [show v = ∑ j, v j • (Pi.single j (1 : ℂ) : Fin n → ℂ) from by funext i; simp [Finset.sum_apply, Pi.single_apply]]
  rw [map_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]

theorem dAt_eq_lin [Fintype W] (D : NCL.Dat (Fin (r + 1)) W) (hp : D.p = p) {y : Fin (r + 1) → ℂ} {f : MvPolynomial (Fin (r + 1)) ℂ}
    (hf : D.Inv y f) {F : (Fin (r + 1) → ℂ) → ℂ} (hF : IsDescent p y f F) : dAt F (piMap p y) = D.lin y f := by
  classical
  subst hp
  set b := D.v - y with hb
  set e := NCL.lin1 y b D.detJ with he
  have hee : ∀ t, e.eval t = (D.J (y + t • b)).det := fun t => by rw [he, NCL.lin1_eval, D.eval_detJ]
  have he0 : e ≠ 0 := fun h0 => by
    have := hee 1
    rw [h0, one_smul, hb, add_sub_cancel, Polynomial.eval_zero] at this
    exact D.det_J_ne_zero D.v D.v_reg this.symm
  obtain ⟨u, hu1, hu2⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd e he0 0
  set m := e.rootMultiplicity 0
  have hu0 : u.eval 0 ≠ 0 := fun h => hu2 (Polynomial.dvd_iff_isRoot.mpr h)
  have hem : ∀ t, e.eval t = t ^ m * u.eval t := fun t => by conv_lhs => rw [hu1]
                                                             simp
  obtain ⟨φ, hφ⟩ := D.loc1 y (max (D.NN y) (m + 2)) f hf
  have hlin : D.lin y f = NCL.Dat.grad φ (D.P y) := NCL.Dat.lin_eq (NCL.O_mono (le_max_left _ _) hφ)
  set G := NCL.tr y (aeval D.p φ) - f with hG
  have hGO : G ∈ NCL.O (Fin (r + 1)) (m + 1 + 1) := NCL.O_mono (le_max_right _ _) hφ
  let k : (Fin (r + 1) → ℂ) → Fin (r + 1) → ℂ := fun x j => fderiv ℂ F (D.P (y + x)) (Pi.single j 1) - eval (D.P (y + x)) (pderiv j φ)
  have hPc : Continuous fun x : Fin (r + 1) → ℂ => D.P (y + x) := by
    refine continuous_pi fun j => ?_
    exact (MvPolynomial.continuous_eval (D.p j)).comp (continuous_const.add continuous_id)
  have hP0 : D.P (y + 0) = piMap D.p y := by rw [add_zero]; rfl
  have hFan : ∀ᶠ x in 𝓝 (0 : Fin (r + 1) → ℂ), AnalyticAt ℂ F (D.P (y + x)) := by
    have h1 := hF.an.eventually_analyticAt
    rw [← hP0] at h1
    exact hPc.continuousAt.eventually h1
  have hFe : ∀ᶠ x in 𝓝 (0 : Fin (r + 1) → ℂ), F (D.P (y + x)) = eval x f := by
    have h1 := hF.eq
    have h2 : Tendsto (fun x : Fin (r + 1) → ℂ => y + x) (𝓝 0) (𝓝 y) := by
      have : Continuous fun x : Fin (r + 1) → ℂ => y + x := continuous_const.add continuous_id
      simpa using this.tendsto 0
    refine (h2.eventually h1).mono fun x hx => ?_
    rw [add_sub_cancel_left] at hx; exact hx
  -- the gradient equation
  have hgrad : ∀ᶠ x in 𝓝 (0 : Fin (r + 1) → ℂ), (D.J (y + x))ᵀ *ᵥ k x = -NCL.Dat.grad G x := by
    filter_upwards [hFan, hFe.eventually_nhds] with x h1 h2
    funext s
    have h3 : HasFDerivAt (fun x' : Fin (r + 1) → ℂ => F (D.P (y + x'))) (fderiv ℂ F (D.P (y + x)) ∘L
        ContinuousLinearMap.pi fun j => ∑ i, eval (y + x) (pderiv i (D.p j)) • ContinuousLinearMap.proj i) x := by
      refine HasFDerivAt.comp x h1.differentiableAt.hasFDerivAt ?_
      refine hasFDerivAt_pi.mpr fun j => ?_
      have h4 := (NCL.hasStrictFDerivAt_eval (D.p j) (y + x)).hasFDerivAt
      have h5 : HasFDerivAt (fun x' : Fin (r + 1) → ℂ => y + x') (ContinuousLinearMap.id ℂ _) x := (hasFDerivAt_id x).const_add y
      exact (h4.comp x h5).congr_fderiv (ContinuousLinearMap.comp_id _)
    have h5 : HasFDerivAt (fun x' : Fin (r + 1) → ℂ => F (D.P (y + x'))) (∑ i, eval x (pderiv i f) • ContinuousLinearMap.proj i) x :=
      (NCL.hasStrictFDerivAt_eval f x).hasFDerivAt.congr_of_eventuallyEq h2
    have h6 := congrArg (fun L : (Fin (r + 1) → ℂ) →L[ℂ] ℂ => L (Pi.single s 1)) (h3.unique h5)
    have h7 : ∑ j, D.J (y + x) j s * fderiv ℂ F (D.P (y + x)) (Pi.single j 1) = eval x (pderiv s f) := by
      have e1 : (∑ i, eval x (pderiv i f) • (ContinuousLinearMap.proj i : (Fin (r + 1) → ℂ) →L[ℂ] ℂ)) (Pi.single s 1) = eval x (pderiv s f) := by
        simp [_root_.sum_apply, Pi.single_apply]
      rw [← e1, ← h6, ContinuousLinearMap.comp_apply, fderiv_apply_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      simp [_root_.sum_apply, Pi.single_apply, NCL.Dat.J]
    have h8 := congrFun (D.grad_comp φ (y + x)) s
    have h9 : NCL.Dat.grad G x s = NCL.Dat.grad (aeval D.p φ) (y + x) s - eval x (pderiv s f) := by
      rw [hG, NCL.Dat.grad_sub', Pi.sub_apply, NCL.Dat.grad_tr, add_comm x y]; rfl
    rw [Pi.neg_apply, h9, h8, ← h7]
    simp only [mulVec, dotProduct, transpose_apply, k, mul_sub, Finset.sum_sub_distrib, NCL.Dat.grad]; ring
  -- Cramer
  let A : Matrix (Fin (r + 1)) (Fin (r + 1)) (MvPolynomial (Fin (r + 1)) ℂ) := Matrix.of fun j s => NCL.tr y (pderiv s (D.p j))
  have hA : ∀ x, (eval x).mapMatrix A = D.J (y + x) := fun x => by
    ext i j; simp only [RingHom.mapMatrix_apply, map_apply, A, of_apply, NCL.eval_tr, add_comm x y]; rfl
  let v : Fin (r + 1) → MvPolynomial (Fin (r + 1)) ℂ := fun j => ∑ s, A.adjugate s j * -pderiv s G
  have hvO : ∀ j, v j ∈ NCL.O (Fin (r + 1)) (m + 1) := fun j => Ideal.sum_mem _ fun s _ =>
    Ideal.mul_mem_left _ _ ((Ideal.neg_mem_iff _).mpr (NCL.pderiv_mem_O G (m + 1) hGO s))
  have hcr : ∀ᶠ x in 𝓝 (0 : Fin (r + 1) → ℂ), ∀ j, (D.J (y + x)).det * k x j = eval x (v j) := by
    filter_upwards [hgrad] with x hx j
    have h1 := congrArg (fun w => ((D.J (y + x))ᵀ.adjugate *ᵥ w) j) hx
    simp only [mulVec_mulVec, adjugate_mul, det_transpose, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul] at h1
    rw [h1, map_sum, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, map_neg, ← adjugate_transpose, transpose_apply, ← hA, ← RingHom.map_adjugate]; rfl
  funext j
  have hk0 : k 0 j = 0 := by
    obtain ⟨w, hw⟩ := O_line (hvO j) b
    have hline : Tendsto (fun t : ℂ => t • b) (𝓝[≠] 0) (𝓝 0) := by
      have : Continuous fun t : ℂ => t • b := by fun_prop
      have h2 := this.tendsto 0
      rw [zero_smul] at h2; exact h2.mono_left nhdsWithin_le_nhds
    have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), u.eval t * k (t • b) j = t * w.eval t := by
      filter_upwards [hline.eventually hcr, self_mem_nhdsWithin] with t ht ht0
      have h2 := ht j
      rw [← hee, hem, hw] at h2
      have h3 : t ^ m ≠ 0 := pow_ne_zero _ ht0
      exact mul_left_cancel₀ h3 (by rw [← mul_assoc, h2]; ring)
    have hkc : ContinuousAt (fun x => k x j) 0 := by
      refine ContinuousAt.sub ?_ ?_
      · have h2 : ContinuousAt (fderiv ℂ F) (D.P (y + 0)) := by rw [hP0]; exact hF.an.fderiv.continuousAt
        have h3 : ContinuousAt (fun x => fderiv ℂ F (D.P (y + x))) 0 := ContinuousAt.comp (f := fun x => D.P (y + x)) h2 hPc.continuousAt
        exact h3.clm_apply continuousAt_const
      · exact ((MvPolynomial.continuous_eval (pderiv j φ)).comp hPc).continuousAt
    have h4 : Tendsto (fun t : ℂ => u.eval t * k (t • b) j) (𝓝[≠] 0) (𝓝 (u.eval 0 * k 0 j)) :=
      (u.continuous.continuousAt.mono_left nhdsWithin_le_nhds).mul (hkc.tendsto.comp hline)
    have h5 : Tendsto (fun t : ℂ => t * w.eval t) (𝓝[≠] 0) (𝓝 (0 * w.eval 0)) :=
      ((continuous_id.mul w.continuous).tendsto 0).mono_left nhdsWithin_le_nhds
    have h6 := tendsto_nhds_unique (h4.congr' h1) h5
    rw [zero_mul] at h6
    exact (mul_eq_zero.mp h6).resolve_left hu0
  have h7 : fderiv ℂ F (D.P (y + 0)) (Pi.single j 1) = eval (D.P (y + 0)) (pderiv j φ) := sub_eq_zero.mp hk0
  rw [hlin]
  rw [add_zero] at h7
  exact h7
end K2part

section K3part
section proj
variable {n : ℕ}
/-- the matrix of the orthogonal projection on `V`, over `ℂ` -/
noncomputable def qm (V : Submodule ℝ (EV n)) : Matrix (Fin n) (Fin n) ℂ := cm (V.starProjection : EV n →ₗ[ℝ] EV n)
theorem comp_eq (V : Submodule ℝ (EV n)) (x : Fin n → ℂ) : comp V x = qm V *ᵥ x := cx_eq _ x

theorem qm_idem (V : Submodule ℝ (EV n)) : qm V * qm V = qm V := by
  rw [qm, ← cm_comp]; congr 1
  ext1 x; exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem V x)
theorem qm_orth {V V' : Submodule ℝ (EV n)} (h : V ⟂ V') : qm V * qm V' = 0 := by
  rw [qm, qm, ← cm_comp, show ((V.starProjection : EV n →ₗ[ℝ] EV n) ∘ₗ (V'.starProjection : EV n →ₗ[ℝ] EV n)) = 0 from ?_]
  · rw [cm, show mtx (0 : EV n →ₗ[ℝ] EV n) = 0 from NCL.mext fun x => by rw [mtx_ofLp, zero_mulVec]; rfl]; simp
  · ext1 x
    refine (Submodule.starProjection_apply_eq_zero_iff V).mpr ?_
    exact h.symm (Submodule.starProjection_apply_mem V' x)
theorem qm_symm (V : Submodule ℝ (EV n)) : (qm V)ᵀ = qm V := by
  have h1 : (mtx (V.starProjection : EV n →ₗ[ℝ] EV n))ᵀ = mtx (V.starProjection : EV n →ₗ[ℝ] EV n) := by
    refine NCL.mext fun x => ?_
    refine dotProduct_eq _ _ fun y => ?_
    rw [mulVec_transpose, ← dotProduct_mulVec, show y = (WithLp.toLp 2 y).ofLp from rfl, mtx_ofLp, mtx_ofLp, ← NCL.inner_dot, ← NCL.inner_dot]
    exact (Submodule.inner_starProjection_left_eq_right V x _).symm
  rw [qm, cm, ← transpose_map, h1]
theorem qm_comm {V : Submodule ℝ (EV n)} {g : EV n ≃ₗᵢ[ℝ] EV n} (h1 : ∀ x ∈ V, g x ∈ V) (h2 : ∀ x ∈ V, g⁻¹ x ∈ V) : qm V * NCL.cmat g = NCL.cmat g * qm V := by
  change qm V * cm (g.toLinearEquiv : EV n →ₗ[ℝ] EV n) = cm (g.toLinearEquiv : EV n →ₗ[ℝ] EV n) * qm V
  rw [qm, ← cm_comp, ← cm_comp]; congr 1
  ext1 x
  change V.starProjection (g x) = g (V.starProjection x)
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (h1 _ (Submodule.starProjection_apply_mem V x)) fun w hw => ?_)
  rw [← map_sub]
  have h3 : ⟪g (x - V.starProjection x), w⟫ = ⟪x - V.starProjection x, g⁻¹ w⟫ := by
    have h4 : g (g⁻¹ w) = w := by change (g * g⁻¹) w = w; rw [mul_inv_cancel]; rfl
    conv_lhs => rw [← h4]
    exact LinearIsometryEquiv.inner_map_map g _ _
  rw [h3]
  exact Submodule.starProjection_inner_eq_zero x _ (h2 w hw)
theorem qm_trace (V : Submodule ℝ (EV n)) : (qm V).trace = (finrank ℝ V : ℂ) := by
  have h1 : LinearMap.IsProj V (V.starProjection : EV n →ₗ[ℝ] EV n) :=
    ⟨fun x => Submodule.starProjection_apply_mem V x, fun x hx => Submodule.starProjection_eq_self_iff.mpr hx⟩
  have h2 := h1.trace
  have h3 : (mtx (V.starProjection : EV n →ₗ[ℝ] EV n)).trace = LinearMap.trace ℝ (EV n) (V.starProjection : EV n →ₗ[ℝ] EV n) := by
    rw [← LinearMap.trace_conj' _ (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)), LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin n)), LinearMap.toMatrix_eq_toMatrix']; rfl
  have h4 : (qm V).trace = ((mtx (V.starProjection : EV n →ₗ[ℝ] EV n)).trace : ℂ) := by
    simp [qm, cm, Matrix.trace]
  rw [h4, h3, h2]; simp
theorem qm_ofV {V : Submodule ℝ (EV n)} {x : EV n} (hx : x ∈ Vᗮ) : qm V *ᵥ NCL.cr x.ofLp = 0 := by
  rw [qm, cm_cr, mtx_ofLp]
  change NCL.cr (V.starProjection x).ofLp = 0
  rw [(Submodule.starProjection_apply_eq_zero_iff V).mpr hx]; funext i; simp [NCL.cr]
end proj

variable {r : ℕ} {W : Subgroup (EV (r + 1) ≃ₗᵢ[ℝ] EV (r + 1))} [Fintype W] {D : NCL.Dat (Fin (r + 1)) W} {y : Fin (r + 1) → ℂ}

theorem mkSpl {q : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (h1 : q * q = q) (h2 : qᵀ = q) (h3 : ∀ g, D.act g y = y → q * D.R g = D.R g * q) : D.Spl y q := by
  refine ⟨h1, h2, h3, fun s α hs => ?_⟩
  have h4 : D.act s (q *ᵥ α) = -(q *ᵥ α) := by
    rw [NCL.Dat.act_apply, mulVec_mulVec, ← h3 s hs.1, ← mulVec_mulVec, ← NCL.Dat.act_apply, hs.neg, mulVec_neg]
  rw [hs.2.2.2] at h4
  obtain ⟨c, hc⟩ : ∃ c : ℂ, q *ᵥ α = c • α := ⟨(α ⬝ᵥ (q *ᵥ α)) / (α ⬝ᵥ α), by
    funext i; have := congrFun h4 i
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at *
    linear_combination (1/2 : ℂ) * this⟩
  have h5 : (c * c - c) • α = 0 := by
    have e1 : q *ᵥ (q *ᵥ α) = q *ᵥ α := by rw [mulVec_mulVec, h1]
    rw [hc, mulVec_smul, hc, smul_smul] at e1
    rw [sub_smul, e1, sub_self]
  have h6 : c * (c - 1) = 0 := by linear_combination (smul_eq_zero.mp h5).resolve_right hs.2.1
  rcases mul_eq_zero.mp h6 with h | h
  · right; rw [hc, h, zero_smul]
  · left; rw [hc, sub_eq_zero.mp h, one_smul]

theorem R_eq (hρ : D.ρ = NCL.matH W) (w : W) : D.R w = NCL.cmat w.1 := by rw [NCL.Dat.R, hρ]; rfl
theorem mem_stab (hρ : D.ρ = NCL.matH W) (w : W) : D.act w y = y ↔ w.1 ∈ stab W y := by
  rw [act_eq D hρ]; exact ⟨fun h => ⟨w.2, h⟩, fun h => h.2⟩

theorem spl_V (hρ : D.ρ = NCL.matH W) {V : Submodule ℝ (EV (r + 1))} (hs : ∀ g ∈ stab W y, ∀ x ∈ V, g x ∈ V) : D.Spl y (qm V) :=
  mkSpl (qm_idem V) (qm_symm V) fun g hg => by
    rw [R_eq hρ]
    have h := (mem_stab hρ g).mp hg
    exact qm_comm (hs _ h) (hs _ ((stab W y).inv_mem h))

/-- a function on `V_α` that is invariant under `W_α` is invariant under `W_y` -/
theorem inv_of_factor (hρ : D.ρ = NCL.matH W) {V : Submodule ℝ (EV (r + 1))} (hs : ∀ g ∈ stab W y, ∀ x ∈ V, g x ∈ V)
    {f : MvPolynomial (Fin (r + 1)) ℂ} (h1 : ∀ x, eval (comp V x) f = eval x f) (h2 : ∀ g ∈ factor (stab W y) V, ∀ x, eval (gx g x) f = eval x f) :
    D.Inv y f := by
  intro w hw
  have h3 := D.stab' y w hw
  have hq := spl_V hρ hs
  clear hw
  induction h3 using Subgroup.closure_induction with
  | one => intro x; rw [NCL.Dat.act_one]
  | mul a b _ _ ha hb => intro x; rw [NCL.Dat.act_mul, ha, hb]
  | inv a _ ha => intro x; have := ha (D.act a⁻¹ x); rw [NCL.Dat.act_act_inv] at this; exact this.symm
  | mem s hs' =>
    obtain ⟨α, hα⟩ := hs'
    intro x
    rcases hq.root s α hα with h | h
    · rw [act_eq D hρ]
      refine h2 s.1 ⟨(mem_stab hρ s).mp hα.1, fun v hv => ?_⟩ x
      have h4 : α ⬝ᵥ NCL.cr v.ofLp = 0 := by
        rw [← h, ← qm_symm V, mulVec_transpose, ← dotProduct_mulVec, qm_ofV hv, dotProduct_zero]
      have h5 := hα.2.2.2 (NCL.cr v.ofLp)
      rw [h4, mul_zero, zero_div, zero_smul, sub_zero, NCL.Dat.act_apply, R_eq hρ, NCL.cmat_cr, NCL.mat_ofLp] at h5
      refine WithLp.ofLp_injective 2 (funext fun i => ?_)
      have := congrFun h5 i
      simpa [NCL.cr] using this
    · rw [← h1, comp_eq, hα.2.2.2, mulVec_sub, mulVec_smul, h, smul_zero, sub_zero, ← comp_eq, h1]
end K3part

section K4part
variable {r : ℕ} {W : Subgroup (EV (r + 1) ≃ₗᵢ[ℝ] EV (r + 1))} [Fintype W] {D : NCL.Dat (Fin (r + 1)) W} {y : Fin (r + 1) → ℂ}
variable {k : ℕ} {V : Fin k → Submodule ℝ (EV (r + 1))}

/-- the projection on the fixed space -/
noncomputable def E0 (V : Fin k → Submodule ℝ (EV (r + 1))) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := 1 - ∑ a, qm (V a)

theorem sum_q_mul (hV : IsDecomp (stab W y) V) (S : Finset (Fin k)) (b : Fin k) : (∑ a ∈ S, qm (V a)) * qm (V b) = if b ∈ S then qm (V b) else 0 := by
  classical
  rw [Finset.sum_mul]
  have : ∀ a ∈ S, qm (V a) * qm (V b) = if a = b then qm (V b) else 0 := fun a _ => by
    split_ifs with h
    · subst h; exact qm_idem _
    · exact qm_orth (hV.orth a b h)
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
theorem sum_q_symm (S : Finset (Fin k)) : (∑ a ∈ S, qm (V a))ᵀ = ∑ a ∈ S, qm (V a) := by
  rw [transpose_sum]; exact Finset.sum_congr rfl fun a _ => qm_symm _
theorem mul_sum_q (hV : IsDecomp (stab W y) V) (S : Finset (Fin k)) (b : Fin k) : qm (V b) * (∑ a ∈ S, qm (V a)) = if b ∈ S then qm (V b) else 0 := by
  have := congrArg transpose (sum_q_mul hV S b)
  rw [transpose_mul, sum_q_symm, qm_symm] at this
  rw [this]; split_ifs <;> simp [qm_symm]
theorem sum_q_idem (hV : IsDecomp (stab W y) V) : (∑ a, qm (V a)) * (∑ a, qm (V a)) = ∑ a, qm (V a) := by
  conv_lhs => rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [sum_q_mul hV, if_pos (Finset.mem_univ b)]
theorem sum_q_comm (hρ : D.ρ = NCL.matH W) (hV : IsDecomp (stab W y) V) (S : Finset (Fin k)) (g : W) (hg : D.act g y = y) :
    (∑ a ∈ S, qm (V a)) * D.R g = D.R g * ∑ a ∈ S, qm (V a) := by
  rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => (spl_V hρ (hV.stable a)).comm g hg

/-- on real vectors `1 - ∑ P_a` maps to the fixed space -/
theorem real_fix (hV : IsDecomp (stab W y) V) (x : EV (r + 1)) : x - ∑ a, (V a).starProjection x ∈ fixedSpace (stab W y) := by
  let N : Submodule ℝ (EV (r + 1)) := (fixedSpace (stab W y)).comap (LinearMap.id - ∑ a, ((V a).starProjection : EV (r + 1) →ₗ[ℝ] EV (r + 1)))
  have hN : ∀ x, x ∈ N ↔ x - ∑ a, (V a).starProjection x ∈ fixedSpace (stab W y) := fun x => by
    simp [N, Submodule.mem_comap, LinearMap.sub_apply]
  rw [← hN]
  have h1 : (⊤ : Submodule ℝ (EV (r + 1))) ≤ N := by
    rw [← hV.sum]
    refine sup_le (fun v hv => ?_) (iSup_le fun b v hv => ?_)
    · rw [hN, Finset.sum_eq_zero, sub_zero]; · exact hv
      intro a _
      exact (Submodule.starProjection_apply_eq_zero_iff (V a)).mpr ((hV.orthFix a).symm hv)
    · rw [hN, Finset.sum_eq_single b, Submodule.starProjection_eq_self_iff.mpr hv, sub_self]
      · exact Submodule.zero_mem _
      · intro a _ hab
        exact (Submodule.starProjection_apply_eq_zero_iff (V a)).mpr ((hV.orth a b hab).symm hv)
      · simp
  exact h1 trivial

theorem E0_cr (x : EV (r + 1)) : E0 V *ᵥ NCL.cr x.ofLp = NCL.cr (x - ∑ a, (V a).starProjection x).ofLp := by
  have h1 : (∑ a, qm (V a)) *ᵥ NCL.cr x.ofLp = NCL.cr (∑ a, (V a).starProjection x).ofLp := by
    rw [show (∑ a, qm (V a)) = cm (∑ a, ((V a).starProjection : EV (r + 1) →ₗ[ℝ] EV (r + 1))) from (cm_sum _ _).symm, cm_cr, mtx_ofLp]
    simp
  rw [E0, sub_mulVec, one_mulVec, h1]
  funext i; simp [NCL.cr]

theorem R_E0 (hρ : D.ρ = NCL.matH W) (hV : IsDecomp (stab W y) V) (g : W) (hg : D.act g y = y) : D.R g * E0 V = E0 V := by
  refine Matrix.mulVec_injective (funext fun x => ?_)
  have h1 : ∀ x : Fin (r + 1) → ℝ, (D.R g * E0 V) *ᵥ NCL.cr x = E0 V *ᵥ NCL.cr x := fun x => by
    rw [← mulVec_mulVec, show x = (WithLp.toLp 2 x).ofLp from rfl, E0_cr, R_eq hρ, NCL.cmat_cr, NCL.mat_ofLp]
    rw [real_fix hV (WithLp.toLp 2 x) g.1 ((mem_stab hρ g).mp hg)]
  change (D.R g * E0 V) *ᵥ x = E0 V *ᵥ x
  rw [NCL.re_im x, mulVec_add, mulVec_smul, h1, h1, mulVec_add, mulVec_smul]

theorem E0_idem (hV : IsDecomp (stab W y) V) : E0 V * E0 V = E0 V := by
  rw [E0, mul_sub, mul_one, sub_mul, one_mul, sum_q_idem hV, sub_self, sub_zero]
theorem E0_symm : (E0 V)ᵀ = E0 V := by rw [E0, transpose_sub, transpose_one, sum_q_symm]
theorem spl_E0 (hρ : D.ρ = NCL.matH W) (hV : IsDecomp (stab W y) V) : D.Spl y (E0 V) :=
  mkSpl (E0_idem hV) E0_symm fun g hg => by rw [E0, sub_mul, mul_sub, one_mul, mul_one, sum_q_comm hρ hV _ g hg]

theorem fix_q (hρ : D.ρ = NCL.matH W) (hV : IsDecomp (stab W y) V) {u : Fin (r + 1) → ℂ} (hu : ∀ g, D.act g y = y → D.act g u = u) (a : Fin k) :
    qm (V a) *ᵥ u = 0 := by
  have h1 : ∀ g ∈ stab W y, NCL.cmat g *ᵥ u = u := fun g hg => by
    have := hu ⟨g, hg.1⟩ ((mem_stab hρ _).mpr hg)
    rwa [NCL.Dat.act_apply, R_eq hρ] at this
  have h2 : ∀ x : Fin (r + 1) → ℝ, (∀ g ∈ stab W y, NCL.mat g *ᵥ x = x) → qm (V a) *ᵥ NCL.cr x = 0 := fun x hx => by
    refine qm_ofV (x := WithLp.toLp 2 x) ((hV.orthFix a).symm ?_)
    intro g hg
    exact WithLp.ofLp_injective 2 (by rw [← NCL.mat_ofLp]; exact hx g hg)
  rw [NCL.re_im u, mulVec_add, mulVec_smul, h2 _ fun g hg => ((NCL.cmat_ri g u).mp (h1 g hg)).1, h2 _ fun g hg => ((NCL.cmat_ri g u).mp (h1 g hg)).2]
  simp

/-- `dim K = ∑ dim V_a` -/
theorem finrank_K (hρ : D.ρ = NCL.matH W) (hV : IsDecomp (stab W y) V) : D.r y = ∑ a, finrank ℝ (V a) := by
  have h1 : LinearMap.IsProj (D.Fx y) (E0 V).mulVecLin := by
    refine ⟨fun x g hg => ?_, fun x hx => ?_⟩
    · rw [mulVecLin_apply, NCL.Dat.act_apply, mulVec_mulVec, R_E0 hρ hV g hg]
    · rw [mulVecLin_apply, E0, sub_mulVec, one_mulVec, sum_mulVec, Finset.sum_eq_zero fun a _ => fix_q hρ hV hx a, sub_zero]
  have h2 := h1.trace
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin (r + 1))), LinearMap.toMatrix_eq_toMatrix', ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin', E0, trace_sub, trace_one, trace_sum] at h2
  simp only [qm_trace] at h2
  have h3 : Fintype.card (Fin (r + 1)) = finrank ℂ (D.Fx y) + ∑ a, finrank ℝ (V a) := by
    have : ((Fintype.card (Fin (r + 1)) : ℕ) : ℂ) = ((finrank ℂ (D.Fx y) + ∑ a, finrank ℝ (V a) : ℕ) : ℂ) := by
      push_cast; rw [← h2]; push_cast; ring
    exact_mod_cast this
  rw [NCL.Dat.r, h3]; omega

/-! ### the linear part of an invariant is the sum of the linear parts on the blocks -/
theorem lin_sum_blocks (hρ : D.ρ = NCL.matH W) (hV : IsDecomp (stab W y) V) {f : MvPolynomial (Fin (r + 1)) ℂ} (hf : D.Inv y f) (S : Finset (Fin k)) :
    D.lin y (NCL.sub (∑ a ∈ S, qm (V a)) f) = ∑ a ∈ S, D.lin y (NCL.sub (qm (V a)) f) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, show NCL.sub (0 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) f = C (eval 0 f) from NCL.pext fun x => by rw [NCL.eval_sub, zero_mulVec, eval_C], NCL.Dat.lin_C]
  | insert a S ha ih =>
    have hq := spl_V (D := D) hρ (hV.stable a)
    have h1 : D.Inv y (NCL.sub (∑ b ∈ insert a S, qm (V b)) f) := hf.sub_q (sum_q_comm hρ hV _)
    have h2 := hq.lin_split h1
    rw [NCL.sub_sub, NCL.sub_sub, sum_q_mul hV, if_pos (Finset.mem_insert_self a S), mul_sub, mul_one, sum_q_mul hV, if_pos (Finset.mem_insert_self a S),
      Finset.sum_insert ha, add_sub_cancel_left, ih] at h2
    rw [Finset.sum_insert ha, h2, Finset.sum_insert ha]

theorem lin_E0 (hρ : D.ρ = NCL.matH W) (hV : IsDecomp (stab W y) V) {f : MvPolynomial (Fin (r + 1)) ℂ} (hf : f ∈ NCL.O (Fin (r + 1)) 2) :
    D.lin y (NCL.sub (E0 V) f) = 0 := by
  have hi : ∀ g, D.Inv y (NCL.sub (E0 V) g) := fun g w hw x => by
    rw [NCL.eval_sub, NCL.eval_sub, NCL.Dat.act_apply, mulVec_mulVec, (spl_E0 hρ hV).comm w hw, R_E0 hρ hV w hw]
  rw [NCL.O, pow_two] at hf
  refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) fun a b ha hb => ?_
  · rw [NCL.sub_mul', NCL.Dat.lin_mul (hi a) (hi b), NCL.eval_sub, NCL.eval_sub, mulVec_zero, (NCL.mem_O_one a).mp ha, (NCL.mem_O_one b).mp hb]; simp
  · rw [show NCL.sub (E0 V) (a + b) = NCL.sub (E0 V) a + NCL.sub (E0 V) b from map_add _ _ _, NCL.Dat.lin_add (hi a) (hi b), ha, hb, add_zero]

theorem lin_blocks (hρ : D.ρ = NCL.matH W) (hV : IsDecomp (stab W y) V) {f : MvPolynomial (Fin (r + 1)) ℂ} (hf : D.Inv y f) (hf2 : f ∈ NCL.O (Fin (r + 1)) 2) :
    D.lin y f = ∑ a, D.lin y (NCL.sub (qm (V a)) f) := by
  rw [(spl_E0 hρ hV).lin_split hf, lin_E0 hρ hV hf2, zero_add, E0, sub_sub_cancel, lin_sum_blocks hρ hV hf]

/-- chain rule for the linear part -/
theorem lin_aeval {m : ℕ} {f : Fin m → MvPolynomial (Fin (r + 1)) ℂ} (hi : ∀ l, D.Inv y (f l)) (h0 : ∀ l, eval 0 (f l) = 0) (t : MvPolynomial (Fin m) ℂ) :
    D.Inv y (aeval f t) ∧ eval 0 (aeval f t) = eval 0 t ∧ D.lin y (aeval f t) = ∑ l, eval 0 (pderiv l t) • D.lin y (f l) := by
  induction t using MvPolynomial.induction_on with
  | C a => rw [aeval_C, algebraMap_eq]; exact ⟨NCL.Dat.Inv.C a, by simp, by rw [NCL.Dat.lin_C]; simp⟩
  | add p q hp hq =>
    refine ⟨by rw [map_add]; exact hp.1.add hq.1, by rw [map_add, map_add, map_add, hp.2.1, hq.2.1], ?_⟩
    rw [map_add, NCL.Dat.lin_add hp.1 hq.1, hp.2.2, hq.2.2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [map_add, map_add, add_smul]
  | mul_X p i hp =>
    refine ⟨by rw [map_mul, aeval_X]; exact hp.1.mul (hi i), by rw [map_mul, aeval_X, map_mul, map_mul, h0]; simp, ?_⟩
    rw [map_mul, aeval_X, NCL.Dat.lin_mul hp.1 (hi i), h0, zero_smul, add_zero, hp.2.1, Finset.sum_eq_single i]
    · simp
    · intro l _ hl; simp [pderiv_X_of_ne (Ne.symm hl)]
    · simp
end K4part

section K5part
theorem hom_mem_O {n m : ℕ} {f : MvPolynomial (Fin n) ℂ} (hf : f.IsHomogeneous m) : f ∈ NCL.O (Fin n) m := by
  rw [NCL.O, mem_pow_idealOfVars_iff']
  intro x hx
  by_contra h
  have h1 := hf h
  rw [show Finsupp.weight (1 : Fin n → ℕ) x = x.degree by rw [Finsupp.degree_eq_weight_one]; rfl] at h1
  omega

/-- a homogeneous polynomial in basic invariants whose degree is larger than all their degrees has no linear term in them -/
theorem no_linear {n m : ℕ} {f : Fin m → MvPolynomial (Fin n) ℂ} {d : Fin m → ℕ} (hf : ∀ l, (f l).IsHomogeneous (d l)) {N : ℕ} (hN : ∀ l, d l < N)
    {t : MvPolynomial (Fin m) ℂ} (ht : (aeval f t).IsHomogeneous N) : ∃ t' : MvPolynomial (Fin m) ℂ, aeval f t' = aeval f t ∧ ∀ l, eval 0 (pderiv l t') = 0 := by
  classical
  refine ⟨weightedHomogeneousComponent d N t, ?_, fun l => ?_⟩
  · have h1 := weightedHomogeneousComponent_finsupp (w := d) t
    have h2 := sum_weightedHomogeneousComponent d t
    rw [finsum_eq_sum _ h1] at h2
    have h4 : homogeneousComponent N (aeval f t) = aeval f t := by rw [homogeneousComponent_of_mem ht, if_pos rfl]
    rw [← h4]
    conv_rhs => rw [← h2, map_sum, map_sum]
    have h5 : ∀ i, homogeneousComponent N (aeval f (weightedHomogeneousComponent d i t)) = if N = i then aeval f (weightedHomogeneousComponent d N t) else 0 := fun i => by
      rw [homogeneousComponent_of_mem (NCL.Chev.RAct.wh_aeval hf (weightedHomogeneousComponent_isWeightedHomogeneous i t))]
      split_ifs with h
      · rw [h]
      · rfl
    simp only [h5, Finset.sum_ite_eq]
    split_ifs with h6
    · rfl
    · have h7 : weightedHomogeneousComponent d N t = 0 := by
        by_contra h8; exact h6 ((Set.Finite.mem_toFinset _).mpr h8)
      rw [h7, map_zero]
  · have h1 : (pderiv l (weightedHomogeneousComponent d N t)).IsWeightedHomogeneous d (N - d l) :=
      (weightedHomogeneousComponent_isWeightedHomogeneous N t).pderiv (by have := hN l; omega)
    rw [eval_zero, constantCoeff_eq]
    by_contra h
    have h2 := h1 h
    rw [map_zero] at h2
    have := hN l; omega

variable {r : ℕ} {W : Subgroup (EV (r + 1) ≃ₗᵢ[ℝ] EV (r + 1))} [Fintype W] {D : NCL.Dat (Fin (r + 1)) W} {y : Fin (r + 1) → ℂ}
variable {p : Fin (r + 1) → MvPolynomial (Fin (r + 1)) ℂ}
variable {k : ℕ} {V : Fin k → Submodule ℝ (EV (r + 1))} {m : Fin k → ℕ} {f : ∀ a, Fin (m a + 1) → MvPolynomial (Fin (r + 1)) ℂ}
  {d : ∀ a, Fin (m a + 1) → ℕ}

theorem deg_ge {V : Submodule ℝ (EV (r + 1))} {m : ℕ} {f : Fin (m + 1) → MvPolynomial (Fin (r + 1)) ℂ} {d : Fin (m + 1) → ℕ}
    (h : IsLocalBasic (stab W y) V f d) (l : Fin (m + 1)) : 2 ≤ d l := by
  by_cases hl : l = 0
  · subst hl; exact h.two.ge
  · exact (h.lt l hl).le

section one
variable (hρ : D.ρ = NCL.matH W) (hV : IsDecomp (stab W y) V) (hb : ∀ a, IsLocalBasic (stab W y) (V a) (f a) (d a))
include hρ hV hb

theorem f_inv (a : Fin k) (l : Fin (m a + 1)) : D.Inv y (f a l) :=
  inv_of_factor hρ (hV.stable a) ((hb a).onV l) fun g hg x => (hb a).inv g hg x l
theorem f_O2 (a : Fin k) (l : Fin (m a + 1)) : f a l ∈ NCL.O (Fin (r + 1)) 2 := NCL.O_mono (deg_ge (hb a) l) (hom_mem_O ((hb a).hom l))
theorem f_blk (a : Fin k) (l : Fin (m a + 1)) : NCL.sub (qm (V a)) (f a l) = f a l := NCL.pext fun x => by
  rw [NCL.eval_sub, ← comp_eq, (hb a).onV]
theorem lin_ker (a : Fin k) (l : Fin (m a + 1)) : (D.J y)ᵀ *ᵥ D.lin y (f a l) = 0 := by
  rw [NCL.Dat.lin_grad (f_inv hρ hV hb a l), (NCL.mem_O2.mp (f_O2 hρ hV hb a l)).2]

theorem ker_span {b : Fin (r + 1) → ℂ} (h : (D.J y)ᵀ *ᵥ b = 0) : b ∈ Submodule.span ℂ (Set.range fun i : (Σ a, Fin (m a + 1)) => D.lin y (f i.1 i.2)) := by
  obtain ⟨G, g1, g2, g3, -⟩ := NCL.Dat.lin_of_ker b h
  rw [← g3, lin_blocks hρ hV g1 g2]
  refine Submodule.sum_mem _ fun a _ => ?_
  have hq := spl_V (D := D) hρ (hV.stable a)
  have h1 : D.Inv y (NCL.sub (qm (V a)) G) := g1.sub_q hq.comm
  obtain ⟨t, ht⟩ := (hb a).gen (NCL.sub (qm (V a)) G) (fun x => by
      rw [comp_eq, NCL.eval_sub, NCL.eval_sub, mulVec_mulVec, qm_idem]) fun g hg x => by
      rw [← act_eq D hρ ⟨g, hg.1.1⟩]; exact h1 _ ((mem_stab hρ _).mpr hg.1) x
  rw [ht, (lin_aeval (f_inv hρ hV hb a) (fun l => (NCL.mem_O2.mp (f_O2 hρ hV hb a l)).1) t).2.2]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a, l⟩, rfl⟩)

/-- the `df_(α,l)` are a basis of `K` -/
theorem lin_indep : LinearIndependent ℂ fun i : (Σ a, Fin (m a + 1)) => D.lin y (f i.1 i.2) := by
  let N := LinearMap.ker (D.B (D.P y)).mulVecLin
  have hN : ∀ b, b ∈ N ↔ (D.J y)ᵀ *ᵥ b = 0 := fun b => by rw [LinearMap.mem_ker, mulVecLin_apply, D.ker_B]
  let v : (Σ a, Fin (m a + 1)) → N := fun i => ⟨D.lin y (f i.1 i.2), (hN _).mpr (lin_ker hρ hV hb i.1 i.2)⟩
  have h1 : LinearIndependent ℂ v := by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ ?_
    · rintro ⟨b, hb'⟩ -
      have h2 := ker_span hρ hV hb ((hN b).mp hb')
      have h3 : Submodule.span ℂ (Set.range fun i : (Σ a, Fin (m a + 1)) => D.lin y (f i.1 i.2)) = (Submodule.span ℂ (Set.range v)).map N.subtype := by
        rw [Submodule.map_span, ← Set.range_comp]; rfl
      rw [h3] at h2
      obtain ⟨c, hc, hc'⟩ := h2
      rwa [show (⟨b, hb'⟩ : N) = c from Subtype.ext hc'.symm]
    · rw [D.finrank_ker, finrank_K hρ hV, Fintype.card_sigma]
      exact Finset.sum_congr rfl fun a _ => by rw [Fintype.card_fin, (hb a).dim]
  exact h1.map' N.subtype (Submodule.ker_subtype N)

theorem pair_eq {g g' : MvPolynomial (Fin (r + 1)) ℂ} (h1 : D.Inv y g) (h2 : D.Inv y g') (h3 : g ∈ NCL.O (Fin (r + 1)) 2) (h4 : g' ∈ NCL.O (Fin (r + 1)) 2) :
    D.lin y g ⬝ᵥ (D.eta (D.P y) *ᵥ D.lin y g') = D.lin y (NCL.dg g g') D.last := by
  rw [NCL.Dat.lin_dg h1 h2 h3 h4, ← NCL.Dat.BB_last]; rfl

theorem pair_ne {a b : Fin k} (h : b ≠ a) (l : Fin (m b + 1)) (t : Fin (m a + 1)) : D.lin y (f b l) ⬝ᵥ (D.eta (D.P y) *ᵥ D.lin y (f a t)) = 0 := by
  rw [pair_eq hρ hV hb (f_inv hρ hV hb b l) (f_inv hρ hV hb a t) (f_O2 hρ hV hb b l) (f_O2 hρ hV hb a t)]
  have h1 : NCL.dg (f b l) (f a t) = 0 := NCL.pext fun x => by
    rw [NCL.eval_dg, map_zero, ← ((spl_V (D := D) hρ (hV.stable b)).grad_block (f_blk hρ hV hb b l) x).2.1,
      ← ((spl_V (D := D) hρ (hV.stable a)).grad_block (f_blk hρ hV hb a t) x).2.1, dotProduct_mulVec, ← mulVec_transpose, qm_symm, mulVec_mulVec,
      qm_orth (hV.orth a b (Ne.symm h)), zero_mulVec, zero_dotProduct]
  rw [h1, show (0 : MvPolynomial (Fin (r + 1)) ℂ) = C 0 by simp, NCL.Dat.lin_C]; rfl

theorem pair_zero (a : Fin k) (t : Fin (m a + 1)) : D.lin y (f a 0) ⬝ᵥ (D.eta (D.P y) *ᵥ D.lin y (f a t)) = d a t * D.lin y (f a t) D.last := by
  rw [pair_eq hρ hV hb (f_inv hρ hV hb a 0) (f_inv hρ hV hb a t) (f_O2 hρ hV hb a 0) (f_O2 hρ hV hb a t)]
  have h0 : f a 0 = NCL.sub (qm (V a)) (D.p D.one) := NCL.pext fun x => by
    rw [(hb a).quad, NCL.eval_sub, D.p_one, comp_eq]
  have h1 : NCL.dg (f a 0) (f a t) = C (d a t : ℂ) * f a t := NCL.pext fun x => by
    rw [NCL.eval_dg, h0, NCL.Dat.grad_sub, D.grad_one, qm_symm, mulVec_mulVec, qm_idem, map_mul, eval_C, ← NCL.Dat.euler_eval ((hb a).hom t)]
    conv_rhs => rw [← ((spl_V (D := D) hρ (hV.stable a)).grad_block (f_blk hρ hV hb a t) x).2.1]
    rw [dotProduct_mulVec, ← mulVec_transpose, qm_symm]
  rw [h1, NCL.Dat.lin_smul _ (f_inv hρ hV hb a t)]; rfl

theorem pair_top (a : Fin k) {l : Fin (m a + 1)} (hl : l ≠ 0) : D.lin y (f a l) ⬝ᵥ (D.eta (D.P y) *ᵥ D.lin y (f a (Fin.last (m a)))) = 0 := by
  set t := Fin.last (m a)
  rw [pair_eq hρ hV hb (f_inv hρ hV hb a l) (f_inv hρ hV hb a t) (f_O2 hρ hV hb a l) (f_O2 hρ hV hb a t)]
  have hq := spl_V (D := D) hρ (hV.stable a)
  have h1 : D.Inv y (NCL.dg (f a l) (f a t)) := (f_inv hρ hV hb a l).dg (f_inv hρ hV hb a t)
  have h2 := hq.dg_block (f_blk hρ hV hb a l) (f_blk hρ hV hb a t)
  obtain ⟨u, hu⟩ := (hb a).gen (NCL.dg (f a l) (f a t)) (fun x => by
      rw [comp_eq, ← NCL.eval_sub, h2]) fun g hg x => by
      rw [← act_eq D hρ ⟨g, hg.1.1⟩]; exact h1 _ ((mem_stab hρ _).mpr hg.1) x
  have h3 : (NCL.dg (f a l) (f a t)).IsHomogeneous (d a l - 1 + (d a t - 1)) :=
    IsHomogeneous.sum _ _ _ fun s _ => ((hb a).hom l).pderiv.mul ((hb a).hom t).pderiv
  obtain ⟨u', hu1, hu2⟩ := no_linear (hb a).hom (N := d a l - 1 + (d a t - 1)) (t := u) (fun j => by
    have h4 := (hb a).lt l hl
    have h5 : d a j ≤ d a t := (hb a).mono (Fin.le_last j)
    have h6 := deg_ge (hb a) t
    omega) (hu ▸ h3)
  rw [hu, ← hu1, (lin_aeval (f_inv hρ hV hb a) (fun l => (NCL.mem_O2.mp (f_O2 hρ hV hb a l)).1) u').2.2]
  rw [Finset.sum_eq_zero fun x _ => by rw [hu2, zero_smul]]; rfl

/-- `df_top(ε) ≠ 0` -/
theorem top_last_ne {s : Fin (r + 1) → ℂ} {z : ℂ} (hy : D.P y = s - z • D.e) (a : Fin k) : D.lin y (f a (Fin.last (m a))) D.last ≠ 0 := by
  intro h0
  have hη : D.eta (D.P y) = D.eta s := by rw [hy, D.eta_line']
  have h1 : D.lin y (f a (Fin.last (m a))) ≠ 0 := (lin_indep hρ hV hb).ne_zero (⟨a, Fin.last (m a)⟩ : Σ a, Fin (m a + 1))
  refine h1 (D.K_nondeg ((D.K_ker hy _).mpr (lin_ker hρ hV hb a _)) fun b hb' => ?_)
  have h2 := ker_span hρ hV hb ((D.K_ker hy b).mp hb')
  rw [← hη]
  refine Submodule.span_induction (p := fun b _ => b ⬝ᵥ (D.eta (D.P y) *ᵥ D.lin y (f a (Fin.last (m a)))) = 0) ?_ (zero_dotProduct _) (fun u v _ _ hu hv => by rw [add_dotProduct, hu, hv, add_zero])
    (fun c u _ hu => by rw [smul_dotProduct, hu, smul_zero]) h2
  rintro _ ⟨⟨b, l⟩, rfl⟩
  change D.lin y (f b l) ⬝ᵥ _ = 0
  by_cases h : b = a
  · subst h
    by_cases hl : l = 0
    · subst hl; rw [pair_zero hρ hV hb, h0, mul_zero]
    · exact pair_top hρ hV hb b hl
  · exact pair_ne hρ hV hb h l _

/-- the value of the lemma -/
theorem value {s : Fin (r + 1) → ℂ} {z : ℂ} (hy : D.P y = s - z • D.e) {κ : Fin (r + 1) → ℂ}
    (h3 : ∀ b ∈ D.K s z, κ ⬝ᵥ (D.eta s *ᵥ b) = D.h * b D.last) (c : ∀ a, Fin (m a + 1) → ℂ) (hc : κ = ∑ a, ∑ l, c a l • D.lin y (f a l)) (a : Fin k) :
    c a 0 = D.h / d a (Fin.last (m a)) := by
  have hη : D.eta (D.P y) = D.eta s := by rw [hy, D.eta_line']
  have h1 := h3 _ ((D.K_ker hy _).mpr (lin_ker hρ hV hb a (Fin.last (m a))))
  rw [← hη, hc, sum_dotProduct, Finset.sum_eq_single a, sum_dotProduct, Finset.sum_eq_single 0] at h1
  · rw [smul_dotProduct, pair_zero hρ hV hb, smul_eq_mul, ← mul_assoc] at h1
    have h2 := mul_right_cancel₀ (top_last_ne hρ hV hb hy a) h1
    have h4 : (d a (Fin.last (m a)) : ℂ) ≠ 0 := by have := deg_ge (hb a) (Fin.last (m a)); exact_mod_cast (by omega : d a (Fin.last (m a)) ≠ 0)
    rw [eq_div_iff h4, h2]
  · intro l _ hl; rw [smul_dotProduct, pair_top hρ hV hb a hl, smul_zero]
  · simp
  · intro b _ hba
    rw [sum_dotProduct]; exact Finset.sum_eq_zero fun l _ => by rw [smul_dotProduct, pair_ne hρ hV hb hba, smul_zero]
  · simp
end one
end K5part

section K6part
/-- Chevalley's theorem for a finite group of isometries that is generated by reflections -/
theorem chev {n : ℕ} (G : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) [Finite G] (hG : Subgroup.closure {g | g ∈ G ∧ NCCount.IsRefl g} = G) :
    ∃ p d, NCL.BasicInv G p d := by
  letI := Fintype.ofFinite G
  let A : NCL.Chev.RAct n G :=
    { T := { toFun := NCL.Tact G
             map_one' := AlgHom.ext fun f => NCL.pext fun x => by rw [NCL.Tact_eval, inv_one, NCL.cmat_one, one_mulVec]; rfl
             map_mul' := fun g k => AlgHom.ext fun f => NCL.pext fun x => by
               rw [AlgHom.mul_apply, NCL.Tact_eval, NCL.Tact_eval, NCL.Tact_eval, mulVec_mulVec, ← NCL.cmat_mul, _root_.mul_inv_rev] }
      hom := fun g i => by
        change (NCL.Tact G g (X i)).IsHomogeneous 1
        rw [NCL.Tact, aeval_X]
        refine IsHomogeneous.sum _ _ _ fun j _ => ?_
        have := (isHomogeneous_C (Fin n) (NCL.cmat (g⁻¹ : G).1 i j)).mul (isHomogeneous_X ℂ j)
        rwa [zero_add] at this
      Q := {g | NCCount.IsRefl g.1}
      gen := by
        rw [eq_top_iff]
        rintro g -
        have h1 : ∀ x (hx : x ∈ Subgroup.closure {g | g ∈ G ∧ NCCount.IsRefl g}), ∃ h : x ∈ G, (⟨x, h⟩ : G) ∈ Subgroup.closure {g : G | NCCount.IsRefl g.1} := by
          intro x hx
          induction hx using Subgroup.closure_induction with
          | mem s hs => exact ⟨hs.1, Subgroup.subset_closure hs.2⟩
          | one => exact ⟨G.one_mem, Subgroup.one_mem _⟩
          | mul a b _ _ ha hb => obtain ⟨a1, a2⟩ := ha; obtain ⟨b1, b2⟩ := hb; exact ⟨G.mul_mem a1 b1, Subgroup.mul_mem _ a2 b2⟩
          | inv a _ ha => obtain ⟨a1, a2⟩ := ha; exact ⟨G.inv_mem a1, Subgroup.inv_mem _ a2⟩
        obtain ⟨_, h2⟩ := h1 g.1 (by rw [hG]; exact g.2)
        exact h2
      refl := by
        rintro s ⟨β, hβ⟩
        have hinv : ∀ x, NCL.cmat (s⁻¹ : G).1 *ᵥ x = NCL.cmat s.1 *ᵥ x := by
          have h1 : ∀ x : EV n, s.1 (s.1 x) = x := by
            intro x
            have hb : ⟪β, β⟫ ≠ 0 := fun h => hβ.1 (inner_self_eq_zero.mp h)
            rw [hβ.2, hβ.2, inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hb]
            rw [show 2 * (⟪β, x⟫ - 2 * ⟪β, x⟫) / ⟪β, β⟫ = -(2 * ⟪β, x⟫ / ⟪β, β⟫) by ring, neg_smul]; abel
          have h2 : s⁻¹ = s := inv_eq_of_mul_eq_one_left (Subtype.ext (LinearIsometryEquiv.ext h1))
          rw [h2]; exact fun _ => rfl
        let l : MvPolynomial (Fin n) ℂ := ∑ k, C (NCL.cr β.ofLp k) * X k
        have hl : ∀ x, eval x l = NCL.cr β.ofLp ⬝ᵥ x := fun x => by simp [l, dotProduct]
        have hb : NCL.cr β.ofLp ⬝ᵥ NCL.cr β.ofLp ≠ 0 := by
          rw [NCL.cr_dot, ← NCL.inner_dot]; exact_mod_cast fun h => hβ.1 (inner_self_eq_zero.mp h)
        refine ⟨l, IsHomogeneous.sum _ _ _ fun k _ => ?_, fun h => ?_, fun i => ⟨C (-(2 / (NCL.cr β.ofLp ⬝ᵥ NCL.cr β.ofLp)) * NCL.cr β.ofLp i), NCL.pext fun x => ?_⟩⟩
        · have := (isHomogeneous_C (Fin n) (NCL.cr β.ofLp k)).mul (isHomogeneous_X ℂ k)
          rwa [zero_add] at this
        · apply hb; rw [← hl, h, map_zero]
        · change eval x (NCL.Tact G s (X i) - X i) = _
          rw [map_sub, NCL.Tact_eval, hinv, NCL.creflG hβ, map_mul, hl, eval_C, eval_X, eval_X]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring }
  obtain ⟨p, d, h1, h2, h3, h4, h5⟩ := NCL.Chev.chevalley A
  have hT : ∀ (g : G) f x, eval x (A.T g f) = eval (NCL.cmat (g⁻¹ : G).1 *ᵥ x) f := fun g f x => NCL.Tact_eval g f x
  refine ⟨p, d, h1, h2, fun g hg x j => ?_, h4, fun f hf => h5 f fun g => NCL.pext fun x => ?_⟩
  · have := hT (⟨g, hg⟩⁻¹ : G) (p j) x
    rw [h3 j, inv_inv] at this; exact this.symm
  · rw [hT]; exact hf _ (g⁻¹ : G).2 x

theorem lin_coeff {n : ℕ} (q : MvPolynomial (Fin n) ℂ) (l : Fin n) : eval 0 (pderiv l q) = q.coeff (Finsupp.single l 1) := by
  rw [eval_zero, constantCoeff_eq, coeff_pderiv]; simp

/-- a relation of high order between algebraically independent homogeneous polynomials has no linear term -/
theorem no_linear' {n : ℕ} {g : Fin n → MvPolynomial (Fin n) ℂ} {e : Fin n → ℕ} (hg : ∀ l, (g l).IsHomogeneous (e l)) (ha : AlgebraicIndependent ℂ g)
    {N : ℕ} (hN : ∀ l, e l < N) {q : MvPolynomial (Fin n) ℂ} (hq : aeval g q ∈ NCL.O (Fin n) N) (l : Fin n) : eval 0 (pderiv l q) = 0 := by
  classical
  have h1 := weightedHomogeneousComponent_finsupp (w := e) q
  have h2 := sum_weightedHomogeneousComponent e q
  rw [finsum_eq_sum _ h1] at h2
  have h4 : homogeneousComponent (e l) (aeval g q) = 0 := by
    ext m
    rw [coeff_homogeneousComponent, MvPolynomial.coeff_zero]
    split_ifs with h
    · exact (mem_pow_idealOfVars_iff' _ _).mp hq m (h ▸ hN l)
    · rfl
  have h5 : ∀ i, homogeneousComponent (e l) (aeval g (weightedHomogeneousComponent e i q)) = if e l = i then aeval g (weightedHomogeneousComponent e (e l) q) else 0 := fun i => by
    rw [homogeneousComponent_of_mem (NCL.Chev.RAct.wh_aeval hg (weightedHomogeneousComponent_isWeightedHomogeneous i q))]
    split_ifs with h
    · rw [h]
    · rfl
  have h6 : weightedHomogeneousComponent e (e l) q = 0 := by
    rw [← h2, map_sum, map_sum] at h4
    simp only [h5, Finset.sum_ite_eq] at h4
    split_ifs at h4 with h6
    · exact (algebraicIndependent_iff.mp ha) _ h4
    · by_contra h8; exact h6 ((Set.Finite.mem_toFinset _).mpr h8)
  have h7 := congrArg (fun q : MvPolynomial (Fin n) ℂ => q.coeff (Finsupp.single l 1)) h6
  beta_reduce at h7
  rw [coeff_weightedHomogeneousComponent, if_pos (by simp [Finsupp.weight_single]), MvPolynomial.coeff_zero] at h7
  rw [lin_coeff, h7]; rfl

variable {r : ℕ} {W : Subgroup (EV (r + 1) ≃ₗᵢ[ℝ] EV (r + 1))} [Fintype W] {D : NCL.Dat (Fin (r + 1)) W}

theorem stab_gen {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (y : Fin (r + 1) → ℂ) :
    Subgroup.closure {g | g ∈ stab W y ∧ NCCount.IsRefl g} = stab W y := by
  refine le_antisymm ((Subgroup.closure_le _).mpr fun g hg => hg.1) fun g hg => ?_
  refine Subgroup.closure_mono ?_ (NCL.steinbergW hW hc y g hg.1 (by rw [← gx_eq]; exact hg.2))
  rintro s ⟨h1, h2, h3⟩
  exact ⟨⟨h1, by rw [gx_eq]; exact h3⟩, h2⟩

instance fin_stab (y : Fin (r + 1) → ℂ) : Finite (stab W y) :=
  Finite.of_injective (fun g : stab W y => (⟨g.1, g.2.1⟩ : W)) fun a b h => Subtype.ext (congrArg (fun g : W => g.1) h)

theorem an_eval {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : AnalyticAt ℂ (fun x : Fin n → ℂ => eval x f) x :=
  AnalyticOnNhd.eval_mvPolynomial f x trivial

theorem exists_cle {n : ℕ} {A A' : Matrix (Fin n) (Fin n) ℂ} (h1 : A * A' = 1) (h2 : A' * A = 1) :
    ∃ L : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ), ∀ v, L v = A *ᵥ v :=
  ⟨(Matrix.toLin'OfInv h2 h1).toContinuousLinearEquiv, fun v => by
    change Matrix.toLin' A v = _
    rw [Matrix.toLin'_apply]⟩

set_option maxHeartbeats 1600000 in
/-- every invariant of `W_y` defines a local analytic function on `ℂ^n` near `π(y)` -/
theorem exists_descent {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (hρ : D.ρ = NCL.matH W) (y : Fin (r + 1) → ℂ)
    {f : MvPolynomial (Fin (r + 1)) ℂ} (hf : D.Inv y f) : ∃ F, IsDescent D.p y f F := by
  classical
  obtain ⟨g, e, hg⟩ := chev (stab W y) (stab_gen hW hc y)
  have gen : ∀ h, D.Inv y h → ∃ t : MvPolynomial (Fin (r + 1)) ℂ, h = aeval g t := fun h hh => hg.gen h fun u hu x => by
    rw [← gx_eq, ← act_eq D hρ ⟨u, hu.1⟩]; exact hh _ ((mem_stab hρ _).mpr hu) x
  have ginv : ∀ j, D.Inv y (g j) := fun j w hw x => by
    rw [act_eq D hρ, gx_eq]; exact hg.inv _ ((mem_stab hρ w).mp hw) x j
  have g0 : ∀ j, eval 0 (g j) = 0 := fun j => (NCL.mem_O_one _).mp (by
    have := NCL.O_mono (hg.pos j) (hom_mem_O (hg.hom j))
    rwa [NCL.O, pow_one] at this)
  choose Γ hΓ using fun j => gen _ (NCL.Dat.Inv.tr (D := D) (y := y) (φ := X j))
  let γ : (Fin (r + 1) → ℂ) → Fin (r + 1) → ℂ := fun x j => eval x (g j)
  let Γ' : (Fin (r + 1) → ℂ) → Fin (r + 1) → ℂ := fun w j => eval w (Γ j)
  have hΓγ : ∀ x, Γ' (γ x) = D.P (x + y) := fun x => funext fun j => by
    have := congrArg (eval x) (hΓ j)
    rw [NCL.eval_tr, aeval_X, NCL.eval_aeval] at this
    exact this.symm
  let N := (Finset.univ.sup e) + 1
  have hN : ∀ l, e l < N := fun l => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ l))
  choose φ hφ using fun j => D.loc1 y N (g j) (ginv j)
  have hR : ∀ j, aeval g (aeval Γ (φ j) - X j) ∈ NCL.O (Fin (r + 1)) N := fun j => by
    have : aeval g (aeval Γ (φ j) - X j) = NCL.tr y (aeval D.p (φ j)) - g j := NCL.pext fun x => by
      rw [map_sub, aeval_X, map_sub, map_sub, NCL.eval_aeval, NCL.eval_aeval, NCL.eval_tr, NCL.eval_aeval]
      exact congrArg (fun z => eval z (φ j) - _) (hΓγ x)
    rw [this]; exact hφ j
  let M1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := Matrix.of fun j i => eval (Γ' 0) (pderiv i (φ j))
  let M2 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := Matrix.of fun i l => eval 0 (pderiv l (Γ i))
  have hM : M1 * M2 = 1 := by
    ext j l
    have h1 := no_linear' hg.hom hg.alg hN (hR j) l
    rw [map_sub, map_sub, NCBez.pderiv_aeval, map_sum, sub_eq_zero] at h1
    rw [Matrix.mul_apply]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (h1.trans ?_)
    · rw [map_mul, NCL.eval_aeval]; rfl
    · rw [pderiv_X, Matrix.one_apply]
      by_cases h : j = l
      · subst h; simp
      · rw [if_neg h, Pi.single_eq_of_ne h, map_zero]
  have hM' : M2 * M1 = 1 := mul_eq_one_comm.mp hM
  obtain ⟨L, hL⟩ := exists_cle hM' hM
  have hst : HasStrictFDerivAt Γ' (L : (Fin (r + 1) → ℂ) →L[ℂ] (Fin (r + 1) → ℂ)) 0 := by
    refine hasStrictFDerivAt_pi'.mpr fun i => ?_
    refine (NCL.hasStrictFDerivAt_eval (Γ i) 0).congr_fderiv ?_
    ext v
    change _ = L v i
    rw [hL]
    simp [M2, mulVec, dotProduct, NCL.Dat.grad]
  let H := hst.toOpenPartialHomeomorph Γ'
  have hH : ∀ x, H x = Γ' x := fun x => rfl
  have h0H : (0 : Fin (r + 1) → ℂ) ∈ H.source := hst.mem_toOpenPartialHomeomorph_source
  have hΓan : AnalyticAt ℂ Γ' 0 := AnalyticAt.pi fun j => an_eval (Γ j) 0
  obtain ⟨P, hP⟩ := hΓan
  have hsymm : AnalyticAt ℂ H.symm (Γ' 0) := by
    refine (H.hasFPowerSeriesAt_symm (i := L) h0H hP ?_).analyticAt
    have h1 := hP.hasFDerivAt.unique hst.hasFDerivAt
    rw [← h1]; simp
  have hγ0 : γ 0 = 0 := funext g0
  have hy0 : Γ' 0 = piMap D.p y := by rw [← hγ0, hΓγ, zero_add]; rfl
  obtain ⟨τ, hτ⟩ := gen f hf
  refine ⟨fun s => eval (H.symm s) τ, ?_, ?_⟩
  · rw [← hy0]
    exact (an_eval τ _).comp hsymm
  · have hγc : ContinuousAt (fun x => γ (x - y)) y := by
      have : Continuous fun x => γ (x - y) := continuous_pi fun j => (MvPolynomial.continuous_eval (g j)).comp (continuous_id.sub continuous_const)
      exact this.continuousAt
    have h1 : ∀ᶠ x in 𝓝 y, γ (x - y) ∈ H.source := hγc.eventually (by
      change ∀ᶠ z in 𝓝 (γ (y - y)), z ∈ H.source
      rw [sub_self, hγ0]; exact H.open_source.mem_nhds h0H)
    filter_upwards [h1] with x hx
    have h2 : piMap D.p x = H (γ (x - y)) := by rw [hH, hΓγ, sub_add_cancel]; rfl
    rw [h2, H.left_inv hx, hτ, NCL.eval_aeval]
end K6part

section K7part
variable {n : ℕ} (G : Subgroup (EV n ≃ₗᵢ[ℝ] EV n))

theorem stable_orth {U : Submodule ℝ (EV n)} (h : ∀ g ∈ G, ∀ x ∈ U, g x ∈ U) : ∀ g ∈ G, ∀ x ∈ Uᗮ, g x ∈ Uᗮ := by
  intro g hg x hx
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro u hu
  have h4 : g (g⁻¹ u) = u := by change (g * g⁻¹) u = u; rw [mul_inv_cancel]; rfl
  rw [← h4, LinearIsometryEquiv.inner_map_map]
  exact hx _ (h _ (G.inv_mem hg) u hu)

theorem iSup_fin_succ_aux {k : ℕ} (V : Fin k → Submodule ℝ (EV n)) (U1 : Submodule ℝ (EV n)) : ⨆ a, (Fin.cons U1 V : Fin (k + 1) → Submodule ℝ (EV n)) a = U1 ⊔ ⨆ a, V a := by
  apply le_antisymm
  · refine iSup_le fun a => ?_
    refine Fin.cases ?_ (fun i => ?_) a
    · exact le_sup_left
    · exact le_sup_of_le_right (le_iSup V i)
  · refine sup_le (le_iSup (Fin.cons U1 V : Fin (k + 1) → Submodule ℝ (EV n)) 0) (iSup_le fun i => le_iSup (Fin.cons U1 V : Fin (k + 1) → Submodule ℝ (EV n)) i.succ)

/-- orthogonal decomposition of a stable subspace into irreducible subspaces -/
theorem decomp_aux : ∀ (N : ℕ) (U : Submodule ℝ (EV n)), finrank ℝ U ≤ N → (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) →
    ∃ (k : ℕ) (V : Fin k → Submodule ℝ (EV n)), (∀ a, ∀ g ∈ G, ∀ x ∈ V a, g x ∈ V a) ∧ (∀ a, V a ≠ ⊥) ∧
      (∀ a, ∀ E : Submodule ℝ (EV n), E ≤ V a → (∀ g ∈ G, ∀ x ∈ E, g x ∈ E) → E = ⊥ ∨ E = V a) ∧ (∀ a b, a ≠ b → V a ⟂ V b) ∧ ⨆ a, V a = U := by
  intro N
  induction N with
  | zero =>
    intro U hU _
    have : U = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hU)
    exact ⟨0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, by rw [this]; simp⟩
  | succ N ih =>
    intro U hU hs
    by_cases h0 : U = ⊥
    · exact ⟨0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, by rw [h0]; simp⟩
    classical
    let Q : ℕ → Prop := fun k => ∃ E : Submodule ℝ (EV n), E ≤ U ∧ E ≠ ⊥ ∧ (∀ g ∈ G, ∀ x ∈ E, g x ∈ E) ∧ finrank ℝ E = k
    have hQ : ∃ k, Q k := ⟨_, U, le_rfl, h0, hs, rfl⟩
    obtain ⟨U1, h1, h2, h3, h4⟩ := Nat.find_spec hQ
    have hirr : ∀ E : Submodule ℝ (EV n), E ≤ U1 → (∀ g ∈ G, ∀ x ∈ E, g x ∈ E) → E = ⊥ ∨ E = U1 := by
      intro E hE hEs
      by_cases hE0 : E = ⊥
      · exact Or.inl hE0
      · right
        have h5 : Nat.find hQ ≤ finrank ℝ E := Nat.find_min' hQ ⟨E, hE.trans h1, hE0, hEs, rfl⟩
        exact Submodule.eq_of_le_of_finrank_le hE (h4.trans_le h5)
    have h6 : U1 ⊔ U1ᗮ ⊓ U = U := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection h1
    have h7 : finrank ℝ (U1ᗮ ⊓ U : Submodule ℝ (EV n)) ≤ N := by
      have h8 : U1ᗮ ⊓ U < U := by
        refine lt_of_le_of_ne inf_le_right fun h => h2 ?_
        have : U1 ≤ U1ᗮ := h1.trans (h ▸ inf_le_left)
        rw [eq_bot_iff, ← Submodule.inf_orthogonal_eq_bot U1]; exact le_inf le_rfl this
      have := Submodule.finrank_lt_finrank_of_lt h8
      omega
    obtain ⟨k, V, v1, v2, v3, v4, v5⟩ := ih _ h7 fun g hg x hx => ⟨stable_orth G h3 g hg x hx.1, hs g hg x hx.2⟩
    have hV : ∀ a, U1 ⟂ V a := fun a => by
      have : V a ≤ U1ᗮ := (le_iSup V a).trans (v5.le.trans inf_le_left)
      exact Submodule.IsOrtho.symm this
    refine ⟨k + 1, Fin.cons U1 V, ?_, ?_, ?_, ?_, ?_⟩
    · intro a; refine Fin.cases ?_ (fun i => ?_) a
      · exact h3
      · exact v1 i
    · intro a; refine Fin.cases ?_ (fun i => ?_) a
      · exact h2
      · exact v2 i
    · intro a; refine Fin.cases ?_ (fun i => ?_) a
      · exact hirr
      · exact v3 i
    · intro a b; refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
      · intro h; exact absurd rfl h
      · intro _; exact hV j
      · intro _; exact (hV i).symm
      · intro h; exact v4 i j fun h' => h (by rw [h'])
    · rw [iSup_fin_succ_aux V U1, v5]; exact h6

theorem exists_decomp : ∃ (k : ℕ) (V : Fin k → Submodule ℝ (EV n)), IsDecomp G V := by
  have hs : ∀ g ∈ G, ∀ x ∈ fixedSpace G, g x ∈ fixedSpace G := fun g hg x hx => by rw [hx g hg]; exact hx
  obtain ⟨k, V, v1, v2, v3, v4, v5⟩ := decomp_aux G _ (fixedSpace G)ᗮ le_rfl (stable_orth G hs)
  refine ⟨k, V, v1, v2, v3, v4, fun a => (le_iSup V a).trans v5.le, ?_⟩
  rw [v5]; exact Submodule.sup_orthogonal_of_hasOrthogonalProjection
end K7part

section K8part
section quad
variable {n : ℕ} [Nontrivial (EV n)] {G : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)}

/-- a real symmetric matrix that commutes with an irreducible group is a scalar -/
theorem real_scalar (hirr : ∀ E : Submodule ℝ (EV n), (∀ g ∈ G, ∀ x ∈ E, g x ∈ E) → E = ⊥ ∨ E = ⊤) {S : Matrix (Fin n) (Fin n) ℝ} (h1 : Sᵀ = S)
    (h2 : ∀ g ∈ G, NCL.mat g * S = S * NCL.mat g) : ∃ c : ℝ, S = c • 1 := by
  let T : EV n →ₗ[ℝ] EV n := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap ∘ₗ Matrix.toLin' S ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
  have hT : ∀ x, (T x).ofLp = S *ᵥ x.ofLp := fun x => rfl
  have hs : T.IsSymmetric := fun x y => by
    rw [NCL.inner_dot, NCL.inner_dot, hT, hT, dotProduct_mulVec, ← mulVec_transpose, h1]
  have h3 := hs.hasEigenvalue_iSup_of_finiteDimensional
  set c := (⨆ x : { x : EV n // x ≠ 0 }, RCLike.re ⟪T x, x⟫ / ‖(x : EV n)‖ ^ 2 : ℝ)
  have h4 : ∀ x, x ∈ End.eigenspace T c ↔ T x = c • x := fun x => End.mem_eigenspace_iff
  have h5 := hirr (End.eigenspace T c) fun g hg x hx => by
    rw [h4] at hx ⊢
    refine WithLp.ofLp_injective 2 ?_
    rw [hT, ← NCL.mat_ofLp, mulVec_mulVec, ← h2 g hg, ← mulVec_mulVec, ← hT, hx, WithLp.ofLp_smul, WithLp.ofLp_smul, mulVec_smul, NCL.mat_ofLp]
  have h6 : End.eigenspace T c = ⊤ := h5.resolve_left h3
  refine ⟨c, NCL.mext fun x => ?_⟩
  rw [← hT, (h4 x).mp (h6 ▸ Submodule.mem_top), smul_mulVec, one_mulVec]; rfl

/-- the polynomial `(x, x)/2` -/
noncomputable def Nq (n : ℕ) : MvPolynomial (Fin n) ℂ := ∑ i, C (1 / 2 : ℂ) * (X i * X i)

theorem quad_unique (hirr : ∀ E : Submodule ℝ (EV n), (∀ g ∈ G, ∀ x ∈ E, g x ∈ E) → E = ⊥ ∨ E = ⊤) {f : MvPolynomial (Fin n) ℂ}
    (hf : f.IsHomogeneous 2) (hi : ∀ g ∈ G, ∀ x, eval (NCL.cmat g *ᵥ x) f = eval x f) : ∃ c : ℂ, f = C c * Nq n := by
  set S := NCL.hs f with hS
  have hg : ∀ x, NCL.Dat.grad f x = S *ᵥ x := fun x => by
    funext s
    obtain ⟨a, ha⟩ := NCL.lin_form (hf.pderiv (i := s))
    have h1 : ∀ t, S s t = a t := fun t => by
      rw [hS, NCL.hs, of_apply, NCL.Dat.grad, ha, map_sum, map_sum, Finset.sum_eq_single t]
      · simp [pderiv_C_mul]
      · intro j _ hj; rw [pderiv_C_mul, pderiv_X_of_ne hj]; simp
      · simp
    rw [NCL.Dat.grad, ha, mulVec, dotProduct, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [h1, map_mul, eval_C, eval_X]
  have hc : ∀ g ∈ G, NCL.cmat g * S = S * NCL.cmat g := fun g hg' => by
    have h1 := NCL.hs_sub (NCL.cmat g) f
    rw [show NCL.sub (NCL.cmat g) f = f from NCL.pext fun x => by rw [NCL.eval_sub]; exact hi g hg' x] at h1
    have h2 : NCL.cmat g * (NCL.cmat g)ᵀ = 1 := by
      have e1 : (NCL.mat g)ᵀ * NCL.mat g = 1 := by
        refine NCL.mext fun x => ?_
        refine dotProduct_eq _ _ fun y => ?_
        rw [← mulVec_mulVec, one_mulVec, mulVec_transpose, ← dotProduct_mulVec]
        rw [show y = (WithLp.toLp 2 y).ofLp from rfl, NCL.mat_ofLp, NCL.mat_ofLp, ← NCL.inner_dot, ← NCL.inner_dot, LinearIsometryEquiv.inner_map_map]
      have e2 := mul_eq_one_comm.mp e1
      rw [NCL.cmat, ← transpose_map, ← Matrix.map_mul, e2]; simp
    rw [← hS] at h1
    conv_lhs => rw [h1]
    rw [← mul_assoc, ← mul_assoc, h2, one_mul]
  have hsy : Sᵀ = S := NCL.hs_symm f
  obtain ⟨a, ha⟩ := real_scalar hirr (S := S.map Complex.re) (by rw [← transpose_map, hsy]) fun g hg' => by
    ext i j
    have := congrArg Complex.re (congrFun (congrFun (hc g hg') i) j)
    simpa [Matrix.mul_apply, NCL.cmat] using this
  obtain ⟨b, hb⟩ := real_scalar hirr (S := S.map Complex.im) (by rw [← transpose_map, hsy]) fun g hg' => by
    ext i j
    have := congrArg Complex.im (congrFun (congrFun (hc g hg') i) j)
    simpa [Matrix.mul_apply, NCL.cmat] using this
  have hS' : S = (a + b * Complex.I : ℂ) • 1 := by
    ext i j
    have h1 := congrFun (congrFun ha i) j
    have h2 := congrFun (congrFun hb i) j
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at h1 h2 ⊢
    rw [← Complex.re_add_im (S i j), h1, h2]
    split_ifs <;> simp
  refine ⟨a + b * Complex.I, NCL.pext fun x => ?_⟩
  have h1 := NCL.Dat.euler_eval hf x
  rw [hg, hS', smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at h1
  rw [map_mul, eval_C, Nq, NCL.quad]
  push_cast at h1
  linear_combination (-1/2 : ℂ) * h1
end quad

set_option maxHeartbeats 1600000 in
/-- basic invariants of an irreducible group without fixed vectors, in the printed normal form -/
theorem normal_basic {m : ℕ} (G : Subgroup (EV (m + 1) ≃ₗᵢ[ℝ] EV (m + 1))) [Finite G] (hG : Subgroup.closure {g | g ∈ G ∧ NCCount.IsRefl g} = G)
    (hirr : ∀ E : Submodule ℝ (EV (m + 1)), (∀ g ∈ G, ∀ x ∈ E, g x ∈ E) → E = ⊥ ∨ E = ⊤) (hfix : ∀ x : EV (m + 1), (∀ g ∈ G, g x = x) → x = 0) :
    ∃ p d, NCL.BasicInv G p d ∧ (∀ x, eval x (p 0) = (x ⬝ᵥ x) / 2) ∧ d 0 = 2 ∧ (∀ l, l ≠ 0 → 2 < d l) ∧ Monotone d := by
  classical
  haveI : Nontrivial (EV (m + 1)) := inferInstance
  obtain ⟨p, d, h⟩ := chev G hG
  have hfixC : ∀ z : Fin (m + 1) → ℂ, (∀ g ∈ G, NCL.cmat g *ᵥ z = z) → z = 0 := fun z hz => by
    have h1 : ∀ y : Fin (m + 1) → ℝ, (∀ g ∈ G, NCL.mat g *ᵥ y = y) → y = 0 := fun y hy => by
      have := hfix (WithLp.toLp 2 y) fun g hg => WithLp.ofLp_injective 2 (by rw [← NCL.mat_ofLp]; exact hy g hg)
      exact congrArg WithLp.ofLp this
    rw [NCL.re_im z, h1 _ fun g hg => ((NCL.cmat_ri _ _).mp (hz g hg)).1, h1 _ fun g hg => ((NCL.cmat_ri _ _).mp (hz g hg)).2]; funext i; simp [NCL.cr]
  have d2 : ∀ j, 2 ≤ d j := fun j => by
    by_contra hlt
    have h1 : d j = 1 := by have := h.pos j; omega
    obtain ⟨a, ha⟩ := NCL.lin_form (h1 ▸ h.hom j)
    have h2 : ∀ x, eval x (p j) = a ⬝ᵥ x := fun x => by rw [ha]; simp [dotProduct]
    have h5 : ∀ g ∈ G, NCL.cmat g *ᵥ a = a := fun g hg => by
      have h3 : ∀ x, (NCL.cmat g)ᵀ *ᵥ a ⬝ᵥ x = a ⬝ᵥ x := fun x => by
        rw [← h2 x, ← h.inv g hg x j, h2, dotProduct_mulVec, ← mulVec_transpose]
      have h4 : (NCL.cmat g)ᵀ *ᵥ a = a := dotProduct_eq _ _ h3
      have ho : NCL.cmat g * (NCL.cmat g)ᵀ = 1 := by
        have e1 : (NCL.mat g)ᵀ * NCL.mat g = 1 := by
          refine NCL.mext fun x => ?_
          refine dotProduct_eq _ _ fun y => ?_
          rw [← mulVec_mulVec, one_mulVec, mulVec_transpose, ← dotProduct_mulVec]
          rw [show y = (WithLp.toLp 2 y).ofLp from rfl, NCL.mat_ofLp, NCL.mat_ofLp, ← NCL.inner_dot, ← NCL.inner_dot, LinearIsometryEquiv.inner_map_map]
        have e2 := mul_eq_one_comm.mp e1
        rw [NCL.cmat, ← transpose_map, ← Matrix.map_mul, e2]; simp
      conv_lhs => rw [← h4, mulVec_mulVec, ho, one_mulVec]
    have h7 : p j = 0 := by rw [ha, hfixC a h5]; simp
    exact h.alg.ne_zero j h7
  have hNi : ∀ g ∈ G, ∀ x, eval (NCL.cmat g *ᵥ x) (Nq (m + 1)) = eval x (Nq (m + 1)) := fun g _ x => by
    have e1 : (NCL.cmat g)ᵀ * NCL.cmat g = 1 := by
      have e1 : (NCL.mat g)ᵀ * NCL.mat g = 1 := by
        refine NCL.mext fun x => ?_
        refine dotProduct_eq _ _ fun y => ?_
        rw [← mulVec_mulVec, one_mulVec, mulVec_transpose, ← dotProduct_mulVec]
        rw [show y = (WithLp.toLp 2 y).ofLp from rfl, NCL.mat_ofLp, NCL.mat_ofLp, ← NCL.inner_dot, ← NCL.inner_dot, LinearIsometryEquiv.inner_map_map]
      rw [NCL.cmat, ← transpose_map, ← Matrix.map_mul, e1]; simp
    rw [Nq, NCL.quad, NCL.quad, dotProduct_mulVec, vecMul_mulVec, e1, vecMul_one]
  have hNh : (Nq (m + 1)).IsHomogeneous 2 := NCL.quad_hom _
  have hN0 : Nq (m + 1) ≠ 0 := fun h0 => by
    have := NCL.quad (m + 1) (Pi.single 0 1)
    rw [← Nq, h0] at this; simp at this
  -- a degree two exists
  obtain ⟨q, hq⟩ := h.gen (Nq (m + 1)) hNi
  have h1 := NCL.quad_span h.hom d2 q
  rw [← hq, homogeneousComponent_of_mem hNh, if_pos rfl] at h1
  obtain ⟨j0, hj0⟩ : ∃ j, d j = 2 := by
    by_contra hcon; push Not at hcon
    haveI : IsEmpty {j // d j = 2} := ⟨fun j => hcon j.1 j.2⟩
    rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at h1
    exact hN0 h1
  have hsc : ∀ j, d j = 2 → ∃ c : ℂ, c ≠ 0 ∧ p j = C c * Nq (m + 1) := fun j hj => by
    obtain ⟨c, hc⟩ := quad_unique hirr (hj ▸ h.hom j) (fun g hg x => h.inv g hg x j)
    refine ⟨c, fun h0 => h.alg.ne_zero j ?_, hc⟩
    rw [hc, h0]; simp
  have huniq : ∀ j, d j = 2 → j = j0 := fun j hj => by
    by_contra hne
    obtain ⟨c, hc0, hc⟩ := hsc j hj
    obtain ⟨c', hc0', hc'⟩ := hsc j0 hj0
    have h2 := (algebraicIndependent_iff.mp h.alg) (C c' * X j - C c * X j0) (by
      simp only [map_sub, map_mul, aeval_X, aeval_C, algebraMap_eq, hc, hc']; ring)
    have h3 := congrArg (eval (Pi.single j 1)) h2
    simp [Pi.single_eq_of_ne (Ne.symm hne)] at h3
    exact hc0' h3
  -- sort
  let σ := Tuple.sort d
  have hmono : Monotone (d ∘ σ) := Tuple.monotone_sort d
  have hσ0 : σ 0 = j0 := by
    refine huniq _ (le_antisymm ?_ (d2 _))
    have := hmono (Fin.zero_le (σ.symm j0))
    simpa [hj0] using this
  obtain ⟨c, hc0, hc⟩ := hsc j0 hj0
  let u : Fin (m + 1) → ℂ := fun l => if l = 0 then c⁻¹ else 1
  have hu : ∀ l, u l ≠ 0 := fun l => by simp only [u]; split_ifs; exacts [inv_ne_zero hc0, one_ne_zero]
  let ψ : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ := aeval fun l => C (u l) * X (σ l)
  let ψ' : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ := aeval fun j => C (u (σ.symm j))⁻¹ * X (σ.symm j)
  have hψ : ψ'.comp ψ = AlgHom.id ℂ _ := by
    ext1 l
    simp only [AlgHom.comp_apply, ψ, ψ', aeval_X, map_mul, aeval_C, algebraMap_eq, Equiv.symm_apply_apply, AlgHom.id_apply]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ (hu l), C_1, one_mul]
  have hψ2 : ψ.comp ψ' = AlgHom.id ℂ _ := by
    ext1 l
    simp only [AlgHom.comp_apply, ψ, ψ', aeval_X, map_mul, aeval_C, algebraMap_eq, Equiv.apply_symm_apply, AlgHom.id_apply]
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ (hu _), C_1, one_mul]
  let p' : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℂ := fun l => C (u l) * p (σ l)
  have hp' : (aeval p' : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] _) = (aeval p).comp ψ := by
    ext1 l
    simp only [AlgHom.comp_apply, ψ, p', aeval_X, map_mul, aeval_C, algebraMap_eq]
  refine ⟨p', d ∘ σ, ⟨fun j => ?_, fun j => h.pos _, fun g hg x j => ?_, ?_, fun f hf => ?_⟩, fun x => ?_, ?_, fun l hl => ?_, hmono⟩
  · have := (isHomogeneous_C (Fin (m + 1)) (u j)).mul (h.hom (σ j))
    rwa [zero_add] at this
  · simp only [p', map_mul, eval_C]; rw [h.inv g hg]
  · have i1 : Function.Injective (aeval p : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] _) := algebraicIndependent_iff_injective_aeval.mp h.alg
    have i2 : Function.Injective ψ := fun q q' hqq => by
      have e : ∀ q, ψ' (ψ q) = q := fun q => congrArg (fun φ : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] _ => φ q) hψ
      rw [← e q, hqq, e]
    have i3 : Function.Injective (aeval p' : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] _) := by
      rw [hp', AlgHom.coe_comp]; exact i1.comp i2
    exact algebraicIndependent_iff_injective_aeval.mpr i3
  · obtain ⟨q, rfl⟩ := h.gen f hf
    refine ⟨ψ' q, ?_⟩
    rw [hp']
    have := congrArg (fun φ : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] _ => aeval p (φ q)) hψ2
    simpa using this.symm
  · simp only [p', u, if_true, hσ0, hc]
    rw [map_mul, map_mul, eval_C, eval_C, Nq, NCL.quad, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
  · simp only [Function.comp_apply, hσ0, hj0]
  · have h2 := d2 (σ l)
    have h3 : d (σ l) ≠ 2 := fun h3 => hl (σ.injective (by rw [hσ0, huniq _ h3]))
    simp only [Function.comp_apply]; omega
end K8part

section K9part
section rect
variable {n n' : ℕ}
noncomputable def rm (A : EV n →ₗ[ℝ] EV n') : Matrix (Fin n') (Fin n) ℝ :=
  LinearMap.toMatrix' ((WithLp.linearEquiv 2 ℝ (Fin n' → ℝ)).toLinearMap ∘ₗ A ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap)
theorem rm_mulVec (A : EV n →ₗ[ℝ] EV n') (x : EV n) : rm A *ᵥ x.ofLp = (A x).ofLp := by
  rw [rm, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl
noncomputable def rc (A : EV n →ₗ[ℝ] EV n') : Matrix (Fin n') (Fin n) ℂ := (rm A).map (algebraMap ℝ ℂ)
theorem rc_cr (A : EV n →ₗ[ℝ] EV n') (x : EV n) : rc A *ᵥ NCL.cr x.ofLp = NCL.cr (A x).ofLp := by
  rw [← rm_mulVec]; funext i; simp [rc, NCL.cr, mulVec, dotProduct]
theorem cplx_ext {k : ℕ} {A A' : Matrix (Fin k) (Fin n) ℂ} (h : ∀ x : EV n, A *ᵥ NCL.cr x.ofLp = A' *ᵥ NCL.cr x.ofLp) : A = A' := by
  refine Matrix.mulVec_injective (funext fun x => ?_)
  rw [NCL.re_im x, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, h (WithLp.toLp 2 (NCL.re' x)), h (WithLp.toLp 2 (NCL.im' x))]
end rect

section transfer
variable {n m : ℕ} {G : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {V : Submodule ℝ (EV n)}

theorem root_dich (hs : ∀ g ∈ G, ∀ x ∈ V, g x ∈ V) {s : EV n ≃ₗᵢ[ℝ] EV n} (hsG : s ∈ G) {β : EV n} (hβ : NCCount.IsReflIn β s) : β ∈ V ∨ β ∈ Vᗮ := by
  by_cases h : ∀ v ∈ V, ⟪v, β⟫ = 0
  · exact Or.inr ((Submodule.mem_orthogonal V β).mpr h)
  · left
    push Not at h
    obtain ⟨v, hv, hvβ⟩ := h
    have h1 := V.sub_mem hv (hs s hsG v hv)
    rw [hβ.2, sub_sub_cancel] at h1
    have hb : ⟪β, β⟫ ≠ 0 := fun h => hβ.1 (inner_self_eq_zero.mp h)
    have h2 : 2 * ⟪β, v⟫ / ⟪β, β⟫ ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero (by rwa [real_inner_comm])) hb
    have := V.smul_mem (2 * ⟪β, v⟫ / ⟪β, β⟫)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at this

/-- restriction of the group to a stable subspace -/
noncomputable def res (hs : ∀ g ∈ G, ∀ x ∈ V, g x ∈ V) : G →* (V ≃ₗᵢ[ℝ] V) where
  toFun g :=
    { toFun := fun x => ⟨g.1 x, hs g.1 g.2 x x.2⟩
      invFun := fun x => ⟨(g⁻¹ : G).1 x, hs _ (g⁻¹ : G).2 x x.2⟩
      left_inv := fun x => Subtype.ext (by change (g.1⁻¹ * g.1) x.1 = x; rw [inv_mul_cancel]; rfl)
      right_inv := fun x => Subtype.ext (by change (g.1 * g.1⁻¹) x.1 = x; rw [mul_inv_cancel]; rfl)
      map_add' := fun x y => Subtype.ext (map_add g.1 _ _)
      map_smul' := fun c x => Subtype.ext (map_smul g.1 c _)
      norm_map' := fun x => g.1.norm_map x }
  map_one' := rfl
  map_mul' g h := rfl

theorem transfer (hd : finrank ℝ V = m + 1) (hs : ∀ g ∈ G, ∀ x ∈ V, g x ∈ V) [Finite G] (hG : Subgroup.closure {g | g ∈ G ∧ NCCount.IsRefl g} = G)
    (hirr : ∀ E : Submodule ℝ (EV n), E ≤ V → (∀ g ∈ G, ∀ x ∈ E, g x ∈ E) → E = ⊥ ∨ E = V) (hfix : V ⟂ fixedSpace G) :
    ∃ (f : Fin (m + 1) → MvPolynomial (Fin n) ℂ) (d : Fin (m + 1) → ℕ),
      (∀ l x, eval (comp V x) (f l) = eval x (f l)) ∧ (∀ l, (f l).IsHomogeneous (d l)) ∧ (∀ g ∈ G, ∀ x l, eval (gx g x) (f l) = eval x (f l)) ∧
      AlgebraicIndependent ℂ f ∧
      (∀ q : MvPolynomial (Fin n) ℂ, (∀ x, eval (comp V x) q = eval x q) → (∀ g ∈ G, ∀ x, eval (gx g x) q = eval x q) →
        ∃ t : MvPolynomial (Fin (m + 1)) ℂ, q = aeval f t) ∧
      (∀ x, eval x (f 0) = (comp V x ⬝ᵥ comp V x) / 2) ∧ d 0 = 2 ∧ (∀ l, l ≠ 0 → 2 < d l) ∧ Monotone d := by
  classical
  let φ : V ≃ₗᵢ[ℝ] EV (m + 1) := ((stdOrthonormalBasis ℝ V).reindex (finCongr hd)).repr
  let a : EV n →ₗ[ℝ] EV (m + 1) := φ.toLinearEquiv.toLinearMap ∘ₗ (V.orthogonalProjection : EV n →ₗ[ℝ] V)
  let b : EV (m + 1) →ₗ[ℝ] EV n := V.subtype ∘ₗ φ.symm.toLinearEquiv.toLinearMap
  have hbV : ∀ z, b z ∈ V := fun z => (φ.symm z).2
  have hba : ∀ x, b (a x) = V.starProjection x := fun x => by
    change ((φ.symm (φ (V.orthogonalProjection x)) : V) : EV n) = _
    rw [LinearIsometryEquiv.symm_apply_apply]; rfl
  have hab : ∀ z, a (b z) = z := fun z => by
    change φ (V.orthogonalProjection ((φ.symm z : V) : EV n)) = z
    rw [Submodule.orthogonalProjection_mem_subspace_eq_self, LinearIsometryEquiv.apply_symm_apply]
  have hbiso : ∀ z w, ⟪b z, b w⟫ = ⟪z, w⟫ := fun z w => by
    change ⟪(φ.symm z : V), φ.symm w⟫ = _
    exact φ.symm.inner_map_map z w
  have hadj : ∀ x z, ⟪a x, z⟫ = ⟪x, b z⟫ := fun x z => by
    rw [← hbiso, hba, Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr (hbV z)]
  let ψ : G →* (EV (m + 1) ≃ₗᵢ[ℝ] EV (m + 1)) :=
    { toFun := fun g => φ.symm.trans ((res hs g).trans φ)
      map_one' := LinearIsometryEquiv.ext fun z => by
        change φ (res hs 1 (φ.symm z)) = z
        rw [map_one]; exact φ.apply_symm_apply z
      map_mul' := fun g h => LinearIsometryEquiv.ext fun z => by
        change φ (res hs (g * h) (φ.symm z)) = φ (res hs g (φ.symm (φ (res hs h (φ.symm z)))))
        rw [map_mul, φ.symm_apply_apply]; rfl }
  have hψb : ∀ (g : G) z, b (ψ g z) = g.1 (b z) := fun g z => by
    change ((φ.symm (φ (res hs g (φ.symm z))) : V) : EV n) = _
    rw [φ.symm_apply_apply]; rfl
  have hbinj : Function.Injective b := fun z w h => by rw [← hab z, h, hab]
  have hψa : ∀ (g : G) x, a (g.1 x) = ψ g (a x) := fun g x => hbinj (by
    rw [hψb, hba, hba]
    refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hs _ g.2 _ (Submodule.starProjection_apply_mem V x)) fun w hw => ?_)
    rw [← map_sub]
    exact Submodule.inner_left_of_mem_orthogonal hw (stable_orth G hs g.1 g.2 _ (Submodule.sub_starProjection_mem_orthogonal x)))
  let G' := ψ.range
  have hmem : ∀ g : G, ψ g ∈ G' := fun g => ⟨g, rfl⟩
  haveI : Finite G' := Finite.of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective
  have hgen : Subgroup.closure {g | g ∈ G' ∧ NCCount.IsRefl g} = G' := by
    refine le_antisymm ((Subgroup.closure_le _).mpr fun g hg => hg.1) ?_
    rintro _ ⟨g, rfl⟩
    have h1 : ∀ x (hx : x ∈ Subgroup.closure {g | g ∈ G ∧ NCCount.IsRefl g}), ∃ h : x ∈ G, ψ ⟨x, h⟩ ∈ Subgroup.closure {g | g ∈ G' ∧ NCCount.IsRefl g} := by
      intro x hx
      induction hx using Subgroup.closure_induction with
      | mem s hs' =>
        obtain ⟨hsG, β, hβ⟩ := hs'
        refine ⟨hsG, ?_⟩
        have hb : ⟪β, β⟫ ≠ 0 := fun h => hβ.1 (inner_self_eq_zero.mp h)
        rcases root_dich hs hsG hβ with h | h
        · refine Subgroup.subset_closure ⟨hmem _, a β, ?_, fun z => ?_⟩
          · intro h0
            apply hβ.1
            have := hba β
            rw [h0, map_zero, Submodule.starProjection_eq_self_iff.mpr h] at this; exact this.symm
          · apply hbinj
            have h2 : b (a β) = β := by rw [hba, Submodule.starProjection_eq_self_iff.mpr h]
            rw [hψb, map_sub, map_smul, h2, hadj, hadj, h2]; exact hβ.2 _
        · have : ψ ⟨s, hsG⟩ = 1 := LinearIsometryEquiv.ext fun z => hbinj (by
            rw [hψb]
            change s (b z) = b z
            rw [hβ.2, Submodule.inner_left_of_mem_orthogonal (hbV z) h]; simp)
          rw [this]; exact Subgroup.one_mem _
      | one => exact ⟨G.one_mem, by rw [show (⟨1, G.one_mem⟩ : G) = 1 from rfl, map_one]; exact Subgroup.one_mem _⟩
      | mul u v _ _ ha hb =>
        obtain ⟨a1, a2⟩ := ha; obtain ⟨b1, b2⟩ := hb
        exact ⟨G.mul_mem a1 b1, by rw [show (⟨u * v, G.mul_mem a1 b1⟩ : G) = ⟨u, a1⟩ * ⟨v, b1⟩ from rfl, map_mul]; exact Subgroup.mul_mem _ a2 b2⟩
      | inv u _ ha =>
        obtain ⟨a1, a2⟩ := ha
        exact ⟨G.inv_mem a1, by rw [show (⟨u⁻¹, G.inv_mem a1⟩ : G) = ⟨u, a1⟩⁻¹ from rfl, map_inv]; exact Subgroup.inv_mem _ a2⟩
    exact (h1 g.1 (by rw [hG]; exact g.2)).2
  have hirr' : ∀ E : Submodule ℝ (EV (m + 1)), (∀ g ∈ G', ∀ x ∈ E, g x ∈ E) → E = ⊥ ∨ E = ⊤ := fun E hE => by
    rcases hirr (E.map b) (by rintro _ ⟨z, -, rfl⟩; exact hbV z) (by
      rintro g hg _ ⟨z, hz, rfl⟩
      exact ⟨_, hE _ (hmem ⟨g, hg⟩) z hz, hψb ⟨g, hg⟩ z⟩) with h | h
    · left
      rw [eq_bot_iff]; intro z hz
      have h1 : b z ∈ E.map b := ⟨z, hz, rfl⟩
      rw [h, Submodule.mem_bot] at h1
      rw [Submodule.mem_bot]; exact hbinj (by rw [h1, map_zero])
    · right
      rw [eq_top_iff]; intro z _
      have h1 : b z ∈ E.map b := by rw [h]; exact hbV z
      obtain ⟨w, hw, hw'⟩ := h1
      rwa [← hbinj hw']
  have hfix' : ∀ z : EV (m + 1), (∀ g ∈ G', g z = z) → z = 0 := fun z hz => by
    have h1 : b z ∈ fixedSpace G := fun g hg => by rw [← hψb ⟨g, hg⟩, hz _ (hmem _)]
    have h2 : b z = 0 := inner_self_eq_zero (𝕜 := ℝ) |>.mp (hfix.inner_eq (hbV z) h1)
    exact hbinj (by rw [h2, map_zero])
  obtain ⟨p, d, hp, hquad, h2, hlt, hmono⟩ := normal_basic G' hgen hirr' hfix'
  -- complex matrices
  have cBA : rc b * rc a = qm V := cplx_ext fun x => by
    rw [← mulVec_mulVec, rc_cr, rc_cr, hba, qm, cm_cr, mtx_ofLp]; rfl
  have cAB : rc a * rc b = 1 := cplx_ext fun x => by rw [← mulVec_mulVec, rc_cr, rc_cr, hab, one_mulVec]
  have cT : (rc a)ᵀ = rc b := by
    have : (rm a)ᵀ = rm b := by
      refine Matrix.mulVec_injective (funext fun z => ?_)
      refine dotProduct_eq _ _ fun x => ?_
      rw [mulVec_transpose, ← dotProduct_mulVec, show x = (WithLp.toLp 2 x).ofLp from rfl, rm_mulVec, show z = (WithLp.toLp 2 z).ofLp from rfl, rm_mulVec,
        ← NCL.inner_dot, ← NCL.inner_dot, real_inner_comm, hadj, real_inner_comm]
    rw [rc, ← transpose_map, this]; rfl
  have cG : ∀ g : G, rc a * NCL.cmat g.1 = NCL.cmat (ψ g) * rc a := fun g => cplx_ext fun x => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, NCL.cmat_cr, NCL.mat_ofLp, rc_cr, rc_cr, NCL.cmat_cr, NCL.mat_ofLp, hψa]
  let sa : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ := aeval fun j => ∑ i, C (rc a j i) * X i
  let sb : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ := aeval fun j => ∑ i, C (rc b j i) * X i
  have hsa : ∀ q x, eval x (sa q) = eval (rc a *ᵥ x) q := fun q x => by
    simp only [sa, NCL.eval_aeval]; congr 2; funext j; simp [mulVec, dotProduct]
  have hsb : ∀ q x, eval x (sb q) = eval (rc b *ᵥ x) q := fun q x => by
    simp only [sb, NCL.eval_aeval]; congr 2; funext j; simp [mulVec, dotProduct]
  have hf : ∀ t, sa (aeval p t) = aeval (fun l => sa (p l)) t := fun t => by
    have : sa.comp (aeval p) = aeval fun l => sa (p l) := by ext1 l; simp
    exact congrArg (fun φ : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] _ => φ t) this
  have hP : ∀ x, rc a *ᵥ comp V x = rc a *ᵥ x := fun x => by
    rw [comp_eq, mulVec_mulVec, ← cBA, ← Matrix.mul_assoc, cAB, Matrix.one_mul]
  refine ⟨fun l => sa (p l), d, fun l x => ?_, fun l => ?_, fun g hg x l => ?_, ?_, fun q hq1 hq2 => ?_, fun x => ?_, h2, hlt, hmono⟩
  · rw [hsa, hsa, hP]
  · have h1 : ∀ j, (∑ i, C (rc a j i) * X i : MvPolynomial (Fin n) ℂ).IsHomogeneous 1 := fun j => IsHomogeneous.sum _ _ _ fun i _ => by
      have := (isHomogeneous_C (Fin n) (rc a j i)).mul (isHomogeneous_X ℂ i)
      rwa [zero_add] at this
    have h2 := (hp.hom l).aeval _ h1
    rw [one_mul] at h2; exact h2
  · rw [hsa, hsa, gx_eq, mulVec_mulVec, cG ⟨g, hg⟩, ← mulVec_mulVec]
    exact hp.inv _ (hmem _) _ l
  · refine AlgebraicIndependent.of_comp sb ?_
    have : (sb ∘ fun l => sa (p l)) = p := funext fun l => NCL.pext fun x => by
      rw [Function.comp_apply, hsb, hsa, mulVec_mulVec, cAB, one_mulVec]
    rw [this]; exact hp.alg
  · obtain ⟨t, ht⟩ := hp.gen (sb q) (by
      rintro _ ⟨g, rfl⟩ x
      rw [hsb, hsb]
      have h1 : rc b * NCL.cmat (ψ g) = NCL.cmat g.1 * rc b := cplx_ext fun z => by
        rw [← mulVec_mulVec, ← mulVec_mulVec, NCL.cmat_cr, NCL.mat_ofLp, rc_cr, rc_cr, NCL.cmat_cr, NCL.mat_ofLp, hψb]
      rw [mulVec_mulVec, h1, ← mulVec_mulVec, ← gx_eq]; exact hq2 g.1 g.2 _)
    refine ⟨t, ?_⟩
    rw [← hf, ← ht]
    refine NCL.pext fun x => ?_
    rw [hsa, hsb, mulVec_mulVec, cBA, ← comp_eq, hq1]
  · rw [hsa, hquad, comp_eq]
    congr 1
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, cT, cBA, dotProduct_mulVec, ← mulVec_transpose, qm_symm, mulVec_mulVec, qm_idem]
end transfer
end K9part

section K10part
variable {r : ℕ} {W : Subgroup (EV (r + 1) ≃ₗᵢ[ℝ] EV (r + 1))}

/-- basic invariants in the printed normal form exist -/
theorem exists_isBasic {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) : ∃ p d, IsBasic W p d := by
  haveI := hW.fin
  obtain ⟨p, d, h, h1, -, -, h2⟩ := normal_basic W hW.gen hW.irr fun x hx => NCL.cox_fix hc x (hx c.1 c.2)
  exact ⟨p, d, h.hom, h.pos, fun g hg x j => by rw [gx_eq]; exact h.inv g hg x j, h.alg, fun f hf => h.gen f fun g hg x => by rw [← gx_eq]; exact hf g hg x, h2, h1⟩

/-- local invariants exist at every point -/
theorem exists_system {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) [Fintype W] {D : NCL.Dat (Fin (r + 1)) W} (hρ : D.ρ = NCL.matH W)
    (y : Fin (r + 1) → ℂ) : ∃ (k : ℕ) (V : Fin k → Submodule ℝ (EV (r + 1))) (m : Fin k → ℕ) (f : ∀ a, Fin (m a + 1) → MvPolynomial (Fin (r + 1)) ℂ)
      (d : ∀ a, Fin (m a + 1) → ℕ) (F : ∀ a, Fin (m a + 1) → (Fin (r + 1) → ℂ) → ℂ), IsLocalSystem W D.p y V f d F := by
  obtain ⟨k, V, hV⟩ := exists_decomp (stab W y)
  have h1 : ∀ a, ∃ m, finrank ℝ (V a) = m + 1 := fun a => ⟨finrank ℝ (V a) - 1, by
    have : finrank ℝ (V a) ≠ 0 := fun h => hV.ne_bot a (Submodule.finrank_eq_zero.mp h)
    omega⟩
  choose m hm using h1
  have h2 : ∀ a, ∃ (f : Fin (m a + 1) → MvPolynomial (Fin (r + 1)) ℂ) (d : Fin (m a + 1) → ℕ), IsLocalBasic (stab W y) (V a) f d := fun a => by
    obtain ⟨f, d, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := transfer (hm a) (hV.stable a) (stab_gen hW hc y) (hV.irr a) (hV.orthFix a)
    refine ⟨f, d, hm a, e1, e2, fun g hg x l => e3 g hg.1 x l, e4, fun q hq1 hq2 => e5 q hq1 fun g hg x => ?_, e6, e7, e8, e9⟩
    have h3 := inv_of_factor (D := D) hρ (hV.stable a) hq1 hq2 ⟨g, hg.1⟩ ((mem_stab hρ _).mpr hg) x
    rwa [act_eq D hρ] at h3
  choose f d hb using h2
  have h3 : ∀ a l, ∃ F, IsDescent D.p y (f a l) F := fun a l => exists_descent hW hc hρ y (f_inv hρ hV hb a l)
  choose F hF using h3
  exact ⟨k, V, m, f, d, F, hV, hb, hF⟩

/-- Lemma 9.12 of the earlier paper on twisted integral duality with the objects that it names. -/
def UNIT_VI9KAP : Prop :=
  ∀ (r : ℕ) (W : Subgroup (EV (r + 1) ≃ₗᵢ[ℝ] EV (r + 1))) (c : W), NCCount.IsFinIrrRefl W → NCCount.IsCoxeterElt W c →
    -- the objects of the pencil exist
    (∃ p d B, IsBasic W p d ∧ IsGram p B) ∧
    ∀ p d B, IsBasic W p d → IsGram p B →
      -- the largest degree is `h`, the order of the Coxeter elements; `η(s)` is invertible
      d (Fin.last r) = orderOf c ∧ (∀ s, IsUnit (etaAt B s).det) ∧
      ∀ (s : Fin (r + 1) → ℂ) (z : ℂ), IsRoot B s z →
        -- `dp_1` has one component `κ` in `K`, there is a point over `s - z ε`, and it has local invariants
        (∃! κ, IsComponent B s z κ) ∧ (∃ y, piMap p y = s - z • eps) ∧
        ∀ y, piMap p y = s - z • eps →
          (∃ (k : ℕ) (V : Fin k → Submodule ℝ (EV (r + 1))) (m : Fin k → ℕ) (f : ∀ a, Fin (m a + 1) → MvPolynomial (Fin (r + 1)) ℂ)
            (e : ∀ a, Fin (m a + 1) → ℕ) (F : ∀ a, Fin (m a + 1) → (Fin (r + 1) → ℂ) → ℂ), IsLocalSystem W p y V f e F) ∧
          ∀ (k : ℕ) (V : Fin k → Submodule ℝ (EV (r + 1))) (m : Fin k → ℕ) (f : ∀ a, Fin (m a + 1) → MvPolynomial (Fin (r + 1)) ℂ)
            (e : ∀ a, Fin (m a + 1) → ℕ) (F : ∀ a, Fin (m a + 1) → (Fin (r + 1) → ℂ) → ℂ), IsLocalSystem W p y V f e F →
            -- the covectors `df_(α,l)` at `s - z ε` are a basis of `K`
            (LinearIndependent ℂ (fun i : (Σ a, Fin (m a + 1)) => dAt (F i.1 i.2) (s - z • eps)) ∧
              Submodule.span ℂ (Set.range fun i : (Σ a, Fin (m a + 1)) => dAt (F i.1 i.2) (s - z • eps)) = Kat B s z) ∧
            0 < k ∧
            -- Lemma 9.12
            ∀ κ, IsComponent B s z κ →
              (∃! C : ∀ a, Fin (m a + 1) → ℂ, κ = ∑ a, ∑ l, C a l • dAt (F a l) (s - z • eps)) ∧
              (∀ C : ∀ a, Fin (m a + 1) → ℂ, κ = ∑ a, ∑ l, C a l • dAt (F a l) (s - z • eps) →
                ∀ a, C a 0 = (orderOf c : ℂ) / (e a (Fin.last (m a)) : ℂ)) ∧
              κ ≠ 0

theorem unitProof_VI9KAP : UNIT_VI9KAP := by
  intro r W c hW hc
  haveI := hW.fin
  haveI := Fintype.ofFinite W
  refine ⟨?_, ?_⟩
  · obtain ⟨p, d, h⟩ := exists_isBasic hW hc
    obtain ⟨D, hρ, hp, -⟩ := exists_dat hW hc h
    obtain ⟨B, hB⟩ := exists_gram D hp
    exact ⟨p, d, B, h, hB⟩
  intro p d B h hB
  obtain ⟨D, hρ, hp, h1, hl, hh⟩ := exists_dat hW hc h
  have hK : ∀ s z, Kat B s z = D.K s z := K_eq D hp hl hB
  have hee : (D.e : Fin (r + 1) → ℂ) = eps := by rw [NCL.Dat.e, hl]; rfl
  refine ⟨(last_eq hW hc h).1, fun s => by rw [eta_eq D hp hl hB]; exact D.det_eta_unit s, fun s z hz => ⟨component D hp hl hB s z, ?_, fun y hy => ?_⟩⟩
  · obtain ⟨y, hy⟩ := D.P_surj (s - z • eps)
    exact ⟨y, by rw [← hy, P_eq D hp]⟩
  have hy' : D.P y = s - z • D.e := by rw [P_eq D hp, hy, hee]
  refine ⟨by obtain ⟨k, V, m, f, e, F, hS⟩ := exists_system hW hc hρ y; exact ⟨k, V, m, f, e, F, hp ▸ hS⟩, fun k V m f e F hS => ?_⟩
  have hd : ∀ a l, dAt (F a l) (s - z • eps) = D.lin y (f a l) := fun a l => by
    rw [← hy]; exact dAt_eq_lin D hp (f_inv hρ hS.dec hS.basic a l) (hS.desc a l)
  have hd' : (fun i : (Σ a, Fin (m a + 1)) => dAt (F i.1 i.2) (s - z • eps)) = fun i => D.lin y (f i.1 i.2) := funext fun i => hd _ _
  have hspan : Submodule.span ℂ (Set.range fun i : (Σ a, Fin (m a + 1)) => dAt (F i.1 i.2) (s - z • eps)) = Kat B s z := by
    rw [hd', hK]
    refine le_antisymm (Submodule.span_le.mpr ?_) fun b hb => ker_span hρ hS.dec hS.basic ((D.K_ker hy' b).mp hb)
    rintro _ ⟨i, rfl⟩
    exact (D.K_ker hy' _).mpr (lin_ker hρ hS.dec hS.basic i.1 i.2)
  have hind : LinearIndependent ℂ (fun i : (Σ a, Fin (m a + 1)) => dAt (F i.1 i.2) (s - z • eps)) := by
    rw [hd']; exact lin_indep hρ hS.dec hS.basic
  have hk : 0 < k := by
    by_contra h0
    have h0' : k = 0 := by omega
    subst h0'
    obtain ⟨a, ha, ha'⟩ := hz
    have h2 : a ∈ Kat B s z := by
      rw [Kat, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec, ha', sub_self]
    haveI : IsEmpty (Σ a : Fin 0, Fin (m a + 1)) := ⟨fun i => i.1.elim0⟩
    rw [← hspan, Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at h2
    exact ha h2
  refine ⟨⟨hind, hspan⟩, hk, fun κ hκ => ?_⟩
  have hval : ∀ C : ∀ a, Fin (m a + 1) → ℂ, κ = ∑ a, ∑ l, C a l • dAt (F a l) (s - z • eps) →
      ∀ a, C a 0 = (orderOf c : ℂ) / (e a (Fin.last (m a)) : ℂ) := fun C hC a => by
    rw [← hh]
    refine value hρ hS.dec hS.basic hy' (κ := κ) (fun b hb => ?_) C (by simpa only [hd] using hC) a
    have h3 := hκ.2
    simp only [hK] at h3
    exact kap_pair D h1 h3 hb
  have hex : ∃ C : ∀ a, Fin (m a + 1) → ℂ, κ = ∑ a, ∑ l, C a l • dAt (F a l) (s - z • eps) := by
    have h2 := hκ.1
    rw [← hspan] at h2
    obtain ⟨C, hC⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h2
    refine ⟨fun a l => C ⟨a, l⟩, ?_⟩
    rw [← hC, Fintype.sum_sigma]
  obtain ⟨C, hC⟩ := hex
  refine ⟨⟨C, hC, fun C' hC' => ?_⟩, hval, fun h0 => ?_⟩
  · beta_reduce at hC'
    have h2 : ∑ i : (Σ a, Fin (m a + 1)), (C' i.1 i.2 - C i.1 i.2) • dAt (F i.1 i.2) (s - z • eps) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [Fintype.sum_sigma, Fintype.sum_sigma, ← hC', ← hC, sub_self]
    have h3 := Fintype.linearIndependent_iff.mp hind (fun i => C' i.1 i.2 - C i.1 i.2) h2
    exact funext fun a => funext fun l => sub_eq_zero.mp (h3 ⟨a, l⟩)
  · have h2 := hval (fun _ _ => 0) (by rw [h0]; simp) ⟨0, hk⟩
    have h3 : (orderOf c : ℂ) ≠ 0 := by exact_mod_cast (orderOf_pos c).ne'
    have h4 : (e ⟨0, hk⟩ (Fin.last (m ⟨0, hk⟩)) : ℂ) ≠ 0 := by
      have := deg_ge (hS.basic ⟨0, hk⟩) (Fin.last _)
      exact_mod_cast (by omega : e ⟨0, hk⟩ (Fin.last (m ⟨0, hk⟩)) ≠ 0)
    exact div_ne_zero h3 h4 h2.symm
end K10part

theorem EV_bridge (n : ℕ) : VI9KAP.EV n = NCL.EV n := rfl

end VI9KAP
