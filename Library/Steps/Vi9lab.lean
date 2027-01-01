/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Ncfull
public import Library.Steps.Rhoint

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open MvPolynomial Module Matrix NCCount Filter Topology

namespace VI9LAB

/-! ### The setting of Subsections 9.4 to 9.6 of the earlier paper on twisted integral duality -/

/-- `ε = (0, ..., 0, 1)` in `ℂ^n` -/
def eps (n : ℕ) [NeZero n] : Fin n → ℂ := Pi.single ⊤ 1

/-- The basic invariants `p_1, ..., p_n` of `W` (indexed by `0, ..., n - 1`, the last index is `⊤`), of degrees `d_1 ≤ ... ≤ d_n`,
with `p_1 = (x,x)/2`, and the symmetric matrix `B` of polynomials on `ℂ^n` with `J J^t = B ∘ π`. -/
structure Inv {n : ℕ} [NeZero n] (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) where
  p : Fin n → MvPolynomial (Fin n) ℂ
  d : Fin n → ℕ
  B : Fin n → Fin n → MvPolynomial (Fin n) ℂ
  hom : ∀ j, (p j).IsHomogeneous (d j)
  inv : ∀ (w : W) (x : Fin n → ℂ) (j : Fin n), eval (C86.cM W w *ᵥ x) (p j) = eval x (p j)
  alg : AlgebraicIndependent ℂ p
  gen : ∀ f : MvPolynomial (Fin n) ℂ, (∀ (w : W) (x : Fin n → ℂ), eval (C86.cM W w *ᵥ x) f = eval x f) →
    ∃ q : MvPolynomial (Fin n) ℂ, f = aeval p q
  mono : Monotone d
  p_one : ∀ x : Fin n → ℂ, eval x (p 0) = (x ⬝ᵥ x) / 2
  B_pi : ∀ (x : Fin n → ℂ) (i j : Fin n),
    eval (fun k => eval x (p k)) (B i j) = ∑ s, eval x (pderiv s (p i)) * eval x (pderiv s (p j))

/-- the sector `Δ_j`, `2 π j / M < φ < 2 π (j+1) / M`, in the coordinate `w = log ϱ + i φ` of the universal cover of `ℂ ∖ {0}`,
so that `z = exp w` -/
def Sector (M : ℕ) (j : ℤ) : Set ℂ := {w | 2 * Real.pi * j / M < w.im ∧ w.im < 2 * Real.pi * (j + 1) / M}

/-- the part `ϱ > 1` of the universal cover together with all sectors `Δ_j` -/
def Dom (M : ℕ) : Set ℂ := {w | 0 < w.re} ∪ ⋃ j : ℤ, Sector M j

/-- `Σ = {0} ∪ {z : z^M = 1}` -/
def Sig (M : ℕ) : Set ℂ := {0} ∪ {z | z ^ M = 1}

namespace Inv
variable {n : ℕ} [NeZero n] {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} (I : Inv W)

/-- `π = (p_1, ..., p_n) : V_ℂ → ℂ^n` -/
noncomputable def pi (x : Fin n → ℂ) : Fin n → ℂ := fun j => eval x (I.p j)

/-- the matrix `B(s)` -/
noncomputable def Bm (s : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => eval s (I.B i j)

/-- the matrix `η(s)`, `η = ∂B/∂p_n` -/
noncomputable def eta (s : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => eval s (pderiv ⊤ (I.B i j))

/-- `U(s) = η(s)⁻¹ B(s)` -/
noncomputable def U (s : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := (I.eta s)⁻¹ * I.Bm s

/-- the roots of `s` are the eigenvalues of `U(s)` -/
def IsRoot (s : Fin n → ℂ) (z : ℂ) : Prop := Module.End.HasEigenvalue (I.U s).mulVecLin z

/-- all roots of `s` are in `Σ` -/
def Rooted (M : ℕ) (s : Fin n → ℂ) : Prop := ∀ z, I.IsRoot s z → z ∈ Sig M

/-- `𝓕`: the points `x` such that every root of `π(x)` is in `Σ` -/
def F (M : ℕ) : Set (Fin n → ℂ) := {x | I.Rooted M (I.pi x)}

/-- `e_c`: `c⁻¹ e_c = ζ e_c` with `ζ = exp(2 π i / h)`, scaled so that `π(e_c) = -ε`; `h` is the order of `c` -/
def IsEc (c : W) (e : Fin n → ℂ) : Prop :=
  C86.cM W c⁻¹ *ᵥ e = Complex.exp (2 * Real.pi * Complex.I / orderOf c) • e ∧ I.pi e = -eps n

/-- `ξ` is the lift `ξ_s` with its continuations `ξ^(j)` to the sectors `Δ_j`: it is continuous for `ϱ > 1` and on every `Δ_j`, it lifts
`z ↦ s - z ε`, and `ξ(z) = z^(1/h) (e_c + o(1))` for `ϱ → ∞`, locally uniformly in `φ` -/
def IsLift (c : W) (e : Fin n → ℂ) (M : ℕ) (s : Fin n → ℂ) (ξ : ℂ → Fin n → ℂ) : Prop :=
  ContinuousOn ξ (Dom M) ∧ (∀ w ∈ Dom M, I.pi (ξ w) = s - Complex.exp w • eps n) ∧
  ∀ A : ℝ, Tendsto (fun w => Complex.exp (-(w / orderOf c)) • ξ w) (comap Complex.re atTop ⊓ 𝓟 {w | |w.im| ≤ A}) (𝓝 e)

end Inv

section
variable {n : ℕ} (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)))

/-- `ξ^(j-1) = a ξ^(j)` across the ray `φ = 2 π j / M` for `ϱ < 1`: one continuous function on the two sectors with the ray between them
is `ξ^(j-1)` on `Δ_(j-1)` and `a ξ^(j)` on `Δ_j` -/
def IsJump (M : ℕ) (ξ : ℂ → Fin n → ℂ) (j : ℤ) (a : W) : Prop :=
  ∃ χ : ℂ → Fin n → ℂ,
    ContinuousOn χ {w | w.re < 0 ∧ 2 * Real.pi * (j - 1) / M < w.im ∧ w.im < 2 * Real.pi * (j + 1) / M} ∧
    (∀ w ∈ Sector M (j - 1), w.re < 0 → χ w = ξ w) ∧ (∀ w ∈ Sector M j, w.re < 0 → χ w = C86.cM W a *ᵥ ξ w)

/-- `Park_c(M)`: the tuples `(C; v_0, ..., v_M)` with `v_0 v_1 ⋯ v_M = c`, `Σ ℓ_T(v_i) = n` and `C ∈ W / W(v_0)`; `coset W u v` is `u W(v)`,
where `W(v)` is the group of the elements of `W` that fix every vector of `Fix(v)` -/
def ParkC (c : W) (M : ℕ) : Set (Set W × (Fin (M + 1) → W)) :=
  {a | (List.ofFn a.2).prod = c ∧ ∑ i, refLen W (a.2 i) = n ∧ ∃ u, a.1 = coset W u (a.2 0)}

/-- the action of `u ∈ W`: `u (C; v_0, ..., v_M) = (u C; v_0, ..., v_M)` -/
def actP (u : W) {M : ℕ} (a : Set W × (Fin (M + 1) → W)) : Set W × (Fin (M + 1) → W) := ({g | ∃ t ∈ a.1, g = u * t}, a.2)

/-- the generator `g (C; v_0, ..., v_M) = (C b⁻¹; b v_0 b⁻¹, b, v_1, ..., v_(M-1))`, `b = c v_M c⁻¹`, for `M = m + 1` -/
noncomputable def genP (c : W) {m : ℕ} (a : Set W × (Fin (m + 1 + 1) → W)) : Set W × (Fin (m + 1 + 1) → W) :=
  let b : W := c * a.2 (Fin.last (m + 1)) * c⁻¹
  ({g | ∃ t ∈ a.1, g = t * b⁻¹}, Fin.cons (b * a.2 0 * b⁻¹) (Fin.cons b fun i : Fin m => a.2 i.succ.castSucc))
end

namespace Inv
variable {n : ℕ} [NeZero n] {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} (I : Inv W)

/-- `v = (v_0; a_1, ..., a_M)` with the `a_j` of the jumps of `ξ_s` and `v_0 = c (a_1 ⋯ a_M)⁻¹` -/
def IsLab (c : W) (e : Fin n → ℂ) (M : ℕ) (s : Fin n → ℂ) (v : Fin (M + 1) → W) : Prop :=
  ∃ ξ, I.IsLift c e M s ξ ∧ (∀ i : Fin M, IsJump W M ξ ((i : ℤ) + 1) (v i.succ)) ∧ v 0 = c * (List.ofFn fun i : Fin M => v i.succ).prod⁻¹

open Classical in
/-- `lab(s)` -/
noncomputable def lab (c : W) (e : Fin n → ℂ) (M : ℕ) (s : Fin n → ℂ) : Fin (M + 1) → W :=
  if h : ∃ v, I.IsLab c e M s v then h.choose else fun _ => 1

/-- `x` is the limit of `ξ^(0)` for `ϱ → 0` -/
def IsPt (c : W) (e : Fin n → ℂ) (M : ℕ) (s : Fin n → ℂ) (x : Fin n → ℂ) : Prop :=
  ∃ ξ, I.IsLift c e M s ξ ∧ Tendsto ξ (comap Complex.re atBot ⊓ 𝓟 (Sector M 0)) (𝓝 x)

open Classical in

noncomputable def Pt (c : W) (e : Fin n → ℂ) (M : ℕ) (s : Fin n → ℂ) : Fin n → ℂ :=
  if h : ∃ x, I.IsPt c e M s x then h.choose else 0

/-- `Ψ(u W(v_0); v_0, ..., v_M) = u P_s`, where `lab(s) = (v_0; v_1, ..., v_M)` -/
def IsPsi (c : W) (e : Fin n → ℂ) (M : ℕ) (Ψ : Set W × (Fin (M + 1) → W) → Fin n → ℂ) : Prop :=
  ∀ (u : W) (v : Fin (M + 1) → W) (s : Fin n → ℂ), I.Rooted M s → I.lab c e M s = v → Ψ (coset W u (v 0), v) = C86.cM W u *ᵥ I.Pt c e M s

end Inv

/-- The clauses for `W`, the Coxeter element `c` and `M = m + 1`. -/
def Clauses {n : ℕ} [NeZero n] (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (c : W) (m : ℕ) : Prop :=
  -- the data exist
  (∃ (I : Inv W) (e : Fin n → ℂ), I.IsEc c e) ∧
  -- and for every choice of them:
  ∀ (I : Inv W) (e : Fin n → ℂ), I.IsEc c e →
    -- the second description of the roots
    (∀ (s : Fin n → ℂ) (z : ℂ), I.IsRoot s z ↔ ∃ x, I.pi x = s - z • eps n ∧ ∃ w : W, w ≠ 1 ∧ C86.cM W w *ᵥ x = x) ∧
    -- the lift, the jumps, the label and the point `P_s` exist and are unique
    (∀ s, I.Rooted (m + 1) s →
      (∃ ξ, I.IsLift c e (m + 1) s ξ ∧ (∀ ξ', I.IsLift c e (m + 1) s ξ' → Set.EqOn ξ' ξ (Dom (m + 1))) ∧
        ∀ j : ℤ, ∃! a : W, IsJump W (m + 1) ξ j a) ∧
      (I.IsLab c e (m + 1) s (I.lab c e (m + 1) s) ∧ ∀ v, I.IsLab c e (m + 1) s v → v = I.lab c e (m + 1) s) ∧
      (I.IsPt c e (m + 1) s (I.Pt c e (m + 1) s) ∧ ∀ x, I.IsPt c e (m + 1) s x → x = I.Pt c e (m + 1) s) ∧
      I.pi (I.Pt c e (m + 1) s) = s ∧
      (∀ w : W, C86.cM W w *ᵥ I.Pt c e (m + 1) s = I.Pt c e (m + 1) s ↔ w ∈ coset W 1 (I.lab c e (m + 1) s 0)) ∧
      (List.ofFn (I.lab c e (m + 1) s)).prod = c ∧ ∑ i, refLen W (I.lab c e (m + 1) s i) = n) ∧
    -- Lemma 9.20
    (∀ s s', I.Rooted (m + 1) s → I.Rooted (m + 1) s' → I.lab c e (m + 1) s = I.lab c e (m + 1) s' → s = s') ∧
    -- Lemma 9.21
    (∀ v : Fin (m + 1 + 1) → W, (List.ofFn v).prod = c → ∑ i, refLen W (v i) = n →
      ∃ s, I.Rooted (m + 1) s ∧ I.lab c e (m + 1) s = v) ∧
    -- Proposition 9.22
    (∃ Ψ, I.IsPsi c e (m + 1) Ψ) ∧
    ∀ Ψ, I.IsPsi c e (m + 1) Ψ →
      Set.BijOn Ψ (ParkC W c (m + 1)) (I.F (m + 1)) ∧
      (∀ u : W, ∀ a ∈ ParkC W c (m + 1), actP W u a ∈ ParkC W c (m + 1) ∧ Ψ (actP W u a) = C86.cM W u *ᵥ Ψ a) ∧
      ∀ a ∈ ParkC W c (m + 1), genP W c a ∈ ParkC W c (m + 1) ∧
        Ψ (genP W c a) = Complex.exp (2 * Real.pi * Complex.I / (((m + 1 : ℕ) : ℂ) * orderOf c)) • Ψ a

/-- **Lemma 9.20, Lemma 9.21 and Proposition 9.22 of the earlier paper on twisted integral duality**, for every finite irreducible real reflection group `W` of rank `n`,
every Coxeter element `c` and every `M = m + 1 ≥ 1`. -/
def Statement : Prop :=
  ∀ (n : ℕ) [NeZero n] (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (c : W) (m : ℕ),
    IsFinIrrRefl W → IsCoxeterElt W c → Clauses W c m

section link
set_option linter.unusedSectionVars false
open NCL NCL.Dat
variable {n : ℕ} [NeZero n] {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}

theorem Inv.d_zero (I : Inv W) : I.d 0 = 2 := by
  have h1 := NCL.Dat.hom_eval (I.hom 0) 2 (Pi.single 0 1)
  rw [I.p_one, I.p_one] at h1
  have h2 : ((Pi.single 0 1 : Fin n → ℂ) ⬝ᵥ Pi.single 0 1) = 1 := by simp
  rw [smul_dotProduct, dotProduct_smul, h2] at h1
  have h3 : (2 : ℂ) ^ I.d 0 = 2 ^ 2 := by
    simp only [smul_eq_mul, mul_one] at h1
    linear_combination -2 * h1
  exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h3)

theorem Inv.basic (I : Inv W) : BasicInv W I.p I.d where
  hom := I.hom
  pos j := lt_of_lt_of_le (by rw [I.d_zero]; norm_num) (I.mono (Fin.zero_le j))
  inv g hg x j := by have := I.inv ⟨g, hg⟩ x j; rwa [C86.cM_eq] at this
  alg := I.alg
  gen f hf := I.gen f fun w x => by rw [C86.cM_eq]; exact hf w.1 w.2 x

/-- `e_c = g v_1` for a `g` that commutes with `c` -/
structure Link (I : Inv W) (c : W) (e : Fin n → ℂ) [Fintype W] (D : Dat (Fin n) W) (g : W) : Prop where
  hc : D.c = c⁻¹
  hρ : D.ρ = matH W
  hp : D.p = I.p
  hl : D.last = ⊤
  hh : D.h = orderOf c
  hg : g * D.c = D.c * g
  he : e = D.act g D.v1

theorem exists_datI [Fintype W] (I : Inv W) {c : W} (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) :
    ∃ D : Dat (Fin n) W, D.c = c⁻¹ ∧ D.ρ = matH W ∧ D.p = I.p ∧ D.last = ⊤ ∧ D.h = orderOf c := by
  have hc' := C86.cox_inv hc
  obtain ⟨D0, -, hρ⟩ := exists_dat chevalleyThm coxeterThm W c⁻¹ (fun y g hg h => steinbergW hW hc' y g hg h) hW hc'
  obtain ⟨⟨last, l1, l2⟩, hs, v, v1, v2, v3⟩ := coxeterThm n W c⁻¹ I.p I.d hW hc' I.basic
  have hl : last = ⊤ := by
    by_contra h
    have h1 := l2 ⊤ (Ne.symm h)
    have h2 := I.mono (le_top : last ≤ ⊤)
    omega
  subst hl
  refine ⟨{ ρ := matH W, orth := hρ ▸ D0.orth, inj := hρ ▸ D0.inj, p := I.p, d := I.d, one := 0, last := ⊤, h := orderOf c⁻¹, hom := I.hom,
            inv := fun w x j => I.basic.inv w.1 w.2 x j, gen := fun f hf => I.basic.gen f fun g hg x => hf ⟨g, hg⟩ x, p_one := I.p_one,
            d_ge := NCL.d_ge_two hc' I.basic, d_last := l1, d_lt := l2,
            d_sum := by simpa using hs, c := c⁻¹, v := v, cv := v1, v_reg := fun w hw => Subtype.ext (v2 w.1 w.2 hw), c_mult := v3, c_fix := cox_fixC hc',
            c_ord := rfl, stab := hρ ▸ D0.stab }, rfl, rfl, rfl, rfl, orderOf_inv c⟩

variable [Fintype W] {I : Inv W} {c : W} {e : Fin n → ℂ} {D : Dat (Fin n) W} {g : W}

theorem act_eq (hρ : D.ρ = matH W) (w : W) (x : Fin n → ℂ) : C86.cM W w *ᵥ x = D.act w x := by
  rw [C86.cM_eq, Dat.act_apply, Dat.R, hρ]; rfl
theorem P_eq (hp : D.p = I.p) (x : Fin n → ℂ) : I.pi x = D.P x := by unfold Inv.pi Dat.P; rw [hp]
theorem e_eq (hl : D.last = ⊤) : D.e = eps n := by unfold Dat.e eps; rw [hl]

theorem exists_link (I : Inv W) (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) (he : I.IsEc c e) : ∃ (D : Dat (Fin n) W) (g : W), Link I c e D g := by
  obtain ⟨D, h1, h2, h3, h4, h5⟩ := exists_datI I hW hc
  obtain ⟨e1, e2⟩ := he
  rw [act_eq h2, ← h1, ← h5] at e1
  obtain ⟨t, ht⟩ := D.v1_mult e e1
  have h6 : t ^ D.h = 1 := by
    have h7 : D.P e = D.sc t (-D.e) := by rw [ht, D.P_smul, D.P_v1]
    rw [← P_eq h3, e2, ← e_eq h4] at h7
    have h8 := congrFun h7 D.last
    simp [Dat.sc, Dat.e, D.d_last] at h8
    exact h8.symm
  have : NeZero D.h := ⟨D.h_pos.ne'⟩
  obtain ⟨k, -, hk⟩ := (Complex.isPrimitiveRoot_exp D.h D.h_pos.ne').eq_pow_of_pow_eq_one h6
  refine ⟨D, D.c ^ k, h1, h2, h3, h4, h5, (Commute.pow_self D.c k).eq, ?_⟩
  have h9 : ∀ k : ℕ, D.act (D.c ^ k) D.v1 = D.ze ^ k • D.v1 := by
    intro k
    induction k with
    | zero => simp [D.act_one]
    | succ k ih => rw [_root_.pow_succ, D.act_mul, D.c_v1, map_smul, ih, smul_smul, _root_.pow_succ, mul_comm]
  rw [h9, ht]; congr 1; exact hk.symm

theorem exists_inv (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) : ∃ (I : Inv W) (e : Fin n → ℂ), I.IsEc c e := by
  classical
  have hc' := C86.cox_inv hc
  obtain ⟨D, h1, h2⟩ := exists_dat chevalleyThm coxeterThm W c⁻¹ (fun y g hg h => steinbergW hW hc' y g hg h) hW hc'
  have hh : D.h = orderOf c := by rw [← D.c_ord, h1, orderOf_inv]
  have hd1 : D.d D.one = 2 := by
    have h3 := NCL.Dat.hom_eval (D.hom D.one) 2 (Pi.single 0 1)
    rw [D.p_one, D.p_one] at h3
    have h4 : ((Pi.single 0 1 : Fin n → ℂ) ⬝ᵥ Pi.single 0 1) = 1 := by simp
    rw [smul_dotProduct, dotProduct_smul, h4] at h3
    have h5 : (2 : ℂ) ^ D.d D.one = 2 ^ 2 := by
      simp only [smul_eq_mul, mul_one] at h3
      linear_combination -2 * h3
    exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h5)
  -- order the invariants by degree, the quadratic form first
  let k : Fin n → ℕ := fun j => 2 * D.d j + if j = D.one then 0 else 1
  let τ : Equiv.Perm (Fin n) := Tuple.sort k
  have hτ : Monotone (k ∘ τ) := Tuple.monotone_sort k
  have hm : Monotone (D.d ∘ τ) := by
    intro i j hij
    have h3 := hτ hij
    simp only [Function.comp, k] at h3 ⊢
    split_ifs at h3 <;> omega
  have h0 : τ 0 = D.one := by
    by_contra hne
    have h3 := hτ (Fin.zero_le (τ.symm D.one))
    have h4 := D.d_ge (τ 0)
    simp only [Function.comp, k, Equiv.apply_symm_apply, hne, ite_true, ite_false, hd1] at h3
    omega
  have ht : τ ⊤ = D.last := by
    by_contra hne
    have h3 := hm (le_top : τ.symm D.last ≤ ⊤)
    have h4 := D.d_lt _ hne
    simp only [Function.comp, Equiv.apply_symm_apply, D.d_last] at h3
    omega
  refine ⟨{ p := fun j => D.p (τ j), d := fun j => D.d (τ j), B := fun i j => rename τ.symm (D.Bp (τ i) (τ j)), hom := fun j => D.hom _,
            inv := fun w x j => ?_, alg := ?_, gen := fun f hf => ?_, mono := hm, p_one := fun x => by rw [h0]; exact D.p_one x,
            B_pi := fun x i j => ?_ }, D.v1, ?_, ?_⟩
  · rw [act_eq h2]; exact D.inv w x _
  · have h3 : AlgebraicIndependent ℂ D.p := by
      rw [algebraicIndependent_iff]
      intro q hq
      refine NCL.pext fun z => ?_
      obtain ⟨x, rfl⟩ := D.P_surj z
      have h4 := congrArg (eval x) hq
      rw [eval_aeval] at h4
      rw [map_zero] at h4 ⊢; exact h4
    exact h3.comp _ τ.injective
  · obtain ⟨q, hq⟩ := D.gen f fun w x => by have := hf w x; rw [act_eq h2] at this; exact this
    refine ⟨rename τ.symm q, ?_⟩
    rw [aeval_rename, hq]; congr 2; funext i; simp
  · have h3 := congrFun (congrFun (D.B_P x) (τ i)) (τ j)
    rw [eval_rename]
    have h4 : ((fun k => eval x (D.p (τ k))) ∘ τ.symm) = D.P x := by funext i; simp [Dat.P]
    rw [h4]
    refine Eq.trans h3 ?_
    simp only [Matrix.mul_apply, Dat.J, Matrix.transpose_apply, Matrix.of_apply]
  · rw [act_eq h2, ← h1, D.c_v1, Dat.ze, hh]
  · funext j
    have h3 := congrFun D.P_v1 (τ j)
    refine Eq.trans h3 ?_
    simp only [Pi.neg_apply, Dat.e, eps, Pi.single_apply, ← ht, τ.injective.eq_iff]

/-! the pencil -/
theorem B_eq (hp : D.p = I.p) (i j : Fin n) : I.B i j = D.Bp i j := by
  refine NCL.pext fun z => ?_
  obtain ⟨x, rfl⟩ := D.P_surj z
  have h1 := I.B_pi x i j
  have h2 := congrFun (congrFun (D.B_P x) i) j
  change eval (I.pi x) _ = _ at h1
  rw [P_eq hp] at h1
  rw [h1]
  refine Eq.trans ?_ h2.symm
  simp only [Matrix.mul_apply, Dat.J, Matrix.transpose_apply, Matrix.of_apply, hp]
theorem U_eq (hp : D.p = I.p) (hl : D.last = ⊤) (s : Fin n → ℂ) : I.U s = D.U s := by
  have h1 : I.Bm s = D.B s := by ext i j; simp only [Inv.Bm, Dat.B, Matrix.of_apply, B_eq hp]
  have h2 : I.eta s = D.eta s := by
    ext i j
    rw [← D.grad_last, hl, Inv.eta, Matrix.of_apply, B_eq hp]; rfl
  rw [Inv.U, Dat.U, h1, h2]
theorem root_iff (hp : D.p = I.p) (hl : D.last = ⊤) (s : Fin n → ℂ) (z : ℂ) : I.IsRoot s z ↔ s - z • D.e ∉ D.Q := by
  rw [D.mem_Q_iff_K, Inv.IsRoot, U_eq hp hl, Module.End.hasEigenvalue_iff]; rfl
theorem rooted_iff (hp : D.p = I.p) (hl : D.last = ⊤) (M : ℕ) (s : Fin n → ℂ) : I.Rooted M s ↔ D.Rts M s := by
  refine forall_congr' fun z => ?_
  rw [root_iff hp hl, mul_eq_zero, sub_eq_zero]; rfl

/-! the sectors -/
theorem Sector_eq (M : ℕ) (j : ℤ) : Sector M j = strip (Dat.st M j) (Dat.st M (j + 1)) := by
  ext w; simp only [Sector, strip, Dat.st, Set.mem_ofPred_eq]; push_cast; rfl
theorem Bs_eq (M : ℕ) (j : ℤ) : {w : ℂ | w.re < 0 ∧ 2 * Real.pi * (j - 1) / M < w.im ∧ w.im < 2 * Real.pi * (j + 1) / M} = Dat.Bs M j := by
  ext w; simp only [Dat.Bs, strip, Dat.st, Set.mem_ofPred_eq, Set.mem_inter_iff]; push_cast; exact and_comm
theorem Dom_right {M : ℕ} {w : ℂ} (h : 0 < w.re) : w ∈ Dom M := Or.inl h
theorem Dom_sec {M : ℕ} {j : ℤ} {w : ℂ} (h : w ∈ Sector M j) : w ∈ Dom M := Or.inr (Set.mem_iUnion.mpr ⟨j, h⟩)

variable {M : ℕ} {a : ℤ → W} {s : Fin n → ℂ} {f ξ : ℂ → Fin n → ℂ}

theorem Link.lift (L : Link I c e D g) (hM : 1 ≤ M) (h : D.WL M a s f) : I.IsLift c e M s fun w => D.act g (f w) := by
  have hcts := (D.act g).continuous_of_finiteDimensional
  refine ⟨fun w hw => ?_, fun w hw => ?_, fun A => ?_⟩
  · refine (hcts.continuousAt.comp ?_).continuousWithinAt
    rcases hw with hw | hw
    · exact (h.an2 w hw).continuousAt
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hw
      rw [Sector_eq] at hj
      exact (h.an1 w (Dat.strip_ne hM hj)).continuousAt
  · rw [P_eq L.hp, D.P_act, ← e_eq L.hl]
    refine h.lift w ?_
    rcases hw with hw | hw
    · exact Or.inl (ne_of_gt hw)
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hw
      rw [Sector_eq] at hj
      exact Or.inr (Dat.strip_ne hM hj)
  · have h2 : Tendsto (fun w : ℂ => Complex.exp (-(w / D.h)) • (f w - Complex.exp (w / D.h) • D.v1)) (comap Complex.re atTop) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.mp h.asym)
      filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with w hw
      have hw' : 0 < w.re := hw
      rw [norm_smul, Complex.norm_exp]
      refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)
      have : (-(w / (D.h : ℂ))).re = -(w.re / D.h) := by rw [Complex.neg_re, ← Complex.ofReal_natCast, Complex.div_ofReal_re]
      rw [this, neg_nonpos]; positivity
    have h3 := ((h2.add_const D.v1).mono_left (inf_le_left (b := 𝓟 {w : ℂ | |w.im| ≤ A})))
    rw [zero_add] at h3
    have h4 := (hcts.tendsto _).comp h3
    rw [← L.he] at h4
    refine h4.congr fun w => ?_
    simp only [Function.comp]
    rw [smul_sub, smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul, sub_add_cancel, map_smul, L.hh]

theorem Link.isLift (L : Link I c e D g) (h : I.IsLift c e M s ξ) {Ω : Set ℂ} (hΩ : Ω ⊆ Dom M) : D.IsLift Ω (D.qe s) ξ :=
  ⟨h.1.mono hΩ, fun w hw => by rw [← P_eq L.hp, h.2.1 w (hΩ hw), ← e_eq L.hl]; rfl⟩

theorem Link.reg (L : Link I c e D g) (r : W) (h : D.act r e = e) : r = 1 := by
  rw [L.he] at h
  have h1 := D.v1_reg (g⁻¹ * r * g) (by rw [D.act_mul, D.act_mul, h, D.act_inv_act])
  have : r = g * (g⁻¹ * r * g) * g⁻¹ := by group
  rw [this, h1]; group

theorem Link.lift_uniq (L : Link I c e D g) (hM : 1 ≤ M) (hs : D.Rts M s) (h : I.IsLift c e M s ξ) {ξ' : ℂ → Fin n → ℂ} (h' : I.IsLift c e M s ξ') :
    Set.EqOn ξ' ξ (Dom M) := by
  have hR : {u : ℂ | 0 < u.re} ⊆ Dom M := fun u hu => Dom_right hu
  obtain ⟨r, hr⟩ := D.lift_unique (right_convex 0).isPreconnected ⟨1, by change (0 : ℝ) < (1 : ℂ).re; simp⟩
    (fun u hu => Dat.qe_Q hM hs (Or.inl (ne_of_gt hu))) (L.isLift h hR) (L.isLift h' hR)
  have h2 : Tendsto (fun x : ℝ => ((x : ℝ) : ℂ)) atTop (comap Complex.re atTop ⊓ 𝓟 {w : ℂ | |w.im| ≤ 0}) := by
    refine tendsto_inf.mpr ⟨?_, tendsto_principal.mpr (Eventually.of_forall fun x => by simp)⟩
    rw [tendsto_comap_iff]; exact tendsto_id.congr fun x => (Complex.ofReal_re x).symm
  have h3 := (h.2.2 0).comp h2
  have h4 := (h'.2.2 0).comp h2
  have h5 := ((D.act r).continuous_of_finiteDimensional.tendsto _).comp h3
  have h6 : r = 1 := by
    refine L.reg r (tendsto_nhds_unique (h5.congr' ?_) h4)
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [Function.comp]
    rw [hr x (by change 0 < ((x : ℝ) : ℂ).re; rwa [Complex.ofReal_re]), map_smul]
  have hH : ∀ u : ℂ, 0 < u.re → ξ' u = ξ u := fun u hu => by rw [hr u hu, h6, D.act_one]
  intro w hw
  rcases hw with hw | hw
  · exact hH w hw
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hw
    have hS : Sector M j ⊆ Dom M := fun u hu => Dom_sec hu
    have h7 := L.isLift h hS
    have h8 := L.isLift h' hS
    rw [Sector_eq] at h7 h8 hj
    have hlt := Dat.st_lt hM (lt_add_one j)
    exact Dat.lift_eq (strip_convex _ _).isPreconnected (fun u hu => Dat.qe_Q hM hs (Or.inr (Dat.strip_ne hM hu))) h8 h7
      (u0 := ⟨1, (Dat.st M j + Dat.st M (j + 1)) / 2⟩) ⟨by change _ < (_ : ℝ) / 2; linarith, by change (_ : ℝ) / 2 < _; linarith⟩
      (hH _ (by change (0 : ℝ) < 1; norm_num)) w hj

theorem jump_congr {ξ' : ℂ → Fin n → ℂ} (h : Set.EqOn ξ' ξ (Dom M)) {j : ℤ} {b : W} (hb : IsJump W M ξ j b) : IsJump W M ξ' j b := by
  obtain ⟨χ, h1, h2, h3⟩ := hb
  exact ⟨χ, h1, fun w hw hr => by rw [h2 w hw hr, h (Dom_sec hw)], fun w hw hr => by rw [h3 w hw hr, h (Dom_sec hw)]⟩

theorem Link.jump (L : Link I c e D g) (hM : 1 ≤ M) (hs : D.Rts M s) (h : D.WL M a s f) (j : ℤ) (b : W) :
    IsJump W M (fun w => D.act g (f w)) j b ↔ b = g * a j * g⁻¹ := by
  have hcts := (D.act g).continuous_of_finiteDimensional
  have hj1 : j - 1 + 1 = j := by ring
  have h0 : IsJump W M (fun w => D.act g (f w)) j (g * a j * g⁻¹) := by
    refine ⟨fun w => D.act g (glu (D := D) M a f j w), ?_, fun w hw hr => ?_, fun w hw hr => ?_⟩
    · rw [Bs_eq]; exact hcts.comp_continuousOn (h.onB hM j).1
    · rw [Sector_eq, hj1] at hw
      simp only [glu, ite_eq_left hw.2]
    · rw [Sector_eq] at hw
      simp only [glu, ite_eq_right (not_lt.mpr hw.1.le)]
      rw [act_eq L.hρ, D.act_mul, D.act_mul, D.act_inv_act]
  refine ⟨fun hb => ?_, fun hb => hb ▸ h0⟩
  obtain ⟨χ, h1, h2, h3⟩ := hb
  obtain ⟨χ', h1', h2', h3'⟩ := h0
  rw [Bs_eq] at h1 h1'
  have hqc : Continuous (D.qe s) := (Dat.qe_diff (D := D) s).continuous
  -- a continuous function of this kind is a lift on the whole region
  have key : ∀ (χ : ℂ → Fin n → ℂ) (b : W), ContinuousOn χ (Bs M j) → (∀ w ∈ Sector M (j - 1), w.re < 0 → χ w = D.act g (f w)) →
      (∀ w ∈ Sector M j, w.re < 0 → χ w = C86.cM W b *ᵥ D.act g (f w)) → D.IsLift (Bs M j) (D.qe s) χ := by
    intro χ b h1 h2 h3
    refine ⟨h1, fun w hw => ?_⟩
    have hlo : ∀ u ∈ strip (Dat.st M (j - 1)) (Dat.st M j), u.re < 0 → D.P (χ u) = D.qe s u := by
      intro u hu hr
      rw [h2 u (by rw [Sector_eq, hj1]; exact hu) hr, D.P_act]
      exact h.lift u (Or.inl (ne_of_lt hr))
    rcases lt_trichotomy w.im (Dat.st M j) with h4 | h4 | h4
    · exact hlo w ⟨hw.1.1, h4⟩ hw.2
    · have hlt : Dat.st M (j - 1) < Dat.st M j := Dat.st_lt hM (by omega)
      have hγ : Tendsto (fun t : ℝ => w - (t : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 w) := by
        have : Continuous fun t : ℝ => w - (t : ℂ) * Complex.I := by fun_prop
        have h5 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        simpa using h5
      have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, (w - (t : ℂ) * Complex.I) ∈ strip (Dat.st M (j - 1)) (Dat.st M j) ∧ (w - (t : ℂ) * Complex.I).re < 0 := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hlt))] with t ht1 ht2
        have ht1' : 0 < t := ht1
        have ht2' : t < Dat.st M j - Dat.st M (j - 1) := ht2
        have him : (w - (t : ℂ) * Complex.I).im = w.im - t := by simp
        have hre : (w - (t : ℂ) * Complex.I).re = w.re := by simp
        refine ⟨⟨?_, ?_⟩, by rw [hre]; exact hw.2⟩
        · rw [him]; linarith
        · rw [him]; linarith
      have hB : Bs M j ∈ 𝓝 w := ((strip_open _ _).inter (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds hw
      have h6 := ((D.continuous_P.continuousAt.comp (h1.continuousAt hB)).tendsto).comp hγ
      have h7 := (hqc.tendsto w).comp hγ
      refine tendsto_nhds_unique h6 (h7.congr' ?_)
      filter_upwards [hev] with t ht
      exact (hlo _ ht.1 ht.2).symm
    · rw [h3 w (by rw [Sector_eq]; exact ⟨h4, hw.1.2⟩) hw.2, act_eq L.hρ, D.P_act, D.P_act]
      exact h.lift w (Or.inl (ne_of_lt hw.2))
  have k1 := key χ b h1 h2 h3
  have k2 := key χ' _ h1' h2' h3'
  have l1 : Dat.st M (j - 1) < Dat.st M j := Dat.st_lt hM (by omega)
  have l2 : Dat.st M j < Dat.st M (j + 1) := Dat.st_lt hM (by omega)
  let lo : ℂ := ⟨-1, (Dat.st M (j - 1) + Dat.st M j) / 2⟩
  let up : ℂ := ⟨-1, (Dat.st M j + Dat.st M (j + 1)) / 2⟩
  have hneg : (-1 : ℝ) < 0 := by norm_num
  have hlo : lo ∈ Sector M (j - 1) := by
    rw [Sector_eq, hj1]; exact ⟨by change _ < (_ : ℝ) / 2; linarith, by change (_ : ℝ) / 2 < _; linarith⟩
  have hup : up ∈ Sector M j := by
    rw [Sector_eq]; exact ⟨by change _ < (_ : ℝ) / 2; linarith, by change (_ : ℝ) / 2 < _; linarith⟩
  have hloB : lo ∈ Bs M j := ⟨⟨by change _ < (_ : ℝ) / 2; linarith, by change (_ : ℝ) / 2 < _; linarith⟩, hneg⟩
  have hupB : up ∈ Bs M j := ⟨⟨by change _ < (_ : ℝ) / 2; linarith, by change (_ : ℝ) / 2 < _; linarith⟩, hneg⟩
  have hBQ : ∀ u ∈ Bs M j, D.qe s u ∈ D.Q := fun u hu => Dat.qe_Q hM hs (Or.inl (ne_of_lt hu.2))
  have h9 := Dat.lift_eq ((strip_convex _ _).inter (left_convex 0)).isPreconnected hBQ k1 k2 hloB (by rw [h2 lo hlo hneg, h2' lo hlo hneg]) up hupB
  rw [h3 up hup hneg, h3' up hup hneg, act_eq L.hρ, act_eq L.hρ] at h9
  exact D.act_unique (hBQ up hupB) ((D.P_act g _).trans (h.lift up (Or.inl (ne_of_lt hneg)))) h9

end link

/-! ### Proof: labels and points -/
section labels
set_option linter.unusedSectionVars false
open NCL NCL.Dat
variable {n : ℕ} [NeZero n] {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}
variable [Fintype W] {I : Inv W} {c : W} {e : Fin n → ℂ} {D : Dat (Fin n) W} {g : W}
variable {m : ℕ}

theorem hM1 : 1 ≤ m + 1 := Nat.le_add_left 1 m

noncomputable def tw (D : Dat (Fin n) W) (g : W) {M : ℕ} (y : Fin M → W) : Fin (M + 1) → W :=
  Fin.cons (g * ((rp y)⁻¹ * D.c)⁻¹ * g⁻¹) fun i => g * (y i)⁻¹ * g⁻¹

theorem prod_conj {G : Type} [Group G] {k : ℕ} (g : G) (y : Fin k → G) : (List.ofFn fun i => g * y i * g⁻¹).prod = g * (List.ofFn y).prod * g⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ih fun i => y i.succ]; group
theorem prod_rp {G : Type} [Group G] {k : ℕ} (y : Fin k → G) : (List.ofFn fun i => (y i)⁻¹).prod = (rp y)⁻¹ := C86.prod_inv' y

theorem tw_inj {M : ℕ} {y y' : Fin M → W} (h : tw D g y = tw D g y') : y = y' := by
  funext i
  have h1 := congrFun h i.succ
  simpa [tw] using h1

theorem Link.inv_c (L : Link I c e D g) : c = g * D.c⁻¹ * g⁻¹ := by
  have h1 : c = D.c⁻¹ := by rw [L.hc, inv_inv]
  have h2 : g * D.c⁻¹ = D.c⁻¹ * g := ((show Commute g D.c from L.hg).inv_right).eq
  rw [h2, h1]; group

theorem Link.tw_iff (L : Link I c e D g) {M : ℕ} (y : Fin M → W) (v : Fin (M + 1) → W) :
    ((∀ i : Fin M, v i.succ = g * (y i)⁻¹ * g⁻¹) ∧ v 0 = c * (List.ofFn fun i : Fin M => v i.succ).prod⁻¹) ↔ v = tw D g y := by
  have key : c * (List.ofFn fun i : Fin M => g * (y i)⁻¹ * g⁻¹).prod⁻¹ = g * ((rp y)⁻¹ * D.c)⁻¹ * g⁻¹ := by
    rw [prod_conj g fun i => (y i)⁻¹, prod_rp, L.inv_c]; group
  constructor
  · rintro ⟨h1, h2⟩
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [h2]; simp only [h1]; rw [key]; rfl
    · rw [h1]; rfl
  · rintro rfl
    exact ⟨fun i => rfl, key.symm⟩

/-- the label and the point of `s = π(z)`, when `z` is the centre with the tuple `y` -/
theorem Link.main (L : Link I c e D g) {y : Fin (m + 1) → W} {s z : Fin n → ℂ} (hP : D.P z = s) (h : D.IsB hM1 y z) :
    I.Rooted (m + 1) s ∧
    (∃ ξ, I.IsLift c e (m + 1) s ξ ∧ (∀ ξ', I.IsLift c e (m + 1) s ξ' → Set.EqOn ξ' ξ (Dom (m + 1))) ∧ ∀ j : ℤ, ∃! a : W, IsJump W (m + 1) ξ j a) ∧
    (∀ v, I.IsLab c e (m + 1) s v ↔ v = tw D g y) ∧ (∀ x, I.IsPt c e (m + 1) s x ↔ x = D.act g z) := by
  obtain ⟨p, f, h1, h2, h3⟩ := h
  obtain ⟨Y, a0, a1, -⟩ := lims hM1 h1 h3
  obtain rfl : p = s := by rw [← a1 0, a0, hP]
  have hl := L.lift hM1 h1
  have hu : ∀ ξ', I.IsLift c e (m + 1) p ξ' → Set.EqOn ξ' (fun w => D.act g (f w)) (Dom (m + 1)) := fun ξ' h' => L.lift_uniq hM1 h2 hl h'
  have hj := L.jump hM1 h2 h1
  have hf : (comap Complex.re atBot ⊓ 𝓟 (Sector (m + 1) 0)) = le (st (m + 1) 0) (st (m + 1) (0 + 1)) := by rw [Sector_eq]; rfl
  have ht : Tendsto (fun w => D.act g (f w)) (comap Complex.re atBot ⊓ 𝓟 (Sector (m + 1) 0)) (𝓝 (D.act g z)) := by
    rw [hf]; exact ((D.act g).continuous_of_finiteDimensional.tendsto _).comp h3
  refine ⟨(rooted_iff L.hp L.hl _ _).mpr h2, ⟨_, hl, hu, fun j => ⟨_, (hj j _).mpr rfl, fun b hb => (hj j b).mp hb⟩⟩, fun v => ?_, fun x => ?_⟩
  · rw [← L.tw_iff]
    constructor
    · rintro ⟨ξ, k1, k2, k3⟩
      refine ⟨fun i => ?_, k3⟩
      have := (hj _ _).mp (jump_congr (hu ξ k1).symm (k2 i))
      rw [this, D.lab_succ]
    · rintro ⟨k2, k3⟩
      exact ⟨_, hl, fun i => (hj _ _).mpr (by rw [k2, D.lab_succ]), k3⟩
  · constructor
    · rintro ⟨ξ, k1, k2⟩
      have : (comap Complex.re atBot ⊓ 𝓟 (Sector (m + 1) 0)).NeBot := by rw [hf]; exact le_neBot (st_lt hM1 (lt_add_one 0))
      refine tendsto_nhds_unique (k2.congr' ?_) ht
      filter_upwards [mem_inf_of_right (mem_principal_self _)] with w hw
      exact hu ξ k1 (Dom_sec hw)
    · rintro rfl; exact ⟨_, hl, ht⟩

theorem Link.lab_pt (L : Link I c e D g) {y : Fin (m + 1) → W} {s z : Fin n → ℂ} (hP : D.P z = s) (h : D.IsB hM1 y z) :
    I.lab c e (m + 1) s = tw D g y ∧ I.Pt c e (m + 1) s = D.act g z := by
  obtain ⟨-, -, h1, h2⟩ := L.main hP h
  have e1 : ∃ v, I.IsLab c e (m + 1) s v := ⟨_, (h1 _).mpr rfl⟩
  have e2 : ∃ x, I.IsPt c e (m + 1) s x := ⟨_, (h2 _).mpr rfl⟩
  constructor
  · rw [Inv.lab, dite_eq_left e1]; exact (h1 _).mp e1.choose_spec
  · rw [Inv.Pt, dite_eq_left e2]; exact (h2 _).mp e2.choose_spec

theorem Link.exists_y (L : Link I c e D g) {s : Fin n → ℂ} (h : I.Rooted (m + 1) s) : ∃ y z, D.P z = s ∧ D.IsB (M := m + 1) hM1 y z := by
  have h1 := (rooted_iff L.hp L.hl _ _).mp h
  obtain ⟨a, f, h2, h3⟩ := exists_WL (D := D) hM1 h1
  obtain ⟨Y, a1, a2, -⟩ := h2.left hM1
  exact ⟨_, Y 0, a1 0, _, f, D.lab_of hM1 h3 ▸ h2, h1, a2 0⟩

theorem mem_coset (hρ : D.ρ = matH W) (u x t : W) : t ∈ coset W u x ↔ D.fixS x ≤ D.fixS (u⁻¹ * t) := by
  have h2 : ∀ t : W, (∀ v : EV n, x.1 v = v → t.1 v = v) ↔ D.fixS x ≤ D.fixS t := by
    intro t
    rw [Dat.fix_le_iff, hρ]
    constructor
    · intro h y hy
      have h3 : x.1 (WithLp.toLp 2 y) = WithLp.toLp 2 y := WithLp.ofLp_injective 2 (by rw [← mat_ofLp]; exact hy)
      have h4 := congrArg WithLp.ofLp (h _ h3)
      rw [← mat_ofLp] at h4; exact h4
    · intro h v hv
      have h3 := h v.ofLp (by change mat x.1 *ᵥ _ = _; rw [mat_ofLp, hv])
      change mat t.1 *ᵥ _ = _ at h3
      rw [mat_ofLp] at h3; exact WithLp.ofLp_injective 2 h3
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [inv_mul_cancel_left]; exact (h2 r).mp hr
  · intro h; exact ⟨u⁻¹ * t, (h2 _).mpr h, by group⟩

theorem fixS_conj (b x : W) (y : Fin n → ℂ) : y ∈ D.fixS (b * x * b⁻¹) ↔ D.act b⁻¹ y ∈ D.fixS x := by
  rw [D.mem_fixS, D.mem_fixS, D.act_mul, D.act_mul]
  constructor
  · intro h; conv_rhs => rw [← h]
    rw [D.act_inv_act]
  · intro h; rw [h, D.act_act_inv]
theorem fixS_conj_le (b x t : W) : D.fixS (b * x * b⁻¹) ≤ D.fixS (b * t * b⁻¹) ↔ D.fixS x ≤ D.fixS t := by
  constructor
  · intro h y hy
    have := h ((fixS_conj b x (D.act b y)).mpr (by rwa [D.act_inv_act]))
    rwa [fixS_conj, D.act_inv_act] at this
  · intro h y hy; rw [fixS_conj] at hy ⊢; exact h hy

theorem coset_right (hρ : D.ρ = matH W) (u x b : W) : {r | ∃ t ∈ coset W u x, r = t * b⁻¹} = coset W (u * b⁻¹) (b * x * b⁻¹) := by
  ext r
  rw [mem_coset hρ, show (u * b⁻¹)⁻¹ * r = b * (u⁻¹ * (r * b)) * b⁻¹ by group, fixS_conj_le, ← mem_coset hρ]
  constructor
  · rintro ⟨t, ht, rfl⟩; simpa using ht
  · intro h; exact ⟨r * b, h, by group⟩
theorem coset_left (hρ : D.ρ = matH W) (w u x : W) : {r | ∃ t ∈ coset W u x, r = w * t} = coset W (w * u) x := by
  ext r
  rw [mem_coset hρ, show (w * u)⁻¹ * r = u⁻¹ * (w⁻¹ * r) by group, ← mem_coset hρ]
  constructor
  · rintro ⟨t, ht, rfl⟩; simpa using ht
  · intro h; exact ⟨w⁻¹ * r, h, by group⟩

/-- stabilizer, product and lengths -/
theorem Link.stab (L : Link I c e D g) {s : Fin n → ℂ} (h : I.Rooted (m + 1) s) :
    I.pi (I.Pt c e (m + 1) s) = s ∧
    (∀ w : W, D.act w (I.Pt c e (m + 1) s) = I.Pt c e (m + 1) s ↔ w ∈ coset W 1 (I.lab c e (m + 1) s 0)) ∧
    (List.ofFn (I.lab c e (m + 1) s)).prod = c ∧ ∑ i, refLen W (I.lab c e (m + 1) s i) = n := by
  obtain ⟨y, z, hz, hB⟩ := L.exists_y h
  obtain ⟨h1, h2⟩ := L.lab_pt hz hB
  obtain ⟨f1, f2, -, f4⟩ := B_fix hM1 hB
  have h3 := ((L.tw_iff y _).mpr h1).2
  have hx : D.fixS (I.lab c e (m + 1) s 0) = D.fixS (g * ((rp y)⁻¹ * D.c) * g⁻¹) := by
    rw [h1, ← D.fixS_inv (g * ((rp y)⁻¹ * D.c) * g⁻¹)]
    refine congrArg D.fixS (?_ : tw D g y 0 = (g * ((rp y)⁻¹ * D.c) * g⁻¹)⁻¹)
    simp only [tw, Fin.cons_zero]; group
  refine ⟨by rw [P_eq L.hp, h2, D.P_act, hz], fun w => ?_, ?_, ?_⟩
  · rw [mem_coset L.hρ, hx, h2, inv_one, one_mul]
    constructor
    · intro hw u hu
      rw [fixS_conj, f2] at hu
      have h4 := hu (g⁻¹ * w * g) (by rw [D.act_mul, D.act_mul, hw, D.act_inv_act])
      rw [D.act_mul, D.act_mul, D.act_act_inv] at h4
      exact D.mem_fixS.mpr (D.act_injective g⁻¹ h4)
    · intro hw
      exact D.mem_fixS.mp (hw ((fixS_conj g _ _).mpr (by rw [D.act_inv_act]; exact f1)))
  · rw [List.ofFn_succ, List.prod_cons, h3]; group
  · rw [h1, Fin.sum_univ_succ]
    simp only [tw, Fin.cons_zero, Fin.cons_succ, refLen_conj]
    simp only [refLen_cod D L.hρ, D.cod_inv]
    exact f4.trans (Fintype.card_fin n)

/-- Lemma 9.20 -/
theorem Link.inj (L : Link I c e D g) {s s' : Fin n → ℂ} (h : I.Rooted (m + 1) s) (h' : I.Rooted (m + 1) s')
    (hl : I.lab c e (m + 1) s = I.lab c e (m + 1) s') : s = s' := by
  obtain ⟨y, z, hz, hB⟩ := L.exists_y h
  obtain ⟨y', z', hz', hB'⟩ := L.exists_y h'
  rw [(L.lab_pt hz hB).1, (L.lab_pt hz' hB').1] at hl
  obtain rfl := tw_inj hl
  rw [← hz, ← hz', B_uniq hM1 hB hB']

/-- Lemma 9.21 -/
theorem Link.sur (L : Link I c e D g) (v : Fin (m + 1 + 1) → W) (h1 : (List.ofFn v).prod = c) (h2 : ∑ i, refLen W (v i) = n) :
    ∃ s, I.Rooted (m + 1) s ∧ I.lab c e (m + 1) s = v := by
  let y : Fin (m + 1) → W := fun i => g⁻¹ * (v i.succ)⁻¹ * g
  have hv : v = tw D g y := by
    rw [← L.tw_iff]
    refine ⟨fun i => by simp only [y]; group, ?_⟩
    rw [List.ofFn_succ, List.prod_cons] at h1
    rw [← h1]; group
  have hy : D.Len y := by
    rw [hv, Fin.sum_univ_succ] at h2
    simp only [tw, Fin.cons_zero, Fin.cons_succ, refLen_conj] at h2
    simp only [refLen_cod D L.hρ, D.cod_inv] at h2
    rw [Dat.Len, Fintype.card_fin]; exact h2
  obtain ⟨z, hz⟩ := B_exists bgSplit hM1 hy
  exact ⟨D.P z, (L.main rfl hz).1, by rw [(L.lab_pt rfl hz).1, hv]⟩

/-- the rotation of the labels -/
theorem Link.rot (L : Link I c e D g) {s s' : Fin n → ℂ} (h : I.Rooted (m + 1) s) (h' : I.Rooted (m + 1) s') {b : W}
    (hb : b = c * I.lab c e (m + 1) s (Fin.last (m + 1)) * c⁻¹) (h0 : I.lab c e (m + 1) s' (Fin.succ 0) = b)
    (hi : ∀ i : Fin m, I.lab c e (m + 1) s' i.succ.succ = I.lab c e (m + 1) s i.castSucc.succ) :
    I.Pt c e (m + 1) s' = Complex.exp (2 * Real.pi * Complex.I / (((m + 1 : ℕ) : ℂ) * orderOf c)) • D.act b (I.Pt c e (m + 1) s) := by
  obtain ⟨y, z, hz, hB⟩ := L.exists_y h
  obtain ⟨y', z', hz', hB'⟩ := L.exists_y h'
  obtain ⟨l1, p1⟩ := L.lab_pt hz hB
  obtain ⟨l2, p2⟩ := L.lab_pt hz' hB'
  have hg' : g * D.c⁻¹ = D.c⁻¹ * g := ((show Commute g D.c from L.hg).inv_right).eq
  have hy0 : b = g * (y' 0)⁻¹ * g⁻¹ := by rw [← h0, l2]; rfl
  have hy : (Fin.snoc (Fin.tail y') (D.c * y' 0 * D.c⁻¹) : Fin (m + 1) → W) = y := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last]
      have h1 : I.lab c e (m + 1) s (Fin.last (m + 1)) = g * (y (Fin.last m))⁻¹ * g⁻¹ := by rw [l1, ← Fin.succ_last]; rfl
      have hc : c = D.c⁻¹ := by rw [L.hc, inv_inv]
      rw [h1, hy0, hc] at hb
      have h2 : D.c⁻¹ * (g * (y (Fin.last m))⁻¹ * g⁻¹) * D.c⁻¹⁻¹ = g * (D.c⁻¹ * (y (Fin.last m))⁻¹ * D.c) * g⁻¹ := by
        have h3 : g⁻¹ * D.c = D.c * g⁻¹ := ((show Commute g D.c from L.hg).inv_left).eq
        calc _ = (D.c⁻¹ * g) * (y (Fin.last m))⁻¹ * (g⁻¹ * D.c) := by group
          _ = _ := by rw [← hg', h3]; group
      rw [h2] at hb
      have h4 : (y' 0)⁻¹ = D.c⁻¹ * (y (Fin.last m))⁻¹ * D.c := mul_left_cancel (mul_right_cancel hb)
      rw [← inv_inv (y' 0), h4]; group
    · rw [Fin.snoc_castSucc, Fin.tail]
      have h1 := hi i
      rw [l1, l2] at h1
      simpa [tw] using h1
  have hr := B_rot hM1 hB'
  rw [hy] at hr
  have h5 := B_uniq hM1 hB hr
  have hth : D.th (m + 1) = Complex.exp (2 * Real.pi * Complex.I / (((m + 1 : ℕ) : ℂ) * orderOf c)) := by rw [Dat.th, L.hh]
  rw [← hth, p1, p2, h5, hy0, map_smul, map_smul, smul_smul, mul_inv_cancel₀ Dat.th_ne, one_smul, D.act_mul, D.act_mul, D.act_inv_act, D.act_inv_act]

end labels

/-! ### Proof: the map `Ψ` -/
section psi
set_option linter.unusedSectionVars false
open NCL NCL.Dat
variable {n : ℕ} [NeZero n] {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}
variable [Fintype W] {I : Inv W} {c : W} {e : Fin n → ℂ} {D : Dat (Fin n) W} {g : W} {m : ℕ}

theorem Link.pt_mem (L : Link I c e D g) {s : Fin n → ℂ} (h : I.Rooted (m + 1) s) (u : W) : I.pi (D.act u (I.Pt c e (m + 1) s)) = s := by
  rw [P_eq L.hp, D.P_act, ← P_eq L.hp, (L.stab h).1]

theorem Link.coset_eq (L : Link I c e D g) {s : Fin n → ℂ} (h : I.Rooted (m + 1) s) (u u' : W) :
    coset W u (I.lab c e (m + 1) s 0) = coset W u' (I.lab c e (m + 1) s 0) ↔ D.act u (I.Pt c e (m + 1) s) = D.act u' (I.Pt c e (m + 1) s) := by
  have hs := (L.stab h).2.1
  have h1 : ∀ u t : W, t ∈ coset W u (I.lab c e (m + 1) s 0) ↔ D.act t (I.Pt c e (m + 1) s) = D.act u (I.Pt c e (m + 1) s) := by
    intro u t
    have h2 := hs (u⁻¹ * t)
    rw [mem_coset L.hρ, inv_one, one_mul, ← mem_coset L.hρ] at h2
    rw [← h2, D.act_mul]
    constructor
    · intro h; rw [← h, D.act_act_inv, h]
    · intro h; rw [h, D.act_inv_act]
  constructor
  · intro h2
    have h3 : u ∈ coset W u (I.lab c e (m + 1) s 0) := (h1 u u).mpr rfl
    rw [h2] at h3; exact (h1 u' u).mp h3
  · intro h2; ext t; rw [h1, h1, h2]

theorem Link.psi_exists (L : Link I c e D g) : ∃ Ψ, I.IsPsi c e (m + 1) Ψ := by
  classical
  refine ⟨fun a => if h : ∃ (u : W) (s : Fin n → ℂ), I.Rooted (m + 1) s ∧ I.lab c e (m + 1) s = a.2 ∧ a.1 = coset W u (a.2 0) then
    D.act h.choose (I.Pt c e (m + 1) h.choose_spec.choose) else 0, fun u v s hs hv => ?_⟩
  have h : ∃ (u' : W) (s : Fin n → ℂ), I.Rooted (m + 1) s ∧ I.lab c e (m + 1) s = v ∧ coset W u (v 0) = coset W u' (v 0) := ⟨u, s, hs, hv, rfl⟩
  rw [act_eq L.hρ]
  simp only [dite_eq_left h]
  obtain ⟨h1, h2, h3⟩ := h.choose_spec.choose_spec
  have h4 := L.inj h1 hs (h2.trans hv.symm)
  rw [h4]
  have h5 : coset W u (I.lab c e (m + 1) s 0) = coset W h.choose (I.lab c e (m + 1) s 0) := (congrArg (fun r => coset W u (r 0)) hv).trans (h3.trans (congrArg (fun r => coset W h.choose (r 0)) hv.symm))
  exact ((L.coset_eq hs _ _).mp h5).symm

theorem gen_mem (hρ : D.ρ = matH W) {a : Set W × (Fin (m + 1 + 1) → W)} (h : a ∈ ParkC W c (m + 1)) : genP W c a ∈ ParkC W c (m + 1) := by
  obtain ⟨h1, h2, u, h3⟩ := h
  refine ⟨?_, ?_, u * (c * a.2 (Fin.last (m + 1)) * c⁻¹)⁻¹, ?_⟩
  · simp only [genP]
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton, List.ofFn_succ, List.prod_cons] at h1
    have h4 : a.2 0 * (List.ofFn fun i : Fin m => a.2 i.succ.castSucc).prod = c * (a.2 (Fin.last (m + 1)))⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq]; exact h1
    calc _ = c * a.2 (Fin.last (m + 1)) * c⁻¹ * (a.2 0 * (List.ofFn fun i : Fin m => a.2 i.succ.castSucc).prod) := by group
      _ = c := by rw [h4]; group
  · simp only [genP]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, refLen_conj]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ] at h2
    rw [Fin.castSucc_zero] at h2; omega
  · simp only [genP, Fin.cons_zero, h3]
    exact coset_right hρ _ _ _

theorem Link.psi (L : Link I c e D g) {Ψ : Set W × (Fin (m + 1 + 1) → W) → Fin n → ℂ} (hΨ : I.IsPsi c e (m + 1) Ψ) :
    Set.BijOn Ψ (ParkC W c (m + 1)) (I.F (m + 1)) ∧
    (∀ u : W, ∀ a ∈ ParkC W c (m + 1), actP W u a ∈ ParkC W c (m + 1) ∧ Ψ (actP W u a) = C86.cM W u *ᵥ Ψ a) ∧
    ∀ a ∈ ParkC W c (m + 1), genP W c a ∈ ParkC W c (m + 1) ∧
      Ψ (genP W c a) = Complex.exp (2 * Real.pi * Complex.I / (((m + 1 : ℕ) : ℂ) * orderOf c)) • Ψ a := by
  have hΨ' : ∀ (u : W) (s : Fin n → ℂ), I.Rooted (m + 1) s → Ψ (coset W u (I.lab c e (m + 1) s 0), I.lab c e (m + 1) s) = D.act u (I.Pt c e (m + 1) s) :=
    fun u s hs => by rw [← act_eq L.hρ]; exact hΨ u _ s hs rfl
  have hpar : ∀ a ∈ ParkC W c (m + 1), ∃ (u : W) (s : Fin n → ℂ), I.Rooted (m + 1) s ∧ a = (coset W u (I.lab c e (m + 1) s 0), I.lab c e (m + 1) s) := by
    rintro ⟨C, v⟩ ⟨h1, h2, u, h3⟩
    obtain ⟨s, hs, rfl⟩ := L.sur v h1 h2
    exact ⟨u, s, hs, Prod.ext h3 rfl⟩
  have hin : ∀ (u : W) (s : Fin n → ℂ), I.Rooted (m + 1) s → (coset W u (I.lab c e (m + 1) s 0), I.lab c e (m + 1) s) ∈ ParkC W c (m + 1) :=
    fun u s hs => ⟨(L.stab hs).2.2.1, (L.stab hs).2.2.2, u, rfl⟩
  refine ⟨⟨fun a ha => ?_, fun a ha a' ha' h => ?_, fun x hx => ?_⟩, fun w a ha => ?_, fun a ha => ⟨gen_mem L.hρ ha, ?_⟩⟩
  · obtain ⟨u, s, hs, rfl⟩ := hpar a ha
    rw [hΨ' u s hs]
    change I.Rooted (m + 1) (I.pi _)
    rw [L.pt_mem hs]; exact hs
  · obtain ⟨u, s, hs, rfl⟩ := hpar a ha
    obtain ⟨u', s', hs', rfl⟩ := hpar a' ha'
    rw [hΨ' u s hs, hΨ' u' s' hs'] at h
    obtain rfl : s = s' := by rw [← L.pt_mem hs u, ← L.pt_mem hs' u', h]
    exact Prod.ext ((L.coset_eq hs u u').mpr h) rfl
  · have hs : I.Rooted (m + 1) (I.pi x) := hx
    obtain ⟨u, hu⟩ := D.orbit (x := I.Pt c e (m + 1) (I.pi x)) (x' := x) (by rw [← P_eq L.hp, ← P_eq L.hp, (L.stab hs).1])
    exact ⟨_, hin u _ hs, by rw [hΨ' u _ hs, hu]⟩
  · obtain ⟨u, s, hs, rfl⟩ := hpar a ha
    have h1 : actP W w (coset W u (I.lab c e (m + 1) s 0), I.lab c e (m + 1) s) = (coset W (w * u) (I.lab c e (m + 1) s 0), I.lab c e (m + 1) s) :=
      Prod.ext (coset_left L.hρ _ _ _) rfl
    rw [h1, hΨ' _ s hs, hΨ' u s hs, act_eq L.hρ, D.act_mul]
    exact ⟨hin _ s hs, rfl⟩
  · have hg := gen_mem L.hρ ha
    obtain ⟨u, s, hs, rfl⟩ := hpar a ha
    obtain ⟨u', s', hs', h'⟩ := hpar _ hg
    set b : W := c * I.lab c e (m + 1) s (Fin.last (m + 1)) * c⁻¹ with hb
    have hl := congrArg Prod.snd h'
    simp only [genP, ← hb] at hl
    have h0 : I.lab c e (m + 1) s' (Fin.succ 0) = b := by rw [← hl]; rfl
    have hr := L.rot hs hs' hb h0 fun i => by rw [← hl]; rfl
    have hv0 : I.lab c e (m + 1) s' 0 = b * I.lab c e (m + 1) s 0 * b⁻¹ := by rw [← hl]; rfl
    have h1 : genP W c (coset W u (I.lab c e (m + 1) s 0), I.lab c e (m + 1) s) = (coset W (u * b⁻¹) (I.lab c e (m + 1) s' 0), I.lab c e (m + 1) s') := by
      refine Prod.ext ?_ (show (genP W c (coset W u (I.lab c e (m + 1) s 0), I.lab c e (m + 1) s)).2 = _ by rw [h'])
      rw [hv0]; exact coset_right L.hρ _ _ _
    rw [h1, hΨ' _ s' hs', hΨ' u s hs, hr, map_smul, D.act_mul, D.act_inv_act]

end psi

theorem unitProof_VI9LAB : Statement := by
  intro n _ W c m hW hc
  have := hW.fin
  have := Fintype.ofFinite W
  refine ⟨exists_inv hW hc, fun I e he => ?_⟩
  obtain ⟨D, g, L⟩ := exists_link I hW hc he
  refine ⟨fun s z => ?_, fun s hs => ?_, fun s s' h h' hl => L.inj h h' hl, L.sur, L.psi_exists, fun Ψ hΨ => L.psi hΨ⟩
  · rw [root_iff L.hp L.hl, ← e_eq (D := D) L.hl]
    constructor
    · intro h
      obtain ⟨x, hx⟩ := D.P_surj (s - z • D.e)
      rw [← hx, D.mem_Q] at h
      push Not at h
      obtain ⟨w, hw, hw1⟩ := h
      exact ⟨x, by rw [P_eq L.hp, hx], w, hw1, by rw [act_eq L.hρ, hw]⟩
    · rintro ⟨x, hx, w, hw1, hw⟩ h
      rw [← hx, P_eq L.hp, D.mem_Q] at h
      exact hw1 (h w (by rw [← act_eq L.hρ, hw]))
  · obtain ⟨y, z, hz, hB⟩ := L.exists_y hs
    obtain ⟨-, h1, h2, h3⟩ := L.main hz hB
    obtain ⟨l1, l2⟩ := L.lab_pt hz hB
    obtain ⟨s1, s2, s3⟩ := L.stab hs
    refine ⟨h1, ⟨(h2 _).mpr l1, fun v hv => ((h2 v).mp hv).trans l1.symm⟩, ⟨(h3 _).mpr l2, fun x hx => ((h3 x).mp hx).trans l2.symm⟩, s1, fun w => ?_, s3⟩
    rw [act_eq L.hρ]; exact s2 w

end VI9LAB
