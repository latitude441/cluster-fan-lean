/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Viii1step
public import Library.Steps.Fanjoin
public import Library.Steps.Fanmocone
public import Library.Steps.Clockcoef
public import Library.Steps.Moallpairs
public import Library.Steps.Rem8
public import Library.Steps.Fanexb
public import Library.Steps.Fanex
public import Library.Steps.Fanreal
public import Library.Steps.Join68
public import Library.Steps.Viii10c
public import Library.Steps.Exa3
public import Library.Steps.Fussfanab

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.all false

namespace FCJOINA

section
open F1 F16 F74 FANCHAR Polynomial
open HXT41 (levIdx)
open FANPLACE (Pl dd ll ip Fs gam)
open VIII1STEP (IsLift IsExp IsCs yS walkW)

/-- the basis `f^0_a`, `a ∈ C`, of `V` that is dual to the vectors `l_a` for the lifts in `[0, h+1]` consists of the roots `f^0_a = C_0 C_1 ⋯ C_(t_a - 1) d_a`. The family `C_t` of Lemma `walk` and the lifts exist and are unique; the `l_a` are a basis; the `f` are a basis of roots; a family is dual to the `l_a` if and only if it is `f`. -/
def DUALWALK : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ a : B → B →₀ ℝ, Lists χ a →
      (∃! C : ℤ → W, IsCs cs χ a C) ∧ (∃! x : B → ℤ × B, ∀ i, IsLift χ (a i) (x i) ∧ 0 ≤ (x i).1 ∧ (x i).1 ≤ χ.order + 1) ∧
      ∀ C : ℤ → W, IsCs cs χ a C → ∀ x : B → ℤ × B, (∀ i, IsLift χ (a i) (x i) ∧ 0 ≤ (x i).1 ∧ (x i).1 ≤ χ.order + 1) →
        (∃ b : Module.Basis B ℝ (B →₀ ℝ), ∀ i, b i = ll χ ω (x i)) ∧
        ∃ f : B → B →₀ ℝ, (∀ i, f i = F16.CoxeterSystem.geometricRepresentation cs ((List.range (x i).1.toNat).map fun n : ℕ => C (n : ℤ)).prod (dd χ (x i))) ∧
          (∃ b : Module.Basis B ℝ (B →₀ ℝ), ∀ i, b i = f i) ∧ (∀ i, f i ∈ roots cs) ∧
          ∀ g : B → B →₀ ℝ, (∀ i j, ip M (g i) (ll χ ω (x j)) = if i = j then 1 else 0) ↔ g = f

end

section
open F1 F16 F74 FANCHAR Polynomial
open HXT41 (levIdx)
open FANPLACE (Pl dd ll ip Fs gam)
open VIII1STEP (IsLift IsExp IsCs yS walkW)
open MOPOLY (MoPoly)
open MOALLPAIRS (IsK)

/-- `d_x = (1 - γ) l_x` for each place, `1 - γ` is invertible, and the numbers `G_ab` of the printed expansion of `d_b` are also the coefficients of `l_b` in the vectors `l_a`, and they are the only ones. -/
def COEF : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω →
      (∀ x, Pl χ x → dd χ x = ll χ ω x - F16.CoxeterSystem.geometricRepresentation cs (gam χ) (ll χ ω x)) ∧
      Function.Bijective (fun v : B →₀ ℝ => v - F16.CoxeterSystem.geometricRepresentation cs (gam χ) v) ∧
      ∀ a : B → B →₀ ℝ, Lists χ a → ∀ b, Pl χ b → (∃ (Z : Finset (ℤ × B)) (G : ℤ × B → ℝ), IsExp χ a b Z G) ∧
        ∀ (Z : Finset (ℤ × B)) (G : ℤ × B → ℝ), IsExp χ a b Z G →
          ll χ ω b = ∑ x ∈ Z, G x • ll χ ω x ∧ ∀ G' : ℤ × B → ℝ, ll χ ω b = ∑ x ∈ Z, G' x • ll χ ω x → ∀ x ∈ Z, G' x = G x

/-- two vertices, of `y` and `x ≠ y` with `-1 ≤ t_y ≤ t_x ≤ h`, are joined by an edge (`d_y ≠ -d_x` and `s_x s_y ⪯ γ`) if and only if `⟨d_y, l_x⟩ = 0`, and if and only if the labels of `x` and `y` are compatible; if `d_y = -d_x`, the product is `-1` and `x = (t_y + h, i_y*)`. -/
def EDGE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ x y : ℤ × B, Pl χ x → Pl χ y → x ≠ y → -1 ≤ y.1 → y.1 ≤ x.1 → x.1 ≤ χ.order →
      ((dd χ y ≠ -dd χ x ∧ F48.absLe cs (rootRefl cs (dd χ x) * rootRefl cs (dd χ y)) (gam χ)) ↔ ip M (dd χ y) (ll χ ω x) = 0) ∧
      (∃! b, b ∈ aPos cs ∧ IsLift χ b x) ∧ (∃! b', b' ∈ aPos cs ∧ IsLift χ b' y) ∧
      (∀ b b' : B →₀ ℝ, b ∈ aPos cs → b' ∈ aPos cs → IsLift χ b x → IsLift χ b' y → b ≠ b' ∧ (Compat χ b b' ↔ ip M (dd χ y) (ll χ ω x) = 0)) ∧
      (dd χ y = -dd χ x → ip M (dd χ y) (ll χ ω x) = -1 ∧
        ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) → x = (y.1 + χ.order, st y.2))

/-- the constant coefficient of the clock polynomial in `m - m_0` is the value of the quotient at `m_0`; for `m_0 = 2 cos θ`, `0 < θ < π/(h+1)`, we have `det(sin(θ E_ab) G_ab) = (sin θ)^n · (this coefficient) · det G` with `sin θ > 0`. So the claim that the coefficient is positive is the sign law; and it is positive. -/
def CONSTC : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → ∃ G : Matrix B B ℝ, IsWindow χ a a' G ∧ G.det ≠ 0 ∧
      (∀ m₀ : ℝ, (taylor m₀ (CLOCKCOEF.clockPol χ a a' G)).coeff 0 = (brM χ a a' G m₀).det / G.det) ∧
      ∀ θ : ℝ, 0 < θ → θ < Real.pi / ((χ.order : ℝ) + 1) →
        (0 < Real.sin θ ∧ (Matrix.of fun i j => Real.sin (θ * (Eab χ a a' i j : ℝ)) * G i j : Matrix B B ℝ).det =
          Real.sin θ ^ Fintype.card B * (taylor (2 * Real.cos θ) (CLOCKCOEF.clockPol χ a a' G)).coeff 0 * G.det) ∧
        (0 < (taylor (2 * Real.cos θ) (CLOCKCOEF.clockPol χ a a' G)).coeff 0 ↔
          ((Matrix.of fun i j => Real.sin (θ * (Eab χ a a' i j : ℝ)) * G i j : Matrix B B ℝ).det ≠ 0 ∧
            SignType.sign (Matrix.of fun i j => Real.sin (θ * (Eab χ a a' i j : ℝ)) * G i j : Matrix B B ℝ).det = SignType.sign G.det)) ∧
        0 < (taylor (2 * Real.cos θ) (CLOCKCOEF.clockPol χ a a' G)).coeff 0

/-- for `D = C` we have `G_ab = δ_ab`, `E_aa = 1` and `P_(C,C) = 1`, and so `P_(C,C^-) = ([h+1]_m)^n`. The cluster `C^-` exists and is unique; `[h+1]_m` is the Chebyshev polynomial `S_h(m)`. -/
def SELFPAIR : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ a : B → B →₀ ℝ, Lists χ a →
      (∃ G : Matrix B B ℝ, IsWindow χ a a G ∧ (∀ i j, G i j = if i = j then 1 else 0) ∧ ∀ i, Eab χ a a i i = 1) ∧
      (∀ P : ℝ[X], MoPoly χ a a P ↔ P = 1) ∧
      ∃ k : B → B →₀ ℝ, (∀ k', IsK χ a k' ↔ k' = k) ∧ Lists χ k ∧ ∀ P : ℝ[X], MoPoly χ a k P ↔ P = Chebyshev.S ℝ (χ.order : ℤ) ^ Fintype.card B

end

section
open F1 F16 F74 FANCHAR
open HXT41 (levIdx)
open FANPLACE (Pl dd ll ip Fs gam)
open VIII1STEP (IsLift IsExp IsCs yS walkW)
open FANEXB (lab dcol lcol node)
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- The place at the time `t` in the window `[0, 4]`, type `A_2` with `I_0 = {0}`. -/
def pt (t : Fin 5) : ℤ × Fin 2 := ((t : ℤ), node t)

/-- the entries of the last columns of the two notation tables, type `A_2` with `I_0 = {1}`: `γ = s_1 s_2`, `h = 3`, the place `(2, 1)`, the diagram symmetry, `σ`, the number of labels, `F_0 = 1`, `κ = √2`, and the order 5 of `R`. -/
def A2NOTA : Prop :=
  ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I 1) W) (χ : Bicolouring cs), χ.colour 0 = false → χ.colour 1 = true →
    ∀ ω : Fin 2 → Fin 2 →₀ ℝ, IsFundamentalWeights (CoxeterMatrix.I 1) ω → ∀ st : Fin 2 → Fin 2,
      (∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) →
      (χ.prod false = cs.simple 0 ∧ χ.prod true = cs.simple 1 ∧ gam χ = cs.simple 0 * cs.simple 1) ∧ χ.order = 3 ∧
      (Pl χ (2, 0) ∧ dd χ (2, 0) = simpleRoot 1 ∧ ll χ ω (2, 0) = (1 / 2 : ℝ) • ω 1 - (1 / 2 : ℝ) • ω 0) ∧
      (st 0 = 1 ∧ st 1 = 0) ∧
      (Pl χ (4, 0) ∧ ((2 : ℤ) + χ.order, st 0) = (5, 1) ∧ Pl χ (5, 1) ∧ ((2 : ℤ) + (χ.order + 2), st 0) = (7, 1) ∧ Pl χ (7, 1)) ∧
      (aPos cs).card = 5 ∧ (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fs χ 0) (simpleRoot i) = simpleRoot i) ∧
      2 * Real.cos (Real.pi / ((χ.order : ℝ) + 1)) = √2 ∧
      ∀ v ∈ verts (cpf cs χ), (Rx χ)^[5] v = v ∧ ∀ n : ℕ, 0 < n → n < 5 → (Rx χ)^[n] v ≠ v

/-- 707-713 and the figure of the strip: the places at the times 0 to 4 with their vectors `d` and `l`, the five labels, the ten products `⟨d_y, l_x⟩`, the compatibility, the five clusters (the pairs of neighbours in the cyclic order 0, 1, 2, 3, 4), and the lifts at the later times. -/
def A2LAB : Prop :=
  ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I 1) W) (χ : Bicolouring cs), χ.colour 0 = false → χ.colour 1 = true →
    ∀ ω : Fin 2 → Fin 2 →₀ ℝ, IsFundamentalWeights (CoxeterMatrix.I 1) ω → ∀ st : Fin 2 → Fin 2,
      (∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) →
      (∀ x : ℤ × Fin 2, (Pl χ x ∧ 0 ≤ x.1 ∧ x.1 ≤ 4) ↔ ∃ t, x = pt t) ∧
      (∀ t, dd χ (pt t) = dcol t ∧ ll χ ω (pt t) = lcol (fun i => (1 / 2 : ℝ) • ω i) t) ∧
      (Function.Injective lab ∧ aPos cs = Finset.univ.image lab ∧ ∀ t, IsLift χ (lab t) (pt t)) ∧
      (∀ s t : Fin 5, s < t → ip (CoxeterMatrix.I 1) (dd χ (pt s)) (ll χ ω (pt t)) = if (t : ℕ) - s = 2 ∨ (t : ℕ) - s = 3 then -1 else 0) ∧
      (∀ s t : Fin 5, s ≠ t → (Compat χ (lab s) (lab t) ↔ t = s + 1 ∨ s = t + 1)) ∧
      (∀ C : Finset (Fin 2 →₀ ℝ), IsCluster χ C ↔ ∃ t : Fin 5, C = {lab t, lab (t + 1)}) ∧
      Function.Injective (fun t : Fin 5 => ({lab t, lab (t + 1)} : Finset (Fin 2 →₀ ℝ))) ∧
      (∀ x, Pl χ x → Pl χ (x.1 + 5, st x.2) ∧ ∀ b, IsLift χ b x → IsLift χ b (x.1 + 5, st x.2)) ∧
      ∀ x : ℤ × Fin 2, -2 ≤ x.1 → x.1 ≤ 6 → ((IsLift χ (lab 0) x ∨ IsLift χ (lab 1) x) ↔ x = (0, 0) ∨ x = (1, 1) ∨ x = (5, 1) ∨ x = (6, 0))

end

section
open F1 F16 F74 FANCHAR
open HXT41 (levIdx)
open FANPLACE (Pl dd ll ip Fs gam)
open VIII1STEP (IsLift IsExp IsCs yS walkW)
open FANEXB (lab dcol lcol node)
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- The clusters of the example: `C`, the labels at the times 0 and 1 -/
noncomputable def aC : Fin 2 → Fin 2 →₀ ℝ := ![lab 0, lab 1]
/-- the cluster `D`: the labels at the times 2 and 3 -/
noncomputable def aD : Fin 2 → Fin 2 →₀ ℝ := ![lab 2, lab 3]
/-- the lifts `a = (0, 1)`, `a' = (1, 2)` of `C`, with the nodes counted from `0` -/
def xC : Fin 2 → ℤ × Fin 2 := ![(0, 0), (1, 1)]
/-- the lifts `b = (2, 1)`, `b' = (3, 2)` of `D`, with the nodes counted from `0` -/
def xD : Fin 2 → ℤ × Fin 2 := ![(2, 0), (3, 1)]
/-- the printed matrix `G` -/
def GG : Matrix (Fin 2) (Fin 2) ℝ := !![-1, -1; 1, 0]
/-- the printed matrix `K` -/
def KK : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, -1]

/-- the vectors of the clusters `C` and `D` of the example, the matrices `G` and `K`, which are inverse to each other, and the numbers `E_ab`: 3 and 4 in the first row and 2 in the second row at the entries with `G_ab ≠ 0`. -/
def A2PAIR : Prop :=
  ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I 1) W) (χ : Bicolouring cs), χ.colour 0 = false → χ.colour 1 = true →
    (Lists χ aC ∧ Lists χ aD ∧ (∀ i, IsLift χ (aC i) (xC i)) ∧ ∀ j, IsLift χ (aD j) (xD j)) ∧
    (dd χ (2, 0) = -dd χ (0, 0) + dd χ (1, 1) ∧ dd χ (3, 1) = -dd χ (0, 0) ∧ dd χ (0, 0) = -dd χ (3, 1) ∧ dd χ (1, 1) = dd χ (2, 0) - dd χ (3, 1)) ∧
    (∀ i j, (xD j).1 - χ.order ≤ (xC i).1 ∧ (xC i).1 ≤ (xD j).1 + 1) ∧
    (IsWindow χ aC aD GG ∧ ∀ G : Matrix (Fin 2) (Fin 2) ℝ, (∀ j, dd χ (xD j) = ∑ i, G i j • dd χ (xC i)) ↔ G = GG) ∧
    (∀ K : Matrix (Fin 2) (Fin 2) ℝ, (∀ i, dd χ (xC i) = ∑ j, K j i • dd χ (xD j)) ↔ K = KK) ∧
    (GG * KK = 1 ∧ KK * GG = 1) ∧
    (∀ i j, Eab χ aC aD i j = (xD j).1 + 1 - (xC i).1) ∧ Eab χ aC aD 0 0 = 3 ∧ Eab χ aC aD 0 1 = 4 ∧ Eab χ aC aD 1 0 = 2 ∧ GG 1 1 = 0

/-- only the times 0 and 1 in the window `[0, 4]` have a lift of `C`; `C_0 = s_1`, `C_1 = s_1 s_2 s_1` (the reflection in `α_1 + α_2`), `C_2 = C_3 = C_4 = 1`, and the product `C_4 C_3 C_2 C_1 C_0` is `s_1 s_2 = γ`. -/
def A2WALK : Prop :=
  ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I 1) W) (χ : Bicolouring cs), χ.colour 0 = false → χ.colour 1 = true →
    (∀ x : ℤ × Fin 2, (FANCONE.Lif χ aC x ∧ 0 ≤ x.1 ∧ x.1 ≤ 4) ↔ x = (0, 0) ∨ x = (1, 1)) ∧
    (∃! C : ℤ → W, IsCs cs χ aC C) ∧ ∀ C : ℤ → W, IsCs cs χ aC C →
      C 0 = cs.simple 0 ∧ C 1 = cs.simple 0 * cs.simple 1 * cs.simple 0 ∧ C 1 = rootRefl cs (simpleRoot 0 + simpleRoot 1) ∧ C 2 = 1 ∧ C 3 = 1 ∧ C 4 = 1 ∧
      C 4 * C 3 * C 2 * C 1 * C 0 = cs.simple 0 * cs.simple 1 ∧ cs.simple 0 * cs.simple 1 = gam χ

/-- for `b = (2, 1)` and `s = 1` the lifts of `C` in `[-1, 3]` are at the times 0 and 1, `l_b = -l_a + l_a'`, and the cut vector is `y^1_C(b) = -γ l_a + l_a'`. -/
def A2CUT : Prop :=
  ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I 1) W) (χ : Bicolouring cs), χ.colour 0 = false → χ.colour 1 = true →
    ∀ ω : Fin 2 → Fin 2 →₀ ℝ, IsFundamentalWeights (CoxeterMatrix.I 1) ω →
      (∀ x : ℤ × Fin 2, (FANCONE.Lif χ aC x ∧ -1 ≤ x.1 ∧ x.1 ≤ 3) ↔ x = (0, 0) ∨ x = (1, 1)) ∧
      ll χ ω (2, 0) = -ll χ ω (0, 0) + ll χ ω (1, 1) ∧
      (∃ (Z : Finset (ℤ × Fin 2)) (G : ℤ × Fin 2 → ℝ), IsExp χ aC (2, 0) Z G) ∧
      ∀ (Z : Finset (ℤ × Fin 2)) (G : ℤ × Fin 2 → ℝ), IsExp χ aC (2, 0) Z G →
        yS χ ω 1 Z G = -F16.CoxeterSystem.geometricRepresentation cs (gam χ) (ll χ ω (0, 0)) + ll χ ω (1, 1)

/-- for `s = 0` the lifts of `D` in the window are `b` and `b'`, no lift of `C` is at a time below 0, so the cut vectors are `l_b` and `l_b'`, and `r_0(C, D) = 1` is the only element with the property of the transition element. -/
def A2TRANS : Prop :=
  ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I 1) W) (χ : Bicolouring cs), χ.colour 0 = false → χ.colour 1 = true →
    ∀ ω : Fin 2 → Fin 2 →₀ ℝ, IsFundamentalWeights (CoxeterMatrix.I 1) ω →
      (∀ b : ℤ × Fin 2, (FANCONE.Lif χ aD b ∧ 0 ≤ b.1 ∧ b.1 ≤ 4) ↔ b = (2, 0) ∨ b = (3, 1)) ∧
      (∀ b : ℤ × Fin 2, b = (2, 0) ∨ b = (3, 1) → (∃ (Z : Finset (ℤ × Fin 2)) (G : ℤ × Fin 2 → ℝ), IsExp χ aC b Z G) ∧
        ∀ (Z : Finset (ℤ × Fin 2)) (G : ℤ × Fin 2 → ℝ), IsExp χ aC b Z G → (∀ x ∈ Z, 0 ≤ x.1) ∧ yS χ ω 0 Z G = ll χ ω b) ∧
      ∀ r : W, (∀ b : ℤ × Fin 2, FANCONE.Lif χ aD b → 0 ≤ b.1 → b.1 ≤ 4 → ∀ (Z : Finset (ℤ × Fin 2)) (G : ℤ × Fin 2 → ℝ), IsExp χ aC b Z G →
          F16.CoxeterSystem.geometricRepresentation cs r (ll χ ω b) = yS χ ω 0 Z G) ↔ r = 1

end

section
open F1 F16 F74 FANCHAR
open HXT41 (levIdx)
open FANPLACE (Pl dd ll ip Fs gam)
open FANEXB (lab dcol lcol node)
open FANREAL (zpw realPart)
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- The vectors `ρ_1(v)` (`c = false`) or `ρ_2(v)` (`c = true`) on the rays of one copy of `CPF(W)`. -/
def RV {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (c : Bool) : Set ((B →₀ ℝ) × (B →₀ ℝ)) :=
  {z | ∃ v ∈ verts (cpf cs χ), z = xiRay χ k ⟨c, v⟩}

/-- The set of the points `(y, 0)` of `V`, for `y` in the orbit of the fundamental weight `ω_i`. -/
def OV {B W : Type} {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) (i : B) : Set ((B →₀ ℝ) × (B →₀ ℝ)) :=
  {z | ∃ g : W, z = (F16.CoxeterSystem.geometricRepresentation cs g ((1 / 2 : ℝ) • ω i), 0)}

/-- The figure of the ring: 30 rays and 150 maximal cones; five planes `ζ^t V`, which meet in `0` only; all vectors `ρ_ν(v)` are in these planes; each plane contains three rays of the first copy and three of the second, at the printed positions; multiplication by `ζ` goes to the next plane and exchanges the two copies. -/
def A2RING : Prop :=
  ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I 1) W) (χ : Bicolouring cs), χ.colour 0 = false → χ.colour 1 = true →
    ∀ ω : Fin 2 → Fin 2 →₀ ℝ, IsFundamentalWeights (CoxeterMatrix.I 1) ω → ∀ k, IsDecoration cs χ k →
      ((faces (Xi cs χ ω k) 0).card = 30 ∧ (faces (Xi cs χ ω k) 3).card = 150) ∧
      ((∀ z, zpw χ 5 z = -z) ∧ ∀ t : ℤ, zpw χ 1 '' (zpw χ t '' realPart (Fin 2)) = zpw χ (t + 1) '' realPart (Fin 2)) ∧ zpw χ 5 '' realPart (Fin 2) = realPart (Fin 2) ∧
      (∀ s t : Fin 5, s ≠ t → zpw χ s '' realPart (Fin 2) ∩ zpw χ t '' realPart (Fin 2) = {0}) ∧
      (∀ c, ∀ z ∈ RV χ k c, ∃ t : Fin 5, z ∈ zpw χ t '' realPart (Fin 2)) ∧
      (∀ t : Fin 5, RV χ k false ∩ zpw χ t '' realPart (Fin 2) = zpw χ t '' OV cs ω (node t) ∧ RV χ k true ∩ zpw χ t '' realPart (Fin 2) = zpw χ t '' OV cs ω (1 - node t) ∧
        (RV χ k false ∩ zpw χ t '' realPart (Fin 2)).ncard = 3 ∧ (RV χ k true ∩ zpw χ t '' realPart (Fin 2)).ncard = 3) ∧
      ∀ (c : Bool) (t : ℤ), zpw χ 1 '' (RV χ k c ∩ zpw χ t '' realPart (Fin 2)) = RV χ k (!c) ∩ zpw χ (t + 1) '' realPart (Fin 2)

end

section
open F1 F16 F74 CLCHART
open FANCHAR (Lists lft time num IsWindow)
open HXT41 (levIdx)
open FANPLACE (Pl)
open VIII10A (TT Lbl)
open JOIN68 (IsPi IsTheta)
open FANEXB (sec)
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section D
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

open Classical in
/-- The function on the labels with the value `x` at the label `v` and the value `0` at all other labels. -/
noncomputable def dlt (cs : CoxeterSystem M W) (v : B →₀ ℝ) (x : ℝ) : Lbl cs → ℝ := fun b => if b.1 = v then x else 0

/-- The quadrant of the pair `(C, D) = ({v}, {v'})` in `𝒯 × 𝒯`: the points `(φ, ψ)` with `supp ψ ⊆ {v}` and `supp φ ⊆ {v'}`. -/
def Quad (χ : Bicolouring cs) (v v' : B →₀ ℝ) : Set (TT χ × TT χ) := {p | (∀ b, p.2.1 b ≠ 0 → b.1 = v) ∧ ∀ b, p.1.1 b ≠ 0 → b.1 = v'}
end D

/-- The label of the first copy and the label of the second copy on the sector between `ζ^j ω` and `ζ^(j+1) ω`; `-α` is `a_0` and `α` is `a_2`. -/
noncomputable def fst8 : Fin 8 → Fin 1 →₀ ℝ :=
  ![-simpleRoot 0, simpleRoot 0, simpleRoot 0, -simpleRoot 0, -simpleRoot 0, simpleRoot 0, simpleRoot 0, -simpleRoot 0]
/-- The label of the second copy on the same sector. -/
noncomputable def snd8 : Fin 8 → Fin 1 →₀ ℝ :=
  ![-simpleRoot 0, -simpleRoot 0, simpleRoot 0, simpleRoot 0, -simpleRoot 0, -simpleRoot 0, simpleRoot 0, simpleRoot 0]

/-- the text and the caption on the map `Π` in type `A_1`. -/
def A1MAP : Prop :=
  ∀ (M : CoxeterMatrix (Fin 1)) (W : Type) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs), χ.colour 0 = false →
    ∀ ω : Fin 1 → Fin 1 →₀ ℝ, IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → (∃! P : VC cs → TT χ × TT χ, IsPi cs χ k P) ∧ ∀ P : VC cs → TT χ × TT χ, IsPi cs χ k P →
      -- the two labels, with lifts at the times 0 and 2; the group
      ((aPos cs : Set (Fin 1 →₀ ℝ)) = {-simpleRoot 0, simpleRoot 0} ∧ (-simpleRoot 0 : Fin 1 →₀ ℝ) ≠ simpleRoot 0 ∧ VIII1STEP.IsLift χ (-simpleRoot 0) (0, 0) ∧ VIII1STEP.IsLift χ (simpleRoot 0) (2, 0) ∧ Nat.card W = 2) ∧
      -- eight sectors
      ({K | ∃ f ∈ facets (Xi cs χ ω k), K = coneOf (xiRay χ k) f} = Set.range (fun j : Fin 8 => sec χ (ω 0) j) ∧ Function.Injective (fun j : Fin 8 => sec χ (ω 0) j)) ∧
      -- four quadrants
      ((∀ p : TT χ × TT χ, ∃ v ∈ aPos cs, ∃ v' ∈ aPos cs, p ∈ Quad χ v v') ∧
        ∀ v ∈ aPos cs, ∀ v' ∈ aPos cs, ∀ u ∈ aPos cs, ∀ u' ∈ aPos cs, Quad χ v v' = Quad χ u u' → v = u ∧ v' = u') ∧
      -- the image of each sector is a quadrant; the sectors with `C = D` are those for even `j`
      (∀ j : Fin 8, P '' (toVC cs '' sec χ (ω 0) j) = Quad χ (fst8 j) (snd8 j)) ∧ (∀ j : Fin 8, fst8 j = snd8 j ↔ (j : ℕ) % 2 = 0) ∧
      -- each quadrant is the image of two sectors, one for each element of `W`
      (∀ v ∈ aPos cs, ∀ v' ∈ aPos cs, ∃ j : Fin 8, (∀ i : Fin 8, P '' (toVC cs '' sec χ (ω 0) i) = Quad χ v v' ↔ i = j ∨ i = j + 4) ∧
        ∀ g : W, (g = 1 → CLSTAB.act cs g '' sec χ (ω 0) j = sec χ (ω 0) j) ∧ (g ≠ 1 → CLSTAB.act cs g '' sec χ (ω 0) j = sec χ (ω 0) (j + 4 : Fin 8))) ∧
      -- the axis of `ψ` belongs to the first copy, the axis of `φ` to the second copy
      (∀ v ∈ verts (cpf cs χ), ∀ y : ℝ, 0 ≤ y →
        (P (toVC cs (y • xiRay χ k ⟨false, v⟩))).1.1 = 0 ∧ (P (toVC cs (y • xiRay χ k ⟨false, v⟩))).2.1 = dlt cs v.root y ∧
        (P (toVC cs (y • xiRay χ k ⟨true, v⟩))).1.1 = dlt cs v.root y ∧ (P (toVC cs (y • xiRay χ k ⟨true, v⟩))).2.1 = 0) ∧
      -- `𝒮` corresponds to `𝒯 × 𝒯` without the image of `0`
      ((P 0).1.1 = 0 ∧ (P 0).2.1 = 0 ∧ P '' Reg cs = {p | p ≠ P 0}) ∧
      (∃ (A : TropAtlas) (s₀ : A.V) (e : Fin 1 ≃ A.I s₀), ∀ i j, A.v s₀ (e i) (e j) = v0 χ i j) ∧
      ∀ (A : TropAtlas) (s₀ : A.V) (e : Fin 1 ≃ A.I s₀), (∀ i j, A.v s₀ (e i) (e j) = v0 χ i j) → (∃! T : TT χ ≃ₜ A.X, IsTheta cs χ A s₀ e T) ∧
        ∀ T : TT χ ≃ₜ A.X, IsTheta cs χ A s₀ e T → ∀ p : TT χ × TT χ, (T p.1, T p.2) ∈ A.S ↔ p ≠ P 0

end

section
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
open F1 F16 F74 FANCHAR
open HXT41 (levIdx)
open FANPLACE (Pl dd ll ip Fs gam)
open FANEXB (lab dcol lcol node)
open EXA3 (IsA3 eA uv sg Cor)
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- the corner `e_A'` is on the face of the cube with the midpoint `½ e_A`: this midpoint is `u_i` or `-u_i`, and the corner has the sign `+` or `-` at `u_i` -/
def OnFace (A A' : Finset (Fin 4)) : Prop := ∃ i, ((1 / 2 : ℝ) • eA A = uv i ∧ sg A' i = 1) ∨ ((1 / 2 : ℝ) • eA A = -uv i ∧ sg A' i = -1)

/-- `{e_A, e_A'}` is an edge of the Coxeter complex: the two points are `w ω_i` and `w ω_j`, `i ≠ j` -/
def CoxEdge (cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))) (ω : Fin 3 → Fin 3 →₀ ℝ) (A A' : Finset (Fin 4)) : Prop :=
  ∃ (w : Equiv.Perm (Fin 4)) (i j : Fin 3), i ≠ j ∧ eA A = F16.CoxeterSystem.geometricRepresentation cs w ((1 / 2 : ℝ) • ω i) ∧
    eA A' = F16.CoxeterSystem.geometricRepresentation cs w ((1 / 2 : ℝ) • ω j)

/-- the last sentence of the caption and the frame for it: the cones of the doubled fan in `V` are the faces of the Coxeter fan; an edge of the Coxeter complex of type `A_3` joins the midpoint of a face of the cube to a corner of this face, and each such pair is an edge, or it is an edge of the cube; two midpoints are never joined; each face has four corners. -/
def CUBEEDGE : Prop :=
  ∀ (cs : CoxeterSystem (CoxeterMatrix.A 3) (Equiv.Perm (Fin 4))) (χ : Bicolouring cs), IsA3 cs χ → ∀ ω : Fin 3 → Fin 3 →₀ ℝ, IsFundamentalWeights (CoxeterMatrix.A 3) ω →
    (∀ k, IsDecoration cs χ k → {K | K ∈ FANZETA.cones cs χ ω k ∧ K ⊆ FANREAL.realPart (Fin 3)} = {K | ∃ w J, K = FANREAL.chamberFace cs ω w J}) ∧
    (∀ (w : Equiv.Perm (Fin 4)) (i : Fin 3), ∃ A : Finset (Fin 4), A.card = (i : ℕ) + 1 ∧ F16.CoxeterSystem.geometricRepresentation cs w ((1 / 2 : ℝ) • ω i) = eA A) ∧
    (∀ A A' : Finset (Fin 4), A.card = 2 → Cor A' → (CoxEdge cs ω A A' ↔ OnFace A A')) ∧
    (∀ A A' : Finset (Fin 4), Cor A → Cor A' → (CoxEdge cs ω A A' ↔ (Finset.univ.filter fun i => sg A i ≠ sg A' i).card = 1)) ∧
    (∀ A A' : Finset (Fin 4), A.card = 2 → A'.card = 2 → ¬ CoxEdge cs ω A A') ∧
    (∀ A : Finset (Fin 4), A.card = 2 → (Finset.univ.filter fun A' : Finset (Fin 4) => Cor A' ∧ (A' ⊆ A ∨ A ⊆ A')).card = 4 ∧ ∀ A', Cor A' → (OnFace A A' ↔ A' ⊆ A ∨ A ⊆ A'))

/-! ### The pentagon -/

/-- `e_A ∈ V` for the subsets `A` of the three letters, in the basis of the simple roots `α_i = e_i - e_(i+1)`; its coordinates in `ℝ³` are `1_A(z) - |A|/3` -/
noncomputable def eB (A : Finset (Fin 3)) : Fin 2 →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm fun i => ∑ z : Fin 3, if z ≤ i.castSucc then ((if z ∈ A then (1 : ℝ) else 0) - (A.card : ℝ) / 3) else 0

/-- the coordinates in `ℝ³` -/
noncomputable def crB (v : Fin 2 →₀ ℝ) (z : Fin 3) : ℝ := ∑ i : Fin 2, v i * ((if z = i.castSucc then 1 else 0) - (if z = i.succ then 1 else 0))

/-- the `n` consecutive corners `k, k + 1, …, k + n - 1` of the pentagon -/
def s5 (k : ZMod 5) (n : ℕ) : Finset (ZMod 5) := (Finset.range n).image fun j : ℕ => k + (j : ZMod 5)

/-- the two sides of the diagonal of the place `(t, i)` in the window `0 ≤ t ≤ 4`: the ends are `(t - i)/2` and `(t + i)/2 + 2`, the node `i = node t` counted from `0` -/
def sA (t : Fin 5) : Finset (ZMod 5) := s5 ((((t : ℕ) - (node t : ℕ)) / 2 : ℕ) : ZMod 5) ((node t : ℕ) + 3)
/-- the other side of the same diagonal -/
def sB (t : Fin 5) : Finset (ZMod 5) := s5 ((((t : ℕ) + (node t : ℕ)) / 2 + 2 : ℕ) : ZMod 5) (4 - (node t : ℕ))

/-- the labelled diagonal: the labels in `A` are on the first side, the other labels are on the second side -/
def ld5 (t : Fin 5) (A : Finset (Fin 3)) : Finset (Finset (ZMod 5) × Finset (Fin 3)) := {(sA t, A), (sB t, Aᶜ)}

/-- `X` is the set of the corners of a polygon of the dissection `𝒟` (each diagonal is given by its two sides): a maximal set of corners that no diagonal separates -/
def Pol5 (𝒟 : Finset (Finset (Finset (ZMod 5)))) (X : Finset (ZMod 5)) : Prop :=
  (∀ d ∈ 𝒟, ∃ P ∈ d, X ⊆ P) ∧ ∀ Y, X ⊆ Y → (∀ d ∈ 𝒟, ∃ P ∈ d, Y ⊆ P) → Y = X

/-- the picture with the diagonals `𝒟` and the label `c` in the polygon `f c`: the polygons are the sets `f c`, and a polygon with `k + 2` corners gets `k` labels -/
def Lab5 (𝒟 : Finset (Finset (Finset (ZMod 5)))) (f : Fin 3 → Finset (ZMod 5)) : Prop :=
  (∀ c, Pol5 𝒟 (f c)) ∧ ∀ X, Pol5 𝒟 X → X.card = (Finset.univ.filter fun c => f c = X).card + 2

/-- the labelled diagonals of the picture: a side of a diagonal gets the labels of all polygons on this side -/
def ldd5 (𝒟 : Finset (Finset (Finset (ZMod 5)))) (f : Fin 3 → Finset (ZMod 5)) : Finset (Finset (Finset (ZMod 5) × Finset (Fin 3))) :=
  𝒟.image fun d => d.image fun P => (P, Finset.univ.filter fun c => f c ⊆ P)

/-- the diagonal of the pentagon with the ends `a` and `b` -/
def dE5 (a b : ZMod 5) : Finset (Finset (ZMod 5)) := {s5 a ((b - a).val + 1), s5 b ((a - b).val + 1)}

/-- the caption with the three drawn faces of `CPF(𝔖_3)`, and the model of the pentagon that the drawing uses. -/
def PENT : Prop :=
  (∃ (cs : CoxeterSystem (CoxeterMatrix.I 1) (Equiv.Perm (Fin 3))) (χ : Bicolouring cs), cs.simple 0 = Equiv.swap 0 1 ∧ cs.simple 1 = Equiv.swap 1 2 ∧ χ.colour 0 = false ∧ χ.colour 1 = true) ∧
  ∀ (cs : CoxeterSystem (CoxeterMatrix.I 1) (Equiv.Perm (Fin 3))) (χ : Bicolouring cs), cs.simple 0 = Equiv.swap 0 1 → cs.simple 1 = Equiv.swap 1 2 →
    χ.colour 0 = false → χ.colour 1 = true →
    ((∀ A z, crB (eB A) z = (if z ∈ A then 1 else 0) - (A.card : ℝ) / 3) ∧
      (∀ ω, IsFundamentalWeights (CoxeterMatrix.I 1) ω → ∀ i : Fin 2, (1 / 2 : ℝ) • ω i = eB (Finset.univ.filter fun z => z ≤ i.castSucc)) ∧
      ∀ w A, F16.CoxeterSystem.geometricRepresentation cs w (eB A) = eB (A.image w)) ∧
    ∃ D : CPFVtx (Fin 2) → Finset (Finset (ZMod 5) × Finset (Fin 3)),
      (∀ (t : Fin 5) (A : Finset (Fin 3)), A.card = (node t : ℕ) + 1 → (⟨lab t, eB A⟩ : CPFVtx (Fin 2)) ∈ verts (cpf cs χ) ∧ D ⟨lab t, eB A⟩ = ld5 t A) ∧
      (∀ v ∈ verts (cpf cs χ), ∃ (t : Fin 5) (A : Finset (Fin 3)), A.card = (node t : ℕ) + 1 ∧ v = ⟨lab t, eB A⟩) ∧
      Set.BijOn D (verts (cpf cs χ)) {L | ∃ (a : ZMod 5) (A : Finset (Fin 3)), A.card = 1 ∧ L = {(s5 a 3, A), (s5 (a + 2) 4, Aᶜ)}} ∧
      (∀ v ∈ verts (cpf cs χ), ∀ v' ∈ verts (cpf cs χ), v ≠ v' → (({v, v'} : Finset (CPFVtx (Fin 2))) ∈ cpf cs χ ↔ ∃ p ∈ D v, ∃ p' ∈ D v', p.1 ⊆ p'.1 ∧ p.2 ⊆ p'.2)) ∧
      (∀ s ∈ cpf cs χ, s.card ≤ 2) ∧
      ∃ v v₁ v₂ : CPFVtx (Fin 2), v ≠ v₁ ∧ v ≠ v₂ ∧ v₁ ≠ v₂ ∧ ({v} : Finset (CPFVtx (Fin 2))) ∈ cpf cs χ ∧ ({v, v₁} : Finset (CPFVtx (Fin 2))) ∈ cpf cs χ ∧ ({v₁, v₂} : Finset (CPFVtx (Fin 2))) ∈ cpf cs χ ∧
        (Lab5 {dE5 0 2} ![{0, 1, 2}, {0, 2, 3, 4}, {0, 2, 3, 4}] ∧ ({v} : Finset (CPFVtx (Fin 2))).image D = ldd5 {dE5 0 2} ![{0, 1, 2}, {0, 2, 3, 4}, {0, 2, 3, 4}]) ∧
        (Lab5 {dE5 0 2, dE5 0 3} ![{0, 1, 2}, {0, 2, 3}, {0, 3, 4}] ∧ ({v, v₁} : Finset (CPFVtx (Fin 2))).image D = ldd5 {dE5 0 2, dE5 0 3} ![{0, 1, 2}, {0, 2, 3}, {0, 3, 4}]) ∧
        (Lab5 {dE5 1 3, dE5 0 3} ![{0, 1, 3}, {1, 2, 3}, {0, 3, 4}] ∧ ({v₁, v₂} : Finset (CPFVtx (Fin 2))).image D = ldd5 {dE5 1 3, dE5 0 3} ![{0, 1, 3}, {1, 2, 3}, {0, 3, 4}]) ∧
        ({v, v₁} : Finset (CPFVtx (Fin 2))) ∩ {v₁, v₂} = {v₁} ∧ D v₁ = {({0, 1, 2, 3}, {0, 1}), ({3, 4, 0}, {2})} ∧ dE5 0 3 = {{0, 1, 2, 3}, {3, 4, 0}}

end

/-- all clauses. -/
def UNIT_FCJOINA : Prop := DUALWALK ∧ COEF ∧ EDGE ∧ CONSTC ∧ SELFPAIR ∧ A2NOTA ∧ A2LAB ∧ A2PAIR ∧ A2WALK ∧ A2CUT ∧ A2TRANS ∧ A2RING ∧ A1MAP ∧ CUBEEDGE ∧ PENT

end FCJOINA

namespace FCJOINA

section
open F1 F16 F74 FANCHAR Polynomial
open HXT41 (levIdx)
open FANPLACE (Pl dd ll ip Fs gam)
open VIII1STEP (IsLift IsExp IsCs yS walkW)

section P
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : F74.IsFundamentalWeights M ω)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

theorem rep_one (v : B →₀ ℝ) : ρ 1 v = v := F16.Glue.geometricRepresentation_one_apply cs v

theorem win_unique {v : B →₀ ℝ} {x y : ℤ × B} (hM : IsIrreducible M) (s : ℤ) (hx : IsLift χ v x) (hy : IsLift χ v y) (h1 : s ≤ x.1) (h2 : x.1 ≤ s + χ.order + 1) (h3 : s ≤ y.1) (h4 : y.1 ≤ s + χ.order + 1) : x = y := by
  obtain ⟨-, m, a1, a2⟩ := hx
  obtain ⟨-, n, b1, b2⟩ := hy
  have h : m = n := FANTWO.time_inj cs χ (v := v) (s := s) (by omega) (by omega) (by omega) (by omega)
  subst h
  exact VIII1STEP.place_ext cs χ hM (a1.trans b1.symm) (a2.trans b2.symm)

/-- one lift in each window -/
theorem win_lift {v : B →₀ ℝ} (hM : IsIrreducible M) (hv : v ∈ aPos cs) (s : ℤ) : ∃ x, IsLift χ v x ∧ s ≤ x.1 ∧ x.1 ≤ s + χ.order + 1 := by
  have hp : (0 : ℤ) < (χ.order : ℤ) + 2 := by positivity
  set m := -((levIdx χ v - s) / ((χ.order : ℤ) + 2)) with hm
  obtain ⟨x, h1, h2, h3⟩ := VIII1STEP.lift_exists cs χ hM hv m
  refine ⟨x, ⟨h1, m, h2, h3⟩, ?_⟩
  have e := Int.emod_add_mul_ediv (levIdx χ v - s : ℤ) ((χ.order : ℤ) + 2)
  have e1 := Int.emod_nonneg (levIdx χ v - s : ℤ) hp.ne'
  have e2 := Int.emod_lt_of_pos (levIdx χ v - s : ℤ) hp
  rw [h2]; unfold time
  constructor <;> (rw [hm]; nlinarith)

theorem win_lifts {a : B → B →₀ ℝ} (hM : IsIrreducible M) (ha : Lists χ a) (s : ℤ) : ∃! x : B → ℤ × B, ∀ i, IsLift χ (a i) (x i) ∧ s ≤ (x i).1 ∧ (x i).1 ≤ s + χ.order + 1 := by
  choose x hx using fun i => win_lift cs χ hM (FANCHAR.mem_ap cs χ ha i) s
  exact ⟨x, hx, fun y hy => funext fun i => win_unique cs χ hM s (hy i).1 (hx i).1 (hy i).2.1 (hy i).2.2 (hx i).2.1 (hx i).2.2⟩

include hM hω in
/-- lifts of a cluster in a window: the products -/
theorem lift_ip {a : B → B →₀ ℝ} (ha : Lists χ a) {s : ℤ} {x : B → ℤ × B} (hx : ∀ i, IsLift χ (a i) (x i) ∧ s ≤ (x i).1 ∧ (x i).1 ≤ s + χ.order + 1) {i j : B} (h : (x i).1 ≤ (x j).1) :
    ip M (dd χ (x i)) (ll χ ω (x j)) = if i = j then 1 else 0 := by
  have hij : x i = x j ↔ i = j := by
    refine ⟨fun e => ?_, fun e => by rw [e]⟩
    have h1 := (hx i).1
    rw [e] at h1
    exact ha.1 (VIII1STEP.lift_label cs χ (FANCHAR.mem_ap cs χ ha i) (FANCHAR.mem_ap cs χ ha j) hM h1 (hx j).1)
  rcases h.lt_or_eq with h | h
  · rw [FANBRU.van cs χ hM hω ha (VIII1STEP.lif_iff.2 ⟨j, (hx j).1⟩) (VIII1STEP.lif_iff.2 ⟨i, (hx i).1⟩) h (by linarith [(hx i).2.1, (hx j).2.2]), ite_eq_right]
    rintro rfl; exact lt_irrefl _ h
  · rw [FANPLACE.n1e cs χ hM hω (hx i).1.1 (hx j).1.1 h]
    by_cases e : i = j
    · rw [ite_eq_left (hij.2 e), ite_eq_left e]
    · rw [ite_eq_right (fun h => e (hij.1 h)), ite_eq_right e]

theorem walk_inv {C : ℤ → W} (hC : ∀ s, C s * C s = 1) (n : ℕ) : ((List.range n).map fun k : ℕ => C (k : ℤ)).prod * walkW C 0 n = 1 := by
  induction n with
  | zero => simp [walkW]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, walkW]
    simp only [List.map_cons, List.map_nil, List.prod_singleton, zero_add]
    rw [mul_assoc, ← mul_assoc (C n), hC, one_mul, ih]

include cs in
/-- a family with a dual family is a basis -/
theorem basis_of_dual (f l : B → B →₀ ℝ) (h : ∀ i j, ip M (f i) (l j) = if i = j then 1 else 0) :
    (∃ b : Module.Basis B ℝ (B →₀ ℝ), ∀ i, b i = f i) ∧ ∃ b : Module.Basis B ℝ (B →₀ ℝ), ∀ i, b i = l i := by
  have key : ∀ f l : B → B →₀ ℝ, (∀ i j, ip M (f i) (l j) = if i = j then 1 else 0) → ∃ b : Module.Basis B ℝ (B →₀ ℝ), ∀ i, b i = f i := by
    intro f l h
    have li : LinearIndependent ℝ f := by
      rw [Fintype.linearIndependent_iff]
      intro g hg j
      have h1 : ip M (∑ i, g i • f i) (l j) = g j := by
        rw [FANPLACE.ip_sum]
        rw [Finset.sum_eq_single j]
        · rw [FANPLACE.ip_smul, h, ite_eq_left rfl, mul_one]
        · intro i _ hi; rw [FANPLACE.ip_smul, h, ite_eq_right hi, mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [← h1, hg]; unfold ip; rw [map_zero, LinearMap.zero_apply, mul_zero]
    have hc : Fintype.card B = Module.finrank ℝ (B →₀ ℝ) := by rw [Module.finrank_finsupp_self]
    by_cases hB : Nonempty B
    · exact ⟨basisOfLinearIndependentOfCardEqFinrank li hc, fun i => by rw [coe_basisOfLinearIndependentOfCardEqFinrank]⟩
    · exact ⟨Finsupp.basisSingleOne, fun i => absurd ⟨i⟩ hB⟩
  exact ⟨key f l h, key l f fun i j => by rw [FANPLACE.ip_symm, h]; simp only [eq_comm]⟩

end P

theorem dualwalk : DUALWALK := by
  intro B W _ _ M _ _ cs hM χ ω hω a ha
  refine ⟨VIII1STEP.isCs_exists cs χ hM hω a, by simpa only [zero_add] using win_lifts cs χ hM ha 0, fun C hC x hx => ?_⟩
  have hx' : ∀ i, IsLift χ (a i) (x i) ∧ 0 ≤ (x i).1 ∧ (x i).1 ≤ 0 + χ.order + 1 := by simpa only [zero_add] using hx
  have hsq := ((VIII1STEP.l31 cs χ hM hω a ha).2.2.2 C hC).1
  set f : B → B →₀ ℝ := fun i => F16.CoxeterSystem.geometricRepresentation cs ((List.range (x i).1.toNat).map fun n : ℕ => C (n : ℤ)).prod (dd χ (x i)) with hf
  have hd : ∀ i j, ip M (f i) (ll χ ω (x j)) = if i = j then 1 else 0 := by
    intro i j
    have hn : (((x i).1.toNat : ℕ) : ℤ) = (x i).1 := Int.toNat_of_nonneg (hx i).2.1
    have e : ll χ ω (x j) = F16.CoxeterSystem.geometricRepresentation cs ((List.range (x i).1.toNat).map fun n : ℕ => C (n : ℤ)).prod (F16.CoxeterSystem.geometricRepresentation cs (walkW C 0 (x i).1.toNat) (ll χ ω (x j))) := by
      rw [← FANPLACE.mulA, walk_inv hsq, rep_one]
    rw [hf, e]
    simp only
    rw [FANPLACE.ip_rep, VIII1STEP.walk_l cs χ hM hω ha hC (VIII1STEP.lif_iff.2 ⟨j, (hx j).1⟩) (hx j).2.1 (hx' j).2.2 _ (by rw [hn]; linarith [(hx i).2.2]), hn, zero_add]
    split_ifs with h1 h2 h2
    · rw [lift_ip cs χ hM hω ha hx' h1, ite_eq_left h2]
    · rw [lift_ip cs χ hM hω ha hx' h1, ite_eq_right h2]
    · subst h2; exact absurd le_rfl h1
    · rw [← FANPLACE.ll_2, FANPLACE.n4b cs χ hM hω (hx i).1.1 (hx j).1.1, lift_ip cs χ hM hω ha hx' (le_of_not_ge h1), ite_eq_right (fun e => h2 e.symm), neg_zero]
  have hb := basis_of_dual cs f _ hd
  refine ⟨hb.2, f, fun i => rfl, hb.1, fun i => ?_, fun g => ⟨fun hg => funext fun i => ?_, fun hg => by rw [hg]; exact hd⟩⟩
  · exact ⟨((List.range (x i).1.toNat).map fun n : ℕ => C (n : ℤ)).prod * Fs χ (x i).1, (x i).2, by rw [FANPLACE.mulA]; rfl⟩
  · refine sub_eq_zero.1 (VIII1STEP.sepW cs χ hM hω ha 0 fun y hy h0 h1 => ?_)
    obtain ⟨j, hj⟩ := VIII1STEP.lif_iff.1 hy
    rw [win_unique cs χ hM 0 hj (hx j).1 h0 h1 (hx' j).2.1 (hx' j).2.2, FANPLACE.ip_symm, FANPLACE.ip_sub, hg, hd, sub_self]

end

section
open F1 F16 F74 FANCHAR Polynomial
open HXT41 (levIdx)
open FANPLACE (Pl dd ll ip Fs gam)
open VIII1STEP (IsLift IsExp IsCs yS walkW)
open MOPOLY (MoPoly)
open MOALLPAIRS (IsK)

section P
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : F74.IsFundamentalWeights M ω)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

include hM hω in
theorem gam_bij : Function.Bijective (fun v : B →₀ ℝ => v - ρ (gam χ) v) := by
  have h : Function.Injective (LinearMap.id - ρ (gam χ) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hv' : ρ (gam χ) v = v := (sub_eq_zero.1 (show v - ρ (gam χ) v = 0 from hv)).symm
    have h0 : ∀ x, Pl χ x → ip M (dd χ x) v = 0 := by
      intro x hx
      rw [FANPLACE.n4a cs χ hM hω hx, FANPLACE.ip_sub]
      nth_rw 2 [← hv']
      rw [FANPLACE.ip_rep, sub_self]
    refine FANPLACE.om_ext cs hω fun i => ?_
    have h1 : ip M (simpleRoot i) v = 0 := by
      by_cases hc : χ.colour i = false
      · have := h0 (0, i) (by unfold Pl; simpa using hc)
        unfold dd at this
        rwa [FANPLACE.Fs_zero, rep_one] at this
      · have hp : Pl χ ((-1 : ℤ), i) := by unfold Pl; simpa using hc
        have := h0 _ hp
        have e := FANPLACE.dd_succ cs χ hp
        rw [show (-1 : ℤ) + 1 = 0 by norm_num, FANPLACE.Fs_zero, rep_one] at e
        rw [e, FANPLACE.ip_neg, this, neg_zero]
    unfold ip at h1
    rw [map_zero]; linarith
  exact ⟨h, LinearMap.surjective_of_injective h⟩

theorem coef : COEF := by
  intro B W _ _ M _ _ cs hM χ ω hω
  refine ⟨fun x hx => FANPLACE.n4a cs χ hM hω hx, gam_bij cs χ hM hω, fun a ha b hb => ⟨(VIII1STEP.l35 cs χ hM hω a ha).1 b hb, fun Z G hG => ?_⟩⟩
  obtain ⟨T, hT⟩ := VIII1STEP.lam_exists cs χ hM hω
  have e : ll χ ω b = ∑ x ∈ Z, G x • ll χ ω x := by
    rw [← hT b hb, hG.2, map_sum]
    exact Finset.sum_congr rfl fun x hx => by rw [map_smul, hT x (hG.1 x hx).1.1]
  refine ⟨e, fun G' h x hx => ?_⟩
  have hF := VIII1STEP.fam_lif cs χ hM hω ha (b.1 - χ.order) (Z := Z) fun x hx => ⟨(hG.1 x hx).1, (hG.1 x hx).2.1, by linarith [(hG.1 x hx).2.2]⟩
  have hi := ((FANPLACE.tri B W M cs hM χ ω hω _ _ hF).2).2
  rw [Fintype.linearIndependent_iff] at hi
  have h0 : ∑ z : Z, (G' z - G z) • ll χ ω z = 0 := by
    rw [Finset.sum_coe_sort Z fun z => (G' z - G z) • ll χ ω z, Finset.sum_congr rfl fun z _ => sub_smul (G' z) (G z) _, Finset.sum_sub_distrib, ← h, ← e, sub_self]
  exact sub_eq_zero.1 (hi _ h0 ⟨x, hx⟩)

include hM hω in
/-- the lifts of a label, for the places of one shift orbit -/
theorem lab_of_lift {b : B →₀ ℝ} (hb : b ∈ aPos cs) {x : ℤ × B} (hx : IsLift χ b x) : FANJOIN.lab χ (F16.opp cs Set.univ) x = b := by
  have hst := VIII1STEP.opp_spec cs
  have hT : ∀ y, Pl χ y → (fun y => {b | b ∈ aPos cs ∧ IsLift χ b y}) (FANJOIN.T cs χ (F16.opp cs Set.univ) y) = (fun y => {b | b ∈ aPos cs ∧ IsLift χ b y}) y := by
    intro y hy
    have key : ∀ {c}, IsLift χ c y → IsLift χ c (FANJOIN.T cs χ (F16.opp cs Set.univ) y) := by
      rintro c ⟨-, m, h1, h2⟩
      have := VIII1STEP.sh_lift cs χ hM hy h1 h2
      refine ⟨FANJOIN.pl_T cs χ hM hst hy, m + 1, ?_, ?_⟩
      · rw [FANTWO.time_succ, ← h1]; unfold FANJOIN.T; ring
      · have e : FANJOIN.T cs χ (F16.opp cs Set.univ) y = VIII1STEP.shP χ y := by unfold FANJOIN.T VIII1STEP.shP; rw [add_assoc]
        rw [e]; exact this.2.2
    ext c
    refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, key h.2⟩⟩
    obtain ⟨d, hd, m, h1, h2⟩ := VIII1STEP.label_exists cs χ hM hω hy
    rw [VIII1STEP.lift_label cs χ h.1 hd hM h.2 (key ⟨hy, m, h1, h2⟩)]
    exact ⟨hy, m, h1, h2⟩
  have h1 := FANJOIN.shf_ind cs χ hM hst (fun y => {b | b ∈ aPos cs ∧ IsLift χ b y}) hT hx.1 (-FANJOIN.num χ x)
  have h2 : IsLift χ b (FANJOIN.shf χ (F16.opp cs Set.univ) (-FANJOIN.num χ x) x) := by
    have : b ∈ (fun y => {b | b ∈ aPos cs ∧ IsLift χ b y}) x := ⟨hb, hx⟩
    exact (h1.symm.subset this).2
  unfold FANJOIN.lab FANJOIN.bt
  have hr := FANJOIN.rep_range cs χ (st := F16.opp cs Set.univ) x
  obtain ⟨-, m, h3, h4⟩ := h2
  have hl := (F79.Base.spec cs hM χ hb).1
  have hm : m = 0 := FANTWO.time_inj cs χ (v := b) (s := 0) (by rw [← h3]; exact hr.1) (by rw [← h3]; linarith [hr.2]) (by rw [FANPAIRS.time_zero]; positivity) (by rw [FANPAIRS.time_zero]; push_cast at *; linarith [show (levIdx χ b : ℤ) ≤ χ.order + 1 by exact_mod_cast hl])
  subst hm
  rw [h4, FANPAIRS.lft_zero, FANPLACE.c0c0]

theorem rr_inv {r : B →₀ ℝ} (h : r ∈ roots cs) : (rootRefl cs r)⁻¹ = rootRefl cs r := F48.RootApi.rootRefl_inv cs h

end P

theorem edge : EDGE := by
  intro B W _ _ M _ _ cs hM χ ω hω x y hx hy hne h1 h2 h3
  have hst := VIII1STEP.opp_spec cs
  have hlab : ∀ {z : ℤ × B}, Pl χ z → ∃! b, b ∈ aPos cs ∧ IsLift χ b z := fun {z} hz => by
    obtain ⟨b, hb, m, e1, e2⟩ := VIII1STEP.label_exists cs χ hM hω hz
    exact ⟨b, ⟨hb, hz, m, e1, e2⟩, fun c hc => VIII1STEP.lift_label cs χ hc.1 hb hM hc.2 ⟨hz, m, e1, e2⟩⟩
  refine ⟨?_, hlab hx, hlab hy, fun b b' hb hb' hbx hby => ?_, fun h => ?_⟩
  · rw [← FANMOCONE.edge B W M cs hM χ ω hω x y hx hy hne h1 h2 h3, ← F48.RlApi.absLe_inv_iff cs (rootRefl cs (dd χ x) * rootRefl cs (dd χ y)) (gam χ), mul_inv_rev,
      rr_inv cs (VIII1STEP.dd_root cs χ x), rr_inv cs (VIII1STEP.dd_root cs χ y)]
  · have := FANJOIN.compat_lab cs χ hM hω hst hx hy hne (by omega) (by omega)
    rwa [lab_of_lift cs χ hM hω hb hbx, lab_of_lift cs χ hM hω hb' hby] at this
  · have ho := SGINST.two_le_order cs χ hM
    have key : ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) → x = (y.1 + χ.order, st y.2) := by
      intro st hs
      refine FANPLACE.dd_inj cs χ hM hx (FANPLACE.pl_h cs χ hM hs (t := y.1) (i := y.2) hy) ?_ ?_ ?_
      · simp only; omega
      · simp only; omega
      · rw [FANPLACE.dd_h cs χ hM hs, h, neg_neg]
    refine ⟨?_, key⟩
    rw [key _ hst, FANPLACE.ll_h cs χ hM hω hst, FANPLACE.ip_neg', FANPLACE.n1e cs χ hM hω hy hy rfl, ite_eq_left rfl]

theorem constc : CONSTC := by
  intro B W _ _ M _ _ cs hM χ a a' ha ha'
  obtain ⟨G, hG, -⟩ := ((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a a' ha ha').1
  obtain ⟨hd, hev, -, -, hpos⟩ := CLOCKCOEF.unitProof_CLOCKCOEF B W M cs hM χ a a' ha ha' G hG
  have hc : ∀ m₀ : ℝ, (taylor m₀ (CLOCKCOEF.clockPol χ a a' G)).coeff 0 = (brM χ a a' G m₀).det / G.det := fun m₀ => by rw [taylor_coeff_zero, hev]
  refine ⟨G, hG, hd, hc, fun θ h0 h1 => ?_⟩
  have hh : (0 : ℝ) < (χ.order : ℝ) + 1 := by positivity
  have hπ : Real.pi / ((χ.order : ℝ) + 1) ≤ Real.pi := div_le_self Real.pi_pos.le (by linarith [show (0 : ℝ) ≤ χ.order from Nat.cast_nonneg _])
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (lt_of_lt_of_le h1 hπ)
  have hκ : 2 * Real.cos (Real.pi / ((χ.order : ℝ) + 1)) < 2 * Real.cos θ := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi h0.le hπ h1; linarith
  have hp := (hpos _ hκ.le).2 hκ 0 (Nat.zero_le _)
  have hB : (Matrix.of fun i j => Real.sin (θ * (Eab χ a a' i j : ℝ)) * G i j : Matrix B B ℝ) = Real.sin θ • brM χ a a' G (2 * Real.cos θ) := by
    ext i j
    unfold brM
    rw [Matrix.smul_apply, Matrix.of_apply, Matrix.of_apply, (REM8.bracket).2 θ hs.ne', smul_eq_mul, mul_comm θ]
    field_simp
  have hq : (Matrix.of fun i j => Real.sin (θ * (Eab χ a a' i j : ℝ)) * G i j : Matrix B B ℝ).det = Real.sin θ ^ Fintype.card B * (taylor (2 * Real.cos θ) (CLOCKCOEF.clockPol χ a a' G)).coeff 0 * G.det := by
    rw [hB, Matrix.det_smul, hc, mul_assoc, div_mul_cancel₀ _ hd]
  have hp2 : 0 < Real.sin θ ^ Fintype.card B * (taylor (2 * Real.cos θ) (CLOCKCOEF.clockPol χ a a' G)).coeff 0 := mul_pos (pow_pos hs _) hp
  refine ⟨⟨hs, hq⟩, iff_of_true hp ⟨by rw [hq]; exact mul_ne_zero hp2.ne' hd, by rw [hq, sign_mul, sign_pos hp2, one_mul]⟩, hp⟩

theorem selfpair : SELFPAIR := by
  intro B W _ _ M _ _ cs hM χ a ha
  obtain ⟨G, hG, -⟩ := ((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a a ha ha).1
  have hw := (REM8.winlift B W M cs hM χ a a G ha ha hG).2.1
  have hG1 : ∀ i j, G i j = if i = j then 1 else 0 := fun i j => (hw j j rfl).1 i
  have hE : ∀ i, Eab χ a a i i = 1 := fun i => (hw i i rfl).2
  have h1 : G = 1 := by ext i j; rw [hG1, Matrix.one_apply]
  have hdiag : ∀ (E : B → B → ℤ) (n : ℤ), (∀ i, E i i - 1 = n) → (MOALLPAIRS.Gm' G E).det = Chebyshev.S ℝ n ^ Fintype.card B := by
    intro E n hn
    have : MOALLPAIRS.Gm' G E = Matrix.diagonal fun _ => Chebyshev.S ℝ n := by
      ext i j : 1
      unfold MOALLPAIRS.Gm'
      rw [Matrix.of_apply, hG1, Matrix.diagonal_apply]
      split_ifs with h
      · subst h; rw [hn, C_1, mul_one]
      · rw [C_0, mul_zero]
    rw [this, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ]
  obtain ⟨hE1, hE2⟩ := (MOALLPAIRS.unitProof_MOALLPAIRS B W M cs hM χ).2.1
  obtain ⟨k, hk, hkl, hku⟩ := hE1 a ha
  have hs : ∀ P : ℝ[X], MoPoly χ a a P ↔ P = 1 := fun P => by
    rw [(MOALLPAIRS.mo_iff cs χ hM ha ha hG P).2, hdiag _ 0 (fun i => by rw [hE]; norm_num), Chebyshev.S_zero, one_pow, h1, Matrix.det_one, C_1, one_mul, eq_comm]
  refine ⟨⟨G, hG, hG1, hE⟩, hs, k, fun k' => ⟨hku k', fun h => h ▸ hk⟩, hkl, ?_⟩
  obtain ⟨G', hG', -⟩ := ((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a k ha hkl).1
  have key : ∀ Q : ℝ[X], MoPoly χ a k Q → Q = Chebyshev.S ℝ (χ.order : ℤ) ^ Fintype.card B := fun Q hQ => by
    have := ((hE2 a a k ha ha hk G G' hG hG').2.1 1 Q ((hs 1).2 rfl) hQ).1
    rw [hdiag _ (χ.order : ℤ) (fun i => by rw [hE]; ring), h1, Matrix.det_one, C_1, one_mul] at this
    exact this.symm
  intro P
  refine ⟨key P, fun h => ?_⟩
  obtain ⟨P0, hP0, -⟩ := (MOPOLY.unitProof_MOPOLY B W M cs hM χ _ (VIII1STEP.opp_spec cs)).1.2.1 a k ha hkl
  rw [h, ← key P0 hP0]; exact hP0

end

section
open F1 F16 F74 FANCHAR
open HXT41 (levIdx)
open FANPLACE (Pl dd ll ip Fs gam)
open VIII1STEP (IsLift IsExp IsCs yS walkW)
open FANEXB (lab dcol lcol node)
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section T
variable {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I 1) W) (χ : Bicolouring cs)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
variable (h0 : χ.colour 0 = false) (h1 : χ.colour 1 = true)
include h0 h1

theorem pl2 (x : ℤ × Fin 2) : Pl χ x ↔ (x.1 % 2 = 0 ∧ x.2 = 0) ∨ (x.1 % 2 = 1 ∧ x.2 = 1) := by
  obtain ⟨t, i⟩ := x
  unfold Pl
  rcases Int.emod_two_eq_zero_or_one t with h | h <;> fin_cases i <;> simp [h0, h1, h]

theorem pl_iff (x : ℤ × Fin 2) : (Pl χ x ∧ 0 ≤ x.1 ∧ x.1 ≤ 4) ↔ ∃ t, x = pt t := by
  rw [pl2 cs χ h0 h1]
  obtain ⟨t, i⟩ := x
  constructor
  · rintro ⟨h, a, b⟩
    simp only at h a b
    have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by rcases h with h | h; rw [h.2]; rfl; omega⟩
    · exact ⟨1, by rcases h with h | h; omega; rw [h.2]; rfl⟩
    · exact ⟨2, by rcases h with h | h; rw [h.2]; rfl; omega⟩
    · exact ⟨3, by rcases h with h | h; omega; rw [h.2]; rfl⟩
    · exact ⟨4, by rcases h with h | h; rw [h.2]; rfl; omega⟩
  · rintro ⟨t, h⟩
    rw [h]
    fin_cases t <;> simp [pt, node]

theorem pl_pt (t : Fin 5) : Pl χ (pt t) := ((pl_iff cs χ h0 h1 _).2 ⟨t, rfl⟩).1

theorem gam2 : gam χ = cs.simple 0 * cs.simple 1 := by unfold gam; rw [FANEXB.prodF cs χ h0 h1, FANEXB.prodT cs χ h0 h1]

theorem lift_pt (t : Fin 5) : IsLift χ (lab t) (pt t) := by
  obtain ⟨hl, -⟩ := FANEXB.labs cs χ h0 h1
  have hM := FANEXB.irr2 cs χ
  have ho := FANEXB.order2 cs χ
  obtain ⟨x, hx, h2, h3⟩ := VIII1STEP.lift_exists cs χ hM (hl t).1 0
  rw [FANPAIRS.time_zero, (hl t).2] at h2
  have ht := t.2
  obtain ⟨t', e⟩ := (pl_iff cs χ h0 h1 x).1 ⟨hx, by omega, by omega⟩
  have : t' = t := by
    rw [e] at h2; unfold pt at h2; simp only at h2; exact Fin.ext (by exact_mod_cast h2)
  subst this
  exact ⟨pl_pt cs χ h0 h1 _, 0, by rw [FANPAIRS.time_zero, (hl _).2]; rfl, by rw [← e]; exact h3⟩

theorem tab {ω : Fin 2 → Fin 2 →₀ ℝ} (hω : IsFundamentalWeights (CoxeterMatrix.I 1) ω) (t : Fin 5) : dd χ (pt t) = dcol t ∧ ll χ ω (pt t) = lcol (fun i => (1 / 2 : ℝ) • ω i) t := by
  obtain ⟨c1, c2, -⟩ := FANEXB.typeA2core cs χ h0 h1 hω t
  have hM := FANEXB.irr2 cs χ
  obtain ⟨hl, -⟩ := FANEXB.labs cs χ h0 h1
  obtain ⟨hp, m, h2, h3⟩ := lift_pt cs χ h0 h1 t
  have hm : m = 0 := by
    unfold time at h2
    rw [(hl t).2, FANEXB.order2 cs χ] at h2
    unfold pt at h2; simp only at h2; push_cast at h2; omega
  subst hm
  have h4 := VIII1STEP.ll_lift cs χ hω hp h3
  rw [FANPAIRS.lft_zero, FANEXB.prodF cs χ h0 h1] at h3 h4
  exact ⟨h3.trans c1, h4.trans c2⟩

omit [Finite W] h0 h1 in
include cs in
/-- the products of simple roots and weights -/
theorem ip_sw {ω : Fin 2 → Fin 2 →₀ ℝ} (hω : IsFundamentalWeights (CoxeterMatrix.I 1) ω) (i j : Fin 2) : ip (CoxeterMatrix.I 1) (simpleRoot i) ((1 / 2 : ℝ) • ω j) = if i = j then 1 else 0 := by
  unfold ip
  rw [map_smul, smul_eq_mul]
  rw [hω j i]
  split_ifs <;> norm_num

theorem tab_ip {ω : Fin 2 → Fin 2 →₀ ℝ} (hω : IsFundamentalWeights (CoxeterMatrix.I 1) ω) (s t : Fin 5) (h : s < t) :
    ip (CoxeterMatrix.I 1) (dd χ (pt s)) (ll χ ω (pt t)) = if (t : ℕ) - s = 2 ∨ (t : ℕ) - s = 3 then -1 else 0 := by
  rw [(tab cs χ h0 h1 hω s).1, (tab cs χ h0 h1 hω t).2]
  have e := ip_sw cs hω
  have e00 := e 0 0
  have e01 := e 0 1
  have e10 := e 1 0
  have e11 := e 1 1
  have hs : ∀ u v w : Fin 2 →₀ ℝ, ip (CoxeterMatrix.I 1) u (v - w) = ip (CoxeterMatrix.I 1) u v - ip (CoxeterMatrix.I 1) u w := fun u v w => by rw [FANPLACE.ip_symm, FANPLACE.ip_sub, FANPLACE.ip_symm v, FANPLACE.ip_symm w]
  simp at e00 e01 e10 e11
  fin_cases s <;> fin_cases t <;> first | exact absurd h (by decide) | (simp [dcol, lcol, hs, FANPLACE.ip_add, FANPLACE.ip_sub, FANPLACE.ip_neg, FANPLACE.ip_neg', e00, e01, e10, e11])

theorem comp2 (s t : Fin 5) (h : s ≠ t) : Compat χ (lab s) (lab t) ↔ t = s + 1 ∨ s = t + 1 := by
  have hM := FANEXB.irr2 cs χ
  have ho := FANEXB.order2 cs χ
  obtain ⟨ω, hω⟩ : ∃ ω : Fin 2 → Fin 2 →₀ ℝ, IsFundamentalWeights (CoxeterMatrix.I 1) ω := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨hl, hinj⟩ := FANEXB.labs cs χ h0 h1
  have key : ∀ s t : Fin 5, s < t → (Compat χ (lab t) (lab s) ↔ t = s + 1 ∨ s = t + 1) := by
    intro s t h
    have hs := s.2
    have ht := t.2
    have hne : pt t ≠ pt s := fun e => absurd (congrArg Prod.fst e) (by unfold pt; simp only; intro e; exact absurd (Fin.ext (by exact_mod_cast e)) h.ne')
    have hlt : (s : ℕ) < t := h
    have := FANJOIN.compat_lab cs χ hM hω (VIII1STEP.opp_spec cs) (pl_pt cs χ h0 h1 t) (pl_pt cs χ h0 h1 s) hne (by unfold pt; simp only; omega) (by unfold pt; simp only; omega)
    rw [lab_of_lift cs χ hM hω (hl t).1 (lift_pt cs χ h0 h1 t), lab_of_lift cs χ hM hω (hl s).1 (lift_pt cs χ h0 h1 s), tab_ip cs χ h0 h1 hω s t h] at this
    rw [this.2]
    fin_cases s <;> fin_cases t <;> first | exact absurd h (by decide) | simp
  rcases lt_or_gt_of_ne h with h | h
  · rw [(FANJOIN.compat_props cs χ hM).2 _ (hl s).1 _ (hl t).1, key s t h]
  · rw [key t s h, or_comm]

/-- the two values of `i ↦ i*` -/
theorem star2 {st : Fin 2 → Fin 2} (hst : ∀ i, ρ (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) : st 0 = 1 ∧ st 1 = 0 := by
  have hM := FANEXB.irr2 cs χ
  have ho := FANEXB.order2 cs χ
  have a := FANPLACE.pl_h cs χ hM hst (t := 0) (i := 0) ((pl2 cs χ h0 h1 _).2 (Or.inl ⟨rfl, rfl⟩))
  have b := FANPLACE.pl_h cs χ hM hst (t := 1) (i := 1) ((pl2 cs χ h0 h1 _).2 (Or.inr ⟨rfl, rfl⟩))
  rw [ho, pl2 cs χ h0 h1] at a b
  simp at a b
  exact ⟨a, b⟩

theorem rot5 : ∀ v ∈ verts (cpf cs χ), (Rx χ)^[5] v = v ∧ ∀ n : ℕ, 0 < n → n < 5 → (Rx χ)^[n] v ≠ v := by
  have hM := FANEXB.irr2 cs χ
  have ho := FANEXB.order2 cs χ
  have hst := VIII1STEP.opp_spec cs
  obtain ⟨ω, hω⟩ : ∃ ω : Fin 2 → Fin 2 →₀ ℝ, IsFundamentalWeights (CoxeterMatrix.I 1) ω := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨hl, hinj⟩ := FANEXB.labs cs χ h0 h1
  obtain ⟨k, hk⟩ : ∃ k, IsDecoration cs χ k := F78.decorationExists_glue _ _ _ cs (FANEXB.irr2 cs χ) χ
  have hap := (FANEXB.typeA2 W cs χ h0 h1 ω hω k hk).1.2.2.1
  intro v hv
  obtain ⟨hr, g, hg⟩ := (F44.Vert.mem_verts_cpf cs χ v).1 hv
  rw [hap] at hr
  obtain ⟨t, -, ht⟩ := Finset.mem_image.1 hr
  have hlt := lift_pt cs χ h0 h1 t
  have ht5 := t.2
  have hx : lab t = FANJOIN.bt χ (pt t) := by
    rw [← FANJOIN.lab_window cs χ (st := F16.opp cs Set.univ) (x := pt t) (by unfold pt; simp only; omega) (by rw [ho]; unfold pt; simp only; push_cast; omega), lab_of_lift cs χ hM hω (hl t).1 hlt]
  have hxv : xv χ (lab t) = ρ (χ.prod false) (ll χ ω (pt t)) := by
    obtain ⟨hp, m, h2, h3⟩ := hlt
    have h4 := VIII1STEP.ll_lift cs χ hω hp h3
    have hm : m = 0 := by
      unfold time at h2
      rw [(hl t).2, ho] at h2
      unfold pt at h2; simp only at h2; push_cast at h2; omega
    subst hm
    rw [h4, FANPAIRS.lft_zero, FANPLACE.c0c0]
  have hv' : v = FANJOIN.cl χ (F16.opp cs Set.univ) (pt t) (ρ (g * χ.prod false) (ll χ ω (pt t))) := by
    rw [FANJOIN.cl_window cs χ (by unfold pt; simp only; omega) (by rw [ho]; unfold pt; simp only; push_cast; omega), ← hx, FANPLACE.mulA, ← hxv, ht, ← hg]
  have hit : ∀ n : ℕ, (Rx χ)^[n] v = FANJOIN.cl χ (F16.opp cs Set.univ) ((t : ℤ) + 2 * n, node t) (ρ (g * χ.prod false) (ll χ ω (pt t))) ∧ Pl χ ((t : ℤ) + 2 * n, node t) ∧
      ∃ g' : W, ρ (g * χ.prod false) (ll χ ω (pt t)) = ρ g' (ll χ ω ((t : ℤ) + 2 * n, node t)) := by
    intro n
    induction n with
    | zero => refine ⟨?_, ?_, g * χ.prod false, ?_⟩ <;> simp only [Function.iterate_zero, id, Nat.cast_zero, mul_zero, add_zero]
              · exact hv'
              · exact pl_pt cs χ h0 h1 t
              · rfl
    | succ n ih =>
      obtain ⟨i1, i2, g', i3⟩ := ih
      have e : (((t : ℤ) + 2 * (n + 1 : ℕ), node t) : ℤ × Fin 2) = (((t : ℤ) + 2 * n) + 2, node t) := by push_cast; congr 1
      rw [e]
      refine ⟨?_, FANPLACE.pl_2 cs χ i2, g' * (gam χ)⁻¹, ?_⟩
      · rw [Function.iterate_succ_apply', i1, i3]
        exact (FANJOIN.sym_cl cs χ hM hω hst hk i2 g').1
      · rw [i3, FANPLACE.ll_2 cs χ ((t : ℤ) + 2 * n, node t), ← FANPLACE.mulA, inv_mul_cancel_right]
  refine ⟨?_, fun n hn hn5 h => ?_⟩
  · rw [(hit 5).1]
    have e : (((t : ℤ) + 2 * (5 : ℕ), node t) : ℤ × Fin 2) = FANJOIN.T cs χ (F16.opp cs Set.univ) (FANJOIN.T cs χ (F16.opp cs Set.univ) (pt t)) := by
      unfold FANJOIN.T pt; simp only; rw [ho, FANPLACE.st_inv cs hst (node t)]; try (push_cast; exact Prod.ext (by ring) rfl)
    rw [e, ← neg_neg (ρ (g * χ.prod false) (ll χ ω (pt t))), FANJOIN.cl_T cs χ hst, FANJOIN.cl_T cs χ hst, ← hv']
  · obtain ⟨e1, e2, -⟩ := hit n
    rw [e1] at h
    have h6 : FANJOIN.lab χ (F16.opp cs Set.univ) ((t : ℤ) + 2 * n, node t) = lab t := by rw [ht]; exact congrArg CPFVtx.root h
    obtain ⟨b, hb, m, b1, b2⟩ := VIII1STEP.label_exists cs χ hM hω e2
    have hb' := lab_of_lift cs χ hM hω hb ⟨e2, m, b1, b2⟩
    rw [h6] at hb'
    rw [← hb'] at b1
    unfold time at b1
    rw [(hl t).2, ho] at b1
    simp only at b1; push_cast at b1; omega
end T

theorem a2nota : A2NOTA := by
  intro W _ _ cs χ h0 h1 ω hω st hst
  have ho := FANEXB.order2 cs χ
  obtain ⟨s0, s1⟩ := star2 cs χ h0 h1 hst
  have t2 := tab cs χ h0 h1 hω 2
  obtain ⟨k, hk⟩ : ∃ k, IsDecoration cs χ k := F78.decorationExists_glue _ _ _ cs (FANEXB.irr2 cs χ) χ
  have hap := (FANEXB.typeA2 W cs χ h0 h1 ω hω k hk).1
  refine ⟨⟨FANEXB.prodF cs χ h0 h1, FANEXB.prodT cs χ h0 h1, gam2 cs χ h0 h1⟩, ho, ⟨pl_pt cs χ h0 h1 2, t2.1, t2.2⟩, ⟨s0, s1⟩, ⟨pl_pt cs χ h0 h1 4, ?_, ?_, ?_, ?_⟩, ?_, fun i => ?_, ?_, rot5 cs χ h0 h1⟩
  · rw [s0, ho]; rfl
  · exact (pl2 cs χ h0 h1 _).2 (Or.inr ⟨rfl, rfl⟩)
  · rw [s0, ho]; rfl
  · exact (pl2 cs χ h0 h1 _).2 (Or.inr ⟨rfl, rfl⟩)
  · rw [hap.2.2.1, Finset.card_image_of_injective _ hap.2.1]; rfl
  · rw [FANPLACE.Fs_zero, rep_one]
  · rw [ho, show ((3 : ℕ) : ℝ) + 1 = 4 by norm_num, Real.cos_pi_div_four]; ring

theorem a2lab : A2LAB := by
  intro W _ _ cs χ h0 h1 ω hω st hst
  have hM := FANEXB.irr2 cs χ
  have ho := FANEXB.order2 cs χ
  obtain ⟨s0, s1⟩ := star2 cs χ h0 h1 hst
  obtain ⟨hl, hinj⟩ := FANEXB.labs cs χ h0 h1
  obtain ⟨k, hk⟩ : ∃ k, IsDecoration cs χ k := F78.decorationExists_glue _ _ _ cs (FANEXB.irr2 cs χ) χ
  have hap := (FANEXB.typeA2 W cs χ h0 h1 ω hω k hk).1.2.2.1
  have hc := comp2 cs χ h0 h1
  have hne : ∀ t : Fin 5, t ≠ t + 1 := by decide
  have hshift : ∀ x, Pl χ x → Pl χ (x.1 + 5, st x.2) ∧ ∀ b, IsLift χ b x → IsLift χ b (x.1 + 5, st x.2) := by
    intro x hx
    have e : ((x.1 + 5, st x.2) : ℤ × Fin 2) = VIII1STEP.shP χ x := by
      have : st = F16.opp cs Set.univ := funext fun i => FANPLACE.sinj (neg_injective ((hst i).symm.trans (VIII1STEP.opp_spec cs i)))
      unfold VIII1STEP.shP; rw [this, ho]; rfl
    rw [e]
    refine ⟨?_, fun b hb => ?_⟩
    · obtain ⟨b, hb, m, b1, b2⟩ := VIII1STEP.label_exists cs χ hM hω hx
      exact (VIII1STEP.sh_lift cs χ hM hx b1 b2).1
    · obtain ⟨-, m, b1, b2⟩ := hb
      have := VIII1STEP.sh_lift cs χ hM hx b1 b2
      exact ⟨this.1, m + 1, this.2⟩
  refine ⟨pl_iff cs χ h0 h1, tab cs χ h0 h1 hω, ⟨hinj, hap, lift_pt cs χ h0 h1⟩, tab_ip cs χ h0 h1 hω, hc, fun C => ?_, ?_, hshift, fun x hx1 hx2 => ?_⟩
  · rw [F76.OneSheet.isCluster_iff cs χ, F44.Bridge.mem_gammaC_iff]
    constructor
    · rintro ⟨⟨m1, m2⟩, m3⟩
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 (show C.card = 2 from m3)
      have mx := m1 (by simp : x ∈ ({x, y} : Finset _))
      have my := m1 (by simp : y ∈ ({x, y} : Finset _))
      rw [hap] at mx my
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 mx
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 my
      have hst' : s ≠ t := fun e => hxy (by rw [e])
      rcases (hc s t hst').1 (m2 _ (by simp) _ (by simp) hxy) with rfl | rfl
      · exact ⟨s, rfl⟩
      · exact ⟨t, Finset.pair_comm _ _⟩
    · rintro ⟨t, rfl⟩
      refine ⟨⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩, ?_⟩
      · rcases Finset.mem_insert.1 hx with rfl | hx
        · exact (hl _).1
        · rw [Finset.mem_singleton.1 hx]; exact (hl _).1
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact (hc _ _ (hne t)).2 (Or.inl rfl)
        · exact (hc _ _ (hne t).symm).2 (Or.inr rfl)
        · exact absurd rfl hxy
      · rw [Finset.card_pair fun e => hne t (hinj e)]; rfl
  · intro s t h
    have h' : (Finset.univ.filter fun u => u = s ∨ u = s + 1) = Finset.univ.filter fun u => u = t ∨ u = t + 1 := by
      have e : ∀ s : Fin 5, ({lab s, lab (s + 1)} : Finset (Fin 2 →₀ ℝ)) = ({s, s + 1} : Finset (Fin 5)).image lab := fun s => by rw [Finset.image_insert, Finset.image_singleton]
      simp only [e] at h
      have := Finset.image_injective hinj h
      ext u
      have := Finset.ext_iff.1 this u
      simpa using this
    revert h'
    clear h
    revert s t
    decide
  · have hw : ∀ (b : Fin 2 →₀ ℝ) (s : ℤ) (p : ℤ × Fin 2), IsLift χ b p → s ≤ p.1 → p.1 ≤ s + 4 → IsLift χ b x → s ≤ x.1 → x.1 ≤ s + 4 → x = p := fun b s p hp h1 h2 hx h3 h4 =>
      win_unique cs χ hM s hx hp h3 (by rw [ho]; push_cast; omega) h1 (by rw [ho]; push_cast; omega)
    have l00 : IsLift χ (lab 0) (0, 0) := lift_pt cs χ h0 h1 0
    have l11 : IsLift χ (lab 1) (1, 1) := lift_pt cs χ h0 h1 1
    have l51 : IsLift χ (lab 0) (5, 1) := by have := (hshift _ l00.1).2 _ l00; rw [s0] at this; exact this
    have l60 : IsLift χ (lab 1) (6, 0) := by have := (hshift _ l11.1).2 _ l11; rw [s1] at this; exact this
    constructor
    · rintro (h | h) <;> rcases le_or_gt x.1 2 with h' | h'
      · exact Or.inl (hw _ (-2) _ l00 (by norm_num) (by norm_num) h hx1 (by omega))
      · exact Or.inr (Or.inr (Or.inl (hw _ 3 _ l51 (by norm_num) (by norm_num) h (by omega) (by omega))))
      · exact Or.inr (Or.inl (hw _ (-2) _ l11 (by norm_num) (by norm_num) h hx1 (by omega)))
      · exact Or.inr (Or.inr (Or.inr (hw _ 3 _ l60 (by norm_num) (by norm_num) h (by omega) (by omega))))
    · rintro (rfl | rfl | rfl | rfl)
      exacts [Or.inl l00, Or.inr l11, Or.inl l51, Or.inr l60]

end

section
open F1 F16 F74 FANCHAR
open HXT41 (levIdx)
open FANPLACE (Pl dd ll ip Fs gam)
open VIII1STEP (IsLift IsExp IsCs yS walkW)
open FANEXB (lab dcol lcol node)
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section T
variable {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I 1) W) (χ : Bicolouring cs)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
variable (h0 : χ.colour 0 = false) (h1 : χ.colour 1 = true)
include h0 h1

theorem lists_two (s t : Fin 5) (h : t = s + 1) : Lists χ ![lab s, lab t] := by
  obtain ⟨hl, hinj⟩ := FANEXB.labs cs χ h0 h1
  subst h
  have hne : s ≠ s + 1 := by revert s; decide
  refine FANEXB.cl cs χ h0 h1 _ (fun e => hne (hinj e)) (fun i => ?_) ((comp2 cs χ h0 h1 _ _ hne).2 (Or.inl rfl)) ((comp2 cs χ h0 h1 _ _ hne.symm).2 (Or.inr rfl))
  fin_cases i
  · exact (hl s).1
  · exact (hl (s + 1)).1

theorem liC (i : Fin 2) : IsLift χ (aC i) (xC i) := by fin_cases i; exacts [lift_pt cs χ h0 h1 0, lift_pt cs χ h0 h1 1]
theorem liD (i : Fin 2) : IsLift χ (aD i) (xD i) := by fin_cases i; exacts [lift_pt cs χ h0 h1 2, lift_pt cs χ h0 h1 3]
theorem lsC : Lists χ aC := lists_two cs χ h0 h1 0 1 rfl
theorem lsD : Lists χ aD := lists_two cs χ h0 h1 2 3 rfl

/-- the lifts of a cluster in a window that contains two lifts -/
theorem win2 {a : Fin 2 → Fin 2 →₀ ℝ} {x : Fin 2 → ℤ × Fin 2} (hx : ∀ i, IsLift χ (a i) (x i)) (s : ℤ) (hs : ∀ i, s ≤ (x i).1 ∧ (x i).1 ≤ s + 4) (y : ℤ × Fin 2) :
    (FANCONE.Lif χ a y ∧ s ≤ y.1 ∧ y.1 ≤ s + 4) ↔ y = x 0 ∨ y = x 1 := by
  have hM := FANEXB.irr2 cs χ
  have ho := FANEXB.order2 cs χ
  constructor
  · rintro ⟨h, h2, h3⟩
    obtain ⟨i, hi⟩ := VIII1STEP.lif_iff.1 h
    have := win_unique cs χ hM s hi (hx i) h2 (by rw [ho]; push_cast; omega) (hs i).1 (by rw [ho]; push_cast; have := (hs i).2; omega)
    fin_cases i
    · exact Or.inl this
    · exact Or.inr this
  · rintro (rfl | rfl)
    · exact ⟨VIII1STEP.lif_iff.2 ⟨0, hx 0⟩, hs 0⟩
    · exact ⟨VIII1STEP.lif_iff.2 ⟨1, hx 1⟩, hs 1⟩

/-- the roots at the first four times -/
theorem ddt : dd χ (0, 0) = simpleRoot 0 ∧ dd χ (1, 1) = simpleRoot 0 + simpleRoot 1 ∧ dd χ (2, 0) = simpleRoot 1 ∧ dd χ (3, 1) = -simpleRoot 0 := by
  obtain ⟨ω, hω⟩ : ∃ ω : Fin 2 → Fin 2 →₀ ℝ, IsFundamentalWeights (CoxeterMatrix.I 1) ω := F9.Glue.exists_isFundamentalWeights cs
  exact ⟨(tab cs χ h0 h1 hω 0).1, (tab cs χ h0 h1 hω 1).1, (tab cs χ h0 h1 hω 2).1, (tab cs χ h0 h1 hω 3).1⟩

/-- the coefficients of an expansion in `C` -/
theorem exp2 {b : ℤ × Fin 2} (hb : b = (2, 0) ∨ b = (3, 1)) {Z : Finset (ℤ × Fin 2)} {G : ℤ × Fin 2 → ℝ} (h : IsExp χ aC b Z G) (φ : ℤ × Fin 2 → Fin 2 →₀ ℝ) :
    (∀ x ∈ Z, x = (0, 0) ∨ x = (1, 1)) ∧ ∑ x ∈ Z, G x • φ x = -φ (0, 0) + (if b = (2, 0) then 1 else 0 : ℝ) • φ (1, 1) := by
  have ho := FANEXB.order2 cs χ
  have hZ : ∀ x ∈ Z, x = (0, 0) ∨ x = (1, 1) := by
    intro x hx
    obtain ⟨h2, h3, h4⟩ := h.1 x hx
    rw [ho] at h3
    rcases hb with rfl | rfl <;> simp only at h3 h4 <;> push_cast at h3
    · exact (win2 cs χ h0 h1 (liC cs χ h0 h1) (-1) (by intro i; fin_cases i <;> simp [xC]) x).1 ⟨h2, by omega, by omega⟩
    · exact (win2 cs χ h0 h1 (liC cs χ h0 h1) 0 (by intro i; fin_cases i <;> simp [xC]) x).1 ⟨h2, by omega, by omega⟩
  have hsum : ∀ ψ : ℤ × Fin 2 → Fin 2 →₀ ℝ, ∑ x ∈ Z, G x • ψ x = (if ((0, 0) : ℤ × Fin 2) ∈ Z then G (0, 0) else 0) • ψ (0, 0) + (if ((1, 1) : ℤ × Fin 2) ∈ Z then G (1, 1) else 0) • ψ (1, 1) := by
    intro ψ
    have hsub : Z ⊆ {((0, 0) : ℤ × Fin 2), (1, 1)} := fun x hx => by simpa using hZ x hx
    have a : ∑ x ∈ Z, G x • ψ x = ∑ x ∈ Z, (if x ∈ Z then G x else 0) • ψ x := Finset.sum_congr rfl fun x hx => by rw [ite_eq_left hx]
    rw [a, Finset.sum_subset hsub fun x _ hx => by rw [ite_eq_right hx, zero_smul], Finset.sum_pair (by decide)]
  refine ⟨hZ, ?_⟩
  have e := h.2
  rw [hsum] at e
  rw [hsum]
  obtain ⟨d0, d1, d2, d3⟩ := ddt cs χ h0 h1
  set u := (if ((0, 0) : ℤ × Fin 2) ∈ Z then G (0, 0) else 0) with hu
  set v := (if ((1, 1) : ℤ × Fin 2) ∈ Z then G (1, 1) else 0) with hv
  rw [d0, d1] at e
  have e' : u • (simpleRoot 0 : Fin 2 →₀ ℝ) + v • (simpleRoot 0 + simpleRoot 1) = (u + v) • simpleRoot 0 + v • simpleRoot 1 := by module
  rw [e'] at e
  rcases hb with rfl | rfl
  · rw [d2] at e
    replace e : (0 : ℝ) • (simpleRoot 0 : Fin 2 →₀ ℝ) + (1 : ℝ) • simpleRoot 1 = (u + v) • simpleRoot 0 + v • simpleRoot 1 := by rw [← e]; module
    rw [FANEXB.co] at e
    rw [← e.2, show u = -1 by linarith [e.1, e.2], ite_eq_left rfl]; module
  · rw [d3] at e
    replace e : (-1 : ℝ) • (simpleRoot 0 : Fin 2 →₀ ℝ) + (0 : ℝ) • simpleRoot 1 = (u + v) • simpleRoot 0 + v • simpleRoot 1 := by rw [← e]; module
    rw [FANEXB.co] at e
    rw [← e.2, show u = -1 by linarith [e.1, e.2], ite_eq_right (by decide)]; module

end T

theorem a2pair : A2PAIR := by
  intro W _ _ cs χ h0 h1
  have ho := FANEXB.order2 cs χ
  have hM := FANEXB.irr2 cs χ
  obtain ⟨d0, d1, d2, d3⟩ := ddt cs χ h0 h1
  obtain ⟨hl, hinj⟩ := FANEXB.labs cs χ h0 h1
  have hG : ∀ G : Matrix (Fin 2) (Fin 2) ℝ, (∀ j, dd χ (xD j) = ∑ i, G i j • dd χ (xC i)) ↔ G = GG := by
    intro G
    rw [Fin.forall_fin_two]
    simp only [Fin.sum_univ_two]
    change dd χ (2, 0) = G 0 0 • dd χ (0, 0) + G 1 0 • dd χ (1, 1) ∧ dd χ (3, 1) = G 0 1 • dd χ (0, 0) + G 1 1 • dd χ (1, 1) ↔ _
    rw [d0, d1, d2, d3]
    have e' : ∀ u v : ℝ, u • (simpleRoot 0 : Fin 2 →₀ ℝ) + v • (simpleRoot 0 + simpleRoot 1) = (u + v) • simpleRoot 0 + v • simpleRoot 1 := fun u v => by module
    rw [e', e']
    constructor
    · rintro ⟨a, b⟩
      have a' : (0 : ℝ) • (simpleRoot 0 : Fin 2 →₀ ℝ) + (1 : ℝ) • simpleRoot 1 = (G 0 0 + G 1 0) • simpleRoot 0 + G 1 0 • simpleRoot 1 := by rw [← a]; module
      have b' : (-1 : ℝ) • (simpleRoot 0 : Fin 2 →₀ ℝ) + (0 : ℝ) • simpleRoot 1 = (G 0 1 + G 1 1) • simpleRoot 0 + G 1 1 • simpleRoot 1 := by rw [← b]; module
      rw [FANEXB.co] at a' b'
      ext i j; fin_cases i <;> fin_cases j <;> simp [GG] <;> linarith [a'.1, a'.2, b'.1, b'.2]
    · rintro rfl
      simp [GG]
  have hK : ∀ K : Matrix (Fin 2) (Fin 2) ℝ, (∀ i, dd χ (xC i) = ∑ j, K j i • dd χ (xD j)) ↔ K = KK := by
    intro K
    rw [Fin.forall_fin_two]
    simp only [Fin.sum_univ_two]
    change dd χ (0, 0) = K 0 0 • dd χ (2, 0) + K 1 0 • dd χ (3, 1) ∧ dd χ (1, 1) = K 0 1 • dd χ (2, 0) + K 1 1 • dd χ (3, 1) ↔ _
    rw [d0, d1, d2, d3]
    have e' : ∀ u v : ℝ, u • (simpleRoot 1 : Fin 2 →₀ ℝ) + v • (-simpleRoot 0) = (-v) • simpleRoot 0 + u • simpleRoot 1 := fun u v => by module
    rw [e', e']
    constructor
    · rintro ⟨a, b⟩
      have a' : (1 : ℝ) • (simpleRoot 0 : Fin 2 →₀ ℝ) + (0 : ℝ) • simpleRoot 1 = (-K 1 0) • simpleRoot 0 + K 0 0 • simpleRoot 1 := by rw [← a]; module
      have b' : (1 : ℝ) • (simpleRoot 0 : Fin 2 →₀ ℝ) + (1 : ℝ) • simpleRoot 1 = (-K 1 1) • simpleRoot 0 + K 0 1 • simpleRoot 1 := by rw [← b]; module
      rw [FANEXB.co] at a' b'
      ext i j; fin_cases i <;> fin_cases j <;> simp [KK] <;> linarith [a'.1, a'.2, b'.1, b'.2]
    · rintro rfl
      simp [KK]
  have n0 : ∀ i j : Fin 2, num χ (aC i) (aD j) = 0 := by
    intro i j
    have l0 : levIdx χ (lab 0) = 0 := (hl 0).2
    have l1 : levIdx χ (lab 1) = 1 := (hl 1).2
    have l2 : levIdx χ (lab 2) = 2 := (hl 2).2
    have l3 : levIdx χ (lab 3) = 3 := (hl 3).2
    unfold num
    fin_cases i <;> fin_cases j <;> simp [aC, aD, l0, l1, l2, l3, ho]
  have hE : ∀ i j, Eab χ aC aD i j = (xD j).1 + 1 - (xC i).1 := by
    intro i j
    have l0 : levIdx χ (lab 0) = 0 := (hl 0).2
    have l1 : levIdx χ (lab 1) = 1 := (hl 1).2
    have l2 : levIdx χ (lab 2) = 2 := (hl 2).2
    have l3 : levIdx χ (lab 3) = 3 := (hl 3).2
    unfold Eab time
    rw [n0]
    fin_cases i <;> fin_cases j <;> simp [aC, aD, xC, xD, l0, l1, l2, l3]
  have hW : IsWindow χ aC aD GG := by
    intro j
    rw [Fin.sum_univ_two, n0, n0, FANPAIRS.lft_zero, FANPAIRS.lft_zero]
    fin_cases j <;> simp [aC, aD, GG, lab]
  refine ⟨⟨lsC cs χ h0 h1, lsD cs χ h0 h1, liC cs χ h0 h1, liD cs χ h0 h1⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨hW, hG⟩, hK, ⟨?_, ?_⟩, hE, ?_, ?_, ?_, rfl⟩
  · rw [d0, d1, d2]; module
  · rw [d0, d3]
  · rw [d0, d3, neg_neg]
  · rw [d1, d2, d3]; module
  · rw [ho]; intro i j; fin_cases i <;> fin_cases j <;> simp [xC, xD]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [GG, KK, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [GG, KK, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hE]; rfl
  · rw [hE]; rfl
  · rw [hE]; rfl

theorem a2walk : A2WALK := by
  intro W _ _ cs χ h0 h1
  have hM := FANEXB.irr2 cs χ
  have ho := FANEXB.order2 cs χ
  obtain ⟨ω, hω⟩ : ∃ ω : Fin 2 → Fin 2 →₀ ℝ, IsFundamentalWeights (CoxeterMatrix.I 1) ω := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨d0, d1, -, -⟩ := ddt cs χ h0 h1
  have hw := win2 cs χ h0 h1 (liC cs χ h0 h1) 0 (by intro i; fin_cases i <;> simp [xC])
  have hw' : ∀ x : ℤ × Fin 2, (FANCONE.Lif χ aC x ∧ 0 ≤ x.1 ∧ x.1 ≤ 4) ↔ x = (0, 0) ∨ x = (1, 1) := hw
  refine ⟨hw', VIII1STEP.isCs_exists cs χ hM hω _, fun C hC => ?_⟩
  have hr0 : rootRefl cs (simpleRoot 0) = cs.simple 0 := F48.RootApi.rootRefl_simpleRoot cs 0
  have hr1 : rootRefl cs (simpleRoot 0 + simpleRoot 1) = cs.simple 0 * cs.simple 1 * cs.simple 0 := by
    have := F48.RootApi.rootRefl_conj cs (r := simpleRoot 1) ⟨1, 1, rep_one cs _⟩ (cs.simple 0)
    rw [FANEXB.s01, F48.RootApi.rootRefl_simpleRoot, cs.inv_simple] at this
    exact this
  have c0 : C 0 = cs.simple 0 := by
    have := hC 0 [(0, 0)] (List.nodup_singleton _) (fun x => by
      rw [List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨((hw' _).2 (Or.inl rfl)).1, rfl⟩
      · rintro ⟨a, b⟩; rcases (hw' x).1 ⟨a, by omega, by omega⟩ with rfl | rfl; rfl; exact absurd b (by norm_num))
    rw [this]; simp only [List.map_cons, List.map_nil, List.prod_singleton]; rw [d0, hr0]
  have c1' : C 1 = rootRefl cs (simpleRoot 0 + simpleRoot 1) := by
    have := hC 1 [(1, 1)] (List.nodup_singleton _) (fun x => by
      rw [List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨((hw' _).2 (Or.inr rfl)).1, rfl⟩
      · rintro ⟨a, b⟩; rcases (hw' x).1 ⟨a, by omega, by omega⟩ with rfl | rfl; exact absurd b (by norm_num); rfl)
    rw [this]; simp only [List.map_cons, List.map_nil, List.prod_singleton]; rw [d1]
  have ce : ∀ s : ℤ, 2 ≤ s → s ≤ 4 → C s = 1 := by
    intro s h2 h4
    have := hC s [] List.nodup_nil (fun x => by
      constructor
      · intro h; exact absurd h List.not_mem_nil
      · rintro ⟨a, b⟩; rcases (hw' x).1 ⟨a, by omega, by omega⟩ with rfl | rfl <;> simp only at b <;> omega)
    rw [this]; rfl
  refine ⟨c0, c1'.trans hr1, c1', ce 2 (by norm_num) (by norm_num), ce 3 (by norm_num) (by norm_num), ce 4 (by norm_num) (by norm_num), ?_, (gam2 cs χ h0 h1).symm⟩
  rw [c0, c1', hr1, ce 2 (by norm_num) (by norm_num), ce 3 (by norm_num) (by norm_num), ce 4 (by norm_num) (by norm_num)]
  simp [mul_assoc]

theorem a2cut : A2CUT := by
  intro W _ _ cs χ h0 h1 ω hω
  have hM := FANEXB.irr2 cs χ
  have hp := pl_pt cs χ h0 h1 2
  refine ⟨win2 cs χ h0 h1 (liC cs χ h0 h1) (-1) (by intro i; fin_cases i <;> simp [xC]), ?_, (VIII1STEP.l35 cs χ hM hω _ (lsC cs χ h0 h1)).1 _ hp, fun Z G h => ?_⟩
  · have a := (tab cs χ h0 h1 hω 0).2
    have b := (tab cs χ h0 h1 hω 1).2
    have c := (tab cs χ h0 h1 hω 2).2
    change ll χ ω (0, 0) = _ at a
    change ll χ ω (1, 1) = _ at b
    change ll χ ω (2, 0) = _ at c
    rw [a, b, c]; simp [lcol]; abel
  · rw [VIII1STEP.yS_ite, (exp2 cs χ h0 h1 (Or.inl rfl) h _).2]
    simp

theorem a2trans : A2TRANS := by
  intro W _ _ cs χ h0 h1 ω hω
  have hM := FANEXB.irr2 cs χ
  have hD := win2 cs χ h0 h1 (liD cs χ h0 h1) 0 (by intro i; fin_cases i <;> simp [xD])
  have hD' : ∀ x : ℤ × Fin 2, (FANCONE.Lif χ aD x ∧ 0 ≤ x.1 ∧ x.1 ≤ 4) ↔ x = (2, 0) ∨ x = (3, 1) := hD
  have key : ∀ b : ℤ × Fin 2, b = (2, 0) ∨ b = (3, 1) → (∃ (Z : Finset (ℤ × Fin 2)) (G : ℤ × Fin 2 → ℝ), IsExp χ aC b Z G) ∧
        ∀ (Z : Finset (ℤ × Fin 2)) (G : ℤ × Fin 2 → ℝ), IsExp χ aC b Z G → (∀ x ∈ Z, 0 ≤ x.1) ∧ yS χ ω 0 Z G = ll χ ω b := by
    intro b hb
    have hp : Pl χ b := ((hD' b).2 hb).1.1
    refine ⟨(VIII1STEP.l35 cs χ hM hω _ (lsC cs χ h0 h1)).1 _ hp, fun Z G h => ?_⟩
    have hpos : ∀ x ∈ Z, 0 ≤ x.1 := fun x hx => by rcases (exp2 cs χ h0 h1 hb h fun _ => 0).1 x hx with rfl | rfl <;> norm_num
    refine ⟨hpos, ?_⟩
    rw [VIII1STEP.yS_ite, Finset.sum_congr rfl fun x hx => by rw [ite_eq_left (hpos x hx)]]
    exact (((coef _ _ _ cs hM χ ω hω).2.2 _ (lsC cs χ h0 h1) b hp).2 Z G h).1.symm
  refine ⟨hD', key, fun r => ⟨fun h => ?_, fun h b hb h2 h3 Z G hZ => ?_⟩⟩
  · refine VIII1STEP.rep_ext cs χ hM hω (lsD cs χ h0 h1) 0 fun x hx h2 h3 => ?_
    rw [FANEXB.order2 cs χ] at h3
    have hx' := (hD' x).1 ⟨hx, h2, by push_cast at h3; omega⟩
    obtain ⟨⟨Z, G, hZ⟩, h5⟩ := key x hx'
    rw [h x hx h2 (by push_cast at h3; omega) Z G hZ, (h5 Z G hZ).2, rep_one]
  · rw [h, rep_one, ((key b ((hD' b).1 ⟨hb, h2, h3⟩)).2 Z G hZ).2]

end

section
open F1 F16 F74 FANCHAR
open HXT41 (levIdx)
open FANPLACE (Pl dd ll ip Fs gam)
open FANEXB (lab dcol lcol node)
open FANREAL (zpw realPart)
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

theorem a2ring : A2RING := by
  intro W _ _ cs χ h0 h1 ω hω k hk
  have hM := FANEXB.irr2 cs χ
  have ho := FANEXB.order2 cs χ
  have hst := VIII1STEP.opp_spec cs
  obtain ⟨st0, st1⟩ := star2 cs χ h0 h1 hst
  have hF := FANREAL.unitProof_FANREAL _ W _ cs hM χ ω hω k hk
  obtain ⟨-, hinj, hap, htab⟩ := (FANEXB.typeA2 W cs χ h0 h1 ω hω k hk).1
  have hE := FANEX.unitProof_FANEX.2.1 W cs χ ω hω k hk
  have h5 : ∀ z, zpw χ 5 z = -z := fun z => by
    have := FANEXB.zpw_turn cs χ 1 z
    rw [ho] at this
    rw [zpow_one, show ((-1 : ℝ) • z) = -z by module] at this
    exact this
  have inj : ∀ n : ℤ, Function.Injective (zpw χ n) := fun n a b h => by
    have := congrArg (zpw χ (-n)) h
    rwa [← FANREAL.zpw_add, ← FANREAL.zpw_add, neg_add_cancel, FANREAL.zpw_zero, FANREAL.zpw_zero] at this
  have hpl : ∀ t : ℤ, zpw χ 1 '' (zpw χ t '' realPart (Fin 2)) = zpw χ (t + 1) '' realPart (Fin 2) := fun t => by rw [add_comm, FANREAL.zpw_image]
  have hp5 : zpw χ 5 '' realPart (Fin 2) = realPart (Fin 2) := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩; rw [h5]; show (-y).2 = 0; rw [Prod.snd_neg, show y.2 = 0 from hy, neg_zero]
    · intro hz; exact ⟨-z, by show (-z).2 = 0; rw [Prod.snd_neg, show z.2 = 0 from hz, neg_zero], by rw [h5, neg_neg]⟩
  have hdis : ∀ s t : Fin 5, s ≠ t → zpw χ s '' realPart (Fin 2) ∩ zpw χ t '' realPart (Fin 2) = {0} := by
    intro s t h
    have hs := s.2
    have ht := t.2
    rcases lt_or_gt_of_ne h with h | h
    · exact hF.2.2.2 s t (by omega) (by exact_mod_cast h) (by rw [ho]; push_cast; omega)
    · rw [Set.inter_comm]; exact hF.2.2.2 t s (by omega) (by exact_mod_cast h) (by rw [ho]; push_cast; omega)
  have hw0 : ∀ i, (1 / 2 : ℝ) • ω i ≠ 0 := by
    intro i h
    have := ip_sw cs hω i i
    rw [h, ite_eq_left rfl] at this
    unfold ip at this; rw [map_zero] at this; norm_num at this
  have hneg : ∀ i, ∀ z ∈ OV cs ω i, -z ∈ OV cs ω (1 - i) := by
    rintro i _ ⟨g, rfl⟩
    have hs : F16.opp cs Set.univ (1 - i) = i := by fin_cases i; exact st1; exact st0
    refine ⟨g * F16.longest cs Set.univ, ?_⟩
    rw [FANPLACE.mulA, map_smul (F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ)), FANPLACE.st_om cs hω hst, hs, smul_neg, map_neg, Prod.neg_mk, neg_zero]
  -- the two copies as unions over the five times
  have hfalse : ∀ z, z ∈ RV χ k false ↔ ∃ t : Fin 5, z ∈ zpw χ t '' OV cs ω (node t) := by
    intro z
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨hr, -⟩ := (F44.Vert.mem_verts_cpf cs χ v).1 hv
      rw [hap] at hr
      obtain ⟨t, -, ht⟩ := Finset.mem_image.1 hr
      have e : v = ⟨lab t, v.pt⟩ := by rw [ht]
      rw [e] at hv ⊢
      obtain ⟨g, hg⟩ := ((htab t).2.2.2.1 _).1 hv
      exact ⟨t, (v.pt, 0), ⟨g, by rw [hg]⟩, (((htab t).2.2.2.2 _ hv).1).symm⟩
    · rintro ⟨t, _, ⟨g, rfl⟩, rfl⟩
      have hv := ((htab t).2.2.2.1 _).2 ⟨g, rfl⟩
      exact ⟨_, hv, ((htab t).2.2.2.2 _ hv).1.symm⟩
  have hone : ∀ v ∈ verts (cpf cs χ), zpw χ 1 (xiRay χ k ⟨false, v⟩) = xiRay χ k ⟨true, v⟩ := by
    intro v hv
    rw [FANEXB.ray_zpw cs χ hM hk false hv, FANEXB.ray_zpw cs χ hM hk true hv, ← FANREAL.zpw_add]
    congr 1; simp; ring
  have hmove : zpw χ 1 '' RV χ k false = RV χ k true := by
    ext z
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, hone v hv⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨_, ⟨v, hv, rfl⟩, hone v hv⟩
  have htrue : ∀ z, z ∈ RV χ k true ↔ ∃ t : Fin 5, z ∈ zpw χ t '' OV cs ω (1 - node t) := by
    intro z
    rw [← hmove]
    have nxt : ∀ t : Fin 5, t ≠ 4 → ((t + 1 : Fin 5) : ℤ) = 1 + t ∧ 1 - node (t + 1) = node t := by decide
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨t, u, hu, rfl⟩ := (hfalse y).1 hy
      rw [← FANREAL.zpw_add]
      by_cases h4 : t = 4
      · subst h4
        exact ⟨0, -u, hneg _ _ hu, by rw [show (1 : ℤ) + ((4 : Fin 5) : ℤ) = 5 by rfl, h5]; exact FANREAL.zpw_zero cs χ _⟩
      · obtain ⟨e1, e2⟩ := nxt t h4
        exact ⟨t + 1, u, by rw [e2]; exact hu, by rw [e1]⟩
    · rintro ⟨t, u, hu, rfl⟩
      by_cases h4 : t = 0
      · subst h4
        refine ⟨zpw χ ((4 : Fin 5) : ℤ) (-u), (hfalse _).2 ⟨4, -u, ?_, rfl⟩, ?_⟩
        · have := hneg _ _ hu
          exact this
        · rw [← FANREAL.zpw_add, show (1 : ℤ) + ((4 : Fin 5) : ℤ) = 5 by rfl, h5, neg_neg]; exact (FANREAL.zpw_zero cs χ _).symm
      · obtain ⟨s, hs, hs4⟩ : ∃ s : Fin 5, t = s + 1 ∧ s ≠ 4 := by revert h4; clear hu; revert t; decide
        subst hs
        obtain ⟨e1, e2⟩ := nxt s hs4
        rw [e2] at hu
        exact ⟨_, (hfalse _).2 ⟨s, u, hu, rfl⟩, by rw [← FANREAL.zpw_add, e1]⟩
  have hreal : ∀ i, OV cs ω i ⊆ realPart (Fin 2) := by rintro i _ ⟨g, rfl⟩; rfl
  have hnz : ∀ i, (0 : (Fin 2 →₀ ℝ) × (Fin 2 →₀ ℝ)) ∉ OV cs ω i := by
    rintro i ⟨g, h⟩
    have e : F16.CoxeterSystem.geometricRepresentation cs g ((1 / 2 : ℝ) • ω i) = 0 := (congrArg Prod.fst h).symm
    refine hw0 i ?_
    rw [← F16.Glue.geometricRepresentation_inv_apply_apply cs g ((1 / 2 : ℝ) • ω i), e, map_zero]
  have hcut : ∀ (S : Set ((Fin 2 →₀ ℝ) × (Fin 2 →₀ ℝ))) (f : Fin 5 → Fin 2), (∀ z, z ∈ S ↔ ∃ t : Fin 5, z ∈ zpw χ t '' OV cs ω (f t)) → ∀ t : Fin 5, S ∩ zpw χ t '' realPart (Fin 2) = zpw χ t '' OV cs ω (f t) := by
    intro S f hS t
    ext z
    constructor
    · rintro ⟨a, b⟩
      obtain ⟨s, hs⟩ := (hS z).1 a
      by_cases hst' : s = t
      · rw [← hst']; exact hs
      · exfalso
        have hz : z ∈ ({0} : Set _) := by rw [← hdis s t hst']; exact ⟨Set.image_mono (hreal _) hs, b⟩
        obtain ⟨u, hu, e⟩ := hs
        have : zpw χ (s : ℤ) u = zpw χ (s : ℤ) 0 := by rw [e, hz, FANREAL.zpw_eq, map_zero]
        rw [inj _ this] at hu
        exact hnz _ hu
    · intro h
      exact ⟨(hS z).2 ⟨t, h⟩, Set.image_mono (hreal _) h⟩
  have hcard : ∀ (i : Fin 2) (n : ℤ), (zpw χ n '' OV cs ω i).ncard = 3 := by
    intro i n
    rw [Set.ncard_image_of_injective _ (inj n), ← (FANEX.rank2 3 le_rfl W cs χ ω hω k hk).1.2.2.2 i]
    have : OV cs ω i = (fun y : Fin 2 →₀ ℝ => (((1 / 2 : ℝ) • y, 0) : (Fin 2 →₀ ℝ) × (Fin 2 →₀ ℝ))) '' {y | ∃ g : W, y = F16.CoxeterSystem.geometricRepresentation cs g (ω i)} := by
      ext z
      constructor
      · rintro ⟨g, rfl⟩; exact ⟨_, ⟨g, rfl⟩, by simp only [map_smul]⟩
      · rintro ⟨_, ⟨g, rfl⟩, rfl⟩; exact ⟨g, by simp only [map_smul]⟩
    rw [this, Set.ncard_image_of_injective]
    intro a b h
    exact smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) (congrArg Prod.fst h)
  have hback : zpw χ 1 '' RV χ k true = RV χ k false := by
    have hN := (FANZETA.unitProof_FANZETA _ W _ cs hM χ ω hω k hk).2
    have hR : ∀ v ∈ verts (cpf cs χ), xiRay χ k ⟨false, Rx χ v⟩ = zpw χ 1 (xiRay χ k ⟨true, v⟩) ∧ Rx χ v ∈ verts (cpf cs χ) := by
      intro v hv
      have hj := (FANJOIN.unitProof_FANJOIN.1 _ W _ cs hM χ ω hω _ hst k hk).2.2.2.2 v hv
      refine ⟨?_, hj.1⟩
      rw [hj.2.2.2.1, ← hone v hv, ← FANREAL.zpw_add]; rfl
    ext z
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨_, (hR v hv).2, (hR v hv).1.symm⟩
    · rintro ⟨v, hv, rfl⟩
      have hv' : ∀ n : ℕ, (Rx χ)^[n] v ∈ verts (cpf cs χ) := fun n => by
        induction n with
        | zero => exact hv
        | succ n ih => rw [Function.iterate_succ_apply']; exact (hR _ ih).2
      refine ⟨_, ⟨(Rx χ)^[4] v, hv' 4, rfl⟩, ?_⟩
      rw [← (hR _ (hv' 4)).1, ← Function.iterate_succ_apply' (Rx χ) 4 v, (rot5 cs χ h0 h1 v hv).1]
  refine ⟨⟨hE.1, hE.2.2.2⟩, ⟨h5, hpl⟩, hp5, hdis, fun c z hz => ?_, fun t => ⟨hcut _ _ hfalse t, hcut _ (fun t => 1 - node t) htrue t, ?_, ?_⟩, fun c t => ?_⟩
  · cases c
    · obtain ⟨t, h⟩ := (hfalse z).1 hz; exact ⟨t, Set.image_mono (hreal _) h⟩
    · obtain ⟨t, h⟩ := (htrue z).1 hz; exact ⟨t, Set.image_mono (hreal _) h⟩
  · rw [hcut _ _ hfalse t]; exact hcard _ _
  · rw [hcut _ (fun t => 1 - node t) htrue t]; exact hcard _ _
  · rw [Set.image_inter (inj 1), hpl]
    cases c
    · rw [hmove]; rfl
    · rw [hback]; rfl

end

section
open F1 F16 F74 CLCHART
open FANCHAR (Lists lft time num IsWindow)
open HXT41 (levIdx)
open FANPLACE (Pl)
open VIII10A (TT Lbl)
open JOIN68 (IsPi IsTheta)
open FANEXB (sec)
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section One
variable {M : CoxeterMatrix (Fin 1)} {W : Type} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

theorem lab1 (v : Fin 1 →₀ ℝ) (x : ℝ) : JOIN68.labFun cs (fun _ : Fin 1 => v) (fun _ => x) = dlt cs v x := by
  funext b
  unfold JOIN68.labFun dlt
  rw [Fin.sum_univ_one]
  by_cases h : v = b.1
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right fun e => h e.symm]

theorem lists1 {v : Fin 1 →₀ ℝ} (hv : v ∈ aPos cs) : Lists χ (fun _ : Fin 1 => v) := by
  refine ⟨fun i j _ => Subsingleton.elim i j, (F76.OneSheet.isCluster_iff cs χ _).2 ⟨(F44.Bridge.mem_gammaC_iff χ _).2 ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩, ?_⟩⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; exact hv
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact absurd rfl hxy
  · simp

/-- the value of the map on a sum of a multiple of a vector of the first copy and a multiple of a neighbour of the second copy -/
theorem piVal {ω : Fin 1 → Fin 1 →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (Fin 1 →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)
    {P : VC cs → TT χ × TT χ} (hP : IsPi cs χ k P) {v v' : Fin 1 →₀ ℝ} (hv : v ∈ aPos cs) (hv' : v' ∈ aPos cs) (f : ℤ) (hf : ∃ n : ℤ, f = levIdx χ v + n * 4) {y x : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x) :
    (P (toVC cs (y • FANREAL.zpw χ f ((1 / 2 : ℝ) • ω 0, 0) + x • FANREAL.zpw χ (f + if v = v' then 1 else -1) ((1 / 2 : ℝ) • ω 0, 0)))).1.1 = dlt cs v' x ∧
    (P (toVC cs (y • FANREAL.zpw χ f ((1 / 2 : ℝ) • ω 0, 0) + x • FANREAL.zpw χ (f + if v = v' then 1 else -1) ((1 / 2 : ℝ) • ω 0, 0)))).2.1 = dlt cs v y := by
  have hM : IsIrreducible M := FANEXB.irr1
  have ho := FANEXB.order1 cs χ
  have ha := lists1 cs χ hv
  have hb := lists1 cs χ hv'
  obtain ⟨r, hr, -⟩ := CLJUMP.trans_exists cs χ hM ha hb
  obtain ⟨G, hG, -⟩ := ((FANCHAR.unitProof_FANCHAR _ W M cs hM χ).1 _ _ ha hb).1
  have hr' : FANTWO.IsTrans χ (fun _ : Fin 1 => v) (fun _ => v') G 0 r := by
    intro j m h0 h1
    exact hr j m (fun i => m + num χ v v') (fun i => G i j) h0 (by linarith) (fun i => FANTWO.numwin cs χ hM ha hb i j m) (FANTWO.expl cs χ hG j m)
  -- the group element that moves the vector of the first copy to the time `f`
  obtain ⟨n, hn⟩ := hf
  obtain ⟨g, hg⟩ : ∃ g : W, xiRay χ k ⟨false, ⟨v, ρ g (xv χ v)⟩⟩ = FANREAL.zpw χ f ((1 / 2 : ℝ) • ω 0, 0) := by
    obtain ⟨n0, hn0⟩ := FANEXB.u_form cs χ (FANEXB.om1 cs hω) hk hv 1 false
    simp only [Bool.false_eq_true, ite_false, add_zero] at hn0
    have hz : ∀ m : ℤ, FANREAL.zpw χ (levIdx χ v + n0 * 4 + m * 4) ((1 / 2 : ℝ) • ω 0, 0) = ((-1 : ℝ) ^ m) • FANREAL.zpw χ (levIdx χ v + n0 * 4) ((1 / 2 : ℝ) • ω 0, 0) := fun m => by
      rw [add_comm, FANREAL.zpw_add, show m * 4 = m * ((χ.order : ℤ) + 2) by rw [ho]; push_cast; ring, FANEXB.zpw_turn]
    have e : f = levIdx χ v + n0 * 4 + (n - n0) * 4 := by rw [hn]; ring
    rw [e, hz, ← hn0]
    rcases Int.even_or_odd (n - n0) with h | h
    · exact ⟨1, by rw [h.neg_one_zpow, one_smul]⟩
    · refine ⟨cs.simple 0, ?_⟩
      rw [h.neg_one_zpow, ← CLSTAB.act_ray, ← CLSTAB.act_ray]
      have hs : ∀ u : Fin 1 →₀ ℝ, ρ (cs.simple 0) u = -u := fun u => by
        have hu : u = u 0 • simpleRoot 0 := Finsupp.ext fun i => by rw [Subsingleton.elim i 0]; simp [simpleRoot]
        rw [hu, map_smul, FANEXB.sa, smul_neg]
      unfold CLSTAB.act
      refine Prod.ext ?_ ?_
      · simp [hs]
      · simp [hs]
  have hq := hP g (fun _ => v) (fun _ => v') r (fun _ => y) (fun _ => x) ha hb hr (fun _ => hy) fun _ => hx
  rw [lab1, lab1, CLSTAB.act_pt, Fin.sum_univ_one, Fin.sum_univ_one, hg] at hq
  have hty := ((FANEXB.typeA1 M W cs χ ω hω k hk).2.1 _ _ G ha hb hG).2.2 r hr' g _ _ rfl rfl
  have hw : xiRay χ k ⟨true, ⟨v', ρ (g * r) (xv χ v')⟩⟩ = FANREAL.zpw χ (f + if v = v' then 1 else -1) ((1 / 2 : ℝ) • ω 0, 0) := by
    by_cases h : v = v'
    · rw [ite_eq_left h, add_comm, FANREAL.zpw_add, ← hg]; exact hty.1 (by rw [h])
    · rw [ite_eq_right h, add_comm, FANREAL.zpw_add, ← hg]; exact hty.2 fun e => h (congrFun e 0)
  rw [hw] at hq
  exact hq

theorem dlt_zero (v : Fin 1 →₀ ℝ) : dlt cs v 0 = 0 := by funext b; unfold dlt; simp

theorem dlt_mem (v : Fin 1 →₀ ℝ) {x : ℝ} (hx : 0 ≤ x) : dlt cs v x ∈ TT χ := by
  classical
  refine ⟨fun b => by unfold dlt; split_ifs; exacts [hx, le_rfl], fun b b' h h' hne => ?_⟩
  have : ∀ {b : Lbl cs}, dlt cs v x b ≠ 0 → b.1 = v := fun {b} h => by by_contra e; exact h (by unfold dlt; rw [ite_eq_right e])
  exact absurd (Subtype.ext ((this h).trans (this h').symm)) hne

theorem dlt_supp {v : Fin 1 →₀ ℝ} (hv : v ∈ aPos cs) {φ : Lbl cs → ℝ} (h : ∀ b, φ b ≠ 0 → b.1 = v) : φ = dlt cs v (φ ⟨v, hv⟩) := by
  classical
  funext b
  unfold dlt
  by_cases e : b.1 = v
  · rw [ite_eq_left e]; exact congrArg φ (Subtype.ext e)
  · rw [ite_eq_right e]; by_contra h'; exact e (h b h')

theorem dlt_supp' (v : Fin 1 →₀ ℝ) (x : ℝ) (b : Lbl cs) (h : dlt cs v x b ≠ 0) : b.1 = v := by
  classical
  by_contra e; exact h (by unfold dlt; rw [ite_eq_right e])

theorem neg1 (u : Fin 1 →₀ ℝ) : ρ (cs.simple 0) u = -u := by
  have hu : u = u 0 • simpleRoot 0 := Finsupp.ext fun i => by rw [Subsingleton.elim i 0]; simp [simpleRoot]
  rw [hu, map_smul, FANEXB.sa, smul_neg]

theorem act1 (z : (Fin 1 →₀ ℝ) × (Fin 1 →₀ ℝ)) : CLSTAB.act cs (cs.simple 0) z = -z := by
  unfold CLSTAB.act
  exact Prod.ext (neg1 cs z.1) (neg1 cs z.2)

theorem s_ne : cs.simple 0 ≠ 1 := fun h => by
  have := neg1 cs (simpleRoot 0)
  rw [h, rep_one] at this
  exact FANEXB.ne1 this

theorem quad_inj {v v' u u' : Fin 1 →₀ ℝ} (hv : v ∈ aPos cs) (hv' : v' ∈ aPos cs) (h : Quad χ v v' = Quad χ u u') : v = u ∧ v' = u' := by
  classical
  have hp : ((⟨dlt cs v' 1, dlt_mem cs χ v' zero_le_one⟩, ⟨dlt cs v 1, dlt_mem cs χ v zero_le_one⟩) : TT χ × TT χ) ∈ Quad χ v v' :=
    ⟨fun b hb => dlt_supp' cs _ _ b hb, fun b hb => dlt_supp' cs _ _ b hb⟩
  rw [h] at hp
  exact ⟨hp.1 ⟨v, hv⟩ (by show dlt cs v 1 _ ≠ 0; unfold dlt; rw [ite_eq_left rfl]; exact one_ne_zero), hp.2 ⟨v', hv'⟩ (by show dlt cs v' 1 _ ≠ 0; unfold dlt; rw [ite_eq_left rfl]; exact one_ne_zero)⟩

/-- the image of a set of points `z s t` is a quadrant -/
theorem img {P : VC cs → TT χ × TT χ} {v v' : Fin 1 →₀ ℝ} (hv : v ∈ aPos cs) (hv' : v' ∈ aPos cs) (z : ℝ → ℝ → (Fin 1 →₀ ℝ) × (Fin 1 →₀ ℝ))
    (h : ∀ y x, 0 ≤ y → 0 ≤ x → (P (toVC cs (z y x))).1.1 = dlt cs v' x ∧ (P (toVC cs (z y x))).2.1 = dlt cs v y) :
    P '' (toVC cs '' {w | ∃ y x : ℝ, 0 ≤ y ∧ 0 ≤ x ∧ w = z y x}) = Quad χ v v' := by
  ext p
  constructor
  · rintro ⟨_, ⟨_, ⟨y, x, hy, hx, rfl⟩, rfl⟩, rfl⟩
    refine ⟨fun b hb => ?_, fun b hb => ?_⟩
    · rw [(h y x hy hx).2] at hb; exact dlt_supp' cs _ _ b hb
    · rw [(h y x hy hx).1] at hb; exact dlt_supp' cs _ _ b hb
  · rintro ⟨h1, h2⟩
    have hy := p.2.2.1 ⟨v, hv⟩
    have hx := p.1.2.1 ⟨v', hv'⟩
    refine ⟨_, ⟨_, ⟨_, _, hy, hx, rfl⟩, rfl⟩, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · rw [(h _ _ hy hx).1]; exact (dlt_supp cs hv' h2).symm
    · rw [(h _ _ hy hx).2]; exact (dlt_supp cs hv h1).symm

/-- the values on the sector number `j` -/
theorem secVal (h0 : χ.colour 0 = false) {ω : Fin 1 → Fin 1 →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (Fin 1 →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)
    {P : VC cs → TT χ × TT χ} (hP : IsPi cs χ k P) (j : Fin 8) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (P (toVC cs (s • FANREAL.zpw χ j ((1 / 2 : ℝ) • ω 0, 0) + t • FANREAL.zpw χ (j + 1) ((1 / 2 : ℝ) • ω 0, 0)))).1.1 = dlt cs (snd8 j) (if (j : ℕ) % 2 = 0 then t else s) ∧
    (P (toVC cs (s • FANREAL.zpw χ j ((1 / 2 : ℝ) • ω 0, 0) + t • FANREAL.zpw χ (j + 1) ((1 / 2 : ℝ) • ω 0, 0)))).2.1 = dlt cs (fst8 j) (if (j : ℕ) % 2 = 0 then s else t) := by
  obtain ⟨l2, l0⟩ := FANEXB.lv1w cs χ h0
  have m2 := FANEXB.ap1p cs
  have m0 := FANEXB.ap1n cs
  have E : ∀ (j : ℤ) (v : Fin 1 →₀ ℝ) (hv : v ∈ aPos cs) (n : ℤ), j = levIdx χ v + n * 4 →
      (P (toVC cs (s • FANREAL.zpw χ j ((1 / 2 : ℝ) • ω 0, 0) + t • FANREAL.zpw χ (j + 1) ((1 / 2 : ℝ) • ω 0, 0)))).1.1 = dlt cs v t ∧
      (P (toVC cs (s • FANREAL.zpw χ j ((1 / 2 : ℝ) • ω 0, 0) + t • FANREAL.zpw χ (j + 1) ((1 / 2 : ℝ) • ω 0, 0)))).2.1 = dlt cs v s := by
    intro j v hv n hn
    have := piVal cs χ hω hk hP hv hv j ⟨n, hn⟩ hs ht
    rwa [ite_eq_left rfl] at this
  have O : ∀ (j : ℤ) (v v' : Fin 1 →₀ ℝ) (hv : v ∈ aPos cs) (hv' : v' ∈ aPos cs) (hne : v ≠ v') (n : ℤ), j + 1 = levIdx χ v + n * 4 →
      (P (toVC cs (s • FANREAL.zpw χ j ((1 / 2 : ℝ) • ω 0, 0) + t • FANREAL.zpw χ (j + 1) ((1 / 2 : ℝ) • ω 0, 0)))).1.1 = dlt cs v' s ∧
      (P (toVC cs (s • FANREAL.zpw χ j ((1 / 2 : ℝ) • ω 0, 0) + t • FANREAL.zpw χ (j + 1) ((1 / 2 : ℝ) • ω 0, 0)))).2.1 = dlt cs v t := by
    intro j v v' hv hv' hne n hn
    have := piVal cs χ hω hk hP hv hv' (j + 1) ⟨n, hn⟩ ht hs
    rwa [ite_eq_right hne, add_neg_cancel_right, add_comm (t • _)] at this
  have n1 := FANEXB.ne1
  fin_cases j
  · exact E 0 (-simpleRoot 0) m0 0 (by rw [l0]; rfl)
  · exact O 1 (simpleRoot 0) (-simpleRoot 0) m2 m0 n1 0 (by rw [l2]; rfl)
  · exact E 2 (simpleRoot 0) m2 0 (by rw [l2]; rfl)
  · exact O 3 (-simpleRoot 0) (simpleRoot 0) m0 m2 n1.symm 1 (by rw [l0]; rfl)
  · exact E 4 (-simpleRoot 0) m0 1 (by rw [l0]; rfl)
  · exact O 5 (simpleRoot 0) (-simpleRoot 0) m2 m0 n1 1 (by rw [l2]; rfl)
  · exact E 6 (simpleRoot 0) m2 1 (by rw [l2]; rfl)
  · exact O 7 (-simpleRoot 0) (simpleRoot 0) m0 m2 n1.symm 2 (by rw [l0]; rfl)
end One

theorem a1map : A1MAP := by
  intro M W _ _ cs χ h0 ω hω k hk
  have hM : IsIrreducible M := FANEXB.irr1
  obtain ⟨hex, hall⟩ := (JOIN68.viii_10_5 cs hM χ).2 k hk
  refine ⟨hex, fun P hP => ?_⟩
  obtain ⟨⟨-, -, hsur, hfib⟩, hS⟩ := hall P hP
  have ho := FANEXB.order1 cs χ
  obtain ⟨l2, l0⟩ := FANEXB.lv1w cs χ h0
  have m2 := FANEXB.ap1p cs
  have m0 := FANEXB.ap1n cs
  have n1 := FANEXB.ne1
  have hV := secVal cs χ h0 hω hk hP
  have hfst : ∀ j, fst8 j ∈ aPos cs := by intro j; fin_cases j; exacts [m0, m2, m2, m0, m0, m2, m2, m0]
  have hsnd : ∀ j, snd8 j ∈ aPos cs := by intro j; fin_cases j; exacts [m0, m0, m2, m2, m0, m0, m2, m2]
  have hsec : ∀ j : ℤ, sec χ (ω 0) j = {z | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ z = s • FANREAL.zpw χ j ((1 / 2 : ℝ) • ω 0, 0) + t • FANREAL.zpw χ (j + 1) ((1 / 2 : ℝ) • ω 0, 0)} := fun j => (FANEXB.scale_sec cs χ j).symm
  have himg : ∀ j : Fin 8, P '' (toVC cs '' sec χ (ω 0) j) = Quad χ (fst8 j) (snd8 j) := by
    intro j
    by_cases h : (j : ℕ) % 2 = 0
    · rw [hsec]
      refine img cs χ (hfst j) (hsnd j) (fun y x => y • FANREAL.zpw χ j ((1 / 2 : ℝ) • ω 0, 0) + x • FANREAL.zpw χ (j + 1) ((1 / 2 : ℝ) • ω 0, 0)) fun y x hy hx => ?_
      have := hV j y x hy hx
      rwa [ite_eq_left h, ite_eq_left h] at this
    · have e : sec χ (ω 0) j = {w | ∃ y x : ℝ, 0 ≤ y ∧ 0 ≤ x ∧ w = x • FANREAL.zpw χ j ((1 / 2 : ℝ) • ω 0, 0) + y • FANREAL.zpw χ (j + 1) ((1 / 2 : ℝ) • ω 0, 0)} := by
        rw [hsec]; ext w; exact ⟨fun ⟨s, t, a, b, c⟩ => ⟨t, s, b, a, c⟩, fun ⟨s, t, a, b, c⟩ => ⟨t, s, b, a, c⟩⟩
      rw [e]
      refine img cs χ (hfst j) (hsnd j) (fun y x => x • FANREAL.zpw χ j ((1 / 2 : ℝ) • ω 0, 0) + y • FANREAL.zpw χ (j + 1) ((1 / 2 : ℝ) • ω 0, 0)) fun y x hy hx => ?_
      have := hV j x y hx hy
      rwa [ite_eq_right h, ite_eq_right h] at this
  have hz4 : ∀ (j : ℤ) z, FANREAL.zpw χ (j + 4) z = -FANREAL.zpw χ j z := fun j z => by
    rw [add_comm, FANREAL.zpw_add, show (4 : ℤ) = 1 * ((χ.order : ℤ) + 2) by rw [ho]; norm_num, FANEXB.zpw_turn, zpow_one]; module
  have hact : ∀ j : ℤ, CLSTAB.act cs (cs.simple 0) '' sec χ (ω 0) j = sec χ (ω 0) (j + 4) := by
    intro j
    ext w
    constructor
    · rintro ⟨_, ⟨s, t, a, b, rfl⟩, rfl⟩
      exact ⟨s, t, a, b, by rw [act1, hz4, show j + 4 + 1 = (j + 1) + 4 by ring, hz4]; module⟩
    · rintro ⟨s, t, a, b, rfl⟩
      exact ⟨_, ⟨s, t, a, b, rfl⟩, by rw [act1, hz4, show j + 4 + 1 = (j + 1) + 4 by ring, hz4]; module⟩
  have hone : ∀ S : Set ((Fin 1 →₀ ℝ) × (Fin 1 →₀ ℝ)), CLSTAB.act cs 1 '' S = S := fun S => by
    have : ∀ z, CLSTAB.act cs 1 z = z := fun z => by unfold CLSTAB.act; exact Prod.ext (rep_one cs z.1) (rep_one cs z.2)
    ext w; simp [this]
  have hiff : ∀ v ∈ aPos cs, ∀ v' ∈ aPos cs, ∀ i : Fin 8, P '' (toVC cs '' sec χ (ω 0) i) = Quad χ v v' ↔ fst8 i = v ∧ snd8 i = v' := fun v hv v' hv' i => by
    rw [himg]; exact ⟨fun h => quad_inj cs χ (hfst i) (hsnd i) h, fun h => by rw [h.1, h.2]⟩
  have hP0 : (P 0).1.1 = 0 ∧ (P 0).2.1 = 0 := by
    have := hV 0 0 0 le_rfl le_rfl
    rw [zero_smul, zero_smul, add_zero, map_zero, ite_self, dlt_zero, dlt_zero] at this
    exact this
  -- the point of `P` at `u` is that of `0` only for `u = 0`
  have hP00 : ∀ u, P u = P 0 → u = 0 := fun u h => by
    obtain ⟨g, hg⟩ := (hfib u 0).1 h
    rw [← hg]
    show toVC cs (CLSTAB.act cs g ((toVC cs).symm 0)) = 0
    rw [map_zero, map_zero, map_zero]
  have hreg : ∀ u : VC cs, u ∈ Reg cs ↔ u ≠ 0 := by
    have hs : ∀ u : VC cs, cs.simple 0 • u = -u := fun u => by
      show toVC cs (CLSTAB.act cs (cs.simple 0) ((toVC cs).symm u)) = -u
      rw [act1, map_neg, LinearEquiv.apply_symm_apply]
    intro u
    constructor
    · rintro h rfl
      exact h (cs.simple 0) (cs.isReflection_simple 0) (by rw [hs, neg_zero])
    · intro h t ht e
      rcases FANEXB.w2 cs t with rfl | rfl
      · have := ht.odd_length; rw [cs.length_one] at this; exact absurd this (by decide)
      · rw [hs] at e
        have : (2 : ℝ) • u = 0 := by
          rw [two_smul]; nth_rw 1 [← e]; exact neg_add_cancel u
        exact h ((smul_eq_zero.1 this).resolve_left two_ne_zero)
  have hReg : P '' Reg cs = {p | p ≠ P 0} := by
    ext p
    constructor
    · rintro ⟨u, hu, rfl⟩ h
      exact (hreg u).1 hu (hP00 u h)
    · intro h
      obtain ⟨u, rfl⟩ := hsur p
      exact ⟨u, (hreg u).2 fun e => h (by rw [e]), rfl⟩
  refine ⟨⟨?_, n1.symm, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨fun p => ?_, fun v hv v' hv' u hu u' hu' h => quad_inj cs χ hv hv' h⟩, himg, ?_, ?_, ?_, ⟨hP0.1, hP0.2, hReg⟩, ?_, ?_⟩
  · ext b
    constructor
    · intro hb; rcases FANEXB.ap1 cs hb with rfl | rfl; exacts [Or.inr rfl, Or.inl rfl]
    · rintro (rfl | rfl); exacts [m0, m2]
  · obtain ⟨x, hx, h1, h2⟩ := VIII1STEP.lift_exists cs χ hM m0 0
    have : x = (0, 0) := Prod.ext (by rw [h1, FANPAIRS.time_zero, l0]; rfl) (Subsingleton.elim _ _)
    rw [this] at hx h1 h2; exact ⟨hx, 0, h1, h2⟩
  · obtain ⟨x, hx, h1, h2⟩ := VIII1STEP.lift_exists cs χ hM m2 0
    have : x = (2, 0) := Prod.ext (by rw [h1, FANPAIRS.time_zero, l2]; rfl) (Subsingleton.elim _ _)
    rw [this] at hx h1 h2; exact ⟨hx, 0, h1, h2⟩
  · exact (FANEX.unitProof_FANEX.2.2 M W cs χ ω hω k hk).1.1
  · rw [(FANEXB.typeA1 M W cs χ ω hω k hk).1]
    ext K
    constructor
    · rintro ⟨j, a, b, rfl⟩
      exact ⟨⟨j.toNat, by omega⟩, by simp only; rw [Int.toNat_of_nonneg a]⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j, by positivity, by have := j.2; omega, rfl⟩
  · intro i j h
    simp only at h
    have h1 := himg i
    rw [h, himg j] at h1
    obtain ⟨e1, e2⟩ := quad_inj cs χ (hfst j) (hsnd j) h1
    have key : ∀ i j : Fin 8, fst8 j = fst8 i → snd8 j = snd8 i → i = j ∨ i = j + 4 := by
      intro i j e1 e2
      fin_cases i <;> fin_cases j <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd e1 n1 | exact absurd e1 n1.symm | exact absurd e2 n1 | exact absurd e2 n1.symm
    rcases key i j e1 e2 with e | e
    · exact e
    · exfalso
      have h3 : sec χ (ω 0) (i : ℕ) = sec χ (ω 0) ((j : ℕ) + 4) := by
        rw [e]
        have : ∃ n : ℤ, (((j + 4 : Fin 8) : ℕ) : ℤ) = ((j : ℕ) + 4 : ℤ) + n * 8 := by
          refine ⟨-(((j : ℕ) + 4) / 8 : ℤ), ?_⟩
          rw [Fin.val_add, show ((4 : Fin 8) : ℕ) = 4 from rfl]; push_cast; omega
        obtain ⟨n, hn⟩ := this
        rw [hn, FANEXB.sec_per]
      have hmem : FANREAL.zpw χ (j : ℕ) ((1 / 2 : ℝ) • ω 0, 0) ∈ sec χ (ω 0) ((j : ℕ) + 4) := by
        rw [← h3, h, hsec]; exact ⟨1, 0, zero_le_one, le_rfl, by module⟩
      rw [hsec] at hmem
      obtain ⟨s, t, hs, ht, e3⟩ := hmem
      rw [hz4, show ((j : ℕ) : ℤ) + 4 + 1 = ((j : ℕ) + 1) + 4 by ring, hz4] at e3
      have e4 : (1 + s) • FANREAL.zpw χ (j : ℕ) ((1 / 2 : ℝ) • ω 0, 0) + t • FANREAL.zpw χ ((j : ℕ) + 1) ((1 / 2 : ℝ) • ω 0, 0) = 0 := by
        linear_combination (norm := module) e3
      have h5 := hV j (1 + s) t (by linarith) ht
      rw [e4, map_zero, hP0.1, hP0.2] at h5
      have hz : ∀ (v : Fin 1 →₀ ℝ) (hv : v ∈ aPos cs) (x : ℝ), (0 : Lbl cs → ℝ) = dlt cs v x → x = 0 := fun v hv x e => by
        have := congrFun e ⟨v, hv⟩
        unfold dlt at this; rw [ite_eq_left rfl] at this; exact this.symm
      by_cases hj : (j : ℕ) % 2 = 0
      · have := hz _ (hfst j) _ h5.2; rw [ite_eq_left hj] at this; linarith
      · have := hz _ (hsnd j) _ h5.1; rw [ite_eq_right hj] at this; linarith
  · obtain ⟨u, rfl⟩ := hsur p
    obtain ⟨g, a, b, r, y, x, G, ha, hb, hr, -, hy, hx, he⟩ := (CLSTAB.unitProof_CLSTAB _ W M cs hM χ ω hω k hk).1 ((toVC cs).symm u)
    have h := hP g a b r y x ha hb hr hy hx
    rw [← he.2, LinearEquiv.apply_symm_apply] at h
    have e : ∀ a : Fin 1 → Fin 1 →₀ ℝ, a = fun _ => a 0 := fun a => funext fun i => by rw [Subsingleton.elim i 0]
    have e' : ∀ y : Fin 1 → ℝ, y = fun _ => y 0 := fun a => funext fun i => by rw [Subsingleton.elim i 0]
    rw [e a, e b, e' x, e' y, lab1, lab1] at h
    refine ⟨a 0, FANCHAR.mem_ap cs χ ha 0, b 0, FANCHAR.mem_ap cs χ hb 0, fun c hc => ?_, fun c hc => ?_⟩
    · rw [h.2] at hc; exact dlt_supp' cs _ _ c hc
    · rw [h.1] at hc; exact dlt_supp' cs _ _ c hc
  · intro j; fin_cases j <;> simp [fst8, snd8, n1, n1.symm]
  · intro v hv v' hv'
    have hj : ∃ j : Fin 8, fst8 j = v ∧ snd8 j = v' ∧ (j + 4 : Fin 8).val = j.val + 4 := by
      rcases FANEXB.ap1 cs hv with rfl | rfl <;> rcases FANEXB.ap1 cs hv' with rfl | rfl
      exacts [⟨2, rfl, rfl, rfl⟩, ⟨1, rfl, rfl, rfl⟩, ⟨3, rfl, rfl, rfl⟩, ⟨0, rfl, rfl, rfl⟩]
    obtain ⟨j, e1, e2, e3⟩ := hj
    refine ⟨j, fun i => ?_, fun g => ⟨fun h => by rw [h, hone], fun h => ?_⟩⟩
    · rw [hiff v hv v' hv', ← e1, ← e2]
      clear e1 e2 e3
      fin_cases i <;> fin_cases j <;> simp [fst8, snd8, n1, n1.symm]
    · rw [(FANEXB.w2 cs g).resolve_left h, hact, e3]; push_cast; rfl
  · intro v hv y hy
    obtain ⟨hr, g, hg⟩ := (F44.Vert.mem_verts_cpf cs χ v).1 hv
    have ev : v = ⟨v.root, F16.CoxeterSystem.geometricRepresentation cs g (xv χ v.root)⟩ := by rw [← hg]
    obtain ⟨n, hn⟩ := FANEXB.u_form cs χ (FANEXB.om1 cs hω) hk hr g false
    obtain ⟨m, hm⟩ := FANEXB.u_form cs χ (FANEXB.om1 cs hω) hk hr g true
    rw [← ev] at hn hm
    simp only [Bool.false_eq_true, ite_false, ite_true, add_zero] at hn hm
    have a := piVal cs χ hω hk hP hr hr (levIdx χ v.root + n * 4) ⟨n, rfl⟩ hy le_rfl
    have b := piVal cs χ hω hk hP hr hr (levIdx χ v.root + m * 4) ⟨m, rfl⟩ le_rfl hy
    rw [ite_eq_left rfl, zero_smul, add_zero, dlt_zero] at a
    rw [ite_eq_left rfl, zero_smul, zero_add, dlt_zero, add_right_comm] at b
    rw [hn, hm]
    exact ⟨a.1, a.2, b.1, b.2⟩
  · exact ((VIII10C.unitProof_VIII10C.1 _ W M cs hM χ ω hω k hk).2.2.1)
  · intro A s₀ e hA
    obtain ⟨hT, hT2⟩ := hS A s₀ e hA
    refine ⟨hT, fun T hTT p => ?_⟩
    obtain ⟨⟨Ψ, hΨ, hΨS⟩, -⟩ := hT2 T hTT
    rw [← hΨS]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, h⟩ e
      rw [hΨ] at h
      have h1 := T.injective (congrArg Prod.fst h)
      have h2 := T.injective (congrArg Prod.snd h)
      have : P u = p := Prod.ext h1 h2
      exact (hreg u).1 hu (hP00 u (this.trans e))
    · intro h
      obtain ⟨u, rfl⟩ := hsur p
      exact ⟨_, ⟨u, (hreg u).2 fun e => h (by rw [e]), rfl⟩, hΨ u⟩

end

section
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
open F1 F16 F74 FANCHAR
open HXT41 (levIdx)
open FANPLACE (Pl dd ll ip Fs gam)
open FANEXB (lab dcol lcol node)
open EXA3 (IsA3 eA uv sg Cor)
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

theorem eA_det {A A' : Finset (Fin 4)} (h : 0 < A.card ∧ A.card < 4) (h' : 0 < A'.card ∧ A'.card < 4) (e : eA A = eA A') : A = A' := by
  have key : ∀ A : Finset (Fin 4), 0 < A.card ∧ A.card < 4 → ∀ z, (0 < EXA3.crd (eA A) z ↔ z ∈ A) := by
    intro A h z
    rw [EXA3.crd_eA]
    have h1 : (0 : ℝ) < A.card := by exact_mod_cast h.1
    have h2 : (A.card : ℝ) < 4 := by exact_mod_cast h.2
    split_ifs with hz
    · exact ⟨fun _ => hz, fun _ => by linarith⟩
    · exact ⟨fun h => by linarith, fun h => absurd h hz⟩
  ext z
  rw [← key A h z, ← key A' h' z, e]

theorem ck1 : ∀ A A' : Finset (Fin 4), A.card = 2 → Cor A' → ((∃ (w : Equiv.Perm (Fin 4)) (i j : Fin 3), i ≠ j ∧
      A = (Finset.univ.filter fun z : Fin 4 => z ≤ i.castSucc).image w ∧ A' = (Finset.univ.filter fun z : Fin 4 => z ≤ j.castSucc).image w) ↔
      ∃ i : Fin 3, (A = {0, i.succ} ∧ sg A' i = 1) ∨ (A = {0, i.succ}ᶜ ∧ sg A' i = -1)) := by decide +kernel

theorem ck2 : ∀ A A' : Finset (Fin 4), Cor A → Cor A' → ((∃ (w : Equiv.Perm (Fin 4)) (i j : Fin 3), i ≠ j ∧
      A = (Finset.univ.filter fun z : Fin 4 => z ≤ i.castSucc).image w ∧ A' = (Finset.univ.filter fun z : Fin 4 => z ≤ j.castSucc).image w) ↔
      (Finset.univ.filter fun i => sg A i ≠ sg A' i).card = 1) := by decide +kernel

theorem cubeedge : CUBEEDGE := by
  classical
  intro cs χ h3 ω hω
  have hM := EXA3.irr h3
  have hw : ∀ i, (1 / 2 : ℝ) • ω i = eA (Finset.univ.filter fun z => z ≤ i.castSucc) := by
    intro i
    refine FANPLACE.om_ext cs hω fun j => ?_
    rw [map_smul, hω i j, EXA3.bf_crd]
    simp only [EXA3.crd_simple, EXA3.crd_eA, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp +decide <;> norm_num
  have hE : ∀ A A' : Finset (Fin 4), (0 < A.card ∧ A.card < 4) → (0 < A'.card ∧ A'.card < 4) → (CoxEdge cs ω A A' ↔ ∃ (w : Equiv.Perm (Fin 4)) (i j : Fin 3), i ≠ j ∧
      A = (Finset.univ.filter fun z : Fin 4 => z ≤ i.castSucc).image w ∧ A' = (Finset.univ.filter fun z : Fin 4 => z ≤ j.castSucc).image w) := by
    intro A A' h h'
    have hc : ∀ (w : Equiv.Perm (Fin 4)) (i : Fin 3), 0 < ((Finset.univ.filter fun z : Fin 4 => z ≤ i.castSucc).image w).card ∧ ((Finset.univ.filter fun z : Fin 4 => z ≤ i.castSucc).image w).card < 4 := by
      intro w i
      rw [Finset.card_image_of_injective _ w.injective]
      revert i; decide
    unfold CoxEdge
    refine exists_congr fun w => exists_congr fun i => exists_congr fun j => and_congr_right fun _ => ?_
    rw [hw, hw, EXA3.act_eA h3, EXA3.act_eA h3]
    exact and_congr ⟨fun e => eA_det h (hc w i) e, fun e => by rw [← e]⟩ ⟨fun e => eA_det h' (hc w j) e, fun e => by rw [← e]⟩
  have hF : ∀ A A' : Finset (Fin 4), A.card = 2 → (OnFace A A' ↔ ∃ i : Fin 3, (A = {0, i.succ} ∧ sg A' i = 1) ∨ (A = {0, i.succ}ᶜ ∧ sg A' i = -1)) := by
    intro A A' hA
    unfold OnFace
    refine exists_congr fun i => or_congr (and_congr_left fun _ => ?_) (and_congr_left fun _ => ?_)
    · have h2 : ({0, i.succ} : Finset (Fin 4)).card = 2 := by clear * -; revert i; decide
      unfold uv
      constructor
      · intro e; exact eA_det (by omega) (by omega) (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) e)
      · intro e; rw [e]
    · have h2 : ({0, i.succ}ᶜ : Finset (Fin 4)).card = 2 := by clear * -; revert i; decide
      unfold uv
      rw [← smul_neg, ← EXA3.eA_compl]
      constructor
      · intro e; exact eA_det (by omega) (by omega) (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) e)
      · intro e; rw [e]
  have hp : ∀ A : Finset (Fin 4), Cor A → 0 < A.card ∧ A.card < 4 := by decide +kernel
  refine ⟨fun k hk => ?_, fun w i => ⟨(Finset.univ.filter fun z => z ≤ i.castSucc).image w, ?_, by rw [hw, EXA3.act_eA h3]⟩, fun A A' hA hA' => ?_, fun A A' hA hA' => ?_, fun A A' hA hA' => ?_, fun A hA => ⟨?_, fun A' hA' => ?_⟩⟩
  · have h := (FANREAL.unitProof_FANREAL (Fin 3) _ _ cs hM χ ω hω k hk).2.1 0
    have e : ∀ S : Set ((Fin 3 →₀ ℝ) × (Fin 3 →₀ ℝ)), FANREAL.zpw χ 0 '' S = S := fun S => by
      have : ∀ z, FANREAL.zpw χ 0 z = z := fun z => by unfold FANREAL.zpw; simp
      ext w; simp [this]
    simpa only [e] using h
  · rw [Finset.card_image_of_injective _ w.injective]; revert i; decide
  · rw [hE A A' (by omega) (hp A' hA'), hF A A' hA]
    exact ck1 A A' hA hA'
  · rw [hE A A' (hp A hA) (hp A' hA')]
    exact (ck2 A A' hA hA').trans (by constructor <;> intro h <;> convert h)
  · rw [hE A A' (by omega) (by omega)]
    rintro ⟨w, i, j, hij, rfl, rfl⟩
    rw [Finset.card_image_of_injective _ w.injective] at hA hA'
    revert i j; decide
  · revert A; decide +kernel
  · rw [hF A A' hA]
    revert A A'; decide +kernel

theorem crB3 (v : Fin 2 →₀ ℝ) : crB v 0 = v 0 ∧ crB v 1 = v 1 - v 0 ∧ crB v 2 = -v 1 := by
  unfold crB; simp only [Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_⟩ <;> simp [Fin.ext_iff] <;> ring

theorem crB_eB (A : Finset (Fin 3)) (z : Fin 3) : crB (eB A) z = (if z ∈ A then 1 else 0) - (A.card : ℝ) / 3 := by
  have hc : (A.card : ℝ) = (if (0 : Fin 3) ∈ A then 1 else 0) + (if (1 : Fin 3) ∈ A then 1 else 0) + (if (2 : Fin 3) ∈ A then 1 else 0) := by
    have : ∀ A : Finset (Fin 3), A.card = (if (0 : Fin 3) ∈ A then 1 else 0) + (if (1 : Fin 3) ∈ A then 1 else 0) + (if (2 : Fin 3) ∈ A then 1 else 0) := by decide
    rw [this A]; push_cast; rfl
  have e0 : eB A 0 = (if (0 : Fin 3) ∈ A then (1 : ℝ) else 0) - A.card / 3 := by
    unfold eB; simp [Fin.sum_univ_three, Fin.le_def]
  have e1 : eB A 1 = (if (0 : Fin 3) ∈ A then (1 : ℝ) else 0) - A.card / 3 + ((if (1 : Fin 3) ∈ A then (1 : ℝ) else 0) - A.card / 3) := by
    unfold eB; simp [Fin.sum_univ_three, Fin.le_def]
  obtain ⟨c0, c1, c2⟩ := crB3 (eB A)
  fin_cases z
  · exact c0.trans e0
  · refine c1.trans ?_; rw [e0, e1]; show _ = (if (1 : Fin 3) ∈ A then (1 : ℝ) else 0) - A.card / 3; ring
  · refine c2.trans ?_; rw [e1]; show _ = (if (2 : Fin 3) ∈ A then (1 : ℝ) else 0) - A.card / 3; rw [hc]; ring

theorem crB_inj {u v : Fin 2 →₀ ℝ} (h : ∀ z, crB u z = crB v z) : u = v := by
  obtain ⟨a0, a1, -⟩ := crB3 u
  obtain ⟨b0, b1, -⟩ := crB3 v
  have h0 := h 0; have h1 := h 1
  rw [a0, b0] at h0; rw [a1, b1, h0] at h1
  ext i; fin_cases i
  · exact h0
  · exact sub_left_injective h1

theorem eB_inj {A A' : Finset (Fin 3)} (h : A.card = A'.card) (e : eB A = eB A') : A = A' := by
  ext z
  have h1 := crB_eB A z
  rw [e, crB_eB A' z, h] at h1
  by_cases a : z ∈ A <;> by_cases b : z ∈ A' <;> simp only [a, b, if_true, if_false] at h1 ⊢
  · linarith
  · linarith

/-- the subset `A` with `x_a = e_A` for the label `a` in each row -/
def xs : Fin 5 → Finset (Fin 3) := ![{1}, {0, 1}, {0}, {0, 2}, {2}]

theorem pk1 : ∀ (t : Fin 5) (A : Finset (Fin 3)), A.card = (node t : ℕ) + 1 ↔ ∃ g : Equiv.Perm (Fin 3), A = (xs t).image g := by decide +kernel

theorem pk2 : ∀ (t s : Fin 5) (A A' : Finset (Fin 3)), A.card = (node t : ℕ) + 1 → A'.card = (node s : ℕ) + 1 → ¬ (t = s ∧ A = A') →
    (((t = s + 1 ∨ s = t + 1) ∧ ∃ g : Equiv.Perm (Fin 3), A = (xs t).image g ∧ A' = (xs s).image g) ↔ ∃ p ∈ ld5 t A, ∃ p' ∈ ld5 s A', p.1 ⊆ p'.1 ∧ p.2 ⊆ p'.2) := by decide +kernel

theorem pk3 : ∀ (t s : Fin 5) (A A' : Finset (Fin 3)), A.card = (node t : ℕ) + 1 → A'.card = (node s : ℕ) + 1 → ld5 t A = ld5 s A' → t = s ∧ A = A' := by decide +kernel

theorem pk4 : ∀ (t : Fin 5) (A : Finset (Fin 3)), A.card = (node t : ℕ) + 1 → ∃ (a : ZMod 5) (A' : Finset (Fin 3)), A'.card = 1 ∧ ld5 t A = {(s5 a 3, A'), (s5 (a + 2) 4, A'ᶜ)} := by decide +kernel

theorem pk5 : ∀ (a : ZMod 5) (A' : Finset (Fin 3)), A'.card = 1 → ∃ (t : Fin 5) (A : Finset (Fin 3)), A.card = (node t : ℕ) + 1 ∧ ld5 t A = {(s5 a 3, A'), (s5 (a + 2) 4, A'ᶜ)} := by decide +kernel

theorem pk6 : ∀ T : Finset (Fin 5), (∀ s ∈ T, ∀ t ∈ T, s ≠ t → t = s + 1 ∨ s = t + 1) → T.card ≤ 2 := by decide +kernel

theorem fig1 : Lab5 {dE5 0 2} ![{0, 1, 2}, {0, 2, 3, 4}, {0, 2, 3, 4}] ∧ {ld5 0 {0}} = ldd5 {dE5 0 2} ![{0, 1, 2}, {0, 2, 3, 4}, {0, 2, 3, 4}] := by
  unfold Lab5 Pol5; decide +kernel

theorem fig2 : Lab5 {dE5 0 2, dE5 0 3} ![{0, 1, 2}, {0, 2, 3}, {0, 3, 4}] ∧ {ld5 0 {0}, ld5 1 {0, 1}} = ldd5 {dE5 0 2, dE5 0 3} ![{0, 1, 2}, {0, 2, 3}, {0, 3, 4}] := by
  unfold Lab5 Pol5; decide +kernel

theorem fig3 : Lab5 {dE5 1 3, dE5 0 3} ![{0, 1, 3}, {1, 2, 3}, {0, 3, 4}] ∧ {ld5 1 {0, 1}, ld5 2 {1}} = ldd5 {dE5 1 3, dE5 0 3} ![{0, 1, 3}, {1, 2, 3}, {0, 3, 4}] := by
  unfold Lab5 Pol5; decide +kernel

theorem fig4 : ld5 1 {0, 1} = {({0, 1, 2, 3}, {0, 1}), ({3, 4, 0}, {2})} ∧ dE5 0 3 = {{0, 1, 2, 3}, {3, 4, 0}} := by decide +kernel

theorem A2_I1 : CoxeterMatrix.A 2 = CoxeterMatrix.I 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem ex_S3 : ∃ (cs : CoxeterSystem (CoxeterMatrix.I 1) (Equiv.Perm (Fin 3))) (χ : Bicolouring cs), cs.simple 0 = Equiv.swap 0 1 ∧ cs.simple 1 = Equiv.swap 1 2 ∧ χ.colour 0 = false ∧ χ.colour 1 = true := by
  rw [← A2_I1]
  refine ⟨B3Address.standardSystem 2, ⟨![false, true], ?_⟩, B3Address.standard_simple 2 0, B3Address.standard_simple 2 1, rfl, rfl⟩
  intro i j h
  have : i = j := by revert i j; decide
  rw [this]
  exact Commute.refl _

section Pent
variable (cs : CoxeterSystem (CoxeterMatrix.I 1) (Equiv.Perm (Fin 3))) (χ : Bicolouring cs) (s0 : cs.simple 0 = Equiv.swap 0 1) (s1 : cs.simple 1 = Equiv.swap 1 2)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

theorem vec2 (v : Fin 2 →₀ ℝ) : v = v 0 • simpleRoot 0 + v 1 • simpleRoot 1 := by
  ext i; fin_cases i <;> simp [simpleRoot]

theorem crB_mk (x y : ℝ) : crB (x • simpleRoot 0 + y • simpleRoot 1) 0 = x ∧ crB (x • simpleRoot 0 + y • simpleRoot 1) 1 = y - x ∧ crB (x • simpleRoot 0 + y • simpleRoot 1) 2 = -y := by
  obtain ⟨a, b, c⟩ := crB3 (x • simpleRoot 0 + y • simpleRoot 1)
  have e0 : (x • simpleRoot 0 + y • simpleRoot 1 : Fin 2 →₀ ℝ) 0 = x := by simp [simpleRoot]
  have e1 : (x • simpleRoot 0 + y • simpleRoot 1 : Fin 2 →₀ ℝ) 1 = y := by simp [simpleRoot]
  rw [e0] at a; rw [e0, e1] at b; rw [e1] at c
  exact ⟨a, b, c⟩

include s0 s1 in
theorem crB_act (w : Equiv.Perm (Fin 3)) (v : Fin 2 →₀ ℝ) (z : Fin 3) : crB (ρ w v) (w z) = crB v z := by
  have hs : ∀ (i : Fin 2) (v : Fin 2 →₀ ℝ) (z : Fin 3), crB (ρ (cs.simple i) v) (cs.simple i z) = crB v z := by
    intro i v z
    obtain ⟨a, b, c⟩ := crB3 v
    fin_cases i
    · have e : ρ (cs.simple 0) v = (v 1 - v 0) • simpleRoot 0 + v 1 • simpleRoot 1 := by
        conv_lhs => rw [vec2 v]
        rw [map_add, map_smul, map_smul, FANEXB.s00, FANEXB.s01]; module
      obtain ⟨a', b', c'⟩ := crB_mk (v 1 - v 0) (v 1)
      show crB (ρ (cs.simple 0) v) (cs.simple 0 z) = _
      rw [e, s0]
      fin_cases z
      · show crB _ 1 = crB v 0; rw [b', a]; ring
      · show crB _ 0 = crB v 1; rw [a', b]
      · show crB _ 2 = crB v 2; rw [c', c]
    · have e : ρ (cs.simple 1) v = v 0 • simpleRoot 0 + (v 0 - v 1) • simpleRoot 1 := by
        conv_lhs => rw [vec2 v]
        rw [map_add, map_smul, map_smul, FANEXB.s11, FANEXB.s10]; module
      obtain ⟨a', b', c'⟩ := crB_mk (v 0) (v 0 - v 1)
      show crB (ρ (cs.simple 1) v) (cs.simple 1 z) = _
      rw [e, s1]
      fin_cases z
      · show crB _ 0 = crB v 0; rw [a', a]
      · show crB _ 2 = crB v 1; rw [c', b]; ring
      · show crB _ 1 = crB v 2; rw [b', c]; ring
  induction w using cs.simple_induction_left generalizing v z with
  | one => rw [rep_one]; rfl
  | mul_simple_left w i ih => rw [FANPLACE.mulA, Equiv.Perm.mul_apply, hs, ih]

include s0 s1 in
theorem act_eB (w : Equiv.Perm (Fin 3)) (A : Finset (Fin 3)) : ρ w (eB A) = eB (A.image w) := by
  refine crB_inj fun z => ?_
  obtain ⟨z, rfl⟩ := w.surjective z
  rw [crB_act cs s0 s1, crB_eB, crB_eB, Finset.card_image_of_injective _ w.injective]
  congr 1
  simp only [Finset.mem_image, w.injective.eq_iff, exists_eq_right]

theorem eB_vec (A : Finset (Fin 3)) (x y : ℝ) (h : ∀ z, (if z ∈ A then (1 : ℝ) else 0) - (A.card : ℝ) / 3 = ![x, y - x, -y] z) : x • simpleRoot 0 + y • simpleRoot 1 = eB A := by
  refine crB_inj fun z => ?_
  rw [crB_eB, h]
  obtain ⟨a', b', c'⟩ := crB_mk x y
  fin_cases z
  exacts [a', b', c']

include cs in
theorem wtB {ω : Fin 2 → Fin 2 →₀ ℝ} (hω : IsFundamentalWeights (CoxeterMatrix.I 1) ω) (i : Fin 2) : (1 / 2 : ℝ) • ω i = eB (Finset.univ.filter fun z => z ≤ i.castSucc) := by
  have f00 : F16.CoxeterMatrix.geometricForm (CoxeterMatrix.I 1) (simpleRoot 0) (simpleRoot 0) = 1 := F16.Glue.geometricForm_simpleRoot_self _
  have f11 : F16.CoxeterMatrix.geometricForm (CoxeterMatrix.I 1) (simpleRoot 1) (simpleRoot 1) = 1 := F16.Glue.geometricForm_simpleRoot_self _
  have e : eB (Finset.univ.filter fun z => z ≤ i.castSucc) = (if i = 0 then (2 / 3 : ℝ) else 1 / 3) • simpleRoot 0 + (if i = 0 then (1 / 3 : ℝ) else 2 / 3) • simpleRoot 1 := by
    have hc : (Finset.univ.filter fun z : Fin 3 => z ≤ i.castSucc).card = (i : ℕ) + 1 := by revert i; decide
    symm; apply eB_vec
    intro z
    rw [hc]
    fin_cases i <;> fin_cases z <;> simp +decide <;> norm_num
  rw [e]
  refine FANPLACE.om_ext cs hω fun j => ?_
  rw [map_smul, hω i j, map_add, map_smul, map_smul]
  fin_cases i <;> fin_cases j <;> simp [f00, f11, FANEXB.f01, FANEXB.f10] <;> norm_num

theorem xvB (h0 : χ.colour 0 = false) (h1 : χ.colour 1 = true) (t : Fin 5) : xv χ (lab t) = eB (xs t) := by
  obtain ⟨x0, x1, x2⟩ := FANEXB.xvs cs χ h0 h1
  have hc : ((xs t).card : ℝ) = (node t : ℕ) + 1 := by
    have : ∀ t : Fin 5, (xs t).card = (node t : ℕ) + 1 := by decide
    rw [this t]; push_cast; rfl
  fin_cases t
  · show xv χ (-simpleRoot 0) = _; rw [x0]; apply eB_vec; intro z; rw [hc]; fin_cases z <;> simp +decide [xs, node] <;> norm_num
  · show xv χ (simpleRoot 1) = _; rw [x1]; apply eB_vec; intro z; rw [hc]; fin_cases z <;> simp +decide [xs, node] <;> norm_num
  · show xv χ (simpleRoot 0 + simpleRoot 1) = _; rw [x2]; apply eB_vec; intro z; rw [hc]; fin_cases z <;> simp +decide [xs, node] <;> norm_num
  · show xv χ (simpleRoot 0) = _
    have := F47.OptApi.xv_neg cs χ (simpleRoot 0)
    rw [x0] at this
    rw [show xv χ (simpleRoot 0) = (1 / 3 : ℝ) • simpleRoot 0 + (-(1 / 3) : ℝ) • simpleRoot 1 by rw [← neg_neg (xv χ (simpleRoot 0)), ← this]; module]
    apply eB_vec; intro z; rw [hc]; fin_cases z <;> simp +decide [xs, node] <;> norm_num
  · show xv χ (-simpleRoot 1) = _
    rw [F47.OptApi.xv_neg, x1, show -((1 / 3 : ℝ) • simpleRoot 0 + (2 / 3 : ℝ) • simpleRoot 1 : Fin 2 →₀ ℝ) = (-(1 / 3) : ℝ) • simpleRoot 0 + (-(2 / 3) : ℝ) • simpleRoot 1 by module]
    apply eB_vec; intro z; rw [hc]; fin_cases z <;> simp +decide [xs, node] <;> norm_num

include s0 s1 in
theorem vertB (h0 : χ.colour 0 = false) (h1 : χ.colour 1 = true) (v : CPFVtx (Fin 2)) :
    v ∈ verts (cpf cs χ) ↔ ∃ (t : Fin 5) (A : Finset (Fin 3)), A.card = (node t : ℕ) + 1 ∧ v = ⟨lab t, eB A⟩ := by
  have hap := ((FANEXB.unitProof_FANEXB.2.2 _ cs χ h0 h1))
  obtain ⟨hl, hinj⟩ := FANEXB.labs cs χ h0 h1
  obtain ⟨ω, hω⟩ : ∃ ω : Fin 2 → Fin 2 →₀ ℝ, IsFundamentalWeights (CoxeterMatrix.I 1) ω := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨k, hk⟩ := F78.decorationExists_glue _ _ _ cs (FANEXB.irr2 cs χ) χ
  have hall := (hap ω hω k hk).1.2.2.1
  rw [F44.Vert.mem_verts_cpf cs χ v]
  constructor
  · rintro ⟨hr, g, hg⟩
    rw [hall, Finset.mem_image] at hr
    obtain ⟨t, -, ht⟩ := hr
    refine ⟨t, (xs t).image g, (pk1 t _).2 ⟨g, rfl⟩, ?_⟩
    rw [← act_eB cs s0 s1, ← xvB cs χ h0 h1, ht]
    exact congrArg (CPFVtx.mk v.root) hg
  · rintro ⟨t, A, hA, rfl⟩
    obtain ⟨g, rfl⟩ := (pk1 t A).1 hA
    exact ⟨(hl t).1, g, by rw [xvB cs χ h0 h1, act_eB cs s0 s1]⟩

include s0 s1 in
theorem faceB (h0 : χ.colour 0 = false) (h1 : χ.colour 1 = true) (s : Finset (CPFVtx (Fin 2))) :
    s ∈ cpf cs χ ↔ ∃ (T : Finset (Fin 5)) (g : Equiv.Perm (Fin 3)), (∀ s ∈ T, ∀ t ∈ T, s ≠ t → t = s + 1 ∨ s = t + 1) ∧ s = T.image fun t => ⟨lab t, eB ((xs t).image g)⟩ := by
  classical
  obtain ⟨hl, hinj⟩ := FANEXB.labs cs χ h0 h1
  obtain ⟨ω, hω⟩ : ∃ ω : Fin 2 → Fin 2 →₀ ℝ, IsFundamentalWeights (CoxeterMatrix.I 1) ω := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨k, hk⟩ := F78.decorationExists_glue _ _ _ cs (FANEXB.irr2 cs χ) χ
  have hall := ((FANEXB.unitProof_FANEXB.2.2 _ cs χ h0 h1) ω hω k hk).1.2.2.1
  rw [FUSSFIX.mem_cpf]
  constructor
  · rintro ⟨f, hf, g, rfl⟩
    obtain ⟨hfa, hfc⟩ := (F16.CpfApi.mem_gammaC_iff _ _).1 hf
    refine ⟨Finset.univ.filter fun t => lab t ∈ f, g, fun s hs t ht hne => ?_, ?_⟩
    · exact (comp2 cs χ h0 h1 s t hne).1 (hfc _ (Finset.mem_filter.1 hs).2 _ (Finset.mem_filter.1 ht).2 fun e => hne (hinj e))
    · ext v
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, ha, rfl⟩
        have := hfa ha
        rw [hall, Finset.mem_image] at this
        obtain ⟨t, -, rfl⟩ := this
        exact ⟨t, ha, by rw [xvB cs χ h0 h1, act_eB cs s0 s1]⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨lab t, ht, by rw [xvB cs χ h0 h1, act_eB cs s0 s1]⟩
  · rintro ⟨T, g, hT, rfl⟩
    refine ⟨T.image lab, (F16.CpfApi.mem_gammaC_iff _ _).2 ⟨?_, ?_⟩, g, ?_⟩
    · intro a ha; obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 ha; exact (hl t).1
    · intro a ha b hb hne
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hb
      have : s ≠ t := fun e => hne (by rw [e])
      exact (comp2 cs χ h0 h1 s t this).2 (hT s hs t ht this)
    · rw [Finset.image_image]
      refine Finset.image_congr fun t _ => ?_
      show _ = (⟨lab t, _⟩ : CPFVtx (Fin 2))
      rw [xvB cs χ h0 h1, act_eB cs s0 s1]
end Pent

theorem pent : PENT := by
  classical
  refine ⟨ex_S3, fun cs χ s0 s1 h0 h1 => ⟨⟨crB_eB, fun ω hω i => wtB cs hω i, act_eB cs s0 s1⟩, ?_⟩⟩
  have hv := vertB cs χ s0 s1 h0 h1
  have hf := faceB cs χ s0 s1 h0 h1
  obtain ⟨-, hinj⟩ := FANEXB.labs cs χ h0 h1
  have huniq : ∀ (t s : Fin 5) (A A' : Finset (Fin 3)), A.card = (node t : ℕ) + 1 → A'.card = (node s : ℕ) + 1 → (⟨lab t, eB A⟩ : CPFVtx (Fin 2)) = ⟨lab s, eB A'⟩ → t = s ∧ A = A' := by
    intro t s A A' hA hA' e
    have e1 := hinj (congrArg CPFVtx.root e)
    subst e1
    exact ⟨rfl, eB_inj (hA.trans hA'.symm) (congrArg CPFVtx.pt e)⟩
  let D : CPFVtx (Fin 2) → Finset (Finset (ZMod 5) × Finset (Fin 3)) := fun v =>
    if h : ∃ p : Fin 5 × Finset (Fin 3), p.2.card = (node p.1 : ℕ) + 1 ∧ v = ⟨lab p.1, eB p.2⟩ then ld5 h.choose.1 h.choose.2 else ∅
  have hD : ∀ (t : Fin 5) (A : Finset (Fin 3)), A.card = (node t : ℕ) + 1 → D ⟨lab t, eB A⟩ = ld5 t A := by
    intro t A hA
    have h : ∃ p : Fin 5 × Finset (Fin 3), p.2.card = (node p.1 : ℕ) + 1 ∧ (⟨lab t, eB A⟩ : CPFVtx (Fin 2)) = ⟨lab p.1, eB p.2⟩ := ⟨(t, A), hA, rfl⟩
    have e : D ⟨lab t, eB A⟩ = ld5 h.choose.1 h.choose.2 := dif_pos h
    obtain ⟨e1, e2⟩ := huniq _ _ _ _ hA h.choose_spec.1 h.choose_spec.2
    rw [e, ← e1, ← e2]
  have hedge : ∀ (t s : Fin 5) (A A' : Finset (Fin 3)), A.card = (node t : ℕ) + 1 → A'.card = (node s : ℕ) + 1 → ¬ (t = s ∧ A = A') →
      (({⟨lab t, eB A⟩, ⟨lab s, eB A'⟩} : Finset (CPFVtx (Fin 2))) ∈ cpf cs χ ↔ ((t = s + 1 ∨ s = t + 1) ∧ ∃ g : Equiv.Perm (Fin 3), A = (xs t).image g ∧ A' = (xs s).image g)) := by
    intro t s A A' hA hA' hne
    rw [hf]
    constructor
    · rintro ⟨T, g, hT, e⟩
      have m1 : (⟨lab t, eB A⟩ : CPFVtx (Fin 2)) ∈ T.image fun t => (⟨lab t, eB ((xs t).image g)⟩ : CPFVtx (Fin 2)) := by rw [← e]; simp
      have m2 : (⟨lab s, eB A'⟩ : CPFVtx (Fin 2)) ∈ T.image fun t => (⟨lab t, eB ((xs t).image g)⟩ : CPFVtx (Fin 2)) := by rw [← e]; simp
      obtain ⟨t', ht', e1⟩ := Finset.mem_image.1 m1
      obtain ⟨s', hs', e2⟩ := Finset.mem_image.1 m2
      obtain ⟨rfl, a1⟩ := huniq _ _ _ _ ((pk1 _ _).2 ⟨g, rfl⟩) hA e1
      obtain ⟨rfl, a2⟩ := huniq _ _ _ _ ((pk1 _ _).2 ⟨g, rfl⟩) hA' e2
      have hts : t' ≠ s' := fun e => hne ⟨e, by subst e; rw [← a1, ← a2]⟩
      exact ⟨(hT _ ht' _ hs' hts).symm, g, a1.symm, a2.symm⟩
    · rintro ⟨h, g, rfl, rfl⟩
      refine ⟨{t, s}, g, ?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact h.symm
        · exact h
        · exact absurd rfl hab
      · rw [Finset.image_insert, Finset.image_singleton]
  have hsing : ∀ (t : Fin 5) (A : Finset (Fin 3)), A.card = (node t : ℕ) + 1 → ({⟨lab t, eB A⟩} : Finset (CPFVtx (Fin 2))) ∈ cpf cs χ := by
    intro t A hA
    obtain ⟨g, rfl⟩ := (pk1 t A).1 hA
    exact (hf _).2 ⟨{t}, g, fun a ha b hb hab => absurd ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hb).symm) hab, by rw [Finset.image_singleton]⟩
  have hn : ∀ (t s : Fin 5) (A A' : Finset (Fin 3)), t ≠ s → (⟨lab t, eB A⟩ : CPFVtx (Fin 2)) ≠ ⟨lab s, eB A'⟩ := fun t s A A' h e => h (hinj (congrArg CPFVtx.root e))
  refine ⟨D, fun t A hA => ⟨(hv _).2 ⟨t, A, hA, rfl⟩, hD t A hA⟩, fun v h => (hv v).1 h, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro v h
    obtain ⟨t, A, hA, rfl⟩ := (hv v).1 h
    obtain ⟨a, A', h1, h2⟩ := pk4 t A hA
    exact ⟨a, A', h1, by rw [hD t A hA, h2]⟩
  · intro v h v' h' e
    obtain ⟨t, A, hA, rfl⟩ := (hv v).1 h
    obtain ⟨s, A', hA', rfl⟩ := (hv v').1 h'
    rw [hD t A hA, hD s A' hA'] at e
    obtain ⟨rfl, rfl⟩ := pk3 t s A A' hA hA' e
    rfl
  · rintro L ⟨a, A', hA', rfl⟩
    obtain ⟨t, A, hA, e⟩ := pk5 a A' hA'
    exact ⟨⟨lab t, eB A⟩, (hv _).2 ⟨t, A, hA, rfl⟩, by rw [hD t A hA, e]⟩
  · intro v h v' h' hne
    obtain ⟨t, A, hA, rfl⟩ := (hv v).1 h
    obtain ⟨s, A', hA', rfl⟩ := (hv v').1 h'
    have hne' : ¬ (t = s ∧ A = A') := fun e => hne (by rw [e.1, e.2])
    rw [hedge t s A A' hA hA' hne', hD t A hA, hD s A' hA']
    exact pk2 t s A A' hA hA' hne'
  · intro s hs
    obtain ⟨T, g, hT, rfl⟩ := (hf s).1 hs
    exact Finset.card_image_le.trans (pk6 T hT)
  · have c0 : ({0} : Finset (Fin 3)).card = (node 0 : ℕ) + 1 := by decide
    have c1 : ({0, 1} : Finset (Fin 3)).card = (node 1 : ℕ) + 1 := by decide
    have c2 : ({1} : Finset (Fin 3)).card = (node 2 : ℕ) + 1 := by decide
    have n1 := hn 0 1 {0} {0, 1} (by decide)
    have n2 := hn 0 2 {0} {1} (by decide)
    have n3 := hn 1 2 {0, 1} {1} (by decide)
    refine ⟨⟨lab 0, eB {0}⟩, ⟨lab 1, eB {0, 1}⟩, ⟨lab 2, eB {1}⟩, n1, n2, n3, hsing 0 _ c0,
      (hedge 0 1 _ _ c0 c1 (by decide)).2 (by decide +kernel), (hedge 1 2 _ _ c1 c2 (by decide)).2 (by decide +kernel), ⟨fig1.1, ?_⟩, ⟨fig2.1, ?_⟩, ⟨fig3.1, ?_⟩, ?_, ?_, fig4.2⟩
    · rw [Finset.image_singleton, hD 0 _ c0]; exact fig1.2
    · rw [Finset.image_insert, Finset.image_singleton, hD 0 _ c0, hD 1 _ c1]; exact fig2.2
    · rw [Finset.image_insert, Finset.image_singleton, hD 1 _ c1, hD 2 _ c2]; exact fig3.2
    · ext v
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, h | h⟩
        · exact absurd h n1
        · exact absurd h n2
        · rfl
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, Or.inl rfl⟩
    · rw [hD 1 _ c1]; exact fig4.1

end

theorem unitProof_FCJOINA : UNIT_FCJOINA := ⟨dualwalk, coef, edge, constc, selfpair, a2nota, a2lab, a2pair, a2walk, a2cut, a2trans, a2ring, a1map, cubeedge, pent⟩

end FCJOINA
